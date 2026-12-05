module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fortuné Massamba, Samuel Ssekajja, "Higher
   order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact
   manifolds", arXiv:1608.02516, https://arxiv.org/abs/1608.02516. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02516.FundamentalSAC
public import Papers.arxiv_1608_02516.MinkowskiModels
public import Papers.arxiv_1608_02516.NewtonScreenChange

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Section 5 Minkowski-Type Integral Formulas for SAC `H̄`-Half-Lightlike Submanifolds

Formalizes Section 5 (Proposition 5.3 through Corollary 5.9) of Massamba–Ssekajja
(`arXiv:1608.02516v1`, `main.tex` L627–793) inside `namespace Papers.arxiv_1608_02516` under
standard Lean axioms: screen-preservation and radical eigenvalue `radEigCoeff` ($S_r^{(0)}$) of
$T_r$, repaired Eq. `(5.4)` and exact Eq. `(5.5)` (Proposition 5.3), repaired Theorems 5.4–5.6,
concrete disproofs of literal Theorem 5.5 on `coneModel5HalfLightlike` and
`tiltedCone5HalfLightlike 1`, and compact Minkowski integration (Theorem 5.7 and Corollaries
5.8–5.9).
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Function Manifold MeasureTheory
  TauCeti.Manifold VectorField
open HalfLightlikeSubmanifold IndefiniteAlmostContactMetric
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_1608_02516

section Section5Setup

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

/-! ### 1. Screen-Preservation and Radical Eigenvalue of `T_r` -/

section RadicalEigenvalue

variable (H : HalfLightlikeSubmanifold I M J N gAmb)
  (SAmb : IndefiniteAlmostContactMetric J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))

/-- **Radical eigenvalue coefficient** $S_r^{(0)}(x) := \sum_{\alpha=0}^{r} S_\alpha(x)\,
a(x)^{r - \alpha}$ of $T_r = T_r(A_N)$ on $E_x$ under SSNM. -/
def radEigCoeff (x : M) (r : ℕ) : ℝ :=
  ∑ α ∈ Finset.range (r + 1), meanCurvN H covAmb x α * H.reebA SAmb x ^ (r - α)

omit [T2Space M] in
theorem radEigCoeff_def (x : M) (r : ℕ) :
    radEigCoeff H SAmb covAmb x r =
      ∑ α ∈ Finset.range (r + 1), meanCurvN H covAmb x α * H.reebA SAmb x ^ (r - α) := by rfl

omit [T2Space M] in
@[simp] theorem radEigCoeff_zero (x : M) : radEigCoeff H SAmb covAmb x 0 = 1 := by
  simp [radEigCoeff_def]

omit [T2Space M] in
/-- Recurrence $S_{r+1}^{(0)}(x) = S_{r+1}(x) + a(x)\, S_r^{(0)}(x)$. -/
theorem radEigCoeff_succ (x : M) (r : ℕ) :
    radEigCoeff H SAmb covAmb x (r + 1) =
      meanCurvN H covAmb x (r + 1) + H.reebA SAmb x * radEigCoeff H SAmb covAmb x r := by
  rw [radEigCoeff_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    radEigCoeff_def, Finset.mul_sum, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun α hα ↦ ?_)
  have : α ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
  rw [show r + 1 - α = (r - α) + 1 by omega, pow_succ]; ring

omit [T2Space M] in
/-- First-order radical eigenvalue coefficient: $S_1^{(0)}(x) = S_1(x) + a(x)$. -/
theorem radEigCoeff_one (x : M) :
    radEigCoeff H SAmb covAmb x 1 = meanCurvN H covAmb x 1 + H.reebA SAmb x := by
  rw [radEigCoeff_succ, radEigCoeff_zero, mul_one]

/-- SAC first-order radical eigenvalue coefficient: $S_1^{(0)}(x) = \varphi S_1^* - n\,a$. -/
theorem radEigCoeff_one_of_sac {φ : M → ℝ} (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) :
    radEigCoeff H SAmb covAmb x 1 =
      φ x * meanCurvStar H covAmb x 1 - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * H.reebA SAmb x := by
  have hne : Module.finrank ℝ (TangentSpace I x) ≠ 0 := fun h0 ↦
    H.radSec_ne_zero x ((Module.finrank_zero_iff.mp h0).elim _ _)
  rw [(VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq] at hne
  rw [radEigCoeff_one, prop41_meanCurvN_one hSSNM hSAC x, Nat.cast_sub (by omega), Nat.cast_one]
  ring

omit [T2Space M] in
/-- When $a(x) = 0$, $S_r^{(0)}(x) = S_r(x)$. -/
theorem radEigCoeff_of_reebA_eq_zero {x : M} (ha : H.reebA SAmb x = 0) (r : ℕ) :
    radEigCoeff H SAmb covAmb x r = meanCurvN H covAmb x r := by
  rw [radEigCoeff_def, ha, Finset.sum_eq_single r (fun α hα hne ↦ by
    have : α < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)) hne
    rw [zero_pow (by omega : r - α ≠ 0), mul_zero]) (by simp)]; simp

/-- When $a(x) = 0$ on a SAC submanifold under SSNM, $S_r^{(0)}(x) = \varphi(x)^r S_r^*(x)$. -/
theorem radEigCoeff_of_reebA_eq_zero_of_sac {φ : M → ℝ}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) {x : M} (ha : H.reebA SAmb x = 0) (r : ℕ) :
    radEigCoeff H SAmb covAmb x r = φ x ^ r * meanCurvStar H covAmb x r := by
  rw [radEigCoeff_of_reebA_eq_zero H SAmb covAmb ha r, prop42_meanCurvN_eq hSSNM hSAC x r,
    sacMeanCurvShift_of_reebA_eq_zero H SAmb covAmb φ ha r, add_zero]

/-- Smoothness of $x \mapsto S_r^{(0)}(x)$. -/
theorem contMDiff_radEigCoeff [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] (r : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ radEigCoeff H SAmb covAmb x r) := by
  rw [show (fun x ↦ radEigCoeff H SAmb covAmb x r) =
      fun x ↦ ∑ α ∈ Finset.range (r + 1), meanCurvN H covAmb x α * H.reebA SAmb x ^ (r - α) from
    funext fun x ↦ radEigCoeff_def H SAmb covAmb x r]
  exact ContMDiff.sum fun α _ ↦
    (contMDiff_meanCurvN H covAmb α).mul ((H.contMDiff_reebA SAmb).pow (r - α))

/-- Radical 1-form action on $T_r$: $\lambda_x(T_r(x) u) = (-1)^r S_r^{(0)}(x)\,\lambda_x(u)$. -/
theorem radForm_newtonTransN_eq_radEigCoeff
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (r : ℕ)
    (u : TangentSpace I x) :
    H.radForm x (newtonTransN H covAmb x r u) =
      (-1 : ℝ) ^ r * radEigCoeff H SAmb covAmb x r * H.radForm x u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [newtonTransN_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, H.radForm_shapeN_of_ssnm hSSNM, ih,
      radEigCoeff_succ, smul_eq_mul, pow_succ (-1 : ℝ)]; ring

/-- **Screen-preservation of $T_r$**: under SSNM, $P_x u = u \implies P_x(T_r(x) u) = T_r(x) u$. -/
theorem screenProj_newtonTransN_of_mem_screen (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    {x : M} (r : ℕ) {u : TangentSpace I x} (hu : H.screenProj x u = u) :
    H.screenProj x (newtonTransN H covAmb x r u) = newtonTransN H covAmb x r u := by
  have h0 : H.radForm x u = 0 := hu ▸ H.radForm_screenProj x u
  have h := H.eq_screenProj_add_radForm_smul x (newtonTransN H covAmb x r u)
  rw [radForm_newtonTransN_eq_radEigCoeff H SAmb covAmb hSSNM, h0, mul_zero, zero_smul,
    add_zero] at h
  exact h.symm

/-- **Radical eigenvector formula for $T_r$**: $T_r(x) E_x = (-1)^r S_r^{(0)}(x)\, E_x$. -/
theorem newtonTransN_radSec {φ : M → ℝ} (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    newtonTransN H covAmb x r (H.radSec x) =
      ((-1 : ℝ) ^ r * radEigCoeff H SAmb covAmb x r) • H.radSec x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [newtonTransN_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ih, map_smul, hSAC.shapeN_radSec hSSNM x, smul_smul,
      ← add_smul, radEigCoeff_succ, pow_succ (-1 : ℝ)]; congr 1; ring

end RadicalEigenvalue

/-! ### 2. Screen/Induced Covariant Derivative Comparison and Proposition 5.3 -/

section Proposition53

variable {H : HalfLightlikeSubmanifold I M J N gAmb}
  {SAmb : IndefiniteAlmostContactMetric J N gAmb}
  {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {φ : M → ℝ}

omit [T2Space M] in
private lemma screenProj_covDerivEndo_eq_screenCovDerivEndo
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (hTscr : ∀ (y : M) (w : TangentSpace I y), H.screenProj y w = w →
      H.screenProj y (T y w) = T y w)
    (hTrad : H.screenProj x (T x (H.radSec x)) = 0)
    (u s : TangentSpace I x) (hs : H.screenProj x s = s) :
    H.screenProj x (H.covDerivEndo covAmb T x u s) = H.screenCovDerivEndo covAmb T x u s := by
  let S (y : M) := H.screenProj y (extend E s y)
  have hS : MDiffAt (T% S) x := (H.contMDiff_screenProj.mdifferentiable (by simp) x
    ).clm_bundle_apply (mdifferentiableAt_extend I E s)
  have hSscr (y : M) : H.screenProj y (S y) = S y := H.screenProj_idem y _
  have hgauss : H.inducedConn covAmb S x u =
      H.screenConnOp covAmb S x u + H.screenSecondFFC covAmb x u (S x) • H.radSec x := by
    simpa only [funext hSscr] using H.screen_gauss_eq covAmb hS u
  rw [← show S x = s by simp [S, hs], H.covDerivEndo_apply_of_mdiffAt covAmb hT hS u,
    H.screenCovDerivEndo_apply_of_screenProj_eq covAmb hT hS hSscr u, map_sub, hgauss, map_add,
    map_smul, map_add, map_smul, hTrad, smul_zero, add_zero,
    show H.screenProj x (H.inducedConn covAmb (fun y ↦ T y (S y)) x u) =
      H.screenConnOp covAmb (fun y ↦ T y (S y)) x u by
      rw [H.screenConnOp_def, show (fun y ↦ H.screenProj y (T y (S y))) = fun y ↦ T y (S y) from
        funext fun y ↦ hTscr y (S y) (hSscr y)]]

private lemma inducedMetric_divEndoInduced_eq_divEndoScreen
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {c : M → ℝ} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x) (hc : MDiffAt c x)
    (hTscr : ∀ (y : M) (w : TangentSpace I y), H.screenProj y w = w →
      H.screenProj y (T y w) = T y w)
    (hTrad : ∀ y : M, T y (H.radSec y) = c y • H.radSec y) (w : TangentSpace I x) :
    H.inducedMetric x (H.divEndoInduced covAmb T x) w =
      H.inducedMetric x (H.divEndoScreen covAmb T x) w := by
  have hE := H.contMDiff_radSec.mdifferentiable (by simp) x
  have hconnE : H.inducedConn covAmb H.radSec x (H.radSec x) =
      -H.formDelta covAmb x (H.radSec x) • H.radSec x := by
    rw [H.rad_weingarten_eq, H.shapeEStar_radSec_of_ssnm hSSNM x, neg_zero, zero_sub, neg_smul]
  have hradEE : H.covDerivEndo covAmb T x (H.radSec x) (H.radSec x) =
      mvfderiv I c x (H.radSec x) • H.radSec x := by
    rw [H.covDerivEndo_apply_of_mdiffAt covAmb hT hE (H.radSec x),
      show (fun y ↦ T y (H.radSec y)) = c • H.radSec from funext hTrad,
      (H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz hE hc,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hconnE, map_smul, hTrad x]
    module
  rw [← H.inducedMetric_screenProj_left]; refine congrArg (fun v ↦ H.inducedMetric x v w) ?_
  obtain ⟨b, ε, hε, hb⟩ := H.exists_screen_pseudoOrthonormalBasis x
  rw [H.divEndoInduced_eq_add_sum_pseudoOrthonormal covAmb T x b ε hε hb,
    H.divEndoScreen_eq_sum_pseudoOrthonormal covAmb T x b ε hε hb, map_add, hradEE, map_smul,
    H.screenProj_radSec, smul_zero, zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
  have hbi : H.screenProj x (b i) = (b i : TangentSpace I x) := by
    have h := H.eq_screenProj_add_radForm_smul x (b i)
    rw [show H.radForm x (b i) = 0 from (b i).2, zero_smul, add_zero] at h; exact h.symm
  exact congrArg (ε i • ·) <| screenProj_covDerivEndo_eq_screenCovDerivEndo hT hTscr
    (by rw [hTrad x, map_smul, H.screenProj_radSec, smul_zero]) (b i) (b i) hbi

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma divInduced_add {Y₁ Y₂ : Π y : M, TangentSpace I y} {x : M}
    (hY₁ : MDiffAt (T% Y₁) x) (hY₂ : MDiffAt (T% Y₂) x) :
    H.divInduced covAmb (fun y ↦ Y₁ y + Y₂ y) x =
      H.divInduced covAmb Y₁ x + H.divInduced covAmb Y₂ x := by
  rw [H.divInduced_def, H.divInduced_def, H.divInduced_def,
    show (fun y ↦ Y₁ y + Y₂ y) = Y₁ + Y₂ from rfl,
    (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add hY₁ hY₂,
    ContinuousLinearMap.toLinearMap_add, map_add]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma divScreen_add {Y₁ Y₂ : Π y : M, TangentSpace I y} {x : M}
    (hY₁ : MDiffAt (T% Y₁) x) (hY₂ : MDiffAt (T% Y₂) x) :
    H.divScreen covAmb (fun y ↦ Y₁ y + Y₂ y) x =
      H.divScreen covAmb Y₁ x + H.divScreen covAmb Y₂ x := by
  rw [H.divScreen_def, H.divScreen_def, H.divScreen_def,
    show (fun y ↦ Y₁ y + Y₂ y) = Y₁ + Y₂ from rfl,
    (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add hY₁ hY₂,
    ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp, LinearMap.comp_add, map_add]

private lemma divEndoInduced_add {T₁ T₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hT₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T₁ y)))
    (hT₂ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T₂ y))) :
    H.divEndoInduced covAmb (fun y ↦ T₁ y + T₂ y) x =
      H.divEndoInduced covAmb T₁ x + H.divEndoInduced covAmb T₂ x := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hT₁' := hT₁.mdifferentiable (by simp) x; have hT₂' := hT₂.mdifferentiable (by simp) x
  have hTadd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T₁ y + T₂ y)) x :=
    (hT₁.add_section hT₂).mdifferentiable (by simp) x
  obtain ⟨b, ε, hε, hb⟩ := H.exists_screen_pseudoOrthonormalBasis x
  rw [H.divEndoInduced_eq_add_sum_pseudoOrthonormal covAmb _ x b ε hε hb,
    H.divEndoInduced_eq_add_sum_pseudoOrthonormal covAmb T₁ x b ε hε hb,
    H.divEndoInduced_eq_add_sum_pseudoOrthonormal covAmb T₂ x b ε hε hb]
  have hcov (u v : TangentSpace I x) :
      H.covDerivEndo covAmb (fun y ↦ T₁ y + T₂ y) x u v =
        H.covDerivEndo covAmb T₁ x u v + H.covDerivEndo covAmb T₂ x u v := by
    have hext := mdifferentiableAt_extend I E v
    rw [H.covDerivEndo_apply_eq_extend covAmb hTadd u v,
      H.covDerivEndo_apply_eq_extend covAmb hT₁' u v,
      H.covDerivEndo_apply_eq_extend covAmb hT₂' u v,
      show (fun y ↦ (T₁ y + T₂ y) (extend E v y)) =
        (fun y ↦ T₁ y (extend E v y)) + (fun y ↦ T₂ y (extend E v y)) from rfl,
      (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add
        (hT₁'.clm_bundle_apply hext) (hT₂'.clm_bundle_apply hext), add_apply, add_apply]; abel
  simp_rw [hcov, smul_add, Finset.sum_add_distrib]; abel

/-- **Repaired Proposition 5.3, Eq. `(5.4)`**:
$\lambda_x(\nabla_{E_x}(T_r Y_{\overline{H}})) =
\eta_{\iota(x)}(d\iota_x(T_r(x) Y_{\overline{H}}(x)))$. -/
theorem prop53_rad_component_repaired [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y_H) x)
    (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y) :
    H.radForm x (H.inducedConn covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x (H.radSec x)) =
      SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x))) := by
  have hTY := ((contMDiff_newtonTransN H covAmb r).mdifferentiable (by simp) x).clm_bundle_apply hY
  have hTYscr (y : M) := screenProj_newtonTransN_of_mem_screen H SAmb covAmb hSSNM r (hYscr y)
  have hC := H.screenSecondFFC_apply_of_mdiffAt covAmb hTY (H.radSec x)
  rw [show (fun y ↦ H.screenProj y (newtonTransN H covAmb y r (Y_H y))) =
      fun y ↦ newtonTransN H covAmb y r (Y_H y) from funext hTYscr] at hC
  rw [← hC, ← hTYscr x, hSAC.secondFFC_eq x (H.radSec x) (newtonTransN H covAmb x r (Y_H x)),
    H.secondFFB_radSec_left_of_ssnm hSSNM, mul_zero, zero_add, H.radForm_radSec, one_mul, hTYscr x]

/-- **Status of literal Eq. `(5.4)`**: the paper's literal RHS $(-1)^r S_r
\eta(d\iota Y_{\overline{H}})$ always vanishes since $\eta \circ \overline{H} = 0$, so literal
Eq. `(5.4)` holds iff $\eta_{\iota(x)}(d\iota_x(T_r(x) Y_{\overline{H}}(x))) = 0$. -/
theorem prop53_rad_component_literal_of_zero [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hY : MDiffAt (T% Y_H) x) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : mfderiv I J H.imm x (Y_H x) = SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (X' x)) :
    (-1 : ℝ) ^ r * meanCurvN H covAmb x r *
        SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) = 0 ∧
      (H.radForm x (H.inducedConn covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x
          (H.radSec x)) = (-1 : ℝ) ^ r * meanCurvN H covAmb x r *
          SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) ↔
        SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x))) = 0) := by
  have hη0 : SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) = 0 := by
    rw [hYeq, SAmb.η_nearlyCosymplecticOp]
  refine ⟨by rw [hη0, mul_zero], ?_⟩
  rw [prop53_rad_component_repaired hSSNM hSAC r hY hYscr, hη0, mul_zero]

/-- **Algebraic source of the Eq. `(5.4)` discrepancy** at order `r = 1`:
$T_1(x) u = (-1)^1 S_1(x) u \iff A_N u = 0$, and
$\eta(d\iota(T_1 u)) = \varphi\,\eta(d\iota(A_E^* u))$ whenever $\eta(d\iota u) = 0$. -/
theorem prop53_discrepancy_one (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (u : TangentSpace I x) :
    (newtonTransN H covAmb x 1 u = ((-1 : ℝ) ^ 1 * meanCurvN H covAmb x 1) • u ↔
      H.shapeN covAmb x u = 0) ∧
      (SAmb.η (H.imm x) (mfderiv I J H.imm x u) = 0 →
        SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x 1 u)) =
          φ x * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeEStar covAmb x u))) := by
  have hT1 : newtonTransN H covAmb x 1 u =
      ((-1 : ℝ) ^ 1 * meanCurvN H covAmb x 1) • u + H.shapeN covAmb x u := by
    rw [newtonTransN_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, newtonTransN_zero, ContinuousLinearMap.id_apply]
  refine ⟨by rw [hT1, add_eq_left], fun hη ↦ ?_⟩
  rw [hT1, hSAC.shapeN_eq_sub_reebA hSSNM x u, map_add, map_sub, map_smul, map_smul, map_smul,
    map_add, map_sub, map_smul, map_smul, map_smul, hη]; simp

/-- **Exact Proposition 5.3, Eq. `(5.5)`** (100% literally true as stated in
`arXiv:1608.02516`). -/
theorem prop53_screen_component_exact [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : mfderiv I J H.imm x (Y_H x) = SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (X' x))
    {Z : TangentSpace I x} (hZ : H.screenProj x Z = Z) :
    H.inducedMetric x (H.inducedConn covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x Z) Z =
      H.inducedMetric x (Y_H x)
          (H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y r) x Z Z) +
        H.inducedMetric x
          (H.screenConnOp covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x Z) Z -
        H.inducedMetric x (Y_H x)
          (H.screenCovDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y r) x Z Z) -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) *
          H.inducedMetric x Z (newtonTransN H covAmb x r Z) +
        (-1 : ℝ) ^ r * meanCurvN H covAmb x r *
          SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) := by
  have hη0 : SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) = 0 := by
    rw [hYeq, SAmb.η_nearlyCosymplecticOp]
  have hTYscr (y : M) := screenProj_newtonTransN_of_mem_screen H SAmb covAmb hSSNM r (hYscr y)
  have hconn : H.inducedMetric x (H.screenConnOp covAmb
      (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x Z) Z = H.inducedMetric x (H.inducedConn covAmb
      (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x Z) Z := by
    rw [H.screenConnOp_def, show (fun y ↦ H.screenProj y (newtonTransN H covAmb y r (Y_H y))) =
      fun y ↦ newtonTransN H covAmb y r (Y_H y) from funext hTYscr, H.inducedMetric_screenProj_left]
  rw [hη0, hconn, ← H.inducedMetric_screenProj_right (u := Y_H x),
    screenProj_covDerivEndo_eq_screenCovDerivEndo
      ((contMDiff_newtonTransN H covAmb r).mdifferentiable (by simp) x)
      (fun y w hw ↦ screenProj_newtonTransN_of_mem_screen H SAmb covAmb hSSNM r hw)
      (by rw [newtonTransN_radSec H SAmb covAmb hSSNM hSAC x r, map_smul, H.screenProj_radSec,
        smul_zero]) Z Z hZ]; ring

end Proposition53

/-! ### 3. Theorems 5.4, 5.5, and 5.6 -/

section Theorems54To56

variable {H : HalfLightlikeSubmanifold I M J N gAmb}
  {SAmb : IndefiniteAlmostContactMetric J N gAmb}
  {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {φ : M → ℝ}

/-- **Simplified divergence identity**:
$\mathrm{div}^\nabla(T_r Y)(x) = \mathrm{div}^{\nabla^*}(T_r Y)(x) + \eta(d\iota(T_r Y))$. -/
theorem divInduced_newtonTransN_screen_eq [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (hYscr : ∀ y : M, H.screenProj y (Y y) = Y y) :
    H.divInduced covAmb (fun y ↦ newtonTransN H covAmb y r (Y y)) x =
      H.divScreen covAmb (fun y ↦ newtonTransN H covAmb y r (Y y)) x +
        SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y x))) := by
  rw [H.divInduced_eq_divScreen_add, prop53_rad_component_repaired hSSNM hSAC r hY hYscr]

private lemma contMDiff_phi_pow_newtonTransStar [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (φ y ^ r • newtonTransStar H covAmb y r)) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (hSAC.contMDiff_phi.pow r).smul_section (contMDiff_newtonTransStar H covAmb r)

private lemma inducedMetric_divEndo_phi_pow_newtonTransStar_eq [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) (x : M) (w : TangentSpace I x) :
    H.inducedMetric x (H.divEndoInduced covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x)
        w = H.inducedMetric x
      (H.divEndoScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) w :=
  inducedMetric_divEndoInduced_eq_divEndoScreen hSSNM
    ((contMDiff_phi_pow_newtonTransStar hSAC r).mdifferentiable (by simp) x)
    (((contMDiff_const (c := (-1 : ℝ) ^ r)).mul ((hSAC.contMDiff_phi.pow r).mul
      (contMDiff_meanCurvStar H covAmb r))).mdifferentiable (by simp) x)
    (fun y u hu ↦ by rw [smul_apply, map_smul, screenProj_newtonTransStar_of_mem_screen _ _ r hu])
    (fun y ↦ by rw [smul_apply, newtonTransStar_radSec_of_ssnm H hSSNM y r, smul_smul]; congr 1
                simp only [Pi.mul_apply]; ring) w

private lemma inducedMetric_divEndo_sacNewtonTransShift_eq [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞] (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) (x : M) (w : TangentSpace I x) :
    H.inducedMetric x (H.divEndoInduced covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x)
        w = H.inducedMetric x
      (H.divEndoScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) w :=
  inducedMetric_divEndoInduced_eq_divEndoScreen hSSNM
    ((contMDiff_sacNewtonTransShift hSSNM hSAC r).mdifferentiable (by simp) x)
    (((contMDiff_const (c := (-1 : ℝ) ^ r)).mul ((contMDiff_radEigCoeff H SAmb covAmb r).sub
      ((hSAC.contMDiff_phi.pow r).mul (contMDiff_meanCurvStar H covAmb r)))).mdifferentiable
      (by simp) x)
    (fun y u hu ↦ by rw [sacNewtonTransShift_eq_sub hSSNM hSAC y r, sub_apply, smul_apply, map_sub,
      map_smul, screenProj_newtonTransN_of_mem_screen H SAmb covAmb hSSNM r hu,
      screenProj_newtonTransStar_of_mem_screen H covAmb r hu])
    (fun y ↦ by rw [sacNewtonTransShift_eq_sub hSSNM hSAC y r, sub_apply, smul_apply,
      newtonTransN_radSec H SAmb covAmb hSSNM hSAC y r, newtonTransStar_radSec_of_ssnm H hSSNM y r,
      smul_smul, ← sub_smul]; congr 1; simp only [Pi.mul_apply]; ring) w

private lemma divScreen_newtonTransN_decomp [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y_H) x) :
    H.divScreen covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x =
      H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x +
        H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x := by
  rw [show (fun y ↦ newtonTransN H covAmb y r (Y_H y)) = fun y ↦ φ y ^ r •
      newtonTransStar H covAmb y r (Y_H y) + sacNewtonTransShift H SAmb covAmb φ y r (Y_H y) from
    funext fun y ↦ by rw [thm44_newtonTransN_eq hSSNM hSAC y r, add_apply, smul_apply]]
  exact divScreen_add (((contMDiff_phi_pow_newtonTransStar hSAC r).mdifferentiable (by simp) x
    ).clm_bundle_apply hY) (((contMDiff_sacNewtonTransShift hSSNM hSAC r).mdifferentiable
    (by simp) x).clm_bundle_apply hY)

/-- **Repaired Theorem 5.4 (`The1`, `main.tex` L679–697)**: exact decomposition of
$\mathrm{div}^\nabla(T_r Y_{\overline{H}})$ into $\varphi^r T_r^*$ and $\mathcal{N}_r^*$ pieces,
including the repaired radical contribution $+\eta(d\iota(T_r Y_{\overline{H}}))$. -/
theorem thm54_divInduced_newtonTransN_H [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hY : MDiffAt (T% Y_H) x) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : mfderiv I J H.imm x (Y_H x) = SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (X' x)) :
    H.divInduced covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y)) x =
      H.inducedMetric x
          (H.divEndoInduced covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) +
        H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) -
        H.inducedMetric x
          (H.divEndoScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) -
        H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) +
        H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x +
        H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x -
        φ x ^ r * SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) *
          LinearMap.trace ℝ (TangentSpace I x) (newtonTransStar H covAmb x r).toLinearMap -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) *
          LinearMap.trace ℝ (TangentSpace I x)
            (sacNewtonTransShift H SAmb covAmb φ x r).toLinearMap +
        (-1 : ℝ) ^ r * (Module.finrank ℝ E : ℝ) *
          SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) *
          (φ x ^ r * meanCurvStar H covAmb x r + sacMeanCurvShift H SAmb covAmb φ x r) +
        SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x))) := by
  rw [divInduced_newtonTransN_screen_eq hSSNM hSAC r hY hYscr,
    divScreen_newtonTransN_decomp hSSNM hSAC r hY,
    inducedMetric_divEndo_phi_pow_newtonTransStar_eq hSSNM hSAC r x (Y_H x),
    inducedMetric_divEndo_sacNewtonTransShift_eq hSSNM hSAC r x (Y_H x),
    show SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) = 0 by
      rw [hYeq, SAmb.η_nearlyCosymplecticOp]]; ring

/-- **Repaired Theorem 5.5 (`The2`, `main.tex` L698–727)**:
$\mathrm{div}^\nabla(T_r E)(x) = (-1)^r(E_x(S_r^{(0)}) - (\tau_x(E_x) + S_1^*(x)) S_r^{(0)}(x))$.
-/
theorem thm55_divInduced_newtonTransN_radSec [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) (x : M) :
    H.divInduced covAmb (fun y ↦ newtonTransN H covAmb y r (H.radSec y)) x =
      (-1 : ℝ) ^ r * (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
        (H.formTau covAmb x (H.radSec x) + meanCurvStar H covAmb x 1) *
          radEigCoeff H SAmb covAmb x r) := by
  let f : M → ℝ := fun y ↦ (-1 : ℝ) ^ r * radEigCoeff H SAmb covAmb y r
  have hf : MDiffAt f x :=
    ((contMDiff_const (c := (-1 : ℝ) ^ r)).mul (contMDiff_radEigCoeff H SAmb covAmb r)
    ).mdifferentiable (by simp) x
  have hE := H.contMDiff_radSec.mdifferentiable (by simp) x
  have hlin : (H.inducedConn covAmb (f • H.radSec) x).toLinearMap =
      ((mvfderiv I f x).toLinearMap - f x • (H.formTau covAmb x).toLinearMap).smulRight
        (H.radSec x) - f x • (H.shapeEStar covAmb x).toLinearMap := by
    ext u
    have hδ : H.formDelta covAmb x u = H.formTau covAmb x u := by
      rw [H.formDelta_eq_of_ssnm hSSNM x u, hSAC.reebTangent.reebB_eq_zero x, zero_mul, sub_zero]
    change H.inducedConn covAmb (f • H.radSec) x u = _
    rw [(H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz hE hf,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, H.rad_weingarten_eq, hδ]
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul]; module
  have hderiv : mvfderiv I f x (H.radSec x) =
      (-1 : ℝ) ^ r * mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) := by
    change mvfderiv I (((-1 : ℝ) ^ r) • fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) = _
    rw [TauCeti.mvfderiv_const_smul_field]; rfl
  rw [H.divInduced_def, show (fun y ↦ newtonTransN H covAmb y r (H.radSec y)) = f • H.radSec from
      funext fun y ↦ newtonTransN_radSec H SAmb covAmb hSSNM hSAC y r, hlin, map_sub, map_smul,
    LinearMap.trace_smulRight, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, smul_eq_mul, ← meanCurvStar_one,
    hderiv]; dsimp only [f]; ring

/-- **Theorem 5.5 specialization when $a = 0$**, showing the exact $-\varphi^r \tau(E)$ sign. -/
theorem thm55_of_reebA_eq_zero [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (hA : ∀ y : M, H.reebA SAmb y = 0)
    (r : ℕ) (x : M) :
    H.divInduced covAmb (fun y ↦ newtonTransN H covAmb y r (H.radSec y)) x =
      (-1 : ℝ) ^ r *
        ((-(φ x ^ r * H.formTau covAmb x (H.radSec x)) +
            mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) -
            φ x ^ r * meanCurvStar H covAmb x 1) * meanCurvStar H covAmb x r +
          φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x)) := by
  have hmul := congrArg (· (H.radSec x)) (mvfderiv_mul
    ((hSAC.contMDiff_phi.pow r).mdifferentiable (by simp) x)
    ((contMDiff_meanCurvStar H covAmb r).mdifferentiable (by simp) x))
  simp only [add_apply, smul_apply, smul_eq_mul] at hmul
  rw [thm55_divInduced_newtonTransN_radSec hSSNM hSAC r x,
    radEigCoeff_of_reebA_eq_zero_of_sac H SAmb covAmb hSSNM hSAC (hA x) r,
    show (fun y ↦ radEigCoeff H SAmb covAmb y r) =
        (fun y ↦ φ y ^ r) * (fun y ↦ meanCurvStar H covAmb y r) from
      funext fun y ↦ radEigCoeff_of_reebA_eq_zero_of_sac H SAmb covAmb hSSNM hSAC (hA y) r,
    hmul]; ring

/-- **Repaired Theorem 5.6 (`The3`, `main.tex` L729–745)**: sum of Theorems 5.4 and 5.5 for
$\mathrm{div}^\nabla(T_r(Y_{\overline{H}} + E))$. -/
theorem thm56_divInduced_newtonTransN_H_add_radSec [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hY : MDiffAt (T% Y_H) x) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : mfderiv I J H.imm x (Y_H x) = SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (X' x)) :
    H.divInduced covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y + H.radSec y)) x =
      H.inducedMetric x
          (H.divEndoInduced covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) +
        H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) -
        H.inducedMetric x
          (H.divEndoScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) -
        H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) +
        H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x +
        H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x +
        SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x))) +
        (-1 : ℝ) ^ r * (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
          (H.formTau covAmb x (H.radSec x) + meanCurvStar H covAmb x 1) *
            radEigCoeff H SAmb covAmb x r) := by
  have hTdiff := (contMDiff_newtonTransN H covAmb r).mdifferentiable (by simp) x
  rw [show (fun y ↦ newtonTransN H covAmb y r (Y_H y + H.radSec y)) =
      fun y ↦ newtonTransN H covAmb y r (Y_H y) + newtonTransN H covAmb y r (H.radSec y) from
    funext fun y ↦ map_add _ _ _, divInduced_add (hTdiff.clm_bundle_apply hY)
      (hTdiff.clm_bundle_apply (H.contMDiff_radSec.mdifferentiable (by simp) x)),
    thm54_divInduced_newtonTransN_H hSSNM hSAC r hY hYscr hYeq,
    thm55_divInduced_newtonTransN_radSec hSSNM hSAC r x,
    show SAmb.η (H.imm x) (mfderiv I J H.imm x (Y_H x)) = 0 by
      rw [hYeq, SAmb.η_nearlyCosymplecticOp]]; ring

end Theorems54To56

/-! ### 4. Concrete Disproofs of Literal Theorem 5.5 -/

section Theorem55Disproof

private def pr3' (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private lemma coneModel5HalfLightlike_radSec_eq (x : Fin 3 → ℝ) :
    coneModel5HalfLightlike.radSec x = ![1, 0, 0] := by
  have h0 : (coneModel5HalfLightlike.radSec x : Fin 3 → ℝ) 0 = 1 := by
    have h := coneModel5HalfLightlike.radForm_radSec x; rwa [coneModel5HalfLightlike_radForm] at h
  have hscr := coneModel5HalfLightlike.screenProj_radSec x
  rw [coneModel5HalfLightlike_screenProj] at hscr
  exact funext fun | 0 => h0 | 1 => congrFun hscr 1 | 2 => congrFun hscr 2

/-- `coneModel5HalfLightlike` is a genuine SAC half-lightlike submanifold of
`(Fin 5 → ℝ, flatCosymplecticModel5)` under its SSNM connection with
$\varphi(x) = -\frac{1}{2} e^{-2 x_0}$ and $a = 0$. -/
theorem coneModel5HalfLightlike_isSAC :
    IsScreenAlmostConformal coneModel5HalfLightlike flatCosymplecticModel5
      (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
      (fun x : Fin 3 → ℝ ↦ -(1 / 2 * Real.exp (-2 * x 0))) := by
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  have hTan : IsReebTangent coneModel5HalfLightlike flatCosymplecticModel5 := by
    rw [isReebTangent_def]; intro x
    refine ⟨coneModel5HalfLightlike.reebScreen flatCosymplecticModel5 x, ?_⟩
    have hdec := coneModel5HalfLightlike.reeb_decomp_eq flatCosymplecticModel5 x
    rw [coneModel5HalfLightlike_reebA, coneModel5HalfLightlike_reebB, coneModel5HalfLightlike_reebE,
      zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at hdec; exact hdec.symm
  refine ⟨hTan, by rw [contMDiff_iff_contDiff]; exact (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (pr3' 0).contDiff))).neg, fun x ↦ neg_ne_zero.mpr (by positivity), ?_⟩
  rw [secondFFC_eq_iff_sub_reebA_of_ssnm _ _ hSSNM hTan]; intro x u
  rw [coneModel5HalfLightlike_reebA, zero_smul, sub_zero]
  exact (coneModel5HalfLightlike_sac_prop x u).2.2.2

private lemma trace_fin3_diag {x : Fin 3 → ℝ}
    (L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) (c : ℝ)
    (hL : ∀ u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x, L u = ![0, c * (u : Fin 3 → ℝ) 1, 0]) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) L.toLinearMap = c := by
  let L' : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := L.toLinearMap
  change LinearMap.trace ℝ (Fin 3 → ℝ) L' = c
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3)), Matrix.trace, Fin.sum_univ_three]
  have hdiag (i : Fin 3) : L' (Pi.single i (1 : ℝ)) i = if i = 1 then c else 0 := by
    rw [show L' (Pi.single i (1 : ℝ)) = ![0, c * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 1, 0] from
      hL (Pi.single i (1 : ℝ))]; fin_cases i <;> simp
  simp [hdiag]

private lemma mvfderiv_exp_linear (c : ℝ) (x : Fin 3 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ Real.exp (c * y 0)) x u =
      c * Real.exp (c * x 0) * (u : Fin 3 → ℝ) 0 := by
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (c * y 0))
      ((c * Real.exp (c * x 0)) • pr3' 0) x :=
    (((pr3' 0).hasFDerivAt.const_mul c).exp).congr_fderiv (by ext v; simp [pr3']; ring)
  change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (fun y : Fin 3 → ℝ ↦ Real.exp (c * y 0)) x u = _
  rw [mfderiv_eq_fderiv, hd.fderiv]; rfl

/-- **Disproof of literal Theorem 5.5 (`The2`, `main.tex` L698–727)** on two genuine SAC
$\overline{H}$-half-lightlike submanifolds of `(Fin 5 → ℝ, flatCosymplecticModel5)` under SSNM:
1. `coneModel5HalfLightlike` ($a = 0$, $\varphi = -\frac{1}{2} e^{-2x_0}$): true `div = 0 ≠ 1`.
2. `tiltedCone5HalfLightlike 1` ($a = 1$, $\varphi = -1$): $S_1^{(0)}(0) = -1 \neq -2 = S_1(0)$
   and true `div = 2 ≠ 3`. -/
theorem thm55_literal_disproof :
    let cov := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let litRHS (H : HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ)
        (Fin 5 → ℝ) flatCosymplecticMetric5) (φ : (Fin 3 → ℝ) → ℝ) : ℝ := (-1 : ℝ) ^ 1 *
      ((φ 0 ^ 1 * H.formTau cov 0 (H.radSec 0) +
          mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ φ y ^ 1) 0 (H.radSec 0) -
          φ 0 ^ 1 * meanCurvStar H cov 0 1) * meanCurvStar H cov 0 1 +
        (H.formTau cov 0 (H.radSec 0) - meanCurvStar H cov 0 1) *
          sacMeanCurvShift H flatCosymplecticModel5 cov φ 0 1 +
        φ 0 ^ 1 * mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ meanCurvStar H cov y 1) 0 (H.radSec 0) +
        mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
          (fun y ↦ sacMeanCurvShift H flatCosymplecticModel5 cov φ y 1) 0 (H.radSec 0))
    let H₁ := coneModel5HalfLightlike
    let φ₁ : (Fin 3 → ℝ) → ℝ := fun x ↦ -(1 / 2 * Real.exp (-2 * x 0))
    let H₂ := tiltedCone5HalfLightlike 1
    let φ₂ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -(1 / 2 * (1 + (1 : ℝ) ^ 2))
    IsScreenAlmostConformal H₁ flatCosymplecticModel5 cov φ₁ ∧
    IsHHalfLightlike H₁ flatCosymplecticModel5 flatCosymplecticLC5 ∧
    H₁.divInduced cov (fun y ↦ newtonTransN H₁ cov y 1 (H₁.radSec y)) 0 = 0 ∧ litRHS H₁ φ₁ = 1 ∧
    H₁.divInduced cov (fun y ↦ newtonTransN H₁ cov y 1 (H₁.radSec y)) 0 ≠ litRHS H₁ φ₁ ∧
    IsScreenAlmostConformal H₂ flatCosymplecticModel5 cov φ₂ ∧
    IsHHalfLightlike H₂ flatCosymplecticModel5 flatCosymplecticLC5 ∧
    radEigCoeff H₂ flatCosymplecticModel5 cov 0 1 ≠ meanCurvN H₂ cov 0 1 ∧
    H₂.divInduced cov (fun y ↦ newtonTransN H₂ cov y 1 (H₂.radSec y)) 0 = 2 ∧ litRHS H₂ φ₂ = 3 ∧
    H₂.divInduced cov (fun y ↦ newtonTransN H₂ cov y 1 (H₂.radSec y)) 0 ≠ litRHS H₂ φ₂ := by
  intro cov litRHS H₁ φ₁ H₂ φ₂
  have hSSNM := flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_flatCosymplecticLC5
  have hSAC₁ := coneModel5HalfLightlike_isSAC; have hSAC₂ := tiltedCone5HalfLightlike_isSAC 1
  have hS1c (x : Fin 3 → ℝ) : meanCurvStar H₁ cov x 1 = -1 := by
    rw [meanCurvStar_one]; exact trace_fin3_diag _ (-1) fun u ↦ by
      rw [coneModel5HalfLightlike_shapeEStar_ssnm]; simp; rfl
  have hS1t (x : Fin 3 → ℝ) : meanCurvStar H₂ cov x 1 = -Real.exp (-x 0) := by
    rw [meanCurvStar_one]; exact trace_fin3_diag _ (-Real.exp (-x 0)) fun u ↦ by
      rw [tiltedCone5HalfLightlike_shapeEStar_ssnm]; simp [neg_mul]; rfl
  have hφ₁_d : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ φ₁ y ^ 1) 0 (H₁.radSec 0) = 1 := by
    rw [show (fun y : Fin 3 → ℝ ↦ φ₁ y ^ 1) = (-(1 / 2 : ℝ)) • fun y ↦ Real.exp (-2 * y 0) from
      funext fun y ↦ by simp [φ₁, smul_eq_mul], TauCeti.mvfderiv_const_smul_field, smul_apply,
      smul_eq_mul, mvfderiv_exp_linear (-2), coneModel5HalfLightlike_radSec_eq]; norm_num
  have hS₁_d : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ meanCurvStar H₁ cov y 1) 0 (H₁.radSec 0) = 0 := by
    rw [show (fun y ↦ meanCurvStar H₁ cov y 1) = fun _ ↦ (-1 : ℝ) from funext hS1c,
      mvfderiv_const, zero_apply]
  have hJ₁_d : mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ sacMeanCurvShift H₁ flatCosymplecticModel5 cov φ₁ y 1) 0 (H₁.radSec 0) = 0 := by
    rw [show (fun y ↦ sacMeanCurvShift H₁ flatCosymplecticModel5 cov φ₁ y 1) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ sacMeanCurvShift_of_reebA_eq_zero _ _ _ _ (coneModel5HalfLightlike_reebA y) 1,
      mvfderiv_const, zero_apply]
  have hdiv₁ : H₁.divInduced cov (fun y ↦ newtonTransN H₁ cov y 1 (H₁.radSec y)) 0 = 0 := by
    rw [thm55_of_reebA_eq_zero hSSNM hSAC₁ coneModel5HalfLightlike_reebA 1 0,
      coneModel5HalfLightlike_formTau_ssnm, hS1c, hφ₁_d, hS₁_d, coneModel5HalfLightlike_radSec_eq]
    norm_num [φ₁]
  have hlit₁ : litRHS H₁ φ₁ = 1 := by
    dsimp only [litRHS]; rw [coneModel5HalfLightlike_formTau_ssnm, hS1c, hφ₁_d, hS₁_d, hJ₁_d,
      sacMeanCurvShift_of_reebA_eq_zero _ _ _ _ (coneModel5HalfLightlike_reebA 0) 1,
      coneModel5HalfLightlike_radSec_eq]; norm_num [φ₁]
  have hrad₂ : radEigCoeff H₂ flatCosymplecticModel5 cov 0 1 = -1 := by
    rw [radEigCoeff_one_of_sac H₂ flatCosymplecticModel5 cov hSSNM hSAC₂ 0, hS1t,
      tiltedCone5HalfLightlike_reebA, Module.finrank_fin_fun ℝ]; norm_num
  have hmean₂ : meanCurvN H₂ cov 0 1 = -2 := by
    rw [prop41_meanCurvN_one hSSNM hSAC₂ 0, hS1t, tiltedCone5HalfLightlike_reebA,
      Module.finrank_fin_fun ℝ]; norm_num
  have hS₂_d : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ meanCurvStar H₂ cov y 1) 0 (H₂.radSec 0) = 1 := by
    rw [show (fun y : Fin 3 → ℝ ↦ meanCurvStar H₂ cov y 1) =
        (-1 : ℝ) • fun y ↦ Real.exp (-1 * y 0) from funext fun y ↦ by rw [hS1t]; simp [smul_eq_mul],
      TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul, mvfderiv_exp_linear (-1),
      tiltedCone5HalfLightlike_radSec]; norm_num
  have hR₂_d : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ radEigCoeff H₂ flatCosymplecticModel5 cov y 1) 0
      (H₂.radSec 0) = -1 := by
    have hmd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
        (fun y : Fin 3 → ℝ ↦ Real.exp (-1 * y 0)) 0 :=
      (((pr3' 0).hasFDerivAt.const_mul (-1)).exp).differentiableAt.mdifferentiableAt
    rw [show (fun y : Fin 3 → ℝ ↦ radEigCoeff H₂ flatCosymplecticModel5 cov y 1) =
        (fun y ↦ Real.exp (-1 * y 0)) + fun _ ↦ (-2 : ℝ) from funext fun y ↦ by
        rw [radEigCoeff_one_of_sac H₂ flatCosymplecticModel5 cov hSSNM hSAC₂ y, hS1t,
          tiltedCone5HalfLightlike_reebA, Module.finrank_fin_fun ℝ]
        simp only [Pi.add_apply]; norm_num; ring,
      mvfderiv_add hmd (mdifferentiableAt_const (c := (-2 : ℝ))), add_apply, mvfderiv_const,
      zero_apply, add_zero, mvfderiv_exp_linear (-1), tiltedCone5HalfLightlike_radSec]; norm_num
  have hJ₂_d : mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ sacMeanCurvShift H₂ flatCosymplecticModel5 cov φ₂ y 1) 0 (H₂.radSec 0) = 0 := by
    rw [show (fun y ↦ sacMeanCurvShift H₂ flatCosymplecticModel5 cov φ₂ y 1) = fun _ ↦ (-3 : ℝ) from
      funext fun y ↦ by rw [sacMeanCurvShift_one, Module.finrank_fin_fun ℝ,
        tiltedCone5HalfLightlike_reebA]; norm_num, mvfderiv_const, zero_apply]
  have hdiv₂ : H₂.divInduced cov (fun y ↦ newtonTransN H₂ cov y 1 (H₂.radSec y)) 0 = 2 := by
    rw [thm55_divInduced_newtonTransN_radSec hSSNM hSAC₂ 1 0, hR₂_d,
      tiltedCone5HalfLightlike_formTau_ssnm, hS1t, hrad₂]; norm_num
  have hlit₂ : litRHS H₂ φ₂ = 3 := by
    dsimp only [litRHS]; rw [tiltedCone5HalfLightlike_formTau_ssnm, hS1t, sacMeanCurvShift_one,
      Module.finrank_fin_fun ℝ, tiltedCone5HalfLightlike_reebA, hS₂_d, hJ₂_d,
      show (fun y : Fin 3 → ℝ ↦ φ₂ y ^ 1) = fun _ ↦ φ₂ 0 ^ 1 from rfl, mvfderiv_const, zero_apply]
    norm_num [φ₂]
  exact ⟨hSAC₁, isHHalfLightlike_of_isCosymplectic H₁ _ isCosymplectic_flatCosymplecticModel5,
    hdiv₁, hlit₁, by rw [hdiv₁, hlit₁]; norm_num,
    hSAC₂, isHHalfLightlike_of_isCosymplectic H₂ _ isCosymplectic_flatCosymplecticModel5,
    by rw [hrad₂, hmean₂]; norm_num, hdiv₂, hlit₂, by rw [hdiv₂, hlit₂]; norm_num⟩

end Theorem55Disproof

/-! ### 5. Compact Minkowski Integration: Theorem 5.7 and Corollaries 5.8–5.9 -/

section CompactMinkowski

variable {H : HalfLightlikeSubmanifold I M J N gAmb}
  {SAmb : IndefiniteAlmostContactMetric J N gAmb}
  {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {φ : M → ℝ}
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]

omit [I.Boundaryless] [T2Space N] in
private lemma int_vol {f : M → ℝ} (hf : Continuous f) : Integrable f H.volumeMeasure := by
  rw [H.volumeMeasure_def]; exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [TopologicalSpace M] [T2Space M] in
private lemma int_add_fn {μ : Measure M} {f g : M → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f + g) x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add hf hg

omit [TopologicalSpace M] [T2Space M] in
private lemma int_sub_fn {μ : Measure M} {f g : M → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f - g) x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := integral_sub hf hg

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [I.Boundaryless] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space N] in
private lemma cont_eta {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    Continuous (fun x ↦ SAmb.η (H.imm x) (mfderiv I J H.imm x (V x))) := by
  have hξ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (SAmb.ξ (H.imm x))) :=
    (Bundle.Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
      ⟨contMDiff_id, SAmb.contMDiff_ξ_section.comp H.imm.contMDiff⟩
  simpa only [SAmb.apply_ξ_left] using
    (H.contMDiff_gAmb_apply hξ (H.contMDiff_mfderiv_section hV)).continuous

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma cont_tau {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    Continuous (fun x ↦ H.formTau covAmb x (V x)) :=
  (show ContMDiff I 𝓘(ℝ) ∞ _ from fun x ↦ by
    simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp
      ((H.contMDiff_formTau covAmb).clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hV x)).2
  ).continuous

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma cont_indConn {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (H.inducedConn covAmb V y)) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact contMDiffOn_univ.mp (((H.inducedConn covAmb).contMDiffCovariantDerivativeOn_of_isOpen
    isOpen_univ).contMDiff (show CMDiff (∞ + 1) (T% V) by simpa using hV).contMDiffOn)

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma cont_divInd {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    Continuous (fun x ↦ H.divInduced covAmb V x) := by
  simpa only [H.divInduced_def, ← higherMeanCurv_one] using (contMDiff_higherMeanCurv_section
    (fun y ↦ H.inducedConn covAmb V y) le_rfl (cont_indConn hV) 1).continuous

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma cont_divScr {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    Continuous (fun x ↦ H.divScreen covAmb V x) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hr := (cont_indConn (H := H) (covAmb := covAmb) hV).clm_bundle_apply H.contMDiff_radSec
  rw [show (fun y ↦ H.divScreen covAmb V y) = fun y ↦ H.divInduced covAmb V y -
      H.radForm y (H.inducedConn covAmb V y (H.radSec y)) from
    funext fun y ↦ by linarith [H.divInduced_eq_divScreen_add covAmb V y]]
  exact (cont_divInd hV).sub (show ContMDiff I 𝓘(ℝ) ∞ _ from fun x ↦ by
    simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp
      (H.contMDiff_radForm.clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hr x)).2).continuous

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma cont_T_pair (r : ℕ) {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% (fun y : M ↦ newtonTransN H covAmb y r (V y))) ∧
      CMDiff ∞ (T% (fun y : M ↦ newtonTransN H covAmb y r (V y + H.radSec y))) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ⟨(contMDiff_newtonTransN H covAmb r).clm_bundle_apply hV,
    (contMDiff_newtonTransN H covAmb r).clm_bundle_apply (hV.add_section H.contMDiff_radSec)⟩

omit [I.Boundaryless] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] in
private lemma int_divEndo_eq {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {Y : Π y : M, TangentSpace I y} (hpt : ∀ x, H.inducedMetric x (H.divEndoInduced covAmb T x)
      (Y x) = H.inducedMetric x (H.divEndoScreen covAmb T x) (Y x)) :
    ∫ x, H.inducedMetric x (H.divEndoInduced covAmb T x) (Y x) ∂H.volumeMeasure =
      ∫ x, H.inducedMetric x (H.divEndoScreen covAmb T x) (Y x) ∂H.volumeMeasure :=
  congrArg (fun g ↦ ∫ x, g x ∂H.volumeMeasure) (funext hpt)

/-- **Repaired Theorem 5.7 (`The4`, `main.tex` L751–775)**: compact Minkowski-type integral formula
with exact SSNM Stokes flux and clean cancellation of the $\tau(E) S_r^{(0)}$ terms. -/
theorem thm57_compact_minkowski_repaired
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)}
    (hY : CMDiff ∞ (T% Y_H)) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : ∀ y : M,
      mfderiv I J H.imm y (Y_H y) = SAmb.nearlyCosymplecticOp cov₀ (H.imm y) (X' y)) :
    (-1 : ℝ) ^ (r + 1) *
        ∫ x, (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
          meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r) ∂H.volumeMeasure =
      ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure +
        ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) ∂H.volumeMeasure -
        ∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure -
        ∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, (H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x)) -
          ((Module.finrank ℝ E : ℝ) - 1) * SAmb.η (H.imm x)
            (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x)))) ∂H.volumeMeasure := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨hTYH, hTY⟩ := cont_T_pair (H := H) (covAmb := covAmb) r hY
  let f5 x := H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x
  let f6 x := H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x
  let f7 x := H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x)) -
    ((Module.finrank ℝ E : ℝ) - 1) *
      SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x)))
  let f8 x := (Module.finrank ℝ E : ℝ) *
    SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x + H.radSec x))) -
    H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x + H.radSec x))
  let f9 x := H.divInduced covAmb (fun y ↦ newtonTransN H covAmb y r (Y_H y + H.radSec y)) x
  have hI5 : Integrable f5 H.volumeMeasure :=
    int_vol (cont_divScr ((contMDiff_phi_pow_newtonTransStar hSAC r).clm_bundle_apply hY))
  have hI6 : Integrable f6 H.volumeMeasure :=
    int_vol (cont_divScr ((contMDiff_sacNewtonTransShift hSSNM hSAC r).clm_bundle_apply hY))
  have hI7 : Integrable f7 H.volumeMeasure :=
    int_vol ((cont_tau hTYH).sub (continuous_const.mul (cont_eta (SAmb := SAmb) hTYH)))
  have hI8 : Integrable f8 H.volumeMeasure :=
    int_vol ((continuous_const.mul (cont_eta (SAmb := SAmb) hTY)).sub (cont_tau hTY))
  have hI9 : Integrable f9 H.volumeMeasure := int_vol (cont_divInd hTY)
  rw [int_divEndo_eq (fun x ↦ inducedMetric_divEndo_phi_pow_newtonTransStar_eq hSSNM hSAC r x _),
    int_divEndo_eq (fun x ↦ inducedMetric_divEndo_sacNewtonTransShift_eq hSSNM hSAC r x _),
    ← integral_const_mul,
    show (fun x ↦ (-1 : ℝ) ^ (r + 1) * (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x
        (H.radSec x) - meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r)) =
        fun x ↦ ((f5 + f6 + f7) + (f8 - f9)) x from funext fun x ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, f5, f6, f7, f8, f9]
      rw [map_add, map_add, map_add, map_add, newtonTransN_radSec H SAmb covAmb hSSNM hSAC x r,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← H.reebB_apply,
        hSAC.reebTangent.reebB_eq_zero x, mul_zero, add_zero,
        thm56_divInduced_newtonTransN_H_add_radSec hSSNM hSAC r
          (hY.mdifferentiable (by simp) x) hYscr (hYeq x),
        inducedMetric_divEndo_phi_pow_newtonTransStar_eq hSSNM hSAC r x (Y_H x),
        inducedMetric_divEndo_sacNewtonTransShift_eq hSSNM hSAC r x (Y_H x), pow_succ (-1 : ℝ)]
      ring,
    int_add_fn ((hI5.add hI6).add hI7) (hI8.sub hI9), int_sub_fn hI8 hI9,
    show ∫ x, f9 x ∂H.volumeMeasure = ∫ x, f8 x ∂H.volumeMeasure from
      H.integral_divInduced_of_ssnm hSSNM hTY,
    sub_self, add_zero, int_add_fn (hI5.add hI6) hI7, int_add_fn hI5 hI6]
  dsimp only [f5, f6, f7]; ring

/-- **Repaired cosymplectic specialization of Theorem 5.7 ($\overline{H} = 0$)**:
$\int_M \big(E(S_r^{(0)}) - S_1^* S_r^{(0)}\big)\, d\mu_M = 0$. -/
theorem thm57_cosymplectic_repaired (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ) :
    ∫ x, (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
      meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r) ∂H.volumeMeasure = 0 := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h0 : CMDiff ∞ (T% (0 : Π y : M, TangentSpace I y)) :=
    ((contMDiff_const (c := (0 : ℝ))).smul_section H.contMDiff_radSec).congr fun y ↦ by
      change TotalSpace.mk' E y (0 : TangentSpace I y) = TotalSpace.mk' E y ((0 : ℝ) • H.radSec y)
      rw [zero_smul]
  have hz : (-1 : ℝ) ^ (r + 1) * ∫ x, (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x
      (H.radSec x) - meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r)
      ∂H.volumeMeasure = 0 := by
    simpa only [Pi.zero_apply, map_zero, smul_zero, zero_apply,
      show (fun y : M ↦ (0 : TangentSpace I y)) = 0 from rfl, H.divScreen_zero, mul_zero,
      sub_zero, add_zero, integral_zero] using thm57_compact_minkowski_repaired (cov₀ := covAmb)
      hSSNM hSAC r (Y_H := 0) (X' := 0) h0 (fun y ↦ map_zero _) (fun y ↦ by simp)
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero (r + 1) (by norm_num))

/-- **Zero-flux specialization of Theorem 5.7**: recovers the paper's zero-flux shape (with
repaired $S_r^{(0)}$, $-\tau(E)$, and $+\eta(d\iota(T_r Y_{\overline{H}}))$). -/
theorem thm57_zero_flux {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)}
    (hY : CMDiff ∞ (T% Y_H)) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : ∀ y : M,
      mfderiv I J H.imm y (Y_H y) = SAmb.nearlyCosymplecticOp cov₀ (H.imm y) (X' y))
    (hflux : ∫ x, ((Module.finrank ℝ E : ℝ) *
        SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x + H.radSec x))) -
      H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x + H.radSec x))) ∂H.volumeMeasure = 0) :
    (-1 : ℝ) ^ (r + 1) *
        ∫ x, (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
          (H.formTau covAmb x (H.radSec x) + meanCurvStar H covAmb x 1) *
            radEigCoeff H SAmb covAmb x r) ∂H.volumeMeasure =
      ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure +
        ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) ∂H.volumeMeasure -
        ∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure -
        ∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x)))
          ∂H.volumeMeasure := by
  obtain ⟨hTYH, hTY⟩ := cont_T_pair (H := H) (covAmb := covAmb) r hY
  let gη x := SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x)))
  let gτ x := H.formTau covAmb x (H.radSec x) * radEigCoeff H SAmb covAmb x r
  let gfl x := (Module.finrank ℝ E : ℝ) *
    SAmb.η (H.imm x) (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x + H.radSec x))) -
    H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x + H.radSec x))
  let g1 x := mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
    meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r
  have hIη : Integrable gη H.volumeMeasure := int_vol (cont_eta (SAmb := SAmb) hTYH)
  have hIτ : Integrable gτ H.volumeMeasure :=
    int_vol ((cont_tau H.contMDiff_radSec).mul (contMDiff_radEigCoeff H SAmb covAmb r).continuous)
  have hIfl : Integrable gfl H.volumeMeasure :=
    int_vol ((continuous_const.mul (cont_eta (SAmb := SAmb) hTY)).sub (cont_tau hTY))
  have hI1 : Integrable g1 H.volumeMeasure := int_vol (((((contMDiff_radEigCoeff H SAmb covAmb
    r).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp H.contMDiff_radSec).continuous).sub
    ((contMDiff_meanCurvStar H covAmb 1).continuous.mul
      (contMDiff_radEigCoeff H SAmb covAmb r).continuous))
  have h57 := thm57_compact_minkowski_repaired hSSNM hSAC r hY hYscr hYeq
  change _ = _ + ∫ x, (H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x)) -
    ((Module.finrank ℝ E : ℝ) - 1) * gη x) ∂H.volumeMeasure at h57
  rw [show (fun x ↦ H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x)) -
        ((Module.finrank ℝ E : ℝ) - 1) * gη x) = fun x ↦ ((gη - ((-1 : ℝ) ^ r) • gτ) - gfl) x from
      funext fun x ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gη, gτ, gfl]
        rw [map_add, map_add, map_add, map_add, newtonTransN_radSec H SAmb covAmb hSSNM hSAC x r,
          map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← H.reebB_apply,
          hSAC.reebTangent.reebB_eq_zero x, mul_zero, add_zero]; ring,
    int_sub_fn (hIη.sub (hIτ.smul _)) hIfl, hflux, sub_zero, int_sub_fn hIη (hIτ.smul _),
    show ∫ x, ((-1 : ℝ) ^ r • gτ) x ∂H.volumeMeasure = (-1 : ℝ) ^ r * ∫ x, gτ x ∂H.volumeMeasure
      from by simpa [smul_eq_mul] using integral_const_mul ((-1 : ℝ) ^ r) gτ] at h57
  rw [show (fun x ↦ mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
      (H.formTau covAmb x (H.radSec x) + meanCurvStar H covAmb x 1) *
        radEigCoeff H SAmb covAmb x r) = fun x ↦ (g1 - gτ) x from funext fun x ↦ by
      simp only [Pi.sub_apply, g1, gτ]; ring, int_sub_fn hI1 hIτ, mul_sub]
  have hsign : (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) := by rw [pow_succ]; ring
  rw [hsign] at h57 ⊢; linarith

/-- **Repaired Corollary 5.8 (`Theo1`, `main.tex` L776–783)**: compact Minkowski formula when
$\xi \in \Gamma(S(TM))$ ($a = 0$, so $J_r^* = 0$, $\mathcal{N}_r^* = 0$,
$S_r^{(0)} = \varphi^r S_r^*$). -/
theorem cor58_compact_reeb_in_screen {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hScr : ∀ y : M, H.screenProj y (H.ambientTanProj y (SAmb.ξ (H.imm y))) =
      H.ambientTanProj y (SAmb.ξ (H.imm y))) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)}
    (hY : CMDiff ∞ (T% Y_H)) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : ∀ y : M,
      mfderiv I J H.imm y (Y_H y) = SAmb.nearlyCosymplecticOp cov₀ (H.imm y) (X' y)) :
    (-1 : ℝ) ^ (r + 1) *
        ∫ x, ((mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) -
            φ x ^ r * meanCurvStar H covAmb x 1) * meanCurvStar H covAmb x r +
          φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x))
          ∂H.volumeMeasure =
      ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure -
        ∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, (H.formTau covAmb x (φ x ^ r • newtonTransStar H covAmb x r (Y_H x)) -
          ((Module.finrank ℝ E : ℝ) - 1) * SAmb.η (H.imm x) (mfderiv I J H.imm x
            (φ x ^ r • newtonTransStar H covAmb x r (Y_H x)))) ∂H.volumeMeasure := by
  have hA := (isReebInScreen_iff_reebA_eq_zero hSAC.reebTangent).mp hScr
  have h57 := thm57_compact_minkowski_repaired hSSNM hSAC r hY hYscr hYeq
  rw [show (fun x ↦ mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
        meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r) = fun x ↦
        (mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) - φ x ^ r * meanCurvStar H covAmb x 1) *
          meanCurvStar H covAmb x r +
        φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) from
      funext fun x ↦ by
        have h' := mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0))
          ((thm55_divInduced_newtonTransN_radSec hSSNM hSAC r x).symm.trans
            (thm55_of_reebA_eq_zero hSSNM hSAC hA r x))
        rw [radEigCoeff_of_reebA_eq_zero_of_sac H SAmb covAmb hSSNM hSAC (hA x) r] at h' ⊢
        linarith,
    int_divEndo_eq (fun x ↦ inducedMetric_divEndo_sacNewtonTransShift_eq hSSNM hSAC r x _),
    show (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) = 0 from funext fun y ↦ by
      rw [sacNewtonTransShift_of_reebA_eq_zero H SAmb covAmb φ (hA y) r]; rfl] at h57
  simp only [H.divScreen_zero, integral_zero, add_zero,
    show ∀ x, newtonTransN H covAmb x r (Y_H x) = φ x ^ r • newtonTransStar H covAmb x r (Y_H x)
      from fun x ↦ by rw [newtonTransN_eq_of_reeb_in_screen hSSNM hSAC hScr x r, smul_apply]
    ] at h57; linarith

/-- **Repaired Corollary 5.9 (`main.tex` L785–793)**: compact Minkowski formula when
$\mathrm{div}^\nabla(T_r) \in \Gamma(TM^\perp)$
($g_x(\mathrm{div}^\nabla(T_r)(x), Y_{\overline{H}}(x)) = 0$), dropping the $\mathrm{div}^\nabla$
integrals on the right-hand side. -/
theorem cor59_compact_div_perp {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (r : ℕ)
    {Y_H : Π y : M, TangentSpace I y} {X' : Π y : M, TangentSpace J (H.imm y)}
    (hY : CMDiff ∞ (T% Y_H)) (hYscr : ∀ y : M, H.screenProj y (Y_H y) = Y_H y)
    (hYeq : ∀ y : M,
      mfderiv I J H.imm y (Y_H y) = SAmb.nearlyCosymplecticOp cov₀ (H.imm y) (X' y))
    (hdivPerp : ∀ x : M, H.inducedMetric x
      (H.divEndoInduced covAmb (fun y ↦ newtonTransN H covAmb y r) x) (Y_H x) = 0) :
    (-1 : ℝ) ^ (r + 1) *
        ∫ x, (mvfderiv I (fun y ↦ radEigCoeff H SAmb covAmb y r) x (H.radSec x) -
          meanCurvStar H covAmb x 1 * radEigCoeff H SAmb covAmb x r) ∂H.volumeMeasure =
      -∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure -
        ∫ x, H.inducedMetric x (H.divEndoScreen covAmb
          (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, H.divScreen covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r (Y_H y)) x
          ∂H.volumeMeasure +
        ∫ x, (H.formTau covAmb x (newtonTransN H covAmb x r (Y_H x)) -
          ((Module.finrank ℝ E : ℝ) - 1) * SAmb.η (H.imm x)
            (mfderiv I J H.imm x (newtonTransN H covAmb x r (Y_H x)))) ∂H.volumeMeasure := by
  have hsum0 : ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
      (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) ∂H.volumeMeasure +
      ∫ x, H.inducedMetric x (H.divEndoInduced covAmb
        (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) ∂H.volumeMeasure = 0 := by
    rw [show (fun x ↦ H.inducedMetric x (H.divEndoInduced covAmb
          (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x)) = fun x ↦ -H.inducedMetric x
          (H.divEndoInduced covAmb (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) from
      funext fun x ↦ by
        have hadd := divEndoInduced_add (H := H) (covAmb := covAmb) (x := x)
          (contMDiff_phi_pow_newtonTransStar hSAC r) (contMDiff_sacNewtonTransShift hSSNM hSAC r)
        rw [show (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r +
            sacNewtonTransShift H SAmb covAmb φ y r) = fun y ↦ newtonTransN H covAmb y r from
          funext fun y ↦ (thm44_newtonTransN_eq hSSNM hSAC y r).symm] at hadd
        have h0 : H.inducedMetric x (H.divEndoInduced covAmb
            (fun y ↦ φ y ^ r • newtonTransStar H covAmb y r) x) (Y_H x) +
            H.inducedMetric x (H.divEndoInduced covAmb
              (fun y ↦ sacNewtonTransShift H SAmb covAmb φ y r) x) (Y_H x) = 0 := by
          rw [← add_apply, ← map_add, ← hadd, hdivPerp x]
        linarith, integral_neg, neg_add_cancel]
  linarith [thm57_compact_minkowski_repaired hSSNM hSAC r hY hYscr hYeq, hsum0]

end CompactMinkowski

end Section5Setup

end Papers.arxiv_1608_02516
