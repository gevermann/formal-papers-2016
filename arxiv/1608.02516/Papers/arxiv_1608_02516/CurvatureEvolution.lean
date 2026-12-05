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

public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeCurvature
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeDivergence
public import Papers.arxiv_1608_02516.FundamentalSAC
public import Papers.arxiv_1608_02516.KenmotsuExamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Evolution and Divergence Formulas on SAC Half-Lightlike Submanifolds (Section 4.2)

This module formalizes Section 4.2 of Massamba–Ssekajja (`arXiv:1608.02516v1`):

1. **Proposition 4.9 intermediate identities and exact repair**:
   - `eq411_inducedMetric_divEndoInduced_newtonTransN` (Eq. `(4.14)`),
   - `eq413_covDeriv_shapeN_swap_of_ssnm` (Eqs. `(4.15)–(4.16)`, exact),
   - `prop49_exact`: exact Weingarten-commutator divergence identity for `newtonTransN` ($T_r$)
     retaining ambient curvature $-\Pi(\overline{R}(d\iota Z_i, d\iota X) N)$, induced SSNM torsion,
     $\tau$, $\rho$, and $\lambda(T_{r-1} E)\, X(a)$,
   - `prop49_literal_disproof`: refutation of literal Proposition 4.9 (Eq. `(4.13)`) on
     `ssnmHelixHalfLightlike` in `flatCosymplecticModel5` under its SSNM connection.
2. **Theorem 4.10 radical evolution law**:
   - `thm410_exact`: general-curvature radical evolution law for $E(S_r)$,
   - `thm410_spaceForm`: specialization under `IsConstantCurvature covAmb gAmb c` and $\rho = 0$.
3. **Corollary 4.11, Eq. `(4.19)`, and Duggal–Sahin Theorem 4.5 recovery**:
   - `cor411_spaceForm_eq`, `cor411_spaceForm_iff`, `cor411_spaceForm_iff_one`,
   - `cor411_ode_of_meanCurvStar_pred_eq_zero` (algebraic vanishing of the $c$-coefficient when
     $(n + 1 - r) S_{r-1}^* = 0$; note that under an SSNM connection in ambient dimension $\ge 3$,
     `IsConstantCurvature covAmb gAmb c` itself forces $c = 0$),
   - `eq419_eigenvalue_ode` (Eq. `(4.19)`), `duggal_sahin_thm45_iff`, `duggal_sahin_thm45_ode`.

All declarations live in `namespace Papers.arxiv_1608_02516` under standard Lean axioms.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Function Manifold TauCeti.Manifold
  VectorField
open HalfLightlikeSubmanifold IndefiniteAlmostContactMetric
open scoped BigOperators ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1608_02516

section ConstantCurvatureDef

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J : ModelWithCorners ℝ F F}
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold J ∞ N] [T2Space N]

/-- **Semi-Riemannian space-form curvature condition** (`arXiv:1608.02516`, Eq. `(4.18)`):
$\overline{R}_x(u, v) w = c\,(\overline{g}_x(v, w)\, u - \overline{g}_x(u, w)\, v)$ for all
$x \in N$ and $u, v, w \in T_x N$. -/
def IsConstantCurvature
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covAmb ∞]
    (gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)) (c : ℝ) : Prop :=
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  ∀ (x : N) (u v w : TangentSpace J x),
    covAmb.curvatureTensor x u v w = c • (gAmb x v w • u - gAmb x u w • v)

theorem isConstantCurvature_def
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covAmb ∞]
    (gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)) (c : ℝ) :
    IsConstantCurvature covAmb gAmb c ↔
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
       ∀ (x : N) (u v w : TangentSpace J x),
         covAmb.curvatureTensor x u v w = c • (gAmb x v w • u - gAmb x u w • v)) := Iff.rfl

@[simp, grind =] theorem isConstantCurvature_iff
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covAmb ∞]
    (gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)) (c : ℝ) :
    IsConstantCurvature covAmb gAmb c ↔
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
       ∀ (x : N) (u v w : TangentSpace J x),
         covAmb.curvatureTensor x u v w = c • (gAmb x v w • u - gAmb x u w • v)) := Iff.rfl

end ConstantCurvatureDef

section Section42General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J : ModelWithCorners ℝ F F}
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  {H : HalfLightlikeSubmanifold I M J N gAmb}
  {SAmb : IndefiniteAlmostContactMetric J N gAmb}
  {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {φ : M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma finrank_ts (x : M) : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_const_mul' {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (c : ℝ) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ c * f y) x u = c * mvfderiv I f x u := by
  have heq : (fun y ↦ c * f y) = (fun _ : M ↦ c) * f := rfl
  rw [heq, mvfderiv_mul (mdifferentiableAt_const (c := c)) hf, mvfderiv_const]
  simp only [smul_apply, smul_zero, add_zero, smul_eq_mul]

/-- Eq. `(3.17)` for `shapeN`: $u(S_r) = (-1)^{r-1} \mathrm{tr}(T_{r-1} \circ (\nabla_u A_N))$. -/
theorem mvfderiv_meanCurvN [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (x : M) (u : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r) :
    mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x u =
      (-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ (TangentSpace I x)
        ((newtonTransN H covAmb x (r - 1)).toLinearMap ∘ₗ
          (H.covDerivEndo covAmb (H.shapeN covAmb) x u).toLinearMap) := by
  have h := mvfderiv_higherMeanCurv (H.inducedConn covAmb) (H.shapeN covAmb)
    ((H.contMDiff_shapeN covAmb).mdifferentiable (by simp) x) u hr
  simpa only [meanCurvN_def, newtonTransN_toLinearMap, H.covDerivEndo_def covAmb] using h

/-- Product-rule expansion of $u(S_r)$ on a SAC half-lightlike submanifold:
$u(S_r) = \varphi^r u(S_r^*) + u(\varphi^r) S_r^* + u(J_r^*)$. -/
theorem mvfderiv_meanCurvN_eq [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (x : M) (u : TangentSpace I x) (r : ℕ) :
    mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x u =
      φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x u +
        mvfderiv I (fun y ↦ φ y ^ r) x u * meanCurvStar H covAmb x r +
        mvfderiv I (fun y ↦ sacMeanCurvShift H SAmb covAmb φ y r) x u := by
  let fφ : M → ℝ := fun y ↦ φ y ^ r
  let fS : M → ℝ := fun y ↦ meanCurvStar H covAmb y r
  let fJ : M → ℝ := fun y ↦ sacMeanCurvShift H SAmb covAmb φ y r
  have hfun : (fun y ↦ meanCurvN H covAmb y r) = fφ * fS + fJ :=
    funext fun y ↦ prop42_meanCurvN_eq hSSNM hSAC y r
  have hφ : MDifferentiableAt I 𝓘(ℝ) fφ x :=
    (hSAC.contMDiff_phi.pow r).mdifferentiable (by simp) x
  have hS : MDifferentiableAt I 𝓘(ℝ) fS x :=
    (contMDiff_meanCurvStar H covAmb r).mdifferentiable (by simp) x
  have hJ : MDifferentiableAt I 𝓘(ℝ) fJ x :=
    (contMDiff_sacMeanCurvShift hSSNM hSAC r).mdifferentiable (by simp) x
  rw [hfun, mvfderiv_add (hφ.mul hS) hJ, add_apply, mvfderiv_mul hφ hS]
  simp only [add_apply, smul_apply, smul_eq_mul, fφ, fS, fJ]; ring

/-- Under SSNM, $\lambda_x(T_r u) = \lambda_x(T_r E_x)\,\lambda_x(u)$ for every $r \ge 0$ and
$u \in T_x M$. -/
theorem radForm_newtonTransN [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (x : M) (r : ℕ) (u : TangentSpace I x) :
    H.radForm x (newtonTransN H covAmb x r u) =
      H.radForm x (newtonTransN H covAmb x r (H.radSec x)) * H.radForm x u := by
  induction r with
  | zero => simp [H.radForm_radSec]
  | succ r ih =>
    simp only [newtonTransN_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul,
      H.radForm_shapeN_of_ssnm hSSNM, H.radForm_radSec, mul_one, ih]; ring

/-- On a SAC half-lightlike submanifold under SSNM, $T_r E_x = \lambda_x(T_r E_x)\, E_x$. -/
theorem newtonTransN_radSec_eq [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (r : ℕ) :
    newtonTransN H covAmb x r (H.radSec x) =
      H.radForm x (newtonTransN H covAmb x r (H.radSec x)) • H.radSec x := by
  induction r with
  | zero => simp [H.radForm_radSec]
  | succ r ih =>
    have hAN : H.shapeN covAmb x (H.radSec x) = -H.reebA SAmb x • H.radSec x :=
      hSAC.shapeN_radSec hSSNM x
    rw [newtonTransN_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    conv_lhs => rw [ih]
    rw [map_smul, hAN, smul_smul, ← add_smul, map_add, map_smul,
      H.radForm_radSec, H.radForm_shapeN_of_ssnm hSSNM, smul_eq_mul, mul_one]
    congr 1; ring

/-- On a SAC half-lightlike submanifold under SSNM, $T_r$ is self-adjoint with respect to
`H.inducedMetric`. -/
theorem inducedMetric_newtonTransN_symm [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (x : M) (r : ℕ) (u v : TangentSpace I x) :
    H.inducedMetric x (newtonTransN H covAmb x r u) v =
      H.inducedMetric x u (newtonTransN H covAmb x r v) := by
  have h := bilin_newtonTrans_symm (H.inducedMetric x).toBilinForm
    (fun y z ↦ hSAC.inducedMetric_shapeN_symm hSSNM x y z) r u v
  simpa only [newtonTransN_def, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.toBilinForm_apply] using h

/-- Exact radial evaluation of $\nabla_u A_N$:
$(\nabla_u A_N)(E_x) = -u(a)\,E_x + \varphi(x)\,(A_E^*)^2 u$. -/
theorem covDerivEndo_shapeN_radSec [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (u : TangentSpace I x) :
    H.covDerivEndo covAmb (H.shapeN covAmb) x u (H.radSec x) =
      -mvfderiv I (H.reebA SAmb) x u • H.radSec x +
        φ x • H.shapeEStar covAmb x (H.shapeEStar covAmb x u) := by
  have hAN_md := (H.contMDiff_shapeN covAmb).mdifferentiable (by simp) x
  have hE_md := H.contMDiff_radSec.mdifferentiable (by simp) x
  have ha_md := (H.contMDiff_reebA SAmb).mdifferentiable (by simp) x
  have hcomp : (fun y ↦ H.shapeN covAmb y (H.radSec y)) = (-H.reebA SAmb) • H.radSec :=
    funext fun y ↦ by
      change H.shapeN covAmb y (H.radSec y) = -H.reebA SAmb y • H.radSec y
      exact hSAC.shapeN_radSec hSSNM y
  have hleib := (H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz hE_md ha_md.neg
  rw [H.covDerivEndo_apply_of_mdiffAt covAmb hAN_md hE_md u, hcomp, hleib, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_neg, neg_apply,
    hSAC.shapeN_eq_sub_reebA hSSNM x (H.inducedConn covAmb H.radSec x u),
    H.rad_weingarten_eq covAmb x u, map_sub, map_neg, map_smul,
    H.shapeEStar_radSec_of_ssnm hSSNM x, smul_zero, sub_zero]
  simp only [Pi.neg_apply]
  module

/-- Vanishing of the radical contraction $g_x((\nabla_{E_x} A_N)(T_k E_x), X) = 0$. -/
theorem inducedMetric_covDerivEndo_shapeN_radSec_eq_zero [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (k : ℕ) (X : TangentSpace I x) :
    H.inducedMetric x
      (H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x)
        (newtonTransN H covAmb x k (H.radSec x))) X = 0 := by
  rw [newtonTransN_radSec_eq hSSNM hSAC x k, map_smul, covDerivEndo_shapeN_radSec hSSNM hSAC,
    H.shapeEStar_radSec_of_ssnm hSSNM x, map_zero, smul_zero, add_zero, map_smul, map_smul,
    smul_apply, smul_apply, H.inducedMetric_radSec_left, smul_zero, smul_zero]

private lemma covDerivEndo_add
    {T₁ T₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hT₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T₁ y)))
    (hT₂ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T₂ y)))
    (u v : TangentSpace I x) :
    H.covDerivEndo covAmb (fun y ↦ T₁ y + T₂ y) x u v =
      H.covDerivEndo covAmb T₁ x u v + H.covDerivEndo covAmb T₂ x u v := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hV := mdifferentiableAt_extend I E v
  have h1 := hT₁.mdifferentiable (by simp) x
  have h2 := hT₂.mdifferentiable (by simp) x
  have h12 : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T₁ y + T₂ y)) x :=
    (hT₁.add_section hT₂).mdifferentiable (by simp) x
  have hadd : (fun y ↦ (T₁ y + T₂ y) (extend E v y)) =
      (fun y ↦ T₁ y (extend E v y)) + fun y ↦ T₂ y (extend E v y) := funext fun _ ↦ rfl
  rw [H.covDerivEndo_apply_eq_extend covAmb h12 u v, H.covDerivEndo_apply_eq_extend covAmb h1 u v,
    H.covDerivEndo_apply_eq_extend covAmb h2 u v, hadd,
    (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add
      (h1.clm_bundle_apply hV) (h2.clm_bundle_apply hV),
    add_apply, add_apply]; abel

private lemma covDerivEndo_smul_id [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    {f : M → ℝ} {x : M} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (u v : TangentSpace I x) :
    H.covDerivEndo covAmb (fun y ↦ f y • ContinuousLinearMap.id ℝ (TangentSpace I y)) x u v =
      mvfderiv I f x u • v := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y))) := by
    simpa only [newtonTransN_zero] using contMDiff_newtonTransN H covAmb 0
  have hsmul : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (f y • ContinuousLinearMap.id ℝ (TangentSpace I y))) x :=
    (hf.smul_section hid).mdifferentiable (by simp) x
  have hV := mdifferentiableAt_extend I E v
  have hfun : (fun y ↦ (f y • ContinuousLinearMap.id ℝ (TangentSpace I y)) (extend E v y)) =
      f • extend E v := funext fun _ ↦ rfl
  rw [H.covDerivEndo_apply_eq_extend covAmb hsmul u v, hfun,
    (H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz hV (hf.mdifferentiable (by simp) x),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, extend_apply_self, smul_apply,
    ContinuousLinearMap.id_apply]; abel

private lemma covDerivEndo_comp
    {A B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x)
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (B y)) x)
    (u v : TangentSpace I x) :
    H.covDerivEndo covAmb (fun y ↦ (A y).comp (B y)) x u v =
      H.covDerivEndo covAmb A x u (B x v) + A x (H.covDerivEndo covAmb B x u v) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hV := mdifferentiableAt_extend I E v
  have hBV : MDiffAt (T% (fun y ↦ B y (extend E v y))) x := hB.clm_bundle_apply hV
  have hAB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y ((A y).comp (B y))) x :=
    hA.clm_bundle_comp hB
  have h1 := H.covDerivEndo_apply_eq_extend covAmb hAB u v
  have h2 := H.covDerivEndo_apply_of_mdiffAt covAmb hA hBV u
  have h3 := H.covDerivEndo_apply_eq_extend covAmb hB u v
  simp only [ContinuousLinearMap.comp_apply, extend_apply_self] at h1 h2 h3
  rw [h1, h2, h3, map_sub]; abel

private lemma trace_comp_eq_radForm_add_sum [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (k : ℕ)
    (L : TangentSpace I x →L[ℝ] TangentSpace I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((newtonTransN H covAmb x k).toLinearMap ∘ₗ L.toLinearMap) =
      H.radForm x (newtonTransN H covAmb x k (L (H.radSec x))) +
        ∑ i, ε i * H.inducedMetric x (newtonTransN H covAmb x k (b i)) (L (b i)) := by
  let B := H.screenRadBasis x b
  have hrepr_none (w : TangentSpace I x) : B.repr w none = H.radForm x w := by
    have hw : w = H.radForm x w • B none + ∑ i, (ε i * H.inducedMetric x w (b i)) • B (some i) := by
      rw [H.screenRadBasis_none, add_comm]
      conv_lhs => rw [H.eq_screenProj_add_radForm_smul x w,
        H.screenProj_eq_sum_pseudoOrthonormal x b ε hε hb w]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [H.screenRadBasis_some]
    let ev : TangentSpace I x →ₗ[ℝ] ℝ := (Finsupp.lapply (R := ℝ) none).comp B.repr.toLinearMap
    change ev w = H.radForm x w
    conv_lhs => rw [hw, map_add, map_smul, map_sum]
    simp [ev, B.repr_self]
  have hrepr_some (w : TangentSpace I x) (i : ι) :
      B.repr w (some i) = ε i * H.inducedMetric x (b i) w := by
    have hw : w = H.radForm x w • B none + ∑ j, (ε j * H.inducedMetric x w (b j)) • B (some j) := by
      rw [H.screenRadBasis_none, add_comm]
      conv_lhs => rw [H.eq_screenProj_add_radForm_smul x w,
        H.screenProj_eq_sum_pseudoOrthonormal x b ε hε hb w]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [H.screenRadBasis_some]
    let ev : TangentSpace I x →ₗ[ℝ] ℝ := (Finsupp.lapply (R := ℝ) (some i)).comp B.repr.toLinearMap
    change ev w = ε i * H.inducedMetric x (b i) w
    conv_lhs => rw [hw, map_add, map_smul, map_sum]
    simp [ev, B.repr_self, Finsupp.single_apply, H.inducedMetric_comm]
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fintype.sum_option]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, hrepr_none, hrepr_some]
  simp only [B, H.screenRadBasis_none, H.screenRadBasis_some]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inducedMetric_newtonTransN_symm hSSNM hSAC x k (b i) (L (b i))]

/-! ### 1. Proposition 4.9: Intermediate Identities, Exact Repair, and Literal Disproof -/

/-- **Eq. `(4.14)`**: divergence recursion for the Newton transformation $T_r$ of $A_N$ on
a SAC half-lightlike submanifold under SSNM. -/
theorem eq411_inducedMetric_divEndoInduced_newtonTransN [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (x : M) (X : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    H.inducedMetric x (H.divEndoInduced covAmb (fun y ↦ newtonTransN H covAmb y r) x) X =
      (-1 : ℝ) ^ r * mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x (H.screenProj x X) +
        H.inducedMetric x
          (H.divEndoInduced covAmb (fun y ↦ newtonTransN H covAmb y (r - 1)) x)
          (H.shapeN covAmb x X) +
        ∑ i, ε i * H.inducedMetric x
          (H.covDerivEndo covAmb (H.shapeN covAmb) x (b i)
            (newtonTransN H covAmb x (r - 1) (b i))) X := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  let f : M → ℝ := fun y ↦ (-1 : ℝ) ^ (k + 1) * meanCurvN H covAmb y (k + 1)
  have hf_c : ContMDiff I 𝓘(ℝ) ∞ f := contMDiff_const.mul (contMDiff_meanCurvN H covAmb (k + 1))
  have hAN_c := H.contMDiff_shapeN covAmb
  have hTk_c := contMDiff_newtonTransN H covAmb k
  have hid_c : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y))) := by
    simpa only [newtonTransN_zero] using contMDiff_newtonTransN H covAmb 0
  have h1_c : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (f y • ContinuousLinearMap.id ℝ (TangentSpace I y))) := hf_c.smul_section hid_c
  have h2_c := hAN_c.clm_bundle_comp hTk_c
  have hfun : (fun y ↦ newtonTransN H covAmb y (k + 1)) =
      fun y ↦ (f y • ContinuousLinearMap.id ℝ (TangentSpace I y)) +
        (H.shapeN covAmb y).comp (newtonTransN H covAmb y k) :=
    funext fun y ↦ newtonTransN_succ H covAmb y k
  have hcov (u v : TangentSpace I x) :
      H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y (k + 1)) x u v =
        mvfderiv I f x u • v +
          H.covDerivEndo covAmb (H.shapeN covAmb) x u (newtonTransN H covAmb x k v) +
          H.shapeN covAmb x (H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y k) x u v) := by
    rw [hfun, covDerivEndo_add h1_c h2_c, covDerivEndo_smul_id hf_c,
      covDerivEndo_comp (hAN_c.mdifferentiable (by simp) x) (hTk_c.mdifferentiable (by simp) x),
      add_assoc]
  rw [H.divEndoInduced_eq_add_sum_pseudoOrthonormal covAmb _ x b ε hε hb,
    H.divEndoInduced_eq_add_sum_pseudoOrthonormal covAmb _ x b ε hε hb]
  simp_rw [hcov]
  have hsum_split :
      (mvfderiv I f x (H.radSec x) • H.radSec x +
          H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x)
            (newtonTransN H covAmb x k (H.radSec x)) +
          H.shapeN covAmb x
            (H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y k) x
              (H.radSec x) (H.radSec x))) +
        ∑ i, ε i • (mvfderiv I f x (b i) • (b i : TangentSpace I x) +
          H.covDerivEndo covAmb (H.shapeN covAmb) x (b i)
            (newtonTransN H covAmb x k (b i)) +
          H.shapeN covAmb x
            (H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y k) x (b i) (b i))) =
      (mvfderiv I f x (H.radSec x) • H.radSec x +
          ∑ i, (ε i * mvfderiv I f x (b i)) • (b i : TangentSpace I x)) +
        H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x)
          (newtonTransN H covAmb x k (H.radSec x)) +
        H.shapeN covAmb x
          (H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y k) x (H.radSec x) (H.radSec x) +
            ∑ i, ε i • H.covDerivEndo covAmb (fun y ↦ newtonTransN H covAmb y k) x (b i) (b i)) +
        ∑ i, ε i • H.covDerivEndo covAmb (H.shapeN covAmb) x (b i)
          (newtonTransN H covAmb x k (b i)) := by
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, map_add, map_sum, map_smul]; abel
  rw [hsum_split]
  simp only [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, H.inducedMetric_radSec_left, mul_zero, zero_add,
    inducedMetric_covDerivEndo_shapeN_radSec_eq_zero hSSNM hSAC, add_zero,
    hSAC.inducedMetric_shapeN_symm hSSNM]
  have hP : ∑ i, ε i * mvfderiv I f x (b i) * H.inducedMetric x (b i) X =
      (-1 : ℝ) ^ (k + 1) * mvfderiv I (fun y ↦ meanCurvN H covAmb y (k + 1)) x
        (H.screenProj x X) := by
    have hproj := H.screenProj_eq_sum_pseudoOrthonormal x b ε hε hb X
    have hf_eq : mvfderiv I f x (H.screenProj x X) =
        (-1 : ℝ) ^ (k + 1) *
          mvfderiv I (fun y ↦ meanCurvN H covAmb y (k + 1)) x (H.screenProj x X) :=
      mvfderiv_const_mul' ((contMDiff_meanCurvN H covAmb (k + 1)).mdifferentiable (by simp) x) _ _
    rw [← hf_eq, hproj, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, H.inducedMetric_comm x (b i) X]; ring
  rw [hP]

/-- **Eqs. `(4.15)–(4.16)` (exact)**: swap identity for $(\nabla_u A_N)$ under SSNM on a
SAC half-lightlike submanifold. -/
theorem eq413_covDeriv_shapeN_swap_of_ssnm [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (x : M) (u v X : TangentSpace I x) :
    H.inducedMetric x (H.covDerivEndo covAmb (H.shapeN covAmb) x u v) X -
        H.inducedMetric x v (H.covDerivEndo covAmb (H.shapeN covAmb) x u X) =
      H.secondFFB covAmb x u (H.shapeN covAmb x X) * H.radForm x v +
        H.secondFFB covAmb x u v * H.radForm x (H.shapeN covAmb x X) -
        H.secondFFB covAmb x u (H.shapeN covAmb x v) * H.radForm x X -
        H.secondFFB covAmb x u X * H.radForm x (H.shapeN covAmb x v) +
        SAmb.η (H.imm x) (mfderiv I J H.imm x X) *
          H.inducedMetric x u (H.shapeN covAmb x v) -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeN covAmb x X)) *
          H.inducedMetric x u v -
        SAmb.η (H.imm x) (mfderiv I J H.imm x v) *
          H.inducedMetric x u (H.shapeN covAmb x X) +
        SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeN covAmb x v)) *
          H.inducedMetric x u X := by
  let V := FiberBundle.extend E v; let W := FiberBundle.extend E X
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E X
  have hAN := (H.contMDiff_shapeN covAmb).mdifferentiable (by simp) x
  have hAV : MDiffAt (T% (fun y ↦ H.shapeN covAmb y (V y))) x := hAN.clm_bundle_apply hV
  have hAW : MDiffAt (T% (fun y ↦ H.shapeN covAmb y (W y))) x := hAN.clm_bundle_apply hW
  have hm1 := H.mvfderiv_inducedMetric_of_ssnm hSSNM hV hAW u
  have hm2 := H.mvfderiv_inducedMetric_of_ssnm hSSNM hAV hW u
  have hfun : (fun y ↦ H.inducedMetric y (V y) (H.shapeN covAmb y (W y))) =
      fun y ↦ H.inducedMetric y (H.shapeN covAmb y (V y)) (W y) :=
    funext fun y ↦ (hSAC.inducedMetric_shapeN_symm hSSNM y (V y) (W y)).symm
  rw [hfun] at hm1
  simp only [V, W, extend_apply_self] at hm1 hm2
  rw [H.covDerivEndo_apply_eq_extend covAmb hAN u v, H.covDerivEndo_apply_eq_extend covAmb hAN u X,
    map_sub, map_sub, sub_apply,
    hSAC.inducedMetric_shapeN_symm hSSNM x _ X,
    ← hSAC.inducedMetric_shapeN_symm hSSNM x v (H.inducedConn covAmb W x u)]
  linarith

/-- **Exact Repaired Proposition 4.9 (Eq. `(4.13)`)**: divergence identity for `newtonTransN`
($T_r$) on a SAC half-lightlike submanifold under SSNM, retaining the ambient curvature projection
$-\Pi(\overline{R}(d\iota b_i, d\iota X) N)$, SSNM induced torsion $-A_N(T^\nabla(b_i, X))$,
$\tau$- and $\rho$-terms, $\lambda_x(T_{r-1} E_x)\, X(a)$, and the exact Eqs. `(4.15)–(4.16)`
swap terms. -/
theorem prop49_exact [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (x : M) (X : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
    let T := newtonTransN H covAmb x (r - 1)
    H.inducedMetric x (H.divEndoInduced covAmb (fun y ↦ newtonTransN H covAmb y r) x) X =
      (-1 : ℝ) ^ (r - 1) * H.radForm x X *
          (φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
            mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r +
            mvfderiv I (fun y ↦ sacMeanCurvShift H SAmb covAmb φ y r) x (H.radSec x)) +
        H.radForm x (T (H.radSec x)) * mvfderiv I (H.reebA SAmb) x X +
        H.inducedMetric x
          (H.divEndoInduced covAmb (fun y ↦ newtonTransN H covAmb y (r - 1)) x)
          (H.shapeN covAmb x X) +
        ∑ i, ε i *
          (-H.inducedMetric x (T (b i))
              (H.ambientTanProj x
                (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (b i))
                  (mfderiv I J H.imm x X) (H.nullTransSec x))) -
            H.inducedMetric x (T (b i))
              (H.shapeN covAmb x ((H.inducedConn covAmb).torsion x (b i) X)) +
            H.formTau covAmb x (b i) * H.inducedMetric x (T (b i)) (H.shapeN covAmb x X) -
            H.formTau covAmb x X * H.inducedMetric x (T (b i)) (H.shapeN covAmb x (b i)) +
            H.formRho covAmb x (b i) * H.inducedMetric x (T (b i)) (H.shapeW covAmb x X) -
            H.formRho covAmb x X * H.inducedMetric x (T (b i)) (H.shapeW covAmb x (b i)) +
            H.secondFFB covAmb x (b i) (H.shapeN covAmb x X) * H.radForm x (T (b i)) +
            H.secondFFB covAmb x (b i) (T (b i)) * H.radForm x (H.shapeN covAmb x X) -
            H.secondFFB covAmb x (b i) (H.shapeN covAmb x (T (b i))) * H.radForm x X -
            H.secondFFB covAmb x (b i) X * H.radForm x (H.shapeN covAmb x (T (b i))) +
            SAmb.η (H.imm x) (mfderiv I J H.imm x X) *
              H.inducedMetric x (b i) (H.shapeN covAmb x (T (b i))) -
            SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeN covAmb x X)) *
              H.inducedMetric x (b i) (T (b i)) -
            SAmb.η (H.imm x) (mfderiv I J H.imm x (T (b i))) *
              H.inducedMetric x (b i) (H.shapeN covAmb x X) +
            SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeN covAmb x (T (b i)))) *
              H.inducedMetric x (b i) X) := by
  intro _ _ T
  rw [eq411_inducedMetric_divEndoInduced_newtonTransN hSSNM hSAC x X hr b ε hε hb]
  have hterm (i : ι) :
      H.inducedMetric x (H.covDerivEndo covAmb (H.shapeN covAmb) x (b i) (T (b i))) X =
        H.inducedMetric x (T (b i)) (H.covDerivEndo covAmb (H.shapeN covAmb) x X (b i)) +
          (-H.inducedMetric x (T (b i))
              (H.ambientTanProj x
                (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (b i))
                  (mfderiv I J H.imm x X) (H.nullTransSec x))) -
            H.inducedMetric x (T (b i))
              (H.shapeN covAmb x ((H.inducedConn covAmb).torsion x (b i) X)) +
            H.formTau covAmb x (b i) * H.inducedMetric x (T (b i)) (H.shapeN covAmb x X) -
            H.formTau covAmb x X * H.inducedMetric x (T (b i)) (H.shapeN covAmb x (b i)) +
            H.formRho covAmb x (b i) * H.inducedMetric x (T (b i)) (H.shapeW covAmb x X) -
            H.formRho covAmb x X * H.inducedMetric x (T (b i)) (H.shapeW covAmb x (b i)) +
            H.secondFFB covAmb x (b i) (H.shapeN covAmb x X) * H.radForm x (T (b i)) +
            H.secondFFB covAmb x (b i) (T (b i)) * H.radForm x (H.shapeN covAmb x X) -
            H.secondFFB covAmb x (b i) (H.shapeN covAmb x (T (b i))) * H.radForm x X -
            H.secondFFB covAmb x (b i) X * H.radForm x (H.shapeN covAmb x (T (b i))) +
            SAmb.η (H.imm x) (mfderiv I J H.imm x X) *
              H.inducedMetric x (b i) (H.shapeN covAmb x (T (b i))) -
            SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeN covAmb x X)) *
              H.inducedMetric x (b i) (T (b i)) -
            SAmb.η (H.imm x) (mfderiv I J H.imm x (T (b i))) *
              H.inducedMetric x (b i) (H.shapeN covAmb x X) +
            SAmb.η (H.imm x) (mfderiv I J H.imm x (H.shapeN covAmb x (T (b i)))) *
              H.inducedMetric x (b i) X) := by
    have hsw := eq413_covDeriv_shapeN_swap_of_ssnm hSSNM hSAC x (b i) (T (b i)) X
    have hcm := congrArg (fun w ↦ H.inducedMetric x (T (b i)) w)
      (H.covDeriv_shapeN_comm_eq covAmb x (b i) X)
    simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul] at hcm
    rw [← H.covDerivEndo_def covAmb (H.shapeN covAmb) x] at hcm
    linarith
  dsimp only [T] at hterm ⊢
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hterm i, mul_add], Finset.sum_add_distrib]
  have htr := trace_comp_eq_radForm_add_sum hSSNM hSAC x (r - 1)
    (H.covDerivEndo covAmb (H.shapeN covAmb) x X) b ε hε hb
  have hmv := mvfderiv_meanCurvN (H := H) (covAmb := covAmb) x X hr
  have htr_val :
      LinearMap.trace ℝ (TangentSpace I x)
          (T.toLinearMap ∘ₗ (H.covDerivEndo covAmb (H.shapeN covAmb) x X).toLinearMap) =
        (-1 : ℝ) ^ (r - 1) * mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x X := by
    rw [hmv, ← mul_assoc, ← pow_add, show (r - 1) + (r - 1) = 2 * (r - 1) by omega, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hrad_val :
      H.radForm x (T (H.covDerivEndo covAmb (H.shapeN covAmb) x X (H.radSec x))) =
        -H.radForm x (T (H.radSec x)) * mvfderiv I (H.reebA SAmb) x X := by
    rw [covDerivEndo_shapeN_radSec hSSNM hSAC, radForm_newtonTransN hSSNM, map_add, map_smul,
      map_smul, H.radForm_radSec, H.radForm_shapeEStar, smul_eq_mul, smul_eq_mul, mul_one,
      mul_zero, add_zero]; ring
  have hsum_tr :
      ∑ i, ε i * H.inducedMetric x (T (b i)) (H.covDerivEndo covAmb (H.shapeN covAmb) x X (b i)) =
        (-1 : ℝ) ^ (r - 1) * mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x X +
          H.radForm x (T (H.radSec x)) * mvfderiv I (H.reebA SAmb) x X := by
    dsimp only [T] at htr_val hrad_val ⊢; linarith
  have hX_split :
      (-1 : ℝ) ^ r * mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x (H.screenProj x X) +
        (-1 : ℝ) ^ (r - 1) * mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x X =
      (-1 : ℝ) ^ (r - 1) * H.radForm x X *
        mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x (H.radSec x) := by
    have hpow : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
      simp [pow_succ]
    conv_lhs => arg 2; arg 2; rw [H.eq_screenProj_add_radForm_smul x X]
    rw [map_add, map_smul, smul_eq_mul, hpow]; ring
  dsimp only [T] at hsum_tr
  rw [hsum_tr, ← mvfderiv_meanCurvN_eq hSSNM hSAC x (H.radSec x) r]
  linarith

/-! ### 2. Theorem 4.10: Exact Radical Evolution Law and Space-Form Specialization -/

/-- **Exact Radical Evolution Law (Repaired Theorem 4.10, general ambient curvature)**:
for any SAC half-lightlike submanifold under SSNM, contracting `covDeriv_shapeN_comm_eq` at
`(E_x, b_i)` with `T_{r-1} b_i` yields the exact evolution of $E(S_r)$ (the SSNM torsion term
vanishes identically since $b = 0$ and $A_N E = -a E$). -/
theorem thm410_exact [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (x : M) {r : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
    let T := newtonTransN H covAmb x (r - 1)
    (-1 : ℝ) ^ r *
        (φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
          mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r +
          mvfderiv I (fun y ↦ sacMeanCurvShift H SAmb covAmb φ y r) x (H.radSec x)) =
      -(φ x ^ r * LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap)) -
        φ x * LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap) -
        H.formTau covAmb x (H.radSec x) * LinearMap.trace ℝ (TangentSpace I x)
          ((H.shapeN covAmb x).toLinearMap ∘ₗ T.toLinearMap) +
        H.radForm x (T (H.radSec x)) *
          (mvfderiv I (H.reebA SAmb) x (H.radSec x) -
            H.reebA SAmb x * H.formTau covAmb x (H.radSec x)) +
        ∑ i, ε i * H.inducedMetric x (T (b i))
          (H.ambientTanProj x
            (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (H.radSec x))
              (mfderiv I J H.imm x (b i)) (H.nullTransSec x))) -
        ∑ i, ε i *
          (H.formRho covAmb x (H.radSec x) *
              H.inducedMetric x (T (b i)) (H.shapeW covAmb x (b i)) -
            H.formRho covAmb x (b i) *
              H.inducedMetric x (T (b i)) (H.shapeW covAmb x (H.radSec x))) := by
  intro _ T
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hpow : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
    simp [pow_succ]
  have hmv := mvfderiv_meanCurvN (H := H) (covAmb := covAmb) x (H.radSec x) hr
  have htr_E :
      (-1 : ℝ) ^ r * mvfderiv I (fun y ↦ meanCurvN H covAmb y r) x (H.radSec x) =
        -LinearMap.trace ℝ (TangentSpace I x)
          (T.toLinearMap ∘ₗ
            (H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x)).toLinearMap) := by
    rw [hmv, hpow, ← mul_assoc, neg_mul, ← pow_add,
      show (r - 1) + (r - 1) = 2 * (r - 1) by omega, pow_mul, neg_one_sq, one_pow, neg_one_mul]
  have htr_split := trace_comp_eq_radForm_add_sum hSSNM hSAC x (r - 1)
    (H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x)) b ε hε hb
  have hrad_E :
      H.radForm x (T (H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x) (H.radSec x))) =
        -H.radForm x (T (H.radSec x)) * mvfderiv I (H.reebA SAmb) x (H.radSec x) := by
    rw [covDerivEndo_shapeN_radSec hSSNM hSAC, H.shapeEStar_radSec_of_ssnm hSSNM x, map_zero,
      smul_zero, add_zero, radForm_newtonTransN hSSNM, map_smul, H.radForm_radSec, smul_eq_mul,
      mul_one]; ring
  have hterm (i : ι) :
      H.inducedMetric x (T (b i))
          (H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x) (b i)) =
        φ x * H.inducedMetric x (T (b i))
            (H.shapeEStar covAmb x (H.shapeEStar covAmb x (b i))) -
          H.inducedMetric x (T (b i))
            (H.ambientTanProj x
              (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (H.radSec x))
                (mfderiv I J H.imm x (b i)) (H.nullTransSec x))) +
          H.formTau covAmb x (H.radSec x) *
            H.inducedMetric x (T (b i)) (H.shapeN covAmb x (b i)) +
          (H.formRho covAmb x (H.radSec x) *
              H.inducedMetric x (T (b i)) (H.shapeW covAmb x (b i)) -
            H.formRho covAmb x (b i) *
              H.inducedMetric x (T (b i)) (H.shapeW covAmb x (H.radSec x))) := by
    have hcm := congrArg (fun w ↦ H.inducedMetric x (T (b i)) w)
      (H.covDeriv_shapeN_comm_eq covAmb x (H.radSec x) (b i))
    simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul] at hcm
    rw [← H.covDerivEndo_def covAmb (H.shapeN covAmb) x] at hcm
    have hbi_E : H.inducedMetric x (T (b i))
        (H.covDerivEndo covAmb (H.shapeN covAmb) x (b i) (H.radSec x)) =
        φ x * H.inducedMetric x (T (b i))
          (H.shapeEStar covAmb x (H.shapeEStar covAmb x (b i))) := by
      rw [covDerivEndo_shapeN_radSec hSSNM hSAC, map_add, map_smul, map_smul,
        H.inducedMetric_radSec_right, smul_zero, zero_add, smul_eq_mul]
    have htors : H.inducedMetric x (T (b i))
        (H.shapeN covAmb x ((H.inducedConn covAmb).torsion x (H.radSec x) (b i))) = 0 := by
      have htor := H.inducedConn_torsion_apply_of_ssnm hSSNM x (H.radSec x) (b i)
      have hb0 : SAmb.η (H.imm x) (mfderiv I J H.imm x (H.radSec x)) = 0 :=
        (H.reebB_apply SAmb x).symm.trans (hSAC.reebTangent.reebB_eq_zero x)
      rw [htor, hb0, zero_smul, sub_zero, map_smul, hSAC.shapeN_radSec hSSNM x,
        map_smul, map_smul, H.inducedMetric_radSec_right, smul_zero, smul_zero]
    have hAN_E : H.inducedMetric x (T (b i)) (H.shapeN covAmb x (H.radSec x)) = 0 := by
      rw [hSAC.shapeN_radSec hSSNM x, map_smul, H.inducedMetric_radSec_right, smul_zero]
    rw [hbi_E, htors, hAN_E, mul_zero, sub_zero, sub_zero] at hcm; linarith
  have htr_AE2 :
      ∑ i, ε i * H.inducedMetric x (T (b i))
          (H.shapeEStar covAmb x (H.shapeEStar covAmb x (b i))) =
        LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ T.toLinearMap) := by
    let AE2 : TangentSpace I x →L[ℝ] TangentSpace I x :=
      (H.shapeEStar covAmb x).comp (H.shapeEStar covAmb x)
    have htr2 := trace_comp_eq_radForm_add_sum hSSNM hSAC x (r - 1) AE2 b ε hε hb
    have h0 : H.radForm x (T (AE2 (H.radSec x))) = 0 := by
      simp [AE2, H.shapeEStar_radSec_of_ssnm hSSNM x]
    rw [h0, zero_add] at htr2
    have hcomm : LinearMap.trace ℝ (TangentSpace I x)
        (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ T.toLinearMap) =
        LinearMap.trace ℝ (TangentSpace I x) (T.toLinearMap ∘ₗ AE2.toLinearMap) := by
      rw [← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp]
      congr 1
    rw [hcomm, htr2]; rfl
  have htr_AE2_split :
      φ x * LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ T.toLinearMap) =
        φ x ^ r * LinearMap.trace ℝ (TangentSpace I x)
            (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
              (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
          φ x * LinearMap.trace ℝ (TangentSpace I x)
            (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
              (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap) := by
    have hT_eq : T.toLinearMap =
        φ x ^ (r - 1) • (newtonTransStar H covAmb x (r - 1)).toLinearMap +
          (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap := by
      ext v
      exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
        (thm44_newtonTransN_eq hSSNM hSAC x (r - 1))
    rw [hT_eq, LinearMap.comp_add, LinearMap.comp_smul, map_add, map_smul, smul_eq_mul, mul_add,
      ← mul_assoc, mul_comm (φ x), ← pow_succ, Nat.sub_add_cancel hr]
  have htr_AN :
      ∑ i, ε i * H.inducedMetric x (T (b i)) (H.shapeN covAmb x (b i)) =
        LinearMap.trace ℝ (TangentSpace I x) ((H.shapeN covAmb x).toLinearMap ∘ₗ T.toLinearMap) +
          H.reebA SAmb x * H.radForm x (T (H.radSec x)) := by
    have htrN := trace_comp_eq_radForm_add_sum hSSNM hSAC x (r - 1) (H.shapeN covAmb x) b ε hε hb
    rw [hSAC.shapeN_radSec hSSNM x, map_smul, map_smul, smul_eq_mul] at htrN
    rw [← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp]
    dsimp only [T] at htrN ⊢; linarith
  have hsum :
      ∑ i, ε i * H.inducedMetric x (T (b i))
          (H.covDerivEndo covAmb (H.shapeN covAmb) x (H.radSec x) (b i)) =
        φ x * ∑ i, ε i * H.inducedMetric x (T (b i))
            (H.shapeEStar covAmb x (H.shapeEStar covAmb x (b i))) -
          ∑ i, ε i * H.inducedMetric x (T (b i))
            (H.ambientTanProj x
              (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (H.radSec x))
                (mfderiv I J H.imm x (b i)) (H.nullTransSec x))) +
          H.formTau covAmb x (H.radSec x) *
            ∑ i, ε i * H.inducedMetric x (T (b i)) (H.shapeN covAmb x (b i)) +
          ∑ i, ε i *
            (H.formRho covAmb x (H.radSec x) *
                H.inducedMetric x (T (b i)) (H.shapeW covAmb x (b i)) -
              H.formRho covAmb x (b i) *
                H.inducedMetric x (T (b i)) (H.shapeW covAmb x (H.radSec x))) := by
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ rfl) ?_) rfl
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← mvfderiv_meanCurvN_eq hSSNM hSAC x (H.radSec x) r, htr_E, htr_split, hrad_E, hsum,
    htr_AE2, htr_AE2_split, htr_AN]
  ring

/-- **Constant-curvature + $\rho = 0$ specialization of Theorem 4.10**: under
`IsConstantCurvature covAmb gAmb c` (Eq. `(4.18)`) and `H.formRho covAmb x = 0`, the ambient
curvature sum collapses to $-c\,(\mathrm{tr}(T_{r-1}) - \lambda_x(T_{r-1} E_x))$. Note that under
`SAmb.IsSemiSymmetricNonMetricConn covAmb`, `IsConstantCurvature covAmb gAmb c` forces `c = 0` in
ambient dimension $\ge 3$ (while `c = 0` is non-vacuous, e.g. on `warpedKenmotsuModel5`). -/
theorem thm410_spaceForm [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    {c : ℝ} (hCC : IsConstantCurvature covAmb gAmb c)
    (x : M) (hρ : H.formRho covAmb x = 0) {r : ℕ} (hr : 1 ≤ r) :
    let T := newtonTransN H covAmb x (r - 1)
    (-1 : ℝ) ^ r *
        (φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
          mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r +
          mvfderiv I (fun y ↦ sacMeanCurvShift H SAmb covAmb φ y r) x (H.radSec x)) =
      -(φ x ^ r * LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap)) -
        φ x * LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (sacNewtonTransShift H SAmb covAmb φ x (r - 1)).toLinearMap) -
        H.formTau covAmb x (H.radSec x) *
          (φ x ^ r * LinearMap.trace ℝ (TangentSpace I x)
              ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
                (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
            (-1 : ℝ) ^ (r - 1) * (r : ℝ) * sacMeanCurvShift H SAmb covAmb φ x r) +
        H.radForm x (T (H.radSec x)) *
          (mvfderiv I (H.reebA SAmb) x (H.radSec x) -
            H.reebA SAmb x * H.formTau covAmb x (H.radSec x)) -
        c * (LinearMap.trace ℝ (TangentSpace I x) T.toLinearMap -
          H.radForm x (T (H.radSec x))) := by
  intro T
  obtain ⟨b, ε, hε, hb⟩ := H.exists_screen_pseudoOrthonormalBasis x
  have h10 := thm410_exact hSSNM hSAC x hr b ε hε hb
  dsimp only at h10
  have hρ_sum :
      ∑ i, ε i *
        (H.formRho covAmb x (H.radSec x) *
            H.inducedMetric x (T (b i)) (H.shapeW covAmb x (b i)) -
          H.formRho covAmb x (b i) *
            H.inducedMetric x (T (b i)) (H.shapeW covAmb x (H.radSec x))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hρ]
  have hR_sum :
      ∑ i, ε i * H.inducedMetric x (T (b i))
          (H.ambientTanProj x
            (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (H.radSec x))
              (mfderiv I J H.imm x (b i)) (H.nullTransSec x))) =
        -c * (LinearMap.trace ℝ (TangentSpace I x) T.toLinearMap -
          H.radForm x (T (H.radSec x))) := by
    have htr_id := trace_comp_eq_radForm_add_sum hSSNM hSAC x (r - 1)
      (ContinuousLinearMap.id ℝ (TangentSpace I x)) b ε hε hb
    have hid_comp : T.toLinearMap ∘ₗ (ContinuousLinearMap.id ℝ (TangentSpace I x)).toLinearMap =
        T.toLinearMap := LinearMap.comp_id _
    rw [hid_comp] at htr_id
    have hterm_c (i : Fin _) :
        H.inducedMetric x (T (b i))
            (H.ambientTanProj x
              (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (H.radSec x))
                (mfderiv I J H.imm x (b i)) (H.nullTransSec x))) =
          -c * H.inducedMetric x (T (b i)) (b i) := by
      have hbi0 : gAmb (H.imm x) (mfderiv I J H.imm x (b i)) (H.nullTransSec x) = 0 := by
        rw [gAmb.apply_comm, ← H.radForm_apply]; exact (b i).2
      rw [hCC (H.imm x) (mfderiv I J H.imm x (H.radSec x)) (mfderiv I J H.imm x (b i))
          (H.nullTransSec x),
        hbi0, zero_smul, zero_sub, H.apply_radSec_nullTransSec x, one_smul, smul_neg, map_neg,
        map_smul, H.ambientTanProj_mfderiv, map_neg, map_smul, smul_eq_mul, neg_mul]
    simp_rw [hterm_c, show ∀ i, ε i * (-c * H.inducedMetric x (T (b i)) (b i)) =
      -c * (ε i * H.inducedMetric x (T (b i)) (b i)) from fun _ ↦ by ring, ← Finset.mul_sum]
    congr 1
    have hsum_eq : ∑ i, ε i * H.inducedMetric x (T (b i)) (b i) =
        LinearMap.trace ℝ (TangentSpace I x) T.toLinearMap - H.radForm x (T (H.radSec x)) := by
      dsimp only [T] at htr_id ⊢
      simp only [ContinuousLinearMap.id_apply] at htr_id; linarith
    exact hsum_eq
  rw [h10, hρ_sum, sub_zero, hR_sum, prop45_trace_comp_newtonTransN hSSNM hSAC x hr]; ring

/-! ### 3. Corollary 4.11, Eq. `(4.19)`, and Duggal–Sahin Theorem 4.5 Recovery -/

private lemma meanCurvStar_finrank_eq_zero [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) :
    meanCurvStar H covAmb x (Module.finrank ℝ E) = 0 := by
  obtain ⟨b, _, _, _⟩ := H.exists_screen_pseudoOrthonormalBasis x
  let B := H.screenRadBasis x b
  let M := LinearMap.toMatrix B B (H.shapeEStar covAmb x).toLinearMap
  have hcol : ∀ o, M o none = 0 := fun o ↦ by
    simp [M, LinearMap.toMatrix_apply, B, H.screenRadBasis_none,
      H.shapeEStar_radSec_of_ssnm hSSNM x]
  have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero none hcol
  have heval0 : (H.shapeEStar covAmb x).toLinearMap.charpoly.eval 0 = 0 := by
    rw [← LinearMap.charpoly_toMatrix _ B, Matrix.charpoly]
    have hmap : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix M.charmatrix = -M := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmap, Matrix.det_neg, hdet0, mul_zero]
  rw [meanCurvStar_def, ← finrank_ts (I := I) x, higherMeanCurv_of_le _ le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, heval0, mul_zero]

private lemma trace_sub_radForm_newtonTransStar [T2Space M]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x) (newtonTransStar H covAmb x (r - 1)).toLinearMap -
        H.radForm x (newtonTransStar H covAmb x (r - 1) (H.radSec x)) =
      (-1 : ℝ) ^ (r - 1) * ((Module.finrank ℝ E : ℝ) - r) * meanCurvStar H covAmb x (r - 1) := by
  rw [trace_newtonTransStar, radForm_newtonTransStar, H.radForm_radSec, mul_one]
  by_cases hle : r ≤ Module.finrank ℝ E
  · have hle' : r - 1 ≤ Module.finrank ℝ E := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle' h, Nat.cast_sub hle', Nat.cast_sub hr,
      Nat.cast_one]; ring
  · by_cases heq : r - 1 = Module.finrank ℝ E
    · rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, meanCurvStar_finrank_eq_zero hSSNM x]
      simp
    · have hgt : ¬ r - 1 ≤ Module.finrank ℝ E := by omega
      have hS0 : meanCurvStar H covAmb x (r - 1) = 0 := by
        rw [meanCurvStar_def, higherMeanCurv_def, ite_eq_right_iff.mpr]
        intro h; exact absurd (by simpa only [finrank_ts] using h) hgt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, hS0]; ring

/-- **Corollary 4.11 evolution identity (`a = 0`, `ρ = 0`)**:
when $\xi \in \Gamma(S(TM))$ (`a = 0`), $\rho_x = 0$, and `IsConstantCurvature covAmb gAmb c`,
$$\varphi^r E(S_r^*) + E(\varphi^r) S_r^* = (-1)^{r-1} \varphi^r\big(\mathrm{tr}((A_E^*)^2 \circ
T_{r-1}^*) + \tau(E)\,\mathrm{tr}(A_E^* \circ T_{r-1}^*)\big) + c\,(n + 1 - r)\,\varphi^{r-1}
S_{r-1}^*$$
where $n + 1 = \dim M = \mathrm{finrank}_\mathbb{R} E$. -/
theorem cor411_spaceForm_eq [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    {c : ℝ} (hCC : IsConstantCurvature covAmb gAmb c)
    (x : M) (hρ : H.formRho covAmb x = 0) {r : ℕ} (hr : 1 ≤ r) :
    φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
        mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r =
      (-1 : ℝ) ^ (r - 1) * φ x ^ r *
          (LinearMap.trace ℝ (TangentSpace I x)
              (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
                (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
            H.formTau covAmb x (H.radSec x) *
              LinearMap.trace ℝ (TangentSpace I x)
                ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
                  (newtonTransStar H covAmb x (r - 1)).toLinearMap)) +
        c * ((Module.finrank ℝ E : ℝ) - r) * φ x ^ (r - 1) *
          meanCurvStar H covAmb x (r - 1) := by
  have h10 := thm410_spaceForm hSSNM hSAC hCC x hρ hr
  dsimp only at h10
  have hJ0 : (fun y ↦ sacMeanCurvShift H SAmb covAmb φ y r) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ sacMeanCurvShift_of_reebA_eq_zero H SAmb covAmb φ (hA y) r
  have ha0 : H.reebA SAmb = fun _ ↦ (0 : ℝ) := funext hA
  have hN0 : sacNewtonTransShift H SAmb covAmb φ x (r - 1) = 0 :=
    sacNewtonTransShift_of_reebA_eq_zero H SAmb covAmb φ (hA x) (r - 1)
  have hT_eq : newtonTransN H covAmb x (r - 1) =
      φ x ^ (r - 1) • newtonTransStar H covAmb x (r - 1) := by
    rw [thm44_newtonTransN_eq hSSNM hSAC x (r - 1), hN0, add_zero]
  rw [hJ0, ha0, mvfderiv_const, zero_apply, add_zero, hN0,
    sacMeanCurvShift_of_reebA_eq_zero H SAmb covAmb φ (hA x) r, mul_zero, add_zero,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.comp_zero, map_zero, mul_zero, sub_zero,
    zero_mul, sub_zero, mul_zero, add_zero, hT_eq] at h10
  have hT_lm : (φ x ^ (r - 1) • newtonTransStar H covAmb x (r - 1)).toLinearMap =
      φ x ^ (r - 1) • (newtonTransStar H covAmb x (r - 1)).toLinearMap := rfl
  simp only [hT_lm, smul_apply, map_smul, smul_eq_mul] at h10
  rw [← mul_sub, trace_sub_radForm_newtonTransStar hSSNM x hr] at h10
  have hsign1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, show r + r = 2 * r by omega, pow_mul, neg_one_sq, one_pow]
  have hsign2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1) = -1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, ← pow_add, show k + 1 + k = 2 * k + 1 by omega,
      pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsign3 : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
    simp [pow_succ]
  have hmul := congrArg (fun t ↦ (-1 : ℝ) ^ r * t) h10
  rw [← mul_assoc, hsign1, one_mul] at hmul
  rw [hmul]
  calc _ = -((-1 : ℝ) ^ r) * (φ x ^ r *
          (LinearMap.trace ℝ (TangentSpace I x)
              (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
                (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
            H.formTau covAmb x (H.radSec x) *
              LinearMap.trace ℝ (TangentSpace I x)
                ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
                  (newtonTransStar H covAmb x (r - 1)).toLinearMap))) -
        ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1)) *
          (c * ((Module.finrank ℝ E : ℝ) - r) * φ x ^ (r - 1) *
            meanCurvStar H covAmb x (r - 1)) := by ring
    _ = _ := by rw [hsign2, hsign3, neg_neg]; ring

/-- **Repaired Corollary 4.11 (`cooo`)**: under `a = 0`, `ρ = 0`, constant ambient curvature `c`,
and the non-degeneracy condition `((Module.finrank ℝ E : ℝ) - r) * meanCurvStar H covAmb x (r - 1)
≠ 0` (automatic for `r = 1` when `2 ≤ dim M`), we have `c = 0` if and only if
$\varphi^r E(S_r^*) + E(\varphi^r) S_r^* = (-1)^{r-1} \varphi^r (\mathrm{tr}((A_E^*)^2 \circ
T_{r-1}^*) + \tau(E)\,\mathrm{tr}(A_E^* \circ T_{r-1}^*))$. -/
theorem cor411_spaceForm_iff [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    {c : ℝ} (hCC : IsConstantCurvature covAmb gAmb c)
    (x : M) (hρ : H.formRho covAmb x = 0) {r : ℕ} (hr : 1 ≤ r)
    (hnd : ((Module.finrank ℝ E : ℝ) - r) * meanCurvStar H covAmb x (r - 1) ≠ 0) :
    c = 0 ↔
      φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
          mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r =
        (-1 : ℝ) ^ (r - 1) * φ x ^ r *
          (LinearMap.trace ℝ (TangentSpace I x)
              (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
                (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
            H.formTau covAmb x (H.radSec x) *
              LinearMap.trace ℝ (TangentSpace I x)
                ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
                  (newtonTransStar H covAmb x (r - 1)).toLinearMap)) := by
  rw [cor411_spaceForm_eq hSSNM hSAC hA hCC x hρ hr]
  have hφ_ne : φ x ^ (r - 1) ≠ 0 := pow_ne_zero _ (hSAC.phi_ne_zero x)
  constructor
  · intro hc; rw [hc]; ring
  · intro heq
    have h0 : c * (((Module.finrank ℝ E : ℝ) - r) * meanCurvStar H covAmb x (r - 1) *
        φ x ^ (r - 1)) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hnd hφ_ne)

/-- Unconditional `r = 1` case of Corollary 4.11 (`2 ≤ dim M`, i.e., `n ≥ 1`): since `S_0^* = 1`,
the non-degeneracy hypothesis holds automatically. -/
theorem cor411_spaceForm_iff_one [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    {c : ℝ} (hCC : IsConstantCurvature covAmb gAmb c)
    (x : M) (hρ : H.formRho covAmb x = 0) (hdim : 2 ≤ Module.finrank ℝ E) :
    c = 0 ↔
      φ x * mvfderiv I (fun y ↦ meanCurvStar H covAmb y 1) x (H.radSec x) +
          mvfderiv I φ x (H.radSec x) * meanCurvStar H covAmb x 1 =
        φ x * (LinearMap.trace ℝ (TangentSpace I x)
            ((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) +
          H.formTau covAmb x (H.radSec x) * meanCurvStar H covAmb x 1) := by
  have hnd : ((Module.finrank ℝ E : ℝ) - (1 : ℕ)) * meanCurvStar H covAmb x 0 ≠ 0 := by
    rw [meanCurvStar_zero, mul_one, Nat.cast_one]
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hiff := cor411_spaceForm_iff hSSNM hSAC hA hCC x hρ le_rfl hnd
  have hid1 : ((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
      (ContinuousLinearMap.id ℝ (TangentSpace I x)).toLinearMap =
      (H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ) := LinearMap.comp_id _
  have hid2 : (H.shapeEStar covAmb x).toLinearMap ∘ₗ
      (ContinuousLinearMap.id ℝ (TangentSpace I x)).toLinearMap =
      (H.shapeEStar covAmb x).toLinearMap := LinearMap.comp_id _
  simpa only [pow_one, Nat.sub_self, pow_zero, one_mul, newtonTransStar_zero, hid1, hid2,
    meanCurvStar_one] using hiff

/-- **Degenerate-coefficient case of Corollary 4.11**: when `meanCurvStar H covAmb x (r - 1) = 0`
(or `r = Module.finrank ℝ E`), the coefficient of `c` in `cor411_spaceForm_eq` vanishes
identically, so the evolution ODE follows directly without assuming `c = 0`. Note that under
`SAmb.IsSemiSymmetricNonMetricConn covAmb`, the ambient space-form hypothesis
`IsConstantCurvature covAmb gAmb c` itself forces `c = 0` in ambient dimension $\ge 3$ (while
`c = 0` is non-vacuous, e.g. on `warpedKenmotsuModel5`), so the `c ≠ 0` regime of this lemma is
vacuous in ambient dimension $\ge 3$. -/
theorem cor411_ode_of_meanCurvStar_pred_eq_zero [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    {c : ℝ} (hCC : IsConstantCurvature covAmb gAmb c)
    (x : M) (hρ : H.formRho covAmb x = 0) {r : ℕ} (hr : 1 ≤ r)
    (hdeg : ((Module.finrank ℝ E : ℝ) - r) * meanCurvStar H covAmb x (r - 1) = 0) :
    φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
        mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r =
      (-1 : ℝ) ^ (r - 1) * φ x ^ r *
        (LinearMap.trace ℝ (TangentSpace I x)
            (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
              (newtonTransStar H covAmb x (r - 1)).toLinearMap) +
          H.formTau covAmb x (H.radSec x) *
            LinearMap.trace ℝ (TangentSpace I x)
              ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
                (newtonTransStar H covAmb x (r - 1)).toLinearMap)) := by
  rw [cor411_spaceForm_eq hSSNM hSAC hA hCC x hρ hr]
  linear_combination c * φ x ^ (r - 1) * hdeg

/-- **Eq. `(4.19)` (`duu`)**: when $A_E^*$ is diagonalizable on an adapted screen eigenbasis
$\{E_x\} \cup \{b_i\}$ with principal curvatures $\kappa_i^*$, the $c = 0$, $a = 0$, $\rho = 0$
radical evolution ODE takes the form
$$E(\varphi^r S_r^*) = r\,\varphi^r S_r^* \tau(E) +
\varphi^r \sum_i \kappa_i^{*2} S_{r-1}^{*i}.$$ -/
theorem eq419_eigenvalue_ode [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    (hCC : IsConstantCurvature covAmb gAmb 0)
    (x : M) (hρ : H.formRho covAmb x = 0) {r : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis (Option ι) ℝ (TangentSpace I x)) (hb0 : b none = H.radSec x)
    (κ : ι → ℝ) (hκ : ∀ i, H.shapeEStar covAmb x (b (some i)) = κ i • b (some i)) :
    mvfderiv I (fun y ↦ φ y ^ r * meanCurvStar H covAmb y r) x (H.radSec x) =
      (r : ℝ) * φ x ^ r * meanCurvStar H covAmb x r * H.formTau covAmb x (H.radSec x) +
        φ x ^ r * ∑ i : ι, κ i ^ 2 * ((Finset.univ.erase i).val.map κ).esymm (r - 1) := by
  have hφ_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ y ^ r) x :=
    (hSAC.contMDiff_phi.pow r).mdifferentiable (by simp) x
  have hS_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ meanCurvStar H covAmb y r) x :=
    (contMDiff_meanCurvStar H covAmb r).mdifferentiable (by simp) x
  have hprod :
      mvfderiv I (fun y ↦ φ y ^ r * meanCurvStar H covAmb y r) x (H.radSec x) =
        φ x ^ r * mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x (H.radSec x) +
          mvfderiv I (fun y ↦ φ y ^ r) x (H.radSec x) * meanCurvStar H covAmb x r := by
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (H.radSec x))
      (mvfderiv_mul hφ_md hS_md)
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_def] at hm
    rw [hm]; ring
  have h411 := cor411_spaceForm_eq hSSNM hSAC hA hCC x hρ hr
  rw [zero_mul, zero_mul, zero_mul, add_zero] at h411
  have hsign : (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1) = 1 := by
    rw [← pow_add, show (r - 1) + (r - 1) = 2 * (r - 1) by omega, pow_mul, neg_one_sq, one_pow]
  have htr1 :
      (-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ (TangentSpace I x)
          ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap) =
        (r : ℝ) * meanCurvStar H covAmb x r := by
    rw [trace_comp_newtonTransStar H covAmb x hr, ← mul_assoc, ← mul_assoc, hsign, one_mul]
  have hAE0 : H.shapeEStar covAmb x (H.radSec x) = 0 := H.shapeEStar_radSec_of_ssnm hSSNM x
  have htr2 :
      LinearMap.trace ℝ (TangentSpace I x)
          (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap) =
        (-1 : ℝ) ^ (r - 1) *
          ∑ i : ι, κ i ^ 2 * ((Finset.univ.erase i).val.map κ).esymm (r - 1) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_option]
    have hnone :
        (LinearMap.toMatrix b b (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap)) none none = 0 := by
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hb0]
      change (b.repr (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ))
        (newtonTransStar H covAmb x (r - 1) (H.radSec x)))) none = 0
      rw [newtonTransStar_radSec_of_shapeEStar_radSec H covAmb hAE0 (r - 1), map_smul, sq,
        mul_apply_eq_comp, ContinuousLinearMap.coe_coe, hAE0, map_zero, smul_zero, map_zero,
        Finsupp.zero_apply]
    have hsome (i : ι) :
        (LinearMap.toMatrix b b (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
            (newtonTransStar H covAmb x (r - 1)).toLinearMap)) (some i) (some i) =
          (-1 : ℝ) ^ (r - 1) * (κ i ^ 2 * ((Finset.univ.erase i).val.map κ).esymm (r - 1)) := by
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        newtonTransStar_apply_screenBasis H covAmb b hb0 hAE0 κ hκ i (r - 1)]
      have hsq : ((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) (b (some i)) =
          κ i ^ 2 • b (some i) := by
        rw [sq, mul_apply_eq_comp, ContinuousLinearMap.coe_coe, hκ, map_smul, hκ, smul_smul, sq]
      rw [map_smul, hsq, smul_smul, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]; ring
    simp only [Matrix.diag_apply, hnone, zero_add, hsome, ← Finset.mul_sum]
  rw [hprod, h411, mul_add, htr2]
  calc _ = ((-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1)) * φ x ^ r *
          ∑ i : ι, κ i ^ 2 * ((Finset.univ.erase i).val.map κ).esymm (r - 1) +
        φ x ^ r * H.formTau covAmb x (H.radSec x) *
          ((-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ (TangentSpace I x)
            ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
              (newtonTransStar H covAmb x (r - 1)).toLinearMap)) := by ring
    _ = _ := by rw [hsign, one_mul, htr1]; ring

/-- **Duggal–Sahin Theorem 4.5 recovery (`iff` characterization)**: on a SAC half-lightlike
submanifold of constant ambient curvature `c` with `a = 0`, `ρ = 0`, `2 ≤ dim M`, and totally
umbilical screen shape operator ($A_E^*|_S = \kappa_0\,\mathrm{id}_S$), the screen-normalized mean
curvature $K(y) = \varphi(y)\,S_1^*(y) / n$ ($n = \dim M - 1$) satisfies
$$c = 0 \iff E(K) - K\,\tau(E) - K^2\,\varphi^{-1} = 0.$$ -/
theorem duggal_sahin_thm45_iff [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    {c : ℝ} (hCC : IsConstantCurvature covAmb gAmb c)
    (x : M) (hρ : H.formRho covAmb x = 0) (hdim : 2 ≤ Module.finrank ℝ E)
    (κ₀ : ℝ) (humb : ∀ u : TangentSpace I x, H.shapeEStar covAmb x u = κ₀ • H.screenProj x u) :
    let n : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
    let K : M → ℝ := fun y ↦ φ y * (meanCurvStar H covAmb y 1 / n)
    c = 0 ↔
      mvfderiv I K x (H.radSec x) - K x * H.formTau covAmb x (H.radSec x) -
        K x ^ 2 * (φ x)⁻¹ = 0 := by
  intro n K
  have hn_pos : (0 : ℝ) < n := by
    have : (1 : ℕ) ≤ Module.finrank ℝ E - 1 := by omega
    have : (0 : ℕ) < Module.finrank ℝ E - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨b, ε, hε, hb⟩ := H.exists_screen_pseudoOrthonormalBasis x
  let B := H.screenRadBasis x b
  have hcard : (Fintype.card (Fin (Module.finrank ℝ
      (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))) : ℝ) = n := by
    have hfr := Module.finrank_eq_card_basis B
    rw [Fintype.card_option, finrank_ts] at hfr
    have : Fintype.card (Fin (Module.finrank ℝ
        (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))) =
        Module.finrank ℝ E - 1 := by omega
    dsimp only [n]; exact_mod_cast this
  have hPb (i) : H.screenProj x (b i) = (b i : TangentSpace I x) := by
    have h := H.eq_screenProj_add_radForm_smul x (b i)
    have h0 : H.radForm x (b i) = 0 := LinearMap.mem_ker.mp (b i).2
    rw [h0, zero_smul, add_zero] at h; exact h.symm
  have htr1 : meanCurvStar H covAmb x 1 = n * κ₀ := by
    rw [meanCurvStar_one, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fintype.sum_option]
    have hnone : (LinearMap.toMatrix B B (H.shapeEStar covAmb x).toLinearMap) none none = 0 := by
      rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, H.screenRadBasis_none,
        H.shapeEStar_radSec_of_ssnm hSSNM x, map_zero, Finsupp.zero_apply]
    have hsome (i) :
        (LinearMap.toMatrix B B (H.shapeEStar covAmb x).toLinearMap) (some i) (some i) = κ₀ := by
      rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, H.screenRadBasis_some, humb, hPb,
        ← H.screenRadBasis_some x b i, map_smul, B.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp only [Matrix.diag_apply, hnone, zero_add, hsome, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have htr2 : LinearMap.trace ℝ (TangentSpace I x)
      ((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) = n * κ₀ ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fintype.sum_option]
    have hnone : (LinearMap.toMatrix B B ((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)))
        none none = 0 := by
      rw [LinearMap.toMatrix_apply, H.screenRadBasis_none, sq, mul_apply_eq_comp,
        ContinuousLinearMap.coe_coe, H.shapeEStar_radSec_of_ssnm hSSNM x, map_zero, map_zero,
        Finsupp.zero_apply]
    have hsome (i) : (LinearMap.toMatrix B B ((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)))
        (some i) (some i) = κ₀ ^ 2 := by
      rw [LinearMap.toMatrix_apply, H.screenRadBasis_some, sq, mul_apply_eq_comp,
        ContinuousLinearMap.coe_coe, humb (b i), hPb, map_smul, humb (b i), hPb, smul_smul, sq,
        ← H.screenRadBasis_some x b i, map_smul, B.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp only [Matrix.diag_apply, hnone, zero_add, hsome, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have hK_eq : K = fun y ↦ n⁻¹ * (φ y * meanCurvStar H covAmb y 1) :=
    funext fun y ↦ by dsimp [K]; ring
  have hφ_md : MDifferentiableAt I 𝓘(ℝ) φ x := hSAC.contMDiff_phi.mdifferentiable (by simp) x
  have hS_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ meanCurvStar H covAmb y 1) x :=
    (contMDiff_meanCurvStar H covAmb 1).mdifferentiable (by simp) x
  have hdK : mvfderiv I K x (H.radSec x) =
      n⁻¹ * (φ x * mvfderiv I (fun y ↦ meanCurvStar H covAmb y 1) x (H.radSec x) +
        mvfderiv I φ x (H.radSec x) * meanCurvStar H covAmb x 1) := by
    have hprod_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ y * meanCurvStar H covAmb y 1) x :=
      hφ_md.mul hS_md
    rw [hK_eq, mvfderiv_const_mul' hprod_md]
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (H.radSec x))
      (mvfderiv_mul hφ_md hS_md)
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_def] at hm
    change n⁻¹ * (mvfderiv I (fun y ↦ φ y * meanCurvStar H covAmb y 1) x (H.radSec x)) = _
    rw [hm]; ring
  have hKx : K x = φ x * κ₀ := by dsimp [K]; rw [htr1]; field_simp
  have hφ_ne : φ x ≠ 0 := hSAC.phi_ne_zero x
  rw [cor411_spaceForm_iff_one hSSNM hSAC hA hCC x hρ hdim, hdK, htr2, hKx]
  constructor
  · intro heq; rw [heq, htr1]; field_simp; ring
  · intro heq
    have hmul : n * (n⁻¹ * (φ x * mvfderiv I (fun y ↦ meanCurvStar H covAmb y 1) x (H.radSec x) +
        mvfderiv I φ x (H.radSec x) * meanCurvStar H covAmb x 1) -
        φ x * κ₀ * H.formTau covAmb x (H.radSec x) - (φ x * κ₀) ^ 2 * (φ x)⁻¹) = 0 := by
      rw [heq, mul_zero]
    rw [htr1] at hmul ⊢
    field_simp at hmul ⊢
    linarith

/-- **Duggal–Sahin Theorem 4.5 ODE** ($c = 0$ specialization):
$E(K) - K\,\tau(E) - K^2\,\varphi^{-1} = 0$. -/
theorem duggal_sahin_thm45_ode [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hA : ∀ y : M, H.reebA SAmb y = 0)
    (hCC : IsConstantCurvature covAmb gAmb 0)
    (x : M) (hρ : H.formRho covAmb x = 0) (hdim : 2 ≤ Module.finrank ℝ E)
    (κ₀ : ℝ) (humb : ∀ u : TangentSpace I x, H.shapeEStar covAmb x u = κ₀ • H.screenProj x u) :
    let n : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
    let K : M → ℝ := fun y ↦ φ y * (meanCurvStar H covAmb y 1 / n)
    mvfderiv I K x (H.radSec x) - K x * H.formTau covAmb x (H.radSec x) -
      K x ^ 2 * (φ x)⁻¹ = 0 :=
  (duggal_sahin_thm45_iff hSSNM hSAC hA hCC x hρ hdim κ₀ humb).mp rfl

end Section42General

section Prop49LiteralDisproof

private abbrev covSSNM5 :
    CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun y : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :=
  flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5

private lemma flatCosymplecticModel5_η_apply' (y : Fin 5 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y) :
    flatCosymplecticModel5.η y v = (v : Fin 5 → ℝ) (Fin.last 4) :=
  flatCosymplecticModel5_def ▸ flatAlmostContact_η_apply (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 y v

private lemma flatCosymplecticMetric5_vec_apply' (x : Fin 5 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    flatCosymplecticMetric5 x u v =
      -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 :=
  (flatCosymplecticMetric5_apply x u v).trans (LinearMap.BilinForm.lightlikeModel5Bilin_apply u v)

private lemma curvatureTensor_ssnm_flatCosymplecticModel5 (x : Fin 5 → ℝ)
    (u v w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    covSSNM5.curvatureTensor x u v w =
      ((v : Fin 5 → ℝ) (Fin.last 4) * (w : Fin 5 → ℝ) (Fin.last 4)) • u -
        ((u : Fin 5 → ℝ) (Fin.last 4) * (w : Fin 5 → ℝ) (Fin.last 4)) • v := by
  have hR := curvatureTensor_ssnm_flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 x u v w
  have hconn : covSSNM5 =
      (flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5).semiSymmetricNonMetricConn
        (flatAlmostContactLC 2) := by
    ext Y y z; dsimp only [covSSNM5]
    rw [semiSymmetricNonMetricConn_apply, semiSymmetricNonMetricConn_apply,
      flatCosymplecticLC5_def, flatCosymplecticModel5_η_apply', flatAlmostContact_η_apply]
  have hcurv : ∀ (c₁ c₂ : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun y : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y))
      [ContMDiffCovariantDerivative c₁ ∞] [ContMDiffCovariantDerivative c₂ ∞],
      c₁ = c₂ → c₁.curvatureTensor x u v w = c₂.curvatureTensor x u v w := by
    rintro c₁ _ _ _ rfl; rfl
  exact (hcurv _ _ hconn).trans hR

private lemma ssnmHelix_mfderiv_zero (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ)) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm (0 : Fin 3 → ℝ) v :
        Fin 5 → ℝ) =
      ![(v : Fin 3 → ℝ) 0, (v : Fin 3 → ℝ) 1, (v : Fin 3 → ℝ) 0, 0, (v : Fin 3 → ℝ) 2] := by
  rw [ssnmHelixHalfLightlike_imm]
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 2
  have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.exp (x 0)) p0 (0 : Fin 3 → ℝ) := by
    have h := (Real.hasDerivAt_exp (0 : ℝ)).comp_hasFDerivAt (0 : Fin 3 → ℝ) p0.hasFDerivAt
    rw [Real.exp_zero, one_smul] at h; exact h
  have hc : HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.cos (x 1)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt (0 : Fin 3 → ℝ) p1.hasFDerivAt
    rw [Real.sin_zero, neg_zero, zero_smul ℝ p1] at h; exact h
  have hs : HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.sin (x 1)) p1 (0 : Fin 3 → ℝ) := by
    have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt (0 : Fin 3 → ℝ) p1.hasFDerivAt
    rw [Real.cos_zero, one_smul] at h; exact h
  let D : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ := ![p0, p1, p0, 0, p2]
  have hfd : HasFDerivAt (ssnmHelixImm : (Fin 3 → ℝ) → (Fin 5 → ℝ))
      (ContinuousLinearMap.pi D) (0 : Fin 3 → ℝ) := by
    rw [ssnmHelixImm_def]; refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · simpa [D, Pi.mul_def] using h0.mul hc
    · simpa [D, Pi.mul_def] using h0.mul hs
    · exact h0
    · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
    · exact p2.hasFDerivAt
  rw [hfd.hasMFDerivAt.mfderiv]; change (ContinuousLinearMap.pi D v : Fin 5 → ℝ) = _
  ext i; fin_cases i <;> rfl

private lemma ssnmHelix_meanCurvStar_one (y : Fin 3 → ℝ) :
    meanCurvStar ssnmHelixHalfLightlike covSSNM5 y 1 = -Real.sqrt 2 * Real.exp (-y 0) := by
  rw [meanCurvStar_one]
  let B : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) := Pi.basisFun ℝ (Fin 3)
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  have hact (k : Fin 3) : (B.repr (ssnmHelixHalfLightlike.shapeEStar covSSNM5 y (B k))) k =
      if k = 1 then -Real.sqrt 2 * Real.exp (-y 0) else 0 := by
    rw [ssnmHelixHalfLightlike_shapeEStar]
    change ((Pi.basisFun ℝ (Fin 3)).repr
      ![0, -Real.sqrt 2 * Real.exp (-y 0) * ((Pi.basisFun ℝ (Fin 3)) k : Fin 3 → ℝ) 1, 0]) k = _
    rw [Pi.basisFun_repr, Pi.basisFun_apply]; fin_cases k <;> simp
  rw [hact 0, hact 1, hact 2]; norm_num

private lemma ssnmHelix_mvfderiv_meanCurvStar_one_zero :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ meanCurvStar ssnmHelixHalfLightlike covSSNM5 y 1)
        (0 : Fin 3 → ℝ) (ssnmHelixHalfLightlike.radSec 0) = 2 := by
  rw [show (fun y : Fin 3 → ℝ ↦ meanCurvStar ssnmHelixHalfLightlike covSSNM5 y 1) =
    fun y ↦ -Real.sqrt 2 * Real.exp (-y 0) from funext ssnmHelix_meanCurvStar_one]
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  have h1 := (Real.hasDerivAt_exp (-(0 : ℝ))).comp_hasFDerivAt (0 : Fin 3 → ℝ) p0.hasFDerivAt.neg
  have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -Real.sqrt 2 * Real.exp (-y 0))
      (Real.sqrt 2 • p0) (0 : Fin 3 → ℝ) := by
    have h2 := h1.const_smul (-Real.sqrt 2)
    rw [show (-Real.sqrt 2) • (Real.exp (-(0 : ℝ)) • -p0) = Real.sqrt 2 • p0 by
      ext w; simp [p0]] at h2; exact h2
  rw [mvfderiv_eq_fderiv, hfd.fderiv]
  change Real.sqrt 2 * (ssnmHelixHalfLightlike.radSec 0 : Fin 3 → ℝ) 0 = 2
  rw [ssnmHelixHalfLightlike_radSec]
  change Real.sqrt 2 * (Real.sqrt 2 * Real.exp (-(0 : Fin 3 → ℝ) 0)) = 2
  simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma ssnmHelix_trace_shapeEStar_sq_zero :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
      (((ssnmHelixHalfLightlike.shapeEStar covSSNM5 0).toLinearMap ^ (2 : ℕ)) ∘ₗ
        (newtonTransStar ssnmHelixHalfLightlike covSSNM5 0 0).toLinearMap) = 2 := by
  rw [show ((ssnmHelixHalfLightlike.shapeEStar covSSNM5 0).toLinearMap ^ (2 : ℕ)) ∘ₗ
      (newtonTransStar ssnmHelixHalfLightlike covSSNM5 0 0).toLinearMap =
      (ssnmHelixHalfLightlike.shapeEStar covSSNM5 0).toLinearMap ^ (2 : ℕ) by
    rw [newtonTransStar_zero]; exact LinearMap.comp_id _]
  let B : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ)) :=
    Pi.basisFun ℝ (Fin 3)
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, sq, mul_apply_eq_comp,
    ContinuousLinearMap.coe_coe]
  have hact (k : Fin 3) : (B.repr (ssnmHelixHalfLightlike.shapeEStar covSSNM5 0
      (ssnmHelixHalfLightlike.shapeEStar covSSNM5 0 (B k)))) k = if k = 1 then 2 else 0 := by
    rw [ssnmHelixHalfLightlike_shapeEStar, ssnmHelixHalfLightlike_shapeEStar]
    change ((Pi.basisFun ℝ (Fin 3)).repr
      ![0, -Real.sqrt 2 * Real.exp (-(0 : Fin 3 → ℝ) 0) *
        (![0, -Real.sqrt 2 * Real.exp (-(0 : Fin 3 → ℝ) 0) *
          ((Pi.basisFun ℝ (Fin 3)) k : Fin 3 → ℝ) 1, 0] : Fin 3 → ℝ) 1, 0]) k = _
    rw [Pi.basisFun_repr, Pi.basisFun_apply]
    fin_cases k <;> simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hact 0, hact 1, hact 2]; norm_num

private lemma ssnmHelix_curv_zero (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ)) :
    flatCosymplecticMetric5 (ssnmHelixHalfLightlike.imm 0)
      (covSSNM5.curvatureTensor (ssnmHelixHalfLightlike.imm 0)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm 0 v)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm 0
          (ssnmHelixHalfLightlike.radSec 0))
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm 0 v))
      (ssnmHelixHalfLightlike.nullTransSec 0) = -((v : Fin 3 → ℝ) 2 ^ 2) := by
  rw [curvatureTensor_ssnm_flatCosymplecticModel5, map_sub, map_smul, map_smul, sub_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ssnmHelixHalfLightlike.apply_radSec_nullTransSec 0]
  have h4E : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm (0 : Fin 3 → ℝ)
      (ssnmHelixHalfLightlike.radSec 0) : Fin 5 → ℝ) (Fin.last 4) = 0 := by
    rw [ssnmHelix_mfderiv_zero]; change (ssnmHelixHalfLightlike.radSec 0 : Fin 3 → ℝ) 2 = 0
    rw [ssnmHelixHalfLightlike_radSec]; rfl
  have h4v : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm (0 : Fin 3 → ℝ)
      v : Fin 5 → ℝ) (Fin.last 4) = (v : Fin 3 → ℝ) 2 := by rw [ssnmHelix_mfderiv_zero]; rfl
  rw [h4E, h4v]; ring

private def ssnmHelixScreenEquiv :
    (LinearMap.ker (ssnmHelixHalfLightlike.radForm (0 : Fin 3 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) →ₗ[ℝ] ℝ)) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![(v.1 : Fin 3 → ℝ) 1, (v.1 : Fin 3 → ℝ) 2]
  invFun c := let w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) := ![0, c 0, c 1]
    ⟨w, show ssnmHelixHalfLightlike.radForm 0 w = 0 by
      rw [ssnmHelixHalfLightlike_radForm]; simp [w]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv v := by
    have hv0 : (v.1 : Fin 3 → ℝ) 0 = 0 := by
      have hv : ssnmHelixHalfLightlike.radForm 0 v.1 = 0 := LinearMap.mem_ker.mp v.2
      rw [ssnmHelixHalfLightlike_radForm] at hv
      exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero
        (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))) (Real.exp_ne_zero _))
    apply Subtype.ext; refine funext fun i ↦ ?_; fin_cases i <;> simp [hv0]
  right_inv _ := by ext i; fin_cases i <;> rfl

private lemma ssnmHelix_screenBasis_val :
    ((Module.Basis.ofEquivFun ssnmHelixScreenEquiv 0).1 : Fin 3 → ℝ) = ![0, 1, 0] ∧
    ((Module.Basis.ofEquivFun ssnmHelixScreenEquiv 1).1 : Fin 3 → ℝ) = ![0, 0, 1] := by
  refine ⟨?_, ?_⟩
  · rw [show Module.Basis.ofEquivFun ssnmHelixScreenEquiv 0 =
        ssnmHelixScreenEquiv.symm (Pi.single 0 1) by apply ssnmHelixScreenEquiv.injective; simp]
    refine funext fun k ↦ ?_; fin_cases k <;> simp [ssnmHelixScreenEquiv]
  · rw [show Module.Basis.ofEquivFun ssnmHelixScreenEquiv 1 =
        ssnmHelixScreenEquiv.symm (Pi.single 1 1) by apply ssnmHelixScreenEquiv.injective; simp]
    refine funext fun k ↦ ?_; fin_cases k <;> simp [ssnmHelixScreenEquiv]

private lemma ssnmHelix_screenBasis_metric :
    let b := Module.Basis.ofEquivFun ssnmHelixScreenEquiv
    ∀ i j : Fin 2, ssnmHelixHalfLightlike.inducedMetric 0 (b i) (b j) =
      if i = j then (![-1, 1] : Fin 2 → ℝ) i else 0 := by
  intro b i j; obtain ⟨hb0, hb1⟩ := ssnmHelix_screenBasis_val
  have hv (k : Fin 2) : ((b k).1 : Fin 3 → ℝ) = if k = 0 then ![0, 1, 0] else ![0, 0, 1] := by
    fin_cases k <;> [exact hb0; exact hb1]
  rw [ssnmHelixHalfLightlike.inducedMetric_apply, flatCosymplecticMetric5_vec_apply',
    ssnmHelix_mfderiv_zero, ssnmHelix_mfderiv_zero, hv i, hv j]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma ssnmHelix_curv_sum :
    let b := Module.Basis.ofEquivFun ssnmHelixScreenEquiv
    (∑ i : Fin 2, (![-1, 1] : Fin 2 → ℝ) i *
      flatCosymplecticMetric5 (ssnmHelixHalfLightlike.imm 0)
        (covSSNM5.curvatureTensor (ssnmHelixHalfLightlike.imm 0)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm 0 (b i))
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm 0
            (ssnmHelixHalfLightlike.radSec 0))
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ssnmHelixHalfLightlike.imm 0
            (newtonTransStar ssnmHelixHalfLightlike covSSNM5 0 0 (b i))))
        (ssnmHelixHalfLightlike.nullTransSec 0)) = -1 := by
  intro b; obtain ⟨hb0, hb1⟩ := ssnmHelix_screenBasis_val
  simp only [newtonTransStar_zero, ContinuousLinearMap.id_apply, Fin.sum_univ_two]
  rw [ssnmHelix_curv_zero (b 0), ssnmHelix_curv_zero (b 1), hb0, hb1]; norm_num

/-- **Disproof of literal Proposition 4.9 (Eq. `(4.13)`)**: on `ssnmHelixHalfLightlike`
inside the flat indefinite cosymplectic (hence nearly cosymplectic) manifold
`flatCosymplecticModel5` under its SSNM connection (`φ = -1/4`, `a = 0`,
`S_1^*(t, s, z) = -√2 e^{-t}`, `T_0^* = I`, `\mathcal{N}_0^* = 0`), every hypothesis of Proposition
4.9 holds, yet at `r = 1` and `X = E_0` the LHS is `0` while the paper's literal RHS evaluates to
`-1/2 + 1/2 + (-1) = -1 ≠ 0` because $\overline{R}^{\mathrm{SSNM}}$ is not
$\overline{g}$-skew-symmetric in its last two arguments. -/
theorem prop49_literal_disproof :
    let H := ssnmHelixHalfLightlike
    let covS := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
    let φ : (Fin 3 → ℝ) → ℝ := fun _ ↦ -1 / 4
    flatCosymplecticModel5.IsNearlyCosymplectic flatCosymplecticLC5 ∧
    flatCosymplecticModel5.IsSemiSymmetricNonMetricConn covS ∧
    IsScreenAlmostConformal H flatCosymplecticModel5 covS φ ∧
    ∃ (b : Module.Basis (Fin 2) ℝ
        (LinearMap.ker (H.radForm (0 : Fin 3 → ℝ) :
          TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) →ₗ[ℝ] ℝ)))
      (ε : Fin 2 → ℝ),
      let Lhs := H.inducedMetric 0
        (H.divEndoInduced covS (fun y ↦ newtonTransN H covS y 1) 0) (H.radSec 0)
      let Rhs :=
        (-1 : ℝ) ^ (1 - 1) * H.radForm 0 (H.radSec 0) *
            (φ 0 ^ 1 * mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ meanCurvStar H covS y 1) 0 (H.radSec 0) +
              mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ φ y ^ 1) 0 (H.radSec 0) * meanCurvStar H covS 0 1 +
              mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
                (fun y ↦ sacMeanCurvShift H flatCosymplecticModel5 covS φ y 1) 0 (H.radSec 0)) -
          φ 0 ^ 1 * H.radForm 0 (H.radSec 0) *
            LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
              (((H.shapeEStar covS 0).toLinearMap ^ (2 : ℕ)) ∘ₗ
                (newtonTransStar H covS 0 0).toLinearMap) +
          ∑ i : Fin 2, ε i *
            flatCosymplecticMetric5 (H.imm 0)
              (covS.curvatureTensor (H.imm 0)
                (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm 0 (b i))
                (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm 0 (H.radSec 0))
                (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm 0
                  (newtonTransStar H covS 0 0 (b i))))
              (H.nullTransSec 0)
      (∀ i, ε i ^ 2 = 1) ∧
      (∀ i j, H.inducedMetric 0 (b i) (b j) = if i = j then ε i else 0) ∧
      Lhs = 0 ∧ Rhs = -1 ∧ Lhs ≠ Rhs := by
  intro H covS φ
  have hNC : flatCosymplecticModel5.IsNearlyCosymplectic flatCosymplecticLC5 := by
    rw [flatCosymplecticModel5_def, flatCosymplecticLC5_def]
    exact isNearlyCosymplectic_flatAlmostContact _ _
  have hSSNM : flatCosymplecticModel5.IsSemiSymmetricNonMetricConn covS :=
    flatCosymplecticModel5.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
      isLeviCivitaConnection_flatCosymplecticLC5
  have hJd : mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ sacMeanCurvShift H flatCosymplecticModel5 covS φ y 1)
      (0 : Fin 3 → ℝ) (H.radSec 0) = 0 := by
    rw [show (fun y ↦ sacMeanCurvShift H flatCosymplecticModel5 covS φ y 1) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ sacMeanCurvShift_of_reebA_eq_zero H flatCosymplecticModel5 covS φ
        (ssnmHelixHalfLightlike_reebA y) 1, mvfderiv_const, zero_apply]
  have hφd : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ φ y ^ 1)
      (0 : Fin 3 → ℝ) (H.radSec 0) = 0 := by
    rw [show (fun y : Fin 3 → ℝ ↦ φ y ^ 1) = fun _ ↦ (-1 / 4 : ℝ) from funext fun _ ↦ pow_one _,
      mvfderiv_const, zero_apply]
  have hLHS : H.inducedMetric 0 (H.divEndoInduced covS (fun y ↦ newtonTransN H covS y 1) 0)
      (H.radSec 0) = 0 := H.inducedMetric_radSec_right 0 _
  refine ⟨hNC, hSSNM, ssnmHelixHalfLightlike_isSAC,
    Module.Basis.ofEquivFun ssnmHelixScreenEquiv, ![-1, 1],
    fun i ↦ by fin_cases i <;> norm_num, ssnmHelix_screenBasis_metric, hLHS, ?_⟩
  refine (fun hR ↦ ⟨hR, by rw [hLHS, hR]; norm_num⟩) ?_
  have hdS1 := ssnmHelix_mvfderiv_meanCurvStar_one_zero
  have htr2 := ssnmHelix_trace_shapeEStar_sq_zero
  have hR := ssnmHelix_curv_sum
  dsimp only [covSSNM5] at hdS1 htr2 hR
  rw [H.radForm_radSec 0, hJd, hφd]; dsimp only [H, covS, φ]; erw [hdS1, htr2, hR]; norm_num

end Prop49LiteralDisproof

end Papers.arxiv_1608_02516
