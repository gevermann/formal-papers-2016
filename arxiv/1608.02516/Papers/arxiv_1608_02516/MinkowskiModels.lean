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

public import Papers.arxiv_1608_02516.Defs
public import PaperLib.Geometry.Contact.AdSQuadric
public import PaperLib.Geometry.Contact.IndefiniteFlatKenmotsu
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeDivergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Section 5 Models: `H̄`-Half-Lightlike Submanifolds and `AdSQuadric5` Counterexample

This module formalizes the geometric definitions, sharp characterizations, and strictly nearly
cosymplectic `AdSQuadric5` counterexample underlying Section 5 of Massamba–Ssekajja
(`arXiv:1608.02516v1`):

1. **Definition 5.2 (`IsHHalfLightlike`) and sharp characterization of Proposition 5.1**:
   - `IsInScreenPerp`, `IsInScreen`, and `IsHHalfLightlike` ($\overline{H}(S(TM)^\perp) \subseteq
     S(TM)$).
   - `prop51_sharp_iff`: under `IsLeviCivitaConnection` and `IsNearlyCosymplectic`,
     `IsHHalfLightlike` is equivalent to the vanishing of the three off-diagonal pairings
     $\overline{g}(\overline{H}(d\iota E), N) = \overline{g}(\overline{H}(d\iota E), W) =
     \overline{g}(\overline{H} N, W) = 0$.
   - `isHHalfLightlike_of_isCosymplectic` and `flatModel5HalfLightlike_isHHalfLightlike`.
2. **Disproof of literal Proposition 5.1 on `AdSQuadric5`**:
   - Constructs a `3`-dimensional half-lightlike submanifold `adsQuadric5CounterexampleHL` of the
     strictly nearly cosymplectic `5`-manifold `(AdSQuadric5, adsQuadric5AlmostContact,
     adsQuadric5LC)` with tangential Reeb vector field $\xi \in \Gamma(TM)$ and
     $\overline{g}(\overline{H}(d\iota E), N) = 1 \neq 0$, refuting literal Proposition 5.1
     (`prop51_disproof_adsQuadric5`).

All declarations live strictly in `namespace Papers.arxiv_1608_02516` under standard Lean axioms.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Function Manifold MeasureTheory
  Metric Set TauCeti.Manifold VectorField
open HalfLightlikeSubmanifold IndefiniteAlmostContactMetric
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_1608_02516

/-! ### 1. Definition 5.2 (`IsHHalfLightlike`) and Sharp Proposition 5.1 -/

section HHalfLightlike

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

/-- Ambient membership in the screen-orthogonal distribution $S(TM)^\perp$ at `x`:
$\overline{g}(v, d\iota_x u) = 0$ for all screen vectors $u \in S(T_x M)$. -/
def IsInScreenPerp (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) : Prop :=
  ∀ u : TangentSpace I x, H.screenProj x u = u →
    gAmb (H.imm x) v (mfderiv I J H.imm x u) = 0

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Unapplied definition of `IsInScreenPerp`. -/
theorem isInScreenPerp_def (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) :
    IsInScreenPerp H x v ↔
      ∀ u : TangentSpace I x, H.screenProj x u = u →
        gAmb (H.imm x) v (mfderiv I J H.imm x u) = 0 :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- The pushed-forward radical vector $d\iota_x E_x$ belongs to $S(T_x M)^\perp$. -/
@[simp] theorem isInScreenPerp_radSec (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M) :
    IsInScreenPerp H x (mfderiv I J H.imm x (H.radSec x)) := fun u _ ↦
  H.apply_radSec_mfderiv x u

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The null transversal vector $N_x$ belongs to $S(T_x M)^\perp$. -/
@[simp] theorem isInScreenPerp_nullTransSec (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M) :
    IsInScreenPerp H x (H.nullTransSec x) := fun u hu ↦ by
  rw [← hu]; exact H.apply_nullTransSec_screenProj x u

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- The screen transversal vector $W_x$ belongs to $S(T_x M)^\perp$. -/
@[simp] theorem isInScreenPerp_screenTransSec (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M) :
    IsInScreenPerp H x (H.screenTransSec x) := fun u _ ↦
  H.apply_screenTransSec_mfderiv x u

/-- Exact span characterization of $S(T_x M)^\perp$: a vector lies in $S(T_x M)^\perp$ iff it is a
linear combination of $d\iota_x E_x$, $N_x$, and $W_x$. -/
theorem isInScreenPerp_iff_decomp (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) :
    IsInScreenPerp H x v ↔
      ∃ cE cN cW : ℝ,
        v = cE • mfderiv I J H.imm x (H.radSec x) + cN • H.nullTransSec x +
          cW • H.screenTransSec x := by
  constructor
  · intro hv
    let u := H.ambientTanProj x v
    let s := H.screenProj x u
    have hs_orth : ∀ w : TangentSpace I x, H.screenRadMetric x s w = 0 := fun w ↦ by
      rw [H.screenRadMetric_screenProj_left, ← H.inducedMetric_screenProj_right,
        H.inducedMetric_apply]
      have hdec := H.eq_mfderiv_ambientTanProj_add_transversal x v
      have hpair := congrArg (fun z ↦ gAmb (H.imm x) z (mfderiv I J H.imm x (H.screenProj x w)))
        hdec
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        H.apply_nullTransSec_screenProj, H.apply_screenTransSec_mfderiv, mul_zero, add_zero]
        at hpair
      have hv0 : gAmb (H.imm x) v (mfderiv I J H.imm x (H.screenProj x w)) = 0 :=
        hv (H.screenProj x w) (H.screenProj_idem x w)
      exact hpair.symm.trans hv0
    have hs0 : s = 0 := (H.screenRadMetric.nondegenerate x).1 s hs_orth
    have hu_eq : u = H.radForm x u • H.radSec x := by
      have h := H.eq_screenProj_add_radForm_smul x u
      change u = s + H.radForm x u • H.radSec x at h
      rw [hs0, zero_add] at h; exact h
    refine ⟨H.radForm x u, gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)),
      H.screenTransSign * gAmb (H.imm x) v (H.screenTransSec x), ?_⟩
    have hdec := H.eq_mfderiv_ambientTanProj_add_transversal x v
    change v = mfderiv I J H.imm x u + _ + _ at hdec
    rw [hu_eq, map_smul] at hdec
    exact hdec
  · rintro ⟨cE, cN, cW, rfl⟩ u hu
    have hNu : gAmb (H.imm x) (H.nullTransSec x) (mfderiv I J H.imm x u) = 0 := by
      rw [← hu]; exact H.apply_nullTransSec_screenProj x u
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      H.apply_radSec_mfderiv, H.apply_screenTransSec_mfderiv, hNu, mul_zero, add_zero]

/-- Ambient membership in the pushed-forward screen distribution $d\iota_x(S(T_x M))$. -/
def IsInScreen (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) : Prop :=
  ∃ u : TangentSpace I x, H.screenProj x u = u ∧ mfderiv I J H.imm x u = v

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Unapplied definition of `IsInScreen`. -/
theorem isInScreen_def (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) :
    IsInScreen H x v ↔
      ∃ u : TangentSpace I x, H.screenProj x u = u ∧ mfderiv I J H.imm x u = v :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- The zero ambient tangent vector lies in the screen image $d\iota_x(S(T_x M))$. -/
@[simp] theorem isInScreen_zero (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M) :
    IsInScreen H x 0 :=
  ⟨0, map_zero _, map_zero _⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Projection characterization of `IsInScreen`. -/
theorem isInScreen_iff_ambientTanProj (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) :
    IsInScreen H x v ↔
      mfderiv I J H.imm x (H.screenProj x (H.ambientTanProj x v)) = v := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [H.ambientTanProj_mfderiv, hu]
  · intro hv
    exact ⟨H.screenProj x (H.ambientTanProj x v), H.screenProj_idem x _, hv⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Orthogonality characterization of $d\iota_x(S(T_x M)) = (S(T_x M)^\perp)^\perp$: a vector lies
in the pushed-forward screen iff it is $\overline{g}$-orthogonal to $d\iota_x E_x$, $N_x$, and
$W_x$. -/
theorem isInScreen_iff_orth_screenPerp (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M)
    (v : TangentSpace J (H.imm x)) :
    IsInScreen H x v ↔
      gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)) = 0 ∧
        gAmb (H.imm x) v (H.nullTransSec x) = 0 ∧
        gAmb (H.imm x) v (H.screenTransSec x) = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨H.apply_mfderiv_radSec x u, ?_, H.apply_mfderiv_screenTransSec x u⟩
    rw [← hu]; exact H.apply_screenProj_nullTransSec x u
  · rintro ⟨hE, hN, hW⟩
    rw [isInScreen_iff_ambientTanProj]
    have hrad : H.radForm x (H.ambientTanProj x v) = 0 := by
      rw [H.radForm_ambientTanProj, hN]
    have hP : H.screenProj x (H.ambientTanProj x v) = H.ambientTanProj x v := by
      have h := H.eq_screenProj_add_radForm_smul x (H.ambientTanProj x v)
      rw [hrad, zero_smul, add_zero] at h; exact h.symm
    rw [hP, H.mfderiv_ambientTanProj_eq_sub, hE, hW, zero_smul, mul_zero, zero_smul, sub_zero,
      sub_zero]

/-- **Definition 5.2 (`arXiv:1608.02516`)**: a half-lightlike submanifold `H` of an indefinite
almost contact metric manifold `(N, SAmb, gAmb)` with Levi-Civita connection `cov₀` is an
$\overline{H}$-half-lightlike submanifold if $\overline{H}(S(TM)^\perp) \subseteq S(TM)$. -/
def IsHHalfLightlike (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) : Prop :=
  ∀ (x : M) (v : TangentSpace J (H.imm x)),
    IsInScreenPerp H x v → IsInScreen H x (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) v)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `IsHHalfLightlike`. -/
theorem isHHalfLightlike_def (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) :
    IsHHalfLightlike H SAmb cov₀ ↔
      ∀ (x : M) (v : TangentSpace J (H.imm x)),
        IsInScreenPerp H x v → IsInScreen H x (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) v) :=
  Iff.rfl

/-- **Sharp characterization of Proposition 5.1**: on an indefinite nearly cosymplectic manifold
`(N, SAmb, cov₀)` (where $\overline{H}$ is $\overline{g}$-skew-symmetric), a half-lightlike
submanifold `H` is $\overline{H}$-half-lightlike iff the three off-diagonal pairings
$\overline{g}(\overline{H}(d\iota E), N)$, $\overline{g}(\overline{H}(d\iota E), W)$, and
$\overline{g}(\overline{H} N, W)$ vanish everywhere on `M`. -/
theorem prop51_sharp_iff [T2Space N] (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection cov₀)
    (hNC : SAmb.IsNearlyCosymplectic cov₀) :
    IsHHalfLightlike H SAmb cov₀ ↔
      ∀ x : M,
        gAmb (H.imm x)
            (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (mfderiv I J H.imm x (H.radSec x)))
            (H.nullTransSec x) = 0 ∧
          gAmb (H.imm x)
            (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (mfderiv I J H.imm x (H.radSec x)))
            (H.screenTransSec x) = 0 ∧
          gAmb (H.imm x)
            (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (H.nullTransSec x))
            (H.screenTransSec x) = 0 := by
  constructor
  · intro hH x
    have hE := (isInScreen_iff_orth_screenPerp H x _).mp (hH x _ (isInScreenPerp_radSec H x))
    have hN := (isInScreen_iff_orth_screenPerp H x _).mp (hH x _ (isInScreenPerp_nullTransSec H x))
    exact ⟨hE.2.1, hE.2.2, hN.2.2⟩
  · intro h0 x v hv
    obtain ⟨cE, cN, cW, rfl⟩ := (isInScreenPerp_iff_decomp H x v).mp hv
    obtain ⟨hEN, hEW, hNW⟩ := h0 x
    have hself := SAmb.apply_nearlyCosymplecticOp_self_of_isLeviCivitaConnection hLC hNC (H.imm x)
    have hskew := SAmb.apply_nearlyCosymplecticOp_left_of_isLeviCivitaConnection hLC hNC (H.imm x)
    have hNE : gAmb (H.imm x) (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (H.nullTransSec x))
        (mfderiv I J H.imm x (H.radSec x)) = 0 := by
      rw [hskew, gAmb.apply_comm, hEN, neg_zero]
    have hWE : gAmb (H.imm x) (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (H.screenTransSec x))
        (mfderiv I J H.imm x (H.radSec x)) = 0 := by
      rw [hskew, gAmb.apply_comm, hEW, neg_zero]
    have hWN : gAmb (H.imm x) (SAmb.nearlyCosymplecticOp cov₀ (H.imm x) (H.screenTransSec x))
        (H.nullTransSec x) = 0 := by
      rw [hskew, gAmb.apply_comm, hNW, neg_zero]
    rw [isInScreen_iff_orth_screenPerp]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hself, hEN, hEW, hNW, hNE, hWE, hWN, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Cosymplectic validity**: every half-lightlike submanifold of an indefinite cosymplectic
manifold ($\overline{H} = 0$) is automatically $\overline{H}$-half-lightlike. -/
theorem isHHalfLightlike_of_isCosymplectic (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hC : SAmb.IsCosymplectic cov₀) :
    IsHHalfLightlike H SAmb cov₀ := fun x v _ ↦ by
  rw [hC.nearlyCosymplecticOp_eq_zero (H.imm x), zero_apply]
  exact isInScreen_zero H x

/-- Every tilted flat model `flatModel5HalfLightlike a` is $\overline{H}$-half-lightlike in the
flat cosymplectic `5`-manifold `(Fin 5 → ℝ, flatCosymplecticModel5, flatCosymplecticLC5)`. -/
theorem flatModel5HalfLightlike_isHHalfLightlike (a : ℝ) :
    IsHHalfLightlike (flatModel5HalfLightlike a) flatCosymplecticModel5 flatCosymplecticLC5 :=
  isHHalfLightlike_of_isCosymplectic (flatModel5HalfLightlike a) flatCosymplecticModel5
    isCosymplectic_flatCosymplecticModel5

end HHalfLightlike

/-! ### 2. Disproof of Literal Proposition 5.1 (`KK1`) on `AdSQuadric5` -/

section AdSQuadric5Counterexample

private def adsSlicePhi (x : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![Real.cosh (x 2) * Real.cosh (x 1), Real.sinh (x 2) * Real.sinh (x 1), x 0, 0,
    Real.sinh (x 2) * Real.cosh (x 1), Real.cosh (x 2) * Real.sinh (x 1), x 0]

private lemma adsSlicePhi_mem (x : Fin 3 → ℝ) :
    adsSlicePhi x 3 = 0 ∧ splitOctonionBilin (adsSlicePhi x) (adsSlicePhi x) = 1 := by
  refine ⟨rfl, ?_⟩
  simp only [adsSlicePhi, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.cosh_sq_sub_sinh_sq (x 1)
  have h2 := Real.cosh_sq_sub_sinh_sq (x 2)
  nlinarith

private lemma real_contDiff_cosh : ContDiff ℝ ∞ Real.cosh := by
  have heq : Real.cosh = fun t : ℝ ↦ (Real.exp t + Real.exp (-t)) / 2 :=
    funext Real.cosh_eq
  rw [heq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma real_contDiff_sinh : ContDiff ℝ ∞ Real.sinh := by
  have heq : Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 :=
    funext Real.sinh_eq
  rw [heq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma adsSlicePhi_contDiff : ContDiff ℝ ∞ adsSlicePhi := by
  rw [contDiff_pi]
  intro m
  have hp (j : Fin 3) : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ x j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
  fin_cases m
  · exact (real_contDiff_cosh.comp (hp 2)).mul (real_contDiff_cosh.comp (hp 1))
  · exact (real_contDiff_sinh.comp (hp 2)).mul (real_contDiff_sinh.comp (hp 1))
  · exact hp 0
  · exact contDiff_const
  · exact (real_contDiff_sinh.comp (hp 2)).mul (real_contDiff_cosh.comp (hp 1))
  · exact (real_contDiff_cosh.comp (hp 2)).mul (real_contDiff_sinh.comp (hp 1))
  · exact hp 0

private def adsSliceDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ![u 2 * (Real.sinh (x 2) * Real.cosh (x 1)) + u 1 * (Real.cosh (x 2) * Real.sinh (x 1)),
          u 2 * (Real.cosh (x 2) * Real.sinh (x 1)) + u 1 * (Real.sinh (x 2) * Real.cosh (x 1)),
          u 0, 0,
          u 2 * (Real.cosh (x 2) * Real.cosh (x 1)) + u 1 * (Real.sinh (x 2) * Real.sinh (x 1)),
          u 2 * (Real.sinh (x 2) * Real.sinh (x 1)) + u 1 * (Real.cosh (x 2) * Real.cosh (x 1)),
          u 0]
      map_add' := fun u v ↦ by ext m; fin_cases m <;> dsimp <;> ring
      map_smul' := fun c u ↦ by ext m; fin_cases m <;> dsimp <;> ring }

private lemma hasFDerivAt_adsSlicePhi (x : Fin 3 → ℝ) :
    HasFDerivAt adsSlicePhi (adsSliceDeriv x) x := by
  have hp (j : Fin 3) : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  have hc1 := (Real.hasDerivAt_cosh (x 1)).comp_hasFDerivAt x (hp 1)
  have hs1 := (Real.hasDerivAt_sinh (x 1)).comp_hasFDerivAt x (hp 1)
  have hc2 := (Real.hasDerivAt_cosh (x 2)).comp_hasFDerivAt x (hp 2)
  have hs2 := (Real.hasDerivAt_sinh (x 2)).comp_hasFDerivAt x (hp 2)
  have hcoord (m : Fin 7) :
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ adsSlicePhi y m)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) m).comp
          (adsSliceDeriv x)) x := by
    fin_cases m
    · have h := hc2.mul hc1
      rwa [show ((Real.cosh ∘ fun y : Fin 3 → ℝ ↦ y 2) x • Real.sinh (x 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (Real.cosh ∘ fun y : Fin 3 → ℝ ↦ y 1) x • Real.sinh (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 0).comp
            (adsSliceDeriv x) by ext u; simp [adsSliceDeriv]; ring] at h
    · have h := hs2.mul hs1
      rwa [show ((Real.sinh ∘ fun y : Fin 3 → ℝ ↦ y 2) x • Real.cosh (x 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (Real.sinh ∘ fun y : Fin 3 → ℝ ↦ y 1) x • Real.cosh (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 1).comp
            (adsSliceDeriv x) by ext u; simp [adsSliceDeriv]; ring] at h
    · have h := hp 0
      rwa [show ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 2).comp
            (adsSliceDeriv x) by ext u; rfl] at h
    · have h := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
      rwa [show (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3).comp
            (adsSliceDeriv x) by ext u; rfl] at h
    · have h := hs2.mul hc1
      rwa [show ((Real.sinh ∘ fun y : Fin 3 → ℝ ↦ y 2) x • Real.sinh (x 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (Real.cosh ∘ fun y : Fin 3 → ℝ ↦ y 1) x • Real.cosh (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 4).comp
            (adsSliceDeriv x) by ext u; simp [adsSliceDeriv]; ring] at h
    · have h := hc2.mul hs1
      rwa [show ((Real.cosh ∘ fun y : Fin 3 → ℝ ↦ y 2) x • Real.cosh (x 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (Real.sinh ∘ fun y : Fin 3 → ℝ ↦ y 1) x • Real.sinh (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 5).comp
            (adsSliceDeriv x) by ext u; simp [adsSliceDeriv]; ring] at h
    · have h := hp 0
      rwa [show ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 6).comp
            (adsSliceDeriv x) by ext u; rfl] at h
  convert hasFDerivAt_pi.mpr hcoord using 1
  ext u m; rfl

private def adsCoord5Proj : (Fin 7 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ![w 1, w 2, w 4, w 5, w 6]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }

private def adsCoord5 : AdSQuadric5 → (Fin 5 → ℝ) := adsCoord5Proj ∘ adsQuadric5Val

private lemma contMDiff_adsCoord5 :
    ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 5 → ℝ) ∞ adsCoord5 :=
  adsCoord5Proj.contDiff.contMDiff.comp contMDiff_adsQuadric5Val

private lemma isLocalDiffeomorphAt_adsCoord5_basepoint :
    IsLocalDiffeomorphAt adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 5 → ℝ) ∞
      adsCoord5 adsQuadric5Basepoint := by
  have : FiniteDimensional ℝ AdSQuadric5Model := inferInstance
  have hcomp : mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 5 → ℝ) adsCoord5 adsQuadric5Basepoint =
      adsCoord5Proj.comp
        (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val
          adsQuadric5Basepoint) := by
    have h := mfderiv_comp adsQuadric5Basepoint
      ((adsCoord5Proj.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp))
    rw [adsCoord5Proj.mfderiv_eq] at h
    exact h
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv contMDiff_adsCoord5.contMDiffOn
    isOpen_univ (mem_univ _) (BoundarylessManifold.isInteriorPoint) (by simp) ?_
    (by rw [finrank_adsQuadric5Model, Module.finrank_pi, Fintype.card_fin])
  rw [hcomp]
  intro u v huv
  have huv' : adsCoord5Proj ((mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val
      adsQuadric5Basepoint) u) =
      adsCoord5Proj ((mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val
        adsQuadric5Basepoint) v) := huv
  have hsub : adsCoord5Proj (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val
      adsQuadric5Basepoint (u - v)) = 0 := by
    rw [map_sub, map_sub]
    simpa only [mvfderiv_apply_eq_mfderiv_apply, sub_eq_zero] using huv'
  let w : Fin 7 → ℝ := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val
    adsQuadric5Basepoint (u - v)
  have hw3 : w 3 = 0 := mvfderiv_adsQuadric5Val_three adsQuadric5Basepoint (u - v)
  have hw0 : w 0 = 0 := by
    have h := splitOctonionBilin_adsQuadric5Val_mvfderiv adsQuadric5Basepoint (u - v)
    change splitOctonionBilin (adsQuadric5Val adsQuadric5Basepoint) w = 0 at h
    simpa [adsQuadric5Val_basepoint, splitOctonionBilin_apply] using h
  have hw_eq : w = 0 := by
    ext m; fin_cases m
    · exact hw0
    · exact congrFun hsub 0
    · exact congrFun hsub 1
    · exact hw3
    · exact congrFun hsub 2
    · exact congrFun hsub 3
    · exact congrFun hsub 4
  have hinj : Function.Injective
      (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val adsQuadric5Basepoint) :=
    TauCeti.injective_mvfderiv_iff.2
      (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) adsQuadric5Basepoint)
  exact sub_eq_zero.mp (hinj (hw_eq.trans (map_zero _).symm))

private def adsSliceCoord5 (x : Fin 3 → ℝ) : Fin 5 → ℝ := adsCoord5Proj (adsSlicePhi x)

private lemma adsSliceCoord5_contDiff : ContDiff ℝ ∞ adsSliceCoord5 :=
  adsCoord5Proj.contDiff.comp adsSlicePhi_contDiff

/-- Open neighborhood of `0 ∈ Fin 3 → ℝ` on which `adsSlicePhi` lifts smoothly into `AdSQuadric5`.
-/
def adsSliceDomain : TopologicalSpace.Opens (Fin 3 → ℝ) where
  carrier :=
    {x : Fin 3 → ℝ |
      adsSliceCoord5 x ∈ isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse.source ∧
        0 < adsQuadric5Val (isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse
          (adsSliceCoord5 x)) 0}
  is_open' := by
    let e := isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse
    have hopen1 : IsOpen {x : Fin 3 → ℝ | adsSliceCoord5 x ∈ e.source} :=
      e.open_source.preimage adsSliceCoord5_contDiff.continuous
    have hcont : ContinuousOn (fun x : Fin 3 → ℝ ↦ adsQuadric5Val (e (adsSliceCoord5 x)) 0)
        {x : Fin 3 → ℝ | adsSliceCoord5 x ∈ e.source} := by
      have hc1 : ContinuousOn (fun y : Fin 5 → ℝ ↦ adsQuadric5Val (e y) 0) e.source :=
        ((continuous_apply 0).comp contMDiff_adsQuadric5Val.continuous).comp_continuousOn
          e.toOpenPartialHomeomorph.continuousOn
      exact hc1.comp adsSliceCoord5_contDiff.continuous.continuousOn (fun _ hx ↦ hx)
    exact hcont.isOpen_inter_preimage hopen1 isOpen_Ioi

/-- Distinguished basepoint `0` inside `adsSliceDomain`. -/
def adsSliceOrigin : adsSliceDomain :=
  ⟨0, by
    have h0 : adsSliceCoord5 0 = adsCoord5 adsQuadric5Basepoint := by
      ext i; fin_cases i <;>
        simp [adsSliceCoord5, adsCoord5, adsCoord5Proj, adsSlicePhi, adsQuadric5Val_basepoint]
    refine ⟨?_, ?_⟩
    · rw [h0]; exact isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse_mem_source
    · rw [h0, isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse_left_inv
        isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse_mem_target,
        adsQuadric5Val_basepoint]
      norm_num⟩

private def adsSliceImmFun (x : adsSliceDomain) : AdSQuadric5 :=
  isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse (adsSliceCoord5 x.1)

private lemma contMDiff_adsSliceImmFun :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners ∞ adsSliceImmFun := by
  have hcoord : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞
      (fun x : adsSliceDomain ↦ adsSliceCoord5 x.1) :=
    adsSliceCoord5_contDiff.contMDiff.comp contMDiff_subtype_val
  exact isLocalDiffeomorphAt_adsCoord5_basepoint.contMDiffOn_localInverse.comp_contMDiff
    hcoord fun x ↦ x.2.1

private def adsSliceImm :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), adsSliceDomain; adsQuadric5ModelWithCorners, AdSQuadric5⟯ :=
  ⟨adsSliceImmFun, contMDiff_adsSliceImmFun⟩

private lemma adsQuadric5Val_adsSliceImm (x : adsSliceDomain) :
    adsQuadric5Val (adsSliceImm x) = adsSlicePhi x.1 := by
  have h5 : adsCoord5 (adsSliceImm x) = adsSliceCoord5 x.1 :=
    isLocalDiffeomorphAt_adsCoord5_basepoint.localInverse_right_inv x.2.1
  have h1 : adsQuadric5Val (adsSliceImm x) 1 = adsSlicePhi x.1 1 := congrFun h5 0
  have h2 : adsQuadric5Val (adsSliceImm x) 2 = adsSlicePhi x.1 2 := congrFun h5 1
  have h3 : adsQuadric5Val (adsSliceImm x) 3 = adsSlicePhi x.1 3 := adsQuadric5Val_three _
  have h4 : adsQuadric5Val (adsSliceImm x) 4 = adsSlicePhi x.1 4 := congrFun h5 2
  have h5' : adsQuadric5Val (adsSliceImm x) 5 = adsSlicePhi x.1 5 := congrFun h5 3
  have h6 : adsQuadric5Val (adsSliceImm x) 6 = adsSlicePhi x.1 6 := congrFun h5 4
  have h0 : adsQuadric5Val (adsSliceImm x) 0 = adsSlicePhi x.1 0 := by
    have hsq1 := splitOctonionBilin_adsQuadric5Val_self (adsSliceImm x)
    have hsq2 := (adsSlicePhi_mem x.1).2
    rw [splitOctonionBilin_apply, h1, h2, h3, h4, h5', h6] at hsq1
    rw [splitOctonionBilin_apply] at hsq2
    have hsq : adsQuadric5Val (adsSliceImm x) 0 ^ 2 = adsSlicePhi x.1 0 ^ 2 := by nlinarith
    have hpos1 : 0 ≤ adsQuadric5Val (adsSliceImm x) 0 := x.2.2.le
    have hpos2 : 0 ≤ adsSlicePhi x.1 0 := by
      dsimp [adsSlicePhi]; positivity
    exact (sq_eq_sq₀ hpos1 hpos2).mp hsq
  ext m; fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5'
  · exact h6

private lemma mvfderiv_adsSliceImm (x : adsSliceDomain)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val (adsSliceImm x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners adsSliceImm x u) =
      adsSliceDeriv x.1 u := by
  have hcomp := mfderiv_comp x
    (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp))
    (adsSliceImm.contMDiff.mdifferentiableAt (by simp))
  have hfun : adsQuadric5Val ∘ adsSliceImm = fun y : adsSliceDomain ↦ adsSlicePhi y.1 :=
    funext adsQuadric5Val_adsSliceImm
  rw [hfun] at hcomp
  have hsub : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val : adsSliceDomain → Fin 3 → ℝ) x =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
    have hhd : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (Subtype.val : adsSliceDomain → Fin 3 → ℝ) x (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) := by
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      have hopen : adsSliceDomain.carrier ∈ 𝓝 (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x x) := by
        simpa [extChartAt, OpenPartialHomeomorph.extend, chartAt,
          TopologicalSpace.Opens.chartAt_eq] using adsSliceDomain.isOpen.mem_nhds x.2
      refine (hasFDerivWithinAt_id (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x x) _).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hopen] with y hy
        change ((chartAt (Fin 3 → ℝ) x).symm y : Fin 3 → ℝ) = y
        have hy' : y ∈ (chartAt (Fin 3 → ℝ) x).target := by
          simpa [chartAt, TopologicalSpace.Opens.chartAt_eq,
            OpenPartialHomeomorph.subtypeRestr] using hy
        have hcoe := (chartAt (Fin 3 → ℝ) x).right_inv hy'
        simpa [chartAt, TopologicalSpace.Opens.chartAt_eq] using hcoe
      · change ((chartAt (Fin 3 → ℝ) x).symm ((chartAt (Fin 3 → ℝ) x) x) : Fin 3 → ℝ) = _
        rw [(chartAt (Fin 3 → ℝ) x).left_inv (mem_chart_source (Fin 3 → ℝ) x)]
        rfl
    exact hhd.mfderiv
  have hcomp2 := mfderiv_comp x
    (adsSlicePhi_contDiff.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have hfd : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 7 → ℝ) adsSlicePhi x.1 = adsSliceDeriv x.1 := by
    rw [mfderiv_eq_fderiv]; exact (hasFDerivAt_adsSlicePhi x.1).fderiv
  have htot : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 7 → ℝ) (fun y : adsSliceDomain ↦ adsSlicePhi y.1) x =
      adsSliceDeriv x.1 := by
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 7 → ℝ) (adsSlicePhi ∘ Subtype.val) x = _
    rw [hcomp2, hfd, hsub]
    ext v; rfl
  have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 7 → ℝ) ↦ L u) (hcomp.symm.trans htot)
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact h

private lemma isImmersion_adsSliceImm :
    IsImmersion 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners ∞ adsSliceImm := by
  have : FiniteDimensional ℝ AdSQuadric5Model := inferInstance
  refine contMDiff_adsSliceImmFun.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_
  intro u v huv
  let d : Fin 3 → ℝ := (u : Fin 3 → ℝ) - (v : Fin 3 → ℝ)
  have hsub : mfderiv 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners adsSliceImm x
      (d : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) = 0 := by
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners adsSliceImmFun x (u - v) = 0
    rw [map_sub, huv, sub_self]
  have hd0 : adsSliceDeriv x.1 d = 0 := by
    rw [← mvfderiv_adsSliceImm x (d : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x), hsub, map_zero]
  have h0 : d 0 = 0 := congrFun hd0 2
  have hc1 := Real.cosh_sq_sub_sinh_sq (x.1 1)
  have hc2 := Real.cosh_sq_sub_sinh_sq (x.1 2)
  have h1 : d 1 = 0 := by
    have hp := congrArg (splitOctonionBilin (adsSliceDeriv x.1 ![0, 1, 0])) hd0
    simp only [map_zero, adsSliceDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at hp
    have hfac : -d 1 * ((Real.cosh (x.1 1) ^ 2 - Real.sinh (x.1 1) ^ 2) *
        (Real.cosh (x.1 2) ^ 2 - Real.sinh (x.1 2) ^ 2)) = 0 := by
      linear_combination hp
    rw [hc1, hc2, mul_one, mul_one, neg_eq_zero] at hfac
    exact hfac
  have h2 : d 2 = 0 := by
    have hp := congrArg (splitOctonionBilin (adsSliceDeriv x.1 ![0, 0, 1])) hd0
    simp only [map_zero, adsSliceDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at hp
    have hfac : -d 2 * ((Real.cosh (x.1 1) ^ 2 - Real.sinh (x.1 1) ^ 2) *
        (Real.cosh (x.1 2) ^ 2 - Real.sinh (x.1 2) ^ 2)) = 0 := by
      linear_combination hp
    rw [hc1, hc2, mul_one, mul_one, neg_eq_zero] at hfac
    exact hfac
  have hd_eq : d = 0 := by
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact sub_eq_zero.mp hd_eq

private lemma contMDiff_adsQuadric5TanProj_const (w : Fin 7 → ℝ) :
    ContMDiff adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent ∞
      (T% (fun y : AdSQuadric5 ↦ adsQuadric5TanProj y w)) := by
  have : CompleteSpace AdSQuadric5Model := FiniteDimensional.completeSpace ℝ AdSQuadric5Model
  intro y₀
  have hleft :
      (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val y₀).HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) y₀)
  refine ContMDiffAt.vectorField_of_mfderiv (f := adsQuadric5Val) (n := ∞) (m := ∞)
    contMDiff_adsQuadric5Val.contMDiffAt (by simp) hleft ?_
  let F : AdSQuadric5 → (Fin 7 → ℝ) := fun y ↦
    w - w 3 • splitOctonionEll - splitOctonionBilin (adsQuadric5Val y) w • adsQuadric5Val y
  have hF : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞ F := by
    have hbil : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞
        (fun y ↦ splitOctonionBilin (adsQuadric5Val y) w) :=
      (splitOctonionBilin.toContinuousBilinearMap.flip w).contDiff.contMDiff.comp
        contMDiff_adsQuadric5Val
    exact contMDiff_const.sub (hbil.smul contMDiff_adsQuadric5Val)
  have heq : (fun y ↦ (⟨adsQuadric5Val y,
        mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val y
          (adsQuadric5TanProj y w)⟩ : TangentBundle 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ))) =
      fun y ↦ ⟨adsQuadric5Val y, F y⟩ := by
    funext y
    apply congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (adsQuadric5Val y) ↦
      (⟨adsQuadric5Val y, v⟩ : TangentBundle 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ)))
    rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_adsQuadric5TanProj]
  rw [heq, contMDiffAt_totalSpace_iff]
  simpa [Trivial.fiberBundle_trivializationAt'] using
    ⟨contMDiff_adsQuadric5Val y₀, hF y₀⟩

private lemma contMDiff_pullback_adsSlice_tanProj {V : (Fin 3 → ℝ) → (Fin 7 → ℝ)}
    (hV : ContDiff ℝ ∞ V) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, AdSQuadric5Model)) ∞
      (fun x : adsSliceDomain ↦ TotalSpace.mk' AdSQuadric5Model
        (E := (adsSliceImm : adsSliceDomain → AdSQuadric5) *ᵖ
          (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _)) x
        (adsQuadric5TanProj (adsSliceImm x) (V x.1))) := by
  have : IsManifold adsQuadric5ModelWithCorners (∞ + 1) AdSQuadric5 :=
    by simpa using (inferInstance : IsManifold adsQuadric5ModelWithCorners ∞ AdSQuadric5)
  have : ContMDiffVectorBundle ∞ AdSQuadric5Model
      (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _)
      adsQuadric5ModelWithCorners := TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ AdSQuadric5Model
      ((adsSliceImm : adsSliceDomain → AdSQuadric5) *ᵖ
        (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _))
      𝓘(ℝ, Fin 3 → ℝ) :=
    ContMDiffVectorBundle.pullback AdSQuadric5Model
      (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _) 𝓘(ℝ, Fin 3 → ℝ) adsSliceImm
  have hterm (m : Fin 7) :
      ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, AdSQuadric5Model)) ∞
        (fun x : adsSliceDomain ↦ TotalSpace.mk' AdSQuadric5Model
          (E := (adsSliceImm : adsSliceDomain → AdSQuadric5) *ᵖ
            (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _)) x
          (V x.1 m • adsQuadric5TanProj (adsSliceImm x) (Pi.single m 1))) := by
    have hsc : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ (fun x : adsSliceDomain ↦ V x.1 m) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) m).contDiff.comp
        hV).contMDiff.comp contMDiff_subtype_val
    have hpb : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, AdSQuadric5Model)) ∞
        (fun x : adsSliceDomain ↦ TotalSpace.mk' AdSQuadric5Model
          (E := (adsSliceImm : adsSliceDomain → AdSQuadric5) *ᵖ
            (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _)) x
          (adsQuadric5TanProj (adsSliceImm x) (Pi.single m 1))) :=
      (Bundle.Pullback.contMDiff_iff adsSliceImm adsSliceImm.contMDiff).mpr
        ⟨contMDiff_id, (contMDiff_adsQuadric5TanProj_const (Pi.single m 1)).comp
          adsSliceImm.contMDiff⟩
    exact hsc.smul_section hpb
  have h7 := ((((((hterm 0).add_section (hterm 1)).add_section (hterm 2)).add_section
    (hterm 3)).add_section (hterm 4)).add_section (hterm 5)).add_section (hterm 6)
  have hexp : (fun x : adsSliceDomain ↦ TotalSpace.mk' AdSQuadric5Model
        (E := (adsSliceImm : adsSliceDomain → AdSQuadric5) *ᵖ
          (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _)) x
        (adsQuadric5TanProj (adsSliceImm x) (V x.1))) =
      fun x : adsSliceDomain ↦ TotalSpace.mk' AdSQuadric5Model
        (E := (adsSliceImm : adsSliceDomain → AdSQuadric5) *ᵖ
          (TangentSpace adsQuadric5ModelWithCorners : AdSQuadric5 → Type _)) x
        ((((((V x.1 0 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 0 1) +
            V x.1 1 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 1 1)) +
            V x.1 2 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 2 1)) +
            V x.1 3 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 3 1)) +
            V x.1 4 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 4 1)) +
            V x.1 5 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 5 1)) +
            V x.1 6 • adsQuadric5TanProj (adsSliceImm x) (Pi.single 6 1)) := by
    funext x
    congr 1
    have hVeq : V x.1 = ∑ m : Fin 7, V x.1 m • (Pi.single m (1 : ℝ) : Fin 7 → ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hVeq, Fin.sum_univ_seven]
    simp only [map_add, map_smul]; rfl
  rw [hexp]
  exact h7

private def adsSliceWVec (x : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![Real.sinh (x 2) * Real.sinh (x 1), Real.cosh (x 2) * Real.cosh (x 1), 0, 0,
    Real.cosh (x 2) * Real.sinh (x 1), Real.sinh (x 2) * Real.cosh (x 1), 0]

private def adsSliceNVec (x : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![0, 0, -1 / 2, 0, 0, 0, 1 / 2] + x 0 • adsSlicePhi x -
    (x 0 ^ 2 / 2) • ![0, 0, 1, 0, 0, 0, 1]

private lemma adsSliceWVec_contDiff : ContDiff ℝ ∞ adsSliceWVec := by
  rw [contDiff_pi]; intro m
  have hp (j : Fin 3) : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ x j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
  fin_cases m
  · exact (real_contDiff_sinh.comp (hp 2)).mul (real_contDiff_sinh.comp (hp 1))
  · exact (real_contDiff_cosh.comp (hp 2)).mul (real_contDiff_cosh.comp (hp 1))
  · exact contDiff_const
  · exact contDiff_const
  · exact (real_contDiff_cosh.comp (hp 2)).mul (real_contDiff_sinh.comp (hp 1))
  · exact (real_contDiff_sinh.comp (hp 2)).mul (real_contDiff_cosh.comp (hp 1))
  · exact contDiff_const

private lemma adsSliceNVec_contDiff : ContDiff ℝ ∞ adsSliceNVec := by
  have hp0 : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  exact (contDiff_const.add (hp0.smul adsSlicePhi_contDiff)).sub
    (((hp0.pow 2).div_const 2).smul contDiff_const)

private lemma adsSliceWVec_tan (x : Fin 3 → ℝ) :
    adsSliceWVec x 3 = 0 ∧ splitOctonionBilin (adsSlicePhi x) (adsSliceWVec x) = 0 := by
  refine ⟨rfl, ?_⟩
  simp only [adsSlicePhi, adsSliceWVec, splitOctonionBilin_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma adsSliceNVec_tan (x : Fin 3 → ℝ) :
    adsSliceNVec x 3 = 0 ∧ splitOctonionBilin (adsSlicePhi x) (adsSliceNVec x) = 0 := by
  refine ⟨by simp [adsSliceNVec, adsSlicePhi], ?_⟩
  simp only [adsSliceNVec, map_sub, map_add, map_smul, smul_eq_mul, (adsSlicePhi_mem x).2, mul_one]
  simp only [adsSlicePhi, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma mvfderiv_adsSliceW (x : adsSliceDomain) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val (adsSliceImm x)
        (adsQuadric5TanProj (adsSliceImm x) (adsSliceWVec x.1)) =
      adsSliceWVec x.1 := by
  rw [mvfderiv_adsQuadric5TanProj, adsQuadric5Val_adsSliceImm]
  have h := adsSliceWVec_tan x.1
  rw [h.1, h.2, zero_smul, zero_smul, sub_zero, sub_zero]

private lemma mvfderiv_adsSliceN (x : adsSliceDomain) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val (adsSliceImm x)
        (adsQuadric5TanProj (adsSliceImm x) (adsSliceNVec x.1)) =
      adsSliceNVec x.1 := by
  rw [mvfderiv_adsQuadric5TanProj, adsQuadric5Val_adsSliceImm]
  have h := adsSliceNVec_tan x.1
  rw [h.1, h.2, zero_smul, zero_smul, sub_zero, sub_zero]

private def adsSliceRadSec (x : adsSliceDomain) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  (![1, 0, 0] : Fin 3 → ℝ)

private lemma contMDiff_adsSliceRadSec :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ (T% adsSliceRadSec) := by
  intro x
  rw [Bundle.contMDiffAt_section_iff]
  have hconst : (fun y : adsSliceDomain ↦
      (trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x
        ⟨y, adsSliceRadSec y⟩).2) = fun _ ↦ (![1, 0, 0] : Fin 3 → ℝ) := by
    funext y
    rw [TangentBundle.trivializationAt_apply]
    have hch : chartAt (Fin 3 → ℝ) y = chartAt (Fin 3 → ℝ) x := rfl
    change tangentCoordChange 𝓘(ℝ, Fin 3 → ℝ) y x y (![1, 0, 0] : Fin 3 → ℝ) = ![1, 0, 0]
    have hyx : y ∈ (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x).source := by simp [← hch]
    have hself := tangentCoordChange_self (I := 𝓘(ℝ, Fin 3 → ℝ)) (x := x) (z := y)
      (v := (![1, 0, 0] : Fin 3 → ℝ)) hyx
    have hach : achart (Fin 3 → ℝ) y = achart (Fin 3 → ℝ) x := Subtype.ext hch
    simpa only [tangentCoordChange, hach] using hself
  rw [hconst]
  exact contMDiffAt_const

/-- Explicit `3`-dimensional half-lightlike submanifold of the strictly nearly cosymplectic
`5`-dimensional anti-de Sitter quadric `AdSQuadric5`, with tangential Reeb vector field and
$\overline{g}(\overline{H}(d\iota E), N) = 1 \neq 0$ everywhere. -/
def adsQuadric5CounterexampleHL :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) adsSliceDomain
      adsQuadric5ModelWithCorners AdSQuadric5 adsQuadric5Metric :=
  ofNullTransSec adsQuadric5Metric adsSliceImm isImmersion_adsSliceImm
    adsSliceRadSec contMDiff_adsSliceRadSec
    (fun x : adsSliceDomain ↦ adsQuadric5TanProj (adsSliceImm x) (adsSliceWVec x.1))
    (contMDiff_pullback_adsSlice_tanProj adsSliceWVec_contDiff)
    (fun x : adsSliceDomain ↦ adsQuadric5TanProj (adsSliceImm x) (adsSliceNVec x.1))
    (contMDiff_pullback_adsSlice_tanProj adsSliceNVec_contDiff)
    (-1) (by norm_num)
    (by rw [Module.finrank_pi, Fintype.card_fin, finrank_adsQuadric5Model])
    (fun x u ↦ by
      rw [adsQuadric5Metric_apply, mvfderiv_adsSliceImm x (adsSliceRadSec x),
        mvfderiv_adsSliceImm x u]
      simp only [adsSliceRadSec, adsSliceDeriv, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, splitOctonionBilin_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      ring)
    (fun x u ↦ by
      rw [adsQuadric5Metric_apply, mvfderiv_adsSliceW, mvfderiv_adsSliceImm]
      simp only [adsSliceWVec, adsSliceDeriv, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, splitOctonionBilin_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      ring)
    (fun x ↦ by
      rw [adsQuadric5Metric_apply, mvfderiv_adsSliceW]
      simp only [adsSliceWVec, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      have hc1 := Real.cosh_sq_sub_sinh_sq (x.1 1)
      have hc2 := Real.cosh_sq_sub_sinh_sq (x.1 2)
      nlinarith)
    (fun x ↦ by
      rw [adsQuadric5Metric_apply, mvfderiv_adsSliceImm x (adsSliceRadSec x), mvfderiv_adsSliceN]
      simp only [adsSliceRadSec, adsSliceDeriv, adsSliceNVec, adsSlicePhi,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
        Matrix.tail_cons, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun x ↦ by
      rw [adsQuadric5Metric_apply, mvfderiv_adsSliceN]
      simp only [adsSliceNVec, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, (adsSlicePhi_mem x.1).2]
      simp only [adsSlicePhi, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      ring)
    (fun x ↦ by
      rw [adsQuadric5Metric_apply, mvfderiv_adsSliceN, mvfderiv_adsSliceW]
      simp only [adsSliceNVec, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, (adsSliceWVec_tan x.1).2]
      simp only [adsSliceWVec, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      ring)

/-- The ambient Reeb vector field of `AdSQuadric5` is tangent to `adsQuadric5CounterexampleHL`
everywhere (`ξ = -∂_z - t ∂_t`). -/
theorem adsQuadric5CounterexampleHL_isReebTangent :
    IsReebTangent adsQuadric5CounterexampleHL adsQuadric5AlmostContact := by
  rw [isReebTangent_def]
  intro x
  let u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := (![-x.1 0, 0, -1] : Fin 3 → ℝ)
  refine ⟨u, ?_⟩
  have hinj : Function.Injective
      (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val (adsSliceImm x)) :=
    TauCeti.injective_mvfderiv_iff.2
      (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) (adsSliceImm x))
  apply hinj
  change mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val (adsSliceImm x)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners adsSliceImm x u) =
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val (adsSliceImm x)
      (adsQuadric5AlmostContact.ξ (adsSliceImm x))
  rw [mvfderiv_adsSliceImm x u, adsQuadric5AlmostContact_ξ, mvfderiv_adsQuadric5Reeb,
    adsQuadric5Val_adsSliceImm]
  ext m; fin_cases m <;>
    simp [u, adsSliceDeriv, adsSlicePhi, splitOctonionCross_apply, splitOctonionEll_def]

/-- Exact pairing $\overline{g}(\overline{H}(d\iota E), N) = 1$ at every point of
`adsQuadric5CounterexampleHL`. -/
theorem adsQuadric5CounterexampleHL_pairing_radSec_nullTrans (x : adsSliceDomain) :
    adsQuadric5Metric (adsQuadric5CounterexampleHL.imm x)
        (adsQuadric5AlmostContact.nearlyCosymplecticOp adsQuadric5LC
          (adsQuadric5CounterexampleHL.imm x)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners adsQuadric5CounterexampleHL.imm x
            (adsQuadric5CounterexampleHL.radSec x)))
        (adsQuadric5CounterexampleHL.nullTransSec x) = 1 := by
  have hN : adsQuadric5CounterexampleHL.nullTransSec x =
      adsQuadric5TanProj (adsSliceImm x) (adsSliceNVec x.1) :=
    nullTransSec_ofNullTransSec ..
  change adsQuadric5Metric (adsSliceImm x)
      (adsQuadric5AlmostContact.nearlyCosymplecticOp adsQuadric5LC (adsSliceImm x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) adsQuadric5ModelWithCorners adsSliceImm x (adsSliceRadSec x)))
      (adsQuadric5CounterexampleHL.nullTransSec x) = 1
  rw [hN, adsQuadric5Metric_apply, mvfderiv_nearlyCosymplecticOp_adsQuadric5AlmostContact,
    mvfderiv_adsSliceN, adsQuadric5Val_adsSliceImm, mvfderiv_adsSliceImm x (adsSliceRadSec x),
    map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, (adsSliceNVec_tan x.1).2, mul_zero, add_zero, neg_neg]
  simp only [adsSliceRadSec, adsSliceDeriv, adsSliceNVec, adsSlicePhi, splitOctonionCross_apply,
    splitOctonionEll_def, splitOctonionBilin_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Disproof of literal Proposition 5.1 (`KK1`)**: `adsQuadric5CounterexampleHL` is a genuine
`3`-dimensional half-lightlike submanifold (even with tangential Reeb vector field) of the strictly
nearly cosymplectic `5`-manifold `(AdSQuadric5, adsQuadric5AlmostContact, adsQuadric5LC)` that
fails to be $\overline{H}$-half-lightlike. -/
theorem prop51_disproof_adsQuadric5 :
    adsQuadric5AlmostContact.IsStrictlyNearlyCosymplectic adsQuadric5LC ∧
      IsReebTangent adsQuadric5CounterexampleHL adsQuadric5AlmostContact ∧
      ¬ IsHHalfLightlike adsQuadric5CounterexampleHL adsQuadric5AlmostContact adsQuadric5LC := by
  refine ⟨isStrictlyNearlyCosymplectic_adsQuadric5AlmostContact,
    adsQuadric5CounterexampleHL_isReebTangent, fun hH ↦ ?_⟩
  have h0 := ((prop51_sharp_iff adsQuadric5CounterexampleHL adsQuadric5AlmostContact
    isLeviCivitaConnection_adsQuadric5LC isNearlyCosymplectic_adsQuadric5AlmostContact).mp
    hH adsSliceOrigin).1
  rw [adsQuadric5CounterexampleHL_pairing_radSec_nullTrans adsSliceOrigin] at h0
  exact one_ne_zero h0

end AdSQuadric5Counterexample

end Papers.arxiv_1608_02516
