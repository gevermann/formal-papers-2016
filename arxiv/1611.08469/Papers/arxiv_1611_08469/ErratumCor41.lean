module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.ExistenceExample

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Explicit Counterexample to Printed Corollary 4.1 (`arXiv:1611.08469v1`)

Section 4.1 (`main.tex` lines 392–395) claims that there do not exist (non-trivial) biwarped
product submanifolds of type `M_⊥ ×_f M_T ×_σ M_θ` in a Kähler manifold `M̄` with `M_⊥` totally
real, `M_T` holomorphic, and `M_θ` pointwise slant or slant. While `df = 0` holds universally
(`nonexistence_biwarped_perp_T_theta` in `ExistenceExample.lean`), `dσ` need not vanish when
`f ≡ 1`.

This module also provides reusable Euclidean Kähler helpers (`EuclideanComplexAmb`,
`euclideanComplexJ`, `euclideanComplexJ_isKahlerStructure`, `euclideanOpenRiemannianBundle`, and
`hasMFDerivAt_subtype_val_open`) shared by the remaining counterexamples, and constructs an explicit
global non-trivial biwarped product submanifold `(0, ∞) ×_1 ℝ² ×_σ ℝ² → ℂ⁶` refuting printed
Corollary 4.1 (`erratum_cor41_counterexample`) with `f₁ ≡ 1`, `σ(x) = √(1 + x² / 2)`, and proper
pointwise slant angle `θ(x) = arccos(1 / (1 + x² / 2)) ∈ (0, π / 2)`.

## Main declarations

- `Papers.arxiv_1611_08469.EuclideanComplexAmb`, `Papers.arxiv_1611_08469.euclideanComplexJ`,
  `Papers.arxiv_1611_08469.euclideanComplexJ_isKahlerStructure`: canonical Kähler structure on
  `ℂ^n ≅ ℝ^{2n}`.
- `Papers.arxiv_1611_08469.Cor41M`, `Papers.arxiv_1611_08469.cor41Embedding`,
  `Papers.arxiv_1611_08469.erratum_cor41_counterexample`: global non-trivial `M_⊥ ×_1 M_T ×_σ M_θ`
  counterexample in `ℂ⁶` refuting printed Corollary 4.1.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 4.1):

- Refutes the printed `IsTrivialBiwarpedProduct` conclusion of Corollary 4.1 (`lines 392–395`; see
  `ExistenceExample.lean` for the sharp `df₁ = 0` claim and `README.md` (`## Formalization Notes`)).

## Formalization notes

Printed Corollary 4.1 (`main.tex` lines 392–395) is false as stated when `f ≡ 1` and `σ` is
non-constant. See `README.md (`## Formalization Notes`)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section EuclideanComplexHelpers

/-- Ambient `(2n)`-dimensional Euclidean Kähler manifold `ℂ^n ≅ ℝ^{2n}`. -/
abbrev EuclideanComplexAmb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Standard real manifold model on `ℂ^n ≅ ℝ^{2n}`. -/
abbrev euclideanComplexAmbI (n : ℕ) :
    ModelWithCorners ℝ (EuclideanComplexAmb n) (EuclideanComplexAmb n) :=
  𝓘(ℝ, EuclideanComplexAmb n)

/-- Canonical Kähler almost complex structure `J` on `ℂ^n`. -/
def euclideanComplexJ (n : ℕ) :
    SmoothAlmostComplexStructure (euclideanComplexAmbI n) (EuclideanComplexAmb n) :=
  SmoothAlmostComplexStructure.ofComplexManifold (EuclideanComplexAmb n) (EuclideanComplexAmb n)

theorem euclideanComplexJ_apply (n : ℕ) (z : EuclideanComplexAmb n)
    (v : TangentSpace (euclideanComplexAmbI n) z) :
    NormedSpace.fromTangentSpace z (euclideanComplexJ n z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold z v

theorem euclideanComplex_inner_amb (n : ℕ) (a b : EuclideanComplexAmb n) :
    inner ℝ a b = ∑ k : Fin n, ((a k).re * (b k).re + (a k).im * (b k).im) := by
  simp [PiLp.inner_apply, Complex.inner, mul_comm]

theorem euclideanComplex_smul_I_toLp {n : ℕ} (a : Fin n → ℂ) :
    Complex.I • (WithLp.toLp 2 a : EuclideanComplexAmb n) =
      WithLp.toLp 2 (fun k ↦ Complex.I * a k) := by
  apply PiLp.ext; intro k; rfl

theorem euclideanComplexJ_isRiemannianHermitian (n : ℕ) :
    (euclideanComplexJ n).IsRiemannianHermitian := by
  intro z u v
  change inner ℝ (NormedSpace.fromTangentSpace z (euclideanComplexJ n z u))
      (NormedSpace.fromTangentSpace z (euclideanComplexJ n z v)) =
    inner ℝ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)
  rw [euclideanComplexJ_apply, euclideanComplexJ_apply,
    euclideanComplex_inner_amb, euclideanComplex_inner_amb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma euclideanComplexAmb_triv_symm (n : ℕ) (x a y : EuclideanComplexAmb n) :
    (trivializationAt (EuclideanComplexAmb n)
      (TangentSpace (euclideanComplexAmbI n)) x).symm y a =
      (tangentSpaceCastModel (euclideanComplexAmbI n) y).symm a := by
  let C : TangentSpace (euclideanComplexAmbI n) y :=
    (tangentSpaceCastModel (euclideanComplexAmbI n) y).symm a
  have hy : y ∈ (trivializationAt (EuclideanComplexAmb n)
      (TangentSpace (euclideanComplexAmbI n)) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial
  have hval : trivializationAt (EuclideanComplexAmb n)
      (TangentSpace (euclideanComplexAmbI n)) x ⟨y, C⟩ = (y, a) := by
    rw [TangentBundle.trivializationAt_apply]; simp [C, chartAt_self_eq, fderivWithin_univ]; rfl
  exact (congrArg (fun p ↦ (trivializationAt (EuclideanComplexAmb n)
      (TangentSpace (euclideanComplexAmbI n)) x).symm p.1 p.2) hval.symm).trans
    ((trivializationAt (EuclideanComplexAmb n)
      (TangentSpace (euclideanComplexAmbI n)) x).symm_apply_apply_mk hy C)

private lemma euclideanComplexAmb_extend_eq (n : ℕ) (x : EuclideanComplexAmb n)
    (v : TangentSpace (euclideanComplexAmbI n) x) :
    FiberBundle.extend (EuclideanComplexAmb n) v = fun y ↦
      (tangentSpaceCastModel (euclideanComplexAmbI n) y).symm (NormedSpace.fromTangentSpace x v) :=
  funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
    (I := euclideanComplexAmbI n) (x := x) v) y).trans
    (euclideanComplexAmb_triv_symm n x _ y)

theorem euclideanComplexAmb_covariant_const (n : ℕ) (x : EuclideanComplexAmb n)
    (c : EuclideanComplexAmb n) (a : TangentSpace (euclideanComplexAmbI n) x) :
    leviCivitaConnection (euclideanComplexAmbI n) (EuclideanComplexAmb n)
      (fun y ↦ (tangentSpaceCastModel (euclideanComplexAmbI n) y).symm c) x a = 0 := by
  let _ : FiniteDimensional ℝ (EuclideanComplexAmb n) :=
    FiniteDimensional.trans ℝ ℂ (EuclideanComplexAmb n)
  let C (b y : EuclideanComplexAmb n) : TangentSpace (euclideanComplexAmbI n) y :=
    (tangentSpaceCastModel (euclideanComplexAmbI n) y).symm b
  apply ext_inner_right ℝ; intro z
  let c' : TangentSpace (euclideanComplexAmbI n) x := C c x
  have hk := two_inner_leviCivitaConnection_eq_koszul
    (I := euclideanComplexAmbI n) (M := EuclideanComplexAmb n)
    (FiberBundle.mdifferentiableAt_extend (euclideanComplexAmbI n) (EuclideanComplexAmb n) a)
    (FiberBundle.mdifferentiableAt_extend (euclideanComplexAmbI n) (EuclideanComplexAmb n) c')
    (FiberBundle.mdifferentiableAt_extend (euclideanComplexAmbI n) (EuclideanComplexAmb n) z)
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self,
    euclideanComplexAmb_extend_eq, euclideanComplexAmb_extend_eq, euclideanComplexAmb_extend_eq,
    koszul_apply (I := euclideanComplexAmbI n)] at hk
  have hc' : NormedSpace.fromTangentSpace x c' = c := rfl
  have hinner (p₁ p₂ : EuclideanComplexAmb n) :
      (fun y ↦ inner ℝ (C p₁ y) (C p₂ y)) = fun _ : EuclideanComplexAmb n ↦ inner ℝ p₁ p₂ := rfl
  have hbr (p₁ p₂ : EuclideanComplexAmb n) :
      mlieBracket (euclideanComplexAmbI n) (C p₁) (C p₂) x = 0 :=
    (tangentSpaceCastModel (euclideanComplexAmbI n) x).injective
      ((VectorField.mlieBracket_const_model_space (𝕜 := ℝ) p₁ p₂ x).trans (map_zero _).symm)
  rw [hc', hinner, hinner, hinner, hbr, hbr, hbr] at hk
  simp only [mvfderiv_const, zero_apply, inner_zero_left, add_zero, sub_zero] at hk
  rw [inner_zero_left]; linarith

/-- The canonical almost complex structure `euclideanComplexJ n` on `ℂ^n` is Kähler (`∇ J = 0`). -/
theorem euclideanComplexJ_isKahlerStructure (n : ℕ) :
    (euclideanComplexJ n).IsKahlerStructure := by
  let _ : FiniteDimensional ℝ (EuclideanComplexAmb n) :=
    FiniteDimensional.trans ℝ ℂ (EuclideanComplexAmb n)
  refine ⟨euclideanComplexJ_isRiemannianHermitian n, fun x u v ↦ ?_⟩
  let C (a y : EuclideanComplexAmb n) : TangentSpace (euclideanComplexAmbI n) y :=
    (tangentSpaceCastModel (euclideanComplexAmbI n) y).symm a
  let V : Π y : EuclideanComplexAmb n, TangentSpace (euclideanComplexAmbI n) y :=
    FiberBundle.extend (EuclideanComplexAmb n) v
  have hV := FiberBundle.mdifferentiableAt_extend (euclideanComplexAmbI n) (EuclideanComplexAmb n) v
  let v₀ : EuclideanComplexAmb n := NormedSpace.fromTangentSpace x v
  have hV_eq : V = C v₀ := euclideanComplexAmb_extend_eq n x v
  have hJm := (euclideanComplexJ n).toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  rw [← FiberBundle.extend_apply_self (EuclideanComplexAmb n) v,
    (leviCivitaConnection (euclideanComplexAmbI n) (EuclideanComplexAmb n)).hom_apply
      (leviCivitaConnection (euclideanComplexAmbI n) (EuclideanComplexAmb n)) hJm hV u]
  have hJV_eq : (fun y ↦ (euclideanComplexJ n).toEndomorphism y (V y)) = C (Complex.I • v₀) :=
    funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <|
      (euclideanComplexJ_apply n y (V y)).trans (by rw [hV_eq]; rfl)
  change leviCivitaConnection (euclideanComplexAmbI n) (EuclideanComplexAmb n)
      (fun y ↦ (euclideanComplexJ n).toEndomorphism y (V y)) x u -
    (euclideanComplexJ n).toEndomorphism x
      (leviCivitaConnection (euclideanComplexAmbI n) (EuclideanComplexAmb n) V x u) = 0
  rw [hJV_eq, hV_eq, euclideanComplexAmb_covariant_const n x _ u,
    euclideanComplexAmb_covariant_const n x v₀ u, map_zero, sub_zero]

/-- Restricted `RiemannianBundle` on an open subset of a real inner product space. -/
@[instance_reducible] def euclideanOpenRiemannianBundle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E) :
    RiemannianBundle (fun p : U ↦ TangentSpace 𝓘(ℝ, E) p) where
  g :=
    let gE := (inferInstance : RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)).g
    { inner := fun p ↦ gE.inner p.1
      symm := fun p ↦ gE.symm p.1
      pos := fun p ↦ gE.pos p.1
      continuousAt := fun p ↦ gE.continuousAt p.1
      isVonNBounded := fun p ↦ gE.isVonNBounded p.1 }

theorem euclideanOpenRiemannianBundle_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E) (p : U)
    (u v : TangentSpace 𝓘(ℝ, E) p) :
    let _ := euclideanOpenRiemannianBundle U
    inner ℝ u v =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E) p u) (tangentSpaceCastModel 𝓘(ℝ, E) p v) := by
  intro _
  rfl

theorem hasMFDerivAt_subtype_val_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (p : U) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) p
      (ContinuousLinearMap.id ℝ E : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p.1) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p (Subtype.val : U → E) =ᶠ[𝓝 p.1] id :=
    (U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := p)).symm
  rw [modelWithCornersSelf_coe, Set.range_id]
  exact ((hasFDerivAt_id (𝕜 := ℝ) p.1).congr_of_eventuallyEq hev).hasFDerivWithinAt

end EuclideanComplexHelpers

section Cor41Counterexample

/-- Open totally real base `M_⊥ = (0, ∞)` in `EuclideanSpace ℝ (Fin 1)`. -/
def cor41BaseOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- Totally real base manifold `M_⊥ = (0, ∞)`. -/
abbrev Cor41Base := cor41BaseOpen

/-- Model with corners on `Cor41Base`. -/
abbrev cor41BaseI :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 1))

/-- First fiber `M_T = ℝ²`, holomorphic. -/
abbrev Cor41Fiber1 := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `Cor41Fiber1`. -/
abbrev cor41Fiber1I : ModelWithCorners ℝ Cor41Fiber1 Cor41Fiber1 := 𝓘(ℝ, Cor41Fiber1)

/-- Second fiber `M_θ = ℝ²`, proper pointwise slant. -/
abbrev Cor41Fiber2 := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `Cor41Fiber2`. -/
abbrev cor41Fiber2I : ModelWithCorners ℝ Cor41Fiber2 Cor41Fiber2 := 𝓘(ℝ, Cor41Fiber2)

/-- Product manifold `M = (0, ∞) × (ℝ² × ℝ²)`. -/
abbrev Cor41M := Cor41Base × (Cor41Fiber1 × Cor41Fiber2)

/-- Product model with corners on `Cor41M`. -/
abbrev cor41I := cor41BaseI.prod (cor41Fiber1I.prod cor41Fiber2I)

/-- Non-constant second warping function `σ(x) = √(1 + x² / 2)`. -/
@[expose] def cor41_f₂ (p : Cor41Base) : ℝ :=
  Real.sqrt (1 + p.1 0 ^ 2 / 2)

theorem cor41_f₂_pos (p : Cor41Base) : 0 < cor41_f₂ p := by
  apply Real.sqrt_pos.mpr; positivity

theorem cor41_f₂_mdifferentiable : MDiff cor41_f₂ := by
  have hx : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  intro p
  have hne : 1 + p.1 0 ^ 2 / 2 ≠ 0 := by positivity
  exact (((contDiffAt_const.add ((hx.contDiffAt.pow 2).div_const 2)).sqrt
    hne).contMDiffAt.mdifferentiableAt (by simp)).comp p
    (hasMFDerivAt_subtype_val_open cor41BaseOpen p).mdifferentiableAt

/-- Local `RiemannianBundle` on `Cor41Base`. -/
@[reducible] def cor41BaseBundle :
    RiemannianBundle (fun p : Cor41Base ↦ TangentSpace cor41BaseI p) :=
  euclideanOpenRiemannianBundle cor41BaseOpen

/-- Local biwarped product `RiemannianBundle` on `Cor41M` with `f₁ ≡ 1` and `f₂ = σ`. -/
@[reducible] def cor41RiemannianBundle :
    RiemannianBundle (fun q : Cor41M ↦ TangentSpace cor41I q) :=
  let _ := cor41BaseBundle
  ⟨biwarpedProdRiemannianMetric (I₀ := cor41BaseI) (I₁ := cor41Fiber1I)
    (I₂ := cor41Fiber2I) RiemannianBundle.g
    (fun _ ↦ (1 : ℝ)) cor41_f₂
    (fun _ ↦ one_ne_zero) (fun p ↦ (cor41_f₂_pos p).ne')
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `Cor41M` carries the biwarped product metric `M_⊥ ×_1 M_T ×_σ M_θ`. -/
theorem cor41_isBiwarpedProduct :
    let _ := cor41BaseBundle
    let _ := cor41RiemannianBundle
    IsBiwarpedProduct cor41BaseI cor41Fiber1I cor41Fiber2I
      Cor41Base Cor41Fiber1 Cor41Fiber2 (fun _ ↦ (1 : ℝ)) cor41_f₂ := by
  let _ := cor41BaseBundle
  let _ := cor41RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]; rfl

/-- The biwarped product on `Cor41M` is non-trivial (`dσ ≠ 0` at `x = 1`). -/
theorem cor41_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := cor41BaseI) (fun _ ↦ (1 : ℝ)) cor41_f₂ := by
  intro htriv
  let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hp₀ : p₀ ∈ cor41BaseOpen := by change (0 : ℝ) < p₀ 0; simp [p₀]
  let p : Cor41Base := ⟨p₀, hp₀⟩
  let e₀_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let e₀ : TangentSpace cor41BaseI p := (tangentSpaceCastModel cor41BaseI p).symm e₀_vec
  have h2 := (htriv p e₀).2
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 + y 0 ^ 2 / 2)
      (p₀ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) p₀ := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 + y 0 ^ 2 / 2) =
        fun y ↦ 1 + (1 / 2 : ℝ) * y 0 ^ 2 := by
      funext y; ring
    rw [hfun]
    have h := (hasFDerivAt_const (1 : ℝ) p₀).add ((hc0.pow 2).const_mul (1 / 2 : ℝ))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [two_mul]; ring
  have hsqrt := hsq.sqrt (by positivity)
  have hcomp := hsqrt.hasMFDerivAt.comp p (hasMFDerivAt_subtype_val_open cor41BaseOpen p)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h2
  have hmf : (mfderiv cor41BaseI 𝓘(ℝ, ℝ) cor41_f₂ p e₀ : ℝ) =
      (1 / (2 * Real.sqrt (1 + p₀ 0 ^ 2 / 2))) * p₀ 0 := by
    have heq : (mfderiv cor41BaseI 𝓘(ℝ, ℝ) cor41_f₂ p e₀ : ℝ) = _ :=
      congrArg (fun L : TangentSpace cor41BaseI p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (cor41_f₂ p) ↦
        (L e₀ : ℝ)) hcomp.mfderiv
    rw [heq]
    change (((1 / (2 * Real.sqrt (1 + p₀ 0 ^ 2 / 2))) •
      (p₀ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) e₀_vec : ℝ) = _
    simp [e₀_vec]
  rw [hmf, show p₀ 0 = 1 from rfl] at h2
  have hpos : (0 : ℝ) < (1 / (2 * Real.sqrt (1 + 1 ^ 2 / 2))) * 1 := by positivity
  linarith

/-- Global immersion `φ : (0, ∞) × (ℝ² × ℝ²) → ℂ⁶` refuting printed Corollary 4.1:
`φ(x, (u, v), (z, w)) = (u + iv, (x/√2) cos z, (x/√2) cos w, (x/√2) sin z, (x/√2) sin w, z + iw)`.
-/
def cor41Embedding (q : Cor41M) : EuclideanComplexAmb 6 :=
  let x := q.1.1 0; let u := q.2.1 0; let v := q.2.1 1
  let z := q.2.2 0; let w := q.2.2 1
  let r := (Real.sqrt 2)⁻¹ * x
  WithLp.toLp 2 ![⟨u, v⟩, ⟨r * Real.cos z, 0⟩, ⟨r * Real.cos w, 0⟩,
    ⟨r * Real.sin z, 0⟩, ⟨r * Real.sin w, 0⟩, ⟨z, w⟩]

private abbrev Cor41Dom :=
  EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

private def cor41RawMap (y : Cor41Dom) : EuclideanComplexAmb 6 :=
  let x := y.1 0; let u := y.2.1 0; let v := y.2.1 1
  let z := y.2.2 0; let w := y.2.2 1
  let r := (Real.sqrt 2)⁻¹ * x
  WithLp.toLp 2 ![⟨u, v⟩, ⟨r * Real.cos z, 0⟩, ⟨r * Real.cos w, 0⟩,
    ⟨r * Real.sin z, 0⟩, ⟨r * Real.sin w, 0⟩, ⟨z, w⟩]

private def cor41RawX (q : Cor41M) : EuclideanComplexAmb 6 :=
  let z := q.2.2 0; let w := q.2.2 1; let s := (Real.sqrt 2)⁻¹
  WithLp.toLp 2 ![0, ⟨s * Real.cos z, 0⟩, ⟨s * Real.cos w, 0⟩,
    ⟨s * Real.sin z, 0⟩, ⟨s * Real.sin w, 0⟩, 0]

private def cor41RawU : EuclideanComplexAmb 6 := WithLp.toLp 2 ![⟨1, 0⟩, 0, 0, 0, 0, 0]
private def cor41RawV : EuclideanComplexAmb 6 := Complex.I • cor41RawU

private def cor41RawZ (q : Cor41M) : EuclideanComplexAmb 6 :=
  let z := q.2.2 0; let r := (Real.sqrt 2)⁻¹ * q.1.1 0
  WithLp.toLp 2 ![0, ⟨-r * Real.sin z, 0⟩, 0, ⟨r * Real.cos z, 0⟩, 0, ⟨1, 0⟩]

private def cor41RawW (q : Cor41M) : EuclideanComplexAmb 6 :=
  let w := q.2.2 1; let r := (Real.sqrt 2)⁻¹ * q.1.1 0
  WithLp.toLp 2 ![0, 0, ⟨-r * Real.sin w, 0⟩, 0, ⟨r * Real.cos w, 0⟩, ⟨0, 1⟩]

private lemma cor41_rawMap_contDiff : ContDiff ℝ 2 cor41RawMap := by
  have hx : ContDiff ℝ 2 (fun y : Cor41Dom ↦ y.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff (n := 2)).comp
      contDiff_fst
  have hu : ContDiff ℝ 2 (fun y : Cor41Dom ↦ y.2.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hv : ContDiff ℝ 2 (fun y : Cor41Dom ↦ y.2.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hz : ContDiff ℝ 2 (fun y : Cor41Dom ↦ y.2.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_snd.comp contDiff_snd)
  have hw : ContDiff ℝ 2 (fun y : Cor41Dom ↦ y.2.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_snd.comp contDiff_snd)
  have hr : ContDiff ℝ 2 (fun y : Cor41Dom ↦ (Real.sqrt 2)⁻¹ * y.1 0) := contDiff_const.mul hx
  have hmkC {f g : Cor41Dom → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
      ContDiff ℝ 2 (fun y ↦ (⟨f y, g y⟩ : ℂ)) := by
    have hfun : (fun y ↦ (⟨f y, g y⟩ : ℂ)) =
        fun y ↦ Complex.ofRealCLM (f y) + Complex.ofRealCLM (g y) * Complex.I :=
      funext fun y ↦ Complex.mk_eq_add_mul_I (f y) (g y)
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp hf).add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 6 ↦ ℂ)).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k
  · exact hmkC hu hv
  · exact hmkC (hr.mul hz.cos) contDiff_const
  · exact hmkC (hr.mul hw.cos) contDiff_const
  · exact hmkC (hr.mul hz.sin) contDiff_const
  · exact hmkC (hr.mul hw.sin) contDiff_const
  · exact hmkC hz hw

theorem cor41_contMDiff : ContMDiff cor41I (euclideanComplexAmbI 6) 2 cor41Embedding := by
  have hsub : ContMDiff cor41I 𝓘(ℝ, Cor41Dom) 2
      (fun q : Cor41M ↦ (q.1.1, (q.2.1, q.2.2))) :=
    ((contMDiff_subtype_val (U := cor41BaseOpen)).comp contMDiff_fst).prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  exact cor41_rawMap_contDiff.contMDiff.comp hsub

private lemma cor41_fromTangentSpace_mfderiv (q : Cor41M) (ξ : TangentSpace cor41I q) :
    NormedSpace.fromTangentSpace (cor41Embedding q)
        (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q ξ) =
      (ξ.1 0) • cor41RawX q + (ξ.2.1 0) • cor41RawU + (ξ.2.1 1) • cor41RawV +
        (ξ.2.2 0) • cor41RawZ q + (ξ.2.2 1) • cor41RawW q := by
  let y : Cor41Dom := (q.1.1, (q.2.1, q.2.2))
  have h0 := (hasMFDerivAt_subtype_val_open cor41BaseOpen q.1).comp q
    (hasMFDerivAt_fst (I := cor41BaseI) (I' := cor41Fiber1I.prod cor41Fiber2I) q)
  have h1 := (hasMFDerivAt_fst (I := cor41Fiber1I) (I' := cor41Fiber2I) q.2).comp q
    (hasMFDerivAt_snd (I := cor41BaseI) (I' := cor41Fiber1I.prod cor41Fiber2I) q)
  have h2 := (hasMFDerivAt_snd (I := cor41Fiber1I) (I' := cor41Fiber2I) q.2).comp q
    (hasMFDerivAt_snd (I := cor41BaseI) (I' := cor41Fiber1I.prod cor41Fiber2I) q)
  have htot : HasMFDerivAt cor41I (euclideanComplexAmbI 6)
      (cor41RawMap ∘ fun r : Cor41M ↦ (r.1.1, (r.2.1, r.2.2))) q _ :=
    (cor41_rawMap_contDiff.differentiable two_ne_zero y).mdifferentiableAt.hasMFDerivAt.comp q
      (h0.prodMk (h1.prodMk h2))
  let v : Cor41Dom := (ξ.1, (ξ.2.1, ξ.2.2))
  have htot_val : NormedSpace.fromTangentSpace (cor41Embedding q)
      (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q ξ) =
      fderiv ℝ cor41RawMap y v := by
    change NormedSpace.fromTangentSpace (cor41Embedding q)
      (mfderiv cor41I (euclideanComplexAmbI 6)
        (cor41RawMap ∘ fun r : Cor41M ↦ (r.1.1, (r.2.1, r.2.2))) q ξ) = _
    rw [htot.mfderiv, mfderiv_eq_fderiv]; rfl
  rw [htot_val]
  let fst₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  let snd₁ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  let fst₂ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let snd₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hx : HasFDerivAt (fun p : Cor41Dom ↦ p.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp fst₁) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp fst₁).hasFDerivAt
  have hu : HasFDerivAt (fun p : Cor41Dom ↦ p.2.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst₂.comp snd₁)).hasFDerivAt
  have hv : HasFDerivAt (fun p : Cor41Dom ↦ p.2.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst₂.comp snd₁)).hasFDerivAt
  have hz : HasFDerivAt (fun p : Cor41Dom ↦ p.2.2 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd₂.comp snd₁)).hasFDerivAt
  have hw : HasFDerivAt (fun p : Cor41Dom ↦ p.2.2 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd₂.comp snd₁)).hasFDerivAt
  have hmkC {f g : Cor41Dom → ℝ} {f' g' : Cor41Dom →L[ℝ] ℝ}
      (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
      HasFDerivAt (fun p ↦ (⟨f p, g p⟩ : ℂ))
        (Complex.ofRealCLM.comp f' + g'.smulRight Complex.I) y := by
    have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
        fun p ↦ Complex.ofRealCLM (f p) + g p • Complex.I :=
      funext fun p ↦ (Complex.mk_eq_add_mul_I (f p) (g p)).trans (by simp [Complex.real_smul])
    rw [hfun]; exact (Complex.ofRealCLM.hasFDerivAt.comp y hf).add (hg.smul_const Complex.I)
  have hr := hx.const_mul (Real.sqrt 2)⁻¹
  have hd0 := hmkC hu hv
  have hd1 := hmkC (hr.mul hz.cos) (hasFDerivAt_const (0 : ℝ) y)
  have hd2 := hmkC (hr.mul hw.cos) (hasFDerivAt_const (0 : ℝ) y)
  have hd3 := hmkC (hr.mul hz.sin) (hasFDerivAt_const (0 : ℝ) y)
  have hd4 := hmkC (hr.mul hw.sin) (hasFDerivAt_const (0 : ℝ) y)
  have hd5 := hmkC hz hw
  have hpi : HasFDerivAt (fun p k ↦ cor41RawMap p k)
      (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ cor41RawMap p k) y) y := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hd0.differentiableAt.hasFDerivAt
    · exact hd1.differentiableAt.hasFDerivAt
    · exact hd2.differentiableAt.hasFDerivAt
    · exact hd3.differentiableAt.hasFDerivAt
    · exact hd4.differentiableAt.hasFDerivAt
    · exact hd5.differentiableAt.hasFDerivAt
  have hraw : fderiv ℝ cor41RawMap y =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ cor41RawMap p k) y) :=
    ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 6 ↦ ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi).fderiv
  have vec6_0 (a0 a1 a2 a3 a4 a5 : ℂ) : ![a0, a1, a2, a3, a4, a5] 0 = a0 := rfl
  have vec6_1 (a0 a1 a2 a3 a4 a5 : ℂ) : ![a0, a1, a2, a3, a4, a5] 1 = a1 := rfl
  have vec6_2 (a0 a1 a2 a3 a4 a5 : ℂ) : ![a0, a1, a2, a3, a4, a5] 2 = a2 := rfl
  have vec6_3 (a0 a1 a2 a3 a4 a5 : ℂ) : ![a0, a1, a2, a3, a4, a5] 3 = a3 := rfl
  have vec6_4 (a0 a1 a2 a3 a4 a5 : ℂ) : ![a0, a1, a2, a3, a4, a5] 4 = a4 := rfl
  have vec6_5 (a0 a1 a2 a3 a4 a5 : ℂ) : ![a0, a1, a2, a3, a4, a5] 5 = a5 := rfl
  have amb6_ext {a b : EuclideanComplexAmb 6} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
      (h2 : a 2 = b 2) (h3 : a 3 = b 3) (h4 : a 4 = b 4) (h5 : a 5 = b 5) : a = b :=
    PiLp.ext <| Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
      Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_succ.mpr ⟨h3,
        Fin.forall_fin_succ.mpr ⟨h4, Fin.forall_fin_succ.mpr ⟨h5,
          Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩⟩⟩
  have hpair (f' g' : Cor41Dom →L[ℝ] ℝ) (w : Cor41Dom) :
      (Complex.ofRealCLM.comp f' + g'.smulRight Complex.I) w = (⟨f' w, g' w⟩ : ℂ) :=
    Complex.ext (by simp [Complex.ofRealCLM_apply]) (by simp [Complex.ofRealCLM_apply])
  have hf0 : fderiv ℝ (fun p ↦ cor41RawMap p 0) y = _ := hd0.fderiv
  have hf1 : fderiv ℝ (fun p ↦ cor41RawMap p 1) y = _ := hd1.fderiv
  have hf2 : fderiv ℝ (fun p ↦ cor41RawMap p 2) y = _ := hd2.fderiv
  have hf3 : fderiv ℝ (fun p ↦ cor41RawMap p 3) y = _ := hd3.fderiv
  have hf4 : fderiv ℝ (fun p ↦ cor41RawMap p 4) y = _ := hd4.fderiv
  have hf5 : fderiv ℝ (fun p ↦ cor41RawMap p 5) y = _ := hd5.fderiv
  rw [hraw]
  dsimp only [cor41RawX, cor41RawU, cor41RawV, cor41RawZ, cor41RawW]
  rw [euclideanComplex_smul_I_toLp]
  refine amb6_ext ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.add_apply,
      PiLp.smul_apply, Complex.real_smul]
  · change fderiv ℝ (fun p ↦ cor41RawMap p 0) y v = _
    rw [show fderiv ℝ (fun p ↦ cor41RawMap p 0) y v = ⟨ξ.2.1 0, ξ.2.1 1⟩ from by
      rw [hf0, hpair]; rfl]
    repeat rw [vec6_0]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor41RawMap p 1) y v = _
    rw [show fderiv ℝ (fun p ↦ cor41RawMap p 1) y v =
        ⟨((Real.sqrt 2)⁻¹ * q.1.1 0) * (-Real.sin (q.2.2 0) * ξ.2.2 0) +
          Real.cos (q.2.2 0) * ((Real.sqrt 2)⁻¹ * ξ.1 0), 0⟩ from by
      rw [hf1, hpair]
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
      rfl]
    repeat rw [vec6_1]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor41RawMap p 2) y v = _
    rw [show fderiv ℝ (fun p ↦ cor41RawMap p 2) y v =
        ⟨((Real.sqrt 2)⁻¹ * q.1.1 0) * (-Real.sin (q.2.2 1) * ξ.2.2 1) +
          Real.cos (q.2.2 1) * ((Real.sqrt 2)⁻¹ * ξ.1 0), 0⟩ from by
      rw [hf2, hpair]
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
      rfl]
    repeat rw [vec6_2]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor41RawMap p 3) y v = _
    rw [show fderiv ℝ (fun p ↦ cor41RawMap p 3) y v =
        ⟨((Real.sqrt 2)⁻¹ * q.1.1 0) * (Real.cos (q.2.2 0) * ξ.2.2 0) +
          Real.sin (q.2.2 0) * ((Real.sqrt 2)⁻¹ * ξ.1 0), 0⟩ from by
      rw [hf3, hpair]
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
      rfl]
    repeat rw [vec6_3]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor41RawMap p 4) y v = _
    rw [show fderiv ℝ (fun p ↦ cor41RawMap p 4) y v =
        ⟨((Real.sqrt 2)⁻¹ * q.1.1 0) * (Real.cos (q.2.2 1) * ξ.2.2 1) +
          Real.sin (q.2.2 1) * ((Real.sqrt 2)⁻¹ * ξ.1 0), 0⟩ from by
      rw [hf4, hpair]
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
      rfl]
    repeat rw [vec6_4]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor41RawMap p 5) y v = _
    rw [show fderiv ℝ (fun p ↦ cor41RawMap p 5) y v = ⟨ξ.2.2 0, ξ.2.2 1⟩ from by
      rw [hf5, hpair]; rfl]
    repeat rw [vec6_5]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring

private lemma cor41_smul_I_toLp (a0 a1 a2 a3 a4 a5 : ℂ) :
    Complex.I • (WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5] : EuclideanComplexAmb 6) =
      WithLp.toLp 2 ![Complex.I * a0, Complex.I * a1, Complex.I * a2,
        Complex.I * a3, Complex.I * a4, Complex.I * a5] := by
  apply PiLp.ext; intro k; fin_cases k <;> rfl

private lemma cor41_inner_toLp (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℂ) :
    inner ℝ (WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5] : EuclideanComplexAmb 6)
        (WithLp.toLp 2 ![b0, b1, b2, b3, b4, b5] : EuclideanComplexAmb 6) =
      (a0.re * b0.re + a0.im * b0.im) + (a1.re * b1.re + a1.im * b1.im) +
      (a2.re * b2.re + a2.im * b2.im) + (a3.re * b3.re + a3.im * b3.im) +
      (a4.re * b4.re + a4.im * b4.im) + (a5.re * b5.re + a5.im * b5.im) := by
  rw [euclideanComplex_inner_amb 6, Fin.sum_univ_six]; rfl

private lemma cor41Raw_frame_inner (q : Cor41M) :
    inner ℝ (cor41RawX q) (cor41RawX q) = 1 ∧
    inner ℝ cor41RawU cor41RawU = 1 ∧
    inner ℝ cor41RawV cor41RawV = 1 ∧
    inner ℝ (cor41RawZ q) (cor41RawZ q) = 1 + q.1.1 0 ^ 2 / 2 ∧
    inner ℝ (cor41RawW q) (cor41RawW q) = 1 + q.1.1 0 ^ 2 / 2 ∧
    inner ℝ (cor41RawX q) cor41RawU = 0 ∧
    inner ℝ (cor41RawX q) cor41RawV = 0 ∧
    inner ℝ (cor41RawX q) (cor41RawZ q) = 0 ∧
    inner ℝ (cor41RawX q) (cor41RawW q) = 0 ∧
    inner ℝ cor41RawU cor41RawV = 0 ∧
    inner ℝ cor41RawU (cor41RawZ q) = 0 ∧
    inner ℝ cor41RawU (cor41RawW q) = 0 ∧
    inner ℝ cor41RawV (cor41RawZ q) = 0 ∧
    inner ℝ cor41RawV (cor41RawW q) = 0 ∧
    inner ℝ (cor41RawZ q) (cor41RawW q) = 0 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [cor41RawX, cor41RawV, cor41RawU, cor41RawZ, cor41RawW]
    try rw [cor41_smul_I_toLp]
    rw [cor41_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    first | done |
      (rw [hinv2]; (try rw [Real.cos_sq' (q.2.2 0)]); (try rw [Real.cos_sq' (q.2.2 1)]); ring)

private lemma cor41Raw_J_frame_inner (q : Cor41M) :
    inner ℝ (Complex.I • cor41RawX q) (cor41RawX q) = 0 ∧
    inner ℝ (Complex.I • cor41RawX q) cor41RawU = 0 ∧
    inner ℝ (Complex.I • cor41RawX q) cor41RawV = 0 ∧
    inner ℝ (Complex.I • cor41RawX q) (cor41RawZ q) = 0 ∧
    inner ℝ (Complex.I • cor41RawX q) (cor41RawW q) = 0 ∧
    inner ℝ (Complex.I • cor41RawZ q) (cor41RawX q) = 0 ∧
    inner ℝ (Complex.I • cor41RawZ q) cor41RawU = 0 ∧
    inner ℝ (Complex.I • cor41RawZ q) cor41RawV = 0 ∧
    inner ℝ (Complex.I • cor41RawZ q) (cor41RawZ q) = 0 ∧
    inner ℝ (Complex.I • cor41RawZ q) (cor41RawW q) = 1 ∧
    inner ℝ (Complex.I • cor41RawW q) (cor41RawX q) = 0 ∧
    inner ℝ (Complex.I • cor41RawW q) cor41RawU = 0 ∧
    inner ℝ (Complex.I • cor41RawW q) cor41RawV = 0 ∧
    inner ℝ (Complex.I • cor41RawW q) (cor41RawZ q) = -1 ∧
    inner ℝ (Complex.I • cor41RawW q) (cor41RawW q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [cor41RawX, cor41RawV, cor41RawU, cor41RawZ, cor41RawW]
    rw [cor41_smul_I_toLp]; try rw [cor41_smul_I_toLp]
    rw [cor41_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring

private lemma cor41_tripleTangentEquiv_apply (q : Cor41M) (ξ : TangentSpace cor41I q) :
    tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

/-- `cor41Embedding` is a `C²` isometric immersion of `(0, ∞) ×_1 ℝ² ×_σ ℝ²` into `ℂ⁶`. -/
theorem cor41_isIsometricImmersion :
    let _ := cor41BaseBundle
    let _ := cor41RiemannianBundle
    IsIsometricImmersion cor41I (euclideanComplexAmbI 6) 2 cor41Embedding := by
  let _ := cor41BaseBundle
  let _ := cor41RiemannianBundle
  have hiso : ∀ (q : Cor41M) (ξ η : TangentSpace cor41I q),
      inner ℝ (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q ξ)
        (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    obtain ⟨hXX, hUU, hVV, hZZ, hWW, hXU, hXV, hXZ, hXW, hUV, hUZ, hUW, hVZ, hVW, hZW⟩ :=
      cor41Raw_frame_inner q
    have hs {a b : EuclideanComplexAmb 6} (h : inner ℝ a b = 0) : inner ℝ b a = 0 :=
      (real_inner_comm a b).trans h
    have hlin : ∀ (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
        inner ℝ (a₁ • cor41RawX q + a₂ • cor41RawU + a₃ • cor41RawV +
            a₄ • cor41RawZ q + a₅ • cor41RawW q)
          (b₁ • cor41RawX q + b₂ • cor41RawU + b₃ • cor41RawV +
            b₄ • cor41RawZ q + b₅ • cor41RawW q) =
          a₁ * b₁ + (a₂ * b₂ + a₃ * b₃) + (1 + q.1.1 0 ^ 2 / 2) * (a₄ * b₄ + a₅ * b₅) := by
      intro a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hXX, hUU, hVV, hZZ, hWW, hXU, hXV, hXZ, hXW, hUV, hUZ, hUW, hVZ, hVW,
        hZW, hs hXU, hs hXV, hs hXZ, hs hXW, hs hUV, hs hUZ, hs hUW, hs hVZ, hs hVW, hs hZW]
      ring
    change inner ℝ (NormedSpace.fromTangentSpace (cor41Embedding q)
        (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q ξ))
      (NormedSpace.fromTangentSpace (cor41Embedding q)
        (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q η)) = inner ℝ ξ η
    rw [cor41_fromTangentSpace_mfderiv q ξ, cor41_fromTangentSpace_mfderiv q η,
      hlin, cor41_isBiwarpedProduct.inner_eq, cor41_tripleTangentEquiv_apply,
      cor41_tripleTangentEquiv_apply]
    have hf2_sq : cor41_f₂ q.1 ^ 2 = 1 + q.1.1 0 ^ 2 / 2 := Real.sq_sqrt (by positivity)
    have h0 : inner ℝ (ξ.1 : EuclideanSpace ℝ (Fin 1)) (η.1 : EuclideanSpace ℝ (Fin 1)) =
        ξ.1 0 * η.1 0 := by simp [PiLp.inner_apply, mul_comm]
    have h1 : inner ℝ ξ.2.1 η.2.1 = ξ.2.1 0 * η.2.1 0 + ξ.2.1 1 * η.2.1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h2 : inner ℝ ξ.2.2 η.2.2 = ξ.2.2 0 * η.2.2 0 + ξ.2.2 1 * η.2.2 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    change _ = inner ℝ (ξ.1 : EuclideanSpace ℝ (Fin 1)) (η.1 : EuclideanSpace ℝ (Fin 1)) +
      (1 : ℝ) ^ 2 * inner ℝ ξ.2.1 η.2.1 + cor41_f₂ q.1 ^ 2 * inner ℝ ξ.2.2 η.2.2
    rw [h0, h1, h2, hf2_sq]; ring
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨cor41_contMDiff, hiso⟩

/-- Pointwise slant angle `θ(x) = arccos(1 / (1 + x² / 2)) ∈ (0, π / 2)` on `Cor41M`. -/
@[expose] def cor41SlantAngle (q : Cor41M) : ℝ :=
  Real.arccos (1 + q.1.1 0 ^ 2 / 2)⁻¹

theorem cor41_slantAngle_mem_Ioo (q : Cor41M) :
    0 < cor41SlantAngle q ∧ cor41SlantAngle q < Real.pi / 2 := by
  have hx : 0 < q.1.1 0 := q.1.2
  have hgt : 1 < 1 + q.1.1 0 ^ 2 / 2 := by linarith [sq_pos_of_pos hx]
  have hpos : 0 < (1 + q.1.1 0 ^ 2 / 2)⁻¹ := inv_pos.mpr (by linarith)
  have hlt1 : (1 + q.1.1 0 ^ 2 / 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  exact ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi_div_two.mpr hpos⟩

private lemma cor41_slantTanOp_fiber2 (q : Cor41M) (a b : ℝ) :
    let _ := cor41BaseBundle
    let _ := cor41RiemannianBundle
    let s := (1 + q.1.1 0 ^ 2 / 2)⁻¹
    slantTanOp cor41I (euclideanComplexAmbI 6) cor41_isIsometricImmersion
        (euclideanComplexJ 6) q
        ((0 : TangentSpace cor41BaseI q.1),
          ((0 : TangentSpace cor41Fiber1I q.2.1),
            (WithLp.toLp 2 ![a, b] : TangentSpace cor41Fiber2I q.2.2))) =
      ((0 : TangentSpace cor41BaseI q.1),
        ((0 : TangentSpace cor41Fiber1I q.2.1),
          (WithLp.toLp 2 ![-s * b, s * a] : TangentSpace cor41Fiber2I q.2.2))) := by
  intro _ _ s
  let _ := cor41BaseBundle
  let _ := cor41RiemannianBundle
  let v : TangentSpace cor41I q := (0, (0, WithLp.toLp 2 ![a, b]))
  let Tv : TangentSpace cor41I q := (0, (0, WithLp.toLp 2 ![-s * b, s * a]))
  change slantTanOp cor41I (euclideanComplexAmbI 6) cor41_isIsometricImmersion
    (euclideanComplexJ 6) q v = Tv
  apply ext_inner_right ℝ; intro η
  have hlhs : inner ℝ (slantTanOp cor41I (euclideanComplexAmbI 6) cor41_isIsometricImmersion
      (euclideanComplexJ 6) q v) η = a * η.2.2 1 - b * η.2.2 0 := by
    have hsum := mfderiv_slantTanOp_add_slantNormOp cor41I (euclideanComplexAmbI 6)
      cor41_isIsometricImmersion (euclideanComplexJ 6) q v
    have horth := inner_slantNormOp_mfderiv_eq_zero cor41I (euclideanComplexAmbI 6)
      cor41_isIsometricImmersion (euclideanComplexJ 6) q v η
    obtain ⟨_, _, _, _, _, hZX, hZU, hZV, hZZ, hZW, hWX, hWU, hWV, hWZ, hWW⟩ :=
      cor41Raw_J_frame_inner q
    rw [← cor41_isIsometricImmersion.inner_mfderiv q, eq_sub_of_add_eq hsum, inner_sub_left,
      horth, sub_zero]
    change inner ℝ (NormedSpace.fromTangentSpace (cor41Embedding q)
        (euclideanComplexJ 6 (cor41Embedding q)
          (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q v)))
      (NormedSpace.fromTangentSpace (cor41Embedding q)
        (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q η)) = _
    rw [euclideanComplexJ_apply, cor41_fromTangentSpace_mfderiv q v,
      cor41_fromTangentSpace_mfderiv q η]
    have hv0 : v.1 0 = 0 := rfl; have hv1 : v.2.1 0 = 0 := rfl; have hv2 : v.2.1 1 = 0 := rfl
    have hv3 : v.2.2 0 = a := rfl; have hv4 : v.2.2 1 = b := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    simp only [zero_smul, zero_add, smul_add]
    rw [smul_comm Complex.I, smul_comm Complex.I]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hZX, hZU, hZV, hZZ, hZW, hWX, hWU, hWV, hWZ, hWW]
    ring
  have hrhs : inner ℝ Tv η = a * η.2.2 1 - b * η.2.2 0 := by
    rw [cor41_isBiwarpedProduct.inner_eq, cor41_tripleTangentEquiv_apply,
      cor41_tripleTangentEquiv_apply]
    have h2 : inner ℝ Tv.2.2 η.2.2 = -s * b * η.2.2 0 + s * a * η.2.2 1 := by
      simp [Tv, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hf2_sq : cor41_f₂ q.1 ^ 2 = 1 + q.1.1 0 ^ 2 / 2 := Real.sq_sqrt (by positivity)
    have hne : 1 + q.1.1 0 ^ 2 / 2 ≠ 0 := by positivity
    change inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (η.1 : EuclideanSpace ℝ (Fin 1)) +
        (1 : ℝ) ^ 2 * inner ℝ (0 : Cor41Fiber1) η.2.1 + cor41_f₂ q.1 ^ 2 * inner ℝ Tv.2.2 η.2.2 = _
    rw [inner_zero_left, inner_zero_left, mul_zero, add_zero, zero_add, h2, hf2_sq]
    dsimp only [s]; field_simp [hne]; ring
  exact hlhs.trans hrhs.symm

/-- **Erratum Counterexample for Corollary 4.1 (`main.tex` lines 392–395)**:
`cor41Embedding : (0, ∞) ×_1 ℝ² ×_σ ℝ² → ℂ⁶` is a genuine global **non-trivial** biwarped product
submanifold (`f₁ ≡ 1`, `σ(x) = √(1 + x² / 2)`, `¬IsTrivialBiwarpedProduct`) satisfying every
hypothesis of Corollary 4.1: `M_⊥ = (0, ∞)` is totally real, `M_T = ℝ²` is holomorphic, and
`M_θ = ℝ²` is proper pointwise slant (`θ(x) = arccos(1 / (1 + x² / 2)) ∈ (0, π / 2)`). -/
theorem erratum_cor41_counterexample :
    let _ := cor41BaseBundle
    let _ := cor41RiemannianBundle
    IsBiwarpedProduct cor41BaseI cor41Fiber1I cor41Fiber2I
      Cor41Base Cor41Fiber1 Cor41Fiber2 (fun _ ↦ (1 : ℝ)) cor41_f₂ ∧
    ¬IsTrivialBiwarpedProduct (I₀ := cor41BaseI) (fun _ ↦ (1 : ℝ)) cor41_f₂ ∧
    (euclideanComplexJ 6).IsKahlerStructure ∧
    IsTotallyRealDist cor41I (euclideanComplexAmbI 6) cor41Embedding (euclideanComplexJ 6)
      (baseDistribution (I₀ := cor41BaseI) (I₁ := cor41Fiber1I) (I₂ := cor41Fiber2I)) ∧
    IsHolomorphicDist cor41I (euclideanComplexAmbI 6) cor41Embedding (euclideanComplexJ 6)
      (fiber₁Distribution (I₀ := cor41BaseI) (I₁ := cor41Fiber1I) (I₂ := cor41Fiber2I)) ∧
    IsPointwiseSlantDist cor41I (euclideanComplexAmbI 6) cor41_isIsometricImmersion
      (euclideanComplexJ 6)
      (fiber₂Distribution (I₀ := cor41BaseI) (I₁ := cor41Fiber1I) (I₂ := cor41Fiber2I))
      cor41SlantAngle ∧
    (∀ q, 0 < cor41SlantAngle q ∧ cor41SlantAngle q < Real.pi / 2) ∧
    (∀ p₀, 0 < cor41_f₂ p₀) ∧ MDiff cor41_f₂ := by
  let _ := cor41BaseBundle
  let _ := cor41RiemannianBundle
  refine ⟨cor41_isBiwarpedProduct, cor41_not_trivial, euclideanComplexJ_isKahlerStructure 6,
    ?_, ?_, ?_, cor41_slantAngle_mem_Ioo, cor41_f₂_pos, cor41_f₂_mdifferentiable⟩
  · rw [isTotallyRealDist_iff]
    intro q ξ ⟨hξ1, hξ2⟩
    simp only [cor41_tripleTangentEquiv_apply] at hξ1 hξ2
    have hξ1' : ξ.2.1 = 0 := hξ1; have hξ2' : ξ.2.2 = 0 := hξ2
    rw [mem_normalSpace_iff]; intro η
    change inner ℝ (NormedSpace.fromTangentSpace (cor41Embedding q)
        (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q η))
      (NormedSpace.fromTangentSpace (cor41Embedding q)
        (euclideanComplexJ 6 (cor41Embedding q)
          (mfderiv cor41I (euclideanComplexAmbI 6) cor41Embedding q ξ))) = 0
    rw [euclideanComplexJ_apply, cor41_fromTangentSpace_mfderiv q η,
      cor41_fromTangentSpace_mfderiv q ξ, hξ1', hξ2']
    obtain ⟨hXX, hXU, hXV, hXZ, hXW, _⟩ := cor41Raw_J_frame_inner q
    simp only [PiLp.zero_apply, zero_smul, add_zero]
    rw [smul_comm Complex.I, real_inner_comm]
    simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hXX, hXU, hXV, hXZ, hXW, mul_zero, add_zero]
  · rw [isHolomorphicDist_iff]
    intro q ξ ⟨hξ0, hξ2⟩
    simp only [cor41_tripleTangentEquiv_apply] at hξ0 hξ2
    have hξ0' : (ξ.1 : EuclideanSpace ℝ (Fin 1)) = 0 := hξ0
    have hξ2' : ξ.2.2 = 0 := hξ2
    let η : TangentSpace cor41I q := (0, (WithLp.toLp 2 ![-ξ.2.1 1, ξ.2.1 0], 0))
    refine ⟨η, ⟨congrArg (fun t ↦ t.1) (cor41_tripleTangentEquiv_apply q _),
      congrArg (fun t ↦ t.2.2) (cor41_tripleTangentEquiv_apply q _)⟩, ?_⟩
    apply (NormedSpace.fromTangentSpace (cor41Embedding q)).injective
    rw [euclideanComplexJ_apply, cor41_fromTangentSpace_mfderiv q ξ,
      cor41_fromTangentSpace_mfderiv q η, hξ0', hξ2']
    have hη0 : (η.1 : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
    have hη2 : η.2.2 = 0 := rfl
    have hη10 : η.2.1 0 = -ξ.2.1 1 := rfl; have hη11 : η.2.1 1 = ξ.2.1 0 := rfl
    rw [hη0, hη2, hη10, hη11]
    have hIU : Complex.I • cor41RawU = cor41RawV := rfl
    have hIV : Complex.I • cor41RawV = -cor41RawU := by
      rw [cor41RawV, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [PiLp.zero_apply, zero_smul, zero_add, add_zero]
    rw [smul_add, smul_comm Complex.I, smul_comm Complex.I, hIU, hIV]; module
  · rw [isPointwiseSlantDist_iff]
    intro q ξ ⟨hξ0, hξ1⟩
    simp only [cor41_tripleTangentEquiv_apply] at hξ0 hξ1
    have hξ_eq : ξ = ((0 : TangentSpace cor41BaseI q.1), ((0 : TangentSpace cor41Fiber1I q.2.1),
        (WithLp.toLp 2 ![ξ.2.2 0, ξ.2.2 1] : TangentSpace cor41Fiber2I q.2.2))) :=
      Prod.ext hξ0 (Prod.ext hξ1 (PiLp.ext fun i ↦ by fin_cases i <;> rfl))
    have hT1 := (congrArg (slantTanOp cor41I (euclideanComplexAmbI 6) cor41_isIsometricImmersion
      (euclideanComplexJ 6) q) hξ_eq).trans (cor41_slantTanOp_fiber2 q (ξ.2.2 0) (ξ.2.2 1))
    have hT2 := (congrArg (slantTanOp cor41I (euclideanComplexAmbI 6) cor41_isIsometricImmersion
      (euclideanComplexJ 6) q) hT1).trans (cor41_slantTanOp_fiber2 q _ _)
    have hcos : Real.cos (cor41SlantAngle q) = (1 + q.1.1 0 ^ 2 / 2)⁻¹ := by
      apply Real.cos_arccos
      · have h : 0 ≤ (1 + q.1.1 0 ^ 2 / 2)⁻¹ := by positivity
        linarith
      · have h : (1 + q.1.1 0 ^ 2 / 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [sq_nonneg (q.1.1 0)])
        exact h
    rw [hT2, hcos]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : EuclideanSpace ℝ (Fin 1)) =
        -((1 + q.1.1 0 ^ 2 / 2)⁻¹ ^ 2) • (ξ.1 : EuclideanSpace ℝ (Fin 1))
      rw [hξ0]; exact (smul_zero _).symm
    · change (0 : Cor41Fiber1) = -((1 + q.1.1 0 ^ 2 / 2)⁻¹ ^ 2) • ξ.2.1
      rw [hξ1]; exact (smul_zero _).symm
    · have hsmul (c : ℝ) (i : Fin 2) : (c • ξ).2.2 i = c * ξ.2.2 i := rfl
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [hsmul]; dsimp only; rw [Matrix.cons_val_zero]; ring
      · rw [hsmul]; dsimp only; rw [Matrix.cons_val_one, Matrix.cons_val_zero]; ring

end Cor41Counterexample

end Papers.arxiv_1611_08469

end
