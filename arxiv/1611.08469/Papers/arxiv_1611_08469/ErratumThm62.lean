module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.InequalityEquality

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# Explicit Counterexample for the Printed Equality Characterization in Theorem 6.2

Genuine global non-trivial biwarped product proper generalized `J`-induced submanifold of order 1
in `ℂ⁵ ≅ ℝ¹⁰` demonstrating that the printed equality conditions **a)–d)** in Theorem 6.2 of Taştan
(`arXiv:1611.08469v1`, `main.tex` lines 892–898 and 950–965) hold identically everywhere on `M`,
while strict inequality holds in Eq. (6.1) at `p₀ = 0` because the invariant normal subbundle
`𝒟̄^T` is non-trivial (`𝒟̄^T_0 ≠ {0}`).

## Main declarations

- `Papers.arxiv_1611_08469.ErratumThm62Amb`, `Papers.arxiv_1611_08469.erratumThm62J`,
  `Papers.arxiv_1611_08469.erratumThm62J_isKahlerStructure`: ambient Kähler `ℂ⁵ ≅ ℝ¹⁰`.
- `Papers.arxiv_1611_08469.ErratumThm62M`, `Papers.arxiv_1611_08469.erratumThm62Embedding`,
  `Papers.arxiv_1611_08469.erratumThm62_isBiwarpedProduct`,
  `Papers.arxiv_1611_08469.erratumThm62_not_trivial`,
  `Papers.arxiv_1611_08469.erratumThm62_isIsometricImmersion`,
  `Papers.arxiv_1611_08469.erratumThm62_generalizedJInduced`,
  `Papers.arxiv_1611_08469.erratumThm62_isProper`:
  global non-trivial biwarped product proper generalized `J`-induced submanifold of order 1 in `ℂ⁵`
  with warping functions `f₁(u, v) = √(1 + u² + v²)` and `f₂ = 1`, slant angle `π / 4`.
- `Papers.arxiv_1611_08469.erratum_thm62_counterexample`:
  verifies that all printed equality conditions **a)–d)** hold globally on `ErratumThm62M`, while
  `𝒟̄^T_0 ≠ {0}` and strict inequality holds in Eq. (6.1) at `0` (`0 < ‖h_0‖²`).

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 6, Theorem 6.2):

- Counterexample to printed sufficiency of **a)–d)** when `𝒟̄^T ≠ {0}`:
  `erratum_thm62_counterexample` (compare `chen_biwarped_equality_iff` and
  `chen_biwarped_equality_iff_of_normalInvSubbundle_eq_bot` in `InequalityEquality.lean`).

## Formalization notes

In `main.tex` (`lines 892–898, 950–965`), Theorem 6.2 states that
equality holds identically in Eq. (6.1) if and only if **a)–d)** hold, omitting the `𝒟̄^T`
mixed orthogonality terms `g(h(𝒟^T, 𝒟^⊥), 𝒟̄^T) = 0` and `g(h(𝒟^T, 𝒟^θ), 𝒟̄^T) = 0` appearing in
Eq. (6.2) (`line 916`). See `README.md (`## Formalization Notes`)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped BigOperators Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section AmbientSpace

/-- Ambient 10-dimensional Euclidean Kähler manifold `ℂ⁵ ≅ ℝ¹⁰`. -/
abbrev ErratumThm62Amb := EuclideanSpace ℂ (Fin 5)

/-- Standard real manifold model on `ℂ⁵ ≅ ℝ¹⁰`. -/
abbrev erratumThm62AmbI :
    ModelWithCorners ℝ ErratumThm62Amb ErratumThm62Amb := 𝓘(ℝ, ErratumThm62Amb)

/-- Canonical Kähler almost complex structure `J` on `ℂ⁵`. -/
def erratumThm62J : SmoothAlmostComplexStructure erratumThm62AmbI ErratumThm62Amb :=
  SmoothAlmostComplexStructure.ofComplexManifold ErratumThm62Amb ErratumThm62Amb

private lemma erratumThm62J_apply (z : ErratumThm62Amb) (v : TangentSpace erratumThm62AmbI z) :
    NormedSpace.fromTangentSpace z (erratumThm62J z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold z v

private lemma erratumThm62J_isRiemannianHermitian : erratumThm62J.IsRiemannianHermitian := by
  intro z u v
  change inner ℝ (NormedSpace.fromTangentSpace z (erratumThm62J z u))
      (NormedSpace.fromTangentSpace z (erratumThm62J z v)) =
    inner ℝ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)
  rw [erratumThm62J_apply, erratumThm62J_apply]
  change RCLike.re (inner ℂ (Complex.I • NormedSpace.fromTangentSpace z u)
      (Complex.I • NormedSpace.fromTangentSpace z v)) =
    RCLike.re (inner ℂ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v))
  rw [inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc]; simp

private lemma erratumThm62Amb_triv_symm (x a y : ErratumThm62Amb) :
    (trivializationAt ErratumThm62Amb (TangentSpace erratumThm62AmbI) x).symm y a =
      (tangentSpaceCastModel erratumThm62AmbI y).symm a := by
  let C : TangentSpace erratumThm62AmbI y := (tangentSpaceCastModel erratumThm62AmbI y).symm a
  have hy : y ∈ (trivializationAt ErratumThm62Amb (TangentSpace erratumThm62AmbI) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial
  have hval :
      trivializationAt ErratumThm62Amb (TangentSpace erratumThm62AmbI) x ⟨y, C⟩ = (y, a) := by
    rw [TangentBundle.trivializationAt_apply]; simp [C, chartAt_self_eq, fderivWithin_univ]; rfl
  exact (congrArg (fun p ↦ (trivializationAt ErratumThm62Amb
      (TangentSpace erratumThm62AmbI) x).symm p.1 p.2) hval.symm).trans
    ((trivializationAt ErratumThm62Amb
      (TangentSpace erratumThm62AmbI) x).symm_apply_apply_mk hy C)

private lemma erratumThm62Amb_extend_eq (x : ErratumThm62Amb)
    (v : TangentSpace erratumThm62AmbI x) :
    FiberBundle.extend ErratumThm62Amb v = fun y ↦
      (tangentSpaceCastModel erratumThm62AmbI y).symm (NormedSpace.fromTangentSpace x v) :=
  funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
    (I := erratumThm62AmbI) (x := x) v) y).trans (erratumThm62Amb_triv_symm x _ y)

private lemma erratumThm62Amb_covariant_const (x : ErratumThm62Amb) (c : ErratumThm62Amb)
    (a : TangentSpace erratumThm62AmbI x) :
    leviCivitaConnection erratumThm62AmbI ErratumThm62Amb
      (fun y ↦ (tangentSpaceCastModel erratumThm62AmbI y).symm c) x a = 0 := by
  let C (b y : ErratumThm62Amb) : TangentSpace erratumThm62AmbI y :=
    (tangentSpaceCastModel erratumThm62AmbI y).symm b
  apply ext_inner_right ℝ; intro z
  let c' : TangentSpace erratumThm62AmbI x := C c x
  have hk := two_inner_leviCivitaConnection_eq_koszul (I := erratumThm62AmbI) (M := ErratumThm62Amb)
    (FiberBundle.mdifferentiableAt_extend erratumThm62AmbI ErratumThm62Amb a)
    (FiberBundle.mdifferentiableAt_extend erratumThm62AmbI ErratumThm62Amb c')
    (FiberBundle.mdifferentiableAt_extend erratumThm62AmbI ErratumThm62Amb z)
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self, erratumThm62Amb_extend_eq,
    erratumThm62Amb_extend_eq, erratumThm62Amb_extend_eq,
    koszul_apply (I := erratumThm62AmbI)] at hk
  have hc' : NormedSpace.fromTangentSpace x c' = c := rfl
  have hinner (p₁ p₂ : ErratumThm62Amb) :
      (fun y ↦ inner ℝ (C p₁ y) (C p₂ y)) = fun _ : ErratumThm62Amb ↦ inner ℝ p₁ p₂ := rfl
  have hbr (p₁ p₂ : ErratumThm62Amb) : mlieBracket erratumThm62AmbI (C p₁) (C p₂) x = 0 :=
    (tangentSpaceCastModel erratumThm62AmbI x).injective
      ((VectorField.mlieBracket_const_model_space (𝕜 := ℝ) p₁ p₂ x).trans (map_zero _).symm)
  rw [hc', hinner, hinner, hinner, hbr, hbr, hbr] at hk
  simp only [mvfderiv_const, zero_apply, inner_zero_left, add_zero, sub_zero] at hk
  rw [inner_zero_left]; linarith

private lemma erratumThm62Amb_christoffelMap_eq_zero (x : ErratumThm62Amb)
    (w v : ErratumThm62Amb) :
    christoffelMap (Module.finBasis ℝ ErratumThm62Amb)
      ((leviCivitaConnection erratumThm62AmbI ErratumThm62Amb).isCovariantDerivativeOn
        (s := (trivializationAt ErratumThm62Amb (TangentSpace erratumThm62AmbI) x).baseSet))
      x w v = 0 := by
  let w' : TangentSpace erratumThm62AmbI x := w
  let v' : TangentSpace erratumThm62AmbI x := v
  rw [← covariantDerivative_extend_eq_christoffelMap (I := erratumThm62AmbI)
    (cov := leviCivitaConnection erratumThm62AmbI ErratumThm62Amb)
    (Module.finBasis ℝ ErratumThm62Amb) v' w', erratumThm62Amb_extend_eq]
  exact erratumThm62Amb_covariant_const x _ v'

/-- The canonical almost complex structure `erratumThm62J` on `ℂ⁵` is Kähler (`∇ J = 0`). -/
theorem erratumThm62J_isKahlerStructure : erratumThm62J.IsKahlerStructure := by
  refine ⟨erratumThm62J_isRiemannianHermitian, fun x u v ↦ ?_⟩
  let C (a y : ErratumThm62Amb) : TangentSpace erratumThm62AmbI y :=
    (tangentSpaceCastModel erratumThm62AmbI y).symm a
  let V : Π y : ErratumThm62Amb, TangentSpace erratumThm62AmbI y :=
    FiberBundle.extend ErratumThm62Amb v
  have hV := FiberBundle.mdifferentiableAt_extend erratumThm62AmbI ErratumThm62Amb v
  let v₀ : ErratumThm62Amb := NormedSpace.fromTangentSpace x v
  have hV_eq : V = C v₀ := erratumThm62Amb_extend_eq x v
  have hJm := erratumThm62J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  rw [← FiberBundle.extend_apply_self ErratumThm62Amb v, (leviCivitaConnection erratumThm62AmbI
    ErratumThm62Amb).hom_apply (leviCivitaConnection erratumThm62AmbI ErratumThm62Amb) hJm hV u]
  have hJV_eq : (fun y ↦ erratumThm62J.toEndomorphism y (V y)) = C (Complex.I • v₀) :=
    funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <|
      (erratumThm62J_apply y (V y)).trans (by rw [hV_eq]; rfl)
  change leviCivitaConnection erratumThm62AmbI ErratumThm62Amb
      (fun y ↦ erratumThm62J.toEndomorphism y (V y)) x u -
    erratumThm62J.toEndomorphism x
      (leviCivitaConnection erratumThm62AmbI ErratumThm62Amb V x u) = 0
  rw [hJV_eq, hV_eq, erratumThm62Amb_covariant_const x _ u,
    erratumThm62Amb_covariant_const x v₀ u, map_zero, sub_zero]

end AmbientSpace

section DomainAndMap

/-- Base holomorphic manifold `ℝ²` (`(u, v)`). -/
abbrev ErratumThm62Base := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `ErratumThm62Base`. -/
abbrev erratumThm62BaseI :
    ModelWithCorners ℝ ErratumThm62Base ErratumThm62Base := 𝓘(ℝ, ErratumThm62Base)

/-- First fiber manifold `ℝ¹` (`x`), totally real. -/
abbrev ErratumThm62Fiber1 := EuclideanSpace ℝ (Fin 1)

/-- Model with corners on `ErratumThm62Fiber1`. -/
abbrev erratumThm62Fiber1I :
    ModelWithCorners ℝ ErratumThm62Fiber1 ErratumThm62Fiber1 := 𝓘(ℝ, ErratumThm62Fiber1)

/-- Second fiber manifold `ℝ²` (`(z₁, z₂)`), slant factor. -/
abbrev ErratumThm62Fiber2 := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `ErratumThm62Fiber2`. -/
abbrev erratumThm62Fiber2I :
    ModelWithCorners ℝ ErratumThm62Fiber2 ErratumThm62Fiber2 := 𝓘(ℝ, ErratumThm62Fiber2)

/-- Product manifold `M = ℝ² × (ℝ¹ × ℝ²)`. -/
abbrev ErratumThm62M := ErratumThm62Base × (ErratumThm62Fiber1 × ErratumThm62Fiber2)

/-- Product model with corners on `ErratumThm62M`. -/
abbrev erratumThm62I :=
  erratumThm62BaseI.prod (erratumThm62Fiber1I.prod erratumThm62Fiber2I)

/-- Global immersion `φ : ℝ² × (ℝ¹ × ℝ²) → ℂ⁵` defined by
`φ(u, v, x, z₁, z₂) = ((u + iv) cos x, (u + iv) sin x, x, z₁ + i z₂ / √2, z₂ / √2)`. -/
def erratumThm62Embedding (q : ErratumThm62M) : ErratumThm62Amb :=
  let u := q.1 0; let v := q.1 1; let x := q.2.1 0
  let z₁ := q.2.2 0; let z₂ := q.2.2 1
  WithLp.toLp 2 ![
    ⟨u * Real.cos x, v * Real.cos x⟩,
    ⟨u * Real.sin x, v * Real.sin x⟩,
    ⟨x, 0⟩,
    ⟨z₁, (Real.sqrt 2)⁻¹ * z₂⟩,
    ⟨(Real.sqrt 2)⁻¹ * z₂, 0⟩]

private def erratumThm62RawU (q : ErratumThm62M) : ErratumThm62Amb :=
  WithLp.toLp 2 ![⟨Real.cos (q.2.1 0), 0⟩, ⟨Real.sin (q.2.1 0), 0⟩, 0, 0, 0]

private def erratumThm62RawV (q : ErratumThm62M) : ErratumThm62Amb :=
  Complex.I • erratumThm62RawU q

private def erratumThm62RawX (q : ErratumThm62M) : ErratumThm62Amb :=
  let u := q.1 0; let v := q.1 1; let x := q.2.1 0
  WithLp.toLp 2 ![
    ⟨-u * Real.sin x, -v * Real.sin x⟩,
    ⟨u * Real.cos x, v * Real.cos x⟩,
    ⟨1, 0⟩, 0, 0]

private def erratumThm62RawZ1 : ErratumThm62Amb :=
  WithLp.toLp 2 ![0, 0, 0, ⟨1, 0⟩, 0]

private def erratumThm62RawZ2 : ErratumThm62Amb :=
  WithLp.toLp 2 ![0, 0, 0, ⟨0, (Real.sqrt 2)⁻¹⟩, ⟨(Real.sqrt 2)⁻¹, 0⟩]

private abbrev erratumThm62_dU : ErratumThm62M →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
private abbrev erratumThm62_dV : ErratumThm62M →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
private abbrev erratumThm62_snd :
    ErratumThm62M →L[ℝ] ErratumThm62Fiber1 × ErratumThm62Fiber2 :=
  ContinuousLinearMap.snd ℝ _ _
private abbrev erratumThm62_dX : ErratumThm62M →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp erratumThm62_snd)
private abbrev erratumThm62_dZ1 : ErratumThm62M →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp erratumThm62_snd)
private abbrev erratumThm62_dZ2 : ErratumThm62M →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp erratumThm62_snd)

private lemma erratumThm62_proj_hasFDerivAt (q : ErratumThm62M) :
    HasFDerivAt (fun p : ErratumThm62M ↦ p.1 0) erratumThm62_dU q ∧
    HasFDerivAt (fun p : ErratumThm62M ↦ p.1 1) erratumThm62_dV q ∧
    HasFDerivAt (fun p : ErratumThm62M ↦ p.2.1 0) erratumThm62_dX q ∧
    HasFDerivAt (fun p : ErratumThm62M ↦ p.2.2 0) erratumThm62_dZ1 q ∧
    HasFDerivAt (fun p : ErratumThm62M ↦ p.2.2 1) erratumThm62_dZ2 q :=
  ⟨erratumThm62_dU.hasFDerivAt, erratumThm62_dV.hasFDerivAt, erratumThm62_dX.hasFDerivAt,
    erratumThm62_dZ1.hasFDerivAt, erratumThm62_dZ2.hasFDerivAt⟩

@[simp] private lemma erratumThm62_dU_apply (w : ErratumThm62M) :
    erratumThm62_dU w = w.1 0 := rfl
@[simp] private lemma erratumThm62_dV_apply (w : ErratumThm62M) :
    erratumThm62_dV w = w.1 1 := rfl
@[simp] private lemma erratumThm62_dX_apply (w : ErratumThm62M) :
    erratumThm62_dX w = w.2.1 0 := rfl
@[simp] private lemma erratumThm62_dZ1_apply (w : ErratumThm62M) :
    erratumThm62_dZ1 w = w.2.2 0 := rfl
@[simp] private lemma erratumThm62_dZ2_apply (w : ErratumThm62M) :
    erratumThm62_dZ2 w = w.2.2 1 := rfl

private def clmPair61 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f' g' : E →L[ℝ] ℝ) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp f' + g'.smulRight Complex.I

@[simp] private lemma clmPair61_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f' g' : E →L[ℝ] ℝ) (v : E) : clmPair61 f' g' v = (⟨f' v, g' v⟩ : ℂ) :=
  Complex.ext (by simp [clmPair61, Complex.ofRealCLM_apply])
    (by simp [clmPair61, Complex.ofRealCLM_apply])

private lemma hasFDerivAt_mkC61 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun p ↦ (⟨f p, g p⟩ : ℂ)) (clmPair61 f' g') y := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp y hf
  have h2 := hg.smul_const Complex.I
  have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
      fun p ↦ Complex.ofRealCLM (f p) + g p • Complex.I :=
    funext fun p ↦ (Complex.mk_eq_add_mul_I (f p) (g p)).trans (by simp [Complex.real_smul])
  rw [hfun]; exact h1.add h2

private lemma hasFDerivAt_pi5 {f0 f1 f2 f3 f4 : ErratumThm62M → ℂ}
    {f0' f1' f2' f3' f4' : ErratumThm62M →L[ℝ] ℂ} {y : ErratumThm62M}
    (h0 : HasFDerivAt f0 f0' y) (h1 : HasFDerivAt f1 f1' y) (h2 : HasFDerivAt f2 f2' y)
    (h3 : HasFDerivAt f3 f3' y) (h4 : HasFDerivAt f4 f4' y) :
    HasFDerivAt (fun p ↦ (WithLp.toLp 2 ![f0 p, f1 p, f2 p, f3 p, f4 p] : ErratumThm62Amb))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![f0', f1', f2', f3', f4'])) y := by
  let g : ErratumThm62M → Fin 5 → ℂ := fun p ↦ ![f0 p, f1 p, f2 p, f3 p, f4 p]
  let g' : Fin 5 → ErratumThm62M →L[ℝ] ℂ := ![f0', f1', f2', f3', f4']
  have hpi : HasFDerivAt g (ContinuousLinearMap.pi g') y := hasFDerivAt_pi.mpr fun j ↦ by
    fin_cases j <;> assumption
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap).hasFDerivAt.comp y hpi

private lemma amb5_ext {a b : ErratumThm62Amb}
    (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1)
    (h2 : a.ofLp 2 = b.ofLp 2) (h3 : a.ofLp 3 = b.ofLp 3)
    (h4 : a.ofLp 4 = b.ofLp 4) : a = b :=
  PiLp.ext <| Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
    Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_succ.mpr ⟨h3,
      Fin.forall_fin_succ.mpr ⟨h4, Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩⟩

private lemma vec5_0 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 0 = a0 := rfl
private lemma vec5_1 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 1 = a1 := rfl
private lemma vec5_2 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 2 = a2 := rfl
private lemma vec5_3 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 3 = a3 := rfl
private lemma vec5_4 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 4 = a4 := rfl

private lemma clm_pi5_ext
    {f0' f1' f2' f3' f4' : ErratumThm62M →L[ℝ] ℂ}
    {v : ErratumThm62M} {rhs : ErratumThm62Amb}
    (h0 : f0' v = rhs.ofLp 0) (h1 : f1' v = rhs.ofLp 1) (h2 : f2' v = rhs.ofLp 2)
    (h3 : f3' v = rhs.ofLp 3) (h4 : f4' v = rhs.ofLp 4) :
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![f0', f1', f2', f3', f4'])) v = rhs :=
  amb5_ext h0 h1 h2 h3 h4

private lemma erratumThm62_smul_I_toLp (a0 a1 a2 a3 a4 : ℂ) :
    Complex.I • (WithLp.toLp 2 ![a0, a1, a2, a3, a4] : ErratumThm62Amb) =
      WithLp.toLp 2 ![Complex.I * a0, Complex.I * a1, Complex.I * a2,
        Complex.I * a3, Complex.I * a4] := by
  apply PiLp.ext; intro k; fin_cases k <;> rfl

private lemma erratumThm62Embedding_contDiff : ContDiff ℝ ∞ erratumThm62Embedding := by
  have hu : ContDiff ℝ ∞ (fun p : ErratumThm62M ↦ p.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : ErratumThm62M ↦ p.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      contDiff_fst
  have hx : ContDiff ℝ ∞ (fun p : ErratumThm62M ↦ p.2.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff (n := ∞)).comp
      (contDiff_fst.comp contDiff_snd)
  have hz₁ : ContDiff ℝ ∞ (fun p : ErratumThm62M ↦ p.2.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      (contDiff_snd.comp contDiff_snd)
  have hz₂ : ContDiff ℝ ∞ (fun p : ErratumThm62M ↦ p.2.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      (contDiff_snd.comp contDiff_snd)
  have hmkC {f g : ErratumThm62M → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p ↦ (⟨f p, g p⟩ : ℂ)) := by
    have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
        fun p ↦ Complex.ofRealCLM (f p) + Complex.ofRealCLM (g p) * Complex.I :=
      funext fun p ↦ Complex.mk_eq_add_mul_I (f p) (g p)
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp hf).add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k
  · exact hmkC (hu.mul hx.cos) (hv.mul hx.cos)
  · exact hmkC (hu.mul hx.sin) (hv.mul hx.sin)
  · exact hmkC hx contDiff_const
  · exact hmkC hz₁ (contDiff_const.mul hz₂)
  · exact hmkC (contDiff_const.mul hz₂) contDiff_const

private abbrev erratumThm62ToDom {q : ErratumThm62M} (ξ : TangentSpace erratumThm62I q) :
    ErratumThm62M :=
  (ξ.1, (ξ.2.1, ξ.2.2))

/-- Smoothness (`C^∞`) of `erratumThm62Embedding`. -/
theorem erratumThm62_contMDiff :
    ContMDiff erratumThm62I erratumThm62AmbI ∞ erratumThm62Embedding :=
  erratumThm62Embedding_contDiff.contMDiff.comp <|
    contMDiff_fst.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))

private lemma erratumThm62Embedding_fderiv_apply (q w : ErratumThm62M) :
    fderiv ℝ erratumThm62Embedding q w =
      (w.1 0) • erratumThm62RawU q + (w.1 1) • erratumThm62RawV q +
        (w.2.1 0) • erratumThm62RawX q + (w.2.2 0) • erratumThm62RawZ1 +
        (w.2.2 1) • erratumThm62RawZ2 := by
  obtain ⟨hu, hv, hx, hz₁, hz₂⟩ := erratumThm62_proj_hasFDerivAt q
  have hf : HasFDerivAt erratumThm62Embedding _ q := hasFDerivAt_pi5
    (hasFDerivAt_mkC61 (hu.mul hx.cos) (hv.mul hx.cos))
    (hasFDerivAt_mkC61 (hu.mul hx.sin) (hv.mul hx.sin))
    (hasFDerivAt_mkC61 hx (hasFDerivAt_const (0 : ℝ) q))
    (hasFDerivAt_mkC61 hz₁ (hz₂.const_mul (Real.sqrt 2)⁻¹))
    (hasFDerivAt_mkC61 (hz₂.const_mul (Real.sqrt 2)⁻¹) (hasFDerivAt_const (0 : ℝ) q))
  rw [hf.fderiv]
  dsimp only [erratumThm62RawU, erratumThm62RawV, erratumThm62RawX,
    erratumThm62RawZ1, erratumThm62RawZ2]
  rw [erratumThm62_smul_I_toLp]
  refine clm_pi5_ext ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, clmPair61_apply, add_apply,
      smul_apply, zero_apply, erratumThm62_dU_apply, erratumThm62_dV_apply,
      erratumThm62_dX_apply, erratumThm62_dZ1_apply, erratumThm62_dZ2_apply, smul_eq_mul]
    first
      | (rw [vec5_0]; repeat rw [vec5_0])
      | (rw [vec5_1]; repeat rw [vec5_1])
      | (rw [vec5_2]; repeat rw [vec5_2])
      | (rw [vec5_3]; repeat rw [vec5_3])
      | (rw [vec5_4]; repeat rw [vec5_4])
    apply Complex.ext <;>
      (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im]; ring)

private lemma erratumThm62_hasMFDerivAt_id (q : ErratumThm62M) :
    HasMFDerivAt erratumThm62I 𝓘(ℝ, ErratumThm62M) id q
      (ContinuousLinearMap.id ℝ ErratumThm62M) := by
  have hsnd := hasMFDerivAt_snd (I := erratumThm62BaseI)
    (I' := erratumThm62Fiber1I.prod erratumThm62Fiber2I) q
  have h := (hasMFDerivAt_fst (I := erratumThm62BaseI)
      (I' := erratumThm62Fiber1I.prod erratumThm62Fiber2I) q).prodMk
    (((hasMFDerivAt_fst (I := erratumThm62Fiber1I) (I' := erratumThm62Fiber2I) q.2).comp q
        hsnd).prodMk
      ((hasMFDerivAt_snd (I := erratumThm62Fiber1I) (I' := erratumThm62Fiber2I) q.2).comp q
        hsnd))
  have hclm : ∀ (f' : TangentSpace erratumThm62I q →L[ℝ]
      TangentSpace 𝓘(ℝ, ErratumThm62M) q),
      HasMFDerivAt erratumThm62I 𝓘(ℝ, ErratumThm62M) id q f' → (∀ v, f' v = v) →
      HasMFDerivAt erratumThm62I 𝓘(ℝ, ErratumThm62M) id q
        (ContinuousLinearMap.id ℝ ErratumThm62M) := fun f' hf' heq ↦
    (ContinuousLinearMap.ext heq : f' = ContinuousLinearMap.id ℝ ErratumThm62M) ▸ hf'
  exact hclm _ h fun _ ↦ rfl

private lemma erratumThm62_fromTangentSpace_mfderiv (q : ErratumThm62M)
    (ξ : TangentSpace erratumThm62I q) :
    NormedSpace.fromTangentSpace (erratumThm62Embedding q)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q ξ) =
      (ξ.1 0) • erratumThm62RawU q + (ξ.1 1) • erratumThm62RawV q +
        (ξ.2.1 0) • erratumThm62RawX q + (ξ.2.2 0) • erratumThm62RawZ1 +
        (ξ.2.2 1) • erratumThm62RawZ2 := by
  have hraw : DifferentiableAt ℝ erratumThm62Embedding q :=
    erratumThm62Embedding_contDiff.differentiable (by simp) _
  have htot := hraw.mdifferentiableAt.hasMFDerivAt.comp q (erratumThm62_hasMFDerivAt_id q)
  change NormedSpace.fromTangentSpace (erratumThm62Embedding q)
      (mfderiv erratumThm62I erratumThm62AmbI (erratumThm62Embedding ∘ id) q ξ) = _
  rw [htot.mfderiv]
  change NormedSpace.fromTangentSpace (erratumThm62Embedding q)
      (mfderiv 𝓘(ℝ, ErratumThm62M) erratumThm62AmbI erratumThm62Embedding q
        (erratumThm62ToDom ξ)) = _
  rw [mfderiv_eq_fderiv]
  exact erratumThm62Embedding_fderiv_apply q (erratumThm62ToDom ξ)

end DomainAndMap

section FrameInnerProducts

private lemma erratumThm62_inner_amb (a b : ErratumThm62Amb) :
    inner ℝ a b = ∑ k : Fin 5, ((a k).re * (b k).re + (a k).im * (b k).im) := by
  simp [PiLp.inner_apply, Complex.inner, mul_comm]

private lemma erratumThm62_inner_toLp (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℂ) :
    inner ℝ (WithLp.toLp 2 ![a0, a1, a2, a3, a4] : ErratumThm62Amb)
        (WithLp.toLp 2 ![b0, b1, b2, b3, b4] : ErratumThm62Amb) =
      (a0.re * b0.re + a0.im * b0.im) + (a1.re * b1.re + a1.im * b1.im) +
      (a2.re * b2.re + a2.im * b2.im) + (a3.re * b3.re + a3.im * b3.im) +
      (a4.re * b4.re + a4.im * b4.im) := by
  rw [erratumThm62_inner_amb, Fin.sum_univ_five]; rfl

private lemma erratumThm62Raw_frame_inner (q : ErratumThm62M) :
    inner ℝ (erratumThm62RawU q) (erratumThm62RawU q) = 1 ∧
    inner ℝ (erratumThm62RawV q) (erratumThm62RawV q) = 1 ∧
    inner ℝ (erratumThm62RawX q) (erratumThm62RawX q) = 1 + q.1 0 ^ 2 + q.1 1 ^ 2 ∧
    inner ℝ erratumThm62RawZ1 erratumThm62RawZ1 = 1 ∧
    inner ℝ erratumThm62RawZ2 erratumThm62RawZ2 = 1 ∧
    inner ℝ (erratumThm62RawU q) (erratumThm62RawV q) = 0 ∧
    inner ℝ (erratumThm62RawU q) (erratumThm62RawX q) = 0 ∧
    inner ℝ (erratumThm62RawU q) erratumThm62RawZ1 = 0 ∧
    inner ℝ (erratumThm62RawU q) erratumThm62RawZ2 = 0 ∧
    inner ℝ (erratumThm62RawV q) (erratumThm62RawX q) = 0 ∧
    inner ℝ (erratumThm62RawV q) erratumThm62RawZ1 = 0 ∧
    inner ℝ (erratumThm62RawV q) erratumThm62RawZ2 = 0 ∧
    inner ℝ (erratumThm62RawX q) erratumThm62RawZ1 = 0 ∧
    inner ℝ (erratumThm62RawX q) erratumThm62RawZ2 = 0 ∧
    inner ℝ erratumThm62RawZ1 erratumThm62RawZ2 = 0 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [erratumThm62RawV, erratumThm62RawU, erratumThm62RawX,
      erratumThm62RawZ1, erratumThm62RawZ2]
    try rw [erratumThm62_smul_I_toLp]
    rw [erratumThm62_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    first | done |
      ((try rw [hinv2]); (try rw [Real.cos_sq' (q.2.1.ofLp 0)]); ring)

private lemma erratumThm62Raw_J_frame_inner (q : ErratumThm62M) :
    inner ℝ (Complex.I • erratumThm62RawX q) (erratumThm62RawU q) = 0 ∧
    inner ℝ (Complex.I • erratumThm62RawX q) (erratumThm62RawV q) = 0 ∧
    inner ℝ (Complex.I • erratumThm62RawX q) (erratumThm62RawX q) = 0 ∧
    inner ℝ (Complex.I • erratumThm62RawX q) erratumThm62RawZ1 = 0 ∧
    inner ℝ (Complex.I • erratumThm62RawX q) erratumThm62RawZ2 = 0 ∧
    inner ℝ (Complex.I • erratumThm62RawZ1) erratumThm62RawZ1 = 0 ∧
    inner ℝ (Complex.I • erratumThm62RawZ1) erratumThm62RawZ2 = (Real.sqrt 2)⁻¹ ∧
    inner ℝ (Complex.I • erratumThm62RawZ2) erratumThm62RawZ1 = -(Real.sqrt 2)⁻¹ ∧
    inner ℝ (Complex.I • erratumThm62RawZ2) erratumThm62RawZ2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [erratumThm62RawV, erratumThm62RawU, erratumThm62RawX,
      erratumThm62RawZ1, erratumThm62RawZ2]
    rw [erratumThm62_smul_I_toLp]
    try rw [erratumThm62_smul_I_toLp]
    rw [erratumThm62_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring

end FrameInnerProducts

section BiwarpedStructure

/-- Warping function `f₁(u, v) = √(1 + u² + v²)` on `ErratumThm62Base`. -/
@[expose] def erratumThm62_f₁ (p : ErratumThm62Base) : ℝ :=
  Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2)

/-- Strict positivity `0 < f₁(u, v)`. -/
theorem erratumThm62_f₁_pos (p : ErratumThm62Base) : 0 < erratumThm62_f₁ p := by
  apply Real.sqrt_pos.mpr; linarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- Smoothness `ContMDiff ∞` of `f₁(u, v) = √(1 + u² + v²)`. -/
theorem erratumThm62_f₁_contMDiff : ContMDiff erratumThm62BaseI 𝓘(ℝ) ∞ erratumThm62_f₁ := by
  have h0 : ContDiff ℝ ∞ (fun y : ErratumThm62Base ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : ErratumThm62Base ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  intro p
  have hne : 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  exact ((((contDiffAt_const (c := (1 : ℝ))).add (h0.contDiffAt.pow 2)).add
    (h1.contDiffAt.pow 2)).sqrt hne).contMDiffAt

/-- Local biwarped product `RiemannianBundle` on `ErratumThm62M` with `f₁(u, v) = √(1 + u² + v²)`
and `f₂ = 1`. -/
@[instance_reducible] def erratumThm62RiemannianBundle :
    RiemannianBundle (fun q : ErratumThm62M ↦ TangentSpace erratumThm62I q) :=
  ⟨biwarpedProdRiemannianMetric (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
    (I₂ := erratumThm62Fiber2I) RiemannianBundle.g
    erratumThm62_f₁ (fun _ ↦ (1 : ℝ))
    (fun p ↦ (erratumThm62_f₁_pos p).ne') (fun _ ↦ one_ne_zero)
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `ErratumThm62M` carries the biwarped product metric `M_T ×_{f₁} M_⊥ ×₁ M_θ`. -/
theorem erratumThm62_isBiwarpedProduct :
    let _ := erratumThm62RiemannianBundle
    IsBiwarpedProduct erratumThm62BaseI erratumThm62Fiber1I erratumThm62Fiber2I
      ErratumThm62Base ErratumThm62Fiber1 ErratumThm62Fiber2
      erratumThm62_f₁ (fun _ ↦ (1 : ℝ)) := by
  let _ := erratumThm62RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]; rfl

/-- Smoothness (`C^∞`) of `erratumThm62RiemannianBundle`. -/
theorem erratumThm62RiemannianBundle_isContMDiff :
    let _ := erratumThm62RiemannianBundle
    IsContMDiffRiemannianBundle erratumThm62I ∞
      (ErratumThm62Base × (ErratumThm62Fiber1 × ErratumThm62Fiber2))
      (fun q : ErratumThm62M ↦ TangentSpace erratumThm62I q) :=
  let _ := erratumThm62RiemannianBundle
  erratumThm62_isBiwarpedProduct.isContMDiffRiemannianBundle
    erratumThm62_f₁_contMDiff (fun p ↦ (erratumThm62_f₁_pos p).ne')
    contMDiff_const (fun _ ↦ one_ne_zero)

/-- The biwarped product on `ErratumThm62M` is non-trivial (`df₁ ≠ 0`). -/
theorem erratumThm62_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := erratumThm62BaseI) erratumThm62_f₁ (fun _ ↦ (1 : ℝ)) := by
  intro htriv
  let p : ErratumThm62Base := WithLp.toLp 2 ![1, 0]
  let e₀ : TangentSpace erratumThm62BaseI p := WithLp.toLp 2 ![1, 0]
  have h1 := (htriv p e₀).1
  have hc0 : HasFDerivAt (fun y : ErratumThm62Base ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : ErratumThm62Base ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : ErratumThm62Base ↦ 1 + y 0 ^ 2 + y 1 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (((hasFDerivAt_const (1 : ℝ) p).add (hc0.pow 2)).add (hc1.pow 2)).congr_fderiv
      (by ext v; simp [two_mul])
  have hp_val : 1 + p 0 ^ 2 + p 1 ^ 2 = 2 := by simp [p]; norm_num
  have hsqrt := hsq.sqrt (by rw [hp_val]; norm_num)
  have hval : mvfderiv erratumThm62BaseI erratumThm62_f₁ p e₀ =
      (1 / (2 * Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2))) * (2 * p 0) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun y : ErratumThm62Base ↦ Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2)) p e₀ = _
    rw [hsqrt.fderiv]
    simp [e₀, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, hp_val, show p 0 = 1 from rfl] at h1
  have hpos : (0 : ℝ) < (1 / (2 * Real.sqrt 2)) * (2 * 1) := by positivity
  linarith

private lemma erratumThm62_tripleTangentEquiv_apply (q : ErratumThm62M)
    (ξ : TangentSpace erratumThm62I q) : tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

/-- `erratumThm62Embedding` is a `C²` isometric immersion of `M_T ×_{f₁} M_⊥ ×₁ M_θ` into `ℂ⁵`. -/
theorem erratumThm62_isIsometricImmersion :
    let _ := erratumThm62RiemannianBundle
    IsIsometricImmersion erratumThm62I erratumThm62AmbI 2 erratumThm62Embedding := by
  let _ := erratumThm62RiemannianBundle
  have hiso : ∀ (q : ErratumThm62M) (ξ η : TangentSpace erratumThm62I q),
      inner ℝ (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q ξ)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    obtain ⟨hUU, hVV, hXX, h11, h22, hUV, hUX, hU1, hU2, hVX, hV1, hV2, hX1, hX2, h12⟩ :=
      erratumThm62Raw_frame_inner q
    have hs {a b : ErratumThm62Amb} (h : inner ℝ a b = 0) : inner ℝ b a = 0 :=
      (real_inner_comm a b).trans h
    have hlin : ∀ (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
        inner ℝ (a₁ • erratumThm62RawU q + a₂ • erratumThm62RawV q + a₃ • erratumThm62RawX q +
            a₄ • erratumThm62RawZ1 + a₅ • erratumThm62RawZ2)
          (b₁ • erratumThm62RawU q + b₂ • erratumThm62RawV q + b₃ • erratumThm62RawX q +
            b₄ • erratumThm62RawZ1 + b₅ • erratumThm62RawZ2) =
          (a₁ * b₁ + a₂ * b₂) + (1 + q.1 0 ^ 2 + q.1 1 ^ 2) * (a₃ * b₃) +
            (a₄ * b₄ + a₅ * b₅) := by
      intro a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hUU, hVV, hXX, h11, h22, hUV, hUX, hU1, hU2, hVX, hV1, hV2, hX1, hX2,
        h12, hs hUV, hs hUX, hs hU1, hs hU2, hs hVX, hs hV1, hs hV2, hs hX1, hs hX2, hs h12]
      ring
    change inner ℝ (NormedSpace.fromTangentSpace (erratumThm62Embedding q)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q ξ))
      (NormedSpace.fromTangentSpace (erratumThm62Embedding q)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q η)) = inner ℝ ξ η
    rw [erratumThm62_fromTangentSpace_mfderiv q ξ, erratumThm62_fromTangentSpace_mfderiv q η,
      hlin, erratumThm62_isBiwarpedProduct.inner_eq, erratumThm62_tripleTangentEquiv_apply,
      erratumThm62_tripleTangentEquiv_apply]
    have hf1_sq : erratumThm62_f₁ q.1 ^ 2 = 1 + q.1 0 ^ 2 + q.1 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h0 : inner ℝ ξ.1 η.1 = ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h1 : inner ℝ ξ.2.1 η.2.1 = ξ.2.1 0 * η.2.1 0 := by
      simp [PiLp.inner_apply, mul_comm]
    have h2 : inner ℝ ξ.2.2 η.2.2 = ξ.2.2 0 * η.2.2 0 + ξ.2.2 1 * η.2.2 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    change _ = inner ℝ ξ.1 η.1 + erratumThm62_f₁ q.1 ^ 2 * inner ℝ ξ.2.1 η.2.1 +
      1 ^ 2 * inner ℝ ξ.2.2 η.2.2
    rw [h0, h1, h2, hf1_sq]; ring
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨erratumThm62_contMDiff.of_le (by simp), hiso⟩

private lemma erratumThm62_mem_base (q : ErratumThm62M)
    (u : TangentSpace erratumThm62BaseI q.1) :
    ((u, ((0 : TangentSpace erratumThm62Fiber1I q.2.1),
        (0 : TangentSpace erratumThm62Fiber2I q.2.2))) : TangentSpace erratumThm62I q) ∈
      baseDistribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I) q :=
  ⟨congrArg (fun t ↦ t.2.1) (erratumThm62_tripleTangentEquiv_apply q _),
   congrArg (fun t ↦ t.2.2) (erratumThm62_tripleTangentEquiv_apply q _)⟩

private lemma erratumThm62_mem_fiber1 (q : ErratumThm62M)
    (x : TangentSpace erratumThm62Fiber1I q.2.1) :
    (((0 : TangentSpace erratumThm62BaseI q.1),
      (x, (0 : TangentSpace erratumThm62Fiber2I q.2.2))) : TangentSpace erratumThm62I q) ∈
      fiber₁Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I) q :=
  ⟨congrArg (fun t ↦ t.1) (erratumThm62_tripleTangentEquiv_apply q _),
   congrArg (fun t ↦ t.2.2) (erratumThm62_tripleTangentEquiv_apply q _)⟩

private lemma erratumThm62_mem_fiber2 (q : ErratumThm62M)
    (z : TangentSpace erratumThm62Fiber2I q.2.2) :
    (((0 : TangentSpace erratumThm62BaseI q.1),
      ((0 : TangentSpace erratumThm62Fiber1I q.2.1), z)) : TangentSpace erratumThm62I q) ∈
      fiber₂Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I) q :=
  ⟨congrArg (fun t ↦ t.1) (erratumThm62_tripleTangentEquiv_apply q _),
   congrArg (fun t ↦ t.2.1) (erratumThm62_tripleTangentEquiv_apply q _)⟩

private lemma erratumThm62_slantTanOp_fiber2 (q : ErratumThm62M) (a b : ℝ) :
    let _ := erratumThm62RiemannianBundle
    slantTanOp erratumThm62I erratumThm62AmbI erratumThm62_isIsometricImmersion erratumThm62J q
      ((0 : TangentSpace erratumThm62BaseI q.1),
        ((0 : TangentSpace erratumThm62Fiber1I q.2.1),
          (WithLp.toLp 2 ![a, b] : TangentSpace erratumThm62Fiber2I q.2.2))) =
    ((0 : TangentSpace erratumThm62BaseI q.1),
      ((0 : TangentSpace erratumThm62Fiber1I q.2.1),
        (WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹ * b, (Real.sqrt 2)⁻¹ * a] :
          TangentSpace erratumThm62Fiber2I q.2.2))) := by
  intro _
  let v : TangentSpace erratumThm62I q :=
    ((0 : TangentSpace erratumThm62BaseI q.1), ((0 : TangentSpace erratumThm62Fiber1I q.2.1),
      (WithLp.toLp 2 ![a, b] : TangentSpace erratumThm62Fiber2I q.2.2)))
  let Tv : TangentSpace erratumThm62I q :=
    ((0 : TangentSpace erratumThm62BaseI q.1), ((0 : TangentSpace erratumThm62Fiber1I q.2.1),
      (WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹ * b, (Real.sqrt 2)⁻¹ * a] :
        TangentSpace erratumThm62Fiber2I q.2.2)))
  change slantTanOp erratumThm62I erratumThm62AmbI erratumThm62_isIsometricImmersion
    erratumThm62J q v = Tv
  apply ext_inner_right ℝ; intro η
  have hlhs : inner ℝ
      (slantTanOp erratumThm62I erratumThm62AmbI erratumThm62_isIsometricImmersion
        erratumThm62J q v) η =
      (Real.sqrt 2)⁻¹ * (a * η.2.2 1 - b * η.2.2 0) := by
    have hsum := mfderiv_slantTanOp_add_slantNormOp erratumThm62I erratumThm62AmbI
      erratumThm62_isIsometricImmersion erratumThm62J q v
    have horth := inner_slantNormOp_mfderiv_eq_zero erratumThm62I erratumThm62AmbI
      erratumThm62_isIsometricImmersion erratumThm62J q v η
    obtain ⟨_, _, _, _, _, h11, h12, h21, h22⟩ := erratumThm62Raw_J_frame_inner q
    have hU : ∀ c : ErratumThm62Amb,
        c ∈ ({erratumThm62RawU q, erratumThm62RawV q, erratumThm62RawX q} : Set _) →
        inner ℝ (Complex.I • erratumThm62RawZ1) c = 0 ∧
          inner ℝ (Complex.I • erratumThm62RawZ2) c = 0 := by
      intro c hc
      rcases hc with rfl | rfl | rfl <;> constructor <;>
      · dsimp only [erratumThm62RawU, erratumThm62RawV, erratumThm62RawX,
          erratumThm62RawZ1, erratumThm62RawZ2]
        rw [erratumThm62_smul_I_toLp]
        try rw [erratumThm62_smul_I_toLp]
        rw [erratumThm62_inner_toLp]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.zero_re, Complex.zero_im]
        ring
    have h1U := (hU _ (Set.mem_insert _ _)).1
    have h2U := (hU _ (Set.mem_insert _ _)).2
    have h1V := (hU _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).1
    have h2V := (hU _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2
    have h1X := (hU _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))).1
    have h2X := (hU _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))).2
    rw [← erratumThm62_isIsometricImmersion.inner_mfderiv q, eq_sub_of_add_eq hsum,
      inner_sub_left, horth, sub_zero]
    change inner ℝ (NormedSpace.fromTangentSpace (erratumThm62Embedding q)
        (erratumThm62J (erratumThm62Embedding q)
          (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q v)))
      (NormedSpace.fromTangentSpace (erratumThm62Embedding q)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q η)) = _
    rw [erratumThm62J_apply, erratumThm62_fromTangentSpace_mfderiv q v,
      erratumThm62_fromTangentSpace_mfderiv q η]
    have hv0 : v.1 0 = 0 := rfl; have hv1 : v.1 1 = 0 := rfl
    have hvx : v.2.1 0 = 0 := rfl; have hvz1 : v.2.2 0 = a := rfl; have hvz2 : v.2.2 1 = b := rfl
    rw [hv0, hv1, hvx, hvz1, hvz2]
    simp only [zero_smul, zero_add, smul_add]
    rw [smul_comm Complex.I, smul_comm Complex.I]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h1U, h1V, h1X, h11, h12, h2U, h2V, h2X, h21, h22]
    ring
  have hrhs : inner ℝ Tv η = (Real.sqrt 2)⁻¹ * (a * η.2.2 1 - b * η.2.2 0) := by
    rw [erratumThm62_isBiwarpedProduct.inner_eq, erratumThm62_tripleTangentEquiv_apply,
      erratumThm62_tripleTangentEquiv_apply]
    have h2 : inner ℝ Tv.2.2 η.2.2 =
        -(Real.sqrt 2)⁻¹ * b * η.2.2 0 + (Real.sqrt 2)⁻¹ * a * η.2.2 1 := by
      simp [Tv, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    change inner ℝ (0 : ErratumThm62Base) η.1 +
        erratumThm62_f₁ q.1 ^ 2 * inner ℝ (0 : ErratumThm62Fiber1) η.2.1 +
      1 ^ 2 * inner ℝ Tv.2.2 η.2.2 = _
    rw [inner_zero_left, inner_zero_left, mul_zero, add_zero, zero_add, one_pow, one_mul, h2]
    ring
  exact hlhs.trans hrhs.symm

/-- Generalized `J`-induced submanifold structure of order 1 on `ErratumThm62M → ℂ⁵`, with
constant slant angle `π / 4`. -/
@[expose] def erratumThm62_generalizedJInduced :
    let _ := erratumThm62RiemannianBundle
    GeneralizedJInducedOrderOne erratumThm62_isIsometricImmersion erratumThm62J :=
  let _ := erratumThm62RiemannianBundle
  { distT := baseDistribution
    distPerp := fiber₁Distribution
    distTheta := fiber₂Distribution
    slantAngle := fun _ ↦ Real.pi / 4
    distT_holomorphic := by
      rw [isHolomorphicDist_iff]
      intro q ξ ⟨hξ1, hξ2⟩
      simp only [erratumThm62_tripleTangentEquiv_apply] at hξ1 hξ2
      have hξ1' : ξ.2.1 = 0 := hξ1
      have hξ2' : ξ.2.2 = 0 := hξ2
      let η : TangentSpace erratumThm62I q := (WithLp.toLp 2 ![-ξ.1 1, ξ.1 0], (0, 0))
      refine ⟨η, erratumThm62_mem_base q _, ?_⟩
      apply (NormedSpace.fromTangentSpace (erratumThm62Embedding q)).injective
      rw [erratumThm62J_apply, erratumThm62_fromTangentSpace_mfderiv q ξ,
        erratumThm62_fromTangentSpace_mfderiv q η, hξ1', hξ2']
      have hη1 : η.2.1 = 0 := rfl; have hη2 : η.2.2 = 0 := rfl
      have hη00 : η.1 0 = -ξ.1 1 := rfl; have hη01 : η.1 1 = ξ.1 0 := rfl
      rw [hη1, hη2, hη00, hη01]
      have hIU : Complex.I • erratumThm62RawU q = erratumThm62RawV q := rfl
      have hIV : Complex.I • erratumThm62RawV q = -erratumThm62RawU q := by
        rw [erratumThm62RawV, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [PiLp.zero_apply, zero_smul, add_zero]
      rw [smul_add, smul_comm Complex.I, smul_comm Complex.I, hIU, hIV]; module
    distPerp_totallyReal := by
      rw [isTotallyRealDist_iff]
      intro q ξ ⟨hξ0, hξ2⟩
      simp only [erratumThm62_tripleTangentEquiv_apply] at hξ0 hξ2
      have hξ0' : ξ.1 = 0 := hξ0
      have hξ2' : ξ.2.2 = 0 := hξ2
      rw [mem_normalSpace_iff]; intro η
      change inner ℝ (NormedSpace.fromTangentSpace (erratumThm62Embedding q)
          (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q η))
        (NormedSpace.fromTangentSpace (erratumThm62Embedding q)
          (erratumThm62J (erratumThm62Embedding q)
            (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q ξ))) = 0
      rw [erratumThm62J_apply, erratumThm62_fromTangentSpace_mfderiv q η,
        erratumThm62_fromTangentSpace_mfderiv q ξ, hξ0', hξ2']
      obtain ⟨hXU, hXV, hXX, hX1, hX2, _⟩ := erratumThm62Raw_J_frame_inner q
      simp only [PiLp.zero_apply, zero_smul, zero_add, add_zero]
      rw [smul_comm Complex.I, real_inner_comm]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hXU, hXV, hXX, hX1, hX2, mul_zero, add_zero]
    distTheta_pointwiseSlant := by
      rw [isPointwiseSlantDist_iff]
      intro q ξ ⟨hξ0, hξ1⟩
      simp only [erratumThm62_tripleTangentEquiv_apply] at hξ0 hξ1
      have hξ_eq : ξ =
          ((0 : TangentSpace erratumThm62BaseI q.1),
            ((0 : TangentSpace erratumThm62Fiber1I q.2.1),
              (WithLp.toLp 2 ![ξ.2.2 0, ξ.2.2 1] : TangentSpace erratumThm62Fiber2I q.2.2))) :=
        Prod.ext hξ0 (Prod.ext hξ1 (PiLp.ext fun i ↦ by fin_cases i <;> rfl))
      have hT1 := (congrArg (slantTanOp erratumThm62I erratumThm62AmbI
        erratumThm62_isIsometricImmersion erratumThm62J q) hξ_eq).trans
        (erratumThm62_slantTanOp_fiber2 q (ξ.2.2 0) (ξ.2.2 1))
      have hT2 := (congrArg (slantTanOp erratumThm62I erratumThm62AmbI
        erratumThm62_isIsometricImmersion erratumThm62J q) hT1).trans
        (erratumThm62_slantTanOp_fiber2 q _ _)
      have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
        rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hT2, hcos_sq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : ErratumThm62Base) = -(1 / 2 : ℝ) • (ξ.1 : ErratumThm62Base)
        rw [hξ0]; exact (smul_zero _).symm
      · change (0 : ErratumThm62Fiber1) = -(1 / 2 : ℝ) • (ξ.2.1 : ErratumThm62Fiber1)
        rw [hξ1]; exact (smul_zero _).symm
      · apply PiLp.ext; intro i; fin_cases i
        · change -(Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * ξ.2.2 0) = -(1 / 2 : ℝ) * ξ.2.2 0
          linear_combination -(ξ.2.2 0) * hinv2
        · change (Real.sqrt 2)⁻¹ * (-(Real.sqrt 2)⁻¹ * ξ.2.2 1) = -(1 / 2 : ℝ) * ξ.2.2 1
          linear_combination -(ξ.2.2 1) * hinv2
    orthogonal_T_perp := fun _ _ _ hu hv ↦
      erratumThm62_isBiwarpedProduct.inner_eq_zero_of_base_fiber₁ hu hv
    orthogonal_T_theta := fun _ _ _ hu hv ↦
      erratumThm62_isBiwarpedProduct.inner_eq_zero_of_base_fiber₂ hu hv
    orthogonal_perp_theta := fun _ _ _ hu hv ↦
      erratumThm62_isBiwarpedProduct.inner_eq_zero_of_fiber₁_fiber₂ hu hv
    sup_eq_top := by
      intro q; ext ξ; simp only [Submodule.mem_sup, Submodule.mem_top]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨(ξ.1, (0, 0)) + (0, (ξ.2.1, 0)),
        ⟨_, erratumThm62_mem_base q _, _, erratumThm62_mem_fiber1 q _, rfl⟩,
        (0, (0, ξ.2.2)), erratumThm62_mem_fiber2 q _,
        Prod.ext (by change ξ.1 + 0 + 0 = ξ.1; simp) (Prod.ext
          (by change 0 + ξ.2.1 + 0 = ξ.2.1; simp) (by change 0 + 0 + ξ.2.2 = ξ.2.2; simp))⟩⟩ }

/-- `erratumThm62_generalizedJInduced` is proper (`𝒟^T ≠ {0}`, `𝒟^⊥ ≠ {0}`,
`θ = π / 4 ∈ (0, π / 2)`). -/
theorem erratumThm62_isProper :
    let _ := erratumThm62RiemannianBundle
    GeneralizedJInducedOrderOne.IsProper erratumThm62_generalizedJInduced := by
  let _ := erratumThm62RiemannianBundle
  refine ⟨⟨0, fun hbot ↦ ?_⟩, ⟨0, fun hbot ↦ ?_⟩, fun _ ↦ ?_⟩
  · let v₀ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (WithLp.toLp 2 ![1, 0], (0, 0))
    have hv₀ : v₀ = 0 := (Submodule.mem_bot ℝ).mp
      (by rw [← hbot]; exact erratumThm62_mem_base 0 (WithLp.toLp 2 ![1, 0]))
    have h0 : (1 : ℝ) = 0 := congrArg (fun t : TangentSpace erratumThm62I 0 ↦ t.1 0) hv₀
    norm_num at h0
  · let w₀ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (0, (WithLp.toLp 2 ![1], 0))
    have hw₀ : w₀ = 0 := (Submodule.mem_bot ℝ).mp
      (by rw [← hbot]; exact erratumThm62_mem_fiber1 0 (WithLp.toLp 2 ![1]))
    have h0 : (1 : ℝ) = 0 := congrArg (fun t : TangentSpace erratumThm62I 0 ↦ t.2.1 0) hw₀
    norm_num at h0
  · change 0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩

end BiwarpedStructure

section SecondFundamentalFormAndCounterexample

private lemma erratumThm62_extend_eq_const (q₀ : ErratumThm62M)
    (w : TangentSpace erratumThm62I q₀) :
    FiberBundle.extend ErratumThm62M w = fun _ ↦ w := by
  funext q
  have htriv : trivializationAt ErratumThm62M (TangentSpace erratumThm62I) q₀
      ⟨q, (w : TangentSpace erratumThm62I q)⟩ = (q, w) := by
    rw [TangentBundle.trivializationAt_apply]
    have hext : extChartAt erratumThm62I q₀ ∘ (extChartAt erratumThm62I q).symm = id :=
      funext fun _ ↦ Prod.ext rfl (Prod.ext rfl rfl)
    have hfderiv :
        fderivWithin ℝ (extChartAt erratumThm62I q₀ ∘ (extChartAt erratumThm62I q).symm)
          (Set.range erratumThm62I) (extChartAt erratumThm62I q q) =
          ContinuousLinearMap.id ℝ ErratumThm62M := by
      have hrange : Set.range erratumThm62I = Set.univ := by simp
      rw [hrange, fderivWithin_univ, hext, fderiv_id]
    dsimp only [TotalSpace.proj]; erw [hfderiv]; rfl
  rw [congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
    (I := erratumThm62I) (x := q₀) w) q]
  have hq : q ∈ (trivializationAt ErratumThm62M (TangentSpace erratumThm62I) q₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact ⟨trivial, ⟨trivial, trivial⟩⟩
  have hs := (trivializationAt ErratumThm62M
    (TangentSpace erratumThm62I) q₀).symm_apply_apply_mk hq (w : TangentSpace erratumThm62I q)
  rw [htriv] at hs; exact hs

private lemma erratumThm62_mem_base_coords {q : ErratumThm62M}
    {u : TangentSpace erratumThm62I q}
    (hu : u ∈ baseDistribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
      (I₂ := erratumThm62Fiber2I) q) :
    (erratumThm62ToDom u).2.1 0 = 0 ∧ (erratumThm62ToDom u).2.2 0 = 0 ∧
      (erratumThm62ToDom u).2.2 1 = 0 := by
  have h1 : (erratumThm62ToDom u).2.1 = 0 :=
    (congrArg (fun t ↦ t.2.1) (erratumThm62_tripleTangentEquiv_apply q u)).symm.trans hu.1
  have h2 : (erratumThm62ToDom u).2.2 = 0 :=
    (congrArg (fun t ↦ t.2.2) (erratumThm62_tripleTangentEquiv_apply q u)).symm.trans hu.2
  exact ⟨congrArg (fun t : ErratumThm62Fiber1 ↦ t 0) h1,
    congrArg (fun t : ErratumThm62Fiber2 ↦ t 0) h2,
    congrArg (fun t : ErratumThm62Fiber2 ↦ t 1) h2⟩

private lemma erratumThm62_mem_fiber1_coords {q : ErratumThm62M}
    {u : TangentSpace erratumThm62I q}
    (hu : u ∈ fiber₁Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
      (I₂ := erratumThm62Fiber2I) q) :
    (erratumThm62ToDom u).1 0 = 0 ∧ (erratumThm62ToDom u).1 1 = 0 ∧
      (erratumThm62ToDom u).2.2 0 = 0 ∧ (erratumThm62ToDom u).2.2 1 = 0 := by
  have h1 : (erratumThm62ToDom u).1 = 0 :=
    (congrArg (fun t ↦ t.1) (erratumThm62_tripleTangentEquiv_apply q u)).symm.trans hu.1
  have h2 : (erratumThm62ToDom u).2.2 = 0 :=
    (congrArg (fun t ↦ t.2.2) (erratumThm62_tripleTangentEquiv_apply q u)).symm.trans hu.2
  exact ⟨congrArg (fun t : ErratumThm62Base ↦ t 0) h1,
    congrArg (fun t : ErratumThm62Base ↦ t 1) h1,
    congrArg (fun t : ErratumThm62Fiber2 ↦ t 0) h2,
    congrArg (fun t : ErratumThm62Fiber2 ↦ t 1) h2⟩

private lemma erratumThm62_mem_fiber2_coords {q : ErratumThm62M}
    {u : TangentSpace erratumThm62I q}
    (hu : u ∈ fiber₂Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
      (I₂ := erratumThm62Fiber2I) q) :
    (erratumThm62ToDom u).1 0 = 0 ∧ (erratumThm62ToDom u).1 1 = 0 ∧
      (erratumThm62ToDom u).2.1 0 = 0 := by
  have h1 : (erratumThm62ToDom u).1 = 0 :=
    (congrArg (fun t ↦ t.1) (erratumThm62_tripleTangentEquiv_apply q u)).symm.trans hu.1
  have h2 : (erratumThm62ToDom u).2.1 = 0 :=
    (congrArg (fun t ↦ t.2.1) (erratumThm62_tripleTangentEquiv_apply q u)).symm.trans hu.2
  exact ⟨congrArg (fun t : ErratumThm62Base ↦ t 0) h1,
    congrArg (fun t : ErratumThm62Base ↦ t 1) h1,
    congrArg (fun t : ErratumThm62Fiber1 ↦ t 0) h2⟩

private lemma erratumThm62_hasDerivAt_mkC {α β : ℝ → ℝ} {α' β' : ℝ}
    (hα : HasDerivAt α α' 0) (hβ : HasDerivAt β β' 0) :
    HasDerivAt (fun t ↦ (⟨α t, β t⟩ : ℂ)) (⟨α', β'⟩ : ℂ) 0 := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hα).add (hβ.smul_const Complex.I)
  convert h1 using 1
  · funext t; exact (Complex.mk_eq_add_mul_I (α t) (β t)).trans (by simp [Complex.real_smul])
  · exact (Complex.mk_eq_add_mul_I α' β').trans (by simp [Complex.real_smul])

private lemma erratumThm62_hasDerivAt_pi5 {f0 f1 f2 f3 f4 : ℝ → ℂ} {d0 d1 d2 d3 d4 : ℂ}
    (h0 : HasDerivAt f0 d0 0) (h1 : HasDerivAt f1 d1 0) (h2 : HasDerivAt f2 d2 0)
    (h3 : HasDerivAt f3 d3 0) (h4 : HasDerivAt f4 d4 0) :
    HasDerivAt (fun t ↦ (WithLp.toLp 2 ![f0 t, f1 t, f2 t, f3 t, f4 t] : ErratumThm62Amb))
      (WithLp.toLp 2 ![d0, d1, d2, d3, d4]) 0 := by
  have hpi : HasDerivAt (fun t (k : Fin 5) ↦ ![f0 t, f1 t, f2 t, f3 t, f4 t] k)
      ![d0, d1, d2, d3, d4] 0 :=
    hasDerivAt_pi.mpr fun k ↦ by fin_cases k <;> assumption
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 hpi

private lemma erratumThm62_ambientCovDerivAlong_extend (q₀ : ErratumThm62M)
    (u w : TangentSpace erratumThm62I q₀) :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    ambientCovDerivAlong erratumThm62I erratumThm62AmbI erratumThm62Embedding
        (FiberBundle.extend ErratumThm62M w) q₀ u =
      (tangentSpaceCastModel erratumThm62AmbI (erratumThm62Embedding q₀)).symm
        (fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀
          (erratumThm62ToDom u)) := by
  intro _ _
  apply (NormedSpace.fromTangentSpace (erratumThm62Embedding q₀)).injective
  change NormedSpace.fromTangentSpace (erratumThm62Embedding q₀)
      (ambientCovDerivAlong erratumThm62I erratumThm62AmbI erratumThm62Embedding
        (FiberBundle.extend ErratumThm62M w) q₀ u) =
    fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀
      (erratumThm62ToDom u)
  let V := FiberBundle.extend ErratumThm62M w
  have hV := FiberBundle.mdifferentiableAt_extend erratumThm62I ErratumThm62M w
  have hcoord := continuousLinearMapAt_ambientCovDerivAlong (I_M := erratumThm62I)
    (I_N := erratumThm62AmbI) (erratumThm62_contMDiff.of_le (by simp) q₀) hV u
  set e_N := trivializationAt ErratumThm62Amb (TangentSpace erratumThm62AmbI)
    (erratumThm62Embedding q₀)
  set ψ : ErratumThm62M → ErratumThm62Amb :=
    ↑(extChartAt erratumThm62AmbI (erratumThm62Embedding q₀)) ∘ erratumThm62Embedding
  have hchr : christoffelMap (Module.finBasis ℝ ErratumThm62Amb)
      ((leviCivitaConnection erratumThm62AmbI ErratumThm62Amb).isCovariantDerivativeOn
        (s := e_N.baseSet))
      (erratumThm62Embedding q₀) (mvfderiv erratumThm62I ψ q₀ (V q₀))
      (mvfderiv erratumThm62I ψ q₀ u) = 0 :=
    erratumThm62Amb_christoffelMap_eq_zero (erratumThm62Embedding q₀) _ _
  have hcoord0 : e_N.continuousLinearMapAt ℝ (erratumThm62Embedding q₀)
        (ambientCovDerivAlong erratumThm62I erratumThm62AmbI erratumThm62Embedding V q₀ u) =
      mvfderiv erratumThm62I (fun y ↦ mvfderiv erratumThm62I ψ y (V y)) q₀ u :=
    hcoord.trans (by rw [hchr, add_zero])
  have heN (v : TangentSpace erratumThm62AmbI (erratumThm62Embedding q₀)) :
      e_N.continuousLinearMapAt ℝ (erratumThm62Embedding q₀) v =
        NormedSpace.fromTangentSpace (erratumThm62Embedding q₀) v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _)]
    change (mfderiv erratumThm62AmbI erratumThm62AmbI id (erratumThm62Embedding q₀)) v = _
    rw [mfderiv_id]; rfl
  have hψ : ψ = erratumThm62Embedding := rfl
  have hfun : (fun q ↦ mvfderiv erratumThm62I erratumThm62Embedding q (V q)) =
      fun q ↦ fderiv ℝ erratumThm62Embedding q (erratumThm62ToDom w) := funext fun q ↦ by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change NormedSpace.fromTangentSpace (erratumThm62Embedding q)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q (V q)) = _
    rw [show V q = w from congrFun (erratumThm62_extend_eq_const q₀ w) q]
    exact (erratumThm62_fromTangentSpace_mfderiv q w).trans
      (erratumThm62Embedding_fderiv_apply q (erratumThm62ToDom w)).symm
  have hf_diff :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀ :=
    ((erratumThm62Embedding_contDiff.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const).differentiable (by simp) _
  have hcomp := hf_diff.mdifferentiableAt.hasMFDerivAt.comp q₀ (erratumThm62_hasMFDerivAt_id q₀)
  rw [← heN, hcoord0, hψ, hfun]
  change NormedSpace.fromTangentSpace _ (mfderiv erratumThm62I erratumThm62AmbI
    ((fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) ∘ id) q₀ u) = _
  rw [hcomp.mfderiv]
  change NormedSpace.fromTangentSpace _ (mfderiv 𝓘(ℝ, ErratumThm62M) erratumThm62AmbI
    (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀ (erratumThm62ToDom u)) = _
  rw [mfderiv_eq_fderiv]; rfl

private lemma erratumThm62_sff_eq_starProjection (q₀ : ErratumThm62M)
    (u w : TangentSpace erratumThm62I q₀) :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI erratumThm62Embedding
        q₀ u w =
      (tangentRange erratumThm62I erratumThm62AmbI erratumThm62Embedding q₀)ᗮ.starProjection
        ((tangentSpaceCastModel erratumThm62AmbI (erratumThm62Embedding q₀)).symm
          (fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀
            (erratumThm62ToDom u))) := by
  intro _ _
  have hV := FiberBundle.mdifferentiableAt_extend erratumThm62I ErratumThm62M w
  have hV0 : FiberBundle.extend ErratumThm62M w q₀ = w :=
    FiberBundle.extend_apply_self ErratumThm62M w
  have hsff := manifoldSecondFundamentalForm_eq_of_section (I_M := erratumThm62I)
    (I_N := erratumThm62AmbI) (erratumThm62_contMDiff.of_le (by simp) q₀) hV u
  rw [hV0] at hsff
  rw [hsff, erratumThm62_ambientCovDerivAlong_extend q₀ u w]; rfl

private lemma erratumThm62_hasDerivAt_fderiv_line (q₀ u w : ErratumThm62M)
    {g : ErratumThm62M → ErratumThm62Amb}
    (hg : (fun y ↦ fderiv ℝ erratumThm62Embedding y w) = g) :
    HasDerivAt (fun t : ℝ ↦ g (q₀ + t • u)) (fderiv ℝ g q₀ u) 0 := by
  have hline := ((erratumThm62Embedding_contDiff.fderiv_right
    (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiff_const (c := w))).differentiable (by simp) q₀
  have hline' : DifferentiableAt ℝ g (q₀ + (0 : ℝ) • u) := by
    rw [← hg]; simpa using hline
  have hlin : HasDerivAt (fun t : ℝ ↦ q₀ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q₀
  have hc : HasDerivAt (fun t : ℝ ↦ g (q₀ + t • u)) (fderiv ℝ g (q₀ + (0 : ℝ) • u) u) 0 :=
    hline'.hasFDerivAt.comp_hasDerivAt 0 hlin
  simpa only [zero_smul, add_zero] using hc

private lemma erratumThm62_distT_sff_zero :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    IsDistGeodesic erratumThm62I erratumThm62AmbI erratumThm62Embedding
      (baseDistribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I)) := by
  intro _ _ q₀ u w hu hw
  have hderiv : fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀
      (erratumThm62ToDom u) = 0 := by
    let g : ErratumThm62M → ErratumThm62Amb :=
      fun y ↦ (w.1 0) • erratumThm62RawU y + (w.1 1) • erratumThm62RawV y
    obtain ⟨hw1, hw20, hw21⟩ := erratumThm62_mem_base_coords hw
    have hg : (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) = g :=
        funext fun y ↦ by
      rw [erratumThm62Embedding_fderiv_apply]
      change (w.1 0) • _ + (w.1 1) • _ + (erratumThm62ToDom w).2.1 0 • _ +
          (erratumThm62ToDom w).2.2 0 • _ + (erratumThm62ToDom w).2.2 1 • _ = _
      rw [hw1, hw20, hw21, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
    have hconst : (fun t : ℝ ↦ g (q₀ + t • erratumThm62ToDom u)) = fun _ ↦ g q₀ :=
        funext fun t ↦ by
      dsimp only [g, erratumThm62RawU, erratumThm62RawV]
      obtain ⟨hu1, _⟩ := erratumThm62_mem_base_coords hu
      have hxu : (q₀ + t • erratumThm62ToDom u).2.1 0 = q₀.2.1 0 := by
        change q₀.2.1 0 + t * (erratumThm62ToDom u).2.1 0 = q₀.2.1 0
        rw [hu1, mul_zero, add_zero]
      rw [hxu]
    have hd := erratumThm62_hasDerivAt_fderiv_line q₀ (erratumThm62ToDom u)
      (erratumThm62ToDom w) hg
    rw [hconst] at hd
    rw [hg]; exact hd.unique (hasDerivAt_const 0 (g q₀))
  rw [erratumThm62_sff_eq_starProjection, hderiv, map_zero, map_zero]

private lemma erratumThm62_distPerp_sff_zero :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    IsDistGeodesic erratumThm62I erratumThm62AmbI erratumThm62Embedding
      (fiber₁Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I)) := by
  intro _ _ q₀ u w hu hw
  let c : ℝ := u.2.1 0 * w.2.1 0
  let t₀ : TangentSpace erratumThm62I q₀ :=
    (WithLp.toLp 2 ![-c * q₀.1 0, -c * q₀.1 1], (0, 0))
  have hderiv :
      (tangentSpaceCastModel erratumThm62AmbI (erratumThm62Embedding q₀)).symm
          (fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀
            (erratumThm62ToDom u)) =
        mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q₀ t₀ := by
    apply (NormedSpace.fromTangentSpace (erratumThm62Embedding q₀)).injective
    change fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) q₀
        (erratumThm62ToDom u) =
      NormedSpace.fromTangentSpace (erratumThm62Embedding q₀)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q₀ t₀)
    let g : ErratumThm62M → ErratumThm62Amb := fun y ↦ (w.2.1 0) • erratumThm62RawX y
    obtain ⟨hw00, hw01, hw20, hw21⟩ := erratumThm62_mem_fiber1_coords hw
    have hg : (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) = g :=
        funext fun y ↦ by
      rw [erratumThm62Embedding_fderiv_apply]
      change (erratumThm62ToDom w).1 0 • _ + (erratumThm62ToDom w).1 1 • _ + (w.2.1 0) • _ +
          (erratumThm62ToDom w).2.2 0 • _ + (erratumThm62ToDom w).2.2 1 • _ = _
      rw [hw00, hw01, hw20, hw21, zero_smul, zero_smul, zero_smul, zero_smul,
        zero_add, zero_add, add_zero, add_zero]
    have hd := erratumThm62_hasDerivAt_fderiv_line q₀ (erratumThm62ToDom u)
      (erratumThm62ToDom w) hg
    obtain ⟨hu00, hu01, _⟩ := erratumThm62_mem_fiber1_coords hu
    have hcurve : (fun t : ℝ ↦ g (q₀ + t • erratumThm62ToDom u)) = fun t ↦ (w.2.1 0) •
        WithLp.toLp 2 ![
          ⟨-(q₀.1 0) * Real.sin (q₀.2.1 0 + t * u.2.1 0),
            -(q₀.1 1) * Real.sin (q₀.2.1 0 + t * u.2.1 0)⟩,
          ⟨q₀.1 0 * Real.cos (q₀.2.1 0 + t * u.2.1 0),
            q₀.1 1 * Real.cos (q₀.2.1 0 + t * u.2.1 0)⟩,
          ⟨1, 0⟩, 0, 0] := funext fun t ↦ by
      dsimp only [g, erratumThm62RawX]
      have h10 : (q₀ + t • erratumThm62ToDom u).1 0 = q₀.1 0 := by
        change q₀.1 0 + t * (erratumThm62ToDom u).1 0 = q₀.1 0; rw [hu00, mul_zero, add_zero]
      have h11 : (q₀ + t • erratumThm62ToDom u).1 1 = q₀.1 1 := by
        change q₀.1 1 + t * (erratumThm62ToDom u).1 1 = q₀.1 1; rw [hu01, mul_zero, add_zero]
      have h20 : (q₀ + t • erratumThm62ToDom u).2.1 0 = q₀.2.1 0 + t * u.2.1 0 := rfl
      rw [h10, h11, h20]
    have htan : NormedSpace.fromTangentSpace (erratumThm62Embedding q₀)
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding q₀ t₀) =
        (-c * q₀.1 0) • erratumThm62RawU q₀ + (-c * q₀.1 1) • erratumThm62RawV q₀ := by
      rw [erratumThm62_fromTangentSpace_mfderiv]
      simp [t₀, erratumThm62RawU, erratumThm62RawV]
    have ha : HasDerivAt (fun t : ℝ ↦ q₀.2.1 0 + t * u.2.1 0) (u.2.1 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.2.1 0)).const_add (q₀.2.1 0)
    have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (q₀.2.1 0 + t * u.2.1 0))
        (Real.cos (q₀.2.1 0) * u.2.1 0) 0 := by
      simpa only [zero_mul, add_zero] using ha.sin
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (q₀.2.1 0 + t * u.2.1 0))
        (-Real.sin (q₀.2.1 0) * u.2.1 0) 0 := by
      simpa only [zero_mul, add_zero, neg_mul] using ha.cos
    have hvec_d := erratumThm62_hasDerivAt_pi5
      (erratumThm62_hasDerivAt_mkC (hsin_d.const_mul (-q₀.1 0)) (hsin_d.const_mul (-q₀.1 1)))
      (erratumThm62_hasDerivAt_mkC (hcos_d.const_mul (q₀.1 0)) (hcos_d.const_mul (q₀.1 1)))
      (hasDerivAt_const 0 (⟨1, 0⟩ : ℂ)) (hasDerivAt_const 0 (0 : ℂ)) (hasDerivAt_const 0 (0 : ℂ))
    have hd2 : HasDerivAt (fun t : ℝ ↦ g (q₀ + t • erratumThm62ToDom u))
        ((w.2.1 0) • (WithLp.toLp 2 ![
          ⟨-(q₀.1 0) * (Real.cos (q₀.2.1 0) * u.2.1 0),
            -(q₀.1 1) * (Real.cos (q₀.2.1 0) * u.2.1 0)⟩,
          ⟨q₀.1 0 * (-Real.sin (q₀.2.1 0) * u.2.1 0),
            q₀.1 1 * (-Real.sin (q₀.2.1 0) * u.2.1 0)⟩,
          0, 0, 0] : ErratumThm62Amb)) 0 := by
      rw [hcurve]; exact hvec_d.const_smul (w.2.1 0)
    rw [hg, hd.unique hd2, htan]
    dsimp only [erratumThm62RawU, erratumThm62RawV]
    rw [erratumThm62_smul_I_toLp]
    apply amb5_ext <;> apply Complex.ext <;> simp [c] <;> ring
  rw [erratumThm62_sff_eq_starProjection, hderiv]
  exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ t₀)

private lemma erratumThm62_sff_right_fiber2_eq_zero (q₀ : ErratumThm62M)
    (u w : TangentSpace erratumThm62I q₀)
    (hw : w ∈ fiber₂Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
      (I₂ := erratumThm62Fiber2I) q₀) :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI erratumThm62Embedding
      q₀ u w = 0 := by
  intro _ _
  let c : ErratumThm62Amb := (w.2.2 0) • erratumThm62RawZ1 + (w.2.2 1) • erratumThm62RawZ2
  obtain ⟨hw00, hw01, hw10⟩ := erratumThm62_mem_fiber2_coords hw
  have hc : (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom w)) = fun _ ↦ c :=
      funext fun y ↦ by
    rw [erratumThm62Embedding_fderiv_apply]
    change (erratumThm62ToDom w).1 0 • _ + (erratumThm62ToDom w).1 1 • _ +
        (erratumThm62ToDom w).2.1 0 • _ + (w.2.2 0) • _ + (w.2.2 1) • _ = _
    rw [hw00, hw01, hw10, zero_smul, zero_smul, zero_smul, add_zero, add_zero, zero_add]
  rw [erratumThm62_sff_eq_starProjection, hc]
  simp only [fderiv_const_apply, zero_apply, map_zero]

private lemma erratumThm62_distTheta_sff_zero :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    IsDistGeodesic erratumThm62I erratumThm62AmbI erratumThm62Embedding
      (fiber₂Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I)) := by
  intro _ _ q₀ u w _ hw; exact erratumThm62_sff_right_fiber2_eq_zero q₀ u w hw

private lemma erratumThm62_mixed_perp_theta_sff_zero :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    IsMixedGeodesic erratumThm62I erratumThm62AmbI erratumThm62Embedding
      (fiber₁Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I))
      (fiber₂Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I)) := by
  intro _ _ q₀ u w _ hw; exact erratumThm62_sff_right_fiber2_eq_zero q₀ u w hw

/-- **Counterexample for Theorem 6.2 Equality (`main.tex` lines 892–898, 950–965)**:
`erratumThm62Embedding : ℝ² × (ℝ¹ × ℝ²) → ℂ⁵` is a global non-trivial biwarped product proper
generalized `J`-induced submanifold of order 1 satisfying all printed equality conditions **a)–d)**
identically everywhere (`M_T` slices totally geodesic, `M_⊥` and `M_θ` slices totally umbilical
with mean curvature `-∇(ln f₁)` and `-∇(ln f₂)`, `M` minimal, `(𝒟^⊥, 𝒟^θ)`-mixed geodesic),
yet at `p₀ = 0`:
1. `𝒟̄^T_0 ≠ {0}` (contains `ξ₀ = (0, 1, 0, 0, 0)`), and
2. the lower bound Eq. (6.1) at `0` vanishes (`0`) while `1 ≤ ‖h_0‖²`, so strict inequality
   holds at `0` and global equality in Eq. (6.1) fails. -/
theorem erratum_thm62_counterexample :
    let _ := erratumThm62RiemannianBundle
    let _ := erratumThm62RiemannianBundle_isContMDiff
    IsBiwarpedProduct erratumThm62BaseI erratumThm62Fiber1I erratumThm62Fiber2I
      ErratumThm62Base ErratumThm62Fiber1 ErratumThm62Fiber2
      erratumThm62_f₁ (fun _ ↦ (1 : ℝ)) ∧
    ¬IsTrivialBiwarpedProduct (I₀ := erratumThm62BaseI) erratumThm62_f₁ (fun _ ↦ (1 : ℝ)) ∧
    erratumThm62_generalizedJInduced.IsProper ∧
    (∀ (x₁ : ErratumThm62Fiber1) (x₂ : ErratumThm62Fiber2),
      IsTotallyGeodesicSubmanifold erratumThm62BaseI erratumThm62AmbI
        (erratumThm62Embedding ∘ sliceBase x₁ x₂)) ∧
    (∀ (x₀ : ErratumThm62Base) (x₂ : ErratumThm62Fiber2),
      let instR1 : RiemannianBundle (fun x₁ : ErratumThm62Fiber1 ↦
        TangentSpace erratumThm62Fiber1I x₁) := inferInstance
      let instCR1 : IsContMDiffRiemannianBundle erratumThm62Fiber1I ∞ ErratumThm62Fiber1
        (fun x₁ : ErratumThm62Fiber1 ↦ TangentSpace erratumThm62Fiber1I x₁) := inferInstance
      let _ := sliceFiberRiemannianBundle erratumThm62Fiber1I instR1 instCR1
        (erratumThm62_f₁ x₀) (erratumThm62_f₁_pos x₀)
      let _ := sliceFiberRiemannianBundle_isContMDiff erratumThm62Fiber1I instR1 instCR1
        (erratumThm62_f₁ x₀) (erratumThm62_f₁_pos x₀)
      IsTotallyUmbilicalSubmanifold erratumThm62Fiber1I erratumThm62AmbI
        (erratumThm62Embedding ∘ sliceFiber₁ x₀ x₂)
        (fun x₁ ↦ -mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding
          (sliceFiber₁ x₀ x₂ x₁)
          (liftBase (mgradient erratumThm62BaseI (fun y ↦ Real.log (erratumThm62_f₁ y)))
            (sliceFiber₁ x₀ x₂ x₁)))) ∧
    (∀ (x₀ : ErratumThm62Base) (x₁ : ErratumThm62Fiber1),
      let grad₂ := mgradient erratumThm62BaseI (fun _ ↦ Real.log (1 : ℝ))
      let instR2 : RiemannianBundle (fun x₂ : ErratumThm62Fiber2 ↦
        TangentSpace erratumThm62Fiber2I x₂) := inferInstance
      let instCR2 : IsContMDiffRiemannianBundle erratumThm62Fiber2I ∞ ErratumThm62Fiber2
        (fun x₂ : ErratumThm62Fiber2 ↦ TangentSpace erratumThm62Fiber2I x₂) := inferInstance
      let _ := sliceFiberRiemannianBundle erratumThm62Fiber2I instR2 instCR2 1 one_pos
      let _ := sliceFiberRiemannianBundle_isContMDiff erratumThm62Fiber2I instR2 instCR2 1 one_pos
      IsTotallyUmbilicalSubmanifold erratumThm62Fiber2I erratumThm62AmbI
        (erratumThm62Embedding ∘ sliceFiber₂ x₀ x₁)
        (fun x₂ ↦ -mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding
          (sliceFiber₂ x₀ x₁ x₂) (liftBase grad₂ (sliceFiber₂ x₀ x₁ x₂)))) ∧
    IsMinimalSubmanifold erratumThm62I erratumThm62AmbI erratumThm62Embedding ∧
    IsMixedGeodesic erratumThm62I erratumThm62AmbI erratumThm62Embedding
      (fiber₁Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I))
      (fiber₂Distribution (I₀ := erratumThm62BaseI) (I₁ := erratumThm62Fiber1I)
        (I₂ := erratumThm62Fiber2I)) ∧
    erratumThm62_generalizedJInduced.normalInvSubbundle (0 : ErratumThm62M) ≠ ⊥ ∧
    2 * ((Module.finrank ℝ (fiber₁Distribution (I₀ := erratumThm62BaseI)
            (I₁ := erratumThm62Fiber1I) (I₂ := erratumThm62Fiber2I) (0 : ErratumThm62M)) : ℝ) *
          ‖mgradient erratumThm62BaseI (fun y ↦ Real.log (erratumThm62_f₁ y))
            (0 : ErratumThm62M).1‖ ^ 2 +
        (Module.finrank ℝ (fiber₂Distribution (I₀ := erratumThm62BaseI)
            (I₁ := erratumThm62Fiber1I) (I₂ := erratumThm62Fiber2I) (0 : ErratumThm62M)) : ℝ) *
          ((Real.sin (erratumThm62_generalizedJInduced.slantAngle (0 : ErratumThm62M)))⁻¹ ^ 2 +
            (Real.cos (erratumThm62_generalizedJInduced.slantAngle (0 : ErratumThm62M)) /
              Real.sin (erratumThm62_generalizedJInduced.slantAngle (0 : ErratumThm62M))) ^ 2) *
          ‖mgradient erratumThm62BaseI (fun _ ↦ Real.log (1 : ℝ)) (0 : ErratumThm62M).1‖ ^ 2) <
      secondFundamentalFormNormSq erratumThm62I erratumThm62AmbI erratumThm62Embedding
        (0 : ErratumThm62M) := by
  let _ := erratumThm62RiemannianBundle
  let _ := erratumThm62RiemannianBundle_isContMDiff
  have hf1_md : MDifferentiable erratumThm62BaseI 𝓘(ℝ) erratumThm62_f₁ :=
    erratumThm62_f₁_contMDiff.mdifferentiable (by simp)
  have hf2_md : MDifferentiable erratumThm62BaseI 𝓘(ℝ) (fun _ : ErratumThm62Base ↦ (1 : ℝ)) :=
    (contMDiff_const (n := ∞)).mdifferentiable (by simp)
  have ha := (biwarped_base_slice_totallyGeodesic_iff erratumThm62_isBiwarpedProduct
    erratumThm62_isIsometricImmersion hf1_md hf2_md).mpr erratumThm62_distT_sff_zero
  have hb1 := (biwarped_fiber1_slice_totallyUmbilical_iff erratumThm62_isBiwarpedProduct
    erratumThm62_isIsometricImmersion hf1_md erratumThm62_f₁_pos hf2_md).mpr
    erratumThm62_distPerp_sff_zero
  have hb2 := (biwarped_fiber2_slice_totallyUmbilical_iff erratumThm62_isBiwarpedProduct
    erratumThm62_isIsometricImmersion hf1_md hf2_md (fun _ ↦ one_pos)).mpr
    erratumThm62_distTheta_sff_zero
  have hc := biwarped_minimal_of_diag_vanishing (I_N := erratumThm62AmbI)
    erratumThm62_generalizedJInduced rfl rfl rfl
    erratumThm62_distT_sff_zero erratumThm62_distPerp_sff_zero erratumThm62_distTheta_sff_zero
  let ξ₀ : TangentSpace erratumThm62AmbI (erratumThm62Embedding (0 : ErratumThm62M)) :=
    (tangentSpaceCastModel erratumThm62AmbI _).symm (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0])
  have hcomp1 (v : TangentSpace erratumThm62I (0 : ErratumThm62M)) :
      (NormedSpace.fromTangentSpace (erratumThm62Embedding (0 : ErratumThm62M))
        (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding 0 v)) 1 = 0 := by
    rw [erratumThm62_fromTangentSpace_mfderiv]
    dsimp only [erratumThm62RawU, erratumThm62RawV, erratumThm62RawX,
      erratumThm62RawZ1, erratumThm62RawZ2]
    rw [show (0 : ErratumThm62M).2.1 0 = 0 from rfl, show (0 : ErratumThm62M).1 0 = 0 from rfl,
      show (0 : ErratumThm62M).1 1 = 0 from rfl, Real.sin_zero, Real.cos_zero,
      erratumThm62_smul_I_toLp]
    apply Complex.ext <;> simp [PiLp.add_apply, PiLp.smul_apply]
  have horth_c1 {a : ErratumThm62Amb} (ha1 : a 1 = 0) :
      inner ℝ a (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0] : ErratumThm62Amb) = 0 := by
    rw [erratumThm62_inner_amb, Fin.sum_univ_five]; simp [ha1]
  have hξ₀_norm : ξ₀ ∈ normalSpace erratumThm62I erratumThm62AmbI erratumThm62Embedding
      (0 : ErratumThm62M) :=
    (mem_normalSpace_iff _ _ _ _ _).mpr fun v ↦ horth_c1 (hcomp1 v)
  have hξ₀_orth := (mem_normalSpace_iff _ _ _ _ _).mp hξ₀_norm
  have hinv_ne : erratumThm62_generalizedJInduced.normalInvSubbundle (0 : ErratumThm62M) ≠ ⊥ := by
    intro hbot
    have hξ_sup := hξ₀_norm
    rw [erratumThm62_generalizedJInduced.normalSpace_eq_sup 0, hbot, sup_bot_eq,
      Submodule.mem_sup] at hξ_sup
    obtain ⟨_, hw₁, _, hw₂, hξ_eq⟩ := hξ_sup
    rw [Submodule.mem_map] at hw₁ hw₂
    obtain ⟨X, _, rfl⟩ := hw₁; obtain ⟨Z, _, rfl⟩ := hw₂
    have hJorth (v : TangentSpace erratumThm62I (0 : ErratumThm62M)) :
        inner ℝ (erratumThm62J (erratumThm62Embedding 0)
          (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding 0 v)) ξ₀ = 0 := by
      change inner ℝ (NormedSpace.fromTangentSpace (erratumThm62Embedding 0)
          (erratumThm62J (erratumThm62Embedding 0)
            (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding 0 v))) _ = 0
      rw [erratumThm62J_apply]
      exact horth_c1 (by simp [PiLp.smul_apply, hcomp1 v])
    have h2 : inner ℝ (slantNormOp erratumThm62I erratumThm62AmbI
        erratumThm62_isIsometricImmersion erratumThm62J 0 Z) ξ₀ = 0 := by
      have hsub := eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp erratumThm62I
        erratumThm62AmbI erratumThm62_isIsometricImmersion erratumThm62J 0 Z)
      rw [hsub, inner_sub_left, hξ₀_orth _, sub_zero]; exact hJorth Z
    have h0 : inner ℝ ξ₀ ξ₀ = 0 := by
      nth_rw 1 [← hξ_eq]
      rw [inner_add_left]
      change inner ℝ (erratumThm62J (erratumThm62Embedding 0)
          (mfderiv erratumThm62I erratumThm62AmbI erratumThm62Embedding 0 X)) ξ₀ +
        inner ℝ (slantNormOp erratumThm62I erratumThm62AmbI erratumThm62_isIsometricImmersion
          erratumThm62J 0 Z) ξ₀ = 0
      rw [hJorth X, h2, add_zero]
    have h1n : inner ℝ ξ₀ ξ₀ = 1 := by
      change inner ℝ (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0] : ErratumThm62Amb)
        (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0] : ErratumThm62Amb) = 1
      rw [erratumThm62_inner_toLp]; simp
    linarith
  let e₀ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (WithLp.toLp 2 ![1, 0], (0, 0))
  let e₁ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (WithLp.toLp 2 ![0, 1], (0, 0))
  let e₂ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (0, (WithLp.toLp 2 ![1], 0))
  let e₃ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (0, (0, WithLp.toLp 2 ![1, 0]))
  let e₄ : TangentSpace erratumThm62I (0 : ErratumThm62M) := (0, (0, WithLp.toLp 2 ![0, 1]))
  let v : Fin 5 → TangentSpace erratumThm62I (0 : ErratumThm62M) := ![e₀, e₁, e₂, e₃, e₄]
  have hinner0 (a b : TangentSpace erratumThm62I (0 : ErratumThm62M)) :
      inner ℝ a b = (erratumThm62ToDom a).1 0 * (erratumThm62ToDom b).1 0 +
        (erratumThm62ToDom a).1 1 * (erratumThm62ToDom b).1 1 +
        (erratumThm62ToDom a).2.1 0 * (erratumThm62ToDom b).2.1 0 +
        ((erratumThm62ToDom a).2.2 0 * (erratumThm62ToDom b).2.2 0 +
          (erratumThm62ToDom a).2.2 1 * (erratumThm62ToDom b).2.2 1) := by
    rw [erratumThm62_isBiwarpedProduct.inner_eq, erratumThm62_tripleTangentEquiv_apply,
      erratumThm62_tripleTangentEquiv_apply, show erratumThm62_f₁ (0 : ErratumThm62M).1 = 1
      from by simp [erratumThm62_f₁]]
    have h0 : inner ℝ a.1 b.1 = a.1 0 * b.1 0 + a.1 1 * b.1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h1 : inner ℝ a.2.1 b.2.1 = a.2.1 0 * b.2.1 0 := by
      simp [PiLp.inner_apply, mul_comm]
    have h2 : inner ℝ a.2.2 b.2.2 = a.2.2 0 * b.2.2 0 + a.2.2 1 * b.2.2 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    change inner ℝ a.1 b.1 + 1 ^ 2 * inner ℝ a.2.1 b.2.1 + 1 ^ 2 * inner ℝ a.2.2 b.2.2 = _
    rw [h0, h1, h2]; ring
  have horth_v : Orthonormal ℝ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hinner0]
      fin_cases i <;> · dsimp only [v, e₀, e₁, e₂, e₃, e₄, erratumThm62ToDom]; simp
    · dsimp only; rw [hinner0]
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals · dsimp only [v, e₀, e₁, e₂, e₃, e₄, erratumThm62ToDom]; simp
  let b := OrthonormalBasis.mk (v := v) horth_v fun x _ ↦ by
    refine Submodule.mem_span.mpr fun S hS ↦ ?_
    have hx : x = (erratumThm62ToDom x).1 0 • v 0 + (erratumThm62ToDom x).1 1 • v 1 +
        (erratumThm62ToDom x).2.1 0 • v 2 + (erratumThm62ToDom x).2.2 0 • v 3 +
        (erratumThm62ToDom x).2.2 1 • v 4 := by
      change erratumThm62ToDom x =
        (erratumThm62ToDom x).1 0 • erratumThm62ToDom e₀ +
        (erratumThm62ToDom x).1 1 • erratumThm62ToDom e₁ +
        (erratumThm62ToDom x).2.1 0 • erratumThm62ToDom e₂ +
        (erratumThm62ToDom x).2.2 0 • erratumThm62ToDom e₃ +
        (erratumThm62ToDom x).2.2 1 • erratumThm62ToDom e₄
      refine Prod.ext (PiLp.ext fun i ↦ ?_)
        (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)) <;>
      · fin_cases i <;> simp [erratumThm62ToDom, e₀, e₁, e₂, e₃, e₄]
    rw [hx]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (hS ⟨0, rfl⟩))
      (S.smul_mem _ (hS ⟨1, rfl⟩))) (S.smul_mem _ (hS ⟨2, rfl⟩)))
      (S.smul_mem _ (hS ⟨3, rfl⟩))) (S.smul_mem _ (hS ⟨4, rfl⟩))
  have hsff02 : manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI
      erratumThm62Embedding (0 : ErratumThm62M) (b 0) (b 2) = ξ₀ := by
    rw [show b 0 = e₀ from by simp [b, v], show b 2 = e₂ from by simp [b, v],
      erratumThm62_sff_eq_starProjection]
    have hderiv02 :
        fderiv ℝ (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom e₂))
          (0 : ErratumThm62M) (erratumThm62ToDom e₀) = WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0] := by
      let g : ErratumThm62M → ErratumThm62Amb := fun y ↦ erratumThm62RawX y
      have hg : (fun y ↦ fderiv ℝ erratumThm62Embedding y (erratumThm62ToDom e₂)) = g :=
          funext fun y ↦ by
        rw [erratumThm62Embedding_fderiv_apply]; simp [e₂, zero_smul]; rfl
      have hd := erratumThm62_hasDerivAt_fderiv_line 0 (erratumThm62ToDom e₀)
        (erratumThm62ToDom e₂) hg
      have hcurve : (fun t : ℝ ↦ g ((0 : ErratumThm62M) + t • erratumThm62ToDom e₀)) = fun t ↦
          WithLp.toLp 2 ![0, ⟨t, 0⟩, ⟨1, 0⟩, 0, 0] := funext fun t ↦ by
        dsimp only [g, erratumThm62RawX]
        rw [show ((0 : ErratumThm62M) + t • erratumThm62ToDom e₀).1 0 = t from by simp [e₀],
          show ((0 : ErratumThm62M) + t • erratumThm62ToDom e₀).1 1 = 0 from by simp [e₀],
          show ((0 : ErratumThm62M) + t • erratumThm62ToDom e₀).2.1 0 = 0 from by simp [e₀],
          Real.sin_zero, Real.cos_zero]
        apply amb5_ext <;> apply Complex.ext <;> simp
      have hd2 : HasDerivAt (fun t : ℝ ↦ g ((0 : ErratumThm62M) + t • erratumThm62ToDom e₀))
          (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0]) 0 := by
        rw [hcurve]
        exact erratumThm62_hasDerivAt_pi5 (hasDerivAt_const 0 0)
          (erratumThm62_hasDerivAt_mkC (hasDerivAt_id 0) (hasDerivAt_const 0 0))
          (hasDerivAt_const 0 _) (hasDerivAt_const 0 0) (hasDerivAt_const 0 0)
      rw [hg]; exact hd.unique hd2
    rw [hderiv02]
    exact Submodule.starProjection_eq_self_iff.mpr hξ₀_norm
  have hnorm_ge : 1 ≤ secondFundamentalFormNormSq erratumThm62I erratumThm62AmbI
      erratumThm62Embedding (0 : ErratumThm62M) := by
    rw [secondFundamentalFormNormSq_eq_sum_orthonormalBasis erratumThm62I erratumThm62AmbI
      (erratumThm62_contMDiff.of_le (by simp) 0) b]
    have hterm : 1 ≤ ∑ j : Fin 5,
        ‖manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI erratumThm62Embedding
          (0 : ErratumThm62M) (b 0) (b j)‖ ^ 2 := by
      have h1 : ‖manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI erratumThm62Embedding
          (0 : ErratumThm62M) (b 0) (b 2)‖ ^ 2 = 1 := by
        rw [hsff02, ← real_inner_self_eq_norm_sq]
        change inner ℝ (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0] : ErratumThm62Amb)
          (WithLp.toLp 2 ![0, (1 : ℂ), 0, 0, 0] : ErratumThm62Amb) = 1
        rw [erratumThm62_inner_toLp]; simp
      have hle := Finset.single_le_sum (f := fun j : Fin 5 ↦
          ‖manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI erratumThm62Embedding
            (0 : ErratumThm62M) (b 0) (b j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 2)
      linarith
    have hle := Finset.single_le_sum (f := fun i : Fin 5 ↦ ∑ j : Fin 5,
        ‖manifoldSecondFundamentalForm erratumThm62I erratumThm62AmbI erratumThm62Embedding
          (0 : ErratumThm62M) (b i) (b j)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    linarith
  have hgrad1_zero : mgradient erratumThm62BaseI (fun y ↦ Real.log (erratumThm62_f₁ y))
      (0 : ErratumThm62M).1 = 0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient, inner_zero_left,
      show (0 : ErratumThm62M).1 = (0 : ErratumThm62Base) from rfl]
    have hc0 : HasFDerivAt (fun y : ErratumThm62Base ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (0 : ErratumThm62Base) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hc1 : HasFDerivAt (fun y : ErratumThm62Base ↦ y 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (0 : ErratumThm62Base) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hsum : HasFDerivAt (fun y : ErratumThm62Base ↦ 1 + y 0 ^ 2 + y 1 ^ 2)
        (0 : ErratumThm62Base →L[ℝ] ℝ) (0 : ErratumThm62Base) :=
      (((hasFDerivAt_const (1 : ℝ) (0 : ErratumThm62Base)).add (hc0.pow 2)).add
        (hc1.pow 2)).congr_fderiv (by ext v; simp)
    have hrt : HasFDerivAt erratumThm62_f₁
        (0 : ErratumThm62Base →L[ℝ] ℝ) (0 : ErratumThm62Base) :=
      (hsum.sqrt (by norm_num)).congr_fderiv (by simp)
    have hlg := (Real.hasDerivAt_log (by simp [erratumThm62_f₁] :
        erratumThm62_f₁ 0 ≠ 0)).comp_hasFDerivAt (0 : ErratumThm62Base) hrt
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (Real.log ∘ erratumThm62_f₁) 0 _ = 0
    rw [hlg.fderiv, smul_zero]; rfl
  have hgrad2_zero : mgradient erratumThm62BaseI (fun _ ↦ Real.log (1 : ℝ))
      (0 : ErratumThm62M).1 = 0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient, inner_zero_left, mvfderiv_const, zero_apply]
  refine ⟨erratumThm62_isBiwarpedProduct, erratumThm62_not_trivial, erratumThm62_isProper,
    ha, fun x₀ x₂ ↦ ?_, fun x₀ x₁ ↦ ?_,
    hc, erratumThm62_mixed_perp_theta_sff_zero, hinv_ne, ?_⟩
  · have h := hb1 x₀ x₂; dsimp only at h ⊢; exact h
  · have h := hb2 x₀ x₁; dsimp only at h ⊢; exact h
  rw [hgrad1_zero, hgrad2_zero]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  exact lt_of_lt_of_le zero_lt_one hnorm_ge

end SecondFundamentalFormAndCounterexample

end Papers.arxiv_1611_08469

end
