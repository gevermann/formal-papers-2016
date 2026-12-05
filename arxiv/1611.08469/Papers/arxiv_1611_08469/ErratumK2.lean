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

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_1611_08469.Inequality
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# Explicit Biwarped Counterexample for Printed Equation Eq. (5.4)

Genuine global non-trivial biwarped product proper generalized `J`-induced submanifold of order 1
in `ℂ⁸ ≅ ℝ¹⁶` demonstrating that the printed equation Eq. (5.4) in Theorem 5.2 of Taştan
(`arXiv:1611.08469v1`, `main.tex` line 465) fails as printed while its repaired form holds.

## Main declarations

- `Papers.arxiv_1611_08469.ErratumK2Amb`, `Papers.arxiv_1611_08469.erratumK2J`,
  `Papers.arxiv_1611_08469.erratumK2J_isKahlerStructure`: ambient Kähler `ℂ⁸ ≅ ℝ¹⁶`.
- `Papers.arxiv_1611_08469.ErratumK2M`, `Papers.arxiv_1611_08469.erratumK2Embedding`,
  `Papers.arxiv_1611_08469.erratumK2_isBiwarpedProduct`,
  `Papers.arxiv_1611_08469.erratumK2_not_trivial`,
  `Papers.arxiv_1611_08469.erratumK2_isIsometricImmersion`,
  `Papers.arxiv_1611_08469.erratumK2_generalizedJInduced`,
  `Papers.arxiv_1611_08469.erratumK2_isProper`:
  non-trivial biwarped product proper generalized `J`-induced submanifold of order 1 in `ℂ⁸`.
- `Papers.arxiv_1611_08469.erratum_k2_counterexample`:
  evaluates the Weingarten shape operators at `q₀ = ((0, 0), (0, (π / 4, 0)))` for `Y = ∂_x`,
  `Z = ∂_{z₂}`, `W = ∂_{z₁}`, showing `g(A_{JY} TW, Z) = 2 / 3 = g(A_{FTW} Y, Z)` while
  `g(A_{FTZ} Y, W) = 1 / 2 ≠ 2 / 3`.

## Formalization notes

In `main.tex` (`line 465`), equation Eq. (5.4) is printed as
`g(A_{JY} TW, Z) = g(A_{FTZ} Y, W)` with `Z` and `W` swapped on the right-hand side; the proof
(`lines 563, 638, 713`) uses `g(∇_Z W, Y) = 0`, which by Eq. (3.8) (`line 332`) is equivalent
to `g(A_{JY} TW, Z) = g(A_{FTW} Y, Z)`. See `README.md (`## Formalization Notes`)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section AmbientSpace

/-- Ambient 16-dimensional Euclidean Kähler manifold `ℂ⁸ ≅ ℝ¹⁶`. -/
abbrev ErratumK2Amb := EuclideanSpace ℂ (Fin 8)

/-- Standard real manifold model on `ℂ⁸ ≅ ℝ¹⁶`. -/
abbrev erratumK2AmbI : ModelWithCorners ℝ ErratumK2Amb ErratumK2Amb := 𝓘(ℝ, ErratumK2Amb)

/-- Canonical Kähler almost complex structure `J` on `ℂ⁸`. -/
def erratumK2J : SmoothAlmostComplexStructure erratumK2AmbI ErratumK2Amb :=
  SmoothAlmostComplexStructure.ofComplexManifold ErratumK2Amb ErratumK2Amb

private lemma erratumK2J_apply (z : ErratumK2Amb) (v : TangentSpace erratumK2AmbI z) :
    NormedSpace.fromTangentSpace z (erratumK2J z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold z v

private lemma erratumK2J_isRiemannianHermitian : erratumK2J.IsRiemannianHermitian := by
  intro z u v
  change inner ℝ (NormedSpace.fromTangentSpace z (erratumK2J z u))
      (NormedSpace.fromTangentSpace z (erratumK2J z v)) =
    inner ℝ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)
  rw [erratumK2J_apply, erratumK2J_apply]
  change RCLike.re (inner ℂ (Complex.I • NormedSpace.fromTangentSpace z u)
      (Complex.I • NormedSpace.fromTangentSpace z v)) =
    RCLike.re (inner ℂ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v))
  rw [inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc]; simp

private lemma erratumK2Amb_triv_symm (x a y : ErratumK2Amb) :
    (trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) x).symm y a =
      (tangentSpaceCastModel erratumK2AmbI y).symm a := by
  let C : TangentSpace erratumK2AmbI y := (tangentSpaceCastModel erratumK2AmbI y).symm a
  have hy : y ∈ (trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial
  have hval : trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) x ⟨y, C⟩ = (y, a) := by
    rw [TangentBundle.trivializationAt_apply]; simp [C, chartAt_self_eq, fderivWithin_univ]; rfl
  exact (congrArg (fun p ↦ (trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) x).symm
    p.1 p.2) hval.symm).trans
    ((trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) x).symm_apply_apply_mk hy C)

private lemma erratumK2Amb_extend_eq (x : ErratumK2Amb) (v : TangentSpace erratumK2AmbI x) :
    FiberBundle.extend ErratumK2Amb v =
      fun y ↦ (tangentSpaceCastModel erratumK2AmbI y).symm (NormedSpace.fromTangentSpace x v) :=
  funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
    (I := erratumK2AmbI) (x := x) v) y).trans (erratumK2Amb_triv_symm x _ y)

private lemma erratumK2Amb_covariant_const (x : ErratumK2Amb) (c : ErratumK2Amb)
    (a : TangentSpace erratumK2AmbI x) :
    leviCivitaConnection erratumK2AmbI ErratumK2Amb
      (fun y ↦ (tangentSpaceCastModel erratumK2AmbI y).symm c) x a = 0 := by
  let C (b y : ErratumK2Amb) : TangentSpace erratumK2AmbI y :=
    (tangentSpaceCastModel erratumK2AmbI y).symm b
  apply ext_inner_right ℝ; intro z
  let c' : TangentSpace erratumK2AmbI x := C c x
  have hk := two_inner_leviCivitaConnection_eq_koszul (I := erratumK2AmbI) (M := ErratumK2Amb)
    (FiberBundle.mdifferentiableAt_extend erratumK2AmbI ErratumK2Amb a)
    (FiberBundle.mdifferentiableAt_extend erratumK2AmbI ErratumK2Amb c')
    (FiberBundle.mdifferentiableAt_extend erratumK2AmbI ErratumK2Amb z)
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self, erratumK2Amb_extend_eq,
    erratumK2Amb_extend_eq, erratumK2Amb_extend_eq, koszul_apply (I := erratumK2AmbI)] at hk
  have hc' : NormedSpace.fromTangentSpace x c' = c := rfl
  have hinner (p₁ p₂ : ErratumK2Amb) :
      (fun y ↦ inner ℝ (C p₁ y) (C p₂ y)) = fun _ : ErratumK2Amb ↦ inner ℝ p₁ p₂ := rfl
  have hbr (p₁ p₂ : ErratumK2Amb) : mlieBracket erratumK2AmbI (C p₁) (C p₂) x = 0 :=
    (tangentSpaceCastModel erratumK2AmbI x).injective
      ((VectorField.mlieBracket_const_model_space (𝕜 := ℝ) p₁ p₂ x).trans (map_zero _).symm)
  rw [hc', hinner, hinner, hinner, hbr, hbr, hbr] at hk
  simp only [mvfderiv_const, zero_apply, inner_zero_left, add_zero, sub_zero] at hk
  rw [inner_zero_left]; linarith

private lemma erratumK2Amb_christoffelMap_eq_zero (x : ErratumK2Amb)
    (w v : ErratumK2Amb) :
    christoffelMap (Module.finBasis ℝ ErratumK2Amb)
      ((leviCivitaConnection erratumK2AmbI ErratumK2Amb).isCovariantDerivativeOn
        (s := (trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) x).baseSet))
      x w v = 0 := by
  let w' : TangentSpace erratumK2AmbI x := w
  let v' : TangentSpace erratumK2AmbI x := v
  rw [← covariantDerivative_extend_eq_christoffelMap (I := erratumK2AmbI)
    (cov := leviCivitaConnection erratumK2AmbI ErratumK2Amb)
    (Module.finBasis ℝ ErratumK2Amb) v' w', erratumK2Amb_extend_eq]
  exact erratumK2Amb_covariant_const x _ v'

/-- The canonical almost complex structure `erratumK2J` on `ℂ⁸` is Kähler (`∇ J = 0`). -/
theorem erratumK2J_isKahlerStructure : erratumK2J.IsKahlerStructure := by
  refine ⟨erratumK2J_isRiemannianHermitian, fun x u v ↦ ?_⟩
  let C (a y : ErratumK2Amb) : TangentSpace erratumK2AmbI y :=
    (tangentSpaceCastModel erratumK2AmbI y).symm a
  let V : Π y : ErratumK2Amb, TangentSpace erratumK2AmbI y := FiberBundle.extend ErratumK2Amb v
  have hV := FiberBundle.mdifferentiableAt_extend erratumK2AmbI ErratumK2Amb v
  let v₀ : ErratumK2Amb := NormedSpace.fromTangentSpace x v
  have hV_eq : V = C v₀ := erratumK2Amb_extend_eq x v
  have hJm := erratumK2J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  rw [← FiberBundle.extend_apply_self ErratumK2Amb v, (leviCivitaConnection erratumK2AmbI
    ErratumK2Amb).hom_apply (leviCivitaConnection erratumK2AmbI ErratumK2Amb) hJm hV u]
  have hJV_eq : (fun y ↦ erratumK2J.toEndomorphism y (V y)) = C (Complex.I • v₀) :=
    funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <|
      (erratumK2J_apply y (V y)).trans (by rw [hV_eq]; rfl)
  change leviCivitaConnection erratumK2AmbI ErratumK2Amb
      (fun y ↦ erratumK2J.toEndomorphism y (V y)) x u -
    erratumK2J.toEndomorphism x (leviCivitaConnection erratumK2AmbI ErratumK2Amb V x u) = 0
  rw [hJV_eq, hV_eq, erratumK2Amb_covariant_const x _ u, erratumK2Amb_covariant_const x v₀ u,
    map_zero, sub_zero]

end AmbientSpace

section DomainAndMap

/-- Base holomorphic manifold `ℝ²` (`(u, v)`). -/
abbrev ErratumK2Base := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `ErratumK2Base`. -/
abbrev erratumK2BaseI : ModelWithCorners ℝ ErratumK2Base ErratumK2Base := 𝓘(ℝ, ErratumK2Base)

/-- First fiber manifold `ℝ¹` (`x`), totally real. -/
abbrev ErratumK2Fiber1 := EuclideanSpace ℝ (Fin 1)

/-- Model with corners on `ErratumK2Fiber1`. -/
abbrev erratumK2Fiber1I :
    ModelWithCorners ℝ ErratumK2Fiber1 ErratumK2Fiber1 := 𝓘(ℝ, ErratumK2Fiber1)

/-- Open pointwise-slant domain `{(z₁, z₂) ∈ ℝ² : 0 < z₁ ∧ z₁ < π / 2}`. -/
def erratumK2Fiber2Open : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ z 0 < Real.pi / 2}
  is_open' := (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)

/-- Second fiber manifold `M_θ = (0, π / 2) × ℝ`. -/
abbrev ErratumK2Fiber2 := erratumK2Fiber2Open

/-- Model with corners on `ErratumK2Fiber2`. -/
abbrev erratumK2Fiber2I :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- Ambient model domain `ℝ² × (ℝ¹ × ℝ²)`. -/
abbrev ErratumK2Domain :=
  EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))

/-- Product manifold `M = M_T × (M_⊥ × M_θ)`. -/
abbrev ErratumK2M := ErratumK2Base × (ErratumK2Fiber1 × ErratumK2Fiber2)

/-- Product model with corners on `ErratumK2M`. -/
abbrev erratumK2I := erratumK2BaseI.prod (erratumK2Fiber1I.prod erratumK2Fiber2I)

/-- Raw Euclidean parametrization `ℝ² × (ℝ¹ × ℝ²) → ℂ⁸`. -/
private def erratumK2RawMap (y : ErratumK2Domain) : ErratumK2Amb :=
  let u := y.1 0; let v := y.1 1; let x := y.2.1 0
  let z₁ := y.2.2 0; let z₂ := y.2.2 1
  WithLp.toLp 2 ![
    ⟨u * Real.cos x, v * Real.cos x⟩, ⟨u * Real.sin x, v * Real.sin x⟩, ⟨x, 0⟩,
    ⟨Real.sqrt 2 * Real.cos z₁ * Real.cos (x + z₂),
      Real.sqrt 2 * Real.cos z₁ * Real.sin (x + z₂)⟩,
    ⟨Real.sqrt 2 * Real.sin z₁ * Real.cos x, Real.sqrt 2 * Real.sin z₁ * Real.sin x⟩,
    ⟨Real.cos z₁ * Real.cos (-x + 2 * z₂), Real.cos z₁ * Real.sin (-x + 2 * z₂)⟩,
    ⟨Real.sin z₁ * Real.cos x, -(Real.sin z₁ * Real.sin x)⟩, ⟨z₁, 0⟩]

/-- Immersion `φ : M_T ×_{f₁} M_⊥ ×₁ M_θ → ℂ⁸`. -/
def erratumK2Embedding (q : ErratumK2M) : ErratumK2Amb := erratumK2RawMap (q.1, (q.2.1, q.2.2.1))

private def erratumK2RawU (y : ErratumK2Domain) : ErratumK2Amb :=
  WithLp.toLp 2 ![⟨Real.cos (y.2.1 0), 0⟩, ⟨Real.sin (y.2.1 0), 0⟩, 0, 0, 0, 0, 0, 0]

private def erratumK2RawV (y : ErratumK2Domain) : ErratumK2Amb := Complex.I • erratumK2RawU y

private def erratumK2RawX (y : ErratumK2Domain) : ErratumK2Amb :=
  let u := y.1 0; let v := y.1 1; let x := y.2.1 0
  let z₁ := y.2.2 0; let z₂ := y.2.2 1
  WithLp.toLp 2 ![
    ⟨-u * Real.sin x, -v * Real.sin x⟩, ⟨u * Real.cos x, v * Real.cos x⟩, ⟨1, 0⟩,
    ⟨-(Real.sqrt 2 * Real.cos z₁ * Real.sin (x + z₂)),
      Real.sqrt 2 * Real.cos z₁ * Real.cos (x + z₂)⟩,
    ⟨-(Real.sqrt 2 * Real.sin z₁ * Real.sin x), Real.sqrt 2 * Real.sin z₁ * Real.cos x⟩,
    ⟨Real.cos z₁ * Real.sin (-x + 2 * z₂), -(Real.cos z₁ * Real.cos (-x + 2 * z₂))⟩,
    ⟨-(Real.sin z₁ * Real.sin x), -(Real.sin z₁ * Real.cos x)⟩, 0]

private def erratumK2RawZ1 (y : ErratumK2Domain) : ErratumK2Amb :=
  let x := y.2.1 0; let z₁ := y.2.2 0; let z₂ := y.2.2 1
  WithLp.toLp 2 ![
    0, 0, 0,
    ⟨-(Real.sqrt 2 * Real.sin z₁ * Real.cos (x + z₂)),
      -(Real.sqrt 2 * Real.sin z₁ * Real.sin (x + z₂))⟩,
    ⟨Real.sqrt 2 * Real.cos z₁ * Real.cos x, Real.sqrt 2 * Real.cos z₁ * Real.sin x⟩,
    ⟨-(Real.sin z₁ * Real.cos (-x + 2 * z₂)), -(Real.sin z₁ * Real.sin (-x + 2 * z₂))⟩,
    ⟨Real.cos z₁ * Real.cos x, -(Real.cos z₁ * Real.sin x)⟩, ⟨1, 0⟩]

private def erratumK2RawZ2 (y : ErratumK2Domain) : ErratumK2Amb :=
  let x := y.2.1 0; let z₁ := y.2.2 0; let z₂ := y.2.2 1
  WithLp.toLp 2 ![
    0, 0, 0,
    ⟨-(Real.sqrt 2 * Real.cos z₁ * Real.sin (x + z₂)),
      Real.sqrt 2 * Real.cos z₁ * Real.cos (x + z₂)⟩,
    0, ⟨-(2 * Real.cos z₁ * Real.sin (-x + 2 * z₂)), 2 * Real.cos z₁ * Real.cos (-x + 2 * z₂)⟩,
    0, 0]

private lemma erratumK2RawMap_contDiff : ContDiff ℝ ∞ erratumK2RawMap := by
  have hu : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ p.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ p.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      contDiff_fst
  have hx : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ p.2.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff (n := ∞)).comp
      (contDiff_fst.comp contDiff_snd)
  have hz₁ : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ p.2.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      (contDiff_snd.comp contDiff_snd)
  have hz₂ : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ p.2.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := ∞)).comp
      (contDiff_snd.comp contDiff_snd)
  have hmkC {f g : ErratumK2Domain → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p ↦ (⟨f p, g p⟩ : ℂ)) := by
    have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
        fun p ↦ Complex.ofRealCLM (f p) + Complex.ofRealCLM (g p) * Complex.I :=
      funext fun p ↦ Complex.mk_eq_add_mul_I (f p) (g p)
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp hf).add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
  have hxz₂ : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ p.2.1 0 + p.2.2 1) := hx.add hz₂
  have hmx2z₂ : ContDiff ℝ ∞ (fun p : ErratumK2Domain ↦ -p.2.1 0 + 2 * p.2.2 1) :=
    hx.neg.add (contDiff_const.mul hz₂)
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 8 ↦ ℂ)).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k
  · exact hmkC (hu.mul hx.cos) (hv.mul hx.cos)
  · exact hmkC (hu.mul hx.sin) (hv.mul hx.sin)
  · exact hmkC hx contDiff_const
  · exact hmkC ((contDiff_const.mul hz₁.cos).mul hxz₂.cos)
      ((contDiff_const.mul hz₁.cos).mul hxz₂.sin)
  · exact hmkC ((contDiff_const.mul hz₁.sin).mul hx.cos) ((contDiff_const.mul hz₁.sin).mul hx.sin)
  · exact hmkC (hz₁.cos.mul hmx2z₂.cos) (hz₁.cos.mul hmx2z₂.sin)
  · exact hmkC (hz₁.sin.mul hx.cos) (hz₁.sin.mul hx.sin).neg
  · exact hmkC hz₁ contDiff_const

private abbrev erratumK2_dU : ErratumK2Domain →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
private abbrev erratumK2_dV : ErratumK2Domain →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
private abbrev erratumK2_snd : ErratumK2Domain →L[ℝ]
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.snd ℝ _ _
private abbrev erratumK2_dX : ErratumK2Domain →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp erratumK2_snd)
private abbrev erratumK2_dZ1 : ErratumK2Domain →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp erratumK2_snd)
private abbrev erratumK2_dZ2 : ErratumK2Domain →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp erratumK2_snd)

private lemma erratumK2_proj_hasFDerivAt (y : ErratumK2Domain) :
    HasFDerivAt (fun p : ErratumK2Domain ↦ p.1 0) erratumK2_dU y ∧
    HasFDerivAt (fun p : ErratumK2Domain ↦ p.1 1) erratumK2_dV y ∧
    HasFDerivAt (fun p : ErratumK2Domain ↦ p.2.1 0) erratumK2_dX y ∧
    HasFDerivAt (fun p : ErratumK2Domain ↦ p.2.2 0) erratumK2_dZ1 y ∧
    HasFDerivAt (fun p : ErratumK2Domain ↦ p.2.2 1) erratumK2_dZ2 y :=
  ⟨erratumK2_dU.hasFDerivAt, erratumK2_dV.hasFDerivAt, erratumK2_dX.hasFDerivAt,
    erratumK2_dZ1.hasFDerivAt, erratumK2_dZ2.hasFDerivAt⟩

@[simp] private lemma erratumK2_dU_apply (v : ErratumK2Domain) : erratumK2_dU v = v.1 0 := rfl
@[simp] private lemma erratumK2_dV_apply (v : ErratumK2Domain) : erratumK2_dV v = v.1 1 := rfl
@[simp] private lemma erratumK2_dX_apply (v : ErratumK2Domain) : erratumK2_dX v = v.2.1 0 := rfl
@[simp] private lemma erratumK2_dZ1_apply (v : ErratumK2Domain) : erratumK2_dZ1 v = v.2.2 0 := rfl
@[simp] private lemma erratumK2_dZ2_apply (v : ErratumK2Domain) : erratumK2_dZ2 v = v.2.2 1 := rfl

private def clmPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f' g' : E →L[ℝ] ℝ) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp f' + g'.smulRight Complex.I

@[simp] private lemma clmPair_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f' g' : E →L[ℝ] ℝ) (v : E) : clmPair f' g' v = (⟨f' v, g' v⟩ : ℂ) :=
  Complex.ext (by simp [clmPair, Complex.ofRealCLM_apply])
    (by simp [clmPair, Complex.ofRealCLM_apply])

private lemma hasFDerivAt_mkC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun p ↦ (⟨f p, g p⟩ : ℂ)) (clmPair f' g') y := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp y hf
  have h2 := hg.smul_const Complex.I
  have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
      fun p ↦ Complex.ofRealCLM (f p) + g p • Complex.I :=
    funext fun p ↦ (Complex.mk_eq_add_mul_I (f p) (g p)).trans (by simp [Complex.real_smul])
  rw [hfun]; exact h1.add h2

private lemma hasFDerivAt_pi8 {f0 f1 f2 f3 f4 f5 f6 f7 : ErratumK2Domain → ℂ}
    {f0' f1' f2' f3' f4' f5' f6' f7' : ErratumK2Domain →L[ℝ] ℂ} {y : ErratumK2Domain}
    (h0 : HasFDerivAt f0 f0' y) (h1 : HasFDerivAt f1 f1' y) (h2 : HasFDerivAt f2 f2' y)
    (h3 : HasFDerivAt f3 f3' y) (h4 : HasFDerivAt f4 f4' y) (h5 : HasFDerivAt f5 f5' y)
    (h6 : HasFDerivAt f6 f6' y) (h7 : HasFDerivAt f7 f7' y) :
    HasFDerivAt (fun p ↦ (WithLp.toLp 2 ![f0 p, f1 p, f2 p, f3 p, f4 p, f5 p, f6 p, f7 p] :
        ErratumK2Amb))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![f0', f1', f2', f3', f4', f5', f6', f7'])) y := by
  let g : ErratumK2Domain → Fin 8 → ℂ :=
    fun p ↦ ![f0 p, f1 p, f2 p, f3 p, f4 p, f5 p, f6 p, f7 p]
  let g' : Fin 8 → ErratumK2Domain →L[ℝ] ℂ := ![f0', f1', f2', f3', f4', f5', f6', f7']
  have hpi : HasFDerivAt g (ContinuousLinearMap.pi g') y := hasFDerivAt_pi.mpr fun j ↦ by
    fin_cases j <;> assumption
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 8 ↦ ℂ)).symm.toContinuousLinearMap).hasFDerivAt.comp y hpi

private lemma amb2_ext {a b : EuclideanSpace ℝ (Fin 2)}
    (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) : a = b :=
  PiLp.ext <| Fin.forall_fin_succ.mpr
    ⟨h0, Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_zero.mpr trivial⟩⟩

private lemma amb8_ext {a b : ErratumK2Amb}
    (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1)
    (h2 : a.ofLp 2 = b.ofLp 2) (h3 : a.ofLp 3 = b.ofLp 3)
    (h4 : a.ofLp 4 = b.ofLp 4) (h5 : a.ofLp 5 = b.ofLp 5)
    (h6 : a.ofLp 6 = b.ofLp 6) (h7 : a.ofLp 7 = b.ofLp 7) : a = b :=
  PiLp.ext <| Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
    Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_succ.mpr ⟨h3,
      Fin.forall_fin_succ.mpr ⟨h4, Fin.forall_fin_succ.mpr ⟨h5,
        Fin.forall_fin_succ.mpr ⟨h6, Fin.forall_fin_succ.mpr ⟨h7,
          Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩⟩⟩⟩⟩

private lemma vec8_0 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 0 = a0 := rfl
private lemma vec8_1 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 1 = a1 := rfl
private lemma vec8_2 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 2 = a2 := rfl
private lemma vec8_3 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 3 = a3 := rfl
private lemma vec8_4 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 4 = a4 := rfl
private lemma vec8_5 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 5 = a5 := rfl
private lemma vec8_6 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 6 = a6 := rfl
private lemma vec8_7 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ![a0, a1, a2, a3, a4, a5, a6, a7] 7 = a7 := rfl

private lemma clm_pi8_ext
    {f0' f1' f2' f3' f4' f5' f6' f7' : ErratumK2Domain →L[ℝ] ℂ}
    {v : ErratumK2Domain} {rhs : ErratumK2Amb}
    (h0 : f0' v = rhs.ofLp 0) (h1 : f1' v = rhs.ofLp 1) (h2 : f2' v = rhs.ofLp 2)
    (h3 : f3' v = rhs.ofLp 3) (h4 : f4' v = rhs.ofLp 4) (h5 : f5' v = rhs.ofLp 5)
    (h6 : f6' v = rhs.ofLp 6) (h7 : f7' v = rhs.ofLp 7) :
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 ↦ ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![f0', f1', f2', f3', f4', f5', f6', f7'])) v = rhs :=
  amb8_ext h0 h1 h2 h3 h4 h5 h6 h7

private lemma erratumK2_smul_I_toLp (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) :
    Complex.I • (WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5, a6, a7] : ErratumK2Amb) =
      WithLp.toLp 2 ![Complex.I * a0, Complex.I * a1, Complex.I * a2, Complex.I * a3,
        Complex.I * a4, Complex.I * a5, Complex.I * a6, Complex.I * a7] := by
  apply PiLp.ext; intro k; fin_cases k <;> rfl

private lemma erratumK2RawMap_fderiv_apply (y v : ErratumK2Domain) :
    fderiv ℝ erratumK2RawMap y v =
      (v.1 0) • erratumK2RawU y + (v.1 1) • erratumK2RawV y +
        (v.2.1 0) • erratumK2RawX y + (v.2.2 0) • erratumK2RawZ1 y +
        (v.2.2 1) • erratumK2RawZ2 y := by
  obtain ⟨hu, hv, hx, hz₁, hz₂⟩ := erratumK2_proj_hasFDerivAt y
  have hxz₂ := hx.add hz₂; have hmx2z₂ := hx.neg.add (hz₂.const_mul 2)
  have hf : HasFDerivAt erratumK2RawMap _ y := hasFDerivAt_pi8
    (hasFDerivAt_mkC (hu.mul hx.cos) (hv.mul hx.cos))
    (hasFDerivAt_mkC (hu.mul hx.sin) (hv.mul hx.sin))
    (hasFDerivAt_mkC hx (hasFDerivAt_const (0 : ℝ) y))
    (hasFDerivAt_mkC ((hz₁.cos.const_mul (Real.sqrt 2)).mul hxz₂.cos)
      ((hz₁.cos.const_mul (Real.sqrt 2)).mul hxz₂.sin))
    (hasFDerivAt_mkC ((hz₁.sin.const_mul (Real.sqrt 2)).mul hx.cos)
      ((hz₁.sin.const_mul (Real.sqrt 2)).mul hx.sin))
    (hasFDerivAt_mkC (hz₁.cos.mul hmx2z₂.cos) (hz₁.cos.mul hmx2z₂.sin))
    (hasFDerivAt_mkC (hz₁.sin.mul hx.cos) (hz₁.sin.mul hx.sin).neg)
    (hasFDerivAt_mkC hz₁ (hasFDerivAt_const (0 : ℝ) y))
  rw [hf.fderiv]
  dsimp only [erratumK2RawU, erratumK2RawV, erratumK2RawX, erratumK2RawZ1, erratumK2RawZ2]
  rw [erratumK2_smul_I_toLp]
  refine clm_pi8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, clmPair_apply, add_apply,
      neg_apply, smul_apply, zero_apply, erratumK2_dU_apply, erratumK2_dV_apply,
      erratumK2_dX_apply, erratumK2_dZ1_apply, erratumK2_dZ2_apply, smul_eq_mul, Pi.add_apply,
      Pi.neg_apply]
    first
      | (rw [vec8_0]; repeat rw [vec8_0])
      | (rw [vec8_1]; repeat rw [vec8_1])
      | (rw [vec8_2]; repeat rw [vec8_2])
      | (rw [vec8_3]; repeat rw [vec8_3])
      | (rw [vec8_4]; repeat rw [vec8_4])
      | (rw [vec8_5]; repeat rw [vec8_5])
      | (rw [vec8_6]; repeat rw [vec8_6])
      | (rw [vec8_7]; repeat rw [vec8_7])
    apply Complex.ext <;>
      (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im]; ring)

end DomainAndMap

section FrameInnerProducts

private lemma erratumK2_inner_amb (a b : ErratumK2Amb) :
    inner ℝ a b = ∑ k : Fin 8, ((a k).re * (b k).re + (a k).im * (b k).im) := by
  simp [PiLp.inner_apply, Complex.inner, mul_comm]

private lemma erratumK2_inner_toLp (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℂ) :
    inner ℝ (WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5, a6, a7] : ErratumK2Amb)
        (WithLp.toLp 2 ![b0, b1, b2, b3, b4, b5, b6, b7] : ErratumK2Amb) =
      (a0.re * b0.re + a0.im * b0.im) + (a1.re * b1.re + a1.im * b1.im) +
      (a2.re * b2.re + a2.im * b2.im) + (a3.re * b3.re + a3.im * b3.im) +
      (a4.re * b4.re + a4.im * b4.im) + (a5.re * b5.re + a5.im * b5.im) +
      (a6.re * b6.re + a6.im * b6.im) + (a7.re * b7.re + a7.im * b7.im) := by
  rw [erratumK2_inner_amb, Fin.sum_univ_eight]; rfl

private lemma erratumK2Raw_frame_inner (y : ErratumK2Domain) :
    inner ℝ (erratumK2RawU y) (erratumK2RawU y) = 1 ∧
    inner ℝ (erratumK2RawV y) (erratumK2RawV y) = 1 ∧
    inner ℝ (erratumK2RawX y) (erratumK2RawX y) = 4 + y.1 0 ^ 2 + y.1 1 ^ 2 ∧
    inner ℝ (erratumK2RawZ1 y) (erratumK2RawZ1 y) = 4 ∧
    inner ℝ (erratumK2RawZ2 y) (erratumK2RawZ2 y) = 6 * Real.cos (y.2.2 0) ^ 2 ∧
    inner ℝ (erratumK2RawU y) (erratumK2RawV y) = 0 ∧
    inner ℝ (erratumK2RawU y) (erratumK2RawX y) = 0 ∧
    inner ℝ (erratumK2RawU y) (erratumK2RawZ1 y) = 0 ∧
    inner ℝ (erratumK2RawU y) (erratumK2RawZ2 y) = 0 ∧
    inner ℝ (erratumK2RawV y) (erratumK2RawX y) = 0 ∧
    inner ℝ (erratumK2RawV y) (erratumK2RawZ1 y) = 0 ∧
    inner ℝ (erratumK2RawV y) (erratumK2RawZ2 y) = 0 ∧
    inner ℝ (erratumK2RawX y) (erratumK2RawZ1 y) = 0 ∧
    inner ℝ (erratumK2RawX y) (erratumK2RawZ2 y) = 0 ∧
    inner ℝ (erratumK2RawZ1 y) (erratumK2RawZ2 y) = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [erratumK2RawV, erratumK2RawU, erratumK2RawX, erratumK2RawZ1, erratumK2RawZ2]
    try rw [erratumK2_smul_I_toLp]
    rw [erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    first | done |
      ((try rw [hs2]); (try rw [Real.cos_sq' (y.2.1.ofLp 0)]);
        (try rw [Real.cos_sq' (y.2.1.ofLp 0 + y.2.2.ofLp 1)]);
        (try rw [Real.cos_sq' (-y.2.1.ofLp 0 + y.2.2.ofLp 1 * 2)]);
        (try rw [Real.sin_sq (y.2.2.ofLp 0)]); ring)

private lemma erratumK2_inner_I_skew (a b : ErratumK2Amb) :
    inner ℝ (Complex.I • a) b = -inner ℝ (Complex.I • b) a := by
  simp only [erratumK2_inner_amb, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, zero_sub, one_mul, zero_add]
  rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring

private lemma erratumK2Raw_J_frame_inner (y : ErratumK2Domain) :
    inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawU y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawV y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawX y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawZ1 y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawZ2 y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawU y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawV y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawX y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawZ1 y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawZ2 y) =
      -4 * Real.sin (y.2.2 0) * Real.cos (y.2.2 0) ∧
    inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawU y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawV y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawX y) = 0 ∧
    inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawZ1 y) =
      4 * Real.sin (y.2.2 0) * Real.cos (y.2.2 0) ∧
    inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawZ2 y) = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hXZ1 : inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawZ1 y) = 0 := by
    dsimp only [erratumK2RawX, erratumK2RawZ1]
    rw [erratumK2_smul_I_toLp, erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    rw [hs2, Real.cos_sq' (y.2.1.ofLp 0), Real.cos_sq' (y.2.1.ofLp 0 + y.2.2.ofLp 1),
      Real.cos_sq' (-y.2.1.ofLp 0 + y.2.2.ofLp 1 * 2)]
    ring
  have hXZ2 : inner ℝ (Complex.I • erratumK2RawX y) (erratumK2RawZ2 y) = 0 := by
    dsimp only [erratumK2RawX, erratumK2RawZ2]
    rw [erratumK2_smul_I_toLp, erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
  have h12 : inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawZ2 y) =
      -4 * Real.sin (y.2.2 0) * Real.cos (y.2.2 0) := by
    dsimp only [erratumK2RawZ1, erratumK2RawZ2]
    rw [erratumK2_smul_I_toLp, erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    rw [hs2, Real.cos_sq' (y.2.1.ofLp 0 + y.2.2.ofLp 1),
      Real.cos_sq' (-y.2.1.ofLp 0 + y.2.2.ofLp 1 * 2)]
    ring
  have hZ1X : inner ℝ (Complex.I • erratumK2RawZ1 y) (erratumK2RawX y) = 0 := by
    rw [erratumK2_inner_I_skew, hXZ1, neg_zero]
  have hZ2X : inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawX y) = 0 := by
    rw [erratumK2_inner_I_skew, hXZ2, neg_zero]
  have h21 : inner ℝ (Complex.I • erratumK2RawZ2 y) (erratumK2RawZ1 y) =
      4 * Real.sin (y.2.2 0) * Real.cos (y.2.2 0) := by
    rw [erratumK2_inner_I_skew, h12]; ring
  refine ⟨?_, ?_, ?_, hXZ1, hXZ2, ?_, ?_, hZ1X, ?_, h12, ?_, ?_, hZ2X, h21, ?_⟩ <;>
  · dsimp only [erratumK2RawV, erratumK2RawU, erratumK2RawX, erratumK2RawZ1, erratumK2RawZ2]
    rw [erratumK2_smul_I_toLp]
    try rw [erratumK2_smul_I_toLp]
    rw [erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring

end FrameInnerProducts

section BiwarpedStructure

/-- Warping function `f₁(u, v) = √(4 + u² + v²)` on `ErratumK2Base`. -/
@[expose] def erratumK2_f₁ (p : ErratumK2Base) : ℝ :=
  Real.sqrt (4 + p 0 ^ 2 + p 1 ^ 2)

/-- Strict positivity `0 < f₁(u, v)`. -/
theorem erratumK2_f₁_pos (p : ErratumK2Base) : 0 < erratumK2_f₁ p := by
  apply Real.sqrt_pos.mpr; linarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- Smoothness `ContMDiff ∞` of `f₁(u, v) = √(4 + u² + v²)`. -/
theorem erratumK2_f₁_contMDiff : ContMDiff erratumK2BaseI 𝓘(ℝ) ∞ erratumK2_f₁ := by
  have h0 : ContDiff ℝ ∞ (fun y : ErratumK2Base ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : ErratumK2Base ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  intro p
  have hne : 4 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  exact ((((contDiffAt_const (c := (4 : ℝ))).add (h0.contDiffAt.pow 2)).add
    (h1.contDiffAt.pow 2)).sqrt hne).contMDiffAt

private def erratumK2Slice2 (z : ErratumK2Fiber2) : ErratumK2Amb := erratumK2RawMap (0, (0, z.1))

private lemma erratumK2_hasMFDerivAt_subtype_val (z : ErratumK2Fiber2) :
    HasMFDerivAt erratumK2Fiber2I erratumK2Fiber2I (Subtype.val : ErratumK2Fiber2 →
      EuclideanSpace ℝ (Fin 2)) z
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : writtenInExtChartAt erratumK2Fiber2I erratumK2Fiber2I z
      (Subtype.val : ErratumK2Fiber2 → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 z.1] id :=
    (erratumK2Fiber2Open.chartAt_subtype_val_symm_eventuallyEq (x := z)).symm
  rw [modelWithCornersSelf_coe, Set.range_id]
  exact ((hasFDerivAt_id (𝕜 := ℝ) z.1).congr_of_eventuallyEq hev).hasFDerivWithinAt

private lemma erratumK2Slice2_contMDiff :
    ContMDiff erratumK2Fiber2I erratumK2AmbI ∞ erratumK2Slice2 :=
  erratumK2RawMap_contDiff.contMDiff.comp <| contMDiff_const.prodMk_space
    (contMDiff_const.prodMk_space (contMDiff_subtype_val (U := erratumK2Fiber2Open)))

private lemma erratumK2Slice2_mfderiv (z : ErratumK2Fiber2)
    (v : TangentSpace erratumK2Fiber2I z) :
    mfderiv erratumK2Fiber2I erratumK2AmbI erratumK2Slice2 z v =
      (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) 0) • erratumK2RawZ1 (0, (0, z.1)) +
        (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) 1) • erratumK2RawZ2 (0, (0, z.1)) := by
  have hsub := ((hasMFDerivAt_const (I := erratumK2Fiber2I) (I' := erratumK2BaseI)
      (0 : ErratumK2Base) z).prodMk
    ((hasMFDerivAt_const (I := erratumK2Fiber2I) (I' := erratumK2Fiber1I)
      (0 : ErratumK2Fiber1) z).prodMk (erratumK2_hasMFDerivAt_subtype_val z)))
  have hraw : DifferentiableAt ℝ erratumK2RawMap (0, (0, z.1)) :=
    erratumK2RawMap_contDiff.differentiable (by simp) _
  have htot : HasMFDerivAt erratumK2Fiber2I erratumK2AmbI erratumK2Slice2 z _ :=
    hraw.mdifferentiableAt.hasMFDerivAt.comp z hsub
  rw [htot.mfderiv, mfderiv_eq_fderiv]
  change fderiv ℝ erratumK2RawMap (0, (0, z.1)) (0, (0, (v : EuclideanSpace ℝ (Fin 2)))) = _
  rw [erratumK2RawMap_fderiv_apply]; simp

private lemma erratumK2Slice2_inj (z : ErratumK2Fiber2) :
    Function.Injective (mfderiv erratumK2Fiber2I erratumK2AmbI erratumK2Slice2 z) := by
  intro v w hvw
  have hsub : mfderiv erratumK2Fiber2I erratumK2AmbI erratumK2Slice2 z (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  rw [erratumK2Slice2_mfderiv] at hsub
  let d : EuclideanSpace ℝ (Fin 2) := (v - w : TangentSpace erratumK2Fiber2I z)
  have hsub' : d 0 • erratumK2RawZ1 (0, (0, z.1)) + d 1 • erratumK2RawZ2 (0, (0, z.1)) = 0 := hsub
  have hn : inner ℝ (d 0 • erratumK2RawZ1 (0, (0, z.1)) + d 1 • erratumK2RawZ2 (0, (0, z.1)))
      (d 0 • erratumK2RawZ1 (0, (0, z.1)) + d 1 • erratumK2RawZ2 (0, (0, z.1))) = 0 := by
    rw [hsub', inner_zero_left]
  obtain ⟨_, _, _, h11, h22, _, _, _, _, _, _, _, _, _, h12⟩ :=
    erratumK2Raw_frame_inner (0, (0, z.1))
  have h21 : inner ℝ (erratumK2RawZ2 (0, (0, z.1))) (erratumK2RawZ1 (0, (0, z.1))) = 0 := by
    rw [real_inner_comm]; exact h12
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h11, h22, h12, h21] at hn
  have hcos : 0 < Real.cos (z.1 0) :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) z.2.1, z.2.2⟩
  have h0_eq : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (Real.cos (z.1 0) * d 1)]
  have h1_eq : d 1 = 0 := by
    have hc : 0 < 6 * Real.cos (z.1 0) ^ 2 := by positivity
    have hmul : (6 * Real.cos (z.1 0) ^ 2) * d 1 ^ 2 = 0 := by
      rw [h0_eq] at hn; linear_combination hn
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hc.ne')
  exact sub_eq_zero.mp <| PiLp.ext fun i ↦ by fin_cases i <;> [exact h0_eq; exact h1_eq]

private lemma erratumK2Slice2_contMDiff_succ :
    ContMDiff erratumK2Fiber2I erratumK2AmbI (∞ + 1) erratumK2Slice2 :=
  erratumK2Slice2_contMDiff.of_le (by simp)

private def erratumK2Fiber2Metric :
    Bundle.ContMDiffRiemannianMetric erratumK2Fiber2I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun z : ErratumK2Fiber2 ↦ TangentSpace erratumK2Fiber2I z) :=
  let gE : Bundle.ContMDiffRiemannianMetric erratumK2AmbI ∞ ErratumK2Amb
      (fun y : ErratumK2Amb ↦ TangentSpace erratumK2AmbI y) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  gE.pullback erratumK2Slice2 erratumK2Slice2_contMDiff_succ erratumK2Slice2_inj

/-- Local `RiemannianBundle` on `ErratumK2Fiber2`. -/
@[instance_reducible] def erratumK2Fiber2Bundle :
    RiemannianBundle (fun z : ErratumK2Fiber2 ↦ TangentSpace erratumK2Fiber2I z) :=
  ⟨erratumK2Fiber2Metric.toRiemannianMetric⟩

/-- Smoothness (`C^∞`) of `erratumK2Fiber2Bundle`. -/
theorem erratumK2Fiber2_isContMDiff :
    let _ := erratumK2Fiber2Bundle
    IsContMDiffRiemannianBundle erratumK2Fiber2I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun z : ErratumK2Fiber2 ↦ TangentSpace erratumK2Fiber2I z) :=
  let _ := erratumK2Fiber2Bundle
  ⟨erratumK2Fiber2Metric.inner, erratumK2Fiber2Metric.contMDiff, fun _ _ _ ↦ rfl⟩

private lemma erratumK2Fiber2_inner (z : ErratumK2Fiber2)
    (v w : TangentSpace erratumK2Fiber2I z) :
    let _ := erratumK2Fiber2Bundle
    inner ℝ v w =
      4 * (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) 0 *
          WithLp.ofLp (w : EuclideanSpace ℝ (Fin 2)) 0) +
        6 * Real.cos (z.1 0) ^ 2 *
          (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) 1 *
            WithLp.ofLp (w : EuclideanSpace ℝ (Fin 2)) 1) := by
  let _ := erratumK2Fiber2Bundle
  change erratumK2Fiber2Metric.inner z v w = _
  dsimp only [erratumK2Fiber2Metric]
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    erratumK2Slice2_mfderiv z v, erratumK2Slice2_mfderiv z w]
  obtain ⟨_, _, _, h11, h22, _, _, _, _, _, _, _, _, _, h12⟩ :=
    erratumK2Raw_frame_inner (0, (0, z.1))
  have h21 : inner ℝ (erratumK2RawZ2 (0, (0, z.1))) (erratumK2RawZ1 (0, (0, z.1))) = 0 := by
    rw [real_inner_comm]; exact h12
  change inner ℝ
      ((WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) 0) • erratumK2RawZ1 (0, (0, z.1)) +
        (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) 1) • erratumK2RawZ2 (0, (0, z.1)))
      ((WithLp.ofLp (w : EuclideanSpace ℝ (Fin 2)) 0) • erratumK2RawZ1 (0, (0, z.1)) +
        (WithLp.ofLp (w : EuclideanSpace ℝ (Fin 2)) 1) • erratumK2RawZ2 (0, (0, z.1))) = _
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h11, h22, h12, h21]
  ring

/-- Local biwarped product `RiemannianBundle` on `ErratumK2M` with `f₁(u, v) = √(4 + u² + v²)`
and `f₂ = 1`. -/
@[instance_reducible] def erratumK2RiemannianBundle :
    RiemannianBundle (fun q : ErratumK2M ↦ TangentSpace erratumK2I q) :=
  let _ := erratumK2Fiber2Bundle
  ⟨biwarpedProdRiemannianMetric (I₀ := erratumK2BaseI) (I₁ := erratumK2Fiber1I)
    (I₂ := erratumK2Fiber2I) RiemannianBundle.g
    erratumK2_f₁ (fun _ ↦ (1 : ℝ))
    (fun p ↦ (erratumK2_f₁_pos p).ne') (fun _ ↦ one_ne_zero)
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `ErratumK2M` carries the biwarped product metric `M_T ×_{f₁} M_⊥ ×₁ M_θ`. -/
theorem erratumK2_isBiwarpedProduct :
    let _ := erratumK2Fiber2Bundle
    let _ := erratumK2RiemannianBundle
    IsBiwarpedProduct erratumK2BaseI erratumK2Fiber1I erratumK2Fiber2I
      ErratumK2Base ErratumK2Fiber1 ErratumK2Fiber2 erratumK2_f₁ (fun _ ↦ (1 : ℝ)) := by
  let _ := erratumK2Fiber2Bundle
  let _ := erratumK2RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]; rfl

/-- Smoothness (`C^∞`) of `erratumK2RiemannianBundle`. -/
theorem erratumK2RiemannianBundle_isContMDiff :
    let _ := erratumK2RiemannianBundle
    IsContMDiffRiemannianBundle erratumK2I ∞ ErratumK2Domain
      (fun q : ErratumK2M ↦ TangentSpace erratumK2I q) :=
  let _ := erratumK2Fiber2Bundle
  let _ := erratumK2Fiber2_isContMDiff
  let _ := erratumK2RiemannianBundle
  erratumK2_isBiwarpedProduct.isContMDiffRiemannianBundle
    erratumK2_f₁_contMDiff (fun p ↦ (erratumK2_f₁_pos p).ne')
    contMDiff_const (fun _ ↦ one_ne_zero)

/-- The biwarped product on `ErratumK2M` is non-trivial (`df₁ ≠ 0`). -/
theorem erratumK2_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := erratumK2BaseI) erratumK2_f₁ (fun _ ↦ (1 : ℝ)) := by
  intro htriv
  let p : ErratumK2Base := WithLp.toLp 2 ![1, 0]
  let e₀ : TangentSpace erratumK2BaseI p := WithLp.toLp 2 ![1, 0]
  have h1 := (htriv p e₀).1
  have hc0 : HasFDerivAt (fun y : ErratumK2Base ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : ErratumK2Base ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : ErratumK2Base ↦ 4 + y 0 ^ 2 + y 1 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (((hasFDerivAt_const (4 : ℝ) p).add (hc0.pow 2)).add (hc1.pow 2)).congr_fderiv
      (by ext v; simp [two_mul])
  have hp_val : 4 + p 0 ^ 2 + p 1 ^ 2 = 5 := by simp [p]; norm_num
  have hsqrt := hsq.sqrt (by rw [hp_val]; norm_num)
  have hval : mvfderiv erratumK2BaseI erratumK2_f₁ p e₀ =
      (1 / (2 * Real.sqrt (4 + p 0 ^ 2 + p 1 ^ 2))) * (2 * p 0) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun y : ErratumK2Base ↦ Real.sqrt (4 + y 0 ^ 2 + y 1 ^ 2)) p e₀ = _
    rw [hsqrt.fderiv]
    simp [e₀, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, hp_val, show p 0 = 1 from rfl] at h1
  have hpos : (0 : ℝ) < (1 / (2 * Real.sqrt 5)) * (2 * 1) := by positivity
  linarith

private lemma erratumK2_tripleTangentEquiv_apply (q : ErratumK2M)
    (ξ : TangentSpace erratumK2I q) : tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

private abbrev erratumK2ToDom {q : ErratumK2M} (ξ : TangentSpace erratumK2I q) : ErratumK2Domain :=
  (ξ.1, (ξ.2.1, ξ.2.2))

/-- Smoothness (`C^∞`) of `erratumK2Embedding`. -/
theorem erratumK2_contMDiff :
    ContMDiff erratumK2I erratumK2AmbI ∞ erratumK2Embedding :=
  erratumK2RawMap_contDiff.contMDiff.comp <| contMDiff_fst.prodMk_space
    ((contMDiff_fst.comp contMDiff_snd).prodMk_space
      ((contMDiff_subtype_val (U := erratumK2Fiber2Open)).comp (contMDiff_snd.comp contMDiff_snd)))

private lemma erratumK2_hasMFDerivAt_toDom (q : ErratumK2M) :
    HasMFDerivAt erratumK2I 𝓘(ℝ, ErratumK2Domain)
      (fun y : ErratumK2M ↦ (y.1, (y.2.1, y.2.2.1))) q
      (ContinuousLinearMap.id ℝ ErratumK2Domain) := by
  have hsnd := hasMFDerivAt_snd (I := erratumK2BaseI)
    (I' := erratumK2Fiber1I.prod erratumK2Fiber2I) q
  have h := (hasMFDerivAt_fst (I := erratumK2BaseI)
      (I' := erratumK2Fiber1I.prod erratumK2Fiber2I) q).prodMk
    (((hasMFDerivAt_fst (I := erratumK2Fiber1I) (I' := erratumK2Fiber2I) q.2).comp q hsnd).prodMk
      ((erratumK2_hasMFDerivAt_subtype_val q.2.2).comp q
        ((hasMFDerivAt_snd (I := erratumK2Fiber1I) (I' := erratumK2Fiber2I) q.2).comp q hsnd)))
  have hclm : ∀ (f' : TangentSpace erratumK2I q →L[ℝ]
      TangentSpace 𝓘(ℝ, ErratumK2Domain) (q.1, (q.2.1, q.2.2.1))),
      HasMFDerivAt erratumK2I 𝓘(ℝ, ErratumK2Domain)
        (fun y : ErratumK2M ↦ (y.1, (y.2.1, y.2.2.1))) q f' → (∀ v, f' v = v) →
      HasMFDerivAt erratumK2I 𝓘(ℝ, ErratumK2Domain)
        (fun y : ErratumK2M ↦ (y.1, (y.2.1, y.2.2.1))) q
        (ContinuousLinearMap.id ℝ ErratumK2Domain) := fun f' hf' heq ↦
    (ContinuousLinearMap.ext heq : f' = ContinuousLinearMap.id ℝ ErratumK2Domain) ▸ hf'
  exact hclm _ h fun _ ↦ rfl

private lemma erratumK2_fromTangentSpace_mfderiv (q : ErratumK2M)
    (ξ : TangentSpace erratumK2I q) :
    NormedSpace.fromTangentSpace (erratumK2Embedding q)
        (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q ξ) =
      ((erratumK2ToDom ξ).1 0) • erratumK2RawU (q.1, (q.2.1, q.2.2.1)) +
      ((erratumK2ToDom ξ).1 1) • erratumK2RawV (q.1, (q.2.1, q.2.2.1)) +
      ((erratumK2ToDom ξ).2.1 0) • erratumK2RawX (q.1, (q.2.1, q.2.2.1)) +
      ((erratumK2ToDom ξ).2.2 0) • erratumK2RawZ1 (q.1, (q.2.1, q.2.2.1)) +
      ((erratumK2ToDom ξ).2.2 1) • erratumK2RawZ2 (q.1, (q.2.1, q.2.2.1)) := by
  have hraw : DifferentiableAt ℝ erratumK2RawMap (q.1, (q.2.1, q.2.2.1)) :=
    erratumK2RawMap_contDiff.differentiable (by simp) _
  have htot := hraw.mdifferentiableAt.hasMFDerivAt.comp q (erratumK2_hasMFDerivAt_toDom q)
  change NormedSpace.fromTangentSpace (erratumK2Embedding q) (mfderiv erratumK2I erratumK2AmbI
    (erratumK2RawMap ∘ fun y : ErratumK2M ↦ (y.1, (y.2.1, y.2.2.1))) q ξ) = _
  rw [htot.mfderiv]
  change NormedSpace.fromTangentSpace (erratumK2Embedding q)
      (mfderiv 𝓘(ℝ, ErratumK2Domain) erratumK2AmbI erratumK2RawMap
        (q.1, (q.2.1, q.2.2.1)) (erratumK2ToDom ξ)) = _
  rw [mfderiv_eq_fderiv]
  exact erratumK2RawMap_fderiv_apply (q.1, (q.2.1, q.2.2.1)) (erratumK2ToDom ξ)

/-- `erratumK2Embedding` is a `C²` isometric immersion of `M_T ×_{f₁} M_⊥ ×₁ M_θ` into `ℂ⁸`. -/
theorem erratumK2_isIsometricImmersion :
    let _ := erratumK2RiemannianBundle
    IsIsometricImmersion erratumK2I erratumK2AmbI 2 erratumK2Embedding := by
  let _ := erratumK2Fiber2Bundle; let _ := erratumK2RiemannianBundle
  have hiso : ∀ (q : ErratumK2M) (ξ η : TangentSpace erratumK2I q),
      inner ℝ (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q ξ)
        (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    let y : ErratumK2Domain := (q.1, (q.2.1, q.2.2.1))
    obtain ⟨hUU, hVV, hXX, h11, h22, hUV, hUX, hU1, hU2, hVX, hV1, hV2, hX1, hX2, h12⟩ :=
      erratumK2Raw_frame_inner y
    have hs {a b : ErratumK2Amb} (h : inner ℝ a b = 0) : inner ℝ b a = 0 :=
      (real_inner_comm a b).trans h
    have hlin : ∀ (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
        inner ℝ (a₁ • erratumK2RawU y + a₂ • erratumK2RawV y + a₃ • erratumK2RawX y +
            a₄ • erratumK2RawZ1 y + a₅ • erratumK2RawZ2 y)
          (b₁ • erratumK2RawU y + b₂ • erratumK2RawV y + b₃ • erratumK2RawX y +
            b₄ • erratumK2RawZ1 y + b₅ • erratumK2RawZ2 y) =
          (a₁ * b₁ + a₂ * b₂) + (4 + y.1 0 ^ 2 + y.1 1 ^ 2) * (a₃ * b₃) +
            (4 * (a₄ * b₄) + 6 * Real.cos (y.2.2 0) ^ 2 * (a₅ * b₅)) := by
      intro a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hUU, hVV, hXX, h11, h22, hUV, hUX, hU1, hU2, hVX, hV1, hV2, hX1, hX2,
        h12, hs hUV, hs hUX, hs hU1, hs hU2, hs hVX, hs hV1, hs hV2, hs hX1, hs hX2, hs h12]
      ring
    change inner ℝ (NormedSpace.fromTangentSpace (erratumK2Embedding q)
        (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q ξ))
      (NormedSpace.fromTangentSpace (erratumK2Embedding q)
        (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q η)) = inner ℝ ξ η
    rw [erratumK2_fromTangentSpace_mfderiv q ξ, erratumK2_fromTangentSpace_mfderiv q η]
    dsimp only [y] at hlin
    rw [hlin, erratumK2_isBiwarpedProduct.inner_eq, erratumK2_tripleTangentEquiv_apply,
      erratumK2_tripleTangentEquiv_apply, erratumK2Fiber2_inner]
    have hf1_sq : erratumK2_f₁ q.1 ^ 2 = 4 + q.1 0 ^ 2 + q.1 1 ^ 2 := Real.sq_sqrt (by positivity)
    have h0 : inner ℝ (erratumK2ToDom ξ).1 (erratumK2ToDom η).1 =
        (erratumK2ToDom ξ).1 0 * (erratumK2ToDom η).1 0 +
          (erratumK2ToDom ξ).1 1 * (erratumK2ToDom η).1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h1 : inner ℝ (erratumK2ToDom ξ).2.1 (erratumK2ToDom η).2.1 =
        (erratumK2ToDom ξ).2.1 0 * (erratumK2ToDom η).2.1 0 := by
      simp [PiLp.inner_apply, mul_comm]
    change _ = inner ℝ (erratumK2ToDom ξ).1 (erratumK2ToDom η).1 +
        erratumK2_f₁ q.1 ^ 2 * inner ℝ (erratumK2ToDom ξ).2.1 (erratumK2ToDom η).2.1 +
      1 ^ 2 * (4 * ((erratumK2ToDom ξ).2.2 0 * (erratumK2ToDom η).2.2 0) +
        6 * Real.cos (q.2.2.1 0) ^ 2 * ((erratumK2ToDom ξ).2.2 1 * (erratumK2ToDom η).2.2 1))
    rw [h0, h1, hf1_sq]; dsimp only [y]; ring
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨erratumK2_contMDiff.of_le (by simp), hiso⟩

/-- Slant angle function `θ(z₁) = arccos(√(2/3) sin z₁)` on `ErratumK2M`. -/
@[expose] def erratumK2SlantAngle (q : ErratumK2M) : ℝ :=
  Real.arccos (Real.sqrt (2 / 3) * Real.sin (q.2.2.1 0))

private lemma erratumK2_slantTanOp_fiber2 (q : ErratumK2M) (a b : ℝ) :
    let _ := erratumK2RiemannianBundle
    slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion erratumK2J q
      ((0 : TangentSpace erratumK2BaseI q.1),
        ((0 : TangentSpace erratumK2Fiber1I q.2.1),
          (WithLp.toLp 2 ![a, b] : TangentSpace erratumK2Fiber2I q.2.2))) =
    ((0 : TangentSpace erratumK2BaseI q.1),
      ((0 : TangentSpace erratumK2Fiber1I q.2.1),
        (WithLp.toLp 2 ![b * Real.sin (q.2.2.1 0) * Real.cos (q.2.2.1 0),
          -(2 / 3) * a * (Real.sin (q.2.2.1 0) / Real.cos (q.2.2.1 0))] :
          TangentSpace erratumK2Fiber2I q.2.2))) := by
  intro _; let _ := erratumK2Fiber2Bundle; let z₁ := q.2.2.1 0
  have hcos_pos : 0 < Real.cos z₁ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) q.2.2.2.1,
      q.2.2.2.2⟩
  let v : TangentSpace erratumK2I q :=
    ((0 : TangentSpace erratumK2BaseI q.1), ((0 : TangentSpace erratumK2Fiber1I q.2.1),
      (WithLp.toLp 2 ![a, b] : TangentSpace erratumK2Fiber2I q.2.2)))
  let Tv : TangentSpace erratumK2I q :=
    ((0 : TangentSpace erratumK2BaseI q.1), ((0 : TangentSpace erratumK2Fiber1I q.2.1),
      (WithLp.toLp 2 ![b * Real.sin z₁ * Real.cos z₁,
        -(2 / 3) * a * (Real.sin z₁ / Real.cos z₁)] : TangentSpace erratumK2Fiber2I q.2.2)))
  change slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion erratumK2J q v = Tv
  apply ext_inner_right ℝ; intro η
  let y : ErratumK2Domain := (q.1, (q.2.1, q.2.2.1))
  let η₂ : EuclideanSpace ℝ (Fin 2) := (erratumK2ToDom η).2.2
  have hlhs : inner ℝ
      (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion erratumK2J q v) η =
      4 * Real.sin z₁ * Real.cos z₁ * (b * η₂ 0 - a * η₂ 1) := by
    have hsum := mfderiv_slantTanOp_add_slantNormOp erratumK2I erratumK2AmbI
      erratumK2_isIsometricImmersion erratumK2J q v
    have horth := inner_slantNormOp_mfderiv_eq_zero erratumK2I erratumK2AmbI
      erratumK2_isIsometricImmersion erratumK2J q v η
    obtain ⟨_, _, _, _, _, h1U, h1V, h1X, h11, h12, h2U, h2V, h2X, h21, h22⟩ :=
      erratumK2Raw_J_frame_inner y
    rw [← erratumK2_isIsometricImmersion.inner_mfderiv q, eq_sub_of_add_eq hsum, inner_sub_left,
      horth, sub_zero]
    change inner ℝ (NormedSpace.fromTangentSpace (erratumK2Embedding q)
        (erratumK2J (erratumK2Embedding q)
          (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q v)))
      (NormedSpace.fromTangentSpace (erratumK2Embedding q)
        (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q η)) = _
    rw [erratumK2J_apply, erratumK2_fromTangentSpace_mfderiv q v,
      erratumK2_fromTangentSpace_mfderiv q η]
    have hv_dom : erratumK2ToDom v = (0, (0, WithLp.toLp 2 ![a, b])) := rfl
    rw [hv_dom]
    simp only [PiLp.zero_apply, zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_add]
    rw [smul_comm Complex.I, smul_comm Complex.I]
    dsimp only [y] at h1U h1V h1X h11 h12 h2U h2V h2X h21 h22
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h1U, h1V, h1X, h11, h12, h2U, h2V, h2X, h21, h22]
    change _ = 4 * Real.sin z₁ * Real.cos z₁ * (b * η₂ 0 - a * η₂ 1)
    dsimp only [z₁, η₂]; ring
  have hrhs : inner ℝ Tv η = 4 * Real.sin z₁ * Real.cos z₁ * (b * η₂ 0 - a * η₂ 1) := by
    rw [erratumK2_isBiwarpedProduct.inner_eq, erratumK2_tripleTangentEquiv_apply,
      erratumK2_tripleTangentEquiv_apply, erratumK2Fiber2_inner]
    dsimp only [Tv]
    simp only [inner_zero_left, mul_zero, add_zero, zero_add, one_pow, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change 4 * (b * Real.sin z₁ * Real.cos z₁ * η₂ 0) +
      6 * Real.cos z₁ ^ 2 * (-(2 / 3) * a * (Real.sin z₁ / Real.cos z₁) * η₂ 1) = _
    field_simp [hcos_pos.ne']; ring
  exact hlhs.trans hrhs.symm

private lemma erratumK2_slantNormOp_fiber2 (q : ErratumK2M) (a b : ℝ) :
    let _ := erratumK2RiemannianBundle
    NormedSpace.fromTangentSpace (erratumK2Embedding q)
      (slantNormOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion erratumK2J q
        ((0 : TangentSpace erratumK2BaseI q.1),
          ((0 : TangentSpace erratumK2Fiber1I q.2.1),
            (WithLp.toLp 2 ![a, b] : TangentSpace erratumK2Fiber2I q.2.2)))) =
      a • (Complex.I • erratumK2RawZ1 (q.1, (q.2.1, q.2.2.1))) +
        b • (Complex.I • erratumK2RawZ2 (q.1, (q.2.1, q.2.2.1))) -
        ((b * Real.sin (q.2.2.1 0) * Real.cos (q.2.2.1 0)) •
            erratumK2RawZ1 (q.1, (q.2.1, q.2.2.1)) +
          (-(2 / 3) * a * (Real.sin (q.2.2.1 0) / Real.cos (q.2.2.1 0))) •
            erratumK2RawZ2 (q.1, (q.2.1, q.2.2.1))) := by
  intro _
  let v : TangentSpace erratumK2I q := ((0 : TangentSpace erratumK2BaseI q.1),
    ((0 : TangentSpace erratumK2Fiber1I q.2.1),
      (WithLp.toLp 2 ![a, b] : TangentSpace erratumK2Fiber2I q.2.2)))
  let Tv : TangentSpace erratumK2I q := ((0 : TangentSpace erratumK2BaseI q.1),
    ((0 : TangentSpace erratumK2Fiber1I q.2.1),
      (WithLp.toLp 2 ![b * Real.sin (q.2.2.1 0) * Real.cos (q.2.2.1 0),
        -(2 / 3) * a * (Real.sin (q.2.2.1 0) / Real.cos (q.2.2.1 0))] :
        TangentSpace erratumK2Fiber2I q.2.2)))
  have hTv : slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion erratumK2J q v =
      Tv := erratumK2_slantTanOp_fiber2 q a b
  have hsub := eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp erratumK2I erratumK2AmbI
    erratumK2_isIsometricImmersion erratumK2J q v)
  change NormedSpace.fromTangentSpace (erratumK2Embedding q)
      (slantNormOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion erratumK2J q v) = _
  rw [hsub, hTv, map_sub, erratumK2J_apply,
    erratumK2_fromTangentSpace_mfderiv q v, erratumK2_fromTangentSpace_mfderiv q Tv]
  rw [show erratumK2ToDom v = (0, (0, WithLp.toLp 2 ![a, b])) from rfl,
    show erratumK2ToDom Tv = (0, (0, WithLp.toLp 2
      ![b * Real.sin (q.2.2.1 0) * Real.cos (q.2.2.1 0),
        -(2 / 3) * a * (Real.sin (q.2.2.1 0) / Real.cos (q.2.2.1 0))])) from rfl]
  simp only [PiLp.zero_apply, zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_add]; rw [smul_comm Complex.I, smul_comm Complex.I]

private lemma erratumK2_mem_base (q : ErratumK2M) (u : TangentSpace erratumK2BaseI q.1) :
    ((u, ((0 : TangentSpace erratumK2Fiber1I q.2.1), (0 : TangentSpace erratumK2Fiber2I q.2.2))) :
      TangentSpace erratumK2I q) ∈
      baseDistribution (I₀ := erratumK2BaseI) (I₁ := erratumK2Fiber1I)
        (I₂ := erratumK2Fiber2I) q :=
  ⟨congrArg (fun t ↦ t.2.1) (erratumK2_tripleTangentEquiv_apply q _),
   congrArg (fun t ↦ t.2.2) (erratumK2_tripleTangentEquiv_apply q _)⟩

private lemma erratumK2_mem_fiber1 (q : ErratumK2M) (x : TangentSpace erratumK2Fiber1I q.2.1) :
    (((0 : TangentSpace erratumK2BaseI q.1),
      (x, (0 : TangentSpace erratumK2Fiber2I q.2.2))) : TangentSpace erratumK2I q) ∈
      fiber₁Distribution (I₀ := erratumK2BaseI) (I₁ := erratumK2Fiber1I)
        (I₂ := erratumK2Fiber2I) q :=
  ⟨congrArg (fun t ↦ t.1) (erratumK2_tripleTangentEquiv_apply q _),
   congrArg (fun t ↦ t.2.2) (erratumK2_tripleTangentEquiv_apply q _)⟩

private lemma erratumK2_mem_fiber2 (q : ErratumK2M) (z : TangentSpace erratumK2Fiber2I q.2.2) :
    (((0 : TangentSpace erratumK2BaseI q.1),
      ((0 : TangentSpace erratumK2Fiber1I q.2.1), z)) : TangentSpace erratumK2I q) ∈
      fiber₂Distribution (I₀ := erratumK2BaseI) (I₁ := erratumK2Fiber1I)
        (I₂ := erratumK2Fiber2I) q :=
  ⟨congrArg (fun t ↦ t.1) (erratumK2_tripleTangentEquiv_apply q _),
   congrArg (fun t ↦ t.2.1) (erratumK2_tripleTangentEquiv_apply q _)⟩

/-- Generalized `J`-induced submanifold structure of order 1 on `ErratumK2M → ℂ⁸`. -/
@[expose] def erratumK2_generalizedJInduced :
    let _ := erratumK2RiemannianBundle
    GeneralizedJInducedOrderOne erratumK2_isIsometricImmersion erratumK2J :=
  let _ := erratumK2Fiber2Bundle
  let _ := erratumK2RiemannianBundle
  { distT := baseDistribution
    distPerp := fiber₁Distribution
    distTheta := fiber₂Distribution
    slantAngle := erratumK2SlantAngle
    distT_holomorphic := by
      rw [isHolomorphicDist_iff]
      intro q ξ ⟨hξ1, hξ2⟩
      simp only [erratumK2_tripleTangentEquiv_apply] at hξ1 hξ2
      have hξ1' : (erratumK2ToDom ξ).2.1 = 0 := hξ1
      have hξ2' : (erratumK2ToDom ξ).2.2 = 0 := hξ2
      let η : TangentSpace erratumK2I q :=
        (WithLp.toLp 2 ![-(erratumK2ToDom ξ).1 1, (erratumK2ToDom ξ).1 0], (0, 0))
      refine ⟨η, erratumK2_mem_base q _, ?_⟩
      apply (NormedSpace.fromTangentSpace (erratumK2Embedding q)).injective
      rw [erratumK2J_apply, erratumK2_fromTangentSpace_mfderiv q ξ,
        erratumK2_fromTangentSpace_mfderiv q η, hξ1', hξ2']
      have hη_dom : erratumK2ToDom η =
          (WithLp.toLp 2 ![-(erratumK2ToDom ξ).1 1, (erratumK2ToDom ξ).1 0], (0, 0)) := rfl
      rw [hη_dom]
      have hIU : Complex.I • erratumK2RawU (q.1, (q.2.1, q.2.2.1)) =
          erratumK2RawV (q.1, (q.2.1, q.2.2.1)) := rfl
      have hIV : Complex.I • erratumK2RawV (q.1, (q.2.1, q.2.2.1)) =
          -erratumK2RawU (q.1, (q.2.1, q.2.2.1)) := by
        rw [erratumK2RawV, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [PiLp.zero_apply, zero_smul, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [smul_add, smul_comm Complex.I, smul_comm Complex.I, hIU, hIV]; module
    distPerp_totallyReal := by
      rw [isTotallyRealDist_iff]
      intro q ξ ⟨hξ0, hξ2⟩
      simp only [erratumK2_tripleTangentEquiv_apply] at hξ0 hξ2
      have hξ0' : (erratumK2ToDom ξ).1 = 0 := hξ0
      have hξ2' : (erratumK2ToDom ξ).2.2 = 0 := hξ2
      rw [mem_normalSpace_iff]
      intro η
      change inner ℝ (NormedSpace.fromTangentSpace (erratumK2Embedding q)
          (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q η))
        (NormedSpace.fromTangentSpace (erratumK2Embedding q)
          (erratumK2J (erratumK2Embedding q)
            (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding q ξ))) = 0
      rw [erratumK2J_apply, erratumK2_fromTangentSpace_mfderiv q η,
        erratumK2_fromTangentSpace_mfderiv q ξ, hξ0', hξ2']
      obtain ⟨hXU, hXV, hXX, hX1, hX2, _⟩ := erratumK2Raw_J_frame_inner (q.1, (q.2.1, q.2.2.1))
      simp only [PiLp.zero_apply, zero_smul, zero_add, add_zero]
      rw [smul_comm Complex.I, real_inner_comm]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hXU, hXV, hXX, hX1, hX2, mul_zero, add_zero]
    distTheta_pointwiseSlant := by
      rw [isPointwiseSlantDist_iff]
      intro q ξ ⟨hξ0, hξ1⟩
      simp only [erratumK2_tripleTangentEquiv_apply] at hξ0 hξ1
      have hξ0' : (erratumK2ToDom ξ).1 = 0 := hξ0
      have hξ1' : (erratumK2ToDom ξ).2.1 = 0 := hξ1
      let z₁ := q.2.2.1 0
      have hcos_pos : 0 < Real.cos z₁ :=
        Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) q.2.2.2.1,
          q.2.2.2.2⟩
      have hsin_pos : 0 < Real.sin z₁ :=
        Real.sin_pos_of_pos_of_lt_pi q.2.2.2.1 (lt_trans q.2.2.2.2 (half_lt_self Real.pi_pos))
      let ξ₂ : EuclideanSpace ℝ (Fin 2) := (erratumK2ToDom ξ).2.2
      have hξ_eq : ξ =
          ((0 : TangentSpace erratumK2BaseI q.1), ((0 : TangentSpace erratumK2Fiber1I q.2.1),
            (WithLp.toLp 2 ![ξ₂ 0, ξ₂ 1] : TangentSpace erratumK2Fiber2I q.2.2))) :=
        Prod.ext hξ0 (Prod.ext hξ1 (PiLp.ext fun i ↦ by fin_cases i <;> rfl))
      have hT1 := (congrArg (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
        erratumK2J q) hξ_eq).trans (erratumK2_slantTanOp_fiber2 q (ξ₂ 0) (ξ₂ 1))
      have hT2 := (congrArg (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
        erratumK2J q) hT1).trans (erratumK2_slantTanOp_fiber2 q _ _)
      have hcos_th : Real.cos (erratumK2SlantAngle q) = Real.sqrt (2 / 3) * Real.sin z₁ := by
        apply Real.cos_arccos
        · have h0 : 0 ≤ Real.sqrt (2 / 3) * Real.sin z₁ :=
            mul_nonneg (Real.sqrt_nonneg _) hsin_pos.le
          linarith
        · have h1 : Real.sqrt (2 / 3) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
          nlinarith [Real.sqrt_nonneg (2 / 3), hsin_pos, Real.sin_le_one z₁]
      have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      rw [hT2, hcos_th]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : ErratumK2Base) = -(Real.sqrt (2 / 3) * Real.sin z₁) ^ 2 • (erratumK2ToDom ξ).1
        rw [hξ0', smul_zero]
      · change (0 : ErratumK2Fiber1) =
          -(Real.sqrt (2 / 3) * Real.sin z₁) ^ 2 • (erratumK2ToDom ξ).2.1
        rw [hξ1', smul_zero]
      · apply PiLp.ext; intro i
        change (WithLp.toLp 2 ![
          (-(2 / 3) * ξ₂ 0 * (Real.sin z₁ / Real.cos z₁)) * Real.sin z₁ * Real.cos z₁,
          -(2 / 3) * (ξ₂ 1 * Real.sin z₁ * Real.cos z₁) * (Real.sin z₁ / Real.cos z₁)] :
          EuclideanSpace ℝ (Fin 2)) i =
          (-(Real.sqrt (2 / 3) * Real.sin z₁) ^ 2 • (ξ.2.2 : EuclideanSpace ℝ (Fin 2))) i
        rw [PiLp.smul_apply, smul_eq_mul, mul_pow, hsq23]
        have hcos' : Real.cos (q.2.2.1 0) ≠ 0 := hcos_pos.ne'
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; dsimp only [z₁, ξ₂]
          field_simp [hcos']
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; dsimp only [z₁, ξ₂]
          field_simp [hcos']
    orthogonal_T_perp := fun _ _ _ hu hv ↦
      erratumK2_isBiwarpedProduct.inner_eq_zero_of_base_fiber₁ hu hv
    orthogonal_T_theta := fun _ _ _ hu hv ↦
      erratumK2_isBiwarpedProduct.inner_eq_zero_of_base_fiber₂ hu hv
    orthogonal_perp_theta := fun _ _ _ hu hv ↦
      erratumK2_isBiwarpedProduct.inner_eq_zero_of_fiber₁_fiber₂ hu hv
    sup_eq_top := by
      intro q; ext ξ; simp only [Submodule.mem_sup, Submodule.mem_top]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨((erratumK2ToDom ξ).1, (0, 0)) +
          (0, ((erratumK2ToDom ξ).2.1, 0)),
        ⟨_, erratumK2_mem_base q _, _, erratumK2_mem_fiber1 q _, rfl⟩,
        (0, (0, (erratumK2ToDom ξ).2.2)), erratumK2_mem_fiber2 q _,
        Prod.ext (by change ξ.1 + 0 + 0 = ξ.1; simp) (Prod.ext
          (by change 0 + ξ.2.1 + 0 = ξ.2.1; simp) (by change 0 + 0 + ξ.2.2 = ξ.2.2; simp))⟩⟩ }

private def erratumK2_z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 4, 0]

private lemma erratumK2_z0_mem : erratumK2_z0 ∈ erratumK2Fiber2Open := by
  change 0 < erratumK2_z0 0 ∧ erratumK2_z0 0 < Real.pi / 2
  simp only [erratumK2_z0, Matrix.cons_val_zero]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- Distinguished basepoint `q₀ = ((0, 0), (0, (π / 4, 0))) ∈ ErratumK2M`. -/
def erratumK2_q0 : ErratumK2M := (0, (0, ⟨erratumK2_z0, erratumK2_z0_mem⟩))

/-- `erratumK2_generalizedJInduced` is proper (`𝒟^T ≠ {0}`, `𝒟^⊥ ≠ {0}`, `θ ∈ (0, π / 2)`). -/
theorem erratumK2_isProper :
    let _ := erratumK2RiemannianBundle
    GeneralizedJInducedOrderOne.IsProper erratumK2_generalizedJInduced := by
  let _ := erratumK2RiemannianBundle
  refine ⟨⟨erratumK2_q0, fun hbot ↦ ?_⟩, ⟨erratumK2_q0, fun hbot ↦ ?_⟩, fun q ↦ ?_⟩
  · let v₀ : TangentSpace erratumK2I erratumK2_q0 := (WithLp.toLp 2 ![1, 0], (0, 0))
    have hv₀ : v₀ = 0 := (Submodule.mem_bot ℝ).mp
      (by rw [← hbot]; exact erratumK2_mem_base erratumK2_q0 (WithLp.toLp 2 ![1, 0]))
    have h0 : (1 : ℝ) = 0 :=
      congrArg (fun t : TangentSpace erratumK2I erratumK2_q0 ↦ (erratumK2ToDom t).1 0) hv₀
    norm_num at h0
  · let w₀ : TangentSpace erratumK2I erratumK2_q0 := (0, (WithLp.toLp 2 ![1], 0))
    have hw₀ : w₀ = 0 := (Submodule.mem_bot ℝ).mp
      (by rw [← hbot]; exact erratumK2_mem_fiber1 erratumK2_q0 (WithLp.toLp 2 ![1]))
    have h0 : (1 : ℝ) = 0 :=
      congrArg (fun t : TangentSpace erratumK2I erratumK2_q0 ↦ (erratumK2ToDom t).2.1 0) hw₀
    norm_num at h0
  · change 0 < erratumK2SlantAngle q ∧ erratumK2SlantAngle q < Real.pi / 2
    dsimp only [erratumK2SlantAngle]
    have hsin : 0 < Real.sin (q.2.2.1 0) :=
      Real.sin_pos_of_pos_of_lt_pi q.2.2.2.1 (lt_trans q.2.2.2.2 (half_lt_self Real.pi_pos))
    have h1 : Real.sqrt (2 / 3) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
    have hsin_le := Real.sin_le_one (q.2.2.1 0)
    exact ⟨Real.arccos_pos.mpr (by nlinarith [Real.sqrt_nonneg (2 / 3), hsin, hsin_le]),
      Real.arccos_lt_pi_div_two.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hsin)⟩

end BiwarpedStructure

section Counterexample

private lemma erratumK2_extend_eq_const (q₀ : ErratumK2M) (w : TangentSpace erratumK2I q₀) :
    ∀ᶠ q in 𝓝 q₀, (FiberBundle.extend ErratumK2Domain w q : ErratumK2Domain) = w := by
  have htriv : ∀ q : ErratumK2M,
      trivializationAt ErratumK2Domain (TangentSpace erratumK2I) q₀
        ⟨q, (w : TangentSpace erratumK2I q)⟩ = (q, w) := by
    intro q; rw [TangentBundle.trivializationAt_apply]
    have hev₂ : (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) q.2.2).symm) =ᶠ[𝓝 q.2.2.1]
        id := (erratumK2Fiber2Open.chartAt_subtype_val_symm_eventuallyEq (x := q.2.2)).symm
    have hext : extChartAt erratumK2I q₀ ∘ (extChartAt erratumK2I q).symm =ᶠ[𝓝
        (extChartAt erratumK2I q q)] id := by
      filter_upwards [(continuousAt_snd.comp continuousAt_snd).tendsto.eventually hev₂]
        with y hy
      exact Prod.ext rfl (Prod.ext rfl hy)
    have hfderiv : fderivWithin ℝ (extChartAt erratumK2I q₀ ∘ (extChartAt erratumK2I q).symm)
        (Set.range erratumK2I) (extChartAt erratumK2I q q) =
        ContinuousLinearMap.id ℝ ErratumK2Domain := by
      have hrange : Set.range erratumK2I = Set.univ := by simp
      rw [hrange, fderivWithin_univ, hext.fderiv_eq, fderiv_id]
    dsimp only [TotalSpace.proj]; erw [hfderiv]; rfl
  filter_upwards [(trivializationAt ErratumK2Domain
      (TangentSpace erratumK2I) q₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt ErratumK2Domain (TangentSpace erratumK2I) q₀)]
    with q hq
  rw [congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm (I := erratumK2I) (x := q₀) w) q]
  have hs := (trivializationAt ErratumK2Domain (TangentSpace erratumK2I) q₀).symm_apply_apply_mk
    hq (w : TangentSpace erratumK2I q)
  rw [htriv q] at hs; exact hs

private lemma erratumK2_sff_inner_normal
    (instR : RiemannianBundle (fun q : ErratumK2M ↦ TangentSpace erratumK2I q))
    (instCR : let _ := instR; IsContMDiffRiemannianBundle erratumK2I ∞ ErratumK2Domain
      (fun q : ErratumK2M ↦ TangentSpace erratumK2I q))
    (q₀ : ErratumK2M) (u w : TangentSpace erratumK2I q₀)
    (ξ : TangentSpace erratumK2AmbI (erratumK2Embedding q₀))
    (hξ : ξ ∈ normalSpace erratumK2I erratumK2AmbI erratumK2Embedding q₀) :
    let _ := instR
    inner ℝ (manifoldSecondFundamentalForm erratumK2I erratumK2AmbI erratumK2Embedding q₀ u w) ξ =
      inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ erratumK2RawMap y (erratumK2ToDom w))
        (q₀.1, (q₀.2.1, q₀.2.2.1)) (erratumK2ToDom u)) ξ := by
  intro _; let _ := instCR; let V := FiberBundle.extend ErratumK2Domain w
  have hV := FiberBundle.mdifferentiableAt_extend erratumK2I ErratumK2Domain w
  have hV0 : V q₀ = w := FiberBundle.extend_apply_self ErratumK2Domain w
  have hsff := manifoldSecondFundamentalForm_eq_of_section (I_M := erratumK2I)
    (I_N := erratumK2AmbI) (erratumK2_contMDiff.of_le (by simp) q₀) hV u
  dsimp only [V] at hV0; rw [hV0] at hsff
  have hproj (a : TangentSpace erratumK2AmbI (erratumK2Embedding q₀)) :
      inner ℝ ((LinearMap.range (mfderiv erratumK2I erratumK2AmbI
        erratumK2Embedding q₀).toLinearMap)ᗮ.starProjection a) ξ = inner ℝ a ξ := by
    have h0 := Submodule.inner_left_of_mem_orthogonal hξ
      (Submodule.sub_starProjection_mem_orthogonal a)
    rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
  rw [hsff, hproj]
  have hcoord := continuousLinearMapAt_ambientCovDerivAlong (I_M := erratumK2I)
    (I_N := erratumK2AmbI) (erratumK2_contMDiff.of_le (by simp) q₀) hV u
  set e_N := trivializationAt ErratumK2Amb (TangentSpace erratumK2AmbI) (erratumK2Embedding q₀)
  set ψ : ErratumK2M → ErratumK2Amb :=
    ↑(extChartAt erratumK2AmbI (erratumK2Embedding q₀)) ∘ erratumK2Embedding
  have hchr : christoffelMap (Module.finBasis ℝ ErratumK2Amb)
      ((leviCivitaConnection erratumK2AmbI ErratumK2Amb).isCovariantDerivativeOn
        (s := e_N.baseSet))
      (erratumK2Embedding q₀) (mvfderiv erratumK2I ψ q₀ (V q₀)) (mvfderiv erratumK2I ψ q₀ u) = 0 :=
    erratumK2Amb_christoffelMap_eq_zero (erratumK2Embedding q₀) _ _
  have hcoord0 : e_N.continuousLinearMapAt ℝ (erratumK2Embedding q₀)
        (ambientCovDerivAlong erratumK2I erratumK2AmbI erratumK2Embedding V q₀ u) =
      mvfderiv erratumK2I (fun y ↦ mvfderiv erratumK2I ψ y (V y)) q₀ u :=
    hcoord.trans (by rw [hchr, add_zero])
  have heN (v : TangentSpace erratumK2AmbI (erratumK2Embedding q₀)) :
      e_N.continuousLinearMapAt ℝ (erratumK2Embedding q₀) v =
        NormedSpace.fromTangentSpace (erratumK2Embedding q₀) v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _)]
    change (mfderiv erratumK2AmbI erratumK2AmbI id (erratumK2Embedding q₀)) v = _
    rw [mfderiv_id]; rfl
  have hψ : ψ = erratumK2Embedding := rfl
  have hev_eq : (fun q ↦ mvfderiv erratumK2I erratumK2Embedding q (V q)) =ᶠ[𝓝 q₀]
      fun q ↦ fderiv ℝ erratumK2RawMap (q.1, (q.2.1, q.2.2.1)) (erratumK2ToDom w) := by
    filter_upwards [erratumK2_extend_eq_const q₀ w] with q hq
    rw [mvfderiv_apply_eq_mfderiv_apply]
    have h1 := erratumK2_fromTangentSpace_mfderiv q (V q)
    rw [show erratumK2ToDom (V q) = erratumK2ToDom w from hq] at h1
    exact h1.trans (erratumK2RawMap_fderiv_apply (q.1, (q.2.1, q.2.2.1)) (erratumK2ToDom w)).symm
  have hf_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ erratumK2RawMap y (erratumK2ToDom w))
      (q₀.1, (q₀.2.1, q₀.2.2.1)) :=
    ((erratumK2RawMap_contDiff.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const).differentiable (by simp) _
  have hcomp := hf_diff.mdifferentiableAt.hasMFDerivAt.comp q₀ (erratumK2_hasMFDerivAt_toDom q₀)
  have hval : NormedSpace.fromTangentSpace (erratumK2Embedding q₀)
        (ambientCovDerivAlong erratumK2I erratumK2AmbI erratumK2Embedding V q₀ u) =
      fderiv ℝ (fun y ↦ fderiv ℝ erratumK2RawMap y (erratumK2ToDom w))
        (q₀.1, (q₀.2.1, q₀.2.2.1)) (erratumK2ToDom u) := by
    rw [← heN, hcoord0, hψ, hev_eq.mvfderiv_eq]
    change NormedSpace.fromTangentSpace _ (mfderiv erratumK2I erratumK2AmbI
      ((fun y ↦ fderiv ℝ erratumK2RawMap y (erratumK2ToDom w)) ∘
        fun y : ErratumK2M ↦ (y.1, (y.2.1, y.2.2.1))) q₀ u) = _
    rw [hcomp.mfderiv]
    change NormedSpace.fromTangentSpace _ (mfderiv 𝓘(ℝ, ErratumK2Domain) erratumK2AmbI
      (fun y ↦ fderiv ℝ erratumK2RawMap y (erratumK2ToDom w))
      (q₀.1, (q₀.2.1, q₀.2.2.1)) (erratumK2ToDom u)) = _
    rw [mfderiv_eq_fderiv]; rfl
  exact congrArg (fun a ↦ inner ℝ a (NormedSpace.fromTangentSpace (erratumK2Embedding q₀) ξ)) hval

private lemma erratumK2_fderiv_rawZ2_at_q0 (v : ErratumK2Domain) :
    let y₀ : ErratumK2Domain := (0, (0, WithLp.toLp 2 ![Real.pi / 4, 0]))
    let Z_dom : ErratumK2Domain := (0, (0, WithLp.toLp 2 ![0, 1]))
    fderiv ℝ (fun y ↦ fderiv ℝ erratumK2RawMap y Z_dom) y₀ v =
      WithLp.toLp 2 ![0, 0, 0, ⟨-(v.2.1 0 + v.2.2 1), -(v.2.2 0)⟩, 0,
        ⟨Real.sqrt 2 * (v.2.1 0 - 2 * v.2.2 1), -(Real.sqrt 2 * v.2.2 0)⟩, 0, 0] := by
  intro y₀ Z_dom
  have hfun : (fun y ↦ fderiv ℝ erratumK2RawMap y Z_dom) = erratumK2RawZ2 := funext fun y ↦ by
    rw [erratumK2RawMap_fderiv_apply]; simp [Z_dom, PiLp.zero_apply]
  rw [hfun]; obtain ⟨_, _, hx, hz₁, hz₂⟩ := erratumK2_proj_hasFDerivAt y₀
  have hxz₂ := hx.add hz₂; have hmx2z₂ := hx.neg.add (hz₂.const_mul 2)
  have h0 := hasFDerivAt_const (𝕜 := ℝ) (E := ErratumK2Domain) (0 : ℂ) y₀
  have h3 := hasFDerivAt_mkC ((hz₁.cos.const_mul (Real.sqrt 2)).mul hxz₂.sin).neg
    ((hz₁.cos.const_mul (Real.sqrt 2)).mul hxz₂.cos)
  have h5 := hasFDerivAt_mkC ((hz₁.cos.const_mul 2).mul hmx2z₂.sin).neg
    ((hz₁.cos.const_mul 2).mul hmx2z₂.cos)
  have hf : HasFDerivAt erratumK2RawZ2 _ y₀ := hasFDerivAt_pi8 h0 h0 h0 h3 h0 h5 h0 h0
  rw [hf.fderiv]
  have hs4 := Real.sin_pi_div_four; have hc4 := Real.cos_pi_div_four
  have hy_x : y₀.2.1 0 = 0 := rfl; have hy_z1 : y₀.2.2 0 = Real.pi / 4 := rfl
  have hy_z2 : y₀.2.2 1 = 0 := rfl; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine clm_pi8_ext rfl rfl rfl ?_ rfl ?_ rfl rfl
  · (dsimp only; rw [vec8_3]; simp only [clmPair_apply, neg_apply, add_apply, smul_apply,
      erratumK2_dX_apply, erratumK2_dZ1_apply, erratumK2_dZ2_apply, smul_eq_mul, Pi.add_apply,
      hy_x, hy_z1, hy_z2, add_zero, Real.sin_zero, Real.cos_zero, hc4, hs4]; apply Complex.ext) <;>
      (dsimp; ring_nf; rw [hsq2]; ring)
  · (dsimp only; rw [vec8_5]; simp only [clmPair_apply, neg_apply, add_apply, smul_apply,
      erratumK2_dX_apply, erratumK2_dZ1_apply, erratumK2_dZ2_apply, smul_eq_mul, Pi.add_apply,
      Pi.neg_apply, hy_x, hy_z1, hy_z2, neg_zero, mul_zero, add_zero, Real.sin_zero, Real.cos_zero,
      hc4, hs4]; apply Complex.ext) <;> (dsimp; ring)

private lemma erratumK2_d_dx_Z1_at_q0 :
    let y₀ : ErratumK2Domain := (0, (0, WithLp.toLp 2 ![Real.pi / 4, 0]))
    let Y_dom : ErratumK2Domain := (0, (WithLp.toLp 2 ![1], 0))
    let W_dom : ErratumK2Domain := (0, (0, WithLp.toLp 2 ![1, 0]))
    fderiv ℝ (fun y ↦ fderiv ℝ erratumK2RawMap y W_dom) y₀ Y_dom =
      WithLp.toLp 2 ![0, 0, 0, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, Real.sqrt 2 / 2⟩,
        ⟨0, -(Real.sqrt 2 / 2)⟩, 0] := by
  intro y₀ Y_dom W_dom
  have hfun : (fun y ↦ fderiv ℝ erratumK2RawMap y W_dom) = erratumK2RawZ1 := funext fun y ↦ by
    rw [erratumK2RawMap_fderiv_apply]; simp [W_dom, PiLp.zero_apply]
  rw [hfun]; obtain ⟨_, _, hx, hz₁, hz₂⟩ := erratumK2_proj_hasFDerivAt y₀
  have hxz₂ := hx.add hz₂; have hmx2z₂ := hx.neg.add (hz₂.const_mul 2)
  have h0 := hasFDerivAt_const (𝕜 := ℝ) (E := ErratumK2Domain) (0 : ℂ) y₀
  have h3 := hasFDerivAt_mkC ((hz₁.sin.const_mul (Real.sqrt 2)).mul hxz₂.cos).neg
    ((hz₁.sin.const_mul (Real.sqrt 2)).mul hxz₂.sin).neg
  have h4 := hasFDerivAt_mkC ((hz₁.cos.const_mul (Real.sqrt 2)).mul hx.cos)
    ((hz₁.cos.const_mul (Real.sqrt 2)).mul hx.sin)
  have h5 := hasFDerivAt_mkC (hz₁.sin.mul hmx2z₂.cos).neg (hz₁.sin.mul hmx2z₂.sin).neg
  have h6 := hasFDerivAt_mkC (hz₁.cos.mul hx.cos) (hz₁.cos.mul hx.sin).neg
  have h7 := hasFDerivAt_const (𝕜 := ℝ) (E := ErratumK2Domain) (⟨1, 0⟩ : ℂ) y₀
  have hf : HasFDerivAt erratumK2RawZ1 _ y₀ := hasFDerivAt_pi8 h0 h0 h0 h3 h4 h5 h6 h7
  rw [hf.fderiv]
  have hs4 := Real.sin_pi_div_four; have hc4 := Real.cos_pi_div_four
  have hy_x : y₀.2.1 0 = 0 := rfl; have hy_z1 : y₀.2.2 0 = Real.pi / 4 := rfl
  have hy_z2 : y₀.2.2 1 = 0 := rfl; have hY_x : Y_dom.2.1 0 = 1 := rfl
  have hY_z1 : Y_dom.2.2 0 = 0 := rfl; have hY_z2 : Y_dom.2.2 1 = 0 := rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine clm_pi8_ext rfl rfl rfl ?_ ?_ ?_ ?_ rfl
  all_goals
    (dsimp only; first | rw [vec8_3] | rw [vec8_4] | rw [vec8_5] | rw [vec8_6]
     rw [clmPair_apply]; apply Complex.ext) <;>
      simp only [neg_apply, add_apply, smul_apply, erratumK2_dX_apply, erratumK2_dZ1_apply,
        erratumK2_dZ2_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, hy_x, hy_z1, hy_z2, hY_x,
        hY_z1, hY_z2, neg_zero, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, hc4, hs4] <;>
      nlinarith [hsq2]

/-- **Counterexample for printed Eq. (5.4) (`main.tex` line 465)**:
On `erratumK2Embedding : ErratumK2M → ℂ⁸`, at `q₀ = ((0, 0), (0, (π / 4, 0)))` with
`Y = ∂_x ∈ 𝒟^⊥`, `Z = ∂_{z₂} ∈ 𝒟^θ`, `W = ∂_{z₁} ∈ 𝒟^θ`:
repaired `g(A_{JY} TW, Z) = g(A_{FTW} Y, Z)` (`2 / 3 = 2 / 3`) while printed Eq. (5.4)
`g(A_{JY} TW, Z) = g(A_{FTZ} Y, W)` fails (`2 / 3 ≠ 1 / 2`). -/
theorem erratum_k2_counterexample :
    let _ := erratumK2RiemannianBundle; let _ := erratumK2RiemannianBundle_isContMDiff
    let Y : TangentSpace erratumK2I erratumK2_q0 := (0, (WithLp.toLp 2 ![1], 0))
    let Z : TangentSpace erratumK2I erratumK2_q0 := (0, (0, WithLp.toLp 2 ![0, 1]))
    let W : TangentSpace erratumK2I erratumK2_q0 := (0, (0, WithLp.toLp 2 ![1, 0]))
    Y ∈ erratumK2_generalizedJInduced.distPerp erratumK2_q0 ∧
    Z ∈ erratumK2_generalizedJInduced.distTheta erratumK2_q0 ∧
    W ∈ erratumK2_generalizedJInduced.distTheta erratumK2_q0 ∧
    inner ℝ (shapeOperator erratumK2I erratumK2AmbI
        (erratumK2_contMDiff.of_le (by simp) erratumK2_q0)
        (erratumK2J (erratumK2Embedding erratumK2_q0)
          (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding erratumK2_q0 Y))
        (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
          erratumK2J erratumK2_q0 W)) Z =
      inner ℝ (shapeOperator erratumK2I erratumK2AmbI
        (erratumK2_contMDiff.of_le (by simp) erratumK2_q0)
        (slantNormOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
          erratumK2J erratumK2_q0
          (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
            erratumK2J erratumK2_q0 W)) Y) Z ∧
    inner ℝ (shapeOperator erratumK2I erratumK2AmbI
        (erratumK2_contMDiff.of_le (by simp) erratumK2_q0)
        (erratumK2J (erratumK2Embedding erratumK2_q0)
          (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding erratumK2_q0 Y))
        (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
          erratumK2J erratumK2_q0 W)) Z ≠
      inner ℝ (shapeOperator erratumK2I erratumK2AmbI
        (erratumK2_contMDiff.of_le (by simp) erratumK2_q0)
        (slantNormOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
          erratumK2J erratumK2_q0
          (slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
            erratumK2J erratumK2_q0 Z)) Y) W := by
  intro _ _ Y Z W
  let A := shapeOperator erratumK2I erratumK2AmbI (erratumK2_contMDiff.of_le (by simp) erratumK2_q0)
  let T := slantTanOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
    erratumK2J erratumK2_q0
  let F := slantNormOp erratumK2I erratumK2AmbI erratumK2_isIsometricImmersion
    erratumK2J erratumK2_q0
  have hY : Y ∈ erratumK2_generalizedJInduced.distPerp erratumK2_q0 := erratumK2_mem_fiber1 _ _
  have hZ : Z ∈ erratumK2_generalizedJInduced.distTheta erratumK2_q0 := erratumK2_mem_fiber2 _ _
  have hW : W ∈ erratumK2_generalizedJInduced.distTheta erratumK2_q0 := erratumK2_mem_fiber2 _ _
  have hqz : erratumK2_q0.2.2.1 0 = Real.pi / 4 := rfl
  have hsin_pi4 := Real.sin_pi_div_four; have hcos_pi4 := Real.cos_pi_div_four
  have hsin_cos : Real.sin (Real.pi / 4) / Real.cos (Real.pi / 4) = 1 := by
    rw [hsin_pi4, hcos_pi4, div_self (by positivity)]
  have hsin_mul_cos : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [hsin_pi4, hcos_pi4]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hTW_vec : T W = ((0 : TangentSpace erratumK2BaseI erratumK2_q0.1),
      ((0 : TangentSpace erratumK2Fiber1I erratumK2_q0.2.1),
        (WithLp.toLp 2 ![0, -(2 / 3 : ℝ)] : TangentSpace erratumK2Fiber2I erratumK2_q0.2.2))) := by
    dsimp only [T, W]; refine (erratumK2_slantTanOp_fiber2 erratumK2_q0 1 0).trans ?_
    rw [hqz, hsin_cos]; refine Prod.ext rfl (Prod.ext rfl (amb2_ext (by simp) (by simp)))
  have hTW : T W = (-(2 / 3 : ℝ)) • Z := by
    rw [hTW_vec]
    exact Prod.ext (by change (0 : ErratumK2Base) = -(2 / 3 : ℝ) • 0; simp)
      (Prod.ext (by change (0 : ErratumK2Fiber1) = -(2 / 3 : ℝ) • 0; simp)
        (amb2_ext (by change (0 : ℝ) = -(2 / 3 : ℝ) * 0; ring)
          (by change -(2 / 3 : ℝ) = -(2 / 3 : ℝ) * 1; ring)))
  have hTZ : T Z = ((0 : TangentSpace erratumK2BaseI erratumK2_q0.1),
      ((0 : TangentSpace erratumK2Fiber1I erratumK2_q0.2.1),
        (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : TangentSpace erratumK2Fiber2I erratumK2_q0.2.2))) := by
    dsimp only [T, Z]; refine (erratumK2_slantTanOp_fiber2 erratumK2_q0 0 1).trans ?_
    rw [hqz]; refine Prod.ext rfl (Prod.ext rfl (amb2_ext ?_ (by simp)))
    change 1 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = _; rw [one_mul, hsin_mul_cos]; simp
  have hJY_norm : erratumK2J (erratumK2Embedding erratumK2_q0)
      (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding erratumK2_q0 Y) ∈
      normalSpace erratumK2I erratumK2AmbI erratumK2Embedding erratumK2_q0 :=
    (isTotallyRealDist_iff erratumK2I erratumK2AmbI erratumK2Embedding erratumK2J _).mp
      erratumK2_generalizedJInduced.distPerp_totallyReal erratumK2_q0 Y hY
  have hFTW_norm := slantNormOp_mem_normalSpace erratumK2I erratumK2AmbI
    erratumK2_isIsometricImmersion erratumK2J erratumK2_q0 (T W)
  have hFTZ_norm := slantNormOp_mem_normalSpace erratumK2I erratumK2AmbI
    erratumK2_isIsometricImmersion erratumK2J erratumK2_q0 (T Z)
  have hY_dom : erratumK2ToDom Y = (0, (WithLp.toLp 2 ![1], 0)) := rfl
  have hZ_dom : erratumK2ToDom Z = (0, (0, WithLp.toLp 2 ![0, 1])) := rfl
  have hW_dom : erratumK2ToDom W = (0, (0, WithLp.toLp 2 ![1, 0])) := rfl
  let y₀ : ErratumK2Domain := (0, (0, WithLp.toLp 2 ![Real.pi / 4, 0]))
  have hq_dom : (erratumK2_q0.1, (erratumK2_q0.2.1, erratumK2_q0.2.2.1)) = y₀ := rfl
  have hyx : y₀.2.1 0 = 0 := rfl; have hyz1 : y₀.2.2 0 = Real.pi / 4 := rfl
  have hyz2 : y₀.2.2 1 = 0 := rfl; have hrt2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [hsq2]
  have hrawX : erratumK2RawX y₀ = WithLp.toLp 2 ![0, 0, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩,
      ⟨0, -(Real.sqrt 2 / 2)⟩, ⟨0, -(Real.sqrt 2 / 2)⟩, 0] := by
    dsimp only [erratumK2RawX]; rw [show y₀.1 0 = 0 from rfl, show y₀.1 1 = 0 from rfl, hyx, hyz1,
      hyz2, neg_zero, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, hcos_pi4, hsin_pi4]
    ((apply amb8_ext <;> apply Complex.ext <;> dsimp) <;> try rw [hrt2]) <;> ring
  have hrawZ1 : erratumK2RawZ1 y₀ = WithLp.toLp 2 ![0, 0, 0, ⟨-1, 0⟩, ⟨1, 0⟩,
      ⟨-(Real.sqrt 2 / 2), 0⟩, ⟨Real.sqrt 2 / 2, 0⟩, ⟨1, 0⟩] := by
    dsimp only [erratumK2RawZ1]; rw [hyx, hyz1, hyz2, neg_zero, mul_zero, add_zero, Real.sin_zero,
      Real.cos_zero, hcos_pi4, hsin_pi4]
    ((apply amb8_ext <;> apply Complex.ext <;> dsimp) <;> try rw [hrt2]) <;> ring
  have hrawZ2 : erratumK2RawZ2 y₀ =
      WithLp.toLp 2 ![0, 0, 0, ⟨0, 1⟩, 0, ⟨0, Real.sqrt 2⟩, 0, 0] := by
    dsimp only [erratumK2RawZ2]; rw [hyx, hyz1, hyz2, neg_zero, mul_zero, add_zero, Real.sin_zero,
      Real.cos_zero, hcos_pi4]
    ((apply amb8_ext <;> apply Complex.ext <;> dsimp) <;> try rw [hrt2]) <;> ring
  have hLHS : inner ℝ (A (erratumK2J (erratumK2Embedding erratumK2_q0)
        (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding erratumK2_q0 Y)) (T W)) Z = 2 / 3 := by
    rw [shapeOperator_inner, hTW,
      manifoldSecondFundamentalForm_smul_left (erratumK2_contMDiff.of_le (by simp) erratumK2_q0),
      inner_smul_left, erratumK2_sff_inner_normal erratumK2RiemannianBundle
        erratumK2RiemannianBundle_isContMDiff erratumK2_q0 Z Z _ hJY_norm,
      hZ_dom, hq_dom, erratumK2_fderiv_rawZ2_at_q0]
    change (-(2 / 3 : ℝ)) * inner ℝ _
      (NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0)
        (erratumK2J (erratumK2Embedding erratumK2_q0)
          (mfderiv erratumK2I erratumK2AmbI erratumK2Embedding erratumK2_q0 Y))) = 2 / 3
    rw [erratumK2J_apply, erratumK2_fromTangentSpace_mfderiv erratumK2_q0 Y, hY_dom]
    simp only [PiLp.zero_apply, zero_smul, zero_add, add_zero, one_smul, Matrix.cons_val_zero]
    change (-(2 / 3 : ℝ)) * inner ℝ _ (Complex.I • erratumK2RawX y₀) = 2 / 3
    rw [hrawX, erratumK2_smul_I_toLp, erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, zero_mul, one_mul, neg_zero, add_zero, zero_add, sub_zero, zero_sub]
    ring_nf; simp only [hsq2]; norm_num
  have hFTW_val : NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0) (F (T W)) =
      (-(2 / 3 : ℝ)) • (Complex.I • erratumK2RawZ2 y₀) + (1 / 3 : ℝ) • erratumK2RawZ1 y₀ := by
    rw [(congrArg (fun u ↦ NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0) (F u))
      hTW_vec).trans (erratumK2_slantNormOp_fiber2 erratumK2_q0 0 (-(2 / 3))), hqz, hq_dom]
    simp only [zero_smul, zero_add, mul_zero, zero_mul, add_zero, mul_assoc, hsin_mul_cos]; module
  have hFTZ_val : NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0) (F (T Z)) =
      (1 / 2 : ℝ) • (Complex.I • erratumK2RawZ1 y₀) + (1 / 3 : ℝ) • erratumK2RawZ2 y₀ := by
    rw [(congrArg (fun u ↦ NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0) (F u))
      hTZ).trans (erratumK2_slantNormOp_fiber2 erratumK2_q0 (1 / 2) 0), hqz, hq_dom]
    simp only [zero_smul, add_zero, zero_mul, zero_add, hsin_cos]; module
  have hRHS_good : inner ℝ (A (F (T W)) Y) Z = 2 / 3 := by
    rw [shapeOperator_inner, erratumK2_sff_inner_normal erratumK2RiemannianBundle
        erratumK2RiemannianBundle_isContMDiff erratumK2_q0 Y Z _ hFTW_norm,
      hY_dom, hZ_dom, hq_dom, erratumK2_fderiv_rawZ2_at_q0]
    change inner ℝ _ (NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0) (F (T W))) = _
    rw [hFTW_val, inner_add_right, inner_smul_right, inner_smul_right, hrawZ2, hrawZ1,
      erratumK2_smul_I_toLp, erratumK2_inner_toLp, erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub]
    ring_nf; simp only [hsq2]; norm_num
  have hRHS_bad : inner ℝ (A (F (T Z)) Y) W = 1 / 2 := by
    rw [shapeOperator_inner, erratumK2_sff_inner_normal erratumK2RiemannianBundle
        erratumK2RiemannianBundle_isContMDiff erratumK2_q0 Y W _ hFTZ_norm,
      hY_dom, hW_dom, hq_dom, erratumK2_d_dx_Z1_at_q0]
    change inner ℝ _ (NormedSpace.fromTangentSpace (erratumK2Embedding erratumK2_q0) (F (T Z))) = _
    rw [hFTZ_val, inner_add_right, inner_smul_right, inner_smul_right, hrawZ1, hrawZ2,
      erratumK2_smul_I_toLp, erratumK2_inner_toLp, erratumK2_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, zero_mul, one_mul, add_zero, zero_add, sub_zero]
    ring_nf; simp only [hsq2]; norm_num
  dsimp only [A, T, F] at hLHS hRHS_good hRHS_bad
  refine ⟨hY, hZ, hW, hLHS.trans hRHS_good.symm, ?_⟩
  rw [hLHS, hRHS_bad]; norm_num

end Counterexample

end Papers.arxiv_1611_08469

end
