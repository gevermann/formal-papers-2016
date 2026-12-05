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
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Explicit Non-Trivial Biwarped Product Submanifold in `ℂ⁷ ≅ ℝ¹⁴` (Example 4.4)

Section 4.1 (Example 4.4, `lines 411–442`) of Taştan (`arXiv:1611.08469v1`):

- **Ambient Kähler manifold** (`Example44Amb`, `example44J`, `example44J_isKahlerStructure`):
  `ℂ⁷ ≅ ℝ¹⁴` equipped with its canonical Kähler structure `J` (multiplication by `i` on each
  complex coordinate `(y_{2k-1}, y_{2k})`).
- **Biwarped product domain** (`Example44Base`, `Example44Fiber1`, `Example44Fiber2`,
  `Example44M`, `example44_f`, `example44_sigma`, `example44_isBiwarpedProduct`,
  `example44_not_trivial`): `M_T ×_f M_⊥ ×_σ M_θ` where `M_T = {(u, v) : u, v ≠ 0, 1}` carries
  `3(du² + dv²)` (realized isometrically via `(u', v') = (√3 u, √3 v)` on an open subset of
  `EuclideanSpace ℝ (Fin 2)`), `M_⊥ = (0, π / 2)`, `M_θ = (0, π / 2)²`, `f(u, v) = √(u² + v²)`,
  and `σ(u, v) = √(1 + u² + v²)`.
- **Isometric immersion and proper generalized `J`-induced structure** (`example44Embedding`,
  `example44_isIsometricImmersion`, `example44_generalizedJInduced`, `example44_isProper`):
  `φ : M_T ×_f M_⊥ ×_σ M_θ → ℂ⁷` is a smooth isometric immersion realizing `M` as a proper
  generalized `J`-induced submanifold of order 1 with slant function
  `θ(u, v) = arccos(1 / (1 + u² + v²))`.

## Main declarations

- `Papers.arxiv_1611_08469.Example44Amb`, `Papers.arxiv_1611_08469.example44J`,
  `Papers.arxiv_1611_08469.example44J_isKahlerStructure`: ambient Kähler `ℂ⁷ ≅ ℝ¹⁴`.
- `Papers.arxiv_1611_08469.Example44Base`, `Papers.arxiv_1611_08469.Example44Fiber1`,
  `Papers.arxiv_1611_08469.Example44Fiber2`, `Papers.arxiv_1611_08469.Example44M`,
  `Papers.arxiv_1611_08469.example44_f`, `Papers.arxiv_1611_08469.example44_sigma`,
  `Papers.arxiv_1611_08469.example44_f_mdifferentiable`,
  `Papers.arxiv_1611_08469.example44_sigma_mdifferentiable`,
  `Papers.arxiv_1611_08469.example44_isBiwarpedProduct`,
  `Papers.arxiv_1611_08469.example44_not_trivial`: biwarped product structure.
- `Papers.arxiv_1611_08469.example44Embedding`,
  `Papers.arxiv_1611_08469.example44_isIsometricImmersion`,
  `Papers.arxiv_1611_08469.example44_generalizedJInduced`,
  `Papers.arxiv_1611_08469.example44_isProper`: immersion and properness.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 4.1):

- Example 4.4 (`lines 411–442`): `example44Embedding`, `example44_isBiwarpedProduct`,
  `example44_isIsometricImmersion`, `example44_generalizedJInduced`, `example44_isProper`,
  `example44_not_trivial`.

-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section Example44

/-- Ambient 14-dimensional Euclidean Kähler manifold `ℂ⁷ ≅ ℝ¹⁴`. -/
abbrev Example44Amb := EuclideanSpace ℂ (Fin 7)

/-- Standard real manifold model on `ℂ⁷ ≅ ℝ¹⁴`. -/
abbrev example44AmbI : ModelWithCorners ℝ Example44Amb Example44Amb := 𝓘(ℝ, Example44Amb)

/-- The canonical Kähler almost complex structure `J` on `ℂ⁷ ≅ ℝ¹⁴` (multiplication by `i` on
each complex coordinate `(y_{2k-1}, y_{2k})`). -/
def example44J : SmoothAlmostComplexStructure example44AmbI Example44Amb :=
  SmoothAlmostComplexStructure.ofComplexManifold Example44Amb Example44Amb

theorem example44J_apply (z : Example44Amb) (v : TangentSpace example44AmbI z) :
    NormedSpace.fromTangentSpace z (example44J z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold z v

theorem example44J_endomorphism_apply (z : Example44Amb) (v : TangentSpace example44AmbI z) :
    NormedSpace.fromTangentSpace z (example44J.toEndomorphism z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  example44J_apply z v

/-- The canonical almost complex structure `example44J` on `ℂ⁷` is Riemannian-Hermitian. -/
theorem example44J_isRiemannianHermitian : example44J.IsRiemannianHermitian := by
  intro z u v
  have hu := example44J_apply z u
  have hv := example44J_apply z v
  change inner ℝ (NormedSpace.fromTangentSpace z (example44J z u))
      (NormedSpace.fromTangentSpace z (example44J z v)) =
    inner ℝ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)
  rw [hu, hv]
  change RCLike.re (inner ℂ (Complex.I • NormedSpace.fromTangentSpace z u)
      (Complex.I • NormedSpace.fromTangentSpace z v)) =
    RCLike.re (inner ℂ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v))
  rw [inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc]
  simp

/-- The canonical almost complex structure `example44J` on `ℂ⁷` is Kähler (`∇ J = 0`). -/
theorem example44J_isKahlerStructure : example44J.IsKahlerStructure := by
  refine ⟨example44J_isRiemannianHermitian, fun x u v ↦ ?_⟩
  let _ : FiniteDimensional ℝ Example44Amb := FiniteDimensional.trans ℝ ℂ Example44Amb
  let C (a : Example44Amb) : Π y : Example44Amb, TangentSpace example44AmbI y :=
    fun y ↦ (tangentSpaceCastModel example44AmbI y).symm a
  have htriv_symm (a : Example44Amb) (y : Example44Amb) :
      (trivializationAt Example44Amb (TangentSpace example44AmbI) x).symm y a = C a y := by
    have hy : y ∈ (trivializationAt Example44Amb (TangentSpace example44AmbI) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial
    have hval :
        trivializationAt Example44Amb (TangentSpace example44AmbI) x ⟨y, C a y⟩ = (y, a) := by
      rw [TangentBundle.trivializationAt_apply]
      simp [C, chartAt_self_eq, fderivWithin_univ]
      rfl
    have h1 : (trivializationAt Example44Amb (TangentSpace example44AmbI) x).symm y a =
        (trivializationAt Example44Amb (TangentSpace example44AmbI) x).symm
          (trivializationAt Example44Amb (TangentSpace example44AmbI) x ⟨y, C a y⟩).1
          (trivializationAt Example44Amb (TangentSpace example44AmbI) x ⟨y, C a y⟩).2 := by
      rw [hval]
    exact h1.trans
      ((trivializationAt Example44Amb (TangentSpace example44AmbI) x).symm_apply_apply_mk
        hy (C a y))
  have hcov_const : ∀ (c : Example44Amb) (a : TangentSpace example44AmbI x),
      leviCivitaConnection example44AmbI Example44Amb (C c) x a = 0 := by
    intro c a
    apply ext_inner_right ℝ; intro z
    let c' : TangentSpace example44AmbI x := C c x
    let a₀ : Example44Amb := NormedSpace.fromTangentSpace x a
    let z₀ : Example44Amb := NormedSpace.fromTangentSpace x z
    have hA := FiberBundle.mdifferentiableAt_extend example44AmbI Example44Amb a
    have hC := FiberBundle.mdifferentiableAt_extend example44AmbI Example44Amb c'
    have hZ := FiberBundle.mdifferentiableAt_extend example44AmbI Example44Amb z
    have hA_eq : FiberBundle.extend Example44Amb a = C a₀ :=
      funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
        (I := example44AmbI) (x := x) a) y).trans (htriv_symm a₀ y)
    have hC_eq : FiberBundle.extend Example44Amb c' = C c :=
      funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
        (I := example44AmbI) (x := x) c') y).trans (htriv_symm c y)
    have hZ_eq : FiberBundle.extend Example44Amb z = C z₀ :=
      funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
        (I := example44AmbI) (x := x) z) y).trans (htriv_symm z₀ y)
    have hk := two_inner_leviCivitaConnection_eq_koszul (I := example44AmbI) (M := Example44Amb)
      hA hC hZ
    rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self, hA_eq, hC_eq, hZ_eq,
      koszul_apply (I := example44AmbI) (M := Example44Amb)] at hk
    have hinner (p₁ p₂ : Example44Amb) :
        (fun y ↦ inner ℝ (C p₁ y) (C p₂ y)) = fun _ : Example44Amb ↦ inner ℝ p₁ p₂ := rfl
    have hbr (p₁ p₂ : Example44Amb) :
        mlieBracket example44AmbI (C p₁) (C p₂) x = 0 :=
      (tangentSpaceCastModel example44AmbI x).injective
        ((VectorField.mlieBracket_const_model_space (𝕜 := ℝ) p₁ p₂ x).trans (map_zero _).symm)
    rw [hinner, hinner, hinner, hbr, hbr, hbr] at hk
    simp only [mvfderiv_const, zero_apply, inner_zero_left, add_zero, sub_zero] at hk
    rw [inner_zero_left]
    linarith
  let V : Π y : Example44Amb, TangentSpace example44AmbI y := FiberBundle.extend Example44Amb v
  have hV := FiberBundle.mdifferentiableAt_extend example44AmbI Example44Amb v
  let v₀ : Example44Amb := NormedSpace.fromTangentSpace x v
  have hV_eq : V = C v₀ :=
    funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
      (I := example44AmbI) (x := x) v) y).trans (htriv_symm v₀ y)
  have hV0 : V x = v := FiberBundle.extend_apply_self Example44Amb v
  have hJm := example44J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  rw [← hV0, (leviCivitaConnection example44AmbI Example44Amb).hom_apply
    (leviCivitaConnection example44AmbI Example44Amb) hJm hV u]
  let Iv : Example44Amb := Complex.I • v₀
  have hJV_eq : (fun y ↦ example44J.toEndomorphism y (V y)) = C Iv :=
    funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <|
      (example44J_endomorphism_apply y (V y)).trans (by rw [hV_eq]; rfl)
  change leviCivitaConnection example44AmbI Example44Amb
      (fun y ↦ example44J.toEndomorphism y (V y)) x u -
    example44J.toEndomorphism x (leviCivitaConnection example44AmbI Example44Amb V x u) = 0
  rw [hJV_eq, hV_eq, hcov_const Iv u, hcov_const v₀ u, map_zero, sub_zero]

/-- Open base domain `M_T = {(u, v) ∈ ℝ² : u, v ≠ 0, 1}` realized isometrically in
`EuclideanSpace ℝ (Fin 2)` via `(u', v') = (√3 u, √3 v)`. -/
def example44BaseOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p : EuclideanSpace ℝ (Fin 2) |
    (p 0 / Real.sqrt 3 ≠ 0 ∧ p 0 / Real.sqrt 3 ≠ 1) ∧
    (p 1 / Real.sqrt 3 ≠ 0 ∧ p 1 / Real.sqrt 3 ≠ 1)}
  is_open' := by
    have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 / Real.sqrt 3) :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous).div_const _
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 / Real.sqrt 3) :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous).div_const _
    exact ((isOpen_ne.preimage hc0).inter (isOpen_ne.preimage hc0)).inter
      ((isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc1))

/-- Base holomorphic manifold `M_T = {(u, v) ∈ ℝ² : u, v ≠ 0, 1}`. -/
abbrev Example44Base := example44BaseOpen

/-- Model with corners on `M_T`. -/
abbrev example44BaseI :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- Open totally real fiber `M_⊥ = (0, π / 2)` in `EuclideanSpace ℝ (Fin 1)`. -/
def example44Fiber1Open : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < Real.pi / 2}
  is_open' := (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)

/-- Totally real fiber manifold `M_⊥ = (0, π / 2)`. -/
abbrev Example44Fiber1 := example44Fiber1Open

/-- Model with corners on `M_⊥`. -/
abbrev example44Fiber1I :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 1))

/-- Open pointwise slant fiber `M_θ = (0, π / 2) × (0, π / 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def example44Fiber2Open : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {q : EuclideanSpace ℝ (Fin 2) |
    (0 < q 0 ∧ q 0 < Real.pi / 2) ∧ (0 < q 1 ∧ q 1 < Real.pi / 2)}
  is_open' := by
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))

/-- Pointwise slant fiber manifold `M_θ = (0, π / 2) × (0, π / 2)`. -/
abbrev Example44Fiber2 := example44Fiber2Open

/-- Model with corners on `M_θ`. -/
abbrev example44Fiber2I :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- Product manifold `M = M_T × (M_⊥ × M_θ)`. -/
abbrev Example44M := Example44Base × (Example44Fiber1 × Example44Fiber2)

/-- Product model with corners on `Example44M`. -/
abbrev example44I := example44BaseI.prod (example44Fiber1I.prod example44Fiber2I)

/-- Warping function `f(u, v) = √(u² + v²)` on `M_T`. -/
@[expose] def example44_f (p : Example44Base) : ℝ :=
  Real.sqrt ((p.1 0 / Real.sqrt 3) ^ 2 + (p.1 1 / Real.sqrt 3) ^ 2)

/-- Warping function `σ(u, v) = √(1 + u² + v²)` on `M_T`. -/
@[expose] def example44_sigma (p : Example44Base) : ℝ :=
  Real.sqrt (1 + (p.1 0 / Real.sqrt 3) ^ 2 + (p.1 1 / Real.sqrt 3) ^ 2)

/-- Strict positivity `0 < f(u, v)` of the first warping function on `M_T`. -/
theorem example44_f_pos (p : Example44Base) : 0 < example44_f p := by
  apply Real.sqrt_pos.mpr
  have hu : 0 < (p.1 0 / Real.sqrt 3) ^ 2 := sq_pos_of_ne_zero p.2.1.1
  have hv : 0 ≤ (p.1 1 / Real.sqrt 3) ^ 2 := sq_nonneg _
  linarith

/-- Strict positivity `0 < σ(u, v)` of the second warping function on `M_T`. -/
theorem example44_sigma_pos (p : Example44Base) : 0 < example44_sigma p := by
  apply Real.sqrt_pos.mpr
  have hu : 0 ≤ (p.1 0 / Real.sqrt 3) ^ 2 := sq_nonneg _
  have hv : 0 ≤ (p.1 1 / Real.sqrt 3) ^ 2 := sq_nonneg _
  linarith

/-- Smoothness (`MDiff`) of the warping function `f(u, v) = √(u² + v²)` on `M_T`. -/
theorem example44_f_mdifferentiable : MDiff example44_f := by
  intro p
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / Real.sqrt 3) p.1 := by
    simpa [div_eq_inv_mul] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p.1)).const_mul
        (Real.sqrt 3)⁻¹).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / Real.sqrt 3) p.1 := by
    simpa [div_eq_inv_mul] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p.1)).const_mul
        (Real.sqrt 3)⁻¹).differentiableAt
  have hne : (p.1 0 / Real.sqrt 3) ^ 2 + (p.1 1 / Real.sqrt 3) ^ 2 ≠ 0 := by
    have hpos : 0 < (p.1 0 / Real.sqrt 3) ^ 2 := sq_pos_of_ne_zero p.2.1.1
    positivity
  exact (((h0.pow 2).add (h1.pow 2)).sqrt hne).mdifferentiableAt.comp p
    ((contMDiff_subtype_val (U := example44BaseOpen)).mdifferentiable one_ne_zero p)

/-- Smoothness (`MDiff`) of the warping function `σ(u, v) = √(1 + u² + v²)` on `M_T`. -/
theorem example44_sigma_mdifferentiable : MDiff example44_sigma := by
  intro p
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / Real.sqrt 3) p.1 := by
    simpa [div_eq_inv_mul] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p.1)).const_mul
        (Real.sqrt 3)⁻¹).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / Real.sqrt 3) p.1 := by
    simpa [div_eq_inv_mul] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p.1)).const_mul
        (Real.sqrt 3)⁻¹).differentiableAt
  have hne : 1 + (p.1 0 / Real.sqrt 3) ^ 2 + (p.1 1 / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
  exact ((((differentiableAt_const (1 : ℝ)).add (h0.pow 2)).add (h1.pow 2)).sqrt
    hne).mdifferentiableAt.comp p
    ((contMDiff_subtype_val (U := example44BaseOpen)).mdifferentiable one_ne_zero p)

/-- Smoothness (`ContMDiff ∞`) of the warping function `f(u, v) = √(u² + v²)` on `M_T`. -/
theorem example44_f_contMDiff : ContMDiff example44BaseI 𝓘(ℝ) ∞ example44_f := by
  have hc0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / Real.sqrt 3) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const _
  have hc1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / Real.sqrt 3) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const _
  intro p
  have hne : (p.1 0 / Real.sqrt 3) ^ 2 + (p.1 1 / Real.sqrt 3) ^ 2 ≠ 0 := by
    have hpos : 0 < (p.1 0 / Real.sqrt 3) ^ 2 := sq_pos_of_ne_zero p.2.1.1
    positivity
  exact ((((hc0.contDiffAt.pow 2).add (hc1.contDiffAt.pow 2)).sqrt
    hne).contMDiffAt).comp p ((contMDiff_subtype_val (U := example44BaseOpen)) p)

/-- Smoothness (`ContMDiff ∞`) of the warping function `σ(u, v) = √(1 + u² + v²)` on `M_T`. -/
theorem example44_sigma_contMDiff : ContMDiff example44BaseI 𝓘(ℝ) ∞ example44_sigma := by
  have hc0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / Real.sqrt 3) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const _
  have hc1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / Real.sqrt 3) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const _
  intro p
  have hne : 1 + (p.1 0 / Real.sqrt 3) ^ 2 + (p.1 1 / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
  exact (((((contDiffAt_const (c := (1 : ℝ))).add (hc0.contDiffAt.pow 2)).add
    (hc1.contDiffAt.pow 2)).sqrt hne).contMDiffAt).comp p
    ((contMDiff_subtype_val (U := example44BaseOpen)) p)

@[instance_reducible] private def opensRiemannianBundle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E) :
    RiemannianBundle (fun p : U ↦ TangentSpace 𝓘(ℝ, E) p) where
  g :=
    let gE := (inferInstance : RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)).g
    { inner := fun p ↦ gE.inner p.1
      symm := fun p ↦ gE.symm p.1
      pos := fun p ↦ gE.pos p.1
      continuousAt := fun p ↦ gE.continuousAt p.1
      isVonNBounded := fun p ↦ gE.isVonNBounded p.1 }

/-- Local `RiemannianBundle` on `Example44Base`. -/
@[reducible] def example44BaseBundle :
    RiemannianBundle (fun p : Example44Base ↦ TangentSpace example44BaseI p) :=
  opensRiemannianBundle example44BaseOpen

/-- Local `RiemannianBundle` on `Example44Fiber1`. -/
@[reducible] def example44Fiber1Bundle :
    RiemannianBundle (fun p : Example44Fiber1 ↦ TangentSpace example44Fiber1I p) :=
  opensRiemannianBundle example44Fiber1Open

/-- Local `RiemannianBundle` on `Example44Fiber2`. -/
@[reducible] def example44Fiber2Bundle :
    RiemannianBundle (fun p : Example44Fiber2 ↦ TangentSpace example44Fiber2I p) :=
  opensRiemannianBundle example44Fiber2Open

/-- Local biwarped product `RiemannianBundle` on `Example44M` with warping functions `f` and
`σ`. -/
@[reducible] def example44RiemannianBundle :
    RiemannianBundle (fun q : Example44M ↦ TangentSpace example44I q) :=
  let _ := example44BaseBundle
  let _ := example44Fiber1Bundle
  let _ := example44Fiber2Bundle
  ⟨biwarpedProdRiemannianMetric (I₀ := example44BaseI) (I₁ := example44Fiber1I)
    (I₂ := example44Fiber2I) RiemannianBundle.g
    example44_f example44_sigma
    (fun p ↦ (example44_f_pos p).ne')
    (fun p ↦ (example44_sigma_pos p).ne')
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `Example44M` carries the biwarped product metric `M_T ×_f M_⊥ ×_σ M_θ`. -/
theorem example44_isBiwarpedProduct :
    let _ := example44BaseBundle
    let _ := example44Fiber1Bundle
    let _ := example44Fiber2Bundle
    let _ := example44RiemannianBundle
    IsBiwarpedProduct example44BaseI example44Fiber1I example44Fiber2I
      Example44Base Example44Fiber1 Example44Fiber2 example44_f example44_sigma := by
  let _ := example44BaseBundle
  let _ := example44Fiber1Bundle
  let _ := example44Fiber2Bundle
  let _ := example44RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]
  rfl

private lemma opensRiemannianBundle_isContMDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : TopologicalSpace.Opens E) :
    let _ := opensRiemannianBundle U
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun p : U ↦ TangentSpace 𝓘(ℝ, E) p) := by
  let _ := opensRiemannianBundle U
  let gE : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let gU := gE.pullback (Subtype.val : U → E) (contMDiff_subtype_val (U := U))
    (fun p ↦ mfderiv_subtype_val_injective (I := 𝓘(ℝ, E)) p)
  refine ⟨gU.inner, gU.contMDiff, fun p v w ↦ ?_⟩
  change (opensRiemannianBundle U).g.inner p v w = gU.inner p v w
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, mfderiv_subtype_val,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  simp only [ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]
  rfl

/-- Smoothness (`C^∞`) of the Riemannian metric on `Example44Base`. -/
theorem example44Base_isContMDiff :
    let _ := example44BaseBundle
    IsContMDiffRiemannianBundle example44BaseI ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : Example44Base ↦ TangentSpace example44BaseI p) :=
  opensRiemannianBundle_isContMDiff example44BaseOpen

/-- Smoothness (`C^∞`) of the Riemannian metric on `Example44Fiber1`. -/
theorem example44Fiber1_isContMDiff :
    let _ := example44Fiber1Bundle
    IsContMDiffRiemannianBundle example44Fiber1I ∞ (EuclideanSpace ℝ (Fin 1))
      (fun p : Example44Fiber1 ↦ TangentSpace example44Fiber1I p) :=
  opensRiemannianBundle_isContMDiff example44Fiber1Open

/-- Smoothness (`C^∞`) of the Riemannian metric on `Example44Fiber2`. -/
theorem example44Fiber2_isContMDiff :
    let _ := example44Fiber2Bundle
    IsContMDiffRiemannianBundle example44Fiber2I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : Example44Fiber2 ↦ TangentSpace example44Fiber2I p) :=
  opensRiemannianBundle_isContMDiff example44Fiber2Open

private lemma biwarpedProd_isContMDiff
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun p : M₀ ↦ TangentSpace I₀ p)]
    [RiemannianBundle (fun p : M₁ ↦ TangentSpace I₁ p)]
    [RiemannianBundle (fun p : M₂ ↦ TangentSpace I₂ p)]
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun p : M₀ ↦ TangentSpace I₀ p)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun p : M₁ ↦ TangentSpace I₁ p)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun p : M₂ ↦ TangentSpace I₂ p)]
    (f₁ f₂ : M₀ → ℝ) (hf₁ : ContMDiff I₀ 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I₀ 𝓘(ℝ) ∞ f₂)
    (hf₁_ne : ∀ p, f₁ p ≠ 0) (hf₂_ne : ∀ p, f₂ p ≠ 0)
    [RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) q)]
    (hbw : IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂) :
    IsContMDiffRiemannianBundle (I₀.prod (I₁.prod I₂)) ∞ (E₀ × (E₁ × E₂))
      (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) q) := by
  let I := I₀.prod (I₁.prod I₂)
  let Iassoc := (I₀.prod I₁).prod I₂
  let assoc : M₀ × (M₁ × M₂) → (M₀ × M₁) × M₂ := fun q ↦ ((q.1, q.2.1), q.2.2)
  have hassoc : ContMDiff I Iassoc (∞ + 1) assoc :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hmf : ∀ (q : M₀ × (M₁ × M₂)) (v : TangentSpace I q),
      mfderiv I Iassoc assoc q v =
        (tangentSpaceProdEquiv (I := I₀.prod I₁) (J := I₂) (assoc q)).symm
          ((tangentSpaceProdEquiv (I := I₀) (J := I₁) (q.1, q.2.1)).symm
              ((tripleTangentEquiv q v).1, (tripleTangentEquiv q v).2.1),
            (tripleTangentEquiv q v).2.2) := by
    intro q v
    have h1 : HasMFDerivAt I I₀ Prod.fst q
        (ContinuousLinearMap.fst ℝ (TangentSpace I₀ q.1)
          (TangentSpace (I₁.prod I₂) q.2)) :=
      hasMFDerivAt_fst (I := I₀) (I' := I₁.prod I₂) q
    have h2 : HasMFDerivAt I I₁ (Prod.fst ∘ Prod.snd) q
        ((ContinuousLinearMap.fst ℝ (TangentSpace I₁ q.2.1) (TangentSpace I₂ q.2.2)).comp
          (ContinuousLinearMap.snd ℝ (TangentSpace I₀ q.1)
            (TangentSpace (I₁.prod I₂) q.2))) :=
      (hasMFDerivAt_fst (I := I₁) (I' := I₂) q.2).comp q
        (hasMFDerivAt_snd (I := I₀) (I' := I₁.prod I₂) q)
    have h3 : HasMFDerivAt I I₂ (Prod.snd ∘ Prod.snd) q
        ((ContinuousLinearMap.snd ℝ (TangentSpace I₁ q.2.1) (TangentSpace I₂ q.2.2)).comp
          (ContinuousLinearMap.snd ℝ (TangentSpace I₀ q.1)
            (TangentSpace (I₁.prod I₂) q.2))) :=
      (hasMFDerivAt_snd (I := I₁) (I' := I₂) q.2).comp q
        (hasMFDerivAt_snd (I := I₀) (I' := I₁.prod I₂) q)
    have hd : HasMFDerivAt I Iassoc assoc q _ := (h1.prodMk h2).prodMk h3
    rw [hd.mfderiv]
    apply (tangentSpaceProdEquiv (I := I₀.prod I₁) (J := I₂) (assoc q)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · apply (tangentSpaceProdEquiv (I := I₀) (J := I₁) (q.1, q.2.1)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [tangentSpaceProdEquiv_apply]
      simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]
      rfl
    · simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]
      rfl
  have hinj : ∀ q, Function.Injective (mfderiv I Iassoc assoc q) := by
    intro q v w hvw
    rw [hmf q v, hmf q w] at hvw
    have h1 := (tangentSpaceProdEquiv (I := I₀.prod I₁) (J := I₂) (assoc q)).symm.injective hvw
    have h12 := (tangentSpaceProdEquiv (I := I₀) (J := I₁) (q.1, q.2.1)).symm.injective
      (congrArg (fun x ↦ x.1) h1)
    apply (tripleTangentEquiv q).injective
    exact Prod.ext (congrArg (fun x ↦ x.1) h12)
      (Prod.ext (congrArg (fun x ↦ x.2) h12) (congrArg (fun x ↦ x.2) h1))
  let g0 : Bundle.ContMDiffRiemannianMetric I₀ ∞ E₀ (fun p : M₀ ↦ TangentSpace I₀ p) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g1 : Bundle.ContMDiffRiemannianMetric I₁ ∞ E₁ (fun p : M₁ ↦ TangentSpace I₁ p) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g2 : Bundle.ContMDiffRiemannianMetric I₂ ∞ E₂ (fun p : M₂ ↦ TangentSpace I₂ p) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g01 := g0.warpedProdTangentSpace f₁ hf₁ hf₁_ne g1
  let g012 := g01.warpedProdTangentSpace (f₂ ∘ Prod.fst) (hf₂.comp contMDiff_fst)
    (fun p ↦ hf₂_ne p.1) g2
  let gM := g012.pullback assoc hassoc hinj
  refine ⟨gM.inner, gM.contMDiff, fun q v w ↦ ?_⟩
  change inner ℝ v w = gM.inner q v w
  rw [hbw.inner_eq q v w]
  change _ = (g012.pullback assoc hassoc hinj).inner q v w
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, hmf q v, hmf q w]
  dsimp only [g012, g01]
  rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [assoc, Function.comp_apply]
  rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [g0, g1, g2, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- Smoothness (`C^∞`) of the biwarped product Riemannian metric on `Example44M`. -/
theorem example44RiemannianBundle_isContMDiff :
    let _ := example44RiemannianBundle
    IsContMDiffRiemannianBundle example44I ∞
      (EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
      (fun q : Example44M ↦ TangentSpace example44I q) := by
  let _ := example44BaseBundle
  let _ := example44Fiber1Bundle
  let _ := example44Fiber2Bundle
  let _ := example44Base_isContMDiff
  let _ := example44Fiber1_isContMDiff
  let _ := example44Fiber2_isContMDiff
  let _ := example44RiemannianBundle
  exact biwarpedProd_isContMDiff example44_f example44_sigma
    example44_f_contMDiff example44_sigma_contMDiff
    (fun p ↦ (example44_f_pos p).ne') (fun p ↦ (example44_sigma_pos p).ne')
    example44_isBiwarpedProduct

/-- Explicit immersion `φ : M_T ×_f M_⊥ ×_σ M_θ → ℂ⁷ ≅ ℝ¹⁴` with `(u, v) = (u' / √3, v' / √3)`. -/
def example44Embedding (q : Example44M) : Example44Amb :=
  let u := q.1.1 0 / Real.sqrt 3
  let v := q.1.1 1 / Real.sqrt 3
  let x := q.2.1.1 0
  let z := q.2.2.1 0
  let w := q.2.2.1 1
  WithLp.toLp 2 ![
    ⟨u * Real.cos z, v * Real.cos z⟩,
    ⟨u * Real.cos w, v * Real.cos w⟩,
    ⟨u * Real.sin z, v * Real.sin z⟩,
    ⟨u * Real.sin w, v * Real.sin w⟩,
    ⟨z, w⟩,
    ⟨u * Real.cos x, v * Real.cos x⟩,
    ⟨u * Real.sin x, v * Real.sin x⟩]

/-- Coordinate frame vector `U(q) = ∂φ/∂u` in `ℂ⁷`. -/
def example44FrameU (q : Example44M) : Example44Amb :=
  let x := q.2.1.1 0
  let z := q.2.2.1 0
  let w := q.2.2.1 1
  WithLp.toLp 2 ![⟨Real.cos z, 0⟩, ⟨Real.cos w, 0⟩, ⟨Real.sin z, 0⟩, ⟨Real.sin w, 0⟩,
    0, ⟨Real.cos x, 0⟩, ⟨Real.sin x, 0⟩]

/-- Coordinate frame vector `V(q) = ∂φ/∂v = J U(q)` in `ℂ⁷`. -/
def example44FrameV (q : Example44M) : Example44Amb :=
  Complex.I • example44FrameU q

/-- Coordinate frame vector `X(q) = ∂φ/∂x` in `ℂ⁷`. -/
def example44FrameX (q : Example44M) : Example44Amb :=
  let u := q.1.1 0 / Real.sqrt 3
  let v := q.1.1 1 / Real.sqrt 3
  let x := q.2.1.1 0
  WithLp.toLp 2 ![0, 0, 0, 0, 0,
    ⟨-u * Real.sin x, -v * Real.sin x⟩, ⟨u * Real.cos x, v * Real.cos x⟩]

/-- Coordinate frame vector `Z(q) = ∂φ/∂z` in `ℂ⁷`. -/
def example44FrameZ (q : Example44M) : Example44Amb :=
  let u := q.1.1 0 / Real.sqrt 3
  let v := q.1.1 1 / Real.sqrt 3
  let z := q.2.2.1 0
  WithLp.toLp 2 ![⟨-u * Real.sin z, -v * Real.sin z⟩, 0,
    ⟨u * Real.cos z, v * Real.cos z⟩, 0, ⟨1, 0⟩, 0, 0]

/-- Coordinate frame vector `W(q) = ∂φ/∂w` in `ℂ⁷`. -/
def example44FrameW (q : Example44M) : Example44Amb :=
  let u := q.1.1 0 / Real.sqrt 3
  let v := q.1.1 1 / Real.sqrt 3
  let w := q.2.2.1 1
  WithLp.toLp 2 ![0, ⟨-u * Real.sin w, -v * Real.sin w⟩, 0,
    ⟨u * Real.cos w, v * Real.cos w⟩, ⟨0, 1⟩, 0, 0]

private abbrev Example44AmbDomain :=
  EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))

private def example44RawMap (y : Example44AmbDomain) : Example44Amb :=
  let u := y.1 0 / Real.sqrt 3
  let v := y.1 1 / Real.sqrt 3
  let x := y.2.1 0
  let z := y.2.2 0
  let w := y.2.2 1
  WithLp.toLp 2 ![
    ⟨u * Real.cos z, v * Real.cos z⟩,
    ⟨u * Real.cos w, v * Real.cos w⟩,
    ⟨u * Real.sin z, v * Real.sin z⟩,
    ⟨u * Real.sin w, v * Real.sin w⟩,
    ⟨z, w⟩,
    ⟨u * Real.cos x, v * Real.cos x⟩,
    ⟨u * Real.sin x, v * Real.sin x⟩]

private lemma hasFDerivAt_mkC {f g : Example44AmbDomain → ℝ}
    {f' g' : Example44AmbDomain →L[ℝ] ℝ} {y : Example44AmbDomain}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun p ↦ (⟨f p, g p⟩ : ℂ))
      (Complex.ofRealCLM.comp f' + (Complex.ofRealCLM.comp g').smulRight Complex.I) y := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp y hf
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp y hg).mul_const Complex.I
  have h2' : HasFDerivAt (fun p ↦ Complex.ofRealCLM (g p) * Complex.I)
      ((Complex.ofRealCLM.comp g').smulRight Complex.I) y :=
    h2.congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; simp [Complex.ofRealCLM_apply, mul_comm])
  have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
      fun p ↦ Complex.ofRealCLM (f p) + Complex.ofRealCLM (g p) * Complex.I := by
    funext p; exact Complex.mk_eq_add_mul_I (f p) (g p)
  rw [hfun]; exact h1.add h2'

private lemma example44RawMap_contDiff : ContDiff ℝ 2 example44RawMap := by
  have hu : ContDiff ℝ 2 (fun p : Example44AmbDomain ↦ p.1 0 / Real.sqrt 3) := by
    simpa [div_eq_mul_inv, Function.comp] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
        contDiff_fst).mul contDiff_const
  have hv : ContDiff ℝ 2 (fun p : Example44AmbDomain ↦ p.1 1 / Real.sqrt 3) := by
    simpa [div_eq_mul_inv, Function.comp] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
        contDiff_fst).mul contDiff_const
  have hx : ContDiff ℝ 2 (fun p : Example44AmbDomain ↦ p.2.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hz : ContDiff ℝ 2 (fun p : Example44AmbDomain ↦ p.2.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_snd.comp contDiff_snd)
  have hw : ContDiff ℝ 2 (fun p : Example44AmbDomain ↦ p.2.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_snd.comp contDiff_snd)
  have hmkC : ∀ {f g : Example44AmbDomain → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      ContDiff ℝ 2 (fun p ↦ (⟨f p, g p⟩ : ℂ)) := by
    intro f g hf hg
    have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
        fun p ↦ Complex.ofRealCLM (f p) + Complex.ofRealCLM (g p) * Complex.I := by
      funext p; exact Complex.mk_eq_add_mul_I (f p) (g p)
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp hf).add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 7 ↦ ℂ)).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr ?_)
  intro k
  fin_cases k
  · exact hmkC (hu.mul hz.cos) (hv.mul hz.cos)
  · exact hmkC (hu.mul hw.cos) (hv.mul hw.cos)
  · exact hmkC (hu.mul hz.sin) (hv.mul hz.sin)
  · exact hmkC (hu.mul hw.sin) (hv.mul hw.sin)
  · exact hmkC hz hw
  · exact hmkC (hu.mul hx.cos) (hv.mul hx.cos)
  · exact hmkC (hu.mul hx.sin) (hv.mul hx.sin)

/-- Smoothness (`C²`) of `example44Embedding`. -/
theorem example44_contMDiff :
    ContMDiff example44I example44AmbI 2 example44Embedding := by
  have hsub : ContMDiff example44I 𝓘(ℝ, Example44AmbDomain) 2
      (fun q : Example44M ↦ (q.1.1, (q.2.1.1, q.2.2.1))) :=
    ((contMDiff_subtype_val (U := example44BaseOpen)).comp contMDiff_fst).prodMk_space
      (((contMDiff_subtype_val (U := example44Fiber1Open)).comp
          (contMDiff_fst.comp contMDiff_snd)).prodMk_space
        ((contMDiff_subtype_val (U := example44Fiber2Open)).comp
          (contMDiff_snd.comp contMDiff_snd)))
  exact example44RawMap_contDiff.contMDiff.comp hsub

private lemma hasMFDerivAt_subtype_val_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (p : U) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) p
      (ContinuousLinearMap.id ℝ E : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p.1) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p (Subtype.val : U → E) =ᶠ[𝓝 p.1] id :=
    (U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := p)).symm
  rw [modelWithCornersSelf_coe, Set.range_id]
  exact ((hasFDerivAt_id (𝕜 := ℝ) p.1).congr_of_eventuallyEq hev).hasFDerivWithinAt

/-- The biwarped product `M_T ×_f M_⊥ ×_σ M_θ` on `Example44M` is non-trivial (`df ≠ 0`). -/
theorem example44_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := example44BaseI) example44_f example44_sigma := by
  intro htriv
  change ∀ (p : Example44Base) (v : TangentSpace example44BaseI p),
    mvfderiv example44BaseI example44_f p v = 0 ∧
      mvfderiv example44BaseI example44_sigma p v = 0 at htriv
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.sqrt 3, 2 * Real.sqrt 3]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hp_mem : p₀ ∈ example44BaseOpen := by
    change (p₀ 0 / Real.sqrt 3 ≠ 0 ∧ p₀ 0 / Real.sqrt 3 ≠ 1) ∧
      (p₀ 1 / Real.sqrt 3 ≠ 0 ∧ p₀ 1 / Real.sqrt 3 ≠ 1)
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_div_cancel_right₀ _ hs3]
    norm_num
  let p : Example44Base := ⟨p₀, hp_mem⟩
  let e₀_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₀ : TangentSpace example44BaseI p := (tangentSpaceCastModel example44BaseI p).symm e₀_vec
  have h1 := (htriv p e₀).1
  have hp₀_val : (p₀ 0 / Real.sqrt 3) ^ 2 + (p₀ 1 / Real.sqrt 3) ^ 2 = 8 := by
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_div_cancel_right₀ _ hs3]
    norm_num
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / Real.sqrt 3)
      ((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p₀ := by
    simpa [div_eq_inv_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p₀)).const_mul
        (Real.sqrt 3)⁻¹
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / Real.sqrt 3)
      ((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ := by
    simpa [div_eq_inv_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p₀)).const_mul
        (Real.sqrt 3)⁻¹
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (y 0 / Real.sqrt 3) ^ 2 + (y 1 / Real.sqrt 3) ^ 2)
      ((2 * (p₀ 0 / Real.sqrt 3)) •
          ((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * (p₀ 1 / Real.sqrt 3)) •
          ((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p₀ :=
    ((hc0.pow 2).add (hc1.pow 2)).congr_fderiv
      (by ext v; simp [smul_apply, add_apply, two_mul])
  have hsqrt := hsq.sqrt (by rw [hp₀_val]; norm_num)
  have hcomp := hsqrt.hasMFDerivAt.comp p (hasMFDerivAt_subtype_val_opens example44BaseOpen p)
  have hval : mvfderiv example44BaseI example44_f p e₀ =
      (1 / (2 * Real.sqrt ((p₀ 0 / Real.sqrt 3) ^ 2 + (p₀ 1 / Real.sqrt 3) ^ 2))) *
        (2 * (p₀ 0 / Real.sqrt 3) * (Real.sqrt 3)⁻¹) := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    have hmf_eq : (mfderiv example44BaseI 𝓘(ℝ, ℝ) example44_f p e₀ : ℝ) = _ :=
      congrArg (fun L : TangentSpace example44BaseI p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (example44_f p) ↦
        (L e₀ : ℝ)) hcomp.mfderiv
    rw [hmf_eq]
    change (((1 / (2 * Real.sqrt ((p₀ 0 / Real.sqrt 3) ^ 2 + (p₀ 1 / Real.sqrt 3) ^ 2))) •
        ((2 * (p₀ 0 / Real.sqrt 3)) •
            ((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (2 * (p₀ 1 / Real.sqrt 3)) •
            ((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) e₀_vec : ℝ) = _
    simp only [smul_apply, add_apply, PiLp.proj_apply, e₀_vec,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hp₀0 : p₀ 0 / Real.sqrt 3 = 2 := by
    simp only [p₀, Matrix.cons_val_zero, mul_div_cancel_right₀ _ hs3]
  rw [hval, hp₀_val, hp₀0] at h1
  have hpos : 0 < (1 / (2 * Real.sqrt 8)) * (2 * 2 * (Real.sqrt 3)⁻¹) := by positivity
  linarith

/-- Exact differential `dφ_q(ξ)` of `example44Embedding` in terms of the coordinate frame
`{U, V, X, Z, W}`. -/
theorem example44_mfderiv_apply (q : Example44M) (ξ : TangentSpace example44I q) :
    mfderiv example44I example44AmbI example44Embedding q ξ =
      (((ξ.1 : EuclideanSpace ℝ (Fin 2)) 0 / Real.sqrt 3) • example44FrameU q) +
      (((ξ.1 : EuclideanSpace ℝ (Fin 2)) 1 / Real.sqrt 3) • example44FrameV q) +
      (((ξ.2.1 : EuclideanSpace ℝ (Fin 1)) 0) • example44FrameX q) +
      (((ξ.2.2 : EuclideanSpace ℝ (Fin 2)) 0) • example44FrameZ q) +
      (((ξ.2.2 : EuclideanSpace ℝ (Fin 2)) 1) • example44FrameW q) := by
  let y : Example44AmbDomain := (q.1.1, (q.2.1.1, q.2.2.1))
  have h0 := (hasMFDerivAt_subtype_val_opens example44BaseOpen q.1).comp q
    (hasMFDerivAt_fst (I := example44BaseI)
      (I' := example44Fiber1I.prod example44Fiber2I) q)
  have h1 := (hasMFDerivAt_subtype_val_opens example44Fiber1Open q.2.1).comp q
    ((hasMFDerivAt_fst (I := example44Fiber1I)
      (I' := example44Fiber2I) q.2).comp q (hasMFDerivAt_snd (I := example44BaseI)
      (I' := example44Fiber1I.prod example44Fiber2I) q))
  have h2 := (hasMFDerivAt_subtype_val_opens example44Fiber2Open q.2.2).comp q
    ((hasMFDerivAt_snd (I := example44Fiber1I)
      (I' := example44Fiber2I) q.2).comp q (hasMFDerivAt_snd (I := example44BaseI)
      (I' := example44Fiber1I.prod example44Fiber2I) q))
  have hsub := h0.prodMk (h1.prodMk h2)
  have hraw_diff : DifferentiableAt ℝ example44RawMap y :=
    example44RawMap_contDiff.differentiable two_ne_zero y
  have htot : HasMFDerivAt example44I example44AmbI
      (example44RawMap ∘ fun r : Example44M ↦ (r.1.1, (r.2.1.1, r.2.2.1))) q _ :=
    hraw_diff.mdifferentiableAt.hasMFDerivAt.comp q hsub
  let v : Example44AmbDomain :=
    ((ξ.1 : EuclideanSpace ℝ (Fin 2)),
      ((ξ.2.1 : EuclideanSpace ℝ (Fin 1)), (ξ.2.2 : EuclideanSpace ℝ (Fin 2))))
  have htot_val : mfderiv example44I example44AmbI
      (example44RawMap ∘ fun r : Example44M ↦ (r.1.1, (r.2.1.1, r.2.2.1))) q ξ =
      fderiv ℝ example44RawMap y v := by
    rw [htot.mfderiv, mfderiv_eq_fderiv]; rfl
  change mfderiv example44I example44AmbI
    (example44RawMap ∘ fun r : Example44M ↦ (r.1.1, (r.2.1.1, r.2.2.1))) q ξ = _
  rw [htot_val]
  let fst₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  let snd₁ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  let fst₂ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
  let snd₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
  have hu : HasFDerivAt (fun p : Example44AmbDomain ↦ p.1 0 / Real.sqrt 3)
      (((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp fst₁) y := by
    simpa [div_eq_inv_mul, fst₁] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y.1)).comp y
        fst₁.hasFDerivAt).const_mul (Real.sqrt 3)⁻¹
  have hv : HasFDerivAt (fun p : Example44AmbDomain ↦ p.1 1 / Real.sqrt 3)
      (((Real.sqrt 3)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp fst₁) y := by
    simpa [div_eq_inv_mul, fst₁] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y.1)).comp y
        fst₁.hasFDerivAt).const_mul (Real.sqrt 3)⁻¹
  have hx : HasFDerivAt (fun p : Example44AmbDomain ↦ p.2.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (fst₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (fst₂.comp snd₁)).hasFDerivAt (x := y)
  have hz : HasFDerivAt (fun p : Example44AmbDomain ↦ p.2.2 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd₂.comp snd₁)).hasFDerivAt (x := y)
  have hw : HasFDerivAt (fun p : Example44AmbDomain ↦ p.2.2 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd₂.comp snd₁)).hasFDerivAt (x := y)
  have hd0 := hasFDerivAt_mkC (hu.mul hz.cos) (hv.mul hz.cos)
  have hd1 := hasFDerivAt_mkC (hu.mul hw.cos) (hv.mul hw.cos)
  have hd2 := hasFDerivAt_mkC (hu.mul hz.sin) (hv.mul hz.sin)
  have hd3 := hasFDerivAt_mkC (hu.mul hw.sin) (hv.mul hw.sin)
  have hd4 := hasFDerivAt_mkC hz hw
  have hd5 := hasFDerivAt_mkC (hu.mul hx.cos) (hv.mul hx.cos)
  have hd6 := hasFDerivAt_mkC (hu.mul hx.sin) (hv.mul hx.sin)
  have hpi : HasFDerivAt (fun p k ↦ example44RawMap p k)
      (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ example44RawMap p k) y) y := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hd0.differentiableAt.hasFDerivAt
    · exact hd1.differentiableAt.hasFDerivAt
    · exact hd2.differentiableAt.hasFDerivAt
    · exact hd3.differentiableAt.hasFDerivAt
    · exact hd4.differentiableAt.hasFDerivAt
    · exact hd5.differentiableAt.hasFDerivAt
    · exact hd6.differentiableAt.hasFDerivAt
  have hf0 : fderiv ℝ (fun p ↦ example44RawMap p 0) y = _ := hd0.fderiv
  have hf1 : fderiv ℝ (fun p ↦ example44RawMap p 1) y = _ := hd1.fderiv
  have hf2 : fderiv ℝ (fun p ↦ example44RawMap p 2) y = _ := hd2.fderiv
  have hf3 : fderiv ℝ (fun p ↦ example44RawMap p 3) y = _ := hd3.fderiv
  have hf4 : fderiv ℝ (fun p ↦ example44RawMap p 4) y = _ := hd4.fderiv
  have hf5 : fderiv ℝ (fun p ↦ example44RawMap p 5) y = _ := hd5.fderiv
  have hf6 : fderiv ℝ (fun p ↦ example44RawMap p 6) y = _ := hd6.fderiv
  have hraw_fderiv : fderiv ℝ example44RawMap y =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ example44RawMap p k) y) :=
    ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 7 ↦ ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi).fderiv
  rw [hraw_fderiv]
  apply PiLp.ext; intro k
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  have hc1 : ∀ (a b c d e f g : ℂ), (![a, b, c, d, e, f, g] : Fin 7 → ℂ) 1 = b :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hc2 : ∀ (a b c d e f g : ℂ), (![a, b, c, d, e, f, g] : Fin 7 → ℂ) 2 = c :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hc3 : ∀ (a b c d e f g : ℂ), (![a, b, c, d, e, f, g] : Fin 7 → ℂ) 3 = d :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hc4 : ∀ (a b c d e f g : ℂ), (![a, b, c, d, e, f, g] : Fin 7 → ℂ) 4 = e :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hc5 : ∀ (a b c d e f g : ℂ), (![a, b, c, d, e, f, g] : Fin 7 → ℂ) 5 = f :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hc6 : ∀ (a b c d e f g : ℂ), (![a, b, c, d, e, f, g] : Fin 7 → ℂ) 6 = g :=
    fun _ _ _ _ _ _ _ ↦ rfl
  fin_cases k
  · dsimp only; have h0 : (⟨0, by decide⟩ : Fin 7) = 0 := rfl; rw [h0]; apply Complex.ext <;>
      (simp only [hf0, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, fst₁, snd₁, snd₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        Matrix.cons_val_zero, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)
  · dsimp only; have h1 : (⟨1, by decide⟩ : Fin 7) = 1 := rfl; rw [h1]; apply Complex.ext <;>
      (simp only [hf1, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, fst₁, snd₁, snd₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        hc1, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)
  · dsimp only; have h2 : (⟨2, by decide⟩ : Fin 7) = 2 := rfl; rw [h2]; apply Complex.ext <;>
      (simp only [hf2, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, fst₁, snd₁, snd₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        hc2, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)
  · dsimp only; have h3 : (⟨3, by decide⟩ : Fin 7) = 3 := rfl; rw [h3]; apply Complex.ext <;>
      (simp only [hf3, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, fst₁, snd₁, snd₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        hc3, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)
  · dsimp only; have h4 : (⟨4, by decide⟩ : Fin 7) = 4 := rfl; rw [h4]; apply Complex.ext <;>
      (simp only [hf4, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, snd₁, snd₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        hc4, ContinuousLinearMap.comp_apply,
        add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)
  · dsimp only; have h5 : (⟨5, by decide⟩ : Fin 7) = 5 := rfl; rw [h5]; apply Complex.ext <;>
      (simp only [hf5, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, fst₁, snd₁, fst₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        hc5, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)
  · dsimp only; have h6 : (⟨6, by decide⟩ : Fin 7) = 6 := rfl; rw [h6]; apply Complex.ext <;>
      (simp only [hf6, example44FrameU, example44FrameV, example44FrameX,
        example44FrameZ, example44FrameW, y, v, fst₁, snd₁, fst₂,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply,
        hc6, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, div_eq_inv_mul]; ring)

private lemma example44_inner_amb (a b : Example44Amb) :
    inner ℝ a b = ∑ k : Fin 7, ((a k).re * (b k).re + (a k).im * (b k).im) := by
  simp [PiLp.inner_apply, Complex.inner, mul_comm]

private lemma example44_sum7 (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_seven, add_assoc]

private lemma vec7_eval (a0 a1 a2 a3 a4 a5 a6 : ℂ) :
    (![a0, a1, a2, a3, a4, a5, a6] 0 = a0) ∧
    (![a0, a1, a2, a3, a4, a5, a6] 1 = a1) ∧
    (![a0, a1, a2, a3, a4, a5, a6] 2 = a2) ∧
    (![a0, a1, a2, a3, a4, a5, a6] 3 = a3) ∧
    (![a0, a1, a2, a3, a4, a5, a6] 4 = a4) ∧
    (![a0, a1, a2, a3, a4, a5, a6] 5 = a5) ∧
    (![a0, a1, a2, a3, a4, a5, a6] 6 = a6) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma example44_frame_inner_basis (q : Example44M) :
    inner ℝ (example44FrameU q) (example44FrameU q) = 3 ∧
    inner ℝ (example44FrameV q) (example44FrameV q) = 3 ∧
    inner ℝ (example44FrameX q) (example44FrameX q) = example44_f q.1 ^ 2 ∧
    inner ℝ (example44FrameZ q) (example44FrameZ q) = example44_sigma q.1 ^ 2 ∧
    inner ℝ (example44FrameW q) (example44FrameW q) = example44_sigma q.1 ^ 2 ∧
    inner ℝ (example44FrameU q) (example44FrameV q) = 0 ∧
    inner ℝ (example44FrameU q) (example44FrameX q) = 0 ∧
    inner ℝ (example44FrameU q) (example44FrameZ q) = 0 ∧
    inner ℝ (example44FrameU q) (example44FrameW q) = 0 ∧
    inner ℝ (example44FrameV q) (example44FrameX q) = 0 ∧
    inner ℝ (example44FrameV q) (example44FrameZ q) = 0 ∧
    inner ℝ (example44FrameV q) (example44FrameW q) = 0 ∧
    inner ℝ (example44FrameX q) (example44FrameZ q) = 0 ∧
    inner ℝ (example44FrameX q) (example44FrameW q) = 0 ∧
    inner ℝ (example44FrameZ q) (example44FrameW q) = 0 := by
  have hf_sq : example44_f q.1 ^ 2 =
      (q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2 := by
    apply Real.sq_sqrt
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs_sq : example44_sigma q.1 ^ 2 =
      1 + (q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2 := by
    apply Real.sq_sqrt
    linarith [sq_nonneg (q.1.1 0 / Real.sqrt 3), sq_nonneg (q.1.1 1 / Real.sqrt 3)]
  have hsc_x : Real.sin (q.2.1.1 0) ^ 2 + Real.cos (q.2.1.1 0) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hsc_z : Real.sin (q.2.2.1 0) ^ 2 + Real.cos (q.2.2.1 0) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hsc_w : Real.sin (q.2.2.1 1) ^ 2 + Real.cos (q.2.2.1 1) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [example44_inner_amb, example44_sum7, example44FrameU, example44FrameV,
      example44FrameX, example44FrameZ, example44FrameW, PiLp.smul_apply, smul_eq_mul,
      (vec7_eval _ _ _ _ _ _ _).1, (vec7_eval _ _ _ _ _ _ _).2.1,
      (vec7_eval _ _ _ _ _ _ _).2.2.1, (vec7_eval _ _ _ _ _ _ _).2.2.2.1,
      (vec7_eval _ _ _ _ _ _ _).2.2.2.2.1, (vec7_eval _ _ _ _ _ _ _).2.2.2.2.2.1,
      (vec7_eval _ _ _ _ _ _ _).2.2.2.2.2.2,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, hf_sq, hs_sq];
     first
     | linear_combination hsc_x + hsc_z + hsc_w
     | linear_combination ((q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2) * hsc_x
     | linear_combination ((q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2) * hsc_z
     | linear_combination ((q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2) * hsc_w
     | ring)

private lemma example44_tripleTangentEquiv_apply (q : Example44M)
    (ξ : TangentSpace example44I q) :
    tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]
  rfl

/-- `example44Embedding` is a `C²` isometric immersion of `M_T ×_f M_⊥ ×_σ M_θ` into `ℂ⁷`. -/
theorem example44_isIsometricImmersion :
    let _ := example44RiemannianBundle
    IsIsometricImmersion example44I example44AmbI 2 example44Embedding := by
  let _ := example44BaseBundle
  let _ := example44Fiber1Bundle
  let _ := example44Fiber2Bundle
  let _ := example44RiemannianBundle
  have hiso : ∀ (q : Example44M) (ξ η : TangentSpace example44I q),
      inner ℝ (mfderiv example44I example44AmbI example44Embedding q ξ)
        (mfderiv example44I example44AmbI example44Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    obtain ⟨hUU, hVV, hXX, hZZ, hWW, hUV, hUX, hUZ, hUW, hVX, hVZ, hVW, hXZ, hXW, hZW⟩ :=
      example44_frame_inner_basis q
    have hVU : inner ℝ (example44FrameV q) (example44FrameU q) = 0 := by
      rw [real_inner_comm]; exact hUV
    have hXU : inner ℝ (example44FrameX q) (example44FrameU q) = 0 := by
      rw [real_inner_comm]; exact hUX
    have hZU : inner ℝ (example44FrameZ q) (example44FrameU q) = 0 := by
      rw [real_inner_comm]; exact hUZ
    have hWU : inner ℝ (example44FrameW q) (example44FrameU q) = 0 := by
      rw [real_inner_comm]; exact hUW
    have hXV : inner ℝ (example44FrameX q) (example44FrameV q) = 0 := by
      rw [real_inner_comm]; exact hVX
    have hZV : inner ℝ (example44FrameZ q) (example44FrameV q) = 0 := by
      rw [real_inner_comm]; exact hVZ
    have hWV : inner ℝ (example44FrameW q) (example44FrameV q) = 0 := by
      rw [real_inner_comm]; exact hVW
    have hZX : inner ℝ (example44FrameZ q) (example44FrameX q) = 0 := by
      rw [real_inner_comm]; exact hXZ
    have hWX : inner ℝ (example44FrameW q) (example44FrameX q) = 0 := by
      rw [real_inner_comm]; exact hXW
    have hWZ : inner ℝ (example44FrameW q) (example44FrameZ q) = 0 := by
      rw [real_inner_comm]; exact hZW
    rw [example44_mfderiv_apply q ξ, example44_mfderiv_apply q η]
    have hlin : ∀ (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
        inner ℝ (a₁ • example44FrameU q + a₂ • example44FrameV q + a₃ • example44FrameX q +
            a₄ • example44FrameZ q + a₅ • example44FrameW q)
          (b₁ • example44FrameU q + b₂ • example44FrameV q + b₃ • example44FrameX q +
            b₄ • example44FrameZ q + b₅ • example44FrameW q) =
          3 * (a₁ * b₁ + a₂ * b₂) + example44_f q.1 ^ 2 * (a₃ * b₃) +
            example44_sigma q.1 ^ 2 * (a₄ * b₄ + a₅ * b₅) := by
      intro a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hUU, hVV, hXX, hZZ, hWW, hUV, hUX, hUZ, hUW, hVX, hVZ, hVW,
        hXZ, hXW, hZW, hVU, hXU, hZU, hWU, hXV, hZV, hWV, hZX, hWX, hWZ]
      ring
    change inner ℝ
        ((((ξ.1 : EuclideanSpace ℝ (Fin 2)) 0 / Real.sqrt 3) • example44FrameU q) +
          (((ξ.1 : EuclideanSpace ℝ (Fin 2)) 1 / Real.sqrt 3) • example44FrameV q) +
          (((ξ.2.1 : EuclideanSpace ℝ (Fin 1)) 0) • example44FrameX q) +
          (((ξ.2.2 : EuclideanSpace ℝ (Fin 2)) 0) • example44FrameZ q) +
          (((ξ.2.2 : EuclideanSpace ℝ (Fin 2)) 1) • example44FrameW q))
        ((((η.1 : EuclideanSpace ℝ (Fin 2)) 0 / Real.sqrt 3) • example44FrameU q) +
          (((η.1 : EuclideanSpace ℝ (Fin 2)) 1 / Real.sqrt 3) • example44FrameV q) +
          (((η.2.1 : EuclideanSpace ℝ (Fin 1)) 0) • example44FrameX q) +
          (((η.2.2 : EuclideanSpace ℝ (Fin 2)) 0) • example44FrameZ q) +
          (((η.2.2 : EuclideanSpace ℝ (Fin 2)) 1) • example44FrameW q)) =
      inner ℝ ξ η
    rw [hlin, example44_isBiwarpedProduct.inner_eq]
    simp only [example44_tripleTangentEquiv_apply]
    change 3 * (ξ.1 0 / Real.sqrt 3 * (η.1 0 / Real.sqrt 3) +
          ξ.1 1 / Real.sqrt 3 * (η.1 1 / Real.sqrt 3)) +
        example44_f q.1 ^ 2 * (ξ.2.1 0 * η.2.1 0) +
        example44_sigma q.1 ^ 2 * (ξ.2.2 0 * η.2.2 0 + ξ.2.2 1 * η.2.2 1) =
      inner ℝ ξ.1 η.1 + example44_f q.1 ^ 2 * inner ℝ ξ.2.1 η.2.1 +
        example44_sigma q.1 ^ 2 * inner ℝ ξ.2.2 η.2.2
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
    rw [h3]
    ring
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨example44_contMDiff, hiso⟩

private lemma example44_J_frame_inner (q : Example44M) :
    inner ℝ (Complex.I • example44FrameX q) (example44FrameU q) = 0 ∧
    inner ℝ (Complex.I • example44FrameX q) (example44FrameV q) = 0 ∧
    inner ℝ (Complex.I • example44FrameX q) (example44FrameX q) = 0 ∧
    inner ℝ (Complex.I • example44FrameX q) (example44FrameZ q) = 0 ∧
    inner ℝ (Complex.I • example44FrameX q) (example44FrameW q) = 0 ∧
    inner ℝ (Complex.I • example44FrameZ q) (example44FrameU q) = 0 ∧
    inner ℝ (Complex.I • example44FrameZ q) (example44FrameV q) = 0 ∧
    inner ℝ (Complex.I • example44FrameZ q) (example44FrameX q) = 0 ∧
    inner ℝ (Complex.I • example44FrameZ q) (example44FrameZ q) = 0 ∧
    inner ℝ (Complex.I • example44FrameZ q) (example44FrameW q) = 1 ∧
    inner ℝ (Complex.I • example44FrameW q) (example44FrameU q) = 0 ∧
    inner ℝ (Complex.I • example44FrameW q) (example44FrameV q) = 0 ∧
    inner ℝ (Complex.I • example44FrameW q) (example44FrameX q) = 0 ∧
    inner ℝ (Complex.I • example44FrameW q) (example44FrameZ q) = -1 ∧
    inner ℝ (Complex.I • example44FrameW q) (example44FrameW q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [example44_inner_amb, example44_sum7, example44FrameU, example44FrameV,
      example44FrameX, example44FrameZ, example44FrameW, PiLp.smul_apply, smul_eq_mul,
      (vec7_eval _ _ _ _ _ _ _).1, (vec7_eval _ _ _ _ _ _ _).2.1,
      (vec7_eval _ _ _ _ _ _ _).2.2.1, (vec7_eval _ _ _ _ _ _ _).2.2.2.1,
      (vec7_eval _ _ _ _ _ _ _).2.2.2.2.1, (vec7_eval _ _ _ _ _ _ _).2.2.2.2.2.1,
      (vec7_eval _ _ _ _ _ _ _).2.2.2.2.2.2,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im];
     ring)

/-- Slant angle function `θ(u, v) = arccos(1 / (1 + u² + v²))` on `Example44M`. -/
@[expose] def example44SlantAngle (q : Example44M) : ℝ :=
  Real.arccos (1 / example44_sigma q.1 ^ 2)

private lemma inner_tangentSpace_amb (z : Example44Amb) (u v : TangentSpace example44AmbI z) :
    inner ℝ u v =
      inner ℝ (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v) :=
  rfl

private lemma example44_fromTangentSpace_mfderiv_apply (q : Example44M)
    (ξ : TangentSpace example44I q) :
    NormedSpace.fromTangentSpace (example44Embedding q)
        (mfderiv example44I example44AmbI example44Embedding q ξ) =
      ((tangentSpaceCastModel example44BaseI q.1 (tripleTangentEquiv q ξ).1 0 / Real.sqrt 3) •
        example44FrameU q) +
      ((tangentSpaceCastModel example44BaseI q.1 (tripleTangentEquiv q ξ).1 1 / Real.sqrt 3) •
        example44FrameV q) +
      ((tangentSpaceCastModel example44Fiber1I q.2.1 (tripleTangentEquiv q ξ).2.1 0) •
        example44FrameX q) +
      ((tangentSpaceCastModel example44Fiber2I q.2.2 (tripleTangentEquiv q ξ).2.2 0) •
        example44FrameZ q) +
      ((tangentSpaceCastModel example44Fiber2I q.2.2 (tripleTangentEquiv q ξ).2.2 1) •
        example44FrameW q) := by
  rw [example44_tripleTangentEquiv_apply, NormedSpace.fromTangentSpace_apply,
    example44_mfderiv_apply]
  rfl

private lemma inner_fiber2_eq (p : Example44Fiber2)
    (u v : TangentSpace example44Fiber2I p) :
    let _ := example44Fiber2Bundle
    inner ℝ u v =
      inner ℝ (tangentSpaceCastModel example44Fiber2I p u)
        (tangentSpaceCastModel example44Fiber2I p v) :=
  rfl

private lemma example44_slantTanOp_fiber2 (q : Example44M) (a b : ℝ) :
    let _ := example44RiemannianBundle
    slantTanOp example44I example44AmbI example44_isIsometricImmersion example44J q
      ((0 : TangentSpace example44BaseI q.1),
        ((0 : TangentSpace example44Fiber1I q.2.1),
          (WithLp.toLp 2 ![a, b] : TangentSpace example44Fiber2I q.2.2))) =
    ((0 : TangentSpace example44BaseI q.1),
      ((0 : TangentSpace example44Fiber1I q.2.1),
        (WithLp.toLp 2 ![-(b / example44_sigma q.1 ^ 2),
          a / example44_sigma q.1 ^ 2] : TangentSpace example44Fiber2I q.2.2))) := by
  intro _
  let _ := example44BaseBundle
  let _ := example44Fiber1Bundle
  let _ := example44Fiber2Bundle
  let v : TangentSpace example44I q :=
    ((0 : TangentSpace example44BaseI q.1),
      ((0 : TangentSpace example44Fiber1I q.2.1),
        (WithLp.toLp 2 ![a, b] : TangentSpace example44Fiber2I q.2.2)))
  let Tv : TangentSpace example44I q :=
    ((0 : TangentSpace example44BaseI q.1),
      ((0 : TangentSpace example44Fiber1I q.2.1),
        (WithLp.toLp 2 ![-(b / example44_sigma q.1 ^ 2),
          a / example44_sigma q.1 ^ 2] : TangentSpace example44Fiber2I q.2.2)))
  change slantTanOp example44I example44AmbI example44_isIsometricImmersion example44J q v = Tv
  apply ext_inner_right ℝ; intro η
  let η₂ : EuclideanSpace ℝ (Fin 2) :=
    tangentSpaceCastModel example44Fiber2I q.2.2 (tripleTangentEquiv q η).2.2
  have hlhs : inner ℝ
      (slantTanOp example44I example44AmbI example44_isIsometricImmersion example44J q v) η =
      a * η₂ 1 - b * η₂ 0 := by
    have hsum := mfderiv_slantTanOp_add_slantNormOp example44I example44AmbI
      example44_isIsometricImmersion example44J q v
    have horth_norm : inner ℝ
        (slantNormOp example44I example44AmbI example44_isIsometricImmersion example44J q v)
        (mfderiv example44I example44AmbI example44Embedding q η) = 0 :=
      inner_slantNormOp_mfderiv_eq_zero example44I example44AmbI
        example44_isIsometricImmersion example44J q v η
    have hv1 : tangentSpaceCastModel example44BaseI q.1 (tripleTangentEquiv q v).1 = 0 := by
      rw [example44_tripleTangentEquiv_apply]; rfl
    have hv21 : tangentSpaceCastModel example44Fiber1I q.2.1 (tripleTangentEquiv q v).2.1 = 0 := by
      rw [example44_tripleTangentEquiv_apply]; rfl
    have hv22 : tangentSpaceCastModel example44Fiber2I q.2.2 (tripleTangentEquiv q v).2.2 =
        WithLp.toLp 2 ![a, b] := by
      rw [example44_tripleTangentEquiv_apply]; rfl
    obtain ⟨_, _, _, _, _, hZU, hZV, hZX, hZZ_I, hZW_I, hWU, hWV, hWX, hWZ_I, hWW_I⟩ :=
      example44_J_frame_inner q
    rw [← example44_isIsometricImmersion.inner_mfderiv q, eq_sub_of_add_eq hsum, inner_sub_left,
      horth_norm, sub_zero, inner_tangentSpace_amb, example44J_apply,
      example44_fromTangentSpace_mfderiv_apply q v,
      example44_fromTangentSpace_mfderiv_apply q η, hv1, hv21, hv22]
    simp only [PiLp.zero_apply, zero_div, zero_smul, zero_add, smul_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [smul_comm Complex.I, smul_comm Complex.I]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hZU, hZV, hZX, hZZ_I, hZW_I, hWU, hWV, hWX, hWZ_I, hWW_I]
    change _ = a * η₂ 1 - b * η₂ 0
    ring
  have hrhs : inner ℝ Tv η = a * η₂ 1 - b * η₂ 0 := by
    have hTv1 : (tripleTangentEquiv q Tv).1 = 0 := by
      rw [example44_tripleTangentEquiv_apply]
    have hTv21 : (tripleTangentEquiv q Tv).2.1 = 0 := by
      rw [example44_tripleTangentEquiv_apply]
    have hTv22 : tangentSpaceCastModel example44Fiber2I q.2.2 (tripleTangentEquiv q Tv).2.2 =
        WithLp.toLp 2 ![-(b / example44_sigma q.1 ^ 2), a / example44_sigma q.1 ^ 2] := by
      rw [example44_tripleTangentEquiv_apply]; rfl
    rw [example44_isBiwarpedProduct.inner_eq, hTv1, hTv21, inner_zero_left, inner_zero_left,
      mul_zero, add_zero, zero_add, inner_fiber2_eq q.2.2, hTv22]
    change example44_sigma q.1 ^ 2 *
      inner ℝ (WithLp.toLp 2 ![-(b / example44_sigma q.1 ^ 2), a / example44_sigma q.1 ^ 2] :
        EuclideanSpace ℝ (Fin 2)) η₂ = a * η₂ 1 - b * η₂ 0
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(example44_sigma_pos q.1).ne']
    ring
  exact hlhs.trans hrhs.symm

/-- Generalized `J`-induced submanifold structure of order 1 on `M_T ×_f M_⊥ ×_σ M_θ` in `ℂ⁷`,
with `𝒟^T` holomorphic, `𝒟^⊥` totally real, and `𝒟^θ` pointwise slant with slant function
`θ(u, v) = arccos(1 / (1 + u² + v²))`. -/
@[expose] def example44_generalizedJInduced :
    let _ := example44RiemannianBundle
    GeneralizedJInducedOrderOne example44_isIsometricImmersion example44J :=
  let _ := example44RiemannianBundle
  { distT := baseDistribution
    distPerp := fiber₁Distribution
    distTheta := fiber₂Distribution
    slantAngle := example44SlantAngle
    distT_holomorphic := by
      rw [isHolomorphicDist_iff]
      intro q ξ hξ
      obtain ⟨hξ1, hξ2⟩ := hξ
      let ξ₀ : EuclideanSpace ℝ (Fin 2) :=
        tangentSpaceCastModel example44BaseI q.1 (tripleTangentEquiv q ξ).1
      let η : TangentSpace example44I q :=
        (tripleTangentEquiv q).symm
          ((tangentSpaceCastModel example44BaseI q.1).symm (WithLp.toLp 2 ![-ξ₀ 1, ξ₀ 0]), (0, 0))
      refine ⟨η, ?_, ?_⟩
      · change (tripleTangentEquiv q η).2.1 = 0 ∧ (tripleTangentEquiv q η).2.2 = 0
        simp only [η, ContinuousLinearEquiv.apply_symm_apply, and_self]
      · apply (NormedSpace.fromTangentSpace (example44Embedding q)).injective
        rw [example44J_apply,
          example44_fromTangentSpace_mfderiv_apply q ξ,
          example44_fromTangentSpace_mfderiv_apply q η, hξ1, hξ2]
        have hIV : Complex.I • example44FrameV q = -example44FrameU q := by
          rw [example44FrameV, smul_smul, Complex.I_mul_I, neg_one_smul]
        simp only [η, ContinuousLinearEquiv.apply_symm_apply, map_zero, PiLp.zero_apply,
          zero_smul, add_zero, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [smul_add, smul_comm Complex.I, smul_comm Complex.I, hIV]
        change (ξ₀ 0 / Real.sqrt 3) • example44FrameV q +
            (ξ₀ 1 / Real.sqrt 3) • -example44FrameU q =
          (-ξ₀ 1 / Real.sqrt 3) • example44FrameU q +
            (ξ₀ 0 / Real.sqrt 3) • example44FrameV q
        module
    distPerp_totallyReal := by
      rw [isTotallyRealDist_iff]
      intro q ξ hξ
      obtain ⟨hξ0, hξ2⟩ := hξ
      rw [mem_normalSpace_iff]
      intro η
      rw [inner_tangentSpace_amb, example44J_apply,
        example44_fromTangentSpace_mfderiv_apply q η,
        example44_fromTangentSpace_mfderiv_apply q ξ, hξ0, hξ2]
      obtain ⟨hXU, hXV, hXX, hXZ, hXW, _⟩ := example44_J_frame_inner q
      simp only [map_zero, PiLp.zero_apply, zero_div, zero_smul, zero_add, add_zero]
      rw [smul_comm Complex.I, real_inner_comm]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hXU, hXV, hXX, hXZ, hXW, mul_zero, add_zero]
    distTheta_pointwiseSlant := by
      rw [isPointwiseSlantDist_iff]
      intro q ξ hξ
      obtain ⟨hξ0, hξ1⟩ := hξ
      simp only [example44_tripleTangentEquiv_apply] at hξ0 hξ1
      have hs_pos : 0 < example44_sigma q.1 ^ 2 := sq_pos_of_pos (example44_sigma_pos q.1)
      have hξ_eq : ξ =
          ((0 : TangentSpace example44BaseI q.1),
            ((0 : TangentSpace example44Fiber1I q.2.1),
              (WithLp.toLp 2 ![ξ.2.2 0, ξ.2.2 1] : TangentSpace example44Fiber2I q.2.2))) := by
        refine Prod.ext hξ0 (Prod.ext hξ1 ?_)
        apply PiLp.ext; intro i
        fin_cases i <;> rfl
      have hT_eq := example44_slantTanOp_fiber2 q (ξ.2.2 0) (ξ.2.2 1)
      have hTT_eq := example44_slantTanOp_fiber2 q
        (-(ξ.2.2 1 / example44_sigma q.1 ^ 2)) (ξ.2.2 0 / example44_sigma q.1 ^ 2)
      have hT1 :
          slantTanOp example44I example44AmbI example44_isIsometricImmersion example44J q ξ =
            ((0 : TangentSpace example44BaseI q.1),
              ((0 : TangentSpace example44Fiber1I q.2.1),
                (WithLp.toLp 2 ![-(ξ.2.2 1 / example44_sigma q.1 ^ 2),
                  ξ.2.2 0 / example44_sigma q.1 ^ 2] :
                  TangentSpace example44Fiber2I q.2.2))) :=
        (congrArg _ hξ_eq).trans hT_eq
      have hT2 :
          slantTanOp example44I example44AmbI example44_isIsometricImmersion example44J q
            (slantTanOp example44I example44AmbI example44_isIsometricImmersion example44J q ξ) =
            ((0 : TangentSpace example44BaseI q.1),
              ((0 : TangentSpace example44Fiber1I q.2.1),
                (WithLp.toLp 2
                  ![-(ξ.2.2 0 / example44_sigma q.1 ^ 2 / example44_sigma q.1 ^ 2),
                    -(ξ.2.2 1 / example44_sigma q.1 ^ 2) / example44_sigma q.1 ^ 2] :
                  TangentSpace example44Fiber2I q.2.2))) :=
        (congrArg _ hT1).trans hTT_eq
      have hcos : Real.cos (example44SlantAngle q) = 1 / example44_sigma q.1 ^ 2 := by
        apply Real.cos_arccos
        · linarith [div_pos zero_lt_one hs_pos]
        · rw [div_le_one hs_pos]
          have hs_sq : example44_sigma q.1 ^ 2 =
              1 + (q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2 :=
            Real.sq_sqrt (add_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _))
          linarith [sq_nonneg (q.1.1 0 / Real.sqrt 3), sq_nonneg (q.1.1 1 / Real.sqrt 3)]
      rw [hT2, hcos]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : EuclideanSpace ℝ (Fin 2)) =
          (-(1 / example44_sigma q.1 ^ 2) ^ 2) • (ξ.1 : EuclideanSpace ℝ (Fin 2))
        rw [hξ0]
        exact (smul_zero (-(1 / example44_sigma q.1 ^ 2) ^ 2)).symm
      · change (0 : EuclideanSpace ℝ (Fin 1)) =
          (-(1 / example44_sigma q.1 ^ 2) ^ 2) • (ξ.2.1 : EuclideanSpace ℝ (Fin 1))
        rw [hξ1]
        exact (smul_zero (-(1 / example44_sigma q.1 ^ 2) ^ 2)).symm
      · apply PiLp.ext; intro i
        change (WithLp.toLp 2
            ![-(ξ.2.2 0 / example44_sigma q.1 ^ 2 / example44_sigma q.1 ^ 2),
              -(ξ.2.2 1 / example44_sigma q.1 ^ 2) / example44_sigma q.1 ^ 2] :
            EuclideanSpace ℝ (Fin 2)) i =
          (-(1 / example44_sigma q.1 ^ 2) ^ 2 • (ξ.2.2 : EuclideanSpace ℝ (Fin 2))) i
        fin_cases i <;>
          (dsimp only
           simp only [PiLp.smul_apply, smul_eq_mul]
           field_simp [hs_pos.ne']
           simp)
    orthogonal_T_perp := by
      intro q u v hu hv
      let _ := example44BaseBundle; let _ := example44Fiber1Bundle; let _ := example44Fiber2Bundle
      exact example44_isBiwarpedProduct.inner_eq_zero_of_base_fiber₁ hu hv
    orthogonal_T_theta := by
      intro q u v hu hv
      let _ := example44BaseBundle; let _ := example44Fiber1Bundle; let _ := example44Fiber2Bundle
      exact example44_isBiwarpedProduct.inner_eq_zero_of_base_fiber₂ hu hv
    orthogonal_perp_theta := by
      intro q u v hu hv
      let _ := example44BaseBundle; let _ := example44Fiber1Bundle; let _ := example44Fiber2Bundle
      exact example44_isBiwarpedProduct.inner_eq_zero_of_fiber₁_fiber₂ hu hv
    sup_eq_top := by
      intro q; ext ξ
      simp only [Submodule.mem_sup, Submodule.mem_top]
      let vT : TangentSpace example44I q := (ξ.1, (0, 0))
      let vPerp : TangentSpace example44I q := (0, (ξ.2.1, 0))
      let vTheta : TangentSpace example44I q := (0, (0, ξ.2.2))
      have hmem_T : vT ∈ baseDistribution q := by
        change (tripleTangentEquiv q vT).2.1 = 0 ∧ (tripleTangentEquiv q vT).2.2 = 0
        simp only [example44_tripleTangentEquiv_apply]
        exact ⟨rfl, rfl⟩
      have hmem_perp : vPerp ∈ fiber₁Distribution q := by
        change (tripleTangentEquiv q vPerp).1 = 0 ∧ (tripleTangentEquiv q vPerp).2.2 = 0
        simp only [example44_tripleTangentEquiv_apply]
        exact ⟨rfl, rfl⟩
      have hmem_theta : vTheta ∈ fiber₂Distribution q := by
        change (tripleTangentEquiv q vTheta).1 = 0 ∧ (tripleTangentEquiv q vTheta).2.1 = 0
        simp only [example44_tripleTangentEquiv_apply]
        exact ⟨rfl, rfl⟩
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨vT + vPerp,
        ⟨vT, hmem_T, vPerp, hmem_perp, rfl⟩, vTheta, hmem_theta, ?_⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change ξ.1 + 0 + 0 = ξ.1; simp
      · change 0 + ξ.2.1 + 0 = ξ.2.1; simp
      · change 0 + 0 + ξ.2.2 = ξ.2.2; simp }

/-- `example44_generalizedJInduced` is proper (`𝒟^T ≠ {0}`, `𝒟^⊥ ≠ {0}`, and
`θ(u, v) ∈ (0, π / 2)` everywhere on `Example44M`). -/
theorem example44_isProper :
    let _ := example44RiemannianBundle
    GeneralizedJInducedOrderOne.IsProper example44_generalizedJInduced := by
  let _ := example44RiemannianBundle
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.sqrt 3, 2 * Real.sqrt 3]
  have hp₀ : p₀ ∈ example44BaseOpen := by
    change (p₀ 0 / Real.sqrt 3 ≠ 0 ∧ p₀ 0 / Real.sqrt 3 ≠ 1) ∧
      (p₀ 1 / Real.sqrt 3 ≠ 0 ∧ p₀ 1 / Real.sqrt 3 ≠ 1)
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_right₀ _ hs3]
    norm_num
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hx₁ : x₁ ∈ example44Fiber1Open := by
    change 0 < x₁ 0 ∧ x₁ 0 < Real.pi / 2
    simp only [x₁, Matrix.cons_val_zero]
    exact ⟨by norm_num, by linarith [Real.two_le_pi]⟩
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hz₂ : z₂ ∈ example44Fiber2Open := by
    change (0 < z₂ 0 ∧ z₂ 0 < Real.pi / 2) ∧ (0 < z₂ 1 ∧ z₂ 1 < Real.pi / 2)
    simp only [z₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by norm_num, by linarith [Real.two_le_pi]⟩, ⟨by norm_num, by linarith [Real.two_le_pi]⟩⟩
  let q₀ : Example44M := (⟨p₀, hp₀⟩, (⟨x₁, hx₁⟩, ⟨z₂, hz₂⟩))
  have hT_ne : ∃ q : Example44M, example44_generalizedJInduced.distT q ≠ ⊥ := by
    refine ⟨q₀, fun hbot ↦ ?_⟩
    dsimp only [example44_generalizedJInduced] at hbot
    let v₀ : TangentSpace example44I q₀ := (WithLp.toLp 2 ![1, 0], (0, 0))
    have hv₀ : v₀ ∈ baseDistribution q₀ := by
      change (tripleTangentEquiv q₀ v₀).2.1 = 0 ∧ (tripleTangentEquiv q₀ v₀).2.2 = 0
      simp only [example44_tripleTangentEquiv_apply]
      exact ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hv₀
    have h0' := congrArg (fun t : TangentSpace example44I q₀ ↦
      WithLp.ofLp (t.1 : EuclideanSpace ℝ (Fin 2)) 0) hv₀
    change (1 : ℝ) = 0 at h0'
    norm_num at h0'
  have hPerp_ne : ∃ q : Example44M, example44_generalizedJInduced.distPerp q ≠ ⊥ := by
    refine ⟨q₀, fun hbot ↦ ?_⟩
    dsimp only [example44_generalizedJInduced] at hbot
    let w₀ : TangentSpace example44I q₀ := (0, (WithLp.toLp 2 ![1], 0))
    have hw₀ : w₀ ∈ fiber₁Distribution q₀ := by
      change (tripleTangentEquiv q₀ w₀).1 = 0 ∧ (tripleTangentEquiv q₀ w₀).2.2 = 0
      simp only [example44_tripleTangentEquiv_apply]
      exact ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hw₀
    have h0' := congrArg (fun t : TangentSpace example44I q₀ ↦
      WithLp.ofLp (t.2.1 : EuclideanSpace ℝ (Fin 1)) 0) hw₀
    change (1 : ℝ) = 0 at h0'
    norm_num at h0'
  have hAngle : ∀ q : Example44M,
      0 < example44_generalizedJInduced.slantAngle q ∧
        example44_generalizedJInduced.slantAngle q < Real.pi / 2 := by
    intro q
    dsimp only [example44_generalizedJInduced, example44SlantAngle]
    have hs_gt : 1 < example44_sigma q.1 ^ 2 := by
      have hs_sq : example44_sigma q.1 ^ 2 =
          1 + (q.1.1 0 / Real.sqrt 3) ^ 2 + (q.1.1 1 / Real.sqrt 3) ^ 2 :=
        Real.sq_sqrt (add_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _))
      have hu : 0 < (q.1.1 0 / Real.sqrt 3) ^ 2 := sq_pos_of_ne_zero q.1.2.1.1
      have hv : 0 ≤ (q.1.1 1 / Real.sqrt 3) ^ 2 := sq_nonneg _
      linarith
    have hpos : 0 < 1 / example44_sigma q.1 ^ 2 := div_pos zero_lt_one (by linarith)
    have hlt1 : 1 / example44_sigma q.1 ^ 2 < 1 := (div_lt_one (by linarith)).mpr hs_gt
    exact ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi_div_two.mpr hpos⟩
  exact ⟨hT_ne, hPerp_ne, hAngle⟩

end Example44

end Papers.arxiv_1611_08469

end
