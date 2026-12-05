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
public import Papers.arxiv_1611_08469.ErratumCor41

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Counterexample to Printed Corollary 4.2 (`arXiv:1611.08469v1`)

Section 4.1 (`main.tex` lines 398–400) claims that there do not exist (non-trivial) biwarped
product submanifolds of type `M_θ ×_f M_T ×_σ M_⊥` in a Kähler manifold `M̄` with `M_θ` proper
pointwise slant or proper slant, `M_T` holomorphic, and `M_⊥` totally real. While `df = 0` holds
universally (`nonexistence_biwarped_theta_T_perp` in `ExistenceExample.lean`), `dσ` need not vanish
when `f ≡ 1`.

This module constructs an explicit global non-trivial biwarped product submanifold
`U ×_1 ℝ² ×_σ ℝ → ℂ⁵` refuting printed Corollary 4.2 (`erratum_cor42_counterexample`), where
`U = {(z₁, z₂) ∈ ℝ² | z₁ > 0}`, `f₁ ≡ 1`, `σ(z₁, z₂) = √(z₁² + z₂²)`, and `M_θ = U` is proper
slant (hence also proper pointwise slant) with constant slant angle `θ₀ = π / 4 ∈ (0, π / 2)`.

## Main declarations

- `Papers.arxiv_1611_08469.Cor42M`, `Papers.arxiv_1611_08469.cor42Embedding`,
  `Papers.arxiv_1611_08469.cor42_isBiwarpedProduct`,
  `Papers.arxiv_1611_08469.cor42_isIsometricImmersion`,
  `Papers.arxiv_1611_08469.erratum_cor42_counterexample`: global non-trivial
  `M_θ ×_1 M_T ×_σ M_⊥` counterexample in `ℂ⁵` refuting printed Corollary 4.2.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 4.1):

- Refutes the printed `IsTrivialBiwarpedProduct` conclusion of Corollary 4.2 (`lines 398–400`; see
  `ExistenceExample.lean` for the sharp `df₁ = 0` claim and `README.md` (`## Formalization Notes`)).

## Formalization notes

Printed Corollary 4.2 (`main.tex` lines 398–400) is false as stated when `f ≡ 1` and `σ` is
non-constant. See `README.md (`## Formalization Notes`)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section Cor42Counterexample

/-- Open proper slant base `M_θ = {(z₁, z₂) ∈ ℝ² | z₁ > 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def cor42BaseOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous

/-- Proper slant base manifold `M_θ = {(z₁, z₂) ∈ ℝ² | z₁ > 0}`. -/
abbrev Cor42Base := cor42BaseOpen

/-- Model with corners on `Cor42Base`. -/
abbrev cor42BaseI :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- First fiber `M_T = ℝ²`, holomorphic. -/
abbrev Cor42Fiber1 := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `Cor42Fiber1`. -/
abbrev cor42Fiber1I : ModelWithCorners ℝ Cor42Fiber1 Cor42Fiber1 := 𝓘(ℝ, Cor42Fiber1)

/-- Second fiber `M_⊥ = ℝ¹`, totally real. -/
abbrev Cor42Fiber2 := EuclideanSpace ℝ (Fin 1)

/-- Model with corners on `Cor42Fiber2`. -/
abbrev cor42Fiber2I : ModelWithCorners ℝ Cor42Fiber2 Cor42Fiber2 := 𝓘(ℝ, Cor42Fiber2)

/-- Product manifold `M = U × (ℝ² × ℝ¹)`. -/
abbrev Cor42M := Cor42Base × (Cor42Fiber1 × Cor42Fiber2)

/-- Product model with corners on `Cor42M`. -/
abbrev cor42I := cor42BaseI.prod (cor42Fiber1I.prod cor42Fiber2I)

/-- Non-constant second warping function `σ(z₁, z₂) = √(z₁² + z₂²)`. -/
@[expose] def cor42_f₂ (p : Cor42Base) : ℝ :=
  Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)

theorem cor42_f₂_pos (p : Cor42Base) : 0 < cor42_f₂ p := by
  apply Real.sqrt_pos.mpr
  have hz : 0 < p.1 0 := p.2
  linarith [sq_pos_of_pos hz, sq_nonneg (p.1 1)]

theorem cor42_f₂_mdifferentiable : MDiff cor42_f₂ := by
  have hz0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  intro p
  have hne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := by
    have hz : 0 < p.1 0 := p.2
    linarith [sq_pos_of_pos hz, sq_nonneg (p.1 1)]
  exact ((((hz0.contDiffAt.pow 2).add (hz1.contDiffAt.pow 2)).sqrt
    hne).contMDiffAt.mdifferentiableAt (by simp)).comp p
    (hasMFDerivAt_subtype_val_open cor42BaseOpen p).mdifferentiableAt

/-- Local `RiemannianBundle` on `Cor42Base`. -/
@[reducible] def cor42BaseBundle :
    RiemannianBundle (fun p : Cor42Base ↦ TangentSpace cor42BaseI p) :=
  euclideanOpenRiemannianBundle cor42BaseOpen

/-- Local biwarped product `RiemannianBundle` on `Cor42M` with `f₁ ≡ 1` and `f₂ = σ`. -/
@[reducible] def cor42RiemannianBundle :
    RiemannianBundle (fun q : Cor42M ↦ TangentSpace cor42I q) :=
  let _ := cor42BaseBundle
  ⟨biwarpedProdRiemannianMetric (I₀ := cor42BaseI) (I₁ := cor42Fiber1I)
    (I₂ := cor42Fiber2I) RiemannianBundle.g
    (fun _ ↦ (1 : ℝ)) cor42_f₂
    (fun _ ↦ one_ne_zero) (fun p ↦ (cor42_f₂_pos p).ne')
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `Cor42M` carries the biwarped product metric `U ×_1 ℝ² ×_σ ℝ¹`. -/
theorem cor42_isBiwarpedProduct :
    let _ := cor42BaseBundle
    let _ := cor42RiemannianBundle
    IsBiwarpedProduct cor42BaseI cor42Fiber1I cor42Fiber2I
      Cor42Base Cor42Fiber1 Cor42Fiber2 (fun _ ↦ (1 : ℝ)) cor42_f₂ := by
  let _ := cor42BaseBundle
  let _ := cor42RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]; rfl

/-- The biwarped product on `Cor42M` is non-trivial (`dσ ≠ 0` at `(1, 0)`). -/
theorem cor42_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := cor42BaseI) (fun _ ↦ (1 : ℝ)) cor42_f₂ := by
  intro htriv
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp₀ : p₀ ∈ cor42BaseOpen := by change (0 : ℝ) < p₀ 0; simp [p₀]
  let p : Cor42Base := ⟨p₀, hp₀⟩
  let e₀_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₀ : TangentSpace cor42BaseI p := (tangentSpaceCastModel cor42BaseI p).symm e₀_vec
  have h2 := (htriv p e₀).2
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * p₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ := by
    refine ((hc0.pow 2).add (hc1.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [two_mul]
  have hne : p₀ 0 ^ 2 + p₀ 1 ^ 2 ≠ 0 := by simp [p₀]
  have hsqrt := hsum.sqrt hne
  have hcomp := hsqrt.hasMFDerivAt.comp p (hasMFDerivAt_subtype_val_open cor42BaseOpen p)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h2
  have hmf : (mfderiv cor42BaseI 𝓘(ℝ, ℝ) cor42_f₂ p e₀ : ℝ) =
      (1 / (2 * Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2))) *
        (2 * p₀ 0 * e₀_vec 0 + 2 * p₀ 1 * e₀_vec 1) := by
    have heq : (mfderiv cor42BaseI 𝓘(ℝ, ℝ) cor42_f₂ p e₀ : ℝ) = _ :=
      congrArg (fun L : TangentSpace cor42BaseI p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (cor42_f₂ p) ↦
        (L e₀ : ℝ)) hcomp.mfderiv
    rw [heq]
    change (((1 / (2 * Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2))) •
      ((2 * p₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) e₀_vec : ℝ) = _
    simp only [smul_apply, add_apply, smul_eq_mul]
    rfl
  rw [hmf] at h2
  dsimp only [p₀, e₀_vec] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  norm_num at h2

/-- Global immersion `φ : U × (ℝ² × ℝ¹) → ℂ⁵` refuting printed Corollary 4.2:
`φ((z₁, z₂), (u, v), x) = (u + iv, z₁ cos x + i (z₂ cos x / √2), z₂ cos x / √2,`
`z₁ sin x + i (z₂ sin x / √2), z₂ sin x / √2)`. -/
def cor42Embedding (q : Cor42M) : EuclideanComplexAmb 5 :=
  let z₁ := q.1.1 0; let z₂ := q.1.1 1
  let u := q.2.1 0; let v := q.2.1 1
  let x := q.2.2 0
  let s := (Real.sqrt 2)⁻¹
  WithLp.toLp 2 ![
    ⟨u, v⟩,
    ⟨z₁ * Real.cos x, s * z₂ * Real.cos x⟩,
    ⟨s * z₂ * Real.cos x, 0⟩,
    ⟨z₁ * Real.sin x, s * z₂ * Real.sin x⟩,
    ⟨s * z₂ * Real.sin x, 0⟩]

private abbrev Cor42Dom :=
  EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))

private def cor42RawMap (y : Cor42Dom) : EuclideanComplexAmb 5 :=
  let z₁ := y.1 0; let z₂ := y.1 1
  let u := y.2.1 0; let v := y.2.1 1
  let x := y.2.2 0
  let s := (Real.sqrt 2)⁻¹
  WithLp.toLp 2 ![
    ⟨u, v⟩,
    ⟨z₁ * Real.cos x, s * z₂ * Real.cos x⟩,
    ⟨s * z₂ * Real.cos x, 0⟩,
    ⟨z₁ * Real.sin x, s * z₂ * Real.sin x⟩,
    ⟨s * z₂ * Real.sin x, 0⟩]

private def cor42RawZ1 (q : Cor42M) : EuclideanComplexAmb 5 :=
  let x := q.2.2 0
  WithLp.toLp 2 ![0, ⟨Real.cos x, 0⟩, 0, ⟨Real.sin x, 0⟩, 0]

private def cor42RawZ2 (q : Cor42M) : EuclideanComplexAmb 5 :=
  let x := q.2.2 0; let s := (Real.sqrt 2)⁻¹
  WithLp.toLp 2 ![0, ⟨0, s * Real.cos x⟩, ⟨s * Real.cos x, 0⟩,
    ⟨0, s * Real.sin x⟩, ⟨s * Real.sin x, 0⟩]

private def cor42RawU : EuclideanComplexAmb 5 := WithLp.toLp 2 ![⟨1, 0⟩, 0, 0, 0, 0]
private def cor42RawV : EuclideanComplexAmb 5 := Complex.I • cor42RawU

private def cor42RawX (q : Cor42M) : EuclideanComplexAmb 5 :=
  let z₁ := q.1.1 0; let z₂ := q.1.1 1; let x := q.2.2 0; let s := (Real.sqrt 2)⁻¹
  WithLp.toLp 2 ![
    0,
    ⟨-z₁ * Real.sin x, -s * z₂ * Real.sin x⟩,
    ⟨-s * z₂ * Real.sin x, 0⟩,
    ⟨z₁ * Real.cos x, s * z₂ * Real.cos x⟩,
    ⟨s * z₂ * Real.cos x, 0⟩]

private lemma cor42_rawMap_contDiff : ContDiff ℝ 2 cor42RawMap := by
  have hz₁ : ContDiff ℝ 2 (fun y : Cor42Dom ↦ y.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      contDiff_fst
  have hz₂ : ContDiff ℝ 2 (fun y : Cor42Dom ↦ y.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      contDiff_fst
  have hu : ContDiff ℝ 2 (fun y : Cor42Dom ↦ y.2.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hv : ContDiff ℝ 2 (fun y : Cor42Dom ↦ y.2.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hx : ContDiff ℝ 2 (fun y : Cor42Dom ↦ y.2.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_snd.comp contDiff_snd)
  have hsz₂ : ContDiff ℝ 2 (fun y : Cor42Dom ↦ (Real.sqrt 2)⁻¹ * y.1 1) := contDiff_const.mul hz₂
  have hmkC {f g : Cor42Dom → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
      ContDiff ℝ 2 (fun y ↦ (⟨f y, g y⟩ : ℂ)) := by
    have hfun : (fun y ↦ (⟨f y, g y⟩ : ℂ)) =
        fun y ↦ Complex.ofRealCLM (f y) + Complex.ofRealCLM (g y) * Complex.I :=
      funext fun y ↦ Complex.mk_eq_add_mul_I (f y) (g y)
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp hf).add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k
  · exact hmkC hu hv
  · exact hmkC (hz₁.mul hx.cos) (hsz₂.mul hx.cos)
  · exact hmkC (hsz₂.mul hx.cos) contDiff_const
  · exact hmkC (hz₁.mul hx.sin) (hsz₂.mul hx.sin)
  · exact hmkC (hsz₂.mul hx.sin) contDiff_const

theorem cor42_contMDiff : ContMDiff cor42I (euclideanComplexAmbI 5) 2 cor42Embedding := by
  have hsub : ContMDiff cor42I 𝓘(ℝ, Cor42Dom) 2
      (fun q : Cor42M ↦ (q.1.1, (q.2.1, q.2.2))) :=
    ((contMDiff_subtype_val (U := cor42BaseOpen)).comp contMDiff_fst).prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  exact cor42_rawMap_contDiff.contMDiff.comp hsub

private lemma cor42_fromTangentSpace_mfderiv (q : Cor42M) (ξ : TangentSpace cor42I q) :
    NormedSpace.fromTangentSpace (cor42Embedding q)
        (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q ξ) =
      (ξ.1 0) • cor42RawZ1 q + (ξ.1 1) • cor42RawZ2 q +
        (ξ.2.1 0) • cor42RawU + (ξ.2.1 1) • cor42RawV + (ξ.2.2 0) • cor42RawX q := by
  let y : Cor42Dom := (q.1.1, (q.2.1, q.2.2))
  have h0 := (hasMFDerivAt_subtype_val_open cor42BaseOpen q.1).comp q
    (hasMFDerivAt_fst (I := cor42BaseI) (I' := cor42Fiber1I.prod cor42Fiber2I) q)
  have h1 := (hasMFDerivAt_fst (I := cor42Fiber1I) (I' := cor42Fiber2I) q.2).comp q
    (hasMFDerivAt_snd (I := cor42BaseI) (I' := cor42Fiber1I.prod cor42Fiber2I) q)
  have h2 := (hasMFDerivAt_snd (I := cor42Fiber1I) (I' := cor42Fiber2I) q.2).comp q
    (hasMFDerivAt_snd (I := cor42BaseI) (I' := cor42Fiber1I.prod cor42Fiber2I) q)
  have htot : HasMFDerivAt cor42I (euclideanComplexAmbI 5)
      (cor42RawMap ∘ fun r : Cor42M ↦ (r.1.1, (r.2.1, r.2.2))) q _ :=
    (cor42_rawMap_contDiff.differentiable two_ne_zero y).mdifferentiableAt.hasMFDerivAt.comp q
      (h0.prodMk (h1.prodMk h2))
  let v : Cor42Dom := (ξ.1, (ξ.2.1, ξ.2.2))
  have htot_val : NormedSpace.fromTangentSpace (cor42Embedding q)
      (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q ξ) =
      fderiv ℝ cor42RawMap y v := by
    change NormedSpace.fromTangentSpace (cor42Embedding q)
      (mfderiv cor42I (euclideanComplexAmbI 5)
        (cor42RawMap ∘ fun r : Cor42M ↦ (r.1.1, (r.2.1, r.2.2))) q ξ) = _
    rw [htot.mfderiv, mfderiv_eq_fderiv]; rfl
  rw [htot_val]
  let fst₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  let snd₁ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  let fst₂ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
  let snd₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
  have hz₁ : HasFDerivAt (fun p : Cor42Dom ↦ p.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp fst₁) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp fst₁).hasFDerivAt
  have hz₂ : HasFDerivAt (fun p : Cor42Dom ↦ p.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp fst₁) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp fst₁).hasFDerivAt
  have hu : HasFDerivAt (fun p : Cor42Dom ↦ p.2.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst₂.comp snd₁)).hasFDerivAt
  have hv : HasFDerivAt (fun p : Cor42Dom ↦ p.2.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst₂.comp snd₁)).hasFDerivAt
  have hx : HasFDerivAt (fun p : Cor42Dom ↦ p.2.2 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (snd₂.comp snd₁)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (snd₂.comp snd₁)).hasFDerivAt
  have hmkC {f g : Cor42Dom → ℝ} {f' g' : Cor42Dom →L[ℝ] ℝ}
      (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
      HasFDerivAt (fun p ↦ (⟨f p, g p⟩ : ℂ))
        (Complex.ofRealCLM.comp f' + g'.smulRight Complex.I) y := by
    have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
        fun p ↦ Complex.ofRealCLM (f p) + g p • Complex.I :=
      funext fun p ↦ (Complex.mk_eq_add_mul_I (f p) (g p)).trans (by simp [Complex.real_smul])
    rw [hfun]; exact (Complex.ofRealCLM.hasFDerivAt.comp y hf).add (hg.smul_const Complex.I)
  have hsz₂ := hz₂.const_mul (Real.sqrt 2)⁻¹
  have hd0 := hmkC hu hv
  have hd1 := hmkC (hz₁.mul hx.cos) (hsz₂.mul hx.cos)
  have hd2 := hmkC (hsz₂.mul hx.cos) (hasFDerivAt_const (0 : ℝ) y)
  have hd3 := hmkC (hz₁.mul hx.sin) (hsz₂.mul hx.sin)
  have hd4 := hmkC (hsz₂.mul hx.sin) (hasFDerivAt_const (0 : ℝ) y)
  have hpi : HasFDerivAt (fun p k ↦ cor42RawMap p k)
      (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ cor42RawMap p k) y) y := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hd0.differentiableAt.hasFDerivAt
    · exact hd1.differentiableAt.hasFDerivAt
    · exact hd2.differentiableAt.hasFDerivAt
    · exact hd3.differentiableAt.hasFDerivAt
    · exact hd4.differentiableAt.hasFDerivAt
  have hraw : fderiv ℝ cor42RawMap y =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ cor42RawMap p k) y) :=
    ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi).fderiv
  have vec5_0 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 0 = a0 := rfl
  have vec5_1 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 1 = a1 := rfl
  have vec5_2 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 2 = a2 := rfl
  have vec5_3 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 3 = a3 := rfl
  have vec5_4 (a0 a1 a2 a3 a4 : ℂ) : ![a0, a1, a2, a3, a4] 4 = a4 := rfl
  have amb5_ext {a b : EuclideanComplexAmb 5} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
      (h2 : a 2 = b 2) (h3 : a 3 = b 3) (h4 : a 4 = b 4) : a = b :=
    PiLp.ext <| Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
      Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_succ.mpr ⟨h3,
        Fin.forall_fin_succ.mpr ⟨h4, Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩⟩
  have hpair (f' g' : Cor42Dom →L[ℝ] ℝ) (w : Cor42Dom) :
      (Complex.ofRealCLM.comp f' + g'.smulRight Complex.I) w = (⟨f' w, g' w⟩ : ℂ) :=
    Complex.ext (by simp [Complex.ofRealCLM_apply]) (by simp [Complex.ofRealCLM_apply])
  have hf0 : fderiv ℝ (fun p ↦ cor42RawMap p 0) y = _ := hd0.fderiv
  have hf1 : fderiv ℝ (fun p ↦ cor42RawMap p 1) y = _ := hd1.fderiv
  have hf2 : fderiv ℝ (fun p ↦ cor42RawMap p 2) y = _ := hd2.fderiv
  have hf3 : fderiv ℝ (fun p ↦ cor42RawMap p 3) y = _ := hd3.fderiv
  have hf4 : fderiv ℝ (fun p ↦ cor42RawMap p 4) y = _ := hd4.fderiv
  rw [hraw]
  dsimp only [cor42RawZ1, cor42RawZ2, cor42RawU, cor42RawV, cor42RawX]
  rw [euclideanComplex_smul_I_toLp]
  refine amb5_ext ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.add_apply,
      PiLp.smul_apply, Complex.real_smul]
  · change fderiv ℝ (fun p ↦ cor42RawMap p 0) y v = _
    rw [show fderiv ℝ (fun p ↦ cor42RawMap p 0) y v = ⟨ξ.2.1 0, ξ.2.1 1⟩ from by
      rw [hf0, hpair]; rfl]
    repeat rw [vec5_0]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor42RawMap p 1) y v = _
    rw [show fderiv ℝ (fun p ↦ cor42RawMap p 1) y v =
        ⟨q.1.1 0 * (-Real.sin (q.2.2 0) * ξ.2.2 0) + Real.cos (q.2.2 0) * ξ.1 0,
          ((Real.sqrt 2)⁻¹ * q.1.1 1) * (-Real.sin (q.2.2 0) * ξ.2.2 0) +
            Real.cos (q.2.2 0) * ((Real.sqrt 2)⁻¹ * ξ.1 1)⟩ from by
      rw [hf1, hpair]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rfl]
    repeat rw [vec5_1]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor42RawMap p 2) y v = _
    rw [show fderiv ℝ (fun p ↦ cor42RawMap p 2) y v =
        ⟨((Real.sqrt 2)⁻¹ * q.1.1 1) * (-Real.sin (q.2.2 0) * ξ.2.2 0) +
            Real.cos (q.2.2 0) * ((Real.sqrt 2)⁻¹ * ξ.1 1), 0⟩ from by
      rw [hf2, hpair]
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
      rfl]
    repeat rw [vec5_2]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor42RawMap p 3) y v = _
    rw [show fderiv ℝ (fun p ↦ cor42RawMap p 3) y v =
        ⟨q.1.1 0 * (Real.cos (q.2.2 0) * ξ.2.2 0) + Real.sin (q.2.2 0) * ξ.1 0,
          ((Real.sqrt 2)⁻¹ * q.1.1 1) * (Real.cos (q.2.2 0) * ξ.2.2 0) +
            Real.sin (q.2.2 0) * ((Real.sqrt 2)⁻¹ * ξ.1 1)⟩ from by
      rw [hf3, hpair]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rfl]
    repeat rw [vec5_3]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor42RawMap p 4) y v = _
    rw [show fderiv ℝ (fun p ↦ cor42RawMap p 4) y v =
        ⟨((Real.sqrt 2)⁻¹ * q.1.1 1) * (Real.cos (q.2.2 0) * ξ.2.2 0) +
            Real.sin (q.2.2 0) * ((Real.sqrt 2)⁻¹ * ξ.1 1), 0⟩ from by
      rw [hf4, hpair]
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
      rfl]
    repeat rw [vec5_4]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring

private lemma cor42_smul_I_toLp (a0 a1 a2 a3 a4 : ℂ) :
    Complex.I • (WithLp.toLp 2 ![a0, a1, a2, a3, a4] : EuclideanComplexAmb 5) =
      WithLp.toLp 2 ![Complex.I * a0, Complex.I * a1, Complex.I * a2,
        Complex.I * a3, Complex.I * a4] := by
  apply PiLp.ext; intro k; fin_cases k <;> rfl

private lemma cor42_inner_toLp (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℂ) :
    inner ℝ (WithLp.toLp 2 ![a0, a1, a2, a3, a4] : EuclideanComplexAmb 5)
        (WithLp.toLp 2 ![b0, b1, b2, b3, b4] : EuclideanComplexAmb 5) =
      (a0.re * b0.re + a0.im * b0.im) + (a1.re * b1.re + a1.im * b1.im) +
      (a2.re * b2.re + a2.im * b2.im) + (a3.re * b3.re + a3.im * b3.im) +
      (a4.re * b4.re + a4.im * b4.im) := by
  rw [euclideanComplex_inner_amb 5, Fin.sum_univ_five]; rfl

private lemma cor42Raw_frame_inner (q : Cor42M) :
    inner ℝ (cor42RawZ1 q) (cor42RawZ1 q) = 1 ∧
    inner ℝ (cor42RawZ2 q) (cor42RawZ2 q) = 1 ∧
    inner ℝ cor42RawU cor42RawU = 1 ∧
    inner ℝ cor42RawV cor42RawV = 1 ∧
    inner ℝ (cor42RawX q) (cor42RawX q) = q.1.1 0 ^ 2 + q.1.1 1 ^ 2 ∧
    inner ℝ (cor42RawZ1 q) (cor42RawZ2 q) = 0 ∧
    inner ℝ (cor42RawZ1 q) cor42RawU = 0 ∧
    inner ℝ (cor42RawZ1 q) cor42RawV = 0 ∧
    inner ℝ (cor42RawZ1 q) (cor42RawX q) = 0 ∧
    inner ℝ (cor42RawZ2 q) cor42RawU = 0 ∧
    inner ℝ (cor42RawZ2 q) cor42RawV = 0 ∧
    inner ℝ (cor42RawZ2 q) (cor42RawX q) = 0 ∧
    inner ℝ cor42RawU cor42RawV = 0 ∧
    inner ℝ cor42RawU (cor42RawX q) = 0 ∧
    inner ℝ cor42RawV (cor42RawX q) = 0 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [cor42RawZ1, cor42RawZ2, cor42RawV, cor42RawU, cor42RawX]
    try rw [cor42_smul_I_toLp]
    rw [cor42_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    first | done | ((try rw [hinv2]); rw [Real.cos_sq' (q.2.2 0)]; ring)

private lemma cor42Raw_J_frame_inner (q : Cor42M) :
    inner ℝ (Complex.I • cor42RawZ1 q) (cor42RawZ1 q) = 0 ∧
    inner ℝ (Complex.I • cor42RawZ1 q) (cor42RawZ2 q) = (Real.sqrt 2)⁻¹ ∧
    inner ℝ (Complex.I • cor42RawZ1 q) cor42RawU = 0 ∧
    inner ℝ (Complex.I • cor42RawZ1 q) cor42RawV = 0 ∧
    inner ℝ (Complex.I • cor42RawZ1 q) (cor42RawX q) = 0 ∧
    inner ℝ (Complex.I • cor42RawZ2 q) (cor42RawZ1 q) = -(Real.sqrt 2)⁻¹ ∧
    inner ℝ (Complex.I • cor42RawZ2 q) (cor42RawZ2 q) = 0 ∧
    inner ℝ (Complex.I • cor42RawZ2 q) cor42RawU = 0 ∧
    inner ℝ (Complex.I • cor42RawZ2 q) cor42RawV = 0 ∧
    inner ℝ (Complex.I • cor42RawZ2 q) (cor42RawX q) = 0 ∧
    inner ℝ (Complex.I • cor42RawX q) (cor42RawZ1 q) = 0 ∧
    inner ℝ (Complex.I • cor42RawX q) (cor42RawZ2 q) = 0 ∧
    inner ℝ (Complex.I • cor42RawX q) cor42RawU = 0 ∧
    inner ℝ (Complex.I • cor42RawX q) cor42RawV = 0 ∧
    inner ℝ (Complex.I • cor42RawX q) (cor42RawX q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [cor42RawZ1, cor42RawZ2, cor42RawV, cor42RawU, cor42RawX]
    rw [cor42_smul_I_toLp]; try rw [cor42_smul_I_toLp]
    rw [cor42_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    first | done | (rw [Real.cos_sq' (q.2.2 0)]; ring)

private lemma cor42_tripleTangentEquiv_apply (q : Cor42M) (ξ : TangentSpace cor42I q) :
    tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

private lemma cor42_tangentSpace_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) (u v : TangentSpace 𝓘(ℝ, E) p) :
    inner ℝ u v =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E) p u) (tangentSpaceCastModel 𝓘(ℝ, E) p v) :=
  rfl

private lemma cor42_biwarped_inner_eq (q : Cor42M) (ξ η : TangentSpace cor42I q) :
    let _ := cor42BaseBundle
    let _ := cor42RiemannianBundle
    inner ℝ ξ η = (ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1) +
      (ξ.2.1 0 * η.2.1 0 + ξ.2.1 1 * η.2.1 1) +
      (q.1.1 0 ^ 2 + q.1.1 1 ^ 2) * (ξ.2.2 0 * η.2.2 0) := by
  intro _ _
  rw [cor42_isBiwarpedProduct.inner_eq]
  have hf2_sq : cor42_f₂ q.1 ^ 2 = q.1.1 0 ^ 2 + q.1.1 1 ^ 2 := by
    apply Real.sq_sqrt
    have hz : 0 < q.1.1 0 := q.1.2
    linarith [sq_pos_of_pos hz, sq_nonneg (q.1.1 1)]
  have h0 : inner ℝ (tripleTangentEquiv q ξ).1 (tripleTangentEquiv q η).1 =
      ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1 := by
    rw [euclideanOpenRiemannianBundle_inner cor42BaseOpen q.1]
    have hξ : tangentSpaceCastModel cor42BaseI q.1 (tripleTangentEquiv q ξ).1 =
        (ξ.1 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg (fun t : TangentSpace cor42BaseI q.1 × _ ↦
          tangentSpaceCastModel cor42BaseI q.1 t.1)
        (cor42_tripleTangentEquiv_apply q ξ)
    have hη : tangentSpaceCastModel cor42BaseI q.1 (tripleTangentEquiv q η).1 =
        (η.1 : EuclideanSpace ℝ (Fin 2)) :=
      congrArg (fun t : TangentSpace cor42BaseI q.1 × _ ↦
          tangentSpaceCastModel cor42BaseI q.1 t.1)
        (cor42_tripleTangentEquiv_apply q η)
    rw [hξ, hη]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h1 : inner ℝ (tripleTangentEquiv q ξ).2.1 (tripleTangentEquiv q η).2.1 =
      ξ.2.1 0 * η.2.1 0 + ξ.2.1 1 * η.2.1 1 := by
    rw [cor42_tangentSpace_inner q.2.1]
    have hξ : tangentSpaceCastModel cor42Fiber1I q.2.1 (tripleTangentEquiv q ξ).2.1 =
        (ξ.2.1 : Cor42Fiber1) :=
      congrArg (fun t : _ × TangentSpace cor42Fiber1I q.2.1 × _ ↦
          tangentSpaceCastModel cor42Fiber1I q.2.1 t.2.1)
        (cor42_tripleTangentEquiv_apply q ξ)
    have hη : tangentSpaceCastModel cor42Fiber1I q.2.1 (tripleTangentEquiv q η).2.1 =
        (η.2.1 : Cor42Fiber1) :=
      congrArg (fun t : _ × TangentSpace cor42Fiber1I q.2.1 × _ ↦
          tangentSpaceCastModel cor42Fiber1I q.2.1 t.2.1)
        (cor42_tripleTangentEquiv_apply q η)
    rw [hξ, hη]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h2 : inner ℝ (tripleTangentEquiv q ξ).2.2 (tripleTangentEquiv q η).2.2 =
      ξ.2.2 0 * η.2.2 0 := by
    rw [cor42_tangentSpace_inner q.2.2]
    have hξ : tangentSpaceCastModel cor42Fiber2I q.2.2 (tripleTangentEquiv q ξ).2.2 =
        (ξ.2.2 : Cor42Fiber2) :=
      congrArg (fun t : _ × _ × TangentSpace cor42Fiber2I q.2.2 ↦
          tangentSpaceCastModel cor42Fiber2I q.2.2 t.2.2)
        (cor42_tripleTangentEquiv_apply q ξ)
    have hη : tangentSpaceCastModel cor42Fiber2I q.2.2 (tripleTangentEquiv q η).2.2 =
        (η.2.2 : Cor42Fiber2) :=
      congrArg (fun t : _ × _ × TangentSpace cor42Fiber2I q.2.2 ↦
          tangentSpaceCastModel cor42Fiber2I q.2.2 t.2.2)
        (cor42_tripleTangentEquiv_apply q η)
    rw [hξ, hη]
    simp [PiLp.inner_apply, mul_comm]
  rw [h0, h1, h2, hf2_sq]; ring

/-- `cor42Embedding` is a `C²` isometric immersion of `U ×_1 ℝ² ×_σ ℝ¹` into `ℂ⁵`. -/
theorem cor42_isIsometricImmersion :
    let _ := cor42BaseBundle
    let _ := cor42RiemannianBundle
    IsIsometricImmersion cor42I (euclideanComplexAmbI 5) 2 cor42Embedding := by
  let _ := cor42BaseBundle
  let _ := cor42RiemannianBundle
  have hiso : ∀ (q : Cor42M) (ξ η : TangentSpace cor42I q),
      inner ℝ (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q ξ)
        (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    obtain ⟨h11, h22, hUU, hVV, hXX, h12, h1U, h1V, h1X, h2U, h2V, h2X, hUV, hUX, hVX⟩ :=
      cor42Raw_frame_inner q
    have hs {a b : EuclideanComplexAmb 5} (h : inner ℝ a b = 0) : inner ℝ b a = 0 :=
      (real_inner_comm a b).trans h
    have hlin : ∀ (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
        inner ℝ (a₁ • cor42RawZ1 q + a₂ • cor42RawZ2 q + a₃ • cor42RawU +
            a₄ • cor42RawV + a₅ • cor42RawX q)
          (b₁ • cor42RawZ1 q + b₂ • cor42RawZ2 q + b₃ • cor42RawU +
            b₄ • cor42RawV + b₅ • cor42RawX q) =
          (a₁ * b₁ + a₂ * b₂) + (a₃ * b₃ + a₄ * b₄) +
            (q.1.1 0 ^ 2 + q.1.1 1 ^ 2) * (a₅ * b₅) := by
      intro a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h11, h22, hUU, hVV, hXX, h12, h1U, h1V, h1X, h2U, h2V, h2X, hUV,
        hUX, hVX, hs h12, hs h1U, hs h1V, hs h1X, hs h2U, hs h2V, hs h2X, hs hUV, hs hUX,
        hs hVX]
      ring
    change inner ℝ (NormedSpace.fromTangentSpace (cor42Embedding q)
        (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q ξ))
      (NormedSpace.fromTangentSpace (cor42Embedding q)
        (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q η)) = inner ℝ ξ η
    rw [cor42_fromTangentSpace_mfderiv q ξ, cor42_fromTangentSpace_mfderiv q η,
      hlin, cor42_biwarped_inner_eq q ξ η]
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨cor42_contMDiff, hiso⟩

private lemma cor42_slantTanOp_base (q : Cor42M) (a b : ℝ) :
    let _ := cor42BaseBundle
    let _ := cor42RiemannianBundle
    let s := (Real.sqrt 2)⁻¹
    slantTanOp cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
        (euclideanComplexJ 5) q
        ((WithLp.toLp 2 ![a, b] : TangentSpace cor42BaseI q.1),
          ((0 : TangentSpace cor42Fiber1I q.2.1),
            (0 : TangentSpace cor42Fiber2I q.2.2))) =
      ((WithLp.toLp 2 ![-s * b, s * a] : TangentSpace cor42BaseI q.1),
        ((0 : TangentSpace cor42Fiber1I q.2.1),
          (0 : TangentSpace cor42Fiber2I q.2.2))) := by
  intro _ _ s
  let _ := cor42BaseBundle
  let _ := cor42RiemannianBundle
  let v : TangentSpace cor42I q := (WithLp.toLp 2 ![a, b], (0, 0))
  let Tv : TangentSpace cor42I q := (WithLp.toLp 2 ![-s * b, s * a], (0, 0))
  change slantTanOp cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
    (euclideanComplexJ 5) q v = Tv
  apply ext_inner_right ℝ; intro η
  have hlhs : inner ℝ (slantTanOp cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5) q v) η = s * (a * η.1 1 - b * η.1 0) := by
    have hsum := mfderiv_slantTanOp_add_slantNormOp cor42I (euclideanComplexAmbI 5)
      cor42_isIsometricImmersion (euclideanComplexJ 5) q v
    have horth := inner_slantNormOp_mfderiv_eq_zero cor42I (euclideanComplexAmbI 5)
      cor42_isIsometricImmersion (euclideanComplexJ 5) q v η
    obtain ⟨hJ11, hJ12, hJ1U, hJ1V, hJ1X, hJ21, hJ22, hJ2U, hJ2V, hJ2X, _⟩ :=
      cor42Raw_J_frame_inner q
    rw [← cor42_isIsometricImmersion.inner_mfderiv q, eq_sub_of_add_eq hsum, inner_sub_left,
      horth, sub_zero]
    change inner ℝ (NormedSpace.fromTangentSpace (cor42Embedding q)
        (euclideanComplexJ 5 (cor42Embedding q)
          (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q v)))
      (NormedSpace.fromTangentSpace (cor42Embedding q)
        (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q η)) = _
    rw [euclideanComplexJ_apply, cor42_fromTangentSpace_mfderiv q v,
      cor42_fromTangentSpace_mfderiv q η]
    have hv0 : (v.1 : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
    have hv1 : (v.1 : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
    have hv2 : v.2.1 0 = 0 := rfl; have hv3 : v.2.1 1 = 0 := rfl; have hv4 : v.2.2 0 = 0 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    simp only [zero_smul, add_zero, smul_add]
    rw [smul_comm Complex.I, smul_comm Complex.I]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hJ11, hJ12, hJ1U, hJ1V, hJ1X, hJ21, hJ22, hJ2U, hJ2V, hJ2X]
    dsimp only [s]; ring
  have hrhs : inner ℝ Tv η = s * (a * η.1 1 - b * η.1 0) := by
    rw [cor42_biwarped_inner_eq q Tv η]
    have h0 : (Tv.1 : EuclideanSpace ℝ (Fin 2)) 0 = -s * b := rfl
    have h1 : (Tv.1 : EuclideanSpace ℝ (Fin 2)) 1 = s * a := rfl
    have h2 : Tv.2.1 0 = 0 := rfl; have h3 : Tv.2.1 1 = 0 := rfl; have h4 : Tv.2.2 0 = 0 := rfl
    rw [h0, h1, h2, h3, h4]; ring
  exact hlhs.trans hrhs.symm

/-- **Erratum Counterexample for Corollary 4.2 (`main.tex` lines 398–400)**:
`cor42Embedding : U ×_1 ℝ² ×_σ ℝ¹ → ℂ⁵` (`U = {(z₁, z₂) | z₁ > 0}`) is a genuine global
**non-trivial** biwarped product submanifold (`f₁ ≡ 1`, `σ(z₁, z₂) = √(z₁² + z₂²)`,
`¬IsTrivialBiwarpedProduct`) satisfying every hypothesis of Corollary 4.2: `M_θ = U` is proper
slant (hence also proper pointwise slant) with constant slant angle `π / 4 ∈ (0, π / 2)`,
`M_T = ℝ²` is holomorphic, and `M_⊥ = ℝ¹` is totally real. -/
theorem erratum_cor42_counterexample :
    let _ := cor42BaseBundle
    let _ := cor42RiemannianBundle
    IsBiwarpedProduct cor42BaseI cor42Fiber1I cor42Fiber2I
      Cor42Base Cor42Fiber1 Cor42Fiber2 (fun _ ↦ (1 : ℝ)) cor42_f₂ ∧
    ¬IsTrivialBiwarpedProduct (I₀ := cor42BaseI) (fun _ ↦ (1 : ℝ)) cor42_f₂ ∧
    (euclideanComplexJ 5).IsKahlerStructure ∧
    IsSlantDist cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5)
      (baseDistribution (I₀ := cor42BaseI) (I₁ := cor42Fiber1I) (I₂ := cor42Fiber2I))
      (Real.pi / 4) ∧
    IsPointwiseSlantDist cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5)
      (baseDistribution (I₀ := cor42BaseI) (I₁ := cor42Fiber1I) (I₂ := cor42Fiber2I))
      (fun _ ↦ Real.pi / 4) ∧
    (0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2) ∧
    IsHolomorphicDist cor42I (euclideanComplexAmbI 5) cor42Embedding (euclideanComplexJ 5)
      (fiber₁Distribution (I₀ := cor42BaseI) (I₁ := cor42Fiber1I) (I₂ := cor42Fiber2I)) ∧
    IsTotallyRealDist cor42I (euclideanComplexAmbI 5) cor42Embedding (euclideanComplexJ 5)
      (fiber₂Distribution (I₀ := cor42BaseI) (I₁ := cor42Fiber1I) (I₂ := cor42Fiber2I)) ∧
    (∀ p₀, 0 < cor42_f₂ p₀) ∧ MDiff cor42_f₂ := by
  let _ := cor42BaseBundle
  let _ := cor42RiemannianBundle
  have hsl : IsSlantDist cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5)
      (baseDistribution (I₀ := cor42BaseI) (I₁ := cor42Fiber1I) (I₂ := cor42Fiber2I))
      (Real.pi / 4) := by
    rw [isSlantDist_iff cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5) _ (Real.pi / 4)]
    intro q ξ ⟨hξ1, hξ2⟩
    simp only [cor42_tripleTangentEquiv_apply] at hξ1 hξ2
    have hξ_eq : ξ = ((WithLp.toLp 2 ![ξ.1 0, ξ.1 1] : TangentSpace cor42BaseI q.1),
        ((0 : TangentSpace cor42Fiber1I q.2.1), (0 : TangentSpace cor42Fiber2I q.2.2))) :=
      Prod.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl) (Prod.ext hξ1 hξ2)
    have hT1 := (congrArg (slantTanOp cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5) q) hξ_eq).trans (cor42_slantTanOp_base q (ξ.1 0) (ξ.1 1))
    have hT2 := (congrArg (slantTanOp cor42I (euclideanComplexAmbI 5) cor42_isIsometricImmersion
      (euclideanComplexJ 5) q) hT1).trans (cor42_slantTanOp_base q _ _)
    have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hT2, hcos_sq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have hsmul (c : ℝ) (i : Fin 2) :
          ((c • ξ).1 : EuclideanSpace ℝ (Fin 2)) i = c * ξ.1 i := rfl
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [hsmul]; dsimp only; rw [Matrix.cons_val_zero]
        linarith [show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * ξ.1 0) = (1 / 2 : ℝ) * ξ.1 0 by
          rw [← mul_assoc, hinv2]]
      · rw [hsmul]; dsimp only; rw [Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * ξ.1 1) = (1 / 2 : ℝ) * ξ.1 1 by
          rw [← mul_assoc, hinv2]]
    · change (0 : Cor42Fiber1) = -(1 / 2 : ℝ) • ξ.2.1
      rw [hξ1]; exact (smul_zero _).symm
    · change (0 : Cor42Fiber2) = -(1 / 2 : ℝ) • ξ.2.2
      rw [hξ2]; exact (smul_zero _).symm
  refine ⟨cor42_isBiwarpedProduct, cor42_not_trivial, euclideanComplexJ_isKahlerStructure 5,
    hsl, (isSlantDist_iff_pointwiseSlantDist cor42I (euclideanComplexAmbI 5)
      cor42_isIsometricImmersion (euclideanComplexJ 5) _ (Real.pi / 4)).mp hsl,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_, cor42_f₂_pos, cor42_f₂_mdifferentiable⟩
  · rw [isHolomorphicDist_iff]
    intro q ξ ⟨hξ0, hξ2⟩
    simp only [cor42_tripleTangentEquiv_apply] at hξ0 hξ2
    have hξ0' : (ξ.1 : EuclideanSpace ℝ (Fin 2)) = 0 := hξ0
    have hξ2' : ξ.2.2 = 0 := hξ2
    let η : TangentSpace cor42I q := (0, (WithLp.toLp 2 ![-ξ.2.1 1, ξ.2.1 0], 0))
    refine ⟨η, ⟨congrArg (fun t ↦ t.1) (cor42_tripleTangentEquiv_apply q _),
      congrArg (fun t ↦ t.2.2) (cor42_tripleTangentEquiv_apply q _)⟩, ?_⟩
    apply (NormedSpace.fromTangentSpace (cor42Embedding q)).injective
    rw [euclideanComplexJ_apply, cor42_fromTangentSpace_mfderiv q ξ,
      cor42_fromTangentSpace_mfderiv q η, hξ0', hξ2']
    have hη0 : (η.1 : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
    have hη2 : η.2.2 = 0 := rfl
    have hη10 : η.2.1 0 = -ξ.2.1 1 := rfl; have hη11 : η.2.1 1 = ξ.2.1 0 := rfl
    rw [hη0, hη2, hη10, hη11]
    have hIU : Complex.I • cor42RawU = cor42RawV := rfl
    have hIV : Complex.I • cor42RawV = -cor42RawU := by
      rw [cor42RawV, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [PiLp.zero_apply, zero_smul, zero_add, add_zero]
    rw [smul_add, smul_comm Complex.I, smul_comm Complex.I, hIU, hIV]; module
  · rw [isTotallyRealDist_iff]
    intro q ξ ⟨hξ0, hξ1⟩
    simp only [cor42_tripleTangentEquiv_apply] at hξ0 hξ1
    have hξ0' : (ξ.1 : EuclideanSpace ℝ (Fin 2)) = 0 := hξ0
    have hξ1' : ξ.2.1 = 0 := hξ1
    rw [mem_normalSpace_iff]; intro η
    change inner ℝ (NormedSpace.fromTangentSpace (cor42Embedding q)
        (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q η))
      (NormedSpace.fromTangentSpace (cor42Embedding q)
        (euclideanComplexJ 5 (cor42Embedding q)
          (mfderiv cor42I (euclideanComplexAmbI 5) cor42Embedding q ξ))) = 0
    rw [euclideanComplexJ_apply, cor42_fromTangentSpace_mfderiv q η,
      cor42_fromTangentSpace_mfderiv q ξ, hξ0', hξ1']
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hJX1, hJX2, hJXU, hJXV, hJXX⟩ :=
      cor42Raw_J_frame_inner q
    simp only [PiLp.zero_apply, zero_smul, zero_add]
    rw [smul_comm Complex.I, real_inner_comm]
    simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hJX1, hJX2, hJXU, hJXV, hJXX, mul_zero, add_zero]

end Cor42Counterexample

end Papers.arxiv_1611_08469

end
