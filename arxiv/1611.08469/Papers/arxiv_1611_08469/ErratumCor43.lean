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
# Explicit Counterexample to Printed Corollary 4.3 (`arXiv:1611.08469v1`)

Section 4.1 (`main.tex` lines 404–407) claims that there do not exist (non-trivial) biwarped
product submanifolds of type `M_T ×_f M_φ ×_σ M_⊥` in a Kähler manifold `M̄` with `M_T`
holomorphic, `M_φ` proper slant, and `M_⊥` totally real. While `df = 0` holds universally
(`nonexistence_biwarped_T_phi_perp` in `ExistenceExample.lean`), `dσ` need not vanish when
`f ≡ 1`.

This module constructs an explicit global non-trivial biwarped product submanifold
`ℝ² ×_1 ℝ² ×_σ ℝ → ℂ⁵` refuting printed Corollary 4.3 (`erratum_cor43_counterexample`) with
`f₁ ≡ 1`, `σ(u, v) = √(1 + u² + v²)`, and proper slant angle `θ₀ = π / 4 ∈ (0, π / 2)` on
`M_φ = ℝ²`.

## Main declarations

- `Papers.arxiv_1611_08469.Cor43M`, `Papers.arxiv_1611_08469.cor43Embedding`,
  `Papers.arxiv_1611_08469.cor43_isBiwarpedProduct`,
  `Papers.arxiv_1611_08469.cor43_isIsometricImmersion`,
  `Papers.arxiv_1611_08469.erratum_cor43_counterexample`: global non-trivial
  `M_T ×_1 M_φ ×_σ M_⊥` counterexample in `ℂ⁵` refuting printed Corollary 4.3.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 4.1):

- Refutes the printed `IsTrivialBiwarpedProduct` conclusion of Corollary 4.3 (`lines 404–407`; see
  `ExistenceExample.lean` for the sharp `df₁ = 0` claim and `README.md` (`## Formalization Notes`)).

## Formalization notes

Printed Corollary 4.3 (`main.tex` lines 404–407) is false as stated when `f ≡ 1` and `σ` is
non-constant. See `README.md (`## Formalization Notes`)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section Cor43Counterexample

/-- Base holomorphic manifold `M_T = ℝ²` (`(u, v)`). -/
abbrev Cor43Base := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `Cor43Base`. -/
abbrev cor43BaseI : ModelWithCorners ℝ Cor43Base Cor43Base := 𝓘(ℝ, Cor43Base)

/-- First fiber `M_φ = ℝ²` (`(z₁, z₂)`), proper slant. -/
abbrev Cor43Fiber1 := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `Cor43Fiber1`. -/
abbrev cor43Fiber1I : ModelWithCorners ℝ Cor43Fiber1 Cor43Fiber1 := 𝓘(ℝ, Cor43Fiber1)

/-- Second fiber `M_⊥ = ℝ¹` (`x`), totally real. -/
abbrev Cor43Fiber2 := EuclideanSpace ℝ (Fin 1)

/-- Model with corners on `Cor43Fiber2`. -/
abbrev cor43Fiber2I : ModelWithCorners ℝ Cor43Fiber2 Cor43Fiber2 := 𝓘(ℝ, Cor43Fiber2)

/-- Global product manifold `M = ℝ² × (ℝ² × ℝ¹)`. -/
abbrev Cor43M := Cor43Base × (Cor43Fiber1 × Cor43Fiber2)

/-- Product model with corners on `Cor43M`. -/
abbrev cor43I := cor43BaseI.prod (cor43Fiber1I.prod cor43Fiber2I)

/-- Non-constant second warping function `σ(u, v) = √(1 + u² + v²)`. -/
@[expose] def cor43_f₂ (p : Cor43Base) : ℝ :=
  Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2)

theorem cor43_f₂_pos (p : Cor43Base) : 0 < cor43_f₂ p := by
  apply Real.sqrt_pos.mpr; positivity

theorem cor43_f₂_mdifferentiable : MDifferentiable cor43BaseI 𝓘(ℝ) cor43_f₂ := by
  have hu : ContDiff ℝ ∞ (fun y : Cor43Base ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hv : ContDiff ℝ ∞ (fun y : Cor43Base ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  intro p
  have hne : 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  exact (((contDiffAt_const.add (hu.contDiffAt.pow 2)).add (hv.contDiffAt.pow 2)).sqrt
    hne).contMDiffAt.mdifferentiableAt (by simp)

/-- Local biwarped product `RiemannianBundle` on `Cor43M` with `f₁ ≡ 1` and `f₂ = σ`. -/
@[reducible] def cor43RiemannianBundle :
    RiemannianBundle (fun q : Cor43M ↦ TangentSpace cor43I q) :=
  ⟨biwarpedProdRiemannianMetric (I₀ := cor43BaseI) (I₁ := cor43Fiber1I)
    (I₂ := cor43Fiber2I) RiemannianBundle.g
    (fun _ ↦ (1 : ℝ)) cor43_f₂
    (fun _ ↦ one_ne_zero) (fun p ↦ (cor43_f₂_pos p).ne')
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `Cor43M` carries the biwarped product metric `ℝ² ×_1 ℝ² ×_σ ℝ¹`. -/
theorem cor43_isBiwarpedProduct :
    let _ := cor43RiemannianBundle
    IsBiwarpedProduct cor43BaseI cor43Fiber1I cor43Fiber2I
      Cor43Base Cor43Fiber1 Cor43Fiber2 (fun _ ↦ (1 : ℝ)) cor43_f₂ := by
  let _ := cor43RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]; rfl

/-- The biwarped product on `Cor43M` is non-trivial (`dσ ≠ 0` at `(1, 0)`). -/
theorem cor43_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := cor43BaseI) (fun _ ↦ (1 : ℝ)) cor43_f₂ := by
  intro htriv
  let p₀ : Cor43Base := WithLp.toLp 2 ![1, 0]
  let e₀_vec : Cor43Base := WithLp.toLp 2 ![1, 0]
  let e₀ : TangentSpace cor43BaseI p₀ := (tangentSpaceCastModel cor43BaseI p₀).symm e₀_vec
  have h2 := (htriv p₀ e₀).2
  have hc0 : HasFDerivAt (fun y : Cor43Base ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : Cor43Base ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Cor43Base ↦ 1 + y 0 ^ 2 + y 1 ^ 2)
      ((2 * p₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ := by
    refine (((hasFDerivAt_const (1 : ℝ) p₀).add (hc0.pow 2)).add (hc1.pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [two_mul]
  have hsqrt := hsum.sqrt (by positivity)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h2
  have hmf : (mfderiv cor43BaseI 𝓘(ℝ, ℝ) cor43_f₂ p₀ e₀ : ℝ) =
      (1 / (2 * Real.sqrt (1 + p₀ 0 ^ 2 + p₀ 1 ^ 2))) *
        (2 * p₀ 0 * e₀_vec 0 + 2 * p₀ 1 * e₀_vec 1) := by
    have heq : (mfderiv cor43BaseI 𝓘(ℝ, ℝ) cor43_f₂ p₀ e₀ : ℝ) = _ :=
      congrArg (fun L : TangentSpace cor43BaseI p₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (cor43_f₂ p₀) ↦
        (L e₀ : ℝ)) hsqrt.hasMFDerivAt.mfderiv
    rw [heq]
    change (((1 / (2 * Real.sqrt (1 + p₀ 0 ^ 2 + p₀ 1 ^ 2))) •
      ((2 * p₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) e₀_vec : ℝ) = _
    simp only [smul_apply, add_apply, smul_eq_mul]
    rfl
  rw [hmf] at h2
  dsimp only [p₀, e₀_vec] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  norm_num at h2

/-- Global immersion `φ : ℝ² × (ℝ² × ℝ¹) → ℂ⁵` refuting printed Corollary 4.3:
`φ((u, v), (z₁, z₂), x) = (z₁ + i z₂ / √2, z₂ / √2, (u + iv) cos x, (u + iv) sin x, x)`. -/
def cor43Embedding (q : Cor43M) : EuclideanComplexAmb 5 :=
  let u := q.1 0; let v := q.1 1
  let z₁ := q.2.1 0; let z₂ := q.2.1 1
  let x := q.2.2 0
  let s := (Real.sqrt 2)⁻¹
  WithLp.toLp 2 ![
    ⟨z₁, s * z₂⟩,
    ⟨s * z₂, 0⟩,
    ⟨u * Real.cos x, v * Real.cos x⟩,
    ⟨u * Real.sin x, v * Real.sin x⟩,
    ⟨x, 0⟩]

private def cor43RawU (q : Cor43M) : EuclideanComplexAmb 5 :=
  WithLp.toLp 2 ![0, 0, ⟨Real.cos (q.2.2 0), 0⟩, ⟨Real.sin (q.2.2 0), 0⟩, 0]

private def cor43RawV (q : Cor43M) : EuclideanComplexAmb 5 :=
  Complex.I • cor43RawU q

private def cor43RawZ1 : EuclideanComplexAmb 5 :=
  WithLp.toLp 2 ![⟨1, 0⟩, 0, 0, 0, 0]

private def cor43RawZ2 : EuclideanComplexAmb 5 :=
  WithLp.toLp 2 ![⟨0, (Real.sqrt 2)⁻¹⟩, ⟨(Real.sqrt 2)⁻¹, 0⟩, 0, 0, 0]

private def cor43RawX (q : Cor43M) : EuclideanComplexAmb 5 :=
  let u := q.1 0; let v := q.1 1; let x := q.2.2 0
  WithLp.toLp 2 ![0, 0, ⟨-u * Real.sin x, -v * Real.sin x⟩,
    ⟨u * Real.cos x, v * Real.cos x⟩, ⟨1, 0⟩]

private lemma cor43_embedding_contDiff : ContDiff ℝ 2 cor43Embedding := by
  have hu : ContDiff ℝ 2 (fun y : Cor43M ↦ y.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      contDiff_fst
  have hv : ContDiff ℝ 2 (fun y : Cor43M ↦ y.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      contDiff_fst
  have hz₁ : ContDiff ℝ 2 (fun y : Cor43M ↦ y.2.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hz₂ : ContDiff ℝ 2 (fun y : Cor43M ↦ y.2.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_fst.comp contDiff_snd)
  have hx : ContDiff ℝ 2 (fun y : Cor43M ↦ y.2.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff (n := 2)).comp
      (contDiff_snd.comp contDiff_snd)
  have hsz₂ : ContDiff ℝ 2 (fun y : Cor43M ↦ (Real.sqrt 2)⁻¹ * y.2.1 1) := contDiff_const.mul hz₂
  have hmkC {f g : Cor43M → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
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
  · exact hmkC hz₁ hsz₂
  · exact hmkC hsz₂ contDiff_const
  · exact hmkC (hu.mul hx.cos) (hv.mul hx.cos)
  · exact hmkC (hu.mul hx.sin) (hv.mul hx.sin)
  · exact hmkC hx contDiff_const

private lemma cor43_hasMFDerivAt_id (q : Cor43M) :
    HasMFDerivAt cor43I 𝓘(ℝ, Cor43M) id q (ContinuousLinearMap.id ℝ Cor43M) := by
  have hsnd := hasMFDerivAt_snd (I := cor43BaseI) (I' := cor43Fiber1I.prod cor43Fiber2I) q
  have h := (hasMFDerivAt_fst (I := cor43BaseI) (I' := cor43Fiber1I.prod cor43Fiber2I) q).prodMk
    (((hasMFDerivAt_fst (I := cor43Fiber1I) (I' := cor43Fiber2I) q.2).comp q hsnd).prodMk
      ((hasMFDerivAt_snd (I := cor43Fiber1I) (I' := cor43Fiber2I) q.2).comp q hsnd))
  have hclm : ∀ (f' : TangentSpace cor43I q →L[ℝ] TangentSpace 𝓘(ℝ, Cor43M) q),
      HasMFDerivAt cor43I 𝓘(ℝ, Cor43M) id q f' → (∀ v, f' v = v) →
      HasMFDerivAt cor43I 𝓘(ℝ, Cor43M) id q (ContinuousLinearMap.id ℝ Cor43M) :=
    fun f' hf' heq ↦ (ContinuousLinearMap.ext heq : f' = ContinuousLinearMap.id ℝ Cor43M) ▸ hf'
  exact hclm _ h fun _ ↦ rfl

theorem cor43_contMDiff : ContMDiff cor43I (euclideanComplexAmbI 5) 2 cor43Embedding := by
  have hid : ContMDiff cor43I 𝓘(ℝ, Cor43M) 2 (id : Cor43M → Cor43M) :=
    contMDiff_fst.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  exact cor43_embedding_contDiff.contMDiff.comp hid

private lemma cor43_fromTangentSpace_mfderiv (q : Cor43M) (ξ : TangentSpace cor43I q) :
    NormedSpace.fromTangentSpace (cor43Embedding q)
        (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q ξ) =
      (ξ.1 0) • cor43RawU q + (ξ.1 1) • cor43RawV q +
        (ξ.2.1 0) • cor43RawZ1 + (ξ.2.1 1) • cor43RawZ2 + (ξ.2.2 0) • cor43RawX q := by
  have htot : HasMFDerivAt cor43I (euclideanComplexAmbI 5) (cor43Embedding ∘ id) q _ :=
    (cor43_embedding_contDiff.differentiable two_ne_zero q).mdifferentiableAt.hasMFDerivAt.comp q
      (cor43_hasMFDerivAt_id q)
  let v : Cor43M := (ξ.1, (ξ.2.1, ξ.2.2))
  have htot_val : NormedSpace.fromTangentSpace (cor43Embedding q)
      (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q ξ) =
      fderiv ℝ cor43Embedding q v := by
    change NormedSpace.fromTangentSpace (cor43Embedding q)
      (mfderiv cor43I (euclideanComplexAmbI 5) (cor43Embedding ∘ id) q ξ) = _
    rw [htot.mfderiv, mfderiv_eq_fderiv]; rfl
  rw [htot_val]
  let fst₁ := ContinuousLinearMap.fst ℝ Cor43Base (Cor43Fiber1 × Cor43Fiber2)
  let snd₁ := ContinuousLinearMap.snd ℝ Cor43Base (Cor43Fiber1 × Cor43Fiber2)
  let fst₂ := ContinuousLinearMap.fst ℝ Cor43Fiber1 Cor43Fiber2
  let snd₂ := ContinuousLinearMap.snd ℝ Cor43Fiber1 Cor43Fiber2
  have hu : HasFDerivAt (fun p : Cor43M ↦ p.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp fst₁) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp fst₁).hasFDerivAt
  have hv : HasFDerivAt (fun p : Cor43M ↦ p.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp fst₁) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp fst₁).hasFDerivAt
  have hz₁ : HasFDerivAt (fun p : Cor43M ↦ p.2.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst₂.comp snd₁)) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst₂.comp snd₁)).hasFDerivAt
  have hz₂ : HasFDerivAt (fun p : Cor43M ↦ p.2.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst₂.comp snd₁)) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst₂.comp snd₁)).hasFDerivAt
  have hx : HasFDerivAt (fun p : Cor43M ↦ p.2.2 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (snd₂.comp snd₁)) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (snd₂.comp snd₁)).hasFDerivAt
  have hmkC {f g : Cor43M → ℝ} {f' g' : Cor43M →L[ℝ] ℝ}
      (hf : HasFDerivAt f f' q) (hg : HasFDerivAt g g' q) :
      HasFDerivAt (fun p ↦ (⟨f p, g p⟩ : ℂ))
        (Complex.ofRealCLM.comp f' + g'.smulRight Complex.I) q := by
    have hfun : (fun p ↦ (⟨f p, g p⟩ : ℂ)) =
        fun p ↦ Complex.ofRealCLM (f p) + g p • Complex.I :=
      funext fun p ↦ (Complex.mk_eq_add_mul_I (f p) (g p)).trans (by simp [Complex.real_smul])
    rw [hfun]; exact (Complex.ofRealCLM.hasFDerivAt.comp q hf).add (hg.smul_const Complex.I)
  have hsz₂ := hz₂.const_mul (Real.sqrt 2)⁻¹
  have hd0 := hmkC hz₁ hsz₂
  have hd1 := hmkC hsz₂ (hasFDerivAt_const (0 : ℝ) q)
  have hd2 := hmkC (hu.mul hx.cos) (hv.mul hx.cos)
  have hd3 := hmkC (hu.mul hx.sin) (hv.mul hx.sin)
  have hd4 := hmkC hx (hasFDerivAt_const (0 : ℝ) q)
  have hpi : HasFDerivAt (fun p k ↦ cor43Embedding p k)
      (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ cor43Embedding p k) q) q := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hd0.differentiableAt.hasFDerivAt
    · exact hd1.differentiableAt.hasFDerivAt
    · exact hd2.differentiableAt.hasFDerivAt
    · exact hd3.differentiableAt.hasFDerivAt
    · exact hd4.differentiableAt.hasFDerivAt
  have hraw : fderiv ℝ cor43Embedding q =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun p ↦ cor43Embedding p k) q) :=
    ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 5 ↦ ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp q hpi).fderiv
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
  have hpair (f' g' : Cor43M →L[ℝ] ℝ) (w : Cor43M) :
      (Complex.ofRealCLM.comp f' + g'.smulRight Complex.I) w = (⟨f' w, g' w⟩ : ℂ) :=
    Complex.ext (by simp [Complex.ofRealCLM_apply]) (by simp [Complex.ofRealCLM_apply])
  have hf0 : fderiv ℝ (fun p ↦ cor43Embedding p 0) q = _ := hd0.fderiv
  have hf1 : fderiv ℝ (fun p ↦ cor43Embedding p 1) q = _ := hd1.fderiv
  have hf2 : fderiv ℝ (fun p ↦ cor43Embedding p 2) q = _ := hd2.fderiv
  have hf3 : fderiv ℝ (fun p ↦ cor43Embedding p 3) q = _ := hd3.fderiv
  have hf4 : fderiv ℝ (fun p ↦ cor43Embedding p 4) q = _ := hd4.fderiv
  rw [hraw]
  dsimp only [cor43RawU, cor43RawV, cor43RawZ1, cor43RawZ2, cor43RawX]
  rw [euclideanComplex_smul_I_toLp]
  refine amb5_ext ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.add_apply,
      PiLp.smul_apply, Complex.real_smul]
  · change fderiv ℝ (fun p ↦ cor43Embedding p 0) q v = _
    rw [show fderiv ℝ (fun p ↦ cor43Embedding p 0) q v =
        ⟨ξ.2.1 0, (Real.sqrt 2)⁻¹ * ξ.2.1 1⟩ from by
      rw [hf0, hpair]; simp only [smul_apply, smul_eq_mul]; rfl]
    repeat rw [vec5_0]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor43Embedding p 1) q v = _
    rw [show fderiv ℝ (fun p ↦ cor43Embedding p 1) q v =
        ⟨(Real.sqrt 2)⁻¹ * ξ.2.1 1, 0⟩ from by
      rw [hf1, hpair]; simp only [smul_apply, zero_apply, smul_eq_mul]; rfl]
    repeat rw [vec5_1]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor43Embedding p 2) q v = _
    rw [show fderiv ℝ (fun p ↦ cor43Embedding p 2) q v =
        ⟨q.1 0 * (-Real.sin (q.2.2 0) * ξ.2.2 0) + Real.cos (q.2.2 0) * ξ.1 0,
          q.1 1 * (-Real.sin (q.2.2 0) * ξ.2.2 0) + Real.cos (q.2.2 0) * ξ.1 1⟩ from by
      rw [hf2, hpair]; simp only [add_apply, smul_apply, smul_eq_mul]; rfl]
    repeat rw [vec5_2]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor43Embedding p 3) q v = _
    rw [show fderiv ℝ (fun p ↦ cor43Embedding p 3) q v =
        ⟨q.1 0 * (Real.cos (q.2.2 0) * ξ.2.2 0) + Real.sin (q.2.2 0) * ξ.1 0,
          q.1 1 * (Real.cos (q.2.2 0) * ξ.2.2 0) + Real.sin (q.2.2 0) * ξ.1 1⟩ from by
      rw [hf3, hpair]; simp only [add_apply, smul_apply, smul_eq_mul]; rfl]
    repeat rw [vec5_3]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring
  · change fderiv ℝ (fun p ↦ cor43Embedding p 4) q v = _
    rw [show fderiv ℝ (fun p ↦ cor43Embedding p 4) q v = ⟨ξ.2.2 0, 0⟩ from by
      rw [hf4, hpair]; simp only [zero_apply]; rfl]
    repeat rw [vec5_4]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] <;> ring

private lemma cor43_smul_I_toLp (a0 a1 a2 a3 a4 : ℂ) :
    Complex.I • (WithLp.toLp 2 ![a0, a1, a2, a3, a4] : EuclideanComplexAmb 5) =
      WithLp.toLp 2 ![Complex.I * a0, Complex.I * a1, Complex.I * a2,
        Complex.I * a3, Complex.I * a4] := by
  apply PiLp.ext; intro k; fin_cases k <;> rfl

private lemma cor43_inner_toLp (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℂ) :
    inner ℝ (WithLp.toLp 2 ![a0, a1, a2, a3, a4] : EuclideanComplexAmb 5)
        (WithLp.toLp 2 ![b0, b1, b2, b3, b4] : EuclideanComplexAmb 5) =
      (a0.re * b0.re + a0.im * b0.im) + (a1.re * b1.re + a1.im * b1.im) +
      (a2.re * b2.re + a2.im * b2.im) + (a3.re * b3.re + a3.im * b3.im) +
      (a4.re * b4.re + a4.im * b4.im) := by
  rw [euclideanComplex_inner_amb 5, Fin.sum_univ_five]; rfl

private lemma cor43Raw_frame_inner (q : Cor43M) :
    inner ℝ (cor43RawU q) (cor43RawU q) = 1 ∧
    inner ℝ (cor43RawV q) (cor43RawV q) = 1 ∧
    inner ℝ cor43RawZ1 cor43RawZ1 = 1 ∧
    inner ℝ cor43RawZ2 cor43RawZ2 = 1 ∧
    inner ℝ (cor43RawX q) (cor43RawX q) = 1 + q.1 0 ^ 2 + q.1 1 ^ 2 ∧
    inner ℝ (cor43RawU q) (cor43RawV q) = 0 ∧
    inner ℝ (cor43RawU q) cor43RawZ1 = 0 ∧
    inner ℝ (cor43RawU q) cor43RawZ2 = 0 ∧
    inner ℝ (cor43RawU q) (cor43RawX q) = 0 ∧
    inner ℝ (cor43RawV q) cor43RawZ1 = 0 ∧
    inner ℝ (cor43RawV q) cor43RawZ2 = 0 ∧
    inner ℝ (cor43RawV q) (cor43RawX q) = 0 ∧
    inner ℝ cor43RawZ1 cor43RawZ2 = 0 ∧
    inner ℝ cor43RawZ1 (cor43RawX q) = 0 ∧
    inner ℝ cor43RawZ2 (cor43RawX q) = 0 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [cor43RawU, cor43RawV, cor43RawZ1, cor43RawZ2, cor43RawX]
    try rw [cor43_smul_I_toLp]
    rw [cor43_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf
    first | done | (rw [hinv2]; ring) | (rw [Real.cos_sq' (q.2.2 0)]; ring)

private lemma cor43Raw_J_frame_inner (q : Cor43M) :
    inner ℝ (Complex.I • cor43RawZ1) (cor43RawU q) = 0 ∧
    inner ℝ (Complex.I • cor43RawZ1) (cor43RawV q) = 0 ∧
    inner ℝ (Complex.I • cor43RawZ1) cor43RawZ1 = 0 ∧
    inner ℝ (Complex.I • cor43RawZ1) cor43RawZ2 = (Real.sqrt 2)⁻¹ ∧
    inner ℝ (Complex.I • cor43RawZ1) (cor43RawX q) = 0 ∧
    inner ℝ (Complex.I • cor43RawZ2) (cor43RawU q) = 0 ∧
    inner ℝ (Complex.I • cor43RawZ2) (cor43RawV q) = 0 ∧
    inner ℝ (Complex.I • cor43RawZ2) cor43RawZ1 = -(Real.sqrt 2)⁻¹ ∧
    inner ℝ (Complex.I • cor43RawZ2) cor43RawZ2 = 0 ∧
    inner ℝ (Complex.I • cor43RawZ2) (cor43RawX q) = 0 ∧
    inner ℝ (Complex.I • cor43RawX q) (cor43RawU q) = 0 ∧
    inner ℝ (Complex.I • cor43RawX q) (cor43RawV q) = 0 ∧
    inner ℝ (Complex.I • cor43RawX q) cor43RawZ1 = 0 ∧
    inner ℝ (Complex.I • cor43RawX q) cor43RawZ2 = 0 ∧
    inner ℝ (Complex.I • cor43RawX q) (cor43RawX q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [cor43RawU, cor43RawV, cor43RawZ1, cor43RawZ2, cor43RawX]
    rw [cor43_smul_I_toLp]; try rw [cor43_smul_I_toLp]
    rw [cor43_inner_toLp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring_nf

private lemma cor43_tripleTangentEquiv_apply (q : Cor43M) (ξ : TangentSpace cor43I q) :
    tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

/-- `cor43Embedding` is a `C²` isometric immersion of `ℝ² ×_1 ℝ² ×_σ ℝ¹` into `ℂ⁵`. -/
theorem cor43_isIsometricImmersion :
    let _ := cor43RiemannianBundle
    IsIsometricImmersion cor43I (euclideanComplexAmbI 5) 2 cor43Embedding := by
  let _ := cor43RiemannianBundle
  have hiso : ∀ (q : Cor43M) (ξ η : TangentSpace cor43I q),
      inner ℝ (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q ξ)
        (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    obtain ⟨hUU, hVV, h11, h22, hXX, hUV, hU1, hU2, hUX, hV1, hV2, hVX, h12, h1X, h2X⟩ :=
      cor43Raw_frame_inner q
    have hs {a b : EuclideanComplexAmb 5} (h : inner ℝ a b = 0) : inner ℝ b a = 0 :=
      (real_inner_comm a b).trans h
    have hlin : ∀ (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
        inner ℝ (a₁ • cor43RawU q + a₂ • cor43RawV q + a₃ • cor43RawZ1 +
            a₄ • cor43RawZ2 + a₅ • cor43RawX q)
          (b₁ • cor43RawU q + b₂ • cor43RawV q + b₃ • cor43RawZ1 +
            b₄ • cor43RawZ2 + b₅ • cor43RawX q) =
          (a₁ * b₁ + a₂ * b₂) + (a₃ * b₃ + a₄ * b₄) +
            (1 + q.1 0 ^ 2 + q.1 1 ^ 2) * (a₅ * b₅) := by
      intro a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hUU, hVV, h11, h22, hXX, hUV, hU1, hU2, hUX, hV1, hV2, hVX, h12,
        h1X, h2X, hs hUV, hs hU1, hs hU2, hs hUX, hs hV1, hs hV2, hs hVX, hs h12, hs h1X,
        hs h2X]
      ring
    change inner ℝ (NormedSpace.fromTangentSpace (cor43Embedding q)
        (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q ξ))
      (NormedSpace.fromTangentSpace (cor43Embedding q)
        (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q η)) = inner ℝ ξ η
    rw [cor43_fromTangentSpace_mfderiv q ξ, cor43_fromTangentSpace_mfderiv q η,
      hlin, cor43_isBiwarpedProduct.inner_eq, cor43_tripleTangentEquiv_apply,
      cor43_tripleTangentEquiv_apply]
    have hf2_sq : cor43_f₂ q.1 ^ 2 = 1 + q.1 0 ^ 2 + q.1 1 ^ 2 := Real.sq_sqrt (by positivity)
    have h0 : inner ℝ ξ.1 η.1 = ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h1 : inner ℝ ξ.2.1 η.2.1 = ξ.2.1 0 * η.2.1 0 + ξ.2.1 1 * η.2.1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h2 : inner ℝ ξ.2.2 η.2.2 = ξ.2.2 0 * η.2.2 0 := by
      simp [PiLp.inner_apply, mul_comm]
    change _ = inner ℝ ξ.1 η.1 + (1 : ℝ) ^ 2 * inner ℝ ξ.2.1 η.2.1 +
      cor43_f₂ q.1 ^ 2 * inner ℝ ξ.2.2 η.2.2
    rw [h0, h1, h2, hf2_sq]; ring
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨cor43_contMDiff, hiso⟩

private lemma cor43_slantTanOp_fiber1 (q : Cor43M) (a b : ℝ) :
    let _ := cor43RiemannianBundle
    let s := (Real.sqrt 2)⁻¹
    slantTanOp cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
        (euclideanComplexJ 5) q
        ((0 : TangentSpace cor43BaseI q.1),
          ((WithLp.toLp 2 ![a, b] : TangentSpace cor43Fiber1I q.2.1),
            (0 : TangentSpace cor43Fiber2I q.2.2))) =
      ((0 : TangentSpace cor43BaseI q.1),
        ((WithLp.toLp 2 ![-s * b, s * a] : TangentSpace cor43Fiber1I q.2.1),
          (0 : TangentSpace cor43Fiber2I q.2.2))) := by
  intro _ s
  let _ := cor43RiemannianBundle
  let v : TangentSpace cor43I q := (0, (WithLp.toLp 2 ![a, b], 0))
  let Tv : TangentSpace cor43I q := (0, (WithLp.toLp 2 ![-s * b, s * a], 0))
  change slantTanOp cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
    (euclideanComplexJ 5) q v = Tv
  apply ext_inner_right ℝ; intro η
  have hlhs : inner ℝ (slantTanOp cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
      (euclideanComplexJ 5) q v) η = s * (a * η.2.1 1 - b * η.2.1 0) := by
    have hsum := mfderiv_slantTanOp_add_slantNormOp cor43I (euclideanComplexAmbI 5)
      cor43_isIsometricImmersion (euclideanComplexJ 5) q v
    have horth := inner_slantNormOp_mfderiv_eq_zero cor43I (euclideanComplexAmbI 5)
      cor43_isIsometricImmersion (euclideanComplexJ 5) q v η
    obtain ⟨hJ1U, hJ1V, hJ11, hJ12, hJ1X, hJ2U, hJ2V, hJ21, hJ22, hJ2X, _⟩ :=
      cor43Raw_J_frame_inner q
    rw [← cor43_isIsometricImmersion.inner_mfderiv q, eq_sub_of_add_eq hsum, inner_sub_left,
      horth, sub_zero]
    change inner ℝ (NormedSpace.fromTangentSpace (cor43Embedding q)
        (euclideanComplexJ 5 (cor43Embedding q)
          (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q v)))
      (NormedSpace.fromTangentSpace (cor43Embedding q)
        (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q η)) = _
    rw [euclideanComplexJ_apply, cor43_fromTangentSpace_mfderiv q v,
      cor43_fromTangentSpace_mfderiv q η]
    have hv0 : v.1 0 = 0 := rfl; have hv1 : v.1 1 = 0 := rfl
    have hv2 : v.2.1 0 = a := rfl; have hv3 : v.2.1 1 = b := rfl; have hv4 : v.2.2 0 = 0 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    simp only [zero_smul, zero_add, add_zero, smul_add]
    rw [smul_comm Complex.I, smul_comm Complex.I]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hJ1U, hJ1V, hJ11, hJ12, hJ1X, hJ2U, hJ2V, hJ21, hJ22, hJ2X]
    dsimp only [s]; ring
  have hrhs : inner ℝ Tv η = s * (a * η.2.1 1 - b * η.2.1 0) := by
    rw [cor43_isBiwarpedProduct.inner_eq, cor43_tripleTangentEquiv_apply,
      cor43_tripleTangentEquiv_apply]
    have h1 : inner ℝ Tv.2.1 η.2.1 = (-s * b) * η.2.1 0 + (s * a) * η.2.1 1 := by
      simp [Tv, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    change inner ℝ (0 : Cor43Base) η.1 + (1 : ℝ) ^ 2 * inner ℝ Tv.2.1 η.2.1 +
      cor43_f₂ q.1 ^ 2 * inner ℝ (0 : Cor43Fiber2) η.2.2 = _
    rw [inner_zero_left, inner_zero_left, mul_zero, zero_add, add_zero, h1]; ring
  exact hlhs.trans hrhs.symm

/-- **Erratum Counterexample for Corollary 4.3 (`main.tex` lines 404–407)**:
`cor43Embedding : ℝ² ×_1 ℝ² ×_σ ℝ¹ → ℂ⁵` is a genuine global **non-trivial** biwarped product
submanifold (`f₁ ≡ 1`, `σ(u, v) = √(1 + u² + v²)`, `¬IsTrivialBiwarpedProduct`) satisfying every
hypothesis of Corollary 4.3: `M_T = ℝ²` is holomorphic, `M_φ = ℝ²` is proper slant (`θ₀ = π / 4 ∈`
`(0, π / 2)`), and `M_⊥ = ℝ¹` is totally real. -/
theorem erratum_cor43_counterexample :
    let _ := cor43RiemannianBundle
    IsBiwarpedProduct cor43BaseI cor43Fiber1I cor43Fiber2I
      Cor43Base Cor43Fiber1 Cor43Fiber2 (fun _ ↦ (1 : ℝ)) cor43_f₂ ∧
    ¬IsTrivialBiwarpedProduct (I₀ := cor43BaseI) (fun _ ↦ (1 : ℝ)) cor43_f₂ ∧
    (euclideanComplexJ 5).IsKahlerStructure ∧
    IsHolomorphicDist cor43I (euclideanComplexAmbI 5) cor43Embedding (euclideanComplexJ 5)
      (baseDistribution (I₀ := cor43BaseI) (I₁ := cor43Fiber1I) (I₂ := cor43Fiber2I)) ∧
    IsSlantDist cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
      (euclideanComplexJ 5)
      (fiber₁Distribution (I₀ := cor43BaseI) (I₁ := cor43Fiber1I) (I₂ := cor43Fiber2I))
      (Real.pi / 4) ∧
    (0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2) ∧
    IsTotallyRealDist cor43I (euclideanComplexAmbI 5) cor43Embedding (euclideanComplexJ 5)
      (fiber₂Distribution (I₀ := cor43BaseI) (I₁ := cor43Fiber1I) (I₂ := cor43Fiber2I)) ∧
    (∀ p₀, 0 < cor43_f₂ p₀) ∧ MDifferentiable cor43BaseI 𝓘(ℝ) cor43_f₂ := by
  let _ := cor43RiemannianBundle
  refine ⟨cor43_isBiwarpedProduct, cor43_not_trivial, euclideanComplexJ_isKahlerStructure 5,
    ?_, ?_, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, cor43_f₂_pos,
    cor43_f₂_mdifferentiable⟩
  · rw [isHolomorphicDist_iff]
    intro q ξ ⟨hξ1, hξ2⟩
    simp only [cor43_tripleTangentEquiv_apply] at hξ1 hξ2
    have hξ1' : ξ.2.1 = 0 := hξ1; have hξ2' : ξ.2.2 = 0 := hξ2
    let η : TangentSpace cor43I q := (WithLp.toLp 2 ![-ξ.1 1, ξ.1 0], (0, 0))
    refine ⟨η, ⟨congrArg (fun t ↦ t.2.1) (cor43_tripleTangentEquiv_apply q _),
      congrArg (fun t ↦ t.2.2) (cor43_tripleTangentEquiv_apply q _)⟩, ?_⟩
    apply (NormedSpace.fromTangentSpace (cor43Embedding q)).injective
    rw [euclideanComplexJ_apply, cor43_fromTangentSpace_mfderiv q ξ,
      cor43_fromTangentSpace_mfderiv q η, hξ1', hξ2']
    have hη1 : η.2.1 = 0 := rfl; have hη2 : η.2.2 = 0 := rfl
    have hη00 : η.1 0 = -ξ.1 1 := rfl; have hη01 : η.1 1 = ξ.1 0 := rfl
    rw [hη1, hη2, hη00, hη01]
    have hIU : Complex.I • cor43RawU q = cor43RawV q := rfl
    have hIV : Complex.I • cor43RawV q = -cor43RawU q := by
      rw [cor43RawV, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [PiLp.zero_apply, zero_smul, add_zero]
    rw [smul_add, smul_comm Complex.I, smul_comm Complex.I, hIU, hIV]; module
  · rw [isSlantDist_iff cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
      (euclideanComplexJ 5) _ (Real.pi / 4)]
    intro q ξ ⟨hξ0, hξ2⟩
    simp only [cor43_tripleTangentEquiv_apply] at hξ0 hξ2
    have hξ_eq : ξ = ((0 : TangentSpace cor43BaseI q.1),
        ((WithLp.toLp 2 ![ξ.2.1 0, ξ.2.1 1] : TangentSpace cor43Fiber1I q.2.1),
          (0 : TangentSpace cor43Fiber2I q.2.2))) :=
      Prod.ext hξ0 (Prod.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl) hξ2)
    have hT1 := (congrArg (slantTanOp cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
      (euclideanComplexJ 5) q) hξ_eq).trans (cor43_slantTanOp_fiber1 q (ξ.2.1 0) (ξ.2.1 1))
    have hT2 := (congrArg (slantTanOp cor43I (euclideanComplexAmbI 5) cor43_isIsometricImmersion
      (euclideanComplexJ 5) q) hT1).trans (cor43_slantTanOp_fiber1 q _ _)
    have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hT2, hcos_sq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : Cor43Base) = -(1 / 2 : ℝ) • ξ.1
      rw [hξ0]; exact (smul_zero _).symm
    · have hsmul (c : ℝ) (i : Fin 2) : (c • ξ).2.1 i = c * ξ.2.1 i := rfl
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [hsmul]; dsimp only; rw [Matrix.cons_val_zero]
        linarith [show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * ξ.2.1 0) = (1 / 2 : ℝ) * ξ.2.1 0 by
          rw [← mul_assoc, hinv2]]
      · rw [hsmul]; dsimp only; rw [Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * ξ.2.1 1) = (1 / 2 : ℝ) * ξ.2.1 1 by
          rw [← mul_assoc, hinv2]]
    · change (0 : Cor43Fiber2) = -(1 / 2 : ℝ) • ξ.2.2
      rw [hξ2]; exact (smul_zero _).symm
  · rw [isTotallyRealDist_iff]
    intro q ξ ⟨hξ0, hξ1⟩
    simp only [cor43_tripleTangentEquiv_apply] at hξ0 hξ1
    have hξ0' : ξ.1 = 0 := hξ0; have hξ1' : ξ.2.1 = 0 := hξ1
    rw [mem_normalSpace_iff]; intro η
    change inner ℝ (NormedSpace.fromTangentSpace (cor43Embedding q)
        (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q η))
      (NormedSpace.fromTangentSpace (cor43Embedding q)
        (euclideanComplexJ 5 (cor43Embedding q)
          (mfderiv cor43I (euclideanComplexAmbI 5) cor43Embedding q ξ))) = 0
    rw [euclideanComplexJ_apply, cor43_fromTangentSpace_mfderiv q η,
      cor43_fromTangentSpace_mfderiv q ξ, hξ0', hξ1']
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hJXU, hJXV, hJX1, hJX2, hJXX⟩ :=
      cor43Raw_J_frame_inner q
    simp only [PiLp.zero_apply, zero_smul, zero_add]
    rw [smul_comm Complex.I, real_inner_comm]
    simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hJXU, hJXV, hJX1, hJX2, hJXX, mul_zero, add_zero]

end Cor43Counterexample

end Papers.arxiv_1611_08469

end
