module

/- Source paper attribution (adapted work):
   Adapted from: Sethupathy Subramanian, Udaya Kumar, "Stable Galerkin Finite Element Scheme for
   the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields",
   arXiv:1608.01185v2 (2016; revised 2026-06-04), https://arxiv.org/abs/1608.01185,
   DOI: 10.1049/iet-smt.2016.0162.
   Copyright: Postprint subject to Institution of Engineering and Technology Copyright
   (Copyright (c) 2016 the author(s) / IET); licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source text; no endorsement
   by the original authors or copyright holder is implied.
-/

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Steady-State Moving-Conductor Eddy-Current Governing Equations and Planar/1D Reductions

This module formalizes the steady-state moving-conductor eddy-current governing equations in three
dimensions and their exact two-dimensional planar and one-dimensional reductions, together with
the magnetic Peclet number and an explicit nontrivial analytical boundary-value solution witness.

## Main declarations

* **Magnetic Peclet number**: `Papers.arxiv_1608_01185.pecletNumber`,
  `Papers.arxiv_1608_01185.pecletNumber_def`, `Papers.arxiv_1608_01185.pecletNumber_pos`.
* **3D steady-state moving-conductor eddy-current equations**: `Papers.arxiv_1608_01185.Vec3`,
  `Papers.arxiv_1608_01185.divConductiveCurlEq`,
  `Papers.arxiv_1608_01185.divInvPermeabilityGrad`,
  `Papers.arxiv_1608_01185.divInvPermeabilityGrad_const`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq`,
  `Papers.arxiv_1608_01185.IsEddyCurrentSolOn`,
  `Papers.arxiv_1608_01185.isEddyCurrentSolOn_iff`.
* **2D planar reduction**: `Papers.arxiv_1608_01185.liftYZ`, `Papers.arxiv_1608_01185.partialY`,
  `Papers.arxiv_1608_01185.partialZ`, `Papers.arxiv_1608_01185.partialY_partialZ_comm`,
  `Papers.arxiv_1608_01185.divConductiveCurlEq_planar_iff`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_apply_zero`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_apply_one_iff`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_apply_two_iff`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_iff`,
  `Papers.arxiv_1608_01185.isEddyCurrentSolOn_planar_iff`.
* **1D reduction and reaction magnetic field**: `Papers.arxiv_1608_01185.reactionField1D`,
  `Papers.arxiv_1608_01185.spatialCurl_1D_apply_zero`,
  `Papers.arxiv_1608_01185.isEddyCurrentSolOn_1D_iff`.
* **Nontrivial analytical 1D witness**: `Papers.arxiv_1608_01185.analytic1DPotential`,
  `Papers.arxiv_1608_01185.contDiff_analytic1DPotential`,
  `Papers.arxiv_1608_01185.analytic1DPotential_zero`,
  `Papers.arxiv_1608_01185.deriv_analytic1DPotential`,
  `Papers.arxiv_1608_01185.deriv_analytic1DPotential_right`,
  `Papers.arxiv_1608_01185.analytic1DPotential_ode`,
  `Papers.arxiv_1608_01185.isEddyCurrentSolOn_analytic1DPotential`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`, Sections 1 and 2):
* Section 1 (Eqs. (1)–(2)): `Papers.arxiv_1608_01185.divConductiveCurlEq`,
  `Papers.arxiv_1608_01185.divInvPermeabilityGrad`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq`,
  `Papers.arxiv_1608_01185.IsEddyCurrentSolOn`, `Papers.arxiv_1608_01185.pecletNumber`.
* Section 2.1 (Eq. (3), reaction field $b_x = -dA_y/dz$):
  `Papers.arxiv_1608_01185.isEddyCurrentSolOn_1D_iff`,
  `Papers.arxiv_1608_01185.reactionField1D`,
  `Papers.arxiv_1608_01185.spatialCurl_1D_apply_zero`.
* Section 2.2 (Eqs. (12)–(14)):
  `Papers.arxiv_1608_01185.divConductiveCurlEq_planar_iff`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_apply_zero`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_apply_one_iff`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_apply_two_iff`,
  `Papers.arxiv_1608_01185.vectorPotentialEddyEq_planar_iff`,
  `Papers.arxiv_1608_01185.isEddyCurrentSolOn_planar_iff`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1608_01185

open Laplacian TauCeti.PDE PaperLib.Analysis.PDE
open scoped ContDiff

/-- Three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)` for steady-state
moving-conductor eddy-current fields. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

private lemma euclidean3_ext {u v : Vec3}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

/-! ### Section 1: Magnetic Peclet Number -/

section PecletNumber

/-- Magnetic Peclet number `Pe = μ * σ * |u| * Δz / 2`, where `μ` is magnetic permeability,
`σ` is electrical conductivity, `uNorm` is the speed `|u|`, and `dz` is the element length
`Δz` along the direction of velocity. -/
def pecletNumber (μ σ uNorm dz : ℝ) : ℝ :=
  μ * σ * uNorm * dz / 2

/-- Definitional unfolding of `pecletNumber`. -/
theorem pecletNumber_def (μ σ uNorm dz : ℝ) :
    pecletNumber μ σ uNorm dz = μ * σ * uNorm * dz / 2 := rfl

/-- Positivity of `pecletNumber μ σ uNorm dz` when all physical and mesh parameters are
strictly positive. -/
theorem pecletNumber_pos {μ σ uNorm dz : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hu : 0 < uNorm)
    (hdz : 0 < dz) : 0 < pecletNumber μ σ uNorm dz := by
  rw [pecletNumber_def]
  positivity

end PecletNumber

/-! ### Section 2: 3D Steady-State Moving-Conductor Eddy-Current Equations -/

section Governing3D

/-- Scalar-potential divergence equation for steady-state eddy currents in a moving conductor:
`∇ · (σ ∇ϕ) - ∇ · (σ (u × (∇ × A))) = ∇ · (σ (u × Bₐ))` at `x`. -/
def divConductiveCurlEq (σ : Vec3 → ℝ) (ϕ : Vec3 → ℝ) (A Bₐ u : Vec3 → Vec3)
    (x : Vec3) : Prop :=
  spatialDiv (fun y ↦ σ y • spatialGrad ϕ y) x -
      spatialDiv (fun y ↦ σ y • crossVec3 (u y) (spatialCurl A y)) x =
    spatialDiv (fun y ↦ σ y • crossVec3 (u y) (Bₐ y)) x

theorem divConductiveCurlEq_def (σ : Vec3 → ℝ) (ϕ : Vec3 → ℝ) (A Bₐ u : Vec3 → Vec3)
    (x : Vec3) :
    divConductiveCurlEq σ ϕ A Bₐ u x =
      (spatialDiv (fun y ↦ σ y • spatialGrad ϕ y) x -
          spatialDiv (fun y ↦ σ y • crossVec3 (u y) (spatialCurl A y)) x =
        spatialDiv (fun y ↦ σ y • crossVec3 (u y) (Bₐ y)) x) := rfl

/-- Componentwise operator `(∇ · (1 / μ) ∇) A` acting on a vector potential `A : Vec3 → Vec3`
with magnetic permeability `μ : Vec3 → ℝ`. -/
def divInvPermeabilityGrad (μ : Vec3 → ℝ) (A : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    spatialDiv (fun y ↦ (μ y)⁻¹ • spatialGrad (fun w ↦ A w i) y) x

theorem divInvPermeabilityGrad_def (μ : Vec3 → ℝ) (A : Vec3 → Vec3) (x : Vec3) :
    divInvPermeabilityGrad μ A x = WithLp.toLp 2 fun i : Fin 3 ↦
      spatialDiv (fun y ↦ (μ y)⁻¹ • spatialGrad (fun w ↦ A w i) y) x := rfl

@[simp, grind =]
theorem divInvPermeabilityGrad_apply (μ : Vec3 → ℝ) (A : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    divInvPermeabilityGrad μ A x i =
      spatialDiv (fun y ↦ (μ y)⁻¹ • spatialGrad (fun w ↦ A w i) y) x := rfl

private lemma differentiableAt_spatialGrad {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (spatialGrad f) x := by
  have hEq : spatialGrad f =
      (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearMap ∘ fderiv ℝ f :=
    funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  exact (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearMap.differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma divInvPermeabilityGrad_const_apply (μ₀ : ℝ) {A : Vec3 → Vec3} {x : Vec3}
    {i : Fin 3} (hAi : ContDiffAt ℝ 2 (fun w ↦ A w i) x) :
    divInvPermeabilityGrad (fun _ ↦ μ₀) A x i = μ₀⁻¹ * Δ (fun w ↦ A w i) x := by
  rw [divInvPermeabilityGrad_apply,
    spatialDiv_smul (differentiableAt_const _) (differentiableAt_spatialGrad hAi)]
  have h0 : spatialGrad (fun _ : Vec3 ↦ μ₀⁻¹) x = 0 := by ext j; simp [spatialGrad_apply]
  rw [h0, inner_zero_left, zero_add, spatialDiv_spatialGrad hAi]

/-- For a constant permeability `μ₀` and a `C²` vector field `A` at `x`, the operator
`divInvPermeabilityGrad (fun _ ↦ μ₀) A x` equals `μ₀⁻¹ • Δ A x`. -/
theorem divInvPermeabilityGrad_const (μ₀ : ℝ) {A : Vec3 → Vec3} {x : Vec3}
    (hA : ContDiffAt ℝ 2 A x) :
    divInvPermeabilityGrad (fun _ ↦ μ₀) A x = μ₀⁻¹ • Laplacian.laplacian A x := by
  ext i
  have hAi : ContDiffAt ℝ 2 (fun w ↦ A w i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hA
  rw [divInvPermeabilityGrad_const_apply μ₀ hAi, PiLp.smul_apply, smul_eq_mul,
    laplacian_vec_apply hA i]

/-- Vector-potential steady-state eddy-current equation in a moving conductor:
`σ ∇ϕ - (∇ · (1 / μ) ∇) A - σ (u × (∇ × A)) = σ (u × Bₐ)` at `x`. -/
def vectorPotentialEddyEq (σ μ : Vec3 → ℝ) (ϕ : Vec3 → ℝ) (A Bₐ u : Vec3 → Vec3)
    (x : Vec3) : Prop :=
  σ x • spatialGrad ϕ x - divInvPermeabilityGrad μ A x -
      σ x • crossVec3 (u x) (spatialCurl A x) =
    σ x • crossVec3 (u x) (Bₐ x)

theorem vectorPotentialEddyEq_def (σ μ : Vec3 → ℝ) (ϕ : Vec3 → ℝ) (A Bₐ u : Vec3 → Vec3)
    (x : Vec3) :
    vectorPotentialEddyEq σ μ ϕ A Bₐ u x =
      (σ x • spatialGrad ϕ x - divInvPermeabilityGrad μ A x -
          σ x • crossVec3 (u x) (spatialCurl A x) =
        σ x • crossVec3 (u x) (Bₐ x)) := rfl

/-- Strong pointwise solution predicate for the 3D steady-state moving-conductor eddy-current
governing equations on a domain `Ω ⊆ ℝ³`. -/
def IsEddyCurrentSolOn (Ω : Set Vec3) (σ μ : Vec3 → ℝ) (ϕ : Vec3 → ℝ)
    (A Bₐ u : Vec3 → Vec3) : Prop :=
  ∀ x ∈ Ω, divConductiveCurlEq σ ϕ A Bₐ u x ∧ vectorPotentialEddyEq σ μ ϕ A Bₐ u x

theorem isEddyCurrentSolOn_def (Ω : Set Vec3) (σ μ : Vec3 → ℝ) (ϕ : Vec3 → ℝ)
    (A Bₐ u : Vec3 → Vec3) :
    IsEddyCurrentSolOn Ω σ μ ϕ A Bₐ u =
      (∀ x ∈ Ω, divConductiveCurlEq σ ϕ A Bₐ u x ∧ vectorPotentialEddyEq σ μ ϕ A Bₐ u x) := rfl

/-- Pointwise characterization of `IsEddyCurrentSolOn` on a domain `Ω`. -/
@[simp, grind =]
theorem isEddyCurrentSolOn_iff {Ω : Set Vec3} {σ μ : Vec3 → ℝ} {ϕ : Vec3 → ℝ}
    {A Bₐ u : Vec3 → Vec3} :
    IsEddyCurrentSolOn Ω σ μ ϕ A Bₐ u ↔
      ∀ x ∈ Ω, divConductiveCurlEq σ ϕ A Bₐ u x ∧ vectorPotentialEddyEq σ μ ϕ A Bₐ u x :=
  Iff.rfl

/-- Restricting an eddy-current solution to a subset preserves the solution property. -/
theorem IsEddyCurrentSolOn.mono {Ω Ω' : Set Vec3} {σ μ : Vec3 → ℝ} {ϕ : Vec3 → ℝ}
    {A Bₐ u : Vec3 → Vec3} (h : IsEddyCurrentSolOn Ω' σ μ ϕ A Bₐ u) (hsub : Ω ⊆ Ω') :
    IsEddyCurrentSolOn Ω σ μ ϕ A Bₐ u :=
  fun x hx ↦ h x (hsub hx)

end Governing3D

/-! ### Section 3: 2D Planar Reduction -/

section PlanarReduction

/-- Lifts a 2D field `f : ℝ → ℝ → F` on the `(y, z)`-plane to `Vec3` via `p ↦ f (p 1) (p 2)`. -/
def liftYZ {F : Type*} (f : ℝ → ℝ → F) (p : Vec3) : F :=
  f (p 1) (p 2)

theorem liftYZ_def {F : Type*} (f : ℝ → ℝ → F) (p : Vec3) :
    liftYZ f p = f (p 1) (p 2) := rfl

@[simp, grind =]
theorem liftYZ_apply {F : Type*} (f : ℝ → ℝ → F) (p : Vec3) :
    liftYZ f p = f (p 1) (p 2) := rfl

/-- Partial derivative with respect to `y` (`p 1`) of a planar scalar field `f : ℝ → ℝ → ℝ`. -/
def partialY (f : ℝ → ℝ → ℝ) (y z : ℝ) : ℝ :=
  deriv (fun t ↦ f t z) y

theorem partialY_def (f : ℝ → ℝ → ℝ) (y z : ℝ) :
    partialY f y z = deriv (fun t ↦ f t z) y := rfl

/-- Partial derivative with respect to `z` (`p 2`) of a planar scalar field `f : ℝ → ℝ → ℝ`. -/
def partialZ (f : ℝ → ℝ → ℝ) (y z : ℝ) : ℝ :=
  deriv (fun t ↦ f y t) z

theorem partialZ_def (f : ℝ → ℝ → ℝ) (y z : ℝ) :
    partialZ f y z = deriv (fun t ↦ f y t) z := rfl

private def yzProj : Vec3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))

private lemma yzProj_single_one : yzProj (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = (1, 0) := by
  ext <;> simp [yzProj]

private lemma yzProj_single_two : yzProj (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (0, 1) := by
  ext <;> simp [yzProj]

private lemma contDiff_liftYZ {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (fun q : ℝ × ℝ ↦ f q.1 q.2)) : ContDiff ℝ n (liftYZ f) :=
  hf.comp yzProj.contDiff

private lemma hasDerivAt_pair_y {f : ℝ → ℝ → ℝ} {y z : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z)) :
    HasDerivAt (fun t ↦ f t z) (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z) (1, 0)) y := by
  let ι : ℝ → ℝ × ℝ := fun t ↦ (t, z)
  have hι : HasDerivAt ι (1, 0) y := (hasDerivAt_id y).prodMk (hasDerivAt_const y z)
  exact hf.hasFDerivAt.comp_hasDerivAt y hι

private lemma hasDerivAt_pair_z {f : ℝ → ℝ → ℝ} {y z : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z)) :
    HasDerivAt (fun t ↦ f y t) (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z) (0, 1)) z := by
  let ι : ℝ → ℝ × ℝ := fun t ↦ (y, t)
  have hι : HasDerivAt ι (0, 1) z := (hasDerivAt_const z y).prodMk (hasDerivAt_id z)
  exact hf.hasFDerivAt.comp_hasDerivAt z hι

private lemma partialY_eq_fderiv {f : ℝ → ℝ → ℝ} {y z : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z)) :
    partialY f y z = fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z) (1, 0) :=
  (hasDerivAt_pair_y hf).deriv

private lemma partialZ_eq_fderiv {f : ℝ → ℝ → ℝ} {y z : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z)) :
    partialZ f y z = fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z) (0, 1) :=
  (hasDerivAt_pair_z hf).deriv

private lemma contDiff_partialY {n m : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (fun q : ℝ × ℝ ↦ f q.1 q.2)) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (fun q : ℝ × ℝ ↦ partialY f q.1 q.2) := by
  have hdiff := hf.differentiable (by rintro rfl; exact absurd hm (by simp))
  have hEq : (fun q : ℝ × ℝ ↦ partialY f q.1 q.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘
        fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) := funext fun q ↦ partialY_eq_fderiv (hdiff q)
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hf.fderiv_right hm)

private lemma contDiff_partialZ {n m : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (fun q : ℝ × ℝ ↦ f q.1 q.2)) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (fun q : ℝ × ℝ ↦ partialZ f q.1 q.2) := by
  have hdiff := hf.differentiable (by rintro rfl; exact absurd hm (by simp))
  have hEq : (fun q : ℝ × ℝ ↦ partialZ f q.1 q.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘
        fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) := funext fun q ↦ partialZ_eq_fderiv (hdiff q)
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf.fderiv_right hm)

private lemma partialDeriv_liftYZ_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (p : Vec3) :
    partialDeriv 0 (liftYZ f) p = 0 := by
  by_cases hd : DifferentiableAt ℝ (liftYZ f) p
  · have hγ : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p using 1
      · rfl
      · exact (one_smul _ _).symm
    have hdγ : HasFDerivAt (liftYZ f) (fderiv ℝ (liftYZ f) p)
        (p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ liftYZ f (p + t • EuclideanSpace.single (0 : Fin 3) 1))
        (partialDeriv 0 (liftYZ f) p) 0 := by
      simpa only [partialDeriv_apply, Function.comp_def] using hdγ.comp_hasDerivAt 0 hγ
    have hconst : (fun t : ℝ ↦ liftYZ f (p + t • EuclideanSpace.single (0 : Fin 3) 1)) =
        fun _ ↦ liftYZ f p := by
      funext t; simp [liftYZ_apply]
    exact hcomp.unique (by rw [hconst]; exact hasDerivAt_const 0 (liftYZ f p))
  · simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hd]

private lemma partialDeriv_liftYZ_one {f : ℝ → ℝ → ℝ} {p : Vec3}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (p 1, p 2)) :
    partialDeriv 1 (liftYZ f) p = partialY f (p 1) (p 2) := by
  have hcomp : HasFDerivAt ((fun q : ℝ × ℝ ↦ f q.1 q.2) ∘ yzProj)
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (p 1, p 2)).comp yzProj) p :=
    hf.hasFDerivAt.comp p yzProj.hasFDerivAt
  change HasFDerivAt (liftYZ f) _ p at hcomp
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, yzProj_single_one,
    partialY_eq_fderiv hf]

private lemma partialDeriv_liftYZ_two {f : ℝ → ℝ → ℝ} {p : Vec3}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (p 1, p 2)) :
    partialDeriv 2 (liftYZ f) p = partialZ f (p 1) (p 2) := by
  have hcomp : HasFDerivAt ((fun q : ℝ × ℝ ↦ f q.1 q.2) ∘ yzProj)
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (p 1, p 2)).comp yzProj) p :=
    hf.hasFDerivAt.comp p yzProj.hasFDerivAt
  change HasFDerivAt (liftYZ f) _ p at hcomp
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, yzProj_single_two,
    partialZ_eq_fderiv hf]

private lemma laplacian_liftYZ {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f q.1 q.2)) (p : Vec3) :
    Δ (liftYZ f) p = partialY (partialY f) (p 1) (p 2) + partialZ (partialZ f) (p 1) (p 2) := by
  have hf_diff := hf.differentiable (by norm_num)
  have hY_diff := (contDiff_partialY hf (m := 1) (by norm_num)).differentiable (by norm_num)
  have hZ_diff := (contDiff_partialZ hf (m := 1) (by norm_num)).differentiable (by norm_num)
  have h0 : partialDeriv 0 (liftYZ f) = 0 := funext fun q ↦ partialDeriv_liftYZ_zero f q
  have h1 : partialDeriv 1 (liftYZ f) = liftYZ (partialY f) :=
    funext fun q ↦ partialDeriv_liftYZ_one (hf_diff (q 1, q 2))
  have h2 : partialDeriv 2 (liftYZ f) = liftYZ (partialZ f) :=
    funext fun q ↦ partialDeriv_liftYZ_two (hf_diff (q 1, q 2))
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiff_liftYZ hf).contDiffAt,
    Fin.sum_univ_three, h0, h1, h2, partialDeriv_zero, zero_add,
    partialDeriv_liftYZ_one (hY_diff (p 1, p 2)),
    partialDeriv_liftYZ_two (hZ_diff (p 1, p 2))]

private lemma partialY_const_mul (c : ℝ) {f : ℝ → ℝ → ℝ} {y z : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z)) :
    partialY (fun a b ↦ c * f a b) y z = c * partialY f y z := by
  rw [partialY_def, partialY_def, deriv_const_mul c (hasDerivAt_pair_y hf).differentiableAt]

private lemma partialY_sub {f g : ℝ → ℝ → ℝ} {y z : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (y, z))
    (hg : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (y, z)) :
    partialY (fun a b ↦ f a b - g a b) y z = partialY f y z - partialY g y z := by
  have hd := (hasDerivAt_pair_y hf).fun_sub (hasDerivAt_pair_y hg)
  rw [partialY_def, hd.deriv, partialY_eq_fderiv hf, partialY_eq_fderiv hg]

/-- Schwarz mixed-partial symmetry on the `(y, z)`-plane for a `C²` scalar field:
`∂_y (∂_z f) = ∂_z (∂_y f)`. -/
theorem partialY_partialZ_comm {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f q.1 q.2)) (y z : ℝ) :
    partialY (partialZ f) y z = partialZ (partialY f) y z := by
  let p : Vec3 := WithLp.toLp 2 ![0, y, z]
  have hf_diff := hf.differentiable (by norm_num)
  have hZ_diff := (contDiff_partialZ hf (m := 1) (by norm_num)).differentiable (by norm_num)
  have hY_diff := (contDiff_partialY hf (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : partialDeriv 2 (liftYZ f) = liftYZ (partialZ f) :=
    funext fun q ↦ partialDeriv_liftYZ_two (hf_diff (q 1, q 2))
  have h2 : partialDeriv 1 (liftYZ f) = liftYZ (partialY f) :=
    funext fun q ↦ partialDeriv_liftYZ_one (hf_diff (q 1, q 2))
  calc partialY (partialZ f) y z
      = partialDeriv 1 (liftYZ (partialZ f)) p :=
          (partialDeriv_liftYZ_one (hZ_diff (p 1, p 2))).symm
    _ = partialDeriv 1 (partialDeriv 2 (liftYZ f)) p := by rw [h1]
    _ = partialDeriv 2 (partialDeriv 1 (liftYZ f)) p :=
          partialDeriv_comm (hf.comp yzProj.contDiff).contDiffAt 1 2
    _ = partialDeriv 2 (liftYZ (partialY f)) p := by rw [h2]
    _ = partialZ (partialY f) y z :=
          partialDeriv_liftYZ_two (hY_diff (p 1, p 2))

private lemma spatialCurl_planar (A_y A_z : ℝ → ℝ → ℝ)
    (hAy : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ A_y q.1 q.2))
    (hAz : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ A_z q.1 q.2)) (q : Vec3) :
    spatialCurl (fun r ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)]) q =
      WithLp.toLp 2 ![partialY A_z (q 1) (q 2) - partialZ A_y (q 1) (q 2), 0, 0] := by
  have h0 : (fun r : Vec3 ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)] 0) =
      fun _ ↦ 0 := rfl
  have h1 : (fun r : Vec3 ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)] 1) =
      liftYZ A_y := rfl
  have h2 : (fun r : Vec3 ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)] 2) =
      liftYZ A_z := rfl
  apply euclidean3_ext
  · change spatialCurl _ q 0 = partialY A_z (q 1) (q 2) - partialZ A_y (q 1) (q 2)
    rw [spatialCurl_apply_zero, h1, h2,
      partialDeriv_liftYZ_one ((hAz.differentiable one_ne_zero) (q 1, q 2)),
      partialDeriv_liftYZ_two ((hAy.differentiable one_ne_zero) (q 1, q 2))]
  · change spatialCurl _ q 1 = 0
    rw [spatialCurl_apply_one, h0, h2, partialDeriv_const, partialDeriv_liftYZ_zero A_z q,
      sub_self]
  · change spatialCurl _ q 2 = 0
    rw [spatialCurl_apply_two, h0, h1, partialDeriv_const, partialDeriv_liftYZ_zero A_y q,
      sub_self]

private lemma crossVec3_u_spatialCurl_planar (u_z : ℝ) (A_y A_z : ℝ → ℝ → ℝ)
    (hAy : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ A_y q.1 q.2))
    (hAz : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ A_z q.1 q.2)) (q : Vec3) :
    crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (spatialCurl (fun r ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)]) q) =
      WithLp.toLp 2 ![0, u_z * (partialY A_z (q 1) (q 2) - partialZ A_y (q 1) (q 2)), 0] := by
  rw [spatialCurl_planar A_y A_z hAy hAz q]
  apply euclidean3_ext <;> simp [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]

private lemma crossVec3_u_Ba_planar (u_z : ℝ) (B_x : ℝ → ℝ → ℝ) (q : Vec3) :
    crossVec3 (WithLp.toLp 2 ![0, 0, u_z]) (WithLp.toLp 2 ![B_x (q 1) (q 2), 0, 0]) =
      WithLp.toLp 2 ![0, u_z * B_x (q 1) (q 2), 0] := by
  apply euclidean3_ext <;> simp [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]

/-- **2D planar reduction of the scalar-potential divergence equation**: for constant conductivity
`σ₀ ≠ 0`, `z`-directed uniform velocity `(0, 0, u_z)`, and planar fields depending only on
`(y, z) = (p 1, p 2)`, `divConductiveCurlEq` at `p` holds if and only if
`∂_z^2 ϕ₂ + ∂_y^2 ϕ₂ + u_z ∂_y ∂_z A_y - u_z ∂_y^2 A_z = u_z ∂_y B_x` at `(p 1, p 2)`. -/
theorem divConductiveCurlEq_planar_iff {σ₀ u_z : ℝ} (hσ₀ : σ₀ ≠ 0)
    {ϕ₂ A_y A_z B_x : ℝ → ℝ → ℝ}
    (hϕ : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ϕ₂ q.1 q.2))
    (hAy : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_y q.1 q.2))
    (hAz : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_z q.1 q.2))
    (hBx : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ B_x q.1 q.2)) (p : Vec3) :
    divConductiveCurlEq (fun _ ↦ σ₀) (fun q ↦ ϕ₂ (q 1) (q 2))
        (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)])
        (fun q ↦ WithLp.toLp 2 ![B_x (q 1) (q 2), 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, 0, u_z]) p ↔
      partialZ (partialZ ϕ₂) (p 1) (p 2) + partialY (partialY ϕ₂) (p 1) (p 2) +
          u_z * partialY (partialZ A_y) (p 1) (p 2) -
          u_z * partialY (partialY A_z) (p 1) (p 2) =
        u_z * partialY B_x (p 1) (p 2) := by
  rw [divConductiveCurlEq_def]
  have hϕ_cd := (contDiff_liftYZ hϕ).contDiffAt (x := p)
  have hdiv1 : spatialDiv (fun q ↦ σ₀ • spatialGrad (fun r ↦ ϕ₂ (r 1) (r 2)) q) p =
      σ₀ * (partialY (partialY ϕ₂) (p 1) (p 2) + partialZ (partialZ ϕ₂) (p 1) (p 2)) := by
    have hgrad0 : spatialGrad (fun _ : Vec3 ↦ σ₀) p = 0 := by ext j; simp [spatialGrad_apply]
    change spatialDiv (fun q ↦ σ₀ • spatialGrad (liftYZ ϕ₂) q) p = _
    rw [spatialDiv_smul (differentiableAt_const σ₀) (differentiableAt_spatialGrad hϕ_cd), hgrad0,
      inner_zero_left, zero_add, spatialDiv_spatialGrad hϕ_cd, laplacian_liftYZ hϕ p]
  have hterm2_eq : (fun q : Vec3 ↦ σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (spatialCurl (fun r ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)]) q)) =
      fun q ↦ WithLp.toLp 2
        ![0, σ₀ * u_z * (partialY A_z (q 1) (q 2) - partialZ A_y (q 1) (q 2)), 0] := by
    funext q
    rw [crossVec3_u_spatialCurl_planar u_z A_y A_z (hAy.of_le (by norm_num))
      (hAz.of_le (by norm_num)) q]
    apply euclidean3_ext <;> simp [mul_assoc]
  have hYAz_diff := ((contDiff_partialY hAz (m := 1) (by norm_num)).differentiable one_ne_zero)
    (p 1, p 2)
  have hZAy_diff := ((contDiff_partialZ hAy (m := 1) (by norm_num)).differentiable one_ne_zero)
    (p 1, p 2)
  have hdiv2 : spatialDiv (fun q ↦ σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (spatialCurl (fun r ↦ WithLp.toLp 2 ![0, A_y (r 1) (r 2), A_z (r 1) (r 2)]) q)) p =
      σ₀ * u_z * (partialY (partialY A_z) (p 1) (p 2) -
        partialY (partialZ A_y) (p 1) (p 2)) := by
    rw [hterm2_eq, spatialDiv_apply, Fin.sum_univ_three]
    change partialDeriv 0 (fun _ ↦ (0 : ℝ)) p +
        partialDeriv 1 (liftYZ (fun y z ↦ σ₀ * u_z * (partialY A_z y z - partialZ A_y y z))) p +
        partialDeriv 2 (fun _ ↦ (0 : ℝ)) p = _
    rw [partialDeriv_const, partialDeriv_const, zero_add, add_zero,
      partialDeriv_liftYZ_one ((hYAz_diff.sub hZAy_diff).const_mul (σ₀ * u_z)),
      partialY_const_mul (σ₀ * u_z) (hYAz_diff.sub hZAy_diff), partialY_sub hYAz_diff hZAy_diff]
  have hterm3_eq : (fun q : Vec3 ↦ σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (WithLp.toLp 2 ![B_x (q 1) (q 2), 0, 0])) =
      fun q ↦ WithLp.toLp 2 ![0, σ₀ * u_z * B_x (q 1) (q 2), 0] := by
    funext q
    rw [crossVec3_u_Ba_planar u_z B_x q]
    apply euclidean3_ext <;> simp [mul_assoc]
  have hBx_diff := (hBx.differentiable one_ne_zero) (p 1, p 2)
  have hdiv3 : spatialDiv (fun q ↦ σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (WithLp.toLp 2 ![B_x (q 1) (q 2), 0, 0])) p =
      σ₀ * u_z * partialY B_x (p 1) (p 2) := by
    rw [hterm3_eq, spatialDiv_apply, Fin.sum_univ_three]
    change partialDeriv 0 (fun _ ↦ (0 : ℝ)) p +
        partialDeriv 1 (liftYZ (fun y z ↦ σ₀ * u_z * B_x y z)) p +
        partialDeriv 2 (fun _ ↦ (0 : ℝ)) p = _
    rw [partialDeriv_const, partialDeriv_const, zero_add, add_zero,
      partialDeriv_liftYZ_one (hBx_diff.const_mul (σ₀ * u_z)),
      partialY_const_mul (σ₀ * u_z) hBx_diff]
  rw [hdiv1, hdiv2, hdiv3]
  constructor
  · intro h; apply mul_left_cancel₀ hσ₀; linarith
  · intro h
    have hmul : σ₀ * (partialZ (partialZ ϕ₂) (p 1) (p 2) + partialY (partialY ϕ₂) (p 1) (p 2) +
          u_z * partialY (partialZ A_y) (p 1) (p 2) -
          u_z * partialY (partialY A_z) (p 1) (p 2)) =
        σ₀ * (u_z * partialY B_x (p 1) (p 2)) := by rw [h]
    linarith

/-- In the 2D planar geometry, the `x`-component (`0`-coordinate) of `vectorPotentialEddyEq`
vanishes identically. -/
theorem vectorPotentialEddyEq_planar_apply_zero (σ₀ μ₀ u_z : ℝ)
    (ϕ₂ A_y A_z B_x : ℝ → ℝ → ℝ) (p : Vec3) :
    (σ₀ • spatialGrad (fun q ↦ ϕ₂ (q 1) (q 2)) p -
        divInvPermeabilityGrad (fun _ ↦ μ₀)
          (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p -
        σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
          (spatialCurl (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p)) 0 =
      (σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (WithLp.toLp 2 ![B_x (p 1) (p 2), 0, 0])) 0 := by
  have hgrad0 : spatialGrad (fun q ↦ ϕ₂ (q 1) (q 2)) p 0 = 0 := by
    change spatialGrad (liftYZ ϕ₂) p 0 = 0
    rw [spatialGrad_apply, partialDeriv_liftYZ_zero]
  have hdiv0 : divInvPermeabilityGrad (fun _ ↦ μ₀)
      (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p 0 = 0 := by
    rw [divInvPermeabilityGrad_apply]
    have hsg : (fun y : Vec3 ↦ μ₀⁻¹ • spatialGrad
        (fun w ↦ WithLp.toLp 2 ![0, A_y (w 1) (w 2), A_z (w 1) (w 2)] 0) y) = 0 := by
      funext y; ext j; simp [spatialGrad_apply]
    rw [hsg, spatialDiv_apply]; simp
  have hcurl1 : spatialCurl (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p 1 =
      0 := by
    have h0 : (fun q : Vec3 ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)] 0) =
        fun _ ↦ 0 := rfl
    have h2 : (fun q : Vec3 ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)] 2) =
        liftYZ A_z := rfl
    rw [spatialCurl_apply_one, h0, h2, partialDeriv_const, partialDeriv_liftYZ_zero A_z p,
      sub_zero]
  rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hgrad0, hdiv0, crossVec3_apply_zero, hcurl1,
    crossVec3_apply_zero]
  simp

/-- **2D planar reduction of the `y`-component equation**: `vectorPotentialEddyEq` component `1`
at `p` holds if and only if
`σ₀ ∂_y ϕ₂ - μ₀⁻¹ (∂_z² A_y + ∂_y² A_y) + σ₀ u_z ∂_z A_y - σ₀ u_z ∂_y A_z = σ₀ u_z B_x`. -/
theorem vectorPotentialEddyEq_planar_apply_one_iff (σ₀ μ₀ u_z : ℝ)
    {ϕ₂ A_y A_z : ℝ → ℝ → ℝ} (B_x : ℝ → ℝ → ℝ)
    (hϕ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ϕ₂ q.1 q.2))
    (hAy : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_y q.1 q.2))
    (hAz : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ A_z q.1 q.2)) (p : Vec3) :
    ((σ₀ • spatialGrad (fun q ↦ ϕ₂ (q 1) (q 2)) p -
        divInvPermeabilityGrad (fun _ ↦ μ₀)
          (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p -
        σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
          (spatialCurl (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p)) 1 =
      (σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (WithLp.toLp 2 ![B_x (p 1) (p 2), 0, 0])) 1) ↔
      σ₀ * partialY ϕ₂ (p 1) (p 2) -
          μ₀⁻¹ * (partialZ (partialZ A_y) (p 1) (p 2) + partialY (partialY A_y) (p 1) (p 2)) +
          σ₀ * u_z * partialZ A_y (p 1) (p 2) - σ₀ * u_z * partialY A_z (p 1) (p 2) =
        σ₀ * u_z * B_x (p 1) (p 2) := by
  have h1 : (fun w : Vec3 ↦ WithLp.toLp 2 ![0, A_y (w 1) (w 2), A_z (w 1) (w 2)] 1) =
      liftYZ A_y := rfl
  have hgrad1 : spatialGrad (fun q ↦ ϕ₂ (q 1) (q 2)) p 1 = partialY ϕ₂ (p 1) (p 2) := by
    change spatialGrad (liftYZ ϕ₂) p 1 = _
    rw [spatialGrad_apply, partialDeriv_liftYZ_one ((hϕ.differentiable one_ne_zero) (p 1, p 2))]
  have hdiv1 : divInvPermeabilityGrad (fun _ ↦ μ₀)
      (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p 1 =
      μ₀⁻¹ * (partialY (partialY A_y) (p 1) (p 2) + partialZ (partialZ A_y) (p 1) (p 2)) := by
    rw [divInvPermeabilityGrad_const_apply μ₀
        (by simpa only [h1] using (contDiff_liftYZ hAy).contDiffAt (x := p)),
      h1, laplacian_liftYZ hAy p]
  have hcurl := congrArg (fun v : Vec3 ↦ v 1)
    (crossVec3_u_spatialCurl_planar u_z A_y A_z (hAy.of_le (by norm_num)) hAz p)
  have hba := congrArg (fun v : Vec3 ↦ v 1) (crossVec3_u_Ba_planar u_z B_x p)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad1, hdiv1, hcurl, hba,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor <;> intro h <;> linarith

/-- **2D planar reduction of the `z`-component equation**: `vectorPotentialEddyEq` component `2`
at `p` holds if and only if
`σ₀ ∂_z ϕ₂ - μ₀⁻¹ (∂_z² A_z + ∂_y² A_z) = 0`. -/
theorem vectorPotentialEddyEq_planar_apply_two_iff (σ₀ μ₀ u_z : ℝ)
    {ϕ₂ A_z : ℝ → ℝ → ℝ} (A_y B_x : ℝ → ℝ → ℝ)
    (hϕ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ϕ₂ q.1 q.2))
    (hAz : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_z q.1 q.2)) (p : Vec3) :
    ((σ₀ • spatialGrad (fun q ↦ ϕ₂ (q 1) (q 2)) p -
        divInvPermeabilityGrad (fun _ ↦ μ₀)
          (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p -
        σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
          (spatialCurl (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p)) 2 =
      (σ₀ • crossVec3 (WithLp.toLp 2 ![0, 0, u_z])
        (WithLp.toLp 2 ![B_x (p 1) (p 2), 0, 0])) 2) ↔
      σ₀ * partialZ ϕ₂ (p 1) (p 2) -
          μ₀⁻¹ * (partialZ (partialZ A_z) (p 1) (p 2) + partialY (partialY A_z) (p 1) (p 2)) =
        0 := by
  have h2 : (fun w : Vec3 ↦ WithLp.toLp 2 ![0, A_y (w 1) (w 2), A_z (w 1) (w 2)] 2) =
      liftYZ A_z := rfl
  have hgrad2 : spatialGrad (fun q ↦ ϕ₂ (q 1) (q 2)) p 2 = partialZ ϕ₂ (p 1) (p 2) := by
    change spatialGrad (liftYZ ϕ₂) p 2 = _
    rw [spatialGrad_apply, partialDeriv_liftYZ_two ((hϕ.differentiable one_ne_zero) (p 1, p 2))]
  have hdiv2 : divInvPermeabilityGrad (fun _ ↦ μ₀)
      (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)]) p 2 =
      μ₀⁻¹ * (partialY (partialY A_z) (p 1) (p 2) + partialZ (partialZ A_z) (p 1) (p 2)) := by
    rw [divInvPermeabilityGrad_const_apply μ₀
        (by simpa only [h2] using (contDiff_liftYZ hAz).contDiffAt (x := p)),
      h2, laplacian_liftYZ hAz p]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad2, hdiv2, crossVec3_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, sub_self, sub_zero]
  constructor <;> intro h <;> linarith

/-- Equivalence between `vectorPotentialEddyEq` in the 2D planar ansatz and the coupled planar
`y`- and `z`-component equations. -/
theorem vectorPotentialEddyEq_planar_iff (σ₀ μ₀ u_z : ℝ)
    {ϕ₂ A_y A_z : ℝ → ℝ → ℝ} (B_x : ℝ → ℝ → ℝ)
    (hϕ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ϕ₂ q.1 q.2))
    (hAy : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_y q.1 q.2))
    (hAz : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_z q.1 q.2)) (p : Vec3) :
    vectorPotentialEddyEq (fun _ ↦ σ₀) (fun _ ↦ μ₀) (fun q ↦ ϕ₂ (q 1) (q 2))
        (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)])
        (fun q ↦ WithLp.toLp 2 ![B_x (q 1) (q 2), 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, 0, u_z]) p ↔
      (σ₀ * partialY ϕ₂ (p 1) (p 2) -
            μ₀⁻¹ * (partialZ (partialZ A_y) (p 1) (p 2) + partialY (partialY A_y) (p 1) (p 2)) +
            σ₀ * u_z * partialZ A_y (p 1) (p 2) - σ₀ * u_z * partialY A_z (p 1) (p 2) =
          σ₀ * u_z * B_x (p 1) (p 2)) ∧
        (σ₀ * partialZ ϕ₂ (p 1) (p 2) -
            μ₀⁻¹ * (partialZ (partialZ A_z) (p 1) (p 2) + partialY (partialY A_z) (p 1) (p 2)) =
          0) := by
  rw [vectorPotentialEddyEq_def]
  have h0 := vectorPotentialEddyEq_planar_apply_zero σ₀ μ₀ u_z ϕ₂ A_y A_z B_x p
  have h1 := vectorPotentialEddyEq_planar_apply_one_iff σ₀ μ₀ u_z B_x hϕ hAy
    (hAz.of_le (by norm_num)) p
  have h2 := vectorPotentialEddyEq_planar_apply_two_iff σ₀ μ₀ u_z A_y B_x hϕ hAz p
  constructor
  · intro heq
    exact ⟨h1.mp (congrArg (fun v : Vec3 ↦ v 1) heq), h2.mp (congrArg (fun v : Vec3 ↦ v 2) heq)⟩
  · rintro ⟨hy, hz⟩
    exact euclidean3_ext h0 (h1.mpr hy) (h2.mpr hz)

/-- **Full 2D planar reduction of `IsEddyCurrentSolOn`**: on any domain `Ω ⊆ ℝ³`, the 3D
steady-state eddy-current system for planar fields holds on `Ω` if and only if the three coupled
2D planar PDEs hold at `(p 1, p 2)` for every `p ∈ Ω`. -/
theorem isEddyCurrentSolOn_planar_iff (Ω : Set Vec3) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (μ₀ u_z : ℝ)
    {ϕ₂ A_y A_z B_x : ℝ → ℝ → ℝ}
    (hϕ : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ϕ₂ q.1 q.2))
    (hAy : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_y q.1 q.2))
    (hAz : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ A_z q.1 q.2))
    (hBx : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ B_x q.1 q.2)) :
    IsEddyCurrentSolOn Ω (fun _ ↦ σ₀) (fun _ ↦ μ₀) (fun q ↦ ϕ₂ (q 1) (q 2))
        (fun q ↦ WithLp.toLp 2 ![0, A_y (q 1) (q 2), A_z (q 1) (q 2)])
        (fun q ↦ WithLp.toLp 2 ![B_x (q 1) (q 2), 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, 0, u_z]) ↔
      ∀ p ∈ Ω,
        (partialZ (partialZ ϕ₂) (p 1) (p 2) + partialY (partialY ϕ₂) (p 1) (p 2) +
            u_z * partialY (partialZ A_y) (p 1) (p 2) -
            u_z * partialY (partialY A_z) (p 1) (p 2) =
          u_z * partialY B_x (p 1) (p 2)) ∧
        (σ₀ * partialY ϕ₂ (p 1) (p 2) -
            μ₀⁻¹ * (partialZ (partialZ A_y) (p 1) (p 2) + partialY (partialY A_y) (p 1) (p 2)) +
            σ₀ * u_z * partialZ A_y (p 1) (p 2) - σ₀ * u_z * partialY A_z (p 1) (p 2) =
          σ₀ * u_z * B_x (p 1) (p 2)) ∧
        (σ₀ * partialZ ϕ₂ (p 1) (p 2) -
            μ₀⁻¹ * (partialZ (partialZ A_z) (p 1) (p 2) + partialY (partialY A_z) (p 1) (p 2)) =
          0) := by
  rw [isEddyCurrentSolOn_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [divConductiveCurlEq_planar_iff hσ₀ hϕ hAy hAz hBx p,
    vectorPotentialEddyEq_planar_iff σ₀ μ₀ u_z B_x (hϕ.of_le (by norm_num)) hAy hAz p]

end PlanarReduction

/-! ### Section 4: 1D Reduction and Reaction Magnetic Field -/

section Reduction1D

/-- Reaction magnetic field `b_x(z) = -dA_y/dz` associated with a 1D vector potential
component `a_y : ℝ → ℝ`. -/
def reactionField1D (a_y : ℝ → ℝ) (z : ℝ) : ℝ :=
  -deriv a_y z

theorem reactionField1D_def (a_y : ℝ → ℝ) (z : ℝ) :
    reactionField1D a_y z = -deriv a_y z := rfl

private lemma partialDeriv_comp_proj2 (a_y : ℝ → ℝ) (p : Vec3) :
    partialDeriv 2 (fun q : Vec3 ↦ a_y (q 2)) p = deriv a_y (p 2) := by
  by_cases hd : DifferentiableAt ℝ a_y (p 2)
  · have hcomp : HasFDerivAt (a_y ∘ fun q : Vec3 ↦ q 2)
        (deriv a_y (p 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      hd.hasDerivAt.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    change HasFDerivAt (fun q : Vec3 ↦ a_y (q 2)) _ p at hcomp
    rw [partialDeriv_apply, hcomp.fderiv]; simp
  · have hnot : ¬ DifferentiableAt ℝ (fun q : Vec3 ↦ a_y (q 2)) p := by
      intro hd3
      let γ : ℝ → Vec3 := fun t ↦ p + (t - p 2) • EuclideanSpace.single (2 : Fin 3) 1
      have hγ : DifferentiableAt ℝ γ (p 2) :=
        ((differentiableAt_id.sub (differentiableAt_const _)).smul_const _).const_add p
      have hγ0 : γ (p 2) = p := by simp [γ]
      have hcomp := (hγ0.symm ▸ hd3).comp (p 2) hγ
      have hEq : (fun q : Vec3 ↦ a_y (q 2)) ∘ γ = a_y := by funext t; simp [γ]
      exact hd (hEq ▸ hcomp)
    rw [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hnot,
      deriv_zero_of_not_differentiableAt hd]
    simp

/-- In the 1D reduction `A(p) = (0, a_y(p 2), 0)`, the `x`-component of `∇ × A` equals
`reactionField1D a_y (p 2) = -deriv a_y (p 2)`. -/
theorem spatialCurl_1D_apply_zero (a_y : ℝ → ℝ) (p : Vec3) :
    spatialCurl (fun q : Vec3 ↦ WithLp.toLp 2 ![0, a_y (q 2), 0]) p 0 =
      reactionField1D a_y (p 2) := by
  have h1 : (fun q : Vec3 ↦ WithLp.toLp 2 ![0, a_y (q 2), 0] 1) = fun q ↦ a_y (q 2) := rfl
  have h2 : (fun q : Vec3 ↦ WithLp.toLp 2 ![0, a_y (q 2), 0] 2) = fun _ ↦ 0 := rfl
  rw [spatialCurl_apply_zero, h1, h2, partialDeriv_const, zero_sub,
    partialDeriv_comp_proj2, reactionField1D_def]

private lemma partialY_snd (g : ℝ → ℝ) (y z : ℝ) : partialY (fun _ t ↦ g t) y z = 0 := by
  rw [partialY_def, deriv_const']

private lemma partialZ_const (c y z : ℝ) : partialZ (fun _ _ ↦ c) y z = 0 := by
  rw [partialZ_def, deriv_const']

private lemma partialZZ_snd (g : ℝ → ℝ) (y z : ℝ) :
    partialZ (partialZ (fun _ t ↦ g t)) y z = deriv (deriv g) z := rfl

private lemma partialYZ_snd (g : ℝ → ℝ) (y z : ℝ) :
    partialY (partialZ (fun _ t ↦ g t)) y z = 0 :=
  partialY_snd (deriv g) y z

/-- **1D reduction of the steady-state eddy-current system**: for `ϕ = 0`,
`A(p) = (0, a_y(p 2), 0)`, `Bₐ(p) = (b_x(p 2), 0, 0)`, `u = (0, 0, u_z)`, and constant nonzero
conductivity and permeability `σ₀ ≠ 0, μ₀ ≠ 0`, the 3D steady-state eddy-current system holds on
`Set.univ` if and only if
`-a_y''(z) + (μ₀ * σ₀ * u_z) * a_y'(z) = (μ₀ * σ₀ * u_z) * b_x(z)` for all `z : ℝ`. -/
theorem isEddyCurrentSolOn_1D_iff {σ₀ μ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (hμ₀ : μ₀ ≠ 0) (u_z : ℝ)
    {a_y b_x : ℝ → ℝ} (ha : ContDiff ℝ 2 a_y) (hb : ContDiff ℝ 1 b_x) :
    IsEddyCurrentSolOn Set.univ (fun _ ↦ σ₀) (fun _ ↦ μ₀) 0
        (fun p ↦ WithLp.toLp 2 ![0, a_y (p 2), 0])
        (fun p ↦ WithLp.toLp 2 ![b_x (p 2), 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, 0, u_z]) ↔
      ∀ z : ℝ, -(deriv (deriv a_y) z) + (μ₀ * σ₀ * u_z) * deriv a_y z =
        (μ₀ * σ₀ * u_z) * b_x z := by
  have h0_eq : (0 : Vec3 → ℝ) = fun q ↦ (fun _ _ ↦ (0 : ℝ)) (q 1) (q 2) := rfl
  have h_planar := isEddyCurrentSolOn_planar_iff Set.univ hσ₀ μ₀ u_z
    (ϕ₂ := fun _ _ ↦ 0) (A_y := fun _ z ↦ a_y z) (A_z := fun _ _ ↦ 0) (B_x := fun _ z ↦ b_x z)
    contDiff_const (ha.comp contDiff_snd) contDiff_const (hb.comp contDiff_snd)
  have hpy0 : ∀ y z, partialY (fun _ _ ↦ (0 : ℝ)) y z = 0 := fun y z ↦ partialY_snd (fun _ ↦ 0) y z
  have hpz0 : ∀ y z, partialZ (fun _ _ ↦ (0 : ℝ)) y z = 0 := fun y z ↦ partialZ_const 0 y z
  have hpyy0 : ∀ y z, partialY (partialY (fun _ _ ↦ (0 : ℝ))) y z = 0 := fun y z ↦ by
    have hEq : partialY (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := funext fun a ↦ funext (hpy0 a)
    rw [hEq, hpy0]
  have hpzz0 : ∀ y z, partialZ (partialZ (fun _ _ ↦ (0 : ℝ))) y z = 0 := fun y z ↦ by
    have hEq : partialZ (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := funext fun a ↦ funext (hpz0 a)
    rw [hEq, hpz0]
  have hpyy_ay : ∀ y z, partialY (partialY (fun _ t ↦ a_y t)) y z = 0 := fun y z ↦ by
    have hEq : partialY (fun _ t ↦ a_y t) = fun _ _ ↦ 0 :=
      funext fun a ↦ funext (partialY_snd a_y a)
    rw [hEq, hpy0]
  rw [← h0_eq] at h_planar
  rw [h_planar]
  constructor
  · intro h z
    have h2 := (h (WithLp.toLp 2 ![0, 0, z]) (Set.mem_univ _)).2.1
    change σ₀ * partialY (fun _ _ ↦ 0) 0 z -
        μ₀⁻¹ * (partialZ (partialZ (fun _ t ↦ a_y t)) 0 z +
          partialY (partialY (fun _ t ↦ a_y t)) 0 z) +
        σ₀ * u_z * partialZ (fun _ t ↦ a_y t) 0 z -
        σ₀ * u_z * partialY (fun _ _ ↦ 0) 0 z =
      σ₀ * u_z * b_x z at h2
    rw [hpy0, partialZZ_snd, hpyy_ay] at h2
    have hpz_ay : partialZ (fun _ t ↦ a_y t) 0 z = deriv a_y z := rfl
    rw [hpz_ay] at h2
    have hmul : μ₀ * (σ₀ * 0 - μ₀⁻¹ * (deriv (deriv a_y) z + 0) +
        σ₀ * u_z * deriv a_y z - σ₀ * u_z * 0) = μ₀ * (σ₀ * u_z * b_x z) := by rw [h2]
    calc -(deriv (deriv a_y) z) + (μ₀ * σ₀ * u_z) * deriv a_y z
        = μ₀ * (σ₀ * 0 - μ₀⁻¹ * (deriv (deriv a_y) z + 0) +
            σ₀ * u_z * deriv a_y z - σ₀ * u_z * 0) := by field_simp [hμ₀]; ring
      _ = μ₀ * (σ₀ * u_z * b_x z) := hmul
      _ = (μ₀ * σ₀ * u_z) * b_x z := by ring
  · intro hode p _
    refine ⟨?_, ?_, ?_⟩
    · simp only [hpzz0, hpyy0, partialYZ_snd, partialY_snd]; ring
    · simp only [hpy0, partialZZ_snd, hpyy_ay]
      have hpz_ay : partialZ (fun _ t ↦ a_y t) (p 1) (p 2) = deriv a_y (p 2) := rfl
      rw [hpz_ay]
      apply mul_left_cancel₀ hμ₀
      calc μ₀ * (σ₀ * 0 - μ₀⁻¹ * (deriv (deriv a_y) (p 2) + 0) +
            σ₀ * u_z * deriv a_y (p 2) - σ₀ * u_z * 0)
          = -(deriv (deriv a_y) (p 2)) + (μ₀ * σ₀ * u_z) * deriv a_y (p 2) := by
            field_simp [hμ₀]; ring
        _ = (μ₀ * σ₀ * u_z) * b_x (p 2) := hode (p 2)
        _ = μ₀ * (σ₀ * u_z * b_x (p 2)) := by ring
    · simp only [hpz0, hpzz0, hpyy0]; ring

end Reduction1D

/-! ### Section 5: Concrete Nontrivial Analytical PDE Solution Witness -/

section AnalyticWitness

/-- Analytical 1D vector potential
`A_y(z) = B₀ * (z - (exp (k * z) - 1) / (k * exp (k * L)))`
for constant applied field `B₀` and parameter `k = μ₀ * σ₀ * u_z`. -/
def analytic1DPotential (k L B₀ z : ℝ) : ℝ :=
  B₀ * (z - (Real.exp (k * z) - 1) / (k * Real.exp (k * L)))

theorem analytic1DPotential_def (k L B₀ z : ℝ) :
    analytic1DPotential k L B₀ z =
      B₀ * (z - (Real.exp (k * z) - 1) / (k * Real.exp (k * L))) := rfl

/-- The analytical 1D vector potential `analytic1DPotential k L B₀` is of class `C²`. -/
theorem contDiff_analytic1DPotential (k L B₀ : ℝ) :
    ContDiff ℝ 2 (analytic1DPotential k L B₀) := by
  have hfun : analytic1DPotential k L B₀ =
      fun z ↦ B₀ * (z - (Real.exp (k * z) - 1) / (k * Real.exp (k * L))) := rfl
  rw [hfun]
  exact contDiff_const.mul (contDiff_id.sub
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _))

/-- Boundary condition at `z = 0`: `analytic1DPotential k L B₀ 0 = 0`. -/
@[simp]
theorem analytic1DPotential_zero (k L B₀ : ℝ) :
    analytic1DPotential k L B₀ 0 = 0 := by
  simp [analytic1DPotential_def]

private lemma hasDerivAt_analytic1DPotential {k : ℝ} (hk : k ≠ 0) (L B₀ z : ℝ) :
    HasDerivAt (analytic1DPotential k L B₀)
      (B₀ * (1 - Real.exp (k * z) / Real.exp (k * L))) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul k
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (Real.exp (k * z) * k) z :=
    (Real.hasDerivAt_exp (k * z)).comp z hlin
  have hdiv : HasDerivAt (fun t : ℝ ↦ (Real.exp (k * t) - 1) / (k * Real.exp (k * L)))
      ((Real.exp (k * z) * k) / (k * Real.exp (k * L))) z :=
    (hexp.sub_const 1).div_const (k * Real.exp (k * L))
  have hd : HasDerivAt (analytic1DPotential k L B₀)
      (B₀ * (1 - (Real.exp (k * z) * k) / (k * Real.exp (k * L)))) z :=
    ((hasDerivAt_id z).fun_sub hdiv).const_mul B₀
  convert hd using 2
  have hexp_ne : Real.exp (k * L) ≠ 0 := Real.exp_ne_zero _
  field_simp [hk, hexp_ne]

/-- Exact derivative formula for `analytic1DPotential`. -/
theorem deriv_analytic1DPotential {k : ℝ} (hk : k ≠ 0) (L B₀ z : ℝ) :
    deriv (analytic1DPotential k L B₀) z =
      B₀ * (1 - Real.exp (k * z) / Real.exp (k * L)) :=
  (hasDerivAt_analytic1DPotential hk L B₀ z).deriv

/-- Neumann boundary condition at `z = L`: `deriv (analytic1DPotential k L B₀) L = 0`. -/
theorem deriv_analytic1DPotential_right {k : ℝ} (hk : k ≠ 0) (L B₀ : ℝ) :
    deriv (analytic1DPotential k L B₀) L = 0 := by
  rw [deriv_analytic1DPotential hk L B₀ L, div_self (Real.exp_ne_zero _), sub_self, mul_zero]

/-- `analytic1DPotential k L B₀` solves `-a_y''(z) + k * a_y'(z) = k * B₀` everywhere. -/
theorem analytic1DPotential_ode {k : ℝ} (hk : k ≠ 0) (L B₀ z : ℝ) :
    -(deriv (deriv (analytic1DPotential k L B₀)) z) +
        k * deriv (analytic1DPotential k L B₀) z = k * B₀ := by
  have hderiv_fun : deriv (analytic1DPotential k L B₀) =
      fun t ↦ B₀ * (1 - Real.exp (k * t) / Real.exp (k * L)) :=
    funext fun t ↦ deriv_analytic1DPotential hk L B₀ t
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul k
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (Real.exp (k * z) * k) z :=
    (Real.hasDerivAt_exp (k * z)).comp z hlin
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t) / Real.exp (k * L))
      ((Real.exp (k * z) * k) / Real.exp (k * L)) z :=
    hexp.div_const (Real.exp (k * L))
  have hsnd : HasDerivAt (deriv (analytic1DPotential k L B₀))
      (B₀ * (0 - (Real.exp (k * z) * k) / Real.exp (k * L))) z := by
    rw [hderiv_fun]
    simpa only [Pi.sub_apply] using ((hasDerivAt_const z (1 : ℝ)).sub hdiv).const_mul B₀
  rw [hsnd.deriv, deriv_analytic1DPotential hk L B₀ z]
  ring

/-- **Concrete nontrivial analytical PDE solution witness**: for strictly positive `μ₀`, `σ₀`,
`u_z`, `L`, and nonzero constant applied field `B₀`, `analytic1DPotential (μ₀ * σ₀ * u_z) L B₀`
is `C²`, satisfies the homogeneous boundary conditions `a_y 0 = 0` and `deriv a_y L = 0`, solves
the 1D ODE, lifts to a global 3D eddy-current solution on `Set.univ`, and has nonzero reaction
magnetic field at `z = 0`. -/
theorem isEddyCurrentSolOn_analytic1DPotential {μ₀ σ₀ u_z L B₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀) (hu : 0 < u_z) (hL : 0 < L) (hB₀ : B₀ ≠ 0) :
    let k := μ₀ * σ₀ * u_z
    let a_y := analytic1DPotential k L B₀
    ContDiff ℝ 2 a_y ∧
      a_y 0 = 0 ∧
      deriv a_y L = 0 ∧
      (∀ z : ℝ, -(deriv (deriv a_y) z) + k * deriv a_y z = k * B₀) ∧
      IsEddyCurrentSolOn Set.univ (fun _ ↦ σ₀) (fun _ ↦ μ₀) 0
        (fun p ↦ WithLp.toLp 2 ![0, a_y (p 2), 0])
        (fun _ ↦ WithLp.toLp 2 ![B₀, 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, 0, u_z]) ∧
      reactionField1D a_y 0 ≠ 0 := by
  intro k a_y
  have hk_pos : 0 < k := mul_pos (mul_pos hμ₀ hσ₀) hu
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have ha_cd : ContDiff ℝ 2 a_y := contDiff_analytic1DPotential k L B₀
  have hode : ∀ z : ℝ, -(deriv (deriv a_y) z) + k * deriv a_y z = k * B₀ :=
    fun z ↦ analytic1DPotential_ode hk_ne L B₀ z
  refine ⟨ha_cd, analytic1DPotential_zero k L B₀, deriv_analytic1DPotential_right hk_ne L B₀,
    hode, ?_, ?_⟩
  · exact (isEddyCurrentSolOn_1D_iff hσ₀.ne' hμ₀.ne' u_z ha_cd contDiff_const).mpr hode
  · rw [reactionField1D_def, deriv_analytic1DPotential hk_ne L B₀ 0, mul_zero, Real.exp_zero]
    have hlt : 1 < Real.exp (k * L) := Real.one_lt_exp_iff.mpr (mul_pos hk_pos hL)
    have hdiv_lt : 1 / Real.exp (k * L) < 1 := (div_lt_one (Real.exp_pos (k * L))).mpr hlt
    exact neg_ne_zero.mpr (mul_ne_zero hB₀ (sub_ne_zero.mpr hdiv_lt.ne'))

end AnalyticWitness

end Papers.arxiv_1608_01185
