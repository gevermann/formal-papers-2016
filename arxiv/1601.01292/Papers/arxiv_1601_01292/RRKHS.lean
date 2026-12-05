module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ebadian, Saeed Hashemi Sababe,
   "Relative reproducing kernels in vector-valued Hilbert and Banach spaces", arXiv:1601.01292,
   https://arxiv.org/abs/1601.01292. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector-Valued Relative Reproducing Kernel Hilbert Spaces

This module formalizes the Hilbert-space definitions and results of Ali Ebadian and Saeed
Hashemi Sababe, *Relative Reproducing Kernels in Vector-Valued Hilbert and Banach Spaces*
(`arXiv:1601.01292`):

- Definition 2.1 (`main.tex:163-170`): vector-valued relative reproducing kernel Hilbert spaces
  (RRKHS), both on an existing `RKHS 𝕜 H X V` (`IsRelativeReproducingKernel`) and in the more
  general setting of a Hilbert space of functions with continuous difference evaluation
  (`RelativeRKHS`).
- Section 1 (`main.tex:123-126`): scalar relative reproducing kernel Hilbert spaces as the
  `V = 𝕜` specialization.
- Theorem 2.3 (`\label{t1}`, `main.tex:178-189`): uniqueness of the relative reproducing kernel
  `M_{x,y}` and the cocycle identity `M_{x₁,x₂} + M_{x₂,x₃} = M_{x₁,x₃}` (both in
  `V →L[𝕜] H` and pointwise at every `v : V` and `t : X`).
- Theorem 2.6 (`main.tex:202-207`): the subspace inclusion `H_M ⊆ H_K ⊆ H`, together with the
  orthogonal-complement characterization `H_Mᗮ = {f ∈ H | ∀ x y, f x = f y}` and a concrete
  witness on `EuclideanSpace ℂ (Fin 3)` showing strict inclusion `H_M < H_K = ⊤`.

## Main declarations

- `Papers.arxiv_1601_01292.IsRelativeReproducingKernel`
- `Papers.arxiv_1601_01292.relKerFun`
- `Papers.arxiv_1601_01292.RelativeRKHS`
- `Papers.arxiv_1601_01292.isRelativeReproducingKernel_unique`
- `Papers.arxiv_1601_01292.isRelativeReproducingKernel_add`
- `Papers.arxiv_1601_01292.reproducingSubspace`
- `Papers.arxiv_1601_01292.relativeReproducingSubspace`
- `Papers.arxiv_1601_01292.theorem_2_6`
- `Papers.arxiv_1601_01292.nonvacuity_rrkhs_strict_inclusion`
-/

public section

namespace Papers.arxiv_1601_01292

open ContinuousLinearMap InnerProductSpace Submodule
open scoped ComplexConjugate

/-- The relative reproducing kernel subspace `H_M = closed span {M_{x,y} v | x, y ∈ X, v ∈ V}`,
analogous to `H_K` in eq. (1.6) (`main.tex:121, 205`). -/
def relativeReproducingSubspace {𝕜 X V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (M : X → X → (V →L[𝕜] H)) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 {M x y v | (x : X) (y : X) (v : V)}).topologicalClosure

theorem relativeReproducingSubspace_def {𝕜 X V H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (M : X → X → (V →L[𝕜] H)) :
    relativeReproducingSubspace H M =
      (Submodule.span 𝕜 {M x y v | (x : X) (y : X) (v : V)}).topologicalClosure := by rfl

section RKHSRelative

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [RKHS 𝕜 H X V]

variable (H) in
/-- Definition 2.1 (`main.tex:163-170`): a family `M : X → X → (V →L[𝕜] H)` has the
relative reproducing property on a vector-valued RKHS `H` if `f y - f x = (M x y).adjoint f`
for all `x, y : X` and `f : H`. -/
def IsRelativeReproducingKernel (M : X → X → (V →L[𝕜] H)) : Prop :=
  ∀ (x y : X) (f : H), f y - f x = (M x y).adjoint f

theorem isRelativeReproducingKernel_def (M : X → X → (V →L[𝕜] H)) :
    IsRelativeReproducingKernel H M =
      (∀ (x y : X) (f : H), f y - f x = (M x y).adjoint f) := by rfl

@[simp]
theorem isRelativeReproducingKernel_iff {M : X → X → (V →L[𝕜] H)} :
    IsRelativeReproducingKernel H M ↔
      ∀ (x y : X) (f : H), f y - f x = (M x y).adjoint f := by rfl

variable (H) in
/-- Canonical relative reproducing kernel `M_{x,y} = K_y - K_x` on any vector-valued RKHS `H`. -/
noncomputable def relKerFun (x y : X) : V →L[𝕜] H :=
  RKHS.kerFun H y - RKHS.kerFun H x

theorem relKerFun_def (x y : X) :
    relKerFun H x y = RKHS.kerFun H y - RKHS.kerFun H x := by rfl

@[simp]
theorem relKerFun_apply (x y : X) (v : V) :
    relKerFun H x y v = RKHS.kerFun H y v - RKHS.kerFun H x v := by rfl

@[simp]
theorem adjoint_relKerFun (x y : X) (f : H) :
    (relKerFun H x y).adjoint f = f y - f x := by
  simp [relKerFun_def, map_sub]

/-- Every vector-valued RKHS admits a relative reproducing kernel, namely `relKerFun H`. -/
theorem isRelativeReproducingKernel_relKerFun :
    IsRelativeReproducingKernel H (relKerFun H) := by
  intro x y f
  simp

/-- Inner-product form of the relative reproducing property (right argument):
`⟪f, M x y v⟫_𝕜 = ⟪f y - f x, v⟫_𝕜`. -/
theorem IsRelativeReproducingKernel.inner_right {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) (x y : X) (v : V) (f : H) :
    ⟪f, M x y v⟫_𝕜 = ⟪f y - f x, v⟫_𝕜 := by
  rw [hM x y f, adjoint_inner_left]

/-- Inner-product form of the relative reproducing property (left argument):
`⟪M x y v, f⟫_𝕜 = ⟪v, f y - f x⟫_𝕜`. -/
theorem IsRelativeReproducingKernel.inner_left {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) (x y : X) (v : V) (f : H) :
    ⟪M x y v, f⟫_𝕜 = ⟪v, f y - f x⟫_𝕜 := by
  rw [hM x y f, adjoint_inner_right]

/-- Scalar specialization (`V = 𝕜`, `main.tex:123-126`): setting `m_{x,y} = M x y 1 ∈ H`
yields `⟪m_{x,y}, f⟫_𝕜 = f y - f x` (with Mathlib's linearity in the second argument). -/
theorem IsRelativeReproducingKernel.scalar_apply {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] [RKHS 𝕜 H' X 𝕜]
    {M : X → X → (𝕜 →L[𝕜] H')} (hM : IsRelativeReproducingKernel H' M)
    (x y : X) (f : H') :
    f y - f x = ⟪M x y 1, f⟫_𝕜 := by
  have h := hM.inner_left x y 1 f
  simpa using h.symm

/-- Theorem 2.3 (`\label{t1}`, `main.tex:178-189`), uniqueness part: any relative reproducing
kernel on `H` equals `relKerFun H`. -/
theorem IsRelativeReproducingKernel.eq_relKerFun {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) :
    M = relKerFun H := by
  funext x y
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left 𝕜
  intro f
  rw [hM.inner_right x y v f, (isRelativeReproducingKernel_relKerFun (H := H)).inner_right]

/-- Theorem 2.3 (`\label{t1}`, `main.tex:178-189`), uniqueness part: the relative reproducing
kernel `M_{x,y}` is unique. -/
theorem isRelativeReproducingKernel_unique {M₁ M₂ : X → X → (V →L[𝕜] H)}
    (h₁ : IsRelativeReproducingKernel H M₁) (h₂ : IsRelativeReproducingKernel H M₂) :
    M₁ = M₂ := by
  rw [h₁.eq_relKerFun, h₂.eq_relKerFun]

/-- Theorem 2.3 (`\label{t1}`, `main.tex:178-189`), existence and uniqueness combined. -/
theorem existsUnique_isRelativeReproducingKernel :
    ∃! M : X → X → (V →L[𝕜] H), IsRelativeReproducingKernel H M :=
  ⟨relKerFun H, isRelativeReproducingKernel_relKerFun, fun _ hM ↦ hM.eq_relKerFun⟩

/-- Theorem 2.3 (`\label{5}`, `main.tex:178-189`), cocycle additivity in `V →L[𝕜] H`:
`M_{x₁,x₂} + M_{x₂,x₃} = M_{x₁,x₃}`. -/
theorem isRelativeReproducingKernel_add {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) (x₁ x₂ x₃ : X) :
    M x₁ x₂ + M x₂ x₃ = M x₁ x₃ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left 𝕜
  intro f
  rw [add_apply, inner_add_right,
    hM.inner_right x₁ x₂ v f, hM.inner_right x₂ x₃ v f, hM.inner_right x₁ x₃ v f,
    ← inner_add_left]
  congr 1
  abel

/-- Theorem 2.3 (`\label{5}`, `main.tex:178-189`), pointwise evaluation form:
`(M_{x₁,x₂} v)(t) + (M_{x₂,x₃} v)(t) = (M_{x₁,x₃} v)(t)` for all `x₁, x₂, x₃, t : X` and
`v : V`. -/
theorem isRelativeReproducingKernel_add_apply {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) (x₁ x₂ x₃ t : X) (v : V) :
    (M x₁ x₂ v) t + (M x₂ x₃ v) t = (M x₁ x₃ v) t := by
  have h := congrArg (fun T : V →L[𝕜] H ↦ (T v) t) (isRelativeReproducingKernel_add hM x₁ x₂ x₃)
  simpa using h

variable (H) in
/-- The reproducing kernel subspace `H_K = closed span {K_x v | x ∈ X, v ∈ V}`
(`main.tex:121`, eq. (1.6)). -/
def reproducingSubspace : Submodule 𝕜 H :=
  (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : X) (v : V)}).topologicalClosure

theorem reproducingSubspace_def :
    reproducingSubspace H =
      (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : X) (v : V)}).topologicalClosure := by rfl

/-- In any RKHS `H`, `H_K = H` (`RKHS.kerFun_dense`, `main.tex:121`). -/
theorem reproducingSubspace_eq_top : reproducingSubspace H = ⊤ :=
  RKHS.kerFun_dense H

/-- Theorem 2.6 (`main.tex:202-207`): if `H` is a Hilbert space of functions with reproducing
kernel `K` and relative reproducing kernel `M`, then `H_M ≤ H_K ≤ H`. -/
theorem theorem_2_6 {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) :
    relativeReproducingSubspace H M ≤ reproducingSubspace H ∧
      reproducingSubspace H ≤ (⊤ : Submodule 𝕜 H) := by
  refine ⟨?_, le_top⟩
  rw [relativeReproducingSubspace_def, reproducingSubspace_def]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro g ⟨x, y, v, rfl⟩
  rw [hM.eq_relKerFun, relKerFun_apply]
  exact Submodule.sub_mem _
    (Submodule.subset_span ⟨y, v, rfl⟩)
    (Submodule.subset_span ⟨x, v, rfl⟩)

/-- Set-inclusion form of Theorem 2.6 (`main.tex:205`):
`(H_M : Set H) ⊆ (H_K : Set H) ⊆ Set.univ`. -/
theorem theorem_2_6_set {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) :
    (relativeReproducingSubspace H M : Set H) ⊆ (reproducingSubspace H : Set H) ∧
      (reproducingSubspace H : Set H) ⊆ Set.univ :=
  ⟨(theorem_2_6 hM).1, Set.subset_univ _⟩

/-- Orthogonal complement characterization of `H_M`: an element `f ∈ H` lies in `H_Mᗮ` if and
only if `f` is constant on `X`. -/
theorem mem_orthogonal_relativeReproducingSubspace_iff {M : X → X → (V →L[𝕜] H)}
    (hM : IsRelativeReproducingKernel H M) (f : H) :
    f ∈ (relativeReproducingSubspace H M)ᗮ ↔ ∀ x y : X, f x = f y := by
  constructor
  · intro hf x y
    apply sub_eq_zero.mp
    rw [← neg_eq_zero, neg_sub]
    apply ext_inner_right 𝕜
    intro v
    rw [inner_zero_left, ← hM.inner_right x y v f]
    have hmem : M x y v ∈ relativeReproducingSubspace H M :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, v, rfl⟩)
    exact inner_eq_zero_symm.mp (hf (M x y v) hmem)
  · intro hconst g hg
    have hmem_orth : ∀ u ∈ Submodule.span 𝕜 {M x y v | (x : X) (y : X) (v : V)},
        ⟪u, f⟫_𝕜 = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, y, v, rfl⟩
        rw [hM.inner_left x y v f, hconst y x, sub_self, inner_zero_right]
      · simp
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha
        rw [inner_smul_left, ha, mul_zero]
    have hcl : relativeReproducingSubspace H M ≤ (𝕜 ∙ f)ᗮ := by
      rw [relativeReproducingSubspace_def]
      apply Submodule.topologicalClosure_minimal
      · intro u hu
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact inner_eq_zero_symm.mp (hmem_orth u hu)
      · exact Submodule.isClosed_orthogonal _
    have hgf := hcl hg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hgf
    exact inner_eq_zero_symm.mp hgf

end RKHSRelative

/-- General vector-valued relative reproducing kernel Hilbert space (without requiring pointwise
evaluation itself to be continuous): a Hilbert space `H` of `V`-valued functions on `X` equipped
with a continuous linear difference-evaluation map `f ↦ f y - f x`. -/
structure RelativeRKHS (𝕜 H X V : Type*) [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  /-- Injective linear embedding of `H` into functions `X → V`. -/
  coeLM : H →ₗ[𝕜] (X → V)
  coeLM_injective : Function.Injective coeLM
  /-- Continuity of the difference evaluation `f ↦ f y - f x`. -/
  continuous_diffEval : ∀ x y : X, Continuous (fun f : H ↦ coeLM f y - coeLM f x)

/-- Every `RKHS 𝕜 H X V` induces a `RelativeRKHS 𝕜 H X V`. -/
noncomputable def rkhsToRelativeRKHS {𝕜 H X V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [RKHS 𝕜 H X V] : RelativeRKHS 𝕜 H X V where
  coeLM := (RKHS.coeCLM 𝕜 (H := H)).toLinearMap
  coeLM_injective := RKHS.coeCLM_injective (𝕜 := 𝕜) (H := H)
  continuous_diffEval x y :=
    ((continuous_apply y).comp (RKHS.coeCLM 𝕜 (H := H)).continuous).sub
      ((continuous_apply x).comp (RKHS.coeCLM 𝕜 (H := H)).continuous)

section GeneralRelativeRKHS

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Continuous difference-evaluation operator `f ↦ f y - f x` on a `RelativeRKHS`. -/
noncomputable def RelativeRKHS.diffEval (h : RelativeRKHS 𝕜 H X V) (x y : X) : H →L[𝕜] V :=
  { toFun := fun f ↦ h.coeLM f y - h.coeLM f x
    map_add' := fun f g ↦ by simp [sub_add_sub_comm]
    map_smul' := fun c f ↦ by simp [smul_sub]
    cont := h.continuous_diffEval x y }

@[simp]
theorem RelativeRKHS.diffEval_apply (h : RelativeRKHS 𝕜 H X V) (x y : X) (f : H) :
    h.diffEval x y f = h.coeLM f y - h.coeLM f x := by rfl

variable [CompleteSpace V] [CompleteSpace H]

/-- Canonical relative reproducing kernel `M_{x,y} = (diffEval x y).adjoint` on any
`RelativeRKHS`. -/
noncomputable def RelativeRKHS.relKernel (h : RelativeRKHS 𝕜 H X V) (x y : X) : V →L[𝕜] H :=
  (h.diffEval x y).adjoint

@[simp]
theorem RelativeRKHS.adjoint_relKernel (h : RelativeRKHS 𝕜 H X V) (x y : X) (f : H) :
    (h.relKernel x y).adjoint f = h.coeLM f y - h.coeLM f x := by
  simp [RelativeRKHS.relKernel]

/-- Generalized Theorem 2.3: uniqueness and cocycle additivity hold in every
`RelativeRKHS`, even without assuming continuity of individual point evaluations. -/
theorem RelativeRKHS.existsUnique_relKernel (h : RelativeRKHS 𝕜 H X V) :
    ∃! M : X → X → (V →L[𝕜] H),
      ∀ (x y : X) (f : H), h.coeLM f y - h.coeLM f x = (M x y).adjoint f := by
  refine ⟨h.relKernel, fun x y f ↦ by simp, fun M hM ↦ ?_⟩
  funext x y
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left 𝕜
  intro f
  rw [← adjoint_inner_left, ← hM x y f, ← h.adjoint_relKernel, adjoint_inner_left]

theorem RelativeRKHS.relKernel_add (h : RelativeRKHS 𝕜 H X V) (x₁ x₂ x₃ : X) :
    h.relKernel x₁ x₂ + h.relKernel x₂ x₃ = h.relKernel x₁ x₃ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left 𝕜
  intro f
  rw [add_apply, inner_add_right,
    ← adjoint_inner_left, ← adjoint_inner_left, ← adjoint_inner_left,
    h.adjoint_relKernel, h.adjoint_relKernel, h.adjoint_relKernel, ← inner_add_left]
  congr 1
  abel

end GeneralRelativeRKHS

section NonVacuity

/-- Concrete non-vacuous RKHS: `EuclideanSpace ℂ (Fin 3)` viewed as functions `Fin 3 → ℂ`. -/
noncomputable local instance instRKHSEuclideanFinThree :
    RKHS ℂ (EuclideanSpace ℂ (Fin 3)) (Fin 3) ℂ where
  coeCLM := WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ) |>.toContinuousLinearMap
  coeCLM_injective := (WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).injective

/-- Concrete `RelativeRKHS` instance on `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def euclideanFinThreeRelativeRKHS :
    RelativeRKHS ℂ (EuclideanSpace ℂ (Fin 3)) (Fin 3) ℂ :=
  rkhsToRelativeRKHS

/-- Joint non-vacuity for Definition 2.1, Theorem 2.3, and Theorem 2.6: on
`EuclideanSpace ℂ (Fin 3)`, `relKerFun` is the unique relative reproducing kernel, satisfies
the cocycle identity, and satisfies the strict inclusion `H_M < H_K = ⊤` (the nonzero constant
function `(1, 1, 1)` lies in `H_Mᗮ`). -/
theorem nonvacuity_rrkhs_strict_inclusion :
    let H := EuclideanSpace ℂ (Fin 3)
    IsRelativeReproducingKernel (𝕜 := ℂ) (X := Fin 3) (V := ℂ) H (relKerFun H) ∧
      relKerFun (𝕜 := ℂ) (X := Fin 3) (V := ℂ) H 0 1 +
        relKerFun (𝕜 := ℂ) (X := Fin 3) (V := ℂ) H 1 2 =
        relKerFun (𝕜 := ℂ) (X := Fin 3) (V := ℂ) H 0 2 ∧
      relativeReproducingSubspace (𝕜 := ℂ) (X := Fin 3) (V := ℂ) H (relKerFun H) <
        reproducingSubspace (𝕜 := ℂ) (X := Fin 3) (V := ℂ) H := by
  dsimp only
  have hM : IsRelativeReproducingKernel (𝕜 := ℂ) (X := Fin 3) (V := ℂ)
      (EuclideanSpace ℂ (Fin 3)) (relKerFun (EuclideanSpace ℂ (Fin 3))) :=
    isRelativeReproducingKernel_relKerFun
  refine ⟨hM, isRelativeReproducingKernel_add hM 0 1 2, ?_⟩
  refine lt_of_le_of_ne (theorem_2_6 hM).1 ?_
  intro heq
  rw [reproducingSubspace_eq_top] at heq
  let c : EuclideanSpace ℂ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun _ ↦ (1 : ℂ))
  have hc_orth : c ∈ (relativeReproducingSubspace (𝕜 := ℂ) (X := Fin 3) (V := ℂ)
      (EuclideanSpace ℂ (Fin 3)) (relKerFun (EuclideanSpace ℂ (Fin 3))))ᗮ := by
    rw [mem_orthogonal_relativeReproducingSubspace_iff hM]
    intro x y
    rfl
  rw [heq] at hc_orth
  have hc_zero : c = 0 := by
    have h0 := hc_orth c trivial
    exact inner_self_eq_zero.mp h0
  have h1 : (c : Fin 3 → ℂ) 0 = (1 : ℂ) := rfl
  have h0 : (c : Fin 3 → ℂ) 0 = 0 := by rw [hc_zero]; rfl
  exact one_ne_zero (h1.symm.trans h0)

end NonVacuity

end Papers.arxiv_1601_01292
