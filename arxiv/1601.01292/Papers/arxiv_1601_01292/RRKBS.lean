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

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.NormedSpace.LumerGiles
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Papers.arxiv_1601_01292.RRKHS

/-!
# Vector-Valued Relative Reproducing Kernel Banach Spaces

This module formalizes the Banach-space background and results of Ali Ebadian and Saeed
Hashemi Sababe, *Relative Reproducing Kernels in Vector-Valued Hilbert and Banach Spaces*
(`arXiv:1601.01292`):

- Section 1 (`main.tex:127-161`): semi-inner products (noting and refuting the printed
  un-conjugated homogeneity typo at `main.tex:132`), Giles' Banach-space Riesz representation
  theorem (`bijective_dualityMap` on uniformly convex, uniformly smooth Banach spaces),
  Banach spaces of `Λ`-valued functions (`FunctionBanachSpace`), and `Λ`-valued RKBS (`RKBS`).
- Definition 2.2 (`main.tex:171-177`): vector-valued relative reproducing kernel Banach spaces
  (`RRKBS`), difference-evaluation operators `ζ_{x,y}` (`RRKBS.diffEval`), and semi-inner-product
  relative reproducing kernels `M_{x,y}` (`RRKBS.IsSemiInnerRelativeKernel`).
- Uniqueness and sharp dual-space additivity in every RRKBS:
  - Refutes the non-uniqueness claim of Theorem 2.4 (`main.tex:190-195`) under both the
    difference-evaluation reading (`rrkbs_diffEval_unique`) and the semi-inner-product relative
    kernel reading (`rrkbs_existsUnique_semiInnerRelativeKernel`).
  - Proves Theorem 2.5 (`main.tex:196-201`) in full generality (without needing local compactness
    of `Λ`, via `rrkbs_diffEval_unique` and `rrkbs_semiInnerRelativeKernel_unique`).
  - Proves the sharp Banach-space cocycle identity in the dual space:
    `dualityMap 𝕜 (M x₁ x₂ v) + dualityMap 𝕜 (M x₂ x₃ v) = dualityMap 𝕜 (M x₁ x₃ v)`.

## Main declarations

- `Papers.arxiv_1601_01292.not_exists_nonconj_semiInnerProduct`
- `Papers.arxiv_1601_01292.bijective_dualityMap`
- `Papers.arxiv_1601_01292.FunctionBanachSpace`
- `Papers.arxiv_1601_01292.RKBS`
- `Papers.arxiv_1601_01292.RRKBS`
- `Papers.arxiv_1601_01292.RRKBS.IsSemiInnerRelativeKernel`
- `Papers.arxiv_1601_01292.rrkbs_diffEval_unique`
- `Papers.arxiv_1601_01292.rrkbs_existsUnique_semiInnerRelativeKernel`
- `Papers.arxiv_1601_01292.rrkbs_semiInnerRelativeKernel_unique`
- `Papers.arxiv_1601_01292.rrkbs_dualityMap_semiInnerRelativeKernel_add`
-/

public section

namespace Papers.arxiv_1601_01292

open ContinuousLinearMap NormedSpace

section SemiInnerProductErratum

/-- Erratum for Section 1 (`main.tex:132`): the printed axiom `[f, α g]_V = α [f, g]_V`
(missing complex conjugation on `α`, despite being labeled "(conjugate homogeneity)") is
inconsistent with linearity in the first variable and norm compatibility `[f, f]_V = ‖f‖^2` on
every nontrivial complex normed space `V`. -/
theorem not_exists_nonconj_semiInnerProduct {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] :
    ¬ ∃ s : V → V → ℂ,
        (∀ (α : ℂ) (f g : V), s (α • f) g = α * s f g) ∧
        (∀ (α : ℂ) (f g : V), s f (α • g) = α * s f g) ∧
        (∀ f : V, s f f = (‖f‖ : ℂ) ^ 2) := by
  rintro ⟨s, hlin, hhom, hcomp⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : V)
  have h1 : s (Complex.I • f) (Complex.I • f) = (‖Complex.I • f‖ : ℂ) ^ 2 := hcomp _
  have h2 : s (Complex.I • f) (Complex.I • f) = -((‖f‖ : ℂ) ^ 2) := by
    rw [hlin, hhom, hcomp]
    ring_nf
    simp [Complex.I_sq]
  have h3 : (‖Complex.I • f‖ : ℂ) ^ 2 = (‖f‖ : ℂ) ^ 2 := by
    simp [norm_smul]
  have h4 : (‖f‖ : ℂ) ^ 2 = -((‖f‖ : ℂ) ^ 2) := by
    calc (‖f‖ : ℂ) ^ 2 = (‖Complex.I • f‖ : ℂ) ^ 2 := h3.symm
      _ = s (Complex.I • f) (Complex.I • f) := h1.symm
      _ = -((‖f‖ : ℂ) ^ 2) := h2
  have h5 : (‖f‖ : ℝ) ^ 2 = 0 := by
    have htwo : (2 : ℂ) * ((‖f‖ : ℂ) ^ 2) = 0 := by linear_combination h4
    have hsq : (‖f‖ : ℂ) ^ 2 = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    exact_mod_cast hsq
  have hpos : (0 : ℝ) < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  linarith

end SemiInnerProductErratum

section GilesRiesz

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E] [UniformConvexSpace E] [IsUniformlySmooth E]

omit [CompleteSpace E] in
/-- Giles' Banach-space Riesz representation theorem (injectivity): on a uniformly convex,
uniformly smooth Banach space `E`, the canonical duality map `dualityMap 𝕜 : E → StrongDual 𝕜 E`
is injective. -/
theorem dualityMap_injective :
    Function.Injective (dualityMap (E := E) 𝕜) := by
  have : IsUniformlySmooth (StrongDual 𝕜 E) :=
    (isUniformlySmooth_strongDual_iff (𝕜 := 𝕜) (E := E)).mpr inferInstance
  intro x y hxy
  set φ : StrongDual 𝕜 E := dualityMap 𝕜 x
  have hnorm_inc : ∀ z : E, ‖inclusionInDoubleDual 𝕜 E z‖ = ‖z‖ := fun z ↦
    (inclusionInDoubleDualLi (E := E) 𝕜).norm_map z
  have hx_mem : inclusionInDoubleDual 𝕜 E x ∈ TauCeti.dualitySet 𝕜 φ := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨?_, ?_⟩
    · change φ x = (‖φ‖ : 𝕜) ^ 2
      rw [norm_dualityMap]
      exact dualityMap_apply_self x
    · rw [hnorm_inc, norm_dualityMap]
  have hy_mem : inclusionInDoubleDual 𝕜 E y ∈ TauCeti.dualitySet 𝕜 φ := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨?_, ?_⟩
    · change φ y = (‖φ‖ : 𝕜) ^ 2
      rw [hxy, norm_dualityMap]
      exact dualityMap_apply_self y
    · rw [hnorm_inc, hxy, norm_dualityMap]
  have heq : inclusionInDoubleDual 𝕜 E x = inclusionInDoubleDual 𝕜 E y :=
    ((dualitySet_subsingleton_iff 𝕜).mpr (IsSmoothNorm.dualitySet_subsingleton φ)) hx_mem hy_mem
  exact (inclusionInDoubleDualLi (E := E) 𝕜).injective heq

/-- Giles' Banach-space Riesz representation theorem (surjectivity): on a uniformly convex,
uniformly smooth Banach space `E`, every `φ : StrongDual 𝕜 E` is of the form `dualityMap 𝕜 x`. -/
theorem dualityMap_surjective :
    Function.Surjective (dualityMap (E := E) 𝕜) := by
  have : IsUniformlySmooth (StrongDual 𝕜 E) :=
    (isUniformlySmooth_strongDual_iff (𝕜 := 𝕜) (E := E)).mpr inferInstance
  intro φ
  obtain ⟨x, hx⟩ :=
    surjective_inclusionInDoubleDual_of_isUniformlySmooth (𝕜 := 𝕜) (E := E) (dualityMap 𝕜 φ)
  refine ⟨x, ?_⟩
  symm
  apply eq_dualityMap_of_mem_dualitySet
  rw [TauCeti.mem_dualitySet_iff]
  have hnorm : ‖x‖ = ‖φ‖ := by
    calc ‖x‖ = ‖inclusionInDoubleDual 𝕜 E x‖ :=
          ((inclusionInDoubleDualLi (E := E) 𝕜).norm_map x).symm
      _ = ‖dualityMap 𝕜 φ‖ := by rw [hx]
      _ = ‖φ‖ := norm_dualityMap φ
  refine ⟨?_, hnorm.symm⟩
  calc φ x = inclusionInDoubleDual 𝕜 E x φ := rfl
    _ = dualityMap 𝕜 φ φ := by rw [hx]
    _ = (‖φ‖ : 𝕜) ^ 2 := dualityMap_apply_self φ
    _ = (‖x‖ : 𝕜) ^ 2 := by rw [hnorm]

/-- Giles' Banach-space Riesz representation theorem (bijectivity): on a uniformly convex,
uniformly smooth Banach space `E`, the canonical duality map `dualityMap 𝕜 : E → StrongDual 𝕜 E`
is bijective (compare Section 1, `main.tex:149-152`, and Zhang–Zhang [5]). -/
theorem bijective_dualityMap :
    Function.Bijective (dualityMap (E := E) 𝕜) :=
  ⟨dualityMap_injective, dualityMap_surjective⟩

/-- Every continuous linear functional on a uniformly convex, uniformly smooth Banach space `E`
is uniquely represented by the unique compatible semi-inner product `smoothSemiInnerProduct 𝕜`. -/
theorem existsUnique_smoothSemiInnerProduct_rep (φ : StrongDual 𝕜 E) :
    ∃! y : E, ∀ x : E, φ x = smoothSemiInnerProduct 𝕜 x y := by
  obtain ⟨y, hy⟩ := dualityMap_surjective (𝕜 := 𝕜) φ
  refine ⟨y, fun x ↦ ?_, fun y' hy' ↦ ?_⟩
  · rw [smoothSemiInnerProduct_apply, hy]
  · apply dualityMap_injective (𝕜 := 𝕜)
    ext x
    rw [hy, ← smoothSemiInnerProduct_apply, ← hy' x]

end GilesRiesz

/-- Section 1 (`main.tex:153-156`): a Banach space `B` of `Λ`-valued functions on `X` is a
Banach space equipped with a linear embedding into `X → Λ` compatible with point evaluations,
i.e., `‖f‖ = 0 ↔ ∀ x : X, f x = 0` (equivalently injectivity of `coeLM`). -/
structure FunctionBanachSpace (𝕜 B X Λ : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B] where
  /-- Linear embedding of `B` into functions `X → Λ`. -/
  coeLM : B →ₗ[𝕜] (X → Λ)
  /-- Compatibility of the norm with point evaluations: `coeLM` is injective. -/
  coeLM_injective : Function.Injective coeLM

section FunctionBanachAPI

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X B Λ : Type*}
variable [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
variable [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]

/-- Evaluation of an element `f` of a `FunctionBanachSpace` at a point `x : X`. -/
def FunctionBanachSpace.evalAt (h : FunctionBanachSpace 𝕜 B X Λ) (f : B) (x : X) : Λ :=
  h.coeLM f x

theorem FunctionBanachSpace.evalAt_def (h : FunctionBanachSpace 𝕜 B X Λ) (f : B) (x : X) :
    h.evalAt f x = h.coeLM f x := by rfl

@[simp]
theorem FunctionBanachSpace.evalAt_zero (h : FunctionBanachSpace 𝕜 B X Λ) (x : X) :
    h.evalAt (0 : B) x = 0 := by
  simp [FunctionBanachSpace.evalAt_def]

@[simp]
theorem FunctionBanachSpace.evalAt_add (h : FunctionBanachSpace 𝕜 B X Λ) (f g : B) (x : X) :
    h.evalAt (f + g) x = h.evalAt f x + h.evalAt g x := by
  simp [FunctionBanachSpace.evalAt_def]

@[simp]
theorem FunctionBanachSpace.evalAt_smul (h : FunctionBanachSpace 𝕜 B X Λ) (c : 𝕜) (f : B)
    (x : X) :
    h.evalAt (c • f) x = c • h.evalAt f x := by
  simp [FunctionBanachSpace.evalAt_def]

/-- Equation (1.12) (`main.tex:155`): in a `FunctionBanachSpace`, `‖f‖ = 0 ↔ ∀ x, f x = 0`. -/
theorem FunctionBanachSpace.norm_eq_zero_iff_forall_evalAt_eq_zero
    (h : FunctionBanachSpace 𝕜 B X Λ) (f : B) :
    ‖f‖ = 0 ↔ ∀ x : X, h.evalAt f x = 0 := by
  rw [norm_eq_zero]
  constructor
  · rintro rfl x
    exact h.evalAt_zero x
  · intro hf
    apply h.coeLM_injective
    funext x
    simpa [FunctionBanachSpace.evalAt_def] using hf x

end FunctionBanachAPI

/-- Section 1 (`main.tex:157-161`): a `Λ`-valued reproducing kernel Banach space (RKBS) on `X`
is a uniform (uniformly convex and uniformly smooth) `FunctionBanachSpace` over a uniform
Banach space `Λ` in which every point evaluation `δ_x(f) = f(x)` is continuous. -/
structure RKBS (𝕜 B X Λ : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedSpace ℝ Λ] [IsScalarTower ℝ 𝕜 Λ]
    [CompleteSpace Λ] [UniformConvexSpace Λ] [IsUniformlySmooth Λ]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [UniformConvexSpace B] [IsUniformlySmooth B]
    extends FunctionBanachSpace 𝕜 B X Λ where
  /-- Continuity of the point evaluation `δ_x : B → Λ`, `f ↦ f(x)`. -/
  continuous_eval : ∀ x : X, Continuous (fun f : B ↦ toFunctionBanachSpace.evalAt f x)

/-- Definition 2.2 (`main.tex:171-177`): a `Λ`-valued relative reproducing kernel Banach space
(RRKBS) on `X` is a uniform (uniformly convex and uniformly smooth) `FunctionBanachSpace` over
a uniform Banach space `Λ` such that for all `x, y : X`, the difference evaluation
`ζ_{x,y}(f) := f(y) - f(x)` (eq. (2.3)) is continuous from `B` to `Λ`. -/
structure RRKBS (𝕜 B X Λ : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedSpace ℝ Λ] [IsScalarTower ℝ 𝕜 Λ]
    [CompleteSpace Λ] [UniformConvexSpace Λ] [IsUniformlySmooth Λ]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [UniformConvexSpace B] [IsUniformlySmooth B]
    extends FunctionBanachSpace 𝕜 B X Λ where
  /-- Continuity of the difference evaluation `ζ_{x,y}(f) = f(y) - f(x)`. -/
  continuous_diffEval :
    ∀ x y : X,
      Continuous (fun f : B ↦ toFunctionBanachSpace.evalAt f y - toFunctionBanachSpace.evalAt f x)

/-- Every `Λ`-valued RKBS is a `Λ`-valued RRKBS. -/
def RKBS.toRRKBS {𝕜 X B Λ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedSpace ℝ Λ] [IsScalarTower ℝ 𝕜 Λ]
    [CompleteSpace Λ] [UniformConvexSpace Λ] [IsUniformlySmooth Λ]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [UniformConvexSpace B] [IsUniformlySmooth B]
    (h : RKBS 𝕜 B X Λ) : RRKBS 𝕜 B X Λ where
  toFunctionBanachSpace := h.toFunctionBanachSpace
  continuous_diffEval x y := (h.continuous_eval y).sub (h.continuous_eval x)

@[simp]
theorem RKBS.toRRKBS_evalAt {𝕜 X B Λ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedSpace ℝ Λ] [IsScalarTower ℝ 𝕜 Λ]
    [CompleteSpace Λ] [UniformConvexSpace Λ] [IsUniformlySmooth Λ]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [UniformConvexSpace B] [IsUniformlySmooth B]
    (h : RKBS 𝕜 B X Λ) (f : B) (x : X) :
    h.toRRKBS.evalAt f x = h.evalAt f x := by rfl

section RRKBSProperties

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*}
variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ]
  [NormedSpace ℝ Λ] [IsScalarTower ℝ 𝕜 Λ]
  [CompleteSpace Λ] [UniformConvexSpace Λ] [IsUniformlySmooth Λ]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [CompleteSpace B] [UniformConvexSpace B] [IsUniformlySmooth B]

/-- The continuous linear difference-evaluation operator `ζ_{x,y} : B →L[𝕜] Λ` defined in
eq. (2.3) (`main.tex:174`) by `ζ_{x,y}(f) = f(y) - f(x)`. -/
noncomputable def RRKBS.diffEval (h : RRKBS 𝕜 B X Λ) (x y : X) : B →L[𝕜] Λ :=
  { toFun := fun f ↦ h.evalAt f y - h.evalAt f x
    map_add' := fun f g ↦ by simp [sub_add_sub_comm]
    map_smul' := fun c f ↦ by simp [smul_sub]
    cont := h.continuous_diffEval x y }

@[simp]
theorem RRKBS.diffEval_apply (h : RRKBS 𝕜 B X Λ) (x y : X) (f : B) :
    h.diffEval x y f = h.evalAt f y - h.evalAt f x := by rfl

/-- Cocycle additivity for the difference-evaluation operators `ζ_{x,y}` in any RRKBS:
`ζ_{x₁,x₂} + ζ_{x₂,x₃} = ζ_{x₁,x₃}`. -/
theorem rrkbs_diffEval_add (h : RRKBS 𝕜 B X Λ) (x₁ x₂ x₃ : X) :
    h.diffEval x₁ x₂ + h.diffEval x₂ x₃ = h.diffEval x₁ x₃ := by
  ext f
  simp only [add_apply, RRKBS.diffEval_apply]
  abel

/-- Uniqueness of the difference-evaluation family `ζ_{x,y}` of eq. (2.3) in EVERY
RRKBS (without requiring local compactness of `Λ`). This refutes the non-uniqueness assertion
of Theorem 2.4 (`main.tex:190-192`) under the literal eq. (2.3) reading and generalizes
Theorem 2.5 (`main.tex:196-198`). -/
theorem rrkbs_diffEval_unique (h : RRKBS 𝕜 B X Λ) {ζ₁ ζ₂ : X → X → (B →L[𝕜] Λ)}
    (h₁ : ∀ (x y : X) (f : B), ζ₁ x y f = h.evalAt f y - h.evalAt f x)
    (h₂ : ∀ (x y : X) (f : B), ζ₂ x y f = h.evalAt f y - h.evalAt f x) :
    ζ₁ = ζ₂ := by
  funext x y
  ext f
  rw [h₁ x y f, h₂ x y f]

/-- Semi-inner-product relative reproducing kernel on an RRKBS `h`: a family
`M : X → X → Λ → B` satisfying `[f(y) - f(x), v]_Λ = [f, M_{x,y}(v)]_B` for all
`x, y : X`, `v : Λ`, and `f : B`, using the unique compatible semi-inner products on the
uniform Banach spaces `Λ` and `B` (compare Section 1, `main.tex:127-152`, and Zhang–Zhang [5]). -/
def RRKBS.IsSemiInnerRelativeKernel (h : RRKBS 𝕜 B X Λ) (M : X → X → Λ → B) : Prop :=
  ∀ (x y : X) (v : Λ) (f : B),
    smoothSemiInnerProduct 𝕜 (h.evalAt f y - h.evalAt f x) v =
      smoothSemiInnerProduct 𝕜 f (M x y v)

theorem RRKBS.isSemiInnerRelativeKernel_def (h : RRKBS 𝕜 B X Λ) (M : X → X → Λ → B) :
    h.IsSemiInnerRelativeKernel M =
      (∀ (x y : X) (v : Λ) (f : B),
        smoothSemiInnerProduct 𝕜 (h.evalAt f y - h.evalAt f x) v =
          smoothSemiInnerProduct 𝕜 f (M x y v)) := by rfl

@[simp]
theorem RRKBS.isSemiInnerRelativeKernel_iff (h : RRKBS 𝕜 B X Λ) {M : X → X → Λ → B} :
    h.IsSemiInnerRelativeKernel M ↔
      ∀ (x y : X) (v : Λ) (f : B),
        smoothSemiInnerProduct 𝕜 (h.evalAt f y - h.evalAt f x) v =
          smoothSemiInnerProduct 𝕜 f (M x y v) := by rfl

/-- Characterization of `RRKBS.IsSemiInnerRelativeKernel` via the canonical duality map:
`M` is a semi-inner-product relative reproducing kernel iff
`dualityMap 𝕜 (M x y v) = (dualityMap 𝕜 v).comp (h.diffEval x y)` for all `x, y, v`. -/
theorem RRKBS.isSemiInnerRelativeKernel_iff_dualityMap (h : RRKBS 𝕜 B X Λ) {M : X → X → Λ → B} :
    h.IsSemiInnerRelativeKernel M ↔
      ∀ (x y : X) (v : Λ),
        dualityMap 𝕜 (M x y v) = (dualityMap 𝕜 v).comp (h.diffEval x y) := by
  constructor
  · intro hM x y v
    ext f
    have hf := hM x y v f
    simpa [smoothSemiInnerProduct_apply, RRKBS.diffEval_apply] using hf.symm
  · intro hM x y v f
    have hf := congrArg (fun φ : StrongDual 𝕜 B ↦ φ f) (hM x y v)
    simpa [smoothSemiInnerProduct_apply, RRKBS.diffEval_apply] using hf.symm

/-- Existence and uniqueness of the semi-inner-product relative reproducing kernel `M` in EVERY
RRKBS (via Giles' bijectivity of `dualityMap` on uniformly convex, uniformly smooth Banach
spaces, without requiring local compactness of `Λ`).

This refutes the non-uniqueness assertion of Theorem 2.4 (`main.tex:190-192`) under the
semi-inner-product reproducing kernel reading, and generalizes Theorem 2.5 (`main.tex:196-198`). -/
theorem rrkbs_existsUnique_semiInnerRelativeKernel (h : RRKBS 𝕜 B X Λ) :
    ∃! M : X → X → Λ → B, h.IsSemiInnerRelativeKernel M := by
  have hex : ∀ (x y : X) (v : Λ),
      ∃ u : B, dualityMap 𝕜 u = (dualityMap 𝕜 v).comp (h.diffEval x y) := by
    intro x y v
    exact dualityMap_surjective (𝕜 := 𝕜) (E := B)
      ((dualityMap 𝕜 v).comp (h.diffEval x y))
  refine ⟨fun x y v ↦ (hex x y v).choose, ?_, ?_⟩
  · dsimp only
    rw [h.isSemiInnerRelativeKernel_iff_dualityMap]
    intro x y v
    exact (hex x y v).choose_spec
  · intro M hM
    rw [h.isSemiInnerRelativeKernel_iff_dualityMap] at hM
    funext x y v
    exact dualityMap_injective (𝕜 := 𝕜) ((hM x y v).trans (hex x y v).choose_spec.symm)

/-- Theorem 2.5 (`main.tex:196-201`), semi-inner-product relative reproducing kernel reading
(generalized to arbitrary uniform Banach spaces `Λ`, without needing local compactness):
the semi-inner-product relative reproducing kernel in any RRKBS is unique. -/
theorem rrkbs_semiInnerRelativeKernel_unique (h : RRKBS 𝕜 B X Λ) {M₁ M₂ : X → X → Λ → B}
    (h₁ : h.IsSemiInnerRelativeKernel M₁) (h₂ : h.IsSemiInnerRelativeKernel M₂) :
    M₁ = M₂ := by
  obtain ⟨M, _, huniq⟩ := rrkbs_existsUnique_semiInnerRelativeKernel h
  rw [huniq M₁ h₁, huniq M₂ h₂]

/-- Sharp Banach-space cocycle law: while `M_{x₁,x₂}(v) + M_{x₂,x₃}(v) = M_{x₁,x₃}(v)` fails in
general non-Hilbert RRKBS (see `Counterexample.lean`), the duality-mapped functionals ALWAYS
satisfy cocycle additivity in `StrongDual 𝕜 B`:
`I_B(M_{x₁,x₂}(v)) + I_B(M_{x₂,x₃}(v)) = I_B(M_{x₁,x₃}(v))`. -/
theorem rrkbs_dualityMap_semiInnerRelativeKernel_add (h : RRKBS 𝕜 B X Λ) {M : X → X → Λ → B}
    (hM : h.IsSemiInnerRelativeKernel M) (x₁ x₂ x₃ : X) (v : Λ) :
    dualityMap 𝕜 (M x₁ x₂ v) + dualityMap 𝕜 (M x₂ x₃ v) = dualityMap 𝕜 (M x₁ x₃ v) := by
  rw [h.isSemiInnerRelativeKernel_iff_dualityMap] at hM
  rw [hM x₁ x₂ v, hM x₂ x₃ v, hM x₁ x₃ v, ← ContinuousLinearMap.comp_add, rrkbs_diffEval_add]

end RRKBSProperties

section HilbertCompatibility

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] [IsSmoothNorm V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] [IsSmoothNorm H]
variable [RKHS 𝕜 H X V]

/-- Compatibility with Definition 2.1: on any vector-valued RKHS `H`, a family
`M : X → X → (V →L[𝕜] H)` satisfies Definition 2.1 (`IsRelativeReproducingKernel`) if and only
if `(fun x y v ↦ M x y v)` satisfies the semi-inner-product condition using
`smoothSemiInnerProduct 𝕜`. -/
theorem isRelativeReproducingKernel_iff_smoothSemiInnerProduct
    (M : X → X → (V →L[𝕜] H)) :
    IsRelativeReproducingKernel H M ↔
      ∀ (x y : X) (v : V) (f : H),
        smoothSemiInnerProduct 𝕜 (f y - f x) v = smoothSemiInnerProduct 𝕜 f (M x y v) := by
  constructor
  · intro hM x y v f
    rw [smoothSemiInnerProduct_eq_inner, smoothSemiInnerProduct_eq_inner]
    exact (hM.inner_left x y v f).symm
  · intro h
    rw [isRelativeReproducingKernel_iff]
    intro x y f
    apply ext_inner_left 𝕜
    intro v
    have hv := h x y v f
    rw [smoothSemiInnerProduct_eq_inner, smoothSemiInnerProduct_eq_inner] at hv
    rw [hv, adjoint_inner_right]

end HilbertCompatibility

end Papers.arxiv_1601_01292
