module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Vladimir Lysikov,
"On degeneration of tensors and algebras", arXiv:1606.04253 (arXiv:1606.04253v1),
https://arxiv.org/abs/1606.04253 (MFCS 2016, LIPIcs vol. 58, pp. 19:1–19:11, 2016,
DOI: 10.4230/LIPIcs.MFCS.2016.19). Copyright © 2016 Markus Bläser and Vladimir Lysikov,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_1606_04253.CurveSelection
public import Papers.arxiv_1606_04253.TensorBasics

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Degeneration of Tensors and Algebras

Formalizes Strassen's theory of tensor degeneration, orbit-closure and `RatFunc k`
characterizations, approximate polyadic decompositions, base-extended duals and bilinear maps over
`RatFunc k`, algebraic degeneration, smoothable algebras, and curve specialization from Bläser and
Lysikov (`arXiv:1606.04253v1`).

## Main declarations

* `IsDegeneration`, `TensorGLGroup`, `glActTensor3`,
  `isDegeneration_iff_exists_isEquivalent_mem_orbitClosure`: tensor degeneration and orbit closure.
* `epsTensor3Equiv`, `toEpsTensor3`, `HasTensorLimitAtZero`, `IsDegenerationOp`,
  `isDegeneration_iff_exists_isDegenerationOp`, `isDegeneration_iff_exists_epsRestriction`,
  `borderRank_le_iff_exists_approxPolyadicDecomp`: `RatFunc k` characterizations of `⊴`.
* `epsDualEquiv`, `epsTranspose`, `bilinEps`, `isDegenerationOp_bilinEquivTensor_iff`:
  duals, transposes, and bilinear maps over `RatFunc k`.
* `conjBilin`, `IsNonAssocIso`, `IsAlgDegeneration`, `IsAssocBilin`, `IsCommBilin`,
  `IsSmoothableBilin`, `IsSmoothableAlgebra`, `isAlgDegeneration_of_exists_epsEquiv`,
  `isAlgDegeneration_of_exists_epsLinearEquiv`,
  `isAlgDegeneration_of_isDegenerationOp_epsTranspose_symm`: algebraic degeneration (`§2.3`).

## Source correspondence

* Section 2.2 (lines 126–163, Lemmas 2.1 and 2.2) and Section 2.3 (lines 165–211, Definition 2.3
  and Lemma 2.4) of `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`).
-/

public section
open scoped TensorProduct
namespace Papers.arxiv_1606_04253

/-! ### Section 1: Tensor degeneration and border rank -/
section TensorDegeneration
variable {k V₁ V₂ V₃ V₁' V₂' V₃' V₁'' V₂'' V₃'' W₁ W₂ W₃ : Type*} [Field k]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃] [Module k V₁] [Module k V₂] [Module k V₃]
  [AddCommGroup V₁'] [AddCommGroup V₂'] [AddCommGroup V₃'] [Module k V₁'] [Module k V₂']
  [Module k V₃'] [AddCommGroup V₁''] [AddCommGroup V₂''] [AddCommGroup V₃''] [Module k V₁'']
  [Module k V₂''] [Module k V₃''] [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W₃]
  [Module k W₁] [Module k W₂] [Module k W₃]

/-- Tensor `T'` is a degeneration of `T` (`T' ⊴ T`) if `T'` lies in the Zariski closure of
`{t | IsRestriction t T}`. -/
def IsDegeneration (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃) : Prop :=
  T' ∈ vecZariskiClosure k {t : Tensor3 k V₁' V₂' V₃' | IsRestriction t T}
theorem isDegeneration_def (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃) :
    IsDegeneration T' T ↔ T' ∈ vecZariskiClosure k {t | IsRestriction t T} := Iff.rfl
theorem isDegeneration_iff {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    IsDegeneration T' T ↔ T' ∈ vecZariskiClosure k {t | IsRestriction t T} := Iff.rfl
theorem IsRestriction.isDegeneration {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (h : IsRestriction T' T) : IsDegeneration T' T := subset_vecZariskiClosure _ h
theorem IsDegeneration.refl (T : Tensor3 k V₁ V₂ V₃) : IsDegeneration T T :=
  (IsRestriction.refl T).isDegeneration
theorem IsDegeneration.trans {T'' : Tensor3 k V₁'' V₂'' V₃''} {T' : Tensor3 k V₁' V₂' V₃'}
    {T : Tensor3 k V₁ V₂ V₃} (h₁ : IsDegeneration T'' T') (h₂ : IsDegeneration T' T) :
    IsDegeneration T'' T := by
  rw [isDegeneration_iff] at h₁ h₂ ⊢
  have hsub : {t'' : Tensor3 k V₁'' V₂'' V₃'' | IsRestriction t'' T'} ⊆
      vecZariskiClosure k {t'' : Tensor3 k V₁'' V₂'' V₃'' | IsRestriction t'' T} := fun _ ht'' ↦ by
    rcases isRestriction_iff.1 ht'' with ⟨G₁, G₂, G₃, rfl⟩
    refine vecZariskiClosure_mono ?_
      (image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap (mapTensor3 G₁ G₂ G₃) _
        ⟨T', h₂, rfl⟩)
    rintro _ ⟨t', ht', rfl⟩; exact (isRestriction_iff.2 ⟨G₁, G₂, G₃, rfl⟩).trans ht'
  have hmem := vecZariskiClosure_mono hsub h₁; rwa [vecZariskiClosure_idem] at hmem
theorem IsEquivalent.isDegeneration_left {T₁' : Tensor3 k V₁'' V₂'' V₃''}
    {T₂' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} (h : IsEquivalent T₁' T₂')
    (hd : IsDegeneration T₂' T) : IsDegeneration T₁' T :=
  ((isEquivalent_def _ _).1 h).1.isDegeneration.trans hd
theorem IsEquivalent.isDegeneration_right {T' : Tensor3 k V₁' V₂' V₃'}
    {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k W₁ W₂ W₃} (h : IsEquivalent T₁ T₂)
    (hd : IsDegeneration T' T₁) : IsDegeneration T' T₂ :=
  hd.trans ((isEquivalent_def _ _).1 h).1.isDegeneration

theorem IsDegeneration.finrank_range_flatten₁_le [FiniteDimensional k V₁] [FiniteDimensional k V₁']
    [FiniteDimensional k V₂'] [FiniteDimensional k V₃'] {T' : Tensor3 k V₁' V₂' V₃'}
    {T : Tensor3 k V₁ V₂ V₃} (h : IsDegeneration T' T) :
    Module.finrank k (LinearMap.range (flatten₁ T')) ≤ Module.finrank k V₁ := by
  refine (vecZariskiClosure_isClosed_preimage_linearMap flatten₁
    (vecZariskiClosure_isClosed_finrank_range_le (Module.finrank k V₁))).closure_le_iff.2
    (fun _ ht ↦ ?_) (isDegeneration_iff.1 h)
  rcases isRestriction_iff.1 ht with ⟨F₁, F₂, F₃, rfl⟩
  change Module.finrank k (LinearMap.range (flatten₁ (mapTensor3 F₁ F₂ F₃ T))) ≤ _
  rw [show flatten₁ (mapTensor3 F₁ F₂ F₃ T) =
    (TensorProduct.map F₂ F₃ ∘ₗ flatten₁ T) ∘ₗ Module.Dual.transpose F₁ from
    LinearMap.ext (flatten₁_mapTensor3 F₁ F₂ F₃ T), LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq)
theorem IsDegeneration.finrank_range_flatten₂_le [FiniteDimensional k V₂] [FiniteDimensional k V₁']
    [FiniteDimensional k V₂'] [FiniteDimensional k V₃'] {T' : Tensor3 k V₁' V₂' V₃'}
    {T : Tensor3 k V₁ V₂ V₃} (h : IsDegeneration T' T) :
    Module.finrank k (LinearMap.range (flatten₂ T')) ≤ Module.finrank k V₂ := by
  refine (vecZariskiClosure_isClosed_preimage_linearMap flatten₂
    (vecZariskiClosure_isClosed_finrank_range_le (Module.finrank k V₂))).closure_le_iff.2
    (fun _ ht ↦ ?_) (isDegeneration_iff.1 h)
  rcases isRestriction_iff.1 ht with ⟨F₁, F₂, F₃, rfl⟩
  change Module.finrank k (LinearMap.range (flatten₂ (mapTensor3 F₁ F₂ F₃ T))) ≤ _
  rw [show flatten₂ (mapTensor3 F₁ F₂ F₃ T) =
    (TensorProduct.map F₁ F₃ ∘ₗ flatten₂ T) ∘ₗ Module.Dual.transpose F₂ from
    LinearMap.ext (flatten₂_mapTensor3 F₁ F₂ F₃ T), LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq)
theorem IsDegeneration.finrank_range_flatten₃_le [FiniteDimensional k V₃] [FiniteDimensional k V₁']
    [FiniteDimensional k V₂'] [FiniteDimensional k V₃'] {T' : Tensor3 k V₁' V₂' V₃'}
    {T : Tensor3 k V₁ V₂ V₃} (h : IsDegeneration T' T) :
    Module.finrank k (LinearMap.range (flatten₃ T')) ≤ Module.finrank k V₃ := by
  refine (vecZariskiClosure_isClosed_preimage_linearMap flatten₃
    (vecZariskiClosure_isClosed_finrank_range_le (Module.finrank k V₃))).closure_le_iff.2
    (fun _ ht ↦ ?_) (isDegeneration_iff.1 h)
  rcases isRestriction_iff.1 ht with ⟨F₁, F₂, F₃, rfl⟩
  change Module.finrank k (LinearMap.range (flatten₃ (mapTensor3 F₁ F₂ F₃ T))) ≤ _
  rw [show flatten₃ (mapTensor3 F₁ F₂ F₃ T) =
    (TensorProduct.map F₁ F₂ ∘ₗ flatten₃ T) ∘ₗ Module.Dual.transpose F₃ from
    LinearMap.ext (flatten₃_mapTensor3 F₁ F₂ F₃ T), LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq)
theorem IsDegeneration.borderRank_le {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (h : IsDegeneration T' T) : borderRank T' ≤ borderRank T := by
  rw [borderRank_le_iff]
  have hmem := vecZariskiClosure_mono (S := {t : Tensor3 k V₁' V₂' V₃' | IsRestriction t T})
    (T := vecZariskiClosure k (rankAtMostSet k V₁' V₂' V₃' (borderRank T)))
    (fun _ ht ↦ borderRank_le_iff.1 ht.borderRank_le) h
  rwa [vecZariskiClosure_idem (k := k)] at hmem
theorem borderRank_le_iff_isDegeneration_diagTensor {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    borderRank T ≤ r ↔ IsDegeneration T (diagTensor k r) := by
  have h : rankAtMostSet k V₁ V₂ V₃ r = {t | IsRestriction t (diagTensor k r)} := by
    ext t; simp [tensorRank_le_iff_isRestriction_diagTensor]
  rw [borderRank_le_iff, isDegeneration_iff, h]
theorem borderRank_le_iff_isDegeneration_piAlgTensor {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    borderRank T ≤ r ↔ IsDegeneration T (piAlgTensor k r) := by
  have h : rankAtMostSet k V₁ V₂ V₃ r = {t | IsRestriction t (piAlgTensor k r)} := by
    ext t; simp [tensorRank_le_iff_isRestriction_piAlgTensor]
  rw [borderRank_le_iff, isDegeneration_iff, h]
end TensorDegeneration

/-! ### Section 2: `GL(V₁) × GL(V₂) × GL(V₃)` action and Strassen's orbit-closure lemma -/

/-- The product group `GL(V₁) × GL(V₂) × GL(V₃)` acting on `Tensor3 k V₁ V₂ V₃`. -/
abbrev TensorGLGroup (k : Type*) [CommRing k] (V₁ V₂ V₃ : Type*) [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup V₃] [Module k V₁] [Module k V₂] [Module k V₃] : Type _ :=
  (V₁ ≃ₗ[k] V₁) × (V₂ ≃ₗ[k] V₂) × (V₃ ≃ₗ[k] V₃)

section TensorGLAction
variable {k V₁ V₂ V₃ : Type*} [CommRing k] [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module k V₁] [Module k V₂] [Module k V₃]

/-- Standard action `(g₁, g₂, g₃) · T = (g₁ ⊗ g₂ ⊗ g₃) T` of `TensorGLGroup` on `Tensor3`. -/
def glActTensor3 (g : TensorGLGroup k V₁ V₂ V₃) (T : Tensor3 k V₁ V₂ V₃) : Tensor3 k V₁ V₂ V₃ :=
  equivTensor3 g.1 g.2.1 g.2.2 T
theorem glActTensor3_def (g : TensorGLGroup k V₁ V₂ V₃) (T : Tensor3 k V₁ V₂ V₃) :
    glActTensor3 g T = equivTensor3 g.1 g.2.1 g.2.2 T := by rfl
@[simp] theorem glActTensor3_pureTensor3 (g : TensorGLGroup k V₁ V₂ V₃) (v₁ : V₁) (v₂ : V₂)
    (v₃ : V₃) :
    glActTensor3 g (pureTensor3 v₁ v₂ v₃) = pureTensor3 (g.1 v₁) (g.2.1 v₂) (g.2.2 v₃) := by
  simp [glActTensor3_def]
@[simp] theorem glActTensor3_one (T : Tensor3 k V₁ V₂ V₃) :
    glActTensor3 (1 : TensorGLGroup k V₁ V₂ V₃) T = T := by
  change equivTensor3 (1 : V₁ ≃ₗ[k] V₁) (1 : V₂ ≃ₗ[k] V₂) (1 : V₃ ≃ₗ[k] V₃) T = T
  simp [LinearEquiv.one_eq_refl]
theorem glActTensor3_mul (g h : TensorGLGroup k V₁ V₂ V₃) (T : Tensor3 k V₁ V₂ V₃) :
    glActTensor3 (g * h) T = glActTensor3 g (glActTensor3 h T) := by
  change equivTensor3 (g.1 * h.1) (g.2.1 * h.2.1) (g.2.2 * h.2.2) T =
    equivTensor3 g.1 g.2.1 g.2.2 (equivTensor3 h.1 h.2.1 h.2.2 T)
  rw [LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans,
    ← LinearEquiv.trans_apply, equivTensor3_trans]

/-- Multiplicative group action of `TensorGLGroup k V₁ V₂ V₃` on `Tensor3 k V₁ V₂ V₃`. -/
scoped instance instMulActionTensorGLGroup :
    MulAction (TensorGLGroup k V₁ V₂ V₃) (Tensor3 k V₁ V₂ V₃) where
  smul := glActTensor3; one_smul := glActTensor3_one; mul_smul := glActTensor3_mul
@[simp] theorem smul_tensorGLGroup_eq_glActTensor3 (g : TensorGLGroup k V₁ V₂ V₃)
    (T : Tensor3 k V₁ V₂ V₃) : g • T = glActTensor3 g T := by rfl
end TensorGLAction

section OrbitClosure
variable {k V₁ V₂ V₃ V₁' V₂' V₃' : Type*} [Field k]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃] [Module k V₁] [Module k V₂] [Module k V₃]
  [AddCommGroup V₁'] [AddCommGroup V₂'] [AddCommGroup V₃'] [Module k V₁'] [Module k V₂']
  [Module k V₃']

theorem exists_glActTensor3_eq_iff_isEquivalent [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    [FiniteDimensional k V₃] {T T' : Tensor3 k V₁ V₂ V₃} :
    (∃ g : TensorGLGroup k V₁ V₂ V₃, glActTensor3 g T = T') ↔ IsEquivalent T' T := by
  rw [isEquivalent_iff_exists_equivTensor3 rfl rfl rfl]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, g.2.1, g.2.2, hg.symm⟩,
    fun ⟨F₁, F₂, F₃, hF⟩ ↦ ⟨(F₁, F₂, F₃), hF.symm⟩⟩
private def packMat3 {I₁ I₂ I₃ J₁ J₂ J₃ R : Type*} (M₁ : Matrix J₁ I₁ R) (M₂ : Matrix J₂ I₂ R)
    (M₃ : Matrix J₃ I₃ R) : (J₁ × I₁) ⊕ (J₂ × I₂) ⊕ (J₃ × I₃) → R :=
  Sum.elim (Function.uncurry M₁) (Sum.elim (Function.uncurry M₂) (Function.uncurry M₃))
private lemma of_packMat3_inl {I₁ I₂ I₃ J₁ J₂ J₃ R : Type*} (M₁ : Matrix J₁ I₁ R)
    (M₂ : Matrix J₂ I₂ R) (M₃ : Matrix J₃ I₃ R) :
    Matrix.of (fun j₁ i₁ ↦ packMat3 M₁ M₂ M₃ (Sum.inl (j₁, i₁))) = M₁ := by ext; rfl
private lemma of_packMat3_inr_inl {I₁ I₂ I₃ J₁ J₂ J₃ R : Type*} (M₁ : Matrix J₁ I₁ R)
    (M₂ : Matrix J₂ I₂ R) (M₃ : Matrix J₃ I₃ R) :
    Matrix.of (fun j₂ i₂ ↦ packMat3 M₁ M₂ M₃ (Sum.inr (Sum.inl (j₂, i₂)))) = M₂ := by ext; rfl
private lemma of_packMat3_inr_inr {I₁ I₂ I₃ J₁ J₂ J₃ R : Type*} (M₁ : Matrix J₁ I₁ R)
    (M₂ : Matrix J₂ I₂ R) (M₃ : Matrix J₃ I₃ R) :
    Matrix.of (fun j₃ i₃ ↦ packMat3 M₁ M₂ M₃ (Sum.inr (Sum.inr (j₃, i₃)))) = M₃ := by ext; rfl
private noncomputable def restrictionPoly {I₁ I₂ I₃ J₁ J₂ J₃ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype I₃] (b₁ : Module.Basis I₁ k V₁)
    (b₂ : Module.Basis I₂ k V₂) (b₃ : Module.Basis I₃ k V₃) (T : Tensor3 k V₁ V₂ V₃)
    (n : (J₁ × J₂) × J₃) : MvPolynomial ((J₁ × I₁) ⊕ (J₂ × I₂) ⊕ (J₃ × I₃)) k :=
  ∑ i : (I₁ × I₂) × I₃, MvPolynomial.C (((b₁.tensorProduct b₂).tensorProduct b₃).repr T i) *
    MvPolynomial.X (Sum.inl (n.1.1, i.1.1)) *
    MvPolynomial.X (Sum.inr (Sum.inl (n.1.2, i.1.2))) *
    MvPolynomial.X (Sum.inr (Sum.inr (n.2, i.2)))
private lemma restrictionPoly_aeval_field {I₁ I₂ I₃ J₁ J₂ J₃ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype I₃] [Finite J₁] [Finite J₂] [Finite J₃]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
    (b₁ : Module.Basis I₁ k V₁) (b₂ : Module.Basis I₂ k V₂) (b₃ : Module.Basis I₃ k V₃)
    (b₁' : Module.Basis J₁ k V₁') (b₂' : Module.Basis J₂ k V₂') (b₃' : Module.Basis J₃ k V₃')
    (T : Tensor3 k V₁ V₂ V₃) (x : (J₁ × I₁) ⊕ (J₂ × I₂) ⊕ (J₃ × I₃) → k) (n : (J₁ × J₂) × J₃) :
    MvPolynomial.aeval x (restrictionPoly b₁ b₂ b₃ T n) =
      ((b₁'.tensorProduct b₂').tensorProduct b₃').repr
        (mapTensor3 (Matrix.toLin b₁ b₁' (Matrix.of fun j₁ i₁ ↦ x (Sum.inl (j₁, i₁))))
          (Matrix.toLin b₂ b₂' (Matrix.of fun j₂ i₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂)))))
          (Matrix.toLin b₃ b₃' (Matrix.of fun j₃ i₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃))))) T) n := by
  classical
  cases nonempty_fintype J₁; cases nonempty_fintype J₂; cases nonempty_fintype J₃
  let bT := (b₁.tensorProduct b₂).tensorProduct b₃
  let bT' := (b₁'.tensorProduct b₂').tensorProduct b₃'
  let F₁ := Matrix.toLin b₁ b₁' (Matrix.of fun j₁ i₁ ↦ x (Sum.inl (j₁, i₁)))
  let F₂ := Matrix.toLin b₂ b₂' (Matrix.of fun j₂ i₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂))))
  let F₃ := Matrix.toLin b₃ b₃' (Matrix.of fun j₃ i₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃))))
  change MvPolynomial.aeval x (restrictionPoly b₁ b₂ b₃ T n) = bT'.coord n (mapTensor3 F₁ F₂ F₃ T)
  have hT : T = ∑ i : (I₁ × I₂) × I₃, bT.repr T i • pureTensor3 (b₁ i.1.1) (b₂ i.1.2) (b₃ i.2) := by
    conv_lhs => rw [← bT.sum_repr T]
    exact Finset.sum_congr rfl fun ⟨⟨_, _⟩, _⟩ _ ↦ by simp [bT, pureTensor3_def]
  conv_rhs => rw [hT]
  simp only [restrictionPoly, map_sum, map_smul, mapTensor3_pureTensor3, Module.Basis.coord_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases n with ⟨⟨j₁, j₂⟩, j₃⟩
  have h₁ : b₁'.repr (F₁ (b₁ i.1.1)) j₁ = x (Sum.inl (j₁, i.1.1)) := by
    simp [F₁, Finsupp.single_apply]
  have h₂ : b₂'.repr (F₂ (b₂ i.1.2)) j₂ = x (Sum.inr (Sum.inl (j₂, i.1.2))) := by
    simp [F₂, Finsupp.single_apply]
  have h₃ : b₃'.repr (F₃ (b₃ i.2)) j₃ = x (Sum.inr (Sum.inr (j₃, i.2))) := by
    simp [F₃, Finsupp.single_apply]
  simp only [bT, bT', pureTensor3_def, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    h₁, h₂, h₃, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    MvPolynomial.aeval_X]; ring
private lemma zariskiClosure_aeval_ne_zero_eq_univ {M : Type*} [Infinite k]
    {D : MvPolynomial M k} (hD : D ≠ 0) :
    MvPolynomial.zariskiClosure k {x : M → k | MvPolynomial.aeval x D ≠ 0} = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ MvPolynomial.mem_zariskiClosure_iff.2 fun P hP ↦ ?_
  have hvan : P * D ∈ MvPolynomial.vanishingIdeal k
      (Set.univ.pi fun _ : M ↦ (Set.univ : Set k)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro y _; rw [map_mul]
    by_cases hy : MvPolynomial.aeval y D = 0 <;> [simp [hy]; simp [hP y hy]]
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ), Ideal.mem_bot] at hvan
  exact (mul_eq_zero.1 hvan).resolve_right hD ▸ map_zero _
private noncomputable def matEquivOfDetNeZero {U I : Type*} [AddCommGroup U] [Module k U]
    [Fintype I] [DecidableEq I] (b : Module.Basis I k U) (A : Matrix I I k) (hA : A.det ≠ 0) :
    U ≃ₗ[k] U :=
  LinearEquiv.ofLinearMap (Matrix.toLin b b A) (Matrix.toLin b b A⁻¹)
    (by rw [← Matrix.toLin_mul b b b, Matrix.mul_nonsing_inv A hA.isUnit, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul b b b, Matrix.nonsing_inv_mul A hA.isUnit, Matrix.toLin_one])
private lemma endRange_subset_vecZariskiClosure_glOrbit [Infinite k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    (T : Tensor3 k V₁ V₂ V₃) :
    Set.range (fun F : (V₁ →ₗ[k] V₁) × (V₂ →ₗ[k] V₂) × (V₃ →ₗ[k] V₃) ↦
      mapTensor3 F.1 F.2.1 F.2.2 T) ⊆
      vecZariskiClosure k (Set.range fun g : TensorGLGroup k V₁ V₂ V₃ ↦ glActTensor3 g T) := by
  classical
  let b₁ := Module.finBasis k V₁; let b₂ := Module.finBasis k V₂; let b₃ := Module.finBasis k V₃
  let I₁ := Fin (Module.finrank k V₁); let I₂ := Fin (Module.finrank k V₂)
  let I₃ := Fin (Module.finrank k V₃); let bT := (b₁.tensorProduct b₂).tensorProduct b₃
  let M := (I₁ × I₁) ⊕ (I₂ × I₂) ⊕ (I₃ × I₃)
  let P := restrictionPoly b₁ b₂ b₃ T (J₁ := I₁) (J₂ := I₂) (J₃ := I₃)
  let D : MvPolynomial M k :=
    MvPolynomial.rename Sum.inl (Matrix.mvPolynomialX I₁ I₁ k).det *
      MvPolynomial.rename (Sum.inr ∘ Sum.inl) (Matrix.mvPolynomialX I₂ I₂ k).det *
      MvPolynomial.rename (Sum.inr ∘ Sum.inr) (Matrix.mvPolynomialX I₃ I₃ k).det
  have hD_eval (x : M → k) : MvPolynomial.aeval x D =
      (Matrix.of fun j₁ i₁ : I₁ ↦ x (Sum.inl (j₁, i₁))).det *
        (Matrix.of fun j₂ i₂ : I₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂)))).det *
        (Matrix.of fun j₃ i₃ : I₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃)))).det := by
    simp only [D, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval,
      Matrix.eval_det_mvPolynomialX]; rfl
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h1 := hD_eval (packMat3 (1 : Matrix I₁ I₁ k) (1 : Matrix I₂ I₂ k) (1 : Matrix I₃ I₃ k))
    rw [h0, map_zero, of_packMat3_inl, of_packMat3_inr_inl, of_packMat3_inr_inr, Matrix.det_one,
      Matrix.det_one, Matrix.det_one, mul_one, mul_one] at h1; exact zero_ne_one h1
  let U : Set (M → k) := {x | MvPolynomial.aeval x D ≠ 0}
  rintro _ ⟨⟨F₁, F₂, F₃⟩, rfl⟩; rw [mem_vecZariskiClosure_iff_linearEquiv bT.equivFun]
  let xF := packMat3 (LinearMap.toMatrix b₁ b₁ F₁) (LinearMap.toMatrix b₂ b₂ F₂)
    (LinearMap.toMatrix b₃ b₃ F₃)
  have hxF_eq : bT.equivFun (mapTensor3 F₁ F₂ F₃ T) = fun n ↦ MvPolynomial.aeval xF (P n) := by
    ext n; rw [Module.Basis.equivFun_apply, restrictionPoly_aeval_field b₁ b₂ b₃ b₁ b₂ b₃ T xF n,
      of_packMat3_inl, of_packMat3_inr_inl, of_packMat3_inr_inr, Matrix.toLin_toMatrix,
      Matrix.toLin_toMatrix, Matrix.toLin_toMatrix]
  rw [hxF_eq]
  have hxF_mem : (fun n ↦ MvPolynomial.aeval xF (P n)) ∈
      (fun (x : M → k) n ↦ MvPolynomial.aeval x (P n)) '' MvPolynomial.zariskiClosure k U := by
    rw [zariskiClosure_aeval_ne_zero_eq_univ hD_ne]; exact ⟨xF, trivial, rfl⟩
  refine (MvPolynomial.zariskiClosure k).monotone ?_
    (MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P U hxF_mem)
  rintro _ ⟨x, hxU, rfl⟩
  have hdet : (Matrix.of fun j₁ i₁ : I₁ ↦ x (Sum.inl (j₁, i₁))).det *
      (Matrix.of fun j₂ i₂ : I₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂)))).det *
      (Matrix.of fun j₃ i₃ : I₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃)))).det ≠ 0 := hD_eval x ▸ hxU
  let g₁ := matEquivOfDetNeZero b₁ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hdet))
  let g₂ := matEquivOfDetNeZero b₂ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hdet))
  let g₃ := matEquivOfDetNeZero b₃ _ (right_ne_zero_of_mul hdet)
  refine ⟨glActTensor3 (g₁, g₂, g₃) T, ⟨(g₁, g₂, g₃), rfl⟩, ?_⟩
  ext n; dsimp only [P]; rw [Module.Basis.equivFun_apply, glActTensor3_def, equivTensor3_apply,
    restrictionPoly_aeval_field b₁ b₂ b₃ b₁ b₂ b₃ T x n]; rfl
private lemma exists_coannihilator_split {U' U W : Type*}
    [AddCommGroup U'] [Module k U'] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    [FiniteDimensional k U'] [FiniteDimensional k U] (f : Module.Dual k U' →ₗ[k] W)
    (hrk : Module.finrank k (LinearMap.range f) ≤ Module.finrank k U) :
    ∃ (A : U' →ₗ[k] U) (B : U →ₗ[k] U'),
      B ∘ₗ (A ∘ₗ (LinearMap.ker f).dualCoannihilator.subtype) =
        (LinearMap.ker f).dualCoannihilator.subtype := by
  classical
  set S := (LinearMap.ker f).dualCoannihilator; obtain ⟨C, hC⟩ := S.exists_isCompl
  have hle : Module.finrank k S ≤ Module.finrank k U := by
    have a := Submodule.finrank_quotient_add_finrank S
    rw [(Subspace.quotEquivAnnihilator S).finrank_eq,
      Subspace.dualCoannihilator_dualAnnihilator_eq] at a
    have b := LinearMap.finrank_range_add_finrank_ker f; rw [Subspace.dual_finrank_eq] at b; omega
  let bS := Module.finBasis k S; let bU := Module.finBasis k U
  let J : S →ₗ[k] U := bS.constr k fun i ↦ bU (Fin.castLE hle i)
  let Q : U →ₗ[k] S := bU.constr k fun j ↦
    if h : j.1 < Module.finrank k S then bS ⟨j.1, h⟩ else 0
  have hQJ : Q ∘ₗ J = LinearMap.id := bS.ext fun i ↦ by
    simp only [J, Q, LinearMap.comp_apply, Module.Basis.constr_basis, Fin.val_castLE, i.isLt,
      ↓reduceDIte, Fin.eta, LinearMap.id_apply]
  refine ⟨J ∘ₗ S.projectionOnto C hC, S.subtype ∘ₗ Q, LinearMap.ext fun u ↦ ?_⟩
  change S.subtype (Q (J (S.projectionOnto C hC u))) = S.subtype u
  rw [Submodule.projectionOnto_apply_of_mem_left hC u.2]
  exact congrArg S.subtype (LinearMap.congr_fun hQJ u)

/-- **Strassen's Orbit-Closure Characterization**: over an infinite field `k` and
finite-dimensional spaces, `T' ⊴ T` iff `T'` is equivalent to a tensor `S` in the Zariski closure
of the `TensorGLGroup` orbit of `T`. -/
theorem isDegeneration_iff_exists_isEquivalent_mem_orbitClosure [Infinite k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    IsDegeneration T' T ↔ ∃ S : Tensor3 k V₁ V₂ V₃, IsEquivalent T' S ∧
      S ∈ vecZariskiClosure k (Set.range fun g : TensorGLGroup k V₁ V₂ V₃ ↦ glActTensor3 g T) := by
  refine ⟨fun hdeg ↦ ?_, fun ⟨S, hEq, hS⟩ ↦ ?_⟩
  · obtain ⟨T'₀, hT'₀⟩ : T' ∈ LinearMap.range (mapTensor3
        (LinearMap.ker (flatten₁ T')).dualCoannihilator.subtype
        (LinearMap.ker (flatten₂ T')).dualCoannihilator.subtype
        (LinearMap.ker (flatten₃ T')).dualCoannihilator.subtype) := by
      rw [mem_range_mapTensor3_subtype_iff]; simp [Subspace.dualCoannihilator_dualAnnihilator_eq]
    obtain ⟨A₁, B₁, hAB₁⟩ := exists_coannihilator_split (flatten₁ T') hdeg.finrank_range_flatten₁_le
    obtain ⟨A₂, B₂, hAB₂⟩ := exists_coannihilator_split (flatten₂ T') hdeg.finrank_range_flatten₂_le
    obtain ⟨A₃, B₃, hAB₃⟩ := exists_coannihilator_split (flatten₃ T') hdeg.finrank_range_flatten₃_le
    let L := mapTensor3 A₁ A₂ A₃
    refine ⟨L T', (isEquivalent_def _ _).2 ⟨isRestriction_iff.2 ⟨B₁, B₂, B₃, ?_⟩,
      isRestriction_iff.2 ⟨A₁, A₂, A₃, rfl⟩⟩, ?_⟩
    · dsimp only [L]; rw [← hT'₀, mapTensor3_mapTensor3, mapTensor3_mapTensor3,
        LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, hAB₁, hAB₂, hAB₃]
    · have hL_mem := image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap L
        {t : Tensor3 k V₁' V₂' V₃' | IsRestriction t T} ⟨T', hdeg, rfl⟩
      have himg : L '' {t : Tensor3 k V₁' V₂' V₃' | IsRestriction t T} ⊆
          Set.range (fun F : (V₁ →ₗ[k] V₁) × (V₂ →ₗ[k] V₂) × (V₃ →ₗ[k] V₃) ↦
            mapTensor3 F.1 F.2.1 F.2.2 T) := by
        rintro _ ⟨t, ht, rfl⟩; rcases isRestriction_iff.1 ht with ⟨F₁, F₂, F₃, rfl⟩
        exact ⟨(A₁ ∘ₗ F₁, A₂ ∘ₗ F₂, A₃ ∘ₗ F₃), (mapTensor3_mapTensor3 _ _ _ _ _ _ T).symm⟩
      have hcl := vecZariskiClosure_mono
        (himg.trans (endRange_subset_vecZariskiClosure_glOrbit T)) hL_mem
      rwa [vecZariskiClosure_idem] at hcl
  · refine hEq.isDegeneration_left (vecZariskiClosure_mono ?_ hS)
    rintro _ ⟨g, rfl⟩
    exact isRestriction_iff.2 ⟨g.1.toLinearMap, g.2.1.toLinearMap, g.2.2.toLinearMap, by
      dsimp only; rw [glActTensor3_def, equivTensor3_apply]⟩

end OrbitClosure

/-! ### Section 3: Base extension to `RatFunc k`, degeneration operators, and Strassen's `k(ε)` -/

section EpsTensor3

variable {k V₁ V₂ V₃ V₁' V₂' V₃' : Type*} [Field k]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃] [Module k V₁] [Module k V₂] [Module k V₃]
  [AddCommGroup V₁'] [AddCommGroup V₂'] [AddCommGroup V₃'] [Module k V₁'] [Module k V₂']
  [Module k V₃']

/-- Canonical `RatFunc k`-linear equivalence identifying
`Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)` with
`EpsSpace k (Tensor3 k V₁ V₂ V₃)`. -/
noncomputable def epsTensor3Equiv :
    Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃) ≃ₗ[RatFunc k]
      EpsSpace k (Tensor3 k V₁ V₂ V₃) :=
  ((TensorProduct.AlgebraTensorModule.distribBaseChange k (RatFunc k) (V₁ ⊗[k] V₂) V₃).trans
    (TensorProduct.congr (TensorProduct.AlgebraTensorModule.distribBaseChange k (RatFunc k) V₁ V₂)
      (LinearEquiv.refl (RatFunc k) (EpsSpace k V₃)))).symm

@[simp] theorem epsTensor3Equiv_pureTensor3_tmul (r₁ r₂ r₃ : RatFunc k) (v₁ : V₁) (v₂ : V₂)
    (v₃ : V₃) :
    epsTensor3Equiv (pureTensor3 (r₁ ⊗ₜ[k] v₁) (r₂ ⊗ₜ[k] v₂) (r₃ ⊗ₜ[k] v₃)) =
      (r₁ * r₂ * r₃) ⊗ₜ[k] pureTensor3 v₁ v₂ v₃ := by simp [epsTensor3Equiv, pureTensor3_def]
theorem epsTensor3Equiv_pureTensor3_toEps (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    epsTensor3Equiv (pureTensor3 (toEps k v₁) (toEps k v₂) (toEps k v₃)) =
      toEps k (pureTensor3 v₁ v₂ v₃) := by simp
@[simp] theorem epsTensor3Equiv_symm_tmul_pureTensor3 (r : RatFunc k) (v₁ : V₁) (v₂ : V₂)
    (v₃ : V₃) :
    epsTensor3Equiv.symm (r ⊗ₜ[k] pureTensor3 v₁ v₂ v₃) =
      pureTensor3 (r ⊗ₜ[k] v₁) (toEps k v₂) (toEps k v₃) := by
  simp [epsTensor3Equiv, pureTensor3_def]

/-- Scalar-extension inclusion sending `pureTensor3 v₁ v₂ v₃` to
`pureTensor3 (toEps k v₁) (toEps k v₂) (toEps k v₃)`. -/
noncomputable def toEpsTensor3 :
    Tensor3 k V₁ V₂ V₃ →ₗ[k] Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃) :=
  epsTensor3Equiv.symm.toLinearMap.restrictScalars k ∘ₗ toEps k
theorem toEpsTensor3_def :
    toEpsTensor3 (k := k) (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) =
      epsTensor3Equiv.symm.toLinearMap.restrictScalars k ∘ₗ toEps k := by rfl
@[simp] theorem epsTensor3Equiv_toEpsTensor3 (T : Tensor3 k V₁ V₂ V₃) :
    epsTensor3Equiv (toEpsTensor3 T) = toEps k T := by simp [toEpsTensor3_def]
@[simp] theorem toEpsTensor3_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    toEpsTensor3 (pureTensor3 v₁ v₂ v₃) = pureTensor3 (toEps k v₁) (toEps k v₂) (toEps k v₃) :=
  epsTensor3Equiv.injective (by simp)

/-- Tensor `𝒯` over `RatFunc k` has limit `T` at `ε = 0` if `epsTensor3Equiv 𝒯` has limit `T`. -/
def HasTensorLimitAtZero
    (𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃))
    (T : Tensor3 k V₁ V₂ V₃) : Prop :=
  HasLimitAtZero (epsTensor3Equiv 𝒯) T
theorem hasTensorLimitAtZero_def
    (𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃))
    (T : Tensor3 k V₁ V₂ V₃) :
    HasTensorLimitAtZero 𝒯 T ↔ HasLimitAtZero (epsTensor3Equiv 𝒯) T := Iff.rfl
theorem hasTensorLimitAtZero_iff
    {𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T : Tensor3 k V₁ V₂ V₃} :
    HasTensorLimitAtZero 𝒯 T ↔ HasLimitAtZero (epsTensor3Equiv 𝒯) T := Iff.rfl
theorem HasTensorLimitAtZero.unique
    {𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T₁ T₂ : Tensor3 k V₁ V₂ V₃} (h₁ : HasTensorLimitAtZero 𝒯 T₁)
    (h₂ : HasTensorLimitAtZero 𝒯 T₂) : T₁ = T₂ := HasLimitAtZero.unique h₁ h₂
@[simp] theorem hasTensorLimitAtZero_zero :
    HasTensorLimitAtZero (0 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃))
      (0 : Tensor3 k V₁ V₂ V₃) := by simp [HasTensorLimitAtZero]
theorem hasTensorLimitAtZero_toEpsTensor3 (T : Tensor3 k V₁ V₂ V₃) :
    HasTensorLimitAtZero (toEpsTensor3 T) T := by
  simpa [HasTensorLimitAtZero] using hasLimitAtZero_toEps T
theorem HasTensorLimitAtZero.add
    {𝒯₁ 𝒯₂ : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T₁ T₂ : Tensor3 k V₁ V₂ V₃} (h₁ : HasTensorLimitAtZero 𝒯₁ T₁)
    (h₂ : HasTensorLimitAtZero 𝒯₂ T₂) : HasTensorLimitAtZero (𝒯₁ + 𝒯₂) (T₁ + T₂) := by
  simpa [HasTensorLimitAtZero] using HasLimitAtZero.add h₁ h₂
theorem HasTensorLimitAtZero.neg
    {𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T : Tensor3 k V₁ V₂ V₃} (h : HasTensorLimitAtZero 𝒯 T) : HasTensorLimitAtZero (-𝒯) (-T) := by
  simpa [HasTensorLimitAtZero] using HasLimitAtZero.neg h
theorem HasTensorLimitAtZero.sub
    {𝒯₁ 𝒯₂ : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T₁ T₂ : Tensor3 k V₁ V₂ V₃} (h₁ : HasTensorLimitAtZero 𝒯₁ T₁)
    (h₂ : HasTensorLimitAtZero 𝒯₂ T₂) : HasTensorLimitAtZero (𝒯₁ - 𝒯₂) (T₁ - T₂) := by
  simpa [HasTensorLimitAtZero] using HasLimitAtZero.sub h₁ h₂
theorem HasTensorLimitAtZero.smul_ratFunc {r : RatFunc k} (hr : IsRegularAtZero r)
    {𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T : Tensor3 k V₁ V₂ V₃} (h : HasTensorLimitAtZero 𝒯 T) :
    HasTensorLimitAtZero (r • 𝒯) (evalAtZero r • T) := by
  simpa [HasTensorLimitAtZero] using HasLimitAtZero.smul_ratFunc hr h
theorem HasTensorLimitAtZero.sum {ι : Type*} (s : Finset ι)
    {f : ι → Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {f₀ : ι → Tensor3 k V₁ V₂ V₃} (hf : ∀ i ∈ s, HasTensorLimitAtZero (f i) (f₀ i)) :
    HasTensorLimitAtZero (∑ i ∈ s, f i) (∑ i ∈ s, f₀ i) := by
  simpa [HasTensorLimitAtZero] using HasLimitAtZero.sum s hf
theorem HasLimitAtZero.pureTensor3 {x₁ : EpsSpace k V₁} {x₂ : EpsSpace k V₂} {x₃ : EpsSpace k V₃}
    {v₁ : V₁} {v₂ : V₂} {v₃ : V₃} (hx₁ : HasLimitAtZero x₁ v₁) (hx₂ : HasLimitAtZero x₂ v₂)
    (hx₃ : HasLimitAtZero x₃ v₃) :
    HasTensorLimitAtZero (Papers.arxiv_1606_04253.pureTensor3 x₁ x₂ x₃)
      (Papers.arxiv_1606_04253.pureTensor3 v₁ v₂ v₃) := by
  rw [hasLimitAtZero_iff] at hx₁ hx₂ hx₃
  rcases hx₁ with ⟨w₁, rfl, rfl⟩; rcases hx₂ with ⟨w₂, rfl, rfl⟩; rcases hx₃ with ⟨w₃, rfl, rfl⟩
  induction w₁ using TensorProduct.inductionOn with
  | tmul s₁ u₁ =>
    induction w₂ using TensorProduct.inductionOn with
    | tmul s₂ u₂ =>
      induction w₃ using TensorProduct.inductionOn with
      | tmul s₃ u₃ =>
        rw [hasTensorLimitAtZero_iff]
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
          epsTensor3Equiv_pureTensor3_tmul, evalAtZeroAlgHom_apply, TensorProduct.lid_tmul,
          pureTensor3_smul_left, pureTensor3_smul_mid, pureTensor3_smul_right, smul_smul]
        have hs₁ := mem_regularAtZeroSubring_iff.1 s₁.2
        have hs₂ := mem_regularAtZeroSubring_iff.1 s₂.2
        have hs₃ := mem_regularAtZeroSubring_iff.1 s₃.2
        have hmul : evalAtZero s₃.1 * (evalAtZero s₂.1 * evalAtZero s₁.1) =
            evalAtZero (s₁.1 * s₂.1 * s₃.1) := by
          rw [evalAtZero_mul (hs₁.mul hs₂) hs₃, evalAtZero_mul hs₁ hs₂]; ring
        rw [hmul]; exact hasLimitAtZero_tmul ((hs₁.mul hs₂).mul hs₃)
          (Papers.arxiv_1606_04253.pureTensor3 (k := k) u₁ u₂ u₃)
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, pureTensor3_add_right]; exact ih₁.add ih₂
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, pureTensor3_add_mid]; exact ih₁.add ih₂
  | add y₁ y₂ ih₁ ih₂ => simp only [map_add, pureTensor3_add_left]; exact ih₁.add ih₂
theorem IsOpLimitAtZero.mapTensor3_hasTensorLimitAtZero
    {ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁'} {f₁ : V₁ →ₗ[k] V₁'}
    {ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂'} {f₂ : V₂ →ₗ[k] V₂'}
    {ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'} {f₃ : V₃ →ₗ[k] V₃'}
    {𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    {T : Tensor3 k V₁ V₂ V₃} (h₁ : IsOpLimitAtZero ℱ₁ f₁) (h₂ : IsOpLimitAtZero ℱ₂ f₂)
    (h₃ : IsOpLimitAtZero ℱ₃ f₃) (h𝒯 : HasTensorLimitAtZero 𝒯 T) :
    HasTensorLimitAtZero (mapTensor3 ℱ₁ ℱ₂ ℱ₃ 𝒯) (mapTensor3 f₁ f₂ f₃ T) := by
  rw [hasTensorLimitAtZero_iff, hasLimitAtZero_iff] at h𝒯
  rcases h𝒯 with ⟨w, hw, rfl⟩; rw [epsTensor3Equiv.eq_symm_apply.2 hw.symm]; clear hw
  induction w using TensorProduct.inductionOn with
  | tmul s X =>
    induction X using Tensor3.induction_on with
    | pure v₁ v₂ v₃ =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
        epsTensor3Equiv_symm_tmul_pureTensor3, evalAtZeroAlgHom_apply, TensorProduct.lid_tmul,
        map_smul, mapTensor3_pureTensor3]
      rw [← smul_toEps, map_smul, pureTensor3_smul_left]
      exact ((isOpLimitAtZero_iff.1 h₁ v₁).pureTensor3 (isOpLimitAtZero_iff.1 h₂ v₂)
        (isOpLimitAtZero_iff.1 h₃ v₃)).smul_ratFunc (mem_regularAtZeroSubring_iff.1 s.2)
    | add x y ihx ihy => simp only [TensorProduct.tmul_add, map_add]; exact ihx.add ihy
  | add w₁ w₂ ih₁ ih₂ => simp only [map_add]; exact ih₁.add ih₂

/-- `(ℱ₁, ℱ₂, ℱ₃)` is a degeneration operator for `T' ⊴ T` if `(ℱ₁ ⊗ ℱ₂ ⊗ ℱ₃)(T)` has tensor
limit `T'` at `ε = 0`. -/
def IsDegenerationOp (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃)
    (ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁')
    (ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂')
    (ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃') : Prop :=
  HasTensorLimitAtZero (mapTensor3 ℱ₁ ℱ₂ ℱ₃ (toEpsTensor3 T)) T'
theorem isDegenerationOp_def (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃)
    (ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁')
    (ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂')
    (ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃') :
    IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃ ↔
      HasTensorLimitAtZero (mapTensor3 ℱ₁ ℱ₂ ℱ₃ (toEpsTensor3 T)) T' := Iff.rfl
theorem isDegenerationOp_iff {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    {ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁'}
    {ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂'}
    {ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'} :
    IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃ ↔
      HasTensorLimitAtZero (mapTensor3 ℱ₁ ℱ₂ ℱ₃ (toEpsTensor3 T)) T' := Iff.rfl
private lemma mem_zariskiClosure_of_ratFunc_curve {M N : Type*} [Infinite k] [Finite M]
    {S : Set (N → k)} {c : N → RatFunc k} {y₀ : N → k} (hc_reg : ∀ n, IsRegularAtZero (c n))
    (hc_ev : ∀ n, evalAtZero (c n) = y₀ n) {x : M → RatFunc k}
    (hS : ∀ t : k, (∀ m, IsRegularAt t (x m)) →
      (∀ n, IsRegularAt t (c n)) ∧ (fun n ↦ evalAt t (c n)) ∈ S) :
    y₀ ∈ MvPolynomial.zariskiClosure k S := by
  classical
  rw [MvPolynomial.mem_zariskiClosure_iff]; intro Q hQ; set R : RatFunc k := MvPolynomial.aeval c Q
  have hR_ev : evalAtZero R = MvPolynomial.aeval y₀ Q := by
    rw [evalAtZero_mvPolynomial_aeval hc_reg Q, funext hc_ev]
  suffices hR0 : R = 0 by rw [← hR_ev, hR0, evalAtZero_zero]
  by_contra hR_ne
  let Bad : Set k := ⋃ m : M, {t : k | ¬ IsRegularAt t (x m)}
  have hBad_fin : Bad.Finite := Set.finite_iUnion fun m ↦ finite_not_isRegularAt (x m)
  have hsub : Badᶜ ⊆ (R.num.roots.toFinset : Set k) := fun t ht ↦ by
    obtain ⟨hc_t, hmem_S⟩ := hS t fun m ↦ by_contra fun hm ↦ ht (Set.mem_iUnion.2 ⟨m, hm⟩)
    have hRt_ev : evalAt t R = 0 := by rw [evalAt_mvPolynomial_aeval hc_t Q]; exact hQ _ hmem_S
    rw [evalAt_def, div_eq_zero_iff] at hRt_ev
    simpa [Polynomial.mem_roots (RatFunc.num_ne_zero hR_ne)] using
      hRt_ev.resolve_right (isRegularAt_iff.1 (isRegularAt_mvPolynomial_aeval hc_t Q))
  exact Set.infinite_univ <| Bad.union_compl_self ▸
    hBad_fin.union (R.num.roots.toFinset.finite_toSet.subset hsub)
private lemma toLin_baseChange_of_toEps {U U' I J : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [Fintype I] [Fintype J] [DecidableEq I]
    (b : Module.Basis I k U) (b' : Module.Basis J k U') (f : J → I → RatFunc k) (i : I) :
    Matrix.toLin (b.baseChange (RatFunc k)) (b'.baseChange (RatFunc k)) (Matrix.of f)
      (toEps k (b i)) = ∑ j : J, f j i ⊗ₜ[k] b' j := by
  rw [toEps_apply, ← Module.Basis.baseChange_apply, Matrix.toLin_self]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.of_apply, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
private lemma epsTensor3Equiv_mapTensor3_toLin {I₁ I₂ I₃ J₁ J₂ J₃ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype J₁] [Fintype J₂] [Fintype J₃]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
    (b₁ : Module.Basis I₁ k V₁) (b₂ : Module.Basis I₂ k V₂) (b₃ : Module.Basis I₃ k V₃)
    (b₁' : Module.Basis J₁ k V₁') (b₂' : Module.Basis J₂ k V₂') (b₃' : Module.Basis J₃ k V₃')
    (T : Tensor3 k V₁ V₂ V₃) (x : (J₁ × I₁) ⊕ (J₂ × I₂) ⊕ (J₃ × I₃) → RatFunc k) :
    epsTensor3Equiv
        (mapTensor3 (Matrix.toLin (b₁.baseChange (RatFunc k)) (b₁'.baseChange (RatFunc k))
            (Matrix.of fun j₁ i₁ ↦ x (Sum.inl (j₁, i₁))))
          (Matrix.toLin (b₂.baseChange (RatFunc k)) (b₂'.baseChange (RatFunc k))
            (Matrix.of fun j₂ i₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂)))))
          (Matrix.toLin (b₃.baseChange (RatFunc k)) (b₃'.baseChange (RatFunc k))
            (Matrix.of fun j₃ i₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃))))) (toEpsTensor3 T)) =
      ∑ n : (J₁ × J₂) × J₃, MvPolynomial.aeval x (restrictionPoly b₁ b₂ b₃ T n) •
        toEps k (((b₁'.tensorProduct b₂').tensorProduct b₃') n) := by
  let bT := (b₁.tensorProduct b₂).tensorProduct b₃
  let bT' := (b₁'.tensorProduct b₂').tensorProduct b₃'
  set ℱ₁ := Matrix.toLin (b₁.baseChange (RatFunc k)) (b₁'.baseChange (RatFunc k))
    (Matrix.of fun j₁ i₁ ↦ x (Sum.inl (j₁, i₁)))
  set ℱ₂ := Matrix.toLin (b₂.baseChange (RatFunc k)) (b₂'.baseChange (RatFunc k))
    (Matrix.of fun j₂ i₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂))))
  set ℱ₃ := Matrix.toLin (b₃.baseChange (RatFunc k)) (b₃'.baseChange (RatFunc k))
    (Matrix.of fun j₃ i₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃))))
  have hT : T = ∑ i : (I₁ × I₂) × I₃, bT.repr T i • pureTensor3 (b₁ i.1.1) (b₂ i.1.2) (b₃ i.2) := by
    conv_lhs => rw [← bT.sum_repr T]
    exact Finset.sum_congr rfl fun ⟨⟨_, _⟩, _⟩ _ ↦ by simp [bT, pureTensor3_def]
  have hterm (i : (I₁ × I₂) × I₃) :
      epsTensor3Equiv (pureTensor3 (ℱ₁ (toEps k (b₁ i.1.1)))
        (ℱ₂ (toEps k (b₂ i.1.2))) (ℱ₃ (toEps k (b₃ i.2)))) =
        ∑ n : (J₁ × J₂) × J₃, (x (Sum.inl (n.1.1, i.1.1)) * x (Sum.inr (Sum.inl (n.1.2, i.1.2))) *
          x (Sum.inr (Sum.inr (n.2, i.2)))) • toEps k (bT' n) := by
    rw [toLin_baseChange_of_toEps, toLin_baseChange_of_toEps, toLin_baseChange_of_toEps,
      pureTensor3_def, TensorProduct.tmul_sum, map_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
    rw [TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [← pureTensor3_def, epsTensor3Equiv_pureTensor3_tmul, smul_toEps]
    congr 1; simp only [bT', Module.Basis.tensorProduct_apply, pureTensor3_def]
  conv_lhs =>
    rw [hT, map_sum, map_sum, map_sum]; arg 2; ext i
    rw [LinearMap.map_smul, toEpsTensor3_pureTensor3, LinearMap.map_smul_of_tower,
      mapTensor3_pureTensor3, ← LinearEquiv.coe_toLinearMap, LinearMap.map_smul_of_tower,
      LinearEquiv.coe_toLinearMap, hterm i, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [restrictionPoly, map_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_assoc, RatFunc.smul_eq_C_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, RatFunc.algebraMap_eq_C]
  congr 1; ring
theorem isDegeneration_of_exists_epsRestriction [Infinite k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (h : ∃ 𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁') (EpsSpace k V₂') (EpsSpace k V₃'),
      HasTensorLimitAtZero 𝒯 T' ∧ IsRestriction 𝒯 (toEpsTensor3 T)) :
    IsDegeneration T' T := by
  classical
  rcases h with ⟨𝒯, hlim, hrest⟩; rcases isRestriction_iff.1 hrest with ⟨ℱ₁, ℱ₂, ℱ₃, rfl⟩
  let b₁ := Module.finBasis k V₁; let b₂ := Module.finBasis k V₂; let b₃ := Module.finBasis k V₃
  let b₁' := Module.finBasis k V₁'; let b₂' := Module.finBasis k V₂'
  let b₃' := Module.finBasis k V₃'; let bT' := (b₁'.tensorProduct b₂').tensorProduct b₃'
  let P := restrictionPoly b₁ b₂ b₃ T (J₁ := Fin (Module.finrank k V₁'))
    (J₂ := Fin (Module.finrank k V₂')) (J₃ := Fin (Module.finrank k V₃'))
  let x := packMat3
    (LinearMap.toMatrix (b₁.baseChange (RatFunc k)) (b₁'.baseChange (RatFunc k)) ℱ₁)
    (LinearMap.toMatrix (b₂.baseChange (RatFunc k)) (b₂'.baseChange (RatFunc k)) ℱ₂)
    (LinearMap.toMatrix (b₃.baseChange (RatFunc k)) (b₃'.baseChange (RatFunc k)) ℱ₃)
  have hsum : epsTensor3Equiv (mapTensor3 ℱ₁ ℱ₂ ℱ₃ (toEpsTensor3 T)) =
      ∑ n, MvPolynomial.aeval x (P n) • toEps k (bT' n) := by
    have h0 := epsTensor3Equiv_mapTensor3_toLin b₁ b₂ b₃ b₁' b₂' b₃' T x
    rwa [of_packMat3_inl, of_packMat3_inr_inl, of_packMat3_inr_inr, Matrix.toLin_toMatrix,
      Matrix.toLin_toMatrix, Matrix.toLin_toMatrix] at h0
  rw [hasTensorLimitAtZero_iff, hsum, hasLimitAtZero_basis_sum_iff bT'] at hlim
  obtain ⟨hc_reg, hT'_eq⟩ := hlim
  have hc_ev (n) : evalAtZero (MvPolynomial.aeval x (P n)) = bT'.equivFun T' n := by
    have hr := congrArg (bT'.coord n) hT'_eq
    simp [Module.Basis.coord_apply, Finsupp.single_apply] at hr; exact hr.symm
  rw [isDegeneration_iff, mem_vecZariskiClosure_iff_linearEquiv bT'.equivFun]
  refine mem_zariskiClosure_of_ratFunc_curve hc_reg hc_ev (x := x) fun t hxt ↦
    ⟨fun n ↦ isRegularAt_mvPolynomial_aeval hxt (P n), ?_⟩
  let xt := fun m ↦ evalAt t (x m)
  refine ⟨mapTensor3 (Matrix.toLin b₁ b₁' (Matrix.of fun j₁ i₁ ↦ xt (Sum.inl (j₁, i₁))))
    (Matrix.toLin b₂ b₂' (Matrix.of fun j₂ i₂ ↦ xt (Sum.inr (Sum.inl (j₂, i₂)))))
    (Matrix.toLin b₃ b₃' (Matrix.of fun j₃ i₃ ↦ xt (Sum.inr (Sum.inr (j₃, i₃))))) T,
    isRestriction_iff.2 ⟨_, _, _, rfl⟩, ?_⟩
  ext n; rw [Module.Basis.equivFun_apply, evalAt_mvPolynomial_aeval hxt (P n),
    restrictionPoly_aeval_field b₁ b₂ b₃ b₁' b₂' b₃' T xt n]
theorem IsDegenerationOp.isDegeneration [Infinite k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    {ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁'}
    {ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂'}
    {ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'}
    (h : IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃) : IsDegeneration T' T :=
  isDegeneration_of_exists_epsRestriction
    ⟨mapTensor3 ℱ₁ ℱ₂ ℱ₃ (toEpsTensor3 T), h, isRestriction_iff.2 ⟨ℱ₁, ℱ₂, ℱ₃, rfl⟩⟩

/-- **Strassen's `k(ε)` Characterization (operator form)**: over an algebraically closed field `k`
and finite-dimensional spaces, `T' ⊴ T` iff there exists a degeneration operator for `T' ⊴ T`. -/
theorem isDegeneration_iff_exists_isDegenerationOp [IsAlgClosed k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    IsDegeneration T' T ↔
      ∃ (ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁')
        (ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂')
        (ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'), IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃ := by
  classical
  refine ⟨fun hdeg ↦ ?_, fun ⟨ℱ₁, ℱ₂, ℱ₃, h⟩ ↦ h.isDegeneration⟩
  let b₁ := Module.finBasis k V₁; let b₂ := Module.finBasis k V₂; let b₃ := Module.finBasis k V₃
  let b₁' := Module.finBasis k V₁'; let b₂' := Module.finBasis k V₂'
  let b₃' := Module.finBasis k V₃'; let bT' := (b₁'.tensorProduct b₂').tensorProduct b₃'
  let P := restrictionPoly b₁ b₂ b₃ T (J₁ := Fin (Module.finrank k V₁'))
    (J₂ := Fin (Module.finrank k V₂')) (J₃ := Fin (Module.finrank k V₃'))
  rw [isDegeneration_iff, mem_vecZariskiClosure_iff_linearEquiv bT'.equivFun] at hdeg
  have himg : bT'.equivFun '' {t : Tensor3 k V₁' V₂' V₃' | IsRestriction t T} ⊆
      Set.range fun x n ↦ MvPolynomial.aeval x (P n) := by
    rintro _ ⟨t, ht, rfl⟩; rcases isRestriction_iff.1 ht with ⟨F₁, F₂, F₃, rfl⟩
    let xF := packMat3 (LinearMap.toMatrix b₁ b₁' F₁) (LinearMap.toMatrix b₂ b₂' F₂)
      (LinearMap.toMatrix b₃ b₃' F₃)
    refine ⟨xF, funext fun n ↦ ?_⟩; dsimp only
    rw [restrictionPoly_aeval_field b₁ b₂ b₃ b₁' b₂' b₃' T xF n, Module.Basis.equivFun_apply,
      of_packMat3_inl, of_packMat3_inr_inl, of_packMat3_inr_inr, Matrix.toLin_toMatrix,
      Matrix.toLin_toMatrix, Matrix.toLin_toMatrix]
  obtain ⟨x, hx_reg, hx_ev⟩ := exists_ratFunc_curve_of_mem_zariskiClosure P
    ((MvPolynomial.zariskiClosure k).monotone himg hdeg)
  refine ⟨Matrix.toLin (b₁.baseChange (RatFunc k)) (b₁'.baseChange (RatFunc k))
      (Matrix.of fun j₁ i₁ ↦ x (Sum.inl (j₁, i₁))),
    Matrix.toLin (b₂.baseChange (RatFunc k)) (b₂'.baseChange (RatFunc k))
      (Matrix.of fun j₂ i₂ ↦ x (Sum.inr (Sum.inl (j₂, i₂)))),
    Matrix.toLin (b₃.baseChange (RatFunc k)) (b₃'.baseChange (RatFunc k))
      (Matrix.of fun j₃ i₃ ↦ x (Sum.inr (Sum.inr (j₃, i₃)))), ?_⟩
  rw [isDegenerationOp_iff, hasTensorLimitAtZero_iff,
    epsTensor3Equiv_mapTensor3_toLin b₁ b₂ b₃ b₁' b₂' b₃' T x, hasLimitAtZero_basis_sum_iff bT']
  refine ⟨hx_reg, ?_⟩; conv_lhs => rw [← bT'.sum_repr T']
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hx_ev n]; rfl

/-- **Strassen's `k(ε)` Characterization (tensor form)**: over an algebraically closed field `k`
and finite-dimensional spaces, `T' ⊴ T` iff `toEpsTensor3 T` restricts to a tensor with limit
`T'` at `ε = 0`. -/
theorem isDegeneration_iff_exists_epsRestriction [IsAlgClosed k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    IsDegeneration T' T ↔
      ∃ 𝒯 : Tensor3 (RatFunc k) (EpsSpace k V₁') (EpsSpace k V₂') (EpsSpace k V₃'),
        HasTensorLimitAtZero 𝒯 T' ∧ IsRestriction 𝒯 (toEpsTensor3 T) := by
  rw [isDegeneration_iff_exists_isDegenerationOp]
  exact ⟨fun ⟨ℱ₁, ℱ₂, ℱ₃, h⟩ ↦ ⟨mapTensor3 ℱ₁ ℱ₂ ℱ₃ (toEpsTensor3 T), h,
      isRestriction_iff.2 ⟨ℱ₁, ℱ₂, ℱ₃, rfl⟩⟩,
    fun ⟨𝒯, hlim, hrest⟩ ↦ by
      rcases isRestriction_iff.1 hrest with ⟨ℱ₁, ℱ₂, ℱ₃, rfl⟩; exact ⟨ℱ₁, ℱ₂, ℱ₃, hlim⟩⟩
theorem borderRank_le_of_approxPolyadicDecomp [Infinite k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    {T : Tensor3 k V₁ V₂ V₃} {r : ℕ}
    (v₁ : Fin r → EpsSpace k V₁) (v₂ : Fin r → EpsSpace k V₂) (v₃ : Fin r → EpsSpace k V₃)
    (h : HasTensorLimitAtZero (∑ s : Fin r, pureTensor3 (v₁ s) (v₂ s) (v₃ s)) T) :
    borderRank T ≤ r := by
  rw [borderRank_le_iff_isDegeneration_diagTensor]
  let b := (Pi.basisFun k (Fin r)).baseChange (RatFunc k)
  refine IsDegenerationOp.isDegeneration (ℱ₁ := b.constr (RatFunc k) v₁)
    (ℱ₂ := b.constr (RatFunc k) v₂) (ℱ₃ := b.constr (RatFunc k) v₃) ?_
  rw [isDegenerationOp_iff]
  suffices heq : mapTensor3 (b.constr (RatFunc k) v₁) (b.constr (RatFunc k) v₂)
      (b.constr (RatFunc k) v₃) (toEpsTensor3 (diagTensor k r)) =
      ∑ s : Fin r, pureTensor3 (v₁ s) (v₂ s) (v₃ s) by rwa [heq]
  rw [diagTensor_def, map_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hb : toEps k (Pi.single s (1 : k)) = b s := by simp [b]
  simp [hb]

/-- Over an algebraically closed field `k` and finite-dimensional spaces, `borderRank T ≤ r` iff
`T` admits an approximate polyadic decomposition of length `r` over `RatFunc k`. -/
theorem borderRank_le_iff_exists_approxPolyadicDecomp [IsAlgClosed k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    borderRank T ≤ r ↔
      ∃ (v₁ : Fin r → EpsSpace k V₁) (v₂ : Fin r → EpsSpace k V₂) (v₃ : Fin r → EpsSpace k V₃),
        HasTensorLimitAtZero (∑ s : Fin r, pureTensor3 (v₁ s) (v₂ s) (v₃ s)) T := by
  refine ⟨fun hle ↦ ?_, fun ⟨v₁, v₂, v₃, h⟩ ↦ borderRank_le_of_approxPolyadicDecomp v₁ v₂ v₃ h⟩
  rw [borderRank_le_iff_isDegeneration_diagTensor, isDegeneration_iff_exists_isDegenerationOp]
    at hle
  obtain ⟨ℱ₁, ℱ₂, ℱ₃, hop⟩ := hle
  refine ⟨fun s ↦ ℱ₁ (toEps k (Pi.single s 1)), fun s ↦ ℱ₂ (toEps k (Pi.single s 1)),
    fun s ↦ ℱ₃ (toEps k (Pi.single s 1)), ?_⟩
  rw [isDegenerationOp_iff, diagTensor_def, map_sum, map_sum] at hop; simpa using hop
end EpsTensor3

/-! ### Section 4: Duals and bilinear maps over `RatFunc k` -/

section EpsDualAndBilin
variable {k U V W U' V' W' U'' : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  [AddCommGroup U''] [Module k U'']

private lemma epsSpace_hom_ext {X M : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup M] [Module (RatFunc k) M] {f g : EpsSpace k X →ₗ[RatFunc k] M}
    (h : ∀ x : X, f (toEps k x) = g (toEps k x)) : f = g := by
  apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
  | tmul r x => rw [← smul_toEps, map_smul, map_smul, h x]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
private noncomputable def epsDualHom :
    EpsSpace k (Module.Dual k V) →ₗ[RatFunc k] Module.Dual (RatFunc k) (EpsSpace k V) :=
  LinearMap.liftBaseChange (RatFunc k)
    ((LinearMap.liftBaseChangeEquiv (RatFunc k)).toLinearMap.restrictScalars k ∘ₗ
      (Algebra.linearMap k (RatFunc k)).compRight k)
private lemma epsDualHom_bijective [FiniteDimensional k V] :
    Function.Bijective (epsDualHom (k := k) (V := V)) := by
  let E := (TensorProduct.comm k (RatFunc k) (Module.Dual k V)).toEquiv.trans
    ((dualTensorHomEquiv k V (RatFunc k)).toEquiv.trans
      (LinearMap.liftBaseChangeEquiv (RatFunc k)).toEquiv)
  have heq : (epsDualHom (k := k) (V := V) : _ → _) = ⇑E := by
    funext Ψ; induction Ψ using TensorProduct.inductionOn with
    | tmul r α =>
      exact epsSpace_hom_ext fun v ↦ by
        simp [epsDualHom, E, RatFunc.algebraMap_eq_C, RatFunc.smul_eq_C_mul, mul_comm]
    | add Ψ₁ Ψ₂ ih₁ ih₂ =>
      apply LinearMap.ext; intro x
      have hE : E (Ψ₁ + Ψ₂) x = E Ψ₁ x + E Ψ₂ x := by simp [E]
      rw [map_add, LinearMap.add_apply, hE, congrArg (· x) ih₁, congrArg (· x) ih₂]
  rw [heq]; exact E.bijective

/-- Canonical `RatFunc k`-linear equivalence identifying `EpsSpace k (Module.Dual k V)` with
`Module.Dual (RatFunc k) (EpsSpace k V)` for a finite-dimensional `k`-vector space `V`. -/
noncomputable def epsDualEquiv [FiniteDimensional k V] :
    EpsSpace k (Module.Dual k V) ≃ₗ[RatFunc k] Module.Dual (RatFunc k) (EpsSpace k V) :=
  LinearEquiv.ofBijective epsDualHom epsDualHom_bijective
@[simp] theorem epsDualEquiv_tmul_tmul [FiniteDimensional k V] (r s : RatFunc k)
    (α : Module.Dual k V) (v : V) :
    epsDualEquiv (r ⊗ₜ[k] α) (s ⊗ₜ[k] v) = r * s * RatFunc.C (α v) := by
  simp only [epsDualEquiv, LinearEquiv.ofBijective_apply, epsDualHom,
    LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, LinearMap.compRight_apply, Algebra.linearMap_apply,
    RatFunc.algebraMap_eq_C, LinearMap.smul_apply, smul_eq_mul]; ring
theorem epsDualEquiv_toEps_toEps [FiniteDimensional k V] (α : Module.Dual k V) (v : V) :
    epsDualEquiv (toEps k α) (toEps k v) = RatFunc.C (α v) := by simp

/-- Base-extended transpose `ℱ^* : EpsSpace k (Module.Dual k U) →ₗ[RatFunc k]
EpsSpace k (Module.Dual k U')` between finite-dimensional spaces. -/
noncomputable def epsTranspose [FiniteDimensional k U] [FiniteDimensional k U']
    (ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U) :
    EpsSpace k (Module.Dual k U) →ₗ[RatFunc k] EpsSpace k (Module.Dual k U') :=
  epsDualEquiv.symm.toLinearMap ∘ₗ Module.Dual.transpose ℱ ∘ₗ epsDualEquiv.toLinearMap
theorem epsTranspose_def [FiniteDimensional k U] [FiniteDimensional k U']
    (ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U) :
    epsTranspose ℱ =
      epsDualEquiv.symm.toLinearMap ∘ₗ Module.Dual.transpose ℱ ∘ₗ epsDualEquiv.toLinearMap := by rfl
@[simp] theorem epsDualEquiv_epsTranspose [FiniteDimensional k U] [FiniteDimensional k U']
    (ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U) (Ψ : EpsSpace k (Module.Dual k U)) :
    epsDualEquiv (epsTranspose ℱ Ψ) = (epsDualEquiv Ψ) ∘ₗ ℱ := by
  simp [epsTranspose_def, Module.Dual.transpose_apply]
@[simp] theorem epsTranspose_id [FiniteDimensional k U] :
    epsTranspose (LinearMap.id : EpsSpace k U →ₗ[RatFunc k] EpsSpace k U) = LinearMap.id := by
  apply LinearMap.ext; intro Ψ; apply epsDualEquiv.injective; simp
@[simp] theorem epsTranspose_comp [FiniteDimensional k U] [FiniteDimensional k U']
    [FiniteDimensional k U''] (ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U)
    (𝒢 : EpsSpace k U'' →ₗ[RatFunc k] EpsSpace k U') :
    epsTranspose (ℱ ∘ₗ 𝒢) = epsTranspose 𝒢 ∘ₗ epsTranspose ℱ := by
  apply LinearMap.ext; intro Ψ; apply epsDualEquiv.injective; ext x; simp
@[simp] theorem epsTranspose_baseChange [FiniteDimensional k U] [FiniteDimensional k U']
    (f : U' →ₗ[k] U) :
    epsTranspose (f.baseChange (RatFunc k)) = (Module.Dual.transpose f).baseChange (RatFunc k) :=
  epsSpace_hom_ext fun _ ↦ epsDualEquiv.injective <| epsSpace_hom_ext fun _ ↦ by
    simp [Module.Dual.transpose_apply]
theorem IsOpLimitAtZero.epsTranspose [FiniteDimensional k U] [FiniteDimensional k U']
    {ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U} {f₀ : U' →ₗ[k] U} (hℱ : IsOpLimitAtZero ℱ f₀) :
    IsOpLimitAtZero (Papers.arxiv_1606_04253.epsTranspose ℱ) (Module.Dual.transpose f₀) := by
  classical
  rw [isOpLimitAtZero_iff]; intro α
  let b := Module.finBasis k U; let b' := Module.finBasis k U'; let bd' := b'.dualBasis
  obtain ⟨c, hc⟩ := exists_basis_coords_epsSpace bd'
    (Papers.arxiv_1606_04253.epsTranspose ℱ (toEps k α))
  rw [hc, hasLimitAtZero_basis_sum_iff bd']
  have hcol (j : Fin (Module.finrank k U')) :
      IsRegularAtZero (c j) ∧ evalAtZero (c j) = α (f₀ (b' j)) := by
    have hcj : c j = epsDualEquiv (toEps k α) (ℱ (toEps k (b' j))) := by
      have hev := congrArg (fun Ψ ↦ epsDualEquiv Ψ (toEps k (b' j))) hc
      simp only [epsDualEquiv_epsTranspose, LinearMap.comp_apply, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, epsDualEquiv_toEps_toEps, smul_eq_mul] at hev
      rw [hev, Finset.sum_eq_single j (fun i _ hij ↦ by simp [bd', hij])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [bd']
    obtain ⟨d, hd⟩ := exists_basis_coords_epsSpace b (ℱ (toEps k (b' j)))
    have hlim_j := isOpLimitAtZero_iff.1 hℱ (b' j)
    rw [hd, hasLimitAtZero_basis_sum_iff b] at hlim_j; obtain ⟨hd_reg, hf₀_eq⟩ := hlim_j
    have hcj_sum : c j = ∑ i, d i * RatFunc.C (α (b i)) := by
      rw [hcj, hd, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, epsDualEquiv_toEps_toEps, smul_eq_mul]
    rw [hcj_sum]
    refine ⟨isRegularAtZero_sum Finset.univ fun i _ ↦ (hd_reg i).mul (isRegularAtZero_C _), ?_⟩
    rw [evalAtZero_sum Finset.univ fun i _ ↦ (hd_reg i).mul (isRegularAtZero_C _), hf₀_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [evalAtZero_mul (hd_reg i) (isRegularAtZero_C _), evalAtZero_C, map_smul, smul_eq_mul]
  refine ⟨fun j ↦ (hcol j).1, b'.ext fun j ↦ ?_⟩
  simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [bd', hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [bd', (hcol j).2]
theorem exists_eq_epsTranspose [FiniteDimensional k U] [FiniteDimensional k U']
    (ℱ₁ : EpsSpace k (Module.Dual k U) →ₗ[RatFunc k] EpsSpace k (Module.Dual k U')) :
    ∃! ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U, epsTranspose ℱ = ℱ₁ := by
  have _ : Module.Finite (RatFunc k) (EpsSpace k U) :=
    Module.Finite.of_basis ((Module.finBasis k U).baseChange (RatFunc k))
  have _ : Module.Finite (RatFunc k) (EpsSpace k U') :=
    Module.Finite.of_basis ((Module.finBasis k U').baseChange (RatFunc k))
  let G : (EpsSpace k (Module.Dual k U) →ₗ[RatFunc k] EpsSpace k (Module.Dual k U')) →
      (EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U) := fun H ↦
    (Module.evalEquiv (RatFunc k) (EpsSpace k U)).symm.toLinearMap ∘ₗ
      Module.Dual.transpose (epsDualEquiv.toLinearMap ∘ₗ H ∘ₗ epsDualEquiv.symm.toLinearMap) ∘ₗ
      (Module.evalEquiv (RatFunc k) (EpsSpace k U')).toLinearMap
  refine ⟨G ℱ₁, ?_, fun ℱ hℱ ↦ hℱ ▸ ?_⟩
  · apply LinearMap.ext; intro Ψ; apply epsDualEquiv.injective; apply LinearMap.ext; intro x
    simp [G, Module.Dual.transpose_apply]
  · symm; apply LinearMap.ext; intro x
    apply (Module.evalEquiv (RatFunc k) (EpsSpace k U)).injective
    apply LinearMap.ext; intro β; simp [G, epsTranspose_def, Module.Dual.transpose_apply]

/-- Extension of scalars of `ψ : U →ₗ[k] V →ₗ[k] W` to `EpsSpace k U →ₗ[RatFunc k] ...`. -/
noncomputable def bilinEps (ψ : U →ₗ[k] V →ₗ[k] W) :
    EpsSpace k U →ₗ[RatFunc k] EpsSpace k V →ₗ[RatFunc k] EpsSpace k W :=
  LinearMap.liftBaseChange (RatFunc k) (LinearMap.baseChangeHom k (RatFunc k) V W ∘ₗ ψ)
@[simp] theorem bilinEps_tmul (ψ : U →ₗ[k] V →ₗ[k] W) (r s : RatFunc k) (u : U) (v : V) :
    bilinEps ψ (r ⊗ₜ[k] u) (s ⊗ₜ[k] v) = (r * s) • toEps k (ψ u v) := by
  rw [smul_toEps]; simp [bilinEps, TensorProduct.smul_tmul', smul_eq_mul]
theorem bilinEps_toEps (ψ : U →ₗ[k] V →ₗ[k] W) (u : U) (v : V) :
    bilinEps ψ (toEps k u) (toEps k v) = toEps k (ψ u v) := by simp
@[simp] theorem bilinEps_algMulBilin {A : Type*} [Ring A] [Algebra k A] (x y : EpsSpace k A) :
    bilinEps (algMulBilin k A) x y = x * y := by
  have h : bilinEps (algMulBilin k A) = LinearMap.mul (RatFunc k) (EpsSpace k A) :=
    epsSpace_hom_ext fun a ↦ epsSpace_hom_ext fun b ↦ by simp [toEps_apply]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

private noncomputable def epsTensorToBilin [FiniteDimensional k U] [FiniteDimensional k V] :
    Tensor3 (RatFunc k) (EpsSpace k (Module.Dual k U)) (EpsSpace k (Module.Dual k V))
        (EpsSpace k W) →ₗ[RatFunc k]
      EpsSpace k U →ₗ[RatFunc k] EpsSpace k V →ₗ[RatFunc k] EpsSpace k W :=
  tensorToBilin ∘ₗ mapTensor3 epsDualEquiv.toLinearMap epsDualEquiv.toLinearMap LinearMap.id

private lemma epsTensorToBilin_toEpsTensor3 [FiniteDimensional k U] [FiniteDimensional k V]
    (T : Tensor3 k (Module.Dual k U) (Module.Dual k V) W) :
    epsTensorToBilin (toEpsTensor3 T) = bilinEps (tensorToBilin T) :=
  epsSpace_hom_ext fun u ↦ epsSpace_hom_ext fun v ↦ by
    induction T using Tensor3.induction_on with
    | pure α β w =>
      rw [toEpsTensor3_pureTensor3, bilinEps_toEps, tensorToBilin_pureTensor3]
      simp only [epsTensorToBilin, LinearMap.comp_apply, mapTensor3_pureTensor3,
        LinearEquiv.coe_coe, LinearMap.id_apply, tensorToBilin_pureTensor3, toEps_apply,
        epsDualEquiv_tmul_tmul, one_mul]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
        RatFunc.smul_eq_C_mul, mul_one, mul_one, map_mul]
    | add T₁ T₂ ih₁ ih₂ =>
      have hadd : bilinEps (tensorToBilin (T₁ + T₂)) (toEps k u) (toEps k v) =
          bilinEps (tensorToBilin T₁) (toEps k u) (toEps k v) +
            bilinEps (tensorToBilin T₂) (toEps k u) (toEps k v) := by simp [TensorProduct.tmul_add]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hadd, ih₁, ih₂]

private lemma epsTensorToBilin_eq_baseChange [FiniteDimensional k U] [FiniteDimensional k V]
    (𝒯 : Tensor3 (RatFunc k) (EpsSpace k (Module.Dual k U)) (EpsSpace k (Module.Dual k V))
      (EpsSpace k W)) (u : U) (v : V) :
    epsTensorToBilin 𝒯 (toEps k u) (toEps k v) =
      ((LinearMap.applyₗ v) ∘ₗ (LinearMap.applyₗ u) ∘ₗ tensorToBilin).baseChange (RatFunc k)
        (epsTensor3Equiv 𝒯) := by
  let L₁ : EpsSpace k (Tensor3 k (Module.Dual k U) (Module.Dual k V) W) →ₗ[RatFunc k]
      EpsSpace k W :=
    ((LinearMap.applyₗ (toEps k v)) ∘ₗ (LinearMap.applyₗ (toEps k u)) ∘ₗ epsTensorToBilin) ∘ₗ
      epsTensor3Equiv.symm.toLinearMap
  let L₂ : EpsSpace k (Tensor3 k (Module.Dual k U) (Module.Dual k V) W) →ₗ[RatFunc k]
      EpsSpace k W :=
    ((LinearMap.applyₗ v) ∘ₗ (LinearMap.applyₗ u) ∘ₗ tensorToBilin).baseChange (RatFunc k)
  have hL : L₁ = L₂ := epsSpace_hom_ext fun T ↦ by
    have hT : epsTensor3Equiv.symm (toEps k T) = toEpsTensor3 T := by rw [toEpsTensor3_def]; rfl
    simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe, hT,
      epsTensorToBilin_toEpsTensor3, LinearMap.applyₗ_apply_apply, bilinEps_toEps,
      baseChange_toEps]
  simpa [L₁, L₂] using DFunLike.congr_fun hL (epsTensor3Equiv 𝒯)

/-- Bilinear evaluation characterization of `IsDegenerationOp` for operators of the form
`(epsTranspose ℱ, epsTranspose 𝒢, ℋ)` between structural tensors of bilinear maps. -/
theorem isDegenerationOp_bilinEquivTensor_iff
    [FiniteDimensional k U] [FiniteDimensional k V]
    [FiniteDimensional k U'] [FiniteDimensional k V'] [FiniteDimensional k W']
    {φ : U' →ₗ[k] V' →ₗ[k] W'} {ψ : U →ₗ[k] V →ₗ[k] W}
    {ℱ : EpsSpace k U' →ₗ[RatFunc k] EpsSpace k U} {𝒢 : EpsSpace k V' →ₗ[RatFunc k] EpsSpace k V}
    {ℋ : EpsSpace k W →ₗ[RatFunc k] EpsSpace k W'} :
    IsDegenerationOp (bilinEquivTensor φ) (bilinEquivTensor ψ)
        (epsTranspose ℱ) (epsTranspose 𝒢) ℋ ↔
      ∀ (x : U') (y : V'),
        HasLimitAtZero (ℋ (bilinEps ψ (ℱ (toEps k x)) (𝒢 (toEps k y)))) (φ x y) := by
  classical
  set 𝒯 := mapTensor3 (epsTranspose ℱ) (epsTranspose 𝒢) ℋ (toEpsTensor3 (bilinEquivTensor ψ))
  have h𝒯_eval (x : U') (y : V') :
      epsTensorToBilin 𝒯 (toEps k x) (toEps k y) =
        ℋ (bilinEps ψ (ℱ (toEps k x)) (𝒢 (toEps k y))) := by
    have hmap : mapTensor3 epsDualEquiv.toLinearMap epsDualEquiv.toLinearMap LinearMap.id 𝒯 =
        mapTensor3 (Module.Dual.transpose ℱ) (Module.Dual.transpose 𝒢) ℋ
          (mapTensor3 epsDualEquiv.toLinearMap epsDualEquiv.toLinearMap LinearMap.id
            (toEpsTensor3 (bilinEquivTensor ψ))) := by
      simp only [𝒯, mapTensor3_mapTensor3, LinearMap.id_comp, LinearMap.comp_id]
      congr 2 <;> ext Ψ <;> simp [epsTranspose_def]
    calc epsTensorToBilin 𝒯 (toEps k x) (toEps k y)
        = ℋ (epsTensorToBilin (toEpsTensor3 (bilinEquivTensor ψ))
            (ℱ (toEps k x)) (𝒢 (toEps k y))) := by
          change tensorToBilin _ _ _ = _; rw [hmap, tensorToBilin_mapTensor3_dualMap]; rfl
      _ = ℋ (bilinEps ψ (ℱ (toEps k x)) (𝒢 (toEps k y))) := by
          rw [epsTensorToBilin_toEpsTensor3, tensorToBilin_bilinEquivTensor]
  rw [isDegenerationOp_iff, hasTensorLimitAtZero_iff]
  refine ⟨fun hlim x y ↦ ?_, fun hxy ↦ ?_⟩
  · rw [← h𝒯_eval x y, epsTensorToBilin_eq_baseChange]
    simpa using hlim.baseChange ((LinearMap.applyₗ y) ∘ₗ (LinearMap.applyₗ x) ∘ₗ tensorToBilin)
  · let bU := Module.finBasis k U'; let bV := Module.finBasis k V'; let bW := Module.finBasis k W'
    let bT := (bU.dualBasis.tensorProduct bV.dualBasis).tensorProduct bW
    have hterm (i i' : Fin (Module.finrank k U')) (j j' : Fin (Module.finrank k V'))
        (l : Fin (Module.finrank k W')) :
        tensorToBilin (bT ((i', j'), l)) (bU i) (bV j) =
          (if i' = i ∧ j' = j then (1 : k) else 0) • bW l := by
      simp only [bT, Module.Basis.tensorProduct_apply, ← pureTensor3_def,
        tensorToBilin_pureTensor3, Module.Basis.dualBasis_apply_self]
      split_ifs with h₁ h₂ h₃ <;> simp_all
    obtain ⟨c, hc⟩ := exists_basis_coords_epsSpace bT (epsTensor3Equiv 𝒯)
    rw [hc, hasLimitAtZero_basis_sum_iff bT]
    have hslice (i : Fin (Module.finrank k U')) (j : Fin (Module.finrank k V')) :
        epsTensorToBilin 𝒯 (toEps k (bU i)) (toEps k (bV j)) =
          ∑ l : Fin (Module.finrank k W'), c ((i, j), l) • toEps k (bW l) := by
      rw [epsTensorToBilin_eq_baseChange, hc, map_sum, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, LinearMap.map_smul_of_tower, baseChange_toEps,
        LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hterm]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have hreg_ev (i : Fin (Module.finrank k U')) (j : Fin (Module.finrank k V')) :
        (∀ l, IsRegularAtZero (c ((i, j), l))) ∧
          φ (bU i) (bV j) = ∑ l, evalAtZero (c ((i, j), l)) • bW l := by
      have hij := hxy (bU i) (bV j)
      rwa [← h𝒯_eval, hslice, hasLimitAtZero_basis_sum_iff bW] at hij
    refine ⟨fun ⟨⟨i, j⟩, l⟩ ↦ (hreg_ev i j).1 l, tensorToBilin_bijective.injective ?_⟩
    rw [tensorToBilin_bilinEquivTensor]; refine bU.ext fun i ↦ bV.ext fun j ↦ ?_
    rw [(hreg_ev i j).2, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, map_smul, LinearMap.smul_apply, hterm]
    symm
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp

end EpsDualAndBilin

/-! ### Section 5: Algebraic degeneration, smoothable algebras, and curve specialization -/

section AlgDegeneration

universe u

variable {k : Type*} {V : Type u} {W V₁ V₂ W₁ W₂ : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]

/-- Change-of-basis action `(g · φ)(x, y) = g (φ (g⁻¹ x) (g⁻¹ y))` of `g : V ≃ₗ[k] V`. -/
def conjBilin (g : V ≃ₗ[k] V) (φ : V →ₗ[k] V →ₗ[k] V) : V →ₗ[k] V →ₗ[k] V :=
  (φ.compl₁₂ g.symm.toLinearMap g.symm.toLinearMap).compr₂ g.toLinearMap
theorem conjBilin_def (g : V ≃ₗ[k] V) (φ : V →ₗ[k] V →ₗ[k] V) :
    conjBilin g φ =
      (φ.compl₁₂ g.symm.toLinearMap g.symm.toLinearMap).compr₂ g.toLinearMap := by rfl
@[simp] theorem conjBilin_apply (g : V ≃ₗ[k] V) (φ : V →ₗ[k] V →ₗ[k] V) (x y : V) :
    conjBilin g φ x y = g (φ (g.symm x) (g.symm y)) := by rfl
@[simp] theorem conjBilin_refl (φ : V →ₗ[k] V →ₗ[k] V) :
    conjBilin (LinearEquiv.refl k V) φ = φ := by ext x y; simp
@[simp] theorem conjBilin_one (φ : V →ₗ[k] V →ₗ[k] V) :
    conjBilin (1 : V ≃ₗ[k] V) φ = φ := by ext x y; simp [LinearEquiv.one_eq_refl]
theorem conjBilin_trans (g₁ g₂ : V ≃ₗ[k] V) (φ : V →ₗ[k] V →ₗ[k] V) :
    conjBilin (g₁.trans g₂) φ = conjBilin g₂ (conjBilin g₁ φ) := by ext x y; simp
theorem conjBilin_mul (g₁ g₂ : V ≃ₗ[k] V) (φ : V →ₗ[k] V →ₗ[k] V) :
    conjBilin (g₁ * g₂) φ = conjBilin g₁ (conjBilin g₂ φ) := by
  rw [LinearEquiv.mul_eq_trans, conjBilin_trans]
private def pushBilinEquiv {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (e : A ≃ₗ[k] B) :
    (A →ₗ[k] A →ₗ[k] A) ≃ₗ[k] (B →ₗ[k] B →ₗ[k] B) where
  toFun ψ := (ψ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  map_add' _ _ := by ext x y; simp
  map_smul' _ _ := by ext x y; simp
  invFun φ := (φ.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap
  left_inv _ := by ext x y; simp
  right_inv _ := by ext x y; simp

/-- Nonassociative algebra isomorphism between bilinear maps `ψ` on `W` and `φ` on `V`. -/
def IsNonAssocIso (ψ : W →ₗ[k] W →ₗ[k] W) (φ : V →ₗ[k] V →ₗ[k] V) : Prop :=
  ∃ e : W ≃ₗ[k] V, ∀ x y, e (ψ x y) = φ (e x) (e y)
theorem isNonAssocIso_def (ψ : W →ₗ[k] W →ₗ[k] W) (φ : V →ₗ[k] V →ₗ[k] V) :
    IsNonAssocIso ψ φ ↔ ∃ e : W ≃ₗ[k] V, ∀ x y, e (ψ x y) = φ (e x) (e y) := Iff.rfl
theorem isNonAssocIso_same_iff {φ' φ : V →ₗ[k] V →ₗ[k] V} :
    IsNonAssocIso φ' φ ↔ ∃ g : V ≃ₗ[k] V, conjBilin g φ = φ' :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.symm, by ext x y; simp [← he]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.symm, fun x y ↦ by rw [← hg]; simp⟩⟩
theorem IsNonAssocIso.refl (φ : V →ₗ[k] V →ₗ[k] V) : IsNonAssocIso φ φ :=
  ⟨LinearEquiv.refl k V, fun _ _ ↦ rfl⟩
theorem IsNonAssocIso.symm {ψ : W →ₗ[k] W →ₗ[k] W} {φ : V →ₗ[k] V →ₗ[k] V}
    (h : IsNonAssocIso ψ φ) : IsNonAssocIso φ ψ := by
  rcases h with ⟨e, he⟩; exact ⟨e.symm, fun x y ↦ e.injective (by simp [he])⟩
theorem IsNonAssocIso.trans {ψ₁ : W₁ →ₗ[k] W₁ →ₗ[k] W₁} {ψ₂ : W₂ →ₗ[k] W₂ →ₗ[k] W₂}
    {φ : V →ₗ[k] V →ₗ[k] V} (h₁ : IsNonAssocIso ψ₁ ψ₂) (h₂ : IsNonAssocIso ψ₂ φ) :
    IsNonAssocIso ψ₁ φ := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun x y ↦ by simp [he₁, he₂]⟩
theorem IsNonAssocIso.isEquivalent_bilinEquivTensor [FiniteDimensional k V] [FiniteDimensional k W]
    {ψ : W →ₗ[k] W →ₗ[k] W} {φ : V →ₗ[k] V →ₗ[k] V} (h : IsNonAssocIso ψ φ) :
    IsEquivalent (bilinEquivTensor ψ) (bilinEquivTensor φ) := by
  rcases h with ⟨e, he⟩
  have hψ : ψ = (φ.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap := by
    ext x y; exact e.eq_symm_apply.2 (he x y)
  have heq : equivTensor3 e.dualMap e.dualMap e.symm (bilinEquivTensor φ) = bilinEquivTensor ψ := by
    rw [equivTensor3_apply, show e.dualMap.toLinearMap = Module.Dual.transpose e.toLinearMap by rfl,
      mapTensor3_dualMap_bilinEquivTensor, ← hψ]
  exact heq ▸ IsEquivalent.of_equivTensor3 e.dualMap e.dualMap e.symm (bilinEquivTensor φ)

/-- Algebraic degeneration `ψ ⊴_a φ`: `ψ` is isomorphic via some `e : W ≃ₗ[k] V` to an element of
the Zariski closure of the `conjBilin`-orbit of `φ`. -/
def IsAlgDegeneration (ψ : W →ₗ[k] W →ₗ[k] W) (φ : V →ₗ[k] V →ₗ[k] V) : Prop :=
  ∃ e : W ≃ₗ[k] V, (ψ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap ∈
    vecZariskiClosure k (Set.range fun g : V ≃ₗ[k] V ↦ conjBilin g φ)
theorem isAlgDegeneration_def (ψ : W →ₗ[k] W →ₗ[k] W) (φ : V →ₗ[k] V →ₗ[k] V) :
    IsAlgDegeneration ψ φ ↔
      ∃ e : W ≃ₗ[k] V, (ψ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap ∈
        vecZariskiClosure k (Set.range fun g : V ≃ₗ[k] V ↦ conjBilin g φ) := Iff.rfl
@[simp] theorem isAlgDegeneration_same_iff {φ' φ : V →ₗ[k] V →ₗ[k] V} :
    IsAlgDegeneration φ' φ ↔
      φ' ∈ vecZariskiClosure k (Set.range fun g : V ≃ₗ[k] V ↦ conjBilin g φ) := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ ⟨LinearEquiv.refl k V, by simpa using h⟩⟩
  have himg := image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap
    (pushBilinEquiv e.symm).toLinearMap (Set.range fun g : V ≃ₗ[k] V ↦ conjBilin g φ)
    ⟨pushBilinEquiv e φ', he, rfl⟩
  have hinv : pushBilinEquiv e.symm (pushBilinEquiv e φ') = φ' := by ext x y; simp [pushBilinEquiv]
  rw [LinearEquiv.coe_coe, hinv] at himg
  refine vecZariskiClosure_mono ?_ himg; rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨e.symm * g, by ext x y; simp [pushBilinEquiv, conjBilin_mul]⟩
theorem IsAlgDegeneration.refl (φ : V →ₗ[k] V →ₗ[k] V) : IsAlgDegeneration φ φ :=
  isAlgDegeneration_same_iff.2 (subset_vecZariskiClosure _ ⟨1, conjBilin_one φ⟩)
theorem IsNonAssocIso.isAlgDegeneration_left {ψ₁ : W₁ →ₗ[k] W₁ →ₗ[k] W₁}
    {ψ₂ : W₂ →ₗ[k] W₂ →ₗ[k] W₂} {φ : V →ₗ[k] V →ₗ[k] V}
    (h : IsNonAssocIso ψ₁ ψ₂) (hd : IsAlgDegeneration ψ₂ φ) : IsAlgDegeneration ψ₁ φ := by
  rcases h with ⟨e₁, he₁⟩; rcases hd with ⟨e₂, he₂⟩
  refine ⟨e₁.trans e₂, ?_⟩; convert he₂ using 1; ext x y; simp [he₁]
theorem IsNonAssocIso.isAlgDegeneration_right {ψ : W →ₗ[k] W →ₗ[k] W}
    {φ₁ : V₁ →ₗ[k] V₁ →ₗ[k] V₁} {φ₂ : V₂ →ₗ[k] V₂ →ₗ[k] V₂}
    (h : IsNonAssocIso φ₁ φ₂) (hd : IsAlgDegeneration ψ φ₁) : IsAlgDegeneration ψ φ₂ := by
  rcases h with ⟨f, hf⟩; rcases hd with ⟨e, he⟩; refine ⟨e.trans f, ?_⟩
  have himg := image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap
    (pushBilinEquiv f).toLinearMap (Set.range fun g : V₁ ≃ₗ[k] V₁ ↦ conjBilin g φ₁)
    ⟨pushBilinEquiv e ψ, he, rfl⟩
  have hcomp : pushBilinEquiv f (pushBilinEquiv e ψ) =
      (ψ.compl₁₂ (e.trans f).symm.toLinearMap (e.trans f).symm.toLinearMap).compr₂
        (e.trans f).toLinearMap := by ext x y; simp [pushBilinEquiv]
  rw [LinearEquiv.coe_coe, hcomp] at himg; refine vecZariskiClosure_mono ?_ himg
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨f.symm.trans (g.trans f), by ext x y; simp [pushBilinEquiv, ← hf]⟩
theorem IsAlgDegeneration.trans {ψ₁ : W₁ →ₗ[k] W₁ →ₗ[k] W₁} {ψ₂ : W₂ →ₗ[k] W₂ →ₗ[k] W₂}
    {φ : V →ₗ[k] V →ₗ[k] V} (h₁ : IsAlgDegeneration ψ₁ ψ₂) (h₂ : IsAlgDegeneration ψ₂ φ) :
    IsAlgDegeneration ψ₁ φ := by
  rcases h₂ with ⟨e₂, he₂⟩; set φ₂ : V →ₗ[k] V →ₗ[k] V := pushBilinEquiv e₂ ψ₂
  have hiso : IsNonAssocIso ψ₂ φ₂ := ⟨e₂, fun x y ↦ by simp [φ₂, pushBilinEquiv]⟩
  rcases hiso.isAlgDegeneration_right h₁ with ⟨e₁, he₁⟩; refine ⟨e₁, ?_⟩
  have hcl := vecZariskiClosure_mono (S := Set.range fun g : V ≃ₗ[k] V ↦ conjBilin g φ₂)
    (T := vecZariskiClosure k (Set.range fun g : V ≃ₗ[k] V ↦ conjBilin g φ)) (by
      rintro _ ⟨g, rfl⟩
      exact isAlgDegeneration_same_iff.1 ((isNonAssocIso_same_iff.2 ⟨g, rfl⟩).isAlgDegeneration_left
        (isAlgDegeneration_same_iff.2 he₂))) he₁
  rwa [vecZariskiClosure_idem] at hcl
theorem IsAlgDegeneration.isDegeneration [FiniteDimensional k V] [FiniteDimensional k W]
    {ψ : W →ₗ[k] W →ₗ[k] W} {φ : V →ₗ[k] V →ₗ[k] V} (h : IsAlgDegeneration ψ φ) :
    IsDegeneration (bilinEquivTensor ψ) (bilinEquivTensor φ) := by
  rcases h with ⟨e, he⟩
  set φ' := (ψ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  have hiso : IsNonAssocIso ψ φ' := ⟨e, fun x y ↦ by simp [φ']⟩
  refine hiso.isEquivalent_bilinEquivTensor.isDegeneration_left ?_; rw [isDegeneration_iff]
  refine vecZariskiClosure_mono ?_ (image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap
    (bilinEquivTensor : (V →ₗ[k] V →ₗ[k] V) ≃ₗ[k] _).toLinearMap _ ⟨φ', he, rfl⟩)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; dsimp only; rw [LinearEquiv.coe_coe, conjBilin_def,
    ← mapTensor3_dualMap_bilinEquivTensor]
  exact isRestriction_iff.2 ⟨_, _, _, rfl⟩

/-- Associativity predicate `φ (φ x y) z = φ x (φ y z)` for a bilinear map `φ` on `V`. -/
def IsAssocBilin (φ : V →ₗ[k] V →ₗ[k] V) : Prop := ∀ x y z : V, φ (φ x y) z = φ x (φ y z)
theorem isAssocBilin_def (φ : V →ₗ[k] V →ₗ[k] V) :
    IsAssocBilin φ ↔ ∀ x y z : V, φ (φ x y) z = φ x (φ y z) := Iff.rfl

/-- Commutativity predicate `φ x y = φ y x` for a bilinear map `φ` on `V`. -/
def IsCommBilin (φ : V →ₗ[k] V →ₗ[k] V) : Prop := ∀ x y : V, φ x y = φ y x
theorem isCommBilin_def (φ : V →ₗ[k] V →ₗ[k] V) :
    IsCommBilin φ ↔ ∀ x y : V, φ x y = φ y x := Iff.rfl
theorem vecZariskiClosure_isClosed_isCommBilin :
    (vecZariskiClosure k).IsClosed {φ : V →ₗ[k] V →ₗ[k] V | IsCommBilin φ} := by
  refine ClosureOperator.isClosed_iff_closure_le.2 fun φ hφ x y ↦ sub_eq_zero.1 ?_
  let L : (V →ₗ[k] V →ₗ[k] V) →ₗ[k] V :=
    { toFun := fun ψ ↦ ψ x y - ψ y x, map_add' := fun _ _ ↦ by simp [add_sub_add_comm],
      map_smul' := fun _ _ ↦ by simp [smul_sub] }
  have hsub : {ψ : V →ₗ[k] V →ₗ[k] V | IsCommBilin ψ} ⊆ LinearMap.ker L :=
    fun _ hψ ↦ LinearMap.mem_ker.2 (sub_eq_zero.2 (hψ x y))
  exact LinearMap.mem_ker.1 ((vecZariskiClosure_isClosed_ker L).closure_le_iff.2 hsub hφ)
private noncomputable def bilinCoordEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I k V) : (V →ₗ[k] V →ₗ[k] V) ≃ₗ[k] (I × I × I → k) where
  toFun φ p := b.repr (φ (b p.1) (b p.2.1)) p.2.2
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp
  invFun c := b.constr k fun i ↦ b.constr k fun j ↦ ∑ l : I, c (i, j, l) • b l
  left_inv φ := b.ext fun i ↦ b.ext fun j ↦ by simp only [Module.Basis.constr_basis, b.sum_repr]
  right_inv c := by
    ext ⟨i, j, l⟩
    change b.coord l ((b.constr k fun i' ↦ b.constr k fun j' ↦ ∑ l' : I, c (i', j', l') • b l')
      (b i) (b j)) = c (i, j, l)
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
theorem vecZariskiClosure_isClosed_isAssocBilin [FiniteDimensional k V] :
    (vecZariskiClosure k).IsClosed {φ : V →ₗ[k] V →ₗ[k] V | IsAssocBilin φ} := by
  classical
  let b := Module.finBasis k V; let I := Fin (Module.finrank k V); let e := bilinCoordEquiv b
  rw [vecZariskiClosure_isClosed_iff_linearEquiv e]
  let gens : Set (MvPolynomial (I × I × I) k) := Set.range fun q : I × I × I × I ↦
    (∑ s : I, MvPolynomial.X (q.1, q.2.1, s) * MvPolynomial.X (s, q.2.2.1, q.2.2.2)) -
      ∑ s : I, MvPolynomial.X (q.2.1, q.2.2.1, s) * MvPolynomial.X (q.1, s, q.2.2.2)
  have hbasis (φ : V →ₗ[k] V →ₗ[k] V) : IsAssocBilin φ ↔ ∀ i j l m : I,
      (∑ s : I, e φ (i, j, s) * e φ (s, l, m)) = ∑ s : I, e φ (j, l, s) * e φ (i, s, m) := by
    rw [show (IsAssocBilin φ ↔ ∀ i j l : I, φ (φ (b i) (b j)) (b l) = φ (b i) (φ (b j) (b l))) from
      ⟨fun h i j l ↦ h _ _ _, fun h x y z ↦ by
        rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]⟩]
    have hexp (i j l m : I) :
        b.coord m (φ (φ (b i) (b j)) (b l)) = ∑ s : I, e φ (i, j, s) * e φ (s, l, m) ∧
          b.coord m (φ (b i) (φ (b j) (b l))) = ∑ s : I, e φ (j, l, s) * e φ (i, s, m) :=
      ⟨by conv_lhs => rw [← b.sum_repr (φ (b i) (b j))]
          rw [map_sum, LinearMap.sum_apply, map_sum]
          simp [e, bilinCoordEquiv, Module.Basis.coord_apply]; rfl,
       by conv_lhs => rw [← b.sum_repr (φ (b j) (b l))]
          rw [map_sum, map_sum]; simp [e, bilinCoordEquiv, Module.Basis.coord_apply]; rfl⟩
    exact ⟨fun h i j l m ↦ by rw [← (hexp i j l m).1, ← (hexp i j l m).2, h i j l],
      fun h i j l ↦ b.repr.injective <| Finsupp.ext fun m ↦ by
        change b.coord m _ = b.coord m _; rw [(hexp i j l m).1, (hexp i j l m).2, h i j l m]⟩
  suffices hEq : e '' {φ : V →ₗ[k] V →ₗ[k] V | IsAssocBilin φ} =
      MvPolynomial.zeroLocus k (Ideal.span gens) from
    hEq ▸ MvPolynomial.zariskiClosure_isClosed_zeroLocus (Ideal.span gens)
  rw [MvPolynomial.zeroLocus_span]; ext c; constructor
  · rintro ⟨φ, hφ, rfl⟩ _ ⟨⟨i, j, l, m⟩, rfl⟩; simp [(hbasis φ).1 hφ i j l m]
  · intro hc; refine ⟨e.symm c, (hbasis (e.symm c)).2 fun i j l m ↦ ?_, e.apply_symm_apply c⟩
    have hci := hc _ ⟨(i, j, l, m), rfl⟩; rw [e.apply_symm_apply]; simpa [sub_eq_zero] using hci
theorem IsAlgDegeneration.isAssocBilin [FiniteDimensional k V]
    {ψ : W →ₗ[k] W →ₗ[k] W} {φ : V →ₗ[k] V →ₗ[k] V}
    (hd : IsAlgDegeneration ψ φ) (hφ : IsAssocBilin φ) : IsAssocBilin ψ := by
  rcases hd with ⟨e, he⟩
  have hcl := vecZariskiClosure_isClosed_isAssocBilin.closure_le_iff.2
    (by rintro _ ⟨g, rfl⟩ x y z; simp [hφ (g.symm x) (g.symm y) (g.symm z)]) he
  exact fun x y z ↦ e.injective (by simpa using hcl (e x) (e y) (e z))
theorem IsAlgDegeneration.isCommBilin {ψ : W →ₗ[k] W →ₗ[k] W} {φ : V →ₗ[k] V →ₗ[k] V}
    (hd : IsAlgDegeneration ψ φ) (hφ : IsCommBilin φ) : IsCommBilin ψ := by
  rcases hd with ⟨e, he⟩
  have hcl := vecZariskiClosure_isClosed_isCommBilin.closure_le_iff.2
    (by rintro _ ⟨g, rfl⟩ x y; simp [hφ (g.symm x) (g.symm y)]) he
  exact fun x y ↦ e.injective (by simpa using hcl (e x) (e y))

/-- A bilinear map `φ` on `V` is smoothable if it is unital and `φ ⊴_a piMulBilin k (finrank k V)`
(which forces `V` to be finite-dimensional via the `IsAlgDegeneration` linear equivalence). -/
def IsSmoothableBilin (φ : V →ₗ[k] V →ₗ[k] V) : Prop :=
  IsUnitalBilin φ ∧ IsAlgDegeneration φ (piMulBilin k (Module.finrank k V))
theorem isSmoothableBilin_def (φ : V →ₗ[k] V →ₗ[k] V) :
    IsSmoothableBilin φ ↔
      IsUnitalBilin φ ∧ IsAlgDegeneration φ (piMulBilin k (Module.finrank k V)) := Iff.rfl
theorem IsSmoothableBilin.finiteDimensional {φ : V →ₗ[k] V →ₗ[k] V} (h : IsSmoothableBilin φ) :
    FiniteDimensional k V := let ⟨e, _⟩ := h.2; Module.Finite.equiv e.symm

variable (k) in
/-- A unital associative `k`-algebra `A` is smoothable if
`algMulBilin k A ⊴_a piMulBilin k (Module.finrank k A)` (which forces `FiniteDimensional k A`). -/
def IsSmoothableAlgebra (A : Type*) [Ring A] [Algebra k A] : Prop :=
  IsAlgDegeneration (algMulBilin k A) (piMulBilin k (Module.finrank k A))
variable (k) in
theorem isSmoothableAlgebra_def (A : Type*) [Ring A] [Algebra k A] :
    IsSmoothableAlgebra k A ↔
      IsAlgDegeneration (algMulBilin k A) (piMulBilin k (Module.finrank k A)) := Iff.rfl
theorem IsSmoothableAlgebra.finiteDimensional {A : Type*} [Ring A] [Algebra k A]
    (h : IsSmoothableAlgebra k A) : FiniteDimensional k A :=
  let ⟨e, _⟩ := h; Module.Finite.equiv e.symm
theorem IsSmoothableBilin.isAssocBilin {φ : V →ₗ[k] V →ₗ[k] V}
    (h : IsSmoothableBilin φ) : IsAssocBilin φ :=
  have := h.finiteDimensional; h.2.isAssocBilin fun _ _ _ ↦ by simp [mul_assoc]
theorem IsSmoothableBilin.isCommBilin {φ : V →ₗ[k] V →ₗ[k] V}
    (h : IsSmoothableBilin φ) : IsCommBilin φ := h.2.isCommBilin fun _ _ ↦ by simp [mul_comm]
theorem IsSmoothableAlgebra.isSmoothableBilin {A : Type*} [Ring A] [Algebra k A]
    (h : IsSmoothableAlgebra k A) : IsSmoothableBilin (algMulBilin k A) :=
  ⟨algMulBilin_def k A ▸ isUnitalBilin_mul, h⟩
theorem IsSmoothableAlgebra.mul_comm {A : Type*} [Ring A] [Algebra k A]
    (h : IsSmoothableAlgebra k A) (a b : A) : a * b = b * a := by
  simpa using h.isSmoothableBilin.isCommBilin a b
theorem IsSmoothableBilin.exists_isSmoothableAlgebra
    {φ : V →ₗ[k] V →ₗ[k] V} (hφ : IsSmoothableBilin φ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : FiniteDimensional k A),
      IsSmoothableAlgebra k A ∧ IsNonAssocIso φ (algMulBilin k A) := by
  have := hφ.finiteDimensional
  rcases (isUnitalBilin_def φ).1 hφ.1 with ⟨e, he⟩
  let instR : CommRing V :=
    { ‹AddCommGroup V› with
      mul := fun x y ↦ φ x y, left_distrib := fun a b c ↦ map_add (φ a) b c,
      right_distrib := fun a b c ↦ show φ (a + b) c = φ a c + φ b c by
        rw [map_add, LinearMap.add_apply],
      zero_mul := fun a ↦ show φ 0 a = 0 by rw [map_zero, LinearMap.zero_apply],
      mul_zero := fun a ↦ map_zero (φ a), mul_assoc := hφ.isAssocBilin, one := e,
      one_mul := fun a ↦ ((isUnitalBilinWith_def φ e).1 he a).1,
      mul_one := fun a ↦ ((isUnitalBilinWith_def φ e).1 he a).2, mul_comm := hφ.isCommBilin }
  let instA : Algebra k V := Algebra.ofModule (fun r x y ↦ show φ (r • x) y = r • φ x y by simp)
    (fun r x y ↦ show φ x (r • y) = r • φ x y by simp)
  have heq : @algMulBilin k _ V instR.toNonUnitalNonAssocSemiring _ _ _ = φ := by
    ext x y; rw [@algMulBilin_apply k _ V instR.toNonUnitalNonAssocSemiring _ _ _]; rfl
  refine ⟨V, instR, instA, ‹FiniteDimensional k V›, ?_, ⟨LinearEquiv.refl k V, fun x y ↦ ?_⟩⟩
  · change IsAlgDegeneration (@algMulBilin k _ V instR.toNonUnitalNonAssocSemiring _ _ _) _
    rw [heq]; exact hφ.2
  · change φ x y = @algMulBilin k _ V instR.toNonUnitalNonAssocSemiring _ _ _ x y; rw [heq]

/-- **Curve Specialization for Algebraic Degeneration (same space)**: over an infinite field `k`
and finite-dimensional `V`, if `ℱ⁻¹ (φ (ℱ x) (ℱ y))` has limit `φ' x y` at `ε = 0` for some
`ℱ : EpsSpace k V ≃ₗ[RatFunc k] EpsSpace k V` and all `x, y : V`, then `φ' ⊴_a φ`. -/
theorem isAlgDegeneration_of_exists_epsEquiv [Infinite k] [FiniteDimensional k V]
    {φ' φ : V →ₗ[k] V →ₗ[k] V} (h : ∃ ℱ : EpsSpace k V ≃ₗ[RatFunc k] EpsSpace k V,
      ∀ x y : V, HasLimitAtZero (ℱ.symm (bilinEps φ (ℱ (toEps k x)) (ℱ (toEps k y)))) (φ' x y)) :
    IsAlgDegeneration φ' φ := by
  classical
  obtain ⟨ℱ, hℱ⟩ := h; rw [isAlgDegeneration_same_iff]
  let b := Module.finBasis k V; let I := Fin (Module.finrank k V)
  let b' := b.baseChange (RatFunc k); let e := bilinCoordEquiv b
  rw [mem_vecZariskiClosure_iff_linearEquiv e]
  let A := LinearMap.toMatrix b' b' ℱ.toLinearMap
  let B := LinearMap.toMatrix b' b' ℱ.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix_comp b' b' b', LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix_comp b' b' b', LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  let x : (I × I) ⊕ (I × I) → RatFunc k := Sum.elim (Function.uncurry A) (Function.uncurry B)
  let c : I × I × I → RatFunc k := fun p ↦
    ∑ u : I, ∑ v : I, ∑ w : I, B p.2.2 w * A u p.1 * A v p.2.1 * RatFunc.C (e φ (u, v, w))
  have hexp (i j : I) : ℱ.symm (bilinEps φ (ℱ (toEps k (b i))) (ℱ (toEps k (b j)))) =
      ∑ l : I, c (i, j, l) • toEps k (b l) := by
    have hF (m : I) : ℱ (toEps k (b m)) = ∑ u : I, A u m ⊗ₜ[k] b u := by
      have hA : A = Matrix.of fun u m ↦ A u m := by ext; rfl
      rw [← LinearEquiv.coe_toLinearMap, ← Matrix.toLin_toMatrix b' b' ℱ.toLinearMap]
      have h0 := toLin_baseChange_of_toEps b b (fun u m ↦ A u m) m; rwa [← hA] at h0
    have hB (w : I) : ℱ.symm (toEps k (b w)) = ∑ l : I, B l w • toEps k (b l) := by
      have hBm : B = Matrix.of fun l w ↦ B l w := by ext; rfl
      rw [← LinearEquiv.coe_toLinearMap, ← Matrix.toLin_toMatrix b' b' ℱ.symm.toLinearMap]
      have h0 := toLin_baseChange_of_toEps b b (fun l w ↦ B l w) w; rw [← hBm] at h0; rw [h0]
      exact Finset.sum_congr rfl fun l _ ↦ (smul_toEps (B l w) (b l)).symm
    have hφuv (u v : I) :
        toEps k (φ (b u) (b v)) = ∑ w : I, RatFunc.C (e φ (u, v, w)) • toEps k (b w) := by
      conv_lhs => rw [← b.sum_repr (φ (b u) (b v))]
      rw [map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [LinearMap.map_smul, smul_toEps, toEps_apply, TensorProduct.smul_tmul',
        RatFunc.smul_eq_C_mul, mul_one]; rfl
    rw [hF i, map_sum, LinearMap.sum_apply, map_sum]
    simp only [hF j, map_sum, bilinEps_tmul, hφuv, Finset.smul_sum, map_smul, hB, smul_smul, c,
      Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; congr 1; ring
  have hc_lim (i j : I) : (∀ l, IsRegularAtZero (c (i, j, l))) ∧
      φ' (b i) (b j) = ∑ l, evalAtZero (c (i, j, l)) • b l := by
    have hij := hℱ (b i) (b j); rwa [hexp i j, hasLimitAtZero_basis_sum_iff b] at hij
  have hc_reg : ∀ p : I × I × I, IsRegularAtZero (c p) := fun ⟨i, j, l⟩ ↦ (hc_lim i j).1 l
  have hc_ev : ∀ p : I × I × I, evalAtZero (c p) = e φ' p := fun ⟨i, j, l⟩ ↦ by
    have hr := congrArg (b.coord l) (hc_lim i j).2
    simp [Module.Basis.coord_apply, Finsupp.single_apply] at hr
    change evalAtZero (c (i, j, l)) = b.repr (φ' (b i) (b j)) l; exact hr.symm
  refine mem_zariskiClosure_of_ratFunc_curve hc_reg hc_ev (x := x) fun t hxt ↦ ?_
  have hA_reg (i j : I) : IsRegularAt t (A i j) := hxt (Sum.inl (i, j))
  have hB_reg (i j : I) : IsRegularAt t (B i j) := hxt (Sum.inr (i, j))
  let At : Matrix I I k := Matrix.of fun i j ↦ evalAt t (A i j)
  let Bt : Matrix I I k := Matrix.of fun i j ↦ evalAt t (B i j)
  have hmul_ev (M₁ M₂ : Matrix I I (RatFunc k)) (h₁ : ∀ i j, IsRegularAt t (M₁ i j))
      (h₂ : ∀ i j, IsRegularAt t (M₂ i j)) (hM : M₁ * M₂ = 1) :
      (Matrix.of fun i j ↦ evalAt t (M₁ i j)) * (Matrix.of fun i j ↦ evalAt t (M₂ i j)) = 1 := by
    ext i j; have hij := congrArg (fun M ↦ evalAt t (M i j)) hM
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at hij ⊢
    rw [evalAt_sum Finset.univ fun s _ ↦ (h₁ i s).mul (h₂ s j)] at hij
    have h1 : evalAt t (if i = j then (1 : RatFunc k) else 0) = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [h1] at hij; rw [← hij]
    exact Finset.sum_congr rfl fun s _ ↦ (evalAt_mul (h₁ i s) (h₂ s j)).symm
  let gt : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (Matrix.toLin b b Bt) (Matrix.toLin b b At)
    (by rw [← Matrix.toLin_mul b b b, hmul_ev B A hB_reg hA_reg hBA, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul b b b, hmul_ev A B hA_reg hB_reg hAB, Matrix.toLin_one])
  have hc_t (p : I × I × I) : IsRegularAt t (c p) ∧ evalAt t (c p) = e (conjBilin gt φ) p := by
    rcases p with ⟨i, j, l⟩
    have hterm_reg (u v w : I) :
        IsRegularAt t (B l w * A u i * A v j * RatFunc.C (e φ (u, v, w))) :=
      (((hB_reg l w).mul (hA_reg u i)).mul (hA_reg v j)).mul (isRegularAt_C t _)
    refine ⟨isRegularAt_sum Finset.univ fun u _ ↦ isRegularAt_sum Finset.univ fun v _ ↦
      isRegularAt_sum Finset.univ fun w _ ↦ hterm_reg u v w, ?_⟩
    simp only [c]; rw [evalAt_sum Finset.univ fun u _ ↦ isRegularAt_sum Finset.univ fun v _ ↦
      isRegularAt_sum Finset.univ fun w _ ↦ hterm_reg u v w]
    change _ = b.coord l ((Matrix.toLin b b Bt)
      (φ (Matrix.toLin b b At (b i)) (Matrix.toLin b b At (b j))))
    conv_rhs => rw [Matrix.toLin_self b b At i, map_sum, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [evalAt_sum Finset.univ fun v _ ↦ isRegularAt_sum Finset.univ fun w _ ↦ hterm_reg u v w]
    conv_rhs => rw [LinearMap.map_smul, LinearMap.smul_apply, map_smul, map_smul,
      Matrix.toLin_self b b At j, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [evalAt_sum Finset.univ fun w _ ↦ hterm_reg u v w]
    conv_rhs => rw [map_smul, map_smul, map_smul, ← b.sum_repr (φ (b u) (b v)), map_sum, map_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [evalAt_mul (((hB_reg l w).mul (hA_reg u i)).mul (hA_reg v j)) (isRegularAt_C t _),
      evalAt_mul ((hB_reg l w).mul (hA_reg u i)) (hA_reg v j),
      evalAt_mul (hB_reg l w) (hA_reg u i), evalAt_C]
    simp only [map_smul, Matrix.toLin_self, map_sum, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, At, Bt, Matrix.of_apply]
    change _ = evalAt t (A u i) * (evalAt t (A v j) * (e φ (u, v, w) * evalAt t (B l w))); ring
  exact ⟨fun p ↦ (hc_t p).1, ⟨conjBilin gt φ, ⟨gt, rfl⟩, funext fun p ↦ ((hc_t p).2).symm⟩⟩

/-- **Curve Specialization for Algebraic Degeneration (two spaces)**: over an infinite field `k`
and finite-dimensional `V, W`, if `ℱ⁻¹ (φ (ℱ x) (ℱ y))` has limit `ψ x y` at `ε = 0` for some
`ℱ : EpsSpace k W ≃ₗ[RatFunc k] EpsSpace k V` and all `x, y : W`, then `ψ ⊴_a φ`. -/
theorem isAlgDegeneration_of_exists_epsLinearEquiv [Infinite k] [FiniteDimensional k V]
    [FiniteDimensional k W] {ψ : W →ₗ[k] W →ₗ[k] W} {φ : V →ₗ[k] V →ₗ[k] V}
    (h : ∃ ℱ : EpsSpace k W ≃ₗ[RatFunc k] EpsSpace k V,
      ∀ x y : W, HasLimitAtZero (ℱ.symm (bilinEps φ (ℱ (toEps k x)) (ℱ (toEps k y)))) (ψ x y)) :
    IsAlgDegeneration ψ φ := by
  obtain ⟨ℱ, hℱ⟩ := h
  have hdim : Module.finrank k W = Module.finrank k V := by
    have h₁ := Module.finrank_eq_card_basis ((Module.finBasis k W).baseChange (RatFunc k))
    have h₂ := Module.finrank_eq_card_basis ((Module.finBasis k V).baseChange (RatFunc k))
    simp only [Fintype.card_fin] at h₁ h₂; exact h₁.symm.trans (ℱ.finrank_eq.trans h₂)
  let e : W ≃ₗ[k] V := LinearEquiv.ofFinrankEq W V hdim
  let eε : EpsSpace k W ≃ₗ[RatFunc k] EpsSpace k V := e.baseChange k (RatFunc k) W V
  let φ' : V →ₗ[k] V →ₗ[k] V :=
    (ψ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  have hφ' : IsAlgDegeneration φ' φ := by
    refine isAlgDegeneration_of_exists_epsEquiv ⟨eε.symm.trans ℱ, fun x y ↦ ?_⟩
    have he₁ (z : V) : (eε.symm.trans ℱ) (toEps k z) = ℱ (toEps k (e.symm z)) := by
      simp [eε, toEps_apply]
    have he₂ (z : EpsSpace k V) :
        (eε.symm.trans ℱ).symm z = e.toLinearMap.baseChange (RatFunc k) (ℱ.symm z) := rfl
    rw [he₁ x, he₁ y, he₂]; exact (hℱ (e.symm x) (e.symm y)).baseChange e.toLinearMap
  exact IsNonAssocIso.isAlgDegeneration_left ⟨e, fun x y ↦ by simp [φ']⟩ hφ'

/-- Tensor degeneration of bilinear maps witnessed by `(epsTranspose ℱ, epsTranspose ℱ, ℱ⁻¹)`
implies algebraic degeneration over an infinite field. -/
theorem isAlgDegeneration_of_isDegenerationOp_epsTranspose_symm [Infinite k]
    [FiniteDimensional k V] [FiniteDimensional k W] {ψ : W →ₗ[k] W →ₗ[k] W}
    {φ : V →ₗ[k] V →ₗ[k] V} (ℱ : EpsSpace k W ≃ₗ[RatFunc k] EpsSpace k V)
    (h : IsDegenerationOp (bilinEquivTensor ψ) (bilinEquivTensor φ)
      (epsTranspose ℱ.toLinearMap) (epsTranspose ℱ.toLinearMap) ℱ.symm.toLinearMap) :
    IsAlgDegeneration ψ φ :=
  isAlgDegeneration_of_exists_epsLinearEquiv ⟨ℱ, isDegenerationOp_bilinEquivTensor_iff.mp h⟩

end AlgDegeneration
end Papers.arxiv_1606_04253
