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

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Papers.arxiv_1606_04253.Degeneration

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Degenerations of Associative Algebras, Minimal Border Rank, and Binding Tensors

This module formalizes Sections 3.1–3.3 of Bläser and Lysikov (`arXiv:1606.04253v1`), establishing
the equivalence between Strassen tensor degeneration and algebraic degeneration onto associative
unital algebras, characterizing unital bilinear maps of minimal border rank as multiplications in
smoothable commutative algebras, and extending this characterization to binding tensors of format
`n × n × n`.

## Main declarations

* `Papers.arxiv_1606_04253.isotropyGroup`, `Papers.arxiv_1606_04253.epsIsotropyGroup`,
  `Papers.arxiv_1606_04253.epsPerturbGroup`, `Papers.arxiv_1606_04253.DegenerationOp`:
  isotropy groups `Γ(T)` and `Γ^ε(T)`, the `id + O(ε)` perturbation group `E(V₁, V₂, V₃)`, and
  their actions on degeneration operators (`IsDegenerationOp.act_isotropyGroup`,
  `IsDegenerationOp.act_epsPerturbGroup`, `IsDegenerationOp.act_epsIsotropyGroup`, and `MulAction`
  instances).
* `Papers.arxiv_1606_04253.unitMulLeftEquiv`, `Papers.arxiv_1606_04253.unitMulRightEquiv`,
  `Papers.arxiv_1606_04253.epsTransposeEquiv`, `Papers.arxiv_1606_04253.sandwichIsotropy`,
  `Papers.arxiv_1606_04253.epsSandwichIsotropy`: left/right unit multiplication equivalences and
  sandwiching elements of `Γ(A)` and `Γ^ε(A)`.
* `Papers.arxiv_1606_04253.isDegeneration_algTensor_iff_isAlgDegeneration`,
  `Papers.arxiv_1606_04253.isDegeneration_algTensor_iff_isAlgDegeneration_of_finrank_eq`,
  `Papers.arxiv_1606_04253.isNonAssocIso_of_isEquivalent_algTensor`:
  equivalence of tensor degeneration `φ ⊴ A` and algebraic degeneration `φ ⊴_a A` for unital
  bilinear maps `φ` and finite-dimensional associative unital algebras `A` over algebraically
  closed fields, plus isomorphism of unital bilinear maps whose structure tensors are equivalent
  to `algTensor k A` over arbitrary fields.
* `Papers.arxiv_1606_04253.hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin`,
  `Papers.arxiv_1606_04253.hasMinimalBorderRank_bilinEquivTensor_iff_exists_smoothableAlgebra`:
  characterization of unital bilinear maps of minimal border rank via smoothable algebras.
* `Papers.arxiv_1606_04253.IsBindingOfFormat`, `Papers.arxiv_1606_04253.IsBinding`,
  `Papers.arxiv_1606_04253.sliceEquiv₁`, `Papers.arxiv_1606_04253.sliceEquiv₂`,
  `Papers.arxiv_1606_04253.unitalBilinOfFullRankSlices`,
  `Papers.arxiv_1606_04253.IsBinding.exists_isEquivalent_unitalBilin`,
  `Papers.arxiv_1606_04253.IsBinding.hasMinimalBorderRank_iff_exists_smoothableBilin`,
  `Papers.arxiv_1606_04253.IsBinding.hasMinimalBorderRank_iff_exists_smoothableAlgebra`:
  binding tensors, equivalence with unital bilinear maps, and characterization of minimal border
  rank via smoothable commutative algebras.

## Source correspondence

* Section 3.1 (lines 216–246, Lemma 3.1): `isotropyGroup`, `epsIsotropyGroup`, `epsPerturbGroup`,
  `DegenerationOp`, group actions on `DegenerationOp` (lines 234–239), `sandwichIsotropy`, and
  `epsSandwichIsotropy` (lines 241–246) of `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`).
* Section 3.2 (lines 247–283, Theorem 3.2):
  `isDegeneration_algTensor_iff_isAlgDegeneration`,
  `isDegeneration_algTensor_iff_isAlgDegeneration_of_finrank_eq`, and
  `isNonAssocIso_of_isEquivalent_algTensor` (line 282).
* Section 3.3 (lines 284–340, Corollary 3.3, Definition 3.4, Lemma 3.5, Corollary 3.6):
  `hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin`,
  `hasMinimalBorderRank_bilinEquivTensor_iff_exists_smoothableAlgebra`, `IsBindingOfFormat`,
  `IsBinding`, `unitalBilinOfFullRankSlices`, `IsBinding.exists_isEquivalent_unitalBilin`,
  `IsBinding.hasMinimalBorderRank_iff_exists_smoothableBilin`, and
  `IsBinding.hasMinimalBorderRank_iff_exists_smoothableAlgebra`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

/-! ### Transformations of degeneration operators and sandwiching -/

section IsotropyCommRing

variable {k V₁ V₂ V₃ : Type*} [CommRing k]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module k V₁] [Module k V₂] [Module k V₃]

/-- Isotropy subgroup `Γ(T) ≤ GL(V₁) × GL(V₂) × GL(V₃)` consisting of triples fixing `T`. -/
def isotropyGroup (T : Tensor3 k V₁ V₂ V₃) : Subgroup (TensorGLGroup k V₁ V₂ V₃) where
  carrier := {g | glActTensor3 g T = T}
  mul_mem' {g h} hg hh := by
    change glActTensor3 (g * h) T = T
    rw [glActTensor3_mul, hh, hg]
  one_mem' := glActTensor3_one T
  inv_mem' {g} hg := by
    change glActTensor3 g⁻¹ T = T
    calc
      glActTensor3 g⁻¹ T = glActTensor3 g⁻¹ (glActTensor3 g T) := by rw [hg]
      _ = glActTensor3 (g⁻¹ * g) T := (glActTensor3_mul g⁻¹ g T).symm
      _ = T := by rw [inv_mul_cancel, glActTensor3_one]

@[simp]
theorem mem_isotropyGroup_iff {T : Tensor3 k V₁ V₂ V₃} {g : TensorGLGroup k V₁ V₂ V₃} :
    g ∈ isotropyGroup T ↔ glActTensor3 g T = T :=
  Iff.rfl

end IsotropyCommRing

section Transformations

variable {k V₁ V₂ V₃ V₁' V₂' V₃' : Type*} [Field k]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module k V₁] [Module k V₂] [Module k V₃]
  [AddCommGroup V₁'] [AddCommGroup V₂'] [AddCommGroup V₃']
  [Module k V₁'] [Module k V₂'] [Module k V₃']

/-- Base-extended `ε`-isotropy subgroup `Γ^ε(T) ≤ GL(V₁(ε)) × GL(V₂(ε)) × GL(V₃(ε))` fixing
`toEpsTensor3 T`. -/
noncomputable def epsIsotropyGroup (T : Tensor3 k V₁ V₂ V₃) :
    Subgroup (TensorGLGroup (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)) :=
  isotropyGroup (toEpsTensor3 T)

theorem epsIsotropyGroup_def (T : Tensor3 k V₁ V₂ V₃) :
    epsIsotropyGroup T = isotropyGroup (toEpsTensor3 T) := by
  rfl

@[simp]
theorem mem_epsIsotropyGroup_iff {T : Tensor3 k V₁ V₂ V₃}
    {g : TensorGLGroup (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)} :
    g ∈ epsIsotropyGroup T ↔ glActTensor3 g (toEpsTensor3 T) = toEpsTensor3 T :=
  Iff.rfl

private lemma isOpLimitAtZero_inv_id {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {g : EpsSpace k V ≃ₗ[RatFunc k] EpsSpace k V}
    (hg : IsOpLimitAtZero g.toLinearMap LinearMap.id) :
    IsOpLimitAtZero (g⁻¹).toLinearMap LinearMap.id := by
  obtain ⟨Q, hQ, hQinv⟩ := exists_linearEquiv_of_isOpLimitAtZero_id hg
  have hQg : Q = g := LinearEquiv.toLinearMap_injective hQ
  have hinv : (g⁻¹).toLinearMap = g.symm.toLinearMap :=
    LinearMap.ext fun x ↦ congrFun (LinearEquiv.coe_inv g) x
  simpa [hQg, hinv] using hQinv

variable (k V₁ V₂ V₃) in
/-- Subgroup `E(V₁, V₂, V₃) ≤ GL(V₁(ε)) × GL(V₂(ε)) × GL(V₃(ε))` of triples `(𝒢₁, 𝒢₂, 𝒢₃)` of
invertible `RatFunc k`-linear operators satisfying `𝒢ᵢ = id + O(ε)`. -/
def epsPerturbGroup [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃] :
    Subgroup (TensorGLGroup (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)) where
  carrier := {g | IsOpLimitAtZero g.1.toLinearMap LinearMap.id ∧
    IsOpLimitAtZero g.2.1.toLinearMap LinearMap.id ∧
    IsOpLimitAtZero g.2.2.toLinearMap LinearMap.id}
  mul_mem' {g h} hg hh :=
    ⟨by simpa [LinearEquiv.mul_eq_trans] using hg.1.comp hh.1,
     by simpa [LinearEquiv.mul_eq_trans] using hg.2.1.comp hh.2.1,
     by simpa [LinearEquiv.mul_eq_trans] using hg.2.2.comp hh.2.2⟩
  one_mem' :=
    ⟨by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id,
     by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id,
     by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id⟩
  inv_mem' {g} hg :=
    ⟨isOpLimitAtZero_inv_id hg.1, isOpLimitAtZero_inv_id hg.2.1, isOpLimitAtZero_inv_id hg.2.2⟩

@[simp]
theorem mem_epsPerturbGroup_iff [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    [FiniteDimensional k V₃]
    {g : TensorGLGroup (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)} :
    g ∈ epsPerturbGroup k V₁ V₂ V₃ ↔
      IsOpLimitAtZero g.1.toLinearMap LinearMap.id ∧
      IsOpLimitAtZero g.2.1.toLinearMap LinearMap.id ∧
      IsOpLimitAtZero g.2.2.toLinearMap LinearMap.id :=
  Iff.rfl

/-- Type `D(T' ⊴ T)` of all degeneration operators witnessing `T' ⊴ T`. -/
structure DegenerationOp (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃) where
  /-- The underlying triple of `RatFunc k`-linear operators `(ℱ₁, ℱ₂, ℱ₃)`. -/
  val :
    (EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁') ×
    (EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂') ×
    (EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃')
  /-- Proof that `val` is a degeneration operator for `T' ⊴ T`. -/
  isDegenerationOp : IsDegenerationOp T' T val.1 val.2.1 val.2.2

@[ext]
theorem DegenerationOp.ext {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    {ℱ 𝒢 : DegenerationOp T' T} (h₁ : ℱ.val.1 = 𝒢.val.1) (h₂ : ℱ.val.2.1 = 𝒢.val.2.1)
    (h₃ : ℱ.val.2.2 = 𝒢.val.2.2) : ℱ = 𝒢 := by
  rcases ℱ with ⟨⟨f₁, f₂, f₃⟩, hf⟩
  rcases 𝒢 with ⟨⟨g₁, g₂, g₃⟩, hg⟩
  simp only at h₁ h₂ h₃
  subst h₁; subst h₂; subst h₃
  rfl

/-- Left action of an element of `Γ(T')` via base extension preserves degeneration operators for
`T' ⊴ T`. -/
theorem IsDegenerationOp.act_isotropyGroup {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    {g : TensorGLGroup k V₁' V₂' V₃'} (hg : g ∈ isotropyGroup T')
    {ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁'}
    {ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂'}
    {ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'}
    (hℱ : IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃) :
    IsDegenerationOp T' T
      (g.1.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ₁)
      (g.2.1.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ₂)
      (g.2.2.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ₃) := by
  rw [isDegenerationOp_iff, ← mapTensor3_mapTensor3]
  have hlim := (isOpLimitAtZero_baseChange (k := k) g.1.toLinearMap).mapTensor3_hasTensorLimitAtZero
    (isOpLimitAtZero_baseChange (k := k) g.2.1.toLinearMap)
    (isOpLimitAtZero_baseChange (k := k) g.2.2.toLinearMap) (isDegenerationOp_iff.mp hℱ)
  rwa [← equivTensor3_apply, ← glActTensor3_def, mem_isotropyGroup_iff.mp hg] at hlim

/-- Left action of an element of `E(V₁', V₂', V₃')` preserves degeneration operators for
`T' ⊴ T`. -/
theorem IsDegenerationOp.act_epsPerturbGroup
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    {g : TensorGLGroup (RatFunc k) (EpsSpace k V₁') (EpsSpace k V₂') (EpsSpace k V₃')}
    (hg : g ∈ epsPerturbGroup k V₁' V₂' V₃')
    {ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁'}
    {ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂'}
    {ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'}
    (hℱ : IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃) :
    IsDegenerationOp T' T
      (g.1.toLinearMap ∘ₗ ℱ₁) (g.2.1.toLinearMap ∘ₗ ℱ₂) (g.2.2.toLinearMap ∘ₗ ℱ₃) := by
  obtain ⟨hg₁, hg₂, hg₃⟩ := mem_epsPerturbGroup_iff.mp hg
  rw [isDegenerationOp_iff, ← mapTensor3_mapTensor3]
  simpa using hg₁.mapTensor3_hasTensorLimitAtZero hg₂ hg₃ (isDegenerationOp_iff.mp hℱ)

/-- Right action of an element of `Γ^ε(T)` via pre-composition preserves degeneration operators
for `T' ⊴ T`. -/
theorem IsDegenerationOp.act_epsIsotropyGroup {T' : Tensor3 k V₁' V₂' V₃'}
    {T : Tensor3 k V₁ V₂ V₃}
    {g : TensorGLGroup (RatFunc k) (EpsSpace k V₁) (EpsSpace k V₂) (EpsSpace k V₃)}
    (hg : g ∈ epsIsotropyGroup T)
    {ℱ₁ : EpsSpace k V₁ →ₗ[RatFunc k] EpsSpace k V₁'}
    {ℱ₂ : EpsSpace k V₂ →ₗ[RatFunc k] EpsSpace k V₂'}
    {ℱ₃ : EpsSpace k V₃ →ₗ[RatFunc k] EpsSpace k V₃'}
    (hℱ : IsDegenerationOp T' T ℱ₁ ℱ₂ ℱ₃) :
    IsDegenerationOp T' T
      (ℱ₁ ∘ₗ g.1.toLinearMap) (ℱ₂ ∘ₗ g.2.1.toLinearMap) (ℱ₃ ∘ₗ g.2.2.toLinearMap) := by
  rw [isDegenerationOp_iff, ← mapTensor3_mapTensor3, ← equivTensor3_apply, ← glActTensor3_def,
    mem_epsIsotropyGroup_iff.mp hg]
  exact isDegenerationOp_iff.mp hℱ

/-- Left multiplicative group action of `isotropyGroup T'` on `DegenerationOp T' T`. -/
noncomputable instance instMulActionIsotropyGroupDegenerationOp
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    MulAction (isotropyGroup T') (DegenerationOp T' T) where
  smul g ℱ :=
    { val :=
        (g.1.1.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ.val.1,
         g.1.2.1.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ.val.2.1,
         g.1.2.2.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ.val.2.2)
      isDegenerationOp := ℱ.isDegenerationOp.act_isotropyGroup g.2 }
  one_smul ℱ := by
    apply DegenerationOp.ext <;> (dsimp [HSMul.hSMul, SMul.smul]; simp)
  mul_smul g h ℱ := by
    apply DegenerationOp.ext <;>
      (dsimp [HSMul.hSMul, SMul.smul]
       rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_assoc])

@[simp]
theorem smul_isotropyGroup_degenerationOp_val
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (g : isotropyGroup T') (ℱ : DegenerationOp T' T) :
    (g • ℱ).val =
      (g.1.1.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ.val.1,
       g.1.2.1.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ.val.2.1,
       g.1.2.2.toLinearMap.baseChange (RatFunc k) ∘ₗ ℱ.val.2.2) := by
  rfl

/-- Left multiplicative group action of `epsPerturbGroup k V₁' V₂' V₃'` on
`DegenerationOp T' T`. -/
noncomputable instance instMulActionEpsPerturbGroupDegenerationOp
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    MulAction (epsPerturbGroup k V₁' V₂' V₃') (DegenerationOp T' T) where
  smul g ℱ :=
    { val :=
        (g.1.1.toLinearMap ∘ₗ ℱ.val.1,
         g.1.2.1.toLinearMap ∘ₗ ℱ.val.2.1,
         g.1.2.2.toLinearMap ∘ₗ ℱ.val.2.2)
      isDegenerationOp := ℱ.isDegenerationOp.act_epsPerturbGroup g.2 }
  one_smul ℱ := by
    apply DegenerationOp.ext <;> dsimp [HSMul.hSMul, SMul.smul]
  mul_smul g h ℱ := by
    apply DegenerationOp.ext <;>
      (dsimp [HSMul.hSMul, SMul.smul]; apply LinearMap.ext; intro x; simp)

@[simp]
theorem smul_epsPerturbGroup_degenerationOp_val
    [FiniteDimensional k V₁'] [FiniteDimensional k V₂'] [FiniteDimensional k V₃']
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (g : epsPerturbGroup k V₁' V₂' V₃') (ℱ : DegenerationOp T' T) :
    (g • ℱ).val =
      (g.1.1.toLinearMap ∘ₗ ℱ.val.1,
       g.1.2.1.toLinearMap ∘ₗ ℱ.val.2.1,
       g.1.2.2.toLinearMap ∘ₗ ℱ.val.2.2) := by
  rfl

/-- Right multiplicative group action (encoded via `MulOpposite`) of `epsIsotropyGroup T` on
`DegenerationOp T' T` by pre-composition. -/
noncomputable instance instMulActionOpEpsIsotropyGroupDegenerationOp
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    MulAction (epsIsotropyGroup T)ᵐᵒᵖ (DegenerationOp T' T) where
  smul g ℱ :=
    { val :=
        (ℱ.val.1 ∘ₗ g.unop.1.1.toLinearMap,
         ℱ.val.2.1 ∘ₗ g.unop.1.2.1.toLinearMap,
         ℱ.val.2.2 ∘ₗ g.unop.1.2.2.toLinearMap)
      isDegenerationOp := ℱ.isDegenerationOp.act_epsIsotropyGroup g.unop.2 }
  one_smul ℱ := by
    apply DegenerationOp.ext <;> dsimp [HSMul.hSMul, SMul.smul]
  mul_smul g h ℱ := by
    apply DegenerationOp.ext <;>
      (dsimp [HSMul.hSMul, SMul.smul]; simp [Module.End.mul_eq_comp, LinearMap.comp_assoc])

@[simp]
theorem smul_op_epsIsotropyGroup_degenerationOp_val
    {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (g : epsIsotropyGroup T) (ℱ : DegenerationOp T' T) :
    (MulOpposite.op g • ℱ).val =
      (ℱ.val.1 ∘ₗ g.1.1.toLinearMap,
       ℱ.val.2.1 ∘ₗ g.1.2.1.toLinearMap,
       ℱ.val.2.2 ∘ₗ g.1.2.2.toLinearMap) := by
  rfl

end Transformations

section Sandwiching

/-- Left multiplication `L_u : x ↦ u * x` by a unit `u : Aˣ` as a linear equivalence on an
`R`-algebra `A`. -/
def unitMulLeftEquiv (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (u : Aˣ) : A ≃ₗ[R] A :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft R (u : A)) (LinearMap.mulLeft R (↑u⁻¹ : A))
    (by ext x; simp [← mul_assoc]) (by ext x; simp [← mul_assoc])

@[simp]
theorem unitMulLeftEquiv_apply (R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (u : Aˣ) (x : A) : unitMulLeftEquiv R u x = (u : A) * x := by
  rfl

@[simp]
theorem unitMulLeftEquiv_toLinearMap (R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (u : Aˣ) : (unitMulLeftEquiv R u).toLinearMap = LinearMap.mulLeft R (u : A) := by
  rfl

@[simp]
theorem unitMulLeftEquiv_symm (R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (u : Aˣ) : (unitMulLeftEquiv R u).symm = unitMulLeftEquiv R u⁻¹ := by
  rfl

/-- Right multiplication `R_u : x ↦ x * u` by a unit `u : Aˣ` as a linear equivalence on an
`R`-algebra `A`. -/
def unitMulRightEquiv (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (u : Aˣ) : A ≃ₗ[R] A :=
  LinearEquiv.ofLinearMap (LinearMap.mulRight R (u : A)) (LinearMap.mulRight R (↑u⁻¹ : A))
    (by ext x; simp [mul_assoc]) (by ext x; simp [mul_assoc])

@[simp]
theorem unitMulRightEquiv_apply (R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (u : Aˣ) (x : A) : unitMulRightEquiv R u x = x * (u : A) := by
  rfl

@[simp]
theorem unitMulRightEquiv_toLinearMap (R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (u : Aˣ) :
    (unitMulRightEquiv R u).toLinearMap = LinearMap.mulRight R (u : A) := by
  rfl

@[simp]
theorem unitMulRightEquiv_symm (R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (u : Aˣ) : (unitMulRightEquiv R u).symm = unitMulRightEquiv R u⁻¹ := by
  rfl

variable {k U U' : Type*} [Field k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup U'] [Module k U'] [FiniteDimensional k U']

/-- Base-extended transpose `ℱ^* : EpsSpace k (Module.Dual k U) ≃ₗ[RatFunc k]
EpsSpace k (Module.Dual k U')` of a `RatFunc k`-linear equivalence `ℱ`. -/
noncomputable def epsTransposeEquiv
    (ℱ : EpsSpace k U' ≃ₗ[RatFunc k] EpsSpace k U) :
    EpsSpace k (Module.Dual k U) ≃ₗ[RatFunc k] EpsSpace k (Module.Dual k U') :=
  epsDualEquiv.trans (ℱ.dualMap.trans epsDualEquiv.symm)

@[simp]
theorem epsTransposeEquiv_toLinearMap (ℱ : EpsSpace k U' ≃ₗ[RatFunc k] EpsSpace k U) :
    (epsTransposeEquiv ℱ).toLinearMap = epsTranspose ℱ.toLinearMap := by
  ext Ψ; simp [epsTransposeEquiv, epsTranspose_def]; rfl

@[simp]
theorem epsTransposeEquiv_symm (ℱ : EpsSpace k U' ≃ₗ[RatFunc k] EpsSpace k U) :
    (epsTransposeEquiv ℱ).symm = epsTransposeEquiv ℱ.symm := by
  rfl

variable {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]

variable (k) in
/-- Sandwiching transformation `((L_a ∘ R_b)^*, (L_{b⁻¹} ∘ R_c)^*, L_{a⁻¹} ∘ R_{c⁻¹})` in the
isotropy group `Γ(A)` of the structure tensor `algTensor k A` associated to `a, b, c : Aˣ`. -/
noncomputable def sandwichIsotropy (a b c : Aˣ) : isotropyGroup (algTensor k A) :=
  ⟨(((unitMulRightEquiv k b).trans (unitMulLeftEquiv k a)).dualMap,
    ((unitMulRightEquiv k c).trans (unitMulLeftEquiv k b⁻¹)).dualMap,
    (unitMulRightEquiv k c⁻¹).trans (unitMulLeftEquiv k a⁻¹)), by
    rw [mem_isotropyGroup_iff, glActTensor3_def, equivTensor3_apply, algTensor_def]
    change mapTensor3
      (Module.Dual.transpose ((unitMulRightEquiv k b).trans (unitMulLeftEquiv k a)).toLinearMap)
      (Module.Dual.transpose ((unitMulRightEquiv k c).trans (unitMulLeftEquiv k b⁻¹)).toLinearMap)
      ((unitMulRightEquiv k c⁻¹).trans (unitMulLeftEquiv k a⁻¹)).toLinearMap
      (bilinEquivTensor (algMulBilin k A)) = bilinEquivTensor (algMulBilin k A)
    rw [mapTensor3_dualMap_bilinEquivTensor]
    congr 1; ext x y
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, unitMulRightEquiv_apply, unitMulLeftEquiv_apply,
      algMulBilin_apply]
    calc
      (↑a⁻¹ : A) * (((↑a * (x * ↑b)) * (↑b⁻¹ * (y * ↑c))) * ↑c⁻¹)
        = (↑a⁻¹ * ↑a) * (x * (↑b * ↑b⁻¹) * y) * (↑c * ↑c⁻¹) := by simp only [mul_assoc]
      _ = x * y := by simp⟩

@[simp]
theorem sandwichIsotropy_val (a b c : Aˣ) :
    (sandwichIsotropy k a b c).val =
      (((unitMulRightEquiv k b).trans (unitMulLeftEquiv k a)).dualMap,
       ((unitMulRightEquiv k c).trans (unitMulLeftEquiv k b⁻¹)).dualMap,
       (unitMulRightEquiv k c⁻¹).trans (unitMulLeftEquiv k a⁻¹)) := by
  rfl

private lemma epsAlgTensor_dualEval_eq (a b c : (EpsSpace k A)ˣ) :
    let E₁ := (unitMulRightEquiv (RatFunc k) b).trans (unitMulLeftEquiv (RatFunc k) a)
    let E₂ := (unitMulRightEquiv (RatFunc k) c).trans (unitMulLeftEquiv (RatFunc k) b⁻¹)
    let E₃ := (unitMulRightEquiv (RatFunc k) c⁻¹).trans (unitMulLeftEquiv (RatFunc k) a⁻¹)
    glActTensor3 (epsTransposeEquiv E₁, epsTransposeEquiv E₂, E₃)
        (toEpsTensor3 (algTensor k A)) =
      toEpsTensor3 (algTensor k A) := by
  intro E₁ E₂ E₃
  have : FiniteDimensional (RatFunc k) (EpsSpace k A) :=
    Module.Finite.of_basis ((Module.finBasis k A).baseChange (RatFunc k))
  let D := equivTensor3 (epsDualEquiv (k := k) (V := A)) (epsDualEquiv (k := k) (V := A))
    (LinearEquiv.refl (RatFunc k) (EpsSpace k A))
  apply D.injective
  apply (tensorToBilin_bijective (k := RatFunc k) (U := EpsSpace k A) (V := EpsSpace k A)
    (W := EpsSpace k A)).injective
  have hbase (T : Tensor3 k (Module.Dual k A) (Module.Dual k A) A) (u v : A) :
      tensorToBilin (D (toEpsTensor3 T)) (toEps k u) (toEps k v) =
        toEps k (tensorToBilin T u v) := by
    induction T using Tensor3.induction_on with
    | pure α β w =>
      simp only [toEpsTensor3_pureTensor3, D, equivTensor3_pureTensor3, LinearEquiv.refl_apply,
        tensorToBilin_pureTensor3, toEps_apply, epsDualEquiv_tmul_tmul, one_mul]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one, mul_one, map_mul]
    | add X Y ihX ihY =>
      simp only [map_add, LinearMap.add_apply, ihX, ihY]
  have hmul : tensorToBilin (D (toEpsTensor3 (algTensor k A))) =
      LinearMap.mul (RatFunc k) (EpsSpace k A) := by
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    induction x using TensorProduct.inductionOn with
    | tmul r u =>
      induction y using TensorProduct.inductionOn with
      | tmul s v =>
        rw [← smul_toEps, ← smul_toEps]
        simp only [map_smul, LinearMap.smul_apply, hbase, tensorToBilin_algTensor,
          algMulBilin_apply, LinearMap.mul_apply']
        simp only [toEps_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      | add y₁ y₂ ihy₁ ihy₂ => simp [mul_add, ihy₁, ihy₂]
    | add x₁ x₂ ihx₁ ihx₂ => simp [ihx₁, ihx₂]
  have hD : D (glActTensor3 (epsTransposeEquiv E₁, epsTransposeEquiv E₂, E₃)
      (toEpsTensor3 (algTensor k A))) =
      mapTensor3 (Module.Dual.transpose E₁.toLinearMap) (Module.Dual.transpose E₂.toLinearMap)
        E₃.toLinearMap (D (toEpsTensor3 (algTensor k A))) := by
    simp only [D, glActTensor3_def, equivTensor3_apply, mapTensor3_mapTensor3,
      LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id,
      epsTransposeEquiv_toLinearMap]
    congr 2 <;> (apply LinearMap.ext; intro Ψ; simp [epsTranspose_def])
  rw [hD]
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  rw [tensorToBilin_mapTensor3_dualMap, hmul]
  simp only [LinearMap.mul_apply', LinearEquiv.coe_coe, E₁, E₂, E₃, LinearEquiv.trans_apply,
    unitMulRightEquiv_apply, unitMulLeftEquiv_apply]
  calc
    (↑a⁻¹ : EpsSpace k A) * (((↑a * (x * ↑b)) * (↑b⁻¹ * (y * ↑c))) * ↑c⁻¹)
      = (↑a⁻¹ * ↑a) * (x * (↑b * ↑b⁻¹) * y) * (↑c * ↑c⁻¹) := by simp only [mul_assoc]
    _ = x * y := by simp

variable (k) in
/-- Base-extended sandwiching transformation
`((L_a ∘ R_b)^*, (L_{b⁻¹} ∘ R_c)^*, L_{a⁻¹} ∘ R_{c⁻¹})` in `Γ^ε(A)` associated to units
`a, b, c : (EpsSpace k A)ˣ`. -/
noncomputable def epsSandwichIsotropy (a b c : (EpsSpace k A)ˣ) :
    epsIsotropyGroup (algTensor k A) :=
  ⟨(epsTransposeEquiv ((unitMulRightEquiv (RatFunc k) b).trans (unitMulLeftEquiv (RatFunc k) a)),
    epsTransposeEquiv ((unitMulRightEquiv (RatFunc k) c).trans (unitMulLeftEquiv (RatFunc k) b⁻¹)),
    (unitMulRightEquiv (RatFunc k) c⁻¹).trans (unitMulLeftEquiv (RatFunc k) a⁻¹)),
   epsAlgTensor_dualEval_eq a b c⟩

@[simp]
theorem epsSandwichIsotropy_val (a b c : (EpsSpace k A)ˣ) :
    (epsSandwichIsotropy k a b c).val =
      (epsTransposeEquiv
        ((unitMulRightEquiv (RatFunc k) b).trans (unitMulLeftEquiv (RatFunc k) a)),
       epsTransposeEquiv
        ((unitMulRightEquiv (RatFunc k) c).trans (unitMulLeftEquiv (RatFunc k) b⁻¹)),
       (unitMulRightEquiv (RatFunc k) c⁻¹).trans (unitMulLeftEquiv (RatFunc k) a⁻¹)) := by
  rfl

end Sandwiching

/-! ### Equivalence of tensor degeneration and algebraic degeneration onto associative algebras -/

section MainTheorem

private lemma isUnit_of_mulLeft_bijective {F B : Type*} [Field F] [Ring B] [Algebra F B]
    {u : B} (h : Function.Bijective (LinearMap.mulLeft F u)) : IsUnit u := by
  obtain ⟨v, hv⟩ := h.2 1
  change u * v = 1 at hv
  have hvu : v * u = 1 := h.1 <| by
    change u * (v * u) = u * 1
    rw [← mul_assoc, hv, one_mul, mul_one]
  exact ⟨⟨u, v, hv, hvu⟩, rfl⟩

private lemma isUnit_of_mulRight_bijective {F B : Type*} [Field F] [Ring B] [Algebra F B]
    {u : B} (h : Function.Bijective (LinearMap.mulRight F u)) : IsUnit u := by
  obtain ⟨v, hv⟩ := h.2 1
  change v * u = 1 at hv
  have huv : u * v = 1 := h.1 <| by
    change (u * v) * u = 1 * u
    rw [mul_assoc, hv, mul_one, one_mul]
  exact ⟨⟨u, v, huv, hv⟩, rfl⟩

private lemma bijective_mid_of_comp3_bijective {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] [FiniteDimensional F M] {A B C : M →ₗ[F] M}
    (hABC : Function.Bijective (A ∘ₗ B ∘ₗ C)) :
    Function.Bijective A ∧ Function.Bijective B ∧ Function.Bijective C := by
  have hA_surj : Function.Surjective A := Function.Surjective.of_comp hABC.2
  have hA_bij : Function.Bijective A := ⟨LinearMap.injective_iff_surjective.mpr hA_surj, hA_surj⟩
  have hC_inj : Function.Injective C :=
    Function.Injective.of_comp (f := A ∘ₗ B) (by simpa [Function.comp_assoc] using hABC.1)
  have hC_bij : Function.Bijective C := ⟨hC_inj, LinearMap.injective_iff_surjective.mp hC_inj⟩
  have hBC_bij : Function.Bijective (B ∘ₗ C) :=
    ⟨fun x y hxy ↦ hABC.1 (congrArg A hxy),
     fun z ↦ by obtain ⟨x, hx⟩ := hABC.2 (A z); exact ⟨x, hA_bij.1 hx⟩⟩
  have hB_surj : Function.Surjective B := Function.Surjective.of_comp hBC_bij.2
  exact ⟨hA_bij, ⟨LinearMap.injective_iff_surjective.mpr hB_surj, hB_surj⟩, hC_bij⟩

/-- Over an algebraically closed field `k`, a unital bilinear map `φ` on a finite-dimensional
associative unital `k`-algebra `A` is a tensor degeneration of `algTensor k A` if and only if `φ`
is an algebraic degeneration of `algMulBilin k A`. -/
theorem isDegeneration_algTensor_iff_isAlgDegeneration {k A : Type*} [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] {φ : A →ₗ[k] A →ₗ[k] A}
    (hφ : IsUnitalBilin φ) :
    IsDegeneration (bilinEquivTensor φ) (algTensor k A) ↔
      IsAlgDegeneration φ (algMulBilin k A) := by
  refine ⟨fun hdeg ↦ ?_, fun halg ↦ algTensor_def k A ▸ halg.isDegeneration⟩
  have : FiniteDimensional (RatFunc k) (EpsSpace k A) :=
    Module.Finite.of_basis ((Module.finBasis k A).baseChange (RatFunc k))
  obtain ⟨ℱ₁, ℱ₂, ℋ, hop₀⟩ := isDegeneration_iff_exists_isDegenerationOp.mp hdeg
  obtain ⟨ℱ, rfl, -⟩ := exists_eq_epsTranspose ℱ₁
  obtain ⟨𝒢, rfl, -⟩ := exists_eq_epsTranspose ℱ₂
  obtain ⟨e, he⟩ := (isUnitalBilin_def φ).mp hφ
  have hop₀' : IsDegenerationOp (bilinEquivTensor φ) (bilinEquivTensor (algMulBilin k A))
      (epsTranspose ℱ) (epsTranspose 𝒢) ℋ := by
    rwa [← algTensor_def]
  set 𝒬 : EpsSpace k A →ₗ[RatFunc k] EpsSpace k A :=
    ℋ ∘ₗ LinearMap.mulLeft (RatFunc k) (ℱ (toEps k e)) ∘ₗ 𝒢
  have h𝒬_lim : IsOpLimitAtZero 𝒬 LinearMap.id := by
    rw [isOpLimitAtZero_iff]
    intro y
    have hy := (isDegenerationOp_bilinEquivTensor_iff.mp hop₀') e y
    rw [bilinEps_algMulBilin, ((isUnitalBilinWith_def φ e).mp he y).1] at hy
    simpa [𝒬] using hy
  obtain ⟨𝒬eq, h𝒬_eq, h𝒬inv_lim⟩ := exists_linearEquiv_of_isOpLimitAtZero_id h𝒬_lim
  have h𝒬_bij : Function.Bijective 𝒬 := h𝒬_eq ▸ 𝒬eq.bijective
  obtain ⟨hℋ_bij, hL_bij, _⟩ := bijective_mid_of_comp3_bijective h𝒬_bij
  let ℋeq : EpsSpace k A ≃ₗ[RatFunc k] EpsSpace k A := LinearEquiv.ofBijective ℋ hℋ_bij
  obtain ⟨u, hu⟩ := isUnit_of_mulLeft_bijective hL_bij
  have h𝒬inv_tr : IsOpLimitAtZero (epsTransposeEquiv 𝒬eq.symm).toLinearMap LinearMap.id := by
    rw [epsTransposeEquiv_toLinearMap]
    have h := h𝒬inv_lim.epsTranspose
    have hid : Module.Dual.transpose (LinearMap.id : A →ₗ[k] A) = LinearMap.id := rfl
    rwa [hid] at h
  have hg₁_mem : ((1 : EpsSpace k (Module.Dual k A) ≃ₗ[RatFunc k] EpsSpace k (Module.Dual k A)),
      epsTransposeEquiv 𝒬eq.symm, (1 : EpsSpace k A ≃ₗ[RatFunc k] EpsSpace k A)) ∈
      epsPerturbGroup k (Module.Dual k A) (Module.Dual k A) A :=
    ⟨by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id, h𝒬inv_tr,
     by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id⟩
  set 𝒢hat : EpsSpace k A →ₗ[RatFunc k] EpsSpace k A := 𝒢 ∘ₗ 𝒬eq.symm.toLinearMap
  have hop₁ : IsDegenerationOp (bilinEquivTensor φ) (algTensor k A)
      (epsTranspose ℱ) (epsTranspose 𝒢hat) ℋ := by
    have h := hop₀.act_epsPerturbGroup hg₁_mem
    simpa [𝒢hat, LinearEquiv.one_eq_refl, epsTranspose_comp] using h
  have h𝒢hat_eq : 𝒢hat =
      (unitMulLeftEquiv (RatFunc k) u⁻¹).toLinearMap ∘ₗ ℋeq.symm.toLinearMap := by
    apply LinearMap.ext; intro z
    apply hL_bij.1; apply hℋ_bij.1
    have h₁ : ℋ (LinearMap.mulLeft (RatFunc k) (ℱ (toEps k e)) (𝒢hat z)) = z := by
      change (𝒬 ∘ₗ 𝒬eq.symm.toLinearMap) z = z
      rw [← h𝒬_eq]; exact 𝒬eq.apply_symm_apply z
    have h₂ : ℋ (LinearMap.mulLeft (RatFunc k) (ℱ (toEps k e))
        (unitMulLeftEquiv (RatFunc k) u⁻¹ (ℋeq.symm z))) = z := by
      rw [← hu]
      change ℋeq ((u : EpsSpace k A) * ((↑u⁻¹ : EpsSpace k A) * ℋeq.symm z)) = z
      rw [← mul_assoc, Units.mul_inv, one_mul, ℋeq.apply_symm_apply]
    exact h₁.trans h₂.symm
  have hop₁' : IsDegenerationOp (bilinEquivTensor φ) (bilinEquivTensor (algMulBilin k A))
      (epsTranspose ℱ) (epsTranspose 𝒢hat) ℋ := by
    rwa [← algTensor_def]
  set 𝒫_op : EpsSpace k A →ₗ[RatFunc k] EpsSpace k A :=
    ℋ ∘ₗ LinearMap.mulRight (RatFunc k) (𝒢hat (toEps k e)) ∘ₗ ℱ
  have h𝒫_lim : IsOpLimitAtZero 𝒫_op LinearMap.id := by
    rw [isOpLimitAtZero_iff]
    intro x
    have hx := (isDegenerationOp_bilinEquivTensor_iff.mp hop₁') x e
    rw [bilinEps_algMulBilin, ((isUnitalBilinWith_def φ e).mp he x).2] at hx
    simpa [𝒫_op] using hx
  obtain ⟨𝒫eq, h𝒫_eq, h𝒫inv_lim⟩ := exists_linearEquiv_of_isOpLimitAtZero_id h𝒫_lim
  have h𝒫_bij : Function.Bijective 𝒫_op := h𝒫_eq ▸ 𝒫eq.bijective
  obtain ⟨_, hR_bij, _⟩ := bijective_mid_of_comp3_bijective h𝒫_bij
  obtain ⟨v, hv⟩ := isUnit_of_mulRight_bijective hR_bij
  have h𝒫inv_tr : IsOpLimitAtZero (epsTransposeEquiv 𝒫eq.symm).toLinearMap LinearMap.id := by
    rw [epsTransposeEquiv_toLinearMap]
    have h := h𝒫inv_lim.epsTranspose
    have hid : Module.Dual.transpose (LinearMap.id : A →ₗ[k] A) = LinearMap.id := rfl
    rwa [hid] at h
  have hg₂_mem : (epsTransposeEquiv 𝒫eq.symm,
      (1 : EpsSpace k (Module.Dual k A) ≃ₗ[RatFunc k] EpsSpace k (Module.Dual k A)),
      (1 : EpsSpace k A ≃ₗ[RatFunc k] EpsSpace k A)) ∈
      epsPerturbGroup k (Module.Dual k A) (Module.Dual k A) A :=
    ⟨h𝒫inv_tr, by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id,
     by simpa [LinearEquiv.one_eq_refl] using isOpLimitAtZero_id⟩
  set ℱhat : EpsSpace k A →ₗ[RatFunc k] EpsSpace k A := ℱ ∘ₗ 𝒫eq.symm.toLinearMap
  have hop₂ : IsDegenerationOp (bilinEquivTensor φ) (algTensor k A)
      (epsTranspose ℱhat) (epsTranspose 𝒢hat) ℋ := by
    have h := hop₁.act_epsPerturbGroup hg₂_mem
    simpa [ℱhat, LinearEquiv.one_eq_refl, epsTranspose_comp] using h
  have hℱhat_eq : ℱhat =
      (unitMulRightEquiv (RatFunc k) v⁻¹).toLinearMap ∘ₗ ℋeq.symm.toLinearMap := by
    apply LinearMap.ext; intro z
    apply hR_bij.1; apply hℋ_bij.1
    have h₁ : ℋ (LinearMap.mulRight (RatFunc k) (𝒢hat (toEps k e)) (ℱhat z)) = z := by
      change (𝒫_op ∘ₗ 𝒫eq.symm.toLinearMap) z = z
      rw [← h𝒫_eq]; exact 𝒫eq.apply_symm_apply z
    have h₂ : ℋ (LinearMap.mulRight (RatFunc k) (𝒢hat (toEps k e))
        (unitMulRightEquiv (RatFunc k) v⁻¹ (ℋeq.symm z))) = z := by
      rw [← hv]
      change ℋeq ((ℋeq.symm z * (↑v⁻¹ : EpsSpace k A)) * (v : EpsSpace k A)) = z
      rw [mul_assoc, Units.inv_mul, mul_one, ℋeq.apply_symm_apply]
    exact h₁.trans h₂.symm
  let sw := epsSandwichIsotropy k u⁻¹ 1 v⁻¹
  have hop₃ := hop₂.act_epsIsotropyGroup sw.2
  let 𝒮 : EpsSpace k A ≃ₗ[RatFunc k] EpsSpace k A :=
    ((unitMulRightEquiv (RatFunc k) v).trans
      ((unitMulLeftEquiv (RatFunc k) u).trans ℋeq)).symm
  have hsw₁ : epsTranspose ℱhat ∘ₗ sw.1.1.toLinearMap = epsTranspose 𝒮.toLinearMap := by
    simp only [sw, epsSandwichIsotropy_val, epsTransposeEquiv_toLinearMap, ← epsTranspose_comp]
    congr 1; ext z
    simp [hℱhat_eq, 𝒮, mul_assoc]
  have hsw₂ : epsTranspose 𝒢hat ∘ₗ sw.1.2.1.toLinearMap = epsTranspose 𝒮.toLinearMap := by
    simp only [sw, epsSandwichIsotropy_val, epsTransposeEquiv_toLinearMap, ← epsTranspose_comp]
    congr 1; ext z
    simp [h𝒢hat_eq, 𝒮, mul_assoc]
  have hsw₃ : ℋ ∘ₗ sw.1.2.2.toLinearMap = 𝒮.symm.toLinearMap := by
    ext z; simp [sw, 𝒮, ℋeq]
  rw [hsw₁, hsw₂, hsw₃, algTensor_def] at hop₃
  exact isAlgDegeneration_of_isDegenerationOp_epsTranspose_symm 𝒮 hop₃

/-- Two-space version: over an algebraically closed field `k`, a unital bilinear map `φ` on a
finite-dimensional `k`-vector space `V` with `finrank k V = finrank k A` is a tensor degeneration
of `algTensor k A` if and only if `φ ⊴_a algMulBilin k A`. -/
theorem isDegeneration_algTensor_iff_isAlgDegeneration_of_finrank_eq {k V A : Type*}
    [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    (hdim : Module.finrank k V = Module.finrank k A) {φ : V →ₗ[k] V →ₗ[k] V}
    (hφ : IsUnitalBilin φ) :
    IsDegeneration (bilinEquivTensor φ) (algTensor k A) ↔
      IsAlgDegeneration φ (algMulBilin k A) := by
  let e : V ≃ₗ[k] A := LinearEquiv.ofFinrankEq V A hdim
  let φ' : A →ₗ[k] A →ₗ[k] A :=
    (φ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  have hiso : IsNonAssocIso φ φ' := (isNonAssocIso_def φ φ').2 ⟨e, fun x y ↦ by simp [φ']⟩
  have hφ' : IsUnitalBilin φ' := by
    obtain ⟨u₀, hu₀⟩ := (isUnitalBilin_def φ).mp hφ
    refine (isUnitalBilin_def φ').mpr ⟨e u₀, (isUnitalBilinWith_def φ' (e u₀)).mpr fun a ↦ ?_⟩
    obtain ⟨hl, hr⟩ := (isUnitalBilinWith_def φ u₀).mp hu₀ (e.symm a)
    exact ⟨by simp [φ', hl], by simp [φ', hr]⟩
  have hEq : IsEquivalent (bilinEquivTensor φ) (bilinEquivTensor φ') :=
    hiso.isEquivalent_bilinEquivTensor
  calc
    IsDegeneration (bilinEquivTensor φ) (algTensor k A)
      ↔ IsDegeneration (bilinEquivTensor φ') (algTensor k A) :=
        ⟨hEq.symm.isDegeneration_left, hEq.isDegeneration_left⟩
    _ ↔ IsAlgDegeneration φ' (algMulBilin k A) :=
        isDegeneration_algTensor_iff_isAlgDegeneration hφ'
    _ ↔ IsAlgDegeneration φ (algMulBilin k A) :=
        ⟨hiso.isAlgDegeneration_left, hiso.symm.isAlgDegeneration_left⟩

/-- Over an arbitrary field `k`, if a unital bilinear map `φ` on a finite-dimensional `k`-vector
space `V` has structure tensor equivalent to `algTensor k A` for a finite-dimensional
associative unital `k`-algebra `A`, then `φ` is isomorphic to multiplication in `A`. -/
theorem isNonAssocIso_of_isEquivalent_algTensor {k V A : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    {φ : V →ₗ[k] V →ₗ[k] V} (hφ : IsUnitalBilin φ)
    (hEq : IsEquivalent (bilinEquivTensor φ) (algTensor k A)) :
    IsNonAssocIso φ (algMulBilin k A) := by
  have hconcφ : IsConcise (bilinEquivTensor φ) := hφ.isConcise_bilinEquivTensor
  have hconcA : IsConcise (algTensor k A) := by
    rw [algTensor_def]
    exact (algMulBilin_def k A ▸ isUnitalBilin_mul).isConcise_bilinEquivTensor
  have hdim : Module.finrank k V = Module.finrank k A := by
    have hle₁ : Module.finrank k V ≤ Module.finrank k A := by
      rw [← (isConcise_iff_finrank_range_flatten.mp hconcφ).2.2]
      exact ((isEquivalent_def _ _).mp hEq).1.isDegeneration.finrank_range_flatten₃_le
    have hle₂ : Module.finrank k A ≤ Module.finrank k V := by
      rw [← (isConcise_iff_finrank_range_flatten.mp hconcA).2.2]
      exact ((isEquivalent_def _ _).mp hEq).2.isDegeneration.finrank_range_flatten₃_le
    exact le_antisymm hle₁ hle₂
  have hdimDual : Module.finrank k (Module.Dual k V) = Module.finrank k (Module.Dual k A) := by
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, hdim]
  obtain ⟨F₁, F₂, H, hT⟩ := (isEquivalent_iff_exists_equivTensor3 hdimDual hdimDual hdim).mp hEq
  let F : V ≃ₗ[k] A :=
    (Module.evalEquiv k V).trans (F₁.dualMap.trans (Module.evalEquiv k A).symm)
  let G : V ≃ₗ[k] A :=
    (Module.evalEquiv k V).trans (F₂.dualMap.trans (Module.evalEquiv k A).symm)
  have hF_dual : F.dualMap = F₁ := by
    ext α v
    simp [F]
  have hG_dual : G.dualMap = F₂ := by
    ext α v
    simp [G]
  have hφ_eq : ∀ x y : V, φ x y = H (F x * G y) := by
    have hbil : bilinEquivTensor φ =
        bilinEquivTensor (((algMulBilin k A).compl₁₂ F.toLinearMap G.toLinearMap).compr₂
          H.toLinearMap) := by
      rw [hT, equivTensor3_apply, algTensor_def, ← hF_dual, ← hG_dual]
      exact mapTensor3_dualMap_bilinEquivTensor F.toLinearMap G.toLinearMap H.toLinearMap
        (algMulBilin k A)
    have hbil' := bilinEquivTensor.injective hbil
    intro x y
    simpa [algMulBilin_apply] using DFunLike.congr_fun (DFunLike.congr_fun hbil' x) y
  obtain ⟨e, he⟩ := (isUnitalBilin_def φ).mp hφ
  have hL_bij : Function.Bijective (LinearMap.mulLeft k (F e)) := by
    have hmul : LinearMap.mulLeft k (F e) = H.symm.toLinearMap ∘ₗ G.symm.toLinearMap := by
      apply LinearMap.ext; intro a
      have ha := congrArg H.symm (hφ_eq e (G.symm a))
      rw [((isUnitalBilinWith_def φ e).mp he (G.symm a)).1, H.symm_apply_apply,
        G.apply_symm_apply] at ha
      exact ha.symm
    rw [hmul]
    exact H.symm.bijective.comp G.symm.bijective
  have hR_bij : Function.Bijective (LinearMap.mulRight k (G e)) := by
    have hmul : LinearMap.mulRight k (G e) = H.symm.toLinearMap ∘ₗ F.symm.toLinearMap := by
      apply LinearMap.ext; intro a
      have ha := congrArg H.symm (hφ_eq (F.symm a) e)
      rw [((isUnitalBilinWith_def φ e).mp he (F.symm a)).2, H.symm_apply_apply,
        F.apply_symm_apply] at ha
      exact ha.symm
    rw [hmul]
    exact H.symm.bijective.comp F.symm.bijective
  obtain ⟨u, hu⟩ := isUnit_of_mulLeft_bijective hL_bij
  obtain ⟨v, hv⟩ := isUnit_of_mulRight_bijective hR_bij
  let S : V ≃ₗ[k] A :=
    H.symm.trans ((unitMulRightEquiv k v⁻¹).trans (unitMulLeftEquiv k u⁻¹))
  have hS_def (z : V) : S z = (↑u⁻¹ : A) * (H.symm z * (↑v⁻¹ : A)) := rfl
  have hF_eq (x : V) : F x = (u : A) * S x := by
    have hx := congrArg H.symm (hφ_eq x e)
    rw [((isUnitalBilinWith_def φ e).mp he x).2, H.symm_apply_apply, ← hv] at hx
    calc
      F x = (F x * (v : A)) * (↑v⁻¹ : A) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = H.symm x * (↑v⁻¹ : A) := by rw [← hx]
      _ = (u : A) * ((↑u⁻¹ : A) * (H.symm x * (↑v⁻¹ : A))) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = (u : A) * S x := by rw [hS_def]
  have hG_eq (y : V) : G y = S y * (v : A) := by
    have hy := congrArg H.symm (hφ_eq e y)
    rw [((isUnitalBilinWith_def φ e).mp he y).1, H.symm_apply_apply, ← hu] at hy
    calc
      G y = (↑u⁻¹ : A) * ((u : A) * G y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * H.symm y := by rw [← hy]
      _ = ((↑u⁻¹ : A) * (H.symm y * (↑v⁻¹ : A))) * (v : A) := by
        simp only [mul_assoc, Units.inv_mul, mul_one]
      _ = S y * (v : A) := by rw [hS_def]
  refine (isNonAssocIso_def φ (algMulBilin k A)).mpr ⟨S, fun x y ↦ ?_⟩
  rw [algMulBilin_apply, hS_def, hφ_eq x y, H.symm_apply_apply, hF_eq x, hG_eq y]
  calc
    (↑u⁻¹ : A) * ((((u : A) * S x) * (S y * (v : A))) * (↑v⁻¹ : A))
      = ((↑u⁻¹ : A) * (u : A)) * (S x * S y) * ((v : A) * (↑v⁻¹ : A)) := by
        simp only [mul_assoc]
    _ = S x * S y := by simp

end MainTheorem

/-! ### Tensors of minimal border rank and binding tensors -/

section MinimalBorderRankAndBinding

universe u

variable {k : Type*} [Field k]
  {V : Type u} [AddCommGroup V] [Module k V]
  {V₁ V₂ : Type*} {V₃ : Type u}
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module k V₁] [Module k V₂] [Module k V₃]

/-- Over an algebraically closed field `k`, the structural tensor of a unital bilinear map `φ` on
a finite-dimensional `k`-vector space `V` has minimal border rank if and only if `φ` is a
smoothable bilinear map (`φ ⊴_a k^{dim V}`). -/
theorem hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin
    [IsAlgClosed k] [FiniteDimensional k V] {φ : V →ₗ[k] V →ₗ[k] V} (hφ : IsUnitalBilin φ) :
    HasMinimalBorderRank (bilinEquivTensor φ) ↔ IsSmoothableBilin φ := by
  have hconc : IsConcise (bilinEquivTensor φ) := hφ.isConcise_bilinEquivTensor
  have hmax : max (Module.finrank k (Module.Dual k V))
      (max (Module.finrank k (Module.Dual k V)) (Module.finrank k V)) = Module.finrank k V := by
    simp [Subspace.dual_finrank_eq]
  rw [hasMinimalBorderRank_iff_borderRank_le, hmax, borderRank_le_iff_isDegeneration_piAlgTensor,
    piAlgTensor_def, isDegeneration_algTensor_iff_isAlgDegeneration_of_finrank_eq
      (by simp) hφ, ← piMulBilin_def, isSmoothableBilin_def]
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨hφ, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hconc, hd⟩⟩

/-- Over an algebraically closed field `k`, the structural tensor of a unital bilinear map `φ` on
a finite-dimensional `k`-vector space `V` has minimal border rank if and only if `φ` is isomorphic
to multiplication in some finite-dimensional commutative unital smoothable `k`-algebra `A`. -/
theorem hasMinimalBorderRank_bilinEquivTensor_iff_exists_smoothableAlgebra
    [IsAlgClosed k] [FiniteDimensional k V] {φ : V →ₗ[k] V →ₗ[k] V} (hφ : IsUnitalBilin φ) :
    HasMinimalBorderRank (bilinEquivTensor φ) ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : FiniteDimensional k A),
        IsSmoothableAlgebra k A ∧ IsNonAssocIso φ (algMulBilin k A) := by
  rw [hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin hφ]
  refine ⟨IsSmoothableBilin.exists_isSmoothableAlgebra, ?_⟩
  rintro ⟨A, _, _, _, hSmooth, hIso⟩
  obtain ⟨e, _⟩ := (isNonAssocIso_def φ (algMulBilin k A)).mp hIso
  have hdim : Module.finrank k V = Module.finrank k A := e.finrank_eq
  rw [isSmoothableBilin_def, hdim]
  exact ⟨hφ, hIso.isAlgDegeneration_left ((isSmoothableAlgebra_def k A).mp hSmooth)⟩

/-- A three-way tensor `T ∈ V₁ ⊗ V₂ ⊗ V₃` is binding of format `n × n × n` if `T` has format
`n × n × n` and admits linear forms `α₁ ∈ V₁^*` and `α₂ ∈ V₂^*` whose slices `flatten₁ T α₁` and
`flatten₂ T α₂` both have binary rank `n`. -/
def IsBindingOfFormat (T : Tensor3 k V₁ V₂ V₃) (n : ℕ) : Prop :=
  HasFormat k V₁ V₂ V₃ n n n ∧
    ∃ (α₁ : Module.Dual k V₁) (α₂ : Module.Dual k V₂),
      tensor2Rank (flatten₁ T α₁) = n ∧ tensor2Rank (flatten₂ T α₂) = n

theorem isBindingOfFormat_def (T : Tensor3 k V₁ V₂ V₃) (n : ℕ) :
    IsBindingOfFormat T n ↔
      HasFormat k V₁ V₂ V₃ n n n ∧
        ∃ (α₁ : Module.Dual k V₁) (α₂ : Module.Dual k V₂),
          tensor2Rank (flatten₁ T α₁) = n ∧ tensor2Rank (flatten₂ T α₂) = n :=
  Iff.rfl

theorem isBindingOfFormat_iff {T : Tensor3 k V₁ V₂ V₃} {n : ℕ} :
    IsBindingOfFormat T n ↔
      HasFormat k V₁ V₂ V₃ n n n ∧
        ∃ (α₁ : Module.Dual k V₁) (α₂ : Module.Dual k V₂),
          tensor2Rank (flatten₁ T α₁) = n ∧ tensor2Rank (flatten₂ T α₂) = n :=
  Iff.rfl

/-- A three-way tensor `T ∈ V₁ ⊗ V₂ ⊗ V₃` is binding if it is binding of format `n × n × n` for
some `n : ℕ`. -/
def IsBinding (T : Tensor3 k V₁ V₂ V₃) : Prop :=
  ∃ n : ℕ, IsBindingOfFormat T n

theorem isBinding_def (T : Tensor3 k V₁ V₂ V₃) :
    IsBinding T ↔ ∃ n : ℕ, IsBindingOfFormat T n :=
  Iff.rfl

theorem isBinding_iff {T : Tensor3 k V₁ V₂ V₃} :
    IsBinding T ↔ ∃ n : ℕ, IsBindingOfFormat T n :=
  Iff.rfl

private lemma bijective_matToLin_of_tensor2Rank_eq {U W : Type*}
    [AddCommGroup U] [AddCommGroup W] [Module k U] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k W] {M : U ⊗[k] W} {n : ℕ}
    (hU : Module.finrank k U = n) (hW : Module.finrank k W = n) (hr : tensor2Rank M = n) :
    Function.Bijective (matToLin M) := by
  have hrng_dim : Module.finrank k (LinearMap.range (matToLin M)) = Module.finrank k W := by
    rw [← tensor2Rank_eq_finrank_range_matToLin, hr, hW]
  have hrng : LinearMap.range (matToLin M) = ⊤ := Submodule.eq_top_of_finrank_eq hrng_dim
  have hker_dim : Module.finrank k (LinearMap.ker (matToLin M)) = 0 := by
    have h := LinearMap.finrank_range_add_finrank_ker (matToLin M)
    rw [Subspace.dual_finrank_eq, hU, hrng_dim, hW] at h
    omega
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_dim),
    LinearMap.range_eq_top.mp hrng⟩

/-- Linear isomorphism `P₁ : V₂^* ≃ₗ[k] V₃` induced by a full-rank mode-1 slice `flatten₁ T α₁`
of a tensor `T` of format `n × n × n`. -/
noncomputable def sliceEquiv₁ {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) : Module.Dual k V₂ ≃ₗ[k] V₃ :=
  let ⟨_, _, _, _, h₂, h₃⟩ := (hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt
  LinearEquiv.ofBijective (matToLin (flatten₁ T α₁))
    (bijective_matToLin_of_tensor2Rank_eq (U := V₂) (W := V₃) h₂ h₃ hr₁)

@[simp]
theorem sliceEquiv₁_toLinearMap {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) :
    (sliceEquiv₁ hfmt hr₁).toLinearMap = matToLin (flatten₁ T α₁) := by
  rfl

@[simp]
theorem sliceEquiv₁_apply {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (β : Module.Dual k V₂) :
    sliceEquiv₁ hfmt hr₁ β = matToLin (flatten₁ T α₁) β := by
  rfl

/-- Linear isomorphism `P₂ : V₁^* ≃ₗ[k] V₃` induced by a full-rank mode-2 slice `flatten₂ T α₂`
of a tensor `T` of format `n × n × n`. -/
noncomputable def sliceEquiv₂ {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₂ : Module.Dual k V₂}
    (hr₂ : tensor2Rank (flatten₂ T α₂) = n) : Module.Dual k V₁ ≃ₗ[k] V₃ :=
  let ⟨_, _, _, h₁, _, h₃⟩ := (hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt
  LinearEquiv.ofBijective (matToLin (flatten₂ T α₂))
    (bijective_matToLin_of_tensor2Rank_eq (U := V₁) (W := V₃) h₁ h₃ hr₂)

@[simp]
theorem sliceEquiv₂_toLinearMap {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₂ : Module.Dual k V₂}
    (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    (sliceEquiv₂ hfmt hr₂).toLinearMap = matToLin (flatten₂ T α₂) := by
  rfl

@[simp]
theorem sliceEquiv₂_apply {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₂ : Module.Dual k V₂}
    (hr₂ : tensor2Rank (flatten₂ T α₂) = n) (α : Module.Dual k V₁) :
    sliceEquiv₂ hfmt hr₂ α = matToLin (flatten₂ T α₂) α := by
  rfl

/-- Unital bilinear map `φ : V₃ →ₗ[k] V₃ →ₗ[k] V₃` associated to an `n × n × n` tensor `T` with
full-rank slices `flatten₁ T α₁` and `flatten₂ T α₂`, obtained by applying
`((P₂⁻¹)^* ⊗ (P₁⁻¹)^* ⊗ id)` to `T`. -/
noncomputable def unitalBilinOfFullRankSlices {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    V₃ →ₗ[k] V₃ →ₗ[k] V₃ :=
  let ⟨_, _, _, _, _, _⟩ := (hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt
  tensorToBilin
    (equivTensor3
      ((Module.evalEquiv k V₁).trans (sliceEquiv₂ hfmt hr₂).symm.dualMap)
      ((Module.evalEquiv k V₂).trans (sliceEquiv₁ hfmt hr₁).symm.dualMap)
      (LinearEquiv.refl k V₃) T)

theorem unitalBilinOfFullRankSlices_def {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    unitalBilinOfFullRankSlices hfmt hr₁ hr₂ =
      have := ((hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt).1
      have := ((hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt).2.1
      tensorToBilin
        (equivTensor3
          ((Module.evalEquiv k V₁).trans (sliceEquiv₂ hfmt hr₂).symm.dualMap)
          ((Module.evalEquiv k V₂).trans (sliceEquiv₁ hfmt hr₁).symm.dualMap)
          (LinearEquiv.refl k V₃) T) := by
  rfl

@[simp]
theorem unitalBilinOfFullRankSlices_apply {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n)
    (x₁ x₂ : V₃) :
    unitalBilinOfFullRankSlices hfmt hr₁ hr₂ x₁ x₂ =
      matToLin (flatten₁ T ((sliceEquiv₂ hfmt hr₂).symm x₁))
        ((sliceEquiv₁ hfmt hr₁).symm x₂) := by
  rw [unitalBilinOfFullRankSlices_def]
  dsimp only
  rw [equivTensor3_apply, tensorToBilin_mapTensor3_eq_flatten₁]
  rfl

/-- Evaluation of `unitalBilinOfFullRankSlices` expressed via `flatten₂`. -/
theorem unitalBilinOfFullRankSlices_eq_flatten₂ {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n)
    (x₁ x₂ : V₃) :
    unitalBilinOfFullRankSlices hfmt hr₁ hr₂ x₁ x₂ =
      matToLin (flatten₂ T ((sliceEquiv₁ hfmt hr₁).symm x₂))
        ((sliceEquiv₂ hfmt hr₂).symm x₁) := by
  rw [unitalBilinOfFullRankSlices_def]
  dsimp only
  rw [equivTensor3_apply, tensorToBilin_mapTensor3_eq_flatten₂]
  rfl

/-- Evaluating `unitalBilinOfFullRankSlices` on `(P₂ α, P₁ β)` recovers the contraction
`matToLin (flatten₁ T α) β`. -/
theorem unitalBilinOfFullRankSlices_sliceEquiv {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n)
    (α : Module.Dual k V₁) (β : Module.Dual k V₂) :
    unitalBilinOfFullRankSlices hfmt hr₁ hr₂
        (sliceEquiv₂ hfmt hr₂ α) (sliceEquiv₁ hfmt hr₁ β) =
      matToLin (flatten₁ T α) β := by
  rw [unitalBilinOfFullRankSlices_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem bilinEquivTensor_unitalBilinOfFullRankSlices [FiniteDimensional k V₃]
    {T : Tensor3 k V₁ V₂ V₃} {n : ℕ} (hfmt : HasFormat k V₁ V₂ V₃ n n n)
    {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    bilinEquivTensor (unitalBilinOfFullRankSlices hfmt hr₁ hr₂) =
      have := ((hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt).1
      have := ((hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt).2.1
      equivTensor3
        ((Module.evalEquiv k V₁).trans (sliceEquiv₂ hfmt hr₂).symm.dualMap)
        ((Module.evalEquiv k V₂).trans (sliceEquiv₁ hfmt hr₁).symm.dualMap)
        (LinearEquiv.refl k V₃) T := by
  rw [unitalBilinOfFullRankSlices_def]
  dsimp only
  exact bilinEquivTensor_tensorToBilin _

/-- Characterization of `((Module.evalEquiv k U).trans P.symm.dualMap) u` without explicitly
inverting `P : Module.Dual k U ≃ₗ[k] W`. -/
theorem evalEquiv_trans_symm_dualMap_eq_iff {U W : Type*}
    [AddCommGroup U] [AddCommGroup W] [Module k U] [Module k W] [FiniteDimensional k U]
    (P : Module.Dual k U ≃ₗ[k] W) (u : U) (γ : Module.Dual k W) :
    ((Module.evalEquiv k U).trans P.symm.dualMap) u = γ ↔
      ∀ β : Module.Dual k U, γ (P β) = β u := by
  refine ⟨fun h β ↦ ?_, fun h ↦ LinearMap.ext fun w ↦ ?_⟩
  · rw [← h]; simp
  · obtain ⟨β, rfl⟩ := P.surjective w
    simpa [Module.Dual.transpose_apply] using (h β).symm

/-- For full-rank slices `flatten₁ T α₁` and `flatten₂ T α₂`, the candidate left and right units
`P₂ α₁` and `P₁ α₂` coincide. -/
theorem sliceEquiv₂_apply_eq_sliceEquiv₁_apply {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    sliceEquiv₂ hfmt hr₂ α₁ = sliceEquiv₁ hfmt hr₁ α₂ := by
  have hl : unitalBilinOfFullRankSlices hfmt hr₁ hr₂
      (sliceEquiv₂ hfmt hr₂ α₁) (sliceEquiv₁ hfmt hr₁ α₂) = sliceEquiv₁ hfmt hr₁ α₂ := by
    rw [unitalBilinOfFullRankSlices_sliceEquiv, sliceEquiv₁_apply]
  have hr : unitalBilinOfFullRankSlices hfmt hr₁ hr₂
      (sliceEquiv₂ hfmt hr₂ α₁) (sliceEquiv₁ hfmt hr₁ α₂) = sliceEquiv₂ hfmt hr₂ α₁ := by
    rw [unitalBilinOfFullRankSlices_eq_flatten₂, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, sliceEquiv₂_apply]
  exact hr.symm.trans hl

/-- `unitalBilinOfFullRankSlices hfmt hr₁ hr₂` is unital with two-sided identity
`sliceEquiv₂ hfmt hr₂ α₁ = sliceEquiv₁ hfmt hr₁ α₂`. -/
theorem isUnitalBilinWith_unitalBilinOfFullRankSlices {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    IsUnitalBilinWith (unitalBilinOfFullRankSlices hfmt hr₁ hr₂) (sliceEquiv₂ hfmt hr₂ α₁) := by
  rw [isUnitalBilinWith_def]
  intro x
  refine ⟨?_, ?_⟩
  · rw [unitalBilinOfFullRankSlices_apply, LinearEquiv.symm_apply_apply,
      ← sliceEquiv₁_apply hfmt hr₁, LinearEquiv.apply_symm_apply]
  · rw [sliceEquiv₂_apply_eq_sliceEquiv₁_apply hfmt hr₁ hr₂,
      unitalBilinOfFullRankSlices_eq_flatten₂, LinearEquiv.symm_apply_apply,
      ← sliceEquiv₂_apply hfmt hr₂, LinearEquiv.apply_symm_apply]

/-- `unitalBilinOfFullRankSlices hfmt hr₁ hr₂` is a unital bilinear map. -/
theorem isUnitalBilin_unitalBilinOfFullRankSlices {T : Tensor3 k V₁ V₂ V₃} {n : ℕ}
    (hfmt : HasFormat k V₁ V₂ V₃ n n n) {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    IsUnitalBilin (unitalBilinOfFullRankSlices hfmt hr₁ hr₂) :=
  (isUnitalBilin_def _).mpr
    ⟨sliceEquiv₂ hfmt hr₂ α₁, isUnitalBilinWith_unitalBilinOfFullRankSlices hfmt hr₁ hr₂⟩

/-- `T` is equivalent as a three-way tensor to the structural tensor of
`unitalBilinOfFullRankSlices hfmt hr₁ hr₂`. -/
theorem isEquivalent_bilinEquivTensor_unitalBilinOfFullRankSlices [FiniteDimensional k V₃]
    {T : Tensor3 k V₁ V₂ V₃} {n : ℕ} (hfmt : HasFormat k V₁ V₂ V₃ n n n)
    {α₁ : Module.Dual k V₁} {α₂ : Module.Dual k V₂}
    (hr₁ : tensor2Rank (flatten₁ T α₁) = n) (hr₂ : tensor2Rank (flatten₂ T α₂) = n) :
    IsEquivalent T (bilinEquivTensor (unitalBilinOfFullRankSlices hfmt hr₁ hr₂)) := by
  rw [bilinEquivTensor_unitalBilinOfFullRankSlices]
  exact (IsEquivalent.of_equivTensor3 _ _ _ T).symm

/-- Every binding tensor `T ∈ V₁ ⊗ V₂ ⊗ V₃` is equivalent to the structural tensor of a unital
bilinear map on `V₃`. -/
theorem IsBinding.exists_isEquivalent_unitalBilin [FiniteDimensional k V₃]
    {T : Tensor3 k V₁ V₂ V₃} (hT : IsBinding T) :
    ∃ φ : V₃ →ₗ[k] V₃ →ₗ[k] V₃, IsUnitalBilin φ ∧ IsEquivalent T (bilinEquivTensor φ) := by
  obtain ⟨n, hfmt, α₁, α₂, hr₁, hr₂⟩ := (isBinding_def T).mp hT
  exact ⟨unitalBilinOfFullRankSlices hfmt hr₁ hr₂,
    isUnitalBilin_unitalBilinOfFullRankSlices hfmt hr₁ hr₂,
    isEquivalent_bilinEquivTensor_unitalBilinOfFullRankSlices hfmt hr₁ hr₂⟩

/-- Every binding tensor is concise. -/
theorem IsBinding.isConcise {T : Tensor3 k V₁ V₂ V₃} (hT : IsBinding T) : IsConcise T := by
  obtain ⟨n, hfmt, α₁, α₂, hr₁, hr₂⟩ := (isBinding_def T).mp hT
  obtain ⟨_, _, _, _, _, _⟩ := (hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt
  let φ := unitalBilinOfFullRankSlices hfmt hr₁ hr₂
  have hconc : IsConcise (bilinEquivTensor φ) :=
    (isUnitalBilin_unitalBilinOfFullRankSlices hfmt hr₁ hr₂).isConcise_bilinEquivTensor
  rw [bilinEquivTensor_unitalBilinOfFullRankSlices] at hconc
  exact (isConcise_equivTensor3_iff _ _ _ T).mp hconc

/-- Over an algebraically closed field `k`, a binding tensor `T ∈ V₁ ⊗ V₂ ⊗ V₃` has minimal
border rank if and only if `T` is equivalent to the structural tensor of a smoothable bilinear
map on `V₃`. -/
theorem IsBinding.hasMinimalBorderRank_iff_exists_smoothableBilin
    [IsAlgClosed k] [FiniteDimensional k V₃] {T : Tensor3 k V₁ V₂ V₃} (hT : IsBinding T) :
    HasMinimalBorderRank T ↔
      ∃ φ : V₃ →ₗ[k] V₃ →ₗ[k] V₃, IsSmoothableBilin φ ∧ IsEquivalent T (bilinEquivTensor φ) := by
  obtain ⟨n, hfmt, α₁, α₂, hr₁, hr₂⟩ := (isBinding_def T).mp hT
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := (hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt
  refine ⟨fun hmbr ↦ ?_, fun ⟨φ, hSmooth, hEq⟩ ↦ ?_⟩
  · let φ := unitalBilinOfFullRankSlices hfmt hr₁ hr₂
    have hEq : IsEquivalent T (bilinEquivTensor φ) :=
      isEquivalent_bilinEquivTensor_unitalBilinOfFullRankSlices hfmt hr₁ hr₂
    have hmbr_φ : HasMinimalBorderRank (bilinEquivTensor φ) :=
      (hEq.hasMinimalBorderRank_iff
        (by rw [Subspace.dual_finrank_eq, h₁, h₃])
        (by rw [Subspace.dual_finrank_eq, h₂, h₃]) rfl).mp hmbr
    exact ⟨φ, (hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin
      (isUnitalBilin_unitalBilinOfFullRankSlices hfmt hr₁ hr₂)).mp hmbr_φ, hEq⟩
  · have hmbr_φ : HasMinimalBorderRank (bilinEquivTensor φ) :=
      (hasMinimalBorderRank_bilinEquivTensor_iff_isSmoothableBilin
        ((isSmoothableBilin_def φ).mp hSmooth).1).mpr hSmooth
    exact (hEq.hasMinimalBorderRank_iff
      (by rw [Subspace.dual_finrank_eq, h₁, h₃])
      (by rw [Subspace.dual_finrank_eq, h₂, h₃]) rfl).mpr hmbr_φ

/-- Over an algebraically closed field `k`, a binding tensor `T ∈ V₁ ⊗ V₂ ⊗ V₃` has minimal
border rank if and only if `T` is equivalent to `algTensor k A` for some finite-dimensional
commutative unital smoothable `k`-algebra `A`. -/
theorem IsBinding.hasMinimalBorderRank_iff_exists_smoothableAlgebra
    [IsAlgClosed k] {T : Tensor3 k V₁ V₂ V₃} (hT : IsBinding T) :
    HasMinimalBorderRank T ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : FiniteDimensional k A),
        IsSmoothableAlgebra k A ∧ IsEquivalent T (algTensor k A) := by
  obtain ⟨n, hfmt, α₁, α₂, hr₁, hr₂⟩ := (isBinding_def T).mp hT
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := (hasFormat_def k V₁ V₂ V₃ n n n).mp hfmt
  rw [hT.hasMinimalBorderRank_iff_exists_smoothableBilin]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hSmooth, hEq⟩
    obtain ⟨A, instR, instA, instFD, hSmoothA, hIso⟩ := hSmooth.exists_isSmoothableAlgebra
    exact ⟨A, instR, instA, instFD, hSmoothA,
      (algTensor_def k A).symm ▸ hEq.trans hIso.isEquivalent_bilinEquivTensor⟩
  · rintro ⟨A, instR, instA, instFD, hSmoothA, hEq⟩
    have hconcT : IsConcise T := hT.isConcise
    have hconcA : IsConcise (algTensor k A) := by
      rw [algTensor_def]
      exact (algMulBilin_def k A ▸ isUnitalBilin_mul).isConcise_bilinEquivTensor
    have hdimA : Module.finrank k A = Module.finrank k V₃ := by
      have hle₁ : Module.finrank k V₃ ≤ Module.finrank k A := by
        rw [← (isConcise_iff_finrank_range_flatten.mp hconcT).2.2]
        exact ((isEquivalent_def _ _).mp hEq).1.isDegeneration.finrank_range_flatten₃_le
      have hle₂ : Module.finrank k A ≤ Module.finrank k V₃ := by
        rw [← (isConcise_iff_finrank_range_flatten.mp hconcA).2.2]
        exact ((isEquivalent_def _ _).mp hEq).2.isDegeneration.finrank_range_flatten₃_le
      exact le_antisymm hle₂ hle₁
    let e : V₃ ≃ₗ[k] A := LinearEquiv.ofFinrankEq V₃ A hdimA.symm
    let φ : V₃ →ₗ[k] V₃ →ₗ[k] V₃ :=
      ((algMulBilin k A).compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap
    have hIso : IsNonAssocIso φ (algMulBilin k A) :=
      (isNonAssocIso_def _ _).mpr ⟨e, fun x y ↦ by simp [φ]⟩
    have hφ_unit : IsUnitalBilin φ := by
      refine (isUnitalBilin_def φ).mpr ⟨e.symm 1, (isUnitalBilinWith_def φ _).mpr fun x ↦ ?_⟩
      exact ⟨by simp [φ], by simp [φ]⟩
    have hSmooth_φ : IsSmoothableBilin φ := by
      rw [isSmoothableBilin_def, hdimA.symm]
      exact ⟨hφ_unit, hIso.isAlgDegeneration_left ((isSmoothableAlgebra_def k A).mp hSmoothA)⟩
    exact ⟨φ, hSmooth_φ,
      (algTensor_def k A ▸ hEq).trans hIso.isEquivalent_bilinEquivTensor.symm⟩

end MinimalBorderRankAndBinding

end Papers.arxiv_1606_04253
