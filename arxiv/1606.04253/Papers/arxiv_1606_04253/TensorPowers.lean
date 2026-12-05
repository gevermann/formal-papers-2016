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

public import Papers.arxiv_1606_04253.Substitution

import Mathlib.Tactic.Ring

/-!
# Tensor Products and Tensor Powers of Bilinear Maps and 3-Tensors

This module develops tensor products and iterated tensor powers of bilinear maps and three-way
tensors used in Section 4.1 (lines 502–527) of Bläser and Lysikov (`arXiv:1606.04253v1`).

## Main declarations

* `Papers.arxiv_1606_04253.tensorProdBilin`, `Papers.arxiv_1606_04253.tensorProdTensor3`,
  `Papers.arxiv_1606_04253.IsRestriction.tensorProdTensor3`,
  `Papers.arxiv_1606_04253.IsEquivalent.tensorProdTensor3`,
  `Papers.arxiv_1606_04253.tensorProdTensor3_bilinEquivTensor`,
  `Papers.arxiv_1606_04253.isEquivalent_tensorProdTensor3_bilinEquivTensor`: tensor products of
  bilinear maps and 3-tensors and compatibility with `bilinEquivTensor`.
* `Papers.arxiv_1606_04253.minBilinSliceRank_compl₁₂_compr₂`: invariance of `minBilinSliceRank`
  under linear equivalences.
* `Papers.arxiv_1606_04253.tensorPowSpace`, `Papers.arxiv_1606_04253.tensorPowSpaceZeroEquiv`,
  `Papers.arxiv_1606_04253.tensorPowSpaceSuccEquiv`,
  `Papers.arxiv_1606_04253.tensorPowBilin`, `Papers.arxiv_1606_04253.tensorPowTensor3`,
  `Papers.arxiv_1606_04253.finrank_tensorPowSpace`,
  `Papers.arxiv_1606_04253.IsEquivalent.tensorPowTensor3`,
  `Papers.arxiv_1606_04253.isEquivalent_tensorPowTensor3_one`,
  `Papers.arxiv_1606_04253.isEquivalent_tensorPowTensor3_bilinEquivTensor`: iterated tensor
  powers of spaces, bilinear maps, and 3-tensors, dimensions, and `bilinEquivTensor` compatibility.

## Source correspondence

* Section 4.1 (lines 502–527) of `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

section TensorProdAndPow

/-! ### Tensor products of bilinear maps and 3-tensors -/

section CommRing

variable {k U₁ V₁ W₁ U₂ V₂ W₂ U₁' V₁' W₁' U₂' V₂' W₂' : Type*} [CommRing k]
  [AddCommGroup U₁] [Module k U₁] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₁] [Module k W₁] [AddCommGroup U₂] [Module k U₂]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₂] [Module k W₂]
  [AddCommGroup U₁'] [Module k U₁'] [AddCommGroup V₁'] [Module k V₁']
  [AddCommGroup W₁'] [Module k W₁'] [AddCommGroup U₂'] [Module k U₂']
  [AddCommGroup V₂'] [Module k V₂'] [AddCommGroup W₂'] [Module k W₂']

/-- Tensor product `φ ⊗ ψ : (U₁ ⊗ U₂) →ₗ (V₁ ⊗ V₂) →ₗ (W₁ ⊗ W₂)` of two bilinear maps. -/
def tensorProdBilin (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) (ψ : U₂ →ₗ[k] V₂ →ₗ[k] W₂) :
    (U₁ ⊗[k] U₂) →ₗ[k] (V₁ ⊗[k] V₂) →ₗ[k] (W₁ ⊗[k] W₂) :=
  TensorProduct.map₂ φ ψ

theorem tensorProdBilin_def (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) (ψ : U₂ →ₗ[k] V₂ →ₗ[k] W₂) :
    tensorProdBilin φ ψ = TensorProduct.map₂ φ ψ := by rfl

@[simp] theorem tensorProdBilin_tmul (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) (ψ : U₂ →ₗ[k] V₂ →ₗ[k] W₂)
    (u₁ : U₁) (u₂ : U₂) (v₁ : V₁) (v₂ : V₂) :
    tensorProdBilin φ ψ (u₁ ⊗ₜ[k] u₂) (v₁ ⊗ₜ[k] v₂) = (φ u₁ v₁) ⊗ₜ[k] (ψ u₂ v₂) := by
  simp [tensorProdBilin, TensorProduct.map₂]

/-- Tensor product `T₁ ⊗ T₂` of two 3-tensors, reordering modes to
`Tensor3 k (U₁ ⊗ U₂) (V₁ ⊗ V₂) (W₁ ⊗ W₂)`. -/
def tensorProdTensor3 (T₁ : Tensor3 k U₁ V₁ W₁) (T₂ : Tensor3 k U₂ V₂ W₂) :
    Tensor3 k (U₁ ⊗[k] U₂) (V₁ ⊗[k] V₂) (W₁ ⊗[k] W₂) :=
  TensorProduct.congr (TensorProduct.tensorTensorTensorComm k U₁ V₁ U₂ V₂)
    (LinearEquiv.refl k (W₁ ⊗[k] W₂))
    (TensorProduct.tensorTensorTensorComm k (U₁ ⊗[k] V₁) W₁ (U₂ ⊗[k] V₂) W₂ (T₁ ⊗ₜ[k] T₂))

@[simp] theorem tensorProdTensor3_pureTensor3 (u₁ : U₁) (v₁ : V₁) (w₁ : W₁)
    (u₂ : U₂) (v₂ : V₂) (w₂ : W₂) :
    tensorProdTensor3 (k := k) (pureTensor3 u₁ v₁ w₁) (pureTensor3 u₂ v₂ w₂) =
      pureTensor3 (u₁ ⊗ₜ[k] u₂) (v₁ ⊗ₜ[k] v₂) (w₁ ⊗ₜ[k] w₂) := by
  simp [tensorProdTensor3, pureTensor3_def]

@[simp] theorem tensorProdTensor3_zero_left (T₂ : Tensor3 k U₂ V₂ W₂) :
    tensorProdTensor3 (0 : Tensor3 k U₁ V₁ W₁) T₂ = 0 := by
  simp [tensorProdTensor3]

@[simp] theorem tensorProdTensor3_zero_right (T₁ : Tensor3 k U₁ V₁ W₁) :
    tensorProdTensor3 T₁ (0 : Tensor3 k U₂ V₂ W₂) = 0 := by
  simp [tensorProdTensor3]

theorem tensorProdTensor3_add_left (T₁ T₁' : Tensor3 k U₁ V₁ W₁) (T₂ : Tensor3 k U₂ V₂ W₂) :
    tensorProdTensor3 (T₁ + T₁') T₂ = tensorProdTensor3 T₁ T₂ + tensorProdTensor3 T₁' T₂ := by
  simp [tensorProdTensor3, TensorProduct.add_tmul]

theorem tensorProdTensor3_add_right (T₁ : Tensor3 k U₁ V₁ W₁) (T₂ T₂' : Tensor3 k U₂ V₂ W₂) :
    tensorProdTensor3 T₁ (T₂ + T₂') = tensorProdTensor3 T₁ T₂ + tensorProdTensor3 T₁ T₂' := by
  simp [tensorProdTensor3, TensorProduct.tmul_add]

theorem tensorProdTensor3_mapTensor3
    (F₁ : U₁ →ₗ[k] U₁') (F₂ : V₁ →ₗ[k] V₁') (F₃ : W₁ →ₗ[k] W₁')
    (G₁ : U₂ →ₗ[k] U₂') (G₂ : V₂ →ₗ[k] V₂') (G₃ : W₂ →ₗ[k] W₂')
    (T₁ : Tensor3 k U₁ V₁ W₁) (T₂ : Tensor3 k U₂ V₂ W₂) :
    tensorProdTensor3 (mapTensor3 F₁ F₂ F₃ T₁) (mapTensor3 G₁ G₂ G₃ T₂) =
      mapTensor3 (TensorProduct.map F₁ G₁) (TensorProduct.map F₂ G₂) (TensorProduct.map F₃ G₃)
        (tensorProdTensor3 T₁ T₂) := by
  induction T₁ using Tensor3.induction_on with
  | pure u₁ v₁ w₁ =>
    induction T₂ using Tensor3.induction_on with
    | pure u₂ v₂ w₂ => simp
    | add x y hx hy =>
      rw [map_add, tensorProdTensor3_add_right, tensorProdTensor3_add_right, map_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, tensorProdTensor3_add_left, tensorProdTensor3_add_left, map_add, hx, hy]

theorem IsRestriction.tensorProdTensor3
    {T₁' : Tensor3 k U₁' V₁' W₁'} {T₁ : Tensor3 k U₁ V₁ W₁}
    {T₂' : Tensor3 k U₂' V₂' W₂'} {T₂ : Tensor3 k U₂ V₂ W₂}
    (h₁ : IsRestriction T₁' T₁) (h₂ : IsRestriction T₂' T₂) :
    IsRestriction (tensorProdTensor3 T₁' T₂') (tensorProdTensor3 T₁ T₂) := by
  rcases isRestriction_iff.1 h₁ with ⟨F₁, F₂, F₃, rfl⟩
  rcases isRestriction_iff.1 h₂ with ⟨G₁, G₂, G₃, rfl⟩
  refine isRestriction_iff.2 ⟨TensorProduct.map F₁ G₁, TensorProduct.map F₂ G₂,
    TensorProduct.map F₃ G₃, ?_⟩
  exact tensorProdTensor3_mapTensor3 F₁ F₂ F₃ G₁ G₂ G₃ T₁ T₂

theorem IsEquivalent.tensorProdTensor3
    {T₁' : Tensor3 k U₁' V₁' W₁'} {T₁ : Tensor3 k U₁ V₁ W₁}
    {T₂' : Tensor3 k U₂' V₂' W₂'} {T₂ : Tensor3 k U₂ V₂ W₂}
    (h₁ : IsEquivalent T₁' T₁) (h₂ : IsEquivalent T₂' T₂) :
    IsEquivalent (tensorProdTensor3 T₁' T₂') (tensorProdTensor3 T₁ T₂) := by
  rw [isEquivalent_def] at h₁ h₂ ⊢
  exact ⟨h₁.1.tensorProdTensor3 h₂.1, h₁.2.tensorProdTensor3 h₂.2⟩

end CommRing

section FieldTensorProd

variable {k U₁ V₁ W₁ U₂ V₂ W₂ U' V' W' : Type*} [Field k]
  [AddCommGroup U₁] [Module k U₁] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₁] [Module k W₁] [AddCommGroup U₂] [Module k U₂]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₂] [Module k W₂]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- Invariance of `minBilinSliceRank` under linear equivalences in all three arguments. -/
theorem minBilinSliceRank_compl₁₂_compr₂
    (eU : U' ≃ₗ[k] U₁) (eV : V' ≃ₗ[k] V₁) (eW : W₁ ≃ₗ[k] W') (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) :
    minBilinSliceRank ((φ.compl₁₂ eU.toLinearMap eV.toLinearMap).compr₂ eW.toLinearMap) =
      minBilinSliceRank φ := by
  rw [minBilinSliceRank_def, minBilinSliceRank_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hrng (u' : U') :
      LinearMap.range (((φ.compl₁₂ eU.toLinearMap eV.toLinearMap).compr₂ eW.toLinearMap) u') =
        (LinearMap.range (φ (eU u'))).map eW.toLinearMap := by
    ext w'
    simp only [LinearMap.mem_range, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearEquiv.coe_coe, Submodule.mem_map]
    exact ⟨fun ⟨v', hv'⟩ ↦ ⟨φ (eU u') (eV v'), ⟨eV v', rfl⟩, hv'⟩,
      fun ⟨w, ⟨v, hv⟩, hw⟩ ↦ ⟨eV.symm v, by simp [hv, hw]⟩⟩
  refine ⟨fun ⟨u', hu', hr⟩ ↦
      ⟨eU u', fun h0 ↦ hu' (eU.injective (h0.trans (map_zero eU).symm)), ?_⟩,
    fun ⟨u, hu, hr⟩ ↦
      ⟨eU.symm u, fun h0 ↦ hu (eU.symm.injective (h0.trans (map_zero eU.symm).symm)), ?_⟩⟩
  · have h := hrng u'
    rw [h, LinearEquiv.finrank_map_eq] at hr
    exact hr
  · have h := hrng (eU.symm u)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h, LinearEquiv.finrank_map_eq]
    exact hr

variable [FiniteDimensional k U₁] [FiniteDimensional k V₁]
  [FiniteDimensional k U₂] [FiniteDimensional k V₂]

/-- Compatibility of `equivTensor3` and `bilinEquivTensor` under linear equivalences. -/
theorem equivTensor3_dualMap_bilinEquivTensor
    [FiniteDimensional k U'] [FiniteDimensional k V']
    (eU : U' ≃ₗ[k] U₁) (eV : V' ≃ₗ[k] V₁) (eW : W₁ ≃ₗ[k] W') (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) :
    equivTensor3 eU.dualMap eV.dualMap eW (bilinEquivTensor φ) =
      bilinEquivTensor ((φ.compl₁₂ eU.toLinearMap eV.toLinearMap).compr₂ eW.toLinearMap) := by
  rw [equivTensor3_apply,
    show eU.dualMap.toLinearMap = Module.Dual.transpose eU.toLinearMap from rfl,
    show eV.dualMap.toLinearMap = Module.Dual.transpose eV.toLinearMap from rfl]
  exact mapTensor3_dualMap_bilinEquivTensor eU.toLinearMap eV.toLinearMap eW.toLinearMap φ

/-- Compatibility of `tensorProdTensor3` and `tensorProdBilin` under `bilinEquivTensor`. -/
theorem tensorProdTensor3_bilinEquivTensor
    (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) (ψ : U₂ →ₗ[k] V₂ →ₗ[k] W₂) :
    equivTensor3 (TensorProduct.dualDistribEquiv k U₁ U₂)
        (TensorProduct.dualDistribEquiv k V₁ V₂) (LinearEquiv.refl k (W₁ ⊗[k] W₂))
        (tensorProdTensor3 (bilinEquivTensor φ) (bilinEquivTensor ψ)) =
      bilinEquivTensor (tensorProdBilin φ ψ) := by
  apply tensorToBilin_bijective.injective
  rw [tensorToBilin_bilinEquivTensor]
  refine TensorProduct.ext' fun u₁ u₂ ↦ TensorProduct.ext' fun v₁ v₂ ↦ ?_
  rw [tensorProdBilin_tmul]
  have hgen (T₁ : Tensor3 k (Module.Dual k U₁) (Module.Dual k V₁) W₁)
      (T₂ : Tensor3 k (Module.Dual k U₂) (Module.Dual k V₂) W₂) :
      tensorToBilin (equivTensor3 (TensorProduct.dualDistribEquiv k U₁ U₂)
        (TensorProduct.dualDistribEquiv k V₁ V₂) (LinearEquiv.refl k (W₁ ⊗[k] W₂))
        (tensorProdTensor3 T₁ T₂)) (u₁ ⊗ₜ[k] u₂) (v₁ ⊗ₜ[k] v₂) =
        (tensorToBilin T₁ u₁ v₁) ⊗ₜ[k] (tensorToBilin T₂ u₂ v₂) := by
    induction T₁ using Tensor3.induction_on with
    | pure α₁ β₁ w₁ =>
      induction T₂ using Tensor3.induction_on with
      | pure α₂ β₂ w₂ =>
        simp only [tensorProdTensor3_pureTensor3, equivTensor3_pureTensor3,
          tensorToBilin_pureTensor3, LinearEquiv.refl_apply]
        change (((TensorProduct.dualDistribEquiv k U₁ U₂).toLinearMap (α₁ ⊗ₜ[k] α₂))
            (u₁ ⊗ₜ[k] u₂) *
          ((TensorProduct.dualDistribEquiv k V₁ V₂).toLinearMap (β₁ ⊗ₜ[k] β₂))
            (v₁ ⊗ₜ[k] v₂)) • (w₁ ⊗ₜ[k] w₂) = _
        rw [TensorProduct.toLinearMap_dualDistribEquiv, TensorProduct.toLinearMap_dualDistribEquiv,
          TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply]
        simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
        congr 1; ring
      | add x y hx hy =>
        rw [tensorProdTensor3_add_right, map_add, map_add, LinearMap.add_apply,
          LinearMap.add_apply, map_add, LinearMap.add_apply, LinearMap.add_apply,
          TensorProduct.tmul_add, hx, hy]
    | add x y hx hy =>
      rw [tensorProdTensor3_add_left, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, map_add, LinearMap.add_apply, LinearMap.add_apply,
        TensorProduct.add_tmul, hx, hy]
  simpa using hgen (bilinEquivTensor φ) (bilinEquivTensor ψ)

theorem isEquivalent_tensorProdTensor3_bilinEquivTensor
    (φ : U₁ →ₗ[k] V₁ →ₗ[k] W₁) (ψ : U₂ →ₗ[k] V₂ →ₗ[k] W₂) :
    IsEquivalent (tensorProdTensor3 (bilinEquivTensor φ) (bilinEquivTensor ψ))
      (bilinEquivTensor (tensorProdBilin φ ψ)) :=
  tensorProdTensor3_bilinEquivTensor φ ψ ▸ (IsEquivalent.of_equivTensor3 _ _ _ _).symm

end FieldTensorProd

/-! ### Iterated tensor powers of spaces, bilinear maps, and 3-tensors -/

/-- Auxiliary recursive bundle carrying the `n`-fold tensor power module `V^{\otimes n}` over `k`
together with its `AddCommGroup` and `Module` structures. -/
@[expose] noncomputable def tensorPowData.{u, v} (k : Type u) [CommRing k]
    (V : Type v) [AddCommGroup V] [Module k V] :
    ℕ → Σ' (M : Type (max u v)) (g : AddCommGroup M), @Module k M _ g.toAddCommMonoid
  | 0 => ⟨PUnit.{v + 1} → k, inferInstance, inferInstance⟩
  | n + 1 =>
    let p := tensorPowData k V n
    let _ := p.2.1; let _ := p.2.2
    ⟨V ⊗[k] p.1, inferInstance, inferInstance⟩

/-- `n`-fold tensor power `V^{\otimes n}` over `k` (with `V^{\otimes 0} = PUnit → k ≃ k`). -/
@[expose] noncomputable def tensorPowSpace.{u, v} (k : Type u) [CommRing k]
    (V : Type v) [AddCommGroup V] [Module k V] (n : ℕ) : Type (max u v) :=
  (tensorPowData k V n).1

noncomputable instance instAddCommGroupTensorPowSpace.{u, v} (k : Type u) [CommRing k]
    (V : Type v) [AddCommGroup V] [Module k V] (n : ℕ) :
    AddCommGroup (tensorPowSpace k V n) :=
  (tensorPowData k V n).2.1

noncomputable instance instModuleTensorPowSpace.{u, v} (k : Type u) [CommRing k]
    (V : Type v) [AddCommGroup V] [Module k V] (n : ℕ) :
    Module k (tensorPowSpace k V n) :=
  (tensorPowData k V n).2.2

/-- `k`-linear equivalence `tensorPowSpace k V 0 ≃ₗ[k] (PUnit → k)`. -/
noncomputable def tensorPowSpaceZeroEquiv.{u, v} (k : Type u) [CommRing k]
    (V : Type v) [AddCommGroup V] [Module k V] :
    tensorPowSpace k V 0 ≃ₗ[k] (PUnit.{v + 1} → k) :=
  LinearEquiv.refl k _

/-- `k`-linear equivalence `tensorPowSpace k V (n + 1) ≃ₗ[k] V ⊗[k] tensorPowSpace k V n`. -/
noncomputable def tensorPowSpaceSuccEquiv.{u, v} (k : Type u) [CommRing k]
    (V : Type v) [AddCommGroup V] [Module k V] (n : ℕ) :
    tensorPowSpace k V (n + 1) ≃ₗ[k] (V ⊗[k] tensorPowSpace k V n) :=
  LinearEquiv.refl k _

/-- `n`-fold tensor power of a bilinear map `φ : U →ₗ V →ₗ W`. -/
noncomputable def tensorPowBilin {k U V W : Type*} [CommRing k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (φ : U →ₗ[k] V →ₗ[k] W) :
    ∀ n : ℕ, tensorPowSpace k U n →ₗ[k] tensorPowSpace k V n →ₗ[k] tensorPowSpace k W n
  | 0 =>
    ((LinearMap.mk₂ k (fun x y _ ↦ x PUnit.unit * y PUnit.unit)
      (fun _ _ _ ↦ funext fun _ ↦ add_mul _ _ _)
      (fun c x y ↦ funext fun _ ↦ by
        change (c * x PUnit.unit) * y PUnit.unit = c * (x PUnit.unit * y PUnit.unit); ring)
      (fun _ _ _ ↦ funext fun _ ↦ mul_add _ _ _)
      (fun c x y ↦ funext fun _ ↦ by
        change x PUnit.unit * (c * y PUnit.unit) = c * (x PUnit.unit * y PUnit.unit); ring)).compl₁₂
      (tensorPowSpaceZeroEquiv k U).toLinearMap
      (tensorPowSpaceZeroEquiv k V).toLinearMap).compr₂
      (tensorPowSpaceZeroEquiv k W).symm.toLinearMap
  | n + 1 =>
    ((tensorProdBilin φ (tensorPowBilin φ n)).compl₁₂
      (tensorPowSpaceSuccEquiv k U n).toLinearMap
      (tensorPowSpaceSuccEquiv k V n).toLinearMap).compr₂
      (tensorPowSpaceSuccEquiv k W n).symm.toLinearMap

/-- `n`-fold tensor power of a 3-tensor `T : Tensor3 k V₁ V₂ V₃`. -/
noncomputable def tensorPowTensor3 {k V₁ V₂ V₃ : Type*} [CommRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup V₃] [Module k V₃] (T : Tensor3 k V₁ V₂ V₃) :
    ∀ n : ℕ, Tensor3 k (tensorPowSpace k V₁ n) (tensorPowSpace k V₂ n) (tensorPowSpace k V₃ n)
  | 0 => equivTensor3 (tensorPowSpaceZeroEquiv k V₁).symm
    (tensorPowSpaceZeroEquiv k V₂).symm (tensorPowSpaceZeroEquiv k V₃).symm
    (pureTensor3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
  | n + 1 => equivTensor3 (tensorPowSpaceSuccEquiv k V₁ n).symm
    (tensorPowSpaceSuccEquiv k V₂ n).symm (tensorPowSpaceSuccEquiv k V₃ n).symm
    (tensorProdTensor3 T (tensorPowTensor3 T n))

section PowSimp
variable {k U V W V₁ V₂ V₃ : Type*} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]

theorem tensorPowBilin_zero (φ : U →ₗ[k] V →ₗ[k] W) (x : tensorPowSpace k U 0)
    (y : tensorPowSpace k V 0) :
    tensorPowSpaceZeroEquiv k W (tensorPowBilin φ 0 x y) =
      fun _ ↦ tensorPowSpaceZeroEquiv k U x PUnit.unit *
        tensorPowSpaceZeroEquiv k V y PUnit.unit := by
  simp [tensorPowBilin]

theorem tensorPowBilin_succ (φ : U →ₗ[k] V →ₗ[k] W) (n : ℕ) :
    tensorPowBilin φ (n + 1) =
      ((tensorProdBilin φ (tensorPowBilin φ n)).compl₁₂
        (tensorPowSpaceSuccEquiv k U n).toLinearMap
        (tensorPowSpaceSuccEquiv k V n).toLinearMap).compr₂
        (tensorPowSpaceSuccEquiv k W n).symm.toLinearMap := by rfl

@[simp] theorem tensorPowBilin_succ_tmul (φ : U →ₗ[k] V →ₗ[k] W) (n : ℕ)
    (u : U) (u' : tensorPowSpace k U n) (v : V) (v' : tensorPowSpace k V n) :
    tensorPowBilin φ (n + 1) ((tensorPowSpaceSuccEquiv k U n).symm (u ⊗ₜ[k] u'))
      ((tensorPowSpaceSuccEquiv k V n).symm (v ⊗ₜ[k] v')) =
      (tensorPowSpaceSuccEquiv k W n).symm ((φ u v) ⊗ₜ[k] (tensorPowBilin φ n u' v')) := by
  simp [tensorPowBilin]

theorem tensorPowTensor3_zero (T : Tensor3 k V₁ V₂ V₃) :
    tensorPowTensor3 T 0 = equivTensor3 (tensorPowSpaceZeroEquiv k V₁).symm
      (tensorPowSpaceZeroEquiv k V₂).symm (tensorPowSpaceZeroEquiv k V₃).symm
      (pureTensor3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)) := by rfl

theorem tensorPowTensor3_succ (T : Tensor3 k V₁ V₂ V₃) (n : ℕ) :
    tensorPowTensor3 T (n + 1) = equivTensor3 (tensorPowSpaceSuccEquiv k V₁ n).symm
      (tensorPowSpaceSuccEquiv k V₂ n).symm (tensorPowSpaceSuccEquiv k V₃ n).symm
      (tensorProdTensor3 T (tensorPowTensor3 T n)) := by rfl

end PowSimp

private noncomputable def punitFunEquiv.{u, v, w} (k : Type u) [CommRing k] :
    (PUnit.{v + 1} → k) ≃ₗ[k] (PUnit.{w + 1} → k) where
  toFun := fun x _ ↦ x PUnit.unit
  invFun := fun x _ ↦ x PUnit.unit
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  left_inv := fun _ ↦ funext fun _ ↦ rfl
  right_inv := fun _ ↦ funext fun _ ↦ rfl

private noncomputable def tensorPowOneEquiv (k : Type*) [CommRing k] (M : Type*)
    [AddCommGroup M] [Module k M] : tensorPowSpace k M 1 ≃ₗ[k] M :=
  (tensorPowSpaceSuccEquiv k M 0).trans <|
    (TensorProduct.congr (LinearEquiv.refl k M) (tensorPowSpaceZeroEquiv k M)).trans <|
    { toFun := TensorProduct.lift
        (LinearMap.mk₂ k (fun m c ↦ c PUnit.unit • m)
          (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
          (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ by
            rw [Pi.smul_apply, smul_eq_mul, smul_smul]))
      invFun := fun m ↦ m ⊗ₜ[k] (fun _ ↦ 1)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul m c =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          have hc : c = c PUnit.unit • (fun _ ↦ (1 : k)) := funext fun _ ↦ by simp
          conv_rhs => rw [hc, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        | add x y hx hy =>
          dsimp only at hx hy ⊢
          rw [map_add, TensorProduct.add_tmul, hx, hy]
      right_inv := fun m ↦ by simp }

private lemma tensorPowOneEquiv_symm_tmul (k : Type*) [CommRing k] (M : Type*)
    [AddCommGroup M] [Module k M] (m : M) :
    (tensorPowOneEquiv k M).symm m =
      (tensorPowSpaceSuccEquiv k M 0).symm
        (m ⊗ₜ[k] (tensorPowSpaceZeroEquiv k M).symm (fun _ ↦ 1)) := by rfl

private noncomputable def punitDualEquiv.{u, v} (k : Type u) [CommRing k] :
    (PUnit.{v + 1} → k) ≃ₗ[k] Module.Dual k (PUnit.{v + 1} → k) where
  toFun := fun c ↦ c PUnit.unit • LinearMap.proj PUnit.unit
  invFun := fun α _ ↦ α (fun _ ↦ 1)
  map_add' := fun c₁ c₂ ↦ LinearMap.ext fun v ↦ by simp [add_mul]
  map_smul' := fun r c ↦ LinearMap.ext fun v ↦ by simp [mul_assoc]
  left_inv := fun c ↦ funext fun _ ↦ by simp
  right_inv := fun α ↦ LinearMap.ext fun v ↦ by
    have hv : v = v PUnit.unit • (fun _ ↦ (1 : k)) := funext fun _ ↦ by simp
    change (α (fun _ ↦ 1) • LinearMap.proj PUnit.unit) v = α v
    rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    conv_rhs => rw [hv, map_smul, smul_eq_mul]
    ring

section FieldPow

variable {k U V W V₁ V₂ V₃ V₁' V₂' V₃' : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
  [AddCommGroup V₁'] [Module k V₁'] [AddCommGroup V₂'] [Module k V₂']
  [AddCommGroup V₃'] [Module k V₃']

instance instFiniteDimensionalTensorPowSpace [FiniteDimensional k V] :
    ∀ n : ℕ, FiniteDimensional k (tensorPowSpace k V n)
  | 0 => Module.Finite.equiv (tensorPowSpaceZeroEquiv k V).symm
  | n + 1 =>
    let _ := instFiniteDimensionalTensorPowSpace n
    Module.Finite.equiv (tensorPowSpaceSuccEquiv k V n).symm

@[simp] theorem finrank_tensorPowSpace [FiniteDimensional k V] (n : ℕ) :
    Module.finrank k (tensorPowSpace k V n) = Module.finrank k V ^ n := by
  induction n with
  | zero =>
    rw [(tensorPowSpaceZeroEquiv k V).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_punit, pow_zero]
  | succ n ih =>
    rw [(tensorPowSpaceSuccEquiv k V n).finrank_eq, Module.finrank_tensorProduct, ih, pow_succ']

private lemma tensorPowTensor3_one_add (T₁ T₂ : Tensor3 k V₁ V₂ V₃) :
    tensorPowTensor3 (T₁ + T₂) 1 = tensorPowTensor3 T₁ 1 + tensorPowTensor3 T₂ 1 := by
  rw [tensorPowTensor3_succ, tensorPowTensor3_succ, tensorPowTensor3_succ,
    show tensorPowTensor3 (T₁ + T₂) 0 = tensorPowTensor3 T₁ 0 from rfl,
    tensorProdTensor3_add_left, map_add,
    show tensorPowTensor3 T₁ 0 = tensorPowTensor3 T₂ 0 from rfl]

theorem IsEquivalent.tensorPowTensor3 {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k V₁' V₂' V₃'}
    (h : IsEquivalent T₁ T₂) :
    ∀ n : ℕ, IsEquivalent (Papers.arxiv_1606_04253.tensorPowTensor3 T₁ n)
      (Papers.arxiv_1606_04253.tensorPowTensor3 T₂ n)
  | 0 => by
    let e₁ : tensorPowSpace k V₁ 0 ≃ₗ[k] tensorPowSpace k V₁' 0 :=
      (tensorPowSpaceZeroEquiv k V₁).trans
        ((punitFunEquiv k).trans (tensorPowSpaceZeroEquiv k V₁').symm)
    let e₂ : tensorPowSpace k V₂ 0 ≃ₗ[k] tensorPowSpace k V₂' 0 :=
      (tensorPowSpaceZeroEquiv k V₂).trans
        ((punitFunEquiv k).trans (tensorPowSpaceZeroEquiv k V₂').symm)
    let e₃ : tensorPowSpace k V₃ 0 ≃ₗ[k] tensorPowSpace k V₃' 0 :=
      (tensorPowSpaceZeroEquiv k V₃).trans
        ((punitFunEquiv k).trans (tensorPowSpaceZeroEquiv k V₃').symm)
    have heq : equivTensor3 e₁ e₂ e₃ (Papers.arxiv_1606_04253.tensorPowTensor3 T₁ 0) =
        Papers.arxiv_1606_04253.tensorPowTensor3 T₂ 0 := by
      simp [tensorPowTensor3_zero, e₁, e₂, e₃, punitFunEquiv]
    exact heq ▸ (IsEquivalent.of_equivTensor3 e₁ e₂ e₃ _).symm
  | n + 1 => by
    rw [tensorPowTensor3_succ, tensorPowTensor3_succ]
    refine (IsEquivalent.of_equivTensor3 _ _ _ _).trans ?_
    refine (h.tensorProdTensor3 (h.tensorPowTensor3 n)).trans ?_
    exact (IsEquivalent.of_equivTensor3 _ _ _ _).symm

theorem isEquivalent_tensorPowTensor3_one (T : Tensor3 k V₁ V₂ V₃) :
    IsEquivalent (tensorPowTensor3 T 1) T := by
  have heq : equivTensor3 (tensorPowOneEquiv k V₁) (tensorPowOneEquiv k V₂)
      (tensorPowOneEquiv k V₃) (tensorPowTensor3 T 1) = T := by
    induction T using Tensor3.induction_on with
    | pure v₁ v₂ v₃ =>
      rw [tensorPowTensor3_succ, tensorPowTensor3_zero]
      have hp : tensorProdTensor3 (k := k) (pureTensor3 v₁ v₂ v₃)
          (equivTensor3 (tensorPowSpaceZeroEquiv k V₁).symm
            (tensorPowSpaceZeroEquiv k V₂).symm (tensorPowSpaceZeroEquiv k V₃).symm
            (pureTensor3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))) =
          pureTensor3 (v₁ ⊗ₜ[k] (tensorPowSpaceZeroEquiv k V₁).symm (fun _ ↦ 1))
            (v₂ ⊗ₜ[k] (tensorPowSpaceZeroEquiv k V₂).symm (fun _ ↦ 1))
            (v₃ ⊗ₜ[k] (tensorPowSpaceZeroEquiv k V₃).symm (fun _ ↦ 1)) := by simp
      rw [hp, equivTensor3_pureTensor3, equivTensor3_pureTensor3,
        ← tensorPowOneEquiv_symm_tmul, ← tensorPowOneEquiv_symm_tmul,
        ← tensorPowOneEquiv_symm_tmul]
      simp
    | add x y hx hy => rw [tensorPowTensor3_one_add, map_add, hx, hy]
  have h := (IsEquivalent.of_equivTensor3 (tensorPowOneEquiv k V₁) (tensorPowOneEquiv k V₂)
    (tensorPowOneEquiv k V₃) (tensorPowTensor3 T 1)).symm
  rwa [heq] at h

theorem isEquivalent_tensorPowTensor3_bilinEquivTensor
    [FiniteDimensional k U] [FiniteDimensional k V]
    (φ : U →ₗ[k] V →ₗ[k] W) (n : ℕ) :
    IsEquivalent (tensorPowTensor3 (bilinEquivTensor φ) n)
      (bilinEquivTensor (tensorPowBilin φ n)) := by
  induction n with
  | zero =>
    let eU : tensorPowSpace k (Module.Dual k U) 0 ≃ₗ[k] Module.Dual k (tensorPowSpace k U 0) :=
      (tensorPowSpaceZeroEquiv k (Module.Dual k U)).trans
        ((punitFunEquiv k).trans ((punitDualEquiv k).trans (tensorPowSpaceZeroEquiv k U).dualMap))
    let eV : tensorPowSpace k (Module.Dual k V) 0 ≃ₗ[k] Module.Dual k (tensorPowSpace k V 0) :=
      (tensorPowSpaceZeroEquiv k (Module.Dual k V)).trans
        ((punitFunEquiv k).trans ((punitDualEquiv k).trans (tensorPowSpaceZeroEquiv k V).dualMap))
    have heq : equivTensor3 eU eV (LinearEquiv.refl k _)
        (tensorPowTensor3 (bilinEquivTensor φ) 0) = bilinEquivTensor (tensorPowBilin φ 0) := by
      apply tensorToBilin_bijective.injective
      rw [tensorToBilin_bilinEquivTensor]
      ext x y
      apply (tensorPowSpaceZeroEquiv k W).injective
      ext u
      rw [tensorPowTensor3_zero, equivTensor3_pureTensor3, equivTensor3_pureTensor3]
      simp [eU, eV, punitFunEquiv, punitDualEquiv, tensorPowBilin_zero]
    exact heq ▸ (IsEquivalent.of_equivTensor3 _ _ _ _).symm
  | succ n ih =>
    rw [tensorPowTensor3_succ, tensorPowBilin_succ]
    refine (IsEquivalent.of_equivTensor3 _ _ _ _).trans ?_
    refine ((IsEquivalent.refl _).tensorProdTensor3 ih).trans ?_
    refine (isEquivalent_tensorProdTensor3_bilinEquivTensor φ (tensorPowBilin φ n)).trans ?_
    rw [← equivTensor3_dualMap_bilinEquivTensor (tensorPowSpaceSuccEquiv k U n)
      (tensorPowSpaceSuccEquiv k V n) (tensorPowSpaceSuccEquiv k W n).symm]
    exact (IsEquivalent.of_equivTensor3 _ _ _ _).symm

end FieldPow

end TensorProdAndPow

end Papers.arxiv_1606_04253
