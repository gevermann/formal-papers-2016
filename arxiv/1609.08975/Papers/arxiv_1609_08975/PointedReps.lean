module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "From observables and
   states to Hilbert space and back: a 2-categorical adjunction", arXiv:1609.08975 (v2),
   https://arxiv.org/abs/1609.08975, DOI: https://doi.org/10.1007/s10485-018-9522-6. Original
   paper copyright (c) 2016 Arthur J. Parzygnat, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Papers.arxiv_1609_08975.Bicategory
public import Papers.arxiv_1609_08975.StatesAndReps

/-!
# Pointed and Cyclic Representations and the Restriction Pre-Stack Morphism

This module formalizes the first part of Section 5 of Arthur J. Parzygnat, *"From observables and
states to Hilbert space and back: a 2-categorical adjunction"* (`arXiv:1609.08975v2`), under
standard Lean axioms, covering cyclic vectors, pointed and cyclic representations, isometry
characterizations, vector states, and the restriction pre-stack morphism.

## Main declarations

* `Papers.arxiv_1609_08975.IsCyclicVector`, `PointedRepObj`, `PointedRepHom`: pointed
  representations `(π, H, Ω)` (`‖Ω‖ = 1`) and isometric unit-vector-preserving intertwiners.
* `Papers.arxiv_1609_08975.CyclicRepObj`, `cyclicToPointedFunctor`: full subcategory of
  cyclic representations (`Full`, `Faithful`).
* `Papers.arxiv_1609_08975.tfae_isometry_adjoint`, `adjoint_comp_self_eq_id_iff_norm_eq`,
  `adjoint_comp_self_eq_id_iff_inner_eq`, `norm_eq_iff_inner_eq`.
* `Papers.arxiv_1609_08975.PointedRepHom.injective`, `surjective_of_cyclic`,
  `toLinearIsometryEquiv_of_cyclic`, `self_comp_adjoint_of_cyclic`, `isIso_of_cyclic`,
  `subsingleton_of_cyclic`.
* `Papers.arxiv_1609_08975.vectorState`, `normalizedVectorState`, `restObj`,
  `restObj_eq_of_hom`, `restFunctor`: vector states and `PointedRepObj A ⥤ StatesCat A`.
* `Papers.arxiv_1609_08975.pointedRepPullback`, `pointedRepPrestack`, `restNatTrans`,
  `restStrictNatTrans`, `restOplaxTrans`: pointed-representation pre-stack and restriction.

## Source correspondence

* Section 5:
  - Definitions 5.1 and 5.4, Eq. (5.5): `IsCyclicVector`, `PointedRepObj`, `PointedRepHom`,
    `CyclicRepObj`, `cyclicToPointedFunctor`.
  - Lemma 5.9, Remark 5.10: `tfae_isometry_adjoint`, `PointedRepHom.*`, `CyclicRepObj.isIso_hom`.
  - Construction 5.11, Eq. (5.12), Remark 5.13, Lemma 5.15, Proposition 5.19, Remark 5.54:
    `vectorState`, `normalizedVectorState`, `restObj`, `restObj_eq_of_hom`, `restFunctor`.
  - Construction 5.21, Eq. (5.23), Proposition 5.24: `pointedRepPullback`, `pointedRepPrestack`,
    `restNatTrans`, `rest_naturality_eq`, `restStrictNatTrans`, `restOplaxTrans`.
-/

public section

namespace Papers.arxiv_1609_08975

open CategoryTheory CategoryTheory.Bicategory
open scoped ComplexOrder CStarAlgebra InnerProductSpace CategoryTheory.Bicategory
  CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

universe u

/-! ### Hilbert-space isometries and adjoint characterization -/

section IsometryLemma

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- `L† ∘L L = id` iff `L` preserves norms. -/
theorem adjoint_comp_self_eq_id_iff_norm_eq (L : H →L[ℂ] H') :
    L.adjoint.comp L = ContinuousLinearMap.id ℂ H ↔ ∀ ψ : H, ‖L ψ‖ = ‖ψ‖ := by
  simpa only [ContinuousLinearMap.comp_def, ContinuousLinearMap.one_def] using
    L.norm_map_iff_adjoint_comp_self.symm

/-- `L† ∘L L = id` iff `L` preserves inner products. -/
theorem adjoint_comp_self_eq_id_iff_inner_eq (L : H →L[ℂ] H') :
    L.adjoint.comp L = ContinuousLinearMap.id ℂ H ↔ ∀ ψ φ : H, ⟪L ψ, L φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simpa only [ContinuousLinearMap.comp_def, ContinuousLinearMap.one_def] using
    L.inner_map_map_iff_adjoint_comp_self.symm

omit [CompleteSpace H] [CompleteSpace H'] in
/-- `L` preserves norms iff it preserves inner products. -/
theorem norm_eq_iff_inner_eq (L : H →L[ℂ] H') :
    (∀ ψ : H, ‖L ψ‖ = ‖ψ‖) ↔ ∀ ψ φ : H, ⟪L ψ, L φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  LinearMap.norm_map_iff_inner_map_map L

/-- Equivalence of `L† ∘L L = id`, norm preservation, and inner-product preservation. -/
theorem tfae_isometry_adjoint (L : H →L[ℂ] H') :
    List.TFAE [ L.adjoint.comp L = ContinuousLinearMap.id ℂ H,
      ∀ ψ : H, ‖L ψ‖ = ‖ψ‖, ∀ ψ φ : H, ⟪L ψ, L φ⟫_ℂ = ⟪ψ, φ⟫_ℂ ] := by
  tfae_have 1 ↔ 2 := adjoint_comp_self_eq_id_iff_norm_eq L
  tfae_have 2 ↔ 3 := norm_eq_iff_inner_eq L
  tfae_finish

end IsometryLemma

/-! ### Cyclic vectors, pointed representations, and cyclic representations -/

/-- A vector `Ω : r.Space` is cyclic for `r : RepObj A` if `‖Ω‖ = 1` and `{ r.rep a Ω | a ∈ A }`
is dense in `r.Space`. -/
def IsCyclicVector {A : Type u} [CStarAlgebra A] (r : RepObj.{u} A) (Ω : r.Space) : Prop :=
  ‖Ω‖ = 1 ∧ DenseRange (fun a : A ↦ r.rep a Ω)

@[simp] lemma isCyclicVector_iff {A : Type u} [CStarAlgebra A] (r : RepObj.{u} A)
    (Ω : r.Space) : IsCyclicVector r Ω ↔ ‖Ω‖ = 1 ∧ DenseRange (fun a : A ↦ r.rep a Ω) := Iff.rfl
lemma IsCyclicVector.norm_eq_one {A : Type u} [CStarAlgebra A] {r : RepObj.{u} A}
    {Ω : r.Space} (h : IsCyclicVector r Ω) : ‖Ω‖ = 1 := h.1
lemma IsCyclicVector.denseRange {A : Type u} [CStarAlgebra A] {r : RepObj.{u} A}
    {Ω : r.Space} (h : IsCyclicVector r Ω) : DenseRange (fun a : A ↦ r.rep a Ω) := h.2

/-- A pointed representation of a unital complex $C^*$-algebra `A`. -/
structure PointedRepObj (A : Type u) [CStarAlgebra A] : Type (u + 1) where
  /-- Underlying Hilbert-space representation of `A`. -/
  toRep : RepObj.{u} A
  /-- Distinguished unit vector in `toRep.Space`. -/
  vec : toRep.Space
  /-- Normalization condition `‖vec‖ = 1`. -/
  norm_vec' : ‖vec‖ = 1

namespace PointedRepObj

variable {A : Type u} [CStarAlgebra A]

/-- Underlying Hilbert space of `r : PointedRepObj A`. -/
abbrev Space (r : PointedRepObj.{u} A) : Type u := r.toRep.Space
/-- Underlying $*$-representation of `A` on `r.Space`. -/
abbrev rep (r : PointedRepObj.{u} A) : A →⋆ₐ[ℂ] (r.Space →L[ℂ] r.Space) := r.toRep.rep

@[simp] lemma norm_vec (r : PointedRepObj.{u} A) : ‖r.vec‖ = 1 := r.norm_vec'
lemma vec_ne_zero (r : PointedRepObj.{u} A) : r.vec ≠ 0 := fun h0 ↦ by simpa [h0] using r.norm_vec
lemma inner_vec_self (r : PointedRepObj.{u} A) : ⟪r.vec, r.vec⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, r.norm_vec]; norm_num

/-- A pointed representation `r` is cyclic if `{ r.rep a r.vec | a ∈ A }` is dense. -/
def IsCyclic (r : PointedRepObj.{u} A) : Prop := DenseRange (fun a : A ↦ r.rep a r.vec)

lemma isCyclic_iff (r : PointedRepObj.{u} A) :
    r.IsCyclic ↔ DenseRange (fun a : A ↦ r.rep a r.vec) := Iff.rfl
lemma isCyclic_iff_isCyclicVector (r : PointedRepObj.{u} A) :
    r.IsCyclic ↔ IsCyclicVector r.toRep r.vec := ⟨fun h ↦ ⟨r.norm_vec, h⟩, fun h ↦ h.denseRange⟩

end PointedRepObj

/-- A morphism of pointed representations `r₁ ⟶ r₂`: an intertwiner satisfying `L r₁.vec = r₂.vec`
and `L† ∘L L = id`. -/
@[ext]
structure PointedRepHom {A : Type u} [CStarAlgebra A]
    (r₁ r₂ : PointedRepObj.{u} A) : Type u where
  /-- Underlying intertwiner between representations. -/
  toRepHom : RepHom r₁.toRep r₂.toRep
  /-- Preservation of the distinguished unit vector: `L r₁.vec = r₂.vec`. -/
  map_vec' : toRepHom r₁.vec = r₂.vec
  /-- Isometric condition `L† ∘L L = id` on `r₁.Space`. -/
  adjoint_comp_self' :
    toRepHom.toContinuousLinearMap.adjoint.comp toRepHom.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ r₁.Space

namespace PointedRepHom

variable {A : Type u} [CStarAlgebra A] {r₁ r₂ : PointedRepObj.{u} A}

/-- Coercion from `PointedRepHom r₁ r₂` to maps `r₁.Space → r₂.Space`. -/
instance instFunLike : FunLike (PointedRepHom r₁ r₂) r₁.Space r₂.Space where
  coe L := L.toRepHom
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact DFunLike.coe_injective h

/-- Continuous $\mathbb{C}$-linear map class instance for `PointedRepHom r₁ r₂`. -/
instance instContinuousLinearMapClass :
    ContinuousLinearMapClass (PointedRepHom r₁ r₂) ℂ r₁.Space r₂.Space where
  map_add L := map_add L.toRepHom
  map_smulₛₗ L := map_smulₛₗ L.toRepHom
  map_continuous L := map_continuous L.toRepHom

lemma ext_apply {L₁ L₂ : PointedRepHom r₁ r₂} (h : ∀ x : r₁.Space, L₁ x = L₂ x) :
    L₁ = L₂ := DFunLike.ext L₁ L₂ h
@[simp] lemma coe_toRepHom (L : PointedRepHom r₁ r₂) :
    (L.toRepHom : r₁.Space → r₂.Space) = L := rfl

/-- Underlying bounded linear operator of a pointed representation morphism. -/
abbrev toContinuousLinearMap (L : PointedRepHom r₁ r₂) : r₁.Space →L[ℂ] r₂.Space :=
  L.toRepHom.toContinuousLinearMap

@[simp] lemma coe_toContinuousLinearMap (L : PointedRepHom r₁ r₂) :
    (L.toContinuousLinearMap : r₁.Space → r₂.Space) = L := rfl
@[simp] lemma map_vec (L : PointedRepHom r₁ r₂) : L r₁.vec = r₂.vec := L.map_vec'
lemma adjoint_comp_self (L : PointedRepHom r₁ r₂) :
    L.toContinuousLinearMap.adjoint.comp L.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ r₁.Space := L.adjoint_comp_self'
lemma intertwines (L : PointedRepHom r₁ r₂) (a : A) :
    L.toContinuousLinearMap.comp (r₁.rep a) = (r₂.rep a).comp L.toContinuousLinearMap :=
  L.toRepHom.intertwines a
lemma intertwines_apply (L : PointedRepHom r₁ r₂) (a : A) (x : r₁.Space) :
    L (r₁.rep a x) = r₂.rep a (L x) := L.toRepHom.intertwines_apply a x

/-- Norm preservation for a pointed representation morphism. -/
@[simp] theorem norm_map (L : PointedRepHom r₁ r₂) (ψ : r₁.Space) : ‖L ψ‖ = ‖ψ‖ :=
  (adjoint_comp_self_eq_id_iff_norm_eq L.toContinuousLinearMap).mp L.adjoint_comp_self ψ

/-- Inner-product preservation for a pointed representation morphism. -/
@[simp] theorem inner_map_map (L : PointedRepHom r₁ r₂) (ψ φ : r₁.Space) :
    ⟪L ψ, L φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (adjoint_comp_self_eq_id_iff_inner_eq L.toContinuousLinearMap).mp L.adjoint_comp_self ψ φ

/-- View a pointed representation morphism as a $\mathbb{C}$-linear isometry. -/
def toLinearIsometry (L : PointedRepHom r₁ r₂) : r₁.Space →ₗᵢ[ℂ] r₂.Space where
  toLinearMap := L.toContinuousLinearMap.toLinearMap
  norm_map' := L.norm_map

@[simp] lemma coe_toLinearIsometry (L : PointedRepHom r₁ r₂) :
    (L.toLinearIsometry : r₁.Space → r₂.Space) = L := (rfl)
@[simp] lemma toContinuousLinearMap_toLinearIsometry (L : PointedRepHom r₁ r₂) :
    L.toLinearIsometry.toContinuousLinearMap = L.toContinuousLinearMap := (rfl)

/-- Every pointed representation morphism is injective. -/
theorem injective (L : PointedRepHom r₁ r₂) : Function.Injective L :=
  L.toLinearIsometry.injective

end PointedRepHom

namespace PointedRepObj

variable {A : Type u} [CStarAlgebra A]

/-- Category instance on `PointedRepObj A`. -/
noncomputable instance instCategory : Category.{u, u + 1} (PointedRepObj.{u} A) where
  Hom r₁ r₂ := PointedRepHom r₁ r₂
  id r :=
    { toRepHom := { toContinuousLinearMap := ContinuousLinearMap.id ℂ r.Space,
                    intertwines' := fun _ ↦ rfl }
      map_vec' := rfl
      adjoint_comp_self' := by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id] }
  comp {r₁ r₂ r₃} L₁ L₂ :=
    { toRepHom := { toContinuousLinearMap :=
                      L₂.toContinuousLinearMap.comp L₁.toContinuousLinearMap,
                    intertwines' := fun a ↦ by
                      rw [ContinuousLinearMap.comp_assoc, L₁.intertwines a,
                        ← ContinuousLinearMap.comp_assoc, L₂.intertwines a,
                        ContinuousLinearMap.comp_assoc] }
      map_vec' := by change L₂ (L₁ r₁.vec) = r₃.vec; rw [L₁.map_vec, L₂.map_vec]
      adjoint_comp_self' := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc L₂.toContinuousLinearMap.adjoint,
          L₂.adjoint_comp_self, ContinuousLinearMap.id_comp, L₁.adjoint_comp_self] }
  id_comp _ := by ext x; rfl
  comp_id _ := by ext x; rfl
  assoc _ _ _ := by ext x; rfl

/-- Concrete category instance on `PointedRepObj A`. -/
noncomputable instance instConcreteCategory :
    ConcreteCategory.{u} (PointedRepObj.{u} A) (fun r₁ r₂ ↦ PointedRepHom r₁ r₂) where
  hom L := L; ofHom L := L; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := rfl; comp_apply _ _ _ := rfl

@[ext] lemma hom_ext {r₁ r₂ : PointedRepObj.{u} A} {L₁ L₂ : r₁ ⟶ r₂}
    (h : L₁.toRepHom = L₂.toRepHom) : L₁ = L₂ := PointedRepHom.ext h
lemma id_def (r : PointedRepObj.{u} A) :
    (𝟙 r : r ⟶ r) = { toRepHom := (𝟙 r.toRep : r.toRep ⟶ r.toRep), map_vec' := rfl,
                      adjoint_comp_self' := (𝟙 r : r ⟶ r).adjoint_comp_self' } := (rfl)
lemma comp_def {r₁ r₂ r₃ : PointedRepObj.{u} A} (L₁ : r₁ ⟶ r₂) (L₂ : r₂ ⟶ r₃) :
    (L₁ ≫ L₂ : r₁ ⟶ r₃) =
      { toRepHom := { toContinuousLinearMap := L₂.toContinuousLinearMap.comp
                        L₁.toContinuousLinearMap,
                      intertwines' := (L₁ ≫ L₂).toRepHom.intertwines' }
        map_vec' := (L₁ ≫ L₂).map_vec', adjoint_comp_self' := (L₁ ≫ L₂).adjoint_comp_self' } :=
  (rfl)
@[simp] lemma id_toRepHom (r : PointedRepObj.{u} A) :
    ((𝟙 r : r ⟶ r).toRepHom : r.toRep ⟶ r.toRep) = 𝟙 r.toRep := (rfl)
@[simp] lemma comp_toRepHom {r₁ r₂ r₃ : PointedRepObj.{u} A} (L₁ : r₁ ⟶ r₂) (L₂ : r₂ ⟶ r₃) :
    (L₁ ≫ L₂).toRepHom = ((L₁.toRepHom : r₁.toRep ⟶ r₂.toRep) ≫
      (L₂.toRepHom : r₂.toRep ⟶ r₃.toRep) : r₁.toRep ⟶ r₃.toRep) :=
  RepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
lemma id_apply (r : PointedRepObj.{u} A) (x : r.Space) : (𝟙 r : r ⟶ r) x = x := (rfl)
lemma comp_apply {r₁ r₂ r₃ : PointedRepObj.{u} A} (L₁ : r₁ ⟶ r₂) (L₂ : r₂ ⟶ r₃)
    (x : r₁.Space) : (L₁ ≫ L₂) x = L₂ (L₁ x) := (rfl)

end PointedRepObj

namespace PointedRepHom

variable {A : Type u} [CStarAlgebra A]

/-- If the target `r₂` of `L : r₁ ⟶ r₂` is cyclic, then `L` is surjective. -/
theorem surjective_of_cyclic {r₁ r₂ : PointedRepObj.{u} A} (hr₂ : r₂.IsCyclic)
    (L : r₁ ⟶ r₂) : Function.Surjective L := by
  let L' : PointedRepHom r₁ r₂ := L
  have hclosed : IsClosed (Set.range (L' : r₁.Space → r₂.Space)) :=
    L'.toLinearIsometry.isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (fun a : A ↦ r₂.rep a r₂.vec) ⊆ Set.range (L' : r₁.Space → r₂.Space) := by
    rintro _ ⟨a, rfl⟩; exact ⟨r₁.rep a r₁.vec, by rw [L'.intertwines_apply, L'.map_vec]⟩
  have hclosure : (Set.univ : Set r₂.Space) ⊆ Set.range (L' : r₁.Space → r₂.Space) := by
    rw [← DenseRange.closure_range hr₂, ← hclosed.closure_eq]; exact closure_mono hsub
  exact fun y ↦ hclosure (Set.mem_univ y)

/-- A morphism `L : r₁ ⟶ r₂` into a cyclic representation is a linear isometric
equivalence. -/
noncomputable def toLinearIsometryEquiv_of_cyclic {r₁ r₂ : PointedRepObj.{u} A}
    (hr₂ : r₂.IsCyclic) (L : r₁ ⟶ r₂) : r₁.Space ≃ₗᵢ[ℂ] r₂.Space :=
  LinearIsometryEquiv.ofSurjective L.toLinearIsometry (L.surjective_of_cyclic hr₂)

@[simp] lemma coe_toLinearIsometryEquiv_of_cyclic {r₁ r₂ : PointedRepObj.{u} A}
    (hr₂ : r₂.IsCyclic) (L : r₁ ⟶ r₂) :
    (L.toLinearIsometryEquiv_of_cyclic hr₂ : r₁.Space → r₂.Space) = L := (rfl)
@[simp] lemma toContinuousLinearMap_toLinearIsometryEquiv_of_cyclic
    {r₁ r₂ : PointedRepObj.{u} A} (hr₂ : r₂.IsCyclic) (L : r₁ ⟶ r₂) :
    (L.toLinearIsometryEquiv_of_cyclic hr₂ : r₁.Space →L[ℂ] r₂.Space) =
      L.toContinuousLinearMap := (rfl)

/-- Any morphism `L : r₁ ⟶ r₂` into a cyclic representation is unitary (`L ∘L L† = id`). -/
theorem self_comp_adjoint_of_cyclic {r₁ r₂ : PointedRepObj.{u} A}
    (hr₂ : r₂.IsCyclic) (L : r₁ ⟶ r₂) :
    L.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ r₂.Space := by
  let e := L.toLinearIsometryEquiv_of_cyclic hr₂
  have he : (e : r₁.Space →L[ℂ] r₂.Space) = L.toContinuousLinearMap := (rfl)
  rw [← he, e.adjoint_eq_symm]; ext y; exact e.apply_symm_apply y

/-- Any morphism `L : r₁ ⟶ r₂` into a cyclic representation is an isomorphism. -/
theorem isIso_of_cyclic {r₁ r₂ : PointedRepObj.{u} A}
    (hr₂ : r₂.IsCyclic) (L : r₁ ⟶ r₂) : IsIso L := by
  let L' : PointedRepHom r₁ r₂ := L
  let e := L'.toLinearIsometryEquiv_of_cyclic hr₂
  have he (x : r₁.Space) : e x = L' x :=
    congrFun (coe_toLinearIsometryEquiv_of_cyclic hr₂ L') x
  let invHom : r₂ ⟶ r₁ :=
    { toRepHom :=
        { toContinuousLinearMap := (e.symm : r₂.Space →L[ℂ] r₁.Space)
          intertwines' := fun a ↦ by
            ext y; apply e.injective
            change e (e.symm (r₂.rep a y)) = e (r₁.rep a (e.symm y))
            rw [e.apply_symm_apply, he, L'.intertwines_apply, ← he, e.apply_symm_apply] }
      map_vec' := e.injective <| by
        change e (e.symm r₂.vec) = e r₁.vec; rw [e.apply_symm_apply, he, L'.map_vec]
      adjoint_comp_self' := by
        simpa only [ContinuousLinearMap.comp_def, ContinuousLinearMap.one_def] using
          (e.symm : r₂.Space →L[ℂ] r₁.Space).norm_map_iff_adjoint_comp_self.mp e.symm.norm_map }
  exact ⟨⟨invHom, by ext x; exact e.symm_apply_apply x, by ext y; exact e.apply_symm_apply y⟩⟩

/-- There is at most one morphism from a cyclic representation `r₁` to any pointed
representation `r₂`. -/
theorem subsingleton_of_cyclic {r₁ r₂ : PointedRepObj.{u} A} (hr₁ : r₁.IsCyclic) :
    Subsingleton (r₁ ⟶ r₂) := by
  refine ⟨fun L₁ L₂ ↦ ext_apply fun x ↦ ?_⟩
  let M₁ : PointedRepHom r₁ r₂ := L₁
  let M₂ : PointedRepHom r₁ r₂ := L₂
  exact congrFun (DenseRange.equalizer hr₁ (map_continuous M₁) (map_continuous M₂) <| by
    funext a; dsimp only [Function.comp_def]
    rw [M₁.intertwines_apply, M₂.intertwines_apply, M₁.map_vec, M₂.map_vec]) x

end PointedRepHom

/-- A cyclic representation of `A`: a pointed representation whose vector is cyclic. -/
structure CyclicRepObj (A : Type u) [CStarAlgebra A] : Type (u + 1) where
  /-- Underlying pointed representation of `A`. -/
  toPointed : PointedRepObj.{u} A
  /-- Cyclicity of `toPointed.vec`. -/
  cyclic' : toPointed.IsCyclic

namespace CyclicRepObj

variable {A : Type u} [CStarAlgebra A]

/-- Underlying Hilbert space of `r : CyclicRepObj A`. -/
abbrev Space (r : CyclicRepObj.{u} A) : Type u := r.toPointed.Space
/-- Underlying $*$-representation of `A` on `r.Space`. -/
abbrev rep (r : CyclicRepObj.{u} A) : A →⋆ₐ[ℂ] (r.Space →L[ℂ] r.Space) := r.toPointed.rep
/-- Distinguished cyclic vector of `r : CyclicRepObj A`. -/
abbrev vec (r : CyclicRepObj.{u} A) : r.Space := r.toPointed.vec

lemma cyclic (r : CyclicRepObj.{u} A) : r.toPointed.IsCyclic := r.cyclic'
lemma isCyclicVector (r : CyclicRepObj.{u} A) : IsCyclicVector r.toPointed.toRep r.vec :=
  (r.toPointed.isCyclic_iff_isCyclicVector).mp r.cyclic

/-- Category instance on `CyclicRepObj A`. -/
noncomputable instance instCategory : Category.{u, u + 1} (CyclicRepObj.{u} A) where
  Hom r₁ r₂ := PointedRepHom r₁.toPointed r₂.toPointed
  id r := PointedRepObj.instCategory.id r.toPointed
  comp L₁ L₂ := PointedRepObj.instCategory.comp L₁ L₂
  id_comp L := PointedRepObj.instCategory.id_comp L
  comp_id L := PointedRepObj.instCategory.comp_id L
  assoc L₁ L₂ L₃ := PointedRepObj.instCategory.assoc L₁ L₂ L₃

@[ext] lemma hom_ext {r₁ r₂ : CyclicRepObj.{u} A} {L₁ L₂ : r₁ ⟶ r₂}
    (h : L₁.toRepHom = L₂.toRepHom) : L₁ = L₂ := PointedRepHom.ext h
lemma id_def (r : CyclicRepObj.{u} A) :
    (𝟙 r : r ⟶ r) = (𝟙 r.toPointed : r.toPointed ⟶ r.toPointed) := (rfl)

/-- Every hom-set between cyclic representations has at most one element. -/
instance instSubsingletonHom {r₁ r₂ : CyclicRepObj.{u} A} : Subsingleton (r₁ ⟶ r₂) :=
  PointedRepHom.subsingleton_of_cyclic r₁.cyclic

/-- Every morphism between cyclic representations is an isomorphism. -/
theorem isIso_hom {r₁ r₂ : CyclicRepObj.{u} A} (L : r₁ ⟶ r₂) : IsIso L := by
  obtain ⟨inv, h1, h2⟩ := PointedRepHom.isIso_of_cyclic r₂.cyclic L
  exact ⟨⟨inv, h1, h2⟩⟩

end CyclicRepObj

/-- Forgetful inclusion functor `CyclicRepObj A ⥤ PointedRepObj A`. -/
@[expose] noncomputable def cyclicToPointedFunctor (A : Type u) [CStarAlgebra A] :
    CyclicRepObj.{u} A ⥤ PointedRepObj.{u} A where
  obj r := r.toPointed
  map L := L

lemma cyclicToPointedFunctor_def (A : Type u) [CStarAlgebra A] :
    cyclicToPointedFunctor.{u} A = { obj := fun r ↦ r.toPointed, map := fun L ↦ L } := (rfl)
@[simp] lemma cyclicToPointedFunctor_obj (A : Type u) [CStarAlgebra A] (r : CyclicRepObj.{u} A) :
    (cyclicToPointedFunctor.{u} A).obj r = r.toPointed := (rfl)
@[simp] lemma cyclicToPointedFunctor_map (A : Type u) [CStarAlgebra A]
    {r₁ r₂ : CyclicRepObj.{u} A} (L : r₁ ⟶ r₂) :
    (cyclicToPointedFunctor.{u} A).map L = L := (rfl)

/-- `CyclicRepObj A` is a full subcategory of `PointedRepObj A`. -/
instance instFullCyclicToPointedFunctor (A : Type u) [CStarAlgebra A] :
    (cyclicToPointedFunctor.{u} A).Full := ⟨fun L ↦ ⟨L, rfl⟩⟩

/-- `cyclicToPointedFunctor A` is faithful. -/
instance instFaithfulCyclicToPointedFunctor (A : Type u) [CStarAlgebra A] :
    (cyclicToPointedFunctor.{u} A).Faithful := ⟨fun h ↦ h⟩

/-! ### Vector states and the restriction functor -/

section VectorStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Vector state on `H →L[ℂ] H` induced by a unit vector `Ω`, sending `B ↦ ⟪Ω, B Ω⟫_ℂ`. -/
noncomputable def vectorState (Ω : H) (hΩ : ‖Ω‖ = 1) : State (H →L[ℂ] H) where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun := fun B ↦ ⟪Ω, B Ω⟫_ℂ
      map_add' := fun _ _ ↦ by simp [inner_add_right]
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
    1 fun B ↦ calc
      ‖⟪Ω, B Ω⟫_ℂ‖ ≤ ‖Ω‖ * (‖B‖ * ‖Ω‖) :=
        (norm_inner_le_norm Ω (B Ω)).trans (by gcongr; exact B.le_opNorm Ω)
      _ = 1 * ‖B‖ := by rw [hΩ]; ring
  map_one' := by
    change ⟪Ω, (1 : H →L[ℂ] H) Ω⟫_ℂ = 1
    rw [one_apply_eq_self Ω, inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  map_star_mul_self_nonneg' := fun B ↦ by
    change (0 : ℂ) ≤ ⟪Ω, (B.adjoint ∘L B) Ω⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; simp [Complex.nonneg_iff]

@[simp] lemma vectorState_apply (Ω : H) (hΩ : ‖Ω‖ = 1) (B : H →L[ℂ] H) :
    vectorState Ω hΩ B = ⟪Ω, B Ω⟫_ℂ := (rfl)

/-- Normalized vector state induced by `Ω ≠ 0`: `B ↦ ⟪Ω, B Ω⟫_ℂ / ⟪Ω, Ω⟫_ℂ`. -/
noncomputable def normalizedVectorState (Ω : H) (hΩ : Ω ≠ 0) : State (H →L[ℂ] H) where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun := fun B ↦ ⟪Ω, B Ω⟫_ℂ / ⟪Ω, Ω⟫_ℂ
      map_add' := fun _ _ ↦ by simp [inner_add_right, add_div]
      map_smul' := fun _ _ ↦ by simp [inner_smul_right, mul_div_assoc] }
    1 fun B ↦ by
      have hnorm : ‖⟪Ω, Ω⟫_ℂ‖ = ‖Ω‖ * ‖Ω‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      calc ‖⟪Ω, B Ω⟫_ℂ / ⟪Ω, Ω⟫_ℂ‖ = ‖⟪Ω, B Ω⟫_ℂ‖ / ‖⟪Ω, Ω⟫_ℂ‖ := norm_div _ _
        _ ≤ (‖Ω‖ * (‖B‖ * ‖Ω‖)) / (‖Ω‖ * ‖Ω‖) := by
          rw [hnorm]; refine div_le_div_of_nonneg_right
            ((norm_inner_le_norm Ω (B Ω)).trans (by gcongr; exact B.le_opNorm Ω)) (by positivity)
        _ = 1 * ‖B‖ := by field_simp [norm_ne_zero_iff.mpr hΩ]
  map_one' := by
    change ⟪Ω, (1 : H →L[ℂ] H) Ω⟫_ℂ / ⟪Ω, Ω⟫_ℂ = 1
    rw [one_apply_eq_self Ω, div_self (inner_self_ne_zero.mpr hΩ)]
  map_star_mul_self_nonneg' := fun B ↦ by
    change (0 : ℂ) ≤ ⟪Ω, (B.adjoint ∘L B) Ω⟫_ℂ / ⟪Ω, Ω⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← map_pow, ← map_pow,
      ← map_div₀, Complex.coe_algebraMap, Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]; positivity

@[simp] lemma normalizedVectorState_apply (Ω : H) (hΩ : Ω ≠ 0) (B : H →L[ℂ] H) :
    normalizedVectorState Ω hΩ B = ⟪Ω, B Ω⟫_ℂ / ⟪Ω, Ω⟫_ℂ := (rfl)

lemma normalizedVectorState_eq_vectorState_of_norm_eq_one (Ω : H) (hΩ : ‖Ω‖ = 1) :
    normalizedVectorState Ω (fun h0 ↦ by simp [h0] at hΩ) = vectorState Ω hΩ := by
  ext B; simp [inner_self_eq_norm_sq_to_K, hΩ]

end VectorStates

section Restriction

variable {A : Type u} [CStarAlgebra A]

/-- Restriction of `vectorState r.vec r.norm_vec` along `r.rep`. -/
noncomputable def restObj (r : PointedRepObj.{u} A) : State.{u} A :=
  (vectorState r.vec r.norm_vec).pullback r.rep

lemma restObj_def (r : PointedRepObj.{u} A) :
    restObj r = (vectorState r.vec r.norm_vec).pullback r.rep := (rfl)
@[simp] lemma restObj_apply (r : PointedRepObj.{u} A) (a : A) :
    restObj r a = ⟪r.vec, r.rep a r.vec⟫_ℂ := (rfl)

/-- Every morphism `L : r₁ ⟶ r₂` of pointed representations preserves `restObj`. -/
theorem restObj_eq_of_hom {r₁ r₂ : PointedRepObj.{u} A} (L : r₁ ⟶ r₂) :
    restObj r₂ = restObj r₁ := by
  let L' : PointedRepHom r₁ r₂ := L
  ext a
  calc restObj r₂ a = ⟪r₂.vec, r₂.rep a r₂.vec⟫_ℂ := restObj_apply r₂ a
    _ = ⟪L' r₁.vec, L' (r₁.rep a r₁.vec)⟫_ℂ := by rw [← L'.map_vec, L'.intertwines_apply]
    _ = ⟪r₁.vec, (L'.toContinuousLinearMap.adjoint.comp L'.toContinuousLinearMap)
          (r₁.rep a r₁.vec)⟫_ℂ := (L'.toContinuousLinearMap.adjoint_inner_right r₁.vec _).symm
    _ = restObj r₁ a := by rw [L'.adjoint_comp_self, ContinuousLinearMap.id_apply]; rfl

end Restriction

/-- Restriction functor `PointedRepObj A ⥤ StatesCat A`. -/
@[expose] noncomputable def restFunctor (A : Type u) [CStarAlgebra A] :
    PointedRepObj.{u} A ⥤ StatesCat.{u} A where
  obj r := DiscreteLift.of (restObj r)
  map L := ⟨(restObj_eq_of_hom L).symm⟩
  map_id _ := DiscreteLift.hom_eq
  map_comp _ _ := DiscreteLift.hom_eq

@[simp] lemma restFunctor_obj (A : Type u) [CStarAlgebra A] (r : PointedRepObj.{u} A) :
    (restFunctor A).obj r = DiscreteLift.of (restObj r) := rfl
lemma restFunctor_map (A : Type u) [CStarAlgebra A] {r₁ r₂ : PointedRepObj.{u} A}
    (L : r₁ ⟶ r₂) :
    (restFunctor A).map L = DiscreteLift.eqToHom (x := DiscreteLift.of (restObj r₁))
      (y := DiscreteLift.of (restObj r₂)) (restObj_eq_of_hom L).symm := rfl

/-! ### Pullback of pointed representations and pre-stack morphism `rest` -/

section Pullback

variable {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]

/-- Pull back pointed representations of `A` along `f : A' →⋆ₐ[ℂ] A`. -/
@[expose] noncomputable def pointedRepPullback (f : A' →⋆ₐ[ℂ] A) :
    PointedRepObj.{u} A ⥤ PointedRepObj.{u} A' where
  obj r := { toRep := (repPullback f).obj r.toRep, vec := r.vec, norm_vec' := r.norm_vec }
  map L := { toRepHom := (repPullback f).map L.toRepHom, map_vec' := L.map_vec,
             adjoint_comp_self' := L.adjoint_comp_self }

@[simp] lemma pointedRepPullback_obj_toRep (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A) :
    ((pointedRepPullback f).obj r).toRep = (repPullback f).obj r.toRep := rfl
@[simp] lemma pointedRepPullback_obj_Space (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A) :
    ((pointedRepPullback f).obj r).Space = r.Space := rfl
@[simp] lemma pointedRepPullback_obj_rep (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A) :
    ((pointedRepPullback f).obj r).rep = r.rep.comp f := rfl
@[simp] lemma pointedRepPullback_obj_vec (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A) :
    ((pointedRepPullback f).obj r).vec = r.vec := rfl
@[simp] lemma pointedRepPullback_map_toRepHom (f : A' →⋆ₐ[ℂ] A)
    {r₁ r₂ : PointedRepObj.{u} A} (L : r₁ ⟶ r₂) :
    ((pointedRepPullback f).map L).toRepHom = (repPullback f).map L.toRepHom := rfl

lemma restObj_pointedRepPullback (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A) :
    restObj ((pointedRepPullback f).obj r) = (restObj r).pullback f :=
  State.ext_apply fun _ ↦ by rw [restObj_apply, State.pullback_apply, restObj_apply]; rfl

end Pullback

section Prestack

lemma pointedRepPullback_id (A : Type u) [CStarAlgebra A] :
    pointedRepPullback (StarAlgHom.id ℂ A) = 𝟭 (PointedRepObj.{u} A) :=
  CategoryTheory.Functor.ext (fun r ↦ by rcases r with ⟨⟨_, _⟩, _, _⟩; rfl) fun r₁ r₂ _ ↦ by
    rcases r₁ with ⟨⟨_, _⟩, _, _⟩; rcases r₂ with ⟨⟨_, _⟩, _, _⟩; exact PointedRepObj.hom_ext
      (RepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl))

lemma pointedRepPullback_comp {A'' A' A : Type u}
    [CStarAlgebra A''] [CStarAlgebra A'] [CStarAlgebra A]
    (g : A'' →⋆ₐ[ℂ] A') (f : A' →⋆ₐ[ℂ] A) :
    pointedRepPullback (f.comp g) = pointedRepPullback f ⋙ pointedRepPullback g :=
  CategoryTheory.Functor.ext (fun r ↦ by rcases r with ⟨⟨_, _⟩, _, _⟩; rfl) fun r₁ r₂ _ ↦ by
    rcases r₁ with ⟨⟨_, _⟩, _, _⟩; rcases r₂ with ⟨⟨_, _⟩, _, _⟩; exact PointedRepObj.hom_ext
      (RepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl))

/-- Pointed-representation pre-stack `UnitalCStarAlgCatᵒᵖ ⥤ Cat`. -/
@[expose] noncomputable def pointedRepPrestack :
    UnitalCStarAlgCat.{u}ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj A := Cat.of (PointedRepObj.{u} A.unop.Carrier)
  map f := (pointedRepPullback f.unop).toCatHom
  map_id A := Cat.ext (pointedRepPullback_id A.unop.Carrier)
  map_comp f g := Cat.ext (pointedRepPullback_comp g.unop f.unop)

lemma pointedRepPrestack_obj (A : UnitalCStarAlgCat.{u}ᵒᵖ) :
    pointedRepPrestack.obj A = Cat.of (PointedRepObj.{u} A.unop.Carrier) := rfl
lemma pointedRepPrestack_map {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B) :
    pointedRepPrestack.map f = (pointedRepPullback f.unop).toCatHom := rfl
@[simp] lemma pointedRepPrestack_map_obj {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B)
    (r : PointedRepObj.{u} A.unop.Carrier) :
    (pointedRepPrestack.map f).toFunctor.obj r = (pointedRepPullback f.unop).obj r := rfl
@[simp] lemma pointedRepPrestack_map_map {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B)
    {r₁ r₂ : PointedRepObj.{u} A.unop.Carrier} (L : r₁ ⟶ r₂) :
    (pointedRepPrestack.map f).toFunctor.map L = (pointedRepPullback f.unop).map L := rfl

/-- Strict commutativity of the restriction naturality square. -/
theorem rest_naturality_eq {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    (pointedRepPrestack.map f).toFunctor ⋙ restFunctor A'.unop.Carrier =
      restFunctor A.unop.Carrier ⋙ (statesPrestack.map f).toFunctor :=
  CategoryTheory.Functor.ext (fun r ↦ DiscreteLift.ext (restObj_pointedRepPullback f.unop r))
    fun _ _ _ ↦ DiscreteLift.hom_eq

/-- Naturality 2-morphism for restriction along `f`. -/
noncomputable def restNatTrans {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    (pointedRepPrestack.map f).toFunctor ⋙ restFunctor A'.unop.Carrier ⟶
      restFunctor A.unop.Carrier ⋙ (statesPrestack.map f).toFunctor where
  app r := ⟨restObj_pointedRepPullback f.unop r⟩
  naturality _ _ _ := DiscreteLift.hom_eq

@[simp] lemma restNatTrans_app {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A')
    (r : PointedRepObj.{u} A.unop.Carrier) :
    (restNatTrans f).app r = DiscreteLift.eqToHom
      (x := DiscreteLift.of (restObj ((pointedRepPullback f.unop).obj r)))
      (y := DiscreteLift.of ((restObj r).pullback f.unop))
      (restObj_pointedRepPullback f.unop r) := (rfl)
lemma restNatTrans_eq_eqToHom {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    restNatTrans f = eqToHom (rest_naturality_eq f) := by ext r; exact DiscreteLift.hom_eq

/-- Strict 1-categorical natural transformation `pointedRepPrestack ⟶ statesPrestack`. -/
noncomputable def restStrictNatTrans : pointedRepPrestack.{u} ⟶ statesPrestack.{u} where
  app A := (restFunctor A.unop.Carrier).toCatHom
  naturality {_ _} f := Cat.ext (rest_naturality_eq f)
lemma restStrictNatTrans_app (A : UnitalCStarAlgCat.{u}ᵒᵖ) :
    restStrictNatTrans.app A = (restFunctor A.unop.Carrier).toCatHom := (rfl)

/-- Restriction oplax natural transformation
`pointedRepPrestack.toOplaxFunctor' ⟶ statesPrestack.toOplaxFunctor'`. -/
@[expose] noncomputable def restOplaxTrans :
    pointedRepPrestack.{u}.toOplaxFunctor' ⟶ statesPrestack.{u}.toOplaxFunctor' :=
  mkOplaxTransToCat (fun A ↦ restFunctor A.unop.Carrier) (fun f ↦ restNatTrans f)
    (fun _ _ ↦ DiscreteLift.hom_eq) (fun _ _ _ ↦ DiscreteLift.hom_eq)
lemma restOplaxTrans_def : restOplaxTrans.{u} =
    mkOplaxTransToCat (fun A ↦ restFunctor A.unop.Carrier) (fun f ↦ restNatTrans f)
      (fun _ _ ↦ DiscreteLift.hom_eq) (fun _ _ _ ↦ DiscreteLift.hom_eq) := rfl
@[simp] lemma restOplaxTrans_app (A : LocallyDiscrete UnitalCStarAlgCat.{u}ᵒᵖ) :
    restOplaxTrans.app A = (restFunctor A.as.unop.Carrier).toCatHom := rfl
@[simp] lemma restOplaxTrans_naturality
    {A B : LocallyDiscrete UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B) :
    restOplaxTrans.naturality f = (restNatTrans f.as).toCatHom₂ := rfl

end Prestack

end Papers.arxiv_1609_08975
