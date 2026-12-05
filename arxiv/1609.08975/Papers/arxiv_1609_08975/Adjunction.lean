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

public import Papers.arxiv_1609_08975.Bicategory
public import Papers.arxiv_1609_08975.StatesAndReps
public import Papers.arxiv_1609_08975.GNS
public import Papers.arxiv_1609_08975.PointedReps

/-!
# The 2-Categorical GNS Adjunction

This module formalizes the main part of Section 5 of Arthur J. Parzygnat, *"From observables and
states to Hilbert space and back: a 2-categorical adjunction"* (`arXiv:1609.08975v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1609_08975.pointedGnsObj`, `cyclicGnsObj`, `pointedGnsFunctor`,
  `cyclicGnsFunctor`, `pointedGnsIntertwiner`, `pointedGnsOplaxTrans`: pointed and cyclic GNS
  functors and the oplax-natural transformation `statesPrestack ⟶ pointedRepPrestack`.
* `Papers.arxiv_1609_08975.restObj_pointedGnsObj`, `pointedGns_comp_restFunctor`,
  `pointedGns_comp_restOplaxTrans`, `pointedGnsUnitModification`: the unit identity
  `pointedGnsOplaxTrans ≫ restOplaxTrans = 𝟙 _` and its modification packaging.
* `Papers.arxiv_1609_08975.segalMap`, `segalNatTrans`, `segalMap_naturality`,
  `gnsCounitModification`, `segalCyclicNatIso`: the Segal counit intertwiner, modification, and
  invertibility on cyclic representations.
* `Papers.arxiv_1609_08975.gnsAdjunction`, `gnsAdjunctionAt`, `gnsHomEquiv`,
  `cyclicRepEquivStates`, `cyclicRep_iso_iff_restObj_eq`: the 2-categorical adjunction
  `pointedGnsOplaxTrans ⊣ restOplaxTrans`, its pointwise evaluation, hom-set bijection, and
  cyclic equivalence.
* `Papers.arxiv_1609_08975.IsGNSAdjointData`, `IsGNSAdjointData.toAdjunction`,
  `IsGNSAdjointData.iso_pointedGns`, `IsGNSAdjointData.ofAdjunction`, `gnsAdjointData`: abstract
  characterization and 2-categorical uniqueness of the GNS construction as left adjoint to `rest`.

## Source correspondence

* Section 5:
  - Construction 5.27, Eqs. (5.29)–(5.30): `pointedGnsObj`, `pointedGnsObj_isCyclic`,
    `cyclicGnsObj`, `pointedGnsFunctor`, `cyclicGnsFunctor`, `pointedGnsIntertwiner`,
    `pointedGnsNatTrans`.
  - Theorem 5.33: `pointedGnsIntertwiner_id`, `pointedGnsIntertwiner_comp`,
    `pointedGnsOplaxTrans`.
  - Lemma 5.38, Eq. (5.41): `restObj_pointedGnsObj`, `pointedGns_comp_restFunctor`,
    `pointedGns_comp_restOplaxTrans`, `pointedGnsUnitModification`.
  - Construction 5.45, Eqs. (5.47)–(5.49), (5.51)–(5.53): `segalMap`, `segalMap_isometry`,
    `segalMap_toLinearIsometryEquiv_of_cyclic`, `segalMap_isIso_of_cyclic`,
    `segalMap_pointedGnsObj`, `segalNatTrans`.
  - Lemma 5.57, Eq. (5.61): `segalMap_naturality`, `segalNatTrans_oplax_naturality`,
    `gnsCounitModification`, `cyclicRestFunctor`, `segalCyclicNatIso`.
  - Theorem 5.64, Eqs. (5.65)–(5.66), and Corollary 5.68: `gnsAdjunction`, `gnsAdjunctionAt`,
    `gnsHomEquiv`, `unique_hom_pointedGnsObj_of_restObj_eq`,
    `isEmpty_hom_pointedGnsObj_of_restObj_ne`, `cyclicRepEquivStates`,
    `cyclicRep_iso_iff_restObj_eq`.
  - Definition 5.70: `IsGNSAdjointData`, `IsGNSAdjointData.toAdjunction`,
    `IsGNSAdjointData.iso_pointedGns`, `IsGNSAdjointData.ofAdjunction`, `gnsAdjointData`,
    `gnsAdjointData_eq_ofAdjunction`.
-/

public section

namespace Papers.arxiv_1609_08975

open CategoryTheory CategoryTheory.Bicategory
open scoped ComplexOrder CStarAlgebra InnerProductSpace CategoryTheory.Bicategory
  CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

universe u

section Helpers

private lemma pointedGnsObj_hom_eq_of_denseRange {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) {r : PointedRepObj.{u} A} {L₁ L₂ : RepHom (gnsRep ω) r.toRep}
    (h : ∀ a : A, L₁ (gnsClass ω a) = L₂ (gnsClass ω a)) : L₁ = L₂ :=
  RepHom.ext <| ContinuousLinearMap.ext fun v ↦ (gnsClass_denseRange ω).induction_on v
    (isClosed_eq L₁.toContinuousLinearMap.continuous L₂.toContinuousLinearMap.continuous) h

private lemma pointedRepObj_eqToHom_toRepHom {A : Type u} [CStarAlgebra A]
    {r₁ r₂ : PointedRepObj.{u} A} (h : r₁ = r₂) :
    (eqToHom h : r₁ ⟶ r₂).toRepHom = eqToHom (congrArg PointedRepObj.toRep h) := by subst h; simp

private lemma oplaxTrans_eq_of_app_eq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵒᵖᴸ C} {η θ : F ⟶ G} (happ : ∀ a : B, η.app a = θ.app a)
    (hnat : ∀ {a b : B} (f : a ⟶ b),
      F.map f ◁ eqToHom (happ b).symm ≫ η.naturality f ≫ eqToHom (happ a) ▷ G.map f =
        θ.naturality f) : η = θ := by
  cases η with | mk app₁ nat₁ nn₁ nid₁ ncomp₁ =>
  cases θ with | mk app₂ nat₂ nn₂ nid₂ ncomp₂ =>
  have happ' : app₁ = app₂ := funext happ; subst happ'
  have hnat' : @nat₁ = @nat₂ := by funext a b f; simpa using hnat f
  revert nn₁ nid₁ ncomp₁; cases hnat'; intros; rfl

/-- Naturality square filling for a family of pointed representations over states. -/
@[expose] noncomputable def discreteLiftNatTrans
    (gObj : ∀ {A : Type u} [CStarAlgebra A], State.{u} A → PointedRepObj.{u} A)
    (gMor : ∀ {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
      (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A),
      gObj (ω.pullback f) ⟶ (pointedRepPullback f).obj (gObj ω))
    {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    (statesPrestack.map f).toFunctor ⋙ discreteLiftMapFunctor gObj ⟶
      discreteLiftMapFunctor gObj ⋙ (pointedRepPrestack.map f).toFunctor where
  app ω := gMor f.unop ω.as
  naturality {ω μ} h := by
    obtain rfl : ω = μ := DiscreteLift.ext (DiscreteLift.eq_of_hom h)
    let F₁ := (statesPrestack.map f).toFunctor ⋙ discreteLiftMapFunctor gObj
    let F₂ := discreteLiftMapFunctor gObj ⋙ (pointedRepPrestack.map f).toFunctor
    have h1 := (congrArg F₁.map (DiscreteLift.hom_eq : h = 𝟙 ω)).trans (F₁.map_id ω)
    have h2 := (congrArg F₂.map (DiscreteLift.hom_eq : h = 𝟙 ω)).trans (F₂.map_id ω)
    exact (congrArg (· ≫ gMor f.unop ω.as) h1).trans <|
      (Category.id_comp _).trans <| (Category.comp_id _).symm.trans
        (congrArg (gMor f.unop ω.as ≫ ·) h2).symm

end Helpers

/-! ### Pointed GNS functor and oplax-natural transformation -/

section PointedGNS

/-- The pointed GNS representation `(gnsRep ω, gnsVector ω)` of a state `ω` on `A`. -/
@[expose] noncomputable def pointedGnsObj {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    PointedRepObj.{u} A where
  toRep := gnsRep ω; vec := gnsVector ω; norm_vec' := norm_gnsVector ω
lemma pointedGnsObj_def {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    pointedGnsObj ω = { toRep := gnsRep ω, vec := gnsVector ω, norm_vec' := norm_gnsVector ω } :=
  rfl
@[simp] lemma pointedGnsObj_toRep {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    (pointedGnsObj ω).toRep = gnsRep ω := rfl
@[simp] lemma pointedGnsObj_vec {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    (pointedGnsObj ω).vec = gnsVector ω := rfl

/-- The pointed GNS representation of any state is cyclic. -/
theorem pointedGnsObj_isCyclic {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    (pointedGnsObj ω).IsCyclic := (pointedGnsObj ω).isCyclic_iff.mpr (gnsVector_denseRange ω)

/-- The cyclic GNS representation associated to a state `ω` on `A`. -/
@[expose] noncomputable def cyclicGnsObj {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    CyclicRepObj.{u} A where
  toPointed := pointedGnsObj ω; cyclic' := pointedGnsObj_isCyclic ω
@[simp] lemma cyclicGnsObj_toPointed {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    (cyclicGnsObj ω).toPointed = pointedGnsObj ω := rfl
@[simp] lemma cyclicGnsObj_vec {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    (cyclicGnsObj ω).vec = gnsVector ω := rfl

/-- The pointed GNS functor `StatesCat A ⥤ PointedRepObj A`. -/
@[expose] noncomputable def pointedGnsFunctor (A : Type u) [CStarAlgebra A] :
    StatesCat.{u} A ⥤ PointedRepObj.{u} A := discreteLiftMapFunctor pointedGnsObj
lemma pointedGnsFunctor_def (A : Type u) [CStarAlgebra A] :
    pointedGnsFunctor.{u} A = discreteLiftMapFunctor pointedGnsObj := rfl
@[simp] lemma pointedGnsFunctor_obj (A : Type u) [CStarAlgebra A] (ω : StatesCat.{u} A) :
    (pointedGnsFunctor.{u} A).obj ω = pointedGnsObj ω.as := rfl
lemma pointedGnsFunctor_map (A : Type u) [CStarAlgebra A] {ω μ : StatesCat.{u} A} (h : ω ⟶ μ) :
    (pointedGnsFunctor.{u} A).map h =
      eqToHom (congrArg pointedGnsObj (DiscreteLift.eq_of_hom h)) := rfl

/-- The cyclic GNS functor `StatesCat A ⥤ CyclicRepObj A`. -/
@[expose] noncomputable def cyclicGnsFunctor (A : Type u) [CStarAlgebra A] :
    StatesCat.{u} A ⥤ CyclicRepObj.{u} A := discreteLiftMapFunctor cyclicGnsObj
lemma cyclicGnsFunctor_def (A : Type u) [CStarAlgebra A] :
    cyclicGnsFunctor.{u} A = discreteLiftMapFunctor cyclicGnsObj := rfl
@[simp] lemma cyclicGnsFunctor_obj (A : Type u) [CStarAlgebra A] (ω : StatesCat.{u} A) :
    (cyclicGnsFunctor.{u} A).obj ω = cyclicGnsObj ω.as := rfl
lemma cyclicGnsFunctor_map (A : Type u) [CStarAlgebra A] {ω μ : StatesCat.{u} A} (h : ω ⟶ μ) :
    (cyclicGnsFunctor.{u} A).map h =
      eqToHom (congrArg cyclicGnsObj (DiscreteLift.eq_of_hom h)) := rfl

/-- `pointedGnsFunctor` factors through `cyclicToPointedFunctor` via `cyclicGnsFunctor`. -/
theorem cyclicGnsFunctor_comp_toPointed (A : Type u) [CStarAlgebra A] :
    cyclicGnsFunctor.{u} A ⋙ cyclicToPointedFunctor.{u} A = pointedGnsFunctor.{u} A :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun ω μ h ↦ by
    obtain rfl : ω = μ := DiscreteLift.ext (DiscreteLift.eq_of_hom h)
    have hid : h = 𝟙 ω := DiscreteLift.hom_eq; subst hid
    rw [Functor.comp_map, (cyclicGnsFunctor.{u} A).map_id,
      (cyclicToPointedFunctor.{u} A).map_id, (pointedGnsFunctor.{u} A).map_id]
    change 𝟙 (pointedGnsObj ω.as) = eqToHom rfl ≫ 𝟙 (pointedGnsObj ω.as) ≫ eqToHom rfl; simp

section PullbackIntertwiner

variable {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]

/-- Canonical pointed GNS intertwiner `pointedGnsObj (ω.pullback f) ⟶ (pointedRepPullback f).obj
(pointedGnsObj ω)` built from `gnsIntertwiner f ω`. -/
noncomputable def pointedGnsIntertwiner (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    pointedGnsObj (ω.pullback f) ⟶ (pointedRepPullback f).obj (pointedGnsObj ω) where
  toRepHom := gnsIntertwiner f ω; map_vec' := gnsIntertwiner_apply_gnsVector f ω
  adjoint_comp_self' := gnsIntertwiner_adjoint_comp_self f ω
lemma pointedGnsIntertwiner_toRepHom (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    (pointedGnsIntertwiner f ω).toRepHom = gnsIntertwiner f ω := (rfl)
@[simp] lemma pointedGnsIntertwiner_toContinuousLinearMap (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    (pointedGnsIntertwiner f ω).toContinuousLinearMap =
      (gnsIntertwiner f ω).toContinuousLinearMap := (rfl)
lemma pointedGnsIntertwiner_apply (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A)
    (v : (gnsRep (ω.pullback f)).Space) :
    pointedGnsIntertwiner f ω v = gnsIntertwiner f ω v := (rfl)
theorem pointedGnsIntertwiner_apply_gnsClass (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) (a' : A') :
    pointedGnsIntertwiner f ω (gnsClass (ω.pullback f) a') = gnsClass ω (f a') :=
  gnsIntertwiner_apply_gnsClass f ω a'
theorem pointedGnsIntertwiner_apply_gnsVector (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    pointedGnsIntertwiner f ω (gnsVector (ω.pullback f)) = gnsVector ω :=
  gnsIntertwiner_apply_gnsVector f ω

end PullbackIntertwiner

/-- Identity coherence for `pointedGnsIntertwiner`. -/
theorem pointedGnsIntertwiner_id {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    pointedGnsIntertwiner (StarAlgHom.id ℂ A) ω =
      eqToHom (congrArg pointedGnsObj (State.pullback_id ω)) ≫ eqToHom (congrArg
        (fun F : PointedRepObj.{u} A ⥤ _ ↦ F.obj (pointedGnsObj ω))
        (pointedRepPullback_id A)).symm := by
  refine PointedRepObj.hom_ext <| (pointedGnsIntertwiner_toRepHom _ ω).trans <|
    (gnsIntertwiner_id ω).trans ?_
  simp only [PointedRepObj.comp_toRepHom, pointedRepObj_eqToHom_toRepHom]; rfl

/-- Composition coherence for `pointedGnsIntertwiner`. -/
theorem pointedGnsIntertwiner_comp {A'' A' A : Type u}
    [CStarAlgebra A''] [CStarAlgebra A'] [CStarAlgebra A]
    (g : A'' →⋆ₐ[ℂ] A') (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    pointedGnsIntertwiner (f.comp g) ω =
      eqToHom (congrArg pointedGnsObj (State.pullback_comp f g ω)) ≫
        pointedGnsIntertwiner g (ω.pullback f) ≫ (pointedRepPullback g).map
          (pointedGnsIntertwiner f ω) ≫ eqToHom (congrArg (fun F : PointedRepObj.{u} A ⥤ _ ↦
            F.obj (pointedGnsObj ω)) (pointedRepPullback_comp g f)).symm := by
  refine PointedRepObj.hom_ext <| (pointedGnsIntertwiner_toRepHom _ ω).trans <|
    (gnsIntertwiner_comp g f ω).trans ?_
  simp only [PointedRepObj.comp_toRepHom, pointedRepObj_eqToHom_toRepHom,
    pointedRepPullback_map_toRepHom]; rfl

/-- Natural transformation filling the pointed GNS naturality square for `f : A ⟶ A'`. -/
@[expose] noncomputable def pointedGnsNatTrans {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    (statesPrestack.map f).toFunctor ⋙ pointedGnsFunctor A'.unop.Carrier ⟶
      pointedGnsFunctor A.unop.Carrier ⋙ (pointedRepPrestack.map f).toFunctor :=
  discreteLiftNatTrans pointedGnsObj pointedGnsIntertwiner f
@[simp] lemma pointedGnsNatTrans_app {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A')
    (ω : StatesCat.{u} A.unop.Carrier) :
    (pointedGnsNatTrans f).app ω = pointedGnsIntertwiner f.unop ω.as := rfl

/-- The pointed GNS construction as an oplax-natural transformation
`statesPrestack.toOplaxFunctor' ⟶ pointedRepPrestack.toOplaxFunctor'`. -/
@[expose] noncomputable def pointedGnsOplaxTrans :
    statesPrestack.{u}.toOplaxFunctor' ⟶ pointedRepPrestack.{u}.toOplaxFunctor' :=
  mkOplaxTransToCat (fun A ↦ pointedGnsFunctor A.unop.Carrier) (fun f ↦ pointedGnsNatTrans f)
    (fun A ω ↦ by refine (pointedGnsIntertwiner_id ω.as).trans ?_; rw [eqToHom_trans]; rfl)
    (fun {A A' A''} f g ω ↦ (pointedGnsIntertwiner_comp g.unop f.unop ω.as).trans rfl)
@[simp] lemma pointedGnsOplaxTrans_app (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) :
    pointedGnsOplaxTrans.{u}.app A = (pointedGnsFunctor A.as.unop.Carrier).toCatHom := rfl
@[simp] lemma pointedGnsOplaxTrans_naturality
    {A A' : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)} (f : A ⟶ A') :
    pointedGnsOplaxTrans.{u}.naturality f = (pointedGnsNatTrans f.as).toCatHom₂ := rfl

end PointedGNS

/-! ### Unit identity `rest ∘ GNS• = id` -/

section UnitIdentity

/-- Restricting the pointed GNS representation of `ω` recovers `ω`. -/
@[simp] theorem restObj_pointedGnsObj {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    restObj (pointedGnsObj ω) = ω :=
  State.ext_apply fun a ↦ by rw [restObj_apply]; exact inner_gnsVector_gnsRep ω a

/-- Composing `pointedGnsFunctor A` with `restFunctor A` equals the identity functor. -/
theorem pointedGns_comp_restFunctor (A : Type u) [CStarAlgebra A] :
    pointedGnsFunctor.{u} A ⋙ restFunctor.{u} A = 𝟭 (StatesCat.{u} A) :=
  CategoryTheory.Functor.ext (fun ω ↦ DiscreteLift.ext (restObj_pointedGnsObj ω.as))
    fun _ _ _ ↦ DiscreteLift.hom_eq

/-- Vertical composition `pointedGnsOplaxTrans ≫ restOplaxTrans` equals `𝟙 _`. -/
theorem pointedGns_comp_restOplaxTrans :
    pointedGnsOplaxTrans.{u} ≫ restOplaxTrans.{u} = 𝟙 statesPrestack.{u}.toOplaxFunctor' :=
  oplaxTrans_eq_of_app_eq (fun A ↦ Cat.ext (pointedGns_comp_restFunctor A.as.unop.Carrier))
    fun _ ↦ Cat.Hom₂.ext <| NatTrans.ext <| funext fun _ ↦ DiscreteLift.hom_eq

/-- Explicit component natural transformation for the unit modification at `A`. -/
@[expose] noncomputable def pointedGnsUnitNatTrans (A : UnitalCStarAlgCat.{u}ᵒᵖ) :
    (Oplax.OplaxTrans.app (𝟙 statesPrestack.{u}.toOplaxFunctor') ⟨A⟩).toFunctor ⟶
      ((pointedGnsOplaxTrans.{u} ≫ restOplaxTrans.{u}).app ⟨A⟩).toFunctor where
  app ω := DiscreteLift.eqToHom (restObj_pointedGnsObj ω.as).symm
  naturality _ _ _ := DiscreteLift.hom_eq
@[simp] lemma pointedGnsUnitNatTrans_app (A : UnitalCStarAlgCat.{u}ᵒᵖ)
    (ω : StatesCat.{u} A.unop.Carrier) :
    (pointedGnsUnitNatTrans.{u} A).app ω =
      DiscreteLift.eqToHom (restObj_pointedGnsObj ω.as).symm := rfl

/-- The unit modification `𝟙 statesPrestack.toOplaxFunctor' ⟶ pointedGnsOplaxTrans ≫
restOplaxTrans`. -/
noncomputable def pointedGnsUnitModification :
    𝟙 statesPrestack.{u}.toOplaxFunctor' ⟶ pointedGnsOplaxTrans.{u} ≫ restOplaxTrans.{u} :=
  mkOplaxModificationToCat (fun A ↦ pointedGnsUnitNatTrans.{u} A) fun _ _ ↦ DiscreteLift.hom_eq
lemma pointedGnsUnitModification_def : pointedGnsUnitModification.{u} =
    mkOplaxModificationToCat (fun A ↦ pointedGnsUnitNatTrans.{u} A)
      (fun _ _ ↦ DiscreteLift.hom_eq) := (rfl)
@[simp] lemma pointedGnsUnitModification_as_app
    (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) : pointedGnsUnitModification.{u}.as.app A =
      Cat.Hom₂.ofNatTrans (pointedGnsUnitNatTrans.{u} A.as) := (rfl)
lemma pointedGnsUnitModification_app_toNatTrans_app
    (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) (ω : StatesCat.{u} A.as.unop.Carrier) :
    (pointedGnsUnitModification.{u}.as.app A).toNatTrans.app ω =
      DiscreteLift.eqToHom (restObj_pointedGnsObj ω.as).symm := (rfl)

/-- `pointedGnsUnitModification` coincides with `eqToHom pointedGns_comp_restOplaxTrans.symm`. -/
theorem pointedGnsUnitModification_eq :
    pointedGnsUnitModification.{u} = eqToHom pointedGns_comp_restOplaxTrans.{u}.symm := by
  ext A; exact DiscreteLift.hom_eq

end UnitIdentity

/-! ### The Segal counit map and modification -/

section SegalModification

section SegalMap

variable {A : Type u} [CStarAlgebra A]

/-- Canonical Segal isometric intertwiner `pointedGnsObj (restObj r) ⟶ r`. -/
noncomputable def segalMap (r : PointedRepObj.{u} A) : pointedGnsObj (restObj r) ⟶ r where
  toRepHom :=
    { toContinuousLinearMap := (gnsUniversalIsometry (restObj r) r.toRep r.vec
        fun a ↦ (restObj_apply r a).symm).toContinuousLinearMap
      intertwines' := fun a ↦ ContinuousLinearMap.ext fun v ↦
        gnsUniversalIsometry_intertwines _ _ _ (fun a ↦ (restObj_apply r a).symm) a v }
  map_vec' := gnsUniversalIsometry_apply_gnsVector _ _ _ fun a ↦ (restObj_apply r a).symm
  adjoint_comp_self' :=
    gnsUniversalIsometry_adjoint_comp_self _ _ _ fun a ↦ (restObj_apply r a).symm
@[simp] theorem segalMap_apply_gnsClass (r : PointedRepObj.{u} A) (a : A) :
    segalMap r (gnsClass (restObj r) a) = r.rep a r.vec :=
  gnsUniversalIsometry_apply_gnsClass _ _ _ (fun a ↦ (restObj_apply r a).symm) a
@[simp] theorem segalMap_map_vec (r : PointedRepObj.{u} A) :
    segalMap r (gnsVector (restObj r)) = r.vec := (segalMap r).map_vec
theorem norm_segalMap_apply (r : PointedRepObj.{u} A) (v : (gnsRep (restObj r)).Space) :
    ‖segalMap r v‖ = ‖v‖ := (segalMap r).norm_map v
theorem segalMap_isometry (r : PointedRepObj.{u} A) : Isometry (segalMap r) :=
  AddMonoidHomClass.isometry_of_norm (ConcreteCategory.hom (segalMap r)) (norm_segalMap_apply r)
theorem segalMap_adjoint_comp_self (r : PointedRepObj.{u} A) :
    (segalMap r).toContinuousLinearMap.adjoint.comp (segalMap r).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (gnsRep (restObj r)).Space :=
  (segalMap r).adjoint_comp_self
/-- When `r` is cyclic, `segalMap r` promotes to a linear isometric equivalence. -/
noncomputable def segalMap_toLinearIsometryEquiv_of_cyclic {r : PointedRepObj.{u} A}
    (hr : r.IsCyclic) : (gnsRep (restObj r)).Space ≃ₗᵢ[ℂ] r.Space :=
  (segalMap r).toLinearIsometryEquiv_of_cyclic hr
@[simp] lemma coe_segalMap_toLinearIsometryEquiv_of_cyclic {r : PointedRepObj.{u} A}
    (hr : r.IsCyclic) :
    (segalMap_toLinearIsometryEquiv_of_cyclic hr : (gnsRep (restObj r)).Space → r.Space) =
      segalMap r :=
  PointedRepHom.coe_toLinearIsometryEquiv_of_cyclic hr (segalMap r)
theorem segalMap_toLinearIsometryEquiv_of_cyclic_eq_gnsUniversalEquiv
    {r : PointedRepObj.{u} A} (hr : r.IsCyclic) :
    segalMap_toLinearIsometryEquiv_of_cyclic hr = gnsUniversalEquiv (restObj r) r.toRep r.vec
      (r.isCyclic_iff.mp hr) (fun a ↦ (restObj_apply r a).symm) :=
  gnsUniversalEquiv_unique _ _ _ (r.isCyclic_iff.mp hr) _ _ fun a ↦ by
    rw [coe_segalMap_toLinearIsometryEquiv_of_cyclic]; exact segalMap_apply_gnsClass r a
theorem segalMap_self_comp_adjoint_of_cyclic {r : PointedRepObj.{u} A} (hr : r.IsCyclic) :
    (segalMap r).toContinuousLinearMap.comp (segalMap r).toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ r.Space :=
  (segalMap r).self_comp_adjoint_of_cyclic hr
theorem segalMap_isIso_of_cyclic {r : PointedRepObj.{u} A} (hr : r.IsCyclic) :
    IsIso (segalMap r) := (segalMap r).isIso_of_cyclic hr
theorem segalMap_pointedGnsObj (ω : State.{u} A) :
    segalMap (pointedGnsObj ω) =
      eqToHom (congrArg pointedGnsObj (restObj_pointedGnsObj ω)) :=
  @Subsingleton.elim _ (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic _)) _ _

end SegalMap

section SegalNatTrans

variable (A : Type u) [CStarAlgebra A]

/-- Segal natural transformation `restFunctor A ⋙ pointedGnsFunctor A ⟶ 𝟭 (PointedRepObj A)`. -/
noncomputable def segalNatTrans :
    restFunctor.{u} A ⋙ pointedGnsFunctor.{u} A ⟶ 𝟭 (PointedRepObj.{u} A) where
  app r := segalMap r
  naturality {r₁ _} _ := @Subsingleton.elim _
    (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic (restObj r₁))) _ _
@[simp] lemma segalNatTrans_app (r : PointedRepObj.{u} A) :
    (segalNatTrans.{u} A).app r = segalMap r := (rfl)
theorem eq_segalMap_of_pointed {r : PointedRepObj.{u} A} (L : pointedGnsObj (restObj r) ⟶ r) :
    L = segalMap r := @Subsingleton.elim _
  (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic (restObj r))) _ _
/-- `segalNatTrans A` is the unique natural transformation
`restFunctor A ⋙ pointedGnsFunctor A ⟶ 𝟭 (PointedRepObj A)`. -/
theorem segalNatTrans_eq_of_pointed
    (α : restFunctor.{u} A ⋙ pointedGnsFunctor.{u} A ⟶ 𝟭 (PointedRepObj.{u} A)) :
    α = segalNatTrans.{u} A := NatTrans.ext <| funext fun r ↦ eq_segalMap_of_pointed A (α.app r)
theorem isIso_segalNatTrans_app_of_cyclic {r : PointedRepObj.{u} A} (hr : r.IsCyclic) :
    IsIso ((segalNatTrans.{u} A).app r) := segalMap_isIso_of_cyclic hr

end SegalNatTrans

private lemma eqToHom_pointedGnsObj_apply_gnsClass {A : Type u} [CStarAlgebra A]
    {ω₁ ω₂ : State.{u} A} (h : ω₁ = ω₂) (a : A) :
    (eqToHom (congrArg pointedGnsObj h) : pointedGnsObj ω₁ ⟶ pointedGnsObj ω₂)
      (gnsClass ω₁ a) = gnsClass ω₂ a := by subst h; rfl

/-- Naturality of the Segal map across unital $*$-homomorphisms `f : A' →⋆ₐ[ℂ] A`. -/
theorem segalMap_naturality {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A) :
    pointedGnsIntertwiner f (restObj r) ≫ (pointedRepPullback f).map (segalMap r) =
      eqToHom (congrArg pointedGnsObj (restObj_pointedRepPullback f r).symm) ≫
        segalMap ((pointedRepPullback f).obj r) := by
  refine PointedRepObj.hom_ext <|
    pointedGnsObj_hom_eq_of_denseRange ((restObj r).pullback f) fun a' ↦ ?_
  change ((pointedRepPullback f).map (segalMap r))
      (pointedGnsIntertwiner f (restObj r) (gnsClass ((restObj r).pullback f) a')) =
    segalMap ((pointedRepPullback f).obj r) ((eqToHom (congrArg pointedGnsObj
      (restObj_pointedRepPullback f r).symm)) (gnsClass ((restObj r).pullback f) a'))
  rw [pointedGnsIntertwiner_apply_gnsClass]
  change segalMap r (gnsClass (restObj r) (f a')) = _
  rw [eqToHom_pointedGnsObj_apply_gnsClass (restObj_pointedRepPullback f r).symm,
    segalMap_apply_gnsClass, segalMap_apply_gnsClass]; rfl

/-- Naturality coherence of `segalNatTrans` across morphisms in `UnitalCStarAlgCatᵒᵖ`. -/
theorem segalNatTrans_oplax_naturality {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A')
    (r : pointedRepPrestack.{u}.obj A) :
    (segalNatTrans.{u} A'.unop.Carrier).app ((pointedRepPrestack.map f).toFunctor.obj r) ≫
        (Oplax.OplaxTrans.naturality
          (𝟙 pointedRepPrestack.{u}.toOplaxFunctor') f.toLoc).toNatTrans.app r =
      ((restOplaxTrans.{u} ≫ pointedGnsOplaxTrans.{u}).naturality f.toLoc).toNatTrans.app r ≫
        (pointedRepPrestack.map f).toFunctor.map ((segalNatTrans.{u} A.unop.Carrier).app r) := by
  rw [oplaxTrans_id_naturality_toNatTrans_app pointedRepPrestack.{u}.toOplaxFunctor' f.toLoc r,
    oplaxTrans_comp_naturality_toNatTrans_app restOplaxTrans.{u}
      pointedGnsOplaxTrans.{u} f.toLoc r]
  let r₀ : PointedRepObj.{u} A.unop.Carrier := r
  change segalMap ((pointedRepPullback f.unop).obj r₀) ≫ 𝟙 _ =
    (eqToHom (congrArg pointedGnsObj (restObj_pointedRepPullback f.unop r₀)) ≫
      pointedGnsIntertwiner f.unop (restObj r₀)) ≫ (pointedRepPullback f.unop).map (segalMap r₀)
  rw [Category.comp_id, Category.assoc, segalMap_naturality f.unop r₀,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The counit modification `restOplaxTrans ≫ pointedGnsOplaxTrans ⟶
𝟙 pointedRepPrestack.toOplaxFunctor'` assembled from `segalNatTrans`. -/
noncomputable def gnsCounitModification :
    restOplaxTrans.{u} ≫ pointedGnsOplaxTrans.{u} ⟶
      𝟙 pointedRepPrestack.{u}.toOplaxFunctor' :=
  mkOplaxModificationToCat (fun A ↦ segalNatTrans.{u} A.unop.Carrier)
    segalNatTrans_oplax_naturality
lemma gnsCounitModification_def :
    gnsCounitModification.{u} =
      mkOplaxModificationToCat (fun A ↦ segalNatTrans.{u} A.unop.Carrier)
        segalNatTrans_oplax_naturality := (rfl)
@[simp] lemma gnsCounitModification_as_app (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) :
    gnsCounitModification.{u}.as.app A =
      Cat.Hom₂.ofNatTrans (segalNatTrans.{u} A.as.unop.Carrier) := (rfl)
lemma gnsCounitModification_app_toNatTrans_app
    (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) (r : PointedRepObj.{u} A.as.unop.Carrier) :
    (gnsCounitModification.{u}.as.app A).toNatTrans.app r = segalMap r := by
  rw [gnsCounitModification_as_app]; rfl

/-- Restriction functor `CyclicRepObj A ⥤ StatesCat A`. -/
@[expose] noncomputable def cyclicRestFunctor (A : Type u) [CStarAlgebra A] :
    CyclicRepObj.{u} A ⥤ StatesCat.{u} A :=
  cyclicToPointedFunctor.{u} A ⋙ restFunctor.{u} A
lemma cyclicRestFunctor_def (A : Type u) [CStarAlgebra A] :
    cyclicRestFunctor.{u} A = cyclicToPointedFunctor.{u} A ⋙ restFunctor.{u} A := rfl
@[simp] lemma cyclicRestFunctor_obj (A : Type u) [CStarAlgebra A] (r : CyclicRepObj.{u} A) :
    (cyclicRestFunctor.{u} A).obj r = DiscreteLift.of (restObj r.toPointed) := rfl
lemma cyclicRestFunctor_map (A : Type u) [CStarAlgebra A] {r₁ r₂ : CyclicRepObj.{u} A}
    (L : r₁ ⟶ r₂) : (cyclicRestFunctor.{u} A).map L = (restFunctor.{u} A).map L := rfl

/-- On cyclic representations, `segalMap` yields a natural isomorphism
`cyclicRestFunctor A ⋙ cyclicGnsFunctor A ≅ 𝟭 (CyclicRepObj A)`. -/
noncomputable def segalCyclicNatIso (A : Type u) [CStarAlgebra A] :
    cyclicRestFunctor.{u} A ⋙ cyclicGnsFunctor.{u} A ≅ 𝟭 (CyclicRepObj.{u} A) :=
  NatIso.ofComponents
    (fun r ↦ let L : cyclicGnsObj (restObj r.toPointed) ⟶ r := segalMap r.toPointed
      @asIso _ _ _ _ L (CyclicRepObj.isIso_hom L))
    fun {_ _} _ ↦ Subsingleton.elim _ _
@[simp] lemma segalCyclicNatIso_hom_app (A : Type u) [CStarAlgebra A] (r : CyclicRepObj.{u} A) :
    (segalCyclicNatIso.{u} A).hom.app r =
      (segalMap r.toPointed : cyclicGnsObj (restObj r.toPointed) ⟶ r) :=
  Subsingleton.elim _ _

end SegalModification

/-! ### Main 2-categorical adjunction, hom-equivalence, and uniqueness characterization -/

section MainAdjunction

/-- The 2-categorical adjunction `pointedGnsOplaxTrans ⊣ restOplaxTrans` in
`LocallyDiscrete (UnitalCStarAlgCatᵒᵖ) ⥤ᵒᵖᴸ Cat`. -/
noncomputable def gnsAdjunction : pointedGnsOplaxTrans.{u} ⊣ restOplaxTrans.{u} :=
  oplaxAdjunctionToCatMk pointedGnsOplaxTrans.{u} restOplaxTrans.{u}
    pointedGnsUnitModification.{u} gnsCounitModification.{u}
    (fun _ ω ↦ @Subsingleton.elim _
      (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic ω.as)) _ _)
    (fun _ _ ↦ DiscreteLift.hom_eq)
@[simp] lemma gnsAdjunction_unit : gnsAdjunction.{u}.unit = pointedGnsUnitModification.{u} :=
  oplaxAdjunctionToCatMk_unit _ _ _ _ _ _
@[simp] lemma gnsAdjunction_counit : gnsAdjunction.{u}.counit = gnsCounitModification.{u} :=
  oplaxAdjunctionToCatMk_counit _ _ _ _ _ _

/-- For every unital $C^*$-algebra `A`, evaluating `gnsAdjunction` gives `pointedGnsFunctor A ⊣
restFunctor A`. -/
noncomputable def gnsAdjunctionAt (A : Type u) [CStarAlgebra A] :
    pointedGnsFunctor.{u} A ⊣ restFunctor.{u} A :=
  oplaxAdjunctionEvalCat gnsAdjunction.{u} ⟨Opposite.op (UnitalCStarAlgCat.of A)⟩
theorem gnsAdjunctionAt_eq_eval (A : Type u) [CStarAlgebra A] :
    gnsAdjunctionAt.{u} A =
      oplaxAdjunctionEvalCat gnsAdjunction.{u} ⟨Opposite.op (UnitalCStarAlgCat.of A)⟩ := (rfl)
@[simp] lemma gnsAdjunctionAt_counit (A : Type u) [CStarAlgebra A] :
    (gnsAdjunctionAt.{u} A).counit = segalNatTrans.{u} A := by
  rw [gnsAdjunctionAt_eq_eval, oplaxAdjunctionEvalCat_counit, gnsAdjunction_counit,
    gnsCounitModification_as_app]; rfl
@[simp] lemma gnsAdjunctionAt_unit_app (A : Type u) [CStarAlgebra A] (ω : StatesCat.{u} A) :
    (gnsAdjunctionAt.{u} A).unit.app ω = DiscreteLift.eqToHom (restObj_pointedGnsObj ω.as).symm :=
  by rw [gnsAdjunctionAt_eq_eval, oplaxAdjunctionEvalCat_unit, gnsAdjunction_unit]; rfl

/-- Hom-set bijection `(pointedGnsObj ω ⟶ r) ≃ (DiscreteLift.of ω ⟶ (restFunctor A).obj r)`. -/
noncomputable def gnsHomEquiv {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) (r : PointedRepObj.{u} A) :
    (pointedGnsObj ω ⟶ r) ≃ (DiscreteLift.of ω ⟶ (restFunctor.{u} A).obj r) :=
  (gnsAdjunctionAt.{u} A).homEquiv (DiscreteLift.of ω) r
lemma gnsHomEquiv_def {A : Type u} [CStarAlgebra A] (ω : State.{u} A) (r : PointedRepObj.{u} A) :
    gnsHomEquiv ω r = (gnsAdjunctionAt.{u} A).homEquiv (DiscreteLift.of ω) r := (rfl)
theorem gnsHomEquiv_symm_eqToHom {A : Type u} [CStarAlgebra A]
    {ω : State.{u} A} {r : PointedRepObj.{u} A} (h : ω = restObj r) :
    (gnsHomEquiv ω r).symm ⟨h⟩ = eqToHom (congrArg pointedGnsObj h) ≫ segalMap r :=
  @Subsingleton.elim _ (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic ω)) _ _
/-- Whenever `ω = restObj r`, there exists a unique morphism `pointedGnsObj ω ⟶ r`. -/
theorem unique_hom_pointedGnsObj_of_restObj_eq {A : Type u} [CStarAlgebra A]
    {ω : State.{u} A} {r : PointedRepObj.{u} A} (h : ω = restObj r) :
    ∃! _ : pointedGnsObj ω ⟶ r, True :=
  ⟨(gnsHomEquiv ω r).symm ⟨h⟩, trivial, fun _ _ ↦
    @Subsingleton.elim _ (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic ω)) _ _⟩
/-- Whenever `ω ≠ restObj r`, there is no morphism `pointedGnsObj ω ⟶ r`. -/
theorem isEmpty_hom_pointedGnsObj_of_restObj_ne {A : Type u} [CStarAlgebra A]
    {ω : State.{u} A} {r : PointedRepObj.{u} A} (h : ω ≠ restObj r) :
    IsEmpty (pointedGnsObj ω ⟶ r) :=
  ⟨fun L ↦ h (DiscreteLift.eq_of_hom (gnsHomEquiv ω r L))⟩

/-- Adjoint equivalence `CyclicRepObj A ≌ StatesCat A`. -/
@[expose] noncomputable def cyclicRepEquivStates (A : Type u) [CStarAlgebra A] :
    CyclicRepObj.{u} A ≌ StatesCat.{u} A where
  functor := cyclicRestFunctor.{u} A
  inverse := cyclicGnsFunctor.{u} A
  unitIso := (segalCyclicNatIso.{u} A).symm
  counitIso := NatIso.ofComponents
    (fun ω ↦ eqToIso (DiscreteLift.ext (restObj_pointedGnsObj ω.as))) fun _ ↦ DiscreteLift.hom_eq
  functor_unitIso_comp _ := DiscreteLift.hom_eq
@[simp] lemma cyclicRepEquivStates_functor (A : Type u) [CStarAlgebra A] :
    (cyclicRepEquivStates.{u} A).functor = cyclicRestFunctor.{u} A := rfl
@[simp] lemma cyclicRepEquivStates_inverse (A : Type u) [CStarAlgebra A] :
    (cyclicRepEquivStates.{u} A).inverse = cyclicGnsFunctor.{u} A := rfl
/-- Two cyclic representations of `A` are isomorphic iff they restrict to the same state. -/
theorem cyclicRep_iso_iff_restObj_eq {A : Type u} [CStarAlgebra A]
    (r₁ r₂ : CyclicRepObj.{u} A) :
    Nonempty (r₁ ≅ r₂) ↔ restObj r₁.toPointed = restObj r₂.toPointed :=
  ⟨fun ⟨e⟩ ↦ (restObj_eq_of_hom e.hom).symm, fun h ↦
    ⟨(cyclicRepEquivStates.{u} A).functor.preimageIso (eqToIso (DiscreteLift.ext h))⟩⟩

/-! ### Abstract characterization of the GNS construction and uniqueness of left adjoints -/

/-- Abstract data characterizing a left adjoint to `restOplaxTrans`: an object map `gnsObj`,
pullback intertwiners `gnsMor`, and counit maps `counitMor` satisfying functoriality, naturality,
`restObj ∘ gnsObj = id`, and identity on GNS objects. -/
structure IsGNSAdjointData : Type (u + 1) where
  /-- Assignment of a pointed representation to every state on `A`. -/
  gnsObj : ∀ {A : Type u} [CStarAlgebra A], State.{u} A → PointedRepObj.{u} A
  /-- Pullback intertwiner `gnsObj (ω.pullback f) ⟶ (pointedRepPullback f).obj (gnsObj ω)`. -/
  gnsMor : ∀ {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A),
    gnsObj (ω.pullback f) ⟶ (pointedRepPullback f).obj (gnsObj ω)
  /-- Counit intertwiner `gnsObj (restObj r) ⟶ r`. -/
  counitMor : ∀ {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A), gnsObj (restObj r) ⟶ r
  /-- Identity coherence for `gnsMor`. -/
  gnsMor_id : ∀ {A : Type u} [CStarAlgebra A] (ω : State.{u} A),
    gnsMor (StarAlgHom.id ℂ A) ω = eqToHom (congrArg gnsObj (State.pullback_id ω)) ≫ eqToHom
      (congrArg (fun F : PointedRepObj.{u} A ⥤ _ ↦ F.obj (gnsObj ω))
        (pointedRepPullback_id A)).symm
  /-- Composition coherence for `gnsMor`. -/
  gnsMor_comp : ∀ {A'' A' A : Type u} [CStarAlgebra A''] [CStarAlgebra A'] [CStarAlgebra A]
    (g : A'' →⋆ₐ[ℂ] A') (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A),
    gnsMor (f.comp g) ω = eqToHom (congrArg gnsObj (State.pullback_comp f g ω)) ≫
      gnsMor g (ω.pullback f) ≫ (pointedRepPullback g).map (gnsMor f ω) ≫ eqToHom
        (congrArg (fun F : PointedRepObj.{u} A ⥤ _ ↦ F.obj (gnsObj ω))
          (pointedRepPullback_comp g f)).symm
  /-- Naturality of `counitMor` across unital $*$-homomorphisms. -/
  counitMor_naturality : ∀ {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (r : PointedRepObj.{u} A),
    gnsMor f (restObj r) ≫ (pointedRepPullback f).map (counitMor r) =
      eqToHom (congrArg gnsObj (restObj_pointedRepPullback f r).symm) ≫
        counitMor ((pointedRepPullback f).obj r)
  /-- Left inverse law `restObj (gnsObj ω) = ω`. -/
  restObj_gnsObj : ∀ {A : Type u} [CStarAlgebra A] (ω : State.{u} A), restObj (gnsObj ω) = ω
  /-- Counit on `gnsObj ω` reduces to the identity (up to `restObj_gnsObj`). -/
  counitMor_gnsObj : ∀ {A : Type u} [CStarAlgebra A] (ω : State.{u} A),
    counitMor (gnsObj ω) = eqToHom (congrArg gnsObj (restObj_gnsObj ω))

private lemma subsingleton_hom_of_counit
    (gObj : ∀ {A : Type u} [CStarAlgebra A], State.{u} A → PointedRepObj.{u} A)
    (cMor : ∀ {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A), gObj (restObj r) ⟶ r)
    {A : Type u} [CStarAlgebra A] (ω : State.{u} A) (r : PointedRepObj.{u} A) :
    Subsingleton (gObj ω ⟶ r) :=
  let φ : gObj ω ⟶ pointedGnsObj ω :=
    eqToHom (congrArg gObj (restObj_pointedGnsObj ω).symm) ≫ cMor (pointedGnsObj ω)
  have : IsIso φ := PointedRepHom.isIso_of_cyclic (pointedGnsObj_isCyclic ω) φ
  have : Subsingleton (pointedGnsObj ω ⟶ r) :=
    PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic ω)
  ⟨fun L₁ L₂ ↦ by
    simpa [← Category.assoc] using congrArg (φ ≫ ·) (Subsingleton.elim (inv φ ≫ L₁) (inv φ ≫ L₂))⟩

namespace IsGNSAdjointData

/-- Functor `StatesCat A ⥤ PointedRepObj A` induced by `d : IsGNSAdjointData`. -/
@[expose] noncomputable def toFunctor (d : IsGNSAdjointData.{u}) (A : Type u) [CStarAlgebra A] :
    StatesCat.{u} A ⥤ PointedRepObj.{u} A :=
  discreteLiftMapFunctor d.gnsObj
@[simp] lemma toFunctor_obj (d : IsGNSAdjointData.{u}) (A : Type u) [CStarAlgebra A]
    (ω : StatesCat.{u} A) : (d.toFunctor A).obj ω = d.gnsObj ω.as := rfl

/-- Naturality square filling for `d : IsGNSAdjointData`. -/
@[expose] noncomputable def toNatTrans (d : IsGNSAdjointData.{u})
    {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    (statesPrestack.map f).toFunctor ⋙ d.toFunctor A'.unop.Carrier ⟶
      d.toFunctor A.unop.Carrier ⋙ (pointedRepPrestack.map f).toFunctor :=
  discreteLiftNatTrans d.gnsObj d.gnsMor f
@[simp] lemma toNatTrans_app (d : IsGNSAdjointData.{u}) {A A' : UnitalCStarAlgCat.{u}ᵒᵖ}
    (f : A ⟶ A') (ω : StatesCat.{u} A.unop.Carrier) :
    (d.toNatTrans f).app ω = d.gnsMor f.unop ω.as := rfl

/-- Oplax-natural transformation `statesPrestack.toOplaxFunctor' ⟶
pointedRepPrestack.toOplaxFunctor'` induced by `d : IsGNSAdjointData`. -/
@[expose] noncomputable def toOplaxTrans (d : IsGNSAdjointData.{u}) :
    statesPrestack.{u}.toOplaxFunctor' ⟶ pointedRepPrestack.{u}.toOplaxFunctor' :=
  mkOplaxTransToCat (fun A ↦ d.toFunctor A.unop.Carrier) (fun f ↦ d.toNatTrans f)
    (fun A ω ↦ by refine (d.gnsMor_id ω.as).trans ?_; rw [eqToHom_trans]; rfl)
    (fun {A A' A''} f g ω ↦ (d.gnsMor_comp g.unop f.unop ω.as).trans rfl)
@[simp] lemma toOplaxTrans_app (d : IsGNSAdjointData.{u})
    (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) :
    d.toOplaxTrans.app A = (d.toFunctor A.as.unop.Carrier).toCatHom := rfl
@[simp] lemma toOplaxTrans_naturality (d : IsGNSAdjointData.{u})
    {A A' : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)} (f : A ⟶ A') :
    d.toOplaxTrans.naturality f = (d.toNatTrans f.as).toCatHom₂ := rfl

/-- `d.counitMor (pointedGnsObj ω)` induces an isomorphism `d.gnsObj ω ≅ pointedGnsObj ω`. -/
theorem isIso_counit_pointedGns (d : IsGNSAdjointData.{u}) {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) :
    IsIso (eqToHom (congrArg d.gnsObj (restObj_pointedGnsObj ω).symm) ≫
      d.counitMor (pointedGnsObj ω)) :=
  PointedRepHom.isIso_of_cyclic (pointedGnsObj_isCyclic ω) _
theorem subsingleton_hom_gnsObj (d : IsGNSAdjointData.{u}) {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) (r : PointedRepObj.{u} A) : Subsingleton (d.gnsObj ω ⟶ r) :=
  subsingleton_hom_of_counit d.gnsObj d.counitMor ω r
/-- Every representation `d.gnsObj ω` arising from `IsGNSAdjointData` is cyclic. -/
theorem gnsObj_isCyclic (d : IsGNSAdjointData.{u}) {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) : (d.gnsObj ω).IsCyclic := by
  let φ : d.gnsObj ω ⟶ pointedGnsObj ω :=
    eqToHom (congrArg d.gnsObj (restObj_pointedGnsObj ω).symm) ≫ d.counitMor (pointedGnsObj ω)
  have : IsIso φ := d.isIso_counit_pointedGns ω
  let ψ' : PointedRepHom (pointedGnsObj ω) (d.gnsObj ω) := inv φ
  have hsurj : Function.Surjective ψ' := fun x ↦ ⟨φ x, by change (φ ≫ inv φ) x = x; simp⟩
  have hcomp : ψ' ∘ (fun a : A ↦ (pointedGnsObj ω).rep a (pointedGnsObj ω).vec) =
      fun a : A ↦ (d.gnsObj ω).rep a (d.gnsObj ω).vec :=
    funext fun a ↦ (ψ'.intertwines_apply a (pointedGnsObj ω).vec).trans (congrArg _ ψ'.map_vec)
  rw [PointedRepObj.isCyclic_iff, ← hcomp]
  exact hsurj.denseRange.comp ((pointedGnsObj ω).isCyclic_iff.mp (pointedGnsObj_isCyclic ω))
    (map_continuous ψ')
/-- Naturality of `d.counitMor` with respect to morphisms in `PointedRepObj A`. -/
theorem counitMor_naturality_hom (d : IsGNSAdjointData.{u}) {A : Type u} [CStarAlgebra A]
    {r₁ r₂ : PointedRepObj.{u} A} (L : r₁ ⟶ r₂) :
    eqToHom (congrArg d.gnsObj (restObj_eq_of_hom L).symm) ≫ d.counitMor r₂ =
      d.counitMor r₁ ≫ L := @Subsingleton.elim _ (d.subsingleton_hom_gnsObj (restObj r₁) r₂) _ _

/-- Unit modification associated to `d : IsGNSAdjointData`. -/
noncomputable def toUnitModification (d : IsGNSAdjointData.{u}) :
    𝟙 statesPrestack.{u}.toOplaxFunctor' ⟶ d.toOplaxTrans ≫ restOplaxTrans.{u} :=
  mkOplaxModificationToCat
    (fun _ ↦ { app := fun ω ↦ DiscreteLift.eqToHom (d.restObj_gnsObj ω.as).symm,
               naturality := fun _ _ _ ↦ DiscreteLift.hom_eq })
    (fun _ _ ↦ DiscreteLift.hom_eq)

/-- Counit modification associated to `d : IsGNSAdjointData`. -/
noncomputable def toCounitModification (d : IsGNSAdjointData.{u}) :
    restOplaxTrans.{u} ≫ d.toOplaxTrans ⟶ 𝟙 pointedRepPrestack.{u}.toOplaxFunctor' :=
  mkOplaxModificationToCat
    (fun _ ↦ { app := fun r ↦ d.counitMor r,
               naturality := fun {_ _} L ↦ d.counitMor_naturality_hom L })
    (fun {A A'} f r ↦ by
      rw [oplaxTrans_id_naturality_toNatTrans_app
        pointedRepPrestack.{u}.toOplaxFunctor' f.toLoc r,
        oplaxTrans_comp_naturality_toNatTrans_app restOplaxTrans.{u} d.toOplaxTrans f.toLoc r]
      let r₀ : PointedRepObj.{u} A.unop.Carrier := r
      change d.counitMor ((pointedRepPullback f.unop).obj r₀) ≫ 𝟙 _ =
        (eqToHom (congrArg d.gnsObj (restObj_pointedRepPullback f.unop r₀)) ≫
          d.gnsMor f.unop (restObj r₀)) ≫ (pointedRepPullback f.unop).map (d.counitMor r₀)
      rw [Category.comp_id, Category.assoc, d.counitMor_naturality f.unop r₀,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])

/-- Adjunction `d.toOplaxTrans ⊣ restOplaxTrans` induced by `d : IsGNSAdjointData`. -/
noncomputable def toAdjunction (d : IsGNSAdjointData.{u}) : d.toOplaxTrans ⊣ restOplaxTrans.{u} :=
  oplaxAdjunctionToCatMk d.toOplaxTrans restOplaxTrans.{u}
    d.toUnitModification d.toCounitModification
    (fun _ ω ↦ @Subsingleton.elim _ (d.subsingleton_hom_gnsObj ω.as (d.gnsObj ω.as)) _ _)
    (fun _ _ ↦ DiscreteLift.hom_eq)
@[simp] lemma toAdjunction_unit (d : IsGNSAdjointData.{u}) :
    d.toAdjunction.unit = d.toUnitModification := oplaxAdjunctionToCatMk_unit _ _ _ _ _ _
@[simp] lemma toAdjunction_counit (d : IsGNSAdjointData.{u}) :
    d.toAdjunction.counit = d.toCounitModification := oplaxAdjunctionToCatMk_counit _ _ _ _ _ _

/-- Canonical 2-isomorphism `pointedGnsOplaxTrans ≅ d.toOplaxTrans` via `leftAdjointUniqueIso`. -/
noncomputable def iso_pointedGns (d : IsGNSAdjointData.{u}) :
    pointedGnsOplaxTrans.{u} ≅ d.toOplaxTrans :=
  leftAdjointUniqueIso gnsAdjunction.{u} d.toAdjunction
lemma iso_pointedGns_def (d : IsGNSAdjointData.{u}) :
    d.iso_pointedGns = leftAdjointUniqueIso gnsAdjunction.{u} d.toAdjunction := (rfl)
theorem iso_pointedGns_unit (d : IsGNSAdjointData.{u}) :
    gnsAdjunction.{u}.unit ≫ d.iso_pointedGns.hom ▷ restOplaxTrans.{u} = d.toAdjunction.unit :=
  leftAdjointUniqueIso_unit gnsAdjunction.{u} d.toAdjunction
theorem iso_pointedGns_counit (d : IsGNSAdjointData.{u}) :
    restOplaxTrans.{u} ◁ d.iso_pointedGns.hom ≫ d.toAdjunction.counit =
      gnsAdjunction.{u}.counit :=
  leftAdjointUniqueIso_counit gnsAdjunction.{u} d.toAdjunction

/-- Extract `IsGNSAdjointData` from any adjunction `adj : σ ⊣ restOplaxTrans`. -/
noncomputable def ofAdjunction {σ : statesPrestack.{u}.toOplaxFunctor' ⟶
    pointedRepPrestack.{u}.toOplaxFunctor'} (adj : σ ⊣ restOplaxTrans.{u}) :
    IsGNSAdjointData.{u} :=
  let gObj {A : Type u} [CStarAlgebra A] (ω : State.{u} A) : PointedRepObj.{u} A :=
    (σ.app ⟨Opposite.op (UnitalCStarAlgCat.of A)⟩).toFunctor.obj (DiscreteLift.of ω)
  let cMor {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A) : gObj (restObj r) ⟶ r :=
    (adj.counit.as.app ⟨Opposite.op (UnitalCStarAlgCat.of A)⟩).toNatTrans.app r
  { gnsObj := gObj
    gnsMor := fun {A' A} _ _ f ω ↦ (σ.naturality (Quiver.Hom.op (X := UnitalCStarAlgCat.of A')
      (Y := UnitalCStarAlgCat.of A) f).toLoc).toNatTrans.app (DiscreteLift.of ω)
    counitMor := cMor
    gnsMor_id := fun _ ↦ @Subsingleton.elim _ (subsingleton_hom_of_counit gObj cMor _ _) _ _
    gnsMor_comp := fun _ _ _ ↦ @Subsingleton.elim _ (subsingleton_hom_of_counit gObj cMor _ _) _ _
    counitMor_naturality := fun _ _ ↦
      @Subsingleton.elim _ (subsingleton_hom_of_counit gObj cMor _ _) _ _
    restObj_gnsObj := fun {A} _ ω ↦ (DiscreteLift.eq_of_hom ((adj.unit.as.app
      ⟨Opposite.op (UnitalCStarAlgCat.of A)⟩).toNatTrans.app (DiscreteLift.of ω))).symm
    counitMor_gnsObj := fun _ ↦
      @Subsingleton.elim _ (subsingleton_hom_of_counit gObj cMor _ _) _ _ }

end IsGNSAdjointData

/-- The canonical `IsGNSAdjointData` packaged from the pointed GNS construction. -/
@[expose] noncomputable def gnsAdjointData : IsGNSAdjointData.{u} where
  gnsObj := pointedGnsObj; gnsMor := pointedGnsIntertwiner; counitMor := segalMap
  gnsMor_id := pointedGnsIntertwiner_id; gnsMor_comp := pointedGnsIntertwiner_comp
  counitMor_naturality := segalMap_naturality; restObj_gnsObj := restObj_pointedGnsObj
  counitMor_gnsObj := segalMap_pointedGnsObj
@[simp] lemma gnsAdjointData_gnsObj {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    gnsAdjointData.{u}.gnsObj ω = pointedGnsObj ω := rfl
@[simp] lemma gnsAdjointData_gnsMor {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    gnsAdjointData.{u}.gnsMor f ω = pointedGnsIntertwiner f ω := rfl
@[simp] lemma gnsAdjointData_counitMor {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A) :
    gnsAdjointData.{u}.counitMor r = segalMap r := rfl

private lemma isGNSAdjointData_ext_counit
    (gObj : ∀ {A : Type u} [CStarAlgebra A], State.{u} A → PointedRepObj.{u} A)
    (gMor : ∀ {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
      (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A),
      gObj (ω.pullback f) ⟶ (pointedRepPullback f).obj (gObj ω))
    {c₁ c₂ : ∀ {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A), gObj (restObj r) ⟶ r}
    (hc : @c₁ = @c₂) (id₁ id₂ comp₁ comp₂ nat₁ nat₂ rest₁ rest₂ counit₁ counit₂) :
    (⟨gObj, gMor, c₁, id₁, comp₁, nat₁, rest₁, counit₁⟩ : IsGNSAdjointData.{u}) =
      ⟨gObj, gMor, c₂, id₂, comp₂, nat₂, rest₂, counit₂⟩ := by subst hc; rfl

/-- `gnsAdjointData` agrees with `IsGNSAdjointData.ofAdjunction gnsAdjunction`. -/
theorem gnsAdjointData_eq_ofAdjunction :
    gnsAdjointData.{u} = IsGNSAdjointData.ofAdjunction gnsAdjunction.{u} := by
  have hc : (fun {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A) ↦ segalMap r) =
      fun {A : Type u} [CStarAlgebra A] (r : PointedRepObj.{u} A) ↦
        (gnsAdjunction.{u}.counit.as.app
          ⟨Opposite.op (UnitalCStarAlgCat.of A)⟩).toNatTrans.app r := by
    funext A _ r; rw [gnsAdjunction_counit, gnsCounitModification_as_app]; rfl
  dsimp only [gnsAdjointData, IsGNSAdjointData.ofAdjunction]
  exact isGNSAdjointData_ext_counit pointedGnsObj pointedGnsIntertwiner hc _ _ _ _ _ _ _ _ _ _

end MainAdjunction

end Papers.arxiv_1609_08975
