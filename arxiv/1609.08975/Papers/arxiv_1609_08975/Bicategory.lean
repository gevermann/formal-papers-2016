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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Oplax

/-!
# 2-Categorical Preliminaries for the GNS Adjunction

This module formalizes Appendix A of Arthur J. Parzygnat, *"From observables and states to Hilbert
space and back: a 2-categorical adjunction"* (`arXiv:1609.08975v2`), under standard Lean axioms,
building directly on Mathlib's bicategory library (`B ⥤ᵒᵖᴸ C`, `Oplax.OplaxTrans`,
`Oplax.OplaxTrans.Modification`, and `Bicategory.Adjunction`).

We provide:
1. Constructors for oplax natural transformations and modifications between 1-categorical functors
   `F G : I ⥤ B` into a strict bicategory `B` (promoted via `Functor.toOplaxFunctor'`), specialized
   componentwise to `Cat`, together with promotion of ordinary natural transformations `α : F ⟶ G`
   to oplax transformations.
2. Uniqueness up to canonical 2-isomorphism of left adjoints to a given 1-morphism in any
   bicategory, compatible with both the unit and the counit.
3. Pointwise characterization, construction, and evaluation of adjunctions in the functor
   bicategory `B ⥤ᵒᵖᴸ C` equipped with oplax transformations and modifications, including
   specialization to ordinary categorical adjunctions when `C = Cat`.

## Main declarations

* `Papers.arxiv_1609_08975.mkOplaxTransOfFunctor`: constructs an oplax transformation
  `F.toOplaxFunctor' ⟶ G.toOplaxFunctor'` from object and 1-morphism components for `F G : I ⥤ B`
  with `[Bicategory.Strict B]`.
* `Papers.arxiv_1609_08975.mkOplaxTransToCat`: constructs an oplax transformation between
  functors `F G : I ⥤ Cat` from functors `F.obj x ⥤ G.obj x`, natural transformations
  `(F.map f).toFunctor ⋙ app y ⟶ app x ⋙ (G.map f).toFunctor`, and componentwise identity and
  composition laws.
* `Papers.arxiv_1609_08975.mkOplaxTransOfNatTrans`: promotes an ordinary natural transformation
  `α : F ⟶ G` (`F G : I ⥤ B`, `[Bicategory.Strict B]`) to an oplax transformation
  `F.toOplaxFunctor' ⟶ G.toOplaxFunctor'`.
* `Papers.arxiv_1609_08975.mkOplaxModificationOfFunctor`: constructs a modification between
  oplax transformations of `F.toOplaxFunctor'` and `G.toOplaxFunctor'`.
* `Papers.arxiv_1609_08975.mkOplaxModificationToCat`: constructs a modification between oplax
  transformations of `F, G : I ⥤ Cat` from componentwise naturality squares.
* `Papers.arxiv_1609_08975.oplaxTrans_id_naturality_toNatTrans_app` and
  `Papers.arxiv_1609_08975.oplaxTrans_comp_naturality_toNatTrans_app`: explicit object-level
  formulas for identity and vertical composition of `Cat`-valued oplax transformations.
* `Papers.arxiv_1609_08975.leftAdjointUniqueIso`: canonical 2-isomorphism `f ≅ f'` between two
  left adjoints of the same 1-morphism `g`, with compatibility lemmas
  `leftAdjointUniqueIso_unit`, `leftAdjointUniqueIso_counit`, uniqueness lemmas
  `eq_leftAdjointUniqueIso_hom_of_unit`, `eq_leftAdjointUniqueIso_hom_of_counit`, and existential
  packaging `exists_iso_leftAdjoint_of_adjunction`.
* `Papers.arxiv_1609_08975.oplaxAdjunction_iff_pointwise`: equivalence between the modification
  zig-zag identities in `B ⥤ᵒᵖᴸ C` and the pointwise zig-zag identities in `C`.
* `Papers.arxiv_1609_08975.oplaxAdjunctionMk` and
  `Papers.arxiv_1609_08975.oplaxAdjunctionToCatMk`: construct an adjunction in `B ⥤ᵒᵖᴸ C`
  (and in `B ⥤ᵒᵖᴸ Cat`) from pointwise triangle identities.
* `Papers.arxiv_1609_08975.oplaxAdjunctionEval` and
  `Papers.arxiv_1609_08975.oplaxAdjunctionEvalCat`: evaluate an adjunction in `B ⥤ᵒᵖᴸ C` (and
  `B ⥤ᵒᵖᴸ Cat`) at any object `x : B`.

## Source correspondence

* Appendix A:
  - Definition A.1: `Oplax.OplaxTrans`, `mkOplaxTransOfFunctor`, `mkOplaxTransToCat`,
    `mkOplaxTransOfNatTrans`.
  - Definition A.10, Eq. (A.14): `Oplax.OplaxTrans.Modification`,
    `mkOplaxModificationOfFunctor`, `mkOplaxModificationToCat`.
  - Vertical composition formulas (lines 3414–3518): `Oplax.OplaxTrans.categoryStruct`,
    `Oplax.OplaxTrans.homCategory`, `oplaxTrans_id_naturality_toNatTrans_app`,
    `oplaxTrans_comp_naturality_toNatTrans_app`.
  - Definition A.20, Eqs. (A.23)–(A.24): `Bicategory.Adjunction`, `Bicategory.leftZigzag`,
    `Bicategory.rightZigzag`.
  - Lemma A.25, Eqs. (A.26)–(A.27): `leftAdjointUniqueIso`, `leftAdjointUniqueIso_unit`,
    `leftAdjointUniqueIso_counit`, `eq_leftAdjointUniqueIso_hom_of_unit`,
    `eq_leftAdjointUniqueIso_hom_of_counit`, `exists_iso_leftAdjoint_of_adjunction`.
  - Definition A.28: `Oplax.OplaxTrans.OplaxFunctor.bicategory`.
  - Lemma A.29, Remark A.32: `oplaxAdjunction_iff_pointwise`, `oplaxAdjunctionMk`,
    `oplaxAdjunctionToCatMk`, `oplaxAdjunctionEval`, `oplaxAdjunctionEvalCat`.
-/

public section

namespace Papers.arxiv_1609_08975

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory CategoryTheory.Oplax.OplaxTrans
  CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

/-! ### Locally discrete oplax transformation and modification constructors -/

section LocallyDiscreteStrict

variable {I : Type u₁} [Category.{v₁} I]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {F G : I ⥤ B}

/-- Construct an oplax natural transformation `F.toOplaxFunctor' ⟶ G.toOplaxFunctor'` between
functors `F G : I ⥤ B` from a 1-category `I` into a strict bicategory `B`. Because `LocallyDiscrete
I` has only identity 2-morphisms, coherence with respect to 2-morphisms holds automatically. -/
@[expose]
def mkOplaxTransOfFunctor
    (app : ∀ x : I, F.obj x ⟶ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y), F.map f ≫ app y ⟶ app x ≫ G.map f)
    (naturality_id : ∀ x : I,
      naturality (𝟙 x) ≫ app x ◁ eqToHom (G.map_id x) =
        eqToHom (F.map_id x) ▷ app x ≫ (λ_ (app x)).hom ≫ (ρ_ (app x)).inv := by cat_disch)
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z),
      naturality (f ≫ g) ≫ app x ◁ eqToHom (G.map_comp f g) =
        eqToHom (F.map_comp f g) ▷ app z ≫ (α_ (F.map f) (F.map g) (app z)).hom ≫
          F.map f ◁ naturality g ≫ (α_ (F.map f) (app y) (G.map g)).inv ≫
          naturality f ▷ G.map g ≫ (α_ (app x) (G.map f) (G.map g)).hom := by cat_disch) :
    F.toOplaxFunctor' ⟶ G.toOplaxFunctor' where
  app a := app a.as
  naturality f := naturality f.as
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    have key {X Y Y' Z : B} (u : X ⟶ Y) (v : Y ⟶ Z) (u' : X ⟶ Y') (v' : Y' ⟶ Z)
        (θ : u ≫ v ⟶ u' ≫ v') : 𝟙 u ▷ v ≫ θ = θ ≫ u' ◁ 𝟙 v' := by simp
    exact key _ _ _ _ _
  naturality_id a := naturality_id a.as
  naturality_comp f g := naturality_comp f.as g.as

@[simp]
lemma mkOplaxTransOfFunctor_app
    (app : ∀ x : I, F.obj x ⟶ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y), F.map f ≫ app y ⟶ app x ≫ G.map f)
    (naturality_id : ∀ x : I,
      naturality (𝟙 x) ≫ app x ◁ eqToHom (G.map_id x) =
        eqToHom (F.map_id x) ▷ app x ≫ (λ_ (app x)).hom ≫ (ρ_ (app x)).inv)
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z),
      naturality (f ≫ g) ≫ app x ◁ eqToHom (G.map_comp f g) =
        eqToHom (F.map_comp f g) ▷ app z ≫ (α_ (F.map f) (F.map g) (app z)).hom ≫
          F.map f ◁ naturality g ≫ (α_ (F.map f) (app y) (G.map g)).inv ≫
          naturality f ▷ G.map g ≫ (α_ (app x) (G.map f) (G.map g)).hom)
    (a : LocallyDiscrete I) :
    (mkOplaxTransOfFunctor app naturality naturality_id naturality_comp).app a = app a.as :=
  rfl

@[simp]
lemma mkOplaxTransOfFunctor_naturality
    (app : ∀ x : I, F.obj x ⟶ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y), F.map f ≫ app y ⟶ app x ≫ G.map f)
    (naturality_id : ∀ x : I,
      naturality (𝟙 x) ≫ app x ◁ eqToHom (G.map_id x) =
        eqToHom (F.map_id x) ▷ app x ≫ (λ_ (app x)).hom ≫ (ρ_ (app x)).inv)
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z),
      naturality (f ≫ g) ≫ app x ◁ eqToHom (G.map_comp f g) =
        eqToHom (F.map_comp f g) ▷ app z ≫ (α_ (F.map f) (F.map g) (app z)).hom ≫
          F.map f ◁ naturality g ≫ (α_ (F.map f) (app y) (G.map g)).inv ≫
          naturality f ▷ G.map g ≫ (α_ (app x) (G.map f) (G.map g)).hom)
    {a b : LocallyDiscrete I} (f : a ⟶ b) :
    (mkOplaxTransOfFunctor app naturality naturality_id naturality_comp).naturality f =
      naturality f.as :=
  rfl

/-- Promote an ordinary natural transformation `α : F ⟶ G` between functors `F G : I ⥤ B` into a
strict bicategory `B` to an oplax natural transformation `F.toOplaxFunctor' ⟶ G.toOplaxFunctor'`
whose naturality 2-morphisms are `eqToHom (α.naturality f)`. -/
@[expose]
def mkOplaxTransOfNatTrans (α : F ⟶ G) : F.toOplaxFunctor' ⟶ G.toOplaxFunctor' :=
  mkOplaxTransOfFunctor (fun x ↦ α.app x) (fun f ↦ eqToHom (α.naturality f))
    (fun x ↦ by
      simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso])
    (fun f g ↦ by
      simp [Strict.associator_eqToIso])

lemma mkOplaxTransOfNatTrans_def (α : F ⟶ G) :
    mkOplaxTransOfNatTrans α =
      mkOplaxTransOfFunctor (fun x ↦ α.app x) (fun f ↦ eqToHom (α.naturality f))
        (fun x ↦ by simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso])
        (fun f g ↦ by simp [Strict.associator_eqToIso]) :=
  rfl

@[simp]
lemma mkOplaxTransOfNatTrans_app (α : F ⟶ G) (a : LocallyDiscrete I) :
    (mkOplaxTransOfNatTrans α).app a = α.app a.as :=
  rfl

@[simp]
lemma mkOplaxTransOfNatTrans_naturality (α : F ⟶ G) {a b : LocallyDiscrete I} (f : a ⟶ b) :
    (mkOplaxTransOfNatTrans α).naturality f = eqToHom (α.naturality f.as) :=
  rfl

/-- Construct a modification `η ⟶ θ` between oplax natural transformations of `F.toOplaxFunctor'`
and `G.toOplaxFunctor'` from components `app x : η.app ⟨x⟩ ⟶ θ.app ⟨x⟩` and the 1-morphism
naturality condition. -/
@[expose]
def mkOplaxModificationOfFunctor {η θ : F.toOplaxFunctor' ⟶ G.toOplaxFunctor'}
    (app : ∀ x : I, η.app ⟨x⟩ ⟶ θ.app ⟨x⟩)
    (naturality : ∀ {x y : I} (f : x ⟶ y),
      F.map f ◁ app y ≫ θ.naturality f.toLoc =
        η.naturality f.toLoc ≫ app x ▷ G.map f := by cat_disch) :
    η ⟶ θ where
  as :=
    { app := fun a ↦ app a.as
      naturality := fun f ↦ naturality f.as }

@[simp]
lemma mkOplaxModificationOfFunctor_as_app {η θ : F.toOplaxFunctor' ⟶ G.toOplaxFunctor'}
    (app : ∀ x : I, η.app ⟨x⟩ ⟶ θ.app ⟨x⟩)
    (naturality : ∀ {x y : I} (f : x ⟶ y),
      F.map f ◁ app y ≫ θ.naturality f.toLoc =
        η.naturality f.toLoc ≫ app x ▷ G.map f)
    (a : LocallyDiscrete I) :
    (mkOplaxModificationOfFunctor app naturality).as.app a = app a.as :=
  rfl

end LocallyDiscreteStrict

section LocallyDiscreteCat

variable {I : Type u₁} [Category.{v₁} I] {F G : I ⥤ Cat.{v₂, u₂}}

/-- Construct an oplax natural transformation `F.toOplaxFunctor' ⟶ G.toOplaxFunctor'` between
`Cat`-valued functors `F G : I ⥤ Cat` from functors `app x : F.obj x ⥤ G.obj x`, natural
transformations `naturality f : (F.map f).toFunctor ⋙ app y ⟶ app x ⋙ (G.map f).toFunctor`, and
componentwise identity and composition equations on objects `u : F.obj x`. -/
@[expose]
def mkOplaxTransToCat
    (app : ∀ x : I, F.obj x ⥤ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y),
      (F.map f).toFunctor ⋙ app y ⟶ app x ⋙ (G.map f).toFunctor)
    (naturality_id : ∀ (x : I) (u : F.obj x),
      (naturality (𝟙 x)).app u =
        eqToHom ((congrArg (fun H ↦ (app x).obj (H.toFunctor.obj u)) (F.map_id x)).trans
          (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u)) (G.map_id x)).symm) := by
        cat_disch)
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (u : F.obj x),
      (naturality (f ≫ g)).app u =
        eqToHom (congrArg (fun H ↦ (app z).obj (H.toFunctor.obj u)) (F.map_comp f g)) ≫
          (naturality g).app ((F.map f).toFunctor.obj u) ≫
          (G.map g).toFunctor.map ((naturality f).app u) ≫
          eqToHom (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u))
            (G.map_comp f g)).symm := by
        cat_disch) :
    F.toOplaxFunctor' ⟶ G.toOplaxFunctor' :=
  mkOplaxTransOfFunctor
    (fun x ↦ (app x).toCatHom)
    (fun f ↦ (naturality f).toCatHom₂)
    (fun x ↦ by
      ext u
      simp [naturality_id x u])
    (fun f g ↦ by
      ext u
      simp [naturality_comp f g u])

lemma mkOplaxTransToCat_def
    (app : ∀ x : I, F.obj x ⥤ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y),
      (F.map f).toFunctor ⋙ app y ⟶ app x ⋙ (G.map f).toFunctor)
    (naturality_id : ∀ (x : I) (u : F.obj x),
      (naturality (𝟙 x)).app u =
        eqToHom ((congrArg (fun H ↦ (app x).obj (H.toFunctor.obj u)) (F.map_id x)).trans
          (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u)) (G.map_id x)).symm))
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (u : F.obj x),
      (naturality (f ≫ g)).app u =
        eqToHom (congrArg (fun H ↦ (app z).obj (H.toFunctor.obj u)) (F.map_comp f g)) ≫
          (naturality g).app ((F.map f).toFunctor.obj u) ≫
          (G.map g).toFunctor.map ((naturality f).app u) ≫
          eqToHom (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u))
            (G.map_comp f g)).symm) :
    mkOplaxTransToCat app naturality naturality_id naturality_comp =
      mkOplaxTransOfFunctor (fun x ↦ (app x).toCatHom) (fun f ↦ (naturality f).toCatHom₂)
        (fun x ↦ by ext u; simp [naturality_id x u])
        (fun f g ↦ by ext u; simp [naturality_comp f g u]) :=
  rfl

@[simp]
lemma mkOplaxTransToCat_app
    (app : ∀ x : I, F.obj x ⥤ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y),
      (F.map f).toFunctor ⋙ app y ⟶ app x ⋙ (G.map f).toFunctor)
    (naturality_id : ∀ (x : I) (u : F.obj x),
      (naturality (𝟙 x)).app u =
        eqToHom ((congrArg (fun H ↦ (app x).obj (H.toFunctor.obj u)) (F.map_id x)).trans
          (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u)) (G.map_id x)).symm))
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (u : F.obj x),
      (naturality (f ≫ g)).app u =
        eqToHom (congrArg (fun H ↦ (app z).obj (H.toFunctor.obj u)) (F.map_comp f g)) ≫
          (naturality g).app ((F.map f).toFunctor.obj u) ≫
          (G.map g).toFunctor.map ((naturality f).app u) ≫
          eqToHom (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u))
            (G.map_comp f g)).symm)
    (a : LocallyDiscrete I) :
    (mkOplaxTransToCat app naturality naturality_id naturality_comp).app a =
      (app a.as).toCatHom :=
  rfl

@[simp]
lemma mkOplaxTransToCat_naturality
    (app : ∀ x : I, F.obj x ⥤ G.obj x)
    (naturality : ∀ {x y : I} (f : x ⟶ y),
      (F.map f).toFunctor ⋙ app y ⟶ app x ⋙ (G.map f).toFunctor)
    (naturality_id : ∀ (x : I) (u : F.obj x),
      (naturality (𝟙 x)).app u =
        eqToHom ((congrArg (fun H ↦ (app x).obj (H.toFunctor.obj u)) (F.map_id x)).trans
          (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u)) (G.map_id x)).symm))
    (naturality_comp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (u : F.obj x),
      (naturality (f ≫ g)).app u =
        eqToHom (congrArg (fun H ↦ (app z).obj (H.toFunctor.obj u)) (F.map_comp f g)) ≫
          (naturality g).app ((F.map f).toFunctor.obj u) ≫
          (G.map g).toFunctor.map ((naturality f).app u) ≫
          eqToHom (congrArg (fun H ↦ H.toFunctor.obj ((app x).obj u))
            (G.map_comp f g)).symm)
    {a b : LocallyDiscrete I} (f : a ⟶ b) :
    (mkOplaxTransToCat app naturality naturality_id naturality_comp).naturality f =
      (naturality f.as).toCatHom₂ :=
  rfl

/-- Construct a modification `η ⟶ θ` between oplax natural transformations of `Cat`-valued functors
`F G : I ⥤ Cat` from natural transformations `app x : (η.app ⟨x⟩).toFunctor ⟶ (θ.app ⟨x⟩).toFunctor`
and the componentwise coherence square on objects `u : F.obj x`. -/
@[expose]
def mkOplaxModificationToCat {η θ : F.toOplaxFunctor' ⟶ G.toOplaxFunctor'}
    (app : ∀ x : I, (η.app ⟨x⟩).toFunctor ⟶ (θ.app ⟨x⟩).toFunctor)
    (naturality : ∀ {x y : I} (f : x ⟶ y) (u : F.obj x),
      (app y).app ((F.map f).toFunctor.obj u) ≫ (θ.naturality f.toLoc).toNatTrans.app u =
        (η.naturality f.toLoc).toNatTrans.app u ≫ (G.map f).toFunctor.map ((app x).app u) := by
        cat_disch) :
    η ⟶ θ :=
  mkOplaxModificationOfFunctor
    (fun x ↦ Cat.Hom₂.ofNatTrans (app x))
    (fun f ↦ by
      ext u
      exact naturality f u)

lemma mkOplaxModificationToCat_def {η θ : F.toOplaxFunctor' ⟶ G.toOplaxFunctor'}
    (app : ∀ x : I, (η.app ⟨x⟩).toFunctor ⟶ (θ.app ⟨x⟩).toFunctor)
    (naturality : ∀ {x y : I} (f : x ⟶ y) (u : F.obj x),
      (app y).app ((F.map f).toFunctor.obj u) ≫ (θ.naturality f.toLoc).toNatTrans.app u =
        (η.naturality f.toLoc).toNatTrans.app u ≫ (G.map f).toFunctor.map ((app x).app u)) :
    mkOplaxModificationToCat app naturality =
      mkOplaxModificationOfFunctor (fun x ↦ Cat.Hom₂.ofNatTrans (app x))
        (fun f ↦ by ext u; exact naturality f u) :=
  rfl

@[simp]
lemma mkOplaxModificationToCat_as_app {η θ : F.toOplaxFunctor' ⟶ G.toOplaxFunctor'}
    (app : ∀ x : I, (η.app ⟨x⟩).toFunctor ⟶ (θ.app ⟨x⟩).toFunctor)
    (naturality : ∀ {x y : I} (f : x ⟶ y) (u : F.obj x),
      (app y).app ((F.map f).toFunctor.obj u) ≫ (θ.naturality f.toLoc).toNatTrans.app u =
        (η.naturality f.toLoc).toNatTrans.app u ≫ (G.map f).toFunctor.map ((app x).app u))
    (a : LocallyDiscrete I) :
    (mkOplaxModificationToCat app naturality).as.app a = Cat.Hom₂.ofNatTrans (app a.as) :=
  rfl

end LocallyDiscreteCat

section OplaxTransCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Evaluating the naturality 2-morphism of the identity oplax transformation of a `Cat`-valued
oplax functor `F : B ⥤ᵒᵖᴸ Cat` at an object `u : F.obj a` gives the identity morphism of
`(F.map f).toFunctor.obj u`. -/
lemma oplaxTrans_id_naturality_toNatTrans_app
    (F : B ⥤ᵒᵖᴸ Cat.{v₂, u₂}) {a b : B} (f : a ⟶ b) (u : F.obj a) :
    ((𝟙 F : F ⟶ F).naturality f).toNatTrans.app u = 𝟙 ((F.map f).toFunctor.obj u) := by
  let T : F.obj a ⟶ F.obj b := F.map f
  have h : ((ρ_ T).hom ≫ (λ_ T).inv).toNatTrans.app u = 𝟙 (T.toFunctor.obj u) := by
    simp
  exact (congrArg (fun k ↦ k.toNatTrans.app u)
    (Oplax.OplaxTrans.categoryStruct_id_naturality F f)).trans h

/-- Evaluating the naturality 2-morphism of the vertical composite `η ≫ θ` of `Cat`-valued oplax
transformations at an object `u : F.obj a` gives
`(θ.app b).toFunctor.map ((η.naturality f).toNatTrans.app u)` followed by
`(θ.naturality f).toNatTrans.app ((η.app a).toFunctor.obj u)`. -/
lemma oplaxTrans_comp_naturality_toNatTrans_app
    {F G H : B ⥤ᵒᵖᴸ Cat.{v₂, u₂}} (η : F ⟶ G) (θ : G ⟶ H)
    {a b : B} (f : a ⟶ b) (u : F.obj a) :
    ((η ≫ θ).naturality f).toNatTrans.app u =
      (θ.app b).toFunctor.map ((η.naturality f).toNatTrans.app u) ≫
        (θ.naturality f).toNatTrans.app ((η.app a).toFunctor.obj u) := by
  let T : F.obj a ⟶ F.obj b := F.map f
  let U : G.obj a ⟶ G.obj b := G.map f
  let V : H.obj a ⟶ H.obj b := H.map f
  let ηa : F.obj a ⟶ G.obj a := η.app a
  let ηb : F.obj b ⟶ G.obj b := η.app b
  let θa : G.obj a ⟶ H.obj a := θ.app a
  let θb : G.obj b ⟶ H.obj b := θ.app b
  let m : T ≫ ηb ⟶ ηa ≫ U := η.naturality f
  let n : U ≫ θb ⟶ θa ≫ V := θ.naturality f
  have h : ((α_ T ηb θb).inv ≫ m ▷ θb ≫ (α_ ηa U θb).hom ≫
        ηa ◁ n ≫ (α_ ηa θa V).inv).toNatTrans.app u =
      θb.toFunctor.map (m.toNatTrans.app u) ≫ n.toNatTrans.app (ηa.toFunctor.obj u) := by
    simp
  exact (congrArg (fun k ↦ k.toNatTrans.app u)
    (Oplax.OplaxTrans.categoryStruct_comp_naturality η θ f)).trans h

end OplaxTransCat

/-! ### Uniqueness of left adjoints in a bicategory -/

section LeftAdjointUnique

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {x y : B} {f f' : x ⟶ y} {g : y ⟶ x}

private def leftAdjointUniqueHom (adj : f ⊣ g) (adj' : f' ⊣ g) : f ⟶ f' :=
  (λ_ f).inv ≫ adj'.unit ▷ f ≫ (α_ f' g f).hom ≫ f' ◁ adj.counit ≫ (ρ_ f').hom

private lemma leftAdjointUniqueHom_unit (adj : f ⊣ g) (adj' : f' ⊣ g) :
    adj.unit ≫ leftAdjointUniqueHom adj adj' ▷ g = adj'.unit := by
  dsimp only [leftAdjointUniqueHom]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 x ◁ adj.unit ≫ adj'.unit ▷ (f ≫ g)) ⊗≫
          f' ◁ adj.counit ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ adj'.unit ⊗≫ f' ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = adj'.unit := by
      rw [adj.right_triangle]
      bicategory

private lemma leftAdjointUniqueHom_counit (adj : f ⊣ g) (adj' : f' ⊣ g) :
    g ◁ leftAdjointUniqueHom adj adj' ≫ adj'.counit = adj.counit := by
  dsimp only [leftAdjointUniqueHom]
  calc
    _ = 𝟙 _ ⊗≫ g ◁ adj'.unit ▷ f ⊗≫
          ((g ≫ f') ◁ adj.counit ≫ adj'.counit ▷ 𝟙 y) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj'.unit adj'.counit ▷ f ⊗≫ adj.counit := by
      rw [whisker_exchange]
      bicategory
    _ = adj.counit := by
      rw [adj'.right_triangle]
      bicategory

private lemma eq_leftAdjointUniqueHom_of_unit (adj : f ⊣ g) (adj' : f' ⊣ g)
    {σ : f ⟶ f'} (h : adj.unit ≫ σ ▷ g = adj'.unit) :
    σ = leftAdjointUniqueHom adj adj' := by
  dsimp only [leftAdjointUniqueHom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ (σ ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫ 𝟙 _ := by
      rw [← h]
      bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ σ := by
      rw [← whisker_exchange]
      bicategory
    _ = σ := by
      rw [adj.left_triangle]
      bicategory

private lemma eq_leftAdjointUniqueHom_of_counit (adj : f ⊣ g) (adj' : f' ⊣ g)
    {σ : f ⟶ f'} (h : g ◁ σ ≫ adj'.counit = adj.counit) :
    σ = leftAdjointUniqueHom adj adj' := by
  dsimp only [leftAdjointUniqueHom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (adj'.unit ▷ f ≫ (f' ≫ g) ◁ σ) ⊗≫ f' ◁ adj'.counit ⊗≫ 𝟙 _ := by
      rw [← h]
      bicategory
    _ = σ ⊗≫ leftZigzag adj'.unit adj'.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = σ := by
      rw [adj'.left_triangle]
      bicategory

private lemma leftAdjointUniqueHom_comp (adj : f ⊣ g) (adj' : f' ⊣ g) :
    leftAdjointUniqueHom adj adj' ≫ leftAdjointUniqueHom adj' adj = 𝟙 f := by
  have hid : 𝟙 f = leftAdjointUniqueHom adj adj :=
    eq_leftAdjointUniqueHom_of_unit adj adj (by simp)
  have hcomp : leftAdjointUniqueHom adj adj' ≫ leftAdjointUniqueHom adj' adj =
      leftAdjointUniqueHom adj adj :=
    eq_leftAdjointUniqueHom_of_unit adj adj <| by
      rw [comp_whiskerRight, ← Category.assoc, leftAdjointUniqueHom_unit,
        leftAdjointUniqueHom_unit]
  exact hcomp.trans hid.symm

/-- Given two adjunctions `adj : f ⊣ g` and `adj' : f' ⊣ g` with the same right adjoint `g` in a
bicategory, `leftAdjointUniqueIso adj adj' : f ≅ f'` is the canonical 2-isomorphism between the
left adjoints constructed from `adj'.unit` and `adj.counit` (with inverse constructed from
`adj.unit` and `adj'.counit`). -/
def leftAdjointUniqueIso (adj : f ⊣ g) (adj' : f' ⊣ g) : f ≅ f' where
  hom := (λ_ f).inv ≫ adj'.unit ▷ f ≫ (α_ f' g f).hom ≫ f' ◁ adj.counit ≫ (ρ_ f').hom
  inv := (λ_ f').inv ≫ adj.unit ▷ f' ≫ (α_ f g f').hom ≫ f ◁ adj'.counit ≫ (ρ_ f).hom
  hom_inv_id := leftAdjointUniqueHom_comp adj adj'
  inv_hom_id := leftAdjointUniqueHom_comp adj' adj

lemma leftAdjointUniqueIso_hom (adj : f ⊣ g) (adj' : f' ⊣ g) :
    (leftAdjointUniqueIso adj adj').hom =
      (λ_ f).inv ≫ adj'.unit ▷ f ≫ (α_ f' g f).hom ≫ f' ◁ adj.counit ≫ (ρ_ f').hom :=
  (rfl)

lemma leftAdjointUniqueIso_inv (adj : f ⊣ g) (adj' : f' ⊣ g) :
    (leftAdjointUniqueIso adj adj').inv =
      (λ_ f').inv ≫ adj.unit ▷ f' ≫ (α_ f g f').hom ≫ f ◁ adj'.counit ≫ (ρ_ f).hom :=
  (rfl)

/-- The canonical 2-isomorphism `leftAdjointUniqueIso adj adj'` intertwines the units `adj.unit`
and `adj'.unit`. -/
@[reassoc (attr := simp)]
theorem leftAdjointUniqueIso_unit (adj : f ⊣ g) (adj' : f' ⊣ g) :
    adj.unit ≫ (leftAdjointUniqueIso adj adj').hom ▷ g = adj'.unit :=
  leftAdjointUniqueHom_unit adj adj'

/-- The canonical 2-isomorphism `leftAdjointUniqueIso adj adj'` intertwines the counits
`adj'.counit` and `adj.counit`. -/
@[reassoc (attr := simp)]
theorem leftAdjointUniqueIso_counit (adj : f ⊣ g) (adj' : f' ⊣ g) :
    g ◁ (leftAdjointUniqueIso adj adj').hom ≫ adj'.counit = adj.counit :=
  leftAdjointUniqueHom_counit adj adj'

@[simp]
lemma leftAdjointUniqueIso_symm (adj : f ⊣ g) (adj' : f' ⊣ g) :
    (leftAdjointUniqueIso adj adj').symm = leftAdjointUniqueIso adj' adj :=
  (rfl)

@[simp]
lemma leftAdjointUniqueIso_self (adj : f ⊣ g) :
    leftAdjointUniqueIso adj adj = Iso.refl f :=
  Iso.ext (eq_leftAdjointUniqueHom_of_unit adj adj (by simp)).symm

/-- Any 2-morphism `σ : f ⟶ f'` satisfying `adj.unit ≫ σ ▷ g = adj'.unit` must equal the canonical
2-isomorphism `(leftAdjointUniqueIso adj adj').hom`. -/
theorem eq_leftAdjointUniqueIso_hom_of_unit (adj : f ⊣ g) (adj' : f' ⊣ g)
    {σ : f ⟶ f'} (h : adj.unit ≫ σ ▷ g = adj'.unit) :
    σ = (leftAdjointUniqueIso adj adj').hom :=
  eq_leftAdjointUniqueHom_of_unit adj adj' h

/-- Any 2-morphism `σ : f ⟶ f'` satisfying `g ◁ σ ≫ adj'.counit = adj.counit` must equal the
canonical 2-isomorphism `(leftAdjointUniqueIso adj adj').hom`. -/
theorem eq_leftAdjointUniqueIso_hom_of_counit (adj : f ⊣ g) (adj' : f' ⊣ g)
    {σ : f ⟶ f'} (h : g ◁ σ ≫ adj'.counit = adj.counit) :
    σ = (leftAdjointUniqueIso adj adj').hom :=
  eq_leftAdjointUniqueHom_of_counit adj adj' h

/-- Uniqueness of left adjoints in a bicategory: if `f` and `f'` are both left adjoint to `g`,
there exists a 2-isomorphism `σ : f ≅ f'` intertwining both the units and the counits. -/
theorem exists_iso_leftAdjoint_of_adjunction (adj : f ⊣ g) (adj' : f' ⊣ g) :
    ∃ σ : f ≅ f',
      adj.unit ≫ σ.hom ▷ g = adj'.unit ∧ g ◁ σ.hom ≫ adj'.counit = adj.counit :=
  ⟨leftAdjointUniqueIso adj adj',
    leftAdjointUniqueIso_unit adj adj',
    leftAdjointUniqueIso_counit adj adj'⟩

end LeftAdjointUnique

/-! ### Adjunctions in the functor bicategory `B ⥤ᵒᵖᴸ C` via pointwise adjunctions -/

section OplaxAdjunction

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵒᵖᴸ C} {σ : F ⟶ G} {ρ : G ⟶ F}

/-- Two modifications `η : 𝟙 F ⟶ σ ≫ ρ` and `ε : ρ ≫ σ ⟶ 𝟙 G` satisfy the modification zig-zag
identities in `B ⥤ᵒᵖᴸ C` if and only if for every object `x : B`, their components `η.as.app x` and
`ε.as.app x` satisfy the zig-zag identities for `σ.app x` and `ρ.app x` in `C`. -/
theorem oplaxAdjunction_iff_pointwise (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G) :
    (leftZigzag η ε = (λ_ σ).hom ≫ (ρ_ σ).inv ∧
      rightZigzag η ε = (ρ_ ρ).hom ≫ (λ_ ρ).inv) ↔
    ∀ x : B,
      leftZigzag (η.as.app x) (ε.as.app x) = (λ_ (σ.app x)).hom ≫ (ρ_ (σ.app x)).inv ∧
        rightZigzag (η.as.app x) (ε.as.app x) = (ρ_ (ρ.app x)).hom ≫ (λ_ (ρ.app x)).inv := by
  constructor
  · rintro ⟨hleft, hright⟩ x
    refine ⟨?_, ?_⟩
    · have hx := congrArg (fun m ↦ m.as.app x) hleft
      dsimp [leftZigzag, bicategoricalComp] at hx ⊢
      exact hx
    · have hx := congrArg (fun m ↦ m.as.app x) hright
      dsimp [rightZigzag, bicategoricalComp] at hx ⊢
      exact hx
  · intro h
    refine ⟨?_, ?_⟩
    · ext x
      have hx := (h x).1
      dsimp [leftZigzag, bicategoricalComp] at hx ⊢
      exact hx
    · ext x
      have hx := (h x).2
      dsimp [rightZigzag, bicategoricalComp] at hx ⊢
      exact hx

/-- Construct an adjunction `σ ⊣ ρ` in the functor bicategory `B ⥤ᵒᵖᴸ C` from modifications
`η : 𝟙 F ⟶ σ ≫ ρ` and `ε : ρ ≫ σ ⟶ 𝟙 G` satisfying the pointwise zig-zag identities at every
object `x : B`. -/
def oplaxAdjunctionMk (σ : F ⟶ G) (ρ : G ⟶ F)
    (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G)
    (hleft : ∀ x : B,
      leftZigzag (η.as.app x) (ε.as.app x) = (λ_ (σ.app x)).hom ≫ (ρ_ (σ.app x)).inv := by
        cat_disch)
    (hright : ∀ x : B,
      rightZigzag (η.as.app x) (ε.as.app x) = (ρ_ (ρ.app x)).hom ≫ (λ_ (ρ.app x)).inv := by
        cat_disch) :
    σ ⊣ ρ where
  unit := η
  counit := ε
  left_triangle := ((oplaxAdjunction_iff_pointwise η ε).mpr fun x ↦ ⟨hleft x, hright x⟩).1
  right_triangle := ((oplaxAdjunction_iff_pointwise η ε).mpr fun x ↦ ⟨hleft x, hright x⟩).2

@[simp]
lemma oplaxAdjunctionMk_unit (σ : F ⟶ G) (ρ : G ⟶ F)
    (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G)
    (hleft : ∀ x : B,
      leftZigzag (η.as.app x) (ε.as.app x) = (λ_ (σ.app x)).hom ≫ (ρ_ (σ.app x)).inv)
    (hright : ∀ x : B,
      rightZigzag (η.as.app x) (ε.as.app x) = (ρ_ (ρ.app x)).hom ≫ (λ_ (ρ.app x)).inv) :
    (oplaxAdjunctionMk σ ρ η ε hleft hright).unit = η :=
  (rfl)

@[simp]
lemma oplaxAdjunctionMk_counit (σ : F ⟶ G) (ρ : G ⟶ F)
    (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G)
    (hleft : ∀ x : B,
      leftZigzag (η.as.app x) (ε.as.app x) = (λ_ (σ.app x)).hom ≫ (ρ_ (σ.app x)).inv)
    (hright : ∀ x : B,
      rightZigzag (η.as.app x) (ε.as.app x) = (ρ_ (ρ.app x)).hom ≫ (λ_ (ρ.app x)).inv) :
    (oplaxAdjunctionMk σ ρ η ε hleft hright).counit = ε :=
  (rfl)

/-- Evaluate an adjunction `adj : σ ⊣ ρ` in `B ⥤ᵒᵖᴸ C` at an object `x : B` to obtain a
bicategorical adjunction `σ.app x ⊣ ρ.app x` in `C`. -/
def oplaxAdjunctionEval (adj : σ ⊣ ρ) (x : B) : σ.app x ⊣ ρ.app x where
  unit := adj.unit.as.app x
  counit := adj.counit.as.app x
  left_triangle := ((oplaxAdjunction_iff_pointwise adj.unit adj.counit).mp
    ⟨adj.left_triangle, adj.right_triangle⟩ x).1
  right_triangle := ((oplaxAdjunction_iff_pointwise adj.unit adj.counit).mp
    ⟨adj.left_triangle, adj.right_triangle⟩ x).2

@[simp]
lemma oplaxAdjunctionEval_unit (adj : σ ⊣ ρ) (x : B) :
    (oplaxAdjunctionEval adj x).unit = adj.unit.as.app x :=
  (rfl)

@[simp]
lemma oplaxAdjunctionEval_counit (adj : σ ⊣ ρ) (x : B) :
    (oplaxAdjunctionEval adj x).counit = adj.counit.as.app x :=
  (rfl)

end OplaxAdjunction

section OplaxAdjunctionCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵒᵖᴸ Cat.{v₂, u₂}}
  {σ : F ⟶ G} {ρ : G ⟶ F}

/-- Construct an adjunction `σ ⊣ ρ` in `B ⥤ᵒᵖᴸ Cat` from modifications `η : 𝟙 F ⟶ σ ≫ ρ` and
`ε : ρ ≫ σ ⟶ 𝟙 G` whose components satisfy the ordinary functorial triangle identities on objects
of `F.obj x` and `G.obj x` for every `x : B`. -/
def oplaxAdjunctionToCatMk (σ : F ⟶ G) (ρ : G ⟶ F)
    (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G)
    (hleft : ∀ (x : B) (u : F.obj x),
      (σ.app x).toFunctor.map ((η.as.app x).toNatTrans.app u) ≫
        (ε.as.app x).toNatTrans.app ((σ.app x).toFunctor.obj u) =
      𝟙 ((σ.app x).toFunctor.obj u) := by cat_disch)
    (hright : ∀ (x : B) (v : G.obj x),
      (η.as.app x).toNatTrans.app ((ρ.app x).toFunctor.obj v) ≫
        (ρ.app x).toFunctor.map ((ε.as.app x).toNatTrans.app v) =
      𝟙 ((ρ.app x).toFunctor.obj v) := by cat_disch) :
    σ ⊣ ρ :=
  oplaxAdjunctionMk σ ρ η ε
    (fun x ↦ by
      let ηx : 𝟙 (F.obj x) ⟶ σ.app x ≫ ρ.app x := η.as.app x
      let εx : ρ.app x ≫ σ.app x ⟶ 𝟙 (G.obj x) := ε.as.app x
      change leftZigzag ηx εx = (λ_ (σ.app x)).hom ≫ (ρ_ (σ.app x)).inv
      ext u
      have h : (leftZigzag ηx εx).toNatTrans.app u =
          (σ.app x).toFunctor.map (ηx.toNatTrans.app u) ≫
            εx.toNatTrans.app ((σ.app x).toFunctor.obj u) := by
        simp [leftZigzag, bicategoricalComp]
      have hr : ((λ_ (σ.app x)).hom ≫ (ρ_ (σ.app x)).inv).toNatTrans.app u =
          𝟙 ((σ.app x).toFunctor.obj u) := by
        simp
      exact (h.trans (hleft x u)).trans hr.symm)
    (fun x ↦ by
      let ηx : 𝟙 (F.obj x) ⟶ σ.app x ≫ ρ.app x := η.as.app x
      let εx : ρ.app x ≫ σ.app x ⟶ 𝟙 (G.obj x) := ε.as.app x
      change rightZigzag ηx εx = (ρ_ (ρ.app x)).hom ≫ (λ_ (ρ.app x)).inv
      ext v
      have h : (rightZigzag ηx εx).toNatTrans.app v =
          ηx.toNatTrans.app ((ρ.app x).toFunctor.obj v) ≫
            (ρ.app x).toFunctor.map (εx.toNatTrans.app v) := by
        simp [rightZigzag, bicategoricalComp]
      have hr : ((ρ_ (ρ.app x)).hom ≫ (λ_ (ρ.app x)).inv).toNatTrans.app v =
          𝟙 ((ρ.app x).toFunctor.obj v) := by
        simp
      exact (h.trans (hright x v)).trans hr.symm)

@[simp]
lemma oplaxAdjunctionToCatMk_unit (σ : F ⟶ G) (ρ : G ⟶ F)
    (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G)
    (hleft : ∀ (x : B) (u : F.obj x),
      (σ.app x).toFunctor.map ((η.as.app x).toNatTrans.app u) ≫
        (ε.as.app x).toNatTrans.app ((σ.app x).toFunctor.obj u) =
      𝟙 ((σ.app x).toFunctor.obj u))
    (hright : ∀ (x : B) (v : G.obj x),
      (η.as.app x).toNatTrans.app ((ρ.app x).toFunctor.obj v) ≫
        (ρ.app x).toFunctor.map ((ε.as.app x).toNatTrans.app v) =
      𝟙 ((ρ.app x).toFunctor.obj v)) :
    (oplaxAdjunctionToCatMk σ ρ η ε hleft hright).unit = η :=
  (rfl)

@[simp]
lemma oplaxAdjunctionToCatMk_counit (σ : F ⟶ G) (ρ : G ⟶ F)
    (η : 𝟙 F ⟶ σ ≫ ρ) (ε : ρ ≫ σ ⟶ 𝟙 G)
    (hleft : ∀ (x : B) (u : F.obj x),
      (σ.app x).toFunctor.map ((η.as.app x).toNatTrans.app u) ≫
        (ε.as.app x).toNatTrans.app ((σ.app x).toFunctor.obj u) =
      𝟙 ((σ.app x).toFunctor.obj u))
    (hright : ∀ (x : B) (v : G.obj x),
      (η.as.app x).toNatTrans.app ((ρ.app x).toFunctor.obj v) ≫
        (ρ.app x).toFunctor.map ((ε.as.app x).toNatTrans.app v) =
      𝟙 ((ρ.app x).toFunctor.obj v)) :
    (oplaxAdjunctionToCatMk σ ρ η ε hleft hright).counit = ε :=
  (rfl)

/-- Evaluate an adjunction `adj : σ ⊣ ρ` in `B ⥤ᵒᵖᴸ Cat` at an object `x : B` to obtain an
ordinary categorical adjunction `(σ.app x).toFunctor ⊣ (ρ.app x).toFunctor`. -/
def oplaxAdjunctionEvalCat (adj : σ ⊣ ρ) (x : B) :
    (σ.app x).toFunctor ⊣ (ρ.app x).toFunctor :=
  Adjunction.ofCat (oplaxAdjunctionEval adj x)

lemma oplaxAdjunctionEvalCat_def (adj : σ ⊣ ρ) (x : B) :
    oplaxAdjunctionEvalCat adj x = Adjunction.ofCat (oplaxAdjunctionEval adj x) :=
  (rfl)

@[simp]
lemma oplaxAdjunctionEvalCat_unit (adj : σ ⊣ ρ) (x : B) :
    (oplaxAdjunctionEvalCat adj x).unit = (adj.unit.as.app x).toNatTrans :=
  (rfl)

@[simp]
lemma oplaxAdjunctionEvalCat_counit (adj : σ ⊣ ρ) (x : B) :
    (oplaxAdjunctionEvalCat adj x).counit = (adj.counit.as.app x).toNatTrans :=
  (rfl)

end OplaxAdjunctionCat

end Papers.arxiv_1609_08975
