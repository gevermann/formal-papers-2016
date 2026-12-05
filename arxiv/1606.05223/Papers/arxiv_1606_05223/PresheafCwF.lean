module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Birkedal, Aleš Bizjak, Ranald
   Clouston, Hans Bugge Grathwohl, Bas Spitters, Andrea Vezzosi, "Guarded Cubical Type Theory:
   Path Equality for Guarded Recursion", arXiv:1606.05223, https://arxiv.org/abs/1606.05223.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Elements
public import Papers.arxiv_1606_05223.Faces

/-!
# Presheaf Category with Families and Internal Language of `Bᵒᵖ ⥤ Type w`

This module formalizes the presheaf category with families (CwF) and internal dependent type
theory of a presheaf topos `Bᵒᵖ ⥤ Type w` equipped with an internal De Morgan algebra `I`,
following Section 3.1 of Birkedal et al., *Guarded Cubical Type Theory: Path Equality for
Guarded Recursion* (`arXiv:1606.05223`, lines 781–845).

## Main definitions

- `PshCtx`, `PshTy`, `PshTm`: contexts (`Bᵒᵖ ⥤ Type w`), types-in-context (`Γ.Elements ⥤ Type w'`),
  and dependent terms (sections of `A : Γ.Elements ⥤ Type w'`).
- `substTy`, `substTm`, `extCtx`, `projCtx`, `var0`, `extSubst`: strict CwF operations.
- `sigmaTy`, `piTy`, `constTy`, `natTy`, `idTy`: standard dependent type formers in the
  internal language.
- `intervalTy`, `faceTy`, `isTrueTy` (`[φ]`), `partialTy` (`A^φ`), `extSubTy` (`A[φ ↦ u]`),
  `pathTy`, `sysTwoPartial`, and `emptyPartial`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

universe u v w w₁ w₂

/-! ### Functoriality and Element Helpers -/

section Helpers

/-- Point-level identity law for a functor into `Type w`. -/
theorem map_id_apply {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {X : C} (x : F.obj X) :
    F.map (𝟙 X) x = x := by
  rw [F.map_id]
  rfl

/-- Point-level composition law for a functor into `Type w`. -/
theorem map_comp_apply {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]
  rfl

/-- Convert an `eqToHom`-transported equality in `F.obj` into `HEq`. -/
theorem heq_of_map_eqToHom {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    {X Y : C} (h : X = Y) {x : F.obj X} {y : F.obj Y}
    (heq : F.map (eqToHom h) x = y) : HEq x y := by
  subst h
  rw [eqToHom_refl, map_id_apply] at heq
  exact heq_of_eq heq

/-- Point-level `eqToHom` cancellation. -/
theorem map_eqToHom_eq_of_heq {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    {X Y : C} (h : X = Y) {x : F.obj X} {y : F.obj Y} (heq : HEq x y) :
    F.map (eqToHom h) x = y := by
  subst h
  rw [eqToHom_refl, map_id_apply]
  exact eq_of_heq heq

end Helpers

/-! ### Core Presheaf CwF Structure -/

section Core

variable {B : Type u} [Category.{v} B]

/-- A context in the presheaf CwF on `B` is a presheaf `Γ : Bᵒᵖ ⥤ Type w`. -/
abbrev PshCtx (B : Type u) [Category.{v} B] := Bᵒᵖ ⥤ Type w

/-- A type in context `Γ` is a presheaf on the category of elements `Γ.Elements`. -/
abbrev PshTy (Γ : PshCtx.{u, v, w} B) := Γ.Elements ⥤ Type w₁

/-- Construct an object of `Γ.Elements` from `X : Bᵒᵖ` and `ρ : Γ.obj X`. -/
abbrev elMk {Γ : PshCtx.{u, v, w} B} (X : Bᵒᵖ) (ρ : Γ.obj X) : Γ.Elements :=
  { obj := X, val := ρ }

/-- Construct a morphism in `Γ.Elements`. -/
abbrev elHom {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements}
    (f : e₁.obj ⟶ e₂.obj) (hf : Γ.map f e₁.val = e₂.val) : e₁ ⟶ e₂ :=
  { hom := f, map_val := hf }

/-- Extensionality for `Γ.Elements` over the same base object `X`. -/
theorem el_ext_rfl {Γ : PshCtx.{u, v, w} B} {X : Bᵒᵖ} {ρ₁ ρ₂ : Γ.obj X} (h : ρ₁ = ρ₂) :
    (elMk X ρ₁ : Γ.Elements) = elMk X ρ₂ :=
  Functor.Elements.ext _ _ rfl (by rw [eqToHom_refl, map_id_apply, h])

/-- The underlying morphism of `eqToHom` in `F.Elements` is `eqToHom` on base objects. -/
@[simp]
theorem el_eqToHom_hom {C : Type u} [Category.{v} C] {F : C ⥤ Type w}
    {e₁ e₂ : F.Elements} (h : e₁ = e₂) :
    (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h
  rfl

/-- Two morphisms in `Γ.Elements` with equal `.hom` act identically on any type `A : PshTy Γ`. -/
theorem map_eq_of_hom_eq {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ)
    {e₁ e₂ : Γ.Elements} {m₁ m₂ : e₁ ⟶ e₂} (h : m₁.hom = m₂.hom) (x : A.obj e₁) :
    A.map m₁ x = A.map m₂ x := by
  have hm : m₁ = m₂ := Functor.Elements.Hom.ext h
  rw [hm]

/-- A term `Γ ⊢ t : A` is a natural section of `A : Γ.Elements ⥤ Type w₁`. -/
@[ext]
structure PshTm (Γ : PshCtx.{u, v, w} B) (A : PshTy.{u, v, w, w₁} Γ) where
  /-- Evaluation of the term at an element `e : Γ.Elements`. -/
  eval : ∀ e : Γ.Elements, A.obj e
  /-- Naturality of evaluation under morphisms in `Γ.Elements`. -/
  naturality : ∀ {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂), A.map f (eval e₁) = eval e₂

/-- Restrict an element `e : Γ.Elements` along a morphism `f : e.obj ⟶ Y` in `Bᵒᵖ`. -/
abbrev elemRestrict {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    Γ.Elements :=
  elMk Y (Γ.map f e.val)

/-- Canonical morphism `e ⟶ elemRestrict e f` in `Γ.Elements`. -/
@[expose]
def homRestrict {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    e ⟶ elemRestrict e f :=
  elHom f rfl

/-- Canonical morphism `elemRestrict e f ⟶ elemRestrict e (f ≫ g)` in `Γ.Elements`. -/
@[expose]
def homRestrictComp {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) {Y Z : Bᵒᵖ}
    (f : e.obj ⟶ Y) (g : Y ⟶ Z) : elemRestrict e f ⟶ elemRestrict e (f ≫ g) :=
  elHom g (map_comp_apply Γ f g e.val).symm

/-- Canonical morphism `elemRestrict e₁ (h.hom ≫ f) ⟶ elemRestrict e₂ f` for `h : e₁ ⟶ e₂`. -/
@[expose]
def homRestrictShift {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) :
    elemRestrict e₁ (h.hom ≫ f) ⟶ elemRestrict e₂ f :=
  elHom (𝟙 Y) (by
    change Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val) = Γ.map f e₂.val
    rw [map_id_apply, map_comp_apply, h.map_val])

/-- Inverse morphism `elemRestrict e₂ f ⟶ elemRestrict e₁ (h.hom ≫ f)`. -/
@[expose]
def homRestrictShiftInv {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) :
    elemRestrict e₂ f ⟶ elemRestrict e₁ (h.hom ≫ f) :=
  elHom (𝟙 Y) (by
    change Γ.map (𝟙 Y) (Γ.map f e₂.val) = Γ.map (h.hom ≫ f) e₁.val
    rw [map_id_apply, map_comp_apply, h.map_val])

theorem homRestrict_hom {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    (homRestrict e f).hom = f := rfl

theorem homRestrictComp_hom {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) {Y Z : Bᵒᵖ}
    (f : e.obj ⟶ Y) (g : Y ⟶ Z) : (homRestrictComp e f g).hom = g := rfl

theorem homRestrictShift_hom {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) : (homRestrictShift h f).hom = 𝟙 Y := rfl

theorem homRestrictShiftInv_hom {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) : (homRestrictShiftInv h f).hom = 𝟙 Y := rfl

@[simp]
theorem homRestrictShift_inv_comp {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) :
    homRestrictShift h f ≫ homRestrictShiftInv h f = 𝟙 _ :=
  Functor.Elements.Hom.ext (by simp [homRestrictShift, homRestrictShiftInv])

@[simp]
theorem homRestrictShiftInv_comp {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) :
    homRestrictShiftInv h f ≫ homRestrictShift h f = 𝟙 _ :=
  Functor.Elements.Hom.ext (by simp [homRestrictShift, homRestrictShiftInv])

theorem homRestrict_id_eq {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) :
    elemRestrict e (𝟙 e.obj) = e :=
  el_ext_rfl (map_id_apply Γ e.val)

/-- Substitution of a type along a context morphism `σ : Δ ⟶ Γ`. -/
abbrev substTy {Δ Γ : PshCtx.{u, v, w} B} (σ : Δ ⟶ Γ) (A : PshTy.{u, v, w, w₁} Γ) :
    PshTy.{u, v, w, w₁} Δ :=
  σ.mapElements ⋙ A

@[simp]
theorem substTy_id {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ) :
    substTy (𝟙 Γ) A = A := rfl

@[simp]
theorem substTy_comp {Θ Δ Γ : PshCtx.{u, v, w} B} (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
    (A : PshTy.{u, v, w, w₁} Γ) :
    substTy (τ ≫ σ) A = substTy τ (substTy σ A) := rfl

theorem substTy_map_eq {Δ Γ : PshCtx.{u, v, w} B} (σ : Δ ⟶ Γ) (A : PshTy.{u, v, w, w₁} Γ)
    {e₁ e₂ : Δ.Elements} (f : e₁ ⟶ e₂) :
    (substTy σ A).map f = A.map (σ.mapElements.map f) := rfl

/-- Substitution of a term along a context morphism `σ : Δ ⟶ Γ`. -/
@[expose]
def substTm {Δ Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (σ : Δ ⟶ Γ) (t : PshTm Γ A) : PshTm Δ (substTy σ A) where
  eval e := t.eval (σ.mapElements.obj e)
  naturality f := t.naturality (σ.mapElements.map f)

theorem substTm_eval {Δ Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (σ : Δ ⟶ Γ) (t : PshTm Γ A) (e : Δ.Elements) :
    (substTm σ t).eval e = t.eval (σ.mapElements.obj e) := rfl

@[simp]
theorem substTm_id {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (t : PshTm Γ A) :
    substTm (𝟙 Γ) t = t := rfl

@[simp]
theorem substTm_comp {Θ Δ Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (t : PshTm Γ A) :
    substTm (τ ≫ σ) t = substTm τ (substTm σ t) := rfl

/-- The empty (terminal) context `1 : Bᵒᵖ ⥤ Type w`. -/
@[expose]
def emptyCtx (B : Type u) [Category.{v} B] : PshCtx.{u, v, w} B :=
  (Functor.const Bᵒᵖ).obj PUnit

/-- Unique morphism into the empty context. -/
@[expose]
def toEmptyCtx (Γ : PshCtx.{u, v, w} B) : Γ ⟶ emptyCtx.{u, v, w} B where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit
  naturality _ _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- Context extension `Γ ▷ A : Bᵒᵖ ⥤ Type (max w w₁)`. -/
@[expose]
def extCtx (Γ : PshCtx.{u, v, w} B) (A : PshTy.{u, v, w, w₁} Γ) :
    PshCtx.{u, v, max w w₁} B where
  obj X := Σ ρ : Γ.obj X, A.obj (elMk X ρ)
  map {X Y} f := TypeCat.ofHom fun p ↦
    (Sigma.mk (Γ.map f p.1)
      (A.map (elHom (e₁ := elMk X p.1) (e₂ := elMk Y (Γ.map f p.1)) f rfl) p.2) :
      Σ ρ : Γ.obj Y, A.obj (elMk Y ρ))
  map_id X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨ρ, a⟩ ↦ by
    have h1 : Γ.map (𝟙 X) ρ = ρ := map_id_apply Γ ρ
    refine Sigma.ext h1 ?_
    have heq : (elMk X (Γ.map (𝟙 X) ρ) : Γ.Elements) = elMk X ρ := el_ext_rfl h1
    refine heq_of_map_eqToHom A heq ?_
    have hstep :
        A.map (eqToHom heq)
          (A.map (elHom (e₁ := elMk X ρ) (e₂ := elMk X (Γ.map (𝟙 X) ρ)) (𝟙 X) rfl) a) = a := by
      rw [← map_comp_apply A]
      have hhom : (elHom (e₁ := elMk X ρ) (e₂ := elMk X (Γ.map (𝟙 X) ρ)) (𝟙 X) rfl) ≫
          eqToHom heq = 𝟙 _ := Functor.Elements.Hom.ext (by simp)
      rw [hhom, map_id_apply]
    exact hstep
  map_comp {X Y Z} f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨ρ, a⟩ ↦ by
    have h1 : Γ.map (f ≫ g) ρ = Γ.map g (Γ.map f ρ) := map_comp_apply Γ f g ρ
    refine Sigma.ext h1 ?_
    have heq : (elMk Z (Γ.map (f ≫ g) ρ) : Γ.Elements) = elMk Z (Γ.map g (Γ.map f ρ)) :=
      el_ext_rfl h1
    refine heq_of_map_eqToHom A heq ?_
    have hstep :
        A.map (eqToHom heq)
          (A.map (elHom (e₁ := elMk X ρ) (e₂ := elMk Z (Γ.map (f ≫ g) ρ)) (f ≫ g) rfl) a) =
        A.map (elHom (e₁ := elMk Y (Γ.map f ρ)) (e₂ := elMk Z (Γ.map g (Γ.map f ρ))) g rfl)
          (A.map (elHom (e₁ := elMk X ρ) (e₂ := elMk Y (Γ.map f ρ)) f rfl) a) := by
      rw [← map_comp_apply A, ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp) a
    exact hstep

/-- Construct an element of `(extCtx Γ A).obj X` with explicit family annotation. -/
abbrev extPair {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ) {X : Bᵒᵖ}
    (ρ : Γ.obj X) (a : A.obj (elMk X ρ)) : Σ ρ' : Γ.obj X, A.obj (elMk X ρ') :=
  Sigma.mk ρ a

/-- Construct an object of `(extCtx Γ A).Elements`. -/
abbrev extEl {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (X : Bᵒᵖ) (ρ : Γ.obj X) (a : A.obj (elMk X ρ)) : (extCtx Γ A).Elements :=
  elMk X (extPair A ρ a)

/-- Projection `p : (Γ ▷ A) ⟶ Γ` when `A` lives in universe `w₁ ≤ max w w₁`. -/
@[expose]
def projCtx (Γ : PshCtx.{u, v, max w w₁} B) (A : PshTy.{u, v, max w w₁, w₁} Γ) :
    extCtx Γ A ⟶ Γ where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- The last variable `q : Tm (Γ ▷ A) (A[p])`. -/
@[expose]
def var0 (Γ : PshCtx.{u, v, max w w₁} B) (A : PshTy.{u, v, max w w₁, w₁} Γ) :
    PshTm (extCtx Γ A) (substTy (projCtx Γ A) A) where
  eval e := e.val.2
  naturality {e₁ e₂} f := by
    have hmap : (extCtx Γ A).map f.hom e₁.val = e₂.val := f.map_val
    cases e₁ with | mk p₁ =>
    cases e₂ with | mk p₂ =>
    cases p₁ with | mk ρ₁ a₁ =>
    cases p₂ with | mk ρ₂ a₂ =>
    dsimp [extCtx] at hmap
    have hfst : Γ.map f.hom ρ₁ = ρ₂ := congrArg Sigma.fst hmap
    have hsnd := (Sigma.mk.inj_iff.mp hmap).2
    have heq : (elMk _ (Γ.map f.hom ρ₁) : Γ.Elements) = elMk _ ρ₂ := el_ext_rfl hfst
    have hhom :
        ((elHom f.hom rfl : elMk _ ρ₁ ⟶ elMk _ (Γ.map f.hom ρ₁)) ≫ eqToHom heq :
          elMk _ ρ₁ ⟶ elMk _ ρ₂) =
        (elHom f.hom hfst : elMk _ ρ₁ ⟶ elMk _ ρ₂) :=
      Functor.Elements.Hom.ext (by simp)
    change A.map (elHom f.hom hfst : elMk _ ρ₁ ⟶ elMk _ ρ₂) a₁ = a₂
    rw [← hhom, map_comp_apply]
    exact map_eqToHom_eq_of_heq A heq hsnd

/-- Substitution extension `⟨σ, t⟩ : Δ ⟶ (Γ ▷ A)`. -/
@[expose]
def extSubst {Δ Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    (σ : Δ ⟶ Γ) (t : PshTm Δ (substTy σ A)) : Δ ⟶ extCtx Γ A where
  app X := TypeCat.ofHom fun δ ↦ extPair A (σ.app X δ) (t.eval (elMk X δ))
  naturality X Y f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun δ ↦ by
    have hnat : Γ.map f (σ.app X δ) = σ.app Y (Δ.map f δ) :=
      (NatTrans.naturality_apply σ f δ).symm
    have htm := t.naturality (elHom f rfl : elMk X δ ⟶ elMk Y (Δ.map f δ))
    change extPair A (σ.app Y (Δ.map f δ)) (t.eval (elMk Y (Δ.map f δ))) =
      extPair A (Γ.map f (σ.app X δ))
        (A.map (elHom f rfl : elMk X (σ.app X δ) ⟶ elMk Y (Γ.map f (σ.app X δ)))
          (t.eval (elMk X δ)))
    refine Sigma.ext hnat.symm ?_
    have heq : (elMk Y (σ.app Y (Δ.map f δ)) : Γ.Elements) = elMk Y (Γ.map f (σ.app X δ)) :=
      el_ext_rfl hnat.symm
    refine heq_of_map_eqToHom A heq ?_
    dsimp only [extPair]
    rw [← htm]
    have hstep :
        A.map (eqToHom heq)
          (A.map (σ.mapElements.map (elHom (e₁ := elMk X δ) (e₂ := elMk Y (Δ.map f δ)) f rfl))
            (t.eval (elMk X δ))) =
        A.map (elHom (e₁ := elMk X (σ.app X δ)) (e₂ := elMk Y (Γ.map f (σ.app X δ))) f rfl)
          (t.eval (elMk X δ)) := by
      rw [← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp) _
    exact hstep

@[simp]
theorem extSubst_proj {Δ Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    (σ : Δ ⟶ Γ) (t : PshTm Δ (substTy σ A)) :
    extSubst σ t ≫ projCtx Γ A = σ :=
  NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

@[simp]
theorem substTm_extSubst_var0 {Δ Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    (σ : Δ ⟶ Γ) (t : PshTm Δ (substTy σ A)) :
    substTm (extSubst σ t) (var0 Γ A) = t := rfl

theorem comp_extSubst {Θ Δ Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (t : PshTm Δ (substTy σ A)) :
    τ ≫ extSubst σ t = extSubst (τ ≫ σ) (substTm τ t) :=
  NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

theorem extSubst_eta {Δ Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    (σ : Δ ⟶ extCtx Γ A) :
    extSubst (σ ≫ projCtx Γ A) (substTm σ (var0 Γ A)) = σ :=
  NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- Lift a substitution `σ : Δ ⟶ Γ` across a type `A : PshTy Γ`. -/
@[expose]
def liftSubst {Δ Γ : PshCtx.{u, v, max w w₁} B} (σ : Δ ⟶ Γ) (A : PshTy.{u, v, max w w₁, w₁} Γ) :
    extCtx Δ (substTy σ A) ⟶ extCtx Γ A :=
  extSubst (projCtx Δ (substTy σ A) ≫ σ) (var0 Δ (substTy σ A))

@[simp]
theorem liftSubst_proj {Δ Γ : PshCtx.{u, v, max w w₁} B} (σ : Δ ⟶ Γ)
    (A : PshTy.{u, v, max w w₁, w₁} Γ) :
    liftSubst σ A ≫ projCtx Γ A = projCtx Δ (substTy σ A) ≫ σ :=
  extSubst_proj _ _

/-- Lift a type along `ULift` from `Type w₁` to `Type (max w₁ w₂)`. -/
@[expose]
def liftTy {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ) :
    PshTy.{u, v, w, max w₁ w₂} Γ :=
  A ⋙ uliftFunctor.{w₂, w₁}

end Core

/-! ### Standard Type Formers: `Σ`, `Π`, Constant / `Nat`, and Extensional `Id` -/

section StandardFormers

variable {B : Type u} [Category.{v} B]

/-- Lift a morphism `f : e₁ ⟶ e₂` in `Γ.Elements` and an element `a : A(e₁)` to a morphism in
`(extCtx Γ A).Elements`. -/
@[expose]
def extMapHom {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (a : A.obj e₁) :
    extEl e₁.obj e₁.val a ⟶ extEl e₂.obj e₂.val (A.map f a) :=
  elHom f.hom (by
    change extPair A (Γ.map f.hom e₁.val)
        (A.map (elHom f.hom rfl : e₁ ⟶ elMk e₂.obj (Γ.map f.hom e₁.val)) a) =
      extPair A e₂.val (A.map f a)
    refine Sigma.ext f.map_val ?_
    have heq : (elMk e₂.obj (Γ.map f.hom e₁.val) : Γ.Elements) = e₂ := el_ext_rfl f.map_val
    refine heq_of_map_eqToHom A heq ?_
    rw [← map_comp_apply A]
    exact map_eq_of_hom_eq A (by simp) a)

theorem extMapHom_hom {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (a : A.obj e₁) : (extMapHom f a).hom = f.hom := rfl

/-- Dependent pair type `Σ(x : A). B` in the presheaf CwF. -/
@[expose]
def sigmaTy {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ)
    (Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)) :
    PshTy.{u, v, w, max w₁ w₂} Γ where
  obj e := Σ a : A.obj e, Bty.obj (extEl e.obj e.val a)
  map {e₁ e₂} f := TypeCat.ofHom fun p ↦
    (Sigma.mk (A.map f p.1) (Bty.map (extMapHom f p.1) p.2) :
      Σ a : A.obj e₂, Bty.obj (extEl e₂.obj e₂.val a))
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, b⟩ ↦ by
    have ha : A.map (𝟙 e) a = a := map_id_apply A a
    refine Sigma.ext ha ?_
    have heq : extEl e.obj e.val (A.map (𝟙 e) a) = extEl e.obj e.val a :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq ha))
    refine heq_of_map_eqToHom Bty heq ?_
    have hstep : Bty.map (eqToHom heq) (Bty.map (extMapHom (𝟙 e) a) b) = b := by
      rw [← map_comp_apply Bty]
      have hhom : extMapHom (𝟙 e) a ≫ eqToHom heq = 𝟙 _ :=
        Functor.Elements.Hom.ext (by simp [extMapHom])
      rw [hhom, map_id_apply]
    exact hstep
  map_comp {e₁ e₂ e₃} f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, b⟩ ↦ by
    have ha : A.map (f ≫ g) a = A.map g (A.map f a) := map_comp_apply A f g a
    refine Sigma.ext ha ?_
    have heq : extEl e₃.obj e₃.val (A.map (f ≫ g) a) =
        extEl e₃.obj e₃.val (A.map g (A.map f a)) :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq ha))
    refine heq_of_map_eqToHom Bty heq ?_
    have hstep : Bty.map (eqToHom heq) (Bty.map (extMapHom (f ≫ g) a) b) =
        Bty.map (extMapHom g (A.map f a)) (Bty.map (extMapHom f a) b) := by
      rw [← map_comp_apply Bty, ← map_comp_apply Bty]
      exact map_eq_of_hom_eq Bty (by simp [extMapHom]) b
    exact hstep

/-- Construct an element of `(sigmaTy A Bty).obj e` with explicit family annotation. -/
abbrev sigmaPair {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ)
    (Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)) {e : Γ.Elements}
    (a : A.obj e) (b : Bty.obj (extEl e.obj e.val a)) :
    Σ a' : A.obj e, Bty.obj (extEl e.obj e.val a') :=
  Sigma.mk a b

/-- First projection of a `Σ`-term. -/
@[expose]
def fstTm {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (p : PshTm Γ (sigmaTy A Bty)) : PshTm Γ A where
  eval e := (p.eval e).1
  naturality f := congrArg Sigma.fst (p.naturality f)

/-- Pairing of terms into `Σ(x : A). B`. -/
@[expose]
def pairTm {Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (a : PshTm Γ A) (b : PshTm Γ (substTy (extSubst (𝟙 Γ) a) Bty)) :
    PshTm Γ (sigmaTy A Bty) where
  eval e := sigmaPair A Bty (a.eval e) (b.eval e)
  naturality {e₁ e₂} f := by
    change sigmaPair A Bty (A.map f (a.eval e₁)) (Bty.map (extMapHom f (a.eval e₁)) (b.eval e₁)) =
      sigmaPair A Bty (a.eval e₂) (b.eval e₂)
    refine Sigma.ext (a.naturality f) ?_
    have heq : extEl e₂.obj e₂.val (A.map f (a.eval e₁)) = extEl e₂.obj e₂.val (a.eval e₂) :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq (a.naturality f)))
    refine heq_of_map_eqToHom Bty heq ?_
    dsimp only [sigmaPair]
    let b₁ : Bty.obj (extEl e₁.obj e₁.val (a.eval e₁)) := b.eval e₁
    let b₂ : Bty.obj (extEl e₂.obj e₂.val (a.eval e₂)) := b.eval e₂
    let mSub : extEl e₁.obj e₁.val (a.eval e₁) ⟶ extEl e₂.obj e₂.val (a.eval e₂) :=
      (extSubst (𝟙 Γ) a).mapElements.map f
    change Bty.map (eqToHom heq) (Bty.map (extMapHom f (a.eval e₁)) b₁) = b₂
    rw [← map_comp_apply Bty]
    have hhom : extMapHom f (a.eval e₁) ≫ eqToHom heq = mSub :=
      Functor.Elements.Hom.ext (by simp [mSub, extMapHom])
    rw [hhom]
    exact b.naturality f

/-- Second projection of a `Σ`-term. -/
@[expose]
def sndTm {Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (p : PshTm Γ (sigmaTy A Bty)) :
    PshTm Γ (substTy (extSubst (𝟙 Γ) (fstTm p)) Bty) where
  eval e := (p.eval e).2
  naturality {e₁ e₂} f := by
    let p₁ : Σ a : A.obj e₁, Bty.obj (extEl e₁.obj e₁.val a) := p.eval e₁
    let p₂ : Σ a : A.obj e₂, Bty.obj (extEl e₂.obj e₂.val a) := p.eval e₂
    have hp : sigmaPair A Bty (A.map f p₁.1) (Bty.map (extMapHom f p₁.1) p₁.2) = p₂ :=
      p.naturality f
    have hfst : A.map f p₁.1 = p₂.1 := congrArg Sigma.fst hp
    have hsnd : HEq (Bty.map (extMapHom f p₁.1) p₁.2) p₂.2 := (Sigma.mk.inj_iff.mp hp).2
    have heq : extEl e₂.obj e₂.val (A.map f p₁.1) = extEl e₂.obj e₂.val p₂.1 :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq hfst))
    let mSub : extEl e₁.obj e₁.val p₁.1 ⟶ extEl e₂.obj e₂.val p₂.1 :=
      (extSubst (𝟙 Γ) (fstTm p)).mapElements.map f
    have hhom : extMapHom f p₁.1 ≫ eqToHom heq = mSub :=
      Functor.Elements.Hom.ext (by simp [mSub, extMapHom])
    change Bty.map mSub p₁.2 = p₂.2
    rw [← hhom, map_comp_apply Bty]
    exact map_eqToHom_eq_of_heq Bty heq hsnd

/-- Helper morphism in `(extCtx Γ A).Elements` accompanying restriction along `f` then `g`. -/
@[expose]
def extHomRestrictComp {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (e : Γ.Elements) {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (a : A.obj (elemRestrict e f)) :
    extEl Y (Γ.map f e.val) a ⟶
      extEl Z (Γ.map (f ≫ g) e.val) (A.map (homRestrictComp e f g) a) :=
  extMapHom (homRestrictComp e f g) a

theorem extHomRestrictComp_hom {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (e : Γ.Elements) {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (a : A.obj (elemRestrict e f)) : (extHomRestrictComp e f g a).hom = g := rfl

/-- Element of the dependent function space `Π(x : A). B` at stage `e : Γ.Elements`, indexed
purely by morphisms out of `e.obj` so its universe is `max u v w₁ w₂` (independent of `w`). -/
@[ext]
structure PiElem {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ)
    (Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)) (e : Γ.Elements) where
  /-- Application at any restriction `f : e.obj ⟶ Y` and argument `a : A(Y, e|_f)`. -/
  app : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (a : A.obj (elemRestrict e f)),
    Bty.obj (extEl Y (Γ.map f e.val) a)
  /-- Naturality of application under further restriction `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z) (a : A.obj (elemRestrict e f)),
    Bty.map (extHomRestrictComp e f g a) (app f a) = app (f ≫ g) (A.map (homRestrictComp e f g) a)

/-- Shift morphism in `(extCtx Γ A).Elements` corresponding to `homRestrictShift`. -/
@[expose]
def extHomRestrictShift {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y)
    (a : A.obj (elemRestrict e₂ f)) :
    extEl Y (Γ.map (h.hom ≫ f) e₁.val) (A.map (homRestrictShiftInv h f) a) ⟶
      extEl Y (Γ.map f e₂.val) a :=
  elHom (𝟙 Y) (by
    change extPair A (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val))
        (A.map (elHom (𝟙 Y) rfl : elemRestrict e₁ (h.hom ≫ f) ⟶
          elMk Y (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val)))
          (A.map (homRestrictShiftInv h f) a)) =
      extPair A (Γ.map f e₂.val) a
    have h1 : Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val) = Γ.map f e₂.val := by
      rw [map_id_apply, map_comp_apply, h.map_val]
    refine Sigma.ext h1 ?_
    have heq : elMk Y (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val)) = elemRestrict e₂ f :=
      el_ext_rfl h1
    refine heq_of_map_eqToHom A heq ?_
    rw [← map_comp_apply A, ← map_comp_apply A]
    have hhom : homRestrictShiftInv h f ≫ elHom (𝟙 Y) rfl ≫ eqToHom heq = 𝟙 _ :=
      Functor.Elements.Hom.ext (by simp [homRestrictShiftInv])
    rw [hhom, map_id_apply])

theorem extHomRestrictShift_hom {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y)
    (a : A.obj (elemRestrict e₂ f)) : (extHomRestrictShift h f a).hom = 𝟙 Y := rfl

/-- Dependent function type `Π(x : A). B` in the presheaf CwF. -/
@[expose]
def piTy {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ)
    (Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)) :
    PshTy.{u, v, w, max u v w₁ w₂} Γ where
  obj e := PiElem A Bty e
  map {e₁ e₂} h := TypeCat.ofHom fun p ↦
    { app := fun f a ↦
        Bty.map (extHomRestrictShift h f a) (p.app (h.hom ≫ f) (A.map (homRestrictShiftInv h f) a))
      natural := fun {Y Z} f g a ↦ by
        have hnat := p.natural (h.hom ≫ f) g (A.map (homRestrictShiftInv h f) a)
        have hE0 : elemRestrict e₁ ((h.hom ≫ f) ≫ g) = elemRestrict e₁ (h.hom ≫ (f ≫ g)) :=
          el_ext_rfl (by rw [Category.assoc])
        have harg :
            A.map (eqToHom hE0) (A.map (homRestrictComp e₁ (h.hom ≫ f) g)
              (A.map (homRestrictShiftInv h f) a)) =
            A.map (homRestrictShiftInv h (f ≫ g)) (A.map (homRestrictComp e₂ f g) a) := by
          rw [← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A]
          exact map_eq_of_hom_eq A (by simp [homRestrictShiftInv, homRestrictComp]) a
        have harg_heq : HEq
            (A.map (homRestrictComp e₁ (h.hom ≫ f) g) (A.map (homRestrictShiftInv h f) a))
            (A.map (homRestrictShiftInv h (f ≫ g)) (A.map (homRestrictComp e₂ f g) a)) :=
          heq_of_map_eqToHom A hE0 harg
        have hE :
            extEl Z (Γ.map ((h.hom ≫ f) ≫ g) e₁.val)
              (A.map (homRestrictComp e₁ (h.hom ≫ f) g) (A.map (homRestrictShiftInv h f) a)) =
            extEl Z (Γ.map (h.hom ≫ (f ≫ g)) e₁.val)
              (A.map (homRestrictShiftInv h (f ≫ g)) (A.map (homRestrictComp e₂ f g) a)) :=
          el_ext_rfl (Sigma.ext (by dsimp only; rw [Category.assoc]) harg_heq)
        have hsq :
            extHomRestrictShift h f a ≫ extHomRestrictComp e₂ f g a =
            extHomRestrictComp e₁ (h.hom ≫ f) g (A.map (homRestrictShiftInv h f) a) ≫
              eqToHom hE ≫ extHomRestrictShift h (f ≫ g) (A.map (homRestrictComp e₂ f g) a) :=
          Functor.Elements.Hom.ext (by
            change (extHomRestrictShift h f a).hom ≫ (extHomRestrictComp e₂ f g a).hom =
              (extHomRestrictComp e₁ (h.hom ≫ f) g _).hom ≫
                (eqToHom hE).hom ≫ (extHomRestrictShift h (f ≫ g) _).hom
            rw [el_eqToHom_hom hE]
            simp [extHomRestrictShift, extHomRestrictComp, extMapHom, homRestrictComp])
        calc Bty.map (extHomRestrictComp e₂ f g a)
              (Bty.map (extHomRestrictShift h f a)
                (p.app (h.hom ≫ f) (A.map (homRestrictShiftInv h f) a)))
            = Bty.map (extHomRestrictShift h f a ≫ extHomRestrictComp e₂ f g a)
                (p.app (h.hom ≫ f) (A.map (homRestrictShiftInv h f) a)) :=
              (map_comp_apply Bty _ _ _).symm
          _ = Bty.map (extHomRestrictShift h (f ≫ g) (A.map (homRestrictComp e₂ f g) a))
                (Bty.map (eqToHom hE)
                  (Bty.map (extHomRestrictComp e₁ (h.hom ≫ f) g (A.map (homRestrictShiftInv h f) a))
                    (p.app (h.hom ≫ f) (A.map (homRestrictShiftInv h f) a)))) := by
              rw [hsq, map_comp_apply Bty, map_comp_apply Bty]
          _ = Bty.map (extHomRestrictShift h (f ≫ g) (A.map (homRestrictComp e₂ f g) a))
                (p.app (h.hom ≫ (f ≫ g))
                  (A.map (homRestrictShiftInv h (f ≫ g)) (A.map (homRestrictComp e₂ f g) a))) := by
              rw [hnat]
              congr 1
              have hcast : ∀ (f₁ f₂ : e₁.obj ⟶ Z) (hf : f₁ = f₂)
                  (a₁ : A.obj (elemRestrict e₁ f₁)) (a₂ : A.obj (elemRestrict e₁ f₂))
                  (ha : HEq a₁ a₂)
                  (hEq : extEl Z (Γ.map f₁ e₁.val) a₁ = extEl Z (Γ.map f₂ e₁.val) a₂),
                  Bty.map (eqToHom hEq) (p.app f₁ a₁) = p.app f₂ a₂ := by
                rintro f₁ _ rfl a₁ _ rfl _
                rw [eqToHom_refl, map_id_apply]
              exact hcast _ _ (Category.assoc h.hom f g) _ _ harg_heq hE }
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ by
    apply PiElem.ext
    funext Y f a
    have hstep : ∀ (f₁ f₂ : e.obj ⟶ Y) (hf : f₁ = f₂)
        (a₁ : A.obj (elemRestrict e f₁)) (a₂ : A.obj (elemRestrict e f₂))
        (ha' : HEq a₁ a₂)
        (m : extEl Y (Γ.map f₁ e.val) a₁ ⟶ extEl Y (Γ.map f₂ e.val) a₂)
        (hm : m.hom = 𝟙 Y),
        Bty.map m (p.app f₁ a₁) = p.app f₂ a₂ := by
      rintro f₁ _ rfl a₁ _ rfl m hm
      have hmid : m = 𝟙 _ := Functor.Elements.Hom.ext hm
      rw [hmid, map_id_apply]
    refine hstep (𝟙 e.obj ≫ f) f (Category.id_comp f)
      (A.map (homRestrictShiftInv (𝟙 e) f) a) a ?_ (extHomRestrictShift (𝟙 e) f a) rfl
    have hE : elemRestrict e f = elemRestrict e (𝟙 e.obj ≫ f) :=
      el_ext_rfl (by rw [Category.id_comp])
    have hcomp : homRestrictShiftInv (𝟙 e) f = eqToHom hE :=
      Functor.Elements.Hom.ext (by simp [homRestrictShiftInv])
    rw [hcomp]
    exact (heq_of_map_eqToHom A hE rfl).symm
  map_comp {e₁ e₂ e₃} h₁ h₂ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ by
    apply PiElem.ext
    funext Y f a
    have hE : elemRestrict e₁ (h₁.hom ≫ (h₂.hom ≫ f)) = elemRestrict e₁ ((h₁ ≫ h₂).hom ≫ f) :=
      el_ext_rfl (by rw [Functor.Elements.comp_hom, Category.assoc])
    have harg :
        A.map (homRestrictShiftInv (h₁ ≫ h₂) f) a =
        A.map (eqToHom hE)
          (A.map (homRestrictShiftInv h₁ (h₂.hom ≫ f)) (A.map (homRestrictShiftInv h₂ f) a)) := by
      rw [← map_comp_apply A, ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp [homRestrictShiftInv]) a
    have hstep : ∀ (f₁ f₂ : e₁.obj ⟶ Y) (hf : f₁ = f₂)
        (a₁ : A.obj (elemRestrict e₁ f₁)) (a₂ : A.obj (elemRestrict e₁ f₂))
        (ha' : HEq a₁ a₂)
        (m₁ : extEl Y (Γ.map f₁ e₁.val) a₁ ⟶ extEl Y (Γ.map f e₃.val) a)
        (m₂ : extEl Y (Γ.map f₂ e₁.val) a₂ ⟶ extEl Y (Γ.map f e₃.val) a)
        (hm : m₁.hom = m₂.hom),
        Bty.map m₁ (p.app f₁ a₁) = Bty.map m₂ (p.app f₂ a₂) := by
      rintro f₁ _ rfl a₁ _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    change Bty.map (extHomRestrictShift (h₁ ≫ h₂) f a) _ =
      Bty.map (extHomRestrictShift h₂ f a)
        (Bty.map (extHomRestrictShift h₁ (h₂.hom ≫ f) (A.map (homRestrictShiftInv h₂ f) a)) _)
    rw [← map_comp_apply Bty]
    refine hstep ((h₁ ≫ h₂).hom ≫ f) (h₁.hom ≫ (h₂.hom ≫ f)) (Category.assoc h₁.hom h₂.hom f)
      _ _ ?_ _ _ (by simp [extHomRestrictShift])
    rw [harg]
    exact (heq_of_map_eqToHom A hE rfl).symm

/-- Lambda abstraction `λ x. t : Tm Γ (Π(x : A). B)` from `t : Tm (Γ ▷ A) B`. -/
@[expose]
def lamTm {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (t : PshTm (extCtx Γ A) Bty) : PshTm Γ (piTy A Bty) where
  eval e :=
    { app := fun f a ↦ t.eval (extEl _ (Γ.map f e.val) a)
      natural := fun f g a ↦ t.naturality (extHomRestrictComp e f g a) }
  naturality {e₁ e₂} h := by
    apply PiElem.ext
    funext Y f a
    exact t.naturality (extHomRestrictShift h f a)

/-- Helper morphism identifying `extEl e.obj (Γ.map (𝟙 e.obj) e.val) (A.map (homRestrict ...) a)`
with `extEl e.obj e.val a`. -/
@[expose]
def extHomId {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (e : Γ.Elements) (a : A.obj e) :
    extEl e.obj (Γ.map (𝟙 e.obj) e.val) (A.map (homRestrict e (𝟙 e.obj)) a) ⟶
      extEl e.obj e.val a :=
  elHom (𝟙 e.obj) (by
    change extPair A (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val))
        (A.map (elHom (𝟙 e.obj) rfl : elemRestrict e (𝟙 e.obj) ⟶
          elMk e.obj (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val)))
          (A.map (homRestrict e (𝟙 e.obj)) a)) =
      extPair A e.val a
    have h1 : Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val := by
      rw [map_id_apply, map_id_apply]
    refine Sigma.ext h1 ?_
    have heq : elMk e.obj (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val)) = e := el_ext_rfl h1
    refine heq_of_map_eqToHom A heq ?_
    rw [← map_comp_apply A, ← map_comp_apply A]
    have hhom : homRestrict e (𝟙 e.obj) ≫
        (elHom (𝟙 e.obj) rfl : elemRestrict e (𝟙 e.obj) ⟶
          elMk e.obj (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val))) ≫
        eqToHom heq = 𝟙 e :=
      Functor.Elements.Hom.ext (by simp [homRestrict])
    rw [hhom, map_id_apply])

theorem extHomId_hom {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (e : Γ.Elements) (a : A.obj e) : (extHomId e a).hom = 𝟙 e.obj := rfl

/-- Evaluation formula for `(piTy A Bty).map`. -/
theorem piTy_map_app {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (p : (piTy A Bty).obj e₁)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (a : A.obj (elemRestrict e₂ f)) :
    ((piTy A Bty).map h p).app f a =
      Bty.map (extHomRestrictShift h f a)
        (p.app (h.hom ≫ f) (A.map (homRestrictShiftInv h f) a)) :=
  rfl

/-- Function application `f a : Tm Γ (B[⟨id, a⟩])` for `f : Tm Γ (Π(x : A). B)` and `a : Tm Γ A`. -/
@[expose]
def appTm {Γ : PshCtx.{u, v, max w w₁} B} {A : PshTy.{u, v, max w w₁, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (f : PshTm Γ (piTy A Bty)) (a : PshTm Γ A) :
    PshTm Γ (substTy (extSubst (𝟙 Γ) a) Bty) where
  eval e :=
    Bty.map (extHomId e (a.eval e))
      ((f.eval e).app (𝟙 e.obj) (A.map (homRestrict e (𝟙 e.obj)) (a.eval e)))
  naturality {e₁ e₂} h := by
    let f₁ : PiElem A Bty e₁ := f.eval e₁
    let f₂ : PiElem A Bty e₂ := f.eval e₂
    have hf : ((piTy A Bty).map h) f₁ = f₂ := f.naturality h
    have hfe := congrArg (fun p : PiElem A Bty e₂ ↦
      p.app (𝟙 e₂.obj) (A.map (homRestrict e₂ (𝟙 e₂.obj)) (a.eval e₂))) hf
    rw [piTy_map_app] at hfe
    change Bty.map ((extSubst (𝟙 Γ) a).mapElements.map h)
        (Bty.map (extHomId e₁ (a.eval e₁))
          (f₁.app (𝟙 e₁.obj) (A.map (homRestrict e₁ (𝟙 e₁.obj)) (a.eval e₁)))) =
      Bty.map (extHomId e₂ (a.eval e₂))
        (f₂.app (𝟙 e₂.obj) (A.map (homRestrict e₂ (𝟙 e₂.obj)) (a.eval e₂)))
    rw [← hfe]
    have hnat := f₁.natural (𝟙 e₁.obj) h.hom (A.map (homRestrict e₁ (𝟙 e₁.obj)) (a.eval e₁))
    have hE : elemRestrict e₁ (h.hom ≫ 𝟙 e₂.obj) = elemRestrict e₁ (𝟙 e₁.obj ≫ h.hom) :=
      el_ext_rfl (by simp)
    have harg :
        A.map (homRestrictComp e₁ (𝟙 e₁.obj) h.hom)
          (A.map (homRestrict e₁ (𝟙 e₁.obj)) (a.eval e₁)) =
        A.map (eqToHom hE)
          (A.map (homRestrictShiftInv h (𝟙 e₂.obj))
            (A.map (homRestrict e₂ (𝟙 e₂.obj)) (a.eval e₂))) := by
      rw [← a.naturality h, ← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A,
        ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp [homRestrict, homRestrictComp, homRestrictShiftInv]) _
    let hE' :
        extEl e₂.obj (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val)
          (A.map (homRestrictComp e₁ (𝟙 e₁.obj) h.hom)
            (A.map (homRestrict e₁ (𝟙 e₁.obj)) (a.eval e₁))) ⟶
          extEl e₂.obj e₂.val (a.eval e₂) :=
      elHom (𝟙 e₂.obj) (by
        change extPair A (Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val)) _ =
          extPair A e₂.val (a.eval e₂)
        have h1 : Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val) = e₂.val := by
          rw [map_id_apply, Category.id_comp]; exact h.map_val
        refine Sigma.ext h1 ?_
        have heq : elMk e₂.obj (Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val)) = e₂ :=
          el_ext_rfl h1
        refine heq_of_map_eqToHom A heq ?_
        rw [← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A, ← a.naturality h]
        exact map_eq_of_hom_eq A (by simp [homRestrict, homRestrictComp]) _)
    let mSub : extEl e₁.obj e₁.val (a.eval e₁) ⟶ extEl e₂.obj e₂.val (a.eval e₂) :=
      (extSubst (𝟙 Γ) a).mapElements.map h
    have hlhs :
        Bty.map mSub
          (Bty.map (extHomId e₁ (a.eval e₁))
            (f₁.app (𝟙 e₁.obj) (A.map (homRestrict e₁ (𝟙 e₁.obj)) (a.eval e₁)))) =
        Bty.map hE'
          (f₁.app (𝟙 e₁.obj ≫ h.hom)
            (A.map (homRestrictComp e₁ (𝟙 e₁.obj) h.hom)
              (A.map (homRestrict e₁ (𝟙 e₁.obj)) (a.eval e₁)))) := by
      rw [← hnat, ← map_comp_apply Bty, ← map_comp_apply Bty]
      exact map_eq_of_hom_eq Bty (by
        change (extHomId e₁ (a.eval e₁)).hom ≫ h.hom =
          (extHomRestrictComp e₁ (𝟙 e₁.obj) h.hom _).hom ≫ hE'.hom
        simp [extHomId, extHomRestrictComp, extMapHom, homRestrictComp, hE']) _
    change Bty.map mSub _ = _
    rw [hlhs, ← map_comp_apply Bty]
    have hstep : ∀ (g₁ g₂ : e₁.obj ⟶ e₂.obj) (hg : g₁ = g₂)
        (a₁ : A.obj (elemRestrict e₁ g₁)) (a₂ : A.obj (elemRestrict e₁ g₂))
        (ha' : HEq a₁ a₂)
        (m₁ : extEl e₂.obj (Γ.map g₁ e₁.val) a₁ ⟶ extEl e₂.obj e₂.val (a.eval e₂))
        (m₂ : extEl e₂.obj (Γ.map g₂ e₁.val) a₂ ⟶ extEl e₂.obj e₂.val (a.eval e₂))
        (hm : m₁.hom = m₂.hom),
        Bty.map m₁ (f₁.app g₁ a₁) = Bty.map m₂ (f₁.app g₂ a₂) := by
      rintro g₁ _ rfl a₁ _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    refine hstep (𝟙 e₁.obj ≫ h.hom) (h.hom ≫ 𝟙 e₂.obj) (by simp) _ _ ?_ _ _
      (by simp [extHomRestrictShift, extHomId, hE'])
    rw [harg]
    exact (heq_of_map_eqToHom A hE rfl).symm

/-- Constant type `constTy Γ α` in context `Γ` with value `α : Type w₁`. -/
@[expose]
def constTy (Γ : PshCtx.{u, v, w} B) (α : Type w₁) : PshTy.{u, v, w, w₁} Γ :=
  (Functor.const Γ.Elements).obj α

/-- Constant term in `constTy Γ α`. -/
@[expose]
def constTm (Γ : PshCtx.{u, v, w} B) {α : Type w₁} (a : α) : PshTm Γ (constTy Γ α) where
  eval _ := a
  naturality _ := rfl

/-- Natural numbers type `N` in context `Γ` (lifted to `Type w₁`). -/
abbrev natTy (Γ : PshCtx.{u, v, w} B) : PshTy.{u, v, w, w₁} Γ :=
  constTy Γ (ULift.{w₁} ℕ)

/-- Extensional identity type `Id_A(t, u)` in the internal language of `Bᵒᵖ ⥤ Type w`. -/
@[expose]
def idTy {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ) (t u : PshTm Γ A) :
    PshTy.{u, v, w, w₂} Γ where
  obj e := ULift.{w₂} (PLift (t.eval e = u.eval e))
  map f := TypeCat.ofHom fun h ↦ ULift.up (PLift.up (by
    rw [← t.naturality f, ← u.naturality f, h.down.down]))
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  map_comp _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

end StandardFormers

/-! ### Interval, Face, Partial, Extensional Subtype, Systems, and Path Types -/

section CubicalFormers

variable {B : Type u} [Category.{v} B]

/-- The interval type `𝕀` in context `Γ`. -/
abbrev intervalTy (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, w} B) :
    PshTy.{u, v, w, max u v} Γ :=
  Functor.Elements.π Γ ⋙ I.carrier

/-- The face type `𝔽` in context `Γ`. -/
abbrev faceTy (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, w} B) :
    PshTy.{u, v, w, max u v} Γ :=
  Functor.Elements.π Γ ⋙ I.facePresheaf

/-- The face-truth proposition `[φ] := Id_𝔽(φ, ⊤)` in context `Γ` (Section 3.1, line 836). -/
@[expose]
def isTrueTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) : PshTy.{u, v, w, w₁} Γ where
  obj e := ULift.{w₁} (PLift (I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)))
  map {e₁ e₂} f := TypeCat.ofHom fun h ↦ ULift.up (PLift.up (by
    have hnat : (I.faceSieve (φ.eval e₁)).pullback f.hom.unop = I.faceSieve (φ.eval e₂) :=
      congrArg Subtype.val (φ.naturality f)
    rw [← hnat, h.down.down]
    exact Sieve.ext fun _ _ ↦ Iff.rfl))
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  map_comp _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- Element of the partial-element type `A^φ := Π(p : [φ]). A` (Section 3.1, line 837 & 841),
represented directly over morphisms `f : e.obj ⟶ Y` lying in the sieve `φ(e)`. -/
@[ext]
structure PartialElem {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) (A : PshTy.{u, v, w, w₁} Γ) (e : Γ.Elements) where
  /-- Value on any stage `f : e.obj ⟶ Y` where `f.unop ∈ φ(e)`. -/
  val : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y), (I.faceSieve (φ.eval e)).arrows f.unop →
    A.obj (elemRestrict e f)
  /-- Compatibility with further restriction `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
    A.map (homRestrictComp e f g) (val f hf) =
      val (f ≫ g) ((I.faceSieve (φ.eval e)).downward_closed hf g.unop)

/-- The type of partial elements `A^φ` of extent `φ` in context `Γ` (Section 3.1, line 841). -/
@[expose]
def partialTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) (A : PshTy.{u, v, w, w₁} Γ) :
    PshTy.{u, v, w, max u v w₁} Γ where
  obj e := PartialElem φ A e
  map {e₁ e₂} h := TypeCat.ofHom fun u ↦
    { val := fun f hf ↦ by
        have hnat : (I.faceSieve (φ.eval e₁)).pullback h.hom.unop = I.faceSieve (φ.eval e₂) :=
          congrArg Subtype.val (φ.naturality h)
        have hf' : (I.faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop := by
          rw [← hnat] at hf
          exact hf
        exact A.map (homRestrictShift h f) (u.val (h.hom ≫ f) hf')
      natural := fun {Y Z} f g hf ↦ by
        have hnat : (I.faceSieve (φ.eval e₁)).pullback h.hom.unop = I.faceSieve (φ.eval e₂) :=
          congrArg Subtype.val (φ.naturality h)
        have hf' : (I.faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop := by
          rw [← hnat] at hf
          exact hf
        have hu := u.natural (h.hom ≫ f) g hf'
        have hE : elemRestrict e₁ ((h.hom ≫ f) ≫ g) = elemRestrict e₁ (h.hom ≫ (f ≫ g)) :=
          el_ext_rfl (by rw [Category.assoc])
        have hsq :
            homRestrictShift h f ≫ homRestrictComp e₂ f g =
            homRestrictComp e₁ (h.hom ≫ f) g ≫ eqToHom hE ≫ homRestrictShift h (f ≫ g) :=
          Functor.Elements.Hom.ext (by simp [homRestrictShift, homRestrictComp])
        calc A.map (homRestrictComp e₂ f g) (A.map (homRestrictShift h f) (u.val (h.hom ≫ f) hf'))
            = A.map (homRestrictShift h f ≫ homRestrictComp e₂ f g) (u.val (h.hom ≫ f) hf') :=
              (map_comp_apply A _ _ _).symm
          _ = A.map (homRestrictShift h (f ≫ g))
                (A.map (eqToHom hE)
                  (A.map (homRestrictComp e₁ (h.hom ≫ f) g) (u.val (h.hom ≫ f) hf'))) := by
              rw [hsq, map_comp_apply A, map_comp_apply A]
          _ = A.map (homRestrictShift h (f ≫ g)) (u.val (h.hom ≫ (f ≫ g)) _) := by
              rw [hu]
              congr 1
              have hcast : ∀ (k₁ k₂ : e₁.obj ⟶ Z) (hk : k₁ = k₂)
                  (h₁ : (I.faceSieve (φ.eval e₁)).arrows k₁.unop)
                  (h₂ : (I.faceSieve (φ.eval e₁)).arrows k₂.unop)
                  (hEq : elemRestrict e₁ k₁ = elemRestrict e₁ k₂),
                  A.map (eqToHom hEq) (u.val k₁ h₁) = u.val k₂ h₂ := by
                rintro k₁ _ rfl _ _ _
                rw [eqToHom_refl, map_id_apply]
              exact hcast _ _ (Category.assoc h.hom f g) _ _ hE }
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun u ↦ by
    apply PartialElem.ext
    funext Y f hf
    have hcast : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
        (h₁ : (I.faceSieve (φ.eval e)).arrows k₁.unop)
        (h₂ : (I.faceSieve (φ.eval e)).arrows k₂.unop)
        (m : elemRestrict e k₁ ⟶ elemRestrict e k₂) (hm : m.hom = 𝟙 Y),
        A.map m (u.val k₁ h₁) = u.val k₂ h₂ := by
      rintro k₁ _ rfl _ _ m hm
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
      rw [this, map_id_apply]
    exact hcast (𝟙 e.obj ≫ f) f (Category.id_comp f) _ hf (homRestrictShift (𝟙 e) f) rfl
  map_comp {e₁ e₂ e₃} h₁ h₂ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun u ↦ by
    apply PartialElem.ext
    funext Y f hf
    have hcast : ∀ (k₁ k₂ : e₁.obj ⟶ Y) (hk : k₁ = k₂)
        (h₁' : (I.faceSieve (φ.eval e₁)).arrows k₁.unop)
        (h₂' : (I.faceSieve (φ.eval e₁)).arrows k₂.unop)
        (m₁ : elemRestrict e₁ k₁ ⟶ elemRestrict e₃ f)
        (m₂ : elemRestrict e₁ k₂ ⟶ elemRestrict e₃ f) (hm : m₁.hom = m₂.hom),
        A.map m₁ (u.val k₁ h₁') = A.map m₂ (u.val k₂ h₂') := by
      rintro k₁ _ rfl _ _ m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    change A.map (homRestrictShift (h₁ ≫ h₂) f) _ =
      A.map (homRestrictShift h₂ f) (A.map (homRestrictShift h₁ (h₂.hom ≫ f)) _)
    rw [← map_comp_apply A]
    exact hcast ((h₁ ≫ h₂).hom ≫ f) (h₁.hom ≫ (h₂.hom ≫ f)) (Category.assoc h₁.hom h₂.hom f)
      _ _ _ _ (by simp [homRestrictShift])

/-- Evaluation formula for `(partialTy φ A).map`. -/
theorem partialTy_map_val {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {φ : PshTm Γ (faceTy I Γ)} {A : PshTy.{u, v, w, w₁} Γ}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (u : PartialElem φ A e₁)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (φ.eval e₂)).arrows f.unop)
    (hf' : (I.faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop) :
    ((partialTy φ A).map h u).val f hf = A.map (homRestrictShift h f) (u.val (h.hom ≫ f) hf') :=
  rfl

/-- The extension subtype `A[φ ↦ u] := Σ(a : A). (Id_A(a, u))^φ` (Section 3.1, line 843). -/
@[expose]
def extSubTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (A : PshTy.{u, v, w, w₁} Γ) (φ : PshTm Γ (faceTy I Γ))
    (u : PshTm Γ (partialTy φ A)) : PshTy.{u, v, w, w₁} Γ where
  obj e := { a : A.obj e // ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
    (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
    A.map (homRestrict e f) a = (u.eval e).val f hf }
  map {e₁ e₂} h := TypeCat.ofHom fun ⟨a, ha⟩ ↦
    ⟨A.map h a, fun {Y} f hf ↦ by
      have hnat : (I.faceSieve (φ.eval e₁)).pullback h.hom.unop = I.faceSieve (φ.eval e₂) :=
        congrArg Subtype.val (φ.naturality h)
      have hf' : (I.faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop := by
        rw [← hnat] at hf; exact hf
      have hval : ((partialTy φ A).map h (u.eval e₁)).val f hf = (u.eval e₂).val f hf :=
        congrArg (fun p : PartialElem φ A e₂ ↦ p.val f hf) (u.naturality h)
      rw [← hval, partialTy_map_val h (u.eval e₁) f hf hf', ← ha (h.hom ≫ f) hf',
        ← map_comp_apply A, ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp [homRestrict, homRestrictShift]) a⟩
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, _⟩ ↦
    Subtype.ext (map_id_apply A a)
  map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, _⟩ ↦
    Subtype.ext (map_comp_apply A f g a)

/-- Element of the path type `Path A t u` at stage `e : Γ.Elements`. -/
@[ext]
structure PathElem (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    (A : PshTy.{u, v, w, w₁} Γ) (t u : PshTm Γ A) (e : Γ.Elements) where
  /-- Path evaluation at a restriction `f : e.obj ⟶ Y` and interval element `r : 𝕀(Y)`. -/
  atI : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y), I.carrier.obj Y → A.obj (elemRestrict e f)
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y),
    A.map (homRestrictComp e f g) (atI f r) = atI (f ≫ g) (I.carrier.map g r)
  /-- Left endpoint `p 0 = t`. -/
  at_zero : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y),
    atI f (@Bot.bot _ (I.algebra Y).toBot) = t.eval (elemRestrict e f)
  /-- Right endpoint `p 1 = u`. -/
  at_one : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y),
    atI f (@Top.top _ (I.algebra Y).toTop) = u.eval (elemRestrict e f)

/-- The path type `Path A t u` in context `Γ` (Section 2.1, Fig. 1). -/
@[expose]
def pathTy (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    (A : PshTy.{u, v, w, w₁} Γ) (t u : PshTm Γ A) :
    PshTy.{u, v, w, max u v w₁} Γ where
  obj e := PathElem I A t u e
  map {e₁ e₂} h := TypeCat.ofHom fun p ↦
    { atI := fun f r ↦ A.map (homRestrictShift h f) (p.atI (h.hom ≫ f) r)
      natural := fun {Y Z} f g r ↦ by
        have hp := p.natural (h.hom ≫ f) g r
        have hE : elemRestrict e₁ ((h.hom ≫ f) ≫ g) = elemRestrict e₁ (h.hom ≫ (f ≫ g)) :=
          el_ext_rfl (by rw [Category.assoc])
        have hsq :
            homRestrictShift h f ≫ homRestrictComp e₂ f g =
            homRestrictComp e₁ (h.hom ≫ f) g ≫ eqToHom hE ≫ homRestrictShift h (f ≫ g) :=
          Functor.Elements.Hom.ext (by simp [homRestrictShift, homRestrictComp])
        calc A.map (homRestrictComp e₂ f g)
              (A.map (homRestrictShift h f) (p.atI (h.hom ≫ f) r))
            = A.map (homRestrictShift h f ≫ homRestrictComp e₂ f g) (p.atI (h.hom ≫ f) r) :=
              (map_comp_apply A _ _ _).symm
          _ = A.map (homRestrictShift h (f ≫ g))
                (A.map (eqToHom hE)
                  (A.map (homRestrictComp e₁ (h.hom ≫ f) g) (p.atI (h.hom ≫ f) r))) := by
              rw [hsq, map_comp_apply A, map_comp_apply A]
          _ = A.map (homRestrictShift h (f ≫ g)) (p.atI (h.hom ≫ (f ≫ g)) (I.carrier.map g r)) := by
              rw [hp]
              congr 1
              have hcast : ∀ (k₁ k₂ : e₁.obj ⟶ Z) (hk : k₁ = k₂)
                  (hEq : elemRestrict e₁ k₁ = elemRestrict e₁ k₂),
                  A.map (eqToHom hEq) (p.atI k₁ (I.carrier.map g r)) =
                    p.atI k₂ (I.carrier.map g r) := by
                rintro k₁ _ rfl _
                rw [eqToHom_refl, map_id_apply]
              exact hcast _ _ (Category.assoc h.hom f g) hE
      at_zero := fun f ↦ by
        rw [p.at_zero, t.naturality (homRestrictShift h f)]
      at_one := fun f ↦ by
        rw [p.at_one, u.naturality (homRestrictShift h f)] }
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ by
    apply PathElem.ext
    funext Y f r
    have hcast : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
        (m : elemRestrict e k₁ ⟶ elemRestrict e k₂) (hm : m.hom = 𝟙 Y),
        A.map m (p.atI k₁ r) = p.atI k₂ r := by
      rintro k₁ _ rfl m hm
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
      rw [this, map_id_apply]
    exact hcast (𝟙 e.obj ≫ f) f (Category.id_comp f) (homRestrictShift (𝟙 e) f) rfl
  map_comp {e₁ e₂ e₃} h₁ h₂ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ by
    apply PathElem.ext
    funext Y f r
    have hcast : ∀ (k₁ k₂ : e₁.obj ⟶ Y) (hk : k₁ = k₂)
        (m₁ : elemRestrict e₁ k₁ ⟶ elemRestrict e₃ f)
        (m₂ : elemRestrict e₁ k₂ ⟶ elemRestrict e₃ f) (hm : m₁.hom = m₂.hom),
        A.map m₁ (p.atI k₁ r) = A.map m₂ (p.atI k₂ r) := by
      rintro k₁ _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    change A.map (homRestrictShift (h₁ ≫ h₂) f) _ =
      A.map (homRestrictShift h₂ f) (A.map (homRestrictShift h₁ (h₂.hom ≫ f)) _)
    rw [← map_comp_apply A]
    exact hcast ((h₁ ≫ h₂).hom ≫ f) (h₁.hom ≫ (h₂.hom ≫ f)) (Category.assoc h₁.hom h₂.hom f)
      _ _ (by simp [homRestrictShift])

/-- Pointwise join `φ₁ ⊔ φ₂` of face terms. -/
@[expose]
def faceSupTm {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} (φ₁ φ₂ : PshTm Γ (faceTy I Γ)) : PshTm Γ (faceTy I Γ) where
  eval e := @Max.max _ (I.facePresheafDistribLattice hI e.obj).toMax (φ₁.eval e) (φ₂.eval e)
  naturality {e₁ e₂} f := Subtype.ext (by
    change (I.faceSieve (φ₁.eval e₁) ⊔ I.faceSieve (φ₂.eval e₁)).pullback f.hom.unop =
      I.faceSieve (φ₁.eval e₂) ⊔ I.faceSieve (φ₂.eval e₂)
    have h1 : (I.faceSieve (φ₁.eval e₁)).pullback f.hom.unop = I.faceSieve (φ₁.eval e₂) :=
      congrArg Subtype.val (φ₁.naturality f)
    have h2 : (I.faceSieve (φ₂.eval e₁)).pullback f.hom.unop = I.faceSieve (φ₂.eval e₂) :=
      congrArg Subtype.val (φ₂.naturality f)
    rw [← h1, ← h2]
    exact Sieve.ext fun _ _ ↦ Iff.rfl)

/-- Two-branch compatible system `[φ₁ ↦ t₁, φ₂ ↦ t₂]` on `φ₁ ⊔ φ₂` (Section 2.1, lines 393–409). -/
noncomputable def sysTwoPartial {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    (φ₁ φ₂ : PshTm Γ (faceTy I Γ))
    (t₁ : PshTm Γ (partialTy φ₁ A)) (t₂ : PshTm Γ (partialTy φ₂ A))
    (hcompat : ∀ (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
      (h1 : (I.faceSieve (φ₁.eval e)).arrows f.unop)
      (h2 : (I.faceSieve (φ₂.eval e)).arrows f.unop),
      (t₁.eval e).val f h1 = (t₂.eval e).val f h2) :
    PshTm Γ (partialTy (faceSupTm hI φ₁ φ₂) A) where
  eval e :=
    { val := fun f hf ↦ by
        classical
        exact if h1 : (I.faceSieve (φ₁.eval e)).arrows f.unop then (t₁.eval e).val f h1
          else (t₂.eval e).val f (hf.resolve_left h1)
      natural := fun f g hf ↦ by
        classical
        by_cases h1 : (I.faceSieve (φ₁.eval e)).arrows f.unop
        · have h1' : (I.faceSieve (φ₁.eval e)).arrows (f ≫ g).unop :=
            (I.faceSieve (φ₁.eval e)).downward_closed h1 g.unop
          simp only [h1, h1', ↓reduceDIte]
          exact (t₁.eval e).natural f g h1
        · have h2 : (I.faceSieve (φ₂.eval e)).arrows f.unop := hf.resolve_left h1
          have h2' : (I.faceSieve (φ₂.eval e)).arrows (f ≫ g).unop :=
            (I.faceSieve (φ₂.eval e)).downward_closed h2 g.unop
          simp only [h1, ↓reduceDIte]
          by_cases h1' : (I.faceSieve (φ₁.eval e)).arrows (f ≫ g).unop
          · simp only [h1', ↓reduceDIte]
            exact ((t₂.eval e).natural f g h2).trans (hcompat e (f ≫ g) h1' h2').symm
          · simp only [h1', ↓reduceDIte]
            exact (t₂.eval e).natural f g h2 }
  naturality {e₁ e₂} h := by
    classical
    apply PartialElem.ext
    funext Y f hf
    have hnat1 : (I.faceSieve (φ₁.eval e₁)).pullback h.hom.unop = I.faceSieve (φ₁.eval e₂) :=
      congrArg Subtype.val (φ₁.naturality h)
    have hnat2 : (I.faceSieve (φ₂.eval e₁)).pullback h.hom.unop = I.faceSieve (φ₂.eval e₂) :=
      congrArg Subtype.val (φ₂.naturality h)
    have hnat12 : (I.faceSieve ((faceSupTm hI φ₁ φ₂).eval e₁)).pullback h.hom.unop =
        I.faceSieve ((faceSupTm hI φ₁ φ₂).eval e₂) :=
      congrArg Subtype.val ((faceSupTm hI φ₁ φ₂).naturality h)
    have hf' : (I.faceSieve ((faceSupTm hI φ₁ φ₂).eval e₁)).arrows (h.hom ≫ f).unop := by
      rw [← hnat12] at hf; exact hf
    rw [partialTy_map_val h _ f hf hf']
    by_cases h1 : (I.faceSieve (φ₁.eval e₂)).arrows f.unop
    · have h1' : (I.faceSieve (φ₁.eval e₁)).arrows (h.hom ≫ f).unop := by
        rw [← hnat1] at h1; exact h1
      simp only [h1, h1', ↓reduceDIte]
      have ht := congrArg (fun p : PartialElem φ₁ A e₂ ↦ p.val f h1) (t₁.naturality h)
      rw [partialTy_map_val h (t₁.eval e₁) f h1 h1'] at ht
      exact ht
    · have h2 : (I.faceSieve (φ₂.eval e₂)).arrows f.unop := hf.resolve_left h1
      have h1' : ¬ (I.faceSieve (φ₁.eval e₁)).arrows (h.hom ≫ f).unop :=
        fun hc ↦ h1 (by rw [← hnat1]; exact hc)
      have h2' : (I.faceSieve (φ₂.eval e₁)).arrows (h.hom ≫ f).unop := by
        rw [← hnat2] at h2; exact h2
      simp only [h1, h1', ↓reduceDIte]
      have ht := congrArg (fun p : PartialElem φ₂ A e₂ ↦ p.val f h2) (t₂.naturality h)
      rw [partialTy_map_val h (t₂.eval e₁) f h2 h2'] at ht
      exact ht

/-- Bottom face term `0_𝔽 : Tm Γ 𝔽`. -/
@[expose]
def faceBotTm {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive) (Γ : PshCtx.{u, v, w} B) :
    PshTm Γ (faceTy I Γ) where
  eval e := (I.facePresheafBoundedOrder hI e.obj).bot
  naturality _ := Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)

/-- Empty partial element `[] : A^(0_𝔽)` over the bottom face `⊥`. -/
@[expose]
def emptyPartial {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ) :
    PshTm Γ (partialTy (faceBotTm hI Γ) A) where
  eval _ :=
    { val := fun _ hf ↦ False.elim hf
      natural := fun _ _ hf ↦ False.elim hf }
  naturality _ := by
    apply PartialElem.ext
    funext _ _ hf
    exact False.elim hf

end CubicalFormers

end Papers.arxiv_1606_05223
