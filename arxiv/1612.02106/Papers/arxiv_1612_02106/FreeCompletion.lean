module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Order.Hom.Bounded

/-!
# Categorical Free Completion and the Category of Posets with Bottom

Formalizes the categorical free-completion construction of Section 3 (`\label{sec:completion}`,
lines 139–182) of Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered
Algebras" (`arXiv:1612.02106v5`), together with the concrete category
`Papers.arxiv_1612_02106.BotPartOrd` of partially ordered sets with a least element `⊥` and
strict monotone maps.

Given monads `F` and `D` on a category `C` and a Beck distributive law `l : DistributiveLaw F D`
with components `l.app X : F.obj (D.obj X) ⟶ D.obj (F.obj X)`, `D` lifts to `l.liftedMonad` on
`F.Algebra`, and composite `(F, D)`-algebras `CompositeAlgebra l` correspond to algebras for
`l.liftedMonad`. The free-completion functor `(X, α) ↦ (DX, Dα ∘ λ_X, μ^D_X)` is left adjoint to
the forgetful functor `(X, α, β) ↦ (X, α)`, with unit `η^D_X` and counit `β`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `freeCompletionFunctor`, `forgetToSAlgebra`, `freeCompletionHomEquiv`,
  `freeCompletionAdjunction`, `freeCompletionAdjunction_unit_app_f`,
  `freeCompletionAdjunction_counit_app_f`.
- `freeCompletionFunctor_comp_equiv`, `equiv_inv_comp_forgetToSAlgebra`,
  `freeCompletionFunctor_comp_forgetToSAlgebra`.
- `StrictOrderHom`, `BotPartOrd`, `BotPartOrd.of`, `BotPartOrd.ofHom`, `BotPartOrd.isoMk`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`):
- Section 3 (Free Extension, lines 139–182;
  universal property analogous to Theorem 3.2 `\label{thm:univ}`, lines 222–269):
  `Papers.arxiv_1612_02106.freeCompletionFunctor`,
  `Papers.arxiv_1612_02106.forgetToSAlgebra`,
  `Papers.arxiv_1612_02106.freeCompletionHomEquiv`,
  `Papers.arxiv_1612_02106.freeCompletionAdjunction`,
  `Papers.arxiv_1612_02106.freeCompletionAdjunction_unit_app_f`,
  `Papers.arxiv_1612_02106.freeCompletionAdjunction_counit_app_f`,
  `Papers.arxiv_1612_02106.freeCompletionFunctor_comp_equiv`,
  `Papers.arxiv_1612_02106.equiv_inv_comp_forgetToSAlgebra`.
- Section 2 (lines 65–69) and Section 3 (`\label{sec:completion}`, lines 172–182, partial orders
  with $\bot$ and strict monotone maps):
  `Papers.arxiv_1612_02106.StrictOrderHom`, `Papers.arxiv_1612_02106.BotPartOrd`,
  `Papers.arxiv_1612_02106.BotPartOrd.of`, `Papers.arxiv_1612_02106.BotPartOrd.ofHom`,
  `Papers.arxiv_1612_02106.BotPartOrd.isoMk`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory CategoryTheory.Monad

section FreeCompletion

universe v u

variable {C : Type u} [Category.{v} C] {F D : Monad C}

/-- The free-completion functor `F.Algebra ⥤ CompositeAlgebra l` induced by a Beck distributive law
`l : DistributiveLaw F D`, sending `(X, α)` to `(DX, Dα ∘ λ_X, μ^D_X)`. -/
@[simps, implicit_reducible]
def freeCompletionFunctor (l : DistributiveLaw F D) : F.Algebra ⥤ CompositeAlgebra l where
  obj A :=
    { A := D.obj A.A
      sAlg := l.app A.A ≫ D.map A.a
      tAlg := D.μ.app A.A
      s_unit := (l.liftedMonad.obj A).unit
      s_assoc := (l.liftedMonad.obj A).assoc
      t_unit := D.left_unit A.A
      t_assoc := (D.assoc A.A).symm
      pentagon := by
        have hμ := (l.liftedMonad.μ.app A).h
        change F.map (D.μ.app A.A) ≫ (l.app A.A ≫ D.map A.a) =
          (l.app (D.obj A.A) ≫ D.map (l.app A.A ≫ D.map A.a)) ≫ D.μ.app A.A at hμ
        rw [Category.assoc] at hμ
        exact hμ.symm }
  map f :=
    { f := D.map f.f
      s_comm := (l.liftedMonad.map f).h
      t_comm := D.μ.naturality f.f }
  map_id A := by ext; exact (D : C ⥤ C).map_id A.A
  map_comp f g := CompositeAlgebra.Hom.ext ((D : C ⥤ C).map_comp f.f g.f)

/-- The forgetful functor `CompositeAlgebra l ⥤ F.Algebra` sending `(X, α, β)` to `(X, α)`. -/
@[simps, implicit_reducible]
def forgetToSAlgebra (l : DistributiveLaw F D) : CompositeAlgebra l ⥤ F.Algebra where
  obj X :=
    { A := X.A
      a := X.sAlg
      unit := X.s_unit
      assoc := X.s_assoc }
  map f :=
    { f := f.f
      h := f.s_comm }

/-- Composing `freeCompletionFunctor l` with `forgetToSAlgebra l` recovers the underlying
endofunctor of `l.liftedMonad`. -/
@[simp, grind =]
theorem freeCompletionFunctor_comp_forgetToSAlgebra (l : DistributiveLaw F D) :
    freeCompletionFunctor l ⋙ forgetToSAlgebra l = (l.liftedMonad : F.Algebra ⥤ F.Algebra) := rfl

/-- Composing `forgetToSAlgebra l` with `F.forget` recovers `CompositeAlgebra.forget l`. -/
@[simp, grind =]
theorem forgetToSAlgebra_comp_forget (l : DistributiveLaw F D) :
    forgetToSAlgebra l ⋙ F.forget = CompositeAlgebra.forget l := rfl

/-- Compatibility of `freeCompletionFunctor l` with the free functor `l.liftedMonad.free` along the
equivalence `l.compositeAlgebraEquivLiftedAlgebra`. -/
@[simp, grind =]
theorem freeCompletionFunctor_comp_equiv (l : DistributiveLaw F D) :
    freeCompletionFunctor l ⋙ l.compositeAlgebraEquivLiftedAlgebra.functor =
      l.liftedMonad.free := by
  refine Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ?_
  ext
  change D.map f.f = 𝟙 (D.obj _) ≫ D.map f.f ≫ 𝟙 (D.obj _)
  rw [Category.id_comp, Category.comp_id]

/-- Compatibility of `freeCompletionFunctor l` with `l.liftedMonad.free` via the inverse of
`l.compositeAlgebraEquivLiftedAlgebra`. -/
@[simp, grind =]
theorem free_comp_equiv_inv (l : DistributiveLaw F D) :
    l.liftedMonad.free ⋙ l.compositeAlgebraEquivLiftedAlgebra.inverse =
      freeCompletionFunctor l := rfl

/-- Compatibility of `forgetToSAlgebra l` with `l.liftedMonad.forget` via the inverse of
`l.compositeAlgebraEquivLiftedAlgebra`. -/
@[simp, grind =]
theorem equiv_inv_comp_forgetToSAlgebra (l : DistributiveLaw F D) :
    l.compositeAlgebraEquivLiftedAlgebra.inverse ⋙ forgetToSAlgebra l =
      l.liftedMonad.forget := rfl

/-- Compatibility of `forgetToSAlgebra l` with `l.liftedMonad.forget` along the forward functor of
`l.compositeAlgebraEquivLiftedAlgebra`. -/
@[simp, grind =]
theorem equiv_functor_comp_liftedForget (l : DistributiveLaw F D) :
    l.compositeAlgebraEquivLiftedAlgebra.functor ⋙ l.liftedMonad.forget =
      forgetToSAlgebra l := rfl

/-- Natural hom-set equivalence
`((freeCompletionFunctor l).obj A ⟶ Y) ≃ (A ⟶ (forgetToSAlgebra l).obj Y)` witnessing the
universal property of the free completion `(DX, Dα ∘ λ_X, μ^D_X)`. -/
def freeCompletionHomEquiv (l : DistributiveLaw F D) (A : F.Algebra) (Y : CompositeAlgebra l) :
    ((freeCompletionFunctor l).obj A ⟶ Y) ≃ (A ⟶ (forgetToSAlgebra l).obj Y) where
  toFun g :=
    { f := D.η.app A.A ≫ g.f
      h := by
        have hη : F.map (D.η.app A.A) ≫ (l.app A.A ≫ D.map A.a) = A.a ≫ D.η.app A.A :=
          (l.liftedMonad.η.app A).h
        change F.map (D.η.app A.A ≫ g.f) ≫ Y.sAlg = A.a ≫ D.η.app A.A ≫ g.f
        rw [(F : C ⥤ C).map_comp, Category.assoc, g.s_comm]
        change F.map (D.η.app A.A) ≫ (l.app A.A ≫ D.map A.a) ≫ g.f = A.a ≫ D.η.app A.A ≫ g.f
        rw [← Category.assoc, hη, Category.assoc] }
  invFun h :=
    { f := D.map h.f ≫ Y.tAlg
      s_comm := by
        let hf : A.A ⟶ Y.A := h.f
        have hh : F.map hf ≫ Y.sAlg = A.a ≫ hf := h.h
        change F.map (D.map hf ≫ Y.tAlg) ≫ Y.sAlg =
          (l.app A.A ≫ D.map A.a) ≫ D.map hf ≫ Y.tAlg
        rw [(F : C ⥤ C).map_comp, Category.assoc, ← Y.pentagon, ← Category.assoc,
          l.app_naturality hf, Category.assoc, ← (D : C ⥤ C).map_comp_assoc, hh,
          (D : C ⥤ C).map_comp_assoc, Category.assoc]
      t_comm := by
        let hf : A.A ⟶ Y.A := h.f
        have hmu : D.map (D.map hf) ≫ D.μ.app Y.A = D.μ.app A.A ≫ D.map hf :=
          D.μ.naturality hf
        change D.map (D.map hf ≫ Y.tAlg) ≫ Y.tAlg = D.μ.app A.A ≫ D.map hf ≫ Y.tAlg
        rw [(D : C ⥤ C).map_comp, Category.assoc, ← Y.t_assoc, ← Category.assoc, hmu,
          Category.assoc] }
  left_inv g := by
    refine CompositeAlgebra.Hom.ext ?_
    let gf : D.obj A.A ⟶ Y.A := g.f
    have hgt : D.map gf ≫ Y.tAlg = D.μ.app A.A ≫ gf := g.t_comm
    change D.map (D.η.app A.A ≫ gf) ≫ Y.tAlg = gf
    rw [(D : C ⥤ C).map_comp, Category.assoc, hgt, ← Category.assoc, D.right_unit A.A]
    exact Category.id_comp gf
  right_inv h := by
    refine Algebra.Hom.ext ?_
    let hf : A.A ⟶ Y.A := h.f
    have hη : D.η.app A.A ≫ D.map hf = hf ≫ D.η.app Y.A := (D.η.naturality hf).symm
    change D.η.app A.A ≫ D.map hf ≫ Y.tAlg = hf
    rw [← Category.assoc, hη, Category.assoc, Y.t_unit, Category.comp_id]

/-- Underlying morphism in `C` of the forward direction of `freeCompletionHomEquiv l A Y`. -/
@[simp, grind =]
lemma freeCompletionHomEquiv_apply_f (l : DistributiveLaw F D) (A : F.Algebra)
    (Y : CompositeAlgebra l) (g : (freeCompletionFunctor l).obj A ⟶ Y) :
    (freeCompletionHomEquiv l A Y g).f = D.η.app A.A ≫ g.f := rfl

/-- Underlying morphism in `C` of the inverse direction of `freeCompletionHomEquiv l A Y`. -/
@[simp, grind =]
lemma freeCompletionHomEquiv_symm_apply_f (l : DistributiveLaw F D) (A : F.Algebra)
    (Y : CompositeAlgebra l) (h : A ⟶ (forgetToSAlgebra l).obj Y) :
    ((freeCompletionHomEquiv l A Y).symm h).f = D.map h.f ≫ Y.tAlg := rfl

/-- The free-completion adjunction `freeCompletionFunctor l ⊣ forgetToSAlgebra l` for a Beck
distributive law `l : DistributiveLaw F D`. Its unit embeds `(X, α)` into `(DX, Dα ∘ λ_X)` via
`η^D_X`, and its counit at `(X, α, β)` has underlying morphism `β`. -/
def freeCompletionAdjunction (l : DistributiveLaw F D) :
    freeCompletionFunctor l ⊣ forgetToSAlgebra l where
  unit :=
    { app A :=
        { f := D.η.app A.A
          h := (l.liftedMonad.η.app A).h }
      naturality _ _ f := Algebra.Hom.ext (D.η.naturality f.f) }
  counit :=
    { app Y :=
        { f := Y.tAlg
          s_comm := by
            change F.map Y.tAlg ≫ Y.sAlg = (l.app Y.A ≫ D.map Y.sAlg) ≫ Y.tAlg
            rw [Category.assoc, Y.pentagon]
          t_comm := Y.t_assoc.symm }
      naturality _ _ g := CompositeAlgebra.Hom.ext g.t_comm }
  left_triangle_components A := CompositeAlgebra.Hom.ext (D.right_unit A.A)
  right_triangle_components Y := Algebra.Hom.ext Y.t_unit

/-- The underlying morphism in `C` of the unit of `freeCompletionAdjunction l` at `A` is
`D.η.app A.A`. -/
@[grind =]
theorem freeCompletionAdjunction_unit_app_f (l : DistributiveLaw F D) (A : F.Algebra) :
    ((freeCompletionAdjunction l).unit.app A).f = D.η.app A.A := rfl

/-- The underlying morphism in `C` of the counit of `freeCompletionAdjunction l` at `Y` is
`Y.tAlg`. -/
@[simp, grind =]
theorem freeCompletionAdjunction_counit_app_f (l : DistributiveLaw F D) (Y : CompositeAlgebra l) :
    ((freeCompletionAdjunction l).counit.app Y).f = Y.tAlg := rfl

/-- The hom-set equivalence of `freeCompletionAdjunction l` agrees with
`freeCompletionHomEquiv l`. -/
@[simp, grind =]
theorem freeCompletionAdjunction_homEquiv (l : DistributiveLaw F D) (A : F.Algebra)
    (Y : CompositeAlgebra l) :
    (freeCompletionAdjunction l).homEquiv A Y = freeCompletionHomEquiv l A Y := by
  ext g
  rfl

/-- The unit of `freeCompletionAdjunction l` agrees at every `A : F.Algebra` with the monad unit
`l.liftedMonad.η.app A`. -/
@[simp, grind =]
theorem freeCompletionAdjunction_unit_app (l : DistributiveLaw F D) (A : F.Algebra) :
    (freeCompletionAdjunction l).unit.app A = l.liftedMonad.η.app A := rfl

/-- The counit of `freeCompletionAdjunction l` transports via `l.compositeAlgebraEquivLiftedAlgebra`
to the counit of `l.liftedMonad.adj`. -/
@[grind =]
theorem freeCompletionAdjunction_counit_app_map_equiv (l : DistributiveLaw F D)
    (Y : CompositeAlgebra l) :
    (l.compositeAlgebraEquivLiftedAlgebra.functor.map
        ((freeCompletionAdjunction l).counit.app Y)).f.f =
      (l.liftedMonad.adj.counit.app (l.compositeAlgebraEquivLiftedAlgebra.functor.obj Y)).f.f := by
  simp only [Functor.comp_obj, Functor.id_obj,
    DistributiveLaw.compositeAlgebraEquivLiftedAlgebra_functor_map_f_f,
    freeCompletionAdjunction_counit_app_f, Monad.forget_obj, free_obj_A, adj_counit,
    DistributiveLaw.compositeAlgebraEquivLiftedAlgebra_functor_obj_a_f]
  rfl

/-- The monad on `F.Algebra` induced by `freeCompletionAdjunction l` is definitionally
`l.liftedMonad`. -/
@[simp, grind =]
theorem freeCompletionAdjunction_toMonad (l : DistributiveLaw F D) :
    (freeCompletionAdjunction l).toMonad = l.liftedMonad := rfl

/-- The free-completion functor `freeCompletionFunctor l` is a left adjoint. -/
instance isLeftAdjoint_freeCompletionFunctor (l : DistributiveLaw F D) :
    (freeCompletionFunctor l).IsLeftAdjoint :=
  (freeCompletionAdjunction l).isLeftAdjoint

/-- The forgetful functor `forgetToSAlgebra l` is a right adjoint. -/
instance isRightAdjoint_forgetToSAlgebra (l : DistributiveLaw F D) :
    (forgetToSAlgebra l).IsRightAdjoint :=
  (freeCompletionAdjunction l).isRightAdjoint

end FreeCompletion

section ConcreteWitness

/-- Non-vacuity witness: the free-completion adjunction instantiated on the non-invertible
writer–exception distributive law `writerExceptDistributiveLaw ℕ Bool` on `Type 0`. -/
def writerExceptFreeCompletionAdjunction :
    freeCompletionFunctor (writerExceptDistributiveLaw ℕ Bool) ⊣
      forgetToSAlgebra (writerExceptDistributiveLaw ℕ Bool) :=
  freeCompletionAdjunction (writerExceptDistributiveLaw ℕ Bool)

/-- On the writer–exception distributive law for `ℕ` and `Bool`, the unit of the free-completion
adjunction embeds an element `x` via `Sum.inr x`. -/
theorem writerExceptFreeCompletionAdjunction_unit_apply
    (A : (writerTypeMonad ℕ).Algebra) (x : A.A) :
    (writerExceptFreeCompletionAdjunction.unit.app A).f x =
      (Sum.inr x : Bool ⊕ A.A) := by
  change (exceptTypeMonad Bool).η.app A.A x = Sum.inr x
  exact exceptTypeMonad_η_app_apply Bool A.A x

end ConcreteWitness

section StrictOrderHom

universe u v w

/-- A strict monotone map between partially ordered sets with least element `⊥`: a monotone map
preserving `⊥`. -/
structure StrictOrderHom (P : Type u) (Q : Type v) [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] extends OrderHom P Q where
  /-- The map preserves the least element `⊥`. -/
  map_bot' : toFun ⊥ = ⊥

namespace StrictOrderHom

variable {P : Type u} {Q : Type v} {R : Type w} {S : Type*}
  [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]
  [PartialOrder R] [OrderBot R] [PartialOrder S] [OrderBot S]

/-- `FunLike` instance viewing a `StrictOrderHom P Q` as a function `P → Q`. -/
instance : FunLike (StrictOrderHom P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

/-- Every `StrictOrderHom` is monotone (`OrderHomClass`). -/
instance : OrderHomClass (StrictOrderHom P Q) P Q where
  map_rel f _ _ h := f.monotone' h

/-- Every `StrictOrderHom` preserves `⊥` (`BotHomClass`). -/
instance : BotHomClass (StrictOrderHom P Q) P Q where
  map_bot f := f.map_bot'

/-- Function-extensionality principle for `StrictOrderHom`. -/
@[ext]
theorem ext {f g : StrictOrderHom P Q} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a constructed `StrictOrderHom` at an element `x`. -/
@[simp, grind =]
lemma coe_mk (f : P →o Q) (hf : f ⊥ = ⊥) : ⇑(StrictOrderHom.mk f hf) = f := rfl

/-- Evaluation of the underlying `OrderHom` of a `StrictOrderHom`. -/
@[simp, grind =]
lemma coe_toOrderHom (f : StrictOrderHom P Q) : ⇑f.toOrderHom = f := rfl

/-- Monotonicity of a `StrictOrderHom`. -/
protected theorem monotone (f : StrictOrderHom P Q) : Monotone f :=
  f.monotone'

/-- Reinterpret a `StrictOrderHom` as a `BotHom`. -/
def toBotHom (f : StrictOrderHom P Q) : BotHom P Q where
  toFun := f
  map_bot' := f.map_bot'

/-- Evaluation of `f.toBotHom`. -/
@[simp, grind =]
lemma coe_toBotHom (f : StrictOrderHom P Q) : ⇑f.toBotHom = f := rfl

variable (P) in
/-- The identity strict monotone map on a poset with least element `⊥`. -/
protected def id : StrictOrderHom P P where
  toOrderHom := OrderHom.id
  map_bot' := rfl

/-- `StrictOrderHom P P` is inhabited by the identity morphism. -/
instance : Inhabited (StrictOrderHom P P) :=
  ⟨StrictOrderHom.id P⟩

/-- Coercion of `StrictOrderHom.id P` to a function is `_root_.id`. -/
@[simp, grind =]
lemma coe_id : ⇑(StrictOrderHom.id P) = _root_.id := rfl

/-- Application of `StrictOrderHom.id P` to `x`. -/
@[simp, grind =]
lemma id_apply (x : P) : StrictOrderHom.id P x = x := rfl

/-- Composition of strict monotone maps. -/
def comp (g : StrictOrderHom Q R) (f : StrictOrderHom P Q) : StrictOrderHom P R where
  toOrderHom := g.toOrderHom.comp f.toOrderHom
  map_bot' := by
    change g (f ⊥) = ⊥
    rw [map_bot, map_bot]

/-- Coercion of `g.comp f` to a function is `g ∘ f`. -/
@[simp, grind =]
lemma coe_comp (g : StrictOrderHom Q R) (f : StrictOrderHom P Q) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Application of `g.comp f` to `x`. -/
@[simp, grind =]
lemma comp_apply (g : StrictOrderHom Q R) (f : StrictOrderHom P Q) (x : P) :
    (g.comp f) x = g (f x) := rfl

/-- Associativity of composition for `StrictOrderHom`. -/
@[simp, grind =]
lemma comp_assoc (h : StrictOrderHom R S) (g : StrictOrderHom Q R) (f : StrictOrderHom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity for composition of `StrictOrderHom`. -/
@[simp, grind =]
lemma comp_id (f : StrictOrderHom P Q) : f.comp (StrictOrderHom.id P) = f := rfl

/-- Left identity for composition of `StrictOrderHom`. -/
@[simp, grind =]
lemma id_comp (f : StrictOrderHom P Q) : (StrictOrderHom.id Q).comp f = f := rfl

/-- Construct a `StrictOrderHom` from an `OrderIso` between posets with `⊥`. -/
def ofOrderIso (e : P ≃o Q) : StrictOrderHom P Q where
  toOrderHom := e
  map_bot' := map_bot e

/-- Application of `StrictOrderHom.ofOrderIso e` at `x`. -/
@[simp, grind =]
lemma ofOrderIso_apply (e : P ≃o Q) (x : P) : ofOrderIso e x = e x := rfl

end StrictOrderHom

end StrictOrderHom

section BotPartOrd

universe u

/-- The concrete category of partially ordered sets with a least element `⊥` and strict monotone
maps (`StrictOrderHom`). -/
structure BotPartOrd : Type (u + 1) where
  /-- Construct a bundled object of `BotPartOrd` from a poset with least element `⊥`. -/
  of ::
  /-- The underlying partially ordered type with least element `⊥`. -/
  carrier : Type u
  /-- The partial order structure on `carrier`. -/
  [str : PartialOrder carrier]
  /-- The least element structure on `carrier`. -/
  [bot : OrderBot carrier]

namespace BotPartOrd

/-- Coercion from a bundled object of `BotPartOrd` to its underlying carrier type. -/
instance : CoeSort BotPartOrd.{u} (Type u) :=
  ⟨BotPartOrd.carrier⟩

/-- Underlying partial order on a coerced `BotPartOrd` object. -/
instance (X : BotPartOrd.{u}) : PartialOrder X := X.str

/-- Underlying least element on a coerced `BotPartOrd` object. -/
instance (X : BotPartOrd.{u}) : OrderBot X := X.bot

/-- Morphisms in `BotPartOrd` are bundled strict monotone maps (`StrictOrderHom`). -/
@[ext]
structure Hom (X Y : BotPartOrd.{u}) where
  /-- The underlying `StrictOrderHom`. -/
  hom' : StrictOrderHom X Y

/-- Category instance on `BotPartOrd` with strict monotone maps as morphisms. -/
instance : Category BotPartOrd.{u} where
  Hom X Y := Hom X Y
  id X := ⟨StrictOrderHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `BotPartOrd` over `StrictOrderHom`. -/
instance : ConcreteCategory BotPartOrd.{u} (StrictOrderHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Turn a morphism in `BotPartOrd` back into a `StrictOrderHom`. -/
abbrev Hom.hom {X Y : BotPartOrd.{u}} (f : Hom X Y) : StrictOrderHom X Y :=
  ConcreteCategory.hom (C := BotPartOrd) f

/-- Typecheck a `StrictOrderHom` as a morphism in `BotPartOrd`. -/
abbrev ofHom {X Y : Type u} [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y]
    (f : StrictOrderHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := BotPartOrd) f

/-- The underlying type of `BotPartOrd.of X` is definitionally `X`. -/
theorem coe_of (X : Type u) [PartialOrder X] [OrderBot X] :
    (BotPartOrd.of X : Type u) = X := rfl

/-- Pointwise extensionality for morphisms in `BotPartOrd`. -/
@[ext]
lemma ext {X Y : BotPartOrd.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Underlying `StrictOrderHom` of the identity morphism in `BotPartOrd`. -/
@[simp, grind =]
lemma hom_id {X : BotPartOrd.{u}} : (𝟙 X : X ⟶ X).hom = StrictOrderHom.id X := rfl

/-- Application of the identity morphism in `BotPartOrd`. -/
@[simp, grind =]
lemma id_apply (X : BotPartOrd.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- Underlying `StrictOrderHom` of a composition in `BotPartOrd`. -/
@[simp, grind =]
lemma hom_comp {X Y Z : BotPartOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Application of a composition in `BotPartOrd`. -/
@[simp, grind =]
lemma comp_apply {X Y Z : BotPartOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Underlying `StrictOrderHom` of `BotPartOrd.ofHom f`. -/
@[simp, grind =]
lemma hom_ofHom {X Y : Type u} [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y]
    (f : StrictOrderHom X Y) : (ofHom f).hom = f := rfl

/-- Rewrapping `f.hom` via `BotPartOrd.ofHom` recovers `f`. -/
@[simp, grind =]
lemma ofHom_hom {X Y : BotPartOrd.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl

/-- Application of `BotPartOrd.ofHom f`. -/
@[simp, grind =]
lemma ofHom_apply {X Y : Type u} [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y]
    (f : StrictOrderHom X Y) (x : X) : (ofHom f) x = f x := rfl

/-- `BotPartOrd.ofHom` sends `StrictOrderHom.id` to `𝟙`. -/
@[simp, grind =]
lemma ofHom_id {X : Type u} [PartialOrder X] [OrderBot X] :
    ofHom (StrictOrderHom.id X) = 𝟙 (of X) := rfl

/-- `BotPartOrd.ofHom` preserves composition. -/
@[simp, grind =]
lemma ofHom_comp {X Y Z : Type u} [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y]
    [PartialOrder Z] [OrderBot Z] (f : StrictOrderHom X Y) (g : StrictOrderHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Every morphism in `BotPartOrd` preserves `⊥`. -/
@[grind =]
lemma map_bot {X Y : BotPartOrd.{u}} (f : X ⟶ Y) : f ⊥ = ⊥ :=
  f.hom.map_bot'

/-- Every morphism in `BotPartOrd` is monotone. -/
lemma monotone {X Y : BotPartOrd.{u}} (f : X ⟶ Y) : Monotone f :=
  f.hom.monotone'

/-- Construct an isomorphism in `BotPartOrd` from an order isomorphism `e : X ≃o Y`. -/
@[simps]
def isoMk {X Y : BotPartOrd.{u}} (e : X ≃o Y) : X ≅ Y where
  hom := ofHom (StrictOrderHom.ofOrderIso e)
  inv := ofHom (StrictOrderHom.ofOrderIso e.symm)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- `BotPartOrd.{u}` is inhabited by the one-point poset `PUnit`. -/
instance : Inhabited BotPartOrd.{u} :=
  ⟨of PUnit⟩

/-- Concrete non-degenerate morphism in `BotPartOrd.{0}`: shifting subsets of `ℕ` by `+ 1` is a
strict monotone map `(Set ℕ, ⊆, ∅) ⟶ (Set ℕ, ⊆, ∅)`. -/
def setNatShiftHom : of (Set ℕ) ⟶ of (Set ℕ) :=
  ofHom ⟨⟨Set.image (· + 1), fun _ _ h ↦ Set.image_mono h⟩, Set.image_empty _⟩

/-- Sanity check on `setNatShiftHom`: it is distinct from the identity morphism on `of (Set ℕ)` in
`BotPartOrd`. -/
theorem setNatShiftHom_ne_id : setNatShiftHom ≠ 𝟙 (of (Set ℕ)) := by
  intro h
  have h0 : (0 : ℕ) ∈ setNatShiftHom ({0} : Set ℕ) ↔
      (0 : ℕ) ∈ (𝟙 (of (Set ℕ)) : of (Set ℕ) ⟶ of (Set ℕ)) ({0} : Set ℕ) := by
    rw [h]
  change (0 ∈ (· + 1) '' ({0} : Set ℕ)) ↔ 0 ∈ ({0} : Set ℕ) at h0
  simp at h0

end BotPartOrd

end BotPartOrd

end Papers.arxiv_1612_02106
