module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stay, Lucius Gregory Meredith, "Logic
   as a distributive law", arXiv:1610.02247, https://arxiv.org/abs/1610.02247. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.MonCat.Adjunctions
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Basic

import Mathlib.Tactic.Basic

/-!
# Beck Distributive Laws, Composite Monads, and Interpretation Morphisms

This module formalizes the categorical core of Mike Stay and Lucius Gregory Meredith's
"Logic as a distributive law" (`arXiv:1610.02247`, Sections 1, 3, and 8):

- Beck distributive laws `δ : T ∘ S ⇒ S ∘ T` between monads `S` and `T` on a category `C`,
  inducing the composite monad `S ∘ T` and canonical monad morphisms `S ⟶ S ∘ T` and
  `T ⟶ S ∘ T`.
- Given a coproduct monad `S + T` (free product of monads), the induced interpretation monad
  morphism `⟦-⟧ : S + T ⟶ S ∘ T` admits a canonical section `σ : S ∘ T ⇒ S + T` satisfying
  `σ ≫ ⟦-⟧ = 𝟙 (S ∘ T)` (Section 8, `main.tex:488-492`).
- In `Cat`, having a section `G ⋙ F = 𝟭 B` makes `F` globally surjective on objects and
  morphisms, but does **not** imply `F.Full` (clarifying `main.tex:491`, with a concrete
  counterexample `retraction_not_full`).
- The covariant powerset monad `𝒫` (`powersetMonad`), the free monoid monad `Mon` (`monMonad`,
  isomorphic to Mathlib's `MonCat.adj.toMonad`), and the genuine Beck distributive law
  `monPowersetDistLaw : Mon ∘ 𝒫 ⇒ 𝒫 ∘ Mon` implementing pointwise product of subsets of words,
  together with the natural interpretation transformation on the positive (disjunctive) fragment.
-/

public section

namespace Papers.arxiv_1610_02247

open CategoryTheory

universe v u

private lemma monad_unit_nat {C : Type u} [Category.{v} C] (M : CategoryTheory.Monad C)
    {X Y : C} (f : X ⟶ Y) : f ≫ M.η.app Y = M.η.app X ≫ M.map f :=
  M.η.naturality f

private lemma monad_mu_nat {C : Type u} [Category.{v} C] (M : CategoryTheory.Monad C)
    {X Y : C} (f : X ⟶ Y) : M.map (M.map f) ≫ M.μ.app Y = M.μ.app X ≫ M.map f :=
  M.μ.naturality f

/-! ## Beck Distributive Laws and Composite Monads -/

/-- A Beck distributive law `δ : T ∘ S ⇒ S ∘ T` between two monads `S` and `T` on a category `C`.
In the notation of `arXiv:1610.02247`, `S` plays the role of the collection monad and `T` plays
the role of the computational calculus monad (`main.tex:65-67`, `main.tex:345-346`). -/
@[ext]
structure BeckDistributiveLaw {C : Type u} [Category.{v} C]
    (S T : CategoryTheory.Monad C) where
  /-- The underlying natural transformation `T ∘ S ⇒ S ∘ T` (written in diagrammatic
  composition `S.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor ⋙ S.toFunctor`). -/
  app : (S.toFunctor ⋙ T.toFunctor) ⟶ (T.toFunctor ⋙ S.toFunctor)
  /-- Compatibility with the unit of `T`: `δ ∘ ηᵀ_S = S(ηᵀ)`. -/
  unit_right (X : C) :
      T.η.app (S.obj X) ≫ app.app X = S.map (T.η.app X)
  /-- Compatibility with the unit of `S`: `δ ∘ T(ηˢ) = ηˢ_T`. -/
  unit_left (X : C) :
      T.map (S.η.app X) ≫ app.app X = S.η.app (T.obj X)
  /-- Compatibility with the multiplication of `T`. -/
  mul_right (X : C) :
      T.μ.app (S.obj X) ≫ app.app X =
        T.map (app.app X) ≫ app.app (T.obj X) ≫ S.map (T.μ.app X)
  /-- Compatibility with the multiplication of `S`. -/
  mul_left (X : C) :
      T.map (S.μ.app X) ≫ app.app X =
        app.app (S.obj X) ≫ S.map (app.app X) ≫ S.μ.app (T.obj X)

namespace BeckDistributiveLaw

variable {C : Type u} [Category.{v} C] {S T : CategoryTheory.Monad C}

/-- Naturality of a Beck distributive law at a morphism `f : X ⟶ Y`. -/
lemma naturality (δ : BeckDistributiveLaw S T) {X Y : C} (f : X ⟶ Y) :
    T.map (S.map f) ≫ δ.app.app Y = δ.app.app X ≫ S.map (T.map f) :=
  δ.app.naturality f

/-- The composite monad `S ∘ T` induced by a Beck distributive law `δ : T ∘ S ⇒ S ∘ T`.
In Mathlib's diagrammatic functor composition, `T.toFunctor ⋙ S.toFunctor` applies `T` first
and `S` second, corresponding to `S ∘ T` in mathematical notation (`main.tex:61`). -/
@[expose]
def compositeMonad (δ : BeckDistributiveLaw S T) : CategoryTheory.Monad C where
  toFunctor := T.toFunctor ⋙ S.toFunctor
  η :=
    { app := fun X => T.η.app X ≫ S.η.app (T.obj X)
      naturality := fun X Y f => by
        dsimp
        rw [Category.assoc, ← monad_unit_nat S (T.map f), ← Category.assoc,
          monad_unit_nat T f, Category.assoc] }
  μ :=
    { app := fun X =>
        S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)
      naturality := fun X Y f => by
        dsimp
        have hnat1 :
            S.map (T.map (S.map (T.map f))) ≫ S.map (δ.app.app (T.obj Y)) =
              S.map (δ.app.app (T.obj X)) ≫ S.map (S.map (T.map (T.map f))) := by
          rw [← S.map_comp, ← S.map_comp, δ.naturality (T.map f)]
        have hnat2 :
            S.map (S.map (T.map (T.map f))) ≫ S.μ.app (T.obj (T.obj Y)) =
              S.μ.app (T.obj (T.obj X)) ≫ S.map (T.map (T.map f)) :=
          monad_mu_nat S (T.map (T.map f))
        have hnat3 :
            S.map (T.map (T.map f)) ≫ S.map (T.μ.app Y) =
              S.map (T.μ.app X) ≫ S.map (T.map f) := by
          rw [← S.map_comp, ← S.map_comp, monad_mu_nat T f]
        calc
          S.map (T.map (S.map (T.map f))) ≫
              (S.map (δ.app.app (T.obj Y)) ≫ S.μ.app (T.obj (T.obj Y)) ≫ S.map (T.μ.app Y))
            = (S.map (T.map (S.map (T.map f))) ≫ S.map (δ.app.app (T.obj Y))) ≫
                S.μ.app (T.obj (T.obj Y)) ≫ S.map (T.μ.app Y) := by
              simp only [Category.assoc]
          _ = S.map (δ.app.app (T.obj X)) ≫
                (S.map (S.map (T.map (T.map f))) ≫ S.μ.app (T.obj (T.obj Y))) ≫
                S.map (T.μ.app Y) := by
              rw [hnat1]
              simp only [Category.assoc]
          _ = S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫
                (S.map (T.map (T.map f)) ≫ S.map (T.μ.app Y)) := by
              rw [hnat2]
              simp only [Category.assoc]
          _ = (S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)) ≫
                S.map (T.map f) := by
              rw [hnat3]
              simp only [Category.assoc] }
  left_unit X := by
    dsimp
    have h1 :
        S.η.app (T.obj (S.obj (T.obj X))) ≫ S.map (δ.app.app (T.obj X)) =
          δ.app.app (T.obj X) ≫ S.η.app (S.obj (T.obj (T.obj X))) :=
      (monad_unit_nat S (δ.app.app (T.obj X))).symm
    have hS : S.η.app (S.obj (T.obj (T.obj X))) ≫ S.μ.app (T.obj (T.obj X)) =
        𝟙 (S.obj (T.obj (T.obj X))) := S.left_unit (T.obj (T.obj X))
    have hT : T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) := T.left_unit X
    calc
      (T.η.app (S.obj (T.obj X)) ≫ S.η.app (T.obj (S.obj (T.obj X)))) ≫
          S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)
        = T.η.app (S.obj (T.obj X)) ≫
            (S.η.app (T.obj (S.obj (T.obj X))) ≫ S.map (δ.app.app (T.obj X))) ≫
            S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
          simp only [Category.assoc]
      _ = (T.η.app (S.obj (T.obj X)) ≫ δ.app.app (T.obj X)) ≫
            (S.η.app (S.obj (T.obj (T.obj X))) ≫ S.μ.app (T.obj (T.obj X))) ≫
            S.map (T.μ.app X) := by
          rw [h1]
          simp only [Category.assoc]
      _ = S.map (T.η.app (T.obj X)) ≫ S.map (T.μ.app X) := by
          rw [δ.unit_right (T.obj X), hS]
          dsimp only [CategoryTheory.Functor.comp_obj]
          exact congrArg (S.map (T.η.app (T.obj X)) ≫ ·) (Category.id_comp (S.map (T.μ.app X)))
      _ = 𝟙 (S.obj (T.obj X)) := by
          rw [← S.map_comp, hT]
          exact S.map_id (T.obj X)
  right_unit X := by
    dsimp
    have h1 :
        T.map (T.η.app X ≫ S.η.app (T.obj X)) ≫ δ.app.app (T.obj X) =
          T.map (T.η.app X) ≫ S.η.app (T.obj (T.obj X)) := by
      rw [T.map_comp, Category.assoc, δ.unit_left (T.obj X)]
    have hS : S.map (S.η.app (T.obj (T.obj X))) ≫ S.μ.app (T.obj (T.obj X)) =
        𝟙 (S.obj (T.obj (T.obj X))) := S.right_unit (T.obj (T.obj X))
    have hT : T.map (T.η.app X) ≫ T.μ.app X = 𝟙 (T.obj X) := T.right_unit X
    calc
      S.map (T.map (T.η.app X ≫ S.η.app (T.obj X))) ≫
          S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)
        = S.map (T.map (T.η.app X ≫ S.η.app (T.obj X)) ≫ δ.app.app (T.obj X)) ≫
            S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
          rw [← S.map_comp_assoc]
      _ = S.map (T.map (T.η.app X)) ≫ (S.map (S.η.app (T.obj (T.obj X))) ≫
            S.μ.app (T.obj (T.obj X))) ≫ S.map (T.μ.app X) := by
          rw [h1, S.map_comp]
          simp only [Category.assoc]
      _ = S.map (T.map (T.η.app X)) ≫ S.map (T.μ.app X) := by
          rw [hS]
          simp only [Category.id_comp]
      _ = 𝟙 (S.obj (T.obj X)) := by
          rw [← S.map_comp, hT]
          exact S.map_id (T.obj X)
  assoc X := by
    dsimp
    have h_step1 :
        T.map (S.map (δ.app.app (T.obj X))) ≫ δ.app.app (S.obj (T.obj (T.obj X))) =
          δ.app.app (T.obj (S.obj (T.obj X))) ≫ S.map (T.map (δ.app.app (T.obj X))) :=
      δ.naturality (δ.app.app (T.obj X))
    have h_step2 :
        T.map (S.μ.app (T.obj (T.obj X))) ≫ δ.app.app (T.obj (T.obj X)) =
          δ.app.app (S.obj (T.obj (T.obj X))) ≫ S.map (δ.app.app (T.obj (T.obj X))) ≫
            S.μ.app (T.obj (T.obj (T.obj X))) :=
      δ.mul_left (T.obj (T.obj X))
    have h_step3 :
        T.map (S.map (T.μ.app X)) ≫ δ.app.app (T.obj X) =
          δ.app.app (T.obj (T.obj X)) ≫ S.map (T.map (T.μ.app X)) :=
      δ.naturality (T.μ.app X)
    have h_lhs :
        S.map (T.map (S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫
            S.map (T.μ.app X))) ≫
          S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) =
        S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
          S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
          S.map (S.map (δ.app.app (T.obj (T.obj X)))) ≫
          S.map (S.μ.app (T.obj (T.obj (T.obj X)))) ≫
          S.μ.app (T.obj (T.obj (T.obj X))) ≫
          S.map (T.map (T.μ.app X)) ≫ S.map (T.μ.app X) := by
      have h_inner :
          T.map (S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫
              S.map (T.μ.app X)) ≫ δ.app.app (T.obj X) =
          δ.app.app (T.obj (S.obj (T.obj X))) ≫
            S.map (T.map (δ.app.app (T.obj X))) ≫
            S.map (δ.app.app (T.obj (T.obj X))) ≫
            S.μ.app (T.obj (T.obj (T.obj X))) ≫
            S.map (T.map (T.μ.app X)) := by
        calc
          T.map (S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫
              S.map (T.μ.app X)) ≫ δ.app.app (T.obj X)
            = T.map (S.map (δ.app.app (T.obj X))) ≫
                T.map (S.μ.app (T.obj (T.obj X))) ≫
                (T.map (S.map (T.μ.app X)) ≫ δ.app.app (T.obj X)) := by
              simp only [T.map_comp, Category.assoc]
          _ = T.map (S.map (δ.app.app (T.obj X))) ≫
                (T.map (S.μ.app (T.obj (T.obj X))) ≫ δ.app.app (T.obj (T.obj X))) ≫
                S.map (T.map (T.μ.app X)) := by
              rw [h_step3]
              simp only [Category.assoc]
          _ = (T.map (S.map (δ.app.app (T.obj X))) ≫ δ.app.app (S.obj (T.obj (T.obj X)))) ≫
                S.map (δ.app.app (T.obj (T.obj X))) ≫
                S.μ.app (T.obj (T.obj (T.obj X))) ≫
                S.map (T.map (T.μ.app X)) := by
              rw [h_step2]
              simp only [Category.assoc]
          _ = δ.app.app (T.obj (S.obj (T.obj X))) ≫
                S.map (T.map (δ.app.app (T.obj X))) ≫
                S.map (δ.app.app (T.obj (T.obj X))) ≫
                S.μ.app (T.obj (T.obj (T.obj X))) ≫
                S.map (T.map (T.μ.app X)) := by
              rw [h_step1]
              simp only [Category.assoc]
      have hmu1 :
          S.map (S.map (T.map (T.μ.app X))) ≫ S.μ.app (T.obj (T.obj X)) =
            S.μ.app (T.obj (T.obj (T.obj X))) ≫ S.map (T.map (T.μ.app X)) :=
        monad_mu_nat S (T.map (T.μ.app X))
      calc
        S.map (T.map (S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫
            S.map (T.μ.app X))) ≫
          S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)
          = S.map (T.map (S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫
              S.map (T.μ.app X)) ≫ δ.app.app (T.obj X)) ≫
              S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
            rw [← S.map_comp_assoc]
        _ = S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
              S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
              S.map (S.map (δ.app.app (T.obj (T.obj X)))) ≫
              S.map (S.μ.app (T.obj (T.obj (T.obj X)))) ≫
              (S.map (S.map (T.map (T.μ.app X))) ≫ S.μ.app (T.obj (T.obj X))) ≫
              S.map (T.μ.app X) := by
            rw [h_inner]
            simp only [S.map_comp, Category.assoc]
        _ = S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
              S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
              S.map (S.map (δ.app.app (T.obj (T.obj X)))) ≫
              S.map (S.μ.app (T.obj (T.obj (T.obj X)))) ≫
              S.μ.app (T.obj (T.obj (T.obj X))) ≫
              S.map (T.map (T.μ.app X)) ≫ S.map (T.μ.app X) := by
            rw [hmu1]
            simp only [Category.assoc]
    have h_rhs :
        (S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
            S.μ.app (T.obj (T.obj (S.obj (T.obj X)))) ≫ S.map (T.μ.app (S.obj (T.obj X)))) ≫
          S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) =
        S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
          S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
          S.map (S.map (δ.app.app (T.obj (T.obj X)))) ≫
          S.μ.app (S.obj (T.obj (T.obj (T.obj X)))) ≫
          S.μ.app (T.obj (T.obj (T.obj X))) ≫
          S.map (T.μ.app (T.obj X)) ≫ S.map (T.μ.app X) := by
      have h_mul_r :
          S.map (T.μ.app (S.obj (T.obj X))) ≫ S.map (δ.app.app (T.obj X)) =
            S.map (T.map (δ.app.app (T.obj X))) ≫ S.map (δ.app.app (T.obj (T.obj X))) ≫
              S.map (S.map (T.μ.app (T.obj X))) := by
        rw [← S.map_comp, δ.mul_right (T.obj X), S.map_comp, S.map_comp]
      have hmu_a :
          S.μ.app (T.obj (T.obj (S.obj (T.obj X)))) ≫ S.map (T.map (δ.app.app (T.obj X))) =
            S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
              S.μ.app (T.obj (S.obj (T.obj (T.obj X)))) :=
        (monad_mu_nat S (T.map (δ.app.app (T.obj X)))).symm
      have hmu_b :
          S.map (S.map (T.μ.app (T.obj X))) ≫ S.μ.app (T.obj (T.obj X)) =
            S.μ.app (T.obj (T.obj (T.obj X))) ≫ S.map (T.μ.app (T.obj X)) :=
        monad_mu_nat S (T.μ.app (T.obj X))
      have hmu_c :
          S.μ.app (T.obj (S.obj (T.obj (T.obj X)))) ≫ S.map (δ.app.app (T.obj (T.obj X))) =
            S.map (S.map (δ.app.app (T.obj (T.obj X)))) ≫
              S.μ.app (S.obj (T.obj (T.obj (T.obj X)))) :=
        (monad_mu_nat S (δ.app.app (T.obj (T.obj X)))).symm
      calc
        (S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
            S.μ.app (T.obj (T.obj (S.obj (T.obj X)))) ≫ S.map (T.μ.app (S.obj (T.obj X)))) ≫
          S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)
          = S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
              S.μ.app (T.obj (T.obj (S.obj (T.obj X)))) ≫
              (S.map (T.μ.app (S.obj (T.obj X))) ≫ S.map (δ.app.app (T.obj X))) ≫
              S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
            simp only [Category.assoc]
        _ = S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
              (S.μ.app (T.obj (T.obj (S.obj (T.obj X)))) ≫
                S.map (T.map (δ.app.app (T.obj X)))) ≫
              S.map (δ.app.app (T.obj (T.obj X))) ≫
              (S.map (S.map (T.μ.app (T.obj X))) ≫ S.μ.app (T.obj (T.obj X))) ≫
              S.map (T.μ.app X) := by
            rw [h_mul_r]
            simp only [Category.assoc]
        _ = S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
              S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
              (S.μ.app (T.obj (S.obj (T.obj (T.obj X)))) ≫
                S.map (δ.app.app (T.obj (T.obj X)))) ≫
              S.μ.app (T.obj (T.obj (T.obj X))) ≫
              S.map (T.μ.app (T.obj X)) ≫ S.map (T.μ.app X) := by
            rw [hmu_a, hmu_b]
            simp only [Category.assoc]
        _ = S.map (δ.app.app (T.obj (S.obj (T.obj X)))) ≫
              S.map (S.map (T.map (δ.app.app (T.obj X)))) ≫
              S.map (S.map (δ.app.app (T.obj (T.obj X)))) ≫
              S.μ.app (S.obj (T.obj (T.obj (T.obj X)))) ≫
              S.μ.app (T.obj (T.obj (T.obj X))) ≫
              S.map (T.μ.app (T.obj X)) ≫ S.map (T.μ.app X) := by
            rw [hmu_c]
            simp only [Category.assoc]
    rw [h_lhs, h_rhs]
    have hS : S.map (S.μ.app (T.obj (T.obj (T.obj X)))) ≫ S.μ.app (T.obj (T.obj (T.obj X))) =
        S.μ.app (S.obj (T.obj (T.obj (T.obj X)))) ≫ S.μ.app (T.obj (T.obj (T.obj X))) :=
      S.assoc (T.obj (T.obj (T.obj X)))
    have hT : S.map (T.map (T.μ.app X)) ≫ S.map (T.μ.app X) =
        S.map (T.μ.app (T.obj X)) ≫ S.map (T.μ.app X) := by
      rw [← S.map_comp, ← S.map_comp, T.assoc X]
    simp only [reassoc_of% hS, hT]

/-- Canonical monad morphism `S ⟶ S ∘ T` given by `S(ηᵀ)`. -/
def inl (δ : BeckDistributiveLaw S T) : S ⟶ δ.compositeMonad where
  app X := S.map (T.η.app X)
  naturality X Y f := by
    dsimp [compositeMonad]
    rw [← S.map_comp, ← S.map_comp, monad_unit_nat T f]
  app_η X := by
    dsimp [compositeMonad]
    exact (monad_unit_nat S (T.η.app X)).symm
  app_μ X := by
    dsimp [compositeMonad]
    have h1 :
        S.map (S.map (T.η.app X)) ≫ S.map (T.η.app (S.obj (T.obj X))) ≫
            S.map (δ.app.app (T.obj X)) =
          S.map (S.map (T.η.app X)) ≫ S.map (S.map (T.η.app (T.obj X))) := by
      rw [← S.map_comp, δ.unit_right (T.obj X)]
    have hT : T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) := T.left_unit X
    calc
      S.μ.app X ≫ S.map (T.η.app X)
        = S.map (S.map (T.η.app X)) ≫ S.μ.app (T.obj X) :=
          (monad_mu_nat S (T.η.app X)).symm
      _ = S.map (S.map (T.η.app X)) ≫
            (S.map (S.map (T.η.app (T.obj X))) ≫ S.μ.app (T.obj (T.obj X))) ≫
            S.map (T.μ.app X) := by
          rw [monad_mu_nat S (T.η.app (T.obj X)), Category.assoc, ← S.map_comp, hT,
            S.map_id (T.obj X)]
          dsimp only [CategoryTheory.Functor.id_obj]
          rw [Category.comp_id]
      _ = (S.map (S.map (T.η.app X)) ≫ S.map (T.η.app (S.obj (T.obj X))) ≫
            S.map (δ.app.app (T.obj X))) ≫
            S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
          rw [h1]
          simp only [Category.assoc]
      _ = (S.map (S.map (T.η.app X)) ≫ S.map (T.η.app (S.obj (T.obj X)))) ≫
            S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
          simp only [Category.assoc]

/-- Canonical monad morphism `T ⟶ S ∘ T` given by `ηˢ_T`. -/
def inr (δ : BeckDistributiveLaw S T) : T ⟶ δ.compositeMonad where
  app X := S.η.app (T.obj X)
  naturality X Y f := by
    dsimp [compositeMonad]
    exact monad_unit_nat S (T.map f)
  app_η X := rfl
  app_μ X := by
    dsimp [compositeMonad]
    have hunit : S.η.app (S.obj (T.obj (T.obj X))) ≫ S.μ.app (T.obj (T.obj X)) =
        𝟙 (S.obj (T.obj (T.obj X))) := S.left_unit (T.obj (T.obj X))
    have hnat : δ.app.app (T.obj X) ≫ S.η.app (S.obj (T.obj (T.obj X))) =
        S.η.app (T.obj (S.obj (T.obj X))) ≫ S.map (δ.app.app (T.obj X)) :=
      monad_unit_nat S (δ.app.app (T.obj X))
    calc
      T.μ.app X ≫ S.η.app (T.obj X)
        = S.η.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) :=
          monad_unit_nat S (T.μ.app X)
      _ = S.η.app (T.obj (T.obj X)) ≫
            (S.η.app (S.obj (T.obj (T.obj X))) ≫ S.μ.app (T.obj (T.obj X))) ≫
            S.map (T.μ.app X) := by
          rw [hunit, Category.id_comp]
      _ = (T.map (S.η.app (T.obj X)) ≫ δ.app.app (T.obj X)) ≫
            S.η.app (S.obj (T.obj (T.obj X))) ≫ S.μ.app (T.obj (T.obj X)) ≫
            S.map (T.μ.app X) := by
          rw [δ.unit_left (T.obj X)]
          simp only [Category.assoc]
      _ = (T.map (S.η.app (T.obj X)) ≫ S.η.app (T.obj (S.obj (T.obj X)))) ≫
            S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) := by
          rw [Category.assoc, reassoc_of% hnat]
          simp only [Category.assoc]

end BeckDistributiveLaw

/-! ## Coproduct of Monads, Interpretation, and Section-Retraction Theorem -/

/-- A coproduct (free product) `S + T` of two monads `S` and `T` in `CategoryTheory.Monad C`,
capturing the monad `Form = BoolAlg + Calc` (`main.tex:59`, `main.tex:337`, `main.tex:490`). -/
structure MonadCoproduct {C : Type u} [Category.{v} C]
    (S T : CategoryTheory.Monad C) where
  /-- The coproduct monad `S + T`. -/
  coprod : CategoryTheory.Monad C
  /-- Left monad coprojection `ι_S : S ⟶ S + T`. -/
  inl : S ⟶ coprod
  /-- Right monad coprojection `ι_T : T ⟶ S + T`. -/
  inr : T ⟶ coprod
  /-- Universal cocone eliminator for any monad `M` equipped with monad morphisms from `S`
  and `T`. -/
  desc {M : CategoryTheory.Monad C} (f : S ⟶ M) (g : T ⟶ M) : coprod ⟶ M
  /-- Left universal equation `ι_S ≫ desc f g = f`. -/
  fac_left {M : CategoryTheory.Monad C} (f : S ⟶ M) (g : T ⟶ M) :
      inl ≫ desc f g = f
  /-- Right universal equation `ι_T ≫ desc f g = g`. -/
  fac_right {M : CategoryTheory.Monad C} (f : S ⟶ M) (g : T ⟶ M) :
      inr ≫ desc f g = g
  /-- Uniqueness of the induced monad morphism. -/
  uniq {M : CategoryTheory.Monad C} (f : S ⟶ M) (g : T ⟶ M) (h : coprod ⟶ M)
      (hl : inl ≫ h = f) (hr : inr ≫ h = g) : h = desc f g

namespace MonadCoproduct

variable {C : Type u} [Category.{v} C] {S T : CategoryTheory.Monad C}

/-- The canonical interpretation monad morphism `⟦-⟧ : S + T ⟶ S ∘ T` induced by a Beck
distributive law `δ : T ∘ S ⇒ S ∘ T` (`main.tex:63-67`, `main.tex:347-349`,
`main.tex:488-490`). -/
def interp (P : MonadCoproduct S T) (δ : BeckDistributiveLaw S T) :
    P.coprod ⟶ δ.compositeMonad :=
  P.desc δ.inl δ.inr

/-- The canonical section natural transformation `σ : S ∘ T ⇒ S + T` embedding `(S ∘ T)(X)` into
`(S + T)(X)` by applying `ι_T` inside `S`, then `ι_S`, then multiplying in `S + T`
(`main.tex:491`). -/
def sectionTrans (P : MonadCoproduct S T) :
    (T.toFunctor ⋙ S.toFunctor) ⟶ P.coprod.toFunctor where
  app X := S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫ P.coprod.μ.app X
  naturality X Y f := by
    dsimp
    have h1 :
        S.map (T.map f) ≫ S.map (P.inr.app Y) = S.map (P.inr.app X) ≫ S.map (P.coprod.map f) := by
      rw [← S.map_comp, ← S.map_comp, P.inr.toNatTrans.naturality f]
    have h2 :
        S.map (P.coprod.map f) ≫ P.inl.app (P.coprod.obj Y) =
          P.inl.app (P.coprod.obj X) ≫ P.coprod.map (P.coprod.map f) :=
      P.inl.toNatTrans.naturality (P.coprod.map f)
    have h3 :
        P.coprod.map (P.coprod.map f) ≫ P.coprod.μ.app Y =
          P.coprod.μ.app X ≫ P.coprod.map f :=
      monad_mu_nat P.coprod f
    calc
      S.map (T.map f) ≫ S.map (P.inr.app Y) ≫ P.inl.app (P.coprod.obj Y) ≫ P.coprod.μ.app Y
        = (S.map (T.map f) ≫ S.map (P.inr.app Y)) ≫
            P.inl.app (P.coprod.obj Y) ≫ P.coprod.μ.app Y := by
          simp only [Category.assoc]
      _ = S.map (P.inr.app X) ≫ (S.map (P.coprod.map f) ≫ P.inl.app (P.coprod.obj Y)) ≫
            P.coprod.μ.app Y := by
          rw [h1]
          simp only [Category.assoc]
      _ = S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫
            (P.coprod.map (P.coprod.map f) ≫ P.coprod.μ.app Y) := by
          rw [h2]
          simp only [Category.assoc]
      _ = (S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫ P.coprod.μ.app X) ≫
            P.coprod.map f := by
          rw [h3]
          simp only [Category.assoc]

/-- **Section-Retraction Theorem (`main.tex:491`)**: Restricting the interpretation morphism
`⟦-⟧ : S + T ⟶ S ∘ T` along the canonical embedding `σ : S ∘ T ⇒ S + T` yields the identity
natural transformation `𝟙 (S ∘ T)`. -/
theorem sectionTrans_comp_interp (P : MonadCoproduct S T) (δ : BeckDistributiveLaw S T) :
    P.sectionTrans ≫ (P.interp δ).toNatTrans = 𝟙 (T.toFunctor ⋙ S.toFunctor) := by
  ext X
  change (S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫ P.coprod.μ.app X) ≫
      (P.desc δ.inl δ.inr).app X = 𝟙 (δ.compositeMonad.obj X)
  have hinl : ∀ Y, P.inl.app Y ≫ (P.desc δ.inl δ.inr).app Y = δ.inl.app Y := fun Y => by
    have h := congrArg (fun m : S ⟶ δ.compositeMonad => m.app Y) (P.fac_left δ.inl δ.inr)
    simpa only [MonadHom.comp_toNatTrans, NatTrans.comp_app] using h
  have hinr : ∀ Y, P.inr.app Y ≫ (P.desc δ.inl δ.inr).app Y = δ.inr.app Y := fun Y => by
    have h := congrArg (fun m : T ⟶ δ.compositeMonad => m.app Y) (P.fac_right δ.inl δ.inr)
    simpa only [MonadHom.comp_toNatTrans, NatTrans.comp_app] using h
  have hμ :
      P.coprod.μ.app X ≫ (P.desc δ.inl δ.inr).app X =
        (P.coprod.map ((P.desc δ.inl δ.inr).app X) ≫
          (P.desc δ.inl δ.inr).app (δ.compositeMonad.obj X)) ≫
        δ.compositeMonad.μ.app X :=
    (P.desc δ.inl δ.inr).app_μ X
  have hnat_inl :
      P.inl.app (P.coprod.obj X) ≫ P.coprod.map ((P.desc δ.inl δ.inr).app X) =
        S.map ((P.desc δ.inl δ.inr).app X) ≫ P.inl.app (δ.compositeMonad.obj X) :=
    (P.inl.toNatTrans.naturality ((P.desc δ.inl δ.inr).app X)).symm
  have hS : S.map (S.η.app (T.obj X)) ≫ S.μ.app (T.obj X) = 𝟙 (S.obj (T.obj X)) :=
    S.right_unit (T.obj X)
  have hT : T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) := T.left_unit X
  have hstep :
      P.inl.app (δ.compositeMonad.obj X) ≫
          (P.desc δ.inl δ.inr).app (δ.compositeMonad.obj X) ≫ δ.compositeMonad.μ.app X =
        δ.inl.app (δ.compositeMonad.obj X) ≫ δ.compositeMonad.μ.app X := by
    rw [← Category.assoc, hinl (δ.compositeMonad.obj X)]
  have hLHS :
      (S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫ P.coprod.μ.app X) ≫
          (P.desc δ.inl δ.inr).app X =
        S.map (δ.inr.app X) ≫ δ.inl.app (δ.compositeMonad.obj X) ≫ δ.compositeMonad.μ.app X := by
    calc
      (S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫ P.coprod.μ.app X) ≫
          (P.desc δ.inl δ.inr).app X
        = S.map (P.inr.app X) ≫ P.inl.app (P.coprod.obj X) ≫
            (P.coprod.μ.app X ≫ (P.desc δ.inl δ.inr).app X) := by
          simp only [Category.assoc]
      _ = S.map (P.inr.app X) ≫
            (P.inl.app (P.coprod.obj X) ≫ P.coprod.map ((P.desc δ.inl δ.inr).app X)) ≫
            (P.desc δ.inl δ.inr).app (δ.compositeMonad.obj X) ≫ δ.compositeMonad.μ.app X := by
          rw [hμ]
          simp only [Category.assoc]
      _ = (S.map (P.inr.app X) ≫ S.map ((P.desc δ.inl δ.inr).app X)) ≫
            (P.inl.app (δ.compositeMonad.obj X) ≫
              (P.desc δ.inl δ.inr).app (δ.compositeMonad.obj X) ≫ δ.compositeMonad.μ.app X) := by
          rw [hnat_inl]
          simp only [Category.assoc]
      _ = S.map (δ.inr.app X) ≫ δ.inl.app (δ.compositeMonad.obj X) ≫
            δ.compositeMonad.μ.app X := by
          rw [← S.map_comp, hinr X, hstep]
  rw [hLHS]
  change S.map (S.η.app (T.obj X)) ≫
      S.map (T.η.app (S.obj (T.obj X))) ≫
      S.map (δ.app.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X) =
    𝟙 (S.obj (T.obj X))
  rw [← Category.assoc (S.map (T.η.app (S.obj (T.obj X)))), ← S.map_comp, δ.unit_right (T.obj X)]
  rw [← Category.assoc (S.map (S.map (T.η.app (T.obj X)))), monad_mu_nat S (T.η.app (T.obj X))]
  dsimp only [CategoryTheory.Functor.id_obj]
  rw [← Category.assoc, ← Category.assoc, hS, Category.id_comp, ← S.map_comp, hT]
  exact S.map_id (T.obj X)

end MonadCoproduct

/-! ## Retractions in `Cat` vs. Fullness (`main.tex:491`) -/

/-- If a functor `F : A ⥤ B` has a strict section `G : B ⥤ A` (`G ⋙ F = 𝟭 B`), then `F` is
surjective on objects and globally surjective on morphisms. -/
theorem functor_surjective_of_section {A B : Type u} [Category.{v} A] [Category.{v} B]
    (F : A ⥤ B) (G : B ⥤ A) (hsec : G ⋙ F = 𝟭 B) :
    (∀ b : B, ∃ a : A, F.obj a = b) ∧
    (∀ {b₁ b₂ : B} (g : b₁ ⟶ b₂),
      ∃ (a₁ a₂ : A) (f : a₁ ⟶ a₂) (h₁ : F.obj a₁ = b₁) (h₂ : F.obj a₂ = b₂),
        eqToHom h₁.symm ≫ F.map f ≫ eqToHom h₂ = g) := by
  refine ⟨fun b => ⟨G.obj b, CategoryTheory.Functor.congr_obj hsec b⟩, ?_⟩
  intro b₁ b₂ g
  refine ⟨G.obj b₁, G.obj b₂, G.map g,
    CategoryTheory.Functor.congr_obj hsec b₁,
    CategoryTheory.Functor.congr_obj hsec b₂, ?_⟩
  have hmap := CategoryTheory.Functor.congr_hom hsec g
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hmap
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-- Auxiliary 3-object category with one non-identity morphism `x₁ ⟶ y` and an isolated object
`x₂`, used to separate having a section (`G ⋙ F = 𝟭 B`) from fullness (`F.Full`). -/
inductive ThreeObj : Type
  | x₁
  | x₂
  | y
  deriving DecidableEq

/-- Morphisms in `ThreeObj`: identities plus one arrow `x₁ ⟶ y`. -/
inductive ThreeHom : ThreeObj → ThreeObj → Type
  | id (a : ThreeObj) : ThreeHom a a
  | edge : ThreeHom .x₁ .y

instance instCategoryThreeObj : Category ThreeObj where
  Hom := ThreeHom
  id := ThreeHom.id
  comp {a b c} f g :=
    match a, b, c, f, g with
    | _, _, _, ThreeHom.id _, g => g
    | _, _, _, f, ThreeHom.id _ => f
  id_comp {a b} f := by cases f <;> rfl
  comp_id {a b} f := by cases f <;> rfl
  assoc {a b c d} f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Auxiliary 2-object arrow category `{src ⟶ dst}`. -/
inductive ArrowObj : Type
  | src
  | dst
  deriving DecidableEq

/-- Morphisms in `ArrowObj`: identities plus `src ⟶ dst`. -/
inductive ArrowHom : ArrowObj → ArrowObj → Type
  | id (a : ArrowObj) : ArrowHom a a
  | arr : ArrowHom .src .dst

instance instCategoryArrowObj : Category ArrowObj where
  Hom := ArrowHom
  id := ArrowHom.id
  comp {a b c} f g :=
    match a, b, c, f, g with
    | _, _, _, ArrowHom.id _, g => g
    | _, _, _, f, ArrowHom.id _ => f
  id_comp {a b} f := by cases f <;> rfl
  comp_id {a b} f := by cases f <;> rfl
  assoc {a b c d} f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- **Counterexample (`main.tex:491`)**: A functor `F : A ⥤ B` that restricts to the identity along
a section `G : B ⥤ A` (`G ⋙ F = 𝟭 B`) need **not** be full. Here `F(x₂) = src` and `F(y) = dst`,
so `Hom_B(F(x₂), F(y))` is inhabited while `Hom_A(x₂, y)` is empty. -/
theorem retraction_not_full :
    ∃ (A B : Cat.{0, 0}) (F : A ⥤ B) (G : B ⥤ A),
      G ⋙ F = 𝟭 B ∧ ¬ F.Full := by
  let F : ThreeObj ⥤ ArrowObj :=
    { obj := fun a => match a with | .x₁ => .src | .x₂ => .src | .y => .dst
      map := fun {a b} f =>
        match a, b, f with
        | .x₁, .x₁, .id _ => .id .src
        | .x₂, .x₂, .id _ => .id .src
        | .y, .y, .id _ => .id .dst
        | .x₁, .y, .edge => .arr
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a b c} f g => by
        cases f <;> cases g
        · cases a <;> rfl
        · rfl
        · rfl }
  let G : ArrowObj ⥤ ThreeObj :=
    { obj := fun b => match b with | .src => .x₁ | .dst => .y
      map := fun {a b} f =>
        match a, b, f with
        | .src, .src, .id _ => .id .x₁
        | .dst, .dst, .id _ => .id .y
        | .src, .dst, .arr => .edge
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a b c} f g => by
        cases f <;> cases g
        · cases a <;> rfl
        · rfl
        · rfl }
  refine ⟨Cat.of ThreeObj, Cat.of ArrowObj, F, G, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun a => by cases a <;> rfl) ?_
    intro a b f
    cases f
    · cases a <;> rfl
    · rfl
  · intro hfull
    rcases hfull.map_surjective (X := ThreeObj.x₂) (Y := ThreeObj.y) ArrowHom.arr with ⟨f, _⟩
    cases f

/-! ## Covariant Powerset Monad `𝒫`, Free Monoid Monad `Mon`, and `δ : Mon ∘ 𝒫 ⇒ 𝒫 ∘ Mon` -/

/-- The covariant powerset monad `𝒫` on `Type u` sending `X` to `Set X`, with unit `x ↦ {x}`
and multiplication `⋃₀` (`sUnion`). -/
@[expose]
def powersetMonad : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj := fun X => Set X
      map := fun f => TypeCat.ofHom (Set.image f)
      map_id := fun X => by
        ext s x
        change x ∈ (id '' s) ↔ x ∈ s
        rw [Set.image_id]
      map_comp := fun f g => by
        ext s z
        change z ∈ (g ∘ f) '' s ↔ z ∈ g '' (f '' s)
        rw [Set.image_comp] }
  η :=
    { app := fun X => TypeCat.ofHom (fun x : X => ({x} : Set X))
      naturality := fun X Y f => by
        ext x y
        change y ∈ ({f x} : Set Y) ↔ y ∈ f '' {x}
        rw [Set.image_singleton] }
  μ :=
    { app := fun X => TypeCat.ofHom (Set.sUnion : Set (Set X) → Set X)
      naturality := fun X Y f => by
        ext 𝒜 y
        change y ∈ ⋃₀ (Set.image f '' 𝒜) ↔ y ∈ f '' (⋃₀ 𝒜)
        simp only [Set.mem_sUnion, Set.mem_image]
        constructor
        · rintro ⟨B, ⟨A, hA, rfl⟩, ⟨x, hx, rfl⟩⟩
          exact ⟨x, ⟨A, hA, hx⟩, rfl⟩
        · rintro ⟨x, ⟨A, hA, hx⟩, rfl⟩
          exact ⟨f '' A, ⟨A, hA, rfl⟩, ⟨x, hx, rfl⟩⟩ }
  assoc X := by
    ext 𝒜 x
    change x ∈ ⋃₀ (Set.sUnion '' 𝒜) ↔ x ∈ ⋃₀ (⋃₀ 𝒜)
    simp only [Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨B, ⟨𝒞, h𝒞, rfl⟩, ⟨A, hA, hx⟩⟩
      exact ⟨A, ⟨𝒞, h𝒞, hA⟩, hx⟩
    · rintro ⟨A, ⟨𝒞, h𝒞, hA⟩, hx⟩
      exact ⟨⋃₀ 𝒞, ⟨𝒞, h𝒞, rfl⟩, ⟨A, hA, hx⟩⟩
  left_unit X := by
    ext A x
    change x ∈ ⋃₀ ({A} : Set (Set X)) ↔ x ∈ A
    rw [Set.sUnion_singleton]
  right_unit X := by
    ext A x
    change x ∈ ⋃₀ ((fun y : X => ({y} : Set X)) '' A) ↔ x ∈ A
    simp only [Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨B, ⟨y, hy, rfl⟩, hxy⟩
      simpa only [Set.mem_singleton_iff] using hxy ▸ hy
    · intro hx; exact ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩

/-- The free monoid monad `Mon` on `Type u` sending `X` to `FreeMonoid X` (`main.tex:281-282`). -/
@[expose]
def monMonad : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj := fun X => FreeMonoid X
      map := fun f => TypeCat.ofHom (FreeMonoid.map f)
      map_id := fun X => by
        apply ConcreteCategory.hom_ext
        intro w
        exact DFunLike.congr_fun FreeMonoid.map_id w
      map_comp := fun f g => by
        apply ConcreteCategory.hom_ext
        intro w
        exact DFunLike.congr_fun (FreeMonoid.map_comp g f) w }
  η :=
    { app := fun X => TypeCat.ofHom (FreeMonoid.of : X → FreeMonoid X)
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x
        exact (FreeMonoid.map_of f x).symm }
  μ :=
    { app := fun X => TypeCat.ofHom (FreeMonoid.lift (id : FreeMonoid X → FreeMonoid X))
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro W
        change FreeMonoid.lift id (FreeMonoid.map (FreeMonoid.map f) W) =
          FreeMonoid.map f (FreeMonoid.lift id W)
        induction W using FreeMonoid.inductionOn with
        | one => simp only [map_one]
        | of w => simp only [FreeMonoid.map_of, FreeMonoid.lift_eval_of, id_eq]
        | mul u v ihu ihv => simp only [map_mul, ihu, ihv] }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro W
    change FreeMonoid.lift id (FreeMonoid.map (FreeMonoid.lift id) W) =
      FreeMonoid.lift id (FreeMonoid.lift id W)
    induction W using FreeMonoid.inductionOn with
    | one => simp only [map_one]
    | of w => simp only [FreeMonoid.map_of, FreeMonoid.lift_eval_of, id_eq]
    | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro w
    exact FreeMonoid.lift_eval_of id w
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro w
    change FreeMonoid.lift id (FreeMonoid.map FreeMonoid.of w) = w
    induction w using FreeMonoid.inductionOn with
    | one => simp only [map_one]
    | of x => simp only [FreeMonoid.map_of, FreeMonoid.lift_eval_of, id_eq]
    | mul u v ihu ihv => simp only [map_mul, ihu, ihv]

/-- Canonical monad isomorphism identifying `monMonad` with the monad induced by Mathlib's
free-forgetful adjunction `MonCat.adj : MonCat.free ⊣ forget MonCat` (`main.tex:281-282`). -/
def monMonadIsoAdj : monMonad.{u} ≅ MonCat.adj.{u}.toMonad :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X =>
        { hom := TypeCat.ofHom (X := monMonad.obj X) (Y := MonCat.adj.{u}.toMonad.obj X) id
          inv := TypeCat.ofHom (X := MonCat.adj.{u}.toMonad.obj X) (Y := monMonad.obj X) id
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun {X Y} f => by
        apply ConcreteCategory.hom_ext
        intro w
        rfl))
    (fun X => by
      apply ConcreteCategory.hom_ext
      intro x
      rfl)
    (fun X => by
      apply ConcreteCategory.hom_ext
      intro (W : FreeMonoid (FreeMonoid X))
      change FreeMonoid.lift id W =
        ((MonCat.adj.{u}.counit.app (MonCat.free.obj X)).hom
          (FreeMonoid.map (id : FreeMonoid X → FreeMonoid X) W))
      induction W using FreeMonoid.inductionOn with
      | one =>
        simp only [map_one]
        exact (map_one _).symm
      | of w =>
        simp only [FreeMonoid.lift_eval_of, FreeMonoid.map_of, id_eq]
        rfl
      | mul u v ihu ihv =>
        simp only [map_mul, ihu, ihv]
        exact (map_mul _ _ _).symm)

/-- Pointwise evaluation of a word of subsets `w : FreeMonoid (Set X)` as a subset of
`FreeMonoid X` (`Set.monoid` pointwise multiplication). -/
def monPowersetDistFun {X : Type u} : FreeMonoid (Set X) → Set (FreeMonoid X) :=
  let _ : Monoid (Set (FreeMonoid X)) := Set.monoid
  FreeMonoid.lift (fun A : Set X => FreeMonoid.of '' A)

/-- Evaluation of the empty word of subsets gives the singleton `{1}`. -/
lemma monPowersetDistFun_one {X : Type u} :
    monPowersetDistFun (1 : FreeMonoid (Set X)) = {(1 : FreeMonoid X)} := by
  let _ : Monoid (Set (FreeMonoid X)) := Set.monoid
  change FreeMonoid.lift (fun A : Set X => FreeMonoid.of '' A) 1 = 1
  exact map_one _

/-- Evaluation of a length-1 word of subsets embeds each element as a length-1 word. -/
lemma monPowersetDistFun_of {X : Type u} (A : Set X) :
    monPowersetDistFun (FreeMonoid.of A) = FreeMonoid.of '' A := by
  let _ : Monoid (Set (FreeMonoid X)) := Set.monoid
  exact FreeMonoid.lift_eval_of _ A

/-- Evaluation of a concatenation of words of subsets is the pointwise product of subsets. -/
lemma monPowersetDistFun_mul {X : Type u} (u v : FreeMonoid (Set X)) :
    monPowersetDistFun (u * v) =
      { w | ∃ w₁ ∈ monPowersetDistFun u, ∃ w₂ ∈ monPowersetDistFun v, w₁ * w₂ = w } := by
  let _ : Monoid (Set (FreeMonoid X)) := Set.monoid
  have hmul : monPowersetDistFun (u * v) = monPowersetDistFun u * monPowersetDistFun v :=
    map_mul (FreeMonoid.lift (fun A : Set X => FreeMonoid.of '' A)) u v
  rw [hmul]
  ext w
  simp only [Set.mem_mul, Set.mem_ofPred_eq]

private lemma monPowersetDistFun_map {X Y : Type u} (f : X → Y) (w : FreeMonoid (Set X)) :
    monPowersetDistFun (FreeMonoid.map (Set.image f) w) =
      FreeMonoid.map f '' monPowersetDistFun w := by
  induction w using FreeMonoid.inductionOn with
  | one =>
    simp only [map_one, monPowersetDistFun_one, Set.image_singleton]
  | of A =>
    rw [FreeMonoid.map_of, monPowersetDistFun_of, monPowersetDistFun_of]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨FreeMonoid.of x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w₁, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  | mul u v ihu ihv =>
    rw [map_mul, monPowersetDistFun_mul, monPowersetDistFun_mul, ihu, ihv]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w₁, ⟨u₁, hu₁, rfl⟩, w₂, ⟨u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁ * u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, map_mul _ _ _⟩
    · rintro ⟨u₀, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨FreeMonoid.map f u₁, ⟨u₁, hu₁, rfl⟩, FreeMonoid.map f u₂, ⟨u₂, hu₂, rfl⟩,
        (map_mul _ _ _).symm⟩

private lemma monPowersetDistFun_sUnion {X : Type u} (w : FreeMonoid (Set (Set X))) :
    monPowersetDistFun (FreeMonoid.map Set.sUnion w) =
      ⋃₀ (monPowersetDistFun '' monPowersetDistFun w) := by
  induction w using FreeMonoid.inductionOn with
  | one =>
    simp only [map_one, monPowersetDistFun_one, Set.image_singleton, Set.sUnion_singleton]
  | of 𝒜 =>
    rw [FreeMonoid.map_of, monPowersetDistFun_of, monPowersetDistFun_of]
    ext z
    simp only [Set.mem_image, Set.mem_sUnion]
    constructor
    · rintro ⟨x, ⟨A, hA, hx⟩, rfl⟩
      refine ⟨monPowersetDistFun (FreeMonoid.of A),
        ⟨FreeMonoid.of A, ⟨A, hA, rfl⟩, rfl⟩, ?_⟩
      rw [monPowersetDistFun_of]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨S, ⟨v, ⟨A, hA, rfl⟩, rfl⟩, hz⟩
      rw [monPowersetDistFun_of] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨A, hA, hx⟩, rfl⟩
  | mul u v ihu ihv =>
    rw [map_mul, monPowersetDistFun_mul, ihu, ihv]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_image, monPowersetDistFun_mul]
    constructor
    · rintro ⟨w₁, ⟨S₁, ⟨u₁, hu₁, rfl⟩, hw₁⟩, w₂, ⟨S₂, ⟨u₂, hu₂, rfl⟩, hw₂⟩, rfl⟩
      refine ⟨monPowersetDistFun (u₁ * u₂),
        ⟨u₁ * u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩, ?_⟩
      rw [monPowersetDistFun_mul]
      exact ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    · rintro ⟨S, ⟨w', ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩, hz⟩
      rw [monPowersetDistFun_mul] at hz
      rcases hz with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      exact ⟨w₁, ⟨monPowersetDistFun u₁, ⟨u₁, hu₁, rfl⟩, hw₁⟩,
        w₂, ⟨monPowersetDistFun u₂, ⟨u₂, hu₂, rfl⟩, hw₂⟩, rfl⟩

private lemma monPowersetDistFun_join {X : Type u} (W : FreeMonoid (FreeMonoid (Set X))) :
    monPowersetDistFun (FreeMonoid.lift id W) =
      FreeMonoid.lift id '' monPowersetDistFun (FreeMonoid.map monPowersetDistFun W) := by
  induction W using FreeMonoid.inductionOn with
  | one =>
    simp only [map_one, monPowersetDistFun_one, Set.image_singleton]
  | of w =>
    rw [FreeMonoid.lift_eval_of, id_eq, FreeMonoid.map_of, monPowersetDistFun_of]
    ext z
    simp only [Set.mem_image]
    constructor
    · intro hz
      exact ⟨FreeMonoid.of z, ⟨z, hz, rfl⟩, FreeMonoid.lift_eval_of id z⟩
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      simpa only [FreeMonoid.lift_eval_of, id_eq] using hu
  | mul U V ihU ihV =>
    rw [map_mul, map_mul, monPowersetDistFun_mul, monPowersetDistFun_mul, ihU, ihV]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w₁, ⟨u₁, hu₁, rfl⟩, w₂, ⟨u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁ * u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, map_mul _ _ _⟩
    · rintro ⟨u₀, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨FreeMonoid.lift id u₁, ⟨u₁, hu₁, rfl⟩,
        FreeMonoid.lift id u₂, ⟨u₂, hu₂, rfl⟩, (map_mul _ _ _).symm⟩

private lemma monPowersetDistFun_unit_left {X : Type u} (w : FreeMonoid X) :
    monPowersetDistFun (FreeMonoid.map (fun x : X => ({x} : Set X)) w) = {w} := by
  ext z
  induction w using FreeMonoid.inductionOn generalizing z with
  | one =>
    simp only [map_one, monPowersetDistFun_one, Set.mem_singleton_iff]
  | of x =>
    rw [FreeMonoid.map_of, monPowersetDistFun_of, Set.image_singleton, Set.mem_singleton_iff]
  | mul u v ihu ihv =>
    rw [map_mul, monPowersetDistFun_mul]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [(ihu w₁).mp hw₁, (ihv w₂).mp hw₂]
    · rintro rfl
      exact ⟨u, (ihu u).mpr rfl, v, (ihv v).mpr rfl, rfl⟩

/-- **Genuine Beck Distributive Law `δ : Mon ∘ 𝒫 ⇒ 𝒫 ∘ Mon`**: pointwise concatenation of subsets
of monoid words satisfies all four Beck distributive-law axioms. -/
@[expose]
def monPowersetDistLaw : BeckDistributiveLaw powersetMonad.{u} monMonad.{u} where
  app :=
    { app := fun X =>
        TypeCat.ofHom (X := FreeMonoid (Set X)) (Y := Set (FreeMonoid X))
          (monPowersetDistFun (X := X))
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro (w : FreeMonoid (Set X))
        exact monPowersetDistFun_map f w }
  unit_right X := by
    apply ConcreteCategory.hom_ext
    intro (A : Set X)
    exact monPowersetDistFun_of A
  unit_left X := by
    apply ConcreteCategory.hom_ext
    intro (w : FreeMonoid X)
    exact monPowersetDistFun_unit_left w
  mul_right X := by
    apply ConcreteCategory.hom_ext
    intro (W : FreeMonoid (FreeMonoid (Set X)))
    exact monPowersetDistFun_join W
  mul_left X := by
    apply ConcreteCategory.hom_ext
    intro (w : FreeMonoid (Set (Set X)))
    exact monPowersetDistFun_sUnion w

/-! ## Positive Formula Syntax and Natural Interpretation into `𝒫 ∘ Mon` -/

/-- Positive (disjunctive) monoid formulae over a generator set `X`: generated by `X`, `⊥`, `∨`,
`e`, and `·` (the fragment of `Form` without `⊤`, `∧`, `¬`). -/
inductive PosForm (X : Type u) : Type u
  | var : X → PosForm X
  | bot : PosForm X
  | or : PosForm X → PosForm X → PosForm X
  | one : PosForm X
  | mul : PosForm X → PosForm X → PosForm X

namespace PosForm

/-- Functorial action on positive monoid formulae. -/
def map {X Y : Type u} (f : X → Y) : PosForm X → PosForm Y
  | .var x => .var (f x)
  | .bot => .bot
  | .or a b => .or (a.map f) (b.map f)
  | .one => .one
  | .mul a b => .mul (a.map f) (b.map f)

/-- Positive formula functor `PosForm : Type u ⥤ Type u`. -/
@[expose]
def functor : Type u ⥤ Type u where
  obj X := PosForm X
  map f := TypeCat.ofHom (PosForm.map f)
  map_id X := by
    ext φ
    change PosForm.map id φ = φ
    induction φ with
    | var x => rfl
    | bot => rfl
    | or a b iha ihb => simp only [PosForm.map, iha, ihb]
    | one => rfl
    | mul a b iha ihb => simp only [PosForm.map, iha, ihb]
  map_comp f g := by
    ext φ
    change PosForm.map (g ∘ f) φ = PosForm.map g (PosForm.map f φ)
    induction φ with
    | var x => rfl
    | bot => rfl
    | or a b iha ihb => simp only [PosForm.map, iha, ihb]
    | one => rfl
    | mul a b iha ihb => simp only [PosForm.map, iha, ihb]

/-- Interpretation of positive monoid formulae into `𝒫(Mon(X)) = Set (FreeMonoid X)`. -/
def interp {X : Type u} : PosForm X → Set (FreeMonoid X)
  | .var x => {FreeMonoid.of x}
  | .bot => ∅
  | .or a b => a.interp ∪ b.interp
  | .one => {1}
  | .mul a b => { w | ∃ w₁ ∈ a.interp, ∃ w₂ ∈ b.interp, w₁ * w₂ = w }

private lemma interp_map {X Y : Type u} (f : X → Y) (φ : PosForm X) :
    (φ.map f).interp = FreeMonoid.map f '' φ.interp := by
  ext w
  induction φ generalizing w with
  | var x =>
    simp only [PosForm.map, PosForm.interp, Set.image_singleton, FreeMonoid.map_of]
  | bot =>
    simp only [PosForm.map, PosForm.interp, Set.image_empty]
  | or a b iha ihb =>
    simp only [PosForm.map, PosForm.interp, Set.image_union, Set.mem_union, iha, ihb]
  | one =>
    simp only [PosForm.map, PosForm.interp, Set.image_singleton, map_one]
  | mul a b iha ihb =>
    simp only [PosForm.map, PosForm.interp, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases (iha w₁).mp hw₁ with ⟨u₁, hu₁, rfl⟩
      rcases (ihb w₂).mp hw₂ with ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ * u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, map_mul _ _ _⟩
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨FreeMonoid.map f u₁, (iha _).mpr ⟨u₁, hu₁, rfl⟩,
        FreeMonoid.map f u₂, (ihb _).mpr ⟨u₂, hu₂, rfl⟩, (map_mul _ _ _).symm⟩

/-- On the positive fragment (`⊥, ∨, e, ·`), interpretation IS a genuine natural transformation
`PosForm ⇒ 𝒫 ∘ Mon` (`main.tex:347-360`). -/
def interpNatTrans : PosForm.functor.{u} ⟶ monPowersetDistLaw.{u}.compositeMonad.toFunctor where
  app X := TypeCat.ofHom (X := PosForm X) (Y := Set (FreeMonoid X)) (PosForm.interp (X := X))
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro (φ : PosForm X)
    exact interp_map f φ

/-- Two syntactically distinct positive formulae `(0 ∨ 1) · 2` and `(0 · 2) ∨ (1 · 2)` on `Fin 3`
have identical interpretations in `𝒫(Mon(Fin 3))`. -/
theorem posForm_dist_same_interp :
    let φ₁ : PosForm (Fin 3) := .mul (.or (.var 0) (.var 1)) (.var 2)
    let φ₂ : PosForm (Fin 3) := .or (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))
    φ₁ ≠ φ₂ ∧ φ₁.interp = φ₂.interp := by
  refine ⟨(fun h => by cases h), ?_⟩
  ext w
  simp only [interp, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl | rfl, v, rfl, rfl⟩
    · exact Or.inl ⟨FreeMonoid.of 0, rfl, FreeMonoid.of 2, rfl, rfl⟩
    · exact Or.inr ⟨FreeMonoid.of 1, rfl, FreeMonoid.of 2, rfl, rfl⟩
  · rintro (⟨u, rfl, v, rfl, rfl⟩ | ⟨u, rfl, v, rfl, rfl⟩)
    · exact ⟨FreeMonoid.of 0, Or.inl rfl, FreeMonoid.of 2, rfl, rfl⟩
    · exact ⟨FreeMonoid.of 1, Or.inr rfl, FreeMonoid.of 2, rfl, rfl⟩

end PosForm

/-! ## Non-Degenerate Joint Witness for `MonadCoproduct` and `BeckDistributiveLaw` -/

/-- The exception monad `X ↦ X ⊕ E` on `Type u`, used to construct a concrete non-degenerate joint
witness inhabiting `MonadCoproduct S T` and `BeckDistributiveLaw S T`. -/
@[expose]
def exceptionMonad (E : Type u) : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj := fun X => X ⊕ E
      map := fun f => TypeCat.ofHom (Sum.map f id)
      map_id := fun X => by
        apply ConcreteCategory.hom_ext
        intro x; cases x <;> rfl
      map_comp := fun f g => by
        apply ConcreteCategory.hom_ext
        intro x; cases x <;> rfl }
  η :=
    { app := fun X => TypeCat.ofHom (Sum.inl : X → X ⊕ E)
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x; rfl }
  μ :=
    { app := fun X => TypeCat.ofHom (Sum.elim id Sum.inr : (X ⊕ E) ⊕ E → X ⊕ E)
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x; cases x with
        | inl y => cases y <;> rfl
        | inr e => rfl }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | inl y => cases y <;> rfl
    | inr e => rfl
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro x; rfl
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro x; cases x <;> rfl

/-- Swap Beck distributive law `δ : (· ⊕ B) ∘ (· ⊕ A) ⇒ (· ⊕ A) ∘ (· ⊕ B)`. -/
def exceptionDistLaw (A B : Type u) :
    BeckDistributiveLaw (exceptionMonad A) (exceptionMonad B) where
  app :=
    { app := fun X => TypeCat.ofHom (fun z : (X ⊕ A) ⊕ B =>
        match z with
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr a) => Sum.inr a
        | Sum.inr b => Sum.inl (Sum.inr b))
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro z
        cases z with
        | inl y => cases y <;> rfl
        | inr b => rfl }
  unit_right X := by
    apply ConcreteCategory.hom_ext
    intro y; cases y <;> rfl
  unit_left X := by
    apply ConcreteCategory.hom_ext
    intro z; cases z <;> rfl
  mul_right X := by
    apply ConcreteCategory.hom_ext
    intro z
    cases z with
    | inl y =>
      cases y with
      | inl w => cases w <;> rfl
      | inr b => rfl
    | inr b => rfl
  mul_left X := by
    apply ConcreteCategory.hom_ext
    intro z
    cases z with
    | inl y =>
      cases y with
      | inl w => cases w <;> rfl
      | inr a => rfl
    | inr b => rfl

/-- Exact monad coproduct `(· ⊕ A) + (· ⊕ B) ≅ (· ⊕ (A ⊕ B))` in `CategoryTheory.Monad (Type u)`. -/
def exceptionCoproduct (A B : Type u) :
    MonadCoproduct (exceptionMonad A) (exceptionMonad B) where
  coprod := exceptionMonad (A ⊕ B)
  inl :=
    { app := fun X => TypeCat.ofHom (Sum.map id Sum.inl : X ⊕ A → X ⊕ (A ⊕ B))
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x; cases x <;> rfl
      app_η := fun X => by
        apply ConcreteCategory.hom_ext
        intro x; rfl
      app_μ := fun X => by
        apply ConcreteCategory.hom_ext
        intro z
        cases z with
        | inl y => cases y <;> rfl
        | inr a => rfl }
  inr :=
    { app := fun X => TypeCat.ofHom (Sum.map id Sum.inr : X ⊕ B → X ⊕ (A ⊕ B))
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x; cases x <;> rfl
      app_η := fun X => by
        apply ConcreteCategory.hom_ext
        intro x; rfl
      app_μ := fun X => by
        apply ConcreteCategory.hom_ext
        intro z
        cases z with
        | inl y => cases y <;> rfl
        | inr b => rfl }
  desc {M} f g :=
    { app := fun X => TypeCat.ofHom (fun z : X ⊕ (A ⊕ B) =>
        match z with
        | Sum.inl x => M.η.app X x
        | Sum.inr (Sum.inl a) => f.app X (Sum.inr a)
        | Sum.inr (Sum.inr b) => g.app X (Sum.inr b))
      naturality := fun X Y h => by
        apply ConcreteCategory.hom_ext
        intro z
        cases z with
        | inl x =>
          exact congrArg (fun φ : X ⟶ M.obj Y => φ x) (monad_unit_nat M h)
        | inr ab =>
          cases ab with
          | inl a =>
            exact congrArg (fun φ : X ⊕ A ⟶ M.obj Y => φ (Sum.inr a))
              (f.toNatTrans.naturality h)
          | inr b =>
            exact congrArg (fun φ : X ⊕ B ⟶ M.obj Y => φ (Sum.inr b))
              (g.toNatTrans.naturality h)
      app_η := fun X => by
        apply ConcreteCategory.hom_ext
        intro x; rfl
      app_μ := fun X => by
        apply ConcreteCategory.hom_ext
        intro z
        cases z with
        | inl y =>
          let d : X ⊕ (A ⊕ B) → M.obj X := fun w =>
            match w with
            | Sum.inl x => M.η.app X x
            | Sum.inr (Sum.inl a) => f.app X (Sum.inr a)
            | Sum.inr (Sum.inr b) => g.app X (Sum.inr b)
          exact (congrArg (fun φ : M.obj X ⟶ M.obj X => φ (d y)) (M.left_unit X)).symm
        | inr ab =>
          cases ab with
          | inl a =>
            exact congrArg (fun φ : (X ⊕ A) ⊕ A ⟶ M.obj X => φ (Sum.inr a)) (f.app_μ X)
          | inr b =>
            exact congrArg (fun φ : (X ⊕ B) ⊕ B ⟶ M.obj X => φ (Sum.inr b)) (g.app_μ X) }
  fac_left {M} f g := by
    ext X y
    cases y with
    | inl x =>
      exact (congrArg (fun φ : X ⟶ M.obj X => φ x) (f.app_η X)).symm
    | inr a => rfl
  fac_right {M} f g := by
    ext X y
    cases y with
    | inl x =>
      exact (congrArg (fun φ : X ⟶ M.obj X => φ x) (g.app_η X)).symm
    | inr b => rfl
  uniq {M} f g h hl hr := by
    ext X z
    cases z with
    | inl x =>
      exact congrArg (fun φ : X ⟶ M.obj X => φ x) (h.app_η X)
    | inr ab =>
      cases ab with
      | inl a =>
        exact congrArg (fun m : exceptionMonad A ⟶ M => m.app X (Sum.inr a)) hl
      | inr b =>
        exact congrArg (fun m : exceptionMonad B ⟶ M => m.app X (Sum.inr b)) hr

/-- **Non-Vacuity Witness**: There exist non-trivial monads `S, T` on `Type` equipped with both a
genuine `MonadCoproduct S T` and a genuine `BeckDistributiveLaw S T` on which
`MonadCoproduct.sectionTrans_comp_interp` holds. -/
theorem monadCoproduct_distLaw_nonempty :
    ∃ (S T : CategoryTheory.Monad (Type)) (P : MonadCoproduct S T)
      (δ : BeckDistributiveLaw S T),
      P.sectionTrans ≫ (P.interp δ).toNatTrans = 𝟙 (T.toFunctor ⋙ S.toFunctor) ∧
      ∃ x y : S.obj (T.obj Bool), x ≠ y :=
  ⟨exceptionMonad Bool, exceptionMonad Bool,
    exceptionCoproduct Bool Bool, exceptionDistLaw Bool Bool,
    (exceptionCoproduct Bool Bool).sectionTrans_comp_interp (exceptionDistLaw Bool Bool),
    Sum.inl (Sum.inl false), Sum.inr false, (fun h => by cases h)⟩

end Papers.arxiv_1610_02247

end
