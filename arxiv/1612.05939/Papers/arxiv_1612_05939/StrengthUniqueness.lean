module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Sato, "The Giry Monad is not Strong
   for the Canonical Symmetric Monoidal Closed Structure on Meas", arXiv:1612.05939,
   https://arxiv.org/abs/1612.05939, DOI: https://doi.org/10.1016/j.jpaa.2017.11.004. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Generator.Basic
public import Papers.arxiv_1612_05939.GiryMonad
public import Papers.arxiv_1612_05939.SymmetricMonoidalClosed

/-!
# Uniqueness of Tensorial Strength and Explicit Action on the Giry Monad

This module formalizes Section 3 (Lemma 2) of Tetsuya Sato's paper: the uniqueness criterion for
tensorial strengths on monads over monoidal categories whose tensor unit is a separator with point
decomposition on tensor products, verification of this criterion for well-pointed cartesian monoidal
categories and for the canonical symmetric monoidal closed structure on `MeasCat.{u}`, and the
explicit constant-graph pushforward formula for any candidate tensorial strength on the probability
and subprobability Giry monads, under standard Lean axioms.

## Main Declarations

- `Papers.arxiv_1612_05939.leftStrength_comp_point`: evaluation of a left tensorial strength
  `st : T.LeftStrength` on a point `(λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ξ) : 𝟙_ C ⟶ X ⊗ T.obj Y`.
- `Papers.arxiv_1612_05939.leftStrength_unique`,
  `Papers.arxiv_1612_05939.rightStrength_unique`: Lemma 2 uniqueness of left (and, in the
  symmetric case, right) tensorial strengths when `𝟙_ C` is a separator and every morphism
  `𝟙_ C ⟶ A ⊗ B` decomposes through `λ_ (𝟙_ C)`.
- `Papers.arxiv_1612_05939.cartesian_point_decomp`,
  `Papers.arxiv_1612_05939.cartesian_leftStrength_unique`,
  `Papers.arxiv_1612_05939.isSeparator_measCat_terminal`,
  `Papers.arxiv_1612_05939.measCat_cartesian_point_decomp`: point decomposition and strength
  uniqueness for well-pointed cartesian monoidal categories and `MeasCat.{u}` with finite products.
- `Papers.arxiv_1612_05939.isSeparator_measTensorUnit`,
  `Papers.arxiv_1612_05939.measTensor_point_decomp`,
  `Papers.arxiv_1612_05939.measCanonical_leftStrength_unique`,
  `Papers.arxiv_1612_05939.measCanonical_rightStrength_unique`: uniqueness of tensorial
  strengths for every monad on `MeasCat.{u}` under the canonical symmetric monoidal closed
  structure.
- `Papers.arxiv_1612_05939.giryProb_leftStrength_apply`,
  `Papers.arxiv_1612_05939.girySubprob_leftStrength_apply`: explicit pushforward formula
  `(st.app X Y).1 (x, μ) = μ.map (graphLeft x)` for any candidate left tensorial strength on the
  probability or subprobability Giry monad.
-/

@[expose] public section

namespace Papers.arxiv_1612_05939

open CategoryTheory MeasureTheory MonoidalCategory
open scoped MonoidalCategory BraidedCategory

universe v u

section GeneralMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Evaluation of a left tensorial strength `st : T.LeftStrength` on a product point
`(λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ξ) : 𝟙_ C ⟶ X ⊗ T.obj Y` factors through `T` applied to the left graph
morphism `(λ_ Y).inv ≫ (x ⊗ₘ 𝟙 Y)`. -/
theorem leftStrength_comp_point {T : CategoryTheory.Monad C} (st : T.LeftStrength) (X Y : C)
    (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ T.obj Y) :
    ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ξ)) ≫ st.app X Y =
      ξ ≫ T.map ((λ_ Y).inv ≫ (x ⊗ₘ 𝟙 Y)) := by
  have hunitor : (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ ξ) ≫ st.app (𝟙_ C) Y = ξ ≫ T.map (λ_ Y).inv := by
    have hst : st.app (𝟙_ C) Y = (λ_ (T.obj Y)).hom ≫ T.map (λ_ Y).inv := by
      rw [← st.leftUnitor Y, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hst, ← Category.assoc, ← Category.assoc, Category.assoc (λ_ (𝟙_ C)).inv,
      leftUnitor_naturality ξ, Iso.inv_hom_id_assoc]
  calc
    ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ξ)) ≫ st.app X Y
      = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ ξ) ≫ (x ▷ T.obj Y) ≫ st.app X Y := by
        rw [tensorHom_def', Category.assoc, Category.assoc]
    _ = ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ ξ) ≫ st.app (𝟙_ C) Y) ≫ T.map (x ▷ Y) := by
        rw [st.naturality_left, Category.assoc, Category.assoc]
    _ = ξ ≫ T.map ((λ_ Y).inv ≫ (x ⊗ₘ 𝟙 Y)) := by
        rw [hunitor, Category.assoc, ← CategoryTheory.Functor.map_comp, tensorHom_id]

/-- Lemma 2 of `arXiv:1612.05939` (`all.tex:271-279`): uniqueness of left tensorial strength for
any monad `T` on a monoidal category `C` whose tensor unit `𝟙_ C` is a separator and in which every
morphism `𝟙_ C ⟶ A ⊗ B` decomposes as `(λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)`. -/
theorem leftStrength_unique (hsep : CategoryTheory.IsSeparator (𝟙_ C))
    (hdecomp : ∀ (A B : C) (z : 𝟙_ C ⟶ A ⊗ B),
      ∃ (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B), z = (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b))
    {T : CategoryTheory.Monad C} (st₁ st₂ : T.LeftStrength) :
    st₁ = st₂ := by
  ext X Y
  refine hsep.def (st₁.app X Y) (st₂.app X Y) fun z ↦ ?_
  obtain ⟨x, ξ, rfl⟩ := hdecomp X (T.obj Y) z
  rw [leftStrength_comp_point st₁, leftStrength_comp_point st₂]

/-- Uniqueness of right tensorial strength on a symmetric monoidal category `C` whose tensor unit
`𝟙_ C` is a separator with point decomposition on binary tensor products. -/
theorem rightStrength_unique [SymmetricCategory C] (hsep : CategoryTheory.IsSeparator (𝟙_ C))
    (hdecomp : ∀ (A B : C) (z : 𝟙_ C ⟶ A ⊗ B),
      ∃ (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B), z = (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b))
    {T : CategoryTheory.Monad C} (τ₁ τ₂ : T.RightStrength) :
    τ₁ = τ₂ :=
  (CategoryTheory.Monad.RightStrength.equivLeftStrength T).injective
    (leftStrength_unique hsep hdecomp τ₁.toLeftStrength τ₂.toLeftStrength)

end GeneralMonoidal

section CartesianGeneral

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- In any cartesian monoidal category, every morphism `z : 𝟙_ C ⟶ A ⊗ B` from the terminal unit
decomposes through its projections `a = z ≫ fst A B` and `b = z ≫ snd A B`. -/
theorem cartesian_point_decomp (A B : C) (z : 𝟙_ C ⟶ A ⊗ B) :
    ∃ (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B), z = (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) := by
  refine ⟨z ≫ CartesianMonoidalCategory.fst A B, z ≫ CartesianMonoidalCategory.snd A B, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
      CartesianMonoidalCategory.toUnit_unique
        ((λ_ (𝟙_ C)).inv ≫ CartesianMonoidalCategory.fst (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)),
      Category.id_comp]
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
      CartesianMonoidalCategory.toUnit_unique
        ((λ_ (𝟙_ C)).inv ≫ CartesianMonoidalCategory.snd (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)),
      Category.id_comp]

/-- Every well-pointed cartesian monoidal category (where the terminal unit `𝟙_ C` is a separator)
admits at most one left tensorial strength for any monad `T`. -/
theorem cartesian_leftStrength_unique (hsep : CategoryTheory.IsSeparator (𝟙_ C))
    {T : CategoryTheory.Monad C} (st₁ st₂ : T.LeftStrength) :
    st₁ = st₂ :=
  leftStrength_unique hsep cartesian_point_decomp st₁ st₂

end CartesianGeneral

section CartesianVerification

attribute [local instance 2000] measCatCartesianMonoidal
/-- Local cartesian monoidal instance on `MeasCat.{u}` for separator verification. -/
local instance (priority := 2000) instMeasCatCartesianMonoidal :
    MonoidalCategory MeasCat.{u} :=
  measCatCartesianMonoidal.toMonoidalCategory

/-- Under the cartesian monoidal structure on `MeasCat.{u}`, the terminal tensor unit
`𝟙_ MeasCat.{u}` is a separator. -/
theorem isSeparator_measCat_terminal : CategoryTheory.IsSeparator (𝟙_ MeasCat.{u}) := by
  rw [CategoryTheory.isSeparator_def]
  intro X Y f g h
  refine Subtype.ext <| funext fun x ↦ ?_
  exact congr_arg (fun k : 𝟙_ MeasCat.{u} ⟶ Y ↦ k.1 PUnit.unit) (h (measPoint x))

/-- Under the cartesian monoidal structure on `MeasCat.{u}`, every morphism
`z : 𝟙_ MeasCat.{u} ⟶ X ⊗ Y` decomposes as `(λ_ (𝟙_ MeasCat.{u})).inv ≫ (x ⊗ₘ y)`. -/
theorem measCat_cartesian_point_decomp (X Y : MeasCat.{u}) (z : 𝟙_ MeasCat.{u} ⟶ X ⊗ Y) :
    ∃ (x : 𝟙_ MeasCat.{u} ⟶ X) (y : 𝟙_ MeasCat.{u} ⟶ Y),
      z = (λ_ (𝟙_ MeasCat.{u})).inv ≫ (x ⊗ₘ y) :=
  cartesian_point_decomp X Y z

end CartesianVerification

section CanonicalSMCC

open scoped Papers.arxiv_1612_05939

/-- Under the canonical symmetric monoidal closed structure on `MeasCat.{u}`, the tensor unit
`𝟙_ MeasCat.{u}` is a separator. -/
theorem isSeparator_measTensorUnit : CategoryTheory.IsSeparator (𝟙_ MeasCat.{u}) := by
  rw [CategoryTheory.isSeparator_def]
  intro X Y f g h
  refine Subtype.ext <| funext fun x ↦ ?_
  exact congr_arg (fun k : 𝟙_ MeasCat.{u} ⟶ Y ↦ k.1 PUnit.unit) (h (measPoint x))

/-- Under the canonical symmetric monoidal closed structure on `MeasCat.{u}`, every point
`z : 𝟙_ MeasCat.{u} ⟶ X ⊗ Y` decomposes into points `x : 𝟙_ MeasCat.{u} ⟶ X` and
`y : 𝟙_ MeasCat.{u} ⟶ Y`. -/
theorem measTensor_point_decomp (X Y : MeasCat.{u}) (z : 𝟙_ MeasCat.{u} ⟶ X ⊗ Y) :
    ∃ (x : 𝟙_ MeasCat.{u} ⟶ X) (y : 𝟙_ MeasCat.{u} ⟶ Y),
      z = (λ_ (𝟙_ MeasCat.{u})).inv ≫ (x ⊗ₘ y) := by
  let p : X.carrier × Y.carrier := z.1 PUnit.unit
  refine ⟨measPoint p.1, measPoint p.2, ?_⟩
  refine Subtype.ext <| funext fun (u : PUnit.{u + 1}) ↦ ?_
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  rfl

/-- Any monad `T` on `MeasCat.{u}` admits at most one left tensorial strength with respect to the
canonical symmetric monoidal closed structure. -/
theorem measCanonical_leftStrength_unique (T : CategoryTheory.Monad MeasCat.{u})
    (st₁ st₂ : T.LeftStrength) :
    st₁ = st₂ :=
  leftStrength_unique isSeparator_measTensorUnit measTensor_point_decomp st₁ st₂

/-- Any monad `T` on `MeasCat.{u}` admits at most one right tensorial strength with respect to the
canonical symmetric monoidal closed structure. -/
theorem measCanonical_rightStrength_unique (T : CategoryTheory.Monad MeasCat.{u})
    (τ₁ τ₂ : T.RightStrength) :
    τ₁ = τ₂ :=
  rightStrength_unique isSeparator_measTensorUnit measTensor_point_decomp τ₁ τ₂

/-- Any candidate left tensorial strength `st` on the probability Giry monad `giryProbMonad` with
respect to the canonical symmetric monoidal closed structure on `MeasCat.{u}` necessarily acts by
pushforward along `graphLeft x`. -/
theorem giryProb_leftStrength_apply (st : giryProbMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) (x : X) (μ : ProbabilityMeasure Y) :
    (st.app X Y).1 (x, μ) = μ.map (Ω' := (X ⊗ Y : MeasCat.{u})) (graphLeft x) :=
  congr_arg
    (fun k : 𝟙_ MeasCat.{u} ⟶ giryProbMonad.{u}.obj (X ⊗ Y) ↦ k.1 PUnit.unit)
    (leftStrength_comp_point st X Y (measPoint x) (measPoint μ))

/-- Set-wise evaluation of any candidate left tensorial strength on `giryProbMonad`: for every
measurable set `S` in `separatelyMeasurableSpace X Y`,
`st_{X,Y}(x, μ)(S) = μ(graphLeft x ⁻¹' S)`. -/
theorem giryProb_leftStrength_apply_measure (st : giryProbMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) (x : X) (μ : ProbabilityMeasure Y)
    {S : Set (X ⊗ Y : MeasCat.{u})} (hS : MeasurableSet S) :
    ProbabilityMeasure.toMeasure ((st.app X Y).1 (x, μ)) S =
      (μ : Measure Y) (graphLeft x ⁻¹' S) :=
  (congr_arg
      (fun ν : ProbabilityMeasure (X ⊗ Y : MeasCat.{u}) ↦ (ν : Measure (X ⊗ Y : MeasCat.{u})) S)
      (giryProb_leftStrength_apply st X Y x μ)).trans
    (Measure.map_apply (measurable_graphLeft_separatelyMeasurableSpace x) hS)

/-- Any candidate left tensorial strength `st` on the subprobability Giry monad `girySubprobMonad`
with respect to the canonical symmetric monoidal closed structure on `MeasCat.{u}` necessarily acts
by pushforward along `graphLeft x`. -/
theorem girySubprob_leftStrength_apply (st : girySubprobMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) (x : X) (μ : SubprobabilityMeasure Y) :
    (st.app X Y).1 (x, μ) =
      μ.map (Ω' := (X ⊗ Y : MeasCat.{u})) (graphLeft x)
        (measurable_graphLeft_separatelyMeasurableSpace x) :=
  congr_arg
    (fun k : 𝟙_ MeasCat.{u} ⟶ girySubprobMonad.{u}.obj (X ⊗ Y) ↦ k.1 PUnit.unit)
    (leftStrength_comp_point st X Y (measPoint x) (measPoint μ))

/-- Set-wise evaluation of any candidate left tensorial strength on `girySubprobMonad`: for every
measurable set `S` in `separatelyMeasurableSpace X Y`,
`st_{X,Y}(x, μ)(S) = μ(graphLeft x ⁻¹' S)`. -/
theorem girySubprob_leftStrength_apply_measure (st : girySubprobMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) (x : X) (μ : SubprobabilityMeasure Y)
    {S : Set (X ⊗ Y : MeasCat.{u})} (hS : MeasurableSet S) :
    SubprobabilityMeasure.toMeasure ((st.app X Y).1 (x, μ)) S =
      (μ : Measure Y) (graphLeft x ⁻¹' S) :=
  (congr_arg
      (fun ν : SubprobabilityMeasure (X ⊗ Y : MeasCat.{u}) ↦
        (ν : Measure (X ⊗ Y : MeasCat.{u})) S)
      (girySubprob_leftStrength_apply st X Y x μ)).trans
    (Measure.map_apply (measurable_graphLeft_separatelyMeasurableSpace x) hS)

end CanonicalSMCC

end Papers.arxiv_1612_05939
