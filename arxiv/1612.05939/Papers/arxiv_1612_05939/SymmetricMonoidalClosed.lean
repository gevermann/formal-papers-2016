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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.MeasureTheory.Category.MeasCat

/-!
# Canonical Symmetric Monoidal Closed Structure on `MeasCat`

This module formalizes Section 2 of Tetsuya Sato's paper on the failure of strength for the Giry
monad with respect to the canonical symmetric monoidal closed structure on the category `MeasCat`
of measurable spaces and measurable functions, under standard Lean axioms.

## Main Definitions and Results

* `graphLeft` and `graphRight`: the constant graph maps `y ↦ (x, y)` and `x ↦ (x, y)`.
* `separatelyMeasurableSpace`: the finest `σ`-algebra on `X × Y` making every `graphLeft x` and
  `graphRight y` measurable, together with its universal property
  `le_separatelyMeasurableSpace_iff` and comparison `prod_le_separatelyMeasurableSpace` with the
  product `σ`-algebra.
* `homEvalCylinder` and `homMeasurableSpace`: the evaluation cylinders `{ f | f.1 x ∈ U }` and the
  coarsest `σ`-algebra on `X ⟶ Y` making point evaluations measurable.
* `measCurryEquiv`: the natural currying equivalence
  `(measTensorObj X Y ⟶ Z) ≃ (X ⟶ measIHomObj Y Z)`.
* `measCanonicalMonoidal`, `measCanonicalSymmetric`, `measCanonicalMonoidalClosed`: scoped
  instances equipping `MeasCat.{u}` with its canonical symmetric monoidal closed structure,
  along with `forgetMeasCanonicalMonoidal` showing that `forget MeasCat.{u}` is strict monoidal.
* `normalForm_sigmaAlgebra_sandwich` and `normalForm_monoidal_sandwich`: the sandwich inequality
  `Σ_{X × Y} ≤ m ≤ Σ_{X ⊗ Y}` for any normal-form monoidal structure on `MeasCat.{u}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MeasureTheory
open scoped MonoidalCategory BraidedCategory

universe u

namespace Papers.arxiv_1612_05939

/-! ### Constant Graph Functions -/

/-- Left constant graph function `y ↦ (x, y)` (`Γ_x : |Y| → |X| × |Y|`). -/
def graphLeft {X Y : Type*} (x : X) (y : Y) : X × Y :=
  (x, y)

/-- Right constant graph function `x ↦ (x, y)` (`Γ_y : |X| → |X| × |Y|`). -/
def graphRight {X Y : Type*} (y : Y) (x : X) : X × Y :=
  (x, y)

@[simp, grind =]
theorem graphLeft_apply {X Y : Type*} (x : X) (y : Y) :
    graphLeft x y = (x, y) :=
  rfl

@[simp, grind =]
theorem graphRight_apply {X Y : Type*} (y : Y) (x : X) :
    graphRight y x = (x, y) :=
  rfl

theorem mem_preimage_graphLeft {X Y : Type*} (x : X) (y : Y) (S : Set (X × Y)) :
    y ∈ graphLeft x ⁻¹' S ↔ (x, y) ∈ S :=
  Iff.rfl

theorem mem_preimage_graphRight {X Y : Type*} (y : Y) (x : X) (S : Set (X × Y)) :
    x ∈ graphRight y ⁻¹' S ↔ (x, y) ∈ S :=
  Iff.rfl

theorem preimage_graphLeft_preimage {X Y Z : Type*} (f : X × Y → Z) (x : X) (V : Set Z) :
    graphLeft x ⁻¹' (f ⁻¹' V) = (fun y ↦ f (x, y)) ⁻¹' V :=
  rfl

theorem preimage_graphRight_preimage {X Y Z : Type*} (f : X × Y → Z) (y : Y) (V : Set Z) :
    graphRight y ⁻¹' (f ⁻¹' V) = (fun x ↦ f (x, y)) ⁻¹' V :=
  rfl

/-! ### Separately Measurable Tensor Product `σ`-Algebra -/

/-- The finest `σ`-algebra `Σ_{X ⊗ Y}` on `X × Y` making every constant graph function
`graphLeft x : Y → X × Y` and `graphRight y : X → X × Y` measurable. -/
@[implicit_reducible]
def separatelyMeasurableSpace (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableSpace (X × Y) where
  MeasurableSet' S :=
    (∀ x : X, MeasurableSet (graphLeft x ⁻¹' S)) ∧
      (∀ y : Y, MeasurableSet (graphRight y ⁻¹' S))
  measurableSet_empty := ⟨fun _ ↦ MeasurableSet.empty, fun _ ↦ MeasurableSet.empty⟩
  measurableSet_compl _ hS := ⟨fun x ↦ (hS.1 x).compl, fun y ↦ (hS.2 y).compl⟩
  measurableSet_iUnion _ hf :=
    ⟨fun x ↦ by
      simpa only [Set.preimage_iUnion] using MeasurableSet.iUnion fun i ↦ (hf i).1 x,
     fun y ↦ by
      simpa only [Set.preimage_iUnion] using MeasurableSet.iUnion fun i ↦ (hf i).2 y⟩

@[simp, grind =]
theorem measurableSet_separatelyMeasurableSpace_iff {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {S : Set (X × Y)} :
    MeasurableSet[separatelyMeasurableSpace X Y] S ↔
      (∀ x : X, MeasurableSet (graphLeft x ⁻¹' S)) ∧
        (∀ y : Y, MeasurableSet (graphRight y ⁻¹' S)) :=
  Iff.rfl

/-- Universal property of `separatelyMeasurableSpace`: it is the finest `σ`-algebra on `X × Y`
for which all constant graph functions `graphLeft x` and `graphRight y` are measurable. -/
theorem le_separatelyMeasurableSpace_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : MeasurableSpace (X × Y)} :
    m ≤ separatelyMeasurableSpace X Y ↔
      (∀ x : X, @Measurable Y (X × Y) _ m (graphLeft x)) ∧
        (∀ y : Y, @Measurable X (X × Y) _ m (graphRight y)) :=
  ⟨fun h ↦ ⟨fun x _ hS ↦ (h _ hS).1 x, fun y _ hS ↦ (h _ hS).2 y⟩,
   fun h _ hS ↦ ⟨fun x ↦ h.1 x hS, fun y ↦ h.2 y hS⟩⟩

/-- Each left constant graph function `graphLeft x` is measurable into
`separatelyMeasurableSpace X Y`. -/
theorem measurable_graphLeft_separatelyMeasurableSpace {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (x : X) :
    @Measurable Y (X × Y) _ (separatelyMeasurableSpace X Y) (graphLeft x) :=
  (le_separatelyMeasurableSpace_iff.mp le_rfl).1 x

/-- Each right constant graph function `graphRight y` is measurable into
`separatelyMeasurableSpace X Y`. -/
theorem measurable_graphRight_separatelyMeasurableSpace {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (y : Y) :
    @Measurable X (X × Y) _ (separatelyMeasurableSpace X Y) (graphRight y) :=
  (le_separatelyMeasurableSpace_iff.mp le_rfl).2 y

/-- The separately measurable `σ`-algebra `separatelyMeasurableSpace X Y` is at least as fine as
the standard product `σ`-algebra on `X × Y`. -/
theorem prod_le_separatelyMeasurableSpace {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    (inferInstance : MeasurableSpace (X × Y)) ≤ separatelyMeasurableSpace X Y := by
  rw [le_separatelyMeasurableSpace_iff]
  exact ⟨fun x ↦ measurable_const.prodMk measurable_id,
    fun y ↦ measurable_id.prodMk measurable_const⟩

/-- The first projection `Prod.fst` is measurable with respect to `separatelyMeasurableSpace`. -/
theorem measurable_fst_separatelyMeasurableSpace {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] :
    @Measurable (X × Y) X (separatelyMeasurableSpace X Y) _ Prod.fst :=
  measurable_fst.mono prod_le_separatelyMeasurableSpace le_rfl

/-- The second projection `Prod.snd` is measurable with respect to `separatelyMeasurableSpace`. -/
theorem measurable_snd_separatelyMeasurableSpace {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] :
    @Measurable (X × Y) Y (separatelyMeasurableSpace X Y) _ Prod.snd :=
  measurable_snd.mono prod_le_separatelyMeasurableSpace le_rfl

/-- A function out of `X × Y` is measurable with respect to `separatelyMeasurableSpace X Y`
if and only if it is separately measurable in each argument. -/
theorem measurable_from_separatelyMeasurableSpace_iff {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (mZ : MeasurableSpace Z) {f : X × Y → Z} :
    @Measurable (X × Y) Z (separatelyMeasurableSpace X Y) mZ f ↔
      (∀ x : X, @Measurable Y Z _ mZ (fun y ↦ f (x, y))) ∧
        (∀ y : Y, @Measurable X Z _ mZ (fun x ↦ f (x, y))) := by
  refine ⟨fun hf ↦ ⟨fun x ↦ hf.comp (measurable_graphLeft_separatelyMeasurableSpace x),
      fun y ↦ hf.comp (measurable_graphRight_separatelyMeasurableSpace y)⟩,
    fun h V hV ↦ ?_⟩
  rw [measurableSet_separatelyMeasurableSpace_iff]
  exact ⟨fun x ↦ h.1 x hV, fun y ↦ h.2 y hV⟩

/-- The tensor product object `X ⊗ Y` in `MeasCat`, carrying `separatelyMeasurableSpace X Y`. -/
def measTensorObj (X Y : MeasCat.{u}) : MeasCat.{u} :=
  @MeasCat.of (X × Y) (separatelyMeasurableSpace X Y)

/-- The tensor unit `𝟙_ MeasCat`, given by `MeasCat.of PUnit`. -/
def measTensorUnit : MeasCat.{u} :=
  MeasCat.of PUnit

/-- The tensor product of two morphisms in `MeasCat` with respect to `measTensorObj`. -/
def measTensorMap {X₁ Y₁ X₂ Y₂ : MeasCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    measTensorObj X₁ X₂ ⟶ measTensorObj Y₁ Y₂ where
  val := Prod.map f.1 g.1
  property := by
    refine (measurable_from_separatelyMeasurableSpace_iff (separatelyMeasurableSpace Y₁ Y₂)).mpr ?_
    exact ⟨fun x₁ ↦ (measurable_graphLeft_separatelyMeasurableSpace (f.1 x₁)).comp g.2,
      fun x₂ ↦ (measurable_graphRight_separatelyMeasurableSpace (g.1 x₂)).comp f.2⟩

/-! ### Internal Hom `σ`-Algebra -/

/-- Evaluation cylinder `⟪x, U⟫ = { f : X ⟶ Y | f x ∈ U }`. -/
def homEvalCylinder {X Y : MeasCat.{u}} (x : X) (U : Set Y) : Set (X ⟶ Y) :=
  { f | f.1 x ∈ U }

@[simp, grind =]
theorem mem_homEvalCylinder_iff {X Y : MeasCat.{u}} (x : X) (U : Set Y) (f : X ⟶ Y) :
    f ∈ homEvalCylinder x U ↔ f.1 x ∈ U :=
  Iff.rfl

/-- The internal Hom `σ`-algebra `Σ_{X ⊸ Y}` on `X ⟶ Y`, defined as the coarsest `σ`-algebra
making all point evaluations `f ↦ f.1 x` measurable. -/
@[implicit_reducible]
def homMeasurableSpace (X Y : MeasCat.{u}) : MeasurableSpace (X ⟶ Y) :=
  ⨆ x : X, MeasurableSpace.comap (fun f : X ⟶ Y ↦ f.1 x) inferInstance

/-- `homMeasurableSpace X Y` coincides with the `σ`-algebra generated by all evaluation
cylinders `homEvalCylinder x U` for `x : X` and measurable `U : Set Y`. -/
theorem homMeasurableSpace_eq_generateFrom (X Y : MeasCat.{u}) :
    homMeasurableSpace X Y =
      MeasurableSpace.generateFrom
        { S : Set (X ⟶ Y) | ∃ (x : X) (U : Set Y), MeasurableSet U ∧ S = homEvalCylinder x U } := by
  apply le_antisymm
  · refine iSup_le fun x S hS ↦ ?_
    rcases hS with ⟨U, hU, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨x, U, hU, rfl⟩
  · refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
    rcases hS with ⟨x, U, hU, rfl⟩
    exact le_iSup (fun x : X ↦ MeasurableSpace.comap (fun f : X ⟶ Y ↦ f.1 x) inferInstance) x
      _ ⟨U, hU, rfl⟩

/-- A map `g : Z → (X ⟶ Y)` is measurable into `homMeasurableSpace X Y` if and only if
each evaluation map `z ↦ (g z).1 x` is measurable. -/
theorem measurable_to_homMeasurableSpace_iff {X Y : MeasCat.{u}} {Z : Type*}
    (mZ : MeasurableSpace Z) {g : Z → (X ⟶ Y)} :
    @Measurable Z (X ⟶ Y) mZ (homMeasurableSpace X Y) g ↔
      ∀ x : X, @Measurable Z Y mZ _ (fun z ↦ (g z).1 x) := by
  refine ⟨fun hg x U hU ↦ ?_, fun h S hS ↦ ?_⟩
  · exact hg (le_iSup (fun x : X ↦ MeasurableSpace.comap (fun f : X ⟶ Y ↦ f.1 x) inferInstance) x
      _ ⟨U, hU, rfl⟩)
  · have hle : homMeasurableSpace X Y ≤ MeasurableSpace.map g mZ := by
      refine iSup_le fun x T hT ↦ ?_
      rcases hT with ⟨U, hU, rfl⟩
      exact h x hU
    exact hle S hS

/-- Point evaluation `f ↦ f.1 x` is measurable from `homMeasurableSpace X Y` to `Y`. -/
theorem measurable_homEval {X Y : MeasCat.{u}} (x : X) :
    @Measurable (X ⟶ Y) Y (homMeasurableSpace X Y) _ (fun f ↦ f.1 x) :=
  ((measurable_to_homMeasurableSpace_iff (homMeasurableSpace X Y) (g := id)).mp
    (@measurable_id (X ⟶ Y) (homMeasurableSpace X Y))) x

/-- The internal Hom object `X ⊸ Y` in `MeasCat`, carrying `homMeasurableSpace X Y`. -/
def measIHomObj (X Y : MeasCat.{u}) : MeasCat.{u} :=
  @MeasCat.of (X ⟶ Y) (homMeasurableSpace X Y)

/-- Post-composition map `(X ⊸ Y) ⟶ (X ⊸ Z)` induced by a morphism `g : Y ⟶ Z`. -/
def measIHomMap (X : MeasCat.{u}) {Y Z : MeasCat.{u}} (g : Y ⟶ Z) :
    measIHomObj X Y ⟶ measIHomObj X Z where
  val f := f ≫ g
  property := by
    refine (measurable_to_homMeasurableSpace_iff (homMeasurableSpace X Y)).mpr ?_
    exact fun x ↦ g.2.comp (measurable_homEval x)

/-! ### Currying Natural Isomorphism -/

/-- Lemma 1 of `arXiv:1612.05939` (`all.tex:229-232`): the natural currying bijection
`(measTensorObj X Y ⟶ Z) ≃ (X ⟶ measIHomObj Y Z)`. -/
def measCurryEquiv (X Y Z : MeasCat.{u}) :
    (measTensorObj X Y ⟶ Z) ≃ (X ⟶ measIHomObj Y Z) where
  toFun f :=
    { val := fun x ↦ ⟨fun y ↦ f.1 (x, y),
        ((measurable_from_separatelyMeasurableSpace_iff Z.str).mp f.2).1 x⟩
      property := by
        refine (measurable_to_homMeasurableSpace_iff X.str).mpr ?_
        exact ((measurable_from_separatelyMeasurableSpace_iff Z.str).mp f.2).2 }
  invFun g :=
    { val := fun p ↦ (g.1 p.1).1 p.2
      property := by
        refine (measurable_from_separatelyMeasurableSpace_iff Z.str).mpr ?_
        refine ⟨fun x ↦ (g.1 x).2, fun y ↦ ?_⟩
        exact (measurable_homEval (X := Y) (Y := Z) y).comp g.2 }
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp]
theorem measCurryEquiv_apply (X Y Z : MeasCat.{u}) (f : measTensorObj X Y ⟶ Z) (x : X) (y : Y) :
    ((measCurryEquiv X Y Z f).1 x).1 y = f.1 (x, y) :=
  rfl

@[simp]
theorem measCurryEquiv_symm_apply (X Y Z : MeasCat.{u}) (g : X ⟶ measIHomObj Y Z) (p : X × Y) :
    ((measCurryEquiv X Y Z).symm g).1 p = (g.1 p.1).1 p.2 :=
  rfl

theorem measCurryEquiv_naturality_left {X' X Y Z : MeasCat.{u}}
    (h : X' ⟶ X) (f : measTensorObj X Y ⟶ Z) :
    measCurryEquiv X' Y Z (measTensorMap h (𝟙 Y) ≫ f) = h ≫ measCurryEquiv X Y Z f := by
  ext x
  rfl

theorem measCurryEquiv_naturality_right (X Y : MeasCat.{u}) {Z Z' : MeasCat.{u}}
    (f : measTensorObj X Y ⟶ Z) (k : Z ⟶ Z') :
    measCurryEquiv X Y Z' (f ≫ k) = measCurryEquiv X Y Z f ≫ measIHomMap Y k := by
  ext x
  rfl

/-! ### Canonical Symmetric Monoidal Closed Structure on `MeasCat` -/

/-- The associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` for `measTensorObj`. -/
def measAssociator (X Y Z : MeasCat.{u}) :
    measTensorObj (measTensorObj X Y) Z ≅ measTensorObj X (measTensorObj Y Z) where
  hom :=
    { val := fun p ↦ (p.1.1, (p.1.2, p.2))
      property := by
        refine (@measurable_from_separatelyMeasurableSpace_iff
          (X.carrier × Y.carrier) Z.carrier _
          (separatelyMeasurableSpace X Y) Z.str
          (@separatelyMeasurableSpace X.carrier (Y.carrier × Z.carrier)
            X.str (separatelyMeasurableSpace Y Z))).mpr ?_
        refine ⟨fun p : X × Y ↦
            (@measurable_graphLeft_separatelyMeasurableSpace X (Y × Z) _
              (separatelyMeasurableSpace Y Z) p.1).comp
              (@measurable_graphLeft_separatelyMeasurableSpace Y Z _ _ p.2),
          fun z : Z ↦ ?_⟩
        refine (@measurable_from_separatelyMeasurableSpace_iff
          X.carrier Y.carrier _ X.str Y.str
          (@separatelyMeasurableSpace X.carrier (Y.carrier × Z.carrier)
            X.str (separatelyMeasurableSpace Y Z))).mpr ?_
        exact ⟨fun x : X ↦
            (@measurable_graphLeft_separatelyMeasurableSpace X (Y × Z) _
              (separatelyMeasurableSpace Y Z) x).comp
              (@measurable_graphRight_separatelyMeasurableSpace Y Z _ _ z),
          fun y : Y ↦
            @measurable_graphRight_separatelyMeasurableSpace X (Y × Z) _
              (separatelyMeasurableSpace Y Z) (y, z)⟩ }
  inv :=
    { val := fun p ↦ ((p.1, p.2.1), p.2.2)
      property := by
        refine (@measurable_from_separatelyMeasurableSpace_iff
          X.carrier (Y.carrier × Z.carrier) _
          X.str (separatelyMeasurableSpace Y Z)
          (@separatelyMeasurableSpace (X.carrier × Y.carrier) Z.carrier
            (separatelyMeasurableSpace X Y) Z.str)).mpr ?_
        refine ⟨fun x : X ↦ ?_,
          fun p : Y × Z ↦
            (@measurable_graphRight_separatelyMeasurableSpace (X × Y) Z
              (separatelyMeasurableSpace X Y) Z.str p.2).comp
              (@measurable_graphRight_separatelyMeasurableSpace X Y _ _ p.1)⟩
        refine (@measurable_from_separatelyMeasurableSpace_iff
          Y.carrier Z.carrier _ Y.str Z.str
          (@separatelyMeasurableSpace (X.carrier × Y.carrier) Z.carrier
            (separatelyMeasurableSpace X Y) Z.str)).mpr ?_
        exact ⟨fun y : Y ↦
            @measurable_graphLeft_separatelyMeasurableSpace (X × Y) Z
              (separatelyMeasurableSpace X Y) Z.str (x, y),
          fun z : Z ↦
            (@measurable_graphRight_separatelyMeasurableSpace (X × Y) Z
              (separatelyMeasurableSpace X Y) Z.str z).comp
              (@measurable_graphLeft_separatelyMeasurableSpace X Y _ _ x)⟩ }
  hom_inv_id := Subtype.ext rfl
  inv_hom_id := Subtype.ext rfl

/-- The left unitor isomorphism `measTensorUnit ⊗ X ≅ X`. -/
def measLeftUnitor (X : MeasCat.{u}) : measTensorObj measTensorUnit X ≅ X where
  hom :=
    { val := Prod.snd
      property := measurable_snd_separatelyMeasurableSpace }
  inv :=
    { val := graphLeft PUnit.unit
      property := measurable_graphLeft_separatelyMeasurableSpace PUnit.unit }
  hom_inv_id := Subtype.ext (funext fun ⟨⟨⟩, _⟩ ↦ rfl)
  inv_hom_id := Subtype.ext rfl

/-- The right unitor isomorphism `X ⊗ measTensorUnit ≅ X`. -/
def measRightUnitor (X : MeasCat.{u}) : measTensorObj X measTensorUnit ≅ X where
  hom :=
    { val := Prod.fst
      property := measurable_fst_separatelyMeasurableSpace }
  inv :=
    { val := graphRight PUnit.unit
      property := measurable_graphRight_separatelyMeasurableSpace PUnit.unit }
  hom_inv_id := Subtype.ext (funext fun ⟨_, ⟨⟩⟩ ↦ rfl)
  inv_hom_id := Subtype.ext rfl

/-- The braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` for `measTensorObj`. -/
def measBraiding (X Y : MeasCat.{u}) : measTensorObj X Y ≅ measTensorObj Y X where
  hom :=
    { val := Prod.swap
      property := by
        refine (measurable_from_separatelyMeasurableSpace_iff
          (separatelyMeasurableSpace Y X)).mpr ?_
        exact ⟨fun x ↦ measurable_graphRight_separatelyMeasurableSpace x,
          fun y ↦ measurable_graphLeft_separatelyMeasurableSpace y⟩ }
  inv :=
    { val := Prod.swap
      property := by
        refine (measurable_from_separatelyMeasurableSpace_iff
          (separatelyMeasurableSpace X Y)).mpr ?_
        exact ⟨fun y ↦ measurable_graphRight_separatelyMeasurableSpace y,
          fun x ↦ measurable_graphLeft_separatelyMeasurableSpace x⟩ }
  hom_inv_id := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
  inv_hom_id := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)

/-- The canonical monoidal category structure on `MeasCat.{u}`. -/
@[reducible]
def measCanonicalMonoidalDef : MonoidalCategory MeasCat.{u} where
  tensorObj := measTensorObj
  whiskerLeft X {_ _} g := measTensorMap (𝟙 X) g
  whiskerRight {_ _} f Y := measTensorMap f (𝟙 Y)
  tensorHom f g := measTensorMap f g
  tensorUnit := measTensorUnit
  associator := measAssociator
  leftUnitor := measLeftUnitor
  rightUnitor := measRightUnitor
  tensorHom_def _ _ := Subtype.ext rfl
  id_tensorHom_id _ _ := Subtype.ext rfl
  tensorHom_comp_tensorHom _ _ _ _ := Subtype.ext rfl
  whiskerLeft_id _ _ := Subtype.ext rfl
  id_whiskerRight _ _ := Subtype.ext rfl
  associator_naturality _ _ _ := Subtype.ext rfl
  leftUnitor_naturality _ := Subtype.ext rfl
  rightUnitor_naturality _ := Subtype.ext rfl
  pentagon _ _ _ _ := Subtype.ext rfl
  triangle _ _ := Subtype.ext (funext fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl)

/-- Scoped canonical monoidal category instance on `MeasCat.{u}`. -/
@[reducible]
scoped instance measCanonicalMonoidal : MonoidalCategory MeasCat.{u} :=
  measCanonicalMonoidalDef

theorem meas_tensorObj_def (X Y : MeasCat.{u}) :
    (X ⊗ Y) = measTensorObj X Y :=
  rfl

theorem meas_tensorUnit_def :
    (𝟙_ MeasCat.{u}) = measTensorUnit :=
  rfl

attribute [local simp] meas_tensorObj_def meas_tensorUnit_def

@[simp]
theorem meas_tensorHom_apply {X₁ Y₁ X₂ Y₂ : MeasCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (p : X₁ ⊗ X₂) :
    dsimp% (f ⊗ₘ g).1 p = (f.1 p.1, g.1 p.2) :=
  rfl

@[simp]
theorem meas_whiskerLeft_apply (X : MeasCat.{u}) {Y₁ Y₂ : MeasCat.{u}}
    (g : Y₁ ⟶ Y₂) (p : X ⊗ Y₁) :
    dsimp% (X ◁ g).1 p = (p.1, g.1 p.2) :=
  rfl

@[simp]
theorem meas_whiskerRight_apply {X₁ X₂ : MeasCat.{u}}
    (f : X₁ ⟶ X₂) (Y : MeasCat.{u}) (p : X₁ ⊗ Y) :
    dsimp% (f ▷ Y).1 p = (f.1 p.1, p.2) :=
  rfl

@[simp]
theorem meas_associator_hom_apply (X Y Z : MeasCat.{u}) (p : (X ⊗ Y) ⊗ Z) :
    dsimp% (α_ X Y Z).hom.1 p = (p.1.1, (p.1.2, p.2)) :=
  rfl

@[simp]
theorem meas_associator_inv_apply (X Y Z : MeasCat.{u}) (p : X ⊗ (Y ⊗ Z)) :
    dsimp% (α_ X Y Z).inv.1 p = ((p.1, p.2.1), p.2.2) :=
  rfl

@[simp]
theorem meas_leftUnitor_hom_apply (X : MeasCat.{u}) (p : 𝟙_ MeasCat.{u} ⊗ X) :
    dsimp% (λ_ X).hom.1 p = p.2 :=
  rfl

@[simp]
theorem meas_leftUnitor_inv_apply (X : MeasCat.{u}) (x : X) :
    dsimp% (λ_ X).inv.1 x = (PUnit.unit, x) :=
  rfl

@[simp]
theorem meas_rightUnitor_hom_apply (X : MeasCat.{u}) (p : X ⊗ 𝟙_ MeasCat.{u}) :
    dsimp% (ρ_ X).hom.1 p = p.1 :=
  rfl

@[simp]
theorem meas_rightUnitor_inv_apply (X : MeasCat.{u}) (x : X) :
    dsimp% (ρ_ X).inv.1 x = (x, PUnit.unit) :=
  rfl

/-- The canonical symmetric monoidal category structure on `MeasCat.{u}`. -/
@[reducible]
def measCanonicalSymmetricDef : SymmetricCategory MeasCat.{u} where
  braiding := measBraiding
  braiding_naturality_right _ _ _ _ := Subtype.ext rfl
  braiding_naturality_left _ _ := Subtype.ext rfl
  hexagon_forward _ _ _ := Subtype.ext rfl
  hexagon_reverse _ _ _ := Subtype.ext rfl
  symmetry _ _ := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)

/-- Scoped canonical symmetric monoidal category instance on `MeasCat.{u}`. -/
@[reducible]
scoped instance measCanonicalSymmetric : SymmetricCategory MeasCat.{u} :=
  measCanonicalSymmetricDef

@[simp]
theorem meas_braiding_hom_apply (X Y : MeasCat.{u}) (p : X ⊗ Y) :
    dsimp% (β_ X Y).hom.1 p = (p.2, p.1) :=
  rfl

@[simp]
theorem meas_braiding_inv_apply (X Y : MeasCat.{u}) (p : Y ⊗ X) :
    dsimp% (β_ X Y).inv.1 p = (p.2, p.1) :=
  rfl

/-- The forgetful functor `forget MeasCat.{u}` is strict monoidal with respect to
`measCanonicalMonoidal`. -/
scoped instance forgetMeasCanonicalMonoidal : (forget MeasCat.{u}).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (Type u))
      μIso := fun X Y ↦ Iso.refl ((forget MeasCat.{u}).obj X ⊗ (forget MeasCat.{u}).obj Y) }

/-- The forgetful functor `forget MeasCat.{u}` is braided (hence symmetric) monoidal with respect to
`measCanonicalSymmetric`. -/
scoped instance forgetMeasCanonicalBraided : (forget MeasCat.{u}).Braided where
  braided X Y := by
    ext ⟨x, y⟩
    dsimp [forgetMeasCanonicalMonoidal, Functor.CoreMonoidal.toMonoidal]
    rfl

/-- The internal Hom covariant functor `measIHomObj X - : MeasCat.{u} ⥤ MeasCat.{u}`. -/
def measIHomFunctor (X : MeasCat.{u}) : MeasCat.{u} ⥤ MeasCat.{u} where
  obj Y := measIHomObj X Y
  map g := measIHomMap X g
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- Currying equivalence oriented for `tensorLeft X`: `(X ⊗ Y ⟶ Z) ≃ (Y ⟶ measIHomObj X Z)`. -/
def measLeftCurryEquiv (X Y Z : MeasCat.{u}) :
    (X ⊗ Y ⟶ Z) ≃ (Y ⟶ measIHomObj X Z) :=
  (Iso.homCongr (β_ X Y) (Iso.refl Z)).trans (measCurryEquiv Y X Z)

/-- The currying adjunction `tensorLeft X ⊣ measIHomFunctor X` on `MeasCat.{u}`. -/
def measTensorAdjunction (X : MeasCat.{u}) :
    MonoidalCategory.tensorLeft X ⊣ measIHomFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z ↦ measLeftCurryEquiv X Y Z
      homEquiv_naturality_left_symm := fun _ _ ↦ Subtype.ext rfl
      homEquiv_naturality_right := fun _ _ ↦ Subtype.ext rfl }

/-- The canonical symmetric monoidal closed structure on `MeasCat.{u}`. -/
@[reducible]
def measCanonicalMonoidalClosedDef : MonoidalClosed MeasCat.{u} where
  closed X :=
    { rightAdj := measIHomFunctor X
      adj := measTensorAdjunction X }

/-- Scoped canonical monoidal closed instance on `MeasCat.{u}`. -/
@[reducible]
scoped instance measCanonicalMonoidalClosed : MonoidalClosed MeasCat.{u} :=
  measCanonicalMonoidalClosedDef

@[simp]
theorem meas_ihom_obj (X Y : MeasCat.{u}) :
    (ihom X).obj Y = measIHomObj X Y :=
  rfl

@[simp]
theorem meas_ihom_map (X : MeasCat.{u}) {Y Z : MeasCat.{u}} (g : Y ⟶ Z) :
    (ihom X).map g = measIHomMap X g :=
  rfl

@[simp]
theorem meas_curry_apply {X Y Z : MeasCat.{u}} (f : X ⊗ Y ⟶ Z) (y : Y) (x : X) :
    dsimp% ((MonoidalClosed.curry f).1 y).1 x = f.1 (x, y) := by
  change (((measTensorAdjunction X).homEquiv Y Z f).1 y).1 x = f.1 (x, y)
  unfold measTensorAdjunction measLeftCurryEquiv
  rfl

@[simp]
theorem meas_uncurry_apply {X Y Z : MeasCat.{u}} (g : Y ⟶ (ihom X).obj Z) (p : X ⊗ Y) :
    dsimp% (MonoidalClosed.uncurry g).1 p = (g.1 p.2).1 p.1 := by
  change (((measTensorAdjunction X).homEquiv Y Z).symm g).1 p = (g.1 p.2).1 p.1
  unfold measTensorAdjunction measLeftCurryEquiv
  rfl

/-- The evaluation morphism `X ⊗ (X ⊸ Y) ⟶ Y` (Mathlib `ihom` convention). -/
def measEval (X Y : MeasCat.{u}) : X ⊗ (ihom X).obj Y ⟶ Y :=
  (ihom.ev X).app Y

@[simp]
theorem measEval_apply (X Y : MeasCat.{u}) (p : X ⊗ (ihom X).obj Y) :
    dsimp% (measEval X Y).1 p = p.2.1 p.1 := by
  change (((measTensorAdjunction X).homEquiv ((ihom X).obj Y) Y).symm (𝟙 _)).1 p = p.2.1 p.1
  unfold measTensorAdjunction measLeftCurryEquiv
  rfl

/-- The swapped evaluation morphism `(X ⊸ Y) ⊗ X ⟶ Y` matching Sato's paper convention. -/
def measEvalSwap (X Y : MeasCat.{u}) : (ihom X).obj Y ⊗ X ⟶ Y :=
  (β_ ((ihom X).obj Y) X).hom ≫ (ihom.ev X).app Y

@[simp]
theorem measEvalSwap_apply (X Y : MeasCat.{u}) (p : (ihom X).obj Y ⊗ X) :
    dsimp% (measEvalSwap X Y).1 p = p.1.1 p.2 := by
  unfold measEvalSwap
  exact measEval_apply X Y ((β_ ((ihom X).obj Y) X).hom.1 p)

/-! ### Normal-Form Comparison (`all.tex:257-264`) -/

/-- Point morphism `x̄ : MeasCat.of PUnit ⟶ X` picking out `x : X`. -/
def measPoint {X : MeasCat.{u}} (x : X) : MeasCat.of PUnit ⟶ X where
  val := fun _ ↦ x
  property := measurable_const

/-- Terminal morphism `!_X : X ⟶ MeasCat.of PUnit`. -/
def measToUnit (X : MeasCat.{u}) : X ⟶ MeasCat.of PUnit where
  val := fun _ ↦ PUnit.unit
  property := measurable_const

/-- Action of `eqToHom` on the underlying function of a morphism in `MeasCat`. -/
theorem eqToHom_measCat_apply {A B : MeasCat.{u}} (h : A = B) (a : A.carrier) :
    (eqToHom h).1 a = cast (congrArg MeasCat.carrier h) a := by
  subst h
  rfl

/-- Order-theoretic sandwich for any `σ`-algebra `m` on `X × Y` making projections measurable
and constant graph insertions measurable: `Σ_{X × Y} ≤ m ≤ Σ_{X ⊗ Y}`. -/
theorem normalForm_sigmaAlgebra_sandwich {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : MeasurableSpace (X × Y)}
    (hfst : @Measurable (X × Y) X m _ Prod.fst)
    (hsnd : @Measurable (X × Y) Y m _ Prod.snd)
    (hleft : ∀ x : X, @Measurable Y (X × Y) _ m (graphLeft x))
    (hright : ∀ y : Y, @Measurable X (X × Y) _ m (graphRight y)) :
    Prod.instMeasurableSpace ≤ m ∧ m ≤ separatelyMeasurableSpace X Y :=
  ⟨fun _ hS ↦ Measurable.prodMk (m := m) hfst hsnd hS,
   le_separatelyMeasurableSpace_iff.mpr ⟨hleft, hright⟩⟩

/-- Categorical normal-form comparison (`all.tex:257-264`): for any monoidal structure `M` on
`MeasCat.{u}` with unit `MeasCat.of PUnit` and tensor product `@MeasCat.of (X × Y) m` on which
`forget MeasCat.{u}` is strictly monoidal, the constant graph maps factor through the unitors
and tensor product, and the projections factor through `!_X` and `!_Y`, yielding
`Prod.instMeasurableSpace ≤ m ∧ m ≤ separatelyMeasurableSpace X Y`. -/
theorem normalForm_monoidal_sandwich (M : MonoidalCategory MeasCat.{u})
    (hUnit : M.tensorUnit = MeasCat.of PUnit)
    (hCarrier : ∀ A B : MeasCat.{u}, (M.tensorObj A B).carrier = (A.carrier × B.carrier))
    {X Y : MeasCat.{u}} {m : MeasurableSpace (X × Y)}
    (hTensor : M.tensorObj X Y = @MeasCat.of (X × Y) m)
    (hTensorHom : ∀ {A B C D : MeasCat.{u}} (f : A ⟶ B) (g : C ⟶ D) (p : A.carrier × C.carrier),
      (M.tensorHom f g).1 (cast (hCarrier A C).symm p) =
        cast (hCarrier B D).symm (f.1 p.1, g.1 p.2))
    (hLeftUnitorInv : ∀ (Z : MeasCat.{u}) (z : Z.carrier),
      (M.leftUnitor Z).inv.1 z =
        cast (hCarrier M.tensorUnit Z).symm
          (cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit, z))
    (hRightUnitorInv : ∀ (Z : MeasCat.{u}) (z : Z.carrier),
      (M.rightUnitor Z).inv.1 z =
        cast (hCarrier Z M.tensorUnit).symm
          (z, cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit))
    (hLeftUnitorHom : ∀ (Z : MeasCat.{u}) (p : PUnit × Z.carrier),
      (M.leftUnitor Z).hom.1
        (cast (hCarrier M.tensorUnit Z).symm
          (cast (congrArg MeasCat.carrier hUnit).symm p.1, p.2)) = p.2)
    (hRightUnitorHom : ∀ (Z : MeasCat.{u}) (p : Z.carrier × PUnit),
      (M.rightUnitor Z).hom.1
        (cast (hCarrier Z M.tensorUnit).symm
          (p.1, cast (congrArg MeasCat.carrier hUnit).symm p.2)) = p.1) :
    Prod.instMeasurableSpace ≤ m ∧ m ≤ separatelyMeasurableSpace X Y := by
  have hleft : ∀ x : X, @Measurable Y (X × Y) _ m (graphLeft x) := by
    intro x
    let mx : M.tensorUnit ⟶ X := eqToHom hUnit ≫ measPoint x
    let f : Y ⟶ @MeasCat.of (X × Y) m :=
      (M.leftUnitor Y).inv ≫ M.tensorHom mx (𝟙 Y) ≫ eqToHom hTensor
    have hf : Measurable f.1 := f.2
    convert hf using 1
    refine funext fun y ↦ ?_
    change (x, y) = (eqToHom hTensor).1 ((M.tensorHom mx (𝟙 Y)).1 ((M.leftUnitor Y).inv.1 y))
    rw [hLeftUnitorInv Y y, hTensorHom mx (𝟙 Y), eqToHom_measCat_apply, cast_cast, cast_eq]
    rfl
  have hright : ∀ y : Y, @Measurable X (X × Y) _ m (graphRight y) := by
    intro y
    let my : M.tensorUnit ⟶ Y := eqToHom hUnit ≫ measPoint y
    let f : X ⟶ @MeasCat.of (X × Y) m :=
      (M.rightUnitor X).inv ≫ M.tensorHom (𝟙 X) my ≫ eqToHom hTensor
    have hf : Measurable f.1 := f.2
    convert hf using 1
    refine funext fun x ↦ ?_
    change (x, y) = (eqToHom hTensor).1 ((M.tensorHom (𝟙 X) my).1 ((M.rightUnitor X).inv.1 x))
    rw [hRightUnitorInv X x, hTensorHom (𝟙 X) my, eqToHom_measCat_apply, cast_cast, cast_eq]
    rfl
  have hfst : @Measurable (X × Y) X m _ Prod.fst := by
    let uY : Y ⟶ M.tensorUnit := measToUnit Y ≫ eqToHom hUnit.symm
    let f : @MeasCat.of (X × Y) m ⟶ X :=
      eqToHom hTensor.symm ≫ M.tensorHom (𝟙 X) uY ≫ (M.rightUnitor X).hom
    have hf : @Measurable (X × Y) X m _ f.1 := f.2
    convert hf using 1
    ext ⟨x, y⟩
    change x =
      (M.rightUnitor X).hom.1 ((M.tensorHom (𝟙 X) uY).1 ((eqToHom hTensor.symm).1 (x, y)))
    rw [eqToHom_measCat_apply, hTensorHom (𝟙 X) uY]
    have huY : uY.1 y = cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit := by
      change (eqToHom hUnit.symm).1 PUnit.unit = _
      rw [eqToHom_measCat_apply]
    have hpair : (cast (hCarrier X M.tensorUnit).symm ((𝟙 X : X ⟶ X).1 x, uY.1 y)) =
        cast (hCarrier X M.tensorUnit).symm
          (x, cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit) := by
      rw [huY]
      rfl
    rw [hpair, hRightUnitorHom X (x, PUnit.unit)]
  have hsnd : @Measurable (X × Y) Y m _ Prod.snd := by
    let uX : X ⟶ M.tensorUnit := measToUnit X ≫ eqToHom hUnit.symm
    let f : @MeasCat.of (X × Y) m ⟶ Y :=
      eqToHom hTensor.symm ≫ M.tensorHom uX (𝟙 Y) ≫ (M.leftUnitor Y).hom
    have hf : @Measurable (X × Y) Y m _ f.1 := f.2
    convert hf using 1
    ext ⟨x, y⟩
    change y =
      (M.leftUnitor Y).hom.1 ((M.tensorHom uX (𝟙 Y)).1 ((eqToHom hTensor.symm).1 (x, y)))
    rw [eqToHom_measCat_apply, hTensorHom uX (𝟙 Y)]
    have huX : uX.1 x = cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit := by
      change (eqToHom hUnit.symm).1 PUnit.unit = _
      rw [eqToHom_measCat_apply]
    have hpair : (cast (hCarrier M.tensorUnit Y).symm (uX.1 x, (𝟙 Y : Y ⟶ Y).1 y)) =
        cast (hCarrier M.tensorUnit Y).symm
          (cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit, y) := by
      rw [huX]
      rfl
    rw [hpair, hLeftUnitorHom Y (PUnit.unit, y)]
  exact normalForm_sigmaAlgebra_sandwich hfst hsnd hleft hright

end Papers.arxiv_1612_05939
