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

public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Preliminaries and the Giry Monad on `MeasCat`

This module formalizes Sections 1.1 and 1.2 of Tetsuya Sato, *The Giry Monad is not Strong for the
Canonical Symmetric Monoidal Closed Structure on Meas* (`arXiv:1612.05939`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1612_05939.measCatCartesianMonoidal`,
  `Papers.arxiv_1612_05939.measCatCartesianBraided`: the cartesian symmetric monoidal structure on
  `MeasCat.{u}` given by the singleton measurable space `MeasCat.of PUnit` and binary product
  measurable spaces `MeasCat.of (X × Y)`, together with explicit projection, pairing, unitor,
  associator, and braiding evaluation lemmas.
- `Papers.arxiv_1612_05939.measurable_indicator_one_iff`,
  `Papers.arxiv_1612_05939.volume_Ico_real_eq`,
  `Papers.arxiv_1612_05939.volume_singleton_real`,
  `Papers.arxiv_1612_05939.volume_countable_real`: indicator measurability and Borel measure
  properties on `ℝ` from Section 1.1.
- `Papers.arxiv_1612_05939.measurableSpace_probabilityMeasure_eq_iSup`,
  `Papers.arxiv_1612_05939.measurableSpace_probabilityMeasure_eq_iSup_nnreal`: characterization of
  the Giry $\sigma$-algebra on `ProbabilityMeasure X` as the coarsest $\sigma$-algebra making all
  evaluation maps $\nu \mapsto \nu(A)$ ($A \in \Sigma_X$) measurable.
- `Papers.arxiv_1612_05939.ProbabilityMeasure.dirac`,
  `Papers.arxiv_1612_05939.ProbabilityMeasure.join`,
  `Papers.arxiv_1612_05939.ProbabilityMeasure.kleisliLift`,
  `Papers.arxiv_1612_05939.giryProbFunctor`, `Papers.arxiv_1612_05939.giryProbMonad`,
  `Papers.arxiv_1612_05939.giryProbKleisliLift`: the probability Giry monad on `MeasCat.{u}` and
  its integral Kleisli lifting formula.
- `Papers.arxiv_1612_05939.SubprobabilityMeasure`,
  `Papers.arxiv_1612_05939.girySubprobFunctor`, `Papers.arxiv_1612_05939.girySubprobMonad`:
  the subprobability variant $\mathcal{G}_{\mathrm{sub}}$ of the Giry monad on `MeasCat.{u}`.
- `Papers.arxiv_1612_05939.giryProbCartesianRightStrength`,
  `Papers.arxiv_1612_05939.giryProbCartesianLeftStrength`,
  `Papers.arxiv_1612_05939.isCommutative_giryProbCartesianRightStrength`: the commutative
  cartesian tensorial strength on `giryProbMonad` given by the product measure
  $\delta_x \times \nu$.
-/

@[expose] public section

namespace Papers.arxiv_1612_05939

open CategoryTheory MeasureTheory
open scoped ENNReal NNReal
universe u
noncomputable section
section Section1_1

/-- Chosen terminal cone in `MeasCat.{u}` with vertex `MeasCat.of PUnit.{u + 1}`. -/
def measCatTerminalCone : Limits.LimitCone (Functor.empty.{0} MeasCat.{u}) where
  cone := Limits.asEmptyCone (MeasCat.of PUnit.{u + 1})
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨fun _ ↦ PUnit.unit, measurable_const⟩)
    (fun _ _ ↦ Subtype.ext <| funext fun _ ↦ Subsingleton.elim _ _)

/-- Chosen binary product cone in `MeasCat.{u}` with vertex `MeasCat.of (X × Y)` equipped with the
product $\sigma$-algebra. -/
def measCatBinaryProdCone (X Y : MeasCat.{u}) : Limits.LimitCone (Limits.pair X Y) where
  cone := Limits.BinaryFan.mk (P := MeasCat.of (X × Y))
    ⟨Prod.fst, measurable_fst⟩ ⟨Prod.snd, measurable_snd⟩
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun z ↦ (f.1 z, g.1 z), f.2.prodMk g.2⟩)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ hm₁ hm₂ ↦ Subtype.ext <| funext fun z ↦
      Prod.ext (congr_fun (congr_arg Subtype.val hm₁) z)
        (congr_fun (congr_arg Subtype.val hm₂) z))

/-- The cartesian monoidal category structure on `MeasCat.{u}` induced by `PUnit` and product
measurable spaces `X × Y`. Declared as an `@[instance_reducible] def` rather than a global
instance so it does not clash with the canonical symmetric monoidal closed structure on
`MeasCat.{u}`. -/
@[instance_reducible]
def measCatCartesianMonoidal : CartesianMonoidalCategory MeasCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts measCatTerminalCone measCatBinaryProdCone

section
attribute [local instance] measCatCartesianMonoidal

/-- The symmetric braiding on `MeasCat.{u}` induced by `measCatCartesianMonoidal`. -/
@[instance_reducible]
def measCatCartesianBraided : BraidedCategory MeasCat.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

attribute [local instance] measCatCartesianBraided

/-- The symmetric monoidal category instance on `MeasCat.{u}` induced by
`measCatCartesianMonoidal` and `measCatCartesianBraided`. -/
@[instance_reducible]
def measCatCartesianSymmetric : SymmetricCategory MeasCat.{u} where
  symmetry _ _ := by ext <;> simp

end

section CartesianAPI
attribute [local instance] measCatCartesianMonoidal measCatCartesianSymmetric
open MonoidalCategory BraidedCategory

/-- Under `measCatCartesianMonoidal`, the tensor product `X ⊗ Y` is `MeasCat.of (X × Y)`. -/
@[simp] lemma measCatCartesianMonoidal_tensorObj (X Y : MeasCat.{u}) :
    X ⊗ Y = MeasCat.of (X × Y) := rfl

/-- Under `measCatCartesianMonoidal`, the tensor unit `𝟙_ MeasCat.{u}` is `MeasCat.of PUnit`. -/
@[simp] lemma measCatCartesianMonoidal_tensorUnit :
    (𝟙_ MeasCat.{u}) = MeasCat.of PUnit.{u + 1} := rfl

/-- Under `measCatCartesianMonoidal`, the first projection `fst X Y` is `Prod.fst`. -/
@[simp] lemma measCatCartesianMonoidal_fst (X Y : MeasCat.{u}) :
    CartesianMonoidalCategory.fst X Y = ⟨Prod.fst, measurable_fst⟩ := rfl

/-- Under `measCatCartesianMonoidal`, the second projection `snd X Y` is `Prod.snd`. -/
@[simp] lemma measCatCartesianMonoidal_snd (X Y : MeasCat.{u}) :
    CartesianMonoidalCategory.snd X Y = ⟨Prod.snd, measurable_snd⟩ := rfl

/-- Under `measCatCartesianMonoidal`, `lift f g` pairs `f` and `g` pointwise. -/
@[simp] lemma measCatCartesianMonoidal_lift {T X Y : MeasCat.{u}} (f : T ⟶ X) (g : T ⟶ Y) :
    CartesianMonoidalCategory.lift f g = ⟨fun z ↦ (f.1 z, g.1 z), f.2.prodMk g.2⟩ := rfl

/-- Under `measCatCartesianMonoidal`, left whiskering applies `g` to the second coordinate. -/
@[simp] lemma measCatCartesianMonoidal_whiskerLeft (X : MeasCat.{u}) {Y Z : MeasCat.{u}}
    (g : Y ⟶ Z) : (X ◁ g).1 = fun p ↦ (p.1, g.1 p.2) := rfl

/-- Under `measCatCartesianMonoidal`, right whiskering applies `f` to the first coordinate. -/
@[simp] lemma measCatCartesianMonoidal_whiskerRight {X Y : MeasCat.{u}} (f : X ⟶ Y)
    (Z : MeasCat.{u}) : (f ▷ Z).1 = fun p ↦ (f.1 p.1, p.2) := rfl

/-- Under `measCatCartesianMonoidal`, `f ⊗ₘ g` acts componentwise as `Prod.map f.1 g.1`. -/
@[simp] lemma measCatCartesianMonoidal_tensorHom {X₁ X₂ Y₁ Y₂ : MeasCat.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) : (f ⊗ₘ g).1 = Prod.map f.1 g.1 := rfl

/-- Under `measCatCartesianMonoidal`, `(λ_ X).hom` is the second projection. -/
@[simp] lemma measCatCartesianMonoidal_leftUnitor_hom (X : MeasCat.{u}) :
    (λ_ X).hom = ⟨Prod.snd, measurable_snd⟩ := rfl

/-- Under `measCatCartesianMonoidal`, `(ρ_ X).hom` is the first projection. -/
@[simp] lemma measCatCartesianMonoidal_rightUnitor_hom (X : MeasCat.{u}) :
    (ρ_ X).hom = ⟨Prod.fst, measurable_fst⟩ := rfl

/-- Under `measCatCartesianMonoidal`, `(α_ X Y Z).hom` is `MeasurableEquiv.prodAssoc`. -/
@[simp] lemma measCatCartesianMonoidal_associator_hom_apply (X Y Z : MeasCat.{u})
    (p : (X × Y) × Z) : (α_ X Y Z).hom.1 p = MeasurableEquiv.prodAssoc p := rfl

/-- Under `measCatCartesianBraided`, `(β_ X Y).hom` is `Prod.swap`. -/
@[simp] lemma measCatCartesianBraided_braiding_hom (X Y : MeasCat.{u}) :
    (β_ X Y).hom = ⟨Prod.swap, measurable_swap⟩ := rfl

end CartesianAPI

/-- The real-valued indicator function $\chi_A : X \to \mathbb{R}$ of a subset $A \subseteq X$ is
measurable if and only if $A$ is a measurable set (Section 1.1 of `arXiv:1612.05939`). -/
theorem measurable_indicator_one_iff {X : Type*} [MeasurableSpace X] {A : Set X} :
    Measurable (Set.indicator A (1 : X → ℝ)) ↔ MeasurableSet A := by
  refine ⟨fun h ↦ ?_, fun hA ↦ measurable_one.indicator hA⟩
  have hpre : Set.indicator A (1 : X → ℝ) ⁻¹' {(1 : ℝ)} = A := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← hpre]
  exact h (measurableSet_singleton (1 : ℝ))

/-- The Borel/Lebesgue measure on `ℝ` assigns `ENNReal.ofReal (b - a)` to the half-open interval
`[a, b)` (Section 1.1 of `arXiv:1612.05939`). -/
theorem volume_Ico_real_eq (a b : ℝ) :
    volume (Set.Ico a b) = ENNReal.ofReal (b - a) := Real.volume_Ico

/-- Every singleton `{r}` in `ℝ` has Borel measure zero (Section 1.1 of `arXiv:1612.05939`). -/
theorem volume_singleton_real (r : ℝ) : volume ({r} : Set ℝ) = 0 := Real.volume_singleton

/-- Every countable subset of `ℝ` has Borel measure zero (Section 1.1 of `arXiv:1612.05939`). -/
theorem volume_countable_real {A : Set ℝ} (hA : A.Countable) : volume A = 0 :=
  hA.measure_zero volume

end Section1_1

section Section1_2

/-- The Giry $\sigma$-algebra on `ProbabilityMeasure X` is the coarsest $\sigma$-algebra making
the evaluation maps $\nu \mapsto (\nu : \mathrm{Measure}\ X)(A)$ measurable for all $A \in \Sigma_X$
(Section 1.2 of `arXiv:1612.05939`). -/
theorem measurableSpace_probabilityMeasure_eq_iSup (X : Type*) [MeasurableSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
      ⨆ (A : Set X) (_ : MeasurableSet A),
        MeasurableSpace.comap (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) A) inferInstance := by
  change MeasurableSpace.comap ProbabilityMeasure.toMeasure
      (⨆ (s : Set X) (_ : MeasurableSet s), (borel ℝ≥0∞).comap fun μ : Measure X ↦ μ s) = _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- Equivalent characterization of the Giry $\sigma$-algebra on `ProbabilityMeasure X` using the
`ℝ≥0`-valued evaluation maps $\nu \mapsto \nu(A)$ ($A \in \Sigma_X$). -/
theorem measurableSpace_probabilityMeasure_eq_iSup_nnreal (X : Type*) [MeasurableSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
      ⨆ (A : Set X) (_ : MeasurableSet A),
        MeasurableSpace.comap (fun ν : ProbabilityMeasure X ↦ ν A) inferInstance := by
  have hcoe : MeasurableSpace.comap ENNReal.ofNNReal (inferInstance : MeasurableSpace ℝ≥0∞) =
      (inferInstance : MeasurableSpace ℝ≥0) := by
    refine le_antisymm ENNReal.continuous_coe.measurable.comap_le ?_
    calc
      (inferInstance : MeasurableSpace ℝ≥0)
        = MeasurableSpace.comap (ENNReal.toNNReal ∘ ENNReal.ofNNReal) inferInstance := by
            have hfun : ENNReal.toNNReal ∘ ENNReal.ofNNReal = (id : ℝ≥0 → ℝ≥0) := by
              funext x
              simp
            rw [hfun, MeasurableSpace.comap_id]
      _ = MeasurableSpace.comap ENNReal.ofNNReal
            (MeasurableSpace.comap ENNReal.toNNReal inferInstance) :=
            MeasurableSpace.comap_comp.symm
      _ ≤ MeasurableSpace.comap ENNReal.ofNNReal inferInstance :=
            MeasurableSpace.comap_mono ENNReal.measurable_toNNReal.comap_le
  rw [measurableSpace_probabilityMeasure_eq_iSup]
  refine iSup_congr fun A ↦ iSup_congr fun _ ↦ ?_
  have hcomp : (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) A) =
      ENNReal.ofNNReal ∘ (fun ν : ProbabilityMeasure X ↦ ν A) := by
    funext ν
    exact (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure ν A).symm
  rw [hcomp, ← MeasurableSpace.comap_comp, hcoe]

/-- Coercion `ProbabilityMeasure.toMeasure` is measurable. -/
lemma measurable_probabilityMeasure_toMeasure {X : Type*} [MeasurableSpace X] :
    Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure X → Measure X) :=
  measurable_subtype_coe

/-- The Dirac probability measure $\delta_x$ concentrated at $x \in X$. -/
def ProbabilityMeasure.dirac {X : Type*} [MeasurableSpace X] (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Underlying measure of `ProbabilityMeasure.dirac x`. -/
@[simp]
lemma ProbabilityMeasure.toMeasure_dirac {X : Type*} [MeasurableSpace X] (x : X) :
    (ProbabilityMeasure.dirac x : Measure X) = Measure.dirac x := rfl

/-- The Dirac map $x \mapsto \delta_x : X \to \mathcal{G}X$ is measurable. -/
lemma measurable_probabilityMeasure_dirac {X : Type*} [MeasurableSpace X] :
    Measurable (ProbabilityMeasure.dirac : X → ProbabilityMeasure X) :=
  Measure.measurable_dirac.subtype_mk

/-- Pushforward of probability measures along a measurable function $f : X \to Y$ is measurable. -/
lemma measurable_probabilityMeasure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) :
    Measurable (fun μ : ProbabilityMeasure X ↦ μ.map f) :=
  ((Measure.measurable_map f hf).comp measurable_probabilityMeasure_toMeasure).subtype_mk

/-- Pushing a probability measure on `ProbabilityMeasure X` forward along `toMeasure` and joining
yields a probability measure on `X`. -/
lemma isProbabilityMeasure_join_map_toMeasure {X : Type*} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) :
    IsProbabilityMeasure
      (Measure.join (Measure.map ProbabilityMeasure.toMeasure
        (M : Measure (ProbabilityMeasure X)))) := by
  rw [isProbabilityMeasure_iff, Measure.join_apply MeasurableSet.univ,
    lintegral_map (Measure.measurable_coe MeasurableSet.univ)
      measurable_probabilityMeasure_toMeasure]
  simp

/-- Monadic multiplication (join) $\mu_X : \mathcal{G}(\mathcal{G}X) \to \mathcal{G}X$ sending a
probability measure $M$ on $\mathcal{G}X$ to $A \mapsto \int \nu(A)\,dM(\nu)$. -/
def ProbabilityMeasure.join {X : Type*} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) : ProbabilityMeasure X :=
  ⟨Measure.join (Measure.map ProbabilityMeasure.toMeasure (M : Measure (ProbabilityMeasure X))),
    isProbabilityMeasure_join_map_toMeasure M⟩

/-- Underlying measure of `ProbabilityMeasure.join M`. -/
@[simp]
lemma ProbabilityMeasure.toMeasure_join {X : Type*} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) :
    (ProbabilityMeasure.join M : Measure X) =
      Measure.join
        (Measure.map ProbabilityMeasure.toMeasure (M : Measure (ProbabilityMeasure X))) := rfl

/-- Evaluation of `ProbabilityMeasure.join M` on a measurable set $A$. -/
lemma ProbabilityMeasure.toMeasure_join_apply {X : Type*} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) {A : Set X} (hA : MeasurableSet A) :
    (ProbabilityMeasure.join M : Measure X) A =
      ∫⁻ ν : ProbabilityMeasure X, (ν : Measure X) A ∂(M : Measure (ProbabilityMeasure X)) := by
  rw [ProbabilityMeasure.toMeasure_join, Measure.join_apply hA,
    lintegral_map (Measure.measurable_coe hA) measurable_probabilityMeasure_toMeasure]

/-- The monadic multiplication map `ProbabilityMeasure.join` is measurable. -/
lemma measurable_probabilityMeasure_join {X : Type*} [MeasurableSpace X] :
    Measurable (ProbabilityMeasure.join : ProbabilityMeasure (ProbabilityMeasure X) →
      ProbabilityMeasure X) :=
  (Measure.measurable_join.comp
    ((Measure.measurable_map ProbabilityMeasure.toMeasure
        measurable_probabilityMeasure_toMeasure).comp
      measurable_probabilityMeasure_toMeasure)).subtype_mk

/-- Kleisli lifting $f^\sharp(\mu) = \mu_Y(\mathcal{G}f(\mu))$ on `ProbabilityMeasure`. -/
def ProbabilityMeasure.kleisliLift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → ProbabilityMeasure Y) (μ : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  ProbabilityMeasure.join (μ.map f)

/-- Integral formula for `ProbabilityMeasure.kleisliLift` when $f$ is measurable. -/
lemma ProbabilityMeasure.toMeasure_kleisliLift_apply {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ProbabilityMeasure Y} (hf : Measurable f)
    (μ : ProbabilityMeasure X) {A : Set Y} (hA : MeasurableSet A) :
    (ProbabilityMeasure.kleisliLift f μ : Measure Y) A =
      ∫⁻ x, (f x : Measure Y) A ∂(μ : Measure X) := by
  have heval : Measurable (fun ν : ProbabilityMeasure Y ↦ (ν : Measure Y) A) :=
    (Measure.measurable_coe hA).comp measurable_probabilityMeasure_toMeasure
  rw [ProbabilityMeasure.kleisliLift, ProbabilityMeasure.toMeasure_join_apply _ hA,
    ProbabilityMeasure.toMeasure_map, lintegral_map heval hf]

/-- Object map `X ↦ MeasCat.of (ProbabilityMeasure X)` of the probability Giry monad. -/
abbrev giryProbObj (X : MeasCat.{u}) : MeasCat.{u} :=
  MeasCat.of (ProbabilityMeasure X)

/-- The probability Giry endofunctor $\mathcal{G} : \mathbf{Meas} \to \mathbf{Meas}$ sending a
measurable space $X$ to `ProbabilityMeasure X` and $f : X \to Y$ to pushforward $\mu \mapsto f_*\mu$
(Section 1.2 of `arXiv:1612.05939`). -/
def giryProbFunctor : MeasCat.{u} ⥤ MeasCat.{u} where
  obj := giryProbObj
  map f := ⟨fun μ : ProbabilityMeasure _ ↦ μ.map f.1, measurable_probabilityMeasure_map f.2⟩
  map_id x := Subtype.ext <| funext fun μ : ProbabilityMeasure x.carrier ↦
    ProbabilityMeasure.toMeasure_injective <| by
      change Measure.map id (μ : Measure x.carrier) = (μ : Measure x.carrier)
      simp
  map_comp f g := Subtype.ext <| funext fun μ : ProbabilityMeasure _ ↦
    ProbabilityMeasure.toMeasure_injective <| by
      change Measure.map (g.1 ∘ f.1) (μ : Measure _) =
        Measure.map g.1 (Measure.map f.1 (μ : Measure _))
      exact (Measure.map_map g.2 f.2).symm

/-- The probability Giry monad $\mathcal{G} = (\mathcal{G}, \eta, \mu)$ on `MeasCat.{u}`
(Section 1.2 of `arXiv:1612.05939`). -/
def giryProbMonad : CategoryTheory.Monad MeasCat.{u} where
  toFunctor := giryProbFunctor.{u}
  η :=
    { app := fun _ ↦ ⟨ProbabilityMeasure.dirac, measurable_probabilityMeasure_dirac⟩
      naturality := fun _ _ f ↦ Subtype.ext <| funext fun x ↦
        ProbabilityMeasure.toMeasure_injective <| (Measure.map_dirac' f.2 x).symm }
  μ :=
    { app := fun _ ↦ ⟨ProbabilityMeasure.join, measurable_probabilityMeasure_join⟩
      naturality := fun {x y} f ↦ Subtype.ext <| funext fun M ↦ by
        dsimp only [giryProbFunctor, giryProbObj] at M ⊢
        refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ ?_
        have heval : Measurable
            (fun ν : ProbabilityMeasure y.carrier ↦ (ν : Measure y.carrier) A) :=
          (Measure.measurable_coe hA).comp measurable_probabilityMeasure_toMeasure
        change (ProbabilityMeasure.join (M.map fun ν : ProbabilityMeasure x.carrier ↦ ν.map f.1) :
          Measure y.carrier) A = ((ProbabilityMeasure.join M).map f.1 : Measure y.carrier) A
        rw [ProbabilityMeasure.toMeasure_join_apply
            (M.map fun ν : ProbabilityMeasure x.carrier ↦ ν.map f.1) hA,
          ProbabilityMeasure.toMeasure_map,
          lintegral_map heval (measurable_probabilityMeasure_map f.2),
          ProbabilityMeasure.toMeasure_map, Measure.map_apply f.2 hA,
          ProbabilityMeasure.toMeasure_join_apply M (f.2 hA)]
        refine lintegral_congr fun ν ↦ ?_
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply f.2 hA] }
  assoc x := Subtype.ext <| funext fun T ↦ by
    dsimp only [giryProbFunctor, giryProbObj] at T ⊢
    refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ ?_
    have heval : Measurable (fun ν : ProbabilityMeasure x.carrier ↦ (ν : Measure x.carrier) A) :=
      (Measure.measurable_coe hA).comp measurable_probabilityMeasure_toMeasure
    change (ProbabilityMeasure.join (T.map ProbabilityMeasure.join) : Measure x.carrier) A =
      (ProbabilityMeasure.join (ProbabilityMeasure.join T) : Measure x.carrier) A
    rw [ProbabilityMeasure.toMeasure_join_apply (T.map ProbabilityMeasure.join) hA,
      ProbabilityMeasure.toMeasure_map,
      lintegral_map heval measurable_probabilityMeasure_join,
      ProbabilityMeasure.toMeasure_join_apply (ProbabilityMeasure.join T) hA,
      ProbabilityMeasure.toMeasure_join,
      Measure.lintegral_join heval.aemeasurable,
      lintegral_map (Measure.measurable_lintegral heval)
        measurable_probabilityMeasure_toMeasure]
    refine lintegral_congr fun M ↦ ?_
    exact ProbabilityMeasure.toMeasure_join_apply M hA
  left_unit x := Subtype.ext <| funext fun μ ↦ by
    dsimp only [giryProbFunctor, giryProbObj] at μ ⊢
    refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ ?_
    have heval : Measurable (fun ν : ProbabilityMeasure x.carrier ↦ (ν : Measure x.carrier) A) :=
      (Measure.measurable_coe hA).comp measurable_probabilityMeasure_toMeasure
    change (ProbabilityMeasure.join (ProbabilityMeasure.dirac μ) : Measure x.carrier) A =
      (μ : Measure x.carrier) A
    rw [ProbabilityMeasure.toMeasure_join_apply (ProbabilityMeasure.dirac μ) hA,
      ProbabilityMeasure.toMeasure_dirac, lintegral_dirac' _ heval]
  right_unit x := Subtype.ext <| funext fun μ ↦ by
    dsimp only [giryProbFunctor, giryProbObj] at μ ⊢
    refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ ?_
    have heval : Measurable (fun ν : ProbabilityMeasure x.carrier ↦ (ν : Measure x.carrier) A) :=
      (Measure.measurable_coe hA).comp measurable_probabilityMeasure_toMeasure
    change (ProbabilityMeasure.join (μ.map ProbabilityMeasure.dirac) : Measure x.carrier) A =
      (μ : Measure x.carrier) A
    rw [ProbabilityMeasure.toMeasure_join_apply (μ.map ProbabilityMeasure.dirac) hA,
      ProbabilityMeasure.toMeasure_map,
      lintegral_map heval measurable_probabilityMeasure_dirac]
    simp [Measure.dirac_apply' _ hA, lintegral_indicator hA]

/-- Canonical measurable isomorphism between `(giryProbMonad.obj X).carrier` and
`ProbabilityMeasure X`. -/
def giryProbCarrierEquiv (X : MeasCat.{u}) :
    (giryProbMonad.obj X).carrier ≃ᵐ ProbabilityMeasure X where
  toEquiv :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_id
  measurable_invFun := measurable_id

@[simp]
lemma giryProbCarrierEquiv_map {X Y : MeasCat.{u}} (f : X ⟶ Y) (μ : ProbabilityMeasure X) :
    giryProbCarrierEquiv Y ((giryProbMonad.map f).1 ((giryProbCarrierEquiv X).symm μ)) =
      μ.map f.1 := by
  dsimp [giryProbCarrierEquiv, giryProbMonad, giryProbFunctor]
  rfl

@[simp]
lemma giryProbCarrierEquiv_η (X : MeasCat.{u}) (x : X) :
    giryProbCarrierEquiv X ((giryProbMonad.η.app X).1 x) = ProbabilityMeasure.dirac x := by
  dsimp [giryProbCarrierEquiv, giryProbMonad, giryProbFunctor]
  rfl

@[simp]
lemma giryProbCarrierEquiv_μ (X : MeasCat.{u})
    (M : ProbabilityMeasure (giryProbMonad.obj X).carrier) :
    giryProbCarrierEquiv X
        ((giryProbMonad.μ.app X).1 ((giryProbCarrierEquiv (giryProbMonad.obj X)).symm M)) =
      ProbabilityMeasure.join (M.map (giryProbCarrierEquiv X)) := by
  refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun A _ ↦ ?_
  rw [ProbabilityMeasure.toMeasure_join]
  have hid : ProbabilityMeasure.toMeasure ((giryProbCarrierEquiv (giryProbMonad.obj X)).symm M) =
      ProbabilityMeasure.toMeasure (M.map (giryProbCarrierEquiv X)) :=
    (@Measure.map_id (ProbabilityMeasure X.carrier)
      (giryProbMonad.obj X).str (ProbabilityMeasure.toMeasure M)).symm
  exact congr_fun (congr_arg (⇑) (congr_arg Measure.join
    (congr_arg (Measure.map ProbabilityMeasure.toMeasure) hid))) A

/-- Categorical Kleisli lifting $f^\sharp : \mathcal{G}X \to \mathcal{G}Y$ of a Kleisli arrow
$f : X \to \mathcal{G}Y$ in `MeasCat.{u}`. -/
def giryProbKleisliLift {X Y : MeasCat.{u}} (f : X ⟶ giryProbMonad.obj Y) :
    giryProbMonad.obj X ⟶ giryProbMonad.obj Y :=
  giryProbMonad.map f ≫ giryProbMonad.μ.app Y

private lemma probabilityMeasure_map_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : ProbabilityMeasure α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

lemma giryProbCarrierEquiv_kleisliLift_symm {X Y : MeasCat.{u}}
    (f : X ⟶ giryProbMonad.obj Y) (μ : ProbabilityMeasure X) :
    giryProbCarrierEquiv Y ((giryProbKleisliLift f).1 ((giryProbCarrierEquiv X).symm μ)) =
      ProbabilityMeasure.kleisliLift (fun x ↦ giryProbCarrierEquiv Y (f.1 x)) μ := by
  change giryProbCarrierEquiv Y
      ((giryProbMonad.μ.app Y).1
        ((giryProbMonad.map f).1 ((giryProbCarrierEquiv X).symm μ))) = _
  rw [← MeasurableEquiv.symm_apply_apply (giryProbCarrierEquiv (giryProbMonad.obj Y))
      ((giryProbMonad.map f).1 ((giryProbCarrierEquiv X).symm μ)),
    giryProbCarrierEquiv_μ, giryProbCarrierEquiv_map, ProbabilityMeasure.kleisliLift]
  congr 1
  exact probabilityMeasure_map_map μ f.2 (giryProbCarrierEquiv Y).measurable

/-- Explicit integral formula $f^\sharp(\mu)(A) = \int_X f(x)(A)\,d\mu(x)$ for the Kleisli
lifting of $f : X \to \mathcal{G}Y$ (Section 1.2 of `arXiv:1612.05939`). -/
theorem giryProbKleisliLift_apply {X Y : MeasCat.{u}} (f : X ⟶ giryProbMonad.obj Y)
    (μ : ProbabilityMeasure X) {A : Set Y} (hA : MeasurableSet A) :
    (ProbabilityMeasure.toMeasure
        (giryProbCarrierEquiv Y ((giryProbKleisliLift f).1 ((giryProbCarrierEquiv X).symm μ)))) A =
      ∫⁻ x, (ProbabilityMeasure.toMeasure (giryProbCarrierEquiv Y (f.1 x))) A
        ∂(μ : Measure X) := by
  rw [giryProbCarrierEquiv_kleisliLift_symm]
  exact ProbabilityMeasure.toMeasure_kleisliLift_apply
    ((giryProbCarrierEquiv Y).measurable.comp f.2) μ hA

/-- Subprobability measures on a measurable space $\Omega$: measures $\mu$ with $\mu(\Omega) \le 1$
(Section 1.2 of `arXiv:1612.05939`). -/
def SubprobabilityMeasure (Ω : Type*) [MeasurableSpace Ω] : Type _ :=
  { μ : Measure Ω // μ Set.univ ≤ 1 }

namespace SubprobabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coercion from `SubprobabilityMeasure Ω` to `Measure Ω`. -/
@[coe] def toMeasure : SubprobabilityMeasure Ω → Measure Ω := Subtype.val

instance : Coe (SubprobabilityMeasure Ω) (Measure Ω) := ⟨toMeasure⟩

@[simp, norm_cast] lemma coe_mk (μ : Measure Ω) (hμ) : toMeasure ⟨μ, hμ⟩ = μ := rfl

@[simp] theorem val_eq_toMeasure (ν : SubprobabilityMeasure Ω) : ν.val = (ν : Measure Ω) := rfl

theorem toMeasure_injective : Function.Injective ((↑) : SubprobabilityMeasure Ω → Measure Ω) :=
  Subtype.coe_injective

instance (ν : SubprobabilityMeasure Ω) : IsFiniteMeasure (ν : Measure Ω) :=
  ⟨lt_of_le_of_lt ν.2 ENNReal.one_lt_top⟩

@[macro_inline] instance instFunLike : FunLike (SubprobabilityMeasure Ω) (Set Ω) ℝ≥0 where
  coe μ s := ((μ : Measure Ω) s).toNNReal
  coe_injective μ ν h := toMeasure_injective <| Measure.ext fun s _ ↦ by
    simpa [ENNReal.toNNReal_eq_toNNReal_iff, measure_ne_top] using congr($h s)

@[ext] theorem eq_of_forall_toMeasure_apply_eq (μ ν : SubprobabilityMeasure Ω)
    (h : ∀ s : Set Ω, MeasurableSet s → (μ : Measure Ω) s = (ν : Measure Ω) s) : μ = ν :=
  toMeasure_injective <| Measure.ext fun s hs ↦ h s hs

/-- Subtype Giry $\sigma$-algebra on `SubprobabilityMeasure Ω`. -/
instance instMeasurableSpace : MeasurableSpace (SubprobabilityMeasure Ω) :=
  inferInstanceAs <| MeasurableSpace (Subtype _)

/-- Coercion `SubprobabilityMeasure.toMeasure` is measurable. -/
lemma measurable_toMeasure : Measurable (toMeasure : SubprobabilityMeasure Ω → Measure Ω) :=
  measurable_subtype_coe

/-- The Dirac subprobability measure $\delta_x$ at $x \in \Omega$. -/
def dirac (x : Ω) : SubprobabilityMeasure Ω := ⟨Measure.dirac x, by simp⟩

@[simp] lemma toMeasure_dirac (x : Ω) : (dirac x : Measure Ω) = Measure.dirac x := rfl

/-- Measurability of $x \mapsto \delta_x : \Omega \to \mathcal{G}_{\mathrm{sub}}\Omega$. -/
lemma measurable_dirac : Measurable (dirac : Ω → SubprobabilityMeasure Ω) :=
  Measure.measurable_dirac.subtype_mk

/-- Pushforward of a subprobability measure along a measurable function $f : \Omega \to \Omega'$. -/
def map {Ω' : Type*} [MeasurableSpace Ω'] (f : Ω → Ω') (hf : Measurable f)
    (ν : SubprobabilityMeasure Ω) : SubprobabilityMeasure Ω' :=
  ⟨(ν : Measure Ω).map f, by
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
    exact ν.2⟩

@[simp] lemma toMeasure_map {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω → Ω'} (hf : Measurable f)
    (ν : SubprobabilityMeasure Ω) : (ν.map f hf : Measure Ω') = (ν : Measure Ω).map f := rfl

/-- Measurability of pushforward on `SubprobabilityMeasure`. -/
lemma measurable_map {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω → Ω'} (hf : Measurable f) :
    Measurable (fun ν : SubprobabilityMeasure Ω ↦ ν.map f hf) :=
  ((Measure.measurable_map f hf).comp measurable_toMeasure).subtype_mk

/-- Pushing a subprobability measure on `SubprobabilityMeasure Ω` forward along `toMeasure` and
joining yields a subprobability measure on `Ω`. -/
lemma join_univ_le (M : SubprobabilityMeasure (SubprobabilityMeasure Ω)) :
    (Measure.join (Measure.map toMeasure (M : Measure (SubprobabilityMeasure Ω)))) Set.univ ≤
      1 := by
  rw [Measure.join_apply MeasurableSet.univ,
    lintegral_map (Measure.measurable_coe MeasurableSet.univ) measurable_toMeasure]
  calc
    ∫⁻ ν : SubprobabilityMeasure Ω, (ν : Measure Ω) Set.univ
        ∂(M : Measure (SubprobabilityMeasure Ω))
      ≤ ∫⁻ _ : SubprobabilityMeasure Ω, (1 : ℝ≥0∞)
          ∂(M : Measure (SubprobabilityMeasure Ω)) := lintegral_mono fun ν ↦ ν.2
    _ = (M : Measure (SubprobabilityMeasure Ω)) Set.univ := by simp
    _ ≤ 1 := M.2

/-- Monadic multiplication (join)
$\mu_\Omega : \mathcal{G}_{\mathrm{sub}}(\mathcal{G}_{\mathrm{sub}}\Omega) \to
\mathcal{G}_{\mathrm{sub}}\Omega$. -/
def join (M : SubprobabilityMeasure (SubprobabilityMeasure Ω)) : SubprobabilityMeasure Ω :=
  ⟨Measure.join (Measure.map toMeasure (M : Measure (SubprobabilityMeasure Ω))),
    join_univ_le M⟩

@[simp]
lemma toMeasure_join (M : SubprobabilityMeasure (SubprobabilityMeasure Ω)) :
    (join M : Measure Ω) =
      Measure.join (Measure.map toMeasure (M : Measure (SubprobabilityMeasure Ω))) := rfl

/-- Evaluation of `SubprobabilityMeasure.join M` on a measurable set `A`. -/
lemma toMeasure_join_apply (M : SubprobabilityMeasure (SubprobabilityMeasure Ω))
    {A : Set Ω} (hA : MeasurableSet A) :
    (join M : Measure Ω) A =
      ∫⁻ ν : SubprobabilityMeasure Ω, (ν : Measure Ω) A
        ∂(M : Measure (SubprobabilityMeasure Ω)) := by
  rw [toMeasure_join, Measure.join_apply hA,
    lintegral_map (Measure.measurable_coe hA) measurable_toMeasure]

/-- Measurability of `SubprobabilityMeasure.join`. -/
lemma measurable_join :
    Measurable (join : SubprobabilityMeasure (SubprobabilityMeasure Ω) → SubprobabilityMeasure Ω) :=
  (Measure.measurable_join.comp
    ((Measure.measurable_map toMeasure measurable_toMeasure).comp
      measurable_toMeasure)).subtype_mk

/-- Evaluation at a measurable set `A` is measurable on `SubprobabilityMeasure Ω`. -/
lemma measurable_eval {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (fun ν : SubprobabilityMeasure Ω ↦ (ν : Measure Ω) A) :=
  (Measure.measurable_coe hA).comp measurable_toMeasure

end SubprobabilityMeasure

/-- The subprobability Giry endofunctor $\mathcal{G}_{\mathrm{sub}}$ on `MeasCat.{u}`
(Section 1.2 of `arXiv:1612.05939`). -/
def girySubprobFunctor : MeasCat.{u} ⥤ MeasCat.{u} where
  obj X := MeasCat.of (SubprobabilityMeasure X)
  map f := ⟨fun ν ↦ ν.map f.1 f.2, SubprobabilityMeasure.measurable_map f.2⟩
  map_id _ := Subtype.ext <| funext fun _ ↦
    SubprobabilityMeasure.toMeasure_injective Measure.map_id
  map_comp f g := Subtype.ext <| funext fun _ ↦
    SubprobabilityMeasure.toMeasure_injective (Measure.map_map g.2 f.2).symm

/-- The subprobability Giry monad $\mathcal{G}_{\mathrm{sub}}$ on `MeasCat.{u}`
(Section 1.2 of `arXiv:1612.05939`). -/
def girySubprobMonad : CategoryTheory.Monad MeasCat.{u} where
  toFunctor := girySubprobFunctor
  η :=
    { app := fun _ ↦ ⟨SubprobabilityMeasure.dirac, SubprobabilityMeasure.measurable_dirac⟩
      naturality := fun _ _ f ↦ Subtype.ext <| funext fun x ↦
        SubprobabilityMeasure.toMeasure_injective <| (Measure.map_dirac' f.2 x).symm }
  μ :=
    { app := fun _ ↦ ⟨SubprobabilityMeasure.join, SubprobabilityMeasure.measurable_join⟩
      naturality := fun X _ f ↦ Subtype.ext <|
        funext fun (M : SubprobabilityMeasure (SubprobabilityMeasure X)) ↦
          SubprobabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ by
            change (SubprobabilityMeasure.join
              (M.map (fun ν : SubprobabilityMeasure _ ↦ ν.map f.1 f.2)
                (SubprobabilityMeasure.measurable_map f.2)) : Measure _) A =
              ((SubprobabilityMeasure.join M).map f.1 f.2 : Measure _) A
            rw [SubprobabilityMeasure.toMeasure_join_apply _ hA,
              SubprobabilityMeasure.toMeasure_map,
              lintegral_map (SubprobabilityMeasure.measurable_eval hA)
                (SubprobabilityMeasure.measurable_map f.2),
              SubprobabilityMeasure.toMeasure_map, Measure.map_apply f.2 hA,
              SubprobabilityMeasure.toMeasure_join_apply _ (f.2 hA)]
            refine lintegral_congr fun ν ↦ ?_
            rw [SubprobabilityMeasure.toMeasure_map, Measure.map_apply f.2 hA] }
  assoc X := Subtype.ext <|
    funext fun (T : SubprobabilityMeasure (SubprobabilityMeasure (SubprobabilityMeasure X))) ↦
      SubprobabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ by
        change (SubprobabilityMeasure.join
            (T.map SubprobabilityMeasure.join SubprobabilityMeasure.measurable_join) :
          Measure X) A =
          (SubprobabilityMeasure.join (SubprobabilityMeasure.join T) : Measure X) A
        rw [SubprobabilityMeasure.toMeasure_join_apply _ hA, SubprobabilityMeasure.toMeasure_map,
          lintegral_map (SubprobabilityMeasure.measurable_eval hA)
            SubprobabilityMeasure.measurable_join,
          SubprobabilityMeasure.toMeasure_join_apply _ hA, SubprobabilityMeasure.toMeasure_join,
          Measure.lintegral_join (SubprobabilityMeasure.measurable_eval hA).aemeasurable,
          lintegral_map (Measure.measurable_lintegral (SubprobabilityMeasure.measurable_eval hA))
            SubprobabilityMeasure.measurable_toMeasure]
        refine lintegral_congr fun M ↦ ?_
        exact SubprobabilityMeasure.toMeasure_join_apply M hA
  left_unit X := Subtype.ext <| funext fun (ν : SubprobabilityMeasure X) ↦
    SubprobabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ by
      change (SubprobabilityMeasure.join (SubprobabilityMeasure.dirac ν) : Measure _) A =
        (ν : Measure _) A
      rw [SubprobabilityMeasure.toMeasure_join_apply _ hA, SubprobabilityMeasure.toMeasure_dirac,
        lintegral_dirac' _ (SubprobabilityMeasure.measurable_eval hA)]
  right_unit X := Subtype.ext <| funext fun (ν : SubprobabilityMeasure X) ↦
    SubprobabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ by
      change (SubprobabilityMeasure.join
          (ν.map SubprobabilityMeasure.dirac SubprobabilityMeasure.measurable_dirac) :
        Measure _) A = (ν : Measure _) A
      rw [SubprobabilityMeasure.toMeasure_join_apply _ hA, SubprobabilityMeasure.toMeasure_map,
        lintegral_map (SubprobabilityMeasure.measurable_eval hA)
          SubprobabilityMeasure.measurable_dirac]
      simp [Measure.dirac_apply' _ hA, lintegral_indicator hA]

section CartesianStrength

attribute [local instance] measCatCartesianMonoidal measCatCartesianSymmetric

open MonoidalCategory BraidedCategory

/-- Measurability of `(ν, y) ↦ ν × δ_y` from `ProbabilityMeasure X × Y` to
`ProbabilityMeasure (X × Y)`. -/
lemma measurable_prod_dirac_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (fun p : ProbabilityMeasure X × Y ↦
      (p.1.toMeasure.prod (Measure.dirac p.2)).toProbabilityMeasure) :=
  (ProbabilityMeasure.measurable_fun_prod.comp
    (measurable_fst.prodMk (measurable_probabilityMeasure_dirac.comp measurable_snd))).subtype_mk

/-- Canonical measurable isomorphism between `(X ⊗ Y).carrier` and `X.carrier × Y.carrier`
under `measCatCartesianMonoidal`. -/
def measCatTensorEquiv (X Y : MeasCat.{u}) :
    (X ⊗ Y).carrier ≃ᵐ X.carrier × Y.carrier :=
  MeasurableEquiv.refl (X.carrier × Y.carrier)

/-- Canonical measurable isomorphism between `(giryProbMonad.obj (X ⊗ Y)).carrier` and
`ProbabilityMeasure (X.carrier × Y.carrier)`. -/
def giryProbProdTensorEquiv (X Y : MeasCat.{u}) :
    (giryProbMonad.{u}.obj (X ⊗ Y)).carrier ≃ᵐ ProbabilityMeasure (X.carrier × Y.carrier) :=
  (giryProbCarrierEquiv (X ⊗ Y)).trans
    { toEquiv :=
        { toFun := fun μ ↦ μ.map (measCatTensorEquiv X Y)
          invFun := fun ν ↦ ν.map (measCatTensorEquiv X Y).symm
          left_inv := fun μ ↦ ProbabilityMeasure.toMeasure_injective <| by
            rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
              Measure.map_map (measCatTensorEquiv X Y).symm.measurable
                (measCatTensorEquiv X Y).measurable]
            have hcomp : (⇑(measCatTensorEquiv X Y).symm ∘ ⇑(measCatTensorEquiv X Y)) = id := by
              funext p
              exact (measCatTensorEquiv X Y).symm_apply_apply p
            rw [hcomp, Measure.map_id]
          right_inv := fun ν ↦ ProbabilityMeasure.toMeasure_injective <| by
            rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
              Measure.map_map (measCatTensorEquiv X Y).measurable
                (measCatTensorEquiv X Y).symm.measurable]
            have hcomp : (⇑(measCatTensorEquiv X Y) ∘ ⇑(measCatTensorEquiv X Y).symm) = id := by
              funext p
              exact (measCatTensorEquiv X Y).apply_symm_apply p
            rw [hcomp, Measure.map_id] }
      measurable_toFun := measurable_probabilityMeasure_map (measCatTensorEquiv X Y).measurable
      measurable_invFun :=
        measurable_probabilityMeasure_map (measCatTensorEquiv X Y).symm.measurable }

private lemma measCatTensorEquiv_whiskerRight {X₁ X₂ : MeasCat.{u}} (f : X₁ ⟶ X₂)
    (Y : MeasCat.{u}) (x : X₁) (y : Y) :
    measCatTensorEquiv X₂ Y ((f ▷ Y).1 ((measCatTensorEquiv X₁ Y).symm (x, y))) = (f.1 x, y) := rfl

private lemma measCatTensorEquiv_tensorHom {X₁ X₂ Y₁ Y₂ : MeasCat.{u}} (f : X₁ ⟶ X₂)
    (g : Y₁ ⟶ Y₂) (x : X₁) (y : Y₁) :
    measCatTensorEquiv X₂ Y₂ ((f ⊗ₘ g).1 ((measCatTensorEquiv X₁ Y₁).symm (x, y))) =
      (f.1 x, g.1 y) := rfl

private lemma measCatTensorEquiv_rightUnitor_hom (X : MeasCat.{u}) (x : X)
    (u : (𝟙_ MeasCat.{u}).carrier) :
    ((ρ_ X).hom.1 ((measCatTensorEquiv X (𝟙_ MeasCat.{u})).symm (x, u))) = x := rfl

private lemma measCatTensorEquiv_associator_hom (X Y Z : MeasCat.{u}) (x : X) (y : Y) (z : Z) :
    measCatTensorEquiv X (Y ⊗ Z)
        ((α_ X Y Z).hom.1
          ((measCatTensorEquiv (X ⊗ Y) Z).symm ((measCatTensorEquiv X Y).symm (x, y), z))) =
      (x, (measCatTensorEquiv Y Z).symm (y, z)) := rfl

private lemma measCatTensorEquiv_braiding_hom (X Y : MeasCat.{u}) (x : X) (y : Y) :
    measCatTensorEquiv Y X ((β_ X Y).hom.1 ((measCatTensorEquiv X Y).symm (x, y))) = (y, x) := rfl

private lemma giryProbProdTensorEquiv_apply (X Y : MeasCat.{u})
    (z : (giryProbMonad.{u}.obj (X ⊗ Y)).carrier) :
    giryProbProdTensorEquiv X Y z =
      (giryProbCarrierEquiv (X ⊗ Y) z).map ⇑(measCatTensorEquiv X Y) := rfl

private lemma giryProbProdTensorEquiv_symm_apply (X Y : MeasCat.{u})
    (μ : ProbabilityMeasure (X.carrier × Y.carrier)) :
    (giryProbProdTensorEquiv X Y).symm μ =
      (giryProbCarrierEquiv (X ⊗ Y)).symm (μ.map ⇑(measCatTensorEquiv X Y).symm) := rfl

private lemma giryProbProdTensorEquiv_map {X₁ X₂ Y₁ Y₂ : MeasCat.{u}}
    (h : X₁ ⊗ Y₁ ⟶ X₂ ⊗ Y₂) (μ : ProbabilityMeasure (X₁.carrier × Y₁.carrier)) :
    giryProbProdTensorEquiv X₂ Y₂
        ((giryProbMonad.{u}.map h).1 ((giryProbProdTensorEquiv X₁ Y₁).symm μ)) =
      μ.map (fun p ↦ measCatTensorEquiv X₂ Y₂ (h.1 ((measCatTensorEquiv X₁ Y₁).symm p))) := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [giryProbProdTensorEquiv_apply, giryProbProdTensorEquiv_symm_apply, giryProbCarrierEquiv_map,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measCatTensorEquiv X₂ Y₂).measurable h.2,
    Measure.map_map ((measCatTensorEquiv X₂ Y₂).measurable.comp h.2)
      (measCatTensorEquiv X₁ Y₁).symm.measurable]
  rfl

private lemma giryProbProdTensorEquiv_η (X Y : MeasCat.{u}) (x : X) (y : Y) :
    giryProbProdTensorEquiv X Y
        ((giryProbMonad.{u}.η.app (X ⊗ Y)).1 ((measCatTensorEquiv X Y).symm (x, y))) =
      ProbabilityMeasure.dirac (x, y) := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [giryProbProdTensorEquiv_apply, giryProbCarrierEquiv_η, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_dirac, ProbabilityMeasure.toMeasure_dirac,
    Measure.map_dirac' (measCatTensorEquiv X Y).measurable, MeasurableEquiv.apply_symm_apply]

private lemma giryProbProdTensorEquiv_μ (X Y : MeasCat.{u})
    (M : ProbabilityMeasure (giryProbMonad.{u}.obj (X ⊗ Y)).carrier) :
    giryProbProdTensorEquiv X Y
        ((giryProbMonad.{u}.μ.app (X ⊗ Y)).1 ((giryProbCarrierEquiv _).symm M)) =
      ProbabilityMeasure.join (M.map ⇑(giryProbProdTensorEquiv X Y)) := by
  refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun A hA ↦ ?_
  have heval : Measurable (fun ν : ProbabilityMeasure (X.carrier × Y.carrier) ↦
      (ν : Measure (X.carrier × Y.carrier)) A) :=
    (Measure.measurable_coe hA).comp measurable_probabilityMeasure_toMeasure
  rw [giryProbProdTensorEquiv_apply, giryProbCarrierEquiv_μ, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measCatTensorEquiv X Y).measurable hA,
    ProbabilityMeasure.toMeasure_join_apply _ ((measCatTensorEquiv X Y).measurable hA),
    ProbabilityMeasure.toMeasure_join_apply _ hA]
  conv_rhs =>
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map heval (giryProbProdTensorEquiv X Y).measurable]
  have heval_pre : Measurable (fun ν : ProbabilityMeasure (X ⊗ Y).carrier ↦
      (ν : Measure (X ⊗ Y).carrier) (⇑(measCatTensorEquiv X Y) ⁻¹' A)) :=
    (Measure.measurable_coe ((measCatTensorEquiv X Y).measurable hA)).comp
      measurable_probabilityMeasure_toMeasure
  conv_lhs =>
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map heval_pre (giryProbCarrierEquiv (X ⊗ Y)).measurable]
  refine lintegral_congr fun ν ↦ ?_
  rw [giryProbProdTensorEquiv_apply, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measCatTensorEquiv X Y).measurable hA]

private lemma toMeasure_giryProbCarrierEquiv_prodTensorEquiv_symm (X Y : MeasCat.{u})
    (μ : ProbabilityMeasure (X.carrier × Y.carrier)) :
    ((giryProbCarrierEquiv (X ⊗ Y)) ((giryProbProdTensorEquiv X Y).symm μ)).toMeasure =
      μ.toMeasure.map ⇑(measCatTensorEquiv X Y).symm := by
  rw [giryProbProdTensorEquiv_symm_apply, MeasurableEquiv.apply_symm_apply,
    ProbabilityMeasure.toMeasure_map]

/-- Component morphism $\mathcal{G}X \times Y \to \mathcal{G}(X \times Y)$ sending
$(\nu, y) \mapsto \nu \times \delta_y$. -/
def giryProbRightStrengthApp (X Y : MeasCat.{u}) :
    giryProbMonad.{u}.obj X ⊗ Y ⟶ giryProbMonad.{u}.obj (X ⊗ Y) :=
  ⟨fun p ↦ (giryProbProdTensorEquiv X Y).symm
      (((giryProbCarrierEquiv X (measCatTensorEquiv _ Y p).1).toMeasure.prod
        (Measure.dirac (measCatTensorEquiv _ Y p).2)).toProbabilityMeasure),
    (giryProbProdTensorEquiv X Y).symm.measurable.comp
      (measurable_prod_dirac_right.comp
        (((giryProbCarrierEquiv X).measurable.comp
            (measurable_fst.comp (measCatTensorEquiv _ Y).measurable)).prodMk
          (measurable_snd.comp (measCatTensorEquiv _ Y).measurable)))⟩

private lemma giryProbRightStrengthApp_apply (X Y : MeasCat.{u})
    (ν : ProbabilityMeasure X) (y : Y) :
    giryProbProdTensorEquiv X Y
        ((giryProbRightStrengthApp.{u} X Y).1
          ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y))) =
      (ν.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure := by
  dsimp only [giryProbRightStrengthApp]
  rw [MeasurableEquiv.apply_symm_apply]
  refine ProbabilityMeasure.toMeasure_injective ?_
  simp only [Measure.coe_toProbabilityMeasure, MeasurableEquiv.apply_symm_apply]

/-- The right cartesian tensorial strength $\mathcal{G}X \times Y \to \mathcal{G}(X \times Y)$ of
`giryProbMonad`, sending $(\nu, y) \mapsto \nu \times \delta_y$ (Section 1.2 of
`arXiv:1612.05939`). -/
def giryProbCartesianRightStrength : giryProbMonad.{u}.RightStrength where
  app := giryProbRightStrengthApp.{u}
  naturality {X₁ X₂ Y₁ Y₂} f g :=
    Subtype.ext <| funext fun p ↦ by
      let ν := giryProbCarrierEquiv X₁ (measCatTensorEquiv _ Y₁ p).1
      let y := (measCatTensorEquiv _ Y₁ p).2
      have hν : (giryProbCarrierEquiv X₁).symm ν = (measCatTensorEquiv _ Y₁ p).1 :=
        MeasurableEquiv.symm_apply_apply _ _
      have hp : p = (measCatTensorEquiv _ Y₁).symm ((giryProbCarrierEquiv X₁).symm ν, y) := by
        rw [hν]
        exact ((measCatTensorEquiv _ Y₁).symm_apply_apply p).symm
      rw [hp]
      refine (giryProbProdTensorEquiv X₂ Y₂).injective ?_
      refine ProbabilityMeasure.toMeasure_injective <| Measure.ext_prod fun {s t} hs ht ↦ ?_
      have harg : (giryProbMonad.{u}.map f ⊗ₘ g).1
            ((measCatTensorEquiv _ Y₁).symm ((giryProbCarrierEquiv X₁).symm ν, y)) =
          (measCatTensorEquiv _ Y₂).symm ((giryProbCarrierEquiv X₂).symm (ν.map f.1), g.1 y) := by
        apply (measCatTensorEquiv _ Y₂).injective
        rw [measCatTensorEquiv_tensorHom, MeasurableEquiv.apply_symm_apply, Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        apply (giryProbCarrierEquiv X₂).injective
        rw [giryProbCarrierEquiv_map, MeasurableEquiv.apply_symm_apply]
      have hmap : (fun q ↦ measCatTensorEquiv X₂ Y₂
            ((f ⊗ₘ g).1 ((measCatTensorEquiv X₁ Y₁).symm q))) = Prod.map f.1 g.1 := by
        funext ⟨x, z⟩
        exact measCatTensorEquiv_tensorHom f g x z
      change (ProbabilityMeasure.toMeasure
          (giryProbProdTensorEquiv X₂ Y₂
            ((giryProbRightStrengthApp.{u} X₂ Y₂).1
              ((giryProbMonad.{u}.map f ⊗ₘ g).1
                ((measCatTensorEquiv _ Y₁).symm ((giryProbCarrierEquiv X₁).symm ν, y))))))
          (s ×ˢ t) =
        (ProbabilityMeasure.toMeasure
          (giryProbProdTensorEquiv X₂ Y₂
            ((giryProbMonad.{u}.map (f ⊗ₘ g)).1
              ((giryProbRightStrengthApp.{u} X₁ Y₁).1
                ((measCatTensorEquiv _ Y₁).symm ((giryProbCarrierEquiv X₁).symm ν, y))))))
          (s ×ˢ t)
      have hpre_fg : (Prod.map f.1 g.1 ⁻¹' (s ×ˢ t)) = (f.1 ⁻¹' s) ×ˢ (g.1 ⁻¹' t) := by
        ext ⟨x, z⟩
        simp only [Prod.map_apply, Set.mem_preimage, Set.mem_prod]
      rw [harg, giryProbRightStrengthApp_apply,
        ← MeasurableEquiv.symm_apply_apply (giryProbProdTensorEquiv X₁ Y₁)
          ((giryProbRightStrengthApp.{u} X₁ Y₁).1 _),
        giryProbRightStrengthApp_apply, giryProbProdTensorEquiv_map, hmap]
      simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      rw [Measure.prod_prod, Measure.map_apply f.2 hs,
        Measure.dirac_apply' _ ht, Measure.map_apply (f.2.prodMap g.2) (hs.prod ht),
        hpre_fg, Measure.prod_prod, Measure.dirac_apply' y (g.2 ht)]
      rfl
  rightUnitor X :=
    Subtype.ext <| funext fun p ↦ by
      let ν := giryProbCarrierEquiv X (measCatTensorEquiv _ (𝟙_ MeasCat.{u}) p).1
      let u := (measCatTensorEquiv _ (𝟙_ MeasCat.{u}) p).2
      have hν : (giryProbCarrierEquiv X).symm ν =
          (measCatTensorEquiv _ (𝟙_ MeasCat.{u}) p).1 :=
        MeasurableEquiv.symm_apply_apply _ _
      have hp : p = (measCatTensorEquiv _ (𝟙_ MeasCat.{u})).symm
          ((giryProbCarrierEquiv X).symm ν, u) := by
        rw [hν]
        exact ((measCatTensorEquiv _ (𝟙_ MeasCat.{u})).symm_apply_apply p).symm
      rw [hp]
      refine (giryProbCarrierEquiv X).injective ?_
      refine ProbabilityMeasure.toMeasure_injective <| Measure.ext fun s hs ↦ ?_
      have hmap : (fun q ↦ (ρ_ X).hom.1 ((measCatTensorEquiv X (𝟙_ MeasCat.{u})).symm q)) =
          Prod.fst := by
        funext ⟨x, v⟩
        exact measCatTensorEquiv_rightUnitor_hom X x v
      change (ProbabilityMeasure.toMeasure
          (giryProbCarrierEquiv X
            ((giryProbMonad.{u}.map (ρ_ X).hom).1
              ((giryProbRightStrengthApp.{u} X (𝟙_ MeasCat.{u})).1
                ((measCatTensorEquiv _ (𝟙_ MeasCat.{u})).symm
                  ((giryProbCarrierEquiv X).symm ν, u)))))) s =
        (ProbabilityMeasure.toMeasure
          (giryProbCarrierEquiv X
            ((ρ_ (giryProbMonad.{u}.obj X)).hom.1
              ((measCatTensorEquiv _ (𝟙_ MeasCat.{u})).symm
                ((giryProbCarrierEquiv X).symm ν, u))))) s
      rw [← MeasurableEquiv.symm_apply_apply (giryProbProdTensorEquiv X (𝟙_ MeasCat.{u}))
        ((giryProbRightStrengthApp.{u} X (𝟙_ MeasCat.{u})).1 _),
        giryProbRightStrengthApp_apply]
      have hL1 : giryProbCarrierEquiv X
            ((giryProbMonad.{u}.map (ρ_ X).hom).1
              ((giryProbProdTensorEquiv X (𝟙_ MeasCat.{u})).symm
                ((ν.toMeasure.prod (Measure.dirac u)).toProbabilityMeasure))) =
          ((ν.toMeasure.prod (Measure.dirac u)).toProbabilityMeasure).map Prod.fst := by
        rw [giryProbProdTensorEquiv_symm_apply, giryProbCarrierEquiv_map,
          probabilityMeasure_map_map _ (measCatTensorEquiv X (𝟙_ MeasCat.{u})).symm.measurable
            (ρ_ X).hom.2]
        congr 1
      have hR1 : giryProbCarrierEquiv X
            ((ρ_ (giryProbMonad.{u}.obj X)).hom.1
              ((measCatTensorEquiv _ (𝟙_ MeasCat.{u})).symm
                ((giryProbCarrierEquiv X).symm ν, u))) = ν := by
        rw [measCatTensorEquiv_rightUnitor_hom, MeasurableEquiv.apply_symm_apply]
      rw [hL1, hR1, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.map_apply measurable_fst hs, ← Set.prod_univ, Measure.prod_prod, measure_univ,
        mul_one]
  associator X Y Z :=
    Subtype.ext <| funext fun p ↦ by
      let q := (measCatTensorEquiv _ Z p).1
      let z := (measCatTensorEquiv _ Z p).2
      let ν := giryProbCarrierEquiv X (measCatTensorEquiv _ Y q).1
      let y := (measCatTensorEquiv _ Y q).2
      have hν : (giryProbCarrierEquiv X).symm ν = (measCatTensorEquiv _ Y q).1 :=
        MeasurableEquiv.symm_apply_apply _ _
      have hq : (measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y) = q := by
        rw [hν]
        exact (measCatTensorEquiv _ Y).symm_apply_apply q
      have hp : p = (measCatTensorEquiv _ Z).symm
          ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y), z) := by
        rw [hq]
        exact ((measCatTensorEquiv _ Z).symm_apply_apply p).symm
      rw [hp]
      refine (giryProbProdTensorEquiv X (Y ⊗ Z)).injective ?_
      refine ProbabilityMeasure.toMeasure_injective <| Measure.ext_prod fun {s t} hs ht ↦ ?_
      have hw : (giryProbRightStrengthApp.{u} X Y ▷ Z).1
            ((measCatTensorEquiv _ Z).symm
              ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y), z)) =
          (measCatTensorEquiv _ Z).symm
            ((giryProbProdTensorEquiv X Y).symm
              ((ν.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure), z) := by
        apply (measCatTensorEquiv _ Z).injective
        rw [measCatTensorEquiv_whiskerRight, MeasurableEquiv.apply_symm_apply, Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        apply (giryProbProdTensorEquiv X Y).injective
        rw [giryProbRightStrengthApp_apply, MeasurableEquiv.apply_symm_apply]
      have hassoc : (α_ (giryProbMonad.{u}.obj X) Y Z).hom.1
            ((measCatTensorEquiv _ Z).symm
              ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y), z)) =
          (measCatTensorEquiv _ (Y ⊗ Z)).symm
            ((giryProbCarrierEquiv X).symm ν, (measCatTensorEquiv Y Z).symm (y, z)) := by
        apply (measCatTensorEquiv _ (Y ⊗ Z)).injective
        rw [measCatTensorEquiv_associator_hom, MeasurableEquiv.apply_symm_apply]
      let gassoc : (X ⊗ Y).carrier × Z.carrier → X.carrier × (Y ⊗ Z).carrier :=
        fun r ↦ ((measCatTensorEquiv X Y r.1).1,
          (measCatTensorEquiv Y Z).symm ((measCatTensorEquiv X Y r.1).2, r.2))
      have hmap : (fun r : (X ⊗ Y).carrier × Z.carrier ↦ measCatTensorEquiv X (Y ⊗ Z)
            ((α_ X Y Z).hom.1 ((measCatTensorEquiv (X ⊗ Y) Z).symm r))) = gassoc := by
        funext ⟨ab, c⟩
        let a := (measCatTensorEquiv X Y ab).1
        let b := (measCatTensorEquiv X Y ab).2
        have hab : ab = (measCatTensorEquiv X Y).symm (a, b) :=
          ((measCatTensorEquiv X Y).symm_apply_apply ab).symm
        calc
          measCatTensorEquiv X (Y ⊗ Z)
              ((α_ X Y Z).hom.1 ((measCatTensorEquiv (X ⊗ Y) Z).symm (ab, c))) =
            measCatTensorEquiv X (Y ⊗ Z)
              ((α_ X Y Z).hom.1
                ((measCatTensorEquiv (X ⊗ Y) Z).symm
                  ((measCatTensorEquiv X Y).symm (a, b), c))) := by
              congr 4
          _ = (a, (measCatTensorEquiv Y Z).symm (b, c)) :=
              measCatTensorEquiv_associator_hom X Y Z a b c
      have hmeas_assoc : Measurable gassoc :=
        (measurable_fst.comp ((measCatTensorEquiv X Y).measurable.comp measurable_fst)).prodMk
          ((measCatTensorEquiv Y Z).symm.measurable.comp
            ((measurable_snd.comp ((measCatTensorEquiv X Y).measurable.comp measurable_fst)).prodMk
              measurable_snd))
      change (ProbabilityMeasure.toMeasure
          (giryProbProdTensorEquiv X (Y ⊗ Z)
            ((giryProbMonad.{u}.map (α_ X Y Z).hom).1
              ((giryProbRightStrengthApp.{u} (X ⊗ Y) Z).1
                ((giryProbRightStrengthApp.{u} X Y ▷ Z).1
                  ((measCatTensorEquiv _ Z).symm
                    ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y), z)))))))
          (s ×ˢ t) =
        (ProbabilityMeasure.toMeasure
          (giryProbProdTensorEquiv X (Y ⊗ Z)
            ((giryProbRightStrengthApp.{u} X (Y ⊗ Z)).1
              ((α_ (giryProbMonad.{u}.obj X) Y Z).hom.1
                ((measCatTensorEquiv _ Z).symm
                  ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y), z))))))
          (s ×ˢ t)
      rw [hw, hassoc, giryProbRightStrengthApp_apply,
        ← MeasurableEquiv.symm_apply_apply (giryProbProdTensorEquiv (X ⊗ Y) Z)
          ((giryProbRightStrengthApp.{u} (X ⊗ Y) Z).1 _),
        ← MeasurableEquiv.symm_apply_apply (giryProbCarrierEquiv (X ⊗ Y))
          ((giryProbProdTensorEquiv X Y).symm
            ((ν.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure)),
        giryProbRightStrengthApp_apply, giryProbProdTensorEquiv_map, hmap]
      simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        toMeasure_giryProbCarrierEquiv_prodTensorEquiv_symm]
      have hprod_map :
          ((ν.toMeasure.prod (Measure.dirac y)).map ⇑(measCatTensorEquiv X Y).symm).prod
              (Measure.dirac z) =
            ((ν.toMeasure.prod (Measure.dirac y)).prod (Measure.dirac z)).map
              (Prod.map ⇑(measCatTensorEquiv X Y).symm id) := by
        refine Measure.ext_prod fun {u v} hu hv ↦ ?_
        have hpre_uv :
            (Prod.map ⇑(measCatTensorEquiv X Y).symm id ⁻¹' (u ×ˢ v)) =
              (⇑(measCatTensorEquiv X Y).symm ⁻¹' u) ×ˢ v := by
          ext ⟨a, b⟩
          simp only [Prod.map_apply, id_eq, Set.mem_preimage, Set.mem_prod]
        rw [Measure.prod_prod, Measure.map_apply (measCatTensorEquiv X Y).symm.measurable hu,
          Measure.map_apply ((measCatTensorEquiv X Y).symm.measurable.prodMap measurable_id)
            (hu.prod hv),
          hpre_uv, Measure.prod_prod]
      have hcomp_assoc :
          (gassoc ∘ Prod.map ⇑(measCatTensorEquiv X Y).symm id) =
            Prod.map id ⇑(measCatTensorEquiv Y Z).symm ∘ MeasurableEquiv.prodAssoc := by
        funext ⟨⟨a, b⟩, c⟩
        simp only [gassoc, Function.comp_apply, Prod.map_apply, id_eq,
          MeasurableEquiv.apply_symm_apply]
        rfl
      have hmeas_t' : MeasurableSet (⇑(measCatTensorEquiv Y Z).symm ⁻¹' t) :=
        (measCatTensorEquiv Y Z).symm.measurable ht
      have hpre_st :
          (Prod.map id ⇑(measCatTensorEquiv Y Z).symm ⁻¹' (s ×ˢ t)) =
            s ×ˢ (⇑(measCatTensorEquiv Y Z).symm ⁻¹' t) := by
        ext ⟨a, yz⟩
        simp only [Prod.map_apply, id_eq, Set.mem_preimage, Set.mem_prod]
      rw [hprod_map,
        Measure.map_map hmeas_assoc
          ((measCatTensorEquiv X Y).symm.measurable.prodMap measurable_id),
        hcomp_assoc,
        ← Measure.map_map (measurable_id.prodMap (measCatTensorEquiv Y Z).symm.measurable)
          MeasurableEquiv.prodAssoc.measurable,
        Measure.prodAssoc_prod,
        Measure.map_apply (measurable_id.prodMap (measCatTensorEquiv Y Z).symm.measurable)
          (hs.prod ht),
        hpre_st, Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _ ht]
      have hrect :
          ((Measure.dirac y).prod (Measure.dirac z)) (⇑(measCatTensorEquiv Y Z).symm ⁻¹' t) =
            Measure.dirac (y, z) (⇑(measCatTensorEquiv Y Z).symm ⁻¹' t) := by
        have hprod_dirac : (Measure.dirac y).prod (Measure.dirac z) = Measure.dirac (y, z) := by
          refine Measure.ext_prod fun {u v} hu hv ↦ ?_
          rw [Measure.prod_prod, Measure.dirac_apply' _ hu, Measure.dirac_apply' _ hv,
            Measure.dirac_apply' _ (hu.prod hv)]
          by_cases hy : y ∈ u <;> by_cases hz : z ∈ v <;> simp [hy, hz]
        rw [hprod_dirac]
      rw [hrect, Measure.dirac_apply' _ hmeas_t']
      rfl
  unit X Y := Subtype.ext <| funext fun p ↦ by
    let x := (measCatTensorEquiv X Y p).1
    let y := (measCatTensorEquiv X Y p).2
    have hp : p = (measCatTensorEquiv X Y).symm (x, y) :=
      ((measCatTensorEquiv X Y).symm_apply_apply p).symm
    rw [hp]
    refine (giryProbProdTensorEquiv X Y).injective ?_
    refine ProbabilityMeasure.toMeasure_injective <| Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hw : (giryProbMonad.{u}.η.app X ▷ Y).1 ((measCatTensorEquiv X Y).symm (x, y)) =
        (measCatTensorEquiv _ Y).symm
          ((giryProbCarrierEquiv X).symm (ProbabilityMeasure.dirac x), y) := by
      apply (measCatTensorEquiv _ Y).injective
      rw [@measCatTensorEquiv_whiskerRight X (giryProbMonad.{u}.obj X)
          (giryProbMonad.{u}.η.app X) Y x y,
        MeasurableEquiv.apply_symm_apply, Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      apply (giryProbCarrierEquiv X).injective
      rw [giryProbCarrierEquiv_η, MeasurableEquiv.apply_symm_apply]
    change (ProbabilityMeasure.toMeasure
        (giryProbProdTensorEquiv X Y
          ((giryProbRightStrengthApp.{u} X Y).1
            ((giryProbMonad.{u}.η.app X ▷ Y).1 ((measCatTensorEquiv X Y).symm (x, y))))))
        (s ×ˢ t) =
      (ProbabilityMeasure.toMeasure
        (giryProbProdTensorEquiv X Y
          ((giryProbMonad.{u}.η.app (X ⊗ Y)).1 ((measCatTensorEquiv X Y).symm (x, y)))))
        (s ×ˢ t)
    rw [hw, giryProbRightStrengthApp_apply, giryProbProdTensorEquiv_η,
      Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_dirac,
      ProbabilityMeasure.toMeasure_dirac, Measure.prod_prod, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ht, Measure.dirac_apply' _ (hs.prod ht)]
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]
  mul X Y :=
    Subtype.ext <| funext fun p ↦ by
      let M₀ := giryProbCarrierEquiv (giryProbMonad.{u}.obj X) (measCatTensorEquiv _ Y p).1
      let y := (measCatTensorEquiv _ Y p).2
      have hM₀ : (giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀ =
          (measCatTensorEquiv _ Y p).1 :=
        MeasurableEquiv.symm_apply_apply _ _
      have hp : p = (measCatTensorEquiv _ Y).symm
          ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y) := by
        rw [hM₀]
        exact ((measCatTensorEquiv _ Y).symm_apply_apply p).symm
      rw [hp]
      refine (giryProbProdTensorEquiv X Y).injective ?_
      refine ProbabilityMeasure.toMeasure_injective <| Measure.ext_prod fun {s t} hs ht ↦ ?_
      have hw : (giryProbMonad.{u}.μ.app X ▷ Y).1
            ((measCatTensorEquiv _ Y).symm
              ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y)) =
          (measCatTensorEquiv _ Y).symm
            ((giryProbCarrierEquiv X).symm
              (ProbabilityMeasure.join (M₀.map (giryProbCarrierEquiv X))), y) := by
        apply (measCatTensorEquiv _ Y).injective
        rw [@measCatTensorEquiv_whiskerRight
            ((giryProbMonad.{u}.toFunctor ⋙ giryProbMonad.{u}.toFunctor).obj X)
            (giryProbMonad.{u}.obj X) (giryProbMonad.{u}.μ.app X) Y _ y,
          MeasurableEquiv.apply_symm_apply, Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        apply (giryProbCarrierEquiv X).injective
        rw [giryProbCarrierEquiv_μ, MeasurableEquiv.apply_symm_apply]
      have hmap_meas : Measurable
          (fun q : (giryProbMonad.{u}.obj X).carrier × Y.carrier ↦
            ((giryProbCarrierEquiv X q.1).toMeasure.prod
              (Measure.dirac q.2)).toProbabilityMeasure) :=
        measurable_prod_dirac_right.comp
          (((giryProbCarrierEquiv X).measurable.comp measurable_fst).prodMk measurable_snd)
      have hR1 :
          giryProbProdTensorEquiv X Y
            ((giryProbMonad.{u}.μ.app (X ⊗ Y)).1
              ((giryProbMonad.{u}.map (giryProbRightStrengthApp.{u} X Y)).1
                ((giryProbRightStrengthApp.{u} (giryProbMonad.{u}.obj X) Y).1
                  ((measCatTensorEquiv _ Y).symm
                    ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y))))) =
          ProbabilityMeasure.join
            (((M₀.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure).map
              (fun q : (giryProbMonad.{u}.obj X).carrier × Y ↦
                ((giryProbCarrierEquiv X q.1).toMeasure.prod
                  (Measure.dirac q.2)).toProbabilityMeasure)) := by
        let M₁ := giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))
          ((giryProbMonad.{u}.map (giryProbRightStrengthApp.{u} X Y)).1
            ((giryProbRightStrengthApp.{u} (giryProbMonad.{u}.obj X) Y).1
              ((measCatTensorEquiv _ Y).symm
                ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y))))
        have hM₁ : (giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))).symm M₁ =
            ((giryProbMonad.{u}.map (giryProbRightStrengthApp.{u} X Y)).1
              ((giryProbRightStrengthApp.{u} (giryProbMonad.{u}.obj X) Y).1
                ((measCatTensorEquiv _ Y).symm
                  ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y)))) :=
          MeasurableEquiv.symm_apply_apply _ _
        rw [← hM₁, giryProbProdTensorEquiv_μ X Y M₁]
        congr 1
        have hM₁_eq : M₁ =
            ((M₀.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure).map
              (fun q : (giryProbMonad.{u}.obj X).carrier × Y ↦
                (giryProbProdTensorEquiv X Y).symm
                  (((giryProbCarrierEquiv X q.1).toMeasure.prod
                    (Measure.dirac q.2)).toProbabilityMeasure)) := by
          change giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))
              ((giryProbMonad.{u}.map (giryProbRightStrengthApp.{u} X Y)).1
                ((giryProbRightStrengthApp.{u} (giryProbMonad.{u}.obj X) Y).1
                  ((measCatTensorEquiv _ Y).symm
                    ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y)))) = _
          rw [← MeasurableEquiv.symm_apply_apply
              (giryProbProdTensorEquiv (giryProbMonad.{u}.obj X) Y)
              ((giryProbRightStrengthApp.{u} (giryProbMonad.{u}.obj X) Y).1 _),
            giryProbRightStrengthApp_apply]
          have hmap_gen :
              ∀ (A B : MeasCat.{u}) (h : A ⟶ B) (μ : ProbabilityMeasure A),
                giryProbCarrierEquiv B
                    ((giryProbMonad.{u}.map h).1 ((giryProbCarrierEquiv A).symm μ)) =
                  μ.map h.1 :=
            fun _ _ h μ ↦ giryProbCarrierEquiv_map h μ
          rw [giryProbProdTensorEquiv_symm_apply, hmap_gen,
            probabilityMeasure_map_map _ (measCatTensorEquiv _ Y).symm.measurable
              (giryProbRightStrengthApp.{u} X Y).2]
          congr 1
        rw [hM₁_eq]
        change (((M₀.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure).map
            (⇑(giryProbProdTensorEquiv X Y).symm ∘
              fun q : (giryProbMonad.{u}.obj X).carrier × Y ↦
                ((giryProbCarrierEquiv X q.1).toMeasure.prod
                  (Measure.dirac q.2)).toProbabilityMeasure)).map
            ⇑(giryProbProdTensorEquiv X Y) = _
        rw [probabilityMeasure_map_map
            ((M₀.toMeasure.prod (Measure.dirac y)).toProbabilityMeasure)
            ((giryProbProdTensorEquiv X Y).symm.measurable.comp hmap_meas)
            (giryProbProdTensorEquiv X Y).measurable]
        congr 1
        funext q
        exact MeasurableEquiv.apply_symm_apply (giryProbProdTensorEquiv X Y) _
      have heval_s : Measurable (fun ν : ProbabilityMeasure X.carrier ↦
          (ν : Measure X.carrier) s) :=
        (Measure.measurable_coe hs).comp measurable_probabilityMeasure_toMeasure
      have heval_carrier_s : Measurable
          (fun a : (giryProbMonad.{u}.obj X).carrier ↦
            (giryProbCarrierEquiv X a).toMeasure s) :=
        heval_s.comp (giryProbCarrierEquiv X).measurable
      have heval_st : Measurable (fun ν : ProbabilityMeasure (X.carrier × Y.carrier) ↦
          (ν : Measure (X.carrier × Y.carrier)) (s ×ˢ t)) :=
        (Measure.measurable_coe (hs.prod ht)).comp measurable_probabilityMeasure_toMeasure
      have hdirac_t : Measurable (fun b : Y.carrier ↦ Measure.dirac b t) :=
        (Measure.measurable_coe ht).comp Measure.measurable_dirac
      have hprod_mul : Measurable
          (fun q : (giryProbMonad.{u}.obj X).carrier × Y.carrier ↦
            (giryProbCarrierEquiv X q.1).toMeasure s * Measure.dirac q.2 t) :=
        (heval_s.comp ((giryProbCarrierEquiv X).measurable.comp measurable_fst)).mul
          (hdirac_t.comp measurable_snd)
      change (ProbabilityMeasure.toMeasure
          (giryProbProdTensorEquiv X Y
            ((giryProbRightStrengthApp.{u} X Y).1
              ((giryProbMonad.{u}.μ.app X ▷ Y).1
                ((measCatTensorEquiv _ Y).symm
                  ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y)))))) (s ×ˢ t) =
        (ProbabilityMeasure.toMeasure
          (giryProbProdTensorEquiv X Y
            ((giryProbMonad.{u}.μ.app (X ⊗ Y)).1
              ((giryProbMonad.{u}.map (giryProbRightStrengthApp.{u} X Y)).1
                ((giryProbRightStrengthApp.{u} (giryProbMonad.{u}.obj X) Y).1
                  ((measCatTensorEquiv _ Y).symm
                    ((giryProbCarrierEquiv (giryProbMonad.{u}.obj X)).symm M₀, y))))))) (s ×ˢ t)
      rw [hw, giryProbRightStrengthApp_apply, hR1, Measure.coe_toProbabilityMeasure,
        Measure.prod_prod,
        ProbabilityMeasure.toMeasure_join_apply (M₀.map (giryProbCarrierEquiv X)) hs,
        ProbabilityMeasure.toMeasure_map,
        lintegral_map heval_s (giryProbCarrierEquiv X).measurable]
      simp only [ProbabilityMeasure.toMeasure_join_apply _ (hs.prod ht),
        ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      rw [lintegral_map heval_st hmap_meas]
      simp_rw [Measure.coe_toProbabilityMeasure, Measure.prod_prod]
      rw [lintegral_prod _ hprod_mul.aemeasurable,
        ← lintegral_mul_const ((Measure.dirac y) t) heval_carrier_s]
      refine lintegral_congr fun a ↦ ?_
      have hb_meas : Measurable
          (fun b : Y.carrier ↦ (giryProbCarrierEquiv X a).toMeasure s * Measure.dirac b t) :=
        measurable_const.mul hdirac_t
      rw [lintegral_dirac' _ hb_meas]

/-- Evaluation formula for `giryProbCartesianRightStrength`. -/
theorem giryProbCartesianRightStrength_app_apply (X Y : MeasCat.{u})
    (ν : ProbabilityMeasure X) (y : Y) :
    ProbabilityMeasure.toMeasure
        (giryProbProdTensorEquiv X Y
          ((giryProbCartesianRightStrength.{u}.app X Y).1
            ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y)))) =
      ν.toMeasure.prod (Measure.dirac y) := by
  change ProbabilityMeasure.toMeasure
      (giryProbProdTensorEquiv X Y
        ((giryProbRightStrengthApp.{u} X Y).1
          ((measCatTensorEquiv _ Y).symm ((giryProbCarrierEquiv X).symm ν, y)))) = _
  rw [giryProbRightStrengthApp_apply, Measure.coe_toProbabilityMeasure]

/-- The left cartesian tensorial strength $\mathrm{st}^{\mathcal{G}{\times}}_{X,Y} :
X \times \mathcal{G}Y \to \mathcal{G}(X \times Y)$ induced by `giryProbCartesianRightStrength`
(Section 1.2 of `arXiv:1612.05939`). -/
def giryProbCartesianLeftStrength : giryProbMonad.{u}.LeftStrength :=
  @CategoryTheory.Monad.RightStrength.toLeftStrength
    (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _ giryProbCartesianRightStrength.{u}

/-- Evaluation formula $\mathrm{st}^{\mathcal{G}{\times}}_{X,Y}(x, \nu) = \delta_x \times \nu$
for `giryProbCartesianLeftStrength` (Section 1.2 of `arXiv:1612.05939`). -/
theorem giryProbCartesianLeftStrength_app_apply (X Y : MeasCat.{u})
    (x : X) (ν : ProbabilityMeasure Y) :
    ProbabilityMeasure.toMeasure
        (giryProbProdTensorEquiv X Y
          ((giryProbCartesianLeftStrength.{u}.app X Y).1
            ((measCatTensorEquiv X _).symm (x, (giryProbCarrierEquiv Y).symm ν)))) =
      (Measure.dirac x).prod ν.toMeasure := by
  have hbraid : (β_ X (giryProbMonad.{u}.obj Y)).hom.1
        ((measCatTensorEquiv X _).symm (x, (giryProbCarrierEquiv Y).symm ν)) =
      (measCatTensorEquiv _ X).symm ((giryProbCarrierEquiv Y).symm ν, x) := by
    apply (measCatTensorEquiv _ X).injective
    rw [measCatTensorEquiv_braiding_hom, MeasurableEquiv.apply_symm_apply]
  have hcomp : ((giryProbCartesianLeftStrength.{u}.app X Y).1
        ((measCatTensorEquiv X _).symm (x, (giryProbCarrierEquiv Y).symm ν))) =
      (giryProbMonad.{u}.map (β_ Y X).hom).1
        ((giryProbProdTensorEquiv Y X).symm
          (giryProbProdTensorEquiv Y X
            ((giryProbCartesianRightStrength.{u}.app Y X).1
              ((measCatTensorEquiv _ X).symm ((giryProbCarrierEquiv Y).symm ν, x))))) := by
    change ((@CategoryTheory.Monad.RightStrength.toLeftStrength
        (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _
        giryProbCartesianRightStrength.{u}).app X Y).1 _ = _
    rw [CategoryTheory.Monad.RightStrength.toLeftStrength_app]
    change (giryProbMonad.{u}.map (β_ Y X).hom).1
      ((giryProbCartesianRightStrength.{u}.app Y X).1
        ((β_ X (giryProbMonad.{u}.obj Y)).hom.1
          ((measCatTensorEquiv X _).symm (x, (giryProbCarrierEquiv Y).symm ν)))) = _
    rw [hbraid, MeasurableEquiv.symm_apply_apply]
  have hswap : (fun q ↦ measCatTensorEquiv X Y
      ((β_ Y X).hom.1 ((measCatTensorEquiv Y X).symm q))) = Prod.swap := by
    funext ⟨b, a⟩; exact measCatTensorEquiv_braiding_hom Y X b a
  rw [hcomp, giryProbProdTensorEquiv_map, hswap, ProbabilityMeasure.toMeasure_map,
    giryProbCartesianRightStrength_app_apply, Measure.prod_swap]

/-- Evaluation formula $\mathrm{dst}_{X,Y}(\nu_1, \nu_2) = \nu_1 \times \nu_2$ for the first Kock
double strength of `giryProbCartesianRightStrength` (Section 1.2 of `arXiv:1612.05939`). -/
theorem giryProbCartesianRightStrength_dstLeft_apply (X Y : MeasCat.{u})
    (ν₁ : ProbabilityMeasure X) (ν₂ : ProbabilityMeasure Y) :
    ProbabilityMeasure.toMeasure (giryProbProdTensorEquiv X Y
        ((@CategoryTheory.Monad.RightStrength.dstLeft (MeasCat.{u}) _ _
            measCatCartesianSymmetric.{u} _ giryProbCartesianRightStrength.{u} X Y).1
          ((measCatTensorEquiv _ _).symm
            ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂)))) =
      ν₁.toMeasure.prod ν₂.toMeasure := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have heval : Measurable (fun ν : ProbabilityMeasure (X.carrier × Y.carrier) ↦
      (ν : Measure (X.carrier × Y.carrier)) (s ×ˢ t)) :=
    (Measure.measurable_coe (hs.prod ht)).comp measurable_probabilityMeasure_toMeasure
  have hdirac_s : Measurable (fun a : X.carrier ↦ Measure.dirac a s) :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  have heval_t : Measurable (fun ν : ProbabilityMeasure Y.carrier ↦ (ν : Measure Y.carrier) t) :=
    (Measure.measurable_coe ht).comp measurable_probabilityMeasure_toMeasure
  have hprod_mul : Measurable (fun p : X.carrier × (giryProbMonad.{u}.obj Y).carrier ↦
      Measure.dirac p.1 s * (giryProbCarrierEquiv Y p.2).toMeasure t) :=
    (hdirac_s.comp measurable_fst).mul
      (heval_t.comp ((giryProbCarrierEquiv Y).measurable.comp measurable_snd))
  have h2 : giryProbProdTensorEquiv X Y ((@CategoryTheory.Monad.RightStrength.dstLeft
          (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _
          giryProbCartesianRightStrength.{u} X Y).1
        ((measCatTensorEquiv _ _).symm
          ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂))) =
      ProbabilityMeasure.join
        (((ν₁.toMeasure.prod
            (Measure.dirac ((giryProbCarrierEquiv Y).symm ν₂))).toProbabilityMeasure).map
          (fun p : X.carrier × (giryProbMonad.{u}.obj Y).carrier ↦
            giryProbProdTensorEquiv X Y ((giryProbCartesianLeftStrength.{u}.app X Y).1
              ((measCatTensorEquiv X _).symm p)))) := by
    let M₁ := giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))
      ((giryProbMonad.{u}.map (giryProbCartesianLeftStrength.{u}.app X Y)).1
        ((giryProbCartesianRightStrength.{u}.app X (giryProbMonad.{u}.obj Y)).1
          ((measCatTensorEquiv _ _).symm
            ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂))))
    have hM₁ : (giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))).symm M₁ =
        ((giryProbMonad.{u}.map (giryProbCartesianLeftStrength.{u}.app X Y)).1
          ((giryProbCartesianRightStrength.{u}.app X (giryProbMonad.{u}.obj Y)).1
            ((measCatTensorEquiv _ _).symm
              ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂)))) :=
      MeasurableEquiv.symm_apply_apply _ _
    have hdst : (@CategoryTheory.Monad.RightStrength.dstLeft
          (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _
          giryProbCartesianRightStrength.{u} X Y).1
        ((measCatTensorEquiv _ _).symm
          ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂)) =
        (giryProbMonad.{u}.μ.app (X ⊗ Y)).1
          ((giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))).symm M₁) := by
      rw [CategoryTheory.Monad.RightStrength.dstLeft_def, hM₁]
      rfl
    rw [hdst, giryProbProdTensorEquiv_μ X Y M₁]
    congr 1
    have hM₁_eq : M₁ =
        ((ν₁.toMeasure.prod
            (Measure.dirac ((giryProbCarrierEquiv Y).symm ν₂))).toProbabilityMeasure).map
          (fun p : X.carrier × (giryProbMonad.{u}.obj Y).carrier ↦
            (giryProbCartesianLeftStrength.{u}.app X Y).1
              ((measCatTensorEquiv X _).symm p)) := by
      change giryProbCarrierEquiv (giryProbMonad.{u}.obj (X ⊗ Y))
          ((giryProbMonad.{u}.map (giryProbCartesianLeftStrength.{u}.app X Y)).1
            ((giryProbCartesianRightStrength.{u}.app X (giryProbMonad.{u}.obj Y)).1
              ((measCatTensorEquiv _ _).symm
                ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂)))) = _
      rw [← MeasurableEquiv.symm_apply_apply
          (giryProbProdTensorEquiv X (giryProbMonad.{u}.obj Y))
          ((giryProbCartesianRightStrength.{u}.app X (giryProbMonad.{u}.obj Y)).1 _)]
      have hr : giryProbProdTensorEquiv X (giryProbMonad.{u}.obj Y)
            ((giryProbCartesianRightStrength.{u}.app X (giryProbMonad.{u}.obj Y)).1
              ((measCatTensorEquiv _ _).symm
                ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂))) =
          (ν₁.toMeasure.prod
            (Measure.dirac ((giryProbCarrierEquiv Y).symm ν₂))).toProbabilityMeasure :=
        giryProbRightStrengthApp_apply X (giryProbMonad.{u}.obj Y) ν₁
          ((giryProbCarrierEquiv Y).symm ν₂)
      have hmap_gen :
          ∀ (A B : MeasCat.{u}) (h : A ⟶ B) (μ : ProbabilityMeasure A),
            giryProbCarrierEquiv B
                ((giryProbMonad.{u}.map h).1 ((giryProbCarrierEquiv A).symm μ)) =
              μ.map h.1 :=
        fun _ _ h μ ↦ giryProbCarrierEquiv_map h μ
      rw [hr, giryProbProdTensorEquiv_symm_apply, hmap_gen,
        probabilityMeasure_map_map _ (measCatTensorEquiv X _).symm.measurable
          (giryProbCartesianLeftStrength.{u}.app X Y).2]
      congr 1
    rw [hM₁_eq]
    exact probabilityMeasure_map_map _
      ((giryProbCartesianLeftStrength.{u}.app X Y).2.comp
        (measCatTensorEquiv X _).symm.measurable)
      (giryProbProdTensorEquiv X Y).measurable
  have hleft_meas : Measurable (fun p : X.carrier × (giryProbMonad.{u}.obj Y).carrier ↦
      giryProbProdTensorEquiv X Y ((giryProbCartesianLeftStrength.{u}.app X Y).1
        ((measCatTensorEquiv X _).symm p))) :=
    (giryProbProdTensorEquiv X Y).measurable.comp
      ((giryProbCartesianLeftStrength.{u}.app X Y).2.comp
        (measCatTensorEquiv X _).symm.measurable)
  rw [h2]
  simp only [ProbabilityMeasure.toMeasure_join_apply _ (hs.prod ht),
    ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  rw [lintegral_map heval hleft_meas]
  have hinner : ∀ p : X.carrier × (giryProbMonad.{u}.obj Y).carrier,
      (ProbabilityMeasure.toMeasure (giryProbProdTensorEquiv X Y
        ((giryProbCartesianLeftStrength.{u}.app X Y).1
          ((measCatTensorEquiv X _).symm p)))) (s ×ˢ t) =
      Measure.dirac p.1 s * (giryProbCarrierEquiv Y p.2).toMeasure t := by
    intro p
    have hp : p = (p.1, (giryProbCarrierEquiv Y).symm (giryProbCarrierEquiv Y p.2)) := by
      rw [MeasurableEquiv.symm_apply_apply]
    conv_lhs => rw [hp]
    rw [giryProbCartesianLeftStrength_app_apply, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_prod _ hprod_mul.aemeasurable, Measure.prod_prod]
  have hconst : (fun x : X.carrier ↦ ∫⁻ q : (giryProbMonad.{u}.obj Y).carrier,
        Measure.dirac x s * (giryProbCarrierEquiv Y q).toMeasure t
        ∂Measure.dirac ((giryProbCarrierEquiv Y).symm ν₂)) =
      fun x : X.carrier ↦ Measure.dirac x s * ν₂.toMeasure t := by
    funext x
    have hq_meas : Measurable (fun q : (giryProbMonad.{u}.obj Y).carrier ↦
        Measure.dirac x s * (giryProbCarrierEquiv Y q).toMeasure t) :=
      measurable_const.mul (heval_t.comp (giryProbCarrierEquiv Y).measurable)
    rw [lintegral_dirac' _ hq_meas, MeasurableEquiv.apply_symm_apply]
  rw [hconst, lintegral_mul_const (ν₂.toMeasure t) hdirac_s]
  have hdir : (fun x : X.carrier ↦ Measure.dirac x s) = s.indicator (1 : X.carrier → ℝ≥0∞) := by
    funext x; exact Measure.dirac_apply' x hs
  rw [hdir, lintegral_indicator hs]
  simp

/-- The probability Giry monad `giryProbMonad` is commutative strong with respect to the cartesian
monoidal structure on `MeasCat.{u}` (Section 1.2 of `arXiv:1612.05939`). -/
theorem isCommutative_giryProbCartesianRightStrength :
    @CategoryTheory.Monad.RightStrength.IsCommutative
      (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _ giryProbCartesianRightStrength.{u} := by
  rw [@CategoryTheory.Monad.RightStrength.isCommutative_iff_braiding
    (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _ giryProbCartesianRightStrength.{u}]
  intro X Y
  refine Subtype.ext <| funext fun p ↦ ?_
  let q₁ : (giryProbMonad.{u}.obj X).carrier := (measCatTensorEquiv _ _ p).1
  let q₂ : (giryProbMonad.{u}.obj Y).carrier := (measCatTensorEquiv _ _ p).2
  have hp : p = (measCatTensorEquiv _ _).symm (q₁, q₂) :=
    ((measCatTensorEquiv _ _).symm_apply_apply p).symm
  rw [hp]
  obtain ⟨ν₁, hν₁⟩ := (giryProbCarrierEquiv X).symm.surjective q₁
  obtain ⟨ν₂, hν₂⟩ := (giryProbCarrierEquiv Y).symm.surjective q₂
  rw [← hν₁, ← hν₂]
  refine (giryProbProdTensorEquiv X Y).injective ?_
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hbraid_l : (β_ (giryProbMonad.{u}.obj X) (giryProbMonad.{u}.obj Y)).hom.1
        ((measCatTensorEquiv _ _).symm
          ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂)) =
      (measCatTensorEquiv _ _).symm
        ((giryProbCarrierEquiv Y).symm ν₂, (giryProbCarrierEquiv X).symm ν₁) := by
    apply (measCatTensorEquiv _ _).injective
    rw [measCatTensorEquiv_braiding_hom, MeasurableEquiv.apply_symm_apply]
  let w := (@CategoryTheory.Monad.RightStrength.dstLeft
      (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _
      giryProbCartesianRightStrength.{u} Y X).1
    ((measCatTensorEquiv _ _).symm
      ((giryProbCarrierEquiv Y).symm ν₂, (giryProbCarrierEquiv X).symm ν₁))
  have hcomp : (((β_ (giryProbMonad.{u}.obj X) (giryProbMonad.{u}.obj Y)).hom ≫
        (@CategoryTheory.Monad.RightStrength.dstLeft (MeasCat.{u}) _ _
            measCatCartesianSymmetric.{u} _ giryProbCartesianRightStrength.{u} Y X) ≫
        giryProbMonad.{u}.map (β_ Y X).hom).1
        ((measCatTensorEquiv _ _).symm
          ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂))) =
      (giryProbMonad.{u}.map (β_ Y X).hom).1
        ((giryProbProdTensorEquiv Y X).symm (giryProbProdTensorEquiv Y X w)) := by
    change (giryProbMonad.{u}.map (β_ Y X).hom).1 ((@CategoryTheory.Monad.RightStrength.dstLeft
          (MeasCat.{u}) _ _ measCatCartesianSymmetric.{u} _
          giryProbCartesianRightStrength.{u} Y X).1
        ((β_ (giryProbMonad.{u}.obj X) (giryProbMonad.{u}.obj Y)).hom.1
          ((measCatTensorEquiv _ _).symm
            ((giryProbCarrierEquiv X).symm ν₁, (giryProbCarrierEquiv Y).symm ν₂)))) = _
    rw [hbraid_l, MeasurableEquiv.symm_apply_apply]
  have hswap : (fun q ↦ measCatTensorEquiv X Y
      ((β_ Y X).hom.1 ((measCatTensorEquiv Y X).symm q))) = Prod.swap := by
    funext ⟨b, a⟩; exact measCatTensorEquiv_braiding_hom Y X b a
  rw [hcomp, giryProbProdTensorEquiv_map, hswap, ProbabilityMeasure.toMeasure_map,
    giryProbCartesianRightStrength_dstLeft_apply, giryProbCartesianRightStrength_dstLeft_apply,
    Measure.prod_swap]

end CartesianStrength
end Section1_2
end
end Papers.arxiv_1612_05939
end
