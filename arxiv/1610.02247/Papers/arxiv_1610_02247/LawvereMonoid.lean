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

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Order.BooleanAlgebra.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Single-Sorted Lawvere Theories, `Th(Mon)`, and `Th(BoolAlg)` Axioms

This module formalizes the single-sorted Lawvere theory constructions in Section 3 of Mike Stay
and Lucius Gregory Meredith's "Logic as a distributive law" (`arXiv:1610.02247`,
`main.tex:233-306`):

- Skeleton of `FinSet` (`FinSetSkel`), single-sorted Lawvere theories
  `θ : FinSetSkelᵒᵖ ⥤ T` (`SingleSortedLawvere`), and finite-product-preserving models
  `ThMonModel`.
- The Lawvere theory of monoids `ThMon` (`main.tex:256-282`) and the category equivalence
  `thMonModelEquivMonCat : ThMonModel.{u} ≌ MonCat.{u}`.
- The presentation `PaperBoolAlgAxioms` (`main.tex:283-306`), a 3-element De Morgan counterexample
  (`deMorganThree_not_booleanAlgebra`) showing the printed table omits complement laws, and the
  sharp repair (`booleanAlgebraOfPaperAxiomsCompl`) showing adding `a ∧ ¬a = ⊥` recovers genuine
  `BooleanAlgebra`s.
-/

public section

namespace Papers.arxiv_1610_02247

open CategoryTheory

universe u v

/-! ## Single-Sorted Lawvere Theories and `Th(Mon)` (`main.tex:237-282`) -/

/-- Skeleton of the category `FinSet` of finite sets (`main.tex:237`): objects are natural numbers
`n`, and morphisms `m ⟶ n` are functions `Fin m → Fin n`. -/
structure FinSetSkel : Type where
  /-- Cardinality of the finite set object. -/
  card : ℕ
  deriving DecidableEq

/-- Morphisms in `FinSetSkel` are functions `Fin m → Fin n`. -/
@[ext]
structure FinSetSkel.Hom (m n : FinSetSkel) : Type where
  /-- Underlying function between finite ordinals. -/
  toFun : Fin m.card → Fin n.card

instance instCategoryFinSetSkel : Category.{0} FinSetSkel where
  Hom := FinSetSkel.Hom
  id _ := ⟨id⟩
  comp f g := ⟨g.toFun ∘ f.toFun⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A single-sorted Lawvere theory (`main.tex:237-245`) on a category `T`: an identity-on-objects
(object-bijective) functor `θ : FinSetSkelᵒᵖ ⥤ T` such that `θ(n)` is the `n`-fold categorical
product of `θ(1)` via the canonical projections. -/
structure SingleSortedLawvere (T : Type) [Category.{0} T] where
  /-- Embedding functor `θ : FinSetSkelᵒᵖ ⥤ T`. -/
  theta : FinSetSkelᵒᵖ ⥤ T
  /-- Identity-on-objects witness `FinSetSkel ≃ T` matching `theta.obj`. -/
  objEquiv : FinSetSkel ≃ T
  /-- `theta` agrees with `objEquiv` on objects. -/
  theta_obj (n : FinSetSkel) : theta.obj (Opposite.op n) = objEquiv n
  /-- Universal finite-product tupling `(θ m ⟶ θ 1)^n ≃ (θ m ⟶ θ n)`. -/
  tupleEquiv (m n : ℕ) :
      (Fin n → (theta.obj (Opposite.op ⟨m⟩) ⟶ theta.obj (Opposite.op ⟨1⟩))) ≃
        (theta.obj (Opposite.op ⟨m⟩) ⟶ theta.obj (Opposite.op ⟨n⟩))
  /-- Projection compatibility of tupling with `θ(fun _ => i)`. -/
  tuple_proj (m n : ℕ)
      (f : Fin n → (theta.obj (Opposite.op ⟨m⟩) ⟶ theta.obj (Opposite.op ⟨1⟩))) (i : Fin n) :
      tupleEquiv m n f ≫
        theta.map (Quiver.Hom.op (⟨fun _ : Fin 1 => i⟩ : (⟨1⟩ : FinSetSkel) ⟶ ⟨n⟩)) = f i

/-- Objects of the Lawvere theory `Th(Mon)` (`main.tex:256-279`), indexed by powers `S^n`. -/
structure ThMonObj : Type where
  /-- Exponent `n` of the sort power `S^n`. -/
  arity : ℕ
  deriving DecidableEq

/-- Morphisms in `Th(Mon)` from `S^m` to `S^n` are `n`-tuples of monoid words in `m` variables. -/
@[ext]
structure ThMonHom (m n : ThMonObj) : Type where
  /-- Component monoid words for each output coordinate. -/
  word : Fin n.arity → FreeMonoid (Fin m.arity)

instance instCategoryThMonObj : Category.{0} ThMonObj where
  Hom := ThMonHom
  id _ := ⟨fun i => FreeMonoid.of i⟩
  comp f g := ⟨fun j => FreeMonoid.lift f.word (g.word j)⟩
  id_comp {m n} f := ThMonHom.ext (funext fun j => by
    change FreeMonoid.lift FreeMonoid.of (f.word j) = f.word j
    induction f.word j using FreeMonoid.inductionOn with
    | one => exact map_one _
    | of x => exact FreeMonoid.lift_eval_of _ x
    | mul u v ihu ihv => rw [map_mul, ihu, ihv])
  comp_id {m n} f := ThMonHom.ext (funext fun j => FreeMonoid.lift_eval_of f.word j)
  assoc {m n k l} f g h := ThMonHom.ext (funext fun j => by
    change FreeMonoid.lift (fun i => FreeMonoid.lift f.word (g.word i)) (h.word j) =
      FreeMonoid.lift f.word (FreeMonoid.lift g.word (h.word j))
    induction h.word j using FreeMonoid.inductionOn with
    | one => simp only [map_one]
    | of i => simp only [FreeMonoid.lift_eval_of]
    | mul u v ihu ihv => simp only [map_mul, ihu, ihv])

/-- The single-sorted Lawvere theory `Th(Mon)` (`main.tex:256-279`). -/
def thMon : SingleSortedLawvere ThMonObj where
  theta :=
    { obj := fun n => ⟨n.unop.card⟩
      map := fun f => ThMonHom.mk (fun j => FreeMonoid.of (f.unop.toFun j))
      map_id := fun _ => rfl
      map_comp := fun f g => ThMonHom.ext (funext fun j =>
        (FreeMonoid.lift_eval_of (fun i => FreeMonoid.of (f.unop.toFun i))
          (g.unop.toFun j)).symm) }
  objEquiv :=
    { toFun := fun n => ⟨n.card⟩
      invFun := fun n => ⟨n.arity⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  theta_obj _ := rfl
  tupleEquiv m n :=
    { toFun := fun f => ThMonHom.mk (fun i => (f i).word 0)
      invFun := fun g i => ThMonHom.mk (fun _ => g.word i)
      left_inv := fun f => funext fun i => ThMonHom.ext (funext fun k => by
        have hk : k = 0 := Subsingleton.elim k 0
        rw [hk])
      right_inv := fun _ => rfl }
  tuple_proj m n f i := ThMonHom.ext (funext fun k => by
    have hk : k = 0 := Subsingleton.elim k 0
    rw [hk]
    exact FreeMonoid.lift_eval_of (fun j => (f j).word 0) i)

/-- Binary multiplication generator `· : S^2 ⟶ S` of `Th(Mon)` (`main.tex:266`). -/
def thMonMul : (⟨2⟩ : ThMonObj) ⟶ ⟨1⟩ :=
  ThMonHom.mk (fun _ => FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2))

/-- Nullary unit generator `e : S^0 ⟶ S` of `Th(Mon)` (`main.tex:267`). -/
def thMonOne : (⟨0⟩ : ThMonObj) ⟶ ⟨1⟩ :=
  ThMonHom.mk (fun _ => 1)

/-- Associativity equation in `Th(Mon)`: `· ∘ (S × ·) = · ∘ (· × S)` (`main.tex:272`). -/
theorem thMon_assoc :
    (ThMonHom.mk (m := ⟨3⟩) (n := ⟨2⟩) (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 3)
        | ⟨1, _⟩ => FreeMonoid.of (1 : Fin 3) * FreeMonoid.of (2 : Fin 3))) ≫ thMonMul =
    (ThMonHom.mk (m := ⟨3⟩) (n := ⟨2⟩) (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 3) * FreeMonoid.of (1 : Fin 3)
        | ⟨1, _⟩ => FreeMonoid.of (2 : Fin 3))) ≫ thMonMul :=
  ThMonHom.ext (funext fun _ => by
    change FreeMonoid.lift _ (FreeMonoid.of 0 * FreeMonoid.of 1) =
      FreeMonoid.lift _ (FreeMonoid.of 0 * FreeMonoid.of 1)
    simp only [map_mul, FreeMonoid.lift_eval_of, mul_assoc])

/-- Left unit equation in `Th(Mon)`: `· ∘ (e × S) ∘ left⁻¹ = S` (`main.tex:273`). -/
theorem thMon_left_unit :
    (ThMonHom.mk (m := ⟨1⟩) (n := ⟨2⟩) (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => (1 : FreeMonoid (Fin 1))
        | ⟨1, _⟩ => FreeMonoid.of (0 : Fin 1))) ≫ thMonMul = 𝟙 (⟨1⟩ : ThMonObj) :=
  ThMonHom.ext (funext fun j => by
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]
    change FreeMonoid.lift _ (FreeMonoid.of 0 * FreeMonoid.of 1) = FreeMonoid.of 0
    simp only [map_mul, FreeMonoid.lift_eval_of, one_mul])

/-- Right unit equation in `Th(Mon)`: `· ∘ (S × e) ∘ right⁻¹ = S` (`main.tex:274`). -/
theorem thMon_right_unit :
    (ThMonHom.mk (m := ⟨1⟩) (n := ⟨2⟩) (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 1)
        | ⟨1, _⟩ => (1 : FreeMonoid (Fin 1)))) ≫ thMonMul = 𝟙 (⟨1⟩ : ThMonObj) :=
  ThMonHom.ext (funext fun j => by
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]
    change FreeMonoid.lift _ (FreeMonoid.of 0 * FreeMonoid.of 1) = FreeMonoid.of 0
    simp only [map_mul, FreeMonoid.lift_eval_of, mul_one])

/-- A product-preserving model of `Th(Mon)` in `Type u` (`main.tex:281`): a functor
`F : ThMonObj ⥤ Type u` together with the finite-product preservation condition that the
projection tuple `F(n) → (Fin n → F(1))` is a bijection for every `n`. -/
structure ThMonModel : Type (u + 1) where
  /-- Underlying functor `Th(Mon) ⥤ Type u`. -/
  functor : ThMonObj ⥤ Type u
  /-- Finite-product preservation: `F(n) ≃ (Fin n → F(1))` via the canonical projections. -/
  prodBijective (n : ℕ) :
      Function.Bijective (fun x : functor.obj ⟨n⟩ => fun i : Fin n =>
        functor.map (ThMonHom.mk (m := ⟨n⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of i)) x)

/-- Morphisms of `Th(Mon)` models are natural transformations between their functors. -/
@[ext]
structure ThMonModel.Hom (M N : ThMonModel.{u}) : Type u where
  /-- Underlying natural transformation. -/
  nat : M.functor ⟶ N.functor

instance instCategoryThMonModel : Category.{u} ThMonModel.{u} where
  Hom := ThMonModel.Hom
  id M := ⟨𝟙 M.functor⟩
  comp f g := ⟨f.nat ≫ g.nat⟩
  id_comp _ := ThMonModel.Hom.ext (Category.id_comp _)
  comp_id _ := ThMonModel.Hom.ext (Category.comp_id _)
  assoc _ _ _ := ThMonModel.Hom.ext (Category.assoc _ _ _)

/-- Helper equivalence `F(n) ≃ (Fin n → F(1))` extracted from a `ThMonModel`. -/
noncomputable def ThMonModel.prodEquiv (M : ThMonModel.{u}) (n : ℕ) :
    M.functor.obj ⟨n⟩ ≃ (Fin n → M.functor.obj ⟨1⟩) :=
  Equiv.ofBijective _ (M.prodBijective n)

private lemma ThMonModel.prodEquiv_symm_proj (M : ThMonModel.{u}) (n : ℕ)
    (v : Fin n → M.functor.obj ⟨1⟩) (i : Fin n) :
    M.functor.map (ThMonHom.mk (m := ⟨n⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of i))
      ((M.prodEquiv n).symm v) = v i :=
  congrFun ((M.prodEquiv n).apply_symm_apply v) i

private lemma ThMonModel.map_comp_apply (M : ThMonModel.{u}) {m n k : ThMonObj}
    (f : m ⟶ n) (g : n ⟶ k) (x : M.functor.obj m) :
    M.functor.map (f ≫ g) x = M.functor.map g (M.functor.map f x) :=
  congrArg (fun φ : M.functor.obj m ⟶ M.functor.obj k => φ x) (M.functor.map_comp f g)

private lemma ThMonModel.map_id_apply (M : ThMonModel.{u}) (n : ThMonObj) (x : M.functor.obj n) :
    M.functor.map (𝟙 n) x = x :=
  congrArg (fun φ : M.functor.obj n ⟶ M.functor.obj n => φ x) (M.functor.map_id n)

private def vec2 {α : Type u} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

private def vec3 {α : Type u} (x y z : α) : Fin 3 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

/-- Every product-preserving model of `Th(Mon)` equips `M.functor.obj ⟨1⟩` with a canonical
`Monoid` structure (`main.tex:281`). -/
@[instance_reducible]
noncomputable def ThMonModel.toMonoid (M : ThMonModel.{u}) : Monoid (M.functor.obj ⟨1⟩) where
  mul x y := M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 x y))
  one := M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)
  mul_assoc x y z := by
    let f₁ : (⟨3⟩ : ThMonObj) ⟶ ⟨2⟩ :=
      ThMonHom.mk (fun i => match i with
        | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 3)
        | ⟨1, _⟩ => FreeMonoid.of (1 : Fin 3) * FreeMonoid.of (2 : Fin 3))
    let f₂ : (⟨3⟩ : ThMonObj) ⟶ ⟨2⟩ :=
      ThMonHom.mk (fun i => match i with
        | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 3) * FreeMonoid.of (1 : Fin 3)
        | ⟨1, _⟩ => FreeMonoid.of (2 : Fin 3))
    let v : M.functor.obj ⟨3⟩ := (M.prodEquiv 3).symm (vec3 x y z)
    have h₁ : M.functor.map f₁ v =
        (M.prodEquiv 2).symm
          (vec2 x (M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 y z)))) := by
      apply (M.prodEquiv 2).injective
      funext i
      rw [(M.prodEquiv 2).apply_symm_apply]
      fin_cases i
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map f₁ v) = x
        rw [← M.map_comp_apply]
        have hcomp :
            f₁ ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
              ThMonHom.mk (m := ⟨3⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 3)) :=
          ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 0)
        rw [hcomp]
        exact M.prodEquiv_symm_proj 3 (vec3 x y z) 0
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map f₁ v) =
          M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 y z))
        rw [← M.map_comp_apply]
        let p12 : (⟨3⟩ : ThMonObj) ⟶ ⟨2⟩ :=
          ThMonHom.mk (fun j => match j with
            | ⟨0, _⟩ => FreeMonoid.of (1 : Fin 3)
            | ⟨1, _⟩ => FreeMonoid.of (2 : Fin 3))
        have hcomp :
            f₁ ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
              p12 ≫ thMonMul :=
          ThMonHom.ext (funext fun _ => by
            change FreeMonoid.lift f₁.word (FreeMonoid.of 1) =
              FreeMonoid.lift p12.word (FreeMonoid.of 0 * FreeMonoid.of 1)
            simp only [map_mul, FreeMonoid.lift_eval_of]
            rfl)
        rw [hcomp, M.map_comp_apply]
        congr 1
        apply (M.prodEquiv 2).injective
        funext k
        rw [(M.prodEquiv 2).apply_symm_apply]
        fin_cases k
        · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map p12 v) = y
          rw [← M.map_comp_apply]
          have hc : p12 ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
              ThMonHom.mk (m := ⟨3⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 3)) :=
            ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 0)
          rw [hc]
          exact M.prodEquiv_symm_proj 3 (vec3 x y z) 1
        · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map p12 v) = z
          rw [← M.map_comp_apply]
          have hc : p12 ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
              ThMonHom.mk (m := ⟨3⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (2 : Fin 3)) :=
            ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 1)
          rw [hc]
          exact M.prodEquiv_symm_proj 3 (vec3 x y z) 2
    have h₂ : M.functor.map f₂ v =
        (M.prodEquiv 2).symm
          (vec2 (M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 x y))) z) := by
      apply (M.prodEquiv 2).injective
      funext i
      rw [(M.prodEquiv 2).apply_symm_apply]
      fin_cases i
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map f₂ v) =
          M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 x y))
        rw [← M.map_comp_apply]
        let p01 : (⟨3⟩ : ThMonObj) ⟶ ⟨2⟩ :=
          ThMonHom.mk (fun j => match j with
            | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 3)
            | ⟨1, _⟩ => FreeMonoid.of (1 : Fin 3))
        have hcomp :
            f₂ ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
              p01 ≫ thMonMul :=
          ThMonHom.ext (funext fun _ => by
            change FreeMonoid.lift f₂.word (FreeMonoid.of 0) =
              FreeMonoid.lift p01.word (FreeMonoid.of 0 * FreeMonoid.of 1)
            simp only [map_mul, FreeMonoid.lift_eval_of]
            rfl)
        rw [hcomp, M.map_comp_apply]
        congr 1
        apply (M.prodEquiv 2).injective
        funext k
        rw [(M.prodEquiv 2).apply_symm_apply]
        fin_cases k
        · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map p01 v) = x
          rw [← M.map_comp_apply]
          have hc : p01 ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
              ThMonHom.mk (m := ⟨3⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 3)) :=
            ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 0)
          rw [hc]
          exact M.prodEquiv_symm_proj 3 (vec3 x y z) 0
        · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map p01 v) = y
          rw [← M.map_comp_apply]
          have hc : p01 ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
              ThMonHom.mk (m := ⟨3⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 3)) :=
            ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 1)
          rw [hc]
          exact M.prodEquiv_symm_proj 3 (vec3 x y z) 1
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map f₂ v) = z
        rw [← M.map_comp_apply]
        have hcomp :
            f₂ ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
              ThMonHom.mk (m := ⟨3⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (2 : Fin 3)) :=
          ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 1)
        rw [hcomp]
        exact M.prodEquiv_symm_proj 3 (vec3 x y z) 2
    have hassoc : M.functor.map (f₁ ≫ thMonMul) v = M.functor.map (f₂ ≫ thMonMul) v :=
      congrArg (fun φ : (⟨3⟩ : ThMonObj) ⟶ ⟨1⟩ => M.functor.map φ v) thMon_assoc
    rw [M.map_comp_apply, M.map_comp_apply, h₁, h₂] at hassoc
    exact hassoc.symm
  one_mul x := by
    let g : (⟨1⟩ : ThMonObj) ⟶ ⟨2⟩ :=
      ThMonHom.mk (fun i => match i with
        | ⟨0, _⟩ => (1 : FreeMonoid (Fin 1))
        | ⟨1, _⟩ => FreeMonoid.of (0 : Fin 1))
    have hg : M.functor.map g x =
        (M.prodEquiv 2).symm
          (vec2 (M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)) x) := by
      apply (M.prodEquiv 2).injective
      funext i
      rw [(M.prodEquiv 2).apply_symm_apply]
      fin_cases i
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map g x) =
          M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)
        rw [← M.map_comp_apply]
        let t : (⟨1⟩ : ThMonObj) ⟶ ⟨0⟩ := ThMonHom.mk Fin.elim0
        have hc : g ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
            t ≫ thMonOne :=
          ThMonHom.ext (funext fun _ => by
            change FreeMonoid.lift g.word (FreeMonoid.of 0) = FreeMonoid.lift t.word 1
            simp only [FreeMonoid.lift_eval_of, map_one]
            rfl)
        rw [hc, M.map_comp_apply]
        congr 1
        apply (M.prodEquiv 0).injective
        funext k; exact Fin.elim0 k
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map g x) = x
        rw [← M.map_comp_apply]
        have hc : g ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
            𝟙 (⟨1⟩ : ThMonObj) :=
          ThMonHom.ext (funext fun j => by
            have hj : j = 0 := Subsingleton.elim j 0
            rw [hj]; exact FreeMonoid.lift_eval_of _ 1)
        rw [hc, M.map_id_apply]
    have hl : M.functor.map (g ≫ thMonMul) x = M.functor.map (𝟙 (⟨1⟩ : ThMonObj)) x :=
      congrArg (fun φ : (⟨1⟩ : ThMonObj) ⟶ ⟨1⟩ => M.functor.map φ x) thMon_left_unit
    rw [M.map_comp_apply, hg, M.map_id_apply] at hl
    exact hl
  mul_one x := by
    let g : (⟨1⟩ : ThMonObj) ⟶ ⟨2⟩ :=
      ThMonHom.mk (fun i => match i with
        | ⟨0, _⟩ => FreeMonoid.of (0 : Fin 1)
        | ⟨1, _⟩ => (1 : FreeMonoid (Fin 1)))
    have hg : M.functor.map g x =
        (M.prodEquiv 2).symm
          (vec2 x (M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0))) := by
      apply (M.prodEquiv 2).injective
      funext i
      rw [(M.prodEquiv 2).apply_symm_apply]
      fin_cases i
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map g x) = x
        rw [← M.map_comp_apply]
        have hc : g ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
            𝟙 (⟨1⟩ : ThMonObj) :=
          ThMonHom.ext (funext fun j => by
            have hj : j = 0 := Subsingleton.elim j 0
            rw [hj]; exact FreeMonoid.lift_eval_of _ 0)
        rw [hc, M.map_id_apply]
      · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
            (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map g x) =
          M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)
        rw [← M.map_comp_apply]
        let t : (⟨1⟩ : ThMonObj) ⟶ ⟨0⟩ := ThMonHom.mk Fin.elim0
        have hc : g ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
            t ≫ thMonOne :=
          ThMonHom.ext (funext fun _ => by
            change FreeMonoid.lift g.word (FreeMonoid.of 1) = FreeMonoid.lift t.word 1
            simp only [FreeMonoid.lift_eval_of, map_one]
            rfl)
        rw [hc, M.map_comp_apply]
        congr 1
        apply (M.prodEquiv 0).injective
        funext k; exact Fin.elim0 k
    have hr : M.functor.map (g ≫ thMonMul) x = M.functor.map (𝟙 (⟨1⟩ : ThMonObj)) x :=
      congrArg (fun φ : (⟨1⟩ : ThMonObj) ⟶ ⟨1⟩ => M.functor.map φ x) thMon_right_unit
    rw [M.map_comp_apply, hg, M.map_id_apply] at hr
    exact hr

/-- Helper building a `MonCat` morphism between explicit `Monoid` instances without typeclass
diamonds. -/
@[expose]
def mkMonCatHom {A B : Type u} (mA : Monoid A) (mB : Monoid B) (f : A → B)
    (h1 : f (@One.one A mA.toOne) = @One.one B mB.toOne)
    (hmul : ∀ x y : A,
      f (@HMul.hMul A A A (@instHMul A mA.toMul) x y) =
        @HMul.hMul B B B (@instHMul B mB.toMul) (f x) (f y)) :
    @MonCat.of A mA ⟶ @MonCat.of B mB := by
  let _ : Monoid A := mA
  let _ : Monoid B := mB
  exact MonCat.ofHom { toFun := f, map_one' := h1, map_mul' := hmul }

/-- Functor `ThMonModel.{u} ⥤ MonCat.{u}` extracting the underlying monoid (`main.tex:281`). -/
@[expose]
noncomputable def thMonModelToMonCat : ThMonModel.{u} ⥤ MonCat.{u} where
  obj M := @MonCat.of (M.functor.obj ⟨1⟩) M.toMonoid
  map {M N} φ :=
    mkMonCatHom M.toMonoid N.toMonoid (φ.nat.app ⟨1⟩)
      (by
        have h0 : φ.nat.app ⟨0⟩ ((M.prodEquiv 0).symm Fin.elim0) =
            (N.prodEquiv 0).symm Fin.elim0 := by
          apply (N.prodEquiv 0).injective
          funext k; exact Fin.elim0 k
        have hnat := congrArg (fun f : M.functor.obj ⟨0⟩ ⟶ N.functor.obj ⟨1⟩ =>
          f ((M.prodEquiv 0).symm Fin.elim0)) (φ.nat.naturality thMonOne)
        change φ.nat.app ⟨1⟩ (M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)) =
          N.functor.map thMonOne (φ.nat.app ⟨0⟩ ((M.prodEquiv 0).symm Fin.elim0)) at hnat
        change φ.nat.app ⟨1⟩ (M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)) =
          N.functor.map thMonOne ((N.prodEquiv 0).symm Fin.elim0)
        rw [hnat, h0])
      (fun x y => by
        have h2 : φ.nat.app ⟨2⟩ ((M.prodEquiv 2).symm (vec2 x y)) =
            (N.prodEquiv 2).symm (vec2 (φ.nat.app ⟨1⟩ x) (φ.nat.app ⟨1⟩ y)) := by
          apply (N.prodEquiv 2).injective
          funext i
          rw [(N.prodEquiv 2).apply_symm_apply]
          have hp := congrArg (fun f : M.functor.obj ⟨2⟩ ⟶ N.functor.obj ⟨1⟩ =>
            f ((M.prodEquiv 2).symm (vec2 x y)))
            (φ.nat.naturality (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of i)))
          change φ.nat.app ⟨1⟩ (M.functor.map _ ((M.prodEquiv 2).symm (vec2 x y))) =
            N.functor.map _ (φ.nat.app ⟨2⟩ ((M.prodEquiv 2).symm (vec2 x y))) at hp
          change N.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of i))
            (φ.nat.app ⟨2⟩ ((M.prodEquiv 2).symm (vec2 x y))) = _
          rw [← hp, M.prodEquiv_symm_proj]
          fin_cases i <;> rfl
        have hnat := congrArg (fun f : M.functor.obj ⟨2⟩ ⟶ N.functor.obj ⟨1⟩ =>
          f ((M.prodEquiv 2).symm (vec2 x y))) (φ.nat.naturality thMonMul)
        change φ.nat.app ⟨1⟩ (M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 x y))) =
          N.functor.map thMonMul (φ.nat.app ⟨2⟩ ((M.prodEquiv 2).symm (vec2 x y))) at hnat
        change φ.nat.app ⟨1⟩ (M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 x y))) =
          N.functor.map thMonMul
            ((N.prodEquiv 2).symm (vec2 (φ.nat.app ⟨1⟩ x) (φ.nat.app ⟨1⟩ y)))
        rw [hnat, h2])
  map_id _ := MonCat.ext fun _ => rfl
  map_comp _ _ := MonCat.ext fun _ => rfl

/-- Functor `MonCat.{u} ⥤ ThMonModel.{u}` interpreting `Th(Mon)` in any monoid `M`
(`main.tex:281`). -/
@[expose]
def monCatToThMonModel : MonCat.{u} ⥤ ThMonModel.{u} where
  obj M :=
    { functor :=
        { obj := fun n => Fin n.arity → M
          map := fun f => TypeCat.ofHom (fun v j => FreeMonoid.lift v (f.word j))
          map_id := fun n => by
            apply ConcreteCategory.hom_ext
            intro v
            funext j
            exact FreeMonoid.lift_eval_of v j
          map_comp := fun {m n k} f g => by
            apply ConcreteCategory.hom_ext
            intro v
            funext j
            change FreeMonoid.lift v (FreeMonoid.lift f.word (g.word j)) =
              FreeMonoid.lift (fun i => FreeMonoid.lift v (f.word i)) (g.word j)
            induction g.word j using FreeMonoid.inductionOn with
            | one => simp only [map_one]
            | of i => simp only [FreeMonoid.lift_eval_of]
            | mul u w ihu ihw => simp only [map_mul, ihu, ihw] }
      prodBijective := fun n => by
        refine ⟨fun v₁ v₂ h => ?_, fun g => ⟨fun i => g i 0, ?_⟩⟩
        · funext i
          have hi := congrFun (congrFun h i) 0
          change FreeMonoid.lift v₁ (FreeMonoid.of i) =
            FreeMonoid.lift v₂ (FreeMonoid.of i) at hi
          simpa only [FreeMonoid.lift_eval_of] using hi
        · funext i j
          have hj : j = 0 := Subsingleton.elim j 0
          rw [hj]
          exact FreeMonoid.lift_eval_of (fun k => g k 0) i }
  map {M N} f :=
    ⟨{ app := fun n => TypeCat.ofHom (fun v i => f.hom (v i))
       naturality := fun {m n} g => by
         apply ConcreteCategory.hom_ext
         intro v
         funext j
         change f.hom (FreeMonoid.lift v (g.word j)) =
           FreeMonoid.lift (fun i => f.hom (v i)) (g.word j)
         induction g.word j using FreeMonoid.inductionOn with
         | one => simp only [map_one]
         | of i => simp only [FreeMonoid.lift_eval_of]
         | mul u w ihu ihw => simp only [map_mul, ihu, ihw] }⟩
  map_id _ := ThMonModel.Hom.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))
  map_comp _ _ := ThMonModel.Hom.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))

private lemma thMonModel_eval_word (M : ThMonModel.{u}) (m : ℕ) (w : FreeMonoid (Fin m))
    (x : M.functor.obj ⟨m⟩) :
    M.functor.map (ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => w)) x =
      @FreeMonoid.lift (Fin m) (M.functor.obj ⟨1⟩) M.toMonoid
        (fun i => M.functor.map (ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩)
          (fun _ => FreeMonoid.of i)) x) w := by
  let _ : Monoid (M.functor.obj ⟨1⟩) := M.toMonoid
  induction w using FreeMonoid.inductionOn with
  | one =>
    rw [map_one]
    let t : (⟨m⟩ : ThMonObj) ⟶ ⟨0⟩ := ThMonHom.mk Fin.elim0
    have hc : ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => (1 : FreeMonoid (Fin m))) =
        t ≫ thMonOne :=
      ThMonHom.ext (funext fun _ => (map_one (FreeMonoid.lift t.word)).symm)
    rw [hc, M.map_comp_apply]
    change M.functor.map thMonOne (M.functor.map t x) =
      M.functor.map thMonOne ((M.prodEquiv 0).symm Fin.elim0)
    congr 1
    apply (M.prodEquiv 0).injective
    funext k; exact Fin.elim0 k
  | of i =>
    exact (FreeMonoid.lift_eval_of
      (fun j => M.functor.map (ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩)
        (fun _ => FreeMonoid.of j)) x) i).symm
  | mul u v ihu ihv =>
    let proj : Fin m → M.functor.obj ⟨1⟩ :=
      fun i => M.functor.map (ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of i)) x
    have hmul : FreeMonoid.lift proj (u * v) = FreeMonoid.lift proj u * FreeMonoid.lift proj v :=
      map_mul (FreeMonoid.lift proj) u v
    change M.functor.map (ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => u * v)) x =
      FreeMonoid.lift proj (u * v)
    rw [hmul, ← ihu, ← ihv]
    let p : (⟨m⟩ : ThMonObj) ⟶ ⟨2⟩ :=
      ThMonHom.mk (fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => v)
    have hc : ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => u * v) = p ≫ thMonMul :=
      ThMonHom.ext (funext fun _ => by
        change u * v = FreeMonoid.lift p.word (FreeMonoid.of 0 * FreeMonoid.of 1)
        simp only [map_mul, FreeMonoid.lift_eval_of]
        rfl)
    rw [hc, M.map_comp_apply]
    change M.functor.map thMonMul (M.functor.map p x) =
      M.functor.map thMonMul ((M.prodEquiv 2).symm (vec2 _ _))
    congr 1
    apply (M.prodEquiv 2).injective
    funext i
    rw [(M.prodEquiv 2).apply_symm_apply]
    fin_cases i
    · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
        (fun _ => FreeMonoid.of (0 : Fin 2))) (M.functor.map p x) = _
      rw [← M.map_comp_apply]
      have h0 : p ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 2)) =
          ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => u) :=
        ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 0)
      rw [h0]; rfl
    · change M.functor.map (ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩)
        (fun _ => FreeMonoid.of (1 : Fin 2))) (M.functor.map p x) = _
      rw [← M.map_comp_apply]
      have h1 : p ≫ ThMonHom.mk (m := ⟨2⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (1 : Fin 2)) =
          ThMonHom.mk (m := ⟨m⟩) (n := ⟨1⟩) (fun _ => v) :=
        ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ 1)
      rw [h1]; rfl

/-- **Equivalence `Prod(Th(Mon), Set) ≃ MonCat` (`main.tex:115-117`, `main.tex:281`)**:
the category of product-preserving models of `Th(Mon)` in `Type u` is equivalent to Mathlib's
category `MonCat.{u}` of monoids and monoid homomorphisms. -/
noncomputable def thMonModelEquivMonCat : ThMonModel.{u} ≌ MonCat.{u} where
  functor := thMonModelToMonCat.{u}
  inverse := monCatToThMonModel.{u}
  unitIso := NatIso.ofComponents
    (fun M =>
      { hom :=
          ⟨{ app := fun n => TypeCat.ofHom (M.prodEquiv n.arity).toFun
             naturality := fun {m n} f => by
               apply ConcreteCategory.hom_ext
               intro x
               funext j
               change M.functor.map (ThMonHom.mk (m := n) (n := ⟨1⟩) (fun _ => FreeMonoid.of j))
                   (M.functor.map f x) =
                 @FreeMonoid.lift _ _ M.toMonoid (M.prodEquiv m.arity x) (f.word j)
               rw [← M.map_comp_apply]
               have hc : f ≫ ThMonHom.mk (m := n) (n := ⟨1⟩) (fun _ => FreeMonoid.of j) =
                   ThMonHom.mk (m := m) (n := ⟨1⟩) (fun _ => f.word j) :=
                 ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ j)
               rw [hc]
               exact thMonModel_eval_word M m.arity (f.word j) x }⟩
        inv :=
          ⟨{ app := fun n => TypeCat.ofHom (M.prodEquiv n.arity).symm
             naturality := fun {m n} f => by
               apply ConcreteCategory.hom_ext
               intro (v : Fin m.arity → M.functor.obj ⟨1⟩)
               apply (M.prodEquiv n.arity).injective
               change (M.prodEquiv n.arity) ((M.prodEquiv n.arity).symm
                   (fun j => @FreeMonoid.lift _ _ M.toMonoid v (f.word j))) =
                 (M.prodEquiv n.arity) (M.functor.map f ((M.prodEquiv m.arity).symm v))
               rw [(M.prodEquiv n.arity).apply_symm_apply]
               funext j
               symm
               change M.functor.map (ThMonHom.mk (m := n) (n := ⟨1⟩) (fun _ => FreeMonoid.of j))
                   (M.functor.map f ((M.prodEquiv m.arity).symm v)) =
                 @FreeMonoid.lift _ _ M.toMonoid v (f.word j)
               rw [← M.map_comp_apply]
               have hc : f ≫ ThMonHom.mk (m := n) (n := ⟨1⟩) (fun _ => FreeMonoid.of j) =
                   ThMonHom.mk (m := m) (n := ⟨1⟩) (fun _ => f.word j) :=
                 ThMonHom.ext (funext fun _ => FreeMonoid.lift_eval_of _ j)
               rw [hc, thMonModel_eval_word M m.arity (f.word j)]
               exact congrArg (fun g => @FreeMonoid.lift _ _ M.toMonoid g (f.word j))
                 (funext fun i => M.prodEquiv_symm_proj m.arity v i) }⟩
        hom_inv_id := ThMonModel.Hom.ext (NatTrans.ext (funext fun n =>
          ConcreteCategory.hom_ext _ _ fun x => (M.prodEquiv n.arity).symm_apply_apply x))
        inv_hom_id := ThMonModel.Hom.ext (NatTrans.ext (funext fun n =>
          ConcreteCategory.hom_ext _ _ fun v => (M.prodEquiv n.arity).apply_symm_apply v)) })
    (fun {M N} φ => ThMonModel.Hom.ext (NatTrans.ext (funext fun n =>
      ConcreteCategory.hom_ext _ _ fun x => funext fun i => by
        have hp := congrArg (fun g : M.functor.obj n ⟶ N.functor.obj ⟨1⟩ => g x)
          (φ.nat.naturality (ThMonHom.mk (m := n) (n := ⟨1⟩) (fun _ => FreeMonoid.of i)))
        exact hp.symm)))
  counitIso := NatIso.ofComponents
    (fun M =>
      { hom := mkMonCatHom ((monCatToThMonModel.obj M).toMonoid) M.str (fun v : Fin 1 → M => v 0)
          rfl
          (fun x y => by
            let w : Fin 2 → M := ((monCatToThMonModel.obj M).prodEquiv 2).symm (vec2 x y)
            change FreeMonoid.lift w (FreeMonoid.of 0 * FreeMonoid.of 1) = x 0 * y 0
            rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
            have h0 := (monCatToThMonModel.obj M).prodEquiv_symm_proj 2 (vec2 x y) 0
            have h1 := (monCatToThMonModel.obj M).prodEquiv_symm_proj 2 (vec2 x y) 1
            have h0' : w 0 = x 0 := by
              have h00 := congrFun h0 0
              change FreeMonoid.lift w (FreeMonoid.of 0) = x 0 at h00
              simpa only [FreeMonoid.lift_eval_of] using h00
            have h1' : w 1 = y 0 := by
              have h10 := congrFun h1 0
              change FreeMonoid.lift w (FreeMonoid.of 1) = y 0 at h10
              simpa only [FreeMonoid.lift_eval_of] using h10
            rw [h0', h1'])
        inv := mkMonCatHom M.str ((monCatToThMonModel.obj M).toMonoid) (fun a (_ : Fin 1) => a)
          (funext fun (j : Fin 1) => by
            have hj : j = 0 := Subsingleton.elim j 0
            rw [hj]; rfl)
          (fun a b => funext fun (j : Fin 1) => by
            have hj : j = 0 := Subsingleton.elim j 0
            rw [hj]
            let fa : (monCatToThMonModel.obj M).functor.obj ⟨1⟩ := fun _ => a
            let fb : (monCatToThMonModel.obj M).functor.obj ⟨1⟩ := fun _ => b
            let w : Fin 2 → M := ((monCatToThMonModel.obj M).prodEquiv 2).symm (vec2 fa fb)
            change a * b = FreeMonoid.lift w (FreeMonoid.of 0 * FreeMonoid.of 1)
            rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
            have h0 := (monCatToThMonModel.obj M).prodEquiv_symm_proj 2 (vec2 fa fb) 0
            have h1 := (monCatToThMonModel.obj M).prodEquiv_symm_proj 2 (vec2 fa fb) 1
            have h0' : w 0 = a := by
              have h00 := congrFun h0 0
              change FreeMonoid.lift w (FreeMonoid.of 0) = a at h00
              simpa only [FreeMonoid.lift_eval_of] using h00
            have h1' : w 1 = b := by
              have h10 := congrFun h1 0
              change FreeMonoid.lift w (FreeMonoid.of 1) = b at h10
              simpa only [FreeMonoid.lift_eval_of] using h10
            rw [h0', h1'])
        hom_inv_id := MonCat.ext fun v => funext fun (j : Fin 1) => by
          have hj : j = 0 := Subsingleton.elim j 0
          rw [hj]; rfl
        inv_hom_id := MonCat.ext fun _ => rfl })
    (fun {M N} f => MonCat.ext fun _ => rfl)
  functor_unitIso_comp M := MonCat.ext fun x => by
    change M.functor.map (ThMonHom.mk (m := ⟨1⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of 0)) x = x
    have hid : ThMonHom.mk (m := ⟨1⟩) (n := ⟨1⟩) (fun _ => FreeMonoid.of (0 : Fin 1)) =
        𝟙 (⟨1⟩ : ThMonObj) :=
      ThMonHom.ext (funext fun j => by
        have hj : j = 0 := Subsingleton.elim j 0
        rw [hj]; rfl)
    rw [hid]
    exact M.map_id_apply ⟨1⟩ x

/-! ## `Th(BoolAlg)` Presentation: Counterexample and Sharp Repair (`main.tex:283-306`) -/

/-- Exact signature and equations printed in the `Th(BoolAlg)` table (`main.tex:290-303`):
associativity, commutativity, and unit laws for `∧` and `∨`, distributivity of `∧` over `∨`,
involution for `¬`, and De Morgan's laws. -/
structure PaperBoolAlgAxioms (α : Type u) where
  /-- Binary conjunction `∧`. -/
  inf : α → α → α
  /-- Binary disjunction `∨`. -/
  sup : α → α → α
  /-- Top constant `⊤`. -/
  top : α
  /-- Bottom constant `⊥`. -/
  bot : α
  /-- Unary negation `¬`. -/
  neg : α → α
  /-- Associativity of `∧`. -/
  inf_assoc : ∀ a b c, inf (inf a b) c = inf a (inf b c)
  /-- Commutativity of `∧`. -/
  inf_comm : ∀ a b, inf a b = inf b a
  /-- Unit law for `∧`. -/
  inf_top : ∀ a, inf a top = a
  /-- Associativity of `∨`. -/
  sup_assoc : ∀ a b c, sup (sup a b) c = sup a (sup b c)
  /-- Commutativity of `∨`. -/
  sup_comm : ∀ a b, sup a b = sup b a
  /-- Unit law for `∨`. -/
  sup_bot : ∀ a, sup a bot = a
  /-- Distributivity of `∧` over `∨`. -/
  inf_sup_left : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)
  /-- Involution for `¬`. -/
  neg_neg : ∀ a, neg (neg a) = a
  /-- De Morgan law for `∧`. -/
  neg_inf : ∀ a b, neg (inf a b) = sup (neg a) (neg b)
  /-- De Morgan law for `∨`. -/
  neg_sup : ∀ a b, neg (sup a b) = inf (neg a) (neg b)

/-- The 3-element Kleene / De Morgan chain `Fin 3` (`0 < 1 < 2`) with `¬0 = 2`, `¬1 = 1`,
`¬2 = 0`. -/
def deMorganThree : PaperBoolAlgAxioms (Fin 3) where
  inf a b := min a b
  sup a b := max a b
  top := 2
  bot := 0
  neg a := ⟨2 - a.val, by omega⟩
  inf_assoc := by decide
  inf_comm := by decide
  inf_top := by decide
  sup_assoc := by decide
  sup_comm := by decide
  sup_bot := by decide
  inf_sup_left := by decide
  neg_neg := by decide
  neg_inf := by decide
  neg_sup := by decide

/-- **Counterexample (`main.tex:298-303`)**: The printed equations for `Th(BoolAlg)` are satisfied
by the 3-element De Morgan chain `deMorganThree`, which fails the complement laws (`1 ∧ ¬1 = 1 ≠ 0`)
and therefore admits no compatible `BooleanAlgebra` structure. -/
theorem deMorganThree_not_booleanAlgebra :
    deMorganThree.inf 1 (deMorganThree.neg 1) ≠ deMorganThree.bot ∧
    ∀ (inst : BooleanAlgebra (Fin 3)),
      ¬ ((∀ a b, @Min.min (Fin 3) inst.toMin a b = deMorganThree.inf a b) ∧
         (∀ a, @Compl.compl (Fin 3) inst.toCompl a = deMorganThree.neg a) ∧
         (@Bot.bot (Fin 3) inst.toBot = deMorganThree.bot)) := by
  refine ⟨by decide, fun inst ⟨hinf, hcompl, hbot⟩ => ?_⟩
  have h : @Min.min (Fin 3) inst.toMin 1 (@Compl.compl (Fin 3) inst.toCompl 1) =
      @Bot.bot (Fin 3) inst.toBot :=
    inst.le_antisymm _ _ (inst.inf_compl_le_bot 1) (inst.bot_le _)
  rw [hinf, hcompl, hbot] at h
  exact absurd h (by decide)

/-- **Sharp Repair (`main.tex:298-303`)**: Adding the single complement law `a ∧ ¬a = ⊥` to the
printed `PaperBoolAlgAxioms` recovers a full Mathlib `BooleanAlgebra` whose operations coincide
with `inf`, `sup`, `top`, `bot`, and `neg`. -/
@[instance_reducible]
def booleanAlgebraOfPaperAxiomsCompl {α : Type u} (A : PaperBoolAlgAxioms α)
    (hcompl : ∀ a, A.inf a (A.neg a) = A.bot) : BooleanAlgebra α := by
  have hneg_bot : A.neg A.bot = A.top := by
    calc
      A.neg A.bot = A.inf (A.neg A.bot) A.top := (A.inf_top _).symm
      _ = A.inf (A.neg A.bot) (A.neg (A.neg A.top)) := by rw [A.neg_neg]
      _ = A.neg (A.sup A.bot (A.neg A.top)) := (A.neg_sup A.bot (A.neg A.top)).symm
      _ = A.neg (A.neg A.top) := by rw [A.sup_comm, A.sup_bot]
      _ = A.top := A.neg_neg A.top
  have hsup_compl : ∀ a, A.sup a (A.neg a) = A.top := fun a => by
    have h := congrArg A.neg (hcompl (A.neg a))
    rw [A.neg_inf, A.neg_neg, hneg_bot] at h
    exact h
  have hinf_idem : ∀ a, A.inf a a = a := fun a => by
    calc
      A.inf a a = A.sup (A.inf a a) A.bot := (A.sup_bot _).symm
      _ = A.sup (A.inf a a) (A.inf a (A.neg a)) := by rw [hcompl]
      _ = A.inf a (A.sup a (A.neg a)) := (A.inf_sup_left a a (A.neg a)).symm
      _ = A.inf a A.top := by rw [hsup_compl]
      _ = a := A.inf_top a
  have hsup_idem : ∀ a, A.sup a a = a := fun a => by
    have h := congrArg A.neg (hinf_idem (A.neg a))
    rw [A.neg_inf, A.neg_neg] at h
    exact h
  have hsup_top : ∀ a, A.sup a A.top = A.top := fun a => by
    calc
      A.sup a A.top = A.sup a (A.sup a (A.neg a)) := by rw [hsup_compl a]
      _ = A.sup (A.sup a a) (A.neg a) := (A.sup_assoc _ _ _).symm
      _ = A.sup a (A.neg a) := by rw [hsup_idem]
      _ = A.top := hsup_compl a
  have hinf_sup_self : ∀ a b, A.inf a (A.sup a b) = a := fun a b => by
    calc
      A.inf a (A.sup a b) = A.sup (A.inf a a) (A.inf a b) := A.inf_sup_left a a b
      _ = A.sup (A.inf a A.top) (A.inf a b) := by rw [hinf_idem, A.inf_top]
      _ = A.inf a (A.sup A.top b) := (A.inf_sup_left a A.top b).symm
      _ = A.inf a A.top := by rw [A.sup_comm, hsup_top]
      _ = a := A.inf_top a
  have hsup_inf_self : ∀ a b, A.sup a (A.inf a b) = a := fun a b => by
    have h := congrArg A.neg (hinf_sup_self (A.neg a) (A.neg b))
    rw [A.neg_inf, A.neg_sup, A.neg_neg, A.neg_neg] at h
    exact h
  have hsup_inf_left : ∀ a b c, A.sup a (A.inf b c) = A.inf (A.sup a b) (A.sup a c) :=
    fun a b c => by
      have h := congrArg A.neg (A.inf_sup_left (A.neg a) (A.neg b) (A.neg c))
      rw [A.neg_inf, A.neg_sup, A.neg_sup, A.neg_inf, A.neg_inf,
        A.neg_neg, A.neg_neg, A.neg_neg] at h
      exact h
  exact
    { sup := A.sup
      inf := A.inf
      le := fun a b => A.sup a b = b
      le_refl := hsup_idem
      le_trans := fun a b c hab hbc => by
        rw [← hbc, ← A.sup_assoc, hab]
      le_antisymm := fun a b hab hba => by
        calc
          a = A.sup b a := hba.symm
          _ = A.sup a b := A.sup_comm b a
          _ = b := hab
      le_sup_left := fun a b => by
        rw [← A.sup_assoc, hsup_idem]
      le_sup_right := fun a b => by
        rw [A.sup_comm b (A.sup a b), A.sup_assoc, hsup_idem]
      sup_le := fun a b c hac hbc => by
        rw [A.sup_assoc, hbc, hac]
      inf_le_left := fun a b => by
        rw [A.sup_comm, hsup_inf_self]
      inf_le_right := fun a b => by
        rw [A.sup_comm, A.inf_comm, hsup_inf_self]
      le_inf := fun a b c hab hac => by
        rw [hsup_inf_left, hab, hac]
      le_sup_inf := fun a b c => by
        change A.sup (A.inf (A.sup a b) (A.sup a c)) (A.sup a (A.inf b c)) =
          A.sup a (A.inf b c)
        rw [← hsup_inf_left, hsup_idem]
      top := A.top
      le_top := fun a => hsup_top a
      bot := A.bot
      bot_le := fun a => by
        rw [A.sup_comm, A.sup_bot]
      compl := A.neg
      sdiff := fun a b => A.inf a (A.neg b)
      himp := fun a b => A.sup (A.neg a) b
      inf_compl_le_bot := fun a => by
        change A.sup (A.inf a (A.neg a)) A.bot = A.bot
        rw [hcompl, A.sup_bot]
      top_le_sup_compl := fun a => by
        change A.sup A.top (A.sup a (A.neg a)) = A.sup a (A.neg a)
        rw [hsup_compl, hsup_idem]
      sdiff_eq := fun _ _ => rfl
      himp_eq := fun a b => A.sup_comm (A.neg a) b }

end Papers.arxiv_1610_02247

end
