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

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Basic

/-!
# Lawvere 2-Theory of Monoids `Th₂(Mon)` and Binary-Tree Normalization

This module formalizes Section 4 of Mike Stay and Lucius Gregory Meredith's
"Logic as a distributive law" (`arXiv:1610.02247`, `main.tex:369-409`):

- Binary trees `MonTree X` representing unnormalized words of the free monoid on `X`
  (`main.tex:371, 402`).
- Directed normalization rewrites `MonTreeStep` eliminating units `(e · x) ⭢ x`, `(x · e) ⭢ x`
  and shifting parentheses right `((x · y) · z) ⭢ (x · (y · z))` (`main.tex:371, 390-393`;
  noting that `main.tex:390` reverses the printed domain/codomain of `a` relative to `main.tex:371`
  and the pentagon/triangle equations `main.tex:396-397`).
- Proof-relevant rewrite category `MonTreeHom` modulo the pentagon equation
  `a ∘ a = (S × a) ∘ a ∘ (a × S)` and triangle equation `r × S = (S × l) ∘ a`
  (`main.tex:396-397`), together with a canonical functor into Mathlib's `FreeMonoidalCategory X`
  whose coherence (`FreeMonoidalCategory.subsingleton_hom`) identifies all parallel rewrites.
- Right-associated unit-free normal form `MonTree.normalize`, soundness (`step_preserves_word`),
  reachability (`reduces_to_normalize`), irreducibility (`normalize_isNormalForm`), and
  uniqueness of normal forms (`unique_normal_form`).
- The Section 4 formula `(e · ⊤)` denoting trees whose left child is `e`, and the explicit proof
  morphism `((r ∘ l) ∨ y) : ((e · (x · e)) ∨ y) ⟶ (x ∨ y)` (`main.tex:404-406`).
-/

public section

namespace Papers.arxiv_1610_02247

open CategoryTheory MonoidalCategory

universe u

/-! ## Binary Trees of Monoid Elements and Directed Normalization (`main.tex:371-402`) -/

/-- Binary trees of monoid elements over a generator type `X` (`main.tex:371, 402`). -/
inductive MonTree (X : Type u) : Type u
  | var : X → MonTree X
  | unit : MonTree X
  | mul : MonTree X → MonTree X → MonTree X
  deriving DecidableEq

namespace MonTree

/-- Underlying word in `FreeMonoid X` obtained by flattening a binary tree. -/
def toWord {X : Type u} : MonTree X → FreeMonoid X
  | .var x => FreeMonoid.of x
  | .unit => 1
  | .mul t₁ t₂ => t₁.toWord * t₂.toWord

/-- Single-step directed normalization rewrite on `MonTree X` (`main.tex:371, 390-393`):
- `assoc`: `((x · y) · z) ⭢ (x · (y · z))` (shifting parentheses to the right),
- `leftUnit`: `(e · x) ⭢ x`,
- `rightUnit`: `(x · e) ⭢ x`,
closed under left and right subtrees. -/
inductive Step {X : Type u} : MonTree X → MonTree X → Prop
  | assoc (x y z : MonTree X) : Step (.mul (.mul x y) z) (.mul x (.mul y z))
  | leftUnit (x : MonTree X) : Step (.mul .unit x) x
  | rightUnit (x : MonTree X) : Step (.mul x .unit) x
  | mulLeft {x x' : MonTree X} (y : MonTree X) : Step x x' → Step (.mul x y) (.mul x' y)
  | mulRight (x : MonTree X) {y y' : MonTree X} : Step y y' → Step (.mul x y) (.mul x y')

/-- Multi-step directed rewrite relation `ReflTransGen Step`. -/
abbrev MStep {X : Type u} : MonTree X → MonTree X → Prop :=
  Relation.ReflTransGen Step

/-- Every directed rewrite step preserves the underlying word in `FreeMonoid X`. -/
theorem step_preserves_word {X : Type u} {t₁ t₂ : MonTree X} (h : Step t₁ t₂) :
    t₁.toWord = t₂.toWord := by
  induction h with
  | assoc x y z => exact mul_assoc x.toWord y.toWord z.toWord
  | leftUnit x => exact one_mul x.toWord
  | rightUnit x => exact mul_one x.toWord
  | mulLeft y _ ih => exact congrArg (· * y.toWord) ih
  | mulRight x _ ih => exact congrArg (x.toWord * ·) ih

/-- Every multi-step rewrite preserves the underlying word in `FreeMonoid X`. -/
theorem mstep_preserves_word {X : Type u} {t₁ t₂ : MonTree X} (h : MStep t₁ t₂) :
    t₁.toWord = t₂.toWord := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (step_preserves_word hstep)

/-- Congruence of multi-step rewriting in the left argument of `mul`. -/
lemma mstep_mulLeft {X : Type u} {x x' : MonTree X} (y : MonTree X) (h : MStep x x') :
    MStep (.mul x y) (.mul x' y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (Step.mulLeft y hstep)

/-- Congruence of multi-step rewriting in the right argument of `mul`. -/
lemma mstep_mulRight {X : Type u} (x : MonTree X) {y y' : MonTree X} (h : MStep y y') :
    MStep (.mul x y) (.mul x y') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (Step.mulRight x hstep)

/-- Right-associated unit-free tree built from a list of generators. -/
def ofList {X : Type u} : List X → MonTree X
  | [] => .unit
  | [x] => .var x
  | x :: y :: rest => .mul (.var x) (ofList (y :: rest))

/-- Normal form of a binary tree: right-associated and unit-free (`main.tex:371`). -/
def normalize {X : Type u} (t : MonTree X) : MonTree X :=
  ofList t.toWord.toList

/-- Flattening `ofList l` recovers `FreeMonoid.ofList l`. -/
lemma toWord_ofList {X : Type u} (l : List X) :
    (ofList l).toWord = FreeMonoid.ofList l := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    change FreeMonoid.of x * (ofList (y :: rest)).toWord = FreeMonoid.ofList (x :: y :: rest)
    rw [toWord_ofList (y :: rest)]
    rfl

/-- A tree `t` is in normal form if no directed rewrite step applies to `t`. -/
def IsNormalForm {X : Type u} (t : MonTree X) : Prop :=
  ∀ t', ¬ Step t t'

private lemma ofList_cons_ne_unit {X : Type u} (y : X) (rest : List X) :
    ofList (y :: rest) ≠ .unit := by
  cases rest <;> simp only [ofList, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Every right-associated unit-free tree `ofList l` is a normal form. -/
theorem ofList_isNormalForm {X : Type u} (l : List X) : IsNormalForm (ofList l) := by
  match l with
  | [] =>
    intro t' h; cases h
  | [x] =>
    intro t' h; cases h
  | x :: y :: rest =>
    intro t' h
    change Step (.mul (.var x) (ofList (y :: rest))) t' at h
    have hne : ofList (y :: rest) ≠ .unit := ofList_cons_ne_unit y rest
    generalize ht₂ : ofList (y :: rest) = t₂ at h hne
    cases h with
    | rightUnit => exact hne rfl
    | mulLeft _ hx => cases hx
    | mulRight _ hrest =>
      subst ht₂
      exact ofList_isNormalForm (y :: rest) _ hrest

/-- `t.normalize` is always in normal form. -/
theorem normalize_isNormalForm {X : Type u} (t : MonTree X) : IsNormalForm t.normalize :=
  ofList_isNormalForm t.toWord.toList

private lemma mstep_mul_ofList {X : Type u} (l₁ l₂ : List X) :
    MStep (.mul (ofList l₁) (ofList l₂)) (ofList (l₁ ++ l₂)) := by
  match l₁ with
  | [] =>
    exact Relation.ReflTransGen.single (Step.leftUnit (ofList l₂))
  | [x] =>
    match l₂ with
    | [] => exact Relation.ReflTransGen.single (Step.rightUnit (.var x))
    | y :: rest => exact Relation.ReflTransGen.refl
  | x :: y :: rest =>
    have h1 : MStep (.mul (.mul (.var x) (ofList (y :: rest))) (ofList l₂))
        (.mul (.var x) (.mul (ofList (y :: rest)) (ofList l₂))) :=
      Relation.ReflTransGen.single (Step.assoc (.var x) (ofList (y :: rest)) (ofList l₂))
    have h2 : MStep (.mul (.var x) (.mul (ofList (y :: rest)) (ofList l₂)))
        (.mul (.var x) (ofList ((y :: rest) ++ l₂))) :=
      mstep_mulRight (.var x) (mstep_mul_ofList (y :: rest) l₂)
    exact Relation.ReflTransGen.trans h1 h2

/-- **Normalization Theorem (`main.tex:371, 402`)**: Every binary tree `t : MonTree X` rewrites
in finitely many directed steps to its right-associated unit-free normal form `t.normalize`. -/
theorem reduces_to_normalize {X : Type u} (t : MonTree X) : MStep t t.normalize := by
  induction t with
  | var x =>
    exact Relation.ReflTransGen.refl
  | unit =>
    exact Relation.ReflTransGen.refl
  | mul t₁ t₂ ih₁ ih₂ =>
    have h12 : MStep (.mul t₁ t₂) (.mul t₁.normalize t₂.normalize) :=
      Relation.ReflTransGen.trans (mstep_mulLeft t₂ ih₁) (mstep_mulRight t₁.normalize ih₂)
    have h3 : MStep (.mul (ofList t₁.toWord.toList) (ofList t₂.toWord.toList))
        (ofList (t₁.toWord.toList ++ t₂.toWord.toList)) :=
      mstep_mul_ofList t₁.toWord.toList t₂.toWord.toList
    have heq : ofList (t₁.toWord.toList ++ t₂.toWord.toList) = (MonTree.mul t₁ t₂).normalize := by
      simp only [normalize, toWord, FreeMonoid.toList_mul]
    rw [heq] at h3
    exact Relation.ReflTransGen.trans h12 h3

/-- Any tree in normal form is equal to `ofList t.toWord.toList`. -/
theorem eq_normalize_of_isNormalForm {X : Type u} {t : MonTree X} (hnf : IsNormalForm t) :
    t = t.normalize := by
  induction t with
  | var x => rfl
  | unit => rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    cases t₁ with
    | unit => exact absurd (Step.leftUnit t₂) (hnf _)
    | mul a b => exact absurd (Step.assoc a b t₂) (hnf _)
    | var x =>
      cases t₂ with
      | unit => exact absurd (Step.rightUnit (.var x)) (hnf _)
      | var y => rfl
      | mul a b =>
        have hnf2 : IsNormalForm (.mul a b) := fun t' h => hnf _ (Step.mulRight (.var x) h)
        have h2 := ih₂ hnf2
        have hne : (MonTree.mul a b).toWord.toList ≠ [] := by
          intro hnil
          have h1 : (MonTree.mul a b).normalize = .unit := by
            simp only [normalize, hnil, ofList]
          rw [h1] at h2
          cases h2
        cases hl : (MonTree.mul a b).toWord.toList with
        | nil => exact absurd hl hne
        | cons y rest =>
          have h2' : MonTree.mul a b = ofList (y :: rest) := by
            simpa only [normalize, hl] using h2
          have hword : (MonTree.mul (.var x) (.mul a b)).toWord.toList = x :: y :: rest := by
            change FreeMonoid.toList (FreeMonoid.of x * (MonTree.mul a b).toWord) = x :: y :: rest
            rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, hl, List.singleton_append]
          rw [normalize, hword, h2']
          rfl

/-- **Uniqueness of Normal Forms (`main.tex:371, 402`)**: If a binary tree `t` rewrites to two
normal forms `u` and `v`, then `u = v = t.normalize`. -/
theorem unique_normal_form {X : Type u} {t u v : MonTree X}
    (hu : MStep t u) (hv : MStep t v) (hnu : IsNormalForm u) (hnv : IsNormalForm v) :
    u = v := by
  have hu' : u = u.normalize := eq_normalize_of_isNormalForm hnu
  have hv' : v = v.normalize := eq_normalize_of_isNormalForm hnv
  have hwu : t.toWord = u.toWord := mstep_preserves_word hu
  have hwv : t.toWord = v.toWord := mstep_preserves_word hv
  rw [hu', hv']
  simp only [normalize, ← hwu, ← hwv]

/-! ## Proof-Relevant Rewrite Category `Th₂(Mon)` and Mac Lane Coherence (`main.tex:388-402`) -/

/-- Formal directed 2-morphisms (rewrites) between binary trees in the free model of `Th₂(Mon)`
on a set `X` (`main.tex:388-393`). -/
inductive Rewrite {X : Type u} : MonTree X → MonTree X → Type u
  | id (t : MonTree X) : Rewrite t t
  | assoc (x y z : MonTree X) : Rewrite (.mul (.mul x y) z) (.mul x (.mul y z))
  | leftUnit (x : MonTree X) : Rewrite (.mul .unit x) x
  | rightUnit (x : MonTree X) : Rewrite (.mul x .unit) x
  | comp {t₁ t₂ t₃ : MonTree X} : Rewrite t₁ t₂ → Rewrite t₂ t₃ → Rewrite t₁ t₃
  | mul {x₁ x₂ y₁ y₂ : MonTree X} :
      Rewrite x₁ x₂ → Rewrite y₁ y₂ → Rewrite (.mul x₁ y₁) (.mul x₂ y₂)

/-- Equivalence relation on formal `Th₂(Mon)` rewrites generated by category laws, bifunctoriality,
the pentagon equation `a ∘ a = (S × a) ∘ a ∘ (a × S)`, and the triangle equation
`r × S = (S × l) ∘ a` (`main.tex:394-398`). -/
inductive RewriteEquiv {X : Type u} : ∀ {t₁ t₂ : MonTree X}, Rewrite t₁ t₂ → Rewrite t₁ t₂ → Prop
  | refl {t₁ t₂} (f : Rewrite t₁ t₂) : RewriteEquiv f f
  | symm {t₁ t₂} {f g : Rewrite t₁ t₂} : RewriteEquiv f g → RewriteEquiv g f
  | trans {t₁ t₂} {f g h : Rewrite t₁ t₂} :
      RewriteEquiv f g → RewriteEquiv g h → RewriteEquiv f h
  | comp_congr {t₁ t₂ t₃} {f f' : Rewrite t₁ t₂} {g g' : Rewrite t₂ t₃} :
      RewriteEquiv f f' → RewriteEquiv g g' → RewriteEquiv (.comp f g) (.comp f' g')
  | mul_congr {x₁ x₂ y₁ y₂} {f f' : Rewrite x₁ x₂} {g g' : Rewrite y₁ y₂} :
      RewriteEquiv f f' → RewriteEquiv g g' → RewriteEquiv (.mul f g) (.mul f' g')
  | id_comp {t₁ t₂} (f : Rewrite t₁ t₂) : RewriteEquiv (.comp (.id t₁) f) f
  | comp_id {t₁ t₂} (f : Rewrite t₁ t₂) : RewriteEquiv (.comp f (.id t₂)) f
  | comp_assoc {t₁ t₂ t₃ t₄} (f : Rewrite t₁ t₂) (g : Rewrite t₂ t₃) (h : Rewrite t₃ t₄) :
      RewriteEquiv (.comp (.comp f g) h) (.comp f (.comp g h))
  | mul_id (x y : MonTree X) : RewriteEquiv (.mul (.id x) (.id y)) (.id (.mul x y))
  | mul_comp {x₁ x₂ x₃ y₁ y₂ y₃ : MonTree X}
      (f₁ : Rewrite x₁ x₂) (f₂ : Rewrite x₂ x₃) (g₁ : Rewrite y₁ y₂) (g₂ : Rewrite y₂ y₃) :
      RewriteEquiv (.comp (.mul f₁ g₁) (.mul f₂ g₂)) (.mul (.comp f₁ f₂) (.comp g₁ g₂))
  /-- Pentagon equation: `(a × S) ≫ a ≫ (S × a) = a ≫ a` (`main.tex:396`). -/
  | pentagon (w x y z : MonTree X) :
      RewriteEquiv
        (.comp (.mul (.assoc w x y) (.id z))
          (.comp (.assoc w (.mul x y) z) (.mul (.id w) (.assoc x y z))))
        (.comp (.assoc (.mul w x) y z) (.assoc w x (.mul y z)))
  /-- Triangle equation: `a ≫ (S × l) = r × S` (`main.tex:397`). -/
  | triangle (x y : MonTree X) :
      RewriteEquiv
        (.comp (.assoc x .unit y) (.mul (.id x) (.leftUnit y)))
        (.mul (.rightUnit x) (.id y))

/-- Setoid on formal `Th₂(Mon)` rewrites. -/
instance setoidRewrite {X : Type u} (t₁ t₂ : MonTree X) : Setoid (Rewrite t₁ t₂) where
  r := RewriteEquiv
  iseqv := ⟨RewriteEquiv.refl, RewriteEquiv.symm, RewriteEquiv.trans⟩

/-- Category structure on `MonTree X` with morphisms equal to `Th₂(Mon)` rewrites modulo the
pentagon and triangle coherence equations (`main.tex:373-402`). -/
instance instCategoryMonTree {X : Type u} : Category.{u} (MonTree X) where
  Hom t₁ t₂ := Quotient (setoidRewrite t₁ t₂)
  id t := Quotient.mk _ (.id t)
  comp := Quotient.map₂ Rewrite.comp (fun _ _ hf _ _ hg => RewriteEquiv.comp_congr hf hg)
  id_comp := by rintro _ _ ⟨f⟩; exact Quotient.sound (RewriteEquiv.id_comp f)
  comp_id := by rintro _ _ ⟨f⟩; exact Quotient.sound (RewriteEquiv.comp_id f)
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (RewriteEquiv.comp_assoc f g h)

/-- Canonical object map sending binary trees into Mathlib's `FreeMonoidalCategory X`. -/
def toFreeMonoidalObj {X : Type u} : MonTree X → FreeMonoidalCategory X
  | .var x => FreeMonoidalCategory.of x
  | .unit => FreeMonoidalCategory.unit
  | .mul t₁ t₂ => FreeMonoidalCategory.tensor (toFreeMonoidalObj t₁) (toFreeMonoidalObj t₂)

/-- Canonical morphism map sending directed `Th₂(Mon)` rewrites into Mathlib's
`FreeMonoidalCategory X`. -/
def toFreeMonoidalMapAux {X : Type u} :
    ∀ {t₁ t₂ : MonTree X}, Rewrite t₁ t₂ → (toFreeMonoidalObj t₁ ⟶ toFreeMonoidalObj t₂)
  | _, _, .id _ => 𝟙 _
  | _, _, .assoc x y z => (α_ (toFreeMonoidalObj x) (toFreeMonoidalObj y) (toFreeMonoidalObj z)).hom
  | _, _, .leftUnit x => (λ_ (toFreeMonoidalObj x)).hom
  | _, _, .rightUnit x => (ρ_ (toFreeMonoidalObj x)).hom
  | _, _, .comp f g => toFreeMonoidalMapAux f ≫ toFreeMonoidalMapAux g
  | _, _, .mul f g => toFreeMonoidalMapAux f ⊗ₘ toFreeMonoidalMapAux g

/-- Canonical functor from the directed `Th₂(Mon)` rewrite category `MonTree X` into Mathlib's
`FreeMonoidalCategory X`. By Mac Lane coherence (`FreeMonoidalCategory.subsingleton_hom`), every
two parallel rewrites map to the exact same isomorphism in `FreeMonoidalCategory X`. -/
def toFreeMonoidal {X : Type u} : MonTree X ⥤ FreeMonoidalCategory X where
  obj := toFreeMonoidalObj
  map {t₁ t₂} := Quotient.lift toFreeMonoidalMapAux (fun _ _ _ => Subsingleton.elim _ _)
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩; rfl

/-- Mac Lane coherence image theorem: any two parallel `Th₂(Mon)` rewrites `f, g : t₁ ⟶ t₂`
have the same image in `FreeMonoidalCategory X`. -/
theorem toFreeMonoidal_map_eq {X : Type u} {t₁ t₂ : MonTree X} (f g : t₁ ⟶ t₂) :
    toFreeMonoidal.map f = toFreeMonoidal.map g :=
  Subsingleton.elim _ _

/-! ## Section 4 Formula `(e · ⊤)` and Explicit Proof `((r ∘ l) ∨ y)` (`main.tex:404-406`) -/

/-- Formula `(e · ⊤)` denoting the set of binary trees whose left child is the identity `unit`
(`main.tex:404`). -/
def leftChildUnitSet (X : Type u) : Set (MonTree X) :=
  { t | ∃ t', t = .mul .unit t' }

/-- Characterization of `(e · ⊤)` as pointwise product `{unit} · Set.univ` in `MonTree X`. -/
theorem leftChildUnitSet_eq_pointwise (X : Type u) :
    leftChildUnitSet X = { t | ∃ a ∈ ({MonTree.unit} : Set (MonTree X)),
      ∃ b ∈ (Set.univ : Set (MonTree X)), MonTree.mul a b = t } := by
  ext t
  simp only [leftChildUnitSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨t', rfl⟩; exact ⟨.unit, rfl, t', rfl⟩
  · rintro ⟨_, rfl, b, rfl⟩; exact ⟨b, rfl⟩

/-- Explicit proof morphism `r ∘ l : (e · (x · e)) ⟶ x` in `MonTree X` (`main.tex:405`). -/
def exampleUnitElimProof {X : Type u} (x : MonTree X) :
    MonTree.mul .unit (.mul x .unit) ⟶ x :=
  Quotient.mk _ (.comp (.leftUnit (.mul x .unit)) (.rightUnit x))

/-- Pointwise lifting of the Section 4 proof `((r ∘ l) ∨ y) : ((e · (x · e)) ∨ y) → (x ∨ y)`
on sets of binary trees (`main.tex:405-406`): every tree in `{e · (x · e), y}` admits a
`Th₂(Mon)` rewrite to a tree in `{x, y}`. -/
theorem exampleProof_or_sound {X : Type u} (x y : MonTree X) :
    ∀ t ∈ ({MonTree.mul .unit (.mul x .unit), y} : Set (MonTree X)),
      ∃ t' ∈ ({x, y} : Set (MonTree X)), Nonempty (t ⟶ t') := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with ht1 | ht2
  · rw [ht1]
    exact ⟨x, Or.inl rfl, ⟨exampleUnitElimProof x⟩⟩
  · rw [ht2]
    exact ⟨y, Or.inr rfl, ⟨𝟙 y⟩⟩

end MonTree

end Papers.arxiv_1610_02247

end
