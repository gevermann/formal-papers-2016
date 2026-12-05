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
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Category.BoolAlg
public import Papers.arxiv_1610_02247.DistributiveLaw

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Basic

/-!
# Free Boolean Algebra Monad, Distributive Law Obstruction, and Monoid Formula Logic

This module formalizes the free Boolean algebra monad, distributive-law analysis, and monoid
formula semantics from Section 3 of Mike Stay and Lucius Gregory Meredith's "Logic as a
distributive law" (`arXiv:1610.02247`, `main.tex:307-368`):

- The genuine free Boolean algebra `FreeBoolAlg α`, its universal property via finite-support DNF
  completeness, the adjunction `FreeBoolAlg.adj : FreeBoolAlg.free ⊣ forget BoolAlg`, and the monad
  `freeBoolAlgMonad : CategoryTheory.Monad (Type u)` (`main.tex:307`).
- **Impossibility theorem (`no_distributive_law_mon_freeBoolAlg`)**: no Beck distributive law
  `δ : Mon ∘ FreeBoolAlg ⇒ FreeBoolAlg ∘ Mon` can satisfy `(a ∨ b) · c = (a · c) ∨ (b · c)` and
  `⊤ · ⊥ = ⊥` (`main.tex:338-360`).
- The formula algebra `FormExpr X` for `Th(Mon) + Th(BoolAlg)` and its unique pointwise
  interpretation `FormExpr.interp : FormExpr X → Set (FreeMonoid X)` satisfying all eight equations
  of `main.tex:353-360`, the worked example `((a ∨ (b · d)) · (c ∨ d))` (`main.tex:338-343`), and
  the primality formula `prime = ¬e ∧ ¬(¬e · ¬e)` yielding generators in `FreeMonoid X` and primes
  in `(ℕ, *, 1)` (`main.tex:365-367`).
- Non-naturality of `FormExpr.interp` on `⊤`, `∧`, `¬`, and non-membership of `⟦¬a · b⟧` in the
  singleton-generated Boolean subalgebra.
-/

public section

namespace Papers.arxiv_1610_02247

open CategoryTheory

universe u v

/-! ## Free Boolean Algebra Monad `FreeBoolAlg` and Impossibility of `Mon ∘ FreeBoolAlg` -/

/-- Propositional Boolean algebra expressions over a generator type `α`. -/
inductive BoolExpr (α : Type u) : Type u
  | var : α → BoolExpr α
  | top : BoolExpr α
  | bot : BoolExpr α
  | or : BoolExpr α → BoolExpr α → BoolExpr α
  | and : BoolExpr α → BoolExpr α → BoolExpr α
  | neg : BoolExpr α → BoolExpr α

namespace BoolExpr

/-- Semantic evaluation of a Boolean expression at a truth assignment `v : α → Bool`. -/
@[expose]
def eval {α : Type u} (v : α → Bool) : BoolExpr α → Bool
  | .var a => v a
  | .top => true
  | .bot => false
  | .or e₁ e₂ => e₁.eval v || e₂.eval v
  | .and e₁ e₂ => e₁.eval v && e₂.eval v
  | .neg e => !(e.eval v)

/-- Algebraic evaluation of a Boolean expression in any `BooleanAlgebra B`. -/
@[expose]
def evalBA {α : Type u} {B : Type v} [BooleanAlgebra B] (f : α → B) : BoolExpr α → B
  | .var a => f a
  | .top => ⊤
  | .bot => ⊥
  | .or e₁ e₂ => e₁.evalBA f ⊔ e₂.evalBA f
  | .and e₁ e₂ => e₁.evalBA f ⊓ e₂.evalBA f
  | .neg e => (e.evalBA f)ᶜ

/-- Finite set of variables occurring in a Boolean expression. -/
def vars {α : Type u} [DecidableEq α] : BoolExpr α → Finset α
  | .var a => {a}
  | .top => ∅
  | .bot => ∅
  | .or e₁ e₂ => e₁.vars ∪ e₂.vars
  | .and e₁ e₂ => e₁.vars ∪ e₂.vars
  | .neg e => e.vars

private lemma inf_finset_sup {ι : Type*} {B : Type v} [DistribLattice B] [OrderBot B]
    (b : B) (s : Finset ι) (g : ι → B) :
    b ⊓ s.sup g = s.sup (fun i => b ⊓ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, inf_bot_eq]
  | insert a s ha ih =>
    simp only [Finset.sup_insert, inf_sup_left, ih]

private def minterm {α : Type u} {B : Type v} [BooleanAlgebra B]
    (f : α → B) (s : Finset α) (t : ↥s → Bool) : B :=
  s.attach.inf (fun a => if t a then f a.1 else (f a.1)ᶜ)

private lemma sup_minterm_eq_top {α : Type u} {B : Type v} [BooleanAlgebra B] [DecidableEq α]
    (f : α → B) (s : Finset α) :
    (Finset.univ : Finset (↥s → Bool)).sup (minterm f s) = ⊤ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [eq_top_iff]
    have hmem : (fun x : ↥(∅ : Finset α) => False.elim (Finset.notMem_empty x.1 x.2)) ∈
        (Finset.univ : Finset (↥(∅ : Finset α) → Bool)) := Finset.mem_univ _
    have hle := Finset.le_sup (f := minterm f ∅) hmem
    simpa only [minterm, Finset.attach_empty, Finset.inf_empty] using hle
  | insert a s ha ih =>
    rw [eq_top_iff]
    have hsplit : (⊤ : B) = (f a ⊓ ⊤) ⊔ ((f a)ᶜ ⊓ ⊤) := by
      rw [inf_top_eq, inf_top_eq, sup_compl_eq_top]
    rw [hsplit, ← ih, inf_finset_sup, inf_finset_sup]
    refine sup_le (Finset.sup_le fun t _ => ?_) (Finset.sup_le fun t _ => ?_)
    · let t' : ↥(insert a s) → Bool := fun x =>
        if hx : x.1 = a then true else t ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩
      refine le_trans ?_ (Finset.le_sup (f := minterm f (insert a s)) (Finset.mem_univ t'))
      simp only [minterm, Finset.le_inf_iff]
      intro x _
      by_cases hxa : x.1 = a
      · simp only [t', hxa, ↓reduceDIte, ↓reduceIte, inf_le_left]
      · simp only [t', hxa, ↓reduceDIte]
        exact le_trans inf_le_right (Finset.inf_le (Finset.mem_attach s ⟨x.1, _⟩))
    · let t' : ↥(insert a s) → Bool := fun x =>
        if hx : x.1 = a then false else t ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩
      refine le_trans ?_ (Finset.le_sup (f := minterm f (insert a s)) (Finset.mem_univ t'))
      simp only [minterm, Finset.le_inf_iff]
      intro x _
      by_cases hxa : x.1 = a
      · simp only [t', hxa, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, inf_le_left]
      · simp only [t', hxa, ↓reduceDIte]
        exact le_trans inf_le_right (Finset.inf_le (Finset.mem_attach s ⟨x.1, _⟩))

private def extendAssign {α : Type u} [DecidableEq α] (s : Finset α) (t : ↥s → Bool) (a : α) :
    Bool :=
  if h : a ∈ s then t ⟨a, h⟩ else false

private lemma evalBA_inf_minterm {α : Type u} {B : Type v} [BooleanAlgebra B] [DecidableEq α]
    (f : α → B) (s : Finset α) (t : ↥s → Bool) (e : BoolExpr α) (hs : e.vars ⊆ s) :
    e.evalBA f ⊓ minterm f s t =
      if e.eval (extendAssign s t) then minterm f s t else ⊥ := by
  induction e with
  | var a =>
    have ha : a ∈ s := hs (Finset.mem_singleton_self a)
    have hle : minterm f s t ≤ if t ⟨a, ha⟩ then f a else (f a)ᶜ :=
      Finset.inf_le (f := fun x : ↥s => if t x then f x.1 else (f x.1)ᶜ)
        (Finset.mem_attach s ⟨a, ha⟩)
    simp only [evalBA, eval, extendAssign, ha, ↓reduceDIte]
    cases ht : t ⟨a, ha⟩ with
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      exact le_bot_iff.mp (le_trans (inf_le_inf_left (f a) hle) inf_compl_eq_bot.le)
    | true =>
      simp only [ht, ↓reduceIte] at hle ⊢
      exact inf_eq_right.mpr hle
  | top =>
    simp only [evalBA, eval, top_inf_eq, ↓reduceIte]
  | bot =>
    simp only [evalBA, eval, bot_inf_eq, Bool.false_eq_true, ↓reduceIte]
  | or e₁ e₂ ih₁ ih₂ =>
    have h1 := ih₁ (Finset.union_subset_left hs)
    have h2 := ih₂ (Finset.union_subset_right hs)
    simp only [evalBA, eval, inf_sup_right, h1, h2]
    by_cases hb1 : e₁.eval (extendAssign s t) = true <;>
      by_cases hb2 : e₂.eval (extendAssign s t) = true <;>
      simp [hb1, hb2]
  | and e₁ e₂ ih₁ ih₂ =>
    have h1 := ih₁ (Finset.union_subset_left hs)
    have h2 := ih₂ (Finset.union_subset_right hs)
    have hrew : (e₁.evalBA f ⊓ e₂.evalBA f) ⊓ minterm f s t =
        (e₁.evalBA f ⊓ minterm f s t) ⊓ (e₂.evalBA f ⊓ minterm f s t) := by
      calc
        (e₁.evalBA f ⊓ e₂.evalBA f) ⊓ minterm f s t
          = (e₁.evalBA f ⊓ e₂.evalBA f) ⊓ (minterm f s t ⊓ minterm f s t) := by rw [inf_idem]
        _ = e₁.evalBA f ⊓ ((e₂.evalBA f ⊓ minterm f s t) ⊓ minterm f s t) := by
          simp only [inf_assoc]
        _ = e₁.evalBA f ⊓ (minterm f s t ⊓ (e₂.evalBA f ⊓ minterm f s t)) := by
          rw [inf_comm (e₂.evalBA f ⊓ minterm f s t)]
        _ = (e₁.evalBA f ⊓ minterm f s t) ⊓ (e₂.evalBA f ⊓ minterm f s t) := by
          rw [← inf_assoc]
    simp only [evalBA, eval, hrew, h1, h2]
    by_cases hb1 : e₁.eval (extendAssign s t) = true <;>
      by_cases hb2 : e₂.eval (extendAssign s t) = true <;>
      simp [hb1, hb2]
  | neg e ih =>
    have h := ih hs
    simp only [evalBA, eval]
    by_cases he : e.eval (extendAssign s t) = true
    · simp only [he, ↓reduceIte] at h
      have hne : (!e.eval (extendAssign s t)) = true ↔ False := by
        simp only [he, Bool.not_true, Bool.false_eq_true]
      simp only [hne, ↓reduceIte]
      have hle : minterm f s t ≤ e.evalBA f := inf_eq_right.mp h
      exact le_bot_iff.mp (le_trans (inf_le_inf_left _ hle) compl_inf_eq_bot.le)
    · have hf : e.eval (extendAssign s t) = false := Bool.eq_false_iff.mpr he
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      simp only [hf, Bool.not_false, ↓reduceIte]
      have hcov : (e.evalBA f ⊓ minterm f s t) ⊔ ((e.evalBA f)ᶜ ⊓ minterm f s t) =
          minterm f s t := by
        rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
      rw [h, bot_sup_eq] at hcov
      exact hcov

/-- **Boolean Algebra Completeness Lemma**: semantically equivalent propositional expressions
evaluate to the same element in every `BooleanAlgebra B`. -/
theorem evalBA_eq_of_eval_eq {α : Type u} {B : Type v} [BooleanAlgebra B]
    {e₁ e₂ : BoolExpr α} (h : ∀ v : α → Bool, e₁.eval v = e₂.eval v) (f : α → B) :
    e₁.evalBA f = e₂.evalBA f := by
  classical
  let s : Finset α := e₁.vars ∪ e₂.vars
  have expand (e : BoolExpr α) (hs : e.vars ⊆ s) :
      e.evalBA f = (Finset.univ : Finset (↥s → Bool)).sup
        (fun t => if e.eval (extendAssign s t) then minterm f s t else ⊥) := by
    calc
      e.evalBA f = e.evalBA f ⊓ ⊤ := (inf_top_eq _).symm
      _ = e.evalBA f ⊓ (Finset.univ : Finset (↥s → Bool)).sup (minterm f s) := by
        rw [sup_minterm_eq_top]
      _ = (Finset.univ : Finset (↥s → Bool)).sup (fun t => e.evalBA f ⊓ minterm f s t) :=
        inf_finset_sup _ _ _
      _ = (Finset.univ : Finset (↥s → Bool)).sup
            (fun t => if e.eval (extendAssign s t) then minterm f s t else ⊥) := by
        congr 1; funext t; exact evalBA_inf_minterm f s t e hs
  rw [expand e₁ Finset.subset_union_left, expand e₂ Finset.subset_union_right]
  congr 1; funext t
  rw [h (extendAssign s t)]

end BoolExpr

/-- Semantic equivalence setoid on `BoolExpr α`. -/
@[expose]
def boolExprSetoid (α : Type u) : Setoid (BoolExpr α) where
  r e₁ e₂ := ∀ v : α → Bool, e₁.eval v = e₂.eval v
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h v => (h v).symm
      trans := fun h₁ h₂ v => (h₁ v).trans (h₂ v) }

/-- The free Boolean algebra on a type `α` (`main.tex:307`), constructed as the quotient of
propositional expressions modulo Boolean equivalence. -/
@[expose]
def FreeBoolAlg (α : Type u) : Type u :=
  Quotient (boolExprSetoid α)

namespace FreeBoolAlg

/-- Quotient constructor `BoolExpr α → FreeBoolAlg α`. -/
@[expose]
def mk {α : Type u} (e : BoolExpr α) : FreeBoolAlg α :=
  Quotient.mk (boolExprSetoid α) e

/-- Generator injection `η : α → FreeBoolAlg α`. -/
@[expose]
def of {α : Type u} (a : α) : FreeBoolAlg α :=
  mk (.var a)

/-- Semantic evaluation of an element of `FreeBoolAlg α` at a truth assignment `v : α → Bool`. -/
@[expose]
def eval {α : Type u} (v : α → Bool) : FreeBoolAlg α → Bool :=
  Quotient.lift (BoolExpr.eval v) (fun _ _ h => h v)

/-- Two elements of `FreeBoolAlg α` are equal iff they agree under all `Bool`-valued valuations. -/
@[ext]
theorem ext {α : Type u} {x y : FreeBoolAlg α} (h : ∀ v : α → Bool, x.eval v = y.eval v) :
    x = y := by
  induction x using Quotient.inductionOn with | _ e₁ =>
  induction y using Quotient.inductionOn with | _ e₂ =>
  exact Quotient.sound h

/-- Semantic evaluation at `v` of a generator `of a` is `v a`. -/
@[simp]
lemma eval_of {α : Type u} (v : α → Bool) (a : α) : (of a).eval v = v a := rfl

instance instBooleanAlgebra (α : Type u) : BooleanAlgebra (FreeBoolAlg α) where
  sup := Quotient.lift₂ (fun e₁ e₂ : BoolExpr α => mk (.or e₁ e₂)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound fun v => by simp only [BoolExpr.eval, h₁ v, h₂ v])
  inf := Quotient.lift₂ (fun e₁ e₂ : BoolExpr α => mk (.and e₁ e₂)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound fun v => by simp only [BoolExpr.eval, h₁ v, h₂ v])
  top := mk .top
  bot := mk .bot
  compl := Quotient.lift (fun e : BoolExpr α => mk (.neg e)) (fun _ _ h =>
    Quotient.sound fun v => by simp only [BoolExpr.eval, h v])
  sdiff := Quotient.lift₂ (fun e₁ e₂ : BoolExpr α => mk (.and e₁ (.neg e₂)))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound fun v => by simp only [BoolExpr.eval, h₁ v, h₂ v])
  himp := Quotient.lift₂ (fun e₁ e₂ : BoolExpr α => mk (.or (.neg e₁) e₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound fun v => by simp only [BoolExpr.eval, h₁ v, h₂ v])
  le x y := ∀ v : α → Bool, x.eval v = true → y.eval v = true
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ v hv := h₂ v (h₁ v hv)
  le_antisymm x y h₁ h₂ := ext fun v => by
    cases hx : x.eval v <;> cases hy : y.eval v
    · rfl
    · exact absurd (h₂ v hy) (by simp only [hx, Bool.false_eq_true, not_false_eq_true])
    · exact absurd (h₁ v hx) (by simp only [hy, Bool.false_eq_true, not_false_eq_true])
    · rfl
  le_sup_left x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    intro v hv
    change e₁.eval v = true at hv
    change (e₁.eval v || e₂.eval v) = true
    rw [hv]; rfl
  le_sup_right x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    intro v hv
    change e₂.eval v = true at hv
    change (e₁.eval v || e₂.eval v) = true
    rw [hv, Bool.or_true]
  sup_le x y z hx hy := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    intro v hv
    change (e₁.eval v || e₂.eval v) = true at hv
    rcases Bool.or_eq_true_iff.mp hv with h1 | h2
    · exact hx v h1
    · exact hy v h2
  inf_le_left x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    intro v hv
    change (e₁.eval v && e₂.eval v) = true at hv
    exact (Bool.and_eq_true_iff.mp hv).1
  inf_le_right x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    intro v hv
    change (e₁.eval v && e₂.eval v) = true at hv
    exact (Bool.and_eq_true_iff.mp hv).2
  le_inf x y z hy hz := by
    induction y using Quotient.inductionOn with | _ e₁ =>
    induction z using Quotient.inductionOn with | _ e₂ =>
    intro v hv
    change (e₁.eval v && e₂.eval v) = true
    exact Bool.and_eq_true_iff.mpr ⟨hy v hv, hz v hv⟩
  le_sup_inf x y z := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    induction z using Quotient.inductionOn with | _ e₃ =>
    intro v hv
    change ((e₁.eval v || e₂.eval v) && (e₁.eval v || e₃.eval v)) = true at hv
    change (e₁.eval v || (e₂.eval v && e₃.eval v)) = true
    cases h1 : e₁.eval v <;> cases h2 : e₂.eval v <;> cases h3 : e₃.eval v <;>
      simp_all
  le_top _ _ _ := rfl
  bot_le _ _ hv := Bool.noConfusion hv
  inf_compl_le_bot x := by
    induction x using Quotient.inductionOn with | _ e =>
    intro v hv
    change (e.eval v && !(e.eval v)) = true at hv
    cases h : e.eval v <;> simp_all
  top_le_sup_compl x := by
    induction x using Quotient.inductionOn with | _ e =>
    intro v _
    change (e.eval v || !(e.eval v)) = true
    cases h : e.eval v <;> simp_all
  sdiff_eq x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    rfl
  himp_eq x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ =>
    exact ext fun v => by
      change (!(e₁.eval v) || e₂.eval v) = (e₂.eval v || !(e₁.eval v))
      exact Bool.or_comm _ _

/-- Universal lift of a map `f : α → B` into any `BooleanAlgebra B` as a `BoundedLatticeHom`. -/
@[expose]
def liftHom {α : Type u} {B : Type v} [BooleanAlgebra B] (f : α → B) :
    BoundedLatticeHom (FreeBoolAlg α) B where
  toFun := Quotient.lift (BoolExpr.evalBA f) (fun _ _ h => BoolExpr.evalBA_eq_of_eval_eq h f)
  map_sup' x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ => rfl
  map_inf' x y := by
    induction x using Quotient.inductionOn with | _ e₁ =>
    induction y using Quotient.inductionOn with | _ e₂ => rfl
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of `liftHom f` on a generator `of a` is `f a`. -/
@[simp]
lemma liftHom_of {α : Type u} {B : Type v} [BooleanAlgebra B] (f : α → B) (a : α) :
    liftHom f (of a) = f a := rfl

private lemma liftHom_eq_of_eq_on_of {α : Type u} {B : Type v} [BooleanAlgebra B]
    (g : BoundedLatticeHom (FreeBoolAlg α) B) (e : BoolExpr α) :
    liftHom (fun a => g (of a)) (mk e) = g (mk e) := by
  induction e with
  | var a => rfl
  | top => exact (map_top g).symm
  | bot => exact (map_bot g).symm
  | or e₁ e₂ ih₁ ih₂ =>
    change liftHom (fun a => g (of a)) (mk e₁ ⊔ mk e₂) = g (mk e₁ ⊔ mk e₂)
    rw [map_sup, map_sup, ih₁, ih₂]
  | and e₁ e₂ ih₁ ih₂ =>
    change liftHom (fun a => g (of a)) (mk e₁ ⊓ mk e₂) = g (mk e₁ ⊓ mk e₂)
    rw [map_inf, map_inf, ih₁, ih₂]
  | neg e ih =>
    change liftHom (fun a => g (of a)) (mk e)ᶜ = g (mk e)ᶜ
    rw [map_compl, map_compl, ih]

/-- Universal property of `FreeBoolAlg α`: `BoundedLatticeHom (FreeBoolAlg α) B ≃ (α → B)`. -/
@[expose]
def liftEquiv {α : Type u} {B : Type v} [BooleanAlgebra B] :
    BoundedLatticeHom (FreeBoolAlg α) B ≃ (α → B) where
  toFun g a := g (of a)
  invFun f := liftHom f
  left_inv g := by
    ext x
    induction x using Quotient.inductionOn with | _ e =>
    exact liftHom_eq_of_eq_on_of g e
  right_inv _ := rfl

/-- Functorial action `FreeBoolAlg.map f : BoundedLatticeHom (FreeBoolAlg α) (FreeBoolAlg β)`. -/
@[expose]
def map {α β : Type u} (f : α → β) : BoundedLatticeHom (FreeBoolAlg α) (FreeBoolAlg β) :=
  liftHom (fun a => of (f a))

/-- `eval v` is a `BoundedLatticeHom` into `Bool`, coinciding with `liftHom v`. -/
lemma eval_eq_liftHom {α : Type u} (v : α → Bool) (x : FreeBoolAlg α) :
    x.eval v = liftHom v x := by
  induction x using Quotient.inductionOn with | _ e =>
  induction e with
  | var a => rfl
  | top => rfl
  | bot => rfl
  | or e₁ e₂ ih₁ ih₂ => exact congrArg₂ (· || ·) ih₁ ih₂
  | and e₁ e₂ ih₁ ih₂ => exact congrArg₂ (· && ·) ih₁ ih₂
  | neg e ih => exact congrArg (!·) ih

/-- `eval` pulls back along `FreeBoolAlg.map`. -/
lemma eval_map {α β : Type u} (f : α → β) (v : β → Bool) (x : FreeBoolAlg α) :
    (map f x).eval v = x.eval (v ∘ f) := by
  rw [eval_eq_liftHom, eval_eq_liftHom]
  have hcomp : (liftHom v).comp (map f) = liftHom (v ∘ f) := by
    apply liftEquiv.injective
    funext a
    rfl
  exact DFunLike.congr_fun hcomp x

/-- The free functor `Type u ⥤ BoolAlg.{u}` sending `α` to `FreeBoolAlg α` (`main.tex:307`). -/
def free : Type u ⥤ BoolAlg.{u} where
  obj α := BoolAlg.of (FreeBoolAlg α)
  map f := BoolAlg.ofHom (map f)
  map_id α := by
    apply BoolAlg.hom_ext
    apply liftEquiv.injective
    funext a; rfl
  map_comp f g := by
    apply BoolAlg.hom_ext
    apply liftEquiv.injective
    funext a; rfl

/-- Free-forgetful adjunction `FreeBoolAlg.free ⊣ forget BoolAlg.{u}` (`main.tex:307`). -/
def adj : free.{u} ⊣ forget BoolAlg.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun α B =>
        (ConcreteCategory.homEquiv (C := BoolAlg)).trans
          (liftEquiv.trans (TypeCat.homEquiv (X := α) (Y := (forget BoolAlg).obj B)).symm)
      homEquiv_naturality_left_symm := fun {α β B} f g => by
        apply BoolAlg.hom_ext
        apply liftEquiv.injective
        funext a; rfl
      homEquiv_naturality_right := fun {α B B'} f g => by
        apply ConcreteCategory.hom_ext
        intro a; rfl }

end FreeBoolAlg

/-- The free Boolean algebra monad `BoolAlg : Type u ⥤ Type u` (`main.tex:307`). -/
@[expose]
def freeBoolAlgMonad : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj := fun X => FreeBoolAlg X
      map := fun f => TypeCat.ofHom (FreeBoolAlg.map f)
      map_id := fun X => by
        apply ConcreteCategory.hom_ext
        intro x
        exact DFunLike.congr_fun
          (FreeBoolAlg.liftEquiv.injective (by funext a; rfl) :
            FreeBoolAlg.map (id : X → X) = BoundedLatticeHom.id _) x
      map_comp := fun f g => by
        apply ConcreteCategory.hom_ext
        intro x
        exact DFunLike.congr_fun
          (FreeBoolAlg.liftEquiv.injective (by funext a; rfl) :
            FreeBoolAlg.map (g ∘ f) = (FreeBoolAlg.map g).comp (FreeBoolAlg.map f)) x }
  η :=
    { app := fun X => TypeCat.ofHom (FreeBoolAlg.of : X → FreeBoolAlg X)
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x; rfl }
  μ :=
    { app := fun X => TypeCat.ofHom (FreeBoolAlg.liftHom (id : FreeBoolAlg X → FreeBoolAlg X))
      naturality := fun X Y f => by
        apply ConcreteCategory.hom_ext
        intro x
        exact DFunLike.congr_fun
          (FreeBoolAlg.liftEquiv.injective (by funext a; rfl) :
            (FreeBoolAlg.liftHom id).comp (FreeBoolAlg.map (FreeBoolAlg.map f)) =
              (FreeBoolAlg.map f).comp (FreeBoolAlg.liftHom id)) x }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun
      (FreeBoolAlg.liftEquiv.injective (by funext a; rfl) :
        (FreeBoolAlg.liftHom id).comp (FreeBoolAlg.map (FreeBoolAlg.liftHom id)) =
          (FreeBoolAlg.liftHom id).comp (FreeBoolAlg.liftHom id)) x
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro x; rfl
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro (x : FreeBoolAlg X)
    exact DFunLike.congr_fun
      (FreeBoolAlg.liftEquiv.injective (by funext a; rfl) :
        (FreeBoolAlg.liftHom id).comp (FreeBoolAlg.map FreeBoolAlg.of) =
          BoundedLatticeHom.id _) x

private lemma freeMonoid_eq_of_toList_eq {X : Type u} {u v : FreeMonoid X}
    (h : u.toList = v.toList) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

/-- **Impossibility Theorem (`main.tex:338-360`)**: There is NO Beck distributive law
`δ : Mon ∘ FreeBoolAlg ⇒ FreeBoolAlg ∘ Mon` satisfying both:
1. Distributivity of `·` over `∨` (`(a ∨ b) · c = (a · c) ∨ (b · c)`, `main.tex:338-343`), and
2. Annihilation `⊤ · ⊥ = ⊥` (implied by `⟦⊥⟧ = ∅` and `⟦A · B⟧ = Mon(·)(⟦A⟧ × ⟦B⟧)`,
   `main.tex:354,358`). -/
theorem no_distributive_law_mon_freeBoolAlg :
    ∀ (δ : BeckDistributiveLaw freeBoolAlgMonad.{u} monMonad.{u}),
      let d (X : Type u) (w : FreeMonoid (FreeBoolAlg X)) : FreeBoolAlg (FreeMonoid X) :=
        δ.app.app X w
      (∀ (a b c : FreeBoolAlg (ULift.{u} Bool)),
        d (ULift.{u} Bool) (FreeMonoid.of (a ⊔ b) * FreeMonoid.of c) =
          d (ULift.{u} Bool) (FreeMonoid.of a * FreeMonoid.of c) ⊔
          d (ULift.{u} Bool) (FreeMonoid.of b * FreeMonoid.of c)) →
      d PEmpty.{u + 1} (FreeMonoid.of (⊤ : FreeBoolAlg PEmpty.{u + 1}) *
          FreeMonoid.of (⊥ : FreeBoolAlg PEmpty.{u + 1})) ≠ ⊥ := by
  classical
  intro δ d hdist htop_bot
  let ι : PUnit.{u + 1} → ULift.{u} Bool := fun _ => ULift.up true
  let w₀ : FreeMonoid (FreeBoolAlg PUnit.{u + 1}) :=
    FreeMonoid.of (⊤ : FreeBoolAlg PUnit.{u + 1}) *
      FreeMonoid.of (FreeBoolAlg.of PUnit.unit)
  let Ty : FreeBoolAlg (FreeMonoid PUnit.{u + 1}) := d PUnit.{u + 1} w₀
  have hTy_top : Ty = ⊤ := by
    apply FreeBoolAlg.ext
    intro v
    change Ty.eval v = true
    have hnat := congrArg (fun φ : FreeMonoid (FreeBoolAlg PUnit.{u + 1}) ⟶
        FreeBoolAlg (FreeMonoid (ULift.{u} Bool)) => φ w₀)
      (δ.naturality (TypeCat.ofHom ι))
    change d (ULift.{u} Bool) (FreeMonoid.map (FreeBoolAlg.map ι) w₀) =
      FreeBoolAlg.map (FreeMonoid.map ι) Ty at hnat
    have hmap_w0 : FreeMonoid.map (FreeBoolAlg.map ι) w₀ =
        FreeMonoid.of (⊤ : FreeBoolAlg (ULift.{u} Bool)) *
          FreeMonoid.of (FreeBoolAlg.of (ULift.up true)) := by
      simp only [w₀, map_mul, FreeMonoid.map_of, map_top]
      rfl
    rw [hmap_w0] at hnat
    have htop_eq : (⊤ : FreeBoolAlg (ULift.{u} Bool)) =
        FreeBoolAlg.of (ULift.up false) ⊔ (FreeBoolAlg.of (ULift.up false))ᶜ :=
      sup_compl_eq_top.symm
    have hsplit : FreeBoolAlg.map (FreeMonoid.map ι) Ty =
        d (ULift.{u} Bool)
          (FreeMonoid.of (FreeBoolAlg.of (ULift.up false)) *
            FreeMonoid.of (FreeBoolAlg.of (ULift.up true))) ⊔
        d (ULift.{u} Bool)
          (FreeMonoid.of (FreeBoolAlg.of (ULift.up false))ᶜ *
            FreeMonoid.of (FreeBoolAlg.of (ULift.up true))) := by
      rw [← hnat, htop_eq, hdist]
    have hunit := congrArg (fun φ : FreeMonoid (ULift.{u} Bool) ⟶
        FreeBoolAlg (FreeMonoid (ULift.{u} Bool)) =>
          φ (FreeMonoid.of (ULift.up false) * FreeMonoid.of (ULift.up true)))
      (δ.unit_left (ULift.{u} Bool))
    change d (ULift.{u} Bool)
        (FreeMonoid.map FreeBoolAlg.of
          (FreeMonoid.of (ULift.up false) * FreeMonoid.of (ULift.up true))) =
      FreeBoolAlg.of (FreeMonoid.of (ULift.up false) * FreeMonoid.of (ULift.up true)) at hunit
    simp only [map_mul, FreeMonoid.map_of] at hunit
    rw [hunit] at hsplit
    have hle :
        FreeBoolAlg.of (FreeMonoid.of (ULift.up false) * FreeMonoid.of (ULift.up true)) ≤
          FreeBoolAlg.map (FreeMonoid.map ι) Ty := by
      rw [hsplit]; exact le_sup_left
    let v' : FreeMonoid (ULift.{u} Bool) → Bool := fun w =>
      if h : ∃ u : FreeMonoid PUnit.{u + 1}, FreeMonoid.map ι u = w then
        v h.choose
      else true
    have hv'_pull : ∀ u : FreeMonoid PUnit.{u + 1}, v' (FreeMonoid.map ι u) = v u := fun u => by
      have hex : ∃ u' : FreeMonoid PUnit.{u + 1}, FreeMonoid.map ι u' = FreeMonoid.map ι u :=
        ⟨u, rfl⟩
      simp only [v', hex, ↓reduceDIte]
      have hinj : Function.Injective (FreeMonoid.map ι) := by
        intro a b hab
        have hlen := congrArg FreeMonoid.toList hab
        have hli : a.toList.length = b.toList.length := by
          have := congrArg List.length hlen
          simpa only [FreeMonoid.toList_map, List.length_map] using this
        have hlist_eq : a.toList = b.toList :=
          List.ext_getElem hli (fun _ _ _ => Subsingleton.elim _ _)
        exact freeMonoid_eq_of_toList_eq hlist_eq
      rw [hinj hex.choose_spec]
    have hnot_range : ¬ ∃ u : FreeMonoid PUnit.{u + 1},
        FreeMonoid.map ι u =
          FreeMonoid.of (ULift.up false) * FreeMonoid.of (ULift.up true) := by
      rintro ⟨u, hu⟩
      have hlist := congrArg FreeMonoid.toList hu
      simp only [FreeMonoid.toList_map, FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlist
      cases hu_list : u.toList with
      | nil => simp only [hu_list, List.map_nil, List.cons_append, List.nil_append,
          reduceCtorEq] at hlist
      | cons a rest =>
        simp only [hu_list, List.map_cons, List.cons_append, List.nil_append,
          List.cons.injEq] at hlist
        have hne : ULift.up.{u} true ≠ ULift.up.{u} false := fun h => by
          cases h
        exact hne hlist.1
    have hv'_ft :
        v' (FreeMonoid.of (ULift.up false) * FreeMonoid.of (ULift.up true)) = true := by
      simp only [v', hnot_range, ↓reduceDIte]
    have htrue : (FreeBoolAlg.map (FreeMonoid.map ι) Ty).eval v' = true :=
      hle v' hv'_ft
    rw [FreeBoolAlg.eval_map] at htrue
    have heq : v' ∘ FreeMonoid.map ι = v := funext hv'_pull
    rw [heq] at htrue
    exact htrue
  let g : PUnit.{u + 1} → FreeBoolAlg PEmpty.{u + 1} := fun _ => ⊥
  have hnat_g := congrArg (fun φ : FreeMonoid (FreeBoolAlg PUnit.{u + 1}) ⟶
      FreeBoolAlg (FreeMonoid (FreeBoolAlg PEmpty.{u + 1})) => φ w₀)
    (δ.naturality (TypeCat.ofHom g))
  change d (FreeBoolAlg PEmpty.{u + 1}) (FreeMonoid.map (FreeBoolAlg.map g) w₀) =
    FreeBoolAlg.map (FreeMonoid.map g) Ty at hnat_g
  rw [hTy_top, map_top] at hnat_g
  have hmul := congrArg (fun φ : FreeMonoid (FreeBoolAlg (FreeBoolAlg PEmpty.{u + 1})) ⟶
      FreeBoolAlg (FreeMonoid PEmpty.{u + 1}) =>
        φ (FreeMonoid.map (FreeBoolAlg.map g) w₀))
    (δ.mul_left PEmpty.{u + 1})
  change d PEmpty.{u + 1}
      (FreeMonoid.map (FreeBoolAlg.liftHom id) (FreeMonoid.map (FreeBoolAlg.map g) w₀)) =
    FreeBoolAlg.liftHom id
      (FreeBoolAlg.map (d PEmpty.{u + 1})
        (d (FreeBoolAlg PEmpty.{u + 1}) (FreeMonoid.map (FreeBoolAlg.map g) w₀))) at hmul
  rw [hnat_g, map_top, map_top] at hmul
  have harg : FreeMonoid.map (FreeBoolAlg.liftHom id) (FreeMonoid.map (FreeBoolAlg.map g) w₀) =
      FreeMonoid.of (⊤ : FreeBoolAlg PEmpty.{u + 1}) *
        FreeMonoid.of (⊥ : FreeBoolAlg PEmpty.{u + 1}) := by
    simp only [w₀, map_mul, FreeMonoid.map_of, map_top]
    rfl
  rw [harg, htop_bot] at hmul
  have h01 : (⊥ : FreeBoolAlg (FreeMonoid PEmpty.{u + 1})).eval (fun _ => false) =
      (⊤ : FreeBoolAlg (FreeMonoid PEmpty.{u + 1})).eval (fun _ => false) :=
    congrArg (fun b : FreeBoolAlg (FreeMonoid PEmpty.{u + 1}) => b.eval (fun _ => false)) hmul
  exact Bool.noConfusion h01

/-! ## Full Formula Algebra `FormExpr X = Th(Mon) + Th(BoolAlg)`, Interpretation, and Primality -/

/-- Formula expressions for `Th(Form) = Th(Mon) + Th(BoolAlg)` over a generator set `X`
(`main.tex:309-360`). -/
inductive FormExpr (X : Type u) : Type u
  | var : X → FormExpr X
  | top : FormExpr X
  | bot : FormExpr X
  | or : FormExpr X → FormExpr X → FormExpr X
  | and : FormExpr X → FormExpr X → FormExpr X
  | neg : FormExpr X → FormExpr X
  | one : FormExpr X
  | mul : FormExpr X → FormExpr X → FormExpr X

namespace FormExpr

/-- Pointwise interpretation `⟦-⟧_M : FormExpr X → Set M` in any monoid `M` given a generator
assignment `ι : X → M` (`main.tex:353-360`). -/
def interpInMonoid {X : Type u} {M : Type v} [Monoid M] (ι : X → M) : FormExpr X → Set M
  | .var x => {ι x}
  | .top => Set.univ
  | .bot => ∅
  | .or a b => a.interpInMonoid ι ∪ b.interpInMonoid ι
  | .and a b => a.interpInMonoid ι ∩ b.interpInMonoid ι
  | .neg a => (a.interpInMonoid ι)ᶜ
  | .one => {1}
  | .mul a b => { w | ∃ u ∈ a.interpInMonoid ι, ∃ v ∈ b.interpInMonoid ι, u * v = w }

/-- Pointwise interpretation `⟦-⟧_X : FormExpr X → Set (FreeMonoid X)` (`main.tex:353-360`). -/
def interp {X : Type u} : FormExpr X → Set (FreeMonoid X) :=
  interpInMonoid FreeMonoid.of

/-- Functorial action on `FormExpr X`. -/
def map {X Y : Type u} (f : X → Y) : FormExpr X → FormExpr Y
  | .var x => .var (f x)
  | .top => .top
  | .bot => .bot
  | .or a b => .or (a.map f) (b.map f)
  | .and a b => .and (a.map f) (b.map f)
  | .neg a => .neg (a.map f)
  | .one => .one
  | .mul a b => .mul (a.map f) (b.map f)

/-- **Worked Example (`main.tex:338-343`)**: For `a, b, c, d ∈ X`, the formula
`((a ∨ (b · d)) · (c ∨ d))` interprets to `{ac, ad, bdc, bdd}`. -/
theorem interp_worked_example {X : Type u} (a b c d : X) :
    (FormExpr.mul
      (FormExpr.or (FormExpr.var a) (FormExpr.mul (FormExpr.var b) (FormExpr.var d)))
      (FormExpr.or (FormExpr.var c) (FormExpr.var d))).interp =
    { FreeMonoid.of a * FreeMonoid.of c,
      FreeMonoid.of a * FreeMonoid.of d,
      FreeMonoid.of b * FreeMonoid.of d * FreeMonoid.of c,
      FreeMonoid.of b * FreeMonoid.of d * FreeMonoid.of d } := by
  ext w
  simp only [interp, interpInMonoid, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rcases hu with rfl | ⟨u₁, rfl, u₂, rfl, rfl⟩ <;> rcases hv with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨FreeMonoid.of a, Or.inl rfl, FreeMonoid.of c, Or.inl rfl, rfl⟩
    · exact ⟨FreeMonoid.of a, Or.inl rfl, FreeMonoid.of d, Or.inr rfl, rfl⟩
    · exact ⟨FreeMonoid.of b * FreeMonoid.of d,
        Or.inr ⟨FreeMonoid.of b, rfl, FreeMonoid.of d, rfl, rfl⟩,
        FreeMonoid.of c, Or.inl rfl, rfl⟩
    · exact ⟨FreeMonoid.of b * FreeMonoid.of d,
        Or.inr ⟨FreeMonoid.of b, rfl, FreeMonoid.of d, rfl, rfl⟩,
        FreeMonoid.of d, Or.inr rfl, rfl⟩

/-- The one-line primality formula `prime = ¬e ∧ ¬(¬e · ¬e)` (`main.tex:366`). -/
def primeFormula {X : Type u} : FormExpr X :=
  .and (.neg .one) (.neg (.mul (.neg .one) (.neg .one)))

/-- **Primality in the Free Monoid (`main.tex:367`)**: `⟦prime⟧_X = X` (the set of length-1
generator words `Set.range FreeMonoid.of`). -/
theorem interp_prime_freeMonoid (X : Type u) :
    (primeFormula : FormExpr X).interp = Set.range FreeMonoid.of := by
  ext w
  simp only [primeFormula, interp, interpInMonoid, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hne1, hnofac⟩
    cases hw : w.toList with
    | nil =>
      exact absurd (freeMonoid_eq_of_toList_eq hw) hne1
    | cons x rest =>
      cases rest with
      | nil =>
        exact ⟨x, freeMonoid_eq_of_toList_eq hw.symm⟩
      | cons y rest' =>
        exfalso
        apply hnofac
        refine ⟨FreeMonoid.of x, ?_, FreeMonoid.ofList (y :: rest'), ?_, ?_⟩
        · intro h1; have := congrArg FreeMonoid.toList h1; simp at this
        · intro h1; have := congrArg FreeMonoid.toList h1; simp at this
        · apply freeMonoid_eq_of_toList_eq
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, hw]
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h1; have := congrArg FreeMonoid.toList h1; simp at this
    · rintro ⟨u, hu, v, hv, huv⟩
      have hlen := congrArg (List.length ∘ FreeMonoid.toList) huv
      simp only [Function.comp_apply, FreeMonoid.toList_mul, List.length_append,
        FreeMonoid.toList_of, List.length_singleton] at hlen
      have hu_pos : 0 < u.toList.length := by
        cases h : u.toList with
        | nil => exact absurd (freeMonoid_eq_of_toList_eq h) hu
        | cons _ _ => simp
      have hv_pos : 0 < v.toList.length := by
        cases h : v.toList with
        | nil => exact absurd (freeMonoid_eq_of_toList_eq h) hv
        | cons _ _ => simp
      omega

/-- **Primality in `(ℕ, *, 1)` (`main.tex:367`)**: in the multiplicative monoid of natural numbers,
`⟦prime⟧_ℕ = { n : ℕ | Nat.Prime n }`. -/
theorem interp_prime_nat :
    (primeFormula : FormExpr ℕ).interpInMonoid id = { n : ℕ | Nat.Prime n } := by
  ext n
  simp only [primeFormula, interpInMonoid, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne1, hnofac⟩
    have hne0 : n ≠ 0 := by
      intro h0
      subst h0
      exact hnofac ⟨0, by decide, 0, by decide, rfl⟩
    rw [Nat.prime_def]
    refine ⟨by omega, fun m hm => ?_⟩
    rcases hm with ⟨k, rfl⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hm1, hmn⟩
    have hk1 : k ≠ 1 := by
      intro hk; subst hk; exact hmn (mul_one m).symm
    exact hnofac ⟨m, hm1, k, hk1, rfl⟩
  · intro hp
    refine ⟨hp.ne_one, ?_⟩
    rintro ⟨u, hu, v, hv, huv⟩
    rcases hp.eq_one_or_self_of_dvd u ⟨v, huv.symm⟩ with rfl | rfl
    · exact hu rfl
    · have : v = 1 := mul_right_cancel₀ hp.ne_zero (by rw [mul_comm, huv, one_mul])
      exact hv this

/-! ## Obstructions to Naturality and Singleton-Subalgebra Membership (`main.tex:345-360`) -/

/-- **Naturality Counterexample (`⊤`)**: `⟦-⟧_X : FormExpr X → Set (FreeMonoid X)` is NOT natural
in `X` under covariant `Set.image (FreeMonoid.map f)` on `⊤` (`Fin 1 → Fin 2`). -/
theorem interp_not_natural_top :
    let f : Fin 1 → Fin 2 := fun _ => 0
    ((FormExpr.top : FormExpr (Fin 1)).map f).interp ≠
      FreeMonoid.map f '' (FormExpr.top : FormExpr (Fin 1)).interp := by
  intro f h
  have hmem : FreeMonoid.of (1 : Fin 2) ∈
      ((FormExpr.top : FormExpr (Fin 1)).map f).interp := Set.mem_univ _
  rw [h] at hmem
  rcases hmem with ⟨w, _, hw⟩
  have hlist := congrArg FreeMonoid.toList hw
  simp only [FreeMonoid.toList_map, FreeMonoid.toList_of] at hlist
  cases hw' : w.toList with
  | nil => simp [hw'] at hlist
  | cons a rest =>
    simp only [hw', List.map_cons, List.cons.injEq] at hlist
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 hlist.1

/-- **Naturality Counterexample (`∧`)**: `⟦-⟧_X` is NOT natural in `X` under covariant
`Set.image (FreeMonoid.map f)` on `x₀ ∧ x₁` (`Fin 2 → Fin 1`). -/
theorem interp_not_natural_and :
    let f : Fin 2 → Fin 1 := fun _ => 0
    let φ : FormExpr (Fin 2) := .and (.var 0) (.var 1)
    (φ.map f).interp ≠ FreeMonoid.map f '' φ.interp := by
  intro f φ h
  have hmem : FreeMonoid.of (0 : Fin 1) ∈ (φ.map f).interp := ⟨rfl, rfl⟩
  rw [h] at hmem
  rcases hmem with ⟨w, ⟨h0, h1⟩, _⟩
  have heq : FreeMonoid.of (0 : Fin 2) = FreeMonoid.of (1 : Fin 2) := h0.symm.trans h1
  have h01 : (0 : Fin 2) = 1 := FreeMonoid.of_injective heq
  exact absurd h01 (by decide)

/-- **Naturality Counterexample (`¬`)**: `⟦-⟧_X` is NOT natural in `X` under covariant
`Set.image (FreeMonoid.map f)` on `¬e` (`Fin 1 → Fin 2`). -/
theorem interp_not_natural_neg :
    let f : Fin 1 → Fin 2 := fun _ => 0
    let φ : FormExpr (Fin 1) := .neg .one
    (φ.map f).interp ≠ FreeMonoid.map f '' φ.interp := by
  intro f φ h
  have hmem : FreeMonoid.of (1 : Fin 2) ∈ (φ.map f).interp := by
    intro h1
    have := congrArg FreeMonoid.toList h1
    simp at this
  rw [h] at hmem
  rcases hmem with ⟨w, _, hw⟩
  have hlist := congrArg FreeMonoid.toList hw
  simp only [FreeMonoid.toList_map, FreeMonoid.toList_of] at hlist
  cases hw' : w.toList with
  | nil => simp [hw'] at hlist
  | cons a rest =>
    simp only [hw', List.map_cons, List.cons.injEq] at hlist
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 hlist.1

private lemma freeMonoid_toList_of_pow {α : Type u} (x : α) (n : ℕ) :
    (FreeMonoid.of x ^ n).toList = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.singleton_append,
      List.replicate_succ]

/-- **Singleton-Subalgebra Obstruction (`main.tex:345-360`)**: On `X = Fin 2`, the subset
`⟦¬0 · 1⟧ = { w * 1 | w ≠ 0 }` is both infinite and coinfinite in `FreeMonoid (Fin 2)`, hence
cannot lie in the Boolean subalgebra of `Set (FreeMonoid (Fin 2))` generated by singletons
(every element of which is finite or cofinite). -/
theorem interp_neg_mul_infinite_and_coinfinite :
    let S : Set (FreeMonoid (Fin 2)) :=
      (FormExpr.mul (.neg (.var 0)) (.var 1)).interp
    S.Infinite ∧ Sᶜ.Infinite := by
  intro S
  constructor
  · apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ =>
      FreeMonoid.of (1 : Fin 2) ^ (n + 1))
    · intro n m hnm
      have hlen := congrArg (List.length ∘ FreeMonoid.toList) hnm
      simp only [Function.comp_apply, freeMonoid_toList_of_pow, List.length_replicate] at hlen
      omega
    · intro n
      refine ⟨FreeMonoid.of (1 : Fin 2) ^ n, ?_, FreeMonoid.of (1 : Fin 2), rfl,
        (pow_succ _ _).symm⟩
      intro h0
      cases n with
      | zero =>
        have := congrArg FreeMonoid.toList h0
        simp at this
      | succ k =>
        have hlist := congrArg FreeMonoid.toList h0
        rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_of,
          List.singleton_append] at hlist
        have h10 : (1 : Fin 2) = 0 := (List.cons.inj hlist).1
        exact absurd h10 (by decide)
  · apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ =>
      FreeMonoid.of (0 : Fin 2) ^ (n + 1))
    · intro n m hnm
      have hlen := congrArg (List.length ∘ FreeMonoid.toList) hnm
      simp only [Function.comp_apply, freeMonoid_toList_of_pow, List.length_replicate] at hlen
      omega
    · intro n hmem
      rcases hmem with ⟨u, _, v, hv, huv⟩
      change v ∈ ({FreeMonoid.of (1 : Fin 2)} : Set (FreeMonoid (Fin 2))) at hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      have hlast : (u * FreeMonoid.of (1 : Fin 2)).toList.getLast? = some (1 : Fin 2) := by
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      rw [huv] at hlast
      have hlast0 : (FreeMonoid.of (0 : Fin 2) ^ (n + 1)).toList.getLast? = some (0 : Fin 2) := by
        rw [pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      rw [hlast0] at hlast
      exact absurd (Option.some.inj hlast) (by decide)

private lemma evalBA_singleton_finite_or_cofinite {α : Type u} (e : BoolExpr α) :
    let S : Set α := e.evalBA (fun x : α => ({x} : Set α))
    S.Finite ∨ Sᶜ.Finite := by
  let f : α → Set α := fun x => {x}
  induction e with
  | var a => exact Or.inl (Set.finite_singleton a)
  | top =>
    exact Or.inr (by
      change (Set.univ : Set α)ᶜ.Finite
      rw [Set.compl_univ]
      exact Set.finite_empty)
  | bot => exact Or.inl Set.finite_empty
  | or e₁ e₂ ih₁ ih₂ =>
    change (e₁.evalBA f ∪ e₂.evalBA f).Finite ∨ (e₁.evalBA f ∪ e₂.evalBA f)ᶜ.Finite
    rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2
    · exact Or.inl (h1.union h2)
    · exact Or.inr (by rw [Set.compl_union]; exact h2.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_union]; exact h1.subset Set.inter_subset_left)
    · exact Or.inr (by rw [Set.compl_union]; exact h1.subset Set.inter_subset_left)
  | and e₁ e₂ ih₁ ih₂ =>
    change (e₁.evalBA f ∩ e₂.evalBA f).Finite ∨ (e₁.evalBA f ∩ e₂.evalBA f)ᶜ.Finite
    rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2
    · exact Or.inl (h1.subset Set.inter_subset_left)
    · exact Or.inl (h1.subset Set.inter_subset_left)
    · exact Or.inl (h2.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_inter]; exact h1.union h2)
  | neg e ih =>
    change (e.evalBA f)ᶜ.Finite ∨ ((e.evalBA f)ᶜ)ᶜ.Finite
    rcases ih with h | h
    · exact Or.inr (by simpa only [compl_compl] using h)
    · exact Or.inl h

/-- Every element in the Boolean subalgebra of `Set α` generated by singletons (evaluated via
`FreeBoolAlg.liftHom (fun x => {x})`) is either finite or cofinite. -/
theorem freeBoolAlg_singleton_finite_or_cofinite {α : Type u} (b : FreeBoolAlg α) :
    let S := FreeBoolAlg.liftHom (fun x : α => ({x} : Set α)) b
    S.Finite ∨ Sᶜ.Finite := by
  induction b using Quotient.inductionOn with | _ e =>
  exact evalBA_singleton_finite_or_cofinite e

/-- Corollary: `⟦¬0 · 1⟧` on `Fin 2` does not lie in the image of
`FreeBoolAlg (FreeMonoid (Fin 2)) → Set (FreeMonoid (Fin 2))`. -/
theorem interp_neg_mul_not_in_freeBoolAlg_range :
    (FormExpr.mul (.neg (.var (0 : Fin 2))) (.var 1)).interp ∉
      Set.range (FreeBoolAlg.liftHom
        (fun w : FreeMonoid (Fin 2) => ({w} : Set (FreeMonoid (Fin 2))))) := by
  rintro ⟨b, hb⟩
  rcases interp_neg_mul_infinite_and_coinfinite with ⟨hinf, hcinf⟩
  rcases freeBoolAlg_singleton_finite_or_cofinite b with hfin | hcfin
  · exact hinf (hb ▸ hfin)
  · exact hcinf (hb ▸ hcfin)

end FormExpr

end Papers.arxiv_1610_02247

end
