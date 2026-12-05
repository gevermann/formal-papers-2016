module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Order.WithBot
public import Papers.arxiv_1612_02106.FreeCompletion
public import Papers.arxiv_1612_02106.OrderedAlgebra

/-!
# The Partial-Term Monad on Posets with Bottom and Its Eilenberg–Moore Algebras

Formalizes the partial-term monad $F$ (`posPartialTermMonad`) on the category `BotPartOrd` of
partially ordered sets with least element $\bot$ and strict monotone maps, links it to finite
partial terms over plain generator sets via `WithBot` and `DiscretePoset`, and identifies its
Eilenberg–Moore algebras and morphisms with ordered $\Sigma$-algebras (`OrderedAlgebra`) and
ordered algebra morphisms (`OrderedAlgebraHom`). All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `OrderedAlgebraHom.toStrictOrderHom`, `OrderedAlgebra.ext_ops`.
- `PosPartialTerm`, `PosPartialTerm.embedVar`, `PosPartialTerm.eval`, `PosPartialTerm.evalHom`,
  `PosPartialTerm.liftEquiv`, `PosPartialTerm.mapHom`, `PosPartialTerm.mapStrictHom`,
  `PosPartialTerm.joinHom`, `PosPartialTerm.joinStrictHom`.
- `posPartialTermMonad`: the partial-term monad $(F, \mu^F, \eta^F)$ on `BotPartOrd.{u}`.
- `DiscretePoset`, `PosPartialTerm.partialTermIsoWithBot`,
  `PosPartialTerm.partialTermIsoWithBotDiscrete`.
- `orderedAlgebraOfEMAlgebra`, `emAlgebra_a_eq_eval`, `emAlgebraOfOrderedAlgebra`,
  `orderedAlgebraOfEMAlgebra_emAlgebraOfOrderedAlgebra`,
  `emAlgebraOfOrderedAlgebra_orderedAlgebraOfEMAlgebra`,
  `emHomEquivOrderedAlgebraHom`, `emHomEquivOfOrderedAlgebra`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`):
- Section 3 (`\label{sec:completion}`, posets with $\bot$, lines 172–182; Example 3.1, lines
  183–207) and Section 2 (lines 59–78): `PosPartialTerm`,
  `PosPartialTerm.embedVar`, `PosPartialTerm.liftEquiv`, `posPartialTermMonad`,
  `DiscretePoset`, `PosPartialTerm.partialTermIsoWithBot`,
  `PosPartialTerm.partialTermIsoWithBotDiscrete`, `orderedAlgebraOfEMAlgebra`,
  `emAlgebraOfOrderedAlgebra`, `emHomEquivOrderedAlgebraHom`, `emHomEquivOfOrderedAlgebra`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory

universe u v w

section StrictHomBridge
variable {Sig : RankedAlphabet.{u}} {A : Type v} {B : Type w}

/-- Underlying strict monotone map of an `OrderedAlgebraHom`. -/
def OrderedAlgebraHom.toStrictOrderHom [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    (h : OrderedAlgebraHom Sig A B) : StrictOrderHom A B :=
  ⟨h.toOrderHom, h.map_bot⟩

@[simp, grind =] theorem OrderedAlgebraHom.coe_toStrictOrderHom [OrderedAlgebra Sig A]
    [OrderedAlgebra Sig B] (h : OrderedAlgebraHom Sig A B) : ⇑h.toStrictOrderHom = h := rfl

@[simp, grind =] theorem OrderedAlgebraHom.toStrictOrderHom_apply [OrderedAlgebra Sig A]
    [OrderedAlgebra Sig B] (h : OrderedAlgebraHom Sig A B) (a : A) :
    h.toStrictOrderHom a = h a := rfl

/-- Extensionality for `OrderedAlgebra` structures on a fixed carrier `P`: two ordered
$\Sigma$-algebra structures with the same partial order, least element, and operations are
equal. -/
theorem OrderedAlgebra.ext_ops {P : Type v} {i₁ i₂ : OrderedAlgebra Sig P}
    (hp : i₁.toPartialOrder = i₂.toPartialOrder) (hb : hp ▸ i₁.toOrderBot = i₂.toOrderBot)
    (hop : ∀ {n} (f : Sig.ops n) (a : Fin n → P),
      @OrderedAlgebra.op Sig P i₁ n f a = @OrderedAlgebra.op Sig P i₂ n f a) : i₁ = i₂ := by
  cases i₁; cases i₂; dsimp at hp; subst hp; dsimp at hb; subst hb
  congr; funext _ f a; exact hop f a

end StrictHomBridge

/-! ### 1. Finite Partial Terms over a Poset with Bottom -/

/-- Finite partial $\Sigma$-terms over a poset $X$ with least element $\bot$: `.bot` for missing
subterms, `.var ⟨x, hx⟩` for non-bottom elements of $X$, and `.op` for operations. -/
inductive PosPartialTerm (Sig : RankedAlphabet.{u}) (X : Type u) [PartialOrder X] [OrderBot X] :
    Type u
  /-- The empty (least) partial term $\bot$. -/
  | bot : PosPartialTerm Sig X
  /-- A non-bottom generator variable from $\{ x : X \mid x \ne \bot \}$. -/
  | var : { x : X // x ≠ ⊥ } → PosPartialTerm Sig X
  /-- Application of an $n$-ary operation symbol to $n$ subterms. -/
  | op : ∀ {n : ℕ}, Sig.ops n → (Fin n → PosPartialTerm Sig X) → PosPartialTerm Sig X

namespace PosPartialTerm
section OrderAndAlgebra
variable {Sig : RankedAlphabet.{u}} {X : Type u} [PartialOrder X] [OrderBot X]

/-- Structural partial order on `PosPartialTerm Sig X` extending the order on $X$. -/
inductive le : PosPartialTerm Sig X → PosPartialTerm Sig X → Prop
  /-- `.bot` is below every partial term. -/
  | bot_le (t : PosPartialTerm Sig X) : le .bot t
  /-- Non-bottom variables are ordered by the underlying order on $X$. -/
  | var_le {x y : { x : X // x ≠ ⊥ }} (h : x.1 ≤ y.1) : le (.var x) (.var y)
  /-- Operations with matching symbol are ordered componentwise. -/
  | op_le {n : ℕ} (f : Sig.ops n) {a b : Fin n → PosPartialTerm Sig X}
      (h : ∀ i, le (a i) (b i)) : le (.op f a) (.op f b)

/-- Reflexivity of `PosPartialTerm.le`. -/
theorem le_refl (t : PosPartialTerm Sig X) : le t t := by
  induction t with
  | bot => exact .bot_le .bot
  | var _ => exact .var_le _root_.le_rfl
  | op f _ ih => exact .op_le f ih

/-- Transitivity of `PosPartialTerm.le`. -/
theorem le_trans {s t u : PosPartialTerm Sig X} (hst : le s t) (htu : le t u) : le s u := by
  induction hst generalizing u with
  | bot_le _ => exact .bot_le u
  | var_le h₁ => cases htu with | var_le h₂ => exact .var_le (h₁.trans h₂)
  | op_le f _ ih => cases htu with | op_le _ h₂ => exact .op_le f (fun i ↦ ih i (h₂ i))

/-- Antisymmetry of `PosPartialTerm.le`. -/
theorem le_antisymm {s t : PosPartialTerm Sig X} (hst : le s t) (hts : le t s) : s = t := by
  induction hst with
  | bot_le _ => cases hts; rfl
  | var_le h₁ =>
    cases hts with | var_le h₂ => exact congrArg var (Subtype.ext (_root_.le_antisymm h₁ h₂))
  | op_le f _ ih => cases hts with | op_le _ h₂ => congr 1; funext i; exact ih i (h₂ i)

/-- Partial order instance on `PosPartialTerm Sig X`. -/
instance instPartialOrder : PartialOrder (PosPartialTerm Sig X) where
  le := le; le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm

/-- Least element `.bot` on `PosPartialTerm Sig X`. -/
instance instOrderBot : OrderBot (PosPartialTerm Sig X) where bot := .bot; bot_le := le.bot_le

/-- Ordered $\Sigma$-algebra structure on `PosPartialTerm Sig X`. -/
instance instOrderedAlgebra : OrderedAlgebra Sig (PosPartialTerm Sig X) where
  op f a := .op f a; op_mono f _ _ h := le.op_le f h

@[simp] theorem bot_eq : (⊥ : PosPartialTerm Sig X) = PosPartialTerm.bot := rfl
@[simp] theorem op_eq {n : ℕ} (f : Sig.ops n) (a : Fin n → PosPartialTerm Sig X) :
    OrderedAlgebra.op f a = PosPartialTerm.op f a := rfl
@[simp, grind =] theorem var_le_var_iff {x y : { x : X // x ≠ ⊥ }} :
    (var x : PosPartialTerm Sig X) ≤ var y ↔ x.1 ≤ y.1 :=
  ⟨fun h ↦ by cases h with | var_le h => exact h, le.var_le⟩
@[simp, grind =] theorem op_le_op_iff {n : ℕ} (f : Sig.ops n)
    {a b : Fin n → PosPartialTerm Sig X} : op f a ≤ op f b ↔ ∀ i, a i ≤ b i :=
  ⟨fun h ↦ by cases h with | op_le _ h => exact h, le.op_le f⟩

/-- Underlying function of `embedVar`, mapping `⊥` to `.bot` and `x ≠ ⊥` to `.var ⟨x, hx⟩`. -/
noncomputable def embedVarFun (x : X) : PosPartialTerm Sig X := by
  classical exact if hx : x = ⊥ then .bot else .var ⟨x, hx⟩

/-- Order-embedding property of `embedVarFun`. -/
theorem embedVarFun_le_iff {x y : X} :
    embedVarFun (Sig := Sig) x ≤ embedVarFun (Sig := Sig) y ↔ x ≤ y := by
  classical dsimp [embedVarFun]
  by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥ <;> simp only [hx, hy, ↓reduceDIte]
  · subst hx hy; exact ⟨fun _ ↦ _root_.le_rfl, fun _ ↦ _root_.le_rfl⟩
  · subst hx; exact ⟨fun _ ↦ bot_le, fun _ ↦ le.bot_le _⟩
  · subst hy; refine ⟨fun h ↦ ?_, fun h ↦ absurd (le_bot_iff.mp h) hx⟩
    change le (.var ⟨x, hx⟩) .bot at h; cases h
  · exact var_le_var_iff

/-- Strict monotone generator embedding $X \to \mathrm{PosPartialTerm}\;\Sigma\;X$. -/
noncomputable def embedVar : StrictOrderHom X (PosPartialTerm Sig X) where
  toOrderHom := ⟨embedVarFun, fun _ _ h ↦ embedVarFun_le_iff.mpr h⟩
  map_bot' := by classical simp [embedVarFun]

/-- Explicit `if`-characterization of `PosPartialTerm.embedVar`. -/
theorem embedVar_def (x : X) [Decidable (x = ⊥)] :
    embedVar (Sig := Sig) x = if hx : x = ⊥ then .bot else .var ⟨x, hx⟩ := by
  change embedVarFun x = _; dsimp [embedVarFun]; split_ifs <;> rfl

@[grind =] theorem embedVar_bot : embedVar (Sig := Sig) (⊥ : X) = .bot := map_bot embedVar

/-- Value of `embedVar` on a non-bottom element. -/
theorem embedVar_of_ne_bot {x : X} (hx : x ≠ ⊥) : embedVar (Sig := Sig) x = .var ⟨x, hx⟩ := by
  classical rw [embedVar_def]; simp [hx]

@[simp, grind =] theorem embedVar_coe (x : { x : X // x ≠ ⊥ }) :
    embedVar (Sig := Sig) x.1 = .var x := embedVar_of_ne_bot x.2

@[simp, grind =] theorem embedVar_le_embedVar_iff {x y : X} :
    embedVar (Sig := Sig) x ≤ embedVar (Sig := Sig) y ↔ x ≤ y := embedVarFun_le_iff

end OrderAndAlgebra

section UniversalAndMonad
variable {Sig : RankedAlphabet.{u}} {X Y Z : Type u}
  [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y] [PartialOrder Z] [OrderBot Z]

/-- Evaluate a `PosPartialTerm Sig X` in an ordered algebra $A$ along $\rho : X \to A$. -/
def eval {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom X A) : PosPartialTerm Sig X → A
  | .bot => ⊥ | .var x => ρ x.1 | .op f a => OrderedAlgebra.op f (fun i ↦ eval ρ (a i))

@[simp, grind =] theorem eval_bot {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom X A) :
    eval ρ (.bot : PosPartialTerm Sig X) = ⊥ := rfl
@[simp, grind =] theorem eval_var {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom X A)
    (x : { x : X // x ≠ ⊥ }) : eval ρ (.var x) = ρ x.1 := rfl
@[simp, grind =] theorem eval_op {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom X A)
    {n : ℕ} (f : Sig.ops n) (a : Fin n → PosPartialTerm Sig X) :
    eval ρ (.op f a) = OrderedAlgebra.op f (fun i ↦ eval ρ (a i)) := rfl
@[simp, grind =] theorem eval_embedVar {A : Type v} [OrderedAlgebra Sig A]
    (ρ : StrictOrderHom X A) (x : X) : eval ρ (embedVar (Sig := Sig) x) = ρ x := by
  by_cases hx : x = ⊥
  · subst hx; simp [map_bot ρ]
  · rw [embedVar_of_ne_bot hx, eval_var]

/-- Monotonicity of `PosPartialTerm.eval`. -/
theorem eval_mono {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom X A) :
    Monotone (eval (Sig := Sig) ρ) := fun _ _ hst ↦ by
  induction hst with
  | bot_le _ => exact bot_le | var_le h => exact ρ.monotone h
  | op_le f _ ih => exact OrderedAlgebra.op_mono f ih

/-- Evaluation bundled as an `OrderedAlgebraHom`. -/
def evalHom {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom X A) :
    OrderedAlgebraHom Sig (PosPartialTerm Sig X) A := ⟨⟨eval ρ, eval_mono ρ⟩, rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem evalHom_apply {A : Type v} [OrderedAlgebra Sig A]
    (ρ : StrictOrderHom X A) (t : PosPartialTerm Sig X) : evalHom ρ t = eval ρ t := rfl

@[simp] theorem evalHom_comp_embedVar {A : Type v} [OrderedAlgebra Sig A]
    (ρ : StrictOrderHom X A) : (evalHom (Sig := Sig) ρ).toStrictOrderHom.comp embedVar = ρ :=
  StrictOrderHom.ext fun x ↦ eval_embedVar ρ x

/-- Ordered algebra morphisms commute with `PosPartialTerm.eval`. -/
theorem map_eval {A : Type v} {B : Type w} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    (h : OrderedAlgebraHom Sig A B) (ρ : StrictOrderHom X A) (t : PosPartialTerm Sig X) :
    h (eval ρ t) = eval (h.toStrictOrderHom.comp ρ) t := by
  induction t with
  | bot => exact h.map_bot | var _ => rfl
  | op f a ih => simp only [eval_op, h.map_op]; congr 1; funext i; exact ih i

/-- Uniqueness of ordered algebra morphisms out of `PosPartialTerm Sig X` on `embedVar`. -/
theorem hom_ext {A : Type v} [OrderedAlgebra Sig A]
    {h₁ h₂ : OrderedAlgebraHom Sig (PosPartialTerm Sig X) A}
    (h : ∀ x : X, h₁ (embedVar x) = h₂ (embedVar x)) : h₁ = h₂ := by
  ext t; induction t with
  | bot => exact h₁.map_bot.trans h₂.map_bot.symm
  | var x => rw [← embedVar_coe x]; exact h x.1
  | op f a ih =>
    change h₁ (OrderedAlgebra.op f a) = h₂ (OrderedAlgebra.op f a)
    rw [h₁.map_op, h₂.map_op]; congr 1; funext i; exact ih i

/-- Universal property of `PosPartialTerm Sig X`: morphisms `PosPartialTerm Sig X → A` correspond
bijectively to strict monotone maps `X → A`. -/
noncomputable def liftEquiv {A : Type v} [OrderedAlgebra Sig A] :
    StrictOrderHom X A ≃ OrderedAlgebraHom Sig (PosPartialTerm Sig X) A where
  toFun := evalHom; invFun h := h.toStrictOrderHom.comp embedVar
  left_inv := evalHom_comp_embedVar
  right_inv h := hom_ext fun x ↦ eval_embedVar (h.toStrictOrderHom.comp embedVar) x

@[simp, grind =] theorem liftEquiv_apply {A : Type v} [OrderedAlgebra Sig A]
    (ρ : StrictOrderHom X A) (t : PosPartialTerm Sig X) : liftEquiv ρ t = eval ρ t := rfl

@[simp, grind =] theorem liftEquiv_symm_apply {A : Type v} [OrderedAlgebra Sig A]
    (h : OrderedAlgebraHom Sig (PosPartialTerm Sig X) A) (x : X) :
    liftEquiv.symm h x = h (embedVar x) := rfl

/-- Functorial action of `f : StrictOrderHom X Y` on `PosPartialTerm` as an `OrderedAlgebraHom`. -/
noncomputable def mapHom (f : StrictOrderHom X Y) :
    OrderedAlgebraHom Sig (PosPartialTerm Sig X) (PosPartialTerm Sig Y) := evalHom (embedVar.comp f)

/-- Functorial action of `f : StrictOrderHom X Y` on `PosPartialTerm` as a `StrictOrderHom`. -/
noncomputable def mapStrictHom (f : StrictOrderHom X Y) :
    StrictOrderHom (PosPartialTerm Sig X) (PosPartialTerm Sig Y) := (mapHom f).toStrictOrderHom

/-- Definitional equation for `PosPartialTerm.mapStrictHom`. -/
theorem mapStrictHom_def (f : StrictOrderHom X Y) (t : PosPartialTerm Sig X) :
    mapStrictHom (Sig := Sig) f t = eval ((embedVar (Sig := Sig)).comp f) t := rfl

@[simp, grind =] theorem mapStrictHom_bot (f : StrictOrderHom X Y) :
    mapStrictHom (Sig := Sig) f .bot = .bot := rfl
@[simp, grind =] theorem mapStrictHom_var (f : StrictOrderHom X Y) (x : { x : X // x ≠ ⊥ }) :
    mapStrictHom (Sig := Sig) f (.var x) = embedVar (f x.1) := rfl
@[simp, grind =] theorem mapStrictHom_op (f : StrictOrderHom X Y) {n : ℕ} (g : Sig.ops n)
    (a : Fin n → PosPartialTerm Sig X) :
    mapStrictHom f (.op g a) = .op g (fun i ↦ mapStrictHom f (a i)) := rfl
@[simp, grind =] theorem mapStrictHom_embedVar (f : StrictOrderHom X Y) (x : X) :
    mapStrictHom (Sig := Sig) f (embedVar x) = embedVar (f x) :=
  eval_embedVar (Sig := Sig) (A := PosPartialTerm Sig Y) ((embedVar (Sig := Sig)).comp f) x
@[simp, grind =] theorem mapHom_apply (f : StrictOrderHom X Y) (t : PosPartialTerm Sig X) :
    mapHom f t = mapStrictHom f t := rfl

@[simp, grind =] theorem mapStrictHom_id :
    mapStrictHom (Sig := Sig) (StrictOrderHom.id X) = StrictOrderHom.id (PosPartialTerm Sig X) := by
  ext t; exact DFunLike.congr_fun
    (hom_ext (h₁ := mapHom (StrictOrderHom.id X)) (h₂ := OrderedAlgebraHom.id Sig _)
      fun _ ↦ by simp) t

@[simp, grind =] theorem mapStrictHom_comp (g : StrictOrderHom Y Z) (f : StrictOrderHom X Y) :
    mapStrictHom (Sig := Sig) (g.comp f) = (mapStrictHom g).comp (mapStrictHom f) := by
  ext t; exact DFunLike.congr_fun
    (hom_ext (h₁ := mapHom (g.comp f)) (h₂ := (mapHom g).comp (mapHom f)) fun _ ↦ by simp) t

/-- Evaluation after `mapStrictHom` reduces to precomposing the assignment. -/
theorem eval_mapStrictHom {A : Type v} [OrderedAlgebra Sig A] (ρ : StrictOrderHom Y A)
    (f : StrictOrderHom X Y) (t : PosPartialTerm Sig X) :
    eval ρ (mapStrictHom f t) = eval (ρ.comp f) t :=
  DFunLike.congr_fun
    (hom_ext (h₁ := (evalHom ρ).comp (mapHom f)) (h₂ := evalHom (ρ.comp f)) fun _ ↦ by simp) t

variable (Sig X) in
/-- Monadic flattening on `PosPartialTerm` as an `OrderedAlgebraHom`. -/
def joinHom :
    OrderedAlgebraHom Sig (PosPartialTerm Sig (PosPartialTerm Sig X)) (PosPartialTerm Sig X) :=
  evalHom (StrictOrderHom.id (PosPartialTerm Sig X))

variable (Sig X) in
/-- Monadic flattening on `PosPartialTerm` as a `StrictOrderHom`. -/
def joinStrictHom :
    StrictOrderHom (PosPartialTerm Sig (PosPartialTerm Sig X)) (PosPartialTerm Sig X) :=
  (joinHom Sig X).toStrictOrderHom

/-- Definitional equation for `PosPartialTerm.joinStrictHom`. -/
theorem joinStrictHom_def (tt : PosPartialTerm Sig (PosPartialTerm Sig X)) :
    joinStrictHom Sig X tt = eval (StrictOrderHom.id (PosPartialTerm Sig X)) tt := rfl

@[simp, grind =] theorem joinStrictHom_bot : joinStrictHom Sig X .bot = .bot := rfl
@[simp, grind =] theorem joinStrictHom_var (t : { t : PosPartialTerm Sig X // t ≠ ⊥ }) :
    joinStrictHom Sig X (.var t) = t.1 := rfl
@[simp, grind =] theorem joinStrictHom_op {n : ℕ} (f : Sig.ops n)
    (a : Fin n → PosPartialTerm Sig (PosPartialTerm Sig X)) :
    joinStrictHom Sig X (.op f a) = .op f (fun i ↦ joinStrictHom Sig X (a i)) := rfl
@[simp, grind =] theorem joinStrictHom_embedVar (t : PosPartialTerm Sig X) :
    joinStrictHom Sig X (embedVar t) = t := eval_embedVar (StrictOrderHom.id _) t
@[simp, grind =] theorem joinHom_apply (tt : PosPartialTerm Sig (PosPartialTerm Sig X)) :
    joinHom Sig X tt = joinStrictHom Sig X tt := rfl

end UniversalAndMonad
end PosPartialTerm

/-! ### 2. The Partial-Term Monad on `BotPartOrd` and Comparison with `PartialTerm` -/

section PartialTermMonadAndWithBot

/-- The partial-term monad $(F, \mu^F, \eta^F)$ on `BotPartOrd.{u}` for a ranked alphabet `Sig`. -/
noncomputable def posPartialTermMonad (Sig : RankedAlphabet.{u}) :
    CategoryTheory.Monad BotPartOrd.{u} where
  toFunctor :=
    { obj X := BotPartOrd.of (PosPartialTerm Sig X)
      map f := BotPartOrd.ofHom (PosPartialTerm.mapStrictHom f.hom)
      map_id _ := BotPartOrd.ext fun _ ↦ by simp
      map_comp _ _ := BotPartOrd.ext fun _ ↦ by simp }
  η := { app _ := BotPartOrd.ofHom PosPartialTerm.embedVar
         naturality _ _ f := BotPartOrd.ext fun x ↦
           (PosPartialTerm.mapStrictHom_embedVar f.hom x).symm }
  μ := { app X := BotPartOrd.ofHom (PosPartialTerm.joinStrictHom Sig X)
         naturality X Y f := BotPartOrd.ext fun tt ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
           (h₁ := (PosPartialTerm.joinHom Sig Y).comp
             (PosPartialTerm.mapHom (PosPartialTerm.mapStrictHom f.hom)))
           (h₂ := (PosPartialTerm.mapHom f.hom).comp (PosPartialTerm.joinHom Sig X))
           fun _ ↦ by simp) tt }
  assoc X := BotPartOrd.ext fun ttt ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (PosPartialTerm.joinHom Sig X).comp
      (PosPartialTerm.mapHom (PosPartialTerm.joinStrictHom Sig X)))
    (h₂ := (PosPartialTerm.joinHom Sig X).comp (PosPartialTerm.joinHom Sig _)) fun _ ↦ by simp) ttt
  left_unit _ := BotPartOrd.ext fun t ↦ PosPartialTerm.joinStrictHom_embedVar t
  right_unit X := BotPartOrd.ext fun t ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (PosPartialTerm.joinHom Sig X).comp (PosPartialTerm.mapHom PosPartialTerm.embedVar))
    (h₂ := OrderedAlgebraHom.id Sig _) fun _ ↦ by simp) t

@[grind =] theorem posPartialTermMonad_obj (Sig : RankedAlphabet.{u}) (X : BotPartOrd.{u}) :
    (posPartialTermMonad Sig).obj X = BotPartOrd.of (PosPartialTerm Sig X) := rfl
@[simp, grind =] theorem posPartialTermMonad_map_apply (Sig : RankedAlphabet.{u})
    {X Y : BotPartOrd.{u}} (f : X ⟶ Y) (t : PosPartialTerm Sig X) :
    (posPartialTermMonad Sig).map f t = PosPartialTerm.mapStrictHom f.hom t := rfl
@[simp, grind =] theorem posPartialTermMonad_η_app (Sig : RankedAlphabet.{u}) (X : BotPartOrd.{u}) :
    (posPartialTermMonad Sig).η.app X = BotPartOrd.ofHom PosPartialTerm.embedVar := rfl
@[simp, grind =] theorem posPartialTermMonad_μ_app (Sig : RankedAlphabet.{u}) (X : BotPartOrd.{u}) :
    (posPartialTermMonad Sig).μ.app X = BotPartOrd.ofHom (PosPartialTerm.joinStrictHom Sig X) := rfl

/-- Pointwise evaluation of `(posPartialTermMonad Sig).η.app X`. -/
@[grind =] theorem posPartialTermMonad_η_app_apply (Sig : RankedAlphabet.{u})
    (X : BotPartOrd.{u}) (x : X) :
    (posPartialTermMonad Sig).η.app X x = PosPartialTerm.embedVar x := rfl

/-- Pointwise evaluation of `(posPartialTermMonad Sig).μ.app X`. -/
@[grind =] theorem posPartialTermMonad_μ_app_apply (Sig : RankedAlphabet.{u})
    (X : BotPartOrd.{u}) (tt : PosPartialTerm Sig (PosPartialTerm Sig X)) :
    (posPartialTermMonad Sig).μ.app X tt = PosPartialTerm.joinStrictHom Sig X tt := rfl

/-- Wrapper equipping any plain generator type `Y` with the discrete partial order
`x ≤ y ↔ x = y`. -/
structure DiscretePoset (Y : Type v) : Type v where
  /-- Wrap a generator in the discrete partial order. -/
  of ::
  /-- Underlying value in `Y`. -/
  val : Y

namespace DiscretePoset
variable {Y : Type v}

/-- Discrete partial order on `DiscretePoset Y` where elements are comparable iff equal. -/
instance instPartialOrder : PartialOrder (DiscretePoset Y) where
  le a b := a = b; le_refl _ := rfl; le_trans _ _ _ h₁ h₂ := h₁.trans h₂; le_antisymm _ _ h _ := h

@[simp, grind =] theorem le_iff_eq {a b : DiscretePoset Y} : a ≤ b ↔ a = b := Iff.rfl

/-- Any order relation in `DiscretePoset Y` implies equality. -/
theorem eq_of_le (a b : DiscretePoset Y) (h : a ≤ b) : a = b := h

end DiscretePoset

namespace PosPartialTerm
variable {Sig : RankedAlphabet.{u}}

/-- Embed a `PartialTerm Sig Y` into `PosPartialTerm Sig (WithBot Y)`. -/
def ofPartialTermWithBot {Y : Type u} [PartialOrder Y] :
    PartialTerm Sig Y → PosPartialTerm Sig (WithBot Y)
  | .bot => .bot | .var y => .var ⟨(y : WithBot Y), WithBot.coe_ne_bot⟩
  | .op f a => .op f (fun i ↦ ofPartialTermWithBot (a i))

/-- Project `PosPartialTerm Sig (WithBot Y)` back to `PartialTerm Sig Y`. -/
def toPartialTermWithBot {Y : Type u} [PartialOrder Y] :
    PosPartialTerm Sig (WithBot Y) → PartialTerm Sig Y
  | .bot => .bot | .var x => .var (WithBot.unbot x.1 x.2)
  | .op f a => .op f (fun i ↦ toPartialTermWithBot (a i))

/-- For discretely ordered `Y`, `PartialTerm Sig Y` is isomorphic to
`PosPartialTerm Sig (WithBot Y)`. -/
def partialTermIsoWithBot {Y : Type u} [PartialOrder Y] (hdisc : ∀ x y : Y, x ≤ y → x = y) :
    OrderedAlgebraIso Sig (PartialTerm Sig Y) (PosPartialTerm Sig (WithBot Y)) where
  toEquiv :=
    { toFun := ofPartialTermWithBot, invFun := toPartialTermWithBot
      left_inv t := by induction t with
        | bot => rfl | var _ => simp [ofPartialTermWithBot, toPartialTermWithBot]
        | op _ _ ih =>
          simp only [ofPartialTermWithBot, toPartialTermWithBot]; congr 1; funext i; exact ih i
      right_inv t := by induction t with
        | bot => rfl
        | var x => exact congrArg var (Subtype.ext (WithBot.coe_unbot x.1 x.2))
        | op _ _ ih =>
          simp only [toPartialTermWithBot, ofPartialTermWithBot]; congr 1; funext i; exact ih i }
  map_rel_iff' {s t} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction s generalizing t with
      | bot => exact PartialTerm.le.bot_le t
      | var y => cases t with
        | bot => cases h | op _ _ => cases h
        | var z => rw [hdisc y z (WithBot.coe_le_coe.mp (var_le_var_iff.mp h))]
      | op f _ ih => cases t with
        | bot => cases h | var _ => cases h
        | op _ _ =>
          cases h with
          | op_le _ hab => exact (PartialTerm.op_le_op_iff f).mpr fun i ↦ ih i (hab i)
    · induction h with
      | bot_le _ => exact bot_le
      | var_le _ => exact _root_.le_rfl
      | op_le f _ ih => exact le.op_le f ih
  map_bot' := rfl; map_op' _ _ := rfl

@[simp, grind =] theorem partialTermIsoWithBot_var {Y : Type u} [PartialOrder Y]
    (hdisc : ∀ x y : Y, x ≤ y → x = y) (y : Y) :
    partialTermIsoWithBot (Sig := Sig) hdisc (.var y) =
      .var ⟨(y : WithBot Y), WithBot.coe_ne_bot⟩ := rfl

/-- For any plain generator type `Y : Type u`, `PartialTerm Sig Y` ($\mathsf{FT} Y$) is
isomorphic as an ordered $\Sigma$-algebra to
`PosPartialTerm Sig (WithBot (DiscretePoset Y))`. -/
def partialTermIsoWithBotDiscrete (Sig : RankedAlphabet.{u}) (Y : Type u) :
    OrderedAlgebraIso Sig (PartialTerm Sig Y) (PosPartialTerm Sig (WithBot (DiscretePoset Y))) :=
  have e : OrderedAlgebraIso Sig (PartialTerm Sig Y) (PartialTerm Sig (DiscretePoset Y)) :=
    { toEquiv :=
        { toFun := PartialTerm.map DiscretePoset.of, invFun := PartialTerm.map DiscretePoset.val
          left_inv t := by rw [PartialTerm.map_map]; exact PartialTerm.map_id t
          right_inv t := by rw [PartialTerm.map_map]; exact PartialTerm.map_id t }
      map_rel_iff' {a b} := by
        refine ⟨fun h ↦ ?_, fun h ↦ PartialTerm.map_mono DiscretePoset.of h⟩
        change PartialTerm.map DiscretePoset.of a ≤ PartialTerm.map DiscretePoset.of b at h
        have h' := PartialTerm.map_mono DiscretePoset.val h
        rw [PartialTerm.map_map, PartialTerm.map_map] at h'
        change PartialTerm.map _root_.id a ≤ PartialTerm.map _root_.id b at h'
        rwa [PartialTerm.map_id, PartialTerm.map_id] at h'
      map_bot' := rfl, map_op' := fun _ _ ↦ rfl }
  e.trans (partialTermIsoWithBot DiscretePoset.eq_of_le)

@[simp, grind =] theorem partialTermIsoWithBotDiscrete_var (Sig : RankedAlphabet.{u}) (Y : Type u)
    (y : Y) : partialTermIsoWithBotDiscrete Sig Y (.var y) =
      .var ⟨(DiscretePoset.of y : WithBot (DiscretePoset Y)), WithBot.coe_ne_bot⟩ := rfl

end PosPartialTerm
end PartialTermMonadAndWithBot

/-! ### 3. Eilenberg–Moore Algebras of `posPartialTermMonad` vs. `OrderedAlgebra` -/

section PartialTermEMAlgebras
variable {Sig : RankedAlphabet.{u}}

/-- Induced `OrderedAlgebra Sig A.A` from `A : (posPartialTermMonad Sig).Algebra`, with monotone
(not necessarily strict) operations `op f a = A.a (.op f (fun i ↦ embedVar (a i)))`. -/
@[instance_reducible]
noncomputable def orderedAlgebraOfEMAlgebra (A : (posPartialTermMonad Sig).Algebra) :
    OrderedAlgebra Sig A.A where
  toPartialOrder := inferInstance; toOrderBot := inferInstance
  op f a := A.a (.op f (fun i ↦ PosPartialTerm.embedVar (a i)))
  op_mono f _ _ hab := BotPartOrd.monotone A.a <|
    PosPartialTerm.le.op_le f fun i ↦ PosPartialTerm.embedVar.monotone (hab i)

/-- Operation formula in `orderedAlgebraOfEMAlgebra A`. -/
theorem orderedAlgebraOfEMAlgebra_op (A : (posPartialTermMonad Sig).Algebra) {n : ℕ}
    (f : Sig.ops n) (a : Fin n → A.A) :
    @OrderedAlgebra.op Sig A.A (orderedAlgebraOfEMAlgebra A) n f a =
      A.a (.op f (fun i ↦ PosPartialTerm.embedVar (a i))) := rfl

/-- Structure map `A.a` of `A : (posPartialTermMonad Sig).Algebra` coincides with `eval id`. -/
theorem emAlgebra_a_eq_eval (A : (posPartialTermMonad Sig).Algebra) (t : PosPartialTerm Sig A.A) :
    A.a t = @PosPartialTerm.eval Sig A.A _ _ A.A (orderedAlgebraOfEMAlgebra A)
      (StrictOrderHom.id A.A) t := by
  let _ : OrderedAlgebra Sig A.A := orderedAlgebraOfEMAlgebra A
  let α : StrictOrderHom (PosPartialTerm Sig A.A) A.A := A.a.hom
  have hunit : ∀ x : A.A, A.a (PosPartialTerm.embedVar x) = x :=
    fun x ↦ congrArg (fun g : A.A ⟶ A.A ↦ g x) A.unit
  change A.a t = PosPartialTerm.eval (StrictOrderHom.id A.A) t
  induction t with
  | bot => exact BotPartOrd.map_bot A.a
  | var x => rw [← PosPartialTerm.embedVar_coe x, hunit, PosPartialTerm.eval_embedVar]; rfl
  | op f c ih =>
    let tt : PosPartialTerm Sig (PosPartialTerm Sig A.A) :=
      .op f (fun i ↦ PosPartialTerm.embedVar (c i))
    have hassoc : A.a (PosPartialTerm.joinStrictHom Sig A.A tt) =
        A.a (PosPartialTerm.mapStrictHom α tt) :=
      congrArg (fun g : (posPartialTermMonad Sig).obj ((posPartialTermMonad Sig).obj A.A) ⟶ A.A ↦
        g tt) A.assoc
    simp only [tt, PosPartialTerm.joinStrictHom_op, PosPartialTerm.joinStrictHom_embedVar,
      PosPartialTerm.mapStrictHom_op, PosPartialTerm.mapStrictHom_embedVar] at hassoc
    rw [hassoc, PosPartialTerm.eval_op]
    exact congrArg A.a (congrArg (PosPartialTerm.op f)
      (funext fun i ↦ congrArg PosPartialTerm.embedVar (ih i)))

/-- Canonical Eilenberg–Moore algebra `(BotPartOrd.of P, eval id)` for `[OrderedAlgebra Sig P]`. -/
noncomputable def emAlgebraOfOrderedAlgebra (Sig : RankedAlphabet.{u}) (P : Type u)
    [OrderedAlgebra Sig P] : (posPartialTermMonad Sig).Algebra where
  A := BotPartOrd.of P
  a := BotPartOrd.ofHom (PosPartialTerm.evalHom (StrictOrderHom.id P)).toStrictOrderHom
  unit := BotPartOrd.ext fun x ↦ PosPartialTerm.eval_embedVar (StrictOrderHom.id P) x
  assoc := BotPartOrd.ext fun tt ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (PosPartialTerm.evalHom (StrictOrderHom.id P)).comp (PosPartialTerm.joinHom Sig P))
    (h₂ := (PosPartialTerm.evalHom (StrictOrderHom.id P)).comp
      (PosPartialTerm.mapHom (PosPartialTerm.evalHom (StrictOrderHom.id P)).toStrictOrderHom))
    fun _ ↦ by simp) tt

@[grind =] theorem emAlgebraOfOrderedAlgebra_A (Sig : RankedAlphabet.{u}) (P : Type u)
    [OrderedAlgebra Sig P] : (emAlgebraOfOrderedAlgebra Sig P).A = BotPartOrd.of P := rfl

@[simp, grind =] theorem emAlgebraOfOrderedAlgebra_a_apply (Sig : RankedAlphabet.{u}) (P : Type u)
    [OrderedAlgebra Sig P] (t : PosPartialTerm Sig P) :
    (emAlgebraOfOrderedAlgebra Sig P).a t = PosPartialTerm.eval (StrictOrderHom.id P) t := rfl

/-- Round-trip identity: `orderedAlgebraOfEMAlgebra` on `emAlgebraOfOrderedAlgebra Sig P` is
`inst`. -/
@[simp] theorem orderedAlgebraOfEMAlgebra_emAlgebraOfOrderedAlgebra (P : Type u)
    [inst : OrderedAlgebra Sig P] :
    (show OrderedAlgebra Sig P from
      orderedAlgebraOfEMAlgebra (emAlgebraOfOrderedAlgebra Sig P)) = inst :=
  OrderedAlgebra.ext_ops rfl rfl fun f a ↦ by
    change PosPartialTerm.eval (StrictOrderHom.id P)
      (.op f (fun i ↦ PosPartialTerm.embedVar (a i))) = OrderedAlgebra.op f a
    simp only [PosPartialTerm.eval_op, PosPartialTerm.eval_embedVar, StrictOrderHom.id_apply]

/-- Round-trip identity: `emAlgebraOfOrderedAlgebra` on `orderedAlgebraOfEMAlgebra A` recovers
`A`. -/
theorem emAlgebraOfOrderedAlgebra_orderedAlgebraOfEMAlgebra
    (A : (posPartialTermMonad Sig).Algebra) :
    @emAlgebraOfOrderedAlgebra Sig A.A (orderedAlgebraOfEMAlgebra A) = A := by
  let _ := orderedAlgebraOfEMAlgebra A
  cases A with | mk X α hunit hassoc =>
    have heq := emAlgebra_a_eq_eval ⟨X, α, hunit, hassoc⟩
    dsimp [emAlgebraOfOrderedAlgebra]; congr 1
    exact BotPartOrd.ext fun (t : PosPartialTerm Sig X) ↦ (heq t).symm

/-- Bijection between Eilenberg–Moore morphisms `A ⟶ B` for `posPartialTermMonad Sig` and
`OrderedAlgebraHom`s between their induced ordered algebras. -/
noncomputable def emHomEquivOrderedAlgebraHom (A B : (posPartialTermMonad Sig).Algebra) :
    let _ := orderedAlgebraOfEMAlgebra A; let _ := orderedAlgebraOfEMAlgebra B
    (A ⟶ B) ≃ OrderedAlgebraHom Sig A.A B.A := by
  let _ := orderedAlgebraOfEMAlgebra A; let _ := orderedAlgebraOfEMAlgebra B
  refine
    { toFun := fun g ↦
        { toOrderHom := g.f.hom.toOrderHom, map_bot' := BotPartOrd.map_bot g.f
          map_op' := fun f c ↦ by
            let t : PosPartialTerm Sig A.A := .op f (fun i ↦ PosPartialTerm.embedVar (c i))
            let gf : StrictOrderHom A.A B.A := g.f.hom
            have hg : B.a (PosPartialTerm.mapStrictHom gf t) = g.f (A.a t) :=
              congrArg (fun k : (posPartialTermMonad Sig).obj A.A ⟶ B.A ↦ k t) g.h
            simp only [t, PosPartialTerm.mapStrictHom_op,
              PosPartialTerm.mapStrictHom_embedVar] at hg; exact hg.symm }
      invFun := fun h ↦
        { f := BotPartOrd.ofHom h.toStrictOrderHom
          h := BotPartOrd.ext fun (t : PosPartialTerm Sig A.A) ↦ by
            change B.a (PosPartialTerm.mapStrictHom h.toStrictOrderHom t) = h (A.a t)
            rw [emAlgebra_a_eq_eval B, emAlgebra_a_eq_eval A]
            change PosPartialTerm.eval (StrictOrderHom.id B.A)
                (PosPartialTerm.mapStrictHom h.toStrictOrderHom t) =
              h (PosPartialTerm.eval (StrictOrderHom.id A.A) t)
            rw [PosPartialTerm.map_eval, PosPartialTerm.eval_mapStrictHom]; rfl }
      left_inv := fun _ ↦ by ext _; rfl, right_inv := fun _ ↦ by ext _; rfl }

/-- Bijection between Eilenberg–Moore morphisms `emAlgebraOfOrderedAlgebra Sig P ⟶
emAlgebraOfOrderedAlgebra Sig Q` and `OrderedAlgebraHom Sig P Q`. -/
noncomputable def emHomEquivOfOrderedAlgebra (P Q : Type u)
    [OrderedAlgebra Sig P] [OrderedAlgebra Sig Q] :
    (emAlgebraOfOrderedAlgebra Sig P ⟶ emAlgebraOfOrderedAlgebra Sig Q) ≃
      OrderedAlgebraHom Sig P Q where
  toFun g :=
    { toOrderHom := g.f.hom.toOrderHom, map_bot' := BotPartOrd.map_bot g.f
      map_op' f c := by
        let t : PosPartialTerm Sig P := .op f (fun i ↦ PosPartialTerm.embedVar (c i))
        let gf : StrictOrderHom P Q := g.f.hom
        have hg : PosPartialTerm.eval (StrictOrderHom.id Q) (PosPartialTerm.mapStrictHom gf t) =
            gf (PosPartialTerm.eval (StrictOrderHom.id P) t) :=
          congrArg (fun k : (posPartialTermMonad Sig).obj (BotPartOrd.of P) ⟶
            BotPartOrd.of Q ↦ k t) g.h
        simp only [t, PosPartialTerm.mapStrictHom_op, PosPartialTerm.mapStrictHom_embedVar,
          PosPartialTerm.eval_op, PosPartialTerm.eval_embedVar, StrictOrderHom.id_apply] at hg
        exact hg.symm }
  invFun h :=
    { f := BotPartOrd.ofHom h.toStrictOrderHom
      h := BotPartOrd.ext fun (t : PosPartialTerm Sig P) ↦ by
        change PosPartialTerm.eval (StrictOrderHom.id Q)
            (PosPartialTerm.mapStrictHom h.toStrictOrderHom t) =
          h (PosPartialTerm.eval (StrictOrderHom.id P) t)
        rw [PosPartialTerm.map_eval, PosPartialTerm.eval_mapStrictHom]; rfl }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

@[simp, grind =] theorem emHomEquivOfOrderedAlgebra_apply (P Q : Type u)
    [OrderedAlgebra Sig P] [OrderedAlgebra Sig Q]
    (g : emAlgebraOfOrderedAlgebra Sig P ⟶ emAlgebraOfOrderedAlgebra Sig Q) (x : P) :
    emHomEquivOfOrderedAlgebra P Q g x = g.f x := rfl

@[simp, grind =] theorem emHomEquivOfOrderedAlgebra_symm_apply_f (P Q : Type u)
    [OrderedAlgebra Sig P] [OrderedAlgebra Sig Q] (h : OrderedAlgebraHom Sig P Q) (x : P) :
    ((emHomEquivOfOrderedAlgebra P Q).symm h).f x = h x := rfl

end PartialTermEMAlgebras

end Papers.arxiv_1612_02106
