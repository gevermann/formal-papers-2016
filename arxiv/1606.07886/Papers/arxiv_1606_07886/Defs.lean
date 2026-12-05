module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kanovich, Tajana Ban Kirigin, Vivek
   Nigam, Andre Scedrov, Carolyn Talcott, "Timed Multiset Rewriting and the Verification of
   Time-Sensitive Distributed Systems", arXiv:1606.07886, https://arxiv.org/abs/1606.07886.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Timed Multiset Rewriting Systems: Core Definitions

This module formalizes the core syntax and operational semantics of Timed Multiset Rewriting
(MSR) systems from Sections 2 and 4 of Max Kanovich, Tajana Ban Kirigin, Vivek Nigam, Andre
Scedrov, and Carolyn Talcott, *Timed Multiset Rewriting and the Verification of Time-Sensitive
Distributed Systems* (`arXiv:1606.07886`).

## Main definitions

* `Papers.arxiv_1606_07886.TypedSignature`: finite first-order typed alphabet `sig` with sorts,
  function/constant symbols, predicate symbols, and the distinguished arity-zero predicate `Time`.
* `Papers.arxiv_1606_07886.Term`, `Papers.arxiv_1606_07886.GroundTerm`,
  `Papers.arxiv_1606_07886.PatternFact`, `Papers.arxiv_1606_07886.GroundFact`:
  first-order terms and facts, with well-typedness and symbol-count size `|F@t|`.
* `Papers.arxiv_1606_07886.TimestampedFact`, `Papers.arxiv_1606_07886.Configuration`:
  ground timestamped facts `F@t` and configurations `{Time@t, F₁@t₁, ..., Fₙ@tₙ}` containing a
  unique `Time` fact.
* `Papers.arxiv_1606_07886.TimeConstraint`: time comparison constraints `T > T' ± N`,
  `T = T' ± N`, and `T ≥ T' ± N` (Equation 3).
* `Papers.arxiv_1606_07886.InstantaneousRule`, `Papers.arxiv_1606_07886.TimedMSR`:
  instantaneous rewrite rules (Equation 2) and timed MSR systems (Definition 1).
* `Papers.arxiv_1606_07886.TimedMSR.IsBalanced`,
  `Papers.arxiv_1606_07886.TimedMSR.IsProgressive`:
  balanced timed MSRs (`def:balanced`) and progressive timed systems (`def:progressing`).
* `Papers.arxiv_1606_07886.CriticalSpec`, `Papers.arxiv_1606_07886.CriticalSpec.IsCritical`:
  critical configuration specifications and critical configurations (Section 4).
* `Papers.arxiv_1606_07886.TimedMSR.Step`, `Papers.arxiv_1606_07886.TimedMSR.LazyStep`,
  `Papers.arxiv_1606_07886.FiniteTrace`, `Papers.arxiv_1606_07886.InfTrace`:
  one-step rewriting, lazy time sampling, and finite/infinite traces.
* `Papers.arxiv_1606_07886.Realizable`, `Papers.arxiv_1606_07886.TimeBoundedRealizable`,
  `Papers.arxiv_1606_07886.Survivable`, `Papers.arxiv_1606_07886.TimeBoundedSurvivable`:
  realizability (`def:feasibility`) and survivability (`def:survivabilty`) and their
  `n`-time-bounded variants.
-/

public section

namespace Papers.arxiv_1606_07886

/-! ### First-Order Typed Signatures, Terms, and Facts -/

/-- A first-order typed (many-sorted) alphabet with sorts, predicate symbols, function
(including 0-ary constant) symbols, and a distinguished arity-zero predicate symbol `Time`. -/
structure TypedSignature where
  /-- Sorts (types) of first-order terms. -/
  SortSym : Type
  /-- Predicate symbols. -/
  PredSym : Type
  /-- Function and constant symbols (constants have empty argument-sort lists). -/
  FunSym : Type
  /-- Argument sorts of each predicate symbol. -/
  predArgSorts : PredSym → List SortSym
  /-- Argument sorts of each function symbol. -/
  funArgSorts : FunSym → List SortSym
  /-- Return sort of each function symbol. -/
  funRetSort : FunSym → SortSym
  /-- Distinguished arity-zero predicate representing global time (`Time`). -/
  timePred : PredSym
  /-- `Time` has arity zero. -/
  timePred_args : predArgSorts timePred = []

/-- A ground first-order term over function/constant symbols `FunSym`. -/
inductive GroundTerm (FunSym : Type) : Type where
  /-- Application of a function or constant symbol `f` to argument terms `args`. -/
  | app (f : FunSym) (args : List (GroundTerm FunSym))

/-- A first-order pattern term over `FunSym` with first-order variables indexed by `ℕ`. -/
inductive Term (FunSym : Type) : Type where
  /-- First-order variable. -/
  | var (idx : ℕ)
  /-- Function or constant symbol application. -/
  | app (f : FunSym) (args : List (Term FunSym))

namespace GroundTerm

variable {FunSym : Type}

mutual
  /-- Structural equality on `GroundTerm`. -/
  @[expose] def beq [DecidableEq FunSym] : GroundTerm FunSym → GroundTerm FunSym → Bool
    | .app f₁ args₁, .app f₂ args₂ => decide (f₁ = f₂) && beqList args₁ args₂

  /-- Structural equality on lists of `GroundTerm`. -/
  @[expose] def beqList [DecidableEq FunSym] :
      List (GroundTerm FunSym) → List (GroundTerm FunSym) → Bool
    | [], [] => true
    | t₁ :: ts₁, t₂ :: ts₂ => beq t₁ t₂ && beqList ts₁ ts₂
    | _, _ => false
end

mutual
  /-- Boolean equality `beq` agrees with propositional equality on ground terms. -/
  theorem beq_eq_true_iff [DecidableEq FunSym] :
      ∀ (t₁ t₂ : GroundTerm FunSym), beq t₁ t₂ = true ↔ t₁ = t₂
    | .app f₁ args₁, .app f₂ args₂ => by
      simp [beq, beqList_eq_true_iff args₁ args₂]

  /-- Boolean equality `beqList` agrees with propositional equality on lists of ground terms. -/
  theorem beqList_eq_true_iff [DecidableEq FunSym] :
      ∀ (l₁ l₂ : List (GroundTerm FunSym)), beqList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqList]
    | [], _ :: _ => by simp [beqList]
    | _ :: _, [] => by simp [beqList]
    | t₁ :: ts₁, t₂ :: ts₂ => by
      simp [beqList, beq_eq_true_iff t₁ t₂, beqList_eq_true_iff ts₁ ts₂]
end

instance [DecidableEq FunSym] : DecidableEq (GroundTerm FunSym) := fun t₁ t₂ =>
  decidable_of_iff (beq t₁ t₂ = true) (beq_eq_true_iff t₁ t₂)

mutual
  /-- Number of function/constant symbols appearing in a ground term. -/
  @[expose] def size : GroundTerm FunSym → ℕ
    | .app _ args => 1 + sizeList args

  /-- Total symbol count of a list of ground terms. -/
  @[expose] def sizeList : List (GroundTerm FunSym) → ℕ
    | [] => 0
    | t :: ts => size t + sizeList ts
end

@[simp]
theorem size_app (f : FunSym) (args : List (GroundTerm FunSym)) :
    size (.app f args) = 1 + sizeList args := rfl

@[simp]
theorem sizeList_nil : sizeList ([] : List (GroundTerm FunSym)) = 0 := rfl

@[simp]
theorem sizeList_cons (t : GroundTerm FunSym) (ts : List (GroundTerm FunSym)) :
    sizeList (t :: ts) = size t + sizeList ts := rfl

theorem size_pos (t : GroundTerm FunSym) : 0 < t.size := by
  cases t
  simp only [size_app]
  omega

mutual
  /-- Well-typedness of a ground term of sort `s` in signature `sig`. -/
  @[expose] def WellTyped (sig : TypedSignature) : GroundTerm sig.FunSym → sig.SortSym → Prop
    | .app f args, s => sig.funRetSort f = s ∧ WellTypedList sig args (sig.funArgSorts f)

  /-- Pointwise well-typedness of a list of ground terms against a list of sorts. -/
  @[expose] def WellTypedList (sig : TypedSignature) :
      List (GroundTerm sig.FunSym) → List sig.SortSym → Prop
    | [], [] => True
    | t :: ts, s :: ss => WellTyped sig t s ∧ WellTypedList sig ts ss
    | _, _ => False
end

theorem wellTypedList_iff_forall₂ (sig : TypedSignature) :
    ∀ (args : List (GroundTerm sig.FunSym)) (sorts : List sig.SortSym),
      WellTypedList sig args sorts ↔ List.Forall₂ (WellTyped sig) args sorts
  | [], [] => by simp [WellTypedList]
  | [], _ :: _ => by simp [WellTypedList]
  | _ :: _, [] => by simp [WellTypedList]
  | t :: ts, s :: ss => by
    simp [WellTypedList, wellTypedList_iff_forall₂ sig ts ss]

/-- A well-typed ground term has argument list length equal to its head symbol's arity. -/
theorem WellTyped.length_args {sig : TypedSignature} {f : sig.FunSym}
    {args : List (GroundTerm sig.FunSym)} {s : sig.SortSym}
    (h : WellTyped sig (.app f args) s) :
    args.length = (sig.funArgSorts f).length :=
  ((wellTypedList_iff_forall₂ sig args (sig.funArgSorts f)).mp h.2).length_eq

end GroundTerm

namespace Term

variable {FunSym : Type}

mutual
  /-- Apply a ground substitution `σ : ℕ → GroundTerm FunSym` to a pattern term. -/
  @[expose] def subst (σ : ℕ → GroundTerm FunSym) : Term FunSym → GroundTerm FunSym
    | .var i => σ i
    | .app f args => .app f (substList σ args)

  /-- Apply a ground substitution to a list of pattern terms. -/
  @[expose] def substList (σ : ℕ → GroundTerm FunSym) :
      List (Term FunSym) → List (GroundTerm FunSym)
    | [] => []
    | t :: ts => subst σ t :: substList σ ts
end

@[simp]
theorem subst_var (σ : ℕ → GroundTerm FunSym) (i : ℕ) : subst σ (.var i) = σ i := rfl

@[simp]
theorem subst_app (σ : ℕ → GroundTerm FunSym) (f : FunSym) (args : List (Term FunSym)) :
    subst σ (.app f args) = .app f (substList σ args) := rfl

theorem substList_eq_map (σ : ℕ → GroundTerm FunSym) (args : List (Term FunSym)) :
    substList σ args = args.map (subst σ) := by
  induction args with
  | nil => rfl
  | cons t ts ih => simp [substList, ih]

mutual
  /-- Well-typedness of a pattern term under a variable sort assignment `varSort`. -/
  @[expose] def WellTyped (sig : TypedSignature) (varSort : ℕ → sig.SortSym) :
      Term sig.FunSym → sig.SortSym → Prop
    | .var i, s => varSort i = s
    | .app f args, s =>
        sig.funRetSort f = s ∧ WellTypedList sig varSort args (sig.funArgSorts f)

  /-- Pointwise well-typedness of a list of pattern terms against a list of sorts. -/
  @[expose] def WellTypedList (sig : TypedSignature) (varSort : ℕ → sig.SortSym) :
      List (Term sig.FunSym) → List sig.SortSym → Prop
    | [], [] => True
    | t :: ts, s :: ss => WellTyped sig varSort t s ∧ WellTypedList sig varSort ts ss
    | _, _ => False
end

mutual
  /-- A well-typed substitution preserves well-typedness of pattern terms. -/
  theorem WellTyped.subst {sig : TypedSignature} {varSort : ℕ → sig.SortSym}
      {σ : ℕ → GroundTerm sig.FunSym}
      (hσ : ∀ i, GroundTerm.WellTyped sig (σ i) (varSort i)) :
      ∀ {t : Term sig.FunSym} {s : sig.SortSym},
        WellTyped sig varSort t s → GroundTerm.WellTyped sig (t.subst σ) s
    | .var i, _, ht => by
      simp only [WellTyped] at ht
      subst ht
      exact hσ i
    | .app f args, s, ht => by
      simp only [WellTyped] at ht
      exact ⟨ht.1, WellTypedList.subst hσ ht.2⟩

  /-- A well-typed substitution preserves well-typedness of lists of pattern terms. -/
  theorem WellTypedList.subst {sig : TypedSignature} {varSort : ℕ → sig.SortSym}
      {σ : ℕ → GroundTerm sig.FunSym}
      (hσ : ∀ i, GroundTerm.WellTyped sig (σ i) (varSort i)) :
      ∀ {args : List (Term sig.FunSym)} {sorts : List sig.SortSym},
        WellTypedList sig varSort args sorts →
          GroundTerm.WellTypedList sig (substList σ args) sorts
    | [], [], _ => trivial
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
    | _ :: _, _ :: _, h => ⟨WellTyped.subst hσ h.1, WellTypedList.subst hσ h.2⟩
end

end Term

/-- A ground atomic fact `P(t₁, ..., tₙ)` over signature `sig`. -/
@[ext]
structure GroundFact (sig : TypedSignature) : Type where
  /-- Predicate symbol. -/
  pred : sig.PredSym
  /-- Ground argument terms. -/
  args : List (GroundTerm sig.FunSym)

namespace GroundFact

variable {sig : TypedSignature}

instance [DecidableEq sig.PredSym] [DecidableEq sig.FunSym] : DecidableEq (GroundFact sig) :=
  fun f₁ f₂ =>
    match decEq f₁.pred f₂.pred, decEq f₁.args f₂.args with
    | isTrue hp, isTrue ha => isTrue (by cases f₁; cases f₂; simp_all)
    | isFalse hp, _ => isFalse (fun h => hp (congrArg pred h))
    | _, isFalse ha => isFalse (fun h => ha (congrArg args h))

/-- The distinguished ground `Time` fact. -/
@[expose, simps] def time (sig : TypedSignature) : GroundFact sig := ⟨sig.timePred, []⟩

/-- Total number of alphabet symbols appearing in a ground fact (`|F@t|`, Section 5). -/
@[expose] def size (F : GroundFact sig) : ℕ :=
  1 + GroundTerm.sizeList F.args

theorem size_eq_succ_sizeList (F : GroundFact sig) : F.size = 1 + GroundTerm.sizeList F.args := rfl

theorem size_pos (F : GroundFact sig) : 0 < F.size := by
  unfold size
  omega

@[simp]
theorem size_time (sig : TypedSignature) : (time sig).size = 1 := rfl

/-- A ground fact `P(t₁, ..., tₙ)` is well-typed when its arguments match `sig.predArgSorts P`. -/
@[expose] def WellTyped (sig : TypedSignature) (F : GroundFact sig) : Prop :=
  GroundTerm.WellTypedList sig F.args (sig.predArgSorts F.pred)

theorem wellTyped_iff (F : GroundFact sig) :
    WellTyped sig F ↔ GroundTerm.WellTypedList sig F.args (sig.predArgSorts F.pred) := Iff.rfl

@[simp]
theorem wellTyped_mk (p : sig.PredSym) (args : List (GroundTerm sig.FunSym)) :
    WellTyped sig ⟨p, args⟩ ↔ GroundTerm.WellTypedList sig args (sig.predArgSorts p) := Iff.rfl

theorem wellTyped_time (sig : TypedSignature) : WellTyped sig (time sig) := by
  simp [WellTyped, time, sig.timePred_args, GroundTerm.WellTypedList]

theorem WellTyped.length_args {F : GroundFact sig} (h : WellTyped sig F) :
    F.args.length = (sig.predArgSorts F.pred).length :=
  ((GroundTerm.wellTypedList_iff_forall₂ sig F.args (sig.predArgSorts F.pred)).mp h).length_eq

end GroundFact

/-- A pattern atomic fact `P(t₁, ..., tₙ)` possibly containing first-order variables. -/
@[ext]
structure PatternFact (sig : TypedSignature) : Type where
  /-- Predicate symbol. -/
  pred : sig.PredSym
  /-- Argument pattern terms. -/
  args : List (Term sig.FunSym)

namespace PatternFact

variable {sig : TypedSignature}

/-- Apply a ground substitution `σ` to a pattern fact. -/
@[expose, simps] def subst (σ : ℕ → GroundTerm sig.FunSym) (F : PatternFact sig) : GroundFact sig :=
  ⟨F.pred, Term.substList σ F.args⟩

@[simp]
theorem subst_mk (σ : ℕ → GroundTerm sig.FunSym) (p : sig.PredSym)
    (args : List (Term sig.FunSym)) :
    subst σ ⟨p, args⟩ = ⟨p, Term.substList σ args⟩ := rfl

/-- Well-typedness of a pattern fact under a variable sort assignment. -/
@[expose] def WellTyped (sig : TypedSignature) (varSort : ℕ → sig.SortSym)
    (F : PatternFact sig) : Prop :=
  Term.WellTypedList sig varSort F.args (sig.predArgSorts F.pred)

theorem wellTyped_iff (varSort : ℕ → sig.SortSym) (F : PatternFact sig) :
    WellTyped sig varSort F ↔ Term.WellTypedList sig varSort F.args (sig.predArgSorts F.pred) :=
  Iff.rfl

@[simp]
theorem wellTyped_mk (varSort : ℕ → sig.SortSym) (p : sig.PredSym)
    (args : List (Term sig.FunSym)) :
    WellTyped sig varSort ⟨p, args⟩ ↔
      Term.WellTypedList sig varSort args (sig.predArgSorts p) := Iff.rfl

theorem WellTyped.subst {varSort : ℕ → sig.SortSym} {σ : ℕ → GroundTerm sig.FunSym}
    (hσ : ∀ i, GroundTerm.WellTyped sig (σ i) (varSort i))
    {F : PatternFact sig} (hF : WellTyped sig varSort F) :
    GroundFact.WellTyped sig (F.subst σ) :=
  Term.WellTypedList.subst hσ hF

end PatternFact

/-! ### Timestamped Facts and Configurations -/

/-- A timestamped fact `F@t` consisting of a fact `F` and a natural-number timestamp `t`. -/
@[ext]
structure TimestampedFact (Fact : Type) : Type where
  /-- Underlying atomic fact. -/
  fact : Fact
  /-- Natural-number timestamp. -/
  time : ℕ

instance {Fact : Type} [DecidableEq Fact] : DecidableEq (TimestampedFact Fact) :=
  fun a b =>
    match decEq a.fact b.fact, decEq a.time b.time with
    | isTrue hf, isTrue ht => isTrue (by cases a; cases b; simp_all)
    | isFalse hf, _ => isFalse (fun h => hf (congrArg TimestampedFact.fact h))
    | _, isFalse ht => isFalse (fun h => ht (congrArg TimestampedFact.time h))

/-- A configuration `S = {Time@t, F₁@t₁, ..., Fₙ@tₙ}` of a timed MSR over signature `sig`:
a multiset of well-typed ground timestamped facts containing a unique occurrence of `Time@t`. -/
@[ext]
structure Configuration (sig : TypedSignature) : Type where
  /-- Global clock value `t` in the unique fact `Time@t`. -/
  globalTime : ℕ
  /-- Multiset of non-`Time` ground timestamped facts. -/
  body : Multiset (TimestampedFact (GroundFact sig))
  /-- No fact in `body` has the distinguished predicate `Time`. -/
  body_nonTime : ∀ tf ∈ body, tf.fact.pred ≠ sig.timePred
  /-- Every fact in `body` is well-typed in `sig`. -/
  body_wellTyped : ∀ tf ∈ body, GroundFact.WellTyped sig tf.fact

namespace Configuration

variable {sig : TypedSignature}

/-- The full multiset `{Time@t} + body` of timestamped facts in `S`. -/
@[expose] def toMultiset (S : Configuration sig) : Multiset (TimestampedFact (GroundFact sig)) :=
  {⟨GroundFact.time sig, S.globalTime⟩} + S.body

theorem toMultiset_eq_singleton_add (S : Configuration sig) :
    S.toMultiset = {⟨GroundFact.time sig, S.globalTime⟩} + S.body := rfl

theorem body_le_toMultiset (S : Configuration sig) : S.body ≤ S.toMultiset :=
  Multiset.le_add_left _ _

/-- Total number of facts in `S` (including the unique `Time` fact). -/
@[expose] def card (S : Configuration sig) : ℕ :=
  S.body.card + 1

theorem card_eq_body_card_succ (S : Configuration sig) : S.card = S.body.card + 1 := rfl

theorem card_eq_toMultiset_card (S : Configuration sig) :
    S.card = S.toMultiset.card := by
  simp [card, toMultiset, Nat.add_comm]

theorem card_pos (S : Configuration sig) : 0 < S.card :=
  Nat.succ_pos _

theorem time_mem_toMultiset (S : Configuration sig) :
    ⟨GroundFact.time sig, S.globalTime⟩ ∈ S.toMultiset := by
  simp [toMultiset]

theorem mem_toMultiset_iff (S : Configuration sig) (tf : TimestampedFact (GroundFact sig)) :
    tf ∈ S.toMultiset ↔ tf = ⟨GroundFact.time sig, S.globalTime⟩ ∨ tf ∈ S.body := by
  simp [toMultiset]

theorem toMultiset_wellTyped (S : Configuration sig) {tf : TimestampedFact (GroundFact sig)}
    (h : tf ∈ S.toMultiset) : GroundFact.WellTyped sig tf.fact := by
  rcases (S.mem_toMultiset_iff tf).mp h with rfl | hbody
  · exact GroundFact.wellTyped_time sig
  · exact S.body_wellTyped tf hbody

/-- The unique `Time` fact occurs with multiplicity 1 in `S.toMultiset`. -/
theorem count_timePred_toMultiset (S : Configuration sig) [DecidableEq sig.PredSym] :
    (S.toMultiset.filter fun tf => tf.fact.pred = sig.timePred).card = 1 := by
  have hnil : S.body.filter (fun tf => tf.fact.pred = sig.timePred) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro tf htf
    exact S.body_nonTime tf (Multiset.mem_filter.mp htf).1 (Multiset.mem_filter.mp htf).2
  simp [toMultiset, GroundFact.time, hnil]

/-- Apply the Tick rule `Time@T ⟶ Time@(T + 1)` (Equation 1) to configuration `S`. -/
@[expose, simps globalTime body]
def tick (S : Configuration sig) : Configuration sig where
  globalTime := S.globalTime + 1
  body := S.body
  body_nonTime := S.body_nonTime
  body_wellTyped := S.body_wellTyped

@[simp]
theorem card_tick (S : Configuration sig) : S.tick.card = S.card := rfl

/-- Number of non-`Time` facts in `S` with timestamp strictly greater than global time
`S.globalTime`. Used as the progress measure for progressive timed systems (Section 2). -/
@[expose] def futureCount (S : Configuration sig) : ℕ :=
  (S.body.filter fun tf => S.globalTime < tf.time).card

theorem futureCount_eq_card_filter (S : Configuration sig) :
    S.futureCount = (S.body.filter fun tf => S.globalTime < tf.time).card := rfl

theorem futureCount_le_body_card (S : Configuration sig) : S.futureCount ≤ S.body.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

theorem futureCount_lt_card (S : Configuration sig) : S.futureCount < S.card :=
  Nat.lt_succ_of_le S.futureCount_le_body_card

/-- Maximum fact size appearing in configuration `S`. -/
@[expose] def FactSizeBounded (k : ℕ) (S : Configuration sig) : Prop :=
  ∀ tf ∈ S.toMultiset, tf.fact.size ≤ k

/-- All timestamps in `S` are bounded above by `Dmax`. -/
@[expose] def TimestampsBounded (Dmax : ℕ) (S : Configuration sig) : Prop :=
  ∀ tf ∈ S.toMultiset, tf.time ≤ Dmax

/-- Every fact in `S` has timestamp at most `S.globalTime + Dmax` (future-boundedness). -/
@[expose] def FutureBounded (Dmax : ℕ) (S : Configuration sig) : Prop :=
  ∀ tf ∈ S.body, tf.time ≤ S.globalTime + Dmax

theorem TimestampsBounded.futureBounded {Dmax : ℕ} {S : Configuration sig}
    (h : S.TimestampsBounded Dmax) : S.FutureBounded Dmax := fun tf htf =>
  le_trans (h tf ((S.mem_toMultiset_iff tf).mpr (Or.inr htf))) (Nat.le_add_left Dmax S.globalTime)

theorem FutureBounded.tick {Dmax : ℕ} {S : Configuration sig}
    (h : S.FutureBounded Dmax) : S.tick.FutureBounded Dmax := fun tf htf => by
  have := h tf htf
  simp only [Configuration.tick_globalTime]
  omega

end Configuration

/-! ### Time Constraints (Equation 3) -/

/-- Comparison operators in time constraints `T > T' ± N`, `T = T' ± N`, and `T ≥ T' ± N`
(Equation 3, Section 2). Subtraction forms are written additively on the opposite side to avoid
`ℕ` truncation (`T > T' - N` as `T + N > T'`, `T = T' - N` as `T + N = T'`). -/
inductive ConstraintOp : Type where
  /-- `T₁ > T₂ + N`. -/
  | gtAdd
  /-- `T₁ + N > T₂` (representing `T₁ > T₂ - N` over `ℤ`). -/
  | gtSub
  /-- `T₁ = T₂ + N`. -/
  | eqAdd
  /-- `T₁ + N = T₂` (representing `T₁ = T₂ - N` over `ℤ`). -/
  | eqSub
  /-- `T₁ ≥ T₂ + N` (disjunction of `gtAdd` and `eqAdd`). -/
  | geAdd
  /-- `T₁ + N ≥ T₂` (disjunction of `gtSub` and `eqSub`). -/
  | geSub
  deriving DecidableEq

/-- A time constraint comparing two time variables with a natural-number offset `N`. -/
@[ext]
structure TimeConstraint (TVar : Type) : Type where
  /-- Left-hand time variable `T`. -/
  lhs : TVar
  /-- Right-hand time variable `T'`. -/
  rhs : TVar
  /-- Comparison operator. -/
  op : ConstraintOp
  /-- Natural-number offset `N`. -/
  offset : ℕ
  deriving DecidableEq

namespace TimeConstraint

/-- Evaluate a time constraint under a natural-number time valuation `τ`. -/
@[expose] def eval {TVar : Type} (τ : TVar → ℕ) (c : TimeConstraint TVar) : Prop :=
  match c.op with
  | .gtAdd => τ c.lhs > τ c.rhs + c.offset
  | .gtSub => τ c.lhs + c.offset > τ c.rhs
  | .eqAdd => τ c.lhs = τ c.rhs + c.offset
  | .eqSub => τ c.lhs + c.offset = τ c.rhs
  | .geAdd => τ c.lhs ≥ τ c.rhs + c.offset
  | .geSub => τ c.lhs + c.offset ≥ τ c.rhs

instance {TVar : Type} (τ : TVar → ℕ) (c : TimeConstraint TVar) : Decidable (c.eval τ) := by
  unfold eval
  cases c.op <;> infer_instance

/-- Boolean evaluation of a time constraint under a natural-number time valuation `τ`. -/
@[expose] def evalBool {TVar : Type} (τ : TVar → ℕ) (c : TimeConstraint TVar) : Bool :=
  decide (c.eval τ)

theorem evalBool_eq_true_iff {TVar : Type} (τ : TVar → ℕ) (c : TimeConstraint TVar) :
    c.evalBool τ = true ↔ c.eval τ :=
  decide_eq_true_iff

/-- `T ≥ T' + N` is the disjunction of `T > T' + N` and `T = T' + N` (Section 2). -/
theorem eval_geAdd_iff {TVar : Type} (τ : TVar → ℕ) (t₁ t₂ : TVar) (N : ℕ) :
    (⟨t₁, t₂, .geAdd, N⟩ : TimeConstraint TVar).eval τ ↔
      (⟨t₁, t₂, .gtAdd, N⟩ : TimeConstraint TVar).eval τ ∨
        (⟨t₁, t₂, .eqAdd, N⟩ : TimeConstraint TVar).eval τ := by
  simp only [eval]
  omega

/-- `T ≥ T' - N` is the disjunction of `T > T' - N` and `T = T' - N` (Section 2). -/
theorem eval_geSub_iff {TVar : Type} (τ : TVar → ℕ) (t₁ t₂ : TVar) (N : ℕ) :
    (⟨t₁, t₂, .geSub, N⟩ : TimeConstraint TVar).eval τ ↔
      (⟨t₁, t₂, .gtSub, N⟩ : TimeConstraint TVar).eval τ ∨
        (⟨t₁, t₂, .eqSub, N⟩ : TimeConstraint TVar).eval τ := by
  simp only [eval]
  omega

@[simp]
theorem eval_gtAdd {TVar : Type} (τ : TVar → ℕ) (l r : TVar) (d : ℕ) :
    (⟨l, r, .gtAdd, d⟩ : TimeConstraint TVar).eval τ ↔ τ l > τ r + d := Iff.rfl

@[simp]
theorem eval_gtSub {TVar : Type} (τ : TVar → ℕ) (l r : TVar) (d : ℕ) :
    (⟨l, r, .gtSub, d⟩ : TimeConstraint TVar).eval τ ↔ τ l + d > τ r := Iff.rfl

@[simp]
theorem eval_eqAdd {TVar : Type} (τ : TVar → ℕ) (l r : TVar) (d : ℕ) :
    (⟨l, r, .eqAdd, d⟩ : TimeConstraint TVar).eval τ ↔ τ l = τ r + d := Iff.rfl

@[simp]
theorem eval_eqSub {TVar : Type} (τ : TVar → ℕ) (l r : TVar) (d : ℕ) :
    (⟨l, r, .eqSub, d⟩ : TimeConstraint TVar).eval τ ↔ τ l + d = τ r := Iff.rfl

@[simp]
theorem eval_geAdd {TVar : Type} (τ : TVar → ℕ) (l r : TVar) (d : ℕ) :
    (⟨l, r, .geAdd, d⟩ : TimeConstraint TVar).eval τ ↔ τ l ≥ τ r + d := Iff.rfl

@[simp]
theorem eval_geSub {TVar : Type} (τ : TVar → ℕ) (l r : TVar) (d : ℕ) :
    (⟨l, r, .geSub, d⟩ : TimeConstraint TVar).eval τ ↔ τ l + d ≥ τ r := Iff.rfl

/-- The constraint `T ≥ T'` (i.e., `T ≥ T' + 0`). -/
@[expose, simps] def ge {TVar : Type} (t₁ t₂ : TVar) : TimeConstraint TVar :=
  ⟨t₁, t₂, .geAdd, 0⟩

@[simp]
theorem eval_ge {TVar : Type} (τ : TVar → ℕ) (t₁ t₂ : TVar) :
    (ge t₁ t₂).eval τ ↔ τ t₂ ≤ τ t₁ := by
  simp [ge, eval]

/-- Evaluating a constraint only depends on the valuation at `c.lhs` and `c.rhs`. -/
theorem eval_congr {TVar : Type} {τ₁ τ₂ : TVar → ℕ} {c : TimeConstraint TVar}
    (hl : τ₁ c.lhs = τ₂ c.lhs) (hr : τ₁ c.rhs = τ₂ c.rhs) :
    c.eval τ₁ ↔ c.eval τ₂ := by
  unfold eval
  cases c.op <;> simp only [hl, hr]

/-- Rewrite `c.eval τ` as evaluating the canonical two-variable Boolean constraint on
`τ c.lhs` and `τ c.rhs`. -/
theorem eval_iff_bool {TVar : Type} (τ : TVar → ℕ) (c : TimeConstraint TVar) :
    c.eval τ ↔ (⟨true, false, c.op, c.offset⟩ : TimeConstraint Bool).eval
      (fun x => if x then τ c.lhs else τ c.rhs) := by
  cases hop : c.op <;> simp [eval, hop]

end TimeConstraint

/-! ### Instantaneous Rules and Timed MSR Systems (Definitions 1–3) -/

/-- An instantaneous rewrite rule (Equation 2, Section 2):
`Time@T, W, F₁@T₁', ..., Fₙ@Tₙ' | C ⟶ Time@T, W, Q₁@(T + D₁), ..., Qₘ@(T + Dₘ)`.
First-order variables and time variables are indexed by `ℕ`. -/
structure InstantaneousRule (sig : TypedSignature) : Type where
  /-- Sort assignment for first-order variables in the rule. -/
  varSort : ℕ → sig.SortSym
  /-- Time variable `T` bound to `Time@T`. -/
  timeVar : ℕ
  /-- Preserved context facts `W = W₁@T₁, ..., Wₚ@Tₚ` (non-`Time`). -/
  preserved : List (PatternFact sig × ℕ)
  /-- Consumed facts `F₁@T₁', ..., Fₙ@Tₙ'` (non-`Time`). -/
  consumed : List (PatternFact sig × ℕ)
  /-- Created facts `Q₁@(T + D₁), ..., Qₘ@(T + Dₘ)` storing `(Qⱼ, Dⱼ)` (non-`Time`). -/
  created : List (PatternFact sig × ℕ)
  /-- Guard constraints `C` over the precondition time variables. -/
  guard : List (TimeConstraint ℕ)
  /-- Preserved facts are non-`Time` and well-typed. -/
  preserved_valid : ∀ p ∈ preserved,
    p.1.pred ≠ sig.timePred ∧ PatternFact.WellTyped sig varSort p.1
  /-- Consumed facts are non-`Time` and well-typed. -/
  consumed_valid : ∀ p ∈ consumed,
    p.1.pred ≠ sig.timePred ∧ PatternFact.WellTyped sig varSort p.1
  /-- Created facts are non-`Time` and well-typed. -/
  created_valid : ∀ p ∈ created,
    p.1.pred ≠ sig.timePred ∧ PatternFact.WellTyped sig varSort p.1
  /-- Every time variable in the guard appears in the rule's precondition. -/
  guard_vars_bound : ∀ c ∈ guard,
    (c.lhs = timeVar ∨ (∃ p ∈ preserved, p.2 = c.lhs) ∨ (∃ p ∈ consumed, p.2 = c.lhs)) ∧
    (c.rhs = timeVar ∨ (∃ p ∈ preserved, p.2 = c.rhs) ∨ (∃ p ∈ consumed, p.2 = c.rhs))

namespace InstantaneousRule

variable {sig : TypedSignature}

/-- Instantiate a list of `(PatternFact, timeVar)` pairs under `(σ, τ)`. -/
@[expose] def instPre (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (l : List (PatternFact sig × ℕ)) : List (TimestampedFact (GroundFact sig)) :=
  l.map fun p => ⟨p.1.subst σ, τ p.2⟩

@[simp]
theorem instPre_nil (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ) :
    instPre σ τ ([] : List (PatternFact sig × ℕ)) = [] := rfl

@[simp]
theorem instPre_cons (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (p : PatternFact sig × ℕ) (l : List (PatternFact sig × ℕ)) :
    instPre σ τ (p :: l) = ⟨p.1.subst σ, τ p.2⟩ :: instPre σ τ l := rfl

@[simp]
theorem instPre_append (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (l₁ l₂ : List (PatternFact sig × ℕ)) :
    instPre σ τ (l₁ ++ l₂) = instPre σ τ l₁ ++ instPre σ τ l₂ := List.map_append

@[simp]
theorem length_instPre (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (l : List (PatternFact sig × ℕ)) : (instPre σ τ l).length = l.length := List.length_map _

theorem instPre_map {α : Type*} (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (f : α → PatternFact sig × ℕ) (l : List α) :
    instPre σ τ (l.map f) = l.map (fun x => ⟨(f x).1.subst σ, τ (f x).2⟩) := List.map_map

@[simp]
theorem getElem_instPre (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (l : List (PatternFact sig × ℕ)) (i : ℕ) (hi : i < (instPre σ τ l).length) :
    (instPre σ τ l)[i]'hi =
      ⟨(l[i]'(by simpa using hi)).1.subst σ, τ (l[i]'(by simpa using hi)).2⟩ :=
  List.getElem_map _

theorem mem_instPre_iff (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (l : List (PatternFact sig × ℕ)) (tf : TimestampedFact (GroundFact sig)) :
    tf ∈ instPre σ τ l ↔ ∃ p ∈ l, ⟨p.1.subst σ, τ p.2⟩ = tf := List.mem_map

/-- Instantiate the created facts `Qⱼ@(T + Dⱼ)` under `(σ, T)`. -/
@[expose] def instCreated (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ)
    (l : List (PatternFact sig × ℕ)) : List (TimestampedFact (GroundFact sig)) :=
  l.map fun p => ⟨p.1.subst σ, T + p.2⟩

@[simp]
theorem instCreated_nil (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ) :
    instCreated σ T ([] : List (PatternFact sig × ℕ)) = [] := rfl

@[simp]
theorem instCreated_cons (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ)
    (p : PatternFact sig × ℕ) (l : List (PatternFact sig × ℕ)) :
    instCreated σ T (p :: l) = ⟨p.1.subst σ, T + p.2⟩ :: instCreated σ T l := rfl

@[simp]
theorem instCreated_append (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ)
    (l₁ l₂ : List (PatternFact sig × ℕ)) :
    instCreated σ T (l₁ ++ l₂) = instCreated σ T l₁ ++ instCreated σ T l₂ := List.map_append

@[simp]
theorem length_instCreated (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ)
    (l : List (PatternFact sig × ℕ)) : (instCreated σ T l).length = l.length := List.length_map _

@[simp]
theorem getElem_instCreated (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ)
    (l : List (PatternFact sig × ℕ)) (i : ℕ) (hi : i < (instCreated σ T l).length) :
    (instCreated σ T l)[i]'hi =
      ⟨(l[i]'(by simpa using hi)).1.subst σ, T + (l[i]'(by simpa using hi)).2⟩ :=
  List.getElem_map _

theorem mem_instCreated_iff (σ : ℕ → GroundTerm sig.FunSym) (T : ℕ)
    (l : List (PatternFact sig × ℕ)) (tf : TimestampedFact (GroundFact sig)) :
    tf ∈ instCreated σ T l ↔ ∃ p ∈ l, ⟨p.1.subst σ, T + p.2⟩ = tf := List.mem_map

/-- One-step application of instantaneous rule `r` rewriting `S` to `S'`: there exist a well-typed
ground substitution `σ`, a time valuation `τ`, and a remaining multiset `rest` such that
`S.body = consumed(σ, τ) + rest`, `preserved(σ, τ) ≤ rest`, `τ r.timeVar = S.globalTime`, all
guard constraints hold, and `S'.body = rest + created(σ, S.globalTime)`. -/
@[expose] def AppliesTo (r : InstantaneousRule sig) (S S' : Configuration sig) : Prop :=
  ∃ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
    (rest : Multiset (TimestampedFact (GroundFact sig))),
    (∀ i, GroundTerm.WellTyped sig (σ i) (r.varSort i)) ∧
    τ r.timeVar = S.globalTime ∧
    (∀ c ∈ r.guard, c.eval τ) ∧
    Multiset.ofList (instPre σ τ r.preserved) ≤ rest ∧
    S.body = Multiset.ofList (instPre σ τ r.consumed) + rest ∧
    S'.globalTime = S.globalTime ∧
    S'.body = rest + Multiset.ofList (instCreated σ S.globalTime r.created)

/-- A rule `r` is enabled at configuration `S` if some successor `S'` satisfies `r.AppliesTo S S'`.
-/
@[expose] def EnabledAt (r : InstantaneousRule sig) (S : Configuration sig) : Prop :=
  ∃ S', r.AppliesTo S S'

/-- Constructing the successor configuration whenever a rule match exists. -/
theorem enabledAt_iff (r : InstantaneousRule sig) (S : Configuration sig) :
    r.EnabledAt S ↔
      ∃ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ)
        (rest : Multiset (TimestampedFact (GroundFact sig))),
        (∀ i, GroundTerm.WellTyped sig (σ i) (r.varSort i)) ∧
        τ r.timeVar = S.globalTime ∧
        (∀ c ∈ r.guard, c.eval τ) ∧
        Multiset.ofList (instPre σ τ r.preserved) ≤ rest ∧
        S.body = Multiset.ofList (instPre σ τ r.consumed) + rest := by
  constructor
  · rintro ⟨S', σ, τ, rest, hσ, hT, hguard, hpres, hbody, -, -⟩
    exact ⟨σ, τ, rest, hσ, hT, hguard, hpres, hbody⟩
  · rintro ⟨σ, τ, rest, hσ, hT, hguard, hpres, hbody⟩
    have hnonTime : ∀ tf ∈ rest + Multiset.ofList (instCreated σ S.globalTime r.created),
        tf.fact.pred ≠ sig.timePred := by
      intro tf htf
      rcases Multiset.mem_add.mp htf with hrem | hnew
      · exact S.body_nonTime tf (hbody ▸ Multiset.mem_add.mpr (Or.inr hrem))
      · rw [Multiset.mem_coe] at hnew
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnew
        exact (r.created_valid p hp).1
    have hwt : ∀ tf ∈ rest + Multiset.ofList (instCreated σ S.globalTime r.created),
        GroundFact.WellTyped sig tf.fact := by
      intro tf htf
      rcases Multiset.mem_add.mp htf with hrem | hnew
      · exact S.body_wellTyped tf (hbody ▸ Multiset.mem_add.mpr (Or.inr hrem))
      · rw [Multiset.mem_coe] at hnew
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnew
        exact (r.created_valid p hp).2.subst hσ
    exact ⟨⟨S.globalTime, rest + Multiset.ofList (instCreated σ S.globalTime r.created),
        hnonTime, hwt⟩, σ, τ, rest, hσ, hT, hguard, hpres, hbody, rfl, rfl⟩

/-- All numeric constants (`Dⱼ` offsets and guard offsets) in `r` are bounded by `Dmax`. -/
@[expose] def OffsetsBounded (Dmax : ℕ) (r : InstantaneousRule sig) : Prop :=
  (∀ p ∈ r.created, p.2 ≤ Dmax) ∧ (∀ c ∈ r.guard, c.offset ≤ Dmax)

theorem AppliesTo.futureBounded {Dmax : ℕ} {r : InstantaneousRule sig} {S S' : Configuration sig}
    (hr : r.OffsetsBounded Dmax) (hS : S.FutureBounded Dmax) (hstep : r.AppliesTo S S') :
    S'.FutureBounded Dmax := by
  obtain ⟨σ, τ, rest, -, -, -, -, hbody, hT', hbody'⟩ := hstep
  intro tf htf
  rw [hbody'] at htf
  rw [hT']
  rcases Multiset.mem_add.mp htf with hrem | hnew
  · exact hS tf (hbody ▸ Multiset.mem_add.mpr (Or.inr hrem))
  · rw [Multiset.mem_coe] at hnew
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnew
    exact Nat.add_le_add_left (hr.1 p hp) S.globalTime

end InstantaneousRule

/-- A Timed Multiset Rewriting (MSR) system `A` (Definition 1, Section 2): a set of instantaneous
rules together with the built-in Tick rule `Time@T ⟶ Time@(T + 1)`. -/
structure TimedMSR (sig : TypedSignature) : Type where
  /-- Set of instantaneous rewrite rules. -/
  rules : Set (InstantaneousRule sig)

namespace TimedMSR

variable {sig : TypedSignature}

/-- **Definition 2 (`def:balanced`, Section 2)**: a timed MSR `A` is *balanced* if every
instantaneous rule `r ∈ A` creates the same number of facts as it consumes. -/
@[expose] def IsBalanced (A : TimedMSR sig) : Prop :=
  ∀ r ∈ A.rules, r.consumed.length = r.created.length

/-- **Definition 3 (`def:progressing`, Section 2)**: a timed MSR `A` is *progressive* (a PTS) if
`A` is balanced and for every instantaneous rule `r ∈ A`:
1. `r` creates at least one fact with timestamp strictly greater than global time (`Dⱼ ≥ 1`);
2. `r`'s guard contains `T ≥ Tᵢ'` for every consumed fact `Fᵢ@Tᵢ'`. -/
@[expose] def IsProgressive (A : TimedMSR sig) : Prop :=
  A.IsBalanced ∧ ∀ r ∈ A.rules,
    (∃ q ∈ r.created, 1 ≤ q.2) ∧
    (∀ f ∈ r.consumed, TimeConstraint.ge r.timeVar f.2 ∈ r.guard)

/-- All numeric constants appearing in rules of `A` are bounded by `Dmax`. -/
@[expose] def OffsetsBounded (Dmax : ℕ) (A : TimedMSR sig) : Prop :=
  ∀ r ∈ A.rules, r.OffsetsBounded Dmax

/-- Whether some instantaneous rule of `A` is enabled at `S`. -/
@[expose] def SomeInstEnabled (A : TimedMSR sig) (S : Configuration sig) : Prop :=
  ∃ r ∈ A.rules, r.EnabledAt S

theorem someInstEnabled_iff (A : TimedMSR sig) (S : Configuration sig) :
    A.SomeInstEnabled S ↔ ∃ r ∈ A.rules, r.EnabledAt S := Iff.rfl

/-- One-step transition relation `S ⟶ S'` of a timed MSR `A` (instantaneous rule or Tick). -/
@[expose] def Step (A : TimedMSR sig) (S S' : Configuration sig) : Prop :=
  S' = S.tick ∨ ∃ r ∈ A.rules, r.AppliesTo S S'

/-- One-step transition relation under **lazy time sampling** (Definition 5, Section 4):
instantaneous rules have priority over Tick, so Tick may be applied at `S` only when no
instantaneous rule of `A` is enabled at `S`. -/
@[expose] def LazyStep (A : TimedMSR sig) (S S' : Configuration sig) : Prop :=
  (∃ r ∈ A.rules, r.AppliesTo S S') ∨ (¬ A.SomeInstEnabled S ∧ S' = S.tick)

theorem LazyStep.toStep {A : TimedMSR sig} {S S' : Configuration sig} (h : A.LazyStep S S') :
    A.Step S S' := by
  rcases h with hinst | ⟨-, htick⟩
  · exact Or.inr hinst
  · exact Or.inl htick

/-- In any timed MSR step, global time either stays unchanged (instantaneous rule) or increases
by 1 (Tick). -/
theorem Step.globalTime_eq_or_succ {A : TimedMSR sig} {S S' : Configuration sig}
    (h : A.Step S S') : S'.globalTime = S.globalTime ∨ S'.globalTime = S.globalTime + 1 := by
  rcases h with rfl | ⟨r, -, -, -, -, -, -, -, -, -, hT, -⟩
  · exact Or.inr rfl
  · exact Or.inl hT

/-- A step is a Tick transition if and only if global time strictly increases. -/
theorem Step.tick_iff_globalTime_gt {A : TimedMSR sig} {S S' : Configuration sig}
    (h : A.Step S S') : S' = S.tick ↔ S.globalTime < S'.globalTime := by
  constructor
  · rintro rfl; exact Nat.lt_succ_self _
  · intro hlt
    rcases h with rfl | ⟨r, -, -, -, -, -, -, -, -, -, hT, -⟩
    · rfl
    · omega

/-- A step is an instantaneous transition if and only if global time does not change. -/
theorem Step.inst_iff_globalTime_eq {A : TimedMSR sig} {S S' : Configuration sig}
    (h : A.Step S S') : (∃ r ∈ A.rules, r.AppliesTo S S') ↔ S'.globalTime = S.globalTime := by
  constructor
  · rintro ⟨r, -, -, -, -, -, -, -, -, -, hT, -⟩; exact hT
  · intro heq
    rcases h with rfl | hinst
    · simp only [Configuration.tick_globalTime] at heq; omega
    · exact hinst

/-- Every configuration has at least one outgoing lazy-time-sampling step (seriality): either some
instantaneous rule is enabled, or Tick is enabled. -/
theorem lazyStep_serial (A : TimedMSR sig) (S : Configuration sig) :
    ∃ S', A.LazyStep S S' := by
  classical
  by_cases h : A.SomeInstEnabled S
  · obtain ⟨r, hr, S', hS'⟩ := h
    exact ⟨S', Or.inl ⟨r, hr, hS'⟩⟩
  · exact ⟨S.tick, Or.inr ⟨h, rfl⟩⟩

theorem Step.futureBounded {Dmax : ℕ} {A : TimedMSR sig} {S S' : Configuration sig}
    (hA : A.OffsetsBounded Dmax) (hS : S.FutureBounded Dmax) (hstep : A.Step S S') :
    S'.FutureBounded Dmax := by
  rcases hstep with rfl | ⟨r, hr, hrap⟩
  · exact hS.tick
  · exact hrap.futureBounded (hA r hr) hS

end TimedMSR

/-! ### Critical Configuration Specifications (Section 4) -/

/-- A single critical pattern `⟨{F₁@T₁, ..., Fₚ@Tₚ}, C⟩` in a critical configuration specification
(Section 4). Unlike instantaneous rule bodies, patterns here may mention `Time@T`. -/
structure CriticalPattern (sig : TypedSignature) : Type where
  /-- Sort assignment for first-order variables in the pattern. -/
  varSort : ℕ → sig.SortSym
  /-- Timestamped pattern facts `F₁@T₁, ..., Fₚ@Tₚ`. -/
  facts : List (PatternFact sig × ℕ)
  /-- Time constraints over the time variables appearing in `facts`. -/
  guard : List (TimeConstraint ℕ)
  /-- Every fact in `facts` is well-typed. -/
  facts_wellTyped : ∀ p ∈ facts, PatternFact.WellTyped sig varSort p.1
  /-- Every time variable in `guard` appears in `facts`. -/
  guard_vars_bound : ∀ c ∈ guard,
    (∃ p ∈ facts, p.2 = c.lhs) ∧ (∃ p ∈ facts, p.2 = c.rhs)

/-- A critical configuration specification `CS` (Section 4): a set of critical patterns. -/
structure CriticalSpec (sig : TypedSignature) : Type where
  /-- Set of critical patterns. -/
  patterns : Set (CriticalPattern sig)

namespace CriticalSpec

variable {sig : TypedSignature}

/-- A configuration `S` is *critical* with respect to `CS` if some pattern `⟨P, C⟩ ∈ CS` has a
grounding substitution `(σ, τ)` with `P(σ, τ) ⊆ S.toMultiset` satisfying all constraints in `C`. -/
@[expose] def IsCritical (CS : CriticalSpec sig) (S : Configuration sig) : Prop :=
  ∃ cp ∈ CS.patterns, ∃ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ),
    (∀ i, GroundTerm.WellTyped sig (σ i) (cp.varSort i)) ∧
    (∀ c ∈ cp.guard, c.eval τ) ∧
    Multiset.ofList (InstantaneousRule.instPre σ τ cp.facts) ≤ S.toMultiset

theorem isCritical_iff (CS : CriticalSpec sig) (S : Configuration sig) :
    CS.IsCritical S ↔
      ∃ cp ∈ CS.patterns, ∃ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ),
        (∀ i, GroundTerm.WellTyped sig (σ i) (cp.varSort i)) ∧
        (∀ c ∈ cp.guard, c.eval τ) ∧
        Multiset.ofList (InstantaneousRule.instPre σ τ cp.facts) ≤ S.toMultiset := Iff.rfl

/-- All numeric offsets in critical constraints of `CS` are bounded by `Dmax`. -/
@[expose] def OffsetsBounded (Dmax : ℕ) (CS : CriticalSpec sig) : Prop :=
  ∀ cp ∈ CS.patterns, ∀ c ∈ cp.guard, c.offset ≤ Dmax

end CriticalSpec

/-! ### Traces, Compliance, Realizability, and Survivability (Definitions 4–7) -/

/-- A finite trace `S₀ ⟶ S₁ ⟶ ... ⟶ S_L` of length `L` (meaning `L` transitions and `L + 1`
configurations) in a timed MSR `A` starting from `S₀`. -/
structure FiniteTrace {sig : TypedSignature} (A : TimedMSR sig) (S₀ : Configuration sig) (L : ℕ) :
    Type where
  /-- Sequence of `L + 1` configurations. -/
  cfg : Fin (L + 1) → Configuration sig
  /-- The trace starts at `S₀`. -/
  start_eq : cfg 0 = S₀
  /-- Each consecutive pair is a valid step of `A`. -/
  step_valid : ∀ i : Fin L, A.Step (cfg i.castSucc) (cfg i.succ)

/-- An infinite trace `S₀ ⟶ S₁ ⟶ S₂ ⟶ ...` of a timed MSR `A` starting from `S₀`. -/
structure InfTrace {sig : TypedSignature} (A : TimedMSR sig) (S₀ : Configuration sig) : Type where
  /-- Infinite sequence of configurations. -/
  cfg : ℕ → Configuration sig
  /-- The trace starts at `S₀`. -/
  start_eq : cfg 0 = S₀
  /-- Each consecutive pair is a valid step of `A`. -/
  step_valid : ∀ i : ℕ, A.Step (cfg i) (cfg (i + 1))

namespace FiniteTrace

variable {sig : TypedSignature} {A : TimedMSR sig} {S₀ : Configuration sig} {L : ℕ}

/-- **Definition 4 (Section 4)**: a finite trace is *compliant* for `CS` if none of its
configurations is critical. -/
@[expose] def IsCompliant (CS : CriticalSpec sig) (P : FiniteTrace A S₀ L) : Prop :=
  ∀ i : Fin (L + 1), ¬ CS.IsCritical (P.cfg i)

/-- **Definition 5 (Section 4)**: a finite trace uses *lazy time sampling* if every step satisfies
`LazyStep`. -/
@[expose] def IsLazy (P : FiniteTrace A S₀ L) : Prop :=
  ∀ i : Fin L, A.LazyStep (P.cfg i.castSucc) (P.cfg i.succ)

/-- Number of Tick transitions occurring in the finite trace `P`. -/
@[expose] def tickCount (P : FiniteTrace A S₀ L) : ℕ :=
  ((List.finRange L).filter fun i =>
    decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime)).length

@[simp]
theorem tickCount_zero (P : FiniteTrace A S₀ 0) : P.tickCount = 0 := rfl

theorem tickCount_eq_card_filter (P : FiniteTrace A S₀ L) :
    P.tickCount = ((List.finRange L).filter fun i =>
      decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime)).length := rfl

/-- Global time is monotonically non-decreasing along any finite trace. -/
theorem globalTime_mono (P : FiniteTrace A S₀ L) :
    Monotone fun i : Fin (L + 1) => (P.cfg i).globalTime := by
  intro i j hij
  have haux : ∀ d (h : i.val + d ≤ L),
      (P.cfg i).globalTime ≤ (P.cfg ⟨i.val + d, Nat.lt_succ_of_le h⟩).globalTime := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h
      have hm := ih (by omega)
      have hstep := P.step_valid ⟨i.val + d, by omega⟩
      rcases hstep.globalTime_eq_or_succ with heq | hsucc
      · exact hm.trans (by simpa [Fin.castSucc, Fin.succ, Nat.add_assoc] using le_of_eq heq.symm)
      · simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc] at hsucc
        exact hm.trans (by omega)
  have hj : j = ⟨i.val + (j.val - i.val), Nat.lt_succ_of_le (by omega)⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hj]
  exact haux (j.val - i.val) (by omega)

/-- The number of Tick steps in a finite trace equals the net advance of global time
`S_L.globalTime - S₀.globalTime`. -/
theorem tickCount_eq_time_diff (P : FiniteTrace A S₀ L) :
    P.tickCount = (P.cfg (Fin.last L)).globalTime - S₀.globalTime := by
  have hle : ∀ n (hn : n ≤ L),
      ((List.range n).filter fun k =>
        if hk : k < L then
          decide ((P.cfg ⟨k, by omega⟩).globalTime < (P.cfg ⟨k + 1, by omega⟩).globalTime)
        else false).length =
      (P.cfg ⟨n, by omega⟩).globalTime - S₀.globalTime := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [P.start_eq]
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
      have hnlt : n < L := by omega
      have hmono : S₀.globalTime ≤ (P.cfg ⟨n, by omega⟩).globalTime := by
        simpa [P.start_eq] using P.globalTime_mono (Fin.zero_le _)
      have hstep := P.step_valid ⟨n, hnlt⟩
      simp only [List.filter_cons, List.filter_nil, dite_eq_left hnlt]
      rcases hstep.globalTime_eq_or_succ with heq | hsucc
      · simp only [Fin.castSucc_mk, Fin.succ_mk] at heq
        simp [heq]
      · simp only [Fin.castSucc_mk, Fin.succ_mk] at hsucc
        simp [hsucc]
        omega
  have hspec := hle L le_rfl
  rw [show (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L from rfl] at hspec
  rw [← hspec]
  unfold tickCount
  have hmap : List.finRange L = (List.range L).pmap (fun k hk => ⟨k, hk⟩)
      (fun _ hk => List.mem_range.mp hk) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [hmap]
  have haux : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < L),
      ((l.pmap (fun k hk => (⟨k, hk⟩ : Fin L)) hl).filter fun i =>
        decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime)).length =
      (l.filter fun k =>
        if hk : k < L then
          decide ((P.cfg ⟨k, by omega⟩).globalTime < (P.cfg ⟨k + 1, by omega⟩).globalTime)
        else false).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons k ks ih =>
      intro hl
      have hk : k < L := hl k (by simp)
      have hks : ∀ x ∈ ks, x < L := fun x hx => hl x (by simp [hx])
      simp only [List.pmap, List.filter_cons, dite_eq_left hk, Fin.castSucc_mk, Fin.succ_mk]
      split <;> simp [ih hks]
  exact haux (List.range L) (fun _ hk => List.mem_range.mp hk)

/-- The last configuration's global time equals `S₀.globalTime + P.tickCount`. -/
theorem last_globalTime_eq (P : FiniteTrace A S₀ L) :
    (P.cfg (Fin.last L)).globalTime = S₀.globalTime + P.tickCount := by
  have hmono : S₀.globalTime ≤ (P.cfg (Fin.last L)).globalTime := by
    simpa [P.start_eq] using P.globalTime_mono (Fin.zero_le _)
  rw [P.tickCount_eq_time_diff]
  omega

/-- Every configuration in a finite trace starting from a future-bounded configuration remains
future-bounded. -/
theorem futureBounded {Dmax : ℕ} (hA : A.OffsetsBounded Dmax) (hS₀ : S₀.FutureBounded Dmax)
    (P : FiniteTrace A S₀ L) : ∀ i : Fin (L + 1), (P.cfg i).FutureBounded Dmax := by
  intro ⟨i, hi⟩
  induction i with
  | zero => simpa [P.start_eq] using hS₀
  | succ i ih =>
    have hstep := P.step_valid ⟨i, by omega⟩
    exact hstep.futureBounded hA (ih (by omega))

/-- Take a prefix of length `L' ≤ L` of a finite trace. -/
@[expose, simps cfg]
def take (P : FiniteTrace A S₀ L) (L' : ℕ) (hL' : L' ≤ L) : FiniteTrace A S₀ L' where
  cfg i := P.cfg ⟨i.val, by omega⟩
  start_eq := P.start_eq
  step_valid i := P.step_valid ⟨i.val, by omega⟩

theorem IsLazy.take {P : FiniteTrace A S₀ L} (hP : P.IsLazy) (L' : ℕ) (hL' : L' ≤ L) :
    (P.take L' hL').IsLazy := fun i => hP ⟨i.val, by omega⟩

theorem IsCompliant.take {CS : CriticalSpec sig} {P : FiniteTrace A S₀ L}
    (hP : P.IsCompliant CS) (L' : ℕ) (hL' : L' ≤ L) :
    (P.take L' hL').IsCompliant CS := fun i => hP ⟨i.val, by omega⟩

end FiniteTrace

namespace InfTrace

variable {sig : TypedSignature} {A : TimedMSR sig} {S₀ : Configuration sig}

/-- **Definition 4 (Section 4)**: an infinite trace is *compliant* for `CS` if none of its
configurations is critical. -/
@[expose] def IsCompliant (CS : CriticalSpec sig) (P : InfTrace A S₀) : Prop :=
  ∀ i : ℕ, ¬ CS.IsCritical (P.cfg i)

/-- **Definition 5 (Section 4)**: an infinite trace uses *lazy time sampling* if every step
satisfies `LazyStep`. -/
@[expose] def IsLazy (P : InfTrace A S₀) : Prop :=
  ∀ i : ℕ, A.LazyStep (P.cfg i) (P.cfg (i + 1))

/-- Global time tends to infinity along an infinite trace `P`. -/
@[expose] def TimeTendsToInfty (P : InfTrace A S₀) : Prop :=
  Filter.Tendsto (fun i => (P.cfg i).globalTime) Filter.atTop Filter.atTop

theorem timeTendsToInfty_iff (P : InfTrace A S₀) :
    P.TimeTendsToInfty ↔
      Filter.Tendsto (fun i => (P.cfg i).globalTime) Filter.atTop Filter.atTop := Iff.rfl

/-- Global time is monotonically non-decreasing along any infinite trace. -/
theorem globalTime_mono (P : InfTrace A S₀) :
    Monotone fun i : ℕ => (P.cfg i).globalTime := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases (P.step_valid i).globalTime_eq_or_succ with heq | hsucc <;> omega

/-- Extract the prefix of length `L` from an infinite trace. -/
@[expose, simps cfg]
def prefixTrace (P : InfTrace A S₀) (L : ℕ) : FiniteTrace A S₀ L where
  cfg i := P.cfg i.val
  start_eq := P.start_eq
  step_valid i := P.step_valid i.val

theorem IsLazy.prefixTrace {P : InfTrace A S₀} (hP : P.IsLazy) (L : ℕ) :
    (P.prefixTrace L).IsLazy := fun i => hP i.val

theorem IsCompliant.prefixTrace {CS : CriticalSpec sig} {P : InfTrace A S₀}
    (hP : P.IsCompliant CS) (L : ℕ) : (P.prefixTrace L).IsCompliant CS := fun i => hP i.val

theorem futureBounded {Dmax : ℕ} (hA : A.OffsetsBounded Dmax) (hS₀ : S₀.FutureBounded Dmax)
    (P : InfTrace A S₀) : ∀ i : ℕ, (P.cfg i).FutureBounded Dmax := by
  intro i
  induction i with
  | zero => simpa [P.start_eq] using hS₀
  | succ i ih => exact (P.step_valid i).futureBounded hA ih

end InfTrace

/-! ### Verification Problems: Realizability and Survivability (Definitions 6–7) -/

/-- **Definition 6 (`def:feasibility`, unbounded)**: `A` is *realizable* with respect to lazy
time sampling, critical specification `CS`, and initial configuration `S₀` if there exists a
compliant lazy infinite trace starting from `S₀` in which global time tends to infinity. -/
@[expose] def Realizable {sig : TypedSignature} (A : TimedMSR sig) (CS : CriticalSpec sig)
    (S₀ : Configuration sig) : Prop :=
  ∃ P : InfTrace A S₀, P.IsLazy ∧ P.IsCompliant CS ∧ P.TimeTendsToInfty

/-- **Definition 6 (`def:feasibility`, `n`-time-bounded)**: `A` is *`n`-time-bounded realizable*
with respect to lazy time sampling, `CS`, and `S₀` if there exists a finite compliant lazy trace
starting from `S₀` in which global time advances by exactly `n` time units (equivalently, with
exactly `n` instances of the Tick rule). -/
@[expose] def TimeBoundedRealizable {sig : TypedSignature} (n : ℕ) (A : TimedMSR sig)
    (CS : CriticalSpec sig) (S₀ : Configuration sig) : Prop :=
  ∃ (L : ℕ) (P : FiniteTrace A S₀ L),
    P.IsLazy ∧ P.IsCompliant CS ∧ P.tickCount = n

theorem timeBoundedRealizable_iff {sig : TypedSignature} (n : ℕ) (A : TimedMSR sig)
    (CS : CriticalSpec sig) (S₀ : Configuration sig) :
    TimeBoundedRealizable n A CS S₀ ↔
      ∃ (L : ℕ) (P : FiniteTrace A S₀ L), P.IsLazy ∧ P.IsCompliant CS ∧ P.tickCount = n :=
  Iff.rfl

/-- **Definition 7 (`def:survivabilty`, unbounded)**: `A` satisfies *survivability* with respect
to lazy time sampling, `CS`, and `S₀` if `A` is realizable and every infinite lazy trace starting
from `S₀` is compliant and has global time tending to infinity. -/
@[expose] def Survivable {sig : TypedSignature} (A : TimedMSR sig) (CS : CriticalSpec sig)
    (S₀ : Configuration sig) : Prop :=
  Realizable A CS S₀ ∧
    ∀ P : InfTrace A S₀, P.IsLazy → P.IsCompliant CS ∧ P.TimeTendsToInfty

/-- **Definition 7 (`def:survivabilty`, `n`-time-bounded)**: `A` satisfies *`n`-time-bounded
survivability* with respect to lazy time sampling, `CS`, and `S₀` if `A` is `n`-time-bounded
realizable and every finite lazy trace starting from `S₀` with exactly `n` Tick transitions is
compliant. -/
@[expose] def TimeBoundedSurvivable {sig : TypedSignature} (n : ℕ) (A : TimedMSR sig)
    (CS : CriticalSpec sig) (S₀ : Configuration sig) : Prop :=
  TimeBoundedRealizable n A CS S₀ ∧
    ∀ (L : ℕ) (P : FiniteTrace A S₀ L), P.IsLazy → P.tickCount = n → P.IsCompliant CS

end Papers.arxiv_1606_07886
