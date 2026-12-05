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

public import Papers.arxiv_1606_07886.StateBound
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Defs.LinearOrder

/-!
# Concrete Ground Progressive Timed Systems and Raw Delta-Configurations

This module defines the concrete finite-description ground progressive timed system (PTS) model
`GroundPTSInstance`, its canonical embedding into the general first-order semantics of `Defs.lean`
(`TimedMSR`, `CriticalSpec`, `Configuration`), the concrete decision problems for realizability,
survivability, and time-bounded realizability/survivability, and the non-recursive `RawDeltaConfig`
representation with canonical realization and round-trip soundness.

## Main definitions

* `Papers.arxiv_1606_07886.GroundSig`: propositional ground signature with `Time` (`0`) and
  `numPreds` non-`Time` predicates (`1..numPreds`).
* `Papers.arxiv_1606_07886.GroundRule`, `Papers.arxiv_1606_07886.GroundCritPattern`,
  `Papers.arxiv_1606_07886.GroundPTSInstance`: concrete finite descriptions of progressive
  ground timed MSRs, critical patterns, and verification instances.
* `Papers.arxiv_1606_07886.PTSRealizability`, `Papers.arxiv_1606_07886.PTSSurvivability`,
  `Papers.arxiv_1606_07886.BoundedPTSRealizability`,
  `Papers.arxiv_1606_07886.BoundedPTSSurvivability`,
  `Papers.arxiv_1606_07886.UniformBoundedPTSRealizability`,
  `Papers.arxiv_1606_07886.UniformBoundedPTSSurvivability`: concrete decision problems.
* `Papers.arxiv_1606_07886.RawDeltaConfig`, `Papers.arxiv_1606_07886.sortPairs`,
  `Papers.arxiv_1606_07886.deltaOfPairs`, `Papers.arxiv_1606_07886.realizePairs`,
  `Papers.arxiv_1606_07886.rawValid`, `Papers.arxiv_1606_07886.ofRawDelta`.

## Main results

* `Papers.arxiv_1606_07886.GroundPTSInstance.toTimedMSR_isProgressive`,
  `Papers.arxiv_1606_07886.GroundPTSInstance.toTimedMSR_offsetsBounded`,
  `Papers.arxiv_1606_07886.GroundPTSInstance.toCriticalSpec_offsetsBounded`,
  `Papers.arxiv_1606_07886.GroundPTSInstance.toInitConfig_futureBounded`:
  structural invariants of the canonical embedding.
* `Papers.arxiv_1606_07886.deltaOfPairs_eq_toRawDelta`,
  `Papers.arxiv_1606_07886.toRawDelta_ofRawDelta`:
  projection and round-trip soundness of raw `δ`-configurations.
-/

public section

namespace Papers.arxiv_1606_07886

/-! ### Ground Propositional Signature and Canonical Linear Order -/

/-- Ground signature with `numPreds` non-`Time` 0-ary predicates (`1..numPreds`) and `Time` (`0`).
A single dummy sort and 0-ary constant `()` inhabit `SortSym` and well-typed ground substitutions.
-/
@[expose] def GroundSig (numPreds : ℕ) : TypedSignature where
  SortSym := Unit
  PredSym := Fin (numPreds + 1)
  FunSym := Unit
  predArgSorts _ := []
  funArgSorts _ := []
  funRetSort _ := ()
  timePred := ⟨0, Nat.zero_lt_succ numPreds⟩
  timePred_args := rfl

@[simp] theorem GroundSig_timePred (n : ℕ) :
    (GroundSig n).timePred = ⟨0, Nat.zero_lt_succ n⟩ := rfl

@[simp] theorem GroundSig_predArgSorts (n : ℕ) (p : (GroundSig n).PredSym) :
    (GroundSig n).predArgSorts p = [] := rfl

@[simp] theorem GroundSig_funArgSorts (n : ℕ) (f : (GroundSig n).FunSym) :
    (GroundSig n).funArgSorts f = [] := rfl

@[simp] theorem GroundSig_funRetSort (n : ℕ) (f : (GroundSig n).FunSym) :
    (GroundSig n).funRetSort f = () := rfl

/-- Construct a 0-ary ground fact over `GroundSig n`. -/
@[expose, simps] def groundFactMk (n : ℕ) (p : Fin (n + 1)) : GroundFact (GroundSig n) :=
  ⟨p, []⟩

/-- Construct a 0-ary pattern fact over `GroundSig n`. -/
@[expose, simps] def groundPatMk (n : ℕ) (p : Fin (n + 1)) : PatternFact (GroundSig n) :=
  ⟨p, []⟩

@[simp] theorem groundPatMk_subst (n : ℕ) (p : Fin (n + 1))
    (σ : ℕ → GroundTerm (GroundSig n).FunSym) :
    (groundPatMk n p).subst σ = groundFactMk n p := rfl

@[simp] theorem groundFactMk_wellTyped (n : ℕ) (p : Fin (n + 1)) :
    GroundFact.WellTyped (GroundSig n) (groundFactMk n p) := trivial

@[simp] theorem groundPatMk_wellTyped (n : ℕ) (p : Fin (n + 1))
    (vs : ℕ → (GroundSig n).SortSym) :
    PatternFact.WellTyped (GroundSig n) vs (groundPatMk n p) := trivial

theorem groundFact_time_eq_mk (n : ℕ) :
    GroundFact.time (GroundSig n) = groundFactMk n ⟨0, Nat.zero_lt_succ n⟩ := rfl

/-- Canonical dummy constant `()` for grounding substitutions over `GroundSig n`. -/
@[expose] def groundDummyTerm {n : ℕ} : GroundTerm (GroundSig n).FunSym :=
  .app (show (GroundSig n).FunSym from ()) []

theorem groundDummyTerm_wellTyped (n : ℕ) :
    GroundTerm.WellTyped (GroundSig n) (groundDummyTerm (n := n))
      (show (GroundSig n).SortSym from ()) := by
  simp [groundDummyTerm, GroundTerm.WellTyped, GroundTerm.WellTypedList, GroundSig]

theorem groundFact_args_eq_nil_of_wellTyped {n : ℕ} {F : GroundFact (GroundSig n)}
    (h : GroundFact.WellTyped (GroundSig n) F) : F.args = [] := by
  have hlen := h.length_args
  simp only [GroundSig_predArgSorts, List.length_nil] at hlen
  exact List.eq_nil_of_length_eq_zero hlen

theorem groundFact_eq_mk_of_wellTyped {n : ℕ} {F : GroundFact (GroundSig n)}
    (h : GroundFact.WellTyped (GroundSig n) F) : F = groundFactMk n F.pred :=
  GroundFact.ext rfl (groundFact_args_eq_nil_of_wellTyped h)

theorem groundFact_size_eq_one_of_wellTyped {n : ℕ} {F : GroundFact (GroundSig n)}
    (h : GroundFact.WellTyped (GroundSig n) F) : F.size = 1 := by
  rw [GroundFact.size_eq_succ_sizeList, groundFact_args_eq_nil_of_wellTyped h]
  rfl

theorem groundConfig_factSizeBounded_one {n : ℕ} (S : Configuration (GroundSig n)) :
    S.FactSizeBounded 1 := by
  intro tf htf
  rw [groundFact_size_eq_one_of_wellTyped (S.toMultiset_wellTyped htf)]

mutual
  /-- Balanced-parenthesis preorder encoding of `GroundTerm Unit` into `List Bool`. -/
  @[expose] def encodeUnitTerm : GroundTerm Unit → List Bool
    | .app () args => true :: encodeUnitTerms args ++ [false]

  /-- Concatenated preorder encoding of a list of `GroundTerm Unit`. -/
  @[expose] def encodeUnitTerms : List (GroundTerm Unit) → List Bool
    | [] => []
    | t :: ts => encodeUnitTerm t ++ encodeUnitTerms ts
end

private def parseUnitTerms : ℕ → List Bool → Option (List (GroundTerm Unit) × List Bool)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | _ + 1, false :: rest => some ([], false :: rest)
  | fuel + 1, true :: rest =>
      match parseUnitTerms fuel rest with
      | some (args, false :: rest₁) =>
          match parseUnitTerms fuel rest₁ with
          | some (ts, rest₂) => some (.app () args :: ts, rest₂)
          | none => none
      | _ => none

private theorem parseUnitTerms_encode_list :
    ∀ (fuel : ℕ) (ts : List (GroundTerm Unit)) (rest : List Bool),
      (encodeUnitTerms ts).length + 1 ≤ fuel →
      (rest = [] ∨ ∃ r, rest = false :: r) →
      parseUnitTerms fuel (encodeUnitTerms ts ++ rest) = some (ts, rest) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hf _; omega
  | succ fuel ih =>
    intro ts rest hf hr
    cases ts with
    | nil =>
      rcases hr with rfl | ⟨r, rfl⟩ <;> rfl
    | cons t ts' =>
      cases t with
      | app u args =>
        cases u
        simp only [encodeUnitTerms, encodeUnitTerm, List.cons_append, List.append_assoc,
          List.length_append, List.length_cons, List.length_nil] at hf ⊢
        have h1 := ih args (false :: (encodeUnitTerms ts' ++ rest)) (by omega)
          (Or.inr ⟨encodeUnitTerms ts' ++ rest, rfl⟩)
        have h2 := ih ts' rest (by omega) hr
        change (match parseUnitTerms fuel
            (encodeUnitTerms args ++ false :: (encodeUnitTerms ts' ++ rest)) with
          | some (a, false :: r1) =>
            match parseUnitTerms fuel r1 with
            | some (b, r2) => some (.app () a :: b, r2)
            | none => none
          | _ => none) = some (.app () args :: ts', rest)
        rw [h1]
        dsimp only
        rw [h2]

private theorem encodeUnitTerms_injective : Function.Injective encodeUnitTerms := by
  intro ts₁ ts₂ heq
  let fuel := (encodeUnitTerms ts₁).length + (encodeUnitTerms ts₂).length + 1
  have h1 := parseUnitTerms_encode_list fuel ts₁ [] (by omega) (Or.inl rfl)
  have h2 := parseUnitTerms_encode_list fuel ts₂ [] (by omega) (Or.inl rfl)
  rw [List.append_nil] at h1 h2
  rw [heq] at h1
  have hsome : some (ts₁, ([] : List Bool)) = some (ts₂, []) := h1.symm.trans h2
  exact congrArg Prod.fst (Option.some.inj hsome)

/-- Canonical linear order on `GroundFact (GroundSig n)`, comparing predicate indices first and
breaking ties on ill-typed argument lists via `encodeUnitTerms`. On all well-typed facts,
`F₁ ≤ F₂ ↔ F₁.pred ≤ F₂.pred`. -/
instance instLinearOrderGroundFactGroundSig (n : ℕ) : LinearOrder (GroundFact (GroundSig n)) :=
  LinearOrder.lift'
    (fun F : GroundFact (GroundSig n) => toLex (F.pred.val, encodeUnitTerms F.args))
    fun a b h => by
      have hp : a.pred.val = b.pred.val := congrArg (fun x => (ofLex x).1) h
      have ha : encodeUnitTerms a.args = encodeUnitTerms b.args :=
        congrArg (fun x => (ofLex x).2) h
      exact GroundFact.ext (Fin.ext hp) (encodeUnitTerms_injective ha)

theorem groundFactMk_le_iff {n : ℕ} (p q : Fin (n + 1)) :
    groundFactMk n p ≤ groundFactMk n q ↔ p.val ≤ q.val := by
  change toLex (p.val, encodeUnitTerms []) ≤ toLex (q.val, encodeUnitTerms []) ↔ p.val ≤ q.val
  simp only [Prod.Lex.le_iff, ofLex_toLex, encodeUnitTerms, le_refl, and_true]
  omega

/-! ### Concrete Ground PTS Descriptions and Canonical Semantic Embedding -/

/-- Boolean evaluation of a `TimeConstraint ℕ` on slots `0` (`t0`), `1` (`t1`), `2` (`t2`). -/
@[expose] def evalConstraintBool (c : TimeConstraint ℕ) (t0 t1 t2 : ℕ) : Bool :=
  let a := if decide (c.lhs = 0) then t0 else if decide (c.lhs = 1) then t1 else t2
  let b := if decide (c.rhs = 0) then t0 else if decide (c.rhs = 1) then t1 else t2
  match c.op with
  | .gtAdd => decide (b + c.offset < a)
  | .gtSub => decide (b < a + c.offset)
  | .eqAdd => decide (a = b + c.offset)
  | .eqSub => decide (a + c.offset = b)
  | .geAdd => decide (b + c.offset ≤ a)
  | .geSub => decide (b ≤ a + c.offset)

theorem evalConstraintBool_eq_true_iff (c : TimeConstraint ℕ) (t0 t1 t2 : ℕ)
    (hl : c.lhs ≤ 2) (hr : c.rhs ≤ 2) (τ : ℕ → ℕ)
    (h0 : τ 0 = t0) (h1 : τ 1 = t1) (h2 : τ 2 = t2) :
    evalConstraintBool c t0 t1 t2 = true ↔ c.eval τ := by
  rcases c with ⟨l, r, op, off⟩
  dsimp only at hl hr
  have hva : (if decide (l = 0) then t0 else if decide (l = 1) then t1 else t2) = τ l := by
    by_cases h0' : l = 0
    · simp [h0', h0]
    · by_cases h1' : l = 1
      · simp [h1', h1]
      · have h2' : l = 2 := by omega
        simp [h2', h2]
  have hvb : (if decide (r = 0) then t0 else if decide (r = 1) then t1 else t2) = τ r := by
    by_cases h0' : r = 0
    · simp [h0', h0]
    · by_cases h1' : r = 1
      · simp [h1', h1]
      · have h2' : r = 2 := by omega
        simp [h2', h2]
  unfold evalConstraintBool
  dsimp only
  rw [hva, hvb]
  cases op <;> simp [gt_iff_lt, ge_iff_le]

theorem evalConstraintBool_congr_slot2 (c : TimeConstraint ℕ) (t0 t1 t2 t2' : ℕ)
    (hl : c.lhs ≤ 1) (hr : c.rhs ≤ 1) :
    evalConstraintBool c t0 t1 t2 = evalConstraintBool c t0 t1 t2' := by
  have hcl : c.lhs = 0 ∨ c.lhs = 1 := by omega
  have hcr : c.rhs = 0 ∨ c.rhs = 1 := by omega
  rcases hcl with hcl | hcl <;> rcases hcr with hcr | hcr <;>
    simp [evalConstraintBool, hcl, hcr]

theorem evalConstraintBool_congr_slot0 (c : TimeConstraint ℕ) (t0 t1 t2 t1' t2' : ℕ)
    (hl : c.lhs = 0) (hr : c.rhs = 0) :
    evalConstraintBool c t0 t1 t2 = evalConstraintBool c t0 t1' t2' := by
  simp [evalConstraintBool, hl, hr]

/-- Concrete finite description of a progressive ground instantaneous rule with at most 2
non-`Time` precondition facts (`consumed.length ∈ {1, 2}`, `consumed.length + preserved.length ≤ 2`,
`created.length = consumed.length`, and at least one strictly positive delay). -/
@[ext]
structure GroundRule : Type where
  /-- Non-`Time` predicate IDs (`1..numPreds`) consumed by the rule. -/
  consumed : List ℕ
  /-- Non-`Time` predicate IDs (`1..numPreds`) preserved by the rule. -/
  preserved : List ℕ
  /-- Created `(predId, delay)` pairs (`1 ≤ predId ≤ numPreds`, `delay ≤ Dmax`). -/
  created : List (ℕ × ℕ)
  /-- Time constraints over slots `0` (`Time`), `1` (1st matched fact), `2` (2nd matched fact). -/
  guard : List (TimeConstraint ℕ)
  deriving DecidableEq

/-- Concrete finite description of a ground critical-configuration pattern with at most 2
non-`Time` facts (`preds.length ≤ 2`), optionally mentioning `Time` at slot `0`. -/
@[ext]
structure GroundCritPattern : Type where
  /-- Whether `Time@T` is included at slot `0`. -/
  useTime : Bool
  /-- Required non-`Time` predicate IDs (`1..numPreds`), length `≤ 2`. -/
  preds : List ℕ
  /-- Time constraints over matched slots (`0` if `useTime`, and `1..preds.length`). -/
  guard : List (TimeConstraint ℕ)
  deriving DecidableEq

/-- Concrete finite verification instance `(Σ, Dmax, S₀, A, CS)` of a ground progressive timed
system. -/
@[ext]
structure GroundPTSInstance : Type where
  /-- Number of non-`Time` propositional predicates (`1..numPreds`). -/
  numPreds : ℕ
  /-- Numeric bound `Dmax` on all rule delays, constraint offsets, and initial future offsets. -/
  Dmax : ℕ
  /-- Initial global clock timestamp. -/
  initTime : ℕ
  /-- Initial non-`Time` timestamped facts `(predId, timestamp)`. -/
  initFacts : List (ℕ × ℕ)
  /-- Finite list of progressive ground instantaneous rules. -/
  rules : List GroundRule
  /-- Finite list of ground critical-configuration patterns. -/
  crit : List GroundCritPattern
  deriving DecidableEq

/-- Boolean validity check for a `GroundRule` relative to `(numPreds, Dmax)`. Requires the
progressive past/present guard constraints `T ≥ T_i` (`TimeConstraint.ge 0 i`) for every consumed
fact slot `i ∈ 1..consumed.length`. -/
@[expose] def GroundRule.isValid (numPreds Dmax : ℕ) (r : GroundRule) : Bool :=
  let total := r.consumed.length + r.preserved.length
  decide (1 ≤ r.consumed.length) &&
  decide (total ≤ 2) &&
  decide (r.created.length = r.consumed.length) &&
  r.consumed.all (fun p => decide (1 ≤ p) && decide (p ≤ numPreds)) &&
  r.preserved.all (fun p => decide (1 ≤ p) && decide (p ≤ numPreds)) &&
  r.created.all (fun cd =>
    decide (1 ≤ cd.1) && decide (cd.1 ≤ numPreds) && decide (cd.2 ≤ Dmax)) &&
  r.created.any (fun cd => decide (1 ≤ cd.2)) &&
  r.guard.any (fun c => decide (c = TimeConstraint.ge 0 1)) &&
  (decide (r.consumed.length = 1) || r.guard.any (fun c => decide (c = TimeConstraint.ge 0 2))) &&
  r.guard.all (fun c =>
    decide (c.lhs ≤ total) && decide (c.rhs ≤ total) && decide (c.offset ≤ Dmax))

theorem GroundRule.isValid_iff {numPreds Dmax : ℕ} {r : GroundRule} :
    r.isValid numPreds Dmax = true ↔
      (1 ≤ r.consumed.length ∧ r.consumed.length + r.preserved.length ≤ 2) ∧
      r.created.length = r.consumed.length ∧
      (∀ p ∈ r.consumed, 1 ≤ p ∧ p ≤ numPreds) ∧
      (∀ p ∈ r.preserved, 1 ≤ p ∧ p ≤ numPreds) ∧
      (∀ cd ∈ r.created, 1 ≤ cd.1 ∧ cd.1 ≤ numPreds ∧ cd.2 ≤ Dmax) ∧
      (∃ cd ∈ r.created, 1 ≤ cd.2) ∧
      (TimeConstraint.ge 0 1 ∈ r.guard ∧
        (r.consumed.length = 1 ∨ TimeConstraint.ge 0 2 ∈ r.guard)) ∧
      (∀ c ∈ r.guard, c.lhs ≤ r.consumed.length + r.preserved.length ∧
        c.rhs ≤ r.consumed.length + r.preserved.length ∧ c.offset ≤ Dmax) := by
  simp only [GroundRule.isValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, exists_eq_right, and_assoc]

/-- Boolean validity check for a `GroundCritPattern` relative to `(numPreds, Dmax)`. -/
@[expose] def GroundCritPattern.isValid (numPreds Dmax : ℕ) (pat : GroundCritPattern) : Bool :=
  let nP := pat.preds.length
  decide (nP ≤ 2) &&
  pat.preds.all (fun p => decide (1 ≤ p) && decide (p ≤ numPreds)) &&
  pat.guard.all (fun c =>
    (pat.useTime || (decide (1 ≤ c.lhs) && decide (1 ≤ c.rhs))) &&
    decide (c.lhs ≤ nP) && decide (c.rhs ≤ nP) && decide (c.offset ≤ Dmax))

theorem GroundCritPattern.isValid_iff {numPreds Dmax : ℕ} {pat : GroundCritPattern} :
    pat.isValid numPreds Dmax = true ↔
      pat.preds.length ≤ 2 ∧
      (∀ p ∈ pat.preds, 1 ≤ p ∧ p ≤ numPreds) ∧
      (∀ c ∈ pat.guard, (pat.useTime = true ∨ (1 ≤ c.lhs ∧ 1 ≤ c.rhs)) ∧
        c.lhs ≤ pat.preds.length ∧ c.rhs ≤ pat.preds.length ∧ c.offset ≤ Dmax) := by
  simp only [GroundCritPattern.isValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- Boolean validity check for a `GroundPTSInstance`. -/
@[expose] def GroundPTSInstance.isValid (inst : GroundPTSInstance) : Bool :=
  inst.initFacts.all (fun pt =>
    decide (1 ≤ pt.1) && decide (pt.1 ≤ inst.numPreds) &&
    decide (pt.2 ≤ inst.initTime + inst.Dmax)) &&
  inst.rules.all (GroundRule.isValid inst.numPreds inst.Dmax) &&
  inst.crit.all (GroundCritPattern.isValid inst.numPreds inst.Dmax)

theorem GroundPTSInstance.isValid_iff {inst : GroundPTSInstance} :
    inst.isValid = true ↔
      (∀ pt ∈ inst.initFacts, 1 ≤ pt.1 ∧ pt.1 ≤ inst.numPreds ∧
        pt.2 ≤ inst.initTime + inst.Dmax) ∧
      (∀ r ∈ inst.rules, r.isValid inst.numPreds inst.Dmax = true) ∧
      (∀ pat ∈ inst.crit, pat.isValid inst.numPreds inst.Dmax = true) := by
  simp only [GroundPTSInstance.isValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- Canonical `InstantaneousRule (GroundSig numPreds)` corresponding to a valid `GroundRule`. -/
@[expose, simps varSort timeVar preserved consumed created guard]
def GroundRule.toInstRule (numPreds Dmax : ℕ) (r : GroundRule)
    (hr : r.isValid numPreds Dmax = true) : InstantaneousRule (GroundSig numPreds) where
  varSort _ := ()
  timeVar := 0
  preserved := r.preserved.zipIdx.map fun pi =>
    (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
      r.consumed.length + pi.2 + 1)
  consumed := r.consumed.zipIdx.map fun pi =>
    (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
      pi.2 + 1)
  created := r.created.map fun cd =>
    (groundPatMk numPreds ⟨if cd.1 ≤ numPreds then cd.1 else 0, by split_ifs <;> omega⟩,
      cd.2)
  guard := r.guard
  preserved_valid := by
    have hparts := GroundRule.isValid_iff.mp hr
    intro x hx
    rcases List.mem_map.mp hx with ⟨pi, hpi, rfl⟩
    have hmem : pi.1 ∈ r.preserved := by
      rcases List.mem_iff_getElem.mp hpi with ⟨i, hi, heq⟩
      rw [List.length_zipIdx] at hi
      rw [← heq, List.getElem_zipIdx]
      exact List.getElem_mem hi
    have hbd := hparts.2.2.2.1 pi.1 hmem
    refine ⟨?_, groundPatMk_wellTyped _ _ _⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    simp only [groundPatMk_pred, GroundSig_timePred, hbd.2, ↓reduceIte] at hv
    omega
  consumed_valid := by
    have hparts := GroundRule.isValid_iff.mp hr
    intro x hx
    rcases List.mem_map.mp hx with ⟨pi, hpi, rfl⟩
    have hmem : pi.1 ∈ r.consumed := by
      rcases List.mem_iff_getElem.mp hpi with ⟨i, hi, heq⟩
      rw [List.length_zipIdx] at hi
      rw [← heq, List.getElem_zipIdx]
      exact List.getElem_mem hi
    have hbd := hparts.2.2.1 pi.1 hmem
    refine ⟨?_, groundPatMk_wellTyped _ _ _⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    simp only [groundPatMk_pred, GroundSig_timePred, hbd.2, ↓reduceIte] at hv
    omega
  created_valid := by
    have hparts := GroundRule.isValid_iff.mp hr
    intro x hx
    rcases List.mem_map.mp hx with ⟨cd, hcd, rfl⟩
    have hbd := hparts.2.2.2.2.1 cd hcd
    refine ⟨?_, groundPatMk_wellTyped _ _ _⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    simp only [groundPatMk_pred, GroundSig_timePred, hbd.2.1, ↓reduceIte] at hv
    omega
  guard_vars_bound := by
    have hparts := GroundRule.isValid_iff.mp hr
    have hslot : ∀ k ≤ r.consumed.length + r.preserved.length,
        k = 0 ∨
        (∃ p ∈ r.preserved.zipIdx.map (fun pi =>
          (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
            r.consumed.length + pi.2 + 1)), p.2 = k) ∨
        (∃ p ∈ r.consumed.zipIdx.map (fun pi =>
          (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
            pi.2 + 1)), p.2 = k) := by
      intro k hk
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · by_cases hkc : k ≤ r.consumed.length
        · refine Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨(r.consumed[k - 1]'(by omega), k - 1), ?_,
            rfl⟩, by dsimp; omega⟩)
          have hi : k - 1 < r.consumed.zipIdx.length := by rw [List.length_zipIdx]; omega
          have hget : r.consumed.zipIdx[k - 1]'hi = (r.consumed[k - 1]'(by omega), k - 1) := by
            simp [List.getElem_zipIdx]
          rw [← hget]; exact List.getElem_mem hi
        · refine Or.inr (Or.inl ⟨_, List.mem_map.mpr
            ⟨(r.preserved[k - r.consumed.length - 1]'(by omega), k - r.consumed.length - 1),
              ?_, rfl⟩, by dsimp; omega⟩)
          have hi : k - r.consumed.length - 1 < r.preserved.zipIdx.length := by
            rw [List.length_zipIdx]; omega
          have hget : r.preserved.zipIdx[k - r.consumed.length - 1]'hi =
              (r.preserved[k - r.consumed.length - 1]'(by omega),
                k - r.consumed.length - 1) := by
            simp [List.getElem_zipIdx]
          rw [← hget]; exact List.getElem_mem hi
    intro c hc
    have hbd := hparts.2.2.2.2.2.2.2 c hc
    exact ⟨hslot c.lhs hbd.1, hslot c.rhs hbd.2.1⟩

/-- Canonical `CriticalPattern (GroundSig numPreds)` corresponding to a valid `GroundCritPattern`.
-/
@[expose, simps varSort facts guard]
def GroundCritPattern.toCritPattern (numPreds Dmax : ℕ) (pat : GroundCritPattern)
    (hp : pat.isValid numPreds Dmax = true) : CriticalPattern (GroundSig numPreds) where
  varSort _ := ()
  facts := if pat.useTime then
      (groundPatMk numPreds ⟨0, Nat.zero_lt_succ numPreds⟩, 0) ::
        pat.preds.zipIdx.map fun pi =>
          (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
            pi.2 + 1)
    else pat.preds.zipIdx.map fun pi =>
      (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
        pi.2 + 1)
  guard := pat.guard
  facts_wellTyped := by
    intro x hx
    have hargs : x.1.args = [] := by
      cases htu : pat.useTime
      · simp only [htu, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hx
        rcases hx with ⟨pi, -, rfl⟩; rfl
      · simp only [htu, ↓reduceIte, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨pi, -, rfl⟩ <;> rfl
    rw [show x.1 = groundPatMk numPreds x.1.pred from PatternFact.ext rfl hargs]
    exact groundPatMk_wellTyped _ _ _
  guard_vars_bound := by
    have hparts := GroundCritPattern.isValid_iff.mp hp
    let bodyPats : List (PatternFact (GroundSig numPreds) × ℕ) :=
      pat.preds.zipIdx.map fun pi =>
        (groundPatMk numPreds ⟨if pi.1 ≤ numPreds then pi.1 else 0, by split_ifs <;> omega⟩,
          pi.2 + 1)
    have hslot : ∀ k, (pat.useTime = true ∨ 1 ≤ k) → k ≤ pat.preds.length →
        ∃ p ∈ (if pat.useTime then
          (groundPatMk numPreds ⟨0, Nat.zero_lt_succ numPreds⟩, 0) :: bodyPats else bodyPats),
          p.2 = k := by
      intro k hk0 hk
      by_cases hkz : k = 0
      · have ht : pat.useTime = true := by
          rcases hk0 with h | h
          · exact h
          · omega
        simp only [ht, ↓reduceIte]
        exact ⟨_, List.mem_cons_self .., hkz.symm⟩
      · have hmem_b : ∃ p ∈ bodyPats, p.2 = k := by
          refine ⟨_, List.mem_map.mpr ⟨(pat.preds[k - 1]'(by omega), k - 1), ?_, rfl⟩,
            by dsimp; omega⟩
          have hi : k - 1 < pat.preds.zipIdx.length := by rw [List.length_zipIdx]; omega
          have hget : pat.preds.zipIdx[k - 1]'hi = (pat.preds[k - 1]'(by omega), k - 1) := by
            simp [List.getElem_zipIdx]
          rw [← hget]; exact List.getElem_mem hi
        rcases hmem_b with ⟨p, hp, hp2⟩
        cases htu : pat.useTime
        · exact ⟨p, by simp [hp], hp2⟩
        · exact ⟨p, by simp [hp], hp2⟩
    intro c hc
    have hbd := hparts.2.2 c hc
    exact ⟨hslot c.lhs (hbd.1.imp id And.left) hbd.2.1,
      hslot c.rhs (hbd.1.imp id And.right) hbd.2.2.1⟩

/-- Canonical `TimedMSR` associated with a `GroundPTSInstance`. -/
@[expose, simps] def GroundPTSInstance.toTimedMSR (inst : GroundPTSInstance) :
    TimedMSR (GroundSig inst.numPreds) where
  rules := { r' | ∃ r ∈ inst.rules, ∃ hr : r.isValid inst.numPreds inst.Dmax = true,
    r' = r.toInstRule inst.numPreds inst.Dmax hr }

/-- Canonical `CriticalSpec` associated with a `GroundPTSInstance`. -/
@[expose, simps] def GroundPTSInstance.toCriticalSpec (inst : GroundPTSInstance) :
    CriticalSpec (GroundSig inst.numPreds) where
  patterns := { pat' | ∃ pat ∈ inst.crit, ∃ hp : pat.isValid inst.numPreds inst.Dmax = true,
    pat' = pat.toCritPattern inst.numPreds inst.Dmax hp }

/-- Filtered non-`Time` initial body list for `GroundPTSInstance`. -/
@[expose] def GroundPTSInstance.toInitBodyList (inst : GroundPTSInstance) :
    List (TimestampedFact (GroundFact (GroundSig inst.numPreds))) :=
  inst.initFacts.filterMap fun pt =>
    if h : 1 ≤ pt.1 ∧ pt.1 ≤ inst.numPreds then
      some ⟨groundFactMk inst.numPreds ⟨pt.1, by omega⟩, pt.2⟩
    else none

/-- Canonical initial `Configuration` associated with a `GroundPTSInstance`. -/
@[expose, simps globalTime body] def GroundPTSInstance.toInitConfig (inst : GroundPTSInstance) :
    Configuration (GroundSig inst.numPreds) where
  globalTime := inst.initTime
  body := Multiset.ofList inst.toInitBodyList
  body_nonTime := by
    intro tf htf
    rw [Multiset.mem_coe, GroundPTSInstance.toInitBodyList, List.mem_filterMap] at htf
    rcases htf with ⟨pt, -, hsome⟩
    by_cases h : 1 ≤ pt.1 ∧ pt.1 ≤ inst.numPreds
    · rw [dite_eq_left h] at hsome
      injection hsome with heq
      rw [← heq]
      intro hpred
      have hv := congrArg Fin.val hpred
      dsimp only at hv
      simp only [groundFactMk_pred, GroundSig_timePred] at hv
      omega
    · rw [dite_eq_right h] at hsome
      cases hsome
  body_wellTyped := by
    intro tf htf
    rw [Multiset.mem_coe, GroundPTSInstance.toInitBodyList, List.mem_filterMap] at htf
    rcases htf with ⟨pt, -, hsome⟩
    by_cases h : 1 ≤ pt.1 ∧ pt.1 ≤ inst.numPreds
    · rw [dite_eq_left h] at hsome
      injection hsome with heq
      rw [← heq]
      exact groundFactMk_wellTyped _ _
    · rw [dite_eq_right h] at hsome
      cases hsome

theorem GroundPTSInstance.toTimedMSR_isProgressive (inst : GroundPTSInstance) :
    inst.toTimedMSR.IsProgressive := by
  refine ⟨?_, ?_⟩
  · rintro r' ⟨r, -, hr, rfl⟩
    have hparts := GroundRule.isValid_iff.mp hr
    simp [hparts.2.1]
  · rintro r' ⟨r, -, hr, rfl⟩
    have hparts := GroundRule.isValid_iff.mp hr
    obtain ⟨cd, hcd, hpos⟩ := hparts.2.2.2.2.2.1
    refine ⟨⟨⟨groundPatMk inst.numPreds
        ⟨if cd.1 ≤ inst.numPreds then cd.1 else 0, by split_ifs <;> omega⟩, cd.2⟩,
      List.mem_map.mpr ⟨cd, hcd, rfl⟩, hpos⟩, ?_⟩
    intro p hp
    simp only [GroundRule.toInstRule_consumed, GroundRule.toInstRule_guard,
      GroundRule.toInstRule_timeVar, List.mem_map] at hp ⊢
    rcases hp with ⟨pi, hpi, rfl⟩
    rcases List.mem_iff_getElem.mp hpi with ⟨i, hi, heq⟩
    rw [List.length_zipIdx] at hi
    rw [← heq, List.getElem_zipIdx]
    dsimp only
    have htot := hparts.1.2
    have h1 := hparts.2.2.2.2.2.2.1
    by_cases hi0 : i = 0
    · simpa [hi0] using h1.1
    · have hi1 : i = 1 := by omega
      rcases h1.2 with hlen1 | h2
      · omega
      · simpa [hi1] using h2

theorem GroundPTSInstance.toTimedMSR_offsetsBounded (inst : GroundPTSInstance) :
    inst.toTimedMSR.OffsetsBounded inst.Dmax := by
  rintro r' ⟨r, -, hr, rfl⟩
  have hparts := GroundRule.isValid_iff.mp hr
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨cd, hcd, rfl⟩
    exact (hparts.2.2.2.2.1 cd hcd).2.2
  · intro c hc
    exact (hparts.2.2.2.2.2.2.2 c hc).2.2

theorem GroundPTSInstance.toCriticalSpec_offsetsBounded (inst : GroundPTSInstance) :
    inst.toCriticalSpec.OffsetsBounded inst.Dmax := by
  rintro pat' ⟨pat, -, hp, rfl⟩ c hc
  simp only [GroundCritPattern.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  exact (hp.2 c hc).2

theorem GroundPTSInstance.toInitBodyList_eq_map {inst : GroundPTSInstance}
    (hval : inst.isValid = true) :
    inst.toInitBodyList = inst.initFacts.map fun pt =>
      ⟨groundFactMk inst.numPreds ⟨if pt.1 ≤ inst.numPreds then pt.1 else 0,
        by split_ifs <;> omega⟩, pt.2⟩ := by
  simp only [GroundPTSInstance.isValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hval
  have hfacts : ∀ pt ∈ inst.initFacts, 1 ≤ pt.1 ∧ pt.1 ≤ inst.numPreds := fun pt hpt =>
    (hval.1.1 pt hpt).1
  unfold GroundPTSInstance.toInitBodyList
  generalize inst.initFacts = L at hfacts ⊢
  induction L with
  | nil => rfl
  | cons pt rest ih =>
    have hpt := hfacts pt (List.mem_cons_self ..)
    simp only [List.filterMap_cons, List.map_cons]
    rw [dite_eq_left hpt]
    simp only [hpt.2, ↓reduceIte]
    congr 1
    exact ih (fun x hx => hfacts x (List.mem_cons_of_mem _ hx))

theorem GroundPTSInstance.toInitConfig_card {inst : GroundPTSInstance}
    (hval : inst.isValid = true) :
    inst.toInitConfig.card = inst.initFacts.length + 1 := by
  rw [Configuration.card_eq_body_card_succ]
  simp [GroundPTSInstance.toInitConfig_body, GroundPTSInstance.toInitBodyList_eq_map hval]

theorem GroundPTSInstance.toInitConfig_futureBounded {inst : GroundPTSInstance}
    (hval : inst.isValid = true) :
    inst.toInitConfig.FutureBounded inst.Dmax := by
  intro tf htf
  simp only [GroundPTSInstance.isValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hval
  simp only [GroundPTSInstance.toInitConfig, Multiset.mem_coe,
    GroundPTSInstance.toInitBodyList, List.mem_filterMap] at htf
  rcases htf with ⟨pt, hpt, hsome⟩
  by_cases h : 1 ≤ pt.1 ∧ pt.1 ≤ inst.numPreds
  · rw [dite_eq_left h] at hsome
    injection hsome with heq
    rw [← heq]
    exact (hval.1.1 pt hpt).2
  · rw [dite_eq_right h] at hsome
    cases hsome

/-! ### Concrete Decision Problems -/

/-- **PTS Realizability** (Definition 7 / Theorem 1 / Corollary 1): valid ground PTS instances
admitting an infinite compliant lazy trace. -/
@[expose] def PTSRealizability : Set GroundPTSInstance :=
  { inst | inst.isValid = true ∧
    Realizable inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig }

theorem mem_PTSRealizability_iff {inst : GroundPTSInstance} :
    inst ∈ PTSRealizability ↔
      inst.isValid = true ∧ Realizable inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig :=
  Iff.rfl

/-- **PTS Survivability** (Definition 7 / Theorem 2 / Corollary 1): valid ground PTS instances
whose lazy traces are all compliant. -/
@[expose] def PTSSurvivability : Set GroundPTSInstance :=
  { inst | inst.isValid = true ∧
    Survivable inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig }

theorem mem_PTSSurvivability_iff {inst : GroundPTSInstance} :
    inst ∈ PTSSurvivability ↔
      inst.isValid = true ∧ Survivable inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig :=
  Iff.rfl

/-- **Fixed-`n` Time-Bounded PTS Realizability** (Definition 8 / Theorem 3): valid ground PTS
instances admitting a compliant lazy trace with `n` Tick transitions. -/
@[expose] def BoundedPTSRealizability (n : ℕ) : Set GroundPTSInstance :=
  { inst | inst.isValid = true ∧
    TimeBoundedRealizable n inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig }

theorem mem_BoundedPTSRealizability_iff {n : ℕ} {inst : GroundPTSInstance} :
    inst ∈ BoundedPTSRealizability n ↔
      inst.isValid = true ∧
      TimeBoundedRealizable n inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig :=
  Iff.rfl

/-- **Fixed-`n` Time-Bounded PTS Survivability** (Definition 8 / Theorem 4): valid ground PTS
instances whose `n`-tick lazy traces exist and are all compliant. -/
@[expose] def BoundedPTSSurvivability (n : ℕ) : Set GroundPTSInstance :=
  { inst | inst.isValid = true ∧
    TimeBoundedSurvivable n inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig }

theorem mem_BoundedPTSSurvivability_iff {n : ℕ} {inst : GroundPTSInstance} :
    inst ∈ BoundedPTSSurvivability n ↔
      inst.isValid = true ∧
      TimeBoundedSurvivable n inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig :=
  Iff.rfl

/-- **Uniform Time-Bounded PTS Realizability** (with `n` given in unary alongside `inst`). -/
@[expose] def UniformBoundedPTSRealizability : Set (GroundPTSInstance × ℕ) :=
  { p | p.1.isValid = true ∧
    TimeBoundedRealizable p.2 p.1.toTimedMSR p.1.toCriticalSpec p.1.toInitConfig }

theorem mem_UniformBoundedPTSRealizability_iff {p : GroundPTSInstance × ℕ} :
    p ∈ UniformBoundedPTSRealizability ↔
      p.1.isValid = true ∧
      TimeBoundedRealizable p.2 p.1.toTimedMSR p.1.toCriticalSpec p.1.toInitConfig :=
  Iff.rfl

/-- **Uniform Time-Bounded PTS Survivability** (with `n` given in unary alongside `inst`). -/
@[expose] def UniformBoundedPTSSurvivability : Set (GroundPTSInstance × ℕ) :=
  { p | p.1.isValid = true ∧
    TimeBoundedSurvivable p.2 p.1.toTimedMSR p.1.toCriticalSpec p.1.toInitConfig }

theorem mem_UniformBoundedPTSSurvivability_iff {p : GroundPTSInstance × ℕ} :
    p ∈ UniformBoundedPTSSurvivability ↔
      p.1.isValid = true ∧
      TimeBoundedSurvivable p.2 p.1.toTimedMSR p.1.toCriticalSpec p.1.toInitConfig :=
  Iff.rfl

/-! ### Non-Recursive Rank Sorting and Raw Delta-Configurations -/

/-- Unindexed raw `δ`-configuration `(facts, diffs)` where `facts : List ℕ` stores predicate IDs
and `diffs : List (Option ℕ)` stores `some d` for `d ≤ Dmax` and `none` for `∞`. -/
abbrev RawDeltaConfig : Type := List ℕ × List (Option ℕ)

private theorem list_getD_eq_getElem {α : Type} (l : List α) {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Strict lexicographic order on indexed `(predId, timestamp)` pairs, sorting by
`(timestamp, predId, originalIndex)`. -/
@[expose] def indexedPairLt (a b : (ℕ × ℕ) × ℕ) : Bool :=
  decide (a.1.2 < b.1.2) ||
    (decide (a.1.2 = b.1.2) &&
      (decide (a.1.1 < b.1.1) || (decide (a.1.1 = b.1.1) && decide (a.2 < b.2))))

private theorem indexedPairLt_irrefl (a : (ℕ × ℕ) × ℕ) : indexedPairLt a a = false := by
  simp [indexedPairLt]

private theorem indexedPairLt_trans {a b c : (ℕ × ℕ) × ℕ}
    (hab : indexedPairLt a b = true) (hbc : indexedPairLt b c = true) :
    indexedPairLt a c = true := by
  simp only [indexedPairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  omega

private theorem indexedPairLt_trichotomy {a b : (ℕ × ℕ) × ℕ} (hne : a ≠ b) :
    indexedPairLt a b = true ∨ indexedPairLt b a = true := by
  simp only [indexedPairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases a with ⟨⟨p1, t1⟩, i1⟩
  rcases b with ⟨⟨p2, t2⟩, i2⟩
  dsimp only
  have hne' : p1 ≠ p2 ∨ t1 ≠ t2 ∨ i1 ≠ i2 := by
    by_contra h
    push Not at h
    exact hne (by simp [h])
  rcases hne' with h | h | h <;> omega

private theorem list_countP_le_of_imp {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ z, p z = true → q z = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases q a <;> simp <;> omega
    · rw [himp a hp]
      simp only [↓reduceIte]
      omega

private theorem list_countP_lt_of_imp {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ z, p z = true → q z = true) {w : α} (hw : w ∈ l)
    (hp : p w = false) (hq : q w = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => simp at hw
  | cons a t ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hw with rfl | hwt
    · rw [hp, hq]
      have hle := list_countP_le_of_imp (l := t) himp
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hlt := ih hwt
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        cases q a <;> simp <;> omega
      · rw [himp a hpa]
        simp only [↓reduceIte]
        omega

private theorem list_countP_lt_length_of_mem_false {α : Type} {p : α → Bool} {l : List α}
    {w : α} (hw : w ∈ l) (hp : p w = false) : l.countP p < l.length := by
  have h := list_countP_lt_of_imp (q := fun _ => true) (fun _ _ => rfl) hw hp rfl
  simpa [List.countP_true] using h

private theorem nodup_zipIdx {α : Type} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have h2 := congrArg Prod.snd heq
  rw [List.length_zipIdx] at hi hj
  simp only [List.getElem_zipIdx, Nat.zero_add] at h2
  exact Fin.ext h2

/-- Non-recursive rank-based sort of `(predId, timestamp)` pairs by `(timestamp, predId)`. -/
@[expose] def sortPairs (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let indexed := L.zipIdx
  (List.range L.length).map fun k =>
    ((indexed.find? fun x =>
      decide (indexed.countP (fun y => indexedPairLt y x) = k)).getD ((0, 0), 0)).1

theorem length_sortPairs (L : List (ℕ × ℕ)) : (sortPairs L).length = L.length := by
  simp [sortPairs]

theorem sortPairs_perm_and_sorted (L : List (ℕ × ℕ)) :
    (sortPairs L).Perm L ∧
    (sortPairs L).Pairwise fun a b => a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1) := by
  let indexed := L.zipIdx
  let rank : (ℕ × ℕ) × ℕ → ℕ := fun x => indexed.countP (fun y => indexedPairLt y x)
  have hnodup : indexed.Nodup := nodup_zipIdx L
  have hrank_lt : ∀ x ∈ indexed, rank x < L.length := by
    intro x hx
    have hlt := list_countP_lt_length_of_mem_false (p := fun y => indexedPairLt y x) hx
      (indexedPairLt_irrefl x)
    simpa [indexed, rank] using hlt
  have hrank_mono : ∀ {x y}, x ∈ indexed → y ∈ indexed → indexedPairLt x y = true →
      rank x < rank y := by
    intro x y hx _ hxy
    exact list_countP_lt_of_imp (fun z hz => indexedPairLt_trans hz hxy) hx
      (indexedPairLt_irrefl x) hxy
  have hrank_inj : ∀ {x y}, x ∈ indexed → y ∈ indexed → rank x = rank y → x = y := by
    intro x y hx hy heq
    by_contra hne
    rcases indexedPairLt_trichotomy hne with hxy | hyx
    · have := hrank_mono hx hy hxy; omega
    · have := hrank_mono hy hx hyx; omega
  have hnodup_ranks : (indexed.map rank).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro x hx y hy hxy
    exact hrank_inj hx hy hxy
  have hsub_ranks : ∀ k ∈ indexed.map rank, k ∈ List.range L.length := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩
    exact List.mem_range.mpr (hrank_lt x hx)
  have hlen_ranks : (indexed.map rank).length = (List.range L.length).length := by
    simp [indexed]
  have hperm_ranks : (indexed.map rank).Perm (List.range L.length) := by
    have hsub_fin : (indexed.map rank).toFinset ⊆ (List.range L.length).toFinset := by
      intro k hk
      exact List.mem_toFinset.mpr (hsub_ranks k (List.mem_toFinset.mp hk))
    have hcard_eq : (indexed.map rank).toFinset.card = (List.range L.length).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup_ranks,
        List.toFinset_card_of_nodup List.nodup_range, hlen_ranks]
    have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    rw [List.perm_ext_iff_of_nodup hnodup_ranks List.nodup_range]
    intro k
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp hfin_eq k
  let sortedIdx : List ((ℕ × ℕ) × ℕ) :=
    (List.range L.length).map fun k =>
      (indexed.find? fun x => decide (rank x = k)).getD ((0, 0), 0)
  have hfind_spec : ∀ k < L.length,
      ∃ x ∈ indexed, rank x = k ∧
        (indexed.find? fun y => decide (rank y = k)) = some x := by
    intro k hk
    have hmem : k ∈ indexed.map rank := hperm_ranks.mem_iff.mpr (List.mem_range.mpr hk)
    rcases List.mem_map.mp hmem with ⟨x, hx, hrx⟩
    cases hfind : indexed.find? (fun y => decide (rank y = k)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind x hx
      simp [hrx] at hfalse
    | some y =>
      have hy_mem := List.mem_of_find?_eq_some hfind
      have hry : rank y = k :=
        of_decide_eq_true (List.find?_some (p := fun y => decide (rank y = k)) hfind)
      have hyx : y = x := hrank_inj hy_mem hx (hry.trans hrx.symm)
      exact ⟨y, hy_mem, hry, rfl⟩
  have hsortedIdx_get : ∀ (k : ℕ) (hk : k < L.length),
      sortedIdx[k]'(by simp [sortedIdx, hk]) ∈ indexed ∧
        rank (sortedIdx[k]'(by simp [sortedIdx, hk])) = k := by
    intro k hk
    obtain ⟨x, hx, hrx, hfind⟩ := hfind_spec k hk
    have heq : sortedIdx[k]'(by simp [sortedIdx, hk]) = x := by
      simp [sortedIdx, hfind]
    rw [heq]
    exact ⟨hx, hrx⟩
  have hnodup_s : sortedIdx.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < L.length := by simpa [sortedIdx] using hi
    have hj' : j < L.length := by simpa [sortedIdx] using hj
    have hri := (hsortedIdx_get i hi').2
    have hrj := (hsortedIdx_get j hj').2
    have hij : i = j := hri.symm.trans ((congrArg rank heq).trans hrj)
    exact Fin.ext hij
  have hperm_idx : sortedIdx.Perm indexed := by
    rw [List.perm_ext_iff_of_nodup hnodup_s hnodup]
    intro x
    constructor
    · intro hx
      rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
      exact (hsortedIdx_get k (by simpa [sortedIdx] using hk)).1
    · intro hx
      have hk := hrank_lt x hx
      obtain ⟨y, hy, hry, hfind⟩ := hfind_spec (rank x) hk
      have hyx : y = x := hrank_inj hy hx hry
      exact List.mem_map.mpr ⟨rank x, List.mem_range.mpr hk, by simp [hfind, hyx]⟩
  have hsort_eq : sortPairs L = sortedIdx.map Prod.fst := by
    simp [sortPairs, sortedIdx, rank, indexed, List.map_map]
  have hfst_idx : indexed.map Prod.fst = L := by
    apply List.ext_getElem (by simp [indexed])
    intro i hi1 hi2
    simp [indexed]
  refine ⟨?_, ?_⟩
  · rw [hsort_eq, ← hfst_idx]
    exact hperm_idx.map Prod.fst
  · rw [hsort_eq, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < L.length := by simpa [sortedIdx] using hi
    have hj' : j < L.length := by simpa [sortedIdx] using hj
    have hxi := hsortedIdx_get i hi'
    have hxj := hsortedIdx_get j hj'
    have hne : sortedIdx[i]'(by simp [sortedIdx, hi']) ≠
        sortedIdx[j]'(by simp [sortedIdx, hj']) := by
      intro heq
      have := congrArg rank heq
      omega
    have hlt : indexedPairLt (sortedIdx[i]'(by simp [sortedIdx, hi']))
        (sortedIdx[j]'(by simp [sortedIdx, hj'])) = true := by
      rcases indexedPairLt_trichotomy hne with h | h
      · exact h
      · have := hrank_mono hxj.1 hxi.1 h; omega
    simp only [List.getElem_map]
    simp only [indexedPairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
    omega

/-- Compute the `RawDeltaConfig` of a list of `(predId, timestamp)` pairs with threshold `Dmax`. -/
@[expose] def deltaOfPairs (Dmax : ℕ) (L : List (ℕ × ℕ)) : RawDeltaConfig :=
  let s := sortPairs L
  let facts := s.map Prod.fst
  let diffs := (List.range (s.length - 1)).map fun i =>
    let t1 := (s.getD i (0, 0)).2
    let t2 := (s.getD (i + 1) (0, 0)).2
    let d := t2 - t1
    if decide (d ≤ Dmax) then some d else none
  (facts, diffs)

/-- Project a `TruncDiff Dmax` to `Option ℕ`. -/
@[expose] def toRawDiff {Dmax : ℕ} : TruncDiff Dmax → Option ℕ
  | .finite v => some v.val
  | .infty => none

@[simp] theorem toRawDiff_finite {Dmax : ℕ} (v : Fin (Dmax + 1)) :
    toRawDiff (.finite v) = some v.val := rfl

@[simp] theorem toRawDiff_infty {Dmax : ℕ} :
    toRawDiff (Dmax := Dmax) .infty = none := rfl

/-- Project a typed `DeltaConfig (GroundSig n) Dmax` to `RawDeltaConfig`. -/
@[expose] def toRawDelta {n Dmax : ℕ} (W : DeltaConfig (GroundSig n) Dmax) : RawDeltaConfig :=
  (W.facts.map fun F => F.pred.val, W.diffs.map toRawDiff)

@[simp] theorem toRawDelta_fst {n Dmax : ℕ} (W : DeltaConfig (GroundSig n) Dmax) :
    (toRawDelta W).1 = W.facts.map (fun F => F.pred.val) := rfl

@[simp] theorem toRawDelta_snd {n Dmax : ℕ} (W : DeltaConfig (GroundSig n) Dmax) :
    (toRawDelta W).2 = W.diffs.map toRawDiff := rfl

/-- `deltaOfPairs` on any list of `(predId, timestamp)` pairs representing a concrete configuration
`S` equals `toRawDelta (toDeltaConfig Dmax S)`. -/
theorem deltaOfPairs_eq_toRawDelta {n Dmax : ℕ} (S : Configuration (GroundSig n))
    (L : List (ℕ × ℕ))
    (hL_bound : ∀ pt ∈ L, pt.1 ≤ n)
    (hL_mult : Multiset.ofList (L.map fun pt =>
      (⟨groundFactMk n ⟨if pt.1 ≤ n then pt.1 else 0, by split_ifs <;> omega⟩, pt.2⟩ :
        TimestampedFact (GroundFact (GroundSig n)))) = S.toMultiset) :
    deltaOfPairs Dmax L = toRawDelta (toDeltaConfig Dmax S) := by
  obtain ⟨hperm, hpair⟩ := sortPairs_perm_and_sorted L
  let toTF : ℕ × ℕ → TimestampedFact (GroundFact (GroundSig n)) := fun pt =>
    ⟨groundFactMk n ⟨if pt.1 ≤ n then pt.1 else 0, by split_ifs <;> omega⟩, pt.2⟩
  have hS_sort : (sortPairs L).map toTF = sortedFacts S := by
    apply eq_sortedFacts_of_pairwise
    · rw [← hL_mult]
      exact Multiset.coe_eq_coe.mpr (hperm.map toTF)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_map] at hi hj
      simp only [List.getElem_map, toTF, tfLe_iff]
      have hp := List.pairwise_iff_getElem.mp hpair i j hi hj hij
      have hbi : (sortPairs L)[i].1 ≤ n := hL_bound _ (hperm.mem_iff.mp (List.getElem_mem hi))
      have hbj : (sortPairs L)[j].1 ≤ n := hL_bound _ (hperm.mem_iff.mp (List.getElem_mem hj))
      rcases hp with hlt | ⟨heq, hle⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        rw [groundFactMk_le_iff]
        simp [hbi, hbj, hle]
  have hfacts : (sortPairs L).map Prod.fst =
      (sortedFacts S).map (fun tf => tf.fact.pred.val) := by
    rw [← hS_sort, List.map_map]
    refine List.map_congr_left fun pt hpt => ?_
    have hb : pt.1 ≤ n := hL_bound _ (hperm.mem_iff.mp hpt)
    simp [toTF, hb]
  have htimes : (sortPairs L).map Prod.snd = (sortedFacts S).map TimestampedFact.time := by
    rw [← hS_sort, List.map_map]; rfl
  apply Prod.ext
  · simp [deltaOfPairs, List.map_map, hfacts]
  · simp only [deltaOfPairs, toRawDelta_snd, toDeltaConfig_diffs]
    apply List.ext_getElem
    · simp [length_adjDiffs, ← hS_sort]
    · intro i hi1 hi2
      have hi : i < (sortPairs L).length - 1 := by simpa using hi1
      have hi_len : i < (sortPairs L).length := by omega
      have hi1_len : i + 1 < (sortPairs L).length := by omega
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem_adjDiffs]
      have ht1 : ((sortPairs L).getD i (0, 0)).2 =
          ((sortedFacts S).map TimestampedFact.time)[i]'(by simp [← hS_sort, hi_len]) := by
        rw [list_getD_eq_getElem _ _ hi_len]
        have h := congrArg (fun l => l[i]?) htimes
        rw [List.getElem?_eq_getElem (by simp [hi_len]),
          List.getElem?_eq_getElem (by simp [← hS_sort, hi_len]), Option.some.injEq] at h
        simpa using h
      have ht2 : ((sortPairs L).getD (i + 1) (0, 0)).2 =
          ((sortedFacts S).map TimestampedFact.time)[i + 1]'(by simp [← hS_sort, hi1_len]) := by
        rw [list_getD_eq_getElem _ _ hi1_len]
        have h := congrArg (fun l => l[i + 1]?) htimes
        rw [List.getElem?_eq_getElem (by simp [hi1_len]),
          List.getElem?_eq_getElem (by simp [← hS_sort, hi1_len]), Option.some.injEq] at h
        simpa using h
      rw [ht1, ht2]
      simp only [List.getElem_map]
      by_cases hle :
          ((sortedFacts S)[i + 1]'(by rw [← hS_sort, List.length_map]; exact hi1_len)).time -
          ((sortedFacts S)[i]'(by rw [← hS_sort, List.length_map]; exact hi_len)).time ≤ Dmax
      · rw [TruncDiff.ofNatSub_of_le hle]
        simp [hle]
      · rw [TruncDiff.ofNatSub_of_gt (by omega)]
        simp [hle]

/-- Step increment assigned to a raw truncated difference when realizing concrete timestamps:
`some d ↦ d`, `none ↦ Dmax + 1`. -/
@[expose] def diffStep (Dmax : ℕ) (d : Option ℕ) : ℕ :=
  d.getD (Dmax + 1)

@[simp] theorem diffStep_some (Dmax d : ℕ) : diffStep Dmax (some d) = d := rfl

@[simp] theorem diffStep_none (Dmax : ℕ) : diffStep Dmax none = Dmax + 1 := rfl

/-- Concrete `(predId, timestamp)` pairs realizing a `RawDeltaConfig` with timestamps equal to the
prefix sums of `diffStep inst.Dmax`. -/
@[expose] def realizePairs (inst : GroundPTSInstance) (W : RawDeltaConfig) : List (ℕ × ℕ) :=
  let dList := W.2.map (diffStep inst.Dmax)
  (List.range W.1.length).map fun k =>
    (W.1.getD k 0, (dList.take k).sum)

@[simp] theorem length_realizePairs (inst : GroundPTSInstance) (W : RawDeltaConfig) :
    (realizePairs inst W).length = W.1.length := by
  simp [realizePairs]

theorem getElem_realizePairs (inst : GroundPTSInstance) (W : RawDeltaConfig)
    {k : ℕ} (hk : k < (realizePairs inst W).length) :
    (realizePairs inst W)[k] =
      (W.1.getD k 0, ((W.2.map (diffStep inst.Dmax)).take k).sum) := by
  simp [realizePairs]

theorem mem_realizePairs_iff (inst : GroundPTSInstance) (W : RawDeltaConfig) (pt : ℕ × ℕ) :
    pt ∈ realizePairs inst W ↔
      ∃ k < W.1.length, (W.1.getD k 0, ((W.2.map (diffStep inst.Dmax)).take k).sum) = pt := by
  simp [realizePairs]

theorem realizePairs_eq_map (inst : GroundPTSInstance) (W : RawDeltaConfig) :
    realizePairs inst W =
      (List.range W.1.length).map fun k =>
        (W.1.getD k 0, ((W.2.map (diffStep inst.Dmax)).take k).sum) := rfl

/-- Boolean validity check for a `RawDeltaConfig` of `inst`: exact cardinality `m = |initFacts|+1`,
predicate bounds `≤ numPreds`, unique `Time` (`0`), diff bounds `≤ Dmax`, zero-diff monotonicity
(`W.2[i] = some 0 → W.1[i] ≤ W.1[i+1]`), and future-boundedness after `Time`. -/
@[expose] def rawValid (inst : GroundPTSInstance) (W : RawDeltaConfig) : Bool :=
  let m := inst.initFacts.length + 1
  decide (W.1.length = m) &&
  decide (W.2.length = inst.initFacts.length) &&
  W.1.all (fun p => decide (p ≤ inst.numPreds)) &&
  decide (W.1.countP (fun p => decide (p = 0)) = 1) &&
  W.2.all (fun d => d.isNone || decide (d.getD 0 ≤ inst.Dmax)) &&
  (List.range inst.initFacts.length).all (fun i =>
    !decide (W.2.getD i none = some 0) ||
      decide (W.1.getD i 0 ≤ W.1.getD (i + 1) 0)) &&
  decide (((W.2.drop (W.1.idxOf 0)).map (diffStep inst.Dmax)).sum ≤ inst.Dmax)

theorem rawValid_iff {inst : GroundPTSInstance} {W : RawDeltaConfig} :
    rawValid inst W = true ↔
      W.1.length = inst.initFacts.length + 1 ∧
      W.2.length = inst.initFacts.length ∧
      (∀ p ∈ W.1, p ≤ inst.numPreds) ∧
      W.1.countP (fun p => decide (p = 0)) = 1 ∧
      (∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ inst.Dmax) ∧
      (∀ i < inst.initFacts.length,
        W.2.getD i none ≠ some 0 ∨ W.1.getD i 0 ≤ W.1.getD (i + 1) 0) ∧
      ((W.2.drop (W.1.idxOf 0)).map (diffStep inst.Dmax)).sum ≤ inst.Dmax := by
  simp only [rawValid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range, and_assoc]

/-- Lift a valid `RawDeltaConfig` back to `DeltaConfig (GroundSig inst.numPreds) inst.Dmax`. -/
@[expose] def ofRawDelta (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) : DeltaConfig (GroundSig inst.numPreds) inst.Dmax :=
  have hlen : W.1.length = inst.initFacts.length + 1 ∧ W.2.length = inst.initFacts.length := by
    have h := rawValid_iff.mp hW
    exact ⟨h.1, h.2.1⟩
  { facts := W.1.map fun p =>
      groundFactMk inst.numPreds ⟨if p ≤ inst.numPreds then p else 0, by split_ifs <;> omega⟩
    diffs := W.2.map fun d =>
      match d with
      | none => .infty
      | some v => if h : v ≤ inst.Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty
    len_diffs := by simp [hlen.1, hlen.2] }

@[simp] theorem ofRawDelta_facts (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) :
    (ofRawDelta inst W hW).facts = W.1.map fun p =>
      groundFactMk inst.numPreds ⟨if p ≤ inst.numPreds then p else 0, by split_ifs <;> omega⟩ := rfl

@[simp] theorem ofRawDelta_diffs (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) :
    (ofRawDelta inst W hW).diffs = W.2.map fun d =>
      match d with
      | none => .infty
      | some v => if h : v ≤ inst.Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty := rfl

theorem toRawDelta_ofRawDelta (inst : GroundPTSInstance) (W : RawDeltaConfig)
    (hW : rawValid inst W = true) :
    toRawDelta (ofRawDelta inst W hW) = W := by
  have hW' := rawValid_iff.mp hW
  have hp : ∀ p ∈ W.1, p ≤ inst.numPreds := hW'.2.2.1
  have hd : ∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ inst.Dmax := hW'.2.2.2.2.1
  apply Prod.ext
  · simp only [toRawDelta_fst, ofRawDelta_facts, List.map_map]
    conv_rhs => rw [← List.map_id W.1]
    refine List.map_congr_left fun p hpm => ?_
    simp [hp p hpm]
  · simp only [toRawDelta_snd, ofRawDelta_diffs, List.map_map]
    conv_rhs => rw [← List.map_id W.2]
    refine List.map_congr_left fun d hdm => ?_
    cases d with
    | none => rfl
    | some v =>
      rcases hd (some v) hdm with h | h
      · simp at h
      · simp only [Option.getD_some] at h
        simp [h]

end Papers.arxiv_1606_07886
