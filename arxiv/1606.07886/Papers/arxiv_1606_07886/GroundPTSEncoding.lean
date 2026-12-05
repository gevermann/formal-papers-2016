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

public import Papers.arxiv_1606_07886.ComplexityEngine
public import Papers.arxiv_1606_07886.GroundPTSSound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Binary Encodings and Polynomial-Time Certificates for Ground Progressive Timed Systems

This module equips `GroundPTSInstance`, `GroundRule`, `GroundCritPattern`, `TimeConstraint ℕ`,
and `RawDeltaConfig` with explicit binary bitstring encodings, certifies polynomial-time
computability of every validity, criticality, and lazy-transition checker via `CslibFrontier`,
and proves the encoding-length (`rawBound`) and state-space cardinality (`rawDepth`) bounds
used by `GroundPTSComplexity.lean` and the hardness reductions.

## Main definitions

* `Papers.arxiv_1606_07886.encConstraintOp`, `encTimeConstraint`, `encGroundRule`,
  `encGroundCritPattern`, `encGroundPTSInstance`: canonical binary bitstring encodings.
* `Papers.arxiv_1606_07886.encRawDelta`, `decRawDelta`: binary bitstring encoding and total
  polynomial-time decoder for `RawDeltaConfig`.
* `Papers.arxiv_1606_07886.rawBound`, `rawDepth`: polynomial-time unary bounds on valid
  `RawDeltaConfig` bit-lengths and on `log₂(numDeltaConfigs)`.

## Main results

* `Papers.arxiv_1606_07886.computableInPolyTime_inst_isValid`,
  `computableInPolyTime_rawInit`, `computableInPolyTime_rawValid`,
  `computableInPolyTime_rawCritical`, `computableInPolyTime_rawLazyStepWith`,
  `computableInPolyTime_rawLazyStep`, `computableInPolyTime_rawBound`,
  `computableInPolyTime_rawDepth`: polynomial-time certificates for all ground PTS checkers.
* `Papers.arxiv_1606_07886.length_encRawDelta_le_rawBound`: encoding-length upper bound.
* `Papers.arxiv_1606_07886.numDeltaConfigs_le_two_pow_rawDepth`: state-space bound via Lemma 1.
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Explicit Binary Encodings and Polynomial-Time Constructors -/

/-- Canonical 3-bit encoding of `ConstraintOp`. -/
def encConstraintOp : ConstraintOp ↪ List Bool where
  toFun
    | .gtAdd => [false, false, false]
    | .gtSub => [false, false, true]
    | .eqAdd => [false, true, false]
    | .eqSub => [false, true, true]
    | .geAdd => [true, false, false]
    | .geSub => [true, false, true]
  inj' := by intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Canonical binary encoding of `TimeConstraint ℕ`. -/
def encTimeConstraint : TimeConstraint ℕ ↪ List Bool :=
  let toTup : TimeConstraint ℕ ↪ ConstraintOp × ℕ × ℕ × ℕ :=
    { toFun := fun c => (c.op, c.lhs, c.rhs, c.offset)
      inj' := fun a b h => by
        cases a; cases b
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl }
  toTup.trans (encPair encConstraintOp (encPair encNat (encPair encNat encNat)))

/-- Canonical binary encoding of `GroundRule`. -/
def encGroundRule : GroundRule ↪ List Bool :=
  let toTup : GroundRule ↪ List ℕ × List ℕ × List (ℕ × ℕ) × List (TimeConstraint ℕ) :=
    { toFun := fun r => (r.consumed, r.preserved, r.created, r.guard)
      inj' := fun a b h => by
        cases a; cases b
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl }
  toTup.trans (encPair (encList encNat)
    (encPair (encList encNat)
      (encPair (encList (encPair encNat encNat)) (encList encTimeConstraint))))

/-- Canonical binary encoding of `GroundCritPattern`. -/
def encGroundCritPattern : GroundCritPattern ↪ List Bool :=
  let toTup : GroundCritPattern ↪ Bool × List ℕ × List (TimeConstraint ℕ) :=
    { toFun := fun p => (p.useTime, p.preds, p.guard)
      inj' := fun a b h => by
        cases a; cases b
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; rfl }
  toTup.trans (encPair encBool (encPair (encList encNat) (encList encTimeConstraint)))

/-- Canonical binary encoding of `GroundPTSInstance`. -/
def encGroundPTSInstance : GroundPTSInstance ↪ List Bool :=
  let toTup : GroundPTSInstance ↪
      ℕ × ℕ × ℕ × List (ℕ × ℕ) × List GroundRule × List GroundCritPattern :=
    { toFun := fun i => (i.numPreds, i.Dmax, i.initTime, i.initFacts, i.rules, i.crit)
      inj' := fun a b h => by
        cases a; cases b
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl }
  toTup.trans (encPair encNat
    (encPair encNat
      (encPair encNat
        (encPair (encList (encPair encNat encNat))
          (encPair (encList encGroundRule) (encList encGroundCritPattern))))))

/-- Canonical binary encoding of `RawDeltaConfig`. -/
@[expose] def encRawDelta : RawDeltaConfig ↪ List Bool :=
  encPair (encList encNat) (encList (encOption encNat))

/-- Total polynomial-time decoder for `encRawDelta`. -/
@[expose] def decRawDelta : Decoder encRawDelta :=
  Decoder.pair (Decoder.list Decoder.nat) (Decoder.list (Decoder.option Decoder.nat))

/-- Polynomial-time constructor for `TimeConstraint ℕ`. -/
theorem computableInPolyTime_mkTimeConstraint {α : Type} {enc : α ↪ List Bool}
    {op : α → ConstraintOp} {lhs rhs offset : α → ℕ}
    (hop : ComputableInPolyTime op enc encConstraintOp)
    (hlhs : ComputableInPolyTime lhs enc encNat)
    (hrhs : ComputableInPolyTime rhs enc encNat)
    (hoff : ComputableInPolyTime offset enc encNat) :
    ComputableInPolyTime
      (fun x => ({ op := op x, lhs := lhs x, rhs := rhs x, offset := offset x } : TimeConstraint ℕ))
      enc encTimeConstraint :=
  (hop.prod (hlhs.prod (hrhs.prod hoff))).of_enc_eq fun _ => rfl

/-- Polynomial-time constructor for `GroundRule`. -/
theorem computableInPolyTime_mkGroundRule {α : Type} {enc : α ↪ List Bool}
    {cons pres : α → List ℕ} {cr : α → List (ℕ × ℕ)} {g : α → List (TimeConstraint ℕ)}
    (hcons : ComputableInPolyTime cons enc (encList encNat))
    (hpres : ComputableInPolyTime pres enc (encList encNat))
    (hcr : ComputableInPolyTime cr enc (encList (encPair encNat encNat)))
    (hg : ComputableInPolyTime g enc (encList encTimeConstraint)) :
    ComputableInPolyTime (fun x => GroundRule.mk (cons x) (pres x) (cr x) (g x))
      enc encGroundRule :=
  (hcons.prod (hpres.prod (hcr.prod hg))).of_enc_eq fun _ => rfl

/-- Polynomial-time constructor for `GroundCritPattern`. -/
theorem computableInPolyTime_mkGroundCritPattern {α : Type} {enc : α ↪ List Bool}
    {u : α → Bool} {ps : α → List ℕ} {g : α → List (TimeConstraint ℕ)}
    (hu : ComputableInPolyTime u enc encBool)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encTimeConstraint)) :
    ComputableInPolyTime (fun x => GroundCritPattern.mk (u x) (ps x) (g x))
      enc encGroundCritPattern :=
  (hu.prod (hps.prod hg)).of_enc_eq fun _ => rfl

/-- Polynomial-time constructor for `GroundPTSInstance`. -/
theorem computableInPolyTime_mkGroundPTSInstance {α : Type} {enc : α ↪ List Bool}
    {np dm it : α → ℕ} {ifac : α → List (ℕ × ℕ)} {rs : α → List GroundRule}
    {cs : α → List GroundCritPattern}
    (hnp : ComputableInPolyTime np enc encNat)
    (hdm : ComputableInPolyTime dm enc encNat)
    (hit : ComputableInPolyTime it enc encNat)
    (hif : ComputableInPolyTime ifac enc (encList (encPair encNat encNat)))
    (hrs : ComputableInPolyTime rs enc (encList encGroundRule))
    (hcs : ComputableInPolyTime cs enc (encList encGroundCritPattern)) :
    ComputableInPolyTime
      (fun x => GroundPTSInstance.mk (np x) (dm x) (it x) (ifac x) (rs x) (cs x))
      enc encGroundPTSInstance :=
  (hnp.prod (hdm.prod (hit.prod (hif.prod (hrs.prod hcs))))).of_enc_eq fun _ => rfl

/-- Polynomial-time projection of `GroundPTSInstance.initFacts`. -/
theorem computableInPolyTime_inst_initFacts :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.initFacts)
      encGroundPTSInstance (encList (encPair encNat encNat)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    (of_eq (encIn := encGroundPTSInstance)
      (encOut := encPair encNat (encPair encNat (encPair encNat
        (encPair (encList (encPair encNat encNat))
          (encPair (encList encGroundRule) (encList encGroundCritPattern))))))
      fun _ => rfl))))

/-! ### Local `fun_prop` Projection and Helper Rules -/

private theorem poly_tc_tuple :
    ComputableInPolyTime (fun c : TimeConstraint ℕ => (c.op, c.lhs, c.rhs, c.offset))
      encTimeConstraint (encPair encConstraintOp (encPair encNat (encPair encNat encNat))) :=
  of_eq fun _ => rfl

@[local fun_prop]
private theorem poly_tc_op :
    ComputableInPolyTime (fun c : TimeConstraint ℕ => c.op) encTimeConstraint encConstraintOp :=
  (fst _ _).comp poly_tc_tuple

@[local fun_prop]
private theorem poly_tc_lhs :
    ComputableInPolyTime (fun c : TimeConstraint ℕ => c.lhs) encTimeConstraint encNat :=
  (fst _ _).comp ((snd _ _).comp poly_tc_tuple)

@[local fun_prop]
private theorem poly_tc_rhs :
    ComputableInPolyTime (fun c : TimeConstraint ℕ => c.rhs) encTimeConstraint encNat :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp poly_tc_tuple))

@[local fun_prop]
private theorem poly_tc_offset :
    ComputableInPolyTime (fun c : TimeConstraint ℕ => c.offset) encTimeConstraint encNat :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp poly_tc_tuple))

private theorem poly_rule_tuple :
    ComputableInPolyTime (fun r : GroundRule => (r.consumed, r.preserved, r.created, r.guard))
      encGroundRule (encPair (encList encNat)
        (encPair (encList encNat)
          (encPair (encList (encPair encNat encNat)) (encList encTimeConstraint)))) :=
  of_eq fun _ => rfl

@[local fun_prop]
private theorem poly_rule_consumed :
    ComputableInPolyTime (fun r : GroundRule => r.consumed) encGroundRule (encList encNat) :=
  (fst _ _).comp poly_rule_tuple

@[local fun_prop]
private theorem poly_rule_preserved :
    ComputableInPolyTime (fun r : GroundRule => r.preserved) encGroundRule (encList encNat) :=
  (fst _ _).comp ((snd _ _).comp poly_rule_tuple)

@[local fun_prop]
private theorem poly_rule_created :
    ComputableInPolyTime (fun r : GroundRule => r.created)
      encGroundRule (encList (encPair encNat encNat)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp poly_rule_tuple))

@[local fun_prop]
private theorem poly_rule_guard :
    ComputableInPolyTime (fun r : GroundRule => r.guard)
      encGroundRule (encList encTimeConstraint) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp poly_rule_tuple))

private theorem poly_pat_tuple :
    ComputableInPolyTime (fun p : GroundCritPattern => (p.useTime, p.preds, p.guard))
      encGroundCritPattern
      (encPair encBool (encPair (encList encNat) (encList encTimeConstraint))) :=
  of_eq fun _ => rfl

@[local fun_prop]
private theorem poly_pat_useTime :
    ComputableInPolyTime (fun p : GroundCritPattern => p.useTime) encGroundCritPattern encBool :=
  (fst _ _).comp poly_pat_tuple

@[local fun_prop]
private theorem poly_pat_preds :
    ComputableInPolyTime (fun p : GroundCritPattern => p.preds)
      encGroundCritPattern (encList encNat) :=
  (fst _ _).comp ((snd _ _).comp poly_pat_tuple)

@[local fun_prop]
private theorem poly_pat_guard :
    ComputableInPolyTime (fun p : GroundCritPattern => p.guard)
      encGroundCritPattern (encList encTimeConstraint) :=
  (snd _ _).comp ((snd _ _).comp poly_pat_tuple)

private theorem poly_inst_tuple :
    ComputableInPolyTime
      (fun i : GroundPTSInstance => (i.numPreds, i.Dmax, i.initTime, i.initFacts, i.rules, i.crit))
      encGroundPTSInstance (encPair encNat
        (encPair encNat
          (encPair encNat
            (encPair (encList (encPair encNat encNat))
              (encPair (encList encGroundRule) (encList encGroundCritPattern)))))) :=
  of_eq fun _ => rfl

@[local fun_prop]
private theorem poly_inst_numPreds :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.numPreds) encGroundPTSInstance encNat :=
  (fst _ _).comp poly_inst_tuple

@[local fun_prop]
private theorem poly_inst_Dmax :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.Dmax) encGroundPTSInstance encNat :=
  (fst _ _).comp ((snd _ _).comp poly_inst_tuple)

@[local fun_prop]
private theorem poly_inst_initTime :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.initTime) encGroundPTSInstance encNat :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp poly_inst_tuple))

@[local fun_prop]
private theorem poly_inst_initFacts :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.initFacts)
      encGroundPTSInstance (encList (encPair encNat encNat)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp poly_inst_tuple)))

@[local fun_prop]
private theorem poly_inst_rules :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.rules)
      encGroundPTSInstance (encList encGroundRule) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp poly_inst_tuple))))

@[local fun_prop]
private theorem poly_inst_crit :
    ComputableInPolyTime (fun i : GroundPTSInstance => i.crit)
      encGroundPTSInstance (encList encGroundCritPattern) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp poly_inst_tuple))))

@[local fun_prop]
private theorem poly_binary_le' {α : Type} {enc : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l enc encNat) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => decide (l x ≤ r x)) enc encBool :=
  binary_le.comp (hl.prod hr)

@[local fun_prop]
private theorem poly_option_isNone {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → Option β} (hf : ComputableInPolyTime f encA (encOption encB)) :
    ComputableInPolyTime (fun x => (f x).isNone) encA encBool := by
  have heq : (fun x => (f x).isNone) = fun x => !(f x).isSome := by
    funext x; cases f x <;> rfl
  rw [heq]
  exact bool_not.comp (optionIsSome hf)

@[local fun_prop]
private theorem poly_evalConstraintBool :
    ComputableInPolyTime
      (fun p : TimeConstraint ℕ × ℕ × ℕ × ℕ => evalConstraintBool p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encTimeConstraint (encPair encNat (encPair encNat encNat))) encBool := by
  let encP := encPair encTimeConstraint (encPair encNat (encPair encNat encNat))
  have ha : ComputableInPolyTime
      (fun p : TimeConstraint ℕ × ℕ × ℕ × ℕ =>
        if decide (p.1.lhs = 0) then p.2.1 else if decide (p.1.lhs = 1) then p.2.2.1 else p.2.2.2)
      encP encNat := by fun_prop
  have hb : ComputableInPolyTime
      (fun p : TimeConstraint ℕ × ℕ × ℕ × ℕ =>
        if decide (p.1.rhs = 0) then p.2.1 else if decide (p.1.rhs = 1) then p.2.2.1 else p.2.2.2)
      encP encNat := by fun_prop
  have hoff : ComputableInPolyTime (fun p : TimeConstraint ℕ × ℕ × ℕ × ℕ => p.1.offset)
      encP encNat := by fun_prop
  have hop : ComputableInPolyTime (fun p : TimeConstraint ℕ × ℕ × ℕ × ℕ => p.1.op)
      encP encConstraintOp := by fun_prop
  have hgtAdd := binary_lt' (binary_add' hb hoff) ha
  have hgtSub := binary_lt' hb (binary_add' ha hoff)
  have heqAdd := decide_eq' ha (binary_add' hb hoff)
  have heqSub := decide_eq' (binary_add' ha hoff) hb
  have hgeAdd := poly_binary_le' (binary_add' hb hoff) ha
  have hgeSub := poly_binary_le' hb (binary_add' ha hoff)
  have hbranch :=
    (decide_eq' hop (const ConstraintOp.gtAdd)).ite hgtAdd <|
    (decide_eq' hop (const ConstraintOp.gtSub)).ite hgtSub <|
    (decide_eq' hop (const ConstraintOp.eqAdd)).ite heqAdd <|
    (decide_eq' hop (const ConstraintOp.eqSub)).ite heqSub <|
    (decide_eq' hop (const ConstraintOp.geAdd)).ite hgeAdd hgeSub
  have heq :
      (fun p : TimeConstraint ℕ × ℕ × ℕ × ℕ => evalConstraintBool p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p =>
        let a := if decide (p.1.lhs = 0) then p.2.1
          else if decide (p.1.lhs = 1) then p.2.2.1 else p.2.2.2
        let b := if decide (p.1.rhs = 0) then p.2.1
          else if decide (p.1.rhs = 1) then p.2.2.1 else p.2.2.2
        if decide (p.1.op = ConstraintOp.gtAdd) then decide (b + p.1.offset < a)
        else if decide (p.1.op = ConstraintOp.gtSub) then decide (b < a + p.1.offset)
        else if decide (p.1.op = ConstraintOp.eqAdd) then decide (a = b + p.1.offset)
        else if decide (p.1.op = ConstraintOp.eqSub) then decide (a + p.1.offset = b)
        else if decide (p.1.op = ConstraintOp.geAdd) then decide (b + p.1.offset ≤ a)
        else decide (b ≤ a + p.1.offset) := by
    funext ⟨⟨l, r, op, off⟩, t0, t1, t2⟩
    cases op <;> rfl
  rw [heq]
  exact hbranch

@[local fun_prop]
private theorem poly_evalConstraintBool' {α : Type} {enc : α ↪ List Bool}
    {c : α → TimeConstraint ℕ} {t0 t1 t2 : α → ℕ}
    (hc : ComputableInPolyTime c enc encTimeConstraint)
    (ht0 : ComputableInPolyTime t0 enc encNat)
    (ht1 : ComputableInPolyTime t1 enc encNat)
    (ht2 : ComputableInPolyTime t2 enc encNat) :
    ComputableInPolyTime (fun x => evalConstraintBool (c x) (t0 x) (t1 x) (t2 x)) enc encBool :=
  poly_evalConstraintBool.comp (hc.prod (ht0.prod (ht1.prod ht2)))

@[local fun_prop]
private theorem poly_rule_isValid' {α : Type} {enc : α ↪ List Bool}
    {np dm : α → ℕ} {r : α → GroundRule}
    (hnp : ComputableInPolyTime np enc encNat)
    (hdm : ComputableInPolyTime dm enc encNat)
    (hr : ComputableInPolyTime r enc encGroundRule) :
    ComputableInPolyTime (fun x => GroundRule.isValid (np x) (dm x) (r x)) enc encBool := by
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × GroundRule => GroundRule.isValid p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encGroundRule) encBool := by
    have hleB : ∀ {β : Type} {e : β ↪ List Bool} {f g : β → ℕ},
        ComputableInPolyTime f e encNat → ComputableInPolyTime g e encUnary →
        ComputableInPolyTime (fun x => decide (f x ≤ g x)) e encBool :=
      fun hf hg => poly_binary_le' hf (unary_to_binary.comp hg)
    have h10 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × GroundRule =>
          p.2.guard.all fun c =>
            decide (c.lhs ≤ p.2.consumed.length + p.2.preserved.length) &&
            decide (c.rhs ≤ p.2.consumed.length + p.2.preserved.length) &&
            decide (c.offset ≤ p.1.2))
        (encPair (encPair encNat encNat) encGroundRule) encBool := by
      refine allWithInput (by fun_prop) ?_
      refine bool_and' (bool_and' ?_ ?_) (by fun_prop)
      · exact hleB (by fun_prop) (by fun_prop)
      · exact hleB (by fun_prop) (by fun_prop)
    change ComputableInPolyTime
      (fun p : (ℕ × ℕ) × GroundRule =>
        let total := p.2.consumed.length + p.2.preserved.length
        decide (1 ≤ p.2.consumed.length) &&
        decide (total ≤ 2) &&
        decide (p.2.created.length = p.2.consumed.length) &&
        p.2.consumed.all (fun q => decide (1 ≤ q) && decide (q ≤ p.1.1)) &&
        p.2.preserved.all (fun q => decide (1 ≤ q) && decide (q ≤ p.1.1)) &&
        p.2.created.all (fun cd =>
          decide (1 ≤ cd.1) && decide (cd.1 ≤ p.1.1) && decide (cd.2 ≤ p.1.2)) &&
        p.2.created.any (fun cd => decide (1 ≤ cd.2)) &&
        p.2.guard.any (fun c => decide (c = TimeConstraint.ge 0 1)) &&
        (decide (p.2.consumed.length = 1) ||
          p.2.guard.any (fun c => decide (c = TimeConstraint.ge 0 2))) &&
        p.2.guard.all (fun c =>
          decide (c.lhs ≤ total) && decide (c.rhs ≤ total) && decide (c.offset ≤ p.1.2)))
      (encPair (encPair encNat encNat) encGroundRule) encBool
    exact bool_and' (by fun_prop) h10
  exact hbase.comp ((hnp.prod hdm).prod hr)

@[local fun_prop]
private theorem poly_pat_isValid' {α : Type} {enc : α ↪ List Bool}
    {np dm : α → ℕ} {pat : α → GroundCritPattern}
    (hnp : ComputableInPolyTime np enc encNat)
    (hdm : ComputableInPolyTime dm enc encNat)
    (hpat : ComputableInPolyTime pat enc encGroundCritPattern) :
    ComputableInPolyTime
      (fun x => GroundCritPattern.isValid (np x) (dm x) (pat x)) enc encBool := by
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × GroundCritPattern => GroundCritPattern.isValid p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encGroundCritPattern) encBool := by
    have hleB : ∀ {β : Type} {e : β ↪ List Bool} {f g : β → ℕ},
        ComputableInPolyTime f e encNat → ComputableInPolyTime g e encUnary →
        ComputableInPolyTime (fun x => decide (f x ≤ g x)) e encBool :=
      fun hf hg => poly_binary_le' hf (unary_to_binary.comp hg)
    have h3 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × GroundCritPattern =>
          p.2.guard.all fun c =>
            (p.2.useTime || (decide (1 ≤ c.lhs) && decide (1 ≤ c.rhs))) &&
            decide (c.lhs ≤ p.2.preds.length) &&
            decide (c.rhs ≤ p.2.preds.length) &&
            decide (c.offset ≤ p.1.2))
        (encPair (encPair encNat encNat) encGroundCritPattern) encBool := by
      refine allWithInput (by fun_prop) ?_
      refine bool_and' (bool_and' (bool_and' (by fun_prop) ?_) ?_) (by fun_prop)
      · exact hleB (by fun_prop) (by fun_prop)
      · exact hleB (by fun_prop) (by fun_prop)
    change ComputableInPolyTime
      (fun p : (ℕ × ℕ) × GroundCritPattern =>
        let nP := p.2.preds.length
        decide (nP ≤ 2) &&
        p.2.preds.all (fun q => decide (1 ≤ q) && decide (q ≤ p.1.1)) &&
        p.2.guard.all (fun c =>
          (p.2.useTime || (decide (1 ≤ c.lhs) && decide (1 ≤ c.rhs))) &&
          decide (c.lhs ≤ nP) && decide (c.rhs ≤ nP) && decide (c.offset ≤ p.1.2)))
      (encPair (encPair encNat encNat) encGroundCritPattern) encBool
    exact bool_and' (by fun_prop) h3
  exact hbase.comp ((hnp.prod hdm).prod hpat)

/-- `GroundPTSInstance.isValid` is computable in polynomial time. -/
theorem computableInPolyTime_inst_isValid :
    ComputableInPolyTime GroundPTSInstance.isValid encGroundPTSInstance encBool := by
  change ComputableInPolyTime
    (fun inst : GroundPTSInstance =>
      inst.initFacts.all (fun pt =>
        decide (1 ≤ pt.1) && decide (pt.1 ≤ inst.numPreds) &&
        decide (pt.2 ≤ inst.initTime + inst.Dmax)) &&
      inst.rules.all (GroundRule.isValid inst.numPreds inst.Dmax) &&
      inst.crit.all (GroundCritPattern.isValid inst.numPreds inst.Dmax))
    encGroundPTSInstance encBool
  fun_prop

@[local fun_prop]
private theorem poly_indexedPairLt' {α : Type} {enc : α ↪ List Bool}
    {a b : α → (ℕ × ℕ) × ℕ}
    (ha : ComputableInPolyTime a enc (encPair (encPair encNat encNat) encUnary))
    (hb : ComputableInPolyTime b enc (encPair (encPair encNat encNat) encUnary)) :
    ComputableInPolyTime (fun x => indexedPairLt (a x) (b x)) enc encBool := by
  have ha1 : ComputableInPolyTime (fun x => (a x).1.1) enc encNat := by fun_prop
  have ha2 : ComputableInPolyTime (fun x => (a x).1.2) enc encNat := by fun_prop
  have ha3 : ComputableInPolyTime (fun x => (a x).2) enc encUnary := by fun_prop
  have hb1 : ComputableInPolyTime (fun x => (b x).1.1) enc encNat := by fun_prop
  have hb2 : ComputableInPolyTime (fun x => (b x).1.2) enc encNat := by fun_prop
  have hb3 : ComputableInPolyTime (fun x => (b x).2) enc encUnary := by fun_prop
  change ComputableInPolyTime
    (fun x => decide ((a x).1.2 < (b x).1.2) ||
      (decide ((a x).1.2 = (b x).1.2) &&
        (decide ((a x).1.1 < (b x).1.1) ||
          (decide ((a x).1.1 = (b x).1.1) && decide ((a x).2 < (b x).2))))) enc encBool
  exact bool_or' (binary_lt' ha2 hb2)
    (bool_and' (decide_eq' ha2 hb2)
      (bool_or' (binary_lt' ha1 hb1) (bool_and' (decide_eq' ha1 hb1) (unary_lt' ha3 hb3))))

@[local fun_prop]
private theorem poly_sortPairs :
    ComputableInPolyTime sortPairs (encList (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  change ComputableInPolyTime
    (fun L : List (ℕ × ℕ) =>
      let indexed := L.zipIdx
      (List.range L.length).map fun k =>
        ((indexed.find? fun x =>
          decide (indexed.countP (fun y => indexedPairLt y x) = k)).getD ((0, 0), 0)).1)
    (encList (encPair encNat encNat)) (encList (encPair encNat encNat))
  fun_prop

@[local fun_prop]
private theorem poly_deltaOfPairs' {α : Type} {enc : α ↪ List Bool}
    {dm : α → ℕ} {L : α → List (ℕ × ℕ)}
    (hdm : ComputableInPolyTime dm enc encNat)
    (hL : ComputableInPolyTime L enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => deltaOfPairs (dm x) (L x)) enc encRawDelta := by
  change ComputableInPolyTime
    (fun x =>
      let s := sortPairs (L x)
      let facts := s.map Prod.fst
      let diffs := (List.range (s.length - 1)).map fun i =>
        let t1 := (s.getD i (0, 0)).2
        let t2 := (s.getD (i + 1) (0, 0)).2
        let d := t2 - t1
        if decide (d ≤ dm x) then some d else none
      (facts, diffs)) enc encRawDelta
  fun_prop

/-- `rawInit` is computable in polynomial time. -/
theorem computableInPolyTime_rawInit :
    ComputableInPolyTime rawInit encGroundPTSInstance encRawDelta := by
  change ComputableInPolyTime
    (fun inst : GroundPTSInstance => deltaOfPairs inst.Dmax ((0, inst.initTime) :: inst.initFacts))
    encGroundPTSInstance encRawDelta
  fun_prop

@[local fun_prop]
private theorem poly_diffStep' {α : Type} {enc : α ↪ List Bool}
    {dm : α → ℕ} {d : α → Option ℕ}
    (hdm : ComputableInPolyTime dm enc encNat)
    (hd : ComputableInPolyTime d enc (encOption encNat)) :
    ComputableInPolyTime (fun x => diffStep (dm x) (d x)) enc encNat := by
  change ComputableInPolyTime (fun x => (d x).getD (dm x + 1)) enc encNat
  fun_prop

@[local fun_prop]
private theorem poly_realizePairs' {α : Type} {enc : α ↪ List Bool}
    {inst : α → GroundPTSInstance} {W : α → RawDeltaConfig}
    (hinst : ComputableInPolyTime inst enc encGroundPTSInstance)
    (hW : ComputableInPolyTime W enc encRawDelta) :
    ComputableInPolyTime (fun x => realizePairs (inst x) (W x)) enc
      (encList (encPair encNat encNat)) := by
  change ComputableInPolyTime
    (fun x =>
      let dList := (W x).2.map (diffStep (inst x).Dmax)
      (List.range (W x).1.length).map fun k => ((W x).1.getD k 0, (dList.take k).sum))
    enc (encList (encPair encNat encNat))
  fun_prop

/-- `rawValid` is computable in polynomial time. -/
theorem computableInPolyTime_rawValid :
    ComputableInPolyTime (fun p : GroundPTSInstance × RawDeltaConfig => rawValid p.1 p.2)
      (encPair encGroundPTSInstance encRawDelta) encBool := by
  change ComputableInPolyTime
    (fun p : GroundPTSInstance × RawDeltaConfig =>
      let m := p.1.initFacts.length + 1
      decide (p.2.1.length = m) &&
      decide (p.2.2.length = p.1.initFacts.length) &&
      p.2.1.all (fun q => decide (q ≤ p.1.numPreds)) &&
      decide (p.2.1.countP (fun q => decide (q = 0)) = 1) &&
      p.2.2.all (fun d => d.isNone || decide (d.getD 0 ≤ p.1.Dmax)) &&
      (List.range p.1.initFacts.length).all (fun i =>
        !decide (p.2.2.getD i none = some 0) ||
          decide (p.2.1.getD i 0 ≤ p.2.1.getD (i + 1) 0)) &&
      decide (((p.2.2.drop (p.2.1.idxOf 0)).map (diffStep p.1.Dmax)).sum ≤ p.1.Dmax))
    (encPair encGroundPTSInstance encRawDelta) encBool
  fun_prop

@[local fun_prop]
private theorem poly_timeOfPairs :
    ComputableInPolyTime timeOfPairs (encList (encPair encNat encNat)) encNat := by
  change ComputableInPolyTime
    (fun pairs : List (ℕ × ℕ) => ((pairs.find? fun pt => decide (pt.1 = 0)).getD (0, 0)).2)
    (encList (encPair encNat encNat)) encNat
  fun_prop

@[local fun_prop]
private theorem poly_rawCritPat' {α : Type} {enc : α ↪ List Bool}
    {pat : α → GroundCritPattern} {pairs : α → List (ℕ × ℕ)}
    (hpat : ComputableInPolyTime pat enc encGroundCritPattern)
    (hpairs : ComputableInPolyTime pairs enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => rawCritPat (pat x) (pairs x)) enc encBool := by
  change ComputableInPolyTime
    (fun x =>
      if decide ((pat x).preds.length = 0) then
        (pat x).guard.all fun c => evalConstraintBool c (timeOfPairs (pairs x)) 0 0
      else if decide ((pat x).preds.length = 1) then
        (List.range (pairs x).length).any fun i1 =>
          decide (((pairs x).getD i1 (0, 0)).1 = (pat x).preds.getD 0 0) &&
          (pat x).guard.all fun c =>
            evalConstraintBool c (timeOfPairs (pairs x)) ((pairs x).getD i1 (0, 0)).2 0
      else if decide ((pat x).preds.length = 2) then
        (List.range (pairs x).length).any fun i1 =>
          (List.range (pairs x).length).any fun i2 =>
            !decide (i1 = i2) &&
            decide (((pairs x).getD i1 (0, 0)).1 = (pat x).preds.getD 0 0) &&
            decide (((pairs x).getD i2 (0, 0)).1 = (pat x).preds.getD 1 0) &&
            (pat x).guard.all fun c =>
              evalConstraintBool c (timeOfPairs (pairs x))
                ((pairs x).getD i1 (0, 0)).2 ((pairs x).getD i2 (0, 0)).2
      else false) enc encBool
  fun_prop

/-- `rawCritical` is computable in polynomial time. -/
theorem computableInPolyTime_rawCritical :
    ComputableInPolyTime (fun p : GroundPTSInstance × RawDeltaConfig => rawCritical p.1 p.2)
      (encPair encGroundPTSInstance encRawDelta) encBool := by
  change ComputableInPolyTime
    (fun p : GroundPTSInstance × RawDeltaConfig =>
      let pairs := realizePairs p.1 p.2
      p.1.crit.any fun pat => rawCritPat pat pairs)
    (encPair encGroundPTSInstance encRawDelta) encBool
  fun_prop

@[local fun_prop]
private theorem poly_rawRuleEnabled' {α : Type} {enc : α ↪ List Bool}
    {r : α → GroundRule} {pairs : α → List (ℕ × ℕ)}
    (hr : ComputableInPolyTime r enc encGroundRule)
    (hpairs : ComputableInPolyTime pairs enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => rawRuleEnabled (r x) (pairs x)) enc encBool := by
  change ComputableInPolyTime
    (fun x =>
      let tT := timeOfPairs (pairs x)
      let len := (pairs x).length
      let nC := (r x).consumed.length
      let nP := (r x).preserved.length
      if decide (nC = 1) && decide (nP = 0) then
        let p1 := (r x).consumed.getD 0 0
        (List.range len).any fun j1 =>
          let e1 := (pairs x).getD j1 (0, 0)
          decide (e1.1 = p1) && (r x).guard.all fun c => evalConstraintBool c tT e1.2 0
      else if decide (nC = 1) && decide (nP = 1) then
        let p1 := (r x).consumed.getD 0 0
        let p2 := (r x).preserved.getD 0 0
        (List.range len).any fun j1 =>
          (List.range len).any fun j2 =>
            let e1 := (pairs x).getD j1 (0, 0)
            let e2 := (pairs x).getD j2 (0, 0)
            !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
            (r x).guard.all fun c => evalConstraintBool c tT e1.2 e2.2
      else if decide (nC = 2) && decide (nP = 0) then
        let p1 := (r x).consumed.getD 0 0
        let p2 := (r x).consumed.getD 1 0
        (List.range len).any fun j1 =>
          (List.range len).any fun j2 =>
            let e1 := (pairs x).getD j1 (0, 0)
            let e2 := (pairs x).getD j2 (0, 0)
            !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
            (r x).guard.all fun c => evalConstraintBool c tT e1.2 e2.2
      else false) enc encBool
  fun_prop

@[local fun_prop]
private theorem poly_rawRuleStep' {α : Type} {enc : α ↪ List Bool}
    {dm : α → ℕ} {r : α → GroundRule} {pairs : α → List (ℕ × ℕ)} {tgt : α → RawDeltaConfig}
    (hdm : ComputableInPolyTime dm enc encNat)
    (hr : ComputableInPolyTime r enc encGroundRule)
    (hpairs : ComputableInPolyTime pairs enc (encList (encPair encNat encNat)))
    (htgt : ComputableInPolyTime tgt enc encRawDelta) :
    ComputableInPolyTime (fun x => rawRuleStep (dm x) (r x) (pairs x) (tgt x)) enc encBool := by
  change ComputableInPolyTime
    (fun x =>
      let tT := timeOfPairs (pairs x)
      let len := (pairs x).length
      let nC := (r x).consumed.length
      let nP := (r x).preserved.length
      if decide (nC = 1) && decide (nP = 0) then
        let p1 := (r x).consumed.getD 0 0
        let cr1 := (r x).created.getD 0 (0, 0)
        (List.range len).any fun j1 =>
          let e1 := (pairs x).getD j1 (0, 0)
          decide (e1.1 = p1) &&
          (r x).guard.all (fun c => evalConstraintBool c tT e1.2 0) &&
          decide (deltaOfPairs (dm x) ((pairs x).zipIdx.map fun y =>
            if decide (y.2 = j1) then (cr1.1, tT + cr1.2) else y.1) = tgt x)
      else if decide (nC = 1) && decide (nP = 1) then
        let p1 := (r x).consumed.getD 0 0
        let p2 := (r x).preserved.getD 0 0
        let cr1 := (r x).created.getD 0 (0, 0)
        (List.range len).any fun j1 =>
          (List.range len).any fun j2 =>
            let e1 := (pairs x).getD j1 (0, 0)
            let e2 := (pairs x).getD j2 (0, 0)
            !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
            (r x).guard.all (fun c => evalConstraintBool c tT e1.2 e2.2) &&
            decide (deltaOfPairs (dm x) ((pairs x).zipIdx.map fun y =>
              if decide (y.2 = j1) then (cr1.1, tT + cr1.2) else y.1) = tgt x)
      else if decide (nC = 2) && decide (nP = 0) then
        let p1 := (r x).consumed.getD 0 0
        let p2 := (r x).consumed.getD 1 0
        let cr1 := (r x).created.getD 0 (0, 0)
        let cr2 := (r x).created.getD 1 (0, 0)
        (List.range len).any fun j1 =>
          (List.range len).any fun j2 =>
            let e1 := (pairs x).getD j1 (0, 0)
            let e2 := (pairs x).getD j2 (0, 0)
            !decide (j1 = j2) && decide (e1.1 = p1) && decide (e2.1 = p2) &&
            (r x).guard.all (fun c => evalConstraintBool c tT e1.2 e2.2) &&
            decide (deltaOfPairs (dm x) ((pairs x).zipIdx.map fun y =>
              if decide (y.2 = j1) then (cr1.1, tT + cr1.2)
              else if decide (y.2 = j2) then (cr2.1, tT + cr2.2)
              else y.1) = tgt x)
      else false) enc encBool
  fun_prop

@[local fun_prop]
private theorem poly_tickPairs :
    ComputableInPolyTime tickPairs (encList (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  change ComputableInPolyTime
    (fun pairs : List (ℕ × ℕ) =>
      pairs.map fun pt => if decide (pt.1 = 0) then (0, pt.2 + 1) else pt)
    (encList (encPair encNat encNat)) (encList (encPair encNat encNat))
  fun_prop

/-- `rawLazyStepWith` is computable in polynomial time. -/
theorem computableInPolyTime_rawLazyStepWith :
    ComputableInPolyTime
      (fun p : GroundPTSInstance × Bool × RawDeltaConfig × RawDeltaConfig =>
        rawLazyStepWith p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encGroundPTSInstance
        (encPair encBool (encPair encRawDelta encRawDelta))) encBool := by
  change ComputableInPolyTime
    (fun p : GroundPTSInstance × Bool × RawDeltaConfig × RawDeltaConfig =>
      let pairs := realizePairs p.1 p.2.2.1
      if p.2.1 then
        !(p.1.rules.any fun r => rawRuleEnabled r pairs) &&
          decide (deltaOfPairs p.1.Dmax (tickPairs pairs) = p.2.2.2)
      else
        p.1.rules.any fun r => rawRuleStep p.1.Dmax r pairs p.2.2.2)
    (encPair encGroundPTSInstance (encPair encBool (encPair encRawDelta encRawDelta))) encBool
  fun_prop

/-- `rawLazyStep` is computable in polynomial time. -/
theorem computableInPolyTime_rawLazyStep :
    ComputableInPolyTime
      (fun p : GroundPTSInstance × RawDeltaConfig × RawDeltaConfig =>
        rawLazyStep p.1 p.2.1 p.2.2)
      (encPair encGroundPTSInstance (encPair encRawDelta encRawDelta)) encBool := by
  change ComputableInPolyTime
    (fun p : GroundPTSInstance × RawDeltaConfig × RawDeltaConfig =>
      rawLazyStepWith p.1 false p.2.1 p.2.2 || rawLazyStepWith p.1 true p.2.1 p.2.2)
    (encPair encGroundPTSInstance (encPair encRawDelta encRawDelta)) encBool
  exact bool_or'
    (computableInPolyTime_rawLazyStepWith.comp
      ((fst _ _).prod ((const false).prod (snd _ _))))
    (computableInPolyTime_rawLazyStepWith.comp
      ((fst _ _).prod ((const true).prod (snd _ _))))

/-! ### Encoding-Length and State-Space Depth Bounds -/

/-- Unary polynomial-time upper bound on `(encRawDelta W).length` for every valid `W` of `inst`
(and also for the dummy empty vertex `([], [])`). -/
@[expose] def rawBound (inst : GroundPTSInstance) : ℕ :=
  2 * (inst.initFacts.length + 1) * (2 * inst.numPreds.size + 1) +
    inst.initFacts.length * (2 * inst.Dmax.size + 3) + 1

/-- Unary polynomial-time upper bound `d` on `log₂(numDeltaConfigs)` so that
`numDeltaConfigs (GroundSig inst.numPreds) (inst.initFacts.length + 1) 1 inst.Dmax ≤ 2 ^ d`. -/
@[expose] def rawDepth (inst : GroundPTSInstance) : ℕ :=
  let m := inst.initFacts.length + 1
  m * ((inst.Dmax + 2).size + (inst.numPreds + 1).size + (2 * m + 1))

/-- `rawBound` is computable in polynomial time (unary output). -/
theorem computableInPolyTime_rawBound :
    ComputableInPolyTime rawBound encGroundPTSInstance encUnary := by
  have hn : ComputableInPolyTime (fun inst : GroundPTSInstance => inst.initFacts.length)
      encGroundPTSInstance encUnary := by fun_prop
  have hps : ComputableInPolyTime (fun inst : GroundPTSInstance => inst.numPreds.size)
      encGroundPTSInstance encUnary := by fun_prop
  have hds : ComputableInPolyTime (fun inst : GroundPTSInstance => inst.Dmax.size)
      encGroundPTSInstance encUnary := by fun_prop
  unfold rawBound
  exact unary_add'
    (unary_add'
      (unary_mul' (unary_mul' (const 2) (unary_add' hn (const 1)))
        (unary_add' (unary_mul' (const 2) hps) (const 1)))
      (unary_mul' hn (unary_add' (unary_mul' (const 2) hds) (const 3))))
    (const 1)

/-- `rawDepth` is computable in polynomial time (unary output). -/
theorem computableInPolyTime_rawDepth :
    ComputableInPolyTime rawDepth encGroundPTSInstance encUnary := by
  unfold rawDepth
  fun_prop

private theorem list_sum_map_le {α : Type} (l : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hB
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := ih hB.2
    have := hB.1
    omega

/-- Every valid `RawDeltaConfig` of `inst` has binary encoding length at most `rawBound inst`. -/
theorem length_encRawDelta_le_rawBound {inst : GroundPTSInstance} {W : RawDeltaConfig}
    (hW : rawValid inst W = true) :
    (encRawDelta W).length ≤ rawBound inst := by
  have hW' := rawValid_iff.mp hW
  have hlen1 : W.1.length = inst.initFacts.length + 1 := hW'.1
  have hlen2 : W.2.length = inst.initFacts.length := hW'.2.1
  have hp_bd : ∀ p ∈ W.1, p ≤ inst.numPreds := hW'.2.2.1
  have hd_bd : ∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ inst.Dmax := hW'.2.2.2.2.1
  have hL1 : (encList encNat W.1).length ≤
      (inst.initFacts.length + 1) * (2 * inst.numPreds.size + 1) := by
    rw [length_encList, ← hlen1]
    refine list_sum_map_le W.1 _ _ fun p hp => ?_
    have hsz : (encNat p).length ≤ inst.numPreds.size := by
      simp only [encNat_apply]
      rw [Nat.size_eq_bits_len p]
      exact Nat.size_le_size (hp_bd p hp)
    omega
  have hL2 : (encList (encOption encNat) W.2).length ≤
      inst.initFacts.length * (2 * inst.Dmax.size + 3) := by
    rw [length_encList, ← hlen2]
    refine list_sum_map_le W.2 _ _ fun d hd => ?_
    have hsz : (encOption encNat d).length ≤ inst.Dmax.size + 1 := by
      cases d with
      | none => simp [encOption]
      | some v =>
        rcases hd_bd (some v) hd with h | h
        · simp at h
        · simp only [Option.getD_some] at h
          have hv : (encNat v).length ≤ inst.Dmax.size := by
            simp only [encNat_apply]
            rw [Nat.size_eq_bits_len v]
            exact Nat.size_le_size h
          simp only [encOption_some, List.length_cons]
          omega
    omega
  change (encPair (encList encNat) (encList (encOption encNat)) W).length ≤ rawBound inst
  rw [length_encPair]
  unfold rawBound
  have hmul : 2 * (encList encNat W.1).length ≤
      2 * ((inst.initFacts.length + 1) * (2 * inst.numPreds.size + 1)) :=
    Nat.mul_le_mul_left 2 hL1
  rw [← Nat.mul_assoc] at hmul
  omega

/-- The empty dummy `RawDeltaConfig` has encoding length at most `rawBound inst`. -/
theorem length_encRawDelta_nil_le_rawBound (inst : GroundPTSInstance) :
    (encRawDelta ([], [])).length ≤ rawBound inst := by
  change (encPair (encList encNat) (encList (encOption encNat)) ([], [])).length ≤ rawBound inst
  rw [length_encPair]
  simp only [encList_nil, List.length_nil, rawBound]
  omega

/-- Finite predicate-symbol instance for `GroundSig n`. -/
instance instFintypeGroundSigPred (n : ℕ) : Fintype (GroundSig n).PredSym :=
  inferInstanceAs (Fintype (Fin (n + 1)))

/-- Finite function-symbol instance for `GroundSig n`. -/
instance instFintypeGroundSigFun (n : ℕ) : Fintype (GroundSig n).FunSym :=
  inferInstanceAs (Fintype Unit)

/-- State-space cardinality bound via Lemma 1 (`card_validDeltaConfig_le`):
`numDeltaConfigs ≤ 2 ^ rawDepth inst`. -/
theorem numDeltaConfigs_le_two_pow_rawDepth (inst : GroundPTSInstance) :
    numDeltaConfigs (GroundSig inst.numPreds) (inst.initFacts.length + 1) 1 inst.Dmax ≤
      2 ^ rawDepth inst := by
  let m := inst.initFacts.length + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hcard := card_validDeltaConfig_le (GroundSig inst.numPreds) hm (le_refl 1)
    (Dmax := inst.Dmax)
  have hP : Fintype.card (GroundSig inst.numPreds).PredSym = inst.numPreds + 1 := by
    change Fintype.card (Fin (inst.numPreds + 1)) = inst.numPreds + 1
    exact Fintype.card_fin _
  have hF : Fintype.card (GroundSig inst.numPreds).FunSym = 1 := by
    change Fintype.card Unit = 1
    exact Fintype.card_unit
  simp only [hP, hF, Nat.mul_one] at hcard
  have h1 : (inst.Dmax + 2) ^ (m - 1) ≤ 2 ^ (m * (inst.Dmax + 2).size) := by
    calc (inst.Dmax + 2) ^ (m - 1)
        ≤ (2 ^ (inst.Dmax + 2).size) ^ (m - 1) :=
          Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = 2 ^ ((inst.Dmax + 2).size * (m - 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (m * (inst.Dmax + 2).size) :=
          Nat.pow_le_pow_right (by omega)
            (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  have h2 : (inst.numPreds + 1) ^ m ≤ 2 ^ (m * (inst.numPreds + 1).size) := by
    calc (inst.numPreds + 1) ^ m
        ≤ (2 ^ (inst.numPreds + 1).size) ^ m :=
          Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = 2 ^ (m * (inst.numPreds + 1).size) := by rw [← pow_mul, Nat.mul_comm]
  have h3 : (1 + 2 * m) ^ m ≤ 2 ^ (m * (2 * m + 1)) := by
    have hlt : 1 + 2 * m ≤ 2 ^ (2 * m + 1) := by
      rw [Nat.add_comm]; exact (Nat.lt_two_pow_self (n := 2 * m + 1)).le
    calc (1 + 2 * m) ^ m
        ≤ (2 ^ (2 * m + 1)) ^ m := Nat.pow_le_pow_left hlt m
      _ = 2 ^ (m * (2 * m + 1)) := by rw [← pow_mul, Nat.mul_comm]
  calc numDeltaConfigs (GroundSig inst.numPreds) m 1 inst.Dmax
      ≤ (inst.Dmax + 2) ^ (m - 1) * (inst.numPreds + 1) ^ m * (1 + 2 * m) ^ m := hcard
    _ ≤ 2 ^ (m * (inst.Dmax + 2).size) * 2 ^ (m * (inst.numPreds + 1).size) *
          2 ^ (m * (2 * m + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 2 ^ (m * (inst.Dmax + 2).size + m * (inst.numPreds + 1).size + m * (2 * m + 1)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
    _ = 2 ^ rawDepth inst := by
        congr 1
        unfold rawDepth
        dsimp only [m]
        ring

end Papers.arxiv_1606_07886
