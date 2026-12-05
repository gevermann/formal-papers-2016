module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_00912.EmptinessGameCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificates for Concrete Non-Emptiness Game Callbacks

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for all list-and-integer callbacks defining
the concrete non-emptiness parity game (`EmptinessGameCodeDefs.lean` / `EmptinessGameCode.lean`),
using unary encodings for small indices (`≤ O(n^2)`) and binary encodings (`encNat`) for large
bitmasks, mixed-radix Piterman–Safra tree codes, and vertex indices.

## Main definitions

- `encATAStates`: framed list encoding of raw `FinATAInst.states` tables.

## Main results

- `cip_empExpBound`, `cip_empNumVerts`, `cip_empInitCode`: polynomial-time bounds and initial code.
- `cip_empReachLocal`, `cip_empIsValidLocal`, `cip_empNextActive`, `cip_empBadBranchStep`:
  polynomial-time certificates for local-choice validation and bad-branch NBA transitions.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Framed list encoding of the state table `FinATAInst.states`. -/
@[expose] def encATAStates : List (ℕ × ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encList (encPair encNat (encPair encUnary (encPair encNat (encPair encUnary encUnary))))

theorem cip_finATAInst_states :
    ComputableInPolyTime FinATAInst.states encFinATAInst encATAStates :=
  (fst encATAStates encUnary).comp
    (of_eq (encIn := encFinATAInst) (encOut := encATAData) fun _ => rfl)

theorem cip_finATAInst_init :
    ComputableInPolyTime FinATAInst.init encFinATAInst encUnary :=
  (snd encATAStates encUnary).comp
    (of_eq (encIn := encFinATAInst) (encOut := encATAData) fun _ => rfl)

/-! ### Part 1: Reusable Polytime Combinators -/

/-- Unary quotient `a / b` computed via binary division capped by `a`. -/
theorem cip_unary_div {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x / b x) encIn encUnary := by
  have h := binary_min_unary' ha
    (binary_div.comp ((unary_to_binary.comp ha).prod (unary_to_binary.comp hb)))
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  rw [Nat.min_eq_right (Nat.div_le_self (a x) (b x))]

/-- Unary remainder `a % b` computed via binary remainder capped by `a`. -/
theorem cip_unary_mod {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x % b x) encIn encUnary := by
  have h := binary_min_unary' ha
    (binary_mod.comp ((unary_to_binary.comp ha).prod (unary_to_binary.comp hb)))
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  rw [Nat.min_eq_right (Nat.mod_le (a x) (b x))]

/-- Remainder `a % b` of binary `a` by strictly positive unary `b`, returned in unary. -/
theorem cip_binary_mod_pos_unary {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hpos : ∀ x, 0 < b x) :
    ComputableInPolyTime (fun x => a x % b x) encIn encUnary := by
  have h := binary_min_unary' hb (binary_mod.comp (ha.prod (unary_to_binary.comp hb)))
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  rw [Nat.min_eq_right (le_of_lt (Nat.mod_lt (a x) (hpos x)))]

/-- Universal quantifier `List.all` with captured original input. -/
theorem cip_allWithInput {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

/-- Framed list lookup at unary index with a computed fallback value. -/
theorem cip_listGetD_default {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    (d₀ : α) {l : γ → List α} {i : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (i x) (d x)) encIn encA := by
  have hlt := unary_lt' hi ((length_list encA).comp hl)
  have h := hlt.ite (listGetDWithInput hl hi d₀) hd
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  by_cases hix : i x < (l x).length
  · simp [hix]
  · simp [hix]

/-- Framed list lookup at binary index with a computed fallback value. -/
theorem cip_listGetD_binary_default {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} (d₀ : α) {l : γ → List α} {i : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (i x) (d x)) encIn encA := by
  have hlt := binary_lt' hi (unary_to_binary.comp ((length_list encA).comp hl))
  have h := hlt.ite (listGetD_binary d₀ hl hi) hd
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  by_cases hix : i x < (l x).length
  · simp [hix]
  · simp [hix]

/-- Binary `max` of two binary naturals. -/
theorem cip_binary_max {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn encNat := by
  have h := (binary_le.comp (ha.prod hb)).ite hb ha
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  by_cases hle : a x ≤ b x
  · simp [hle]
  · simp [hle, Nat.max_eq_left (Nat.le_of_not_ge hle)]

/-- Binary `min` of two binary naturals. -/
theorem cip_binary_min {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => min (a x) (b x)) encIn encNat := by
  have h := (binary_le.comp (ha.prod hb)).ite ha hb
  refine h.of_enc_eq fun x => ?_
  dsimp only [Function.comp_def]
  by_cases hle : a x ≤ b x
  · simp [hle]
  · simp [hle, Nat.min_eq_right (Nat.le_of_not_ge hle)]

theorem cip_empFirstWhere {γ : Type} {encIn : γ ↪ List Bool}
    {sz defVal : γ → ℕ} {pred : γ → ℕ → Bool}
    (hsz : ComputableInPolyTime sz encIn encUnary)
    (hdef : ComputableInPolyTime defVal encIn encUnary)
    (hpred : ComputableInPolyTime (fun p : γ × ℕ => pred p.1 p.2)
      (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => empFirstWhere (sz x) (pred x) (defVal x)) encIn encUnary := by
  have hlist : ComputableInPolyTime (fun x => (List.range (sz x)).reverse) encIn
      (encList encUnary) := (listReverse encUnary).comp (range.comp hsz)
  have houter := fst (encPair encIn encUnary) encUnary
  have hu := snd (encPair encIn encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ => if pred q.1.1 q.2 then q.2 else q.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    (hpred.comp (houter.fst'.prod hu)).ite hu houter.snd'
  have hbound : PolyBounded (fun x => (encIn x).length) (fun x => defVal x + sz x) :=
    hdef.polyBounded.add hsz.polyBounded
  have hinv : ∀ (x : γ) (l : List ℕ) (acc : ℕ),
      (∀ u ∈ l, u < sz x) → acc ≤ defVal x + sz x →
      l.foldl (fun acc u => if pred x u then u else acc) acc ≤ defVal x + sz x := by
    intro x l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons a tl ih =>
      intro acc hmem hacc
      rw [List.foldl_cons]
      refine ih _ (fun u hu => hmem u (List.mem_cons_of_mem a hu)) ?_
      have ha := hmem a List.mem_cons_self
      cases pred x a <;> simp <;> omega
  simpa only [empFirstWhere_eq_foldl, id_eq] using
    foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encIn) (encB := encUnary)
      (par := id) (list := fun x => (List.range (sz x)).reverse) (init := defVal)
      (step := fun x acc u => if pred x u then u else acc)
      id' hlist hdef hstep hbound (fun x i _ => by
        simp only [encUnary_apply, List.length_replicate, id_eq]
        refine hinv x ((List.range (sz x)).reverse.take i) (defVal x) (fun u hu => ?_) (by omega)
        have hsub := (List.take_sublist i (List.range (sz x)).reverse).subset hu
        simpa [List.mem_reverse, List.mem_range] using hsub)

theorem cip_empLastWherePlusOne {γ : Type} {encIn : γ ↪ List Bool}
    {len : γ → ℕ} {pred : γ → ℕ → Bool}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hpred : ComputableInPolyTime (fun p : γ × ℕ => pred p.1 p.2)
      (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => empLastWherePlusOne (len x) (pred x)) encIn encUnary := by
  have hlist : ComputableInPolyTime (fun x => List.range (len x)) encIn (encList encUnary) :=
    range.comp hlen
  have houter := fst (encPair encIn encUnary) encUnary
  have hi := snd (encPair encIn encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ => if pred q.1.1 q.2 then q.2 + 1 else q.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    (hpred.comp (houter.fst'.prod hi)).ite (unary_add' hi (const 1)) houter.snd'
  have hinv : ∀ (x : γ) (l : List ℕ) (acc : ℕ),
      (∀ u ∈ l, u < len x) → acc ≤ len x →
      l.foldl (fun acc u => if pred x u then u + 1 else acc) acc ≤ len x := by
    intro x l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons a tl ih =>
      intro acc hmem hacc
      rw [List.foldl_cons]
      refine ih _ (fun u hu => hmem u (List.mem_cons_of_mem a hu)) ?_
      have ha := hmem a List.mem_cons_self
      cases pred x a <;> simp <;> omega
  simpa only [empLastWherePlusOne_eq_foldl, id_eq] using
    foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encIn) (encB := encUnary)
      (par := id) (list := fun x => List.range (len x)) (init := fun _ => 0)
      (step := fun x acc u => if pred x u then u + 1 else acc)
      id' hlist (const 0) hstep hlen.polyBounded (fun x i _ => by
        simp only [encUnary_apply, List.length_replicate, id_eq]
        refine hinv x ((List.range (len x)).take i) 0 (fun u hu => ?_) (Nat.zero_le _)
        have hsub := (List.take_sublist i (List.range (len x))).subset hu
        simpa [List.mem_range] using hsub)

/-! ### Part 2: Arena Dimensions and Basic Encoders -/

theorem cip_empM : ComputableInPolyTime empM encUnary encUnary := by
  change ComputableInPolyTime (fun n => empM n) encUnary encUnary
  simp only [badBranchStates_eq]
  fun_prop

theorem cip_empExpBound : ComputableInPolyTime empExpBound encFinATAInst encUnary := by
  have hn : ComputableInPolyTime (fun A : FinATAInst => A.states.length) encFinATAInst encUnary :=
    (length_list _).comp cip_finATAInst_states
  have hm : ComputableInPolyTime (fun A : FinATAInst => empM A.states.length)
      encFinATAInst encUnary := cip_empM.comp hn
  change ComputableInPolyTime (fun A => empExpBound A) encFinATAInst encUnary
  simp only [empExpBound_eq_mul]
  exact unary_mul'
    (unary_add'
      (unary_add'
        (unary_add'
          (unary_add' (unary_mul' (unary_mul' (const 2) hm) (unary_add' hm (const 1)))
            (unary_mul' (const 3) hn))
          (unary_mul' (const 2) hm))
        (const 4))
      (const 1))
    (unary_add' hm (const 2))

theorem cip_empPBound : ComputableInPolyTime empPBound encUnary encUnary := by
  change ComputableInPolyTime (fun n => empPBound n) encUnary encUnary
  simp only [empPBound_eq]
  exact unary_add' (unary_mul' (const 2) cip_empM) (const 3)

theorem cip_empTBound : ComputableInPolyTime empTBound encUnary encNat := by
  change ComputableInPolyTime (fun n => empTBound n) encUnary encNat
  simp only [empTBound_eq]
  exact binary_pow' (unary_to_binary.comp (unary_add' cip_empM (const 1)))
    (unary_mul' (const 2) cip_empM)

theorem cip_empSBound : ComputableInPolyTime empSBound encUnary encNat := by
  change ComputableInPolyTime (fun n => empSBound n) encUnary encNat
  simp only [empSBound_eq]
  exact binary_two_pow

theorem cip_empCBound : ComputableInPolyTime empCBound encUnary encNat := by
  change ComputableInPolyTime (fun n => empCBound n) encUnary encNat
  simp only [empCBound_eq]
  exact binary_two_pow.comp (unary_mul' (const 2) id')

theorem cip_empP0Count : ComputableInPolyTime empP0Count encUnary encNat := by
  change ComputableInPolyTime (fun n => empP0Count n) encUnary encNat
  simp only [empP0Count_eq]
  exact binary_mul' (binary_mul' cip_empTBound cip_empSBound)
    (unary_to_binary.comp cip_empPBound)

theorem cip_empP1Count : ComputableInPolyTime empP1Count encUnary encNat := by
  change ComputableInPolyTime (fun n => empP1Count n) encUnary encNat
  simp only [empP1Count_eq]
  exact binary_mul' (binary_mul' cip_empTBound cip_empSBound) cip_empCBound

theorem cip_empNumVerts : ComputableInPolyTime empNumVerts encUnary encNat := by
  change ComputableInPolyTime (fun n => empNumVerts n) encUnary encNat
  simp only [empNumVerts_eq]
  exact binary_add' cip_empP0Count cip_empP1Count

theorem cip_empEncodeP0 :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => empEncodeP0 p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) encNat) encUnary) encNat := by
  have h1 := fst (encPair (encPair encUnary encNat) encNat) encUnary
  have hn := h1.fst'.fst'
  have ht := h1.fst'.snd'
  have hs := h1.snd'
  have hp := snd (encPair (encPair encUnary encNat) encNat) encUnary
  simp only [empEncodeP0_eq]
  exact binary_add'
    (binary_mul' (binary_add' (binary_mul' ht (cip_empSBound.comp hn)) hs)
      (unary_to_binary.comp (cip_empPBound.comp hn)))
    (unary_to_binary.comp hp)

theorem cip_empEncodeP1 :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => empEncodeP1 p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) encNat) encNat) encNat := by
  have h1 := fst (encPair (encPair encUnary encNat) encNat) encNat
  have hn := h1.fst'.fst'
  have ht := h1.fst'.snd'
  have hs := h1.snd'
  have hc := snd (encPair (encPair encUnary encNat) encNat) encNat
  simp only [empEncodeP1_eq]
  exact binary_add'
    (binary_add' (cip_empP0Count.comp hn)
      (binary_mul' (binary_add' (binary_mul' ht (cip_empSBound.comp hn)) hs)
        (cip_empCBound.comp hn)))
    hc

theorem cip_empInitCode : ComputableInPolyTime empInitCode encFinATAInst encNat := by
  have hn : ComputableInPolyTime (fun A : FinATAInst => A.states.length) encFinATAInst encUnary :=
    (length_list _).comp cip_finATAInst_states
  have hinit := cip_finATAInst_init
  have hm := cip_empM.comp hn
  have htree : ComputableInPolyTime (fun A : FinATAInst => empInitTreeCode A.states.length A.init)
      encFinATAInst encNat := by
    simp only [empInitTreeCode_eq_pow]
    exact binary_pow' (unary_to_binary.comp (unary_add' hm (const 1)))
      (unary_add' hm (unary_mul' hinit (unary_add' (unary_mul' (const 2) hn) (const 1))))
  have hs : ComputableInPolyTime (fun A : FinATAInst => 2 ^ A.init) encFinATAInst encNat :=
    binary_two_pow.comp hinit
  have h := cip_empEncodeP0.comp (((hn.prod htree).prod hs).prod (const (encOut := encUnary) 0))
  exact h.of_enc_eq fun _ => congrArg encNat (by simp only [Function.comp_def,
    empInitCode_eq_encodeP0])

private theorem cip_empMaskToBoolList :
    ComputableInPolyTime (fun p : ℕ × ℕ => empMaskToBoolList p.1 p.2)
      (encPair encUnary encNat) (encList encBool) := by
  simp only [empMaskToBoolList_eq]
  exact mapWithInput (range.comp (fst encUnary encNat))
    (binary_testBit ((fst (encPair encUnary encNat) encUnary).snd')
      (snd (encPair encUnary encNat) encUnary))

private theorem cip_empBitsToNat :
    ComputableInPolyTime empBitsToNat (encList encBool) encNat := by
  have hrev : ComputableInPolyTime (List.reverse (α := Bool)) (encList encBool)
      (encList encBool) := listReverse encBool
  have hacc := fst encNat encBool
  have hb := snd encNat encBool
  have hbit : ComputableInPolyTime (fun p : ℕ × Bool => p.2.toNat) (encPair encNat encBool)
      encNat := unary_to_binary.comp (bool_toUnary.comp hb)
  have hstep : ComputableInPolyTime (fun p : ℕ × Bool => 2 * p.1 + p.2.toNat)
      (encPair encNat encBool) encNat :=
    binary_add' (binary_mul' (const 2) hacc) hbit
  have hfold := foldl_of_bounded_growth (encA := encBool) (encL := encList encBool) (encB := encNat)
    (list := List.reverse) (init := fun _ => 0) (step := fun acc b => 2 * acc + b.toNat)
    hrev (const 0) hstep (growth := 1) (fun acc b => by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr ?_
      have hlt := Nat.lt_size_self acc
      have hb' := Bool.toNat_le b
      rw [Nat.pow_succ]
      omega)
  exact hfold.of_enc_eq fun _ => rfl

theorem cip_empDigitsToNat :
    ComputableInPolyTime (fun p : ℕ × List ℕ => empDigitsToNat p.1 p.2)
      (encPair encUnary (encList encUnary)) encNat := by
  have hbase : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1)
      (encPair encUnary (encList encUnary)) encNat :=
    unary_to_binary.comp (fst encUnary (encList encUnary))
  have hlist : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.reverse)
      (encPair encUnary (encList encUnary)) (encList encUnary) :=
    (listReverse encUnary).comp (snd encUnary (encList encUnary))
  have houter := fst (encPair encNat encNat) encUnary
  have hd := snd (encPair encNat encNat) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => q.1.2 * q.1.1 + q.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    binary_add' (binary_mul' houter.snd' houter.fst') (unary_to_binary.comp hd)
  have hgrowth : PolyBounded
      (fun p : ℕ × List ℕ => (encPair encUnary (encList encUnary) p).length)
      (fun p => p.1.size + (encList encUnary p.2).length + 1) := by
    have h1 : PolyBounded
        (fun p : ℕ × List ℕ => (encPair encUnary (encList encUnary) p).length)
        (fun p => (encNat p.1).length) := hbase.polyBounded_length
    have h2 : PolyBounded
        (fun p : ℕ × List ℕ => (encPair encUnary (encList encUnary) p).length)
        (fun p => (encList encUnary p.2).length) :=
      (snd encUnary (encList encUnary)).polyBounded_length
    have h1' : PolyBounded
        (fun p : ℕ × List ℕ => (encPair encUnary (encList encUnary) p).length)
        (fun p => p.1.size) := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using h1
    exact (h1'.add h2).add (.const 1)
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encP := encNat) (encB := encNat) (par := Prod.fst) (list := fun p => p.2.reverse)
    (init := fun _ => 0) (step := fun base acc d => acc * base + d)
    hbase hlist (const 0) hstep hgrowth (fun p acc d hd_mem => by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      have hd_orig : d ∈ p.2 := List.mem_reverse.mp hd_mem
      have hd_len : d ≤ (encList encUnary p.2).length := by
        simpa [encUnary_apply] using
          SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) p.2 d
            hd_orig
      have hd_size : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
      have h1 := Nat.size_add_le (acc * p.1) d
      have h2 := Nat.size_mul_le acc p.1
      omega)
  simpa only [empDigitsToNat_eq_foldl] using hfold

/-! ### Part 3: Local Reachability, Validity, and Bad-Branch Transition -/

private theorem cip_empPrioA :
    ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => empPrioA p.1 p.2)
      (encPair encATAStates encUnary) encUnary := by
  have hst := fst encATAStates encUnary
  have hq := snd encATAStates encUnary
  have hn := (length_list _).comp hst
  have hpv : ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => (p.1.getD p.2 (0, 0, 0, 0, 0)).1)
      (encPair encATAStates encUnary) encNat :=
    (listGetDWithInput hst hq (0, 0, 0, 0, 0)).fst'
  have hcnt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        (List.range p.1.length).countP fun u =>
          decide ((p.1.getD u (0, 0, 0, 0, 0)).1 < (p.1.getD p.2 (0, 0, 0, 0, 0)).1))
      (encPair encATAStates encUnary) encUnary := by
    refine countPWithInput (range.comp hn) ?_
    have hp := fst (encPair encATAStates encUnary) encUnary
    have hu := snd (encPair encATAStates encUnary) encUnary
    have hpu := (listGetDWithInput hp.fst' hu (0, 0, 0, 0, 0)).fst'
    exact binary_lt' hpu (hpv.comp hp)
  have hmod := cip_binary_mod_pos_unary hpv (const 2) (fun _ => by omega)
  simp only [empPrioA_eq_countP]
  exact unary_add' (unary_mul' (const 2) hcnt) hmod

private theorem cip_empLocalEdge :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => empLocalEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encATAStates encNat) encUnary) (encList encUnary) := by
  have h1 := fst (encPair encATAStates encNat) encUnary
  have hst := h1.fst'
  have hc := h1.snd'
  have hq := snd (encPair encATAStates encNat) encUnary
  have hn := (length_list _).comp hst
  have hent := listGetDWithInput hst hq (0, 0, 0, 0, 0)
  have htag := hent.snd'.fst'
  have hq1 := hent.snd'.snd'.snd'.fst'
  have hq2 := hent.snd'.snd'.snd'.snd'
  have hbit := binary_testBit hc (unary_add' hn hq)
  have h4 := unary_beq htag (const 4)
  have h7 := unary_beq htag (const 7)
  have h8 := unary_beq htag (const 8)
  have hl4 := (cons encUnary).comp (hq1.prod (const []))
  have hl7 := (cons encUnary).comp (hq1.prod ((cons encUnary).comp (hq2.prod (const []))))
  have hl8 := (cons encUnary).comp ((hbit.ite hq2 hq1).prod (const []))
  simp only [empLocalEdge_eq_ite]
  exact h4.ite hl4 (h7.ite hl7 (h8.ite hl8 (const [])))

private theorem cip_empReachStep :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List Bool => empReachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encATAStates encNat) (encList encBool)) (encList encBool) := by
  have h1 := fst (encPair encATAStates encNat) (encList encBool)
  have hst := h1.fst'
  have hn := (length_list _).comp hst
  simp only [empReachStep_eq_map]
  refine mapWithInput (range.comp hn) ?_
  have hp := fst (encPair (encPair encATAStates encNat) (encList encBool)) encUnary
  have hr := snd (encPair (encPair encATAStates encNat) (encList encBool)) encUnary
  have hcur := hp.snd'
  have hcurR := listGetDWithInput hcur hr false
  have hst' := hp.fst'.fst'
  have hn' := (length_list _).comp hst'
  have hany : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List Bool) × ℕ =>
        (List.range q.1.1.1.length).any fun u =>
          q.1.2.getD u false && (empLocalEdge q.1.1.1 q.1.1.2 u).any (· == q.2))
      (encPair (encPair (encPair encATAStates encNat) (encList encBool)) encUnary) encBool := by
    refine anyWithInput (range.comp hn') ?_
    have ha := fst (encPair (encPair (encPair encATAStates encNat) (encList encBool)) encUnary)
      encUnary
    have hu := snd (encPair (encPair (encPair encATAStates encNat) (encList encBool)) encUnary)
      encUnary
    have hcu := listGetDWithInput ha.fst'.snd' hu false
    have hedg := cip_empLocalEdge.comp (ha.fst'.fst'.prod hu)
    have heq : ComputableInPolyTime
        (fun w : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
          (empLocalEdge w.1.1.1.1 w.1.1.1.2 w.2).any (· == w.1.2))
        (encPair (encPair (encPair (encPair encATAStates encNat) (encList encBool)) encUnary)
          encUnary) encBool := by
      refine anyWithInput hedg ?_
      let encW := encPair (encPair (encPair (encPair encATAStates encNat) (encList encBool))
        encUnary) encUnary
      exact unary_beq (snd encW encUnary) (fst encW encUnary).fst'.snd'
    exact bool_and.comp (hcu.prod heq)
  exact bool_or' hcurR hany

private theorem empReachStep_length (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode : ℕ)
    (cur : List Bool) : (empReachStep st cCode cur).length = st.length := by
  simp [empReachStep_eq_map]

theorem cip_empReachLocal :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => empReachLocal p.1.1 p.1.2 p.2)
      (encPair (encPair encATAStates encNat) encNat) (encList encBool) := by
  have h1 := fst (encPair encATAStates encNat) encNat
  have hs := snd (encPair encATAStates encNat) encNat
  have hn := (length_list _).comp h1.fst'
  have hinit : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => empMaskToBoolList p.1.1.length p.2)
      (encPair (encPair encATAStates encNat) encNat) (encList encBool) :=
    cip_empMaskToBoolList.comp (hn.prod hs)
  have hbound : PolyBounded
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        (encPair (encPair encATAStates encNat) encNat p).length)
      (fun p => p.1.1.length * 3) := hn.polyBounded.mul (.const 3)
  have hlen_iter : ∀ (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode sCode i : ℕ),
      ((empReachStep st cCode)^[i] (empMaskToBoolList st.length sCode)).length = st.length := by
    intro st cCode sCode i
    cases i with
    | zero => simp [empMaskToBoolList_eq]
    | succ i => rw [Function.iterate_succ_apply']; exact empReachStep_length st cCode _
  simp only [empReachLocal_eq_iter]
  exact iterateWith (step := fun p cur => empReachStep p.1 p.2 cur)
    h1 hn hinit cip_empReachStep hbound (fun p i _ => by
      have hle := length_encList_le encBool
        ((empReachStep p.1.1 p.1.2)^[i] (empMaskToBoolList p.1.1.length p.2)) (b := 1)
        (fun _ _ => by simp)
      rw [hlen_iter] at hle
      exact hle)

private theorem cip_empCanReachLeStep :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × List Bool =>
        empCanReachLeStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encATAStates encNat) encUnary) (encList encBool))
      (encList encBool) := by
  let enc0 := encPair (encPair (encPair encATAStates encNat) encUnary) (encList encBool)
  have h1 := fst (encPair (encPair encATAStates encNat) encUnary) (encList encBool)
  have hn := (length_list _).comp h1.fst'.fst'
  simp only [empCanReachLeStep_eq_map]
  refine mapWithInput (range.comp hn) ?_
  have hp := fst enc0 encUnary
  have hr := snd enc0 encUnary
  have hcurR := listGetDWithInput hp.snd' hr false
  have hleP := unary_le' (cip_empPrioA.comp (hp.fst'.fst'.fst'.prod hr)) hp.fst'.snd'
  have hn' := (length_list _).comp hp.fst'.fst'.fst'
  have hany : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
        (List.range q.1.1.1.1.length).any fun u =>
          q.1.2.getD u false && (empLocalEdge q.1.1.1.1 q.1.1.1.2 u).any (· == q.2))
      (encPair enc0 encUnary) encBool := by
    refine anyWithInput (range.comp hn') ?_
    have ha := fst (encPair enc0 encUnary) encUnary
    have hu := snd (encPair enc0 encUnary) encUnary
    have hcu := listGetDWithInput ha.fst'.snd' hu false
    have hedg := cip_empLocalEdge.comp (ha.fst'.fst'.fst'.prod hu)
    have heq : ComputableInPolyTime
        (fun w : ((((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
          (empLocalEdge w.1.1.1.1.1 w.1.1.1.1.2 w.2).any (· == w.1.2))
        (encPair (encPair enc0 encUnary) encUnary) encBool := by
      refine anyWithInput hedg ?_
      exact unary_beq (snd (encPair (encPair enc0 encUnary) encUnary) encUnary)
        (fst (encPair (encPair enc0 encUnary) encUnary) encUnary).fst'.snd'
    exact bool_and.comp (hcu.prod heq)
  exact bool_or' hcurR (bool_and.comp (hleP.prod hany))

private theorem cip_empCanReachLe_init :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.length).map fun r => decide (r = p.2 ∧ empPrioA p.1.1.1 p.2 ≤ p.1.2))
      (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) (encList encBool) := by
  let enc0 := encPair (encPair (encPair encATAStates encNat) encUnary) encUnary
  have h1 := fst (encPair (encPair encATAStates encNat) encUnary) encUnary
  have hn := (length_list _).comp h1.fst'.fst'
  refine mapWithInput (range.comp hn) ?_
  have hp := fst enc0 encUnary
  have hr := snd enc0 encUnary
  have hreq := decide_eq' hr hp.snd'
  have hle := unary_le' (cip_empPrioA.comp (hp.fst'.fst'.fst'.prod hp.snd')) hp.fst'.snd'
  have h := bool_and.comp (hreq.prod hle)
  exact h.of_enc_eq fun x => congrArg encBool (by simp only [Function.comp_def, Bool.decide_and])

private theorem cip_empCanReachLe :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        empCanReachLe p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) (encList encBool) := by
  have h1 := fst (encPair (encPair encATAStates encNat) encUnary) encUnary
  have hn := (length_list _).comp h1.fst'.fst'
  have hbound : PolyBounded
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary p).length)
      (fun p => p.1.1.1.length * 3) := hn.polyBounded.mul (.const 3)
  have hlen_iter : ∀ (st : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cCode p : ℕ) (init : List Bool) (i : ℕ),
      init.length = st.length →
      ((empCanReachLeStep st cCode p)^[i] init).length = st.length := by
    intro st cCode p init i hi
    cases i with
    | zero => exact hi
    | succ i =>
      rw [Function.iterate_succ_apply']
      simp only [empCanReachLeStep_eq_map, List.length_map, List.length_range]
  let stepFn : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) → List Bool → List Bool :=
    fun p cur => empCanReachLeStep p.1.1 p.1.2 p.2 cur
  have hstep : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × List Bool => stepFn p.1 p.2)
      (encPair (encPair (encPair encATAStates encNat) encUnary) (encList encBool))
      (encList encBool) := cip_empCanReachLeStep
  have h := @ComputableInPolyTime.iterateWith
    (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) (List Bool)
    ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)
    (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary)
    (encList encBool) (encPair (encPair encATAStates encNat) encUnary)
    Prod.fst (fun p => p.1.1.1.length)
    (fun p => (List.range p.1.1.1.length).map fun r =>
      decide (r = p.2 ∧ empPrioA p.1.1.1 p.2 ≤ p.1.2))
    stepFn h1 hn cip_empCanReachLe_init hstep (fun p => p.1.1.1.length * 3) hbound
    (fun p i _ => by
      refine (length_encList_le encBool _ (b := 1)
        (fun _ _ => by simp only [encBool_apply, List.length_singleton, le_refl])).trans ?_
      rw [hlen_iter _ _ _ _ i (by simp only [List.length_map, List.length_range])])
  exact h.of_enc_eq fun p => congrArg (encList encBool) (by rw [empCanReachLe_eq_iter])

private theorem cip_empCanReachPosLe :
    ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        empCanReachPosLe p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary)
      encBool := by
  let enc0 := encPair (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary
  have h1 := fst (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary
  have hle := unary_le' (cip_empPrioA.comp (h1.fst'.fst'.fst'.prod h1.snd')) h1.fst'.snd'
  have hedg := cip_empLocalEdge.comp (h1.fst'.fst'.prod h1.snd')
  have hany : ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        (empLocalEdge p.1.1.1.1 p.1.1.1.2 p.1.2).any fun u =>
          (empCanReachLe p.1.1.1.1 p.1.1.1.2 p.1.1.2 u).getD p.2 false)
      enc0 encBool := by
    refine anyWithInput hedg ?_
    have hp := fst enc0 encUnary
    have hu := snd enc0 encUnary
    exact listGetDWithInput (cip_empCanReachLe.comp (hp.fst'.fst'.prod hu)) hp.snd' false
  simp only [empCanReachPosLe_eq_and]
  exact bool_and.comp (hle.prod hany)

private theorem cip_empCanReachEq :
    ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        empCanReachEq p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary)
      encBool := by
  let enc0 := encPair (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary
  have h1 := fst (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary
  have hn := (length_list _).comp h1.fst'.fst'.fst'
  simp only [empCanReachEq_eq_any]
  refine anyWithInput (range.comp hn) ?_
  have hp := fst enc0 encUnary
  have hy := snd enc0 encUnary
  have hpy := decide_eq' (cip_empPrioA.comp (hp.fst'.fst'.fst'.fst'.prod hy)) hp.fst'.fst'.snd'
  have hqy := listGetDWithInput (cip_empCanReachLe.comp hp.fst') hy false
  have hyr := listGetDWithInput (cip_empCanReachLe.comp (hp.fst'.fst'.prod hy)) hp.snd' false
  exact bool_and.comp ((bool_and.comp (hpy.prod hqy)).prod hyr)

theorem cip_empIsValidLocal :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => empIsValidLocal p.1.1 p.1.2 p.2)
      (encPair (encPair encATAStates encNat) encNat) encBool := by
  have h1 := fst (encPair encATAStates encNat) encNat
  have hst := h1.fst'
  have hs := h1.snd'
  have hc := snd (encPair encATAStates encNat) encNat
  have hn := (length_list _).comp hst
  have hreach := cip_empReachLocal.comp ((hst.prod hc).prod hs)
  have hpart1 : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.length).all fun q₁ =>
          let e₁ := p.1.1.getD q₁ (0, 0, 0, 0, 0)
          (List.range p.1.1.length).all fun q₂ =>
            let e₂ := p.1.1.getD q₂ (0, 0, 0, 0, 0)
            if (e₁.2.1 == 2 || e₁.2.1 == 3) && (e₂.2.1 == 2 || e₂.2.1 == 3) &&
                decide (e₁.2.2.1 = e₂.2.2.1) then
              p.2.testBit q₁ == p.2.testBit q₂
            else true)
      (encPair (encPair encATAStates encNat) encNat) encBool := by
    refine cip_allWithInput (range.comp hn) ?_
    have hp := fst (encPair (encPair encATAStates encNat) encNat) encUnary
    have hn' := (length_list _).comp hp.fst'.fst'
    refine cip_allWithInput (range.comp hn') ?_
    have ha := fst (encPair (encPair (encPair encATAStates encNat) encNat) encUnary) encUnary
    have hq2 := snd (encPair (encPair (encPair encATAStates encNat) encNat) encUnary) encUnary
    have hq1 := ha.snd'
    have hst' := ha.fst'.fst'.fst'
    have hc' := ha.fst'.snd'
    have he1 := listGetDWithInput hst' hq1 (0, 0, 0, 0, 0)
    have he2 := listGetDWithInput hst' hq2 (0, 0, 0, 0, 0)
    have hl1 := bool_or' (unary_beq he1.snd'.fst' (const 2)) (unary_beq he1.snd'.fst' (const 3))
    have hl2 := bool_or' (unary_beq he2.snd'.fst' (const 2)) (unary_beq he2.snd'.fst' (const 3))
    have hpeq := decide_eq' he1.snd'.snd'.fst' he2.snd'.snd'.fst'
    have hcond := bool_and.comp ((bool_and.comp (hl1.prod hl2)).prod hpeq)
    have hbeq := ComputableInPolyTime.beq (binary_testBit hc' hq1) (binary_testBit hc' hq2)
    exact hcond.ite hbeq (const true)
  have hpart2 : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.length).all fun q =>
          if (empReachLocal p.1.1 p.2 p.1.2).getD q false then
            let tag := (p.1.1.getD q (0, 0, 0, 0, 0)).2.1
            let litOk :=
              if tag == 0 then false
              else if tag == 2 then p.2.testBit q
              else if tag == 3 then !(p.2.testBit q)
              else true
            let pq := empPrioA p.1.1 q
            litOk && (if pq % 2 == 1 then !(empCanReachPosLe p.1.1 p.2 pq q q) else true)
          else true)
      (encPair (encPair encATAStates encNat) encNat) encBool := by
    refine cip_allWithInput (range.comp hn) ?_
    have hp := fst (encPair (encPair encATAStates encNat) encNat) encUnary
    have hq := snd (encPair (encPair encATAStates encNat) encNat) encUnary
    have hst' := hp.fst'.fst'
    have hc' := hp.snd'
    have hrq := listGetDWithInput (hreach.comp hp) hq false
    have htag := (listGetDWithInput hst' hq (0, 0, 0, 0, 0)).snd'.fst'
    have hbit := binary_testBit hc' hq
    have hlit := (unary_beq htag (const 0)).ite (const false)
      ((unary_beq htag (const 2)).ite hbit
        ((unary_beq htag (const 3)).ite (bool_not.comp hbit) (const true)))
    have hpq := cip_empPrioA.comp (hst'.prod hq)
    have hodd := unary_beq (cip_unary_mod hpq (const 2)) (const 1)
    have hcyc := bool_not.comp
      (cip_empCanReachPosLe.comp ((((hst'.prod hc').prod hpq).prod hq).prod hq))
    have hbody := bool_and.comp (hlit.prod (hodd.ite hcyc (const true)))
    exact hrq.ite hbody (const true)
  simp only [empIsValidLocal_eq_and]
  exact bool_and.comp (hpart1.prod hpart2)

theorem cip_empNextActive :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        empNextActive p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encATAStates encNat) encNat) encUnary) encNat := by
  let enc0 := encPair (encPair (encPair encATAStates encNat) encNat) encUnary
  have h1 := fst (encPair (encPair encATAStates encNat) encNat) encUnary
  have hst := h1.fst'.fst'
  have hn := (length_list _).comp hst
  have hbs : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.length).map fun q' =>
          ((p.1.1.1.getD p.2 (0, 0, 0, 0, 0)).2.1 == 6 &&
            (p.1.1.1.getD p.2 (0, 0, 0, 0, 0)).2.2.2.1 == q') ||
          (List.range p.1.1.1.length).any fun b =>
            (empReachLocal p.1.1.1 p.1.1.2 p.1.2).getD b false &&
            (p.1.1.1.getD b (0, 0, 0, 0, 0)).2.1 == 5 &&
            (p.1.1.1.getD b (0, 0, 0, 0, 0)).2.2.2.1 == q')
      enc0 (encList encBool) := by
    refine mapWithInput (range.comp hn) ?_
    have hp := fst enc0 encUnary
    have hq' := snd enc0 encUnary
    have hst' := hp.fst'.fst'.fst'
    have hd' := hp.snd'
    have hdEnt := listGetDWithInput hst' hd' (0, 0, 0, 0, 0)
    have hdiam := bool_and.comp
      ((unary_beq hdEnt.snd'.fst' (const 6)).prod (unary_beq hdEnt.snd'.snd'.snd'.fst' hq'))
    have hn' := (length_list _).comp hst'
    have hbox : ComputableInPolyTime
        (fun w : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range w.1.1.1.1.length).any fun b =>
            (empReachLocal w.1.1.1.1 w.1.1.1.2 w.1.1.2).getD b false &&
            (w.1.1.1.1.getD b (0, 0, 0, 0, 0)).2.1 == 5 &&
            (w.1.1.1.1.getD b (0, 0, 0, 0, 0)).2.2.2.1 == w.2)
        (encPair enc0 encUnary) encBool := by
      refine anyWithInput (range.comp hn') ?_
      have ha := fst (encPair enc0 encUnary) encUnary
      have hb := snd (encPair enc0 encUnary) encUnary
      have hr := listGetDWithInput (cip_empReachLocal.comp ha.fst'.fst') hb false
      have hbEnt := listGetDWithInput ha.fst'.fst'.fst'.fst' hb (0, 0, 0, 0, 0)
      have hb5 := unary_beq hbEnt.snd'.fst' (const 5)
      have hbt := unary_beq hbEnt.snd'.snd'.snd'.fst' ha.snd'
      exact bool_and.comp ((bool_and.comp (hr.prod hb5)).prod hbt)
    exact bool_or' hdiam hbox
  have h := cip_empBitsToNat.comp hbs
  refine h.of_enc_eq fun p => ?_
  simp only [Function.comp_def, empNextActive_eq_bits, Bool.and_assoc]

theorem cip_empBadBranchStep :
    ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        empBadBranchStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary)
      encBool := by
  let enc0 := encPair (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary
  have h1 := fst (encPair (encPair (encPair encATAStates encNat) encUnary) encUnary) encUnary
  have hn := (length_list _).comp h1.fst'.fst'.fst'
  simp only [empBadBranchStep_eq_any]
  refine anyWithInput (range.comp hn) ?_
  have hp := fst enc0 encUnary
  have hx := snd enc0 encUnary
  have hst := hp.fst'.fst'.fst'.fst'
  have hc := hp.fst'.fst'.fst'.snd'
  have hd := hp.fst'.fst'.snd'
  have hs := hp.fst'.snd'
  have hs' := hp.snd'
  have hn' := (length_list _).comp hst
  have hmodBase := unary_add' (unary_mul' (const 2) hn') (const 1)
  have hq' := cip_unary_div hs' hmodBase
  have hdEnt := listGetDWithInput hst hd (0, 0, 0, 0, 0)
  have hxEnt := listGetDWithInput hst hx (0, 0, 0, 0, 0)
  have hdx := bool_and.comp
    ((bool_and.comp ((unary_beq hx hd).prod (unary_beq hdEnt.snd'.fst' (const 6)))).prod
      (unary_beq hdEnt.snd'.snd'.snd'.fst' hq'))
  have hbx := bool_and.comp
    ((unary_beq hxEnt.snd'.fst' (const 5)).prod (unary_beq hxEnt.snd'.snd'.snd'.fst' hq'))
  have hpart1 := bool_or' hdx hbx
  have hpart2 : ComputableInPolyTime
      (fun w : ((((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range (2 * w.1.1.1.1.1.length)).any fun p =>
          empCanReachEq w.1.1.1.1.1 w.1.1.1.1.2 p (w.1.1.2 / (2 * w.1.1.1.1.1.length + 1)) w.2 &&
          if w.1.1.2 % (2 * w.1.1.1.1.1.length + 1) == 0 then
            decide (w.1.2 % (2 * w.1.1.1.1.1.length + 1) = 0 ∨
              0 < w.1.2 % (2 * w.1.1.1.1.1.length + 1) ∧
                w.1.2 % (2 * w.1.1.1.1.1.length + 1) % 2 = 1)
          else
            let k := (w.1.1.2 % (2 * w.1.1.1.1.1.length + 1) - 1) / 2
            decide (p ≤ 2 * k + 1 ∧
              w.1.2 % (2 * w.1.1.1.1.1.length + 1) =
                if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1))
      (encPair enc0 encUnary) encBool := by
    refine anyWithInput (range.comp (unary_mul' (const 2) hn')) ?_
    have ha := fst (encPair enc0 encUnary) encUnary
    have hpr := snd (encPair enc0 encUnary) encUnary
    have hst'' := ha.fst'.fst'.fst'.fst'.fst'
    have hc'' := ha.fst'.fst'.fst'.fst'.snd'
    have hs'' := ha.fst'.fst'.snd'
    have hs''' := ha.fst'.snd'
    have hx'' := ha.snd'
    have hn'' := (length_list _).comp hst''
    have hmb := unary_add' (unary_mul' (const 2) hn'') (const 1)
    have hq'' := cip_unary_div hs'' hmb
    have hmode := cip_unary_mod hs'' hmb
    have hmode' := cip_unary_mod hs''' hmb
    have hreachEq := cip_empCanReachEq.comp
      ((((hst''.prod hc'').prod hpr).prod hq'').prod hx'')
    have hbr0 : ComputableInPolyTime
        (fun z : (((((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (z.1.1.2 % (2 * z.1.1.1.1.1.1.length + 1) = 0 ∨
            0 < z.1.1.2 % (2 * z.1.1.1.1.1.1.length + 1) ∧
              z.1.1.2 % (2 * z.1.1.1.1.1.1.length + 1) % 2 = 1))
        (encPair (encPair (encPair (encPair (encPair (encPair encATAStates encNat) encUnary)
          encUnary) encUnary) encUnary) encUnary) encBool := by
      have h0 := decide_eq' hmode' (const 0)
      have hpos := unary_lt' (const 0) hmode'
      have hodd := decide_eq' (cip_unary_mod hmode' (const 2)) (const 1)
      have h := bool_or' h0 (bool_and.comp (hpos.prod hodd))
      refine h.of_enc_eq fun z => ?_
      simp [Bool.decide_or, Bool.decide_and]
    have hk := cip_unary_div (unary_sub' hmode (const 1)) (const 2)
    have h2k1 := unary_add' (unary_mul' (const 2) hk) (const 1)
    have h2k2 := unary_add' (unary_mul' (const 2) hk) (const 2)
    have hbr1 : ComputableInPolyTime
        (fun z : (((((List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let k := (z.1.1.1.2 % (2 * z.1.1.1.1.1.1.length + 1) - 1) / 2
          decide (z.2 ≤ 2 * k + 1 ∧
            z.1.1.2 % (2 * z.1.1.1.1.1.1.length + 1) =
              if z.2 = 2 * k + 1 then 2 * k + 2 else 2 * k + 1))
        (encPair (encPair (encPair (encPair (encPair (encPair encATAStates encNat) encUnary)
          encUnary) encUnary) encUnary) encUnary) encBool := by
      have hle := unary_le' hpr h2k1
      have htar := (decide_eq' hpr h2k1).ite h2k2 h2k1
      have heq := decide_eq' hmode' htar
      have h := bool_and.comp (hle.prod heq)
      refine h.of_enc_eq fun z => ?_
      simp only [Function.comp_def, Bool.decide_and, decide_eq_true_eq]
    exact bool_and.comp (hreachEq.prod ((unary_beq hmode (const 0)).ite hbr0 hbr1))
  exact bool_and.comp (hpart1.prod hpart2)

end Papers.arxiv_1602_00912
