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

public import Papers.arxiv_1602_00912.ATAWordUP
public import Papers.arxiv_1602_00912.Translation

import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Polynomial-Time $\mu$-Calculus to ATA Translation and `UP ∩ co-UP` Model Checking

Provides an injective preorder Polish bit-string encoding of well-formed modal $\mu$-calculus
formulas (`FinMuFormula`) and a polynomial-time translation `muToATA : FinMuFormula → FinATAInst`
together with the general parity-game bisimulation theorem `parityGame_bisim_playerWinsOn`.
Soundness/completeness of `muToATA` and the resulting `UP ∩ co-UP` model-checking theorem live in
`MuWordUP.lean`; the same `muToATA` reduction also feeds the `EXPTIME` satisfiability theorem in
`EmptinessExpTime.lean`.

## Main definitions

- `MuFormula.toTokens`: injective preorder Polish token encoding of `MuFormula ℕ`.
- `FinMuFormula`, `encFinMuFormula`, `FinMuMCInst`, `encFinMuMCInst`, `muModelChecking`.
- `muToATA`: polynomial-time occurrence-based translation from `FinMuFormula` to `FinATAInst`.

## Main results

- `parityGame_bisim_playerWinsOn`: general parity-game bisimulation preserving winning regions.
- `cip_muToATA`: `muToATA` is `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Preorder Polish Encoding of Modal $\mu$-Calculus Formulas -/

/-- Preorder Polish token list of a `MuFormula ℕ`:
`0`: `.bot`, `1`: `.top`, `2`: `.var p`, `3`: `.negVar p`,
`4`: `.or`, `5`: `.and`, `6`: `.box`, `7`: `.diamond`, `8`: `.mu p`, `9`: `.nu p`. -/
@[expose] def MuFormula.toTokens : MuFormula ℕ → List (ℕ × ℕ)
  | .bot => [(0, 0)]
  | .top => [(1, 0)]
  | .var p => [(2, p)]
  | .negVar p => [(3, p)]
  | .or φ₁ φ₂ => (4, 0) :: φ₁.toTokens ++ φ₂.toTokens
  | .and φ₁ φ₂ => (5, 0) :: φ₁.toTokens ++ φ₂.toTokens
  | .box φ => (6, 0) :: φ.toTokens
  | .diamond φ => (7, 0) :: φ.toTokens
  | .mu p φ => (8, p) :: φ.toTokens
  | .nu p φ => (9, p) :: φ.toTokens

@[simp] theorem MuFormula.toTokens_bot : (MuFormula.bot : MuFormula ℕ).toTokens = [(0, 0)] := rfl
@[simp] theorem MuFormula.toTokens_top : (MuFormula.top : MuFormula ℕ).toTokens = [(1, 0)] := rfl
@[simp] theorem MuFormula.toTokens_var (p : ℕ) : (MuFormula.var p).toTokens = [(2, p)] := rfl
@[simp] theorem MuFormula.toTokens_negVar (p : ℕ) : (MuFormula.negVar p).toTokens = [(3, p)] := rfl
@[simp] theorem MuFormula.toTokens_or (φ₁ φ₂ : MuFormula ℕ) :
    (MuFormula.or φ₁ φ₂).toTokens = (4, 0) :: φ₁.toTokens ++ φ₂.toTokens := rfl
@[simp] theorem MuFormula.toTokens_and (φ₁ φ₂ : MuFormula ℕ) :
    (MuFormula.and φ₁ φ₂).toTokens = (5, 0) :: φ₁.toTokens ++ φ₂.toTokens := rfl
@[simp] theorem MuFormula.toTokens_box (φ : MuFormula ℕ) :
    (MuFormula.box φ).toTokens = (6, 0) :: φ.toTokens := rfl
@[simp] theorem MuFormula.toTokens_diamond (φ : MuFormula ℕ) :
    (MuFormula.diamond φ).toTokens = (7, 0) :: φ.toTokens := rfl
@[simp] theorem MuFormula.toTokens_mu (p : ℕ) (φ : MuFormula ℕ) :
    (MuFormula.mu p φ).toTokens = (8, p) :: φ.toTokens := rfl
@[simp] theorem MuFormula.toTokens_nu (p : ℕ) (φ : MuFormula ℕ) :
    (MuFormula.nu p φ).toTokens = (9, p) :: φ.toTokens := rfl

theorem MuFormula.toTokens_length (φ : MuFormula ℕ) : φ.toTokens.length = φ.size := by
  induction φ with
  | bot | top | var _ | negVar _ => rfl
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [toTokens, List.cons_append, List.length_cons, List.length_append, ih₁, ih₂, size]
  | box φ ih | diamond φ ih | mu _ φ ih | nu _ φ ih =>
    simp only [toTokens, List.length_cons, ih, size]

private theorem MuFormula.toTokens_append_inj :
    ∀ {φ₁ φ₂ : MuFormula ℕ} {r₁ r₂ : List (ℕ × ℕ)},
      φ₁.toTokens ++ r₁ = φ₂.toTokens ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | .bot, .bot, _, _, h => by simpa [toTokens] using h
  | .top, .top, _, _, h => by simpa [toTokens] using h
  | .var p₁, .var p₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      true_and] at h
    exact ⟨congrArg MuFormula.var h.1, h.2⟩
  | .negVar p₁, .negVar p₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      true_and] at h
    exact ⟨congrArg MuFormula.negVar h.1, h.2⟩
  | .or a₁ b₁, .or a₂ b₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := toTokens_append_inj h
    obtain ⟨rfl, hr'⟩ := toTokens_append_inj hr
    exact ⟨rfl, hr'⟩
  | .and a₁ b₁, .and a₂ b₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := toTokens_append_inj h
    obtain ⟨rfl, hr'⟩ := toTokens_append_inj hr
    exact ⟨rfl, hr'⟩
  | .box a₁, .box a₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := toTokens_append_inj h
    exact ⟨rfl, hr⟩
  | .diamond a₁, .diamond a₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := toTokens_append_inj h
    exact ⟨rfl, hr⟩
  | .mu p₁ a₁, .mu p₂ a₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := toTokens_append_inj h.2
    exact ⟨by rw [h.1], hr⟩
  | .nu p₁ a₁, .nu p₂ a₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := toTokens_append_inj h.2
    exact ⟨by rw [h.1], hr⟩
  | .bot, .top, _, _, h | .bot, .var _, _, _, h | .bot, .negVar _, _, _, h
  | .bot, .or _ _, _, _, h | .bot, .and _ _, _, _, h | .bot, .box _, _, _, h
  | .bot, .diamond _, _, _, h | .bot, .mu _ _, _, _, h | .bot, .nu _ _, _, _, h
  | .top, .bot, _, _, h | .top, .var _, _, _, h | .top, .negVar _, _, _, h
  | .top, .or _ _, _, _, h | .top, .and _ _, _, _, h | .top, .box _, _, _, h
  | .top, .diamond _, _, _, h | .top, .mu _ _, _, _, h | .top, .nu _ _, _, _, h
  | .var _, .bot, _, _, h | .var _, .top, _, _, h | .var _, .negVar _, _, _, h
  | .var _, .or _ _, _, _, h | .var _, .and _ _, _, _, h | .var _, .box _, _, _, h
  | .var _, .diamond _, _, _, h | .var _, .mu _ _, _, _, h | .var _, .nu _ _, _, _, h
  | .negVar _, .bot, _, _, h | .negVar _, .top, _, _, h | .negVar _, .var _, _, _, h
  | .negVar _, .or _ _, _, _, h | .negVar _, .and _ _, _, _, h | .negVar _, .box _, _, _, h
  | .negVar _, .diamond _, _, _, h | .negVar _, .mu _ _, _, _, h | .negVar _, .nu _ _, _, _, h
  | .or _ _, .bot, _, _, h | .or _ _, .top, _, _, h | .or _ _, .var _, _, _, h
  | .or _ _, .negVar _, _, _, h | .or _ _, .and _ _, _, _, h | .or _ _, .box _, _, _, h
  | .or _ _, .diamond _, _, _, h | .or _ _, .mu _ _, _, _, h | .or _ _, .nu _ _, _, _, h
  | .and _ _, .bot, _, _, h | .and _ _, .top, _, _, h | .and _ _, .var _, _, _, h
  | .and _ _, .negVar _, _, _, h | .and _ _, .or _ _, _, _, h | .and _ _, .box _, _, _, h
  | .and _ _, .diamond _, _, _, h | .and _ _, .mu _ _, _, _, h | .and _ _, .nu _ _, _, _, h
  | .box _, .bot, _, _, h | .box _, .top, _, _, h | .box _, .var _, _, _, h
  | .box _, .negVar _, _, _, h | .box _, .or _ _, _, _, h | .box _, .and _ _, _, _, h
  | .box _, .diamond _, _, _, h | .box _, .mu _ _, _, _, h | .box _, .nu _ _, _, _, h
  | .diamond _, .bot, _, _, h | .diamond _, .top, _, _, h | .diamond _, .var _, _, _, h
  | .diamond _, .negVar _, _, _, h | .diamond _, .or _ _, _, _, h | .diamond _, .and _ _, _, _, h
  | .diamond _, .box _, _, _, h | .diamond _, .mu _ _, _, _, h | .diamond _, .nu _ _, _, _, h
  | .mu _ _, .bot, _, _, h | .mu _ _, .top, _, _, h | .mu _ _, .var _, _, _, h
  | .mu _ _, .negVar _, _, _, h | .mu _ _, .or _ _, _, _, h | .mu _ _, .and _ _, _, _, h
  | .mu _ _, .box _, _, _, h | .mu _ _, .diamond _, _, _, h | .mu _ _, .nu _ _, _, _, h
  | .nu _ _, .bot, _, _, h | .nu _ _, .top, _, _, h | .nu _ _, .var _, _, _, h
  | .nu _ _, .negVar _, _, _, h | .nu _ _, .or _ _, _, _, h | .nu _ _, .and _ _, _, _, h
  | .nu _ _, .box _, _, _, h | .nu _ _, .diamond _, _, _, h | .nu _ _, .mu _ _, _, _, h => by
    simp [toTokens] at h

/-- Well-formed modal $\mu$-calculus formulas over atomic propositions `ℕ`. -/
abbrev FinMuFormula := { φ : MuFormula ℕ // φ.WellFormed }

/-- Injective Polish bit-string encoding of `FinMuFormula`. -/
@[expose] def encFinMuFormula : FinMuFormula ↪ List Bool where
  toFun φ := encList (encPair encUnary encNat) φ.1.toTokens
  inj' φ₁ φ₂ h := by
    have htok := (encList (encPair encUnary encNat)).injective h
    have h1 := MuFormula.toTokens_append_inj (r₁ := []) (r₂ := []) (by simpa using htok)
    exact Subtype.ext h1.1

/-- Concrete instance of the modal $\mu$-calculus model-checking problem. -/
abbrev FinMuMCInst := FinMuFormula × FinKripkeInst

/-- Injective bit-string encoding of `FinMuMCInst`. -/
@[expose] def encFinMuMCInst : FinMuMCInst ↪ List Bool :=
  encPair encFinMuFormula encFinKripkeInst

/-- Model-checking problem for modal $\mu$-calculus (`main.tex:700-709`). -/
@[expose] def muModelChecking : Set FinMuMCInst :=
  { p | MuFormula.Satisfies p.2.toFinTS.toTransitionSystem ⟨p.2.init, p.2.hinit⟩ p.1.1 }

/-! ### Part 2: Zero-`foldl` Polynomial-Time `muToATA` Translation -/

/-- Predicate testing whether a Polish token is a binary connective (`.or` or `.and`). -/
@[expose] def isBinTok (t : ℕ × ℕ) : Bool := t.1 == 4 || t.1 == 5

/-- Predicate testing whether a Polish token is a nullary atom (`.bot`, `.top`, `.var`, `.negVar`).
-/
@[expose] def isNullTok (t : ℕ × ℕ) : Bool := decide (t.1 ≤ 3)

/-- End position `i + size(subAt i)` of the Polish subformula starting at index `i`. -/
@[expose] def tokEndPos (toks : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((List.range (toks.length + 1)).find? fun k =>
    decide (i < k) &&
      (1 + ((toks.drop i).take (k - i)).countP isBinTok ==
        ((toks.drop i).take (k - i)).countP isNullTok)).getD toks.length

/-- Innermost enclosing fixpoint binder index `j < i` binding variable `p`, if any. -/
@[expose] def tokEnclosingBinder (toks : List (ℕ × ℕ)) (i p : ℕ) : Option ℕ :=
  (List.range i).reverse.find? fun j =>
    let t := toks.getD j (0, 0)
    (t.1 == 8 || t.1 == 9) && decide (t.2 = p) && decide (i < tokEndPos toks j)

/-- Occurrence-indexed ATA state table for a Polish token list `toks`. -/
@[expose] def muToATAStates (toks : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let m := toks.length
  (List.range m).map fun i =>
    let t := toks.getD i (0, 0)
    if t.1 == 0 then (0, 0, 0, 0, 0)
    else if t.1 == 1 then (0, 1, 0, 0, 0)
    else if t.1 == 2 then
      (tokEnclosingBinder toks i t.2).elim (0, 2, t.2, 0, 0) fun j => (0, 4, 0, j, 0)
    else if t.1 == 3 then (0, 3, t.2, 0, 0)
    else if t.1 == 4 then (0, 8, 0, i + 1, tokEndPos toks (i + 1))
    else if t.1 == 5 then (0, 7, 0, i + 1, tokEndPos toks (i + 1))
    else if t.1 == 6 then (0, 5, 0, i + 1, 0)
    else if t.1 == 7 then (0, 6, 0, i + 1, 0)
    else if t.1 == 8 then (2 * (m - i) + 1, 4, 0, i + 1, 0)
    else (2 * (m - i), 4, 0, i + 1, 0)

/-! #### Polish Span Invariants -/

private theorem toTokens_balance_and_prefix (φ : MuFormula ℕ) :
    (1 + φ.toTokens.countP isBinTok = φ.toTokens.countP isNullTok) ∧
    (∀ d, 0 < d → d < φ.size →
      (φ.toTokens.take d).countP isNullTok < 1 + (φ.toTokens.take d).countP isBinTok) := by
  induction φ with
  | bot | top | var _ | negVar _ =>
    refine ⟨by simp [isBinTok, isNullTok], fun d h1 h2 => ?_⟩
    simp at h2; omega
  | box ψ ih | diamond ψ ih | mu _ ψ ih | nu _ ψ ih =>
    refine ⟨by simpa [isBinTok, isNullTok] using ih.1, fun d h1 h2 => ?_⟩
    cases d with
    | zero => omega
    | succ d' =>
      simp only [MuFormula.toTokens, List.take_succ_cons, List.countP_cons, isBinTok, isNullTok,
        Bool.false_eq_true, ↓reduceIte, Nat.reduceLeDiff, decide_false, Nat.add_zero]
      by_cases hd0 : d' = 0
      · subst hd0; simp
      · have hdlt : d' < ψ.size := by simp at h2; omega
        exact ih.2 d' (by omega) hdlt
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    constructor
    · simp only [MuFormula.toTokens, List.cons_append, List.countP_cons, List.countP_append,
        isBinTok, isNullTok]
      have h1 := ih₁.1; have h2 := ih₂.1
      simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte,
        Nat.reduceLeDiff, decide_false, Bool.false_eq_true]
      omega
    · intro d h1 h2
      cases d with
      | zero => omega
      | succ d' =>
        simp only [MuFormula.toTokens, List.cons_append, List.take_succ_cons, List.countP_cons,
          isBinTok, isNullTok, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte,
          Nat.reduceLeDiff, decide_false, Bool.false_eq_true]
        by_cases hd0 : d' = 0
        · subst hd0; simp
        · by_cases hd1 : d' < φ₁.size
          · rw [List.take_append_of_le_length (by rw [MuFormula.toTokens_length]; omega)]
            have := ih₁.2 d' (by omega) hd1
            omega
          · by_cases hd1e : d' = φ₁.size
            · subst hd1e
              rw [List.take_append_of_le_length (by rw [MuFormula.toTokens_length]),
                List.take_of_length_le (by rw [MuFormula.toTokens_length])]
              have := ih₁.1; omega
            · have htk : φ₁.toTokens.take d' = φ₁.toTokens :=
                List.take_of_length_le (by rw [MuFormula.toTokens_length]; omega)
              simp only [List.take_append, htk, List.countP_append, MuFormula.toTokens_length]
              have hd2lt : d' - φ₁.size < φ₂.size := by simp at h2; omega
              have h1 := ih₁.1
              have h2' := ih₂.2 (d' - φ₁.size) (by omega) hd2lt
              omega

private theorem tokEndPos_of_sub {toks pref suff : List (ℕ × ℕ)} {ψ : MuFormula ℕ}
    (h : toks = pref ++ ψ.toTokens ++ suff) :
    tokEndPos toks pref.length = pref.length + ψ.size := by
  have hlen : toks.length = pref.length + ψ.size + suff.length := by
    rw [h, List.length_append, List.length_append, MuFormula.toTokens_length]
  have hdrop : toks.drop pref.length = ψ.toTokens ++ suff := by
    rw [h, List.append_assoc, List.drop_left]
  have hpred : ∀ k, k < toks.length + 1 →
      (decide (pref.length < k) &&
        (1 + ((toks.drop pref.length).take (k - pref.length)).countP isBinTok ==
          ((toks.drop pref.length).take (k - pref.length)).countP isNullTok)) = true →
      pref.length + ψ.size ≤ k := by
    intro k _ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hdrop] at hk
    by_contra hlt
    have hd1 : 0 < k - pref.length := by omega
    have hd2 : k - pref.length < ψ.size := by omega
    have htake : (ψ.toTokens ++ suff).take (k - pref.length) =
        ψ.toTokens.take (k - pref.length) :=
      List.take_append_of_le_length (by rw [MuFormula.toTokens_length]; omega)
    rw [htake] at hk
    have hlt' := (toTokens_balance_and_prefix ψ).2 (k - pref.length) hd1 hd2
    omega
  have hsat : (decide (pref.length < pref.length + ψ.size) &&
      (1 + ((toks.drop pref.length).take (pref.length + ψ.size - pref.length)).countP isBinTok ==
        ((toks.drop pref.length).take (pref.length + ψ.size - pref.length)).countP isNullTok)) =
      true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hdrop, Nat.add_sub_cancel_left]
    refine ⟨by have := ψ.size_pos; omega, ?_⟩
    rw [List.take_append_of_le_length (by rw [MuFormula.toTokens_length]),
      List.take_of_length_le (by rw [MuFormula.toTokens_length])]
    exact (toTokens_balance_and_prefix ψ).1
  unfold tokEndPos
  cases hfind : (List.range (toks.length + 1)).find? fun k =>
      decide (pref.length < k) &&
        (1 + ((toks.drop pref.length).take (k - pref.length)).countP isBinTok ==
          ((toks.drop pref.length).take (k - pref.length)).countP isNullTok) with
  | none =>
    have hmem : pref.length + ψ.size ∈ List.range (toks.length + 1) :=
      List.mem_range.mpr (by omega)
    have hnone := List.find?_eq_none.mp hfind _ hmem
    rw [hsat] at hnone; exact absurd rfl hnone
  | some k =>
    have hksat := List.find?_some hfind
    have hkmem : k ∈ List.range (toks.length + 1) := List.mem_of_find?_eq_some hfind
    have hge := hpred k (List.mem_range.mp hkmem) hksat
    have hle : k ≤ pref.length + ψ.size := by
      by_contra hgt
      have hidx_lt : pref.length + ψ.size < k := by omega
      have hnot := List.find?_eq_some_iff_append.mp hfind
      obtain ⟨_, l₁, l₂, hrange, hnone⟩ := hnot
      have hlen_l1 : l₁.length = k := by
        have hget : (List.range (toks.length + 1))[l₁.length]'(by
            rw [hrange]; simp) = k := by
          simp [hrange]
        simp only [List.getElem_range] at hget
        exact hget
      have hmem_l1 : pref.length + ψ.size ∈ l₁ := by
        have hlt_l1 : pref.length + ψ.size < l₁.length := by omega
        have hget : (List.range (toks.length + 1))[pref.length + ψ.size]'(by simp; omega) =
            l₁[pref.length + ψ.size]'hlt_l1 := by
          simp only [hrange, List.getElem_append_left hlt_l1]
        simp only [List.getElem_range] at hget
        rw [hget]
        exact List.getElem_mem hlt_l1
      have hf := hnone _ hmem_l1
      rw [hsat] at hf; cases hf
    simp only [Option.getD_some]
    omega

/-- Subformula rooted at preorder index `i < φ.size` inside `φ`. -/
@[expose] def subAt : MuFormula ℕ → ℕ → MuFormula ℕ
  | .bot, _ => .bot
  | .top, _ => .top
  | .var p, _ => .var p
  | .negVar p, _ => .negVar p
  | .or φ₁ φ₂, i =>
      if i = 0 then .or φ₁ φ₂
      else if i ≤ φ₁.size then subAt φ₁ (i - 1)
      else subAt φ₂ (i - 1 - φ₁.size)
  | .and φ₁ φ₂, i =>
      if i = 0 then .and φ₁ φ₂
      else if i ≤ φ₁.size then subAt φ₁ (i - 1)
      else subAt φ₂ (i - 1 - φ₁.size)
  | .box ψ, i => if i = 0 then .box ψ else subAt ψ (i - 1)
  | .diamond ψ, i => if i = 0 then .diamond ψ else subAt ψ (i - 1)
  | .mu p ψ, i => if i = 0 then .mu p ψ else subAt ψ (i - 1)
  | .nu p ψ, i => if i = 0 then .nu p ψ else subAt ψ (i - 1)

@[simp] theorem subAt_bot (i : ℕ) : subAt .bot i = .bot := rfl
@[simp] theorem subAt_top (i : ℕ) : subAt .top i = .top := rfl
@[simp] theorem subAt_var (p i : ℕ) : subAt (.var p) i = .var p := rfl
@[simp] theorem subAt_negVar (p i : ℕ) : subAt (.negVar p) i = .negVar p := rfl
@[simp] theorem subAt_or (φ₁ φ₂ : MuFormula ℕ) (i : ℕ) :
    subAt (.or φ₁ φ₂) i =
      if i = 0 then .or φ₁ φ₂
      else if i ≤ φ₁.size then subAt φ₁ (i - 1)
      else subAt φ₂ (i - 1 - φ₁.size) := rfl
@[simp] theorem subAt_and (φ₁ φ₂ : MuFormula ℕ) (i : ℕ) :
    subAt (.and φ₁ φ₂) i =
      if i = 0 then .and φ₁ φ₂
      else if i ≤ φ₁.size then subAt φ₁ (i - 1)
      else subAt φ₂ (i - 1 - φ₁.size) := rfl
@[simp] theorem subAt_box (ψ : MuFormula ℕ) (i : ℕ) :
    subAt (.box ψ) i = if i = 0 then .box ψ else subAt ψ (i - 1) := rfl
@[simp] theorem subAt_diamond (ψ : MuFormula ℕ) (i : ℕ) :
    subAt (.diamond ψ) i = if i = 0 then .diamond ψ else subAt ψ (i - 1) := rfl
@[simp] theorem subAt_mu (p : ℕ) (ψ : MuFormula ℕ) (i : ℕ) :
    subAt (.mu p ψ) i = if i = 0 then .mu p ψ else subAt ψ (i - 1) := rfl
@[simp] theorem subAt_nu (p : ℕ) (ψ : MuFormula ℕ) (i : ℕ) :
    subAt (.nu p ψ) i = if i = 0 then .nu p ψ else subAt ψ (i - 1) := rfl

theorem subAt_split (φ : MuFormula ℕ) :
    ∀ i < φ.size,
      ∃ pref suff : List (ℕ × ℕ),
        pref.length = i ∧ φ.toTokens = pref ++ (subAt φ i).toTokens ++ suff := by
  induction φ with
  | bot | top | var _ | negVar _ =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact ⟨[], [], rfl, by simp⟩
  | box ψ ih =>
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], [], rfl, by simp⟩
    · have hi' : i - 1 < ψ.size := by simp at hi; omega
      obtain ⟨pref, suff, hlen, hsplit⟩ := ih (i - 1) hi'
      refine ⟨(6, 0) :: pref, suff, by simp [hlen]; omega, ?_⟩
      simp only [subAt, hi0, ↓reduceIte, MuFormula.toTokens, List.cons_append, hsplit]
  | diamond ψ ih =>
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], [], rfl, by simp⟩
    · have hi' : i - 1 < ψ.size := by simp at hi; omega
      obtain ⟨pref, suff, hlen, hsplit⟩ := ih (i - 1) hi'
      refine ⟨(7, 0) :: pref, suff, by simp [hlen]; omega, ?_⟩
      simp only [subAt, hi0, ↓reduceIte, MuFormula.toTokens, List.cons_append, hsplit]
  | mu p ψ ih =>
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], [], rfl, by simp⟩
    · have hi' : i - 1 < ψ.size := by simp at hi; omega
      obtain ⟨pref, suff, hlen, hsplit⟩ := ih (i - 1) hi'
      refine ⟨(8, p) :: pref, suff, by simp [hlen]; omega, ?_⟩
      simp only [subAt, hi0, ↓reduceIte, MuFormula.toTokens, List.cons_append, hsplit]
  | nu p ψ ih =>
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], [], rfl, by simp⟩
    · have hi' : i - 1 < ψ.size := by simp at hi; omega
      obtain ⟨pref, suff, hlen, hsplit⟩ := ih (i - 1) hi'
      refine ⟨(9, p) :: pref, suff, by simp [hlen]; omega, ?_⟩
      simp only [subAt, hi0, ↓reduceIte, MuFormula.toTokens, List.cons_append, hsplit]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], [], rfl, by simp⟩
    · by_cases hi1 : i ≤ φ₁.size
      · obtain ⟨pref, suff, hlen, hsplit⟩ := ih₁ (i - 1) (by omega)
        refine ⟨(4, 0) :: pref, suff ++ φ₂.toTokens, by simp [hlen]; omega, ?_⟩
        simp only [subAt, hi0, hi1, ↓reduceIte, MuFormula.toTokens, List.cons_append,
          List.append_assoc, hsplit]
      · have hi2 : i - 1 - φ₁.size < φ₂.size := by simp at hi; omega
        obtain ⟨pref, suff, hlen, hsplit⟩ := ih₂ (i - 1 - φ₁.size) hi2
        refine ⟨(4, 0) :: φ₁.toTokens ++ pref, suff,
          by simp [hlen, MuFormula.toTokens_length]; omega, ?_⟩
        simp only [subAt, hi0, hi1, ↓reduceIte, MuFormula.toTokens, List.cons_append,
          List.append_assoc, hsplit]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], [], rfl, by simp⟩
    · by_cases hi1 : i ≤ φ₁.size
      · obtain ⟨pref, suff, hlen, hsplit⟩ := ih₁ (i - 1) (by omega)
        refine ⟨(5, 0) :: pref, suff ++ φ₂.toTokens, by simp [hlen]; omega, ?_⟩
        simp only [subAt, hi0, hi1, ↓reduceIte, MuFormula.toTokens, List.cons_append,
          List.append_assoc, hsplit]
      · have hi2 : i - 1 - φ₁.size < φ₂.size := by simp at hi; omega
        obtain ⟨pref, suff, hlen, hsplit⟩ := ih₂ (i - 1 - φ₁.size) hi2
        refine ⟨(5, 0) :: φ₁.toTokens ++ pref, suff,
          by simp [hlen, MuFormula.toTokens_length]; omega, ?_⟩
        simp only [subAt, hi0, hi1, ↓reduceIte, MuFormula.toTokens, List.cons_append,
          List.append_assoc, hsplit]

theorem tokEndPos_subAt (φ : MuFormula ℕ) {i : ℕ} (hi : i < φ.size) :
    tokEndPos φ.toTokens i = i + (subAt φ i).size := by
  obtain ⟨pref, suff, rfl, hsplit⟩ := subAt_split φ i hi
  exact tokEndPos_of_sub hsplit

theorem toTokens_getElem_eq_head (φ : MuFormula ℕ) {i : ℕ} (hi : i < φ.size) :
    φ.toTokens[i]'(by rw [MuFormula.toTokens_length]; exact hi) =
      (subAt φ i).toTokens[0]'(by rw [MuFormula.toTokens_length]; exact (subAt φ i).size_pos) := by
  obtain ⟨pref, suff, hlen, hsplit⟩ := subAt_split φ i hi
  have h1 : φ.toTokens[i]'(by rw [MuFormula.toTokens_length]; exact hi) =
      (pref ++ ((subAt φ i).toTokens ++ suff))[pref.length]'(by
        simp [MuFormula.toTokens_length, (subAt φ i).size_pos]) := by
    subst hlen; simp [hsplit, List.append_assoc]
  rw [h1, List.getElem_append_right (le_refl _)]
  simp only [Nat.sub_self]
  rw [List.getElem_append_left (by rw [MuFormula.toTokens_length]; exact (subAt φ i).size_pos)]

theorem muToATAStates_wf (φ : MuFormula ℕ) :
    let sts := muToATAStates φ.toTokens
    sts.length = φ.size ∧
    (∀ st ∈ sts, st.2.1 < 9) ∧
    (∀ st ∈ sts, 4 ≤ st.2.1 → st.2.2.2.1 < sts.length) ∧
    (∀ st ∈ sts, 7 ≤ st.2.1 → st.2.2.2.2 < sts.length) := by
  have hlen : (muToATAStates φ.toTokens).length = φ.size := by
    simp [muToATAStates, MuFormula.toTokens_length]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro st hst
    simp only [muToATAStates, List.mem_map, List.mem_range] at hst
    obtain ⟨i, hi, rfl⟩ := hst
    split_ifs <;>
      first | (simp; done) |
        (cases tokEnclosingBinder φ.toTokens i (φ.toTokens.getD i (0, 0)).2 <;> simp)
  · intro st hst h4
    rw [hlen]
    simp only [muToATAStates, List.mem_map, List.mem_range, MuFormula.toTokens_length] at hst
    obtain ⟨i, hi, rfl⟩ := hst
    have hget : φ.toTokens.getD i (0, 0) =
        (subAt φ i).toTokens[0]'(by rw [MuFormula.toTokens_length]; exact (subAt φ i).size_pos)
          := by
      have hi' : i < φ.toTokens.length := by rw [MuFormula.toTokens_length]; exact hi
      rw [show φ.toTokens.getD i (0, 0) = φ.toTokens[i]'hi' by simp [List.getD, hi']]
      exact toTokens_getElem_eq_head φ hi
    obtain ⟨pref, suff, hplen, hsplit⟩ := subAt_split φ i hi
    have hsz_le : i + (subAt φ i).size ≤ φ.size := by
      have := congrArg List.length hsplit
      simp only [MuFormula.toTokens_length, List.length_append, hplen] at this
      omega
    rw [hget] at h4 ⊢
    cases hsub : subAt φ i with
    | bot | top | negVar _ =>
      rw [hsub] at h4; simp at h4
    | var p =>
      rw [hsub] at h4
      simp only [MuFormula.toTokens, List.getElem_cons_zero, OfNat.ofNat_ne_zero,
        beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true] at h4 ⊢
      cases hbind : tokEnclosingBinder φ.toTokens i p with
      | none => rw [hbind] at h4; simp at h4
      | some j =>
        simp only [Option.elim_some]
        have hjmem : j ∈ (List.range i).reverse := List.mem_of_find?_eq_some hbind
        rw [List.mem_reverse, List.mem_range] at hjmem
        omega
    | or a b =>
      rw [hsub] at hsz_le
      simp only [MuFormula.toTokens, List.cons_append, List.getElem_cons_zero, OfNat.ofNat_ne_zero,
        beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true]
      simp only [MuFormula.size_or] at hsz_le
      have := a.size_pos; have := b.size_pos; omega
    | and a b =>
      rw [hsub] at hsz_le
      simp only [MuFormula.toTokens, List.cons_append, List.getElem_cons_zero, OfNat.ofNat_ne_zero,
        beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true]
      simp only [MuFormula.size_and] at hsz_le
      have := a.size_pos; have := b.size_pos; omega
    | box a | diamond a | mu _ a | nu _ a =>
      rw [hsub] at hsz_le
      simp only [MuFormula.toTokens, List.getElem_cons_zero, OfNat.ofNat_ne_zero, beq_iff_eq,
        Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true]
      simp only [MuFormula.size_box, MuFormula.size_diamond, MuFormula.size_mu,
        MuFormula.size_nu] at hsz_le
      have := a.size_pos; omega
  · intro st hst h7
    rw [hlen]
    simp only [muToATAStates, List.mem_map, List.mem_range, MuFormula.toTokens_length] at hst
    obtain ⟨i, hi, rfl⟩ := hst
    have hget : φ.toTokens.getD i (0, 0) =
        (subAt φ i).toTokens[0]'(by rw [MuFormula.toTokens_length]; exact (subAt φ i).size_pos)
          := by
      have hi' : i < φ.toTokens.length := by rw [MuFormula.toTokens_length]; exact hi
      rw [show φ.toTokens.getD i (0, 0) = φ.toTokens[i]'hi' by simp [List.getD, hi']]
      exact toTokens_getElem_eq_head φ hi
    obtain ⟨pref, suff, hplen, hsplit⟩ := subAt_split φ i hi
    have hsz_le : i + (subAt φ i).size ≤ φ.size := by
      have := congrArg List.length hsplit
      simp only [MuFormula.toTokens_length, List.length_append, hplen] at this
      omega
    rw [hget] at h7 ⊢
    cases hsub : subAt φ i with
    | bot | top | negVar _ | box _ | diamond _ | mu _ _ | nu _ _ =>
      rw [hsub] at h7; simp at h7
    | var p =>
      rw [hsub] at h7
      simp only [MuFormula.toTokens, List.getElem_cons_zero, OfNat.ofNat_ne_zero, beq_iff_eq,
        Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true] at h7
      cases hbind : tokEnclosingBinder φ.toTokens i p <;> simp [hbind] at h7
    | or a b =>
      rw [hsub] at hsz_le hsplit
      simp only [MuFormula.toTokens, List.cons_append, List.getElem_cons_zero, OfNat.ofNat_ne_zero,
        beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true]
      have hsplit_a : φ.toTokens = (pref ++ [(4, 0)]) ++ a.toTokens ++ (b.toTokens ++ suff) := by
        simpa [List.append_assoc] using hsplit
      have hend := tokEndPos_of_sub hsplit_a
      simp only [List.length_append, List.length_singleton, hplen] at hend
      rw [hend]
      simp only [MuFormula.size_or] at hsz_le
      have := b.size_pos; omega
    | and a b =>
      rw [hsub] at hsz_le hsplit
      simp only [MuFormula.toTokens, List.cons_append, List.getElem_cons_zero, OfNat.ofNat_ne_zero,
        beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true]
      have hsplit_a : φ.toTokens = (pref ++ [(5, 0)]) ++ a.toTokens ++ (b.toTokens ++ suff) := by
        simpa [List.append_assoc] using hsplit
      have hend := tokEndPos_of_sub hsplit_a
      simp only [List.length_append, List.length_singleton, hplen] at hend
      rw [hend]
      simp only [MuFormula.size_and] at hsz_le
      have := b.size_pos; omega

theorem tokEnclosingBinder_eq (toks : List (ℕ × ℕ)) (i p : ℕ) :
    tokEnclosingBinder toks i p =
      (List.range i).reverse.find? fun j =>
        let t := toks.getD j (0, 0)
        (t.1 == 8 || t.1 == 9) && decide (t.2 = p) && decide (i < tokEndPos toks j) :=
  rfl

theorem muToATAStates_eq_map (toks : List (ℕ × ℕ)) :
    muToATAStates toks =
      (List.range toks.length).map fun i =>
        let t := toks.getD i (0, 0)
        if t.1 == 0 then (0, 0, 0, 0, 0)
        else if t.1 == 1 then (0, 1, 0, 0, 0)
        else if t.1 == 2 then
          (tokEnclosingBinder toks i t.2).elim (0, 2, t.2, 0, 0) fun j => (0, 4, 0, j, 0)
        else if t.1 == 3 then (0, 3, t.2, 0, 0)
        else if t.1 == 4 then (0, 8, 0, i + 1, tokEndPos toks (i + 1))
        else if t.1 == 5 then (0, 7, 0, i + 1, tokEndPos toks (i + 1))
        else if t.1 == 6 then (0, 5, 0, i + 1, 0)
        else if t.1 == 7 then (0, 6, 0, i + 1, 0)
        else if t.1 == 8 then (2 * (toks.length - i) + 1, 4, 0, i + 1, 0)
        else (2 * (toks.length - i), 4, 0, i + 1, 0) :=
  rfl

/-- Polynomial-time translation from a well-formed $\mu$-calculus formula to a concrete finite
alternating tree automaton `FinATAInst`. -/
@[expose, simps] def muToATA (φ : FinMuFormula) : FinATAInst where
  states := muToATAStates φ.1.toTokens
  init := 0
  hinit := by rw [(muToATAStates_wf φ.1).1]; exact φ.1.size_pos
  htag := (muToATAStates_wf φ.1).2.1
  hq1 := (muToATAStates_wf φ.1).2.2.1
  hq2 := (muToATAStates_wf φ.1).2.2.2

/-! #### `ComputableInPolyTime` for `muToATA` -/

private theorem cip_tokEndPos :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => tokEndPos p.1 p.2)
      (encPair (encList (encPair encUnary encNat)) encUnary) encUnary := by
  unfold tokEndPos
  let ETok := encPair encUnary encNat
  let EL := encList ETok
  let E := encPair EL encUnary
  have htoks := ComputableInPolyTime.fst EL encUnary
  have hi := ComputableInPolyTime.snd EL encUnary
  have hlen := (ComputableInPolyTime.length_list ETok).comp' htoks
  have hlen1 := ComputableInPolyTime.unary_add.comp' (hlen.prod (ComputableInPolyTime.const 1))
  have hrange := ComputableInPolyTime.unary_range' hlen1
  have htest : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          (1 + ((q.1.1.drop q.1.2).take (q.2 - q.1.2)).countP isBinTok ==
            ((q.1.1.drop q.1.2).take (q.2 - q.1.2)).countP isNullTok))
      (encPair E encUnary) encBool := by
    have hq := ComputableInPolyTime.fst E encUnary
    have hk := ComputableInPolyTime.snd E encUnary
    have htoks' := htoks.comp' hq
    have hi' := hi.comp' hq
    have hdrop := ComputableInPolyTime.listDropWithInput htoks' hi'
    have hsub := ComputableInPolyTime.unary_sub.comp' (hk.prod hi')
    have htake := ComputableInPolyTime.listTakeWithInput hdrop hsub
    have hbin_t : ComputableInPolyTime (fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        isBinTok r.2) (encPair (encPair E encUnary) ETok) encBool := by
      have ht1 := (ComputableInPolyTime.fst encUnary encNat).comp'
        (ComputableInPolyTime.snd (encPair E encUnary) ETok)
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 5))
    have hnull_t : ComputableInPolyTime (fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        isNullTok r.2) (encPair (encPair E encUnary) ETok) encBool := by
      have ht1 := (ComputableInPolyTime.fst encUnary encNat).comp'
        (ComputableInPolyTime.snd (encPair E encUnary) ETok)
      exact ComputableInPolyTime.unary_le' ht1 (ComputableInPolyTime.const 3)
    have hcntBin := ComputableInPolyTime.countPWithInput
      (test := fun _ t => isBinTok t) htake hbin_t
    have hcntNull := ComputableInPolyTime.countPWithInput
      (test := fun _ t => isNullTok t) htake hnull_t
    have h1bin := ComputableInPolyTime.unary_add.comp' ((ComputableInPolyTime.const 1).prod hcntBin)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hi' hk)
      (ComputableInPolyTime.unary_beq h1bin hcntNull)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List (ℕ × ℕ) × ℕ) (k : ℕ) =>
      decide (p.2 < k) &&
        (1 + ((p.1.drop p.2).take (k - p.2)).countP isBinTok ==
          ((p.1.drop p.2).take (k - p.2)).countP isNullTok))
    hrange htest
  exact ComputableInPolyTime.optionGetDWithInput hfind hlen

private theorem cip_tokEnclosingBinder :
    ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => tokEnclosingBinder q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encPair encUnary encNat)) encUnary) encNat) (encOption encUnary)
        := by
  unfold tokEnclosingBinder
  let ETok := encPair encUnary encNat
  let EL := encList ETok
  let E1 := encPair EL encUnary
  let E := encPair E1 encNat
  have h1 := ComputableInPolyTime.fst E1 encNat
  have hp := ComputableInPolyTime.snd E1 encNat
  have htoks := (ComputableInPolyTime.fst EL encUnary).comp' h1
  have hi := (ComputableInPolyTime.snd EL encUnary).comp' h1
  have hrev := ComputableInPolyTime.listReverseWithInput (ComputableInPolyTime.unary_range' hi)
  have htest : ComputableInPolyTime
      (fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        let t := r.1.1.1.getD r.2 (0, 0)
        (t.1 == 8 || t.1 == 9) && decide (t.2 = r.1.2) &&
          decide (r.1.1.2 < tokEndPos r.1.1.1 r.2))
      (encPair E encUnary) encBool := by
    have hr := ComputableInPolyTime.fst E encUnary
    have hj := ComputableInPolyTime.snd E encUnary
    have htoks' := htoks.comp' hr
    have hi' := hi.comp' hr
    have hp' := hp.comp' hr
    have ht := ComputableInPolyTime.listGetDWithInput htoks' hj (0, 0)
    have ht1 := (ComputableInPolyTime.fst encUnary encNat).comp' ht
    have ht2 := (ComputableInPolyTime.snd encUnary encNat).comp' ht
    have hfp := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 8))
      (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 9))
    have hpeq := ComputableInPolyTime.decide_eq' ht2 hp'
    have hend := cip_tokEndPos.comp' (htoks'.prod hj)
    have hlt := ComputableInPolyTime.unary_lt' hi' hend
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hfp hpeq) hlt
  exact ComputableInPolyTime.findWithInput
    (test := fun (q : (List (ℕ × ℕ) × ℕ) × ℕ) (j : ℕ) =>
      let t := q.1.1.getD j (0, 0)
      (t.1 == 8 || t.1 == 9) && decide (t.2 = q.2) && decide (q.1.2 < tokEndPos q.1.1 j))
    hrev htest

/-- `muToATA` is computable in polynomial time. -/
theorem cip_muToATA : ComputableInPolyTime muToATA encFinMuFormula encFinATAInst := by
  let ETok := encPair encUnary encNat
  let EL := encList ETok
  let ESt := encPair encNat (encPair encUnary (encPair encNat (encPair encUnary encUnary)))
  have htoks : ComputableInPolyTime (fun φ : FinMuFormula => φ.1.toTokens) encFinMuFormula EL :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hstates : ComputableInPolyTime (fun φ : FinMuFormula => muToATAStates φ.1.toTokens)
      encFinMuFormula (encList ESt) := by
    have hraw : ComputableInPolyTime muToATAStates EL (encList ESt) := by
      unfold muToATAStates
      refine ComputableInPolyTime.mapWith (encP := EL) (encA := encUnary)
        (f := fun p : List (ℕ × ℕ) × ℕ =>
          let m := p.1.length
          let i := p.2
          let t := p.1.getD i (0, 0)
          if t.1 == 0 then (0, 0, 0, 0, 0)
          else if t.1 == 1 then (0, 1, 0, 0, 0)
          else if t.1 == 2 then
            (tokEnclosingBinder p.1 i t.2).elim (0, 2, t.2, 0, 0) fun j => (0, 4, 0, j, 0)
          else if t.1 == 3 then (0, 3, t.2, 0, 0)
          else if t.1 == 4 then (0, 8, 0, i + 1, tokEndPos p.1 (i + 1))
          else if t.1 == 5 then (0, 7, 0, i + 1, tokEndPos p.1 (i + 1))
          else if t.1 == 6 then (0, 5, 0, i + 1, 0)
          else if t.1 == 7 then (0, 6, 0, i + 1, 0)
          else if t.1 == 8 then (2 * (m - i) + 1, 4, 0, i + 1, 0)
          else (2 * (m - i), 4, 0, i + 1, 0))
        ?_ ComputableInPolyTime.id'
        (ComputableInPolyTime.unary_range' (ComputableInPolyTime.length_list ETok))
      let E := encPair EL encUnary
      have hL := ComputableInPolyTime.fst EL encUnary
      have hi := ComputableInPolyTime.snd EL encUnary
      have hm := (ComputableInPolyTime.length_list ETok).comp' hL
      have ht := ComputableInPolyTime.listGetDWithInput hL hi (0, 0)
      have ht1 := (ComputableInPolyTime.fst encUnary encNat).comp' ht
      have ht2 := (ComputableInPolyTime.snd encUnary encNat).comp' ht
      have hi1 := ComputableInPolyTime.unary_add.comp' (hi.prod (ComputableInPolyTime.const 1))
      have hend := cip_tokEndPos.comp' (hL.prod hi1)
      have hmi := ComputableInPolyTime.unary_sub.comp' (hm.prod hi)
      have h2mi := ComputableInPolyTime.unary_mul.comp' ((ComputableInPolyTime.const 2).prod hmi)
      have h2mi_bin := ComputableInPolyTime.unary_to_binary.comp' h2mi
      have h2mi1 := ComputableInPolyTime.unary_add.comp' (h2mi.prod (ComputableInPolyTime.const 1))
      have h2mi1_bin := ComputableInPolyTime.unary_to_binary.comp' h2mi1
      let hmk {f1 f2 f3 f4 f5} (pr : ComputableInPolyTime f1 E encNat)
          (tg : ComputableInPolyTime f2 E encUnary)
          (pp : ComputableInPolyTime f3 E encNat)
          (q1 : ComputableInPolyTime f4 E encUnary)
          (q2 : ComputableInPolyTime f5 E encUnary) :=
        pr.prod (tg.prod (pp.prod (q1.prod q2)))
      have hbind := cip_tokEnclosingBinder.comp' ((hL.prod hi).prod ht2)
      have hvar := ComputableInPolyTime.optionElimWithInput
        (body := fun (_ : List (ℕ × ℕ) × ℕ) (j : ℕ) => (0, 4, 0, j, 0)) hbind
        (hmk (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 2) ht2
          (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0))
        (by
          have hj := ComputableInPolyTime.snd E encUnary
          exact (ComputableInPolyTime.const (encOut := encNat) 0).prod
            ((ComputableInPolyTime.const (encOut := encUnary) 4).prod
              ((ComputableInPolyTime.const (encOut := encNat) 0).prod
                (hj.prod (ComputableInPolyTime.const (encOut := encUnary) 0)))))
      have hneg := hmk (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 3) ht2
        (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      have hor := hmk (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 8)
        (ComputableInPolyTime.const 0) hi1 hend
      have hand := hmk (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 7)
        (ComputableInPolyTime.const 0) hi1 hend
      have hbox := hmk (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 5)
        (ComputableInPolyTime.const 0) hi1 (ComputableInPolyTime.const 0)
      have hdia := hmk (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.const 0) hi1 (ComputableInPolyTime.const 0)
      have hmu := hmk h2mi1_bin (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.const 0) hi1 (ComputableInPolyTime.const 0)
      have hnu := hmk h2mi_bin (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.const 0) hi1 (ComputableInPolyTime.const 0)
      exact
        ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.const (0, 0, 0, 0, 0))
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const (0, 1, 0, 0, 0))
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 2))
          hvar
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 3))
          hneg
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 4))
          hor
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 5))
          hand
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 6))
          hbox
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 7))
          hdia
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht1 (ComputableInPolyTime.const 8))
          hmu hnu))))))))
    exact hraw.comp' htoks
  exact ComputableInPolyTime.of_enc_eq (hstates.prod (ComputableInPolyTime.const 0)) fun _ => rfl

/-! ### Part 3: General Parity-Game Bisimulation Theorem -/

private theorem parityGame_bisim_playerWinsOn_dir {V₁ V₂ : Type*}
    (G₁ : ParityGame V₁) (G₂ : ParityGame V₂) (h : V₁ → V₂)
    (hown : ∀ x, G₂.arena.owner (h x) = G₁.arena.owner x)
    (hfwd : ∀ x y, G₁.arena.edge x y → G₂.arena.edge (h x) (h y))
    (hbwd : ∀ x y', G₂.arena.edge (h x) y' → ∃ y, G₁.arena.edge x y ∧ h y = y')
    (hwin : ∀ seq : ωSequence V₁, (∀ k, G₁.arena.edge (seq k) (seq (k + 1))) →
      (seq ∈ MaxParityWin G₁.priority ↔ seq.map h ∈ MaxParityWin G₂.priority))
    (σ : Player) (v : V₁)
    (hW₂ : PlayerWinsOn G₂.toGame σ {h v}) :
    PlayerWinsOn G₁.toGame σ {v} := by
  classical
  obtain ⟨f₂, hf₂S, hf₂W⟩ := hW₂
  let f₁ : Strategy V₁ := fun hist u =>
    match f₂ (hist.map h) (h u) with
    | none => none
    | some y' =>
        if hex : ∃ y, G₁.arena.edge u y ∧ h y = y' then some hex.choose else none
  have hlift_pref : ∀ hist u,
      IsConformPrefix G₁.toGame.arena σ f₁ {v} hist u →
      IsConformPrefix G₂.toGame.arena σ f₂ {h v} (hist.map h) (h u) := by
    intro hist u hp
    have hmap : hist.map h ++ [h u] = (hist ++ [u]).map h := by simp
    simp only [isConformPrefix_iff, hmap]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.getElem_map]; exact congrArg h hp.1
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact hfwd _ _ (hp.2.1 i hi)
    · intro i hi ho
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at ho ⊢
      have ho₁ : G₁.arena.owner ((hist ++ [u])[i]'(by omega)) = σ := by
        rw [← hown]; exact ho
      have hc := hp.2.2 i hi ho₁
      have htake : List.take i ((hist ++ [u]).map h) = (List.take i (hist ++ [u])).map h :=
        List.map_take.symm
      rw [htake]
      dsimp only [f₁] at hc
      cases hval : f₂ ((List.take i (hist ++ [u])).map h) (h ((hist ++ [u])[i]'(by omega))) with
      | none => rw [hval] at hc; cases hc
      | some y' =>
        rw [hval] at hc; dsimp only at hc
        split_ifs at hc with hex
        simp only [Option.some.injEq] at hc
        rw [← hc, hex.choose_spec.2]
  refine ⟨f₁, ?_, ?_⟩
  · intro hist u hp ho hnd
    have hp₂ := hlift_pref hist u hp
    have ho₂ : G₂.arena.owner (h u) = σ := (hown u).trans ho
    have hnd₂ : ¬ G₂.arena.IsDeadEnd (h u) := fun hd => by
      have : ∃ y, G₁.arena.edge u y := by
        by_contra hnone; push Not at hnone; exact hnd hnone
      obtain ⟨y, hy⟩ := this
      exact hd (h y) (hfwd u y hy)
    obtain ⟨y', hf₂y', hed₂⟩ := hf₂S (hist.map h) (h u) hp₂ ho₂ hnd₂
    have hex : ∃ y, G₁.arena.edge u y ∧ h y = y' := hbwd u y' hed₂
    refine ⟨hex.choose, ?_, hex.choose_spec.1⟩
    simp only [f₁, hf₂y', hex, ↓reduceDIte]
  · intro π hst hc
    cases π with
    | finite verts hne hstep hdead =>
      have hne' : verts.map h ≠ [] := by simp [hne]
      have hstep' : ∀ i (hi : i + 1 < (verts.map h).length),
          G₂.arena.edge ((verts.map h)[i]'(by omega)) ((verts.map h)[i + 1]'hi) := by
        intro i hi; simp only [List.length_map] at hi
        simp only [List.getElem_map]; exact hfwd _ _ (hstep i hi)
      have hdead' : G₂.arena.IsDeadEnd ((verts.map h).getLast hne') := by
        rw [List.getLast_map hne']
        intro y' hy'
        obtain ⟨y, hy, _⟩ := hbwd _ y' hy'
        exact hdead y hy
      have hc' : IsConformPlay G₂.toGame.arena σ f₂ (Play.finite (verts.map h) hne' hstep' hdead')
        := by
        intro i hi ho
        simp only [List.length_map] at hi
        simp only [List.getElem_map] at ho ⊢
        have ho₁ : G₁.arena.owner (verts[i]'(by omega)) = σ := (hown _).symm.trans ho
        have hci := hc i hi ho₁
        rw [← List.map_take]
        dsimp only [f₁] at hci
        cases hval : f₂ ((List.take i verts).map h) (h (verts[i]'(by omega))) with
        | none => rw [hval] at hci; cases hci
        | some y' =>
          rw [hval] at hci; dsimp only at hci
          split_ifs at hci with hex
          simp only [Option.some.injEq] at hci
          rw [← hci, hex.choose_spec.2]
      have hst' : (Play.finite (verts.map h) hne' hstep' hdead').start ∈ ({h v} : Set V₂) := by
        change (verts.map h).head hne' = h v
        rw [List.head_map]; exact congrArg h hst
      have hw₂ := hf₂W (Play.finite (verts.map h) hne' hstep' hdead') hst' hc'
      have hgl : (verts.map h).getLast hne' = h (verts.getLast hne) := List.getLast_map hne'
      have hw₂' : G₂.arena.owner ((verts.map h).getLast hne') = σ.opp := by cases σ <;> exact hw₂
      rw [hgl, hown] at hw₂'
      cases σ <;> exact hw₂'
    | infinite seq hstep =>
      have hstep' : ∀ k, G₂.arena.edge ((seq.map h) k) ((seq.map h) (k + 1)) := fun k =>
        hfwd (seq k) (seq (k + 1)) (hstep k)
      have hc' : IsConformPlay G₂.toGame.arena σ f₂ (Play.infinite (seq.map h) hstep') := by
        intro k ho
        have ho₁ : G₁.arena.owner (seq k) = σ := (hown _).symm.trans ho
        have hck := hc k ho₁
        have htake : (seq.map h).take k = (seq.take k).map h := by
          apply List.ext_getElem (by simp [ωSequence.length_take])
          intro i hi1 _
          simp only [ωSequence.length_take] at hi1
          simp only [List.getElem_map, take_getElem_eq]
          rfl
        rw [htake]
        dsimp only [f₁] at hck
        cases hval : f₂ ((seq.take k).map h) (h (seq k)) with
        | none => rw [hval] at hck; cases hck
        | some y' =>
          rw [hval] at hck; dsimp only at hck
          split_ifs at hck with hex
          simp only [Option.some.injEq] at hck
          change f₂ ((seq.take k).map h) (h (seq k)) = some (h (seq (k + 1)))
          rw [hval, ← hck, hex.choose_spec.2]
      have hst' : (Play.infinite (seq.map h) hstep').start ∈ ({h v} : Set V₂) :=
        congrArg h hst
      have hw₂ := hf₂W (Play.infinite (seq.map h) hstep') hst' hc'
      cases σ with
      | zero => exact (hwin seq hstep).mpr hw₂
      | one => exact fun hw₁ => hw₂ ((hwin seq hstep).mp hw₁)

/-- Parity-game bisimulation preserves exact Player-0 winning regions. -/
theorem parityGame_bisim_playerWinsOn {V₁ V₂ : Type*}
    (G₁ : ParityGame V₁) (G₂ : ParityGame V₂) (h : V₁ → V₂)
    {B₂ : ℕ} (hbdd₂ : ∀ y, G₂.priority y ≤ B₂)
    (hown : ∀ x, G₂.arena.owner (h x) = G₁.arena.owner x)
    (hfwd : ∀ x y, G₁.arena.edge x y → G₂.arena.edge (h x) (h y))
    (hbwd : ∀ x y', G₂.arena.edge (h x) y' → ∃ y, G₁.arena.edge x y ∧ h y = y')
    (hwin : ∀ seq : ωSequence V₁, (∀ k, G₁.arena.edge (seq k) (seq (k + 1))) →
      (seq ∈ MaxParityWin G₁.priority ↔ seq.map h ∈ MaxParityWin G₂.priority))
    (v : V₁) :
    PlayerWinsOn G₁.toGame .zero {v} ↔ PlayerWinsOn G₂.toGame .zero {h v} := by
  constructor
  · intro hW₁
    rcases parityGame_determined_vertex G₂ hbdd₂ (h v) with h0 | h1
    · exact h0
    · exact absurd hW₁ fun h0' =>
        not_both_playerWinsOn h0'
          (parityGame_bisim_playerWinsOn_dir G₁ G₂ h hown hfwd hbwd hwin .one v h1)
  · exact parityGame_bisim_playerWinsOn_dir G₁ G₂ h hown hfwd hbwd hwin .zero v

end Papers.arxiv_1602_00912
