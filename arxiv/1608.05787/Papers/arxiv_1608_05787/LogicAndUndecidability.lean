module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787 (v10), https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05787.SpecExpansions
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.Diophantine.DPRM
import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undecidable Expansions (`Theorem 6.2(c)`) and Exponential Non-Definability (`Example 6.6`)

Completes **Theorem 6.2(c)** (`lmcs_final.tex` lines 2475–2492) and **Example 6.6**
(`lmcs_final.tex` lines 2635–2662) on top of `SpecExpansions`:

- Replacing `iota : z ↦ 2^z` by `j(n) = 1/n` (`SpecUnaryRecipFormula`,
  `not_computablePred_specUnaryRecip_sentence_truth`,
  `realPosNatRecip_completeTheory_isUndecidable`);
- Expanding `S_0` with `(exp, sin, π, ln 2)` (`SpecTranscFormula`,
  `not_computablePred_specTransc_sentence_truth`);
- Combined **Theorem 6.2(c)** (`specFormula0_expansions_undecidable`);
- **Example 6.6**: `exp_bracket_unit`, `exp_one_eq_tsum`, `tendsto_one_add_inv_pow_exp_one`,
  `exp_unique_on_unit`, `not_definable_transcendental_in_S0`, `not_definable_exp_one_in_S0`,
  and `exp_not_definable_in_S0`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing Filter Topology

section Theorem62cCont

/-! #### 2.3 Expansion (c3): Replacing `iota` by `j(n) = 1/n` (`SpecUnaryRecipFormula`) -/

/-- Total extension of the unary precision embedding `j : ℕ₊ → ℝ, n ↦ 1 / n` to `ℤ → ℝ`. -/
noncomputable def unaryRecip (n : ℤ) : ℝ :=
  if 0 < n then (n : ℝ)⁻¹ else 0

/-- Real terms of the variant language where `iota : ℤ → ℝ` is replaced by `j : ℤ → ℝ`
(`n ↦ 1 / n` for `n ≥ 1`). -/
inductive SpecUnaryRealTerm : Type
  | zero : SpecUnaryRealTerm
  | one : SpecUnaryRealTerm
  | var : ℕ → SpecUnaryRealTerm
  | recip : SpecIntTerm → SpecUnaryRealTerm
  | add : SpecUnaryRealTerm → SpecUnaryRealTerm → SpecUnaryRealTerm
  | sub : SpecUnaryRealTerm → SpecUnaryRealTerm → SpecUnaryRealTerm
  | mul : SpecUnaryRealTerm → SpecUnaryRealTerm → SpecUnaryRealTerm
  | neg : SpecUnaryRealTerm → SpecUnaryRealTerm
  deriving DecidableEq, Repr

/-- Evaluates a `SpecUnaryRealTerm` using `unaryRecip`. -/
noncomputable def SpecUnaryRealTerm.eval (ρ : SpecEnv) : SpecUnaryRealTerm → ℝ
  | .zero => 0
  | .one => 1
  | .var k => ρ.realVar k
  | .recip t => unaryRecip (t.eval ρ)
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .neg a => -(a.eval ρ)

/-- Free `(int, real)` variables of a `SpecUnaryRealTerm`. -/
def SpecUnaryRealTerm.freeVars : SpecUnaryRealTerm → List ℕ × List ℕ
  | .zero | .one => ([], [])
  | .var k => ([], [k])
  | .recip t => (t.freeVars.1, [])
  | .add a b | .sub a b | .mul a b => (a.freeVars.1 ++ b.freeVars.1, a.freeVars.2 ++ b.freeVars.2)
  | .neg a => a.freeVars

/-- Explicit bijection `SpecUnaryRealTerm → ℕ`. -/
def encodeSpecUnaryRealTerm : SpecUnaryRealTerm → ℕ
  | .zero => 0
  | .one => 1
  | .var k => 6 * k + 2
  | .recip t => 6 * Encodable.encode t + 3
  | .add a b => 6 * Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b) + 4
  | .sub a b => 6 * Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b) + 5
  | .mul a b => 6 * Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b) + 6
  | .neg a => 6 * encodeSpecUnaryRealTerm a + 7

/-- Inverse decoder `ℕ → SpecUnaryRealTerm`. -/
def ofNatSpecUnaryRealTerm : ℕ → SpecUnaryRealTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    match n % 6 with
    | 0 => .var (n / 6)
    | 1 => .recip (Denumerable.ofNat SpecIntTerm (n / 6))
    | 2 =>
      .add (ofNatSpecUnaryRealTerm (n / 6).unpair.1) (ofNatSpecUnaryRealTerm (n / 6).unpair.2)
    | 3 =>
      .sub (ofNatSpecUnaryRealTerm (n / 6).unpair.1) (ofNatSpecUnaryRealTerm (n / 6).unpair.2)
    | 4 =>
      .mul (ofNatSpecUnaryRealTerm (n / 6).unpair.1) (ofNatSpecUnaryRealTerm (n / 6).unpair.2)
    | _ => .neg (ofNatSpecUnaryRealTerm (n / 6))
termination_by n => n
decreasing_by
  all_goals
    simp_wf
    have := Nat.unpair_left_le (n / 6)
    have := Nat.unpair_right_le (n / 6)
    omega

theorem ofNatSpecUnaryRealTerm_encode (t : SpecUnaryRealTerm) :
    ofNatSpecUnaryRealTerm (encodeSpecUnaryRealTerm t) = t := by
  induction t with
  | zero | one => simp [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
  | var k =>
    rw [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
    have hm : (6 * k) % 6 = 0 := by omega
    have hd : (6 * k) / 6 = k := by omega
    simp [hm, hd]
  | recip s =>
    rw [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
    have hm : (6 * Encodable.encode s + 1) % 6 = 1 := by omega
    have hd : (6 * Encodable.encode s + 1) / 6 = Encodable.encode s := by omega
    simp [hm, hd]
  | add a b iha ihb =>
    rw [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
    set p := Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b)
    have hm : (6 * p + 2) % 6 = 2 := by omega
    have hd : (6 * p + 2) / 6 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | sub a b iha ihb =>
    rw [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
    set p := Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b)
    have hm : (6 * p + 3) % 6 = 3 := by omega
    have hd : (6 * p + 3) / 6 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | mul a b iha ihb =>
    rw [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
    set p := Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b)
    have hm : (6 * p + 4) % 6 = 4 := by omega
    have hd : (6 * p + 4) / 6 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | neg a iha =>
    rw [encodeSpecUnaryRealTerm, ofNatSpecUnaryRealTerm]
    set p := encodeSpecUnaryRealTerm a
    have hm : (6 * p + 5) % 6 = 5 := by omega
    have hd : (6 * p + 5) / 6 = p := by omega
    simp [hm, hd, p, iha]

theorem encodeSpecUnaryRealTerm_ofNat (n : ℕ) :
    encodeSpecUnaryRealTerm (ofNatSpecUnaryRealTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [ofNatSpecUnaryRealTerm, encodeSpecUnaryRealTerm]
    | 1 => simp [ofNatSpecUnaryRealTerm, encodeSpecUnaryRealTerm]
    | m + 2 =>
      rw [ofNatSpecUnaryRealTerm]
      have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · simp only [h, encodeSpecUnaryRealTerm]; omega
      · simp only [h, encodeSpecUnaryRealTerm, Denumerable.encode_ofNat]; omega
      · have h1 : (m / 6).unpair.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 6).unpair.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecUnaryRealTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have h1 : (m / 6).unpair.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 6).unpair.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecUnaryRealTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have h1 : (m / 6).unpair.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 6).unpair.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecUnaryRealTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have hq : m / 6 < m + 2 := by omega
        simp only [h, encodeSpecUnaryRealTerm, ih _ hq]; omega

instance instDenumerableSpecUnaryRealTerm : Denumerable SpecUnaryRealTerm where
  encode := encodeSpecUnaryRealTerm
  decode n := some (ofNatSpecUnaryRealTerm n)
  encodek t := by simp [ofNatSpecUnaryRealTerm_encode]
  decode_inv n := ⟨ofNatSpecUnaryRealTerm n, rfl, encodeSpecUnaryRealTerm_ofNat n⟩

instance instPrimcodableSpecUnaryRealTerm : Primcodable SpecUnaryRealTerm :=
  Primcodable.ofEquiv ℕ (Denumerable.eqv SpecUnaryRealTerm)

/-- First-order specification language of `S_0` with `iota : ℤ → ℝ` genuinely replaced by
`j : ℤ → ℝ` (`n ↦ 1 / n` for `n ≥ 1`), retaining `(ℤ, 0, 1, +, <, m | ·)`, `(ℝ, 0, 1, +, -, ·, <)`,
and `𝕂` (`Theorem 6.2(c)`, bullet 3). -/
inductive SpecUnaryRecipFormula : Type
  | kleeneEq : SpecKleeneTerm → SpecKleeneTerm → SpecUnaryRecipFormula
  | intEq : SpecIntTerm → SpecIntTerm → SpecUnaryRecipFormula
  | intLe : SpecIntTerm → SpecIntTerm → SpecUnaryRecipFormula
  | divMult : ℕ+ → SpecIntTerm → SpecUnaryRecipFormula
  | realEq : SpecUnaryRealTerm → SpecUnaryRealTerm → SpecUnaryRecipFormula
  | realLt : SpecUnaryRealTerm → SpecUnaryRealTerm → SpecUnaryRecipFormula
  | not : SpecUnaryRecipFormula → SpecUnaryRecipFormula
  | and : SpecUnaryRecipFormula → SpecUnaryRecipFormula → SpecUnaryRecipFormula
  | existsKleene : ℕ → SpecUnaryRecipFormula → SpecUnaryRecipFormula
  | existsInt : ℕ → SpecUnaryRecipFormula → SpecUnaryRecipFormula
  | existsReal : ℕ → SpecUnaryRecipFormula → SpecUnaryRecipFormula
  deriving DecidableEq

/-- Semantic evaluation of `SpecUnaryRecipFormula` in the `j`-variant of `S_0`. -/
noncomputable def SpecUnaryRecipFormula.eval (ρ : SpecEnv) : SpecUnaryRecipFormula → Prop
  | .kleeneEq a b => a.eval ρ = b.eval ρ
  | .intEq a b => a.eval ρ = b.eval ρ
  | .intLe a b => a.eval ρ ≤ b.eval ρ
  | .divMult m t => (m.val : ℤ) ∣ t.eval ρ
  | .realEq a b => a.eval ρ = b.eval ρ
  | .realLt a b => a.eval ρ < b.eval ρ
  | .not φ => ¬ φ.eval ρ
  | .and φ ψ => φ.eval ρ ∧ ψ.eval ρ
  | .existsKleene k φ => ∃ b : Kleene, φ.eval (ρ.setKleene k b)
  | .existsInt k φ => ∃ z : ℤ, φ.eval (ρ.setInt k z)
  | .existsReal k φ => ∃ r : ℝ, φ.eval (ρ.setReal k r)

/-- Free `(int, real, kleene)` variables of a `SpecUnaryRecipFormula`. -/
def SpecUnaryRecipFormula.freeVars : SpecUnaryRecipFormula → List ℕ × List ℕ × List ℕ
  | .kleeneEq a b => ([], [], a.freeVars ++ b.freeVars)
  | .intEq a b | .intLe a b => (a.freeVars.1 ++ b.freeVars.1, [], [])
  | .divMult _ t => (t.freeVars.1, [], [])
  | .realEq a b | .realLt a b =>
      (a.freeVars.1 ++ b.freeVars.1, a.freeVars.2 ++ b.freeVars.2, [])
  | .not φ => φ.freeVars
  | .and φ ψ =>
      let f₁ := φ.freeVars; let f₂ := ψ.freeVars
      (f₁.1 ++ f₂.1, f₁.2.1 ++ f₂.2.1, f₁.2.2 ++ f₂.2.2)
  | .existsKleene k φ => let f := φ.freeVars; (f.1, f.2.1, f.2.2.filter (· ≠ k))
  | .existsInt k φ => let f := φ.freeVars; (f.1.filter (· ≠ k), f.2.1, f.2.2)
  | .existsReal k φ => let f := φ.freeVars; (f.1, f.2.1.filter (· ≠ k), f.2.2)

/-- Closedness of a `SpecUnaryRecipFormula`. -/
def SpecUnaryRecipFormula.IsClosed (φ : SpecUnaryRecipFormula) : Prop :=
  let fv := φ.freeVars
  fv.1 = [] ∧ fv.2.1 = [] ∧ fv.2.2 = []

/-- Explicit bijection `SpecUnaryRecipFormula → ℕ`. -/
def encodeSpecUnaryRecipFormula : SpecUnaryRecipFormula → ℕ
  | .kleeneEq a b => 11 * Nat.pair (encodeSpecKleeneTerm a) (encodeSpecKleeneTerm b)
  | .intEq a b => 11 * Nat.pair (encodeSpecIntTerm a) (encodeSpecIntTerm b) + 1
  | .intLe a b => 11 * Nat.pair (encodeSpecIntTerm a) (encodeSpecIntTerm b) + 2
  | .divMult m t => 11 * Nat.pair (m.val - 1) (encodeSpecIntTerm t) + 3
  | .realEq a b => 11 * Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b) + 4
  | .realLt a b => 11 * Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b) + 5
  | .not φ => 11 * encodeSpecUnaryRecipFormula φ + 6
  | .and φ ψ =>
      11 * Nat.pair (encodeSpecUnaryRecipFormula φ) (encodeSpecUnaryRecipFormula ψ) + 7
  | .existsKleene k φ => 11 * Nat.pair k (encodeSpecUnaryRecipFormula φ) + 8
  | .existsInt k φ => 11 * Nat.pair k (encodeSpecUnaryRecipFormula φ) + 9
  | .existsReal k φ => 11 * Nat.pair k (encodeSpecUnaryRecipFormula φ) + 10

/-- Inverse decoder `ℕ → SpecUnaryRecipFormula`. -/
def ofNatSpecUnaryRecipFormula (n : ℕ) : SpecUnaryRecipFormula :=
  let p := n / 11
  match n % 11 with
  | 0 => .kleeneEq (ofNatSpecKleeneTerm p.unpair.1) (ofNatSpecKleeneTerm p.unpair.2)
  | 1 => .intEq (ofNatSpecIntTerm p.unpair.1) (ofNatSpecIntTerm p.unpair.2)
  | 2 => .intLe (ofNatSpecIntTerm p.unpair.1) (ofNatSpecIntTerm p.unpair.2)
  | 3 => .divMult ⟨p.unpair.1 + 1, Nat.succ_pos _⟩ (ofNatSpecIntTerm p.unpair.2)
  | 4 => .realEq (ofNatSpecUnaryRealTerm p.unpair.1) (ofNatSpecUnaryRealTerm p.unpair.2)
  | 5 => .realLt (ofNatSpecUnaryRealTerm p.unpair.1) (ofNatSpecUnaryRealTerm p.unpair.2)
  | 6 => if _h : p < n then .not (ofNatSpecUnaryRecipFormula p) else .kleeneEq .ff .ff
  | 7 =>
    if h : p < n then
      have _h1 : p.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p) h
      have _h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
      .and (ofNatSpecUnaryRecipFormula p.unpair.1) (ofNatSpecUnaryRecipFormula p.unpair.2)
    else .kleeneEq .ff .ff
  | 8 =>
    if h : p < n then
      have _h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
      .existsKleene p.unpair.1 (ofNatSpecUnaryRecipFormula p.unpair.2)
    else .kleeneEq .ff .ff
  | 9 =>
    if h : p < n then
      have _h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
      .existsInt p.unpair.1 (ofNatSpecUnaryRecipFormula p.unpair.2)
    else .kleeneEq .ff .ff
  | _ =>
    if h : p < n then
      have _h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
      .existsReal p.unpair.1 (ofNatSpecUnaryRecipFormula p.unpair.2)
    else .kleeneEq .ff .ff
termination_by n

theorem ofNatSpecUnaryRecipFormula_encode (φ : SpecUnaryRecipFormula) :
    ofNatSpecUnaryRecipFormula (encodeSpecUnaryRecipFormula φ) = φ := by
  induction φ with
  | kleeneEq a b =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (encodeSpecKleeneTerm a) (encodeSpecKleeneTerm b)
    have hm : (11 * p) % 11 = 0 := by omega
    have hd : (11 * p) / 11 = p := by omega
    simp [hm, hd, p]
  | intEq a b =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (encodeSpecIntTerm a) (encodeSpecIntTerm b)
    have hm : (11 * p + 1) % 11 = 1 := by omega
    have hd : (11 * p + 1) / 11 = p := by omega
    simp [hm, hd, p, ofNat_encode_mutual.1]
  | intLe a b =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (encodeSpecIntTerm a) (encodeSpecIntTerm b)
    have hm : (11 * p + 2) % 11 = 2 := by omega
    have hd : (11 * p + 2) / 11 = p := by omega
    simp [hm, hd, p, ofNat_encode_mutual.1]
  | divMult m t =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (m.val - 1) (encodeSpecIntTerm t)
    have hm : (11 * p + 3) % 11 = 3 := by omega
    have hd : (11 * p + 3) / 11 = p := by omega
    have hm1 : (⟨m.val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = m :=
      Subtype.ext (Nat.sub_add_cancel m.pos)
    simp [hm, hd, p, hm1, ofNat_encode_mutual.1]
  | realEq a b =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b)
    have hm : (11 * p + 4) % 11 = 4 := by omega
    have hd : (11 * p + 4) / 11 = p := by omega
    simp [hm, hd, p, ofNatSpecUnaryRealTerm_encode]
  | realLt a b =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (encodeSpecUnaryRealTerm a) (encodeSpecUnaryRealTerm b)
    have hm : (11 * p + 5) % 11 = 5 := by omega
    have hd : (11 * p + 5) / 11 = p := by omega
    simp [hm, hd, p, ofNatSpecUnaryRealTerm_encode]
  | not ψ ih =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := encodeSpecUnaryRecipFormula ψ
    have hm : (11 * p + 6) % 11 = 6 := by omega
    have hd : (11 * p + 6) / 11 = p := by omega
    have hlt : p < 11 * p + 6 := by omega
    simp [hm, hd, hlt, p, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair (encodeSpecUnaryRecipFormula ψ₁) (encodeSpecUnaryRecipFormula ψ₂)
    have hm : (11 * p + 7) % 11 = 7 := by omega
    have hd : (11 * p + 7) / 11 = p := by omega
    have hlt : p < 11 * p + 7 := by omega
    simp [hm, hd, hlt, p, ih₁, ih₂]
  | existsKleene k ψ ih =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair k (encodeSpecUnaryRecipFormula ψ)
    have hm : (11 * p + 8) % 11 = 8 := by omega
    have hd : (11 * p + 8) / 11 = p := by omega
    have hlt : p < 11 * p + 8 := by omega
    simp [hm, hd, hlt, p, ih]
  | existsInt k ψ ih =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair k (encodeSpecUnaryRecipFormula ψ)
    have hm : (11 * p + 9) % 11 = 9 := by omega
    have hd : (11 * p + 9) / 11 = p := by omega
    have hlt : p < 11 * p + 9 := by omega
    simp [hm, hd, hlt, p, ih]
  | existsReal k ψ ih =>
    rw [encodeSpecUnaryRecipFormula, ofNatSpecUnaryRecipFormula]
    set p := Nat.pair k (encodeSpecUnaryRecipFormula ψ)
    have hm : (11 * p + 10) % 11 = 10 := by omega
    have hd : (11 * p + 10) / 11 = p := by omega
    have hlt : p < 11 * p + 10 := by omega
    simp [hm, hd, hlt, p, ih]

theorem encodeSpecUnaryRecipFormula_ofNat (n : ℕ) :
    encodeSpecUnaryRecipFormula (ofNatSpecUnaryRecipFormula n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ofNatSpecUnaryRecipFormula]
    have hr : n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨
        n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
    have hk : ∀ m, encodeSpecKleeneTerm (ofNatSpecKleeneTerm m) = m := fun m ↦
      @Denumerable.encode_ofNat SpecKleeneTerm _ m
    have hi : ∀ m, encodeSpecIntTerm (ofNatSpecIntTerm m) = m := fun m ↦
      @Denumerable.encode_ofNat SpecIntTerm _ m
    rcases hr with h | h | h | h | h | h | h | h | h | h | h
    · simp only [h, encodeSpecUnaryRecipFormula, hk, Nat.pair_unpair]; omega
    · simp only [h, encodeSpecUnaryRecipFormula, hi, Nat.pair_unpair]; omega
    · simp only [h, encodeSpecUnaryRecipFormula, hi, Nat.pair_unpair]; omega
    · simp only [h, encodeSpecUnaryRecipFormula, PNat.mk_coe, hi, Nat.add_sub_cancel,
        Nat.pair_unpair]; omega
    · simp only [h, encodeSpecUnaryRecipFormula, encodeSpecUnaryRealTerm_ofNat, Nat.pair_unpair]
      omega
    · simp only [h, encodeSpecUnaryRecipFormula, encodeSpecUnaryRealTerm_ofNat, Nat.pair_unpair]
      omega
    · have hlt : n / 11 < n := by omega
      simp only [h, hlt, ↓reduceDIte, encodeSpecUnaryRecipFormula, ih (n / 11) hlt]; omega
    · have hlt : n / 11 < n := by omega
      have h1 : (n / 11).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have h2 : (n / 11).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeSpecUnaryRecipFormula, ih _ h1, ih _ h2,
        Nat.pair_unpair]; omega
    · have hlt : n / 11 < n := by omega
      have h2 : (n / 11).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeSpecUnaryRecipFormula, ih _ h2, Nat.pair_unpair]; omega
    · have hlt : n / 11 < n := by omega
      have h2 : (n / 11).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeSpecUnaryRecipFormula, ih _ h2, Nat.pair_unpair]; omega
    · have hlt : n / 11 < n := by omega
      have h2 : (n / 11).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeSpecUnaryRecipFormula, ih _ h2, Nat.pair_unpair]; omega

instance instDenumerableSpecUnaryRecipFormula : Denumerable SpecUnaryRecipFormula where
  encode := encodeSpecUnaryRecipFormula
  decode n := some (ofNatSpecUnaryRecipFormula n)
  encodek φ := by simp [ofNatSpecUnaryRecipFormula_encode]
  decode_inv n := ⟨ofNatSpecUnaryRecipFormula n, rfl, encodeSpecUnaryRecipFormula_ofNat n⟩

instance instPrimcodableSpecUnaryRecipFormula : Primcodable SpecUnaryRecipFormula :=
  Primcodable.ofEquiv ℕ (Denumerable.eqv SpecUnaryRecipFormula)

private def qfToUnaryReal : QFArithTerm → SpecUnaryRealTerm
  | .var k => .var k
  | .zero => .zero
  | .one => .one
  | .add a b => .add (qfToUnaryReal a) (qfToUnaryReal b)
  | .mul a b => .mul (qfToUnaryReal a) (qfToUnaryReal b)

private def unaryNatGuard (k : ℕ) : SpecUnaryRecipFormula :=
  .existsInt 0 (.and (.intLe .one (.var 0))
    (.realEq (.mul (.recip (.var 0)) (.add (.var k) .one)) .one))

private def wrapUnaryExistsReal : ℕ → SpecUnaryRecipFormula → SpecUnaryRecipFormula
  | 0, φ => φ
  | n + 1, φ => .existsReal n (.and (unaryNatGuard n) (wrapUnaryExistsReal n φ))

/-- **Theorem 6.2(c), Bullet 3**: replacing `iota : z ↦ 2^z` with the unary precision embedding
`j : n ↦ 1/n` (`n ≥ 1`) destroys decidability of the first-order theory (`lmcs_final.tex`
line 2481). -/
theorem not_computablePred_specUnaryRecip_sentence_truth :
    ¬ ComputablePred fun φ : SpecUnaryRecipFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ := by
  intro hdec
  have huVar : Primrec SpecUnaryRealTerm.var := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun k : ℕ ↦ 6 * k + 2
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.id)
      (Primrec.const 2)
  have huAdd : Primrec₂ SpecUnaryRealTerm.add := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecUnaryRealTerm × SpecUnaryRealTerm ↦ 6 * Encodable.encode p + 4
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.encode)
      (Primrec.const 4)
  have huMul : Primrec₂ SpecUnaryRealTerm.mul := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecUnaryRealTerm × SpecUnaryRealTerm ↦ 6 * Encodable.encode p + 6
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.encode)
      (Primrec.const 6)
  have hrealEq : Primrec₂ SpecUnaryRecipFormula.realEq := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecUnaryRealTerm × SpecUnaryRealTerm ↦ 11 * Encodable.encode p + 4
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
      (Primrec.const 4)
  have hand : Primrec₂ SpecUnaryRecipFormula.and := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecUnaryRecipFormula × SpecUnaryRecipFormula ↦
      11 * Encodable.encode p + 7
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
      (Primrec.const 7)
  have hexInt : Primrec₂ SpecUnaryRecipFormula.existsInt := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : ℕ × SpecUnaryRecipFormula ↦ 11 * Encodable.encode p + 9
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
      (Primrec.const 9)
  have hexReal : Primrec₂ SpecUnaryRecipFormula.existsReal := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : ℕ × SpecUnaryRecipFormula ↦ 11 * Encodable.encode p + 10
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
      (Primrec.const 10)
  have htr : Primrec qfToUnaryReal := by
    have h := QFArithTerm.primrec_recOn (α := QFArithTerm) (σ := SpecUnaryRealTerm)
      Primrec.id (huVar.comp Primrec.snd).to₂ (Primrec.const SpecUnaryRealTerm.zero)
      (Primrec.const SpecUnaryRealTerm.one)
      (huAdd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
      (huMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    refine h.of_eq fun t ↦ ?_
    induction t with
    | var _ | zero | one => rfl
    | add _ _ iha ihb => simp only [qfToUnaryReal, id_eq, ← iha, ← ihb]
    | mul _ _ iha ihb => simp only [qfToUnaryReal, id_eq, ← iha, ← ihb]
  have hguard_p : Primrec unaryNatGuard :=
    hexInt.comp (Primrec.const 0)
      (hand.comp (Primrec.const (SpecUnaryRecipFormula.intLe .one (.var 0)))
        (hrealEq.comp
          (huMul.comp (Primrec.const (SpecUnaryRealTerm.recip (.var 0)))
            (huAdd.comp huVar (Primrec.const SpecUnaryRealTerm.one)))
          (Primrec.const SpecUnaryRealTerm.one)))
  have hwrap_p : Primrec₂ wrapUnaryExistsReal := by
    refine Primrec₂.of_eq
      (Primrec.nat_rec' Primrec.fst Primrec.snd
        (hexReal.comp (Primrec.fst.comp Primrec.snd)
          (hand.comp (hguard_p.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.snd.comp Primrec.snd))).to₂).to₂ fun n φ ↦ ?_
    induction n with
    | zero => rfl
    | succ k ih => simp [wrapUnaryExistsReal, ih]
  let mkSent : QFArithTerm × QFArithTerm → SpecUnaryRecipFormula := fun p ↦
    wrapUnaryExistsReal (max p.1.varBound p.2.varBound)
      (.realEq (qfToUnaryReal p.1) (qfToUnaryReal p.2))
  have hmk : Primrec mkSent :=
    hwrap_p.comp
      (Primrec.nat_max.comp
        (QFArithTerm.primrec_varBound.comp Primrec.fst)
        (QFArithTerm.primrec_varBound.comp Primrec.snd))
      (hrealEq.comp (htr.comp Primrec.fst) (htr.comp Primrec.snd))
  refine QFArithTerm.not_computablePred_exists_eval_eq
    (ComputablePred.computable_of_manyOneReducible ⟨mkSent, hmk.to_comp, fun p ↦ ?_⟩ hdec)
  set N := max p.1.varBound p.2.varBound
  have hguard_ev : ∀ ρ k, (unaryNatGuard k).eval ρ ↔ ∃ m : ℕ, ρ.realVar k = (m : ℝ) := by
    intro ρ k
    simp only [unaryNatGuard, SpecUnaryRecipFormula.eval, SpecUnaryRealTerm.eval,
      SpecIntTerm.eval_one, SpecIntTerm.eval_var,
      SpecEnv.setInt_intVar, SpecEnv.setInt_realVar, Function.update_self, unaryRecip]
    constructor
    · rintro ⟨z, hz1, heq⟩
      have hpos : (0 : ℤ) < z := by omega
      rw [ite_eq_left hpos] at heq
      have hzr : (z : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
      have hsum : ρ.realVar k + 1 = (z : ℝ) := by
        have := congrArg (fun u : ℝ ↦ (z : ℝ) * u) heq
        rw [← mul_assoc, mul_inv_cancel₀ hzr, one_mul, mul_one] at this
        exact this
      refine ⟨(z - 1).toNat, ?_⟩
      have hzsub : (0 : ℤ) ≤ z - 1 := by omega
      have hcast : ((z - 1).toNat : ℝ) = (z : ℝ) - 1 := by
        have h1 : ((z - 1).toNat : ℤ) = z - 1 := Int.toNat_of_nonneg hzsub
        exact_mod_cast h1
      linarith
    · rintro ⟨m, hm⟩
      refine ⟨(m : ℤ) + 1, by omega, ?_⟩
      have hpos : (0 : ℤ) < (m : ℤ) + 1 := by omega
      rw [ite_eq_left hpos, hm]
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hcast : (((m : ℤ) + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, inv_mul_cancel₀ hne]
  have hwrap_ev : ∀ (n : ℕ) (φ : SpecUnaryRecipFormula) (ρ : SpecEnv),
      (wrapUnaryExistsReal n φ).eval ρ ↔ ∃ f : ℕ → ℕ, φ.eval (setRealNatBlock ρ n f) := by
    intro n; induction n with
    | zero =>
      intro φ ρ
      have heq : ∀ f : ℕ → ℕ, setRealNatBlock ρ 0 f = ρ := fun f ↦ by
        cases ρ; simp [setRealNatBlock_def]
      simp [wrapUnaryExistsReal, heq]
    | succ k ih =>
      intro φ ρ
      simp only [wrapUnaryExistsReal, SpecUnaryRecipFormula.eval, hguard_ev,
        SpecEnv.setReal_realVar, Function.update_self, ih]
      constructor
      · rintro ⟨r, ⟨m, rfl⟩, f, hf⟩
        refine ⟨Function.update f k m, ?_⟩
        have heq : setRealNatBlock (ρ.setReal k (m : ℝ)) k f =
            setRealNatBlock ρ (k + 1) (Function.update f k m) := by
          cases ρ
          simp only [setRealNatBlock_def, SpecEnv.setReal_def, SpecEnv.mk.injEq, true_and, and_true]
          funext j
          by_cases hj : j < k
          · have hj1 : j < k + 1 := by omega
            have hne : j ≠ k := by omega
            simp [hj, hj1, Function.update_of_ne hne]
          · by_cases hjk : j = k
            · subst hjk; simp
            · have hj1 : ¬ j < k + 1 := by omega
              simp [hj, hj1, Function.update_of_ne hjk]
        rwa [← heq]
      · rintro ⟨f, hf⟩
        refine ⟨(f k : ℝ), ⟨f k, rfl⟩, f, ?_⟩
        have heq : setRealNatBlock (ρ.setReal k (f k : ℝ)) k f = setRealNatBlock ρ (k + 1) f := by
          cases ρ
          simp only [setRealNatBlock_def, SpecEnv.setReal_def, SpecEnv.mk.injEq, true_and, and_true]
          funext j
          by_cases hj : j < k
          · have hj1 : j < k + 1 := by omega
            simp [hj, hj1]
          · by_cases hjk : j = k
            · subst hjk; simp
            · have hj1 : ¬ j < k + 1 := by omega
              simp [hj, hj1, Function.update_of_ne hjk]
        rwa [heq]
  have hfv_t : ∀ t : QFArithTerm, (qfToUnaryReal t).freeVars.1 = [] ∧
      ∀ j ∈ (qfToUnaryReal t).freeVars.2, j < t.varBound := by
    intro t; induction t with
    | var k =>
      refine ⟨rfl, fun j hj ↦ ?_⟩
      simp only [qfToUnaryReal, SpecUnaryRealTerm.freeVars, List.mem_singleton] at hj
      subst hj; simp
    | zero | one => simp [qfToUnaryReal, SpecUnaryRealTerm.freeVars]
    | add _ _ iha ihb =>
      simp only [qfToUnaryReal, SpecUnaryRealTerm.freeVars, List.append_eq_nil_iff, List.mem_append]
      exact ⟨⟨iha.1, ihb.1⟩, fun j hj ↦ by
        rcases hj with h | h
        · exact lt_of_lt_of_le (iha.2 j h) (le_max_left _ _)
        · exact lt_of_lt_of_le (ihb.2 j h) (le_max_right _ _)⟩
    | mul _ _ iha ihb =>
      simp only [qfToUnaryReal, SpecUnaryRealTerm.freeVars, List.append_eq_nil_iff, List.mem_append]
      exact ⟨⟨iha.1, ihb.1⟩, fun j hj ↦ by
        rcases hj with h | h
        · exact lt_of_lt_of_le (iha.2 j h) (le_max_left _ _)
        · exact lt_of_lt_of_le (ihb.2 j h) (le_max_right _ _)⟩
  have hfv_w : ∀ (n : ℕ) (φ : SpecUnaryRecipFormula),
      φ.freeVars.1 = [] → φ.freeVars.2.2 = [] →
      (wrapUnaryExistsReal n φ).freeVars.1 = [] ∧
      (∀ j ∈ (wrapUnaryExistsReal n φ).freeVars.2.1, j ∈ φ.freeVars.2.1 ∧ n ≤ j) ∧
      (wrapUnaryExistsReal n φ).freeVars.2.2 = [] := by
    intro n; induction n with
    | zero => intro φ h1 h3; exact ⟨h1, fun j hj ↦ ⟨hj, Nat.zero_le j⟩, h3⟩
    | succ k ih =>
      intro φ h1 h3
      obtain ⟨ih1, ih2, ih3⟩ := ih φ h1 h3
      simp only [wrapUnaryExistsReal, unaryNatGuard, SpecUnaryRecipFormula.freeVars,
        SpecIntTerm.freeVars_var, SpecIntTerm.freeVars_one,
          SpecUnaryRealTerm.freeVars, List.append_nil,
          List.nil_append,
        List.cons_append, ih1, ih3]
      refine ⟨by decide, fun j hj ↦ ?_, trivial⟩
      rw [List.mem_filter, List.mem_cons] at hj
      rcases hj with ⟨rfl | hrest, hne⟩
      · simp at hne
      · obtain ⟨hm, hge⟩ := ih2 j hrest
        exact ⟨hm, by have hne' : j ≠ k := of_decide_eq_true hne; omega⟩
  have hcl : (mkSent p).IsClosed := by
    have h1 : (SpecUnaryRecipFormula.realEq (qfToUnaryReal p.1) (qfToUnaryReal p.2)).freeVars.1 =
        [] := by
      simp only [SpecUnaryRecipFormula.freeVars, List.append_eq_nil_iff]
      exact ⟨(hfv_t p.1).1, (hfv_t p.2).1⟩
    obtain ⟨r1, r2, r3⟩ := hfv_w N _ h1 rfl
    refine ⟨r1, List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ ?_, r3⟩
    obtain ⟨hm, hge⟩ := r2 j hj
    simp only [SpecUnaryRecipFormula.freeVars, List.mem_append] at hm
    rcases hm with h | h
    · exact absurd (lt_of_lt_of_le ((hfv_t p.1).2 j h) (le_max_left _ _)) (not_lt.mpr hge)
    · exact absurd (lt_of_lt_of_le ((hfv_t p.2).2 j h) (le_max_right _ _)) (not_lt.mpr hge)
  have hev_t : ∀ (t : QFArithTerm) (f : ℕ → ℕ) (ρ : SpecEnv), t.BoundedVars N →
      (qfToUnaryReal t).eval (setRealNatBlock ρ N f) = (t.eval f : ℝ) := by
    intro t f ρ hb; induction t with
    | var k =>
      rw [QFArithTerm.boundedVars_def] at hb
      simp [qfToUnaryReal, SpecUnaryRealTerm.eval, setRealNatBlock_def, hb]
    | zero => simp [qfToUnaryReal, SpecUnaryRealTerm.eval]
    | one => simp [qfToUnaryReal, SpecUnaryRealTerm.eval]
    | add _ _ iha ihb => simp [qfToUnaryReal, SpecUnaryRealTerm.eval, iha hb.1, ihb hb.2]
    | mul _ _ iha ihb => simp [qfToUnaryReal, SpecUnaryRealTerm.eval, iha hb.1, ihb hb.2]
  have hev : ∀ ρ : SpecEnv, (mkSent p).eval ρ ↔ ∃ f : ℕ → ℕ, p.1.eval f = p.2.eval f := by
    intro ρ
    rw [hwrap_ev N]
    refine exists_congr fun f ↦ ?_
    simp only [SpecUnaryRecipFormula.eval]
    rw [hev_t p.1 f ρ (p.1.boundedVars_varBound.mono (le_max_left _ _)),
      hev_t p.2 f ρ (p.2.boundedVars_varBound.mono (le_max_right _ _))]
    exact Nat.cast_inj
  exact ⟨fun h ↦ ⟨hcl, fun ρ ↦ (hev ρ).mpr h⟩, fun h ↦ (hev zeroSpecEnv).mp (h.2 zeroSpecEnv)⟩

/-- First-order theory undecidability of `(ℝ, 0, 1, +, -, ·, ≤, {1/n : n ≥ 1})` in
`Language.orderedRingUnary` (re-exported from `PaperLib.ModelTheory.OMinimality.PowersOfTwo`). -/
theorem realPosNatRecip_completeTheory_isUndecidable :
    (completeTheoryWithPred ℝ realPosNatRecipSet).IsUndecidable :=
  completeTheoryWithPred_real_posNatRecip_isUndecidable

/-! #### 2.4 Expansion (c4): Transcendental Functions `(exp, sin)` and Constants `(π, ln 2)` -/

/-- Real terms expanded with `exp`, `sin`, `π`, and `ln 2` (`Theorem 6.2(c)`, bullet 4). -/
inductive SpecTranscRealTerm : Type
  | zero : SpecTranscRealTerm
  | one : SpecTranscRealTerm
  | pi : SpecTranscRealTerm
  | ln2 : SpecTranscRealTerm
  | var : ℕ → SpecTranscRealTerm
  | iota : SpecIntTerm → SpecTranscRealTerm
  | add : SpecTranscRealTerm → SpecTranscRealTerm → SpecTranscRealTerm
  | sub : SpecTranscRealTerm → SpecTranscRealTerm → SpecTranscRealTerm
  | mul : SpecTranscRealTerm → SpecTranscRealTerm → SpecTranscRealTerm
  | neg : SpecTranscRealTerm → SpecTranscRealTerm
  | exp : SpecTranscRealTerm → SpecTranscRealTerm
  | sin : SpecTranscRealTerm → SpecTranscRealTerm
  deriving DecidableEq, Repr

/-- Evaluates a `SpecTranscRealTerm` in `(ℝ, 0, 1, +, -, ·, 2^·, exp, sin, π, ln 2)`. -/
noncomputable def SpecTranscRealTerm.eval (ρ : SpecEnv) : SpecTranscRealTerm → ℝ
  | .zero => 0
  | .one => 1
  | .pi => Real.pi
  | .ln2 => Real.log 2
  | .var k => ρ.realVar k
  | .iota t => Papers.arxiv_1608_05787.iota (t.eval ρ)
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .neg a => -(a.eval ρ)
  | .exp a => Real.exp (a.eval ρ)
  | .sin a => Real.sin (a.eval ρ)

/-- Free `(int, real)` variables of a `SpecTranscRealTerm`. -/
def SpecTranscRealTerm.freeVars : SpecTranscRealTerm → List ℕ × List ℕ
  | .zero | .one | .pi | .ln2 => ([], [])
  | .var k => ([], [k])
  | .iota t => (t.freeVars.1, [])
  | .add a b | .sub a b | .mul a b => (a.freeVars.1 ++ b.freeVars.1, a.freeVars.2 ++ b.freeVars.2)
  | .neg a | .exp a | .sin a => a.freeVars

/-- Explicit bijection `SpecTranscRealTerm → ℕ`. -/
def encodeSpecTranscRealTerm : SpecTranscRealTerm → ℕ
  | .zero => 0
  | .one => 1
  | .pi => 2
  | .ln2 => 3
  | .var k => 8 * k + 4
  | .iota t => 8 * Encodable.encode t + 5
  | .add a b => 8 * Nat.pair (encodeSpecTranscRealTerm a) (encodeSpecTranscRealTerm b) + 6
  | .sub a b => 8 * Nat.pair (encodeSpecTranscRealTerm a) (encodeSpecTranscRealTerm b) + 7
  | .mul a b => 8 * Nat.pair (encodeSpecTranscRealTerm a) (encodeSpecTranscRealTerm b) + 8
  | .neg a => 8 * encodeSpecTranscRealTerm a + 9
  | .exp a => 8 * encodeSpecTranscRealTerm a + 10
  | .sin a => 8 * encodeSpecTranscRealTerm a + 11

/-- Inverse decoder `ℕ → SpecTranscRealTerm`. -/
def ofNatSpecTranscRealTerm : ℕ → SpecTranscRealTerm
  | 0 => .zero
  | 1 => .one
  | 2 => .pi
  | 3 => .ln2
  | n + 4 =>
    match n % 8 with
    | 0 => .var (n / 8)
    | 1 => .iota (Denumerable.ofNat SpecIntTerm (n / 8))
    | 2 =>
      .add (ofNatSpecTranscRealTerm (n / 8).unpair.1) (ofNatSpecTranscRealTerm (n / 8).unpair.2)
    | 3 =>
      .sub (ofNatSpecTranscRealTerm (n / 8).unpair.1) (ofNatSpecTranscRealTerm (n / 8).unpair.2)
    | 4 =>
      .mul (ofNatSpecTranscRealTerm (n / 8).unpair.1) (ofNatSpecTranscRealTerm (n / 8).unpair.2)
    | 5 => .neg (ofNatSpecTranscRealTerm (n / 8))
    | 6 => .exp (ofNatSpecTranscRealTerm (n / 8))
    | _ => .sin (ofNatSpecTranscRealTerm (n / 8))
termination_by n => n
decreasing_by
  all_goals
    simp_wf
    have := Nat.unpair_left_le (n / 8)
    have := Nat.unpair_right_le (n / 8)
    omega

theorem ofNatSpecTranscRealTerm_encode (t : SpecTranscRealTerm) :
    ofNatSpecTranscRealTerm (encodeSpecTranscRealTerm t) = t := by
  induction t with
  | zero | one | pi | ln2 => simp [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
  | var k =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    have hm : (8 * k) % 8 = 0 := by omega
    have hd : (8 * k) / 8 = k := by omega
    simp [hm, hd]
  | iota s =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    have hm : (8 * Encodable.encode s + 1) % 8 = 1 := by omega
    have hd : (8 * Encodable.encode s + 1) / 8 = Encodable.encode s := by omega
    simp [hm, hd]
  | add a b iha ihb =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    set p := Nat.pair (encodeSpecTranscRealTerm a) (encodeSpecTranscRealTerm b)
    have hm : (8 * p + 2) % 8 = 2 := by omega
    have hd : (8 * p + 2) / 8 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | sub a b iha ihb =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    set p := Nat.pair (encodeSpecTranscRealTerm a) (encodeSpecTranscRealTerm b)
    have hm : (8 * p + 3) % 8 = 3 := by omega
    have hd : (8 * p + 3) / 8 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | mul a b iha ihb =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    set p := Nat.pair (encodeSpecTranscRealTerm a) (encodeSpecTranscRealTerm b)
    have hm : (8 * p + 4) % 8 = 4 := by omega
    have hd : (8 * p + 4) / 8 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | neg a iha =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    set p := encodeSpecTranscRealTerm a
    have hm : (8 * p + 5) % 8 = 5 := by omega
    have hd : (8 * p + 5) / 8 = p := by omega
    simp [hm, hd, p, iha]
  | exp a iha =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    set p := encodeSpecTranscRealTerm a
    have hm : (8 * p + 6) % 8 = 6 := by omega
    have hd : (8 * p + 6) / 8 = p := by omega
    simp [hm, hd, p, iha]
  | sin a iha =>
    rw [encodeSpecTranscRealTerm, ofNatSpecTranscRealTerm]
    set p := encodeSpecTranscRealTerm a
    have hm : (8 * p + 7) % 8 = 7 := by omega
    have hd : (8 * p + 7) / 8 = p := by omega
    simp [hm, hd, p, iha]

theorem encodeSpecTranscRealTerm_ofNat (n : ℕ) :
    encodeSpecTranscRealTerm (ofNatSpecTranscRealTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp [ofNatSpecTranscRealTerm, encodeSpecTranscRealTerm]
    | m + 4 =>
      rw [ofNatSpecTranscRealTerm]
      have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
          m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
      rcases hr with h | h | h | h | h | h | h | h
      · simp only [h, encodeSpecTranscRealTerm]; omega
      · simp only [h, encodeSpecTranscRealTerm, Denumerable.encode_ofNat]; omega
      · have h1 : (m / 8).unpair.1 < m + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 8).unpair.2 < m + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecTranscRealTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have h1 : (m / 8).unpair.1 < m + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 8).unpair.2 < m + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecTranscRealTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have h1 : (m / 8).unpair.1 < m + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 8).unpair.2 < m + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecTranscRealTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have hq : m / 8 < m + 4 := by omega
        simp only [h, encodeSpecTranscRealTerm, ih _ hq]; omega
      · have hq : m / 8 < m + 4 := by omega
        simp only [h, encodeSpecTranscRealTerm, ih _ hq]; omega
      · have hq : m / 8 < m + 4 := by omega
        simp only [h, encodeSpecTranscRealTerm, ih _ hq]; omega

instance instDenumerableSpecTranscRealTerm : Denumerable SpecTranscRealTerm where
  encode := encodeSpecTranscRealTerm
  decode n := some (ofNatSpecTranscRealTerm n)
  encodek t := by simp [ofNatSpecTranscRealTerm_encode]
  decode_inv n := ⟨ofNatSpecTranscRealTerm n, rfl, encodeSpecTranscRealTerm_ofNat n⟩

instance instPrimcodableSpecTranscRealTerm : Primcodable SpecTranscRealTerm :=
  Primcodable.ofEquiv ℕ (Denumerable.eqv SpecTranscRealTerm)

/-- First-order expansion of `L_0` with `(exp, sin, π, ln 2)` (`Theorem 6.2(c)`, bullet 4). -/
abbrev SpecTranscFormula := ExpandedFormula (SpecTranscRealTerm × SpecTranscRealTerm)

/-- Evaluation of `SpecTranscFormula` over `S_0` expanded with `(exp, sin, π, ln 2)`. -/
noncomputable def SpecTranscFormula.eval (ρ : SpecEnv) (φ : SpecTranscFormula) : Prop :=
  ExpandedFormula.eval (fun ρ' p ↦ p.1.eval ρ' = p.2.eval ρ') ρ φ

/-- Closedness of a `SpecTranscFormula`. -/
def SpecTranscFormula.IsClosed (φ : SpecTranscFormula) : Prop :=
  ExpandedFormula.IsClosed (fun p ↦ (p.1.freeVars.1 ++ p.2.freeVars.1,
    p.1.freeVars.2 ++ p.2.freeVars.2, [])) φ

/-- **Theorem 6.2(c), Bullet 4**: expanding `S_0` with `(exp, sin, π, ln 2)` yields an undecidable
first-order theory (`lmcs_final.tex` line 2482; `ℕ` is defined via `0 ≤ x ∧ sin(π · x) = 0`). -/
theorem not_computablePred_specTransc_sentence_truth :
    ¬ ComputablePred fun φ : SpecTranscFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ := by
  let guard : ℕ → SpecTranscFormula := fun k ↦
    .and (.base (.realLe .zero (.var k))) (.extra (.sin (.mul .pi (.var k)), .zero))
  have htVar : Primrec SpecTranscRealTerm.var := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun k : ℕ ↦ 8 * k + 4
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id)
      (Primrec.const 4)
  have htMul : Primrec₂ SpecTranscRealTerm.mul := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecTranscRealTerm × SpecTranscRealTerm ↦ 8 * Encodable.encode p + 8
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.encode)
      (Primrec.const 8)
  have htSin : Primrec SpecTranscRealTerm.sin := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun t : SpecTranscRealTerm ↦ 8 * Encodable.encode t + 11
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.encode)
      (Primrec.const 11)
  refine ExpandedFormula.not_computablePred_closed_truth_of_natGuard
    (fun ρ' p ↦ p.1.eval ρ' = p.2.eval ρ')
    (fun p ↦ (p.1.freeVars.1 ++ p.2.freeVars.1, p.1.freeVars.2 ++ p.2.freeVars.2, []))
    guard ?_ ?_ ?_
  · exact primrec₂_expanded_and.comp
      (primrec_expanded_base.comp
        (primrec₂_specFormula0_realLe.comp (Primrec.const SpecRealTerm.zero)
          primrec_specRealTerm_var))
      (primrec_expanded_extra (Atom := SpecTranscRealTerm × SpecTranscRealTerm)
        (Primrec.encode.comp
          (Primrec.pair (htSin.comp (htMul.comp (Primrec.const SpecTranscRealTerm.pi) htVar))
            (Primrec.const SpecTranscRealTerm.zero))))
  · intro k
    simp [guard, ExpandedFormula.freeVars_base, ExpandedFormula.freeVars_extra,
      ExpandedFormula.freeVars_and,
      SpecFormula.freeVars_realLt, SpecFormula.freeVars_not, SpecFormula.realLe_def,
      SpecRealTerm.freeVars_var, SpecRealTerm.freeVars_zero, SpecTranscRealTerm.freeVars]
  · intro ρ k
    simp only [guard, ExpandedFormula.eval_base, ExpandedFormula.eval_extra,
      ExpandedFormula.eval_and, SpecFormula.eval_realLe,
      SpecRealTerm.eval_zero, SpecRealTerm.eval_var,
      SpecTranscRealTerm.eval, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨hnn, z, hz⟩
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hEq : ρ.realVar k = (z : ℝ) := mul_left_cancel₀ hpi (by linarith)
      rw [hEq] at hnn ⊢
      have hz0 : 0 ≤ z := by exact_mod_cast hnn
      exact ⟨z.toNat, by exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
    · rintro ⟨m, hm⟩
      rw [hm]
      exact ⟨Nat.cast_nonneg m, (m : ℤ), by push_cast; ring⟩

/-- **Theorem 6.2(c) [HEADLINE]** (`t:Eike`, `lmcs_final.tex` lines 2475–2492): combined statement
that all four expansions of `S_0` (integer multiplication, unary `ℤ ⊆ ℝ` or coercion `ℤ ↪ ℝ`,
replacing `iota` by `j(n) = 1/n`, and adding `exp, sin, π, ln 2`) destroy decidability of the
first-order theory. -/
theorem specFormula0_expansions_undecidable :
    (¬ ComputablePred fun φ : SpecIntMulFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ) ∧
    (¬ ComputablePred fun φ : SpecIntPredFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ) ∧
    (¬ ComputablePred fun φ : SpecIntCastFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ) ∧
    (¬ ComputablePred fun φ : SpecUnaryRecipFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ) ∧
    (¬ ComputablePred fun φ : SpecTranscFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ) :=
  ⟨not_computablePred_specIntMul_sentence_truth,
   not_computablePred_specIntPred_sentence_truth,
   not_computablePred_specIntCast_sentence_truth,
   not_computablePred_specUnaryRecip_sentence_truth,
   not_computablePred_specTransc_sentence_truth⟩

end Theorem62cCont

/-! ### 3. Exponential Characterization and Non-Definability in `S_0` (`Example 6.6`) -/

section Example66

/-- Sharp unit-interval exponential bracket: for `0 ≤ x ≤ 1` and `1 ≤ n`,
`(1 + x / n) ^ n ≤ Real.exp x ≤ (1 + x / n) ^ (n + 1)`. -/
theorem exp_bracket_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 + x / (n : ℝ)) ^ n ≤ Real.exp x ∧ Real.exp x ≤ (1 + x / (n : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ 1 + x / (n : ℝ) := by positivity
  constructor
  · have h1 : 1 + x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (x / (n : ℝ))]
    calc (1 + x / (n : ℝ)) ^ n
        ≤ (Real.exp (x / (n : ℝ))) ^ n := pow_le_pow_left₀ hbase_nn h1 n
      _ = Real.exp ((n : ℝ) * (x / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp x := by rw [mul_div_cancel₀ x (ne_of_gt hn_pos)]
  · have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 - x := by linarith
    have hinv_le : 1 - x / ((n : ℝ) + 1) ≤ Real.exp (-(x / ((n : ℝ) + 1))) := by
      linarith [Real.add_one_le_exp (-(x / ((n : ℝ) + 1)))]
    have hpos_lhs : (0 : ℝ) < 1 - x / ((n : ℝ) + 1) := by
      rw [sub_pos, div_lt_one hn1_pos]; linarith
    have hstep : Real.exp (x / ((n : ℝ) + 1)) ≤ (1 - x / ((n : ℝ) + 1))⁻¹ := by
      rw [← inv_inv (Real.exp (x / ((n : ℝ) + 1))), ← Real.exp_neg]
      exact inv_anti₀ hpos_lhs hinv_le
    have hrat : (1 - x / ((n : ℝ) + 1))⁻¹ ≤ 1 + x / (n : ℝ) := by
      rw [inv_le_comm₀ hpos_lhs (by positivity)]
      have hprod : (1 - x / ((n : ℝ) + 1)) * (1 + x / (n : ℝ)) =
          1 + (x * (1 - x)) / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring
      have hge1 : 1 ≤ (1 - x / ((n : ℝ) + 1)) * (1 + x / (n : ℝ)) := by
        rw [hprod]; have : 0 ≤ x * (1 - x) := by nlinarith
        have : 0 ≤ x * (1 - x) / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
        linarith
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hsingle : Real.exp (x / ((n : ℝ) + 1)) ≤ 1 + x / (n : ℝ) := le_trans hstep hrat
    calc Real.exp x
        = Real.exp (((n + 1 : ℕ) : ℝ) * (x / ((n : ℝ) + 1))) := by
            push_cast; rw [mul_div_cancel₀ x (ne_of_gt hn1_pos)]
      _ = (Real.exp (x / ((n : ℝ) + 1))) ^ (n + 1) := Real.exp_nat_mul _ (n + 1)
      _ ≤ (1 + x / (n : ℝ)) ^ (n + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hsingle (n + 1)

/-- **Example 6.6** (`lmcs_final.tex` line 2643): series representation
`Real.exp 1 = ∑' n : ℕ, 1 / (n! : ℝ)`. -/
theorem exp_one_eq_tsum :
    Real.exp 1 = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp

/-- **Example 6.6** (`lmcs_final.tex` line 2643): limit characterization
`lim_{n → ∞} (1 + 1 / n) ^ n = Real.exp 1`. -/
theorem tendsto_one_add_inv_pow_exp_one :
    Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ n) atTop (nhds (Real.exp 1)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  have hlow : Tendsto (fun n : ℕ ↦ Real.exp 1 / (1 + 1 / (n : ℝ))) atTop (nhds (Real.exp 1)) := by
    have h := (tendsto_const_nhds (x := Real.exp 1)).div h1 one_ne_zero
    rw [div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hbr := (exp_bracket_unit (x := 1) zero_le_one le_rfl hn).2
    rw [pow_succ] at hbr
    have hpos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
    exact (div_le_iff₀ hpos).mpr hbr
  · exact eventually_atTop.mpr ⟨1, fun n hn ↦ (exp_bracket_unit zero_le_one le_rfl hn).1⟩

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := (exp_bracket_unit (x := 1) zero_le_one le_rfl (n := 5) (by omega)).2
  norm_num at h
  linarith

private lemma exp_lip_three_on_unit {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.exp x - Real.exp y| ≤ 3 * |x - y| := by
  have hdir : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → Real.exp v - Real.exp u ≤ 3 * (v - u) := by
    intro u v _ huv hv1
    have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
    have hfac : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    have hv_le : Real.exp v ≤ 3 := le_trans (Real.exp_le_exp.mpr hv1) exp_one_le_three
    have hsub_le : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith
    have hsub_nn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      have : Real.exp (-(v - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [hfac]
    calc Real.exp v * (1 - Real.exp (-(v - u)))
        ≤ 3 * (1 - Real.exp (-(v - u))) := mul_le_mul_of_nonneg_right hv_le hsub_nn
      _ ≤ 3 * (v - u) := by linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [hdir x y hx0 hxy hy1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hdir y x hy0 hyx hx1

/-- **Example 6.6** (`exa:Exp3`, `lmcs_final.tex` lines 2638–2646): uniqueness of `Real.exp` on
`[0, 1]` from the functional equation `g (x + y) = g x * g y`, Lipschitz-3 continuity, and
`g 1 = Real.exp 1`. -/
theorem exp_unique_on_unit {g : ℝ → ℝ}
    (hmul : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x + y ≤ 1 → g (x + y) = g x * g y)
    (hlip : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |g x - g y| ≤ 3 * |x - y|)
    (h1 : g 1 = Real.exp 1) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → g x = Real.exp x := by
  have hg0 : g 0 = 1 := by
    have h01 : g 1 = g 1 * g 0 := by
      simpa using hmul 1 0 zero_le_one le_rfl le_rfl zero_le_one (by norm_num)
    have hpos : g 1 ≠ 0 := by rw [h1]; exact ne_of_gt (Real.exp_pos 1)
    exact mul_left_cancel₀ hpos (by linarith)
  have hpow : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → (k : ℝ) * t ≤ 1 → g ((k : ℝ) * t) = g t ^ k := by
    intro k; induction k with
    | zero => intro t _ _; simp [hg0]
    | succ k ih =>
      intro t ht hle
      have hkt : (k : ℝ) * t ≤ 1 := by push_cast at hle; nlinarith
      have ht1 : t ≤ 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        push_cast at hle; nlinarith
      have hadd : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by push_cast; ring
      rw [hadd, hmul ((k : ℝ) * t) t (by positivity) hkt ht ht1 (by linarith),
        ih t ht hkt, pow_succ]
  have hrat : ∀ (p m : ℕ), 1 ≤ m → p ≤ m →
      g ((p : ℝ) / (m : ℝ)) = Real.exp ((p : ℝ) / (m : ℝ)) := by
    intro p m hm hpm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    have hg_inv_nn : 0 ≤ g (1 / (m : ℝ)) := by
      have hhalf_nn : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
      have hhalf_le : 1 / (2 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
      have hsum : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by field_simp; ring
      have hsq : g (1 / (m : ℝ)) = g (1 / (2 * (m : ℝ))) * g (1 / (2 * (m : ℝ))) := by
        rw [← hsum]
        exact hmul _ _ hhalf_nn hhalf_le hhalf_nn hhalf_le
          (by rw [hsum, div_le_one hm_pos]; exact_mod_cast hm)
      rw [hsq]; exact mul_self_nonneg _
    have hinv_pow : g (1 / (m : ℝ)) ^ m = Real.exp (1 / (m : ℝ)) ^ m := by
      have h1m : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
      rw [← hpow m (1 / (m : ℝ)) hinv_nn (by linarith), h1m, h1, ← Real.exp_nat_mul, h1m]
    have hinv_eq : g (1 / (m : ℝ)) = Real.exp (1 / (m : ℝ)) :=
      (pow_left_inj₀ hg_inv_nn (Real.exp_nonneg _) (by omega)).mp hinv_pow
    have hpm' : (p : ℝ) * (1 / (m : ℝ)) = (p : ℝ) / (m : ℝ) := by ring
    have hpm_le : (p : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
      rw [hpm', div_le_one hm_pos]; exact_mod_cast hpm
    rw [← hpm', hpow p (1 / (m : ℝ)) hinv_nn hpm_le, hinv_eq, ← Real.exp_nat_mul]
  intro x hx0 hx1
  by_contra hne
  have hdiff_pos : 0 < |g x - Real.exp x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (6 / |g x - Real.exp x|)
  have hm1 : 1 ≤ m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm_gt; linarith [div_pos (by norm_num : (0 : ℝ) < 6) hdiff_pos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let p := Nat.floor ((m : ℝ) * x)
  have hp_le_mx : (p : ℝ) ≤ (m : ℝ) * x := Nat.floor_le (by positivity)
  have hmx_lt : (m : ℝ) * x < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_le_m : p ≤ m := by
    have : (p : ℝ) ≤ (m : ℝ) := le_trans hp_le_mx (by nlinarith)
    exact_mod_cast this
  have hq0 : 0 ≤ (p : ℝ) / (m : ℝ) := by positivity
  have hq1 : (p : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hp_le_m)
  have hdist : |x - (p : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
    have hge : 0 ≤ x - (p : ℝ) / (m : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hm_pos]; linarith
    rw [abs_of_nonneg hge, sub_le_iff_le_add]
    have : 1 / (m : ℝ) + (p : ℝ) / (m : ℝ) = ((p : ℝ) + 1) / (m : ℝ) := by ring
    rw [this, le_div_iff₀ hm_pos]; linarith
  have htri : |g x - Real.exp x| ≤ 6 / (m : ℝ) := by
    calc |g x - Real.exp x|
        = |(g x - g ((p : ℝ) / (m : ℝ))) + (Real.exp ((p : ℝ) / (m : ℝ)) - Real.exp x)| := by
            rw [hrat p m hm1 hp_le_m]; ring_nf
      _ ≤ |g x - g ((p : ℝ) / (m : ℝ))| + |Real.exp ((p : ℝ) / (m : ℝ)) - Real.exp x| :=
            abs_add_le _ _
      _ ≤ 3 * |x - (p : ℝ) / (m : ℝ)| + 3 * |(p : ℝ) / (m : ℝ) - x| :=
            add_le_add (hlip x _ hx0 hx1 hq0 hq1) (exp_lip_three_on_unit hq0 hq1 hx0 hx1)
      _ = 6 * |x - (p : ℝ) / (m : ℝ)| := by rw [abs_sub_comm ((p : ℝ) / (m : ℝ)) x]; ring
      _ ≤ 6 * (1 / (m : ℝ)) := by linarith
      _ = 6 / (m : ℝ) := by ring
  have h6 : 6 / (m : ℝ) < |g x - Real.exp x| := by
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ hdiff_pos).mp hm_gt
    linarith
  linarith

private lemma ratPoly_const_sign_near_transcendental (P : Polynomial ℚ) {x₀ : ℝ}
    (htr : Transcendental ℚ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - x₀| < δ →
      (Polynomial.aeval x P = 0 ↔ Polynomial.aeval x₀ P = 0) ∧
      (Polynomial.aeval x P < 0 ↔ Polynomial.aeval x₀ P < 0) := by
  by_cases hP : P = 0
  · subst hP; exact ⟨1, one_pos, fun _ _ ↦ by simp⟩
  · have hne : Polynomial.aeval x₀ P ≠ 0 := fun h0 ↦ htr ⟨P, hP, h0⟩
    have hcont : Continuous (fun x : ℝ ↦ Polynomial.aeval x P) := by
      have heq : (fun x : ℝ ↦ Polynomial.aeval x P) =
          (fun x : ℝ ↦ (P.map (algebraMap ℚ ℝ)).eval x) := by
        funext x; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [heq]; exact (P.map (algebraMap ℚ ℝ)).continuous
    have hε : 0 < |Polynomial.aeval x₀ P| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) _ hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hdist : |Polynomial.aeval x P - Polynomial.aeval x₀ P| < |Polynomial.aeval x₀ P| := by
      simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using hx)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg hneg] at hdist
      have hxneg : Polynomial.aeval x P < 0 := by linarith [(abs_lt.mp hdist).2]
      exact ⟨by simp [ne_of_lt hxneg, ne_of_lt hneg], by simp [hxneg, hneg]⟩
    · rw [abs_of_pos hpos] at hdist
      have hxpos : 0 < Polynomial.aeval x P := by linarith [(abs_lt.mp hdist).1]
      exact ⟨by simp [ne_of_gt hxpos, ne_of_gt hpos],
        by simp [not_lt_of_gt hxpos, not_lt_of_gt hpos]⟩

private lemma floorLog2Abs_ratPoly_const_near_transcendental (P : Polynomial ℚ) {x₀ : ℝ}
    (htr : Transcendental ℚ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - x₀| < δ →
      Int.log 2 |Polynomial.aeval x P| = Int.log 2 |Polynomial.aeval x₀ P| := by
  by_cases hdeg : P.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hdeg
    obtain ⟨q, rfl⟩ := hdeg
    exact ⟨1, one_pos, fun _ _ ↦ by simp⟩
  · have hPne : P ≠ 0 := fun h0 ↦ hdeg (by simp [h0])
    have hne : Polynomial.aeval x₀ P ≠ 0 := fun h0 ↦ htr ⟨P, hPne, h0⟩
    have habs_pos : 0 < |Polynomial.aeval x₀ P| := abs_pos.mpr hne
    let m : ℤ := Int.log 2 |Polynomial.aeval x₀ P|
    have hm_le : (2 : ℝ) ^ m ≤ |Polynomial.aeval x₀ P| :=
      Int.zpow_log_le_self (by norm_num : (1 : ℕ) < 2) habs_pos
    have hm_lt : |Polynomial.aeval x₀ P| < (2 : ℝ) ^ (m + 1) :=
      Int.lt_zpow_succ_log_self (by norm_num : (1 : ℕ) < 2) |Polynomial.aeval x₀ P|
    have hm_strict : (2 : ℝ) ^ m < |Polynomial.aeval x₀ P| := by
      refine lt_of_le_of_ne hm_le fun heq ↦ ?_
      have hne_sub : P - Polynomial.C ((2 : ℚ) ^ m) ≠ 0 := by
        intro h0
        have hPe : P = Polynomial.C ((2 : ℚ) ^ m) := sub_eq_zero.mp h0
        exact hdeg (by rw [hPe, Polynomial.natDegree_C])
      have hne_add : P + Polynomial.C ((2 : ℚ) ^ m) ≠ 0 := by
        intro h0
        have hPe : P = Polynomial.C (-((2 : ℚ) ^ m)) := by
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0
        exact hdeg (by rw [hPe, Polynomial.natDegree_C])
      rcases eq_or_eq_neg_of_abs_eq heq.symm with hpos | hneg
      · refine htr ⟨P - Polynomial.C ((2 : ℚ) ^ m), hne_sub, ?_⟩
        simp [hpos]
      · refine htr ⟨P + Polynomial.C ((2 : ℚ) ^ m), hne_add, ?_⟩
        simp [hneg]
    have hcont : Continuous (fun x : ℝ ↦ |Polynomial.aeval x P|) := by
      have hcont0 : Continuous (fun x : ℝ ↦ Polynomial.aeval x P) := by
        have heq : (fun x : ℝ ↦ Polynomial.aeval x P) =
            (fun x : ℝ ↦ (P.map (algebraMap ℚ ℝ)).eval x) := by
          funext x; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rw [heq]; exact (P.map (algebraMap ℚ ℝ)).continuous
      exact hcont0.abs
    let ε := min (|Polynomial.aeval x₀ P| - (2 : ℝ) ^ m)
      ((2 : ℝ) ^ (m + 1) - |Polynomial.aeval x₀ P|)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hdist : |(|Polynomial.aeval x P|) - (|Polynomial.aeval x₀ P|)| < ε := by
      simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using hx)
    have hlo : (2 : ℝ) ^ m < |Polynomial.aeval x P| := by
      have := (abs_lt.mp hdist).1
      linarith [min_le_left (|Polynomial.aeval x₀ P| - (2 : ℝ) ^ m)
        ((2 : ℝ) ^ (m + 1) - |Polynomial.aeval x₀ P|)]
    have hhi : |Polynomial.aeval x P| < (2 : ℝ) ^ (m + 1) := by
      have := (abs_lt.mp hdist).2
      linarith [min_le_right (|Polynomial.aeval x₀ P| - (2 : ℝ) ^ m)
        ((2 : ℝ) ^ (m + 1) - |Polynomial.aeval x₀ P|)]
    have hpos_x : 0 < |Polynomial.aeval x P| := lt_trans (zpow_pos (by norm_num) m) hlo
    have hlog_eq : Int.log 2 |Polynomial.aeval x P| = m := by
      have hm'_le : (2 : ℝ) ^ (Int.log 2 |Polynomial.aeval x P|) ≤ |Polynomial.aeval x P| :=
        Int.zpow_log_le_self (by norm_num : (1 : ℕ) < 2) hpos_x
      have hm'_lt : |Polynomial.aeval x P| < (2 : ℝ) ^ (Int.log 2 |Polynomial.aeval x P| + 1) :=
        Int.lt_zpow_succ_log_self (by norm_num : (1 : ℕ) < 2) |Polynomial.aeval x P|
      have h1 : m < Int.log 2 |Polynomial.aeval x P| + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_trans hlo hm'_lt)
      have h2 : Int.log 2 |Polynomial.aeval x P| < m + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hm'_le hhi)
      omega
    exact hlog_eq

mutual
theorem specIntTerm_const_near_transcendental (s : SpecIntTerm) (ρ : SpecEnv) (k : ℕ)
    (hrat : ∀ j ≠ k, ∃ q : ℚ, ρ.realVar j = (q : ℝ))
    {x₀ : ℝ} (htr : Transcendental ℚ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - x₀| < δ →
      s.eval (ρ.setReal k x) = s.eval (ρ.setReal k x₀) := by
  match s with
  | .zero | .one | .var _ => exact ⟨1, one_pos, fun _ _ ↦ rfl⟩
  | .add a b =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := specIntTerm_const_near_transcendental a ρ k hrat htr
    obtain ⟨δ₂, hδ₂, h₂⟩ := specIntTerm_const_near_transcendental b ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ by
      simp [h₁ x (lt_of_lt_of_le hx (min_le_left _ _)),
        h₂ x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | .sub a b =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := specIntTerm_const_near_transcendental a ρ k hrat htr
    obtain ⟨δ₂, hδ₂, h₂⟩ := specIntTerm_const_near_transcendental b ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ by
      simp [h₁ x (lt_of_lt_of_le hx (min_le_left _ _)),
        h₂ x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | .neg a =>
    obtain ⟨δ, hδ, h⟩ := specIntTerm_const_near_transcendental a ρ k hrat htr
    exact ⟨δ, hδ, fun x hx ↦ by simp [h x hx]⟩
  | .floorLog2Abs r =>
    obtain ⟨δ₁, hδ₁, P, hP⟩ := specRealTerm_poly_near_transcendental r ρ k hrat htr
    obtain ⟨δ₂, hδ₂, hfl⟩ := floorLog2Abs_ratPoly_const_near_transcendental P htr
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
    have h0 : |x₀ - x₀| < δ₁ := by simpa using hδ₁
    simp only [SpecIntTerm.eval_floorLog2Abs, hP x (lt_of_lt_of_le hx (min_le_left _ _)),
      hP x₀ h0]
    exact hfl x (lt_of_lt_of_le hx (min_le_right _ _))

theorem specRealTerm_poly_near_transcendental (t : SpecRealTerm) (ρ : SpecEnv) (k : ℕ)
    (hrat : ∀ j ≠ k, ∃ q : ℚ, ρ.realVar j = (q : ℝ))
    {x₀ : ℝ} (htr : Transcendental ℚ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ P : Polynomial ℚ, ∀ x : ℝ, |x - x₀| < δ →
      t.eval (ρ.setReal k x) = Polynomial.aeval x P := by
  match t with
  | .zero => exact ⟨1, one_pos, 0, fun _ _ ↦ by simp⟩
  | .one => exact ⟨1, one_pos, 1, fun _ _ ↦ by simp⟩
  | .var j =>
    by_cases hjk : j = k
    · subst hjk; exact ⟨1, one_pos, Polynomial.X, fun _ _ ↦ by simp [SpecEnv.setReal_realVar]⟩
    · obtain ⟨q, hq⟩ := hrat j hjk
      exact ⟨1, one_pos, Polynomial.C q, fun _ _ ↦ by
        simp [SpecEnv.setReal_realVar, Function.update_of_ne hjk, hq]⟩
  | .iota s =>
    obtain ⟨δ, hδ, hs⟩ := specIntTerm_const_near_transcendental s ρ k hrat htr
    refine ⟨δ, hδ, Polynomial.C ((2 : ℚ) ^ (s.eval (ρ.setReal k x₀))), fun x hx ↦ ?_⟩
    simp [hs x hx, iota_def]
  | .add a b =>
    obtain ⟨δ₁, hδ₁, Pa, hPa⟩ := specRealTerm_poly_near_transcendental a ρ k hrat htr
    obtain ⟨δ₂, hδ₂, Pb, hPb⟩ := specRealTerm_poly_near_transcendental b ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Pa + Pb, fun x hx ↦ by
      simp [hPa x (lt_of_lt_of_le hx (min_le_left _ _)),
        hPb x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | .sub a b =>
    obtain ⟨δ₁, hδ₁, Pa, hPa⟩ := specRealTerm_poly_near_transcendental a ρ k hrat htr
    obtain ⟨δ₂, hδ₂, Pb, hPb⟩ := specRealTerm_poly_near_transcendental b ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Pa - Pb, fun x hx ↦ by
      simp [hPa x (lt_of_lt_of_le hx (min_le_left _ _)),
        hPb x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | .mul a b =>
    obtain ⟨δ₁, hδ₁, Pa, hPa⟩ := specRealTerm_poly_near_transcendental a ρ k hrat htr
    obtain ⟨δ₂, hδ₂, Pb, hPb⟩ := specRealTerm_poly_near_transcendental b ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Pa * Pb, fun x hx ↦ by
      simp [hPa x (lt_of_lt_of_le hx (min_le_left _ _)),
        hPb x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | .neg a =>
    obtain ⟨δ, hδ, Pa, hPa⟩ := specRealTerm_poly_near_transcendental a ρ k hrat htr
    exact ⟨δ, hδ, -Pa, fun x hx ↦ by simp [hPa x hx]⟩
end

private lemma specFormula0_qf_locally_const_at_transcendental {θ : SpecFormula ExtSig.empty}
    (hθ : θ.IsQF) (ρ : SpecEnv) (k : ℕ)
    (hrat : ∀ j ≠ k, ∃ q : ℚ, ρ.realVar j = (q : ℝ))
    {x₀ : ℝ} (htr : Transcendental ℚ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - x₀| < δ →
      (θ.eval ExtInterp.empty (ρ.setReal k x) ↔ θ.eval ExtInterp.empty (ρ.setReal k x₀)) := by
  induction hθ with
  | kleeneEq t₁ t₂ =>
    refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    have h1 : t₁.eval (ρ.setReal k x) = t₁.eval (ρ.setReal k x₀) :=
      SpecKleeneTerm.eval_congr_of_freeVars fun _ _ ↦ rfl
    have h2 : t₂.eval (ρ.setReal k x) = t₂.eval (ρ.setReal k x₀) :=
      SpecKleeneTerm.eval_congr_of_freeVars fun _ _ ↦ rfl
    simp [h1, h2]
  | intEq t₁ t₂ =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := specIntTerm_const_near_transcendental t₁ ρ k hrat htr
    obtain ⟨δ₂, hδ₂, h₂⟩ := specIntTerm_const_near_transcendental t₂ ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ by
      simp [h₁ x (lt_of_lt_of_le hx (min_le_left _ _)),
        h₂ x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | intLe t₁ t₂ =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := specIntTerm_const_near_transcendental t₁ ρ k hrat htr
    obtain ⟨δ₂, hδ₂, h₂⟩ := specIntTerm_const_near_transcendental t₂ ρ k hrat htr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ by
      simp [h₁ x (lt_of_lt_of_le hx (min_le_left _ _)),
        h₂ x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  | divMult _ t =>
    obtain ⟨δ, hδ, h⟩ := specIntTerm_const_near_transcendental t ρ k hrat htr
    exact ⟨δ, hδ, fun x hx ↦ by simp [h x hx]⟩
  | realEq t₁ t₂ =>
    obtain ⟨δ₁, hδ₁, P₁, hP₁⟩ := specRealTerm_poly_near_transcendental t₁ ρ k hrat htr
    obtain ⟨δ₂, hδ₂, P₂, hP₂⟩ := specRealTerm_poly_near_transcendental t₂ ρ k hrat htr
    obtain ⟨δ₃, hδ₃, hsign⟩ := ratPoly_const_sign_near_transcendental (P₁ - P₂) htr
    refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun x hx ↦ ?_⟩
    have hx₁ : |x - x₀| < δ₁ := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have hx₂ : |x - x₀| < δ₂ := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    have hx₃ : |x - x₀| < δ₃ := lt_of_lt_of_le hx (min_le_right _ _)
    have h0₁ : |x₀ - x₀| < δ₁ := by simpa using hδ₁
    have h0₂ : |x₀ - x₀| < δ₂ := by simpa using hδ₂
    simp only [SpecFormula.eval_realEq]
    rw [hP₁ x hx₁, hP₂ x hx₂, hP₁ x₀ h0₁, hP₂ x₀ h0₂, ← sub_eq_zero,
      ← sub_eq_zero (a := Polynomial.aeval x₀ P₁), ← map_sub, ← map_sub]
    exact (hsign x hx₃).1
  | realLt t₁ t₂ =>
    obtain ⟨δ₁, hδ₁, P₁, hP₁⟩ := specRealTerm_poly_near_transcendental t₁ ρ k hrat htr
    obtain ⟨δ₂, hδ₂, P₂, hP₂⟩ := specRealTerm_poly_near_transcendental t₂ ρ k hrat htr
    obtain ⟨δ₃, hδ₃, hsign⟩ := ratPoly_const_sign_near_transcendental (P₁ - P₂) htr
    refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun x hx ↦ ?_⟩
    have hx₁ : |x - x₀| < δ₁ := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have hx₂ : |x - x₀| < δ₂ := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    have hx₃ : |x - x₀| < δ₃ := lt_of_lt_of_le hx (min_le_right _ _)
    have h0₁ : |x₀ - x₀| < δ₁ := by simpa using hδ₁
    have h0₂ : |x₀ - x₀| < δ₂ := by simpa using hδ₂
    simp only [SpecFormula.eval_realLt]
    rw [hP₁ x hx₁, hP₂ x hx₂, hP₁ x₀ h0₁, hP₂ x₀ h0₂, ← sub_neg,
      ← sub_neg (a := Polynomial.aeval x₀ P₁), ← map_sub, ← map_sub]
    exact (hsign x hx₃).2
  | graphF f => exact Fin.elim0 f
  | graphG g => exact Fin.elim0 g
  | not _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    exact ⟨δ, hδ, fun x hx ↦ not_congr (h x hx)⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦
      and_congr (h₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
        (h₂ x (lt_of_lt_of_le hx (min_le_right _ _)))⟩

private lemma existsIntBlock_unpack {ψ : SpecFormula ExtSig.empty}
    (hψ : ψ.IsExistsIntBlock) (ρ : SpecEnv) (k : ℕ) (x₀ : ℝ)
    (heval : ψ.eval ExtInterp.empty (ρ.setReal k x₀)) :
    ∃ (θ : SpecFormula ExtSig.empty) (ρ₁ : SpecEnv),
      θ.IsQF ∧ ρ₁.realVar = ρ.realVar ∧
      θ.eval ExtInterp.empty (ρ₁.setReal k x₀) ∧
      ∀ x : ℝ, θ.eval ExtInterp.empty (ρ₁.setReal k x) →
        ψ.eval ExtInterp.empty (ρ.setReal k x) := by
  induction hψ generalizing ρ with
  | of_isQF hqf =>
    exact ⟨_, ρ, hqf, rfl, heval, fun _ h ↦ h⟩
  | existsInt j body ih =>
    obtain ⟨z, hz⟩ := heval
    have hcomm : ∀ x : ℝ, (ρ.setReal k x).setInt j z = (ρ.setInt j z).setReal k x := by
      intro x; cases ρ; rfl
    rw [hcomm x₀] at hz
    obtain ⟨θ, ρ₁, hqf, hrv, hx₀, himp⟩ := ih (ρ.setInt j z) hz
    exact ⟨θ, ρ₁, hqf, hrv, hx₀, fun x hx ↦ ⟨z, by rw [hcomm x]; exact himp x hx⟩⟩

/-- No transcendental real number `x₀` is definable in `S_0` (with rational background parameters),
as a direct consequence of **Theorem 6.2(b)** (`specFormula0_model_complete_exists`). -/
theorem not_definable_transcendental_in_S0 {x₀ : ℝ} (htr : Transcendental ℚ x₀)
    (ρ : SpecEnv) (k : ℕ) (hrat : ∀ j ≠ k, ∃ q : ℚ, ρ.realVar j = (q : ℝ)) :
    ¬ ∃ φ : SpecFormula ExtSig.empty,
      ∀ x : ℝ, φ.eval ExtInterp.empty (ρ.setReal k x) ↔ x = x₀ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨ψ, hψ_blk, hψ_eq⟩ := specFormula0_model_complete_exists φ
  have hx₀ : ψ.eval ExtInterp.empty (ρ.setReal k x₀) := (hψ_eq _).mp ((hφ x₀).mpr rfl)
  obtain ⟨θ, ρ₁, hqf, hrv, hθ₀, himp⟩ := existsIntBlock_unpack hψ_blk ρ k x₀ hx₀
  have hrat₁ : ∀ j ≠ k, ∃ q : ℚ, ρ₁.realVar j = (q : ℝ) := fun j hj ↦ by rw [hrv]; exact hrat j hj
  obtain ⟨δ, hδ, hloc⟩ := specFormula0_qf_locally_const_at_transcendental hqf ρ₁ k hrat₁ htr
  have hnear : |(x₀ + δ / 2) - x₀| < δ := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hθ' : θ.eval ExtInterp.empty (ρ₁.setReal k (x₀ + δ / 2)) := (hloc _ hnear).mpr hθ₀
  have hφ' : φ.eval ExtInterp.empty (ρ.setReal k (x₀ + δ / 2)) := (hψ_eq _).mpr (himp _ hθ')
  have heq : x₀ + δ / 2 = x₀ := (hφ _).mp hφ'
  linarith

/-- **Example 6.6** (`exa:Exp3`, `lmcs_final.tex` lines 2650–2662): Euler's constant `Real.exp 1`
is not definable in `S_0`. -/
theorem not_definable_exp_one_in_S0 :
    ¬ ∃ φ : SpecFormula ExtSig.empty,
      ∀ x : ℝ, φ.eval ExtInterp.empty (zeroSpecEnv.setReal 0 x) ↔ x = Real.exp 1 :=
  not_definable_transcendental_in_S0 _root_.Real.transcendental_rat_exp_one zeroSpecEnv 0
    fun _ _ ↦ ⟨0, by simp [zeroSpecEnv_realVar]⟩

/-- **Example 6.6** (`exa:Exp3`, `lmcs_final.tex` lines 2650–2662): the graph of
`Real.exp : [0, 1] → ℝ` is not definable by any formula in the specification language `L_0` of
`S_0`. -/
theorem exp_not_definable_in_S0 :
    ¬ ∃ φ : SpecFormula ExtSig.empty,
      ∀ x y : ℝ, φ.eval ExtInterp.empty ((zeroSpecEnv.setReal 0 x).setReal 1 y) ↔
        0 ≤ x ∧ x ≤ 1 ∧ y = Real.exp x := by
  rintro ⟨φ, hφ⟩
  refine not_definable_transcendental_in_S0 _root_.Real.transcendental_rat_exp_one
    (zeroSpecEnv.setReal 0 1) 1 (fun j hj ↦ ?_) ⟨φ, fun y ↦ ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0; exact ⟨1, by simp [SpecEnv.setReal_realVar]⟩
    · exact ⟨0, by simp [SpecEnv.setReal_realVar, Function.update_of_ne hj0, zeroSpecEnv_realVar]⟩
  · simpa [zero_le_one] using hφ 1 y

end Example66

end Papers.arxiv_1608_05787
