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

public import Papers.arxiv_1608_05787.ModelCompleteness
public import Papers.arxiv_1608_05787.DiophantineHalting
public import PaperLib.NumberTheory.Diophantine.QFArith

import PaperLib.NumberTheory.Diophantine.DPRM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undecidable First-Order Expansions of `S_0` (`Theorem 6.2(c)`, Bullets 1–2)

Formalizes **Theorem 6.2(c)** (`lmcs_final.tex` lines 2475–2492) and **Example 6.6**
(`lmcs_final.tex` lines 2635–2662):

1. **Undecidable expansions of `S_0` (`Theorem 6.2(c)`)**: each of the four expansions of the
   base three-sorted specification structure `S_0` destroys decidability of its first-order theory
   (proven via explicit primitive-recursive many-one reductions from Hilbert's Tenth Problem
   `QFArithTerm.not_computablePred_exists_eval_eq`, plus re-exports of first-order theory
   undecidability from `PaperLib.ModelTheory.OMinimality.PowersOfTwo`):
   - expanding with integer multiplication (`SpecIntMulFormula`,
     `not_computablePred_specIntMul_sentence_truth`),
   - expanding with the unary predicate `ℤ ⊆ ℝ` (`SpecIntPredFormula`,
     `not_computablePred_specIntPred_sentence_truth`, `realInt_completeTheory_isUndecidable`) or
     with the coercion `ℤ ↪ ℝ` (`SpecIntCastFormula`,
     `not_computablePred_specIntCast_sentence_truth`),
   - replacing `iota : ℤ → ℝ` (`z ↦ 2^z`) by the unary precision embedding `j(n) = 1/n` for `n ≥ 1`
     (`SpecUnaryRecipFormula`, `not_computablePred_specUnaryRecip_sentence_truth`,
     `realPosNatRecip_completeTheory_isUndecidable`),
   - expanding simultaneously with `(exp, sin, π, ln 2)` (`SpecTranscFormula`,
     `not_computablePred_specTransc_sentence_truth`).
2. **Exponential characterization and non-definability (`Example 6.6`)**:
   - `exp_bracket_unit`, `exp_one_eq_tsum`, `tendsto_one_add_inv_pow_exp_one`, and
     `exp_unique_on_unit` (uniqueness of `Real.exp` on `[0, 1]` from the functional equation,
     Lipschitz-3 bound, and `g 1 = Real.exp 1`);
   - `not_definable_transcendental_in_S0`, `not_definable_exp_one_in_S0`, and
     `exp_not_definable_in_S0`: combining **Theorem 6.2(b)** (`specFormula0_model_complete_exists`)
     with transcendence of `e = Real.exp 1` over `ℚ` (`Real.transcendental_rat_exp_one`), neither
     `{Real.exp 1}` nor the graph `{(x, Real.exp x) | x ∈ [0, 1]}` is definable in `S_0`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing

/-! ### 1. Generic First-Order Expansion of `L_0` and Unified Real-`ℕ` Reduction -/

section ExpansionFramework

/-- Generic first-order expansion of `L_0` (`SpecFormula ExtSig.empty`) by an extra family of
atomic formulas `Atom`, closed under all propositional connectives and sorted quantifiers. -/
inductive ExpandedFormula (Atom : Type) : Type
  | base : SpecFormula ExtSig.empty → ExpandedFormula Atom
  | extra : Atom → ExpandedFormula Atom
  | not : ExpandedFormula Atom → ExpandedFormula Atom
  | and : ExpandedFormula Atom → ExpandedFormula Atom → ExpandedFormula Atom
  | existsKleene : ℕ → ExpandedFormula Atom → ExpandedFormula Atom
  | existsInt : ℕ → ExpandedFormula Atom → ExpandedFormula Atom
  | existsReal : ℕ → ExpandedFormula Atom → ExpandedFormula Atom

/-- Semantic evaluation of `ExpandedFormula Atom` over `S_0` given an atom evaluator. -/
noncomputable def ExpandedFormula.eval {Atom : Type} (evalAtom : SpecEnv → Atom → Prop) :
    SpecEnv → ExpandedFormula Atom → Prop
  | ρ, .base φ => φ.eval ExtInterp.empty ρ
  | ρ, .extra a => evalAtom ρ a
  | ρ, .not φ => ¬ φ.eval evalAtom ρ
  | ρ, .and φ ψ => φ.eval evalAtom ρ ∧ ψ.eval evalAtom ρ
  | ρ, .existsKleene k φ => ∃ b : Kleene, φ.eval evalAtom (ρ.setKleene k b)
  | ρ, .existsInt k φ => ∃ z : ℤ, φ.eval evalAtom (ρ.setInt k z)
  | ρ, .existsReal k φ => ∃ r : ℝ, φ.eval evalAtom (ρ.setReal k r)

/-- Free `(int, real, kleene)` variables of an `ExpandedFormula Atom`. -/
def ExpandedFormula.freeVars {Atom : Type} (fvAtom : Atom → List ℕ × List ℕ × List ℕ) :
    ExpandedFormula Atom → List ℕ × List ℕ × List ℕ
  | .base φ => φ.freeVars
  | .extra a => fvAtom a
  | .not φ => φ.freeVars fvAtom
  | .and φ ψ =>
      let f₁ := φ.freeVars fvAtom
      let f₂ := ψ.freeVars fvAtom
      (f₁.1 ++ f₂.1, f₁.2.1 ++ f₂.2.1, f₁.2.2 ++ f₂.2.2)
  | .existsKleene k φ =>
      let f := φ.freeVars fvAtom
      (f.1, f.2.1, f.2.2.filter (· ≠ k))
  | .existsInt k φ =>
      let f := φ.freeVars fvAtom
      (f.1.filter (· ≠ k), f.2.1, f.2.2)
  | .existsReal k φ =>
      let f := φ.freeVars fvAtom
      (f.1, f.2.1.filter (· ≠ k), f.2.2)

/-- Closedness predicate for `ExpandedFormula Atom`. -/
def ExpandedFormula.IsClosed {Atom : Type} (fvAtom : Atom → List ℕ × List ℕ × List ℕ)
    (φ : ExpandedFormula Atom) : Prop :=
  let fv := φ.freeVars fvAtom
  fv.1 = [] ∧ fv.2.1 = [] ∧ fv.2.2 = []

/-- Explicit bijection `ExpandedFormula Atom → ℕ` for any denumerable `Atom`. -/
def encodeExpandedFormula {Atom : Type} [Denumerable Atom] : ExpandedFormula Atom → ℕ
  | .base φ => 7 * Encodable.encode φ
  | .extra a => 7 * Encodable.encode a + 1
  | .not φ => 7 * encodeExpandedFormula φ + 2
  | .and φ ψ => 7 * Nat.pair (encodeExpandedFormula φ) (encodeExpandedFormula ψ) + 3
  | .existsKleene k φ => 7 * Nat.pair k (encodeExpandedFormula φ) + 4
  | .existsInt k φ => 7 * Nat.pair k (encodeExpandedFormula φ) + 5
  | .existsReal k φ => 7 * Nat.pair k (encodeExpandedFormula φ) + 6

/-- Inverse decoder `ℕ → ExpandedFormula Atom`. -/
def ofNatExpandedFormula {Atom : Type} [Denumerable Atom] (n : ℕ) : ExpandedFormula Atom :=
  let p := n / 7
  have hp : p < n ∨ n < 7 := by omega
  match n % 7 with
  | 0 => .base (Denumerable.ofNat (SpecFormula ExtSig.empty) p)
  | 1 => .extra (Denumerable.ofNat Atom p)
  | 2 =>
      if h : p < n then .not (ofNatExpandedFormula p)
      else .base .falsum
  | 3 =>
      if h : p < n then
        have h1 : p.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p) h
        have h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
        .and (ofNatExpandedFormula p.unpair.1) (ofNatExpandedFormula p.unpair.2)
      else .base .falsum
  | 4 =>
      if h : p < n then
        have h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
        .existsKleene p.unpair.1 (ofNatExpandedFormula p.unpair.2)
      else .base .falsum
  | 5 =>
      if h : p < n then
        have h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
        .existsInt p.unpair.1 (ofNatExpandedFormula p.unpair.2)
      else .base .falsum
  | _ =>
      if h : p < n then
        have h2 : p.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p) h
        .existsReal p.unpair.1 (ofNatExpandedFormula p.unpair.2)
      else .base .falsum
termination_by n

theorem ofNatExpandedFormula_encode {Atom : Type} [Denumerable Atom]
    (φ : ExpandedFormula Atom) :
    ofNatExpandedFormula (encodeExpandedFormula φ) = φ := by
  induction φ with
  | base ψ =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    have hm : (7 * Encodable.encode ψ) % 7 = 0 := by omega
    have hd : (7 * Encodable.encode ψ) / 7 = Encodable.encode ψ := by omega
    simp [hm, hd]
  | extra a =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    have hm : (7 * Encodable.encode a + 1) % 7 = 1 := by omega
    have hd : (7 * Encodable.encode a + 1) / 7 = Encodable.encode a := by omega
    simp [hm, hd]
  | not ψ ih =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    have hm : (7 * encodeExpandedFormula ψ + 2) % 7 = 2 := by omega
    have hd : (7 * encodeExpandedFormula ψ + 2) / 7 = encodeExpandedFormula ψ := by omega
    have hlt : encodeExpandedFormula ψ < 7 * encodeExpandedFormula ψ + 2 := by omega
    simp [hm, hd, hlt, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    set p := Nat.pair (encodeExpandedFormula ψ₁) (encodeExpandedFormula ψ₂)
    have hm : (7 * p + 3) % 7 = 3 := by omega
    have hd : (7 * p + 3) / 7 = p := by omega
    have hlt : p < 7 * p + 3 := by omega
    simp [hm, hd, hlt, p, ih₁, ih₂]
  | existsKleene k ψ ih =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    set p := Nat.pair k (encodeExpandedFormula ψ)
    have hm : (7 * p + 4) % 7 = 4 := by omega
    have hd : (7 * p + 4) / 7 = p := by omega
    have hlt : p < 7 * p + 4 := by omega
    simp [hm, hd, hlt, p, ih]
  | existsInt k ψ ih =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    set p := Nat.pair k (encodeExpandedFormula ψ)
    have hm : (7 * p + 5) % 7 = 5 := by omega
    have hd : (7 * p + 5) / 7 = p := by omega
    have hlt : p < 7 * p + 5 := by omega
    simp [hm, hd, hlt, p, ih]
  | existsReal k ψ ih =>
    rw [encodeExpandedFormula, ofNatExpandedFormula]
    set p := Nat.pair k (encodeExpandedFormula ψ)
    have hm : (7 * p + 6) % 7 = 6 := by omega
    have hd : (7 * p + 6) / 7 = p := by omega
    have hlt : p < 7 * p + 6 := by omega
    simp [hm, hd, hlt, p, ih]

theorem encodeExpandedFormula_ofNat {Atom : Type} [Denumerable Atom] (n : ℕ) :
    encodeExpandedFormula (ofNatExpandedFormula (Atom := Atom) n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ofNatExpandedFormula]
    have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
        n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases hr with h | h | h | h | h | h | h
    · simp only [h, encodeExpandedFormula, Denumerable.encode_ofNat]; omega
    · simp only [h, encodeExpandedFormula, Denumerable.encode_ofNat]; omega
    · have hlt : n / 7 < n := by omega
      simp only [h, hlt, ↓reduceDIte, encodeExpandedFormula, ih (n / 7) hlt]; omega
    · have hlt : n / 7 < n := by omega
      have h1 : (n / 7).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have h2 : (n / 7).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeExpandedFormula, ih _ h1, ih _ h2, Nat.pair_unpair]
      omega
    · have hlt : n / 7 < n := by omega
      have h2 : (n / 7).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeExpandedFormula, ih _ h2, Nat.pair_unpair]; omega
    · have hlt : n / 7 < n := by omega
      have h2 : (n / 7).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeExpandedFormula, ih _ h2, Nat.pair_unpair]; omega
    · have hlt : n / 7 < n := by omega
      have h2 : (n / 7).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      simp only [h, hlt, ↓reduceDIte, encodeExpandedFormula, ih _ h2, Nat.pair_unpair]; omega

instance instDenumerableExpandedFormula {Atom : Type} [Denumerable Atom] :
    Denumerable (ExpandedFormula Atom) where
  encode := encodeExpandedFormula
  decode n := some (ofNatExpandedFormula n)
  encodek φ := by simp [ofNatExpandedFormula_encode]
  decode_inv n := ⟨ofNatExpandedFormula n, rfl, encodeExpandedFormula_ofNat n⟩

instance instPrimcodableExpandedFormula {Atom : Type} [Denumerable Atom] :
    Primcodable (ExpandedFormula Atom) :=
  Primcodable.ofEquiv ℕ (Denumerable.eqv (ExpandedFormula Atom))

theorem primrec_expanded_base {Atom : Type} [Denumerable Atom] :
    Primrec (ExpandedFormula.base (Atom := Atom)) := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun φ : SpecFormula ExtSig.empty ↦ 7 * Encodable.encode φ
  exact Primrec.nat_mul.comp (Primrec.const 7) Primrec.encode

theorem primrec_expanded_extra {Atom : Type} [Denumerable Atom]
    {α : Type*} [Primcodable α] {f : α → Atom}
    (hf : Primrec fun a ↦ Encodable.encode (f a)) :
    Primrec fun a ↦ ExpandedFormula.extra (f a) := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun a ↦ 7 * Encodable.encode (f a) + 1
  exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 7) hf)

theorem primrec₂_expanded_and {Atom : Type} [Denumerable Atom] :
    Primrec₂ (ExpandedFormula.and (Atom := Atom)) := by
  refine Primrec₂.of_eq (Primrec.encode_iff.mp ?_) fun _ _ ↦ rfl
  change Primrec fun p : ExpandedFormula Atom × ExpandedFormula Atom ↦
    7 * Encodable.encode p + 3
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.encode)
    (Primrec.const 3)

theorem primrec₂_expanded_existsInt {Atom : Type} [Denumerable Atom] :
    Primrec₂ (ExpandedFormula.existsInt (Atom := Atom)) := by
  refine Primrec₂.of_eq (Primrec.encode_iff.mp ?_) fun _ _ ↦ rfl
  change Primrec fun p : ℕ × ExpandedFormula Atom ↦ 7 * Encodable.encode p + 5
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.encode)
    (Primrec.const 5)

theorem primrec₂_expanded_existsReal {Atom : Type} [Denumerable Atom] :
    Primrec₂ (ExpandedFormula.existsReal (Atom := Atom)) := by
  refine Primrec₂.of_eq (Primrec.encode_iff.mp ?_) fun _ _ ↦ rfl
  change Primrec fun p : ℕ × ExpandedFormula Atom ↦ 7 * Encodable.encode p + 6
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.encode)
    (Primrec.const 6)

theorem primrec_specRealTerm_var : Primrec SpecRealTerm.var := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun k : ℕ ↦ 6 * k + 2
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.id) (Primrec.const 2)

private lemma primrec₂_specRealTerm_add : Primrec₂ SpecRealTerm.add := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun p : SpecRealTerm × SpecRealTerm ↦ 6 * Encodable.encode p + 3
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.encode)
    (Primrec.const 3)

private lemma primrec₂_specRealTerm_mul : Primrec₂ SpecRealTerm.mul := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun p : SpecRealTerm × SpecRealTerm ↦ 6 * Encodable.encode p + 5
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.encode)
    (Primrec.const 5)

private lemma primrec₂_specFormula0_realEq :
    Primrec₂ (SpecFormula.realEq (sig := ExtSig.empty)) := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun p : SpecRealTerm × SpecRealTerm ↦ 11 * Encodable.encode p + 4
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
    (Primrec.const 4)

private lemma primrec₂_specFormula0_realLt :
    Primrec₂ (SpecFormula.realLt (sig := ExtSig.empty)) := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun p : SpecRealTerm × SpecRealTerm ↦ 11 * Encodable.encode p + 5
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
    (Primrec.const 5)

private lemma primrec_specFormula0_not : Primrec (SpecFormula.not (sig := ExtSig.empty)) := by
  refine Primrec.encode_iff.mp ?_
  change Primrec fun φ : SpecFormula ExtSig.empty ↦ 11 * Encodable.encode φ + 6
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
    (Primrec.const 6)

theorem primrec₂_specFormula0_realLe : Primrec₂ (SpecFormula.realLe (sig := ExtSig.empty)) :=
  (primrec_specFormula0_not.comp (primrec₂_specFormula0_realLt.comp Primrec.snd Primrec.fst)).to₂

/-- Translates a `QFArithTerm` over `ℕ` into a `SpecRealTerm`. -/
def qfToSpecReal : QFArithTerm → SpecRealTerm
  | .var k => .var k
  | .zero => .zero
  | .one => .one
  | .add a b => .add (qfToSpecReal a) (qfToSpecReal b)
  | .mul a b => .mul (qfToSpecReal a) (qfToSpecReal b)

private lemma primrec_qfToSpecReal : Primrec qfToSpecReal := by
  have h := QFArithTerm.primrec_recOn (α := QFArithTerm) (σ := SpecRealTerm)
    Primrec.id
    (primrec_specRealTerm_var.comp Primrec.snd).to₂
    (Primrec.const SpecRealTerm.zero)
    (Primrec.const SpecRealTerm.one)
    (primrec₂_specRealTerm_add.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    (primrec₂_specRealTerm_mul.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun t ↦ ?_
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp only [qfToSpecReal, id_eq, ← ih₁, ← ih₂]
  | mul _ _ ih₁ ih₂ => simp only [qfToSpecReal, id_eq, ← ih₁, ← ih₂]

private lemma eval_qfToSpecReal (t : QFArithTerm) {n : ℕ} (hb : t.BoundedVars n)
    (ρ : SpecEnv) (f : ℕ → ℕ) (hρ : ∀ k < n, ρ.realVar k = (f k : ℝ)) :
    (qfToSpecReal t).eval ρ = (t.eval f : ℝ) := by
  induction t with
  | var k => exact hρ k hb
  | zero => simp [qfToSpecReal]
  | one => simp [qfToSpecReal]
  | add _ _ ih₁ ih₂ =>
    simp [qfToSpecReal, ih₁ hb.1, ih₂ hb.2]
  | mul _ _ ih₁ ih₂ =>
    simp [qfToSpecReal, ih₁ hb.1, ih₂ hb.2]

private lemma freeVars_qfToSpecReal (t : QFArithTerm) :
    (qfToSpecReal t).freeVars.1 = [] ∧
      ∀ k ∈ (qfToSpecReal t).freeVars.2, k < t.varBound := by
  induction t with
  | var k =>
    refine ⟨rfl, fun j hj ↦ ?_⟩
    simp only [qfToSpecReal, SpecRealTerm.freeVars_var, List.mem_singleton] at hj
    subst hj; simp
  | zero | one => simp [qfToSpecReal, SpecRealTerm.freeVars_zero,
    SpecRealTerm.freeVars_one]
  | add a b ih₁ ih₂ =>
    simp only [qfToSpecReal, SpecRealTerm.freeVars_add, List.append_eq_nil_iff, List.mem_append,
      QFArithTerm.varBound_add]
    exact ⟨⟨ih₁.1, ih₂.1⟩, fun k hk ↦ by
      rcases hk with h | h
      · exact lt_of_lt_of_le (ih₁.2 k h) (le_max_left _ _)
      · exact lt_of_lt_of_le (ih₂.2 k h) (le_max_right _ _)⟩
  | mul a b ih₁ ih₂ =>
    simp only [qfToSpecReal, SpecRealTerm.freeVars_mul, List.append_eq_nil_iff, List.mem_append,
      QFArithTerm.varBound_mul]
    exact ⟨⟨ih₁.1, ih₂.1⟩, fun k hk ↦ by
      rcases hk with h | h
      · exact lt_of_lt_of_le (ih₁.2 k h) (le_max_left _ _)
      · exact lt_of_lt_of_le (ih₂.2 k h) (le_max_right _ _)⟩

/-- Wraps `φ` with `∃ x₀ ... ∃ x_{n-1} : ℝ, guard 0 ∧ ... ∧ guard (n-1) ∧ φ`. -/
def wrapExistsRealNat {Atom : Type} (guard : ℕ → ExpandedFormula Atom) :
    ℕ → ExpandedFormula Atom → ExpandedFormula Atom
  | 0, φ => φ
  | n + 1, φ => .existsReal n (.and (guard n) (wrapExistsRealNat guard n φ))

private lemma primrec₂_wrapExistsRealNat {Atom : Type} [Denumerable Atom]
    (guard : ℕ → ExpandedFormula Atom) (hg : Primrec guard) :
    Primrec₂ (wrapExistsRealNat guard) := by
  refine Primrec₂.of_eq
    (Primrec.nat_rec' Primrec.fst Primrec.snd
      (primrec₂_expanded_existsReal.comp (Primrec.fst.comp Primrec.snd)
        (primrec₂_expanded_and.comp (hg.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))).to₂).to₂ fun n φ ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih => simp [wrapExistsRealNat, ih]

/-- Updates real variables `0, ..., n - 1` of `ρ` to `(f 0 : ℝ), ..., (f (n - 1) : ℝ)`. -/
def setRealNatBlock (ρ : SpecEnv) (n : ℕ) (f : ℕ → ℕ) : SpecEnv :=
  { ρ with realVar := fun k ↦ if k < n then (f k : ℝ) else ρ.realVar k }

private lemma eval_wrapExistsRealNat {Atom : Type} (evalAtom : SpecEnv → Atom → Prop)
    (guard : ℕ → ExpandedFormula Atom)
    (hguard : ∀ ρ k, (guard k).eval evalAtom ρ ↔ ∃ m : ℕ, ρ.realVar k = (m : ℝ)) :
    ∀ (n : ℕ) (φ : ExpandedFormula Atom) (ρ : SpecEnv),
      (wrapExistsRealNat guard n φ).eval evalAtom ρ ↔
        ∃ f : ℕ → ℕ, φ.eval evalAtom (setRealNatBlock ρ n f)
  | 0, φ, ρ => by
    have heq : ∀ f : ℕ → ℕ, setRealNatBlock ρ 0 f = ρ := fun f ↦ by
      cases ρ; simp [setRealNatBlock]
    simp [wrapExistsRealNat, heq]
  | n + 1, φ, ρ => by
    simp only [wrapExistsRealNat, ExpandedFormula.eval, hguard, SpecEnv.setReal_realVar,
      Function.update_self, eval_wrapExistsRealNat evalAtom guard hguard n]
    constructor
    · rintro ⟨r, ⟨m, rfl⟩, f, hf⟩
      refine ⟨Function.update f n m, ?_⟩
      have heq : setRealNatBlock (ρ.setReal n (m : ℝ)) n f =
          setRealNatBlock ρ (n + 1) (Function.update f n m) := by
        cases ρ; simp only [setRealNatBlock, SpecEnv.setReal_def, SpecEnv.mk.injEq, true_and,
          and_true]
        funext k
        by_cases hk : k < n
        · have hk1 : k < n + 1 := by omega
          have hne : k ≠ n := by omega
          simp [hk, hk1, Function.update_of_ne hne]
        · by_cases hkn : k = n
          · subst hkn; simp
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1, Function.update_of_ne hkn]
      rwa [← heq]
    · rintro ⟨f, hf⟩
      refine ⟨(f n : ℝ), ⟨f n, rfl⟩, f, ?_⟩
      have heq : setRealNatBlock (ρ.setReal n (f n : ℝ)) n f = setRealNatBlock ρ (n + 1) f := by
        cases ρ; simp only [setRealNatBlock, SpecEnv.setReal_def, SpecEnv.mk.injEq, true_and,
          and_true]
        funext k
        by_cases hk : k < n
        · have hk1 : k < n + 1 := by omega
          simp [hk, hk1]
        · by_cases hkn : k = n
          · subst hkn; simp
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1, Function.update_of_ne hkn]
      rwa [heq]

private lemma freeVars_wrapExistsRealNat {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (guard : ℕ → ExpandedFormula Atom)
    (hguard_fv : ∀ k, ((guard k).freeVars fvAtom).1 = [] ∧
      (∀ j ∈ ((guard k).freeVars fvAtom).2.1, j = k) ∧
      ((guard k).freeVars fvAtom).2.2 = []) :
    ∀ (n : ℕ) (φ : ExpandedFormula Atom),
      (φ.freeVars fvAtom).1 = [] →
      (∀ j ∈ (φ.freeVars fvAtom).2.1, j < n) →
      (φ.freeVars fvAtom).2.2 = [] →
      (wrapExistsRealNat guard n φ).IsClosed fvAtom := by
  have haux : ∀ (n : ℕ) (φ : ExpandedFormula Atom),
      (φ.freeVars fvAtom).1 = [] →
      (φ.freeVars fvAtom).2.2 = [] →
      ((wrapExistsRealNat guard n φ).freeVars fvAtom).1 = [] ∧
      (∀ j ∈ ((wrapExistsRealNat guard n φ).freeVars fvAtom).2.1,
        j ∈ (φ.freeVars fvAtom).2.1 ∧ n ≤ j) ∧
      ((wrapExistsRealNat guard n φ).freeVars fvAtom).2.2 = [] := by
    intro n; induction n with
    | zero =>
      intro φ h1 h3
      exact ⟨h1, fun j hj ↦ ⟨hj, Nat.zero_le j⟩, h3⟩
    | succ k ih =>
      intro φ h1 h3
      obtain ⟨hih1, hih2, hih3⟩ := ih φ h1 h3
      obtain ⟨hg1, hg2, hg3⟩ := hguard_fv k
      simp only [wrapExistsRealNat, ExpandedFormula.freeVars, hg1, hg3, hih1, hih3,
        List.append_nil, true_and, and_true]
      intro j hj
      rw [List.mem_filter, List.mem_append] at hj
      rcases hj with ⟨hg | hrest, hne⟩
      · exact absurd (hg2 j hg) (of_decide_eq_true hne)
      · obtain ⟨hmem, hge⟩ := hih2 j hrest
        exact ⟨hmem, by have hne' : j ≠ k := of_decide_eq_true hne; omega⟩
  intro n φ h1 h2 h3
  obtain ⟨r1, r2, r3⟩ := haux n φ h1 h3
  refine ⟨r1, List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ ?_, r3⟩
  obtain ⟨hm, hge⟩ := r2 j hj
  exact absurd (h2 j hm) (not_lt.mpr hge)

/-- Unified Hilbert-10th undecidability theorem for any first-order expansion `ExpandedFormula Atom`
of `L_0` in which `ℕ ⊆ ℝ` is primitive-recursively definable. -/
theorem ExpandedFormula.not_computablePred_closed_truth_of_natGuard
    {Atom : Type} [Denumerable Atom]
    (evalAtom : SpecEnv → Atom → Prop)
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ)
    (guard : ℕ → ExpandedFormula Atom)
    (hguard_prim : Primrec guard)
    (hguard_fv : ∀ k, ((guard k).freeVars fvAtom).1 = [] ∧
      (∀ j ∈ ((guard k).freeVars fvAtom).2.1, j = k) ∧
      ((guard k).freeVars fvAtom).2.2 = [])
    (hguard_eval : ∀ ρ k, (guard k).eval evalAtom ρ ↔ ∃ m : ℕ, ρ.realVar k = (m : ℝ)) :
    ¬ ComputablePred fun φ : ExpandedFormula Atom ↦
      φ.IsClosed fvAtom ∧ ∀ ρ : SpecEnv, φ.eval evalAtom ρ := by
  intro hdec
  let mkSent : QFArithTerm × QFArithTerm → ExpandedFormula Atom := fun p ↦
    wrapExistsRealNat guard (max p.1.varBound p.2.varBound)
      (.base (.realEq (qfToSpecReal p.1) (qfToSpecReal p.2)))
  have hmk : Primrec mkSent :=
    (primrec₂_wrapExistsRealNat guard hguard_prim).comp
      (Primrec.nat_max.comp
        (QFArithTerm.primrec_varBound.comp Primrec.fst)
        (QFArithTerm.primrec_varBound.comp Primrec.snd))
      (primrec_expanded_base.comp
        (primrec₂_specFormula0_realEq.comp
          (primrec_qfToSpecReal.comp Primrec.fst)
          (primrec_qfToSpecReal.comp Primrec.snd)))
  refine QFArithTerm.not_computablePred_exists_eval_eq
    (ComputablePred.computable_of_manyOneReducible ⟨mkSent, hmk.to_comp, fun p ↦ ?_⟩ hdec)
  set N := max p.1.varBound p.2.varBound
  have hcl : (mkSent p).IsClosed fvAtom := by
    refine freeVars_wrapExistsRealNat fvAtom guard hguard_fv N _ ?_ ?_ rfl
    · simp only [ExpandedFormula.freeVars, SpecFormula.freeVars_realEq, List.append_eq_nil_iff]
      exact ⟨(freeVars_qfToSpecReal p.1).1, (freeVars_qfToSpecReal p.2).1⟩
    · intro j hj
      simp only [ExpandedFormula.freeVars, SpecFormula.freeVars_realEq, List.mem_append] at hj
      rcases hj with h | h
      · exact lt_of_lt_of_le ((freeVars_qfToSpecReal p.1).2 j h) (le_max_left _ _)
      · exact lt_of_lt_of_le ((freeVars_qfToSpecReal p.2).2 j h) (le_max_right _ _)
  have hev : ∀ ρ : SpecEnv, (mkSent p).eval evalAtom ρ ↔ ∃ f : ℕ → ℕ, p.1.eval f = p.2.eval f := by
    intro ρ
    rw [eval_wrapExistsRealNat evalAtom guard hguard_eval N]
    refine exists_congr fun f ↦ ?_
    simp only [ExpandedFormula.eval, SpecFormula.eval_realEq]
    have h1 := eval_qfToSpecReal p.1
      (p.1.boundedVars_varBound.mono (le_max_left p.1.varBound p.2.varBound))
      (setRealNatBlock ρ N f) f (fun k hk ↦ by dsimp only [setRealNatBlock]; exact ite_eq_left hk)
    have h2 := eval_qfToSpecReal p.2
      (p.2.boundedVars_varBound.mono (le_max_right p.1.varBound p.2.varBound))
      (setRealNatBlock ρ N f) f (fun k hk ↦ by dsimp only [setRealNatBlock]; exact ite_eq_left hk)
    rw [h1, h2]
    exact Nat.cast_inj
  exact ⟨fun h ↦ ⟨hcl, fun ρ ↦ (hev ρ).mpr h⟩, fun h ↦ (hev zeroSpecEnv).mp (h.2 zeroSpecEnv)⟩

end ExpansionFramework

/-! ### 2. All Four Undecidable Expansions of `S_0` (`Theorem 6.2(c)` [HEADLINE]) -/

section Theorem62c

/-! #### 2.1 Expansion (c1): Integer Multiplication (`SpecIntMulFormula`) -/

/-- Integer arithmetic terms with multiplication (`0, 1, +, -, ×`, variables). -/
inductive SpecIntMulTerm : Type
  | zero : SpecIntMulTerm
  | one : SpecIntMulTerm
  | var : ℕ → SpecIntMulTerm
  | add : SpecIntMulTerm → SpecIntMulTerm → SpecIntMulTerm
  | sub : SpecIntMulTerm → SpecIntMulTerm → SpecIntMulTerm
  | mul : SpecIntMulTerm → SpecIntMulTerm → SpecIntMulTerm
  deriving DecidableEq, Repr

/-- Evaluates a `SpecIntMulTerm` in `ℤ`. -/
def SpecIntMulTerm.eval (ρ : SpecEnv) : SpecIntMulTerm → ℤ
  | .zero => 0
  | .one => 1
  | .var k => ρ.intVar k
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Free integer variable indices of a `SpecIntMulTerm`. -/
def SpecIntMulTerm.freeVars : SpecIntMulTerm → List ℕ
  | .zero | .one => []
  | .var k => [k]
  | .add a b | .sub a b | .mul a b => a.freeVars ++ b.freeVars

/-- Explicit bijection `SpecIntMulTerm → ℕ`. -/
def encodeSpecIntMulTerm : SpecIntMulTerm → ℕ
  | .zero => 0
  | .one => 1
  | .var k => 4 * k + 2
  | .add a b => 4 * Nat.pair (encodeSpecIntMulTerm a) (encodeSpecIntMulTerm b) + 3
  | .sub a b => 4 * Nat.pair (encodeSpecIntMulTerm a) (encodeSpecIntMulTerm b) + 4
  | .mul a b => 4 * Nat.pair (encodeSpecIntMulTerm a) (encodeSpecIntMulTerm b) + 5

/-- Inverse decoder `ℕ → SpecIntMulTerm`. -/
def ofNatSpecIntMulTerm : ℕ → SpecIntMulTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    match n % 4 with
    | 0 => .var (n / 4)
    | 1 => .add (ofNatSpecIntMulTerm (n / 4).unpair.1) (ofNatSpecIntMulTerm (n / 4).unpair.2)
    | 2 => .sub (ofNatSpecIntMulTerm (n / 4).unpair.1) (ofNatSpecIntMulTerm (n / 4).unpair.2)
    | _ => .mul (ofNatSpecIntMulTerm (n / 4).unpair.1) (ofNatSpecIntMulTerm (n / 4).unpair.2)
termination_by n => n
decreasing_by
  all_goals
    simp_wf
    have := Nat.unpair_left_le (n / 4)
    have := Nat.unpair_right_le (n / 4)
    omega

theorem ofNatSpecIntMulTerm_encode (t : SpecIntMulTerm) :
    ofNatSpecIntMulTerm (encodeSpecIntMulTerm t) = t := by
  induction t with
  | zero | one => simp [encodeSpecIntMulTerm, ofNatSpecIntMulTerm]
  | var k =>
    rw [encodeSpecIntMulTerm, ofNatSpecIntMulTerm]
    have hm : (4 * k) % 4 = 0 := by omega
    have hd : (4 * k) / 4 = k := by omega
    simp [hm, hd]
  | add a b iha ihb =>
    rw [encodeSpecIntMulTerm, ofNatSpecIntMulTerm]
    set p := Nat.pair (encodeSpecIntMulTerm a) (encodeSpecIntMulTerm b)
    have hm : (4 * p + 1) % 4 = 1 := by omega
    have hd : (4 * p + 1) / 4 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | sub a b iha ihb =>
    rw [encodeSpecIntMulTerm, ofNatSpecIntMulTerm]
    set p := Nat.pair (encodeSpecIntMulTerm a) (encodeSpecIntMulTerm b)
    have hm : (4 * p + 2) % 4 = 2 := by omega
    have hd : (4 * p + 2) / 4 = p := by omega
    simp [hm, hd, p, iha, ihb]
  | mul a b iha ihb =>
    rw [encodeSpecIntMulTerm, ofNatSpecIntMulTerm]
    set p := Nat.pair (encodeSpecIntMulTerm a) (encodeSpecIntMulTerm b)
    have hm : (4 * p + 3) % 4 = 3 := by omega
    have hd : (4 * p + 3) / 4 = p := by omega
    simp [hm, hd, p, iha, ihb]

theorem encodeSpecIntMulTerm_ofNat (n : ℕ) :
    encodeSpecIntMulTerm (ofNatSpecIntMulTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [ofNatSpecIntMulTerm, encodeSpecIntMulTerm]
    | 1 => simp [ofNatSpecIntMulTerm, encodeSpecIntMulTerm]
    | m + 2 =>
      rw [ofNatSpecIntMulTerm]
      have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · simp only [h, encodeSpecIntMulTerm]; omega
      · have h1 : (m / 4).unpair.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 4).unpair.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecIntMulTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have h1 : (m / 4).unpair.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 4).unpair.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecIntMulTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · have h1 : (m / 4).unpair.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have h2 : (m / 4).unpair.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h, encodeSpecIntMulTerm, ih _ h1, ih _ h2, Nat.pair_unpair]; omega

instance instDenumerableSpecIntMulTerm : Denumerable SpecIntMulTerm where
  encode := encodeSpecIntMulTerm
  decode n := some (ofNatSpecIntMulTerm n)
  encodek t := by simp [ofNatSpecIntMulTerm_encode]
  decode_inv n := ⟨ofNatSpecIntMulTerm n, rfl, encodeSpecIntMulTerm_ofNat n⟩

instance instPrimcodableSpecIntMulTerm : Primcodable SpecIntMulTerm :=
  Primcodable.ofEquiv ℕ (Denumerable.eqv SpecIntMulTerm)

/-- First-order expansion of `L_0` with integer multiplication (`Theorem 6.2(c)`, bullet 1). -/
abbrev SpecIntMulFormula := ExpandedFormula (SpecIntMulTerm × SpecIntMulTerm)

/-- Evaluation of `SpecIntMulFormula` in `S_0` expanded with `(ℤ, ·)`. -/
noncomputable def SpecIntMulFormula.eval (ρ : SpecEnv) (φ : SpecIntMulFormula) : Prop :=
  ExpandedFormula.eval (fun ρ' p ↦ p.1.eval ρ' = p.2.eval ρ') ρ φ

/-- Closedness of a `SpecIntMulFormula`. -/
def SpecIntMulFormula.IsClosed (φ : SpecIntMulFormula) : Prop :=
  ExpandedFormula.IsClosed (fun p ↦ (p.1.freeVars ++ p.2.freeVars, [], [])) φ

private def qfToSpecIntMul : QFArithTerm → SpecIntMulTerm
  | .var k => .var k
  | .zero => .zero
  | .one => .one
  | .add a b => .add (qfToSpecIntMul a) (qfToSpecIntMul b)
  | .mul a b => .mul (qfToSpecIntMul a) (qfToSpecIntMul b)

private lemma primrec_qfToSpecIntMul : Primrec qfToSpecIntMul := by
  have hvar : Primrec SpecIntMulTerm.var := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun k : ℕ ↦ 4 * k + 2
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
      (Primrec.const 2)
  have hadd : Primrec₂ SpecIntMulTerm.add := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecIntMulTerm × SpecIntMulTerm ↦ 4 * Encodable.encode p + 3
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 3)
  have hmul : Primrec₂ SpecIntMulTerm.mul := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecIntMulTerm × SpecIntMulTerm ↦ 4 * Encodable.encode p + 5
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 5)
  have h := QFArithTerm.primrec_recOn (α := QFArithTerm) (σ := SpecIntMulTerm)
    Primrec.id (hvar.comp Primrec.snd).to₂ (Primrec.const SpecIntMulTerm.zero)
    (Primrec.const SpecIntMulTerm.one)
    (hadd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    (hmul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun t ↦ ?_
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp only [qfToSpecIntMul, id_eq, ← ih₁, ← ih₂]
  | mul _ _ ih₁ ih₂ => simp only [qfToSpecIntMul, id_eq, ← ih₁, ← ih₂]

private def wrapExistsIntNonneg : ℕ → SpecIntMulFormula → SpecIntMulFormula
  | 0, φ => φ
  | n + 1, φ => .existsInt n (.and (.base (.intLe .zero (.var n))) (wrapExistsIntNonneg n φ))

private def setIntNatBlock (ρ : SpecEnv) (n : ℕ) (f : ℕ → ℕ) : SpecEnv :=
  { ρ with intVar := fun k ↦ if k < n then (f k : ℤ) else ρ.intVar k }

private lemma eval_wrapExistsIntNonneg :
    ∀ (n : ℕ) (φ : SpecIntMulFormula) (ρ : SpecEnv),
      (wrapExistsIntNonneg n φ).eval ρ ↔ ∃ f : ℕ → ℕ, φ.eval (setIntNatBlock ρ n f)
  | 0, φ, ρ => by
    have heq : ∀ f : ℕ → ℕ, setIntNatBlock ρ 0 f = ρ := fun f ↦ by
      cases ρ; simp [setIntNatBlock]
    simp [wrapExistsIntNonneg, heq]
  | n + 1, φ, ρ => by
    rw [SpecIntMulFormula.eval, wrapExistsIntNonneg]
    simp only [ExpandedFormula.eval, SpecFormula.eval_intLe, SpecIntTerm.eval_zero,
      SpecIntTerm.eval_var, SpecEnv.setInt_intVar, Function.update_self]
    change (∃ z : ℤ, 0 ≤ z ∧ (wrapExistsIntNonneg n φ).eval (ρ.setInt n z)) ↔ _
    simp only [eval_wrapExistsIntNonneg n]
    constructor
    · rintro ⟨z, hnn, f, hf⟩
      refine ⟨Function.update f n z.toNat, ?_⟩
      have heq : setIntNatBlock (ρ.setInt n z) n f =
          setIntNatBlock ρ (n + 1) (Function.update f n z.toNat) := by
        cases ρ; simp only [setIntNatBlock, SpecEnv.setInt_def, SpecEnv.mk.injEq, and_true]
        funext k
        by_cases hk : k < n
        · have hk1 : k < n + 1 := by omega
          have hne : k ≠ n := by omega
          simp [hk, hk1, Function.update_of_ne hne]
        · by_cases hkn : k = n
          · subst hkn; simp [Int.toNat_of_nonneg hnn]
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1, Function.update_of_ne hkn]
      rwa [← heq]
    · rintro ⟨f, hf⟩
      refine ⟨(f n : ℤ), Int.natCast_nonneg _, f, ?_⟩
      have heq : setIntNatBlock (ρ.setInt n (f n : ℤ)) n f = setIntNatBlock ρ (n + 1) f := by
        cases ρ; simp only [setIntNatBlock, SpecEnv.setInt_def, SpecEnv.mk.injEq, and_true]
        funext k
        by_cases hk : k < n
        · have hk1 : k < n + 1 := by omega
          simp [hk, hk1]
        · by_cases hkn : k = n
          · subst hkn; simp
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1, Function.update_of_ne hkn]
      rwa [heq]

/-- **Theorem 6.2(c), Bullet 1**: expanding `S_0` with integer multiplication yields an undecidable
first-order theory (`lmcs_final.tex` line 2478). -/
theorem not_computablePred_specIntMul_sentence_truth :
    ¬ ComputablePred fun φ : SpecIntMulFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ := by
  intro hdec
  have hintVar : Primrec SpecIntTerm.var := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun k : ℕ ↦ 5 * k + 2
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
      (Primrec.const 2)
  have hintLe : Primrec₂ (SpecFormula.intLe (sig := ExtSig.empty)) := by
    refine Primrec.encode_iff.mp ?_
    change Primrec fun p : SpecIntTerm × SpecIntTerm ↦ 11 * Encodable.encode p + 2
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) Primrec.encode)
      (Primrec.const 2)
  have hwrap : Primrec₂ wrapExistsIntNonneg := by
    refine Primrec₂.of_eq
      (Primrec.nat_rec' Primrec.fst Primrec.snd
        (primrec₂_expanded_existsInt.comp (Primrec.fst.comp Primrec.snd)
          (primrec₂_expanded_and.comp
            (primrec_expanded_base.comp
              (hintLe.comp (Primrec.const SpecIntTerm.zero)
                (hintVar.comp (Primrec.fst.comp Primrec.snd))))
            (Primrec.snd.comp Primrec.snd))).to₂).to₂ fun n φ ↦ ?_
    induction n with
    | zero => rfl
    | succ k ih => simp [wrapExistsIntNonneg, ih]
  let mkSent : QFArithTerm × QFArithTerm → SpecIntMulFormula := fun p ↦
    wrapExistsIntNonneg (max p.1.varBound p.2.varBound)
      (.extra (qfToSpecIntMul p.1, qfToSpecIntMul p.2))
  have hmk : Primrec mkSent :=
    hwrap.comp
      (Primrec.nat_max.comp
        (QFArithTerm.primrec_varBound.comp Primrec.fst)
        (QFArithTerm.primrec_varBound.comp Primrec.snd))
      (primrec_expanded_extra (Atom := SpecIntMulTerm × SpecIntMulTerm)
        (Primrec.encode.comp (Primrec.pair (primrec_qfToSpecIntMul.comp Primrec.fst)
          (primrec_qfToSpecIntMul.comp Primrec.snd))))
  refine QFArithTerm.not_computablePred_exists_eval_eq
    (ComputablePred.computable_of_manyOneReducible ⟨mkSent, hmk.to_comp, fun p ↦ ?_⟩ hdec)
  set N := max p.1.varBound p.2.varBound
  have hfv_t : ∀ t : QFArithTerm, ∀ j ∈ (qfToSpecIntMul t).freeVars, j < t.varBound := by
    intro t; induction t with
    | var k => intro j hj; simp only [qfToSpecIntMul, SpecIntMulTerm.freeVars,
        List.mem_singleton] at hj; subst hj; simp
    | zero | one => intro _ h; cases h
    | add _ _ iha ihb =>
      intro j hj; simp only [qfToSpecIntMul, SpecIntMulTerm.freeVars, List.mem_append] at hj
      rcases hj with h | h
      · exact lt_of_lt_of_le (iha j h) (le_max_left _ _)
      · exact lt_of_lt_of_le (ihb j h) (le_max_right _ _)
    | mul _ _ iha ihb =>
      intro j hj; simp only [qfToSpecIntMul, SpecIntMulTerm.freeVars, List.mem_append] at hj
      rcases hj with h | h
      · exact lt_of_lt_of_le (iha j h) (le_max_left _ _)
      · exact lt_of_lt_of_le (ihb j h) (le_max_right _ _)
  have hfv_w : ∀ (n : ℕ) (φ : SpecIntMulFormula),
      (φ.freeVars (fun q ↦ (q.1.freeVars ++ q.2.freeVars, [], []))).2.1 = [] →
      (φ.freeVars (fun q ↦ (q.1.freeVars ++ q.2.freeVars, [], []))).2.2 = [] →
      (∀ j ∈ ((wrapExistsIntNonneg n φ).freeVars
          (fun q ↦ (q.1.freeVars ++ q.2.freeVars, [], []))).1,
        j ∈ (φ.freeVars (fun q ↦ (q.1.freeVars ++ q.2.freeVars, [], []))).1 ∧ n ≤ j) ∧
      ((wrapExistsIntNonneg n φ).freeVars
          (fun q ↦ (q.1.freeVars ++ q.2.freeVars, [], []))).2.1 = [] ∧
      ((wrapExistsIntNonneg n φ).freeVars
          (fun q ↦ (q.1.freeVars ++ q.2.freeVars, [], []))).2.2 = [] := by
    intro n; induction n with
    | zero => intro φ h2 h3; exact ⟨fun j hj ↦ ⟨hj, Nat.zero_le j⟩, h2, h3⟩
    | succ k ih =>
      intro φ h2 h3
      obtain ⟨ih1, ih2, ih3⟩ := ih φ h2 h3
      simp only [wrapExistsIntNonneg, ExpandedFormula.freeVars, SpecFormula.freeVars_intLe,
        SpecIntTerm.freeVars_var, SpecIntTerm.freeVars_zero, List.nil_append, List.cons_append, ih2,
        ih3, and_true]
      intro j hj
      rw [List.mem_filter, List.mem_cons] at hj
      rcases hj with ⟨rfl | hrest, hne⟩
      · simp at hne
      · obtain ⟨hm, hge⟩ := ih1 j hrest
        exact ⟨hm, by have hne' : j ≠ k := of_decide_eq_true hne; omega⟩
  have hcl : (mkSent p).IsClosed := by
    obtain ⟨h1, h2, h3⟩ := hfv_w N (.extra (qfToSpecIntMul p.1, qfToSpecIntMul p.2)) rfl rfl
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ ?_, h2, h3⟩
    obtain ⟨hm, hge⟩ := h1 j hj
    simp only [ExpandedFormula.freeVars, List.mem_append] at hm
    rcases hm with h | h
    · exact absurd (lt_of_lt_of_le (hfv_t p.1 j h) (le_max_left _ _)) (not_lt.mpr hge)
    · exact absurd (lt_of_lt_of_le (hfv_t p.2 j h) (le_max_right _ _)) (not_lt.mpr hge)
  have hev_t : ∀ (t : QFArithTerm) (f : ℕ → ℕ) (ρ : SpecEnv), t.BoundedVars N →
      (qfToSpecIntMul t).eval (setIntNatBlock ρ N f) = (t.eval f : ℤ) := by
    intro t f ρ hb; induction t with
    | var k =>
      rw [QFArithTerm.boundedVars_def] at hb
      simp [qfToSpecIntMul, SpecIntMulTerm.eval, setIntNatBlock, hb]
    | zero => rfl
    | one => rfl
    | add _ _ iha ihb => simp [qfToSpecIntMul, SpecIntMulTerm.eval, iha hb.1, ihb hb.2]
    | mul _ _ iha ihb => simp [qfToSpecIntMul, SpecIntMulTerm.eval, iha hb.1, ihb hb.2]
  have hev : ∀ ρ : SpecEnv, (mkSent p).eval ρ ↔ ∃ f : ℕ → ℕ, p.1.eval f = p.2.eval f := by
    intro ρ
    rw [eval_wrapExistsIntNonneg N]
    refine exists_congr fun f ↦ ?_
    simp only [SpecIntMulFormula.eval, ExpandedFormula.eval]
    rw [hev_t p.1 f ρ (p.1.boundedVars_varBound.mono (le_max_left _ _)),
      hev_t p.2 f ρ (p.2.boundedVars_varBound.mono (le_max_right _ _))]
    exact Iff.of_eq (Int.ofNat.injEq _ _)
  exact ⟨fun h ↦ ⟨hcl, fun ρ ↦ (hev ρ).mpr h⟩, fun h ↦ (hev zeroSpecEnv).mp (h.2 zeroSpecEnv)⟩

/-! #### 2.2 Expansion (c2): Unary Predicate `ℤ ⊆ ℝ` and Coercion `ℤ ↪ ℝ` -/

/-- First-order expansion of `L_0` with the unary integrality predicate `ℤ ⊆ ℝ`
(`Theorem 6.2(c)`, bullet 2a). -/
abbrev SpecIntPredFormula := ExpandedFormula SpecRealTerm

/-- Evaluation of `SpecIntPredFormula`: extra atom `t` asserts `∃ z : ℤ, (z : ℝ) = t.eval ρ`. -/
noncomputable def SpecIntPredFormula.eval (ρ : SpecEnv) (φ : SpecIntPredFormula) : Prop :=
  ExpandedFormula.eval (fun ρ' t ↦ ∃ z : ℤ, (z : ℝ) = t.eval ρ') ρ φ

/-- Closedness of a `SpecIntPredFormula`. -/
def SpecIntPredFormula.IsClosed (φ : SpecIntPredFormula) : Prop :=
  ExpandedFormula.IsClosed (fun t ↦ (t.freeVars.1, t.freeVars.2, [])) φ

/-- **Theorem 6.2(c), Bullet 2a**: expanding `S_0` with the unary predicate `ℤ ⊆ ℝ` yields an
undecidable first-order theory (`lmcs_final.tex` line 2479). -/
theorem not_computablePred_specIntPred_sentence_truth :
    ¬ ComputablePred fun φ : SpecIntPredFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ := by
  let guard : ℕ → SpecIntPredFormula := fun k ↦
    .and (.base (.realLe .zero (.var k))) (.extra (.var k))
  refine ExpandedFormula.not_computablePred_closed_truth_of_natGuard
    (fun ρ' t ↦ ∃ z : ℤ, (z : ℝ) = t.eval ρ')
    (fun t ↦ (t.freeVars.1, t.freeVars.2, [])) guard ?_ ?_ ?_
  · exact primrec₂_expanded_and.comp
      (primrec_expanded_base.comp
        (primrec₂_specFormula0_realLe.comp (Primrec.const SpecRealTerm.zero)
          primrec_specRealTerm_var))
      (primrec_expanded_extra (Atom := SpecRealTerm)
        (Primrec.encode.comp primrec_specRealTerm_var))
  · intro k
    simp [guard, ExpandedFormula.freeVars, SpecFormula.freeVars_realLt, SpecFormula.freeVars_not,
      SpecFormula.realLe_def,
      SpecRealTerm.freeVars_var, SpecRealTerm.freeVars_zero]
  · intro ρ k
    simp only [guard, ExpandedFormula.eval, SpecFormula.eval_realLe, SpecRealTerm.eval_zero,
      SpecRealTerm.eval_var]
    constructor
    · rintro ⟨hnn, z, hz⟩
      rw [← hz] at hnn ⊢
      have hz0 : 0 ≤ z := by exact_mod_cast hnn
      exact ⟨z.toNat, by exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
    · rintro ⟨m, hm⟩
      rw [hm]
      exact ⟨Nat.cast_nonneg m, (m : ℤ), by simp⟩

/-- First-order theory undecidability of `(ℝ, 0, 1, +, -, ·, ≤, ℤ)` in `Language.orderedRingUnary`
(re-exported from `PaperLib.ModelTheory.OMinimality.PowersOfTwo`). -/
theorem realInt_completeTheory_isUndecidable :
    (completeTheoryWithPred ℝ realIntSet).IsUndecidable :=
  completeTheoryWithPred_real_int_isUndecidable

/-- First-order expansion of `L_0` with the standard coercion `ℤ ↪ ℝ`
(`Theorem 6.2(c)`, bullet 2b), via equality atoms `(t : ℝ) = r`. -/
abbrev SpecIntCastFormula := ExpandedFormula (SpecIntTerm × SpecRealTerm)

/-- Evaluation of `SpecIntCastFormula`: extra atom `(t, r)` asserts `(t.eval ρ : ℝ) = r.eval ρ`. -/
noncomputable def SpecIntCastFormula.eval (ρ : SpecEnv) (φ : SpecIntCastFormula) : Prop :=
  ExpandedFormula.eval (fun ρ' p ↦ (p.1.eval ρ' : ℝ) = p.2.eval ρ') ρ φ

/-- Closedness of a `SpecIntCastFormula`. -/
def SpecIntCastFormula.IsClosed (φ : SpecIntCastFormula) : Prop :=
  ExpandedFormula.IsClosed (fun p ↦ (p.1.freeVars.1 ++ p.2.freeVars.1, p.2.freeVars.2, [])) φ

/-- **Theorem 6.2(c), Bullet 2b**: expanding `S_0` with the coercion `ℤ ↪ ℝ` yields an undecidable
first-order theory (`lmcs_final.tex` lines 2479–2480). -/
theorem not_computablePred_specIntCast_sentence_truth :
    ¬ ComputablePred fun φ : SpecIntCastFormula ↦ φ.IsClosed ∧ ∀ ρ : SpecEnv, φ.eval ρ := by
  let guard : ℕ → SpecIntCastFormula := fun k ↦
    .existsInt 0 (.and (.base (.intLe .zero (.var 0))) (.extra (.var 0, .var k)))
  refine ExpandedFormula.not_computablePred_closed_truth_of_natGuard
    (fun ρ' p ↦ (p.1.eval ρ' : ℝ) = p.2.eval ρ')
    (fun p ↦ (p.1.freeVars.1 ++ p.2.freeVars.1, p.2.freeVars.2, [])) guard ?_ ?_ ?_
  · exact primrec₂_expanded_existsInt.comp (Primrec.const 0)
      (primrec₂_expanded_and.comp
        (Primrec.const (ExpandedFormula.base (.intLe .zero (.var 0))))
        (primrec_expanded_extra (Atom := SpecIntTerm × SpecRealTerm)
          (Primrec.encode.comp
            (Primrec.pair (Primrec.const (SpecIntTerm.var 0)) primrec_specRealTerm_var))))
  · intro k
    simp [guard, ExpandedFormula.freeVars, SpecFormula.freeVars_intLe, SpecIntTerm.freeVars_var,
      SpecIntTerm.freeVars_zero,
      SpecRealTerm.freeVars_var]
  · intro ρ k
    simp only [guard, ExpandedFormula.eval, SpecFormula.eval_intLe, SpecIntTerm.eval_zero,
      SpecIntTerm.eval_var,
      SpecRealTerm.eval_var, SpecEnv.setInt_intVar, SpecEnv.setInt_realVar,
      Function.update_self]
    constructor
    · rintro ⟨z, hnn, hz⟩
      exact ⟨z.toNat, by rw [← hz]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm⟩
    · rintro ⟨m, hm⟩
      exact ⟨(m : ℤ), Int.natCast_nonneg m, by rw [hm]; simp⟩

theorem setRealNatBlock_def (ρ : SpecEnv) (n : ℕ) (f : ℕ → ℕ) :
    setRealNatBlock ρ n f =
      { ρ with realVar := fun k ↦ if k < n then (f k : ℝ) else ρ.realVar k } := rfl

theorem ExpandedFormula.eval_base {Atom : Type} (evalAtom : SpecEnv → Atom → Prop) (ρ : SpecEnv)
    (φ : SpecFormula ExtSig.empty) :
    (ExpandedFormula.base φ : ExpandedFormula Atom).eval evalAtom ρ ↔
      φ.eval ExtInterp.empty ρ := Iff.rfl
theorem ExpandedFormula.eval_extra {Atom : Type} (evalAtom : SpecEnv → Atom → Prop) (ρ : SpecEnv)
    (a : Atom) : (ExpandedFormula.extra a).eval evalAtom ρ ↔ evalAtom ρ a := Iff.rfl
theorem ExpandedFormula.eval_not {Atom : Type} (evalAtom : SpecEnv → Atom → Prop) (ρ : SpecEnv)
    (φ : ExpandedFormula Atom) :
    (ExpandedFormula.not φ).eval evalAtom ρ ↔ ¬ φ.eval evalAtom ρ := Iff.rfl
theorem ExpandedFormula.eval_and {Atom : Type} (evalAtom : SpecEnv → Atom → Prop) (ρ : SpecEnv)
    (φ ψ : ExpandedFormula Atom) :
    (ExpandedFormula.and φ ψ).eval evalAtom ρ ↔
      φ.eval evalAtom ρ ∧ ψ.eval evalAtom ρ := Iff.rfl
theorem ExpandedFormula.eval_existsKleene {Atom : Type} (evalAtom : SpecEnv → Atom → Prop)
    (ρ : SpecEnv) (k : ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.existsKleene k φ).eval evalAtom ρ ↔
      ∃ b : Kleene, φ.eval evalAtom (ρ.setKleene k b) := Iff.rfl
theorem ExpandedFormula.eval_existsInt {Atom : Type} (evalAtom : SpecEnv → Atom → Prop)
    (ρ : SpecEnv) (k : ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.existsInt k φ).eval evalAtom ρ ↔
      ∃ z : ℤ, φ.eval evalAtom (ρ.setInt k z) := Iff.rfl
theorem ExpandedFormula.eval_existsReal {Atom : Type} (evalAtom : SpecEnv → Atom → Prop)
    (ρ : SpecEnv) (k : ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.existsReal k φ).eval evalAtom ρ ↔
      ∃ r : ℝ, φ.eval evalAtom (ρ.setReal k r) := Iff.rfl

theorem ExpandedFormula.freeVars_base {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (φ : SpecFormula ExtSig.empty) :
    (ExpandedFormula.base φ : ExpandedFormula Atom).freeVars fvAtom = φ.freeVars := rfl
theorem ExpandedFormula.freeVars_extra {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (a : Atom) :
    (ExpandedFormula.extra a).freeVars fvAtom = fvAtom a := rfl
theorem ExpandedFormula.freeVars_not {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.not φ).freeVars fvAtom = φ.freeVars fvAtom := rfl
theorem ExpandedFormula.freeVars_and {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (φ ψ : ExpandedFormula Atom) :
    (ExpandedFormula.and φ ψ).freeVars fvAtom =
      ((φ.freeVars fvAtom).1 ++ (ψ.freeVars fvAtom).1,
       (φ.freeVars fvAtom).2.1 ++ (ψ.freeVars fvAtom).2.1,
       (φ.freeVars fvAtom).2.2 ++ (ψ.freeVars fvAtom).2.2) := rfl
theorem ExpandedFormula.freeVars_existsKleene {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (k : ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.existsKleene k φ).freeVars fvAtom =
      ((φ.freeVars fvAtom).1, (φ.freeVars fvAtom).2.1,
       (φ.freeVars fvAtom).2.2.filter (· ≠ k)) := rfl
theorem ExpandedFormula.freeVars_existsInt {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (k : ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.existsInt k φ).freeVars fvAtom =
      ((φ.freeVars fvAtom).1.filter (· ≠ k), (φ.freeVars fvAtom).2.1,
       (φ.freeVars fvAtom).2.2) := rfl
theorem ExpandedFormula.freeVars_existsReal {Atom : Type}
    (fvAtom : Atom → List ℕ × List ℕ × List ℕ) (k : ℕ) (φ : ExpandedFormula Atom) :
    (ExpandedFormula.existsReal k φ).freeVars fvAtom =
      ((φ.freeVars fvAtom).1, (φ.freeVars fvAtom).2.1.filter (· ≠ k),
       (φ.freeVars fvAtom).2.2) := rfl

end Theorem62c

end Papers.arxiv_1608_05787
