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

public import Papers.arxiv_1608_05787.DenotationalSemantics
public import Papers.arxiv_1608_05787.SyntaxCoding
public import Mathlib.Data.Int.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Sorted ERC Specification Logic `L(F, G)` and Term Translation (`Sections 6.1–6.2`)

Formalizes **Definitions 6.1, 6.3, 6.5** and **Lemma 6.4** (`lmcs_final.tex` lines 2435–2631):

1. **Three-sorted base structure `S_0` and language `L_0`** (`Definition 6.1`, `d:ERC_theory`):
   - Kleene algebra `(𝕂, ff, tt, uu, ∧, ∨, ¬)` (`SpecKleeneTerm`),
   - Presburger arithmetic `(ℤ, 0, 1, +, -, ≤, kℤ : k ∈ ℕ)` (`SpecIntTerm`, `divMult`),
   - Ordered field `(ℝ, 0, 1, +, -, ·, <)` (`SpecRealTerm`),
   - Inter-sort maps `iota : ℤ → ℝ` (`p ↦ 2^p`) and `floorLog2Abs : ℝ → ℤ` (`x ↦ ⌊log₂ |x|⌋`,
     totalized at `0 ↦ 0` via `Int.log 2 |x|`).
2. **Expanded structure `S(F, G)` and specification language `L(F, G)`** (`Definition 6.3`,
   `d:spec`): adds relation symbols `graphF` and `graphG` interpreting the graphs of
   `I.evalF` and `I.evalG`.
3. **Adequacy of `L(F, G)` for ERC terms** (`Lemma 6.4`, `l:pred_trans2`, and `Definition 6.5`,
   `d:trans`): defines `transTerm ht out` for every well-typed `ERC(F, G)` term `Γ ⊢ t : τ`
   (including `choose`, `kond`, `arrLit`, `arrGet`, `inv`, `callF`, `callG`) and proves
   `transTerm_eval_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Three-Sorted Terms, Environments, and `SpecFormula sig` (`Definitions 6.1 & 6.3`) -/

/-- Kleene-sort terms in `L(F, G)` (`Definition 6.1`, `lmcs_final.tex` line 2439). -/
inductive SpecKleeneTerm : Type
  | var : ℕ → SpecKleeneTerm
  | ff : SpecKleeneTerm
  | uu : SpecKleeneTerm
  | tt : SpecKleeneTerm
  | kneg : SpecKleeneTerm → SpecKleeneTerm
  | kland : SpecKleeneTerm → SpecKleeneTerm → SpecKleeneTerm
  | klor : SpecKleeneTerm → SpecKleeneTerm → SpecKleeneTerm
  deriving DecidableEq, Repr

mutual
/-- Integer-sort terms in `L(F, G)` with inter-sort `floorLog2Abs` (`Definition 6.1`). -/
inductive SpecIntTerm : Type
  | var : ℕ → SpecIntTerm
  | zero : SpecIntTerm
  | one : SpecIntTerm
  | add : SpecIntTerm → SpecIntTerm → SpecIntTerm
  | sub : SpecIntTerm → SpecIntTerm → SpecIntTerm
  | neg : SpecIntTerm → SpecIntTerm
  | floorLog2Abs : SpecRealTerm → SpecIntTerm
  deriving DecidableEq, Repr

/-- Real-sort terms in `L(F, G)` with inter-sort `iota` (`Definition 6.1`). -/
inductive SpecRealTerm : Type
  | var : ℕ → SpecRealTerm
  | zero : SpecRealTerm
  | one : SpecRealTerm
  | add : SpecRealTerm → SpecRealTerm → SpecRealTerm
  | sub : SpecRealTerm → SpecRealTerm → SpecRealTerm
  | mul : SpecRealTerm → SpecRealTerm → SpecRealTerm
  | neg : SpecRealTerm → SpecRealTerm
  | iota : SpecIntTerm → SpecRealTerm
  deriving DecidableEq, Repr
end

/-- Three-sorted variable assignment into `S(F, G)` (`ℤ`, `ℝ`, `𝕂`). -/
structure SpecEnv where
  /-- Integer-sort variable valuation. -/
  intVar : ℕ → ℤ
  /-- Real-sort variable valuation. -/
  realVar : ℕ → ℝ
  /-- Kleene-sort variable valuation. -/
  kleeneVar : ℕ → Kleene

/-- Canonical default environment (`0`, `0`, `ff`). -/
def zeroSpecEnv : SpecEnv where
  intVar _ := 0
  realVar _ := 0
  kleeneVar _ := .ff

/-- Updates an integer variable in `SpecEnv`. -/
def SpecEnv.setInt (ρ : SpecEnv) (k : ℕ) (z : ℤ) : SpecEnv :=
  { ρ with intVar := Function.update ρ.intVar k z }

/-- Updates a real variable in `SpecEnv`. -/
def SpecEnv.setReal (ρ : SpecEnv) (k : ℕ) (r : ℝ) : SpecEnv :=
  { ρ with realVar := Function.update ρ.realVar k r }

/-- Updates a Kleene variable in `SpecEnv`. -/
def SpecEnv.setKleene (ρ : SpecEnv) (k : ℕ) (b : Kleene) : SpecEnv :=
  { ρ with kleeneVar := Function.update ρ.kleeneVar k b }

@[simp] theorem SpecEnv.setInt_intVar (ρ : SpecEnv) (k : ℕ) (z : ℤ) :
    (ρ.setInt k z).intVar = Function.update ρ.intVar k z := rfl
@[simp] theorem SpecEnv.setInt_realVar (ρ : SpecEnv) (k : ℕ) (z : ℤ) :
    (ρ.setInt k z).realVar = ρ.realVar := rfl
@[simp] theorem SpecEnv.setInt_kleeneVar (ρ : SpecEnv) (k : ℕ) (z : ℤ) :
    (ρ.setInt k z).kleeneVar = ρ.kleeneVar := rfl
@[simp] theorem SpecEnv.setReal_intVar (ρ : SpecEnv) (k : ℕ) (r : ℝ) :
    (ρ.setReal k r).intVar = ρ.intVar := rfl
@[simp] theorem SpecEnv.setReal_realVar (ρ : SpecEnv) (k : ℕ) (r : ℝ) :
    (ρ.setReal k r).realVar = Function.update ρ.realVar k r := rfl
@[simp] theorem SpecEnv.setReal_kleeneVar (ρ : SpecEnv) (k : ℕ) (r : ℝ) :
    (ρ.setReal k r).kleeneVar = ρ.kleeneVar := rfl
@[simp] theorem SpecEnv.setKleene_intVar (ρ : SpecEnv) (k : ℕ) (b : Kleene) :
    (ρ.setKleene k b).intVar = ρ.intVar := rfl
@[simp] theorem SpecEnv.setKleene_realVar (ρ : SpecEnv) (k : ℕ) (b : Kleene) :
    (ρ.setKleene k b).realVar = ρ.realVar := rfl
@[simp] theorem SpecEnv.setKleene_kleeneVar (ρ : SpecEnv) (k : ℕ) (b : Kleene) :
    (ρ.setKleene k b).kleeneVar = Function.update ρ.kleeneVar k b := rfl

/-- Evaluates a `SpecKleeneTerm` in `SpecEnv`. -/
@[simp] def SpecKleeneTerm.eval (ρ : SpecEnv) : SpecKleeneTerm → Kleene
  | .var k => ρ.kleeneVar k
  | .ff => .ff
  | .uu => .uu
  | .tt => .tt
  | .kneg t => Kleene.kneg (t.eval ρ)
  | .kland t₁ t₂ => Kleene.kland (t₁.eval ρ) (t₂.eval ρ)
  | .klor t₁ t₂ => Kleene.klor (t₁.eval ρ) (t₂.eval ρ)

mutual
/-- Evaluates a `SpecIntTerm` in `SpecEnv`, interpreting `floorLog2Abs r` as `Int.log 2 |r|`. -/
@[simp] noncomputable def SpecIntTerm.eval (ρ : SpecEnv) : SpecIntTerm → ℤ
  | .var k => ρ.intVar k
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval ρ + t₂.eval ρ
  | .sub t₁ t₂ => t₁.eval ρ - t₂.eval ρ
  | .neg t => -(t.eval ρ)
  | .floorLog2Abs r => Int.log 2 |r.eval ρ|

/-- Evaluates a `SpecRealTerm` in `SpecEnv`. -/
@[simp] noncomputable def SpecRealTerm.eval (ρ : SpecEnv) : SpecRealTerm → ℝ
  | .var k => ρ.realVar k
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval ρ + t₂.eval ρ
  | .sub t₁ t₂ => t₁.eval ρ - t₂.eval ρ
  | .mul t₁ t₂ => t₁.eval ρ * t₂.eval ρ
  | .neg t => -(t.eval ρ)
  | .iota t => iota (t.eval ρ)
end

/-- `SpecIntTerm` literal for a natural number `n`. -/
def SpecIntTerm.ofNat : ℕ → SpecIntTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 => .add (SpecIntTerm.ofNat (n + 1)) .one

/-- `SpecIntTerm` literal for an integer `z`. -/
def SpecIntTerm.ofInt : ℤ → SpecIntTerm
  | Int.ofNat n => SpecIntTerm.ofNat n
  | Int.negSucc n => .neg (SpecIntTerm.ofNat (n + 1))

@[simp] theorem SpecIntTerm.eval_ofNat (ρ : SpecEnv) (n : ℕ) :
    (SpecIntTerm.ofNat n).eval ρ = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [SpecIntTerm.ofNat, SpecIntTerm.eval, ih]
      push_cast; ring

@[simp] theorem SpecIntTerm.eval_ofInt (ρ : SpecEnv) (z : ℤ) :
    (SpecIntTerm.ofInt z).eval ρ = z := by
  cases z with
  | ofNat n => simp [SpecIntTerm.ofInt]
  | negSucc n => simp [SpecIntTerm.ofInt]; omega

/-- `SpecRealTerm` literal for a natural number `n`. -/
def SpecRealTerm.ofNat : ℕ → SpecRealTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 => .add (SpecRealTerm.ofNat (n + 1)) .one

@[simp] theorem SpecRealTerm.eval_ofNat (ρ : SpecEnv) (n : ℕ) :
    (SpecRealTerm.ofNat n).eval ρ = (n : ℝ) := by
  induction n with
  | zero => simp [SpecRealTerm.ofNat]
  | succ n ih =>
    cases n with
    | zero => simp [SpecRealTerm.ofNat]
    | succ m =>
      simp only [SpecRealTerm.ofNat, SpecRealTerm.eval, ih]
      push_cast; ring

/-- `SpecKleeneTerm` literal for a Kleene constant. -/
def SpecKleeneTerm.ofKleene : Kleene → SpecKleeneTerm
  | .ff => .ff
  | .uu => .uu
  | .tt => .tt

@[simp] theorem SpecKleeneTerm.eval_ofKleene (ρ : SpecEnv) (k : Kleene) :
    (SpecKleeneTerm.ofKleene k).eval ρ = k := by
  cases k <;> rfl

/-- Specification term matching an `ERC` input type `τ : InputTy` (with fixed-length arrays
represented as `n` real terms, matching `lmcs_final.tex` line 2569). -/
abbrev SpecInputTerm : InputTy → Type
  | .int => SpecIntTerm
  | .real => SpecRealTerm
  | .realArr n => Fin n.val → SpecRealTerm

/-- Evaluates a `SpecInputTerm τ` to `τ.Val`. -/
noncomputable def SpecInputTerm.eval (ρ : SpecEnv) : {τ : InputTy} → SpecInputTerm τ → τ.Val
  | .int, t => SpecIntTerm.eval ρ t
  | .real, t => SpecRealTerm.eval ρ t
  | .realArr _, ts => fun i ↦ SpecRealTerm.eval ρ (ts i)

/-- Tuple of specification terms matching a signature input list `tys : List InputTy`. -/
abbrev SpecInputArgs : List InputTy → Type
  | [] => PUnit
  | τ :: rest => SpecInputTerm τ × SpecInputArgs rest

/-- Evaluates a `SpecInputArgs tys` to `TupleVal tys`. -/
noncomputable def SpecInputArgs.eval (ρ : SpecEnv) :
    {tys : List InputTy} → SpecInputArgs tys → TupleVal tys
  | [], _ => PUnit.unit
  | _ :: _, (a, rest) => (SpecInputTerm.eval ρ a, SpecInputArgs.eval ρ rest)

/-- Three-sorted first-order specification formulas `L(F, G)` over `S(F, G)`
(`Definitions 6.1 & 6.3`, `lmcs_final.tex` lines 2435–2553). -/
inductive SpecFormula (sig : ExtSig) : Type
  | kleeneEq : SpecKleeneTerm → SpecKleeneTerm → SpecFormula sig
  | intEq : SpecIntTerm → SpecIntTerm → SpecFormula sig
  | intLe : SpecIntTerm → SpecIntTerm → SpecFormula sig
  | divMult : ℕ → SpecIntTerm → SpecFormula sig
  | realEq : SpecRealTerm → SpecRealTerm → SpecFormula sig
  | realLt : SpecRealTerm → SpecRealTerm → SpecFormula sig
  | graphF : (f : Fin sig.numF) → SpecInputArgs (sig.fArity f) → SpecRealTerm → SpecFormula sig
  | graphG : (g : Fin sig.numG) → SpecInputArgs (sig.gArity g) → SpecIntTerm → SpecFormula sig
  | not : SpecFormula sig → SpecFormula sig
  | and : SpecFormula sig → SpecFormula sig → SpecFormula sig
  | existsKleene : ℕ → SpecFormula sig → SpecFormula sig
  | existsInt : ℕ → SpecFormula sig → SpecFormula sig
  | existsReal : ℕ → SpecFormula sig → SpecFormula sig

/-- Tarski satisfaction of `SpecFormula sig` in `S(F, G)` under `I : ExtInterp sig`
(`Definitions 6.1 & 6.3`). -/
@[simp] noncomputable def SpecFormula.eval {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) :
    SpecFormula sig → Prop
  | .kleeneEq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .intEq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .intLe t₁ t₂ => t₁.eval ρ ≤ t₂.eval ρ
  | .divMult k t => (k : ℤ) ∣ t.eval ρ
  | .realEq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .realLt t₁ t₂ => t₁.eval ρ < t₂.eval ρ
  | .graphF f args y => I.evalF f (SpecInputArgs.eval ρ args) = .val (y.eval ρ)
  | .graphG g args y =>
      Flat.bot ∉ I.evalG g (SpecInputArgs.eval ρ args) ∧
      Flat.val (y.eval ρ) ∈ I.evalG g (SpecInputArgs.eval ρ args)
  | .not φ => ¬ φ.eval I ρ
  | .and φ ψ => φ.eval I ρ ∧ ψ.eval I ρ
  | .existsKleene k φ => ∃ b : Kleene, φ.eval I (ρ.setKleene k b)
  | .existsInt k φ => ∃ z : ℤ, φ.eval I (ρ.setInt k z)
  | .existsReal k φ => ∃ r : ℝ, φ.eval I (ρ.setReal k r)

/-- Derived truth constant `⊤` on `SpecFormula sig`. -/
def SpecFormula.truth {sig : ExtSig} : SpecFormula sig := .intEq .zero .zero
/-- Derived falsum constant `⊥` on `SpecFormula sig`. -/
def SpecFormula.falsum {sig : ExtSig} : SpecFormula sig := .not .truth
/-- Derived disjunction `φ ∨ ψ` on `SpecFormula sig`. -/
def SpecFormula.or {sig : ExtSig} (φ ψ : SpecFormula sig) : SpecFormula sig :=
  .not (.and (.not φ) (.not ψ))
/-- Derived implication `φ → ψ` on `SpecFormula sig`. -/
def SpecFormula.imp {sig : ExtSig} (φ ψ : SpecFormula sig) : SpecFormula sig :=
  .or (.not φ) ψ
/-- Derived biconditional `φ ↔ ψ` on `SpecFormula sig`. -/
def SpecFormula.iff {sig : ExtSig} (φ ψ : SpecFormula sig) : SpecFormula sig :=
  .and (.imp φ ψ) (.imp ψ φ)
/-- Derived universal Kleene quantifier `∀ k : 𝕂, φ` on `SpecFormula sig`. -/
def SpecFormula.forallKleene {sig : ExtSig} (k : ℕ) (φ : SpecFormula sig) : SpecFormula sig :=
  .not (.existsKleene k (.not φ))
/-- Derived universal integer quantifier `∀ k : ℤ, φ` on `SpecFormula sig`. -/
def SpecFormula.forallInt {sig : ExtSig} (k : ℕ) (φ : SpecFormula sig) : SpecFormula sig :=
  .not (.existsInt k (.not φ))
/-- Derived universal real quantifier `∀ k : ℝ, φ` on `SpecFormula sig`. -/
def SpecFormula.forallReal {sig : ExtSig} (k : ℕ) (φ : SpecFormula sig) : SpecFormula sig :=
  .not (.existsReal k (.not φ))
/-- Derived non-strict real inequality `t₁ ≤ t₂` on `SpecFormula sig`. -/
def SpecFormula.realLe {sig : ExtSig} (t₁ t₂ : SpecRealTerm) : SpecFormula sig :=
  .not (.realLt t₂ t₁)
/-- Derived strict integer inequality `t₁ < t₂` on `SpecFormula sig`. -/
def SpecFormula.intLt {sig : ExtSig} (t₁ t₂ : SpecIntTerm) : SpecFormula sig :=
  .not (.intLe t₂ t₁)

@[simp] theorem SpecFormula.eval_truth {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) :
    (SpecFormula.truth : SpecFormula sig).eval I ρ ↔ True := by simp [SpecFormula.truth]
@[simp] theorem SpecFormula.eval_falsum {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) :
    (SpecFormula.falsum : SpecFormula sig).eval I ρ ↔ False := by simp [SpecFormula.falsum]
@[simp] theorem SpecFormula.eval_or {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (φ ψ : SpecFormula sig) : (φ.or ψ).eval I ρ ↔ φ.eval I ρ ∨ ψ.eval I ρ := by
  simp [SpecFormula.or]; tauto
@[simp] theorem SpecFormula.eval_imp {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (φ ψ : SpecFormula sig) : (φ.imp ψ).eval I ρ ↔ (φ.eval I ρ → ψ.eval I ρ) := by
  simp [SpecFormula.imp]; tauto
@[simp] theorem SpecFormula.eval_iff {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (φ ψ : SpecFormula sig) : (φ.iff ψ).eval I ρ ↔ (φ.eval I ρ ↔ ψ.eval I ρ) := by
  simp [SpecFormula.iff]; tauto
@[simp] theorem SpecFormula.eval_forallKleene {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.forallKleene k φ).eval I ρ ↔ ∀ b : Kleene, φ.eval I (ρ.setKleene k b) := by
  simp [SpecFormula.forallKleene]
@[simp] theorem SpecFormula.eval_forallInt {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.forallInt k φ).eval I ρ ↔ ∀ z : ℤ, φ.eval I (ρ.setInt k z) := by
  simp [SpecFormula.forallInt]
@[simp] theorem SpecFormula.eval_forallReal {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.forallReal k φ).eval I ρ ↔ ∀ r : ℝ, φ.eval I (ρ.setReal k r) := by
  simp [SpecFormula.forallReal]
@[simp] theorem SpecFormula.eval_realLe {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecRealTerm) : (SpecFormula.realLe t₁ t₂).eval I ρ ↔ t₁.eval ρ ≤ t₂.eval ρ := by
  simp [SpecFormula.realLe]
@[simp] theorem SpecFormula.eval_intLt {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecIntTerm) : (SpecFormula.intLt t₁ t₂).eval I ρ ↔ t₁.eval ρ < t₂.eval ρ := by
  simp [SpecFormula.intLt]

/-- Conjunction over a `Fin n`-indexed family of `SpecFormula sig`. -/
def SpecFormula.finAnd {sig : ExtSig} : {n : ℕ} → (Fin n → SpecFormula sig) → SpecFormula sig
  | 0, _ => .truth
  | _ + 1, fs => .and (fs 0) (SpecFormula.finAnd (fun i ↦ fs i.succ))

/-- Disjunction over a `Fin n`-indexed family of `SpecFormula sig`. -/
def SpecFormula.finOr {sig : ExtSig} : {n : ℕ} → (Fin n → SpecFormula sig) → SpecFormula sig
  | 0, _ => .falsum
  | _ + 1, fs => .or (fs 0) (SpecFormula.finOr (fun i ↦ fs i.succ))

theorem SpecFormula.eval_finAnd {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) :
    ∀ {n : ℕ} (fs : Fin n → SpecFormula sig),
      (SpecFormula.finAnd fs).eval I ρ ↔ ∀ i : Fin n, (fs i).eval I ρ
  | 0, _ => by simp [SpecFormula.finAnd]
  | _ + 1, fs => by
    simp only [SpecFormula.finAnd, SpecFormula.eval, eval_finAnd I ρ, Fin.forall_fin_succ]

theorem SpecFormula.eval_finOr {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) :
    ∀ {n : ℕ} (fs : Fin n → SpecFormula sig),
      (SpecFormula.finOr fs).eval I ρ ↔ ∃ i : Fin n, (fs i).eval I ρ
  | 0, _ => by simp [SpecFormula.finOr]
  | _ + 1, fs => by
    simp only [SpecFormula.finOr, SpecFormula.eval_or, eval_finOr I ρ, Fin.exists_fin_succ]

/-! ### 2. Free Variables, Bounds, and Capture-Free Renaming -/

/-- Free Kleene variables of a `SpecKleeneTerm`. -/
def SpecKleeneTerm.freeVars : SpecKleeneTerm → List ℕ
  | .var k => [k]
  | .ff | .uu | .tt => []
  | .kneg t => t.freeVars
  | .kland t₁ t₂ | .klor t₁ t₂ => t₁.freeVars ++ t₂.freeVars

mutual
/-- Pair `(freeIntVars, freeRealVars)` of a `SpecIntTerm`. -/
def SpecIntTerm.freeVars : SpecIntTerm → List ℕ × List ℕ
  | .var k => ([k], [])
  | .zero | .one => ([], [])
  | .add t₁ t₂ | .sub t₁ t₂ => (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2)
  | .neg t => t.freeVars
  | .floorLog2Abs r => r.freeVars

/-- Pair `(freeIntVars, freeRealVars)` of a `SpecRealTerm`. -/
def SpecRealTerm.freeVars : SpecRealTerm → List ℕ × List ℕ
  | .var k => ([], [k])
  | .zero | .one => ([], [])
  | .add t₁ t₂ | .sub t₁ t₂ | .mul t₁ t₂ =>
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2)
  | .neg t => t.freeVars
  | .iota t => t.freeVars
end

/-- Pair `(freeIntVars, freeRealVars)` of a `SpecInputTerm`. -/
def SpecInputTerm.freeVars : {τ : InputTy} → SpecInputTerm τ → List ℕ × List ℕ
  | .int, t => SpecIntTerm.freeVars t
  | .real, t => SpecRealTerm.freeVars t
  | .realArr n, ts =>
      (List.finRange n.val).foldr
        (fun i acc ↦
          ((SpecRealTerm.freeVars (ts i)).1 ++ acc.1, (SpecRealTerm.freeVars (ts i)).2 ++ acc.2))
        ([], [])

/-- Pair `(freeIntVars, freeRealVars)` of a `SpecInputArgs`. -/
def SpecInputArgs.freeVars : {tys : List InputTy} → SpecInputArgs tys → List ℕ × List ℕ
  | [], _ => ([], [])
  | _ :: _, (a, rest) =>
      ((SpecInputTerm.freeVars a).1 ++ (SpecInputArgs.freeVars rest).1,
       (SpecInputTerm.freeVars a).2 ++ (SpecInputArgs.freeVars rest).2)

/-- Triple `(freeIntVars, freeRealVars, freeKleeneVars)` of a `SpecFormula sig`. -/
def SpecFormula.freeVars {sig : ExtSig} : SpecFormula sig → List ℕ × List ℕ × List ℕ
  | .kleeneEq t₁ t₂ => ([], [], t₁.freeVars ++ t₂.freeVars)
  | .intEq t₁ t₂ | .intLe t₁ t₂ =>
    (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2, [])
  | .divMult _ t => (t.freeVars.1, t.freeVars.2, [])
  | .realEq t₁ t₂ | .realLt t₁ t₂ =>
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2, [])
  | .graphF _ args y =>
      ((SpecInputArgs.freeVars args).1 ++ y.freeVars.1,
       (SpecInputArgs.freeVars args).2 ++ y.freeVars.2, [])
  | .graphG _ args y =>
      ((SpecInputArgs.freeVars args).1 ++ y.freeVars.1,
       (SpecInputArgs.freeVars args).2 ++ y.freeVars.2, [])
  | .not φ => φ.freeVars
  | .and φ ψ =>
      (φ.freeVars.1 ++ ψ.freeVars.1, φ.freeVars.2.1 ++ ψ.freeVars.2.1,
       φ.freeVars.2.2 ++ ψ.freeVars.2.2)
  | .existsKleene k φ => (φ.freeVars.1, φ.freeVars.2.1, removeVar k φ.freeVars.2.2)
  | .existsInt k φ => (removeVar k φ.freeVars.1, φ.freeVars.2.1, φ.freeVars.2.2)
  | .existsReal k φ => (φ.freeVars.1, removeVar k φ.freeVars.2.1, φ.freeVars.2.2)

/-- Syntactic closedness check on `SpecFormula sig`. -/
def SpecFormula.IsClosed {sig : ExtSig} (φ : SpecFormula sig) : Bool :=
  φ.freeVars.1.isEmpty && φ.freeVars.2.1.isEmpty && φ.freeVars.2.2.isEmpty

theorem SpecKleeneTerm.eval_congr_of_freeVars {t : SpecKleeneTerm} {ρ₁ ρ₂ : SpecEnv}
    (hk : ∀ k ∈ t.freeVars, ρ₁.kleeneVar k = ρ₂.kleeneVar k) :
    t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | var k => exact hk k (List.mem_singleton_self k)
  | ff | uu | tt => rfl
  | kneg _ ih => simp [SpecKleeneTerm.eval, ih hk]
  | kland _ _ ih₁ ih₂ | klor _ _ ih₁ ih₂ =>
    simp only [SpecKleeneTerm.freeVars, List.mem_append] at hk
    simp [SpecKleeneTerm.eval, ih₁ fun k h ↦ hk k (Or.inl h), ih₂ fun k h ↦ hk k (Or.inr h)]

mutual
theorem SpecIntTerm.eval_congr_of_freeVars {ρ₁ ρ₂ : SpecEnv} :
    ∀ {t : SpecIntTerm},
      (∀ k ∈ t.freeVars.1, ρ₁.intVar k = ρ₂.intVar k) →
      (∀ k ∈ t.freeVars.2, ρ₁.realVar k = ρ₂.realVar k) →
      t.eval ρ₁ = t.eval ρ₂
  | .var k, hi, _ => hi k (List.mem_singleton_self k)
  | .zero, _, _ => rfl
  | .one, _, _ => rfl
  | .add t₁ t₂, hi, hr => by
    simp only [SpecIntTerm.freeVars, List.mem_append] at hi hr
    simp [SpecIntTerm.eval,
      SpecIntTerm.eval_congr_of_freeVars (t := t₁)
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecIntTerm.eval_congr_of_freeVars (t := t₂)
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | .sub t₁ t₂, hi, hr => by
    simp only [SpecIntTerm.freeVars, List.mem_append] at hi hr
    simp [SpecIntTerm.eval,
      SpecIntTerm.eval_congr_of_freeVars (t := t₁)
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecIntTerm.eval_congr_of_freeVars (t := t₂)
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | .neg t, hi, hr => by
    simp [SpecIntTerm.eval, SpecIntTerm.eval_congr_of_freeVars (t := t) hi hr]
  | .floorLog2Abs r, hi, hr => by
    simp [SpecIntTerm.eval, SpecRealTerm.eval_congr_of_freeVars (r := r) hi hr]

theorem SpecRealTerm.eval_congr_of_freeVars {ρ₁ ρ₂ : SpecEnv} :
    ∀ {r : SpecRealTerm},
      (∀ k ∈ r.freeVars.1, ρ₁.intVar k = ρ₂.intVar k) →
      (∀ k ∈ r.freeVars.2, ρ₁.realVar k = ρ₂.realVar k) →
      r.eval ρ₁ = r.eval ρ₂
  | .var k, _, hr => hr k (List.mem_singleton_self k)
  | .zero, _, _ => rfl
  | .one, _, _ => rfl
  | .add r₁ r₂, hi, hr => by
    simp only [SpecRealTerm.freeVars, List.mem_append] at hi hr
    simp [SpecRealTerm.eval,
      SpecRealTerm.eval_congr_of_freeVars (r := r₁)
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecRealTerm.eval_congr_of_freeVars (r := r₂)
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | .sub r₁ r₂, hi, hr => by
    simp only [SpecRealTerm.freeVars, List.mem_append] at hi hr
    simp [SpecRealTerm.eval,
      SpecRealTerm.eval_congr_of_freeVars (r := r₁)
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecRealTerm.eval_congr_of_freeVars (r := r₂)
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | .mul r₁ r₂, hi, hr => by
    simp only [SpecRealTerm.freeVars, List.mem_append] at hi hr
    simp [SpecRealTerm.eval,
      SpecRealTerm.eval_congr_of_freeVars (r := r₁)
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecRealTerm.eval_congr_of_freeVars (r := r₂)
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | .neg r, hi, hr => by
    simp [SpecRealTerm.eval, SpecRealTerm.eval_congr_of_freeVars (r := r) hi hr]
  | .iota t, hi, hr => by
    simp [SpecRealTerm.eval, SpecIntTerm.eval_congr_of_freeVars (t := t) hi hr]
end

private lemma foldr_pair_mem {α : Type*} (l : List α) (f : α → List ℕ × List ℕ) :
    ∀ x, (x ∈ (l.foldr (fun i acc ↦ ((f i).1 ++ acc.1, (f i).2 ++ acc.2)) ([], [])).1 ↔
        ∃ i ∈ l, x ∈ (f i).1) ∧
      (x ∈ (l.foldr (fun i acc ↦ ((f i).1 ++ acc.1, (f i).2 ++ acc.2)) ([], [])).2 ↔
        ∃ i ∈ l, x ∈ (f i).2) := by
  induction l with
  | nil => intro x; simp
  | cons a s ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih x
    simp only [List.foldr_cons, List.mem_append, List.mem_cons, h1, h2]
    exact ⟨⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩),
      fun ⟨i, hi, hx⟩ ↦ hi.elim (fun hia ↦ Or.inl (hia ▸ hx)) (fun his ↦ Or.inr ⟨i, his, hx⟩)⟩,
      ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩),
      fun ⟨i, hi, hx⟩ ↦ hi.elim (fun hia ↦ Or.inl (hia ▸ hx)) (fun his ↦ Or.inr ⟨i, his, hx⟩)⟩⟩

theorem SpecInputTerm.eval_congr_of_freeVars {τ : InputTy} {a : SpecInputTerm τ} {ρ₁ ρ₂ : SpecEnv}
    (hi : ∀ k ∈ (SpecInputTerm.freeVars a).1, ρ₁.intVar k = ρ₂.intVar k)
    (hr : ∀ k ∈ (SpecInputTerm.freeVars a).2, ρ₁.realVar k = ρ₂.realVar k) :
    SpecInputTerm.eval ρ₁ a = SpecInputTerm.eval ρ₂ a := by
  cases τ with
  | int => exact SpecIntTerm.eval_congr_of_freeVars hi hr
  | real => exact SpecRealTerm.eval_congr_of_freeVars hi hr
  | realArr n =>
    funext i
    refine SpecRealTerm.eval_congr_of_freeVars (fun k hk ↦ hi k ?_) (fun k hk ↦ hr k ?_)
    · exact (foldr_pair_mem (List.finRange n.val) (fun j ↦ (a j).freeVars) k).1.mpr
        ⟨i, List.mem_finRange i, hk⟩
    · exact (foldr_pair_mem (List.finRange n.val) (fun j ↦ (a j).freeVars) k).2.mpr
        ⟨i, List.mem_finRange i, hk⟩

theorem SpecInputArgs.eval_congr_of_freeVars {tys : List InputTy} {args : SpecInputArgs tys}
    {ρ₁ ρ₂ : SpecEnv}
    (hi : ∀ k ∈ (SpecInputArgs.freeVars args).1, ρ₁.intVar k = ρ₂.intVar k)
    (hr : ∀ k ∈ (SpecInputArgs.freeVars args).2, ρ₁.realVar k = ρ₂.realVar k) :
    SpecInputArgs.eval ρ₁ args = SpecInputArgs.eval ρ₂ args := by
  induction tys with
  | nil => rfl
  | cons τ rest ih =>
    rcases args with ⟨a, as⟩
    simp only [SpecInputArgs.freeVars, List.mem_append] at hi hr
    exact Prod.ext
      (SpecInputTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)))
      (ih (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h)))

theorem SpecFormula.eval_congr_of_freeVars {sig : ExtSig} {I : ExtInterp sig}
    {φ : SpecFormula sig} {ρ₁ ρ₂ : SpecEnv}
    (hi : ∀ k ∈ φ.freeVars.1, ρ₁.intVar k = ρ₂.intVar k)
    (hr : ∀ k ∈ φ.freeVars.2.1, ρ₁.realVar k = ρ₂.realVar k)
    (hk : ∀ k ∈ φ.freeVars.2.2, ρ₁.kleeneVar k = ρ₂.kleeneVar k) :
    φ.eval I ρ₁ ↔ φ.eval I ρ₂ := by
  induction φ generalizing ρ₁ ρ₂ with
  | kleeneEq t₁ t₂ =>
    simp only [SpecFormula.freeVars, List.mem_append] at hk
    simp [SpecFormula.eval,
      SpecKleeneTerm.eval_congr_of_freeVars fun k h ↦ hk k (Or.inl h),
      SpecKleeneTerm.eval_congr_of_freeVars fun k h ↦ hk k (Or.inr h)]
  | intEq t₁ t₂ | intLe t₁ t₂ =>
    simp only [SpecFormula.freeVars, List.mem_append] at hi hr
    simp [SpecFormula.eval,
      SpecIntTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecIntTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | divMult k t =>
    simp [SpecFormula.eval, SpecIntTerm.eval_congr_of_freeVars hi hr]
  | realEq t₁ t₂ | realLt t₁ t₂ =>
    simp only [SpecFormula.freeVars, List.mem_append] at hi hr
    simp [SpecFormula.eval,
      SpecRealTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecRealTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | graphF f args y =>
    simp only [SpecFormula.freeVars, List.mem_append] at hi hr
    simp [SpecFormula.eval,
      SpecInputArgs.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecRealTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | graphG g args y =>
    simp only [SpecFormula.freeVars, List.mem_append] at hi hr
    simp [SpecFormula.eval,
      SpecInputArgs.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)),
      SpecIntTerm.eval_congr_of_freeVars (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h))]
  | not _ ih => exact not_congr (ih hi hr hk)
  | and _ _ ih₁ ih₂ =>
    simp only [SpecFormula.freeVars, List.mem_append] at hi hr hk
    exact and_congr
      (ih₁ (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)) (fun k h ↦ hk k (Or.inl h)))
      (ih₂ (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h)) (fun k h ↦ hk k (Or.inr h)))
  | existsKleene k _ ih =>
    simp only [SpecFormula.freeVars, mem_removeVar_iff] at hi hr hk
    refine exists_congr fun b ↦ ih hi hr fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, hk j ⟨hj, hjk⟩]
  | existsInt k _ ih =>
    simp only [SpecFormula.freeVars, mem_removeVar_iff] at hi hr hk
    refine exists_congr fun z ↦ ih (fun j hj ↦ ?_) hr hk
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, hi j ⟨hj, hjk⟩]
  | existsReal k _ ih =>
    simp only [SpecFormula.freeVars, mem_removeVar_iff] at hi hr hk
    refine exists_congr fun r ↦ ih hi (fun j hj ↦ ?_) hk
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, hr j ⟨hj, hjk⟩]

theorem SpecFormula.eval_iff_forall_of_isClosed {sig : ExtSig} {I : ExtInterp sig}
    {φ : SpecFormula sig} (hcl : φ.IsClosed = true) :
    (∀ ρ : SpecEnv, φ.eval I ρ) ↔ φ.eval I zeroSpecEnv := by
  simp only [SpecFormula.IsClosed, Bool.and_eq_true, List.isEmpty_iff] at hcl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcl
  refine ⟨fun h ↦ h zeroSpecEnv, fun h0 ρ ↦ ?_⟩
  exact (SpecFormula.eval_congr_of_freeVars
    (fun k hk ↦ by simp [h1] at hk)
    (fun k hk ↦ by simp [h2] at hk)
    (fun k hk ↦ by simp [h3] at hk)).mpr h0

/-! ### 3. Synchronizing `State Γ` with `SpecEnv` and Free-Variable Scoping -/

/-- Canonical real-variable index representing `x` (scalar `.real`: `i = 0`) or `x[i]`
(`.realArr n`: `i < n`) in `SpecEnv.realVar`. -/
def arrSlot (x : Var) (i : ℕ) : ℕ := Nat.pair x i

theorem arrSlot_inj {x₁ x₂ i₁ i₂ : ℕ} (h : arrSlot x₁ i₁ = arrSlot x₂ i₂) :
    x₁ = x₂ ∧ i₁ = i₂ := by
  have := congrArg Nat.unpair h
  simpa [arrSlot] using this

/-- `SpecEnv` agrees with typed program state `σ : State Γ` on every variable in `Γ`:
integer `x` at `intVar x`, Kleene `x` at `kleeneVar x`, scalar real `x` at `realVar (arrSlot x 0)`,
and array `x : .realArr n` at `realVar (arrSlot x i)` for `i < n`. -/
def EnvAgreesWithState {Γ : Ctx} (σ : State Γ) (ρ : SpecEnv) : Prop :=
  (∀ {x : Var} (hx : Γ.lookup x = some .int), ρ.intVar x = σ.getVar hx) ∧
  (∀ {x : Var} (hx : Γ.lookup x = some .kleene), ρ.kleeneVar x = σ.getVar hx) ∧
  (∀ {x : Var} (hx : Γ.lookup x = some .real), ρ.realVar (arrSlot x 0) = σ.getVar hx) ∧
  (∀ {x : Var} {n : ℕ+} (hx : Γ.lookup x = some (.realArr n)) (i : Fin n.val),
    ρ.realVar (arrSlot x i.val) = σ.getVar hx i)

/-- Canonical `SpecEnv` extracted from a typed state `σ : State Γ`. -/
noncomputable def State.toSpecEnv {Γ : Ctx} (σ : State Γ) : SpecEnv where
  intVar x := match h : Γ.lookup x with
    | some .int => σ.getVar h
    | _ => 0
  realVar k := match h : Γ.lookup k.unpair.1 with
    | some .real => if k.unpair.2 = 0 then σ.getVar h else 0
    | some (.realArr n) => if hi : k.unpair.2 < n.val then σ.getVar h ⟨k.unpair.2, hi⟩ else 0
    | _ => 0
  kleeneVar x := match h : Γ.lookup x with
    | some .kleene => σ.getVar h
    | _ => .ff

theorem envAgreesWithState_toSpecEnv {Γ : Ctx} (σ : State Γ) :
    EnvAgreesWithState σ σ.toSpecEnv := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun {x n} hx i ↦ ?_⟩
  · dsimp only [State.toSpecEnv]; split <;> simp_all
  · dsimp only [State.toSpecEnv]; split <;> simp_all
  · simp only [State.toSpecEnv, arrSlot]
    split
    · simp [Nat.unpair_pair]
    · rename_i h; exfalso; have h' := h; simp [Nat.unpair_pair, hx] at h'
    · rename_i h₁ _; exact absurd (by simpa [Nat.unpair_pair] using hx) h₁
  · simp only [State.toSpecEnv, arrSlot]
    split
    · rename_i h; exfalso; have h' := h; simp [Nat.unpair_pair, hx] at h'
    · rename_i m h
      have h' : n = m := by simpa [Nat.unpair_pair, hx] using h
      subst h'; simp only [Nat.unpair_pair, i.isLt, ↓reduceDIte]
      generalize heq : (Nat.unpair (Nat.pair x i.val)).1 = y at h
      rw [Nat.unpair_pair] at heq; subst heq; rfl
    · rename_i _ h₂; exact absurd (by simpa [Nat.unpair_pair] using hx) (h₂ _)

/-- Upper bound strictly exceeding every integer, Kleene, and real-slot index used by `Γ`. -/
def ctxSpecBound : Ctx → ℕ
  | [] => 1
  | (x, .realArr n) :: rest => max (arrSlot x n.val + 1) (max (x + 1) (ctxSpecBound rest))
  | (x, _) :: rest => max (arrSlot x 1 + 1) (max (x + 1) (ctxSpecBound rest))

theorem lt_ctxSpecBound_of_lookup {Γ : Ctx} {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) :
    x < ctxSpecBound Γ ∧
    (τ = .real → arrSlot x 0 < ctxSpecBound Γ) ∧
    (∀ n : ℕ+, τ = .realArr n → ∀ i : Fin n.val, arrSlot x i.val < ctxSpecBound Γ) := by
  induction Γ with
  | nil => simp [Ctx.lookup_nil] at hx
  | cons hd tl ih =>
    rcases hd with ⟨y, σy⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [Ctx.lookup_cons, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      cases σy with
      | int | kleene =>
        refine ⟨?_, (fun h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
        exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans (le_max_left _ _) (le_max_right _ _))
      | real =>
        refine ⟨?_, fun _ ↦ ?_, (fun _ h ↦ nomatch h)⟩
        · exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hlt : arrSlot x 0 < arrSlot x 1 := Nat.pair_lt_pair_right x (by omega : 0 < 1)
          exact lt_of_lt_of_le (Nat.lt_succ_of_lt hlt) (le_max_left _ _)
      | realArr n =>
        refine ⟨?_, (fun h ↦ nomatch h), fun m hm i ↦ ?_⟩
        · exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans (le_max_left _ _) (le_max_right _ _))
        · cases hm
          have hlt : arrSlot x i.val < arrSlot x n.val := Nat.pair_lt_pair_right x i.isLt
          exact lt_of_lt_of_le (Nat.lt_succ_of_lt hlt) (le_max_left _ _)
    · simp only [Ctx.lookup_cons, hxy, ↓reduceIte] at hx
      obtain ⟨h1, h2, h3⟩ := ih hx
      have hsub : ctxSpecBound tl ≤ ctxSpecBound ((y, σy) :: tl) := by
        cases σy <;> simp only [ctxSpecBound] <;> omega
      exact ⟨lt_of_lt_of_le h1 hsub, fun h ↦ lt_of_lt_of_le (h2 h) hsub,
        fun n hn i ↦ lt_of_lt_of_le (h3 n hn i) hsub⟩

theorem envAgreesWithState_setInt_fresh {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {k : ℕ} (hk : ctxSpecBound Γ ≤ k) (z : ℤ) :
    EnvAgreesWithState σ (ρ.setInt k z) := by
  refine ⟨fun hx ↦ ?_, hag.2.1, hag.2.2.1, hag.2.2.2⟩
  have hne : _ ≠ k := ne_of_lt (lt_of_lt_of_le (lt_ctxSpecBound_of_lookup hx).1 hk)
  simp [Function.update_of_ne hne, hag.1 hx]

theorem envAgreesWithState_setKleene_fresh {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {k : ℕ} (hk : ctxSpecBound Γ ≤ k) (b : Kleene) :
    EnvAgreesWithState σ (ρ.setKleene k b) := by
  refine ⟨hag.1, fun hx ↦ ?_, hag.2.2.1, hag.2.2.2⟩
  have hne : _ ≠ k := ne_of_lt (lt_of_lt_of_le (lt_ctxSpecBound_of_lookup hx).1 hk)
  simp [Function.update_of_ne hne, hag.2.1 hx]

theorem envAgreesWithState_setReal_fresh {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {k : ℕ} (hk : ctxSpecBound Γ ≤ k) (r : ℝ) :
    EnvAgreesWithState σ (ρ.setReal k r) := by
  refine ⟨hag.1, hag.2.1, fun hx ↦ ?_, fun hx i ↦ ?_⟩
  · have hne : arrSlot _ 0 ≠ k :=
    ne_of_lt (lt_of_lt_of_le ((lt_ctxSpecBound_of_lookup hx).2.1 rfl) hk)
    simp [Function.update_of_ne hne, hag.2.2.1 hx]
  · have hne : arrSlot _ i.val ≠ k :=
      ne_of_lt (lt_of_lt_of_le ((lt_ctxSpecBound_of_lookup hx).2.2 _ rfl i) hk)
    simp [Function.update_of_ne hne, hag.2.2.2 hx i]

/-- Free variables of `φ` are contained in the variable slots of context `Γ`
(`lmcs_final.tex` lines 2704–2705). -/
def SpecFormula.VarsInCtx {sig : ExtSig} (Γ : Ctx) (φ : SpecFormula sig) : Prop :=
  (∀ k ∈ φ.freeVars.1, Γ.lookup k = some .int) ∧
  (∀ k ∈ φ.freeVars.2.1,
    (∃ x : Var, Γ.lookup x = some .real ∧ k = arrSlot x 0) ∨
    (∃ (x : Var) (n : ℕ+) (i : Fin n.val), Γ.lookup x = some (.realArr n) ∧ k = arrSlot x i.val)) ∧
  (∀ k ∈ φ.freeVars.2.2, Γ.lookup k = some .kleene)

theorem SpecFormula.eval_congr_envAgrees {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    {φ : SpecFormula sig} (hvc : φ.VarsInCtx Γ) {σ : State Γ} {ρ₁ ρ₂ : SpecEnv}
    (h1 : EnvAgreesWithState σ ρ₁) (h2 : EnvAgreesWithState σ ρ₂) :
    φ.eval I ρ₁ ↔ φ.eval I ρ₂ := by
  refine SpecFormula.eval_congr_of_freeVars ?_ ?_ ?_
  · intro k hk; have hx := hvc.1 k hk; rw [h1.1 hx, h2.1 hx]
  · intro k hk
    rcases hvc.2.1 k hk with ⟨x, hx, rfl⟩ | ⟨x, n, i, hx, rfl⟩
    · rw [h1.2.2.1 hx, h2.2.2.1 hx]
    · rw [h1.2.2.2 hx i, h2.2.2.2 hx i]
  · intro k hk; have hx := hvc.2.2 k hk; rw [h1.2.1 hx, h2.2.1 hx]

theorem envAgreesWithState_restrictEq {Γ Γ' : Ctx} (h : ∃ Δ, Γ' = Γ ++ Δ)
    {σ : State Γ'} {ρ : SpecEnv} (hag : EnvAgreesWithState σ ρ) :
    EnvAgreesWithState (State.restrictEq h σ) ρ := by
  rcases h with ⟨Δ, rfl⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx i ↦ ?_⟩
  · rw [State.restrictEq_getVar ⟨Δ, rfl⟩ σ hx (Ctx.lookup_append_left hx)]
    exact hag.1 (Ctx.lookup_append_left hx)
  · rw [State.restrictEq_getVar ⟨Δ, rfl⟩ σ hx (Ctx.lookup_append_left hx)]
    exact hag.2.1 (Ctx.lookup_append_left hx)
  · rw [State.restrictEq_getVar ⟨Δ, rfl⟩ σ hx (Ctx.lookup_append_left hx)]
    exact hag.2.2.1 (Ctx.lookup_append_left hx)
  · rw [State.restrictEq_getVar ⟨Δ, rfl⟩ σ hx (Ctx.lookup_append_left hx)]
    exact hag.2.2.2 (Ctx.lookup_append_left hx) i

theorem zeroSpecEnv_intVar (k : ℕ) : zeroSpecEnv.intVar k = 0 := rfl
theorem zeroSpecEnv_realVar (k : ℕ) : zeroSpecEnv.realVar k = 0 := rfl
theorem zeroSpecEnv_kleeneVar (k : ℕ) : zeroSpecEnv.kleeneVar k = .ff := rfl

theorem SpecEnv.setInt_def (ρ : SpecEnv) (k : ℕ) (z : ℤ) :
    ρ.setInt k z = { ρ with intVar := Function.update ρ.intVar k z } := rfl
theorem SpecEnv.setReal_def (ρ : SpecEnv) (k : ℕ) (r : ℝ) :
    ρ.setReal k r = { ρ with realVar := Function.update ρ.realVar k r } := rfl
theorem SpecEnv.setKleene_def (ρ : SpecEnv) (k : ℕ) (b : Kleene) :
    ρ.setKleene k b = { ρ with kleeneVar := Function.update ρ.kleeneVar k b } := rfl

theorem arrSlot_def (x : Var) (i : ℕ) : arrSlot x i = Nat.pair x i := rfl
theorem SpecFormula.realLe_def {sig : ExtSig} (t₁ t₂ : SpecRealTerm) :
    (SpecFormula.realLe t₁ t₂ : SpecFormula sig) = .not (.realLt t₂ t₁) := rfl

theorem SpecKleeneTerm.eval_var (ρ : SpecEnv) (k : ℕ) :
    (SpecKleeneTerm.var k).eval ρ = ρ.kleeneVar k := rfl
theorem SpecKleeneTerm.eval_ff (ρ : SpecEnv) : SpecKleeneTerm.ff.eval ρ = .ff := rfl
theorem SpecKleeneTerm.eval_uu (ρ : SpecEnv) : SpecKleeneTerm.uu.eval ρ = .uu := rfl
theorem SpecKleeneTerm.eval_tt (ρ : SpecEnv) : SpecKleeneTerm.tt.eval ρ = .tt := rfl
theorem SpecKleeneTerm.eval_kneg (ρ : SpecEnv) (t : SpecKleeneTerm) :
    (SpecKleeneTerm.kneg t).eval ρ = Kleene.kneg (t.eval ρ) := rfl
theorem SpecKleeneTerm.eval_kland (ρ : SpecEnv) (t₁ t₂ : SpecKleeneTerm) :
    (SpecKleeneTerm.kland t₁ t₂).eval ρ = Kleene.kland (t₁.eval ρ) (t₂.eval ρ) := rfl
theorem SpecKleeneTerm.eval_klor (ρ : SpecEnv) (t₁ t₂ : SpecKleeneTerm) :
    (SpecKleeneTerm.klor t₁ t₂).eval ρ = Kleene.klor (t₁.eval ρ) (t₂.eval ρ) := rfl

theorem SpecKleeneTerm.ofKleene_ff : SpecKleeneTerm.ofKleene .ff = .ff := rfl
theorem SpecKleeneTerm.ofKleene_uu : SpecKleeneTerm.ofKleene .uu = .uu := rfl
theorem SpecKleeneTerm.ofKleene_tt : SpecKleeneTerm.ofKleene .tt = .tt := rfl

theorem SpecIntTerm.eval_var (ρ : SpecEnv) (k : ℕ) :
    (SpecIntTerm.var k).eval ρ = ρ.intVar k := rfl
theorem SpecIntTerm.eval_zero (ρ : SpecEnv) : SpecIntTerm.zero.eval ρ = 0 := rfl
theorem SpecIntTerm.eval_one (ρ : SpecEnv) : SpecIntTerm.one.eval ρ = 1 := rfl
theorem SpecIntTerm.eval_add (ρ : SpecEnv) (t₁ t₂ : SpecIntTerm) :
    (SpecIntTerm.add t₁ t₂).eval ρ = t₁.eval ρ + t₂.eval ρ := rfl
theorem SpecIntTerm.eval_sub (ρ : SpecEnv) (t₁ t₂ : SpecIntTerm) :
    (SpecIntTerm.sub t₁ t₂).eval ρ = t₁.eval ρ - t₂.eval ρ := rfl
theorem SpecIntTerm.eval_neg (ρ : SpecEnv) (t : SpecIntTerm) :
    (SpecIntTerm.neg t).eval ρ = -(t.eval ρ) := rfl
theorem SpecIntTerm.eval_floorLog2Abs (ρ : SpecEnv) (r : SpecRealTerm) :
    (SpecIntTerm.floorLog2Abs r).eval ρ = Int.log 2 |r.eval ρ| := rfl

theorem SpecIntTerm.ofNat_zero : SpecIntTerm.ofNat 0 = .zero := rfl
theorem SpecIntTerm.ofNat_one : SpecIntTerm.ofNat 1 = .one := rfl
theorem SpecIntTerm.ofNat_add_two (n : ℕ) :
    SpecIntTerm.ofNat (n + 2) = .add (SpecIntTerm.ofNat (n + 1)) .one := rfl

theorem SpecRealTerm.eval_var (ρ : SpecEnv) (k : ℕ) :
    (SpecRealTerm.var k).eval ρ = ρ.realVar k := rfl
theorem SpecRealTerm.eval_zero (ρ : SpecEnv) : SpecRealTerm.zero.eval ρ = 0 := rfl
theorem SpecRealTerm.eval_one (ρ : SpecEnv) : SpecRealTerm.one.eval ρ = 1 := rfl
theorem SpecRealTerm.eval_add (ρ : SpecEnv) (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.add t₁ t₂).eval ρ = t₁.eval ρ + t₂.eval ρ := rfl
theorem SpecRealTerm.eval_sub (ρ : SpecEnv) (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.sub t₁ t₂).eval ρ = t₁.eval ρ - t₂.eval ρ := rfl
theorem SpecRealTerm.eval_mul (ρ : SpecEnv) (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.mul t₁ t₂).eval ρ = t₁.eval ρ * t₂.eval ρ := rfl
theorem SpecRealTerm.eval_neg (ρ : SpecEnv) (t : SpecRealTerm) :
    (SpecRealTerm.neg t).eval ρ = -(t.eval ρ) := rfl
theorem SpecRealTerm.eval_iota (ρ : SpecEnv) (t : SpecIntTerm) :
    (SpecRealTerm.iota t).eval ρ = Papers.arxiv_1608_05787.iota (t.eval ρ) := rfl

theorem SpecInputArgs.eval_nil (ρ : SpecEnv) (u : SpecInputArgs []) :
    SpecInputArgs.eval ρ (tys := []) u = PUnit.unit := rfl
theorem SpecInputArgs.eval_cons (ρ : SpecEnv) {τ : InputTy} {tys : List InputTy}
    (a : SpecInputTerm τ) (rest : SpecInputArgs tys) :
    SpecInputArgs.eval ρ (tys := τ :: tys) (a, rest) =
      (SpecInputTerm.eval ρ a, SpecInputArgs.eval ρ rest) := rfl

theorem SpecFormula.eval_kleeneEq {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecKleeneTerm) :
    (SpecFormula.kleeneEq t₁ t₂ : SpecFormula sig).eval I ρ ↔ t₁.eval ρ = t₂.eval ρ := Iff.rfl
theorem SpecFormula.eval_intEq {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecIntTerm) :
    (SpecFormula.intEq t₁ t₂ : SpecFormula sig).eval I ρ ↔ t₁.eval ρ = t₂.eval ρ := Iff.rfl
theorem SpecFormula.eval_intLe {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecIntTerm) :
    (SpecFormula.intLe t₁ t₂ : SpecFormula sig).eval I ρ ↔ t₁.eval ρ ≤ t₂.eval ρ := Iff.rfl
theorem SpecFormula.eval_divMult {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (t : SpecIntTerm) :
    (SpecFormula.divMult k t : SpecFormula sig).eval I ρ ↔ (k : ℤ) ∣ t.eval ρ := Iff.rfl
theorem SpecFormula.eval_realEq {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecRealTerm) :
    (SpecFormula.realEq t₁ t₂ : SpecFormula sig).eval I ρ ↔ t₁.eval ρ = t₂.eval ρ := Iff.rfl
theorem SpecFormula.eval_realLt {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (t₁ t₂ : SpecRealTerm) :
    (SpecFormula.realLt t₁ t₂ : SpecFormula sig).eval I ρ ↔ t₁.eval ρ < t₂.eval ρ := Iff.rfl
theorem SpecFormula.eval_graphF {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (f : Fin sig.numF) (args : SpecInputArgs (sig.fArity f)) (y : SpecRealTerm) :
    (SpecFormula.graphF f args y).eval I ρ ↔
      I.evalF f (SpecInputArgs.eval ρ args) = .val (y.eval ρ) := Iff.rfl
theorem SpecFormula.eval_graphG {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (g : Fin sig.numG) (args : SpecInputArgs (sig.gArity g)) (y : SpecIntTerm) :
    (SpecFormula.graphG g args y).eval I ρ ↔
      Flat.bot ∉ I.evalG g (SpecInputArgs.eval ρ args) ∧
      Flat.val (y.eval ρ) ∈ I.evalG g (SpecInputArgs.eval ρ args) := Iff.rfl
theorem SpecFormula.eval_not {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (φ : SpecFormula sig) : (SpecFormula.not φ).eval I ρ ↔ ¬ φ.eval I ρ := Iff.rfl
theorem SpecFormula.eval_and {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (φ ψ : SpecFormula sig) : (SpecFormula.and φ ψ).eval I ρ ↔ φ.eval I ρ ∧ ψ.eval I ρ := Iff.rfl
theorem SpecFormula.eval_existsKleene {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.existsKleene k φ).eval I ρ ↔ ∃ b : Kleene, φ.eval I (ρ.setKleene k b) := Iff.rfl
theorem SpecFormula.eval_existsInt {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.existsInt k φ).eval I ρ ↔ ∃ z : ℤ, φ.eval I (ρ.setInt k z) := Iff.rfl
theorem SpecFormula.eval_existsReal {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.existsReal k φ).eval I ρ ↔ ∃ r : ℝ, φ.eval I (ρ.setReal k r) := Iff.rfl

theorem SpecKleeneTerm.freeVars_var (k : ℕ) : (SpecKleeneTerm.var k).freeVars = [k] := rfl
theorem SpecKleeneTerm.freeVars_ff : SpecKleeneTerm.ff.freeVars = [] := rfl
theorem SpecKleeneTerm.freeVars_uu : SpecKleeneTerm.uu.freeVars = [] := rfl
theorem SpecKleeneTerm.freeVars_tt : SpecKleeneTerm.tt.freeVars = [] := rfl
theorem SpecKleeneTerm.freeVars_kneg (t : SpecKleeneTerm) :
    (SpecKleeneTerm.kneg t).freeVars = t.freeVars := rfl
theorem SpecKleeneTerm.freeVars_kland (t₁ t₂ : SpecKleeneTerm) :
    (SpecKleeneTerm.kland t₁ t₂).freeVars = t₁.freeVars ++ t₂.freeVars := rfl
theorem SpecKleeneTerm.freeVars_klor (t₁ t₂ : SpecKleeneTerm) :
    (SpecKleeneTerm.klor t₁ t₂).freeVars = t₁.freeVars ++ t₂.freeVars := rfl

theorem SpecIntTerm.freeVars_var (k : ℕ) : (SpecIntTerm.var k).freeVars = ([k], []) := rfl
theorem SpecIntTerm.freeVars_zero : SpecIntTerm.zero.freeVars = ([], []) := rfl
theorem SpecIntTerm.freeVars_one : SpecIntTerm.one.freeVars = ([], []) := rfl
theorem SpecIntTerm.freeVars_add (t₁ t₂ : SpecIntTerm) :
    (SpecIntTerm.add t₁ t₂).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2) := rfl
theorem SpecIntTerm.freeVars_sub (t₁ t₂ : SpecIntTerm) :
    (SpecIntTerm.sub t₁ t₂).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2) := rfl
theorem SpecIntTerm.freeVars_neg (t : SpecIntTerm) :
    (SpecIntTerm.neg t).freeVars = t.freeVars := rfl
theorem SpecIntTerm.freeVars_floorLog2Abs (r : SpecRealTerm) :
    (SpecIntTerm.floorLog2Abs r).freeVars = r.freeVars := rfl

theorem SpecRealTerm.freeVars_var (k : ℕ) : (SpecRealTerm.var k).freeVars = ([], [k]) := rfl
theorem SpecRealTerm.freeVars_zero : SpecRealTerm.zero.freeVars = ([], []) := rfl
theorem SpecRealTerm.freeVars_one : SpecRealTerm.one.freeVars = ([], []) := rfl
theorem SpecRealTerm.freeVars_add (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.add t₁ t₂).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2) := rfl
theorem SpecRealTerm.freeVars_sub (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.sub t₁ t₂).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2) := rfl
theorem SpecRealTerm.freeVars_mul (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.mul t₁ t₂).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2) := rfl
theorem SpecRealTerm.freeVars_neg (t : SpecRealTerm) :
    (SpecRealTerm.neg t).freeVars = t.freeVars := rfl
theorem SpecRealTerm.freeVars_iota (t : SpecIntTerm) :
    (SpecRealTerm.iota t).freeVars = t.freeVars := rfl

theorem SpecInputTerm.freeVars_int (t : SpecIntTerm) :
    SpecInputTerm.freeVars (τ := .int) t = t.freeVars := rfl
theorem SpecInputTerm.freeVars_real (t : SpecRealTerm) :
    SpecInputTerm.freeVars (τ := .real) t = t.freeVars := rfl
theorem SpecInputTerm.freeVars_realArr (n : ℕ+) (ts : Fin n.val → SpecRealTerm) :
    SpecInputTerm.freeVars (τ := .realArr n) ts =
      (List.finRange n.val).foldr
        (fun i acc ↦
          ((SpecRealTerm.freeVars (ts i)).1 ++ acc.1,
           (SpecRealTerm.freeVars (ts i)).2 ++ acc.2))
        ([], []) := rfl

theorem SpecInputArgs.freeVars_nil (u : SpecInputArgs []) :
    SpecInputArgs.freeVars (tys := []) u = ([], []) := rfl
theorem SpecInputArgs.freeVars_cons {τ : InputTy} {tys : List InputTy}
    (a : SpecInputTerm τ) (rest : SpecInputArgs tys) :
    SpecInputArgs.freeVars (tys := τ :: tys) (a, rest) =
      ((SpecInputTerm.freeVars a).1 ++ (SpecInputArgs.freeVars rest).1,
       (SpecInputTerm.freeVars a).2 ++ (SpecInputArgs.freeVars rest).2) := rfl

theorem SpecFormula.freeVars_kleeneEq {sig : ExtSig} (t₁ t₂ : SpecKleeneTerm) :
    (SpecFormula.kleeneEq t₁ t₂ : SpecFormula sig).freeVars =
      ([], [], t₁.freeVars ++ t₂.freeVars) := rfl
theorem SpecFormula.freeVars_intEq {sig : ExtSig} (t₁ t₂ : SpecIntTerm) :
    (SpecFormula.intEq t₁ t₂ : SpecFormula sig).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_intLe {sig : ExtSig} (t₁ t₂ : SpecIntTerm) :
    (SpecFormula.intLe t₁ t₂ : SpecFormula sig).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_divMult {sig : ExtSig} (k : ℕ) (t : SpecIntTerm) :
    (SpecFormula.divMult k t : SpecFormula sig).freeVars =
      (t.freeVars.1, t.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_realEq {sig : ExtSig} (t₁ t₂ : SpecRealTerm) :
    (SpecFormula.realEq t₁ t₂ : SpecFormula sig).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_realLt {sig : ExtSig} (t₁ t₂ : SpecRealTerm) :
    (SpecFormula.realLt t₁ t₂ : SpecFormula sig).freeVars =
      (t₁.freeVars.1 ++ t₂.freeVars.1, t₁.freeVars.2 ++ t₂.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_graphF {sig : ExtSig} (f : Fin sig.numF)
    (args : SpecInputArgs (sig.fArity f)) (y : SpecRealTerm) :
    (SpecFormula.graphF f args y).freeVars =
      ((SpecInputArgs.freeVars args).1 ++ y.freeVars.1,
       (SpecInputArgs.freeVars args).2 ++ y.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_graphG {sig : ExtSig} (g : Fin sig.numG)
    (args : SpecInputArgs (sig.gArity g)) (y : SpecIntTerm) :
    (SpecFormula.graphG g args y).freeVars =
      ((SpecInputArgs.freeVars args).1 ++ y.freeVars.1,
       (SpecInputArgs.freeVars args).2 ++ y.freeVars.2, []) := rfl
theorem SpecFormula.freeVars_not {sig : ExtSig} (φ : SpecFormula sig) :
    (SpecFormula.not φ).freeVars = φ.freeVars := rfl
theorem SpecFormula.freeVars_and {sig : ExtSig} (φ ψ : SpecFormula sig) :
    (SpecFormula.and φ ψ).freeVars =
      (φ.freeVars.1 ++ ψ.freeVars.1, φ.freeVars.2.1 ++ ψ.freeVars.2.1,
       φ.freeVars.2.2 ++ ψ.freeVars.2.2) := rfl
theorem SpecFormula.freeVars_existsKleene {sig : ExtSig} (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.existsKleene k φ).freeVars =
      (φ.freeVars.1, φ.freeVars.2.1, removeVar k φ.freeVars.2.2) := rfl
theorem SpecFormula.freeVars_existsInt {sig : ExtSig} (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.existsInt k φ).freeVars =
      (removeVar k φ.freeVars.1, φ.freeVars.2.1, φ.freeVars.2.2) := rfl
theorem SpecFormula.freeVars_existsReal {sig : ExtSig} (k : ℕ) (φ : SpecFormula sig) :
    (SpecFormula.existsReal k φ).freeVars =
      (φ.freeVars.1, removeVar k φ.freeVars.2.1, φ.freeVars.2.2) := rfl

end Papers.arxiv_1608_05787
