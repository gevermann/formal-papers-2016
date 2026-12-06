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

public import Papers.arxiv_1608_05787.PlotkinPowerdomain

import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith

/-!
# Formal Syntax and Typing Rules of Exact Real Computation (`ERC(F, G)`)

Formalizes Section 3 of `arXiv:1608.05787v10` (`lmcs_final.tex`):

- Data types `Ty`: Kleene `K`, integers `Z`, reals `R`, and real arrays `R[n]` (`n ≥ 1`),
  together with program/primitive input types `InputTy` (excluding `K`).
- Primitive operator extension signatures `ExtSig` (`Convention 3.1`) parameterizing `ERC(F, G)`
  over finite collections of real-valued partial operations `F` and integer-valued partial
  multi-valued operations `G`.
- Three-sorted term syntax `Term sig` (`Section 3.1.2`), imperative command syntax `Cmd sig` with
  array assignment and scoped `let` declarations (`Section 3.1.3`), and integer/real programs
  `IntProgram sig`, `RealProgram sig` (`Section 3.1.4`).
- Typing rules for terms `HasType` (`Figure 1`), commands `CmdWellFormed` (`Figure 2`), and
  programs (`Section 3.2.3`), uniqueness of typing, and **Lemma 3.2** (context monotonicity).

## Main declarations

- `Papers.arxiv_1608_05787.Ty`, `InputTy`, `ExtSig`, `ExtSig.empty`, `Var`, `Ctx`.
- `Papers.arxiv_1608_05787.BinOp`, `UnOp`, `BinTy`, `UnTy`, `Term`, `Cmd`,
  `IntProgram`, `RealProgram`.
- `Papers.arxiv_1608_05787.HasType`, `CmdWellFormed`, `IntProgram.WellTyped`,
  `RealProgram.WellTyped`, `HasType.unique`, `CmdWellFormed.unique`,
  `CmdWellFormed.exists_append` (Lemma 3.2).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Data Types and Extension Signatures (`Section 3.1.1`, `Convention 3.1`) -/

/-- Data types of `ERC`: `K`, `Z`, `R`, and fixed-length real arrays `R[n]` for `n ≥ 1`
(`Section 3.1.1`). -/
inductive Ty : Type
  | kleene : Ty
  | int : Ty
  | real : Ty
  | realArr (n : ℕ+) : Ty
  deriving DecidableEq, Repr

/-- Input data types permitted for programs and primitive extensions `(F, G)`:
`Z`, `R`, and `R[n]` (`n ≥ 1`), excluding `K` (`Section 3.1.4`, `Convention 3.1`). -/
inductive InputTy : Type
  | int : InputTy
  | real : InputTy
  | realArr (n : ℕ+) : InputTy
  deriving DecidableEq, Repr

/-- Embedding of `InputTy` into `Ty`. -/
def InputTy.toTy : InputTy → Ty
  | .int => .int
  | .real => .real
  | .realArr n => .realArr n

/-- Semantic domain `⟦τ⟧` of an `ERC` data type (`Definition 4.1(1)`). -/
abbrev Ty.Val : Ty → Type
  | .kleene => Kleene
  | .int => ℤ
  | .real => ℝ
  | .realArr n => Fin n.val → ℝ

/-- Semantic domain `⟦τ⟧` of an input data type. -/
abbrev InputTy.Val (τ : InputTy) : Type := τ.toTy.Val

/-- Product type `X₁ × ⋯ × X_d` associated with a list of input data types. -/
abbrev TupleVal : List InputTy → Type
  | [] => PUnit
  | τ :: rest => τ.Val × TupleVal rest

/-- Syntactic signature of a finite primitive operator extension `(F, G)` (`Convention 3.1`). -/
structure ExtSig : Type where
  /-- Number of primitive partial real functions in `F`. -/
  numF : ℕ
  /-- Number of primitive partial finite multi-valued integer functions in `G`. -/
  numG : ℕ
  /-- Argument input-type lists for each `f ∈ F`. -/
  fArity : Fin numF → List InputTy
  /-- Argument input-type lists for each `g ∈ G`. -/
  gArity : Fin numG → List InputTy

namespace ExtSig

/-- Empty extension signature for the base language `ERC₀ = ERC(∅, ∅)`. -/
def empty : ExtSig where
  numF := 0
  numG := 0
  fArity := Fin.elim0
  gArity := Fin.elim0

/-- Extension signature with a single unary real function `f : ℝ → ℝ_⊥` (`ERC({f}, ∅)`). -/
def ofUnaryReal : ExtSig where
  numF := 1
  numG := 0
  fArity := fun _ ↦ [.real]
  gArity := Fin.elim0

/-- Extension signature adjoining a new real function of arity `arity` to `sig`. -/
def addF (sig : ExtSig) (arity : List InputTy) : ExtSig where
  numF := sig.numF + 1
  numG := sig.numG
  fArity := Fin.snoc sig.fArity arity
  gArity := sig.gArity

/-- Extension signature adjoining a new integer multi-valued function of arity `arity` to `sig`. -/
def addG (sig : ExtSig) (arity : List InputTy) : ExtSig where
  numF := sig.numF
  numG := sig.numG + 1
  fArity := sig.fArity
  gArity := Fin.snoc sig.gArity arity

/-- Extension signature for `ERC(∅, {Pivot_d})` (`Section 5.2.5`, `Algorithm 8`). -/
def ofPivot (d : ℕ+) : ExtSig where
  numF := 0
  numG := 1
  fArity := Fin.elim0
  gArity := fun _ ↦ [.realArr (d * d), .int]

end ExtSig

/-! ### 2. Variables, Contexts, Terms, Commands, and Programs (`Section 3.1`) -/

/-- Countable set of program variables `𝒱 = ℕ`. -/
abbrev Var := ℕ

/-- Typing context `Γ = x₁ : τ₁, …, x_d : τ_d` (`Section 3.2`). -/
abbrev Ctx := List (Var × Ty)

namespace Ctx

/-- Domain of variable names bound in a context. -/
def dom (Γ : Ctx) : List Var := Γ.map Prod.fst

/-- Context well-formedness: all variable names in `Γ` are pairwise distinct. -/
def NoDup (Γ : Ctx) : Prop := Γ.dom.Nodup

/-- Lookup of the type of `x` in `Γ` (matching the first binding; unique under `NoDup`). -/
def lookup : Ctx → Var → Option Ty
  | [], _ => none
  | (y, τ) :: rest, x => if x = y then some τ else lookup rest x

theorem lookup_eq_some_iff_mem {Γ : Ctx} (hnd : Γ.NoDup) {x : Var} {τ : Ty} :
    Γ.lookup x = some τ ↔ (x, τ) ∈ Γ := by
  induction Γ with
  | nil => simp [lookup]
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    have hnd' : y ∉ Ctx.dom tl ∧ Ctx.NoDup tl := by simpa [NoDup, dom] using hnd
    simp only [lookup, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      refine ⟨fun h ↦ Or.inl h.symm, fun h ↦ ?_⟩
      rcases h with rfl | hmem
      · rfl
      · exact absurd (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩) hnd'.1
    · simp only [hxy, ↓reduceIte, Prod.mk.injEq, false_and, false_or]
      exact ih hnd'.2

theorem lookup_append_left {Γ Δ : Ctx} {x : Var} {τ : Ty} (h : Γ.lookup x = some τ) :
    (Γ ++ Δ).lookup x = some τ := by
  induction Γ with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [List.cons_append, lookup] at h ⊢
    split_ifs at h ⊢
    · exact h
    · exact ih h

theorem lookup_append_right_of_notMem {Γ Δ : Ctx} {x : Var} (hx : x ∉ Γ.dom) :
    (Γ ++ Δ).lookup x = Δ.lookup x := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [dom, List.map_cons, List.mem_cons, not_or] at hx
    simp only [List.cons_append, lookup, hx.1, ↓reduceIte]
    exact ih hx.2

theorem lookup_concat_self {Γ : Ctx} {x : Var} {τ : Ty} (hx : x ∉ Γ.dom) :
    (Γ ++ [(x, τ)]).lookup x = some τ := by
  rw [lookup_append_right_of_notMem hx]
  simp [lookup]

theorem noDup_concat {Γ : Ctx} (hnd : Γ.NoDup) {x : Var} {τ : Ty} (hx : x ∉ Γ.dom) :
    (Γ ++ [(x, τ)]).NoDup := by
  unfold NoDup dom at *
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨hnd, List.nodup_singleton x, fun a ha b hb ↦ ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact fun heq ↦ hx (heq ▸ ha)

/-- Index of a variable in a `NoDup` context when `Γ.lookup x = some τ`. -/
def indexOf : (Γ : Ctx) → Var → Option (Fin Γ.length)
  | [], _ => none
  | (y, _) :: rest, x =>
    if x = y then some ⟨0, Nat.zero_lt_succ _⟩
    else (indexOf rest x).map Fin.succ

theorem indexOf_spec {Γ : Ctx} {x : Var} {i : Fin Γ.length} (hi : Γ.indexOf x = some i) :
    Γ[i].1 = x ∧ Γ.lookup x = some Γ[i].2 := by
  induction Γ with
  | nil => simp [indexOf] at hi
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [indexOf] at hi
    split_ifs at hi with hxy
    · cases hi; subst hxy; simp [lookup]
    · rcases Option.map_eq_some_iff.mp hi with ⟨j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := ih hj
      exact ⟨h1, by simp [lookup, hxy, h2]⟩

theorem indexOf_eq_some_of_lookup {Γ : Ctx} {x : Var} {τ : Ty} (h : Γ.lookup x = some τ) :
    ∃ i : Fin Γ.length, Γ.indexOf x = some i ∧ Γ[i] = (x, τ) := by
  induction Γ with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [lookup] at h
    split_ifs at h with hxy
    · cases h; subst hxy; exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [indexOf], rfl⟩
    · obtain ⟨j, hj, hget⟩ := ih h
      exact ⟨j.succ, by simp [indexOf, hxy, hj], hget⟩

theorem lookup_eq_none_iff_notMem_dom {Γ : Ctx} {x : Var} :
    Γ.lookup x = none ↔ x ∉ Γ.dom := by
  induction Γ with
  | nil => simp [lookup, dom]
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    have hdom : x ∉ Ctx.dom ((y, σ) :: tl) ↔ x ≠ y ∧ x ∉ Ctx.dom tl := by
      simp [dom]
    rw [hdom]
    unfold lookup
    split_ifs with hxy
    · simp [hxy]
    · simp [hxy, ih]

end Ctx

/-- Binary operators of `ERC` (`Figure 1`). -/
inductive BinOp : Type
  | add : BinOp
  | intLe : BinOp
  | intEq : BinOp
  | realLt : BinOp
  | realMul : BinOp
  | kland : BinOp
  | klor : BinOp
  deriving DecidableEq, Repr

/-- Unary operators of `ERC` (`Figure 1`). -/
inductive UnOp : Type
  | neg : UnOp
  | prec : UnOp
  | kneg : UnOp
  | inv : UnOp
  deriving DecidableEq, Repr

/-- Typing relation `BinTy` for binary operators (`Figure 1`). -/
inductive BinTy : BinOp → Ty → Ty → Prop
  | addReal : BinTy .add .real .real
  | addInt : BinTy .add .int .int
  | intLe : BinTy .intLe .int .kleene
  | intEq : BinTy .intEq .int .kleene
  | realLt : BinTy .realLt .real .kleene
  | realMul : BinTy .realMul .real .real
  | kland : BinTy .kland .kleene .kleene
  | klor : BinTy .klor .kleene .kleene

/-- Typing relation `UnTy` for unary operators (`Figure 1`). -/
inductive UnTy : UnOp → Ty → Ty → Prop
  | negReal : UnTy .neg .real .real
  | negInt : UnTy .neg .int .int
  | prec : UnTy .prec .int .real
  | kneg : UnTy .kneg .kleene .kleene
  | inv : UnTy .inv .real .real

theorem BinTy.unique {op : BinOp} {τ τ₁' τ₂' : Ty}
    (h₁ : BinTy op τ τ₁') (h₂ : BinTy op τ τ₂') : τ₁' = τ₂' := by
  cases h₁ <;> cases h₂ <;> rfl

theorem UnTy.unique {op : UnOp} {τ τ₁' τ₂' : Ty}
    (h₁ : UnTy op τ τ₁') (h₂ : UnTy op τ τ₂') : τ₁' = τ₂' := by
  cases h₁ <;> cases h₂ <;> rfl

/-- Three-sorted terms of `ERC(F, G)` (`Section 3.1.2`). -/
inductive Term (sig : ExtSig) : Type
  | intLit (k : ℤ) : Term sig
  | kleeneLit (b : Kleene) : Term sig
  | arrLit (ts : List (Term sig)) : Term sig
  | var (x : Var) : Term sig
  | arrGet (t m : Term sig) : Term sig
  | binOp (op : BinOp) (t₁ t₂ : Term sig) : Term sig
  | unOp (op : UnOp) (t : Term sig) : Term sig
  | callF (idx : Fin sig.numF) (args : List (Term sig)) : Term sig
  | callG (idx : Fin sig.numG) (args : List (Term sig)) : Term sig
  | choose (bs : List (Term sig)) : Term sig
  | kond (b u v : Term sig) : Term sig

/-- Commands of `ERC(F, G)` (`Section 3.1.3`). -/
inductive Cmd (sig : ExtSig) : Type
  | skip : Cmd sig
  | assign (x : Var) (t : Term sig) : Cmd sig
  | arrAssign (x : Var) (m t : Term sig) : Cmd sig
  | letDecl (x : Var) (τ : Ty) (t : Term sig) : Cmd sig
  | seq (S₁ S₂ : Cmd sig) : Cmd sig
  | ite (b : Term sig) (S₁ S₂ : Cmd sig) : Cmd sig
  | whileLoop (b : Term sig) (S : Cmd sig) : Cmd sig

/-- Integer program `input x₁ : τ₁, …, x_d : τ_d; S; return t` (`Section 3.1.4`). -/
structure IntProgram (sig : ExtSig) : Type where
  /-- Typed input parameters `x₁ : τ₁, …, x_d : τ_d`. -/
  inputs : List (Var × InputTy)
  /-- Program body command `S`. -/
  body : Cmd sig
  /-- Integer return term `t`. -/
  ret : Term sig

/-- Real program `input p, x₁ : τ₁, …, x_d : τ_d; S; return t as p → -∞` (`Section 3.1.4`). -/
structure RealProgram (sig : ExtSig) : Type where
  /-- Dedicated precision parameter `p : ℤ`. -/
  precVar : Var
  /-- Typed input parameters `x₁ : τ₁, …, x_d : τ_d`. -/
  inputs : List (Var × InputTy)
  /-- Program body command `S`. -/
  body : Cmd sig
  /-- Real return term `t`. -/
  ret : Term sig

/-- Context induced by a program's input parameter list. -/
def inputCtx (inputs : List (Var × InputTy)) : Ctx :=
  inputs.map fun p ↦ (p.1, p.2.toTy)

/-! ### 3. Typing Rules (`Section 3.2`, Figures 1 & 2, Lemma 3.2) -/

/-- Well-typedness judgement `Γ ⊢ t : τ` for terms (`Figure 1`). -/
inductive HasType {sig : ExtSig} (Γ : Ctx) : Term sig → Ty → Prop
  | intLit (k : ℤ) : HasType Γ (.intLit k) .int
  | kleeneLit (b : Kleene) : HasType Γ (.kleeneLit b) .kleene
  | arrLit {ts : List (Term sig)} (hn : 0 < ts.length)
      (hts : ∀ t ∈ ts, HasType Γ t .real) :
      HasType Γ (.arrLit ts) (.realArr ⟨ts.length, hn⟩)
  | var {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) : HasType Γ (.var x) τ
  | arrGet {t m : Term sig} {n : ℕ+}
      (hm : HasType Γ m .int) (ht : HasType Γ t (.realArr n)) :
      HasType Γ (.arrGet t m) .real
  | binOp {op : BinOp} {t₁ t₂ : Term sig} {τ τ' : Ty}
      (hop : BinTy op τ τ') (h₁ : HasType Γ t₁ τ) (h₂ : HasType Γ t₂ τ) :
      HasType Γ (.binOp op t₁ t₂) τ'
  | unOp {op : UnOp} {t : Term sig} {τ τ' : Ty}
      (hop : UnTy op τ τ') (ht : HasType Γ t τ) :
      HasType Γ (.unOp op t) τ'
  | callF {idx : Fin sig.numF} {args : List (Term sig)}
      (hlen : args.length = (sig.fArity idx).length)
      (hargs : ∀ i : Fin args.length,
        HasType Γ args[i] ((sig.fArity idx)[i.1]'(hlen ▸ i.2)).toTy) :
      HasType Γ (.callF idx args) .real
  | callG {idx : Fin sig.numG} {args : List (Term sig)}
      (hlen : args.length = (sig.gArity idx).length)
      (hargs : ∀ i : Fin args.length,
        HasType Γ args[i] ((sig.gArity idx)[i.1]'(hlen ▸ i.2)).toTy) :
      HasType Γ (.callG idx args) .int
  | choose {bs : List (Term sig)} (hbs : ∀ b ∈ bs, HasType Γ b .kleene) :
      HasType Γ (.choose bs) .int
  | kond {b u v : Term sig}
      (hb : HasType Γ b .kleene) (hu : HasType Γ u .real) (hv : HasType Γ v .real) :
      HasType Γ (.kond b u v) .real

/-- Uniqueness of term typing (`Figure 1`). -/
theorem HasType.unique {sig : ExtSig} {Γ : Ctx} {t : Term sig} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ t τ₁) (h₂ : HasType Γ t τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | intLit _ => cases h₂; rfl
  | kleeneLit _ => cases h₂; rfl
  | arrLit _ _ => cases h₂; rfl
  | var hx => cases h₂ with | var hx' => exact Option.some.inj (hx.symm.trans hx')
  | arrGet _ _ => cases h₂; rfl
  | binOp hop _ _ ih₁ _ =>
    cases h₂ with
    | binOp hop' h₁' _ =>
      have hτ := ih₁ h₁'
      subst hτ
      exact hop.unique hop'
  | unOp hop _ ih =>
    cases h₂ with
    | unOp hop' ht' =>
      have hτ := ih ht'
      subst hτ
      exact hop.unique hop'
  | callF _ _ => cases h₂; rfl
  | callG _ _ => cases h₂; rfl
  | choose _ => cases h₂; rfl
  | kond _ _ _ => cases h₂; rfl

/-- Term typing is preserved under context extension `Γ ++ Δ`. -/
theorem HasType.weaken {sig : ExtSig} {Γ Δ : Ctx} {t : Term sig} {τ : Ty}
    (h : HasType Γ t τ) : HasType (Γ ++ Δ) t τ := by
  induction h with
  | intLit k => exact .intLit k
  | kleeneLit b => exact .kleeneLit b
  | arrLit hn _ ih => exact .arrLit hn fun u hu ↦ ih u hu
  | var hx => exact .var (Ctx.lookup_append_left hx)
  | arrGet _ _ ihm iht => exact .arrGet ihm iht
  | binOp hop _ _ ih₁ ih₂ => exact .binOp hop ih₁ ih₂
  | unOp hop _ ih => exact .unOp hop ih
  | callF hlen _ ih => exact .callF hlen ih
  | callG hlen _ ih => exact .callG hlen ih
  | choose _ ih => exact .choose fun b hb ↦ ih b hb
  | kond _ _ _ ihb ihu ihv => exact .kond ihb ihu ihv

/-- Well-formedness judgement `Γ ⊢ S ▷ Γ'` for commands (`Figure 2`). -/
inductive CmdWellFormed {sig : ExtSig} : Ctx → Cmd sig → Ctx → Prop
  | skip (Γ : Ctx) : CmdWellFormed Γ .skip Γ
  | assign {Γ : Ctx} {x : Var} {t : Term sig} {τ : Ty}
      (ht : HasType Γ t τ) (hx : Γ.lookup x = some τ) :
      CmdWellFormed Γ (.assign x t) Γ
  | arrAssign {Γ : Ctx} {x : Var} {m t : Term sig} {n : ℕ+}
      (hm : HasType Γ m .int) (ht : HasType Γ t .real)
      (hx : Γ.lookup x = some (.realArr n)) :
      CmdWellFormed Γ (.arrAssign x m t) Γ
  | letDecl {Γ : Ctx} {x : Var} {τ : Ty} {t : Term sig}
      (hfresh : x ∉ Γ.dom) (ht : HasType Γ t τ) :
      CmdWellFormed Γ (.letDecl x τ t) (Γ ++ [(x, τ)])
  | seq {Γ Γ₁ Γ₂ : Ctx} {S₁ S₂ : Cmd sig}
      (h₁ : CmdWellFormed Γ S₁ Γ₁) (h₂ : CmdWellFormed Γ₁ S₂ Γ₂) :
      CmdWellFormed Γ (.seq S₁ S₂) Γ₂
  | ite {Γ Γ₁ Γ₂ : Ctx} {b : Term sig} {S₁ S₂ : Cmd sig}
      (hb : HasType Γ b .kleene)
      (h₁ : CmdWellFormed Γ S₁ Γ₁) (h₂ : CmdWellFormed Γ S₂ Γ₂) :
      CmdWellFormed Γ (.ite b S₁ S₂) Γ
  | whileLoop {Γ Γ' : Ctx} {b : Term sig} {S : Cmd sig}
      (hb : HasType Γ b .kleene) (hS : CmdWellFormed Γ S Γ') :
      CmdWellFormed Γ (.whileLoop b S) Γ

/-- **Lemma 3.2**: whenever `Γ ⊢ S ▷ Γ'`, `Γ'` is an extension `Γ, Δ` of `Γ`. -/
theorem CmdWellFormed.exists_append {sig : ExtSig} {Γ Γ' : Ctx} {S : Cmd sig}
    (h : CmdWellFormed Γ S Γ') : ∃ Δ : Ctx, Γ' = Γ ++ Δ := by
  induction h with
  | skip Γ => exact ⟨[], (List.append_nil Γ).symm⟩
  | assign _ _ => exact ⟨[], (List.append_nil _).symm⟩
  | arrAssign _ _ _ => exact ⟨[], (List.append_nil _).symm⟩
  | letDecl _ _ => exact ⟨[(_, _)], rfl⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, rfl⟩ := ih₁
    obtain ⟨Δ₂, rfl⟩ := ih₂
    exact ⟨Δ₁ ++ Δ₂, List.append_assoc _ _ _⟩
  | ite _ _ _ _ _ => exact ⟨[], (List.append_nil _).symm⟩
  | whileLoop _ _ _ => exact ⟨[], (List.append_nil _).symm⟩

/-- Uniqueness of output context `Γ'` in `Γ ⊢ S ▷ Γ'`. -/
theorem CmdWellFormed.unique {sig : ExtSig} {Γ Γ₁ Γ₂ : Ctx} {S : Cmd sig}
    (h₁ : CmdWellFormed Γ S Γ₁) (h₂ : CmdWellFormed Γ S Γ₂) : Γ₁ = Γ₂ := by
  induction h₁ generalizing Γ₂ with
  | skip => cases h₂; rfl
  | assign _ _ => cases h₂; rfl
  | arrAssign _ _ _ => cases h₂; rfl
  | letDecl _ _ => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      have hmid := ih₁ h₁'
      subst hmid
      exact ih₂ h₂'
  | ite _ _ _ _ _ => cases h₂; rfl
  | whileLoop _ _ _ => cases h₂; rfl

/-- Command well-formedness preserves distinctness of variable names (`Ctx.NoDup`). -/
theorem CmdWellFormed.noDup {sig : ExtSig} {Γ Γ' : Ctx} {S : Cmd sig}
    (h : CmdWellFormed Γ S Γ') (hnd : Γ.NoDup) : Γ'.NoDup := by
  induction h with
  | skip => exact hnd
  | assign _ _ => exact hnd
  | arrAssign _ _ _ => exact hnd
  | letDecl hfresh _ => exact Ctx.noDup_concat hnd hfresh
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hnd)
  | ite _ _ _ _ _ => exact hnd
  | whileLoop _ _ _ => exact hnd

/-- Well-typedness of an integer program `P_Z : τ₁ × ⋯ × τ_d → Z` (`Section 3.2.3`). -/
def IntProgram.WellTyped {sig : ExtSig} (P : IntProgram sig) : Prop :=
  Ctx.NoDup (inputCtx P.inputs) ∧
    ∃ Γ' : Ctx, CmdWellFormed (inputCtx P.inputs) P.body Γ' ∧ HasType Γ' P.ret .int

/-- Well-typedness of a real program `P_R : τ₁ × ⋯ × τ_d → R` (`Section 3.2.3`). -/
def RealProgram.WellTyped {sig : ExtSig} (P : RealProgram sig) : Prop :=
  Ctx.NoDup ((P.precVar, Ty.int) :: inputCtx P.inputs) ∧
    ∃ Γ' : Ctx,
      CmdWellFormed ((P.precVar, Ty.int) :: inputCtx P.inputs) P.body Γ' ∧
      HasType Γ' P.ret .real

/-! ### 4. Standard Term & Command Abbreviations (`Section 5.1`) -/

/-- Term abbreviation for real subtraction `u - v := u + (-v)` (`Section 5.1.3`). -/
def Term.sub {sig : ExtSig} (t₁ t₂ : Term sig) : Term sig :=
  .binOp .add t₁ (.unOp .neg t₂)

/-- Term abbreviation for real division `u / v := u * v⁻¹` (`Section 5.1.3`). -/
def Term.div {sig : ExtSig} (u v : Term sig) : Term sig :=
  .binOp .realMul u (.unOp .inv v)

/-- Term abbreviation for nonnegative integer constant as real via `2^0` (`Section 5.1.3`). -/
def Term.natReal {sig : ExtSig} : ℕ → Term sig
  | 0 => Term.sub (.unOp .prec (.intLit 0)) (.unOp .prec (.intLit 0))
  | 1 => .unOp .prec (.intLit 0)
  | n + 2 => .binOp .add (Term.natReal (n + 1)) (.unOp .prec (.intLit 0))

/-- Term abbreviation for arbitrary integer constant `k` as real (`Section 5.1.3`). -/
def Term.intReal {sig : ExtSig} (k : ℤ) : Term sig :=
  if 0 ≤ k then Term.natReal k.toNat else .unOp .neg (Term.natReal (-k).toNat)

/-- Term abbreviation for real absolute value `|u| := (0 ⋖ u) ? u : -u` (`Section 5.2.4`). -/
def Term.absReal {sig : ExtSig} (u : Term sig) : Term sig :=
  .kond (.binOp .realLt (Term.intReal 0) u) u (.unOp .neg u)

/-- Term abbreviation for real maximum `max(u, v) := (u ⋖ v) ? v : u` (`Section 5.2.5`). -/
def Term.maxReal {sig : ExtSig} (u v : Term sig) : Term sig :=
  .kond (.binOp .realLt u v) v u

/-- Variable-scope command `{S} := if true then S else skip end` (`Section 5.1.2`). -/
def Cmd.scope {sig : ExtSig} (S : Cmd sig) : Cmd sig :=
  .ite (.kleeneLit .tt) S .skip

/-- One-armed conditional `if b then S end := if b then S else skip end` (`Section 5.2.5`). -/
def Cmd.ifThen {sig : ExtSig} (b : Term sig) (S : Cmd sig) : Cmd sig :=
  .ite b S .skip

/-- `for n : Z = k to l do S end` (`Section 5.2.5`, lines 1972–1978). -/
def Cmd.forLoop {sig : ExtSig} (nVar boundVar : Var) (kTerm lTerm : Term sig) (S : Cmd sig) :
    Cmd sig :=
  Cmd.scope <|
    .seq (.letDecl nVar .int kTerm) <|
    .seq (.letDecl boundVar .int lTerm) <|
      .whileLoop (.binOp .intLe (.var nVar) (.var boundVar))
        (.seq S (.assign nVar (.binOp .add (.var nVar) (.intLit 1))))

theorem HasType.sub_int {sig : ExtSig} {Γ : Ctx} {t₁ t₂ : Term sig}
    (h₁ : HasType Γ t₁ .int) (h₂ : HasType Γ t₂ .int) : HasType Γ (t₁.sub t₂) .int :=
  .binOp .addInt h₁ (.unOp .negInt h₂)

theorem HasType.sub_real {sig : ExtSig} {Γ : Ctx} {t₁ t₂ : Term sig}
    (h₁ : HasType Γ t₁ .real) (h₂ : HasType Γ t₂ .real) : HasType Γ (t₁.sub t₂) .real :=
  .binOp .addReal h₁ (.unOp .negReal h₂)

theorem HasType.div_real {sig : ExtSig} {Γ : Ctx} {u v : Term sig}
    (hu : HasType Γ u .real) (hv : HasType Γ v .real) : HasType Γ (u.div v) .real :=
  .binOp .realMul hu (.unOp .inv hv)

theorem HasType.natReal {sig : ExtSig} (Γ : Ctx) (n : ℕ) :
    HasType Γ (Term.natReal (sig := sig) n) .real := by
  induction n with
  | zero => exact .sub_real (.unOp .prec (.intLit 0)) (.unOp .prec (.intLit 0))
  | succ n ih =>
    cases n with
    | zero => exact .unOp .prec (.intLit 0)
    | succ m => exact .binOp .addReal ih (.unOp .prec (.intLit 0))

theorem HasType.intReal {sig : ExtSig} (Γ : Ctx) (k : ℤ) :
    HasType Γ (Term.intReal (sig := sig) k) .real := by
  unfold Term.intReal
  split_ifs
  · exact HasType.natReal Γ _
  · exact .unOp .negReal (HasType.natReal Γ _)

theorem HasType.absReal {sig : ExtSig} {Γ : Ctx} {u : Term sig} (hu : HasType Γ u .real) :
    HasType Γ u.absReal .real :=
  .kond (.binOp .realLt (HasType.intReal Γ 0) hu) hu (.unOp .negReal hu)

theorem HasType.maxReal {sig : ExtSig} {Γ : Ctx} {u v : Term sig}
    (hu : HasType Γ u .real) (hv : HasType Γ v .real) : HasType Γ (u.maxReal v) .real :=
  .kond (.binOp .realLt hu hv) hv hu

theorem InputTy.toTy_int : InputTy.int.toTy = .int := rfl
theorem InputTy.toTy_real : InputTy.real.toTy = .real := rfl
theorem InputTy.toTy_realArr (n : ℕ+) : (InputTy.realArr n).toTy = .realArr n := rfl

theorem Ctx.dom_def (Γ : Ctx) : Γ.dom = Γ.map Prod.fst := rfl
theorem Ctx.NoDup_def (Γ : Ctx) : Γ.NoDup ↔ Γ.dom.Nodup := Iff.rfl
theorem inputCtx_def (inputs : List (Var × InputTy)) :
    inputCtx inputs = inputs.map fun p ↦ (p.1, p.2.toTy) := rfl

theorem Ctx.lookup_nil (x : Var) : Ctx.lookup [] x = none := rfl
theorem Ctx.lookup_cons (y : Var) (τ : Ty) (rest : Ctx) (x : Var) :
    Ctx.lookup ((y, τ) :: rest) x = if x = y then some τ else Ctx.lookup rest x := rfl

theorem Ctx.indexOf_nil (x : Var) : Ctx.indexOf [] x = none := rfl
theorem Ctx.indexOf_cons (y : Var) (τ : Ty) (rest : Ctx) (x : Var) :
    Ctx.indexOf ((y, τ) :: rest) x =
      if x = y then some ⟨0, Nat.zero_lt_succ _⟩ else (Ctx.indexOf rest x).map Fin.succ := rfl

theorem ExtSig.addF_numF (sig : ExtSig) (arity : List InputTy) :
    (sig.addF arity).numF = sig.numF + 1 := rfl
theorem ExtSig.addF_numG (sig : ExtSig) (arity : List InputTy) :
    (sig.addF arity).numG = sig.numG := rfl
theorem ExtSig.addF_fArity (sig : ExtSig) (arity : List InputTy) :
    (sig.addF arity).fArity = Fin.snoc sig.fArity arity := rfl
theorem ExtSig.addF_gArity (sig : ExtSig) (arity : List InputTy) :
    (sig.addF arity).gArity = sig.gArity := rfl

theorem ExtSig.addG_numF (sig : ExtSig) (arity : List InputTy) :
    (sig.addG arity).numF = sig.numF := rfl
theorem ExtSig.addG_numG (sig : ExtSig) (arity : List InputTy) :
    (sig.addG arity).numG = sig.numG + 1 := rfl
theorem ExtSig.addG_fArity (sig : ExtSig) (arity : List InputTy) :
    (sig.addG arity).fArity = sig.fArity := rfl
theorem ExtSig.addG_gArity (sig : ExtSig) (arity : List InputTy) :
    (sig.addG arity).gArity = Fin.snoc sig.gArity arity := rfl

theorem Term.sub_def {sig : ExtSig} (t₁ t₂ : Term sig) :
    Term.sub t₁ t₂ = .binOp .add t₁ (.unOp .neg t₂) := rfl
theorem Term.div_def {sig : ExtSig} (u v : Term sig) :
    Term.div u v = .binOp .realMul u (.unOp .inv v) := rfl
theorem Term.natReal_zero {sig : ExtSig} :
    (Term.natReal 0 : Term sig) = Term.sub (.unOp .prec (.intLit 0)) (.unOp .prec (.intLit 0)) :=
  rfl
theorem Term.natReal_one {sig : ExtSig} :
    (Term.natReal 1 : Term sig) = .unOp .prec (.intLit 0) := rfl
theorem Term.natReal_add_two {sig : ExtSig} (n : ℕ) :
    (Term.natReal (n + 2) : Term sig) =
      .binOp .add (Term.natReal (n + 1)) (.unOp .prec (.intLit 0)) := rfl
theorem Term.intReal_def {sig : ExtSig} (k : ℤ) :
    (Term.intReal k : Term sig) =
      if 0 ≤ k then Term.natReal k.toNat else .unOp .neg (Term.natReal (-k).toNat) := rfl
theorem Term.absReal_def {sig : ExtSig} (u : Term sig) :
    u.absReal = .kond (.binOp .realLt (Term.intReal 0) u) u (.unOp .neg u) := rfl
theorem Term.maxReal_def {sig : ExtSig} (u v : Term sig) :
    u.maxReal v = .kond (.binOp .realLt u v) v u := rfl
theorem Cmd.scope_def {sig : ExtSig} (S : Cmd sig) :
    Cmd.scope S = .ite (.kleeneLit .tt) S .skip := rfl
theorem Cmd.ifThen_def {sig : ExtSig} (b : Term sig) (S : Cmd sig) :
    Cmd.ifThen b S = .ite b S .skip := rfl

end Papers.arxiv_1608_05787
