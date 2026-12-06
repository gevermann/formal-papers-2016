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

public import Papers.arxiv_1608_05787.StateTyping

import Mathlib.Tactic.Linarith

/-!
# Denotational Semantics and Forward Soundness of `ERC(F, G)`

Formalizes Section 4 and Section 5.1.1–5.1.2 of `arXiv:1608.05787v10` (`lmcs_final.tex`):

- Denotational semantics of terms `evalTerm` (`Definition 4.2`), commands `evalCmd`
  (`Definition 4.4`), integer programs `denoteIntProg`, and real programs `denoteRealProg`
  (`Definition 4.7`).
- **Lemma 4.3** (`evalTerm_isComputable`), **Lemma 4.6** (`evalCmd_isComputable`),
  **Theorem 4.8** (`denoteRealProg_isComputable`, `denoteIntProg_isComputable`),
  **Definition 4.9** (`RealProgram.Realizes`, `IntProgram.Realizes`), and
  **Corollary 4.10** (`RealProgram.Realizes.isComputable`, `IntProgram.Realizes.isComputable`).
- Extension by denotations (`Section 5.1.1`) and variable scoping (`Section 5.1.2`).

## Main declarations

- `Papers.arxiv_1608_05787.evalTerm`, `evalCmd`, `denoteIntProg`, `denoteRealProg`.
- `Papers.arxiv_1608_05787.evalTerm_isComputable` (**Lemma 4.3**),
  `evalCmd_isComputable` (**Lemma 4.6**).
- `Papers.arxiv_1608_05787.denoteRealProg_isComputable`,
  `denoteIntProg_isComputable` (**Theorem 4.8**).
- `Papers.arxiv_1608_05787.RealProgram.Realizes`, `IntProgram.Realizes` (**Definition 4.9**),
  `RealProgram.Realizes.isComputable`, `IntProgram.Realizes.isComputable` (**Corollary 4.10**).
-/

@[expose] public section

open Computability Weihrauch

namespace Papers.arxiv_1608_05787

/-! ### 4. Denotational Semantics of Terms (`Definition 4.2`) and Lemma 4.3 -/

/-- Semantic binary operator matching `BinTy op τ τ'`. -/
noncomputable def evalBinOpVal :
    (op : BinOp) → (τ τ' : Ty) → BinTy op τ τ' → τ.Val → τ.Val → Flat τ'.Val
  | .add, .real, .real, _, x, y => .val (x + y)
  | .add, .int, .int, _, x, y => .val (x + y)
  | .intLe, .int, .kleene, _, x, y => .val (intLeK x y)
  | .intEq, .int, .kleene, _, x, y => .val (intEqK x y)
  | .realLt, .real, .kleene, _, x, y => .val (ercLt x y)
  | .realMul, .real, .real, _, x, y => .val (x * y)
  | .kland, .kleene, .kleene, _, x, y => .val (Kleene.kland x y)
  | .klor, .kleene, .kleene, _, x, y => .val (Kleene.klor x y)
  | _, _, _, _, _, _ => .bot

/-- Semantic unary operator matching `UnTy op τ τ'`. -/
noncomputable def evalUnOpVal : (op : UnOp) → (τ τ' : Ty) → UnTy op τ τ' → τ.Val → Flat τ'.Val
  | .neg, .real, .real, _, x => .val (-x)
  | .neg, .int, .int, _, x => .val (-x)
  | .prec, .int, .real, _, x => .val (iota x)
  | .kneg, .kleene, .kleene, _, x => .val (Kleene.kneg x)
  | .inv, .real, .real, _, x => realInvFlat x
  | _, _, _, _, _ => .bot

theorem isComputablePartial_evalBinOpVal {op : BinOp} {τ τ' : Ty} (hop : BinTy op τ τ') :
    IsComputablePartial ((tyRep τ).prod (tyRep τ)) (tyRep τ')
      (fun p ↦ evalBinOpVal op τ τ' hop p.1 p.2) := by
  cases hop with
  | addReal => exact isComputablePartial_realAdd
  | addInt => exact isComputablePartial_intAdd
  | intLe => exact isComputablePartial_intLeK
  | intEq => exact isComputablePartial_intEqK
  | realLt => exact isComputablePartial_ercLt
  | realMul => exact isComputablePartial_realMul
  | kland => exact isComputablePartial_kland
  | klor => exact isComputablePartial_klor

theorem isComputablePartial_evalUnOpVal {op : UnOp} {τ τ' : Ty} (hop : UnTy op τ τ') :
    IsComputablePartial (tyRep τ) (tyRep τ') (evalUnOpVal op τ τ' hop) := by
  cases hop with
  | negReal => exact isComputablePartial_realNeg
  | negInt => exact isComputablePartial_intNeg
  | prec => exact isComputablePartial_iota
  | kneg => exact isComputablePartial_kneg
  | inv => exact isComputablePartial_realInv

mutual
/-- Denotational semantics `⟦Γ ⊢ t : τ⟧ : State Γ → ℙ(⟦τ⟧_⊥)` (`Definition 4.2`). -/
noncomputable def evalTerm {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    (t : Term sig) {τ : Ty} (ht : HasType Γ t τ) (σ : State Γ) : PlotkinFlat τ.Val :=
  match t with
  | .intLit k =>
    have hτ : Ty.int = τ := HasType.unique (.intLit k) ht
    hτ ▸ PlotkinFlat.pure k
  | .kleeneLit b =>
    have hτ : Ty.kleene = τ := HasType.unique (.kleeneLit b) ht
    hτ ▸ PlotkinFlat.pure b
  | .arrLit ts =>
    if hn : 0 < ts.length then
      have hτ : Ty.realArr ⟨ts.length, hn⟩ = τ := by
        cases ht with | arrLit _ _ => rfl
      have hts : ∀ u ∈ ts, HasType Γ u .real := by
        cases ht with | arrLit _ hts => exact hts
      hτ ▸ PlotkinFlat.tupleFin fun i : Fin ts.length ↦
        evalTerm I ts[i] (hts ts[i] (List.getElem_mem i.isLt)) σ
    else
      absurd ht (fun h ↦ by cases h with | arrLit hn' _ => exact hn hn')
  | .var x =>
    have hx : Γ.lookup x = some τ := by cases ht with | var hx => exact hx
    PlotkinFlat.pure (σ.getVar hx)
  | .arrGet t m =>
    have hτ : Ty.real = τ := by cases ht; rfl
    match hty : inferTy Γ t with
    | some (.realArr n) =>
      have ht' : HasType Γ t (.realArr n) := inferTy_eq_some_iff_hasType.mp hty
      have hm' : HasType Γ m .int := by cases ht with | arrGet hm _ => exact hm
      hτ ▸ PlotkinFlat.extPair (fun a k ↦ PlotkinFlat.embed (fun p : (Fin n.val → ℝ) × ℤ ↦
        PlotkinFlat.semproj p.1 p.2) (a, k)) (evalTerm I t ht' σ) (evalTerm I m hm' σ)
    | none =>
      absurd ht (fun h ↦ by
        cases h with
        | arrGet _ ht' => rw [inferTy_eq_some_iff_hasType.mpr ht'] at hty; cases hty)
    | some .int | some .real | some .kleene =>
      absurd ht (fun h ↦ by
        cases h with
        | arrGet _ ht' => rw [inferTy_eq_some_iff_hasType.mpr ht'] at hty; cases hty)
  | .binOp op t₁ t₂ =>
    match hty : inferTy Γ t₁ with
    | some τ₀ =>
      have h1 : HasType Γ t₁ τ₀ := inferTy_eq_some_iff_hasType.mp hty
      have h2 : HasType Γ t₂ τ₀ := by
        cases ht with
        | binOp _ ht₁ ht₂ =>
          have e := HasType.unique h1 ht₁
          exact e ▸ ht₂
      have hop : BinTy op τ₀ τ := by
        cases ht with
        | binOp hop ht₁ _ =>
          have e := HasType.unique h1 ht₁
          exact e ▸ hop
      PlotkinFlat.extPair (fun a b ↦ PlotkinFlat.embed (fun p : τ₀.Val × τ₀.Val ↦
        evalBinOpVal op τ₀ τ hop p.1 p.2) (a, b)) (evalTerm I t₁ h1 σ) (evalTerm I t₂ h2 σ)
    | none =>
      absurd ht (fun h ↦ by
        cases h with
        | binOp _ ht₁ _ =>
          have := inferTy_eq_some_iff_hasType.mpr ht₁
          rw [this] at hty; cases hty)
  | .unOp op t =>
    match hty : inferTy Γ t with
    | some τ₀ =>
      have ht' : HasType Γ t τ₀ := inferTy_eq_some_iff_hasType.mp hty
      have hop : UnTy op τ₀ τ := by
        cases ht with
        | unOp hop ht₀ =>
          have e := HasType.unique ht' ht₀
          exact e ▸ hop
      PlotkinFlat.ext (PlotkinFlat.embed (evalUnOpVal op τ₀ τ hop)) (evalTerm I t ht' σ)
    | none =>
      absurd ht (fun h ↦ by
        cases h with
        | unOp _ ht₀ =>
          have := inferTy_eq_some_iff_hasType.mpr ht₀
          rw [this] at hty; cases hty)
  | .callF idx args =>
    have hτ : Ty.real = τ := by cases ht; rfl
    have hlen : args.length = (sig.fArity idx).length := by cases ht with | callF h _ => exact h
    have hargs : ∀ i : Fin args.length,
        HasType Γ args[i] ((sig.fArity idx)[i.1]'(hlen ▸ i.2)).toTy := by
      cases ht with | callF _ ha => exact ha
    hτ ▸ PlotkinFlat.ext (PlotkinFlat.embed (I.evalF idx))
      (evalArgsTuple I (sig.fArity idx) args hlen hargs σ)
  | .callG idx args =>
    have hτ : Ty.int = τ := by cases ht; rfl
    have hlen : args.length = (sig.gArity idx).length := by cases ht with | callG h _ => exact h
    have hargs : ∀ i : Fin args.length,
        HasType Γ args[i] ((sig.gArity idx)[i.1]'(hlen ▸ i.2)).toTy := by
      cases ht with | callG _ ha => exact ha
    hτ ▸ PlotkinFlat.ext (I.evalG idx) (evalArgsTuple I (sig.gArity idx) args hlen hargs σ)
  | .choose bs =>
    have hτ : Ty.int = τ := by cases ht; rfl
    have hbs : ∀ b ∈ bs, HasType Γ b .kleene := by cases ht with | choose h => exact h
    hτ ▸ PlotkinFlat.ext (PlotkinFlat.semchoose bs.length)
      (PlotkinFlat.tupleFin fun i : Fin bs.length ↦
        evalTerm I bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) σ)
  | .kond b u v =>
    have hτ : Ty.real = τ := by cases ht; rfl
    have hb : HasType Γ b .kleene := by cases ht with | kond h _ _ => exact h
    have hu : HasType Γ u .real := by cases ht with | kond _ h _ => exact h
    have hv : HasType Γ v .real := by cases ht with | kond _ _ h => exact h
    hτ ▸ PlotkinFlat.ext1 PlotkinFlat.semkond
      (evalTerm I b hb σ) (evalTerm I u hu σ) (evalTerm I v hv σ)
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt); omega)

/-- Evaluate an argument list `args` into `PlotkinFlat (TupleVal tys)`. -/
noncomputable def evalArgsTuple {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} :
    (tys : List InputTy) → (args : List (Term sig)) → (hlen : args.length = tys.length) →
    (∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy) →
    State Γ → PlotkinFlat (TupleVal tys)
  | [], [], _, _, _ => PlotkinFlat.pure PUnit.unit
  | τ :: rest, a :: as, hlen, hargs, σ =>
    have ha : HasType Γ a τ.toTy := hargs ⟨0, by simp⟩
    have hlen' : as.length = rest.length := by simpa using hlen
    have has : ∀ i : Fin as.length, HasType Γ as[i] (rest[i.1]'(hlen' ▸ i.2)).toTy :=
      fun i ↦ hargs ⟨i.1 + 1, by simp [i.isLt]⟩
    PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs))
      (evalTerm I a ha σ) (evalArgsTuple I rest as hlen' has σ)
  | [], _ :: _, hlen, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _ => absurd hlen (by simp)
termination_by _ args _ _ _ => sizeOf args
end

/-! #### Definitional Simplification Lemmas for `evalTerm` -/

@[simp]
theorem evalTerm_intLit {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (k : ℤ) (σ : State Γ) :
    evalTerm I (.intLit k) (.intLit k) σ = PlotkinFlat.pure k := by
  rw [evalTerm]

@[simp]
theorem evalTerm_kleeneLit {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (b : Kleene)
    (σ : State Γ) :
    evalTerm I (.kleeneLit b) (.kleeneLit b) σ = PlotkinFlat.pure b := by
  rw [evalTerm]

@[simp]
theorem evalTerm_var {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) (σ : State Γ) :
    evalTerm I (.var x) (.var hx) σ = PlotkinFlat.pure (σ.getVar hx) := by
  rw [evalTerm]

theorem evalTerm_arrLit {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {ts : List (Term sig)}
    (hn : 0 < ts.length) (hts : ∀ u ∈ ts, HasType Γ u .real) (σ : State Γ) :
    evalTerm I (.arrLit ts) (.arrLit hn hts) σ =
      PlotkinFlat.tupleFin fun i : Fin ts.length ↦
        evalTerm I ts[i] (hts ts[i] (List.getElem_mem i.isLt)) σ := by
  rw [evalTerm]; simp only [hn, ↓reduceDIte]; rfl

theorem evalTerm_arrGet {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t m : Term sig} {n : ℕ+}
    (hm : HasType Γ m .int) (ht : HasType Γ t (.realArr n)) (σ : State Γ) :
    evalTerm I (.arrGet t m) (.arrGet hm ht) σ =
      PlotkinFlat.extPair
        (fun a k ↦ PlotkinFlat.embed (fun p : (Fin n.val → ℝ) × ℤ ↦ PlotkinFlat.semproj p.1 p.2)
          (a, k))
        (evalTerm I t ht σ) (evalTerm I m hm σ) := by
  rw [evalTerm]
  have hty : inferTy Γ t = some (.realArr n) := inferTy_eq_some_iff_hasType.mpr ht
  split
  · rename_i n' heq
    have hnn : n' = n := by
      have := Option.some.inj (heq.symm.trans hty); cases this; rfl
    subst hnn; rfl
  all_goals (rename_i hbad; rw [hty] at hbad; cases hbad)

theorem evalTerm_binOp {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {op : BinOp}
    {t₁ t₂ : Term sig} {τ τ' : Ty} (hop : BinTy op τ τ')
    (h1 : HasType Γ t₁ τ) (h2 : HasType Γ t₂ τ) (σ : State Γ) :
    evalTerm I (.binOp op t₁ t₂) (.binOp hop h1 h2) σ =
      PlotkinFlat.extPair
        (fun a b ↦ PlotkinFlat.embed (fun p : τ.Val × τ.Val ↦ evalBinOpVal op τ τ' hop p.1 p.2)
          (a, b))
        (evalTerm I t₁ h1 σ) (evalTerm I t₂ h2 σ) := by
  rw [evalTerm]
  have hty : inferTy Γ t₁ = some τ := inferTy_eq_some_iff_hasType.mpr h1
  split
  · rename_i τ₀ heq
    have hτ : τ₀ = τ := Option.some.inj (heq.symm.trans hty)
    subst hτ; rfl
  · rename_i hbad; rw [hty] at hbad; cases hbad

theorem evalTerm_unOp {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {op : UnOp}
    {t : Term sig} {τ τ' : Ty} (hop : UnTy op τ τ') (ht : HasType Γ t τ) (σ : State Γ) :
    evalTerm I (.unOp op t) (.unOp hop ht) σ =
      PlotkinFlat.ext (PlotkinFlat.embed (evalUnOpVal op τ τ' hop)) (evalTerm I t ht σ) := by
  rw [evalTerm]
  have hty : inferTy Γ t = some τ := inferTy_eq_some_iff_hasType.mpr ht
  split
  · rename_i τ₀ heq
    have hτ : τ₀ = τ := Option.some.inj (heq.symm.trans hty)
    subst hτ; rfl
  · rename_i hbad; rw [hty] at hbad; cases hbad

theorem evalTerm_callF {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {idx : Fin sig.numF}
    {args : List (Term sig)} (hlen : args.length = (sig.fArity idx).length)
    (hargs : ∀ i : Fin args.length,
      HasType Γ args[i] ((sig.fArity idx)[i.1]'(hlen ▸ i.2)).toTy) (σ : State Γ) :
    evalTerm I (.callF idx args) (.callF hlen hargs) σ =
      PlotkinFlat.ext (PlotkinFlat.embed (I.evalF idx))
        (evalArgsTuple I (sig.fArity idx) args hlen hargs σ) := by
  rw [evalTerm]

theorem evalTerm_callG {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {idx : Fin sig.numG}
    {args : List (Term sig)} (hlen : args.length = (sig.gArity idx).length)
    (hargs : ∀ i : Fin args.length,
      HasType Γ args[i] ((sig.gArity idx)[i.1]'(hlen ▸ i.2)).toTy) (σ : State Γ) :
    evalTerm I (.callG idx args) (.callG hlen hargs) σ =
      PlotkinFlat.ext (I.evalG idx)
        (evalArgsTuple I (sig.gArity idx) args hlen hargs σ) := by
  rw [evalTerm]

theorem evalTerm_choose {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {bs : List (Term sig)}
    (hbs : ∀ b ∈ bs, HasType Γ b .kleene) (σ : State Γ) :
    evalTerm I (.choose bs) (.choose hbs) σ =
      PlotkinFlat.ext (PlotkinFlat.semchoose bs.length)
        (PlotkinFlat.tupleFin fun i : Fin bs.length ↦
          evalTerm I bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) σ) := by
  rw [evalTerm]

theorem evalTerm_kond {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {b u v : Term sig}
    (hb : HasType Γ b .kleene) (hu : HasType Γ u .real) (hv : HasType Γ v .real) (σ : State Γ) :
    evalTerm I (.kond b u v) (.kond hb hu hv) σ =
      PlotkinFlat.ext1 PlotkinFlat.semkond
        (evalTerm I b hb σ) (evalTerm I u hu σ) (evalTerm I v hv σ) := by
  rw [evalTerm]

/-- **Lemma 4.3** (`l:Computable_Term`): the denotation of every well-typed term in `ERC(F, G)`
under a computable interpretation `I` is a computable partial multi-valued function. -/
theorem evalTerm_isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    {Γ : Ctx} {t : Term sig} {τ : Ty} (ht : HasType Γ t τ) :
    IsComputablePlotkin (stateRep Γ) (tyRep τ) (evalTerm I t ht) := by
  have htuple : ∀ (tys : List InputTy) (args : List (Term sig))
      (hlen : args.length = tys.length)
      (hargs : ∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy),
      (∀ i : Fin args.length,
        IsComputablePlotkin (stateRep Γ) (tyRep (tys[i.1]'(hlen ▸ i.2)).toTy)
          (evalTerm I args[i] (hargs i))) →
      IsComputablePlotkin (stateRep Γ) (tupleRep tys)
        (evalArgsTuple I tys args hlen hargs) := by
    intro tys
    induction tys with
    | nil =>
      intro args hlen hargs _
      cases args with
      | nil =>
        have hnil : evalArgsTuple I [] [] hlen hargs = fun _ ↦ PlotkinFlat.pure PUnit.unit :=
          funext fun _ ↦ by rw [evalArgsTuple]
        rw [hnil]
        refine ⟨fun _ ↦ Part.some (fun _ ↦ 0), IsType2Computable.const (Computable.const 0),
          fun _ _ _ _ ↦ ⟨fun _ ↦ 0, Part.mem_some _, PUnit.unit,
            PlotkinFlat.mem_pure_iff.mpr rfl, mem_unitRep_iff.mpr fun _ ↦ rfl⟩⟩
      | cons _ _ => simp at hlen
    | cons ty rest ih =>
      intro args hlen hargs hcomp
      cases args with
      | nil => simp at hlen
      | cons a as =>
        have ha : IsComputablePlotkin (stateRep Γ) (inputTyRep ty)
            (evalTerm I a (hargs ⟨0, by simp⟩)) := hcomp ⟨0, by simp⟩
        have hlen' : as.length = rest.length := by simpa using hlen
        have has : ∀ i : Fin as.length, HasType Γ as[i] (rest[i.1]'(hlen' ▸ i.2)).toTy :=
          fun i ↦ hargs ⟨i.1 + 1, by simp [i.isLt]⟩
        have hrest := ih as hlen' has fun i ↦ hcomp ⟨i.1 + 1, by simp [i.isLt]⟩
        have hcons : evalArgsTuple I (ty :: rest) (a :: as) hlen hargs =
            fun σ ↦ PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs))
              (evalTerm I a (hargs ⟨0, by simp⟩) σ) (evalArgsTuple I rest as hlen' has σ) :=
          funext fun σ ↦ by rw [evalArgsTuple]; rfl
        rw [hcons]
        exact isComputablePlotkin_pair ha hrest
  induction ht with
  | intLit k =>
    have heq : evalTerm I (.intLit k) (.intLit k) =
        PlotkinFlat.embed (fun _ : State Γ ↦ Flat.val k) :=
      funext fun σ ↦ evalTerm_intLit I k σ
    rw [heq]; exact isComputablePlotkin_embed (isComputablePartial_const_int (stateRep Γ) k)
  | kleeneLit b =>
    have heq : evalTerm I (.kleeneLit b) (.kleeneLit b) =
        PlotkinFlat.embed (fun _ : State Γ ↦ Flat.val b) :=
      funext fun σ ↦ evalTerm_kleeneLit I b σ
    rw [heq]; exact isComputablePlotkin_embed (isComputablePartial_const_kleene (stateRep Γ) b)
  | arrLit hn hts ih =>
    have heq : evalTerm I (.arrLit _) (.arrLit hn hts) =
        fun σ ↦ PlotkinFlat.tupleFin fun i : Fin _ ↦
          evalTerm I _ (hts _ (List.getElem_mem i.isLt)) σ :=
      funext fun σ ↦ evalTerm_arrLit I hn hts σ
    rw [heq]
    exact isComputablePlotkin_tupleFin fun i ↦ ih _ (List.getElem_mem i.isLt)
  | var hx =>
    have heq : evalTerm I (.var _) (.var hx) =
        PlotkinFlat.embed (fun σ : State Γ ↦ Flat.val (σ.getVar hx)) :=
      funext fun σ ↦ evalTerm_var I hx σ
    rw [heq]; exact isComputablePlotkin_embed (isComputablePartial_getVar hx)
  | arrGet hm ht ihm iht =>
    have heq : evalTerm I (.arrGet _ _) (.arrGet hm ht) =
        fun σ ↦ PlotkinFlat.extPair
          (fun a k ↦ PlotkinFlat.embed (fun p : (Fin _ → ℝ) × ℤ ↦ PlotkinFlat.semproj p.1 p.2)
            (a, k))
          (evalTerm I _ ht σ) (evalTerm I _ hm σ) :=
      funext fun σ ↦ evalTerm_arrGet I hm ht σ
    rw [heq]
    exact isComputablePlotkin_extPair iht ihm
      (isComputablePlotkin_embed (isComputablePartial_semproj realRep))
  | binOp hop h1 h2 ih1 ih2 =>
    have heq : evalTerm I (.binOp _ _ _) (.binOp hop h1 h2) =
        fun σ ↦ PlotkinFlat.extPair
          (fun a b ↦ PlotkinFlat.embed (fun p ↦ evalBinOpVal _ _ _ hop p.1 p.2) (a, b))
          (evalTerm I _ h1 σ) (evalTerm I _ h2 σ) :=
      funext fun σ ↦ evalTerm_binOp I hop h1 h2 σ
    rw [heq]
    exact isComputablePlotkin_extPair ih1 ih2
      (isComputablePlotkin_embed (isComputablePartial_evalBinOpVal hop))
  | unOp hop ht ih =>
    have heq : evalTerm I (.unOp _ _) (.unOp hop ht) =
        fun σ ↦ PlotkinFlat.ext (PlotkinFlat.embed (evalUnOpVal _ _ _ hop)) (evalTerm I _ ht σ) :=
      funext fun σ ↦ evalTerm_unOp I hop ht σ
    rw [heq]
    exact isComputablePlotkin_ext ih
      (isComputablePlotkin_embed (isComputablePartial_evalUnOpVal hop))
  | callF hlen hargs ih =>
    have heq : evalTerm I (.callF _ _) (.callF hlen hargs) =
        fun σ ↦ PlotkinFlat.ext (PlotkinFlat.embed (I.evalF _))
          (evalArgsTuple I _ _ hlen hargs σ) :=
      funext fun σ ↦ evalTerm_callF I hlen hargs σ
    rw [heq]
    exact isComputablePlotkin_ext (htuple _ _ hlen hargs ih)
      (isComputablePlotkin_embed (hI.1 _))
  | callG hlen hargs ih =>
    have heq : evalTerm I (.callG _ _) (.callG hlen hargs) =
        fun σ ↦ PlotkinFlat.ext (I.evalG _) (evalArgsTuple I _ _ hlen hargs σ) :=
      funext fun σ ↦ evalTerm_callG I hlen hargs σ
    rw [heq]
    exact isComputablePlotkin_ext (htuple _ _ hlen hargs ih) (hI.2 _)
  | choose hbs ih =>
    have heq : evalTerm I (.choose _) (.choose hbs) =
        fun σ ↦ PlotkinFlat.ext (PlotkinFlat.semchoose _)
          (PlotkinFlat.tupleFin fun i ↦ evalTerm I _ (hbs _ (List.getElem_mem i.isLt)) σ) :=
      funext fun σ ↦ evalTerm_choose I hbs σ
    rw [heq]
    exact isComputablePlotkin_ext
      (isComputablePlotkin_tupleFin fun i ↦ ih _ (List.getElem_mem i.isLt))
      (isComputablePlotkin_semchoose _)
  | kond hb hu hv ihb ihu ihv =>
    have heq : evalTerm I (.kond _ _ _) (.kond hb hu hv) =
        fun σ ↦ PlotkinFlat.ext1 PlotkinFlat.semkond
          (evalTerm I _ hb σ) (evalTerm I _ hu σ) (evalTerm I _ hv σ) :=
      funext fun σ ↦ evalTerm_kond I hb hu hv σ
    rw [heq]
    exact isComputablePlotkin_semkond ihb ihu ihv

/-! ### 5. Denotational Semantics of Commands (`Definition 4.4`) and Lemma 4.6 -/

/-- Denotational semantics `⟦Γ ⊢ S ▷ Γ'⟧ : State Γ → ℙ(State Γ'_⊥)` (`Definition 4.4`). -/
noncomputable def evalCmd {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx}
    (S : Cmd sig) (hS : CmdWellFormed Γ S Γ') (σ : State Γ) : PlotkinFlat (State Γ') :=
  match S with
  | .skip =>
    have hΓ : Γ = Γ' := by cases hS; rfl
    hΓ ▸ PlotkinFlat.pure σ
  | .assign x t =>
    have hΓ : Γ = Γ' := by cases hS; rfl
    match hx : Γ.lookup x with
    | some τ =>
      have ht : HasType Γ t τ := by
        cases hS with
        | assign ht' hx' =>
          have e := Option.some.inj (hx.symm.trans hx')
          exact e ▸ ht'
      hΓ ▸ PlotkinFlat.ext (fun v ↦ PlotkinFlat.pure (σ.setVar hx v)) (evalTerm I t ht σ)
    | none =>
      absurd hS (fun h ↦ by cases h with | assign _ hx' => rw [hx'] at hx; cases hx)
  | .arrAssign x m t =>
    have hΓ : Γ = Γ' := by cases hS; rfl
    match hx : Γ.lookup x with
    | some (.realArr n) =>
      have hm : HasType Γ m .int := by cases hS with | arrAssign hm' _ _ => exact hm'
      have ht : HasType Γ t .real := by cases hS with | arrAssign _ ht' _ => exact ht'
      hΓ ▸ PlotkinFlat.extPair
        (fun k r ↦
          PlotkinFlat.ext (fun a' ↦ PlotkinFlat.pure (σ.setVar hx a'))
            (PlotkinFlat.embed (fun p : (Fin n.val → ℝ) × ℤ × ℝ ↦
              PlotkinFlat.semupdate p.1 p.2.1 p.2.2) (σ.getVar hx, k, r)))
        (evalTerm I m hm σ) (evalTerm I t ht σ)
    | none =>
      absurd hS (fun h ↦ by cases h with | arrAssign _ _ hx' => rw [hx'] at hx; cases hx)
    | some .int | some .real | some .kleene =>
      absurd hS (fun h ↦ by cases h with | arrAssign _ _ hx' => rw [hx'] at hx; cases hx)
  | .letDecl x τ t =>
    have hΓ : Γ ++ [(x, τ)] = Γ' := by cases hS; rfl
    have ht : HasType Γ t τ := by cases hS with | letDecl _ ht' => exact ht'
    hΓ ▸ PlotkinFlat.ext (fun v ↦ PlotkinFlat.pure (σ.extend x v)) (evalTerm I t ht σ)
  | .seq S₁ S₂ =>
    match h1 : inferCmdCtx Γ S₁ with
    | some Γ₁ =>
      have hS₁ : CmdWellFormed Γ S₁ Γ₁ := inferCmdCtx_eq_some_iff_cmdWellFormed.mp h1
      have hS₂ : CmdWellFormed Γ₁ S₂ Γ' := by
        cases hS with
        | seq ha hb =>
          have e := CmdWellFormed.unique hS₁ ha
          exact e ▸ hb
      PlotkinFlat.ext (evalCmd I S₂ hS₂) (evalCmd I S₁ hS₁ σ)
    | none =>
      absurd hS (fun h ↦ by
        cases h with
        | seq ha _ =>
          rw [inferCmdCtx_eq_some_iff_cmdWellFormed.mpr ha] at h1; cases h1)
  | .ite b S₁ S₂ =>
    have hΓ : Γ = Γ' := by cases hS; rfl
    match h1 : inferCmdCtx Γ S₁ with
    | none =>
      absurd hS (fun h ↦ by
        cases h with
        | ite _ ha _ => rw [inferCmdCtx_eq_some_iff_cmdWellFormed.mpr ha] at h1; cases h1)
    | some Γ₁ =>
      match h2 : inferCmdCtx Γ S₂ with
      | none =>
        absurd hS (fun h ↦ by
          cases h with
          | ite _ _ hb => rw [inferCmdCtx_eq_some_iff_cmdWellFormed.mpr hb] at h2; cases h2)
      | some Γ₂ =>
        have hb : HasType Γ b .kleene := by cases hS with | ite hb' _ _ => exact hb'
        have hS₁ : CmdWellFormed Γ S₁ Γ₁ := inferCmdCtx_eq_some_iff_cmdWellFormed.mp h1
        have hS₂ : CmdWellFormed Γ S₂ Γ₂ := inferCmdCtx_eq_some_iff_cmdWellFormed.mp h2
        let p₁ := PlotkinFlat.ext (fun δ ↦ PlotkinFlat.pure (State.restrictEq hS₁.exists_append δ))
          (evalCmd I S₁ hS₁ σ)
        let p₂ := PlotkinFlat.ext (fun δ ↦ PlotkinFlat.pure (State.restrictEq hS₂.exists_append δ))
          (evalCmd I S₂ hS₂ σ)
        hΓ ▸ PlotkinFlat.ext1 PlotkinFlat.semcond (evalTerm I b hb σ) p₁ p₂
  | .whileLoop b S =>
    have hΓ : Γ = Γ' := by cases hS; rfl
    match h1 : inferCmdCtx Γ S with
    | some Γ₁ =>
      have hb : HasType Γ b .kleene := by cases hS with | whileLoop hb' _ => exact hb'
      have hS₁ : CmdWellFormed Γ S Γ₁ := inferCmdCtx_eq_some_iff_cmdWellFormed.mp h1
      let step : State Γ → PlotkinFlat (State Γ) := fun δ ↦
        PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hS₁.exists_append γ))
          (evalCmd I S hS₁ δ)
      hΓ ▸ PlotkinFlat.whileLfp (evalTerm I b hb) step σ
    | none =>
      absurd hS (fun h ↦ by
        cases h with
        | whileLoop _ ha =>
          rw [inferCmdCtx_eq_some_iff_cmdWellFormed.mpr ha] at h1; cases h1)

/-! #### Definitional Simplification Lemmas for `evalCmd` -/

@[simp]
theorem evalCmd_skip {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (σ : State Γ) :
    evalCmd I .skip (.skip Γ) σ = PlotkinFlat.pure σ := rfl

theorem evalCmd_assign {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x : Var} {t : Term sig}
    {τ : Ty} (ht : HasType Γ t τ) (hx : Γ.lookup x = some τ) (σ : State Γ) :
    evalCmd I (.assign x t) (.assign ht hx) σ =
      PlotkinFlat.ext (fun v ↦ PlotkinFlat.pure (σ.setVar hx v)) (evalTerm I t ht σ) := by
  unfold evalCmd
  split
  · rename_i τ' heq
    have hτ : τ' = τ := Option.some.inj (heq.symm.trans hx)
    subst hτ; rfl
  · rename_i hbad; rw [hx] at hbad; cases hbad

theorem evalCmd_arrAssign {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x : Var} {m t : Term sig}
    {n : ℕ+} (hm : HasType Γ m .int) (ht : HasType Γ t .real)
    (hx : Γ.lookup x = some (.realArr n)) (σ : State Γ) :
    evalCmd I (.arrAssign x m t) (.arrAssign hm ht hx) σ =
      PlotkinFlat.extPair
        (fun k r ↦
          PlotkinFlat.ext (fun a' ↦ PlotkinFlat.pure (σ.setVar hx a'))
            (PlotkinFlat.embed (fun p : (Fin n.val → ℝ) × ℤ × ℝ ↦
              PlotkinFlat.semupdate p.1 p.2.1 p.2.2) (σ.getVar hx, k, r)))
        (evalTerm I m hm σ) (evalTerm I t ht σ) := by
  unfold evalCmd
  split
  · rename_i n' heq
    have hnn : n' = n := by
      have := Option.some.inj (heq.symm.trans hx); cases this; rfl
    subst hnn; rfl
  all_goals (rename_i hbad; rw [hx] at hbad; cases hbad)

theorem evalCmd_letDecl {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x : Var} {τ : Ty}
    {t : Term sig} (hfresh : x ∉ Γ.dom) (ht : HasType Γ t τ) (σ : State Γ) :
    evalCmd I (.letDecl x τ t) (.letDecl hfresh ht) σ =
      PlotkinFlat.ext (fun v ↦ PlotkinFlat.pure (σ.extend x v)) (evalTerm I t ht σ) := rfl

theorem evalCmd_seq {sig : ExtSig} (I : ExtInterp sig) {Γ Γ₁ Γ₂ : Ctx} {S₁ S₂ : Cmd sig}
    (h1 : CmdWellFormed Γ S₁ Γ₁) (h2 : CmdWellFormed Γ₁ S₂ Γ₂) (σ : State Γ) :
    evalCmd I (.seq S₁ S₂) (.seq h1 h2) σ =
      PlotkinFlat.ext (evalCmd I S₂ h2) (evalCmd I S₁ h1 σ) := by
  conv_lhs => unfold evalCmd
  have hi := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr h1
  split
  · rename_i Γ₁' heq
    have hΓ : Γ₁' = Γ₁ := Option.some.inj (heq.symm.trans hi)
    subst hΓ; rfl
  · rename_i hbad; rw [hi] at hbad; cases hbad

theorem evalCmd_ite {sig : ExtSig} (I : ExtInterp sig) {Γ Γ₁ Γ₂ : Ctx} {b : Term sig}
    {S₁ S₂ : Cmd sig} (hb : HasType Γ b .kleene)
    (h1 : CmdWellFormed Γ S₁ Γ₁) (h2 : CmdWellFormed Γ S₂ Γ₂) (σ : State Γ) :
    evalCmd I (.ite b S₁ S₂) (.ite hb h1 h2) σ =
      PlotkinFlat.ext1 PlotkinFlat.semcond (evalTerm I b hb σ)
        (PlotkinFlat.ext (fun δ ↦ PlotkinFlat.pure (State.restrictEq h1.exists_append δ))
          (evalCmd I S₁ h1 σ))
        (PlotkinFlat.ext (fun δ ↦ PlotkinFlat.pure (State.restrictEq h2.exists_append δ))
          (evalCmd I S₂ h2 σ)) := by
  conv_lhs => unfold evalCmd
  have hi1 := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr h1
  have hi2 := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr h2
  split
  · rename_i hbad; rw [hi1] at hbad; cases hbad
  · rename_i Γ₁' heq1
    have hΓ1 : Γ₁' = Γ₁ := Option.some.inj (heq1.symm.trans hi1)
    subst hΓ1
    split
    · rename_i hbad; rw [hi2] at hbad; cases hbad
    · rename_i Γ₂' heq2
      have hΓ2 : Γ₂' = Γ₂ := Option.some.inj (heq2.symm.trans hi2)
      subst hΓ2; rfl

theorem evalCmd_whileLoop {sig : ExtSig} (I : ExtInterp sig) {Γ Γ₁ : Ctx} {b : Term sig}
    {S : Cmd sig} (hb : HasType Γ b .kleene) (hS : CmdWellFormed Γ S Γ₁) (σ : State Γ) :
    evalCmd I (.whileLoop b S) (.whileLoop hb hS) σ =
      PlotkinFlat.whileLfp (evalTerm I b hb)
        (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hS.exists_append γ))
          (evalCmd I S hS δ)) σ := by
  conv_lhs => unfold evalCmd
  have hi := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr hS
  split
  · rename_i Γ₁' heq
    have hΓ : Γ₁' = Γ₁ := Option.some.inj (heq.symm.trans hi)
    subst hΓ; rfl
  · rename_i hbad; rw [hi] at hbad; cases hbad

/-- Variable scoping identity (`Section 5.1.2`): `⟦{S}⟧ = (·|_Γ)‡† ∘ ⟦S⟧`. -/
theorem evalCmd_scope {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx} {S : Cmd sig}
    (hS : CmdWellFormed Γ S Γ') (σ : State Γ) :
    evalCmd I (Cmd.scope S) (.ite (.kleeneLit .tt) hS (.skip Γ)) σ =
      PlotkinFlat.ext (fun δ ↦ PlotkinFlat.pure (State.restrictEq hS.exists_append δ))
        (evalCmd I S hS σ) := by
  dsimp only [Cmd.scope_def]
  rw [evalCmd_ite I (.kleeneLit .tt) hS (.skip Γ) σ, evalTerm_kleeneLit]
  apply PlotkinFlat.ext_set; intro c
  cases c with
  | bot => rw [PlotkinFlat.bot_mem_ext1_iff]; simp [PlotkinFlat.semcond_tt]
  | val δ => rw [PlotkinFlat.val_mem_ext1_iff]; simp [PlotkinFlat.semcond_tt]

/-- **Lemma 4.6** (`l:Computable_Command`): the denotation of every well-formed command in
`ERC(F, G)` under a computable interpretation `I` is a computable partial multi-valued function. -/
theorem evalCmd_isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    {Γ Γ' : Ctx} {S : Cmd sig} (hS : CmdWellFormed Γ S Γ') :
    IsComputablePlotkin (stateRep Γ) (stateRep Γ') (evalCmd I S hS) := by
  induction hS with
  | skip Γ =>
    exact isComputablePlotkin_embed (isComputablePartial_id (stateRep Γ))
  | assign ht hx =>
    have heq : evalCmd I (.assign _ _) (.assign ht hx) =
        fun σ ↦ PlotkinFlat.extPair
          (fun δ v ↦ PlotkinFlat.embed (fun p : State _ × _ ↦ .val (p.1.setVar hx p.2)) (δ, v))
          (PlotkinFlat.pure σ) (evalTerm I _ ht σ) := by
      funext σ; rw [evalCmd_assign I ht hx σ]; apply PlotkinFlat.ext_set; intro c
      cases c with
      | bot => rw [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_extPair_iff]; simp
      | val δ => rw [PlotkinFlat.val_mem_ext_iff, PlotkinFlat.val_mem_extPair_iff]; simp
    rw [heq]
    exact isComputablePlotkin_extPair
      (isComputablePlotkin_embed (isComputablePartial_id (stateRep _)))
      (evalTerm_isComputable hI ht)
      (isComputablePlotkin_embed (isComputablePartial_setVar hx))
  | arrAssign hm ht hx =>
    rename_i Γ x m t n
    have hget := isComputablePlotkin_embed (isComputablePartial_getVar hx)
    have harg1 := isComputablePlotkin_pair hget (evalTerm_isComputable hI hm)
    have hupd_arr := isComputablePlotkin_extPair harg1 (evalTerm_isComputable hI ht)
      (isComputablePlotkin_embed (isComputablePartial_semupdate realRep))
    have hset := isComputablePlotkin_extPair
      (isComputablePlotkin_embed (isComputablePartial_id (stateRep Γ)))
      hupd_arr
      (isComputablePlotkin_embed (isComputablePartial_setVar hx))
    have heq : (fun σ : State Γ ↦ PlotkinFlat.extPair
        (fun δ a' ↦ PlotkinFlat.embed (fun p : State Γ × (Fin n.val → ℝ) ↦ .val (p.1.setVar hx p.2))
          (δ, a'))
        (PlotkinFlat.embed (fun s : State Γ ↦ .val s) σ)
        (PlotkinFlat.extPair
          (fun am r ↦ PlotkinFlat.embed
            (fun p : ((Fin n.val → ℝ) × ℤ) × ℝ ↦ PlotkinFlat.semupdate p.1.1 p.1.2 p.2) (am, r))
          (PlotkinFlat.extPair (fun a k ↦ PlotkinFlat.pure (a, k))
            (PlotkinFlat.embed (fun s : State Γ ↦ .val (s.getVar hx)) σ) (evalTerm I m hm σ))
          (evalTerm I t ht σ))) =
        evalCmd I (.arrAssign x m t) (.arrAssign hm ht hx) := by
      funext σ; rw [evalCmd_arrAssign I hm ht hx σ]; apply PlotkinFlat.ext_set; intro c
      have hp1 : PlotkinFlat.embed (fun s : State Γ ↦ Flat.val s) σ = PlotkinFlat.pure σ := rfl
      have hp2 : PlotkinFlat.embed (fun s : State Γ ↦ Flat.val (s.getVar hx)) σ =
          PlotkinFlat.pure (σ.getVar hx) := rfl
      rw [hp1, hp2]
      cases c with
      | bot =>
        simp only [PlotkinFlat.bot_mem_extPair_iff, PlotkinFlat.val_mem_extPair_iff,
          PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.mem_embed_iff, PlotkinFlat.mem_pure_iff,
          reduceCtorEq, Flat.val.injEq, false_or]
        constructor
        · rintro (((hm_b | ⟨a, k, rfl, hk, hbot⟩) | ht_b |
              ⟨⟨a, k⟩, r, ⟨a', k', rfl, hk, hpair⟩, hr, hupd⟩) | ⟨δ', _, a', _, hbot⟩)
          · exact Or.inl hm_b
          · exact False.elim hbot
          · exact Or.inr (Or.inl ht_b)
          · cases hpair; exact Or.inr (Or.inr ⟨k, r, hk, hr, Or.inl hupd⟩)
          · exact False.elim hbot
        · rintro (hm_b | ht_b | ⟨k, r, hk, hr, hupd | ⟨a', _, hbot⟩⟩)
          · exact Or.inl (Or.inl (Or.inl hm_b))
          · exact Or.inl (Or.inr (Or.inl ht_b))
          · exact Or.inl (Or.inr (Or.inr
              ⟨(σ.getVar hx, k), r, ⟨σ.getVar hx, k, rfl, hk, rfl⟩, hr, hupd⟩))
          · exact False.elim hbot
      | val δ =>
        simp only [PlotkinFlat.val_mem_extPair_iff, PlotkinFlat.val_mem_ext_iff,
          PlotkinFlat.mem_embed_iff, PlotkinFlat.mem_pure_iff, Flat.val.injEq]
        constructor
        · rintro ⟨δ', a', rfl, ⟨⟨a, k⟩, r, ⟨a0, k', rfl, hk', hpair⟩, hr, hupd⟩, rfl⟩
          cases hpair
          exact ⟨k, r, hk', hr, a', hupd, rfl⟩
        · rintro ⟨k, r, hk, hr, a', hupd, rfl⟩
          exact ⟨σ, a', rfl, ⟨(σ.getVar hx, k), r, ⟨σ.getVar hx, k, rfl, hk, rfl⟩, hr, hupd⟩, rfl⟩
    rw [← heq]
    exact hset
  | letDecl hfresh ht =>
    rename_i Γ x τ t
    have heq : evalCmd I (.letDecl x τ t) (.letDecl hfresh ht) =
        fun σ ↦ PlotkinFlat.extPair
          (fun δ v ↦ PlotkinFlat.embed (fun p : State Γ × τ.Val ↦ .val (p.1.extend x p.2)) (δ, v))
          (PlotkinFlat.pure σ) (evalTerm I t ht σ) := by
      funext σ; rw [evalCmd_letDecl I hfresh ht σ]; apply PlotkinFlat.ext_set; intro c
      cases c with
      | bot => rw [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_extPair_iff]; simp
      | val δ => rw [PlotkinFlat.val_mem_ext_iff, PlotkinFlat.val_mem_extPair_iff]; simp
    rw [heq]
    exact isComputablePlotkin_extPair
      (isComputablePlotkin_embed (isComputablePartial_id (stateRep Γ)))
      (evalTerm_isComputable hI ht)
      (isComputablePlotkin_embed (isComputablePartial_extend x τ))
  | seq h1 h2 ih1 ih2 =>
    have heq : evalCmd I (.seq _ _) (.seq h1 h2) =
        fun σ ↦ PlotkinFlat.ext (evalCmd I _ h2) (evalCmd I _ h1 σ) :=
      funext fun σ ↦ evalCmd_seq I h1 h2 σ
    rw [heq]
    exact isComputablePlotkin_ext ih1 ih2
  | ite hb h1 h2 ih1 ih2 =>
    have heq : evalCmd I (.ite _ _ _) (.ite hb h1 h2) =
        fun σ ↦ PlotkinFlat.ext1 PlotkinFlat.semcond (evalTerm I _ hb σ)
          (PlotkinFlat.ext (PlotkinFlat.embed (fun δ ↦ .val (State.restrictEq h1.exists_append δ)))
            (evalCmd I _ h1 σ))
          (PlotkinFlat.ext (PlotkinFlat.embed (fun δ ↦ .val (State.restrictEq h2.exists_append δ)))
            (evalCmd I _ h2 σ)) :=
      funext fun σ ↦ evalCmd_ite I hb h1 h2 σ
    rw [heq]
    exact isComputablePlotkin_semcond (evalTerm_isComputable hI hb)
      (isComputablePlotkin_ext ih1
        (isComputablePlotkin_embed (isComputablePartial_restrictEq h1.exists_append)))
      (isComputablePlotkin_ext ih2
        (isComputablePlotkin_embed (isComputablePartial_restrictEq h2.exists_append)))
  | whileLoop hb hS ihS =>
    have heq : evalCmd I (.whileLoop _ _) (.whileLoop hb hS) =
        PlotkinFlat.whileLfp (evalTerm I _ hb)
          (fun δ ↦ PlotkinFlat.ext
            (PlotkinFlat.embed (fun γ ↦ .val (State.restrictEq hS.exists_append γ)))
            (evalCmd I _ hS δ)) :=
      funext fun σ ↦ evalCmd_whileLoop I hb hS σ
    rw [heq]
    exact isComputablePlotkin_whileLfp (evalTerm_isComputable hI hb)
      (isComputablePlotkin_ext ihS
        (isComputablePlotkin_embed (isComputablePartial_restrictEq hS.exists_append)))

/-! ### 6. Program Denotations (`Definition 4.7`), Theorem 4.8, Def. 4.9, Corollary 4.10 -/

/-- Denotation `⟦P_Z⟧ : TupleVal → ℙ(ℤ_⊥)` of a well-typed integer program (`Definition 4.7`). -/
noncomputable def denoteIntProg {sig : ExtSig} (I : ExtInterp sig) (P : IntProgram sig)
    (hP : P.WellTyped) (args : TupleVal (P.inputs.map Prod.snd)) : PlotkinFlat ℤ :=
  match hΓ' : inferCmdCtx (inputCtx P.inputs) P.body with
  | some Γ' =>
    have hbody : CmdWellFormed (inputCtx P.inputs) P.body Γ' :=
      inferCmdCtx_eq_some_iff_cmdWellFormed.mp hΓ'
    have hret : HasType Γ' P.ret .int := by
      obtain ⟨_, Γ'', hb'', hr''⟩ := hP
      exact (CmdWellFormed.unique hbody hb'') ▸ hr''
    PlotkinFlat.ext (evalTerm I P.ret hret)
      (evalCmd I P.body hbody (stateOfTuple P.inputs args))
  | none =>
    absurd hP (fun ⟨_, _, hb, _⟩ ↦ by
      rw [inferCmdCtx_eq_some_iff_cmdWellFormed.mpr hb] at hΓ'; cases hΓ')

theorem denoteIntProg_eq {sig : ExtSig} (I : ExtInterp sig) (P : IntProgram sig) (hP : P.WellTyped)
    {Γ' : Ctx} (hbody : CmdWellFormed (inputCtx P.inputs) P.body Γ')
    (hret : HasType Γ' P.ret .int) (args : TupleVal (P.inputs.map Prod.snd)) :
    denoteIntProg I P hP args =
      PlotkinFlat.ext (evalTerm I P.ret hret)
        (evalCmd I P.body hbody (stateOfTuple P.inputs args)) := by
  unfold denoteIntProg
  have hi := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr hbody
  split
  · rename_i Γ'' heq
    have hΓ : Γ'' = Γ' := Option.some.inj (heq.symm.trans hi)
    subst hΓ; rfl
  · rename_i hbad; rw [hi] at hbad; cases hbad

/-- Step function `p, x̄ ↦ ⟦u⟧† ∘ ⟦S⟧(p, x̄)` inside a well-typed real program. -/
noncomputable def evalRealProgStep {sig : ExtSig} (I : ExtInterp sig) (P : RealProgram sig)
    (hP : P.WellTyped) (arg : ℤ × TupleVal (P.inputs.map Prod.snd)) : PlotkinFlat ℝ :=
  match hΓ' : inferCmdCtx ((P.precVar, Ty.int) :: inputCtx P.inputs) P.body with
  | some Γ' =>
    have hbody : CmdWellFormed ((P.precVar, Ty.int) :: inputCtx P.inputs) P.body Γ' :=
      inferCmdCtx_eq_some_iff_cmdWellFormed.mp hΓ'
    have hret : HasType Γ' P.ret .real := by
      obtain ⟨_, Γ'', hb'', hr''⟩ := hP
      exact (CmdWellFormed.unique hbody hb'') ▸ hr''
    PlotkinFlat.ext (evalTerm I P.ret hret)
      (evalCmd I P.body hbody (stateOfPrecTuple P.precVar P.inputs arg))
  | none =>
    absurd hP (fun ⟨_, _, hb, _⟩ ↦ by
      rw [inferCmdCtx_eq_some_iff_cmdWellFormed.mpr hb] at hΓ'; cases hΓ')

theorem evalRealProgStep_eq {sig : ExtSig} (I : ExtInterp sig) (P : RealProgram sig)
    (hP : P.WellTyped) {Γ' : Ctx}
    (hbody : CmdWellFormed ((P.precVar, Ty.int) :: inputCtx P.inputs) P.body Γ')
    (hret : HasType Γ' P.ret .real) (arg : ℤ × TupleVal (P.inputs.map Prod.snd)) :
    evalRealProgStep I P hP arg =
      PlotkinFlat.ext (evalTerm I P.ret hret)
        (evalCmd I P.body hbody (stateOfPrecTuple P.precVar P.inputs arg)) := by
  unfold evalRealProgStep
  have hi := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr hbody
  split
  · rename_i Γ'' heq
    have hΓ : Γ'' = Γ' := Option.some.inj (heq.symm.trans hi)
    subst hΓ; rfl
  · rename_i hbad; rw [hi] at hbad; cases hbad

/-- Denotation `⟦P_R⟧ : TupleVal → ℝ_⊥` of a well-typed real program (`Definition 4.7`). -/
noncomputable def denoteRealProg {sig : ExtSig} (I : ExtInterp sig) (P : RealProgram sig)
    (hP : P.WellTyped) (args : TupleVal (P.inputs.map Prod.snd)) : Flat ℝ :=
  realLimitFlat (evalRealProgStep I P hP) args

/-- **Theorem 4.8 (integer programs)** (`t:computable`): the denotation of every well-typed
integer `ERC(F, G)` program under a computable interpretation is a computable partial integer
multi-valued function. -/
theorem denoteIntProg_isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    (P : IntProgram sig) (hP : P.WellTyped) :
    IsComputablePlotkin (tupleRep (P.inputs.map Prod.snd)) intRep (denoteIntProg I P hP) := by
  have ⟨_, Γ', hbody, hret⟩ := hP
  have heq : denoteIntProg I P hP =
      fun args ↦ PlotkinFlat.ext (evalTerm I P.ret hret)
        (PlotkinFlat.ext (evalCmd I P.body hbody)
          (PlotkinFlat.embed (fun a ↦ .val (stateOfTuple P.inputs a)) args)) := by
    funext args
    rw [denoteIntProg_eq I P hP hbody hret args]
    congr 1
    apply PlotkinFlat.ext_set; intro c
    cases c with
    | bot => rw [PlotkinFlat.bot_mem_ext_iff]; simp
    | val δ => rw [PlotkinFlat.val_mem_ext_iff]; simp
  rw [heq]
  exact isComputablePlotkin_ext
    (isComputablePlotkin_ext
      (isComputablePlotkin_embed (isComputablePartial_stateOfTuple P.inputs))
      (evalCmd_isComputable hI hbody))
    (evalTerm_isComputable hI hret)

/-- **Theorem 4.8 (real programs)** (`t:computable`): the denotation of every well-typed real
`ERC(F, G)` program under a computable interpretation is a computable partial real function. -/
theorem denoteRealProg_isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    (P : RealProgram sig) (hP : P.WellTyped) :
    IsComputablePartial (tupleRep (P.inputs.map Prod.snd)) realRep (denoteRealProg I P hP) := by
  have ⟨_, Γ', hbody, hret⟩ := hP
  have hstep : IsComputablePlotkin (intRep.prod (tupleRep (P.inputs.map Prod.snd))) realRep
      (evalRealProgStep I P hP) := by
    have heq : evalRealProgStep I P hP =
        fun arg ↦ PlotkinFlat.ext (evalTerm I P.ret hret)
          (PlotkinFlat.ext (evalCmd I P.body hbody)
            (PlotkinFlat.embed (fun a ↦ .val (stateOfPrecTuple P.precVar P.inputs a)) arg)) := by
      funext arg
      rw [evalRealProgStep_eq I P hP hbody hret arg]
      congr 1
      apply PlotkinFlat.ext_set; intro c
      cases c with
      | bot => rw [PlotkinFlat.bot_mem_ext_iff]; simp
      | val δ => rw [PlotkinFlat.val_mem_ext_iff]; simp
    rw [heq]
    exact isComputablePlotkin_ext
      (isComputablePlotkin_ext
        (isComputablePlotkin_embed (isComputablePartial_stateOfPrecTuple P.precVar P.inputs))
        (evalCmd_isComputable hI hbody))
      (evalTerm_isComputable hI hret)
  exact isComputablePartial_realLimitFlat hstep

/-- **Definition 4.9(1)**: a well-typed real program `P` realizes a partial real function `f` iff
`∀ x, f x ≤ ⟦P⟧ x`. -/
def RealProgram.Realizes {sig : ExtSig} (I : ExtInterp sig) (P : RealProgram sig)
    (hP : P.WellTyped) (f : TupleVal (P.inputs.map Prod.snd) → Flat ℝ) : Prop :=
  ∀ x, f x ≤ denoteRealProg I P hP x

/-- **Definition 4.9(2)**: a well-typed integer program `P` realizes a (possibly infinite) partial
integer multi-valued function `f` iff `∀ x, f x ⊑ ⟦P⟧ x ∨ ⟦P⟧ x ⊆ f x`. -/
def IntProgram.Realizes {sig : ExtSig} (I : ExtInterp sig) (P : IntProgram sig)
    (hP : P.WellTyped) (f : TupleVal (P.inputs.map Prod.snd) → Set (Flat ℤ)) : Prop :=
  ∀ x, EgliMilnerLe (f x) (denoteIntProg I P hP x).carrier ∨
    (denoteIntProg I P hP x).carrier ⊆ f x

/-- **Corollary 4.10 (real programs)**: every real-program-realizable partial real function is
computable. -/
theorem RealProgram.Realizes.isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    {P : RealProgram sig} {hP : P.WellTyped} {f : TupleVal (P.inputs.map Prod.snd) → Flat ℝ}
    (hreal : P.Realizes I hP f) :
    IsComputablePartial (tupleRep (P.inputs.map Prod.snd)) realRep f :=
  (denoteRealProg_isComputable hI P hP).of_le hreal

/-- **Corollary 4.10 (integer programs)**: every integer-program-realizable partial (possibly
infinite) integer multi-valued function is computable. -/
theorem IntProgram.Realizes.isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    {P : IntProgram sig} {hP : P.WellTyped} {f : TupleVal (P.inputs.map Prod.snd) → Set (Flat ℤ)}
    (hreal : P.Realizes I hP f) :
    IsComputableMulti (tupleRep (P.inputs.map Prod.snd)) intRep f :=
  (denoteIntProg_isComputable hI P hP).of_refinement hreal

/-- Extension by denotation of a real program (`Section 5.1.1`): `ERC(F ∪ {P}, G)`. -/
noncomputable def ExtInterp.extendByRealProg {sig : ExtSig} (I : ExtInterp sig)
    (P : RealProgram sig) (hP : P.WellTyped) :
    ExtInterp (sig.addF (P.inputs.map Prod.snd)) :=
  I.addF (denoteRealProg I P hP)

theorem ExtInterp.extendByRealProg_isComputable {sig : ExtSig} {I : ExtInterp sig}
    (hI : I.IsComputable) (P : RealProgram sig) (hP : P.WellTyped) :
    (I.extendByRealProg P hP).IsComputable :=
  I.addF_isComputable hI (denoteRealProg_isComputable hI P hP)

/-- Extension by denotation of an integer program (`Section 5.1.1`): `ERC(F, G ∪ {P})`. -/
noncomputable def ExtInterp.extendByIntProg {sig : ExtSig} (I : ExtInterp sig)
    (P : IntProgram sig) (hP : P.WellTyped) :
    ExtInterp (sig.addG (P.inputs.map Prod.snd)) :=
  I.addG (denoteIntProg I P hP)

theorem ExtInterp.extendByIntProg_isComputable {sig : ExtSig} {I : ExtInterp sig}
    (hI : I.IsComputable) (P : IntProgram sig) (hP : P.WellTyped) :
    (I.extendByIntProg P hP).IsComputable :=
  I.addG_isComputable hI (denoteIntProg_isComputable hI P hP)

theorem denoteRealProg_def {sig : ExtSig} (I : ExtInterp sig) (P : RealProgram sig)
    (hP : P.WellTyped) (args : TupleVal (P.inputs.map Prod.snd)) :
    denoteRealProg I P hP args = realLimitFlat (evalRealProgStep I P hP) args := rfl

theorem evalArgsTuple_nil {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    (hlen : ([] : List (Term sig)).length = ([] : List InputTy).length)
    (hargs : ∀ i : Fin ([] : List (Term sig)).length,
      HasType Γ ([] : List (Term sig))[i] (([] : List InputTy)[i.1]'i.2).toTy)
    (σ : State Γ) :
    evalArgsTuple I [] [] hlen hargs σ = PlotkinFlat.pure PUnit.unit := by
  conv_lhs => rw [evalArgsTuple]

theorem evalArgsTuple_cons {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    (τ : InputTy) (rest : List InputTy) (a : Term sig) (as : List (Term sig))
    (hlen : (a :: as).length = (τ :: rest).length)
    (hargs : ∀ i : Fin (a :: as).length,
      HasType Γ (a :: as)[i] ((τ :: rest)[i.1]'(hlen ▸ i.2)).toTy)
    (σ : State Γ) :
    evalArgsTuple I (τ :: rest) (a :: as) hlen hargs σ =
      PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs))
        (evalTerm I a (hargs ⟨0, by simp⟩) σ)
        (evalArgsTuple I rest as (by simpa using hlen)
          (fun i ↦ hargs ⟨i.1 + 1, by simp [i.isLt]⟩) σ) := by
  conv_lhs => rw [evalArgsTuple]
  rfl

theorem evalBinOpVal_add_real (h : BinTy .add .real .real) (x y : ℝ) :
    evalBinOpVal .add .real .real h x y = .val (x + y) := rfl
theorem evalBinOpVal_add_int (h : BinTy .add .int .int) (x y : ℤ) :
    evalBinOpVal .add .int .int h x y = .val (x + y) := rfl
theorem evalBinOpVal_intLe (h : BinTy .intLe .int .kleene) (x y : ℤ) :
    evalBinOpVal .intLe .int .kleene h x y = .val (intLeK x y) := rfl
theorem evalBinOpVal_intEq (h : BinTy .intEq .int .kleene) (x y : ℤ) :
    evalBinOpVal .intEq .int .kleene h x y = .val (intEqK x y) := rfl
theorem evalBinOpVal_realLt (h : BinTy .realLt .real .kleene) (x y : ℝ) :
    evalBinOpVal .realLt .real .kleene h x y = .val (ercLt x y) := rfl
theorem evalBinOpVal_realMul (h : BinTy .realMul .real .real) (x y : ℝ) :
    evalBinOpVal .realMul .real .real h x y = .val (x * y) := rfl
theorem evalBinOpVal_kland (h : BinTy .kland .kleene .kleene) (x y : Kleene) :
    evalBinOpVal .kland .kleene .kleene h x y = .val (Kleene.kland x y) := rfl
theorem evalBinOpVal_klor (h : BinTy .klor .kleene .kleene) (x y : Kleene) :
    evalBinOpVal .klor .kleene .kleene h x y = .val (Kleene.klor x y) := rfl

theorem evalUnOpVal_neg_real (h : UnTy .neg .real .real) (x : ℝ) :
    evalUnOpVal .neg .real .real h x = .val (-x) := rfl
theorem evalUnOpVal_neg_int (h : UnTy .neg .int .int) (x : ℤ) :
    evalUnOpVal .neg .int .int h x = .val (-x) := rfl
theorem evalUnOpVal_prec (h : UnTy .prec .int .real) (x : ℤ) :
    evalUnOpVal .prec .int .real h x = .val (iota x) := rfl
theorem evalUnOpVal_kneg (h : UnTy .kneg .kleene .kleene) (x : Kleene) :
    evalUnOpVal .kneg .kleene .kleene h x = .val (Kleene.kneg x) := rfl
theorem evalUnOpVal_inv (h : UnTy .inv .real .real) (x : ℝ) :
    evalUnOpVal .inv .real .real h x = realInvFlat x := rfl

end Papers.arxiv_1608_05787
