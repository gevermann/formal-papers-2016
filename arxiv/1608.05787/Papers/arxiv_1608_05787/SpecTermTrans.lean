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


public import Papers.arxiv_1608_05787.SpecValBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adequacy of `L(F, G)` for ERC Terms (`Lemma 6.4` and `Definition 6.5`)

Defines `transTerm` (`transTermAux`, `transArgsAux`) translating every well-typed `ERC(F, G)` term
`Γ ⊢ t : τ` into a specification formula in `L(F, G)` defining its Plotkin-powerdomain graph, and
proves **Lemma 6.4** (`transTerm_eval_iff`).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-- Embeds a `SpecInputTerm τ` as a `SpecValTerm τ.toTy`. -/
def inputTermToVal : {τ : InputTy} → SpecInputTerm τ → SpecValTerm τ.toTy
  | .int, t => t
  | .real, t => t
  | .realArr _, ts => ts

mutual
/-- **Definition 6.5 (`d:trans`) & Lemma 6.4 (`l:pred_trans2`)**: syntactic translation
`transTermAux base ht out` defining the graph of `⟦Γ ⊢ t : τ⟧` in `L(F, G)`, using fresh
quantified variables `≥ base` (`lmcs_final.tex` lines 2560–2631). -/
def transTermAux {sig : ExtSig} {Γ : Ctx} (base : ℕ) :
    (t : Term sig) → {τ : Ty} → HasType Γ t τ → SpecValTerm τ → SpecFormula sig
  | .intLit k, .int, _, out => .intEq out (.ofInt k)
  | .intLit _, _, _, _ => .falsum
  | .kleeneLit b, .kleene, _, out => .kleeneEq out (.ofKleene b)
  | .kleeneLit _, _, _, _ => .falsum
  | .var x, .int, _, out => .intEq out (.var x)
  | .var x, .real, _, out => .realEq out (.var (arrSlot x 0))
  | .var x, .kleene, _, out => .kleeneEq out (.var x)
  | .var x, .realArr n, _, out => SpecFormula.finAnd fun i : Fin n.val ↦
      .realEq (out i) (.var (arrSlot x i.val))
  | .arrLit ts, .realArr n, ht, out =>
      if hlen : n.val = ts.length then
        have hts : ∀ u ∈ ts, HasType Γ u .real := by cases ht with | arrLit _ h => exact h
        SpecFormula.finAnd fun i : Fin n.val ↦
          have hi : i.val < ts.length := hlen ▸ i.isLt
          transTermAux base ts[i.val] (hts ts[i.val] (List.getElem_mem hi)) (out i)
      else
        .falsum
  | .arrLit _, .int, _, _ | .arrLit _, .real, _, _ | .arrLit _, .kleene, _, _ => .falsum
  | .arrGet t m, .real, ht, out =>
      match hty : inferTy Γ t with
      | some (.realArr n) =>
        have ht' : HasType Γ t (.realArr n) := inferTy_eq_some_iff_hasType.mp hty
        have hm' : HasType Γ m .int := by cases ht with | arrGet hm _ => exact hm
        let b1 := max base (out.varBound)
        let (aT, b2) := freshValTerm b1 (.realArr n)
        let (kT, b3) := freshValTerm b2 .int
        let domOk := forallValBlock b2 .int
          (.imp (transTermAux b3 m hm' kT) (.and (.intLe .zero kT) (.intLt kT (.ofNat n.val))))
        let witness := existsValBlock b1 (.realArr n) <| existsValBlock b2 .int <|
          .and (transTermAux b3 t ht' aT) (.and (transTermAux b3 m hm' kT) (projGraph aT kT out))
        .and domOk witness
      | _ => .falsum
  | .arrGet _ _, _, _, _ => .falsum
  | .binOp op t₁ t₂, τ, ht, out =>
      match hty : inferTy Γ t₁ with
      | some τ₀ =>
        have h1 : HasType Γ t₁ τ₀ := inferTy_eq_some_iff_hasType.mp hty
        have h2 : HasType Γ t₂ τ₀ := by
          cases ht with | binOp _ ht₁ ht₂ => exact (HasType.unique h1 ht₁) ▸ ht₂
        have hop : BinTy op τ₀ τ := by
          cases ht with | binOp hop ht₁ _ => exact (HasType.unique h1 ht₁) ▸ hop
        let b1 := max base (out.varBound)
        let (v₁, b2) := freshValTerm b1 τ₀
        let (v₂, b3) := freshValTerm b2 τ₀
        existsValBlock b1 τ₀ <| existsValBlock b2 τ₀ <|
          .and (transTermAux b3 t₁ h1 v₁)
            (.and (transTermAux b3 t₂ h2 v₂) (binOpGraph op τ₀ τ hop v₁ v₂ out))
      | none => .falsum
  | .unOp op t, τ, ht, out =>
      match hty : inferTy Γ t with
      | some τ₀ =>
        have ht' : HasType Γ t τ₀ := inferTy_eq_some_iff_hasType.mp hty
        have hop : UnTy op τ₀ τ := by
          cases ht with | unOp hop ht₀ => exact (HasType.unique ht' ht₀) ▸ hop
        let b1 := max base (out.varBound)
        let (v, b2) := freshValTerm b1 τ₀
        let (w, b3) := freshValTerm b2 τ
        let domOk := forallValBlock b1 τ₀
          (.imp (transTermAux b3 t ht' v) (existsValBlock b2 τ (unOpGraph op τ₀ τ hop v w)))
        let witness := existsValBlock b1 τ₀
          (.and (transTermAux b3 t ht' v) (unOpGraph op τ₀ τ hop v out))
        .and domOk witness
      | none => .falsum
  | .callF idx args, .real, ht, out =>
      have hlen : args.length = (sig.fArity idx).length := by cases ht with | callF h _ => exact h
      have hargs : ∀ i : Fin args.length,
          HasType Γ args[i] ((sig.fArity idx)[i.1]'(hlen ▸ i.2)).toTy := by
        cases ht with | callF _ ha => exact ha
      let b1 := max base (out.varBound)
      let (vs, b2) := freshInputArgs b1 (sig.fArity idx)
      let domOk := forallInputArgs b1 (sig.fArity idx)
        (.imp (transArgsAux (b2 + 1) (sig.fArity idx) args hlen hargs vs)
          (.existsReal b2 (.graphF idx vs (.var b2))))
      let witness := existsInputArgs b1 (sig.fArity idx)
        (.and (transArgsAux (b2 + 1) (sig.fArity idx) args hlen hargs vs) (.graphF idx vs out))
      .and domOk witness
  | .callF _ _, _, _, _ => .falsum
  | .callG idx args, .int, ht, out =>
      have hlen : args.length = (sig.gArity idx).length := by cases ht with | callG h _ => exact h
      have hargs : ∀ i : Fin args.length,
          HasType Γ args[i] ((sig.gArity idx)[i.1]'(hlen ▸ i.2)).toTy := by
        cases ht with | callG _ ha => exact ha
      let b1 := max base (out.varBound)
      let (vs, b2) := freshInputArgs b1 (sig.gArity idx)
      let domOk := forallInputArgs b1 (sig.gArity idx)
        (.imp (transArgsAux (b2 + 1) (sig.gArity idx) args hlen hargs vs)
          (.existsInt b2 (.graphG idx vs (.var b2))))
      let witness := existsInputArgs b1 (sig.gArity idx)
        (.and (transArgsAux (b2 + 1) (sig.gArity idx) args hlen hargs vs) (.graphG idx vs out))
      .and domOk witness
  | .callG _ _, _, _, _ => .falsum
  | .choose bs, .int, ht, out =>
      have hbs : ∀ b ∈ bs, HasType Γ b .kleene := by cases ht with | choose h => exact h
      let b1 := max base (out.varBound)
      let b2 := b1 + bs.length
      let tupPred : SpecFormula sig := SpecFormula.finAnd fun i : Fin bs.length ↦
        transTermAux b2 bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) (.var (b1 + i.val))
      let domOk := forallKleeneBlock b1 bs.length
        (.imp tupPred (SpecFormula.finOr fun i : Fin bs.length ↦
          .kleeneEq (.var (b1 + i.val)) .tt))
      let witness := existsKleeneBlock b1 bs.length
        (.and tupPred (SpecFormula.finOr fun i : Fin bs.length ↦
          .and (.intEq out (.ofNat i.val)) (.kleeneEq (.var (b1 + i.val)) .tt)))
      .and domOk witness
  | .choose _, _, _, _ => .falsum
  | .kond b u v, .real, ht, out =>
      have hb : HasType Γ b .kleene := by cases ht with | kond h _ _ => exact h
      have hu : HasType Γ u .real := by cases ht with | kond _ h _ => exact h
      have hv : HasType Γ v .real := by cases ht with | kond _ _ h => exact h
      let b1 := max base (out.varBound)
      let y := b1; let y₁ := b1 + 1; let y₂ := b1 + 2; let b2 := b1 + 3
      let ψb (k : SpecKleeneTerm) := transTermAux b2 b hb k
      let ψu (r : SpecRealTerm) := transTermAux b2 u hu r
      let ψv (r : SpecRealTerm) := transTermAux b2 v hv r
      let c1 := .imp (ψb .tt) (.existsReal y (ψu (.var y)))
      let c2 := .imp (ψb .ff) (.existsReal y (ψv (.var y)))
      let c3 := .imp (ψb .uu)
        (.existsReal y (.and (ψu (.var y)) (.and (ψv (.var y))
          (.forallReal y₁ (.forallReal y₂
            (.imp (.and (ψu (.var y₁)) (ψv (.var y₂))) (.realEq (.var y₁) (.var y₂))))))))
      let c4 := .or (.and (ψb .tt) (ψu out))
        (.or (.and (ψb .ff) (ψv out)) (.and (ψb .uu) (ψu out)))
      .and c1 (.and c2 (.and c3 c4))
  | .kond _ _ _, _, _, _ => .falsum
termination_by t _ _ _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem hi); omega)
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt); omega)

/-- Translates a list of typed argument terms matching `tys : List InputTy`. -/
def transArgsAux {sig : ExtSig} {Γ : Ctx} (base : ℕ) :
    (tys : List InputTy) → (args : List (Term sig)) → (hlen : args.length = tys.length) →
    (∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy) →
    SpecInputArgs tys → SpecFormula sig
  | [], [], _, _, _ => .truth
  | τ :: rest, a :: as, hlen, hargs, (aTerm, restTerms) =>
      have ha : HasType Γ a τ.toTy := hargs ⟨0, by simp⟩
      have hlen' : as.length = rest.length := by simpa using hlen
      have has : ∀ i : Fin as.length, HasType Γ as[i] (rest[i.1]'(hlen' ▸ i.2)).toTy :=
        fun i ↦ hargs ⟨i.1 + 1, by simp [i.isLt]⟩
      .and (transTermAux base a ha (inputTermToVal aTerm))
        (transArgsAux base rest as hlen' has restTerms)
  | [], _ :: _, hlen, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _ => absurd hlen (by simp)
termination_by _ args _ _ _ => sizeOf args
end

/-- **Definition 6.5 (`d:trans`)**: canonical formula `transTerm ht out` defining the graph of
`⟦Γ ⊢ t : τ⟧` in `L(F, G)` (`lmcs_final.tex` lines 2622–2631). -/
def transTerm {sig : ExtSig} {Γ : Ctx} {t : Term sig} {τ : Ty}
    (ht : HasType Γ t τ) (out : SpecValTerm τ) : SpecFormula sig :=
  transTermAux (max (ctxSpecBound Γ) out.varBound) t ht out

private lemma exists_val_of_bot_notMem {X : Type*} {p : PlotkinFlat X} (h : Flat.bot ∉ p) :
    ∃ x : X, Flat.val x ∈ p := by
  obtain ⟨a, ha⟩ := p.nonempty
  cases a with
  | bot => exact absurd ha h
  | val x => exact ⟨x, ha⟩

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

private lemma freshInputArgs_freeVars_lt (b : ℕ) (tys : List InputTy) :
    (∀ k ∈ (SpecInputArgs.freeVars (freshInputArgs b tys).1).1, k < (freshInputArgs b tys).2) ∧
    (∀ k ∈ (SpecInputArgs.freeVars (freshInputArgs b tys).1).2, k < (freshInputArgs b tys).2) := by
  induction tys generalizing b with
  | nil => simp [freshInputArgs_nil, SpecInputArgs.freeVars_nil]
  | cons τ rest ihr =>
    obtain ⟨hr1, hr2⟩ := ihr (freshValTerm b τ.toTy).2
    have hle := freshInputArgs_snd_ge (freshValTerm b τ.toTy).2 rest
    simp only [freshInputArgs_cons, SpecInputArgs.freeVars_cons, List.mem_append]
    refine ⟨fun k hk ↦ hk.elim (fun h ↦ ?_) (hr1 k), fun k hk ↦ hk.elim (fun h ↦ ?_) (hr2 k)⟩
    · cases τ with
      | int =>
        simp only [InputTy.toTy_int, freshValTerm_int,
          SpecValTerm.toInput_int,
          SpecInputTerm.freeVars_int,
          SpecIntTerm.freeVars_var, List.mem_singleton] at h
        subst k; exact lt_of_lt_of_le (Nat.lt_succ_self b) hle
      | real =>
        simp only [InputTy.toTy_real, freshValTerm_real, SpecValTerm.toInput_real,
          SpecInputTerm.freeVars_real, SpecRealTerm.freeVars_var, List.not_mem_nil] at h
      | realArr m =>
        obtain ⟨j, _, hj⟩ := (foldr_pair_mem (List.finRange m.val) _ k).1.mp h
        simp only [InputTy.toTy_realArr, freshValTerm_realArr, SpecValTerm.toInput_realArr,
          SpecRealTerm.freeVars_var,
          List.not_mem_nil] at hj
    · cases τ with
      | int =>
        simp only [InputTy.toTy_int, freshValTerm_int,
          SpecValTerm.toInput_int,
          SpecInputTerm.freeVars_int,
          SpecIntTerm.freeVars_var, List.not_mem_nil] at h
      | real =>
        simp only [InputTy.toTy_real, freshValTerm_real, SpecValTerm.toInput_real,
          SpecInputTerm.freeVars_real, SpecRealTerm.freeVars_var, List.mem_singleton] at h
        subst k; exact lt_of_lt_of_le (Nat.lt_succ_self b) hle
      | realArr m =>
        obtain ⟨j, _, hj⟩ := (foldr_pair_mem (List.finRange m.val) _ k).2.mp h
        simp only [InputTy.toTy_realArr, freshValTerm_realArr, SpecValTerm.toInput_realArr,
          SpecRealTerm.freeVars_var,
          List.mem_singleton] at hj
        subst hj
        exact lt_of_lt_of_le (by
          simp only [InputTy.toTy_realArr,
            freshValTerm_realArr]
          omega) hle

private lemma transTermAux_arrLit {sig : ExtSig} {Γ : Ctx} (base : ℕ) {ts : List (Term sig)}
    {hn : 0 < ts.length} {hts : ∀ u ∈ ts, HasType Γ u .real}
    (out : SpecValTerm (.realArr ⟨ts.length, hn⟩)) :
    transTermAux base (.arrLit ts) (.arrLit hn hts) out =
      SpecFormula.finAnd fun i : Fin ts.length ↦
        transTermAux base ts[i] (hts ts[i] (List.getElem_mem i.isLt)) (out i) := by
  conv_lhs => rw [transTermAux.eq_def]
  exact dite_eq_left rfl

private lemma transTermAux_arrGet {sig : ExtSig} {Γ : Ctx} (base : ℕ) {t m : Term sig} {n : ℕ+}
    {hm : HasType Γ m .int} {ht : HasType Γ t (.realArr n)} (out : SpecRealTerm) :
    transTermAux base (.arrGet t m) (.arrGet hm ht) out =
      .and (forallValBlock (freshValTerm (max base out.varBound) (.realArr n)).2 .int
          (.imp (transTermAux (freshValTerm (freshValTerm (max base out.varBound)
              (.realArr n)).2 .int).2 m hm
              (freshValTerm (freshValTerm (max base out.varBound) (.realArr n)).2 .int).1)
            (.and (.intLe .zero (freshValTerm (freshValTerm (max base out.varBound)
                (.realArr n)).2 .int).1)
              (.intLt (freshValTerm (freshValTerm (max base out.varBound) (.realArr n)).2 .int).1
                (.ofNat n.val)))))
        (existsValBlock (max base out.varBound) (.realArr n) <|
          existsValBlock (freshValTerm (max base out.varBound) (.realArr n)).2 .int <|
          .and (transTermAux (freshValTerm (freshValTerm (max base out.varBound)
              (.realArr n)).2 .int).2 t ht
              (freshValTerm (max base out.varBound) (.realArr n)).1)
            (.and (transTermAux (freshValTerm (freshValTerm (max base out.varBound)
                (.realArr n)).2 .int).2 m hm
                (freshValTerm (freshValTerm (max base out.varBound) (.realArr n)).2 .int).1)
              (projGraph (freshValTerm (max base out.varBound) (.realArr n)).1
                (freshValTerm (freshValTerm (max base out.varBound) (.realArr n)).2 .int).1
                out))) := by
  rw [transTermAux]
  have hty : inferTy Γ t = some (.realArr n) := inferTy_eq_some_iff_hasType.mpr ht
  split
  · rename_i n' heq
    have hnn : n' = n := by have := Option.some.inj (heq.symm.trans hty); cases this; rfl
    subst hnn; rfl
  · rename_i hbad; rw [hty] at hbad; exact False.elim (hbad n rfl)

private lemma transTermAux_binOp {sig : ExtSig} {Γ : Ctx} (base : ℕ) {op : BinOp}
    {t₁ t₂ : Term sig} {τ₀ τ : Ty} {hop : BinTy op τ₀ τ}
    {h1 : HasType Γ t₁ τ₀} {h2 : HasType Γ t₂ τ₀} (out : SpecValTerm τ) :
    transTermAux base (.binOp op t₁ t₂) (.binOp hop h1 h2) out =
      existsValBlock (max base out.varBound) τ₀
        (existsValBlock (freshValTerm (max base out.varBound) τ₀).2 τ₀
          (.and (transTermAux (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ₀).2 t₁ h1
              (freshValTerm (max base out.varBound) τ₀).1)
            (.and (transTermAux (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ₀).2
                t₂ h2 (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ₀).1)
              (binOpGraph op τ₀ τ hop (freshValTerm (max base out.varBound) τ₀).1
                (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ₀).1 out)))) := by
  rw [transTermAux]
  have hty : inferTy Γ t₁ = some τ₀ := inferTy_eq_some_iff_hasType.mpr h1
  split
  · rename_i τ' heq
    have hτ : τ' = τ₀ := Option.some.inj (heq.symm.trans hty)
    subst hτ; rfl
  · rename_i hbad; rw [hty] at hbad; cases hbad

private lemma transTermAux_unOp {sig : ExtSig} {Γ : Ctx} (base : ℕ) {op : UnOp}
    {t : Term sig} {τ₀ τ : Ty} {hop : UnTy op τ₀ τ}
    {ht : HasType Γ t τ₀} (out : SpecValTerm τ) :
    transTermAux base (.unOp op t) (.unOp hop ht) out =
      .and (forallValBlock (max base out.varBound) τ₀
          (.imp (transTermAux (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ).2 t ht
              (freshValTerm (max base out.varBound) τ₀).1)
            (existsValBlock (freshValTerm (max base out.varBound) τ₀).2 τ
              (unOpGraph op τ₀ τ hop (freshValTerm (max base out.varBound) τ₀).1
                (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ).1))))
        (existsValBlock (max base out.varBound) τ₀
          (.and (transTermAux (freshValTerm (freshValTerm (max base out.varBound) τ₀).2 τ).2 t ht
              (freshValTerm (max base out.varBound) τ₀).1)
            (unOpGraph op τ₀ τ hop (freshValTerm (max base out.varBound) τ₀).1 out))) := by
  rw [transTermAux]
  have hty : inferTy Γ t = some τ₀ := inferTy_eq_some_iff_hasType.mpr ht
  split
  · rename_i τ' heq
    have hτ : τ' = τ₀ := Option.some.inj (heq.symm.trans hty)
    subst hτ; rfl
  · rename_i hbad; rw [hty] at hbad; cases hbad

private lemma transTermAux_eval_iff_mutual {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    (σ : State Γ) :
    (∀ (t : Term sig) {τ : Ty} (ht : HasType Γ t τ) (base : ℕ) (out : SpecValTerm τ)
      (ρ : SpecEnv),
      ctxSpecBound Γ ≤ base → out.varBound ≤ base → EnvAgreesWithState σ ρ →
      ((transTermAux base t ht out).eval I ρ ↔
        Flat.bot ∉ evalTerm I t ht σ ∧ Flat.val (SpecValTerm.eval ρ out) ∈ evalTerm I t ht σ)) ∧
    (∀ (tys : List InputTy) (args : List (Term sig)) (hlen : args.length = tys.length)
      (hargs : ∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy)
      (base : ℕ) (vs : SpecInputArgs tys) (ρ : SpecEnv),
      ctxSpecBound Γ ≤ base →
      (∀ k ∈ (SpecInputArgs.freeVars vs).1, k < base) →
      (∀ k ∈ (SpecInputArgs.freeVars vs).2, k < base) →
      EnvAgreesWithState σ ρ →
      ((transArgsAux base tys args hlen hargs vs).eval I ρ ↔
        Flat.bot ∉ evalArgsTuple I tys args hlen hargs σ ∧
        Flat.val (SpecInputArgs.eval ρ vs) ∈ evalArgsTuple I tys args hlen hargs σ)) := by
  have hmain : ∀ n : ℕ,
      (∀ (t : Term sig), sizeOf t ≤ n → ∀ {τ : Ty} (ht : HasType Γ t τ) (base : ℕ)
        (out : SpecValTerm τ) (ρ : SpecEnv),
        ctxSpecBound Γ ≤ base → out.varBound ≤ base → EnvAgreesWithState σ ρ →
        ((transTermAux base t ht out).eval I ρ ↔
          Flat.bot ∉ evalTerm I t ht σ ∧ Flat.val (SpecValTerm.eval ρ out) ∈ evalTerm I t ht σ)) ∧
      (∀ (tys : List InputTy) (args : List (Term sig)), sizeOf args ≤ n →
        ∀ (hlen : args.length = tys.length)
          (hargs : ∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy)
          (base : ℕ) (vs : SpecInputArgs tys) (ρ : SpecEnv),
        ctxSpecBound Γ ≤ base →
        (∀ k ∈ (SpecInputArgs.freeVars vs).1, k < base) →
        (∀ k ∈ (SpecInputArgs.freeVars vs).2, k < base) →
        EnvAgreesWithState σ ρ →
        ((transArgsAux base tys args hlen hargs vs).eval I ρ ↔
          Flat.bot ∉ evalArgsTuple I tys args hlen hargs σ ∧
          Flat.val (SpecInputArgs.eval ρ vs) ∈ evalArgsTuple I tys args hlen hargs σ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have ihT : ∀ (t : Term sig), sizeOf t < n → ∀ {τ : Ty} (ht : HasType Γ t τ) (base : ℕ)
          (out : SpecValTerm τ) (ρ : SpecEnv),
          ctxSpecBound Γ ≤ base → out.varBound ≤ base → EnvAgreesWithState σ ρ →
          ((transTermAux base t ht out).eval I ρ ↔
            Flat.bot ∉ evalTerm I t ht σ ∧
            Flat.val (SpecValTerm.eval ρ out) ∈ evalTerm I t ht σ) :=
        fun t hlt ↦ (ih (sizeOf t) hlt).1 t le_rfl
      have ihA : ∀ (tys : List InputTy) (args : List (Term sig)), sizeOf args < n →
          ∀ (hlen : args.length = tys.length)
            (hargs : ∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy)
            (base : ℕ) (vs : SpecInputArgs tys) (ρ : SpecEnv),
          ctxSpecBound Γ ≤ base →
          (∀ k ∈ (SpecInputArgs.freeVars vs).1, k < base) →
          (∀ k ∈ (SpecInputArgs.freeVars vs).2, k < base) →
          EnvAgreesWithState σ ρ →
          ((transArgsAux base tys args hlen hargs vs).eval I ρ ↔
            Flat.bot ∉ evalArgsTuple I tys args hlen hargs σ ∧
            Flat.val (SpecInputArgs.eval ρ vs) ∈ evalArgsTuple I tys args hlen hargs σ) :=
        fun tys args hlt ↦ (ih (sizeOf args) hlt).2 tys args le_rfl
      constructor
      · intro t hsz τ ht base out ρ hbg hout hag
        cases t with
        | intLit k =>
          cases ht
          rw [transTermAux, evalTerm_intLit]
          simp [PlotkinFlat.mem_pure_iff, SpecValTerm.eval_int]
        | kleeneLit b =>
          cases ht
          rw [transTermAux, evalTerm_kleeneLit]
          simp [PlotkinFlat.mem_pure_iff, SpecValTerm.eval_kleene]
        | var x =>
          cases ht with
          | var hx =>
            rw [evalTerm_var I hx σ]
            cases τ with
            | int =>
              rw [transTermAux]; simp [PlotkinFlat.mem_pure_iff, SpecValTerm.eval_int,
                hag.1 hx]
            | real =>
              rw [transTermAux]; simp [PlotkinFlat.mem_pure_iff, SpecValTerm.eval_real,
                hag.2.2.1 hx]
            | kleene =>
              rw [transTermAux]; simp [PlotkinFlat.mem_pure_iff, SpecValTerm.eval_kleene,
                hag.2.1 hx]
            | realArr m =>
              rw [transTermAux]
              simp only [PlotkinFlat.mem_pure_iff, reduceCtorEq, not_false_eq_true, Flat.val.injEq,
                true_and, SpecFormula.eval_finAnd, SpecFormula.eval_realEq, SpecRealTerm.eval_var,
                SpecValTerm.eval_realArr, funext_iff]
              exact forall_congr' fun i ↦ by rw [hag.2.2.2 hx i]
        | arrLit ts =>
          cases ht with
          | arrLit hn hts =>
            rw [transTermAux_arrLit base (hn := hn) (hts := hts) out]
            rw [evalTerm_arrLit I hn hts σ, SpecFormula.eval_finAnd]
            have hvb_i : ∀ i : Fin ts.length, (out i).varBound ≤ base := fun i ↦ by
              have hmem : ∀ (l : List (Fin ts.length)) (j : Fin ts.length), j ∈ l →
                  (out j).varBound ≤ l.foldr (fun x acc ↦ max (out x).varBound acc) 0 := by
                intro l; induction l with
                | nil => intro _ h; cases h
                | cons a s ihl =>
                  intro j hj; rcases List.mem_cons.mp hj with rfl | hjs
                  · exact le_max_left _ _
                  · exact le_trans (ihl j hjs) (le_max_right _ _)
              exact le_trans (hmem (List.finRange ts.length) i (List.mem_finRange i)) hout
            have hsz_i : ∀ i : Fin ts.length, sizeOf ts[i] < n := fun i ↦ by
              have hlt : sizeOf ts[i.1] < sizeOf ts :=
                List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
              simp only [Term.arrLit.sizeOf_spec] at hsz
              change sizeOf ts[i.1] < n; omega
            have hi_iff : ∀ i : Fin ts.length,
                (transTermAux base ts[i] (hts ts[i] (List.getElem_mem i.isLt)) (out i)).eval I ρ ↔
                  Flat.bot ∉ evalTerm I ts[i] (hts ts[i] (List.getElem_mem i.isLt)) σ ∧
                  Flat.val ((out i).eval ρ) ∈ evalTerm I ts[i] (hts ts[i] (List.getElem_mem
                    i.isLt)) σ :=
              fun i ↦ ihT ts[i] (hsz_i i) (hts ts[i] (List.getElem_mem i.isLt)) base (out i) ρ
                hbg (hvb_i i) hag
            have hbot := PlotkinFlat.bot_mem_tupleFin_iff
              (ps := fun i : Fin ts.length ↦
                evalTerm I ts[i] (hts ts[i] (List.getElem_mem i.isLt)) σ)
            have hval := PlotkinFlat.val_mem_tupleFin_iff
              (ps := fun i : Fin ts.length ↦
                evalTerm I ts[i] (hts ts[i] (List.getElem_mem i.isLt)) σ)
              (f := fun i : Fin ts.length ↦ (out i).eval ρ)
            constructor
            · intro h
              exact ⟨fun hb ↦ let ⟨i, hi⟩ := hbot.mp hb; ((hi_iff i).mp (h i)).1 hi,
                hval.mpr fun i ↦ ((hi_iff i).mp (h i)).2⟩
            · rintro ⟨hnb, hv⟩ i
              exact (hi_iff i).mpr ⟨fun hb ↦ hnb (hbot.mpr ⟨i, hb⟩), hval.mp hv i⟩
        | arrGet t m =>
          cases ht with
          | arrGet hm ht' =>
            rename_i n'
            rw [transTermAux_arrGet base (hm := hm) (ht := ht') out, evalTerm_arrGet I hm ht' σ]
            set b1 := max base (SpecRealTerm.varBound out)
            set aT := (freshValTerm b1 (.realArr n')).1
            set b2 := (freshValTerm b1 (.realArr n')).2
            set kT := (freshValTerm b2 .int).1
            set b3 := (freshValTerm b2 .int).2
            have hsz_t : sizeOf t < n := by simp only [Term.arrGet.sizeOf_spec] at hsz; omega
            have hsz_m : sizeOf m < n := by simp only [Term.arrGet.sizeOf_spec] at hsz; omega
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := le_trans hb1 (freshValTerm_snd_ge _ _)
            have hb3 : ctxSpecBound Γ ≤ b3 := le_trans hb2 (freshValTerm_snd_ge _ _)
            have hout1 : out.varBound ≤ b1 := le_max_right _ _
            have hout2 : out.varBound ≤ b2 := le_trans hout1 (freshValTerm_snd_ge _ _)
            have hvb_a : aT.varBound ≤ b3 := by
              have hle : ∀ (l : List (Fin n'.val)),
                  l.foldr (fun i acc ↦
                    max (SpecRealTerm.var (b1 + i.val)).varBound acc) 0 ≤ b2 := by
                intro l; induction l with
                | nil => simp
                | cons a s ihl =>
                  simp only [List.foldr_cons, SpecRealTerm.varBound_var, max_le_iff]
                  exact ⟨by dsimp only [b2, freshValTerm_int, freshValTerm_real,
                    freshValTerm_kleene, freshValTerm_realArr]; omega, ihl⟩
              exact le_trans (hle (List.finRange n'.val)) (freshValTerm_snd_ge _ _)
            have hvb_k : kT.varBound ≤ b3 := by
              dsimp only [kT, b3, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr, SpecIntTerm.varBound_var,
                SpecIntTerm.varBound_zero, SpecIntTerm.varBound_one, SpecIntTerm.varBound_add,
                SpecIntTerm.varBound_sub, SpecIntTerm.varBound_neg,
                SpecIntTerm.varBound_floorLog2Abs]; omega
            simp only [eval_forallValBlock, eval_existsValBlock, SpecFormula.eval_and,
              SpecFormula.eval_imp, SpecFormula.eval_intLe, SpecFormula.eval_intLt,
              SpecIntTerm.eval_zero, SpecIntTerm.eval_ofNat, eval_projGraph]
            have hm_ev : ∀ (ρ' : SpecEnv), EnvAgreesWithState σ ρ' →
                ∀ k : ℤ, (transTermAux b3 m hm kT).eval I (ρ'.setValBlock b2 (τ := .int) k) ↔
                  Flat.bot ∉ evalTerm I m hm σ ∧ Flat.val k ∈ evalTerm I m hm σ := by
              intro ρ' hag' k
              rw [ihT m hsz_m hm b3 kT (ρ'.setValBlock b2 (τ := .int) k) hb3 hvb_k
                (envAgreesWithState_setValBlock_fresh (τ := .int) hag' hb2 k),
                eval_freshValTerm_setValBlock ρ' b2 .int k]
            have ht_ev : ∀ (arr : Fin n'.val → ℝ) (k : ℤ),
                (transTermAux b3 t ht' aT).eval I
                  ((ρ.setValBlock b1 (τ := .realArr n') arr).setValBlock b2 (τ := .int) k) ↔
                Flat.bot ∉ evalTerm I t ht' σ ∧ Flat.val arr ∈ evalTerm I t ht' σ := by
              intro arr k
              have hag' := envAgreesWithState_setValBlock_fresh (τ := .int)
                (envAgreesWithState_setValBlock_fresh (τ := .realArr n') hag hb1 arr) hb2 k
              rw [ihT t hsz_t ht' b3 aT _ hb3 hvb_a hag']
              have hva : SpecValTerm.eval
                  ((ρ.setValBlock b1 (τ := .realArr n') arr).setValBlock b2 (τ :=
                    .int) k) aT = arr := by
                have hvb_a2 : aT.varBound ≤ b2 := by
                  have hle : ∀ (l : List (Fin n'.val)),
                      l.foldr (fun i acc ↦
                        max (SpecRealTerm.var (b1 + i.val)).varBound acc) 0 ≤ b2 := by
                    intro l; induction l with
                    | nil => simp
                    | cons a s ihl =>
                      simp only [List.foldr_cons, SpecRealTerm.varBound_var,
                        max_le_iff]
                      exact ⟨by dsimp only [b2, freshValTerm_int, freshValTerm_real,
                        freshValTerm_kleene, freshValTerm_realArr]; omega, ihl⟩
                  exact hle (List.finRange n'.val)
                rw [eval_specValTerm_setValBlock_fresh (τ := .int) (στ := .realArr n') hvb_a2 k,
                  eval_freshValTerm_setValBlock ρ b1 (.realArr n') arr]
              rw [hva]
            have hproj_ev : ∀ (arr : Fin n'.val → ℝ) (k : ℤ),
                let ρ' := (ρ.setValBlock b1 (τ := .realArr n') arr).setValBlock b2 (τ := .int) k
                (fun i ↦ (aT i).eval ρ') = arr ∧
                  SpecIntTerm.eval ρ' kT = k ∧
                  SpecRealTerm.eval ρ' out = SpecRealTerm.eval ρ out := by
              intro arr k
              have hvb_a2 : aT.varBound ≤ b2 := by
                have hle : ∀ (l : List (Fin n'.val)),
                    l.foldr (fun i acc ↦
                      max (SpecRealTerm.var (b1 + i.val)).varBound acc) 0 ≤ b2 := by
                  intro l; induction l with
                  | nil => simp
                  | cons a s ihl =>
                    simp only [List.foldr_cons, SpecRealTerm.varBound_var,
                      max_le_iff]
                    exact ⟨by dsimp only [b2, freshValTerm_int, freshValTerm_real,
                      freshValTerm_kleene, freshValTerm_realArr]; omega, ihl⟩
                exact hle (List.finRange n'.val)
              refine ⟨?_, eval_freshValTerm_setValBlock _ b2 .int k, ?_⟩
              · exact (eval_specValTerm_setValBlock_fresh (τ := .int) (στ := .realArr n')
                  hvb_a2 k).trans (eval_freshValTerm_setValBlock ρ b1 (.realArr n') arr)
              · exact (eval_specValTerm_setValBlock_fresh (τ := .int) (στ := .real) hout2 k).trans
                  (eval_specValTerm_setValBlock_fresh (τ := .realArr n') (στ := .real) hout1 arr)
            constructor
            · rintro ⟨hdom, arr, k, hta, hmk, hpr⟩
              rw [ht_ev arr k] at hta
              rw [hm_ev _ (envAgreesWithState_setValBlock_fresh (τ := .realArr n') hag hb1 arr) k]
                at hmk
              obtain ⟨ha_eq, hk_eq, ho_eq⟩ := hproj_ev arr k
              rw [ha_eq, hk_eq, ho_eq] at hpr
              refine ⟨?_, ?_⟩
              · rw [PlotkinFlat.bot_mem_extPair_iff]; push Not
                refine ⟨hta.1, hmk.1, fun a' k' ha' hk' ↦ ?_⟩
                have hk_ok := hdom k' ((hm_ev ρ hag k').mpr ⟨hmk.1, hk'⟩)
                have hk'ev : SpecIntTerm.eval (ρ.setValBlock b2 (τ := .int) k') kT = k' :=
                  eval_freshValTerm_setValBlock ρ b2 .int k'
                simp only [hk'ev] at hk_ok
                have hsp : PlotkinFlat.semproj a' k' =
                    .val (a' ⟨k'.toNat, by omega⟩) := by
                  simp only [PlotkinFlat.semproj_def]; exact dite_eq_left hk_ok
                simp [PlotkinFlat.embed_def, hsp]
              · rw [PlotkinFlat.val_mem_extPair_iff]
                refine ⟨arr, k, hta.2, hmk.2, ?_⟩
                simp [PlotkinFlat.embed_def, hpr, SpecValTerm.eval_real]
            · rintro ⟨hnbot, hval⟩
              rw [PlotkinFlat.bot_mem_extPair_iff] at hnbot; push Not at hnbot
              obtain ⟨ht_nb, hm_nb, hno_bot⟩ := hnbot
              rw [PlotkinFlat.val_mem_extPair_iff] at hval
              obtain ⟨arr, k, harr, hk, hmem⟩ := hval
              have hpr_eq : PlotkinFlat.semproj arr k = .val (out.eval ρ) := by
                have hnb' := hno_bot arr k harr hk
                cases hsp : PlotkinFlat.semproj arr k with
                | bot => simp [PlotkinFlat.embed_def, hsp] at hnb'
                | val r =>
                  have heq : SpecValTerm.eval ρ out = r := by
                    simpa [PlotkinFlat.mem_embed_iff, PlotkinFlat.embed_def, hsp] using hmem
                  rw [heq]
              refine ⟨fun k' hk' ↦ ?_, arr, k, (ht_ev arr k).mpr ⟨ht_nb, harr⟩,
                (hm_ev _ (envAgreesWithState_setValBlock_fresh (τ := .realArr n') hag hb1 arr)
                  k).mpr ⟨hm_nb, hk⟩, ?_⟩
              · have hk'' := (hm_ev ρ hag k').mp hk'
                have hnb' := hno_bot arr k' harr hk''.2
                have hk'ev : SpecIntTerm.eval (ρ.setValBlock b2 (τ := .int) k') kT = k' :=
                  eval_freshValTerm_setValBlock ρ b2 .int k'
                simp only [hk'ev]
                by_contra hbad
                have hsp : PlotkinFlat.semproj arr k' = .bot := by
                  simp only [PlotkinFlat.semproj_def]; exact dite_eq_right hbad
                simp [PlotkinFlat.embed_def, hsp] at hnb'
              · obtain ⟨ha_eq, hk_eq, ho_eq⟩ := hproj_ev arr k
                rw [ha_eq, hk_eq, ho_eq]; exact hpr_eq
        | binOp op t₁ t₂ =>
          cases ht with
          | binOp hop h1 h2 =>
            rename_i τ₀
            rw [transTermAux_binOp base (hop := hop) (h1 := h1) (h2 := h2) out,
              evalTerm_binOp I hop h1 h2 σ]
            set b1 := max base out.varBound
            set v₁ := (freshValTerm b1 τ₀).1; set b2 := (freshValTerm b1 τ₀).2
            set v₂ := (freshValTerm b2 τ₀).1; set b3 := (freshValTerm b2 τ₀).2
            have hsz₁ : sizeOf t₁ < n := by simp only [Term.binOp.sizeOf_spec] at hsz; omega
            have hsz₂ : sizeOf t₂ < n := by simp only [Term.binOp.sizeOf_spec] at hsz; omega
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := le_trans hb1 (freshValTerm_snd_ge _ _)
            have hb3 : ctxSpecBound Γ ≤ b3 := le_trans hb2 (freshValTerm_snd_ge _ _)
            have hout1 : out.varBound ≤ b1 := le_max_right _ _
            have hout2 : out.varBound ≤ b2 := le_trans hout1 (freshValTerm_snd_ge _ _)
            have hvb1_b2 : v₁.varBound ≤ b2 := by
              cases τ₀ with
              | int | real | kleene =>
                dsimp only [v₁, b2, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                  freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr,
                  SpecIntTerm.varBound_var, SpecIntTerm.varBound_zero, SpecIntTerm.varBound_one,
                  SpecIntTerm.varBound_add, SpecIntTerm.varBound_sub, SpecIntTerm.varBound_neg,
                  SpecIntTerm.varBound_floorLog2Abs,
                  SpecRealTerm.varBound_var, SpecRealTerm.varBound_zero, SpecRealTerm.varBound_one,
                    SpecRealTerm.varBound_add, SpecRealTerm.varBound_sub, SpecRealTerm.varBound_mul,
                    SpecRealTerm.varBound_neg, SpecRealTerm.varBound_iota,
                    SpecKleeneTerm.varBound_var, SpecKleeneTerm.varBound_ff,
                    SpecKleeneTerm.varBound_uu, SpecKleeneTerm.varBound_tt,
                    SpecKleeneTerm.varBound_kneg, SpecKleeneTerm.varBound_kland,
                    SpecKleeneTerm.varBound_klor]; omega
              | realArr m =>
                dsimp only [v₁, b2, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                  freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr]
                have hle : ∀ (l : List (Fin m.val)),
                    l.foldr (fun i acc ↦ max (SpecRealTerm.var (b1 + i.val)).varBound acc) 0 ≤
                      b1 + m.val := by
                  intro l; induction l with
                  | nil => simp
                  | cons a s ihl =>
                    simp only [List.foldr_cons, SpecRealTerm.varBound_var,
                      max_le_iff]; exact ⟨by omega, ihl⟩
                exact hle _
            have hvb1 : v₁.varBound ≤ b3 := le_trans hvb1_b2 (freshValTerm_snd_ge _ _)
            have hvb2 : v₂.varBound ≤ b3 := by
              cases τ₀ with
              | int | real | kleene =>
                dsimp only [v₂, b3, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                  freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr,
                  SpecIntTerm.varBound_var, SpecIntTerm.varBound_zero, SpecIntTerm.varBound_one,
                  SpecIntTerm.varBound_add, SpecIntTerm.varBound_sub, SpecIntTerm.varBound_neg,
                  SpecIntTerm.varBound_floorLog2Abs,
                  SpecRealTerm.varBound_var, SpecRealTerm.varBound_zero, SpecRealTerm.varBound_one,
                    SpecRealTerm.varBound_add, SpecRealTerm.varBound_sub, SpecRealTerm.varBound_mul,
                    SpecRealTerm.varBound_neg, SpecRealTerm.varBound_iota,
                    SpecKleeneTerm.varBound_var, SpecKleeneTerm.varBound_ff,
                    SpecKleeneTerm.varBound_uu, SpecKleeneTerm.varBound_tt,
                    SpecKleeneTerm.varBound_kneg, SpecKleeneTerm.varBound_kland,
                    SpecKleeneTerm.varBound_klor]; omega
              | realArr m =>
                dsimp only [v₂, b3, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                  freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr]
                have hle : ∀ (l : List (Fin m.val)),
                    l.foldr (fun i acc ↦ max (SpecRealTerm.var (b2 + i.val)).varBound acc) 0 ≤
                      b2 + m.val := by
                  intro l; induction l with
                  | nil => simp
                  | cons a s ihl =>
                    simp only [List.foldr_cons, SpecRealTerm.varBound_var,
                      max_le_iff]; exact ⟨by omega, ihl⟩
                exact hle _
            have htot : ∀ x y : τ₀.Val, evalBinOpVal op τ₀ τ hop x y ≠ .bot := by
              intro x y; cases hop <;> simp [evalBinOpVal_add_real, evalBinOpVal_add_int,
                evalBinOpVal_intLe, evalBinOpVal_intEq, evalBinOpVal_realLt, evalBinOpVal_realMul,
                evalBinOpVal_kland, evalBinOpVal_klor]
            simp only [eval_existsValBlock, SpecFormula.eval_and, eval_binOpGraph]
            have hstep : ∀ (x y : τ₀.Val),
                let ρ' := (ρ.setValBlock b1 x).setValBlock b2 y
                (transTermAux b3 t₁ h1 v₁).eval I ρ' ∧
                  (transTermAux b3 t₂ h2 v₂).eval I ρ' ∧
                  evalBinOpVal op τ₀ τ hop (SpecValTerm.eval ρ' v₁) (SpecValTerm.eval ρ' v₂) =
                    .val (SpecValTerm.eval ρ' out) ↔
                (Flat.bot ∉ evalTerm I t₁ h1 σ ∧ Flat.val x ∈ evalTerm I t₁ h1 σ) ∧
                  (Flat.bot ∉ evalTerm I t₂ h2 σ ∧ Flat.val y ∈ evalTerm I t₂ h2 σ) ∧
                  evalBinOpVal op τ₀ τ hop x y = .val (SpecValTerm.eval ρ out) := by
              intro x y; dsimp only
              have hag' := envAgreesWithState_setValBlock_fresh
                (envAgreesWithState_setValBlock_fresh hag hb1 x) hb2 y
              have hv1_eq : SpecValTerm.eval ((ρ.setValBlock b1 x).setValBlock b2 y) v₁ = x :=
                (eval_specValTerm_setValBlock_fresh hvb1_b2 y).trans
                  (eval_freshValTerm_setValBlock ρ b1 τ₀ x)
              have hv2_eq : SpecValTerm.eval ((ρ.setValBlock b1 x).setValBlock b2 y) v₂ = y :=
                eval_freshValTerm_setValBlock _ b2 τ₀ y
              have ho_eq : SpecValTerm.eval ((ρ.setValBlock b1 x).setValBlock b2 y) out =
                  SpecValTerm.eval ρ out :=
                (eval_specValTerm_setValBlock_fresh hout2 y).trans
                  (eval_specValTerm_setValBlock_fresh hout1 x)
              rw [ihT t₁ hsz₁ h1 b3 v₁ _ hb3 hvb1 hag', ihT t₂ hsz₂ h2 b3 v₂ _ hb3 hvb2 hag',
                hv1_eq, hv2_eq, ho_eq]
            simp only [hstep, PlotkinFlat.bot_mem_extPair_iff, PlotkinFlat.val_mem_extPair_iff]
            constructor
            · rintro ⟨x, y, ⟨hb1', hx⟩, ⟨hb2', hy⟩, heq⟩
              refine ⟨?_, x, y, hx, hy, by simp [PlotkinFlat.embed_def,
                heq]⟩
              push Not
              refine ⟨hb1', hb2', fun a b _ _ ↦ ?_⟩
              cases hv : evalBinOpVal op τ₀ τ hop a b with
              | bot => exact absurd hv (htot a b)
              | val _ => simp [PlotkinFlat.embed_def, hv]
            · rintro ⟨hnb, x, y, hx, hy, hmem⟩
              push Not at hnb
              refine ⟨x, y, ⟨hnb.1, hx⟩, ⟨hnb.2.1, hy⟩, ?_⟩
              cases hv : evalBinOpVal op τ₀ τ hop x y with
              | bot => exact absurd hv (htot x y)
              | val z =>
                have heq : SpecValTerm.eval ρ out = z := by
                  simpa [PlotkinFlat.mem_embed_iff, PlotkinFlat.embed_def, hv] using hmem
                rw [heq]
        | unOp op t =>
          cases ht with
          | unOp hop ht' =>
            rename_i τ₀
            rw [transTermAux_unOp base (hop := hop) (ht := ht') out, evalTerm_unOp I hop ht' σ]
            set b1 := max base out.varBound
            set v := (freshValTerm b1 τ₀).1; set b2 := (freshValTerm b1 τ₀).2
            set w := (freshValTerm b2 τ).1; set b3 := (freshValTerm b2 τ).2
            have hsz' : sizeOf t < n := by simp only [Term.unOp.sizeOf_spec] at hsz; omega
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := le_trans hb1 (freshValTerm_snd_ge _ _)
            have hb3 : ctxSpecBound Γ ≤ b3 := le_trans hb2 (freshValTerm_snd_ge _ _)
            have hout1 : out.varBound ≤ b1 := le_max_right _ _
            have hvb_v2 : v.varBound ≤ b2 := by
              cases τ₀ with
              | int | real | kleene =>
                dsimp only [v, b2, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                  freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr,
                  SpecIntTerm.varBound_var, SpecIntTerm.varBound_zero, SpecIntTerm.varBound_one,
                  SpecIntTerm.varBound_add, SpecIntTerm.varBound_sub, SpecIntTerm.varBound_neg,
                  SpecIntTerm.varBound_floorLog2Abs,
                  SpecRealTerm.varBound_var, SpecRealTerm.varBound_zero, SpecRealTerm.varBound_one,
                    SpecRealTerm.varBound_add, SpecRealTerm.varBound_sub, SpecRealTerm.varBound_mul,
                    SpecRealTerm.varBound_neg, SpecRealTerm.varBound_iota,
                    SpecKleeneTerm.varBound_var, SpecKleeneTerm.varBound_ff,
                    SpecKleeneTerm.varBound_uu, SpecKleeneTerm.varBound_tt,
                    SpecKleeneTerm.varBound_kneg, SpecKleeneTerm.varBound_kland,
                    SpecKleeneTerm.varBound_klor]; omega
              | realArr m =>
                dsimp only [v, b2, freshValTerm_int, freshValTerm_real, freshValTerm_kleene,
                  freshValTerm_realArr, SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr]
                have hle : ∀ (l : List (Fin m.val)),
                    l.foldr (fun i acc ↦ max (SpecRealTerm.var (b1 + i.val)).varBound acc) 0 ≤
                      b1 + m.val := by
                  intro l; induction l with
                  | nil => simp
                  | cons a s ihl =>
                    simp only [List.foldr_cons, SpecRealTerm.varBound_var,
                      max_le_iff]; exact ⟨by omega, ihl⟩
                exact hle _
            have hvb_v3 : v.varBound ≤ b3 := le_trans hvb_v2 (freshValTerm_snd_ge _ _)
            simp only [eval_forallValBlock, eval_existsValBlock, SpecFormula.eval_and,
              SpecFormula.eval_imp, eval_unOpGraph]
            have ht_ev : ∀ x : τ₀.Val,
                (transTermAux b3 t ht' v).eval I (ρ.setValBlock b1 x) ↔
                  Flat.bot ∉ evalTerm I t ht' σ ∧ Flat.val x ∈ evalTerm I t ht' σ := fun x ↦ by
              rw [ihT t hsz' ht' b3 v _ hb3 hvb_v3 (envAgreesWithState_setValBlock_fresh hag hb1 x),
                eval_freshValTerm_setValBlock ρ b1 τ₀ x]
            constructor
            · rintro ⟨hdom, x, htx, hgr⟩
              rw [ht_ev x] at htx
              rw [eval_freshValTerm_setValBlock ρ b1 τ₀ x,
                eval_specValTerm_setValBlock_fresh hout1 x] at hgr
              refine ⟨?_, ?_⟩
              · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
                refine ⟨htx.1, fun a ha ↦ ?_⟩
                obtain ⟨z, hz⟩ := hdom a ((ht_ev a).mpr ⟨htx.1, ha⟩)
                rw [eval_specValTerm_setValBlock_fresh hvb_v2 z,
                  eval_freshValTerm_setValBlock ρ b1 τ₀ a,
                  eval_freshValTerm_setValBlock _ b2 τ z] at hz
                simp [PlotkinFlat.embed_def, hz]
              · rw [PlotkinFlat.val_mem_ext_iff]
                exact ⟨x, htx.2, by simp [PlotkinFlat.embed_def, hgr]⟩
            · rintro ⟨hnb, hval⟩
              rw [PlotkinFlat.bot_mem_ext_iff] at hnb; push Not at hnb
              rw [PlotkinFlat.val_mem_ext_iff] at hval
              obtain ⟨x, hx, hmem⟩ := hval
              have hgr : evalUnOpVal op τ₀ τ hop x = .val (SpecValTerm.eval ρ out) := by
                have hnbx := hnb.2 x hx
                cases hv : evalUnOpVal op τ₀ τ hop x with
                | bot => simp [PlotkinFlat.embed_def, hv] at hnbx
                | val z =>
                  have heq : SpecValTerm.eval ρ out = z := by
                    simpa [PlotkinFlat.mem_embed_iff, PlotkinFlat.embed_def, hv] using hmem
                  rw [heq]
              refine ⟨fun a ha ↦ ?_, x, (ht_ev x).mpr ⟨hnb.1, hx⟩, ?_⟩
              · have ha' := (ht_ev a).mp ha
                have hnba := hnb.2 a ha'.2
                cases hv : evalUnOpVal op τ₀ τ hop a with
                | bot => simp [PlotkinFlat.embed_def, hv] at hnba
                | val z =>
                  refine ⟨z, ?_⟩
                  rw [eval_specValTerm_setValBlock_fresh hvb_v2 z,
                    eval_freshValTerm_setValBlock ρ b1 τ₀ a,
                    eval_freshValTerm_setValBlock _ b2 τ z]
                  exact hv
              · rw [eval_freshValTerm_setValBlock ρ b1 τ₀ x,
                  eval_specValTerm_setValBlock_fresh hout1 x]
                exact hgr
        | callF idx args =>
          cases ht with
          | callF hlen hargs =>
            rw [transTermAux, evalTerm_callF I hlen hargs σ]; dsimp only
            set b1 := max base out.varBound
            set vs := (freshInputArgs b1 (sig.fArity idx)).1
            set b2 := (freshInputArgs b1 (sig.fArity idx)).2
            have hsz_a : sizeOf args < n := by simp only [Term.callF.sizeOf_spec] at hsz; omega
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := le_trans hb1 (freshInputArgs_snd_ge _ _)
            have hout1 : out.varBound ≤ b1 := le_max_right _ _
            have hfv_lt := freshInputArgs_freeVars_lt b1 (sig.fArity idx)
            have hargs_ev : ∀ a : TupleVal (sig.fArity idx),
                (transArgsAux (b2 + 1) (sig.fArity idx) args hlen hargs vs).eval I
                  (ρ.setInputArgs b1 a) ↔
                Flat.bot ∉ evalArgsTuple I (sig.fArity idx) args hlen hargs σ ∧
                Flat.val a ∈ evalArgsTuple I (sig.fArity idx) args hlen hargs σ := fun a ↦ by
              rw [ihA (sig.fArity idx) args hsz_a hlen hargs (b2 + 1) vs _
                (by omega) (fun k hk ↦ Nat.lt_succ_of_lt (hfv_lt.1 k hk))
                (fun k hk ↦ Nat.lt_succ_of_lt (hfv_lt.2 k hk))
                (envAgreesWithState_setInputArgs_fresh hag hb1 a),
                eval_freshInputArgs_setInputArgs ρ b1 (sig.fArity idx) a]
            have hvs_real : ∀ (a : TupleVal (sig.fArity idx)) (r : ℝ),
                SpecInputArgs.eval ((ρ.setInputArgs b1 a).setReal b2 r) vs = a := fun a r ↦
              (SpecInputArgs.eval_congr_of_freeVars
                (ρ₁ := (ρ.setInputArgs b1 a).setReal b2 r) (ρ₂ := ρ.setInputArgs b1 a)
                (fun _ _ ↦ rfl)
                (fun k hk ↦ by
                  rw [SpecEnv.setReal_realVar]
                  exact Function.update_of_ne (ne_of_lt (hfv_lt.2 k hk)) _ _)).trans
                (eval_freshInputArgs_setInputArgs ρ b1 (sig.fArity idx) a)
            simp only [eval_forallInputArgs, eval_existsInputArgs, SpecFormula.eval_and,
              SpecFormula.eval_imp, SpecFormula.eval_existsReal, SpecFormula.eval_graphF,
              SpecRealTerm.eval_var]
            constructor
            · rintro ⟨hdom, a, ha_ev, hgf⟩
              rw [hargs_ev a] at ha_ev
              rw [eval_freshInputArgs_setInputArgs ρ b1 (sig.fArity idx) a] at hgf
              have ho_eq : SpecRealTerm.eval (ρ.setInputArgs b1 a) out = SpecRealTerm.eval ρ out :=
                eval_specValTerm_setInputArgs_fresh (στ := .real) hout1 a
              rw [ho_eq] at hgf
              refine ⟨?_, ?_⟩
              · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
                refine ⟨ha_ev.1, fun a' ha' ↦ ?_⟩
                obtain ⟨r, hr⟩ := hdom a' ((hargs_ev a').mpr ⟨ha_ev.1, ha'⟩)
                rw [hvs_real a' r] at hr
                simp only [SpecEnv.setReal_realVar,
                  Function.update_self] at hr
                simp [PlotkinFlat.embed_def, hr]
              · rw [PlotkinFlat.val_mem_ext_iff]
                exact ⟨a, ha_ev.2, by simp [PlotkinFlat.embed_def,
                  SpecValTerm.eval_real, hgf]⟩
            · rintro ⟨hnb, hval⟩
              rw [PlotkinFlat.bot_mem_ext_iff] at hnb; push Not at hnb
              rw [PlotkinFlat.val_mem_ext_iff] at hval
              obtain ⟨a, ha, hmem⟩ := hval
              have hgf : I.evalF idx a = .val (out.eval ρ) := by
                have hnba := hnb.2 a ha
                cases hf : I.evalF idx a with
                | bot => simp [PlotkinFlat.embed_def, hf] at hnba
                | val r =>
                  have heq : SpecValTerm.eval ρ out = r := by
                    simpa [PlotkinFlat.mem_embed_iff, PlotkinFlat.embed_def, hf] using hmem
                  rw [heq]
              refine ⟨fun a' ha' ↦ ?_, a, (hargs_ev a).mpr ⟨hnb.1, ha⟩, ?_⟩
              · have ha'' := (hargs_ev a').mp ha'
                have hnba' := hnb.2 a' ha''.2
                cases hf : I.evalF idx a' with
                | bot => simp [PlotkinFlat.embed_def, hf] at hnba'
                | val r =>
                  refine ⟨r, ?_⟩
                  rw [hvs_real a' r]; simp [hf]
              · have ho_eq : SpecRealTerm.eval (ρ.setInputArgs b1 a) out =
                    SpecRealTerm.eval ρ out :=
                  eval_specValTerm_setInputArgs_fresh (στ := .real) hout1 a
                rw [eval_freshInputArgs_setInputArgs ρ b1 (sig.fArity idx) a, ho_eq]
                exact hgf
        | callG idx args =>
          cases ht with
          | callG hlen hargs =>
            rw [transTermAux, evalTerm_callG I hlen hargs σ]; dsimp only
            set b1 := max base out.varBound
            set vs := (freshInputArgs b1 (sig.gArity idx)).1
            set b2 := (freshInputArgs b1 (sig.gArity idx)).2
            have hsz_a : sizeOf args < n := by simp only [Term.callG.sizeOf_spec] at hsz; omega
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := le_trans hb1 (freshInputArgs_snd_ge _ _)
            have hout1 : out.varBound ≤ b1 := le_max_right _ _
            have hfv_lt := freshInputArgs_freeVars_lt b1 (sig.gArity idx)
            have hargs_ev : ∀ a : TupleVal (sig.gArity idx),
                (transArgsAux (b2 + 1) (sig.gArity idx) args hlen hargs vs).eval I
                  (ρ.setInputArgs b1 a) ↔
                Flat.bot ∉ evalArgsTuple I (sig.gArity idx) args hlen hargs σ ∧
                Flat.val a ∈ evalArgsTuple I (sig.gArity idx) args hlen hargs σ := fun a ↦ by
              rw [ihA (sig.gArity idx) args hsz_a hlen hargs (b2 + 1) vs _
                (by omega) (fun k hk ↦ Nat.lt_succ_of_lt (hfv_lt.1 k hk))
                (fun k hk ↦ Nat.lt_succ_of_lt (hfv_lt.2 k hk))
                (envAgreesWithState_setInputArgs_fresh hag hb1 a),
                eval_freshInputArgs_setInputArgs ρ b1 (sig.gArity idx) a]
            have hvs_int : ∀ (a : TupleVal (sig.gArity idx)) (z : ℤ),
                SpecInputArgs.eval ((ρ.setInputArgs b1 a).setInt b2 z) vs = a := fun a z ↦
              (SpecInputArgs.eval_congr_of_freeVars
                (ρ₁ := (ρ.setInputArgs b1 a).setInt b2 z) (ρ₂ := ρ.setInputArgs b1 a)
                (fun k hk ↦ by
                  rw [SpecEnv.setInt_intVar]
                  exact Function.update_of_ne (ne_of_lt (hfv_lt.1 k hk)) _ _)
                (fun _ _ ↦ rfl)).trans
                (eval_freshInputArgs_setInputArgs ρ b1 (sig.gArity idx) a)
            simp only [eval_forallInputArgs, eval_existsInputArgs, SpecFormula.eval_and,
              SpecFormula.eval_imp, SpecFormula.eval_existsInt, SpecFormula.eval_graphG,
              SpecIntTerm.eval_var]
            constructor
            · rintro ⟨hdom, a, ha_ev, hgb, hgv⟩
              rw [hargs_ev a] at ha_ev
              have ho_eq : SpecIntTerm.eval (ρ.setInputArgs b1 a) out = SpecIntTerm.eval ρ out :=
                eval_specValTerm_setInputArgs_fresh (στ := .int) hout1 a
              rw [eval_freshInputArgs_setInputArgs ρ b1 (sig.gArity idx) a] at hgb hgv
              rw [ho_eq] at hgv
              refine ⟨?_, ?_⟩
              · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
                refine ⟨ha_ev.1, fun a' ha' ↦ ?_⟩
                obtain ⟨z, hz_nb, _⟩ := hdom a' ((hargs_ev a').mpr ⟨ha_ev.1, ha'⟩)
                rwa [hvs_int a' z] at hz_nb
              · rw [PlotkinFlat.val_mem_ext_iff]; exact ⟨a, ha_ev.2, hgv⟩
            · rintro ⟨hnb, hval⟩
              rw [PlotkinFlat.bot_mem_ext_iff] at hnb; push Not at hnb
              rw [PlotkinFlat.val_mem_ext_iff] at hval
              obtain ⟨a, ha, hmem⟩ := hval
              refine ⟨fun a' ha' ↦ ?_, a, (hargs_ev a).mpr ⟨hnb.1, ha⟩, ?_, ?_⟩
              · have ha'' := (hargs_ev a').mp ha'
                have hnba' := hnb.2 a' ha''.2
                obtain ⟨z, hz⟩ := exists_val_of_bot_notMem hnba'
                refine ⟨z, ?_, ?_⟩
                · rw [hvs_int a' z]; exact hnba'
                · rw [hvs_int a' z]; simp [hz]
              · rw [eval_freshInputArgs_setInputArgs ρ b1 (sig.gArity idx) a]; exact hnb.2 a ha
              · have ho_eq : SpecIntTerm.eval (ρ.setInputArgs b1 a) out =
                    SpecIntTerm.eval ρ out :=
                  eval_specValTerm_setInputArgs_fresh (στ := .int) hout1 a
                rw [eval_freshInputArgs_setInputArgs ρ b1 (sig.gArity idx) a, ho_eq]
                exact hmem
        | choose bs =>
          cases ht with
          | choose hbs =>
            rw [transTermAux, evalTerm_choose I hbs σ]
            set b1 := max base out.varBound
            set b2 := b1 + bs.length
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := by omega
            have hsz_b : ∀ i : Fin bs.length, sizeOf bs[i] < n := fun i ↦ by
              have hlt : sizeOf bs[i.1] < sizeOf bs :=
                List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
              simp only [Term.choose.sizeOf_spec] at hsz
              change sizeOf bs[i.1] < n; omega
            have htup_ev : ∀ v : Fin bs.length → Kleene,
                (SpecFormula.finAnd fun i : Fin bs.length ↦
                  transTermAux b2 bs[i] (hbs bs[i] (List.getElem_mem i.isLt))
                    (.var (b1 + i.val))).eval I (ρ.setKleeneBlock b1 v) ↔
                Flat.bot ∉ (PlotkinFlat.tupleFin fun i : Fin bs.length ↦
                    evalTerm I bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) σ) ∧
                Flat.val v ∈ (PlotkinFlat.tupleFin fun i : Fin bs.length ↦
                    evalTerm I bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) σ) := fun v ↦ by
              rw [SpecFormula.eval_finAnd, PlotkinFlat.bot_mem_tupleFin_iff,
                PlotkinFlat.val_mem_tupleFin_iff, not_exists]
              have hcoord : ∀ i : Fin bs.length,
                  (transTermAux b2 bs[i] (hbs bs[i] (List.getElem_mem i.isLt))
                    (.var (b1 + i.val))).eval I (ρ.setKleeneBlock b1 v) ↔
                  Flat.bot ∉ evalTerm I bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) σ ∧
                  Flat.val (v i) ∈ evalTerm I bs[i] (hbs bs[i] (List.getElem_mem i.isLt)) σ :=
                fun i ↦ by
                  rw [ihT bs[i] (hsz_b i) (hbs bs[i] (List.getElem_mem i.isLt)) b2
                    (SpecKleeneTerm.var (b1 + i.val)) _ hb2
                    (by
                      simp only [SpecValTerm.varBound_kleene, SpecKleeneTerm.varBound_var, b2]
                      omega)
                    (envAgreesWithState_setKleeneBlock_fresh hag hb1 v)]
                  have hvi : SpecValTerm.eval (τ := .kleene) (ρ.setKleeneBlock b1 v)
                      (SpecKleeneTerm.var (b1 + i.val)) = v i := by
                    have h : b1 ≤ b1 + i.val ∧ b1 + i.val < b1 + bs.length := ⟨by omega, by omega⟩
                    simp only [SpecValTerm.eval_kleene, SpecKleeneTerm.eval_var,
                      SpecEnv.setKleeneBlock_def]
                    rw [dite_eq_left h]
                    congr 1; exact Fin.ext (by simp)
                  rw [hvi]
              simp only [hcoord]
              exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
            have hkb : ∀ (v : Fin bs.length → Kleene) (i : Fin bs.length),
                (SpecKleeneTerm.var (b1 + i.val)).eval (ρ.setKleeneBlock b1 v) = v i := fun v i ↦ by
              have h : b1 ≤ b1 + i.val ∧ b1 + i.val < b1 + bs.length := ⟨by omega, by omega⟩
              simp only [SpecKleeneTerm.eval_var, SpecEnv.setKleeneBlock_def]
              rw [dite_eq_left h]
              congr 1; exact Fin.ext (by simp)
            simp only [forallKleeneBlock_def, eval_existsKleeneBlock, SpecFormula.eval_and,
              SpecFormula.eval_not, not_exists, not_not, SpecFormula.eval_imp,
              SpecFormula.eval_finOr, SpecFormula.eval_intEq, SpecFormula.eval_kleeneEq,
              SpecKleeneTerm.eval_tt, SpecIntTerm.eval_ofNat,
              htup_ev, hkb, eval_specIntTerm_setKleeneBlock]
            constructor
            · rintro ⟨hdom, v, ⟨hnb_t, hv⟩, i, hout_eq, hvi⟩
              refine ⟨?_, ?_⟩
              · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
                refine ⟨hnb_t, fun v' hv' ↦ ?_⟩
                obtain ⟨j, hj⟩ := hdom v' ⟨hnb_t, hv'⟩
                rw [PlotkinFlat.bot_mem_semchoose_iff]; push Not; exact ⟨j, hj⟩
              · rw [PlotkinFlat.val_mem_ext_iff]
                exact ⟨v, hv, PlotkinFlat.val_mem_semchoose_iff.mpr ⟨i, hvi, hout_eq.symm⟩⟩
            · rintro ⟨hnb, hval⟩
              rw [PlotkinFlat.bot_mem_ext_iff] at hnb; push Not at hnb
              rw [PlotkinFlat.val_mem_ext_iff] at hval
              obtain ⟨v, hv, hch⟩ := hval
              obtain ⟨i, hvi, hi_eq⟩ := PlotkinFlat.val_mem_semchoose_iff.mp hch
              refine ⟨fun v' ⟨_, hv'⟩ ↦ ?_, v, ⟨hnb.1, hv⟩, i, hi_eq.symm, hvi⟩
              have hnb' := hnb.2 v' hv'
              rw [PlotkinFlat.bot_mem_semchoose_iff] at hnb'; push Not at hnb'
              exact hnb'
        | kond b u v =>
          cases ht with
          | kond hb hu hv =>
            rw [transTermAux, evalTerm_kond I hb hu hv σ]; dsimp only
            set b1 := max base out.varBound
            set y := b1; set y₁ := b1 + 1; set y₂ := b1 + 2; set b2 := b1 + 3
            have hsz_b : sizeOf b < n := by simp only [Term.kond.sizeOf_spec] at hsz; omega
            have hsz_u : sizeOf u < n := by simp only [Term.kond.sizeOf_spec] at hsz; omega
            have hsz_v : sizeOf v < n := by simp only [Term.kond.sizeOf_spec] at hsz; omega
            have hb1 : ctxSpecBound Γ ≤ b1 := le_trans hbg (le_max_left _ _)
            have hb2 : ctxSpecBound Γ ≤ b2 := by omega
            have hout2 : out.varBound ≤ b2 := by dsimp only [b2, b1]; omega
            have ev_b : ∀ k : Kleene,
                (transTermAux b2 b hb (.ofKleene k)).eval I ρ ↔
                  Flat.bot ∉ evalTerm I b hb σ ∧ Flat.val k ∈ evalTerm I b hb σ := fun k ↦ by
              have hvb : (SpecKleeneTerm.ofKleene k).varBound ≤ b2 := by
                cases k <;> simp [SpecKleeneTerm.ofKleene_ff, SpecKleeneTerm.ofKleene_uu,
                  SpecKleeneTerm.ofKleene_tt, SpecKleeneTerm.varBound_ff,
                    SpecKleeneTerm.varBound_uu,
                  SpecKleeneTerm.varBound_tt]
              rw [ihT b hsz_b hb b2 (.ofKleene k) ρ hb2 hvb hag]
              simp [SpecValTerm.eval_kleene]
            have ev_u_out : (transTermAux b2 u hu out).eval I ρ ↔
                Flat.bot ∉ evalTerm I u hu σ ∧ Flat.val (out.eval ρ) ∈ evalTerm I u hu σ :=
              ihT u hsz_u hu b2 out ρ hb2 hout2 hag
            have ev_v_out : (transTermAux b2 v hv out).eval I ρ ↔
                Flat.bot ∉ evalTerm I v hv σ ∧ Flat.val (out.eval ρ) ∈ evalTerm I v hv σ :=
              ihT v hsz_v hv b2 out ρ hb2 hout2 hag
            have ev_u_var : ∀ (ρ' : SpecEnv) (k : ℕ), EnvAgreesWithState σ ρ' → k < b2 →
                ((transTermAux b2 u hu (.var k)).eval I ρ' ↔
                  Flat.bot ∉ evalTerm I u hu σ ∧ Flat.val (ρ'.realVar k) ∈ evalTerm I u hu σ) :=
              fun ρ' k hag' hk ↦ ihT u hsz_u hu b2 (.var k) ρ' hb2
                (by
                  simp only [SpecValTerm.varBound_real, SpecRealTerm.varBound_var]
                  omega) hag'
            have ev_v_var : ∀ (ρ' : SpecEnv) (k : ℕ), EnvAgreesWithState σ ρ' → k < b2 →
                ((transTermAux b2 v hv (.var k)).eval I ρ' ↔
                  Flat.bot ∉ evalTerm I v hv σ ∧ Flat.val (ρ'.realVar k) ∈ evalTerm I v hv σ) :=
              fun ρ' k hag' hk ↦ ihT v hsz_v hv b2 (.var k) ρ' hb2
                (by
                  simp only [SpecValTerm.varBound_real, SpecRealTerm.varBound_var]
                  omega) hag'
            simp only [SpecFormula.eval_and, SpecFormula.eval_imp, SpecFormula.eval_or,
              SpecFormula.eval_existsReal, SpecFormula.eval_forallReal, SpecFormula.eval_realEq,
              SpecRealTerm.eval_var]
            have huu_iff : (∃ r : ℝ,
                (transTermAux b2 u hu (.var y)).eval I (ρ.setReal y r) ∧
                (transTermAux b2 v hv (.var y)).eval I (ρ.setReal y r) ∧
                ∀ r₁ r₂ : ℝ,
                  (transTermAux b2 u hu (.var y₁)).eval I (((ρ.setReal y r).setReal y₁ r₁).setReal
                    y₂ r₂) ∧
                  (transTermAux b2 v hv (.var y₂)).eval I (((ρ.setReal y r).setReal y₁ r₁).setReal
                    y₂ r₂) →
                  (((ρ.setReal y r).setReal y₁ r₁).setReal y₂ r₂).realVar y₁ =
                    (((ρ.setReal y r).setReal y₁ r₁).setReal y₂ r₂).realVar y₂) ↔
                ∃ r : ℝ, evalTerm I u hu σ = PlotkinFlat.pure r ∧
                  evalTerm I v hv σ = PlotkinFlat.pure r := by
              have hne12 : y₁ ≠ y₂ := by dsimp only [y₁, y₂]; omega
              constructor
              · rintro ⟨r, hur, hvr, hall⟩
                have hago := envAgreesWithState_setReal_fresh hag (k := y) hb1 r
                rw [ev_u_var _ y hago (by omega), SpecEnv.setReal_realVar,
                  Function.update_self] at hur
                rw [ev_v_var _ y hago (by omega), SpecEnv.setReal_realVar,
                  Function.update_self] at hvr
                refine ⟨r, PlotkinFlat.ext_set fun a ↦ ?_, PlotkinFlat.ext_set fun a ↦ ?_⟩
                · simp only [PlotkinFlat.mem_pure_iff]
                  constructor
                  · intro ha; cases a with
                    | bot => exact absurd ha hur.1
                    | val r₁ =>
                      have hag12 := envAgreesWithState_setReal_fresh
                        (envAgreesWithState_setReal_fresh hago (k := y₁) (by omega) r₁)
                        (k := y₂) (by omega) r
                      have hu1 := (ev_u_var _ y₁ hag12 (by omega)).mpr ⟨hur.1, by
                        simp [Function.update_of_ne hne12, ha]⟩
                      have hv2 := (ev_v_var _ y₂ hag12 (by omega)).mpr ⟨hvr.1, by simp [hvr.2]⟩
                      have heq : r₁ = r := by
                        simpa [SpecEnv.setReal_realVar, Function.update_of_ne hne12] using
                          hall r₁ r ⟨hu1, hv2⟩
                      rw [heq]
                  · intro ha; rw [ha]; exact hur.2
                · simp only [PlotkinFlat.mem_pure_iff]
                  constructor
                  · intro ha; cases a with
                    | bot => exact absurd ha hvr.1
                    | val r₂ =>
                      have hag12 := envAgreesWithState_setReal_fresh
                        (envAgreesWithState_setReal_fresh hago (k := y₁) (by omega) r)
                        (k := y₂) (by omega) r₂
                      have hu1 := (ev_u_var _ y₁ hag12 (by omega)).mpr ⟨hur.1, by
                        simp [Function.update_of_ne hne12, hur.2]⟩
                      have hv2 := (ev_v_var _ y₂ hag12 (by omega)).mpr ⟨hvr.1, by simp [ha]⟩
                      have heq : r = r₂ := by
                        simpa [SpecEnv.setReal_realVar, Function.update_of_ne hne12] using
                          hall r r₂ ⟨hu1, hv2⟩
                      rw [heq]
                  · intro ha; rw [ha]; exact hvr.2
              · rintro ⟨r, hu_eq, hv_eq⟩
                have hago := envAgreesWithState_setReal_fresh hag (k := y) hb1 r
                refine ⟨r,
                  (ev_u_var _ y hago (by omega)).mpr
                    ⟨by rw [hu_eq]; simp [PlotkinFlat.mem_pure_iff],
                    by rw [hu_eq]; simp [SpecEnv.setReal_realVar, PlotkinFlat.mem_pure_iff]⟩,
                  (ev_v_var _ y hago (by omega)).mpr
                    ⟨by rw [hv_eq]; simp [PlotkinFlat.mem_pure_iff],
                    by rw [hv_eq]; simp [SpecEnv.setReal_realVar, PlotkinFlat.mem_pure_iff]⟩,
                  fun r₁ r₂ ⟨hu1, hv2⟩ ↦ ?_⟩
                have hag12 := envAgreesWithState_setReal_fresh
                  (envAgreesWithState_setReal_fresh hago (k := y₁) (by omega) r₁)
                  (k := y₂) (by omega) r₂
                rw [ev_u_var _ y₁ hag12 (by omega), hu_eq] at hu1
                rw [ev_v_var _ y₂ hag12 (by omega), hv_eq] at hv2
                simp only [SpecEnv.setReal_realVar,
                  Function.update_of_ne hne12,
                  Function.update_self, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hu1 hv2 ⊢
                exact hu1.2.trans hv2.2.symm
            have hnb_u_iff : (∃ r : ℝ, (transTermAux b2 u hu (.var y)).eval I (ρ.setReal y r)) ↔
                Flat.bot ∉ evalTerm I u hu σ := by
              constructor
              · rintro ⟨r, hr⟩
                exact ((ev_u_var _ y (envAgreesWithState_setReal_fresh hag (k := y) hb1 r)
                  (by omega)).mp hr).1
              · intro hnb
                obtain ⟨r, hr⟩ := exists_val_of_bot_notMem hnb
                exact ⟨r, (ev_u_var _ y (envAgreesWithState_setReal_fresh hag (k := y) hb1 r)
                  (by omega)).mpr ⟨hnb, by simpa [SpecEnv.setReal_realVar] using hr⟩⟩
            have hnb_v_iff : (∃ r : ℝ, (transTermAux b2 v hv (.var y)).eval I (ρ.setReal y r)) ↔
                Flat.bot ∉ evalTerm I v hv σ := by
              constructor
              · rintro ⟨r, hr⟩
                exact ((ev_v_var _ y (envAgreesWithState_setReal_fresh hag (k := y) hb1 r)
                  (by omega)).mp hr).1
              · intro hnb
                obtain ⟨r, hr⟩ := exists_val_of_bot_notMem hnb
                exact ⟨r, (ev_v_var _ y (envAgreesWithState_setReal_fresh hag (k := y) hb1 r)
                  (by omega)).mpr ⟨hnb, by simpa [SpecEnv.setReal_realVar] using hr⟩⟩
            have hbt := ev_b .tt; have hbf := ev_b .ff; have hbu := ev_b .uu
            dsimp only [SpecKleeneTerm.ofKleene_ff, SpecKleeneTerm.ofKleene_uu,
              SpecKleeneTerm.ofKleene_tt] at hbt hbf hbu
            rw [hbt, hbf, hbu, ev_u_out, ev_v_out, huu_iff, hnb_u_iff, hnb_v_iff]
            simp only [PlotkinFlat.bot_mem_ext1_iff, PlotkinFlat.val_mem_ext1_iff]
            constructor
            · rintro ⟨hc1, hc2, hc3, hc4⟩
              have hb_nb : Flat.bot ∉ evalTerm I b hb σ := by
                rcases hc4 with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
              refine ⟨?_, ?_⟩
              · push Not
                refine ⟨hb_nb, fun k hk ↦ ?_⟩
                cases k with
                | tt => exact hc1 ⟨hb_nb, hk⟩
                | ff => exact hc2 ⟨hb_nb, hk⟩
                | uu =>
                  obtain ⟨r, hur, hvr⟩ := hc3 ⟨hb_nb, hk⟩
                  rw [hur, hvr, PlotkinFlat.semkond_uu_of_eq_pure]
                  simp [PlotkinFlat.mem_pure_iff]
              · rcases hc4 with ⟨⟨_, htt⟩, _, hu_m⟩ | ⟨⟨_, hff⟩, _, hv_m⟩ | ⟨⟨_, huu⟩, _, hu_m⟩
                · exact ⟨.tt, htt, hu_m⟩
                · exact ⟨.ff, hff, hv_m⟩
                · obtain ⟨r, hur, hvr⟩ := hc3 ⟨hb_nb, huu⟩
                  refine ⟨.uu, huu, ?_⟩
                  rw [hur, hvr, PlotkinFlat.semkond_uu_of_eq_pure]
                  rwa [hur] at hu_m
            · rintro ⟨hnb, k, hk, hmem⟩
              push Not at hnb
              refine ⟨fun ⟨_, htt⟩ ↦ hnb.2 .tt htt, fun ⟨_, hff⟩ ↦ hnb.2 .ff hff, fun ⟨_,
                huu⟩ ↦ ?_, ?_⟩
              · have hnbu := hnb.2 .uu huu
                by_contra hno
                have hbot : PlotkinFlat.semkond .uu (evalTerm I u hu σ) (evalTerm I v hv σ) = ⊥ :=
                  by
                  rw [PlotkinFlat.semkond_uu_def]; simp only [hno, ↓reduceDIte]
                rw [hbot] at hnbu; simp at hnbu
              · cases k with
                | tt => exact Or.inl ⟨⟨hnb.1, hk⟩, hnb.2 .tt hk, hmem⟩
                | ff => exact Or.inr (Or.inl ⟨⟨hnb.1, hk⟩, hnb.2 .ff hk, hmem⟩)
                | uu =>
                  have hnbu := hnb.2 .uu hk
                  have hex : ∃ r : ℝ, evalTerm I u hu σ = PlotkinFlat.pure r ∧
                      evalTerm I v hv σ = PlotkinFlat.pure r := by
                    by_contra hno
                    have hbot : PlotkinFlat.semkond .uu (evalTerm I u hu σ)
                        (evalTerm I v hv σ) = ⊥ := by
                      rw [PlotkinFlat.semkond_uu_def]; simp only [hno, ↓reduceDIte]
                    rw [hbot] at hnbu; simp at hnbu
                  obtain ⟨r, hur, hvr⟩ := hex
                  rw [hur, hvr, PlotkinFlat.semkond_uu_of_eq_pure] at hmem
                  refine Or.inr (Or.inr ⟨⟨hnb.1, hk⟩, ?_, ?_⟩)
                  · rw [hur]; simp [PlotkinFlat.mem_pure_iff]
                  · rw [hur]; exact hmem
      · intro tys args hsz hlen hargs base vs ρ hbg hfv1 hfv2 hag
        cases tys with
        | nil =>
          cases args with
          | nil => rw [transArgsAux, evalArgsTuple_nil]; simp [PlotkinFlat.mem_pure_iff]
          | cons _ _ => simp at hlen
        | cons τ rest =>
          cases args with
          | nil => simp at hlen
          | cons a as =>
            rcases vs with ⟨aTerm, restTerms⟩
            unfold transArgsAux; dsimp only
            rw [evalArgsTuple_cons]
            have hsz_a : sizeOf a < n := by simp only [List.cons.sizeOf_spec] at hsz; omega
            have hsz_as : sizeOf as < n := by simp only [List.cons.sizeOf_spec] at hsz; omega
            simp only [SpecInputArgs.freeVars_cons,
              List.mem_append] at hfv1 hfv2
            have h1 : (transTermAux base a (hargs ⟨0, by simp⟩) (inputTermToVal aTerm)).eval I ρ ↔
                Flat.bot ∉ evalTerm I a (hargs ⟨0, by simp⟩) σ ∧
                Flat.val (SpecInputTerm.eval ρ aTerm) ∈ evalTerm I a (hargs ⟨0, by simp⟩) σ := by
              cases τ with
              | int =>
                exact ihT a hsz_a (hargs ⟨0, by simp⟩) base aTerm ρ hbg
                  (SpecIntTerm.varBound_le_of_freeVars aTerm
                    (fun k h ↦ hfv1 k (Or.inl h)) (fun k h ↦ hfv2 k (Or.inl h))) hag
              | real =>
                exact ihT a hsz_a (hargs ⟨0, by simp⟩) base aTerm ρ hbg
                  (SpecRealTerm.varBound_le_of_freeVars aTerm
                    (fun k h ↦ hfv1 k (Or.inl h)) (fun k h ↦ hfv2 k (Or.inl h))) hag
              | realArr m =>
                refine ihT a hsz_a (hargs ⟨0, by simp⟩) base aTerm ρ hbg ?_ hag
                dsimp only [SpecValTerm.varBound_int, SpecValTerm.varBound_real,
                  SpecValTerm.varBound_kleene, SpecValTerm.varBound_realArr]
                have hle : ∀ l : List (Fin m.val), (∀ i ∈ l, (aTerm i).varBound ≤ base) →
                    l.foldr (fun i acc ↦ max (aTerm i).varBound acc) 0 ≤ base := by
                  intro l; induction l with
                  | nil => intro _; exact Nat.zero_le _
                  | cons x s ihl =>
                    intro h; exact max_le (h x List.mem_cons_self)
                      (ihl fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
                refine hle (List.finRange m.val) fun i _ ↦
                  SpecRealTerm.varBound_le_of_freeVars (aTerm i) ?_ ?_
                · intro k hk
                  exact hfv1 k (Or.inl ((foldr_pair_mem (List.finRange m.val) _ k).1.mpr
                    ⟨i, List.mem_finRange i, hk⟩))
                · intro k hk
                  exact hfv2 k (Or.inl ((foldr_pair_mem (List.finRange m.val) _ k).2.mpr
                    ⟨i, List.mem_finRange i, hk⟩))
            have h2 := ihA rest as hsz_as (by simpa using hlen)
              (fun i ↦ hargs ⟨i.1 + 1, by simp [i.isLt]⟩) base restTerms ρ hbg
              (fun k h ↦ hfv1 k (Or.inr h)) (fun k h ↦ hfv2 k (Or.inr h)) hag
            simp only [SpecFormula.eval_and, h1, h2, SpecInputArgs.eval_cons,
              PlotkinFlat.bot_mem_extPair_iff, PlotkinFlat.val_mem_extPair_iff]
            constructor
            · rintro ⟨⟨hb1, hv1⟩, ⟨hb2, hv2⟩⟩
              refine ⟨?_, SpecInputTerm.eval ρ aTerm, SpecInputArgs.eval ρ restTerms, hv1, hv2,
                by simp [PlotkinFlat.mem_pure_iff]⟩
              push Not; exact ⟨hb1, hb2, fun _ _ _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
            · rintro ⟨hnb, v1, v2, hv1, hv2, hmem⟩
              push Not at hnb
              simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq, Prod.mk.injEq] at hmem
              rcases hmem with ⟨heq1, heq2⟩
              exact ⟨⟨hnb.1, heq1 ▸ hv1⟩, ⟨hnb.2.1, heq2 ▸ hv2⟩⟩
  exact ⟨fun t {_} ht base out ρ h1 h2 h3 ↦ (hmain (sizeOf t)).1 t le_rfl ht base out ρ h1 h2 h3,
    fun tys args hlen hargs base vs ρ h1 h2 h3 h4 ↦
      (hmain (sizeOf args)).2 tys args le_rfl hlen hargs base vs ρ h1 h2 h3 h4⟩

/-- **Lemma 6.4 (`l:pred_trans2`, `lmcs_final.tex` lines 2560–2620)**: for every well-typed term
`Γ ⊢ t : τ` in `ERC(F, G)`, the specification formula `transTerm ht out` in `L(F, G)` defines the
exact graph of `⟦Γ ⊢ t : τ⟧`. -/
theorem transTerm_eval_iff {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    {t : Term sig} {τ : Ty} (ht : HasType Γ t τ) (out : SpecValTerm τ)
    {σ : State Γ} {ρ : SpecEnv} (hag : EnvAgreesWithState σ ρ) :
    (transTerm ht out).eval I ρ ↔
      Flat.bot ∉ evalTerm I t ht σ ∧ Flat.val (SpecValTerm.eval ρ out) ∈ evalTerm I t ht σ :=
  (transTermAux_eval_iff_mutual I σ).1 t ht (max (ctxSpecBound Γ) out.varBound) out ρ
    (le_max_left _ _) (le_max_right _ _) hag

end Papers.arxiv_1608_05787
