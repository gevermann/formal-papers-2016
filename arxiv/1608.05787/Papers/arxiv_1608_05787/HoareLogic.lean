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

public import Papers.arxiv_1608_05787.HoareSubst

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total-Correctness Hoare Logic of `ERC(F, G)` (`Section 6.3` & `Appendix A`)

Formalizes **Definition 6.7** (`HoareValid`), **Definition 6.8 / Figure 3** (`HoareDeriv` with
all 8 inference rules including `assign`, `arrAssign` via `ArrPre`/`semupdate`, `letDecl`, `seq`,
`ite`, and `whileLoop` with ghost variables `ξ, ξ'`, variant `V`, and step bound `L`),
**Lemma A.1** (`loopB`, `loopC`, `whileIter_eq_loopC_union_loopB`), and **Theorem 6.11**
(`hoare_sound` [HEADLINE], `lmcs_final.tex` lines 2692–2937, 3141–3355).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 2. Total-Correctness Semantics (`Definition 6.7`) and Hoare Calculus (`Figure 3`) -/

section HoareCalculus

/-- **Definition 6.7** (`lmcs_final.tex` lines 2692–2709): total-correctness validity
`Γ ⊨ {φ} S {ψ} ▷ Γ'` of a Hoare triple in `ERC(F, G)`. -/
def HoareValid {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx}
    (φ : SpecFormula sig) (S : Cmd sig) (hS : CmdWellFormed Γ S Γ')
    (ψ : SpecFormula sig) : Prop :=
  ∀ σ : State Γ, φ.eval I σ.toSpecEnv →
    Flat.bot ∉ evalCmd I S hS σ ∧
    ∀ δ : State Γ', Flat.val δ ∈ evalCmd I S hS σ → ψ.eval I δ.toSpecEnv

/-- Assignment / `let`-declaration precondition from Figure 3 (`lmcs_final.tex` lines 2755–2778):
`(∃ w, ⟦t⟧(w)) ∧ (∀ w, ⟦t⟧(w) → ψ[w/x])`. -/
def assignPreFormula {sig : ExtSig} {Γ : Ctx} (x : Var) {τ : Ty} {t : Term sig}
    (ht : HasType Γ t τ) (ψ : SpecFormula sig) : SpecFormula sig :=
  let b := max (ctxSpecBound Γ) ψ.allVarBound
  let w := (freshValTerm b τ).1
  .and (existsValBlock b τ (transTerm ht w))
    (forallValBlock b τ (.imp (transTerm ht w) (ψ.renameVal x τ b)))

/-- Array update graph formula `semupdate(x, i, w, y)` from Figure 3 (`lmcs_final.tex`
lines 2850–2853). -/
def semupdateFormula {sig : ExtSig} (x : Var) (n : ℕ+) (iT : SpecIntTerm) (wT : SpecRealTerm)
    (yT : Fin n.val → SpecRealTerm) : SpecFormula sig :=
  .and (.and (.intLe .zero iT) (.intLt iT (.ofNat n.val)))
    (SpecFormula.finAnd fun j : Fin n.val ↦
      .or (.and (.realEq (yT j) (.var (arrSlot x j.val))) (.not (.intEq iT (.ofNat j.val))))
        (.and (.realEq (yT j) wT) (.intEq iT (.ofNat j.val))))

theorem eval_semupdateFormula {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (x : Var) (n : ℕ+) (iT : SpecIntTerm) (wT : SpecRealTerm) (yT : Fin n.val → SpecRealTerm) :
    (semupdateFormula x n iT wT yT).eval I ρ ↔
      PlotkinFlat.semupdate (fun j : Fin n.val ↦ ρ.realVar (arrSlot x j.val))
        (iT.eval ρ) (wT.eval ρ) = .val (fun j : Fin n.val ↦ (yT j).eval ρ) := by
  simp only [semupdateFormula, SpecFormula.eval_and, SpecFormula.eval_not, SpecFormula.eval_intLe,
    SpecFormula.eval_intLt, SpecFormula.eval_intEq, SpecFormula.eval_realEq,
    SpecIntTerm.eval_zero, SpecIntTerm.eval_ofNat, SpecRealTerm.eval_var,
    SpecFormula.eval_finAnd, SpecFormula.eval_or, PlotkinFlat.semupdate_def]
  by_cases h : 0 ≤ iT.eval ρ ∧ iT.eval ρ < (n.val : ℤ)
  · rw [dite_eq_left h]
    simp only [h, true_and, Flat.val.injEq, funext_iff]
    refine forall_congr' fun j ↦ ?_
    by_cases hji : j = ⟨(iT.eval ρ).toNat, by omega⟩
    · rw [hji, Function.update_self]
      have heq' : iT.eval ρ = ((iT.eval ρ).toNat : ℤ) := (Int.toNat_of_nonneg h.1).symm
      exact ⟨fun hc ↦ hc.elim (fun h1 ↦ absurd heq' h1.2) (fun h2 ↦ h2.1.symm),
        fun he ↦ Or.inr ⟨he.symm, heq'⟩⟩
    · have hne : iT.eval ρ ≠ (j.val : ℤ) := by
        intro heq; apply hji; apply Fin.ext
        have : (iT.eval ρ).toNat = j.val := by rw [heq]; exact Int.toNat_natCast j.val
        exact this.symm
      simp only [Function.update_of_ne hji, hne, not_false_eq_true, and_true, and_false, or_false]
      exact eq_comm
  · rw [dite_eq_right h]
    simp [h]

/-- Array assignment precondition `ArrPre(ψ, x, m, t)` from Figure 3 (`lmcs_final.tex`
lines 2841–2846). -/
def arrPreFormula {sig : ExtSig} {Γ : Ctx} (x : Var) (n : ℕ+) {m t : Term sig}
    (hm : HasType Γ m .int) (ht : HasType Γ t .real) (ψ : SpecFormula sig) : SpecFormula sig :=
  let b0 := max (ctxSpecBound Γ) ψ.allVarBound
  let iSlot := b0
  let wSlot := b0 + 1
  let yBase := b0 + 2
  let yT := (freshValTerm yBase (.realArr n)).1
  .and (.existsInt iSlot (.existsReal wSlot
      (.and (transTerm hm (.var iSlot)) (transTerm ht (.var wSlot)))))
    (.and (.forallInt iSlot
        (.imp (transTerm hm (.var iSlot))
          (.and (.intLe .zero (.var iSlot)) (.intLt (.var iSlot) (.ofNat n.val)))))
      (.forallInt iSlot (.forallReal wSlot
        (.imp (.and (transTerm hm (.var iSlot)) (transTerm ht (.var wSlot)))
          (forallValBlock yBase (.realArr n)
            (.imp (semupdateFormula x n (.var iSlot) (.var wSlot) yT)
              (ψ.renameVal x (.realArr n) yBase)))))))

/-- **Definition 6.8 (Figure 3)** (`lmcs_final.tex` lines 2715–2855): inductive derivability
`Γ ⊢ {φ} S {ψ} ▷ Γ'` in the Hoare logic of `ERC(F, G)`, comprising all 8 inference rules. -/
inductive HoareDeriv {sig : ExtSig} (I : ExtInterp sig) :
    {Γ Γ' : Ctx} → SpecFormula sig → (S : Cmd sig) → CmdWellFormed Γ S Γ' →
    SpecFormula sig → Prop
  | conseq {Γ Γ' : Ctx} {φ φ' ψ' ψ : SpecFormula sig} {S : Cmd sig}
      {hS : CmdWellFormed Γ S Γ'}
      (hpre : ∀ σ : State Γ, φ.eval I σ.toSpecEnv → φ'.eval I σ.toSpecEnv)
      (hpost : ∀ δ : State Γ', ψ'.eval I δ.toSpecEnv → ψ.eval I δ.toSpecEnv)
      (hderiv : HoareDeriv I φ' S hS ψ') :
      HoareDeriv I φ S hS ψ
  | skip {Γ : Ctx} (ψ : SpecFormula sig) :
      HoareDeriv I ψ .skip (.skip Γ) ψ
  | assign {Γ : Ctx} {x : Var} {t : Term sig} {τ : Ty}
      (ht : HasType Γ t τ) (hx : Γ.lookup x = some τ)
      (ψ : SpecFormula sig) (hψ : ψ.VarsInCtx Γ) :
      HoareDeriv I (assignPreFormula x ht ψ) (.assign x t) (.assign ht hx) ψ
  | arrAssign {Γ : Ctx} {x : Var} {m t : Term sig} {n : ℕ+}
      (hm : HasType Γ m .int) (ht : HasType Γ t .real) (hx : Γ.lookup x = some (.realArr n))
      (ψ : SpecFormula sig) (hψ : ψ.VarsInCtx Γ) :
      HoareDeriv I (arrPreFormula x n hm ht ψ) (.arrAssign x m t) (.arrAssign hm ht hx) ψ
  | letDecl {Γ : Ctx} {x : Var} {τ : Ty} {t : Term sig}
      (hfresh : x ∉ Γ.dom) (ht : HasType Γ t τ)
      (ψ : SpecFormula sig) (hψ : ψ.VarsInCtx (Γ ++ [(x, τ)])) :
      HoareDeriv I (assignPreFormula x ht ψ) (.letDecl x τ t) (.letDecl hfresh ht) ψ
  | seq {Γ Γ₁ Γ₂ : Ctx} {S₁ S₂ : Cmd sig}
      {h1 : CmdWellFormed Γ S₁ Γ₁} {h2 : CmdWellFormed Γ₁ S₂ Γ₂}
      {φ θ ψ : SpecFormula sig}
      (hd1 : HoareDeriv I φ S₁ h1 θ) (hd2 : HoareDeriv I θ S₂ h2 ψ) :
      HoareDeriv I φ (.seq S₁ S₂) (.seq h1 h2) ψ
  | ite {Γ Γ₁ Γ₂ : Ctx} {b : Term sig} {S₁ S₂ : Cmd sig}
      (hb : HasType Γ b .kleene)
      {h1 : CmdWellFormed Γ S₁ Γ₁} {h2 : CmdWellFormed Γ S₂ Γ₂}
      {φ ψ : SpecFormula sig} (hψ : ψ.VarsInCtx Γ)
      (hd1 : HoareDeriv I (.and φ (transTerm hb .tt)) S₁ h1 ψ)
      (hd2 : HoareDeriv I (.and φ (transTerm hb .ff)) S₂ h2 ψ) :
      HoareDeriv I
        (.and φ (.and (.or (transTerm hb .tt) (transTerm hb .ff)) (.not (transTerm hb .uu))))
        (.ite b S₁ S₂) (.ite hb h1 h2) ψ
  | whileLoop {Γ Γ₁ Γ₂ : Ctx} {b : Term sig} {S : Cmd sig}
      (hb : HasType Γ b .kleene) (hS : CmdWellFormed Γ S Γ₁)
      (inv : SpecFormula sig) (V L : SpecRealTerm)
      (ξ ξ' : Var)
      (hξ : ξ ∉ Γ.dom) (hξ' : ξ' ∉ Γ.dom) (hξne : ξ ≠ ξ')
      (hinv_ctx : inv.VarsInCtx Γ) (hV_ctx : V.VarsInCtx Γ) (hL_ctx : L.VarsInCtx Γ)
      (hS_ghost : CmdWellFormed (Γ ++ [(ξ, .real)] ++ [(ξ', .real)]) S Γ₂)
      (hbody_deriv :
        HoareDeriv I
          (.and (transTerm hb .tt)
            (.and inv (.and (.realEq V (.var (arrSlot ξ 0))) (.realEq L (.var (arrSlot ξ' 0))))))
          S hS_ghost
          (.and inv
            (.and (.realLe V (.sub (.var (arrSlot ξ 0)) (.var (arrSlot ξ' 0))))
              (.realEq L (.var (arrSlot ξ' 0))))))
      (hL_pos : ∀ σ : State Γ, (SpecFormula.and inv (transTerm hb .tt)).eval I σ.toSpecEnv →
        0 < L.eval σ.toSpecEnv)
      (hb_def : ∀ σ : State Γ, inv.eval I σ.toSpecEnv →
        ((transTerm hb .tt).eval I σ.toSpecEnv ∨ (transTerm hb .ff).eval I σ.toSpecEnv) ∧
        ¬ (transTerm hb .uu).eval I σ.toSpecEnv)
      (hV_term : ∀ σ : State Γ, inv.eval I σ.toSpecEnv → V.eval σ.toSpecEnv ≤ 0 →
        ∀ k : Kleene, (transTerm hb (.ofKleene k)).eval I σ.toSpecEnv → k = .ff) :
      HoareDeriv I inv (.whileLoop b S) (.whileLoop hb hS) (.and inv (transTerm hb .ff))

end HoareCalculus

/-! ### 3. Appendix A: `loopB`, `loopC`, and Lemma A.1 -/

section AppendixA

/-- Active states `B^n_{b, S}(σ)` still requiring further loop iterations after `n` steps
(`Appendix A`, `lmcs_final.tex` lines 3150–3159). -/
def loopB {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) : ℕ → X → Set X
  | 0, σ => {σ}
  | n + 1, σ => {δ' | ∃ δ ∈ loopB b S n σ, Flat.val Kleene.tt ∈ b δ ∧ Flat.val δ' ∈ S δ}

/-- Escaped results `C^n_{b, S}(σ)` (normal loop exits or `⊥`) accumulated during the first `n`
iterations (`Appendix A`, `lmcs_final.tex` lines 3152–3168). -/
def loopC {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    ℕ → X → Set (Flat X)
  | 0, _ => ∅
  | n + 1, σ =>
      loopC b S n σ ∪
        {c | ∃ δ ∈ loopB b S n σ, ∃ l ∈ b δ, ∃ d ∈ S δ,
          (l = .val .ff ∧ c = .val δ) ∨
          (l ≠ .val .ff ∧ ¬ (l = .val .tt ∧ d ≠ .bot) ∧ c = .bot)}

/-- Alternative recursive characterization of `B^{n+1}` (`lmcs_final.tex` lines 3186–3233). -/
theorem loopB_succ_eq {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    ∀ (n : ℕ) (σ : X),
      loopB b S (n + 1) σ =
        {γ | ∃ δ : X, Flat.val Kleene.tt ∈ b σ ∧ Flat.val δ ∈ S σ ∧ γ ∈ loopB b S n δ}
  | 0, σ => by
    ext γ; simp [loopB]
  | n + 1, σ => by
    ext γ
    change (∃ δ ∈ loopB b S (n + 1) σ, Flat.val Kleene.tt ∈ b δ ∧ Flat.val γ ∈ S δ) ↔
      ∃ δ, Flat.val Kleene.tt ∈ b σ ∧ Flat.val δ ∈ S σ ∧
        ∃ δ₁ ∈ loopB b S n δ, Flat.val Kleene.tt ∈ b δ₁ ∧ Flat.val γ ∈ S δ₁
    rw [loopB_succ_eq b S n σ]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨δ, ⟨δ₀, htb, hδ₀, hδ⟩, htb', hγ⟩
      exact ⟨δ₀, htb, hδ₀, δ, hδ, htb', hγ⟩
    · rintro ⟨δ₀, htb, hδ₀, δ, hδ, htb', hγ⟩
      exact ⟨δ, ⟨δ₀, htb, hδ₀, hδ⟩, htb', hγ⟩

/-- Alternative recursive characterization of `C^{n+1}` (`lmcs_final.tex` lines 3237–3296). -/
theorem loopC_succ_eq {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    ∀ (n : ℕ) (σ : X) (c : Flat X),
      c ∈ loopC b S (n + 1) σ ↔
        ∃ l ∈ b σ, ∃ d ∈ S σ,
          (l = .val .tt ∧ ∃ δ : X, d = .val δ ∧ c ∈ loopC b S n δ) ∨
          (l = .val .ff ∧ c = .val σ) ∨
          (l ≠ .val .ff ∧ ¬ (l = .val .tt ∧ d ≠ .bot) ∧ c = .bot)
  | 0, σ, c => by
    simp [loopC, loopB]
  | n + 1, σ, c => by
    change (c ∈ loopC b S (n + 1) σ ∨
      ∃ δ ∈ loopB b S (n + 1) σ, ∃ l ∈ b δ, ∃ d ∈ S δ,
        (l = .val .ff ∧ c = .val δ) ∨
        (l ≠ .val .ff ∧ ¬ (l = .val .tt ∧ d ≠ .bot) ∧ c = .bot)) ↔ _
    rw [loopC_succ_eq b S n σ c, loopB_succ_eq b S n σ]
    simp only [loopC, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨l, hl, d, hd, hcase⟩ | ⟨δ, ⟨δ₀, htt, hδ₀, hδ⟩, l', hl', d', hd', hcase⟩)
      · refine ⟨l, hl, d, hd, ?_⟩
        rcases hcase with ⟨rfl, δ, rfl, hc⟩ | hff | hbot
        · exact Or.inl ⟨rfl, δ, rfl, Or.inl hc⟩
        · exact Or.inr (Or.inl hff)
        · exact Or.inr (Or.inr hbot)
      · exact ⟨.val .tt, htt, .val δ₀, hδ₀,
          Or.inl ⟨rfl, δ₀, rfl, Or.inr ⟨δ, hδ, l', hl', d', hd', hcase⟩⟩⟩
    · rintro ⟨l, hl, d, hd, ⟨rfl, δ₀, rfl, hc | ⟨δ, hδ, l', hl', d', hd', hcase⟩⟩ | hff | hbot⟩
      · exact Or.inl ⟨.val .tt, hl, .val δ₀, hd, Or.inl ⟨rfl, δ₀, rfl, hc⟩⟩
      · exact Or.inr ⟨δ, ⟨δ₀, hl, hd, hδ⟩, l', hl', d', hd', hcase⟩
      · exact Or.inl ⟨l, hl, d, hd, Or.inr (Or.inl hff)⟩
      · exact Or.inl ⟨l, hl, d, hd, Or.inr (Or.inr hbot)⟩

/-- **Lemma A.1** (`lmcs_final.tex` lines 3145–3336): exact decomposition of the `n`-step while-loop
approximant `W^{(n)}_{b, S}(σ)` into escaped outputs `C^n_{b, S}(σ)` plus `⊥` iff `B^n_{b, S}(σ)`
is nonempty. -/
theorem whileIter_eq_loopC_union_loopB {X : Type*} (b : X → PlotkinFlat Kleene)
    (S : X → PlotkinFlat X) (n : ℕ) (σ : X) :
    (PlotkinFlat.whileIter b S n σ).carrier =
      loopC b S n σ ∪ {c | c = Flat.bot ∧ (loopB b S n σ).Nonempty} := by
  induction n generalizing σ with
  | zero =>
    ext c
    change c ∈ PlotkinFlat.whileIter b S 0 σ ↔ _
    cases c <;> simp [PlotkinFlat.whileIter_zero, loopC, loopB]
  | succ n ih =>
    ext c
    change c ∈ PlotkinFlat.whileOp b S (PlotkinFlat.whileIter b S n) σ ↔ _
    rw [PlotkinFlat.whileOp_def]
    simp only [Set.mem_union, Set.mem_ofPred_eq, loopC_succ_eq b S n σ c, loopB_succ_eq b S n σ]
    cases c with
    | val γ =>
      rw [PlotkinFlat.val_mem_ext1_iff]
      simp only [reduceCtorEq, false_and, or_false, and_false, or_false]
      constructor
      · rintro ⟨k, hk, hmem⟩
        cases k with
        | tt =>
          simp only [PlotkinFlat.semcond_tt] at hmem
          rw [PlotkinFlat.val_mem_ext_iff] at hmem
          obtain ⟨δ, hδ, hγ⟩ := hmem
          have hγ' : Flat.val γ ∈ (PlotkinFlat.whileIter b S n δ).carrier := hγ
          rw [ih δ] at hγ'
          rcases hγ' with hc | ⟨hbad, _⟩
          · exact ⟨.val .tt, hk, .val δ, hδ, Or.inl ⟨rfl, δ, rfl, hc⟩⟩
          · cases hbad
        | ff =>
          simp only [PlotkinFlat.semcond_ff, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
          obtain ⟨d, hd⟩ := (S σ).nonempty
          exact ⟨.val .ff, hk, d, hd, Or.inr ⟨rfl, congrArg Flat.val hmem⟩⟩
        | uu => simp [PlotkinFlat.semcond_uu] at hmem
      · rintro ⟨l, hl, d, hd, ⟨rfl, δ, rfl, hc⟩ | ⟨rfl, hγ⟩⟩
        · refine ⟨.tt, hl, PlotkinFlat.val_mem_ext_iff.mpr ⟨δ, hd, ?_⟩⟩
          change Flat.val γ ∈ (PlotkinFlat.whileIter b S n δ).carrier
          rw [ih δ]; exact Or.inl hc
        · exact ⟨.ff, hl, by simp [PlotkinFlat.semcond_ff,
          PlotkinFlat.mem_pure_iff, Flat.val.inj hγ]⟩
    | bot =>
      rw [PlotkinFlat.bot_mem_ext1_iff]
      simp only [reduceCtorEq, and_false, false_or, true_and]
      constructor
      · rintro (hb | ⟨k, hk, hmem⟩)
        · obtain ⟨d, hd⟩ := (S σ).nonempty
          exact Or.inl ⟨.bot, hb, d, hd, Or.inr ⟨by simp, by simp⟩⟩
        · cases k with
          | tt =>
            simp only [PlotkinFlat.semcond_tt] at hmem
            rw [PlotkinFlat.bot_mem_ext_iff] at hmem
            rcases hmem with hSbot | ⟨δ, hδ, hbot⟩
            · exact Or.inl ⟨.val .tt, hk, .bot, hSbot, Or.inr ⟨by simp, by simp⟩⟩
            · have hbot' : Flat.bot ∈ (PlotkinFlat.whileIter b S n δ).carrier := hbot
              rw [ih δ] at hbot'
              rcases hbot' with hc | ⟨_, hne⟩
              · exact Or.inl ⟨.val .tt, hk, .val δ, hδ, Or.inl ⟨rfl, δ, rfl, hc⟩⟩
              · obtain ⟨γ, hγ⟩ := hne
                exact Or.inr ⟨γ, δ, hk, hδ, hγ⟩
          | ff => simp [PlotkinFlat.semcond_ff, PlotkinFlat.mem_pure_iff] at hmem
          | uu =>
            obtain ⟨d, hd⟩ := (S σ).nonempty
            exact Or.inl ⟨.val .uu, hk, d, hd, Or.inr ⟨by simp, by simp⟩⟩
      · rintro (⟨l, hl, d, hd, ⟨rfl, δ, rfl, hc⟩ | ⟨hne_ff, hnot_tt, _⟩⟩ | ⟨γ, δ, htt, hδ, hγ⟩)
        · right; refine ⟨.tt, hl, PlotkinFlat.bot_mem_ext_iff.mpr (Or.inr ⟨δ, hd, ?_⟩)⟩
          change Flat.bot ∈ (PlotkinFlat.whileIter b S n δ).carrier
          rw [ih δ]; exact Or.inl hc
        · cases l with
          | bot => exact Or.inl hl
          | val k =>
            cases k with
            | ff => exact absurd rfl hne_ff
            | uu => exact Or.inr ⟨.uu, hl, by simp [PlotkinFlat.semcond_uu]⟩
            | tt =>
              cases d with
              | bot => exact Or.inr ⟨.tt, hl, PlotkinFlat.bot_mem_ext_iff.mpr (Or.inl hd)⟩
              | val δ => exact absurd ⟨rfl, by simp⟩ hnot_tt
        · right; refine ⟨.tt, htt, PlotkinFlat.bot_mem_ext_iff.mpr (Or.inr ⟨δ, hδ, ?_⟩)⟩
          change Flat.bot ∈ (PlotkinFlat.whileIter b S n δ).carrier
          rw [ih δ]; exact Or.inr ⟨rfl, ⟨γ, hγ⟩⟩

end AppendixA


/-! ### 3. Soundness of Hoare Logic (`Theorem 6.11` [HEADLINE]) -/

section Soundness

/-- **Theorem 6.11 (`t:hoaresound`) [HEADLINE]** (`lmcs_final.tex` lines 2928–2937, 3338–3355):
every Hoare triple derivable in the Hoare logic of `ERC(F, G)` (`Figure 3`) is valid with respect
to the Plotkin-powerdomain denotational semantics (`Definition 6.7`). -/
theorem hoare_sound {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx}
    {φ ψ : SpecFormula sig} {S : Cmd sig} {hS : CmdWellFormed Γ S Γ'}
    (hd : HoareDeriv I φ S hS ψ) :
    HoareValid I φ S hS ψ := by
  induction hd with
  | conseq hpre hpost _ ih =>
    intro σ hφ
    obtain ⟨hnb, hval⟩ := ih σ (hpre σ hφ)
    exact ⟨hnb, fun δ hδ ↦ hpost δ (hval δ hδ)⟩
  | skip ψ =>
    intro σ hψ
    simp only [evalCmd_skip, PlotkinFlat.mem_pure_iff, reduceCtorEq, not_false_eq_true,
      Flat.val.injEq, true_and]
    rintro δ rfl; exact hψ
  | @assign Γ x t τ ht hx ψ hψ =>
    intro σ hpre
    set b := max (ctxSpecBound Γ) ψ.allVarBound
    have hb_ctx : ctxSpecBound Γ ≤ b := le_max_left _ _
    have hb_ψ : ψ.allVarBound ≤ b := le_max_right _ _
    simp only [assignPreFormula, SpecFormula.eval_and, eval_existsValBlock, eval_forallValBlock,
      SpecFormula.eval_imp] at hpre
    obtain ⟨⟨v₀, hv₀⟩, hall⟩ := hpre
    have hag0 := envAgreesWithState_toSpecEnv σ
    have htr : ∀ v : τ.Val, (transTerm ht (freshValTerm b τ).1).eval I
        (σ.toSpecEnv.setValBlock b v) ↔
        Flat.bot ∉ evalTerm I t ht σ ∧ Flat.val v ∈ evalTerm I t ht σ := fun v ↦ by
      rw [transTerm_eval_iff I ht _ (envAgreesWithState_setValBlock_fresh hag0 hb_ctx v),
        eval_freshValTerm_setValBlock σ.toSpecEnv b τ v]
    have hnb_t : Flat.bot ∉ evalTerm I t ht σ := ((htr v₀).mp hv₀).1
    rw [evalCmd_assign I ht hx σ]
    refine ⟨?_, fun δ hδ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      exact ⟨hnb_t, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ
      obtain ⟨v, hv, hmem⟩ := hδ
      simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
      subst hmem
      have hren := hall v ((htr v).mpr ⟨hnb_t, hv⟩)
      rw [eval_renameVal I hb_ψ σ.toSpecEnv v] at hren
      exact (SpecFormula.eval_congr_envAgrees I hψ
        (envAgreesWithState_toSpecEnv (σ.setVar hx v))
        (envAgreesWithState_setVar hag0 hx v)).mpr hren
  | @arrAssign Γ x m t n hm ht hx ψ hψ =>
    intro σ hpre
    set b0 := max (ctxSpecBound Γ) ψ.allVarBound
    set iSlot := b0; set wSlot := b0 + 1; set yBase := b0 + 2
    have hb0_ctx : ctxSpecBound Γ ≤ b0 := le_max_left _ _
    have hb0_ψ : ψ.allVarBound ≤ b0 := le_max_right _ _
    simp only [arrPreFormula, SpecFormula.eval_and, SpecFormula.eval_existsInt,
      SpecFormula.eval_existsReal, SpecFormula.eval_forallInt, SpecFormula.eval_forallReal,
      eval_forallValBlock, SpecFormula.eval_imp, SpecFormula.eval_intLe, SpecFormula.eval_intLt,
      SpecIntTerm.eval_zero, SpecIntTerm.eval_var, SpecIntTerm.eval_ofNat,
      eval_semupdateFormula] at hpre
    obtain ⟨⟨i₀, w₀, hm₀, ht₀⟩, hdom, hall⟩ := hpre
    have hag0 := envAgreesWithState_toSpecEnv σ
    have hm_ev : ∀ (ρ' : SpecEnv) (k : ℤ), EnvAgreesWithState σ ρ' →
        ((transTerm hm (.var iSlot)).eval I (ρ'.setInt iSlot k) ↔
          Flat.bot ∉ evalTerm I m hm σ ∧ Flat.val k ∈ evalTerm I m hm σ) := fun ρ' k hag' ↦ by
      rw [transTerm_eval_iff I hm _ (envAgreesWithState_setInt_fresh hag' (k := iSlot) hb0_ctx k)]
      simp [SpecValTerm.eval_int, SpecEnv.setInt_intVar]
    have ht_ev : ∀ (k : ℤ) (w : ℝ),
        (transTerm ht (.var wSlot)).eval I ((σ.toSpecEnv.setInt iSlot k).setReal wSlot w) ↔
          Flat.bot ∉ evalTerm I t ht σ ∧ Flat.val w ∈ evalTerm I t ht σ := fun k w ↦ by
      have hag' := envAgreesWithState_setReal_fresh
        (envAgreesWithState_setInt_fresh hag0 (k := iSlot) hb0_ctx k) (k := wSlot) (by omega) w
      rw [transTerm_eval_iff I ht _ hag']
      simp [SpecValTerm.eval_real, SpecEnv.setReal_realVar]
    have hm_ev2 : ∀ (k : ℤ) (w : ℝ),
        (transTerm hm (.var iSlot)).eval I ((σ.toSpecEnv.setInt iSlot k).setReal wSlot w) ↔
          Flat.bot ∉ evalTerm I m hm σ ∧ Flat.val k ∈ evalTerm I m hm σ := fun k w ↦ by
      have hag' := envAgreesWithState_setReal_fresh
        (envAgreesWithState_setInt_fresh hag0 (k := iSlot) hb0_ctx k) (k := wSlot) (by omega) w
      rw [transTerm_eval_iff I hm _ hag']
      simp [SpecValTerm.eval_int, SpecEnv.setReal_intVar, SpecEnv.setInt_intVar]
    have hnb_m : Flat.bot ∉ evalTerm I m hm σ := ((hm_ev2 i₀ w₀).mp hm₀).1
    have hnb_t : Flat.bot ∉ evalTerm I t ht σ := ((ht_ev i₀ w₀).mp ht₀).1
    rw [evalCmd_arrAssign I hm ht hx σ]
    refine ⟨?_, fun δ hδ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_extPair_iff]; push Not
      refine ⟨hnb_m, hnb_t, fun k w hk _ ↦ ?_⟩
      have hbd : 0 ≤ k ∧ k < (n.val : ℤ) := by
        have h := hdom k ((hm_ev σ.toSpecEnv k hag0).mpr ⟨hnb_m, hk⟩)
        simpa [SpecEnv.setInt_intVar] using h
      have hsu : PlotkinFlat.semupdate (σ.getVar hx) k w =
          .val (Function.update (σ.getVar hx) ⟨k.toNat, by omega⟩ w) := by
        simp only [PlotkinFlat.semupdate_def]; exact dite_eq_left hbd
      rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨by simp [PlotkinFlat.embed_def, hsu],
        fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
    · rw [PlotkinFlat.val_mem_extPair_iff] at hδ
      obtain ⟨k, w, hk, hw, hmem⟩ := hδ
      rw [PlotkinFlat.val_mem_ext_iff] at hmem
      obtain ⟨a', ha', hδeq⟩ := hmem
      simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hδeq
      subst hδeq
      have hbd : 0 ≤ k ∧ k < (n.val : ℤ) := by
        have h := hdom k ((hm_ev σ.toSpecEnv k hag0).mpr ⟨hnb_m, hk⟩)
        simpa [SpecEnv.setInt_intVar] using h
      have hsu : PlotkinFlat.semupdate (σ.getVar hx) k w = .val a' := by
        cases hsp : PlotkinFlat.semupdate (σ.getVar hx) k w with
        | bot =>
          simp only [PlotkinFlat.semupdate_def, dite_eq_left hbd] at hsp; cases hsp
        | val a'' =>
          have haeq : a' = a'' := by simpa [PlotkinFlat.mem_embed_iff, PlotkinFlat.embed_def,
            hsp] using ha'
          rw [haeq]
      let ρ1 := (σ.toSpecEnv.setInt iSlot k).setReal wSlot w
      have hag1 : EnvAgreesWithState σ ρ1 :=
        envAgreesWithState_setReal_fresh
          (envAgreesWithState_setInt_fresh hag0 (k := iSlot) hb0_ctx k) (k := wSlot) (by omega) w
      have hsu_ev : PlotkinFlat.semupdate
          (fun j : Fin n.val ↦
            (ρ1.setValBlock yBase (τ := .realArr n) a').realVar (arrSlot x j.val))
          ((SpecIntTerm.var iSlot).eval (ρ1.setValBlock yBase (τ := .realArr n) a'))
          ((SpecRealTerm.var wSlot).eval (ρ1.setValBlock yBase (τ := .realArr n) a')) =
          .val (fun j : Fin n.val ↦
            ((freshValTerm yBase (.realArr n)).1 j).eval
              (ρ1.setValBlock yBase (τ := .realArr n) a')) := by
        have hag2 :=
          envAgreesWithState_setValBlock_fresh (base := yBase) (τ := .realArr n) hag1 (by omega) a'
        have hx_eq : (fun j : Fin n.val ↦
            (ρ1.setValBlock yBase (τ := .realArr n) a').realVar (arrSlot x j.val)) =
            σ.getVar hx := funext fun j ↦ hag2.2.2.2 hx j
        have hi_eq : (SpecIntTerm.var iSlot).eval
            (ρ1.setValBlock yBase (τ := .realArr n) a') = k := by
          simp [SpecEnv.setValBlock_realArr, ρ1, SpecEnv.setReal_intVar,
            SpecEnv.setInt_intVar]
        have hw_eq : (SpecRealTerm.var wSlot).eval
            (ρ1.setValBlock yBase (τ := .realArr n) a') = w := by
          have hnot : ¬ (yBase ≤ wSlot ∧ wSlot < yBase + n.val) := by omega
          simp only [SpecRealTerm.eval_var, SpecEnv.setValBlock_realArr]
          rw [dite_eq_right hnot]
          simp [ρ1, SpecEnv.setReal_realVar]
        have hy_eq : (fun j : Fin n.val ↦
            ((freshValTerm yBase (.realArr n)).1 j).eval
              (ρ1.setValBlock yBase (τ := .realArr n) a')) = a' :=
          eval_freshValTerm_setValBlock ρ1 yBase (.realArr n) a'
        rw [hx_eq, hi_eq, hw_eq, hy_eq]; exact hsu
      have hren := hall k w ⟨(hm_ev2 k w).mpr ⟨hnb_m, hk⟩, (ht_ev k w).mpr ⟨hnb_t, hw⟩⟩ a' hsu_ev
      rw [eval_renameVal I (by omega : ψ.allVarBound ≤ yBase) ρ1 a'] at hren
      exact (SpecFormula.eval_congr_envAgrees I hψ
        (envAgreesWithState_toSpecEnv (σ.setVar hx a'))
        (envAgreesWithState_setVar hag1 hx a')).mpr hren
  | @letDecl Γ x τ t hfresh ht ψ hψ =>
    intro σ hpre
    set b := max (ctxSpecBound Γ) ψ.allVarBound
    have hb_ctx : ctxSpecBound Γ ≤ b := le_max_left _ _
    have hb_ψ : ψ.allVarBound ≤ b := le_max_right _ _
    simp only [assignPreFormula, SpecFormula.eval_and, eval_existsValBlock, eval_forallValBlock,
      SpecFormula.eval_imp] at hpre
    obtain ⟨⟨v₀, hv₀⟩, hall⟩ := hpre
    have hag0 := envAgreesWithState_toSpecEnv σ
    have htr : ∀ v : τ.Val, (transTerm ht (freshValTerm b τ).1).eval I
        (σ.toSpecEnv.setValBlock b v) ↔
        Flat.bot ∉ evalTerm I t ht σ ∧ Flat.val v ∈ evalTerm I t ht σ := fun v ↦ by
      rw [transTerm_eval_iff I ht _ (envAgreesWithState_setValBlock_fresh hag0 hb_ctx v),
        eval_freshValTerm_setValBlock σ.toSpecEnv b τ v]
    have hnb_t : Flat.bot ∉ evalTerm I t ht σ := ((htr v₀).mp hv₀).1
    rw [evalCmd_letDecl I hfresh ht σ]
    refine ⟨?_, fun δ hδ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      exact ⟨hnb_t, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ
      obtain ⟨v, hv, hmem⟩ := hδ
      simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
      subst hmem
      have hren := hall v ((htr v).mpr ⟨hnb_t, hv⟩)
      rw [eval_renameVal I hb_ψ σ.toSpecEnv v] at hren
      exact (SpecFormula.eval_congr_envAgrees I hψ
        (envAgreesWithState_toSpecEnv (σ.extend x v))
        (envAgreesWithState_extend hag0 hfresh v)).mpr hren
  | @seq Γ Γ₁ Γ₂ S₁ S₂ h1 h2 φ θ ψ _ _ ih1 ih2 =>
    intro σ hφ
    obtain ⟨hnb1, hval1⟩ := ih1 σ hφ
    rw [evalCmd_seq I h1 h2 σ]
    refine ⟨?_, fun δ hδ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      exact ⟨hnb1, fun γ hγ ↦ (ih2 γ (hval1 γ hγ)).1⟩
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ
      obtain ⟨γ, hγ, hδ'⟩ := hδ
      exact (ih2 γ (hval1 γ hγ)).2 δ hδ'
  | @ite Γ Γ₁ Γ₂ b S₁ S₂ hb h1 h2 φ ψ hψ _ _ ih1 ih2 =>
    intro σ hpre
    simp only [SpecFormula.eval_and, SpecFormula.eval_or, SpecFormula.eval_not] at hpre
    obtain ⟨hφ, htf, hnuu⟩ := hpre
    have hag0 := envAgreesWithState_toSpecEnv σ
    have hb_ev : ∀ k : Kleene, (transTerm hb (.ofKleene k)).eval I σ.toSpecEnv ↔
        Flat.bot ∉ evalTerm I b hb σ ∧ Flat.val k ∈ evalTerm I b hb σ := fun k ↦ by
      rw [transTerm_eval_iff I hb _ hag0]; simp [SpecValTerm.eval_kleene]
    have hnb_b : Flat.bot ∉ evalTerm I b hb σ := by
      rcases htf with h | h
      · exact ((hb_ev .tt).mp h).1
      · exact ((hb_ev .ff).mp h).1
    have hno_uu : Flat.val Kleene.uu ∉ evalTerm I b hb σ := fun huu ↦
      hnuu ((hb_ev .uu).mpr ⟨hnb_b, huu⟩)
    rw [evalCmd_ite I hb h1 h2 σ]
    refine ⟨?_, fun δ hδ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext1_iff]; push Not
      refine ⟨hnb_b, fun k hk ↦ ?_⟩
      cases k with
      | tt =>
        have htt : (transTerm hb .tt).eval I σ.toSpecEnv := (hb_ev .tt).mpr ⟨hnb_b, hk⟩
        obtain ⟨hnb1, _⟩ := ih1 σ ⟨hφ, htt⟩
        rw [PlotkinFlat.semcond_tt, PlotkinFlat.bot_mem_ext_iff]; push Not
        exact ⟨hnb1, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      | ff =>
        have hff : (transTerm hb .ff).eval I σ.toSpecEnv := (hb_ev .ff).mpr ⟨hnb_b, hk⟩
        obtain ⟨hnb2, _⟩ := ih2 σ ⟨hφ, hff⟩
        rw [PlotkinFlat.semcond_ff, PlotkinFlat.bot_mem_ext_iff]; push Not
        exact ⟨hnb2, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      | uu => exact absurd hk hno_uu
    · rw [PlotkinFlat.val_mem_ext1_iff] at hδ
      obtain ⟨k, hk, hmem⟩ := hδ
      cases k with
      | tt =>
        have htt : (transTerm hb .tt).eval I σ.toSpecEnv := (hb_ev .tt).mpr ⟨hnb_b, hk⟩
        obtain ⟨_, hval1⟩ := ih1 σ ⟨hφ, htt⟩
        rw [PlotkinFlat.semcond_tt, PlotkinFlat.val_mem_ext_iff] at hmem
        obtain ⟨γ, hγ, heq⟩ := hmem
        simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at heq; subst heq
        exact (SpecFormula.eval_congr_envAgrees I hψ
          (envAgreesWithState_toSpecEnv (State.restrictEq h1.exists_append γ))
          (envAgreesWithState_restrictEq h1.exists_append (envAgreesWithState_toSpecEnv γ))).mpr
          (hval1 γ hγ)
      | ff =>
        have hff : (transTerm hb .ff).eval I σ.toSpecEnv := (hb_ev .ff).mpr ⟨hnb_b, hk⟩
        obtain ⟨_, hval2⟩ := ih2 σ ⟨hφ, hff⟩
        rw [PlotkinFlat.semcond_ff, PlotkinFlat.val_mem_ext_iff] at hmem
        obtain ⟨γ, hγ, heq⟩ := hmem
        simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at heq; subst heq
        exact (SpecFormula.eval_congr_envAgrees I hψ
          (envAgreesWithState_toSpecEnv (State.restrictEq h2.exists_append γ))
          (envAgreesWithState_restrictEq h2.exists_append (envAgreesWithState_toSpecEnv γ))).mpr
          (hval2 γ hγ)
      | uu => exact absurd hk hno_uu
  | @whileLoop Γ Γ₁ Γ₂ b S hb hS inv V L ξ ξ' hξ hξ' hξne hinv_ctx hV_ctx hL_ctx hS_ghost
      _ hL_pos hb_def hV_term ih_body =>
    intro σ hinv0
    let bodyFn : State Γ → PlotkinFlat (State Γ) := fun δ ↦
      PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hS.exists_append γ))
        (evalCmd I S hS δ)
    let bFn : State Γ → PlotkinFlat Kleene := evalTerm I b hb
    have hb_ev : ∀ (δ : State Γ) (k : Kleene), (transTerm hb (.ofKleene k)).eval I δ.toSpecEnv ↔
        Flat.bot ∉ bFn δ ∧ Flat.val k ∈ bFn δ := fun δ k ↦ by
      rw [transTerm_eval_iff I hb _ (envAgreesWithState_toSpecEnv δ)]
      simp [SpecValTerm.eval_kleene, bFn]
    have hb_safe : ∀ δ : State Γ, inv.eval I δ.toSpecEnv →
        Flat.bot ∉ bFn δ ∧ Flat.val Kleene.uu ∉ bFn δ := fun δ hinv ↦ by
      obtain ⟨htf, hnuu⟩ := hb_def δ hinv
      have hnb : Flat.bot ∉ bFn δ := by
        rcases htf with h | h
        · exact ((hb_ev δ .tt).mp h).1
        · exact ((hb_ev δ .ff).mp h).1
      exact ⟨hnb, fun huu ↦ hnuu ((hb_ev δ .uu).mpr ⟨hnb, huu⟩)⟩
    -- Lift any state `δ : State Γ` with ghost values `ξ := V(δ)`, `ξ' := L(δ)` to the ghost context
    have hstep : ∀ δ : State Γ, inv.eval I δ.toSpecEnv → Flat.val Kleene.tt ∈ bFn δ →
        Flat.bot ∉ bodyFn δ ∧
        ∀ δ' : State Γ, Flat.val δ' ∈ bodyFn δ →
          inv.eval I δ'.toSpecEnv ∧
          V.eval δ'.toSpecEnv ≤ V.eval δ.toSpecEnv - L.eval δ.toSpecEnv ∧
          L.eval δ'.toSpecEnv = L.eval δ.toSpecEnv := by
      intro δ hinv htt
      have hnb_b : Flat.bot ∉ bFn δ := (hb_safe δ hinv).1
      let δ_g : State (Γ ++ [(ξ, Ty.real)] ++ [(ξ', Ty.real)]) :=
        (δ.extend ξ (τ := Ty.real) (V.eval δ.toSpecEnv)).extend ξ' (τ := Ty.real)
          (L.eval δ.toSpecEnv)
      have hξ'_dom : ξ' ∉ (Γ ++ [(ξ, Ty.real)]).dom := by
        rw [Ctx.dom_def, List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton]
        exact not_or.mpr ⟨hξ', hξne.symm⟩
      have hext_g : ∃ Δ, Γ ++ [(ξ, Ty.real)] ++ [(ξ', Ty.real)] = Γ ++ Δ :=
        ⟨[(ξ, Ty.real), (ξ', Ty.real)], by simp [List.append_assoc]⟩
      have hrestrict_g : State.restrictEq hext_g δ_g = δ := by
        have hcast : ∀ {A B : Type} (h : A = B) (u : A), (h ▸ u : B) ≍ u :=
          fun h _ ↦ by subst h; rfl
        funext i
        dsimp only [State.restrictEq_apply, δ_g, State.extend_apply]
        have hi1 : i.val < (Γ ++ [(ξ, Ty.real)]).length := by simp
        rw [dite_eq_left hi1, dite_eq_left i.isLt]
        exact eq_of_heq ((hcast _ _).trans ((hcast _ _).trans (hcast _ _)))
      have hag_g : EnvAgreesWithState δ δ_g.toSpecEnv :=
        hrestrict_g ▸ envAgreesWithState_restrictEq hext_g (envAgreesWithState_toSpecEnv δ_g)
      have hsub_g : CtxSub Γ (Γ ++ [(ξ, Ty.real)] ++ [(ξ', Ty.real)]) :=
        fun hx ↦ Ctx.lookup_append_left (Ctx.lookup_append_left hx)
      have hagree_g : StatesAgreeOn hsub_g δ δ_g := fun hx ↦ by
        rw [← hrestrict_g, State.restrictEq_getVar hext_g δ_g hx]
      have hξ_lk : (Γ ++ [(ξ, Ty.real)] ++ [(ξ', Ty.real)]).lookup ξ = some Ty.real :=
        Ctx.lookup_append_left (Ctx.lookup_concat_self hξ)
      have hξ'_lk : (Γ ++ [(ξ, Ty.real)] ++ [(ξ', Ty.real)]).lookup ξ' = some Ty.real :=
        Ctx.lookup_concat_self hξ'_dom
      have hξ_val : δ_g.toSpecEnv.realVar (arrSlot ξ 0) = V.eval δ.toSpecEnv := by
        rw [(envAgreesWithState_toSpecEnv δ_g).2.2.1 hξ_lk]
        have hlk1 : (Γ ++ [(ξ, Ty.real)]).lookup ξ = some Ty.real := Ctx.lookup_concat_self hξ
        have hget1 : δ_g.getVar hξ_lk =
            (δ.extend ξ (τ := Ty.real) (V.eval δ.toSpecEnv)).getVar hlk1 :=
          State.getVar_extend_left (δ.extend ξ (τ := Ty.real) (V.eval δ.toSpecEnv)) hlk1
            (τ := Ty.real) (L.eval δ.toSpecEnv)
        rw [hget1]; exact State.getVar_extend_self δ hξ (τ := Ty.real) (V.eval δ.toSpecEnv)
      have hξ'_val : δ_g.toSpecEnv.realVar (arrSlot ξ' 0) = L.eval δ.toSpecEnv := by
        rw [(envAgreesWithState_toSpecEnv δ_g).2.2.1 hξ'_lk]
        exact State.getVar_extend_self _ hξ'_dom (τ := Ty.real) (L.eval δ.toSpecEnv)
      have hpre_g :
          (SpecFormula.and (transTerm hb .tt)
            (.and inv (.and (.realEq V (.var (arrSlot ξ 0)))
              (.realEq L (.var (arrSlot ξ' 0)))))).eval I δ_g.toSpecEnv := by
        simp only [SpecFormula.eval_and, SpecFormula.eval_realEq, SpecRealTerm.eval_var]
        refine ⟨(transTerm_eval_iff I hb .tt hag_g).mpr ⟨hnb_b, htt⟩,
          (SpecFormula.eval_congr_envAgrees I hinv_ctx hag_g
            (envAgreesWithState_toSpecEnv δ)).mpr hinv,
          ?_, ?_⟩
        · rw [SpecRealTerm.eval_congr_envAgrees hV_ctx hag_g (envAgreesWithState_toSpecEnv δ),
            hξ_val]
        · rw [SpecRealTerm.eval_congr_envAgrees hL_ctx hag_g (envAgreesWithState_toSpecEnv δ),
            hξ'_val]
      obtain ⟨hnb_g, hval_g⟩ := ih_body δ_g hpre_g
      have hrel := evalCmd_rel_of_ctxSub I hS hS_ghost hsub_g hagree_g
      refine ⟨?_, fun δ' hδ' ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        exact ⟨fun h ↦ hnb_g (hrel.1.mp h), fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      · rw [PlotkinFlat.val_mem_ext_iff] at hδ'
        obtain ⟨γ, hγ, hδeq⟩ := hδ'
        simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hδeq; subst hδeq
        obtain ⟨γ_g, hγ_g, hag_γ, hfr_γ⟩ := hrel.2.1 γ hγ
        have hpost_g := hval_g γ_g hγ_g
        simp only [SpecFormula.eval_and, SpecFormula.eval_realLe, SpecFormula.eval_realEq,
          SpecRealTerm.eval_sub, SpecRealTerm.eval_var] at hpost_g
        obtain ⟨hinv_g, hV_g, hL_g⟩ := hpost_g
        have hag_out : EnvAgreesWithState (State.restrictEq hS.exists_append γ) γ_g.toSpecEnv := by
          have hag_γg := envAgreesWithState_toSpecEnv γ_g
          refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx i ↦ ?_⟩
          · have hx1 := ctxLookup_of_exists_append hS.exists_append hx
            rw [State.restrictEq_getVar hS.exists_append γ hx hx1, ← hag_γ hx1]
            exact hag_γg.1 _
          · have hx1 := ctxLookup_of_exists_append hS.exists_append hx
            rw [State.restrictEq_getVar hS.exists_append γ hx hx1, ← hag_γ hx1]
            exact hag_γg.2.1 _
          · have hx1 := ctxLookup_of_exists_append hS.exists_append hx
            rw [State.restrictEq_getVar hS.exists_append γ hx hx1, ← hag_γ hx1]
            exact hag_γg.2.2.1 _
          · have hx1 := ctxLookup_of_exists_append hS.exists_append hx
            rw [State.restrictEq_getVar hS.exists_append γ hx hx1, ← hag_γ hx1]
            exact hag_γg.2.2.2 _ i
        have hξ_pres : γ_g.toSpecEnv.realVar (arrSlot ξ 0) = V.eval δ.toSpecEnv := by
          have hlk_out := ctxLookup_of_exists_append hS_ghost.exists_append hξ_lk
          rw [(envAgreesWithState_toSpecEnv γ_g).2.2.1 hlk_out, hfr_γ ξ .real hξ hξ_lk,
            ← (envAgreesWithState_toSpecEnv δ_g).2.2.1 hξ_lk, hξ_val]
        have hξ'_pres : γ_g.toSpecEnv.realVar (arrSlot ξ' 0) = L.eval δ.toSpecEnv := by
          have hlk_out := ctxLookup_of_exists_append hS_ghost.exists_append hξ'_lk
          rw [(envAgreesWithState_toSpecEnv γ_g).2.2.1 hlk_out, hfr_γ ξ' .real hξ' hξ'_lk,
            ← (envAgreesWithState_toSpecEnv δ_g).2.2.1 hξ'_lk, hξ'_val]
        refine ⟨(SpecFormula.eval_congr_envAgrees I hinv_ctx
            (envAgreesWithState_toSpecEnv _) hag_out).mpr hinv_g, ?_, ?_⟩
        · rw [SpecRealTerm.eval_congr_envAgrees hV_ctx (envAgreesWithState_toSpecEnv _) hag_out]
          rw [hξ_pres, hξ'_pres] at hV_g; exact hV_g
        · rw [SpecRealTerm.eval_congr_envAgrees hL_ctx (envAgreesWithState_toSpecEnv _) hag_out]
          rw [hξ'_pres] at hL_g; exact hL_g
    -- Inductive invariant on `loopB` and `loopC`
    let L₀ := L.eval σ.toSpecEnv
    let V₀ := V.eval σ.toSpecEnv
    have hBC : ∀ n : ℕ,
        (∀ δ ∈ loopB bFn bodyFn n σ,
          inv.eval I δ.toSpecEnv ∧ L.eval δ.toSpecEnv = L₀ ∧
          V.eval δ.toSpecEnv ≤ V₀ - (n : ℝ) * L₀) ∧
        (Flat.bot ∉ loopC bFn bodyFn n σ ∧
          ∀ γ : State Γ, Flat.val γ ∈ loopC bFn bodyFn n σ →
            inv.eval I γ.toSpecEnv ∧ (transTerm hb .ff).eval I γ.toSpecEnv) := by
      intro n; induction n with
      | zero =>
        refine ⟨fun δ hδ ↦ ?_, by simp [loopC], fun _ h ↦ by simp [loopC] at h⟩
        simp only [loopB, Set.mem_singleton_iff] at hδ; subst hδ
        exact ⟨hinv0, rfl, by simp [V₀]⟩
      | succ n ih =>
        obtain ⟨ihB, ihC_nb, ihC_val⟩ := ih
        refine ⟨fun δ' hδ' ↦ ?_, ?_, fun γ hγ ↦ ?_⟩
        · obtain ⟨δ, hδB, htt, hδ'mem⟩ := hδ'
          obtain ⟨hinvδ, hLδ, hVδ⟩ := ihB δ hδB
          obtain ⟨_, hpost⟩ := hstep δ hinvδ htt
          obtain ⟨hinv', hV', hL'⟩ := hpost δ' hδ'mem
          refine ⟨hinv', hL'.trans hLδ, ?_⟩
          push_cast; linarith
        · rintro (hprev | ⟨δ, hδB, l, hl, d, hd, hff | ⟨hne_ff, hnot_tt, _⟩⟩)
          · exact ihC_nb hprev
          · cases hff.2
          · obtain ⟨hinvδ, _, _⟩ := ihB δ hδB
            obtain ⟨hnb_b, hno_uu⟩ := hb_safe δ hinvδ
            cases l with
            | bot => exact hnb_b hl
            | val k =>
              cases k with
              | ff => exact absurd rfl hne_ff
              | uu => exact hno_uu hl
              | tt =>
                obtain ⟨hnb_S, _⟩ := hstep δ hinvδ hl
                cases d with
                | bot => exact hnb_S hd
                | val _ => exact absurd ⟨rfl, by simp⟩ hnot_tt
        · rcases hγ with hprev | ⟨δ, hδB, l, hl, d, hd, ⟨rfl, heq⟩ | ⟨_, _, hbad⟩⟩
          · exact ihC_val γ hprev
          · cases heq
            obtain ⟨hinvγ, _, _⟩ := ihB γ hδB
            exact ⟨hinvγ, (hb_ev γ .ff).mpr ⟨(hb_safe γ hinvγ).1, hl⟩⟩
          · cases hbad
    -- Termination bound: there exists `N` such that `loopB bFn bodyFn N σ = ∅`
    have hex_empty : ∃ N : ℕ, loopB bFn bodyFn N σ = ∅ := by
      by_cases htt0 : Flat.val Kleene.tt ∈ bFn σ
      · have hL0_pos : 0 < L₀ :=
          hL_pos σ ⟨hinv0, (hb_ev σ .tt).mpr ⟨(hb_safe σ hinv0).1, htt0⟩⟩
        obtain ⟨K, hK⟩ := exists_nat_gt (V₀ / L₀)
        refine ⟨K + 1, Set.eq_empty_iff_forall_notMem.mpr fun δ' hδ' ↦ ?_⟩
        obtain ⟨δ, hδB, httδ, _⟩ := hδ'
        obtain ⟨hinvδ, _, hVδ⟩ := (hBC K).1 δ hδB
        have hVle : V.eval δ.toSpecEnv ≤ 0 := by
          have h1 : V₀ < (K : ℝ) * L₀ := (div_lt_iff₀ hL0_pos).mp hK
          linarith
        have hff_eq := hV_term δ hinvδ hVle .tt
          ((hb_ev δ .tt).mpr ⟨(hb_safe δ hinvδ).1, httδ⟩)
        cases hff_eq
      · refine ⟨1, Set.eq_empty_iff_forall_notMem.mpr fun δ' hδ' ↦ ?_⟩
        obtain ⟨δ, hδ0, httδ, _⟩ := hδ'
        simp only [loopB, Set.mem_singleton_iff] at hδ0; subst hδ0
        exact htt0 httδ
    obtain ⟨N, hN⟩ := hex_empty
    rw [evalCmd_whileLoop I hb hS σ]
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_whileLfp_iff]; push Not
      refine ⟨N, ?_⟩
      change Flat.bot ∉ (PlotkinFlat.whileIter bFn bodyFn N σ).carrier
      rw [whileIter_eq_loopC_union_loopB, hN]
      simp [(hBC N).2.1]
    · rw [PlotkinFlat.val_mem_whileLfp_iff] at hγ
      obtain ⟨m, hm⟩ := hγ
      have hm' : Flat.val γ ∈ (PlotkinFlat.whileIter bFn bodyFn m σ).carrier := hm
      rw [whileIter_eq_loopC_union_loopB] at hm'
      rcases hm' with hc | ⟨hbad, _⟩
      · exact (hBC m).2.2 γ hc
      · cases hbad

theorem assignPreFormula_def {sig : ExtSig} {Γ : Ctx} (x : Var) {τ : Ty} {t : Term sig}
    (ht : HasType Γ t τ) (ψ : SpecFormula sig) :
    assignPreFormula x ht ψ =
      let b := max (ctxSpecBound Γ) ψ.allVarBound
      let w := (freshValTerm b τ).1
      .and (existsValBlock b τ (transTerm ht w))
        (forallValBlock b τ (.imp (transTerm ht w) (ψ.renameVal x τ b))) := rfl

end Soundness

end Papers.arxiv_1608_05787
