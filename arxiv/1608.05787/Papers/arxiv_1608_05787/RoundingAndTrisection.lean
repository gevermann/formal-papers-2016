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

public import Papers.arxiv_1608_05787.CommandAbbrevs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integer Rounding Algorithms (`Section 5.2.4`, Algorithms 5 & 6) and `choose` Helpers

Formalizes Section 5.2.4 of `arXiv:1608.05787v10` (`lmcs_final.tex` lines 1792–1894, 2125–2135):

- Reusable multi-valued `choose` evaluation lemmas (`evalTerm_choose2_eq_one`,
  `evalTerm_choose3_sub_one`) for binary and ternary `choose` guards in `ERC(F, G)`.
- **Equation (`eqn:Round`)**: `roundSpec x = {k : ℤ | x - 1 < k < x + 1}` and `roundSetSpec`.
- **Algorithm 5 (`Round`)**: `roundProg : IntProgram ExtSig.empty`, `roundProg_wellTyped`,
  `roundProg_realizes`.
- Scoped rounding command (`lmcs_final.tex` lines 2125–2135): `roundCmd`, `roundCmd_wellFormed`,
  `evalCmd_roundCmd_sound` (used in `BackwardCompleteness` for Theorem 5.3).
- **Algorithm 6 (`BinRound`)**: signed-digit binary-search rounding `binRoundProg`,
  `binRoundProg_wellTyped`, `binRoundProg_realizes`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Reusable `choose` Evaluation Lemmas -/

/-- Exact Plotkin evaluation of `choose(b₀, b₁) == 1` when `b₀, b₁` evaluate to pure Kleene values
`c₀, c₁` at least one of which is `.tt`. -/
theorem evalTerm_choose2_eq_one {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    {b₀ b₁ : Term sig} (hb₀ : HasType Γ b₀ .kleene) (hb₁ : HasType Γ b₁ .kleene)
    {h : HasType Γ (.binOp .intEq (.choose [b₀, b₁]) (.intLit 1)) .kleene}
    {σ : State Γ} {c₀ c₁ : Kleene}
    (e₀ : evalTerm I b₀ hb₀ σ = PlotkinFlat.pure c₀)
    (e₁ : evalTerm I b₁ hb₁ σ = PlotkinFlat.pure c₁)
    (htot : c₀ = .tt ∨ c₁ = .tt) :
    Flat.bot ∉ evalTerm I (.binOp .intEq (.choose [b₀, b₁]) (.intLit 1)) h σ ∧
      Flat.val .uu ∉ evalTerm I (.binOp .intEq (.choose [b₀, b₁]) (.intLit 1)) h σ ∧
      (Flat.val .tt ∈ evalTerm I (.binOp .intEq (.choose [b₀, b₁]) (.intLit 1)) h σ ↔
        c₁ = .tt) ∧
      (Flat.val .ff ∈ evalTerm I (.binOp .intEq (.choose [b₀, b₁]) (.intLit 1)) h σ ↔
        c₀ = .tt) := by
  have hbs : ∀ b ∈ ([b₀, b₁] : List (Term sig)), HasType Γ b .kleene := by
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> assumption
  have htuple : PlotkinFlat.tupleFin (fun i : Fin ([b₀, b₁] : List (Term sig)).length ↦
      evalTerm I ([b₀, b₁] : List (Term sig))[i]
        (hbs ([b₀, b₁] : List (Term sig))[i] (List.getElem_mem i.isLt)) σ) =
      PlotkinFlat.pure (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => c₀ | ⟨1, _⟩ => c₁) := by
    apply PlotkinFlat.ext_set; intro x
    cases x with
    | bot =>
      rw [PlotkinFlat.bot_mem_tupleFin_iff, PlotkinFlat.mem_pure_iff]
      simp only [reduceCtorEq, iff_false, not_exists]
      intro i
      fin_cases i
      · change Flat.bot ∉ evalTerm I b₀ hb₀ σ; rw [e₀]; simp [PlotkinFlat.mem_pure_iff]
      · change Flat.bot ∉ evalTerm I b₁ hb₁ σ; rw [e₁]; simp [PlotkinFlat.mem_pure_iff]
    | val f =>
      rw [PlotkinFlat.val_mem_tupleFin_iff, PlotkinFlat.mem_pure_iff, Flat.val.injEq]
      constructor
      · intro hf; funext i; fin_cases i
        · have h0 := hf ⟨0, by simp⟩
          change Flat.val (f ⟨0, by simp⟩) ∈ evalTerm I b₀ hb₀ σ at h0
          rw [e₀, PlotkinFlat.mem_pure_iff] at h0; exact Flat.val.inj h0
        · have h1 := hf ⟨1, by simp⟩
          change Flat.val (f ⟨1, by simp⟩) ∈ evalTerm I b₁ hb₁ σ at h1
          rw [e₁, PlotkinFlat.mem_pure_iff] at h1; exact Flat.val.inj h1
      · rintro rfl i; fin_cases i
        · change Flat.val c₀ ∈ evalTerm I b₀ hb₀ σ; rw [e₀]; exact PlotkinFlat.mem_pure_iff.mpr rfl
        · change Flat.val c₁ ∈ evalTerm I b₁ hb₁ σ; rw [e₁]; exact PlotkinFlat.mem_pure_iff.mpr rfl
  let g : Fin 2 → Kleene := fun i ↦ match i with | ⟨0, _⟩ => c₀ | ⟨1, _⟩ => c₁
  have hch : evalTerm I (.choose [b₀, b₁]) (.choose hbs) σ = PlotkinFlat.semchoose 2 g := by
    rw [evalTerm_choose I hbs σ, htuple, PlotkinFlat.ext_pure]; rfl
  have htot' : ∃ i : Fin 2, g i = .tt := by
    rcases htot with h0 | h1
    · exact ⟨⟨0, by decide⟩, h0⟩
    · exact ⟨⟨1, by decide⟩, h1⟩
  have hnb_ch : Flat.bot ∉ PlotkinFlat.semchoose 2 g := by
    rw [PlotkinFlat.bot_mem_semchoose_iff]; push Not; exact htot'
  have hval_ch : ∀ k : ℤ, Flat.val k ∈ PlotkinFlat.semchoose 2 g ↔
      (k = 0 ∧ c₀ = .tt) ∨ (k = 1 ∧ c₁ = .tt) := by
    intro k
    rw [PlotkinFlat.val_mem_semchoose_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact Or.inl ⟨rfl, hi⟩
      · exact Or.inr ⟨rfl, hi⟩
    · rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩)
      · exact ⟨⟨0, by decide⟩, h0, rfl⟩
      · exact ⟨⟨1, by decide⟩, h1, rfl⟩
  rw [evalTerm_binOp I .intEq (.choose hbs) (.intLit 1) σ, hch, evalTerm_intLit I 1 σ]
  have hbot : Flat.bot ∉ PlotkinFlat.extPair
      (fun a b ↦ PlotkinFlat.embed (fun p ↦ evalBinOpVal .intEq .int .kleene .intEq p.1 p.2) (a, b))
      (PlotkinFlat.semchoose 2 g) (PlotkinFlat.pure (1 : ℤ)) := by
    rw [PlotkinFlat.bot_mem_extPair_iff]; push Not
    refine ⟨hnb_ch, by simp [PlotkinFlat.mem_pure_iff], fun a b _ _ ↦ ?_⟩
    simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_intEq]
  have hval_eq : ∀ res : Kleene,
      Flat.val res ∈ PlotkinFlat.extPair
        (fun a b ↦ PlotkinFlat.embed (fun p ↦ evalBinOpVal .intEq .int .kleene .intEq p.1 p.2)
          (a, b))
        (PlotkinFlat.semchoose 2 g) (PlotkinFlat.pure (1 : ℤ)) ↔
        (res = .ff ∧ c₀ = .tt) ∨ (res = .tt ∧ c₁ = .tt) := by
    intro res
    rw [PlotkinFlat.val_mem_extPair_iff]
    constructor
    · rintro ⟨a, b, ha, hb, hres⟩
      have hb1 : b = 1 := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hb)
      subst hb1
      simp only [PlotkinFlat.mem_embed_iff, evalBinOpVal_intEq] at hres
      have hres' := Flat.val.inj hres
      rcases (hval_ch a).mp ha with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · exact Or.inl ⟨by simpa [intEqK_def] using hres', h0⟩
      · exact Or.inr ⟨by simpa [intEqK_def] using hres', h1⟩
    · rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩)
      · refine ⟨0, 1, (hval_ch 0).mpr (Or.inl ⟨rfl, h0⟩), PlotkinFlat.mem_pure_iff.mpr rfl, ?_⟩
        simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_intEq, intEqK_def]
      · refine ⟨1, 1, (hval_ch 1).mpr (Or.inr ⟨rfl, h1⟩), PlotkinFlat.mem_pure_iff.mpr rfl, ?_⟩
        simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_intEq, intEqK_def]
  refine ⟨hbot, ?_, ?_, ?_⟩
  · rw [hval_eq]; simp
  · rw [hval_eq]; simp
  · rw [hval_eq]; simp

/-- Exact Plotkin evaluation of `choose(b₀, b₁, b₂) - 1` when `b₀, b₁, b₂` evaluate to pure
Kleene values `c₀, c₁, c₂` at least one of which is `.tt`. -/
theorem evalTerm_choose3_sub_one {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    {b₀ b₁ b₂ : Term sig} (hb₀ : HasType Γ b₀ .kleene) (hb₁ : HasType Γ b₁ .kleene)
    (hb₂ : HasType Γ b₂ .kleene)
    {h : HasType Γ ((Term.choose [b₀, b₁, b₂]).sub (.intLit 1)) .int}
    {σ : State Γ} {c₀ c₁ c₂ : Kleene}
    (e₀ : evalTerm I b₀ hb₀ σ = PlotkinFlat.pure c₀)
    (e₁ : evalTerm I b₁ hb₁ σ = PlotkinFlat.pure c₁)
    (e₂ : evalTerm I b₂ hb₂ σ = PlotkinFlat.pure c₂)
    (htot : c₀ = .tt ∨ c₁ = .tt ∨ c₂ = .tt) :
    Flat.bot ∉ evalTerm I ((Term.choose [b₀, b₁, b₂]).sub (.intLit 1)) h σ ∧
      ∀ k : ℤ, Flat.val k ∈ evalTerm I ((Term.choose [b₀, b₁, b₂]).sub (.intLit 1)) h σ ↔
        (k = -1 ∧ c₀ = .tt) ∨ (k = 0 ∧ c₁ = .tt) ∨ (k = 1 ∧ c₂ = .tt) := by
  have hbs : ∀ b ∈ ([b₀, b₁, b₂] : List (Term sig)), HasType Γ b .kleene := by
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  let g : Fin 3 → Kleene := fun i ↦ match i with
    | ⟨0, _⟩ => c₀ | ⟨1, _⟩ => c₁ | ⟨2, _⟩ => c₂
  have htuple : PlotkinFlat.tupleFin (fun i : Fin ([b₀, b₁, b₂] : List (Term sig)).length ↦
      evalTerm I ([b₀, b₁, b₂] : List (Term sig))[i]
        (hbs ([b₀, b₁, b₂] : List (Term sig))[i] (List.getElem_mem i.isLt)) σ) =
      PlotkinFlat.pure g := by
    apply PlotkinFlat.ext_set; intro x
    cases x with
    | bot =>
      rw [PlotkinFlat.bot_mem_tupleFin_iff, PlotkinFlat.mem_pure_iff]
      simp only [reduceCtorEq, iff_false, not_exists]
      intro i; fin_cases i
      · change Flat.bot ∉ evalTerm I b₀ hb₀ σ; rw [e₀]; simp [PlotkinFlat.mem_pure_iff]
      · change Flat.bot ∉ evalTerm I b₁ hb₁ σ; rw [e₁]; simp [PlotkinFlat.mem_pure_iff]
      · change Flat.bot ∉ evalTerm I b₂ hb₂ σ; rw [e₂]; simp [PlotkinFlat.mem_pure_iff]
    | val f =>
      rw [PlotkinFlat.val_mem_tupleFin_iff, PlotkinFlat.mem_pure_iff, Flat.val.injEq]
      constructor
      · intro hf; funext i; fin_cases i
        · have h0 := hf ⟨0, by simp⟩
          change Flat.val (f ⟨0, by simp⟩) ∈ evalTerm I b₀ hb₀ σ at h0
          rw [e₀, PlotkinFlat.mem_pure_iff] at h0; exact Flat.val.inj h0
        · have h1 := hf ⟨1, by simp⟩
          change Flat.val (f ⟨1, by simp⟩) ∈ evalTerm I b₁ hb₁ σ at h1
          rw [e₁, PlotkinFlat.mem_pure_iff] at h1; exact Flat.val.inj h1
        · have h2 := hf ⟨2, by simp⟩
          change Flat.val (f ⟨2, by simp⟩) ∈ evalTerm I b₂ hb₂ σ at h2
          rw [e₂, PlotkinFlat.mem_pure_iff] at h2; exact Flat.val.inj h2
      · rintro rfl i; fin_cases i
        · change Flat.val c₀ ∈ evalTerm I b₀ hb₀ σ; rw [e₀]; exact PlotkinFlat.mem_pure_iff.mpr rfl
        · change Flat.val c₁ ∈ evalTerm I b₁ hb₁ σ; rw [e₁]; exact PlotkinFlat.mem_pure_iff.mpr rfl
        · change Flat.val c₂ ∈ evalTerm I b₂ hb₂ σ; rw [e₂]; exact PlotkinFlat.mem_pure_iff.mpr rfl
  have hch : evalTerm I (.choose [b₀, b₁, b₂]) (.choose hbs) σ = PlotkinFlat.semchoose 3 g := by
    rw [evalTerm_choose I hbs σ, htuple, PlotkinFlat.ext_pure]; rfl
  have hnb_ch : Flat.bot ∉ PlotkinFlat.semchoose 3 g := by
    rw [PlotkinFlat.bot_mem_semchoose_iff]; push Not
    rcases htot with h0 | h1 | h2
    · exact ⟨⟨0, by decide⟩, h0⟩
    · exact ⟨⟨1, by decide⟩, h1⟩
    · exact ⟨⟨2, by decide⟩, h2⟩
  have hval_ch : ∀ k : ℤ, Flat.val k ∈ PlotkinFlat.semchoose 3 g ↔
      (k = 0 ∧ c₀ = .tt) ∨ (k = 1 ∧ c₁ = .tt) ∨ (k = 2 ∧ c₂ = .tt) := by
    intro k; rw [PlotkinFlat.val_mem_semchoose_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · exact Or.inl ⟨rfl, hi⟩
      · exact Or.inr (Or.inl ⟨rfl, hi⟩)
      · exact Or.inr (Or.inr ⟨rfl, hi⟩)
    · rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩)
      · exact ⟨⟨0, by decide⟩, h0, rfl⟩
      · exact ⟨⟨1, by decide⟩, h1, rfl⟩
      · exact ⟨⟨2, by decide⟩, h2, rfl⟩
  have hneg1 : evalTerm I (.unOp .neg (.intLit 1)) (.unOp .negInt (.intLit 1)) σ =
      PlotkinFlat.pure (-1 : ℤ) :=
    evalTerm_neg_int I (.intLit 1) (evalTerm_intLit I 1 σ)
  change Flat.bot ∉ evalTerm I (.binOp .add (.choose [b₀, b₁, b₂]) (.unOp .neg (.intLit 1))) _ σ ∧
    ∀ k, Flat.val k ∈ evalTerm I (.binOp .add (.choose [b₀, b₁, b₂]) (.unOp .neg (.intLit 1))) _ σ ↔
      _
  rw [evalTerm_binOp I .addInt (.choose hbs) (.unOp .negInt (.intLit 1)) σ, hch, hneg1]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [PlotkinFlat.bot_mem_extPair_iff]; push Not
    refine ⟨hnb_ch, by simp [PlotkinFlat.mem_pure_iff], fun a b _ _ ↦ ?_⟩
    simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_add_int]
  · rw [PlotkinFlat.val_mem_extPair_iff]
    constructor
    · rintro ⟨a, b, ha, hb, hk⟩
      have hb1 : b = -1 := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hb)
      subst hb1
      simp only [PlotkinFlat.mem_embed_iff, evalBinOpVal_add_int] at hk
      have hk' : k = a + (-1 : ℤ) := Flat.val.inj hk
      rcases (hval_ch a).mp ha with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · exact Or.inl ⟨by omega, h0⟩
      · exact Or.inr (Or.inl ⟨by omega, h1⟩)
      · exact Or.inr (Or.inr ⟨by omega, h2⟩)
    · rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩)
      · exact ⟨0, -1, (hval_ch 0).mpr (Or.inl ⟨rfl, h0⟩), PlotkinFlat.mem_pure_iff.mpr rfl,
          by simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_add_int]⟩
      · exact ⟨1, -1, (hval_ch 1).mpr (Or.inr (Or.inl ⟨rfl, h1⟩)),
          PlotkinFlat.mem_pure_iff.mpr rfl,
          by simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_add_int]⟩
      · exact ⟨2, -1, (hval_ch 2).mpr (Or.inr (Or.inr ⟨rfl, h2⟩)),
          PlotkinFlat.mem_pure_iff.mpr rfl,
          by simp [PlotkinFlat.mem_embed_iff, evalBinOpVal_add_int]⟩

/-- Helper: `evalTerm` for Kleene conjunction `b₁ ∧ b₂` on pure values. -/
theorem evalTerm_kland {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .kleene) (h2 : HasType Γ t₂ .kleene) {σ : State Γ} {a b : Kleene}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .kland t₁ t₂) (.binOp .kland h1 h2) σ = PlotkinFlat.pure (a.kland b) := by
  rw [evalTerm_binOp I .kland h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

/-! ### 2. Equation (`eqn:Round`), Algorithm 5 (`Round`), and Scoped `roundCmd` -/

/-- Multi-valued rounding specification (`eqn:Round`, `lmcs_final.tex` line 1800):
`Round(x) = {k ∈ ℤ | x - 1 < k < x + 1}`. -/
def roundSpec (x : ℝ) : Set ℤ :=
  {k : ℤ | x - 1 < (k : ℝ) ∧ (k : ℝ) < x + 1}

/-- Lifted `Set (Flat ℤ)` specification of `Round : ℝ ⇉ ℤ`. -/
def roundSetSpec (args : TupleVal [.real]) : Set (Flat ℤ) :=
  {a | ∃ k : ℤ, k ∈ roundSpec args.1 ∧ a = .val k}

/-- Real constant `1 = 2^0` as a term. -/
def termOne {sig : ExtSig} : Term sig := .unOp .prec (.intLit 0)

/-- Real constant `1/2 = 2^(-1)` as a term. -/
def termHalf {sig : ExtSig} : Term sig := .unOp .prec (.intLit (-1))

/-- Real constant `2 = 2^1` as a term. -/
def termTwo {sig : ExtSig} : Term sig := .unOp .prec (.intLit 1)

theorem hasType_termOne {sig : ExtSig} (Γ : Ctx) : HasType Γ (termOne (sig := sig)) .real :=
  .unOp .prec (.intLit 0)

theorem hasType_termHalf {sig : ExtSig} (Γ : Ctx) : HasType Γ (termHalf (sig := sig)) .real :=
  .unOp .prec (.intLit (-1))

theorem hasType_termTwo {sig : ExtSig} (Γ : Ctx) : HasType Γ (termTwo (sig := sig)) .real :=
  .unOp .prec (.intLit 1)

theorem evalTerm_termOne {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (σ : State Γ) :
    evalTerm I termOne (hasType_termOne Γ) σ = PlotkinFlat.pure (1 : ℝ) := by
  dsimp only [termOne]; rw [evalTerm_prec I (.intLit 0) (evalTerm_intLit I 0 σ)]; simp [iota_def]

theorem evalTerm_termHalf {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (σ : State Γ) :
    evalTerm I termHalf (hasType_termHalf Γ) σ = PlotkinFlat.pure ((1 / 2 : ℝ)) := by
  dsimp only [termHalf]; rw [evalTerm_prec I (.intLit (-1)) (evalTerm_intLit I (-1) σ)]
  simp [iota_def]

theorem evalTerm_termTwo {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (σ : State Γ) :
    evalTerm I termTwo (hasType_termTwo Γ) σ = PlotkinFlat.pure (2 : ℝ) := by
  dsimp only [termTwo]; rw [evalTerm_prec I (.intLit 1) (evalTerm_intLit I 1 σ)]; simp [iota_def]

/-- Core two-loop body of Algorithm 5 (`Round`) operating on `(xr : ℝ, k : ℤ)`. -/
def roundLoops {sig : ExtSig} (xr k : Var) : Cmd sig :=
  .seq
    (.whileLoop
      (.binOp .intEq (.choose [.binOp .realLt (.var xr) termOne,
        .binOp .realLt termHalf (.var xr)]) (.intLit 1))
      (.seq (.assign k (.binOp .add (.var k) (.intLit 1)))
        (.assign xr ((Term.var xr).sub termOne))))
    (.whileLoop
      (.binOp .intEq (.choose [.binOp .realLt (.unOp .neg termOne) (.var xr),
        .binOp .realLt (.var xr) (.unOp .neg termHalf)]) (.intLit 1))
      (.seq (.assign k ((Term.var k).sub (.intLit 1)))
        (.assign xr (.binOp .add (.var xr) termOne))))

theorem roundLoops_wellFormed {sig : ExtSig} {Γ : Ctx} {xr k : Var}
    (hxr : Γ.lookup xr = some .real) (hk : Γ.lookup k = some .int) :
    CmdWellFormed Γ (roundLoops (sig := sig) xr k) Γ := by
  refine .seq (.whileLoop (Γ' := Γ) ?_ ?_) (.whileLoop (Γ' := Γ) ?_ ?_)
  · refine .binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .binOp .realLt (.var hxr) (hasType_termOne Γ)
    · exact .binOp .realLt (hasType_termHalf Γ) (.var hxr)
  · exact .seq (.assign (.binOp .addInt (.var hk) (.intLit 1)) hk)
      (.assign (HasType.sub_real (.var hxr) (hasType_termOne Γ)) hxr)
  · refine .binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .binOp .realLt (.unOp .negReal (hasType_termOne Γ)) (.var hxr)
    · exact .binOp .realLt (.var hxr) (.unOp .negReal (hasType_termHalf Γ))
  · exact .seq (.assign (HasType.sub_int (.var hk) (.intLit 1)) hk)
      (.assign (.binOp .addReal (.var hxr) (hasType_termOne Γ)) hxr)

/-- Soundness and termination of `roundLoops`: from any state `σ` with `σ(k) = 0`, it never
diverges and every output state sets `k` to an integer `m ∈ roundSpec (σ(xr))` and `xr` to
`σ(xr) - m` (leaving all other variables unchanged). -/
theorem evalCmd_roundLoops_sound {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {xr k : Var}
    (hxr : Γ.lookup xr = some .real) (hk : Γ.lookup k = some .int) (hne : xr ≠ k)
    (σ : State Γ) (hk0 : σ.getVar hk = 0) :
    Flat.bot ∉ evalCmd I (roundLoops (sig := sig) xr k) (roundLoops_wellFormed hxr hk) σ ∧
      ∀ δ, Flat.val δ ∈ evalCmd I (roundLoops (sig := sig) xr k) (roundLoops_wellFormed hxr hk) σ →
        ∃ m : ℤ, m ∈ roundSpec (σ.getVar hxr) ∧
          δ = (σ.setVar hk m).setVar hxr (σ.getVar hxr - (m : ℝ)) := by
  set x₀ : ℝ := σ.getVar hxr
  -- Loop 1
  let b1 : Term sig := .binOp .intEq (.choose [.binOp .realLt (.var xr) termOne,
    .binOp .realLt termHalf (.var xr)]) (.intLit 1)
  let s1 : Cmd sig := .seq (.assign k (.binOp .add (.var k) (.intLit 1)))
    (.assign xr ((Term.var xr).sub termOne))
  have hb1 : HasType Γ b1 .kleene := by
    refine .binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .binOp .realLt (.var hxr) (hasType_termOne Γ)
    · exact .binOp .realLt (hasType_termHalf Γ) (.var hxr)
  have hs1 : CmdWellFormed Γ s1 Γ :=
    .seq (.assign (.binOp .addInt (.var hk) (.intLit 1)) hk)
      (.assign (HasType.sub_real (.var hxr) (hasType_termOne Γ)) hxr)
  let Inv1 : State Γ → Prop := fun δ ↦
    ∃ m : ℤ, δ = (σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))
  let μ1 : State Γ → ℕ := fun δ ↦ Int.toNat (⌈(δ.getVar hxr : ℝ)⌉ + 1)
  have h1_guard : ∀ δ, Inv1 δ →
      Flat.bot ∉ evalTerm I b1 hb1 δ ∧ Flat.val .uu ∉ evalTerm I b1 hb1 δ := by
    intro δ _
    have e0 := evalTerm_realLt I (.var hxr) (hasType_termOne Γ)
      (evalTerm_var I hxr δ) (evalTerm_termOne I δ)
    have e1 := evalTerm_realLt I (hasType_termHalf Γ) (.var hxr)
      (evalTerm_termHalf I δ) (evalTerm_var I hxr δ)
    have htot : ercLt (δ.getVar hxr) 1 = .tt ∨ ercLt (1 / 2) (δ.getVar hxr) = .tt := by
      by_cases hlt : (δ.getVar hxr : ℝ) < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := evalTerm_choose2_eq_one I (.binOp .realLt (.var hxr) (hasType_termOne Γ))
      (.binOp .realLt (hasType_termHalf Γ) (.var hxr)) (h := hb1) e0 e1 htot
    exact ⟨hc.1, hc.2.1⟩
  have h1_step : ∀ δ, Inv1 δ → Flat.val .tt ∈ evalTerm I b1 hb1 δ →
      Flat.bot ∉ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs1.exists_append γ))
        (evalCmd I s1 hs1 δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs1.exists_append γ)) (evalCmd I s1 hs1 δ) →
        Inv1 δ' ∧ μ1 δ' < μ1 δ := by
    intro δ hinv htt
    rcases hinv with ⟨m, rfl⟩
    have hgx : ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))).getVar hxr = x₀ - (m : ℝ) :=
      State.getVar_setVar_self _ hxr _
    have hgk : ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))).getVar hk = m := by
      rw [State.getVar_setVar_ne _ hxr hk hne, State.getVar_setVar_self]
    have e0 := evalTerm_realLt I (.var hxr) (hasType_termOne Γ)
      (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ)))) (evalTerm_termOne I _)
    have e1 := evalTerm_realLt I (hasType_termHalf Γ) (.var hxr)
      (evalTerm_termHalf I _) (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))))
    have htot : ercLt (x₀ - (m : ℝ)) 1 = .tt ∨ ercLt (1 / 2) (x₀ - (m : ℝ)) = .tt := by
      by_cases hlt : x₀ - (m : ℝ) < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    rw [hgx] at e0 e1
    have hhalf : (1 / 2 : ℝ) < x₀ - (m : ℝ) :=
      (ercLt_eq_tt_iff _ _).mp
        ((evalTerm_choose2_eq_one I (.binOp .realLt (.var hxr) (hasType_termOne Γ))
          (.binOp .realLt (hasType_termHalf Γ) (.var hxr)) (h := hb1) e0 e1 htot).2.2.1.mp htt)
    have hbody : evalCmd I s1 hs1 ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))) =
        PlotkinFlat.pure ((σ.setVar hk (m + 1)).setVar hxr (x₀ - ((m + 1 : ℤ) : ℝ))) := by
      rw [evalCmd_seq_pure I (evalCmd_assign_pure I hk
            (evalTerm_add_int I (.var hk) (.intLit 1) (evalTerm_var I hk _)
              (evalTerm_intLit I 1 _))),
        evalCmd_assign_pure I hxr
          (evalTerm_sub_real I (.var hxr) (hasType_termOne Γ) (evalTerm_var I hxr _)
            (evalTerm_termOne I _)),
        hgk, State.getVar_setVar_ne _ hk hxr hne.symm, hgx,
        State.setVar_setVar_comm _ hxr hk hne, State.setVar_setVar_self, State.setVar_setVar_self]
      congr 2; push_cast; ring
    rw [hbody, PlotkinFlat.ext_pure, State.restrictEq_refl]
    refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
    have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ')
    subst hδeq
    refine ⟨⟨m + 1, rfl⟩, ?_⟩
    dsimp only [μ1]
    rw [State.getVar_setVar_self, hgx]
    have hsub : x₀ - ((m + 1 : ℤ) : ℝ) = (x₀ - (m : ℝ)) - 1 := by push_cast; ring
    rw [hsub, Int.ceil_sub_one]
    have hceil_pos : (1 : ℤ) ≤ ⌈x₀ - (m : ℝ)⌉ := by
      exact Int.one_le_ceil_iff.mpr (by linarith)
    omega
  have h1_zero : ∀ δ, Inv1 δ → μ1 δ = 0 → Flat.val .tt ∉ evalTerm I b1 hb1 δ := by
    intro δ _ hμ htt
    have e0 := evalTerm_realLt I (.var hxr) (hasType_termOne Γ)
      (evalTerm_var I hxr δ) (evalTerm_termOne I δ)
    have e1 := evalTerm_realLt I (hasType_termHalf Γ) (.var hxr)
      (evalTerm_termHalf I δ) (evalTerm_var I hxr δ)
    have htot : ercLt (δ.getVar hxr) 1 = .tt ∨ ercLt (1 / 2) (δ.getVar hxr) = .tt := by
      by_cases hlt : (δ.getVar hxr : ℝ) < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one I (.binOp .realLt (.var hxr) (hasType_termOne Γ))
      (.binOp .realLt (hasType_termHalf Γ) (.var hxr)) (h := hb1) e0 e1 htot).2.2.1.mp htt
    have hhalf : (1 / 2 : ℝ) < (δ.getVar hxr : ℝ) := (ercLt_eq_tt_iff _ _).mp hc
    have hceil_pos : (1 : ℤ) ≤ ⌈(δ.getVar hxr : ℝ)⌉ := Int.one_le_ceil_iff.mpr (by linarith)
    dsimp only [μ1] at hμ
    omega
  have hinv0 : Inv1 σ := ⟨0, by
    have h1 : σ.setVar hk 0 = σ := by rw [← hk0, State.setVar_eq_self]
    have h2 : (x₀ - ((0 : ℤ) : ℝ)) = σ.getVar hxr := by simp [x₀]
    rw [h1, h2, State.setVar_eq_self]⟩
  have hloop1 := whileLfp_terminating_invariant (evalTerm I b1 hb1)
    (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs1.exists_append γ))
      (evalCmd I s1 hs1 δ)) Inv1 μ1 h1_guard h1_step h1_zero σ hinv0
  -- Loop 2
  let b2 : Term sig := .binOp .intEq (.choose [.binOp .realLt (.unOp .neg termOne) (.var xr),
    .binOp .realLt (.var xr) (.unOp .neg termHalf)]) (.intLit 1)
  let s2 : Cmd sig := .seq (.assign k ((Term.var k).sub (.intLit 1)))
    (.assign xr (.binOp .add (.var xr) termOne))
  have hb2 : HasType Γ b2 .kleene := by
    refine .binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .binOp .realLt (.unOp .negReal (hasType_termOne Γ)) (.var hxr)
    · exact .binOp .realLt (.var hxr) (.unOp .negReal (hasType_termHalf Γ))
  have hs2 : CmdWellFormed Γ s2 Γ :=
    .seq (.assign (HasType.sub_int (.var hk) (.intLit 1)) hk)
      (.assign (.binOp .addReal (.var hxr) (hasType_termOne Γ)) hxr)
  let Inv2 : State Γ → Prop := fun δ ↦
    ∃ m : ℤ, δ = (σ.setVar hk m).setVar hxr (x₀ - (m : ℝ)) ∧ x₀ - (m : ℝ) < 1
  let μ2 : State Γ → ℕ := fun δ ↦ Int.toNat (⌈-(δ.getVar hxr : ℝ)⌉ + 1)
  have h2_guard : ∀ δ, Inv2 δ →
      Flat.bot ∉ evalTerm I b2 hb2 δ ∧ Flat.val .uu ∉ evalTerm I b2 hb2 δ := by
    intro δ _
    have e0 := evalTerm_realLt I (.unOp .negReal (hasType_termOne Γ)) (.var hxr)
      (evalTerm_neg_real I (hasType_termOne Γ) (evalTerm_termOne I δ)) (evalTerm_var I hxr δ)
    have e1 := evalTerm_realLt I (.var hxr) (.unOp .negReal (hasType_termHalf Γ))
      (evalTerm_var I hxr δ) (evalTerm_neg_real I (hasType_termHalf Γ) (evalTerm_termHalf I δ))
    have htot : ercLt (-1) (δ.getVar hxr) = .tt ∨ ercLt (δ.getVar hxr) (-(1 / 2)) = .tt := by
      by_cases hlt : (-1 : ℝ) < (δ.getVar hxr : ℝ)
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := evalTerm_choose2_eq_one I
      (.binOp .realLt (.unOp .negReal (hasType_termOne Γ)) (.var hxr))
      (.binOp .realLt (.var hxr) (.unOp .negReal (hasType_termHalf Γ))) (h := hb2) e0 e1 htot
    exact ⟨hc.1, hc.2.1⟩
  have h2_step : ∀ δ, Inv2 δ → Flat.val .tt ∈ evalTerm I b2 hb2 δ →
      Flat.bot ∉ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
        (evalCmd I s2 hs2 δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ)) (evalCmd I s2 hs2 δ) →
        Inv2 δ' ∧ μ2 δ' < μ2 δ := by
    intro δ hinv htt
    rcases hinv with ⟨m, rfl, hlt1⟩
    have hgx : ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))).getVar hxr = x₀ - (m : ℝ) :=
      State.getVar_setVar_self _ hxr _
    have hgk : ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))).getVar hk = m := by
      rw [State.getVar_setVar_ne _ hxr hk hne, State.getVar_setVar_self]
    have e0 := evalTerm_realLt I (.unOp .negReal (hasType_termOne Γ)) (.var hxr)
      (evalTerm_neg_real I (hasType_termOne Γ) (evalTerm_termOne I _))
      (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))))
    have e1 := evalTerm_realLt I (.var hxr) (.unOp .negReal (hasType_termHalf Γ))
      (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))))
      (evalTerm_neg_real I (hasType_termHalf Γ) (evalTerm_termHalf I _))
    rw [hgx] at e0 e1
    have htot : ercLt (-1) (x₀ - (m : ℝ)) = .tt ∨ ercLt (x₀ - (m : ℝ)) (-(1 / 2)) = .tt := by
      by_cases hlt : (-1 : ℝ) < x₀ - (m : ℝ)
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hnhalf : x₀ - (m : ℝ) < -(1 / 2 : ℝ) :=
      (ercLt_eq_tt_iff _ _).mp
        ((evalTerm_choose2_eq_one I
          (.binOp .realLt (.unOp .negReal (hasType_termOne Γ)) (.var hxr))
          (.binOp .realLt (.var hxr) (.unOp .negReal (hasType_termHalf Γ)))
          (h := hb2) e0 e1 htot).2.2.1.mp htt)
    have hbody : evalCmd I s2 hs2 ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))) =
        PlotkinFlat.pure ((σ.setVar hk (m - 1)).setVar hxr (x₀ - ((m - 1 : ℤ) : ℝ))) := by
      rw [evalCmd_seq_pure I (evalCmd_assign_pure I hk
            (evalTerm_sub_int I (.var hk) (.intLit 1) (evalTerm_var I hk _)
              (evalTerm_intLit I 1 _))),
        evalCmd_assign_pure I hxr
          (evalTerm_add_real I (.var hxr) (hasType_termOne Γ) (evalTerm_var I hxr _)
            (evalTerm_termOne I _)),
        hgk, State.getVar_setVar_ne _ hk hxr hne.symm, hgx,
        State.setVar_setVar_comm _ hxr hk hne, State.setVar_setVar_self, State.setVar_setVar_self]
      congr 2; push_cast; ring
    rw [hbody, PlotkinFlat.ext_pure, State.restrictEq_refl]
    refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
    have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ')
    subst hδeq
    have hlt1' : x₀ - ((m - 1 : ℤ) : ℝ) < 1 := by push_cast; linarith
    refine ⟨⟨m - 1, rfl, hlt1'⟩, ?_⟩
    dsimp only [μ2]
    rw [State.getVar_setVar_self, hgx]
    have hsub : -(x₀ - ((m - 1 : ℤ) : ℝ)) = -(x₀ - (m : ℝ)) - 1 := by push_cast; ring
    rw [hsub, Int.ceil_sub_one]
    have hceil_pos : (1 : ℤ) ≤ ⌈-(x₀ - (m : ℝ))⌉ := Int.one_le_ceil_iff.mpr (by linarith)
    omega
  have h2_zero : ∀ δ, Inv2 δ → μ2 δ = 0 → Flat.val .tt ∉ evalTerm I b2 hb2 δ := by
    intro δ _ hμ htt
    have e0 := evalTerm_realLt I (.unOp .negReal (hasType_termOne Γ)) (.var hxr)
      (evalTerm_neg_real I (hasType_termOne Γ) (evalTerm_termOne I δ)) (evalTerm_var I hxr δ)
    have e1 := evalTerm_realLt I (.var hxr) (.unOp .negReal (hasType_termHalf Γ))
      (evalTerm_var I hxr δ) (evalTerm_neg_real I (hasType_termHalf Γ) (evalTerm_termHalf I δ))
    have htot : ercLt (-1) (δ.getVar hxr) = .tt ∨ ercLt (δ.getVar hxr) (-(1 / 2)) = .tt := by
      by_cases hlt : (-1 : ℝ) < (δ.getVar hxr : ℝ)
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one I
      (.binOp .realLt (.unOp .negReal (hasType_termOne Γ)) (.var hxr))
      (.binOp .realLt (.var hxr) (.unOp .negReal (hasType_termHalf Γ)))
      (h := hb2) e0 e1 htot).2.2.1.mp htt
    have hnhalf : (δ.getVar hxr : ℝ) < -(1 / 2 : ℝ) := (ercLt_eq_tt_iff _ _).mp hc
    have hceil_pos : (1 : ℤ) ≤ ⌈-(δ.getVar hxr : ℝ)⌉ := Int.one_le_ceil_iff.mpr (by linarith)
    dsimp only [μ2] at hμ
    omega
  -- Combine Loop 1 and Loop 2
  have hmid : ∀ δ, Flat.val δ ∈ evalCmd I (.whileLoop b1 s1) (.whileLoop hb1 hs1) σ → Inv2 δ := by
    intro δ hδ
    rw [evalCmd_whileLoop I hb1 hs1 σ] at hδ
    obtain ⟨⟨m, rfl⟩, hff⟩ := hloop1.2 δ hδ
    have hgx : ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))).getVar hxr = x₀ - (m : ℝ) :=
      State.getVar_setVar_self _ hxr _
    have e0 := evalTerm_realLt I (.var hxr) (hasType_termOne Γ)
      (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ)))) (evalTerm_termOne I _)
    have e1 := evalTerm_realLt I (hasType_termHalf Γ) (.var hxr)
      (evalTerm_termHalf I _) (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))))
    rw [hgx] at e0 e1
    have htot : ercLt (x₀ - (m : ℝ)) 1 = .tt ∨ ercLt (1 / 2) (x₀ - (m : ℝ)) = .tt := by
      by_cases hlt : x₀ - (m : ℝ) < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one I (.binOp .realLt (.var hxr) (hasType_termOne Γ))
      (.binOp .realLt (hasType_termHalf Γ) (.var hxr)) (h := hb1) e0 e1 htot).2.2.2.mp hff
    have hlt1 : x₀ - (m : ℝ) < 1 := (ercLt_eq_tt_iff _ _).mp hc
    exact ⟨m, rfl, hlt1⟩
  have hwf1 : CmdWellFormed Γ (.whileLoop b1 s1) Γ := .whileLoop hb1 hs1
  have hwf2 : CmdWellFormed Γ (.whileLoop b2 s2) Γ := .whileLoop hb2 hs2
  change Flat.bot ∉ evalCmd I (.seq (.whileLoop b1 s1) (.whileLoop b2 s2)) _ σ ∧
    ∀ δ, Flat.val δ ∈ evalCmd I (.seq (.whileLoop b1 s1) (.whileLoop b2 s2)) _ σ → _
  rw [evalCmd_seq I hwf1 hwf2 σ]
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
    refine ⟨by rw [evalCmd_whileLoop I hb1 hs1 σ]; exact hloop1.1, fun δ₁ hδ₁ ↦ ?_⟩
    rw [evalCmd_whileLoop I hb2 hs2 δ₁]
    exact (whileLfp_terminating_invariant (evalTerm I b2 hb2)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
        (evalCmd I s2 hs2 δ)) Inv2 μ2 h2_guard h2_step h2_zero δ₁ (hmid δ₁ hδ₁)).1
  · rw [PlotkinFlat.val_mem_ext_iff] at hδ
    rcases hδ with ⟨δ₁, hδ₁, hδ₂⟩
    rw [evalCmd_whileLoop I hb2 hs2 δ₁] at hδ₂
    obtain ⟨⟨m, rfl, hlt1⟩, hff⟩ := (whileLfp_terminating_invariant (evalTerm I b2 hb2)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
        (evalCmd I s2 hs2 δ)) Inv2 μ2 h2_guard h2_step h2_zero δ₁ (hmid δ₁ hδ₁)).2 δ hδ₂
    have hgx : ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))).getVar hxr = x₀ - (m : ℝ) :=
      State.getVar_setVar_self _ hxr _
    have e0 := evalTerm_realLt I (.unOp .negReal (hasType_termOne Γ)) (.var hxr)
      (evalTerm_neg_real I (hasType_termOne Γ) (evalTerm_termOne I _))
      (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))))
    have e1 := evalTerm_realLt I (.var hxr) (.unOp .negReal (hasType_termHalf Γ))
      (evalTerm_var I hxr ((σ.setVar hk m).setVar hxr (x₀ - (m : ℝ))))
      (evalTerm_neg_real I (hasType_termHalf Γ) (evalTerm_termHalf I _))
    rw [hgx] at e0 e1
    have htot : ercLt (-1) (x₀ - (m : ℝ)) = .tt ∨ ercLt (x₀ - (m : ℝ)) (-(1 / 2)) = .tt := by
      by_cases hlt : (-1 : ℝ) < x₀ - (m : ℝ)
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one I
      (.binOp .realLt (.unOp .negReal (hasType_termOne Γ)) (.var hxr))
      (.binOp .realLt (.var hxr) (.unOp .negReal (hasType_termHalf Γ)))
      (h := hb2) e0 e1 htot).2.2.2.mp hff
    have hgt : (-1 : ℝ) < x₀ - (m : ℝ) := (ercLt_eq_tt_iff _ _).mp hc
    exact ⟨m, ⟨by linarith, by linarith⟩, rfl⟩

/-- **Algorithm 5 (`Round`, Figure `fig:Round1`)**: unary integer `ERC₀` program realizing
`Round : ℝ ⇉ ℤ`. -/
def roundProg : IntProgram ExtSig.empty where
  inputs := [(0, .real)]
  body := .seq (.letDecl 1 .int (.intLit 0)) (roundLoops 0 1)
  ret := .var 1

theorem roundProg_wellTyped : roundProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, roundProg], [(0, .real), (1, .int)],
    ?_,
    .var (by decide)⟩
  refine .seq (.letDecl (by decide) (.intLit 0)) ?_
  exact roundLoops_wellFormed (by decide) (by decide)

/-- **Algorithm 5 correctness**: `roundProg` realizes `roundSetSpec` (`eqn:Round`). -/
theorem roundProg_realizes :
    roundProg.Realizes ExtInterp.empty roundProg_wellTyped roundSetSpec := by
  intro args
  right
  intro a ha
  let Γ0 : Ctx := inputCtx roundProg.inputs
  let Γ1 : Ctx := Γ0 ++ [(1, Ty.int)]
  have hbody : CmdWellFormed Γ0 roundProg.body Γ1 :=
    .seq (.letDecl (by decide) (.intLit 0)) (roundLoops_wellFormed (by decide) (by decide))
  have hret : HasType Γ1 roundProg.ret .int := .var (by decide)
  rw [denoteIntProg_eq ExtInterp.empty roundProg roundProg_wellTyped hbody hret args] at ha
  set σ₀ : State Γ0 := stateOfTuple roundProg.inputs args
  have hget0 : σ₀.getVar (x := 0) (τ := .real) (by decide) = args.1 := by
    rw [State.getVar_eq_at σ₀ (by decide : Γ0.lookup 0 = some Ty.real)
      (i := ⟨0, by decide⟩) (by decide) rfl]
    rfl
  have hstep1 : evalCmd ExtInterp.empty roundProg.body hbody σ₀ =
      evalCmd ExtInterp.empty (roundLoops 0 1)
        (roundLoops_wellFormed (by decide : Γ1.lookup 0 = some Ty.real)
          (by decide : Γ1.lookup 1 = some Ty.int))
        (σ₀.extend (τ := Ty.int) 1 0) := by
    change evalCmd ExtInterp.empty (.seq (.letDecl 1 .int (.intLit 0)) (roundLoops 0 1)) _ σ₀ = _
    exact evalCmd_seq_pure ExtInterp.empty
      (evalCmd_letDecl_pure ExtInterp.empty (by decide : (1 : Var) ∉ Γ0.dom)
        (evalTerm_intLit ExtInterp.empty 0 σ₀))
  rw [hstep1] at ha
  have hxr_val : (σ₀.extend (τ := Ty.int) 1 0).getVar (by decide : Γ1.lookup 0 = some Ty.real) =
      args.1 := by
    rw [State.getVar_extend_left σ₀ (by decide : Γ0.lookup 0 = some Ty.real), hget0]
  have hk_val : (σ₀.extend (τ := Ty.int) 1 0).getVar (by decide : Γ1.lookup 1 = some Ty.int) = 0 :=
    State.getVar_extend_self σ₀ (by decide : (1 : Var) ∉ Γ0.dom) (0 : Ty.int.Val)
  have hsnd := evalCmd_roundLoops_sound ExtInterp.empty (xr := 0) (k := 1)
    (by decide : Γ1.lookup 0 = some Ty.real) (by decide : Γ1.lookup 1 = some Ty.int)
    (by decide) (σ₀.extend (τ := Ty.int) 1 0) hk_val
  cases a with
  | bot =>
    change Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty roundProg.ret hret) _ at ha
    rw [PlotkinFlat.bot_mem_ext_iff] at ha
    rcases ha with hbot | ⟨δ, _, hbot'⟩
    · exact absurd hbot hsnd.1
    · change Flat.bot ∈ evalTerm ExtInterp.empty (.var 1)
        (.var (by decide : Γ1.lookup 1 = some Ty.int)) δ at hbot'
      rw [evalTerm_var ExtInterp.empty (by decide : Γ1.lookup 1 = some Ty.int)] at hbot'
      simp [PlotkinFlat.mem_pure_iff] at hbot'
  | val k =>
    change Flat.val k ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty roundProg.ret hret) _ at ha
    rw [PlotkinFlat.val_mem_ext_iff] at ha
    rcases ha with ⟨δ, hδ, hk⟩
    obtain ⟨m, hm, rfl⟩ := hsnd.2 δ hδ
    change Flat.val k ∈ evalTerm ExtInterp.empty (.var 1)
      (.var (by decide : Γ1.lookup 1 = some Ty.int)) _ at hk
    rw [evalTerm_var ExtInterp.empty (by decide : Γ1.lookup 1 = some Ty.int),
      State.getVar_setVar_ne _ (by decide) (by decide) (by decide),
      State.getVar_setVar_self, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hk
    exact ⟨k, hk ▸ hxr_val ▸ hm, rfl⟩

/-- Scoped rounding command `z :≡ round(x)` (`lmcs_final.tex` lines 2125–2135): writes an integer
`k ∈ roundSpec (σ(x))` into `z` without modifying `x` or any other variable in `Γ`. -/
def roundCmd {sig : ExtSig} (Γ : Ctx) (x z : Var) : Cmd sig :=
  let xr := freshVar Γ 0
  Cmd.scope <|
    .seq (.letDecl xr .real (.var x)) <|
    .seq (.assign z (.intLit 0)) <|
      roundLoops xr z

theorem roundCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {x z : Var}
    (hx : Γ.lookup x = some .real) (hz : Γ.lookup z = some .int) :
    CmdWellFormed Γ (roundCmd (sig := sig) Γ x z) Γ := by
  let xr := freshVar Γ 0; let Γ₁ := Γ ++ [(xr, .real)]
  have hxr : xr ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hlxr : Γ₁.lookup xr = some .real := Ctx.lookup_concat_self hxr
  have hlz : Γ₁.lookup z = some .int := Ctx.lookup_append_left hz
  exact .ite (.kleeneLit .tt)
    (.seq (.letDecl hxr (.var hx)) <| .seq (.assign (.intLit 0) hlz) <|
      roundLoops_wellFormed hlxr hlz) (.skip Γ)

/-- Soundness and totality of `roundCmd` (`lmcs_final.tex` lines 2133–2135). -/
theorem evalCmd_roundCmd_sound {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x z : Var}
    (hx : Γ.lookup x = some .real) (hz : Γ.lookup z = some .int) (σ : State Γ) :
    Flat.bot ∉ evalCmd I (roundCmd (sig := sig) Γ x z) (roundCmd_wellFormed hx hz) σ ∧
      ∀ δ, Flat.val δ ∈ evalCmd I (roundCmd (sig := sig) Γ x z) (roundCmd_wellFormed hx hz) σ →
        ∃ k : ℤ, k ∈ roundSpec (σ.getVar hx) ∧ δ = σ.setVar hz k := by
  let xr := freshVar Γ 0; let Γ₁ := Γ ++ [(xr, .real)]
  have hxr : xr ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hlxr : Γ₁.lookup xr = some .real := Ctx.lookup_concat_self hxr
  have hlz : Γ₁.lookup z = some .int := Ctx.lookup_append_left hz
  have hxrz : xr ≠ z := freshVar_ne_of_lookup hz 0
  have hwf_in : CmdWellFormed (sig := sig) Γ
      (.seq (.letDecl xr .real (.var x)) (.seq (.assign z (.intLit 0)) (roundLoops xr z))) Γ₁ :=
    .seq (.letDecl hxr (.var hx)) <| .seq (.assign (.intLit 0) hlz) <|
      roundLoops_wellFormed hlxr hlz
  have hev : evalCmd I (roundCmd (sig := sig) Γ x z) (roundCmd_wellFormed hx hz) σ =
      PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hwf_in.exists_append γ))
        (evalCmd I (roundLoops xr z) (roundLoops_wellFormed hlxr hlz)
          ((σ.extend xr (σ.getVar hx)).setVar hlz 0)) := by
    change evalCmd I (Cmd.scope _) (roundCmd_wellFormed hx hz) σ = _
    rw [evalCmd_scope I hwf_in σ,
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hxr (evalTerm_var I hx σ)),
      evalCmd_seq_pure I (evalCmd_assign_pure I hlz (evalTerm_intLit I 0 _))]
  rw [hev]
  set δ0 : State Γ₁ := (σ.extend xr (σ.getVar hx)).setVar hlz 0
  have hgz0 : δ0.getVar hlz = 0 := State.getVar_setVar_self _ hlz _
  have hgxr0 : δ0.getVar hlxr = σ.getVar hx := by
    rw [State.getVar_setVar_ne _ hlz hlxr hxrz.symm, State.getVar_extend_self _ hxr]
  have hsnd := evalCmd_roundLoops_sound I hlxr hlz hxrz δ0 hgz0
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
    exact ⟨hsnd.1, fun γ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
  · rw [PlotkinFlat.val_mem_ext_iff] at hδ
    rcases hδ with ⟨γ, hγ, hδeq⟩
    obtain ⟨m, hm, rfl⟩ := hsnd.2 γ hγ
    have hδ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδeq)
    refine ⟨m, hgxr0 ▸ hm, ?_⟩
    rw [hδ']
    dsimp only [δ0]
    rw [State.restrictEq_setVar_right _ hlxr hxr, State.restrictEq_setVar_left _ hz,
      State.restrictEq_setVar_left _ hz, State.restrictEq_extend, State.setVar_setVar_self]

/-! ### 3. Algorithm 6 (`BinRound`, Signed-Digit Binary-Search Rounding) -/

/-- **Algorithm 6 (`BinRound`, Figure `fig:Round2`)**: signed-digit binary-search rounding
`ERC₀` integer program realizing `Round : ℝ ⇉ ℤ` (`lmcs_final.tex` lines 1850–1884). -/
def binRoundProg : IntProgram ExtSig.empty where
  inputs := [(0, .real)]
  body :=
    .seq (.letDecl 1 .int (.intLit 0)) <|       -- k
    .seq (.letDecl 2 .int (.intLit 0)) <|       -- j
    .seq (.letDecl 3 .int (.intLit 0)) <|       -- b
    .seq (.letDecl 4 .real (.var 0)) <|         -- y
    .seq
      (.whileLoop
        (.binOp .intEq
          (.choose [.binOp .realLt (Term.var 4).absReal termOne,
            .binOp .realLt termHalf (Term.var 4).absReal]) (.intLit 1))
        (.seq (.assign 2 (.binOp .add (.var 2) (.intLit 1)))
          (.assign 4 ((Term.var 4).div termTwo))))
      (.whileLoop (.binOp .intLe (.intLit 1) (.var 2))
        (.seq (.assign 4 (.binOp .realMul (.var 4) termTwo)) <|
         .seq (.assign 3
           ((Term.choose [
             .binOp .realLt (.var 4) (Term.intReal 0),
             .binOp .kland (.binOp .realLt (.unOp .neg termOne) (.var 4))
               (.binOp .realLt (.var 4) termOne),
             .binOp .realLt (Term.intReal 0) (.var 4)]).sub (.intLit 1))) <|
         .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
           (.assign 4 (.binOp .add (.var 4) termOne))) <|
         .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit 1))
           (.assign 4 ((Term.var 4).sub termOne))) <|
         .seq (.assign 1 (.binOp .add (.binOp .add (.var 1) (.var 1)) (.var 3)))
           (.assign 2 ((Term.var 2).sub (.intLit 1)))))
  ret := .var 1

private abbrev binRoundCtx : Ctx :=
  [(0, .real), (1, .int), (2, .int), (3, .int), (4, .real)]

private lemma binRound_loop1_wf :
    CmdWellFormed (sig := ExtSig.empty) binRoundCtx
      (.whileLoop
        (.binOp .intEq
          (.choose [.binOp .realLt (Term.var 4).absReal termOne,
            .binOp .realLt termHalf (Term.var 4).absReal]) (.intLit 1))
        (.seq (.assign 2 (.binOp .add (.var 2) (.intLit 1)))
          (.assign 4 ((Term.var 4).div termTwo)))) binRoundCtx := by
  refine .whileLoop (.binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1))
    (.seq (.assign (.binOp .addInt (.var (by decide)) (.intLit 1)) (by decide))
      (.assign (HasType.div_real (.var (by decide)) (hasType_termTwo _)) (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact .binOp .realLt (HasType.absReal (.var (by decide))) (hasType_termOne _)
  · exact .binOp .realLt (hasType_termHalf _) (HasType.absReal (.var (by decide)))

private lemma binRound_loop2_wf :
    CmdWellFormed (sig := ExtSig.empty) binRoundCtx
      (.whileLoop (.binOp .intLe (.intLit 1) (.var 2))
        (.seq (.assign 4 (.binOp .realMul (.var 4) termTwo)) <|
         .seq (.assign 3
           ((Term.choose [
             .binOp .realLt (.var 4) (Term.intReal 0),
             .binOp .kland (.binOp .realLt (.unOp .neg termOne) (.var 4))
               (.binOp .realLt (.var 4) termOne),
             .binOp .realLt (Term.intReal 0) (.var 4)]).sub (.intLit 1))) <|
         .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
           (.assign 4 (.binOp .add (.var 4) termOne))) <|
         .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit 1))
           (.assign 4 ((Term.var 4).sub termOne))) <|
         .seq (.assign 1 (.binOp .add (.binOp .add (.var 1) (.var 1)) (.var 3)))
           (.assign 2 ((Term.var 2).sub (.intLit 1))))) binRoundCtx := by
  refine .whileLoop (Γ' := binRoundCtx) (.binOp .intLe (.intLit 1) (.var (by decide))) ?_
  refine .seq (.assign (.binOp .realMul (.var (by decide)) (hasType_termTwo _)) (by decide)) <|
    .seq (.assign (HasType.sub_int (.choose fun b hb ↦ ?_) (.intLit 1)) (by decide)) <|
    .seq (.ite (.binOp .intEq (.var (by decide)) (.intLit (-1)))
      (.assign (.binOp .addReal (.var (by decide)) (hasType_termOne _)) (by decide))
      (.skip _)) <|
    .seq (.ite (.binOp .intEq (.var (by decide)) (.intLit 1))
      (.assign (HasType.sub_real (.var (by decide)) (hasType_termOne _)) (by decide))
      (.skip _)) <|
    .seq (.assign (.binOp .addInt (.binOp .addInt (.var (by decide)) (.var (by decide)))
        (.var (by decide))) (by decide))
      (.assign (HasType.sub_int (.var (by decide)) (.intLit 1)) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact .binOp .realLt (.var (by decide)) (HasType.intReal _ 0)
  · exact .binOp .kland (.binOp .realLt (.unOp .negReal (hasType_termOne _)) (.var (by decide)))
      (.binOp .realLt (.var (by decide)) (hasType_termOne _))
  · exact .binOp .realLt (HasType.intReal _ 0) (.var (by decide))

theorem binRoundProg_wellTyped : binRoundProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, binRoundProg], binRoundCtx, ?_,
    .var (by decide)⟩
  exact .seq (.letDecl (by decide) (.intLit 0)) <|
    .seq (.letDecl (by decide) (.intLit 0)) <|
    .seq (.letDecl (by decide) (.intLit 0)) <|
    .seq (.letDecl (by decide) (.var (by decide))) <|
    .seq binRound_loop1_wf binRound_loop2_wf

/-- **Algorithm 6 correctness**: `binRoundProg` realizes `roundSetSpec` (`eqn:Round`). -/
theorem binRoundProg_realizes :
    binRoundProg.Realizes ExtInterp.empty binRoundProg_wellTyped roundSetSpec := by
  intro args
  right
  intro a ha
  have hbody : CmdWellFormed (inputCtx binRoundProg.inputs) binRoundProg.body binRoundCtx :=
    .seq (.letDecl (by decide) (.intLit 0)) <|
      .seq (.letDecl (by decide) (.intLit 0)) <|
      .seq (.letDecl (by decide) (.intLit 0)) <|
      .seq (.letDecl (by decide) (.var (by decide))) <|
      .seq binRound_loop1_wf binRound_loop2_wf
  have hret : HasType binRoundCtx binRoundProg.ret .int := .var (by decide)
  rw [denoteIntProg_eq ExtInterp.empty binRoundProg binRoundProg_wellTyped hbody hret args] at ha
  set x₀ : ℝ := args.1
  let Γ0 : Ctx := inputCtx binRoundProg.inputs
  let Γ1 : Ctx := Γ0 ++ [(1, Ty.int)]
  let Γ2 : Ctx := Γ1 ++ [(2, Ty.int)]
  let Γ3 : Ctx := Γ2 ++ [(3, Ty.int)]
  set σ₀ : State Γ0 := stateOfTuple binRoundProg.inputs args
  have hget0 : σ₀.getVar (x := 0) (τ := .real) (by decide) = x₀ := by
    rw [State.getVar_eq_at σ₀ (by decide : Γ0.lookup 0 = some Ty.real)
      (i := ⟨0, by decide⟩) (by decide) rfl]
    rfl
  set σ1 : State Γ1 := σ₀.extend (τ := Ty.int) 1 0
  set σ2 : State Γ2 := σ1.extend (τ := Ty.int) 2 0
  set σ3 : State Γ3 := σ2.extend (τ := Ty.int) 3 0
  set δ0 : State binRoundCtx := σ3.extend (τ := Ty.real) 4 x₀
  have hgx0 : σ3.getVar (by decide : Γ3.lookup 0 = some Ty.real) = x₀ := by
    dsimp only [σ3, σ2, σ1]
    rw [State.getVar_extend_left _ (by decide : Γ2.lookup 0 = some Ty.real),
      State.getVar_extend_left _ (by decide : Γ1.lookup 0 = some Ty.real),
      State.getVar_extend_left _ (by decide : Γ0.lookup 0 = some Ty.real), hget0]
  have hprefix : evalCmd ExtInterp.empty binRoundProg.body hbody σ₀ =
      evalCmd ExtInterp.empty _ (.seq binRound_loop1_wf binRound_loop2_wf) δ0 := by
    have hf1 : (1 : Var) ∉ Γ0.dom := by decide
    have hf2 : (2 : Var) ∉ Γ1.dom := by decide
    have hf3 : (3 : Var) ∉ Γ2.dom := by decide
    have hf4 : (4 : Var) ∉ Γ3.dom := by decide
    have hx3 : Γ3.lookup 0 = some Ty.real := by decide
    have hs1 := evalCmd_letDecl_pure ExtInterp.empty hf1 (evalTerm_intLit ExtInterp.empty 0 σ₀)
    have hs2 := evalCmd_letDecl_pure ExtInterp.empty hf2 (evalTerm_intLit ExtInterp.empty 0 σ1)
    have hs3 := evalCmd_letDecl_pure ExtInterp.empty hf3 (evalTerm_intLit ExtInterp.empty 0 σ2)
    have hs4 : evalCmd ExtInterp.empty (.letDecl 4 .real (.var 0))
        (.letDecl hf4 (.var hx3)) σ3 = PlotkinFlat.pure δ0 :=
      evalCmd_letDecl_pure ExtInterp.empty hf4
        (by rw [evalTerm_var ExtInterp.empty hx3 σ3, hgx0])
    exact (evalCmd_seq_pure ExtInterp.empty hs1).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs2).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs3).trans <|
      evalCmd_seq_pure ExtInterp.empty hs4
  rw [hprefix, evalCmd_seq ExtInterp.empty binRound_loop1_wf binRound_loop2_wf δ0] at ha
  -- Lookups in `binRoundCtx`
  have hlk : binRoundCtx.lookup 1 = some .int := by decide
  have hlj : binRoundCtx.lookup 2 = some .int := by decide
  have hlb : binRoundCtx.lookup 3 = some .int := by decide
  have hly : binRoundCtx.lookup 4 = some .real := by decide
  -- Loop 1 invariant & measure
  let b1 : Term ExtSig.empty :=
    .binOp .intEq (.choose [.binOp .realLt (Term.var 4).absReal termOne,
      .binOp .realLt termHalf (Term.var 4).absReal]) (.intLit 1)
  let s1 : Cmd ExtSig.empty :=
    .seq (.assign 2 (.binOp .add (.var 2) (.intLit 1)))
      (.assign 4 ((Term.var 4).div termTwo))
  have hb1 : HasType binRoundCtx b1 .kleene := by
    refine .binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .binOp .realLt (HasType.absReal (.var hly)) (hasType_termOne _)
    · exact .binOp .realLt (hasType_termHalf _) (HasType.absReal (.var hly))
  have hs1 : CmdWellFormed binRoundCtx s1 binRoundCtx :=
    .seq (.assign (.binOp .addInt (.var hlj) (.intLit 1)) hlj)
      (.assign (HasType.div_real (.var hly) (hasType_termTwo _)) hly)
  let Inv1 : State binRoundCtx → Prop := fun δ ↦
    δ.getVar hlk = 0 ∧ 0 ≤ (δ.getVar hlj : ℤ) ∧
      x₀ = (δ.getVar hly : ℝ) * (2 : ℝ) ^ (δ.getVar hlj : ℤ).toNat
  have hex_pow : ∀ r : ℝ, ∃ N : ℕ, |r| * 2 < (2 : ℝ) ^ N := fun r ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (|r| * 2)
    refine ⟨N, lt_of_lt_of_le hN ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  let μ1 : State binRoundCtx → ℕ := fun δ ↦
    @Nat.find (fun N ↦ |(δ.getVar hly : ℝ)| * 2 < (2 : ℝ) ^ N)
      (fun _ ↦ Classical.propDecidable _) (hex_pow (δ.getVar hly))
  have h1_guard : ∀ δ, Inv1 δ →
      Flat.bot ∉ evalTerm ExtInterp.empty b1 hb1 δ ∧
        Flat.val .uu ∉ evalTerm ExtInterp.empty b1 hb1 δ := by
    intro δ _
    have e0 := evalTerm_realLt ExtInterp.empty (HasType.absReal (.var hly)) (hasType_termOne _)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
      (evalTerm_termOne ExtInterp.empty δ)
    have e1 := evalTerm_realLt ExtInterp.empty (hasType_termHalf _) (HasType.absReal (.var hly))
      (evalTerm_termHalf ExtInterp.empty δ)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
    have htot : ercLt |(δ.getVar hly : ℝ)| 1 = .tt ∨ ercLt (1 / 2) |(δ.getVar hly : ℝ)| = .tt := by
      by_cases hlt : |(δ.getVar hly : ℝ)| < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := evalTerm_choose2_eq_one ExtInterp.empty
      (.binOp .realLt (HasType.absReal (.var hly)) (hasType_termOne _))
      (.binOp .realLt (hasType_termHalf _) (HasType.absReal (.var hly))) (h := hb1) e0 e1 htot
    exact ⟨hc.1, hc.2.1⟩
  have h1_step : ∀ δ, Inv1 δ → Flat.val .tt ∈ evalTerm ExtInterp.empty b1 hb1 δ →
      Flat.bot ∉ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs1.exists_append γ))
        (evalCmd ExtInterp.empty s1 hs1 δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs1.exists_append γ))
        (evalCmd ExtInterp.empty s1 hs1 δ) → Inv1 δ' ∧ μ1 δ' < μ1 δ := by
    intro δ ⟨hk_eq, hj_nn, hinv⟩ htt
    have e0 := evalTerm_realLt ExtInterp.empty (HasType.absReal (.var hly)) (hasType_termOne _)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
      (evalTerm_termOne ExtInterp.empty δ)
    have e1 := evalTerm_realLt ExtInterp.empty (hasType_termHalf _) (HasType.absReal (.var hly))
      (evalTerm_termHalf ExtInterp.empty δ)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
    have htot : ercLt |(δ.getVar hly : ℝ)| 1 = .tt ∨ ercLt (1 / 2) |(δ.getVar hly : ℝ)| = .tt := by
      by_cases hlt : |(δ.getVar hly : ℝ)| < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one ExtInterp.empty
      (.binOp .realLt (HasType.absReal (.var hly)) (hasType_termOne _))
      (.binOp .realLt (hasType_termHalf _) (HasType.absReal (.var hly)))
      (h := hb1) e0 e1 htot).2.2.1.mp htt
    have hhalf : (1 / 2 : ℝ) < |(δ.getVar hly : ℝ)| := (ercLt_eq_tt_iff _ _).mp hc
    have hbody1 : evalCmd ExtInterp.empty s1 hs1 δ =
        PlotkinFlat.pure ((δ.setVar hlj ((δ.getVar hlj : ℤ) + 1)).setVar hly
          ((δ.getVar hly : ℝ) / 2)) := by
      rw [evalCmd_seq_pure ExtInterp.empty (evalCmd_assign_pure ExtInterp.empty hlj
            (evalTerm_add_int ExtInterp.empty (.var hlj) (.intLit 1)
              (evalTerm_var ExtInterp.empty hlj δ) (evalTerm_intLit ExtInterp.empty 1 δ))),
        evalCmd_assign_pure ExtInterp.empty hly
          (evalTerm_div_real ExtInterp.empty (.var hly) (hasType_termTwo _)
            (evalTerm_var ExtInterp.empty hly _) (evalTerm_termTwo ExtInterp.empty _)
            (by norm_num)),
        State.getVar_setVar_ne _ hlj hly (by decide)]
    rw [hbody1, PlotkinFlat.ext_pure, State.restrictEq_refl]
    refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
    have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ')
    subst hδeq
    have hgk' : ((δ.setVar hlj ((δ.getVar hlj : ℤ) + 1)).setVar hly
        ((δ.getVar hly : ℝ) / 2)).getVar hlk = 0 := by
      rw [State.getVar_setVar_ne _ hly hlk (by decide),
        State.getVar_setVar_ne _ hlj hlk (by decide), hk_eq]
    have hgj' : ((δ.setVar hlj ((δ.getVar hlj : ℤ) + 1)).setVar hly
        ((δ.getVar hly : ℝ) / 2)).getVar hlj = (δ.getVar hlj : ℤ) + 1 := by
      rw [State.getVar_setVar_ne _ hly hlj (by decide), State.getVar_setVar_self]
    have hgy' : ((δ.setVar hlj ((δ.getVar hlj : ℤ) + 1)).setVar hly
        ((δ.getVar hly : ℝ) / 2)).getVar hly = (δ.getVar hly : ℝ) / 2 :=
      State.getVar_setVar_self _ hly _
    refine ⟨⟨hgk', by rw [hgj']; linarith, ?_⟩, ?_⟩
    · rw [hgy', hgj']
      set jz : ℤ := δ.getVar hlj
      have hj_nn' : (0 : ℤ) ≤ jz := hj_nn
      have hto : (jz + 1).toNat = jz.toNat + 1 := by omega
      rw [hto, pow_succ]; linarith
    · dsimp only [μ1]
      rw [hgy']
      set N := @Nat.find (fun N ↦ |(δ.getVar hly : ℝ)| * 2 < (2 : ℝ) ^ N)
        (fun _ ↦ Classical.propDecidable _) (hex_pow (δ.getVar hly))
      have hN : |(δ.getVar hly : ℝ)| * 2 < (2 : ℝ) ^ N :=
        @Nat.find_spec (fun N ↦ |(δ.getVar hly : ℝ)| * 2 < (2 : ℝ) ^ N)
          (fun _ ↦ Classical.propDecidable _) (hex_pow (δ.getVar hly))
      have hN_pos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0, pow_zero] at hN; linarith
      have hN1 : |(δ.getVar hly : ℝ) / 2| * 2 < (2 : ℝ) ^ (N - 1) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hN_pos]
        linarith
      have hle := @Nat.find_min' (fun N ↦ |(δ.getVar hly : ℝ) / 2| * 2 < (2 : ℝ) ^ N)
        (fun _ ↦ Classical.propDecidable _) (hex_pow ((δ.getVar hly : ℝ) / 2)) (N - 1) hN1
      omega
  have h1_zero : ∀ δ, Inv1 δ → μ1 δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty b1 hb1 δ := by
    intro δ _ hμ htt
    have e0 := evalTerm_realLt ExtInterp.empty (HasType.absReal (.var hly)) (hasType_termOne _)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
      (evalTerm_termOne ExtInterp.empty δ)
    have e1 := evalTerm_realLt ExtInterp.empty (hasType_termHalf _) (HasType.absReal (.var hly))
      (evalTerm_termHalf ExtInterp.empty δ)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
    have htot : ercLt |(δ.getVar hly : ℝ)| 1 = .tt ∨ ercLt (1 / 2) |(δ.getVar hly : ℝ)| = .tt := by
      by_cases hlt : |(δ.getVar hly : ℝ)| < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one ExtInterp.empty
      (.binOp .realLt (HasType.absReal (.var hly)) (hasType_termOne _))
      (.binOp .realLt (hasType_termHalf _) (HasType.absReal (.var hly)))
      (h := hb1) e0 e1 htot).2.2.1.mp htt
    have hhalf : (1 / 2 : ℝ) < |(δ.getVar hly : ℝ)| := (ercLt_eq_tt_iff _ _).mp hc
    have hspec := @Nat.find_spec (fun N ↦ |(δ.getVar hly : ℝ)| * 2 < (2 : ℝ) ^ N)
      (fun _ ↦ Classical.propDecidable _) (hex_pow (δ.getVar hly))
    dsimp only [μ1] at hμ; rw [hμ, pow_zero] at hspec; linarith
  have hinv0 : Inv1 δ0 := by
    have hk0 : δ0.getVar hlk = 0 :=
      (State.getVar_extend_left (x := 4) (τ := Ty.real) σ3
          (by decide : Γ3.lookup 1 = some Ty.int) (x₀ : Ty.real.Val)).trans <|
      (State.getVar_extend_left (x := 3) (τ := Ty.int) σ2
          (by decide : Γ2.lookup 1 = some Ty.int) (0 : Ty.int.Val)).trans <|
      (State.getVar_extend_left (x := 2) (τ := Ty.int) σ1
          (by decide : Γ1.lookup 1 = some Ty.int) (0 : Ty.int.Val)).trans <|
      State.getVar_extend_self σ₀ (by decide : (1 : Var) ∉ Γ0.dom) (0 : Ty.int.Val)
    have hj0 : δ0.getVar hlj = 0 :=
      (State.getVar_extend_left (x := 4) (τ := Ty.real) σ3
          (by decide : Γ3.lookup 2 = some Ty.int) (x₀ : Ty.real.Val)).trans <|
      (State.getVar_extend_left (x := 3) (τ := Ty.int) σ2
          (by decide : Γ2.lookup 2 = some Ty.int) (0 : Ty.int.Val)).trans <|
      State.getVar_extend_self σ1 (by decide : (2 : Var) ∉ Γ1.dom) (0 : Ty.int.Val)
    have hy0 : δ0.getVar hly = x₀ :=
      State.getVar_extend_self (x := 4) (τ := Ty.real) σ3
        (by decide : (4 : Var) ∉ Γ3.dom) (x₀ : Ty.real.Val)
    exact ⟨hk0, by rw [hj0], by rw [hy0, hj0]; simp⟩
  have hloop1 := whileLfp_terminating_invariant (evalTerm ExtInterp.empty b1 hb1)
    (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs1.exists_append γ))
      (evalCmd ExtInterp.empty s1 hs1 δ)) Inv1 μ1 h1_guard h1_step h1_zero δ0 hinv0
  -- Loop 2 invariant & termination
  let b2 : Term ExtSig.empty := .binOp .intLe (.intLit 1) (.var 2)
  let s2 : Cmd ExtSig.empty :=
    .seq (.assign 4 (.binOp .realMul (.var 4) termTwo)) <|
    .seq (.assign 3
      ((Term.choose [
        .binOp .realLt (.var 4) (Term.intReal 0),
        .binOp .kland (.binOp .realLt (.unOp .neg termOne) (.var 4))
          (.binOp .realLt (.var 4) termOne),
        .binOp .realLt (Term.intReal 0) (.var 4)]).sub (.intLit 1))) <|
    .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
      (.assign 4 (.binOp .add (.var 4) termOne))) <|
    .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit 1))
      (.assign 4 ((Term.var 4).sub termOne))) <|
    .seq (.assign 1 (.binOp .add (.binOp .add (.var 1) (.var 1)) (.var 3)))
      (.assign 2 ((Term.var 2).sub (.intLit 1)))
  have hb2 : HasType binRoundCtx b2 .kleene := .binOp .intLe (.intLit 1) (.var hlj)
  have hs2 : CmdWellFormed binRoundCtx s2 binRoundCtx := by
    refine .seq (.assign (.binOp .realMul (.var hly) (hasType_termTwo _)) hly) <|
      .seq (.assign (HasType.sub_int (.choose fun b hb ↦ ?_) (.intLit 1)) hlb) <|
      .seq (.ite (.binOp .intEq (.var hlb) (.intLit (-1)))
        (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) (.skip _)) <|
      .seq (.ite (.binOp .intEq (.var hlb) (.intLit 1))
        (.assign (HasType.sub_real (.var hly) (hasType_termOne _)) hly) (.skip _)) <|
      .seq (.assign (.binOp .addInt (.binOp .addInt (.var hlk) (.var hlk)) (.var hlb)) hlk)
        (.assign (HasType.sub_int (.var hlj) (.intLit 1)) hlj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact .binOp .realLt (.var hly) (HasType.intReal _ 0)
    · exact .binOp .kland (.binOp .realLt (.unOp .negReal (hasType_termOne _)) (.var hly))
        (.binOp .realLt (.var hly) (hasType_termOne _))
    · exact .binOp .realLt (HasType.intReal _ 0) (.var hly)
  let Inv2 : State binRoundCtx → Prop := fun δ ↦
    0 ≤ (δ.getVar hlj : ℤ) ∧ |(δ.getVar hly : ℝ)| < 1 ∧
      x₀ = ((δ.getVar hly : ℝ) + ((δ.getVar hlk : ℤ) : ℝ)) *
        (2 : ℝ) ^ (δ.getVar hlj : ℤ).toNat
  let μ2 : State binRoundCtx → ℕ := fun δ ↦ (δ.getVar hlj : ℤ).toNat
  have hmid : ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty _ binRound_loop1_wf δ0 → Inv2 δ := by
    intro δ hδ
    rw [evalCmd_whileLoop ExtInterp.empty hb1 hs1 δ0] at hδ
    obtain ⟨⟨hk_eq, hj_nn, hinv⟩, hff⟩ := hloop1.2 δ hδ
    have e0 := evalTerm_realLt ExtInterp.empty (HasType.absReal (.var hly)) (hasType_termOne _)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
      (evalTerm_termOne ExtInterp.empty δ)
    have e1 := evalTerm_realLt ExtInterp.empty (hasType_termHalf _) (HasType.absReal (.var hly))
      (evalTerm_termHalf ExtInterp.empty δ)
      (evalTerm_absReal ExtInterp.empty (.var hly) (evalTerm_var ExtInterp.empty hly δ))
    have htot : ercLt |(δ.getVar hly : ℝ)| 1 = .tt ∨ ercLt (1 / 2) |(δ.getVar hly : ℝ)| = .tt := by
      by_cases hlt : |(δ.getVar hly : ℝ)| < 1
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
    have hc := (evalTerm_choose2_eq_one ExtInterp.empty
      (.binOp .realLt (HasType.absReal (.var hly)) (hasType_termOne _))
      (.binOp .realLt (hasType_termHalf _) (HasType.absReal (.var hly)))
      (h := hb1) e0 e1 htot).2.2.2.mp hff
    have hlt1 : |(δ.getVar hly : ℝ)| < 1 := (ercLt_eq_tt_iff _ _).mp hc
    refine ⟨hj_nn, hlt1, ?_⟩
    rw [hk_eq]; simpa using hinv
  have h2_guard : ∀ δ, Inv2 δ →
      Flat.bot ∉ evalTerm ExtInterp.empty b2 hb2 δ ∧
        Flat.val .uu ∉ evalTerm ExtInterp.empty b2 hb2 δ := by
    intro δ _
    rw [evalTerm_intLe ExtInterp.empty (.intLit 1) (.var hlj)
      (evalTerm_intLit ExtInterp.empty 1 δ) (evalTerm_var ExtInterp.empty hlj δ)]
    by_cases h1 : (1 : ℤ) ≤ δ.getVar hlj <;> simp [intLeK_def, h1, PlotkinFlat.mem_pure_iff]
  have h2_step : ∀ δ, Inv2 δ → Flat.val .tt ∈ evalTerm ExtInterp.empty b2 hb2 δ →
      Flat.bot ∉ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
        (evalCmd ExtInterp.empty s2 hs2 δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
        (evalCmd ExtInterp.empty s2 hs2 δ) → Inv2 δ' ∧ μ2 δ' < μ2 δ := by
    intro δ ⟨hj_nn, hy_lt1, hinv⟩ htt
    rw [evalTerm_intLe ExtInterp.empty (.intLit 1) (.var hlj)
      (evalTerm_intLit ExtInterp.empty 1 δ) (evalTerm_var ExtInterp.empty hlj δ),
      PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
    have hj_ge1 : (1 : ℤ) ≤ (δ.getVar hlj : ℤ) := by
      by_contra hlt; simp [intLeK_def, hlt] at htt
    set y₁ : ℝ := (δ.getVar hly : ℝ) * 2
    set δ1 : State binRoundCtx := δ.setVar hly y₁
    have hstep_y : evalCmd ExtInterp.empty (.assign 4 (.binOp .realMul (.var 4) termTwo))
        (.assign (.binOp .realMul (.var hly) (hasType_termTwo _)) hly) δ =
        PlotkinFlat.pure δ1 :=
      evalCmd_assign_pure ExtInterp.empty hly
        (evalTerm_mul_real ExtInterp.empty (.var hly) (hasType_termTwo _)
          (evalTerm_var ExtInterp.empty hly δ) (evalTerm_termTwo ExtInterp.empty δ))
    have hy1_abs : |y₁| < 2 := by
      dsimp only [y₁]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hgy1 : δ1.getVar hly = y₁ := State.getVar_setVar_self _ hly _
    have hgk1 : δ1.getVar hlk = δ.getVar hlk := State.getVar_setVar_ne _ hly hlk (by decide) _
    have hgj1 : δ1.getVar hlj = δ.getVar hlj := State.getVar_setVar_ne _ hly hlj (by decide) _
    -- Evaluate ternary choose at `δ1`
    have he0 : evalTerm ExtInterp.empty (.binOp .realLt (.var 4) (Term.intReal 0))
        (.binOp .realLt (.var hly) (HasType.intReal _ 0)) δ1 =
        PlotkinFlat.pure (ercLt y₁ 0) := by
      rw [evalTerm_realLt ExtInterp.empty (.var hly) (HasType.intReal _ 0)
        (evalTerm_var ExtInterp.empty hly δ1) (evalTerm_intReal ExtInterp.empty 0 δ1), hgy1]
      simp
    have he1 : evalTerm ExtInterp.empty
        (.binOp .kland (.binOp .realLt (.unOp .neg termOne) (.var 4))
          (.binOp .realLt (.var 4) termOne))
        (.binOp .kland (.binOp .realLt (.unOp .negReal (hasType_termOne _)) (.var hly))
          (.binOp .realLt (.var hly) (hasType_termOne _))) δ1 =
        PlotkinFlat.pure ((ercLt (-1) y₁).kland (ercLt y₁ 1)) := by
      rw [evalTerm_kland ExtInterp.empty
        (.binOp .realLt (.unOp .negReal (hasType_termOne _)) (.var hly))
        (.binOp .realLt (.var hly) (hasType_termOne _))
        (evalTerm_realLt ExtInterp.empty (.unOp .negReal (hasType_termOne _)) (.var hly)
          (evalTerm_neg_real ExtInterp.empty (hasType_termOne _)
            (evalTerm_termOne ExtInterp.empty δ1))
          (evalTerm_var ExtInterp.empty hly δ1))
        (evalTerm_realLt ExtInterp.empty (.var hly) (hasType_termOne _)
          (evalTerm_var ExtInterp.empty hly δ1) (evalTerm_termOne ExtInterp.empty δ1)), hgy1]
    have he2 : evalTerm ExtInterp.empty (.binOp .realLt (Term.intReal 0) (.var 4))
        (.binOp .realLt (HasType.intReal _ 0) (.var hly)) δ1 =
        PlotkinFlat.pure (ercLt 0 y₁) := by
      rw [evalTerm_realLt ExtInterp.empty (HasType.intReal _ 0) (.var hly)
        (evalTerm_intReal ExtInterp.empty 0 δ1) (evalTerm_var ExtInterp.empty hly δ1), hgy1]
      simp
    have htot3 : ercLt y₁ 0 = .tt ∨ ((ercLt (-1) y₁).kland (ercLt y₁ 1)) = .tt ∨
        ercLt 0 y₁ = .tt := by
      rcases lt_trichotomy y₁ 0 with hlt | heq | hgt
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · refine Or.inr (Or.inl ?_)
        rw [heq, (ercLt_eq_tt_iff (-1) 0).mpr (by norm_num),
          (ercLt_eq_tt_iff 0 1).mpr (by norm_num)]; rfl
      · exact Or.inr (Or.inr ((ercLt_eq_tt_iff _ _).mpr hgt))
    let tB : Term ExtSig.empty := (Term.choose [
      .binOp .realLt (.var 4) (Term.intReal 0),
      .binOp .kland (.binOp .realLt (.unOp .neg termOne) (.var 4))
        (.binOp .realLt (.var 4) termOne),
      .binOp .realLt (Term.intReal 0) (.var 4)]).sub (.intLit 1)
    have htB : HasType binRoundCtx tB .int := by
      refine HasType.sub_int (.choose fun b hb ↦ ?_) (.intLit 1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact .binOp .realLt (.var hly) (HasType.intReal _ 0)
      · exact .binOp .kland (.binOp .realLt (.unOp .negReal (hasType_termOne _)) (.var hly))
          (.binOp .realLt (.var hly) (hasType_termOne _))
      · exact .binOp .realLt (HasType.intReal _ 0) (.var hly)
    have hch3 := evalTerm_choose3_sub_one ExtInterp.empty
      (.binOp .realLt (.var hly) (HasType.intReal _ 0))
      (.binOp .kland (.binOp .realLt (.unOp .negReal (hasType_termOne _)) (.var hly))
        (.binOp .realLt (.var hly) (hasType_termOne _)))
      (.binOp .realLt (HasType.intReal _ 0) (.var hly)) (h := htB) he0 he1 he2 htot3
    -- Evaluate tail command after choosing `b ∈ {-1, 0, 1}`
    let sTail : Cmd ExtSig.empty :=
      .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
        (.assign 4 (.binOp .add (.var 4) termOne))) <|
      .seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit 1))
        (.assign 4 ((Term.var 4).sub termOne))) <|
      .seq (.assign 1 (.binOp .add (.binOp .add (.var 1) (.var 1)) (.var 3)))
        (.assign 2 ((Term.var 2).sub (.intLit 1)))
    have hsTail : CmdWellFormed binRoundCtx sTail binRoundCtx :=
      .seq (.ite (.binOp .intEq (.var hlb) (.intLit (-1)))
        (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) (.skip _)) <|
      .seq (.ite (.binOp .intEq (.var hlb) (.intLit 1))
        (.assign (HasType.sub_real (.var hly) (hasType_termOne _)) hly) (.skip _)) <|
      .seq (.assign (.binOp .addInt (.binOp .addInt (.var hlk) (.var hlk)) (.var hlb)) hlk)
        (.assign (HasType.sub_int (.var hlj) (.intLit 1)) hlj)
    have htail_step : ∀ bv : ℤ, Flat.val bv ∈ evalTerm ExtInterp.empty tB htB δ1 →
        ∃ δ', evalCmd ExtInterp.empty sTail hsTail (δ1.setVar hlb bv) = PlotkinFlat.pure δ' ∧
          Inv2 δ' ∧ μ2 δ' < μ2 δ := by
      intro bv hbv
      have hcases := (hch3.2 bv).mp hbv
      have hgb : (δ1.setVar hlb bv).getVar hlb = bv := State.getVar_setVar_self _ hlb _
      have hgy_b : (δ1.setVar hlb bv).getVar hly = y₁ := by
        rw [State.getVar_setVar_ne _ hlb hly (by decide), hgy1]
      have hgk_b : (δ1.setVar hlb bv).getVar hlk = δ.getVar hlk := by
        rw [State.getVar_setVar_ne _ hlb hlk (by decide), hgk1]
      have hgj_b : (δ1.setVar hlb bv).getVar hlj = δ.getVar hlj := by
        rw [State.getVar_setVar_ne _ hlb hlj (by decide), hgj1]
      have hstep_common : ∀ y₂ : ℝ, |y₂| < 1 → y₂ + (bv : ℝ) = y₁ →
          evalCmd ExtInterp.empty
            (.seq (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
              (.assign 4 (.binOp .add (.var 4) termOne)))
              (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit 1))
                (.assign 4 ((Term.var 4).sub termOne))))
            (.seq (.ite (.binOp .intEq (.var hlb) (.intLit (-1)))
                (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) (.skip _))
              (.ite (.binOp .intEq (.var hlb) (.intLit 1))
                (.assign (HasType.sub_real (.var hly) (hasType_termOne _)) hly) (.skip _)))
            (δ1.setVar hlb bv) =
            PlotkinFlat.pure ((δ1.setVar hlb bv).setVar hly y₂) →
          ∃ δ', evalCmd ExtInterp.empty sTail hsTail (δ1.setVar hlb bv) = PlotkinFlat.pure δ' ∧
            Inv2 δ' ∧ μ2 δ' < μ2 δ := by
        intro y₂ hy₂_abs hy₂_eq hif2
        set δ2 := (δ1.setVar hlb bv).setVar hly y₂
        set δ3 := (δ2.setVar hlk ((δ.getVar hlk : ℤ) + (δ.getVar hlk : ℤ) + bv)).setVar hlj
          ((δ.getVar hlj : ℤ) - 1)
        refine ⟨δ3, ?_, ?_, ?_⟩
        · have hif_eq : evalCmd ExtInterp.empty sTail hsTail (δ1.setVar hlb bv) =
              evalCmd ExtInterp.empty
                (.seq (.assign 1 (.binOp .add (.binOp .add (.var 1) (.var 1)) (.var 3)))
                  (.assign 2 ((Term.var 2).sub (.intLit 1))))
                (.seq (.assign (.binOp .addInt (.binOp .addInt (.var hlk) (.var hlk)) (.var hlb))
                    hlk)
                  (.assign (HasType.sub_int (.var hlj) (.intLit 1)) hlj)) δ2 := by
            have hite1 : evalCmd ExtInterp.empty (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
                (.assign 4 (.binOp .add (.var 4) termOne)))
                (.ite (.binOp .intEq (.var hlb) (.intLit (-1)))
                  (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly)
                  (.skip binRoundCtx)) (δ1.setVar hlb bv) =
                PlotkinFlat.pure (if bv = -1 then (δ1.setVar hlb bv).setVar hly (y₁ + 1)
                  else δ1.setVar hlb bv) := by
              have eb := evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit (-1))
                (evalTerm_var ExtInterp.empty hlb (δ1.setVar hlb bv))
                (evalTerm_intLit ExtInterp.empty (-1) _)
              rw [hgb] at eb
              by_cases hbm1 : bv = -1
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbm1 h]
                have eb_tt : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit (-1)))
                    (.binOp .intEq (.var hlb) (.intLit (-1))) (δ1.setVar hlb bv) =
                    PlotkinFlat.pure .tt := by simpa [intEqK_def, hbm1] using eb
                refine (evalCmd_ite_tt_pure ExtInterp.empty (.skip binRoundCtx) eb_tt
                  (evalCmd_assign_pure ExtInterp.empty hly
                    (evalTerm_add_real ExtInterp.empty (.var hly) (hasType_termOne _)
                      (evalTerm_var ExtInterp.empty hly _)
                      (evalTerm_termOne ExtInterp.empty _)))).trans ?_
                rw [State.restrictEq_refl, hgy_b]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbm1]
                have eb_ff : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit (-1)))
                    (.binOp .intEq (.var hlb) (.intLit (-1))) (δ1.setVar hlb bv) =
                    PlotkinFlat.pure .ff := by simpa [intEqK_def, hbm1] using eb
                refine (evalCmd_ite_ff_pure ExtInterp.empty
                  (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) eb_ff
                  (evalCmd_skip ExtInterp.empty _)).trans ?_
                rw [State.restrictEq_refl]
            rw [evalCmd_seq_pure ExtInterp.empty hite1] at hif2 ⊢
            exact evalCmd_seq_pure ExtInterp.empty hif2
          rw [hif_eq]
          have hgk2 : δ2.getVar hlk = δ.getVar hlk := by
            rw [State.getVar_setVar_ne _ hly hlk (by decide), hgk_b]
          have hgb2 : δ2.getVar hlb = bv := by
            rw [State.getVar_setVar_ne _ hly hlb (by decide), hgb]
          have hgj2 : δ2.getVar hlj = δ.getVar hlj := by
            rw [State.getVar_setVar_ne _ hly hlj (by decide), hgj_b]
          rw [evalCmd_seq_pure ExtInterp.empty (evalCmd_assign_pure ExtInterp.empty hlk
                (evalTerm_add_int ExtInterp.empty
                  (.binOp .addInt (.var hlk) (.var hlk)) (.var hlb)
                  (evalTerm_add_int ExtInterp.empty (.var hlk) (.var hlk)
                    (evalTerm_var ExtInterp.empty hlk δ2) (evalTerm_var ExtInterp.empty hlk δ2))
                  (evalTerm_var ExtInterp.empty hlb δ2))),
            hgk2, hgb2,
            evalCmd_assign_pure ExtInterp.empty hlj
              (evalTerm_sub_int ExtInterp.empty (.var hlj) (.intLit 1)
                (evalTerm_var ExtInterp.empty hlj _) (evalTerm_intLit ExtInterp.empty 1 _)),
            State.getVar_setVar_ne _ hlk hlj (by decide), hgj2]
        · have hgj3 : δ3.getVar hlj = (δ.getVar hlj : ℤ) - 1 := State.getVar_setVar_self _ hlj _
          have hgk3 : δ3.getVar hlk = (δ.getVar hlk : ℤ) + (δ.getVar hlk : ℤ) + bv := by
            rw [State.getVar_setVar_ne _ hlj hlk (by decide), State.getVar_setVar_self]
          have hgy3 : δ3.getVar hly = y₂ := by
            rw [State.getVar_setVar_ne _ hlj hly (by decide),
              State.getVar_setVar_ne _ hlk hly (by decide), State.getVar_setVar_self]
          refine ⟨by rw [hgj3]; linarith, by rw [hgy3]; exact hy₂_abs, ?_⟩
          rw [hgy3, hgk3, hgj3]
          have hto : (δ.getVar hlj : ℤ).toNat = ((δ.getVar hlj : ℤ) - 1).toNat + 1 := by
            have := hj_ge1; omega
          rw [hto, pow_succ] at hinv
          rw [hinv]
          have hsum : y₂ + (((δ.getVar hlk : ℤ) + (δ.getVar hlk : ℤ) + bv : ℤ) : ℝ) =
              ((δ.getVar hly : ℝ) + ((δ.getVar hlk : ℤ) : ℝ)) * 2 := by
            push_cast; dsimp only [y₁] at hy₂_eq; linarith
          rw [hsum]; ring
        · dsimp only [μ2]
          rw [State.getVar_setVar_self]
          have := hj_ge1; omega
      let hite1T : CmdWellFormed (sig := ExtSig.empty) binRoundCtx
          (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit (-1)))
            (.assign 4 (.binOp .add (.var 4) termOne))) binRoundCtx :=
        .ite (.binOp .intEq (.var hlb) (.intLit (-1)))
          (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) (.skip binRoundCtx)
      let hite2T : CmdWellFormed (sig := ExtSig.empty) binRoundCtx
          (Cmd.ifThen (.binOp .intEq (.var 3) (.intLit 1))
            (.assign 4 ((Term.var 4).sub termOne))) binRoundCtx :=
        .ite (.binOp .intEq (.var hlb) (.intLit 1))
          (.assign (HasType.sub_real (.var hly) (hasType_termOne _)) hly) (.skip binRoundCtx)
      rcases hcases with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc2⟩
      · have hy1_neg : y₁ < 0 := (ercLt_eq_tt_iff _ _).mp hc0
        refine hstep_common (y₁ + 1) (abs_lt.mpr ⟨by linarith [(abs_lt.mp hy1_abs).1], by linarith⟩)
          (by push_cast; ring) ?_
        have eb1 : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit (-1)))
            (.binOp .intEq (.var hlb) (.intLit (-1))) (δ1.setVar hlb (-1)) =
            PlotkinFlat.pure .tt := by
          rw [evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit (-1))
            (evalTerm_var ExtInterp.empty hlb _) (evalTerm_intLit ExtInterp.empty (-1) _), hgb]
          simp [intEqK_def]
        have eb2 : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit 1))
            (.binOp .intEq (.var hlb) (.intLit 1)) ((δ1.setVar hlb (-1)).setVar hly (y₁ + 1)) =
            PlotkinFlat.pure .ff := by
          rw [evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit 1)
            (evalTerm_var ExtInterp.empty hlb _) (evalTerm_intLit ExtInterp.empty 1 _),
            State.getVar_setVar_ne _ hly hlb (by decide), hgb]
          simp [intEqK_def]
        have hif1 := evalCmd_ite_tt_pure ExtInterp.empty (h := hite1T) (.skip binRoundCtx) eb1
          (evalCmd_assign_pure ExtInterp.empty hly
            (evalTerm_add_real ExtInterp.empty (.var hly) (hasType_termOne _)
              (evalTerm_var ExtInterp.empty hly _) (evalTerm_termOne ExtInterp.empty _)))
        rw [State.restrictEq_refl, hgy_b] at hif1
        have hif2 := evalCmd_ite_ff_pure ExtInterp.empty (h := hite2T)
          (.assign (HasType.sub_real (.var hly) (hasType_termOne _)) hly) eb2
          (evalCmd_skip ExtInterp.empty ((δ1.setVar hlb (-1)).setVar hly (y₁ + 1)))
        rw [State.restrictEq_refl] at hif2
        exact (evalCmd_seq_pure ExtInterp.empty hif1).trans hif2
      · have hy1_in : -1 < y₁ ∧ y₁ < 1 := by
          have h12 : ercLt (-1) y₁ = .tt ∧ ercLt y₁ 1 = .tt := by
            cases ha1 : ercLt (-1) y₁ <;> cases ha2 : ercLt y₁ 1 <;>
              simp [ha1, ha2, Kleene.kland_tt_left, Kleene.kland_ff_left, Kleene.kland_ff_right,
                Kleene.kland_uu_uu] at hc1
            exact ⟨rfl, rfl⟩
          exact ⟨(ercLt_eq_tt_iff _ _).mp h12.1, (ercLt_eq_tt_iff _ _).mp h12.2⟩
        refine hstep_common y₁ (abs_lt.mpr hy1_in) (by simp) ?_
        have eb1 : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit (-1)))
            (.binOp .intEq (.var hlb) (.intLit (-1))) (δ1.setVar hlb 0) =
            PlotkinFlat.pure .ff := by
          rw [evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit (-1))
            (evalTerm_var ExtInterp.empty hlb _) (evalTerm_intLit ExtInterp.empty (-1) _), hgb]
          simp [intEqK_def]
        have eb2 : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit 1))
            (.binOp .intEq (.var hlb) (.intLit 1)) (δ1.setVar hlb 0) =
            PlotkinFlat.pure .ff := by
          rw [evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit 1)
            (evalTerm_var ExtInterp.empty hlb _) (evalTerm_intLit ExtInterp.empty 1 _), hgb]
          simp [intEqK_def]
        have hif1 := evalCmd_ite_ff_pure ExtInterp.empty (h := hite1T)
          (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) eb1
          (evalCmd_skip ExtInterp.empty (δ1.setVar hlb 0))
        rw [State.restrictEq_refl] at hif1
        have hif2 := evalCmd_ite_ff_pure ExtInterp.empty (h := hite2T)
          (.assign (HasType.sub_real (.var hly) (hasType_termOne _)) hly) eb2
          (evalCmd_skip ExtInterp.empty (δ1.setVar hlb 0))
        rw [State.restrictEq_refl] at hif2
        refine (evalCmd_seq_pure ExtInterp.empty hif1).trans (hif2.trans ?_)
        rw [← hgy_b, State.setVar_eq_self]
      · have hy1_pos : 0 < y₁ := (ercLt_eq_tt_iff _ _).mp hc2
        refine hstep_common (y₁ - 1) (abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hy1_abs).2]⟩)
          (by push_cast; ring) ?_
        have eb1 : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit (-1)))
            (.binOp .intEq (.var hlb) (.intLit (-1))) (δ1.setVar hlb 1) =
            PlotkinFlat.pure .ff := by
          rw [evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit (-1))
            (evalTerm_var ExtInterp.empty hlb _) (evalTerm_intLit ExtInterp.empty (-1) _), hgb]
          simp [intEqK_def]
        have eb2 : evalTerm ExtInterp.empty (.binOp .intEq (.var 3) (.intLit 1))
            (.binOp .intEq (.var hlb) (.intLit 1)) (δ1.setVar hlb 1) =
            PlotkinFlat.pure .tt := by
          rw [evalTerm_intEq ExtInterp.empty (.var hlb) (.intLit 1)
            (evalTerm_var ExtInterp.empty hlb _) (evalTerm_intLit ExtInterp.empty 1 _), hgb]
          simp [intEqK_def]
        have hif1 := evalCmd_ite_ff_pure ExtInterp.empty (h := hite1T)
          (.assign (.binOp .addReal (.var hly) (hasType_termOne _)) hly) eb1
          (evalCmd_skip ExtInterp.empty (δ1.setVar hlb 1))
        rw [State.restrictEq_refl] at hif1
        have hif2 := evalCmd_ite_tt_pure ExtInterp.empty (h := hite2T) (.skip binRoundCtx) eb2
          (evalCmd_assign_pure ExtInterp.empty hly
            (evalTerm_sub_real ExtInterp.empty (.var hly) (hasType_termOne _)
              (evalTerm_var ExtInterp.empty hly _) (evalTerm_termOne ExtInterp.empty _)))
        rw [State.restrictEq_refl, hgy_b] at hif2
        exact (evalCmd_seq_pure ExtInterp.empty hif1).trans hif2
    -- Combine `hstep_y`, `tB`, and `htail_step`
    have hs2_eval : evalCmd ExtInterp.empty s2 hs2 δ =
        PlotkinFlat.ext (evalCmd ExtInterp.empty sTail hsTail)
          (PlotkinFlat.ext (fun bv ↦ PlotkinFlat.pure (δ1.setVar hlb bv))
            (evalTerm ExtInterp.empty tB htB δ1)) := by
      dsimp only [s2]
      rw [evalCmd_seq_pure ExtInterp.empty hstep_y,
        evalCmd_seq ExtInterp.empty (.assign htB hlb) hsTail δ1,
        evalCmd_assign ExtInterp.empty htB hlb δ1]
    rw [hs2_eval]
    refine ⟨?_, fun δ' hδ' ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨?_, fun γ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨?_, fun γ hγ ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        exact ⟨hch3.1, fun bv _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      · rw [PlotkinFlat.val_mem_ext_iff] at hγ
        rcases hγ with ⟨bv, hbv, hγeq⟩
        have hγ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hγeq)
        subst hγ'
        obtain ⟨δ'', hδ'', _, _⟩ := htail_step bv hbv
        rw [hδ'']; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ'
      rcases hδ' with ⟨γ, hγ, hδeq⟩
      rw [State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hδeq
      subst hδeq
      rw [PlotkinFlat.val_mem_ext_iff] at hγ
      rcases hγ with ⟨δb, hδb, hγ'⟩
      rw [PlotkinFlat.val_mem_ext_iff] at hδb
      rcases hδb with ⟨bv, hbv, hδbeq⟩
      have hδb' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδbeq)
      subst hδb'
      obtain ⟨δ'', hδ'', hinv', hlt'⟩ := htail_step bv hbv
      rw [hδ'', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ'
      subst hγ'
      exact ⟨hinv', hlt'⟩
  have h2_zero : ∀ δ, Inv2 δ → μ2 δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty b2 hb2 δ := by
    intro δ ⟨hj_nn, _, _⟩ hμ htt
    rw [evalTerm_intLe ExtInterp.empty (.intLit 1) (.var hlj)
      (evalTerm_intLit ExtInterp.empty 1 δ) (evalTerm_var ExtInterp.empty hlj δ),
      PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
    set jz : ℤ := δ.getVar hlj
    have hj_nn' : (0 : ℤ) ≤ jz := hj_nn
    have hμ' : jz.toNat = 0 := hμ
    have hj0 : jz = 0 := by omega
    simp [intLeK_def, hj0] at htt
  -- Conclude `a ∈ roundSetSpec args`
  cases a with
  | bot =>
    change Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty (.var 1) hret) _ at ha
    rw [PlotkinFlat.bot_mem_ext_iff] at ha
    rcases ha with hbot | ⟨δ, _, hbot'⟩
    · rw [PlotkinFlat.bot_mem_ext_iff] at hbot
      rcases hbot with hbot1 | ⟨δ₁, hδ₁, hbot2⟩
      · rw [evalCmd_whileLoop ExtInterp.empty hb1 hs1 δ0] at hbot1
        exact absurd hbot1 hloop1.1
      · rw [evalCmd_whileLoop ExtInterp.empty hb2 hs2 δ₁] at hbot2
        exact absurd hbot2 (whileLfp_terminating_invariant (evalTerm ExtInterp.empty b2 hb2)
          (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
            (evalCmd ExtInterp.empty s2 hs2 δ)) Inv2 μ2 h2_guard h2_step h2_zero δ₁
          (hmid δ₁ hδ₁)).1
    · rw [evalTerm_var ExtInterp.empty hlk] at hbot'; simp [PlotkinFlat.mem_pure_iff] at hbot'
  | val k =>
    change Flat.val k ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty (.var 1) hret) _ at ha
    rw [PlotkinFlat.val_mem_ext_iff] at ha
    rcases ha with ⟨δ, hδ, hk⟩
    rw [PlotkinFlat.val_mem_ext_iff] at hδ
    rcases hδ with ⟨δ₁, hδ₁, hδ₂⟩
    rw [evalCmd_whileLoop ExtInterp.empty hb2 hs2 δ₁] at hδ₂
    obtain ⟨⟨hj_nn, hy_lt1, hinv⟩, hff⟩ := (whileLfp_terminating_invariant
      (evalTerm ExtInterp.empty b2 hb2)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs2.exists_append γ))
        (evalCmd ExtInterp.empty s2 hs2 δ)) Inv2 μ2 h2_guard h2_step h2_zero δ₁
      (hmid δ₁ hδ₁)).2 δ hδ₂
    rw [evalTerm_intLe ExtInterp.empty (.intLit 1) (.var hlj)
      (evalTerm_intLit ExtInterp.empty 1 δ) (evalTerm_var ExtInterp.empty hlj δ),
      PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
    set jz : ℤ := δ.getVar hlj
    have hj_nn' : (0 : ℤ) ≤ jz := hj_nn
    have hj0 : jz = 0 := by
      have : ¬ (1 : ℤ) ≤ jz := by by_contra hle; simp [intLeK_def, hle] at hff
      omega
    rw [evalTerm_var ExtInterp.empty hlk, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hk
    subst hk
    rw [hj0] at hinv
    simp only [Int.toNat_zero, pow_zero, mul_one, x₀] at hinv
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hy_lt1 : |δ.getVar hly| < 1)
    exact ⟨δ.getVar hlk, ⟨by rw [hinv]; linarith, by rw [hinv]; linarith⟩, rfl⟩

end Papers.arxiv_1608_05787
