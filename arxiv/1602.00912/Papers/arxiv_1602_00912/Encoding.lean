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

public import Papers.arxiv_1602_00912.Defs
public import Papers.arxiv_1602_00912.ParityGames
public import Papers.arxiv_1602_00912.Determinacy
public import Papers.arxiv_1602_00912.MuCalculus

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Logic.Relation

/-!
# Encoding Modal $\mu$-Calculus Formulas as Alternating Tree Automata

Formalizes the Section 5 automaton construction `A(φ)` (`main.tex:477-562`), its vertex-partition
and edge-relation characterizations, reachability-based priority dominance for root fixpoints, and
one-step parity-game reductions.

## Main definitions

- `MuFormula.findBinder`: computable lookup of the defining fixpoint subformula `φ_p`.
- `formulaPriority`: literal priority assignment `Ω(⟨ψ⟩)` (`main.tex:510-518`).
- `encodeFormula`: alternating tree automaton `A(φ)` (`main.tex:477-518`).

## Main results

- `example_section5_encodeFormula` (`main.tex:523-530`).
- `encodeFormula_acceptanceEdge_iff`, `encodeFormula_acceptanceOwner_zero_iff`,
  `encodeFormula_acceptanceOwner_one_iff` (`main.tex:532-562`).
- `formulaPriority_le_of_reaches_mu`, `formulaPriority_le_of_reaches_nu`: every subformula
  reaching a root fixpoint `η p . ψ` in `A(η p . ψ)` has priority `≤ Ω(⟨η p . ψ⟩)`.
- `player0_wins_step_own`, `player0_wins_step_opp`, `mem_W₀_iff_playerWinsOn`.
- `take_zero_eq`, `take_length_eq`: auxiliary `ωSequence.take` lemmas for conforming play prefixes.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Auxiliary `ωSequence.take` Lemmas -/

theorem take_zero_eq {α : Type*} (s : ωSequence α) : s.take 0 = [] :=
  List.eq_nil_of_length_eq_zero (ωSequence.length_take 0 s)

theorem take_length_eq {α : Type*} (n : ℕ) (s : ωSequence α) : (s.take n).length = n :=
  ωSequence.length_take n s

/-! ### Defining Fixpoint Lookup and Encoding `A(φ)` -/

namespace MuFormula

/-- Computable lookup of the defining fixpoint subformula `φ_p` binding `p` inside `φ`. -/
@[expose] def findBinder {P : Type*} [DecidableEq P] (p : P) : MuFormula P → Option (MuFormula P)
  | .bot | .top | .var _ | .negVar _ => none
  | .or φ₁ φ₂ | .and φ₁ φ₂ => (findBinder p φ₁).orElse fun _ => findBinder p φ₂
  | .box φ | .diamond φ => findBinder p φ
  | .mu q ψ => if q = p then some (.mu q ψ) else findBinder p ψ
  | .nu q ψ => if q = p then some (.nu q ψ) else findBinder p ψ

@[simp] theorem findBinder_bot {P : Type*} [DecidableEq P] (p : P) :
    findBinder p (MuFormula.bot (P := P)) = none := rfl
@[simp] theorem findBinder_top {P : Type*} [DecidableEq P] (p : P) :
    findBinder p (MuFormula.top (P := P)) = none := rfl
@[simp] theorem findBinder_var {P : Type*} [DecidableEq P] (p q : P) :
    findBinder p (MuFormula.var q) = none := rfl
@[simp] theorem findBinder_negVar {P : Type*} [DecidableEq P] (p q : P) :
    findBinder p (MuFormula.negVar q) = none := rfl
@[simp] theorem findBinder_or {P : Type*} [DecidableEq P] (p : P) (φ₁ φ₂ : MuFormula P) :
    findBinder p (.or φ₁ φ₂) = (findBinder p φ₁).orElse fun _ => findBinder p φ₂ := rfl
@[simp] theorem findBinder_and {P : Type*} [DecidableEq P] (p : P) (φ₁ φ₂ : MuFormula P) :
    findBinder p (.and φ₁ φ₂) = (findBinder p φ₁).orElse fun _ => findBinder p φ₂ := rfl
@[simp] theorem findBinder_box {P : Type*} [DecidableEq P] (p : P) (φ : MuFormula P) :
    findBinder p (.box φ) = findBinder p φ := rfl
@[simp] theorem findBinder_diamond {P : Type*} [DecidableEq P] (p : P) (φ : MuFormula P) :
    findBinder p (.diamond φ) = findBinder p φ := rfl
@[simp] theorem findBinder_mu {P : Type*} [DecidableEq P] (p q : P) (ψ : MuFormula P) :
    findBinder p (.mu q ψ) = if q = p then some (.mu q ψ) else findBinder p ψ := rfl
@[simp] theorem findBinder_nu {P : Type*} [DecidableEq P] (p q : P) (ψ : MuFormula P) :
    findBinder p (.nu q ψ) = if q = p then some (.nu q ψ) else findBinder p ψ := rfl

theorem findBinder_spec {P : Type*} [DecidableEq P] {p : P} {φ θ : MuFormula P}
    (h : findBinder p φ = some θ) :
    θ ∈ φ.subformulas ∧ θ.boundVar? = some p := by
  induction φ with
  | bot | top | var _ | negVar _ => simp [findBinder] at h
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [findBinder, Option.orElse] at h
    cases h1 : findBinder p φ₁ with
    | some θ₁ =>
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hm, hb⟩ := ih₁ h1
      exact ⟨by simp [hm], hb⟩
    | none =>
      rw [h1] at h
      obtain ⟨hm, hb⟩ := ih₂ h
      exact ⟨by simp [hm], hb⟩
  | box ψ ih | diamond ψ ih =>
    obtain ⟨hm, hb⟩ := ih h
    exact ⟨by simp [hm], hb⟩
  | mu q ψ ih =>
    simp only [findBinder] at h
    split_ifs at h with hqp
    · subst hqp
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨self_mem_subformulas _, rfl⟩
    · obtain ⟨hm, hb⟩ := ih h
      exact ⟨by simp [hm], hb⟩
  | nu q ψ ih =>
    simp only [findBinder] at h
    split_ifs at h with hqp
    · subst hqp
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨self_mem_subformulas _, rfl⟩
    · obtain ⟨hm, hb⟩ := ih h
      exact ⟨by simp [hm], hb⟩

theorem exists_findBinder_of_mem_boundVars {P : Type*} [DecidableEq P] {p : P} {φ : MuFormula P}
    (hp : p ∈ φ.boundVars) : ∃ θ, findBinder p φ = some θ := by
  induction φ with
  | bot | top | var _ | negVar _ => simp at hp
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [boundVars_or, boundVars_and, Finset.mem_union] at hp
    simp only [findBinder, Option.orElse]
    cases h1 : findBinder p φ₁ with
    | some θ₁ => exact ⟨θ₁, rfl⟩
    | none =>
      rcases hp with h₁ | h₂
      · obtain ⟨θ₁, hθ₁⟩ := ih₁ h₁; rw [h1] at hθ₁; cases hθ₁
      · exact ih₂ h₂
  | box ψ ih | diamond ψ ih => exact ih hp
  | mu q ψ ih =>
    simp only [boundVars_mu, Finset.mem_insert] at hp
    simp only [findBinder]
    split_ifs with hqp
    · exact ⟨.mu q ψ, rfl⟩
    · exact ih (hp.resolve_left (Ne.symm hqp))
  | nu q ψ ih =>
    simp only [boundVars_nu, Finset.mem_insert] at hp
    simp only [findBinder]
    split_ifs with hqp
    · exact ⟨.nu q ψ, rfl⟩
    · exact ih (hp.resolve_left (Ne.symm hqp))

theorem findBinder_eq_some_of_normalForm {P : Type*} [DecidableEq P] {p : P} {φ θ : MuFormula P}
    (hnf : φ.NormalForm) (hmem : θ ∈ φ.subformulas) (hb : θ.boundVar? = some p) :
    findBinder p φ = some θ := by
  have hp : p ∈ φ.boundVars := mem_boundVars_iff_exists_binder.mpr ⟨θ, hmem, hb⟩
  obtain ⟨θ', hθ'⟩ := exists_findBinder_of_mem_boundVars hp
  obtain ⟨hm', hb'⟩ := findBinder_spec hθ'
  have heq : θ' = θ := hnf.uniqueBinder θ' hm' θ hmem p hb' hb
  exact heq ▸ hθ'

theorem findBinder_eq_none_of_notMem_boundVars {P : Type*} [DecidableEq P] {p : P}
    {φ : MuFormula P} (hp : p ∉ φ.boundVars) : findBinder p φ = none := by
  cases h : findBinder p φ with
  | none => rfl
  | some θ =>
    obtain ⟨hm, hb⟩ := findBinder_spec h
    exact absurd (mem_boundVars_iff_exists_binder.mpr ⟨θ, hm, hb⟩) hp

end MuFormula

/-- State type `Q = { ⟨ψ⟩ | ψ ∈ Sub(φ) }` of the alternating tree automaton `A(φ)`. -/
abbrev SubformulaState {P : Type*} [DecidableEq P] (φ : MuFormula P) :=
  { ψ : MuFormula P // ψ ∈ φ.subformulas }

/-- Literal priority assignment `Ω(⟨ψ⟩)` of `A(φ)` (`main.tex:510-518`):
`2⌈α(ψ)/2⌉ - 1` for `ψ ∈ F_μ`, `2⌊α(ψ)/2⌋` for `ψ ∈ F_ν`, and `0` otherwise. -/
@[expose] def formulaPriority {P : Type*} [DecidableEq P] : MuFormula P → ℕ
  | .mu p ψ => 2 * (((MuFormula.mu p ψ).alternationDepth + 1) / 2) - 1
  | .nu p ψ => 2 * ((MuFormula.nu p ψ).alternationDepth / 2)
  | _ => 0

@[simp] theorem formulaPriority_bot {P : Type*} [DecidableEq P] :
    formulaPriority (MuFormula.bot (P := P)) = 0 := rfl
@[simp] theorem formulaPriority_top {P : Type*} [DecidableEq P] :
    formulaPriority (MuFormula.top (P := P)) = 0 := rfl
@[simp] theorem formulaPriority_var {P : Type*} [DecidableEq P] (p : P) :
    formulaPriority (MuFormula.var p) = 0 := rfl
@[simp] theorem formulaPriority_negVar {P : Type*} [DecidableEq P] (p : P) :
    formulaPriority (MuFormula.negVar p) = 0 := rfl
@[simp] theorem formulaPriority_or {P : Type*} [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    formulaPriority (.or φ₁ φ₂) = 0 := rfl
@[simp] theorem formulaPriority_and {P : Type*} [DecidableEq P] (φ₁ φ₂ : MuFormula P) :
    formulaPriority (.and φ₁ φ₂) = 0 := rfl
@[simp] theorem formulaPriority_box {P : Type*} [DecidableEq P] (φ : MuFormula P) :
    formulaPriority (.box φ) = 0 := rfl
@[simp] theorem formulaPriority_diamond {P : Type*} [DecidableEq P] (φ : MuFormula P) :
    formulaPriority (.diamond φ) = 0 := rfl
@[simp] theorem formulaPriority_mu {P : Type*} [DecidableEq P] (p : P) (ψ : MuFormula P) :
    formulaPriority (.mu p ψ) = 2 * (((MuFormula.mu p ψ).alternationDepth + 1) / 2) - 1 := rfl
@[simp] theorem formulaPriority_nu {P : Type*} [DecidableEq P] (p : P) (ψ : MuFormula P) :
    formulaPriority (.nu p ψ) = 2 * ((MuFormula.nu p ψ).alternationDepth / 2) := rfl

theorem odd_formulaPriority_mu {P : Type*} [DecidableEq P] (p : P) (ψ : MuFormula P) :
    Odd (formulaPriority (.mu p ψ)) := by
  have hpos : 0 < (MuFormula.mu p ψ).alternationDepth :=
    MuFormula.alternationDepth_pos_of_isFixpoint rfl
  refine ⟨((MuFormula.mu p ψ).alternationDepth + 1) / 2 - 1, ?_⟩
  simp only [formulaPriority]; omega

theorem even_formulaPriority_nu {P : Type*} [DecidableEq P] (p : P) (ψ : MuFormula P) :
    Even (formulaPriority (.nu p ψ)) := by
  refine ⟨(MuFormula.nu p ψ).alternationDepth / 2, ?_⟩
  simp only [formulaPriority]; omega

theorem formulaPriority_le_alternationDepth {P : Type*} [DecidableEq P] (ψ : MuFormula P) :
    formulaPriority ψ ≤ ψ.alternationDepth := by
  cases ψ with
  | mu p ψ' =>
    have hpos : 0 < (MuFormula.mu p ψ').alternationDepth :=
      MuFormula.alternationDepth_pos_of_isFixpoint rfl
    simp only [formulaPriority]; omega
  | nu p ψ' => simp only [formulaPriority]; omega
  | _ => simp [formulaPriority]

theorem formulaPriority_mu_le_mu {P : Type*} [DecidableEq P] {p₁ p₂ : P} {ψ₁ ψ₂ : MuFormula P}
    (hle : (MuFormula.mu p₁ ψ₁).alternationDepth ≤ (MuFormula.mu p₂ ψ₂).alternationDepth) :
    formulaPriority (.mu p₁ ψ₁) ≤ formulaPriority (.mu p₂ ψ₂) := by
  simp only [formulaPriority]; omega

theorem formulaPriority_nu_le_nu {P : Type*} [DecidableEq P] {p₁ p₂ : P} {ψ₁ ψ₂ : MuFormula P}
    (hle : (MuFormula.nu p₁ ψ₁).alternationDepth ≤ (MuFormula.nu p₂ ψ₂).alternationDepth) :
    formulaPriority (.nu p₁ ψ₁) ≤ formulaPriority (.nu p₂ ψ₂) := by
  simp only [formulaPriority]; omega

theorem formulaPriority_nu_lt_mu {P : Type*} [DecidableEq P] {p₁ p₂ : P} {ψ₁ ψ₂ : MuFormula P}
    (hlt : (MuFormula.nu p₁ ψ₁).alternationDepth + 1 ≤ (MuFormula.mu p₂ ψ₂).alternationDepth) :
    formulaPriority (.nu p₁ ψ₁) < formulaPriority (.mu p₂ ψ₂) := by
  simp only [formulaPriority]; omega

theorem formulaPriority_mu_lt_nu {P : Type*} [DecidableEq P] {p₁ p₂ : P} {ψ₁ ψ₂ : MuFormula P}
    (hlt : (MuFormula.mu p₁ ψ₁).alternationDepth + 1 ≤ (MuFormula.nu p₂ ψ₂).alternationDepth) :
    formulaPriority (.mu p₁ ψ₁) < formulaPriority (.nu p₂ ψ₂) := by
  have hpos : 0 < (MuFormula.mu p₁ ψ₁).alternationDepth :=
    MuFormula.alternationDepth_pos_of_isFixpoint rfl
  simp only [formulaPriority]; omega

/-- Helper for variable transitions in `encodeTransition`. -/
@[expose] def encodeVarTrans {P : Type*} [DecidableEq P] (φ : MuFormula P) (p : P) :
    TransitionCond P (SubformulaState φ) :=
  if p ∈ φ.freeVars then .prop p
  else
    match hb : MuFormula.findBinder p φ with
    | some θ => .state ⟨θ, (MuFormula.findBinder_spec hb).1⟩
    | none => .prop p

theorem encodeVarTrans_of_free {P : Type*} [DecidableEq P] {φ : MuFormula P} {p : P}
    (hf : p ∈ φ.freeVars) : encodeVarTrans φ p = .prop p := by
  simp [encodeVarTrans, hf]

theorem encodeVarTrans_of_binder {P : Type*} [DecidableEq P] {φ θ : MuFormula P} {p : P}
    (hnf : p ∉ φ.freeVars) (hb : MuFormula.findBinder p φ = some θ) :
    encodeVarTrans φ p = .state ⟨θ, (MuFormula.findBinder_spec hb).1⟩ := by
  unfold encodeVarTrans
  simp only [hnf, ↓reduceIte]
  split
  · rename_i θ' h'
    rw [hb, Option.some.injEq] at h'
    subst h'; rfl
  · rename_i h'
    rw [hb] at h'; cases h'

theorem encodeVarTrans_of_none {P : Type*} [DecidableEq P] {φ : MuFormula P} {p : P}
    (hnf : p ∉ φ.freeVars) (hb : MuFormula.findBinder p φ = none) :
    encodeVarTrans φ p = .prop p := by
  unfold encodeVarTrans
  simp only [hnf, ↓reduceIte]
  split
  · rename_i θ' h'; rw [hb] at h'; cases h'
  · rfl

/-- Transition function `δ` of the alternating tree automaton `A(φ)` (`main.tex:487-505`). -/
@[expose] def encodeTransition {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (q : SubformulaState φ) : TransitionCond P (SubformulaState φ) :=
  match hq : q.1 with
  | .bot => .false
  | .top => .true
  | .var p => encodeVarTrans φ p
  | .negVar p => .negProp p
  | .or ψ₁ ψ₂ =>
      have hsub := MuFormula.subformulas_subset_of_mem (hq ▸ q.2)
      .or ⟨ψ₁, hsub (by simp)⟩
        ⟨ψ₂, hsub (by simp)⟩
  | .and ψ₁ ψ₂ =>
      have hsub := MuFormula.subformulas_subset_of_mem (hq ▸ q.2)
      .and ⟨ψ₁, hsub (by simp)⟩
        ⟨ψ₂, hsub (by simp)⟩
  | .box ψ =>
      have hsub := MuFormula.subformulas_subset_of_mem (hq ▸ q.2)
      .box ⟨ψ, hsub (by simp)⟩
  | .diamond ψ =>
      have hsub := MuFormula.subformulas_subset_of_mem (hq ▸ q.2)
      .diamond ⟨ψ, hsub (by simp)⟩
  | .mu _ ψ =>
      have hsub := MuFormula.subformulas_subset_of_mem (hq ▸ q.2)
      .state ⟨ψ, hsub (by simp)⟩
  | .nu _ ψ =>
      have hsub := MuFormula.subformulas_subset_of_mem (hq ▸ q.2)
      .state ⟨ψ, hsub (by simp)⟩

@[simp] theorem encodeTransition_bot {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (h : MuFormula.bot ∈ φ.subformulas) :
    encodeTransition φ ⟨.bot, h⟩ = .false := rfl
@[simp] theorem encodeTransition_top {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (h : MuFormula.top ∈ φ.subformulas) :
    encodeTransition φ ⟨.top, h⟩ = .true := rfl
@[simp] theorem encodeTransition_var {P : Type*} [DecidableEq P] (φ : MuFormula P) (p : P)
    (h : MuFormula.var p ∈ φ.subformulas) :
    encodeTransition φ ⟨.var p, h⟩ = encodeVarTrans φ p := rfl
@[simp] theorem encodeTransition_negVar {P : Type*} [DecidableEq P] (φ : MuFormula P) (p : P)
    (h : MuFormula.negVar p ∈ φ.subformulas) :
    encodeTransition φ ⟨.negVar p, h⟩ = .negProp p := rfl
@[simp] theorem encodeTransition_or {P : Type*} [DecidableEq P] (φ ψ₁ ψ₂ : MuFormula P)
    (h : MuFormula.or ψ₁ ψ₂ ∈ φ.subformulas) :
    encodeTransition φ ⟨.or ψ₁ ψ₂, h⟩ =
      .or ⟨ψ₁, MuFormula.subformulas_subset_of_mem h (by simp)⟩
        ⟨ψ₂, MuFormula.subformulas_subset_of_mem h (by simp)⟩ := rfl
@[simp] theorem encodeTransition_and {P : Type*} [DecidableEq P] (φ ψ₁ ψ₂ : MuFormula P)
    (h : MuFormula.and ψ₁ ψ₂ ∈ φ.subformulas) :
    encodeTransition φ ⟨.and ψ₁ ψ₂, h⟩ =
      .and ⟨ψ₁, MuFormula.subformulas_subset_of_mem h (by simp)⟩
        ⟨ψ₂, MuFormula.subformulas_subset_of_mem h (by simp)⟩ := rfl
@[simp] theorem encodeTransition_box {P : Type*} [DecidableEq P] (φ ψ : MuFormula P)
    (h : MuFormula.box ψ ∈ φ.subformulas) :
    encodeTransition φ ⟨.box ψ, h⟩ =
      .box ⟨ψ, MuFormula.subformulas_subset_of_mem h (by simp)⟩ := rfl
@[simp] theorem encodeTransition_diamond {P : Type*} [DecidableEq P] (φ ψ : MuFormula P)
    (h : MuFormula.diamond ψ ∈ φ.subformulas) :
    encodeTransition φ ⟨.diamond ψ, h⟩ =
      .diamond ⟨ψ, MuFormula.subformulas_subset_of_mem h (by simp)⟩ := rfl
@[simp] theorem encodeTransition_mu {P : Type*} [DecidableEq P] (φ : MuFormula P) (p : P)
    (ψ : MuFormula P) (h : MuFormula.mu p ψ ∈ φ.subformulas) :
    encodeTransition φ ⟨.mu p ψ, h⟩ =
      .state ⟨ψ, MuFormula.subformulas_subset_of_mem h (by simp)⟩ := rfl
@[simp] theorem encodeTransition_nu {P : Type*} [DecidableEq P] (φ : MuFormula P) (p : P)
    (ψ : MuFormula P) (h : MuFormula.nu p ψ ∈ φ.subformulas) :
    encodeTransition φ ⟨.nu p ψ, h⟩ =
      .state ⟨ψ, MuFormula.subformulas_subset_of_mem h (by simp)⟩ := rfl

/-- The alternating tree automaton `A(φ) = (Q, ⟨φ⟩, δ, Ω)` associated with a modal $\mu$-calculus
formula `φ` (`main.tex:477-518`). -/
@[expose, simps] def encodeFormula {P : Type*} [DecidableEq P] (φ : MuFormula P) :
    AlternatingTreeAutomaton P (SubformulaState φ) where
  init := ⟨φ, MuFormula.self_mem_subformulas φ⟩
  trans := encodeTransition φ
  priority q := formulaPriority q.1

theorem encodeFormula_priority_bdd {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (q : SubformulaState φ) :
    (encodeFormula φ).priority q ≤ φ.alternationDepth :=
  (formulaPriority_le_alternationDepth q.1).trans
    (MuFormula.alternationDepth_le_of_mem_subformulas q.2)

/-! ### Section 5 Example and Acceptance-Game Characterization (`main.tex:523-562`) -/

/-- **Section 5 Example** (`main.tex:523-530`): transitions of `A(μ q₀ . q₀ ∨ q₁)`. -/
theorem example_section5_encodeFormula :
    let φ : MuFormula ℕ := .mu 0 (.or (.var 0) (.var 1))
    let q0 : SubformulaState φ := ⟨φ, MuFormula.self_mem_subformulas φ⟩
    let q1 : SubformulaState φ := ⟨.or (.var 0) (.var 1), by simp [φ]⟩
    let qv0 : SubformulaState φ := ⟨.var 0, by simp [φ]⟩
    let qv1 : SubformulaState φ := ⟨.var 1, by simp [φ]⟩
    (encodeFormula φ).trans q0 = .state q1 ∧
    (encodeFormula φ).trans q1 = .or qv0 qv1 ∧
    (encodeFormula φ).trans qv0 = .state q0 ∧
    (encodeFormula φ).trans qv1 = .prop 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact encodeVarTrans_of_binder (φ := .mu 0 (.or (.var 0) (.var 1))) (p := 0) (by decide) rfl
  · exact encodeVarTrans_of_free (φ := .mu 0 (.or (.var 0) (.var 1))) (p := 1) (by decide)

/-- Section 5 edge characterization for `G(A(φ), K)` (`main.tex:553-562`). -/
theorem encodeFormula_acceptanceEdge_iff {P S : Type*} [DecidableEq P]
    (φ : MuFormula P) (K : TransitionSystem P S)
    (q q' : SubformulaState φ) (s s' : S) :
    (encodeFormula φ).acceptanceEdge K (q, s) (q', s') ↔
      ((∀ ψ, q.1 ≠ .box ψ ∧ q.1 ≠ .diamond ψ) ∧
        q' ∈ ((encodeFormula φ).trans q).succList ∧ s' = s) ∨
      ((∃ ψ, q.1 = .box ψ ∨ q.1 = .diamond ψ) ∧
        q' ∈ ((encodeFormula φ).trans q).succList ∧ K.rel s s') := by
  rcases q with ⟨ψ, hψ⟩
  cases ψ with
  | bot | top | negVar _ =>
    simp [AlternatingTreeAutomaton.acceptanceEdge_iff]
  | var p =>
    by_cases hf : p ∈ φ.freeVars
    · simp [AlternatingTreeAutomaton.acceptanceEdge_iff, encodeVarTrans_of_free hf]
    · cases hb : MuFormula.findBinder p φ with
      | none =>
        simp [AlternatingTreeAutomaton.acceptanceEdge_iff, encodeVarTrans_of_none hf hb]
      | some θ =>
        simp [AlternatingTreeAutomaton.acceptanceEdge_iff, encodeVarTrans_of_binder hf hb]
  | or ψ₁ ψ₂ | and ψ₁ ψ₂ | mu _ ψ | nu _ ψ =>
    simp [AlternatingTreeAutomaton.acceptanceEdge_iff]
  | box ψ | diamond ψ =>
    simp [AlternatingTreeAutomaton.acceptanceEdge_iff]

/-- Section 5 Player-0 vertex characterization for `G(A(φ), K)` (`main.tex:532-541`). -/
theorem encodeFormula_acceptanceOwner_zero_iff {P S : Type*} [DecidableEq P]
    {φ : MuFormula P} (_ : φ.NormalForm) (K : TransitionSystem P S)
    (q : SubformulaState φ) (s : S) :
    (encodeFormula φ).acceptanceOwner K (q, s) = .zero ↔
      q.1 = .bot ∨
      (∃ p, q.1 = .var p ∧ p ∈ φ.freeVars ∧ p ∉ K.label s) ∨
      (∃ p, q.1 = .negVar p ∧ p ∈ K.label s) ∨
      (∃ p, q.1 = .var p ∧ p ∉ φ.freeVars) ∨
      q.1.isFixpoint = true ∨
      (∃ ψ₁ ψ₂, q.1 = .or ψ₁ ψ₂) ∨
      (∃ ψ, q.1 = .diamond ψ) := by
  rcases q with ⟨ψ, hψ⟩
  cases ψ with
  | bot => simp [AlternatingTreeAutomaton.acceptanceOwner_eq]
  | top =>
    simp [AlternatingTreeAutomaton.acceptanceOwner_eq]
  | var p =>
    simp only [MuFormula.isFixpoint_var, reduceCtorEq, MuFormula.var.injEq,
      exists_eq_left', false_or]
    by_cases hf : p ∈ φ.freeVars
    · simp only [AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans,
        encodeTransition_var, encodeVarTrans_of_free hf, hf, true_and, not_true_eq_false]
      by_cases hl : p ∈ K.label s <;> simp [hl]
    · have hb : p ∈ φ.boundVars := (MuFormula.var_mem_free_or_bound hψ).resolve_left hf
      obtain ⟨θ, hθ⟩ := MuFormula.exists_findBinder_of_mem_boundVars hb
      simp [AlternatingTreeAutomaton.acceptanceOwner_eq, encodeVarTrans_of_binder hf hθ, hf]
  | negVar p =>
    simp only [encodeFormula_trans, encodeTransition_negVar,
      AlternatingTreeAutomaton.acceptanceOwner_eq, MuFormula.isFixpoint_negVar,
      reduceCtorEq, MuFormula.negVar.injEq, exists_eq_left', false_or]
    by_cases hl : p ∈ K.label s <;> simp [hl]
  | or ψ₁ ψ₂ | diamond ψ =>
    simp [AlternatingTreeAutomaton.acceptanceOwner_eq]
  | and ψ₁ ψ₂ | box ψ =>
    simp [AlternatingTreeAutomaton.acceptanceOwner_eq]
  | mu p ψ | nu p ψ =>
    simp [AlternatingTreeAutomaton.acceptanceOwner_eq]

/-- Section 5 Player-1 vertex characterization for `G(A(φ), K)` (`main.tex:543-551`). -/
theorem encodeFormula_acceptanceOwner_one_iff {P S : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) (K : TransitionSystem P S)
    (q : SubformulaState φ) (s : S) :
    (encodeFormula φ).acceptanceOwner K (q, s) = .one ↔
      q.1 = .top ∨
      (∃ p, q.1 = .var p ∧ p ∈ φ.freeVars ∧ p ∈ K.label s) ∨
      (∃ p, q.1 = .negVar p ∧ p ∉ K.label s) ∨
      (∃ ψ₁ ψ₂, q.1 = .and ψ₁ ψ₂) ∨
      (∃ ψ, q.1 = .box ψ) := by
  have hne : (encodeFormula φ).acceptanceOwner K (q, s) = .one ↔
      ¬ (encodeFormula φ).acceptanceOwner K (q, s) = .zero := by
    cases (encodeFormula φ).acceptanceOwner K (q, s) <;> simp
  rw [hne, encodeFormula_acceptanceOwner_zero_iff hnf]
  rcases q with ⟨ψ, hψ⟩
  cases ψ with
  | bot => simp
  | top | and _ _ | box _ => simp
  | var p | negVar p =>
    simp only [reduceCtorEq, MuFormula.var.injEq, MuFormula.negVar.injEq, exists_eq_left',
      MuFormula.isFixpoint_var, MuFormula.isFixpoint_negVar, false_or]
    tauto
  | or _ _ | diamond _ => simp
  | mu _ _ | nu _ _ => simp

/-! ### Cycle and Reachability Priority Structure in `A(φ)` -/

/-- If `θ ∈ φ.subformulas` has `x` free while `x` is not free in `φ`, then some fixpoint
subformula `η` of `φ` binds `x` and strictly encloses `θ`. -/
theorem exists_enclosing_binder_of_mem_freeVars {P : Type*} [DecidableEq P]
    {φ θ : MuFormula P} {x : P}
    (hθ : θ ∈ φ.subformulas) (hxf : x ∈ θ.freeVars) (hxnf : x ∉ φ.freeVars) :
    ∃ η ∈ φ.subformulas, η.boundVar? = some x ∧ θ ∈ η.subformulas ∧ θ.size < η.size ∧
      ((∃ ψ, η = .mu x ψ ∧ θ ∈ ψ.subformulas) ∨ (∃ ψ, η = .nu x ψ ∧ θ ∈ ψ.subformulas)) := by
  induction φ generalizing θ with
  | bot | top | var _ | negVar _ =>
    simp only [MuFormula.subformulas_bot, MuFormula.subformulas_top, MuFormula.subformulas_var,
      MuFormula.subformulas_negVar, Finset.mem_singleton] at hθ
    subst hθ; exact absurd hxf hxnf
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [MuFormula.freeVars_or, MuFormula.freeVars_and, Finset.mem_union, not_or] at hxnf
    simp only [MuFormula.subformulas_or, MuFormula.subformulas_and, Finset.mem_insert,
      Finset.mem_union] at hθ
    rcases hθ with rfl | h₁ | h₂
    · simp only [MuFormula.freeVars_or, MuFormula.freeVars_and, Finset.mem_union] at hxf
      exact False.elim (hxf.elim hxnf.1 hxnf.2)
    · obtain ⟨η, hη, hb, hθ', hsz, hbody⟩ := ih₁ h₁ hxf hxnf.1
      exact ⟨η, by simp [hη], hb, hθ', hsz, hbody⟩
    · obtain ⟨η, hη, hb, hθ', hsz, hbody⟩ := ih₂ h₂ hxf hxnf.2
      exact ⟨η, by simp [hη], hb, hθ', hsz, hbody⟩
  | box ψ ih | diamond ψ ih =>
    simp only [MuFormula.subformulas_box, MuFormula.subformulas_diamond,
      Finset.mem_insert] at hθ
    rcases hθ with rfl | h'
    · exact absurd hxf hxnf
    · obtain ⟨η, hη, hb, hθ', hsz, hbody⟩ := ih h' hxf hxnf
      exact ⟨η, by simp [hη], hb, hθ', hsz, hbody⟩
  | mu q ψ ih =>
    simp only [MuFormula.subformulas_mu, Finset.mem_insert] at hθ
    rcases hθ with rfl | h'
    · exact absurd hxf hxnf
    · by_cases hxq : x = q
      · subst hxq
        have hsz : θ.size < (MuFormula.mu x ψ).size := by
          have := MuFormula.size_le_of_mem_subformulas h'
          simp; omega
        exact ⟨.mu x ψ, MuFormula.self_mem_subformulas _, rfl,
          by simp [h'], hsz, Or.inl ⟨ψ, rfl, h'⟩⟩
      · have hxnf' : x ∉ ψ.freeVars := fun h => hxnf (by simp [h, hxq])
        obtain ⟨η, hη, hb, hθ', hsz, hbody⟩ := ih h' hxf hxnf'
        exact ⟨η, by simp [hη], hb, hθ', hsz, hbody⟩
  | nu q ψ ih =>
    simp only [MuFormula.subformulas_nu, Finset.mem_insert] at hθ
    rcases hθ with rfl | h'
    · exact absurd hxf hxnf
    · by_cases hxq : x = q
      · subst hxq
        have hsz : θ.size < (MuFormula.nu x ψ).size := by
          have := MuFormula.size_le_of_mem_subformulas h'
          simp; omega
        exact ⟨.nu x ψ, MuFormula.self_mem_subformulas _, rfl,
          by simp [h'], hsz, Or.inr ⟨ψ, rfl, h'⟩⟩
      · have hxnf' : x ∉ ψ.freeVars := fun h => hxnf (by simp [h, hxq])
        obtain ⟨η, hη, hb, hθ', hsz, hbody⟩ := ih h' hxf hxnf'
        exact ⟨η, by simp [hη], hb, hθ', hsz, hbody⟩

/-- If an edge in `encodeFormula φ` leaves `θ.subformulas`, it must jump from `⟨x⟩` with
`x ∈ θ.freeVars` to the unique enclosing fixpoint binder `φ_x` of `x`. -/
theorem exit_edge_of_encodeFormula {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {θ : MuFormula P} (hθ : θ ∈ φ.subformulas)
    {u v : SubformulaState φ} (hu : u.1 ∈ θ.subformulas) (hv : v.1 ∉ θ.subformulas)
    (he : (encodeFormula φ).transEdge u v) :
    ∃ x : P, u.1 = .var x ∧ x ∈ θ.freeVars ∧ x ∉ φ.freeVars ∧
      v.1.boundVar? = some x ∧ θ ∈ v.1.subformulas ∧ θ.size < v.1.size ∧
      ((∃ ψ, v.1 = .mu x ψ ∧ θ ∈ ψ.subformulas) ∨
       (∃ ψ, v.1 = .nu x ψ ∧ θ ∈ ψ.subformulas)) := by
  rcases u with ⟨u₀, hu₀⟩
  rcases v with ⟨v₀, hv₀⟩
  have hstep : (⟨v₀, hv₀⟩ : SubformulaState φ) ∈ ((encodeFormula φ).trans ⟨u₀, hu₀⟩).succList := he
  cases u₀ with
  | bot | top | negVar _ =>
    simp [encodeFormula, encodeTransition] at hstep
  | or a b | and a b =>
    simp only [encodeFormula_trans, encodeTransition_or, encodeTransition_and,
      TransitionCond.succList_or, TransitionCond.succList_and,
      List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq] at hstep
    have hsub := MuFormula.subformulas_subset_of_mem hu
    rcases hstep with rfl | rfl
    · exact absurd (hsub (by simp)) hv
    · exact absurd (hsub (by simp)) hv
  | box a | diamond a | mu _ a | nu _ a =>
    simp only [encodeFormula_trans, encodeTransition_box, encodeTransition_diamond,
      encodeTransition_mu, encodeTransition_nu, TransitionCond.succList_box,
      TransitionCond.succList_diamond, TransitionCond.succList_state,
      List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq] at hstep
    subst hstep
    have hsub := MuFormula.subformulas_subset_of_mem hu
    exact absurd (hsub (by simp)) hv
  | var x =>
    by_cases hxf : x ∈ φ.freeVars
    · simp [encodeVarTrans_of_free hxf] at hstep
    · cases hb : MuFormula.findBinder x φ with
      | none =>
        simp [encodeVarTrans_of_none hxf hb] at hstep
      | some η =>
        have ht : (encodeFormula φ).trans ⟨.var x, hu₀⟩ =
            .state ⟨η, (MuFormula.findBinder_spec hb).1⟩ := encodeVarTrans_of_binder hxf hb
        simp only [ht, TransitionCond.succList_state, List.mem_cons, List.not_mem_nil, or_false,
          Subtype.mk.injEq] at hstep
        subst hstep
        obtain ⟨hη_mem, hη_b⟩ := MuFormula.findBinder_spec hb
        have hxθ : x ∈ θ.freeVars := by
          rcases MuFormula.var_mem_free_or_bound hu with hf | hbd
          · exact hf
          · obtain ⟨η', hη'θ, hη'b⟩ := MuFormula.mem_boundVars_iff_exists_binder.mp hbd
            have hη'φ : η' ∈ φ.subformulas := MuFormula.subformulas_subset_of_mem hθ hη'θ
            have heq : v₀ = η' := hnf.uniqueBinder v₀ hη_mem η' hη'φ x hη_b hη'b
            exact absurd (heq ▸ hη'θ) hv
        obtain ⟨η'', hη''φ, hη''b, hθin, hsz, hbody⟩ :=
          exists_enclosing_binder_of_mem_freeVars hθ hxθ hxf
        have heq : v₀ = η'' := hnf.uniqueBinder v₀ hη_mem η'' hη''φ x hη_b hη''b
        subst heq
        exact ⟨x, rfl, hxθ, hxf, hη_b, hθin, hsz, hbody⟩

/-- Any path in `encodeFormula φ` from `⟨θ⟩` to a state `⟨ρ⟩` outside `θ.subformulas` must exit
through an enclosing fixpoint ancestor `η` binding some free variable of `θ`. -/
theorem exists_exit_ancestor_of_reaches_outside {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {θ ρ : SubformulaState φ} (hρ : ρ.1 ∉ θ.1.subformulas)
    (hreach : Relation.ReflTransGen (encodeFormula φ).transEdge θ ρ) :
    ∃ (x : P) (η : SubformulaState φ),
      x ∈ θ.1.freeVars ∧ η.1.boundVar? = some x ∧
      θ.1 ∈ η.1.subformulas ∧ θ.1.size < η.1.size ∧
      ((∃ ψ, η.1 = .mu x ψ ∧ θ.1 ∈ ψ.subformulas) ∨
       (∃ ψ, η.1 = .nu x ψ ∧ θ.1 ∈ ψ.subformulas)) ∧
      Relation.ReflTransGen (encodeFormula φ).transEdge η ρ := by
  have hgen : ∀ u : SubformulaState φ,
      Relation.ReflTransGen (encodeFormula φ).transEdge u ρ →
      u.1 ∈ θ.1.subformulas →
      ∃ (x : P) (η : SubformulaState φ),
        x ∈ θ.1.freeVars ∧ η.1.boundVar? = some x ∧
        θ.1 ∈ η.1.subformulas ∧ θ.1.size < η.1.size ∧
        ((∃ ψ, η.1 = .mu x ψ ∧ θ.1 ∈ ψ.subformulas) ∨
         (∃ ψ, η.1 = .nu x ψ ∧ θ.1 ∈ ψ.subformulas)) ∧
        Relation.ReflTransGen (encodeFormula φ).transEdge η ρ := by
    intro u hru
    induction hru using Relation.ReflTransGen.head_induction_on with
    | refl => intro h; exact absurd h hρ
    | head he htail ih =>
      rename_i a b
      intro ha
      by_cases hb : b.1 ∈ θ.1.subformulas
      · exact ih hb
      · obtain ⟨x, _, hxf, _, hbb, hθin, hsz, hbody⟩ :=
          exit_edge_of_encodeFormula hnf θ.2 ha hb he
        exact ⟨x, b, hxf, hbb, hθin, hsz, hbody, htail⟩
  exact hgen θ hreach (MuFormula.self_mem_subformulas _)

/-- Key alternation-depth bound on any state reaching a root `μ`-fixpoint in `A(μ p . ψ)`:
every `ν`-subformula on a path back to `⟨μ p . ψ⟩` has strictly smaller alternation depth. -/
theorem alternationDepth_nu_lt_of_reaches_mu {P : Type*} [DecidableEq P]
    {p : P} {ψ : MuFormula P} (hnf : (MuFormula.mu p ψ).NormalForm) :
    ∀ (k : ℕ) (θ : SubformulaState (.mu p ψ)),
      (MuFormula.mu p ψ).size - θ.1.size ≤ k →
      Relation.ReflTransGen (encodeFormula (.mu p ψ)).transEdge θ
        ⟨.mu p ψ, MuFormula.self_mem_subformulas _⟩ →
      θ.1.isNu = true →
      θ.1.alternationDepth + 1 ≤ (MuFormula.mu p ψ).alternationDepth := by
  intro k
  induction k with
  | zero =>
    intro θ hgap _ hnu
    have hθeq : θ.1 = .mu p ψ := by
      have hmem := θ.2
      simp only [MuFormula.subformulas_mu, Finset.mem_insert] at hmem
      rcases hmem with heq | hψ
      · exact heq
      · have := MuFormula.size_le_of_mem_subformulas hψ
        simp only [MuFormula.size_mu] at hgap; omega
    rw [hθeq] at hnu; simp at hnu
  | succ m ih =>
    intro θ hgap hreach hnu
    have hnot : MuFormula.mu p ψ ∉ θ.1.subformulas := by
      intro hmem
      have hle1 := MuFormula.size_le_of_mem_subformulas hmem
      have hθeq : θ.1 = .mu p ψ := by
        have h' := θ.2
        simp only [MuFormula.subformulas_mu, Finset.mem_insert] at h'
        rcases h' with heq | hψ
        · exact heq
        · have := MuFormula.size_le_of_mem_subformulas hψ
          simp only [MuFormula.size_mu] at hle1; omega
      rw [hθeq] at hnu; simp at hnu
    obtain ⟨x, η, hxf, _, _, hsz, hbody, htail⟩ :=
      exists_exit_ancestor_of_reaches_outside hnf hnot hreach
    rcases hθ : θ.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨q', ψ'⟩
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · simp [hθ] at hnu
    · rw [hθ] at hxf hbody
      rcases hbody with ⟨ψx, hηeq, hθψx⟩ | ⟨ψx, hηeq, hθψx⟩
      · have hstep := MuFormula.alternationDepth_succ_le_mu hθψx hxf
        have hle := MuFormula.alternationDepth_le_of_mem_subformulas (hηeq ▸ η.2)
        exact hstep.trans hle
      · have hle1 := MuFormula.alternationDepth_le_of_mem_subformulas
          (show MuFormula.nu q' ψ' ∈ η.1.subformulas by
            rw [hηeq]; simp [hθψx])
        have hgap' : (MuFormula.mu p ψ).size - η.1.size ≤ m := by
          have := MuFormula.size_le_of_mem_subformulas η.2; omega
        have hrec := ih η hgap' htail (by simp [hηeq])
        omega

/-- Dual alternation-depth bound on any state reaching a root `ν`-fixpoint in `A(ν p . ψ)`:
every `μ`-subformula on a path back to `⟨ν p . ψ⟩` has strictly smaller alternation depth. -/
theorem alternationDepth_mu_lt_of_reaches_nu {P : Type*} [DecidableEq P]
    {p : P} {ψ : MuFormula P} (hnf : (MuFormula.nu p ψ).NormalForm) :
    ∀ (k : ℕ) (θ : SubformulaState (.nu p ψ)),
      (MuFormula.nu p ψ).size - θ.1.size ≤ k →
      Relation.ReflTransGen (encodeFormula (.nu p ψ)).transEdge θ
        ⟨.nu p ψ, MuFormula.self_mem_subformulas _⟩ →
      θ.1.isMu = true →
      θ.1.alternationDepth + 1 ≤ (MuFormula.nu p ψ).alternationDepth := by
  intro k
  induction k with
  | zero =>
    intro θ hgap _ hmu
    have hθeq : θ.1 = .nu p ψ := by
      have hmem := θ.2
      simp only [MuFormula.subformulas_nu, Finset.mem_insert] at hmem
      rcases hmem with heq | hψ
      · exact heq
      · have := MuFormula.size_le_of_mem_subformulas hψ
        simp only [MuFormula.size_nu] at hgap; omega
    rw [hθeq] at hmu; simp at hmu
  | succ m ih =>
    intro θ hgap hreach hmu
    have hnot : MuFormula.nu p ψ ∉ θ.1.subformulas := by
      intro hmem
      have hle1 := MuFormula.size_le_of_mem_subformulas hmem
      have hθeq : θ.1 = .nu p ψ := by
        have h' := θ.2
        simp only [MuFormula.subformulas_nu, Finset.mem_insert] at h'
        rcases h' with heq | hψ
        · exact heq
        · have := MuFormula.size_le_of_mem_subformulas hψ
          simp only [MuFormula.size_nu] at hle1; omega
      rw [hθeq] at hmu; simp at hmu
    obtain ⟨x, η, hxf, _, _, hsz, hbody, htail⟩ :=
      exists_exit_ancestor_of_reaches_outside hnf hnot hreach
    rcases hθ : θ.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨q', ψ'⟩ | _
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · simp [hθ] at hmu
    · rw [hθ] at hxf hbody
      rcases hbody with ⟨ψx, hηeq, hθψx⟩ | ⟨ψx, hηeq, hθψx⟩
      · have hle1 := MuFormula.alternationDepth_le_of_mem_subformulas
          (show MuFormula.mu q' ψ' ∈ η.1.subformulas by
            rw [hηeq]; simp [hθψx])
        have hgap' : (MuFormula.nu p ψ).size - η.1.size ≤ m := by
          have := MuFormula.size_le_of_mem_subformulas η.2; omega
        have hrec := ih η hgap' htail (by simp [hηeq])
        omega
      · have hstep := MuFormula.alternationDepth_succ_le_nu hθψx hxf
        have hle := MuFormula.alternationDepth_le_of_mem_subformulas (hηeq ▸ η.2)
        exact hstep.trans hle
    · simp [hθ] at hmu

/-- Every state in `A(μ p . ψ)` that can reach `⟨μ p . ψ⟩` has priority `≤ Ω(⟨μ p . ψ⟩)`. -/
theorem formulaPriority_le_of_reaches_mu {P : Type*} [DecidableEq P]
    {p : P} {ψ : MuFormula P} (hnf : (MuFormula.mu p ψ).NormalForm)
    (θ : SubformulaState (.mu p ψ))
    (hreach : Relation.ReflTransGen (encodeFormula (.mu p ψ)).transEdge θ
      ⟨.mu p ψ, MuFormula.self_mem_subformulas _⟩) :
    formulaPriority θ.1 ≤ formulaPriority (.mu p ψ) := by
  rcases hθ : θ.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨q', ψ'⟩ | ⟨q', ψ'⟩
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · exact formulaPriority_mu_le_mu
      (MuFormula.alternationDepth_le_of_mem_subformulas (hθ ▸ θ.2))
  · have hlt := alternationDepth_nu_lt_of_reaches_mu hnf _ θ le_rfl hreach
      (by simp [hθ])
    rw [hθ] at hlt
    exact Nat.le_of_lt (formulaPriority_nu_lt_mu hlt)

/-- Every state in `A(ν p . ψ)` that can reach `⟨ν p . ψ⟩` has priority `≤ Ω(⟨ν p . ψ⟩)`. -/
theorem formulaPriority_le_of_reaches_nu {P : Type*} [DecidableEq P]
    {p : P} {ψ : MuFormula P} (hnf : (MuFormula.nu p ψ).NormalForm)
    (θ : SubformulaState (.nu p ψ))
    (hreach : Relation.ReflTransGen (encodeFormula (.nu p ψ)).transEdge θ
      ⟨.nu p ψ, MuFormula.self_mem_subformulas _⟩) :
    formulaPriority θ.1 ≤ formulaPriority (.nu p ψ) := by
  rcases hθ : θ.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨q', ψ'⟩ | ⟨q', ψ'⟩
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · simp [formulaPriority]
  · have hlt := alternationDepth_mu_lt_of_reaches_nu hnf _ θ le_rfl hreach
      (by simp [hθ])
    rw [hθ] at hlt
    exact Nat.le_of_lt (formulaPriority_mu_lt_nu hlt)
  · exact formulaPriority_nu_le_nu
      (MuFormula.alternationDepth_le_of_mem_subformulas (hθ ▸ θ.2))

/-! ### One-Step Parity Game Lemmas and Winning-Region Equivalence -/

/-- One-step characterization of `PlayerWinsOn` from a Player-0 vertex `v₀`. -/
theorem player0_wins_step_own {V : Type*} (G : ParityGame V) {d : ℕ}
    (hbdd : ∀ v, G.priority v ≤ d) (v₀ : V) (hown : G.arena.owner v₀ = .zero) :
    PlayerWinsOn G.toGame .zero {v₀} ↔
      ∃ w, G.arena.edge v₀ w ∧ PlayerWinsOn G.toGame .zero {w} := by
  classical
  constructor
  · intro hwin
    rw [playerWinsOn_iff_memoryless_of_bdd G hbdd] at hwin
    obtain ⟨m, hmW⟩ := hwin
    have hnd : ¬ G.arena.IsDeadEnd v₀ := by
      intro hd
      let π : Play G.toGame.arena := Play.finite [v₀] (by simp) (fun i hi => by simp at hi)
        (by simpa using hd)
      have hw := hmW.2 π rfl (fun i hi => by simp at hi)
      change G.arena.owner v₀ = .one at hw
      rw [hown] at hw; cases hw
    obtain ⟨w, hmw, he⟩ := hmW.1 [] v₀ ⟨rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
      hown hnd
    refine ⟨w, he, _, residual_winning_strategy hmW (hist := [v₀]) (v' := w) ?_⟩
    refine ⟨rfl, fun i hi => ?_, fun i hi _ => ?_⟩
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact he
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using hmw
  · rintro ⟨w, he, f, hfW⟩
    let f' : Strategy V := fun hist u =>
      match hist with
      | [] => if u = v₀ then some w else none
      | _ :: rest => f rest u
    refine ⟨f', ?_, ?_⟩
    · intro hist u hp ho hnd
      cases hist with
      | nil =>
        have hu : u = v₀ := hp.1
        subst u
        exact ⟨w, by simp [f'], he⟩
      | cons a rest =>
        have h0 : a = v₀ := hp.1
        subst a
        have hc0 : f' [] v₀ = some ((rest ++ [u])[0]'(by simp)) := by
          have := hp.2.2 0 (by simp) (by simpa using hown)
          simpa using this
        have h1 : (rest ++ [u])[0]'(by simp) = w := by
          simp only [f', ↓reduceIte, Option.some.injEq] at hc0
          exact hc0.symm
        have hpre : IsConformPrefix G.toGame.arena .zero f {w} rest u := by
          refine ⟨h1, fun i hi => ?_, fun i hi hoi => ?_⟩
          · exact hp.2.1 (i + 1) (by simpa using hi)
          · have := hp.2.2 (i + 1) (by simpa using hi) (by simpa using hoi)
            simpa [f'] using this
        exact hfW.1 rest u hpre ho hnd
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        cases verts with
        | nil => exact absurd rfl hne
        | cons a rest =>
          have ha : a = v₀ := hst
          subst a
          cases rest with
          | nil =>
            exact absurd he (by simpa using hdead w)
          | cons b tl =>
            have hb : b = w := by
              have hc0 := hc 0 (by simp) (by simpa using hown)
              simp only [List.take_zero, List.getElem_cons_zero, List.getElem_cons_succ, f',
                ↓reduceIte, Option.some.injEq] at hc0
              exact hc0.symm
            subst b
            let π' : Play G.toGame.arena := Play.finite (w :: tl) (by simp)
              (fun i hi => hstep (i + 1) (by simpa using hi))
              (by simpa using hdead)
            have hc' : IsConformPlay G.toGame.arena .zero f π' := fun i hi hoi => by
              have := hc (i + 1) (by simpa using hi) (by simpa using hoi)
              simpa [f'] using this
            have hwin' := hfW.2 π' rfl hc'
            simpa [π'] using hwin'
      | infinite seq hstep =>
        have h0 : seq 0 = v₀ := hst
        have h1 : seq 1 = w := by
          have hc0 := hc 0 (by simpa [h0] using hown)
          rw [take_zero_eq, h0] at hc0
          simp only [f', ↓reduceIte, Option.some.injEq] at hc0
          exact hc0.symm
        let π' : Play G.toGame.arena := Play.infinite (seq.drop 1) (fun i => by
          rw [drop_get_eq, drop_get_eq]; exact hstep (i + 1))
        have hst' : π'.start ∈ ({w} : Set V) := by
          change (seq.drop 1) 0 = w
          rw [drop_get_eq, Nat.zero_add]; exact h1
        have hc' : IsConformPlay G.toGame.arena .zero f π' := fun i hoi => by
          have hdrop : ∀ m, (seq.drop 1) m = seq (m + 1) := fun m => rfl
          have hoi' : G.toGame.arena.owner (seq (i + 1)) = .zero := by simpa only [hdrop] using hoi
          have hc1 := hc (i + 1) hoi'
          have htake : seq.take (i + 1) = seq 0 :: (seq.drop 1).take i := by
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              cases j with
              | zero => simp
              | succ k => simp [Nat.add_comm]
          rw [htake] at hc1
          change f ((seq.drop 1).take i) ((seq.drop 1) i) = some ((seq.drop 1) (i + 1))
          rw [hdrop i, hdrop (i + 1)]
          exact hc1
        have hwin' := hfW.2 π' hst' hc'
        change seq ∈ MaxParityWin G.priority
        rw [← maxParityWin_drop_iff G.priority seq 1]
        exact hwin'

/-- One-step characterization of `PlayerWinsOn` from a Player-1 vertex `v₀`. -/
theorem player0_wins_step_opp {V : Type*} (G : ParityGame V)
    (v₀ : V) (hown : G.arena.owner v₀ = .one) :
    PlayerWinsOn G.toGame .zero {v₀} ↔
      ∀ w, G.arena.edge v₀ w → PlayerWinsOn G.toGame .zero {w} := by
  constructor
  · intro hwin w he
    obtain ⟨f, hfW⟩ := hwin
    refine ⟨_, residual_winning_strategy hfW (hist := [v₀]) (v' := w) ?_⟩
    refine ⟨rfl, fun i hi => ?_, fun i hi ho => ?_⟩
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact he
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      change G.arena.owner v₀ = .zero at ho
      rw [hown] at ho; cases ho
  · intro hall
    classical
    let stratOf : ∀ w, G.arena.edge v₀ w → Strategy V := fun w he => (hall w he).choose
    have hstrat_spec : ∀ w (he : G.arena.edge v₀ w),
        IsWinningStrategyOn G.toGame .zero (stratOf w he) {w} :=
      fun w he => (hall w he).choose_spec
    let f' : Strategy V := fun hist u =>
      match hist with
      | [] => none
      | _ :: rest =>
        match rest with
        | [] => if he : G.arena.edge v₀ u then stratOf u he [] u else none
        | w :: tl => if he : G.arena.edge v₀ w then stratOf w he (w :: tl) u else none
    refine ⟨f', ?_, ?_⟩
    · intro hist u hp ho hnd
      cases hist with
      | nil =>
        have hu : u = v₀ := hp.1
        subst u; simp only [ParityGame.toGame_arena] at ho; rw [hown] at ho; cases ho
      | cons a rest =>
        have ha : a = v₀ := hp.1
        subst a
        cases rest with
        | nil =>
          have he : G.arena.edge v₀ u := by simpa using hp.2.1 0 (by simp)
          obtain ⟨x, hx, hex⟩ := (hstrat_spec u he).1 [] u
            ⟨rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩ ho hnd
          exact ⟨x, by simp [f', he, hx], hex⟩
        | cons w tl =>
          have he : G.arena.edge v₀ w := by simpa using hp.2.1 0 (by simp)
          have hpre : IsConformPrefix G.toGame.arena .zero (stratOf w he) {w} (w :: tl) u := by
            refine ⟨rfl, fun i hi => ?_, fun i hi hoi => ?_⟩
            · exact hp.2.1 (i + 1) (by simpa using hi)
            · have := hp.2.2 (i + 1) (by simpa using hi) (by simpa using hoi)
              cases i with
              | zero => simpa [f', he] using this
              | succ k => simpa [f', he] using this
          obtain ⟨x, hx, hex⟩ := (hstrat_spec w he).1 (w :: tl) u hpre ho hnd
          exact ⟨x, by simp [f', he, hx], hex⟩
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        cases verts with
        | nil => exact absurd rfl hne
        | cons a rest =>
          have ha : a = v₀ := hst
          subst a
          cases rest with
          | nil => simpa using hown
          | cons w tl =>
            have he : G.arena.edge v₀ w := by simpa using hstep 0 (by simp)
            let π' : Play G.toGame.arena := Play.finite (w :: tl) (by simp)
              (fun i hi => hstep (i + 1) (by simpa using hi)) (by simpa using hdead)
            have hc' : IsConformPlay G.toGame.arena .zero (stratOf w he) π' := fun i hi hoi => by
              have hci := hc (i + 1) (by simpa using hi) (by simpa using hoi)
              cases i with
              | zero => simpa [f', he] using hci
              | succ k => simpa [f', he] using hci
            have hwin' := (hstrat_spec w he).2 π' rfl hc'
            simpa [π'] using hwin'
      | infinite seq hstep =>
        have h0 : seq 0 = v₀ := hst
        have he : G.arena.edge v₀ (seq 1) := h0 ▸ hstep 0
        let π' : Play G.toGame.arena := Play.infinite (seq.drop 1) (fun i => by
          rw [drop_get_eq, drop_get_eq]; exact hstep (i + 1))
        have hst' : π'.start ∈ ({seq 1} : Set V) := by
          change (seq.drop 1) 0 = seq 1; rw [drop_get_eq, Nat.zero_add]
        have hc' : IsConformPlay G.toGame.arena .zero (stratOf (seq 1) he) π' := fun i hoi => by
          have hdrop : ∀ m, (seq.drop 1) m = seq (m + 1) := fun m => rfl
          have hoi' : G.toGame.arena.owner (seq (i + 1)) = .zero := by simpa only [hdrop] using hoi
          have hci := hc (i + 1) hoi'
          have htake : seq.take (i + 1) = v₀ :: (seq.drop 1).take i := by
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              cases j with
              | zero => simp [h0]
              | succ k => simp [Nat.add_comm]
          rw [htake] at hci
          change stratOf (seq 1) he ((seq.drop 1).take i) ((seq.drop 1) i) =
            some ((seq.drop 1) (i + 1))
          rw [hdrop i, hdrop (i + 1)]
          cases i with
          | zero =>
            rw [take_zero_eq] at hci ⊢
            simpa [f', he] using hci
          | succ k =>
            have htake2 : (seq.drop 1).take (k + 1) =
                seq 1 :: ((seq.drop 1).take (k + 1)).tail := by
              cases htk : (seq.drop 1).take (k + 1) with
              | nil =>
                have := congrArg List.length htk
                simp at this
              | cons b bs =>
                have hb : b = seq 1 := by
                  have h0' : ((seq.drop 1).take (k + 1))[0]'(by simp) = seq 1 := by
                    rw [take_getElem_eq, drop_get_eq, Nat.zero_add]
                  simpa [htk] using h0'
                subst b; rfl
            rw [htake2] at hci ⊢
            simpa [f', he] using hci
        have hwin' := (hstrat_spec (seq 1) he).2 π' hst' hc'
        change seq ∈ MaxParityWin G.priority
        rw [← maxParityWin_drop_iff G.priority seq 1]
        exact hwin'

/-- From a positional determinacy partition `(W₀, W₁)`, `v ∈ W₀` iff Player 0 wins from `{v}`. -/
theorem mem_W₀_iff_playerWinsOn {V : Type*} (G : ParityGame V) {W₀ W₁ : Set V}
    (hunion : W₀ ∪ W₁ = Set.univ)
    (h0 : PlayerWinsMemorylessOn G.toGame .zero W₀)
    (h1 : PlayerWinsMemorylessOn G.toGame .one W₁) (v : V) :
    v ∈ W₀ ↔ PlayerWinsOn G.toGame .zero {v} := by
  obtain ⟨m₀, hm₀S, hm₀W⟩ := h0
  obtain ⟨m₁, hm₁S, hm₁W⟩ := h1
  constructor
  · intro hv
    refine playerWinsOn_of_memoryless ⟨m₀, fun hist u hp ho hnd => hm₀S hist u ?_ ho hnd,
      fun π hst hc => hm₀W π (by have h0' : π.start = v := hst; rw [h0']; exact hv) hc⟩
    have h0' : (hist ++ [u])[0]'(by simp) = v := hp.1
    exact ⟨by rw [h0']; exact hv, hp.2.1, hp.2.2⟩
  · intro hwin
    have hmem : v ∈ W₀ ∪ W₁ := by rw [hunion]; trivial
    rcases hmem with hv0 | hv1
    · exact hv0
    · have h1w : PlayerWinsOn G.toGame .one {v} :=
        playerWinsOn_of_memoryless ⟨m₁, fun hist u hp ho hnd => hm₁S hist u ?_ ho hnd,
          fun π hst hc => hm₁W π (by have h0' : π.start = v := hst; rw [h0']; exact hv1) hc⟩
      · exact absurd h1w (fun h => not_both_playerWinsOn hwin h)
      · have h0' : (hist ++ [u])[0]'(by simp) = v := hp.1
        exact ⟨by rw [h0']; exact hv1, hp.2.1, hp.2.2⟩

end Papers.arxiv_1602_00912
