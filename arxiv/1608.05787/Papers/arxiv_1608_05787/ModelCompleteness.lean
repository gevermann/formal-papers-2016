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

public import Papers.arxiv_1608_05787.SpecDecidability

import PaperLib.ModelTheory.Algebra.IsRealClosed.QuantifierElimination
import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.OMinimality.DyadicModelCompleteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model Completeness of `T_0` (`Theorem 6.2(b)`)

Formalizes **Theorem 6.2(b)** (`t:Eike`, `lmcs_final.tex` lines 2473–2474, 2494–2536):
the first-order theory `T_0` of the three-sorted structure `S_0` admits elimination of quantifiers
up to a single block (by choice either existential or universal) ranging exclusively over integers
(`ℤ`).

## Proof architecture

1. **Syntactic normal-form predicates**: `SpecFormula.IsQF` (quantifier-free),
   `SpecFormula.IsExistsIntBlock` (`∃ z₁ ... ∃ z_m : ℤ, θ` with `θ.IsQF`), and
   `SpecFormula.IsForallIntBlock` (`∀ z₁ ... ∀ z_m : ℤ, θ` with `θ.IsQF`), closed under
   alpha-renaming, QF conjunction, disjunction, and negation duality.
2. **Finite Kleene-variable elimination**: eliminates free Kleene variables by finite 3-way
   case splitting (`ff`, `uu`, `tt`), reducing to formulas with no free Kleene variables.
3. **Model completeness of `(ℝ, 2^ℤ)` + real quantifier elimination**: compiles via `compileSpec0`
   into `Language.orderedRingUnary.Formula (Fin N)`, invokes `dyadicRCFTheory_isModelComplete` to
   obtain an existential formula `E`, eliminates positive and negative occurrences of `2^ℤ` from
   the quantifier-free matrix using `∃ z : ℤ, t = 2^z` and `∃ z : ℤ, t ≤ 0 ∨ 2^z < t < 2 · 2^z`,
   commutes `∃ y : ℝ` past `∃ z̄ : ℤ`, eliminates all real quantifiers via Tarski–Seidenberg
   (`Theory.hasQuantifierElimination_RCF`), and translates the resulting QF ordered-ring formula
   back into `L_0` under a single outer block of integer quantifiers.

## Main declarations

- `Papers.arxiv_1608_05787.SpecFormula.IsQF`,
  `Papers.arxiv_1608_05787.SpecFormula.IsExistsIntBlock`,
  `Papers.arxiv_1608_05787.SpecFormula.IsForallIntBlock`
- `Papers.arxiv_1608_05787.specFormula0_model_complete_exists`,
  `Papers.arxiv_1608_05787.specFormula0_model_complete_forall`,
  `Papers.arxiv_1608_05787.specFormula0_model_complete`
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring
open PaperLib.ModelTheory.OMinimality

/-! ### 1. Quantifier-Free, Existential-Int-Block, and Universal-Int-Block Predicates -/

section NormalForms

/-- Syntactic quantifier-free predicate on `SpecFormula sig`. -/
inductive SpecFormula.IsQF {sig : ExtSig} : SpecFormula sig → Prop
  | kleeneEq (t₁ t₂) : SpecFormula.IsQF (.kleeneEq t₁ t₂)
  | intEq (t₁ t₂) : SpecFormula.IsQF (.intEq t₁ t₂)
  | intLe (t₁ t₂) : SpecFormula.IsQF (.intLe t₁ t₂)
  | divMult (k t) : SpecFormula.IsQF (.divMult k t)
  | realEq (t₁ t₂) : SpecFormula.IsQF (.realEq t₁ t₂)
  | realLt (t₁ t₂) : SpecFormula.IsQF (.realLt t₁ t₂)
  | graphF (f args y) : SpecFormula.IsQF (.graphF f args y)
  | graphG (g args y) : SpecFormula.IsQF (.graphG g args y)
  | not {φ} : SpecFormula.IsQF φ → SpecFormula.IsQF (.not φ)
  | and {φ ψ} : SpecFormula.IsQF φ → SpecFormula.IsQF ψ → SpecFormula.IsQF (.and φ ψ)

theorem SpecFormula.IsQF.truth {sig : ExtSig} : (SpecFormula.truth : SpecFormula sig).IsQF :=
  .intEq .zero .zero

theorem SpecFormula.IsQF.falsum {sig : ExtSig} : (SpecFormula.falsum : SpecFormula sig).IsQF :=
  .not .truth

theorem SpecFormula.IsQF.or {sig : ExtSig} {φ ψ : SpecFormula sig}
    (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ.or ψ).IsQF :=
  .not (.and (.not hφ) (.not hψ))

theorem SpecFormula.IsQF.imp {sig : ExtSig} {φ ψ : SpecFormula sig}
    (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ.imp ψ).IsQF :=
  SpecFormula.IsQF.or (.not hφ) hψ

theorem SpecFormula.IsQF.realLe {sig : ExtSig} (t₁ t₂ : SpecRealTerm) :
    (SpecFormula.realLe t₁ t₂ : SpecFormula sig).IsQF :=
  .not (.realLt t₂ t₁)

/-- Single outer block of existential integer quantifiers (`∃ z₁ ... ∃ z_m : ℤ, θ`) over a
quantifier-free matrix `θ`. -/
inductive SpecFormula.IsExistsIntBlock {sig : ExtSig} : SpecFormula sig → Prop
  | of_isQF {φ} : φ.IsQF → SpecFormula.IsExistsIntBlock φ
  | existsInt (k : ℕ) {φ} :
      SpecFormula.IsExistsIntBlock φ → SpecFormula.IsExistsIntBlock (.existsInt k φ)

/-- Single outer block of universal integer quantifiers (`∀ z₁ ... ∀ z_m : ℤ, θ`) over a
quantifier-free matrix `θ`. -/
inductive SpecFormula.IsForallIntBlock {sig : ExtSig} : SpecFormula sig → Prop
  | of_isQF {φ} : φ.IsQF → SpecFormula.IsForallIntBlock φ
  | forallInt (k : ℕ) {φ} :
      SpecFormula.IsForallIntBlock φ → SpecFormula.IsForallIntBlock (.forallInt k φ)

/-- Depth-indexed existential integer block, used for induction under alpha-renaming. -/
private inductive IsExistsIntBlockN : ℕ → SpecFormula ExtSig.empty → Prop
  | zero {φ} : φ.IsQF → IsExistsIntBlockN 0 φ
  | succ {n} (k : ℕ) {φ} : IsExistsIntBlockN n φ → IsExistsIntBlockN (n + 1) (.existsInt k φ)

private lemma isExistsIntBlock_of_N {n : ℕ} {φ : SpecFormula ExtSig.empty}
    (h : IsExistsIntBlockN n φ) : φ.IsExistsIntBlock := by
  induction h with
  | zero hqf => exact .of_isQF hqf
  | succ k _ ih => exact .existsInt k ih

private lemma exists_N_of_isExistsIntBlock {φ : SpecFormula ExtSig.empty}
    (h : φ.IsExistsIntBlock) : ∃ n : ℕ, IsExistsIntBlockN n φ := by
  induction h with
  | of_isQF hqf => exact ⟨0, .zero hqf⟩
  | existsInt k _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ k hn⟩

/-- Pushes outer negation through an existential integer block to obtain a universal integer
block. -/
theorem pushNot_isExistsIntBlock {sig : ExtSig} (I : ExtInterp sig) {ψ : SpecFormula sig}
    (hψ : ψ.IsExistsIntBlock) :
    ∃ χ : SpecFormula sig, χ.IsForallIntBlock ∧
      ∀ ρ : SpecEnv, χ.eval I ρ ↔ ¬ ψ.eval I ρ := by
  induction hψ with
  | of_isQF h =>
    exact ⟨.not _, .of_isQF (.not h), fun _ ↦ Iff.rfl⟩
  | existsInt k _ ih =>
    obtain ⟨χ, hχ, hev⟩ := ih
    refine ⟨.forallInt k χ, .forallInt k hχ, fun ρ ↦ ?_⟩
    simp only [SpecFormula.eval_forallInt, SpecFormula.eval_existsInt, not_exists, hev]

mutual
/-- Renames integer variable `old` to `new` inside a `SpecIntTerm`. -/
def SpecIntTerm.renameInt (old new : ℕ) : SpecIntTerm → SpecIntTerm
  | .var k => .var (if k = old then new else k)
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (t₁.renameInt old new) (t₂.renameInt old new)
  | .sub t₁ t₂ => .sub (t₁.renameInt old new) (t₂.renameInt old new)
  | .neg t => .neg (t.renameInt old new)
  | .floorLog2Abs r => .floorLog2Abs (r.renameInt old new)

/-- Renames integer variable `old` to `new` inside a `SpecRealTerm`. -/
def SpecRealTerm.renameInt (old new : ℕ) : SpecRealTerm → SpecRealTerm
  | .var k => .var k
  | .zero => .zero
  | .one => .one
  | .add r₁ r₂ => .add (r₁.renameInt old new) (r₂.renameInt old new)
  | .sub r₁ r₂ => .sub (r₁.renameInt old new) (r₂.renameInt old new)
  | .mul r₁ r₂ => .mul (r₁.renameInt old new) (r₂.renameInt old new)
  | .neg r => .neg (r.renameInt old new)
  | .iota t => .iota (t.renameInt old new)
end

mutual
private def SpecIntTerm.intBound : SpecIntTerm → ℕ
  | .var k => k + 1
  | .zero | .one => 0
  | .add t₁ t₂ | .sub t₁ t₂ => max t₁.intBound t₂.intBound
  | .neg t => t.intBound
  | .floorLog2Abs r => r.intBound

private def SpecRealTerm.intBound : SpecRealTerm → ℕ
  | .var _ | .zero | .one => 0
  | .add r₁ r₂ | .sub r₁ r₂ | .mul r₁ r₂ => max r₁.intBound r₂.intBound
  | .neg r => r.intBound
  | .iota t => t.intBound
end

mutual
private lemma freeIntVars_lt_intBound_int :
    ∀ (t : SpecIntTerm), ∀ k ∈ t.freeVars.1, k < t.intBound
  | .var j, k, hk => by
    simp only [SpecIntTerm.freeVars_var, List.mem_singleton] at hk; subst hk
    simp [SpecIntTerm.intBound]
  | .zero, k, hk | .one, k, hk => by simp [SpecIntTerm.freeVars_zero,
    SpecIntTerm.freeVars_one] at hk
  | .add t₁ t₂, k, hk | .sub t₁ t₂, k, hk => by
    simp only [SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, List.mem_append,
      SpecIntTerm.intBound] at hk ⊢
    exact hk.elim
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_int t₁ k h) (le_max_left _ _))
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_int t₂ k h) (le_max_right _ _))
  | .neg t, k, hk => freeIntVars_lt_intBound_int t k hk
  | .floorLog2Abs r, k, hk => freeIntVars_lt_intBound_real r k hk

private lemma freeIntVars_lt_intBound_real :
    ∀ (r : SpecRealTerm), ∀ k ∈ r.freeVars.1, k < r.intBound
  | .var _, k, hk | .zero, k, hk | .one, k, hk => by simp [SpecRealTerm.freeVars_var,
    SpecRealTerm.freeVars_zero, SpecRealTerm.freeVars_one] at hk
  | .add r₁ r₂, k, hk | .sub r₁ r₂, k, hk | .mul r₁ r₂, k, hk => by
    simp only [SpecRealTerm.freeVars_add, SpecRealTerm.freeVars_sub, SpecRealTerm.freeVars_mul,
      List.mem_append,
      SpecRealTerm.intBound] at hk ⊢
    exact hk.elim
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_real r₁ k h) (le_max_left _ _))
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_real r₂ k h) (le_max_right _ _))
  | .neg r, k, hk => freeIntVars_lt_intBound_real r k hk
  | .iota t, k, hk => freeIntVars_lt_intBound_int t k hk
end

private lemma freeIntVars_lt_intBound_mutual :
    (∀ t : SpecIntTerm, ∀ k ∈ t.freeVars.1, k < t.intBound) ∧
    (∀ r : SpecRealTerm, ∀ k ∈ r.freeVars.1, k < r.intBound) :=
  ⟨freeIntVars_lt_intBound_int, freeIntVars_lt_intBound_real⟩

mutual
private lemma renameInt_eval_int (old new : ℕ) (ρ : SpecEnv) :
    ∀ t : SpecIntTerm,
      (t.renameInt old new).eval ρ = t.eval (ρ.setInt old (ρ.intVar new))
  | .var k => by
    simp only [SpecIntTerm.renameInt]
    by_cases hk : k = old
    · subst hk; simp
    · simp [hk]
  | .zero | .one => rfl
  | .add t₁ t₂ => by
    simp [SpecIntTerm.renameInt, renameInt_eval_int old new ρ t₁, renameInt_eval_int old new ρ t₂]
  | .sub t₁ t₂ => by
    simp [SpecIntTerm.renameInt, renameInt_eval_int old new ρ t₁, renameInt_eval_int old new ρ t₂]
  | .neg t => by simp [SpecIntTerm.renameInt, renameInt_eval_int old new ρ t]
  | .floorLog2Abs r => by simp [SpecIntTerm.renameInt, renameInt_eval_real old new ρ r]

private lemma renameInt_eval_real (old new : ℕ) (ρ : SpecEnv) :
    ∀ r : SpecRealTerm,
      (r.renameInt old new).eval ρ = r.eval (ρ.setInt old (ρ.intVar new))
  | .var _ | .zero | .one => rfl
  | .add r₁ r₂ => by
    simp [SpecRealTerm.renameInt, renameInt_eval_real old new ρ r₁,
      renameInt_eval_real old new ρ r₂]
  | .sub r₁ r₂ => by
    simp [SpecRealTerm.renameInt, renameInt_eval_real old new ρ r₁,
      renameInt_eval_real old new ρ r₂]
  | .mul r₁ r₂ => by
    simp [SpecRealTerm.renameInt, renameInt_eval_real old new ρ r₁,
      renameInt_eval_real old new ρ r₂]
  | .neg r => by simp [SpecRealTerm.renameInt, renameInt_eval_real old new ρ r]
  | .iota t => by simp [SpecRealTerm.renameInt, renameInt_eval_int old new ρ t]
end

private lemma renameInt_eval_mutual (old new : ℕ) (ρ : SpecEnv) :
    (∀ t : SpecIntTerm,
      (t.renameInt old new).eval ρ = t.eval (ρ.setInt old (ρ.intVar new))) ∧
    (∀ r : SpecRealTerm,
      (r.renameInt old new).eval ρ = r.eval (ρ.setInt old (ρ.intVar new))) :=
  ⟨renameInt_eval_int old new ρ, renameInt_eval_real old new ρ⟩

/-- Renames free occurrences of integer variable `old` to `new` in a `SpecFormula ExtSig.empty`. -/
def SpecFormula.renameInt0 (old new : ℕ) : SpecFormula ExtSig.empty → SpecFormula ExtSig.empty
  | .kleeneEq t₁ t₂ => .kleeneEq t₁ t₂
  | .intEq t₁ t₂ => .intEq (t₁.renameInt old new) (t₂.renameInt old new)
  | .intLe t₁ t₂ => .intLe (t₁.renameInt old new) (t₂.renameInt old new)
  | .divMult k t => .divMult k (t.renameInt old new)
  | .realEq r₁ r₂ => .realEq (r₁.renameInt old new) (r₂.renameInt old new)
  | .realLt r₁ r₂ => .realLt (r₁.renameInt old new) (r₂.renameInt old new)
  | .graphF f _ _ => Fin.elim0 f
  | .graphG g _ _ => Fin.elim0 g
  | .not φ => .not (φ.renameInt0 old new)
  | .and φ ψ => .and (φ.renameInt0 old new) (ψ.renameInt0 old new)
  | .existsKleene k φ => .existsKleene k (φ.renameInt0 old new)
  | .existsInt k φ =>
      if k = old then .existsInt k φ else .existsInt k (φ.renameInt0 old new)
  | .existsReal k φ => .existsReal k (φ.renameInt0 old new)

private lemma renameInt0_isQF {old new : ℕ} {φ : SpecFormula ExtSig.empty} (h : φ.IsQF) :
    (φ.renameInt0 old new).IsQF := by
  induction h with
  | kleeneEq => exact .kleeneEq _ _
  | intEq => exact .intEq _ _
  | intLe => exact .intLe _ _
  | divMult => exact .divMult _ _
  | realEq => exact .realEq _ _
  | realLt => exact .realLt _ _
  | graphF f => exact Fin.elim0 f
  | graphG g => exact Fin.elim0 g
  | not _ ih => exact .not ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂

private lemma renameInt0_eval_of_isQF {old new : ℕ} {φ : SpecFormula ExtSig.empty} (h : φ.IsQF)
    (ρ : SpecEnv) :
    (φ.renameInt0 old new).eval ExtInterp.empty ρ ↔
      φ.eval ExtInterp.empty (ρ.setInt old (ρ.intVar new)) := by
  induction h with
  | kleeneEq =>
    exact SpecFormula.eval_congr_of_freeVars (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ _ ↦ rfl)
  | intEq | intLe | divMult =>
    simp [SpecFormula.renameInt0, (renameInt_eval_mutual old new ρ).1]
  | realEq | realLt =>
    simp [SpecFormula.renameInt0, (renameInt_eval_mutual old new ρ).2]
  | graphF f => exact Fin.elim0 f
  | graphG g => exact Fin.elim0 g
  | not _ ih => simp [SpecFormula.renameInt0, ih]
  | and _ _ ih₁ ih₂ => simp [SpecFormula.renameInt0, ih₁, ih₂]

/-- Strict upper bound on all integer variable indices (free or bound) in `φ`. -/
private def SpecFormula.allIntBound0 : SpecFormula ExtSig.empty → ℕ
  | .kleeneEq _ _ => 0
  | .intEq t₁ t₂ | .intLe t₁ t₂ => max t₁.intBound t₂.intBound
  | .divMult _ t => t.intBound
  | .realEq r₁ r₂ | .realLt r₁ r₂ => max r₁.intBound r₂.intBound
  | .graphF f _ _ => Fin.elim0 f
  | .graphG g _ _ => Fin.elim0 g
  | .not φ => φ.allIntBound0
  | .and φ ψ => max φ.allIntBound0 ψ.allIntBound0
  | .existsKleene _ φ | .existsReal _ φ => φ.allIntBound0
  | .existsInt k φ => max (k + 1) φ.allIntBound0

private lemma freeIntVars_lt_allIntBound0 (φ : SpecFormula ExtSig.empty) :
    ∀ k ∈ φ.freeVars.1, k < φ.allIntBound0 := by
  induction φ with
  | kleeneEq => intro k hk; simp [SpecFormula.freeVars_kleeneEq] at hk
  | intEq t₁ t₂ | intLe t₁ t₂ =>
    intro k hk
    simp only [SpecFormula.freeVars_intEq, SpecFormula.freeVars_intLe, List.mem_append,
      SpecFormula.allIntBound0] at hk ⊢
    exact hk.elim
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_mutual.1 t₁ k h) (le_max_left _ _))
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_mutual.1 t₂ k h) (le_max_right _ _))
  | divMult _ t => exact freeIntVars_lt_intBound_mutual.1 t
  | realEq r₁ r₂ | realLt r₁ r₂ =>
    intro k hk
    simp only [SpecFormula.freeVars_realEq, SpecFormula.freeVars_realLt, List.mem_append,
      SpecFormula.allIntBound0] at hk ⊢
    exact hk.elim
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_mutual.2 r₁ k h) (le_max_left _ _))
      (fun h ↦ lt_of_lt_of_le (freeIntVars_lt_intBound_mutual.2 r₂ k h) (le_max_right _ _))
  | graphF f => exact Fin.elim0 f
  | graphG g => exact Fin.elim0 g
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ =>
    intro k hk
    simp only [SpecFormula.freeVars_and, List.mem_append, SpecFormula.allIntBound0] at hk ⊢
    exact hk.elim (fun h ↦ lt_of_lt_of_le (ih₁ k h) (le_max_left _ _))
      (fun h ↦ lt_of_lt_of_le (ih₂ k h) (le_max_right _ _))
  | existsKleene _ _ ih | existsReal _ _ ih => exact ih
  | existsInt j _ ih =>
    intro k hk
    have hmem := (mem_removeVar_iff.mp hk).1
    exact lt_of_lt_of_le (ih k hmem) (le_max_right _ _)

private lemma renameInt0_isExistsIntBlockN {n old new : ℕ} {φ : SpecFormula ExtSig.empty}
    (hφ : IsExistsIntBlockN n φ) (hnew : φ.allIntBound0 ≤ new) :
    IsExistsIntBlockN n (φ.renameInt0 old new) ∧
      ∀ ρ : SpecEnv,
        (φ.renameInt0 old new).eval ExtInterp.empty ρ ↔
          φ.eval ExtInterp.empty (ρ.setInt old (ρ.intVar new)) := by
  induction hφ with
  | zero h =>
    exact ⟨.zero (renameInt0_isQF h), renameInt0_eval_of_isQF h⟩
  | @succ n k body hbody ih =>
    have hk_lt : k < new := by simp only [SpecFormula.allIntBound0] at hnew; omega
    have hnew_body : body.allIntBound0 ≤ new := le_trans (le_max_right (k + 1) _) hnew
    obtain ⟨ih_blk, ih_ev⟩ := ih hnew_body
    by_cases hko : k = old
    · subst hko
      refine ⟨by simpa [SpecFormula.renameInt0] using IsExistsIntBlockN.succ k hbody, fun ρ ↦ ?_⟩
      simp only [SpecFormula.renameInt0, ↓reduceIte]
      refine exists_congr fun z ↦ ?_
      have heq : (ρ.setInt k (ρ.intVar new)).setInt k z = ρ.setInt k z := by
        cases ρ; simp [SpecEnv.setInt_def]
      rw [heq]
    · refine ⟨by simpa [SpecFormula.renameInt0, hko] using IsExistsIntBlockN.succ k ih_blk,
        fun ρ ↦ ?_⟩
      simp only [SpecFormula.renameInt0, hko, ↓reduceIte]
      refine exists_congr fun z ↦ ?_
      rw [ih_ev (ρ.setInt k z)]
      have hkn : new ≠ k := ne_of_gt hk_lt
      have hupd : (ρ.setInt k z).intVar new = ρ.intVar new := by
        simp [Function.update_of_ne hkn]
      have hcomm : (ρ.setInt k z).setInt old (ρ.intVar new) =
          (ρ.setInt old (ρ.intVar new)).setInt k z := by
        cases ρ; simp [SpecEnv.setInt_def, Function.update_comm hko]
      rw [hupd, hcomm]

private lemma eval_setInt_fresh_setInt {body : SpecFormula ExtSig.empty} {fresh k : ℕ}
    (hb_ne : ∀ j ∈ body.freeVars.1, j ≠ fresh) (ρ : SpecEnv) (z : ℤ) :
    body.eval ExtInterp.empty ((ρ.setInt fresh z).setInt k z) ↔
      body.eval ExtInterp.empty (ρ.setInt k z) :=
  SpecFormula.eval_congr_of_freeVars (fun j hj ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, Function.update_of_ne (hb_ne j hj)])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma existsIntBlockN_and_qf_left :
    ∀ (n : ℕ) {α ψ : SpecFormula ExtSig.empty},
      α.IsQF → IsExistsIntBlockN n ψ →
      ∃ χ : SpecFormula ExtSig.empty, IsExistsIntBlockN n χ ∧
        ∀ ρ : SpecEnv, χ.eval ExtInterp.empty ρ ↔
          α.eval ExtInterp.empty ρ ∧ ψ.eval ExtInterp.empty ρ
  | 0, α, ψ, hα, .zero hψ => ⟨.and α ψ, .zero (.and hα hψ), fun _ ↦ Iff.rfl⟩
  | n + 1, α, _, hα, @IsExistsIntBlockN.succ _ k body hbody => by
    let fresh := max α.allIntBound0 body.allIntBound0
    have hfb : body.allIntBound0 ≤ fresh := le_max_right _ _
    have hα_ne : ∀ j ∈ α.freeVars.1, j ≠ fresh := fun j hj ↦
      ne_of_lt (lt_of_lt_of_le (freeIntVars_lt_allIntBound0 α j hj) (le_max_left _ _))
    have hb_ne : ∀ j ∈ body.freeVars.1, j ≠ fresh := fun j hj ↦
      ne_of_lt (lt_of_lt_of_le (freeIntVars_lt_allIntBound0 body j hj) hfb)
    obtain ⟨hbody'_n, hbody'_ev⟩ := renameInt0_isExistsIntBlockN (old := k) (new := fresh) hbody hfb
    obtain ⟨χ, hχ_n, hχ_ev⟩ := existsIntBlockN_and_qf_left n hα hbody'_n
    refine ⟨.existsInt fresh χ, .succ fresh hχ_n, fun ρ ↦ ?_⟩
    simp only [SpecFormula.eval_existsInt, hχ_ev, hbody'_ev, SpecEnv.setInt_intVar,
      Function.update_self]
    have hα_fr : ∀ z : ℤ, α.eval ExtInterp.empty (ρ.setInt fresh z) ↔ α.eval ExtInterp.empty ρ :=
      fun z ↦ SpecFormula.eval_congr_of_freeVars
        (fun j hj ↦ by simp [Function.update_of_ne (hα_ne j hj)]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hb_fr : ∀ z : ℤ, body.eval ExtInterp.empty ((ρ.setInt fresh z).setInt k z) ↔
        body.eval ExtInterp.empty (ρ.setInt k z) := eval_setInt_fresh_setInt hb_ne ρ
    simp only [hα_fr, hb_fr, exists_and_left]

private lemma existsIntBlockN_or_right :
    ∀ (n₂ : ℕ) {ψ₁ ψ₂ : SpecFormula ExtSig.empty},
      ψ₁.IsQF → IsExistsIntBlockN n₂ ψ₂ →
      ∃ χ : SpecFormula ExtSig.empty, IsExistsIntBlockN n₂ χ ∧
        ∀ ρ : SpecEnv, χ.eval ExtInterp.empty ρ ↔
          ψ₁.eval ExtInterp.empty ρ ∨ ψ₂.eval ExtInterp.empty ρ
  | 0, ψ₁, ψ₂, h₁, .zero h₂ => ⟨ψ₁.or ψ₂, .zero (h₁.or h₂), fun ρ ↦ SpecFormula.eval_or _ _ _ _⟩
  | n₂ + 1, ψ₁, _, h₁, @IsExistsIntBlockN.succ _ k body hbody => by
    let fresh := max ψ₁.allIntBound0 body.allIntBound0
    have hfb : body.allIntBound0 ≤ fresh := le_max_right _ _
    have h₁_ne : ∀ j ∈ ψ₁.freeVars.1, j ≠ fresh := fun j hj ↦
      ne_of_lt (lt_of_lt_of_le (freeIntVars_lt_allIntBound0 ψ₁ j hj) (le_max_left _ _))
    have hb_ne : ∀ j ∈ body.freeVars.1, j ≠ fresh := fun j hj ↦
      ne_of_lt (lt_of_lt_of_le (freeIntVars_lt_allIntBound0 body j hj) hfb)
    obtain ⟨hbody'_n, hbody'_ev⟩ := renameInt0_isExistsIntBlockN (old := k) (new := fresh) hbody hfb
    obtain ⟨χ, hχ_n, hχ_ev⟩ := existsIntBlockN_or_right n₂ h₁ hbody'_n
    refine ⟨.existsInt fresh χ, .succ fresh hχ_n, fun ρ ↦ ?_⟩
    simp only [SpecFormula.eval_existsInt, hχ_ev, hbody'_ev, SpecEnv.setInt_intVar,
      Function.update_self]
    have h₁_fr : ∀ z : ℤ, ψ₁.eval ExtInterp.empty (ρ.setInt fresh z) ↔ ψ₁.eval ExtInterp.empty ρ :=
      fun z ↦ SpecFormula.eval_congr_of_freeVars
        (fun j hj ↦ by simp [Function.update_of_ne (h₁_ne j hj)]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hb_fr : ∀ z : ℤ, body.eval ExtInterp.empty ((ρ.setInt fresh z).setInt k z) ↔
        body.eval ExtInterp.empty (ρ.setInt k z) := eval_setInt_fresh_setInt hb_ne ρ
    simp only [h₁_fr, hb_fr, exists_or, exists_const]

private lemma existsIntBlockN_or :
    ∀ (n₁ : ℕ) {n₂ : ℕ} {ψ₁ ψ₂ : SpecFormula ExtSig.empty},
      IsExistsIntBlockN n₁ ψ₁ → IsExistsIntBlockN n₂ ψ₂ →
      ∃ χ : SpecFormula ExtSig.empty, IsExistsIntBlockN (n₁ + n₂) χ ∧
        ∀ ρ : SpecEnv, χ.eval ExtInterp.empty ρ ↔
          ψ₁.eval ExtInterp.empty ρ ∨ ψ₂.eval ExtInterp.empty ρ
  | 0, n₂, ψ₁, ψ₂, .zero h₁, h₂ => by
    simpa only [zero_add] using existsIntBlockN_or_right n₂ h₁ h₂
  | n₁ + 1, n₂, _, ψ₂, @IsExistsIntBlockN.succ _ k body hbody, h₂ => by
    let fresh := max ψ₂.allIntBound0 body.allIntBound0
    have hfb : body.allIntBound0 ≤ fresh := le_max_right _ _
    have h₂_ne : ∀ j ∈ ψ₂.freeVars.1, j ≠ fresh := fun j hj ↦
      ne_of_lt (lt_of_lt_of_le (freeIntVars_lt_allIntBound0 ψ₂ j hj) (le_max_left _ _))
    have hb_ne : ∀ j ∈ body.freeVars.1, j ≠ fresh := fun j hj ↦
      ne_of_lt (lt_of_lt_of_le (freeIntVars_lt_allIntBound0 body j hj) hfb)
    obtain ⟨hbody'_n, hbody'_ev⟩ := renameInt0_isExistsIntBlockN (old := k) (new := fresh) hbody hfb
    obtain ⟨χ, hχ_n, hχ_ev⟩ := existsIntBlockN_or n₁ hbody'_n h₂
    refine ⟨.existsInt fresh χ,
      by simpa only [Nat.succ_add] using IsExistsIntBlockN.succ fresh hχ_n, fun ρ ↦ ?_⟩
    simp only [SpecFormula.eval_existsInt, hχ_ev, hbody'_ev, SpecEnv.setInt_intVar,
      Function.update_self]
    have h₂_fr : ∀ z : ℤ, ψ₂.eval ExtInterp.empty (ρ.setInt fresh z) ↔ ψ₂.eval ExtInterp.empty ρ :=
      fun z ↦ SpecFormula.eval_congr_of_freeVars
        (fun j hj ↦ by simp [Function.update_of_ne (h₂_ne j hj)]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hb_fr : ∀ z : ℤ, body.eval ExtInterp.empty ((ρ.setInt fresh z).setInt k z) ↔
        body.eval ExtInterp.empty (ρ.setInt k z) := eval_setInt_fresh_setInt hb_ne ρ
    simp only [h₂_fr, hb_fr, exists_or, exists_const]

private lemma existsIntBlock_and_qf_left {α ψ : SpecFormula ExtSig.empty}
    (hα : α.IsQF) (hψ : ψ.IsExistsIntBlock) :
    ∃ χ : SpecFormula ExtSig.empty, χ.IsExistsIntBlock ∧
      ∀ ρ : SpecEnv, χ.eval ExtInterp.empty ρ ↔
        α.eval ExtInterp.empty ρ ∧ ψ.eval ExtInterp.empty ρ := by
  obtain ⟨n, hn⟩ := exists_N_of_isExistsIntBlock hψ
  obtain ⟨χ, hχ, hev⟩ := existsIntBlockN_and_qf_left n hα hn
  exact ⟨χ, isExistsIntBlock_of_N hχ, hev⟩

private lemma existsIntBlock_or {ψ₁ ψ₂ : SpecFormula ExtSig.empty}
    (h₁ : ψ₁.IsExistsIntBlock) (h₂ : ψ₂.IsExistsIntBlock) :
    ∃ χ : SpecFormula ExtSig.empty, χ.IsExistsIntBlock ∧
      ∀ ρ : SpecEnv, χ.eval ExtInterp.empty ρ ↔
        ψ₁.eval ExtInterp.empty ρ ∨ ψ₂.eval ExtInterp.empty ρ := by
  obtain ⟨n₁, hn₁⟩ := exists_N_of_isExistsIntBlock h₁
  obtain ⟨n₂, hn₂⟩ := exists_N_of_isExistsIntBlock h₂
  obtain ⟨χ, hχ, hev⟩ := existsIntBlockN_or n₁ hn₁ hn₂
  exact ⟨χ, isExistsIntBlock_of_N hχ, hev⟩

end NormalForms

/-! ### 2. Finite Kleene-Variable Elimination -/

section KleeneElim

/-- Substitutes a Kleene constant `c` for variable `k` in a `SpecKleeneTerm`. -/
def SpecKleeneTerm.substKleene (k : ℕ) (c : Kleene) : SpecKleeneTerm → SpecKleeneTerm
  | .var j => if j = k then .ofKleene c else .var j
  | .ff => .ff
  | .uu => .uu
  | .tt => .tt
  | .kneg t => .kneg (t.substKleene k c)
  | .kland t₁ t₂ => .kland (t₁.substKleene k c) (t₂.substKleene k c)
  | .klor t₁ t₂ => .klor (t₁.substKleene k c) (t₂.substKleene k c)

private lemma eval_substKleene_term (k : ℕ) (c : Kleene) (ρ : SpecEnv) (t : SpecKleeneTerm) :
    (t.substKleene k c).eval ρ = t.eval (ρ.setKleene k c) := by
  induction t with
  | var j =>
    simp only [SpecKleeneTerm.substKleene]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  | ff | uu | tt => rfl
  | kneg _ ih => simp [SpecKleeneTerm.substKleene, ih]
  | kland _ _ ih₁ ih₂ | klor _ _ ih₁ ih₂ => simp [SpecKleeneTerm.substKleene, ih₁, ih₂]

private lemma freeVars_substKleene_term (k : ℕ) (c : Kleene) (t : SpecKleeneTerm) :
    ∀ j ∈ (t.substKleene k c).freeVars, j ∈ t.freeVars ∧ j ≠ k := by
  induction t with
  | var m =>
    intro j hj
    by_cases hmk : m = k
    · subst hmk; cases c <;> simp [SpecKleeneTerm.substKleene, SpecKleeneTerm.ofKleene_ff,
      SpecKleeneTerm.ofKleene_uu, SpecKleeneTerm.ofKleene_tt,
        SpecKleeneTerm.freeVars_ff, SpecKleeneTerm.freeVars_uu,
          SpecKleeneTerm.freeVars_tt] at hj
    · simp only [SpecKleeneTerm.substKleene, hmk, ↓reduceIte, SpecKleeneTerm.freeVars_var,
      List.mem_singleton] at hj ⊢
      exact ⟨hj, hj ▸ hmk⟩
  | ff | uu | tt =>
    intro j hj
    simp [SpecKleeneTerm.substKleene, SpecKleeneTerm.freeVars_ff, SpecKleeneTerm.freeVars_uu,
      SpecKleeneTerm.freeVars_tt] at hj
  | kneg _ ih => exact ih
  | kland _ _ ih₁ ih₂ | klor _ _ ih₁ ih₂ =>
    intro j hj
    simp only [SpecKleeneTerm.substKleene, SpecKleeneTerm.freeVars_kland,
      SpecKleeneTerm.freeVars_klor, List.mem_append] at hj ⊢
    rcases hj with h | h
    · exact ⟨Or.inl (ih₁ j h).1, (ih₁ j h).2⟩
    · exact ⟨Or.inr (ih₂ j h).1, (ih₂ j h).2⟩

/-- Substitutes a Kleene constant `c` for free occurrences of Kleene variable `k`. -/
def SpecFormula.substKleene0 (k : ℕ) (c : Kleene) :
    SpecFormula ExtSig.empty → SpecFormula ExtSig.empty
  | .kleeneEq t₁ t₂ => .kleeneEq (t₁.substKleene k c) (t₂.substKleene k c)
  | .intEq t₁ t₂ => .intEq t₁ t₂
  | .intLe t₁ t₂ => .intLe t₁ t₂
  | .divMult m t => .divMult m t
  | .realEq r₁ r₂ => .realEq r₁ r₂
  | .realLt r₁ r₂ => .realLt r₁ r₂
  | .graphF f _ _ => Fin.elim0 f
  | .graphG g _ _ => Fin.elim0 g
  | .not φ => .not (φ.substKleene0 k c)
  | .and φ ψ => .and (φ.substKleene0 k c) (ψ.substKleene0 k c)
  | .existsKleene j φ =>
      if j = k then .existsKleene j φ else .existsKleene j (φ.substKleene0 k c)
  | .existsInt j φ => .existsInt j (φ.substKleene0 k c)
  | .existsReal j φ => .existsReal j (φ.substKleene0 k c)

private lemma eval_substKleene0 (k : ℕ) (c : Kleene) (φ : SpecFormula ExtSig.empty) :
    ∀ ρ : SpecEnv,
      (φ.substKleene0 k c).eval ExtInterp.empty ρ ↔
        φ.eval ExtInterp.empty (ρ.setKleene k c) := by
  induction φ with
  | kleeneEq t₁ t₂ =>
    intro ρ; simp [SpecFormula.substKleene0, eval_substKleene_term]
  | intEq | intLe | divMult | realEq | realLt =>
    intro ρ
    exact SpecFormula.eval_congr_of_freeVars (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ h ↦ by cases h)
  | graphF f => exact Fin.elim0 f
  | graphG g => exact Fin.elim0 g
  | not _ ih => intro ρ; simp [SpecFormula.substKleene0, ih ρ]
  | and _ _ ih₁ ih₂ => intro ρ; simp [SpecFormula.substKleene0, ih₁ ρ, ih₂ ρ]
  | existsKleene j body ih =>
    intro ρ
    by_cases hjk : j = k
    · subst hjk
      simp only [SpecFormula.substKleene0, ↓reduceIte]
      refine exists_congr fun b ↦ ?_
      have heq : (ρ.setKleene j c).setKleene j b = ρ.setKleene j b := by
        cases ρ; simp [SpecEnv.setKleene_def]
      rw [heq]
    · simp only [SpecFormula.substKleene0, hjk, ↓reduceIte]
      refine exists_congr fun b ↦ ?_
      rw [ih (ρ.setKleene j b)]
      have hcomm : (ρ.setKleene j b).setKleene k c = (ρ.setKleene k c).setKleene j b := by
        cases ρ; simp [SpecEnv.setKleene_def, Function.update_comm hjk]
      rw [hcomm]
  | existsInt j _ ih =>
    intro ρ
    simp only [SpecFormula.substKleene0]
    refine exists_congr fun z ↦ ?_
    rw [ih (ρ.setInt j z)]
    have hcomm : (ρ.setInt j z).setKleene k c = (ρ.setKleene k c).setInt j z := by
      cases ρ; rfl
    rw [hcomm]
  | existsReal j _ ih =>
    intro ρ
    simp only [SpecFormula.substKleene0]
    refine exists_congr fun r ↦ ?_
    rw [ih (ρ.setReal j r)]
    have hcomm : (ρ.setReal j r).setKleene k c = (ρ.setKleene k c).setReal j r := by
      cases ρ; rfl
    rw [hcomm]

private lemma freeKleeneVars_substKleene0 (k : ℕ) (c : Kleene) (φ : SpecFormula ExtSig.empty) :
    ∀ j ∈ (φ.substKleene0 k c).freeVars.2.2, j ∈ φ.freeVars.2.2 ∧ j ≠ k := by
  induction φ with
  | kleeneEq t₁ t₂ =>
    intro j hj
    simp only [SpecFormula.substKleene0, SpecFormula.freeVars_kleeneEq, List.mem_append] at hj ⊢
    rcases hj with h | h
    · exact ⟨Or.inl (freeVars_substKleene_term k c t₁ j h).1,
        (freeVars_substKleene_term k c t₁ j h).2⟩
    · exact ⟨Or.inr (freeVars_substKleene_term k c t₂ j h).1,
        (freeVars_substKleene_term k c t₂ j h).2⟩
  | intEq | intLe | divMult | realEq | realLt =>
    intro j hj
    simp [SpecFormula.substKleene0, SpecFormula.freeVars_intEq, SpecFormula.freeVars_intLe,
      SpecFormula.freeVars_divMult, SpecFormula.freeVars_realEq, SpecFormula.freeVars_realLt] at hj
  | graphF f => exact Fin.elim0 f
  | graphG g => exact Fin.elim0 g
  | not _ ih | existsInt _ _ ih | existsReal _ _ ih => exact ih
  | and _ _ ih₁ ih₂ =>
    intro j hj
    simp only [SpecFormula.substKleene0, SpecFormula.freeVars_and, List.mem_append] at hj ⊢
    rcases hj with h | h
    · exact ⟨Or.inl (ih₁ j h).1, (ih₁ j h).2⟩
    · exact ⟨Or.inr (ih₂ j h).1, (ih₂ j h).2⟩
  | existsKleene m body ih =>
    intro j hj
    by_cases hmk : m = k
    · subst hmk
      simp only [SpecFormula.substKleene0, ↓reduceIte, SpecFormula.freeVars_existsKleene] at hj ⊢
      exact ⟨hj, (mem_removeVar_iff.mp hj).2⟩
    · simp only [SpecFormula.substKleene0, hmk, ↓reduceIte,
        SpecFormula.freeVars_existsKleene] at hj ⊢
      obtain ⟨hm, hne⟩ := mem_removeVar_iff.mp hj
      obtain ⟨h1, h2⟩ := ih j hm
      exact ⟨mem_removeVar_iff.mpr ⟨h1, hne⟩, h2⟩

end KleeneElim

/-! ### 3. Compilation of `RealPow2Formula` into `Language.orderedRingUnary.Formula (Fin N)` -/

section RealPow2ToFO

private abbrev oringLang : Language.{0, 0} := Language.ring.sum Language.order

private def RealPow2Term.varBound : RealPow2Term → ℕ
  | .var k => k + 1
  | .zero | .one => 0
  | .add t₁ t₂ | .sub t₁ t₂ | .mul t₁ t₂ => max t₁.varBound t₂.varBound
  | .neg t => t.varBound

private def RealPow2Formula.varBound : RealPow2Formula → ℕ
  | .isPow2 t => t.varBound
  | .eq t₁ t₂ | .gt t₁ t₂ => max t₁.varBound t₂.varBound
  | .not φ => φ.varBound
  | .and φ ψ => max φ.varBound ψ.varBound
  | .existsReal k φ => max (k + 1) φ.varBound

private def rptToFO {N m : ℕ} (env : ℕ → Language.orderedRingUnary.Term (Fin N ⊕ Fin m)) :
    RealPow2Term → Language.orderedRingUnary.Term (Fin N ⊕ Fin m)
  | .var k => env k
  | .zero => zeroTerm _
  | .one => oneTerm _
  | .add t₁ t₂ => addTerm (rptToFO env t₁) (rptToFO env t₂)
  | .sub t₁ t₂ => addTerm (rptToFO env t₁) (negTerm (rptToFO env t₂))
  | .mul t₁ t₂ => mulTerm (rptToFO env t₁) (rptToFO env t₂)
  | .neg t => negTerm (rptToFO env t)

private def rpfToFO {N : ℕ} :
    ∀ (m : ℕ), (ℕ → Language.orderedRingUnary.Term (Fin N ⊕ Fin m)) →
      RealPow2Formula → Language.orderedRingUnary.BoundedFormula (Fin N) m
  | _, env, .isPow2 t => predFormula (rptToFO env t)
  | _, env, .eq t₁ t₂ => (rptToFO env t₁).bdEqual (rptToFO env t₂)
  | _, env, .gt t₁ t₂ => (leFormula (rptToFO env t₁) (rptToFO env t₂)).not
  | m, env, .not φ => (rpfToFO m env φ).not
  | m, env, .and φ₁ φ₂ => rpfToFO m env φ₁ ⊓ rpfToFO m env φ₂
  | m, env, .existsReal x φ =>
      let env' : ℕ → Language.orderedRingUnary.Term (Fin N ⊕ Fin (m + 1)) := fun k ↦
        if k = x then FirstOrder.Language.Term.var (Sum.inr (Fin.last m))
        else (env k).relabel (Sum.map id Fin.castSucc)
      (rpfToFO (m + 1) env' φ).ex

private lemma realize_rptToFO {N m : ℕ}
    (env : ℕ → Language.orderedRingUnary.Term (Fin N ⊕ Fin m))
    (v : Fin N → ℝ) (xs : Fin m → ℝ) (ρ : ℕ → ℝ) (t : RealPow2Term)
    (henv : ∀ k < t.varBound,
      @Term.realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set) _
        (Sum.elim v xs) (env k) = ρ k) :
    @Term.realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set) _
      (Sum.elim v xs) (rptToFO env t) = t.eval ρ := by
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  induction t with
  | var k => exact henv k (by simp [RealPow2Term.varBound])
  | zero => simp [rptToFO]
  | one => simp [rptToFO]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [rptToFO, realize_addTerm, RealPow2Term.eval_add]
    rw [ih₁ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_left _ _)),
      ih₂ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_right _ _))]
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [rptToFO, realize_addTerm, realize_negTerm, RealPow2Term.eval_sub]
    rw [ih₁ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_left _ _)),
      ih₂ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_right _ _)), sub_eq_add_neg]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [rptToFO, realize_mulTerm, RealPow2Term.eval_mul]
    rw [ih₁ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_left _ _)),
      ih₂ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_right _ _))]
  | neg t ih =>
    simp only [rptToFO, realize_negTerm, RealPow2Term.eval_neg]
    rw [ih henv]

private lemma realize_rpfToFO {N : ℕ} (φ : RealPow2Formula) :
    ∀ (m : ℕ) (env : ℕ → Language.orderedRingUnary.Term (Fin N ⊕ Fin m))
      (v : Fin N → ℝ) (xs : Fin m → ℝ) (ρ : ℕ → ℝ),
      (∀ k < φ.varBound,
        @Term.realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set) _
          (Sum.elim v xs) (env k) = ρ k) →
      (@BoundedFormula.Realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set)
        (Fin N) m (rpfToFO m env φ) v xs ↔ φ.eval ρ) := by
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  induction φ with
  | isPow2 t =>
    intro m env v xs ρ henv
    simp only [rpfToFO, realize_predFormula, realize_rptToFO env v xs ρ t henv,
      mem_realPow2Set_iff, RealPow2Formula.eval_isPow2, iota_def]
    exact exists_congr fun z ↦ eq_comm
  | eq t₁ t₂ =>
    intro m env v xs ρ henv
    have h1 := realize_rptToFO env v xs ρ t₁
      fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_left _ _))
    have h2 := realize_rptToFO env v xs ρ t₂
      fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_right _ _))
    simp [rpfToFO, h1, h2]
  | gt t₁ t₂ =>
    intro m env v xs ρ henv
    have h1 := realize_rptToFO env v xs ρ t₁
      fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_left _ _))
    have h2 := realize_rptToFO env v xs ρ t₂
      fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_right _ _))
    simp only [rpfToFO, BoundedFormula.realize_not, realize_leFormula, RealPow2Formula.eval_gt,
      h1, h2, not_le]
  | not _ ih =>
    intro m env v xs ρ henv
    simp only [rpfToFO, BoundedFormula.realize_not, RealPow2Formula.eval_not]
    exact not_congr (ih m env v xs ρ henv)
  | and _ _ ih₁ ih₂ =>
    intro m env v xs ρ henv
    simp only [rpfToFO, BoundedFormula.realize_inf, RealPow2Formula.eval_and]
    exact and_congr
      (ih₁ m env v xs ρ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_left _ _)))
      (ih₂ m env v xs ρ fun k hk ↦ henv k (lt_of_lt_of_le hk (le_max_right _ _)))
  | existsReal x body ih =>
    intro m env v xs ρ henv
    simp only [rpfToFO, BoundedFormula.realize_ex, RealPow2Formula.eval_existsReal]
    refine exists_congr fun r ↦ ih (m + 1) _ v (Fin.snoc xs r) (Function.update ρ x r) fun k hk ↦ ?_
    by_cases hkx : k = x
    · subst hkx; simp
    · simp only [hkx, ↓reduceIte, Function.update_of_ne hkx, Term.realize_relabel]
      have hcomp : Sum.elim v (Fin.snoc xs r) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
        ext a; cases a with
        | inl _ => rfl
        | inr j => simp [Fin.snoc_castSucc]
      rw [hcomp]
      exact henv k (lt_of_lt_of_le hk (le_max_right (x + 1) _))

end RealPow2ToFO

/-! ### 4. Eliminating `2^ℤ` Predicates and Real Quantifiers via `dyadicRCFTheory` + RCF QE -/

section DyadicAndRCFElim

private theorem isSingletonUnaryPred_unaryPred :
    IsSingletonUnaryPred Language.unaryPred unaryPredRel.pred where
  isEmpty_functions _ := ⟨Empty.elim⟩
  eq_predSym r := by cases r; exact ⟨rfl, HEq.rfl⟩

/-- Drops the empty function part of `Language.unaryPred` to view an `orderedRingUnary.Term` as a
pure `oringLang.Term`. -/
private def toOringTerm {α : Type*} : Language.orderedRingUnary.Term α → oringLang.Term α
  | .var a => .var a
  | .func (.inl f) ts => .func f (fun i ↦ toOringTerm (ts i))
  | .func (.inr f) _ => Empty.elim f

private lemma realize_toOringTerm {α : Type*} (v : α → ℝ) (t : Language.orderedRingUnary.Term α) :
    @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v (toOringTerm t) =
      @Term.realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f with
    | inl f₀ =>
      change @Structure.funMap oringLang ℝ (orderedRingStructure ℝ) _ f₀
          (fun i ↦ @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v (toOringTerm (ts i))) =
        @Structure.funMap oringLang ℝ (orderedRingStructure ℝ) _ f₀
          (fun i ↦ @Term.realize Language.orderedRingUnary ℝ
            (unaryExpansionStructure ℝ realPow2Set) α v (ts i))
      congr 1; funext i; exact ih i
    | inr f₁ => exact Empty.elim f₁

private def oringZero {α : Type*} : oringLang.Term α :=
  .func (Sum.inl ringFunc.zero) Fin.elim0

private def oringOne {α : Type*} : oringLang.Term α :=
  .func (Sum.inl ringFunc.one) Fin.elim0

private def oringAdd {α : Type*} (t₁ t₂ : oringLang.Term α) : oringLang.Term α :=
  .func (Sum.inl ringFunc.add) ![t₁, t₂]

private def oringMul {α : Type*} (t₁ t₂ : oringLang.Term α) : oringLang.Term α :=
  .func (Sum.inl ringFunc.mul) ![t₁, t₂]

private def oringLe {α : Type*} {m : ℕ} (t₁ t₂ : oringLang.Term (α ⊕ Fin m)) :
    oringLang.BoundedFormula α m :=
  .rel (Sum.inr Language.orderRel.le) ![t₁, t₂]

private def oringLt {α : Type*} {m : ℕ} (t₁ t₂ : oringLang.Term (α ⊕ Fin m)) :
    oringLang.BoundedFormula α m :=
  ∼(oringLe t₂ t₁)

private lemma realize_oringZero {α : Type*} (v : α → ℝ) :
    @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v oringZero = 0 := rfl

private lemma realize_oringOne {α : Type*} (v : α → ℝ) :
    @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v oringOne = 1 := rfl

private lemma realize_oringAdd {α : Type*} (v : α → ℝ) (t₁ t₂ : oringLang.Term α) :
    @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v (oringAdd t₁ t₂) =
      @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v t₁ +
        @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v t₂ := rfl

private lemma realize_oringMul {α : Type*} (v : α → ℝ) (t₁ t₂ : oringLang.Term α) :
    @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v (oringMul t₁ t₂) =
      @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v t₁ *
        @Term.realize oringLang ℝ (orderedRingStructure ℝ) α v t₂ := rfl

private lemma realize_oringLe {α : Type*} {m : ℕ} (v : α → ℝ) (xs : Fin m → ℝ)
    (t₁ t₂ : oringLang.Term (α ⊕ Fin m)) :
    @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ) α m (oringLe t₁ t₂) v xs ↔
      @Term.realize oringLang ℝ (orderedRingStructure ℝ) (α ⊕ Fin m) (Sum.elim v xs) t₁ ≤
        @Term.realize oringLang ℝ (orderedRingStructure ℝ) (α ⊕ Fin m) (Sum.elim v xs) t₂ :=
  Iff.rfl

private lemma not_mem_realPow2Set_iff (r : ℝ) :
    r ∉ realPow2Set ↔ ∃ z : ℤ, r ≤ 0 ∨ (iota z < r ∧ r < 2 * iota z) := by
  rw [mem_realPow2Set_iff]
  constructor
  · intro hnot
    by_cases hle : r ≤ 0
    · exact ⟨0, Or.inl hle⟩
    · push Not at hle
      let z : ℤ := Int.log 2 r
      refine ⟨z, Or.inr ⟨?_, ?_⟩⟩
      · have hle2 : iota z ≤ r := by
          simpa [iota_def, z] using Int.zpow_log_le_self (by norm_num : (1 : ℕ) < 2) hle
        exact lt_of_le_of_ne hle2 fun heq ↦ hnot ⟨z, by simpa [iota_def] using heq.symm⟩
      · have hlt2 : r < (2 : ℝ) ^ (z + 1) := by
          simpa [z] using Int.lt_zpow_succ_log_self (by norm_num : (1 : ℕ) < 2) r
        have hmul : (2 : ℝ) ^ (z + 1) = 2 * iota z := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]; rfl
        linarith
  · rintro ⟨z, hle | ⟨hlt1, hlt2⟩⟩ ⟨w, rfl⟩
    · have : (0 : ℝ) < (2 : ℝ) ^ w := zpow_pos (by norm_num) w
      linarith
    · have h1 : (2 : ℝ) ^ z < (2 : ℝ) ^ w := by simpa [iota_def] using hlt1
      have h2 : (2 : ℝ) ^ w < (2 : ℝ) ^ (z + 1) := by
        have hmul : (2 : ℝ) ^ (z + 1) = 2 * iota z := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]; rfl
        linarith
      have hzw : z < w := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1
      have hwz : w < z + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
      omega

/-- Joint positive/negative elimination of `unaryPredRel.pred` (`2^ℤ`) from any QF formula in
`Language.orderedRingUnary` into pure `oringLang` under existential `ℤ`-parameters. -/
private lemma qf_elim_pow2 {N m : ℕ} {θ : Language.orderedRingUnary.BoundedFormula (Fin N) m}
    (hθ : θ.IsQF) :
    (∃ (k₁ : ℕ) (η₁ : oringLang.BoundedFormula (Fin N ⊕ Fin k₁) m),
      ∀ (v : Fin N → ℝ) (xs : Fin m → ℝ),
        @BoundedFormula.Realize Language.orderedRingUnary ℝ
          (unaryExpansionStructure ℝ realPow2Set) (Fin N) m θ v xs ↔
        ∃ z : Fin k₁ → ℤ,
          @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ)
            (Fin N ⊕ Fin k₁) m η₁ (Sum.elim v (fun i ↦ iota (z i))) xs) ∧
    (∃ (k₂ : ℕ) (η₂ : oringLang.BoundedFormula (Fin N ⊕ Fin k₂) m),
      ∀ (v : Fin N → ℝ) (xs : Fin m → ℝ),
        ¬ @BoundedFormula.Realize Language.orderedRingUnary ℝ
          (unaryExpansionStructure ℝ realPow2Set) (Fin N) m θ v xs ↔
        ∃ z : Fin k₂ → ℤ,
          @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ)
            (Fin N ⊕ Fin k₂) m η₂ (Sum.elim v (fun i ↦ iota (z i))) xs) := by
  let _ : oringLang.Structure ℝ := orderedRingStructure ℝ
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  induction hθ with
  | falsum =>
    exact ⟨⟨0, ⊥, fun _ _ ↦ ⟨fun h ↦ False.elim h, fun ⟨_, h⟩ ↦ False.elim h⟩⟩,
      ⟨0, ∼⊥, fun _ _ ↦ ⟨fun _ ↦ ⟨Fin.elim0, fun h ↦ h⟩, fun _ h ↦ h⟩⟩⟩
  | @of_isAtomic φ hat =>
    cases hat with
    | equal t₁ t₂ =>
      let t₁' : oringLang.Term ((Fin N ⊕ Fin 0) ⊕ Fin m) :=
        (toOringTerm t₁).relabel (Sum.map Sum.inl id)
      let t₂' : oringLang.Term ((Fin N ⊕ Fin 0) ⊕ Fin m) :=
        (toOringTerm t₂).relabel (Sum.map Sum.inl id)
      have hreal : ∀ (v : Fin N → ℝ) (xs : Fin m → ℝ) (z : Fin 0 → ℤ)
          (t : Language.orderedRingUnary.Term (Fin N ⊕ Fin m)),
          @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
            (Sum.elim (Sum.elim v (fun i ↦ iota (z i))) xs)
            ((toOringTerm t).relabel (Sum.map Sum.inl id)) =
          @Term.realize Language.orderedRingUnary ℝ
            (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) t := by
        intro v xs z t
        rw [Term.realize_relabel]
        have hc : Sum.elim (Sum.elim v (fun i ↦ iota (z i))) xs ∘ Sum.map Sum.inl id =
            Sum.elim v xs := by ext a; cases a <;> rfl
        rw [hc, realize_toOringTerm]
      refine ⟨⟨0, t₁'.bdEqual t₂', fun v xs ↦ ?_⟩, ⟨0, ∼(t₁'.bdEqual t₂'), fun v xs ↦ ?_⟩⟩
      · exact ⟨fun h ↦ ⟨Fin.elim0,
            by simpa [t₁', t₂', BoundedFormula.realize_bdEqual, hreal] using h⟩,
          fun ⟨z, hz⟩ ↦ by simpa [t₁', t₂', BoundedFormula.realize_bdEqual, hreal] using hz⟩
      · exact ⟨fun h ↦ ⟨Fin.elim0,
            by simpa [t₁', t₂', BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, hreal]
              using h⟩,
          fun ⟨z, hz⟩ ↦
            by simpa [t₁', t₂', BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, hreal]
              using hz⟩
    | rel r ts =>
      cases r with
      | inl r₀ =>
        let ts' : Fin _ → oringLang.Term ((Fin N ⊕ Fin 0) ⊕ Fin m) := fun i ↦
          (toOringTerm (ts i)).relabel (Sum.map Sum.inl id)
        have hreal : ∀ (v : Fin N → ℝ) (xs : Fin m → ℝ) (z : Fin 0 → ℤ) (i : Fin _),
            @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
              (Sum.elim (Sum.elim v (fun j ↦ iota (z j))) xs) (ts' i) =
            @Term.realize Language.orderedRingUnary ℝ
              (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts i) := by
          intro v xs z i
          dsimp only [ts']; rw [Term.realize_relabel]
          have hc : Sum.elim (Sum.elim v (fun j ↦ iota (z j))) xs ∘ Sum.map Sum.inl id =
              Sum.elim v xs := by ext a; cases a <;> rfl
          rw [hc, realize_toOringTerm]
        refine ⟨⟨0, .rel r₀ ts', fun v xs ↦ ?_⟩, ⟨0, ∼(.rel r₀ ts'), fun v xs ↦ ?_⟩⟩
        · constructor
          · intro h; refine ⟨Fin.elim0, ?_⟩
            change @Structure.RelMap oringLang ℝ (orderedRingStructure ℝ) _ r₀ _
            have hfun : (fun i ↦ @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
                (Sum.elim (Sum.elim v (fun j ↦ iota (Fin.elim0 j))) xs) (ts' i)) =
                (fun i ↦ @Term.realize Language.orderedRingUnary ℝ
                  (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts i)) :=
              funext (hreal v xs Fin.elim0)
            rw [hfun]; exact h
          · rintro ⟨z, hz⟩
            have hfun : (fun i ↦ @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
                (Sum.elim (Sum.elim v (fun j ↦ iota (z j))) xs) (ts' i)) =
                (fun i ↦ @Term.realize Language.orderedRingUnary ℝ
                  (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts i)) :=
              funext (hreal v xs z)
            change @Structure.RelMap oringLang ℝ (orderedRingStructure ℝ) _ r₀ _ at hz
            rw [hfun] at hz; exact hz
        · constructor
          · intro h; refine ⟨Fin.elim0, ?_⟩
            change ¬ @Structure.RelMap oringLang ℝ (orderedRingStructure ℝ) _ r₀ _
            have hfun : (fun i ↦ @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
                (Sum.elim (Sum.elim v (fun j ↦ iota (Fin.elim0 j))) xs) (ts' i)) =
                (fun i ↦ @Term.realize Language.orderedRingUnary ℝ
                  (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts i)) :=
              funext (hreal v xs Fin.elim0)
            rw [hfun]; exact h
          · rintro ⟨z, hz⟩
            have hfun : (fun i ↦ @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
                (Sum.elim (Sum.elim v (fun j ↦ iota (z j))) xs) (ts' i)) =
                (fun i ↦ @Term.realize Language.orderedRingUnary ℝ
                  (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts i)) :=
              funext (hreal v xs z)
            change ¬ @Structure.RelMap oringLang ℝ (orderedRingStructure ℝ) _ r₀ _ at hz
            rw [hfun] at hz; exact hz
      | inr r₁ =>
        cases r₁
        let t₀ : oringLang.Term ((Fin N ⊕ Fin 1) ⊕ Fin m) :=
          (toOringTerm (ts 0)).relabel (Sum.map Sum.inl id)
        let zVar : oringLang.Term ((Fin N ⊕ Fin 1) ⊕ Fin m) :=
          FirstOrder.Language.Term.var (Sum.inl (Sum.inr 0))
        have ht₀ : ∀ (v : Fin N → ℝ) (xs : Fin m → ℝ) (z : Fin 1 → ℤ),
            @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
              (Sum.elim (Sum.elim v (fun i ↦ iota (z i))) xs) t₀ =
            @Term.realize Language.orderedRingUnary ℝ
              (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts 0) := by
          intro v xs z
          dsimp only [t₀]; rw [Term.realize_relabel]
          have hc : Sum.elim (Sum.elim v (fun i ↦ iota (z i))) xs ∘ Sum.map Sum.inl id =
              Sum.elim v xs := by ext a; cases a <;> rfl
          rw [hc, realize_toOringTerm]
        let η_pos : oringLang.BoundedFormula (Fin N ⊕ Fin 1) m := t₀.bdEqual zVar
        let η_neg : oringLang.BoundedFormula (Fin N ⊕ Fin 1) m :=
          oringLe t₀ oringZero ⊔
            (oringLt zVar t₀ ⊓ oringLt t₀ (oringMul (oringAdd oringOne oringOne) zVar))
        refine ⟨⟨1, η_pos, fun v xs ↦ ?_⟩, ⟨1, η_neg, fun v xs ↦ ?_⟩⟩
        · change @Term.realize Language.orderedRingUnary ℝ
              (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts 0) ∈ realPow2Set ↔ _
          rw [mem_realPow2Set_iff]
          constructor
          · rintro ⟨w, hw⟩
            refine ⟨fun _ ↦ w, ?_⟩
            dsimp only [η_pos]; rw [BoundedFormula.realize_bdEqual, ht₀]
            simp only [zVar, Term.realize_var, Sum.elim_inl, Sum.elim_inr, iota_def]
            exact hw
          · rintro ⟨z, hz⟩
            dsimp only [η_pos] at hz; rw [BoundedFormula.realize_bdEqual, ht₀] at hz
            simp only [zVar, Term.realize_var, Sum.elim_inl, Sum.elim_inr, iota_def] at hz
            exact ⟨z 0, hz⟩
        · change @Term.realize Language.orderedRingUnary ℝ
              (unaryExpansionStructure ℝ realPow2Set) _ (Sum.elim v xs) (ts 0) ∉ realPow2Set ↔ _
          rw [not_mem_realPow2Set_iff]
          constructor
          · rintro ⟨w, hw⟩
            refine ⟨fun _ ↦ w, ?_⟩
            dsimp only [η_neg, oringLt]
            simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf,
              BoundedFormula.realize_not, realize_oringLe, realize_oringZero, realize_oringMul,
              realize_oringAdd, realize_oringOne, ht₀, zVar, Term.realize_var, Sum.elim_inl,
              Sum.elim_inr, not_le]
            simpa only [one_add_one_eq_two] using hw
          · rintro ⟨z, hz⟩
            dsimp only [η_neg, oringLt] at hz
            simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf,
              BoundedFormula.realize_not, realize_oringLe, realize_oringZero, realize_oringMul,
              realize_oringAdd, realize_oringOne, ht₀, zVar, Term.realize_var, Sum.elim_inl,
              Sum.elim_inr, not_le] at hz
            exact ⟨z 0, by simpa only [one_add_one_eq_two] using hz⟩
  | imp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨⟨k₁p, η₁p, h₁p⟩, ⟨k₁n, η₁n, h₁n⟩⟩ := ih₁
    obtain ⟨⟨k₂p, η₂p, h₂p⟩, ⟨k₂n, η₂n, h₂n⟩⟩ := ih₂
    let relMap {a c : ℕ} (f : Fin a → Fin c) (η : oringLang.BoundedFormula (Fin N ⊕ Fin a) m) :
        oringLang.BoundedFormula (Fin N ⊕ Fin c) m :=
      (η.relabel (fun x ↦
        (Sum.inl (Sum.map id f x) : (Fin N ⊕ Fin c) ⊕ Fin 0))).castLE (by omega)
    have hmap : ∀ {a c : ℕ} (f : Fin a → Fin c) (v : Fin N → ℝ) (z : Fin c → ℤ)
        (η : oringLang.BoundedFormula (Fin N ⊕ Fin a) m) (xs : Fin m → ℝ),
        @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ) (Fin N ⊕ Fin c) m
          (relMap f η) (Sum.elim v (fun i ↦ iota (z i))) xs ↔
        @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ) (Fin N ⊕ Fin a) m
          η (Sum.elim v (fun i ↦ iota (z (f i)))) xs := by
      intro a c f v z η xs
      dsimp only [relMap]
      rw [BoundedFormula.realize_castLE_of_eq (Nat.zero_add m), BoundedFormula.realize_relabel]
      have hc1 : ∀ g : Fin 0 → ℝ, Sum.elim (Sum.elim v (fun i ↦ iota (z i))) g ∘
          (fun x ↦ (Sum.inl (Sum.map id f x) : (Fin N ⊕ Fin c) ⊕ Fin 0)) =
          Sum.elim v (fun i ↦ iota (z (f i))) := fun _ ↦ by ext x; cases x <;> rfl
      have hc2 : (xs ∘ Fin.cast (Nat.zero_add m)) ∘ Fin.natAdd 0 = xs := by ext i; simp
      rw [hc1, hc2]
    refine ⟨⟨k₁n + k₂p, relMap (Fin.castAdd k₂p) η₁n ⊔ relMap (Fin.natAdd k₁n) η₂p, fun v xs ↦ ?_⟩,
            ⟨k₁p + k₂n, relMap (Fin.castAdd k₂n) η₁p ⊓ relMap (Fin.natAdd k₁p) η₂n, fun v xs ↦ ?_⟩⟩
    · rw [BoundedFormula.realize_imp, imp_iff_not_or, h₁n v xs, h₂p v xs]
      simp only [BoundedFormula.realize_sup, hmap]
      constructor
      · rintro (⟨z₁, hz₁⟩ | ⟨z₂, hz₂⟩)
        · exact ⟨Fin.append z₁ (fun _ ↦ 0), Or.inl (by simpa [Fin.append_left] using hz₁)⟩
        · exact ⟨Fin.append (fun _ ↦ 0) z₂, Or.inr (by simpa [Fin.append_right] using hz₂)⟩
      · rintro ⟨z, hz | hz⟩
        · exact Or.inl ⟨fun i ↦ z (Fin.castAdd k₂p i), hz⟩
        · exact Or.inr ⟨fun i ↦ z (Fin.natAdd k₁n i), hz⟩
    · rw [BoundedFormula.realize_imp, not_imp, h₁p v xs, h₂n v xs]
      simp only [BoundedFormula.realize_inf, hmap]
      constructor
      · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
        exact ⟨Fin.append z₁ z₂, by simpa [Fin.append_left] using hz₁,
          by simpa [Fin.append_right] using hz₂⟩
      · rintro ⟨z, hz₁, hz₂⟩
        exact ⟨⟨fun i ↦ z (Fin.castAdd k₂n i), hz₁⟩, ⟨fun i ↦ z (Fin.natAdd k₁p i), hz₂⟩⟩

/-- Eliminates `unaryPredRel.pred` from any existential formula in `Language.orderedRingUnary`
into pure `oringLang` under a single existential block over `ℤ`. -/
private lemma existential_elim_pow2 {N m : ℕ}
    {E : Language.orderedRingUnary.BoundedFormula (Fin N) m} (hE : E.IsExistential) :
    ∃ (k : ℕ) (η : oringLang.BoundedFormula (Fin N ⊕ Fin k) m),
      ∀ (v : Fin N → ℝ) (xs : Fin m → ℝ),
        @BoundedFormula.Realize Language.orderedRingUnary ℝ
          (unaryExpansionStructure ℝ realPow2Set) (Fin N) m E v xs ↔
        ∃ z : Fin k → ℤ,
          @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ)
            (Fin N ⊕ Fin k) m η (Sum.elim v (fun i ↦ iota (z i))) xs := by
  induction hE with
  | of_isQF hqf => exact (qf_elim_pow2 hqf).1
  | ex _ ih =>
    obtain ⟨k, η, hη⟩ := ih
    refine ⟨k, η.ex, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_ex, hη]
    exact exists_comm

end DyadicAndRCFElim

/-! ### 5. Back-Translation from QF `oringLang.Formula` to `SpecFormula ExtSig.empty` -/

section BackTranslation

/-- Canonical `SpecRealTerm` evaluating to slot `i` of the 4-bucket real valuation when free
Kleene variables are absent (`4k ↦ realVar k`, `4k+1 ↦ iota (intVar k)`, else `0`). -/
private def slotToSpecReal (i : ℕ) : SpecRealTerm :=
  if i % 4 = 0 then .var (i / 4)
  else if i % 4 = 1 then .iota (.var (i / 4))
  else .zero

private lemma slotToSpecReal_agreesMod4 (ρ : SpecEnv) :
    AgreesMod4 { ρ with kleeneVar := fun _ ↦ .ff } (fun i ↦ (slotToSpecReal i).eval ρ) := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (4 * k) % 4 = 0 := by omega
    have h2 : (4 * k) / 4 = k := by omega
    simp [slotToSpecReal, h1, h2]
  · have h1 : (4 * k + 1) % 4 = 1 := by omega
    have h2 : (4 * k + 1) / 4 = k := by omega
    simp [slotToSpecReal, h1, h2]
  · have h1 : (4 * k + 2) % 4 = 2 := by omega
    simp [slotToSpecReal, h1, kleeneToReal_ff]

private noncomputable def oringTermToSpecReal {N k : ℕ} (M : ℕ) :
    oringLang.Term ((Fin N ⊕ Fin k) ⊕ Fin 0) → SpecRealTerm
  | .var (.inl (.inl i)) => slotToSpecReal i.val
  | .var (.inl (.inr j)) => .iota (.var (M + j.val))
  | .var (.inr j) => Fin.elim0 j
  | .func (.inl ringFunc.zero) _ => .zero
  | .func (.inl ringFunc.one) _ => .one
  | .func (.inl ringFunc.neg) ts => .neg (oringTermToSpecReal M (ts 0))
  | .func (.inl ringFunc.add) ts =>
      .add (oringTermToSpecReal M (ts 0)) (oringTermToSpecReal M (ts 1))
  | .func (.inl ringFunc.mul) ts =>
      .mul (oringTermToSpecReal M (ts 0)) (oringTermToSpecReal M (ts 1))
  | .func (.inr f) _ => Empty.elim f

private lemma eval_oringTermToSpecReal {N k : ℕ} {M : ℕ}
    (ρ : SpecEnv) (z : Fin k → ℤ)
    (hρ : ∀ j : Fin k, ρ.intVar (M + j.val) = z j)
    (t : oringLang.Term ((Fin N ⊕ Fin k) ⊕ Fin 0)) :
    (oringTermToSpecReal M t).eval ρ =
      @Term.realize oringLang ℝ (orderedRingStructure ℝ) _
        (Sum.elim (Sum.elim (fun i : Fin N ↦ (slotToSpecReal i.val).eval ρ)
          (fun j : Fin k ↦ iota (z j))) Fin.elim0) t := by
  induction t with
  | var a =>
    rcases a with (i | j) | j
    · rfl
    · simp [oringTermToSpecReal, hρ j]
    · exact Fin.elim0 j
  | func f ts ih =>
    cases f with
    | inl f₀ =>
      cases f₀ with
      | zero => rfl
      | one => rfl
      | neg =>
        change -((oringTermToSpecReal M (ts 0)).eval ρ) = _
        rw [ih 0]; rfl
      | add =>
        change (oringTermToSpecReal M (ts 0)).eval ρ + (oringTermToSpecReal M (ts 1)).eval ρ = _
        rw [ih 0, ih 1]; rfl
      | mul =>
        change (oringTermToSpecReal M (ts 0)).eval ρ * (oringTermToSpecReal M (ts 1)).eval ρ = _
        rw [ih 0, ih 1]; rfl
    | inr f₁ => exact Empty.elim f₁

private noncomputable def oringQFToSpecFormula {N k : ℕ} (M : ℕ) :
    oringLang.Formula (Fin N ⊕ Fin k) → SpecFormula ExtSig.empty
  | .falsum => .falsum
  | .equal t₁ t₂ => .realEq (oringTermToSpecReal M t₁) (oringTermToSpecReal M t₂)
  | .rel (.inl r) _ => Empty.elim r
  | .rel (.inr .le) ts =>
      .realLe (oringTermToSpecReal M (ts 0)) (oringTermToSpecReal M (ts 1))
  | .imp φ₁ φ₂ => (oringQFToSpecFormula M φ₁).imp (oringQFToSpecFormula M φ₂)
  | .all _ => .falsum

private lemma oringQFToSpecFormula_isQF {N k : ℕ} (M : ℕ)
    {χ : oringLang.Formula (Fin N ⊕ Fin k)} (hχ : χ.IsQF) :
    (oringQFToSpecFormula M χ).IsQF := by
  induction hχ with
  | falsum => rw [oringQFToSpecFormula]; exact .falsum
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      change (oringQFToSpecFormula M (.equal t₁ t₂)).IsQF
      rw [oringQFToSpecFormula]; exact .realEq _ _
    | rel r ts =>
      cases r with
      | inl r₀ => exact Empty.elim r₀
      | inr r₁ =>
        cases r₁
        change (oringQFToSpecFormula M (.rel (.inr .le) ts)).IsQF
        rw [oringQFToSpecFormula]; exact .realLe _ _
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    change (oringQFToSpecFormula M (.imp φ₁ φ₂)).IsQF
    rw [oringQFToSpecFormula]; exact ih₁.imp ih₂

private lemma oringQFToSpecFormula_eval {N k : ℕ} {M : ℕ}
    {χ : oringLang.Formula (Fin N ⊕ Fin k)} (hχ : χ.IsQF)
    (ρ : SpecEnv) (z : Fin k → ℤ)
    (hρ : ∀ j : Fin k, ρ.intVar (M + j.val) = z j) :
    (oringQFToSpecFormula M χ).eval ExtInterp.empty ρ ↔
      @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ) (Fin N ⊕ Fin k) 0 χ
        (Sum.elim (fun i : Fin N ↦ (slotToSpecReal i.val).eval ρ) (fun j : Fin k ↦ iota (z j)))
        Fin.elim0 := by
  let _ : oringLang.Structure ℝ := orderedRingStructure ℝ
  induction hχ with
  | falsum =>
    rw [oringQFToSpecFormula]
    exact ⟨fun h ↦ by simp at h, fun h ↦ False.elim h⟩
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      have heq : oringQFToSpecFormula M (t₁ =' t₂) =
          .realEq (oringTermToSpecReal M t₁) (oringTermToSpecReal M t₂) := by
        change oringQFToSpecFormula M (.equal t₁ t₂) = _; rw [oringQFToSpecFormula]
      rw [heq, SpecFormula.eval_realEq, BoundedFormula.realize_bdEqual,
        eval_oringTermToSpecReal ρ z hρ, eval_oringTermToSpecReal ρ z hρ]
    | rel r ts =>
      cases r with
      | inl r₀ => exact Empty.elim r₀
      | inr r₁ =>
        cases r₁
        have heq : oringQFToSpecFormula M (Relations.boundedFormula (Sum.inr .le) ts) =
            .realLe (oringTermToSpecReal M (ts 0)) (oringTermToSpecReal M (ts 1)) := by
          change oringQFToSpecFormula M (.rel (.inr .le) ts) = _; rw [oringQFToSpecFormula]
        rw [heq, SpecFormula.eval_realLe,
          eval_oringTermToSpecReal ρ z hρ, eval_oringTermToSpecReal ρ z hρ]
        rfl
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    have heq : oringQFToSpecFormula M (φ₁ ⟹ φ₂) =
        (oringQFToSpecFormula M φ₁).imp (oringQFToSpecFormula M φ₂) := by
      change oringQFToSpecFormula M (.imp φ₁ φ₂) = _; rw [oringQFToSpecFormula]
    rw [heq, SpecFormula.eval_imp, BoundedFormula.realize_imp]
    exact imp_congr ih₁ ih₂

/-- Wraps `φ` in `k` existential integer quantifiers over `M, M + 1, ..., M + k - 1`. -/
private def wrapExistsInt (M : ℕ) : ℕ → SpecFormula ExtSig.empty → SpecFormula ExtSig.empty
  | 0, φ => φ
  | k + 1, φ => .existsInt (M + k) (wrapExistsInt M k φ)

private lemma wrapExistsInt_isExistsIntBlock (M : ℕ) {φ : SpecFormula ExtSig.empty} (h : φ.IsQF) :
    ∀ k : ℕ, (wrapExistsInt M k φ).IsExistsIntBlock
  | 0 => .of_isQF h
  | k + 1 => .existsInt (M + k) (wrapExistsInt_isExistsIntBlock M h k)

/-- Updates integer slots `M .. M + k - 1` of `ρ` according to `z : Fin k → ℤ`. -/
private def setIntBlock (ρ : SpecEnv) (M : ℕ) {k : ℕ} (z : Fin k → ℤ) : SpecEnv :=
  { ρ with
    intVar := fun j ↦
      if h : M ≤ j ∧ j < M + k then z ⟨j - M, by omega⟩ else ρ.intVar j }

private lemma eval_wrapExistsInt (M : ℕ) (φ : SpecFormula ExtSig.empty) :
    ∀ (k : ℕ) (ρ : SpecEnv),
      (wrapExistsInt M k φ).eval ExtInterp.empty ρ ↔
        ∃ z : Fin k → ℤ, φ.eval ExtInterp.empty (setIntBlock ρ M z)
  | 0, ρ => by
    have heq : setIntBlock ρ M Fin.elim0 = ρ := by
      cases ρ; simp only [setIntBlock, add_zero, SpecEnv.mk.injEq, and_true]
      funext j; split_ifs with h <;> [omega; rfl]
    exact ⟨fun h ↦ ⟨Fin.elim0, heq.symm ▸ h⟩, fun ⟨z, hz⟩ ↦ by
      have hz0 : z = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rwa [hz0, heq] at hz⟩
  | k + 1, ρ => by
    simp only [wrapExistsInt, SpecFormula.eval_existsInt, eval_wrapExistsInt M φ k]
    constructor
    · rintro ⟨w, z, hz⟩
      refine ⟨Fin.snoc z w, ?_⟩
      have heq : setIntBlock (ρ.setInt (M + k) w) M z = setIntBlock ρ M (Fin.snoc z w) := by
        cases ρ; simp only [setIntBlock, SpecEnv.setInt_def, SpecEnv.mk.injEq, and_true]
        funext j
        by_cases h1 : M ≤ j ∧ j < M + k
        · have h2 : M ≤ j ∧ j < M + (k + 1) := by omega
          rw [dite_eq_left h1, dite_eq_left h2]
          have hcast : (⟨j - M, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j - M, by omega⟩ := rfl
          rw [hcast, Fin.snoc_castSucc]
        · by_cases hjk : j = M + k
          · subst j
            have h2 : M ≤ M + k ∧ M + k < M + (k + 1) := by omega
            rw [dite_eq_right h1, dite_eq_left h2, Function.update_self]
            have hlast : (⟨M + k - M, by omega⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hlast, Fin.snoc_last]
          · have h2 : ¬ (M ≤ j ∧ j < M + (k + 1)) := by omega
            rw [dite_eq_right h1, dite_eq_right h2, Function.update_of_ne hjk]
      rwa [← heq]
    · rintro ⟨z, hz⟩
      refine ⟨z (Fin.last k), fun i ↦ z i.castSucc, ?_⟩
      have heq : setIntBlock (ρ.setInt (M + k) (z (Fin.last k))) M (fun i ↦ z i.castSucc) =
          setIntBlock ρ M z := by
        cases ρ; simp only [setIntBlock, SpecEnv.setInt_def, SpecEnv.mk.injEq, and_true]
        funext j
        by_cases h1 : M ≤ j ∧ j < M + k
        · have h2 : M ≤ j ∧ j < M + (k + 1) := by omega
          rw [dite_eq_left h1, dite_eq_left h2]; rfl
        · by_cases hjk : j = M + k
          · subst j
            have h2 : M ≤ M + k ∧ M + k < M + (k + 1) := by omega
            rw [dite_eq_right h1, dite_eq_left h2, Function.update_self]
            congr 1; exact Fin.ext (by simp only [Fin.val_last]; omega)
          · have h2 : ¬ (M ≤ j ∧ j < M + (k + 1)) := by omega
            rw [dite_eq_right h1, dite_eq_right h2, Function.update_of_ne hjk]
      rwa [heq]

private lemma slotToSpecReal_setIntBlock {N k M : ℕ} (hM : N ≤ M) (ρ : SpecEnv) (z : Fin k → ℤ)
    (i : Fin N) :
    (slotToSpecReal i.val).eval (setIntBlock ρ M z) = (slotToSpecReal i.val).eval ρ := by
  unfold slotToSpecReal
  split_ifs with h0 h1
  · rfl
  · have hlt : i.val / 4 < M := by have := i.isLt; omega
    have hnot : ¬ (M ≤ i.val / 4 ∧ i.val / 4 < M + k) := by omega
    simp [setIntBlock, hnot]
  · rfl

end BackTranslation

/-! ### 6. Main Theorem (`Theorem 6.2(b)`) -/

section MainTheorem

/-- Model completeness for `SpecFormula ExtSig.empty` with no free Kleene variables. -/
private lemma specFormula0_model_complete_noKleene (φ : SpecFormula ExtSig.empty)
    (hK : φ.freeVars.2.2 = []) :
    ∃ ψ : SpecFormula ExtSig.empty, ψ.IsExistsIntBlock ∧
      ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ ↔ ψ.eval ExtInterp.empty ρ := by
  let ψ_pow := compileSpec0 φ
  let N := ψ_pow.varBound
  let env0 : ℕ → Language.orderedRingUnary.Term (Fin N ⊕ Fin 0) := fun i ↦
    if hi : i < N then FirstOrder.Language.Term.var (Sum.inl ⟨i, hi⟩) else zeroTerm _
  let F : Language.orderedRingUnary.Formula (Fin N) := rpfToFO 0 env0 ψ_pow
  -- Realize `(ℝ, 2^ℤ)` as a model of `dyadicRCFTheory`
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let S_dyad : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  have hmod_dyad :
      @Theory.Model Language.orderedRingUnary ℝ S_dyad
        (dyadicRCFTheory Language.unaryPred unaryPredRel.pred) :=
    real_models_dyadicRCFTheory unaryPredRel.pred (unaryPredStructure ℝ realPow2Set)
      fun x ↦ mem_realPow2Set_iff (x 0)
  have hMC := dyadicRCFTheory_isModelComplete isSingletonUnaryPred_unaryPred
  obtain ⟨E, hE_ex, hFE⟩ := hMC.exists_isExistential F
  -- Eliminate `2^ℤ` from existential `E` into pure `oringLang` under `∃ z : Fin k → ℤ`
  obtain ⟨k, η, hη⟩ := existential_elim_pow2 hE_ex
  -- Eliminate all real quantifiers from `η` using Tarski–Seidenberg
  have hord : @Language.OrderedStructure oringLang ℝ _ _
      (@Language.sumStructure Language.ring Language.order ℝ _ _) := ⟨fun _ ↦ Iff.rfl⟩
  have hrc : IsRealClosed ℝ :=
    ((@dyadicRCFTheory_iff_models Language.unaryPred unaryPredRel.pred ℝ _ _ _ _ _ hord
      (unaryPredStructure ℝ realPow2Set)).mp hmod_dyad).1
  have hmod_rcf : @Theory.Model oringLang ℝ (orderedRingStructure ℝ) Theory.RCF :=
    @instModelRCF ℝ _ _ _ hrc _ _ hord
  obtain ⟨χ, hχ_qf, hηχ⟩ := Theory.hasQuantifierElimination_RCF (Fin N ⊕ Fin k) 0 η
  -- Back-translate QF `χ` into `SpecFormula ExtSig.empty` under `∃ z₁ ... ∃ z_k : ℤ`
  let M := N + 1
  have hMN : N ≤ M := Nat.le_succ N
  let χ_spec := oringQFToSpecFormula M χ
  refine ⟨wrapExistsInt M k χ_spec,
    wrapExistsInt_isExistsIntBlock M (oringQFToSpecFormula_isQF M hχ_qf) k, fun ρ ↦ ?_⟩
  let ρ0 : SpecEnv := { ρ with kleeneVar := fun _ ↦ .ff }
  have hφ_ρ0 : φ.eval ExtInterp.empty ρ ↔ φ.eval ExtInterp.empty ρ0 :=
    SpecFormula.eval_congr_of_freeVars (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun j hj ↦ by rw [hK] at hj; cases hj)
  have hcomp : φ.eval ExtInterp.empty ρ0 ↔ ψ_pow.eval (fun i ↦ (slotToSpecReal i).eval ρ) :=
    (eval_compileSpec0 φ (slotToSpecReal_agreesMod4 ρ)).symm
  let v : Fin N → ℝ := fun i ↦ (slotToSpecReal i.val).eval ρ
  have hF_eval :
      @BoundedFormula.Realize Language.orderedRingUnary ℝ S_dyad (Fin N) 0 F v Fin.elim0 ↔
        ψ_pow.eval (fun i ↦ (slotToSpecReal i).eval ρ) :=
    realize_rpfToFO ψ_pow 0 env0 v Fin.elim0 (fun i ↦ (slotToSpecReal i).eval ρ) fun i hi ↦ by
      dsimp only [env0]; rw [dite_eq_left hi]; rfl
  have hFE_real :
      @BoundedFormula.Realize Language.orderedRingUnary ℝ S_dyad (Fin N) 0 F v Fin.elim0 ↔
        @BoundedFormula.Realize Language.orderedRingUnary ℝ S_dyad (Fin N) 0 E v Fin.elim0 := by
    have h1 := @Theory.ModelsBoundedFormula.realize_boundedFormula Language.orderedRingUnary
      (dyadicRCFTheory Language.unaryPred unaryPredRel.pred) (Fin N) 0 (F ⇔ E) hFE ℝ
      S_dyad hmod_dyad inferInstance v Fin.elim0
    exact (@BoundedFormula.realize_iff Language.orderedRingUnary ℝ S_dyad
      (Fin N) 0 F E v Fin.elim0).mp h1
  have hη_χ : ∀ z : Fin k → ℤ,
      @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ)
        (Fin N ⊕ Fin k) 0 η (Sum.elim v (fun j ↦ iota (z j))) Fin.elim0 ↔
      @BoundedFormula.Realize oringLang ℝ (orderedRingStructure ℝ)
        (Fin N ⊕ Fin k) 0 χ (Sum.elim v (fun j ↦ iota (z j))) Fin.elim0 := fun z ↦ by
    have h1 := @Theory.ModelsBoundedFormula.realize_boundedFormula oringLang Theory.RCF
      (Fin N ⊕ Fin k) 0 (η ⇔ χ) hηχ ℝ (orderedRingStructure ℝ) hmod_rcf inferInstance
      (Sum.elim v (fun j ↦ iota (z j))) Fin.elim0
    exact (@BoundedFormula.realize_iff oringLang ℝ (orderedRingStructure ℝ)
      (Fin N ⊕ Fin k) 0 η χ (Sum.elim v (fun j ↦ iota (z j))) Fin.elim0).mp h1
  rw [hφ_ρ0, hcomp, ← hF_eval, hFE_real, hη v Fin.elim0, eval_wrapExistsInt]
  refine exists_congr fun z ↦ (hη_χ z).trans ?_
  have hρz : ∀ j : Fin k, (setIntBlock ρ M z).intVar (M + j.val) = z j := fun j ↦ by
    have hcond : M ≤ M + j.val ∧ M + j.val < M + k := ⟨Nat.le_add_right _ _, by omega⟩
    dsimp only [setIntBlock]
    rw [dite_eq_left hcond]
    congr 1; exact Fin.ext (by simp)
  have hback := oringQFToSpecFormula_eval hχ_qf (setIntBlock ρ M z) z hρz
  have hv_eq : (fun i : Fin N ↦ (slotToSpecReal i.val).eval (setIntBlock ρ M z)) = v :=
    funext fun i ↦ slotToSpecReal_setIntBlock hMN ρ z i
  rw [hv_eq] at hback
  exact hback.symm

/-- Inductively eliminates a finite list covering all free Kleene variables of `φ`. -/
private lemma specFormula0_model_complete_exists_aux :
    ∀ (ks : List ℕ) (φ : SpecFormula ExtSig.empty),
      (∀ j ∈ φ.freeVars.2.2, j ∈ ks) →
      ∃ ψ : SpecFormula ExtSig.empty, ψ.IsExistsIntBlock ∧
        ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ ↔ ψ.eval ExtInterp.empty ρ
  | [], φ, hcov =>
    specFormula0_model_complete_noKleene φ (List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦
      by cases hcov j hj)
  | k :: rest, φ, hcov => by
    have hsub : ∀ c : Kleene, ∀ j ∈ (φ.substKleene0 k c).freeVars.2.2, j ∈ rest := fun c j hj ↦ by
      obtain ⟨hm, hne⟩ := freeKleeneVars_substKleene0 k c φ j hj
      rcases List.mem_cons.mp (hcov j hm) with rfl | hrest
      · exact absurd rfl hne
      · exact hrest
    obtain ⟨ψf, hψf, evf⟩ := specFormula0_model_complete_exists_aux rest (φ.substKleene0 k .ff)
      (hsub .ff)
    obtain ⟨ψu, hψu, evu⟩ := specFormula0_model_complete_exists_aux rest (φ.substKleene0 k .uu)
      (hsub .uu)
    obtain ⟨ψt, hψt, evt⟩ := specFormula0_model_complete_exists_aux rest (φ.substKleene0 k .tt)
      (hsub .tt)
    obtain ⟨χf, hχf, hevf⟩ := existsIntBlock_and_qf_left (.kleeneEq (.var k) .ff) hψf
    obtain ⟨χu, hχu, hevu⟩ := existsIntBlock_and_qf_left (.kleeneEq (.var k) .uu) hψu
    obtain ⟨χt, hχt, hevt⟩ := existsIntBlock_and_qf_left (.kleeneEq (.var k) .tt) hψt
    obtain ⟨χut, hχut, hevut⟩ := existsIntBlock_or hχu hχt
    obtain ⟨χ, hχ, hev⟩ := existsIntBlock_or hχf hχut
    refine ⟨χ, hχ, fun ρ ↦ ?_⟩
    rw [hev, hevf, hevut, hevu, hevt]
    simp only [← evf, ← evu, ← evt, eval_substKleene0]
    have hself : ∀ b : Kleene, ρ.kleeneVar k = b → ρ.setKleene k b = ρ := fun b hb ↦ by
      cases ρ; simp only [SpecEnv.setKleene_def, SpecEnv.mk.injEq, true_and]
      exact Function.update_eq_self_iff.mpr hb.symm
    cases hρk : ρ.kleeneVar k <;> simp [hρk, hself _ hρk]

/-- **Theorem 6.2(b) — Existential Integer-Block Form [HEADLINE]** (`t:Eike`,
`lmcs_final.tex` lines 2473–2474): every first-order formula `φ` in the three-sorted specification
language `L_0` is equivalent in `S_0` to a formula `∃ z₁ ... ∃ z_m : ℤ, θ` with a single outer
existential block ranging over integers and quantifier-free matrix `θ`. -/
theorem specFormula0_model_complete_exists (φ : SpecFormula ExtSig.empty) :
    ∃ ψ : SpecFormula ExtSig.empty, ψ.IsExistsIntBlock ∧
      ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ ↔ ψ.eval ExtInterp.empty ρ :=
  specFormula0_model_complete_exists_aux φ.freeVars.2.2 φ (fun _ h ↦ h)

/-- **Theorem 6.2(b) — Universal Integer-Block Form [HEADLINE]** (`t:Eike`,
`lmcs_final.tex` lines 2473–2474): every first-order formula `φ` in `L_0` is equivalent in `S_0`
to a formula `∀ z₁ ... ∀ z_m : ℤ, θ` with a single outer universal block ranging over integers
and quantifier-free matrix `θ`. -/
theorem specFormula0_model_complete_forall (φ : SpecFormula ExtSig.empty) :
    ∃ ψ : SpecFormula ExtSig.empty, ψ.IsForallIntBlock ∧
      ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ ↔ ψ.eval ExtInterp.empty ρ := by
  obtain ⟨e, he, hev⟩ := specFormula0_model_complete_exists (.not φ)
  obtain ⟨ψ, hψ, hpush⟩ := pushNot_isExistsIntBlock ExtInterp.empty he
  refine ⟨ψ, hψ, fun ρ ↦ ?_⟩
  rw [hpush ρ, ← hev ρ, SpecFormula.eval_not, not_not]

/-- **Theorem 6.2(b) [HEADLINE]** (`t:Eike`, `lmcs_final.tex` lines 2473–2474): combined model
completeness of `T_0` admitting quantifier elimination up to one (by choice either existential or
universal) block ranging over integers. -/
theorem specFormula0_model_complete (φ : SpecFormula ExtSig.empty) :
    (∃ ψ : SpecFormula ExtSig.empty, ψ.IsExistsIntBlock ∧
      ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ ↔ ψ.eval ExtInterp.empty ρ) ∧
    (∃ ψ : SpecFormula ExtSig.empty, ψ.IsForallIntBlock ∧
      ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ ↔ ψ.eval ExtInterp.empty ρ) :=
  ⟨specFormula0_model_complete_exists φ, specFormula0_model_complete_forall φ⟩

end MainTheorem

end Papers.arxiv_1608_05787
