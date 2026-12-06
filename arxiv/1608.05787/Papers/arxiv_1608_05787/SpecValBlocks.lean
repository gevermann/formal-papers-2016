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


public import Papers.arxiv_1608_05787.SpecSyntax

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Quantifiers and Primitive-Op Graphs for `SpecFormula` (`Lemma 6.4` Support)

Provides typed specification value terms (`SpecValTerm`), variable bounds, multi-variable
quantifier blocks (`existsValBlock`, `existsInputArgs`, `existsKleeneBlock`), and graph
definitions for primitive ERC operations (`binOpGraph`, `unOpGraph`, `projGraph`) used by
`SpecTermTrans.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 4. Term-to-Formula Translation `transTerm` (`Lemma 6.4`, `Definition 6.5`) -/

/-- Specification output term corresponding to an ERC type `τ : Ty`. -/
abbrev SpecValTerm : Ty → Type
  | .int => SpecIntTerm
  | .real => SpecRealTerm
  | .kleene => SpecKleeneTerm
  | .realArr n => Fin n.val → SpecRealTerm

/-- Evaluates a `SpecValTerm τ` into `τ.Val`. -/
noncomputable def SpecValTerm.eval (ρ : SpecEnv) : {τ : Ty} → SpecValTerm τ → τ.Val
  | .int, t => SpecIntTerm.eval ρ t
  | .real, t => SpecRealTerm.eval ρ t
  | .kleene, t => SpecKleeneTerm.eval ρ t
  | .realArr _, ts => fun i ↦ SpecRealTerm.eval ρ (ts i)

/-- Converts `SpecValTerm τ.toTy` to `SpecInputTerm τ`. -/
def SpecValTerm.toInput : {τ : InputTy} → SpecValTerm τ.toTy → SpecInputTerm τ
  | .int, t => t
  | .real, t => t
  | .realArr _, ts => ts

/-- Strictly fresh upper bound on all variables appearing in `SpecKleeneTerm`. -/
def SpecKleeneTerm.varBound : SpecKleeneTerm → ℕ
  | .var k => k + 1
  | .ff | .uu | .tt => 0
  | .kneg t => t.varBound
  | .kland t₁ t₂ | .klor t₁ t₂ => max t₁.varBound t₂.varBound

mutual
/-- Strictly fresh upper bound on all int/real variables appearing in `SpecIntTerm`. -/
def SpecIntTerm.varBound : SpecIntTerm → ℕ
  | .var k => k + 1
  | .zero | .one => 0
  | .add t₁ t₂ | .sub t₁ t₂ => max t₁.varBound t₂.varBound
  | .neg t => t.varBound
  | .floorLog2Abs r => r.varBound

/-- Strictly fresh upper bound on all int/real variables appearing in `SpecRealTerm`. -/
def SpecRealTerm.varBound : SpecRealTerm → ℕ
  | .var k => k + 1
  | .zero | .one => 0
  | .add t₁ t₂ | .sub t₁ t₂ | .mul t₁ t₂ => max t₁.varBound t₂.varBound
  | .neg t => t.varBound
  | .iota t => t.varBound
end

/-- Strictly fresh upper bound on all variables in a `SpecValTerm τ`. -/
def SpecValTerm.varBound : {τ : Ty} → SpecValTerm τ → ℕ
  | .int, t => SpecIntTerm.varBound t
  | .real, t => SpecRealTerm.varBound t
  | .kleene, t => SpecKleeneTerm.varBound t
  | .realArr n, ts =>
      (List.finRange n.val).foldr (fun i acc ↦ max (SpecRealTerm.varBound (ts i)) acc) 0

private lemma freeVars_lt_varBound_kleene {t : SpecKleeneTerm} :
    ∀ k ∈ t.freeVars, k < t.varBound := by
  induction t with
  | var j =>
    intro k hk
    simp only [SpecKleeneTerm.freeVars_var, List.mem_singleton] at hk
    subst hk; simp [SpecKleeneTerm.varBound]
  | ff | uu | tt => intro k hk; simp [SpecKleeneTerm.freeVars_ff,
    SpecKleeneTerm.freeVars_uu, SpecKleeneTerm.freeVars_tt] at hk
  | kneg _ ih => exact ih
  | kland _ _ ih₁ ih₂ | klor _ _ ih₁ ih₂ =>
    intro k hk
    simp only [SpecKleeneTerm.freeVars_kland,
      SpecKleeneTerm.freeVars_klor, List.mem_append] at hk
    rcases hk with h | h
    · exact lt_of_lt_of_le (ih₁ k h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ k h) (le_max_right _ _)

mutual
private lemma freeVars_lt_varBound_int :
    ∀ t : SpecIntTerm, (∀ k ∈ t.freeVars.1, k < t.varBound) ∧
      (∀ k ∈ t.freeVars.2, k < t.varBound)
  | .var j =>
    ⟨fun k hk ↦ by
        simp only [SpecIntTerm.freeVars_var, List.mem_singleton] at hk; subst hk
        simp [SpecIntTerm.varBound],
      fun k hk ↦ by simp [SpecIntTerm.freeVars_var] at hk⟩
  | .zero | .one =>
    ⟨fun _ h ↦ by simp [SpecIntTerm.freeVars_zero,
      SpecIntTerm.freeVars_one] at h,
      fun _ h ↦ by simp [SpecIntTerm.freeVars_zero,
        SpecIntTerm.freeVars_one] at h⟩
  | .add t₁ t₂ | .sub t₁ t₂ =>
    ⟨fun k hk ↦ by
        simp only [SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, List.mem_append] at hk
        exact hk.elim
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_int t₁).1 k h) (le_max_left _ _))
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_int t₂).1 k h) (le_max_right _ _)),
      fun k hk ↦ by
        simp only [SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, List.mem_append] at hk
        exact hk.elim
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_int t₁).2 k h) (le_max_left _ _))
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_int t₂).2 k h) (le_max_right _ _))⟩
  | .neg t => freeVars_lt_varBound_int t
  | .floorLog2Abs r => freeVars_lt_varBound_real r

private lemma freeVars_lt_varBound_real :
    ∀ r : SpecRealTerm, (∀ k ∈ r.freeVars.1, k < r.varBound) ∧
      (∀ k ∈ r.freeVars.2, k < r.varBound)
  | .var j =>
    ⟨fun k hk ↦ by simp [SpecRealTerm.freeVars_var] at hk,
      fun k hk ↦ by
        simp only [SpecRealTerm.freeVars_var, List.mem_singleton] at hk; subst hk
        simp [SpecRealTerm.varBound]⟩
  | .zero | .one =>
    ⟨fun _ h ↦ by simp [SpecRealTerm.freeVars_zero,
      SpecRealTerm.freeVars_one] at h,
      fun _ h ↦ by simp [SpecRealTerm.freeVars_zero,
        SpecRealTerm.freeVars_one] at h⟩
  | .add r₁ r₂ | .sub r₁ r₂ | .mul r₁ r₂ =>
    ⟨fun k hk ↦ by
        simp only [SpecRealTerm.freeVars_add, SpecRealTerm.freeVars_sub, SpecRealTerm.freeVars_mul,
          List.mem_append] at hk
        exact hk.elim
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_real r₁).1 k h) (le_max_left _ _))
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_real r₂).1 k h) (le_max_right _ _)),
      fun k hk ↦ by
        simp only [SpecRealTerm.freeVars_add, SpecRealTerm.freeVars_sub, SpecRealTerm.freeVars_mul,
          List.mem_append] at hk
        exact hk.elim
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_real r₁).2 k h) (le_max_left _ _))
          (fun h ↦ lt_of_lt_of_le ((freeVars_lt_varBound_real r₂).2 k h) (le_max_right _ _))⟩
  | .neg r => freeVars_lt_varBound_real r
  | .iota t => freeVars_lt_varBound_int t
end

private lemma freeVars_lt_varBound_mutual :
    (∀ t : SpecIntTerm, (∀ k ∈ t.freeVars.1, k < t.varBound) ∧
      (∀ k ∈ t.freeVars.2, k < t.varBound)) ∧
    (∀ r : SpecRealTerm, (∀ k ∈ r.freeVars.1, k < r.varBound) ∧
      (∀ k ∈ r.freeVars.2, k < r.varBound)) :=
  ⟨freeVars_lt_varBound_int, freeVars_lt_varBound_real⟩

mutual
theorem SpecIntTerm.varBound_le_of_freeVars {base : ℕ} :
    ∀ (t : SpecIntTerm),
      (∀ k ∈ t.freeVars.1, k < base) → (∀ k ∈ t.freeVars.2, k < base) → t.varBound ≤ base
  | .var j, hi, _ => hi j (List.mem_singleton_self j)
  | .zero, _, _ | .one, _, _ => Nat.zero_le _
  | .add t₁ t₂, hi, hr | .sub t₁ t₂, hi, hr => by
    simp only [SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, List.mem_append] at hi hr
    exact max_le
      (SpecIntTerm.varBound_le_of_freeVars t₁
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)))
      (SpecIntTerm.varBound_le_of_freeVars t₂
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h)))
  | .neg t, hi, hr => SpecIntTerm.varBound_le_of_freeVars t hi hr
  | .floorLog2Abs r, hi, hr => SpecRealTerm.varBound_le_of_freeVars r hi hr

theorem SpecRealTerm.varBound_le_of_freeVars {base : ℕ} :
    ∀ (r : SpecRealTerm),
      (∀ k ∈ r.freeVars.1, k < base) → (∀ k ∈ r.freeVars.2, k < base) → r.varBound ≤ base
  | .var j, _, hr => hr j (List.mem_singleton_self j)
  | .zero, _, _ | .one, _, _ => Nat.zero_le _
  | .add r₁ r₂, hi, hr | .sub r₁ r₂, hi, hr | .mul r₁ r₂, hi, hr => by
    simp only [SpecRealTerm.freeVars_add, SpecRealTerm.freeVars_sub, SpecRealTerm.freeVars_mul,
      List.mem_append] at hi hr
    exact max_le
      (SpecRealTerm.varBound_le_of_freeVars r₁
        (fun k h ↦ hi k (Or.inl h)) (fun k h ↦ hr k (Or.inl h)))
      (SpecRealTerm.varBound_le_of_freeVars r₂
        (fun k h ↦ hi k (Or.inr h)) (fun k h ↦ hr k (Or.inr h)))
  | .neg r, hi, hr => SpecRealTerm.varBound_le_of_freeVars r hi hr
  | .iota t, hi, hr => SpecIntTerm.varBound_le_of_freeVars t hi hr
end

/-- Fresh variable block of type `τ` allocated starting at `base : ℕ`, returning `(term,
nextBase)`. -/
def freshValTerm (base : ℕ) : (τ : Ty) → SpecValTerm τ × ℕ
  | .int => (.var base, base + 1)
  | .real => (.var base, base + 1)
  | .kleene => (.var base, base + 1)
  | .realArr n => (fun i ↦ .var (base + i.val), base + n.val)

/-- Existentially quantifies the fresh variable block allocated at `base` of type `τ`. -/
def existsValBlock {sig : ExtSig} (base : ℕ) : (τ : Ty) → SpecFormula sig → SpecFormula sig
  | .int, φ => .existsInt base φ
  | .real, φ => .existsReal base φ
  | .kleene, φ => .existsKleene base φ
  | .realArr n, φ =>
      (List.finRange n.val).foldr (fun i acc ↦ .existsReal (base + i.val) acc) φ

/-- Universally quantifies the fresh variable block allocated at `base` of type `τ`. -/
def forallValBlock {sig : ExtSig} (base : ℕ) (τ : Ty) (φ : SpecFormula sig) : SpecFormula sig :=
  .not (existsValBlock base τ (.not φ))

/-- Updates `SpecEnv` on the fresh variable block at `base` of type `τ` with `v : τ.Val`. -/
def SpecEnv.setValBlock (ρ : SpecEnv) (base : ℕ) : {τ : Ty} → τ.Val → SpecEnv
  | .int, z => ρ.setInt base z
  | .real, r => ρ.setReal base r
  | .kleene, b => ρ.setKleene base b
  | .realArr n, arr =>
      { ρ with realVar := fun k ↦
          if h : base ≤ k ∧ k < base + n.val then arr ⟨k - base, by omega⟩ else ρ.realVar k }

private lemma eval_existsValBlock_realArr {sig : ExtSig} (I : ExtInterp sig) (base : ℕ)
    (n : ℕ+) (φ : SpecFormula sig) (ρ : SpecEnv) :
    (existsValBlock base (.realArr n) φ).eval I ρ ↔
      ∃ arr : Fin n.val → ℝ, φ.eval I (ρ.setValBlock base (τ := .realArr n) arr) := by
  suffices ∀ (k b : ℕ) (ρ₀ : SpecEnv),
      ((List.finRange k).foldr (fun (i : Fin k) acc ↦ .existsReal (b + i.val) acc) φ).eval I ρ₀ ↔
        ∃ arr : Fin k → ℝ, φ.eval I
          { ρ₀ with realVar := fun j ↦
              if h : b ≤ j ∧ j < b + k then arr ⟨j - b, by omega⟩ else ρ₀.realVar j } by
    simpa [existsValBlock, SpecEnv.setValBlock] using this n.val base ρ
  intro k
  induction k with
  | zero =>
    intro b ρ₀
    simp only [List.finRange_zero, List.foldr_nil, add_zero]
    have hst : ∀ (arr : Fin 0 → ℝ),
        ({ ρ₀ with realVar := fun j ↦
            if h : b ≤ j ∧ j < b then arr ⟨j - b, by omega⟩ else ρ₀.realVar j }) = ρ₀ := by
      intro arr; cases ρ₀; congr 1; funext j
      have hn : ¬ (b ≤ j ∧ j < b) := by omega
      simp only [hn, ↓reduceDIte]
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [hst]⟩, fun ⟨arr, ha⟩ ↦ by rwa [hst] at ha⟩
  | succ k ihk =>
    intro b ρ₀
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    simp only [Fin.val_succ]
    have hconv : (List.finRange k).foldr (fun (i : Fin k) acc ↦
        .existsReal (b + (i.val + 1)) acc) φ =
        (List.finRange k).foldr (fun (i : Fin k) acc ↦ .existsReal (b + 1 + i.val) acc) φ := by
      congr 1; funext i acc; rw [show b + (i.val + 1) = b + 1 + i.val by omega]
    constructor
    · rintro ⟨r0, hr0⟩
      rw [hconv] at hr0
      obtain ⟨arr, harr⟩ := (ihk (b + 1) (ρ₀.setReal b r0)).mp hr0
      let arr' : Fin (k + 1) → ℝ := Fin.cons r0 arr
      refine ⟨arr', ?_⟩
      have hst :
          ({ ρ₀.setReal b r0 with realVar := fun j ↦
              if h : b + 1 ≤ j ∧ j < b + 1 + k then arr ⟨j - (b + 1), by omega⟩
              else (ρ₀.setReal b r0).realVar j }) =
          ({ ρ₀ with realVar := fun j ↦
              if h : b ≤ j ∧ j < b + (k + 1) then arr' ⟨j - b, by omega⟩
              else ρ₀.realVar j }) := by
        cases ρ₀; dsimp only [SpecEnv.setReal_def]; congr 1; funext j
        by_cases hjb : j = b
        · subst j
          have h1 : b ≤ b ∧ b < b + (k + 1) := by omega
          have h2 : ¬ (b + 1 ≤ b ∧ b < b + 1 + k) := by omega
          rw [dite_eq_right h2, dite_eq_left h1, Function.update_self]
          have h0 : (⟨b - b, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
          rw [h0]; rfl
        · by_cases hrange : b + 1 ≤ j ∧ j < b + 1 + k
          · have h1 : b ≤ j ∧ j < b + (k + 1) := by omega
            rw [dite_eq_left hrange, dite_eq_left h1]
            have hfin : (⟨j - b, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨j - (b + 1), by omega⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hfin]; rfl
          · have h1 : ¬ (b ≤ j ∧ j < b + (k + 1)) := by omega
            rw [dite_eq_right hrange, dite_eq_right h1, Function.update_of_ne hjb]
      rwa [← hst]
    · rintro ⟨arr, harr⟩
      refine ⟨arr 0, ?_⟩
      rw [hconv]
      refine (ihk (b + 1) (ρ₀.setReal b (arr 0))).mpr ⟨fun i ↦ arr i.succ, ?_⟩
      have hst :
          ({ ρ₀.setReal b (arr 0) with realVar := fun j ↦
              if h : b + 1 ≤ j ∧ j < b + 1 + k then arr (Fin.succ ⟨j - (b + 1), by omega⟩)
              else (ρ₀.setReal b (arr 0)).realVar j }) =
          ({ ρ₀ with realVar := fun j ↦
              if h : b ≤ j ∧ j < b + (k + 1) then arr ⟨j - b, by omega⟩
              else ρ₀.realVar j }) := by
        cases ρ₀; dsimp only [SpecEnv.setReal_def]; congr 1; funext j
        by_cases hjb : j = b
        · subst j
          have h1 : b ≤ b ∧ b < b + (k + 1) := by omega
          have h2 : ¬ (b + 1 ≤ b ∧ b < b + 1 + k) := by omega
          rw [dite_eq_right h2, dite_eq_left h1, Function.update_self]
          have h0 : (⟨b - b, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
          rw [h0]
        · by_cases hrange : b + 1 ≤ j ∧ j < b + 1 + k
          · have h1 : b ≤ j ∧ j < b + (k + 1) := by omega
            rw [dite_eq_left hrange, dite_eq_left h1]
            have hfin : (⟨j - b, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨j - (b + 1), by omega⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hfin]
          · have h1 : ¬ (b ≤ j ∧ j < b + (k + 1)) := by omega
            rw [dite_eq_right hrange, dite_eq_right h1, Function.update_of_ne hjb]
      rwa [hst]

theorem eval_existsValBlock {sig : ExtSig} (I : ExtInterp sig) (base : ℕ) (τ : Ty)
    (φ : SpecFormula sig) (ρ : SpecEnv) :
    (existsValBlock base τ φ).eval I ρ ↔ ∃ v : τ.Val, φ.eval I (ρ.setValBlock base v) := by
  cases τ with
  | int | real | kleene => rfl
  | realArr n => exact eval_existsValBlock_realArr I base n φ ρ

theorem eval_forallValBlock {sig : ExtSig} (I : ExtInterp sig) (base : ℕ) (τ : Ty)
    (φ : SpecFormula sig) (ρ : SpecEnv) :
    (forallValBlock base τ φ).eval I ρ ↔ ∀ v : τ.Val, φ.eval I (ρ.setValBlock base v) := by
  simp [forallValBlock, eval_existsValBlock]

theorem eval_freshValTerm_setValBlock (ρ : SpecEnv) (base : ℕ) (τ : Ty) (v : τ.Val) :
    SpecValTerm.eval (ρ.setValBlock base v) (freshValTerm base τ).1 = v := by
  cases τ with
  | int | real | kleene => simp [freshValTerm, SpecValTerm.eval, SpecEnv.setValBlock]
  | realArr n =>
    funext i
    have h : base ≤ base + i.val ∧ base + i.val < base + n.val := ⟨by omega, by omega⟩
    simp only [freshValTerm, SpecValTerm.eval, SpecEnv.setValBlock, SpecRealTerm.eval_var]
    rw [dite_eq_left h]
    congr 1; apply Fin.ext; simp

theorem eval_specValTerm_setValBlock_fresh {ρ : SpecEnv} {base : ℕ} {τ στ : Ty}
    {out : SpecValTerm στ} (hout : out.varBound ≤ base) (v : τ.Val) :
    SpecValTerm.eval (ρ.setValBlock base v) out = SpecValTerm.eval ρ out := by
  have hi : ∀ k < base, (ρ.setValBlock base v).intVar k = ρ.intVar k := fun k hk ↦ by
    cases τ with
    | int => simp [SpecEnv.setValBlock, Function.update_of_ne (ne_of_lt hk)]
    | real | kleene | realArr _ => rfl
  have hr : ∀ k < base, (ρ.setValBlock base v).realVar k = ρ.realVar k := fun k hk ↦ by
    cases τ with
    | real => simp [SpecEnv.setValBlock, Function.update_of_ne (ne_of_lt hk)]
    | int | kleene => rfl
    | realArr n =>
      have hn : ¬ (base ≤ k ∧ k < base + n.val) := by omega
      simp [SpecEnv.setValBlock, hn]
  have hk : ∀ k < base, (ρ.setValBlock base v).kleeneVar k = ρ.kleeneVar k := fun k hk ↦ by
    cases τ with
    | kleene => simp [SpecEnv.setValBlock, Function.update_of_ne (ne_of_lt hk)]
    | int | real | realArr _ => rfl
  cases στ with
  | int =>
    exact SpecIntTerm.eval_congr_of_freeVars
      (fun j hj ↦ hi j (lt_of_lt_of_le ((freeVars_lt_varBound_mutual.1 out).1 j hj) hout))
      (fun j hj ↦ hr j (lt_of_lt_of_le ((freeVars_lt_varBound_mutual.1 out).2 j hj) hout))
  | real =>
    exact SpecRealTerm.eval_congr_of_freeVars
      (fun j hj ↦ hi j (lt_of_lt_of_le ((freeVars_lt_varBound_mutual.2 out).1 j hj) hout))
      (fun j hj ↦ hr j (lt_of_lt_of_le ((freeVars_lt_varBound_mutual.2 out).2 j hj) hout))
  | kleene =>
    exact SpecKleeneTerm.eval_congr_of_freeVars
      (fun j hj ↦ hk j (lt_of_lt_of_le (freeVars_lt_varBound_kleene j hj) hout))
  | realArr n =>
    funext i
    have hi_le : (out i).varBound ≤ base := by
      have hmem : ∀ (l : List (Fin n.val)) (j : Fin n.val), j ∈ l →
          (out j).varBound ≤ l.foldr (fun x acc ↦ max (out x).varBound acc) 0 := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons a s ihl =>
          intro j hj; rcases List.mem_cons.mp hj with rfl | hjs
          · exact le_max_left _ _
          · exact le_trans (ihl j hjs) (le_max_right _ _)
      exact le_trans (hmem (List.finRange n.val) i (List.mem_finRange i)) hout
    exact SpecRealTerm.eval_congr_of_freeVars
      (fun j hj ↦ hi j (lt_of_lt_of_le ((freeVars_lt_varBound_mutual.2 (out i)).1 j hj) hi_le))
      (fun j hj ↦ hr j (lt_of_lt_of_le ((freeVars_lt_varBound_mutual.2 (out i)).2 j hj) hi_le))

theorem envAgreesWithState_setValBlock_fresh {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {base : ℕ} (hb : ctxSpecBound Γ ≤ base) {τ : Ty} (v : τ.Val) :
    EnvAgreesWithState σ (ρ.setValBlock base v) := by
  cases τ with
  | int => exact envAgreesWithState_setInt_fresh hag hb v
  | real => exact envAgreesWithState_setReal_fresh hag hb v
  | kleene => exact envAgreesWithState_setKleene_fresh hag hb v
  | realArr n =>
    refine ⟨hag.1, hag.2.1, fun {x} hx ↦ ?_, fun {x m} hx i ↦ ?_⟩
    · have hlt : arrSlot x 0 < base := lt_of_lt_of_le ((lt_ctxSpecBound_of_lookup hx).2.1 rfl) hb
      have hn : ¬ (base ≤ arrSlot x 0 ∧ arrSlot x 0 < base + n.val) := by omega
      simp [SpecEnv.setValBlock, hn, hag.2.2.1 hx]
    · have hlt : arrSlot x i.val < base :=
        lt_of_lt_of_le ((lt_ctxSpecBound_of_lookup hx).2.2 m rfl i) hb
      have hn : ¬ (base ≤ arrSlot x i.val ∧ arrSlot x i.val < base + n.val) := by omega
      simp [SpecEnv.setValBlock, hn, hag.2.2.2 hx i]

/-- Syntactic equality of two `SpecValTerm τ` values in `SpecFormula sig`. -/
def specValEq {sig : ExtSig} : {τ : Ty} → SpecValTerm τ → SpecValTerm τ → SpecFormula sig
  | .int, t₁, t₂ => .intEq t₁ t₂
  | .real, t₁, t₂ => .realEq t₁ t₂
  | .kleene, t₁, t₂ => .kleeneEq t₁ t₂
  | .realArr _, ts₁, ts₂ => SpecFormula.finAnd fun i ↦ .realEq (ts₁ i) (ts₂ i)

@[simp] theorem eval_specValEq {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) {τ : Ty}
    (t₁ t₂ : SpecValTerm τ) :
    (specValEq t₁ t₂).eval I ρ ↔ SpecValTerm.eval ρ t₁ = SpecValTerm.eval ρ t₂ := by
  cases τ with
  | int | real | kleene => rfl
  | realArr _ =>
    simp [specValEq, SpecFormula.eval_finAnd, SpecValTerm.eval, funext_iff]

/-- Graph formula for a primitive binary operator `BinTy op τ τ'` (`Lemma 6.4`). -/
def binOpGraph {sig : ExtSig} :
    (op : BinOp) → (τ τ' : Ty) → BinTy op τ τ' →
    SpecValTerm τ → SpecValTerm τ → SpecValTerm τ' → SpecFormula sig
  | .add, .real, .real, _, a, b, out => .realEq out (.add a b)
  | .add, .int, .int, _, a, b, out => .intEq out (.add a b)
  | .intLe, .int, .kleene, _, a, b, out =>
      .or (.and (.intLe a b) (.kleeneEq out .tt))
          (.and (.not (.intLe a b)) (.kleeneEq out .ff))
  | .intEq, .int, .kleene, _, a, b, out =>
      .or (.and (.intEq a b) (.kleeneEq out .tt))
          (.and (.not (.intEq a b)) (.kleeneEq out .ff))
  | .realLt, .real, .kleene, _, a, b, out =>
      .or (.and (.realLt a b) (.kleeneEq out .tt))
        (.or (.and (.realLt b a) (.kleeneEq out .ff))
             (.and (.realEq a b) (.kleeneEq out .uu)))
  | .realMul, .real, .real, _, a, b, out => .realEq out (.mul a b)
  | .kland, .kleene, .kleene, _, a, b, out => .kleeneEq out (.kland a b)
  | .klor, .kleene, .kleene, _, a, b, out => .kleeneEq out (.klor a b)

theorem eval_binOpGraph {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    {op : BinOp} {τ τ' : Ty} (hop : BinTy op τ τ')
    (a b : SpecValTerm τ) (out : SpecValTerm τ') :
    (binOpGraph op τ τ' hop a b out).eval I ρ ↔
      evalBinOpVal op τ τ' hop (SpecValTerm.eval ρ a) (SpecValTerm.eval ρ b) =
        .val (SpecValTerm.eval ρ out) := by
  cases hop with
  | addReal | addInt | realMul | kland | klor =>
    simp only [binOpGraph, evalBinOpVal_add_real, evalBinOpVal_add_int, evalBinOpVal_realMul,
      evalBinOpVal_kland, evalBinOpVal_klor, SpecValTerm.eval, SpecFormula.eval_realEq,
      SpecFormula.eval_intEq, SpecFormula.eval_kleeneEq, SpecRealTerm.eval_add,
      SpecRealTerm.eval_mul, SpecIntTerm.eval_add, SpecKleeneTerm.eval_kland,
      SpecKleeneTerm.eval_klor, Flat.val.injEq]
    exact eq_comm
  | intLe =>
    simp only [binOpGraph, evalBinOpVal_intLe, SpecValTerm.eval, SpecFormula.eval_or,
      SpecFormula.eval_and, SpecFormula.eval_not, SpecFormula.eval_intLe,
      SpecFormula.eval_kleeneEq, SpecKleeneTerm.eval_tt, SpecKleeneTerm.eval_ff,
      Flat.val.injEq, intLeK_def]
    by_cases h : SpecIntTerm.eval ρ a ≤ SpecIntTerm.eval ρ b
    · simp only [h, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]; exact eq_comm
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]; exact eq_comm
  | intEq =>
    simp only [binOpGraph, evalBinOpVal_intEq, SpecValTerm.eval, SpecFormula.eval_or,
      SpecFormula.eval_and, SpecFormula.eval_not, SpecFormula.eval_intEq,
      SpecFormula.eval_kleeneEq, SpecKleeneTerm.eval_tt, SpecKleeneTerm.eval_ff,
      Flat.val.injEq, intEqK_def]
    by_cases h : SpecIntTerm.eval ρ a = SpecIntTerm.eval ρ b
    · simp only [h, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]; exact eq_comm
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]; exact eq_comm
  | realLt =>
    simp only [binOpGraph, evalBinOpVal_realLt, SpecValTerm.eval, SpecFormula.eval_or,
      SpecFormula.eval_and, SpecFormula.eval_realLt, SpecFormula.eval_realEq,
      SpecFormula.eval_kleeneEq, SpecKleeneTerm.eval_tt, SpecKleeneTerm.eval_ff,
      SpecKleeneTerm.eval_uu, Flat.val.injEq, ercLt_def]
    rcases lt_trichotomy (SpecRealTerm.eval ρ a) (SpecRealTerm.eval ρ b) with hlt | heq | hgt
    · have hne : SpecRealTerm.eval ρ a ≠ SpecRealTerm.eval ρ b := ne_of_lt hlt
      have hnot : ¬ SpecRealTerm.eval ρ b < SpecRealTerm.eval ρ a := not_lt_of_gt hlt
      simp only [hlt, hne, hnot, ↓reduceIte, true_and, false_and, or_false]; exact eq_comm
    · simp only [heq, lt_irrefl, ↓reduceIte, false_and, false_or, true_and]; exact eq_comm
    · have hne : SpecRealTerm.eval ρ a ≠ SpecRealTerm.eval ρ b := ne_of_gt hgt
      have hnot : ¬ SpecRealTerm.eval ρ a < SpecRealTerm.eval ρ b := not_lt_of_gt hgt
      simp only [hgt, hne, hnot, ↓reduceIte, true_and, false_and, false_or, or_false]; exact eq_comm

/-- Graph formula for a primitive unary operator `UnTy op τ τ'` (`Lemma 6.4`). -/
def unOpGraph {sig : ExtSig} :
    (op : UnOp) → (τ τ' : Ty) → UnTy op τ τ' →
    SpecValTerm τ → SpecValTerm τ' → SpecFormula sig
  | .neg, .real, .real, _, a, out => .realEq out (.neg a)
  | .neg, .int, .int, _, a, out => .intEq out (.neg a)
  | .prec, .int, .real, _, a, out => .realEq out (.iota a)
  | .kneg, .kleene, .kleene, _, a, out => .kleeneEq out (.kneg a)
  | .inv, .real, .real, _, a, out => .and (.not (.realEq a .zero)) (.realEq (.mul out a) .one)

theorem eval_unOpGraph {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    {op : UnOp} {τ τ' : Ty} (hop : UnTy op τ τ')
    (a : SpecValTerm τ) (out : SpecValTerm τ') :
    (unOpGraph op τ τ' hop a out).eval I ρ ↔
      evalUnOpVal op τ τ' hop (SpecValTerm.eval ρ a) = .val (SpecValTerm.eval ρ out) := by
  cases hop with
  | negReal | negInt | prec | kneg =>
    simp only [unOpGraph, evalUnOpVal_neg_real, evalUnOpVal_neg_int, evalUnOpVal_prec,
      evalUnOpVal_kneg, SpecValTerm.eval, SpecFormula.eval_realEq, SpecFormula.eval_intEq,
      SpecFormula.eval_kleeneEq, SpecRealTerm.eval_neg, SpecRealTerm.eval_iota,
      SpecIntTerm.eval_neg, SpecKleeneTerm.eval_kneg, Flat.val.injEq]
    exact eq_comm
  | inv =>
    simp only [unOpGraph, evalUnOpVal_inv, SpecValTerm.eval, SpecFormula.eval_and,
      SpecFormula.eval_not, SpecFormula.eval_realEq, SpecRealTerm.eval_zero,
      SpecRealTerm.eval_one, SpecRealTerm.eval_mul, realInvFlat_def]
    by_cases h0 : SpecRealTerm.eval ρ a = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Flat.val.injEq]
      exact ⟨fun ⟨_, hm⟩ ↦ (eq_inv_of_mul_eq_one_left hm).symm,
        fun heq ↦ ⟨not_false, by rw [← heq, inv_mul_cancel₀ h0]⟩⟩

/-- Projection formula `semproj(arr, k) = out` (`lmcs_final.tex` line 2613). -/
def projGraph {sig : ExtSig} {n : ℕ+} (arr : Fin n.val → SpecRealTerm)
    (k : SpecIntTerm) (out : SpecRealTerm) : SpecFormula sig :=
  .and (.and (.intLe .zero k) (.intLt k (.ofNat n.val)))
    (SpecFormula.finAnd fun i : Fin n.val ↦
      .imp (.intEq k (.ofNat i.val)) (.realEq out (arr i)))

theorem eval_projGraph {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv) {n : ℕ+}
    (arr : Fin n.val → SpecRealTerm) (k : SpecIntTerm) (out : SpecRealTerm) :
    (projGraph arr k out).eval I ρ ↔
      PlotkinFlat.semproj (fun i ↦ (arr i).eval ρ) (k.eval ρ) = .val (out.eval ρ) := by
  simp only [projGraph, SpecFormula.eval_and, SpecFormula.eval_intLe, SpecFormula.eval_intLt,
    SpecFormula.eval_finAnd, SpecFormula.eval_imp, SpecFormula.eval_intEq, SpecFormula.eval_realEq,
    SpecIntTerm.eval_zero, SpecIntTerm.eval_ofNat, PlotkinFlat.semproj_def]
  by_cases h : 0 ≤ k.eval ρ ∧ k.eval ρ < (n.val : ℤ)
  · simp only [h, ↓reduceDIte, Flat.val.injEq, true_and]
    constructor
    · intro hall
      have hi : (k.eval ρ).toNat < n.val := by omega
      have hcast : ((k.eval ρ).toNat : ℤ) = k.eval ρ := Int.toNat_of_nonneg h.1
      exact (hall ⟨(k.eval ρ).toNat, hi⟩ hcast.symm).symm
    · intro heq i hi
      have hto : (k.eval ρ).toNat = i.val := by omega
      have hfin : (⟨(k.eval ρ).toNat, by omega⟩ : Fin n.val) = i := Fin.ext hto
      rw [← hfin]; exact heq.symm
  · simp only [h, ↓reduceDIte, reduceCtorEq, iff_false]
    rintro ⟨h', _⟩; exact h'

/-- Helper binding a fresh tuple of specification terms matching `tys : List InputTy`
starting at `base`, returning `(args, nextBase)`. -/
def freshInputArgs (base : ℕ) : (tys : List InputTy) → SpecInputArgs tys × ℕ
  | [] => (PUnit.unit, base)
  | τ :: rest =>
      let (t, b1) := freshValTerm base τ.toTy
      let (ts, b2) := freshInputArgs b1 rest
      ((SpecValTerm.toInput t, ts), b2)

/-- Existentially quantifies a fresh `TupleVal tys` block starting at `base`. -/
def existsInputArgs {sig : ExtSig} (base : ℕ) :
    (tys : List InputTy) → SpecFormula sig → SpecFormula sig
  | [], φ => φ
  | τ :: rest, φ =>
      let b1 := (freshValTerm base τ.toTy).2
      existsValBlock base τ.toTy (existsInputArgs b1 rest φ)

/-- Universally quantifies a fresh `TupleVal tys` block starting at `base`. -/
def forallInputArgs {sig : ExtSig} (base : ℕ) (tys : List InputTy) (φ : SpecFormula sig) :
    SpecFormula sig :=
  .not (existsInputArgs base tys (.not φ))

/-- Updates `SpecEnv` on a fresh `TupleVal tys` block starting at `base`. -/
def SpecEnv.setInputArgs (ρ : SpecEnv) (base : ℕ) :
    {tys : List InputTy} → TupleVal tys → SpecEnv
  | [], _ => ρ
  | τ :: _, (v, vs) =>
      let b1 := (freshValTerm base τ.toTy).2
      (ρ.setValBlock base (τ := τ.toTy) v).setInputArgs b1 vs

theorem freshValTerm_snd_ge (base : ℕ) (τ : Ty) : base ≤ (freshValTerm base τ).2 := by
  cases τ <;> simp [freshValTerm]

theorem freshInputArgs_snd_ge (base : ℕ) (tys : List InputTy) :
    base ≤ (freshInputArgs base tys).2 := by
  induction tys generalizing base with
  | nil => exact le_rfl
  | cons τ rest ih =>
    exact le_trans (freshValTerm_snd_ge base τ.toTy) (ih _)

theorem eval_existsInputArgs {sig : ExtSig} (I : ExtInterp sig) (base : ℕ)
    (tys : List InputTy) (φ : SpecFormula sig) (ρ : SpecEnv) :
    (existsInputArgs base tys φ).eval I ρ ↔
      ∃ vs : TupleVal tys, φ.eval I (ρ.setInputArgs base vs) := by
  induction tys generalizing base ρ with
  | nil =>
    exact ⟨fun h ↦ ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons τ rest ih =>
    simp only [existsInputArgs, eval_existsValBlock, ih]
    exact ⟨fun ⟨v, vs, h⟩ ↦ ⟨(v, vs), h⟩, fun ⟨⟨v, vs⟩, h⟩ ↦ ⟨v, vs, h⟩⟩

theorem eval_forallInputArgs {sig : ExtSig} (I : ExtInterp sig) (base : ℕ)
    (tys : List InputTy) (φ : SpecFormula sig) (ρ : SpecEnv) :
    (forallInputArgs base tys φ).eval I ρ ↔
      ∀ vs : TupleVal tys, φ.eval I (ρ.setInputArgs base vs) := by
  simp [forallInputArgs, eval_existsInputArgs]

theorem eval_freshInputArgs_setInputArgs (ρ : SpecEnv) (base : ℕ) (tys : List InputTy)
    (vs : TupleVal tys) :
    SpecInputArgs.eval (ρ.setInputArgs base vs) (freshInputArgs base tys).1 = vs := by
  induction tys generalizing base ρ with
  | nil => rfl
  | cons τ rest ih =>
    rcases vs with ⟨v, vs⟩
    simp only [freshInputArgs, SpecInputArgs.eval_cons,
      SpecEnv.setInputArgs]
    refine Prod.ext ?_ (ih _ _ vs)
    have hset_fresh : ∀ {b : ℕ} {ρ₀ : SpecEnv} {ts : List InputTy} (ws : TupleVal ts),
        (freshValTerm base τ.toTy).2 ≤ b →
        SpecInputTerm.eval (ρ₀.setInputArgs b ws) (SpecValTerm.toInput (freshValTerm base
          τ.toTy).1) =
          SpecInputTerm.eval ρ₀ (SpecValTerm.toInput (freshValTerm base τ.toTy).1) := by
      intro b ρ₀ ts ws hb
      induction ts generalizing b ρ₀ with
      | nil => rfl
      | cons σ rest' ih' =>
        rcases ws with ⟨w, ws'⟩
        simp only [SpecEnv.setInputArgs]
        rw [ih' ws' (le_trans hb (freshValTerm_snd_ge b σ.toTy))]
        have hvb : (freshValTerm base τ.toTy).1.varBound ≤ b := by
          cases τ with
          | int =>
            simp only [InputTy.toTy_int, freshValTerm,
              SpecValTerm.varBound,
              SpecIntTerm.varBound] at hb ⊢
            exact hb
          | real =>
            simp only [InputTy.toTy_real, freshValTerm,
              SpecValTerm.varBound,
              SpecRealTerm.varBound] at hb ⊢
            exact hb
          | realArr n =>
            simp only [InputTy.toTy_realArr, freshValTerm,
              SpecValTerm.varBound] at hb ⊢
            have hle : ∀ (l : List (Fin n.val)),
                l.foldr (fun i acc ↦ max (SpecRealTerm.var (base + i.val)).varBound acc) 0 ≤
                  base + n.val := by
              intro l; induction l with
              | nil => simp
              | cons a s ihl =>
                simp only [List.foldr_cons, SpecRealTerm.varBound, max_le_iff]
                exact ⟨by omega, ihl⟩
            exact le_trans (hle (List.finRange n.val)) hb
        cases τ with
        | int => exact eval_specValTerm_setValBlock_fresh hvb w
        | real => exact eval_specValTerm_setValBlock_fresh hvb w
        | realArr n => exact eval_specValTerm_setValBlock_fresh hvb w
    rw [hset_fresh vs le_rfl]
    cases τ with
    | int => exact eval_freshValTerm_setValBlock ρ base .int v
    | real => exact eval_freshValTerm_setValBlock ρ base .real v
    | realArr n => exact eval_freshValTerm_setValBlock ρ base (.realArr n) v

theorem envAgreesWithState_setInputArgs_fresh {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {base : ℕ} (hb : ctxSpecBound Γ ≤ base)
    {tys : List InputTy} (vs : TupleVal tys) :
    EnvAgreesWithState σ (ρ.setInputArgs base vs) := by
  induction tys generalizing base ρ with
  | nil => exact hag
  | cons τ rest ih =>
    rcases vs with ⟨v, vs⟩
    exact ih (envAgreesWithState_setValBlock_fresh hag hb v)
      (le_trans hb (freshValTerm_snd_ge base τ.toTy)) vs

theorem eval_specValTerm_setInputArgs_fresh {ρ : SpecEnv} {base : ℕ} {στ : Ty}
    {out : SpecValTerm στ} (hout : out.varBound ≤ base) {tys : List InputTy} (vs : TupleVal tys) :
    SpecValTerm.eval (ρ.setInputArgs base vs) out = SpecValTerm.eval ρ out := by
  induction tys generalizing base ρ with
  | nil => rfl
  | cons τ rest ih =>
    rcases vs with ⟨v, vs⟩
    rw [SpecEnv.setInputArgs, ih (le_trans hout (freshValTerm_snd_ge base τ.toTy)) vs,
      eval_specValTerm_setValBlock_fresh hout v]

/-- Quantifies `k` fresh Kleene variables `base, ..., base + k - 1`. -/
def existsKleeneBlock {sig : ExtSig} (base : ℕ) : ℕ → SpecFormula sig → SpecFormula sig
  | 0, φ => φ
  | k + 1, φ => .existsKleene base (existsKleeneBlock (base + 1) k φ)

/-- Universally quantifies `k` fresh Kleene variables `base, ..., base + k - 1`. -/
def forallKleeneBlock {sig : ExtSig} (base k : ℕ) (φ : SpecFormula sig) : SpecFormula sig :=
  .not (existsKleeneBlock base k (.not φ))

/-- Updates Kleene variables `base, ..., base + k - 1` of `ρ` from a `Fin k` tuple `bs`. -/
def SpecEnv.setKleeneBlock (ρ : SpecEnv) (base : ℕ) {k : ℕ} (bs : Fin k → Kleene) : SpecEnv :=
  { ρ with kleeneVar := fun j ↦
      if h : base ≤ j ∧ j < base + k then bs ⟨j - base, by omega⟩ else ρ.kleeneVar j }

theorem eval_existsKleeneBlock {sig : ExtSig} (I : ExtInterp sig) (base k : ℕ)
    (φ : SpecFormula sig) (ρ : SpecEnv) :
    (existsKleeneBlock base k φ).eval I ρ ↔
      ∃ bs : Fin k → Kleene, φ.eval I (ρ.setKleeneBlock base bs) := by
  induction k generalizing base ρ with
  | zero =>
    simp only [existsKleeneBlock]
    have hst : ∀ (bs : Fin 0 → Kleene), ρ.setKleeneBlock base bs = ρ := by
      intro bs; cases ρ; simp only [SpecEnv.setKleeneBlock, add_zero]; congr 1; funext j
      have hn : ¬ (base ≤ j ∧ j < base) := by omega
      simp only [hn, ↓reduceDIte]
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [hst]⟩, fun ⟨bs, h⟩ ↦ by rwa [hst] at h⟩
  | succ k ih =>
    simp only [existsKleeneBlock, SpecFormula.eval_existsKleene, ih]
    constructor
    · rintro ⟨b0, bs, h⟩
      let bs' : Fin (k + 1) → Kleene := Fin.cons b0 bs
      refine ⟨bs', ?_⟩
      have hst : (ρ.setKleene base b0).setKleeneBlock (base + 1) bs =
          ρ.setKleeneBlock base bs' := by
        cases ρ; simp only [SpecEnv.setKleeneBlock, SpecEnv.setKleene_def]; congr 1; funext j
        by_cases hjb : j = base
        · subst j
          have h1 : base ≤ base ∧ base < base + (k + 1) := by omega
          have h2 : ¬ (base + 1 ≤ base ∧ base < base + 1 + k) := by omega
          rw [dite_eq_right h2, dite_eq_left h1, Function.update_self]
          have h0 : (⟨base - base, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
          rw [h0]; rfl
        · by_cases hr : base + 1 ≤ j ∧ j < base + 1 + k
          · have h1 : base ≤ j ∧ j < base + (k + 1) := by omega
            rw [dite_eq_left hr, dite_eq_left h1]
            have hfin :
                (⟨j - base, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨j - (base + 1), by omega⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hfin]; rfl
          · have h1 : ¬ (base ≤ j ∧ j < base + (k + 1)) := by omega
            rw [dite_eq_right hr, dite_eq_right h1, Function.update_of_ne hjb]
      rwa [← hst]
    · rintro ⟨bs, h⟩
      refine ⟨bs 0, fun i ↦ bs i.succ, ?_⟩
      have hst : (ρ.setKleene base (bs 0)).setKleeneBlock (base + 1) (fun i ↦ bs i.succ) =
          ρ.setKleeneBlock base bs := by
        cases ρ; simp only [SpecEnv.setKleeneBlock, SpecEnv.setKleene_def]; congr 1; funext j
        by_cases hjb : j = base
        · subst j
          have h1 : base ≤ base ∧ base < base + (k + 1) := by omega
          have h2 : ¬ (base + 1 ≤ base ∧ base < base + 1 + k) := by omega
          rw [dite_eq_right h2, dite_eq_left h1, Function.update_self]
          have h0 : (⟨base - base, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
          rw [h0]
        · by_cases hr : base + 1 ≤ j ∧ j < base + 1 + k
          · have h1 : base ≤ j ∧ j < base + (k + 1) := by omega
            rw [dite_eq_left hr, dite_eq_left h1]
            have hfin :
                (⟨j - base, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨j - (base + 1), by omega⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hfin]
          · have h1 : ¬ (base ≤ j ∧ j < base + (k + 1)) := by omega
            rw [dite_eq_right hr, dite_eq_right h1, Function.update_of_ne hjb]
      rwa [hst]

theorem envAgreesWithState_setKleeneBlock_fresh {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {base k : ℕ} (hb : ctxSpecBound Γ ≤ base) (bs : Fin k → Kleene) :
    EnvAgreesWithState σ (ρ.setKleeneBlock base bs) := by
  refine ⟨hag.1, fun {x} hx ↦ ?_, hag.2.2.1, hag.2.2.2⟩
  have hlt := lt_of_lt_of_le (lt_ctxSpecBound_of_lookup hx).1 hb
  have hn : ¬ (base ≤ x ∧ x < base + k) := fun h ↦ absurd (lt_of_lt_of_le hlt h.1) (lt_irrefl _)
  simp [SpecEnv.setKleeneBlock, hn, hag.2.1 hx]

theorem eval_specIntTerm_setKleeneBlock (ρ : SpecEnv) (base k : ℕ) (bs : Fin k → Kleene)
    (out : SpecIntTerm) : out.eval (ρ.setKleeneBlock base bs) = out.eval ρ :=
  SpecIntTerm.eval_congr_of_freeVars (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem SpecValTerm.eval_int (ρ : SpecEnv) (t : SpecIntTerm) :
    SpecValTerm.eval ρ (τ := .int) t = t.eval ρ := rfl
theorem SpecValTerm.eval_real (ρ : SpecEnv) (t : SpecRealTerm) :
    SpecValTerm.eval ρ (τ := .real) t = t.eval ρ := rfl
theorem SpecValTerm.eval_kleene (ρ : SpecEnv) (t : SpecKleeneTerm) :
    SpecValTerm.eval ρ (τ := .kleene) t = t.eval ρ := rfl
theorem SpecValTerm.eval_realArr (ρ : SpecEnv) {n : ℕ+} (ts : Fin n.val → SpecRealTerm) :
    SpecValTerm.eval ρ (τ := .realArr n) ts = fun i ↦ (ts i).eval ρ := rfl

theorem SpecValTerm.toInput_int (t : SpecIntTerm) :
    SpecValTerm.toInput (τ := .int) t = t := rfl
theorem SpecValTerm.toInput_real (t : SpecRealTerm) :
    SpecValTerm.toInput (τ := .real) t = t := rfl
theorem SpecValTerm.toInput_realArr (n : ℕ+) (ts : Fin n.val → SpecRealTerm) :
    SpecValTerm.toInput (τ := .realArr n) ts = ts := rfl

theorem SpecKleeneTerm.varBound_var (k : ℕ) : (SpecKleeneTerm.var k).varBound = k + 1 := rfl
theorem SpecKleeneTerm.varBound_ff : SpecKleeneTerm.ff.varBound = 0 := rfl
theorem SpecKleeneTerm.varBound_uu : SpecKleeneTerm.uu.varBound = 0 := rfl
theorem SpecKleeneTerm.varBound_tt : SpecKleeneTerm.tt.varBound = 0 := rfl
theorem SpecKleeneTerm.varBound_kneg (t : SpecKleeneTerm) :
    (SpecKleeneTerm.kneg t).varBound = t.varBound := rfl
theorem SpecKleeneTerm.varBound_kland (t₁ t₂ : SpecKleeneTerm) :
    (SpecKleeneTerm.kland t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
theorem SpecKleeneTerm.varBound_klor (t₁ t₂ : SpecKleeneTerm) :
    (SpecKleeneTerm.klor t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl

theorem SpecIntTerm.varBound_var (k : ℕ) : (SpecIntTerm.var k).varBound = k + 1 := rfl
theorem SpecIntTerm.varBound_zero : SpecIntTerm.zero.varBound = 0 := rfl
theorem SpecIntTerm.varBound_one : SpecIntTerm.one.varBound = 0 := rfl
theorem SpecIntTerm.varBound_add (t₁ t₂ : SpecIntTerm) :
    (SpecIntTerm.add t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
theorem SpecIntTerm.varBound_sub (t₁ t₂ : SpecIntTerm) :
    (SpecIntTerm.sub t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
theorem SpecIntTerm.varBound_neg (t : SpecIntTerm) :
    (SpecIntTerm.neg t).varBound = t.varBound := rfl
theorem SpecIntTerm.varBound_floorLog2Abs (r : SpecRealTerm) :
    (SpecIntTerm.floorLog2Abs r).varBound = r.varBound := rfl

theorem SpecRealTerm.varBound_var (k : ℕ) : (SpecRealTerm.var k).varBound = k + 1 := rfl
theorem SpecRealTerm.varBound_zero : SpecRealTerm.zero.varBound = 0 := rfl
theorem SpecRealTerm.varBound_one : SpecRealTerm.one.varBound = 0 := rfl
theorem SpecRealTerm.varBound_add (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.add t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
theorem SpecRealTerm.varBound_sub (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.sub t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
theorem SpecRealTerm.varBound_mul (t₁ t₂ : SpecRealTerm) :
    (SpecRealTerm.mul t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
theorem SpecRealTerm.varBound_neg (t : SpecRealTerm) :
    (SpecRealTerm.neg t).varBound = t.varBound := rfl
theorem SpecRealTerm.varBound_iota (t : SpecIntTerm) :
    (SpecRealTerm.iota t).varBound = t.varBound := rfl

theorem SpecValTerm.varBound_int (t : SpecIntTerm) :
    SpecValTerm.varBound (τ := .int) t = t.varBound := rfl
theorem SpecValTerm.varBound_real (t : SpecRealTerm) :
    SpecValTerm.varBound (τ := .real) t = t.varBound := rfl
theorem SpecValTerm.varBound_kleene (t : SpecKleeneTerm) :
    SpecValTerm.varBound (τ := .kleene) t = t.varBound := rfl
theorem SpecValTerm.varBound_realArr (n : ℕ+) (ts : Fin n.val → SpecRealTerm) :
    SpecValTerm.varBound (τ := .realArr n) ts =
      (List.finRange n.val).foldr (fun i acc ↦ max (ts i).varBound acc) 0 := rfl

theorem freshValTerm_int (base : ℕ) : freshValTerm base .int = (.var base, base + 1) := rfl
theorem freshValTerm_real (base : ℕ) : freshValTerm base .real = (.var base, base + 1) := rfl
theorem freshValTerm_kleene (base : ℕ) : freshValTerm base .kleene = (.var base, base + 1) := rfl
theorem freshValTerm_realArr (base : ℕ) (n : ℕ+) :
    freshValTerm base (.realArr n) = (fun i ↦ .var (base + i.val), base + n.val) := rfl

theorem freshInputArgs_nil (base : ℕ) : freshInputArgs base [] = (PUnit.unit, base) := rfl
theorem freshInputArgs_cons (base : ℕ) (τ : InputTy) (rest : List InputTy) :
    freshInputArgs base (τ :: rest) =
      let (t, b1) := freshValTerm base τ.toTy
      let (ts, b2) := freshInputArgs b1 rest
      ((SpecValTerm.toInput t, ts), b2) := rfl

theorem SpecEnv.setValBlock_int (ρ : SpecEnv) (base : ℕ) (z : ℤ) :
    ρ.setValBlock base (τ := .int) z = ρ.setInt base z := rfl
theorem SpecEnv.setValBlock_real (ρ : SpecEnv) (base : ℕ) (r : ℝ) :
    ρ.setValBlock base (τ := .real) r = ρ.setReal base r := rfl
theorem SpecEnv.setValBlock_kleene (ρ : SpecEnv) (base : ℕ) (b : Kleene) :
    ρ.setValBlock base (τ := .kleene) b = ρ.setKleene base b := rfl
theorem SpecEnv.setValBlock_realArr (ρ : SpecEnv) (base : ℕ) {n : ℕ+} (arr : Fin n.val → ℝ) :
    ρ.setValBlock base (τ := .realArr n) arr =
      { ρ with realVar := fun k ↦
          if h : base ≤ k ∧ k < base + n.val then arr ⟨k - base, by omega⟩ else ρ.realVar k } :=
  rfl

theorem SpecEnv.setKleeneBlock_def (ρ : SpecEnv) (base : ℕ) {k : ℕ} (bs : Fin k → Kleene) :
    ρ.setKleeneBlock base bs =
      { ρ with kleeneVar := fun j ↦
          if h : base ≤ j ∧ j < base + k then bs ⟨j - base, by omega⟩ else ρ.kleeneVar j } :=
  rfl

theorem forallKleeneBlock_def {sig : ExtSig} (base k : ℕ) (φ : SpecFormula sig) :
    forallKleeneBlock base k φ = .not (existsKleeneBlock base k (.not φ)) := rfl

end Papers.arxiv_1608_05787
