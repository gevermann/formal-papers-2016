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

import Mathlib.Data.Finset.Max

/-!
# Modal $\mu$-Calculus Semantics, Alternation Depth, Examples, and Normal Form

Develops the theory of Section 4 of `arXiv:1602.00912`:

## Main results

- `MuFormula.eval_mono_of_positiveIn`, `MuFormula.eval_mu_eq_lfp`, `MuFormula.eval_nu_eq_gfp`,
  `MuFormula.eval_mu_unfold`, `MuFormula.eval_nu_unfold`: monotonicity and Knaster–Tarski
  fixpoint semantics (`main.tex:410-448`).
- `MuFormula.alternationDepth_le_of_mem_subformulas` (`main.tex:344`): alternation depth is
  monotone in subformulas.
- `example_alternationDepth_one`, `example_alternationDepth_two` (`main.tex:345-347`): verified
  alternation-depth examples.
- `example_eval_mu_box_iff_no_inf_path` (`main.tex:450-458`): `μ p . □ p` characterizes worlds
  from which every path is finite.
- `MuFormula.NormalForm` hereditary closure and `MuFormula.exists_normalForm_equiv`: every
  well-formed `MuFormula ℕ` has a semantically equivalent normal-form formula preserving
  alternation depth and size.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

namespace MuFormula

/-! ### Free Variables, Locality, and Monotonicity -/

/-- Evaluation depends only on the accessibility relation and the interpretation of free
variables. -/
theorem eval_eq_of_agree_freeVars {P S : Type*} [DecidableEq P]
    {K₁ K₂ : TransitionSystem P S} {φ : MuFormula P}
    (hrel : K₁.rel = K₂.rel)
    (hfree : ∀ p ∈ φ.freeVars, K₁.propSet p = K₂.propSet p) :
    eval K₁ φ = eval K₂ φ := by
  induction φ generalizing K₁ K₂ with
  | bot => simp
  | top => simp
  | var p => simp [hfree p (by simp)]
  | negVar p =>
    simp only [eval_negVar, hfree p (by simp)]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval_or]
    rw [ih₁ hrel (fun p hp => hfree p (by simp [hp])),
      ih₂ hrel (fun p hp => hfree p (by simp [hp]))]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval_and]
    rw [ih₁ hrel (fun p hp => hfree p (by simp [hp])),
      ih₂ hrel (fun p hp => hfree p (by simp [hp]))]
  | box φ ih =>
    ext s
    simp only [mem_eval_box, hrel, ih hrel hfree]
  | diamond φ ih =>
    ext s
    simp only [mem_eval_diamond, hrel, ih hrel hfree]
  | mu p φ ih =>
    rw [eval_mu, eval_mu]
    congr 1
    ext S'
    simp only [Set.mem_ofPred_eq]
    have hEq : eval (K₁.updateLabel p S') φ = eval (K₂.updateLabel p S') φ := by
      refine ih (by simpa using hrel) fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp; simp
      · simp only [TransitionSystem.propSet_updateLabel_ne _ hqp]
        exact hfree q (by simp [hq, hqp])
    rw [hEq]
  | nu p φ ih =>
    rw [eval_nu, eval_nu]
    congr 1
    ext S'
    simp only [Set.mem_ofPred_eq]
    have hEq : eval (K₁.updateLabel p S') φ = eval (K₂.updateLabel p S') φ := by
      refine ih (by simpa using hrel) fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp; simp
      · simp only [TransitionSystem.propSet_updateLabel_ne _ hqp]
        exact hfree q (by simp [hq, hqp])
    rw [hEq]

/-- Updating a variable not free in `φ` does not change `eval K φ`. -/
theorem eval_updateLabel_of_notMem_freeVars {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) {p : P} {φ : MuFormula P} (hp : p ∉ φ.freeVars) (S' : Set S) :
    eval (K.updateLabel p S') φ = eval K φ := by
  refine eval_eq_of_agree_freeVars (by simp) fun q hq => ?_
  have hqp : q ≠ p := fun h => hp (h ▸ hq)
  exact K.propSet_updateLabel_ne hqp S'

/-- Monotonicity of `eval` in any variable occurring only positively in `φ`. -/
theorem eval_mono_of_positiveIn {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) {p : P} {φ : MuFormula P} (hpos : φ.PositiveIn p)
    {S₁ S₂ : Set S} (hsub : S₁ ⊆ S₂) :
    eval (K.updateLabel p S₁) φ ⊆ eval (K.updateLabel p S₂) φ := by
  induction φ generalizing K S₁ S₂ with
  | bot => simp
  | top => simp
  | var q =>
    by_cases hqp : q = p
    · subst hqp; simpa
    · simp [hqp]
  | negVar q =>
    have hqp : q ≠ p := hpos
    simp [hqp]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval_or]
    exact Set.union_subset_union (ih₁ K hpos.1 hsub) (ih₂ K hpos.2 hsub)
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval_and]
    exact Set.inter_subset_inter (ih₁ K hpos.1 hsub) (ih₂ K hpos.2 hsub)
  | box φ ih =>
    intro s hs
    rw [mem_eval_box] at hs ⊢
    intro s' hr
    simp only [TransitionSystem.updateLabel_rel] at hr
    exact ih K hpos hsub (hs s' (by simpa using hr))
  | diamond φ ih =>
    intro s hs
    rw [mem_eval_diamond] at hs ⊢
    rcases hs with ⟨s', hr, hs'⟩
    simp only [TransitionSystem.updateLabel_rel] at hr
    exact ⟨s', by simpa using hr, ih K hpos hsub hs'⟩
  | mu q φ ih =>
    by_cases hqp : q = p
    · subst hqp
      simp only [eval_mu]
      have hsame : ∀ T,
          (K.updateLabel q S₁).updateLabel q T = (K.updateLabel q S₂).updateLabel q T :=
        fun T => by rw [TransitionSystem.updateLabel_updateLabel_same,
          TransitionSystem.updateLabel_updateLabel_same]
      simp [hsame]
    · have hpos' : φ.PositiveIn p := hpos.resolve_left hqp
      intro s hs
      rw [eval_mu, Set.mem_sInter] at hs ⊢
      intro T hT
      refine hs T ?_
      change eval ((K.updateLabel p S₁).updateLabel q T) φ ⊆ T
      have hT' : eval ((K.updateLabel p S₂).updateLabel q T) φ ⊆ T := hT
      rw [TransitionSystem.updateLabel_updateLabel_comm K (Ne.symm hqp)] at hT' ⊢
      exact (ih (K.updateLabel q T) hpos' hsub).trans hT'
  | nu q φ ih =>
    by_cases hqp : q = p
    · subst hqp
      simp only [eval_nu]
      have hsame : ∀ T,
          (K.updateLabel q S₁).updateLabel q T = (K.updateLabel q S₂).updateLabel q T :=
        fun T => by rw [TransitionSystem.updateLabel_updateLabel_same,
          TransitionSystem.updateLabel_updateLabel_same]
      simp [hsame]
    · have hpos' : φ.PositiveIn p := hpos.resolve_left hqp
      intro s hs
      rw [eval_nu, Set.mem_sUnion] at hs ⊢
      obtain ⟨T, hT, hsT⟩ := hs
      refine ⟨T, ?_, hsT⟩
      change T ⊆ eval ((K.updateLabel p S₂).updateLabel q T) φ
      have hT' : T ⊆ eval ((K.updateLabel p S₁).updateLabel q T) φ := hT
      rw [TransitionSystem.updateLabel_updateLabel_comm K (Ne.symm hqp)] at hT' ⊢
      exact hT'.trans (ih (K.updateLabel q T) hpos' hsub)

/-- The monotone semantic operator `S' ↦ ‖φ‖_{K[p ↦ S']}` for a formula positive in `p`. -/
noncomputable def evalOrderHom {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    Set S →o Set S where
  toFun S' := eval (K.updateLabel p S') φ
  monotone' _ _ hsub := eval_mono_of_positiveIn K hpos hsub

/-- Least-fixpoint semantics equals `OrderHom.lfp` (`main.tex:442`). -/
theorem eval_mu_eq_lfp {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    eval K (.mu p φ) = (evalOrderHom K p φ hpos).lfp := by
  apply le_antisymm
  · rw [eval_mu]
    exact Set.sInter_subset_of_mem (evalOrderHom K p φ hpos).map_lfp.le
  · rw [eval_mu, Set.subset_sInter_iff]
    intro T hT
    exact OrderHom.lfp_le _ hT

/-- Greatest-fixpoint semantics equals `OrderHom.gfp` (`main.tex:443`). -/
theorem eval_nu_eq_gfp {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    eval K (.nu p φ) = (evalOrderHom K p φ hpos).gfp := by
  apply le_antisymm
  · rw [eval_nu, Set.sUnion_subset_iff]
    intro T hT
    exact OrderHom.le_gfp _ hT
  · rw [eval_nu]
    exact Set.subset_sUnion_of_mem (evalOrderHom K p φ hpos).map_gfp.ge

/-- Fixpoint unfolding law `‖μ p. φ‖_K = ‖φ‖_{K[p ↦ ‖μ p. φ‖_K]}`. -/
theorem eval_mu_unfold {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    eval K (.mu p φ) = eval (K.updateLabel p (eval K (.mu p φ))) φ := by
  rw [eval_mu_eq_lfp K p φ hpos]
  exact (evalOrderHom K p φ hpos).map_lfp.symm

/-- Fixpoint unfolding law `‖ν p. φ‖_K = ‖φ‖_{K[p ↦ ‖ν p. φ‖_K]}`. -/
theorem eval_nu_unfold {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    eval K (.nu p φ) = eval (K.updateLabel p (eval K (.nu p φ))) φ := by
  rw [eval_nu_eq_gfp K p φ hpos]
  exact (evalOrderHom K p φ hpos).map_gfp.symm

/-- On a finite transition system, `‖μ p. φ‖_K` is the union of the ascending chain from `∅`
(`main.tex:446`). -/
theorem eval_mu_eq_sSup_iterate_finite {P S : Type*} [DecidableEq P] [Finite S]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    eval K (.mu p φ) = ⨆ n : ℕ, (evalOrderHom K p φ hpos)^[n] ∅ := by
  rw [eval_mu_eq_lfp K p φ hpos]
  exact lfp_eq_sSup_iterate_finite (evalOrderHom K p φ hpos)

/-- On a finite transition system, `‖ν p. φ‖_K` is the intersection of the descending chain from
`Set.univ` (`main.tex:448`). -/
theorem eval_nu_eq_sInf_iterate_finite {P S : Type*} [DecidableEq P] [Finite S]
    (K : TransitionSystem P S) (p : P) (φ : MuFormula P) (hpos : φ.PositiveIn p) :
    eval K (.nu p φ) = ⨅ n : ℕ, (evalOrderHom K p φ hpos)^[n] Set.univ := by
  rw [eval_nu_eq_gfp K p φ hpos]
  exact gfp_eq_sInf_iterate_finite (evalOrderHom K p φ hpos)

/-! ### Alternation Depth Properties and Section 4 Examples -/

/-- Alternation depth of any subformula is at most the alternation depth of the formula
(`main.tex:344`). -/
theorem alternationDepth_le_of_mem_subformulas {P : Type*} [DecidableEq P]
    {φ θ : MuFormula P} (h : θ ∈ φ.subformulas) :
    θ.alternationDepth ≤ φ.alternationDepth := by
  induction φ generalizing θ with
  | bot | top | var _ | negVar _ =>
    simp only [subformulas_bot, subformulas_top, subformulas_var, subformulas_negVar,
      Finset.mem_singleton] at h
    subst h; exact le_rfl
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact le_rfl
    · exact (ih₁ h₁).trans (by simp)
    · exact (ih₂ h₂).trans (by simp)
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact le_rfl
    · exact (ih₁ h₁).trans (by simp)
    · exact (ih₂ h₂).trans (by simp)
  | box φ ih | diamond φ ih =>
    simp only [subformulas_box, subformulas_diamond, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact le_rfl
    · exact (ih h').trans (by simp)
  | mu p ψ ih =>
    simp only [subformulas_mu, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact le_rfl
    · refine (ih h').trans ?_
      rw [alternationDepth_mu]
      exact (le_max_right 1 _).trans (le_max_left _ _)
  | nu p ψ ih =>
    simp only [subformulas_nu, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact le_rfl
    · refine (ih h').trans ?_
      rw [alternationDepth_nu]
      exact (le_max_right 1 _).trans (le_max_left _ _)

/-- A nested `ν`-subformula with `p` free increases the alternation depth of `μ p . ψ`. -/
theorem alternationDepth_succ_le_mu {P : Type*} [DecidableEq P]
    {p p' : P} {ψ ψ' : MuFormula P}
    (hmem : MuFormula.nu p' ψ' ∈ ψ.subformulas)
    (hfree : p ∈ (MuFormula.nu p' ψ').freeVars) :
    (MuFormula.nu p' ψ').alternationDepth + 1 ≤ (MuFormula.mu p ψ).alternationDepth := by
  rw [alternationDepth_mu]
  refine le_trans ?_ (le_max_right _ _)
  have hsup := Finset.le_sup (f := fun x : { θ // θ ∈ ψ.subformulas } =>
    match x.1, x.2 with
    | .nu p'' ψ'', hθ' =>
        have hlt : (MuFormula.nu p'' ψ'').size < (MuFormula.mu p ψ).size := by
          have hsz := size_le_of_mem_subformulas hθ'
          simp only [size_mu] at hsz ⊢
          omega
        if p ∈ freeVars (.nu p'' ψ'') then alternationDepth (.nu p'' ψ'') + 1 else 0
    | _, _ => 0) (Finset.mem_attach ψ.subformulas ⟨.nu p' ψ', hmem⟩)
  simp only [hfree, ↓reduceIte] at hsup
  refine hsup.trans (le_of_eq ?_)
  congr 1

/-- A nested `μ`-subformula with `p` free increases the alternation depth of `ν p . ψ`. -/
theorem alternationDepth_succ_le_nu {P : Type*} [DecidableEq P]
    {p p' : P} {ψ ψ' : MuFormula P}
    (hmem : MuFormula.mu p' ψ' ∈ ψ.subformulas)
    (hfree : p ∈ (MuFormula.mu p' ψ').freeVars) :
    (MuFormula.mu p' ψ').alternationDepth + 1 ≤ (MuFormula.nu p ψ).alternationDepth := by
  rw [alternationDepth_nu]
  refine le_trans ?_ (le_max_right _ _)
  have hsup := Finset.le_sup (f := fun x : { θ // θ ∈ ψ.subformulas } =>
    match x.1, x.2 with
    | .mu p'' ψ'', hθ' =>
        have hlt : (MuFormula.mu p'' ψ'').size < (MuFormula.nu p ψ).size := by
          have hsz := size_le_of_mem_subformulas hθ'
          simp only [size_nu] at hsz ⊢
          omega
        if p ∈ freeVars (.mu p'' ψ'') then alternationDepth (.mu p'' ψ'') + 1 else 0
    | _, _ => 0) (Finset.mem_attach ψ.subformulas ⟨.mu p' ψ', hmem⟩)
  simp only [hfree, ↓reduceIte] at hsup
  refine hsup.trans (le_of_eq ?_)
  congr 1

/-- Any fixpoint formula has positive alternation depth (`≥ 1`). -/
theorem alternationDepth_pos_of_isFixpoint {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (h : φ.isFixpoint = true) : 0 < φ.alternationDepth := by
  cases φ with
  | mu p ψ =>
    rw [alternationDepth_mu]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) (le_max_left _ _))
  | nu p ψ =>
    rw [alternationDepth_nu]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) (le_max_left _ _))
  | _ => simp at h

/-- **Section 4 Example 1a** (`main.tex:345-347`):
`α(μ p₁ (ν p₁ (p₀ ∧ p₁) ∨ ◇ p₁)) = 1`. -/
theorem example_alternationDepth_one :
    (MuFormula.mu (0 : ℕ)
      (.or (.nu 0 (.and (.var 1) (.var 0))) (.diamond (.var 0)))).alternationDepth = 1 := by
  have h0 : (MuFormula.and (.var (1 : ℕ)) (.var 0)).alternationDepth = 0 := by
    simp only [alternationDepth_and, alternationDepth_var, max_self]
  have h1 : (MuFormula.nu (0 : ℕ) (.and (.var 1) (.var 0))).alternationDepth = 1 := by
    rw [alternationDepth_nu, h0]
    refine le_antisymm (max_le (max_le le_rfl (by omega)) ?_)
      (le_trans (le_max_left 1 _) (le_max_left _ _))
    refine Finset.sup_le fun ⟨a, ha⟩ _ => ?_
    simp only [subformulas_and, subformulas_var, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact Nat.zero_le _
  have h2 : (MuFormula.or (.nu (0 : ℕ) (.and (.var 1) (.var 0)))
      (.diamond (.var 0))).alternationDepth = 1 := by
    rw [alternationDepth_or, h1, alternationDepth_diamond, alternationDepth_var]; rfl
  rw [alternationDepth_mu, h2]
  refine le_antisymm (max_le (max_le le_rfl le_rfl) ?_)
    (le_trans (le_max_left 1 _) (le_max_left _ _))
  refine Finset.sup_le fun ⟨a, ha⟩ _ => ?_
  simp only [subformulas_or, subformulas_nu, subformulas_and, subformulas_diamond,
    subformulas_var, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_assoc] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.zero_le _
  · simp
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **Section 4 Example 1b** (`main.tex:346-347`):
`α(ν p₂ (μ p₁ ((p₂ ∧ p₀) ∨ p₁))) = 2`. -/
theorem example_alternationDepth_two :
    (MuFormula.nu (2 : ℕ)
      (.mu 1 (.or (.and (.var 2) (.var 0)) (.var 1)))).alternationDepth = 2 := by
  have h0 : (MuFormula.or (.and (.var (2 : ℕ)) (.var 0)) (.var 1)).alternationDepth = 0 := by
    simp only [alternationDepth_or, alternationDepth_and, alternationDepth_var, max_self]
  have h1 : (MuFormula.mu (1 : ℕ)
      (.or (.and (.var 2) (.var 0)) (.var 1))).alternationDepth = 1 := by
    rw [alternationDepth_mu, h0]
    refine le_antisymm (max_le (max_le le_rfl (by omega)) ?_)
      (le_trans (le_max_left 1 _) (le_max_left _ _))
    refine Finset.sup_le fun ⟨a, ha⟩ _ => ?_
    simp only [subformulas_or, subformulas_and, subformulas_var, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton, or_assoc] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact Nat.zero_le _
  refine le_antisymm ?_ ?_
  · rw [alternationDepth_nu, h1]
    refine max_le (max_le (by omega) (by omega)) (Finset.sup_le fun ⟨a, ha⟩ _ => ?_)
    simp only [subformulas_mu, subformulas_or, subformulas_and, subformulas_var,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_assoc] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only
      split_ifs
      · rw [h1]
      · omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · have hstep := alternationDepth_succ_le_nu (p := (2 : ℕ)) (p' := 1)
      (ψ := .mu 1 (.or (.and (.var 2) (.var 0)) (.var 1)))
      (ψ' := .or (.and (.var 2) (.var 0)) (.var 1))
      (self_mem_subformulas _) (by decide)
    omega

/-- **Section 4 Example 2** (`main.tex:450-458`): For any transition system `K` and state `s_I`,
`s_I ∈ ‖μ p (□ p)‖_K` iff there is no infinite path in `K` starting at `s_I` (equivalently,
all paths starting at `s_I` are finite / `Acc (fun s' s => K.rel s s') s_I`). -/
theorem example_eval_mu_box_iff_no_inf_path {P S : Type*} [DecidableEq P]
    (K : TransitionSystem P S) (p : P) (s_I : S) :
    s_I ∈ eval K (.mu p (.box (.var p))) ↔
      ¬ ∃ seq : ωSequence S, seq 0 = s_I ∧ ∀ i, K.rel (seq i) (seq (i + 1)) := by
  let S_fin : Set S :=
    { s | ¬ ∃ seq : ωSequence S, seq 0 = s ∧ ∀ i, K.rel (seq i) (seq (i + 1)) }
  constructor
  · intro hs ⟨seq, h0, hstep⟩
    have hclosed : eval (K.updateLabel p S_fin) (.box (.var p)) ⊆ S_fin := by
      intro s hbox ⟨seq', h0', hstep'⟩
      have hrel0 : K.rel s (seq' 1) := h0' ▸ hstep' 0
      rw [mem_eval_box] at hbox
      have hmem1 : seq' 1 ∈ S_fin := by
        simpa using hbox (seq' 1) (by simpa using hrel0)
      exact hmem1 ⟨seq'.drop 1, rfl, fun i => hstep' (i + 1)⟩
    rw [eval_mu, Set.mem_sInter] at hs
    exact hs S_fin hclosed ⟨seq, h0, hstep⟩
  · intro hnoinf
    rw [eval_mu, Set.mem_sInter]
    intro T hT
    by_contra hnotT
    classical
    have hstep_out : ∀ s, s ∉ T → ∃ s', K.rel s s' ∧ s' ∉ T := by
      intro s hsT
      by_contra h
      push Not at h
      have hmem : s ∈ eval (K.updateLabel p T) (.box (.var p)) := by
        simpa using h
      exact hsT (hT hmem)
    let next : S → S := fun s =>
      if h : ∃ s', K.rel s s' ∧ s' ∉ T then h.choose else s
    let seq : ωSequence S := ⟨fun n => next^[n] s_I⟩
    have hseq_succ : ∀ n, seq (n + 1) = next (seq n) := fun n =>
      Function.iterate_succ_apply' next n s_I
    have hnot_all : ∀ n, seq n ∉ T := by
      intro n
      induction n with
      | zero => exact hnotT
      | succ k ih =>
        have hex := hstep_out (seq k) ih
        have heq : seq (k + 1) = hex.choose := by
          rw [hseq_succ k]; simp [next, hex]
        rw [heq]; exact hex.choose_spec.2
    have hrel_all : ∀ n, K.rel (seq n) (seq (n + 1)) := by
      intro n
      have hex := hstep_out (seq n) (hnot_all n)
      have heq : seq (n + 1) = hex.choose := by
        rw [hseq_succ n]; simp [next, hex]
      rw [heq]; exact hex.choose_spec.1
    exact hnoinf ⟨seq, rfl, hrel_all⟩

/-! ### Normal Form Structure and Hereditary Properties -/

theorem boundVars_subset_of_mem_subformulas {P : Type*} [DecidableEq P]
    {φ θ : MuFormula P} (h : θ ∈ φ.subformulas) : θ.boundVars ⊆ φ.boundVars := by
  induction φ generalizing θ with
  | bot | top | var _ | negVar _ =>
    simp only [subformulas_bot, subformulas_top, subformulas_var, subformulas_negVar,
      Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas_or, subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.refl _
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | box φ ih | diamond φ ih =>
    simp only [subformulas_box, subformulas_diamond, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact ih h'
  | mu p φ ih | nu p φ ih =>
    simp only [subformulas_mu, subformulas_nu, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact (ih h').trans (Finset.subset_insert _ _)

theorem mem_boundVars_iff_exists_binder {P : Type*} [DecidableEq P]
    {φ : MuFormula P} {p : P} :
    p ∈ φ.boundVars ↔ ∃ θ ∈ φ.subformulas, θ.boundVar? = some p := by
  induction φ with
  | bot | top | var _ | negVar _ =>
    simp
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [boundVars_or, boundVars_and, Finset.mem_union, ih₁, ih₂, subformulas_or,
      subformulas_and, Finset.mem_insert, exists_eq_or_imp, boundVar?_or, boundVar?_and,
      reduceCtorEq, false_or]
    constructor
    · rintro (⟨θ, hθ, hb⟩ | ⟨θ, hθ, hb⟩)
      · exact ⟨θ, Or.inl hθ, hb⟩
      · exact ⟨θ, Or.inr hθ, hb⟩
    · rintro ⟨θ, hθ | hθ, hb⟩
      · exact Or.inl ⟨θ, hθ, hb⟩
      · exact Or.inr ⟨θ, hθ, hb⟩
  | box φ ih | diamond φ ih =>
    simp [ih]
  | mu q φ ih | nu q φ ih =>
    simp [ih, exists_eq_or_imp, eq_comm]

theorem NormalForm.of_or_left {P : Type*} [DecidableEq P] {φ₁ φ₂ : MuFormula P}
    (h : NormalForm (.or φ₁ φ₂)) : NormalForm φ₁ := by
  have hsub : φ₁.subformulas ⊆ (MuFormula.or φ₁ φ₂).subformulas :=
    subformulas_subset_of_mem (by simp)
  refine ⟨h.wellFormed.1, fun θ₁ h1 θ₂ h2 p hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) p hb1 hb2, ?_⟩
  exact h.disjointFreeBound.mono Finset.subset_union_left Finset.subset_union_left

theorem NormalForm.of_or_right {P : Type*} [DecidableEq P] {φ₁ φ₂ : MuFormula P}
    (h : NormalForm (.or φ₁ φ₂)) : NormalForm φ₂ := by
  have hsub : φ₂.subformulas ⊆ (MuFormula.or φ₁ φ₂).subformulas :=
    subformulas_subset_of_mem (by simp)
  refine ⟨h.wellFormed.2, fun θ₁ h1 θ₂ h2 p hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) p hb1 hb2, ?_⟩
  exact h.disjointFreeBound.mono Finset.subset_union_right Finset.subset_union_right

theorem NormalForm.of_and_left {P : Type*} [DecidableEq P] {φ₁ φ₂ : MuFormula P}
    (h : NormalForm (.and φ₁ φ₂)) : NormalForm φ₁ := by
  have hsub : φ₁.subformulas ⊆ (MuFormula.and φ₁ φ₂).subformulas :=
    subformulas_subset_of_mem (by simp)
  refine ⟨h.wellFormed.1, fun θ₁ h1 θ₂ h2 p hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) p hb1 hb2, ?_⟩
  exact h.disjointFreeBound.mono Finset.subset_union_left Finset.subset_union_left

theorem NormalForm.of_and_right {P : Type*} [DecidableEq P] {φ₁ φ₂ : MuFormula P}
    (h : NormalForm (.and φ₁ φ₂)) : NormalForm φ₂ := by
  have hsub : φ₂.subformulas ⊆ (MuFormula.and φ₁ φ₂).subformulas :=
    subformulas_subset_of_mem (by simp)
  refine ⟨h.wellFormed.2, fun θ₁ h1 θ₂ h2 p hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) p hb1 hb2, ?_⟩
  exact h.disjointFreeBound.mono Finset.subset_union_right Finset.subset_union_right

theorem NormalForm.of_box {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (h : NormalForm (.box φ)) : NormalForm φ := by
  have hsub : φ.subformulas ⊆ (MuFormula.box φ).subformulas :=
    subformulas_subset_of_mem (by simp)
  exact ⟨h.wellFormed, fun θ₁ h1 θ₂ h2 p hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) p hb1 hb2, h.disjointFreeBound⟩

theorem NormalForm.of_diamond {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (h : NormalForm (.diamond φ)) : NormalForm φ := by
  have hsub : φ.subformulas ⊆ (MuFormula.diamond φ).subformulas :=
    subformulas_subset_of_mem (by simp)
  exact ⟨h.wellFormed, fun θ₁ h1 θ₂ h2 p hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) p hb1 hb2, h.disjointFreeBound⟩

theorem NormalForm.notMem_boundVars_of_mu {P : Type*} [DecidableEq P] {p : P} {ψ : MuFormula P}
    (h : NormalForm (.mu p ψ)) : p ∉ ψ.boundVars := by
  intro hp
  obtain ⟨θ, hθ, hb⟩ := mem_boundVars_iff_exists_binder.mp hp
  have hmem : θ ∈ (MuFormula.mu p ψ).subformulas := by simp [hθ]
  have heq := h.uniqueBinder (.mu p ψ) (self_mem_subformulas _) θ hmem p rfl hb
  have hsz := size_le_of_mem_subformulas hθ
  rw [← heq] at hsz
  simp only [size_mu] at hsz
  omega

theorem NormalForm.notMem_boundVars_of_nu {P : Type*} [DecidableEq P] {p : P} {ψ : MuFormula P}
    (h : NormalForm (.nu p ψ)) : p ∉ ψ.boundVars := by
  intro hp
  obtain ⟨θ, hθ, hb⟩ := mem_boundVars_iff_exists_binder.mp hp
  have hmem : θ ∈ (MuFormula.nu p ψ).subformulas := by simp [hθ]
  have heq := h.uniqueBinder (.nu p ψ) (self_mem_subformulas _) θ hmem p rfl hb
  have hsz := size_le_of_mem_subformulas hθ
  rw [← heq] at hsz
  simp only [size_nu] at hsz
  omega

theorem NormalForm.of_mu {P : Type*} [DecidableEq P] {p : P} {ψ : MuFormula P}
    (h : NormalForm (.mu p ψ)) : NormalForm ψ := by
  have hsub : ψ.subformulas ⊆ (MuFormula.mu p ψ).subformulas :=
    subformulas_subset_of_mem (by simp)
  refine ⟨h.wellFormed.2, fun θ₁ h1 θ₂ h2 q hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) q hb1 hb2, ?_⟩
  rw [Finset.disjoint_left]
  intro q hqf hqb
  by_cases hqp : q = p
  · subst hqp; exact h.notMem_boundVars_of_mu hqb
  · have hqf' : q ∈ (MuFormula.mu p ψ).freeVars := by simp [hqf, hqp]
    have hqb' : q ∈ (MuFormula.mu p ψ).boundVars := by simp [hqb]
    exact Finset.disjoint_left.mp h.disjointFreeBound hqf' hqb'

theorem NormalForm.of_nu {P : Type*} [DecidableEq P] {p : P} {ψ : MuFormula P}
    (h : NormalForm (.nu p ψ)) : NormalForm ψ := by
  have hsub : ψ.subformulas ⊆ (MuFormula.nu p ψ).subformulas :=
    subformulas_subset_of_mem (by simp)
  refine ⟨h.wellFormed.2, fun θ₁ h1 θ₂ h2 q hb1 hb2 =>
    h.uniqueBinder θ₁ (hsub h1) θ₂ (hsub h2) q hb1 hb2, ?_⟩
  rw [Finset.disjoint_left]
  intro q hqf hqb
  by_cases hqp : q = p
  · subst hqp; exact h.notMem_boundVars_of_nu hqb
  · have hqf' : q ∈ (MuFormula.nu p ψ).freeVars := by simp [hqf, hqp]
    have hqb' : q ∈ (MuFormula.nu p ψ).boundVars := by simp [hqb]
    exact Finset.disjoint_left.mp h.disjointFreeBound hqf' hqb'

/-- `NormalForm` is hereditary to all subformulas. -/
theorem NormalForm.of_mem_subformulas {P : Type*} [DecidableEq P] {φ θ : MuFormula P}
    (h : NormalForm φ) (hmem : θ ∈ φ.subformulas) : NormalForm θ := by
  induction φ generalizing θ with
  | bot | top | var _ | negVar _ =>
    simp only [subformulas_bot, subformulas_top, subformulas_var, subformulas_negVar,
      Finset.mem_singleton] at hmem
    subst hmem; exact h
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with rfl | h₁ | h₂
    · exact h
    · exact ih₁ h.of_or_left h₁
    · exact ih₂ h.of_or_right h₂
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with rfl | h₁ | h₂
    · exact h
    · exact ih₁ h.of_and_left h₁
    · exact ih₂ h.of_and_right h₂
  | box φ ih =>
    simp only [subformulas_box, Finset.mem_insert] at hmem
    rcases hmem with rfl | h'
    · exact h
    · exact ih h.of_box h'
  | diamond φ ih =>
    simp only [subformulas_diamond, Finset.mem_insert] at hmem
    rcases hmem with rfl | h'
    · exact h
    · exact ih h.of_diamond h'
  | mu p ψ ih =>
    simp only [subformulas_mu, Finset.mem_insert] at hmem
    rcases hmem with rfl | h'
    · exact h
    · exact ih h.of_mu h'
  | nu p ψ ih =>
    simp only [subformulas_nu, Finset.mem_insert] at hmem
    rcases hmem with rfl | h'
    · exact h
    · exact ih h.of_nu h'

/-- Every variable occurring as `var p` in `φ` is either free or bound in `φ`. -/
theorem var_mem_free_or_bound {P : Type*} [DecidableEq P] {φ : MuFormula P} {p : P}
    (h : MuFormula.var p ∈ φ.subformulas) : p ∈ φ.freeVars ∨ p ∈ φ.boundVars := by
  induction φ with
  | bot | top | negVar _ => simp at h
  | var q =>
    simp only [subformulas_var, Finset.mem_singleton, MuFormula.var.injEq] at h
    subst h; left; simp
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas_or, subformulas_and, Finset.mem_insert, Finset.mem_union,
      reduceCtorEq, false_or] at h
    rcases h with h₁ | h₂
    · rcases ih₁ h₁ with hf | hb
      · exact Or.inl (by simp [hf])
      · exact Or.inr (by simp [hb])
    · rcases ih₂ h₂ with hf | hb
      · exact Or.inl (by simp [hf])
      · exact Or.inr (by simp [hb])
  | box φ ih | diamond φ ih =>
    simp only [subformulas_box, subformulas_diamond, Finset.mem_insert,
      reduceCtorEq, false_or] at h
    exact ih h
  | mu q ψ ih | nu q ψ ih =>
    simp only [subformulas_mu, subformulas_nu, Finset.mem_insert, reduceCtorEq, false_or] at h
    by_cases hqp : p = q
    · subst hqp; right; simp
    · rcases ih h with hf | hb
      · exact Or.inl (by simp [hf, hqp])
      · exact Or.inr (by simp [hb])

/-! ### $\alpha$-Renaming to Normal Form for `MuFormula ℕ` -/

/-- All variables (free or bound) occurring anywhere in a formula. -/
def allVars {P : Type*} [DecidableEq P] : MuFormula P → Finset P
  | .bot | .top => ∅
  | .var p | .negVar p => {p}
  | .or φ₁ φ₂ | .and φ₁ φ₂ => allVars φ₁ ∪ allVars φ₂
  | .box φ | .diamond φ => allVars φ
  | .mu p φ | .nu p φ => insert p (allVars φ)

theorem freeVars_subset_allVars {P : Type*} [DecidableEq P] (φ : MuFormula P) :
    φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | bot | top | var _ | negVar _ => exact Finset.Subset.refl _
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | box _ ih | diamond _ ih => exact ih
  | mu p ψ ih | nu p ψ ih =>
    intro x hx
    simp only [freeVars_mu, freeVars_nu, Finset.mem_erase] at hx
    exact Finset.mem_insert_of_mem (ih hx.2)

theorem boundVars_subset_allVars {P : Type*} [DecidableEq P] (φ : MuFormula P) :
    φ.boundVars ⊆ φ.allVars := by
  induction φ with
  | bot | top | var _ | negVar _ => simp [allVars]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | box _ ih | diamond _ ih => exact ih
  | mu p ψ ih | nu p ψ ih => exact Finset.insert_subset_insert p ih

/-- Environment-threading $\alpha$-renaming pass allocating distinct fresh bound variables
starting from `next` while renaming free variables according to `ρ`. -/
def toNormalFormAux (ρ : ℕ → ℕ) (next : ℕ) : MuFormula ℕ → MuFormula ℕ × ℕ
  | .bot => (.bot, next)
  | .top => (.top, next)
  | .var p => (.var (ρ p), next)
  | .negVar p => (.negVar (ρ p), next)
  | .or φ₁ φ₂ =>
    let r₁ := toNormalFormAux ρ next φ₁
    let r₂ := toNormalFormAux ρ r₁.2 φ₂
    (.or r₁.1 r₂.1, r₂.2)
  | .and φ₁ φ₂ =>
    let r₁ := toNormalFormAux ρ next φ₁
    let r₂ := toNormalFormAux ρ r₁.2 φ₂
    (.and r₁.1 r₂.1, r₂.2)
  | .box φ =>
    let r := toNormalFormAux ρ next φ
    (.box r.1, r.2)
  | .diamond φ =>
    let r := toNormalFormAux ρ next φ
    (.diamond r.1, r.2)
  | .mu p ψ =>
    let r := toNormalFormAux (Function.update ρ p next) (next + 1) ψ
    (.mu next r.1, r.2)
  | .nu p ψ =>
    let r := toNormalFormAux (Function.update ρ p next) (next + 1) ψ
    (.nu next r.1, r.2)

/-- Convert any `MuFormula ℕ` into an equivalent normal-form formula by freshly renaming all
bound variables above the maximum free variable. -/
def toNormalForm (φ : MuFormula ℕ) : MuFormula ℕ :=
  (toNormalFormAux id (φ.freeVars.sup id + 1) φ).1

theorem le_toNormalFormAux_snd (ρ : ℕ → ℕ) (next : ℕ) (φ : MuFormula ℕ) :
    next ≤ (toNormalFormAux ρ next φ).2 := by
  induction φ generalizing ρ next with
  | bot | top | var _ | negVar _ => exact le_rfl
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    exact (ih₁ ρ next).trans (ih₂ ρ (toNormalFormAux ρ next φ₁).2)
  | box φ ih | diamond φ ih => exact ih ρ next
  | mu p ψ ih | nu p ψ ih => exact Nat.le_of_succ_le (ih _ (next + 1))

theorem size_toNormalFormAux (ρ : ℕ → ℕ) (next : ℕ) (φ : MuFormula ℕ) :
    (toNormalFormAux ρ next φ).1.size = φ.size := by
  induction φ generalizing ρ next with
  | bot | top | var _ | negVar _ => rfl
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [toNormalFormAux, size, ih₁, ih₂]
  | box φ ih | diamond φ ih =>
    simp only [toNormalFormAux, size, ih]
  | mu p ψ ih | nu p ψ ih =>
    simp only [toNormalFormAux, size, ih]

theorem boundVars_toNormalFormAux_range (ρ : ℕ → ℕ) (next : ℕ) (φ : MuFormula ℕ) {q : ℕ}
    (hq : q ∈ (toNormalFormAux ρ next φ).1.boundVars) :
    next ≤ q ∧ q < (toNormalFormAux ρ next φ).2 := by
  induction φ generalizing ρ next with
  | bot | top | var _ | negVar _ =>
    simp [toNormalFormAux] at hq
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [toNormalFormAux, boundVars_or, boundVars_and, Finset.mem_union] at hq
    rcases hq with h₁ | h₂
    · obtain ⟨hl, hr⟩ := ih₁ ρ next h₁
      exact ⟨hl, lt_of_lt_of_le hr (le_toNormalFormAux_snd ρ _ _)⟩
    · obtain ⟨hl, hr⟩ := ih₂ ρ _ h₂
      exact ⟨(le_toNormalFormAux_snd ρ next _).trans hl, hr⟩
  | box φ ih | diamond φ ih => exact ih ρ next hq
  | mu p ψ ih | nu p ψ ih =>
    simp only [toNormalFormAux, boundVars_mu, boundVars_nu, Finset.mem_insert] at hq
    rcases hq with rfl | h'
    · exact ⟨le_rfl, Nat.lt_of_succ_le (le_toNormalFormAux_snd _ (q + 1) ψ)⟩
    · obtain ⟨hl, hr⟩ := ih _ (next + 1) h'
      exact ⟨Nat.le_of_succ_le hl, hr⟩

theorem freeVars_toNormalFormAux {ρ : ℕ → ℕ} {next : ℕ} {φ : MuFormula ℕ}
    (hρ : ∀ x ∈ φ.freeVars, ρ x < next) :
    (toNormalFormAux ρ next φ).1.freeVars = φ.freeVars.image ρ := by
  induction φ generalizing ρ next with
  | bot | top => simp [toNormalFormAux]
  | var p | negVar p => simp [toNormalFormAux]
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    have hρ₁ : ∀ x ∈ φ₁.freeVars, ρ x < next := fun x hx =>
      hρ x (by simp [hx])
    have hρ₂ : ∀ x ∈ φ₂.freeVars, ρ x < (toNormalFormAux ρ next φ₁).2 := fun x hx =>
      lt_of_lt_of_le (hρ x (by simp [hx])) (le_toNormalFormAux_snd ρ next φ₁)
    simp [toNormalFormAux, ih₁ hρ₁, ih₂ hρ₂, Finset.image_union]
  | box φ ih | diamond φ ih => exact ih hρ
  | mu p ψ ih | nu p ψ ih =>
    have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [Function.update_of_ne hxp]
        exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
    simp only [toNormalFormAux, freeVars_mu, freeVars_nu, ih hρ']
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      by_cases hxp : x = p
      · subst hxp; simp at hy
      · rw [Function.update_of_ne hxp] at hy ⊢
        exact ⟨x, ⟨hxp, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxp, hx⟩, rfl⟩
      have hlt : ρ x < next := hρ x (by simp [hx, hxp])
      exact ⟨Nat.ne_of_lt hlt, x, hx, Function.update_of_ne hxp next ρ⟩

private theorem positiveIn_toNormalFormAux {ρ : ℕ → ℕ} {next : ℕ} {φ : MuFormula ℕ} {q : ℕ}
    (h : ∀ x ∈ φ.freeVars, ρ x = q → φ.PositiveIn x) :
    (toNormalFormAux ρ next φ).1.PositiveIn q := by
  induction φ generalizing ρ next with
  | bot | top | var _ => trivial
  | negVar p =>
    intro heq
    exact h p (by simp) heq rfl
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨ih₁ fun x hx heq => (h x (by simp [hx]) heq).1,
      ih₂ fun x hx heq => (h x (by simp [hx]) heq).2⟩
  | box φ ih | diamond φ ih => exact ih h
  | mu p ψ ih | nu p ψ ih =>
    by_cases hnq : next = q
    · exact Or.inl hnq
    · right
      apply ih
      intro x hx heq
      by_cases hxp : x = p
      · subst hxp; simp only [Function.update_self] at heq; exact absurd heq hnq
      · rw [Function.update_of_ne hxp] at heq
        rcases h x (by simp [hx, hxp]) heq with rfl | hpos
        · exact absurd rfl hxp
        · exact hpos

theorem wellFormed_toNormalFormAux {ρ : ℕ → ℕ} {next : ℕ} {φ : MuFormula ℕ}
    (hρ : ∀ x ∈ φ.freeVars, ρ x < next) (hwf : φ.WellFormed) :
    (toNormalFormAux ρ next φ).1.WellFormed := by
  induction φ generalizing ρ next with
  | bot | top | var _ | negVar _ => trivial
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨ih₁ (fun x hx => hρ x (by simp [hx])) hwf.1,
      ih₂ (fun x hx => lt_of_lt_of_le (hρ x (by simp [hx]))
        (le_toNormalFormAux_snd ρ next φ₁)) hwf.2⟩
  | box φ ih | diamond φ ih => exact ih hρ hwf
  | mu p ψ ih | nu p ψ ih =>
    have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [Function.update_of_ne hxp]
        exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
    refine ⟨positiveIn_toNormalFormAux ?_, ih hρ' hwf.2⟩
    intro x hx heq
    by_cases hxp : x = p
    · subst hxp; exact hwf.1
    · rw [Function.update_of_ne hxp] at heq
      exact absurd heq (Nat.ne_of_lt (hρ x (by simp [hx, hxp])))

private theorem uniqueBinder_toNormalFormAux (ρ : ℕ → ℕ) (next : ℕ) (φ : MuFormula ℕ) :
    ∀ θ₁ ∈ (toNormalFormAux ρ next φ).1.subformulas,
      ∀ θ₂ ∈ (toNormalFormAux ρ next φ).1.subformulas, ∀ q : ℕ,
        θ₁.boundVar? = some q → θ₂.boundVar? = some q → θ₁ = θ₂ := by
  induction φ generalizing ρ next with
  | bot | top | var _ | negVar _ =>
    intro θ₁ h1 _ _ q hb1 _
    simp only [toNormalFormAux, subformulas_bot, subformulas_top, subformulas_var,
      subformulas_negVar, Finset.mem_singleton] at h1
    subst h1; simp at hb1
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    intro θ₁ h1 θ₂ h2 q hb1 hb2
    simp only [toNormalFormAux, subformulas_or, subformulas_and, Finset.mem_insert,
      Finset.mem_union] at h1 h2
    rcases h1 with rfl | h1 | h1
    · simp at hb1
    · rcases h2 with rfl | h2 | h2
      · simp at hb2
      · exact ih₁ ρ next θ₁ h1 θ₂ h2 q hb1 hb2
      · have hq1 := (boundVars_toNormalFormAux_range ρ next φ₁
          (mem_boundVars_iff_exists_binder.mpr ⟨θ₁, h1, hb1⟩)).2
        have hq2 := (boundVars_toNormalFormAux_range ρ _ φ₂
          (mem_boundVars_iff_exists_binder.mpr ⟨θ₂, h2, hb2⟩)).1
        omega
    · rcases h2 with rfl | h2 | h2
      · simp at hb2
      · have hq1 := (boundVars_toNormalFormAux_range ρ _ φ₂
          (mem_boundVars_iff_exists_binder.mpr ⟨θ₁, h1, hb1⟩)).1
        have hq2 := (boundVars_toNormalFormAux_range ρ next φ₁
          (mem_boundVars_iff_exists_binder.mpr ⟨θ₂, h2, hb2⟩)).2
        omega
      · exact ih₂ ρ _ θ₁ h1 θ₂ h2 q hb1 hb2
  | box φ ih | diamond φ ih =>
    intro θ₁ h1 θ₂ h2 q hb1 hb2
    simp only [toNormalFormAux, subformulas_box, subformulas_diamond, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1
    · simp at hb1
    · rcases h2 with rfl | h2
      · simp at hb2
      · exact ih ρ next θ₁ h1 θ₂ h2 q hb1 hb2
  | mu p ψ ih | nu p ψ ih =>
    intro θ₁ h1 θ₂ h2 q hb1 hb2
    simp only [toNormalFormAux, subformulas_mu, subformulas_nu, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1
    · rcases h2 with rfl | h2
      · rfl
      · simp only [boundVar?_mu, boundVar?_nu, Option.some.injEq] at hb1
        subst hb1
        have hq2 := (boundVars_toNormalFormAux_range _ (next + 1) ψ
          (mem_boundVars_iff_exists_binder.mpr ⟨θ₂, h2, hb2⟩)).1
        omega
    · rcases h2 with rfl | h2
      · simp only [boundVar?_mu, boundVar?_nu, Option.some.injEq] at hb2
        subst hb2
        have hq1 := (boundVars_toNormalFormAux_range _ (next + 1) ψ
          (mem_boundVars_iff_exists_binder.mpr ⟨θ₁, h1, hb1⟩)).1
        omega
      · exact ih _ (next + 1) θ₁ h1 θ₂ h2 q hb1 hb2

theorem normalForm_toNormalFormAux {ρ : ℕ → ℕ} {next : ℕ} {φ : MuFormula ℕ}
    (hρ : ∀ x ∈ φ.freeVars, ρ x < next) (hwf : φ.WellFormed) :
    (toNormalFormAux ρ next φ).1.NormalForm := by
  refine ⟨wellFormed_toNormalFormAux hρ hwf, uniqueBinder_toNormalFormAux ρ next φ, ?_⟩
  rw [freeVars_toNormalFormAux hρ, Finset.disjoint_left]
  intro y hyf hyb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyf
  have hlt := hρ x hx
  have hge := (boundVars_toNormalFormAux_range ρ next φ hyb).1
  omega

theorem eval_toNormalFormAux {S : Type*} {ρ : ℕ → ℕ} {next : ℕ} {φ : MuFormula ℕ}
    (hρ : ∀ x ∈ φ.freeVars, ρ x < next)
    (K₁ K₂ : TransitionSystem ℕ S) (hrel : K₁.rel = K₂.rel)
    (hlab : ∀ x ∈ φ.freeVars, K₂.propSet (ρ x) = K₁.propSet x) :
    eval K₂ (toNormalFormAux ρ next φ).1 = eval K₁ φ := by
  induction φ generalizing ρ next K₁ K₂ with
  | bot => simp [toNormalFormAux]
  | top => simp [toNormalFormAux]
  | var p => simp [toNormalFormAux, hlab p (by simp)]
  | negVar p =>
    simp only [toNormalFormAux, eval_negVar, hlab p (by simp)]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [toNormalFormAux, eval_or]
    rw [ih₁ (fun x hx => hρ x (by simp [hx])) K₁ K₂ hrel
        (fun x hx => hlab x (by simp [hx])),
      ih₂ (fun x hx => lt_of_lt_of_le (hρ x (by simp [hx]))
        (le_toNormalFormAux_snd ρ next φ₁)) K₁ K₂ hrel
        (fun x hx => hlab x (by simp [hx]))]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [toNormalFormAux, eval_and]
    rw [ih₁ (fun x hx => hρ x (by simp [hx])) K₁ K₂ hrel
        (fun x hx => hlab x (by simp [hx])),
      ih₂ (fun x hx => lt_of_lt_of_le (hρ x (by simp [hx]))
        (le_toNormalFormAux_snd ρ next φ₁)) K₁ K₂ hrel
        (fun x hx => hlab x (by simp [hx]))]
  | box φ ih =>
    ext s
    simp only [toNormalFormAux, mem_eval_box, hrel, ih hρ K₁ K₂ hrel hlab]
  | diamond φ ih =>
    ext s
    simp only [toNormalFormAux, mem_eval_diamond, hrel, ih hρ K₁ K₂ hrel hlab]
  | mu p ψ ih =>
    have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [Function.update_of_ne hxp]
        exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
    simp only [toNormalFormAux, eval_mu]
    congr 1; ext T; simp only [Set.mem_ofPred_eq]
    have heq := ih hρ' (K₁.updateLabel p T) (K₂.updateLabel next T) (by simpa using hrel) (by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [Function.update_of_ne hxp]
        have hne : ρ x ≠ next := Nat.ne_of_lt (hρ x (by simp [hx, hxp]))
        simp [hne, hxp, hlab x (by simp [hx, hxp])])
    rw [heq]
  | nu p ψ ih =>
    have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [Function.update_of_ne hxp]
        exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
    simp only [toNormalFormAux, eval_nu]
    congr 1; ext T; simp only [Set.mem_ofPred_eq]
    have heq := ih hρ' (K₁.updateLabel p T) (K₂.updateLabel next T) (by simpa using hrel) (by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [Function.update_of_ne hxp]
        have hne : ρ x ≠ next := Nat.ne_of_lt (hρ x (by simp [hx, hxp]))
        simp [hne, hxp, hlab x (by simp [hx, hxp])])
    rw [heq]

private theorem mem_subformulas_toNormalFormAux {ρ : ℕ → ℕ} {next : ℕ} {φ : MuFormula ℕ}
    (hρ : ∀ x ∈ φ.freeVars, ρ x < next) {θ' : MuFormula ℕ}
    (hθ' : θ' ∈ (toNormalFormAux ρ next φ).1.subformulas) :
    ∃ (θ : MuFormula ℕ) (ρ' : ℕ → ℕ) (next' : ℕ),
      θ ∈ φ.subformulas ∧
      (∀ x ∈ θ.freeVars, ρ' x < next') ∧
      (∀ x ∈ θ.freeVars, (x ∈ φ.freeVars ∧ ρ' x = ρ x) ∨ next ≤ ρ' x) ∧
      θ' = (toNormalFormAux ρ' next' θ).1 := by
  induction φ generalizing ρ next θ' with
  | bot | top | var _ | negVar _ =>
    simp only [toNormalFormAux, subformulas_bot, subformulas_top, subformulas_var,
      subformulas_negVar, Finset.mem_singleton] at hθ'
    subst hθ'
    exact ⟨_, ρ, next, self_mem_subformulas _, hρ, fun x hx => Or.inl ⟨hx, rfl⟩, rfl⟩
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [toNormalFormAux, subformulas_or, subformulas_and, Finset.mem_insert,
      Finset.mem_union] at hθ'
    rcases hθ' with rfl | h₁ | h₂
    · exact ⟨_, ρ, next, self_mem_subformulas _, hρ, fun x hx => Or.inl ⟨hx, rfl⟩, rfl⟩
    · have hρ₁ : ∀ x ∈ φ₁.freeVars, ρ x < next := fun x hx => hρ x (by simp [hx])
      obtain ⟨θ, ρ', next', hθ, hρ', hInv, rfl⟩ := ih₁ hρ₁ h₁
      refine ⟨θ, ρ', next', by simp [hθ], hρ', fun x hx => ?_, rfl⟩
      rcases hInv x hx with ⟨hx1, heq⟩ | hge
      · exact Or.inl ⟨by simp [hx1], heq⟩
      · exact Or.inr hge
    · have hle := le_toNormalFormAux_snd ρ next φ₁
      have hρ₂ : ∀ x ∈ φ₂.freeVars, ρ x < (toNormalFormAux ρ next φ₁).2 := fun x hx =>
        lt_of_lt_of_le (hρ x (by simp [hx])) hle
      obtain ⟨θ, ρ', next', hθ, hρ', hInv, rfl⟩ := ih₂ hρ₂ h₂
      refine ⟨θ, ρ', next', by simp [hθ], hρ', fun x hx => ?_, rfl⟩
      rcases hInv x hx with ⟨hx2, heq⟩ | hge
      · exact Or.inl ⟨by simp [hx2], heq⟩
      · exact Or.inr (hle.trans hge)
  | box φ ih | diamond φ ih =>
    simp only [toNormalFormAux, subformulas_box, subformulas_diamond, Finset.mem_insert] at hθ'
    rcases hθ' with rfl | h'
    · exact ⟨_, ρ, next, self_mem_subformulas _, hρ, fun x hx => Or.inl ⟨hx, rfl⟩, rfl⟩
    · obtain ⟨θ, ρ', next', hθ, hρ', hInv, rfl⟩ := ih hρ h'
      exact ⟨θ, ρ', next', by simp [hθ], hρ', hInv, rfl⟩
  | mu p ψ ih | nu p ψ ih =>
    simp only [toNormalFormAux, subformulas_mu, subformulas_nu, Finset.mem_insert] at hθ'
    rcases hθ' with rfl | h'
    · exact ⟨_, ρ, next, self_mem_subformulas _, hρ, fun x hx => Or.inl ⟨hx, rfl⟩, rfl⟩
    · have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
        intro x hx
        by_cases hxp : x = p
        · subst hxp; simp
        · rw [Function.update_of_ne hxp]
          exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
      obtain ⟨θ, ρ', next', hθ, hρ'', hInv, rfl⟩ := ih hρ' h'
      refine ⟨θ, ρ', next', by simp [hθ], hρ'', fun x hx => ?_, rfl⟩
      rcases hInv x hx with ⟨hxψ, heq⟩ | hge
      · by_cases hxp : x = p
        · subst hxp; simp only [Function.update_self] at heq; exact Or.inr (le_of_eq heq.symm)
        · rw [Function.update_of_ne hxp] at heq
          exact Or.inl ⟨by simp [hxψ, hxp], heq⟩
      · exact Or.inr (Nat.le_of_succ_le hge)

theorem alternationDepth_toNormalFormAux_le :
    ∀ (n : ℕ) {φ : MuFormula ℕ} (_ : φ.size ≤ n) {ρ : ℕ → ℕ} {next : ℕ},
      (∀ x ∈ φ.freeVars, ρ x < next) →
      (toNormalFormAux ρ next φ).1.alternationDepth ≤ φ.alternationDepth := by
  intro n
  induction n with
  | zero =>
    intro φ hsz
    have hpos := size_pos φ
    omega
  | succ k ih =>
    intro φ hsz ρ next hρ
    cases φ with
    | bot | top | var _ | negVar _ => simp [toNormalFormAux]
    | or φ₁ φ₂ =>
      simp only [size_or] at hsz
      simp only [toNormalFormAux, alternationDepth_or]
      exact max_le_max
        (ih (by omega) fun x hx => hρ x (by simp [hx]))
        (ih (by omega) fun x hx => lt_of_lt_of_le (hρ x (by simp [hx]))
          (le_toNormalFormAux_snd ρ next φ₁))
    | and φ₁ φ₂ =>
      simp only [size_and] at hsz
      simp only [toNormalFormAux, alternationDepth_and]
      exact max_le_max
        (ih (by omega) fun x hx => hρ x (by simp [hx]))
        (ih (by omega) fun x hx => lt_of_lt_of_le (hρ x (by simp [hx]))
          (le_toNormalFormAux_snd ρ next φ₁))
    | box ψ =>
      change ψ.size + 1 ≤ k + 1 at hsz
      simp only [toNormalFormAux, alternationDepth_box]
      exact ih (by omega) hρ
    | diamond ψ =>
      change ψ.size + 1 ≤ k + 1 at hsz
      simp only [toNormalFormAux, alternationDepth_diamond]
      exact ih (by omega) hρ
    | mu p ψ =>
      simp only [size_mu] at hsz
      have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
        intro x hx
        by_cases hxp : x = p
        · subst hxp; simp
        · rw [Function.update_of_ne hxp]
          exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
      simp only [toNormalFormAux]
      rw [alternationDepth_mu]
      refine max_le (max_le (le_trans (le_max_left _ _) (by
        rw [alternationDepth_mu]; exact le_max_left _ _)) ?_) ?_
      · exact le_trans (ih (by omega) hρ') (by
          rw [alternationDepth_mu]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      · refine Finset.sup_le fun ⟨θ', hθ'⟩ _ => ?_
        cases θ' with
        | nu q' χ' =>
          dsimp only
          split_ifs with hnext
          · obtain ⟨θ, ρ'', next'', hθ, hρ'', hInv, hθeq⟩ :=
              mem_subformulas_toNormalFormAux hρ' hθ'
            cases θ with
            | nu q χ =>
              have hszθ : (MuFormula.nu q χ).size ≤ k := by
                have := size_le_of_mem_subformulas hθ; omega
              have hpfree : p ∈ (MuFormula.nu q χ).freeVars := by
                rw [hθeq, freeVars_toNormalFormAux hρ''] at hnext
                obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hnext
                rcases hInv x hx with ⟨hxψ, heq⟩ | hge
                · by_cases hxp : x = p
                  · exact hxp ▸ hx
                  · rw [Function.update_of_ne hxp] at heq
                    have hlt := hρ x (by simp [hxψ, hxp])
                    omega
                · omega
              have hrec : (MuFormula.nu q' χ').alternationDepth ≤
                  (MuFormula.nu q χ).alternationDepth := by
                rw [hθeq]; exact ih hszθ hρ''
              have hstep := alternationDepth_succ_le_mu (p := p) (ψ := ψ) hθ hpfree
              omega
            | bot | top | var _ | negVar _ | or _ _ | and _ _ | box _ | diamond _ | mu _ _ =>
              simp [toNormalFormAux] at hθeq
          · exact Nat.zero_le _
        | bot | top | var _ | negVar _ | or _ _ | and _ _ | box _ | diamond _ | mu _ _ =>
          exact Nat.zero_le _
    | nu p ψ =>
      simp only [size_nu] at hsz
      have hρ' : ∀ x ∈ ψ.freeVars, Function.update ρ p next x < next + 1 := by
        intro x hx
        by_cases hxp : x = p
        · subst hxp; simp
        · rw [Function.update_of_ne hxp]
          exact Nat.lt_succ_of_lt (hρ x (by simp [hx, hxp]))
      simp only [toNormalFormAux]
      rw [alternationDepth_nu]
      refine max_le (max_le (le_trans (le_max_left _ _) (by
        rw [alternationDepth_nu]; exact le_max_left _ _)) ?_) ?_
      · exact le_trans (ih (by omega) hρ') (by
          rw [alternationDepth_nu]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      · refine Finset.sup_le fun ⟨θ', hθ'⟩ _ => ?_
        cases θ' with
        | mu q' χ' =>
          dsimp only
          split_ifs with hnext
          · obtain ⟨θ, ρ'', next'', hθ, hρ'', hInv, hθeq⟩ :=
              mem_subformulas_toNormalFormAux hρ' hθ'
            cases θ with
            | mu q χ =>
              have hszθ : (MuFormula.mu q χ).size ≤ k := by
                have := size_le_of_mem_subformulas hθ; omega
              have hpfree : p ∈ (MuFormula.mu q χ).freeVars := by
                rw [hθeq, freeVars_toNormalFormAux hρ''] at hnext
                obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hnext
                rcases hInv x hx with ⟨hxψ, heq⟩ | hge
                · by_cases hxp : x = p
                  · exact hxp ▸ hx
                  · rw [Function.update_of_ne hxp] at heq
                    have hlt := hρ x (by simp [hxψ, hxp])
                    omega
                · omega
              have hrec : (MuFormula.mu q' χ').alternationDepth ≤
                  (MuFormula.mu q χ).alternationDepth := by
                rw [hθeq]; exact ih hszθ hρ''
              have hstep := alternationDepth_succ_le_nu (p := p) (ψ := ψ) hθ hpfree
              omega
            | bot | top | var _ | negVar _ | or _ _ | and _ _ | box _ | diamond _ | nu _ _ =>
              simp [toNormalFormAux] at hθeq
          · exact Nat.zero_le _
        | bot | top | var _ | negVar _ | or _ _ | and _ _ | box _ | diamond _ | nu _ _ =>
          exact Nat.zero_le _

/-- Semantic equivalence of `φ.toNormalForm` and `φ` on every transition system. -/
theorem eval_toNormalForm {S : Type*} (K : TransitionSystem ℕ S) (φ : MuFormula ℕ) :
    eval K φ.toNormalForm = eval K φ := by
  have hρ : ∀ x ∈ φ.freeVars, id x < φ.freeVars.sup id + 1 := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  exact eval_toNormalFormAux hρ K K rfl (fun _ _ => rfl)

/-- Every well-formed modal $\mu$-calculus formula over `ℕ` can be $\alpha$-renamed to an
equivalent formula in `NormalForm` of identical size and no greater alternation depth
(`main.tex:477`). -/
theorem toNormalForm_spec {φ : MuFormula ℕ} (hwf : φ.WellFormed) :
    φ.toNormalForm.NormalForm ∧
    φ.toNormalForm.size = φ.size ∧
    φ.toNormalForm.freeVars = φ.freeVars ∧
    φ.toNormalForm.alternationDepth ≤ φ.alternationDepth := by
  have hρ : ∀ x ∈ φ.freeVars, id x < φ.freeVars.sup id + 1 := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  refine ⟨normalForm_toNormalFormAux hρ hwf, size_toNormalFormAux _ _ _, ?_,
    alternationDepth_toNormalFormAux_le φ.size le_rfl hρ⟩
  simp [toNormalForm, freeVars_toNormalFormAux hρ]

/-- Every well-formed modal $\mu$-calculus formula over `ℕ` admits an equivalent formula in
`NormalForm` of the same size and alternation depth `≤ φ.alternationDepth` (`main.tex:477`). -/
theorem exists_normalForm_equiv.{u} {φ : MuFormula ℕ} (hwf : φ.WellFormed) :
    ∃ ψ : MuFormula ℕ,
      ψ.NormalForm ∧
      ψ.size = φ.size ∧
      ψ.alternationDepth ≤ φ.alternationDepth ∧
      ∀ (S : Type u), EquivOn S ψ φ := by
  obtain ⟨hnf, hsz, _, hal⟩ := toNormalForm_spec hwf
  refine ⟨φ.toNormalForm, hnf, hsz, hal, fun S K s => ?_⟩
  simp only [satisfies_iff, eval_toNormalForm]

end MuFormula

end Papers.arxiv_1602_00912
