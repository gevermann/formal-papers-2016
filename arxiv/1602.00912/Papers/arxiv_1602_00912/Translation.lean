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

public import Papers.arxiv_1602_00912.EncodingEmbed
public import Papers.arxiv_1602_00912.TranslationMu
public import Papers.arxiv_1602_00912.TranslationNu

/-!
# Main Translation Equivalence and Section 6 Reductions

Formalizes Appendix Lemmas 2–5 (`main.tex:751-819`), the main equivalence theorems
(`main.tex:566-580`), and the Section 6 reductions of modal $\mu$-calculus model checking and
satisfiability to parity games and alternating tree automata (`main.tex:655-684`).

## Main results

- `language_encodeFormula_or`, `language_encodeFormula_and`, `language_encodeFormula_box`,
  `language_encodeFormula_diamond`: Appendix Lemmas 2–5 (`main.tex:751-819`).
- `language_encodeFormula_or_not_normalForm_counterexample`: counterexample showing that Appendix
  Lemma 2 requires combined `NormalForm (ψ₁ ∨ ψ₂)`.
- `satisfies_iff_accepts_encodeFormula`: main correctness theorem (`main.tex:575-580`),
  `(K, s) ⊨ φ ↔ (K, s) ∈ L(A(φ))`.
- `formulaLanguage_eq_automatonLanguage`, `exists_automaton_language_eq`: Section 5 equivalence
  (`main.tex:566-571`).
- `modelChecking_reduction_to_acceptance`, `muModelChecking_iff_memoryless_win`,
  `muSatisfiable_iff_automaton_nonempty`: Section 6 reductions (`main.tex:655-684`).
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Appendix Lemmas 2–5 (`main.tex:751-819`) -/

/-- **Appendix Lemma 2** (`main.tex:751-755`, requiring combined `NormalForm (ψ₁ ∨ ψ₂)`):
`L(A(ψ₁ ∨ ψ₂)) = L(A(ψ₁)) ∪ L(A(ψ₂))`. -/
theorem language_encodeFormula_or {P S : Type*} [DecidableEq P]
    {ψ₁ ψ₂ : MuFormula P} (hnf : (MuFormula.or ψ₁ ψ₂).NormalForm) :
    (encodeFormula (.or ψ₁ ψ₂)).language S =
      (encodeFormula ψ₁).language S ∪ (encodeFormula ψ₂).language S := by
  ext ks
  simp only [AlternatingTreeAutomaton.mem_language_iff, Set.mem_union,
    AlternatingTreeAutomaton.accepts_iff]
  rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ rfl]
  have h1 : ψ₁ ∈ (MuFormula.or ψ₁ ψ₂).subformulas := by simp
  have h2 : ψ₂ ∈ (MuFormula.or ψ₁ ψ₂).subformulas := by simp
  have hf1 : ∀ x ∈ ψ₁.freeVars, x ∈ (MuFormula.or ψ₁ ψ₂).freeVars := fun x hx => by
    simp [hx]
  have hf2 : ∀ x ∈ ψ₂.freeVars, x ∈ (MuFormula.or ψ₁ ψ₂).freeVars := fun x hx => by
    simp [hx]
  constructor
  · rintro ⟨w, he, hw⟩
    rcases he with ⟨h1' | h1', h2'⟩
    · have hw' : w = (⟨ψ₁, h1⟩, ks.init) := Prod.ext h1' h2'
      rw [hw'] at hw
      exact Or.inl ((wins_encodeFormula_subformula_iff hnf h1 hf1 ks.system ks.init).mp hw)
    · have hw' : w = (⟨ψ₂, h2⟩, ks.init) := Prod.ext h1' h2'
      rw [hw'] at hw
      exact Or.inr ((wins_encodeFormula_subformula_iff hnf h2 hf2 ks.system ks.init).mp hw)
  · rintro (h | h)
    · refine ⟨(⟨ψ₁, h1⟩, ks.init), ⟨Or.inl rfl, rfl⟩,
        (wins_encodeFormula_subformula_iff hnf h1 hf1 ks.system ks.init).mpr h⟩
    · refine ⟨(⟨ψ₂, h2⟩, ks.init), ⟨Or.inr rfl, rfl⟩,
        (wins_encodeFormula_subformula_iff hnf h2 hf2 ks.system ks.init).mpr h⟩

/-- **Appendix Lemma 3** (`main.tex:777-782`, requiring combined `NormalForm (ψ₁ ∧ ψ₂)`):
`L(A(ψ₁ ∧ ψ₂)) = L(A(ψ₁)) ∩ L(A(ψ₂))`. -/
theorem language_encodeFormula_and {P S : Type*} [DecidableEq P]
    {ψ₁ ψ₂ : MuFormula P} (hnf : (MuFormula.and ψ₁ ψ₂).NormalForm) :
    (encodeFormula (.and ψ₁ ψ₂)).language S =
      (encodeFormula ψ₁).language S ∩ (encodeFormula ψ₂).language S := by
  ext ks
  simp only [AlternatingTreeAutomaton.mem_language_iff, Set.mem_inter_iff,
    AlternatingTreeAutomaton.accepts_iff]
  rw [player0_wins_step_opp _ _ rfl]
  have h1 : ψ₁ ∈ (MuFormula.and ψ₁ ψ₂).subformulas := by simp
  have h2 : ψ₂ ∈ (MuFormula.and ψ₁ ψ₂).subformulas := by simp
  have hf1 : ∀ x ∈ ψ₁.freeVars, x ∈ (MuFormula.and ψ₁ ψ₂).freeVars := fun x hx => by
    simp [hx]
  have hf2 : ∀ x ∈ ψ₂.freeVars, x ∈ (MuFormula.and ψ₁ ψ₂).freeVars := fun x hx => by
    simp [hx]
  constructor
  · intro hall
    refine ⟨(wins_encodeFormula_subformula_iff hnf h1 hf1 ks.system ks.init).mp
        (hall (⟨ψ₁, h1⟩, ks.init) ⟨Or.inl rfl, rfl⟩),
      (wins_encodeFormula_subformula_iff hnf h2 hf2 ks.system ks.init).mp
        (hall (⟨ψ₂, h2⟩, ks.init) ⟨Or.inr rfl, rfl⟩)⟩
  · rintro ⟨hw1, hw2⟩ w he
    rcases he with ⟨h1' | h1', h2'⟩
    · have hw' : w = (⟨ψ₁, h1⟩, ks.init) := Prod.ext h1' h2'
      rw [hw']
      exact (wins_encodeFormula_subformula_iff hnf h1 hf1 ks.system ks.init).mpr hw1
    · have hw' : w = (⟨ψ₂, h2⟩, ks.init) := Prod.ext h1' h2'
      rw [hw']
      exact (wins_encodeFormula_subformula_iff hnf h2 hf2 ks.system ks.init).mpr hw2

/-- **Appendix Lemma 4** (`main.tex:788-793`):
`L(A(□ ψ)) = { (K, s) | ∀ s' ∈ sR, (K, s') ∈ L(A(ψ)) }`. -/
theorem language_encodeFormula_box {P S : Type*} [DecidableEq P]
    {ψ : MuFormula P} (hnf : ψ.NormalForm) :
    (encodeFormula (.box ψ)).language S =
      { ks | ∀ s', ks.system.rel ks.init s' →
        (encodeFormula ψ).Accepts ks.system s' } := by
  have hnf_box : (MuFormula.box ψ).NormalForm := by
    refine ⟨hnf.wellFormed, fun θ₁ h1 θ₂ h2 p hb1 hb2 => ?_, hnf.disjointFreeBound⟩
    simp only [MuFormula.subformulas_box, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1'
    · simp at hb1
    · rcases h2 with rfl | h2'
      · simp at hb2
      · exact hnf.uniqueBinder θ₁ h1' θ₂ h2' p hb1 hb2
  ext ks
  simp only [AlternatingTreeAutomaton.mem_language_iff, Set.mem_ofPred_eq,
    AlternatingTreeAutomaton.accepts_iff]
  rw [player0_wins_step_opp _ _ rfl]
  have hψ : ψ ∈ (MuFormula.box ψ).subformulas := by simp
  have hf : ∀ x ∈ ψ.freeVars, x ∈ (MuFormula.box ψ).freeVars := fun _ h => h
  constructor
  · intro hall s' hr
    exact (wins_encodeFormula_subformula_iff hnf_box hψ hf ks.system s').mp
      (hall (⟨ψ, hψ⟩, s') ⟨rfl, hr⟩)
  · intro hall w he
    rcases he with ⟨hq, hr⟩
    have hw : w = (⟨ψ, hψ⟩, w.2) := Prod.ext hq rfl
    rw [hw]
    exact (wins_encodeFormula_subformula_iff hnf_box hψ hf ks.system w.2).mpr (hall w.2 hr)

/-- **Appendix Lemma 5** (`main.tex:811-816`):
`L(A(◇ ψ)) = { (K, s) | ∃ s' ∈ sR, (K, s') ∈ L(A(ψ)) }`. -/
theorem language_encodeFormula_diamond {P S : Type*} [DecidableEq P]
    {ψ : MuFormula P} (hnf : ψ.NormalForm) :
    (encodeFormula (.diamond ψ)).language S =
      { ks | ∃ s', ks.system.rel ks.init s' ∧
        (encodeFormula ψ).Accepts ks.system s' } := by
  have hnf_dia : (MuFormula.diamond ψ).NormalForm := by
    refine ⟨hnf.wellFormed, fun θ₁ h1 θ₂ h2 p hb1 hb2 => ?_, hnf.disjointFreeBound⟩
    simp only [MuFormula.subformulas_diamond, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1'
    · simp at hb1
    · rcases h2 with rfl | h2'
      · simp at hb2
      · exact hnf.uniqueBinder θ₁ h1' θ₂ h2' p hb1 hb2
  ext ks
  simp only [AlternatingTreeAutomaton.mem_language_iff, Set.mem_ofPred_eq,
    AlternatingTreeAutomaton.accepts_iff]
  rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ rfl]
  have hψ : ψ ∈ (MuFormula.diamond ψ).subformulas := by simp
  have hf : ∀ x ∈ ψ.freeVars, x ∈ (MuFormula.diamond ψ).freeVars := fun _ h => h
  constructor
  · rintro ⟨w, he, hw⟩
    rcases he with ⟨hq, hr⟩
    have hw' : w = (⟨ψ, hψ⟩, w.2) := Prod.ext hq rfl
    rw [hw'] at hw
    exact ⟨w.2, hr, (wins_encodeFormula_subformula_iff hnf_dia hψ hf ks.system w.2).mp hw⟩
  · rintro ⟨s', hr, hs'⟩
    exact ⟨(⟨ψ, hψ⟩, s'), ⟨rfl, hr⟩,
      (wins_encodeFormula_subformula_iff hnf_dia hψ hf ks.system s').mpr hs'⟩

/-- **Counterexample to Appendix Lemma 2 without combined normal form** (`main.tex:751-755`):
`ψ₁ = var 0` and `ψ₂ = ν 0 . 0` are each individually in `NormalForm`, yet
`L(A(ψ₁ ∨ ψ₂)) ≠ L(A(ψ₁)) ∪ L(A(ψ₂))` on `Unit`, because `0 ∈ free(ψ₁ ∨ ψ₂)` causes `δ(⟨0⟩) = 0`
inside `A(ψ₁ ∨ ψ₂)`. -/
theorem language_encodeFormula_or_not_normalForm_counterexample :
    let ψ₁ : MuFormula ℕ := .var 0
    let ψ₂ : MuFormula ℕ := .nu 0 (.var 0)
    ψ₁.NormalForm ∧ ψ₂.NormalForm ∧
      (encodeFormula (.or ψ₁ ψ₂)).language Unit ≠
        (encodeFormula ψ₁).language Unit ∪ (encodeFormula ψ₂).language Unit := by
  intro ψ₁ ψ₂
  have hnf1 : ψ₁.NormalForm := by
    refine ⟨trivial, fun θ₁ h1 _ _ _ hb1 _ => ?_,
      by simp [ψ₁]⟩
    simp only [ψ₁, MuFormula.subformulas_var, Finset.mem_singleton] at h1
    subst h1; simp at hb1
  have hnf2 : ψ₂.NormalForm := by
    refine ⟨⟨trivial, trivial⟩, fun θ₁ h1 θ₂ h2 p hb1 hb2 => ?_,
      by simp [ψ₂]⟩
    simp only [ψ₂, MuFormula.subformulas_nu, MuFormula.subformulas_var, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp at hb1 hb2 ⊢
  refine ⟨hnf1, hnf2, ?_⟩
  let K : TransitionSystem ℕ Unit := ⟨fun _ _ => False, fun _ => ∅⟩
  let ks : PointedTransitionSystem ℕ Unit := ⟨K, ()⟩
  intro heq
  have hal : (MuFormula.nu (0 : ℕ) (.var 0)).alternationDepth = 1 := by
    rw [MuFormula.alternationDepth_nu]
    refine le_antisymm (max_le (max_le le_rfl (by simp))
      (Finset.sup_le fun ⟨a, ha⟩ _ => by
        simp only [MuFormula.subformulas_var, Finset.mem_singleton] at ha
        subst ha; exact Nat.zero_le _))
      (le_trans (le_max_left 1 _) (le_max_left _ _))
  have hin2 : ks ∈ (encodeFormula ψ₂).language Unit := by
    simp only [AlternatingTreeAutomaton.mem_language_iff, AlternatingTreeAutomaton.accepts_iff]
    let qν : SubformulaState ψ₂ := ⟨ψ₂, MuFormula.self_mem_subformulas ψ₂⟩
    have hqv : MuFormula.var 0 ∈ ψ₂.subformulas := by simp [ψ₂]
    let qv : SubformulaState ψ₂ := ⟨.var 0, hqv⟩
    let m : MemorylessStrategy (SubformulaState ψ₂ × Unit) := fun v =>
      if v.1 = qν then some (qv, ()) else some (qν, ())
    have he_νv : ((encodeFormula ψ₂).acceptanceGame K).arena.edge (qν, ()) (qv, ()) := ⟨rfl, rfl⟩
    have he_vν : ((encodeFormula ψ₂).acceptanceGame K).arena.edge (qv, ()) (qν, ()) := by
      rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
        AlternatingTreeAutomaton.acceptanceEdge_iff, encodeFormula_trans]
      have ht : encodeVarTrans ψ₂ 0 = .state qν :=
        encodeVarTrans_of_binder (by simp [ψ₂]) (by simp [ψ₂])
      dsimp only [qv]
      rw [encodeTransition_var, ht]
      exact ⟨rfl, rfl⟩
    refine playerWinsOn_of_memoryless ⟨m, ?_, ?_⟩
    · intro _ v _ _ _
      rcases v with ⟨⟨θ, hθ⟩, ⟨⟩⟩
      simp only [ψ₂, MuFormula.subformulas_nu, MuFormula.subformulas_var, Finset.mem_insert,
        Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · refine ⟨(qv, ()), ?_, he_νv⟩
        simp only [MemorylessStrategy.toStrategy_apply, m, qν, ψ₂, ↓reduceIte]
      · refine ⟨(qν, ()), ?_, he_vν⟩
        simp only [MemorylessStrategy.toStrategy_apply, m, qν, ψ₂]
        split_ifs with h
        · cases h
        · rfl
    · intro π _ _
      cases π with
      | finite verts hne _ hdead =>
        rcases hlast : verts.getLast hne with ⟨⟨θ, hθ⟩, ⟨⟩⟩
        simp only [ψ₂, MuFormula.subformulas_nu, MuFormula.subformulas_var, Finset.mem_insert,
      Finset.mem_singleton] at hθ
        rcases hθ with rfl | rfl
        · exact absurd he_νv (hlast ▸ hdead (qv, ()))
        · exact absurd he_vν (hlast ▸ hdead (qν, ()))
      | infinite seq _ =>
        have hzero : ∀ i, ((encodeFormula ψ₂).acceptanceGame K).priority (seq i) = 0 := by
          intro i
          rcases hsi : (seq i).1 with ⟨θ, hθ⟩
          simp only [ψ₂, MuFormula.subformulas_nu, MuFormula.subformulas_var, Finset.mem_insert,
      Finset.mem_singleton] at hθ
          rcases hθ with rfl | rfl
          · simp [hsi, hal]
          · simp [hsi]
        exact (mem_maxParityWin_iff_of_bdd (d := 0) (fun v => by
          rcases hv : v.1 with ⟨θ, hθ⟩
          simp only [ψ₂, MuFormula.subformulas_nu, MuFormula.subformulas_var, Finset.mem_insert,
      Finset.mem_singleton] at hθ
          rcases hθ with rfl | rfl
          · simp [hv, hal]
          · simp [hv]) seq).mpr
          ⟨0, ⟨0, rfl⟩, Filter.Frequently.of_forall hzero, Filter.Eventually.of_forall fun i => by
            rw [hzero i]⟩
  have hin : ks ∈ (encodeFormula (.or ψ₁ ψ₂)).language Unit := by
    rw [heq]; exact Or.inr hin2
  simp only [AlternatingTreeAutomaton.mem_language_iff, AlternatingTreeAutomaton.accepts_iff] at hin
  rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ rfl] at hin
  obtain ⟨w, he, hw⟩ := hin
  have hv0 : MuFormula.var 0 ∈ (MuFormula.or ψ₁ ψ₂).subformulas := by simp [ψ₁]
  have hnotv : ¬ PlayerWinsOn ((encodeFormula (.or ψ₁ ψ₂)).acceptanceGame K).toGame .zero
      {(⟨.var 0, hv0⟩, ())} := by
    intro hv
    have hfr0 : (0 : ℕ) ∈ (MuFormula.or ψ₁ ψ₂).freeVars := by simp [ψ₁, ψ₂]
    have ht0 : encodeVarTrans (.or ψ₁ ψ₂) 0 = .prop 0 := encodeVarTrans_of_free hfr0
    rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ (by
      rw [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
        AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans, encodeTransition_var,
        ht0]
      simp [K])] at hv
    obtain ⟨⟨u₁, u₂⟩, heu, _⟩ := hv
    rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
      AlternatingTreeAutomaton.acceptanceEdge_iff, encodeFormula_trans, encodeTransition_var,
      ht0] at heu
    exact heu
  rcases he with ⟨hq | hq, _⟩
  · have hw' : w = (⟨.var 0, by simp [ψ₁]⟩, ()) :=
      Prod.ext hq (Subsingleton.elim _ _)
    exact hnotv (hw' ▸ hw)
  · have hw' : w = (⟨ψ₂, by simp [ψ₂]⟩, ()) :=
      Prod.ext hq (Subsingleton.elim _ _)
    rw [hw'] at hw
    rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ rfl] at hw
    obtain ⟨u, heu, hu⟩ := hw
    have hu' : u = (⟨.var 0, by simp [ψ₁]⟩, ()) :=
      Prod.ext heu.1 (Subsingleton.elim _ _)
    exact hnotv (hu' ▸ hu)

/-! ### Main Correctness Theorem (`main.tex:566-580`) -/

/-- **Main Correctness Theorem** (`main.tex:575-580`):
For every modal $\mu$-calculus formula `φ` in `NormalForm` and every pointed transition system
`(K, s)` (finite or infinite), `(K, s) ⊨ φ ↔ (K, s) ∈ L(A(φ))`. -/
theorem satisfies_iff_accepts_encodeFormula {P S : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) (K : TransitionSystem P S) (s : S) :
    MuFormula.Satisfies K s φ ↔ (encodeFormula φ).Accepts K s := by
  induction φ generalizing K s with
  | bot =>
    simp only [MuFormula.satisfies_iff, MuFormula.eval_bot, Set.mem_empty_iff_false, false_iff,
      AlternatingTreeAutomaton.accepts_iff]
    rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ rfl]
    rintro ⟨w, he, _⟩
    exact he
  | top =>
    simp only [MuFormula.satisfies_iff, MuFormula.eval_top, Set.mem_univ, true_iff,
      AlternatingTreeAutomaton.accepts_iff]
    rw [player0_wins_step_opp _ _ rfl]
    intro w he; exact False.elim he
  | var p =>
    simp only [MuFormula.satisfies_iff, MuFormula.eval_var, TransitionSystem.mem_propSet_iff,
      AlternatingTreeAutomaton.accepts_iff]
    have htp : encodeVarTrans (.var p) p = .prop p := encodeVarTrans_of_free (by simp)
    have hinit : (encodeFormula (.var p)).init = ⟨.var p, MuFormula.self_mem_subformulas _⟩ := rfl
    by_cases hp : p ∈ K.label s
    · simp only [hp, true_iff]
      rw [player0_wins_step_opp _ _ (by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_owner, hinit,
          AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans,
          encodeTransition_var, htp]
        simp [hp])]
      intro ⟨w₁, w₂⟩ he
      rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge, hinit,
        AlternatingTreeAutomaton.acceptanceEdge_iff, encodeFormula_trans,
        encodeTransition_var, htp] at he
      exact False.elim he
    · simp only [hp, false_iff]
      rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ (by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_owner, hinit,
          AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans,
          encodeTransition_var, htp]
        simp [hp])]
      rintro ⟨⟨w₁, w₂⟩, he, _⟩
      rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge, hinit,
        AlternatingTreeAutomaton.acceptanceEdge_iff, encodeFormula_trans,
        encodeTransition_var, htp] at he
      exact False.elim he
  | negVar p =>
    simp only [MuFormula.satisfies_iff, MuFormula.eval_negVar, Set.mem_compl_iff,
      TransitionSystem.mem_propSet_iff, AlternatingTreeAutomaton.accepts_iff]
    have hinit :
        (encodeFormula (.negVar p)).init = ⟨.negVar p, MuFormula.self_mem_subformulas _⟩ := rfl
    by_cases hp : p ∈ K.label s
    · simp only [hp, not_true_eq_false, false_iff]
      rw [player0_wins_step_own _ (fun v => encodeFormula_priority_bdd _ v.1) _ (by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_owner, hinit,
          AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans,
          encodeTransition_negVar]
        simp [hp])]
      rintro ⟨w, he, _⟩; exact he
    · simp only [hp, not_false_eq_true, true_iff]
      rw [player0_wins_step_opp _ _ (by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_owner, hinit,
          AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans,
          encodeTransition_negVar]
        simp [hp])]
      intro w he; exact False.elim he
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have hlang := Set.ext_iff.mp (language_encodeFormula_or (S := S) hnf) ⟨K, s⟩
    simp only [Set.mem_union, AlternatingTreeAutomaton.mem_language_iff] at hlang
    rw [MuFormula.satisfies_iff, MuFormula.eval_or, Set.mem_union, hlang]
    exact or_congr (ih₁ hnf.of_or_left K s) (ih₂ hnf.of_or_right K s)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have hlang := Set.ext_iff.mp (language_encodeFormula_and (S := S) hnf) ⟨K, s⟩
    simp only [Set.mem_inter_iff, AlternatingTreeAutomaton.mem_language_iff] at hlang
    rw [MuFormula.satisfies_iff, MuFormula.eval_and, Set.mem_inter_iff, hlang]
    exact and_congr (ih₁ hnf.of_and_left K s) (ih₂ hnf.of_and_right K s)
  | box ψ ih =>
    have hlang := Set.ext_iff.mp (language_encodeFormula_box (S := S) hnf.of_box) ⟨K, s⟩
    simp only [Set.mem_ofPred_eq, AlternatingTreeAutomaton.mem_language_iff] at hlang
    rw [MuFormula.satisfies_iff, MuFormula.mem_eval_box, hlang]
    exact forall₂_congr fun s' _ => ih hnf.of_box K s'
  | diamond ψ ih =>
    have hlang := Set.ext_iff.mp (language_encodeFormula_diamond (S := S) hnf.of_diamond) ⟨K, s⟩
    simp only [Set.mem_ofPred_eq, AlternatingTreeAutomaton.mem_language_iff] at hlang
    rw [MuFormula.satisfies_iff, MuFormula.mem_eval_diamond, hlang]
    exact exists_congr fun s' => and_congr_right fun _ => ih hnf.of_diamond K s'
  | mu p ψ ih =>
    have heq := eval_mu_eq_accepts hnf (fun K' s' => ih hnf.of_mu K' s') K
    change s ∈ MuFormula.eval K (.mu p ψ) ↔ _
    rw [heq]; rfl
  | nu p ψ ih =>
    have heq := eval_nu_eq_accepts hnf (fun K' s' => ih hnf.of_nu K' s') K
    change s ∈ MuFormula.eval K (.nu p ψ) ↔ _
    rw [heq]; rfl

/-- **Section 5 Main Equivalence Theorem** (`main.tex:566-571`):
For every normal-form formula `φ`, `‖φ‖ = ‖A(φ)‖` (as sets of pointed transition systems). -/
theorem formulaLanguage_eq_automatonLanguage {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) (S : Type*) :
    φ.formulaLanguage S = (encodeFormula φ).language S := by
  ext ks
  exact satisfies_iff_accepts_encodeFormula hnf ks.system ks.init

/-- Every well-formed modal $\mu$-calculus formula `φ : MuFormula ℕ` admits an equivalent
alternating tree automaton `A(φ.toNormalForm)` with `|Q| ≤ φ.size` states (`main.tex:566-571`). -/
theorem exists_automaton_language_eq.{u} {φ : MuFormula ℕ} (hwf : φ.WellFormed) :
    ∃ (ψ : MuFormula ℕ),
      ψ.NormalForm ∧
      ψ.size = φ.size ∧
      ψ.alternationDepth ≤ φ.alternationDepth ∧
      ∀ (S : Type u), φ.formulaLanguage S = (encodeFormula ψ).language S := by
  obtain ⟨hnf, hsz, _, hal⟩ := MuFormula.toNormalForm_spec hwf
  refine ⟨φ.toNormalForm, hnf, hsz, hal, fun S => ?_⟩
  ext ks
  rw [MuFormula.mem_formulaLanguage_iff, MuFormula.satisfies_iff, ← MuFormula.eval_toNormalForm]
  exact satisfies_iff_accepts_encodeFormula hnf ks.system ks.init

/-! ### Section 6 Reductions: Model Checking and Satisfiability (`main.tex:655-684`) -/

/-- **Section 6 Proposition (Model Checking Reduction to Acceptance)** (`main.tex:672-674`):
An alternating tree automaton `B` accepts `(K, s_I)` iff Player 0 has a winning strategy in the
parity game `G(B, K)` from `(B.init, s_I)`. -/
theorem modelChecking_reduction_to_acceptance {P Q S : Type*}
    (B : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S) (s_I : S) :
    B.Accepts K s_I ↔ PlayerWinsOn (B.acceptanceGame K).toGame .zero {(B.init, s_I)} :=
  Iff.rfl

/-- **Section 6 Model Checking via Parity Games for $\mu$-Calculus** (`main.tex:655-674`):
For a normal-form formula `φ`, `(K, s_I) ⊨ φ` iff Player 0 has a memoryless winning strategy
from `(⟨φ⟩, s_I)` in `G(A(φ), K)`. -/
theorem muModelChecking_iff_memoryless_win {P S : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) (K : TransitionSystem P S) (s_I : S) :
    MuFormula.Satisfies K s_I φ ↔
      PlayerWinsMemorylessOn ((encodeFormula φ).acceptanceGame K).toGame .zero
        {((encodeFormula φ).init, s_I)} := by
  rw [satisfies_iff_accepts_encodeFormula hnf K s_I, AlternatingTreeAutomaton.accepts_iff,
    playerWinsOn_iff_memoryless_of_bdd _ (fun v => encodeFormula_priority_bdd φ v.1)]

/-- **Section 6 Satisfiability Reduction to ATA Non-Emptiness** (`main.tex:680-684`):
A normal-form $\mu$-calculus formula `φ` is satisfiable over state type `S` iff the language of
`A(φ)` over `S` is nonempty. -/
theorem muSatisfiable_iff_automaton_nonempty {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) (S : Type*) :
    (∃ ks : PointedTransitionSystem P S, MuFormula.Satisfies ks.system ks.init φ) ↔
      ((encodeFormula φ).language S).Nonempty := by
  simp only [Set.Nonempty, AlternatingTreeAutomaton.mem_language_iff]
  exact exists_congr fun ks => satisfies_iff_accepts_encodeFormula hnf ks.system ks.init

end Papers.arxiv_1602_00912
