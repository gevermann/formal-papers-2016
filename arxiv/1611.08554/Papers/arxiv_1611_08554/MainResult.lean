module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Reiter, "Asynchronous Distributed
   Automata: A Characterization of the Modal Mu-Fragment", arXiv:1611.08554,
   https://arxiv.org/abs/1611.08554, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2017.100.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08554.Defs
public import Papers.arxiv_1611_08554.Logic
public import Papers.arxiv_1611_08554.LogicToAutomata
public import Papers.arxiv_1611_08554.Enables
public import Papers.arxiv_1611_08554.AutomataToLogic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Main Result: Characterization of the Backward `μ`-Fragment

This module combines Propositions 2 and 5 to establish Theorem 1 (`thm:main-result`) of
Fabian Reiter, *Asynchronous Distributed Automata: A Characterization of the Modal Mu-Fragment*
(`arXiv:1611.08554`): on finite directed graphs, the backward `μ`-fragment (`Σ₁`) is effectively
equivalent to both quasi-acyclic asynchronous distributed automata (`QAA`) and quasi-acyclic
lossless-asynchronous distributed automata (`QLA`).

## Main results

- `qaa_subset_qla`, `qla_subset_qsa`, `aa_subset_la`, `la_subset_sa`, `qaa_subset_aa`,
  `qla_subset_la`, `qsa_subset_sa`: immediate class inclusions from Section 3 (Figure 2a).
- `sigmaOne_eq_qaa`, `qaa_eq_qla`, `sigmaOne_eq_qla`, `main_result`, `main_result_effective`:
  Theorem 1 (`thm:main-result`, `Σ₁ = QAA = QLA`) and effective equivalence (Figure 2b).
- `fig1Formula`, `fig1Automaton`, `fig1Dag`, `fig1Cycle`, `cycle3`, `twoStateReachAutomaton`:
  concrete non-degenerate intended-domain witnesses (including Figure 1's formula) exercising
  Theorem 1, Proposition 2, Proposition 3, Lemma 4, and Proposition 5.
-/

public section

namespace Papers.arxiv_1611_08554

universe u

/-! ### Section 3: Immediate Hierarchy of Automaton Classes (Figure 2a) -/

/-- `QAA ⊆ QLA`: every quasi-acyclic asynchronous automaton is lossless-asynchronous. -/
theorem qaa_subset_qla (k : ℕ) : QAA k ⊆ QLA k := by
  intro P hP
  obtain ⟨m, A, hqa, hasync, rfl⟩ := mem_qaa_iff.mp hP
  exact mem_qla_iff.mpr ⟨m, A, hqa, A.isAsynchronous_imp_isLosslessAsynchronous hasync, rfl⟩

/-- `QLA ⊆ QSA`: every quasi-acyclic lossless-asynchronous automaton is synchronous. -/
theorem qla_subset_qsa (k : ℕ) : QLA k ⊆ QSA k := by
  intro P hP
  obtain ⟨m, A, hqa, _, rfl⟩ := mem_qla_iff.mp hP
  exact mem_qsa_iff.mpr ⟨m, A, hqa, rfl⟩

/-- `AA ⊆ LA`: every asynchronous automaton is lossless-asynchronous. -/
theorem aa_subset_la (k : ℕ) : AA k ⊆ LA k := by
  intro P hP
  obtain ⟨m, A, hasync, rfl⟩ := mem_aa_iff.mp hP
  exact mem_la_iff.mpr ⟨m, A, A.isAsynchronous_imp_isLosslessAsynchronous hasync, rfl⟩

/-- `LA ⊆ SA`: every lossless-asynchronous automaton is synchronous. -/
theorem la_subset_sa (k : ℕ) : LA k ⊆ SA k := by
  intro P hP
  obtain ⟨m, A, _, rfl⟩ := mem_la_iff.mp hP
  exact mem_sa_iff.mpr ⟨m, A, rfl⟩

/-- `QAA ⊆ AA`: forgetting quasi-acyclicity embeds `QAA` into `AA`. -/
theorem qaa_subset_aa (k : ℕ) : QAA k ⊆ AA k := by
  intro P hP
  obtain ⟨m, A, _, hasync, rfl⟩ := mem_qaa_iff.mp hP
  exact mem_aa_iff.mpr ⟨m, A, hasync, rfl⟩

/-- `QLA ⊆ LA`: forgetting quasi-acyclicity embeds `QLA` into `LA`. -/
theorem qla_subset_la (k : ℕ) : QLA k ⊆ LA k := by
  intro P hP
  obtain ⟨m, A, _, hloss, rfl⟩ := mem_qla_iff.mp hP
  exact mem_la_iff.mpr ⟨m, A, hloss, rfl⟩

/-- `QSA ⊆ SA`: forgetting quasi-acyclicity embeds `QSA` into `SA`. -/
theorem qsa_subset_sa (k : ℕ) : QSA k ⊆ SA k := by
  intro P hP
  obtain ⟨m, A, _, rfl⟩ := mem_qsa_iff.mp hP
  exact mem_sa_iff.mpr ⟨m, A, rfl⟩

/-! ### Theorem 1 (`thm:main-result`: `Σ₁ = QAA = QLA`) -/

/-- Part 1 of Theorem 1 (`thm:main-result`): `Σ₁ = QAA`. -/
theorem sigmaOne_eq_qaa (k : ℕ) : SigmaOne k = QAA k :=
  Set.Subset.antisymm (sigmaOne_subset_qaa k)
    (Set.Subset.trans (qaa_subset_qla k) (qla_subset_sigmaOne k))

/-- Part 2 of Theorem 1 (`thm:main-result`): `QAA = QLA`. -/
theorem qaa_eq_qla (k : ℕ) : QAA k = QLA k :=
  Set.Subset.antisymm (qaa_subset_qla k)
    (Set.Subset.trans (qla_subset_sigmaOne k) (sigmaOne_subset_qaa k))

/-- Corollary of Theorem 1 (`thm:main-result`): `Σ₁ = QLA`. -/
theorem sigmaOne_eq_qla (k : ℕ) : SigmaOne k = QLA k :=
  (sigmaOne_eq_qaa k).trans (qaa_eq_qla k)

/-- Theorem 1 (`thm:main-result`): on finite labeled directed graphs, the backward `μ`-fragment
(`Σ₁`) coincides with the classes of quasi-acyclic asynchronous (`QAA`) and quasi-acyclic
lossless-asynchronous (`QLA`) distributed automata. -/
theorem main_result (k : ℕ) : SigmaOne k = QAA k ∧ QAA k = QLA k :=
  ⟨sigmaOne_eq_qaa k, qaa_eq_qla k⟩

/-- Effective form of Theorem 1 (`thm:main-result`): computable bidirectional translations
`formulaToAutomaton` and `automatonToFormulaFin` witnessing equivalence between the backward
`μ`-fragment and quasi-acyclic (lossless-)asynchronous distributed automata on all finite nonempty
labeled digraphs. -/
theorem main_result_effective (k : ℕ) :
    (∀ φ : MuFormula k,
      (formulaToAutomaton φ).IsQuasiAcyclic ∧
      (formulaToAutomaton φ).IsAsynchronous ∧
      ∀ {V : Type u} [Finite V] (G : LabeledDigraph k V) (v : V),
        (formulaToAutomaton φ).Accepts G v ↔ φ.Satisfies G v) ∧
    (∀ {m : ℕ} (A : DistributedAutomaton k (Fin m)),
      A.IsQuasiAcyclic → A.IsLosslessAsynchronous →
      ∀ {V : Type u} [Finite V] [Nonempty V] (G : LabeledDigraph k V) (v : V),
        (automatonToFormulaFin A).Satisfies G v ↔ A.Accepts G v) :=
  ⟨fun φ ↦ logic_to_automata φ,
    fun _ hqa hloss ↦ automata_to_logic_fin hqa hloss⟩

/-! ### Concrete Intended-Domain Witnesses (Figure 1, Bisimulation, and Lemma 4) -/

/-- The formula `μ (X₀, X₁). ((C₀ ∧ X₁) ∨ ⟨←⟩ X₀, [←] X₁)` from Figure 1 (`fig:automaton`),
expressing backward reachability of a `1`-labeled node from which no directed cycle is backward
reachable. -/
def fig1Formula : MuFormula 1 where
  varMax := 1
  eqns
    | ⟨0, _⟩ => ((BModalFormula.const 0).and (.var 1)).or (.bdm (.var 0))
    | ⟨1, _⟩ => .bbx (.var 1)

/-- The quasi-acyclic asynchronous distributed automaton synthesized from Figure 1's formula via
`formulaToAutomaton`. -/
def fig1Automaton : DistributedAutomaton 1 (FlatState 1 (fig1Formula.flatten.varMax + 1)) :=
  formulaToAutomaton fig1Formula

/-- A concrete 2-node directed acyclic 1-bit labeled graph `0 → 1` with `label 0 = 1` and
`label 1 = 0`. -/
def fig1Dag : LabeledDigraph 1 (Fin 2) where
  graph := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  label v _ := v == 0

/-- A concrete 2-node directed cycle `0 ↔ 1` with both nodes labeled `1`. -/
def fig1Cycle : LabeledDigraph 1 (Fin 2) where
  graph := { Adj := fun u v ↦ u ≠ v }
  label _ _ := true

/-- A concrete 3-node directed cycle `0 → 1 → 2 → 0` with all nodes labeled `1`. -/
def cycle3 : LabeledDigraph 1 (Fin 3) where
  graph := { Adj := fun u v ↦ (u.val + 1) % 3 = v.val }
  label _ _ := true

/-- Positive intended-domain witness: `(fig1Dag, 1) ⊨ fig1Formula`. -/
theorem fig1Formula_satisfies_dag : fig1Formula.Satisfies fig1Dag 1 := by
  have h1 : (0 : Fin 2) ∈ fig1Formula.approximant fig1Dag 1 1 := by
    rw [MuFormula.approximant_succ, MuFormula.operator_apply]
    change (0 : Fin 2) ∈ (BModalFormula.bbx (.var 1)).eval fig1Dag _
    rw [BModalFormula.eval_bbx]
    intro u hadj
    exact False.elim (by exact absurd hadj.2 (by decide))
  have h2 : (0 : Fin 2) ∈ fig1Formula.approximant fig1Dag 2 0 := by
    rw [MuFormula.approximant_succ, MuFormula.operator_apply]
    change (0 : Fin 2) ∈
      (((BModalFormula.const 0).and (.var 1)).or (.bdm (.var 0))).eval fig1Dag _
    rw [BModalFormula.eval_or]
    left
    rw [BModalFormula.eval_and, BModalFormula.eval_const, BModalFormula.eval_var]
    exact ⟨rfl, h1⟩
  have h3 : (1 : Fin 2) ∈ fig1Formula.approximant fig1Dag 3 0 := by
    rw [MuFormula.approximant_succ, MuFormula.operator_apply]
    change (1 : Fin 2) ∈
      (((BModalFormula.const 0).and (.var 1)).or (.bdm (.var 0))).eval fig1Dag _
    rw [BModalFormula.eval_or]
    right
    rw [BModalFormula.eval_bdm, BModalFormula.eval_var]
    exact ⟨0, ⟨rfl, rfl⟩, h2⟩
  rw [MuFormula.satisfies_iff_mem_lfp]
  exact fig1Formula.approximant_le_lfp fig1Dag 3 0 h3

/-- Negative intended-domain witness: `(fig1Cycle, 1) ⊭ fig1Formula`. -/
theorem not_fig1Formula_satisfies_cycle : ¬ fig1Formula.Satisfies fig1Cycle 1 := by
  have hbot : fig1Formula.lfp fig1Cycle ≤ ⊥ := by
    refine fig1Formula.lfp_le fig1Cycle fun i v hv ↦ ?_
    rw [MuFormula.operator_apply] at hv
    fin_cases i
    · change v ∈ (((BModalFormula.const 0).and (.var 1)).or (.bdm (.var 0))).eval fig1Cycle ⊥ at hv
      rw [BModalFormula.eval_or, BModalFormula.eval_and, BModalFormula.eval_var,
        BModalFormula.eval_bdm, BModalFormula.eval_var] at hv
      rcases hv with ⟨_, hfalse⟩ | ⟨_, _, hfalse⟩
      · exact hfalse
      · exact hfalse
    · change v ∈ (BModalFormula.bbx (.var 1)).eval fig1Cycle ⊥ at hv
      rw [BModalFormula.eval_bbx, BModalFormula.eval_var] at hv
      fin_cases v
      · exact hv 1 (show (1 : Fin 2) ≠ 0 by decide)
      · exact hv 0 (show (0 : Fin 2) ≠ 1 by decide)
  intro hsat
  rw [MuFormula.satisfies_iff_mem_lfp] at hsat
  exact hbot 0 hsat

/-- Non-vacuity and non-triviality witness for Proposition 2, Proposition 5, and Theorem 1 on
Figure 1's formula: `fig1Automaton` is quasi-acyclic and asynchronous, accepts `(fig1Dag, 1)`,
rejects `(fig1Cycle, 1)`, and round-trips faithfully through `automatonToFormula`. -/
theorem fig1Automaton_nontrivial :
    fig1Automaton.IsQuasiAcyclic ∧
    fig1Automaton.IsAsynchronous ∧
    fig1Automaton.Accepts fig1Dag 1 ∧
    ¬ fig1Automaton.Accepts fig1Cycle 1 ∧
    (automatonToFormula fig1Automaton).Satisfies fig1Dag 1 ∧
    ¬ (automatonToFormula fig1Automaton).Satisfies fig1Cycle 1 := by
  obtain ⟨hqa, hasync, heq⟩ := logic_to_automata fig1Formula
  have hloss : fig1Automaton.IsLosslessAsynchronous :=
    fig1Automaton.isAsynchronous_imp_isLosslessAsynchronous hasync
  have hacc : fig1Automaton.Accepts fig1Dag 1 :=
    (heq fig1Dag 1).mpr fig1Formula_satisfies_dag
  have hrej : ¬ fig1Automaton.Accepts fig1Cycle 1 := fun h ↦
    not_fig1Formula_satisfies_cycle ((heq fig1Cycle 1).mp h)
  refine ⟨hqa, hasync, hacc, hrej, ?_, ?_⟩
  · exact (automata_to_logic hqa hloss fig1Dag 1).mpr hacc
  · exact fun h ↦ hrej ((automata_to_logic hqa hloss fig1Cycle 1).mp h)

/-- Non-degenerate witness for Proposition 3 (`bisimulation_invariance`): `fig1Cycle` (2 vertices)
and `cycle3` (3 vertices) are non-isomorphic yet backward-bisimilar, so `fig1Automaton` rejects
`(cycle3, 0)`. -/
theorem fig1Cycle_bisimilar_cycle3 :
    IsEmpty (fig1Cycle.Iso cycle3) ∧
    BackwardBisimilar fig1Cycle 1 cycle3 0 ∧
    ¬ fig1Automaton.Accepts cycle3 0 := by
  have hnoniso : IsEmpty (fig1Cycle.Iso cycle3) := ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at hcard
    exact absurd hcard (by decide)⟩
  have hbisim : BackwardBisimilar fig1Cycle 1 cycle3 0 := by
    rw [backwardBisimilar_iff]
    refine ⟨fun _ _ ↦ True, ?_, trivial⟩
    rw [isBackwardBisimulation_iff]
    intro v w _
    refine ⟨rfl, ?_, ?_⟩
    · intro _ _
      refine ⟨⟨(w.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, ?_, trivial⟩
      change (((w.val + 2) % 3 + 1) % 3) = w.val
      fin_cases w <;> decide
    · intro _ _
      refine ⟨if v = 0 then 1 else 0, ?_, trivial⟩
      change (if v = 0 then (1 : Fin 2) else 0) ≠ v
      fin_cases v <;> decide
  refine ⟨hnoniso, hbisim, ?_⟩
  intro hacc
  exact fig1Automaton_nontrivial.2.2.2.1 ((bisimulation_invariance fig1Automaton hbisim).mpr hacc)

/-- A concrete 2-state quasi-acyclic distributed automaton (`0 → 1` on seeing a `1`-labeled
neighbor) witnessing Lemma 4 (`enables_relation`). -/
def twoStateReachAutomaton : DistributedAutomaton 1 (Fin 2) where
  init s := if s 0 then 1 else 0
  trans q N := if q = 1 ∨ (1 : Fin 2) ∈ N then 1 else 0
  accept := {1}

/-- Non-degenerate witness for Lemma 4 (`enables_relation`): on `twoStateReachAutomaton`, the
singleton neighbor trace `{[1]}` enables the length-2 trace `[0, 1]`, producing a concrete nonempty
lossless-asynchronous star timing segment realizing `[0, 1]`. -/
theorem twoStateReachAutomaton_enables_step :
    twoStateReachAutomaton.IsQuasiAcyclic ∧
    twoStateReachAutomaton.Enables {NonemptySeq.singleton 1}
      ((NonemptySeq.singleton (0 : Fin 2)).pushlast 1) ∧
    ∃ (m : { π // π ∈ ({NonemptySeq.singleton (1 : Fin 2)} : Finset (NonemptySeq (Fin 2))) } → ℕ)
      (len : ℕ)
      (seg : TimingSegment (starDigraph (k := 1) (StarLeaf {NonemptySeq.singleton (1 : Fin 2)} m)
        (fun _ _ ↦ false)) len),
      (∀ π, 1 ≤ m π) ∧ 1 ≤ len ∧ seg.IsLossless := by
  have hqa : twoStateReachAutomaton.IsQuasiAcyclic := by
    rw [DistributedAutomaton.isQuasiAcyclic_iff_acyclic]
    have hlt : ∀ q₁ q₂ : Fin 2, twoStateReachAutomaton.StrictStep q₁ q₂ → q₁.val < q₂.val := by
      intro q₁ q₂ hstep
      obtain ⟨hne, N, rfl⟩ := (DistributedAutomaton.strictStep_iff _ _ _).mp hstep
      change q₁ ≠ (if q₁ = 1 ∨ (1 : Fin 2) ∈ N then 1 else 0) at hne
      change q₁.val < (if q₁ = 1 ∨ (1 : Fin 2) ∈ N then (1 : Fin 2) else 0).val
      by_cases h1 : q₁ = 1 ∨ (1 : Fin 2) ∈ N
      · simp only [h1, ↓reduceIte] at hne ⊢
        fin_cases q₁
        · decide
        · exact absurd rfl hne
      · simp only [h1, ↓reduceIte] at hne ⊢
        fin_cases q₁
        · exact absurd rfl hne
        · exact absurd (Or.inl rfl) h1
    have htrans : ∀ q₁ q₂ : Fin 2,
        Relation.TransGen twoStateReachAutomaton.StrictStep q₁ q₂ → q₁.val < q₂.val := by
      intro q₁ q₂ h
      induction h with
      | single h₁ => exact hlt _ _ h₁
      | tail _ h₂ ih => exact Nat.lt_trans ih (hlt _ _ h₂)
    intro q hcyc
    exact Nat.lt_irrefl q.val (htrans q q hcyc)
  have hEn : twoStateReachAutomaton.Enables {NonemptySeq.singleton 1}
      ((NonemptySeq.singleton (0 : Fin 2)).pushlast 1) := by
    have htr : twoStateReachAutomaton.trans 0 {1} = 1 := by
      change (if (0 : Fin 2) = 1 ∨ (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) then 1 else 0) = 1
      simp
    rw [← htr]
    refine DistributedAutomaton.Enables.base 0 {1} {NonemptySeq.singleton 1} ?_
    intro s
    simp only [Finset.mem_singleton, exists_eq_left]
  obtain ⟨m, hm_pos, hlem⟩ := enables_relation twoStateReachAutomaton hEn
  let c₀ : EnrichedConfig (Fin 2) (Option (StarLeaf {NonemptySeq.singleton (1 : Fin 2)} m)) :=
    { node := fun x ↦ match x with
        | none => NonemptySeq.singleton ((NonemptySeq.singleton (0 : Fin 2)).pushlast 1).first
        | some u => u.1.1
      edge := fun a _ ↦ match a with
        | none => NonemptySeq.singleton ((NonemptySeq.singleton (0 : Fin 2)).pushlast 1).first
        | some u => u.1.1 }
  obtain ⟨len, seg, hlen, hloss, _, _, _, _⟩ :=
    hlem m (fun _ ↦ le_rfl) (fun _ _ ↦ false) c₀ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
  exact ⟨hqa, hEn, m, len, seg, hm_pos, hlen, hloss⟩

end Papers.arxiv_1611_08554
