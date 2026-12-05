# Asynchronous Distributed Automata: A Characterization of the Modal Mu-Fragment

Lean 4 formalization of Fabian Reiter's paper *Asynchronous Distributed Automata: A
Characterization of the Modal Mu-Fragment* (`arXiv:1611.08554`, DOI
`10.4230/LIPIcs.ICALP.2017.100`).

Every compiled definition, lemma, proposition, and theorem of the paper is formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1611_08554`. Both directions of the main equivalence (`formulaToAutomaton`
and `automatonToFormulaFin`) are implemented as computable constructions.

## Source & Attribution

- **Title**: *Asynchronous Distributed Automata: A Characterization of the Modal Mu-Fragment*
- **Author(s)**: Fabian Reiter
- **Copyright**: Copyright © 2016 Fabian Reiter
- **Source**: https://arxiv.org/abs/1611.08554 (`arXiv:1611.08554`); DOI: https://doi.org/10.4230/LIPIcs.ICALP.2017.100
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_1611_08554.lean` — Top-level export module importing all submodules below.
- `Papers/arxiv_1611_08554/Defs.lean` — Labeled directed graphs (built on `Mathlib`'s `Digraph`),
  pointed digraphs modulo isomorphism, nonempty sequences (`NonemptySeq`), distributed automata
  (Definition 1), quasi-acyclicity, timings (`Timing`, `Timing.IsLossless`, `Timing.sync`),
  asynchronous runs (Definition 2), consistency, and automaton classes (`SA`, `LA`, `AA`, `QSA`,
  `QLA`, `QAA`).
- `Papers/arxiv_1611_08554/Logic.lean` — Backward modal formulas (`BModalFormula`), equational
  systems of the backward $\mu$-fragment (`MuFormula`), Knaster–Tarski least fixpoint semantics
  via `OrderHom.lfp`, finite-digraph approximant stabilization, and the class `SigmaOne`.
- `Papers/arxiv_1611_08554/LogicToAutomata.lean` — Computable flattening to modal depth $\le 1$
  (`MuFormula.flatten`), computable translation `formulaToAutomaton`, and proof of Proposition 2
  (`logic_to_automata`, `sigmaOne_subset_qaa`).
- `Papers/arxiv_1611_08554/Enables.lean` — Backward bisimulation and Proposition 3
  (`bisimulation_invariance`), enriched runs, finite lossless-asynchronous timing segments, the
  relations $\rightsquigarrow$ (`DistributedAutomaton.Advances`) and $\vdash$
  (`DistributedAutomaton.Enables`), star digraphs, and Lemma 4 (`enables_relation`).
- `Papers/arxiv_1611_08554/AutomataToLogic.lean` — Computable trace enumeration (`allTracesList`)
  and enabling-relation computation (`enablesList`), computable formula translation
  (`automatonToFormulaFin` / `automatonToFormula`), backward unraveling, and proof of Proposition 5
  (`automata_to_logic`, `automata_to_logic_fin`, `qla_subset_sigmaOne`).
- `Papers/arxiv_1611_08554/MainResult.lean` — Section 3 hierarchy inclusions (Figure 2), Theorem 1
  (`sigmaOne_eq_qaa`, `qaa_eq_qla`, `sigmaOne_eq_qla`, `main_result`, `main_result_effective`),
  and concrete intended-domain witnesses including Figure 1's formula (`fig1Formula`,
  `fig1Automaton`, `fig1Dag`, `fig1Cycle`, `cycle3`, `twoStateReachAutomaton`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1611_08554` |
| :--- | :--- |
| Definition 1 (`main.tex:268-281`) | `DistributedAutomaton`, `DistributedAutomaton.IsQuasiAcyclic` (`Defs.lean`) |
| Definition 2 (`main.tex:353-393`) | `Timing`, `Timing.IsLossless`, `Config`, `DistributedAutomaton.run`, `DistributedAutomaton.syncRun`, `DistributedAutomaton.AcceptsUnder`, `DistributedAutomaton.Accepts`, `DistributedAutomaton.IsAsynchronous`, `DistributedAutomaton.IsLosslessAsynchronous` (`Defs.lean`) |
| Backward $\mu$-fragment (`main.tex:540-655`) | `BModalFormula`, `MuFormula`, `MuFormula.lfp`, `MuFormula.approximant_stabilizes`, `MuFormula.Satisfies`, `MuFormula.Defines`, `SigmaOne` (`Logic.lean`) |
| Figure 1 (`fig:automaton`, `main.tex:608-634`) | `fig1Formula`, `fig1Automaton`, `fig1Dag`, `fig1Cycle`, `fig1Formula_satisfies_dag`, `not_fig1Formula_satisfies_cycle`, `fig1Automaton_nontrivial` (`MainResult.lean`) |
| Figure 2 (`fig:result`, `main.tex:658-708`) | `qaa_subset_qla`, `qla_subset_qsa`, `aa_subset_la`, `la_subset_sa`, `qaa_subset_aa`, `qla_subset_la`, `qsa_subset_sa` (`MainResult.lean`) |
| Theorem 1 (`thm:main-result`, `main.tex:710-726`) | `sigmaOne_eq_qaa`, `qaa_eq_qla`, `sigmaOne_eq_qla`, `main_result`, `main_result_effective` (`MainResult.lean`) |
| Proposition 2 (`prp:logic-to-automata`, `main.tex:771-941`) | `MuFormula.flatten`, `formulaToAutomaton`, `logic_to_automata`, `sigmaOne_subset_qaa` (`LogicToAutomata.lean`) |
| Proposition 3 (`prp:bisimulation-invariance`, `main.tex:999-1029`) | `IsBackwardBisimulation`, `BackwardBisimilar`, `bisimulation_invariance` (`Enables.lean`) |
| Lemma 4 (`lem:enables-relation`, `main.tex:1145-1298`) | `EnrichedConfig`, `TimingSegment`, `DistributedAutomaton.Advances`, `DistributedAutomaton.Enables`, `starDigraph`, `enables_relation`, `enables_relation_of_assign` (`Enables.lean`) |
| Proposition 5 (`prp:automata-to-logic`, `main.tex:1304-1620`) | `allTracesList`, `enablesList`, `automatonToFormulaFin`, `automatonToFormula`, `automata_to_logic`, `automata_to_logic_fin`, `qla_subset_sigmaOne` (`AutomataToLogic.lean`) |
