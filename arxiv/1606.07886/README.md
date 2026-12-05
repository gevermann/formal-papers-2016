# Timed Multiset Rewriting and the Verification of Time-Sensitive Distributed Systems

Complete Lean 4 (`v4.36.0`) formalization of **Max Kanovich, Tajana Ban Kirigin, Vivek Nigam, Andre Scedrov, and Carolyn Talcott**, *"Timed Multiset Rewriting and the Verification of Time-Sensitive Distributed Systems"* (`arXiv:1606.07886v1`).

Every definition, proposition, lemma, theorem, corollary, case-study specification (Figure 1 and Examples 1–3), and appendix construction (Appendices A–G) from the arXiv source (`main.tex`) is formalized without `sorry`, `admit`, or `native_decide` inside `namespace Papers.arxiv_1606_07886` on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.

## Source & Attribution

- **Title**: *Timed Multiset Rewriting and the Verification of Time-Sensitive Distributed Systems*
- **Author(s)**: Max Kanovich, Tajana Ban Kirigin, Vivek Nigam, Andre Scedrov, Carolyn Talcott
- **Copyright**: Copyright © 2016 Max Kanovich, Tajana Ban Kirigin, Vivek Nigam, Andre Scedrov, Carolyn Talcott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.07886 (`arXiv:1606.07886v1`, submitted 2016-06-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Root entry point: [Papers/arxiv_1606_07886.lean](Papers/arxiv_1606_07886/) (`Papers.arxiv_1606_07886`).

| Module | Role |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_1606_07886/Defs.lean) | Typed first-order signatures, terms, facts, configurations, time constraints, instantaneous/tick rules, timed MSRs, balanced & progressive systems, lazy time sampling, critical specs, traces, realizability, and survivability (Definitions 1–7). |
| [Progressive.lean](Papers/arxiv_1606_07886/Progressive.lean) | Fact-count invariance (Proposition 1), sharp tick-interval step bounds & counterexample to strict `< m` (Proposition 2), time divergence on infinite traces (Proposition 3), trace-length bounds (Lemma 3), and progressive lazy-trace extensions. |
| [DeltaConfig.lean](Papers/arxiv_1606_07886/DeltaConfig.lean) | Truncated timestamp differences (`TruncDiff`), canonical sorting of timestamped facts, `δ`-configurations (`DeltaConfig`), `DeltaEquiv`, and preservation of criticality and ticks. |
| [Bisimulation.lean](Papers/arxiv_1606_07886/Bisimulation.lean) | Exact `δ`-configuration bisimulation for instantaneous and lazy steps (`Cslib.LTS.IsHomBisimulation`), concrete-to-`δ` trace lifting, and critical-reachability equivalence (Theorem 5 / Appendix A). |
| [StateBound.lean](Papers/arxiv_1606_07886/StateBound.lean) | Polish-notation term encoding and combinatorial upper bound on valid `δ`-configurations (Lemma 1 / Appendix B), plus lasso and finite-reachability characterizations of realizability and survivability (Lemma 2). |
| [ComplexityEngine.lean](Papers/arxiv_1606_07886/ComplexityEngine.lean) | `Δ₂^P = P^NP` closure properties (`PWithOracle`), generic polynomial-space Savitch/lasso decision procedures and polynomial-time NP trace verifiers, and abstract oracle-parameterized upper bounds for Theorems 1–4. |
| [GroundPTS.lean](Papers/arxiv_1606_07886/GroundPTS.lean) | Concrete ground PTS decision-problem languages (`PTSRealizability`, `PTSSurvivability`, `BoundedPTS*`, `UniformBoundedPTS*`) and bit-level `RawDeltaConfig` representations. |
| [GroundPTSStep.lean](Papers/arxiv_1606_07886/GroundPTSStep.lean) | Executable ground `δ`-configuration criticality (`rawCritical`), lazy step (`rawLazyStep`), and initial-state (`rawInit`) procedures with soundness proofs. |
| [GroundPTSSound.lean](Papers/arxiv_1606_07886/GroundPTSSound.lean) | Full bidirectional soundness and completeness (`rawLazyStepWith_iff`, `rawLazyStep_iff`) linking executable `RawDeltaConfig` transitions to concrete `Configuration` lazy steps. |
| [GroundPTSEncoding.lean](Papers/arxiv_1606_07886/GroundPTSEncoding.lean) | Prefix-free bit encodings (`encGroundPTSInstance`, `encRawDelta`) and MultiTape TM `ComputableInPolyTime` proofs for validity, criticality, lazy transitions, and space/depth bounds. |
| [GroundPTSComplexity.lean](Papers/arxiv_1606_07886/GroundPTSComplexity.lean) | Unconditional (zero-oracle) MultiTape TM complexity upper bounds: `PSPACE` for realizability and survivability (Theorems 1–2), `NP` for bounded realizability (Theorem 3), and `Δ₂^P` for bounded survivability (Theorem 4). |
| [PSPACEHardness.lean](Papers/arxiv_1606_07886/PSPACEHardness.lean) | Polynomial-time Karp reduction from `TM0Window` bounded-space acceptance to ground PTS realizability and survivability, proving PSPACE-completeness of both problems (Corollary 1 / Appendix C). |
| [NPHardness.lean](Papers/arxiv_1606_07886/NPHardness.lean) | Polynomial-time Karp reduction from `SAT` (`CNF ℕ`) to fixed `n = 2` and uniform `n`-time-bounded ground PTS realizability, proving NP-completeness of both (Theorem 3 / Appendices F–G). |
| [AppendixGNotes.lean](Papers/arxiv_1606_07886/AppendixGNotes.lean) | Literal vs. repaired Appendix G sequential clause-chain encoding and formal counterexample showing both false negative and false positive for the literal pattern at `main.tex:1367`. |
| [Examples.lean](Papers/arxiv_1606_07886/Examples.lean) | Full Section 3 drone-monitoring PTS (Figure 1), critical specifications (Examples 1–3), joint-hypothesis non-vacuity witness on the first-order drone PTS, and realizability-vs-survivability separation witnesses on ground PTS instances. |

## Paper-to-Lean Coverage

| Paper Item | Source (`main.tex`) | Lean Declaration (`Papers.arxiv_1606_07886.*`) | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| Definition 1 (Timed MSR) | `main.tex:249-252` | `TypedSignature`, `Configuration`, `InstantaneousRule`, `TimedMSR`, `TimedMSR.Step` | `Defs.lean` | Formalized |
| Definition 2 (Balanced) | `main.tex:265-268` | `TimedMSR.IsBalanced` | `Defs.lean` | Formalized |
| Proposition 1 (Fact count invariant) | `main.tex:270-272` | `balanced_step_card`, `balanced_finiteTrace_card`, `balanced_infTrace_card` | `Progressive.lean` | Proved |
| Definition 3 (Progressive / PTS) | `main.tex:274-284` | `TimedMSR.IsProgressive` | `Defs.lean` | Formalized |
| Proposition 2 (Bounded steps between ticks) | `main.tex:288-300` | `progressive_between_ticks_inst_lt`, `progressive_between_ticks_le`, `prop_bounded_length_strict_counterexample` | `Progressive.lean` | Proved (sharp bound; see Formalization Notes) |
| Proposition 3 (Time tends to infinity) | `main.tex:303-308` | `progressive_infTrace_timeTendsToInfty` | `Progressive.lean` | Proved |
| Section 3 / Figure 1 (Drone PTS) | `main.tex:338-458` | `DroneSig`, `DroneParams`, `DroneParams.droneMonitoringPTS`, `droneMonitoringPTS_isProgressive`, `witness_dronePTS_realizable_survivable` | `Examples.lean` | Formalized & proved |
| Examples 1–3 (Critical specs) | `main.tex:480-511` | `example1_zeroEnergyCrit`, `example2_stalePictureCrit`, `example3_stationTimeoutCrit` | `Examples.lean` | Formalized |
| Definition 4 (Compliant trace) | `main.tex:513-515` | `CriticalSpec`, `CriticalSpec.IsCritical`, `FiniteTrace.IsCompliant`, `InfTrace.IsCompliant` | `Defs.lean` | Formalized |
| Definition 5 (Lazy time sampling) | `main.tex:545-549` | `TimedMSR.LazyStep`, `FiniteTrace.IsLazy`, `InfTrace.IsLazy` | `Defs.lean` | Formalized |
| Definition 6 (Realizability) | `main.tex:578-590` | `Realizable`, `TimeBoundedRealizable`, `PTSRealizability`, `BoundedPTSRealizability`, `UniformBoundedPTSRealizability` | `Defs.lean`, `GroundPTS.lean` | Formalized |
| Definition 7 (Survivability) | `main.tex:601-612` | `Survivable`, `TimeBoundedSurvivable`, `PTSSurvivability`, `BoundedPTSSurvivability`, `UniformBoundedPTSSurvivability` | `Defs.lean`, `GroundPTS.lean` | Formalized |
| Lemma 1 / Appendix B (`δ`-config count) | `main.tex:674-681, 1112-1132` | `ValidDeltaConfig`, `card_validDeltaConfig_le` | `StateBound.lean` | Proved |
| Lemma 2 (Lasso / finite-length witness) | `main.tex:695-698` | `exists_inf_compliant_deltaTrace_of_length_bound`, `exists_inf_compliant_iff_lasso`, `realizable_iff_delta_lasso`, `survivable_iff_no_delta_critical_within_bound` | `StateBound.lean` | Proved |
| Theorem 1 / Appendix D (Realizability ∈ PSPACE) | `main.tex:708-711, 1206-1268` | `pts_realizable_mem_PSPACE_of_oracle`, `PTSRealizability_mem_PSPACE` | `ComplexityEngine.lean`, `GroundPTSComplexity.lean` | Proved |
| Theorem 2 / Appendix E (Survivability ∈ PSPACE) | `main.tex:722-725, 1270-1310` | `pts_survivable_mem_PSPACE_of_oracle`, `PTSSurvivability_mem_PSPACE` | `ComplexityEngine.lean`, `GroundPTSComplexity.lean` | Proved |
| Corollary 1 / Appendix C (PSPACE-completeness) | `main.tex:727-729, 1134-1204` | `PTSRealizability_pspaceHard`, `PTSRealizability_pspaceComplete`, `PTSSurvivability_pspaceHard`, `PTSSurvivability_pspaceComplete` | `PSPACEHardness.lean` | Proved |
| Lemma 3 (Bounded trace length) | `main.tex:740-743` | `progressive_finiteTrace_length_le_sharp`, `progressive_finiteTrace_length_le` | `Progressive.lean` | Proved |
| Theorem 3 / Appendices F–G (Bounded realizability NP-complete) | `main.tex:748-751, 1312-1370` | `pts_timeBoundedRealizable_mem_NP_of_oracle`, `BoundedPTSRealizability_mem_NP`, `UniformBoundedPTSRealizability_mem_NP`, `BoundedPTSRealizability_two_npComplete`, `UniformBoundedPTSRealizability_npComplete` | `ComplexityEngine.lean`, `GroundPTSComplexity.lean`, `NPHardness.lean` | Proved |
| Theorem 4 (Bounded survivability ∈ `Δ₂^P`) | `main.tex:768-771` | `Delta2P`, `Delta2P_eq_PWithOracle_SAT`, `pts_timeBoundedSurvivable_mem_Delta2P_of_oracle`, `BoundedPTSSurvivability_mem_Delta2P`, `UniformBoundedPTSSurvivability_mem_Delta2P` | `ComplexityEngine.lean`, `GroundPTSComplexity.lean` | Proved |
| Theorem 5 / Appendix A (`δ`-bisimulation) | `main.tex:1058-1109` | `deltaEquiv_instStep`, `deltaEquiv_lazyStep`, `deltaEquiv_isHomBisimulation`, `compliant_finiteTrace_iff_deltaTrace`, `compliant_infTrace_iff_deltaTrace` | `Bisimulation.lean` | Proved |
| Separation & non-vacuity witnesses | Sections 3–4 | `witness_dronePTS_realizable_survivable`, `witness_groundPTS_realizable_not_survivable`, `witness_groundPTS_survivable` | `Examples.lean` | Proved |

## Upstream Libraries Reused

This formalization builds directly on canonical upstream carriers and complexity theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Labeled Transition Systems & Bisimulation (`Cslib`)**: `Cslib.Foundations.Semantics.LTS.Bisimulation` (`LTS`, `LTS.IsHomBisimulation`).
- **Complexity Classes, Oracles & Completeness (`CslibFrontier`)**: `PSPACE`, `PSPACEHard`, `PSPACEComplete`, `NP`, `NPHard`, `NPComplete`, `PolyTimeReducible`, `PWithOracle`, `SigmaP`, `PiP`, `SAT`, `CNF`, `CNF.eval`, `CookLevin` (`SAT_npComplete`), Savitch reachability (`MultiTape.Complexity.Space.Reachability`), and `TM0Window` bounded-space Turing machines (`TM2.WindowSpace`).
- **Polynomial-Time MultiTape TM Computability & Encodings (`CslibFrontier`)**: `ComputableInPolyTime` combinators over bitstrings, lists, natural numbers, and finite types (`MultiTape.Complexity.PolyTime.*`, `MultiTape.Encodings.*`) and bounded step relations (`RelatesWithinSteps`).

## Formalization Notes

1. **Proposition 2 strict inequality (`main.tex:299`, `arXiv:1606.07886`)**:
   Proposition 2 considers a trace segment `S_i →_Tick S_{i+1} → ⋯ → S_j →_Tick S_{j+1}` containing two consecutive tick transitions and states `j - i < m`, where `m` is the total number of facts in `S_0` (including the unique `Time` fact). While strictly fewer than `m` *instantaneous* steps can occur between the two ticks (at most `m - 1`, one per non-`Time` fact), the leading tick step `S_i →_Tick S_{i+1}` contributes `1` to the index difference `j - i`, allowing `j - i = m` (already when `m = 2`: one `Time` fact and one body fact).
   - **Witness**: `Papers.arxiv_1606_07886.prop_bounded_length_strict_counterexample` (`Progressive.lean`) constructs an explicit progressive timed MSR with `m = 2` and a compliant trace whose consecutive ticks occur at `i = 0` and `j = 2`, witnessing `j - i = m` and refuting `j - i < m` under standard Lean axioms.
   - **Sharp repaired bounds**: `Papers.arxiv_1606_07886.progressive_between_ticks_inst_lt` proves the strict bound `< m` on the number of instantaneous steps between ticks, `Papers.arxiv_1606_07886.progressive_between_ticks_le` proves `j - i ≤ m`, and `Papers.arxiv_1606_07886.progressive_finiteTrace_length_le_sharp` proves `L ≤ (n + 1) * (m - 1) + n` for any `n`-tick trace (which yields `L ≤ (n + 1) * m`, while `Papers.arxiv_1606_07886.progressive_finiteTrace_length_le` proves the paper's Lemma 3 bound `L ≤ (n + 2) * m + n`).

2. **Appendix G literal critical pattern (`main.tex:1367`, `arXiv:1606.07886`)**:
   In the Appendix G 3-SAT encoding (`main.tex:1334-1370`), the critical configuration pattern is written as `⟨{Start@T₁, I_C@T₂}, {T₂ ≥ T₁ + n}⟩` for `C ≠ ⊤` (without `Time@T` and with offset `n`, the number of clauses). Under lazy time sampling on `n = 2` clauses, this literal pattern produces both a false negative and a false positive:
   - On the satisfiable 2-clause tautology `φ_taut = (x₀ ∨ ¬x₀) ∧ (x₀ ∨ ¬x₀)`, firing any clause-0 rule at `T = 1` creates `I_1@2`, which immediately satisfies `T₂ = 2 ≥ 0 + 2 = T₁ + n` before clause 1 can fire, leaving no 2-tick compliant lazy trace.
   - On the unsatisfiable 2-clause formula `φ_unsat = x₀ ∧ ¬x₀`, rewriting both variable facts at `T = 0` leaves `I_0@0` permanently stuck at timestamp `0`, so `T₂ = 0 < 2` never triggers criticality even as global time ticks indefinitely; the instance is therefore both `Realizable` and `k`-time-bounded realizable for every `k : ℕ`.
   - **Witness**: `Papers.arxiv_1606_07886.appendixG_literal_crit_counterexample` (`AppendixGNotes.lean`) proves both the false negative on `φ_taut` and the false positive on `φ_unsat` under standard Lean axioms.
   - **Repaired encoding and NP-completeness**: Including `Time@T` with guard `T ≥ T₁ + (n + 1)` (`Papers.arxiv_1606_07886.encodeSATAppendixG` in `AppendixGNotes.lean`) repairs the sequential encoding, and `NPHardness.lean` proves full NP-completeness of both fixed-`n` (`n = 2`, `BoundedPTSRealizability_two_npComplete`) and uniform `n`-time-bounded realizability (`UniformBoundedPTSRealizability_npComplete`) via a polynomial-time parallel-clause Karp reduction from `SAT` whose tick bound `n = 2` is independent of the formula size.

3. **Standing hypotheses made explicit**:
   - In Theorem 5 (`main.tex:1058-1063`, `Bisimulation.lean`), `δ`-configuration equivalence is a homomorphic bisimulation on future-bounded configurations (`FutureBounded Dmax S`, meaning every fact timestamp satisfies `t ≤ S.globalTime + Dmax`), which holds automatically for every configuration reachable from an initial configuration satisfying the paper's standing `Dmax` bound (`TimestampsBounded Dmax S₀`, `main.tex:668`) under `OffsetsBounded Dmax` rules.
   - In the complexity upper bounds (Theorems 1–4), we prove both the abstract oracle-parameterized formulations (`ComplexityEngine.lean`, matching the paper's `N`, `X`, `T` oracle interfaces in Section 5 and Appendices D–F) and unconditional zero-oracle theorems (`GroundPTSComplexity.lean`) where `N`, `X`, and `T` are explicitly verified to be polynomial-time computable on MultiTape Turing machines over ground PTS instances.
