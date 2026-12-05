# Internal Guidance for Satallax (`arXiv:1605.09293`)

Lean 4 (`v4.36.0`) formalization of Michael Färber and Chad Brown, *"Internal Guidance for Satallax"* (`arXiv:1605.09293`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Internal Guidance for Satallax*
- **Author(s)**: Michael Färber, Chad Brown
- **Copyright**: Copyright © 2016 Michael Färber, Chad Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1605.09293 (`arXiv:1605.09293`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the mathematical definitions, algebraic and probabilistic foundations, normalisation constructions, and algorithmic properties from Sections 2–7 of `main.tex` under `namespace Papers.arxiv_1605_09293`:

- **Section 2 (`NaiveBayes.lean`)**: Bayes' rule under conditional independence and its order-preserving log-sum reduction (`main.tex:229-240`); the Definition of monoids and commutative monoids (`main.tex:260-265`) proved equivalent to Mathlib's `AddMonoid` and `AddCommMonoid`; the positive/negative occurrence monoid `PosNegCount = ℕ × ℕ`; generalized classification data `D_l`, `D_{l,f}`, and `idf(f)` (`main.tex:284-288`); training-order invariance for commutative monoids together with a non-commutative sharpness counterexample over `FreeAddMonoid (Fin 2)` (`main.tex:277-278`); the additive homomorphism `toClassifierTable` for precalculated classification data and incremental updates (`main.tex:305-308`, `main.tex:345-346`); specialization to positive-only counts (`main.tex:246-252`); and bounds and characterizations of the positive/negative classifier and confidence factor `|p - n| / (p + n)` (`main.tex:291-303`).
- **Section 4 (`GivenClause.lean`)**: concrete term/clause syntax `ClauseTerm` and `ClauseExpr`, first-appearance consistent normalisation `consistentNormalise` and consistent Skolemisation `consistentSkolemise` (`main.tex:418-442`) with proofs of idempotence, injective-renaming invariance, exact equivalence characterizations, and all four paper examples (`main.tex:423-433`); Skolem and inference filtering (`main.tex:418-438`); the given-clause state transition, monotonicity of processed clauses, and existence of a rank-maximising unprocessed clause (`main.tex:362-370`, `main.tex:471-492`); and exact positive/negative multiset occurrence accounting when transforming proof records into classification data (`main.tex:400-405`, `main.tex:447-455`).
- **Sections 3, 5, 6, and 7 (`LearningAndTuning.lean`)**: black-box ATP models of on-line and off-line learning (`main.tex:310-349`) with permutation invariance of parallel Phase-1 aggregation and the exact factor-of-2 worst-case CPU time theorem when every problem fails (`main.tex:332-335`); the off-line pairwise ranking-inversion tuning loss (`main.tex:501-519`) with exact upper bound `|C_+| * |C \ C_+|`, zero-loss and maximal-loss characterizations, and strict-monotone invariance; Particle Swarm Optimisation velocity/position dynamics (`main.tex:521-561`), equilibrium, best-score monotonicity, and exact worst-case execution time `t * p * n * |S|`; Satallax timeslicing strategy rescaling (`main.tex:579-603`) with exact total-time normalization, proportionality, positivity, and idempotence; and the finite-set gained/lost evaluation accounting identity (`main.tex:696-727`).

Experimental benchmark measurements on the Flyspeck corpus in Section 7 (`main.tex:655-758`) are empirical measurements of OCaml Satallax runs rather than mathematical theorems; only the exact finite-set accounting identity linking baseline, guided, lost, and gained counts is formalized.

## Module Structure

- [Papers/arxiv_1605_09293.lean](Papers/arxiv_1605_09293/): Public re-export umbrella.
- [Papers/arxiv_1605_09293/NaiveBayes.lean](Papers/arxiv_1605_09293/NaiveBayes.lean): Section 2 — Naive Bayesian derivation, monoid definition, generalized classification data, incremental updates, and positive/negative classifier.
- [Papers/arxiv_1605_09293/GivenClause.lean](Papers/arxiv_1605_09293/GivenClause.lean): Section 4 — Clause syntax, consistent normalisation and Skolemisation, filtering, given-clause algorithm, proof-record transformation, and clause ranking.
- [Papers/arxiv_1605_09293/LearningAndTuning.lean](Papers/arxiv_1605_09293/LearningAndTuning.lean): Sections 3, 5, 6, and 7 — On-line/off-line learning scenarios, off-line tuning loss, Particle Swarm Optimisation, Satallax strategy rescaling, and evaluation accounting.

## Main Source-to-Lean Correspondence

| Source location (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1605_09293` |
| :--- | :--- |
| §2.2 Bayes & conditional independence (`L232-240`) | `naiveBayes_cond_eq`, `naiveBayes_cond_le_iff`, `naiveBayes_log_score_eq`, `naiveBayes_log_le_iff`, `relevance`, `relevance_eq_log_prod_of_unit_weight` |
| §2.2 Positive-example classifier (`L246-252`) | `posProbLabel`, `posProbFeatGivenLabel`, `posRelevance`, `labelOcc_nat_one_eq_card`, `coOcc_nat_one_eq_card` |
| §2.3 Monoid & commutative monoid Definition (`L260-265`) | `IsMonoidOp`, `IsCommMonoidOp`, `isMonoidOp_zero_unique`, `isMonoidOp_of_addMonoid`, `isCommMonoidOp_of_addCommMonoid`, `addMonoidOfIsMonoidOp`, `addCommMonoidOfIsCommMonoidOp` |
| §2.3 `(ℕ × ℕ, +₂)` & order invariance (`L270-278`) | `PosNegCount`, `posNeg_isCommMonoidOp`, `labelOccList_perm`, `coOccList_perm`, `idfList_perm`, `noncomm_labelOccList_order_matters` |
| §2.3 `D_l`, `D_{l,f}`, `idf`, incremental data (`L284-288`, `L305-308`) | `Example`, `labelOcc`, `coOcc`, `featDocCount`, `idf`, `one_le_idf`, `log_idf_nonneg`, `ClassifierTable`, `toClassifierTable`, `toClassifierTable_cons` |
| §2.3 Positive/negative classifier & confidence (`L291-303`) | `confidence`, `confidence_nonneg`, `confidence_le_one`, `confidence_eq_zero_iff`, `confidence_eq_one_iff`, `posNegProbLabel`, `posNegProbFeatGivenLabel`, `posNegProbFeatGivenLabel_dataset_le_add`, `posNegProbLabel_pos_iff`, `posNegRelevance` |
| §3 On-line & off-line scenarios (`L310-349`) | `onlineClassifier`, `onlineCpuTime`, `offlinePhase1Classifier`, `offlineCpuTime`, `offlinePhase1Classifier_perm`, `offlineCpuTime_eq_two_mul_online_of_all_fail`, `offlineSkippedCalls_le_two_mul`, `offlineSkippedCalls_eq_two_mul_iff` |
| §4 Given-clause algorithm & ranking (`L362-370`, `L471-492`) | `ClausePartition`, `givenClauseInit`, `givenClauseStep`, `isTerminal`, `givenClauseStep_processed_subset`, `clauseRank`, `exists_max_clauseRank`, `clauseRank_guidance_congr` |
| §4.1–4.3 Proof records, filters & transformation (`L400-455`) | `ProofRecord`, `skolemFilterRecord`, `inferenceFilterRecord`, `proofRecordToExamples`, `card_proofRecordToExamples`, `labelOcc_proofRecordToExamples`, `confidence_proofRecordToExamples_eq_one`, `proofRecordsToExamples`, `labelOcc_proofRecordsToExamples_fst`, `labelOcc_proofRecordsToExamples_snd`, `labelOcc_proofRecordsToExamples_total` |
| §4.2 Consistent normalisation & Skolemisation (`L421-442`) | `ClauseTerm`, `ClauseExpr`, `firstAppear`, `consistentNormalise`, `consistentNormalise_map`, `consistentNormalise_idem`, `consistentNormalise_eq_iff`, `consistentSkolemise`, `consistentSkolemise_map`, `consistentSkolemise_idem`, `consistentSkolemise_eq_iff`, `example_consistentSkolemise_Pxyx`, `example_consistentNormalise_Pxyx`, `example_consistentNormalise_comm_add_mul`, `example_consistentNormalise_Px_Qz` |
| §5.1 Off-line parameter tuning (`L501-519`) | `offlineTuningLossRecord`, `offlineTuningLoss`, `offlineTuningLossRecord_le_mul`, `offlineTuningLossRecord_eq_zero_iff`, `offlineTuningLossRecord_eq_mul_iff`, `offlineTuningLossRecord_comp_strictMono`, `offlineTuningLoss_perm`, `offlineTuningLoss_eq_zero_iff` |
| §5.2 Particle Swarm Optimisation (`L521-561`) | `SwarmWeights`, `paperSwarmWeights`, `Particle`, `psoNextVel`, `psoNextPos`, `psoNextVel_equilibrium`, `bestScoreAfter_ge`, `psoTotalTime`, `psoTotalTime_le`, `psoTotalTime_eq_of_timeout`, `psoWorstCase_paper_params` |
| §6 Satallax timeslicing strategies (`L579-603`) | `TimedMode`, `strategyTotalTime`, `rescaleStrategy`, `strategyTotalTime_rescale_of_gt`, `rescaleStrategy_of_le`, `rescaleStrategy_proportional`, `rescaleStrategy_duration_pos`, `rescaleStrategy_idempotent` |
| §7 Evaluation set accounting (`L696-727`) | `eval_solved_accounting`, `eval_solved_accounting_int` |
