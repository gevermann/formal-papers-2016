# Similarity-Profiled Temporal Association Pattern Mining (`arXiv:1604.05272`)

Lean 4 (`v4.36.0`) formalization of Vangipuram Radhakrishna, P. V. Kumar, and V. Janaki,
*A Novel Approach for Mining Similarity Profiled Temporal Association Patterns*
(`arXiv:1604.05272`, 2016), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A Novel Approach for Mining Similarity Profiled Temporal Association Patterns*
- **Author(s)**: Vangipuram Radhakrishna, P. V. Kumar, V. Janaki
- **Copyright**: Copyright © 2016 Vangipuram Radhakrishna, P. V. Kumar, V. Janaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1604.05272 (`arXiv:1604.05272v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proposes a single-scan method for discovering all itemsets $P \subseteq I$ in a temporal
transaction database $D_{\mathrm{temporal}} = D_1 \cup \dots \cup D_m$ whose support time sequence
$S(P) \in \mathbb{R}^m$ lies within Euclidean distance $\theta$ of a reference sequence
$R \in \mathbb{R}^m$. Rather than re-scanning the database at each itemset size $k \ge 2$, the
method records only positive and negative singleton support sequences during a single pass and
recursively propagates upper and lower support bounds via Venn-diagram complementation
(Equations 1–9), together with upper-lower bound (`ULB`), lower-lower bound (`LLB`), and lower
bound (`LB`) distances (Section 3.7, Equation 10).

This formalization models support time sequences natively in Mathlib's `EuclideanSpace ℝ τ`,
proves the complete Venn-diagram/Fréchet duality, proves order-invariance and soundness of the
four-case multi-level dynamic programming recurrence for all itemset sizes $k \ge 1$, proves
anti-monotone `ULB` pruning and 100% recall (zero false negatives) for the repaired single-scan
candidate-mining algorithm, verifies every entry of Tables 1–13 in the Section 4 case study, and
documents four clarified discrepancies with compiling counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Module Structure

All declarations live in `namespace Papers.arxiv_1604_05272` and are re-exported by
`Papers/arxiv_1604_05272.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1604_05272/Defs.lean` | `TemporalDatabase`, positive/negative/mixed counts and supports, `EuclideanSpace ℝ τ` support sequences, `IsTemporallySimilar`, `ubsts`/`lbsts`, `vennMinSeq`/`vennMaxSeq`, `eq2Case1`–`eq2Case4`, `stepMin`/`stepMax`, `dpBounds`, `frechetLowerSeq`/`frechetUpperSeq`, and `ulbDist`/`llbDist`/`paperLbDist`/`euclideanLbDist`/`euclideanUbDist`. |
| `Papers/arxiv_1604_05272/SupportBounds.lean` | Unit-interval and complementation identities, Apriori support anti-monotonicity, Venn-diagram Equations (3)–(4), exact equivalence and symmetry of Equations (5)–(6) with Fréchet bounds (Equations 8–9), reduction of Equations (1)–(2), and closed-form order-invariant soundness of `dpBounds`. |
| `Papers/arxiv_1604_05272/DistancePruning.lean` | Filtered-subsequence formulas for `ULB`/`LLB`, soundness and box-projection tightness of `euclideanLbDist`, sufficient single-scan bound `euclideanUbDist`, `ULB` anti-monotone pruning, level-wise mining algorithm `levelRetained`/`mineCandidates` with 100% recall, compiling counterexamples for all four formalization notes, and joint non-vacuity witness. |
| `Papers/arxiv_1604_05272/CaseStudy.lean` | Full formal verification of Section 4 (Tables 1–13, Steps 1–5) on the 3-item, 2-slot, 20-transaction database `caseStudyDB`, proving exact equality of true similar patterns and `mineCandidates` with `{{Y}, {X, Z}, {Y, Z}}`. |

## Source Correspondence

Section, equation, and table references refer to `arXiv:1604.05272v1`.

| Source item | Lean declaration(s) in `Papers.arxiv_1604_05272` |
| :--- | :--- |
| §3.2 Problem Statement | `TemporalDatabase`, `TemporalDatabase.IsTemporallySimilar` |
| §3.4 Positive/negative supports & sequences | `TemporalDatabase.positiveSupportSeq`, `TemporalDatabase.negativeSupportSeq`, `TemporalDatabase.positiveSupport_add_negativeSupport`, `TemporalDatabase.negativeSupportSeq_eq_oneSeq_sub` |
| §3.5 Step 4, §3.6 Step 4.1 Equations (3)–(4) Venn identities | `TemporalDatabase.positiveSupportSeq_union_eq_sub_mixed_left`, `TemporalDatabase.positiveSupportSeq_union_eq_sub_mixed_right`, `TemporalDatabase.sub_mixedSupportSeq_comm` |
| §3.6 Step 4.2 Equations (5)–(6) Venn min/max bounds | `vennMinSeq`, `vennMaxSeq`, `vennMinSeq_oneSeq_sub`, `vennMaxSeq_oneSeq_sub`, `vennMinSeq_oneSeq_sub_comm`, `vennMaxSeq_oneSeq_sub_comm`, `TemporalDatabase.vennMinSeq_le_positiveSupportSeq_union`, `TemporalDatabase.positiveSupportSeq_union_le_vennMaxSeq` |
| §3.5 Step 5, §3.6 Step 5 Equations (1)–(2) 4-case recurrence | `eq2Case1`–`eq2Case4`, `stepMin`, `stepMax`, `dpBounds`, `stepMin_oneSeq_sub`, `stepMax_oneSeq_sub`, `TemporalDatabase.step_bounds_sound`, `dpBounds_eq_frechet`, `dpBounds_eq_of_toFinset_eq`, `dpBounds_sound` |
| §3.7.1 Equations (8)–(9) `UBSTS`/`LBSTS` | `ubsts`, `lbsts`, `TemporalDatabase.lbsts_le_positiveSupportSeq_union`, `TemporalDatabase.positiveSupportSeq_union_le_ubsts`, `TemporalDatabase.lbsts_le_mixedSupportSeq`, `TemporalDatabase.mixedSupportSeq_le_ubsts` |
| §3.7.2–3.7.3 `ULB` & `LLB` distances | `ulbDist`, `llbDist`, `ulbDist_eq_sqrt_sum_filter`, `llbDist_eq_sqrt_sum_filter`, `ulbDist_antitone`, `llbDist_mono`, `ulbDist_le_dist`, `llbDist_le_dist` |
| §3.6 Step 4.4, §3.7.4 Equation (10) `LB` distance | `paperLbDist`, `euclideanLbDist`, `euclideanLbDist_le_dist`, `exists_mem_Icc_dist_eq_euclideanLbDist`, `paperLbDist_eq_euclideanLbDist_of_zero`, `euclideanLbDist_le_paperLbDist`, `paperLbDist_le_sqrt_two_mul_euclideanLbDist`, `paperLbDist_not_lower_bound` |
| §3.4–3.6 ULB pruning & single-scan algorithm | `TemporalDatabase.not_isTemporallySimilar_of_ulbDist_gt`, `levelRetained`, `mem_levelRetained_iff`, `mineCandidates`, `mem_mineCandidates_iff`, `isTemporallySimilar_mem_mineCandidates`, `mem_mineCandidates_singleton_iff`, `TemporalDatabase.isTemporallySimilar_of_euclideanUbDist_le` |
| §4 Tables 1–5 | `CaseItem`, `caseStudyDB`, `caseStudyRef`, `caseStudyThreshold`, `caseStudy_table2`, `caseStudy_table4_5` |
| §4 Table 6 (Step 3) | `caseStudy_table6` |
| §4 Tables 7–12 (§4A–C) | `caseStudy_table7_8_XY`, `caseStudy_table9_10_XZ`, `caseStudy_table11_12_YZ` |
| §4 Table 13 & Step 5 | `caseStudy_table13_XYZ`, `caseStudy_isTemporallySimilar_iff`, `caseStudy_mineCandidates_eq`, `caseStudy_XZ_refutes_subset_similarity` |
| Non-vacuity witness | `nonvacuity_temporal_mining` |

## Formalization Notes

During formalization of `arXiv:1604.05272`, four discrepancies between the informal exposition and
the underlying Euclidean/combinatorial statements were identified and resolved with compiling
counterexamples and sharp repairs:

1. **Equation (10) additive lower bound `LB = ULB + LLB` (§3.6 Step 4.4, §3.7.4):**
   Section 3.6 (Step 4.4) and Section 3.7.4 define the lower-bound distance as the sum
   `LB = ULB + LLB`. Because `ULB` and `LLB` are Euclidean (`ℓ₂`) norms over the disjoint slot sets
   `{t | U t < R t}` and `{t | R t < L t}`, their sum strictly exceeds the true Euclidean box
   distance `√(ULB² + LLB²)` whenever both terms are positive (`euclideanLbDist_lt_paperLbDist`)
   and can exceed the true Euclidean distance `dist(S, R)`, falsely pruning genuinely similar
   patterns. Theorem `paperLbDist_not_lower_bound` constructs an explicit 2-item, 2-slot database
   (`eq10CounterexampleDB`, 10 transactions per slot, `R = ⟨0.5, 0.5⟩`, `θ = 0.6`) with `ULB = 0.4`,
   `LLB = 0.3`, true distance `dist(S, R) = 0.5 ≤ 0.6`, and `paperLbDist = 0.7 > 0.6 > 0.5`.
   - **Sharp repair:** Replace Equation (10) by `euclideanLbDist R L U = √(ULB² + LLB²)`. We prove
     both universal soundness (`euclideanLbDist_le_dist`) and exact attainability on the box
     `[L, U]` (`exists_mem_Icc_dist_eq_euclideanLbDist`). Moreover,
     `paperLbDist_eq_euclideanLbDist_of_zero` shows that both formulas coincide whenever
     `ULB = 0` or `LLB = 0`, which holds throughout Section 4 (Tables 7–13 all have `LLB = 0`).

2. **Downward closure of temporal similarity and superset pruning (§3.4, §3.6 Step 5, §4 Step 5):**
   Section 3.4 ("Pruning") states that a pattern is temporally similar if and only if every subset
   is temporally similar, and Section 4 Step 5 invokes this to discard `XYZ` from the dissimilarity
   of `XY`. In fact, as Section 2 itself notes, Euclidean distance is not
   anti-monotone: in the paper's own Table 1 database (`caseStudy_XZ_refutes_subset_similarity`),
   `{X, Z}` is temporally similar (`dist = 0.2 ≤ 0.22`) while both `{X}` (`dist = √0.08 > 0.22`)
   and `{Z}` (`dist = √0.20 > 0.22`) are dissimilar. More strongly,
   `temporal_similarity_not_downward_closed` exhibits a 3-item, 2-slot database (`nonAntimonotoneDB`)
   where `P = {0, 1}` has `euclideanLbDist > θ` (via `LLB > θ`) yet its superset `Q = {0, 1, 2}`
   has `dist(S_Q, R) = 0 ≤ θ`.
   - **Sharp repair:** The genuinely downward-closed quantity is `ULB`
     (`TemporalDatabase.ulbDist_frechetUpperSeq_mono`,
     `TemporalDatabase.not_isTemporallySimilar_of_ulbDist_gt`), matching the retention rule in
     Steps 3–5 (§3.5–3.6). In Section 4 Step 5, `XYZ` is validly pruned
     because `XY` violates the `ULB` bound (`ULB(XY) = √0.05 > 0.22`), not merely because `XY` is
     dissimilar.

3. **Insufficiency of `LB ≤ θ` for true similarity without verifying true support (§3.5 Steps 4–5, §3.6 Step 4):**
   Steps 4 and 5 classify size-`≥ 2` itemsets satisfying `LB ≤ θ` directly as temporally similar
   without computing their true support. Because `euclideanLbDist ≤ dist(S, R)` is only a lower
   bound, `LB ≤ θ` is necessary (guaranteeing zero false negatives,
   `isTemporallySimilar_mem_mineCandidates`) but not sufficient. Theorem
   `single_scan_indistinguishability` constructs two 2-item, 2-slot databases (`indistDB1` and
   `indistDB2`) with identical positive and negative singleton support sequences and identical
   `LB = 0 ≤ 0.1` for `{false, true}`, where `{false, true}` is truly similar in `indistDB1`
   (`dist = 0`) and truly dissimilar in `indistDB2` (`dist = √(1/2) > 0.1`).
   - **Sharp repair:** The single-scan algorithm returns a guaranteed candidate superset
     (`isTemporallySimilar_mem_mineCandidates`, exact at level 1 by
     `mem_mineCandidates_singleton_iff`), and patterns satisfying the complementary box upper bound
     `euclideanUbDist ≤ θ` are certified truly similar without any additional scan
     (`TemporalDatabase.isTemporallySimilar_of_euclideanUbDist_le`); candidates with
     `euclideanLbDist ≤ θ < euclideanUbDist` require true-support verification to eliminate false
     positives.

4. **Typographical slip in the final term of Equation (9) (§3.7.1):**
   Equation (9) prints the trailing `m`-th coordinate of `LBSTS(I_i I_j)` as
   `\min(S_{im} + S_{jm} - 1, 0)` rather than `\max(S_{im} + S_{jm} - 1, 0)`, whereas the first
   two coordinates in Equation (9) and every Section 4 calculation (§4A–C) use
   `\max`. Theorem `eq9_trailing_min_typo_witness` records that on Section 4A's values
   `(0.4, 0.3)` the literal `\min` yields `-0.3 < 0` rather than `0`.
