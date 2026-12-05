# Cuckoo Filter: Simplification and Analysis (`arXiv:1604.06067v1`)

Lean 4 formalization of David Eppstein, *"Cuckoo Filter: Simplification and Analysis"* (`arXiv:1604.06067v1`, SWAT 2016 / LIPIcs vol. 53).

All five numbered lemmas and theorems of the paper—together with the Section 3 graphical decomposition of both the simplified and original cuckoo filters, the Section 2.3 blocked cuckoo hashing foundation (Hall criterion, augmenting paths, and Kirsch–Mitzenmacher–Wieder Proposition 4.1), the Section 5 stash operations and dynamic approximate-membership contract, and the Section 6 bit-parallel Word-RAM query algorithm—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or megatheorems.

## Main Results

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1604_06067`) | Summary |
| :--- | :--- | :--- |
| Section 3 (`main.tex:126-149`) | `simplifiedFilterGraph_induce_subtable_iso_top`, `simplifiedFilterGraph_connectedComponent_equiv`, `simplifiedFilterGraph_connected_iff`, `originalFilterGraph_component_iso_hypercube`, `subtableFailure_slice_prob_eq` | Disjoint-clique decomposition ($M = N / 2^f$ cliques $K_{2^f}$), hypercube components of the original filter, and exact subtable independence under uniform hashing. |
| Section 2.3 (`main.tex:90-97`) | `hasValidPlacement_iff_forall_card_le`, `augmentable_iff_hasValidPlacement_snoc`, `blockedCuckoo_failProb_le_pow_neg`, `blockedCuckoo_failProb_bigO` | Unconditional first-principles proof of blocked cuckoo hashing: Hall criterion, augmenting-path characterization, and $O((bm)^{-b})$ / $\le m^{-b}$ failure probability for $0 < \delta \le 1/2$ and $b \ge 1 + \frac{\ln(1/\delta)}{1-\ln 2}$. |
| **Lemma 4.1** (`main.tex:172-177`) | `overfullSubtable_prob_le_exp`, `anyOverfullSubtable_prob_le_pow_neg`, `lemma_even_distribution`, `lemma_even_distribution_exact_load` | Multiplicative Chernoff bound showing that when $f \ge \log_2((\log_2 n)/b) + C$, the probability of any overfull subtable is at most $n^{-s}$. |
| **Lemma 4.2** (`lem:subtable-failure`, `main.tex:194-197`) | `lemma_subtable_failure_slice`, `lemma_subtable_failure_mul_nonOverfull`, `lemma_subtable_failure_insertion`, `lemma_subtable_failure` | For $f > (s \log_2 n) / b$ and $n$ sufficiently large, the insertion/subtable failure probability given no overfull subtables is at most $n^{-s}$. |
| **Theorem 4.3** (`main.tex:203-206`) | `theorem_overall_failure`, `theorem_overall_failure_exact_load`, `theorem_overall_failure_of_blockSize` | Overall failure probability of creating a simplified cuckoo filter for $n$ elements at load factor $1 - \delta - \delta^2$ is at most $2 n^{-s} = O(1/n^s)$ for $f > (s + 1)(\log_2 n) / b$ and $n$ sufficiently large. |
| **Theorem 5.1** (`main.tex:231-237`) | `representsWithStash_insertToStash`, `representsWithStash_delete`, `theorem_false_positive_rate_simplified`, `theorem_false_positive_rate_loadFactor`, `theorem_false_positive_rate_original`, `cuckooFilter_satisfies_approximateMembership_spec` | Per-subtable stash operations (zero false negatives, sound deletion), false positive rate $\le \frac{2n}{N(2^f-1)} = \frac{2b(1-\delta)}{2^f-1}$ with or without a stash (simplified and original filters), and dynamic `Cslib.DataStructure.ApproximateMembership.spec` contract. |
| **Theorem 6.1** (`main.tex:241-258`) | `bitParallelCarryMask_eq_zero_iff`, `bitParallelFirstMatch_eq_pow`, `cuckooFilterQueryCode`, `theorem_bit_parallel_query_time` | Bit-parallel lane matching on packed `f`-bit words (`Cslib.DataStructure.laneGet`), first-match isolation $(r \mathbin{\&} \mathop{\sim}(r - 1)) \gg f = 2^{i_0 f}$, and exact $24B + 13 = O(B)$ Word-RAM query execution (`Cslib.WordRAM.ExecWithin`) on two $B$-word cells of width $w \ge b_{\mathrm{word}} f + 1$. |

## Module Structure

- `Papers/arxiv_1604_06067.lean`: Root re-export module for `Papers.arxiv_1604_06067`.
- `Papers/arxiv_1604_06067/Defs.lean`: Nonzero `f`-bit fingerprints (`NonzeroFP`), ordered distinct cell pairs (`DistinctPair`), cell/subtable/local decompositions, XOR pairing, valid placements, overfull subtables, and uniform independent hash PMF (`uniformFilterPMF`).
- `Papers/arxiv_1604_06067/FilterGraph.lean`: Simplified and original cuckoo filter graphs, clique and hypercube isomorphisms (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`), and uniform hash factorization into independent subtable assignments and intra-subtable distinct pairs.
- `Papers/arxiv_1604_06067/BlockedCuckooHall.lean`: Hall criterion (`Mathlib.Combinatorics.Hall.Finite`), augmenting-path characterization, analytic exponent bound (`kmw_exponent_bound`), and binomial/tilted Markov tail bounds.
- `Papers/arxiv_1604_06067/BlockedCuckoo.lean`: First-principles proof of Kirsch–Mitzenmacher–Wieder Proposition 4.1 (`blockedCuckoo_failProb_le_pow_neg`, `blockedCuckoo_failProb_bigO`).
- `Papers/arxiv_1604_06067/Analysis.lean`: Section 4 analysis (Lemma 4.1 via `CslibFrontier.Probability.Chernoff`, Lemma 4.2, Theorem 4.3) and joint non-vacuity witness (`witness_section4_main_theorems`).
- `Papers/arxiv_1604_06067/StashAndFPR.lean`: Section 5 per-subtable stash state machine, Theorem 5.1 (simplified and original false positive bounds), dynamic `CslibFrontier.DataStructure.ApproximateMembership.Spec` contract, and non-vacuity witness (`witness_stashAndFPR_theorem4`).
- `Papers/arxiv_1604_06067/BitParallel.lean`: Section 6 bit-parallel matching (`CslibFrontier.DataStructure.PackedLane`), Word-RAM program (`CslibFrontier.Computability.WordRAM`), Theorem 6.1, and non-vacuity witness (`witness_bitParallel_theorem5`).

## Upstream Declarations Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Iso`, `SimpleGraph.ConnectedComponent`, `Finset.all_card_le_biUnion_card_iff_existsInjective'`, `Real.log`, `Real.logb`, `Real.exp`, `Real.rpow`, `Real.hasDerivAt_mul_log`, `Nat.xor`, `Nat.testBit`.
- **CslibFrontier**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`, `Cslib.DataStructure.ApproximateMembership.spec`, `Cslib.DataStructure.laneGet`, `Cslib.WordRAM.Code`, `Cslib.WordRAM.ExecWithin`, `Cslib.WordRAM.ExecWithin.loop_count`.
- **PaperLib**: `PaperLib.SimpleGraph.hypercubeGraph` (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`).

## Source & Attribution

- **Title**: *Cuckoo Filter: Simplification and Analysis*
- **Author(s)**: David Eppstein
- **Copyright**: Copyright (c) 2016 David Eppstein
- **Source**: https://arxiv.org/abs/1604.06067v1 (`arXiv:1604.06067v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
