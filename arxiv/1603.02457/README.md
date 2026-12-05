# On Self-Reducibility and Reoptimization of Closest Substring Problem

Lean 4 (`v4.36.0`) formalization of Jeffrey Aborot, Henry Adorna, and Jhoirene Clemente, *"On Self-Reducibility and Reoptimization of Closest Substring Problem"* (`arXiv:1603.02457`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

Every sound definition, algorithm, example, and theorem of the paper — including **Lemma 2** (polynomial-time self-reducibility of MWISP), **Theorem 2** (NP-hardness of $\mathrm{Reopt\text{-}CSP}_{\mathcal{M}_+}$ and $\mathrm{Reopt\text{-}CSP}_{\mathcal{M}_{k^+}}$ directly from Cook–Levin `SAT`), **Algorithms 1–4**, **Example 1**, additive alignment bounds, and **Theorem 3** (exact Li–Ma–Wang approximation ratio and fixed-$r$ running time of the reoptimization PTAS) — is formally proved in `namespace Papers.arxiv_1603_02457`. Two key claims in Section 3 (**Lemma 1** and **Theorem 1**) are false as stated and are formally refuted under standard Lean axioms (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)); none of the downstream results in Section 4 depend on them.

## Source & Attribution

- **Title**: *On Self-Reducibility and Reoptimization of Closest Substring Problem*
- **Author(s)**: Jeffrey Aborot, Henry Adorna, Jhoirene Clemente
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1603.02457 (`arXiv:1603.02457`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two compiled claims in Section 3 of `arXiv:1603.02457` do not hold under Zych's definition of self-reducibility (`main.tex:149–156`) and are formally disproved under standard Lean axioms:

1. **Lemma 1 (`main.tex:160–185`, `arXiv:1603.02457`)** — *"CSP is self-reducible"*: disproved by `Papers.arxiv_1603_02457.csp_paperDelta_fails_additivity` (for the paper's sequence-deletion reduction $\Delta(\mathcal{S}, y_i) = \mathcal{S} \setminus \{S_i\}$), `Papers.arxiv_1603_02457.csp_not_structurallySelfReducible` (no reduction function $\Delta$, even without a polynomial-time restriction, satisfies conditions 1–2 for CSP over any nontrivial alphabet), and `Papers.arxiv_1603_02457.csp_not_polyTimeSelfReducible` (standing-hypothesis non-vacuity witness: `Papers.arxiv_1603_02457.cspAtomProblem_nonvacuity_witness`).
2. **Theorem 1 (`thm:gen_selfreduc`, `main.tex:200–225`, `arXiv:1603.02457`)** — *"If problem $A$ is polynomial-time reducible to problem $B$ ($A \leq_P B$), and $B$ is self-reducible, then $A$ is self-reducible"*: disproved under all three interpretations by `Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_exact_embedding` (exact cost-, atom-, and solution-preserving polynomial-time embedding into MWISP), `Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_feasibility_bijection` (polynomial-time feasibility- and optimality-preserving bijection, `main.tex:208–209`), and `Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_polyTimeReducible` (standard polynomial-time many-one decision reduction, `main.tex:187–188`) (standing-hypothesis non-vacuity witnesses: `Papers.arxiv_1603_02457.mwisp_isPolyTimeSelfReducible`, `Papers.arxiv_1603_02457.mwisp_nonvacuity_witness`).

Downstream results not formalized (depend on refuted Lemma 1 / Theorem 1): None. All Section 4 results (Theorem 2, Algorithms 2–3 and their additive bounds, Example 1, and Theorem 3) are mathematically independent of Lemma 1 and Theorem 1 and are proved in full below.

## Formalization Notes

1. **Non-additivity of consensus Hamming distance (Lemma 1, `main.tex:160–185`, `arXiv:1603.02457`)**:
   Condition 2 of Zych's self-reducibility (`main.tex:154–155`) requires $\mathrm{cost}(I, H \cup \{\alpha\}) = \mathrm{cost}(I_\alpha, H) + \mathrm{cost}(I, \alpha)$ with a term $\mathrm{cost}(I, \alpha)$ independent of $H$, and condition 1 requires every atom $\alpha$ in a feasible solution to yield a strictly smaller reduced instance whose feasible solutions correspond bijectively to those containing $\alpha$. For CSP under consensus Hamming distance, adding a substring $y_i$ can shift the columnwise plurality string $v$ depending on the remaining substrings $H$, so $\mathrm{cost}(\mathcal{S}, H \oplus y_i) - \mathrm{cost}(\mathcal{S} \setminus \{S_i\}, H)$ depends non-trivially on $H$ (`Papers.arxiv_1603_02457.csp_paperDelta_fails_additivity`). Moreover, even for an arbitrary reduction $\Delta$, CSP over any alphabet with at least two symbols fails structural self-reducibility (`Papers.arxiv_1603_02457.csp_not_structurallySelfReducible`, `Papers.arxiv_1603_02457.csp_not_polyTimeSelfReducible`; standing-hypothesis non-vacuity witness: `Papers.arxiv_1603_02457.cspAtomProblem_nonvacuity_witness`).
2. **Non-preservation of self-reducibility under polynomial-time reductions (Theorem 1, `thm:gen_selfreduc`, `main.tex:200–225`, `arXiv:1603.02457`)**:
   In `main.tex:222–223`, defining $\Delta_A$ via $\Delta_B(f(I_A), f(\alpha_A)) = f(I_{\alpha_A})$ requires the image of $f$ to be closed under $\Delta_B$ and requires the cost function of $A$ to be linear in the atom representation. Even when $B$ is polynomial-time self-reducible (MWISP, `Papers.arxiv_1603_02457.mwisp_isPolyTimeSelfReducible`, with non-vacuity witness `Papers.arxiv_1603_02457.mwisp_nonvacuity_witness`), restricting MWISP to even-cardinality graphs gives an exact cost-, atom-, and solution-preserving polynomial-time embedding into MWISP that is not structurally self-reducible (`Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_exact_embedding`). Likewise, a subset problem with quadratic cost admits a polynomial-time feasibility bijection to a linear-cost self-reducible problem (`Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_feasibility_bijection`) and a polynomial-time many-one decision reduction to MWISP (`Papers.arxiv_1603_02457.thm_gen_selfreduc_refuted_polyTimeReducible`) while failing self-reducibility.
3. **Inequality vs. equality in `BEST-ALIGN` cost analysis (`main.tex:326`, `arXiv:1603.02457`)**:
   Line 326 writes $\mathrm{cost}(\mathrm{SOL}') = \mathrm{cost}(\mathrm{OPT}) + d(v_{\mathrm{opt}}, y_{t+1})$ by appealing to self-reducibility. Because consensus recalculation on $\mathrm{SOL}'$ can strictly decrease total Hamming distance when the plurality shifts, the literal equality fails in general (`Papers.arxiv_1603_02457.bestAlign_cost_strict_lt_add_dist`). The proof of the additive bounds (`main.tex:328–329`) only requires the upper bound $\mathrm{cost}(\mathrm{SOL}') \le \mathrm{cost}(\mathrm{OPT}) + d(v_{\mathrm{opt}}, y_{t+1})$, which holds unconditionally without self-reducibility (`Papers.arxiv_1603_02457.bestAlign_cost_le_add_dist`, `Papers.arxiv_1603_02457.bestAlign_cost_le_opt_add_dist`, `Papers.arxiv_1603_02457.bestAlign_cost_le_opt_add_patLen`).
4. **Proof steps and sampling-size condition in Theorem 3 (`thm:imptas`, `main.tex:378, 414–422`, `arXiv:1603.02457`)**:
   - **Coverage of $R(\mathcal{S})$ (`main.tex:420`)**: Line 420 asserts that $\mathrm{cost}(\mathrm{SOL}_A)$ equals the minimum alignment cost over all samples in $R(\mathcal{S})$. Example 1 (`r = 4`, `k = 1`) shows this equality does not hold: $\mathrm{SOL}_A'$ has cost $4$, whereas an explicit sample in $R(\mathcal{S})$ yields consensus `BBBB` with alignment cost $1$ on $\mathcal{S}'$ (`Papers.arxiv_1603_02457.imptas_solA_gt_min_RS`). Nonetheless, Theorem 3's stated approximation ratio holds unconditionally for every $r \ge 3$ and $k \ge 1$ via $\mathrm{SOL}_B'$ alone (`Papers.arxiv_1603_02457.imptasSolB_approx_ratio`, `Papers.arxiv_1603_02457.imptasReopt_approx_ratio`), because the Li–Ma–Wang bound admits a $\frac{r+1}{r}$ margin that absorbs the single omitted subset $U_0 = \{1, \dots, r\}$ out of $\binom{r+k}{r} \ge r + 1$ subsets.
   - **Fixed-$r$ vs. uniform-$r$ running time (`main.tex:422`)**: For any fixed sampling size $r \ge 1$ (the standard PTAS regime where $r$ is a constant determined by $\varepsilon$) and any $k = t - r \ge 1$, the number of character comparisons satisfies $\mathrm{imptasReoptOps}(r, k, n, l) \le ((r+1)^r + 1) \cdot l t (n+1) (k(n+1))^r$, establishing the $O_r(ltn((t-r)n)^r)$ bound (`Papers.arxiv_1603_02457.imptasReoptOps_le`). The intermediate algebraic step $(tn)^r - (rn)^r = O(((t-r)n)^r)$ in `main.tex:422` does not hold with a constant independent of $r$ when $k = t - r = 1$ (`Papers.arxiv_1603_02457.imptas_freshmans_dream_fails`).
   - **Sampling-size domain ($r \ge 3$)**: The Li–Ma–Wang expression $1 + \frac{4|\Sigma| - 4}{\sqrt{e}(\sqrt{4r+1} - 3)}$ requires $r \ge 3$, since $\sqrt{4r+1} - 3$ is negative at $r = 1$ and zero at $r = 2$ (`Papers.arxiv_1603_02457.lmwApproxRatio_nonpos_denom_of_r_le_two`).

## Module Overview

- `Papers/arxiv_1603_02457.lean`: root umbrella exporting all submodules below.
- `Papers/arxiv_1603_02457/Defs.lean`: CSP and reoptimization (`M_+`, `M_{k^+}`) structures, consensus optimality, alignment equivalence, and monotonicity.
- `Papers/arxiv_1603_02457/SelfReducibility.lean`: Zych self-reducibility, Lemma 2 (MWISP), and formal disproofs of Lemma 1 and Theorem 1.
- `Papers/arxiv_1603_02457/BestAlign.lean`: Algorithms 2–3 (`BEST-ALIGN`, `K-BEST-ALIGN`), additive bounds, exact-consensus optimality, Example 1, and counterexample to `main.tex:326`.
- `Papers/arxiv_1603_02457/EncodedCSP.lean`: binary-encoded CSP and reoptimization languages in `CslibFrontier`, polynomial-time `2`-sequence CSP solver, and the iterative Cook/Turing reduction from CSP to `Reopt-CSP_{M_+}`.
- `Papers/arxiv_1603_02457/ReoptHardnessGadgets.lean`: sequence gadgets (`anchorSeq`, `litBlock`, `clauseSeq`, `addedSeq`), soundness/completeness distance bounds, and polynomial-time computability.
- `Papers/arxiv_1603_02457/ReoptHardness.lean`: direct Cook–Levin reductions `SAT ≤_P Reopt-CSP_{M_{k^+}}`, `Reopt-CSP_{M_+}`, and `CSP` (Theorem 2 and `M_{k^+}` generalization) plus the `NP ⊆ P` contradiction argument.
- `Papers/arxiv_1603_02457/PTASBounds.lean`: Robin-Hood Maclaurin inequality, hypergeometric Hellinger tail bound, zero-calculus Li–Ma–Wang inequality with `(r + 1) / r` slack, and master columnwise excess bound.
- `Papers/arxiv_1603_02457/PTAS.lean`: `r`-samples, Algorithm 1 (`ptasCSP`), Algorithm 4 (`imptasReopt`), Theorem 3 (`theorem3_imptas`), non-vacuity witness, and Section 4.3 formalization-note witnesses.

## Result Mapping

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1603_02457` | Status |
| :--- | :--- | :--- |
| CSP problem & consensus (`main.tex:66–70`) | `CSPInstance`, `CSPSolution`, `consensus`, `cspCost`, `familyHammingDist_consensus_le`, `cspOptCost_eq_min_patternCost` | Proved |
| Algorithm 1 (`alg:ptas_csp`, `main.tex:119–146, 378`) | `RSample`, `ptasCSP`, `ptasCSP_approx_ratio`, `ptasCSPOps_le` | Proved (`r ≥ 3`) |
| Self-reducibility (`main.tex:149–156`) | `AtomOptProblem`, `IsSelfReduction`, `IsStructurallySelfReducible`, `IsPolyTimeSelfReducible` | Defined |
| Lemma 1 (`main.tex:160–185`) | `csp_paperDelta_fails_additivity`, `csp_not_structurallySelfReducible`, `csp_not_polyTimeSelfReducible` | Refuted |
| Lemma 2 (`main.tex:193–195`) | `mwispProblem`, `mwispReduce`, `mwisp_isPolyTimeSelfReducible` | Proved |
| Theorem 1 (`thm:gen_selfreduc`, `main.tex:200–225`) | `thm_gen_selfreduc_refuted_exact_embedding`, `thm_gen_selfreduc_refuted_feasibility_bijection`, `thm_gen_selfreduc_refuted_polyTimeReducible` | Refuted |
| Definition 1 (`Reopt-CSP_{M_+}`, `main.tex:239–245`) | `IsModPlus`, `ReoptCSPPlusInstance`, `ReoptCSPPlusDecision` | Defined |
| Theorem 2 (`thm:hard`, `main.tex:247–258`) | `reoptCSPPlusDecision_npHard`, `cspDecision_npHard`, `solveTwoSeqCSP_isOptPat`, `computableInPolyTime_solveTwoSeqCSP`, `cspDecision_mem_P_of_polyTime_reoptSolver`, `reoptCSPPlus_polyTime_implies_NP_subset_P` | Proved |
| Algorithm 2 (`alg:best_align`, `main.tex:266–284, 326–330`) | `bestAlign`, `bestAlignOps_le`, `bestAlign_cost_le_opt_add_dist`, `bestAlign_cost_le_opt_add_patLen`, `bestAlign_isOptimal_of_same_consensus`, `bestAlign_cost_strict_lt_add_dist` | Proved (note on `main.tex:326`) |
| Example 1 (`ex:1`, `main.tex:291–306, 433`) | `example1Orig`, `example1S5`, `example1_orig_opt`, `example1_bestAlign_cost`, `example1_modified_opt`, `example1_summary` | Proved |
| Definition 2 & NP-hardness (`Reopt-CSP_{M_{k^+}}`, `main.tex:338–343`) | `IsModKPlus`, `ReoptCSPKPlusInstance`, `ReoptCSPKPlusDecision`, `reoptCSPKPlusDecision_npHard` | Proved |
| Algorithm 3 (`alg:k_best_align`, `main.tex:345–372`) | `kBestAlign`, `kBestAlignOps_le`, `kBestAlign_cost_le_opt_add_contrib`, `kBestAlign_cost_le_opt_add_mul`, `kBestAlign_isOptimal_of_same_consensus` | Proved |
| Algorithm 4 & Theorem 3 (`alg:imptas`, `thm:imptas`, `main.tex:383–423`) | `imptasSolA`, `imptasSolB`, `imptasReopt`, `imptasSolB_approx_ratio`, `imptasReopt_approx_ratio`, `imptasReoptOps_le`, `theorem3_imptas`, `imptas_solA_gt_min_RS`, `imptas_freshmans_dream_fails`, `imptasReopt_nonvacuity_witness` | Proved (`r ≥ 3`, fixed `r`; notes on `main.tex:420, 422`) |

## Upstream Reuse

This formalization builds directly on:

- **Mathlib**: `hammingDist` (`Mathlib.InformationTheory.Hamming`), `Finset.powersetCard` (`Mathlib.Data.Finset.Powerset`), `Real.exp` / `Real.add_one_le_exp` / `Real.exp_one_gt_d9`, `Real.sqrt`, `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Clique`), and finite order embeddings (`Finset.orderEmbOfFin`).
- **Cslib** & **CslibFrontier**: multi-tape Turing machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`, `enc_structure`, `encNat`, `encUnary`, `encList`, `encPair`, `encBool`), complexity classes and reductions (`Cslib.Complexity.InP`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`), graph representation (`Cslib.Complexity.Graph`), CNF formulas (`Cslib.Logic.PL.CNF`, `CNF.distinctVars`), and the Cook–Levin theorem (`Cslib.Complexity.CookLevin.SAT_npHard`).
