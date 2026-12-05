# A $2\ell k$ Kernel for $\ell$-Component Order Connectivity (`arXiv:1610.04711`)

Lean 4 (`v4.36.0`) formalization of Mithilesh Kumar and Daniel Lokshtanov,
*A $2\ell k$ Kernel for $\ell$-Component Order Connectivity* (`arXiv:1610.04711`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem axioms.

Every compiled definition (Definitions 1–6), lemma (Lemmas 1–16 — both their mathematical
statements and native multi-tape Turing machine `ComputableInPolyTime` algorithmic versions),
and Theorem 1 is formalized inside `namespace Papers.arxiv_1610_04711`,
including a self-contained polynomial-time Khachiyan ellipsoid LP solver over $\mathbb{Q}$ and a
certified polynomial-time kernelization algorithm (`cocKernel`, `isKernelization_cocKernel`,
`COCProblem_hasPolyKernel`) matching the $2\ell k$ vertex bound.

## Source & Attribution

- **Title**: *A $2\ell k$ Kernel for $\ell$-Component Order Connectivity*
- **Author(s)**: Mithilesh Kumar, Daniel Lokshtanov
- **Copyright**: © 2016 Mithilesh Kumar and Daniel Lokshtanov
- **Source**: https://arxiv.org/abs/1610.04711 (`arXiv:1610.04711v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_1610_04711` and are re-exported by
[`Umbrella.lean`](Papers/arxiv_1610_04711/Umbrella.lean) (`Papers/arxiv_1610_04711/Umbrella.lean`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions: bipartite allocations, $q$-expansion, twin graphs, weighted/strict expansions, $\ell$-COC, component quotient graph $\tilde{G}_{XY}$, reducible pairs, and the $\ell$-COC LP relaxation |
| `MaxMinAllocation.lean` | Abstract proofs of Lemma 1 and Lemma 2 |
| `WeightedExpansion.lean` | Abstract proofs of Lemmas 3–8 (including counterexample and repairs for Lemma 7) |
| `ReduciblePair.lean` | Abstract proofs of Lemmas 9–12 (including counterexamples and repairs for Lemmas 10 and 11) and safe small-component preprocessing |
| `LPKernel.lean` | Abstract proofs of Lemmas 13–16 (including counterexample and repair for Lemma 16) and LP optimality existence |
| `KhachiyanFoundations.lean` | Exact integer-arithmetic Khachiyan ellipsoid algorithm definitions, perturbation, and ellipsoid volume contraction invariants |
| `KhachiyanEllipsoid.lean` | Soundness and completeness of the Khachiyan LP feasibility oracle (`lpFeasible_eq_true_iff`) |
| `KhachiyanOptimize.lean` | Rational reconstruction (`euclidReconstruct`), binary search for optimal LP value (`lpOptVal`), and active-constraint vertex extraction on $[0,1]^n$ (`lpMinimizeUnitBox`) |
| `KhachiyanPolyTime.lean` | Native multi-tape TM `ComputableInPolyTime` certificates for `lpFeasible`, `lpOptVal`, and `lpMinimizeUnitBox` |
| `GraphPolyTime.lean` | Polynomial-time BFS reachability, induced connectedness check, and small-component preprocessing (`removeSmallComponents`) |
| `QExpansionPolyTime.lean` | Polynomial-time $q$-expansion finder via left-twin maximum matching (`findQExpansionCore`, executable Lemmas 4–5) |
| `ExpansionPolyTime.lean` | Polynomial-time weighted $q$-expansion and reducible-pair finder (`findWeightedQExpansion`, `findReduciblePairInAB`, executable Lemmas 6, 8, 9) |
| `COCLPPolyTime.lean` | Polynomial-time (for fixed $\ell$) $\ell$-COC LP construction and optimal solver (`cocLP`, `cocLPOptVal`, `solveCOCLP`) |
| `KernelAlgorithm.lean` | Executable Lemma 16 (`findReduciblePair`), Theorem 1 kernel (`cocKernel`, `isKernelization_cocKernel`, `COCProblem_hasPolyKernel`), and concrete non-vacuity witnesses |
| `MatchingAlgPolyTime.lean` | Polynomial-time Hall violator finder (`findHallViolator`, executable Lemma 3) and weighted $q$-expansion with explicit integer edge weights (`findWeightedQExpansionWithAlloc`, executable Lemma 6) |
| `MaxMinAcyclicAlg.lean` | Executable cycle-elimination algorithm (`acyclicAlloc`, Lemma 1) and executable definitions of `unsplittingAlloc` and `roundWeightedQExpansion` |
| `MaxMinRoundingAlg.lean` | Correctness proofs for `unsplittingAlloc` (executable Lemma 2) and `roundWeightedQExpansion` (executable repaired Lemma 7) |
| `MaxMinPolyTime.lean` | Native multi-tape TM `ComputableInPolyTime` certificates for `acyclicAlloc`, `unsplittingAlloc`, and `roundWeightedQExpansion` |

## 1:1 Correspondence with `main.tex`

> **Numbering note:** The tables and notes below number Definitions 1–6, Lemmas 1–16, and Theorem 1
> sequentially by environment kind. In the compiled `lipics-v2016` PDF, definitions, lemmas, and
> theorems share a single counter (so Lemmas 7, 10, 11, 16 and Theorem 1 appear as Lemmas 10, 16,
> 17, 22 and Theorem 23 in the shared counter).

### Definitions

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1610_04711` |
| :--- | :--- |
| $\ell$-COC & solution (`main.tex:76-83`) | `IsCOCSolution`, `IsCOCYesInstance`, `COCInstance`, `COCProblem`, `mem_COCProblem_iff` |
| Max-min allocation constraints & unsplitting (`main.tex:148-158`) | `IsBipartiteOn`, `IsEdgeWeight`, `SatisfiesCapacity`, `SatisfiesDemand`, `IsUnsplitting`, `supportGraph` |
| Definition: $q$-expansion (`main.tex:214-216`) | `HasQExpansion` |
| Definition: Twin graph $T_{AB}$ (`main.tex:219-221`) | `twinGraph` |
| Definition: Weighted, $W$-strict, strict & unsplitting $q$-expansion (`main.tex:247-251`) | `IsWeightedQExpansion`, `IsWStrictWeightedQExpansion`, `IsStrictWeightedQExpansion` |
| Definition: Quotient graph $\tilde{G}_{XY}$ (`main.tex:286-289`) | `componentQuotientGraph`, `componentWeight` |
| Definition: (Strict / minimal) reducible pair (`main.tex:290-295`) | `IsReduciblePair`, `IsStrictReduciblePair`, `IsMinimalReduciblePair` |
| $\ell$-COC LP relaxation (`main.tex:325-338`) | `IsConnectedSubset`, `IsLPFeasible`, `IsLPOptimal`, `cocLP` |

### Lemmas and Main Theorem

| Source item (`main.tex`) | Mathematical declaration(s) | Executable / poly-time declaration(s) |
| :--- | :--- | :--- |
| Lemma 1 (`main.tex:162-166`) | `exists_acyclic_allocation` | `acyclicAlloc`, `acyclicAlloc_spec`, `computableInPolyTime_acyclicAlloc` |
| Lemma 2 (`main.tex:178-180`) | `exists_unsplitting_allocation` | `unsplittingAlloc`, `unsplittingAlloc_spec`, `computableInPolyTime_unsplittingAlloc` |
| Lemma 3 (`main.tex:225-227`) | `hasQExpansion_iff_hall` | `findHallViolator`, `findHallViolator_eq_none_iff`, `findHallViolator_sound`, `computableInPolyTime_findHallViolator` |
| Lemma 4 (`main.tex:229-232`) | `expansion_lemma` | `findQExpansionCore`, `findQExpansionCore_of_expansion_hyp`, `computableInPolyTime_findQExpansionCore` |
| Lemma 5 (`main.tex:234-236`) | `qset_sound_of_closed`, `maxMatching_saturates_qExpansion_pair` | `findQExpansionCore_sound`, `findQExpansionCore_complete`, `computableInPolyTime_findQExpansionCore` |
| Lemma 6 (`main.tex:253-255`) | `exists_weightedQExpansion_pair_iff_twinGraph` | `findWeightedQExpansion` (`_sound`, `_complete`), `findWeightedQExpansionWithAlloc` (`_sound`, `_complete`, `computableInPolyTime_findWeightedQExpansionWithAlloc`) |
| Lemma 7 (`main.tex:262-264`) | `qstrict_literal_counterexample`, `exists_wStrict_unsplitting_of_weightedQExpansion`, `exists_strict_unsplitting_of_strictWeightedQExpansion` | `roundWeightedQExpansion`, `roundWeightedQExpansion_wStrict_spec`, `roundWeightedQExpansion_strict_spec`, `computableInPolyTime_roundWeightedQExpansion` |
| Lemma 8 (`main.tex:269-271`) | `weighted_expansion_lemma` | `findWeightedQExpansion_of_weighted_expansion_hyp`, `computableInPolyTime_findWeightedQExpansion` |
| Lemma 9 (`main.tex:297-299`) | `exists_reduciblePair_subset_iff` | `findReduciblePairInAB`, `findReduciblePairInAB_sound`, `findReduciblePairInAB_complete`, `computableInPolyTime_findReduciblePairInAB` |
| Lemma 10 (`main.tex:304-306`) | `redexist_literal_counterexample`, `exists_reduciblePair_of_noSmallComponents` | `removeSmallComponents`, `removeSmallComponents_spec`, `computableInPolyTime_removeSmallComponents` |
| Lemma 11 (`main.tex:311-313`) | `pack_literal_counterexample`, `reduciblePair_connected_packing`, `strictReduciblePair_connected_packing`, `reduciblePair_partition` | — |
| Lemma 12 (`main.tex:319-321`) | `exists_cocSolution_containing_reduciblePair`, `cocYesInstance_iff_delete_reduciblePair` | — |
| Lemma 13 (`main.tex:340-342`) | `lpOptimal_restrict_erase` | — |
| Lemma 14 (`main.tex:348-350`) | `exists_eq_one_of_strictReduciblePair` | — |
| Lemma 15 (`main.tex:356-358`) | `eq_one_and_zero_of_minimalReduciblePair`, `exists_lpOptimal_eq_one_of_reduciblePair` | — |
| Lemma 16 (`main.tex:364-366`) | `ker_literal_counterexample`, `ker_step_sound_and_complete` | `findReduciblePair`, `findReduciblePair_sound`, `findReduciblePair_complete`, `computableInPolyTime_findReduciblePair` |
| Theorem 1 (`main.tex:377-379`) | `cocKernel_mem_iff`, `cocKernel_k_le`, `length_cocKernel_vertices_le` | `cocKernel`, `computableInPolyTime_cocKernel`, `isKernelization_cocKernel`, `COCProblem_hasPolyKernel` |

Concrete non-vacuity witnesses for both YES- and NO-instances of `COCProblem` and `cocKernel` are
verified in `coc_nonvacuous_yes_witness` ($K_{1,3}$ with $\ell = 1, k = 1$) and
`coc_nonvacuous_no_witness` ($K_3$ with $\ell = 1, k = 1$).

## Formalization Notes

### Localized Statement Discrepancies and Sharp Repairs

During formalization of `arXiv:1610.04711`, three localized statement discrepancies were identified
in the LaTeX source (`main.tex`). Each is repairable without affecting Theorem 1, and for each we
provide a compiling counterexample under standard Lean axioms together with the sharp repaired
theorem used downstream.

1. **Lemma 7 (`main.tex:249, 262-264`) — upper bound $W$ and strictness threshold.**
   - In `main.tex:263`, the hypothesis sets $W = \max_{e \in E(G)} f(e)$ rather than the item-capacity
     upper bound $W = \max_{v \in B} w_b(v)$ used in Lemma 2. When an item $v \in B$
     has capacity $w_b(v) = 2$ split across two edges of weight $1$, $\max_{e} f(e) = 1$ even though
     unsplit rounding loses up to $w_b(v) - 1 = 1$. In addition, the rounding proof requires
     $A \neq \emptyset$ (to pick a root $r \in A$) and $W - 1 \le q$ (to avoid truncated subtraction
     when working over $\mathbb{N}$).
   - **Counterexample**: `Papers.arxiv_1610_04711.qstrict_literal_counterexample` exhibits a
     5-vertex bipartite graph ($|A|=2, |B|=3$, capacities $w_b = (2,1,1)$) with a weighted
     $2$-expansion satisfying $\max_{e} f(e) = 1$ that admits no unsplitting weighted $2$-expansion.
   - Separately, `main.tex:249` defines a *strict* $q$-expansion as $1$-strict (allocating $\ge q + 1 - 1 = q$
     to some $r \in A$, which is redundant with a $q$-expansion), whereas the proofs of Lemma 11
     (`main.tex:316`, requiring $|C_j| > 1 + \ell + (\ell - 1)$) and Lemma 15 (`main.tex:360`,
     $\sum w(v) > (2\ell - 1)|X \setminus X'|$) use strict over-satisfaction $\ge q + 1$
     (`IsStrictWeightedQExpansion`, corresponding to $2$-strict in the $W$-strict notation).
   - **Sharp repairs**: `exists_wStrict_unsplitting_of_weightedQExpansion` and
     `exists_strict_unsplitting_of_strictWeightedQExpansion` (with executable counterparts
     `roundWeightedQExpansion_wStrict_spec`, `roundWeightedQExpansion_strict_spec`, and
     `computableInPolyTime_roundWeightedQExpansion`), taking $\forall b \in B,\, w_b(b) \le W$ and
     $A \neq \emptyset$ (and $W - 1 \le q$).

2. **Lemma 10 (`main.tex:304-306`) and Lemma 16 (`main.tex:364-375`) — connected components of order $\le \ell$.**
   - The literal statements of Lemmas 10 and 16 omit the standard preprocessing assumption that $G$
     has no connected components of order at most $\ell$ (`NoSmallComponents G ℓ`, needed in
     `main.tex:308` to ensure $\tilde{B}$ has no isolated vertices and $S \neq \emptyset$), as well
     as $k \ge 1$ (explicit in the problem box `main.tex:78`). On the edgeless graph on $2\ell k$
     vertices ($\ell, k \ge 1$), $(G, k)$ is a YES-instance of $\ell$-COC, $x \equiv 0$ is the unique
     LP optimum, every $x_v = 1$ restriction strictly increases the LP value to $1$, and no reducible
     pair exists.
   - **Counterexamples**: `Papers.arxiv_1610_04711.redexist_literal_counterexample` and
     `Papers.arxiv_1610_04711.ker_literal_counterexample`.
   - **Sharp repairs**: Removing all connected components of order $\le \ell$ is a safe
     polynomial-time preprocessing rule (`isCOCYesInstance_iff_remove_small_components`,
     `removeSmallComponents_spec`, `computableInPolyTime_removeSmallComponents`). Under
     `NoSmallComponents G ℓ` and $1 \le \ell, k$, both lemmas hold unconditionally
     (`exists_reduciblePair_of_noSmallComponents`, `ker_step_sound_and_complete`,
     `findReduciblePair_sound`, `findReduciblePair_complete`), and `cocKernel` runs
     `removeSmallComponents` before searching for a reducible pair, yielding an unconditional
     Theorem 1 (`isKernelization_cocKernel`, `COCProblem_hasPolyKernel`) on arbitrary graphs.

3. **Lemma 11 part (iii) (`main.tex:291, 311-313`) — isolated components of $G[Y]$.**
   - The definition of a reducible pair (`main.tex:291`) requires $N(Y) \subseteq X$, component size
     $\le \ell$ in $G[Y]$, and a weighted $(2\ell - 1)$-expansion in $\tilde{G}_{XY}$, which permits
     an unused connected component $C$ of $G[Y]$ with $N_G(C) = \emptyset$. Such a component cannot
     be assigned to a neighbor $u_i \in N(C)$ as claimed in part (iii) (`main.tex:312-313`).
   - **Counterexample**: `Papers.arxiv_1610_04711.pack_literal_counterexample` constructs the
     3-vertex graph on $\mathrm{Fin}\,3$ with single edge $0 \sim 1$ and isolated vertex $2$
     ($\ell = 1$, $X = \{0\}$, $Y = \{1, 2\}$), where $(X, Y)$ is a reducible pair yet the component
     $\{2\}$ of $G[Y]$ has no neighbor in $X$.
   - **Sharp repairs**: Adding the hypothesis `NoRightIsolated (componentQuotientGraph G X Y)`
     recovers the full partition of $X \cup Y$ in `reduciblePair_partition`, while the disjoint
     connected packing needed for Lemmas 12 and 14 holds unconditionally without `NoRightIsolated`
     (`reduciblePair_connected_packing`, `strictReduciblePair_connected_packing`).

### Minor Implicit Hypothesis Clarifications and Complexity Conventions

In addition to the three repairs above, the Lean statements make explicit several standard implicit
conventions from the paper's proofs:

- **Lemmas 4 and 8 (`Nonempty A`)**: `expansion_lemma` and `weighted_expansion_lemma` (together with
  `findQExpansionCore_of_expansion_hyp` and `findWeightedQExpansion_of_weighted_expansion_hyp`) assume
  `Nonempty A` (equivalently `1 ≤ nA`), ruling out the vacuous empty bipartition `A = B = ∅` where
  $|B| \ge q|A|$ holds trivially yet no nonempty $X \subseteq A, Y \subseteq B$ exist.
- **Lemma 5 (`N(Y) ⊆ X`, `X.Nonempty`, `Y.Nonempty`, `1 ≤ q`)**: The literal sentence of Lemma 5
  (`main.tex:235`) omits the neighborhood-closure condition $N(Y) \subseteq X$, nonemptiness of $X$
  and $Y$, and $q \ge 1$, all of which are used in its proof and by Lemma 6. These are stated
  explicitly in `qset_sound_of_closed`, `findQExpansionCore_sound`, and `findQExpansionCore_complete`.
- **Lemma 6 (`X.Nonempty`, `Y.Nonempty`, `1 ≤ q`)**: Likewise, `exists_weightedQExpansion_pair_iff_twinGraph`,
  `findWeightedQExpansion`, and `findWeightedQExpansionWithAlloc` make explicit $1 \le q$ and
  nonemptiness of $X$ and $Y$.
- **Unary encoding of $q$ and $w_b$ in twin-graph subroutines**: The polynomial-time certificates
  for the twin-graph algorithms in Lemmas 3, 4, 5, 6, and 8 (`findHallViolator`,
  `findQExpansionCore`, `findWeightedQExpansion`, `findWeightedQExpansionWithAlloc`) encode $q$ and
  $w_b$ in unary (`encUnary`), matching the paper's explicit twin-graph constructions $T_{BA}$ and
  $T_{AB}$ (which duplicate each vertex $q$ or $w_b(v)$ times). In the $\ell$-COC kernelization,
  $q = 2\ell - 1$ and $w_b(v) \le \ell$ are bounded by constants for every fixed $\ell$.
- **Theorem 1 per-constant-$\ell$ polynomial time**: `computableInPolyTime_cocKernel`,
  `isKernelization_cocKernel`, and `COCProblem_hasPolyKernel` certify polynomial-time computability
  (`ComputableInPolyTime`) for every fixed constant $\ell \ge 1$, corresponding to the paper's
  kernelization guarantee for every constant $\ell$ without separately encoding the $n^{\mathcal{O}(\ell)}$
  degree dependence on $\ell$ inside the `ComputableInPolyTime` predicate.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph` (induced subgraphs, walks, paths, cycles, `IsAcyclic`,
  `ConnectedComponent`), `Fintype`, `Finset`, linear algebra & positive-definite matrices
  (`Matrix.PosDef`, eigenvalues, `Matrix.det`), convexity, and rational/real arithmetic.
- **`CslibFrontier`**:
  - `CslibFrontier.Computability.Complexity.Parameterized.Kernelization` (`IsKernelization`, `HasPolyKernel`)
  - `CslibFrontier.Computability.Complexity.Problems.Graph` and `Graph.Matching.{Algorithm,Correctness,PolyTime}` (`Graph`, `Graph.induced`, `maximumMatching`, `computableInPolyTime_maximumMatching`)
  - `CslibFrontier.Algorithms.Lean.MaxFlow.{AugmentingPath,BipartiteMatching}` (`IsMatching`, `IsMaxMatching`, alternating reachability)
  - `CslibFrontier.Computability.Complexity.Problems.LinearProgramming`, `Foundations.LinearAlgebra.Matrix.{BasicSolution,LinearProgramming}`, `Foundations.Analysis.Convex.Ellipsoid`, `Algorithms.LinearAlgebra.BareissElimination`, `Computability.PolyTime.LinearAlgebra.RationalElimination`
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.*` (`ComputableInPolyTime`, loop/list/option/arithmetic combinators, binary/unary/list/pair encodings)
