# Sum-Avoiding Sets in Groups (`arXiv:1603.03068`, *Discrete Analysis* 2016:15)

This directory contains a complete Lean 4 formalization of Terence Tao and Van Vu, *Sum-avoiding sets in groups*, *Discrete Analysis* 2016:15, 31 pp (`arXiv:1603.03068`, updated 2017-01-17, DOI: https://doi.org/10.19086/da.887).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source `taovu2016.tex` of Terence Tao and Van Vu, *Sum-avoiding sets in groups* (*Discrete Analysis* 2016:15, `arXiv:1603.03068`), together with their formal counterexamples and amended formulations in `namespace Papers.arxiv_1603_03068`.

### 1. Proposition 1.1 (`taovu2016.tex:176–184`): Non-Triviality of the $2$-Torsion Subgroup

- **Compiled source statement**: The second bullet of Proposition 1.1 characterizes $\phi(A) = 1$ as including $A = H \setminus \{0\}$ where $H \le G$ is a $2$-torsion subgroup of $G$, without requiring $H \neq \{0\}$.
- **Mathematical issue**: When $H = \{0\}$ is the trivial subgroup (which satisfies $2x = 0$ for all $x \in H$), $H \setminus \{0\} = \emptyset$, and $\phi(\emptyset) = 0 \neq 1$.
- **Formal counterexample**: `Papers.arxiv_1603_03068.bot_sdiff_singleton_zero_finsetSumAvoidingNumber` in `Papers/arxiv_1603_03068/ClassificationOne.lean`.
- **Formalization**: The second disjunct of `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_eq_one_iff` adds `H ≠ ⊥`.

### 2. Definition 3.2 (Section 3 Subspace Definition, `taovu2016.tex:578`, Sentence 4): Transposed Periodic and Aperiodic Labels

- **Compiled source statement**: In Definition 3.2 (`taovu2016.tex:578`), the fourth sentence reads: *"A subspace $x + H_I$ is said to be aperiodic if $nx + H_I$ is occupied by one of the $H_1, \dots, H_{m+1}$ for some natural number $n$, and periodic otherwise."* Immediately afterward, the fifth sentence states: *"Thus for instance $G = H_\emptyset$ (the unique subspace of codimension $0$) is aperiodic for vacuous reasons, and any aperiodic subspace of codimension at least one has the wandering property."*
- **Mathematical issue**: The fourth sentence transposes the labels "aperiodic" and "periodic" and omits restricting to subgroups $H_i$ with $i \in I$ and positive standard multiples $n \ge 1$. Under the literal wording of the fourth sentence, $G = H_\emptyset$ is avoided by every internal finite subgroup $H_i$ whenever $G$ is larger than $H_i$ (failing to be occupied rather than holding vacuously), while the codimension-$1$ subgroup coset $0 + H_1 = H_1$ has $1 \cdot 0 + H_1 = H_1$ occupied by $H_1$ yet fails the wandering property since $H_1 + H_1 = H_1$. Throughout Proposition 3.4 (`taovu2016.tex:592–629`), "periodic" refers to subspaces captured by a torsion hyperplane ($nx \in H_i$ for some $i \in I$ and standard $n \ge 1$) and "aperiodic" to subspaces where $nx \notin H_i$ for all $i \in I$ and standard $n \ge 1$.
- **Formal counterexample**: `Papers.arxiv_1603_03068.errata_subspace_def_swapped_labels` in `Papers/arxiv_1603_03068/SubspaceDefs.lean` (constructed on $G_n = (\mathbb{Z}/(n+2)\mathbb{Z})^2$).
- **Formalization**: `Subspace.IsPeriodic` requires $\exists i \in I, \exists n \ge 1, n \cdot x \in H_i$, and `Subspace.IsAperiodic` is defined as `¬ S.IsPeriodic H`, matching the fifth sentence of Definition 3.2 (`taovu2016.tex:578`) and Proposition 3.4.

### 3. Proof of Proposition 3.4(i) (`taovu2016.tex:601–603`): Non-Zero Intersection with $(A \setminus \tilde{A})$

- **Compiled source statement**: In the first step of the proof of Proposition 3.4(i) (`taovu2016.tex:601–602`), to show that any $C$-involved codimension-$d$ subspace $x + H_I$ is periodic, the proof assumes $x + H_I$ is aperiodic and asserts that for every natural number $n$, $nx + H_I$ is avoided by $H_i$ and hence by $H''_i$ for every $1 \le i \le m + 1$, concluding $|(A \setminus \tilde{A}) \cap n(x + H_I)| = 0$.
- **Mathematical issue**: Aperiodicity of $x + H_I$ guarantees $(nx + H_I) \cap H''_i = \emptyset$ (for large $n$) only for indices $i \in I$. For indices $j \notin I$, the intersection $H''_j \cap (nx + H_I)$ is a union of codimension-$(d+1)$ cosets and need not be empty; in fact, $|(A \setminus \tilde{A}) \cap n(x + H_I)|$ need not even be $o(|\tilde{A}|)$.
- **Formal counterexample**: `Papers.arxiv_1603_03068.errata_prop_3_4_nonzero_residual_inter` in `Papers/arxiv_1603_03068/SubspaceCore.lean` (constructed on $G_n = (\mathbb{Z}/(n+5)\mathbb{Z})^3$ with $m = 1$, codimension $d = 1$, $H_1 = \mathbb{Z}_{n+5}^2 \times \{0\}$, $H_2 = \{0\} \times \mathbb{Z}_{n+5}^2$, and $A = H_1 \cup H_2 \cup \Delta$, where $|(A \setminus \tilde{A}) \cap (x + H_1)| = n + 5 > n + 4 = |\tilde{A}|$).
- **Formalization**: `Papers.arxiv_1603_03068.isPeriodic_of_isInvolved_of_no_succ` in `Papers/arxiv_1603_03068/SubspaceCore.lean` uses the downwards-induction hypothesis from Proposition 3.4(ii) at codimension $d + 1$ (that no codimension-$(d+1)$ subspace is $C$-involved) to bound the translated triple intersection $|(z + \tilde{A}) \cap (A \setminus \tilde{A}) \cap (r x + k x + H_I)| = o(|\tilde{A}|)$ across both $i \in I$ and $j \notin I$, and then applies Lemma 2.6 (`exists_avoids_of_isWanderingSeq`) along the subsequence $B_r = 2^r(x + H_I)$ to conclude that $x + H_I$ is periodic.

## Source & Attribution

- **Title**: *Sum-avoiding sets in groups*
- **Author(s)**: Terence Tao, Van Vu
- **Copyright**: Copyright © 2016 Terence Tao, Van Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.03068 (`arXiv:1603.03068`); DOI: https://doi.org/10.19086/da.887; *Discrete Analysis* 2016:15, 31 pp (updated 2017-01-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Disclosure

Every compiled definition, proposition, lemma, theorem, corollary, and mathematical proof in `taovu2016.tex` (*Discrete Analysis* 2016:15, `arXiv:1603.03068`) is formalized inside `namespace Papers.arxiv_1603_03068` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or unproved hypotheses. All external literature pillars cited in the paper—including the Balog–Szemerédi–Gowers theorem (`PaperLib.Combinatorics.Additive.BalogSzemerediGowers`), the Breuillard–Green–Tao / Freiman–Ruzsa structure theorem for approximate groups (`PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup`), Minkowski's second theorem (`TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond`), and the Král–Serra–Vena arithmetic removal lemma for linear systems over finite abelian groups (`PaperLib.Combinatorics.HypergraphRegularity.LinearRemoval`)—are imported directly from upstream theorems already proved under standard Lean axioms.

Three mathematical discrepancies in the compiled source text `taovu2016.tex` (Proposition 1.1 for the trivial subgroup, the transposed labels in the fourth sentence of Definition 3.2 on periodic and aperiodic subspaces in Section 3, and an equality in the proof of Proposition 3.4(i) for codimension-$d$ residual intersections) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Architecture

The formalization is organized into 19 modules under `Papers/arxiv_1603_03068/`:

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Sum-avoiding sets (`IsSumAvoidingIn`), sum-avoiding numbers (`sumAvoidingNumber`, `finsetSumAvoidingNumber`), group-isomorphism invariance, and subadditivity (Equation (5)). |
| `ClassificationOne.lean` | Proposition 1.1 (`finsetSumAvoidingNumber_eq_one_iff`), $C(1) = 3$ subgroup covering, Question 1.2 (`ErdosZeroSumQuestion`), and $k = 2$ resolution (`erdosZeroSumQuestion_two`). |
| `Counterexamples.lean` | Proposition 1.3 (dyadic cyclic group counterexample), Proposition 1.4 (Mersenne prime counterexample), negative answers to Question 1.2 for $k = 4$ and $k \ge 5$ (`not_erdosZeroSumQuestion_four`, `not_erdosZeroSumQuestion_of_five_le`), and Proposition 1.6 (complements of Sidon sets in odd-order groups). |
| `FourierUniformity.lean` | Normalized discrete Fourier transform (`normDft`, `realNormDft`), Plancherel identity, Fourier inversion, bounded-doubling shift bound (Equation (18)), and Plancherel concentration (Equations (19)–(20)). |
| `ComplexityOne.lean` | Proposition 4.1 (Equations (21)–(22): Cauchy–Schwarz bounds for complexity-one multilinear forms `complexityOneForm`) and multilinear density telescoping (Equation (24)). |
| `SmallPrimes.lean` | Section 4 sum-avoiding linear system matrix `sumAvoidingMatrix` (Equation (16), `sumAvoidingMatrix_minorGcd`), Král–Serra–Vena removal doubling bound (Equation (17)), diagonal elimination (Equation (25)), high-density subgroup dichotomy (`dense_or_small_of_no_small_prime_divisors`), and zero-sum pairs from density $> 1/2$. |
| `NonstandardNumbers.lean` | Free ultrafilters (`exists_nonprincipal_ultrafilter`), nonstandard scalars (`UltraNat`, `UltraInt`, `UltraReal`), bounded/unbounded/infinitesimal predicates, and asymptotic $O$/$o$ relations (`IsBigO`, `IsLittleO`). |
| `NonstandardFinsets.lean` | Ultraproduct groups (`UltraAddGroup`) and internal finite sets (`UltraFinset`), nonstandard cardinalities (`card`, `rcard`), iterated Minkowski sumsets (`iterSumset`), and additive pair counts (`pairCount`). |
| `NonstandardSubgroups.lean` | Finite additive subgroups (`FinAddSubgroup`), internal finite subgroups (`UltraAddSubgroup`), cosets, product-cardinality formula, and bounded-torsion subgroup generation (`adjoinBoundedTorsion`). |
| `Nonstandard.lean` | Nonstandard sum-avoiding number (`ultraFinsetSumAvoidingNumber`), Definition 2.1 (`IsSmall`, `IsLarge`, `HasComparableSize`, `IsSomewhatSumClosed`, `HasBoundedDoubling`, `Avoids`, `Occupies`, `Commensurate`, `Transverse`, `IsWanderingSeq`, `HasWanderingProperty`), and Remark 2.2 examples. |
| `NonstandardCosets.lean` | Coset intersection and fiber bounds, commensurate subgroup/supergroup translate covers, and coset-avoidance transfer. |
| `WanderingAvoidance.lean` | Lemma 2.3 (nonstandard pigeonhole principle), Lemma 2.6 (wandering sequence avoidance), and Lemma 2.7 (wandering property avoidance). |
| `FinitaryCosetProgression.lean` | Finitary symmetric box progressions (`symBoxProg`), $1$-indexed progressions (`oneIdxProg`), and abelian coset-progression extraction from large pair count (`exists_abelian_cosetProgression_of_pairCount`) via Balog–Szemerédi–Gowers and Breuillard–Green–Tao. |
| `JohnRankReduction.lean` | Geometry-of-numbers John rank and basepoint reduction (`exists_john_rank_reduction`, `exists_oneIdxProg_rank_reduction`, `exists_oneIdxProg_basepoint_reduction`) via Minkowski's second theorem on lattices. |
| `CosetProgression.lean` | Section 3 nonstandard coset progressions (`UltraCosetProgression`), minimal-rank descent (`exists_minimal_rank_ultraCosetProgression`), properness (Equation (12)), unbounded scales, and basepoint dichotomy (Equations (13)–(14)). |
| `CommensurateSubgroup.lean` | Double-counting coset avoidance, finite translate covers, signed annular progressions, rank $r = 0$ collapse (`exists_commensurate_subgroup_of_large_residual`), Proposition 3.1 (`exists_commensurate_supergroup_sdiff_avoids_cosets`), and transverse subgroup extraction (`exists_next_transverse_subgroup_of_large_residual`). |
| `SubspaceDefs.lean` | Section 3 intersection subgroups (`interSubgroup`), subspaces (`Subspace`), codimension, hyperplanes, periodic and aperiodic subspaces (Definition 3.2), cores (`IsCoreTuple`, `coreUnion`, `IsCore`), $C$-residual sets (`IsCoreResidual`), $C$-involved subspaces (`IsInvolved`), and Example 3.3 (`example_3_3_involved_and_absorbed`). |
| `SubspaceCore.lean` | Proposition 3.4 (`prop_3_4_part_i` and `prop_3_4_part_ii`) and core upgrade closing the inductive step of Theorem 2.5 (`exists_upgraded_subgroups_closing_induction`). |
| `MainTheorems.lean` | Theorem 2.5, Theorem 2.4, Theorem 1.2, Theorem 1.5, the Erdős zero-sum corollary without small prime divisors, and intended-domain non-vacuity witnesses. |

## Theorem Map

| Source Result (`taovu2016.tex`) | Lean Declaration (`namespace Papers.arxiv_1603_03068`) | Module |
|:--- |:--- |:--- |
| Proposition 1.1 | `finsetSumAvoidingNumber_eq_one_iff` | `ClassificationOne.lean` |
| Theorem 1.2 | `exists_covering_subgroups_of_finsetSumAvoidingNumber_le` | `MainTheorems.lean` |
| Question 1.2, $k = 2$ | `ErdosZeroSumQuestion`, `erdosZeroSumQuestion_two` | `ClassificationOne.lean` |
| Proposition 1.3 | `card_dyadicCounterexampleSet`, `finsetSumAvoidingNumber_dyadicCounterexampleSet`, `add_ne_zero_of_mem_dyadicCounterexampleSet` | `Counterexamples.lean` |
| Proposition 1.4 | `card_mersenneCounterexampleSet`, `finsetSumAvoidingNumber_mersenneCounterexampleSet`, `add_ne_zero_of_mem_mersenneCounterexampleSet` | `Counterexamples.lean` |
| Negative Question 1.2 ($k \ge 4$) | `not_erdosZeroSumQuestion_four`, `not_erdosZeroSumQuestion_of_five_le` | `Counterexamples.lean` |
| Theorem 1.5 | `exists_dense_subgroups_of_no_small_prime_divisors` | `MainTheorems.lean` |
| Zero-sum corollary (`lines 274–275`) | `exists_add_eq_zero_of_no_small_prime_divisors` | `MainTheorems.lean` |
| Proposition 1.6 | `finsetSumAvoidingNumber_compl_lt_four_of_isWeakAddSidon`, `finsetSumAvoidingNumber_compl_lt_four_of_isAddSidon` | `Counterexamples.lean` |
| Definition 2.1 | `IsSmall`, `IsLarge`, `HasComparableSize`, `IsSomewhatSumClosed`, `HasBoundedDoubling`, `Avoids`, `Occupies`, `Commensurate`, `Transverse`, `IsWanderingSeq`, `HasWanderingProperty` | `Nonstandard.lean` |
| Lemma 2.3 | `exists_lt_pairCount_ge_two_div_sub_infinitesimal`, `exists_lt_pos_mul_rcard_le_pairCount` | `WanderingAvoidance.lean` |
| Theorem 2.4 | `exists_covering_subgroups_nonstandard`, `exists_covering_subgroups_of_ultraFinsetSumAvoidingNumber_le` | `MainTheorems.lean` |
| Theorem 2.5 | `exists_transverse_subgroups_of_isSomewhatSumClosed` | `MainTheorems.lean` |
| Lemma 2.6 | `exists_avoids_of_isWanderingSeq` | `WanderingAvoidance.lean` |
| Lemma 2.7 | `avoids_of_hasWanderingProperty`, `avoids_self_of_hasWanderingProperty` | `WanderingAvoidance.lean` |
| Proposition 3.1 | `exists_commensurate_supergroup_sdiff_avoids_cosets` | `CommensurateSubgroup.lean` |
| Example 3.3 (`line 583`) | `example_3_3_involved_and_absorbed` | `SubspaceDefs.lean` |
| Proposition 3.4 | `prop_3_4_part_i`, `prop_3_4_part_ii` | `SubspaceCore.lean` |
| Proposition 4.1 | `abs_complexityOneForm_le_sup_first`, `abs_complexityOneForm_le_sup_pair` | `ComplexityOne.lean` |
