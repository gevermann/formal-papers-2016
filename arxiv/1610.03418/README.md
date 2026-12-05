# Uniform Avoidance Coupling of Simple Random Walks (`arXiv:1610.03418v1`)

Lean 4 formalization of Ewa J. Infeld, *Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`, `uac2.tex`).

## Scope & Verification

All definitions, theorems, propositions, lemmas, corollaries, examples, and remarks originally proved in Sections 1–8 of `arXiv:1610.03418v1` are formalized in `Papers/arxiv-1610.03418/` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Verified source discrepancies and repairs**: Example 2.1 (`uac2.tex:266, 268, 286`), Section 6 uniqueness claims (`uac2.tex:542, 546, 579-581, 594-596`), Example 7.2 (`uac2.tex:614-616`), and two proof details in Theorem 7.7 (`uac2.tex:651, 655`) have mathematical discrepancies in the compiled preprint. For each of these, the formalization proves a compiling counterexample on genuine carriers and establishes the sharp repaired statement (see [Formalization Notes](#formalization-notes)).
- **Proof-level clarifications**: At `uac2.tex:222`, the `k`-token display swaps subscripts (`v^i_t = v^j_{t+1}` vs. `X^i_{t+1} ≠ X^j_t`), matching the clarifying prose immediately following it and `uac2.tex:228, 329`; `IsMultiAvoidanceCoupling` and `IsMultiMarkovianAvoidanceProcess` formalize the sequential condition `X i (t + 1) ≠ X j t` for `i < j`. In the proof of Theorem 8.10 (`uac2.tex:923`), the boundary case `|(N(y) \ B) ∩ N(x)| = 1` for odd `k = 2ℓ + 1` is resolved using `IsSRGWith.param_eq` and `Even (k * ℓ)`.
- **Literature survey citations**: General background results cited from Angel et al. and Feldheim for `M_s` (`s ∈ (0, 1)`) and general complete graphs (`uac2.tex:320-324, 407-410`) are treated as external background context; the concrete separation constructions and `s = 0` (`K_3`) impossibility proved in Section 3 (`uac2.tex:351-406, 411`) are formalized in `SeparationExamples.lean`.

## Source & Attribution

- **Title**: *Uniform Avoidance Coupling of Simple Random Walks*
- **Author(s)**: Ewa J. Infeld
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1610.03418 (`arXiv:1610.03418v1`); arXiv math.PR (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Sections / Source | Main Contents |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1–2 (`uac2.tex:97-116, 220-237`) | Couplings, turn-based avoidance couplings, stationary Markovian avoidance processes (`IsMarkovChainWithKernel`, `IsAvoidanceCoupling`, `IsMarkovianAvoidanceCoupling`, `k`-walk generalizations) |
| `UniformCoupling.lean` | Sections 3, 4.1 (`uac2.tex:326-346, 424-432`) | Turn-based `superMarkovianKernel`, `2`- and `k`-walk super-Markovian couplings (`IsMultiSuperMarkovianAvoidanceCoupling`), Theorem 3.2, filtering criteria for marginal path laws, `IsUniformAvoidanceCoupling`, Theorem 4.2 |
| `SRWUniform.lean` | Sections 3, 4.2, 8.2 (`uac2.tex:326-329, 437-439, 445, 474-476, 721, 772`) | `IsSRWMultiSuperMarkovianAvoidanceCoupling`, `IsUniformSRWAvoidanceCoupling`, Remark 4.6 (`not_admitsUniformSRWAvoidanceCoupling_top`), `shannonEntropyReal` degree lower bound, `IsMinEntropyUniformSRWAvoidanceCoupling`, closed-set stationary measure constructor |
| `Counterexamples.lean` | Examples 1.5, 2.1; Theorem 4.7 (`uac2.tex:184-201, 242-290, 478-483`) | Impossibility of SRW avoidance couplings on `pathGraph n`, no UAC on finite trees (`G.IsTree`), spider tree `(3/4, 1/4)` disproof and repaired `(3/5, 2/5)` non-Markovian witness |
| `SeparationExamples.lean` | Examples 3.3, 4.5; Theorem 3.4 (`uac2.tex:351-411, 447-472`) | `K_{ab}` cluster super-Markovian coupling and non-uniformity on `K_4`, Markovian vs. super-Markovian separation on `Fin 3` (`K_3^*`), impossibility of SRW avoidance couplings on `K_3` (`s = 0`) |
| `Cycles.lean` | Examples 1.4, 4.4, 7.2; Section 6 (`uac2.tex:119-182, 441, 542-601, 614-616`) | Fixed-distance couplings (`2` and `k ≤ n/2` tokens), uniform cycle rigidity, `alternatingCycleKernel` counterexamples, repaired `C_4`/`C_5`/`C_n` characterizations |
| `ForbiddenStates.lean` | Section 7 (`uac2.tex:607-660`) | Semantic forbidden states, inductive generations `F_i` and closure `F`, Hall / `PMF` / matching equivalences, soundness, completeness, tree elimination, integer `lcm` flow test (`TauCeti.Flow`), augmentation and round bounds, `cycleGraph 8` erratum witness |
| `BipartiteCoupling.lean` | Example 5.2 (`uac2.tex:491-532`) | Three-case `bipartiteCouplingPMF` on finite bipartite graphs with minimum degree `≥ 2`, SRW marginals, strict entropy excess on `K_{3,3}` |
| `GraphClasses.lean` | Examples 5.1, 8.2–8.4; Theorem 8.1; Remark 8.5 (`uac2.tex:487-489, 665-692`) | Automorphism theorem (`isoCouplingKernel`, `isoStepF`, `isoStepG`), hypercube `Q_n`, `6`-vertex degree-1 bridge graph, clique prisms `K_n □ K_2`, symmetric-group Cayley graphs |
| `RegularGraphs.lean` | Section 8.2 (`uac2.tex:698-778`) | `(n - 2)`- and `(n - 3)`-regular constructions (Remark 8.6, Figure 4 `complMatchingGraph6`), 12-vertex `4`-regular counterexample (Example 8.7, Figure 5 `fig5Graph12`), Lemma 8.8 equivalence of UAC and minimum-entropy UAC for regular graphs |
| `StronglyRegular.lean` | Section 8.2 (`uac2.tex:781-929`) | Strongly regular parameters, Theorem 8.10 (`F = F₀`), `μ = λ + 1` theorem (`uac2.tex:866`), Corollary 8.11, conference graphs and `C_5` (Remark 8.12), `N(y) \ B` dichotomy (Remark 8.13), minimum-entropy optimality of bipartite matchings, and `K_{3,3}` non-super-Markovian witness (Remark 8.14) |

## Formalization Notes

This document records mathematical discrepancies found while formalizing Ewa J. Infeld, *Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`, `uac2.tex`), together with compiling counterexamples and repaired statements in `Papers/arxiv-1610.03418/`.

### 1. Spider Tree Stationary Weights (Example 2.1, `uac2.tex:266, 268, 286`)

- **Compiled statement**: In Example 2.1, the transition rule from `((i, 1), (j, 2))` (`i ≠ j`) assigns probability `3/4` to `((i, 2), (j, 1))` and `1/4` to `((0, 0), (j, 3))` (`uac2.tex:266`), and asserts that each token has the simple random walk stationary distribution, in particular `1/6` at the root `(0, 0)` (`uac2.tex:268, 286`).
- **Discrepancy**: Under the `(3/4, 1/4)` transition kernel on `spiderTree3`, any invariant probability measure `s` satisfies `(s.map Prod.fst) {0} + (s.map Prod.snd) {0} = 1/4 ≠ 1/3`, so no invariant probability measure gives both tokens simple random walk marginals. Its unique symmetric invariant distribution assigns `1/8` (not `1/6`) to `(0, 0)` per token.
- **Counterexamples (`Papers/arxiv-1610.03418/Counterexamples.lean`)**:
  - `Papers.arxiv_1610_03418.spiderOrigKernel_center_marginal_sum`
  - `Papers.arxiv_1610_03418.not_exists_srw_marginals_spiderOrig`
  - `Papers.arxiv_1610_03418.spiderOrigMeasure_center_marginals`
- **Repair (`Papers/arxiv-1610.03418/Counterexamples.lean`)**: Replacing the weights `(3/4, 1/4)` by `(3/5, 2/5)` (`spiderRepairedKernel`, `spiderRepairedMeasure`) gives a stationary Markovian avoidance process whose one-step coordinate laws match the simple random walk (`isMarkovianAvoidanceProcess_spiderRepaired`, `spiderRepaired_stationary_marginals`, `spiderRepaired_pair_succ_fstCoord`), while preserving the intended path-history non-Markovianity (`3/5 ≠ 1/2` after `[3, 2, 1]`, proved in `spiderRepaired_prefixLaw_three_four` and `not_isMarkovChainWithKernel_spiderRepaired`).

### 2. Cycle Rigidity Without Non-Adjacency or Distance Monotonicity (Section 6: Theorems 6.1, 6.2, Lemma 6.4, Theorem 6.5, `uac2.tex:542, 546, 579-581, 594-596`)

- **Compiled statements**:
  - `uac2.tex:542` (Theorem 6.1): every Markovian avoidance coupling of simple random walks on `C_4` is a uniform fixed-distance avoidance coupling.
  - `uac2.tex:546` (Theorem 6.2): every Markovian avoidance coupling of simple random walks on `C_5` is a uniform fixed-distance avoidance coupling.
  - `uac2.tex:579-581` (Lemma 6.4): at a positive-stationary-mass state `(1, y)` minimizing clockwise distance from `X` to `Y`, the transition probability of increasing clockwise distance (`(1, y) → (n, y + 1)`) is `0`.
  - `uac2.tex:594-596` (Theorem 6.5): every Markovian avoidance coupling of simple random walks on `C_n` (`n ≥ 4`) is a uniform fixed-distance avoidance coupling.
- **Discrepancy**: Turn-based Markovian (indeed super-Markovian) avoidance couplings can alternate between clockwise distances `d₀` and `d₀ + 2`, violating both clockwise-distance minimality (`d₀ ↦ d₀ + 2` with positive probability) and uniformity (`uac2.tex:542, 546, 579-581, 594-596`). For `n = 4, 5` this uses adjacent pairs (`d₀ = 1`); for `n ≥ 6` (`d₀ = 2`), even all positive-mass stationary pairs are non-adjacent.
- **Counterexamples (`Papers/arxiv-1610.03418/Cycles.lean`)**:
  - `Papers.arxiv_1610_03418.isSRWStationarySuperMarkovianAvoidanceCoupling_alternatingCycle`
  - `Papers.arxiv_1610_03418.isSRWMarkovianAvoidanceCoupling_alternatingCycle`
  - `Papers.arxiv_1610_03418.not_isUniformSRWAvoidanceCoupling_alternatingCycle`
  - `Papers.arxiv_1610_03418.exists_step_cycleCwDist_gt_of_min_alternatingCycle`
  - `Papers.arxiv_1610_03418.not_adj_of_alternatingCycleMeasure_two`
- **Sharp Repairs (`Papers/arxiv-1610.03418/Cycles.lean`)**:
  - Excluding adjacent pairs in the stationary support (`∀ x y, s {(x, y)} ≠ 0 → ¬ (cycleGraph n).Adj x y`) makes every Markovian avoidance coupling uniform on `C_4` (`IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_four`, `isUniformSRWAvoidanceCoupling_cycleGraph_four_iff`) and `C_5` (`IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_five`, `isUniformSRWAvoidanceCoupling_cycleGraph_five_iff`).
  - For all `n ≥ 4`, a Markovian avoidance coupling on `C_n` is uniform if and only if clockwise distance is non-increasing along every positive-probability transition from the stationary support (`IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_of_cycleCwDist_le`, `isUniformSRWAvoidanceCoupling_cycleGraph_iff_cycleCwDist_le`).

### 3. Diagonal Pairs in Cycle Forbidden States (Example 7.2, `uac2.tex:614-616`)

- **Compiled statement**: Example 7.2 states that on `C_n`, a pair `(x, y)` is forbidden if and only if `x ~ y` (and `uac2.tex:786` likewise describes `F₀` as pairs `(x, y)` with `x ~ y`).
- **Discrepancy**: Diagonal pairs `(x, x)` are not adjacent (`¬ (cycleGraph n).Adj x x`) yet are forbidden under Definition 7.1 (`uac2.tex:607-609`), because any avoidance coupling assigns stationary mass `0` to `(x, x)`.
- **Counterexample & Repair (`Papers/arxiv-1610.03418/ForbiddenStates.lean`, `Cycles.lean`)**:
  - `Papers.arxiv_1610_03418.isForbiddenState_diag` establishes `IsForbiddenState G (x, x)` for every graph `G` (including `cycleGraph n`, where `(cycleGraph n).loopless.irrefl x` gives `¬ Adj x x`).
  - `Papers.arxiv_1610_03418.exists_isUniformSRWAvoidanceCoupling_measure_ne_zero_cycleGraph_iff` proves that `(x, y)` has positive stationary probability in some uniform avoidance coupling on `cycleGraph n` (`4 ≤ n`) if and only if `x ≠ y ∧ ¬ (cycleGraph n).Adj x y`.

### 4. Forbidden-State Flow Orientation and Outer-Loop Bound (Theorem 7.7 Proof, `uac2.tex:651, 655`)

- **Compiled statements**:
  - `uac2.tex:651`: Step 3 of the polynomial-time algorithm directs capacity-`|N(y)|` arcs between vertices of `N(x)` and `N(y)` for pairs "currently in $\mathcal{F}'$".
  - `uac2.tex:655`: With `N = C(n, 2) - m`, the bound `∑_{i=0}^N (N - i) = (1/2) N (N + 1)` is written `= O(n^2)`, and the max-flow bound `O(ml)` (with `l = lcm(|N(x)|, |N(y)|)`) is written `≃ O(m^2)`.
- **Discrepancies**:
  - By `uac2.tex:623`, an allowed step coupling may route mass only across pairs `(u, v) ∉ \mathcal{F}'` (not `(u, v) ∈ \mathcal{F}'`). Using pairs in `F₀` reverses admissibility.
  - When `m = O(n)` (for instance on `C_n`, where `m = n` and `N = n(n - 3)/2`), `(1/2) N (N + 1)` has asymptotic order `Θ(n^4)`, not `O(n^2)`; likewise `l = lcm(|N(x)|, |N(y)|)` can reach `Θ(m^2)` on graphs with coprime degrees of order `m` (so `ml` can reach `Θ(m^3)`, though `ml` remains polynomial in `n` and `m`).
- **Counterexample & Verification (`Papers/arxiv-1610.03418/ForbiddenStates.lean`)**:
  - `Papers.arxiv_1610_03418.cycleGraph8_zero_four_erratum_counterexample`: on `SimpleGraph.cycleGraph 8`, `(0, 4)` is not forbidden (`¬ IsForbiddenState`), the network with arcs `(u, v) ∉ F₀` achieves maximum flow `2 = lcm (degree 0) (degree 4)`, whereas placing arcs on `(u, v) ∈ F₀` forces every flow to have value `0`.
  - `Papers.arxiv_1610_03418.hasAllowedStepCoupling_iff_exists_maxFlow_val_eq_lcm` formalizes the corrected step-3 network test (`∉ F'`), `Papers.arxiv_1610_03418.sum_range_sub_eq_mul_div_two` proves the exact summation identity `N * (N + 1) / 2`, and `Papers.arxiv_1610_03418.exists_shortestAugmentation_chain_le_lcm` bounds the augmentation steps by `l`.
