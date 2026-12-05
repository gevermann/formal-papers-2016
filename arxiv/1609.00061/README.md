# Pixel Arrays: A Fast and Elementary Method for Solving Nonlinear Systems (`arXiv:1609.00061v2`)

Lean 4 formalization of the mathematical theory, algorithms, and worked examples of David I.
Spivak, Magdalen R. C. Dobson, Sapna Kumari, and Lawrence Wu, *"Pixel Arrays: A fast and elementary
method for solving nonlinear systems"*, `arXiv:1609.00061v2` (2017-05-14 source version in
`PixelArrays--SpivakDobsonKumariWu.tex`).

## Source & Attribution

- **Title**: *Pixel Arrays: A fast and elementary method for solving nonlinear systems*
- **Author(s)**: David I. Spivak, Magdalen R. C. Dobson, Sapna Kumari, Lawrence Wu
- **Copyright**: Copyright © 2017 David I. Spivak, Magdalen R. C. Dobson, Sapna Kumari, Lawrence Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1609.00061 (`arXiv:1609.00061v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Every definition, construction, algorithm, proposition, theorem, corollary, and worked
mathematical example in Sections 1–3 of `arXiv:1609.00061` is formalized **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all declarations scoped
inside `namespace Papers.arxiv_1609_00061`.

Five mathematical statement and proof discrepancies in the source preprint are repaired in the
main theorems and accompanied by compiling counterexamples on genuine carriers in
[Formalization Notes](#formalization-notes),
[`Counterexamples.lean`](Papers/arxiv_1609_00061/Counterexamples.lean), and
[`SevenPackOptima.lean`](Papers/arxiv_1609_00061/SevenPackOptima.lean):

1. Strict pixel-radius tolerance on half-open pixels vs. continuity / closed-ball tolerance in
   Proposition 9.4 (`prop:contplot`) and Corollary 9.7 (`cor:guarantees`).
2. Sharp Condition 2 threshold (`2 * ε` vs. `ε`) in Theorem 11.1 (`thm:extended`).
3. Omitted outer-link injectivity (`Function.Injective Φ.mapOuter`) and inner-box nonemptiness
   (`IsNonemptyBox`) hypotheses in Condition 3 of Theorem 11.1 (`thm:extended`).
4. Exact strictness condition (`2 < r^{L'} ∨ 2 < r^{L''}`) in the proof of Proposition 12.3
   (`prop:speedup`).
5. Non-optimality of `T = {{A, B, C}, {{{E, F}, G}, D}}` and exact serial/parallel global minima
   (`3r^4 + 2r^3` and `2r^4 + 2r^3`) in the Section 3.5.1 seven-pack cluster-tree example.

Empirical Julia visualizations (Section 2.3 `FinalButterflyEdited.png` and
`StripedFigureEdited.png`), the Section 3.5.2 random-diagram timing plot, Section 4
`NLsolve`/Mathematica benchmark timings, and Appendix A Julia sample code are numerical and
software artifacts rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Packs.lean`](Papers/arxiv_1609_00061/Packs.lean) | Section 3.1 (`def:pack`, `def:wd`, `def:entries`, `eqn:Entr_map`, `eqn:BBox_map`, `eqn:injectivity`, `rem:pointed_hypergraph`) | `Pack`, `Pack.Entr`, `Pack.BBox`, `Pack.Arr`, `Pack.BoolArr`, `WiringDiagram`, `WiringDiagram.linkPack`, `entrInner`/`entrOuter`, `bboxInner`/`bboxOuter`, `entrProd_injective`, `bboxProd_injective`, `WiringDiagram.toMultiHypergraph`, `portMultiplicity` |
| [`Plotting.lean`](Papers/arxiv_1609_00061/Plotting.lean) | Section 3.2 (`eqn:Pixel_def`, `eqn:continuity`, `def:functionally_defined`, `def:plot_error`, `prop:contplot`, `def:sample_in_center`, `def:accurate_plot`, `cor:guarantees`) | `Pack.pixel`, `Pack.pixelCenter`, `Pack.entryOfBBox`, `Pack.pixelRadius`, `Pack.IsValidTolerance`, `Pack.IsValidClosedTolerance`, `FuncRel`, `ExistRel`, `ErrorAbove`/`ErrorAchieves`/`ErrorBounded`, `pixel_errorAbove_of_center`, `pixel_errorBounded_of_center`, `sampleInCenter`, `IsAccuratePlot`, `sampleInCenter_isAccuratePlot`, `*_continuous` |
| [`ArrayMul.lean`](Papers/arxiv_1609_00061/ArrayMul.lean) | Section 3.3 (`thm:associative`, `alg:AMF`, `eqn:GAM`, linearity & matrix ops) | `arrayMul`, `boolArrayMul`, `arrayMul_mono`, `arrayMul_linear_at`, `graft`, `arrayMul_graft`, `arrayMulAlg`, `arrayMulAlg_eq_arrayMul`, `matMulDiagram`, `arrayMul_matMulDiagram`, `traceDiagram`, `arrayMul_traceDiagram`, `kroneckerDiagram`, `arrayMul_kroneckerDiagram` |
| [`Accuracy.lean`](Papers/arxiv_1609_00061/Accuracy.lean) | Section 3.4 (`\Rel(\Phi)`, `thm:extended`) | `WiringDiagram.relMul`, `mem_relMul_toSet_iff`, `relMul_errorAchieves_zero`, `relMul_errorAbove_two_mul`, `relMul_errorBounded`, `relMul_isAccuratePlot`, `sampleInCenter_boolArrayMul_isAccuratePlot` |
| [`Clustering.lean`](Papers/arxiv_1609_00061/Clustering.lean) | Section 3.5 (`def:wd` uniqueness, `eqn:naive_cost`, `def:efficient_factorization`, `def:properly_internal_external`, `prop:speedup`, `eqn:difference`) | `linkLo_unique`/`linkHi_unique`/`linkRes_unique`, `idDiagram`, `linkCost`, `naiveCost`, `interiorLinks`, `exteriorLinks`, `intermediateLinks`, `intermediatePack`, `interiorDiagram`, `exteriorDiagram`, `arrayMul_factorization`, `IsTrivialCluster`, `IsNontrivialCluster`, `speedup_nat`, `speedup_int`, `naiveCost_factorization_le`, `speedup_pos_iff` |
| [`ClusterTrees.lean`](Papers/arxiv_1609_00061/ClusterTrees.lean) | Section 3.5.1, Footnote 6, 7-pack example | `polyColexLt`/`Le`/`Max`, `polyColexLt_wellFounded`, `footnote6_colex_chain`, `WiringDiagram.IsClusterTree`, `evalClusterTree_eq_arrayMul`, `serialCostPoly`, `parallelCostPoly`, `serialRuntime_eq_eval_serialCostPoly`, `clusterCostPoly`, `parallelClusterCostPoly`, `sevenPackDiagram`, `sevenPackPaperTree` |
| [`Examples.lean`](Papers/arxiv_1609_00061/Examples.lean) | Section 1.1 (`fig: motivating example`), Section 2.1 (`ex:wd`), Section 3.1 (`ex:wiring_diagram`, `ex:threefold`), Section 3.5 (`L750`) | `circlePack`, `circle_joint_accuracy`, `circle_boolArrayMul_eq_matrixMul`, `sec2Diagram`, `sec2Rel1..3`, `threefoldDiagram`, `threefold_card_entr_P3`, `threefold_card_linkEntr`, `threefold_y_inc_all_inner`, `threeMatDiagram`, `threeMat_naiveCost`, `threeMat_clusteredCost`, `threeMat_clusteredCost_lt` |
| [`Counterexamples.lean`](Papers/arxiv_1609_00061/Counterexamples.lean) | Source discrepancy 1–4 witnesses | `prop_contplot_boundary_counterexample`, `thm_extended_cond2_counterexample`, `thm_extended_cond3_noninj_outer_counterexample`, `thm_extended_cond3_empty_inner_counterexample`, `speedup_strict_counterexample` |
| [`SevenPackOptima.lean`](Papers/arxiv_1609_00061/SevenPackOptima.lean) | Section 3.5.1 7-pack global optima & optimality counterexample | `sevenPackBetterTree`, `sevenPackBinaryTree`, `serialCostPoly_sevenPackBetterTree_lt_paperTree`, `parallelCostPoly_sevenPackBetterTree_lt_paperTree`, `sevenPack_clusterCostPoly_ne_paperTree`, `sevenPack_parallelClusterCostPoly_ne_paperTree`, `sevenPack_clusterCostPoly_eq`, `sevenPack_parallelClusterCostPoly_eq` |
| [`../arxiv_1609_00061.lean`](Papers/arxiv_1609_00061/) | Umbrella module | Re-exports all nine modules above |

## Canonical Upstream Carriers

- `PaperLib.Algebra.Semimodule.Boolean.BoolSemifield`: two-element ordered Boolean semiring
  `{0, 1}` with `∨` (`+`) and `∧` (`*`).
- `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`: finite weighted hypergraph carrier
  underlying `WiringDiagram.toMultiHypergraph`.
- `PaperLib.Combinatorics.ObliviousRouting.Decomposition.Finset.RootedPartitionTree`:
  non-binary rooted partition trees underlying `WiringDiagram.IsClusterTree`.
- `Mathlib.Algebra.Polynomial.Basic`, `Mathlib.Data.Finsupp.Lex`, `Mathlib.LinearAlgebra.Matrix.Kronecker`, `Mathlib.Topology.MetricSpace.Pseudo.Pi`:
  colexicographic well-order on `ℕ[X]` (via `Colex (ℕ →₀ ℕ)`), matrix multiplication/trace/Kronecker
  operations, and `l_∞` product metrics on `BBox(P)`.

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
```

## Formalization Notes

Formalization of David I. Spivak, Magdalen R. C. Dobson, Sapna Kumari, and Lawrence Wu,
*"Pixel Arrays: A fast and elementary method for solving nonlinear systems"*, `arXiv:1609.00061v2`
(2017-05-14 source version in
`PixelArrays--SpivakDobsonKumariWu.tex`), surfaced five mathematical
statement and proof discrepancies under the paper's standing assumptions. Each discrepancy is
witnessed by a compiling counterexample on genuine domain objects and paired with a proved repair.

---

### 1. Strict Tolerance on Half-Open Pixel Boundaries (Proposition 9.4 / `prop:contplot`, Corollary 9.7 / `cor:guarantees`, Section 3.2, `L554–565`, `L595–597`)

- **What the source states**: Equation `eqn:continuity` (`L519–522`) defines $\epsilon$ to
  be a valid tolerance for $f \colon B \to \mathbb{R}^k$ on $P$ when strict inequality
  $d(x, y) < \delta(P) \implies d(f(x), f(y)) < \epsilon$ holds. In the proof of Proposition 9.4
  (`prop:contplot`, `L562`), the paper writes *"given $x \in \mathrm{Pixel}(e)$ ... we have
  $d(x, c_e) < \delta(P)$, so $d(f(x), f(c_e)) < \epsilon$"*, and Corollary 9.7 (`cor:guarantees`,
  `L595–597`) deduces that the $\epsilon$-tolerance sample-in-center plot is $\epsilon$-accurate.
- **Discrepancy**: Because pixels (`eqn:Pixel_def`) are half-open intervals
  $\prod_{p \in P} [a_p + \delta_p(e_p - 1), a_p + \delta_p e_p)$, points on a left boundary face
  (where $x_p = a_p + \delta_p(e_p - 1)$ at a port $p$ attaining $\delta(P) = \max_q \delta_q / 2$)
  satisfy $d(x, c_e) = \delta(P)$ rather than strict $d(x, c_e) < \delta(P)$. Without either
  continuity of $f$ or tolerance on the closed ball $d(x, y) \le \delta(P)$, both part 1 of
  Proposition 9.4 (`prop:contplot`) and Corollary 9.7 (`cor:guarantees`) fail.
- **Formal counterexample (`Counterexamples.lean`)**:
  `Papers.arxiv_1609_00061.prop_contplot_boundary_counterexample` constructs `boundaryStepRel` on
  `unitIntervalPack` ($[0, 1)$, resolution $2$, $\delta(P) = 1/4$) with $\epsilon = 1$, $e = 0$,
  and $c_0 = 1/4$, where $f(0) = 0$, $f(x) = 3/4$ on $(0, 1/4)$, and $f(x) = 3/2$ on $[1/4, 1)$.
  Every pair with $d(x, y) < 1/4$ satisfies $d(f(x), f(y)) \le 3/4 < 1$, and $\{c_0\}$-error is
  always above $1$ (since $f(c_0) = 3/2 > 1$), yet $0 \in \mathrm{Pixel}(0)$ satisfies $f(0) = 0$
  so neither `ErrorAbove (pixel 0) (1 - 1)` nor `IsAccuratePlot 1 (sampleInCenter ... 1)` holds.
- **Repairs (`Plotting.lean`)**: Both natural repairs are formalized:
  1. Using closed-radius tolerance `Pack.IsValidClosedTolerance`
     ($d(x, y) \le \delta(P) \implies d(f(x), f(y)) < \epsilon$):
     `FuncRel.pixel_errorAbove_of_center`, `FuncRel.pixel_errorBounded_of_center`, and
     `FuncRel.sampleInCenter_isAccuratePlot`.
  2. Keeping the literal strict `eqn:continuity` predicate `Pack.IsValidTolerance`
     together with `Continuous R.funMap` and `0 < ε` (using radial interior approximations
     $(1 - t_n)c_e + t_n x \to x$): `FuncRel.dist_funMap_pixelCenter_le_of_continuous`,
     `FuncRel.pixel_errorAbove_of_center_continuous`,
     `FuncRel.pixel_errorBounded_of_center_continuous`, and
     `FuncRel.sampleInCenter_isAccuratePlot_continuous`.

---

### 2. Condition 2 Error Threshold (Theorem 11.1 / `thm:extended`, Section 3.4, `L589`, `L717–733`)

- **What the source states**: Definition `def:accurate_plot` (`L589`) defines an
  $\epsilon$-accurate plot via Condition 1 (`ErrorAchieves 0 → A(e) = 1`), Condition 2
  (`ErrorAbove ε → A(e) = 0`), and Condition 3 (`A(e) = 1 → ErrorBounded (2 * ε)`). Theorem 11.1
  (`thm:extended`, `L717–719`) asserts that if every $A_i$ is an $\epsilon$-accurate plot of
  $R_i$, then $A' = \mathsf{Arr}(\Phi)(A_1, \dots, A_n)$ is an $\epsilon$-accurate plot of
  $R' = \mathsf{Rel}(\Phi)(R_1, \dots, R_n)$.
- **Discrepancy**: Even when all relations $R_i$ are continuous `FuncRel.toExistRel`s, all inner
  boxes are nonempty, and `mapOuter` is injective, the composed output $A'(e') = 1$ only guarantees
  that each individual relation $R_i$ achieves error $\le 2\epsilon$ on $\mathrm{Pixel}(e_i)$—not
  error $\le \epsilon$. Moreover, the proof (`L728`) writes $\pi'(x) = e'$ instead of
  $\pi'(x) \in \mathrm{Pixel}(e')$ and assumes an incompatibility across factors already produces
  an individual factor whose error exceeds $\epsilon$ on $\mathrm{Pixel}(e_i)$, which fails when
  individual factors vanish at distinct points inside the same pixel while never simultaneously
  coming within $\epsilon$ at any common point $w \in \mathrm{BBox}(\Lambda)$.
- **Formal counterexample (`Counterexamples.lean`)**:
  `Papers.arxiv_1609_00061.thm_extended_cond2_counterexample` joins two `unitIntervalPack` copies
  at a single link into `Pack.empty` (`cond2CounterDiagram`) with continuous relations
  `cond2F0` ($x \mapsto \min(3/8, \max(0, 8(x - 1/8)))$) and `cond2F1`
  ($x \mapsto \min(3/8, \max(0, 8(1/4 - x)))$) with target $\{0\}$ at $\epsilon = 1/4$. Both inner
  plots `A 0` and `A 1` are `(1/4)`-accurate, `boolArrayMul A e' = 1`, yet for every joint witness
  $w \in [0, 1)$, $\max(\mathrm{cond2F0}(w), \mathrm{cond2F1}(w)) \ge 3/8 > 1/4$, so
  `(Φ.relMul R).ErrorAbove (Pack.empty.pixel e') (1/4)` holds.
- **Repair (`Accuracy.lean`)**: `WiringDiagram.relMul_errorAbove_two_mul` (assuming
  `0 ≤ ε` and `∀ i, (inner i).IsNonemptyBox`) and `WiringDiagram.relMul_isAccuratePlot` (deriving
  the empty-box case automatically from Condition 2) prove the sharp Condition 2 threshold
  `2 * ε`: `(Φ.relMul R).ErrorAbove (outer.pixel e') (2 * ε)` implies `Φ.boolArrayMul A e' = 0`.
  For single-step `sampleInCenter` plots on nonempty inner boxes,
  `WiringDiagram.sampleInCenter_boolArrayMul_isAccuratePlot` proves the full `ε`-accuracy
  guarantee (with `ε` in Condition 2 and `2 * ε` in Condition 3).

---

### 3. Omitted Hypotheses in Condition 3 (Theorem 11.1 / `thm:extended`, Section 3.4, `L717–733`)

- **What the source states**: Theorem 11.1 (`thm:extended`, `L717–719`) assumes only that $\Phi$
  is a wiring diagram under Definition `def:wd` (`L383–392`, where `lo ≤ hi` and
  $\varphi_{\mathrm{outer}} \colon P' \to \Lambda$ is an arbitrary function) and claims Condition 3:
  $A'(e') = 1 \implies \text{\emph{ErrorBounded}}(\mathrm{Pixel}(e'), 2\epsilon)$.
- **Discrepancy**: Condition 3 fails if either of two tacit structural assumptions is violated:
  1. *Injectivity of `Φ.mapOuter`*: If two distinct outer ports $p_1 \neq p_2$ map to the same
     link, every point in the image of $\mathsf{BBox}(\Lambda) \to \mathsf{BBox}(P')$ satisfies $b'_{p_1} = b'_{p_2}$.
     Off-diagonal points inside $\mathrm{Pixel}(e')$ then have no lift to $\mathsf{BBox}(\Lambda)$, breaking
     `ErrorBounded`.
  2. *Nonemptiness of inner bounding boxes*: Definition `def:pack` (`L368`) permits bounds
     $a(p) \le b(p)$ rather than strict $a(p) < b(p)$. If some inner pack has $a(p) = b(p)$, its
     pixels are empty so Condition 3 holds vacuously for `A i e = 1`, whereas $\mathsf{BBox}(\Lambda) = \emptyset$
     and the composed witness region $E'$ is empty even over a nonempty outer pixel $\mathrm{Pixel}(e')$.
- **Formal counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_1609_00061.thm_extended_cond3_noninj_outer_counterexample` (`cond3NonInjOuterDiagram`
    duplicating one `unitIntervalPack` link onto both outer ports of `unitSquarePack`).
  - `Papers.arxiv_1609_00061.thm_extended_cond3_empty_inner_counterexample` (`cond3EmptyInnerDiagram`
    pairing `unitIntervalPack` and `emptyBoxPack` with nonempty outer pack `unitIntervalPack`).
- **Repair (`Accuracy.lean`)**: `WiringDiagram.relMul_errorBounded` explicitly assumes both
  `hbox : ∀ i, (inner i).IsNonemptyBox` and `hinj : Function.Injective Φ.mapOuter`, while
  `WiringDiagram.relMul_isAccuratePlot` assumes `hinj : Function.Injective Φ.mapOuter` (with the
  empty-box case resolved directly via Condition 2).

---

### 4. Strictness Remark in Clustering Speedup (Proposition 12.3 / `prop:speedup`, Section 3.5, `L790`)

- **What the source states**: In the proof of Proposition 12.3 (`prop:speedup`, `L790`), after
  observing $r^{L'}, r^{L''} \ge 2$ and $r^Q \ge 1$, the paper writes: *"thus the inequality holds,
  and it will be strict if any of these three quantities are not at their lower bound."*
- **Discrepancy**: Increasing $r^Q > 1$ does not force strict positivity when $r^{L'} = 2$ and
  $r^{L''} = 2$, because $r^{L' + L''} - (r^{L'} + r^{L''}) = 2 \cdot 2 - (2 + 2) = 0$ and
  multiplying by $r^Q$ still yields $0$.
- **Formal counterexample (`Counterexamples.lean`)**:
  `Papers.arxiv_1609_00061.speedup_strict_counterexample` constructs `speedupCounterDiagram` with
  cluster $C = \{0\}$, single link of resolution $2$ in each of $L'$, $Q$, and $L''$; $C$ is
  nontrivial and $r^Q = 2 > 1$, yet the cost difference equals $0$.
- **Repair (`Clustering.lean`)**: `WiringDiagram.speedup_pos_iff` proves that strict speedup holds if
  and only if `2 < Φ.linkCost (Φ.properlyInternalLinks C) ∨ 2 < Φ.linkCost (Φ.properlyExternalLinks C)`.

---

### 5. Seven-Pack Cluster Tree Optimality Claim (Section 3.5.1, `L808–887`, especially `L886`)

- **What the source states**: For the seven-pack wiring diagram $\Phi$ (`A..G` with $10$ links at
  constant resolution $r$), the example exhibits $T = \{\{A, B, C\}, \{\{\{E, F\}, G\}, D\}\}$
  (`sevenPackPaperTree`), computes $\mathrm{Cost}^1_T = 2r^5 + 2r^4 + r^3$ and $\mathrm{Cost}^\infty_T = 2r^5$, and states
  (`L886`): *"It is not hard to show that this is the minimal cost; i.e. that the cluster polynomial
  for $\Phi$ is $\mathrm{Cost}^1_\Phi = \mathrm{Cost}^1_T$. Similarly, $\mathrm{Cost}^\infty_\Phi = \mathrm{Cost}^\infty_T = 2r^5$."*
- **Discrepancy**: Clustering $C$ with $D$ before combining with $\{A, B\}$ internalizes the parallel
  pair of links between $C$ and $D$ without exceeding degree $4$ at any node. Specifically,
  $T^* = \{A, B, \{\{C, D\}, \{\{E, F\}, G\}\}\}$ (`sevenPackBetterTree`) has serial cost
  polynomial $3r^4 + 2r^3$ and parallel cost polynomial $2r^4 + 2r^3$, both strictly smaller in the
  colexicographic order of Footnote 6 than $\mathrm{Cost}^1_T = 2r^5 + 2r^4 + r^3$ and $\mathrm{Cost}^\infty_T = 2r^5$.
- **Formal counterexamples and exact optima (`SevenPackOptima.lean`)**:
  - `Papers.arxiv_1609_00061.serialCostPoly_sevenPackBetterTree_lt_paperTree` and
    `Papers.arxiv_1609_00061.parallelCostPoly_sevenPackBetterTree_lt_paperTree` prove
    `sevenPackBetterTree` strictly improves on `sevenPackPaperTree` in both serial and parallel cost.
  - `Papers.arxiv_1609_00061.sevenPack_clusterCostPoly_ne_paperTree` and
    `Papers.arxiv_1609_00061.sevenPack_parallelClusterCostPoly_ne_paperTree` refute both
    minimality claims for `sevenPackPaperTree`.
  - `Papers.arxiv_1609_00061.sevenPack_clusterCostPoly_eq` and
    `Papers.arxiv_1609_00061.sevenPack_parallelClusterCostPoly_eq` prove by exhaustive search and
    dynamic-programming verification over all valid cluster trees $T \in \mathrm{Clust}(\Phi)$ that the exact
    global minima are $\mathrm{Cost}^1_\Phi = 3r^4 + 2r^3$ and $\mathrm{Cost}^\infty_\Phi = 2r^4 + 2r^3$ (the parallel
    minimum is also achieved by the binary tree `sevenPackBinaryTree = {{A, B}, {{C, D}, {{E, F}, G}}}`
    with serial cost $3r^4 + 3r^3$).
