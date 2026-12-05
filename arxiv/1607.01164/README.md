# Domains via Approximation Operators (`arXiv:1607.01164`)

Lean 4 formalization of Zhiwei Zou, Qingguo Li, and Weng Kin Ho, *Domains via approximation
operators* (`arXiv:1607.01164`, published in *Logical Methods in Computer Science*, Vol. 14,
Issue 2, April 27, 2018, DOI: `10.23638/LMCS-14(2:6)2018`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All references below are to the compiled LMCS journal source
`operators-lmcs.tex` (`arXiv:1607.01164`, published in *Logical
Methods in Computer Science*, Vol. 14, Issue 2, April 27, 2018, DOI: `10.23638/LMCS-14(2:6)2018`).

### 1. Upper-Set Hypothesis in Proposition 3.2(4)

- **Source location**: `arXiv:1607.01164` (LMCS version `operators-lmcs.tex`), Section 3.1,
  Proposition 3.2(4) (line 227).
- **Statement in source**: For any subset $A \subseteq P$ and auxiliary relation
  $\prec \in \mathrm{Aux}(P)$, Proposition 3.2(4) states that $x \in A^{\downarrow \prec}$ if and
  only if there exists $y \in A$ such that $y \prec x$.
- **Note**: By Definition 3.1 (line 211),
  $A^{\downarrow \prec} = \{x \in P \mid x \in A \land s_\prec(x) \cap A \neq \emptyset\}$. When
  $A$ is not an upper set, there can exist $y \in A$ with $y \prec x$ while $x \notin A$, so the
  reverse implication fails for general subsets $A$.
- **Counterexample**: On the two-element chain $P = \mathrm{Bool}$ ($\mathrm{false} < \mathrm{true}$)
  with the auxiliary relation $\prec = {\le}$ and the non-upper subset $A = \{\mathrm{false}\}$,
  there exists $y = \mathrm{false} \in A$ with $y \le \mathrm{true}$, yet
  $\mathrm{true} \notin A^{\downarrow \le} = A$. Verified in Lean by
  `Papers.arxiv_1607_01164.errata_prop_basic_uap_lap_item4_counterexample`
  (`Papers/arxiv_1607_01164/AuxApprox.lean`).
- **Formalization**: The exact equivalence $x \in A^{\downarrow \prec} \iff \exists y \in A,\ y \prec x$
  holds whenever $A$ is an upper set (`Order.mem_lowerApprox_iff_of_isUpperSet`), and for arbitrary
  $A \subseteq P$ the exact characterization is
  $x \in A^{\downarrow \prec} \iff x \in A \land \exists y \in A,\ y \prec x$
  (`Order.mem_lowerApprox_iff`). Both forms are included in
  `Papers.arxiv_1607_01164.basic_approx_properties`.

### 2. Order-Compatibility Hypothesis in Lemma 4.2, Theorem 4.4(1), and Corollary 4.6

- **Source locations**: `arXiv:1607.01164` (LMCS version `operators-lmcs.tex`), Section 4,
  Lemma 4.2 (lines 701–717), Theorem 4.4(1) (lines 735–741), and Corollary 4.6 (lines 755–758).
- **Statements in source**:
  - Lemma 4.2 and Theorem 4.4(1) assert that for any poset $P$ and pre-approximating auxiliary
    relation $\prec \in \mathrm{PApp}(P)$, if $P_{\mu^\prec}$ is a $c$-space, then
    $\prec \in \mathrm{App}(P)$.
  - Corollary 4.6 asserts that for any $\prec \in \mathrm{PApp}(P)$ satisfying (INT),
    $\prec \in \mathrm{App}(P)$ if and only if $\mu^\prec(P)$ is completely distributive.
- **Note**: The proof of Lemma 4.2 (line 716) invokes Proposition 3.19 to assert that $\le$ is the
  specialization order of $P_{\mu^\prec}$. However, Proposition 3.19 was proved only under the
  stronger hypothesis $\prec \in \mathrm{App}(P)$, and fails in general for merely
  pre-approximating relations $\prec \in \mathrm{PApp}(P)$ (for which $P_{\mu^\prec}$ need not be
  order-compatible, nor even $T_0$; in fact, $T_0$ alone is strictly weaker than
  order-compatibility and does not suffice to force $\prec \in \mathrm{App}(P)$). Similarly,
  Hoffmann's theorem cited immediately before Corollary 4.6 (line 753) characterizes $c$-spaces via
  complete distributivity of the open-set lattice, which does not imply order-compatibility when
  $\prec \in \mathrm{PApp}(P) \setminus \mathrm{App}(P)$.
- **Counterexample**: Take the two-element chain $P = \mathrm{Bool}$ ($\mathrm{false} < \mathrm{true}$)
  with the auxiliary relation $x \prec y \iff x = \mathrm{false}$
  (`Papers.arxiv_1607_01164.boolBotRel`). Then:
  1. $\prec \in \mathrm{PApp}(\mathrm{Bool})$, since $s_\prec(x) = \{\mathrm{false}\}$ is nonempty
     and directed for every $x \in \mathrm{Bool}$;
  2. $\prec$ satisfies (INT) (since $\mathrm{false} \prec \mathrm{false} \prec y$ whenever
     $x \prec y$);
  3. the $\mu^\prec$-topology is the indiscrete topology $\{\emptyset, \mathrm{Bool}\}$, which is
     a $c$-space and whose open-set lattice is the two-element chain (hence completely
     distributive);
  4. $\prec \notin \mathrm{App}(\mathrm{Bool})$, since
     $\bigvee s_\prec(\mathrm{true}) = \mathrm{false} \neq \mathrm{true}$.
  Verified in Lean by `Papers.arxiv_1607_01164.errata_lemma1_cspace_counterexample`
  (`Papers/arxiv_1607_01164/CSpace.lean`).
- **Formalization**: Adding the order-compatibility hypothesis (that the specialization order of
  $\mu^\prec(P)$ coincides with the underlying order $\le$ on $P$, as invoked in line 716)
  restores both results:
  - `Papers.arxiv_1607_01164.isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible` proves that if
    $\prec \in \mathrm{PApp}(P)$, $P_{\mu^\prec}$ is a $c$-space, and $\mu^\prec(P)$ is
    order-compatible, then $\prec \in \mathrm{App}(P)$;
  - `Papers.arxiv_1607_01164.isApproxRel_iff_orderCompatible_and_completelyDistrib_of_interpolating`
    proves that for any interpolating $\prec \in \mathrm{PApp}(P)$, $\prec \in \mathrm{App}(P)$
    if and only if $\mu^\prec(P)$ is order-compatible and its open-set lattice is completely
    distributive.
  Note that Theorem 4.4(2) (`Papers.arxiv_1607_01164.cspace_of_interpolating`) and Corollary 4.7
  (`Papers.arxiv_1607_01164.isContinuousPreorder_iff_isCSpace_scott`) hold unconditionally as
  stated in the paper.

## Source & Attribution

- **Title**: Domains via approximation operators
- **Author(s)**: Zhiwei Zou, Qingguo Li, Weng Kin Ho
- **Copyright**: `© Z. Zou, Q. Li, and W. K. Ho` — Copyright © 2016–2018 Zhiwei Zou, Qingguo Li,
  and Weng Kin Ho (retained by the original authors under the CC BY 4.0 license)
- **Source**: <https://arxiv.org/abs/1607.01164> (`arXiv:1607.01164`, staged LMCS version
  `operators-lmcs.tex`; *Logical Methods in Computer Science*, Vol. 14, Issue 2, April 27, 2018;
  DOI: <https://doi.org/10.23638/LMCS-14(2:6)2018>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties, as set forth in
  Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  (`Papers/arxiv_1607_01164/**/*.lean` and `README.md`) is an AI-generated adaptation translating
  and formalizing the mathematical definitions, theorems, proofs, and counterexamples from the
  source paper into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

This formalization covers **every** formalizable definition, lemma, proposition, theorem,
corollary, and counterexample in the compiled source `operators-lmcs.tex` (Sections 2–5), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms or unproved hypotheses. Section 6 lists two open research questions rather than
theorems.

Two statement discrepancies in the compiled source (concerning the upper-set hypothesis in
Proposition 3.2(4) and the order-compatibility hypothesis for merely pre-approximating relations
in Lemma 4.2, Theorem 4.4(1), and Corollary 4.6) are documented in `## Formalization Notes`
together with compiling counterexamples on the two-element chain `Bool` and sharp amended theorems.

## Module Structure & Section Correspondence

Reusable general domain-theoretic and topological infrastructure is housed in:
- `PaperLib.Order.Domain.AuxiliaryRelation`: auxiliary relations (`Order.IsAuxiliaryRel`,
  `Order.AuxRel`), pre-approximating and approximating relations (`Order.IsPreApproxRel`,
  `Order.IsApproxRel`), interpolation (`Order.IsInterpolatingRel`), lower and upper approximation
  operators (`Order.lowerApprox`, `Order.upperApprox`), adjoint and partition laws, and
  characterization of interpolation via idempotence.
- `PaperLib.Order.Domain.LowerApprox`: the lower approximation topology `Topology.lowerApprox`
  ($\mu^\prec$), refinement of the Scott topology and order compatibility for approximating
  relations, coincidence of $\mu^\ll$ with the Scott topology on continuous posets, and the
  interior/approximation/closure inclusion chain.
- `PaperLib.Topology.DomainTopology.CSpace`: Hoffmann's $c$-spaces (`TopologicalSpace.IsCSpace`)
  and the equivalence between being a $c$-space and complete distributivity of `Opens X`
  (`TopologicalSpace.isCSpace_iff_nonempty_completelyDistribLatticeOpens`).

Paper-specific formalization modules live under `namespace Papers.arxiv_1607_01164`:

| Source Section (`operators-lmcs.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) & Section 3.1 (Auxiliary relation approximation operators) | `Papers/arxiv_1607_01164/AuxApprox.lean` | `basis_lemma`, `wayBelow_smallest_approx`, `wayBelow_interpolates`, `scott_wayAbove_properties`, `basic_approx_properties`, `fundamental_approx_condition`, `nonempty_lowerSection_tfae`, `approx_preserves_iInter_iUnion`, `adjoint_characterization_completeLattice`, `approx_adjoints`, `approx_partition_property`, `interpolation_tfae`, `approx_order_in_aux`, `approx_aux_lattice_laws` |
| Section 3.2 (Approximating relations, $\mu^\prec$-topology, continuity) | `Papers/arxiv_1607_01164/ApproxTopology.lean` | `scott_open_of_wayBelow_fixed`, `lowerApprox_topology_exists`, `inacc_auxLowerSection_characterization`, `lowerApprox_finer_than_scott`, `lowerApprox_order_compatible`, `lowerApprox_wayBelow_eq_scott_of_continuous`, `interior_compl_eq_compl_closure`, `chain_of_containments`, `lowerApprox_wayBelow_eq_interior_scott_of_continuous`, `isContinuousPreorder_of_lowerApprox_wayBelow_eq_interior_scott`, `eq_scott_and_wayBelow_of_lowerApprox_eq_interior_scott`, `continuous_poset_tfae`, `mem_closure_scott_iff_wayBelow_subset` |
| Section 4 (Further properties of the $\mu^\prec$-topology) | `Papers/arxiv_1607_01164/CSpace.lean` | `errata_lemma1_cspace_counterexample`, `isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible`, `isTopologicalBasis_auxUpperSection_of_interpolating`, `cspace_of_interpolating`, `isApproxRel_iff_orderCompatible_and_completelyDistrib_of_interpolating`, `isContinuousPreorder_iff_isCSpace_scott` |
| Section 5 (Scott closure in a continuous poset) | `Papers/arxiv_1607_01164/ScottClosure.lean` | `dirSupStep`, `TwoStepPoset`, `TwoStepPoset.twoStepPoset_counterexample`, `dirSupStep_properties`, `HasOneStepClosure`, `hasOneStepClosure_iff_isClosed_dirSupStep`, `hasOneStepClosure_of_isContinuousPreorder`, `instHasOneStepClosureOfIsContinuousPreorder`, `IsMeetContinuous`, `isMeetContinuous_of_hasOneStepClosure`, `instIsMeetContinuousOfHasOneStepClosure`, `interior_scott_Ici_eq_wayBelowIoi_of_hasOneStepClosure`, `setNat_domain_witness` |
