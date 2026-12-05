# Joint User Association and Downlink Beamforming for Green Cloud-RANs with Limited Fronthaul

Formalization in Lean 4 of the mathematical models, mixed-integer second-order cone programming
(MI-SOCP) transformation, continuous relaxation, and low-complexity inflation algorithm from:

> Zhi Yu, Ke Wang, Hong Ji, Xi Li, and Heli Zhang,
> *Joint User Association and Downlink Beamforming for Green Cloud-RANs with Limited Fronthaul*,
> `arXiv:1606.07241v1` (`cs.IT` / `math.IT`, 2016), https://arxiv.org/abs/1606.07241.

## Scope

All mathematical definitions, intermediate equivalences, lemmas, theorems, and algorithmic
properties in Sections II–IV and Appendices A–B of `arXiv:1606.07241v1` are formalized in
`namespace Papers.arxiv_1606_07241` and proved under standard Lean axioms. Section V of the source
preprint reports numerical Monte Carlo benchmark plots comparing Algorithm 1 against an LTE-A
baseline and contains no additional mathematical theorems. Three local statement/boundary points
in `arXiv:1606.07241v1` are documented with explicit Lean counterexamples and sharp repairs under
`## Formalization Notes` below.

## Formalization Notes

1. **Lemma 1 / Appendix A (`CRAN.tex:269` and `CRAN.tex:476`, `arXiv:1606.07241v1`): Literal
   feasible-set inclusion $\mathrm{FeasiblePri} \subseteq \mathrm{FeasibleRef}$ requires per-user
   phase alignment.**
   - *Source statement*: Lemma 1 states that $\Phi^{(pri)}$ is feasible in $\mathscr{P}^{(ref)}$,
     and Appendix A states that the feasible region of $\mathscr{P}^{(pri)}$ is a subset of that
     of $\mathscr{P}^{(ref)}$.
   - *Mathematical detail*: While the QoS constraint in $\mathscr{P}^{(pri)}$ (Eq. (12b)) depends
     only on $\lvert \sum_{l=1}^L \mathbf{h}_{l,k}^H \mathbf{w}_{l,k} \rvert^2$ and is invariant
     under per-user unit-modulus phase rotations, the SOC reformulation in $\mathscr{P}^{(ref)}$
     (Eqs. (13a)–(13b) and (14b)) enforces
     $\mathrm{Re}(\sum_{l=1}^L \mathbf{h}_{l,k}^H \mathbf{w}_{l,k}) \ge \dots$ and
     $\mathrm{Im}(\sum_{l=1}^L \mathbf{h}_{l,k}^H \mathbf{w}_{l,k}) = 0$. Negating or rotating a
     primal optimal beamformer preserves $\mathscr{P}^{(pri)}$ optimality while violating Eq. (13a).
   - *Counterexample and sharp repair*:
     `Papers.arxiv_1606_07241.lemma1_literal_inclusion_counterexample` constructs a
     non-degenerate $2$-RRH, $2$-MU C-RAN instance satisfying all standing assumptions (including
     `ValidParams`, $C_l > 0$, and all-active primal feasibility) together with an optimal
     $\Phi^{(pri)} \in \mathrm{IsOptimalPri}$ such that $\Phi^{(pri)} \notin \mathrm{FeasibleRef}$.
     `Papers.arxiv_1606_07241.phaseAlignConfig_mem_feasibleRef` and
     `Papers.arxiv_1606_07241.lemma1_feasibility` establish the exact repair: applying the
     unit-modulus per-user phase alignment `phaseAlignConfig` maps every primal-feasible
     configuration into `FeasibleRef` with identical objective value, yielding
     $\Phi^{(ref)} \in \mathrm{FeasiblePri}$ literally and $\Phi^{(pri)} \in \mathrm{FeasibleRef}$
     up to per-user phase alignment, preserving `Papers.arxiv_1606_07241.theorem1_approximation_gap`.

2. **Equation (17) (`CRAN.tex:340-345`, `arXiv:1606.07241v1`): Vanishing interference
   denominator in the priority level $\alpha_{l,k}$.**
   - *Source statement*: Eq. (17) defines
     $\alpha_{l,k} = \frac{|\mathbf{h}_{l,k}^H \mathbf{w}_{l,k}^{(con)}|^2}{\sum_{i \neq k} |\mathbf{h}_{l,i}^H \mathbf{w}_{l,k}^{(con)}|^2} \cdot \frac{C_l}{\sum_{j=1}^L C_j}$
     and notes that $\alpha_{l,k}$ can always be calculated when $\mathscr{P}^{(con)}$ is feasible.
   - *Mathematical detail*: The interference denominator
     $\sum_{i \neq k} \lvert \mathbf{h}_{l,i}^H \mathbf{w}_{l,k}^{(con)} \rvert^2$ can vanish
     even when $K \ge 2$ and all channels $\mathbf{h}_{l,i}$ are nonzero—for example, when
     optimal continuous-relaxation beamformers $\mathbf{w}_{l,k}^{(con)}$ are orthogonal to
     other users' channels or zero on off-diagonal pairs.
   - *Counterexample and sharp repair*:
     `Papers.arxiv_1606_07241.priorityLevel_zero_interference_counterexample` exhibits a
     non-degenerate $2$-RRH, $2$-MU C-RAN system with all nonzero channels satisfying `ValidParams`,
     $C_l > 0$, and all-active primal feasibility, together with an optimal continuous-relaxation
     solution $\Phi^{(con)} \in \mathrm{IsOptimalCon}$ for which
     `priorityLevelInterf sys phiCon.w l k = 0` for all $l, k$.
     `Papers.arxiv_1606_07241.priorityLevel_nonneg` and
     `Papers.arxiv_1606_07241.priorityLevel_pos` prove the sharp well-definedness bounds under
     explicit positivity of the interference denominator and total fronthaul capacity.

3. **Section IV (`CRAN.tex:356`, `CRAN.tex:369-386`, and `CRAN.tex:408`, `arXiv:1606.07241v1`):
   Worst-case SOCP iteration count of Algorithm 1 under reverted feasible trials.**
   - *Source statement*: Section IV (`CRAN.tex:408`) states that Algorithm 1 solves
     $(\sum_{l \in \mathcal{L}} C_l + 1)$ SOCP problems because an RRH cannot serve further MUs
     once its fronthaul reaches $C_l$.
   - *Mathematical detail and prose-vs-pseudocode discrepancy*: Section IV contains an internal
     discrepancy between its descriptive prose and Algorithm 1's pseudocode. The prose at
     `CRAN.tex:356` states that if $\mathscr{P}^{(n)}$ is feasible and
     $\hat{F}^{(n)} > \hat{F}^{(n-1)}$, "we will stop and go back to the previous iteration,
     i.e., we set $\hat{F}^{(n)} = \hat{F}^{(n-1)}$, $b_{l^*,k^*}^{(n)} = 0$ and
     $a_{l^*}^{(n)} = \max\{b_{l^*,k}, \forall k \in \mathcal{K}\}$. Otherwise, we proceed to
     the next iteration." Under an early-stopping reading that terminates the loop on the first
     reversion, every prior iteration keeps $b_{l^*,k^*}^{(n)} = 1$ (consuming one unit of RRH
     $l^*$'s fronthaul capacity $C_{l^*}$), so the loop halts in at most
     $\sum_{l=1}^L \min(C_l, K) \le \sum_{l=1}^L C_l$ subproblems ($\le \sum_{l=1}^L C_l + 1$
     total SOCPs including $\mathscr{P}^{(con)}$). By contrast, Algorithm 1's pseudocode
     (`CRAN.tex:369-386`, formalized verbatim in `InflationAlgorithm.lean`) has no `break` and
     loops until $\mathcal{U}^{(n-1)} = \emptyset$. On an infeasible subproblem
     (`CRAN.tex:377-378`, `InflationAlgorithm.lean:137-138`), Algorithm 1 sets
     $\hat{F}^{(n)} = \hat{F}^{(0)}$ while keeping $b_{l^*,k^*}^{(n)} = 1$ and $a_{l^*}^{(n)} = 1$,
     which consumes one unit of fronthaul capacity on RRH $l^*$. Only on a *feasible* subproblem
     with $\hat{F}^{(n)} > \hat{F}^{(n-1)}$ (`CRAN.tex:380-383`, `InflationAlgorithm.lean:140-143`)
     does Algorithm 1 revert $b_{l^*,k^*}^{(n)} = 0$ and $a_{l^*}^{(n)} = \max_k b_{l^*,k}$,
     leaving fronthaul capacity on RRH $l^*$ unconsumed while still having solved an SOCP and
     removed $(l^*, k^*)$ from $\mathcal{U}$; hence continued iterations after reverted feasible
     trials can execute up to $L \cdot K$ loop steps.
   - *Counterexample and sharp repair*:
     `Papers.arxiv_1606_07241.algorithm1_socp_count_counterexample` constructs a $2$-RRH, $4$-MU
     C-RAN system satisfying `ValidParams`, $C_l > 0$, all-active primal feasibility,
     $\Phi^{(con)} \in \mathrm{IsOptimalCon}$, and strictly positive priority interference
     denominators everywhere, with $\sum_{l=1}^2 C_l + 1 = 7$ ($C_0 = 4$, $C_1 = 2$), on which
     Algorithm 1 pseudocode executes $8$ loop iterations ($9$ total SOCPs including
     $\mathscr{P}^{(con)}$): the first $4$ iterations activate RRH $0$'s links (with steps $1$–$3$
     infeasible, keeping $b_{0,k} = 1$, and step $4$ feasible, saturating $C_0 = 4$), and the
     remaining $4$ iterations test RRH $1$'s links, each yielding a feasible subproblem with
     strictly larger objective that reverts $b_{1,k} = 0$ without consuming $C_1 = 2$.
     `Papers.arxiv_1606_07241.runInflationAlgorithm_init_steps_le` proves the sharp unconditional
     polynomial bound `steps ≤ L * K` (at most $L \cdot K + 1$ SOCPs including
     $\mathscr{P}^{(con)}$), and `Papers.arxiv_1606_07241.nonreverting_rrh_selections_le_min`
     proves that the number of non-reverting active selections is bounded by
     $\sum_{l=1}^L \min(C_l, K) \le \sum_{l=1}^L C_l$.

## Module Map

- `Papers/arxiv_1606_07241/Defs.lean`: Downlink Cloud-RAN system parameters (`CRANSystem`),
  standing physical positivity hypotheses (`CRANSystem.ValidParams`), network decision state
  (`NetworkConfig`), SINR and power consumption formulas (Eqs. (1)–(9)), primal MINLP
  $\mathscr{P}^{(pri)}$ (Eqs. (12a)–(12g)), second-order cone QoS constraints (Eqs. (13a)–(13b)),
  reformulated MI-SOCP $\mathscr{P}^{(ref)}$ (Eqs. (14a)–(14f)), and continuous relaxation
  $\mathscr{P}^{(con)}$ (Eqs. (16a)–(16c)).
- `Papers/arxiv_1606_07241/PowerAndSOC.lean`: Equivalence of the zero-indicator and
  active-indicator association constraints (`userAssocLogical1_iff_userAssocLogical2`, Eqs. (5)
  and (6)), transmitting and total RRH power simplifications (`rrhPowerTra_eq_simplified`,
  `rrhPower_eq_simplified`, `sum_rrhPower_eq_slp_add_objective`, Eqs. (7)–(9)), forward
  SOC-to-SINR implication (`satisfiesSINR_of_satisfiesSOC`), and converse SINR-to-SOC equivalence
  via unit-modulus per-user phase alignment (`satisfiesSOC_phaseAlign_of_satisfiesSINR`,
  Eqs. (12b) and (13a)–(13b)).
- `Papers/arxiv_1606_07241/Transformation.lean`: Primal-to-reformulated feasibility via phase
  alignment (`phaseAlignConfig_mem_feasibleRef`), Lemma 1 / Appendix A
  (`lemma1_optimalRef_mem_feasiblePri`, `lemma1_feasibility`), counterexample to literal
  $\mathrm{FeasiblePri} \subseteq \mathrm{FeasibleRef}$ without phase alignment
  (`lemma1_literal_inclusion_counterexample`), Theorem 1 / Appendix B
  (`theorem1_approximation_gap`: $0 \le F(\Phi^{(ref)}) - F(\Phi^{(pri)}) \le \zeta$, Eq. (15)),
  and concrete non-vacuity and optimal-attainment witnesses (`nonvacuous_cran_instance`,
  `nonvacuous_cran_optimality_instance`).
- `Papers/arxiv_1606_07241/ContinuousRelaxation.lean`: Continuous relaxation lower bound
  (`feasibleRef_sub_feasibleCon`, `optimalCon_le_optimalRef`), initial objective upper bound
  $\hat{F}^{(0)}$ (`initialUpperBound`, `refObjective_le_initialUpperBound`,
  `refObjective_lt_initialUpperBound`), priority level $\alpha_{l,k}$ (`priorityLevel`,
  `priorityLevel_nonneg`, `priorityLevel_pos`, Eq. (17)), zero-interference denominator
  counterexample (`priorityLevel_zero_interference_counterexample`), fixed-association SOCP
  subproblem $\mathscr{P}^{(n)}$ (`FeasibleSubproblem`, `subproblem_feasible_to_feasibleRef`,
  Eqs. (18a)–(18d)), compactness and attainment (`isCompact_feasibleSubproblem`,
  `exists_isMinOn_feasibleSubproblem`), and constructive exact solver (`exactSubproblemSolver`,
  `exactSubproblemSolver_spec`).
- `Papers/arxiv_1606_07241/InflationAlgorithm.lean`: Low-complexity inflation algorithm
  (Algorithm 1: `InflationState`, `initInflationState`, `selectMaxPriorityPair`, `inflationStep`,
  `runInflationAlgorithm`), finite termination (`runInflationAlgorithm_terminates_empty`),
  polynomial iteration bound (`runInflationAlgorithm_init_steps_le`: at most $L \cdot K$ loop
  iterations), objective monotonicity (`runInflationAlgorithm_obj_le`), MI-SOCP feasibility of
  any improved solution (`runInflationAlgorithm_feasibleRef_of_lt`,
  `runInflationAlgorithm_fromCon_feasibleRef_of_lt`), and fronthaul saturation / non-reverting
  activation bounds (`rrh_saturated_removes_from_U`, `nonreverting_rrh_selections_le_min`: at most
  $\sum_{l=1}^L \min(C_l, K) \le \sum_{l=1}^L C_l$ non-reverting active selections).
- `Papers/arxiv_1606_07241/AlgorithmWitness.lean`: End-to-end non-vacuous instantiation of
  Algorithm 1 (`nonvacuous_algorithm1_instance`) starting from an optimal solution of
  $\mathscr{P}^{(con)}$ with strictly positive priority metrics and terminating at a feasible
  MI-SOCP configuration with strictly improved objective.
- `Papers/arxiv_1606_07241/AlgorithmCounterexample.lean`: Concrete counterexample
  (`algorithm1_socp_count_counterexample`) showing that Algorithm 1 pseudocode executes $8$ loop
  iterations on a $2$-RRH, $4$-MU C-RAN system with $\sum_{l=1}^2 C_l + 1 = 7$ when feasible
  candidate steps revert ($\hat{F}^{(n)} > \hat{F}^{(n-1)}$) without consuming fronthaul capacity.

## Source & Attribution

- **Title**: *Joint User Association and Downlink Beamforming for Green Cloud-RANs with Limited Fronthaul*
- **Author(s)**: Zhi Yu, Ke Wang, Hong Ji, Xi Li, Heli Zhang
- **Copyright**: Copyright © 2016 Zhi Yu, Ke Wang, Hong Ji, Xi Li, Heli Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.07241 (`arXiv:1606.07241v1`); arXiv cs.IT (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
