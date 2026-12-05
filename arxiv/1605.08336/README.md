# Formalization of `arXiv:1605.08336v1`

- **Authors**: Mirsad Cosovic, Dejan Vukobratovic
- **Title**: *Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach*
- **Source**: `arXiv:1605.08336v1` (`cs.IT`, `math.IT`, `math.OC`, May 2016)
- **Compiled source file**: `smartgrid.tex` (with figures in `Figure/`)

## Formalization Notes

This document records mathematical and typographical discrepancies identified in the compiled source
(`smartgrid.tex`, `arXiv:1605.08336v1`) during Lean 4 formalization,
together with their formal counterexamples and verified repairs.

1. **Missing minus sign in Gaussian density exponents (`smartgrid.tex`, Eq. (2) at lines 90–91, Eq. (7) at lines 140–141)**
   - **Source text**:
     $$\mathcal{N}(z_m \mid \mathbf{x}, \sigma_m^2) = \frac{1}{\sigma_m \sqrt{2\pi}} \exp\left\{\frac{[z_m - h_m(\mathbf{x})]^2}{2\sigma_m^2}\right\}$$
     and analogously in Eq. (7) for $\mathcal{N}(r_m(\mathbf{x}^\nu) \mid \Delta\mathbf{x}^\nu, \sigma_m^2)$.
   - **Note**: The minus sign inside the exponential is omitted. Without the minus sign, the
     function satisfies $f(x) \ge (\sigma \sqrt{2\pi})^{-1} > 0$ for all $x \in \mathbb{R}$, so it is
     not integrable on $\mathbb{R}$ and is minimized (rather than maximized) at the mean, inverting
     the MAP/WLS correspondence in Eq. (3) and Eq. (8).
   - **Formalization & Counterexample**: In `Papers.arxiv_1605_08336.GaussianCalculus`,
     `unnegatedGaussianFormula` captures the literal unnegated formula, `unnegatedGaussianFormula_ge`
     proves the uniform positive lower bound, and `not_integrable_unnegatedGaussianFormula` proves
     that it is not Lebesgue integrable for any $\sigma > 0$. All Gaussian densities and MAP/WLS
     equivalences in `GaussianCalculus`, `StateEstimationWLS`, and `FactorGraphBP` use the standard
     negated Gaussian density `ProbabilityTheory.gaussianPDFReal` (Eq. (2) and Eq. (7) with minus
     sign restored).

2. **Missing subtraction sign in factor-to-variable mean update (`smartgrid.tex`, Section IV Toy Example Step 9, unnumbered display at line 418)**
   - **Source text**:
     $$r_{f_{r_{P_{12}}} \to \Delta\theta_2}^{\{\rho\}} = \frac{1}{C_{P_{12}, \Delta\theta_2}^{\{\nu\}}} \Big[ r_{P_{12}}^{\{\nu\}} - C_{P_{12}, \Delta\theta_1}^{\{\nu\}} \cdot r_{\Delta\theta_1 \to f_{r_{P_{12}}}}^{\{\nu\}\{\rho-1\}} - C_{P_{12}, \Delta V_1}^{\{\nu\}} \cdot r_{\Delta V_1 \to f_{r_{P_{12}}}}^{\{\nu\}\{\rho-1\}} \; C_{P_{12}, \Delta V_2}^{\{\nu\}} \cdot r_{\Delta V_2 \to f_{r_{P_{12}}}}^{\{\nu\}\{\rho-1\}} \Big]$$
   - **Note**: A minus sign is missing before the final term
     $C_{P_{12}, \Delta V_2}^{\{\nu\}} \cdot r_{\Delta V_2 \to f_{r_{P_{12}}}}^{\{\nu\}\{\rho-1\}}$,
     causing the adjacent product terms to be multiplied together instead of subtracted.
   - **Formalization & Counterexample**: In `Papers.arxiv_1605_08336.ThreeBusExample`,
     `toy7UnnegatedMean` captures the literal line-418 formula and `toy7_unnegated_ne_repaired`
     constructs an explicit numerical and factor-graph counterexample showing `toy7UnnegatedMean`
     evaluates to `0` whereas the repaired Eq. (14) formula (`threeBus_factorToVar_P12_theta2`)
     evaluates to `-1`.

3. **Typographical slip in reactive power injection partial derivative (`smartgrid.tex`, Appendix, unnumbered reactive-injection Jacobian display at line 656)**
   - **Source text**:
     $$\frac{\partial h_{Q_i}(\cdot)}{\partial V_i} = \sum_{j \in \mathcal{H} \setminus i} V_j(G_{ij}\mbox{sni}\theta_{ij} - B_{ij}\cos\theta_{ij}) - 2V_i B_{ii}$$
   - **Note**: `\mbox{sni}` appears as a transposition typo for `\sin` ($\sin \theta_{ij}$).
   - **Formalization & Repair**: In `Papers.arxiv_1605_08336.PowerMeasurementJacobian`,
     `hasDerivAt_reactivePowerInjection_V_i` and `deriv_reactivePowerInjection_V_i` prove the exact
     partial derivative formula using `Real.sin (θ i - θ j)`.

## Source & Attribution

- **Title**: *Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach*
- **Author(s)**: Mirsad Cosovic, Dejan Vukobratovic
- **Copyright**: Copyright © 2016 Mirsad Cosovic, Dejan Vukobratovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1605.08336 (`arXiv:1605.08336v1`); arXiv cs.IT (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, algebraic and calculus identities, MAP/WLS equivalences,
Gauss-Newton normal equations, canonical and variance-form Gaussian belief propagation
fixed-point exactness theorems, unconditional tree-graph convergence theorems, and Section IV
three-bus AC and decoupled-angle results are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Section V describes empirical Monte Carlo simulation plots on the IEEE 14-bus test case
(Figures 6–9, evaluating randomized noisy trials and empirical convergence curves for heuristic
damped loopy BP parameter choices); the mathematical formulas defined in Section V (`rmseMetric`
and its `L²` norm characterization in Eq. (19), and the damped factor-to-variable update
`dampedFactorMsg`, `dampedBpStep`, and fixed-point invariance `dampedFactorMsg_fixed` in Eq. (20))
are formalized in `StateEstimationWLS.lean` and `FactorGraphBP.lean`.

## Module Map

| Module | Source Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1605_08336/GaussianCalculus.lean` | Section II (Eqs. (2), (7)), Section III (Eqs. (9)–(18)) | Canonical 1D Gaussian PDF bridge (`ProbabilityTheory.gaussianPDFReal`), square completion, finite Gaussian products, linear-Gaussian marginalization integral, and unnegated-PDF counterexamples (`not_integrable_unnegatedGaussianFormula`, `isMinOn_unnegatedGaussianFormula`, `not_isMaxOn_unnegatedGaussianFormula`) |
| `Papers/arxiv_1605_08336/StateEstimationWLS.lean` | Section II (Eqs. (1)–(8)), Section V.A (Eq. (19)) | Nonlinear measurement residuals (Eq. (1)), nonlinear MAP/WLS equivalence (Eq. (3)), `W^{1/2}` residual norm (Eq. (5)), linearized model (Eq. (6)), Gauss-Newton normal equations (Eq. (4.1)), outer trajectory (Eqs. (4.2), (8)), `jacobianMatrix` (Eq. (15)), and `rmseMetric` (Eq. (19)) |
| `Papers/arxiv_1605_08336/PowerMeasurementJacobian.lean` | Appendix (lines 575–662) | Active and reactive branch power flows (lines 576–611) and bus power injections (lines 614–661), all 16 partial derivatives via `HasDerivAt` and `deriv`, and off-incidence locality lemmas |
| `Papers/arxiv_1605_08336/MeasurementJacobian.lean` | Appendix (lines 663–702) | Branch current magnitude (lines 664–679) and direct bus voltage magnitude/angle (lines 696–702) measurement functions, all 6 partial derivatives (lines 681–702), and locality lemmas |
| `Papers/arxiv_1605_08336/FactorGraphBP.lean` | Section II, Section III (Eqs. (11), (14), (18)), Section V.B (Eq. (20)) | `LinearGaussianFactorGraph`, `ofNonlinearModel` bridge, variance-form Gaussian BP updates (`GaussianMsg`, `GaussianBPMessages`), and damped factor updates (`dampedFactorMsg`, `dampedBpStep`, `dampedFactorMsg_fixed`) |
| `Papers/arxiv_1605_08336/InfoBeliefPropagation.lean` | Sections III–IV (Eqs. (11), (14), (18); `ξ → ∞`) | Canonical information-form messages (`InfoGaussianMsg`, `InfoBPMessages`) supporting `uninformative` (`prec = 0`) initialization and singly-connected variable leaves, validity invariants, and edge-local congruence |
| `Papers/arxiv_1605_08336/FixedPointExactness.lean` | Section II (line 161, Eqs. (4.1), (5)), Section III | Universal fixed-point exactness (`infoBpFixedPoint_solves_normalEq`, `bpFixedPoint_solves_normalEq`) and global WLS minimization on arbitrary (possibly loopy) factor graphs |
| `Papers/arxiv_1605_08336/TreeExactness.lean` | Section II (line 161) | Unconditional finite-time exactness on tree factor graphs (`tree_infoBp_exact_wls` without artificial degree-`≥ 2` assumptions, via null-vector precision positivity) and variance-form degree-2 corollaries (`tree_bp_exact_wls`) |
| `Papers/arxiv_1605_08336/ThreeBusModel.lean` | Section IV (Figs. 4–5), Section V.B (Footnote 2) | Three-bus network model (`ThreeBusNetwork`), constructive `Bool`-decidable adjacency, nonlinear bridge `threeBusFactorGraph_eq_ofNonlinearModel`, explicit 4-cycle witness `not_isAcyclic_threeBusAdj`, decoupled angle tree `isTree_threeBusAngleFactorGraph`, and Section V.B Footnote 2 injection topologies |
| `Papers/arxiv_1605_08336/ThreeBusConvergence.lean` | Section IV (Steps 1–13) | Canonical initialization `threeBusInit` and finite-time stabilization and exact WLS convergence on the loopy 3-bus AC factor graph (`threeBus_infoBp_exact_wls` in `k ≥ 6` from any `init`, `threeBus_infoBp_exact_wls_of_threeBusInit` in `k ≥ 3` from `threeBusInit`, `threeBus_infoBp_exact_wls_ofNonlinearModel`) |
| `Papers/arxiv_1605_08336/ThreeBusExample.lean` | Section IV (Footnote 1, Steps 9–12) | Virtual factor node `f_{r_{V₃}}` irrelevance (`threeBus_virtualFactor_irrelevant`, Footnote 1), decoupled angle tree exactness (`threeBusAngle_tree_infoBp_exact_wls`), closed-form Steps 9–12 updates (lines 409–498), Step 9 (line 418) missing-sign counterexample, and flat-start non-vacuity witnesses (`sampleThreeBus`) |
| `## Formalization Notes` | — | Documented discrepancies in the compiled source with formal counterexamples and verified repairs |
