# Emergence of the giant weak-component in directed random graphs with arbitrary degree distributions (`arXiv:1607.03793v1`)

Lean 4 formalization of Ivan Kryven, *"Emergence of the giant weak-component in directed random graphs with arbitrary degree distributions"* (`arXiv:1607.03793v1`, *Physical Review E* 94, 012315, 2016).

## Formalization Notes

All notes below refer to the compiled LaTeX source `GWC.tex` of Ivan Kryven, *"Emergence of the giant weak-component in directed random graphs with arbitrary degree distributions"* (`arXiv:1607.03793v1`, *Physical Review E* 94, 012315, 2016). Each compiled discrepancy is witnessed by an explicit Lean 4 counterexample on canonical `PMF (ℕ × ℕ)` distributions and accompanied by the corresponding amended theorem under standard Lean axioms.

### Summary Table

| ID | Source Location | Discrepancy | Verifying Disproof | Amended Result(s) |
|:--- |:--- |:--- |:--- |:--- |
| II.1 | `GWC.tex:79` | Normalization & balance sums start at `1` instead of `0` | [`erratum_II_3_fig1DirectedPMF`](Papers/arxiv_1607_03793/WeakThreshold.lean) | [`bivariatePGF_one_one`](Papers/arxiv_1607_03793/WeakComponent.lean), [`IsEdgeBalanced`](Papers/arxiv_1607_03793/Defs.lean) |
| II.2 | `GWC.tex:180–191` (`eq:new`) | Signs `+ A` instead of `- A`; `U`-partial formula adds `μ²` | [`erratum_II_1a_fig1DirectedPMF`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`erratum_II_1b_weakOutPGF`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`erratum_II_1b_weakInPGF`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`erratum_II_1b_weakPGF`](Papers/arxiv_1607_03793/WeakThreshold.lean) | [`hasDerivWithinAt_weakOutPGF_one`](Papers/arxiv_1607_03793/WeakFixedPoint.lean), [`hasDerivWithinAt_weakInPGF_one`](Papers/arxiv_1607_03793/WeakFixedPoint.lean), [`hasDerivWithinAt_weakPGF_one`](Papers/arxiv_1607_03793/WeakFixedPoint.lean) |
| II.3 | `GWC.tex:205–209, 224` (`eq:criterion`, `eq:criterionNewman`) | `A > 0` iff giant weak component (and `μ₁₁ > μ ⇒ A > 0`) omits `μ₁₁ > μ` branch | [`erratum_II_2_refutes_iff_weakCriterionParam`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`erratum_II_2_refutes_inOut_implies_weakCriterionParam`](Papers/arxiv_1607_03793/WeakThreshold.lean) | [`giantWeakFraction_pos_of_one_lt_branchingSpectralRadius`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`branchingSpectralRadius_gt_one_iff_weakCriterionParam_pos`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`giantWeakFraction_pos_of_inOutCriterionParam_pos`](Papers/arxiv_1607_03793/WeakThreshold.lean) |
| III.A.1 | `GWC.tex:321` (`eq:non-linearPDE`) | `k_max z` printed instead of `n_max z` | [`evolvingClassPGF_printed_pde_counterexample`](Papers/arxiv_1607_03793/MasterPDE.lean) | [`hasDerivAt_evolvingClassPGF_time`](Papers/arxiv_1607_03793/MasterPDE.lean) |
| III.A.2 | `GWC.tex:349–384` (`eq:fg`) | `+ B₁ ∂_z f`, `+ B₂ ∂_w g` signs, `ν₀₁ - μ` in `A₂, B₂`, and product conservation leaving `α(t)` unfixed | [`evolvingFactors_printed_pde_counterexample`](Papers/arxiv_1607_03793/MasterPDE.lean), [`separation_product_conservation_allows_nonzero_alpha`](Papers/arxiv_1607_03793/MasterPDE.lean) | [`hasDerivAt_evolvingInFactor_time`](Papers/arxiv_1607_03793/MasterPDE.lean), [`hasDerivAt_evolvingOutFactor_time`](Papers/arxiv_1607_03793/MasterPDE.lean), [`separation_alpha_eq_zero_of_conserved`](Papers/arxiv_1607_03793/MasterPDE.lean) |
| III.A.3 | `GWC.tex:396` | Equal-bounds limit `μ(t)` denominator squared `(1 + ν₁₀ t)²` | [`meanEdges_eq_bounds_erratum_counterexample`](Papers/arxiv_1607_03793/RiccatiProcess.lean) | [`tendsto_meanEdges_eq_bounds`](Papers/arxiv_1607_03793/RiccatiProcess.lean) |
| III.B.1 | `GWC.tex:492–496` (`eq:quad`) | Claim that smallest root of `a x² + b x + c = 0` is always `< 0` | [`erratum_III_B_1_pure32`](Papers/arxiv_1607_03793/TransitionCriteria.lean) | [`quadPoly_pos_iff_of_quadCoeffA_neg`](Papers/arxiv_1607_03793/PhaseTransition.lean), [`branchingSpectralRadius_evolving_gt_one_iff_in`](Papers/arxiv_1607_03793/PhaseTransition.lean) |
| III.B.2 | `GWC.tex:508–519` (`eq:criterion2`) | Finite-time & asymptotic criteria omit `ν₁₁ > max ν₀₁ ν₁₀` branch | [`erratum_III_B_2_refutes_finiteTime_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean), [`erratum_III_B_2_refutes_asymptotic_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean) | [`finiteTimeTransition_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean), [`finiteTimeTransition_iff_of_le_max`](Papers/arxiv_1607_03793/TransitionCriteria.lean), [`asymptoticTransition_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean) |
| III.B.3 | `GWC.tex:541` (`fig:bar` panel `h`) | Panel `h` cited alongside mixed-vertex postponement panels `d, e, f` despite zero mixed vertices (`ν₁₁ = 0`) and black corners | [`panelH_sink_source_discrepancy`](Papers/arxiv_1607_03793/BarycentricRegimes.lean) | [`panelEPMF_symmetric_postponement`](Papers/arxiv_1607_03793/BarycentricRegimes.lean), [`panelEPMF_sink_source_suppression`](Papers/arxiv_1607_03793/BarycentricRegimes.lean) |
| III.C.1 | `GWC.tex:554, 559` (`eq:momFlory`) | Monomer support printed as `(1, 0), (0, 1), (n, 0)` and `ν₂₀ = 4 f₁ + f² f₃` | [`erratum_printedFlorySpec_counterexample`](Papers/arxiv_1607_03793/FloryStockmayer.lean), [`erratum_florySecondMoment_typo_counterexample`](Papers/arxiv_1607_03793/FloryStockmayer.lean) | [`floryStockmayerPMF`](Papers/arxiv_1607_03793/BoundedDegree.lean), [`moment_floryStockmayerPMF_two_zero`](Papers/arxiv_1607_03793/FloryStockmayer.lean) |

---

### Detailed Notes

#### II.1 Summation lower index in normalization and edge balance (`GWC.tex:79`)

- **Printed statement**: Line 79 writes $\sum_{n,k=1}^{\infty} u(n,k) = 1$ and $\sum_{n,k=1}^{\infty} (n - k) u(n,k) = 0$.
- **Note**: Starting indices at $n, k = 1$ omits vertices of in-degree $0$ or out-degree $0$ (consistent with `eq:transform` on line 93, which sums from $n, k = 0$). On `fig1DirectedPMF` (`u(1,0) = 2/3`, `u(0,2) = 1/3`), the sum restricted to $n, k \ge 1$ vanishes.
- **Lean witness & repair**: [`WeakThreshold.erratum_II_3_fig1DirectedPMF`](Papers/arxiv_1607_03793/WeakThreshold.lean) proves `(∑' p : ℕ × ℕ, probMass fig1DirectedPMF (p.1 + 1) (p.2 + 1)) = 0 ≠ 1`. All moments and PGFs in [`Defs.lean`](Papers/arxiv_1607_03793/Defs.lean) sum over all $(n, k) \in \mathbb{N} \times \mathbb{N}$.

#### II.2 Signs and partial-derivative formula in `eq:new` (`GWC.tex:180–191`)

- **Printed statement**: Lines 180–186 write $W'_{\mathrm{out}}(1) = N_1 / A$, $W'_{\mathrm{in}}(1) = N_2 / A$, and $W'(1) = 1 + \mu (N_1 + N_2) / A$, while lines 189–191 define $A$ via $2 \mu U_{zw} - U_{zw}^2 + U_{zz} U_{ww}$ at $(1, 1)$.
- **Note**:
  1. Since $A > 0$ corresponds to the supercritical sign convention in `eq:criterion`, in the subcritical regime ($A < 0$, $N_1, N_2 \ge 0$) differentiating `eq:Win` and `eq:Wout` at $z = 1^-$ gives $-A$ in the denominators: $N_1 / (-A)$, $N_2 / (-A)$, and $1 + \mu(N_1 + N_2) / (-A)$.
  2. Evaluating $A = 2 \mu \mu_{11} - \mu \mu_{02} - \mu \mu_{20} + \mu_{02}\mu_{20} - \mu_{11}^2$ via $U_{zw}(1,1) = \mu_{11}$, $U_{zz}(1,1) = \mu_{20} - \mu$, and $U_{ww}(1,1) = \mu_{02} - \mu$ yields $(2\mu U_{zw} - U_{zw}^2 + U_{zz} U_{ww}) - \mu^2$; the expression at lines 189–191 omits $-\mu^2$ and therefore differs from $A$ by $+\mu^2$.
- **Lean witness & repair**: [`WeakThreshold.printedUFormula_eq_weakCriterionParam_add_sq`](Papers/arxiv_1607_03793/WeakThreshold.lean) proves the exact algebraic offset `+ (meanDegree u)^2`; [`WeakThreshold.erratum_II_1a_fig1DirectedPMF`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`erratum_II_1b_weakOutPGF`](Papers/arxiv_1607_03793/WeakThreshold.lean), [`erratum_II_1b_weakInPGF`](Papers/arxiv_1607_03793/WeakThreshold.lean), and [`erratum_II_1b_weakPGF`](Papers/arxiv_1607_03793/WeakThreshold.lean) evaluate the left-derivatives on `fig1DirectedPMF` (`W'(1^-) = 3` vs printed `-1`). The repaired left-derivative formulas are proved in [`WeakFixedPoint.hasDerivWithinAt_weakOutPGF_one`](Papers/arxiv_1607_03793/WeakFixedPoint.lean), [`hasDerivWithinAt_weakInPGF_one`](Papers/arxiv_1607_03793/WeakFixedPoint.lean), and [`hasDerivWithinAt_weakPGF_one`](Papers/arxiv_1607_03793/WeakFixedPoint.lean).

#### II.3 Spectral-radius threshold vs `A > 0` (`GWC.tex:205–209, 224`)

- **Printed statement**: Line 205–209 (`eq:criterion`) asserts a giant weak component exists iff $A > 0$, and line 224 asserts $\mu_{11} - \mu > 0$ (`eq:criterionNewman`) implies $A > 0$.
- **Note**: The next-generation branching matrix for weak-component exploration has spectral radius
  $$\rho = \frac{\mu_{11} + \sqrt{(\mu_{02} - \mu_{01})(\mu_{20} - \mu_{10})}}{\mu}.$$
  Because $A = (\mu_{02}-\mu)(\mu_{20}-\mu) - (\mu - \mu_{11})^2 = -\mu(1 - \rho)\bigl(\mu - \mu_{11} + \sqrt{(\mu_{02}-\mu)(\mu_{20}-\mu)}\bigr)$ contains the factor $\mu - \mu_{11} + \sqrt{(\mu_{02}-\mu)(\mu_{20}-\mu)}$ whose sign can flip when $\mu_{11} > \mu$, we have $\rho < 1 \iff \mu_{11} < \mu \land A < 0$, whereas whenever $\mu_{11} > \mu$, $\rho > 1$ holds regardless of the sign of $A$.
- **Lean witness & repair**: On `erratum2PMF` (`u(2,2) = 1/2, u(0,0) = 1/2`, so $\mu = 1, \mu_{11} = \mu_{20} = \mu_{02} = 2$), [`WeakThreshold.erratum2PMF_properties`](Papers/arxiv_1607_03793/WeakThreshold.lean) proves $\rho = 3 > 1$, $\mu_{11} - \mu = 1 > 0$, `giantWeakFraction = 1/2 > 0`, and `weakCriterionParam = 0`; [`erratum_II_2_refutes_iff_weakCriterionParam`](Papers/arxiv_1607_03793/WeakThreshold.lean) and [`erratum_II_2_refutes_inOut_implies_weakCriterionParam`](Papers/arxiv_1607_03793/WeakThreshold.lean) refute both universally quantified statements. The sharp criterion on `branchingSpectralRadius u`, the repaired equivalence with `weakCriterionParam u` under `moment u 1 1 ≤ meanDegree u`, and the repaired implication from `0 < inOutCriterionParam u` are proved in [`WeakThreshold.lean`](Papers/arxiv_1607_03793/WeakThreshold.lean).

#### III.A.1 Printed `k_max z` coefficient in the nonlinear PDE (`GWC.tex:321`)

- **Printed statement**: Line 321 (`eq:non-linearPDE`) writes `(n_max + k_max - k_max z - k_max w) μ(t) U(z, w, t)`.
- **Note**: Collecting terms in `z` from `∂_t U` yields `(n_max + k_max - n_max z - k_max w) μ(t) U(z, w, t)`, with `n_max` rather than `k_max` multiplying `z`.
- **Lean witness & repair**: [`MasterPDE.evolvingClassPGF_printed_pde_counterexample`](Papers/arxiv_1607_03793/MasterPDE.lean) refutes the printed PDE on `PMF.pure (2, 1)` at `z = 2, w = 1, t = 1`; the repaired PDE is [`MasterPDE.hasDerivAt_evolvingClassPGF_time`](Papers/arxiv_1607_03793/MasterPDE.lean).

#### III.A.2 Signs, `ν₀₁ - μ` coefficients, and conservation gauge in the separated PDEs (`GWC.tex:349–384`)

- **Printed statement**: `eq:fg` and lines 358, 360, 374, 381 write `+ B₁(z) ∂_z f` and `+ B₂(w) ∂_w g` in the `∂_t f` and `∂_t g` equations, and use `ν₀₁ - μ(t)` in `A₂(w)` and `B₂(w)`. Additionally, lines 363–370 claim that total probability conservation `eq:0moment` (`∑_{n_max, k_max} f(1, t) g(1, t) = 1`) forces the separation function `α(t) ≡ 0`.
- **Note**:
  1. Separating variables from the repaired `eq:non-linearPDE` requires `- B₁(z) ∂_z f` and `- B₂(w) ∂_w g`, and `ν₁₀ - μ(t)` in `A₂(w), B₂(w)` (matching `g(w, t) = (1 + (w - 1) c_k(t))^{k_max} p₂`, where `c'_k(t) = (ν₁₀ - μ(t))(1 - c_k(t))`).
  2. Total probability conservation `eq:0moment` constrains only the product sum `∑_{n_max, k_max} f(1, t) g(1, t) = 1`, which leaves `α(t)` as an arbitrary time-dependent gauge `(e^{-∫ α} f, e^{+∫ α} g)`; forcing `α(t) = 0` requires conserving a nonzero individual factor total `∑ f(1, t) = C ≠ 0` or `∑ g(1, t) = C ≠ 0`.
- **Lean witness & repair**: [`MasterPDE.evolvingFactors_printed_pde_counterexample`](Papers/arxiv_1607_03793/MasterPDE.lean) refutes the printed `f`-equation on `PMF.pure (1, 1)` and the printed `g`-equation on `PMF.pure (2, 1)`, while [`MasterPDE.separation_product_conservation_allows_nonzero_alpha`](Papers/arxiv_1607_03793/MasterPDE.lean) exhibits `f_α = e^{-t} f`, `g_α = e^t g` satisfying both `eq:fg` PDEs with `α(t) = 1 ≠ 0`, `f_α g_α = U`, and `∑ f_α(1, t) g_α(1, t) = 1`. The repaired separated PDEs and `α(t) = 0` derivation from nonzero individual factor conservation (plus non-vacuous habitation by `evolvingInFactor` and `evolvingOutFactor`) are proved in [`MasterPDE.hasDerivAt_evolvingInFactor_time`](Papers/arxiv_1607_03793/MasterPDE.lean), [`MasterPDE.hasDerivAt_evolvingOutFactor_time`](Papers/arxiv_1607_03793/MasterPDE.lean), [`MasterPDE.separation_alpha_eq_zero_of_conserved`](Papers/arxiv_1607_03793/MasterPDE.lean), and [`MasterPDE.evolvingFactors_satisfy_conserved_separation`](Papers/arxiv_1607_03793/MasterPDE.lean).

#### III.A.3 Squared denominator in the equal-bounds `μ(t)` limit (`GWC.tex:396`)

- **Printed statement**: Line 396 writes $\lim_{\nu_{01} \to \nu_{10}} \mu(t) = \frac{\nu_{10}^2 t}{(1 + \nu_{10} t)^2}$.
- **Note**: L'Hôpital's rule on `eq:1000` (or direct integration of $\mu'(t) = (\nu_{10} - \mu(t))^2$, $\mu(0) = 0$) gives $\frac{\nu_{10}^2 t}{1 + \nu_{10} t}$ with linear denominator $1 + \nu_{10} t$; the squared denominator decays to $0$ as $t \to \infty$ rather than approaching $\nu_{10}$.
- **Lean witness & repair**: [`RiccatiProcess.meanEdges_eq_bounds_erratum_counterexample`](Papers/arxiv_1607_03793/RiccatiProcess.lean) shows the printed formula gives `1/4 ≠ 1/2` at `ν₁₀ = 1, t = 1` and converges to `0` as `t → ∞`. The exact limit is proved in [`RiccatiProcess.tendsto_meanEdges_eq_bounds`](Papers/arxiv_1607_03793/RiccatiProcess.lean).

#### III.B.1 Positivity of both roots of `eq:quad` when `a < 0` (`GWC.tex:492–496`)

- **Printed statement**: Line 492 asserts that both roots of `a c_n(t)^2 + b c_n(t) + c = 0` (`eq:quad`) are real and the smallest root is always negative.
- **Note**: Here $b = 2\nu_{01}\nu_{11} \ge 0$ and $c = -\nu_{01}^2 < 0$, while $a$ can be negative when $(\nu_{02} - \nu_{01})(\nu_{20} - \nu_{10}) < \nu_{11}^2$. When $a < 0$, both roots $\nu_{01} / (\nu_{11} \pm \sqrt{(\nu_{02}-\nu_{01})(\nu_{20}-\nu_{10})})$ are strictly positive, and $a x^2 + b x + c > 0$ holds only on the open interval between them (nevertheless, the exact spectral-radius condition `1 < ρ(t)` remains equivalent to `c_n(t) > c_{n,critical}` unconditionally because `ρ(t)` is strictly linear in `c_n(t)`).
- **Lean witness & repair**: [`TransitionCriteria.erratum_III_B_1_pure32`](Papers/arxiv_1607_03793/TransitionCriteria.lean) computes `a = -24, b = 24, c = -4` on `PMF.pure (3, 2)`, showing both roots `(3 ± √3) / 6` are strictly positive and `a x^2 + b x + c = -4 < 0` at `x = 1 > c_{n,critical}`. Complete sign-split characterizations appear in [`PhaseTransition.lean`](Papers/arxiv_1607_03793/PhaseTransition.lean) (`quadPoly_pos_iff_of_quadCoeffA_nonneg`, `quadPoly_pos_iff_of_quadCoeffA_neg`, and `branchingSpectralRadius_evolving_gt_one_iff_in`).

#### III.B.2 Missing `ν₁₁ > max ν₀₁ ν₁₀` branch in `eq:criterion2` (`GWC.tex:508–519`)

- **Printed statement**: `eq:criterion2` characterizes finite-time giant weak-component emergence as `(A₁ > 0 ∧ ν₀₁ ≥ ν₁₀) ∨ (A₂ > 0 ∧ ν₀₁ ≤ ν₁₀)`, and asymptotic emergence at $t \to \infty$ by $A_1 = 0$ / $A_2 = 0$.
- **Note**: Exactly as in Note II.3, substituting `sup_{t > 0} c_n(t)` into `eq:criterion2` omits the case `ν₁₁ > max ν₀₁ ν₁₀`, in which `sup_{t > 0} ρ(t) > 1` holds regardless of the signs of `A₁` and `A₂`.
- **Lean witness & repair**: [`TransitionCriteria.erratum_III_B_2_pure22`](Papers/arxiv_1607_03793/TransitionCriteria.lean), [`erratum_III_B_2_refutes_finiteTime_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean), and [`erratum_III_B_2_refutes_asymptotic_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean) exhibit `PMF.pure (2, 2)`, where `A₁ = A₂ = 0`, yet `c_{n,critical} = 1/3`, `ρ(1) = 2 > 1` with `0 < giantWeakFraction`, and `ρ(t) → 3 ≠ 1`. Sharp repaired biconditionals are proved in [`TransitionCriteria.finiteTimeTransition_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean), [`finiteTimeTransition_iff_of_le_max`](Papers/arxiv_1607_03793/TransitionCriteria.lean), and [`asymptoticTransition_iff`](Papers/arxiv_1607_03793/TransitionCriteria.lean).

#### III.B.3 Mixed-vertex citation vs Figure 5 panel `h` (`GWC.tex:541`, `Bars.pdf`)

- **Printed statement**: Line 541 cites *"panels d,e,f,h"* when illustrating mixed vertices (`≥ 2` edges of one orientation and `≥ 1` of the other) whose phase transition can be postponed by a large proportion of sinks or sources.
- **Note**: In `Bars.pdf`, panel `h` displays bottom vertices `(n_{max,1}, k_{max,1}) = (0, 2)` and `(n_{max,2}, k_{max,2}) = (4, 0)`, together with printed top label `n_{max,3} = 4, k_{max,3} = 0` (`(4, 0)`), a 3-in-arrow top glyph (`(3, 0)`), and asymmetric left-edge red intercepts `f₁ ∈ (3/7, 3/4)` matching `(0, 2) + (3, 0)` versus bottom-edge intercepts `f₁ ∈ (2/5, 6/7)` for `(0, 2) + (4, 0)`. Under both `m = 3` and `m = 4`, all three species are pure sinks or sources (`ν₁₁ = 0`), pure top vertices `(m, 0)` cannot self-gel (`ν₀₁ = 0`), and all three triangle corners remain black (zero finite-time transition), matching line 539 (`cases a–c, g–i`) rather than mixed-vertex panels `d–f`.
- **Lean witness & repair**: [`BarycentricRegimes.panelH_sink_source_discrepancy`](Papers/arxiv_1607_03793/BarycentricRegimes.lean) proves `moment (panelHPMF ... m) 1 1 = 0`, `moment (PMF.pure (m, 0)) 0 1 = 0`, and non-existence of a finite-time giant weak component throughout `0 < f₁ < 3 / 11` for `m ∈ {3, 4}`. Mixed-vertex sink/source postponement as described in line 541 is proved directly on panel `e` (`(2, 0), (0, 2), (2, 2)`) in [`BarycentricRegimes.panelEPMF_symmetric_postponement`](Papers/arxiv_1607_03793/BarycentricRegimes.lean) and [`BarycentricRegimes.panelEPMF_sink_source_suppression`](Papers/arxiv_1607_03793/BarycentricRegimes.lean).

#### III.C.1 Monomer support points and `f²` typo in `eq:momFlory` (`GWC.tex:554, 559`)

- **Printed statement**: Line 554 specifies `P(1,0) = f₁`, `P(0,1) = f₂`, `P(n,0) = f₃`, and line 559 prints `ν₂₀ = 4 f₁ + f² f₃`.
- **Note**: Consistent with the preceding sentence (*"linear monomers with two A groups, linear monomers with two B groups, branched monomers with n groups of type A"*, line 553) and with `eq:momFlory` (`ν₁₀ = 2 f₁ + n f₃`, `ν₀₁ = 2 f₂`, `ν₀₂ = 4 f₂`), the linear monomers have two reactive spots each (`P(2,0) = f₁`, `P(0,2) = f₂`, `P(n,0) = f₃`), and the second moment coefficient of `f₃` is `n²` rather than `f²`.
- **Lean witness & repair**: [`FloryStockmayer.erratum_printedFlorySpec_counterexample`](Papers/arxiv_1607_03793/FloryStockmayer.lean) and [`erratum_florySecondMoment_typo_counterexample`](Papers/arxiv_1607_03793/FloryStockmayer.lean) verify both discrepancies on concrete `PMF (ℕ × ℕ)` instances; [`BoundedDegree.floryStockmayerPMF`](Papers/arxiv_1607_03793/BoundedDegree.lean) and [`FloryStockmayer.moment_floryStockmayerPMF_two_zero`](Papers/arxiv_1607_03793/FloryStockmayer.lean) formalize the repaired specification and moments.

---

### Minor Typographical Notes

- `GWC.tex:113–117` (`fig:ex1`, `ex1.pdf`): the narrative specifies `u(1, 0) = 2/3`, `u(0, 2) = 1/3`, whereas the caption and `ex1.pdf` diagram reverse in/out directions to `(0, 1)` and `(2, 0)`; [`TopologicalSeparation.lean`](Papers/arxiv_1607_03793/TopologicalSeparation.lean) follows the mathematical specification `u(1, 0) = 2/3, u(0, 2) = 1/3`.
- `GWC.tex:277, 282`: the second summation exponent prints `y_{max}^j` and `y^j` for `k_{max}^j` and `k^j`.
- `GWC.tex:393`: the paper notes separated initial conditions `P(n_{max}, k_{max}) = P₁(n_{max}) P₂(k_{max})`; [`MasterPDE.evolvingClassPGF_eq_mul_factors`](Papers/arxiv_1607_03793/MasterPDE.lean) treats each `(n_max, k_max)` class directly for any `probMass P nMax kMax = p₁ * p₂` without requiring global product structure.
- `GWC.tex:272`: the narrative restricts `n_{max}, k_{max} > 0`, whereas the examples in `fig:ex1` (`(1, 0), (0, 2)`) and `eq:momFlory` (`(2, 0), (0, 2), (n, 0)`) vanish in one coordinate; the formalization only assumes `0 < ν₁₀` and `0 < ν₀₁`.
- `GWC.tex:409, 414` (`eq:assymptotical_x`): the asymptotic degree-distribution expressions still display `μ(t)` rather than its limiting values `ν₀₁` (Mode 2) and `ν₁₀` (Mode 3); [`AsymptoticModes.lean`](Papers/arxiv_1607_03793/AsymptoticModes.lean) states and proves the exact `t → ∞` limits with `ν₀₁ / ν₁₀` and `ν₁₀ / ν₀₁`.
- `Bars.pdf` (`fig:bar`, panels `d, g, h`): panel `d` bottom-left prints `x_{max,1} = 2, y_{max,1} = 0` for `n_{max,1} = 2, k_{max,1} = 0`; panel `g` top prints `n_{max,3} = 1 n_{max,3} = 0` for `n_{max,3} = 1, k_{max,3} = 0`; and panel `h` top prints `n_{max,3} = 4, k_{max,3} = 0` alongside a 3-in-arrow `(3, 0)` glyph and `(3, 0)` left-edge contour intercepts.

## Source & Attribution

- **Title**: *Emergence of the giant weak-component in directed random graphs with arbitrary degree distributions*
- **Author(s)**: Ivan Kryven
- **Copyright**: Copyright © 2016 Ivan Kryven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1607.03793 (`arXiv:1607.03793v1`, formalized from version `arXiv:1607.03793v1`); DOI: https://doi.org/10.1103/PhysRevE.94.012315; Physical Review E 94, 012315 (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Every declaration across all 15 modules in `Papers.arxiv_1607_03793` is proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering all analytical definitions, identities, PDEs, asymptotic limits, phase-transition thresholds, qualitative barycentric regimes, and Flory–Stockmayer gelation specializations in `GWC.tex` (`arXiv:1607.03793v1`, Sections II–III):
  - **Section II**: Bivariate degree distributions on `PMF (ℕ × ℕ)`, empirical `Digraph` degree distributions, generating-function convergence and size-biased excess distributions, the Figure 1 topological separation (`fig:ex1`), two-type weak-component generating-function fixed points (`eq:Win`, `eq:Wout`, `eq:W`), subcritical left-derivatives (`eq:derW`, `eq:new`), the sharp spectral-radius giant weak-component threshold, and comparisons with undirected (`eq:criterionMolloy`) and in/out-component (`eq:criterionNewman`) criteria in Table I.
  - **Section III.A**: The Riccati mean-edge process (`eq:ode1000`, `eq:1000`), conservation laws, edge balance, differential-difference master equation (`eq:balance`), class generating-function PDE (`eq:non-linearPDE`) and global bivariate composition, separated factor PDEs (`eq:fg`, `eq:Usol`) with `α(t) = 0` derived from nonzero individual factor conservation (plus the product-conservation gauge counterexample `α(t) = 1`), asymptotic `t → ∞` modes (`eq:delta`, `eq:assymptotical_x`), and the Figure 4 three-peak distribution (`fig:cubes`).
  - **Section III.B**: Closed-form evolving second moments (`eq:mom2`), the quadratic reduction (`eq:quad`), critical spot-conversion fractions (`eq:weakgiantx`, `eq:weakgianty`) and exact time inversion, sharp finite-time and asymptotic transition criteria (`eq:criterion2`), equal-bounds percolation specialization, and qualitative barycentric regimes of Figure 5 (`fig:bar`).
  - **Section III.C**: Specialization to Flory–Stockmayer step-polymerization (`eq:momFlory`, `eq:cxcrit`, `eq:flo`, `eq:last`), explicit finite-time gelation conditions, exact equivalence with `α > α_c` on the evolving process, and an explicit `n = 3` subcritical/supercritical witness.
- **Discrepancy repairs & visualizations**: Ten localized statement discrepancies in `GWC.tex` (`arXiv:1607.03793v1`) — concerning `1`-based summation bounds, sign/coefficient typos in `eq:new`, `eq:non-linearPDE`, `eq:fg`, and `eq:momFlory`, `eq:0moment` gauge freedom in `eq:fg`, a spurious square in the equal-bounds limit, the missing `μ_{1,1} > μ` and `ν_{1,1} > max ν_{0,1} ν_{1,0}` branches in the weak-component criteria, the negative-root remark for `eq:quad`, the mixed-vertex citation of Figure 5 panel `h`, and monomer support coordinates — are proved false on genuine `PMF (ℕ × ℕ)` instances and verified/repaired in Lean 4; see `## Formalization Notes`. Numerical density plots and barycentric heatmaps (`fig:cubes`, `fig:bar`) are represented via their underlying mathematical statements and analytical witnesses rather than rendered graphics. Section II formalizes the generating-function branching-process model and finite topological witness matching the paper's derivation rather than finite-to-infinite configuration-model concentration.

## Module Map

| Module | File | Contents |
|:--- |:--- |:--- |
| Umbrella | [`Papers.arxiv_1607_03793`](Papers/arxiv_1607_03793/) | Re-exports all 15 modules |
| Core definitions | [`Defs.lean`](Papers/arxiv_1607_03793/Defs.lean) | `PMF (ℕ × ℕ)` moments, `IsEdgeBalanced`, PGFs, `weakOutPGF`/`weakInPGF`/`weakPGF`, `branchingSpectralRadius` |
| Generating functions | [`WeakComponent.lean`](Papers/arxiv_1607_03793/WeakComponent.lean) | Polydisk convergence, derivatives at `(1, 1)`, excess-degree PGFs and moments, `twoPointPMF` |
| Topological contrast | [`TopologicalSeparation.lean`](Papers/arxiv_1607_03793/TopologicalSeparation.lean) | Figure 1 `u(1,0) = 2/3`, `u(0,2) = 1/3` weak components of size `3` vs unbounded undirected components |
| Fixed points | [`WeakFixedPoint.lean`](Papers/arxiv_1607_03793/WeakFixedPoint.lean) | Monotone convergence to `(W_out, W_in)`, minimal pre-fixed point, repaired `eq:new` left-derivatives |
| Threshold & Table I | [`WeakThreshold.lean`](Papers/arxiv_1607_03793/WeakThreshold.lean) | Spectral-radius phase transition, Molloy–Reed & Newman comparisons, Section II formalization notes disproofs |
| Evolving definitions | [`BoundedDegree.lean`](Papers/arxiv_1607_03793/BoundedDegree.lean) | `meanEdges`, `inSpotFraction`, `outSpotFraction`, `evolvingDegreePMF`, `floryStockmayerPMF` |
| Riccati ODE | [`RiccatiProcess.lean`](Papers/arxiv_1607_03793/RiccatiProcess.lean) | Exact ODE, uniqueness on `[0, ∞)`, `t → ∞` limits, equal-bounds limit & formalization note counterexample |
| Master equation | [`MasterEquation.lean`](Papers/arxiv_1607_03793/MasterEquation.lean) | Support bounds, conservation laws, bound-moment invariance, `μ_{1,0}(t) = μ_{0,1}(t) = μ(t)`, ODE for `u(n,k,t)` |
| Generating PDEs | [`MasterPDE.lean`](Papers/arxiv_1607_03793/MasterPDE.lean) | Global composition `G_0`, repaired `eq:non-linearPDE` & `eq:fg`, `α(t) = 0`, gauge freedom, PDE formalization notes disproofs |
| Asymptotic modes | [`AsymptoticModes.lean`](Papers/arxiv_1607_03793/AsymptoticModes.lean) | `t → ∞` limits across `ν_{0,1} ⋚ ν_{1,0}` and Figure 4 three-peak distribution |
| Evolving moments | [`EvolvingMoments.lean`](Papers/arxiv_1607_03793/EvolvingMoments.lean) | Summability and closed forms for `μ_{0,2}(t)`, `μ_{2,0}(t)`, `μ_{1,1}(t)` (`eq:mom2`) |
| Transition times | [`PhaseTransition.lean`](Papers/arxiv_1607_03793/PhaseTransition.lean) | Quadratic polynomial factorization, `ρ(t)` scaling, `c_n`/`c_k` thresholds and time inversions |
| Transition criteria | [`TransitionCriteria.lean`](Papers/arxiv_1607_03793/TransitionCriteria.lean) | Finite-time & asymptotic `t → ∞` criteria, equal-bounds limit, Section III.B formalization notes disproofs |
| Barycentric regimes | [`BarycentricRegimes.lean`](Papers/arxiv_1607_03793/BarycentricRegimes.lean) | Sink/source corners, mixed-vertex self-gelation, panel e postponement, large-`n` dichotomy, panels g–h |
| Flory–Stockmayer | [`FloryStockmayer.lean`](Papers/arxiv_1607_03793/FloryStockmayer.lean) | Moments (`eq:momFlory`), finite-time gelation, `α > α_c` equivalence (`eq:last`), `n = 3` witnesses, III.C formalization notes |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_1607_03793'
```
