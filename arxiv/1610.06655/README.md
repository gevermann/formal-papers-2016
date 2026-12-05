# Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$ Type Objectives (`arXiv:1610.06655v1`)

Lean 4 formalization of the four-state acute inflammatory response ODE system and its $L^1$- and $L^2$-type optimal control problems from Ouassim Bara, Seddik Djouadi, Judy Day, and Suzanne Lenhart, *Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$ Type Objectives* (`arXiv:1610.06655v1`).

## Source & Attribution

- **Title**: *Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$ Type Objectives*
- **Author(s)**: Ouassim Bara, Seddik Djouadi, Judy Day, Suzanne Lenhart
- **Copyright**: Copyright © 2016 Ouassim Bara, Seddik Djouadi, Judy Day, Suzanne Lenhart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1610.06655 (`arXiv:1610.06655v1`); arXiv math.OC (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_1610_06655`:

- [`Papers/arxiv_1610_06655/Model.lean`](Papers/arxiv_1610_06655/Model.lean) — Four-state acute inflammatory response ODE system (`P`, `N`, `D`, `C_a`) with pro- and anti-inflammatory inputs (`u_p`, `u_a`) (equations `(1)`–`(4)`), algebraically rearranged rational representation (equation `(5)` and Table 1), baseline and virtual-patient parameter sets, pathogen-free healthy equilibrium `(0, 0, 0, s_c / μ_c)`, and classical forward invariance of `[0, ∞)^4` (Assumptions 1–2).
- [`Papers/arxiv_1610_06655/StateCalculus.lean`](Papers/arxiv_1610_06655/StateCalculus.lean) — Open denominator-nonvanishing neighborhood `IsSafeImmuneState` containing `[0, ∞)^4`, exact Fréchet derivative matrix `reducedDriftFDeriv`, and continuity of the drift field and its Jacobian on `IsSafeImmuneState`.
- [`Papers/arxiv_1610_06655/L1Objective.lean`](Papers/arxiv_1610_06655/L1Objective.lean) — $L^1$-type linear Bolza objective `(7)`–`(9)`, control-affine Hamiltonian `(10)`, switching functions `φ₁ = b₁ + λ₂` and `φ₂ = b₂ + λ₄` (`(19)`–`(20)`), exact `-∇_x H` gradient verification, and pointwise bang-bang minimization equivalence on `[0, N_max] × [0, C_a_max]`.
- [`Papers/arxiv_1610_06655/L1PmpRegularity.lean`](Papers/arxiv_1610_06655/L1PmpRegularity.lean) — Explicit a priori state upper bounds `stateUpperBounds`, safety margin `safeMargin`, smooth bump cutoff `boxCutoff`, and proof that the compactly supported augmented field on `EuclideanSpace ℝ (Fin 5)` meets `Dynamics.IsRegularControlField`.
- [`Papers/arxiv_1610_06655/CaratheodoryBounds.lean`](Papers/arxiv_1610_06655/CaratheodoryBounds.lean) — Unified Carathéodory positive-octant and forward-time box invariance (Assumptions 1–2) for integral solutions of `immuneVectorField` and `augImmuneField`.
- [`Papers/arxiv_1610_06655/L1OptimalControl.lean`](Papers/arxiv_1610_06655/L1OptimalControl.lean) — **Theorem 1** (`optimalControl_characterization`): existence of an absolutely continuous costate trajectory `λ` satisfying `λ(t_f) = (1, 1, 1, 1)`, the backward integral and classical costate ODE `λ̇ = -∇_x H`, and the almost-everywhere bang-bang control law (`(11)`–`(22)`), proved via `Dynamics.pontryagin_maximum_principle_fixedHorizon`.
- [`Papers/arxiv_1610_06655/SingularArc.lean`](Papers/arxiv_1610_06655/SingularArc.lean) — First and second total switching derivatives `φ̇₂` and `φ̈₂` (`(23)`–`(26)`), partial derivative coefficients `θ_P, θ₁, θ_D, θ₂`, singular feedback control `u_a`, generalized Legendre–Clebsch equivalence (`(27)`), and trajectory-level singular-arc characterization.
- [`Papers/arxiv_1610_06655/L2ConstrainedControl.lean`](Papers/arxiv_1610_06655/L2ConstrainedControl.lean) — $L^2$-type quadratic Bolza objective `(28)`–`(29)`, terminal transversality `λ(t_f) = 2 x(t_f)` (`(65)`), mixed control-state inequality constraints `u_p + N ≤ 0.5`, `u_a + C_a ≤ 0.62` via `BoxControl` (`(30)`–`(50)`), and order-1 pure state constraints `N ≤ 0.5`, `C_a ≤ 0.62` (Remark 4.3 and equations `(51)`–`(64)`).
- [`Papers/arxiv_1610_06655/ErrataCounterexamples.lean`](Papers/arxiv_1610_06655/ErrataCounterexamples.lean) — Explicit counterexamples on `baselinePatientParams`, `paperL1Weights`, and `paperL2Weights` refuting the minor typographical and algebraic slips in Table 1, Theorem 1 (the unnumbered $\dot{\lambda}_2$ display between equations `(11)` and `(12)`, equation `(12)`, and equation `(13)`), Section 4.1.1 (equations `(23)`–`(26)`), and Section 4.2.2 (equation `(60)` and line 750) of `arXiv:1610.06655v1`; see [Formalization Notes](#formalization-notes).

## Scope

- Every theorem and lemma in `Papers.arxiv_1610_06655` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear`, and `PaperLib.Optimization.Control.BoxControl`.
- Numerical simulation trajectories and plots produced with PSOPT/IPOPT in Sections 4.1.2, 4.1.3, 4.2.1, and 4.2.2 serve as computational illustrations of the analytical optimality conditions formalized above and are not re-simulated in Lean.

## Formalization Notes

The compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655v1`, Ouassim Bara, Seddik Djouadi, Judy Day, and Suzanne Lenhart, *Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$ Type Objectives*) contains minor typographical and algebraic discrepancies when parameter substitutions and partial derivatives are written out in display equations. Each statement discrepancy is refuted on genuine domain parameters (`baselinePatientParams`, `paperL1Weights`, `paperL2Weights`) in [`ErrataCounterexamples.lean`](Papers/arxiv_1610_06655/ErrataCounterexamples.lean) and repaired in [`Model.lean`](Papers/arxiv_1610_06655/Model.lean), [`L1Objective.lean`](Papers/arxiv_1610_06655/L1Objective.lean), [`L1OptimalControl.lean`](Papers/arxiv_1610_06655/L1OptimalControl.lean), [`SingularArc.lean`](Papers/arxiv_1610_06655/SingularArc.lean), and [`L2ConstrainedControl.lean`](Papers/arxiv_1610_06655/L2ConstrainedControl.lean).

### 1. Table 1 (Section 3, lines 225 and 230): Parameter substitutions $r$ and $s$

- **Compiled source statement**: Table 1 (lines 225 and 230) prints $s = k_{dn}$ and $r = c_\infty^2 k_{dn}$ for the rearranged third ODE in equation `(5)` (lines 211–217):
  $$\dot{D} = \frac{q N^6}{(r + s C_a^2)^6 + t N^6} - \mu_d D, \qquad q = c_\infty^{12} k_{dn}, \quad t = c_\infty^{12}.$$
- **Discrepancy**: In equation `(3)` (line 143), with $F(N) = \frac{N}{1 + (C_a / c_\infty)^2} = \frac{c_\infty^2 N}{c_\infty^2 + C_a^2}$, the tissue-damage production term is
  $$k_{dn} \frac{F(N)^6}{x_{dn}^6 + F(N)^6} = \frac{c_\infty^{12} k_{dn} N^6}{\bigl(c_\infty^2 x_{dn} + x_{dn} C_a^2\bigr)^6 + c_\infty^{12} N^6},$$
  which requires $r = c_\infty^2 x_{dn}$ and $s = x_{dn}$ rather than $c_\infty^2 k_{dn}$ and $k_{dn}$. Whenever $k_{dn} \neq x_{dn}$ (in particular for `baselinePatientParams`, where $k_{dn} = 0.35$ and $x_{dn} = 0.06$), the printed formulas fail to match equation `(3)`.
- **Counterexample & repair**: Proved in `Papers.arxiv_1610_06655.table1_printed_rs_mismatch` (`ErrataCounterexamples.lean`). `ImmuneParams.toReducedParams` (`Model.lean`) sets $r = c_\infty^2 x_{dn}$ and $s = x_{dn}$, under which `immuneVectorField_eq_reduced` establishes exact equality of `(1)`–`(4)` and `(5)` on $[0, \infty)^4$.

### 2. Section 4.1, Theorem 1 (unnumbered $\dot{\lambda}_2$ display between equations `(11)` and `(12)`, lines 394–397): Adjoint equation for $\dot{\lambda}_2$

- **Compiled source statement**: In Theorem 1, the unnumbered display for $\dot{\lambda}_2$ between equations `(11)` and `(12)` (lines 394–397) prints
  $$\dot{\lambda}_2 = -a_2 - \lambda_1\left(\frac{z P}{g + C_a^2}\right) - \lambda_2\left[\frac{i(n C_a^2 + o)}{\Delta_2^2} - p\right] - \lambda_3\left[\frac{6 q t N^{11}}{\Delta_3^2}\right] - \lambda_4\left[\frac{u(g + C_a^2)}{\Delta_4^2}\right],$$
  where $\Delta_2 = n C_a^2 + k P + l N + m D + o$, $\Delta_3 = (s C_a^2 + r)^6 + t N^6$, and $\Delta_4 = g + C_a^2 + w D + g N$.
- **Discrepancy**: Two typographical slips occur in $-\partial H / \partial N$:
  1. Since $\partial f_1 / \partial N = -z P / (g + C_a^2)$, the first costate contribution $-\lambda_1 (\partial f_1 / \partial N)$ carries a plus sign $+\lambda_1 \frac{z P}{g + C_a^2}$ rather than a minus sign.
  2. By the quotient rule, $\frac{\partial}{\partial N}\!\left[\frac{q N^6}{(r + s C_a^2)^6 + t N^6}\right] = \frac{6 q (r + s C_a^2)^6 N^5}{\Delta_3^2}$, so the $\lambda_3$ numerator is $6 q (r + s C_a^2)^6 N^5$ rather than $6 q t N^{11}$.
- **Counterexample & repair**: Proved in `Papers.arxiv_1610_06655.eqAdj2_printed_mismatch` (`ErrataCounterexamples.lean`) and repaired in `l1AdjointRhs` and `l1AdjointRhs_eq_neg_fderiv_hamiltonian` (`L1Objective.lean`), entering `optimalControl_characterization` (`L1OptimalControl.lean`).

### 3. Equation `(12)` (Section 4.1, Theorem 1, lines 400–404): Adjoint equation for $\dot{\lambda}_3$

- **Compiled source statement**: Theorem 1 (equation `(12)`, lines 400–404) prints
  $$\dot{\lambda}_3 = -a_3 - \lambda_2\left[\frac{j(n C_a^2 + o)}{\Delta_2^2}\right] + \lambda_3 k_d - \lambda_4\left[\frac{v(g + C_a^4)}{(g + w D + N)^2}\right].$$
- **Discrepancy**: Using $v g - u w = (c_\infty^2 k_{cn} k_{cnd})(c_\infty^2) - (c_\infty^2 k_{cn})(c_\infty^2 k_{cnd}) = 0$, the exact partial derivative is
  $$\frac{\partial f_4}{\partial D} = \frac{\partial}{\partial D}\!\left[\frac{u N + v D}{g + C_a^2 + g N + w D}\right] = \frac{v(g + C_a^2)}{\Delta_4^2}.$$
  The printed denominator $(g + w D + N)^2$ omits $C_a^2$ and the factor $g$ multiplying $N$, and the numerator prints $C_a^4$ instead of $C_a^2$.
- **Counterexample & repair**: Proved in `Papers.arxiv_1610_06655.eq12_printed_adj3_mismatch` (`ErrataCounterexamples.lean`) and repaired in `l1AdjointRhs` and `l1AdjointRhs_eq_neg_fderiv_hamiltonian` (`L1Objective.lean`).

### 4. Equation `(13)` (Section 4.1, Theorem 1, lines 406–409): Adjoint equation for $\dot{\lambda}_4$

- **Compiled source statement**: Equation `(13)` (lines 406–409) prints
  $$+\lambda_3 \frac{12 q s N^6 (s C_a^2 + r)^5}{\Delta_3^2} - \lambda_4\left[\frac{2(u N + v D) C_a}{\Delta_4^2} - k_c\right].$$
- **Discrepancy**: Differentiating $(s C_a^2 + r)^6$ with respect to $C_a$ produces an additional chain-rule factor $C_a$ in the $\lambda_3$ numerator, and $\partial f_4 / \partial C_a = -\frac{2(u N + v D) C_a}{\Delta_4^2} - \mu_c$ carries a minus sign on the fraction inside the $\lambda_4$ bracket.
- **Counterexample & repair**: Proved in `Papers.arxiv_1610_06655.eq13_printed_adj4_mismatch` (`ErrataCounterexamples.lean`) and repaired in `l1AdjointRhs` (`L1Objective.lean`).

### 5. Equations `(23)`–`(26)` (Section 4.1.1, lines 482–508): Singular arc derivatives

- **Compiled source statements**:
  1. Equation `(23)` (lines 482–486) corrects the sign in the $\lambda_4$ bracket of $\dot{\phi}_2 = \dot{\lambda}_4$ to $-\frac{2(u N + v D) C_a}{\Delta_4^2} - k_c$, but still omits the chain-rule factor $C_a$ in the $\lambda_3$ numerator.
  2. Equation `(24)` (lines 490–495) differentiates $\dot{\phi}_2$ along $\phi_1 = \phi_2 = 0$ ($\lambda_2 = -b_1$, $\lambda_4 = -b_2$), but substitutes $+b_2$ rather than $-b_2$ in the $\dot{D}$ bracket, writes `(s_c + (u N + v D)) / \Delta_4 - k_c C_a` instead of `s_c + (u N + v D) / \Delta_4 - k_c C_a`, and omits the $\dot{\lambda}_3$ and $\dot{\lambda}_4$ terms.
  3. Equation `(25)` (lines 498–501) omits the factor $C_a$ in both $\lambda_3$ numerators (`72 q s N^5 (s C_a^2 + r)^5` and `144 \lambda_3 q s N^{11} (s C_a^2 + r)^5 t`) and substitutes $+b_2$ instead of $-b_2$ for $\lambda_4$.
  4. Equation `(26)` (lines 505–508) writes an undefined symbol `f` for `z` in `-2 \lambda_1 f P N / (C_a^2 + g)^2`, writes $C_a$ instead of $C_a^2$ in the two printed $\lambda_3$ numerators (`120 \lambda_3 q s^2 N^6 (s C_a^2 + r)^4 C_a` and `288 \lambda_3 q s^2 N^6 (s C_a^2 + r)^{10} C_a`), and omits the product-rule term `12 \lambda_3 q s N^6 (s C_a^2 + r)^5 / \Delta_3^2` arising from differentiating the numerator factor $C_a$ in $\dot{\phi}_2$.
- **Counterexamples & repairs**: Proved in `Papers.arxiv_1610_06655.eq23_printed_phi2_mismatch`, `eq24_printed_pphi1_mismatch`, `eq25_printed_theta1_mismatch`, and `eq26_printed_theta2_mismatch` (`ErrataCounterexamples.lean`), and repaired in `switchingPhi2Deriv1`, `switchingPhi2Deriv2Drift`, `switchingPhi2Deriv2`, `singularTheta1`, and `singularTheta2` (`SingularArc.lean`). With these exact derivatives, `hasDerivAt_switchingPhi2`, `hasDerivAt_switchingPhi2Deriv1`, and `singularArc_characterization` hold along any differentiable singular-arc trajectory, and `singularArc_of_optimalControl` transfers the characterization to any Theorem 1 optimal trajectory admitting a continuous almost-everywhere representative `u_rep` on the singular subarc `(t₁, t₂)`.

### 6. Equation `(60)` (line 748) and line 750 (Section 4.2.2): Pure state constraint adjoint and stationarity derivative

- **Compiled source statements**:
  1. After adjoining $+\lambda_s S(x) = \lambda_{sp} S_1(x) + \lambda_{sa} S_2(x)$ inside the augmented Hamiltonian $\mathcal{H}$ in equations `(57)`–`(58)` (lines 734–735), equation `(60)` (line 748) writes $\dot{\lambda}_4(t) = -\frac{\partial \mathcal{H}}{\partial C_a} - \lambda_{sa}$. Because $\lambda_{sa}(C_a - 0.62)$ is already part of $\mathcal{H}$, $-\frac{\partial \mathcal{H}}{\partial C_a}$ already equals $-\frac{\partial H}{\partial C_a} - \lambda_{sa}$; subtracting $\lambda_{sa}$ again double-counts $-\lambda_{sa}$ whenever $\lambda_{sa} \neq 0$.
  2. Line 750 prints $0 = \frac{\partial \mathcal{H}}{\partial u_p} = 2 b_2 u_a + \lambda_4$, writing $\partial \mathcal{H} / \partial u_p$ instead of $\partial \mathcal{H} / \partial u_a = 2 b_2 u_a + \lambda_4$.
- **Counterexamples & repairs**: Proved in `Papers.arxiv_1610_06655.eq60_printed_double_count_mismatch` and `line750_printed_dHdup_mismatch` (`ErrataCounterexamples.lean`), and repaired in `pureStateAdjointRhs`, `pureStateAdjointRhs_eq_neg_fderiv_augmented`, `hasDerivAt_pureStateAugmentedHamiltonian_u`, and `pureStateMultiplier_eq_of_active_constant_ua` (`L2ConstrainedControl.lean`).
