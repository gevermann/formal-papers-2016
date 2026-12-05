# Derivative with Two Fractional Orders (`arXiv:1604.05184`)

Lean 4 formalization of Abdon Atangana's preprint *"Derivative with two fractional orders: New door of investigation toward revolution in fractional calculus"* (`arXiv:1604.05184`, submitted 2016-04-13).

## Formalization Notes

The notes below record the statement discrepancies identified while formalizing Abdon Atangana's preprint *"Derivative with two fractional orders: New door of investigation toward revolution in fractional calculus"* (`arXiv:1604.05184`, `main.tex`, submitted 2016-04-13). Each note cites the exact location in `main.tex`, states the discrepancy and corrected statement, and points to both the compiling Lean counterexample and the repaired formal theorem inside `namespace Papers.arxiv_1604_05184`.

### 1. Higher-Order Kernel Singularity (Section 2, Definitions 1–2)

- **Source location**: `main.tex`, lines 109–137 (`Definition 1`, eq. (1); `Definition 2`, eq. (2)).
- **Note**: For $n - 1 < \alpha < n$, the literal kernel uses $(x - t)^{1 - \alpha - n}$. Whenever $n \ge 2$, one has $1 - \alpha - n < 2 - 2n \le -2 < -1$, so the singularity at $t = x$ is non-integrable even for smooth non-constant functions such as $f(t) = t^2$ or $f(t) = 1$.
- **Lean counterexamples** (`Definitions.lean`): `not_integrableOn_biOrderCaputoOrder_two_sq`, `not_integrableOn_biOrderRLOrder_two_one` ($n = 2$, $\alpha = 3/2$, $\beta = 1/2$).
- **Repaired scope** (`Definitions.lean`): Restricting to $n = 1$ with $\alpha, \beta \in (0, 1)$ (`biOrderCaputo`, `biOrderRL`) yields exponent $-\alpha > -1$, for which integrability holds for all $C^1$ (resp. continuous) functions via `integrableOn_biOrderCaputo_of_continuousOn_deriv` and `integrableOn_biOrderRL_of_continuousOn`.

### 2. Right-Sided Kernel Argument (Section 2, Definitions 3–4)

- **Source location**: `main.tex`, lines 138–165 (`Definition 3`, eq. (3); `Definition 4`, eq. (4)).
- **Note**: On the interval $[x, \infty)$, the integral uses $(t - x)^{1 - \alpha - n}$ in front of $E_\beta\bigl\{-\frac{\beta}{1-\beta}(x - t)^{\beta + \alpha}\bigr\}$, retaining $(x - t)^{\beta + \alpha}$ instead of $(t - x)^{\beta + \alpha}$. For $t > x$ (e.g. $\alpha = \beta = 1/2$), $(x - t)^1 < 0$ flips the Mittag-Leffler argument positive, making $e^{-t} t^{-1/2} E_{1/2}(t) \ge 1$ on $(2, \infty)$ and breaking integrability even for $f(t) = e^{-t}$. (In addition, the prose preambles of Definitions 3 and 4 swap which operator integrates $d^n f / dt^n$ versus $f$.)
- **Lean counterexample** (`Definitions.lean`): `not_integrableOn_literalRight_exp`.
- **Amended formulation** (`Definitions.lean`): `biOrderRightRL`, `biOrderRightRLOne`, `biOrderRightCaputo`, and `biOrderRightCaputoOne` use the positive argument $(t - x)^{\beta + \alpha}$, satisfying `integrableOn_biOrderRight_exp`.

### 3. Existence Bound & Kernel Antiderivative (Section 3, Theorem 1)

- **Source location**: `main.tex`, lines 315–327 (eq. (15), lines 315–319; eq. (16), lines 321–327).
- **Note**: Eq. (15) (lines 315–319) evaluates $\int_0^t y^{-\alpha} E_\beta\bigl(-\frac{\beta}{1-\beta} y^{\beta+\alpha}\bigr)\,\mathrm{d}y$ as $t^{1-\alpha} E_{\beta, 2}\bigl(-\frac{\beta}{1-\beta} t^{\beta+\alpha}\bigr)$, omitting the leading factor $(1-\alpha)^{-1}$ and replacing the termwise series denominators $\Gamma(\beta k + 1)((\beta+\alpha)k + 1 - \alpha)$ by $\Gamma(\beta k + 2)$. As a result, the constant $K$ in eq. (16) (lines 321–327) underestimates the true supremum norm of ${}_0^{AC} D_t^{\alpha, \beta} f$.
- **Lean counterexamples** (`BoundednessAndBridge.lean`): `not_integral_biOrderKernelBase_eq_paper_thm1` ($\alpha = \beta = 1/2$, $t = 1/16$) and `not_biOrderCaputo_le_paper_thm1` ($f = \mathrm{id}$, $T = 1/16$, $\Theta = 16$, $A \equiv 1$).
- **Amended theorems** (`Definitions.lean`, `BoundednessAndBridge.lean`): `integral_Ioo_biOrderKernelBase_eq_antideriv` ($\Phi_{\alpha,\beta}$), `abs_biOrderCaputo_le_antideriv`, `norm_biOrderCaputo_le_antideriv`, and closed-form Gamma bounds `abs_biOrderCaputo_le_gamma` and `norm_biOrderCaputo_le_gamma`.

### 4. Lipschitz Continuity Constant (Section 3, Test of Lipschitz Continuity)

- **Source location**: `main.tex`, lines 344–357 (eqs. (17)–(18)).
- **Note**: Eq. (17) (lines 348–350) omits the integral over $(0, t)$ and writes the unintegrated kernel $T^{-\alpha} E_\beta\bigl(-\frac{\beta}{1-\beta} T^{\beta+\alpha}\bigr)$ in place of $\int_0^t (t - \tau)^{-\alpha} E_\beta\bigl(-\frac{\beta}{1-\beta}(t-\tau)^{\beta+\alpha}\bigr)\,\mathrm{d}\tau$; for large $T$ this quantity is strictly smaller than the integral factor, affecting the constant $L$ carried into eq. (18) (lines 354–357).
- **Lean counterexample** (`BoundednessAndBridge.lean`): `not_biOrderCaputo_lipschitz_paper` ($A \equiv 1$, $\alpha = \beta = 1/2$, $T = 16$, $\Theta_1 = 1/16$, $f = \mathrm{id}$, $g = 0$).
- **Amended theorems** (`BoundednessAndBridge.lean`): `abs_biOrderCaputo_sub_le_antideriv`, `norm_biOrderCaputo_sub_le_antideriv`, `abs_biOrderCaputo_sub_le_gamma`, and `norm_biOrderCaputo_sub_le_gamma`.

### 5. Boundary Term in the $AC$–$AR$ Relation (Section 3, Theorem 2)

- **Source location**: `main.tex`, lines 406–411 (eq. (21)).
- **Note**: Eq. (21) (lines 408–409) writes $G(t) = \frac{A(\beta)}{(1-\beta)\Gamma(1-\alpha)} f(0) t^{-\alpha} E_\beta\{-t^{\beta+\alpha}\}$, omitting the coefficient $\beta/(1-\beta)$ inside the Mittag-Leffler argument. Since $\xi \mapsto E_\beta(-\xi)$ is strictly decreasing on $[0, \infty)$ for $\beta \in (0, 1)$, this changes $G(t)$ whenever $f(0) \ne 0$, $A(\beta) \ne 0$, and $\beta \ne 1/2$.
- **Lean counterexample** (`BoundednessAndBridge.lean`): `not_biOrderCaputo_eq_paper_thm2` ($A \equiv 1$, $\alpha = 1/2$, $\beta = 1/3$, $f \equiv 1$, $t = 1$, using `strictAntiOn_mittagLefflerOne_neg`).
- **Amended theorems** (`BoundednessAndBridge.lean`, `LaplaceAndSumudu.lean`): `biOrderCaputo_eq_biOrderRL_sub` (proved via Fubini's theorem and the fundamental theorem of calculus) and `realLaplaceTransform_biOrderCaputo_eq_RL_sub`.

### 6. Generalized Fox–Wright ${}_p\Psi_q$ Definition (Section 3)

- **Source location**: `main.tex`, lines 255–259 (eq. (10)).
- **Note**: Eq. (10) (lines 256–258) writes polynomial factors $r(a_j + A_j r)$ and $r(b_j + B_j r)$ in place of Gamma factors $\Gamma(a_j + A_j r)$ and $\Gamma(b_j + B_j r)$. Consequently, the $r = 0$ denominator vanishes identically for every nonempty denominator parameter list, the terms for $r \ge 1$ differ from the Fox–Wright series, and the literal rational-factor series converges everywhere instead of sharing the Gamma-ratio convergence radius.
- **Lean counterexamples** (`LaplaceAndSumudu.lean`): `paperWrightDenom_zero`, `wrightTerm_ne_paperWrightTerm`, `summable_paperWrightTerm`.
- **Amended definition** (`LaplaceAndSumudu.lean`): `wrightTerm` (using `Real.Gamma`).

### 7. Divergent ${}_2\Psi_1$ Laplace Series & Omitted $F(p)$ (Section 3)

- **Source location**: `main.tex`, lines 223–273 (eqs. (8)–(9), (11)) and lines 383–402 (eq. (20)).
- **Note**: Eq. (8) (lines 223–234) and lines 235–237 misalign the parameter roles in the cited Prabhakar Laplace transform formula when setting $\sigma = \alpha + \beta \ne \beta$; the resulting ${}_2\Psi_1$ series in eq. (9) (lines 242–250), eq. (11) (lines 263–272), and eq. (20) (lines 383–402) has upper parameter rate $\alpha + \beta$ strictly larger than lower parameter rate $\beta$, causing its general term to grow beyond $1$ in magnitude and diverge for every $\alpha, \beta \in (0, 1)$ and every $s > 0$. Moreover, eq. (11) (lines 261–273) drops $F(p) = \mathcal{L}\{f\}(p)$ from the final identity.
- **Lean counterexamples** (`LaplaceAndSumudu.lean`): `not_summable_gamma_ratio_mul_pow`, `not_summable_wrightTerm`, `not_summable_paperLaplaceWright_eq242`, `not_summable_paperLaplaceWright_eq264`, `realLaplaceTransform_biOrderRL_one_ne_two`.
- **Amended theorems** (`LaplaceAndSumudu.lean`): `realLaplaceTransform_biOrderKernelBase_conv`, `realLaplaceTransform_biOrderRL`, `realLaplaceTransform_biOrderRL_of_deriv`, `realLaplaceTransform_biOrderCaputo`, together with the valid single-order Prabhakar Laplace specializations `realLaplaceTransform_prabhakar_eq_gamma_case` and `realLaplaceTransform_mittagLeffler_kernel_single_order`.

### 8. Sumudu Transform Section Discrepancies (Section 3)

- **Source location**: `main.tex`, lines 414–481 (eqs. (22)–(27)).
- **Discrepancies**:
  1. **Operator heading mismatch** (lines 414–418, eq. (22)): The heading and text announce the Sumudu transform of $AC$, whereas eq. (22) (line 418) evaluates $AR$. On nonzero constants, $\mathcal{S}\{{}_0^{AC} D_t^{\alpha,\beta} c\}(u) = 0 \ne \mathcal{S}\{{}_0^{AR} D_t^{\alpha,\beta} c\}(u)$ (`sumuduTransform_biOrderCaputo_const_ne_biOrderRL`).
  2. **Omitted convolution factor $u$** (eq. (22), lines 427–429): Sumudu convolution satisfies $\mathcal{S}\{f * g\}(u) = u\,\mathcal{S}\{f\}(u)\,\mathcal{S}\{g\}(u)$, canceling the $u^{-1}$ from $\mathcal{S}\{h'\}(u) = u^{-1}(\mathcal{S}\{h\}(u) - h(0))$; eq. (22) (line 428) omits $u$, leaving a spurious $u^{-1}$ (`not_sumuduTransform_biOrderRL_eq_paper_eq428`).
  3. **Gamma index substitution, divergence, and omitted $S(f)$** (eqs. (24)–(27), lines 446–480): The series substitutes $\Gamma(\alpha j + 1)$ for $\Gamma(\beta j + 1)$ (`exists_nat_Gamma_mul_add_one_ne`, `paperSumudu_eq469_term_two_ne_corrected`), interchanges integral and sum into a series that diverges for all $\alpha, \beta \in (0, 1)$ and $u > 0$ even after restoring $\Gamma(\beta j + 1)$ (`not_summable_paperSumudu_eq469`, `not_summable_sumuduSeries_correctedGamma`), and omits $S(f)$ in eq. (27) (lines 475–481) (`sumuduTransform_biOrderRL_one_ne_two`).
- **Amended theorems** (`LaplaceAndSumudu.lean`): `sumuduTransform_eq_inv_mul_realLaplaceTransform`, `sumuduTransform_biOrderKernelBase_conv`, `sumuduTransform_biOrderRL`, `sumuduTransform_biOrderRL_of_deriv`, and `sumuduTransform_biOrderCaputo`.

### 9. Spatial Partial $AC$ Integrand Variable (Section 4, Definition 7)

- **Source location**: `main.tex`, lines 495–501 (`Definition 7`, eq. (28)).
- **Note**: Eq. (28) (line 498) prints $\partial f(\xi, t)/\partial t^n$ inside the $\xi$-integral for ${}_0^{AC} D_x^{\alpha,\beta} f(x, t)$ instead of $\partial f(\xi, t)/\partial \xi$ (contrasting with line 492, which correctly specifies $\partial f / \partial x$).
- **Lean counterexample** (`PartialDerivativesAndApprox.lean`): `biOrderPartialCaputoX_linear_x_ne_zero` ($f(x, t) = x$).
- **Amended definitions** (`PartialDerivativesAndApprox.lean`): `biOrderPartialCaputoX`, `biOrderPartialCaputoT`.

### 10. Mixed $AR$ Derivative Operator Placement (Section 4, Definition 9)

- **Source location**: `main.tex`, lines 530–539 (`Definition 9`, eq. (31)).
- **Note**: Eq. (31) (line 533) writes $\frac{\partial^2 f}{\partial x \partial t}$ multiplying the double integral of $f(\xi, \lambda)$ instead of applying the differential operator $\frac{\partial^2}{\partial x \partial t}$ to the double integral.
- **Lean counterexample** (`PartialDerivativesAndApprox.lean`): `not_biOrderMixedRLXT_eq_paper_product` ($f(\xi, \tau) = \xi \tau$ at $(1, 1)$).
- **Amended definition and evaluation** (`PartialDerivativesAndApprox.lean`): `biOrderMixedRLXT`, `biOrderMixedRLXT_mul`.

### 11. Numerical Quadrature Signs, Factors, Limits, and $\delta_{n,i}$ (Section 5)

- **Source location**: `main.tex`, lines 600–647 (eqs. (37)–(39) and lines 611–632).
- **Discrepancies**: Eq. (37) (line 607) replaces $df/d\tau$ by $\frac{f(t) - f(t + \Delta t)}{2\Delta t}$ (opposite sign and spurious factor $1/2$). Lines 611–632 and eq. (39) (lines 643–647) retain the spurious $1/2$ factor in $\frac{f^{i+1} - f^i}{2\Delta t}$ (and $\Delta x$ in eq. (39), line 646), sum $i = 0$ to $n$ rather than $0$ to $n - 1$, reverse the transformed limits at line 623, and write $\delta_{n,i}$ in eq. (38) (lines 634–641) as
  $$\left(t_n - t_{i+1}\right)^{1-\alpha} E_{\beta, 2-\alpha}\!\left\{-\frac{\beta}{1-\beta}(t_n - t_{i+1})^{\beta+\alpha}\right\} - \left(t_n - t_i\right)^{1-\alpha} E_{\beta, 2-\alpha}\!\left\{-\frac{\beta}{1-\beta}(t_n - t_{i+1})^{\beta+\alpha}\right\},$$
  which uses $E_{\beta, 2-\alpha}$, repeats $(t_n - t_{i+1})^{\beta+\alpha}$ in both terms, and is strictly negative on $[0, T]$ for $n = 1, i = 0$.
- **Lean counterexamples** (`PartialDerivativesAndApprox.lean`): `paperDelta_one_zero_neg`, `not_paperApproxInDomain_pos_id`, `paperApprox_last_term_out_of_domain`, `paperEq607_id_neg`.
- **Repaired quadrature and error bounds** (`PartialDerivativesAndApprox.lean`): `biOrderCaputoApprox`, `biOrderCaputoApprox_affine_eq`, `abs_biOrderCaputo_sub_biOrderCaputoApprox_le`, `abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma`, `abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le`, and `abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le_gamma`.

## Source & Attribution

- **Title**: *Derivative with two fractional orders: New door of investigation toward revolution in fractional calculus*
- **Author(s)**: Abdon Atangana
- **Copyright**: Copyright © 2016 Abdon Atangana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1604.05184 (`arXiv:1604.05184`); arXiv math.CA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, theorems, integral-transform identities, partial and mixed bi-order operators, and numerical quadrature error bounds across Sections 2–5 of `main.tex` are formalized under `namespace Papers.arxiv_1604_05184` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms (Sections 1 and 6 of the preprint are prose introduction and conclusion).

Several formulas, series representations, bounds, and discretizations in the preprint contain statement discrepancies (for example, non-integrable exponents for $n \ge 2$, a sign-flipped kernel argument on $[x, \infty)$, divergent ${}_2\Psi_1$ and Sumudu series, an unintegrated Lipschitz constant, and sign/index issues in the Section 5 discretization). See `## Formalization Notes` above for exact equation references and Lean declaration mappings.

## Module Overview & Source Correspondence

| Module | Source sections & items | Key declarations (`Papers.arxiv_1604_05184.*`) |
|:--- |:--- |:--- |
| [`Definitions.lean`](Papers/arxiv_1604_05184/Definitions.lean) | Section 2: Kernel, Definitions 1–6 | `biOrderKernelBase`, `biOrderPrefactor`, `biOrderKernel`, `biOrderKernelAntideriv`, `integral_Ioo_biOrderKernelBase_eq_antideriv`, `biOrderCaputoOrder`, `biOrderCaputo`, `biOrderRLOrder`, `biOrderRL`, `biOrderRightRL`, `biOrderRightRLOne`, `biOrderRightCaputo`, `biOrderRightCaputoOne`, `biOrderWeylRL`, `biOrderWeylRLOne`, `biOrderWeylCaputo`, `biOrderWeylCaputoOne`, `biOrderCaputo_id_eq`, `integrableOn_biOrderRight_exp`, `not_integrableOn_literalRight_exp`, `not_integrableOn_biOrderCaputoOrder_two_sq`, `not_integrableOn_biOrderRLOrder_two_one` |
| [`BoundednessAndBridge.lean`](Papers/arxiv_1604_05184/BoundednessAndBridge.lean) | Section 3: Theorem 1 (Existence), Lipschitz test, Theorem 2 ($AC$–$AR$ bridge) | `antitoneOn_biOrderKernelBase`, `biOrderCaputo_sub_abs_le_rpow`, `continuousOn_biOrderCaputo`, `abs_biOrderCaputo_le_antideriv`, `norm_biOrderCaputo_le_antideriv`, `abs_biOrderCaputo_le_gamma`, `norm_biOrderCaputo_le_gamma`, `abs_biOrderCaputo_sub_le_antideriv`, `norm_biOrderCaputo_sub_le_antideriv`, `abs_biOrderCaputo_sub_le_gamma`, `norm_biOrderCaputo_sub_le_gamma`, `hasDerivAt_integral_biOrderKernelBase`, `biOrderCaputo_eq_biOrderRL_sub`, `strictAntiOn_mittagLefflerOne_neg`, `not_integral_biOrderKernelBase_eq_paper_thm1`, `not_biOrderCaputo_le_paper_thm1`, `not_biOrderCaputo_lipschitz_paper`, `not_biOrderCaputo_eq_paper_thm2` |
| [`PartialDerivativesAndApprox.lean`](Papers/arxiv_1604_05184/PartialDerivativesAndApprox.lean) | Section 4 (Definitions 7–9, Theorem 3) & Section 5 (Numerical approximation) | `partialDerivX`, `partialDerivT`, `partialMixedXT`, `partialMixedTX`, `biOrderPartialCaputoX`, `biOrderPartialCaputoT`, `biOrderPartialRLX`, `biOrderPartialRLT`, `biOrderMixedCaputoXT`, `biOrderMixedCaputoTX`, `biOrderMixedRLXT`, `biOrderMixedRLXT_mul`, `partialMixedXT_eq_partialMixedTX_on`, `biOrderMixedCaputoXT_eq_biOrderMixedCaputoTX`, `gridPoint`, `paperApprox`, `paperApproxInDomain`, `biOrderCaputoApprox`, `biOrderCaputoApprox_affine_eq`, `abs_biOrderCaputo_sub_biOrderCaputoApprox_le`, `abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma`, `abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le`, `abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le_gamma`, `biOrderPartialCaputoX_linear_x_ne_zero`, `not_biOrderMixedRLXT_eq_paper_product`, `paperDelta_one_zero_neg`, `not_paperApproxInDomain_pos_id`, `paperApprox_last_term_out_of_domain`, `paperEq607_id_neg` |
| [`LaplaceAndSumudu.lean`](Papers/arxiv_1604_05184/LaplaceAndSumudu.lean) | Section 3: Laplace transform of $AR$/$AC$, Prabhakar identity, Wright series, Sumudu transform | `sumuduTransform`, `sumuduTransform_eq_inv_mul_realLaplaceTransform`, `realLaplaceTransform_eq_inv_mul_sumuduTransform`, `realLaplaceTransform_biOrderKernelBase_pos`, `realLaplaceTransform_biOrderKernelBase_le`, `sumuduTransform_biOrderKernelBase_pos`, `realLaplaceTransform_biOrderKernelBase_conv`, `sumuduTransform_biOrderKernelBase_conv`, `realLaplaceTransform_biOrderRL`, `realLaplaceTransform_biOrderRL_of_deriv`, `realLaplaceTransform_biOrderCaputo`, `realLaplaceTransform_biOrderCaputo_eq_RL_sub`, `sumuduTransform_biOrderRL`, `sumuduTransform_biOrderRL_of_deriv`, `sumuduTransform_biOrderCaputo`, `realLaplaceTransform_prabhakar_eq_gamma_case`, `realLaplaceTransform_mittagLeffler_kernel_single_order`, `wrightTerm`, `paperWrightTerm`, `not_summable_gamma_ratio_mul_pow`, `not_summable_wrightTerm`, `not_summable_paperLaplaceWright_eq242`, `not_summable_paperLaplaceWright_eq264`, `not_summable_paperSumudu_eq469`, `not_summable_sumuduSeries_correctedGamma`, `realLaplaceTransform_biOrderRL_one_ne_two`, `sumuduTransform_biOrderRL_one_ne_two`, `sumuduTransform_biOrderCaputo_const_ne_biOrderRL`, `not_sumuduTransform_biOrderRL_eq_paper_eq428`, `exists_nat_Gamma_mul_add_one_ne`, `paperSumudu_eq469_term_two_ne_corrected` |

## Building

```bash
lake build
```
