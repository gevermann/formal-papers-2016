# Bounds on the Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials

Lean 4 formalization of `arXiv:1603.00857v1` (`https://arxiv.org/abs/1603.00857v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1603_00857`.

## Formalization Notes

The notes below record statement discrepancies and proof-level formalization notes encountered while
formalizing L. Chiarini and L. Cioletti, *"Bounds on the Quenched Pressure and Main Eigenvalue of
the Ruelle Operator for Brownian Type Potentials"*, `arXiv:1603.00857v1`
(`ruellebrownian.tex`).

### 1. Statement Discrepancy: Missing Branches $a = 2, \dots, m - 1$ in Section 7 (`ll. 1015–1031`)

- **Source location (`arXiv:1603.00857v1`)**: Section 7 (*Concluding Remarks*, `ruellebrownian.tex` ll. 1010–1031).
- **Source formulas**: For the $m$-ary shift space $\Omega_m = \{0, \dots, m - 1\}^{\mathbb{N}}$ (`m ≥ 2`) with coding map $t_m(x) = \sum_{n \ge 1} m^{-n} x_n$, lines 1015–1021 write the $m$-ary stochastic functional equation as
  $$\exp(B_{t/m}) X_{t/m} + \exp(B_{1/m + t/m}) X_{1/m + t/m} = \lambda_B X_t,$$
  and lines 1024–1031 evaluate at $t = 0$ to write
  $$\lambda_B = 1 + \exp(B_{1/m}) \lim_{n \to \infty} \frac{\mathscr{L}^n_{B_{t(\cdot)}}(1)(1, 0, 0, \dots)}{\mathscr{L}^n_{B_{t(\cdot)}}(1)(0, 0, 0, \dots)}.$$
- **Mathematical analysis**: On $\Omega_m$, the Ruelle transfer operator sums over all $m$ preimage branches $a \in \{0, 1, \dots, m - 1\}$ with $t_m(ax) = a/m + t_m(x)/m$. Pullback by $\Theta_m^{-1}$ therefore yields the $m$-term sum
  $$\sum_{a=0}^{m-1} \exp(B_{a/m + t/m}) X_{a/m + t/m} = \lambda_B X_t,$$
  and setting $t = 0$ (using $B_0 = 0$ a.s.) yields
  $$\lambda_B = 1 + \sum_{a=1}^{m-1} \exp(B_{a/m}) \frac{X_{a/m}}{X_0} = 1 + \sum_{a=1}^{m-1} \exp(B_{a/m}) \lim_{n \to \infty} \frac{\mathscr{L}^n_{B_{t_m(\cdot)}}(1)(a, 0, 0, \dots)}{\mathscr{L}^n_{B_{t_m(\cdot)}}(1)(0, 0, 0, \dots)}.$$
  When $m = 2$, this agrees with Section 4 (Eq. (3)), whereas for $m \ge 3$ each omitted branch $a \in \{2, \dots, m - 1\}$ contributes a strictly positive term $\exp(B_{a/m}) X_{a/m} > 0$ almost surely.
- **Formalization and compiling counterexamples**:
  - Repaired $m$-ary statements: `Papers.arxiv_1603_00857.ae_stochasticFunctionalEq_brownianPotential`, `Papers.arxiv_1603_00857.ae_brownianSpectralRadius_ratio_eq`, and `Papers.arxiv_1603_00857.ae_brownianSpectralRadius_limit_quotient_eq` in `Papers/arxiv_1603_00857/BrownianFunctionalEq.lean`.
  - Compiling $m = 3$ counterexamples on standard Brownian motion (`gluedWienerProcess` on `stdWienerInfinitePi`): `Papers.arxiv_1603_00857.sec7_twoTermFunctionalEq_false_for_three` and `Papers.arxiv_1603_00857.sec7_twoTermRatio_false_for_three` in `Papers/arxiv_1603_00857/BrownianFunctionalEq.lean`.

### 2. Minor Proof-Level Typographical Notes (All Theorem Statements Unchanged)

- **Section 2, proof of Proposition 2 (`ruellebrownian.tex` ll. 407–408, `arXiv:1603.00857v1`)**: Under the 1-based shift metric $d(x, y) = 2^{-N}$ where $N = \inf \{n \ge 1 : x_n \neq y_n\}$ (`ll. 123–125, 407–408`), two sequences differing first at coordinate $N = 1$ (such as $0^\infty$ and $1^\infty$) satisfy $|t(x) - t(y)| = 1$ and $d(x, y) = 1/2$, so the Lipschitz inequality is $|t(x) - t(y)| \le 2\,d(x, y)$ (`abs_baseExpandVal_sub_le_two_mul_shiftDist` in `BaseExpansionAndAmbiguity.lean`) rather than $|t(x) - t(y)| \le d(x, y)$. Absorbing the constant factor $2^\gamma$ into the random Hölder constant leaves Proposition 2 unchanged.
- **Section 3, proof of continuity of $\Theta(F)$ (`ruellebrownian.tex` l. 618, `arXiv:1603.00857v1`)**: Line 618 writes $d(z, x) \le 2^{n+1}$ as a typographical slip for $d(z, x) \le 2^{-(n+2)}$ (agreement on the first $n + 1$ coordinates so that $t(z) \le t(x)$); see `baseExpand_le_of_cylinder_lowerLift` and `eventually_baseExpand_le_of_mem_ambiguitySet` in `BaseExpansionAndAmbiguity.lean`. The statement of Proposition 3 (`continuous_thetaFun`) is unaffected.

## Source & Attribution

- **Title**: *Bounds on the Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials*
- **Author(s)**: Leandro Chiarini, Leandro Cioletti
- **Copyright**: Copyright © 2016 L. Chiarini, L. Cioletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.00857v1 (`arXiv:1603.00857v1`); arXiv math.DS (submitted 2016-03-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1603.00857v1` (`ruellebrownian.tex`, Sections 1–7).
- **Generality**: Every section is formalized both in full generality for the $m$-ary one-sided full shift $\Omega_m = \{0, \dots, m - 1\}^{\mathbb{N}}$ (`m ≥ 2`, Section 7) and specialized to the binary shift $\Omega = \{0, 1\}^{\mathbb{N}}$ (`m = 2`, Sections 1–6). Measurability results are established as `AEMeasurable` on arbitrary probability spaces and as `Measurable` under `[P.IsComplete]`, while almost-sure regularity, stochastic functional equations, expectation bounds, and quenched pressure bounds hold for any `ProbabilityTheory.IsBrownianReal B P` without completeness assumptions.
- **Statement discrepancy note**: Section 7 (`ruellebrownian.tex` ll. 1015–1031) displays only the two $a = 0, 1$ summands in the $m$-ary stochastic functional equation and $t = 0$ eigenvalue quotient formula; `BrownianFunctionalEq.lean` proves the full $m$-branch formulas alongside compiling $m = 3$ counterexamples (`sec7_twoTermFunctionalEq_false_for_three`, `sec7_twoTermRatio_false_for_three`). See `## Formalization Notes` for details.

## Module Overview

| Module | Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1603_00857/ShiftMetricAndHolder.lean` | Sec. 1, 7 | Symbolic shift space `ShiftSpace m` (`Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin m))`), shift metric $d(x, y) = 2^{-N}$, countable dense sequence, and Banach space `HolderContinuous m γ 𝕜` ($C^\gamma(\Omega_m, \mathbb{K})$). |
| `Papers/arxiv_1603_00857/ShiftMetricAndRPF.lean` | Sec. 1, 7 | Ruelle transfer operators `ruelleOp`, `ruelleOpC`, `ruelleOpH`, `ruelleOpHC`, random potential definitions (Definition 1), Theorem A (`ruellePerronFrobenius_holder`) including complex spectral gap and uniform convergence, and Gelfand radius identification. |
| `Papers/arxiv_1603_00857/BaseExpansionAndAmbiguity.lean` | Sec. 2, 3, 4, 7 | Base-$m$ expansion $t_m : \Omega_m \to [0, 1]$ (`baseExpand`), lexicographic strict total order `lexLt`, ambiguity set $\mathscr{D}_m = \{s \in [0, 1] : \# t_m^{-1}(s) = 2\}$ (`ambiguitySet`), exact fiber dichotomy, and canonical lifts `lowerLift` / `upperLift`. |
| `Papers/arxiv_1603_00857/DyadicSkorokhodIsometry.lean` | Sec. 3, 7 | Closed Skorokhod subspace $\mathscr{D}_m[0, 1]$ (`SkorokhodAmbiguity` over `ProbabilityTheory.SkorokhodD01`), continuity of $\Theta_m$ (Proposition 3, `continuous_thetaFun`), linear isometric isomorphism $\Theta_m : \mathscr{D}_m[0, 1] \simeq_{\mathrm{li}} C(\Omega_m, \mathbb{R})$ (Theorem 1, `thetaLinearIsometryEquiv`), and Wiener-space isometry $W[0, 1] \simeq_{\mathrm{li}} W_m(\Omega_m)$ (Remark 1, `wienerLinearIsometryEquiv`). |
| `Papers/arxiv_1603_00857/DualRuelleAndMeasurability.lean` | Sec. 2, 7 | Measurability of the random spectral radius `spectralRadiusOfCont` via Gelfand's formula, Riesz–Markov dual Ruelle operator `ruelleDualOp` (Eq. (2)), Tychonoff–Schauder existence of dual eigenprobabilities (`exists_dualEigenmeasure_of_continuous`), eigenvalue identification with the spectral radius (`dualEigenvalue_eq_gelfandRadius_of_continuous`), and canonical eigenfunction limit `eigenfunctionLimit`. |
| `Papers/arxiv_1603_00857/BrownianPotentialRPF.lean` | Sec. 2, 7 | Brownian potential $x \mapsto B_{t_m(x)}$ (`brownianPotential`), measurable continuous modification (`exists_measurable_continuous_brownianModification`), Proposition 1 (`measurable_brownianSpectralRadius`), Proposition 2 (`ae_isHolderOnShift_brownianPotential`, `ae_brownianEigenpair_of_lt_half`, `measurable_brownianEigenfunction`), and absence of phase transition (Definition 2, Corollary 1, `doesNotPresentPhaseTransition_brownianPotential`). |
| `Papers/arxiv_1603_00857/BrownianFunctionalEq.lean` | Sec. 4, 7 | Skorokhod-pullback eigenprocess $X_s = \Theta_m^{-1}(h_B)(s)$ (`eigenProcess`), $m$-ary and binary stochastic functional equations (`ae_stochasticFunctionalEq_brownianPotential`, `ae_binaryStochasticFunctionalEq`), main eigenvalue ratio and limit-quotient formulas (Eq. (3), `ae_binaryBrownianSpectralRadius_ratio_eq`, `ae_binaryBrownianSpectralRadius_limit_quotient_eq`), and $m = 3$ counterexamples to the two-term truncation in Section 7. |
| `Papers/arxiv_1603_00857/ExpectedEigenvalueAndPressure.lean` | Sec. 5, 6, 7 | Reflection-principle bounds on $\mathbb{E}[\lambda_B]$ (Theorem 2, `integrable_brownianSpectralRadius`, `expected_brownianSpectralRadius_bounds`, `expected_binaryBrownianSpectralRadius_bounds`), almost-sure variational and transfer-operator pressure identities (`ae_log_brownianSpectralRadius_eq_pressure`, `ae_tendsto_inv_mul_log_ruelleOp_iterate`), quenched topological pressure `quenchedPressure` and Jensen bounds (`quenchedPressure_bounds`, `binaryQuenchedPressure_bounds`), and concrete witness `exists_gluedWiener_brownianRuelle_witness` on `(gluedWienerProcess, stdWienerInfinitePi)`. |
