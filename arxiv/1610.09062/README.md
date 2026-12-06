# Formalization of arXiv:1610.09062

- **Title:** Isolated singularities of positive solutions for Choquard equations in sublinear case
- **Authors:** Huyuan Chen, Feng Zhou
- **Source:** [arXiv:1610.09062v1](https://arxiv.org/abs/1610.09062) (`math.AP`, 2016), compiled source file `sublinear_1_20161029_2_.tex` (lines 1–1184 up to `\end{document}`; trailing uncompiled lines 1185–1195 omitted).
- **Lean 4 Namespace:** `Papers.arxiv_1610_09062`
- **Module Root:** `Papers/arxiv_1610_09062/`

## Overview

This package formalizes the results of Huyuan Chen and Feng Zhou on isolated singularities of nonnegative solutions to the sublinear Choquard equation

$$-\Delta u + u = I_\alpha[u^p]\, u^q \quad \text{in } \mathbb{R}^N \setminus \{0\}, \qquad \lim_{|x| \to \infty} u(x) = 0,$$

with $N \ge 3$, $\alpha \in (0, N)$, $p > 0$, and $q \in (0, 1)$, where $I_\alpha[g](x) = \int_{\mathbb{R}^N} |x - y|^{\alpha - N} g(y)\,dy$ is the Riesz potential.

All formalizations operate on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin N)`, `Laplacian.laplacian`, `ContDiffOn`, `LocallyIntegrable`, `TauCeti.rieszPotential`, `TauCeti.newtonianKernel`, `TauCeti.heatKernel`, `HolderWith`, and `TestFunction`), together with self-contained Yukawa resolvent and elliptic maximum principle modules (`YukawaKernelHelpers.lean`, `FarYukawaKernelHelpers.lean`, `WholeSpaceResolvent.lean`). All theorems are proved under standard Lean axioms.

## Scope & Summary

- **Nonexistence (Section 2, Theorem 1.1):** In the sublinear nonexistence regime `(1 - α / N) * p + q < 1` and `p + q < 1 + α / (N - 2)` (Eq. (1.3)), every nonnegative classical punctured solution vanishing at infinity vanishes identically (`eq_zero_of_isClassicalPuncturedChoquardSol`), via the exterior polynomial lower bound (`exists_lower_bound_riesz_sublinear`, `exists_lower_bound_tauZero`), one-step exponent improvement (`exists_lower_bound_tauSeq_succ`), and exponent iteration (`tauSeq`). We also formalize the critical-hyperbola nonexistence boundary `(1 - α / N) * p + q = 1` (`eq_zero_of_critical_hyperbola`) and a concrete counterexample showing Theorem 1.3 fails along that boundary (`critical_hyperbola_counterexample_thm13`).
- **Classification of Singularities (Section 3.1, Theorem 1.2):** Formalizes the Yukawa fundamental solution `greenKernel` ($\Gamma_0$) and Green potential `greenPotential` ($\mathbb{G}$), proves the Brezis–Lions distributional Dirac theorem for $-\Delta u + u = f$ (`brezis_lions_dirac_of_punctured_sol`, Theorem 3.1), proves the exterior Riesz potential decay and local integrability lemma (`locallyIntegrable_and_bdd_far_nonlinearity`, Lemma 3.1), proves the $L^m \to L^\infty \to C^2(\mathbb{R}^N)$ removable-singularity bootstrap for $k = 0$ (`exists_classicalWholeSpace_of_dirac_zero`), proves the scale-invariant bound and sharp pole asymptotic $u(x)|x|^{N - 2} \to c_N k$ (`tendsto_norm_rpow_mul_of_isSubcriticalDiracRegime`), and establishes the full classification (`theorem_1_2_classification`, Theorem 1.2) together with a joint non-vacuity witness (`nonvacuous_theorem_1_2`).
- **Existence and Infinity Decay of Minimal Singular Solutions (Sections 3.2–3.3, Theorem 1.3):** Constructs the radial supersolution barriers (`exists_supersol_threshold_of_strictSubcritical`, Lemma 3.2), the monotone Picard iteration `minimalSingularSol` (`iterSeq_monotone_and_le_supersol`, `exists_minimal_singular_sol_of_strictSubcritical`), the exterior Riesz potential expansion (`rieszPotentialReal_sub_integral_norm_rpow_le`, Proposition 3.1), the Marcus–Véron exterior Helmholtz asymptotic (`tendsto_norm_rpow_mul_of_exterior_helmholtz`, Lemma 3.3), the fine decay asymptotic (`tendsto_norm_rpow_mul_of_strictSubcritical`), the main existence and decay theorem under the sharp strict condition `(1 - α / N) * p + q > 1` (`theorem_1_3_minimal_singular_sol`), a joint non-vacuity witness (`nonvacuous_strictSubcritical_and_theorem_1_3`), and formal counterexamples refuting the boundary `(1 - α / N) * p + q = 1` (`critical_hyperbola_counterexample_thm13`) and the literal asymptotic Eq. (1.12) (`theorem_1_3_erratum_1_8_counterexample`).

## Source Correspondence

| Compiled Source Item (`sublinear_1_20161029_2_.tex`) | Lean Declaration(s) in `Papers.arxiv_1610_09062` | Module |
| --- | --- | --- |
| Equations Eq. (1.1), Eq. (1.5), Eq. (1.9), Eq. (3.6) | `IsClassicalPuncturedChoquardSol`, `IsDistributionalDiracChoquardSol`, `IsClassicalWholeSpaceChoquardSol`, `IsClassicalPuncturedChoquardSupersol` | `Defs.lean` |
| Regimes Eqs. (1.3), (1.4), (1.7), (1.8), (1.11), (1.13) | `IsSublinearNonexistRegime`, `IsSingularClassifRegime`, `IsSupercriticalDiracRegime`, `IsSubcriticalDiracRegime`, `IsStrictSubcriticalExistRegime`, `IsInconsistentDecayRegime` | `Defs.lean` |
| Lines 396–397 (`α ∈ (0, 2]` regime equivalence) | `isSublinearNonexistRegime_iff_of_le_two`, `isSingularClassifRegime_iff_of_le_two` | `Defs.lean` |
| Lemma 2.1 (Eqs. (2.1), (2.2), (2.3), (2.5)) | `tauZero`, `tauSeq`, `tauSeq_succ_sub_tauSeq`, `strictMono_tauSeq`, `exists_tauSeq_ge_neg_div`, `exists_pos_tauSeq_crossing_of_tauZero_lt`, `tauSeq_crossing_counterexample` | `Defs.lean` |
| Proposition 2.1, Remark 2.1 | `pos_of_isClassicalPuncturedChoquardSol`, `exists_lower_bound_riesz_sublinear`, `exists_lower_bound_tauZero` | `Nonexistence.lean` |
| Proposition 2.2 | `exists_lower_bound_tauSeq_succ` | `Nonexistence.lean` |
| Theorem 1.1 | `eq_zero_of_isClassicalPuncturedChoquardSol` | `Nonexistence.lean` |
| Theorem 3.1 (Section 3.1, Brezis–Lions) | `brezis_lions_dirac_of_punctured_sol` | `BrezisLionsGreen.lean` |
| Lemma 3.1 (Section 3.1, Eq. (3.3)) | `locallyIntegrable_and_bdd_far_nonlinearity`, `locallyIntegrable_and_bdd_far_nonlinearity_of_integrable` | `SingularityClassification.lean` |
| Theorem 1.2 (Eqs. (1.4), (1.5), (1.7)–(1.10)) | `eq_of_isDistributionalDiracChoquardSol`, `exists_distributionalDirac_of_isClassicalPuncturedChoquardSol`, `dirac_eq_zero_of_isSupercriticalDiracRegime`, `exists_classicalWholeSpace_of_dirac_zero`, `tendsto_norm_rpow_mul_of_isSubcriticalDiracRegime`, `theorem_1_2_classification` | `Bootstrap.lean`, `ClassificationTheorems.lean` |
| Barrier profiles (Eqs. (3.4), (3.5)) and Lemma 3.2 (Section 3.2) | `auxPhi`, `auxVarphi`, `supersolProfile`, `exists_supersol_linear_combo`, `exists_supersol_threshold_of_strictSubcritical` | `Supersolution.lean` |
| Iteration (Eqs. (3.10), (3.11)) and minimal solution existence (Section 3.2) | `iterSeq`, `minimalSingularSol`, `iterSeq_monotone_and_le_supersol`, `minimalSingularSol_le_of_distributional`, `exists_minimal_singular_sol_of_strictSubcritical` | `Existence.lean`, `MinimalSolution.lean` |
| Proposition 3.1 (Section 3.3, Eqs. (3.15), (3.16)) | `rieszPotentialReal_sub_integral_norm_rpow_le` | `DecayHelpers.lean` |
| Lemma 3.3 (Section 3.3, Marcus–Véron [MV, Lemma 6.7]) | `tendsto_norm_rpow_mul_of_exterior_helmholtz` | `DecayHelpers.lean` |
| Theorem 1.3 (Sections 3.2–3.3, Eqs. (1.11)–(1.14)) | `tendsto_norm_rpow_mul_of_strictSubcritical`, `theorem_1_3_minimal_singular_sol`, `eq_zero_of_critical_hyperbola`, `critical_hyperbola_counterexample_thm13`, `theorem_1_3_erratum_1_8_counterexample` | `Nonexistence.lean`, `Decay.lean` |

## Formalization Notes

1. **Lemma 2.1 (Eq. (2.3), `sublinear_1_20161029_2_.tex:421-428`, `arXiv:1610.09062v1`):** The lemma asserts the existence of $j_0 \in \mathbb{N}$ (used with $j_0 > 0$ at line 453) satisfying $\tau_{j_0 - 1} < -\alpha / p \le \tau_{j_0}$. When $-\alpha / p \le \tau_0$, strict monotonicity gives $\tau_j \ge \tau_0 \ge -\alpha / p$ for all $j \ge 0$, so no crossing index $j_0$ exists (`tauSeq_crossing_counterexample` at $N = 3, \alpha = 2, p = 1/10, q = 1/2$). Under the additional hypothesis $\tau_0 < -\alpha / p$, the positive crossing index exists (`exists_pos_tauSeq_crossing_of_tauZero_lt`); unconditionally under Eq. (1.3), there exists $j \in \mathbb{N}$ with $-\alpha / p \le \tau_j$ (`exists_tauSeq_ge_neg_div`), which suffices for Theorem 1.1.
2. **Propositions 2.1 and 2.2 (`sublinear_1_20161029_2_.tex:524-528, 608-620`, `arXiv:1610.09062v1`):** The comparison steps assert that $t \mapsto A t^q - t$ is decreasing on $(0, (A q)^{1 / (1 - q)})$ whereas for $q \in (0, 1)$ its derivative $A q t^{q - 1} - 1$ is strictly positive there, and line 609 writes $|\tau_j(\tau_j + N - 2)|$ instead of $|\tau_{j+1}(\tau_{j+1} + N - 2)|$. Passing to $w = u^{1 - q}$ yields the linear Helmholtz inequality $-\Delta w + (1 - q)w \ge (1 - q)I_\alpha[u^p]$ (`rieszPotential_le_helmholtz_rpow_one_sub`), giving direct proofs of `exists_lower_bound_tauZero` and `exists_lower_bound_tauSeq_succ` without sublevel smoothness assumptions.
3. **Theorem 1.3 on the critical hyperbola `(1 - α / N) * p + q = 1` of Eq. (1.4) (`sublinear_1_20161029_2_.tex:333`, `arXiv:1610.09062v1`):** The stated parameter hypothesis `(p, q) ∈ (0, N / (N - 2)) × (0, 1)` with Eq. (1.4) and `p + q < (N + α) / (N - 2)` includes the boundary hyperbola `(1 - α / N) * p + q = 1`. Iterated logarithmic lower bounds force blowup along this boundary, proving nonexistence (`Papers.arxiv_1610_09062.eq_zero_of_critical_hyperbola`) and yielding a concrete counterexample at $N = 3, \alpha = 3/2, p = 2/3, q = 2/3$ (`Papers.arxiv_1610_09062.critical_hyperbola_counterexample_thm13`). Existence holds under the strict inequality `(1 - α / N) * p + q > 1` (`IsStrictSubcriticalExistRegime`).
4. **Empty decay sub-case Eq. (1.13) and upper-bound constant in Eqs. (1.14) and (3.12) of Theorem 1.3 (`sublinear_1_20161029_2_.tex:347-352, 945-950`, `arXiv:1610.09062v1`):** Whenever $N \ge 3$, $\alpha > 0$, and $p < N / (N - 2)$, the condition $1 + \alpha / (N - 2) \le p + q$ implies $1 < (1 - \alpha / N)p + q$ (`one_lt_one_sub_div_mul_add_of_add_le`), so Eq. (1.13) is empty (`not_regime19_of_lt_critical`). Moreover, the upper bound constant $k$ in Eqs. (1.14) and (3.12) omits a structural factor depending on $N, \alpha, p, q$ (captured by `C_w * k` in `theorem_1_3_minimal_singular_sol`).
5. **Lemma 3.2 and Eq. (3.4) (`sublinear_1_20161029_2_.tex:733-755, 835-843`, `arXiv:1610.09062v1`):** In $-\Delta (r^{2 - N} e^{-r^2 / (2 N)})$, the radial Laplacian yields $((N - 4) / N) r^{2 - N} e^{-r^2 / (2 N)}$, so the literal constant $\frac{1}{2}$ in Eq. (3.4) fails near $r = 0$ when $N \ge 9$ and $\tau \in (4 - N, 0)$. Using coercivity constant $2 / N$ instead of $\frac{1}{2}$ in `exists_supersol_linear_combo` establishes Lemma 3.2 (`exists_supersol_threshold_of_strictSubcritical`) on the full stated interval $\tau \in (2 - N, \min\{0, 2 + \alpha - (N - 2)(p + q)\})$ for every $N \ge 3$. Also, line 838 (Eq. (3.9)) writes $\tau_0 \le -\alpha / (p + q - 1)$, which is unnecessary because $(1 - \alpha / N)p + q > 1$ already implies $\tau_0 p < -N$.
6. **Theorem 1.3, literal asymptotic Eq. (1.12) (`sublinear_1_20161029_2_.tex:343-345, 1060-1063`, `arXiv:1610.09062v1`):** Equation (1.12) writes `‖u_k‖_{L^1}^{p / (1 - q)}` instead of `‖u_k^p‖_{L^1}^{1 / (1 - q)}`, and lines 1060 and 1063 write $|x|^{N - \alpha}$ instead of $|x|^{(N - \alpha) / (1 - q)}$. Both literal formulas are refuted at $N = 3, \alpha = 2, p = 2, q = 1/2$ in `Papers.arxiv_1610_09062.theorem_1_3_erratum_1_8_counterexample`, while the repaired asymptotic is proved in `theorem_1_3_minimal_singular_sol`.

## Source & Attribution

- **Title:** Isolated singularities of positive solutions for Choquard equations in sublinear case
- **Authors:** Huyuan Chen, Feng Zhou
- **Original copyright:** Copyright © 2016 the author(s)
- **Source:** [https://arxiv.org/abs/1610.09062](https://arxiv.org/abs/1610.09062) (`arXiv:1610.09062v1`)
- **License:** CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer:** As provided under Section 5 of the CC BY 4.0 license, the original work is offered as-is and without warranties of any kind.
- **Adaptation notice:** This directory is an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original authors is implied.
