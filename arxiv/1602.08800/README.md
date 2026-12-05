# Formalization of `arXiv:1602.08800v1`

Lean 4 formalization of Vitaly Bulgakov, *Iterative Aggregation Method for Solving Principal Component Analysis Problems* (`arXiv:1602.08800v1`, `aggregation_pca.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the `Papers.arxiv_1602_08800` namespace.

## Formalization Notes

Source inspected: Vitaly Bulgakov, *Iterative Aggregation Method for Solving Principal Component Analysis Problems*, `aggregation_pca.tex` (`arXiv:1602.08800v1`, compiled text before `\end{document}`). All equation numbers below follow the compiled LaTeX numbering (`Eq. (1)`–`Eq. (13)`).

### 1. Closed-form step parameter formula in Section 4, `Eq. (12)–(13)`

#### Source location and statement

In Section 4 of `aggregation_pca.tex`, for the boosted iterate
$$\tilde{u}(\alpha) = \frac{Bu}{\|Bu\|}, \qquad Bu = Au + \alpha Fu, \qquad F = PAP,$$
compiled `Eq. (12)` (TeX equation label `11`) introduces the normalized residual objective
$$\Phi(\tilde{u}(\alpha)) = \|A\tilde{u}(\alpha) - \lambda \tilde{u}(\alpha)\|$$
and states the minimization condition `dΦ / dα = 0`, noting:
*"This equation leads to the quadratic equation for $\alpha$. Omitting indexes and skipping details we arrive at the following expression for $\alpha$"*, followed by compiled `Eq. (13)` (TeX equation label `12`):
$$\alpha = -\frac{(A^2 u, AFu) - 2\lambda (A^2 u, Fu) + \lambda^2 (Au, Fu)}{(Au, AFu) - 2\lambda (Au, Fu) + \lambda^2 (Fu, Fu)}.$$

#### Note

For symmetric $A$, let $a = Au$, $b = Fu$, $r_a = (A - \lambda I)a$, and $r_b = (A - \lambda I)b$:

1. **Normalized criticality condition (`Eq. (12)`)**: Differentiating $\Phi(\tilde{u}(\alpha))^2 = \|r_a + \alpha r_b\|^2 / \|a + \alpha b\|^2$ with respect to $\alpha$ (where $a + \alpha b \neq 0$) gives
   $$\frac{d}{d\alpha}\bigl(\Phi(\tilde{u}(\alpha))^2\bigr) = \frac{2\bigl(C_2 \alpha^2 + C_1 \alpha + C_0\bigr)}{\|a + \alpha b\|^4},$$
   with $C_2 = \|r_b\|^2 \langle a, b \rangle - \langle r_a, r_b \rangle \|b\|^2$, $C_1 = \|r_b\|^2 \|a\|^2 - \|r_a\|^2 \|b\|^2$, and $C_0 = \langle r_a, r_b \rangle \|a\|^2 - \|r_a\|^2 \langle a, b \rangle$ (`quadCritPoly` and `deriv_residualPhiSq_boosted_eq_zero_iff` in [`AggregatedIteration.lean`](Papers/arxiv_1602_08800/AggregatedIteration.lean)). Thus exact criticality of $\Phi$ is governed by a genuine quadratic equation, not the single rational expression in `Eq. (13)`.
2. **Comparison with the unnormalized residual minimizer**: Even if normalization is omitted and one instead minimizes the quadratic unnormalized objective $\|(A - \lambda I)(Au + \alpha Fu)\|^2 = \|r_a + \alpha r_b\|^2$, the unique global minimizer (for $r_b \neq 0$) is
   $$\alpha_{\mathrm{unnorm}}^* = -\frac{\langle r_a, r_b \rangle}{\|r_b\|^2} = -\frac{(A^2 u, AFu) - \lambda(A^2 u, Fu) - \lambda(Au, AFu) + \lambda^2 (Au, Fu)}{(AFu, AFu) - 2\lambda (AFu, Fu) + \lambda^2 (Fu, Fu)}$$
   (`unnormResidualAlphaOpt` and `unnormResidual_min`). For symmetric $A$, $(A^2 u, Fu) = (Au, AFu)$, so the numerator of `Eq. (13)` matches $\langle r_a, r_b \rangle$ (`paperEq12Num_eq_inner_residual`, where the Lean identifier prefix `paperEq12` derives from the source TeX equation label `12`), whereas the denominator of `Eq. (13)` replaces $AFu$ in the first slot of $(AFu, AFu) - 2\lambda(AFu, Fu)$ by $Au$, differing from $\|r_b\|^2$ by $\langle a - A b,\, A b - 2\lambda b\rangle$ (`paperEq12Den_sub_norm_sq_residual`).
3. As a result, `Eq. (13)` in general neither solves `dΦ/dα = 0` (`Eq. (12)`) nor minimizes either the normalized objective $\Phi(\tilde{u}(\alpha))$ or the unnormalized residual $\|(A - \lambda I)(Au + \alpha Fu)\|$.

#### Verified Lean counterexample (`erratum_eq12_not_minimizer`)

In [`AggregatedIteration.lean`](Papers/arxiv_1602_08800/AggregatedIteration.lean), `erratum_eq12_not_minimizer` (named after the source TeX equation label `12` for compiled `Eq. (13)`) verifies the discrepancy on a concrete object satisfying every standing and local assumption of `arXiv:1602.08800v1`:

- Centered $2 \times 4$ data matrix $X = \begin{pmatrix} 3 & 1 & -2 & -2 \\ 1 & -1 & 0 & 0 \end{pmatrix}$ (`IsCenteredData X`),
- Cluster partition $K_0 = \{0, 1\}$, $K_1 = \{2, 3\}$ (`ProbabilityTheory.IsClusterPartition`),
- Strictly positive-definite covariance matrix $A = X X^T = \begin{pmatrix} 18 & 2 \\ 2 & 2 \end{pmatrix}$ (`A.PosDef`),
- Aggregated covariance matrix $A_0 = X_0 X_0^T = \mathrm{diag}(8, 0)$ with top unit eigenpair $(8, q)$ where $q = (1, 0)$ and $P = q q^T$,
- Unit iterate $u = (4/5, 3/5)$ ($\|u\| = 1$) and Rayleigh quotient $\lambda = (Au, u)/(u, u) = 354 / 25$.

On these data, the denominator of `Eq. (13)` is strictly positive ($614674944 / 15625$) and `Eq. (13)` gives $\alpha_{13} = -7387 / 82088$, for which:
- $\Phi(\tilde{u}(1)) < \Phi(\tilde{u}(\alpha_{13}))$ and $\Phi(\tilde{u}(0)) < \Phi(\tilde{u}(\alpha_{13}))$ (not a minimizer of $\Phi$),
- $\left.\frac{d}{d\alpha} \Phi(\tilde{u}(\alpha))^2\right|_{\alpha = \alpha_{13}} \neq 0$ (not a critical point of `Eq. (12)`), and
- $\|A(Bu(-1)) - \lambda Bu(-1)\| < \|A(Bu(\alpha_{13})) - \lambda Bu(\alpha_{13})\|$ (not a minimizer of the unnormalized residual).

#### Repaired formalization

[`AggregatedIteration.lean`](Papers/arxiv_1602_08800/AggregatedIteration.lean) proves:
- Exact differentiability and necessary quadratic criticality `quadCritPoly a b ra rb α₀ = 0` for `Eq. (12)` (`hasDerivAt_residualPhiSq_boosted`, `deriv_residualPhiSq_boosted_eq_zero_iff`, `quadCritPoly_eq_zero_of_isLocalMin_residualPhi`, `quadCritPoly_eq_zero_of_isMin_residualPhi`); and
- Exact global optimality of `unnormResidualAlphaOpt` for the unnormalized residual (`unnormResidual_sq_sub_min`, `unnormResidual_min`).

### 2. Summation-index notation in Section 4, `Eq. (8)`

In Section 4 of `aggregation_pca.tex`, compiled `Eq. (8)` (TeX equation label `7.1`) displays $A^k u = \sum_k c_i \lambda_i^k \phi_i$ with summation index $k$ rather than $i$. In [`PowerIteration.lean`](Papers/arxiv_1602_08800/PowerIteration.lean), `pow_toEuclideanLin_eq_sum_eigenbasis` formalizes the intended sum over the eigenbasis index $i$, $A^k u = \sum_i c_i \lambda_i^k \phi_i$.

## Source & Attribution

- **Title**: *Iterative Aggregation Method for Solving Principal Component Analysis Problems*
- **Author(s)**: Vitaly Bulgakov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1602.08800 (`arXiv:1602.08800v1`, submitted 2016-02-29); arXiv math.NA (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Exact Caveats

- **Formalized scope**: All mathematical definitions, identities, operator/spectral inequalities, iterative schemes, convergence bounds, and error metrics in Sections 2–5 (compiled `Eq. (1)–(13)`, `Error₁`, and `Error₂`) of `arXiv:1602.08800v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or open conjectures.
- **Empirical experiments & benchmark figures**: The preprint's R-language runs on the 16,058 × 2,014 *Cardiovascular Diseases Abstracts* corpus and the 13,511 × 1,171 *talk politics* newsgroup corpus (`Figures 1–5`) are empirical experiments whose raw text datasets and R code are not included in the arXiv source archive (which bundles `aggregation_pca.tex` together with the five rendered `.jpeg` figure plots). In place of those empirical corpora, every mathematical theorem is paired with concrete exact rational `Fin 2 × Fin 4` benchmark witnesses demonstrating nontrivial rank reduction, strict Rayleigh increase, aggregated boost angle decrease, and convergence error behavior.
- **Statement discrepancy in `Eq. (12)–(13)`**: The rational formula stated in compiled `Eq. (13)` (TeX equation label `12`) neither solves the quadratic criticality condition of compiled `Eq. (12)` (TeX equation label `11`) nor minimizes either the normalized residual `Φ` or the unnormalized residual `‖A(A u + α F u) - λ(A u + α F u)‖`. Both the sharp quadratic criticality condition (`quadCritPoly`) and the exact global minimizer of the unnormalized residual (`unnormResidualAlphaOpt`) are proved in Lean, alongside the concrete counterexample [`erratum_eq12_not_minimizer`](Papers/arxiv_1602_08800/AggregatedIteration.lean). See `## Formalization Notes`.

## Section-to-Module Map

| Preprint Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`Eq. (1)–(2)`): PCA formulation & Eckart–Young | [`CovarianceAndAggregation.lean`](Papers/arxiv_1602_08800/CovarianceAndAggregation.lean) | `IsCenteredData`, `covMatrix`, `covMatrix_eq_card_smul_sampleCovariance`, `eigenvalues₀_covMatrix_eq_sq_singularValues`, `IsEigenpair`, `eckart_young_pca_optimality` |
| Section 3 (`Eq. (3)–(6)`): Cluster aggregation & spectral comparison | [`CovarianceAndAggregation.lean`](Papers/arxiv_1602_08800/CovarianceAndAggregation.lean) | `clusterCentroid`, `aggregatorMatrix`, `aggDataMatrix`, `aggCovMatrix`, `aggCovMatrix_le_covMatrix`, `eigenvalues₀_aggCovMatrix_le`, `trace_aggCovMatrix_add_partitionWCSS_le_trace_covMatrix`, `sum_sq_eigenvalues₀_covMatrix_sub_aggCovMatrix_le`, `clusterAggregation_fin2_fin4_witness` |
| Section 4 (`Eq. (7)–(9)`): Power/subspace iteration, power expansion & rank-1 projectors | [`PowerIteration.lean`](Papers/arxiv_1602_08800/PowerIteration.lean) | `rayleighApprox`, `normalizeVec`, `subspaceIterStep`, `subspaceIter`, `orthonormal_subspaceIterStep`, `pow_toEuclideanLin_eq_sum_eigenbasis`, `rayleighApprox_pow_mono`, `rayleighApprox_pow_geometric_bound`, `sin_vecAngle_pow_le`, `tendsto_rayleighApprox_pow`, `rankOneProjector`, `powerIteration_finTwo_witness`, `subspaceIter_finTwo_witness` |
| Section 4 (`Eq. (10)–(13)`): Aggregated subspace step, eigenbasis boost & step-size optimality | [`AggregatedIteration.lean`](Papers/arxiv_1602_08800/AggregatedIteration.lean) | `aggFilterMatrix`, `boostedVec`, `aggSubspaceStep`, `aggSubspaceIter`, `boostedVec_eigenbasis_decomp`, `sin_vecAngle_boostedVec_eigenbasis_le`, `tendsto_sin_vecAngle_boostedVec_atTop`, `residualPhi`, `quadCritPoly`, `hasDerivAt_residualPhiSq_boosted`, `deriv_residualPhiSq_boosted_eq_zero_iff`, `quadCritPoly_eq_zero_of_isLocalMin_residualPhi`, `unnormResidualAlphaOpt`, `unnormResidual_min`, `paperEq12Alpha`, `erratum_eq12_not_minimizer`, `aggSubspaceStep_diag_witness` |
| Section 5 (`Error₁`, `Error₂`): Frobenius convergence metrics & end-to-end PCA convergence | [`ConvergenceErrors.lean`](Papers/arxiv_1602_08800/ConvergenceErrors.lean) | `approxBasisMatrix`, `approxEigenDiag`, `rayleighEigenDiag`, `eigenvalueRelError`, `tendsto_eigenvalueRelError_zero`, `residualFrobError`, `rayleighResidualFrobError`, `residualFrobError_sq_eq_sum`, `rayleighResidualFrobError_le_residualFrobError`, `sin_vecAngle_le_residualFrobError_div_eigengap`, `norm_ritzMatrix_sub_approxEigenDiag_le`, `sum_sq_eigenvalues₀_ritzMatrix_sub_le`, `tendsto_errors_powerIteration`, `convergenceErrors_finTwo_witness` |
