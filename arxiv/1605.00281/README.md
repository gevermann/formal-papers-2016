# Generalized Zernike Polynomials: Integral Representation and Cauchy Transform (`arXiv:1605.00281v1`)

Lean 4 formalization of A. El Hamyani, A. Ghanmi, and A. Intissar, *"Generalized Zernike polynomials: Integral representation and Cauchy transform"* (`arXiv:1605.00281v1`).

## Formalization Notes

**Source**: A. El Hamyani, A. Ghanmi, and A. Intissar, *"Generalized Zernike polynomials: Integral representation and Cauchy transform"*, `arXiv:1605.00281v1` (`main.tex`).

The notes below record two statement discrepancies encountered while formalizing `arXiv:1605.00281v1` in Lean 4, together with machine-checked counterexamples on canonical carriers satisfying all standing assumptions of the paper and the corresponding sharp amended theorems.

---

### 1. Polar Jacobi Prefactor for $m > n$ (Section 3, Eq. (6))

* **Source location**: `main.tex`, Section 3, Eq. (6), lines 187–190 (`arXiv:1605.00281v1`).
* **Printed statement**:
  $$\mathcal{Z}_{m,n}^\gamma(z,\bar z) = (-1)^m (m \wedge n)! (\gamma + m + 1)_n |z|^{|m - n|} e^{i[(n - m)\arg z]} P_{m \wedge n}^{(|m - n|, \gamma)}(1 - 2|z|^2).$$
* **Mathematical analysis**:
  Under the Rodrigues definition (`main.tex`, Section 1, Eq. (1)) and explicit monomial sum (`main.tex`, lines 167–170), the coefficient of the radial Jacobi polynomial $P_{\min(m,n)}^{(|m-n|,\gamma)}(1 - 2|z|^2)$ is symmetric in $(m, n)$:
  $$(-1)^{\min(m,n)} (\min(m,n))! (\gamma + \min(m,n) + 1)_{\max(m,n)} = \frac{(-1)^{\min(m,n)} (\min(m,n))! (\gamma + 1)_{m+n}}{(\gamma + 1)_{\min(m,n)}}.$$
  When $m \le n$, $\min(m,n) = m$ and $\max(m,n) = n$, so the printed prefactor $(-1)^m (m \wedge n)! (\gamma + m + 1)_n$ agrees identically with $\mathcal{Z}_{m,n}^\gamma(z, \bar z)$. When $m > n$, however, $(-1)^m$ has exponent $m$ instead of $n$, and $(\gamma + m + 1)_n$ has length $n$ starting at $\gamma + m + 1$ rather than length $m$ starting at $\gamma + n + 1$.
* **Lean counterexample (`Papers/arxiv_1605_00281/IntegralRepresentation.lean`)**:
  At $\gamma = 1 > -1$, $m = 2$, $n = 1$, and interior point $z = 1/2 \in D$:
  * `Papers.arxiv_1605_00281.Complex.zernikePoly_one_two_one_half`: $\mathcal{Z}_{2,1}^1(1/2) = -6$.
  * `Papers.arxiv_1605_00281.Complex.printed_jacobi_one_two_one_half`: the printed right-hand side of Eq. (6) evaluates to $(-1)^2 \cdot 1! \cdot (4)_1 \cdot (1/2)^1 \cdot P_1^{(1,1)}(1/2) = 2$.
  * `Papers.arxiv_1605_00281.Complex.zernikePoly_ne_printed_jacobi_two_one_half` and `Papers.arxiv_1605_00281.Complex.not_forall_zernikePoly_eq_printed_jacobi`: verify $\mathcal{Z}_{2,1}^1(1/2) \neq 2$.
* **Sharp amended theorem**:
  * `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_jacobiPoly_arg_all` (`Papers/arxiv_1605_00281/IntegralRepresentation.lean`) and `Complex.zernikePoly_eq_jacobiPoly_arg` (`PaperLib/Analysis/OrthogonalPolynomials/Zernike/Defs.lean`): prove for all $\gamma \in \mathbb{R}$, $m, n \in \mathbb{N}$, and $z \in \mathbb{C}$,
    $$\mathcal{Z}_{m,n}^\gamma(z) = (-1)^{\min(m,n)} (\min(m,n))! (\gamma + \min(m,n) + 1)_{\max(m,n)} |z|^{|m - n|} e^{i(n - m)\arg z} P_{\min(m,n)}^{(|m - n|, \gamma)}(1 - 2|z|^2).$$
  * `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_printed_jacobi_of_le` (`Papers/arxiv_1605_00281/IntegralRepresentation.lean`): confirms the printed formula verbatim whenever $m \le n$.

---

### 2. Conjugation Symmetry of the Weighted Cauchy Transform for $n \ge m$ (Section 4, Remark 4.3)

* **Source location**: `main.tex`, Section 4, Remark 4.3, lines 386–399 (`arXiv:1605.00281v1`).
* **Printed statement**:
  For $n \ge m$, Remark 4.3 writes (lines 389–390)
  $$[C_\gamma(\mathcal{Z}_{m,n}^\gamma)](z) = \overline{[C_\gamma(\overline{\mathcal{Z}_{m,n}^\gamma})](\bar z)} = \overline{[C_\gamma(\mathcal{Z}_{n,m}^\gamma)](\bar z)}$$
  and deduces from Theorem 4.1 (lines 394–397)
  $$[C_\gamma(\mathcal{Z}_{m,n}^\gamma)](z) = (1 - |z|^2)^{\gamma + 1} \mathcal{Z}_{n, m - 1}^{\gamma + 1}(z, \bar z).$$
* **Mathematical analysis**:
  In the weighted planar Cauchy transform $[C_\gamma(f)](z) = \frac{1}{\pi} \int_D \frac{f(w)}{w - z}\,d\mu_\gamma(w)$, conjugating at $\bar z$ yields $\overline{[C_\gamma(f)](\bar z)} = \frac{1}{\pi} \int_D \frac{\overline{f(w)}}{\bar w - z}\,d\mu_\gamma(w)$. Changing variables $w = \bar u$ (using conjugation invariance of $d\mu_\gamma$) gives
  $$\overline{[C_\gamma(f)](\bar z)} = [C_\gamma(u \mapsto \overline{f(\bar u)})](z)$$
  (`Papers.arxiv_1605_00281.Complex.conj_weightedDiskCauchyTransform`). For $f(w) = \mathcal{Z}_{m,n}^\gamma(w, \bar w)$, one has $\overline{f(\bar u)} = \overline{\mathcal{Z}_{m,n}^\gamma(\bar u, u)} = \mathcal{Z}_{n,m}^\gamma(\bar u, u) = \mathcal{Z}_{m,n}^\gamma(u, \bar u)$, rather than $\mathcal{Z}_{n,m}^\gamma(u, \bar u)$. Consequently, conjugation leaves the indices unswapped and does not reduce $n > m$ to $m \ge n$. Instead, the antiholomorphic Wirtinger lowering identity
  $$\frac{\partial}{\partial \bar w}\Big((1 - |w|^2)^{\gamma + 1} \mathcal{Z}_{m, n - 1}^{\gamma + 1}(w, \bar w)\Big) = -(1 - |w|^2)^\gamma \mathcal{Z}_{m,n}^\gamma(w, \bar w)$$
  combined with the Cauchy–Pompeiu formula shows that Theorem 4.1's formula $[C_\gamma(\mathcal{Z}_{m,n}^\gamma)](z) = (1 - |z|^2)^{\gamma + 1} \mathcal{Z}_{m, n - 1}^{\gamma + 1}(z, \bar z)$ holds uniformly for all $m, n \in \mathbb{N}$ with $n \ge 1$ (including $n > m$), retaining the bidegree $(m, n - 1)$ rather than $(n, m - 1)$.
* **Lean counterexample (`Papers/arxiv_1605_00281/CauchyTransform.lean`)**:
  At $\gamma = 0 > -1$, $m = 1 \le n = 2$, and interior point $z = 1/2 \in D$:
  * `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_zero_one_two_half`: $[C_0(\mathcal{Z}_{1,2}^0)](1/2) = -9/16$.
  * `Papers.arxiv_1605_00281.Complex.conj_weightedDiskCauchyTransform_zernikePoly_zero_two_one_half` and `Papers.arxiv_1605_00281.Complex.swapped_zernikePoly_zero_one_two_half`: both $\overline{[C_0(\mathcal{Z}_{2,1}^0)](\overline{1/2})}$ and $(1 - |1/2|^2)^{0 + 1} \mathcal{Z}_{2, 1 - 1}^{0 + 1}(1/2)$ evaluate to $9/8$.
  * `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_ne_conj_swap_one_two_half`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_ne_swapped_zernike_one_two_half`, and `Papers.arxiv_1605_00281.Complex.not_forall_weightedDiskCauchyTransform_zernikePoly_eq_swapped`: verify $-9/16 \neq 9/8$ and refute the index-swapped formula over $-1 < \gamma$, $1 \le m \le n$, and nonzero $z \in D$.
* **Sharp amended theorem**:
  * `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly` (`Papers/arxiv_1605_00281/CauchyTransform.lean`): proves for all $\gamma > -1$, all $m, n \in \mathbb{N}$ with $1 \le n$ (both $m \ge n$ and $m < n$), and all $z \in D$,
    $$[C_\gamma(\mathcal{Z}_{m,n}^\gamma)](z) = (1 - |z|^2)^{\gamma + 1} \mathcal{Z}_{m, n - 1}^{\gamma + 1}(z, \bar z),$$
    complemented by `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_zero_right` for the $n = 0$ antiholomorphic sector.

## Source & Attribution

* **Title**: *Generalized Zernike polynomials: Integral representation and Cauchy transform*
* **Authors**: A. El Hamyani, A. Ghanmi, and A. Intissar
* **Copyright**: Copyright © 2016 A. El Hamyani, A. Ghanmi, and A. Intissar (retained under CC BY 4.0)
* **Source**: https://arxiv.org/abs/1605.00281 (`arXiv:1605.00281v1`, submitted 2016-05-01, formalized from `main.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed "as-is" without warranties or conditions of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1605_00281/*.lean`, together with this `README.md`, constitute an AI-generated mathematical formalization adapted from `arXiv:1605.00281v1` (building on reusable orthogonal-polynomial foundations in `PaperLib.Analysis.OrthogonalPolynomials`). Mathematical definitions, theorems, and proofs have been translated into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Summary

* **Axioms**: Proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
* **Geometric 1-form motivation in Section 2 (`main.tex`, lines 118–130)**: The hyperbolic magnetic vector potential $1$-form $\theta(z) = (\partial - \bar\partial)\log(1 - \lvert z\rvert^2)$ and both its complex and Cartesian coordinate expressions are formalized directly as continuous real-linear $1$-forms on `Metric.ball (0 : ℂ) 1` (`Papers.arxiv_1605_00281.Complex.hyperbolicPotentialForm`, `Papers.arxiv_1605_00281.Complex.I_mul_hyperbolicPotentialForm`, `Papers.arxiv_1605_00281.Complex.I_mul_hyperbolicPotentialForm_eq_re_im`). The motivating Hodge-star exterior-differential identity $\mathfrak{L}_\nu = (d + i\nu\,\mathrm{ext}(\theta))^*(d + i\nu\,\mathrm{ext}(\theta))$ on differential $1$-forms is represented analytically on the open unit disk via the first-order Darboux factorizations $\mathfrak{L}_\nu = \nabla_\nu^* \nabla_\nu - \nu = \nabla_{\nu - 1} \nabla_{\nu - 1}^* + \nu$ (`Papers.arxiv_1605_00281.Complex.magneticLaplacian_eq_lowering_raising`, `Papers.arxiv_1605_00281.Complex.magneticLaplacian_eq_raising_lowering`) together with compactly supported and global $L^2(\mu_h)$ integration-by-parts adjointness and symmetry (`Papers.arxiv_1605_00281.Complex.integral_magneticRaisingOp_mul_conj_eq`, `Papers.arxiv_1605_00281.Complex.integral_magneticRaisingOp_mul_conj_eq_of_memLp`, `Papers.arxiv_1605_00281.Complex.integral_magneticLaplacian_mul_conj_eq`, `Papers.arxiv_1605_00281.Complex.integral_magneticLaplacian_mul_conj_eq_of_memLp`).

## Mathematical Overview

For real parameter $\gamma > -1$ and nonnegative integers $m, n \in \mathbb{N}$, the generalized two-variable Zernike (disk) polynomials on the unit disk $D = \{z \in \mathbb{C} : \lvert z\rvert < 1\}$ are defined by the Wirtinger Rodrigues formula (Section 1, Eq. (1))

$$\mathcal{Z}_{m,n}^\gamma(z, \bar z) = (-1)^{m+n} (1 - \lvert z\rvert^2)^{-\gamma} \frac{\partial^{m+n}}{\partial z^m \partial \bar z^n}\!\left((1 - \lvert z\rvert^2)^{\gamma + m + n}\right)$$

and form a complete orthogonal system in $L^2(D, (1 - \lvert z\rvert^2)^\gamma\,dx\,dy)$. This formalization establishes:

1. **General disk-polynomial and complex-Hermite foundations** (`PaperLib.Analysis.OrthogonalPolynomials.ComplexHermite`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality`): pole-free mixed-monomial definitions of `Complex.complexHermitePoly`, `Complex.zernikePoly`, `Complex.wunscheDiskPoly`, and optical radial Zernike polynomials `Real.radialZernikePoly`; Gauss ${}_2F_1$ (Section 3, Eqs. (4)–(5)) and polar Jacobi (Section 3, Eq. (6)) representations; iterated planar Wirtinger Rodrigues formulas and weighted potential lowering identities; uniform-on-compacts parabolic scaling limits $\rho^{-(m+n)}\mathcal{Z}_{m,n}^{\rho^2}(z/\rho) \to H_{m,n}(z, \bar z)$; and the complete orthonormal `HilbertBasis` `Complex.zernikeHilbertBasis` of $L^2(D, d\mu_\gamma)$.
2. **Hyperbolic magnetic Laplacian and bound-state generation (Section 2, Eq. (3))**: the hyperbolic measure $d\mu_h(z) = (1 - \lvert z\rvert^2)^{-2}\,dx\,dy$, magnetic potential $1$-form $\theta$, twisted Laplacian $\mathfrak{L}_\nu$, ladder operators $\nabla_\alpha$ and $\nabla_\alpha^*$, Darboux factorizations, intertwining relations, $L^2(\mu_h)$ graph regularity via logarithmic hyperbolic cutoffs, bound-state wavefunctions $\psi_{m,n}^\nu(z) = \nabla_m^\nu(z^n (1 - \lvert z\rvert^2)^{\nu - m})$, generation of $\mathcal{Z}_{m,n}^{2(\nu - m) - 1}$, sharp discrete-spectrum threshold ($\nu > 1/2$ and $0 \le m < \nu - 1/2$), unitary equivalence of the smooth eigenspaces $A_m^{2,\nu}(D)$ with weighted Bergman spaces, and the complete orthonormal `HilbertBasis` `Papers.arxiv_1605_00281.Complex.magneticEigenspaceHilbertBasis` of $A_m^{2,\nu}(D)$.
3. **Modified Blaschke contour integral representation (Section 3)**: Dunkl's normalized disk polynomials $R_{m,n}^{(\gamma)}(z)$ (Eq. (5)), the all-$z$ polar Jacobi identity and analysis of the printed $m > n$ prefactor (Eq. (6)), the unit-circle Cauchy contour integral representation (Theorem 3.1, Eq. (7))

   $$\mathcal{Z}_{m,n}^\gamma(z, \bar z) = \frac{-(\gamma + m + 1)_n\, m!}{2\pi i} (1 - \lvert z\rvert^2)^{-\gamma} \oint_{\lvert t\rvert = 1} t^n \frac{(1 - t\bar z)^{\gamma + m}}{(z - t)^{m + 1}}\,dt \qquad (\lvert z\rvert < 1),$$

   and the origin evaluation $\mathcal{Z}_{m,n}^\gamma(0, 0) = (-1)^m (\gamma + m + 1)_m m!\,\delta_{m,n}$ with its Gamma-ratio rescaling limit to $H_{m,n}(0, 0) = (-1)^m m!\,\delta_{m,n}$ (Remark 3.2, Eq. (8)).
4. **Weighted planar Cauchy transform on generalized Zernike polynomials (Section 4)**: the weighted Cauchy transform $[C_\gamma(f)](z) = \frac{1}{\pi} \int_D \frac{f(w)}{w - z} (1 - \lvert w\rvert^2)^\gamma\,dx\,dy$, angular Fourier Cauchy integrals (Eq. (11)), incomplete Beta ${}_2F_1$ evaluations (Eqs. (12)–(13)), mixed-monomial Cauchy transform formulas (Lemma 4.2, Eq. (10)), Brychkov's finite ${}_2F_1$ summation formula, reciprocal ${}_2F_1$ inversion, and the explicit evaluation

   $$[C_\gamma(\mathcal{Z}_{m,n}^\gamma)](z) = (1 - \lvert z\rvert^2)^{\gamma + 1} \mathcal{Z}_{m, n - 1}^{\gamma + 1}(z, \bar z) \qquad (\gamma > -1,\; n \ge 1,\; \lvert z\rvert < 1)$$

   proved both via the paper's hypergeometric derivation for $1 \le n \le m$ (Theorem 4.1, Eq. (9) & Section 1, Eq. (2)) and across all $m, n \in \mathbb{N}$ with $1 \le n$ via smooth radial cutoffs and the Cauchy–Pompeiu formula (complemented by a closed ${}_2F_1$ formula for the antiholomorphic sector $n = 0$).

## Section-to-Module Mapping

All paper-level declarations reside inside `namespace Papers.arxiv_1605_00281`.

| Paper section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Reusable foundations (complex Hermite & generalized Zernike theory) | `PaperLib.Analysis.OrthogonalPolynomials.ComplexHermite`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality` | `Complex.complexHermitePoly`, `Complex.zernikePoly`, `Complex.wunscheDiskPoly`, `Real.radialZernikePoly`, `Complex.zernikePoly_eq_rodrigues`, `Complex.planarWirtingerDerivBar_weight_mul_zernikePoly`, `Complex.tendsto_zernikePoly_div_pow_complexHermitePoly`, `Complex.zernikeDiskMeasure`, `Complex.zernikeHilbertBasis` |
| Section 1: Introduction (Eq. (1), Wünsche/Dunkl/optical Zernike bridges, Eq. (2) preview) | `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs`, `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues`, `Papers.arxiv_1605_00281.IntegralRepresentation`, `Papers.arxiv_1605_00281.CauchyTransform` | `Complex.zernikePoly_eq_rodrigues`, `Complex.zernikePoly_eq_ascPochhammer_mul_conj_wunscheDiskPoly`, `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly`, `Complex.zernikePoly_zero_eq_radialZernikePoly_all`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_of_ge` |
| Section 2: Hyperbolic magnetic Laplacian, ladder operators, and $L^2(\mu_h)$ adjointness | `Papers.arxiv_1605_00281.MagneticLaplacian` | `Papers.arxiv_1605_00281.Complex.hyperbolicDiskMeasure`, `Papers.arxiv_1605_00281.Complex.hyperbolicPotentialForm`, `Papers.arxiv_1605_00281.Complex.magneticLaplacian`, `Papers.arxiv_1605_00281.Complex.magneticEigenvalue`, `Papers.arxiv_1605_00281.Complex.magneticRaisingOp`, `Papers.arxiv_1605_00281.Complex.magneticLoweringOp`, `Papers.arxiv_1605_00281.Complex.magneticLaplacian_eq_lowering_raising`, `Papers.arxiv_1605_00281.Complex.magneticLaplacian_eq_raising_lowering`, `Papers.arxiv_1605_00281.Complex.iteratedMagneticRaisingOp`, `Papers.arxiv_1605_00281.Complex.integral_magneticRaisingOp_mul_conj_eq_of_memLp` |
| Section 2: Magnetic bound states (Eq. (3)) and Zernike generation | `Papers.arxiv_1605_00281.MagneticEigenfunction` | `Papers.arxiv_1605_00281.Complex.magneticEigenfunction`, `Papers.arxiv_1605_00281.Complex.magneticLaplacian_magneticEigenfunction`, `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_magneticEigenfunction`, `Papers.arxiv_1605_00281.Complex.magneticEigenfunction_eq_zernikePoly`, `Papers.arxiv_1605_00281.Complex.memLp_magneticEigenfunction`, `Papers.arxiv_1605_00281.Complex.integral_magneticEigenfunction_mul_conj` |
| Section 2: Smooth $L^2(\mu_h)$ eigenspaces $A_m^{2,\nu}(D)$, threshold, and `HilbertBasis` | `Papers.arxiv_1605_00281.MagneticEigenspace` | `Papers.arxiv_1605_00281.Complex.magneticEigenspaceLp`, `Papers.arxiv_1605_00281.Complex.exists_nontrivial_magneticEigenspaceLp_iff`, `Papers.arxiv_1605_00281.Complex.setOf_magneticEigenvalue_ne_bot_eq`, `Papers.arxiv_1605_00281.Complex.diskWeightedBergmanEquivMagneticEigenspace`, `Papers.arxiv_1605_00281.Complex.isClosed_magneticEigenspaceLp`, `Papers.arxiv_1605_00281.Complex.magneticEigenspaceHilbertBasis` |
| Section 3: Dunkl ${}_2F_1$ (Eq. (5)), polar Jacobi bridge (Eq. (6)), Theorem 3.1 (Eq. (7)), Remark 3.2 (Eq. (8)) | `Papers.arxiv_1605_00281.IntegralRepresentation` | `Papers.arxiv_1605_00281.Complex.dunklDiskPoly`, `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_jacobiPoly_arg_all`, `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_printed_jacobi_of_le`, `Papers.arxiv_1605_00281.Complex.zernikePoly_eq_circleIntegral`, `Papers.arxiv_1605_00281.Complex.zernikePoly_apply_zero_via_circleIntegral`, `Complex.tendsto_zernikePoly_div_pow_complexHermitePoly`, `Papers.arxiv_1605_00281.Complex.tendsto_zernikePoly_sq_zero_div_pow` |
| Section 4: Weighted Cauchy transform and Lemma 4.2 (Eqs. (10)–(13)) mixed-monomial evaluation | `Papers.arxiv_1605_00281.CauchyMonomials` | `Papers.arxiv_1605_00281.Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric`, `Papers.arxiv_1605_00281.Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_euler_ordinaryHypergeometric`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform`, `Papers.arxiv_1605_00281.Complex.conj_weightedDiskCauchyTransform`, `Papers.arxiv_1605_00281.Complex.intervalIntegral_exp_sub_div_circle_of_lt`, `Papers.arxiv_1605_00281.Complex.intervalIntegral_exp_sub_div_circle_of_gt`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_monomial_poleFree`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_monomial` |
| Section 4: Theorem 4.1 (Eq. (9)) Zernike Cauchy transform, Brychkov summation, and Remark 4.3 | `Papers.arxiv_1605_00281.CauchyTransform` | `Papers.arxiv_1605_00281.Hypergeometric.brychkov_sum_ordinaryHypergeometric`, `Papers.arxiv_1605_00281.Hypergeometric.ordinaryHypergeometric_neg_natCast_inv`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_of_ge`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly`, `Papers.arxiv_1605_00281.Complex.weightedDiskCauchyTransform_zernikePoly_zero_right` |
