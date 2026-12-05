# Stable Galerkin Finite Element Scheme for the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields

Formalization in Lean 4 of **arXiv:1608.01185v2** (`iet_SS_UK.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source of Sethupathy Subramanian and Udaya Kumar, *"Stable Galerkin Finite Element Scheme for the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields"*, `arXiv:1608.01185v2` (`iet_SS_UK.tex`), together with Lean 4 counterexamples and amended formulations.

### 1. Identically Vanishing Numerator Factor $f_3(Z_m)$ in the 2D Proposed Transfer Reduction

- **Source location**: `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Section 2.2, Eqs. (36)–(38) and the unnumbered simplification on lines 283–287 (lines 270–288).
- **Note**: In deriving an asymptotic $Pe \gg 1$ transfer ratio $A_y / B_x$ for the proposed 2D scheme, the text reduces Eqs. (33) and (34) by dropping lower-order terms in $1 / Pe$ to obtain Eq. (35) before substituting into Eq. (30). The resulting numerator in Eqs. (36)–(37) is written as
  $$[S3][N1] - [Q1][R1] = (Z_n^2 + 4Z_n + 1)(Z_n^2 + 2Z_n + 1) f_3(Z_m),$$
  where
  $$f_3(Z_m) = (Z_m^2 - 2Z_m + 1)(Z_m^2 + 2Z_m + 1) - (Z_m^2 - 1)^2.$$
  However, $(Z_m^2 - 2Z_m + 1)(Z_m^2 + 2Z_m + 1) = (Z_m - 1)^2 (Z_m + 1)^2 = (Z_m^2 - 1)^2$, so $f_3(Z_m) = 0$ identically (`Papers.arxiv_1608_01185.proposedF3_eq_zero`), and the entire numerator $[S3][N1] - [Q1][R1]$ vanishes identically (`Papers.arxiv_1608_01185.symS3_mul_symN1_sub_symQ1_mul_symR1_eq_zero`). Consequently, the literal transfer formula in Eq. (36) (`Papers.arxiv_1608_01185.literal2dptf1`) equals `0` identically (`Papers.arxiv_1608_01185.literal2dptf1_eq_zero`), rather than giving a nontrivial $A_y / B_x$ transfer ratio.
- **Lean counterexample**: `Papers.arxiv_1608_01185.not_literal2dptf1_eq_proposedTransfer_witness` in [`Scheme2DTransfer.lean`](Papers/arxiv_1608_01185/Scheme2DTransfer.lean) constructs explicit finitely supported sequences $(\phi, A_y, A_z, B_x)$ solving all three coupled 2D Z-domain finite-element stencil equations everywhere on $\mathbb{Z} \times \mathbb{Z}$ for $Pe = 2$, $u_z = 2$, $\Delta z = 1/4$. At $(Z_n, Z_m) = (2, 2)$, the input transform $B_x(2, 2) \neq 0$ and the leading denominator $2[S3][Q2] - 3[Q1][S2] \neq 0$ (Eq. (38)), yet the true transfer ratio satisfies
  $$\frac{A_y(2, 2)}{B_x(2, 2)} = \frac{243}{880} \neq 0 = \text{literal2dptf1}(\Delta z, 2, 2).$$
- **Formalized statement**: Solving the full $3 \times 3$ Z-domain system (`Papers.arxiv_1608_01185.eddySysMatrix2D`) by Cramer's rule without premature $1 / Pe$ truncation gives the exact finite-$Pe$ transfer function `Papers.arxiv_1608_01185.proposedTransfer2D` (`Papers.arxiv_1608_01185.cramer_ay_proposed`). Its exact nonzero $O(Pe)$ Cramer numerator `Papers.arxiv_1608_01185.proposedAyNum2D` (subleading relative to the identically vanishing $O(Pe^2)$ term, yielding an $O(1 / Pe)$ transfer ratio `proposedTransfer2D = proposedAyNum2D / eddySysDet2D` against the $O(Pe^2)$ determinant `Papers.arxiv_1608_01185.eddySysDet2D`) retains the double $(Z_n + 1)^2$ factor (`Papers.arxiv_1608_01185.proposedAyNum2D_eq_factor`), its denominator `Papers.arxiv_1608_01185.eddySysDet2D` is nonzero at $Z_n = -1$ everywhere on the transverse unit circle $\|Z_m\| = 1$ (`Papers.arxiv_1608_01185.eddySysDet2D_neg_one_ne_zero`), and at $Z_m = 1$ the coupled equation reduces exactly to the 1D proposed transfer equation (`Papers.arxiv_1608_01185.proposed_zm_one_eq_1D`).

### 2. Variable Name Typo $(Z_n - a_{tm})$ in the Separable 2D Transfer Function

- **Source location**: `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Appendix 4.1.2, Eq. (45) (line 452).
- **Note**: The general separable 2D Z-domain transfer function in Eq. (45) is written as
  $$H(Z_n, Z_m) = b_{0n} b_{0m} \frac{\prod_{sn=1}^{Sn} (Z_n - b_{sn}) \prod_{sm=1}^{Sm} (Z_m - b_{sm})}{\prod_{tn=1}^{Tn} (Z_n - a_{tn}) \prod_{tm=1}^{Tm} (Z_n - a_{tm})},$$
  printing $(Z_n - a_{tm})$ instead of $(Z_m - a_{tm})$ in the second denominator product (whereas line 454 states the transverse stability condition $|a_{tm}| < 1$ in the $Z_m$-plane). As literally written (`Papers.arxiv_1608_01185.literalHztf2D`), the denominator contains no $Z_m$-dependence and fails to match genuine separable 2D systems.
- **Lean counterexample**: `Papers.arxiv_1608_01185.not_literalHztf2D_eq_separableTransfer_witness` in [`AppendixZTransform.lean`](Papers/arxiv_1608_01185/AppendixZTransform.lean) uses the separable causal 2D sequence $U = \text{causalGeom2D}(1/2, 1/2)$ and impulse input $V = \delta_{(0,0)}$ ($S_n = S_m = 1 \le T_n = T_m = 1$, poles $a_{tn} = a_{tm} = 1/2$, zeros $b_{sn} = b_{sm} = 0$) satisfying the separable 2D difference equation everywhere on $\mathbb{Z} \times \mathbb{Z}$. At $(Z_n, Z_m) = (1, 2)$, the true Z-transform ratio is $8 / 3$, whereas `Papers.arxiv_1608_01185.literalHztf2D` evaluates to $8 \neq 8 / 3$.
- **Formalized statement**: Replacing $(Z_n - a_{tm})$ with $(Z_m - a_{tm})$ yields `Papers.arxiv_1608_01185.separableTransfer2D` (`Papers.arxiv_1608_01185.separableTransfer2D_eq`), which is formulated without requiring the causality degree bounds $S_n \le T_n$ and $S_m \le T_m$, matches the true 2D transfer ratio (`Papers.arxiv_1608_01185.appendix_filter2D_witness`), decays cofinally when $|a_{tn}| < 1$ and $|a_{tm}| < 1$ (`Papers.arxiv_1608_01185.tendsto_causalModeSum2D_cofinite_nhds_zero`), and preserves unit modulus on the unit bicircle (`Papers.arxiv_1608_01185.norm_causalGeom2D_unit_bicircle`).

## Source & Attribution

- **Title**: *Stable Galerkin Finite Element Scheme for the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields*
- **Authors / Creators**: Sethupathy Subramanian and Udaya Kumar (Department of Electrical Engineering, Indian Institute of Science, Bangalore 560012, India)
- **Source**: [arXiv:1608.01185v2](https://arxiv.org/abs/1608.01185) (submitted `2016-08-19`, updated `2026-06-04`), [https://arxiv.org/abs/1608.01185](https://arxiv.org/abs/1608.01185), DOI: `10.1049/iet-smt.2016.0162`
- **Copyright Notice (Retained)**:
  > *"This paper is a postprint of a paper submitted to and accepted for publication in IET Science, Measurement & Technology and is subject to Institution of Engineering and Technology Copyright. The copy of record is available at IET Digital Library"*
  (Copyright © 2016 the authors / Institution of Engineering and Technology (IET); retained under the source license.)
- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**), canonical deed at [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The adapted formalization and documentation are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 license).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1608_01185/*.lean`) and this `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement of this formalization or its adaptations by the original authors, arXiv, or the Institution of Engineering and Technology (IET) is implied.

## Scope & Axiom Status

- **Foundational Axioms**: Every declaration across `Papers.arxiv_1608_01185` and its supporting library modules (`PaperLib.Analysis.ZTransform.Basic`, `PaperLib.Analysis.ZTransform.Separable`, `PaperLib.Analysis.PDE.ConvectiveCurl`, `PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
- **Formalized Coverage**:
  - 3D steady-state moving-conductor eddy-current governing equations (Eqs. (1)–(2)), magnetic Peclet number, 2D planar reduction (Eqs. (12)–(14)), 1D reduction (Eq. (3)), and an analytical 1D boundary-value solution witness.
  - 1D $P_1$ weak-form finite element assembly (Eqs. (4), (8)–(9)), uniqueness characterization of the elemental midpoint flux average (Eqs. (7)–(8)), 1D Z-transform transfer functions for both GFEM and the proposed scheme (Eqs. (5)–(6), (10)–(11)), exact $-2 \pm \sqrt{3}$ roots, $Pe \to \infty$ pole-zero cancellation, and pole-sign analysis.
  - Five-subdomain 1D discrete analytical solution ($B, F, C, G, D$; Fig. 8, Eqs. (46)–(53)), closed-form oscillation error evaluation (Eqs. (54)–(56)), monotonicity and calculus verification of the global peak error bound ($|\widehat{b}_p| \le |B|/27 < 5\% |B|$ at $Pe = 2$), $O(Pe^{-2})$ decay, and concrete parameter witnesses ($Pe \in \{2, 200, 400\}$).
  - 2D input field profiles (rectangular pulse and smooth circular Gaussian falloff), $Q_1$ quadrilateral weak-form assembly (Eqs. (15), (28)), 9-point discrete stencils (Eqs. (19)–(20), (23)–(26), (31)–(32)), Kronecker matrix equivalence, and 2D bilateral Z-transform coupled system equivalence (Eqs. (16)–(18), (21)–(22), (29)–(30)).
  - Exact $3 \times 3$ Cramer elimination in the 2D Z-domain, GFEM $Pe \to \infty$ limit (Eq. (27)), intermediate elimination steps (Eqs. (33)–(35)), analysis of the identically vanishing $f_3(Z_m)$ factor in Eqs. (36)–(38), exact finite-$Pe$ proposed transfer function preserving $(Z_n + 1)^2$ with nonvanishing denominator at $Z_n = -1$ on $\|Z_m\| = 1$ and $Z_m = 1$ reduction to 1D, and a finite-support 2D solution witness.
  - Graded layer-wise 3D brick grids, 8-node brick elemental vector/scalar flux averaging (Eq. (39)), trilinear $Q_1$ cell flux conservation, graded/uniform 27-point $(1, 2, 1)^3$ weak-form RHS identities, and 3D Z-transform $(Z_1 + 1)^2 (Z_2 + 1)^2 (Z_3 + 1)^2$ factorization.
  - Appendix 1D and separable 2D bilateral Z-transform transfer functions (Eqs. (40)–(45)), unit-disk and unit-bidisk asymptotic stability, sustained oscillation for poles at $-1$, and repaired separable 2D transfer function.
- **Omitted Numerical Experiments & Unstated Remarks**: The numerical finite element simulations, plots, and benchmark comparisons in Sections 2.2–2.5 (1D/2D spatial field plots, TEAM Problem No. 9 axisymmetric simulations, the 31,211-node / 29,696-brick 3D liquid-sodium flowmeter simulation, 2D skewed- and arbitrary-mesh sensitivity experiments, and unstated second-order element extensions) are outside the scope of this formalization.
- **Source Discrepancies**: Two statement discrepancies in the compiled source of `arXiv:1608.01185v2` (Eqs. (36)–(38) where $f_3(Z_m) \equiv 0$, and Eq. (45) where $(Z_n - a_{tm})$ is printed for $(Z_m - a_{tm})$) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Source Section (`iet_SS_UK.tex`, `arXiv:1608.01185v2`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Sec. 1 (Eqs. (1)–(2), $Pe$), Sec. 2.1 (Eq. (3)), Sec. 2.2 (Eqs. (12)–(14)) | [`GoverningEquations.lean`](Papers/arxiv_1608_01185/GoverningEquations.lean) | 3D moving-conductor eddy-current PDEs, 2D/1D reductions, analytical 1D PDE solution |
| Sec. 2.1 (Eqs. (4)–(11), pole signs) | [`Scheme1D.lean`](Papers/arxiv_1608_01185/Scheme1D.lean) | 1D $P_1$ weak-form assembly, midpoint weighting uniqueness, 1D Z-domain transfer functions and pole-zero cancellation |
| Sec. 2.1 & Appendix 4.2 (Fig. 8, Eqs. (46)–(56)) | [`AnalyticalError.lean`](Papers/arxiv_1608_01185/AnalyticalError.lean) | Five-subdomain discrete analytical solution, closed-form oscillation error, $< 5\%$ ($1/27$) peak bound and calculus |
| Sec. 2.2 (Eqs. (15), (19)–(20), (23)–(26), (28), (31)–(32)) | [`Scheme2DWeakForm.lean`](Papers/arxiv_1608_01185/Scheme2DWeakForm.lean) | 2D $Q_1$ bilinear weak-form assembly, 4-node flux averaging, 9-point stencils, Kronecker matrix equivalence |
| Sec. 2.2 (input profiles, Eqs. (16)–(26), (29)–(32)) | [`Scheme2D.lean`](Papers/arxiv_1608_01185/Scheme2D.lean) | 2D pulse/Gaussian profiles, 2D stencil symbols, Z-domain coupled system equivalence, concrete $M=2$ witness |
| Sec. 2.2 (Eqs. (27), (33)–(38)) | [`Scheme2DTransfer.lean`](Papers/arxiv_1608_01185/Scheme2DTransfer.lean) | $3 \times 3$ Cramer elimination, GFEM $Pe \to \infty$ limit, $f_3 \equiv 0$ analysis, finite-$Pe$ proposed transfer stability and witness |
| Sec. 1 (graded layers), Sec. 2.4 (Eq. (39)), Sec. 2.5 | [`Scheme3D.lean`](Papers/arxiv_1608_01185/Scheme3D.lean) | Graded layer-wise grids, 8-node brick averaging, $Q_1$ trilinear flux conservation, 27-point stencil, 3D Z-transform zeros |
| Appendix 4.1 (Eqs. (40)–(45)) | [`AppendixZTransform.lean`](Papers/arxiv_1608_01185/AppendixZTransform.lean) | 1D & separable 2D rational transfer functions, unit-disk/bidisk stability, $(Z_m - a_{tm})$ repair and counterexample |
