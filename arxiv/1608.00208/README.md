# Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports

## Formalization Notes

The notes below record statement discrepancies and proof/typographical notes encountered while formalizing Xingde Dai, *Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`, https://arxiv.org/abs/1608.00208) in Lean 4 under standard Lean axioms. Every statement-level adjustment below is accompanied by a compiling counterexample in `namespace Papers.arxiv_1608_00208` on the canonical $L^2(\mathbb{R}^d)$ and matrix carriers satisfying all standing assumptions of the paper.

---

### 1. Strong $L^2(\mathbb{R}^d)$-Norm vs. Weak $L^2(\mathbb{R}^d)$ Convergence of Cascade Iterates

- **Source location**: `arXiv:1608.00208v1`, `main.tex` lines 1796–1824 (Section 10, Theorem 10.2 and Equation (10.6)) and line 306 (Section 2, Step `(C)`).
- **Source statement**: For $\varphi_0 \in L^2(\mathbb{R}^d)$ whose Fourier factor $f_0(\vec{\xi}) = (2\pi)^{d/2}\widehat{\varphi_0}(\vec{\xi})$ is bounded and continuous with $f_0(\vec{0}) = 1$ (and in particular for $\varphi_0 = \chi_{[0,1)^d}$), the cascade iterates $\Psi^k \varphi_0$ converge to $\varphi$ in $L^2(\mathbb{R}^d)$ as $k \to \infty$.
- **Mathematical note**: Pointwise convergence $(2\pi)^{d/2}\widehat{\Psi^k \varphi_0}(\vec{\xi}) \to (2\pi)^{d/2} g(\vec{\xi})$ together with uniform boundedness in $L^2(\mathbb{R}^d)$ implies unconditional **weak** convergence $\langle \Psi^k \varphi_0, \eta \rangle \to \langle \varphi, \eta \rangle$ for all $\eta \in L^2(\mathbb{R}^d)$. However, strong $L^2(\mathbb{R}^d)$-norm convergence holds if and only if $\|\Psi^k \varphi_0\|_2 \to \|\varphi\|_2$. Because $\Psi$ preserves integer-translate orthonormality, $\|\Psi^k \chi_{[0,1)^d}\|_2 = 1$ for every $k \in \mathbb{N}$, whereas compactly supported solutions to Lawton's equations need only satisfy $\|\varphi\|_2 \le 1$ (generating a Parseval frame wavelet rather than an orthonormal wavelet whenever $\|\varphi\|_2 < 1$). Even when $\|\varphi\|_2 = 1$, general admissible seeds $\varphi_0$ with $f_0(\vec{0}) = 1$ can have constant iterate norm $\|\Psi^k \varphi_0\|_2 > 1$.
- **Formalized repairs and counterexamples (`CascadeIteration.lean`)**:
  - Unconditional pointwise Fourier convergence and unconditional weak $L^2(\mathbb{R}^d)$ convergence: `tendsto_fourierL2_iterate_cascadeOp`, `tendsto_inner_iterate_cascadeOp`, `tendsto_inner_iterate_cascadeOp_unitCubeL2`.
  - Exact strong $L^2(\mathbb{R}^d)$-norm equivalences: `tendsto_iterate_cascadeOp_iff_tendsto_norm` ($\Psi^k \varphi_0 \to \varphi$ in $L^2(\mathbb{R}^d)$ iff $\|\Psi^k \varphi_0\|_2 \to \|\varphi\|_2$) and `tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one` ($\Psi^k \chi_{[0,1)^d} \to \varphi$ in $L^2(\mathbb{R}^d)$ iff $\|\varphi\|_2 = 1$).
  - Counterexample 1 (unit-cube seed $\chi_{[0,1)}$): for $d = 1$, dilation $A = [2]$, and Lawton filter $h_0 = h_3 = 1/\sqrt{2}$ (`threeStepFilter1D`, `isFiniteLawtonSolution_threeStepFilter1D`), one has $\|\varphi\|_2 < 1$ (`norm_scalingPhi_threeStepFilter1D_lt_one`) and $\Psi^k \chi_{[0,1)}$ does not converge to $\varphi$ in $L^2(\mathbb{R})$-norm (`not_tendsto_iterate_cascadeOp_unitCubeL2_threeStepFilter1D`).
  - Counterexample 2 (admissible seed when $\|\varphi\|_2 = 1$): for $d = 1$ Haar ($h_0 = h_1 = 1/\sqrt{2}$, $\|\varphi\|_2 = 1$), the seed $\varphi_0 = 2\chi_{[0, 1/2)}$ (`halfUnitCubeL2`) has bounded continuous $f_0$ with $f_0(0) = 1$, yet $\|\Psi^k \varphi_0\|_2 = \sqrt{2}$ (`norm_iterate_cascadeOp_halfUnitCubeL2`) so $\Psi^k \varphi_0$ fails to converge to $\varphi$ in $L^2(\mathbb{R})$-norm (`not_tendsto_iterate_cascadeOp_halfUnitCubeL2`).

---

### 2. Single-Step Operator Norm $\|(A^\tau)^{-1}\|^{-1} > 1$ vs. Spectral-Radius Contraction

- **Source location**: `arXiv:1608.00208v1`, `main.tex` line 1284 (Section 8) and line 2847 (Appendix / Section 12, proof of Proposition 9.3).
- **Source statement**: Both passages define $\beta \equiv \|(A^\tau)^{-1}\|^{-1}$ in the Euclidean operator norm on $\mathbb{C}^d$ (induced by $|\vec{z}| = (\sum_{j=1}^d |z_j|^2)^{1/2}$, lines 1277–1284) and state that $\beta > 1$ because $A$ is expansive.
- **Mathematical note**: Expansiveness of $A$ means every eigenvalue of $A$ has modulus strictly greater than $1$, so the spectral radius of $(A^\tau)^{-1}$ is strictly less than $1$. For non-normal expansive integer matrices of determinant $\pm 2$, however, the single-step Euclidean operator norm $\|(A^\tau)^{-1}\|$ can exceed $1$. By Gelfand's spectral-radius formula, expansiveness implies the existence of constants $C > 0$ and $\beta > 1$ such that $\|(A^\tau)^{-j}\| \le C / \beta^j$ for all $j \in \mathbb{N}$, which suffices without further change for all estimates in Section 8 (Lemma 8.1, Proposition 8.1, Lemma 8.3, Proposition 8.2) and in the Appendix (Section 12) proof of Proposition 9.3.
- **Formalized repair and counterexample (`CompactSupport.lean`)**:
  - Repaired contraction estimate: `exists_β_gt_one_norm_inv_pow_le`, used throughout `tendstoUniformlyOn_partialProd_scalingGComplex`, `norm_filterM0_inv_pow_le`, and `norm_scalingGComplex_le_paleyWiener`.
  - Counterexample: for the $3 \times 3$ expansive determinant-$2$ matrix `example1MatA` from Section 11, Example 1 (`det_example1MatA`, `isExpansive_example1MatA`), `inv_transpose_opNorm_gt_one_example1MatA` proves `1 < ‖matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹)‖`, `(‖matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹)‖)⁻¹ < 1`, and `1 < ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) ((example1MatAᵀ.map (Int.castRingHom ℂ))⁻¹)‖`.

---

### 3. Off-by-One Lower Index in the Section 9 Finite Telescoping Displays

- **Source location**: `arXiv:1608.00208v1`, `main.tex` lines 1479, 1483, and 1488 (Section 9, proof of Theorem 9.1).
- **Source statement**: After recalling $I_j - I_{j-1} = F_{j-1}$ (Proposition 9.1, Equation (9.3), line 1420: $I_{J+1} = I_J + F_J$), lines 1479, 1483, and 1488 write the finite telescoping sum equal to $I_J - I_{-J}$ (and $L_J(f) - L_{-J}(f)$) with summation range $\sum_{j=-J+1}^{J}$.
- **Mathematical note**: Since $F_j = I_{j+1} - I_j$, summing from $j = -J + 1$ to $J$ yields $I_{J+1} - I_{-J+1}$, whereas $I_J - I_{-J}$ equals $\sum_{j=-J}^{J-1} F_j$ (indexing over `Finset.Ico (-J) J`). Passing to the limit $J \to +\infty$ leaves Theorem 9.1 itself unchanged because both $I_{J+1} - I_J = F_J \to 0$ and $I_{-J} \to 0$.
- **Formalized repair and counterexample (`TelescopingIdentity.lean`, `ExampleOneHaar.lean`)**:
  - Exact finite telescoping identities over `Finset.Ico (-J) J`: `sum_Ico_neg_projF_eq_projI_sub` and `sum_Ico_neg_nat_tsum_waveletPsi_eq_LJ_sub`.
  - Counterexample: for one-dimensional Haar ($A = [2]$, $h_0 = h_1 = 1/\sqrt{2}$), $J = 1$, and $f = \chi_{[0,1)}$, `not_sum_Icc_neg_add_one_eq_LJ_sub_haar1D` and `not_sum_Icc_neg_add_one_projF_eq_projI_sub_haar1D` verify $\sum_{j=0}^{1} \sum_{\ell \in \mathbb{Z}} |\langle f, D^j T_\ell \psi \rangle|^2 = 0 \ne 1/2 = L_1(f) - L_{-1}(f)$.

---

### 4. Cube-Root Phase Factor in Section 11, Example 1

- **Source location**: `arXiv:1608.00208v1`, `main.tex` line 1841 (Section 11, Example 1).
- **Source statement**: For the $3 \times 3$ companion matrix $A$ with characteristic polynomial $\mu^3 - 2$, line 1841 lists the eigenvalues as $\{\sqrt[3]{2}\,e^{i k \pi / 3} : k = 0, 1, 2\}$.
- **Mathematical note**: The roots of $\mu^3 - 2 = 0$ are $\{\sqrt[3]{2}\,e^{2 i k \pi / 3} : k = 0, 1, 2\}$; at $k = 1$, $(\sqrt[3]{2}\,e^{i \pi / 3})^3 = 2 e^{i \pi} = -2 \ne 2$. All three roots still have modulus $\sqrt[3]{2} > 1$, so $A$ is indeed expansive.
- **Formalized characterization and counterexample (`ExampleOneHaar.lean`)**:
  - Exact root characterization $\mu^3 = 2$: `isRoot_charpoly_example1MatA_iff`, together with `isExpansive_example1MatA`.
  - Refutation of $\sqrt[3]{2}\,e^{i \pi / 3}$ as a root of the characteristic polynomial: `not_isRoot_charpoly_example1MatA_sixthRoot`.

---

### 5. Minor Proof and Typographical Notes

The following minor typographical slips in intermediate proof displays and example notation do not affect theorem statements and are handled directly in the corresponding Lean proofs:

- **Dimension-exponent typos in Appendix displays** (`main.tex` Appendix / Section 12, lines 2712, 2720, 2728 [Equation (12.10)], 2886 [Equation (12.16)], 2902, and lines 2780, 2785, 2786): $(2B + 1)^2$ appears in place of $(2B + 1)^d$, and $[-N, N]^2$ appears in place of $[-N, N]^d$ (cf. line 2792, which writes $[-N, N]^d$). Formalized for general dimension $d$ in `LJ_le` (`BesselAndProjection.lean`), `tsum_norm_scalingG_shift_sq_le` (`FrameIdentity.lean`), and `abs_cutoffCrossTerm_le` (`FrameWavelet.lean`).
- **Half-cube indicator notation in Section 11, Example 1** (`main.tex` lines 1888–1889): writes $\psi_{A_0} = \chi_{Q^+} - \chi_{Q^-}$ while writing $Q^+ \equiv \chi_{[0,0.5)\times[0,1)^2}$ and $Q^- \equiv \chi_{[0.5,1)\times[0,1)^2}$; formalized with `example1SetQPos` and `example1SetQNeg` as the half-cubes themselves (`coeFn_simWaveletPsi_example1` in `ExampleOneHaar.lean`).
- **Section 11, Example 2 summation upper limits** (`main.tex` lines 1935–1937, equations 2–4 of the unnumbered reduced Lawton system): the upper limits $k = 3, 2, 1$ include boundary terms $h_{(4,\beta,\gamma)}$ outside $\Lambda_0 = \{0,1,2,3\} \times \{0,1\} \times \{0,1\}$, which vanish for every filter supported in $\Lambda_0$ (`isFiniteLawtonSolution_example2_iff` in `ExampleTwoLawton.lean`).
- **Section 8 intermediate displays** (`main.tex` lines 1312 and 1334): line 1312 writes $\prod_{j=0}^\infty$ instead of $\prod_{j=1}^\infty$, and line 1334 writes $b^2 + a^2 = |z|$ instead of $|z|^2$ (`CompactSupport.lean`).
- **Section 4 elementary-matrix proof displays** (`main.tex` lines 644–645, 725, 812): minor index/transpose slips in explicit elementary conjugations (`PartitionTheorem.lean`).

## Source & Attribution

- **Title**: *Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
- **Author(s)**: Xingde Dai
- **Copyright**: Copyright © 2016 Xingde Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.00208 (`arXiv:1608.00208v1`); arXiv math.FA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

This directory formalizes `arXiv:1608.00208v1` (Sections 1–11 and the Appendix) in Lean 4 inside `namespace Papers.arxiv_1608_00208`.

- **Axioms**: Every definition, lemma, proposition, theorem, corollary, example, and counterexample is verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero `sorry`s.
- **Canonical shared carriers**:
  - Euclidean space `EuclideanSpace ℝ (Fin d)` and Hilbert space `MeasureTheory.Lp ℂ 2 volume` (`L2Space d`).
  - Unitary Plancherel Fourier equivalence `MeasureTheory.Lp.bochnerPlancherelEquiv`.
  - Hilbert-space Bessel and Parseval frame predicates `InnerProductSpace.IsBesselFamily` and `InnerProductSpace.IsParsevalFrame`.
  - Integer image lattices `Matrix.intLatticeSubgroup`, expansive real matrices `Matrix.IsExpansive`, multivariable Paley–Wiener compact-support criteria, and lattice fundamental-domain Fourier series (`MeasureTheory.tsum_norm_fourierCoeffFD_sq_eq`).
- **Statement clarifications (`## Formalization Notes`)**: Four statement-level or proof-step discrepancies in `arXiv:1608.00208v1` (strong vs. weak $L^2(\mathbb{R}^d)$ cascade convergence in Section 10, Theorem 10.2; single-step operator norm vs. spectral-radius contraction in Section 8 and the Appendix proof of Proposition 9.3; an off-by-one lower index in the finite telescoping display of Section 9, Theorem 9.1; and a missing factor of $2$ in the eigenvalue phase of Section 11, Example 1) are documented in `## Formalization Notes` together with compiling counterexamples and sharp amended theorems. In Section 11, Example 2, the 12-equation reduced Lawton system is proved equivalent to Lawton's equations on the 16-point support box $\{0,1,2,3\} \times \{0,1\} \times \{0,1\}$, and the two floating-point approximate solutions reported in Table 1 are verified to have all 12 equation residuals strictly below $10^{-10}$.

## Module Guide

| Module | Source sections | Main formalized content |
|:--- |:--- |:--- |
| `MatrixFactorization.lean` | Section 3, Appendix | Unimodular integer matrices (`IsUnimodularInt`), integral similarity (`IntegrallySimilar`), elementary matrices (`deltaMat`, `swapMat`, `signMat`, `doubleMat`), positive lower-triangular decomposition (`exists_posLowerTriangular_mul_elemGenProd`), generation of unimodular matrices (`isElemGenProd_of_isUnimodularInt`), and determinant-$\pm 2$ factorizations (`exists_det_two_factorizations`). |
| `PartitionTheorem.lean` | Section 4 | Partition triples `(A, \vec{\ell}_A, \vec{q}_A)` (`IsPartitionTriple`), full constructive proof of the Partition Theorem (`exists_integrallySimilar_partitionTriple`), and the non-expansive determinant-$2$ remark. |
| `ReductionTheorem.lean` | Sections 1 & 5 | Unitary dilation (`dilateIntL2`) and translation (`translateL2`) operators on $L^2(\mathbb{R}^d)$, Parseval's frame wavelets (`IsParsevalFrameWavelet`), algebraic intertwining relations, and the unimodular similarity Reduction Theorem (`isParsevalFrameWavelet_of_conj`). |
| `ScalingFunction.lean` | Sections 6 & 7, Appendix | Lawton's equations (`IsLawtonSolution`, `IsFiniteLawtonSolution`), filter $m_0$ and quadrature mirror identity $|m_0(\vec{t})|^2 + |m_0(\vec{t} + \pi \vec{q}_A)|^2 = 1$, infinite-product Fourier profile $g$ (`scalingGComplex`, `scalingG`), Riesz-product integral bounds, and $g, \varphi \in L^2(\mathbb{R}^d)$ (`memLp_scalingG`, `scalingPhi`). |
| `CompactSupport.lean` | Section 8, Appendix | Spectral-radius contraction (`exists_β_gt_one_norm_inv_pow_le`), locally uniform infinite-product convergence on $\mathbb{C}^d$, holomorphicity (`differentiable_scalingGComplex_of_isExpansive`), Paley–Wiener exponential-type estimate (`norm_scalingGComplex_le_paleyWiener`), compactly supported representative of $\varphi$ (`exists_compactSupport_ae_eq_scalingPhi`), and the Example 1 operator-norm witness (`inv_transpose_opNorm_gt_one_example1MatA`). |
| `WaveletFunction.lean` | Section 9 | High-pass wavelet $\psi$ (`waveletPsi`), two-scale relations in Fourier and time domains (`scalingG_eq_filterM0_mul_inv`, `scalingPhi_eq_sum_cubeLattice`, `coeFn_scalingPhi_two_scaling`, `waveletPsi_eq_sum_cubeLattice`, `coeFn_waveletPsi`), and compact support of $\psi$ (`exists_compactSupport_ae_eq_waveletPsi`). |
| `BesselAndProjection.lean` | Section 9, Appendix | Cube-overlap Bessel bound (`isBesselFamily_translateL2_of_ae_cubeSupport`), Bessel bounds for dilated/translated $\varphi$ and $\psi$, operators $I_J$ (`projI`) and $F_J$ (`projF`), and energy functionals $L_0, L_J$ (`LJ_le`). |
| `TelescopingIdentity.lean` | Section 9, Appendix | Two-scale operator identity $I_{J+1} = I_J + F_J$ (`projI_add_one_eq_projI_add_projF`) and finite telescoping sums over $j \in [-J, J - 1]$ (`sum_Ico_neg_projF_eq_projI_sub`, `sum_Ico_neg_nat_tsum_waveletPsi_eq_LJ_sub`). |
| `FrequencyCutoffAndDecay.lean` | Section 9 | Frequency-cutoff projections $f_\rho, f_{\overline{\rho}}$ (`cutoffLow`, `cutoffHigh`), orthogonality and norm limits, high-frequency decay, and $\lim_{J \to +\infty} L_{-J}(f) = 0$ (`tendsto_LJ_neg_atTop`). |
| `FrameIdentity.lean` | Section 9, Appendix | Uniform $(2\pi)\mathbb{Z}^d$-periodized Bessel bound $\sum_{\vec{k}} |g(\vec{\xi} + 2\pi \vec{k})|^2 \le (2 B_\varphi + 1)^d \|\varphi\|^2 (2\pi)^{-d}$ (`tsum_norm_scalingG_shift_sq_le`) and lattice Parseval identity for $L_J(f)$ (`LJ_eq_integral_tsum_scalingG`, `LJ_eq_integral_tsum_fourierPhi`). |
| `FrameWavelet.lean` | Section 9, Appendix | Decomposition $L_J(f) = U_J(f) + V_J(f)$, positive-scale limit $\lim_{J \to +\infty} L_J(f) = \|f\|^2$ (`tendsto_LJ_atTop`), Parseval frame wavelet theorem (`isParsevalFrameWavelet_waveletPsi`), and unconditional $L^2(\mathbb{R}^d)$ reconstruction (`hasSum_waveletSystem_waveletPsi`). |
| `CascadeIteration.lean` | Section 10 (Theorem 10.2) | Cascade operator $\Psi$ (`cascadeOp`), pointwise Fourier convergence to $g$, unconditional weak $L^2(\mathbb{R}^d)$ convergence (`tendsto_inner_iterate_cascadeOp_unitCubeL2`), sharp $L^2$-norm convergence characterization (`tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one`), and two $d = 1$ counterexamples. |
| `MRASummary.lean` | Sections 2 & 10 (Theorem 10.1) | Multiresolution subspaces $V_n$ (`mraSubmodule`), similarity-conjugated $\varphi_{A_0}$ and $\psi_{A_0}$ (`simScalingPhi`, `simWaveletPsi`), Theorem 10.1 (`mra_summary_theorem`), and the Section 2 `(A)`–`(E)` pipeline (`main_pipeline_parsevalFrameWavelet`). |
| `ExampleOneHaar.lean` | Sections 9 & 11 | One-dimensional Haar telescoping-index counterexample (`not_sum_Icc_neg_add_one_eq_LJ_sub_haar1D`) and Example 1 three-dimensional Haar scaling function $\varphi_{A_0} = \chi_{[0,1)^3}$ and Parseval frame wavelet $\psi_{A_0} = \chi_{Q^+} - \chi_{Q^-}$ (`isParsevalFrameWavelet_example1`, `example1_mra_pipeline_witness`). |
| `ExampleTwoLawton.lean` | Section 11 | Example 2 non-diagonal matrix with $\det A = -2$ (`isExpansive_example2MatA`, `isPartitionTriple_example2MatA`), equivalence of Lawton's equations with the 12-equation system `IsExample2ReducedLawton` (`isFiniteLawtonSolution_example2_iff`), induced Parseval frame wavelet (`isParsevalFrameWavelet_example2_of_reducedLawton`), and Table 1 $< 10^{-10}$ residual verification (`example2TableSol1_residuals_lt`, `example2TableSol2_residuals_lt`). |
