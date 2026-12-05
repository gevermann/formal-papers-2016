# Weak Log Majorization and Determinantal Inequalities (`arXiv:1611.05108v1`)

## Formalization Notes

- **Nonempty index set in Section 1 / Section 3 (`Theorem 1.2`, `Theorem 3.2`, `Remark 3.3`, `Question 3.4`)**: In `arXiv:1611.05108v1`, the matrix family $A_1, \dots, A_m \in \mathbb{P}_n$ is indexed by $1, \dots, m$, which implicitly requires $m \ge 1$ (`hr : 0 < r` in Lean) so that the sums $\sum_{i=1}^m A_i^{-1}$ and $\sum_{i=1}^m (A_i^{(j)})^{-1}$ are positive definite and have strictly positive eigenvalues.
- **Explicit partition parameters**: Block partitions $(n_1, \dots, n_k)$ with $n_1 + \cdots + n_k = n$ are represented explicitly by `m : Fin k → ℕ` together with `hn : ∑ j : Fin k, m j = n`.

## Source & Attribution

- **Title**: *Weak log majorization and determinantal inequalities*
- **Author(s)**: Tin-Yau Tam, Pingping Zhang
- **Copyright**: Copyright © 2016 Tin-Yau Tam, Pingping Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1611.05108 (`arXiv:1611.05108v1`); arXiv math.FA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, lemmas, remarks, counterexamples, and open-problem reductions in `arXiv:1611.05108v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **General convex and matrix infrastructure (`PaperLib/`)**:
  - `PaperLib.Analysis.Convex.WeakLogMajorization`: unsorted weak log-majorization (`Convex.WeaklyLogSubmajorizedBy`), log-majorization (`Convex.LogMajorizedBy`), logarithmic equivalence with weak/strong majorization, softplus product inequality, and the power-mean limit criterion (`Convex.tendsto_powerMean_zero_right`).
  - `PaperLib.Analysis.Matrix.BlockMajorization`: dependent sigma block-diagonal extraction (`Matrix.diagSigmaBlock`), Ky Fan block-diagonal majorization (`Matrix.IsHermitian.eigenvalues₀_diagSigmaBlock_majorizedBy`), Weyl Loewner monotonicity (`Matrix.IsHermitian.eigenvalues₀_le_of_le`), the principal submatrix inverse Loewner inequality (`Matrix.PosSemidef.inv_submatrix_le_submatrix_inv`), and Choi's block-inverse determinant inequality (`Matrix.PosDef.prod_det_sum_inv_sigmaBlock_le_det_sum_inv`).
  - `PaperLib.Analysis.Matrix.HyperbolicPower`: real-spectrum diagonalizable matrices (`Matrix.IsRealSpecDiag`), hyperbolic / positive-spectrum diagonalizable matrices (`Matrix.IsPosSpecDiag`), bijectivity of `exp : 𝔻_n → ℍ_n` (`Matrix.exp_bijOn_isRealSpecDiag`), real powers `X^p` (`Matrix.hyperbolicPow`), hyperbolicity of `A * B` and `C⁻¹ * D` for `A, B, C, D > 0`, block-inverse weak log-majorization, generalized Matic determinantal inequalities, and Wang–Xi–Zhang block dominance.
- **Paper formalization (`Papers/arxiv_1611_05108/`)**:
  - `Papers.arxiv_1611_05108.Hyperbolic`: block partitions on `Fin n` (`diagBlock`, `directSum`, `diagBlocks`), hyperbolic exponential bijection, real powers `X^p`, matrix modulus `|A|`, and singular-value determinant identities.
  - `Papers.arxiv_1611_05108.WeakLogMajorization`: Theorem 2.1 (`eigenvalues₀_directSum_inv_mul_weaklyLogSubmajorizedBy`), Remark 2.4 (`prod_tail_eigenvalues_le`, `det_le_prod_det_diagBlock`), Remark 2.5 (`eigenvalues₀_diagBlock_inv_mul_le`, `zeroPad_eigenvalues₀_diagBlock_inv_mul_le`), Theorem 2.6 (`prod_det_one_add_hyperbolicPow_le`), and Theorem 1.1 / Remark 2.7 (`prod_det_one_add_inv_mul_le`).
  - `Papers.arxiv_1611_05108.Counterexamples`: exact rational certificates for Example 2.2 (`example_2_2_nonblock_weaklyLogSubmajorizedBy_false`), Remark 2.3 (`exists_not_logMajorizedBy_inv_mul`), Example 2.8 (`example_2_8_negative_exponent_false`), Example 2.9 (`example_2_9_nonblock_det_false`), Example 2.10 (`example_2_10_inv_sq_sum_false`, `example_2_10_matrixAbs_sq_false`, `example_2_10_symm_rpow_sq_false`), and Remark 2.11 (`remark_2_11_singularValues_weaklyLogSubmajorizedBy_false`).
  - `Papers.arxiv_1611_05108.ChoiComplement`: Lemma 3.1 (`inv_submatrix_le_submatrix_inv`, `inv_diagBlock_le_diagBlock_inv`), Theorem 1.2 (`choi_prod_det_sum_inv_diagBlock_le`), Theorem 3.2 (`choi_weaklySubmajorizedBy`, `choi_rpow_weaklySubmajorizedBy`), Remark 3.3 (`choi_det_ineq_iff_forall_rpow_pos`), and Question 3.4 (`ChoiWeakLogMajorizationQuestion`, `choi_weakLog_iff_forall_rpow_Ioo`, `choi_weakLog_fin_two`).
