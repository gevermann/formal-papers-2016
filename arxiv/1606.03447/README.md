# On Pfaffian and Determinant of One Type of Skew Centrosymmetric Matrices

Lean 4 formalization of Fatih Yilmaz, Tomohiro Sogabe, and Emrullah Kirklar, *On Pfaffian and
determinant of one type of skew centrosymmetric matrices* (`arXiv:1606.03447v1`, 2016-06-10;
source TeX in `main.tex`).

## Formalization Notes

Verified discrepancies between the compiled preprint (`main.tex`,
`arXiv:1606.03447v1`) and the formalized results in `namespace Papers.arxiv_1606_03447`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 1, defining formula for skew-centrosymmetric matrices (`main.tex`, line 93)**
   - **Printed text**: States that $A$ is skew-centrosymmetric if $A = -A J A^{-1}$.
   - **Exact statement**: The intended condition is $A = -J A J^{-1}$ (equivalently
     $-(J A J) = A$, formalized as `IsSkewCentrosymmetric` and
     `isSkewCentrosymmetric_iff_neg_mul_inv` in `Defs.lean`).
   - **Witness**: `erratum_sec1_skewCentrosymmetric_formula` (`Defs.lean`) shows that over
     $\mathbb{Z}$, $M = \mathcal{F}_2(1, 1)$ is invertible and skew-centrosymmetric under
     $-(J M J) = M$, whereas $M \neq -(M J M^{-1})$.

2. **Section 2, entry `(3, 2)` of $\mathcal{M}_{2t}$ (`main.tex`, line 242, equation (3))**
   - **Printed text**: Displays row $3$, column $2$ ($1$-indexed; `(2, 1)` in $0$-indexed
     coordinates) of $\mathcal{M}_{2t}$ as $a$.
   - **Exact statement**: As a leading principal submatrix of the skew-symmetric matrix
     $\mathcal{F}_{2t+2}$ whose `(1, 2)` entry is $a$, entry `(2, 1)` of $\mathcal{M}_{2t}$
     equals $-a$ for all $t \ge 2$ (`submatrixM_two_one_eq_neg` in `Pfaffian.lean`, giving
     $-1 \neq 1$ at $a = 1 \in \mathbb{Z}$). The subsequent first-row Pfaffian expansion
     equation (4) (`pfaffian_submatrixM_succ`) deletes rows and columns $0$ and $1$ ($0$-indexed)
     and is unaffected.

3. **Section 2, Corollary 5 initial condition (`main.tex`, line 262)**
   - **Printed text**: States $f_n = (-1)^{n-1} b f_{n-1} + a^2 f_{n-2}$ with $f_{-1} = 0$ and
     $f_1 = 1$.
   - **Exact statement**: Definition 3 and Theorem 4 specify $f_{-1} = 0$, $f_0 = 1$, and
     $f_1 = b$. With $f_0 = 1$, the decoupled recurrence holds for all $k \ge 1$
     (`recF_eq_signed_rec` and `pfaffian_skewCentroF_rec` in `Pfaffian.lean`).
   - **Witnesses**: At $(a, b) = (1, 2)$ over $\mathbb{Z}$, `erratum_cor1_f_one_ne_one` verifies
     $f_1(1, 2) = \mathrm{Pf}(\mathcal{F}_2(1, 2)) = 2 \neq 1$, and
     `erratum_cor1_no_seq_with_f_one_eq_one` proves that no sequence $h : \mathbb{Z} \to \mathbb{Z}$
     satisfies $h(-1) = 0$, $h(1) = 1$, and the $k \ge 1$ recurrence simultaneously.

4. **Section 3, boundary case $k = 1$ in $\det(\mathcal{F}_{2k}) = \det(\mathcal{T}_k)$ (`main.tex`, lines 281–291)**
   - **Printed text**: Identifies $\det(\mathcal{F}_{2k})$ with $\det(\mathcal{T}_k)$, whose top-left
     and bottom-right diagonal entries are written as $-a^2 + b^2$.
   - **Exact statement**: For $k = 0$ and all $k \ge 2$,
     $A_k(a)^2 + b^2 I_k = \mathcal{T}_k(a, b)$ (`blockA_sq_add_smul_one_eq_twoTridiagT`) and
     $\det(\mathcal{F}_{2k}) = \det(\mathcal{T}_k)$ (`det_skewCentroF_eq_det_twoTridiagT`). At
     $k = 1$, $A_1(a) = 0$, so $\det(\mathcal{F}_2(a, b)) = b^2$ (`det_skewCentroF_one`) whereas
     $\det(\mathcal{T}_1(a, b)) = -a^2 + b^2$.
   - **Witness**: `erratum_sec3_det_skewCentroF_one_ne_det_twoTridiagT` (`Determinant.lean`) shows
     that at $k = 1$, $(a, b) = (1, 1)$ over $\mathbb{Z}$, $\det(\mathcal{F}_2(1, 1)) = 1$ while
     $\det(\mathcal{T}_1(1, 1)) = 0$.

5. **Section 3, matrix symbol in parity block diagonalizations (`main.tex`, lines 323 and 365)**
   - **Printed text**: Both block-diagonalization displays write $P^T \mathcal{F}_k P$ for the
     permuted matrix equated with $\mathrm{diag}(H_{(k-1)/2}, K_{(k+1)/2})$ (odd $k$) and
     $\mathrm{diag}(N_{k/2}, Q_{k/2})$ (even $k$).
   - **Exact statement**: The conjugated $k \times k$ matrix is $\mathcal{T}_k$, not
     $\mathcal{F}_k$ (`parityPermMatrix_mul_twoTridiagT_odd` and
     `parityPermMatrix_mul_twoTridiagT_even` in `Determinant.lean`).
   - **Witness**: Even in even dimension $4 \times 4$ ($k = 4$),
     `erratum_sec3_perm_matrix_F_ne_blockDiag` (`Determinant.lean`) proves that no permutation
     $\sigma \in S_4$ conjugates $\mathcal{F}_4(1, 0)$ over $\mathbb{Z}$ to
     $\mathrm{diag}(N_2(1, 0), Q_2(1, 0))$, because $\mathcal{F}_4$ has zero diagonal while
     $N_2(1, 0)$ has `(0, 0)` entry $-2$.

6. **Section 3, boundary cases $k = 1, 3$ in the `recW` formulas for $\det(K_{(k+1)/2})$ and odd $\det(\mathcal{F}_{2k})$ (`main.tex`, lines 402–403 and 424–428)**
   - **Printed text**: Unconditionally expresses $\det(K_{(k+1)/2})$ (and hence odd
     $\det(\mathcal{F}_{2k})$) for odd $k$ as
     $(-a^2 + b^2)^2 w_{(k-3)/2} - 2 a^4 (-a^2 + b^2) w_{(k-5)/2} + a^8 w_{(k-7)/2}$ with
     $w_0 = 1$ and $w_{-1} = 0$ (leaving $w_{-2}$ unspecified; extended by $w_i = 0$ for $i < 0$
     in `recW`).
   - **Exact statement**: The `recW` expansion for $\det(K_m)$ holds for all $m \ge 3$
     (`det_tridiagK_eq_recW` in `Tridiagonal.lean`), and the resulting $\det(\mathcal{F}_{2k})$
     formula holds for all odd $k \ge 5$ (`det_skewCentroF_of_odd_eq_recW` in `Determinant.lean`).
     At $m = 1$ ($k = 1$), $\det(K_1) = -a^2 + b^2$ (`det_tridiagK_one`) and
     $\det(\mathcal{F}_2) = b^2$ (`det_skewCentroF_one`); at $m = 2$ ($k = 3$),
     $\det(K_2) = (-a^2 + b^2)^2 - a^4$ (`det_tridiagK_two`) and
     $\det(\mathcal{F}_6) = w_1 ((-a^2 + b^2)^2 - a^4)$ (`det_skewCentroF_three`).
   - **Witnesses**: At $(a, b) = (1, 1)$ over $\mathbb{Z}$,
     `erratum_sec3_det_tridiagK_two_ne_formula` (`Tridiagonal.lean`) proves
     $\det(K_2(1, 1)) = -1 \neq 0$, and `erratum_sec3_det_skewCentroF_three_ne_formula`
     (`Determinant.lean`) proves $\det(\mathcal{F}_6(1, 1)) = 1 \neq 0$.

## Source & Attribution

- **Title**: *On Pfaffian and determinant of one type of skew centrosymmetric matrices*
- **Author(s)**: Fatih Yilmaz, Tomohiro Sogabe, Emrullah Kirklar
- **Copyright**: Copyright © 2016 Fatih Yilmaz, Tomohiro Sogabe, Emrullah Kirklar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.03447 (`arXiv:1606.03447v1`); arXiv math.NT (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- Every compiled definition, construction, example, recurrence, determinant reduction, and tabular
  identity in `main.tex` (`arXiv:1606.03447v1`) is formalized and
  proved in `namespace Papers.arxiv_1606_03447` **under standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic
  imports.
- Six typographical or boundary discrepancies in the source preprint (`arXiv:1606.03447v1`) are
  documented alongside compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_1606_03447/Defs.lean` | `IsSkewCentrosymmetric`, generator blocks `blockA`/`blockB`, `skewCentroF`/`skewCentroG`, coupled recurrences `recF`/`recG` |
| `Papers/arxiv_1606_03447/Pfaffian.lean` | Bordered submatrix `submatrixM`, Section 2 Theorem 4 & Corollary 5, Cayley determinant-square identity, Lucas-sequence bridge |
| `Papers/arxiv_1606_03447/Tridiagonal.lean` | $2$-tridiagonal matrix `twoTridiagT`, tridiagonal blocks `tridiagH`/`tridiagK`/`tridiagN`/`tridiagQ`, recurrence `recW`, tridiagonal determinant formulas |
| `Papers/arxiv_1606_03447/Determinant.lean` | Section 3 block-determinant reduction, parity permutation `parityPerm`/`parityPermMatrix`, block diagonalization, and final `recW` formulas |
| `Papers/arxiv_1606_03447/Examples.lean` | Section 4 Fibonacci, Pell, and Jacobsthal specializations and concrete Tables 1 and 2 over commutative rings and $\mathbb{C}$ |

## Main Results

- **Skew-centrosymmetric block structure (`Defs.lean`)**: `IsSkewCentrosymmetric`,
  `isSkewCentrosymmetric_iff_apply_rev`, `isSkewCentrosymmetric_iff_neg_mul_inv`,
  `commute_blockA_blockB`, `blockB_mul_smul_neg_one_pow_blockB`, `isSkewCentrosymmetric_skewCentroF`,
  `recF_rec`, `recG_rec`, `recG_eq_recF_neg`, `recG_natCast_eq_neg_one_pow_mul_recF`.
- **Section 2 Pfaffians & Lucas closed forms (`Pfaffian.lean`)**: `skewCentroF_five_eq`,
  `pfaffian_submatrixM_succ`, `pfaffian_skewCentroF_add_two`, `pfaffian_skewCentroF`,
  `pfaffian_skewCentroG`, `det_skewCentroF_eq_recF_sq`, `recF_eq_signed_rec`,
  `pfaffian_skewCentroF_rec`, `pfaffian_skewCentroF_eq_signed_lucasU`,
  `det_skewCentroF_eq_lucasU_sq`.
- **Section 3 Tridiagonalization & Determinants (`Tridiagonal.lean`, `Determinant.lean`)**:
  `det_tridiagH_eq_recW`, `det_tridiagN_eq_recW`, `det_tridiagQ_eq_recW`, `det_tridiagK_one`,
  `det_tridiagK_two`, `det_tridiagK_eq_recW`, `blockA_sq_add_smul_one_eq_twoTridiagT`,
  `det_skewCentroF_eq_det_twoTridiagT`, `parityPermMatrix_mul_twoTridiagT_odd`,
  `parityPermMatrix_mul_twoTridiagT_even`, `det_skewCentroF_of_odd_eq_recW`,
  `det_skewCentroF_three`, `det_skewCentroF_of_even_eq_recW`.
- **Section 4 Tables 1 & 2 (`Examples.lean`)**: `pfaffian_skewCentroF_complex_fib`,
  `pfaffian_skewCentroF_complex_pell`, `pfaffian_skewCentroF_complex_jacobsthal`,
  `table1_fib_cases`, `table1_pell_cases`, `table1_jacobsthal_cases`, `table1_summary`,
  `table2_fib_cases`, `table2_pell_cases`, `table2_jacobsthal_cases`, `table2_summary`.
