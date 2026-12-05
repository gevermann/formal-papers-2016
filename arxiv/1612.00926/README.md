# Formalization of `arXiv:1612.00926v1`

Lean 4 formalization of Takuya Ikuta and Akihiro Munemasa, *Complex Hadamard matrices attached to even orthogonal schemes of class 4* (`arXiv:1612.00926v1`, 2016-12-03). All theorems, lemmas, definitions, constructions, and proofs in the compiled source are formalized `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.

## Formalization Notes

Formal verification of Takuya Ikuta and Akihiro Munemasa, *Complex Hadamard matrices attached to even orthogonal schemes of class 4* (`arXiv:1612.00926v1`, 2016-12-03, the source archive), surfaced four typographical discrepancies in the compiled LaTeX source (`20161203-arXiv.tex` up to `\end{document}`, and `appendix.tex`). Each is amended in the main formalization and refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_1612_00926/Errata.lean`.

### 1. Sign Discrepancy in $P_{2,3}$ (`20161203-arXiv.tex:102`)

- **Printed expression**: Equation (1) at `20161203-arXiv.tex:102` prints row $2$, column $3$ of the first eigenmatrix as $-(q - 1)(q^{m - 1} - 1)$.
- **Discrepancy and repair**: For any association scheme, every nontrivial row $k \neq 0$ of the first eigenmatrix satisfies $\sum_{i=0}^d P_{k,i} = 0$. With the printed minus sign, row $2$ sums to $-2(q - 1)(q^{m - 1} - 1) < 0$ for all $q \ge 4$ and $m \ge 2$, whereas the appendix (`appendix.tex:26`) writes `+(r-1)*(q-1)`. The corrected entry is $P_{2,3} = +(q - 1)(q^{m - 1} - 1)$, matching the concrete $4$-class symplectic-trace scheme on $F^{2m} \setminus \{0\}$ (`SymplecticTrace.lean`).
- **Counterexample and formalization**:
  - `Papers.arxiv_1612_00926.sum_row_two_sympTraceEigenmatrixPrinted` & `Papers.arxiv_1612_00926.erratum_eigenmatrix_printed_impossible`: proves `firstEigenmatrix A E ≠ sympTraceEigenmatrixPrinted q m` for every association scheme realizing `(0 : Fin 5)` when $q \ge 4$ and $m \ge 2$.
  - `Papers.arxiv_1612_00926.erratum_eigenmatrix_printed_f4_two_witness`: constructs a concrete $(q, m) = (4, 2)$ scheme on `SympVertex (GaloisField 2 2) 2` ($|X| = 255$) where `firstEigenmatrix A E 2 3 = 9 ≠ -9 = sympTraceEigenmatrixPrinted 4 2 2 3`.
  - Amended in `sympTraceEigenmatrix` (`SymplecticTrace.lean`), certified by `sympTraceAdj_exists_firstEigenmatrix`.

### 2. Entry Discrepancy in $B_1[4, 2]$ (`20161203-arXiv.tex:592`)

- **Printed expression**: At `20161203-arXiv.tex:592`, the intersection matrix $B_1 = (p_{1,j}^k)$ prints row $4$, column $2$ ($p_{1,4}^2$) as $(q - 4)/2$.
- **Discrepancy and repair**: By commutativity $p_{1,4}^2 = p_{4,1}^2$, row $1$ column $2$ of $B_4$ (`20161203-arXiv.tex:610`) and the Magma matrix `B1` (`appendix.tex:83`) both give $(q - 2)/2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_1612_00926.erratum_B1_42_ne`: proves for every $4$-class symmetric association scheme realizing `sympTraceEigenmatrix q m` ($q \ge 4$, $m \ge 2$) that `(intersectionNumber A 1 4 2 : ℂ) = ((q : ℂ) - 2) / 2` and `≠ ((q : ℂ) - 4) / 2`.
  - `Papers.arxiv_1612_00926.erratum_B1_42_f4_two_witness`: concrete $(q, m) = (4, 2)$ witness on `SympVertex (GaloisField 2 2) 2` giving `intersectionNumber A 1 4 2 = 1 ≠ 0`.
  - Amended in `sympTraceIntersection` (`SymplecticTrace.lean`) and `sympTraceIntRational` (`Defs.lean`).

### 3. Constant-Term Discrepancy in Appendix Magma `fa21` (`appendix.tex:140`)

- **Printed expression**: In the Case (i) Magma check for the First Claim (`appendix.tex:140`), the quadratic minimal polynomial of $w_2$ is written as `fa21 := a02D1 * w2^2 - a02N1 * w2 + 1` (with `a02D1 = q^{2m}` and `a02N1 = -(2 q^{2m} - 4)`), leading to the spurious degree-$6$ factor `5*qm^6 - 90*qm^4 + 313*qm^2 - 128` reported at `appendix.tex:149-150, 177`.
- **Discrepancy and repair**: The actual minimal polynomial of $w_2$ is `a02D1 * w2^2 - a02N1 * w2 + a02D1`, i.e., $q^{2m} w_2^2 + 2(q^{2m} - 2) w_2 + q^{2m} = 0$ (matching Theorem 1(i) at `20161203-arXiv.tex:152`). With `+ 1` instead of `+ a02D1`, `fa21` evaluates to $1 - q^{2m} \neq 0$ on every Case (i) root $w_2$, and `5 q^{6m} - 90 q^{4m} + 313 q^{2m} - 128` never vanishes for $q \ge 4$, $m \ge 2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_1612_00926.erratum_appendix_fa21_ne_zero`: proves that for all $q \ge 4$, $m \ge 2$, and every Case (i) root $w_2$, `magmaFa21Printed q m w₂ = 1 - (q : ℂ) ^ (2 * m) ≠ 0` and `magmaSpuriousDeg6 q m ≠ 0`.
  - `Papers.arxiv_1612_00926.erratum_appendix_fa21_f4_two_witness`: explicit $(q, m) = (4, 2)$ witness $w_2 = -127/128 + i \sqrt{255}/128$ of unit modulus satisfying Theorem 1(i) with `magmaFa21Printed 4 2 w₂ = -255 ≠ 0`.
  - Our formalization of the First and Second Claims (`NomuraClassification.lean`) uses the true Case (i) quadratic and proves nonvanishing directly for all $q \ge 4$ and $m \ge 2$.

### 4. Index Discrepancy in Appendix Magma `sl(l)` (`appendix.tex:181`)

- **Printed expression**: In the Case (ii) Magma check for the Second Claim (`appendix.tex:180-183`), `sl := function(l)` sums `pijk(i, j, 1) * pijk(4, k, i) * alpha2(i)^2 / (alpha2(j) * alpha2(k))` with hardcoded third argument `1` in `pijk(i, j, 1)` rather than `l` (`pijk(i, j, l)` as in `tl(l)` at `appendix.tex:174` and `20161203-arXiv.tex:746`).
- **Discrepancy and repair**: On genuine Case (ii) weights $w$, `secondClaim_tripleSum_eq_one` (`NomuraClassification.lean`) shows the $\ell$-indexed sum is indeed invariant across $\ell \in \{1, 2, 3\}$, so `sl(l)` happened to give the same value as the $\ell = 1$ sum in `appendix.tex:184-185`; however, as a general function of $w$ and $\ell$, replacing $\ell$ by $1$ alters the value at $\ell = 3$.
- **Counterexample and formalization**:
  - `Papers.arxiv_1612_00926.erratum_appendix_sl_f4_two_witness`: demonstrates on $(q, m) = (4, 2)$ with the unimodular vector `w = ![1, 1, 1, -1, 1]` at `l = 3` that `magmaSlPrinted 4 2 w = 150 ≠ 102 = magmaSlTrue 4 2 w 3`.
  - `NomuraClassification.lean` (`sum_filter_four_dotProduct_nomuraVector`, `secondClaim_tripleSum_eq_one`, `secondClaim_sum_of_caseOne`, `secondClaim_sum_of_caseTwo`) uses the faithful $l$-indexed sum `sympTraceIntRational q m i j l` and explicitly proves invariance over $l \in \{1, 2, 3\}$.

## Source & Attribution

- **Title**: *Complex Hadamard matrices attached to even orthogonal schemes of class 4*
- **Author(s)**: Takuya Ikuta, Akihiro Munemasa
- **Copyright**: Copyright © 2016 Takuya Ikuta, Akihiro Munemasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.00926 (`arXiv:1612.00926v1`, 2016-12-03); arXiv math.CO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes the complete mathematical development of Sections 1–4 of `20161203-arXiv.tex` (up to `\end{document}`) together with the scheme construction, rational intersection-number tables $B_0, \dots, B_4$, ideal-elimination identities underlying Appendix A (`appendix.tex`), and repairs/counterexamples for four typographical discrepancies (detailed in `## Formalization Notes`). Non-theorem experimental motivation paragraphs in Section 1 (discussing small-$(q, m)$ numerical searches for $a_{0,4} \neq 2$ and degree-$4$ $a_{0,1}$) are background remarks outside the proved claims.
- **Upstream Foundations**: Built on `Mathlib` and the reusable `PaperLib` modules:
  - `PaperLib.Combinatorics.AssociationScheme.{Defs,BoseMesner,Eigenmatrix,CoherentConfig}`
  - `PaperLib.Combinatorics.SpectralGraph.UniformMixing`
  - `PaperLib.Combinatorics.HadamardMatrix.TypeII`
  - `PaperLib.Combinatorics.Design.HadamardMatrix.NomuraAlgebra`

## Module Map

| Module | Summary | Key Public Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_1612_00926.SymplecticTrace` | Concrete 4-class symplectic-trace scheme on $F^{2m} \setminus \{0\}$ (`CharP F 2`, `q ≥ 4`, `m ≥ 2`), valencies, $B_i$, eigenmatrix $P$ | `sympTraceAdj`, `sympTraceEigenmatrix`, `sympTraceAdj_isSymmAssociationScheme`, `sympTraceAdj_intersectionNumber`, `sympTraceAdj_valency`, `sympTraceAdj_exists_firstEigenmatrix`, `exists_sympTraceAdj_f4_two` |
| `Papers.arxiv_1612_00926.Defs` | Bose--Mesner matrices $W = \sum w_j A_j$, Type-II polynomials $e_k$, $10$-variable ring $R$ & ideals $\mathcal{I}, \mathcal{I}_1, \dots, \mathcal{I}_4$, parameters $a_{0,1}, a_{0,2}, a_{1,2}, w_2$, reconstruction | `schemeMatrix`, `typeIIPoly`, `schemeIdeal`, `schemeIdealOne`, `schemeIdealTwo`, `schemeIdealThree`, `schemeIdealFour`, `paramA01`, `paramA02`, `paramA12`, `paramW2`, `sympTraceIntRational`, `card_eq_of_firstEigenmatrix`, `intersectionNumber_eq_sympTraceIntRational` |
| `Papers.arxiv_1612_00926.IdealElimination` | Lemmas 1–5 and Theorem 1 (i)–(ii) | `lemma1_ratio_reconstruction`, `lemma1_norm_eq`, `lemma2_typeII_boseMesner`, `lemma2_isHadamard_smul`, `lemma3_a12`, `lemma4_caseOne`, `lemma5_a02_a03`, `lemma5_caseTwo`, `isHadamard_of_caseOne`, `isHadamard_of_caseTwo`, `theorem1_i`, `theorem1_ii`, `theorem1` |
| `Papers.arxiv_1612_00926.NomuraClassification` | Lemma 6, First & Second Claims on $R_0 \cup R_4$ classes and $R_4$-fibers, Theorem 2 for Cases (i) & (ii) | `lemma6_nomuraSubalgebra_isSymm_of_caseOne`, `lemma6_nomuraSubalgebra_isSymm_of_caseTwo`, `firstClaim_reachable_of_caseOne`, `firstClaim_reachable_of_caseTwo`, `secondClaim_exists_adj_of_caseOne`, `secondClaim_exists_adj_of_caseTwo`, `jonesGraph_reachable_offDiag_of_caseOne`, `jonesGraph_reachable_offDiag_of_caseTwo`, `theorem2_caseOne`, `theorem2_caseTwo` |
| `Papers.arxiv_1612_00926.Errata` | Universal refutations and `(q, m) = (4, 2)` counterexamples for the 4 compiled source discrepancies | `erratum_eigenmatrix_printed_impossible`, `erratum_eigenmatrix_printed_f4_two_witness`, `erratum_B1_42_ne`, `erratum_B1_42_f4_two_witness`, `erratum_appendix_fa21_ne_zero`, `erratum_appendix_fa21_f4_two_witness`, `erratum_appendix_sl_f4_two_witness` |
| `Papers.arxiv_1612_00926.SchemeWitness` | Unified Theorem 2 and explicit `255 × 255` non-vacuity witnesses on `SympVertex (GaloisField 2 2) 2` | `theorem2`, `theorem2_of_theorem1`, `schemeWitness_caseOne_f4_two`, `schemeWitness_caseTwo_f4_two` |

## Source-to-Lean Result Index

| Source Result | Lean Declaration(s) |
|:--- |:--- |
| Equation (1) (`20161203-arXiv.tex:99-106`) | `sympTraceEigenmatrix`, `sympTraceAdj_isSymmAssociationScheme`, `sympTraceAdj_exists_firstEigenmatrix` (sign at `P_{2,3}` repaired; see `## Formalization Notes`) |
| Lemma 1 (`20161203-arXiv.tex:281-325`) | `lemma1_ratio_reconstruction`, `lemma1_norm_eq` |
| Lemma 2 (`20161203-arXiv.tex:357-386`) | `lemma2_typeII_boseMesner`, `lemma2_isHadamard_smul` |
| Lemma 3 (`20161203-arXiv.tex:459-467`) | `symVar_a12_mem_schemeIdealOne`, `lemma3_a12`, `lemma3_a12_pairRatioSum` |
| Lemma 4 (`20161203-arXiv.tex:470-489`) | `lemma4_a03`, `lemma4_caseOne` |
| Lemma 5 (`20161203-arXiv.tex:493-513`) | `lemma5_a02_a03`, `lemma5_caseTwo` |
| Theorem 1 (`20161203-arXiv.tex:143-164, 515-559`) | `isHadamard_of_caseOne`, `isHadamard_of_caseTwo`, `theorem1_i`, `theorem1_ii`, `theorem1` |
| Intersection Matrices $B_0, \dots, B_4$ (`20161203-arXiv.tex:578-615`) | `sympTraceIntersection`, `sympTraceIntRational`, `intersectionNumber_eq_sympTraceIntRational` (`B_1[4, 2]` repaired; see `## Formalization Notes`) |
| Lemma 6 (`20161203-arXiv.tex:617-652`) | `lemma6_nomuraSubalgebra_isSymm_of_caseOne`, `lemma6_nomuraSubalgebra_isSymm_of_caseTwo` |
| Theorem 2, First & Second Claims (`20161203-arXiv.tex:169-174, 664-761`) | `firstClaim_reachable_of_case{One,Two}`, `secondClaim_exists_adj_of_case{One,Two}`, `theorem2_caseOne`, `theorem2_caseTwo`, `theorem2`, `theorem2_of_theorem1` |
| Joint non-vacuity (`(q, m) = (4, 2)`, `|X| = 255`) | `schemeWitness_caseOne_f4_two`, `schemeWitness_caseTwo_f4_two` |
