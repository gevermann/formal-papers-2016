# Formalization of `arXiv:1609.06976v1`: *Matrices about the lattice paths*

## Formalization Notes

The notes below record two formula discrepancies in Section 5 of Jishe Feng, *"Matrices about the lattice paths"* (`main.tex`, `arXiv:1609.06976v1`), together with compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_1609_06976/Errata.lean) and amended theorems in [`SubdiagonalSchroder.lean`](Papers/arxiv_1609_06976/SubdiagonalSchroder.lean).

### 1. Missing `(n - r)` factor in Eq. (23) (`main.tex:547–549`, `arXiv:1609.06976v1`)

**Printed statement.**
$$S_n = R(n, n) = 2^n + \sum_{r=0}^{n-1} \left[\frac{r 2^r}{n - r + 1} \binom{n}{r} \binom{n - 1}{r}\right].$$

**Discrepancy.** The factor $(n - r)$ is missing from the denominator of each summand. When $n \in \{0, 1, 2\}$, every nonzero term has $n - r = 1$ (empty sum at $n = 0$, $r = 0$ vanishes at $n = 1$, and at $n = 2$ only $r = 1$ is nonzero with $2 - 1 = 1$), so the printed expression coincides with $S_0 = 1$, $S_1 = 2$, and $S_2 = 6$. At $n = 3$, however, the printed formula evaluates to
$$2^3 + \frac{0}{4}\binom{3}{0}\binom{2}{0} + \frac{1 \cdot 2}{3}\binom{3}{1}\binom{2}{1} + \frac{2 \cdot 4}{2}\binom{3}{2}\binom{2}{2} = 8 + 0 + 4 + 12 = 24,$$
whereas the large Schröder number is $S_3 = R(3, 3) = 22$ (matching Table 4 in `main.tex:474`).

**Lean verification.**
- Counterexample at $n = 3$: `Papers.arxiv_1609_06976.gf2_source_counterexample_at_three` (`24 ≠ 22`).
- Coincidence check for $n \le 2$: `Papers.arxiv_1609_06976.gf2_source_matches_le_two`.
- Amended statement (for all $n \in \mathbb{N}$): `Papers.arxiv_1609_06976.largeSchroder_eq_two_pow_add_sum_repaired`, proving
  $$S_n = 2^n + \sum_{r=0}^{n-1} \frac{r 2^r}{(n - r)(n - r + 1)} \binom{n}{r} \binom{n - 1}{r}.$$

### 2. Index-shifted coefficients in Eq. (29) (`main.tex:572–574`, `arXiv:1609.06976v1`)

**Printed statement.**
$$(n + 2) S_{n + 2} = 3(2n + 1) S_{n + 1} - (n - 1) S_n.$$

**Discrepancy.** The polynomial coefficients $(n + 2)$, $3(2n + 1)$, and $(n - 1)$ correspond to the shifted triple $(S_{n + 1}, S_n, S_{n - 1})$ rather than $(S_{n + 2}, S_{n + 1}, S_n)$. With $S_0 = 1$, $S_1 = 2$, $S_2 = 6$, $S_3 = 22$, and $S_4 = 90$:
- At $n = 0$: LHS $= 2 S_2 = 12$, whereas RHS $= 3(1) S_1 - (-1) S_0 = 7$.
- At $n = 1$: LHS $= 3 S_3 = 66$, whereas RHS $= 3(3) S_2 - 0 \cdot S_1 = 54$.
- At $n = 2$: LHS $= 4 S_4 = 360$, whereas RHS $= 3(5) S_3 - 1 \cdot S_2 = 324$.

**Lean verification.**
- Counterexamples at $n = 0, 1, 2$: `Papers.arxiv_1609_06976.s32_source_counterexample_at_zero`, `Papers.arxiv_1609_06976.s32_source_counterexample_at_one`, and `Papers.arxiv_1609_06976.s32_source_counterexample_at_two`.
- Amended statements:
  - `Papers.arxiv_1609_06976.largeSchroder_three_term_recurrence_repaired` (for all $n \in \mathbb{N}$): $(n + 3) S_{n + 2} = 3(2n + 3) S_{n + 1} - n S_n$.
  - `Papers.arxiv_1609_06976.largeSchroder_three_term_recurrence_shifted` (for all $n \ge 1$): $(n + 2) S_{n + 1} = 3(2n + 1) S_n - (n - 1) S_{n - 1}$.

## Source & Attribution

- **Title**: *Matrices about the lattice paths*
- **Author(s)**: Jishe Feng
- **Copyright**: Copyright © 2016 Jishe Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1609.06976v1 (`arXiv:1609.06976v1`); arXiv math.CO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, tables, propositions, and theorems in Sections 1–5 of Jishe Feng, *"Matrices about the lattice paths"* (`main.tex`, `arXiv:1609.06976v1`). Every theorem is proved inside `namespace Papers.arxiv_1609_06976` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom declarations.

Two formula discrepancies in Section 5 of the preprint are disproved via compiling counterexamples in [`Errata.lean`](Papers/arxiv_1609_06976/Errata.lean) (see `## Formalization Notes`) and formalized in amended form in [`SubdiagonalSchroder.lean`](Papers/arxiv_1609_06976/SubdiagonalSchroder.lean):
- Eq. (23) (`main.tex:547–549`) omits the factor `(n - r)` in the denominator inside the sum, failing at $n = 3$ ($24 \neq 22 = S_3$); repaired in `largeSchroder_eq_two_pow_add_sum_repaired`.
- Eq. (29) (`main.tex:572–574`) mis-aligns the polynomial coefficients with $S_{n+2}, S_{n+1}, S_n$, failing at $n = 0, 1, 2$; repaired in `largeSchroder_three_term_recurrence_repaired` and `largeSchroder_three_term_recurrence_shifted`.

In Theorem 10 (`main.tex:494`), the typographical hypothesis slip "$q \ge q$" is formalized as "$p \ge q$" in accordance with the section's standing subdiagonal definition (`main.tex:460`).

## Canonical Carriers and Reused Infrastructure

All paper constructions and theorem statements use canonical shared types and recurrences:
- Lattice steps, paths, and subdiagonal filters: `Combinatorics.DelannoyStep`, `Combinatorics.delannoyPaths`, `Combinatorics.rectPaths`, `Combinatorics.IsSubdiagonalPath`, `Combinatorics.subdiagRectPaths`, and `Combinatorics.subdiagDelannoyPaths` ([`Subdiagonal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LatticePath/Subdiagonal.lean), [`Delannoy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/Delannoy.lean)).
- Combinatorial sequences and matrices: `Nat.delannoyNumber`, `Nat.trinomial`, `catalan`, `Nat.largeSchroder`, and the lower-triangular Pascal matrix `Matrix.pascal` ([`Trinomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/Multinomial/Trinomial.lean), [`Schroder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LatticePath/Schroder.lean)).
- The paper's matrices $Q_n$ (`rectPathMatrix`) and $K_n$ (`delannoyMatrix`) are defined directly from the cardinalities of `Combinatorics.rectPaths` and `Combinatorics.delannoyPaths`.

## Section-to-Module Map

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (Pascal minor $P_n$, `rectPaths`, Eq. (1), Theorem 1, Table 1, Propositions 2–4, Eqs. (2)–(6)) | [`RectangularPaths.lean`](Papers/arxiv_1609_06976/RectangularPaths.lean) | `card_rectPaths_last_step_recurrence`, `rectPathsEquivPowersetCard`, `rectPath_count_eq_choose`, `rectPathMatrix`, `rectPathMatrix_symm`, `rectPathMatrix_recurrence`, `rectPathMatrix_row_sum`, `rectPathMatrix_eq_pascal_mul_transpose`, `sum_choose_mul_choose_eq_choose`, `sum_choose_sq_eq_centralBinom` |
| Sec. 3 (Table 2, `subdiagRectPaths`, Theorem 5, Eq. (7), Eqs. (8)–(9), Catalan Eqs. (10)–(12)) | [`SubdiagonalRectCatalan.lean`](Papers/arxiv_1609_06976/SubdiagonalRectCatalan.lean) | `subdiagRect_reflection_sub`, `subdiagRect_ballot_rat`, `subdiagRect_ballot_nat`, `subdiagRect_recurrence`, `subdiagRect_col_sum`, `subdiagRect_diag_eq_catalan`, `catalan_eq_split_choose_rat`, `catalan_eq_sum_ballot_rat`, `catalan_eq_two_div_choose_rat` |
| Sec. 4 (`delannoyPaths`, Eq. (13), Table 3, Theorems 6–8, Eqs. (14)–(16), Proposition 9, Eq. (17)) | [`DelannoyPaths.lean`](Papers/arxiv_1609_06976/DelannoyPaths.lean) | `card_delannoyPaths_last_step_recurrence`, `delannoyMatrix`, `delannoyMatrix_symm`, `delannoy_trinomial_sum`, `delannoy_multinomial_sum`, `delannoy_factorial_div_sum`, `delannoy_choose_add_sum`, `delannoy_choose_mul_two_pow_sum`, `delannoyMatrix_eq_pascal_mul_diag_mul_transpose` |
| Sec. 5 (Table 4, `subdiagDelannoyPaths`, Theorem 10, Eqs. (18)–(21), Eq. (22), repaired Eq. (23), Proposition 11, Eqs. (24)–(28), repaired Eq. (29)) | [`SubdiagonalSchroder.lean`](Papers/arxiv_1609_06976/SubdiagonalSchroder.lean) | `subdiagDelannoy_reflection_sub`, `subdiagDelannoy_eq_sub_trinomial`, `subdiagDelannoy_eq_sub_choose_add`, `subdiagDelannoy_eq_sub_choose_mul_two_pow`, `subdiagDelannoy_eq_sum_ballot_trinomial`, `largeSchroder_eq_sum_ballot_trinomial`, `largeSchroder_eq_two_pow_add_sum_repaired`, `subdiagDelannoy_recurrence`, `largeSchroder_eq_diag_add_pred`, `subdiagDelannoy_eq_two_mul_sum_add`, `largeSchroder_eq_two_mul_sum`, `largeSchroder_catalan_conv_recurrence`, `largeSchroder_three_term_recurrence_repaired`, `largeSchroder_three_term_recurrence_shifted` |
| Sec. 5 Discrepancy Counterexamples (Eqs. (23) and (29)) | [`Errata.lean`](Papers/arxiv_1609_06976/Errata.lean) | `gf2_source_counterexample_at_three`, `gf2_source_matches_le_two`, `s32_source_counterexample_at_zero`, `s32_source_counterexample_at_one`, `s32_source_counterexample_at_two` |

## Verification

All modules build cleanly and pass the repository linter, module-system check, and axiom check (under standard Lean axioms):

```bash
lake build --no-ansi -q Papers_arxiv_1609_06976
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1609_06976
lake exe axioms --module Papers.arxiv_1609_06976
```
