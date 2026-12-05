# Induction and Analogy in a Problem of Finite Sums (`arXiv:1608.04006v2`)

Lean 4 formalization of Ryan Zielinski, *Induction and Analogy in a Problem of Finite Sums* (`arXiv:1608.04006v2`, submitted 2016-08-13, updated 2019-01-10).

## Source & Attribution

- **Title**: *Induction and Analogy in a Problem of Finite Sums*
- **Author(s)**: Ryan Zielinski
- **Copyright**: Copyright © 2016 Ryan Zielinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.04006 (`arXiv:1608.04006v2`, submitted 2016-08-13, updated 2019-01-10); arXiv math.GM
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical identity, inductive derivation, general conjectured pattern, and exercise from the compiled source (`arXiv:1608.04006v2`) is formalized and proved in `namespace Papers.arxiv_1608_04006` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- The paper's core summation-by-parts identity (Section 3, Eq. (3)), polynomial iterated-sum principle (Section 5), and step-by-step algebraic derivations for $\sum_{k=1}^n k^m$ ($1 \le m \le 9$, Sections 2, 4, 6, 8–11, and Appendix A.1) are proved following the paper's exact method.
- All general patterns left conjectured in the preprint — the Faulhaber factorizations $\sum_{k=1}^n k^{2m} = E_{2m}(T_n)\sum_{k=1}^n k^2$ and $\sum_{k=1}^n k^{2m+1} = O_{2m+1}(T_n)\sum_{k=1}^n k^3$ (Sections 8, 12, 17, 23), the Pascal-triangle coefficient sums and polynomial linear recurrences (Sections 14, 18, 22, Eqs. (63)–(66)) for all $m \ge 1$, and the Section 23 (Final Remarks) alternating basis-expansion representations for all $m \ge 2$ — are proved unconditionally under standard Lean axioms.
- All explicit higher-degree relations, divisibility deductions, formulas, and numerical checks for $E_{10}, O_{11}, E_{12}, O_{13}, E_{14}, E_{16}$ (Sections 14–16, 20, 23) and the Section 19 binomial-coefficient sum identities (both $n = 5$ and general $n$) are proved unconditionally.
- Both mathematical exercises in the Appendix are resolved: the prime divisibility exercise of Appendix A.2 ($p = 2m+1 \mid \sum_{k=1}^m k^2$) is proved for all primes $p > 3$ (`m ≥ 2`) and disproved at $p = 3$ (`m = 1`), and the alternating-sum invariance exercise of Appendix A.3 is proved for all $m \ge 2$ for both $O_{2m+1}$ and $E_{2m}$ (with basis-expansion existence for arbitrary candidates over `Icc 2 (m - 1)` for all $m \ge 3$).
- Two minor typographical discrepancies in `arXiv:1608.04006v2` are documented in `## Formalization Notes` together with compiling Lean counterexamples and proved amended statements.

## Formalization Notes

The following two minor typographical discrepancies were encountered when formalizing the compiled source `main.tex` (`arXiv:1608.04006v2`). Each entry cites the exact compiled section and line location, records a compiling Lean counterexample in [`AppendixAndErrata.lean`](Papers/arxiv_1608_04006/AppendixAndErrata.lean), and points to the proved amended statement.

### 1. Sign flip in an algebraic rearrangement in Section 15.2 (`main.tex` line 1864)

- **Compiled source (`arXiv:1608.04006v2`, Section 15.2, item 2 following Eq. (57), `main.tex` line 1864)**:
  Item 2 writes that $o_9 \cdot 4 - o_7 \cdot 2 = b_3$ "is equivalent to $2 \cdot (o_7 - 2 \cdot o_9) = b_3$."
- **Note**: Factoring out $2$ reverses the sign inside the parentheses: $4 o_9 - 2 o_7 = 2(2 o_9 - o_7) = -2(o_7 - 2 o_9)$. The two equations disagree whenever $b_3 \ne 0$ (for instance at the paper's own values $o_9 = 20, o_7 = 6, b_3 = 68$, where $2(6 - 40) = -68 \ne 68$). The conclusion drawn in item 2 (that $b_3$ is even) remains true.
- **Counterexample**: Formalized in `Papers.arxiv_1608_04006.erratum_sec15_sign_counterexample`.
- **Formalized statement**: `Papers.arxiv_1608_04006.sec15_sign_repaired` proves $o_9 \cdot 4 - o_7 \cdot 2 = b_3 \iff 2(2 o_9 - o_7) = b_3$, and `Papers.arxiv_1608_04006.b3_even_of_system` proves $2 \mid b_3$.

### 2. Inline binomial coefficient examples in Section 18 (`main.tex` line 2163)

- **Compiled source (`arXiv:1608.04006v2`, Section 18, `main.tex` line 2163)**:
  Following the displayed Pascal's triangle, the inline notation examples state $\binom{4}{1} = 2$ and $\binom{4}{4} = 4$ (all subsequent formulas in Sections 18–23 and Appendix A use the standard values $\binom{4}{1} = 4$ and $\binom{4}{3} = 4$, as in $2^3 = \binom{4}{1} + \binom{4}{3}$ on line 2176).
- **Note**: Under standard binomial coefficients, $\binom{4}{1} = 4 \ne 2$ and $\binom{4}{4} = 1 \ne 4$.
- **Counterexample & repaired values**: Formalized in `Papers.arxiv_1608_04006.erratum_sec18_binom_counterexample` and `Papers.arxiv_1608_04006.sec18_binom_repaired`.

## Module Structure

| Module | Source sections (`main.tex`) | Mathematical contents |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_1608_04006/Basic.lean) | Part 1, §§2–3, §5; §§8, 14, 18 | Triangular numbers `tri`, antiquity doubling proof of `∑ k = n(n+1)/2` (Eqs. (1)–(2)), core induction identity `iterated_powerSum_identity` (Eq. (3)), polynomial iterated-sum evaluation (`sum_Icc_eval_poly`), Pascal recurrence coefficients (`oddCoeff`, `evenCoeff`, `oddRowCoeff`, `evenRowCoeff`), and recursive definitions of `oddFaulhaberPoly` ($O_{2m+1}$) and `evenFaulhaberPoly` ($E_{2m}$) in `ℚ[X]`. |
| [`LowDegreeSums.lean`](Papers/arxiv_1608_04006/LowDegreeSums.lean) | Parts 1–2, §§4, 6–12; Appendix A.1 | Faithful step-by-step derivations of $\sum_{k=1}^n k^m$ for $m = 2, \dots, 9$ via Eq. (3) and iterated-sum substitution (Eqs. (4)–(23), (76)–(80), Footnote 5), matching factored, $n(n+1)$, and expanded forms and identifying `evenFaulhaberPoly 1..4` and `oddFaulhaberPoly 1..4`. |
| [`GeneralFaulhaber.lean`](Papers/arxiv_1608_04006/GeneralFaulhaber.lean) | §§8, 12, 14, 17–18, 22; Final Remarks §23 | Unconditional proofs of the general Faulhaber factorizations, Pascal-triangle coefficient sums, and polynomial linear recurrences ($m \ge 1$) via odd-index binomial telescoping; uniqueness of `evenFaulhaberPoly` and `oddFaulhaberPoly`; division forms for $n \ge 1$; degree, evaluation-at-$1$, and low-degree proportionality laws; and the Section 23 alternating basis-expansion theorem ($m \ge 2$). |
| [`HigherDegreeSums.lean`](Papers/arxiv_1608_04006/HigherDegreeSums.lean) | Parts 3–4, §§14–22; Final Remarks §23 | Polynomial linear relations (Eqs. (24)–(32)), Section 15 divisibility observations and linear systems (Eqs. (38), (57)), explicit formulas and proved power-sum identities for $E_{10}, O_{11}, E_{12}, O_{13}$ (Eqs. (45)–(47), (60)–(62), (67)–(74)), numerical checks, Section 19 binomial-coefficient sum identities (general $n$ and $n = 5$), and $E_{14}$/$E_{16}$ recurrences (Eq. (75)). |
| [`AppendixAndErrata.lean`](Papers/arxiv_1608_04006/AppendixAndErrata.lean) | Appendix A.2–A.3, Eqs. (81)–(84), and formalization notes locations | Resolution of the Appendix A.2 prime divisibility exercise (`prime_two_mul_add_one_dvd_sum_sq` and counterexample at $p = 3$), concrete and general alternating-sum invariance theorems for Appendix A.3 (`o11_alternating_sum_invariant`, `o11WrongCandidate`, `sum_alt_oddFinalCoeff`, `sum_alt_evenFinalCoeff`, `candidate_odd_alternating_sum`, `candidate_even_alternating_sum`, `candidate_odd_exists_basis`, `candidate_even_exists_basis`), and compiling counterexamples and repaired statements for the two discrepancies in `## Formalization Notes`. |
