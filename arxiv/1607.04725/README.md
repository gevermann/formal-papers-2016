# Probability of Partially Decoding Network-Coded Messages

Lean 4 formalization of Jessica Claridge and Ioannis Chatzigeorgiou, *"Probability of Partially Decoding Network-Coded Messages"* (`arXiv:1607.04725v1`, published in *IEEE Communications Letters*, DOI `10.1109/LCOMM.2017.2704110`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical statements and derivations in Jessica Claridge and Ioannis Chatzigeorgiou, *"Probability of Partially Decoding Network-Coded Messages"* (`arXiv:1607.04725v1`, `nonIEEE_final_version.tex`), were formalized directly as stated.

## Source & Attribution

- **Title**: *Probability of Partially Decoding Network-Coded Messages*
- **Author(s)**: Jessica Claridge, Ioannis Chatzigeorgiou
- **Copyright**: Copyright © 2016 Jessica Claridge, Ioannis Chatzigeorgiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1607.04725 (`arXiv:1607.04725v1`); DOI: https://doi.org/10.1109/LCOMM.2017.2704110; arXiv cs.IT (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- All mathematical definitions, lemmas, propositions, theorems, corollaries, and closed-form probability formulas in Sections 2–4 of `arXiv:1607.04725v1` are formalized over an arbitrary finite field $F$ (`[Field F] [Fintype F]`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 4 also includes Monte Carlo simulation curves (60,000 realizations over $\mathbb{F}_2$) and numerical plots illustrating parameter regimes for information-theoretic security and progressive recovery; those empirical simulation plots are not theorem statements.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_1607_04725.Defs` | Integer-lower-index Gaussian $q$-binomial coefficients (`qBinomZ`), matrix rowspaces (`rowSpace`), standard unit coding vectors (`unitVec`), recoverable packet index sets (`recoveredIndices`), systematic RLNC encoding matrices (`sysCodingMatrix`, `sysReceivedMatrix`), exact finite-ensemble probabilities, and analytical closed-form formulas. |
| `Papers.arxiv_1607_04725.InclusionExclusion` | Superset Principle of Inclusion and Exclusion (Lemma 1), matrix fiber counts by rowspace and subspace containment (Eq. (2)), exact-subset recovery probability (Eq. (4)), conditional exact-count recovery probability (Theorem 1, Eq. (1)), and conditional at-least-$x$ recovery probability (Corollary 1, Eq. (6)). |
| `Papers.arxiv_1607_04725.NonSystematic` | Rank-product identity (Eq. (10)), rank decomposition (Eq. (8)), closed-form non-systematic RLNC partial-decoding probability (Proposition 1, Eq. (7)), and broadcast erasure channel expectation (Eq. (15)). |
| `Papers.arxiv_1607_04725.Systematic` | Initialization-phase recovery probability for $n_\mathrm{T} \le k$ (Remark 2, Eq. (14)), hypergeometric packet-split enumeration (Eq. (12)), submatrix reduction, closed-form systematic RLNC partial-decoding probability for $k \le n_\mathrm{T}$ (Proposition 2, Eq. (11)), and broadcast erasure channel expectations (Eq. (15)). |

## Source-to-Lean Correspondence

| Paper Item | Source Reference | Lean Declaration (`Papers.arxiv_1607_04725`) |
|:--- |:--- |:--- |
| Recoverable packet index set $X$ | Section 2 | `recoveredIndices`, `card_recoveredIndices_le_rank` |
| Lemma 1 (Principle of Inclusion and Exclusion) | Section 3, Lemma 1 | `pie_superset` |
| Subspace containment probability $g(S)$ | Section 3, Eq. (2) | `condProbSubsetSuperset_eq_qBinomZ`, `condProbSubsetSuperset_eq` |
| Exact subset recovery probability $f(S)$ | Section 3, Eq. (4) | `condProbRecoveredIndicesEq_eq` |
| Theorem 1 ($P(\lvert X\rvert = x \mid R = r, N = n)$) | Section 3, Theorem 1, Eq. (1) | `condProbExactRank_eq_formula` |
| Corollary 1 ($P(\lvert X\rvert \ge x \mid R = r, N = n)$) | Section 3, Corollary 1, Eq. (6) | `condProbAtLeastRank_eq_formula` |
| Proposition 1 ($P_{\mathrm{ns}}(\lvert X\rvert \ge x \mid N = n)$) | Section 3, Proposition 1, Eq. (7) | `nonSysProbAtLeast_eq_formula` |
| Proposition 2 ($P_{\mathrm{s}}(\lvert X\rvert \ge x \mid N = n)$, $k \le n_\mathrm{T}$) | Section 3, Proposition 2, Eq. (11) | `sysProbAtLeast_eq_formula` |
| Remark 2 ($P_{\mathrm{s}}(\lvert X\rvert \ge x \mid N = n)$, $n_\mathrm{T} \le k$) | Section 3, Remark 2, Eq. (14) | `sysProbAtLeast_eq_sysInitFormula` |
| Broadcast erasure channel probability $P(\lvert X\rvert \ge x)$ | Section 4, Eq. (15) | `becFullSum_nonSysProbAtLeast_eq_becProbAtLeast`, `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_le`, `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_ge` |
