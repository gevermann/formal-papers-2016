# Approximating Permanents and Hafnians (`arXiv:1601.07518`)

Lean 4 formalization of Alexander Barvinok, *Approximating permanents and hafnians*, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Approximating permanents and hafnians*
- **Author(s)**: Alexander Barvinok
- **Copyright**: Copyright © 2017 Alexander Barvinok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1601.07518 (`arXiv:1601.07518`, submitted 27 January 2016, revised 20 December 2016; published in *Discrete Analysis*, 2017:2, 34 pp, 13 January 2017, DOI: `10.19086/da.1244`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every numbered theorem, lemma, and algebraic identity in Barvinok's *Approximating permanents and hafnians* (`barvinok.tex`, *Discrete Analysis*, 2017:2, DOI `10.19086/da.1244`; Sections 1–8 and the mathematical identities in Sections 9.2–9.3), proved under standard Lean axioms. All theorem, lemma, and section numbers below follow the compiled `daj.cls` numbering of the published article:

- **Zero-free $\ell^\infty$ disks (Section 4)**: Lemma 4.1, Theorems 1.3, 2.3, and 3.1 (Sections 4.1–4.3), the $2 \times 2$ and Kronecker-product sharpness examples at radius $\sqrt{2}/2$, and explicit radius witnesses for $d = 2, 3, 4$ and $\eta_d = \Omega(1/d)$.
- **Zero-free complex strips (Section 5)**: Lemma 5.1, Theorems 1.2 and 3.4 (Sections 5.1 and 5.3), and Theorem 2.2 (Section 5.2, with a counterexample to the printed $1 \le i, j \le n$ index range and the repaired theorem on $1 \le i, j \le 2n$; see [Formalization Notes](#formalization-notes)).
- **Zero-free $\ell^1$ regions (Section 6)**: Lemma 6.1 (hypergraph matching-polynomial zero-freeness), Lemma 6.2 (truncated exponential disk), Theorem 6.1 (Szegő's Schur-product theorem), and Theorems 1.5 and 3.5 (Section 6.2).
- **Logarithm branches & $\ell^\infty$/$\ell^1$ polynomial approximation (Section 7)**: Lemma 7.1, the cumulant derivative recurrence (Section 7.1), canonical continuous branches of $\ln \mathrm{per}$, $\ln \mathrm{haf}$, and $\ln \mathrm{PER}$, and Theorems 1.4, 2.4, 3.2, 1.6, and 3.6 (Sections 7.2–7.5).
- **Sleeve polynomial & real-entry strip approximation (Section 8)**: Lemma 8.1 and Theorems 1.1, 2.1, and 3.3 (Sections 8.1–8.3), including counterexamples to the literal degree bound $\gamma(\ln n - \ln \epsilon)$ at $n = 1$ as $\epsilon \to 1^-$ and sharp repairs (see [Formalization Notes](#formalization-notes)).
- **Concluding algebraic identities (Sections 9.2–9.3)**: the Szegő-curve identity for $r(z) = \mathrm{per}(J_n + z(n I_n - J_n))$ and the mixed characteristic polynomial, submatrix permanent, bipartite matching polynomial, and mixed discriminant identities.

Every numbered theorem, lemma, proof argument, counterexample, and explicit algebraic identity in Sections 1–9 is formalized completely, including the explicit multivariate polynomial constructions, degree bounds, and sleeve-polynomial estimates behind the quasi-polynomial approximation schemes (Section 9.1 summarizes numerical experiments from Kontorovich and Wu [KW16], and Sections 9.4–9.5 consist of expository outlook and open questions with no numbered theorems or proofs).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_1601_07518` across the nine modules under `Papers/arxiv_1601_07518/`:

| Module | Contents | Compiled source reference |
| :--- | :--- | :--- |
| `ZeroFreeDisk.lean` | Conical angle bounds, $\ell^\infty$ zero-free disks for permanents, hafnians, and tensor permanents, $\sqrt{2}/2$ and $A \otimes J_m$ sharpness, $\eta_d$ witnesses | Lemma 4.1, Theorems 1.3, 2.3, 3.1, Sections 4.1–4.3 |
| `ZeroFreeStrip.lean` | Right-angle perturbation bounds, complex zero-free strips, Theorem 2.2 counterexample and repair | Lemma 5.1, Theorems 1.2, 2.2, 3.4, Sections 5.1–5.3 |
| `ZeroFreeL1.lean` | Hypergraph matching-polynomial zero-freeness, truncated exponential bound, Szegő Schur product, $\ell^1$ zero-free regions | Lemmas 6.1–6.2, Theorem 6.1, Theorems 1.5, 3.5, Section 6.2 |
| `InterpPolys.lean` | All-ones matrices, Section 2.1 block-matrix hafnian reduction, and univariate affine-line interpolation polynomials | Section 2.1, Sections 7.2–7.5, Lemma 8.1 |
| `CumulantPolys.lean` | Lemma 7.1 and Section 7.1 cumulant-recurrence wrappers and degree-bounded multivariate Taylor and sleeve approximants | Lemma 7.1, Sections 7.1–7.5, Sections 8.1–8.3 |
| `LogBranches.lean` | Canonical segment logarithm `polySegmentLog` and continuous normalized branches `logPerm`, `logHaf`, `logMultiperm` | Sections 1.1, 2.1, 3.1, Sections 7.2–7.5 |
| `ApproxDiskAndL1.lean` | Domain logarithm branch APIs and multivariate polynomial approximations on $\ell^\infty$-disk and $\ell^1$ regions | Theorems 1.4, 2.4, 3.2, 1.6, 3.6, Sections 7.2–7.5 |
| `ApproxStrip.lean` | Sleeve-polynomial wrapper, real strip approximations, $n = 1$ counterexamples, and sharp repairs | Lemma 8.1, Theorems 1.1, 2.1, 3.3, Sections 8.1–8.3 |
| `SzegoMixedCharPoly.lean` | Szegő-curve rational identities and mixed characteristic polynomial / matching polynomial / mixed discriminant identities | Sections 9.2–9.3 |

## Shared Library Modules Used

The formalization builds on Mathlib (`Matrix.permanent`, `MvPolynomial`, `Polynomial`, complex analysis), `TauCeti` (`TauCeti.PerfectMatching`, `TauCeti.UniformHypergraph`, complex log branches), and reusable `PaperLib` modules:

- `PaperLib.Analysis.Complex.ConeAngle`: conical complex-sum and right-angle perturbation estimates.
- `PaperLib.Analysis.Complex.SzegoSchur`: Schur–Szegő polynomial composition product and disk zero-freeness via multi-affine polarization.
- `PaperLib.Analysis.Complex.LogTaylorSleeve`: logarithmic Taylor bounds, multivariate cumulant inversion, truncated composition, and strip-mapping sleeve polynomials.
- `PaperLib.Combinatorics.Hypergraph.MatchingPoly`: weighted uniform hypergraph matching polynomials and vertex-deletion zero-freeness.
- `PaperLib.LinearAlgebra.Permanent.Hafnian`: `Matrix.matchingPairs`, `Matrix.hafnianPairWeight`, `Matrix.hafnian`, Laplace-type fiber expansion, all-ones evaluation, and Hadamard–transpose identity (extended inside `Papers.arxiv_1601_07518` with `hafnian_succ_eq_sum` and the Section 2.1 block-matrix identity `hafnian_fromBlocks_zero_transpose`).
- `PaperLib.LinearAlgebra.Permanent.Multidimensional`: structural API on `Hypermatrix.permanent` and `Hypermatrix.allOnesTensor` (from `PaperLib.LinearAlgebra.Permanent.Polystochastic` and `NonnegativeTensor.Basic`), tensor minors, generalized Laplace expansion, and slice-replacement chains.

## Formalization Notes

This section records two verified statement discrepancies between the literal wording in `barvinok.tex` (*Discrete Analysis*, 2017:2, DOI `10.19086/da.1244`, revised 20 December 2016) and the hypotheses under which the proofs and claims hold, together with compiling Lean counterexamples and sharp repairs.

---

### 1. Theorem 2.2 (`barvinok.tex`, line 282): index range on the $2n \times 2n$ matrix

- **Source statement**: For $0 \le \eta < 1$ and $\tau = (1 - \eta)\sin(\pi/4 - \arctan \eta) > 0$, Theorem 2.2 considers a $2n \times 2n$ symmetric complex matrix $Z = (z_{ij})$ satisfying
  $$|1 - \mathrm{Re}\, z_{ij}| \le \eta \quad \text{and} \quad |\mathrm{Im}\, z_{ij}| \le \tau \quad \text{for all} \quad 1 \le i, j \le n,$$
  and concludes $\mathrm{haf}\, Z \neq 0$.
- **Discrepancy**: The index range is printed as $1 \le i, j \le n$ instead of $1 \le i, j \le 2n$. Because the hafnian of a $2n \times 2n$ symmetric matrix depends on off-diagonal entries outside the leading $n \times n$ block, constraining only $1 \le i, j \le n$ leaves those entries unconstrained.
- **Counterexample**: At $n = 1$, for every $0 \le \eta < 1$, the $2 \times 2$ identity matrix $Z = I_2$ is symmetric and satisfies $|1 - \mathrm{Re}\, z_{11}| = 0 \le \eta$ and $|\mathrm{Im}\, z_{11}| = 0 \le \tau$ on $1 \le i, j \le 1$, yet $\mathrm{haf}\, I_2 = z_{12} = 0$. Formalized in `Papers.arxiv_1601_07518.hafnian_strip_literal_index_counterexample` (`Papers/arxiv_1601_07518/ZeroFreeStrip.lean`).
- **Repair**: Impose the strip inequalities across all $1 \le i, j \le 2n$, matching the proof in Section 5.2 (`barvinok.tex`, line 644, which refers to Eq. (5.1.1) for all $i, j$). Formalized in `Papers.arxiv_1601_07518.hafnian_ne_zero_of_strip` (`Papers/arxiv_1601_07518/ZeroFreeStrip.lean`).

---

### 2. Theorems 1.1, 2.1, and 3.3 at $d = 2$ (`barvinok.tex`, lines 141, 268, 367): degree bound at $n = 1$ as $\epsilon \to 1^-$

- **Source statements**:
  - **Theorem 1.1** (`barvinok.tex`, lines 140–145): for any $0 < \delta \le 1$ there exists $\gamma = \gamma(\delta) > 0$ such that for any positive integer $n$ and any $0 < \epsilon < 1$, there exists a polynomial $p$ of degree $\deg p \le \gamma(\ln n - \ln \epsilon)$ satisfying $|\ln \mathrm{per}\, A - p(A)| \le \epsilon$ for all $n \times n$ real matrices with $\delta \le a_{ij} \le 1$.
  - **Theorem 2.1** (`barvinok.tex`, lines 265–272): the corresponding statement for $\ln \mathrm{haf}\, A$ of $2n \times 2n$ real symmetric matrices with $\delta \le a_{ij} \le 1$ and $\deg p \le \gamma(\ln n - \ln \epsilon)$.
  - **Theorem 3.3** (`barvinok.tex`, lines 361–371): for $d \ge 2$ and $0 \le \eta < \eta_d = \tan(\pi / (4(d - 1)))$, there is a constant $\gamma = \gamma(d, \eta)$ such that for any positive integer $n$ and $0 < \epsilon < 1$, there is a polynomial $p$ with $\deg p \le \gamma(\ln n - \ln \epsilon)$ satisfying $|\ln \mathrm{PER}\, A - p(A)| \le \epsilon$ for all $d$-dimensional $n \times \cdots \times n$ real tensors with $|1 - a_{i_1\cdots i_d}| \le \eta$.
- **Discrepancy**: When $n = 1$, $\ln n - \ln \epsilon = -\ln \epsilon > 0$ for $0 < \epsilon < 1$, with $-\ln \epsilon \to 0^+$ as $\epsilon \to 1^-$. For any fixed $\gamma > 0$, choosing $\epsilon \in (0, 1)$ sufficiently close to $1$ yields $\gamma(\ln 1 - \ln \epsilon) < 1$ (while for $\gamma \le 0$ in Theorem 3.3, every $\epsilon \in (0, 1)$, e.g. $\epsilon = 3/4$, gives $\gamma(-\ln \epsilon) \le 0 < 1$), which forces any polynomial $p$ satisfying $\deg p \le \gamma(\ln n - \ln \epsilon)$ to have degree $0$ (constant). Thus the literal statements of Theorems 1.1 and 2.1 fail for every $\gamma > 0$, and the literal statement of Theorem 3.3 at $d = 2$ fails for every $\gamma \in \mathbb{R}$. Specifically, at $n = 1$ we have $\mathrm{per}(c) = c$, $\mathrm{haf}(c J_2) = c$, and $\mathrm{PER}(c) = c$. For $\delta = 1/10$ in Theorems 1.1 and 2.1, or $d = 2$ and $\eta = 9/10 < \eta_2 = 1$ in Theorem 3.3, the domain contains both $c = 1$ ($\ln 1 = 0$) and $c = 1/10$ ($\ln(1/10) < -2$), whose logarithms differ by more than $2$. No constant polynomial $p \equiv c_0$ can satisfy both $|0 - c_0| \le \epsilon$ and $|\ln(1/10) - c_0| \le \epsilon$ for $\epsilon < 1$.
- **Counterexamples**: Formalized for $\delta = 1/10$ (Theorems 1.1 and 2.1) and $d = 2$, $\eta = 9/10$ (Theorem 3.3) in `Papers/arxiv_1601_07518/ApproxStrip.lean`:
  - `Papers.arxiv_1601_07518.not_log_permanent_approx_strip_at_one`
  - `Papers.arxiv_1601_07518.not_log_hafnian_approx_strip_at_one`
  - `Papers.arxiv_1601_07518.not_log_multiperm_approx_strip_dim_two_at_one`
- **Repairs**:
  1. Adding a $+1$ offset to the degree bound, $\deg p \le \gamma(1 + \ln n - \ln \epsilon)$, holds unconditionally for all $n \ge 1$ and $0 < \epsilon < 1$ across all three theorems (`log_permanent_approx_strip_repaired`, `log_hafnian_approx_strip_repaired`, `log_multiperm_approx_strip_repaired`).
  2. Keeping the literal degree bound $\deg p \le \gamma(\ln n - \ln \epsilon)$ holds for all $n \ge 1$ and $0 < \epsilon < 1$ satisfying $n \ge 2 \lor \epsilon \le 1/2$ (`log_permanent_approx_strip`, `log_hafnian_approx_strip`, `log_multiperm_approx_strip`, with $n \ge 2$ specializations `log_permanent_approx_strip_two_le`, `log_hafnian_approx_strip_two_le`).
  3. In Theorem 3.3 for $d \ge 3$, the literal statement holds verbatim for all $n \ge 1$ and $0 < \epsilon < 1$ (`log_multiperm_approx_strip_of_three_le`), because $\eta_d \le \sqrt{2} - 1 < 1/2$ ensures $|\ln \mathrm{PER}\, A| < \ln 2 < 7/10$ at $n = 1$, so the zero polynomial approximates $\ln \mathrm{PER}\, A$ within $\epsilon$ whenever $n = 1$ and $\epsilon \ge 7/10$.
  (The same mechanism also makes Theorems 1.4, 2.4, 3.2, 1.6, and 3.6 hold verbatim for all $n \ge 1$ and $0 < \epsilon < 1$, since their disk/$\ell^1$ thresholds all satisfy $\eta < 1/2$.)
