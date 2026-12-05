# Determinant Approach to the 2-Iterated $q$-Appell and Mixed Type $q$-Appell Polynomials

Lean 4 formalization of Subuhi Khan and Mumtaz Riyasat, *"Determinant approach to the 2-Iterated
$q$-Appell and mixed type $q$-Appell polynomials"*, `arXiv:1606.04265v1` (14 June 2016).

## Formalization Notes

The notes below record compiled-source convention discrepancies, tabulation discrepancies, and
precision notes encountered while formalizing Subuhi Khan and Mumtaz Riyasat, *"Determinant
approach to the 2-Iterated $q$-Appell and mixed type $q$-Appell polynomials"*,
`arXiv:1606.04265v1` (`2IqAP_Final.tex`). Every item below refers
to compiled text prior to `\end{document}` in `arXiv:1606.04265v1` and is accompanied by
compiling Lean declarations on canonical carriers satisfying the standing assumptions of the paper
(such as $q = 1 / 2 \in (0, 1)$ over $\mathbb{R}$).

---

### 1. Convention Discrepancy Between Table 1 (III) and Definition 3.3 for $q$-Genocchi Polynomials

* **Compiled source location (`arXiv:1606.04265v1`)**:
  Section 1, eq. (1.10) (`2IqAP_Final.tex`, line 112) and Table 1, row III (`2IqAP_Final.tex`,
  lines 160–165); Section 2, Table 2, row III (lines 316–322) and Table 3, rows II–III (lines
  360–376); Section 3, Definition 3.3 (`2IqAP_Final.tex`, lines 667–688) and Definitions 3.6, 3.8,
  and 3.9 (lines 742–830).
* **Mathematical description**:
  In eqs. (1.10), (2.2), and (2.4), a $q$-Appell generating function $A_q(t) = \sum_{n=0}^\infty
  A_{n, q} \frac{t^n}{[n]_q!}$ is normalized by $A_{0, q} = 1$, ensuring that $A_{n, q}(x)$ is monic
  of degree $n$ and that the reciprocal series $\hat{A}_q(t) = A_q(t)^{-1}$ exists with
  $\beta_{0, q} = 1 / A_{0, q} \ne 0$ in Theorem 3.1.
  1. Table 1, row III specifies $A_q(t) = \frac{2 t}{e_q(t) + 1} = \sum_{n=0}^\infty G_{n, q}
     \frac{t^n}{[n]_q!}$. Because $e_q(0) + 1 = 2$, this function vanishes at $t = 0$, giving
     $G_{0, q} = 0 \ne 1$, $G_{0, q}(x) = 0$, and $G_{n + 1, q}(x) = [n + 1]_q E_{n, q}(x)$ of
     degree $n$ rather than $n + 1$.
  2. Definition 3.3 instead defines $G_{n, q}(x)$ as a monic degree-$n$ polynomial ($G_{0, q}(x) =
     1$) by substituting $\beta_{0, q} = 1$ and $\beta_{i, q} = \frac{1}{2 [i + 1]_q}$ ($i \ge 1$)
     into the $q$-Appell determinant. Summing the reciprocal series $1 + \sum_{i=1}^\infty
     \frac{1}{2 [i + 1]_q} \frac{t^i}{[i]_q!} = 1 + \frac{e_q(t) - 1 - t}{2 t} = \frac{e_q(t) + t
     - 1}{2 t}$ shows that Definition 3.3 corresponds to the analytic generating function
     $\frac{2 t}{e_q(t) + t - 1}$ (extended by $1$ at $t = 0$) rather than $\frac{2 t}{e_q(t) + 1}$.
* **Formalization and compiling witnesses**:
  Both conventions and all resulting 2-iterated and mixed-type families are formalized explicitly
  side-by-side in `Papers/arxiv-1606.04265/SpecialPolynomials.lean`,
  `Papers/arxiv-1606.04265/SpecialDeterminants.lean`, and
  `Papers/arxiv-1606.04265/GeneratingFunctions.lean`:
  - Generating-function convention (`*Egf*`): `Papers.arxiv_1606_04265.qGenocchiEgfNum`,
    `Papers.arxiv_1606_04265.qGenocchiEgfPoly`, `Papers.arxiv_1606_04265.qGenocchiEgfPoly_succ`,
    `Papers.arxiv_1606_04265.hasSum_qGenocchiEgfPoly_egf`,
    `Papers.arxiv_1606_04265.hasSum_iteratedQGenocchiEgfPoly_egf`,
    `Papers.arxiv_1606_04265.hasSum_qBernoulliGenocchiEgfPoly_egf`,
    `Papers.arxiv_1606_04265.hasSum_qEulerGenocchiEgfPoly_egf`,
    and `Papers.arxiv_1606_04265.hasSum_qEulerGenocchiEgfPoly_egf_sqrt` (noting that the square-root
    expression $\left(\frac{2 t^{1/2}}{e_q(t) + 1}\right)^2 e_q(x t)$ in Table 3, row III holds
    over $\mathbb{R}$ for $0 \le t < 1 / 2$, whereas $\frac{4 t}{(e_q(t) + 1)^2} e_q(x t)$ holds on
    the full two-sided disk $|t| < 1 / 2$).
  - Normalized determinant convention (`*Det*`): `Papers.arxiv_1606_04265.qGenocchiDetNum`,
    `Papers.arxiv_1606_04265.qGenocchiDetPoly`, `Papers.arxiv_1606_04265.qGenocchiDetPoly_eq_det`,
    `Papers.arxiv_1606_04265.iteratedQGenocchiDetPoly_eq_det`,
    `Papers.arxiv_1606_04265.qBernoulliGenocchiDetPoly_eq_det`,
    `Papers.arxiv_1606_04265.qEulerGenocchiDetPoly_eq_det`, and repaired generating function
    `Papers.arxiv_1606_04265.hasSum_qGenocchiDetPoly_egf`.
  - Discrepancy witnesses: `Papers.arxiv_1606_04265.qGenocchiEgfNum_zero_ne_qGenocchiDetNum_zero`,
    `Papers.arxiv_1606_04265.qGenocchiEgfPoly_zero_ne_qGenocchiDetPoly_zero`, and
    `Papers.arxiv_1606_04265.qGenocchiDet_egf_ne_qGenocchiEgf_egf_half` (at $q = 1 / 2 \in (0, 1)$,
    $t = 1 / 4$).

---

### 2. Low-Degree $q$-Genocchi Expressions in Section 4, Tables 6 and 7

* **Compiled source location (`arXiv:1606.04265v1`)**:
  Section 4, Table 6 (`2IqAP_Final.tex`, line 891) and Table 7 (`2IqAP_Final.tex`, lines 919–921).
* **Mathematical description**:
  While all five entries ($n = 0, 1, 2, 3, 4$) for $B_{n, q}$ and $E_{n, q}$ in Table 6 and for
  $B_{n, q}(x)$ and $E_{n, q}(x)$ in Table 7 hold identically, Table 6 lists $G_{1, q} =
  \frac{q}{1 + q}$ ($= \frac{1}{3}$ at $q = \frac{1}{2}$), whereas Definition 3.3 yields
  $G_{1, q}^{\mathrm{det}} = -\frac{1}{2 [2]_q} = -\frac{1}{2(1 + q)}$ ($= -\frac{1}{3}$ at
  $q = \frac{1}{2}$) and Table 1 (III) yields $G_{1, q}^{\mathrm{egf}} = 1$. In addition, in Table
  7 (line 920), the constant term of $G_{3, q}(x)$ is printed with denominator $1 + q$ instead of
  $(1 + q)^2$ from Table 6 (and in $G_{4, q}(x)$, `[4]_q` is typeset as `[4]-q` and $2 q^3 + q^2$
  as $2 q^3 + q^4$).
* **Formalization and compiling witnesses**:
  `Papers/arxiv-1606.04265/LowDegreeTables.lean` proves all general-$q$ closed forms for $B_{n, q}$,
  $E_{n, q}$, $B_{n, q}(x)$, and $E_{n, q}(x)$ ($n = 1, 2, 3, 4$), the exact closed forms under
  both `*Det*` and `*Egf*` conventions, and the witnesses
  `Papers.arxiv_1606_04265.qGenocchiNum_table6_discrepancy_half` and
  `Papers.arxiv_1606_04265.qGenocchiPoly_table7_const_discrepancy_half` at $q = 1 / 2 \in (0, 1)$.

---

### 3. Tabulated Coefficients and Numerical Zeros at $q = 1 / 2$ in Section 4, Tables 8, 9, and 10

* **Compiled source location (`arXiv:1606.04265v1`)**:
  Section 4, Table 8 (`2IqAP_Final.tex`, lines 942–959), Table 9 (`2IqAP_Final.tex`, lines
  1007–1015), and Table 10 (`2IqAP_Final.tex`, lines 1038–1039).
* **Mathematical description**:
  1. **Table 8 ($q = 1 / 2$ polynomial expansions)**: All five polynomials $B_{n, 1/2}^{[2]}(x)$
     ($n = 0, \dots, 4$) match the series and determinant definitions verbatim. In the
     $E_{n, 1/2}^{[2]}(x)$ row, $n = 0, 1, 3$ match, while at $n = 2$ the constant term from the
     $q$-binomial convolution is $E_{2, 1/2} + \binom{2}{1}_{1/2} E_{1, 1/2}^2 + E_{2, 1/2} =
     -\frac{1}{8} + \frac{3}{8} - \frac{1}{8} = +\frac{1}{8}$ (printed as $-\frac{1}{16}$), and at
     $n = 4$ the linear coefficient is $\frac{75}{128} = \frac{600}{1024}$ (printed as
     $\frac{125}{1024}$). In the ${}_B E_{n, 1/2}(x)$ row, $n = 0, 1, 3$ match, while at $n = 2$
     the expansion is $x^2 - \frac{7}{4} x + \frac{79}{168}$ (printed as $x^2 - \frac{3}{2} x +
     \frac{51}{168}$), and at $n = 4$ the quadratic and linear coefficients are $+\frac{395}{384}$
     and $+\frac{379}{1536}$ (printed as $-\frac{445}{384}$ and $-\frac{461}{1536}$, with matching
     constant term $-\frac{402305}{9999360} = -\frac{80461}{1999872}$).
  2. **Table 9 ($q = 1 / 2$ real zeros)**: In row $n = 3$, the column for $E_{3, 1/2}^{[2]}(x)$
     prints `-3.2768, -0.2642, 2.3743`, repeating verbatim the adjacent $G_{3, 1/2}^{[2]}(x)$
     column; the three real zeros of $E_{3, 1/2}^{[2]}(x) = x^3 - \frac{7}{4} x^2 + \frac{7}{32} x
     + \frac{5}{16}$ lie in $(-0.3381, -0.3379)$, $(0.6372, 0.6374)$, and $(1.4506, 1.4508)$ and
     sum to $\frac{7}{4}$. At $n = 2$, Table 9 reports the zeros of the printed Table 8 quadratics
     for $E_{2, 1/2}^{[2]}(x)$ and ${}_B E_{2, 1/2}(x)$, while the exact quadratics also have two
     distinct real roots and zero non-real complex roots.
  3. **Table 10 ($q = 1 / 2$ non-real complex zeros)**: In row $n = 3$, column ${}_B G_{n, 1/2}(x)$,
     the complex zeros of the printed real cubic $Q(x) = x^3 - \frac{7}{12} x^2 - \frac{5}{12} x +
     \frac{21}{70}$ are printed as `-0.6314 + 0.2068i, 0.6314 - 0.2068i` with an extra leading
     minus sign on the first real part; by conjugate symmetry of real polynomials, the complex-root
     pair shares a common real part near $+0.6314 \pm 0.2068 i$.
* **Formalization and compiling witnesses**:
  - Exact $q = 1 / 2$ polynomial identities and Table 8 witnesses:
    `Papers.arxiv_1606_04265.iteratedQEulerPoly_half_two`,
    `Papers.arxiv_1606_04265.iteratedQEulerPoly_half_four`,
    `Papers.arxiv_1606_04265.qBernoulliEulerPoly_half_two`,
    `Papers.arxiv_1606_04265.qBernoulliEulerPoly_half_four`,
    `Papers.arxiv_1606_04265.iteratedQEulerPoly_half_table8_discrepancy`, and
    `Papers.arxiv_1606_04265.qBernoulliEulerPoly_half_table8_discrepancy` in
    `Papers/arxiv-1606.04265/LowDegreeTables.lean`.
  - Certified real and complex root counts, interval enclosures, and Table 9 / Table 10 witnesses:
    `Papers.arxiv_1606_04265.roots_iteratedQEulerPoly_half_two`,
    `Papers.arxiv_1606_04265.roots_iteratedQEulerPoly_half_three`,
    `Papers.arxiv_1606_04265.iteratedQEulerPoly_half_three_table9_discrepancy`,
    `Papers.arxiv_1606_04265.roots_qBernoulliEulerPoly_half_two`,
    `Papers.arxiv_1606_04265.count_nonreal_roots_map_complex_conj`, and
    `Papers.arxiv_1606_04265.table10_cubic_conjugate_sign_discrepancy` in
    `Papers/arxiv-1606.04265/PolynomialZeros.lean`.

---

### 4. Root Multiplicity Note for Section 4, Remark 4.1

* **Compiled source location (`arXiv:1606.04265v1`)**:
  Section 4, Remark 4.1 (`2IqAP_Final.tex`, lines 1072–1076).
* **Mathematical description**:
  Remark 4.1 states that for a 2-iterated $q$-Appell polynomial $A_{n, q}^{[2]}(x)$ of degree $n$,
  the number of real zeros ($\mathrm{Im}(x) = 0$) equals $n$ minus the number of non-real complex
  zeros ($\mathrm{Im}(x) \ne 0$). When zeros are counted with algebraic multiplicity, this holds
  unconditionally for every real normalized pair ($A_{0, q}^I = A_{0, q}^{II} = 1$). If interpreted
  as a count of distinct zeros without multiplicity, separability of $A_{n, q}^{[2]}(x)$ is
  necessary, since at $q = 1 / 2 \in (0, 1)$ and $n = 2$ the trivial normalized pair
  $A_{k, 1/2}^I = A_{k, 1/2}^{II} = \delta_{k, 0}$ gives $A_{2, 1/2}^{[2]}(x) = x^2$, which has $1$
  distinct real zero and $0$ distinct non-real complex zeros ($1 + 0 < 2$).
* **Formalization and compiling witnesses**:
  `Papers.arxiv_1606_04265.card_roots_add_card_nonreal_roots_map_complex`,
  `Papers.arxiv_1606_04265.card_real_add_nonreal_roots_iteratedQAppellSeq`,
  `Papers.arxiv_1606_04265.card_toFinset_real_add_nonreal_roots_iteratedQAppellSeq_of_separable`, and
  `Papers.arxiv_1606_04265.exists_iteratedQAppellSeq_distinct_roots_lt_degree` in
  `Papers/arxiv-1606.04265/IteratedQAppell.lean`.

## Source & Attribution

* **Title**: Determinant approach to the 2-Iterated $q$-Appell and mixed type $q$-Appell polynomials
* **Authors**: Subuhi Khan and Mumtaz Riyasat (Department of Mathematics, Aligarh Muslim University,
  Aligarh, India)
* **Copyright**: Copyright © 2016 Subuhi Khan and Mumtaz Riyasat, retained under the Creative
  Commons Attribution 4.0 International license.
* **Source**: https://arxiv.org/abs/1606.04265 (`arXiv:1606.04265v1`, posted 14 June 2016)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical
  URL https://creativecommons.org/licenses/by/4.0/, legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The original preprint is provided without warranties of any kind, as
  stated in Section 5 of the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-1606.04265/`, the
  umbrella `Papers/arxiv-1606.04265.lean`, and `README.md` constitute an AI-generated
  formalization adapted from `arXiv:1606.04265v1`, translating and verifying its mathematical
  definitions, theorems, determinant formulas, generating functions, polynomial evaluations, and
  root analyses in Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

All definitions, theorems, propositions, remarks, determinant identities, formal and analytic
generating functions, low-degree algebraic expansions, and root-count / root-enclosure results in
`arXiv:1606.04265v1` are formalized in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero custom axioms, zero external `megatheorem`s, and zero
unproved conjecture assumptions:

* **Sections 1–3 (General algebraic, operational, analytic, and determinantal theory)**:
  Built on the characteristic-free $q$-Appell, $q$-umbral group, and universal Hessenberg
  determinant infrastructure in `PaperLib.Analysis.QCalculus.QAppell`, the formalization proves
  Euler's infinite-product identity and absolute convergence for the analytic $q$-exponential
  $e_q(x) = \sum_{n=0}^\infty x^n / [n]_q!$, finite and infinite `HasSum` / `tsum` polynomial
  $q$-Taylor expansions in twisted $q$-falling factorials, infinite Jackson $D_q$-operator series
  representations, analytic generating functions $A_q^I(t) A_q^{II}(t) e_q(x t)$ (Theorem 2.1),
  $q$-binomial convolution series definitions (Theorem 2.2) and 2-iterated $q$-Appell numbers,
  Hessenberg determinant representations via the recursive $q$-reciprocal sequence $\beta_{n, q}$
  (Theorem 3.1), and operational inversion recurrences.
* **Sections 1–3 (Special $q$-Appell, 2-iterated $q$-Appell, and mixed-type families)**:
  Formalizes the $q$-Bernoulli, $q$-Euler, and $q$-Genocchi numbers and polynomials (Table 1),
  their 2-iterated counterparts and numbers (Tables 2 and 4), all mixed combinations and their
  $q$-umbral commutativity symmetries (Tables 3 and 5, Remark 2.4, and Note eq. 2.13), all nine
  polynomial and scalar determinant definitions (Definitions 3.1–3.9 and Remarks 3.1–3.4), and both
  formal power series and genuine analytic `HasSum` / `tsum` generating functions on $|t| < 1 / 2$
  for $0 < q < 1$. Both the generating-function convention of Table 1 (III) and the normalized
  determinant convention of Definition 3.3 for $q$-Genocchi polynomials are formalized side-by-side
  (see `## Formalization Notes`).
* **Section 4 (Low-degree evaluations, polynomial zeros, and graphical plots)**:
  Whereas Figures 4.1–4.18 in Section 4 are visual Matlab plots of polynomial shapes and root
  locations, all underlying mathematical content of Section 4 is proved rigorously in Lean:
  closed-form rational and polynomial expressions in general $q$ for $n = 0, \dots, 4$ (Tables 6 and
  7), exact polynomial expansions at $q = 1 / 2$ (Table 8), complex-conjugate root pairing, exact
  roots and tight $10^{-4}$ open-interval enclosures together with certified real and non-real
  complex root counts at $q = 1 / 2$ (Tables 9 and 10), the multiplicity-counted and separable
  degree-partition identities for real and non-real complex zeros (Remark 4.1), and closure of
  normalized 2-iterated $q$-Appell sequences within the $q$-Appell class (concluding note).

## Section-to-Module Mapping

| Paper Section (`arXiv:1606.04265v1`) | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1, Preliminaries (eqs. 1.1–1.14) | `PaperLib.Analysis.QCalculus.QAppell`, `Papers.arxiv_1606_04265.IteratedQAppell` | `Papers.arxiv_1606_04265.qExp`, `Papers.arxiv_1606_04265.qExp_eq_inv_qPochhammerInf`, `Papers.arxiv_1606_04265.hasSum_qDeriv_qFallingFactorial`, `Polynomial.IsQAppell`, `Polynomial.qAppellSeq`, `PowerSeries.normalizedQAppellMulEquiv`, `Papers.arxiv_1606_04265.hasSum_qDeriv_pow_eq_eval_qAppellSeq` |
| Section 1, Table 1 (I–III) | `Papers.arxiv_1606_04265.SpecialPolynomials`, `Papers.arxiv_1606_04265.GeneratingFunctions` | `Papers.arxiv_1606_04265.qBernoulliPoly`, `Papers.arxiv_1606_04265.qEulerPoly`, `Papers.arxiv_1606_04265.qGenocchiEgfPoly`, `Papers.arxiv_1606_04265.qGenocchiDetPoly`, `Papers.arxiv_1606_04265.hasSum_qBernoulliPoly_egf`, `Papers.arxiv_1606_04265.hasSum_qEulerPoly_egf`, `Papers.arxiv_1606_04265.hasSum_qGenocchiEgfPoly_egf` |
| Section 2, Theorems 2.1–2.2, Remarks 2.1–2.3, eq. (2.12) | `PaperLib.Analysis.QCalculus.QAppell`, `Papers.arxiv_1606_04265.IteratedQAppell` | `Papers.arxiv_1606_04265.hasSum_iteratedQAppellSeq_egf`, `PowerSeries.qAppellEgf_mul_qAppellEgf_mul_qExpSeries_X`, `Polynomial.iteratedQAppellSeq`, `Polynomial.iteratedQAppellSeq_eq_qUmbralComp`, `Papers.arxiv_1606_04265.hasSum_qDeriv_qAppellSeq_eq_eval_iteratedQAppellSeq`, `Papers.arxiv_1606_04265.iteratedQAppellNum` |
| Section 2, Tables 2–5, Remark 2.4, Note eq. (2.13) | `Papers.arxiv_1606_04265.SpecialPolynomials`, `Papers.arxiv_1606_04265.GeneratingFunctions` | `Papers.arxiv_1606_04265.iteratedQBernoulliPoly`, `Papers.arxiv_1606_04265.iteratedQEulerPoly`, `Papers.arxiv_1606_04265.qBernoulliEulerPoly`, `Papers.arxiv_1606_04265.qBernoulliEulerPoly_eq_qEulerBernoulliPoly`, `Papers.arxiv_1606_04265.hasSum_iteratedQBernoulliPoly_egf`, `Papers.arxiv_1606_04265.hasSum_qBernoulliEulerPoly_egf`, `Papers.arxiv_1606_04265.hasSum_qEulerGenocchiEgfPoly_egf_sqrt` |
| Section 3, Theorem 3.1 & eqs. (3.21)–(3.22) | `PaperLib.Analysis.QCalculus.QAppell`, `Papers.arxiv_1606_04265.IteratedQAppell` | `Matrix.qAppellDetMatrix`, `Matrix.pow_mul_iteratedQAppellSeq_eq_det`, `Papers.arxiv_1606_04265.iteratedQAppellSeq_eq_qReciprocalSeq_det`, `Papers.arxiv_1606_04265.iteratedQAppellSeq_eq_inv_mul_qAppellSeq_sub`, `Papers.arxiv_1606_04265.qAppellSeq_eq_sum_iteratedQAppellSeq_self` |
| Section 3, Definitions 3.1–3.9 & Remarks 3.1–3.4 | `Papers.arxiv_1606_04265.SpecialDeterminants`, `Papers.arxiv_1606_04265.GeneratingFunctions` | `Papers.arxiv_1606_04265.qBernoulliPoly_eq_det`, `Papers.arxiv_1606_04265.qEulerPoly_eq_det`, `Papers.arxiv_1606_04265.qGenocchiDetPoly_eq_det`, `Papers.arxiv_1606_04265.iteratedQBernoulliPoly_eq_det`, `Papers.arxiv_1606_04265.iteratedQEulerPoly_eq_det`, `Papers.arxiv_1606_04265.iteratedQGenocchiDetPoly_eq_det`, `Papers.arxiv_1606_04265.qBernoulliEulerPoly_eq_det`, `Papers.arxiv_1606_04265.qBernoulliGenocchiDetPoly_eq_det`, `Papers.arxiv_1606_04265.qEulerGenocchiDetPoly_eq_det`, `Papers.arxiv_1606_04265.hasSum_qGenocchiDetPoly_egf` |
| Section 4, Tables 6–8 | `Papers.arxiv_1606_04265.LowDegreeTables` | `Papers.arxiv_1606_04265.qBernoulliNum_one`–`four`, `Papers.arxiv_1606_04265.qEulerNum_one`–`four`, `Papers.arxiv_1606_04265.qBernoulliPoly_one`–`four`, `Papers.arxiv_1606_04265.qEulerPoly_one`–`four`, `Papers.arxiv_1606_04265.iteratedQBernoulliPoly_half_one`–`four`, `Papers.arxiv_1606_04265.iteratedQEulerPoly_half_one`–`four`, `Papers.arxiv_1606_04265.qBernoulliEulerPoly_half_one`–`four` |
| Section 4, Tables 9–10, Remark 4.1, & Concluding Note | `Papers.arxiv_1606_04265.IteratedQAppell`, `Papers.arxiv_1606_04265.PolynomialZeros` | `Papers.arxiv_1606_04265.card_real_add_nonreal_roots_iteratedQAppellSeq`, `Papers.arxiv_1606_04265.count_nonreal_roots_map_complex_conj`, `Papers.arxiv_1606_04265.roots_iteratedQBernoulliPoly_half_one`–`four`, `Papers.arxiv_1606_04265.roots_iteratedQEulerPoly_half_one`–`three`, `Papers.arxiv_1606_04265.roots_qBernoulliEulerPoly_half_one`–`three`, `Polynomial.isQAppell_iteratedQAppellSeq` |

## Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1606_04265'
```
