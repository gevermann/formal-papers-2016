# On $h(x)$-Fibonacci Polynomials in an Arbitrary Algebra (`arXiv:1611.04993v1`)

## Formalization Notes

Source: Cristina Flaut, Vitalii Shpakivskyi, and Elena Vlad, *"On $h(x)$ -- Fibonacci polynomials in an arbitrary algebra"*, `arXiv:1611.04993v1` (`main.tex`).

### 1. Exponents in Theorem 3.8 (Catalan-style identity, Section 3, `main.tex:374-383`)

- **Compiled location**: `main.tex`, Section 3, Theorem 3.8 (lines 374–383).
- **Printed statement**: For nonnegative integers $n, r$ with $r \le n$, Theorem 3.8 states
  $$Q_{h,n+r}(x) Q_{h,n-r}(x) - Q_{h,n}^2(x) = \frac{(-1)^{n+r+1}}{h^2(x)+4}\left(\alpha^*(x)\beta^*(x)\left[(-1)^{r+1}+\alpha^2(x)\right] + \beta^*(x)\alpha^*(x)\left[(-1)^{r+1}+\beta^2(x)\right]\right).$$
- **Statement discrepancy**: Expanding $(\alpha(x) - \beta(x))^2\bigl(Q_{h,n+r}(x) Q_{h,n-r}(x) - Q_{h,n}^2(x)\bigr)$ via Theorem 3.3 (Eq. (7)) and $(\alpha(x) - \beta(x))^2 = h^2(x) + 4$ yields the $\alpha^*(x)\beta^*(x)$ numerator coefficient
  $$-\alpha^{n+r}(x)\beta^{n-r}(x) + \alpha^n(x)\beta^n(x) = -(\alpha(x)\beta(x))^{n-r}\bigl(\alpha^{2r}(x) - (\alpha(x)\beta(x))^r\bigr) = -(-1)^{n-r}\bigl(\alpha^{2r}(x) - (-1)^r\bigr) = (-1)^{n+r+1}\bigl[(-1)^{r+1} + \alpha^{2r}(x)\bigr]$$
  (equivalently, following the source proof at `main.tex:390-400`, $(\alpha(x)\beta(x))^n\bigl[1 - (\alpha(x)/\beta(x))^r\bigr] = (-1)^n\bigl[1 - (-1)^r\alpha^{2r}(x)\bigr] = (-1)^{n+r+1}\bigl[(-1)^{r+1} + \alpha^{2r}(x)\bigr]$), together with the symmetric coefficient $(-1)^{n+r+1}\bigl[(-1)^{r+1} + \beta^{2r}(x)\bigr]$ on $\beta^*(x)\alpha^*(x)$. Thus the exponents inside the brackets are $\alpha^{2r}(x)$ and $\beta^{2r}(x)$ rather than $\alpha^2(x)$ and $\beta^2(x)$ (which coincide only at $r = 1$, yielding Corollary 3.9).
- **Counterexample**: Taking $K = \mathbb{R}$, the $1$-dimensional unital $\mathbb{R}$-algebra $A = \mathbb{R}$ ($m = 0$, basis $\{1\}$), $h(x) = 1$, $x = 0$, $n = 0$, and $r = 0$ satisfies all standing assumptions of Section 3 and $r \le n$. The left-hand side is $Q_{h,0}(0)^2 - Q_{h,0}(0)^2 = 0$, whereas the printed right-hand side evaluates to
  $$\frac{(-1)^1}{1^2 + 4}\left(1\cdot 1 \cdot [(-1)^1 + \alpha(0)^2] + 1\cdot 1 \cdot [(-1)^1 + \beta(0)^2]\right) = -\frac{1}{5}(\alpha(0)^2 + \beta(0)^2 - 2) = -\frac{1}{5} \ne 0,$$
  since $\alpha(0) + \beta(0) = 1$ and $\alpha(0)\beta(0) = -1$ give $\alpha(0)^2 + \beta(0)^2 = 3$. The same discrepancy persists for interior values $r \ge 2$ (for example, at $n = r = 2$, $Q_{h,4}(0)Q_{h,0}(0) - Q_{h,2}(0)^2 = -1$ while the printed formula evaluates to $-1/5$).
- **Formalization**:
  - `Papers.arxiv_1611_04993.theorem_3_8_printed_counterexample` (`Papers/arxiv_1611_04993/AlgebraHFibonacci.lean`) verifies the $n = r = 0$ counterexample above.
  - `Papers.arxiv_1611_04993.algebraHFib_catalan` (`Papers/arxiv_1611_04993/AlgebraHFibonacci.lean`) proves the amended identity with $\alpha^{2r}(x)$ and $\beta^{2r}(x)$ for all $r \le n$, and `Papers.arxiv_1611_04993.algebraHFib_cassini` deduces Corollary 3.9 as the $r = 1$ specialization.

### 2. Positivity hypothesis in Section 2, Property 6 (asymptotic ratio limit, `main.tex:200-201`)

- **Compiled location**: `main.tex`, Section 2, Property 6 (lines 200–201).
- **Printed statement**: $\lim_{n \to \infty} \frac{F_{h,n+1}(x)}{F_{h,n}(x)} = \alpha(x)$, stated without a sign condition on $h(x)$.
- **Clarified hypothesis**: Since $\alpha(x)\beta(x) = -1$ with $\alpha(x) > 0 > \beta(x)$, the root $\alpha(x)$ strictly dominates $|\beta(x)|$ if and only if $h(x) > 0$ (where $\alpha(x) > 1 > |\beta(x)|$). For $h(x) = 0$, the sequence $F_{h,n}(x)$ alternates $0, 1, 0, 1, \ldots$, so $F_{h,n+1}(x)/F_{h,n}(x)$ is undefined at even $n$ and fails to converge to $\alpha(x) = 1$. For $h(x) < 0$, one has $|\beta(x)| > 1 > \alpha(x) > 0$, so the ratio instead converges to $\beta(x) \ne \alpha(x)$ (for instance, at $h(x) = -1$, $F_{-1,n}(x) = (-1)^{n+1} F_{1,n}(x)$, giving $F_{-1,n+1}(x)/F_{-1,n}(x) \to -\frac{1+\sqrt{5}}{2} = \beta(x) \ne \alpha(x)$).
- **Formalization**: `Papers.arxiv_1611_04993.tendsto_realHFib_succ_div` (`Papers/arxiv_1611_04993/RealHFibonacci.lean`) proves the ratio limit under the explicit positivity hypothesis `0 < h.eval x`.

### 3. Upper summation limit in the recall of $U_n(t)$ (Section 2, Property 4, `main.tex:179-185`)

- **Compiled location**: `main.tex`, Section 2, Property 4 (lines 179–185).
- **Clarification**: The displayed relation $F_{h,n}(x) = i^{n-1} U_{n-1}\!\left(\frac{h(x)}{2i}\right)$ holds verbatim for the standard Chebyshev polynomial of the second kind $U_m(t) = \sum_{j=0}^{\lfloor m/2 \rfloor} (-1)^j \binom{m-j}{j} (2t)^{m-2j}$. The parenthetical recall of $U_n(t)$ at `main.tex:183-184` prints the upper limit as $\lfloor (n-1)/2 \rfloor$ rather than $\lfloor n/2 \rfloor$, which omits the constant term $(-1)^m$ for even $n = 2m \ge 2$ (e.g., giving $4t^2$ instead of $U_2(t) = 4t^2 - 1$ at $n = 2$).
- **Formalization**: `Papers.arxiv_1611_04993.realHFib_eq_chebyshevU` (`Papers/arxiv_1611_04993/RealHFibonacci.lean`) formalizes Property 4 using Mathlib's standard `Polynomial.Chebyshev.U`.

## Source & Attribution

- **Title**: *On h(x)-Fibonacci polynomials in an arbitrary algebra*
- **Author(s)**: Cristina Flaut, Vitalii Shpakivskyi, Elena Vlad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1611.04993 (`arXiv:1611.04993v1`, submitted `2016-11-15`); DOI: https://doi.org/10.1016/j.chaos.2017.03.040; Published in *Chaos, Solitons & Fractals* (`math.RA`, DOI `10.1016/j.chaos.2017.03.040`).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the definitions, properties, propositions, theorems, corollaries, and remarks in `main.tex` (`arXiv:1611.04993v1`). All declarations live inside `namespace Papers.arxiv_1611_04993` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Module Map

- **`Papers/arxiv_1611_04993/RealHFibonacci.lean`**: Formalizes Section 1 (Eq. (1)) and Section 2 (Properties 1–10, Eqs. (2)–(5)):
  - `realHFibPoly`, `realHFib`, `realHFib_eq_horadam`: the $h(x)$-Fibonacci polynomials $F_{h,n}(x)$ and their Horadam linear-recurrence characterization (Eq. (1)).
  - `charRootPlus`, `charRootMinus`: characteristic roots $\alpha(x), \beta(x) = (h(x) \pm \sqrt{h(x)^2 + 4})/2$ (Eq. (3)).
  - `realHFib_generating_powerSeries`, `realHFib_generating_tsum`: formal power series and analytic generating function $g(t) = t / (1 - h(x)t - t^2)$ (Property 1).
  - `realHFib_eq_sum_choose`, `realHFib_eq_sum_choose_odd`, `realHFib_eq_chebyshevU`: binomial sums (Eq. (2)) and Chebyshev polynomial of the second kind representation (Properties 2–4).
  - `realHFib_binet`, `tendsto_realHFib_succ_div`, `mul_sum_realHFib_eq`, `sum_realHFib_eq`: Binet formula (Eq. (4)), asymptotic ratio limit $\lim_{n\to\infty} F_{h,n+1}(x)/F_{h,n}(x) = \alpha(x)$ for $h(x) > 0$, and finite sum identity (Eq. (5); Properties 5–7).
  - `realHFib_catalan`, `realHFib_vajda`, `realHFib_eq_sum_iteratedDeriv`: Catalan's identity, Vajda's identity, and higher-derivative expansion (Properties 8–10).
- **`Papers/arxiv_1611_04993/AlgebraHFibonacci.lean`**: Formalizes Section 3 (Eqs. (6)–(8), Definitions 3.1 and 3.5, Proposition 3.2, Theorems 3.3, 3.6, 3.8, and 3.11, Corollary 3.9, and Remarks 3.4, 3.7, and 3.10):
  - `algebraHFib`, `algebraHFib_add_two`, `mul_sum_algebraHFib_eq`, `sum_algebraHFib_eq`: $h(x)$-Fibonacci elements $Q_{h,n}(x) = \sum_{k=0}^m F_{h,n+k}(x) e_k$ in an arbitrary unital (possibly non-associative) $(m+1)$-dimensional $K$-algebra $A$ over a field $K$ extending $\mathbb{R}$, three-term recurrence, and finite sum identity (Definition 3.1, Eq. (6), Proposition 3.2(i)–(ii)).
  - `charRootPlusAlg`, `charRootMinusAlg`, `algebraHFib_binet`: elements $\alpha^*(x), \beta^*(x) \in A$ and Binet-style formula (Theorem 3.3, Eq. (7)).
  - `algebraHFibGenSeries`, `algebraHFibGenSeries_convolution`, `summable_algebraHFibGenFun`, `algebraHFibGenFun_eq`: formal Cauchy-product recurrence and Banach-algebra analytic generating function (Definition 3.5, Eq. (8), Theorem 3.6).
  - `algebraHFib_catalan`, `theorem_3_8_printed_counterexample`, `algebraHFib_cassini`, `algebraHFib_docagne`: Catalan-style identity with amended exponents $\alpha^{2r}(x), \beta^{2r}(x)$ (Theorem 3.8, see `## Formalization Notes`), Cassini-style identity at $r = 1$ (Corollary 3.9), and d'Ocagne-type identity (Theorem 3.11).
  - `quaternionHFib_binet`, `octonionHFib_binet`: concrete instantiations on the quaternion algebra $\mathbb{H}$ (`Quaternion ℝ`) and the non-associative octonion algebra $\mathbb{O}$ (`TauCeti.Octonion ℝ`) (Remarks 3.4, 3.7, and 3.10).

## Scope

All formalized theorems and counterexamples in `Papers.arxiv_1611_04993` hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Natural side conditions implicit in division, convergence, or asymptotic formulas in the source text (such as $h(x) \ne 0$, $h(x) > 0$, $1 \le n$, $r \le n$, $|t|\alpha(x) < 1$, and $|t||\beta(x)| < 1$) are stated explicitly as hypotheses.
