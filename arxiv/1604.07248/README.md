# Extended Generalised Flett's Mean Value Theorem (`arXiv:1604.07248v1`)

Lean 4 formalization of Rupali Pandey and Sahadeo Padhye, *Extended Generalised Flett's Mean Value Theorem* (`arXiv:1604.07248v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies found in `main.tex` (`arXiv:1604.07248v1`, *Extended Generalised Flett's Mean Value Theorem* by Rupali Pandey and Sahadeo Padhye) together with compiling counterexamples and amended formulations in Lean 4.

### 1. Denominator in Theorem 3.1 (`main.tex:219`)

- **Source location**: `main.tex`, Section 3, Theorem (`main.tex:210-221`, specifically line 219).
- **Note**: The theorem statement prints $(f(b) - f(a)) / (b - a)$ as the prefactor:
  $$f'(\xi) = \frac{f(b) - f(a)}{b - a} \left[\sum_{i=1}^n \frac{g'_i(\xi)}{g_i(b) - g_i(a)}\right],$$
  whereas line 237 of the proof, line 252 of Example 3.2, and line 266 of Corollary 3.3 all use $n$ in the denominator (with $n \ge 1$).
- **Counterexample**: Formalized in `Papers.arxiv_1604_07248.egmvt_printed_formula_counterexample` (`Papers/arxiv_1604_07248/ExtendedGeneralizedMVT.lean`). Taking the paper's own Example 3.2 ($n = 2$, $[a, b] = [0, 3]$, $f(x) = x + 1$, $g_1(x) = x^2 + 4x - 4$, $g_2(x) = x^2 + 3x$), all hypotheses hold ($g'_1(x) = 2x + 4 > 0$ and $g'_2(x) = 2x + 3 > 0$ on $(0, 3)$), yet for every $\xi \in (0, 3)$,
  $$\frac{f(3) - f(0)}{3 - 0} \sum_{i=1}^2 \frac{g'_i(\xi)}{g_i(3) - g_i(0)} = \frac{26\xi + 45}{126} < \frac{123}{126} < 1 = f'(\xi).$$
- **Formalized statement**: `Papers.arxiv_1604_07248.extended_generalized_mvt` (`Papers/arxiv_1604_07248/ExtendedGeneralizedMVT.lean`) replaces $(b - a)$ by $n \ge 1$.

### 2. Missing Boundary-Growth Hypothesis in Theorem 4.1 (`main.tex:290-356`)

- **Source location**: `main.tex`, Section 4, Theorem (`main.tex:290-298`) and Proof (`main.tex:300-356`, specifically lines 322-338).
- **Note**: For the auxiliary function
  $$G(x) = n\bigl(f^{(n)}(x) - f^{(n)}(a)\bigr) - \sum_{i=1}^n \frac{{}_a^b K(f)}{{}_a^b K(g_i)}\bigl(g_i(x) - g_i(a)\bigr),$$
  we have $G(a) = 0$, $G(b) = n\bigl((f^{(n)}(b) - f^{(n)}(a)) - (f(b) - f(a))\bigr)$, and $G'(b) = -(f(b) - f(a))\sum_{i=1}^n g'_i(b)/(g_i(b) - g_i(a)) < 0$ whenever $f^{(n+1)}(b) = 0$ and $f, g_1, \dots, g_n$ are strictly increasing with $g'_i(b) > 0$. In lines 322-338, the proof considers *"Let $G(b) \neq 0$ and $G(b) > 0$ (or $G(b) < 0$)"*, deduces $G'(b) < 0$ and $\exists x_1 \in (a, b)$ with $G(x_1) > G(b)$, and asserts $0 = G(a) < G(b) < G(x_1)$. That inequality fails whenever $G(b) < 0$ (equivalently $f^{(n)}(b) - f^{(n)}(a) < f(b) - f(a)$).
- **Counterexample**: Formalized in `Papers.arxiv_1604_07248.egfmvt_counterexample` (`Papers/arxiv_1604_07248/ExtendedGeneralizedFlettMVT.lean`). Take $n = 1$, $[a, b] = [0, 1]$, $f(x) = x$, and $g_1(x) = x$. Both $f$ and $g_1$ are smooth and strictly increasing on $[0, 1]$ with $f^{(2)}(0) = 0 = f^{(2)}(1)$, yet $G(1) = -1 < 0$ and for every $\xi \in (0, 1)$,
  $$f^{(2)}(\xi) = 0 \neq 1 = {}_0^1 K(f) \cdot \frac{g'_1(\xi)}{1 \cdot {}_0^1 K(g_1)}.$$
- **Amended formulations**:
  - `Papers.arxiv_1604_07248.extended_generalized_flett_mvt` and `Papers.arxiv_1604_07248.extended_generalized_flett_mvt_strictMono` (`Papers/arxiv_1604_07248/ExtendedGeneralizedFlettMVT.lean`) incorporate the boundary-growth hypothesis $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$ (so $G(b) \ge 0$).
  - `Papers.arxiv_1604_07248.extended_generalized_flett_mvt_general` gives the general boundary-sign condition $G(b) = 0 \vee G(b) \cdot G'(b) < 0$.

### 3. Minor Notation and Example Notes

- **Theorem 2.2 and Example 2.3 (`main.tex:176, 184, 198`)**: `main.tex:176` prints $C[A,b]$ for $C[a,b]$ and requires differentiability at the endpoints $a, b$ for $f'(a)$ and $f'(b)$ to be defined; `main.tex:184, 198` writes $X = [-2, 2]$ and $T = [-1, 1]$ for the curve points $(-2, -8)$ and $(1, 1)$ on $y = x^3$.
- **Corollary 3.3 (`main.tex:258-269`)**: Applying Theorem 3.1 to $\phi = f^{(k-1)}$ and $\psi_i = g_i^{(k-1)}$ requires $k \ge 1$ and $f^{(k-1)}, g_i^{(k-1)}$ continuous on $[a, b]$ and differentiable on $(a, b)$.
- **Example 4.2 (`main.tex:358-379`)**: For $f(x) = x^4 + 1$, $g_1(x) = x^2 - 2x + 12$, and $g_2(x) = x^2 + 4x$ on $[0, 4]$, $g'_1(1) = 0$ (so $g_1$ is increasing at $x = 4$ rather than on all of $[0, 4]$) and $f^{(3)}(4) = 96 \neq 0$; `Papers.arxiv_1604_07248.egfmvt_example` directly verifies that $\xi = 1 \in (0, 4)$ is the unique interior solution of the EGFMVT equation.

## Source & Attribution

- **Title**: *Extended Generalised Flett's Mean Value Theorem*
- **Author(s)**: Rupali Pandey, Sahadeo Padhye
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1604.07248 (`arXiv:1604.07248v1`); arXiv math.GM (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, proofs, and worked examples in `main.tex` (`arXiv:1604.07248v1`):

1. **Difference quotients and Lagrange's Mean Value Theorem** (`Defs.lean`):
   - The $n$-th derivative difference quotient ${}_a^b K(f^n, g^n)$ (`diffQuotient`) and slope quotient ${}_a^b K(f^n)$ (`slopeQuotient`).
   - Lagrange's Mean Value Theorem (`lagrange_mvt`, `lagrange_mvt_notation`).
   - A Flett-type boundary-derivative Rolle principle (`exists_deriv_eq_zero_of_boundary_sign`) unifying the interior critical-point arguments of Sections 2 and 4.
2. **Flett's Mean Value Theorems I and II** (`FlettMVT.lean`):
   - Flett's Mean Value Theorem-I (`flett_mvt_one`): interior integral mean value theorem on $(a, b)$ for continuous functions on $[a, b]$.
   - Flett's Mean Value Theorem-II (`flett_mvt_two`): existence of $\eta \in (a, b)$ with $f'(\eta) = {}_a^\eta K(f)$ when $f'(a) = f'(b)$.
   - Cubic curve tangent example (`flett_example_cubic`): $y = x^3$ on $[-2, 2]$ with unique interior point $\eta = 1$.
3. **Extended Generalized Mean Value Theorem** (`ExtendedGeneralizedMVT.lean`):
   - Mafuta's Extended Generalized Mean Value Theorem (`extended_generalized_mvt`) with the true denominator $n \ge 1$, together with a counterexample (`egmvt_printed_formula_counterexample`) to the printed $b - a$ denominator in `main.tex:219`.
   - Worked Example 3.2 (`egmvt_example`) on $[0, 3]$ with $\xi = 3/2$.
   - Higher-order $k$-th derivative corollary (`extended_generalized_mvt_higher`).
4. **Extended Generalized Flett's Mean Value Theorem** (`ExtendedGeneralizedFlettMVT.lean`):
   - Auxiliary function $G(x)$ (`egfmvtAux`) and general boundary-sign theorem (`extended_generalized_flett_mvt_general`).
   - Amended Theorem 4.1 (`extended_generalized_flett_mvt` and `extended_generalized_flett_mvt_strictMono`) incorporating the necessary boundary-growth condition $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$, together with a counterexample (`egfmvt_counterexample`) showing the statement fails without it.
   - Worked Example 4.2 (`egfmvt_example`) on $[0, 4]$ verifying $\xi = 1 \in (0, 4)$.

See `## Formalization Notes` for detailed notes on the statement discrepancies in `main.tex` resolved by the formalization.

## Module Map

- `Papers/arxiv_1604_07248/Defs.lean`: difference/slope quotients, Lagrange MVT, and boundary-derivative Rolle lemma.
- `Papers/arxiv_1604_07248/FlettMVT.lean`: Flett's Mean Value Theorems I and II and Example 2.3.
- `Papers/arxiv_1604_07248/ExtendedGeneralizedMVT.lean`: Extended Generalized MVT (amended Theorem 3.1), counterexample to printed denominator, Example 3.2, and Corollary 3.3.
- `Papers/arxiv_1604_07248/ExtendedGeneralizedFlettMVT.lean`: Extended Generalized Flett's MVT (amended Theorem 4.1 and general boundary-sign form), counterexample, and Example 4.2.
