# Logarithmic Form of Lagrange Inversion Formula (`arXiv:1602.03728v1`)

Lean 4 formalization (verified under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion formula"* ([arXiv:1602.03728v1](https://arxiv.org/abs/1602.03728)). All Lean declarations live under `namespace Papers.arxiv_1602_03728`.

## Formalization Notes

The note below records a minor typographical discrepancy encountered while formalizing A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion formula"* ([arXiv:1602.03728v1](https://arxiv.org/abs/1602.03728)).

---

### Note #1 — Omitted Outer Exponent $m$ in the Recalled Lagrange Inversion Formula (Section 1, Line 52)

1. **Source location**: `arXiv:1602.03728v1`, Section 1 (Introduction), line 52 (`main.tex`):
   $$f^{\langle -1 \rangle}(x) = \sum_{m \ge 1} \left.\frac{d^{m-1}}{dx^{m-1}}\left(\frac{x}{f(x)}\right)\right|_{x=0} \frac{x^m}{m!}.$$
2. **Mathematical explanation**: For $f(x) = a_1 x + a_2 \frac{x^2}{2!} + \cdots \in \mathbb{C}\llbracket x \rrbracket$ with $a_1 \ne 0$, the classical derivative-at-zero form of Lagrange's inversion formula (Stanley, *Enumerative Combinatorics*, Vol. 2, Theorem 5.4.2; printed accurately later in Section 5, line 275 of `arXiv:1602.03728v1` as $b_n = \left.\frac{d^{n-1}}{dx^{n-1}}\bigl(\frac{x}{f(x)}\bigr)^n\right|_{x=0}$) requires raising $\frac{x}{f(x)}$ to the $m$-th power before differentiating $m - 1$ times. Without the outer exponent $m$, the displayed expression already differs from $f^{\langle -1 \rangle}(x)$ at $m = 2$: for $f(x) = \frac{x}{1 + x}$, one has $\frac{x}{f(x)} = 1 + x$ and $f^{\langle -1 \rangle}(x) = \frac{x}{1 - x} = x + x^2 + x^3 + \cdots$, so $[x^2] f^{\langle -1 \rangle}(x) = 1$, whereas $\frac{1}{2!}\left.\frac{d}{dx}(1 + x)\right|_{x=0} = \frac{1}{2} \ne 1$. None of the paper's new results depend on line 52, since Section 5 uses the accurate exponent on line 275 and proves Lemma 7 directly via the chain rule.
3. **Compiling Lean counterexample**: [`Papers.arxiv_1602_03728.MvDiffOp.printed_line52_ne_substInv_complex`](Papers/arxiv_1602_03728/CompositionalInverse.lean) constructs $f(X) = X (1 + X)^{-1} \in \mathbb{C}\llbracket X \rrbracket$ satisfying $f(0) = 0$ and $f'(0) = 1 \ne 0$, verifies `MvDiffOp.xDiv f hf1 = 1 + X`, and shows both `[X^2] f^{\langle -1 \rangle}(X) = 1` and `((d/dX)^[2 - 1] (xDiv f hf1))|_{X=0} / 2! = 1 / 2`, so the unexponentiated series differs from `f^{\langle -1 \rangle}(X)`.
4. **Formalized statement**: [`Papers.arxiv_1602_03728.MvDiffOp.substInv_complex_eq_mk_iteratedDeriv_xDiv`](Papers/arxiv_1602_03728/CompositionalInverse.lean) (and [`Papers.arxiv_1602_03728.MvDiffOp.substInvOfIsUnit_eq_mk_iteratedDeriv_xDiv`](Papers/arxiv_1602_03728/CompositionalInverse.lean) over arbitrary commutative $\mathbb{Q}$-algebras) proves the repaired formal power series identity
   $$f^{\langle -1 \rangle}(X) = \sum_{m \ge 1} \left.\frac{d^{m-1}}{dX^{m-1}}\bigl(\mathrm{xDiv}\,f(X)^m\bigr)\right|_{X=0} \frac{X^m}{m!},$$
   and [`Papers.arxiv_1602_03728.MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv_xDiv`](Papers/arxiv_1602_03728/CompositionalInverse.lean) (together with [`Papers.arxiv_1602_03728.MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv`](Papers/arxiv_1602_03728/CompositionalInverse.lean)) proves over any commutative ring $R$ that for $f(0) = 0$, $f'(0) \in R^\times$, and $n \ge 1$,
   $$n! \cdot [X^n] f^{\langle -1 \rangle}(X) = \left.\frac{d^{n-1}}{dX^{n-1}}\bigl(\mathrm{xDiv}\,f(X)^n\bigr)\right|_{X=0},$$
   matching Section 5, line 275 of `arXiv:1602.03728v1`.

## Source & Attribution

- **Title**: *Logarithmic form of Lagrange inversion formula*
- **Author**: A. S. Dzhumadil'daev (Institute of Mathematics, Almaty, Kazakhstan)
- **Source**: [https://arxiv.org/abs/1602.03728](https://arxiv.org/abs/1602.03728) (formalized version: `arXiv:1602.03728v1`, dated 2016-01-23)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Public-Domain Dedication**: Dedicated to the public domain by A. S. Dzhumadil'daev under CC0 1.0 Universal (no explicit copyright reservation line is supplied in the source TeX).
- **Disclaimer of Warranties**: As set forth in Section 4(b) of the CC0 1.0 Universal legal code, the source work is provided "as-is", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1602_03728/` (`Papers.arxiv_1602_03728.*`) together with [`README.md`](README.md) constitute an AI-generated formalization adapted from `arXiv:1602.03728v1`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

All definitions, propositions, lemmas, corollaries, theorems, and worked examples of `arXiv:1602.03728v1` (Sections 1–5) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic assumptions (all declarations are in `namespace Papers.arxiv_1602_03728`):

1. **Three Multiplications on Multivariate Differential Operators (Section 2)**:
   - Formal $n$-variable differential operators `MvDiffOp n R` ($\mathrm{Diff}_n$) with coefficients in `MvPowerSeries (Fin n) R` over an arbitrary commutative ring $R$, homogeneous differential-order submodules `MvDiffOp.diffOrderSubmodule` ($\mathrm{Diff}_{n,k}$), and first-order vector fields `MvDiffOp.vectSubmodule` ($\mathrm{Vect}(n) = \mathrm{Diff}_{n,1}$).
   - Associative composition $\diamond$ (scoped `Ring` and `Algebra R` instances on `MvDiffOp n R`, acting faithfully on `MvPowerSeries (Fin n) R` over torsion-free rings via `MvDiffOp.act`), non-associative white multiplication $\circ$ (`MvDiffOp.white`), and associative commutative black multiplication $\bullet$ (`MvDiffOp.black` and `CommRing` / `Algebra R` on `BlackMvDiffOp n R`).
   - Proposition 2 (associativity of $\diamond$, commutativity/associativity of $\bullet$, white associator identity $(X, Y, Z)^\circ = (X \bullet Y) \circ Z$, Leibniz rule $X \circ (Y \bullet Z) = (X \circ Y) \bullet Z + Y \bullet (X \circ Z)$, left-symmetry $(X, Y, Z)^\circ = (Y, X, Z)^\circ$ on $\mathrm{Vect}(n)$) and Corollary 3 ($X \circ (Y \circ Z) = (X \diamond Y) \circ Z$ for $X \in \mathrm{Vect}(n)$).
2. **Set-Partition Formula for Compositions of First-Order Operators (Section 3)**:
   - Subset head $h(A) = \min(A)$, body $b(A) = A \setminus \{h(A)\}$, descending composition $L_A^\diamond$, white-nested block operator $L_A = L_{b(A)}^\diamond \circ L_{h(A)}$, and black partition product $L_\pi^\bullet = \prod_{A \in \pi}^\bullet L_A$ over `Finpartition`.
   - Theorem 4 ($L_m \diamond \cdots \diamond L_1 = \sum_{\pi \in \Pi(m)} L_\pi^\bullet$) via Eq. (1), Eq. (2), and Eq. (3), plus the explicit $5$-partition expansion for $m = 3$.
3. **Powers and Exponential Generating Series of Vector Fields via Bell Polynomials (Section 4)**:
   - Exact enumeration of finite set partitions with prescribed block-size multiplicities $k_{l_1, \dots, l_m} = \frac{m!}{\prod_{i=1}^m l_i! \, (i!)^{l_i}}$ (`MvDiffOp.prod_factorial_mul_card_finpartition_profile_eq`, `MvDiffOp.card_finpartition_profile_eq_rat`).
   - Theorem 5 ($L^m = Y_m^\bullet(L, L \circ L, \dots, L^{m-1} \circ L)$) over any commutative $\mathbb{Q}$-algebra $R$, explicit expansions of $L^3$ and $L^4$, Theorem 6 ($\sum_{m \ge 0} L^m z^m / m! = \exp^\bullet \sum_{m \ge 1} (L^{m-1} \circ L) z^m / m!$), and its black-logarithmic form $\sum_{m \ge 1} (L^{m-1} \circ L) z^m / m! = \ln^\bullet(1 + \sum_{m \ge 1} L^m z^m / m!)$.
   - Euler operator benchmark $L = x \partial$: white-idempotence $(x \partial)^{i-1} \circ (x \partial) = x \partial$, Touchard/Stirling identity $(x \partial)^m = \sum_{k=0}^m S(m, k) x^k \partial^k$, and $\exp(x \partial \, z) = \exp^\bullet(x \partial (e^z - 1)) = \sum_{i \ge 0} x^i \partial^i (e^z - 1)^i / i!$.
4. **Logarithmic Form of Lagrange Inversion and Cayley's Rooted-Tree Series (Sections 1 & 5)**:
   - Formal compositional group `MvDiffOp.FormalCompGroup R` ($R_1\llbracket X \rrbracket$, specializing to $\mathbf{C}_1\llbracket x \rrbracket$), classic derivative-at-zero Lagrange inversion, Eq. (4), and Lemma 7 ($b_n = \left.\bigl(\frac{1}{f'(x)}\frac{d}{dx}\bigr)^{n-1}\bigl(\frac{1}{f'(x)}\bigr)\right|_{x=0}$).
   - Theorem 1 (`MvDiffOp.substInvOfIsUnit_eq_logOf`, `MvDiffOp.FormalCompGroup.series_inv_eq_logOf`, `MvDiffOp.substInv_complex_eq_logOf`):
     $$f^{\langle -1 \rangle}(x) = \ln \sum_{m \ge 0} \left.\left(\frac{1}{f'(x)}\frac{d}{dx}\right)^m(e^x)\right|_{x=0} \frac{x^m}{m!}.$$
   - Section 5 Example $f(x) = x e^{-x}$: $f^{\langle -1 \rangle}(x) = \sum_{m \ge 1} m^{m-1} \frac{x^m}{m!}$, $\left.\bigl(\frac{e^x}{1-x}\frac{d}{dx}\bigr)^m(e^x)\right|_{x=0} = (m + 1)^{m - 1}$ for all $m \ge 0$, and $f^{\langle -1 \rangle}(x) = \ln \sum_{m \ge 0} (m + 1)^{m - 1} \frac{x^m}{m!}$.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_1602_03728`.

| Module | Source Coverage (`arXiv:1602.03728v1`) | Key Declarations |
|:--- |:--- |:--- |
| [`DiffOpMultiplications.lean`](Papers/arxiv_1602_03728/DiffOpMultiplications.lean) | Section 2 (lines 63–124): $\mathrm{Diff}_n$, $\mathrm{Diff}_{n,k}$, $\mathrm{Vect}(n)$, $\diamond$, $\circ$, $\bullet$, Proposition 2, Corollary 3 | `MvDiffOp`, `BlackMvDiffOp`, `MvDiffOp.comp_assoc`, `MvDiffOp.whiteAssoc_eq_black_white`, `MvDiffOp.white_black_leibniz`, `MvDiffOp.whiteAssoc_comm_of_mem_vect`, `MvDiffOp.white_white_eq_comp_white` |
| [`FirstOrderComposition.lean`](Papers/arxiv_1602_03728/FirstOrderComposition.lean) | Section 3 (lines 126–201): $h(A)$, $b(A)$, $L_A^\diamond$, $L_A$, $L_\pi^\bullet$, Eqs. (1)–(3), Theorem 4, $m = 3$ Example | `MvDiffOp.compDesc`, `MvDiffOp.blockOp`, `MvDiffOp.partBlackProd`, `MvDiffOp.white_blockOp_eq_insert`, `MvDiffOp.toBlack_compDesc_Icc_eq_sum_finpartition`, `MvDiffOp.comp_three_mem_vect_eq` |
| [`BellVectorFieldPowers.lean`](Papers/arxiv_1602_03728/BellVectorFieldPowers.lean) | Section 4 (lines 203–267): $k_{l_1,\dots,l_m}$, Theorem 5, $m = 3, 4$ Examples, Theorem 6, $\ln^\bullet$ identity, Euler operator $L = x \partial$ | `MvDiffOp.card_finpartition_profile_eq_rat`, `MvDiffOp.card_finpartition_Icc_three`, `MvDiffOp.toBlack_pow_eq_completeBellPoly`, `MvDiffOp.pow_eq_ofBlack_completeBellPoly`, `MvDiffOp.compExpSeries_eq_subst_exp_expGenSeries`, `MvDiffOp.expGenSeries_bellArgSeq_eq_logOf_compExpSeries`, `MvDiffOp.eulerOp_pow_eq_sum_stirlingSecond`, `MvDiffOp.coeff_compExpSeries_eulerOp_eq_sum_stirlingSecond` |
| [`CompositionalInverse.lean`](Papers/arxiv_1602_03728/CompositionalInverse.lean) | Section 1 (lines 50–53) & Section 5 (lines 271–300): $\mathbf{C}_1\llbracket x \rrbracket$, classic Lagrange inversion, Eq. (4), Lemma 7 | `MvDiffOp.FormalCompGroup`, `MvDiffOp.xDiv`, `MvDiffOp.substInv_complex_eq_mk_iteratedDeriv_xDiv`, `MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv_xDiv`, `MvDiffOp.printed_line52_ne_substInv_complex`, `MvDiffOp.iteratedDeriv_substInv_subst_eq`, `MvDiffOp.factorial_mul_coeff_substInv_eq` |
| [`LogLagrangeInversion.lean`](Papers/arxiv_1602_03728/LogLagrangeInversion.lean) | Section 1 (lines 55–57) & Section 5 (lines 301–309): Theorem 1 and Example $f(x) = x e^{-x}$ | `MvDiffOp.evalExpZero`, `MvDiffOp.substInvOfIsUnit_eq_logOf`, `MvDiffOp.substInvOfIsUnit_eq_logOf_act_lagrangeVect`, `MvDiffOp.FormalCompGroup.series_inv_eq_logOf`, `MvDiffOp.substInv_complex_eq_logOf`, `MvDiffOp.constantCoeff_iterate_treeParam_exp_eq`, `MvDiffOp.substInv_treeParam_eq_logOf` |

## Building

From the package root (`arxiv/1602.03728/`):

```bash
lake build --no-ansi -q Papers_arxiv_1602_03728
```
