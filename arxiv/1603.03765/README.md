# Infinite Series Involving Fibonacci Numbers Via Apéry-Like Formulae

Formalization in Lean 4 of Chance Sanford's *Infinite Series Involving Fibonacci Numbers Via
Apéry-Like Formulae* (`arXiv:1603.03765v1`, dated 2016-03-10), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and boundary clarifications identified while
formalizing Chance Sanford's *Infinite Series Involving Fibonacci Numbers Via Apéry-Like Formulae*
(`arXiv:1603.03765v1`, dated 2016-03-10, source file `main.tex`). All statements below refer to the
compiled LaTeX body strictly before `\end{document}`.

---

### 1. Lemma 6, Eq. (8) (`main.tex`, line 230)

#### Note

For odd $p$, even $m$, and $n \geq 1$, Lemma 6 (Eq. (8)) prints
$$F_{mp^n} = F_{mp} \prod_{j=1}^{n-1} \left[ 1 + \sum_{k=1}^{(p-1)/2} L_{2mp^j} \right],$$
omitting the summation variable $k$ from the Lucas subscript $L_{2kmp^j}$ (cf. the analogous
alternating formula in Lemma 7, Eq. (9), at line 239 and the numerator
$\sum_{k=1}^{(p-1)/2} L_{2kmp^n}$ in Theorem 7, Eq. (31), at line 594).

#### Counterexample and Formalization

At $p = 5$, $m = 2$, and $n = 2$, the literal printed right-hand side evaluates to
$$F_{10} (1 + 2 L_{20}) = 55 \cdot (1 + 2 \cdot 15127) = 1{,}664{,}025,$$
whereas $F_{2 \cdot 5^2} = F_{50} = 12{,}586{,}269{,}025$.

- **Counterexample and formalization**: `Papers.arxiv_1603_03765.not_lemma6_as_written` in
  `Papers/arxiv_1603_03765/Preliminaries.lean` proves the negation of the literal printed universal
  identity.
- **Amended Lean theorem**: `Papers.arxiv_1603_03765.fib_even_mul_odd_pow` proves the corrected
  identity
  $$F_{mp^n} = F_{mp} \prod_{j=1}^{n-1} \left[ 1 + \sum_{k=1}^{(p-1)/2} L_{2kmp^j} \right].$$

---

### 2. Theorem 5, Eq. (24) (`main.tex`, line 476)

#### Note

Eq. (24) of Theorem 5 (line 476) prints
$$\sum_{n=0}^{\infty} \frac{F_{2^{n+2}} \left[ (-1)^m + \sum_{k=0}^{m-1} (-1)^k L_{(m-k)2^{j+1}} \right]}{F_{(2m+1)2^{n+2}}} = \frac{1}{F_{2m+1} L_{2m+1}}.$$
This display has two typographical mismatches relative to the telescoping proof itself (line 522) and
Remark 5 (Eq. (26), line 534):

1. The constant $-1$ from the numerator difference $B_n - B_{n+1}$ is omitted inside the bracket
   $(-1)^m - 1 + \cdots$.
2. The Lucas subscript writes $L_{(m-k)2^{j+1}}$ with a free variable $j$ instead of
   $L_{2(m-k)2^{n+1}} = L_{(m-k)2^{n+2}}$. (Intermediate displays at lines 500 and 508–510 also omit
   the factor of $2$ in $B_0$ or carry $j$ before reaching the correct formula at line 522.)

#### Counterexamples and Repair

For $m = 1$, the right-hand side is $\frac{1}{F_3 L_3} = \frac{1}{8}$. Under $j = n$, every term on
the left-hand side lies strictly below the repaired summand (and strictly so at $n = 0$, where the
printed $n = 0$ term is $\frac{F_4(L_2 - 1)}{F_{12}} = \frac{6}{144}$ versus the repaired
$\frac{F_8 - 2F_4}{F_{12}} = \frac{15}{144}$); under $j = n + 1$, every term lies strictly above
the repaired summand (at $n = 0$, $\frac{F_4(L_4 - 1)}{F_{12}} = \frac{18}{144}$). Thus neither
reading equals $\frac{1}{8}$.

- **Counterexample and formalization**: `Papers.arxiv_1603_03765.not_thm5_as_written_j_eq_n` and
  `Papers.arxiv_1603_03765.not_thm5_as_written_j_eq_n_add_one` in
  `Papers/arxiv_1603_03765/Series.lean` refute the printed statement under both $j = n$ and
  $j = n + 1$.
- **Amended Lean theorems**: `Papers.arxiv_1603_03765.hasSum_fib_two_pow_mul_odd_telescope` and
  `Papers.arxiv_1603_03765.tsum_fib_two_pow_mul_odd_telescope` prove the corrected series from
  line 522,
  $$\sum_{n=0}^{\infty} \frac{F_{2^{n+2}} \left[ (-1)^m - 1 + \sum_{k=0}^{m-1} (-1)^k L_{2(m-k)2^{n+1}} \right]}{F_{(2m+1)2^{n+2}}} = \frac{1}{F_{2m+1} L_{2m+1}},$$
  and `hasSum_fib_two_pow_add_three_sub_two_fib_add_two` verifies the $m = 1$ corollary (Remark 5,
  Eq. (26), line 534).

---

### 3. Theorems 7 and 8, Eqs. (31) and (33) (`main.tex`, lines 591–595 and 612–617)

#### Note

Theorem 7 (Eq. (31), lines 591–595) states
$$\sum_{n=1}^{\infty} \frac{\sum_{k=1}^{(p-1)/2} L_{2kmp^n}}{F_{mp^{n+1}}} = \frac{1}{F_{mp}}$$
for "odd $p$ and even $m$", and Theorem 8 (Eq. (33), lines 612–617) states
$$\sum_{n=1}^{\infty} \frac{(-1)^{n(p-1)/2} \sum_{k=1}^{(p-1)/2} (-1)^k L_{2kp^n}}{F_{p^{n+1}}} = \frac{1}{F_p}$$
for "odd $p$". Both statements require excluding the positive odd boundary value $p = 1$ (i.e.
$3 \leq p$, alongside positive even $2 \leq m$ in Theorem 7).

At $p = 1$ (with $m \geq 2$ even in Theorem 7), every denominator remains strictly positive
($F_{m \cdot 1^{n+2}} = F_m > 0$ and $F_{1^{n+2}} = F_1 = 1 > 0$), so the breakdown is not a
zero-denominator artifact. Rather, $(p - 1)/2 = 0$ makes the inner sum $\sum_{k=1}^{0}$ empty, so
every summand vanishes while the telescoping sequence $B_n \equiv 1$ fails to tend to $0$ as
$n \to \infty$. Consequently, the left-hand side sums to $0$, whereas the right-hand side is
$1 / F_{mp} = 1 / F_m > 0$ in Theorem 7 (e.g. $0 \neq 1 / F_2 = 1$ at $m = 2$) and
$1 / F_1 = 1$ in Theorem 8.

#### Counterexamples and Repair

- **Counterexamples**: `Papers.arxiv_1603_03765.not_thm7_at_p_one` and
  `Papers.arxiv_1603_03765.not_thm8_at_p_one` in `Papers/arxiv_1603_03765/HigherSeries.lean` disprove
  both unrestricted odd-$p$ identities at $p = 1$ (with $m = 2$ for Theorem 7).
- **Amended Lean theorems**: `Papers.arxiv_1603_03765.hasSum_odd_base_even_mul_fib_telescope`,
  `tsum_odd_base_even_mul_fib_telescope`, `hasSum_odd_base_alt_fib_telescope`, and
  `tsum_odd_base_alt_fib_telescope` prove Theorems 7 and 8 with the sharp boundary guard `3 ≤ p`
  (and `2 ≤ m` in Theorem 7).

## Source & Attribution

- **Title**: *Infinite Series Involving Fibonacci Numbers Via Apéry-Like Formulae*
- **Author(s)**: Chance Sanford
- **Copyright**: Copyright © 2016 Chance Sanford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.03765 (`arXiv:1603.03765v1`); arXiv math.NT (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable compiled result from `main.tex` (Sections 1–3, Lemmas 1–8, Theorems 1–9, and all
accompanying remarks and specializations) is formalized inside `namespace Papers.arxiv_1603_03765`
across `Preliminaries`, `Series`, and `HigherSeries`:

- **Mathematical carriers**: `Nat.fib` (Mathlib), `Nat.lucas` (`PaperLib.Data.Nat.Zeckendorf`),
  `Real.goldenRatio` and `Real.goldenConj` (Mathlib), and `HasSum` / `Summable` / `tsum`
  (Mathlib).
- **Formalization notes handled explicitly**: Typographical discrepancies in Lemma 6 (Eq. (8),
  `main.tex`, line 230) and Theorem 5 (Eq. (24), `main.tex`, line 476), together with the `3 ≤ p`
  non-decay boundary guard on Theorems 7–8 (Eqs. (31) and (33), `main.tex`, lines 591–595 and
  612–617), are documented in `## Formalization Notes`, accompanied by Lean counterexamples
  (`not_lemma6_as_written`, `not_thm5_as_written_j_eq_n`, `not_thm5_as_written_j_eq_n_add_one`,
  `not_thm7_at_p_one`, `not_thm8_at_p_one`) and proofs of the repaired statements.
- **Explicit standing positive-even conventions**: In Theorems 6 and 9 (`p` even) and Theorem 7
  (`m` even), the standing positive-integer conventions (`2 ≤ p`, `2 ≤ m`) exclude the degenerate
  `p = 0` and `m = 0` cases where denominators vanish.

## Section-to-Module Mapping

| Source location (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction): Apéry `B_k` & telescoping | `Papers.arxiv_1603_03765.Preliminaries` | `aperyB`, `aperyB_sub_succ`, `apery_finite_telescoping`, `hasSum_sub_succ_of_antitone`, `hasSum_sub_succ_of_summable_norm` |
| Section 2: Binet form for `L_n` & asymptotic decay | `Papers.arxiv_1603_03765.Preliminaries` | `coe_lucas_eq`, `goldenRatio_pow_le_fib`, `goldenRatio_pow_le_lucas`, `tendsto_inv_fib_atTop_zero`, `tendsto_inv_lucas_rpow_atTop_zero` |
| Section 2: Lemma 1 (Eq. (1)) | `Papers.arxiv_1603_03765.Preliminaries` | `one_add_goldenRatio_two_mul_pow`, `one_add_goldenRatio_two_mul_pow_odd`, `one_add_goldenRatio_two_mul_pow_even` |
| Section 2: Lemma 2 (Eq. (2)) | `Papers.arxiv_1603_03765.Preliminaries` | `fib_two_pow_mul` |
| Section 2: Lemma 3 (Eqs. (3)–(4)) & Remark 1 | `Papers.arxiv_1603_03765.Preliminaries` | `fib_two_mul_add_one_mul`, `lucas_two_mul_add_one_mul`, `fib_odd_div_fib_odd`, `lucas_odd_div_lucas_odd` |
| Section 2: Lemma 4 (Eqs. (5)–(6)) | `Papers.arxiv_1603_03765.Preliminaries` | `fib_odd_pow_eq`, `lucas_odd_pow_eq`, `fib_odd_pow_eq_of_odd`, `lucas_odd_pow_eq_of_odd` |
| Section 2: Lemmas 5–8 (Eqs. (7)–(10); Lemma 6 repaired & refuted) | `Papers.arxiv_1603_03765.Preliminaries` | `fib_mul_even_pow`, `fib_even_mul_odd_pow`, `not_lemma6_as_written`, `fib_odd_pow_alt`, `lucas_even_pow` |
| Section 3: Theorem 1 (Eqs. (11), (13)–(14); Millin's series) | `Papers.arxiv_1603_03765.Series` | `hasSum_inv_fib_two_pow_add_three`, `tsum_inv_fib_two_pow_add_three`, `hasSum_inv_fib_two_pow`, `tsum_inv_fib_two_pow` |
| Section 3: Theorem 2 (Eq. (15)) & Remark 2 (Eq. (16)) | `Papers.arxiv_1603_03765.Series` | `hasSum_lucas_rpow_sub_one_div_fib_rpow`, `tsum_lucas_rpow_sub_one_div_fib_rpow`, `tsum_lucas_two_pow_succ_sub_one_div_fib`, `tsum_lucas_two_pow_succ_div_fib` |
| Section 3: Theorem 3 (Eq. (17)) & Remark 3 (Eqs. (18)–(21): `3^n`, `(4m+3)^n`, `7^n`) | `Papers.arxiv_1603_03765.Series` | `tsum_odd_pow_fib_telescope`, `tsum_lucas_sq_three_pow_div_fib`, `tsum_inv_fib_three_pow`, `tsum_inv_fib_four_mul_add_three_pow`, `tsum_inv_fib_seven_pow` |
| Section 3: Theorem 4 (Eq. (22)) & Remark 4 (Eq. (23)) | `Papers.arxiv_1603_03765.Series` | `hasSum_odd_pow_lucas_telescope`, `tsum_odd_pow_lucas_telescope`, `hasSum_lucas_two_mul_three_pow_div_lucas`, `tsum_lucas_two_mul_three_pow_div_lucas` |
| Section 3: Theorem 5 (Eqs. (24)–(25), repaired & refuted) & Remark 5 (Eq. (26)) | `Papers.arxiv_1603_03765.Series` | `odd_alt_lucas_two_pow_sum`, `tsum_fib_two_pow_mul_odd_telescope`, `tsum_fib_two_pow_add_three_sub_two_fib_add_two`, `not_thm5_as_written_j_eq_n`, `not_thm5_as_written_j_eq_n_add_one` |
| Section 3: Theorem 6 (Eq. (27)) & Remark 6 (Eq. (30)) | `Papers.arxiv_1603_03765.HigherSeries` | `hasSum_even_base_fib_telescope`, `tsum_even_base_fib_telescope`, `hasSum_inv_fib_mul_even_pow`, `tsum_inv_fib_mul_even_pow` |
| Section 3: Theorem 7 (Eq. (31), `3 ≤ p` guard & `p = 1` counterexample) & Remark 7 (Eq. (32), `p = 5, m = 4`) | `Papers.arxiv_1603_03765.HigherSeries` | `hasSum_odd_base_even_mul_fib_telescope`, `tsum_odd_base_even_mul_fib_telescope`, `not_thm7_at_p_one`, `hasSum_lucas_eight_add_sixteen_five_pow_div_fib`, `tsum_lucas_eight_add_sixteen_five_pow_div_fib` |
| Section 3: Theorem 8 (Eq. (33), `3 ≤ p` guard & `p = 1` counterexample) & Remark 8 (Eq. (35), `p = 3`) | `Papers.arxiv_1603_03765.HigherSeries` | `hasSum_odd_base_alt_fib_telescope`, `tsum_odd_base_alt_fib_telescope`, `not_thm8_at_p_one`, `hasSum_alt_lucas_two_mul_three_pow_div_fib`, `tsum_alt_lucas_two_mul_three_pow_div_fib` |
| Section 3: Theorem 9 (Eq. (36)) & Remark 9 (Eq. (37), `p = 2`) | `Papers.arxiv_1603_03765.HigherSeries` | `hasSum_even_base_lucas_sub_two_telescope`, `tsum_even_base_lucas_sub_two_telescope`, `hasSum_lucas_two_pow_sq_sub_one_div_lucas_sub_two`, `tsum_lucas_two_pow_sq_sub_one_div_lucas_sub_two` |

## Verification

Build the paper modules from the package root:

```bash
lake build Papers_arxiv_1603_03765
```
