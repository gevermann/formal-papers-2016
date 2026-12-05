# Formalization of `arXiv:1608.02228v2`

Lean 4 formalization of:
- **Title**: *Further investigations on a question of Zhang and Lü*
- **Authors**: Abhijit Banerjee and Bikash Chakraborty
- **Identifier**: [`arXiv:1608.02228v2`](https://arxiv.org/abs/1608.02228v2) (published in *Ann. Univ. Paedagog. Crac. Stud. Math.*, 14 (2015), pp. 105–119, DOI: [10.1515/aupcsm-2015-0008](https://doi.org/10.1515/aupcsm-2015-0008))

## Source & Attribution

- **Title**: *Further investigations on a question of Zhang and Lü*
- **Author(s)**: Abhijit Banerjee, Bikash Chakraborty
- **Copyright**: Copyright © 2016 Abhijit Banerjee, Bikash Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.02228 (`arXiv:1608.02228v2`); DOI: https://doi.org/10.1515/aupcsm-2015-0008; Ann. Univ. Paedagog. Crac. Stud. Math., 14 (2015), pp 105 to 119
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All Lean 4 declarations reside inside `namespace Papers.arxiv_1608_02228`, build on canonical `Mathlib.Analysis.Complex.ValueDistribution` and `PaperLib.Analysis.{Nevanlinna,Complex,MeromorphicDifference}` carriers, and compile with **zero `sorry`s** under **standard Lean axioms**.

The formalization covers every mathematical definition (`Definitions 1.1–1.7`), supporting Nevanlinna lemma (`Lemmas 2.1–2.14`), main theorem (`Theorem 1.1`, equations `(1.15)`–`(1.17)`), deduced uniqueness corollaries (`Theorem D`, `Theorem F`, `Theorem C`), sharpness/necessity examples (`Examples 1.1–1.3`), and a standing-hypothesis non-vacuity witness (`theorem_1_1_nonvacuous`). Background literature citations (`Theorem A`, `Theorem B`, `Theorem E`, `Theorem G`, and open `Questions 1.1–1.3` from Section 1) are introductory motivation in the source paper.

## Formalization Notes

1. **Repairable pole-sharing hypothesis in Lemma 2.11 (`arXiv:1608.02228v2`, `main.tex:249-254`)**:
   - The literal statement claims that if $F$ and $G$ share $(1, l)$, $\overline{N}(r, F) = \overline{N}(r, G)$, and $H \not\equiv 0$, then
     $$N(r, \infty; H) \leq \overline{N}(r, \infty; F) + \overline{N}(r, 0; F \mid \geq 2) + \overline{N}(r, 0; G \mid \geq 2) + \overline{N}_0(r, 0; F') + \overline{N}_0(r, 0; G') + \overline{N}_L(r, 1; F) + \overline{N}_L(r, 1; G) + S(r, f).$$
   - There are two gaps in this literal phrasing: (a) equality of the total truncated pole counts $\overline{N}(r, \infty; F) = \overline{N}(r, \infty; G)$ does not constrain pole locations, so any pole of $G$ not shared with $F$ creates a simple pole of $H$ unaccounted for by $\overline{N}(r, \infty; F)$ alone; and (b) `main.tex:251` writes an unbound symbol $S(r, f)$ instead of $S(r, F)$.
   - **Formalized counterexample**: In [`ErrataCounterexample.lean`](Papers/arxiv_1608_02228/ErrataCounterexample.lean), theorem `Papers.arxiv_1608_02228.lemma_2_11_literal_false` proves under standard Lean axioms that for every $l : \mathbb{N}_\infty$, the explicit non-constant rational functions `exF z = 1 + (z - 1)⁻²` and `exG z = 1 + (z + 1)⁻²` share $(1, l)$, satisfy $\overline{N}(r, \infty; F) = \overline{N}(r, \infty; G) = \log r$ for $r \geq 1$ and $H(z) = 2 / ((z - 1)(z + 1)) \not\equiv 0$, yet satisfy $N(r, \infty; H) = 2 \log r$ while all other terms on the right-hand side vanish.
   - **Formalized repairs and downstream validity**: In [`LemmasShared.lean`](Papers/arxiv_1608_02228/LemmasShared.lean), `Papers.arxiv_1608_02228.logCounting_auxH_top_le_general` retains $\overline{N}(r, \infty; F) + \overline{N}(r, \infty; G) + \overline{N}(r, 0; a) + \overline{N}(r, \infty; a)$ for arbitrary $(1, l)$-sharing functions outside zeros and poles of $a$, and `Papers.arxiv_1608_02228.logCounting_auxH_top_le_of_shares_top` assumes $F$ and $G$ share $(\infty, 0)$ outside zeros and poles of $a$ (`SharesWeightedOn F G ⊤ 0 {z | meromorphicOrderAt a z = 0}`) to recover the single $\overline{N}(r, \infty; F)$ term. Because $F = f^n / a$ and $G = M[f] / a$ in Sections 2 and 3 (`main.tex:273, 281, 348`) genuinely share $(\infty, 0)$ away from $a$'s zeros and poles, `Theorem 1.1` (`Papers.arxiv_1608_02228.theorem_1_1`), `Theorem D`, `Theorem F`, and `Theorem C` all hold cleanly.
2. **Minor proof omissions in Section 3, Case 2 (`arXiv:1608.02228v2`, `main.tex:349-353`)**:
   - In the unnumbered display in Case 2 of Section 3 (`main.tex:352`), $\delta_{\mu_2^*}(0, f)$ is written without its coefficient $\mu_2$ (the factor $\mu_2$ is present on the preceding line `main.tex:351` and in `(1.15)` at `main.tex:168`).
   - At `main.tex:349`, the proof applies `(1.15)` uniformly across all $l \geq 0$; this is valid because `(1.16)` ($l = 1$) and `(1.17)` ($l = 0$) each imply `(1.15)` (using $\Theta(\infty, f), \Theta(0, f), \delta_{1+k}(0, f) \leq 1$). The formalization proves these implications directly inside `Papers.arxiv_1608_02228.theorem_1_1`.

---

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1608_02228/Defs.lean) | `IsNonconstantMeromorphic`, `IsFiniteMeasureSmallError` ($S(r,f)$), `IsSmallFunction`, `valDivisor` (aliasing `ValueDistribution.valueDivisor`), `countingGe`, `reducedCountingGe`, `countingLe`, `reducedCountingLe`, `pTruncatedLogCounting` ($N_p$), `deficiencyP` ($\delta_p$), `ramificationIndex` ($\Theta$), `deficiency` ($\delta$), `mu` ($\mu_p$), `muStar` ($\mu_p^*$) (`Definitions 1.1–1.4`). |
| [`RationalDichotomy.lean`](Papers/arxiv_1608_02228/RationalDichotomy.lean) | Rational vs. transcendental dichotomy for non-constant meromorphic `f : ℂ → ℂ`, polynomial divisor and counting asymptotics, codiscrete utilities. |
| [`RationalSmallError.lean`](Papers/arxiv_1608_02228/RationalSmallError.lean) | Closure calculus for `IsFiniteMeasureSmallError`, logarithmic derivative lemma, First Main Theorem, Mokhon'ko's rational composition theorem (`Lemma 2.5`), and non-constancy of $f^n / a$. |
| [`SecondMainSmallError.lean`](Papers/arxiv_1608_02228/SecondMainSmallError.lean) | Unified Nevanlinna Second Main Theorem in ramification and truncated forms under `IsFiniteMeasureSmallError` for both rational and transcendental functions. |
| [`SharingCounting.lean`](Papers/arxiv_1608_02228/SharingCounting.lean) | Relative sharing counting functions `reducedCountingLeft` ($\overline{N}_L$, aliasing `ValueDistribution.sharedHigherLogCounting`), `countingEqualOne` ($N_E^{1)}$, aliasing `ValueDistribution.sharedSimpleLogCounting`), `reducedCountingEqualGeTwo` ($\overline{N}_E^{(2}$, aliasing `ValueDistribution.sharedEqualGeTwoLogCounting`), and zero-derivative avoiding counting `zeroDerivAvoid` / `reducedZeroDerivAvoid` (`Definition 1.5`, Section 2). |
| [`SharingDefs.lean`](Papers/arxiv_1608_02228/SharingDefs.lean) | Weighted sharing `weightedMult`, `SharesWeightedOn`, `SharesWeighted` (aliasing `ValueDistribution.SharesValueWithWeight`), `SharesSmallFunWeighted`, and the sharing partition and `l`-dependent upper bounds (`Definition 1.6`, Section 2). |
| [`DiffPolynomials.lean`](Papers/arxiv_1608_02228/DiffPolynomials.lean) | `DiffMonomial`, `DiffPolynomial`, meromorphic orders, pole sharing of $f^n / a$ and $M[f] / a$, and the auxiliary function `auxH` (aliasing `ValueDistribution.yiAuxH`, Eq. `(2.1)`) with its integration when $H \equiv 0$ (Eq. `(3.3)`) (`Definition 1.7`). |
| [`ErrataCounterexample.lean`](Papers/arxiv_1608_02228/ErrataCounterexample.lean) | Rational counterexample (`exF`, `exG`) proving `lemma_2_11_literal_false` for the literal statement of Lemma 2.11 (`main.tex:249-254`). |
| [`LemmasBasic.lean`](Papers/arxiv_1608_02228/LemmasBasic.lean) | Deficiency bounds, `2 Θ(0, f) ≤ 1 + δ_2(0, f)` (`Lemma 2.1`), `Theorem D (n=1) ⇒ Theorem F`, product truncation `N_p(r, ∞; f₁ f₂)` (`Lemma 2.7`), and `N_p(r, 0; f^{(k)})` (`Lemma 2.8`). |
| [`LemmasMonomial.lean`](Papers/arxiv_1608_02228/LemmasMonomial.lean) | Characteristic and counting bounds for differential monomials (`Lemmas 2.2, 2.3, 2.4, 2.6, 2.9`) and `(f^n/a) · (M[f]/a) ≢ 1` (`Lemma 2.10`). |
| [`LemmasShared.lean`](Papers/arxiv_1608_02228/LemmasShared.lean) | Proximity small-error bound for `auxH`, repaired Lemma 2.11 (`logCounting_auxH_top_le_general`, `logCounting_auxH_top_le_of_shares_top`), the unnumbered pole bound in the proof of Lemma 2.14 (`logCounting_auxH_top_le_of_shares_one_top_and_poles`), and `Lemmas 2.12–2.14`. |
| [`Examples.lean`](Papers/arxiv_1608_02228/Examples.lean) | `derivMonomial` and Section 1 sharpness/necessity examples `example_1_1` ($e^{e^z}$), `example_1_2` ($A e^z + B e^{-z}$, $a(z) = z^{-1}$), and `example_1_3` ($f^2 + 2f$ vs. $f'''$ at $l = 0$). |
| [`MainTheorem.lean`](Papers/arxiv_1608_02228/MainTheorem.lean) | `theorem_1_1` (`Theorem 1.1`), `theorem_D` (`Theorem D`), `theorem_F` (`Theorem F`), `theorem_C` (`Theorem C`), and `theorem_1_1_nonvacuous`. |
