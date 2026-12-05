# `arxiv-1608.02543`: *On the Generalizations Of Br\"{u}ck Conjecture*

Lean 4 formalization of Abhijit Banerjee and Bikash Chakraborty, *On the Generalizations Of Br\"{u}ck Conjecture*, `arXiv:1608.02543` (`arXiv:1608.02543v2`), written in English inside `namespace Papers.arxiv_1608_02543` using canonical Nevanlinna value-distribution carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

> **Important scope notice**: The paper's main result (`Theorem 1.1` in `main.tex:139-142`, `arXiv:1608.02543v2`) and `Remark 1.1` (`main.tex:143`) are **false as stated**. This formalization commits explicit disproofs under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — `Papers.arxiv_1608_02543.refutes_theorem_1_1`, `Papers.arxiv_1608_02543.refutes_theorem_1_1_with_condition_i`, and `Papers.arxiv_1608_02543.refutes_remark_1_1` — together with formalizations of all sound definitions, Section 2 lemmas (including disproof and repair of `Lemma 2.9`), and Section 1 examples (`1.1`–`1.15`). Strictly dependent Theorem 1.1 condition `(ii)` is omitted; see [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Generalizations of Br\"{u}ck Conjecture*
- **Author(s)**: Abhijit Banerjee, Bikash Chakraborty
- **Copyright**: Copyright © 2016 Abhijit Banerjee, Bikash Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.02543 (`arXiv:1608.02543`); DOI: https://doi.org/10.4134/CKMS.2016.31.2.311; Communications of the Korean Mathematical Society, 31 (2016), No. 2, pp. 311 to 327
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

* **Theorem 1.1 (`main.tex:139-142`, `arXiv:1608.02543v2`)**: Irreparably false as stated, both in its general disjunction `(a) ∨ (b)` (`Papers.arxiv_1608_02543.refutes_theorem_1_1`) and under condition `(i)` (`Papers.arxiv_1608_02543.refutes_theorem_1_1_with_condition_i`), with joint hypothesis non-vacuity verified in `Papers.arxiv_1608_02543.standing_hypotheses_nonvacuous`. Because `Q[f]` permits derivatives with small-function coefficients that cancel the fast growth of `f`, `Q[f]` can be non-constant while satisfying `T(r, Q[f]) = S(r, f)`, breaking the Section 3 contradiction between `S(r, f)` and `S(r, Q[f])` (counterexample `f(z) = 1 + exp (exp z)`, `P[f] = f`, `Q[f] = (1 - exp z)⁻¹`; see [Formalization Notes](#formalization-notes)).
* **Remark 1.1 (`main.tex:143`, `arXiv:1608.02543v2`)**: Irreparably false as stated (`m = ∞` together with condition `(i)` does not imply conclusion `(a)`), disproved in `Papers.arxiv_1608_02543.refutes_remark_1_1` (see [Formalization Notes](#formalization-notes)).
* **Literal Lemma 2.9 (`main.tex:198`, `arXiv:1608.02543v2`)**: False as literally stated because `+ \ol d(P) N(r, 0; f)` (from its proof at `main.tex:204`), `Q[f] ≢ 0`, and `0 < \underline d(Q)` were omitted; disproved at `k = 0` (`Papers.arxiv_1608_02543.refutes_lemma_2_8`) and `k = 1` (`Papers.arxiv_1608_02543.refutes_lemma_2_8_order_one`), and repaired in `Papers.arxiv_1608_02543.lemma2_8_repaired_ge_one` and `Papers.arxiv_1608_02543.lemma2_8_repaired`.
* **Literal Example 1.6 (`main.tex:148`, `arXiv:1608.02543v2`)**: False as stated (`P[f](z₀) = 1` while `Q[f](z₀) = 13` at `z₀ = log (-1 / 2)`), disproved in `Papers.arxiv_1608_02543.ex1_6_disproof`.
* **Literal Example 1.10 (`main.tex:155`, `arXiv:1608.02543v2`)**: Literal `Q[f] = f^2 - 2 i f f' - f^2` cancels `f^2` to `-i sin (2 z)` and fails `1`-sharing at `z₀ = 0`, disproved in `Papers.arxiv_1608_02543.ex1_10_disproof`; replacing the first `f^2` by `(f')^2` restores all stated claims in `Papers.arxiv_1608_02543.ex1_10_repaired`.

Downstream results not formalized (depend on refuted Theorem 1.1): Theorem 1.1 condition `(ii)` (`main.tex:142`). For the minor sign correction in Example 1.11 (`main.tex:156`: `(Q[f] - 1) / (P[f] - 1) = -exp (-3 i z)` rather than `+exp (-3 i z)`), see `Papers.arxiv_1608_02543.ex1_11` and [Formalization Notes](#formalization-notes).

## Scope

- All declarations across every module depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `megatheorem` axioms.
- Section 1 background theorems cited from the literature (`Theorem A`–`C`, `Theorem D`–`I`), the motivating statement of Br\"{u}ck's conjecture (`main.tex:76`), and the motivating / concluding open questions (`main.tex:93, 136, 258`) are non-target external citations or open problems.

## Module Map

- [Papers/arxiv-1608.02543.lean](Papers/arxiv_1608_02543/): Umbrella module exporting all 15 submodules below.
- [CountingDefs.lean](Papers/arxiv_1608_02543/CountingDefs.lean): `NonConstantMeromorphic`, finite-measure `IsSmallErrorMeas` (`S(r, f)`), `IsSmallFunction`, `HasInfiniteLinearMeasure`, truncated/IM/CM value sharing, and restricted counting functions (`countingGe`, `countingLe`, `countingLt`, `truncatedOrderCounting`, `countingLargeDiff`, `countingDiffMult`, `reducedCountingCriticalZero`, etc.).
- [DiffPolyDefs.lean](Papers/arxiv_1608_02543/DiffPolyDefs.lean): Differential polynomials over `MvPolynomial (Fin (k + 1)) (ℂ → ℂ)`, `upperDeg`, `lowerDeg`, `diffWeight`, `muWeight`, `IsHomogeneousDiffPoly`, `ContainsDeriv`, `EachMonomialHasF`, `IsSmallCoeffDiffPoly`, `evalDiffPoly`.
- [NonConstantDichotomy.lean](Papers/arxiv_1608_02543/NonConstantDichotomy.lean): Rational-vs-transcendental dichotomy and small-error closure lemmas.
- [LogDerivTools.lean](Papers/arxiv_1608_02543/LogDerivTools.lean): Finite-measure logarithmic derivative lemma and Lemmas 2.1, 2.2, and 2.3 (Valiron--Mokhon'ko).
- [AuxHAndLemma2_1a.lean](Papers/arxiv_1608_02543/AuxHAndLemma2_1a.lean): Auxiliary meromorphic function `auxiliaryH` (`(2.1)`) and Lemma 2.1a (`lemma2_1a_ge_one`, `lemma2_1a`, `lemma2_1a_nat`).
- [DiffPolyLemmas.lean](Papers/arxiv_1608_02543/DiffPolyLemmas.lean): Lemmas 2.4–2.7, `lowerDeg_proximity_inv_le`, and repaired Lemma 2.9 (`lemma2_8_repaired`).
- [ExampleHelpers.lean](Papers/arxiv_1608_02543/ExampleHelpers.lean) & [SpecialFuncHelpers.lean](Papers/arxiv_1608_02543/SpecialFuncHelpers.lean): Meromorphic, analytic order, sharing, and characteristic/counting helpers for `sin`, `cos`, `exp`, and `(exp z + 1)⁻¹`.
- [TheoremRefutations.lean](Papers/arxiv_1608_02543/TheoremRefutations.lean): `standing_hypotheses_nonvacuous`, `refutes_theorem_1_1`, `refutes_theorem_1_1_with_condition_i`, and `refutes_remark_1_1`.
- [LemmaRefutations.lean](Papers/arxiv_1608_02543/LemmaRefutations.lean): `refutes_lemma_2_8` and `refutes_lemma_2_8_order_one`.
- [ExamplesIntro.lean](Papers/arxiv_1608_02543/ExamplesIntro.lean): Examples 1.1–1.3.
- [ExamplesDiffPolyA.lean](Papers/arxiv_1608_02543/ExamplesDiffPolyA.lean): Examples 1.4–1.5 and disproof of literal Example 1.6 (`ex1_6_disproof`).
- [ExamplesDiffPolyB.lean](Papers/arxiv_1608_02543/ExamplesDiffPolyB.lean): Examples 1.7–1.8.
- [ExamplesTrigA.lean](Papers/arxiv_1608_02543/ExamplesTrigA.lean): Examples 1.9, 1.10 (disproof & repair), 1.11 (sign fix), and 1.12.
- [ExamplesTrigB.lean](Papers/arxiv_1608_02543/ExamplesTrigB.lean): Examples 1.13–1.15.
- [Formalization Notes](#formalization-notes): Detailed source discrepancies and counterexamples.

## Formalization Notes

Target source: Abhijit Banerjee and Bikash Chakraborty, *On the Generalizations Of Br\"{u}ck Conjecture*, `arXiv:1608.02543` (`arXiv:1608.02543v2`, DOI `10.4134/CKMS.2016.31.2.311`, *Comm. Korean Math. Soc.* 31 (2016), No. 2, pp. 311–327), `main.tex`.

Every disproof and repair below is verified in `namespace Papers.arxiv_1608_02543` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1.1 and Remark 1.1

- **Location**: `main.tex:139-143`, `arXiv:1608.02543v2`.
- **Issue**: Both the general disjunction `(a) ∨ (b)` of Theorem 1.1 (`main.tex:139-140`), its specialization under condition `(i)` (`main.tex:141`), and Remark 1.1 (`m = ∞` with condition `(i)`, `main.tex:143`) are false under all stated hypotheses.
- **Mathematical diagnosis**: The theorem allows arbitrary small-function coefficients `c_i` in `Q[f]`, so derivatives of `f` can cancel the dominant growth of `f` and make `Q[f]` non-constant while still satisfying `T(r, Q[f]) = S(r, f)`. In Section 3 (`main.tex:210-216`), Case 1 obtains `T(r, Q[f]) ≤ ... + S(r, f)` and asserts a contradiction with `(1.9)`, even though `(1.9)` constrains the error term to `S(r, Q[f]) = o(T(r, Q[f]))` rather than `o(T(r, f))`.
- **Explicit counterexample**: Let `f(z) = 1 + exp (exp z)`, `a(z) = 1`, `P[f] = f`, `Q[f] = (-exp (-z) / (1 - exp z)) f' + (1 / (1 - exp z)) f = (1 - exp z)⁻¹`, `m = ∞`, `λ = 1 / 2`, `I = [4, ∞)`, `S ≡ 0`. All standing and local hypotheses hold (with `P` satisfying `(i)`, `1 ≤ \underline d(P)`, `1 ≤ \underline d(Q)`, `Q` containing `f'`, and `P[f]`, `Q[f]`, `P[f]/a`, `Q[f]/a` all non-constant meromorphic), every counting term on the left of `(1.9)` vanishes while `(1 / 2) T(r, Q[f]) ≥ (1 / 2) log r > 0` for `r ≥ 4`, yet neither `(Q[f] - 1) / (P[f] - 1) ≡ c` nor `P[f] Q[f] - Q[f](1 + d) ≡ -d` holds for any nonzero constant `c` or `d`.
- **Formalized theorems**:
  - `Papers.arxiv_1608_02543.standing_hypotheses_nonvacuous` (joint non-vacuity of all hypotheses + condition `(i)`)
  - `Papers.arxiv_1608_02543.refutes_theorem_1_1`
  - `Papers.arxiv_1608_02543.refutes_theorem_1_1_with_condition_i`
  - `Papers.arxiv_1608_02543.refutes_remark_1_1`
- **Downstream results not formalized (depend on refuted Theorem 1.1)**: Theorem 1.1 condition `(ii)` (`main.tex:142`), which strictly presupposes the disproved Theorem 1.1.

### 2. Lemma 2.9

- **Location**: `main.tex:198-204`, `arXiv:1608.02543v2` (labeled `l2.8` in `main.tex`; distinct from compiled Lemma 2.8).
- **Issue**: The statement of Lemma 2.9 (`main.tex:198`) omits the term `+ \ol d(P) N(r, 0; f)` that appears in its own proof (`main.tex:204`), and omits the non-degeneracy hypotheses `Q[f] ≢ 0` and `0 < \underline d(Q)` needed in `main.tex:201-203`.
- **Counterexamples & formal disproofs**:
  - At `k = 0`: `f(z) = sin z`, `P = Q = f` gives `N(r, 0; P[f]) = N(r, 0; sin) ≥ r / π - 2`, while all stated right-hand terms vanish except `S(r, sin)` (`Papers.arxiv_1608_02543.refutes_lemma_2_8`).
  - At genuine derivative order `k = 1` with `ContainsDeriv P`, `ContainsDeriv Q`, and non-constant `P[f]`, `Q[f]`: `f(z) = sin^2 z`, `P = Q = f'` gives `N(r, 0; P[f]) ≥ 2 r / π - O(1)` while `N(r, 0; f | ≤ 1) = 0` (`Papers.arxiv_1608_02543.refutes_lemma_2_8_order_one`).
- **Repaired formalization**: Including `+ (upperDeg P : ℝ) * ValueDistribution.logCounting f 0 r` together with `¬ (evalDiffPoly Q f =ᶠ[codiscrete ℂ] 0)` and `0 < lowerDeg Q` yields the sound bound proved in `Papers.arxiv_1608_02543.lemma2_8_repaired_ge_one` and `Papers.arxiv_1608_02543.lemma2_8_repaired`.

### 3. Literal Example 1.6

- **Location**: `main.tex:148`, `arXiv:1608.02543v2`.
- **Issue**: For `f(z) = e^z / (e^z + 1)`, `P[f] = f - f'`, and `Q[f] = f^2 - 3 f (f')^3 + f^3 (f')^2 - f f' f''' + f f' f''`, the text asserts `P[f]` and `Q[f]` share `1` CM and `(Q[f] - 1) / (P[f] - 1) = 1`.
- **Counterexample**: At `z₀ = log (-1 / 2)` (where `f(z₀) = -1`, `f'(z₀) = -2`, `f''(z₀) = -6`, `f'''(z₀) = -26`), one obtains `P[f](z₀) = 1` (simple `1`-point) whereas `Q[f](z₀) = 13 ≠ 1`. Thus `P[f]` and `Q[f]` share `1` neither CM nor IM, and `(Q[f] - 1) ≠ c (P[f] - 1)` for any `c ∈ ℂ`.
- **Formalized theorem**: `Papers.arxiv_1608_02543.ex1_6_disproof`.

### 4. Literal Example 1.10

- **Location**: `main.tex:155`, `arXiv:1608.02543v2`.
- **Issue**: The literal formula `Q[f] = f^2 - 2 i f f' - f^2` cancels `f^2` identically to `-i sin (2 z)` rather than `e^{-2iz}`, and at `z₀ = 0` gives `P[f](0) = 1` while `Q[f](0) = 0`, failing both IM and CM `1`-sharing.
- **Disproof & repair**:
  - Disproof of literal expression: `Papers.arxiv_1608_02543.ex1_10_disproof`.
  - Repair replacing the first `f^2` by `(f')^2` (`Q_rep[f] = (f')^2 - 2 i f f' - f^2 = e^{-2iz}`): `Papers.arxiv_1608_02543.ex1_10_repaired`.

### 5. Example 1.11 Sign Error

- **Location**: `main.tex:156`, `arXiv:1608.02543v2`.
- **Issue**: With `f(z) = cos z`, `P[f] = e^{3iz}`, and `Q[f] = e^{-3iz}`, the quotient `(Q[f] - 1) / (P[f] - 1)` equals `(e^{-3iz} - 1) / (e^{3iz} - 1) = -e^{-3iz}`, not `+e^{-3iz}` as printed.
- **Formalized theorem**: `Papers.arxiv_1608_02543.ex1_11` proves the corrected identity `=ᶠ -exp (-3 i z)` as well as the negation of `=ᶠ exp (-3 i z)`.
