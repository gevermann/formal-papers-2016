# Set Reconstruction on the Hypercube

Formalization in Lean 4 of Luke Pebody's paper *Set Reconstruction on the Hypercube* (`arXiv:1607.05675v2`, *Discrete Analysis* 2017:17, 10 pp.).

## Formalization Notes

All notes below are anchored to the compiled LaTeX source `pebody2017.tex` (`arXiv:1607.05675v2`, 2017-10-27).

### 1. Fourier transform of standard-form multisets (Theorem 10, `pebody2017.tex:518-552`)

- **Source location**: `pebody2017.tex`, Theorem 10 (lines 518–527) and proof (lines 529–552).
- **Note**:
  1. **Sign at standard basis vectors `e_i` (for `k ≥ 3`)**: Theorem 10 (line 523) states that the Fourier transform of `f_{(a, b), (a_1, ..., a_{k-1})}` on `ℤ₂^{k-1}` evaluates at `x = e_i` to `2^{k-2} a_i`. Under the paper's pairing `<x, y> = x_1 y_1 + ⋯ + x_n y_n` (`pebody2017.tex:385`) and Fourier transform `f̂(x) = ∑_{y ∈ ℤ₂ⁿ} f(y) (-1)^{<x, y>}` (`pebody2017.tex:387`), the proof computes the Fourier transform of `x ↦ x_i` as `z ↦ ∑_{y ∈ ℤ₂^{k-1}} y_i (-1)^{<z, y>}` (line 545) and writes on line 549: *"For `z = 0` or `e_i`, the Fourier Transform is clearly `2^{k-2}`."* However, for `z = e_i`, every nonzero summand has `y_i = 1`, which yields `(-1)^{<e_i, y>} = (-1)^{y_i} = -1`, so `∑_{y ∈ ℤ₂^{k-1}} y_i (-1)^{<e_i, y>} = -2^{k-2}`. Consequently, for every `k ≥ 3` (i.e., `k - 1 ≥ 2`), the actual Fourier coefficient at `x = e_i` is `-2^{k-2} a_i`.
  2. **Overlap of `x = e_1` and `x = h` when `k = 2`**: In dimension `k - 1 = 1` (`k = 2`), the all-ones vector `h = e_1` coincides with the sole standard basis vector `e_1`, so the four-case split in Theorem 10 is not disjoint and the actual Fourier coefficient at `(1) ∈ ℤ₂¹` combines both contributions to yield `(a - b) - a_1` (see `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_fin_one`).
- **Lean counterexamples** (`Papers/arxiv_1607_05675/Structure.lean`):
  - `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_single_ne_pos_two_pow_mul`: for every `k ≥ 3`, `a, b : ℕ`, positive weights `w : Fin (k - 1) → ℕ`, and `i : Fin (k - 1)`, `multisetFourier (standardMultiset a b w) (Pi.single i 1) ≠ 2^(k - 2) * w i`.
  - `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_sign_counterexample`: for `k = 3`, `a = 0`, `b = 1`, `w = (1, 1)`, `multisetFourier (standardMultiset 0 1 (fun _ ↦ 1)) (Pi.single 0 1) = -2 ≠ 2`.
  - `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_fin_one_counterexample`: for `k = 2`, `a = 0`, `b = 1`, `w = (1)`, `Pi.single 0 1 = allOnes 1` and `multisetFourier (standardMultiset 0 1 (fun _ ↦ 1)) (allOnes 1) = -2`, differing from `+1`, `-1`, and `-1`.
- **Repaired formalization**:
  - `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_eq_sum` gives the exact additive formula uniformly for all `m = k - 1 ≥ 1`.
  - `Papers.arxiv_1607_05675.multisetFourier_standardMultiset` gives the repaired four-case formula for `k ≥ 3` with `-2^{k-2} w_i` at `x = e_i`.

### 2. Sign choice of translation vectors and subscript typo in Theorem 13 (`pebody2017.tex:616-678`)

- **Source location**: `pebody2017.tex`, Theorem 13 statement (lines 616–627, specifically line 625) and proof (lines 665–677).
- **Note**:
  1. **Typographical subscript**: In the second equation of Theorem 13 (`pebody2017.tex:625`), `x_2 + f_2 = f_{(b, a), (a_1, ..., b_{k-1})}` contains the unbound typographical subscript `b_{k-1}` in place of `a_{k-1}`.
  2. **Proof-step sign choice and positivity of `a_i`**: Following the positive sign stated in Theorem 10, lines 665–668 choose `x_1 = ∑_{\hat f_1(e_i) < 0} e_i` and `x_2 = ∑_{\hat f_2(e_i) < 0}` (also omitting the summand `e_i` in `x_2`) to make `\widehat{f_1 + x_1}(e_i)` and `\widehat{f_2 + x_2}(e_i)` positive, and line 676 writes `a_i = f_1 + x_1(e_i) - f_2 + x_2(0)` without explicitly verifying positivity `a_i > 0`.
- **Repaired formalization** (`Papers.arxiv_1607_05675.exists_translateMultiset_eq_standardMultiset` in `Structure.lean`):
  - The translates are chosen as `x_1 = ∑_{\hat f_1(e_i) > 0} e_i` and `x_2 = ∑_{\hat f_2(e_i) > 0} e_i` so that `\widehat{x_r + f_r}(e_i) < 0` for all `i`, matching the negative sign `-2^{k-2} w_i`.
  - From the Fourier inversion identity `2^{k-1} (x_1 + f_1)(e_i) = 2^{k-1} (x_2 + f_2)(0) - 2 \widehat{x_1 + f_1}(e_i)` and `\widehat{x_1 + f_1}(e_i) < 0`, it follows immediately that `b = (x_2 + f_2)(0) < (x_1 + f_1)(e_i)`, proving `w_i = (x_1 + f_1)(e_i) - b > 0`. Theorem 13 itself holds as stated (with `a_{k-1}` in place of the typo `b_{k-1}`).

## Source & Attribution

- **Title**: *Set Reconstruction on the Hypercube*
- **Author / Creator**: Luke Pebody
- **Copyright**: Copyright © 2016–2017 Luke Pebody (original paper distributed under CC BY 4.0)
- **Source**: [arXiv:1607.05675](https://arxiv.org/abs/1607.05675) (`arXiv:1607.05675v2`, updated `2017-10-27`; published in *Discrete Analysis*, 2017:17, 10 pp., DOI: `10.19086/da.2108`), anchored to `pebody2017.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1607_05675/*.lean`) and the accompanying `README.md` are an AI-generated adaptation that translates and formalizes the mathematical definitions, statements, and proofs of `arXiv:1607.05675v2` (`pebody2017.tex`) into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all 16 compiled theorems, lemmas, and corollaries (together with all Section 1–4 definitions) of `arXiv:1607.05675v2` (`pebody2017.tex`). Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a self-contained proof of Theorem 8 (the zero-sum Fourier product characterization of multiset `k`-decks, which the paper cites from Pebody 2004).

Two localized discrepancies were noted and repaired in Theorem 10 (the sign of the Fourier coefficient at standard basis vectors `e_i` for `k ≥ 3`, together with the `k = 2` overlap `e_1 = h`) and Theorem 13 (the typographical subscript `b_{k-1}` and the companion sign choice in the proof); see `## Formalization Notes` for details and formal Lean counterexamples.

## Mathematical Summary & Module Map

| Module | Source Section / Results | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_1607_05675.Arithmetic` | Section 1 (Theorem 1) | `hypercubeReconReal`, `hypercubeReconFloor`, `hypercubeReconNat`; equivalence of `k ≤ ⌊n + 1 - log₂(n + 1 - log₂(n))⌋` and `k ≤ 2^(n + 1 - k)` for positive integers `n, k`. |
| `Papers.arxiv_1607_05675.Defs` | Section 1 | Binary hypercube `Hypercube n := Fin n → ZMod 2`; set and multiset `k`-decks (`setDeck`, `multisetDeck`), `k`-indistinguishability, distinguishing number, reconstruction numbers (`subsetReconNumber`, `reconNumber`, `addGroupReconNumber`, `hypercubeReconNumber`), and indicator-multiset bridge. |
| `Papers.arxiv_1607_05675.LowerBound` | Section 2 (Theorem 2, Corollary 3, Lemma 4, Corollary 5) | Double-counting coset partition construction, subgroup-coset empty-intersection criterion, explicit hyperplane family in `ℤ₂^{k-1}`, and lower bound `k ≤ hypercubeReconNumber n` whenever `1 ≤ n, k` and `k ≤ 2^(n + 1 - k)`. |
| `Papers.arxiv_1607_05675.Fourier` | Section 3 (Lemma 6, Lemma 7, Theorem 8, Theorem 9) | Sign character `(-1)^{<x, y>}`, integer Fourier transform and double inversion, multiset pushforwards, `ZMod 2`-linear dual maps `θ*`, zero-sum Fourier product characterization of `k`-decks, and linear dimension reduction to `Hypercube (k - 1)`. |
| `Papers.arxiv_1607_05675.Structure` | Section 4 (Theorem 10, Corollary 11, Theorem 12, Theorem 13, Theorem 14) | Standard-form multisets `standardMultiset a b w`, repaired Fourier transform formula and counterexamples, distinguishing number `k` of twin standard-form multisets, reduction to `IsInStandardPosition`, classification of maximally indistinguishable pairs on `ℤ₂^{k-1}`, and multiplicity `≥ k` lower bound. |
| `Papers.arxiv_1607_05675.Main` | Section 4 (Corollary 15, Corollary 16) | Surjective dimension reduction `exists_surjective_linearMap_multisetDistinguishingNumber_eq`, upper bound `k ≤ 2^(n + 1 - k)` from `k ≤ hypercubeReconNumber n`, exact formula `hypercubeReconNumber n = hypercubeReconNat n` for `1 ≤ n`, and concrete evaluations for `n = 3, 4, 6`. |

## Main Theorems

- **Arithmetic equivalence** (Theorem 1; `Papers.arxiv_1607_05675.le_floor_sub_logb_iff_le_two_zpow` in `Arithmetic.lean`): for positive integers `n, k`, `(k : ℤ) ≤ ⌊n + 1 - log₂(n + 1 - log₂(n))⌋` holds if and only if `(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`.
- **Lower bound** (Corollary 5; `Papers.arxiv_1607_05675.le_hypercubeReconNumber_of_le_two_pow` in `LowerBound.lean`): for positive integers `n, k`, if `k ≤ 2^(n + 1 - k)` then `k ≤ hypercubeReconNumber n`.
- **Upper bound** (Corollary 15; `Papers.arxiv_1607_05675.le_two_pow_of_le_hypercubeReconNumber` in `Main.lean`): for positive integers `n, k`, if `k ≤ hypercubeReconNumber n` then `k ≤ 2^(n + 1 - k)`.
- **Main theorem** (Corollary 16; `Papers.arxiv_1607_05675.hypercubeReconNumber_eq_hypercubeReconNat` and `Papers.arxiv_1607_05675.hypercubeReconNumber_eq_floor_sub_logb` in `Main.lean`): for every positive integer `n`,
  `r(ℤ₂ⁿ) = ⌊n + 1 - log₂(n + 1 - log₂(n))⌋`.

## Verification

Build the formalization with:

```bash
lake build Papers_arxiv_1607_05675
```
