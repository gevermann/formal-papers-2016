# Formalization of `arXiv:1606.02868v3`: *Anti-Powers in Infinite Words*

Standalone Lean 4 formalization of Gabriele Fici, Antonio Restivo, Manuel Silva and Luca Q.
Zamboni, *Anti-Powers in Infinite Words* (`arXiv:1606.02868v3`, J. Combin. Theory Ser. A 157
(2018)). A `k`-anti-power is a concatenation of `k` pairwise distinct blocks of the same length.
The formalization covers:

- **Unavoidability (§3).** Lemma 3.1 (borders and powers), Theorem 3.2 (if the lower density of
  `AP(x, k)` is below `(1 + (k choose 2))⁻¹`, then some word `u` with
  `|u| ≤ (k - 1)(k choose 2)` occurs in `x` with arbitrary exponent), the main Theorem 1.1
  (every infinite word contains powers of every order or anti-powers of every order), and
  Theorem 3.4 (an `ω`-power-free word has anti-powers of every order starting at every
  position).
- **The Thue–Morse word.** A self-contained proof that the Thue–Morse word is `ω`-power-free.
  Combined with Theorem 3.4, this answers the question from the introduction: anti-powers of
  every order start at every position of the Thue–Morse word.
- **Avoidability (§4).** Proposition 4.5: there are aperiodic words avoiding `4`-anti-powers.
- **Finite version (§5).** Theorem 5.1: `N(l, k)` exists, and `k^2 - 1 ≤ N(k, k) ≤ k^3 (k choose 2)`
  for `k > 2`. The paper does not prove the lower bound; we prove it.

## Source & Attribution

- **Title**: *Anti-Powers in Infinite Words*
- **Author(s)**: Gabriele Fici, Antonio Restivo, Manuel Silva, Luca Q. Zamboni
- **Copyright**: Copyright © 2016 Gabriele Fici, Antonio Restivo, Manuel Silva, Luca Q.
  Zamboni (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1606.02868> (`arXiv:1606.02868v3`); DOI:
  <https://doi.org/10.1016/j.jcta.2018.02.009>; Journal of Combinatorial Theory, Series A
  Volume 157, July 2018, Pages 109-119
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include a
  restriction to finite alphabets in two statements, which is documented below under
  Formalization Notes. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

The following are **out of scope**:

- Corollary 3.3 and Corollary 3.5, which rely on the cited Theorem 2.1 (every uniformly recurrent
  word is purely periodic or `ω`-power-free, de Luca–Varricchio);
- Lemma 4.2, Proposition 4.3 (whose cases `n = 2, …, 5` are checked by computer) and
  Corollary 4.4 on words avoiding `3`-anti-powers;
- Proposition 4.6 (aperiodic recurrent words avoiding `6`-anti-powers);
- the computed values of `N(l, k)` for small `l, k` and Table 1 (Thue–Morse values).

Conventions:

- An infinite word is a map `x : ℕ → α`, indexed from `0`; the paper's letter `x_n` is
  `x (n - 1)`. `blk x a m j` is the `j`-th block of length `m` of the suffix starting at `a`.
- `IsAntiPowerAt x a m k` says that the `k` blocks of length `m ≥ 1` starting at position `a` are
  pairwise distinct. `IsPowerAt x a p k` says that `x[a, a + kp)` has period `p ≥ 1`, that is,
  it is `u^k` for `u = x[a, a + p)`. A finite word `u` is a factor of `x` (`IsFactor`) if it
  occurs at some position.
- The lower density `d(X)` is the `liminf` in `ℝ` of `|X ∩ {1, …, n}| / n`. The sequence lies in
  `[0, 1]`, so Mathlib's `liminf` is the genuine one.
- Theorem 5.1 speaks of finite words of length `N`. We state it for the prefix of length `N` of an
  infinite word: every power or anti-power found lies inside `x[0, N)`. Every finite word of
  length `N ≥ 1` is such a prefix.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Definitions of §2–3 (blocks, powers, anti-powers, factors, `P(x, k)`, `AP(x, k)`, lower density) | `Papers.arxiv_1606_02868.blk`, `Papers.arxiv_1606_02868.IsPowerAt`, `Papers.arxiv_1606_02868.IsAntiPowerAt`, `Papers.arxiv_1606_02868.IsFactor`, `Papers.arxiv_1606_02868.P`, `Papers.arxiv_1606_02868.AP`, `Papers.arxiv_1606_02868.lowerDensity` |
| `ω`-power-free, avoiding anti-powers, ultimately periodic | `Papers.arxiv_1606_02868.OmegaPowerFree`, `Papers.arxiv_1606_02868.AvoidsAntiPowers`, `Papers.arxiv_1606_02868.IsUltPeriodic` |
| `P(x, k) ∩ AP(x, k) = ∅` for `k ≥ 2` | `Papers.arxiv_1606_02868.P_inter_AP` |
| Example: `aabaaabbbaba` is a `4`-anti-power | `Papers.arxiv_1606_02868.antiPower_example` |
| `d(X) < 1/t` gives gaps of length `t` | `Papers.arxiv_1606_02868.exists_gap_of_lowerDensity_lt` |
| Lemma 3.1 (`lem:antonio`) | `Papers.arxiv_1606_02868.lemma_3_1` |
| Theorem 3.2 (`prop:luca`), for each exponent `l` (any alphabet) | `Papers.arxiv_1606_02868.theorem_3_2_pow` |
| Theorem 3.2 (`prop:luca`), finite alphabet | `Papers.arxiv_1606_02868.theorem_3_2` |
| Theorem 1.1 (`thm:main`) | `Papers.arxiv_1606_02868.theorem_1_1` |
| Theorem 3.4 (`thm:main2`), finite alphabet | `Papers.arxiv_1606_02868.theorem_3_4` |
| The Thue–Morse word is `ω`-power-free | `Papers.arxiv_1606_02868.thueMorse_omegaPowerFree` |
| Anti-powers of every order start at every position of the Thue–Morse word | `Papers.arxiv_1606_02868.thueMorse_antiPower` |
| Proposition 4.5 | `Papers.arxiv_1606_02868.prop_4_5`, `Papers.arxiv_1606_02868.sparseWord_avoids`, `Papers.arxiv_1606_02868.sparseWord_not_isUltPeriodic` |
| Theorem 5.1 (`thm:mainF`), existence of `N(l, k)` | `Papers.arxiv_1606_02868.theorem_5_1` |
| Theorem 5.1, `N(k, k) ≤ k^3 (k choose 2)` | `Papers.arxiv_1606_02868.theorem_5_1_upper` |
| Theorem 5.1, `N(k, k) ≥ k^2 - 1` for `k > 2` | `Papers.arxiv_1606_02868.theorem_5_1_lower`, `Papers.arxiv_1606_02868.lbWord_no_power`, `Papers.arxiv_1606_02868.lbWord_no_antiPower` |

Non-vacuity witnesses for the theorems with custom predicates are in
`Papers/arxiv_1606_02868/NonVacuity.lean`.

## Formalization Notes

1. **Theorem 3.2 and Theorem 3.4 are proved for finite alphabets.** The paper allows an
   arbitrary, possibly infinite, alphabet. The proof of Theorem 3.2 first shows that for every
   `l` there is a word `u_l` with `1 ≤ |u_l| ≤ M` such that `u_l^l` is a factor of `x`. It then
   says that, "by the pigeonhole principle", a single `u` works for all `l`. This step needs
   finitely many candidate words of length `≤ M`, which holds only for a finite alphabet. We
   prove:
   - the per-exponent statement for arbitrary alphabets (`theorem_3_2_pow`);
   - the uniform statement for finite alphabets (`theorem_3_2`).

   The per-exponent statement is enough for Theorem 1.1, which therefore holds for arbitrary
   alphabets, as the paper claims (`theorem_1_1`). Theorem 3.4 uses the uniform statement, so we
   prove it for finite alphabets (`theorem_3_4`). We do not know whether the uniform statement
   holds for infinite alphabets.

2. **Lower bound of Theorem 5.1.** The paper states, without proof, that
   `(0^{k-1} 1)^{k-2} 0^{k-2} 1 0^{k-1}` (length `k^2 - 2`) contains neither a `k`-power nor a
   `k`-anti-power. Our proof (`lbWord_no_power`, `lbWord_no_antiPower`) runs as follows:
   - **No `k`-power.** Two `1`s are always at distance `≥ k - 1`, and only the last two are at
     distance exactly `k - 1`. A `k`-power `u^k` has `|u| < k`. If `u` contains a `1`, then
     `u^k` contains three `1`s at consecutive distances `|u|`, which is impossible. Otherwise
     `u^k` contains `k` consecutive `0`s, but every window of `k` letters contains a `1`.
   - **No `k`-anti-power.** A block of length `m < k` contains at most one `1`, so blocks are
     determined by the position of their `1`. Pigeonhole forces `m = k - 1`. The last two `1`s
     are then at the same offset of two consecutive blocks, which are therefore equal.

3. **Small generalizations.** Lemma 3.1 does not need `v ≠ w`. Theorem 5.1 holds for all `l, k`,
   and Theorem 3.4 holds for all `k`; the cases `l ≤ 1` or `k ≤ 1` are trivial.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
