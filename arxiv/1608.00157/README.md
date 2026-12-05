# $\tau$-Norm-Perfect and $\tau$-Perfect Eisenstein Integers for $\tau = \omega + 2$ and $2$

Lean 4 formalization of Carlos Rojas Mena, *"$\tau$-Norm-Perfect and $\tau$-Perfect Eisenstein Integers for $\tau=\omega+2$ and $2$"* (`arXiv:1608.00157v1`, `Perfect.ltx`, submitted 2016-07-30).

All compiled definitions, lemmas, propositions, theorems, and corollaries in `Perfect.ltx` are formalized inside `namespace Papers.arxiv_1608_00157` on canonical `EisensteinInt` and `PaperLib` carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or conjecture axioms. Two minor source statement discrepancies (Remark 2.15 and the $\tau = \omega + 3$ misprint in the Section 2 inline examples) are accompanied by formal counterexamples and sharp repairs documented under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *$\tau$-Norm-Perfect and $\tau$-Perfect Eisenstein Integers for $\tau=\omega+2$ and $2$*
- **Author(s)**: Carlos Rojas Mena
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1608.00157 (`arXiv:1608.00157v1`); arXiv math.NT
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Scope (`Perfect.ltx`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_1608_00157/Sextants.lean` | Sections 1–2 (Theorem 1.1; Definitions 2.1–2.11; Remarks 2.3, 2.8, 2.12; Propositions 2.4, 2.5, 2.9, 2.10; Corollary 2.6) | `euclid_euler_even_perfect`, `rational_prime_three`, `rational_prime_mod_three_eq_one_splits`, `rational_prime_mod_three_eq_two_inert`, `toComplex_omega_eq_exp`, `InSextant`, `InFirstSextant`, `inSextant_witness`, `exists_inSextant`, `existsUnique_inSextant_associated`, `firstSextantAssoc` |
| `Papers/arxiv_1608_00157/Primary.lean` | Section 2 (Definition 2.13 and inline example) | `primarySubmonoid`, `IsPrimary`, `primaryAssoc`, `primaryAssoc_finset_prod`, `primaryFactors`, `primaryDivisors`, `primaryAssoc_example` |
| `Papers/arxiv_1608_00157/Sigma.lean` | Section 2 (Definitions 2.14, 2.17, 2.19; Remarks 2.15, 2.18, 2.20; Proposition 2.16; Section 2 inline examples) | `sigma`, `sigma_mul_of_coprime`, `sigma_prime_pow`, `tauMersenne`, `tauMersenneNorm`, `tauMersenne_mul_primaryAssoc_sub_one`, `IsTauPerfect`, `IsTauNormPerfect`, `remark_230_counterexample_three`, `sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two`, `sigma_nat_eq_sum_divisors_iff`, `example_264_omega_plus_three_counterexample` |
| `Papers/arxiv_1608_00157/Inequalities.lean` | Section 3 (Lemma 3.2; Corollaries 3.3–3.4) | `lemma_main_inequality`, `three_halves_le_toComplex_re_of_prime`, `two_le_toComplex_re_of_prime_ne`, `eisensteinNorm_sigma_prime_pow_gt`, `eisensteinNorm_sigma_prime_pow_ge_of_im_le`, `corollary_to_main_inequality`, `eisensteinNorm_div_ge_one` |
| `Papers/arxiv_1608_00157/MersenneTable.lean` | Section 2 inline examples; Section 3 (Table 1; Lemma 3.1) | `tauOmega`, `tauMersenne_tauOmega_toComplex_mod_twelve`, `tauMersenneNorm_tauOmega_mod_twelve`, `euclid_analogue_tauNormPerfect`, `prime_tauMersenne_tauOmega_eleven`, `isTauNormPerfect_tauOmega_eleven`, `prime_tauMersenne_tauOmega_193`, `isTauPerfect_tauOmega_193`, `isTauNormPerfect_tauOmega_193` |
| `Papers/arxiv_1608_00157/OmegaPlusTwo.lean` | Section 3 (Lemmas 3.5, 3.7–3.10; Corollaries 3.6, 3.12–3.13; Theorem 3.11) | `first_elimination_lemma`, `corollary_elimination`, `corollary_elimination_counterexample_of_dvd`, `mk_prime_of_tauNormPerfect`, `prime_of_prime_tauMersenne`, `form_of_tauNormPerfect`, `euler_analogue_tauNormPerfect`, `euclid_euler_tauNormPerfect`, `IsImprimitiveTauNormPerfect`, `isImprimitiveTauNormPerfect_iff_dvd_not_associated`, `no_imprimitive_tauNormPerfect`, `euclid_euler_tauPerfect`, `nonvacuity_tauNormPerfect`, `nonvacuity_tauPerfect`, `nonvacuity_no_imprimitive_tauNormPerfect` |
| `Papers/arxiv_1608_00157/TwoNormPerfect.lean` | Section 4 (Lemma 4.1; Theorem 4.2) | `sigma_two_pow_prime_of_twoNormPerfect`, `no_twoNormPerfect_dvd_two`, `no_twoPerfect_dvd_two`, `nonvacuity_dvd_two` |

## Main Results

- **Theorem 3.11 — Euclid–Euler theorem for $(\omega+2)$-norm-perfect Eisenstein integers** (`Papers.arxiv_1608_00157.euclid_euler_tauNormPerfect`): for $\tau = \omega + 2$, $\eta \in \mathbb{Z}[\omega]$ is $\tau$-norm-perfect and divisible by $\tau$ if and only if there exist a $\tau$-Mersenne prime $M_p$ ($M_p$ prime in $\mathbb{Z}[\omega]$) and a unit $\varepsilon$ such that either $p \equiv 1 \pmod{12}$ and $\eta = \varepsilon \tau^{p-1} M_p$, or $p \equiv 11 \pmod{12}$ and $\eta = \varepsilon \tau^{p-1} \overline{M_p}$.
- **Corollary 3.12 — No imprimitive $(\omega+2)$-norm-perfect multiples of $\omega+2$** (`Papers.arxiv_1608_00157.no_imprimitive_tauNormPerfect`): no Eisenstein integer divisible by $\omega + 2$ is an imprimitive $(\omega + 2)$-norm-perfect number.
- **Corollary 3.13 — Euclid–Euler theorem for $(\omega+2)$-perfect Eisenstein integers** (`Papers.arxiv_1608_00157.euclid_euler_tauPerfect`): $\eta$ is $(\omega + 2)$-perfect and divisible by $\omega + 2$ if and only if $\eta = \tau^{p-1} M_p$ with $M_p$ prime and $p \equiv 1 \pmod{12}$.
- **Theorem 4.2 — Nonexistence of $2$-norm-perfect Eisenstein integers divisible by $2$** (`Papers.arxiv_1608_00157.no_twoNormPerfect_dvd_two` and `Papers.arxiv_1608_00157.no_twoPerfect_dvd_two`): no Eisenstein integer divisible by $2$ is $2$-norm-perfect or $2$-perfect.
- **Explicit certified witnesses** (`Papers.arxiv_1608_00157.isTauNormPerfect_tauOmega_eleven`, `Papers.arxiv_1608_00157.isTauPerfect_tauOmega_193`, `Papers.arxiv_1608_00157.isTauNormPerfect_tauOmega_193`): Pocklington certification of $N(M_{11}) = 176419$ and $N(M_{193}) = 1 + 3^{193} - 3^{97}$ proves that $(\omega + 2)^{10} \overline{M_{11}}$ is $(\omega + 2)$-norm-perfect and $(\omega + 2)^{192} M_{193}$ is both $(\omega + 2)$-perfect and $(\omega + 2)$-norm-perfect, establishing unconditional non-vacuity of both main classifications (`nonvacuity_tauNormPerfect`, `nonvacuity_tauPerfect`).

## Upstream Building Blocks

- `PaperLib.NumberTheory.Eisenstein.Basic`: `EisensteinInt` (`QuadraticAlgebra ℤ (-1) (-1)`), `EisensteinInt.eisensteinNorm`, `EisensteinInt.toComplex`, six units, Euclidean domain / UFD instances, and rational prime splitting.
- `PaperLib.NumberTheory.Mersenne.EuclidEuler`: classical Euclid–Euler theorem (`Nat.even_and_perfect_iff_exists_isMersennePrimeExponent`).
- `PaperLib.NumberTheory.ExplicitPrimeBounds.Pocklington`: Pocklington primality certificate verification (`Nat.prime_of_checkPocklingtonCert`).

## Conventions

- `sigma` is totalized to `0` at `η = 0`, and `IsTauPerfect` / `IsTauNormPerfect` include `η ≠ 0` (mirroring `Nat.Perfect` in Mathlib).
- In `corollary_elimination` (Corollary 3.6), the standing convention $\tau \nmid \mu$ from Lemma 3.5 is kept explicit because without it $\eta = \tau^{10}\overline{M_{11}} = \tau^{3-1}(\tau^8 \overline{M_{11}})$ gives a counterexample at $k = 3 \equiv 3 \pmod{12}$ (`Papers.arxiv_1608_00157.corollary_elimination_counterexample_of_dvd`). By contrast, `form_of_tauNormPerfect`, `euler_analogue_tauNormPerfect`, and `sigma_two_pow_prime_of_twoNormPerfect` hold without requiring $\tau \nmid \mu$ (resp. $2 \nmid \mu$) and match Lemma 3.9, Lemma 3.10, and Lemma 4.1 verbatim.

## Formalization Notes

### 1. Remark 2.15 — Rational integers under Spira's $\sigma$ (`arXiv:1608.00157v1`)

- **Source statement**: Remark 2.15 states: *"If $n \in \mathbb{Z}$, then $\sigma(n)$ is the rational integers sum-of-divisors."*
- **Mathematical note**: This holds for positive $n \in \mathbb{N}$ if and only if every rational prime factor of $n$ is inert in $\mathbb{Z}[\omega]$ (i.e., $p \equiv 2 \pmod 3$). It fails whenever $n$ is divisible by $3$ or by a rational prime $p \equiv 1 \pmod 3$, since those primes split into non-rational first-sextant primes in $\mathbb{Z}[\omega]$. At $n = 3 = -\omega^2(1 - \omega)^2$ with primary associate $(1 - \omega)^* = \omega + 2$, Spira's sum of primary divisors gives $\sigma(3) = 1 + (\omega + 2) + (\omega + 2)^2 = 6 + 4\omega$, whereas the rational sum of divisors is $1 + 3 = 4$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1608_00157.remark_230_counterexample_three` (`Papers/arxiv_1608_00157/Sigma.lean`).
  - Sharp characterization: `Papers.arxiv_1608_00157.sigma_nat_eq_sum_divisors_iff` and `Papers.arxiv_1608_00157.sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two` (`Papers/arxiv_1608_00157/Sigma.lean`), proving that for $n > 0$, $\sigma(n) = \sum_{d \mid n} d$ if and only if every prime factor $p \mid n$ satisfies $p \equiv 2 \pmod 3$.

### 2. Section 2 inline examples — Misprinted parameter $\tau = \omega + 3$ (`arXiv:1608.00157v1`)

- **Source statement**: The unnumbered example paragraph at the end of Section 2 writes *"for $\tau = \omega + 3$"* and lists $\tau^{p-1} M_p$ for $p \in \{193, 709, 2029, 9049, 10453, 255361\}$ and $\varepsilon \tau^{p-1} \overline{M_p}$ for $p \in \{11, 239, 659, 1103, 534827\}$.
- **Mathematical note**: $\tau = \omega + 3$ is a typographical slip for $\tau = \omega + 2$ (the parameter studied throughout Section 3). When $\tau = \omega + 3$ (of norm $7$) and $p = 11$, $M_{11} = \sigma((\omega+3)^{10}) = -25718 - 89\omega$ is composite ($\overline{M_{11}} = (9 + 2\omega)(-2675 + 777\omega)$ with $N(9 + 2\omega) = 67$), and $\eta = (\omega + 3)^{10}\overline{M_{11}}$ is not $(\omega + 3)$-norm-perfect since $3 \mid 84 \mid N(\sigma(\eta))$ whereas $N((\omega + 3)\eta) = 7^{11} \cdot 659134543$ is not divisible by $3$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1608_00157.example_264_omega_plus_three_counterexample` (`Papers/arxiv_1608_00157/Sigma.lean`).
  - General parametric results for $\tau = \omega + 2$: `Papers.arxiv_1608_00157.euclid_analogue_tauNormPerfect` and `Papers.arxiv_1608_00157.isTauPerfect_tauOmega_of_prime_mod_one` (`Papers/arxiv_1608_00157/MersenneTable.lean`) establish the claims for every exponent $p \equiv \pm 1 \pmod{12}$ with $M_p$ prime.
  - Certified $\tau = \omega + 2$ witnesses in the Lean kernel: `Papers.arxiv_1608_00157.prime_tauMersenne_tauOmega_eleven`, `Papers.arxiv_1608_00157.isTauNormPerfect_tauOmega_eleven`, `Papers.arxiv_1608_00157.prime_tauMersenne_tauOmega_193`, `Papers.arxiv_1608_00157.isTauPerfect_tauOmega_193`, and `Papers.arxiv_1608_00157.isTauNormPerfect_tauOmega_193` (`Papers/arxiv_1608_00157/MersenneTable.lean`).

### 3. Proof-internal typographical notes (`arXiv:1608.00157v1`)

All theorem, lemma, and corollary statements in Sections 3 and 4 hold verbatim (under the standing convention $\eta \neq 0$, and $\tau \nmid \mu$ in Corollary 3.6, `corollary_elimination`). In the formal proofs, the following minor typographical slips in `Perfect.ltx` are bypassed cleanly:

- **Lemma 3.2 (Section 3)**: intermediate display Eq. (3.7) prints `r^2 - x + 1` in one denominator (intended `r^2 - 2x + 1`) and `r^{-2(k+1)}` (intended `r^{-2(k-1)}`); proved directly via complex norm arithmetic in `Inequalities.lean`.
- **Lemma 3.9 (Section 3)**: final displays Eqs. (3.26)–(3.27) write `= 3^p - 1` instead of `= (3^p + 1) / 3^p > 1`; the cleared-denominator sum is $3^p + 1 > 3^p$, proved directly in `OmegaPlusTwo.lean`.
- **Lemma 3.10 (Analogue of Euler's Lemma, Section 3)**: prints $\eta = \tau^{k-1} \eta$ instead of $\eta = \tau^{k-1} \mu$.
- **Corollary 3.13 (Euclid–Euler Theorem for $\tau$-Perfect Eisenstein Integers, Section 3)**: for $p \equiv 11 \pmod{12}$ and an arbitrary unit $\varepsilon$, the source checks $\tau^p \neq \overline{\tau^p}$; completed in `OmegaPlusTwo.lean` against arbitrary units $\varepsilon$ by showing $\overline{M_p}^* - M_p^* = \omega \neq 0$, so $M_p$ and $\overline{M_p}$ are non-associates.
- **Lemma 4.1 (Section 4)**: the proof selects a first-sextant prime factor $\pi$ of $\sigma(2^{k-1})$ with $\mathrm{Re}(\pi) \ge 2$ and prints $\sigma(p^{k-1})$ for $\sigma(2^{k-1})$. At $k = 2$, $\sigma(2) = 3 = -\omega^2(1 - \omega)^2$ is composite and has first-sextant prime factor $\omega + 2$ with $\mathrm{Re}(\omega + 2) = 3/2 < 2$; in `TwoNormPerfect.lean`, $k = 2$ is eliminated directly (using $3 \mid N(\mu)$ and $27 A_m > 16 \cdot 3^m$ for $m \ge 2$), and for $k \ge 3$ divisibility by $\omega + 2$ is ruled out via $2(2^k - 1)^2 \ge 3(2^{k+1} - 1)$ before applying $\mathrm{Re}(\pi) \ge 2$.
