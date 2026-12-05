# Proof of a Conjecture of Kleinberg–Sawin–Speyer (`arXiv:1608.05740`)

Formalization in Lean 4 of Luke Pebody's *Proof of a Conjecture of Kleinberg-Sawin-Speyer*.

## Source & Attribution

- **Title**: *Proof of a Conjecture of Kleinberg-Sawin-Speyer*
- **Author(s)**: Luke Pebody
- **Copyright**: Copyright © 2016 Luke Pebody (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.05740 (`arXiv:1608.05740`, submitted 2016-08-19, updated 2018-07-05); arXiv math.CO (2016); published in *Discrete Analysis* 2018:13 (DOI: `10.19086/da.3733`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proof foundation**: Every theorem and lemma in `Papers/arxiv_1608_05740/` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.
- **Coverage**: All definitions, variational entropy bounds, theorems, lemmas, and corollaries proved in `pebody.tex` are formalized faithfully, including:
  - the relationship `r3_le_sfs` between three-term arithmetic progression free sets and tri-coloured sum-free sets (Section 1);
  - the variational characterization of the Ellenberg–Gijswijt base `θ_p` (`thetaVal`) and the unique maximal-entropy exponential distribution `ψ_ρ` (`psiDist`, `optPsiDist`) in `Δ'_p` (Section 1);
  - Pebody's convex decomposition lemma (Lemma 5) and building-block reduction (Corollary 6);
  - the tail/zero-mass inequality (Lemma 7) and inductive compatibility step (Corollary 8);
  - the hypergeometric uniform-sum coupling (Lemma 9) and remaining case (Corollary 10);
  - the main compatibility theorem (Theorem 4, in both `PMF (Fin p)` and `PMF ℕ` formulations); and
  - the deduction `ψ_ρ ∈ Δ_p`, `λ_p = λ'_p = log θ_p`, and `e^{λ_p} = θ_p` (Section 1 and Section 5), resolving the Kleinberg–Sawin–Speyer conjecture.
- **Cited background theorems**: Section 1 of `pebody.tex` quotes three external theorems from prior and companion papers without proof — Theorem 1 (Ellenberg–Gijswijt 2017), Theorem 2 (Kleinberg–Sawin–Speyer 2018), and Theorem 3 (Kleinberg–Sawin–Speyer 2017, `arXiv:1607.00047v1`); those external citations are not re-proved in this paper package (for prime-order finite fields, `PaperLib.Combinatorics.PolynomialMethod.EllenbergGijswijt` provides the Ellenberg–Gijswijt bound).

## Formalization Notes

The Lean formalization follows the published *Discrete Analysis* 2018:13 source text (`pebody.tex`) with two routine hypothesis and notation clarifications:

- **Section 1 & Section 5 — Parameter guard `2 ≤ p` for `ρ` and index typo (`pebody.tex:228-235, 551-552`)**:
  In Section 1 (`pebody.tex:228-235`), the exponential-tilted distribution on `[p] = {0, 1, ..., p - 1}` is printed as `ψ_ρ(j) = ρ^j / (1 + ρ + ... + ρ^{q-1})` for `0 ≤ j ≤ q - 1`, where `q - 1` is a minor typographical slip for `p - 1`. In addition, Section 1 defines `ρ` as the unique positive real number such that `E(ψ_ρ) = (p - 1)/3`, and Section 5 (`pebody.tex:551-552`) deduces `ρ < 1` from `(p - 1)/3 < (p - 1)/2`. For `p = 1`, `[1] = {0}` is a singleton, so `ψ_ρ` is the point mass `δ_0` with expected value `0 = (1 - 1)/3` for every `ρ > 0` (thus `ρ > 0` is neither unique nor constrained to `ρ < 1`). In `Defs.lean` and `MainTheorem.lean`, `psiDist` uses the intended range `0 ≤ j ≤ p - 1`, and the uniqueness and `< 1` bounds (`existsUnique_rho_psiDist`, `rhoVal`, `rhoVal_lt_one`, `psiDist_rhoVal_mem_deltaSet`) carry the explicit hypothesis `2 ≤ p`. All `1 ≤ p` (including `p = 1`, where `optPsiDist 1 = PMF.pure 0`) are covered by `optPsiDist_mem_deltaSet`, `lambdaVal_eq_lambdaPrimeVal`, `lambdaVal_eq_log_thetaVal`, and `exp_lambdaVal_eq_thetaVal`.
- **Section 2 & Corollary 6 — Parameter notation and `k = 0` convention for `V_{k,l,x}` (`pebody.tex:331, 345-349, 356-357`)**:
  Section 2 (`pebody.tex:331`) introduces `V_{k,l,x}` for "positive integers `k, l` and real `x` with `k < x < l`", while Corollary 6, Corollary 10, and Section 5 also apply it with `k = 0`. In `SimpleDistributions.lean`, `vMixPMF` permits any non-negative integers `k < l < p` with `k ≤ x ≤ l`. In Corollary 6 (`pebody.tex:346`), the third index of `V_{y, z, 2k - x_1 - x_2}` writes `2k - x_1 - x_2` (a notation carryover for `2(p - 1) - x_1 - x_2`, matching the surrounding bounds `x_1 + x_2 + y < 2(p - 1) < x_1 + x_2 + z` at `pebody.tex:345` and the proof of Theorem 4 at `pebody.tex:530, 536, 545`), and `pebody.tex:349` writes "with expected value equal to `p - 1`" to mean the sum of the three expected values equals `p - 1`. In Lean, `compatibleFin_of_uniform_and_vMix` uses `2(p - 1) - x_1 - x_2` and the explicit expectation-sum hypothesis `pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = p - 1`.

## Module Structure & Source Correspondence

| Module | Source Section / Results | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1608_05740/Defs.lean` | Section 1 ("Introduction and Definitions": `r_3 ≤ sfs`, `Δ_p`, `Δ'_p`, `λ_p`, `θ_p`, `ψ_ρ`) | `IsTriColouredSumFree`, `sfs`, `r3`, `r3_le_sfs`, `IsDecreasingPMF`, `IsDecreasingFinPMF`, `AreCompatible`, `AreCompatibleFin`, `deltaSet`, `deltaPrimeSet`, `lambdaVal`, `lambdaPrimeVal`, `thetaVal`, `psiDist`, `rhoVal`, `optPsiDist`, `lambdaPrimeVal_eq_log_thetaVal`, `lambdaVal_le_log_thetaVal` |
| `Papers/arxiv_1608_05740/SimpleDistributions.lean` | Section 2 ("Simple Distributions": Lemma 5, Corollary 6) | `exists_convex_decomp_twoValued`, `hatPMF`, `uniformIicPMF`, `vMixPMF`, `areCompatibleFin_convex_comb`, `compatibleFin_of_uniform_and_vMix` |
| `Papers/arxiv_1608_05740/InductionAndRemaining.lean` | Section 3 ("The Induction Step": Lemma 7, Corollary 8) and Section 4 ("The remaining case": Lemma 9, Corollary 10) | `pmfExpectFin_le_half_add_tail`, `prob_zero_le_tail_add_tail`, `compatibleFin_of_pred_of_last_zero`, `exists_uniform_sum_uniform`, `uniformIicNatPMF`, `exists_uniform_sum_uniform_nat`, `compatibleFin_lastcase` |
| `Papers/arxiv_1608_05740/MainTheorem.lean` | Section 5 ("Putting it all together": Theorem 4) and Kleinberg–Sawin–Speyer conjecture (`ψ_ρ ∈ Δ_p`, `e^{λ_p} = θ_p`) | `compatibleFin_main`, `exists_coupling_of_isDecreasingFinPMF`, `compatible_nat_main`, `optPsiDist_mem_deltaSet`, `psiDist_rhoVal_mem_deltaSet`, `lambdaVal_eq_lambdaPrimeVal`, `lambdaVal_eq_log_thetaVal`, `exp_lambdaVal_eq_thetaVal` |

## Verification

All modules compile cleanly in Lean 4 (`v4.36.0`) with `sorry`-free proofs using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
