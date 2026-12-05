# Products of Differences in Prime Order Finite Fields

Lean 4 (`v4.36.0`, `module` system) formalization of Giorgis Petridis,
*Products of Differences in Prime Order Finite Fields* (`arXiv:1602.02142v1 (2016-02-05)`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations in
this formalization are scoped inside `namespace Papers.arxiv_1602_02142`.

## Formalization Notes

Notes documenting statement discrepancies encountered when formalizing Giorgis Petridis,
*Products of Differences in Prime Order Finite Fields* (`arXiv:1602.02142v1 (2016-02-05)`,
compiled source `Prod_Diff_Arxiv.tex`). All Lean declarations
referenced below reside in `namespace Papers.arxiv_1602_02142`.

### 1. Multiplicative energy cube bound `E_×(A) ≤ |A|^3` when `0 ∈ A`

- **Source location**: Section 4, line 318 of `Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
  > The multiplicative energy of $A$ is defined by $E_\times(A) = E_\times(A,A)$ and is at most $|A|^3$.
- **Note**: The inequality `E_×(A) ≤ |A|^3` holds whenever `0 ∉ A` (fixing `a₁, a₂, a₃ ∈ A` uniquely determines `a₄ = a₁ a₂ / a₃`), and also holds up to a constant factor for arbitrary subsets `A ⊆ F` (`E_×(A) ≤ 2 |A|^3`), but literally fails when `0 ∈ A` because solutions with `a₁ a₂ = a₃ a₄ = 0` allow `(a₁, a₂, a₃, a₄)` with `0` in one coordinate on each side and arbitrary elements of `A` in the remaining two coordinates (`(2|A| - 1)^2` solutions involving `0`). Note that Theorem 5 (lines 319–324) still holds unconditionally as stated without requiring `0 ∉ A`: in our formalization (`ExplicitTheoremC.lean`), splitting off zero-product quadruples (`≤ 4 |A|^2` per `x ∈ X`) and restricting Cauchy–Schwarz to `A \ {0}` proves both the `E_×(A)^{1/2}` bound and the pure-cardinality bound for arbitrary `A, X ⊆ F_p`.
- **Lean counterexamples** (`Papers/arxiv_1602_02142/QuadraticIncidence.lean`):
  - `Papers.arxiv_1602_02142.mulEnergy_pair_zero_one_zmod_five`: proves that for `A = {0, 1} : Finset (ZMod 5)`, `Eₘ[A] = 10 > 8 = #A ^ 3`.
  - `Papers.arxiv_1602_02142.not_forall_mulEnergy_le_cube`: proves `¬ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), Eₘ[A] ≤ #A ^ 3`.
- **Amended Lean theorems** (`Papers/arxiv_1602_02142/QuadraticIncidence.lean`):
  - `Papers.arxiv_1602_02142.mulEnergy_le_cube_of_zero_notMem`: over any field `F`, if `(0 : F) ∉ A`, then `Eₘ[A] ≤ #A ^ 3`.
  - `Papers.arxiv_1602_02142.mulEnergy_le_two_mul_cube`: unconditionally over any field `F` and any finite `A : Finset F`, `Eₘ[A] ≤ 2 * #A ^ 3`.

### 2. Parameter condition `max` vs `min` and implicit constant in Lemma 4

- **Source location**: Section 2, Lemma 4 (line 226) and Section 6 (line 418) of `Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
  > Let $p$ be a prime, $A \subseteq \mathbb{F}_p$, and $K = O(\max \{p/|A| , |A|^{1/2} \})$. The number of $\xi \in \mathbb{F}_p \setminus \{0\}$ such that $E_+(A, \xi A) > |A|^3 / K$ is $O(K^4)$.
- **Note**: The proof of Lemma 4 (lines 231–233) invokes *both* `K = O(p / |A|)` (to ensure `E_+(A, ξ A) = Ω(|A|^4 / p)` and apply Lemma 3 so that `|A|^2 |X| = O(p^2)`) and `K = O(|A|^{1/2})` (to ensure that the `|A|^3 |X|^{3/4}` term dominates `|A|^{5/2} |X|` in Theorem 2). The hypothesis therefore requires `K = O(min {p / |A|, |A|^{1/2}})`—with a sufficiently small leading constant `c > 0`—rather than `max`. Under `max`, taking `p` arbitrarily large and choosing `K` above `|A|` while keeping `K ≤ c p / |A|` forces `|A|^3 / K < |A|^2 ≤ E_+(A, ξ A)` for every nonzero `ξ ∈ F_p`, so the set of large-energy dilates has cardinality `p - 1` rather than `O(K^4)`. Similarly, omitting a small leading constant `c < 1` in `K ≤ min(p/|A|, |A|^{1/2})` fails when `A = F_p \ {0}` and `K = p / (p - 1)`. Note that Section 6 / Proposition 8 (`|X|` estimation only requires the `min` regime, while small-`p/|A|` or small-`|A|` parameter cases follow directly from the trivial Lemma 3 bound `p |A|^5`) and Theorem 1 hold unconditionally as stated.
- **Lean counterexamples** (`Papers/arxiv_1602_02142/LargeDilateSet.lean`):
  - `Papers.arxiv_1602_02142.not_largeK_max_pair`: refutes `∃ c C > 0, ...` under `K ≤ c * max (p / #A) (#A ^ (1 / 2))` using `A = {0, 1}` and `K = 3` for arbitrarily large primes `p`.
  - `Papers.arxiv_1602_02142.not_largeK_max_growing`: extends the refutation to arbitrary minimum set sizes `M₀ ≤ #A` via `A = {0, ..., max M₀ 2 - 1}` and `K = 2 * #A`.
  - `Papers.arxiv_1602_02142.not_largeK_min_unit`: shows that even with `min`, `K ≤ min (p / #A) (#A ^ (1 / 2))` without a small factor `c > 0` fails on `A = univ.erase 0 : Finset (ZMod p)` with `K = p / (p - 1)` for large primes `p`.
- **Amended Lean theorems** (`Papers/arxiv_1602_02142/LargeDilateSet.lean`, `Papers/arxiv_1602_02142/SumSquares.lean`):
  - `Papers.arxiv_1602_02142.card_largeDilateEnergySet_le`: proves that there exist constants `c, C > 0` such that for every prime `p`, nonempty `A : Finset (ZMod p)`, and `0 < K ≤ c * min ((p : ℝ) / #A) (#A ^ (1 / 2 : ℝ))`, `#(largeDilateEnergySet A K) ≤ C * K ^ 4`.
  - `Papers.arxiv_1602_02142.sum_sq_dilateAddEnergy_sub_le`: proves Proposition 8 (Section 6) unconditionally for all primes `p` and subsets `A : Finset (ZMod p)`.

## Source & Attribution

- **Title**: Products of Differences in Prime Order Finite Fields
- **Author**: Giorgis Petridis
- **Copyright**: Copyright © 2016 Giorgis Petridis (retained by the copyright holder under the source license)
- **Source**: [arXiv:1602.02142v1](https://arxiv.org/abs/1602.02142) (`arXiv:1602.02142v1 (2016-02-05)`, Journal ref: `arXiv math.CO (2016)`, compiled source `Prod_Diff_Arxiv.tex`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1602_02142/*.lean`), along with `README.md`, is an AI-generated adaptation translated and formalized from the above preprint (including explicit counterexamples and repaired statements documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Axiom Profile

- **Coverage**: All formalizable theorems, propositions, lemmas, the abstract, and the multiplicative-character fourth-moment identity/asymptotic in the compiled LaTeX source `Prod_Diff_Arxiv.tex` (lines 1–510; `\end{document}` at line 510).
- **Axioms**: Every theorem in this paper is proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s. The underlying 3D affine point–plane incidence estimate over `ZMod p` (Rudnev's theorem / Aksoy-Yazici–Murphy–Rudnev–Shkredov Theorem 19) is imported from `PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence` (also proved under standard Lean axioms).
- **Statement notes**: Two local statement discrepancies in the compiled source are documented in `## Formalization Notes`, together with compiling prime-field counterexamples and amended Lean theorems; both main explicit Theorem C results (Theorem 2 and Theorem 5), Proposition 8 (Section 6), and Theorem 1 hold unconditionally as stated (with the main Part 1 asymptotic proved down to the sharp `p^(2/5)` threshold as well as the paper's `p^(3/7)` threshold).

## Modules

All declarations below reside in `namespace Papers.arxiv_1602_02142`.

| Module | Contents | Primary Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1602_02142/Defs.lean) | Affine dilates, representation counts, `prodDiffEnergy`, `prodDiffNonzeroEnergy`, `prodDiffZeroEnergy`, Cauchy–Schwarz bounds | `IsAffineDilate`, `mulAddRepCount`, `prodDiffRepCount`, `prodDiffEnergy`, `prodDiffNonzeroEnergy`, `prodDiffZeroEnergy`, `card_pow_eight_div_le_prodDiffEnergy`, `prodDiffNonzeroEnergy_ge` |
| [`DilateEnergy.lean`](Papers/arxiv_1602_02142/DilateEnergy.lean) | Dilate additive energy `E_+(A, ξ A)`, shifted multiplicative energy `E_×(A, A + ξ)`, affine invariance, Cauchy–Schwarz bounds, `ZMod 5` witnesses | `dilateAddEnergy`, `dilateAddEnergy_eq_addEnergy`, `dilateAddEnergy_eq_sum_sq_add`, `dilateAddEnergy_eq_sum_sq_sub`, `dilateAddEnergy_eq_card_sq_add_div`, `dilateAddEnergy_affineDilate`, `card_pow_four_div_le_dilateAddEnergy`, `shiftMulEnergy`, `mulEnergySelf` |
| [`QuadraticIncidence.lean`](Papers/arxiv_1602_02142/QuadraticIncidence.lean) | 3D point–plane incidence reductions for 6-variable equations over `ZMod p`; `E_×(A) ≤ |A|^3` counterexample & repair | `exists_const_dilateDiffQuadCount_le_zmod`, `exists_const_shiftRatioQuadCount_le_zmod`, `mulEnergy_pair_zero_one_zmod_five`, `not_forall_mulEnergy_le_cube`, `mulEnergy_le_cube_of_zero_notMem`, `mulEnergy_le_two_mul_cube` |
| [`ExplicitTheoremC.lean`](Papers/arxiv_1602_02142/ExplicitTheoremC.lean) | Explicit Theorem C bounds for dilate additive energy and shifted multiplicative energy | `sum_dilateAddEnergy_le_of_mul_le_sq`, `sum_dilateAddEnergy_le_pure_of_mul_le_sq`, `sum_shiftMulEnergy_le_of_mul_le_sq`, `sum_shiftMulEnergy_le_pure_of_mul_le_sq` |
| [`EnergySums.lean`](Papers/arxiv_1602_02142/EnergySums.lean) | Bourgain–Katz–Tao identity, reduction to centered energy squares, warm-up `p^(2/3)` proof sketch | `sum_dilateAddEnergy_ne_zero`, `sum_dilateAddEnergy_sub_le`, `prodDiffEnergy_le_add_sum_sq_dilateAddEnergy`, `sum_sq_dilateAddEnergy_le`, `card_prod_sub_self_gt_half_of_two_thirds` |
| [`LargeDilateSet.lean`](Papers/arxiv_1602_02142/LargeDilateSet.lean) | Large dilate energy set `largeDilateEnergySet`, discrepancy refutations (`max` vs `min` and unit constant), repaired `O(K^4)` bound | `largeDilateEnergySet`, `not_largeK_max_pair`, `not_largeK_max_growing`, `not_largeK_min_unit`, `card_largeDilateEnergySet_le` |
| [`SumSquares.lean`](Papers/arxiv_1602_02142/SumSquares.lean) | Dyadic second-moment estimate for centered dilate additive energies and `ZMod 5` witnesses | `sum_sq_dilateAddEnergy_sub_le`, `largeDilateEnergySet_zmod_five_witness`, `sum_sq_dilateAddEnergy_sub_zmod_five_witness` |
| [`ProdDiff.lean`](Papers/arxiv_1602_02142/ProdDiff.lean) | Main product-difference asymptotic (`p^(3/7)` and `p^(2/5)`), `|(A ± A)(A ± A)| > p / 2`, abstract theorem | `prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths`, `prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths`, `prodDiffEnergy_le_of_five_eighths`, `card_prodDiff_gt_half_of_five_eighths`, `card_prod_sub_sub_gt_half`, `card_prod_sub_add_gt_half`, `card_prod_add_sub_gt_half`, `card_prod_add_add_gt_half`, `card_prod_pm_ge_half_abstract` |
| [`MulCharMoments.lean`](Papers/arxiv_1602_02142/MulCharMoments.lean) | Multiplicative character fourth-moment identity & asymptotic, joint intended-domain witnesses | `mulChar_fourth_moment_eq_prodDiffNonzeroEnergy`, `mulChar_fourth_moment_sub_le_of_three_sevenths`, `mulChar_fourth_moment_sub_le_of_two_fifths`, `exists_prime_proper_affineDilates_five_eighths`, `prodDiffEnergy_asymptotic_witness`, `mulChar_fourth_moment_zmod_five_witness` |

## Section-to-Declaration Correspondence

Mapping from `Prod_Diff_Arxiv.tex` (all declarations in `namespace Papers.arxiv_1602_02142`):

- **Abstract** (lines 92–98): `card_prod_pm_ge_half_abstract` (`ProdDiff.lean`).
- **Section 1 (Introduction)** (lines 100–167):
  - Theorem 1, Part 1 (`|A| = Ω(p^{3/7})`, lines 118–124): `prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths` (plus sharper `p^(2/5)` threshold `prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths`, `ProdDiff.lean`).
  - Theorem 1, Part 2 (`|A| = Ω(p^{5/8})`, lines 125–129): `prodDiffEnergy_le_of_five_eighths`, `card_prodDiff_gt_half_of_five_eighths`, and the four sign specializations `card_prod_sub_sub_gt_half`, `card_prod_sub_add_gt_half`, `card_prod_add_sub_gt_half`, `card_prod_add_add_gt_half` (`ProdDiff.lean`).
  - Theorem 2 (Rudnev, lines 148–153): `sum_dilateAddEnergy_le_of_mul_le_sq`, `sum_dilateAddEnergy_le_pure_of_mul_le_sq` (`ExplicitTheoremC.lean`).
  - Multiplicative character fourth moment (lines 157–160): `mulChar_fourth_moment_eq_prodDiffNonzeroEnergy`, `mulChar_fourth_moment_sub_le_of_three_sevenths`, `mulChar_fourth_moment_sub_le_of_two_fifths` (`MulCharMoments.lean`).
- **Section 2 (Additive energies of a set and its dilates)** (lines 172–245):
  - Representation counts, `E_+(A, ξ A)` equivalences, and Eq. (1) (lines 177–199): `Defs.lean`, `DilateEnergy.lean`.
  - Lemma 3 (Bourgain–Katz–Tao, lines 202–221): `sum_dilateAddEnergy_ne_zero`, `sum_dilateAddEnergy_sub_le` (`EnergySums.lean`).
  - Lemma 4 (lines 225–245): `card_largeDilateEnergySet_le` and counterexamples `not_largeK_max_pair`, `not_largeK_max_growing`, `not_largeK_min_unit` (`LargeDilateSet.lean`).
- **Section 3 (Sketch of the proof of Theorem 1)** (lines 247–287):
  - Warm-up `p^(2/3)` threshold bound: `sum_sq_dilateAddEnergy_sub_le_trivial`, `card_prod_sub_self_gt_half_of_two_thirds` (`EnergySums.lean`).
- **Section 4 (An explicit Theorem C)** (lines 289–324):
  - Proof of Theorem 2 (lines 297–312): `exists_const_dilateDiffQuadCount_le_zmod` (`QuadraticIncidence.lean`), `sum_dilateAddEnergy_le_of_mul_le_sq` (`ExplicitTheoremC.lean`).
  - Multiplicative energy remark (line 318): `mulEnergy_pair_zero_one_zmod_five`, `not_forall_mulEnergy_le_cube`, `mulEnergy_le_cube_of_zero_notMem`, `mulEnergy_le_two_mul_cube` (`QuadraticIncidence.lean`).
  - Theorem 5 (Murphy, lines 319–324): `exists_const_shiftRatioQuadCount_le_zmod` (`QuadraticIncidence.lean`), `sum_shiftMulEnergy_le_of_mul_le_sq`, `sum_shiftMulEnergy_le_pure_of_mul_le_sq` (`ExplicitTheoremC.lean`).
- **Section 5 (Bringing additive energies into the calculation)** (lines 327–401):
  - Representation function `r` in Eq. (2) (lines 335–338): `prodDiffRepCount` (`Defs.lean`).
  - Lemma 6 (lines 340–384): `prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy`, `prodDiffEnergy_le_add_sum_sq_dilateAddEnergy` (`EnergySums.lean`).
  - Lemma 7 (lines 388–401): `sum_sq_dilateAddEnergy_le` (`EnergySums.lean`).
- **Section 6 (The sum of the squares of additive energies)** (lines 405–463):
  - Proposition 8 (lines 410–463): `sum_sq_dilateAddEnergy_sub_le` (`SumSquares.lean`).
- **Section 7 (Conclusion of the proof of Theorem 1)** (lines 466–492):
  - Completion of Theorem 1: `ProdDiff.lean`.

## Verification Summary

All nine submodules build cleanly with zero `sorry`s, pass Lean linters (`runLinter`), pass static style and hygiene checks, and verify strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Non-vacuity is verified by `ZMod 5` witnesses across intermediate lemmas (`DilateEnergy.lean`, `ExplicitTheoremC.lean`, `EnergySums.lean`, `SumSquares.lean`, `MulCharMoments.lean`) and by `exists_prime_proper_affineDilates_five_eighths` and `prodDiffEnergy_asymptotic_witness` (`MulCharMoments.lean`), showing that for arbitrary constants `C₀ > 0` and `c₀ > 0` the main-theorem hypotheses are jointly inhabited by primes `p`, proper nonempty subsets `A ⊂ univ` with `#A ≤ p / 2`, and pairwise distinct affine dilates `B, C, D` of `A`.
