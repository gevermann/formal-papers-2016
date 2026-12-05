# Robust Inversion Methods for Aerosol Spectroscopy (`arXiv:1606.01293v2`)

## Source & Attribution

- **Title**: *Robust Inversion Methods for Aerosol Spectroscopy*
- **Author(s)**: Graham Alldredge, Tobias Kyrion
- **Copyright**: Copyright © 2017 Graham Alldredge, Tobias Kyrion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.01293 (`arXiv:1606.01293v2`; arXiv math.NA, 2017-01-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record clarified hypotheses and statement discrepancies observed in the compiled
source `RobustMethods.tex` (`arXiv:1606.01293v2`, Graham Alldredge and Tobias Kyrion, *Robust
Inversion Methods for Aerosol Spectroscopy*, arXiv math.NA, 2017-01-16), together with amended
formulations and Lean 4 counterexamples on genuine Euclidean and matrix carriers in
[`ErrataCounterexamples.lean`](Papers/arxiv_1606_01293/ErrataCounterexamples.lean).

1. **Section 3.4, Proposition 3.9 (`arXiv:1606.01293v2`): minimum-norm requirement for noise-free
   convergence `n_α → n₀`.**
   - *Statement in source*: Assuming only that `n₀` is a feasible solution of the noise-free
     inverse problem (3.1), Proposition 3.9 states `‖K (n₀ - n_α)‖₂ = O(α^{1/2})` (3.14) and
     concludes `lim_{α → 0} n_α = n₀`.
   - *Clarification*: While `‖K (n₀ - n_α)‖₂ = O(α^{1/2})` holds for any noise-free unregularized
     minimizer `n₀`, the limit `lim_{α → 0⁺} n_α` selects the minimum-norm feasible unregularized
     minimizer; when `K` has a nontrivial kernel intersecting the feasible set, `n_α` does not
     converge to a non-minimum-norm feasible exact solution `n₀`. (The same clarification applies
     when `n₀` appears in Theorem 3.11.)
   - *Formalization*: `tikhonov_noiseFree_residual_rate_sq`, `IsMinNormTikhonovZeroSol`,
     `tendsto_tikhonovSol_of_isMinNormTikhonovZeroSol`, and `tendsto_tikhonovSol_of_injective` in
     [`TikhonovConvergence.lean`](Papers/arxiv_1606_01293/TikhonovConvergence.lean).
   - *Counterexample*: `erratum_convergence_nonMinNorm_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_1606_01293/ErrataCounterexamples.lean) (`K = diag(1, 0)`, `r = (1, 0)ᵀ`,
     `n ≥ 0`, `n₀ = (1, 1)ᵀ`, where `n_α = (1/(1+α), 0)ᵀ → (1, 0)ᵀ ≠ n₀`).

2. **Section 6.1, Proposition 6.1 and Corollary 6.2 (`arXiv:1606.01293v2`): injectivity of `K_p`
   required for unregularized continuity and attainment.**
   - *Statement in source*: For `γ = 0`, Proposition 6.1 states that the minimizer `n_p` of (6.3)
     depends continuously on `K_p`, and Corollary 6.2 deduces continuity and attainment of
     `min_{p ∈ [0, 1]} ‖K_p n_p - r‖₂`.
   - *Clarification*: Without assuming `K_p` is injective (has full column rank) for every
     `p ∈ [0, 1]`, the quadratic Hessian `K_pᵀ K_p` at `γ = 0` can degenerate along `p ∈ [0, 1]`,
     causing `p ↦ n_p` and `p ↦ ‖K_p n_p - r‖₂` to be discontinuous and the infimum of the residual
     over `[0, 1]` not to be attained.
   - *Formalization*: `exists_uniform_norm_mulVec_lb_of_injective`, `twoComponentSol_continuousOn`,
     and `twoComponentResidual_continuousOn_and_attainment` in
     [`TwoComponentContinuity.lean`](Papers/arxiv_1606_01293/TwoComponentContinuity.lean).
   - *Counterexample*: `erratum_twoComponent_continuity_attainment_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_1606_01293/ErrataCounterexamples.lean) (`K_p = (p, p²)ᵀ`, `r = (1, 0)ᵀ`,
     `n ≥ 0`, where `K_p` is injective on `(0, 1]` and continuous on `[0, 1]`, yet both `n_p` and
     `‖K_p n_p - r‖₂` fail continuity at `p = 0` and the residual infimum `0` is unattained).

3. **Section 6.1, Proposition 6.3 (`arXiv:1606.01293v2`): uniqueness criterion requires conical
   constraints `b = 0`.**
   - *Statement in source*: Formulated for (6.3) with general linear constraints `C n ≤ b` and
     `γ = 0`, Proposition 6.3 concludes that condition (6.7)
     (`⟨K_p n_p - K_s n_s, r⟩ ≠ 0` for `s ≠ p`) implies uniqueness of the minimizing parameter
     `p ∈ [0, 1]`; the proof then applies complementarity condition (3.5) with `b = 0` to obtain
     `⟨C n_p, q_p⟩ = 0` and `⟨C n_s, q_s⟩ = 0`.
   - *Clarification*: For inhomogeneous constraints `C n ≤ b` with `b ≠ 0`, `⟨C n_p, q_p⟩ = ⟨b, q_p⟩`
     and `⟨C n_s, q_s⟩ = ⟨b, q_s⟩` need not cancel, so condition (6.7) can hold for all `s ≠ p`
     even when `p` is not the unique global minimizer. (Consequently Proposition 6.4 and
     Theorem 6.5 inherit the conical setting `b = 0`.)
   - *Formalization*: `dotProduct_mulVec_sub_eq_zero_of_conical`,
     `twoComponentResidual_sq_sub_eq_of_conical`, `unique_twoComponent_fraction`,
     `tendsto_twoComponent_fraction`, and `twoComponentNoisy_convergence_of_bigO` in
     [`TwoComponentAerosols.lean`](Papers/arxiv_1606_01293/TwoComponentAerosols.lean).
   - *Counterexample*: `erratum_unique_fraction_nonzero_b_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_1606_01293/ErrataCounterexamples.lean)
     (`K_p = (1 + (2/5) p², p - (1/5) p²)ᵀ`, `r = (2, 0)ᵀ`, `n ≤ 1`, where `K_p` is injective on
     `[0, 1]`, both `p = 0` and `p = 1` globally minimize the residual, and
     `⟨K_0 n_0 - K_s n_s, r⟩ = -(4/5) s² ≠ 0` for all `s ∈ (0, 1]`).

## Scope & Axiom Usage

All declarations live in `namespace Papers.arxiv_1606_01293` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or
megatheorems.

- **Formalized**: All mathematical definitions, constructions, lemmas, propositions, theorems,
  corollaries, and algorithmic admissibility/normalization steps in Sections 1–4, 5.1, 5.2.1–5.2.2,
  and 6.1–6.4 of `RobustMethods.tex` (`arXiv:1606.01293v2`), built on canonical `Mathlib`,
  `TauCeti`, and `PaperLib` quadratic-programming, Gaussian/chi-squared, Euclidean, and
  Cholesky/matrix-analysis carriers. In Section 6, the Mie extinction efficiency
  `Q_ext(m_med, m_part, r, l)` is parameterized explicitly as a continuous function of the particle
  refractive index on `{z : ℂ | 0 < z.re}`.
- **Out of scope**: Empirical simulation studies, benchmark tables, runtime comparisons, and
  concluding summaries/acknowledgements in Sections 5.2.3–5.5 and Sections 7–9.
- **Clarified hypotheses documented**: Three statements in `RobustMethods.tex` require additional
  or restricted hypotheses (`n₀` minimum-norm / `K` injective in Proposition 3.9; injectivity of
  `K_p` on `[0, 1]` in Proposition 6.1 and Corollary 6.2; conical constraints `b = 0` in
  Proposition 6.3). Sharp amended results are proved and counterexamples are verified in
  [`ErrataCounterexamples.lean`](Papers/arxiv_1606_01293/ErrataCounterexamples.lean) and `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Key Equations / Results | Lean Module |
|:--- |:--- |:--- |
| Sec. 1, Sec. 2 (Eqs. (1.1)–(1.2), (2.1)–(2.5)) | Beer–Lambert law, gap invariance, MAP QP equivalence, `χ²(N_l)` residual law & expectation | [`PhysicalModel.lean`](Papers/arxiv_1606_01293/PhysicalModel.lean) |
| Sec. 5.1, Sec. 5.2.2 (Eqs. (5.1)–(5.7)) | Triangular basis functions, trapezoidal Galerkin entries, log-normal/RRSB/Hedrih modes & tail bounds | [`PhysicalModel.lean`](Papers/arxiv_1606_01293/PhysicalModel.lean) |
| Sec. 3.1–3.3 (Eqs. (3.1)–(3.12), Lemma 3.1, Remark 3.2, Assumption 3.3, Theorems 3.5–3.6, Remark 3.7) | QP existence/uniqueness/KKT, strict residual monotonicity, conical sufficiency, discrepancy bijection, Cholesky reduction | [`TikhonovMonotonicity.lean`](Papers/arxiv_1606_01293/TikhonovMonotonicity.lean) |
| Sec. 3.4–3.5 (Assumption 3.8, Eqs. (3.13)–(3.15), Propositions 3.9–3.10, Theorem 3.11, Algorithm 1) | Covariance scaling, `O(α^{1/2})` rate & min-norm limit, Lipschitz data stability, Gaussian `L¹` convergence, Algorithm 1 admissibility | [`TikhonovConvergence.lean`](Papers/arxiv_1606_01293/TikhonovConvergence.lean) |
| Sec. 4.1–4.2, Sec. 5.2.1 (Eqs. (4.1)–(4.4), Algorithm 2) | Regularization matrices `PosDef`, orthant normalizing constant `(π/(2γ))^{N/2}`, affine transform, unconstrained marginal, posterior probabilities, BIC score | [`BayesianModelSelection.lean`](Papers/arxiv_1606_01293/BayesianModelSelection.lean) |
| Sec. 6, Sec. 6.1 (Eqs. (6.1)–(6.6), Proposition 6.1, Corollary 6.2) | Lorentz–Lorenz complex mixing rule, kernel continuity, uniform injectivity coercivity, joint solution continuity, residual attainment | [`TwoComponentContinuity.lean`](Papers/arxiv_1606_01293/TwoComponentContinuity.lean) |
| Sec. 6.1–6.4 (Eqs. (6.7)–(6.14), Propositions 6.3–6.4, Theorem 6.5, Algorithm 3) | Conical residual difference identity, fraction uniqueness, noise-free limit, measurable selector `argminResidualIcc`, `L¹` noisy convergence, Algorithm 3 admissibility, uniform two-component prior cancellation | [`TwoComponentAerosols.lean`](Papers/arxiv_1606_01293/TwoComponentAerosols.lean) |
| Sec. 3.4 & Sec. 6.1 formalization notes | Compiling counterexamples for Proposition 3.9, Proposition 6.1 / Corollary 6.2, and Proposition 6.3 | [`ErrataCounterexamples.lean`](Papers/arxiv_1606_01293/ErrataCounterexamples.lean) |
