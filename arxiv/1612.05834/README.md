# Reconstruction of Refractive Indices from Spectral Measurements of Monodisperse Aerosols (`arXiv:1612.05834v1`)

## Formalization Notes

All notes below apply to `ReconRefrac.tex` (`arXiv:1612.05834v1`). Each item identifies the exact compiled source location, the clarifying repair formalized under standard Lean axioms, and (where applicable) a compiling Lean counterexample showing why the unedited formulation fails as stated.

### 1. Missing factor of $z$ in the intermediate display for $\ddot{\xi}_n(z)$

- **Source location**: `ReconRefrac.tex:196` (unnumbered intermediate equation in Section 3, `arXiv:1612.05834v1`).
- **Note**: Differentiating Eq. (3.2) writes the middle summand inside the parentheses as `(1 - 2n) J_{n - 1/2}(z)` rather than `(1 - 2n) z J_{n - 1/2}(z)`.
- **Formalization & verification**: With the factor `z` included in `(1 - 2n) z J_{n - 1/2}(z)`, applying the Bessel three-term recurrence eliminates both `J_{n - 3/2}(z)` and `J_{n - 1/2}(z)` and yields the exact numbered representation Eq. (3.4) (`ReconRefrac.tex:204`), proved in `hasDerivAt_deriv_mieXi` and `deriv_deriv_mieXi_eq` (`Papers/arxiv_1612_05834/MieDerivatives.lean`).

### 2. Partial derivative index in $\frac{\partial}{\partial k_{\mathrm{part}}} A_n$

- **Source location**: `ReconRefrac.tex:298` (displayed formula for `\frac{\partial}{\partial k_{part}} A_n` in Section 3, `arXiv:1612.05834v1`).
- **Note**: The third term inside the outer parentheses prints `-\frac{\partial}{\partial n_{part}}(|d_n|^2) U_2` instead of `-\frac{\partial}{\partial k_{part}}(|d_n|^2) U_2`.
- **Formalization & counterexample**: `hasDerivAt_mieAmpA_kPart` and `deriv_im_mieAmpA_kPart` (`Papers/arxiv_1612_05834/MieDerivatives.lean`) establish the exact `k_part` partial derivative with `-\frac{\partial}{\partial k_{part}}(|d_n|^2) U_2`. `exists_counterexample_ampA_kPart_typo` exhibits smooth holomorphic components (`l = 2π`, `ρ = 1`, `n_part = 1`, `k_part = 0`, `c = 0`, `d(m) = m`, `ξ(z) = 1 + i z`) at which replacing the `k_part`-derivative of `|d|^2` by the `n_part`-derivative alters the complex derivative by `2 + 2i ≠ 0` and its imaginary part by `2 ≠ 0`.

### 3. Separate vs. joint continuity in Lemma 4.2

- **Source location**: `ReconRefrac.tex:384-393` (Lemma 4.2 and opening of its proof in Section 4, `arXiv:1612.05834v1`).
- **Note**: The statement assumes that `h(x, ε)` is `C^2` in `x`, continuous in `ε`, and satisfies `\lim_{\varepsilon \to 0} h(x, \varepsilon) = 0` pointwise for `x ∈ S` on a compact set `S`, and the proof infers uniform convergence `\lim_{\varepsilon \to 0} \sup_{x \in S} |h(x, \varepsilon)| = 0` (`ReconRefrac.tex:392`). Separate continuity and pointwise convergence on compact `S` do not imply uniform convergence.
- **Formalization & counterexample**: `exists_counterexample_minimaCurve_separate_continuous` (`Papers/arxiv_1612_05834/MinimaContinuity.lean`) constructs an explicit rational family `h` on `S = [-1, 1]^2 ⊂ ℝ^2` with `F(p) = ‖p‖^2` and `x₀ = 0 ∈ interior S` such that `p ↦ h(p, ε)` is `C^2`, `ε ↦ h(p, ε)` is continuous everywhere with `h(p, ε) → 0` as `ε → 0`, and for every `ε > 0` every local minimizer is strict (uniquely at `(3/4, ε)`), yet no sequence of local minimizers converges to `(0, 0)`. Assuming joint continuity (`Continuous h` in `lemma_minima_curve` and `lemma_minima_curve_nhdsNE`) or uniform convergence on `S` (`exists_localMin_tendsto_of_uniform_tendsto`) restores the conclusion; joint continuity holds for the piecewise-linear truncation perturbation in `prop_minima_continuity`.

### 4. Regularity, branch-continuation, and positive-definiteness hypotheses in Corollary 4.4

- **Source location**: `ReconRefrac.tex:471-475` (Corollary 4.4 in Section 4, `arXiv:1612.05834v1`).
- **Note**: Corollary 4.4 asserts that for `t₁ < t₂` and `t_γ = t₁ + γ(t₂ - t₁)` (`γ ∈ [0, 1]`), one can successively track local minimizers `x_{t_γ, δ}` by numerical continuation using Newton's method (citing `[DH02]`) whenever consecutive continuation steps `γ₁ < γ₂` are sufficiently close, without explicitly stating smoothness, global branch existence, or Hessian non-degeneracy assumptions. Guaranteeing uniform Newton–Kantorovich convergence radii across the compact homotopy `[0, 1]` requires a continuous interior minimizer branch without turning-point bifurcations, positive-definite Hessians along the branch, and locally Lipschitz Hessians (`C^3` coefficient regularity) on a non-negative truncation range.
- **Formalization & verification**: `cor_newton_continuation` (`Papers/arxiv_1612_05834/MinimaContinuity.lean`) establishes the existence of a finite strictly increasing continuation schedule `0 = γ₀ < γ₁ < … < γ_M = 1` (`1 ≤ M`) along which `TauCeti.newtonIter` on the gradient of `regObj` at `t_{γ_{k+1}}` initialized at `xCurve γ_k` converges to `xCurve γ_{k+1}`, under explicit hypotheses `0 ≤ t₁`, `t₁ < t₂`, `ContDiff ℝ 3 (a n)` for `n ≤ ⌊t₂⌋₊ + 1`, a continuous curve `xCurve` on `[0, 1]` of interior local minimizers (`xCurve γ ∈ interior Ω`), and positive-definite Hessian `(Optimization.hessianMatrix (regObj σ a xTrue (continuationTrunc t₁ t₂ γ) δVec) (xCurve γ)).PosDef` along `xCurve` for all `γ ∈ [0, 1]`.

### 5. Pointwise vs. uniform truncation remainder convergence in Proposition 4.5, Corollary 4.6, and Proposition 4.7

- **Source location**: `ReconRefrac.tex:485-488` (Proposition 4.5), `ReconRefrac.tex:516-527` (Corollary 4.6), and `ReconRefrac.tex:538-561` (Proposition 4.7 in Section 4, `arXiv:1612.05834v1`).
- **Note**: Proposition 4.5 and Corollary 4.6 assume pointwise truncation convergence `\lim_{\delta \to 0} ‖Σ^{-1/2} g_{t_δ}(x)‖_2^2 = 0` for fixed `x ∈ Ω` together with boundedness of `f` and `f_{t_δ}` on compact `Ω`, while Corollary 4.6 evaluates `g_{t_δ}` along the moving minimizer sequence `x_{t_δ, δ}` (`ReconRefrac.tex:527`), and Proposition 4.7 inherits the assumptions of Proposition 4.5 (`ReconRefrac.tex:540`). Pointwise convergence of smooth uniformly bounded functions on compact `Ω` does not control values along moving sequences `x_{t_δ, δ}` or prevent spurious local minima away from `x_{∞, 0}`.
- **Formalization & counterexamples**:
  - `exists_counterexample_minimizerConvergence_pointwise` (`Papers/arxiv_1612_05834/MinimizerConvergence.lean`) constructs a `C^∞` telescoping series on `[-1, 1]^2` with uniformly bounded partial sums and pointwise remainder convergence to `0`, `x_∞ = 0` as the unique strict minimizer of the untruncated objective, and a unique constrained local minimizer `(3/4, 1 / ⌈2/δ⌉)` for each `δ ∈ (0, 1)`, so no minimizer branch converges to `0`.
  - `exists_counterexample_minimaBehavior_pointwise` constructs a `C^∞` 1D telescoping series on `[-1, 1]` with strict interior minimizers `x_{t_δ, δ} = 1 / ⌈2/δ⌉ → 0` along which the weighted residual stays identically `1`.
  - `prop_minimizer_convergence`, `cor_minima_behavior`, and `prop_minima_isolated` prove Proposition 4.5, Corollary 4.6, and Proposition 4.7 under uniform remainder convergence (`hRem`) and `ContinuousOn` regularity on `Ω`.

### 6. Positive-definiteness, remainder-Jacobian, and measurability hypotheses in Proposition 4.8 and Corollary 4.9

- **Source location**: `ReconRefrac.tex:569-597` (Proposition 4.8) and `ReconRefrac.tex:634-662` (Corollary 4.9 in Section 4, `arXiv:1612.05834v1`).
- **Note**: The proof of Proposition 4.8 uses positive definiteness of `\mathrm{Hess}_{F_{∞, 0}}(x_{∞, 0}^k)` (`ReconRefrac.tex:594`) and uniform boundedness of `Jac_{g_{t_δ}}^T Σ^{-1/2}` along `x_{t_δ, δ}^k`, neither of which is stated in the proposition; similarly, Corollary 4.9 uses `L^2`-expected uniform remainder decay and measurable selection of `x_{t_δ, δ}^k` (and its proof at `ReconRefrac.tex:647, 651` cites Proposition 4.7 where Proposition 4.8's estimate is intended).
- **Formalization & counterexample**: `exists_counterexample_approxEstimate_degenerate_hessian` (`Papers/arxiv_1612_05834/MinimizerConvergence.lean`) gives the `C^∞` 1D single-term model `a₁(x) = x^2` (`a_n = 0` for `n ≥ 2`, zero truncation remainder) on `[-1, 1]` with unique strict zero-residual minimizer `x_{∞, 0} = 0` (whose objective `x^4` has vanishing second derivative at `0`) and noise `δ_vec = δ`: the truncated minimizer `x_{t_δ, δ} = √δ → 0` has residual `0` and remainder `0`, so `‖x_{∞,0} - x_{t_δ,δ}‖ = √δ` cannot be bounded by any fixed constant multiple `w₃ δ` near `0`. `prop_approx_estimate` and `prop_approx_estimate_zeroResidual` formalize Proposition 4.8 with explicit `(Optimization.hessianMatrix (untruncObj σ a xTrue) xInf).PosDef`, `ContDiff ℝ 2 (fullModel a)`, differentiability of `truncModel`, and uniform remainder-Jacobian bounds; `cor_bound_on_expected_value` formalizes Corollary 4.9 by constructing measurable random minimizer selections via `MeasureTheory.measurableSelection` and establishing `L¹` expected-error convergence under `L²` expected uniform remainder and noise decay.

### 7. Observation vs. parameter dimension in Section 9 expected residual and Morozov notation

- **Source location**: `ReconRefrac.tex:1025-1028` and `ReconRefrac.tex:1033-1037` (Section 9, `arXiv:1612.05834v1`).
- **Note**: In `ReconRefrac.tex:1025-1028`, the sum of squared weighted residuals `∑_{j=1}^s ‖Σ_j^{-1/2}(f_t^j(x^j) - e^j)‖_2^2` is described as `\chi^2(2s)`-distributed with expectation `2s` by using parameter dimension `x^j ∈ ℝ^2` instead of observation dimension `e^j ∈ ℝ^N`. In addition, line 1033 writes `R(δ) = \max\{2 τ_1 s, τ R_0\}` using `τ` (defined as `1.1` in line 1029) while line 1035 refers to `τ_1 = 1.1`.
- **Formalization & verification**: `integral_coupled_residual_sq_eq` and `integral_coupled_residual_sq_unit_scale` (`Papers/arxiv_1612_05834/CoupledRegularization.lean`) prove that for independent Gaussian observations in `ℝ^N` with covariance `δ_j^2 Σ_j` (`0 < σ_{j,i}`), the exact expected sum is `∑_{j=1}^s N δ_j^2` (`N s` at unit noise scale `δ_j = 1`). `coupled_residual_expectation_ne_two_mul_s` verifies on `N = 3, s = 1` with `Measure.pi` standard Gaussians that the expectation equals `3 ≠ 2 * 1`. For the Morozov update, `dynamicMorozovResidual` and `dynamicMorozovResidual_bounds` parameterize both `τ` and `τ₁` explicitly.

## Source & Attribution

- **Title**: *Reconstruction of Refractive Indices from Spectral Measurements of Monodisperse Aerosols*
- **Author(s)**: Tobias Kyrion
- **Copyright**: Copyright © 2016 Tobias Kyrion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.05834 (`arXiv:1612.05834v1`); arXiv math.NA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, formulas, lemmas, propositions, corollaries, and algorithmic invariants in `ReconRefrac.tex` (`arXiv:1612.05834v1`), spanning Sections 1–5 and 7–9, inside `namespace Papers.arxiv_1612_05834`.
- **Numerical benchmarks outside theorem scope**: Sections 6 and 10–13 report MATLAB/numerical simulation experiments, timing plots, and empirical error tables (`L2ErrorsWater*.tex`, `FracDevsWater*.tex`); their underlying analytical models (Wiscombe truncation index, search box and grid, coupled smoothness score, Tikhonov/Twomey regularization, and Gaussian noise laws) are formalized, while the empirical simulation outputs themselves are outside theorem scope.
- **Statement clarifications and counterexamples**: Seven formalization notes for `arXiv:1612.05834v1` (covering clarifying hypotheses, notational typos, and compiling counterexamples) are documented in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_1612_05834/Defs.lean` — Shared definitions (`spectralExtinction`, `mieKernel`, `mieXi`, `miePsi`, `mieA`–`mieD`, `mieAmpA`, `mieAmpB`, `incidentIntensity`, `mieModeTerm`, `mieExtinctionTrunc`, `mieExtinction`, `wiscombeTruncationIndex`, `truncModel`, `fullModel`, `remModel`, `regObj`, `untruncObj`, `pertObj`, `obsDensity`, `priorDensity`, `postDensity`, `searchRect`, `searchGridPoint`, `acceptsNewCandidate`, `tikhonovObj`, `sekMatrix`, `coupledSmoothness`, `firstArgmin`, `greedySeedCandidate`, `greedySmoothest`, `twomeyPenalty`, `uncoupledJointPostDensity`, `twomeyJointPostKernel`, `twomeyRegObj`, `dynamicMorozovResidual`) and simp APIs.
- `Papers/arxiv_1612_05834/MieDerivatives.lean` — Sections 1–3: monodisperse Dirac evaluation, incident intensity continuity across `k_med = 0`, half-integer Riccati–Bessel identities, Wiscombe bounds, Bessel/Riccati–Bessel derivative recurrences, Cauchy–Riemann partial derivatives, Mie amplitude/extinction derivatives, and `exists_counterexample_ampA_kPart_typo`.
- `Papers/arxiv_1612_05834/MinimaContinuity.lean` — Section 4 (Part 1): Bayesian MAP equivalence (`isMaxOn_postDensity_iff_isMinOn_regObj`), perturbed strict minimizer convergence (`lemma_minima_curve` + `exists_counterexample_minimaCurve_separate_continuous`), truncation-parameter continuity (`prop_minima_continuity`, `exists_unique_continuous_localMin_branch_of_posDef`), and Newton–Kantorovich continuation (`cor_newton_continuation`).
- `Papers/arxiv_1612_05834/MinimizerConvergence.lean` — Section 4 (Part 2): minimizer and residual convergence (`prop_minimizer_convergence`, `cor_minima_behavior`, plus pointwise-decay counterexamples), zero-residual isolation (`prop_minima_isolated`), linear error bound (`prop_approx_estimate`, `prop_approx_estimate_zeroResidual`, plus degenerate-Hessian counterexample), Gaussian noise moments, measurable expected-error convergence (`cor_bound_on_expected_value`), and joint intended-domain non-vacuity witness (`exists_intended_domain_model_jointly_satisfying_section4`).
- `Papers/arxiv_1612_05834/CoupledRegularization.lean` — Sections 5, 7–9: search-box compactness/convexity and deduplication, Tikhonov attainment and monotonicity, Scherzer–Engl–Kunisch positive definiteness (`posDef_sekMatrix`), coupled smoothness characterization and greedy evaluation bound (`greedyEvalCount_le_sum_mul`), joint MAP equivalences, Phillips–Twomey regularity, dynamic Morozov residual bounds, and exact Gaussian coupled residual expectation (`integral_coupled_residual_sq_eq`, `coupled_residual_expectation_ne_two_mul_s`).
