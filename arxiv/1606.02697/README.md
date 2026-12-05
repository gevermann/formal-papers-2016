# Comments On "A New Transient Attack On The Kish Key Distribution System" (`arXiv:1606.02697`)

Lean 4 formalization of the mathematical, circuit-theoretic, and information-theoretic results in
Laszlo Bela Kish and Claes Goran Granqvist, *Comments On "A New Transient Attack On The Kish Key
Distribution System"* (`arXiv:1606.02697`, DOI: `10.1515/mms-2016-0039`).

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Comments On "A New Transient Attack On The Kish Key Distribution System"*
- **Author(s)**: Laszlo Bela Kish, Claes Goran Granqvist
- **Copyright**: Copyright © 2016 Laszlo Bela Kish, Claes Goran Granqvist (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.02697 (`arXiv:1606.02697`); DOI: https://doi.org/10.1515/mms-2016-0039
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the mathematical derivations and security/continuity claims across Sections
1–4 and Figures 1–5 of `paper.md`, built on canonical `Mathlib`,
`TauCeti`, and `Cslib` carriers (`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`,
`ProbabilityTheory.IndepFun`, `ProbabilityTheory.bernoulliMeasure`, `Real.binEntropy`,
`Cslib.Probability.PMF.posteriorDist`, `Cslib.Probability.StatisticalDistance`,
`Cslib.Crypto.Protocols.PerfectSecrecy`, and `TauCeti.Probability.Distributions.Gaussian.Cdf`).

The LTSPICE cable simulations noted in Section 3 (`paper.md:47`) and the qualitative philosophical
remarks in the Appendix (`paper.md:117–139`, discussing Euler's disc, melting ice, quantum
tunneling, and physical hardware limiters) are empirical or informal physical commentary and are
outside the scope of mathematical formalization.

## Modules & Main Results

All declarations live inside `namespace Papers.arxiv_1606_02697` and are re-exported by
`Papers/arxiv_1606_02697.lean`.

### `Papers/arxiv_1606_02697/KLJN.lean` (Section 1 & Figure 1, `paper.md:21–29`)

- **RC transient charging & Johnson–Nyquist scaling (`paper.md:21`)**:
  - `rcStepVoltage_ode`, `johnson_rc_initial_rate_scaling`, `johnson_rc_initial_rate_strictAnti`:
    under Johnson–Nyquist scaling `U₀ = √(4 k T R Δf)`, the RC charging ODE `R C v'(t) + v(t) = U₀`
    yields initial rate `v'(0) = √(4 k T Δf) / (C √R)` scaling as `1 / √R`, strictly distinguishing
    `R_L < R_H`.
  - `rcLinearRampVoltage_ode`, `johnson_rc_linearRamp_initial_accel`,
    `johnson_rc_linearRamp_strictAnti`: symmetric linear ramping `α t U₀` satisfies
    `v''(0) = α √(4 k T Δf) / (C √R)`, retaining the `1 / √R` transient signature.
- **Classical KLJN equilibrium & symmetry (Figure 1, `paper.md:26`)**:
  - `KLJNLoop.currentPSD_eq` (`S_i = 4 k T / R_loop`), `KLJNLoop.loopResistance_eq_of_currentPSD`
    (`R_loop = 4 k T / S_i`), `KLJNLoop.voltagePSD_eq` (`S_u = 4 k T R_A R_B / (R_A + R_B)`),
    `KLJNLoop.crossPSD_eq_zero`, `KLJNLoop.netPowerFlow_eq_zero`, `KLJNLoop.swap_wireGaussianLaw`
    (`LH`/`HL` identical joint Gaussian wire distribution), `KLJNLoop.recover_rA`,
    `KLJNLoop.recover_rB`, `kljn_sifting_fraction` (50% discard rate), and `kljnLoop_nonvacuity`.
- **Iterated 2-bit XOR privacy amplification (`paper.md:29`)**:
  - `xorPA_bernoulli_step` (exact `ProbabilityTheory.bernoulliMeasure` product derivation),
    `xorPAProb_eq` (`p_k = (1 + (2 p - 1)^(2^k)) / 2`), `xorPAProb_four_stages_bounds`
    (`0.5 < p₄ < 0.5006` for `p ∈ [0.7, 0.8]`), `xorPAProb_three_stages_at_08_gt` (3 stages
    insufficient at `p = 0.8`), and quadratic Shannon information-leak bounds
    (`log_two_sub_binEntropy_ge`, `log_two_sub_binEntropy_le`,
    `xorPAProb_four_stages_infoLeak_le_075`, `binaryInfoLeak_05006_gt_ten_pow_neg_eight`,
    `binaryInfoLeak_xorPA4_08_gt_ten_pow_neg_eight`, `xorPAProb_five_stages_infoLeak_08`).

### `Papers/arxiv_1606_02697/RRRT.lean` (Section 2 & Figure 2, `paper.md:31–41`)

- `rrrt_temperature_realization`: realizes independent generator mean-square voltages `(V_A, V_B)`
  for arbitrary positive `(R_A, R_B)` via `T = V / (4 k R Δf)`.
- `rrrt_balanced_of_exchangeable` and `rrrt_guessing_prob_eq_half`: on any probability space where
  `(V_A, V_B)` is independent of `(R_A, R_B)` and the relative-resistance key bit `R_B < R_A` is
  balanced, every measurable eavesdropper rule `d : ℝ × ℝ → Bool` on `(V_A, V_B)` achieves guessing
  probability exactly `1 / 2` (with explicit continuum witness `rrrt_nonvacuity`).
- `rrrt_pmf_posterior_eq_prior`, `rrrt_pmf_statisticallyClose_zero`, and
  `rrrt_encScheme_perfectlySecret`: discrete-channel connections to `Cslib.Probability.PMF`,
  `Cslib.Probability.StatisticalDistance`, and `Cslib.Crypto.Protocols.PerfectSecrecy`.
- `rrrt_realize_spectra` and `rrrt_loopResistance_undetermined`: without public knowledge of
  `(T_A, T_B)`, any positive stationary spectra `(S_u, S_i)` admit realizations with arbitrary
  `R_A + R_B > √(S_u / S_i)` for both `R_A < R_B` and `R_B < R_A`.

### `Papers/arxiv_1606_02697/SecrecyAndTuning.lean` (Sections 3A–3B, `paper.md:49–70`)

- `secrecyRate_fails_to_measure_security`: for every `ε ∈ (0, 1/4)`, constructs two systems
  `(q₁, p₁)` and `(q₂, p₂)` with identical strictly positive secrecy rate
  `R_s(q, p) = max 0 (H₂(p) - H₂(q))` where `p₁ ∈ (1/2, 1/2 + ε)` and `p₂ ∈ (1 - ε, 1)`.
- `secrecyRate_zero_strictAnti` and `secrecyRate_tendsto_zero_error`: monotonicity and convergence
  in the negligible bit-error regime `q → 0⁺`.
- `tuningGuessProb_tendsto_bandwidth`, `tuningGuessProb_tendsto_length`,
  `tuningGuessProb_arbitrary_security_fixed_length`, `hasFDerivAt_tuningGuessProb_zero`, and
  `mixed_second_deriv_tuningGuessProb_zero`: convergence of `p(x, y) = 1/2 + x y` to `1/2` at fixed
  finite cable length `x > 0`, vanishing first-order Fréchet derivative at `(0, 0)`, and non-zero
  second-order mixed partial derivative.

### `Papers/arxiv_1606_02697/GAACircuit.lean` (Section 3C, Figures 3–4 & Section 4(i), `paper.md:72–102`)

- `gaaVoltageMatrix_mulVec`, `det_gaaVoltageMatrix`, `gaaVoltageMatrix_isUnit_iff`, and
  `gaa_recover_from_voltages`: `det M(R_E) = R_E / (R_A + R_E + R_B)`, invertible iff `R_E > 0`.
- `gaaNoiselessOptProb_pos`, `gaaNoiselessOptProb_zero`, and
  `not_continuousWithinAt_gaaNoiselessOptProb_zero`: supremum over all voltage-only deterministic
  decision rules equals `1` for `R_E > 0` and `1/2` at `R_E = 0`, establishing GAA's discontinuity.
- `gaa_recover_from_voltage_current`, `gaa_unit_zero_recovery` (`U_A = U_E - I * 1`,
  `U_B = U_E + I * 1`), `det_gaaVoltageCurrentMatrix`, `gaaVoltageCurrentMatrix_isUnit`,
  `gaaFullOptProb_eq_one`, and `continuousOn_gaaFullOptProb`: adding current measurement restores
  invertibility and constant continuous `p(R_E) ≡ 1` on `[0, ∞)`.

### `Papers/arxiv_1606_02697/ThermalNoiseContinuity.lean` (Section 4(ii)–(iii) & Figure 5, `paper.md:103–111`)

- `hasLaw_noisyVoltageDrop`, `hasLaw_noisyMidpointVoltage`, `hasLaw_noisyCurrent`, and
  `indepFun_noisyMidpoint_noisyDrop`: exact Gaussian distributions
  `V_E ~ N((R_E/(2+R_E))(U_B - U_A), (2 R_E/(2+R_E)) σ₀²)` and `U_+ ~ N((U_A + U_B)/2, σ₀²/2)`
  together with statistical independence `U_+ ⟂ V_E` (with explicit witness
  `noisyCircuit_nonvacuity`).
- `dcVoltageDrop_asymptotic`, `noiseStdDrop_asymptotic`, `relativeInaccuracy_asymptotic`, and
  `tendsto_relativeInaccuracy_atTop`: DC drop scales as `R_E`, thermal noise as `√R_E`, and
  relative inaccuracy as `1 / √R_E → +∞` as `R_E → 0⁺`.
- `bayes_optimal_gaussian_classifier`, `bayes_optimal_gaussian_classifier_eq`,
  `bayes_optimal_2d_voltage_classifier`, `bayes_optimal_2d_voltage_classifier_zero`, and
  `physGuessProb_eq_bayes_optimal`: 2D Neyman–Pearson optimality showing that every measurable
  decision rule on `(U_AE, U_BE)` has guessing probability at most
  `p_phys(ΔU, σ₀, R_E) = Φ((ΔU / σ₀) √(R_E / (2 (2 + R_E))))`, achieved by `0 ≤ U_BE - U_AE`.
- `physGuessProb_zero`, `physGuessProb_lt_one`, `physGuessProb_bounds`,
  `continuousOn_physGuessProb`, `tendsto_physGuessProb_zero`,
  `tendsto_physGuessProb_sigma_zero`, `tendsto_physGuessProb_averaging_time`,
  `gaa_discontinuity_is_limit_interchange`, and `physCurrentGuessProb_properties`: strict
  imperfection (`p_phys < 1`), continuity on `[0, ∞)` at positive temperature and finite averaging
  time, and characterization of GAA's jump as a non-commuting double limit between `R_E → 0⁺` and
  `σ₀ → 0⁺` (`τ → ∞` / `T → 0⁺`).

## Formalization Notes

1. **XOR privacy amplification information-leak threshold (`paper.md:29`, `arXiv:1606.02697`)**:
   In Section 1, the paper states that four stages of 2-bit XOR privacy amplification (a 16-fold
   slowdown) reduce `p ∈ [0.7, 0.8]` into `0.5 < p < 0.5006` and that *"the corresponding relative
   information leak toward Eve is less than `10⁻⁸`"*. Four stages do indeed bring all
   `p ∈ [0.7, 0.8]` into `(0.5, 0.5006)` (`Papers.arxiv_1606_02697.xorPAProb_four_stages_bounds`),
   with three stages insufficient at `p = 0.8`
   (`Papers.arxiv_1606_02697.xorPAProb_three_stages_at_08_gt`), and yield binary Shannon mutual
   information `1 - H₂(p₄) < 10⁻⁸` bits throughout `p ∈ [0.7, 0.75]`
   (`Papers.arxiv_1606_02697.xorPAProb_four_stages_infoLeak_le_075`). However, by the quadratic
   lower bound `log 2 - binEntropy p ≥ (2 p - 1)² / 2`
   (`Papers.arxiv_1606_02697.log_two_sub_binEntropy_ge`), both `p = 0.5006`
   (`1 - H₂(0.5006) > 10⁻⁶` bits;
   `Papers.arxiv_1606_02697.binaryInfoLeak_05006_gt_ten_pow_neg_eight`) and
   `p₄(0.8) = 0.5 + 0.6¹⁶ / 2 ≈ 0.500141` (`1 - H₂(p₄(0.8)) > 5 × 10⁻⁸` bits;
   `Papers.arxiv_1606_02697.binaryInfoLeak_xorPA4_08_gt_ten_pow_neg_eight`) exceed `10⁻⁸` bits
   (the `10⁻⁸`-bit threshold corresponds to `p ≲ 0.500059`). Five stages at `p = 0.8` reduce the
   Shannon binary information leak well below `10⁻⁸` bits
   (`Papers.arxiv_1606_02697.xorPAProb_five_stages_infoLeak_08`).
2. **Citation index in Section 3B (`paper.md:70`, `arXiv:1606.02697`)**:
   The final paragraph of Section 3B refers to *"our previous paper [15]"* when noting that its
   Equation 5 truncates the Taylor expansion at first order. In the paper's reference list, `[15]`
   is Gunn, Allison, and Abbott (2015), whereas the authors' own earlier general KLJN security
   proof (cited on lines 47, 61, 65, and 74) is `[24]` (Kish & Granqvist, 2014).
