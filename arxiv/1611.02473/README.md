# Uniform convergence to the $Q$-process

Lean 4 formalization of Nicolas Champagnat and Denis Villemonais, *Uniform convergence to the $Q$-process* (`arXiv:1611.02473v2`, compiled source `Q-proc-complement-v2.tex`).

## Source & Attribution

- **Title**: *Uniform convergence to the Q-process*
- **Author(s)**: Nicolas Champagnat, Denis Villemonais
- **Copyright**: Copyright © 2016 Nicolas Champagnat, Denis Villemonais (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1611.02473 (`arXiv:1611.02473v2`); arXiv math.PR (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

All formalizable definitions, propositions, theorems, corollaries, and quantitative remarks in Sections 1–3 of `arXiv:1611.02473v2` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Absorbed Markov processes and quasi-stationary distributions (Section 1, Eqs. (1.1)–(1.2))**:
   - Time-homogeneous Markov process $(X_t)_{t \ge 0}$ on $E \cup \{\partial\}$ modeled on `E ⊕ Unit` with filtration $(\mathcal{F}_t)_{t \ge 0}$, Markov kernel $(\mathbb{P}_x)_{x \in E \cup \{\partial\}}$, absorption time $\tau_\partial = \inf\{t \ge 0 : X_t = \partial\}$, survival event $\{t < \tau_\partial\}$, and conditioned survival laws $\mathbb{P}_\mu(\cdot \mid t < \tau_\partial)$.
   - Quasi-stationary distributions $\alpha$ (`IsQuasiStationaryDist`), uniform exponential convergence $\sup_{\mu \in \mathcal{P}(E)} \|\mathbb{P}_\mu(X_t \in \cdot \mid t < \tau_\partial) - \alpha\|_{TV} \le C e^{-\gamma t}$ (`UniformExpConvQSD`, Eq. (1.2)), uniqueness of $\alpha$, and existence and uniqueness of the survival decay rate $\lambda_0 > 0$ satisfying $\mathbb{P}_\alpha(t < \tau_\partial) = e^{-\lambda_0 t}$.
2. **Eigenfunction convergence and quantitative convergence to the $Q$-process (Theorem 2.1, Eqs. (1.3)–(1.4) and (2.1)–(2.2), Section 3.1)**:
   - Exponential convergence of $\eta_t(x) := e^{\lambda_0 t} \mathbb{P}_x(t < \tau_\partial)$ to the strictly positive bounded right eigenfunction $\eta$ with multiplicative error bound $|\eta_t(x) - \eta(x)| \le a_1 \eta_t(x) e^{-\gamma t}$ (`thm_main1_eta_bound`, Eq. (2.1)).
   - Characterization and uniqueness of the $Q$-process $(\mathbb{Q}_x)_{x \in E}$ via the Doob $h$-transform density `qProcessPred` ($\mathbb{Q}_x(\Gamma) = e^{\lambda_0 t} \mathbb{E}_x[\mathbf{1}_\Gamma \eta(X_t)] / \eta(x)$, Eq. (1.4), `IsQProcess`, `qProcess_eq_qProcessPred`) and uniform total variation convergence $\|\mathbb{Q}_x|_{\mathcal{F}_t} - \mathbb{P}_x(\cdot \mid T < \tau_\partial)|_{\mathcal{F}_t}\|_{\mathrm{TV}} \le a_2 e^{-\gamma(T - t)}$ for all $0 \le t \le T$ (`thm_main1_qproc_tv_rate`, Eq. (2.2)).
3. **Ergodicity of the $Q$-process and conditional ergodic theorems (Corollaries 2.2–2.3, Eqs. (1.5)–(1.6) and (2.3), Section 2)**:
   - Exponential ergodicity of $(\mathbb{Q}_x)_{x \in E}$ toward its unique stationary probability measure $\beta(dx) = \eta(x)\,\alpha(dx)$ (`qProcess_state_ergodic`, Eq. (1.5)).
   - General time-sampling bound for any probability measure $\mu_T$ on $[0, T]$ (`cor_cor0`, Corollary 2.2 / Eq. (2.3)), the $O(1/T)$ conditional ergodic bound for the uniform law on $[0, T]$ (`cor_cor1`, Corollary 2.3 / Eq. (1.6)), and the optimal deterministic sampling-time bound at $t_0 = \frac{\gamma}{\gamma + \gamma'} T$ (`cor_optimal_dirac_bound`).
4. **Converse criterion from uniform $Q$-process convergence and ergodicity (Theorem 2.4, Eqs. (2.4)–(2.5), Section 3.2)**:
   - Construction of the two-parameter conditioned transition kernels $R_{s,t}^T$, semigroup composition, Dobrushin contraction estimates across time blocks (Eq. (3.4)), and proof that uniform convergence of $\mathbb{P}_x(X_t \in \cdot \mid T < \tau_\partial)$ to a uniformly ergodic family $(\mathbb{Q}_x)_{x \in E}$ implies existence and uniqueness of the quasi-stationary distribution $\alpha$ and uniform exponential convergence (`thm_conv_res`).
5. **Non-vacuity witness**:
   - Concrete continuous-time two-state Markov process on `Bool` absorbed at rate $1$ (`twoStateProcess`) demonstrating that all structure axioms and theorem hypotheses are jointly inhabited by a non-degenerate continuous-time Markov process.

## Formalization Notes

- **Explicit $Q$-process existence hypothesis (`IsQProcess Q`) in Theorem 2.1 (Part II), Eq. (1.5), Corollary 2.2, Corollary 2.3, and the optimal Dirac sampling remark**: `AbsorbedMarkovProcess E Ω` operates on an abstract measurable space `(E, Ω)` without assuming a Kolmogorov extension theorem or the presence of immortal paths in `Ω` (on a sample space where every trajectory satisfies $\tau_\partial(\omega) < \infty$, no probability measure family $(\mathbb{Q}_x)_{x \in E}$ on `Ω` can satisfy Eq. (1.4)). Accordingly, the formalization proves the unconditional finite-horizon Doob $h$-transform approximation bound `condSurvLaw_sub_qProcessPred_le` and characterizes the $Q$-process via `IsQProcess Q` (showing uniqueness on every $\mathcal{F}_t$ via `qProcess_eq_qProcessPred`), while taking `(hQ : proc.IsQProcess Q)` as an explicit hypothesis in `thm_main1_qproc_tv_rate`, `qProcess_state_ergodic`, `cor_cor0`, `cor_cor1`, and `cor_optimal_dirac_bound`. On concrete path spaces carrying immortal trajectories, such as `twoStateProcess` on `Bool` in `Witness.lean`, `IsQProcess` is explicitly constructed and verified (`twoState_isQProcess`).
- **State-space non-emptiness and relaxed assumption in Theorem 2.4 (`thm_conv_res`)**: `thm_conv_res` includes the explicit typeclass hypothesis `[Nonempty E]` (matching the standing convention that $E$ carries probability measures, since no probability measure exists on an empty state space) and requires only that each `Q x` be a probability measure satisfying Eqs. (2.4)–(2.5) without needing the Markov property for `(Q x)_{x \in E}`.
- **Standing regularity conventions and Eq. (2.2) formulation**: `AbsorbedMarkovProcess` states standard continuous-time adaptedness, joint measurability, and pathwise absorption conventions explicitly (`adapted_X`, `measurable_uncurry_X`, `absorbing_of_le`, `absorbing_of_forall_gt`). In Theorem 2.1 (Part II, Eq. (2.2)), `thm_main1_qproc_tv_rate` establishes both the total-variation bound between the $\mathcal{F}_t$-restrictions of $\mathbb{Q}_x$ and $\mathbb{P}_x(\cdot \mid T < \tau_\partial)$ and the uniform eventwise bound over all $\Gamma \in \mathcal{F}_t$.

## Module Structure

| Module | Source correspondence | Main declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_1611_02473/AbsorbedProcess.lean`](Papers/arxiv_1611_02473/AbsorbedProcess.lean) | Section 1 (Eqs. (1.1)–(1.2)) | `AbsorbedMarkovProcess`, `absorptionTime`, `condSurvLaw`, `condStateDist`, `IsQuasiStationaryDist`, `UniformExpConvQSD`, `IsQuasiStationaryDist.existsUnique_decayRate` |
| [`Papers/arxiv_1611_02473/EigenfunctionConvergence.lean`](Papers/arxiv_1611_02473/EigenfunctionConvergence.lean) | Section 2 & Section 3.1 (Theorem 2.1, Eqs. (1.3)–(1.4), (2.1)–(2.2)) | `etaApprox`, `limitEta`, `qProcessPred`, `thm_main1_eta_bound`, `IsQProcess`, `thm_main1_qproc_tv_rate` |
| [`Papers/arxiv_1611_02473/ForwardConvergence.lean`](Papers/arxiv_1611_02473/ForwardConvergence.lean) | Section 2 (Corollaries 2.2–2.3, Eqs. (1.5)–(1.6), (2.3)) | `betaQSD`, `qProcess_state_ergodic`, `cor_cor0`, `cor_cor1`, `cor_optimal_dirac_bound` |
| [`Papers/arxiv_1611_02473/ConverseErgodicity.lean`](Papers/arxiv_1611_02473/ConverseErgodicity.lean) | Section 2 & Section 3.2 (Theorem 2.4, Eqs. (2.4)–(2.5), (3.4)) | `condTransitionKernel`, `exists_step_dobrushinCoeff_le`, `dobrushinCoeff_condTransitionKernel_zero_self_exp_le`, `thm_conv_res` |
| [`Papers/arxiv_1611_02473/Witness.lean`](Papers/arxiv_1611_02473/Witness.lean) | Non-vacuity witness | `twoStateProcess`, `twoStateQ`, `twoState_joint_witness` |
