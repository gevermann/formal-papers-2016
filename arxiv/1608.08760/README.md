# Asymptotic for a Semilinear Hyperbolic Equation with Asymptotically Vanishing Damping Term, Convex Potential, and Integrable Source (`arXiv:1608.08760v2`)

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of the paper by Mounir Balti and Ramzi May on the long-time asymptotic behavior of solutions to the semilinear hyperbolic equation

$$u''(t) + \gamma(t) u'(t) + A u(t) + f(u(t)) = g(t), \quad t \ge 0$$

in a Gelfand triple $V \hookrightarrow H \hookrightarrow V'$, with asymptotically vanishing damping $\gamma(t) \ge K (1 + t)^{-\alpha}$ ($\alpha \in [0, 1)$, $K > 0$), symmetric semi-coercive linear operator $A : V \to V'$, $C^1$ convex potential $F : V \to \mathbb{R}$ with $f = \nabla F$, and integrable source $g$.

## Source & Attribution

- **Title**: *Asymptotic for a semilinear hyperbolic equation with asymptotically vanishing damping term, convex potential, and integrable source*
- **Author(s)**: Mounir Balti, Ramzi May
- **Copyright**: Copyright © 2016 Mounir Balti and Ramzi May (retained by the original authors under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/1608.08760](https://arxiv.org/abs/1608.08760) (`arXiv:1608.08760v2`, 2022-07-02; initially submitted 2016-08-31; compiled LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is" basis without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1608_08760/**/*.lean` and `README.md`) is an AI-generated adaptation translating the mathematical definitions, lemmas, propositions, and theorems of the preprint into formal Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable result in `main.tex` (Sections 1–3 of `arXiv:1608.08760v2`) is proved in Lean 4 inside `namespace Papers.arxiv_1608_08760` under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

- **Section 1 (Functional-analytic setting and damped wave realization, Remark 1.2)**: Gelfand triple $V \hookrightarrow H \hookrightarrow V'$, class $(J) = W^{2,1}_{\mathrm{loc}}(\mathbb{R}^+, H) \cap W^{1,1}_{\mathrm{loc}}(\mathbb{R}^+, V)$, damping assumptions, semi-coercivity, $C^1$ convex potential $\Phi(v) = \frac{1}{2} a(v,v) + F(v)$, energy functional $\mathcal{E}(t)$, standalone interpolation predicates `HasInterpolationP` and `HasHolderInterpolation`, and the concrete damped nonlinear wave realization on $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ (Remark 1.2, including 1D and 3D cubic unit-ball instantiations). (Remark 1.1 in `main.tex` discusses the $\gamma(t) = K/t$ limit case $(E_1)$ as background context.)
- **Section 2 (Preliminary results)**: Proposition 2.1 for $\nu \in [0, 1 + \alpha)$ (including the $\nu = 0$ boundary case), Lemma 2.1 (continuous-time Opial's lemma), Lemma 2.2 on exponential tail-kernel integrability, Proposition 2.2 on weak convergence, and Lemma 2.3 on the unconditional Gelfand-triple interpolation inequality $|v| \le \|v\|_{V'}^{1/2} \|v\|_V^{1/2}$.
- **Section 3 (Main convergence theorems)**:
  - **Theorem 1.1**: weak convergence in $V$ to $\arg\min \Phi$ and $\mathcal{E}(t) = o(t^{-2\alpha})$ when $(1 + t)^\alpha g \in L^1([0, \infty); H)$ and $u \in L^\infty([0, \infty); H)$.
  - **Theorem 1.2**: boundedness $u \in L^\infty([0, \infty); H)$, weak convergence in $V$, and $\mathcal{E}(t) = o(t^{-2\alpha})$ when $(1 + t)^\alpha g \in L^1([0, \infty); H)$ and $(1 + t)^{3\alpha} |g|^2 \in L^1([0, \infty))$.
  - **Theorem 1.3**: strong convergence in $V$ when $\Phi$ is even, $(1 + t)^\alpha g \in L^1([0, \infty); H)$, and $(1 + t)^{2\alpha + 1} |g|^2 \in L^1([0, \infty))$.
  - **Theorem 1.4**: strong convergence in $V$ when the strong interior of $\arg\min \Phi$ in $V$ is nonempty, $(1 + t)^\alpha g \in L^1([0, \infty); H)$, and $u \in L^\infty([0, \infty); H)$ (proved unconditionally via Lemma 2.3).
- **Joint intended-domain realization**: explicit dynamic trajectory in the infinite-dimensional Hilbert space $L^2((0, 1))$ simultaneously satisfying all hypotheses and conclusions of Theorems 1.1–1.4.

## Section-to-Module Mapping

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1: Class $(J)$, damping, $\Phi$, $\mathcal{E}$, standalone $(P)$/$(p_1)$ | `Defs.lean` | `IsLocallyW11On`, `IsEnergySolutionClass`, `IsDamping`, `IsSemiCoercive`, `IsConvexPotential`, `IsDampedHyperbolicSol`, `energyFn`, `HasInterpolationP`, `HasHolderInterpolation.toHasInterpolationP` |
| §1 (Remark 1.2): Damped wave equation on $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ | `DampedWave.lean` | `dirichletLaplacianOp`, `isSemiCoercive_dirichletLaplacianOp`, `norm_w1p0_valueL_le_rpow_half`, `nemytskiiL2`, `nemytskiiPotential`, `isConvexPotential_nemytskii`, `cubicWaveUnitBall1D_instantiation`, `cubicWaveUnitBall3D_instantiation` |
| §2: Coercivity bridges, identities $(\text{He})$/$(\text{H})$, global bounds | `EnergyBounds.lean` | `bddAbove_norm_of_bddAbove_potential`, `tendsto_of_tendsto_embed_of_tendsto_potential`, `IsDampedHyperbolicSol.isLocallyW11On_energyFn`, `IsDampedHyperbolicSol.bddAbove_energyFn` |
| §2: Proposition 2.1 ($\nu = 0$ case) | `EnergyDecayZero.lean` | `energy_decay_and_dissipation_zero` |
| §2: Proposition 2.1 ($\nu \in [0, 1 + \alpha)$) | `EnergyDecay.lean` | `energy_decay_and_dissipation` |
| §2: Lemma 2.1 & Lemma 2.3 (Opial's lemma & Gelfand interpolation) | `PaperLib.Analysis.ODE.ContinuousOpial` | `ODE.exists_mem_tendsto_toWeakSpace_of_opial`, `ODE.exists_mem_tendsto_toWeakSpace_of_opial_ge`, `ContinuousLinearMap.norm_le_sqrt_gelfandDual_mul_norm`, `ContinuousLinearMap.norm_le_inv_mul_gelfandDual_add_mul_norm` |
| §2: Lemma 2.2 & Proposition 2.2 | `WeakConvergence.lean` | `dampedKernel_integrableOn`, `exists_tendsto_norm_embed_sub_of_mem_argMinSet`, `bddAbove_norm_embed_of_dissipation`, `weak_tendsto_of_dissipation` |
| §3: Damped variation & tail-integral helpers | `DampedEstimates.lean` | `tendsto_potential_of_tendsto_rpow_energyFn`, `strong_embed_eq_of_weak_tendsto`, `tail_integral_w11`, `integrableOn_damped_variation_of_rpow_bound` |
| §1 & §3: Theorems 1.1–1.4 | `MainTheorems.lean` | `weak_tendsto_and_energy_decay_of_bddAbove`, `bdd_and_weak_tendsto_and_energy_decay_of_integrable`, `tendsto_of_even_potential`, `tendsto_of_nonempty_interior_argMinSet` |
| Joint intended-domain witness ($L^2((0, 1))$) | `Examples.lean` | `mainTheorems_joint_witness` |

## Formalization Notes

- **Boundary case $\nu = 0$ in Proposition 2.1 (`EnergyDecayZero.lean`, `EnergyDecay.lean`)**: The manuscript's proof of Proposition 2.1 multiplies and divides by $\nu$ (degenerating at $\nu = 0$), even though the stated conclusion holds for $\nu = 0$ as well. The formalization preserves the full stated interval $\nu \in [0, 1 + \alpha)$ via `energy_decay_and_dissipation_zero` (`EnergyDecayZero.lean`) at $\nu = 0$ and `energy_decay_and_dissipation` (`EnergyDecay.lean`) over $[0, 1 + \alpha)$.
- **Ambient dimension $N \ge 1$ in Remark 1.2 (`DampedWave.lean`)**: The Sobolev, Poincaré, and Nemytskii estimates (`exists_coercive_dirichletLaplacianOp_of_isBounded`, `memLp_value_max_two_two_mul`, `continuous_nemytskiiL2`, `argMinSet_potential_nemytskii_eq_singleton_zero`) make the standing geometric condition `[NeZero N]` ($N \ge 1$) explicit for $\Omega \subseteq \mathbb{R}^N$.
- **Injectivity of the Gelfand embedding (`WeakConvergence.lean`, `MainTheorems.lean`)**: While Section 1 states $V \hookrightarrow H$ with dense range, the proofs of Proposition 2.2 and Theorems 1.1–1.4 require only `Function.Injective ι`. The abstract convergence theorems therefore assume only injectivity of `ι : V →L[ℝ] H`, while `w1p0_valueL_denseRange` (`DampedWave.lean`) verifies density for $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$.
- **Standalone interpolation predicates (`Defs.lean`, `DampedWave.lean`)**: Theorem 1.4 (`tendsto_of_nonempty_interior_argMinSet`) is proved unconditionally using Lemma 2.3 (`ContinuousLinearMap.norm_le_inv_mul_gelfandDual_add_mul_norm`). The standalone Young and Hölder interpolation predicates `HasInterpolationP` and `HasHolderInterpolation` remain available in `Defs.lean` and `DampedWave.lean` (`hasHolderInterpolation_w1p0_half`, `hasInterpolationP_w1p0`) for independent use.
