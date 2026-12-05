# Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two

Formalization in Lean 4 of **A. V. Nazarenko and Yu. A. Kulinich**, *"Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two"*, *Hadronic J.* 39 (2), 2016 (`arXiv:1608.05340v1`), from `RieSurfKin.tex`.

## Source & Attribution

- **Title**: *Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two*
- **Author(s)**: A. V. Nazarenko, Yu. A. Kulinich
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1608.05340 (`arXiv:1608.05340v1`); Hadronic J. 39 (2), 2016 (publication date 2016-08-18)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

- **Axiom status**: Verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only; no external axiomatized theorems or conjectures are used.
- **Mathematical scope**: Every mathematical definition, geometric construction, algebraic identity, analytic continuation, asymptotic bound, differential-form calculation, Lie algebra relation, discrete-series operator computation, and dynamical theorem in Sections 2–4, Appendices A–B, and the mathematical content of Figures 1–4 of `RieSurfKin.tex` (`arXiv:1608.05340v1`) is formalized inside `namespace Papers.arxiv_1608_05340` using canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`Complex.UnitDisc`, `TauCeti.PoincareDisc`, `UpperHalfPlane`, `TauCeti.UpperHalfPlane.CompactConvexPolygon`, `TauCeti.SmoothTwoForm`, `TauCeti.Polylog.polylog`, `lp`, `LieSubalgebra`, `Diffeomorph`).
- **Source repairs**: Six local statement discrepancies in `RieSurfKin.tex` (covering the sheet sign on Fenchel–Nielsen twist $\tau_{1,2}$, a missing factor $T$ in the orbital $\tilde\alpha(T,\varphi)$ formula, the Weil–Petersson versus Darboux Poisson-bracket normalization, the sheet sign on boost angle $\Phi(\tau)$, an exponent typo in the fourth $\operatorname{arccosh}$ asymptotic term, and convergence of the uncontinued dilogarithm series) are repaired sharply in the section modules and accompanied by concrete counterexample theorems under standard Lean axioms in [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_1608_05340/ErrataCounterexamples.lean).
- **Narrative and numerical plots**: Section 1 (*Introduction*), Section 5 (*Conclusions*), and the numerical plot comparison noted in Figure 2 (right panel, *"Solid curve is computed numerically"*) contain informal motivation and numerical plotting remarks; the formal mathematical content—including the analytic approximation $A_{\mathrm{WP}}^{(0)}(P)$, its asymptotic convergence $A_{\mathrm{WP}}(P) - A_{\mathrm{WP}}^{(0)}(P) \to 0$ as $P \to \infty$, and the concrete witness trajectories of Figures 1–4—is fully proved.

## Module Architecture

| Module | Paper Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1608_05340/Defs.lean) | §2, §3.2 (`RieSurfKin.tex:104-182, 311-338, 382-388`) | `admissibleSet`, `AdmissibleParam` (with `.dual`), `bParam`, `betaAngle`, `TPlus`, `TMinus`, `perimVal`, `tanhPerim`, `sheetSign`, `aReg`, `alphaReg`, `TReg`, `PReg`, `xMinus`, `xPlus`, `fFunc`, `wpDensity`, `SU11`, `SU11.sl2RealEquivSU11`, `SU11.isometry_poincareDisc` |
| [`OctagonGeometry.lean`](Papers/arxiv_1608_05340/OctagonGeometry.lean) | §2 (`RieSurfKin.tex:104-186`) | `V`, `RPlus`, `RMinus`, `phiPlus`, `phiMinus`, `phiPlus_lt_alpha_lt_phiMinus`, `circleCenter`, `norm_circleCenter_sq`, `dist_V_add_two`, `dist_V_opposite_side` |
| [`OctagonPolygon.lean`](Papers/arxiv_1608_05340/OctagonPolygon.lean) | §2, §3.2 (`RieSurfKin.tex:104-186, 311-313`) | `exists_poincareGeodesic_side`, `vertexH`, `dist_vertexH_eq_two_mul_dist_poincare`, `octagonH : CompactConvexPolygon 8`, `octagonH_dist_add_two`, `octagonH_dist_opposite_side`, `sum_dist_octagonH_vertex_eq_perimVal` |
| [`OctagonAngles.lean`](Papers/arxiv_1608_05340/OctagonAngles.lean) | §2 (`RieSurfKin.tex:146-170`) | `octagonH_interiorAngle_even`, `octagonH_interiorAngle_odd`, `sum_octagonH_interiorAngle`, `volume_octagonH_carrier`, `area_octagonH_carrier`, regular octagon `(aReg, alphaReg)` identities |
| [`FuchsianGroup.lean`](Papers/arxiv_1608_05340/FuchsianGroup.lean) | §2 (`RieSurfKin.tex:183-270`) | Explicit `g0..g3`, `fuchsianRelator`, `sidePairing`, Poincaré polygon theorem (`locallyFinite_fuchsianGroup`, `disjoint_interior_fuchsianGroup`, `iUnion_smul_octagonH_eq_univ`, `fuchsianPresentationEquivGroup`, `carrierQuotientHomeomorph`, `stabilizer_fuchsianGroup_eq_bot`, `eulerChar_quotient_surface`), geodesic axes & `MarkingEquiv` invariants |
| [`WeilPetersson.lean`](Papers/arxiv_1608_05340/WeilPetersson.lean) | §3.1 (`RieSurfKin.tex:251-304`) | `admissibleOpens`, Fenchel–Nielsen `fnLength12`, `fnLength3`, `fnTwist12Corr` (repaired sheet sign) & `fnTwist3`, `dehnTwistAngle`, `wpTwoForm` (`wpTwoForm_isSymplectic`), `fnPullbackTwoForm_eq_wpTwoForm`, `dualDiffeomorph` invariance |
| [`IsoperimetricOrbits.lean`](Papers/arxiv_1608_05340/IsoperimetricOrbits.lean) | §3.2 (`RieSurfKin.tex:306-394`) | `perimVal_ge_PReg`, `aMinus`/`aPlus`, `orbitA`, `orbitTildeAlphaCorr`/`orbitAlphaCorr` (repaired factor `T`), `perimVal_orbit`, `orbit_foliation_existsUnique`, `artanh_abs_tan_div_eq_arcosh_fFunc`, `areaWP`, `areaWP_pos`, `areaWP_eq_setIntegral_wpDensity` |
| [`CanonicalVariables.lean`](Papers/arxiv_1608_05340/CanonicalVariables.lean) | §3.3 (`RieSurfKin.tex:396-463`) | Elliptic coordinate `QVar`, `QPlus`, `QPlus_eq_complete`, `hasDerivAt_areaWP` (`dA_WP/dP = 2 Q_+`), `actionJ`, `actionJNorm`, `anglePhi`, `hasDerivAt_actionJ`, `strictMonoOn_actionJ`, `anglePhi_mem_Icc` |
| [`CanonicalSymplectic.lean`](Papers/arxiv_1608_05340/CanonicalSymplectic.lean) | §3.3 (`RieSurfKin.tex:416-447`) | Off-axis submanifold `admissibleOffAxisOpens`, `sheetSignFun_smul_dQ_wedge_dP_eq_wpTwoFormOffAxis`, `two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis`, loop integrals `orbit_loop_integral_anglePhi_rev`, `orbit_loop_integral_eps_dQ_rev`, `canonicalTwoFormOffAxis`, Poisson-bracket normalization (Note 3) |
| [`PolylogAsymptotics.lean`](Papers/arxiv_1608_05340/PolylogAsymptotics.lean) | §3.2 & App. A (`RieSurfKin.tex:390-392, 676-715`) | Four-term `arcoshApprox4` & `abs_arcosh_sub_arcoshApprox4_le`, `dilogC` continuation (`dilogC_hasSum`, `not_summable_dilogSeries_T_term`), `FAsympC`/`FAsymp`, `hasDerivAt_FAsymp`, `areaWPLogApprox_eq_integral`, `tendsto_areaWP_sub_areaWPLogApprox` |
| [`DiscreteSeriesQuantization.lean`](Papers/arxiv_1608_05340/DiscreteSeriesQuantization.lean) | §3.3, §4 & App. B (`RieSurfKin.tex:455-462, 484-512, 615-631, 717-732`) | Positive discrete series on `ℓ²(ℕ, ℂ)` (`J0Op`, `JPlusOp`, `JMinusOp`, `casimirOp`, `isSl2Triple_discreteSeries`, `submodule_eq_bot_or_top_of_invariant`), minimal spin `j = 1/2` spectrum `areaWPOp_half_ket` (`4π(n + 1/2)`) & `areaWPOp_half_spectral_lower_bound` |
| [`RelativisticKinematics.lean`](Papers/arxiv_1608_05340/RelativisticKinematics.lean) | §4 (`RieSurfKin.tex:465-494, 550-557`) | `darbouxTwoFormOffAxis` (`{J, Φ} = 1`), `jPlus`/`jMinus`, `wittGen`, `boostHamiltonian`, `su(1,1)` & Witt Poisson brackets, `su11LieSubalgebra`, `discreteSeries_bracket_match` |
| [`SU11Canonicality.lean`](Papers/arxiv_1608_05340/SU11Canonicality.lean) | §4 (`RieSurfKin.tex:495-512`) | `observableMatrix`, `su11ActionMatrix` (`ℳ ↦ U ℳ U†`), Casimir conservation, `hyperboloidAreaForm_isSymplectic`, `mpullback_su11HyperboloidMap_hyperboloidAreaForm`, `offAxisCasimirOpen`, `exists_local_su11_lift_mpullback` |
| [`BoostTrajectory.lean`](Papers/arxiv_1608_05340/BoostTrajectory.lean) | §4 (`RieSurfKin.tex:515-575`, Figs. 3a–3b) | Lorentz boost subgroup `boostSU11`, `boostJ`, `boostX`, `boostPhiCorr` (signed `ε`), Hamilton ODEs (`hasDerivAt_boost_at_zero_eq_poissonBracket`), `boostHamiltonian_conserved`, bounce `(bounceTau, bounceJ, bouncePhi)`, inflection & `τ → ±∞` limits |
| [`AsymptoticGrowth.lean`](Papers/arxiv_1608_05340/AsymptoticGrowth.lean) | §3.2–3.3 (`RieSurfKin.tex:291-300, 330-462`) | `T → 1⁻` endpoint limits, uniform `QVarTrig` bounds, `ℤ₂` complement `QVar_dual_add_QVar`, `anglePhi_dual`, linear/quadratic growth (`tendsto_QPlus_tanhPerim_atTop`, `tendsto_actionJ_atTop`, `tendsto_areaWP_atTop`, `tendsto_QPlus_div_actionJ_atTop`) |
| [`GlobalActionAngle.lean`](Papers/arxiv_1608_05340/GlobalActionAngle.lean) | §3.3 & §4 (`RieSurfKin.tex:448-453, 607-613`, Fig. 4) | Global symplectic diffeomorphism `actionAngleDiffeomorph` (`𝒜 \ {α̃ = 0} ≃ (0, ∞) × ((-π, π) \ {0})`), off-axis `dualOffAxisDiffeomorph` and `sheetReflectionOffAxisDiffeomorph` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_1608_05340/ErrataCounterexamples.lean) | All 6 source discrepancies (`RieSurfKin.tex:268, 345-347, 438-439, 540, 681-682, 713`) | Concrete intended-domain witnesses (`negSheetParam`, `posSheetParam`, `negSheetOffAxis`, `posSheetOffAxis`) and formal disproofs under standard Lean axioms for Formalization Notes 1–6 |
| [`ParameterSpaceTrajectories.lean`](Papers/arxiv_1608_05340/ParameterSpaceTrajectories.lean) | §4 (`RieSurfKin.tex:577-631`, Fig. 4) | Global flow `boostParamTraj` & `boostSymplFlow`, `mpullback_boostSymplFlow_wpTwoForm`, `dual`/`sheetReflection` equivariance, `(1/√2, π/4)` & `(1, π/4)` limits, `fig4_paired_trajectories_summary`, `classical_vs_quantum_area_gap` |

## Building & Checking

```bash
lake build --no-ansi -q
```

## Formalization Notes

All six discrepancies listed below concern local formula omissions, normalization/orientation conventions, a series-exponent typo, or domain-of-convergence boundaries in `RieSurfKin.tex` (`arXiv:1608.05340v1`; A. V. Nazarenko & Yu. A. Kulinich, *Hadronic J.* 39 (2), 2016). Each discrepancy admits a sharp repair under all standing hypotheses of the paper, and every counterexample and repaired theorem is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1608_05340`.

---

### 1. Missing Sheet Sign in Fenchel–Nielsen Twist $\tau_{1,2}$

- **Source location**: `RieSurfKin.tex:268`, eq. (11) (Section 3.1, *Symplectic Two-Form*).
- **Compiled statement**:
  $$\tau_{1,2} = \operatorname{arccosh}\!\left[\frac{2a^2 - 1}{a^2(1 - b^2)} - 1\right].$$
- **Discrepancy**: Because real $\operatorname{arccosh}$ takes values in $[0, \infty)$, this expression equals $|\tau_{1,2}|$ (`fnTwist12Raw`) and omits the sheet sign $\varepsilon = \operatorname{sgn}(\tilde\alpha)$ (`sheetSign α`, defined later in eq. (16), `RieSurfKin.tex:322-327`). For $\tilde\alpha < 0$, the omitted sign reflects $\tau_{1,2}$ (`fnTwist12Raw_eq_neg_fnTwist12Corr_of_neg`), reversing the sign of $\frac{1}{2}\sum_{k=1}^3 \mathrm{d}\ell_k \wedge \mathrm{d}\tau_k$ to $-\omega_{\mathrm{WP}}$ (`fnLength12_wedge_fnTwist12Raw_of_neg` in [`WeilPetersson.lean`](Papers/arxiv_1608_05340/WeilPetersson.lean)), and leaving `fnTwist12Raw` non-differentiable across $\tilde\alpha = 0$.
- **Counterexample witness**: At `negSheetParam = (4/5, π/6)` $\in \mathcal{A}$ (`negSheet_mem_admissibleSet`, $\tilde\alpha = -\pi/12 < 0$),
  `Papers.arxiv_1608_05340.erratum1_negSheet_wedge_raw` proves
  $$\bigl(\mathrm{d}\ell_{1,2} \wedge \mathrm{d}\tau_{1,2}^{\mathrm{raw}}\bigr)_{(4/5,\,\pi/6)}((1,0),(0,1)) = -\rho_{\mathrm{WP}}(4/5,\pi/6) \neq \rho_{\mathrm{WP}}(4/5,\pi/6).$$
- **Repair**: [`WeilPetersson.lean`](Papers/arxiv_1608_05340/WeilPetersson.lean) defines `fnTwist12Corr a α = sheetSign α * arcosh(...)`, proves `fnTwist12Corr_eq_arsinh : fnTwist12Corr p.a p.α = Real.arsinh (2 * Real.cos p.αt * Real.sin p.αt * Real.sqrt (2 * p.a ^ 2 - 1) / (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1))`, establishes global smoothness on `admissibleOpens` via `fnTwistFun` (`contDiffAt_fnTwist12Corr`) and `hasDerivAt_fnTwist12Corr_alpha`, and yields `(1/2) ∑ dℓ_k ∧ dτ_k = ω_WP` globally (`fnPullbackTwoForm_eq_wpTwoForm`).

---

### 2. Omitted Factor $T$ in Isoperimetric Orbit $\tilde\alpha(T, \varphi)$

- **Source location**: `RieSurfKin.tex:345-347`, eq. (19) (Section 3.2, *Isoperimetric Orbits*).
- **Compiled statement**:
  $$\tilde\alpha(T, \varphi) = \arctan\!\frac{\sqrt{2}\sqrt{(2 + T^2)^2 - 8}\sin\varphi}{2\sqrt{3T^2 - 2 - \cos\varphi\sqrt{(2 + T^2)^2 - 8}}}.$$
- **Discrepancy**: The numerator omits the factor $T = \tanh(P/16)$ (`orbitTildeAlphaRaw`, `orbitAlphaRaw` in [`ErrataCounterexamples.lean`](Papers/arxiv_1608_05340/ErrataCounterexamples.lean)). Comparing with the exact perimeter constraint $\tan^2\tilde\alpha = T^2\bigl((2 + T^2)x - 2x^2 - 1\bigr)/(T^2 - x)$ (`tan_sq_αt_eq` in [`IsoperimetricOrbits.lean`](Papers/arxiv_1608_05340/IsoperimetricOrbits.lean)), omitting $T$ inflates $\tan^2\tilde\alpha$ by $T^{-2}$ (`tan_sq_orbitTildeAlphaRaw`), so whenever $T \in (T_{\mathrm{reg}}, 1)$, $\sin\varphi \neq 0$, and $(a(T,\varphi), \alpha_{\mathrm{raw}}(T,\varphi)) \in \mathcal{A}$, the perimeter strictly exceeds $16\operatorname{artanh} T = P$ (`perimVal_orbitAlphaRaw_gt_of_sin_ne_zero`).
- **Counterexample witness**: At $T = 19/20 \in (T_{\mathrm{reg}}, 1)$ and $\varphi = \pi/2$,
  `Papers.arxiv_1608_05340.orbitAlphaRaw_mem_admissibleSet_witness` places $(a(19/20,\pi/2), \alpha_{\mathrm{raw}}(19/20,\pi/2))$ inside $\mathcal{A}$, and
  `Papers.arxiv_1608_05340.perimVal_orbitAlphaRaw_ne_witness` proves
  `perimVal (orbitA (19 / 20) (π / 2)) (orbitAlphaRaw (19 / 20) (π / 2)) ≠ 16 * artanh (19 / 20)`.
- **Repair**: [`IsoperimetricOrbits.lean`](Papers/arxiv_1608_05340/IsoperimetricOrbits.lean) defines `orbitTildeAlphaCorr` and `orbitAlphaCorr` with numerator factor $T$, proving `(orbitA T φ, orbitAlphaCorr T φ) ∈ admissibleSet` (`orbit_mem_admissibleSet`), exact constant perimeter (`perimVal_orbit`), and dense unique foliation of $\mathcal{A} \setminus \{(a_{\mathrm{reg}}, \alpha_{\mathrm{reg}})\}$ (`orbit_foliation_existsUnique`).

---

### 3. Weil–Petersson vs. Canonical Darboux Poisson Bracket Normalization

- **Source location**: `RieSurfKin.tex:438-439` (inline prose following eq. (26)) and `RieSurfKin.tex:486-489`, eq. (31) (Section 3.3 & Section 4).
- **Compiled statement**: With $J = A_{\mathrm{WP}}/(4\pi)$ (eq. (26), `RieSurfKin.tex:434-436`) and $\omega_{\mathrm{WP}} = 2\,\mathrm{d}\Phi \wedge \mathrm{d}J$, the inline prose at `RieSurfKin.tex:438-439` states $\{J, \Phi\}_{\mathrm{WP}} = 1$, and eq. (31) (`RieSurfKin.tex:486-489`) states $\{J_+, J_-\}_{\mathrm{WP}} = 2\mathrm{i} J_0$, $\{J_\pm, J_0\}_{\mathrm{WP}} = \pm\mathrm{i} J_\pm$.
- **Discrepancy**: With $\omega_{\mathrm{WP}} = 2\,\mathrm{d}\Phi \wedge \mathrm{d}J$ (`two_smul_dPhi_wedge_dJ_eq_wpTwoFormOffAxis`), the symplectic Poisson bracket induced by $\omega_{\mathrm{WP}}$ itself satisfies
  $$\{\Phi, J\}_{\omega_{\mathrm{WP}}} = \frac{1}{2}, \qquad \{J, \Phi\}_{\omega_{\mathrm{WP}}} = -\frac{1}{2}, \qquad |\{J, \Phi\}_{\omega_{\mathrm{WP}}}| = \frac{1}{2} \neq 1$$
  (`wpTwoFormOffAxis_poissonBracket_Phi_J`, `wpTwoFormOffAxis_poissonBracket_J_Phi_ne_one` in [`CanonicalSymplectic.lean`](Papers/arxiv_1608_05340/CanonicalSymplectic.lean)), and hence
  $$\{J_+, J_-\}_{\omega_{\mathrm{WP}}} = -\mathrm{i} J_0 \neq 2\mathrm{i} J_0$$
  (`wpTwoFormOffAxis_poissonBracket_jPlus_jMinus` in [`RelativisticKinematics.lean`](Papers/arxiv_1608_05340/RelativisticKinematics.lean)). Thus obtaining the inline bracket $\{J, \Phi\}_{\mathrm{WP}} = 1$ (`RieSurfKin.tex:439`), eq. (31) (`RieSurfKin.tex:486-489`), and Hamilton's equations (36)–(37) (`RieSurfKin.tex:549-552`) requires both rescaling away the factor of $2$ (via $\omega_{\mathrm{can}} = \frac{1}{2}\omega_{\mathrm{WP}} = \mathrm{d}\Phi \wedge \mathrm{d}J$ or the normalized action $J_{\mathrm{norm}} = 2J = A_{\mathrm{WP}}/(2\pi)$) and choosing the Darboux orientation $\omega_{\mathrm{D}} = \mathrm{d}J \wedge \mathrm{d}\Phi = -\frac{1}{2}\omega_{\mathrm{WP}}$ (`darbouxTwoFormOffAxis`) so that $\{J, \Phi\}_{\omega_{\mathrm{D}}} = +1$.
- **Counterexample witnesses**: On both sheets of $\mathcal{A} \setminus \{\tilde\alpha = 0\}$, at `posSheetOffAxis = (4/5, π/3)` and `negSheetOffAxis = (4/5, π/6)`,
  `Papers.arxiv_1608_05340.erratum3_posSheet_poissonBracket` and
  `Papers.arxiv_1608_05340.erratum3_negSheet_poissonBracket` prove
  `wpTwoFormOffAxis.poissonBracket JForm PhiForm = -(1 / 2)` (with absolute value `≠ 1`).
- **Repair**: [`CanonicalSymplectic.lean`](Papers/arxiv_1608_05340/CanonicalSymplectic.lean) proves `{Φ, J_norm}_{ω_WP} = 1` (`wpTwoFormOffAxis_poissonBracket_Phi_JNorm`) and `{Φ, J}_{can} = 1` for `canonicalTwoFormOffAxis = dPhi ∧ dJ`, while [`RelativisticKinematics.lean`](Papers/arxiv_1608_05340/RelativisticKinematics.lean) uses `darbouxTwoFormOffAxis = dJ ∧ dPhi = -canonicalTwoFormOffAxis`, proving `{J, Φ}_{darboux} = 1` (`darbouxTwoFormOffAxis_poissonBracket_J_Phi`), `{J_+, J_-}_{darboux} = 2i J_0` (`darbouxTwoFormOffAxis_poissonBracket_jPlus_jMinus`), `{J_±, J_0}_{darboux} = ±i J_±`, and exact compatibility with Hamilton's equations (36)–(37) (`RieSurfKin.tex:549-552`).

---

### 4. Missing Sheet Sign $\varepsilon$ in Boost Angle Trajectory $\Phi(\tau)$

- **Source location**: `RieSurfKin.tex:539-541`, eq. (35) (Section 4, *Relativistic Kinematics*).
- **Compiled statement**:
  $$\Phi(\tau) = \arccos\!\frac{\breve{J}\sinh\tau + \sqrt{\breve{J}^2 - C}\cosh\tau\cos\breve{\Phi}}{\sqrt{J^2(\tau) - C}}.$$
- **Discrepancy**: Because real $\arccos$ maps $[-1, 1]$ into $[0, \pi]$, the right-hand side (`boostPhiRaw`) always lies in $(0, \pi)$ along any off-axis boost trajectory. On the $\varepsilon = -1$ sheet ($\tilde\alpha < 0$, where $\breve{\Phi} \in (-\pi, 0)$ by eq. (28), `RieSurfKin.tex:450-453`), `boostPhiRaw` returns $-\Phi(\tau)$ instead of $\Phi(\tau)$: it gives $-\breve{\Phi} \neq \breve{\Phi}$ at $\tau = 0$, $+\pi/2 \neq -\pi/2$ at the bounce $\tau_{\mathrm{b}}$ (contrary to eq. (39), `RieSurfKin.tex:574`, $\Phi_{\mathrm{b}} = \varepsilon\pi/2$), reverses the sign of the Hamiltonian $H = \sqrt{J^2 - C}\sin\Phi$, and reverses $\partial_\tau \Phi$ everywhere, violating Hamilton's equation $\partial_\tau \Phi = \{\Phi, H\}$.
- **Counterexample witness**: At the negative-sheet witness `negSheetOffAxis = (4/5, π/6)` ($C = 0$, $\breve{\Phi} \in (-\pi, 0)$), [`ErrataCounterexamples.lean`](Papers/arxiv_1608_05340/ErrataCounterexamples.lean) proves:
  - `Papers.arxiv_1608_05340.erratum4_negSheet_boostPhiRaw_pos`: `0 < boostPhiRaw 0 ... τ` and `boostPhiRaw ≠ boostPhiCorr (-1)` for all $\tau \in \mathbb{R}$;
  - `Papers.arxiv_1608_05340.erratum4_negSheet_initial_and_bounce`: `boostPhiRaw` fails both initial data at $\tau = 0$ and $\Phi_{\mathrm{b}} = -\pi/2$ at $\tau_{\mathrm{b}}$;
  - `Papers.arxiv_1608_05340.erratum4_negSheet_hamiltonian_sign`: `boostPhiRaw` negates `boostHamiltonian 0 negSheetOffAxis`;
  - `Papers.arxiv_1608_05340.erratum4_negSheet_deriv_reversal`: `boostPhiRaw` is strictly decreasing with negated derivative everywhere and fails `deriv ... 0 = darbouxTwoFormOffAxis.poissonBracket PhiForm (boostHamiltonian 0) negSheetOffAxis`.
- **Repair**: [`BoostTrajectory.lean`](Papers/arxiv_1608_05340/BoostTrajectory.lean) defines `boostPhiCorr ε C J₀ Φ₀ τ = ε * arccos(...)` using $\varepsilon = \mathrm{sheetSign}\,\alpha_0 \in \{1, -1\}$, matching $\breve{\Phi}$ at $\tau = 0$ (`boostPhiCorr_zero`), $\varepsilon\pi/2$ at $\tau_{\mathrm{b}}$ (`boostPhiCorr_bounceTau`), Hamiltonian conservation (`boostHamiltonian_conserved`), and Hamilton's ODE (`hasDerivAt_boost_at_zero_eq_poissonBracket`).

---

### 5. Exponent Typo ($z^4$ for $z^6$) in Asymptotic Expansion of $\operatorname{arccosh} z$

- **Source location**: `RieSurfKin.tex:680-683`, eq. (42) (Appendix A, *Weil–Petersson Area Estimation*).
- **Compiled statement**:
  $$\operatorname{arccosh} z = \ln(2z) - \frac{1}{2 \cdot 2 z^2} - \frac{1 \cdot 3}{2 \cdot 4 \cdot 4 z^4} - \frac{1 \cdot 3 \cdot 5}{2 \cdot 4 \cdot 6 \cdot 6 z^4} - \dots$$
- **Discrepancy**: The fourth term repeats $z^4$ in its denominator instead of $z^6$ (`arcoshApprox4SourceRaw`). For $z \ge 2$, the error $|{\operatorname{arcosh} z - \mathrm{arcoshApprox4SourceRaw}\,z}|$ is bounded below by $1/(32 z^4)$ (`arcoshApprox4SourceRaw_err_lower` in [`PolylogAsymptotics.lean`](Papers/arxiv_1608_05340/PolylogAsymptotics.lean)), rather than decaying as $O(z^{-8})$.
- **Counterexample witness**: At $z = 2$,
  `Papers.arxiv_1608_05340.erratum5_arcoshApprox4SourceRaw_two_err` proves
  `1 / 512 ≤ |Real.arcosh 2 - arcoshApprox4SourceRaw 2|` and `arcoshApprox4SourceRaw 2 ≠ Real.arcosh 2`.
- **Repair**: `arcoshApprox4` in [`PolylogAsymptotics.lean`](Papers/arxiv_1608_05340/PolylogAsymptotics.lean) uses the correct exponent $z^6$ in the fourth term and satisfies the sharp bound `|Real.arcosh z - arcoshApprox4 z| ≤ 5 / (96 * z ^ 8)` (`abs_arcosh_sub_arcoshApprox4_le`).

---

### 6. Domain of Convergence of the Appendix A Dilogarithm Series

- **Source location**: `RieSurfKin.tex:712-714`, eq. (45), and `RieSurfKin.tex:693-708`, eq. (44) (Appendix A, *Weil–Petersson Area Estimation*).
- **Compiled statement**:
  $$\operatorname{dilog} z = \sum_{p=1}^{\infty} \frac{(1 - z)^p}{p^2}.$$
- **Discrepancy**: The power series in eq. (45) (`RieSurfKin.tex:712-714`) converges only for $|1 - z| \le 1$, whereas $F(T, \xi)$ in eq. (44) (`RieSurfKin.tex:693-708`) is evaluated on $T \in (T_{\mathrm{reg}}, 1)$ and $\xi \in (0, \sqrt{2T^2 - 1})$ at negative real arguments with $|1 - z| > 1$ (including the $T$-dependent arguments $(T + \xi)/(T - 1) < 0$, $(T - \xi)/(T - 1) < 0$, $(\sqrt{2T^2 - 1} + \xi)/(\sqrt{2T^2 - 1} - 1) < 0$, and $(\sqrt{2T^2 - 1} - \xi)/(\sqrt{2T^2 - 1} - 1) < 0$), where the series diverges (`not_summable_dilogSeries_of_one_lt_norm` and `not_summable_dilogSeries_T_term` in [`PolylogAsymptotics.lean`](Papers/arxiv_1608_05340/PolylogAsymptotics.lean)).
- **Counterexample witness**: At $T = 19/20 \in (T_{\mathrm{reg}}, 1)$ and $\xi = 1/2 \in (0, \sqrt{2T^2 - 1})$,
  `Papers.arxiv_1608_05340.erratum6_not_summable_dilogSeries_witness` proves `(FAsympC (19/20) (1/2)).im = 0` while the series `∑ (1 - (19/20 + 1/2)/(19/20 - 1))^(p+1) / (p+1)^2` is not summable.
- **Repair**: [`PolylogAsymptotics.lean`](Papers/arxiv_1608_05340/PolylogAsymptotics.lean) defines `dilogC z = TauCeti.Polylog.polylog 2 (1 - z)` via analytic continuation, shows it matches eq. (45) (`RieSurfKin.tex:712-714`) on the closed unit disk `‖1 - z‖ ≤ 1` (`dilogC_hasSum`), proves `(FAsympC T ξ).im = 0` (`im_FAsympC_eq_zero`), and establishes the exact antiderivative identity `hasDerivAt_FAsymp`, the integral identity `areaWPLogApprox_eq_integral`, and `A_WP(P) - A_WP^(0)(P) → 0` (`tendsto_areaWP_sub_areaWPLogApprox`).
