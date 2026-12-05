# Higher Order Mean Curvatures of SAC Half-Lightlike Submanifolds (`arXiv:1608.02516v1`)

This directory contains a Lean 4 formalization of **Fortuné Massamba and Samuel Ssekajja**, *"Higher order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact manifolds"* (`arXiv:1608.02516v1`), covering all definitions, constructions, intermediate identities, propositions, theorems, corollaries, and examples across Sections 2–5.

Every declaration in this directory lives strictly inside `namespace Papers.arxiv_1608_02516` and is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Wherever the literal wording or formulas of `arXiv:1608.02516v1` exhibit discrepancies under the paper's standing assumptions, the formalization supplies both the **sharp repaired theorem** and **compiling counterexamples/disproof theorems** on genuine half-lightlike submanifolds (recorded in [Formalization Notes](#formalization-notes)). In particular, Proposition 4.9, Theorem 4.10, and Corollary 4.11 are proved in exact general-curvature form (`prop49_exact`, `thm410_exact`) and under explicit ambient constant-curvature, $\rho = 0$, and non-degeneracy hypotheses (`thm410_spaceForm`, `cor411_spaceForm_iff`, with the vanishing $c$-coefficient case in `cor411_ode_of_meanCurvStar_pred_eq_zero`, noting that under an SSNM connection ambient constant curvature forces $c = 0$ in ambient dimension $\ge 3$), and the Section 5 integration results retain the exact SSNM Stokes boundary/divergence-defect flux.

## Source & Attribution

- **Title**: *Higher order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact manifolds*
- **Author(s)**: Fortuné Massamba, Samuel Ssekajja
- **Copyright**: Copyright © 2016 Fortuné Massamba, Samuel Ssekajja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.02516 (`arXiv:1608.02516v1`); arXiv math.DG (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [Papers/arxiv_1608_02516.lean](Papers/arxiv_1608_02516/): root module importing and re-exporting all nine submodules below.
- [Defs.lean](Papers/arxiv_1608_02516/Defs.lean): Section 2 predicates `IsReebTangent`, `IsScreenAlmostConformal`, `IsScreenAlmostHomothetic`, metric-compatible vs. semi-symmetric non-metric (SSNM) characterizations, and mutual inconsistency of Eqs. `(2.27)` and `(2.28)` under SSNM.
- [KenmotsuExamples.lean](Papers/arxiv_1608_02516/KenmotsuExamples.lean): analysis of Examples 2.1 and 4.3, Levi-Civita `(-1)`-Kenmotsu SAC cone witness `kenmotsuConeHalfLightlike`, and SSNM screen-homothetic `a = 0, φ = -1/4` helix witness `ssnmHelixHalfLightlike`.
- [NewtonTransform.lean](Papers/arxiv_1608_02516/NewtonTransform.lean): Section 3 algebraic and smooth manifold theory of `higherMeanCurv` ($S_r^*$), `normMeanCurv` ($H_r^*$), `newtonTrans` ($T_r^*$), recurrence `(3.3)`, Cayley–Hamilton vanishing, self-adjointness, trace identities `(3.14)–(3.16)`, directional derivative `(3.17)`, `IsRUmbilical`, and `IsRMaximal`.
- [NewtonScreenChange.lean](Papers/arxiv_1608_02516/NewtonScreenChange.lean): screen-change invariance of `charpoly` and `meanCurvStar`, repaired transformation of `newtonTransStar`, shifted eigenvector identity, and concrete hyperbolic-cone counterexamples `coneModel5HalfLightlike`.
- [FundamentalSAC.lean](Papers/arxiv_1608_02516/FundamentalSAC.lean): Section 4.1 operator invariants (`meanCurvShift`, `newtonTransShift`, `sacMeanCurvShift` $J_r^*$, `sacNewtonTransShift` $\mathcal{N}_r^*$), repaired Propositions 4.1–4.2, Theorem 4.4, Proposition 4.5, Corollary 4.6, Theorem 4.7, Corollary 4.8, and `tiltedCone5HalfLightlike 1` disproofs.
- [CurvatureEvolution.lean](Papers/arxiv_1608_02516/CurvatureEvolution.lean): Section 4.2 identities `(4.14)–(4.16)`, exact and constant-curvature Proposition 4.9, Theorem 4.10, Corollary 4.11, Eq. `(4.19)`, Duggal–Sahin Theorem 4.5 recovery, and literal Proposition 4.9 disproof on `ssnmHelixHalfLightlike`.
- [MinkowskiModels.lean](Papers/arxiv_1608_02516/MinkowskiModels.lean): Section 5 `IsHHalfLightlike` (Definition 5.2), sharp Proposition 5.1 characterization, cosymplectic validity, and `AdSQuadric5` counterexample `adsQuadric5CounterexampleHL`.
- [MinkowskiIntegration.lean](Papers/arxiv_1608_02516/MinkowskiIntegration.lean): Section 5 radical eigenvalue coefficient `radEigCoeff` ($S_r^{(0)}$), repaired Proposition 5.3, Theorems 5.4–5.7, Corollaries 5.8–5.9, and literal Theorem 5.5 disproofs.
- [CompactTorusModel.lean](Papers/arxiv_1608_02516/CompactTorusModel.lean): compact boundaryless `T³ ↪ T⁵` SAC $\overline{H}$-half-lightlike submanifolds (`torus3HalfLightlike`, `torus3RescaledHalfLightlike`) and nonzero SSNM Stokes-flux disproofs of Eq. `(5.16)`.

These modules build on reusable pseudo-Riemannian lightlike geometry and indefinite almost contact metric libraries in `PaperLib.Geometry.Contact.{IndefiniteAlmostContact, IndefiniteFlatKenmotsu, SplitOctonionQuadric, AdSQuadric}` and `PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.{NullSplitting, HalfLightlikeCarrier, HalfLightlikeGauss, HalfLightlikeIdentities, HalfLightlikeCurvature, HalfLightlikeDivergence}`.

## Key Formalized Results

| Source Section | Content | Main Lean Declarations (`Papers.arxiv_1608_02516.*`) |
| :--- | :--- | :--- |
| Section 2 (`(2.27)–(2.29)`) | SAC/homothetic defs, SSNM equivalences, `(2.27)` vs. `(2.28)` | `IsReebTangent`, `IsScreenAlmostConformal`, `IsScreenAlmostHomothetic`, `not_shapeN_eq_add_and_secondFFC_of_ssnm`, `secondFFC_eq_iff_sub_reebA_of_ssnm`, `inducedMetric_shapeN_symm` |
| Example 2.1 | $\mathbb{R}^9_2$ analysis & `(-1)`-Kenmotsu SAC cone | `ex21_connection_inconsistent_diag`, `ex21_connection_inconsistent_offdiag`, `ex21_frame_nonvacuity`, `ex21_eq224_radSec_inconsistent`, `kenmotsuConeHalfLightlike_witness` |
| Section 3 (`(3.1)–(3.18)`) | $S_r^*, H_r^*, T_r^*$, traces, derivative, screen change | `higherMeanCurv`, `newtonTrans`, `trace_newtonTransStar`, `trace_comp_newtonTransStar`, `trace_sq_comp_newtonTransStar`, `mvfderiv_meanCurvStar`, `meanCurvStar_changeScreen_of_ssnm`, `newtonTransStar_changeScreen_of_ssnm`, `coneModel5HalfLightlike_counterexample_ssnm` |
| Section 4.1 (Props 4.1–4.2, Ex. 4.3, Thm 4.4, Prop 4.5, Cors 4.6–4.8) | Fundamental SAC invariants & traces ($J_r^*$, $\mathcal{N}_r^*$) | `prop41_meanCurvN_one`, `prop42_meanCurvN_eq`, `ex43_shapeN_eq_zero_of_const_nullTransSec`, `ssnmHelixHalfLightlike_witness`, `thm44_newtonTransN_eq`, `prop45_trace_newtonTransN`, `prop45_trace_comp_newtonTransN`, `prop45_trace_sq_comp_newtonTransN`, `cor46_trace_sacNewtonTransShift`, `thm47_sacNewtonTransShift_one`, `thm47_sacNewtonTransShift_succ`, `cor48_trace_comp_sacNewtonTransShift`, `cor48_trace_sq_comp_sacNewtonTransShift`, `prop41_literal_disproof`, `prop42_literal_disproof`, `prop45c_literal_disproof`, `cor48b_literal_disproof` |
| Section 4.2 (Prop 4.9, Thm 4.10, Cor 4.11, `(4.19)`) | Weingarten divergence, radical evolution, Duggal–Sahin Thm 4.5 | `eq411_inducedMetric_divEndoInduced_newtonTransN`, `eq413_covDeriv_shapeN_swap_of_ssnm`, `prop49_exact`, `prop49_literal_disproof`, `thm410_exact`, `thm410_spaceForm`, `cor411_spaceForm_iff`, `cor411_spaceForm_iff_one`, `cor411_ode_of_meanCurvStar_pred_eq_zero`, `eq419_eigenvalue_ode`, `duggal_sahin_thm45_iff`, `duggal_sahin_thm45_ode` |
| Section 5 (Prop 5.1, Def 5.2, Prop 5.3, Thms 5.4–5.7, Cors 5.8–5.9) | $\overline{H}$-half-lightlike condition, Minkowski integration, compact `T³ ↪ T⁵` witnesses | `IsHHalfLightlike`, `prop51_sharp_iff`, `prop51_disproof_adsQuadric5`, `prop53_rad_component_repaired`, `prop53_screen_component_exact`, `thm54_divInduced_newtonTransN_H`, `thm55_divInduced_newtonTransN_radSec`, `thm55_literal_disproof`, `thm56_divInduced_newtonTransN_H_add_radSec`, `thm57_compact_minkowski_repaired`, `thm57_cosymplectic_repaired`, `cor58_compact_reeb_in_screen`, `cor59_compact_div_perp`, `torus3HalfLightlike_integral_divInduced_reeb`, `torus3RescaledHalfLightlike_integral_divInduced_radical_ne_zero` |

## Formalization Notes

This section records the mathematical statement discrepancies found while formalizing Fortuné Massamba and Samuel Ssekajja, *"Higher order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact manifolds"* (`arXiv:1608.02516v1`, `main.tex`). Each entry cites the compiled section, theorem, and equation numbers of `main.tex`, states the discrepancy and sharp repair, and lists the corresponding compiling Lean 4 counterexample/disproof and repaired theorems in `namespace Papers.arxiv_1608_02516`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 2: Incompatibility of Eqs. `(2.27)` and `(2.28)` under SSNM Connections

- **Compiled claim**: Eqs. `(2.27)` ($A_N X = \varphi A_E^* X + \lambda(X) \xi$) and `(2.28)` ($C(X, P Y) = \varphi B(X, Y) + \lambda(X) \eta(P Y)$) are stated as equivalent definitions of a screen almost conformal (SAC) half-lightlike submanifold with $\xi \in \Gamma(TM)$, including when the ambient connection is semi-symmetric non-metric (SSNM) and $a = \eta(N) \neq 0$.
- **Discrepancy**:
  - Under a metric-compatible ambient connection (`IsMetricCompatible`), $\lambda(A_N X) = 0$ forces Eq. `(2.27)` to satisfy $a = 0$ everywhere ($\xi \in \Gamma(S(TM))$), so `(2.27)` is equivalent to `(2.28) ∧ (a = 0)`.
  - Under an SSNM ambient connection (`IsSemiSymmetricNonMetricConn`) with $\xi \in \Gamma(TM)$, $\lambda(A_N X) = -a \lambda(X)$, so Eq. `(2.27)` would still force $a = 0$, whereupon comparing $g(A_N E, P \xi_T)$ gives $1 = 0$. Thus `(2.27)` and `(2.28)` are mutually inconsistent at every point under SSNM, whereas `(2.28)` is equivalent to Eq. `(2.29)` ($A_N X = \varphi A_E^* X - a X$).
- **Lean disproof & repair**:
  - Disproof: `Papers.arxiv_1608_02516.not_shapeN_eq_add_and_secondFFC_of_ssnm` (`Defs.lean`).
  - Repairs: `Papers.arxiv_1608_02516.reebA_eq_zero_of_shapeN_eq_of_isMetricCompatible`, `Papers.arxiv_1608_02516.shapeN_eq_iff_secondFFC_of_isMetricCompatible`, and `Papers.arxiv_1608_02516.secondFFC_eq_iff_sub_reebA_of_ssnm` (`Defs.lean`).

### 2. Example 2.1: Metric-Compatibility, Eq. `(2.27)`, and `a = 0` SAC Obstructions in $\mathbb{R}^9_2$

- **Compiled claim**: Constructs a local frame $\{u_1, \dots, u_9\}$ on an indefinite `(-1)`-Kenmotsu space $\mathbb{R}^9_2$ (with $u_9 = -\xi$ and Levi-Civita connection $\overline{\nabla}_{u_1} u_1 = \xi$, $\overline{\nabla}_{u_1} u_9 = u_1$ via Koszul, $\overline{\nabla}_{u_7} u_5 = -e^z u_1$, $\overline{\nabla}_{u_1} u_5 = 0$) and a half-lightlike submanifold with $\xi \in \Gamma(S(TM))$ ($a = 0$), $A_N E = u_9 = -\xi$, and $A_E^* E = 0$, claiming it is SAC satisfying Eq. `(2.27)` with $\varphi = -1/2$.
- **Discrepancies**:
  1. For any frame satisfying the stated metric inner products ($g(u_9, u_9) = 1$, $g(u_1, u_9) = 0$, $g(u_1, u_1) = -1$, $g(u_7, u_1) = 0$; realized non-vacuously in `ex21_frame_nonvacuity`), no metric-compatible connection can satisfy both $\overline{\nabla}_{u_1} u_1 = \xi = -u_9$ and $\overline{\nabla}_{u_1} u_9 = u_1$, nor both $\overline{\nabla}_{u_5} u_7 = c\,u_1$ ($c \neq 0$) and $\overline{\nabla}_{u_5} u_1 = 0$.
  2. With $A_E^* E = 0$ and $A_N E = -\xi_T$, Eq. `(2.27)` fails at $X = E$ for every $\varphi$ ($-\xi_T = \xi_T$).
  3. More generally, on any nonempty half-lightlike submanifold of a Levi-Civita `(-1)`-Kenmotsu manifold with $\xi \in \Gamma(S(TM))$ (`a = 0`), `IsScreenAlmostConformal` cannot hold for any $\varphi$.
- **Lean disproofs & witness**:
  - Disproofs (`KenmotsuExamples.lean`): `Papers.arxiv_1608_02516.ex21_connection_inconsistent_diag`, `Papers.arxiv_1608_02516.ex21_connection_inconsistent_offdiag`, `Papers.arxiv_1608_02516.ex21_frame_nonvacuity`, `Papers.arxiv_1608_02516.ex21_eq224_radSec_inconsistent`, and `Papers.arxiv_1608_02516.isScreenAlmostConformal_false_of_isBetaKenmotsu_neg_one_reebA_eq_zero`.
  - Replacement witness: `Papers.arxiv_1608_02516.kenmotsuConeHalfLightlike_witness` (`kenmotsuConeHalfLightlike` inside `warpedKenmotsuModel5` with $a = -2$, $\varphi(t,s,z) = \frac{1}{2} e^{2z-2t}$, and $A_E^* \neq 0$).

### 3. Section 3: Screen-Change Eigenvectors and Transformation of $T_r^*$ (Eqs. `(3.6)` and `(3.9)–(3.11)`)

- **Compiled claim**: From Eq. `(3.6)` ($A_E'^* X = A_E^* X + B(X, N - N') E$), claims that an eigenvector $Z_i \in \Gamma(S(TM))$ of $A_E^*$ remains an eigenvector of $(A_E^*)'$ with $(k_i' - k_i) Z_i = -B(Z_i, W) E$, that the principal curvatures $k_i$ and $S_r^*$ change under screen change, and (Eqs. `(3.9)–(3.11)`) that $T_r'^* = T_r^* + (\Theta_r' - \Theta_r)\mathbb{I} + \theta_r A_E^* + B(T_{r-1}'^*, N - N') E$.
- **Discrepancy**: In $TM = \mathrm{Rad}\,TM \oplus S(TM)$, $(k_i' - k_i) Z_i = -B(Z_i, W_S) E$ with $Z_i \in S(TM)$ forces $B(Z_i, W_S) = 0$. Whenever $g(W_S, A_E^* Z_i) \neq 0$, $Z_i$ is not an eigenvector of $(A_E^*)'$; instead $Z_i - k_i^{-1} B(Z_i, W_S) E$ is an eigenvector of $(A_E^*)'$ with **unchanged** eigenvalue $k_i$. Consequently, `charpoly` and $S_r^*$ are **screen-invariant** ($S_r'^* = S_r^*$), and $T_r'^* u = T_r^* u - B(T_{r-1}^* u, W_S) E$ under Levi-Civita (with $-b\,g(T_{r-1}^* u, W_S)$ under SSNM).
- **Lean disproofs & repairs**:
  - Disproofs (`NewtonScreenChange.lean`): `Papers.arxiv_1608_02516.coneModel5HalfLightlike_counterexample_lc`, `Papers.arxiv_1608_02516.coneModel5HalfLightlike_counterexample_ssnm`, `Papers.arxiv_1608_02516.eq_of_eigenvector_shift_radSec`, and `Papers.arxiv_1608_02516.not_eigenvector_changeScreen_of_shift_ne_zero`.
  - Repairs (`NewtonScreenChange.lean`): `Papers.arxiv_1608_02516.meanCurvStar_changeScreen_of_isLeviCivitaConnection`, `Papers.arxiv_1608_02516.meanCurvStar_changeScreen_of_ssnm`, `Papers.arxiv_1608_02516.newtonTransStar_changeScreen_of_isLeviCivitaConnection`, `Papers.arxiv_1608_02516.newtonTransStar_changeScreen_of_ssnm`, and `Papers.arxiv_1608_02516.shapeEStar_changeScreen_shifted_eigenvector`.

### 4. Section 4.1: Radical Eigenvalue Contribution in Propositions 4.1–4.2, Example 4.3, Proposition 4.5(c), and Corollary 4.8(b)

- **Proposition 4.1 (Eq. `(4.1)`)**:
  - **Claim**: $S_1 = \varphi S_1^* - a n$ (where $n = \dim S(TM) = \dim M - 1$).
  - **Discrepancy**: $A_N E = -a E$ contributes an additional $-a$ on $(n+1)$-dimensional $TM$, so $S_1 = \varphi S_1^* - (n + 1) a$; $\varphi S_1^* - n a$ is only the trace restricted to $S(TM)$.
  - **Lean disproof & repair (`FundamentalSAC.lean`)**: `Papers.arxiv_1608_02516.prop41_literal_disproof` ($-2 \neq -1$ on `tiltedCone5HalfLightlike 1`); repaired by `prop41_meanCurvN_one` and `prop41_trace_shapeN_restrict_screen`.
- **Proposition 4.2 (Eqs. `(4.2)–(4.3)`)**:
  - **Claim**: In $J_r^*(a, \varphi)$ (Eq. `(4.3)`), the first sum runs over $0 < i_1 < \dots < i_r \le n$ (omitting $i_1 = 0$).
  - **Discrepancy**: Because $A_N$ has eigenvalue $-a$ on $E$ (index $0$, $\kappa_0^* = 0$), the index $0$ participates in the pure $(-a)^r$ sum, which must run over $0 \le i_1 < \dots < i_r \le n$ (giving $\binom{n+1}{r}(-1)^r a^r$, e.g. $J_1^* = -(n+1) a$).
  - **Lean disproof & repair (`FundamentalSAC.lean`)**: `Papers.arxiv_1608_02516.prop42_literal_disproof` ($J_1^*(0) = -3 \neq -2$ and $J_2^*(0) = 1 \neq -1$ on `tiltedCone5HalfLightlike 1`); repaired by `prop42_meanCurvN_eq` and `prop42_sacMeanCurvShift_eq_eigen_sum`.
- **Example 4.3**:
  - **Claim**: Using the constant null transversal field $N = -\frac{1}{4}(\partial_{x_1} - \partial_{x_2} - \partial_{x_7} - \partial_{x_8})$ (which satisfies $\eta(N) = 0$) in flat $(\mathbb{R}^9_2, \overline{\phi}_0, \xi, \eta, \overline{g})$ with an SSNM connection yields $\overline{\nabla}_{Z_i} N = \frac{1}{4} Z_i$ ($i = 1, 2, 3$) and $A_N = -\frac{1}{4} A_E^*$ ($a = 0, \varphi = -1/4$).
  - **Discrepancy**: On flat pseudo-Euclidean space with $\eta(N_0) = 0$ and constant $N_0$, any SSNM connection satisfies $\overline{\nabla}_X N_0 = \eta(N_0) X = 0$, forcing $A_N = 0$.
  - **Lean disproofs & witness (`KenmotsuExamples.lean`)**: `Papers.arxiv_1608_02516.ex43_ssnm_const_eq_zero`, `Papers.arxiv_1608_02516.ex43_ssnm_constN_ne_quarter`, `Papers.arxiv_1608_02516.ex43_shapeN_eq_zero_of_const_nullTransSec`; replacement global $a = 0, \varphi = -1/4$ SSNM witness `Papers.arxiv_1608_02516.ssnmHelixHalfLightlike_witness`.
- **Proposition 4.5(c) (Eq. `(4.10)`)**:
  - **Claim**: $\mathrm{tr}(A_N^2 \circ T_{r-1}) = \varphi^{r+1} \mathrm{tr}(A_E^{*2} \circ T_{r-1}^*) + (-1)^r \{\varphi S_1^* J_r^* - a n \varphi^r S_r^* - a n J_r^* + (r + 1) J_{r+1}^*\}$.
  - **Discrepancy**: Substituting $S_1 = \varphi S_1^* - (n + 1) a$ and $S_r = \varphi^r S_r^* + J_r^*$ into $(-1)^r(-S_1 S_r + (r+1) S_{r+1})$ gives $-\varphi S_1^* J_r^* + (n + 1) a \varphi^r S_r^* + (n + 1) a J_r^* + (r + 1) J_{r+1}^*$ inside the braces (reversing the signs of the first three terms and replacing $n$ by $n + 1 = \dim M$).
  - **Lean disproof & repair (`FundamentalSAC.lean`)**: `Papers.arxiv_1608_02516.prop45c_literal_disproof` ($2 \neq -2$ on `tiltedCone5HalfLightlike 1`); repaired by `prop45_trace_sq_comp_newtonTransN`.
- **Corollary 4.8(b)**:
  - **Claim**: Includes $-a \varphi^{-1} \mathrm{tr}(A_E^* \circ \mathcal{N}_{r-1}^*)$ in the expansion of $\mathrm{tr}(A_E^{*2} \circ \mathcal{N}_{r-1}^*)$ for $r \ge 2$.
  - **Discrepancy**: The coefficient of $\mathrm{tr}(A_E^* \circ \mathcal{N}_{r-1}^*)$ is $+a \varphi^{-1}$ rather than $-a \varphi^{-1}$.
  - **Lean disproof & repair (`FundamentalSAC.lean`)**: `Papers.arxiv_1608_02516.cor48b_literal_disproof` ($2 \neq -2$ on `tiltedCone5HalfLightlike 1`); repaired by `cor48_trace_sq_comp_sacNewtonTransShift`.

### 5. Section 4.2: Proposition 4.9, Theorem 4.10, and Corollary 4.11

- **Proposition 4.9 (Eq. `(4.13)`)**:
  - **Claim**: Gives $g(\mathrm{div}^\nabla(T_r), X)$ with $+\sum_{i=0}^n \overline{g}(R(Z_i, X)(\varphi^{r-1} T_{r-1}^* + \mathcal{N}_{r-1}^*) Z_i, N)$, omitting induced SSNM torsion, transversal 1-form $\rho$ terms, and $\lambda(T_{r-1} E) X(a)$, and substituting incompatible $T_{r-1}^*$ / $\mathcal{N}_{r-1}^*$ terms.
  - **Discrepancy**: Even when $a = 0$ and $\varphi = -1/4$ on a flat indefinite cosymplectic (hence nearly cosymplectic) manifold with SSNM connection, $\overline{R}^{\mathrm{SSNM}}$ is not $\overline{g}$-skew-symmetric in its last two arguments, so $-\overline{g}(\overline{R}(Z_i, X) N, T_{r-1} Z_i) \neq \overline{g}(\overline{R}(Z_i, X) T_{r-1} Z_i, N)$; literal Eq. `(4.13)` evaluates to $0 \neq -1$ at $r = 1$, $X = E$ on `ssnmHelixHalfLightlike`.
  - **Lean disproof & repair (`CurvatureEvolution.lean`)**: `Papers.arxiv_1608_02516.prop49_literal_disproof`; exact identity in `prop49_exact` (alongside `eq411_inducedMetric_divEndoInduced_newtonTransN` for Eq. `(4.14)` and `eq413_covDeriv_shapeN_swap_of_ssnm` for Eqs. `(4.15)–(4.16)`).
- **Theorem 4.10**:
  - **Claim**: Assuming $M(c)$ is an $r$-totally umbilical SAC half-lightlike submanifold of constant curvature $c$ with integrable screen distribution $S(TM)$ and $\xi \in \Gamma(TM) \setminus \Gamma(S(TM))$, states
    $$(-1)^r(\varphi^r E(S_r^*) + E(\varphi^r) S_r^* + E(J_r^*)) = -\varphi^r \mathrm{tr}(A_E^{*2} \circ T_{r-1}^*) - \varphi\,\mathrm{tr}(A_E^{*2} \circ \mathcal{N}_{r-1}^*) - \varphi^r \tau(E)\,\mathrm{tr}(A_E^* \circ T_{r-1}^*) + a\,\mathrm{tr}(A_E^* \circ \mathcal{N}_{r-1}^*) + A'\,\mathrm{tr}(T_{r-1}^*) + B'\,\mathrm{tr}(\mathcal{N}_{r-1}^*)$$
    where $A' = a\tau(E) - c\varphi^{r-1}$ and $B' = (a - \varphi)\tau(E) - a - c$.
  - **Discrepancy & hypothesis repair**:
    1. *Added hypotheses (`IsConstantCurvature`, `formRho = 0`)*: Although the theorem statement refers to $M(c)$ of constant curvature $c$ (along with $r$-umbilicality and integrability of $S(TM)$, neither of which is needed), the paper's proof invokes the space-form curvature identity Eq. `(4.18)` on the **ambient** curvature tensor $\overline{R}$ and omits the transversal 1-form $\rho$ from the Weingarten commutator. Accordingly, `thm410_exact` establishes the exact evolution law in arbitrary ambient curvature without $r$-umbilicality or screen integrability, and `thm410_spaceForm` derives the space-form specialization under the explicit hypotheses `IsConstantCurvature covAmb gAmb c` (Eq. `(4.18)`) and `H.formRho covAmb x = 0`.
    2. *Algebraic repair*: Inheriting the errors from literal Proposition 4.9, literal Theorem 4.10 drops the radial derivative term $+\lambda(T_{r-1} E)\big(E(a) - a\,\tau(E)\big)$, replaces the exact $-\tau(E)(-1)^{r-1} r J_r^*$ term by the erroneous $a\,\mathrm{tr}(A_E^* \circ \mathcal{N}_{r-1}^*)$, $a\tau(E)\,\mathrm{tr}(T_{r-1}^*)$, and $((a - \varphi)\tau(E) - a)\,\mathrm{tr}(\mathcal{N}_{r-1}^*)$ terms, and replaces the exact ambient constant-curvature contribution $-c\big(\mathrm{tr}(T_{r-1}) - \lambda(T_{r-1} E)\big)$ by $-c\,\mathrm{tr}(T_{r-1}) = -c(\varphi^{r-1}\mathrm{tr}(T_{r-1}^*) + \mathrm{tr}(\mathcal{N}_{r-1}^*))$.
    3. *Ambient SSNM constant-curvature caveat*: Combining `SAmb.IsSemiSymmetricNonMetricConn covAmb` with `IsConstantCurvature covAmb gAmb c` forces $c = 0$ on any ambient manifold of dimension $\ge 3$ (the $\overline{g}$-skew-symmetry of constant curvature forces $\overline{\nabla}^0_X \xi = -X + \eta(X)\xi$, whose Levi-Civita curvature in the $\xi$-direction cancels the SSNM shift to give $\overline{R}^{\mathrm{SSNM}}(X, Y)\xi = 0$, hence $c = 0$; the $c = 0$ case is non-vacuous, e.g. on `warpedKenmotsuModel5`).
  - **Lean repairs (`CurvatureEvolution.lean`)**: `Papers.arxiv_1608_02516.thm410_exact` and `Papers.arxiv_1608_02516.thm410_spaceForm`.
- **Corollary 4.11**:
  - **Claim**: Under $\xi \in \Gamma(S(TM))$ (`a = 0`), states $c = 0 \iff \varphi^r E(S_r^*) + E(\varphi^r) S_r^* = (-1)^{r-1} \varphi^r (\mathrm{tr}(A_E^{*2} \circ T_{r-1}^*) + \tau(E)\,\mathrm{tr}(A_E^* \circ T_{r-1}^*))$.
  - **Discrepancy & SSNM caveat**: Under `IsConstantCurvature covAmb gAmb c` and $\rho = 0$, the exact evolution identity (`cor411_spaceForm_eq`) carries $+c (n + 1 - r) \varphi^{r-1} S_{r-1}^*$. Algebraically, deducing $c = 0$ from the ODE requires the non-degeneracy hypothesis $(n + 1 - r) S_{r-1}^* \neq 0$ (`cor411_spaceForm_iff`; automatic for $r = 1$ when $\dim M \ge 2$ in `cor411_spaceForm_iff_one`), whereas when $(n + 1 - r) S_{r-1}^* = 0$ the $c$-coefficient vanishes identically and the ODE follows directly (`cor411_ode_of_meanCurvStar_pred_eq_zero`). Note, however, that as observed under Theorem 4.10 above, `IsSemiSymmetricNonMetricConn` together with `IsConstantCurvature covAmb gAmb c` forces $c = 0$ in ambient dimension $\ge 3$, so the $c \neq 0$ regime of `cor411_ode_of_meanCurvStar_pred_eq_zero` is vacuous in ambient dimension $\ge 3$ (while $c = 0$ is non-vacuous).
  - **Lean repairs (`CurvatureEvolution.lean`)**: `Papers.arxiv_1608_02516.cor411_spaceForm_eq`, `cor411_spaceForm_iff`, `cor411_spaceForm_iff_one`, `cor411_ode_of_meanCurvStar_pred_eq_zero`, `eq419_eigenvalue_ode` (Eq. `(4.19)`), `duggal_sahin_thm45_iff`, and `duggal_sahin_thm45_ode`.

### 6. Section 5: Proposition 5.1, Proposition 5.3 (Eq. `(5.4)`), Theorem 5.5, and Compact SSNM Stokes Flux

- **Proposition 5.1**:
  - **Claim**: Every half-lightlike submanifold of an indefinite nearly cosymplectic manifold satisfies $\overline{H}(S(TM)^\perp) \subseteq S(TM)$ (after suitable screen choice).
  - **Discrepancy**: Skew-symmetry of $\overline{H}$ only kills diagonal pairings $\overline{g}(\overline{H} E, E) = \overline{g}(\overline{H} N, N) = \overline{g}(\overline{H} W, W) = 0$; it does not force the three off-diagonal pairings $\overline{g}(\overline{H} E, N)$, $\overline{g}(\overline{H} E, W)$, $\overline{g}(\overline{H} N, W)$ to vanish (`prop51_sharp_iff`). While valid on cosymplectic manifolds (`isHHalfLightlike_of_isCosymplectic`), it fails on strictly nearly cosymplectic manifolds such as `AdSQuadric5`.
  - **Lean disproof & repair (`MinkowskiModels.lean`)**: `Papers.arxiv_1608_02516.prop51_disproof_adsQuadric5` (witnessed by `adsQuadric5CounterexampleHL`, where $\overline{g}(\overline{H}(d\iota E), N) = 1 \neq 0$); sharp characterization in `prop51_sharp_iff`.
- **Proposition 5.3, Eq. `(5.4)`**:
  - **Claim**: $g(\nabla_E(T_r \overline{H} X'), N) = (-1)^r S_r \eta(\overline{H} X')$, deduced from $T_r \overline{H} X' = (-1)^r S_r \overline{H} X'$.
  - **Discrepancy**: $T_r Y_{\overline{H}}$ equals $(-1)^r S_r Y_{\overline{H}}$ only in degenerate cases (for $r = 1$, iff $A_N Y_{\overline{H}} = 0$). Since $\eta \circ \overline{H} = 0$, the literal RHS is always $0$, whereas the true LHS equals $\eta(d\iota(T_r Y_{\overline{H}}))$ (`prop53_rad_component_repaired`, propagating into Theorems 5.4, 5.6, 5.7 and Corollaries 5.8–5.9). Meanwhile Eq. `(5.5)` holds literally (`prop53_screen_component_exact`).
  - **Lean analysis (`MinkowskiIntegration.lean`)**: `Papers.arxiv_1608_02516.prop53_rad_component_repaired`, `Papers.arxiv_1608_02516.prop53_rad_component_literal_of_zero`, `Papers.arxiv_1608_02516.prop53_discrepancy_one`.
- **Theorem 5.5**:
  - **Claim**: $\mathrm{div}^\nabla(T_r E) = (-1)^r (A_1 S_r^* + A_2 J_r^* + \varphi^r E(S_r^*) + E(J_r^*))$ with $A_1 = \varphi^r \tau(E) + E(\varphi^r) - \varphi^r S_1^*$ and $A_2 = \tau(E) - S_1^*$.
  - **Discrepancy**: (i) On the radical section $E$, $T_r E = (-1)^r S_r^{(0)} E$ where $S_r^{(0)} = \sum_{\alpha=0}^r S_\alpha a^{r-\alpha}$ (`radEigCoeff`), not $(-1)^r S_r E$ when $a \neq 0$; (ii) $\overline{g}(\nabla_E E, N) = -\tau(E)$ (not $+\tau(E)$), reversing the sign of $\tau(E)$ even when $a = 0$.
  - **Lean disproof & repair (`MinkowskiIntegration.lean`)**: `Papers.arxiv_1608_02516.thm55_literal_disproof` (disproving literal Theorem 5.5 on both `coneModel5HalfLightlike`, $0 \neq 1$, and `tiltedCone5HalfLightlike 1`, $2 \neq 3$ and $S_1^{(0)}(0) = -1 \neq -2 = S_1(0)$); repaired by `thm55_divInduced_newtonTransN_radSec` and `thm55_of_reebA_eq_zero`.
- **Theorem 5.7, Eq. `(5.16)`, and Corollaries 5.8–5.9**:
  - **Claim**: On a compact boundaryless manifold, $\int_M \mathrm{div}^\nabla(Y)\, dV = 0$ (Eq. `(5.16)`), yielding Theorem 5.7 and Corollaries 5.8–5.9 without boundary/flux terms.
  - **Discrepancy**: Under an SSNM connection on a compact boundaryless manifold $M$, the intrinsic divergence satisfies $\int_M \mathrm{div}^\nabla(Y)\, d\mu_M = \int_M \big(\dim M \cdot \eta(d\iota Y) - \tau(Y)\big)\, d\mu_M$, which is generally nonzero even when $\eta(d\iota Y) = 0$.
  - **Lean disproofs & repairs (`CompactTorusModel.lean`, `MinkowskiIntegration.lean`)**:
    - Disproofs: `Papers.arxiv_1608_02516.torus3HalfLightlike_integral_divInduced_reeb` ($= 3\,\mathrm{vol}(T^3) \neq 0$ for $Y = \xi$ on `T³ ↪ T⁵`) and `Papers.arxiv_1608_02516.torus3RescaledHalfLightlike_integral_divInduced_radical_ne_zero` ($\neq 0$ for $Y = \cos(2\pi t) E'$ with $\eta(d\iota Y) = 0$).
    - Repairs: `thm57_compact_minkowski_repaired`, `thm57_cosymplectic_repaired`, `thm57_zero_flux`, `cor58_compact_reeb_in_screen`, and `cor59_compact_div_perp`.
