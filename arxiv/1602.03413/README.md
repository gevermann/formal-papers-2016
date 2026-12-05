# On rectifying slant helices in Euclidean 3-space (`arXiv:1602.03413v2`)

Lean 4 formalization of Bülent Altunkaya, Ferdağ Kahraman Aksoyak, Levent Kula, and Cahit Aytekin, *On rectifying slant helices in Euclidean 3-space* (`arXiv:1602.03413v2`; *Konuralp Journal of Mathematics* 4-2 (2016), 17–24).

## Formalization Notes

The notes below record clarified hypotheses and minor statement discrepancies observed when formalizing the compiled LaTeX source of Bülent Altunkaya, Ferdağ Kahraman Aksoyak, Levent Kula, and Cahit Aytekin, *On rectifying slant helices in Euclidean 3-space* (`arXiv:1602.03413v2`, `On_rectifying_slant_helices_in_Euclidean_3-space.tex`), together with the corresponding Lean formulations and witnesses in `Papers/arxiv_1602_03413/`.

### 1. Theorem 3 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:115-121`, Equation (1))

- **Source statement (`arXiv:1602.03413v2`)**:
  > Let $\alpha$ be a unit speed curve in $E^3$. Then, $\alpha(s)$ is a rectifying slant helix if and only if the curvature and torsion of the curve satisfies the equations below;
  > $$\kappa(s) = \frac{c_3}{\left(1 + (c_1 s + c_2)^2\right)^{3/2}}, \qquad \tau(s) = \frac{c_3(c_1 s + c_2)}{\left(1 + (c_1 s + c_2)^2\right)^{3/2}},$$
  > where $c_1 \neq 0$, $c_2 \in \mathbb{R}$, $\theta \neq 0 + k\pi/2, k \in \mathbb{Z}$, and $c_3 \in \mathbb{R}^+$.
- **Clarification and adjustment**:
  1. Theorem 3's proof invokes Theorem 2 (Chen's characterization), which characterizes curves *congruent* to a rectifying curve rather than curves whose position vector always lies directly in the rectifying plane ($\langle \alpha(s), N_\alpha(s) \rangle = 0$). Translating a rectifying slant helix by a constant vector preserves unit speed, $\kappa(s)$, $\tau(s)$, and the slant-helix property, while shifting the position vector out of its rectifying plane.
  2. The condition $\theta \neq 0 + k\pi/2$ ($k \in \mathbb{Z}$) mentions a parameter $\theta$ that does not appear in Equation (1) (and is bound later in Theorem 4).
- **Witness and formalization**:
  - `erratum_theorem3_translation_counterexample` (`Papers/arxiv_1602_03413/Examples.lean`) translates the unit-speed rectifying slant helix $\alpha$ of Example 1 ($c_1 = 1$, $c_2 = 0$, $c_3 = 2\sqrt{2}$) by $e_3 = (0, 0, 1)$, verifying that $\tilde{\alpha}(s) = \alpha(s) + e_3$ is a unit-speed slant helix on $(0, 1)$ whose curvature and torsion match Equation (1), yet $\langle \tilde{\alpha}(s), N_{\tilde{\alpha}}(s) \rangle = 1/3 \neq 0$, so $\tilde{\alpha}$ is not a rectifying plane curve.
  - `isCongruentToRectifyingSlantHelixOn_Ioo_iff` (`Papers/arxiv_1602_03413/RectifyingSlantHelix.lean`) proves the equivalence up to rigid-motion congruence: a $C^4$ unit-speed curve with $\kappa > 0$ on $(a, b)$ is *congruent* (via a proper Euclidean rigid motion) to a rectifying slant helix if and only if $\kappa$ and $\tau$ satisfy Equation (1) with $c_1 \neq 0$, $c_2 \in \mathbb{R}$, and $c_3 > 0$. `IsRectifyingSlantHelixOn.curvature_torsion_eq_Ioo` gives the forward implication for strict rectifying slant helices.

### 2. Lemma 1 domain hypothesis (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:307-320`, Equations (11)–(12))

- **Source statement (`arXiv:1602.03413v2`)**:
  Lemma 1 states that the curve $\alpha(s)$ of Equation (11) is a unit-speed rectifying slant helix lying on the cone $\tan^2(\theta)(x^2 + y^2) = z^2$ (Equation (12)) under $\theta \neq \frac{\pi}{2} + k\pi$ ($k \in \mathbb{Z}$, i.e., $\cos\theta \neq 0$), $c_1 \neq 0$, and $c_2 \in \mathbb{R}$.
- **Clarified hypothesis**:
  When $\sin\theta = 0$ (i.e., $\theta = k\pi$ for $k \in \mathbb{Z}$), $\tan\theta = 0$ and Equation (11) degenerates to a straight line (for example, at $c_1 = 1$, $c_2 = 0$, $\theta = 0$, $\alpha(s) = (-1, -s, 0)$) with $\alpha''(s) = t'(s) = 0$ and $\kappa_\alpha(s) = 0$ everywhere. Such curves fall outside Section 2's standing regularity assumption $t'(s) \neq 0$ (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:81`), where the Frenet principal normal and torsion are undefined.
- **Formalization**:
  `rectifyingSlantHelixCurve_lies_on_cone`, `norm_deriv_rectifyingSlantHelixCurve`, and `frenetCurvature_rectifyingSlantHelixCurve` (`Papers/arxiv_1602_03413/ConicalFamily.lean`) require only `hc₁ : c₁ ≠ 0` and `hcos : Real.cos θ ≠ 0`, while `frenetTorsion_rectifyingSlantHelixCurve`, `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve`, and `isRectifyingSlantHelixOn_rectifyingSlantHelixCurve` explicitly include the non-degeneracy hypothesis `hsin : Real.sin θ ≠ 0` (excluding $\theta = k\pi$) so that $\kappa_\alpha(s) > 0$.

### 3. Proof of Lemma 1 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:327-339`)

- **Source display (`arXiv:1602.03413v2`)**:
  In the proof of Lemma 1 for the curve $\alpha(s)$ of Equation (11), the paper displays
  $$\kappa(s) = \frac{|c_1 \tan(\theta)|}{\left((c_1 s + c_2)^2 + 1\right)^{3/2}}, \qquad \tau(s) = \frac{|c_1 \tan(\theta)|(c_1 s + c_2)}{\left((c_1 s + c_2)^2 + 1\right)^{3/2}},$$
  and subsequently writes $\sigma(s) = \cot(\theta)$ and $\tau(s)/\kappa(s) = c_1 s + c_2$.
- **Sign adjustment**:
  For the curve $\alpha(s)$ in Equation (11) with $c_1 \neq 0$, $\cos\theta \neq 0$, and $\sin\theta \neq 0$, the Frenet torsion carries the signed factor $(c_1 \tan\theta)$ rather than $|c_1 \tan\theta|$. Whenever $c_1 \tan\theta < 0$:
  1. Replacing $(c_1 \tan\theta)$ by $|c_1 \tan\theta|$ in the displayed torsion formula preserves the ratio $\tau(s)/\kappa(s) = c_1 s + c_2$, but negates the actual Frenet torsion and yields geodesic curvature $-\cot(\theta)$ instead of $\sigma(s) = \cot(\theta)$.
  2. By contrast, the curve's true signed torsion $\tau_\alpha(s) = \frac{(c_1 \tan\theta)(c_1 s + c_2)}{((c_1 s + c_2)^2 + 1)^{3/2}}$ satisfies $\tau_\alpha(s)/\kappa_\alpha(s) = -(c_1 s + c_2)$ (still affine with nonzero slope $-c_1$) and preserves $\sigma_\alpha(s) = \cot(\theta)$, so the conclusion of Lemma 1 holds for all signs of $c_1 \tan\theta$.
- **Witness and formalization**:
  - `erratum_lemma1_torsion_sign_counterexample` (`Papers/arxiv_1602_03413/Examples.lean`) evaluates the curve of Equation (11) at $c_1 = -1$, $c_2 = 0$, $\theta = \arccos(1/3)$, and $s = 1$, verifying that its actual Frenet torsion is $\tau_\alpha(1) = +1$, whereas the formula with $|c_1 \tan\theta|$ evaluates to $-1$.
  - `frenetTorsion_rectifyingSlantHelixCurve` (`Papers/arxiv_1602_03413/ConicalFamily.lean`) proves the signed formula
    $$\tau_\alpha(s) = \frac{(c_1 \tan\theta)(c_1 s + c_2)}{\left((c_1 s + c_2)^2 + 1\right)^{3/2}}$$
    for all $c_1 \neq 0$, $\cos\theta \neq 0$, and $\sin\theta \neq 0$, from which `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve` derives $\sigma_\alpha(s) = \cot(\theta)$ under the same hypotheses (`hc₁ : c₁ ≠ 0`, `hcos : Real.cos θ ≠ 0`, and `hsin : Real.sin θ ≠ 0`).

### 4. Example 2 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:381-383`)

- **Source display (`arXiv:1602.03413v2`)**:
  Taking $c_1 = 1/2$, $c_2 = -1/5$, and $\cos(\theta) = 1/10$ ($\tan(\theta) = \sqrt{99} = 3\sqrt{11}$) in Equation (11), the paper displays
  $$\beta(s) = \frac{1}{5}\sqrt{\left(\frac{s}{2}-\frac{1}{5}\right)^2+1}\left(-\cos\left(10\arctan\left(\frac{s}{2}-\frac{1}{5}\right)\right), -\sin\left(10\arctan\left(\frac{s}{2}-\frac{1}{5}\right)\right), \frac{3\sqrt{11}}{5}\right)$$
  and states that $\beta(s)$ lies on the cone $99(x^2 + y^2) = z^2$.
- **Typographical adjustment**:
  From Equation (11), the third coordinate of $\beta(s)$ is $-(1/c_1)\sqrt{1 + (c_1 s + c_2)^2}(-\sin\theta) = 2 \cdot (3\sqrt{11}/10)\sqrt{(s/2 - 1/5)^2 + 1} = (3\sqrt{11}/5)\sqrt{(s/2 - 1/5)^2 + 1}$. Factoring $1/5$ outside the parentheses leaves $3\sqrt{11}$ (rather than $3\sqrt{11}/5$) as the third entry inside the brackets; retaining $3\sqrt{11}/5$ inside the brackets applies the factor $1/5$ twice to yield $3\sqrt{11}/25$, which does not lie on the cone $99(x^2 + y^2) = z^2$.
- **Witness and formalization**:
  - `erratum_example2_third_coord_counterexample` (`Papers/arxiv_1602_03413/Examples.lean`) evaluates the printed display at $s = 2/5$, giving $(-1/5, 0, 3\sqrt{11}/25)$, for which $99((-1/5)^2 + 0^2) = 99/25 \neq 99/625 = (3\sqrt{11}/25)^2$.
  - `exampleTwoCurve_eq` and `exampleTwoCurve_lies_on_cone` (`Papers/arxiv_1602_03413/Examples.lean`) state the adjusted third entry $3\sqrt{11}$ inside the $1/5$ scalar factor and prove that $\beta(s)$ lies on $99(x^2 + y^2) = z^2$ for all $s \in \mathbb{R}$.

## Source & Attribution

- **Title**: *On rectifying slant helices in Euclidean 3-space*
- **Author(s)**: Bülent Altunkaya, Ferdağ Kahraman Aksoyak, Levent Kula, Cahit Aytekin
- **Copyright**: Copyright © 2016 Bülent Altunkaya, Ferdağ Kahraman Aksoyak, Levent Kula, Cahit Aytekin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1602.03413 (`arXiv:1602.03413v2`, submitted 2016-02-11, updated 2025-04-18); Konuralp Journal of Mathematics 4-2 (2016) 17-24 https://dergipark.org.tr/en/pub/konuralpjournalmath/issue/27712/357040
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A unit-speed curve $\alpha : I \subseteq \mathbb{R} \to \mathbb{R}^3$ is a *slant helix* if its principal normal vector field $N_\alpha(s)$ makes a constant angle with a fixed unit direction $u \in \mathbb{R}^3$, and a *rectifying curve* if its position vector $\alpha(s)$ lies in its rectifying plane $\mathrm{span}\{T_\alpha(s), B_\alpha(s)\}$ (equivalently, $\langle \alpha(s), N_\alpha(s) \rangle = 0$).

This formalization establishes the differential-geometric results of `arXiv:1602.03413v2` on the canonical Frenet–Serret apparatus of `EuclideanSpace ℝ (Fin 3)`:

1. **Preliminaries (Section 2)**: slant helices (`IsSlantHelixOn`, `IsSlantHelixWithAngleOn`), the Izumiya–Takeuchi characterization via constancy of the geodesic curvature $\sigma_\alpha$ of the spherical image of the principal normal indicatrix (Theorem 1), rectifying plane curves (`IsRectifyingPlaneCurveOn`), and Chen's characterization of curves congruent to rectifying curves via $\tau_\alpha(s) / \kappa_\alpha(s) = c_1 s + c_2$ with $c_1 \neq 0$ (Theorem 2).
2. **Rectifying Slant Helices (Section 3, Theorems 3–5)**: characterization of curvature and torsion of curves congruent to rectifying slant helices (Theorem 3), determination of the scale constant in terms of the slant angle $\theta$ (Theorem 4), and derivation of the second-order linear vector differential equation satisfied by $v(s) = N_\alpha'(s)/\kappa_\alpha(s)$ (Theorem 5).
3. **Conical Family & Examples (Section 3, Equations (9)–(12), Lemma 1, Examples 1–2)**: explicit solution $v(s)$ of the second-order ODE, integration of the principal normal $n(s)$ and position vector $\alpha(s)$, verification that every curve in the family is a unit-speed rectifying slant helix lying on the cone $\tan^2(\theta)(x^2 + y^2) = z^2$ (Lemma 1), and explicit computations for Examples 1 and 2 on $8(x^2 + y^2) = z^2$ and $99(x^2 + y^2) = z^2$.

## Module Map

All declarations live in `namespace Papers.arxiv_1602_03413`:

- [`Papers/arxiv_1602_03413/Preliminaries.lean`](Papers/arxiv_1602_03413/Preliminaries.lean):
  - **Definition 1**: `IsSlantHelixOn`, `IsSlantHelixWithAngleOn`
  - **Theorem 1 (Izumiya–Takeuchi)**: `normalIndicatrixGeodesicCurvature`, `isSlantHelixOn_Ioo_iff_geodesicCurvature_const`
  - **Rectifying curves & Theorem 2 (Chen)**: `IsRectifyingPlaneCurveOn`, `IsCongruentToRectifyingCurveOn`, `isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine`
- [`Papers/arxiv_1602_03413/RectifyingSlantHelix.lean`](Papers/arxiv_1602_03413/RectifyingSlantHelix.lean):
  - **Rectifying slant helices**: `IsRectifyingSlantHelixOn`, `IsCongruentToRectifyingSlantHelixOn`
  - **Theorem 3**: `isCongruentToRectifyingSlantHelixOn_Ioo_iff`, `IsRectifyingSlantHelixOn.curvature_torsion_eq_Ioo`
  - **Theorem 4**: `curvature_torsion_eq_tan_of_rectifying_slantHelixWithAngle_Ioo`
  - **Theorem 5**: `principalNormalDivCurvature`, `hasDerivAt_second_principalNormalDivCurvature_of_rectifyingSlantHelix`
- [`Papers/arxiv_1602_03413/ConicalFamily.lean`](Papers/arxiv_1602_03413/ConicalFamily.lean):
  - **Equations (9)–(11)**: `explicitSlantHelixODECoeff`, `hasDerivAt_second_explicitSlantHelixODECoeff`, `explicitSlantHelixNormal`, `rectifyingSlantHelixCurve`, `contDiff_rectifyingSlantHelixCurve`
  - **Lemma 1 & Equation (12)**: `frenetCurvature_rectifyingSlantHelixCurve`, `frenetTorsion_rectifyingSlantHelixCurve`, `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve`, `rectifyingSlantHelixCurve_lies_on_cone`, `isRectifyingSlantHelixOn_rectifyingSlantHelixCurve`
- [`Papers/arxiv_1602_03413/Examples.lean`](Papers/arxiv_1602_03413/Examples.lean):
  - **Example 1**: `exampleOneAngle`, `exampleOneCurve`, `exampleOneCurve_eq`, `frenetCurvature_exampleOneCurve`, `frenetTorsion_exampleOneCurve`, `exampleOneCurve_lies_on_cone`, `isRectifyingSlantHelixOn_exampleOneCurve`
  - **Example 2**: `exampleTwoAngle`, `exampleTwoCurve`, `exampleTwoCurve_eq`, `frenetCurvature_exampleTwoCurve`, `frenetTorsion_exampleTwoCurve`, `exampleTwoCurve_lies_on_cone`, `isRectifyingSlantHelixOn_exampleTwoCurve`
  - **Formalization note witnesses**: `erratum_theorem3_translation_counterexample`, `erratum_lemma1_torsion_sign_counterexample`, `erratum_example2_third_coord_counterexample`

## Scope & Axioms

Every definition, lemma, theorem, and example in `arXiv:1602.03413v2` (along with the witnesses documented in `## Formalization Notes`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The 11 figures in Examples 1–2 of the LaTeX source (`RSH1.jpg`–`RSHB.jpg`, `RSH1A.pdf`–`RSHB2.pdf`) are illustrative plots of the curves and spherical indicatrices and contain no mathematical definitions, claims, or proofs beyond the analytical formulas proved in [`Papers/arxiv_1602_03413/Examples.lean`](Papers/arxiv_1602_03413/Examples.lean).
