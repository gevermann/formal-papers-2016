# A Simple Proof of Feuerbach's Theorem (`arXiv:1610.03962v1`)

This directory contains a complete, `sorry`-free Lean 4 formalization of Franz Hofbauer's paper
*A simple proof of Feuerbach's Theorem* (`arXiv:1610.03962v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Mathematical Overview & Formalized Results

All statements are formalized in universe-polymorphic form over any Euclidean affine space
`(V P : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]`
using canonical `Mathlib` triangle and circle carriers (`Affine.Triangle ℝ P`,
`EuclideanGeometry.Sphere P`, `circumcenter`, `circumradius`, `incenter`, `inradius`, `insphere`,
`excenter`, `exradius`, `exsphere`, `ninePointCircle`, `orthocenter`, and `volume`).

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1610_03962`) |
|:--- |:--- |
| Nine-point center vector $\mathbf{n} = \frac{1}{2}(\mathbf{u}+\mathbf{v}+\mathbf{w})$ and midpoint distances (lines 95–99) | `ninePointVec`, `norm_ninePointVec_sub_midpointAB`, `norm_ninePointVec_sub_midpointAC`, `norm_ninePointVec_sub_midpointBC`, `ninePointCircle_center_vsub_circumcenter` |
| Incenter vector $\mathbf{m} = \frac{a}{2s}\mathbf{u}+\frac{b}{2s}\mathbf{v}+\frac{c}{2s}\mathbf{w}$ and angle bisectors (lines 101–107) | `incenterVec`, `internalBisectorA_eq_incenterVec`, `internalBisectorB_eq_incenterVec`, `incenter_vsub_circumcenter` |
| Excenter vector $\mathbf{m}_c = \frac{a}{2(s-c)}\mathbf{u}+\frac{b}{2(s-c)}\mathbf{v}-\frac{c}{2(s-c)}\mathbf{w}$ and external bisectors (lines 109–115) | `excenterCVec`, `externalBisectorA_eq_excenterCVec`, `externalBisectorB_eq_excenterCVec`, `excenterC_vsub_circumcenter` |
| Unnumbered Lemma (lines 119–135): $\lVert d_a\mathbf{u}+d_b\mathbf{v}+d_c\mathbf{w}\rVert^2 = R^2(d_a+d_b+d_c)^2 - (a^2 d_b d_c + b^2 d_a d_c + c^2 d_a d_b)$ | `norm_linear_comb_sq` |
| Heron's formula and radius identities (lines 137–141) | `heron_volume_sq`, `sixteen_mul_volume_sq`, `inradius_eq_volume_div_semiperimeter`, `exradius_singleton_two_eq`, `circumradius_eq_mul_sides_div_four_volume`, `inradius_mul_circumradius`, `exradius_singleton_two_mul_circumradius` |
| Theorem 1 (lines 143–148): $\lvert OI\rvert^2 = R^2 - 2Rr$ | `euler_dist_circumcenter_incenter_sq`, `two_mul_inradius_le_circumradius`, `two_mul_inradius_eq_circumradius_iff_equilateral` |
| Theorem 2 (lines 151–163): $\lvert IN\rvert = \frac{1}{2}R - r$ | `feuerbach_dist_incenter_ninePointCircle_sq`, `feuerbach_dist_incenter_ninePointCircle` |
| Theorem 3 (lines 166–178): $\lvert I_c N\rvert = \frac{1}{2}R + r_c$ | `feuerbach_dist_excenterC_ninePointCircle_sq`, `feuerbach_dist_excenterC_ninePointCircle`, `feuerbach_dist_excenter_ninePointCircle` |
| Feuerbach tangency conclusions (Abstract lines 75–77; lines 180–182) | `insphere_isIntTangent_ninePointCircle`, `insphere_isIntTangent_and_ne_ninePointCircle_of_not_equilateral`, `ninePointCircle_isExtTangent_exsphereC`, `ninePointCircle_isExtTangent_exsphere`, `feuerbach_theorem` |
| Theorem 4 (lines 186–191): $\lvert OH\rvert^2 = 9R^2 - (a^2 + b^2 + c^2)$ | `dist_circumcenter_orthocenter_sq` |
| Concrete intended-domain check on the $(3, 4, 5)$ right triangle in $\mathbb{R}^2$ | `rightTriangle345`, `feuerbach_rightTriangle345` |

## File Layout

* `Papers/arxiv_1610_03962/TriangleGeometry.lean`: side lengths, circumcenter-origin vectors,
  Hofbauer's distance-squared lemma, Heron's formula, and area-radius identities.
* `Papers/arxiv_1610_03962/TriangleCenters.lean`: circumcenter-origin vector formulas for the
  nine-point center, orthocenter, incenter, and excenter opposite $C$.
* `Papers/arxiv_1610_03962/Feuerbach.lean`: Euler's theorem, Feuerbach's theorem for the incircle
  and all three excircles, the orthocenter distance formula, and the $(3, 4, 5)$ triangle check.

## Formalization Notes

All lemmas, theorems, and proof steps in Franz Hofbauer's *A simple proof of Feuerbach's theorem*
(`arXiv:1610.03962v1`, `main.tex`) are formalized directly as stated without adjustments.

## Source & Attribution

* **Title**: *A simple proof of Feuerbach's theorem*
* **Author**: Franz Hofbauer
* **Source**: `arXiv:1610.03962v1` (<https://arxiv.org/abs/1610.03962>), `main.tex`
* **License**: Public domain dedication under CC0 1.0 (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties.
* **Adaptation notice**: Formalized in Lean 4 from the original LaTeX source; no endorsement by the original author is implied.
