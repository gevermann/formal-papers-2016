# A Note on the Isoperimetric Inequality in the Plane (`arXiv:1609.08458v1`)

Lean 4 formalization of Absos Ali Shaikh and Chandan Kumar Mondal, *"A note on the isoperimetric inequality in the plane"*, `arXiv:1609.08458v1` (`math.HO`), checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor notation discrepancies observed in the compiled TeX source `isoperimetric_new_proof.tex` (`arXiv:1609.08458v1`, Absos Ali Shaikh and Chandan Kumar Mondal, *"A note on the isoperimetric inequality in the plane"*).

### 1. Vertex Relabeling Under Perpendicular-Bisector Reflection (`Proof of Theorem 2.1`, lines 90, 111–112)

* **Source location**: `isoperimetric_new_proof.tex`, Section 2 (`Proof of theorem`), lines 90 and 111–112 (`arXiv:1609.08458v1`).
* **Note**: In line 90, the text reflects the region `ACFBE` across the perpendicular bisector `σ` of chord `AC`, sending `A ↦ A' = C`, `C ↦ C' = A`, `E ↦ E'`, `F ↦ F'`, and `B ↦ B` (since `dist B A = dist B C`, `B` lies on the perpendicular bisector of `AC` and is fixed by `σ`). In line 111, the text writes:
  > `∠ FCB = ∠ F'BC' < ∠ E'A'B`
  and then concludes in line 112:
  > `∠ FCA = ∠ F'C'A' < ∠ E'A'C' = ∠ EAC`.
  Because `σ(C) = C'` and `σ(B) = B`, the isometry `σ` maps `∠ FCB` to `∠ F'C'B` (with vertex `C' = A`), rather than `∠ F'BC'` (with vertex `B`), unless `△ FBC` is also invoked to equate `∠ F'C'B = ∠ F'BC'`.
* **Formalization treatment**: In `Papers/arxiv-1609.08458/ReflectionContradiction.lean` (`AdjacentTangentTriangles.angle_EAC_gt_angle_FCA`, `angle_E'A'C'_eq_angle_EAC`, and `junction_angle_sum_gt_pi`), we prove `∠ F C A < ∠ E A C` directly before reflection via `∠ F C B = ∠ F B C < ∠ E A B` and `∠ B C A = ∠ B A C`, and then apply `perpBisectorReflection_angle` to deduce `∠ E' A' C' = ∠ E A C > ∠ F C A` without introducing the intermediate point `F'`.

## Source & Attribution

* **Title**: *A note on the isoperimetric inequality in the plane*
* **Authors**: Absos Ali Shaikh, Chandan Kumar Mondal
* **Identifier**: `arXiv:1609.08458` (`v1`, `math.HO`), <https://arxiv.org/abs/1609.08458>
* **Compiled source**: `isoperimetric_new_proof.tex` (`v1`, 196 lines) and figures `img1.eps`, `img4.eps`, `img3.eps`
* **License & Copyright**: Original paper copyright (c) 2016 the author(s), licensed under the Creative Commons Attribution 4.0 International License (**CC BY 4.0**, <https://creativecommons.org/licenses/by/4.0/>; full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>). The original work is provided without warranties; see the license legalcode for warranty disclaimers and liability terms.
* **Adaptation Notice**: This Lean 4 formalization is an AI-generated adapted work translating and formalizing the mathematical definitions, geometric arguments, and main theorem of `arXiv:1609.08458v1` into Lean 4. No endorsement by the original authors is implied.

## Mathematical Scope & Structure

All declarations reside in `namespace Papers.arxiv_1609_08458` and build on canonical carriers from `Mathlib` and `TauCeti` (`EuclideanSpace ℝ (Fin 2)`, `ℂ`, `EuclideanGeometry.angle`, `AffineIsometryEquiv`, `TauCeti.filledHull`, `TauCeti.rectifiableSignedArea`).

Note on proof architecture: the unconditional planar isoperimetric inequality and circle equality theorems (`isoperimetric_inequality`, `isoperimetric_equality_iff_sphere`, `isoperimetric_inequality_complex`, `isoperimetric_equality_iff_sphere_complex`, and `isoperimetric_inside_eq_ball_of_eq_complex`) are proved unconditionally via `TauCeti`'s Green/Jordan signed-area and Fourier/Wirtinger isoperimetric theorems, separately from the Shaikh–Mondal reflection-and-congruent-tangents conditional extremal reduction in `shaikh_mondal_extremal_circle`.

1. **`Papers/arxiv-1609.08458/TangentTriangle.lean`** (`Section 2`, `Preliminaries`, lines 69–82, Figure 1 `img1.eps`):
   * `planeDet`: signed planar area determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`, Lagrange's identity, and collinearity/sine-angle characterizations.
   * `sectorAngle`: interior sector angle in `[0, 2π)` measured counterclockwise from a left-hand tangent direction to a right-hand tangent direction around the enclosed region.
   * `TangentCorner`: boundary vertex with left-hand and right-hand tangent rays, convexity (`sectorAngle ≤ π`), and smoothness (`sectorAngle = π`).
   * `TangentTriangle`: tangent triangle `△_l AB` formed by two boundary points `A, B` of chord length `l = dist A B > 0` and the tangent intersection `E`, with `IsIsosceles`, `Congruent`, base-angle equality (`IsIsosceles.baseAngles_eq`), equal-base congruence criterion (`IsIsosceles.congruent_iff_leftBaseAngle_eq`), and strict base-angle inequality (`IsIsosceles.strict_baseAngle_of_not_congruent`).

2. **`Papers/arxiv-1609.08458/ReflectionContradiction.lean`** (`Section 2`, `Proof of theorem`, lines 88–138, Figures 2 and 3 `img4.eps`, `img3.eps`):
   * `perpBisectorReflection`: explicit affine isometry across the perpendicular bisector of segment `AC` in `EuclideanSpace ℝ (Fin 2)`, proving `perpBisectorReflection A C A = C`, `perpBisectorReflection A C C = A`, involutivity, preservation of Euclidean angles, distances, 1D curve variation (`eVariationOn`), 2D Lebesgue measure (`MeasureTheory.volume`), and each open half-plane bounded by line `AC`.
   * `AdjacentTangentTriangles`: consecutive equal-base isosceles tangent triangles `△_r AB` (apex `E`) and `△_r BC` (apex `F`) at a smooth point `C` (with left-hand tangent ray `CD` opposite to `CF`).
   * `AdjacentTangentTriangles.angle_EAC_gt_angle_FCA`: proves `∠ E A B > ∠ F B C → ∠ E A C > ∠ F C A`.
   * `AdjacentTangentTriangles.junction_interiorAngle_gt_pi` and `not_isConvexCorner_reflectedJunction`: proves that reflecting the arc `AC` across its perpendicular bisector creates a boundary corner at `A' = C` whose interior sector angle equals `∠ E' A' C' + ∠ C' A' D = ∠ E A C + ∠ A C D > ∠ F C A + ∠ A C D = π`, refuting convexity of the reflected region.

3. **`Papers/arxiv-1609.08458/CircleFromCongruentTangents.lean`** (`Section 2`, `Proof of theorem`, line 139):
   * `chordAngle_eq_of_congruent_isosceles_tangentTriangles`: proves that congruent adjacent isosceles tangent triangles at a smooth boundary point force a constant chord turning angle `∠ A B C = π - 2 α`.
   * `exists_sphere_equal_chord_chain` and `subset_sphere_of_dense_equal_chord_chains`: proves that equal-chord chains with constant convex turning angle lie on a common circle `Metric.sphere O R` (`0 < R`), and that any curve trace approximated densely by such chains is contained in a single circle.

4. **`Papers/arxiv-1609.08458/IsoperimetricInequality.lean`** (`Section 2`, `Theorem 2.1`, lines 61–65 and 85–140):
   * `shaikh_mondal_extremal_circle`: combines `not_isConvexCorner_reflectedJunction` and `subset_sphere_of_dense_equal_chord_chains` to formalize the Shaikh–Mondal conditional extremal reduction from preservation of convexity under perpendicular-bisector reflections to congruence of all equal-base tangent triangles and circularity.
   * `isoperimetric_inequality_complex`, `isoperimetric_equality_iff_sphere_complex`, `isoperimetric_inside_eq_ball_of_eq_complex`: unconditional planar isoperimetric inequality `4 * π * A ≤ L ^ 2` and circle equality characterization for simple closed rectifiable curves in `ℂ`.
   * `planeToComplex`, `isoperimetric_inequality`, `isoperimetric_equality_iff_sphere`: isometric transfer to `EuclideanSpace ℝ (Fin 2)`.
   * Concrete non-vacuity witnesses (`ellipse_strict_isoperimetric_inequality` directly via `isoperimetric_inequality` and `isoperimetric_equality_iff_sphere` on the `2 × 1` ellipse, `noncongruentAdjacentWitness`, and `noncongruentAdjacentWitness_not_convex`).
