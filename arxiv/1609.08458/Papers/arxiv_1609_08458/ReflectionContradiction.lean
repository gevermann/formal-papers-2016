module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal, "A
   note on the isoperimetric inequality in the plane", arXiv:1609.08458 (v1),
   https://arxiv.org/abs/1609.08458. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1609_08458.TangentTriangle
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Perpendicular-Bisector Reflection and Non-Convexity Contradiction

This module formalizes the core geometric argument of Section 2 (`Proof of Theorem 2.1`,
lines 88–138, Figures 2 and 3 `img4.eps`, `img3.eps`) of Absos Ali Shaikh and Chandan Kumar
Mondal, *"A note on the isoperimetric inequality in the plane"* (`arXiv:1609.08458v1`):

1. **Chord-tangent angle addition (`Figure 2`)**: Given consecutive boundary points `A, B, C`
   with equal chord lengths `dist A B = dist B C > 0` and exterior isosceles tangent triangles
   `△_r AB` (apex `E`) and `△_r BC` (apex `F`), if `∠ E A B > ∠ F B C` then `∠ E A C > ∠ F C A`.
2. **Perpendicular-bisector reflection (`Figure 3`)**: Constructs the explicit affine isometry
   `perpBisectorReflection A C` across the perpendicular bisector of segment `AC`, proving that
   it swaps `A` and `C`, is involutive, preserves distances, angles, curve variation (perimeter),
   Lebesgue area (`volume`), and each open half-plane bounded by line `AC`.
3. **Junction interior-angle excess (`Figure 3`)**: At `A' = σ A = C` (with `C' = σ C = A` and
   `E' = σ E`), replacing the arc `AC` by its reflection produces a boundary corner whose
   interior sector angle equals
   `∠ E' A' C' + ∠ C' A' D = ∠ E A C + ∠ A C D > ∠ F C A + ∠ A C D = π`,
   violating convexity of the reflected region.

## Main declarations

* `Papers.arxiv_1609_08458.perpBisectorReflection`
* `Papers.arxiv_1609_08458.AdjacentTangentTriangles`
* `Papers.arxiv_1609_08458.AdjacentTangentTriangles.angle_EAC_gt_angle_FCA`
* `Papers.arxiv_1609_08458.AdjacentTangentTriangles.junction_interiorAngle_gt_pi`
* `Papers.arxiv_1609_08458.AdjacentTangentTriangles.not_isConvexCorner_reflectedJunction`

## Source correspondence

* `isoperimetric_new_proof.tex`, Section 2 (`Proof of theorem`,
  lines 88–138, Figure 2 `img4.eps`, Figure 3 `img3.eps`).
* See `Papers/arxiv-1609.08458/README.md` (`## Formalization Notes`) for vertex-label notation
  in lines 90 and 111–112 (`σ(B) = B` and `∠ F'BC'`).
-/

public section

open scoped Real EuclideanGeometry

namespace Papers.arxiv_1609_08458

/-! ### 1. Orthogonal Reflection Across a Line and Perpendicular Bisector -/

/-- Norm preservation of the orthogonal hyperplane reflection formula
`x ↦ x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem orthHyperplaneReflection_norm_eq (d x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d‖ = ‖x‖ := by
  by_cases hd : d = 0
  · simp [hd]
  · have hdn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hsq : ‖x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      field_simp [hdn]
      ring
    nlinarith [norm_nonneg (x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d), norm_nonneg x]

/-- Involution property of the orthogonal hyperplane reflection formula. -/
theorem orthHyperplaneReflection_inv (d x : EuclideanSpace ℝ (Fin 2)) :
    (x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d) -
        (2 * inner ℝ (x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d) d / ‖d‖ ^ 2) • d =
      x := by
  by_cases hd : d = 0
  · simp [hd]
  · have hdn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hdd : inner ℝ d d = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
    have hin : inner ℝ (x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d) d = -inner ℝ x d := by
      rw [inner_sub_left, real_inner_smul_left, hdd]
      field_simp [hdn]
      ring
    rw [hin]
    have hsc : 2 * -inner ℝ x d / ‖d‖ ^ 2 = -(2 * inner ℝ x d / ‖d‖ ^ 2) := by ring
    rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Orthogonal linear reflection across the hyperplane `dᗮ` in `EuclideanSpace ℝ (Fin 2)`:
`x ↦ x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d` (reducing to the identity when `d = 0`). -/
@[expose] noncomputable def orthHyperplaneReflection (d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d
  invFun x := x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d
  map_add' x y := by
    rw [inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    rw [real_inner_smul_left, RingHom.id_apply]
    have hsc : 2 * (c * inner ℝ x d) / ‖d‖ ^ 2 = c * (2 * inner ℝ x d / ‖d‖ ^ 2) := by ring
    rw [hsc, mul_smul, smul_sub]
  left_inv := orthHyperplaneReflection_inv d
  right_inv := orthHyperplaneReflection_inv d
  norm_map' := orthHyperplaneReflection_norm_eq d

/-- Evaluation of `orthHyperplaneReflection`. -/
theorem orthHyperplaneReflection_apply (d x : EuclideanSpace ℝ (Fin 2)) :
    orthHyperplaneReflection d x = x - (2 * inner ℝ x d / ‖d‖ ^ 2) • d :=
  rfl

/-- `orthHyperplaneReflection d` negates `d`. -/
theorem orthHyperplaneReflection_self {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) :
    orthHyperplaneReflection d d = -d := by
  rw [orthHyperplaneReflection_apply, real_inner_self_eq_norm_sq]
  have hdn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have htwo : 2 * ‖d‖ ^ 2 / ‖d‖ ^ 2 = 2 := by field_simp [hdn]
  rw [htwo, two_smul]
  abel

/-- Reflection across the perpendicular bisector of segment `AC` in `EuclideanSpace ℝ (Fin 2)`:
`P ↦ midpoint ℝ A C + orthHyperplaneReflection (C - A) (P - midpoint ℝ A C)`. -/
@[expose] noncomputable def perpBisectorReflection (A C : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun P := midpoint ℝ A C + orthHyperplaneReflection (C - A) (P - midpoint ℝ A C)
  invFun P := midpoint ℝ A C + orthHyperplaneReflection (C - A) (P - midpoint ℝ A C)
  linear := orthHyperplaneReflection (C - A)
  map_vadd' P v := by
    change midpoint ℝ A C + orthHyperplaneReflection (C - A) ((v + P) - midpoint ℝ A C) =
      orthHyperplaneReflection (C - A) v +
        (midpoint ℝ A C + orthHyperplaneReflection (C - A) (P - midpoint ℝ A C))
    have hsub : v + P - midpoint ℝ A C = v + (P - midpoint ℝ A C) := by abel
    rw [hsub, map_add]
    abel
  left_inv P := by
    dsimp only
    rw [add_sub_cancel_left]
    change midpoint ℝ A C +
      (orthHyperplaneReflection (C - A)).symm
        ((orthHyperplaneReflection (C - A)) (P - midpoint ℝ A C)) = P
    rw [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  right_inv P := by
    dsimp only
    rw [add_sub_cancel_left]
    change midpoint ℝ A C +
      (orthHyperplaneReflection (C - A))
        ((orthHyperplaneReflection (C - A)).symm (P - midpoint ℝ A C)) = P
    rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
  norm_map x := (orthHyperplaneReflection (C - A)).norm_map' x

/-- Explicit point formula for `perpBisectorReflection A C`. -/
theorem perpBisectorReflection_apply (A C P : EuclideanSpace ℝ (Fin 2)) :
    perpBisectorReflection A C P =
      midpoint ℝ A C +
        ((P - midpoint ℝ A C) -
          (2 * inner ℝ (P - midpoint ℝ A C) (C - A) / ‖C - A‖ ^ 2) • (C - A)) :=
  rfl

/-- Reflecting across the perpendicular bisector of `AC` sends `A` to `C`. -/
theorem perpBisectorReflection_left {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C) :
    perpBisectorReflection A C A = C := by
  have hd : C - A ≠ 0 := sub_ne_zero.mpr hAC.symm
  have hmid : A - midpoint ℝ A C = -(1 / 2 : ℝ) • (C - A) := by
    rw [midpoint_eq_smul_add, smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  rw [perpBisectorReflection_apply]
  have href :
      (A - midpoint ℝ A C) -
        (2 * inner ℝ (A - midpoint ℝ A C) (C - A) / ‖C - A‖ ^ 2) • (C - A) =
      (1 / 2 : ℝ) • (C - A) := by
    calc (A - midpoint ℝ A C) -
          (2 * inner ℝ (A - midpoint ℝ A C) (C - A) / ‖C - A‖ ^ 2) • (C - A)
        = orthHyperplaneReflection (C - A) (A - midpoint ℝ A C) := rfl
      _ = orthHyperplaneReflection (C - A) (-(1 / 2 : ℝ) • (C - A)) := by rw [hmid]
      _ = -(1 / 2 : ℝ) • orthHyperplaneReflection (C - A) (C - A) :=
          map_smul (orthHyperplaneReflection (C - A)) _ _
      _ = -(1 / 2 : ℝ) • -(C - A) := by rw [orthHyperplaneReflection_self hd]
      _ = (1 / 2 : ℝ) • (C - A) := by rw [smul_neg, neg_smul, neg_neg]
  rw [href, midpoint_eq_smul_add, smul_add]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- Reflecting across the perpendicular bisector of `AC` sends `C` to `A`. -/
theorem perpBisectorReflection_right {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C) :
    perpBisectorReflection A C C = A := by
  have hd : C - A ≠ 0 := sub_ne_zero.mpr hAC.symm
  have hmid : C - midpoint ℝ A C = (1 / 2 : ℝ) • (C - A) := by
    rw [midpoint_eq_smul_add, smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  rw [perpBisectorReflection_apply]
  have href :
      (C - midpoint ℝ A C) -
        (2 * inner ℝ (C - midpoint ℝ A C) (C - A) / ‖C - A‖ ^ 2) • (C - A) =
      -(1 / 2 : ℝ) • (C - A) := by
    calc (C - midpoint ℝ A C) -
          (2 * inner ℝ (C - midpoint ℝ A C) (C - A) / ‖C - A‖ ^ 2) • (C - A)
        = orthHyperplaneReflection (C - A) (C - midpoint ℝ A C) := rfl
      _ = orthHyperplaneReflection (C - A) ((1 / 2 : ℝ) • (C - A)) := by rw [hmid]
      _ = (1 / 2 : ℝ) • orthHyperplaneReflection (C - A) (C - A) :=
          map_smul (orthHyperplaneReflection (C - A)) _ _
      _ = (1 / 2 : ℝ) • -(C - A) := by rw [orthHyperplaneReflection_self hd]
      _ = -(1 / 2 : ℝ) • (C - A) := by rw [smul_neg, neg_smul]
  rw [href, midpoint_eq_smul_add, smul_add]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- `perpBisectorReflection A C` is an involution. -/
theorem perpBisectorReflection_involutive (A C P : EuclideanSpace ℝ (Fin 2)) :
    perpBisectorReflection A C (perpBisectorReflection A C P) = P :=
  (perpBisectorReflection A C).symm_apply_apply P

/-- `perpBisectorReflection A C` preserves unoriented Euclidean angles. -/
theorem perpBisectorReflection_angle (A C P Q R : EuclideanSpace ℝ (Fin 2)) :
    ∠ (perpBisectorReflection A C P) (perpBisectorReflection A C Q)
        (perpBisectorReflection A C R) =
      ∠ P Q R :=
  AffineIsometry.angle_map (perpBisectorReflection A C).toAffineIsometry P Q R

/-- `perpBisectorReflection A C` preserves distances. -/
theorem perpBisectorReflection_dist (A C P Q : EuclideanSpace ℝ (Fin 2)) :
    dist (perpBisectorReflection A C P) (perpBisectorReflection A C Q) = dist P Q :=
  (perpBisectorReflection A C).dist_map P Q

/-- `perpBisectorReflection A C` preserves the 1D variation (arclength) of any curve. -/
theorem perpBisectorReflection_eVariationOn (A C : EuclideanSpace ℝ (Fin 2))
    (η : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) :
    eVariationOn (perpBisectorReflection A C ∘ η) s = eVariationOn η s := by
  simp only [eVariationOn, Function.comp_apply,
    (perpBisectorReflection A C).isometry.edist_eq]

/-- `perpBisectorReflection A C` preserves the 2D Lebesgue measure (`MeasureTheory.volume`) of
every set `S ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem perpBisectorReflection_volume (A C : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume ((perpBisectorReflection A C) '' S) = MeasureTheory.volume S := by
  have hmp : MeasureTheory.MeasurePreserving (perpBisectorReflection A C).symm :=
    (perpBisectorReflection A C).symm.measurePreserving
  have himg : (perpBisectorReflection A C) '' S = (perpBisectorReflection A C).symm ⁻¹' S :=
    congrFun (Set.image_eq_preimage_of_inverse
      (fun x ↦ (perpBisectorReflection A C).symm_apply_apply x)
      (fun x ↦ (perpBisectorReflection A C).apply_symm_apply x)) S
  rw [himg]
  exact hmp.measure_preimage_emb
    (perpBisectorReflection A C).symm.toHomeomorph.measurableEmbedding S

/-- `perpBisectorReflection A C` preserves the signed orientation `planeDet (C - A) (P - A)`
relative to line `AC` (mapping each half-plane bounded by line `AC` onto itself). -/
theorem perpBisectorReflection_preserves_halfPlane (A C P : EuclideanSpace ℝ (Fin 2)) :
    planeDet (C - A) (perpBisectorReflection A C P - A) = planeDet (C - A) (P - A) := by
  have hvec : perpBisectorReflection A C P - A =
      (P - A) - (2 * inner ℝ (P - midpoint ℝ A C) (C - A) / ‖C - A‖ ^ 2) • (C - A) := by
    rw [perpBisectorReflection_apply]
    abel
  rw [hvec, sub_eq_add_neg (P - A), planeDet_add_right, planeDet_neg_right,
    planeDet_smul_right, planeDet_self, mul_zero, neg_zero, add_zero]

/-! ### 2. Consecutive Tangent Triangles and Junction Non-Convexity -/

/-- Two consecutive isosceles tangent triangles `△_r AB` (apex `E`) and `△_r BC` (apex `F`) of
equal base length `dist A B = dist B C = r` along a convex curve smooth at `C` (with left-hand
tangent ray `CD` opposite to `CF`), arranged as in Figures 2 and 3 of `arXiv:1609.08458v1`. -/
structure AdjacentTangentTriangles where
  /-- First boundary point `A`. -/
  ptA : EuclideanSpace ℝ (Fin 2)
  /-- Middle boundary point `B`. -/
  ptB : EuclideanSpace ℝ (Fin 2)
  /-- Third boundary point `C`. -/
  ptC : EuclideanSpace ℝ (Fin 2)
  /-- Tangent intersection `E` for `△_r AB`. -/
  apexE : EuclideanSpace ℝ (Fin 2)
  /-- Tangent intersection `F` for `△_r BC`. -/
  apexF : EuclideanSpace ℝ (Fin 2)
  /-- Point `D` along the left-hand tangent ray at `C`. -/
  leftTanD : EuclideanSpace ℝ (Fin 2)
  /-- `A` and `B` are distinct. -/
  ptA_ne_ptB : ptA ≠ ptB
  /-- `A` and `C` are distinct. -/
  ptA_ne_ptC : ptA ≠ ptC
  /-- Equal base lengths `dist A B = dist B C`. -/
  equal_base : dist ptA ptB = dist ptB ptC
  /-- `△ ABE` is isosceles (`dist E A = dist E B`). -/
  isosceles_AB : dist apexE ptA = dist apexE ptB
  /-- `△ BCF` is isosceles (`dist F C = dist F B`). -/
  isosceles_BC : dist apexF ptC = dist apexF ptB
  /-- `B - A` lies strictly in the convex sector from `E - A` to `C - A` (Figure 2). -/
  sector_at_A :
    0 < planeDet (apexE - ptA) (ptB - ptA) ∧
    0 < planeDet (ptB - ptA) (ptC - ptA) ∧
    0 < planeDet (apexE - ptA) (ptC - ptA)
  /-- `B - C` lies strictly in the convex sector from `A - C` to `F - C` (Figure 2). -/
  sector_at_C :
    0 < planeDet (ptA - ptC) (ptB - ptC) ∧
    0 < planeDet (ptB - ptC) (apexF - ptC) ∧
    0 < planeDet (ptA - ptC) (apexF - ptC)
  /-- `C` is a smooth point with left-hand tangent `CD` opposite to right-hand tangent `CF`
  (`D - C = -t • (F - C)` for some `t > 0`). -/
  smooth_at_C : ∃ t : ℝ, 0 < t ∧ leftTanD - ptC = -t • (apexF - ptC)

namespace AdjacentTangentTriangles

/-- The first tangent triangle `△_r AB`. -/
@[expose] def triAB (cfg : AdjacentTangentTriangles) : TangentTriangle where
  baseA := cfg.ptA
  baseB := cfg.ptB
  apexE := cfg.apexE
  noncollinear := by
    intro hcol
    have hdet0 : planeDet (cfg.apexE - cfg.ptA) (cfg.ptB - cfg.ptA) = 0 := by
      have hset : ({cfg.ptA, cfg.ptB, cfg.apexE} : Set _) = {cfg.apexE, cfg.ptA, cfg.ptB} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset] at hcol
      rcases (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).mp hcol
        with h1 | h2 | h3 | h4
      · have hEA : cfg.apexE - cfg.ptA = 0 := sub_eq_zero.mpr h1
        have hdet := cfg.sector_at_A.1
        rw [hEA, planeDet_apply] at hdet
        simp at hdet
      · exact False.elim (cfg.ptA_ne_ptB h2.symm)
      · change InnerProductGeometry.angle (cfg.apexE - cfg.ptA) (cfg.ptB - cfg.ptA) = 0 at h3
        have hsq := planeDet_sq_eq_sin_angle_sq (cfg.apexE - cfg.ptA) (cfg.ptB - cfg.ptA)
        rw [h3, Real.sin_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sq_eq_zero_iff] at hsq
        exact hsq
      · change InnerProductGeometry.angle (cfg.apexE - cfg.ptA) (cfg.ptB - cfg.ptA) = π at h4
        have hsq := planeDet_sq_eq_sin_angle_sq (cfg.apexE - cfg.ptA) (cfg.ptB - cfg.ptA)
        rw [h4, Real.sin_pi, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sq_eq_zero_iff] at hsq
        exact hsq
    linarith [cfg.sector_at_A.1]

/-- The second tangent triangle `△_r BC`. -/
@[expose] def triBC (cfg : AdjacentTangentTriangles) : TangentTriangle where
  baseA := cfg.ptB
  baseB := cfg.ptC
  apexE := cfg.apexF
  noncollinear := by
    intro hcol
    have hBC_ne : cfg.ptB ≠ cfg.ptC := by
      intro h
      apply cfg.ptA_ne_ptB
      rw [← dist_eq_zero, cfg.equal_base, h, dist_self]
    have hdet0 : planeDet (cfg.ptB - cfg.ptC) (cfg.apexF - cfg.ptC) = 0 := by
      rcases (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).mp hcol
        with h1 | h2 | h3 | h4
      · exact False.elim (hBC_ne h1)
      · have hFC : cfg.apexF - cfg.ptC = 0 := sub_eq_zero.mpr h2
        have hdet := cfg.sector_at_C.2.1
        rw [hFC, planeDet_apply] at hdet
        simp at hdet
      · change InnerProductGeometry.angle (cfg.ptB - cfg.ptC) (cfg.apexF - cfg.ptC) = 0 at h3
        have hsq := planeDet_sq_eq_sin_angle_sq (cfg.ptB - cfg.ptC) (cfg.apexF - cfg.ptC)
        rw [h3, Real.sin_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sq_eq_zero_iff] at hsq
        exact hsq
      · change InnerProductGeometry.angle (cfg.ptB - cfg.ptC) (cfg.apexF - cfg.ptC) = π at h4
        have hsq := planeDet_sq_eq_sin_angle_sq (cfg.ptB - cfg.ptC) (cfg.apexF - cfg.ptC)
        rw [h4, Real.sin_pi, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sq_eq_zero_iff] at hsq
        exact hsq
    linarith [cfg.sector_at_C.2.1]

/-- First base vertex of `cfg.triAB`. -/
@[simp]
theorem triAB_baseA (cfg : AdjacentTangentTriangles) : cfg.triAB.baseA = cfg.ptA := rfl

/-- Second base vertex of `cfg.triAB`. -/
@[simp]
theorem triAB_baseB (cfg : AdjacentTangentTriangles) : cfg.triAB.baseB = cfg.ptB := rfl

/-- Apex vertex of `cfg.triAB`. -/
@[simp]
theorem triAB_apexE (cfg : AdjacentTangentTriangles) : cfg.triAB.apexE = cfg.apexE := rfl

/-- First base vertex of `cfg.triBC`. -/
@[simp]
theorem triBC_baseA (cfg : AdjacentTangentTriangles) : cfg.triBC.baseA = cfg.ptB := rfl

/-- Second base vertex of `cfg.triBC`. -/
@[simp]
theorem triBC_baseB (cfg : AdjacentTangentTriangles) : cfg.triBC.baseB = cfg.ptC := rfl

/-- Apex vertex of `cfg.triBC`. -/
@[simp]
theorem triBC_apexE (cfg : AdjacentTangentTriangles) : cfg.triBC.apexE = cfg.apexF := rfl

/-- Isosceles property of `△ ABC` (`dist A B = dist B C`): `∠ B A C = ∠ B C A`
(`Proof of Theorem 2.1`, line 88). -/
theorem angle_BAC_eq_angle_BCA (cfg : AdjacentTangentTriangles) :
    ∠ cfg.ptB cfg.ptA cfg.ptC = ∠ cfg.ptB cfg.ptC cfg.ptA := by
  have hdist : dist cfg.ptB cfg.ptA = dist cfg.ptB cfg.ptC := by
    rw [dist_comm]
    exact cfg.equal_base
  exact EuclideanGeometry.angle_eq_angle_of_dist_eq hdist

/-- Sector angle addition at `A`: `∠ E A B + ∠ B A C = ∠ E A C`. -/
theorem angle_EAB_add_angle_BAC (cfg : AdjacentTangentTriangles) :
    ∠ cfg.apexE cfg.ptA cfg.ptB + ∠ cfg.ptB cfg.ptA cfg.ptC =
      ∠ cfg.apexE cfg.ptA cfg.ptC :=
  angle_add_angle_eq_of_planeDet_pos
    cfg.sector_at_A.1 cfg.sector_at_A.2.1 cfg.sector_at_A.2.2

/-- Sector angle addition at `C`: `∠ F C B + ∠ B C A = ∠ F C A`. -/
theorem angle_FCB_add_angle_BCA (cfg : AdjacentTangentTriangles) :
    ∠ cfg.apexF cfg.ptC cfg.ptB + ∠ cfg.ptB cfg.ptC cfg.ptA =
      ∠ cfg.apexF cfg.ptC cfg.ptA := by
  rw [EuclideanGeometry.angle_comm cfg.apexF cfg.ptC cfg.ptB,
    EuclideanGeometry.angle_comm cfg.ptB cfg.ptC cfg.ptA,
    EuclideanGeometry.angle_comm cfg.apexF cfg.ptC cfg.ptA,
    add_comm]
  exact angle_add_angle_eq_of_planeDet_pos
    cfg.sector_at_C.1 cfg.sector_at_C.2.1 cfg.sector_at_C.2.2

/-- Core angle inequality (`Proof of Theorem 2.1`, line 89):
from `∠ E A B > ∠ F B C` and isosceles `△ BCF` and `△ ABC`, deduce `∠ E A C > ∠ F C A`. -/
theorem angle_EAC_gt_angle_FCA (cfg : AdjacentTangentTriangles)
    (hgt : ∠ cfg.apexF cfg.ptB cfg.ptC < ∠ cfg.apexE cfg.ptA cfg.ptB) :
    ∠ cfg.apexF cfg.ptC cfg.ptA < ∠ cfg.apexE cfg.ptA cfg.ptC := by
  have hFCB : ∠ cfg.apexF cfg.ptC cfg.ptB = ∠ cfg.apexF cfg.ptB cfg.ptC :=
    EuclideanGeometry.angle_eq_angle_of_dist_eq cfg.isosceles_BC
  have h1 := cfg.angle_EAB_add_angle_BAC
  have h2 := cfg.angle_FCB_add_angle_BCA
  have h3 := cfg.angle_BAC_eq_angle_BCA
  linarith

/-- Straight-angle decomposition at the smooth boundary point `C`: `∠ F C A + ∠ A C D = π`
(`Proof of Theorem 2.1`, line 116). -/
theorem angle_FCA_add_angle_ACD_eq_pi (cfg : AdjacentTangentTriangles) :
    ∠ cfg.apexF cfg.ptC cfg.ptA + ∠ cfg.ptA cfg.ptC cfg.leftTanD = π := by
  obtain ⟨t, ht, hD⟩ := cfg.smooth_at_C
  have hF_ne : cfg.apexF - cfg.ptC ≠ 0 := by
    intro h0
    have hdet := cfg.sector_at_C.2.1
    rw [h0, planeDet_apply] at hdet
    simp at hdet
  have hopp : InnerProductGeometry.angle (cfg.apexF - cfg.ptC) (cfg.leftTanD - cfg.ptC) = π := by
    rw [hD, InnerProductGeometry.angle_smul_right_of_neg _ _ (neg_lt_zero.mpr ht),
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hF_ne, sub_zero]
  rw [EuclideanGeometry.angle_comm cfg.ptA cfg.ptC cfg.leftTanD]
  exact InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (cfg.ptA - cfg.ptC) hopp

/-- The reflection `σ` across the perpendicular bisector of `AC` (`Proof of Theorem 2.1`,
line 90). -/
@[expose] noncomputable def reflection (cfg : AdjacentTangentTriangles) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  perpBisectorReflection cfg.ptA cfg.ptC

/-- Image `A' = σ(A) = C`. -/
theorem reflection_ptA (cfg : AdjacentTangentTriangles) :
    cfg.reflection cfg.ptA = cfg.ptC :=
  perpBisectorReflection_left cfg.ptA_ne_ptC

/-- Image `C' = σ(C) = A`. -/
theorem reflection_ptC (cfg : AdjacentTangentTriangles) :
    cfg.reflection cfg.ptC = cfg.ptA :=
  perpBisectorReflection_right cfg.ptA_ne_ptC

/-- Image `E' = σ(E)`. -/
@[expose] noncomputable def ptE' (cfg : AdjacentTangentTriangles) : EuclideanSpace ℝ (Fin 2) :=
  cfg.reflection cfg.apexE

/-- Equality of reflected angle `∠ E' A' C' = ∠ E A C` (`Proof of Theorem 2.1`, line 112). -/
theorem angle_E'A'C'_eq_angle_EAC (cfg : AdjacentTangentTriangles) :
    ∠ cfg.ptE' (cfg.reflection cfg.ptA) (cfg.reflection cfg.ptC) =
      ∠ cfg.apexE cfg.ptA cfg.ptC :=
  perpBisectorReflection_angle cfg.ptA cfg.ptC cfg.apexE cfg.ptA cfg.ptC

/-- Strict angle excess at the junction `A' = C` (`Proof of Theorem 2.1`, lines 115–118):
`π = ∠ F C A + ∠ A C D < ∠ E' A' C' + ∠ C' A' D`. -/
theorem junction_angle_sum_gt_pi (cfg : AdjacentTangentTriangles)
    (hgt : ∠ cfg.apexF cfg.ptB cfg.ptC < ∠ cfg.apexE cfg.ptA cfg.ptB) :
    π <
      ∠ cfg.ptE' (cfg.reflection cfg.ptA) (cfg.reflection cfg.ptC) +
        ∠ (cfg.reflection cfg.ptC) (cfg.reflection cfg.ptA) cfg.leftTanD := by
  rw [cfg.angle_E'A'C'_eq_angle_EAC, cfg.reflection_ptA, cfg.reflection_ptC]
  have h1 := cfg.angle_EAC_gt_angle_FCA hgt
  have h2 := cfg.angle_FCA_add_angle_ACD_eq_pi
  linarith

/-- The boundary corner at `A' = C` after reflecting the arc `AC` across its perpendicular
bisector, with left-hand tangent direction `D - A'` and right-hand tangent direction `E' - A'`. -/
@[expose]
noncomputable def reflectedJunctionCorner (cfg : AdjacentTangentTriangles) : TangentCorner where
  vertex := cfg.reflection cfg.ptA
  leftDir := cfg.leftTanD - cfg.reflection cfg.ptA
  rightDir := cfg.ptE' - cfg.reflection cfg.ptA
  leftDir_ne_zero := by
    rw [cfg.reflection_ptA]
    obtain ⟨t, ht, hD⟩ := cfg.smooth_at_C
    rw [hD]
    intro h0
    have hF0 : cfg.apexF - cfg.ptC = 0 := by
      have hsc :
          (-t)⁻¹ • (-t • (cfg.apexF - cfg.ptC)) = (-t)⁻¹ • (0 : EuclideanSpace ℝ (Fin 2)) :=
        congrArg ((-t)⁻¹ • ·) h0
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr ht.ne'), one_smul, smul_zero] at hsc
      exact hsc
    have hdet := cfg.sector_at_C.2.1
    rw [hF0, planeDet_apply] at hdet
    simp at hdet
  rightDir_ne_zero := by
    intro h0
    have hdist : dist cfg.ptE' (cfg.reflection cfg.ptA) = 0 := by
      rw [dist_eq_norm, h0, norm_zero]
    dsimp only [ptE', reflection] at hdist
    rw [perpBisectorReflection_dist, dist_eq_norm] at hdist
    have hEA : cfg.apexE - cfg.ptA = 0 := norm_eq_zero.mp hdist
    have hdet := cfg.sector_at_A.1
    rw [hEA, planeDet_apply] at hdet
    simp at hdet

/-- The interior sector angle at the reflected junction `A' = C` equals
`∠ E' A' C' + ∠ C' A' D` and strictly exceeds `π` (`Proof of Theorem 2.1`, lines 115–138). -/
theorem junction_interiorAngle_gt_pi (cfg : AdjacentTangentTriangles)
    (hgt : ∠ cfg.apexF cfg.ptB cfg.ptC < ∠ cfg.apexE cfg.ptA cfg.ptB) :
    cfg.reflectedJunctionCorner.interiorAngle =
      ∠ cfg.ptE' (cfg.reflection cfg.ptA) (cfg.reflection cfg.ptC) +
        ∠ (cfg.reflection cfg.ptC) (cfg.reflection cfg.ptA) cfg.leftTanD ∧
    π < cfg.reflectedJunctionCorner.interiorAngle := by
  set vL := cfg.leftTanD - cfg.reflection cfg.ptA
  set w := cfg.reflection cfg.ptC - cfg.reflection cfg.ptA
  set vR := cfg.ptE' - cfg.reflection cfg.ptA
  have hvL0 : vL ≠ 0 := cfg.reflectedJunctionCorner.leftDir_ne_zero
  have hvR0 : vR ≠ 0 := cfg.reflectedJunctionCorner.rightDir_ne_zero
  have hLw : 0 < planeDet vL w := by
    dsimp only [vL, w]
    rw [cfg.reflection_ptA, cfg.reflection_ptC]
    obtain ⟨t, ht, hD⟩ := cfg.smooth_at_C
    rw [hD, planeDet_smul_left, planeDet_swap]
    have hACF := cfg.sector_at_C.2.2
    nlinarith
  have hwR : 0 < planeDet w vR := by
    dsimp only [w, vR, ptE']
    rw [cfg.reflection_ptA, cfg.reflection_ptC]
    have h1 : cfg.reflection cfg.apexE - cfg.ptC =
        (cfg.reflection cfg.apexE - cfg.ptA) - (cfg.ptC - cfg.ptA) := by abel
    have h2 : cfg.ptA - cfg.ptC = -(cfg.ptC - cfg.ptA) := by abel
    rw [h1, h2, planeDet_neg_left, sub_eq_add_neg (cfg.reflection cfg.apexE - cfg.ptA),
      planeDet_add_right, planeDet_neg_right, planeDet_self, neg_zero, add_zero]
    change 0 <
      -planeDet (cfg.ptC - cfg.ptA) (perpBisectorReflection cfg.ptA cfg.ptC cfg.apexE - cfg.ptA)
    rw [perpBisectorReflection_preserves_halfPlane, planeDet_swap]
    linarith [cfg.sector_at_A.2.2]
  have hang_sum :
      InnerProductGeometry.angle vL w + InnerProductGeometry.angle w vR =
        ∠ cfg.ptE' (cfg.reflection cfg.ptA) (cfg.reflection cfg.ptC) +
          ∠ (cfg.reflection cfg.ptC) (cfg.reflection cfg.ptA) cfg.leftTanD := by
    have h1 : InnerProductGeometry.angle vL w =
        ∠ (cfg.reflection cfg.ptC) (cfg.reflection cfg.ptA) cfg.leftTanD := by
      rw [EuclideanGeometry.angle_comm]
      rfl
    have h2 : InnerProductGeometry.angle w vR =
        ∠ cfg.ptE' (cfg.reflection cfg.ptA) (cfg.reflection cfg.ptC) := by
      rw [EuclideanGeometry.angle_comm]
      rfl
    linarith
  have hang_gt : π < InnerProductGeometry.angle vL w + InnerProductGeometry.angle w vR := by
    rw [hang_sum]
    exact cfg.junction_angle_sum_gt_pi hgt
  have hLR_neg : planeDet vL vR < 0 := by
    by_contra hge
    have hnonneg : 0 ≤ planeDet vL vR := not_lt.mp hge
    rcases eq_or_lt_of_le hnonneg with heq0 | hpos
    · have hsin_sq := planeDet_sq_eq_sin_angle_sq vL vR
      rw [← heq0, zero_pow (by norm_num : 2 ≠ 0), eq_comm, sq_eq_zero_iff] at hsin_sq
      have hvL_ne : ‖vL‖ ≠ 0 := norm_ne_zero_iff.mpr hvL0
      have hvR_ne : ‖vR‖ ≠ 0 := norm_ne_zero_iff.mpr hvR0
      have hsin0 : Real.sin (InnerProductGeometry.angle vL vR) = 0 := by
        rcases mul_eq_zero.mp hsin_sq with h12 | hs
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact False.elim (hvL_ne h1)
          · exact False.elim (hvR_ne h2)
        · exact hs
      have h0_or_pi :
          InnerProductGeometry.angle vL vR = 0 ∨ InnerProductGeometry.angle vL vR = π := by
        by_contra hneither
        push Not at hneither
        have hpos_sin : 0 < Real.sin (InnerProductGeometry.angle vL vR) :=
          Real.sin_pos_of_pos_of_lt_pi
            (lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) hneither.1.symm)
            (lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) hneither.2)
        linarith
      rcases h0_or_pi with h0 | hpi
      · obtain ⟨_, c, hc, hvc⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0
        rw [hvc, planeDet_smul_right, planeDet_swap vL w] at hwR
        nlinarith
      · have hpi_sum := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi w hpi
        rw [InnerProductGeometry.angle_comm vR w] at hpi_sum
        linarith
    · have hadd := angle_add_angle_eq_of_planeDet_pos hLw hwR hpos
      have hle := InnerProductGeometry.angle_le_pi vL vR
      linarith
  obtain ⟨hsec, hgt_pi⟩ := sectorAngle_eq_angle_add_angle_of_reflex hLw hwR hLR_neg
  refine ⟨?_, ?_⟩
  · rw [TangentCorner.interiorAngle_def]
    dsimp only [reflectedJunctionCorner]
    rw [hsec, hang_sum]
  · rw [TangentCorner.interiorAngle_def]
    dsimp only [reflectedJunctionCorner]
    exact hgt_pi

/-- The reflected boundary corner at `A' = C` fails the convexity condition (`interiorAngle > π`),
yielding the contradiction in `Proof of Theorem 2.1` (lines 138–139). -/
theorem not_isConvexCorner_reflectedJunction (cfg : AdjacentTangentTriangles)
    (hgt : ∠ cfg.apexF cfg.ptB cfg.ptC < ∠ cfg.apexE cfg.ptA cfg.ptB) :
    ¬ cfg.reflectedJunctionCorner.IsConvexCorner := by
  rw [TangentCorner.isConvexCorner_iff, not_le]
  exact (cfg.junction_interiorAngle_gt_pi hgt).2

end AdjacentTangentTriangles

end Papers.arxiv_1609_08458
