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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tangent Rays, Interior Sector Angles, and Tangent Triangles in the Plane

This module formalizes the foundational planar geometry notions from Section 2 (`Preliminaries`)
of Absos Ali Shaikh and Chandan Kumar Mondal, *"A note on the isoperimetric inequality in the
plane"* (`arXiv:1609.08458v1`):

* `planeDet`: the signed 2D area determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`,
  together with Lagrange's identity and angle/collinearity characterizations.
* `sectorAngle`: the interior angle in `[0, 2π)` swept counterclockwise from a left-hand tangent
  direction `vL` to a right-hand tangent direction `vR` around the enclosed planar region.
* `TangentCorner`: a boundary vertex `P` equipped with nonzero left-hand and right-hand tangent
  ray vectors, together with convexity (`sectorAngle ≤ π`) and smoothness (`sectorAngle = π`).
* `TangentTriangle`: the tangent triangle `△_l AB` formed by two boundary points `A, B` of chord
  length `l = dist A B > 0` and the intersection `E` of their tangent lines, along with
  `IsIsosceles`, `Congruent`, base-angle equality, and the equal-base congruence criterion.

## Main declarations

* `Papers.arxiv_1609_08458.planeDet`
* `Papers.arxiv_1609_08458.sectorAngle`
* `Papers.arxiv_1609_08458.TangentCorner`
* `Papers.arxiv_1609_08458.TangentTriangle`
* `Papers.arxiv_1609_08458.TangentTriangle.IsIsosceles.baseAngles_eq`
* `Papers.arxiv_1609_08458.TangentTriangle.IsIsosceles.congruent_iff_leftBaseAngle_eq`

## Source correspondence

* `isoperimetric_new_proof.tex`, Section 2 (`Preliminaries`,
  lines 69–82, Figure 1 `img1.eps`).
-/

public section

open scoped Real EuclideanGeometry

namespace Papers.arxiv_1609_08458

/-! ### 1. Planar Determinant and Sector Angles -/

/-- The signed 2D determinant `u₀ v₁ - u₁ v₀` of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planeDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- Definitional unfolding of `planeDet`. -/
theorem planeDet_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 :=
  rfl

/-- Evaluation of `planeDet`. -/
@[simp, grind =]
theorem planeDet_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 :=
  rfl

/-- `planeDet` vanishes on identical arguments. -/
theorem planeDet_self (u : EuclideanSpace ℝ (Fin 2)) : planeDet u u = 0 := by
  simp only [planeDet_apply]
  ring

/-- `planeDet` is skew-symmetric. -/
theorem planeDet_swap (u v : EuclideanSpace ℝ (Fin 2)) : planeDet v u = -planeDet u v := by
  simp only [planeDet_apply]
  ring

/-- `planeDet` is linear in the left argument (`add`). -/
theorem planeDet_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (u₁ + u₂) v = planeDet u₁ v + planeDet u₂ v := by
  simp only [planeDet_apply, PiLp.add_apply]
  ring

/-- `planeDet` is linear in the right argument (`add`). -/
theorem planeDet_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (v₁ + v₂) = planeDet u v₁ + planeDet u v₂ := by
  simp only [planeDet_apply, PiLp.add_apply]
  ring

/-- `planeDet` is linear in the left argument (`smul`). -/
theorem planeDet_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (c • u) v = c * planeDet u v := by
  simp only [planeDet_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `planeDet` is linear in the right argument (`smul`). -/
theorem planeDet_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (c • v) = c * planeDet u v := by
  simp only [planeDet_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `planeDet` is invariant under negation of both arguments. -/
theorem planeDet_neg_neg (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (-u) (-v) = planeDet u v := by
  simp only [planeDet_apply, PiLp.neg_apply]
  ring

/-- `planeDet (-u) v = -planeDet u v`. -/
theorem planeDet_neg_left (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (-u) v = -planeDet u v := by
  simp only [planeDet_apply, PiLp.neg_apply]
  ring

/-- `planeDet u (-v) = -planeDet u v`. -/
theorem planeDet_neg_right (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (-v) = -planeDet u v := by
  simp only [planeDet_apply, PiLp.neg_apply]
  ring

/-- Lagrange's identity in `EuclideanSpace ℝ (Fin 2)`:
`(planeDet u v)² + ⟪u, v⟫² = ‖u‖² * ‖v‖²`. -/
theorem planeDet_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [planeDet_apply, hu, hv, hi]
  ring

/-- Determinant expansion for the cosine of the difference of two angles relative to a reference
vector: `planeDet u w * planeDet v w + ⟪u, w⟫ * ⟪v, w⟫ = ‖w‖² * ⟪u, v⟫`. -/
theorem planeDet_mul_add_inner_mul (u v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet u w * planeDet v w + inner ℝ u w * inner ℝ v w = ‖w‖ ^ 2 * inner ℝ u v := by
  have hw : ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have huw : inner ℝ u w = u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hvw : inner ℝ v w = v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have huv : inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [planeDet_apply, planeDet_apply, hw, huw, hvw, huv]
  ring

/-- Determinant cross-expansion for three vectors:
`planeDet u w * ⟪v, w⟫ - ⟪u, w⟫ * planeDet v w = ‖w‖² * planeDet u v`. -/
theorem planeDet_mul_inner_sub_inner_mul_planeDet (u v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet u w * inner ℝ v w - inner ℝ u w * planeDet v w = ‖w‖ ^ 2 * planeDet u v := by
  have hw : ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have huw : inner ℝ u w = u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hvw : inner ℝ v w = v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [planeDet_apply, planeDet_apply, planeDet_apply, hw, huw, hvw]
  ring

/-- Relationship between `planeDet` and `InnerProductGeometry.angle`:
`planeDet u v ^ 2 = (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2`. -/
theorem planeDet_sq_eq_sin_angle_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v ^ 2 =
      (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 := by
  have h1 := planeDet_sq_add_inner_sq u v
  have hcos : inner ℝ u v = Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm u v).symm
  have hsin := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
  calc planeDet u v ^ 2
      = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by linarith
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 * (1 - Real.cos (InnerProductGeometry.angle u v) ^ 2) := by
        rw [hcos]; ring
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 * Real.sin (InnerProductGeometry.angle u v) ^ 2 := by
        rw [show 1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 =
          Real.sin (InnerProductGeometry.angle u v) ^ 2 by linarith]
    _ = (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 := by ring

/-- When `planeDet u v ≠ 0`, the unoriented angle between `u` and `v` lies strictly in `(0, π)`. -/
theorem angle_pos_and_lt_pi_of_planeDet_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet u v ≠ 0) :
    0 < InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v < π := by
  have hsin_sq :
      (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 ≠ 0 := by
    rw [← planeDet_sq_eq_sin_angle_sq]
    exact pow_ne_zero 2 h
  have hsin_ne : Real.sin (InnerProductGeometry.angle u v) ≠ 0 := by
    intro hs
    apply hsin_sq
    simp [hs]
  have h0 : InnerProductGeometry.angle u v ≠ 0 := fun h0 ↦ hsin_ne (by simp [h0])
  have hpi : InnerProductGeometry.angle u v ≠ π := fun hpi ↦ hsin_ne (by simp [hpi])
  exact ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u v) h0.symm,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi u v) hpi⟩

/-- The interior sector angle in `[0, 2π)` swept counterclockwise from `vL` to `vR`. -/
@[expose] noncomputable def sectorAngle (vL vR : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ planeDet vL vR then
    InnerProductGeometry.angle vL vR
  else
    2 * π - InnerProductGeometry.angle vL vR

/-- Definitional unfolding of `sectorAngle`. -/
theorem sectorAngle_def (vL vR : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle vL vR =
      if 0 ≤ planeDet vL vR then
        InnerProductGeometry.angle vL vR
      else
        2 * π - InnerProductGeometry.angle vL vR :=
  rfl

/-- When `0 ≤ planeDet vL vR`, `sectorAngle vL vR = InnerProductGeometry.angle vL vR ≤ π`. -/
theorem sectorAngle_eq_angle_of_nonneg {vL vR : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ planeDet vL vR) :
    sectorAngle vL vR = InnerProductGeometry.angle vL vR := by
  simp only [sectorAngle_def, h, ↓reduceIte]

/-- When `planeDet vL vR < 0`,
`sectorAngle vL vR = 2 * π - InnerProductGeometry.angle vL vR > π`. -/
theorem sectorAngle_eq_two_pi_sub_of_neg {vL vR : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet vL vR < 0) :
    sectorAngle vL vR = 2 * π - InnerProductGeometry.angle vL vR := by
  simp only [sectorAngle_def, not_le.mpr h, ↓reduceIte]

/-- `sectorAngle vL vR ≤ π` holds if and only if `0 ≤ planeDet vL vR`. -/
theorem sectorAngle_le_pi_iff {vL vR : EuclideanSpace ℝ (Fin 2)} :
    sectorAngle vL vR ≤ π ↔ 0 ≤ planeDet vL vR := by
  by_cases h : 0 ≤ planeDet vL vR
  · simp only [sectorAngle_eq_angle_of_nonneg h, InnerProductGeometry.angle_le_pi, h]
  · have hlt : planeDet vL vR < 0 := not_le.mp h
    have hpi := (angle_pos_and_lt_pi_of_planeDet_ne_zero hlt.ne).2
    rw [sectorAngle_eq_two_pi_sub_of_neg hlt]
    constructor <;> intro h' <;> linarith

/-- When `vL` and `vR` are opposite rays (`InnerProductGeometry.angle vL vR = π`),
`sectorAngle vL vR = π`. -/
theorem sectorAngle_eq_pi_of_angle_eq_pi {vL vR : EuclideanSpace ℝ (Fin 2)}
    (h : InnerProductGeometry.angle vL vR = π) :
    sectorAngle vL vR = π := by
  have hdet_sq := planeDet_sq_eq_sin_angle_sq vL vR
  rw [h, Real.sin_pi, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sq_eq_zero_iff] at hdet_sq
  have h0 : 0 ≤ planeDet vL vR := by rw [hdet_sq]
  rw [sectorAngle_eq_angle_of_nonneg h0, h]

/-- Planar sector angle addition: if `w` lies strictly in the convex sector from `u` to `v`
(`0 < planeDet u w`, `0 < planeDet w v`, and `0 < planeDet u v`), then
`InnerProductGeometry.angle u w + InnerProductGeometry.angle w v =
InnerProductGeometry.angle u v`. -/
theorem angle_add_angle_eq_of_planeDet_pos {u w v : EuclideanSpace ℝ (Fin 2)}
    (huw : 0 < planeDet u w) (hwv : 0 < planeDet w v) (huv : 0 < planeDet u v) :
    InnerProductGeometry.angle u w + InnerProductGeometry.angle w v =
      InnerProductGeometry.angle u v := by
  have hu : u ≠ 0 := by rintro rfl; simp at huw
  have hw : w ≠ 0 := by rintro rfl; simp at huw
  have hv : v ≠ 0 := by rintro rfl; simp at hwv
  set α := InnerProductGeometry.angle u w
  set β := InnerProductGeometry.angle w v
  set γ := InnerProductGeometry.angle u v
  have hα : 0 < α ∧ α < π := angle_pos_and_lt_pi_of_planeDet_ne_zero huw.ne'
  have hβ : 0 < β ∧ β < π := angle_pos_and_lt_pi_of_planeDet_ne_zero hwv.ne'
  have hγ : 0 < γ ∧ γ < π := angle_pos_and_lt_pi_of_planeDet_ne_zero huv.ne'
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdet_uw : planeDet u w = ‖u‖ * ‖w‖ * Real.sin α := by
    have hsq := planeDet_sq_eq_sin_angle_sq u w
    have hpos : 0 ≤ ‖u‖ * ‖w‖ * Real.sin α := by positivity
    nlinarith
  have hdet_wv : planeDet w v = ‖w‖ * ‖v‖ * Real.sin β := by
    have hsq := planeDet_sq_eq_sin_angle_sq w v
    have hpos : 0 ≤ ‖w‖ * ‖v‖ * Real.sin β := by positivity
    nlinarith
  have hdet_uv : planeDet u v = ‖u‖ * ‖v‖ * Real.sin γ := by
    have hsq := planeDet_sq_eq_sin_angle_sq u v
    have hpos : 0 ≤ ‖u‖ * ‖v‖ * Real.sin γ := by positivity
    nlinarith
  have hcos_uw : inner ℝ u w = ‖u‖ * ‖w‖ * Real.cos α := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm u w
    dsimp only [α]
    linarith
  have hcos_vw : inner ℝ v w = ‖w‖ * ‖v‖ * Real.cos β := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm v w
    rw [InnerProductGeometry.angle_comm] at h
    dsimp only [β]
    linarith [mul_comm ‖v‖ ‖w‖]
  have hcos_uv : inner ℝ u v = ‖u‖ * ‖v‖ * Real.cos γ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
    dsimp only [γ]
    linarith
  have hrel := planeDet_mul_add_inner_mul u v w
  rw [planeDet_swap w v, hdet_uw, hdet_wv, hcos_uw, hcos_vw, hcos_uv] at hrel
  have hcos_eq : Real.cos (α + β) = Real.cos γ := by
    rw [Real.cos_add]
    have hscale : ‖w‖ ^ 2 * (‖u‖ * ‖v‖) ≠ 0 := by positivity
    have hlin :
        ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * (Real.cos α * Real.cos β - Real.sin α * Real.sin β) =
          ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * Real.cos γ := by
      calc ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * (Real.cos α * Real.cos β - Real.sin α * Real.sin β)
          = ‖u‖ * ‖w‖ * Real.sin α * -(‖w‖ * ‖v‖ * Real.sin β) +
              (‖u‖ * ‖w‖ * Real.cos α) * (‖w‖ * ‖v‖ * Real.cos β) := by ring
        _ = ‖w‖ ^ 2 * (‖u‖ * ‖v‖ * Real.cos γ) := hrel
        _ = ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * Real.cos γ := by ring
    exact mul_left_cancel₀ hscale hlin
  have hsin_eq : Real.sin (α + β) = Real.sin γ := by
    rw [Real.sin_add]
    have hrel2 := planeDet_mul_inner_sub_inner_mul_planeDet u v w
    rw [planeDet_swap w v, hdet_uw, hdet_wv, hcos_uw, hcos_vw, hdet_uv] at hrel2
    have hscale : ‖w‖ ^ 2 * (‖u‖ * ‖v‖) ≠ 0 := by positivity
    have hlin :
        ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * (Real.sin α * Real.cos β + Real.cos α * Real.sin β) =
          ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * Real.sin γ := by
      calc ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * (Real.sin α * Real.cos β + Real.cos α * Real.sin β)
          = (‖u‖ * ‖w‖ * Real.sin α) * (‖w‖ * ‖v‖ * Real.cos β) -
              (‖u‖ * ‖w‖ * Real.cos α) * (-(‖w‖ * ‖v‖ * Real.sin β)) := by ring
        _ = ‖w‖ ^ 2 * (‖u‖ * ‖v‖ * Real.sin γ) := hrel2
        _ = ‖w‖ ^ 2 * (‖u‖ * ‖v‖) * Real.sin γ := by ring
    exact mul_left_cancel₀ hscale hlin
  have hsum_pos : 0 < α + β := by linarith
  have hsum_lt_pi : α + β < π := by
    by_contra hge
    have hshift : Real.sin (α + β) = -Real.sin (α + β - π) := by
      rw [Real.sin_sub_pi]
      ring
    have hnonneg : 0 ≤ Real.sin (α + β - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  exact Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos_eq

/-- Reflex planar sector angle addition: if `0 < planeDet vL w`, `0 < planeDet w vR`, and
`planeDet vL vR < 0`, then `sectorAngle vL vR = InnerProductGeometry.angle vL w +
InnerProductGeometry.angle w vR` and `π < sectorAngle vL vR`. -/
theorem sectorAngle_eq_angle_add_angle_of_reflex {vL w vR : EuclideanSpace ℝ (Fin 2)}
    (hLw : 0 < planeDet vL w) (hwR : 0 < planeDet w vR) (hLR : planeDet vL vR < 0) :
    sectorAngle vL vR =
      InnerProductGeometry.angle vL w + InnerProductGeometry.angle w vR ∧
    π < sectorAngle vL vR := by
  have hRL : 0 < planeDet vR vL := by
    rw [planeDet_swap]
    linarith
  have hneg_w : 0 < planeDet (-w) vL := by
    rw [planeDet_neg_left, planeDet_swap]
    linarith
  have hneg_wR : 0 < planeDet vR (-w) := by
    rw [planeDet_neg_right, planeDet_swap]
    linarith
  have hsum1 :
      InnerProductGeometry.angle vR (-w) + InnerProductGeometry.angle (-w) vL =
        InnerProductGeometry.angle vR vL :=
    angle_add_angle_eq_of_planeDet_pos hneg_wR hneg_w hRL
  rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
    InnerProductGeometry.angle_comm vR w, InnerProductGeometry.angle_comm w vL,
    InnerProductGeometry.angle_comm vR vL] at hsum1
  have hsec : sectorAngle vL vR = 2 * π - InnerProductGeometry.angle vL vR :=
    sectorAngle_eq_two_pi_sub_of_neg hLR
  have hangle_lt : InnerProductGeometry.angle vL vR < π :=
    (angle_pos_and_lt_pi_of_planeDet_ne_zero hLR.ne).2
  refine ⟨?_, by linarith⟩
  linarith

/-! ### 2. Boundary Corners and Tangent Triangles -/

/-- A boundary corner at `vertex` with nonzero left-hand tangent ray direction `leftDir` and
right-hand tangent ray direction `rightDir` (oriented so the enclosed region lies on the left of
`rightDir` and right of `leftDir`). -/
@[ext]
structure TangentCorner where
  /-- The boundary point `P`. -/
  vertex : EuclideanSpace ℝ (Fin 2)
  /-- Nonzero direction vector along the left-hand tangent ray at `P`. -/
  leftDir : EuclideanSpace ℝ (Fin 2)
  /-- Nonzero direction vector along the right-hand tangent ray at `P`. -/
  rightDir : EuclideanSpace ℝ (Fin 2)
  /-- `leftDir` is nonzero. -/
  leftDir_ne_zero : leftDir ≠ 0
  /-- `rightDir` is nonzero. -/
  rightDir_ne_zero : rightDir ≠ 0

namespace TangentCorner

/-- The interior angle of the sector containing the enclosed region at `c`. -/
@[expose] noncomputable def interiorAngle (c : TangentCorner) : ℝ :=
  sectorAngle c.leftDir c.rightDir

/-- Definitional unfolding of `TangentCorner.interiorAngle`. -/
theorem interiorAngle_def (c : TangentCorner) :
    c.interiorAngle = sectorAngle c.leftDir c.rightDir :=
  rfl

/-- Convexity condition at a boundary corner: the interior sector angle is at most `π`. -/
@[expose] def IsConvexCorner (c : TangentCorner) : Prop :=
  c.interiorAngle ≤ π

/-- Definitional unfolding of `TangentCorner.IsConvexCorner`. -/
theorem isConvexCorner_def (c : TangentCorner) :
    c.IsConvexCorner = (c.interiorAngle ≤ π) :=
  rfl

/-- Characterization of `TangentCorner.IsConvexCorner`. -/
@[simp, grind =]
theorem isConvexCorner_iff (c : TangentCorner) :
    c.IsConvexCorner ↔ c.interiorAngle ≤ π :=
  Iff.rfl

/-- Smoothness (differentiability) condition at a boundary corner: the left-hand and right-hand
tangent rays are opposite (`interiorAngle = π`). -/
@[expose] def IsSmoothPoint (c : TangentCorner) : Prop :=
  c.interiorAngle = π

/-- Definitional unfolding of `TangentCorner.IsSmoothPoint`. -/
theorem isSmoothPoint_def (c : TangentCorner) :
    c.IsSmoothPoint = (c.interiorAngle = π) :=
  rfl

/-- Characterization of `TangentCorner.IsSmoothPoint`. -/
@[simp, grind =]
theorem isSmoothPoint_iff (c : TangentCorner) :
    c.IsSmoothPoint ↔ c.interiorAngle = π :=
  Iff.rfl

/-- Every smooth boundary point satisfies the convexity corner condition (`π ≤ π`). -/
theorem IsSmoothPoint.isConvexCorner {c : TangentCorner} (hs : c.IsSmoothPoint) :
    c.IsConvexCorner := by
  rw [isConvexCorner_iff, hs]

end TangentCorner

/-- A tangent triangle `△_l AB` formed by two boundary points `baseA`, `baseB` and the
intersection `apexE` of the tangent lines at `baseA` and `baseB`
(Figure 1 of `arXiv:1609.08458v1`). -/
@[ext]
structure TangentTriangle where
  /-- First endpoint `A` of the chord. -/
  baseA : EuclideanSpace ℝ (Fin 2)
  /-- Second endpoint `B` of the chord. -/
  baseB : EuclideanSpace ℝ (Fin 2)
  /-- Intersection point `E` of the tangent lines at `A` and `B`. -/
  apexE : EuclideanSpace ℝ (Fin 2)
  /-- Non-degeneracy: `A`, `B`, and `E` are not collinear. -/
  noncollinear : ¬ Collinear ℝ ({baseA, baseB, apexE} : Set (EuclideanSpace ℝ (Fin 2)))

namespace TangentTriangle

/-- The chord base length `l = dist A B`. -/
@[expose] noncomputable def baseLength (T : TangentTriangle) : ℝ :=
  dist T.baseA T.baseB

/-- Definitional unfolding of `TangentTriangle.baseLength`. -/
theorem baseLength_def (T : TangentTriangle) : T.baseLength = dist T.baseA T.baseB :=
  rfl

/-- The left tangent side length `dist E A`. -/
@[expose] noncomputable def leftSideLength (T : TangentTriangle) : ℝ :=
  dist T.apexE T.baseA

/-- Definitional unfolding of `TangentTriangle.leftSideLength`. -/
theorem leftSideLength_def (T : TangentTriangle) : T.leftSideLength = dist T.apexE T.baseA :=
  rfl

/-- The right tangent side length `dist E B`. -/
@[expose] noncomputable def rightSideLength (T : TangentTriangle) : ℝ :=
  dist T.apexE T.baseB

/-- Definitional unfolding of `TangentTriangle.rightSideLength`. -/
theorem rightSideLength_def (T : TangentTriangle) : T.rightSideLength = dist T.apexE T.baseB :=
  rfl

/-- The base angle `∠ E A B` at `baseA`. -/
@[expose] noncomputable def leftBaseAngle (T : TangentTriangle) : ℝ :=
  ∠ T.apexE T.baseA T.baseB

/-- Definitional unfolding of `TangentTriangle.leftBaseAngle`. -/
theorem leftBaseAngle_def (T : TangentTriangle) :
    T.leftBaseAngle = ∠ T.apexE T.baseA T.baseB :=
  rfl

/-- The base angle `∠ E B A` at `baseB`. -/
@[expose] noncomputable def rightBaseAngle (T : TangentTriangle) : ℝ :=
  ∠ T.apexE T.baseB T.baseA

/-- Definitional unfolding of `TangentTriangle.rightBaseAngle`. -/
theorem rightBaseAngle_def (T : TangentTriangle) :
    T.rightBaseAngle = ∠ T.apexE T.baseB T.baseA :=
  rfl

/-- The apex angle `∠ A E B` at `apexE`. -/
@[expose] noncomputable def apexAngle (T : TangentTriangle) : ℝ :=
  ∠ T.baseA T.apexE T.baseB

/-- Definitional unfolding of `TangentTriangle.apexAngle`. -/
theorem apexAngle_def (T : TangentTriangle) :
    T.apexAngle = ∠ T.baseA T.apexE T.baseB :=
  rfl

/-- A tangent triangle `△ ABE` is isosceles when its two tangent segments have equal length
`dist E A = dist E B`. -/
@[expose] def IsIsosceles (T : TangentTriangle) : Prop :=
  dist T.apexE T.baseA = dist T.apexE T.baseB

/-- Definitional unfolding of `TangentTriangle.IsIsosceles`. -/
theorem isIsosceles_def (T : TangentTriangle) :
    T.IsIsosceles = (dist T.apexE T.baseA = dist T.apexE T.baseB) :=
  rfl

/-- Characterization of `TangentTriangle.IsIsosceles`. -/
@[simp, grind =]
theorem isIsosceles_iff (T : TangentTriangle) :
    T.IsIsosceles ↔ dist T.apexE T.baseA = dist T.apexE T.baseB :=
  Iff.rfl

/-- Congruence of two tangent triangles (equality of all three side lengths). -/
@[expose] def Congruent (T₁ T₂ : TangentTriangle) : Prop :=
  T₁.baseLength = T₂.baseLength ∧
    T₁.leftSideLength = T₂.leftSideLength ∧
    T₁.rightSideLength = T₂.rightSideLength

/-- Definitional unfolding of `TangentTriangle.Congruent`. -/
theorem congruent_def (T₁ T₂ : TangentTriangle) :
    T₁.Congruent T₂ =
      (T₁.baseLength = T₂.baseLength ∧
        T₁.leftSideLength = T₂.leftSideLength ∧
        T₁.rightSideLength = T₂.rightSideLength) :=
  rfl

/-- Characterization of `TangentTriangle.Congruent`. -/
@[simp, grind =]
theorem congruent_iff (T₁ T₂ : TangentTriangle) :
    T₁.Congruent T₂ ↔
      T₁.baseLength = T₂.baseLength ∧
        T₁.leftSideLength = T₂.leftSideLength ∧
        T₁.rightSideLength = T₂.rightSideLength :=
  Iff.rfl

/-- The chord endpoints `baseA` and `baseB` of a tangent triangle are distinct. -/
theorem baseA_ne_baseB (T : TangentTriangle) : T.baseA ≠ T.baseB := by
  intro h
  apply T.noncollinear
  rw [h]
  simp [collinear_pair]

/-- The apex `apexE` is distinct from `baseA`. -/
theorem apexE_ne_baseA (T : TangentTriangle) : T.apexE ≠ T.baseA := by
  intro h
  apply T.noncollinear
  have hset : ({T.baseA, T.baseB, T.apexE} : Set _) = {T.baseA, T.baseB} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
  rw [hset]
  exact collinear_pair ℝ T.baseA T.baseB

/-- The apex `apexE` is distinct from `baseB`. -/
theorem apexE_ne_baseB (T : TangentTriangle) : T.apexE ≠ T.baseB := by
  intro h
  apply T.noncollinear
  rw [h]
  simp [collinear_pair]

/-- The base length of any tangent triangle is strictly positive. -/
theorem baseLength_pos (T : TangentTriangle) : 0 < T.baseLength :=
  dist_pos.mpr T.baseA_ne_baseB

/-- The left tangent side length of any tangent triangle is strictly positive. -/
theorem leftSideLength_pos (T : TangentTriangle) : 0 < T.leftSideLength :=
  dist_pos.mpr T.apexE_ne_baseA

/-- The right tangent side length of any tangent triangle is strictly positive. -/
theorem rightSideLength_pos (T : TangentTriangle) : 0 < T.rightSideLength :=
  dist_pos.mpr T.apexE_ne_baseB

/-- The three interior angles of a tangent triangle sum to `π`. -/
theorem leftBaseAngle_add_rightBaseAngle_add_apexAngle (T : TangentTriangle) :
    T.leftBaseAngle + T.rightBaseAngle + T.apexAngle = π := by
  rw [leftBaseAngle_def, rightBaseAngle_def, apexAngle_def,
    EuclideanGeometry.angle_comm T.apexE T.baseB T.baseA,
    EuclideanGeometry.angle_comm T.baseA T.apexE T.baseB]
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi T.apexE T.baseA_ne_baseB.symm
  linarith

/-- The left base angle of a tangent triangle lies strictly in `(0, π)`. -/
theorem leftBaseAngle_pos_and_lt_pi (T : TangentTriangle) :
    0 < T.leftBaseAngle ∧ T.leftBaseAngle < π := by
  have hnc : ¬ Collinear ℝ ({T.apexE, T.baseA, T.baseB} : Set _) := by
    have hset : ({T.apexE, T.baseA, T.baseB} : Set _) = {T.baseA, T.baseB, T.apexE} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact T.noncollinear
  exact ⟨EuclideanGeometry.angle_pos_of_not_collinear hnc,
    EuclideanGeometry.angle_lt_pi_of_not_collinear hnc⟩

/-- The apex angle of a tangent triangle lies strictly in `(0, π)`. -/
theorem apexAngle_pos_and_lt_pi (T : TangentTriangle) :
    0 < T.apexAngle ∧ T.apexAngle < π := by
  have hnc : ¬ Collinear ℝ ({T.baseA, T.apexE, T.baseB} : Set _) := by
    have hset : ({T.baseA, T.apexE, T.baseB} : Set _) = {T.baseA, T.baseB, T.apexE} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact T.noncollinear
  exact ⟨EuclideanGeometry.angle_pos_of_not_collinear hnc,
    EuclideanGeometry.angle_lt_pi_of_not_collinear hnc⟩

/-- An isosceles tangent triangle has equal base angles `∠ E A B = ∠ E B A`. -/
theorem IsIsosceles.baseAngles_eq {T : TangentTriangle} (hiso : T.IsIsosceles) :
    T.leftBaseAngle = T.rightBaseAngle :=
  EuclideanGeometry.angle_eq_angle_of_dist_eq hiso

/-- In an isosceles tangent triangle, `∠ A E B = π - 2 * ∠ E A B`. -/
theorem IsIsosceles.apexAngle_eq_pi_sub_two_mul_leftBaseAngle {T : TangentTriangle}
    (hiso : T.IsIsosceles) :
    T.apexAngle = π - 2 * T.leftBaseAngle := by
  have hsum := T.leftBaseAngle_add_rightBaseAngle_add_apexAngle
  rw [← hiso.baseAngles_eq] at hsum
  linarith

/-- Two isosceles tangent triangles with equal base length are congruent if and only if they have
equal base angles (`∠ E A B = ∠ F C B`). -/
theorem IsIsosceles.congruent_iff_leftBaseAngle_eq {T₁ T₂ : TangentTriangle}
    (h₁ : T₁.IsIsosceles) (h₂ : T₂.IsIsosceles) (hbase : T₁.baseLength = T₂.baseLength) :
    T₁.Congruent T₂ ↔ T₁.leftBaseAngle = T₂.leftBaseAngle := by
  refine ⟨fun hcong ↦ ?_, fun hang ↦ ?_⟩
  · have hcos1 :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        T₁.apexE T₁.baseA T₁.baseB
    have hcos2 :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        T₂.apexE T₂.baseA T₂.baseB
    have h1' : dist T₁.apexE T₁.baseB = dist T₁.apexE T₁.baseA := h₁.symm
    have h2' : dist T₂.apexE T₂.baseB = dist T₂.apexE T₂.baseA := h₂.symm
    have hside1 : dist T₁.apexE T₁.baseA = dist T₂.apexE T₂.baseA := hcong.2.1
    have hbase' : dist T₁.baseB T₁.baseA = dist T₂.baseB T₂.baseA := by
      rw [dist_comm T₁.baseB, dist_comm T₂.baseB]
      exact hbase
    rw [h1', hside1, hbase'] at hcos1
    rw [h2'] at hcos2
    have hpos_a : 0 < dist T₂.apexE T₂.baseA := T₂.leftSideLength_pos
    have hpos_b : 0 < dist T₂.baseB T₂.baseA := by
      rw [dist_comm]
      exact T₂.baseLength_pos
    have hscale : 2 * dist T₂.apexE T₂.baseA * dist T₂.baseB T₂.baseA ≠ 0 := by positivity
    have hcos_eq : Real.cos T₁.leftBaseAngle = Real.cos T₂.leftBaseAngle := by
      apply mul_left_cancel₀ hscale
      dsimp only [leftBaseAngle]
      linarith
    exact Real.injOn_cos
      ⟨(InnerProductGeometry.angle_nonneg _ _), (InnerProductGeometry.angle_le_pi _ _)⟩
      ⟨(InnerProductGeometry.angle_nonneg _ _), (InnerProductGeometry.angle_le_pi _ _)⟩
      hcos_eq
  · have hapex : T₁.apexAngle = T₂.apexAngle := by
      rw [h₁.apexAngle_eq_pi_sub_two_mul_leftBaseAngle,
        h₂.apexAngle_eq_pi_sub_two_mul_leftBaseAngle, hang]
    have hcos1 :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        T₁.baseA T₁.apexE T₁.baseB
    have hcos2 :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        T₂.baseA T₂.apexE T₂.baseB
    have h1' : dist T₁.baseB T₁.apexE = dist T₁.baseA T₁.apexE := by
      rw [dist_comm T₁.baseB, dist_comm T₁.baseA]
      exact h₁.symm
    have h2' : dist T₂.baseB T₂.apexE = dist T₂.baseA T₂.apexE := by
      rw [dist_comm T₂.baseB, dist_comm T₂.baseA]
      exact h₂.symm
    rw [h1'] at hcos1
    rw [h2'] at hcos2
    have hpos_cos : 0 < 2 * (1 - Real.cos T₁.apexAngle) := by
      have hlt : Real.cos T₁.apexAngle < 1 := by
        have hp := T₁.apexAngle_pos_and_lt_pi
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.2.le hp.1
      linarith
    have hsq1 : dist T₁.baseA T₁.baseB ^ 2 =
        dist T₁.baseA T₁.apexE ^ 2 * (2 * (1 - Real.cos T₁.apexAngle)) := by
      dsimp only [apexAngle] at hcos1 ⊢
      linarith
    have hsq2 : dist T₂.baseA T₂.baseB ^ 2 =
        dist T₂.baseA T₂.apexE ^ 2 * (2 * (1 - Real.cos T₁.apexAngle)) := by
      rw [hapex]
      dsimp only [apexAngle] at hcos2 ⊢
      linarith
    have hbase' : dist T₁.baseA T₁.baseB = dist T₂.baseA T₂.baseB := hbase
    have hside_sq : dist T₁.baseA T₁.apexE ^ 2 = dist T₂.baseA T₂.apexE ^ 2 := by
      apply mul_right_cancel₀ hpos_cos.ne'
      rw [← hsq1, ← hsq2, hbase']
    have hside : dist T₁.apexE T₁.baseA = dist T₂.apexE T₂.baseA := by
      rw [dist_comm T₁.apexE, dist_comm T₂.apexE]
      have hp1 : 0 < dist T₁.baseA T₁.apexE := by rw [dist_comm]; exact T₁.leftSideLength_pos
      have hp2 : 0 < dist T₂.baseA T₂.apexE := by rw [dist_comm]; exact T₂.leftSideLength_pos
      nlinarith
    refine ⟨hbase, hside, ?_⟩
    rw [rightSideLength_def, rightSideLength_def, h₁.symm, h₂.symm, hside]

/-- Reversing the orientation of a tangent triangle swaps `baseA` and `baseB` while preserving
`apexE`, `baseLength`, and `IsIsosceles`. -/
@[expose] def reverse (T : TangentTriangle) : TangentTriangle where
  baseA := T.baseB
  baseB := T.baseA
  apexE := T.apexE
  noncollinear := by
    have hset : ({T.baseB, T.baseA, T.apexE} : Set _) = {T.baseA, T.baseB, T.apexE} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact T.noncollinear

/-- Reversing an isosceles tangent triangle preserves `IsIsosceles`. -/
theorem IsIsosceles.reverse {T : TangentTriangle} (h : T.IsIsosceles) :
    T.reverse.IsIsosceles :=
  h.symm

/-- Reversing a tangent triangle swaps `leftBaseAngle` and `rightBaseAngle`. -/
@[simp, grind =]
theorem reverse_leftBaseAngle (T : TangentTriangle) :
    T.reverse.leftBaseAngle = T.rightBaseAngle :=
  rfl

/-- Reversing a tangent triangle swaps `rightBaseAngle` and `leftBaseAngle`. -/
@[simp, grind =]
theorem reverse_rightBaseAngle (T : TangentTriangle) :
    T.reverse.rightBaseAngle = T.leftBaseAngle :=
  rfl

/-- Symmetry (WLOG) reduction from Section 2 (`Proof of Theorem 2.1`, line 88): if two isosceles
tangent triangles `T₁` (`△_r AB`) and `T₂` (`△_r BC`) with equal base length are not congruent,
then either `T₁.leftBaseAngle > T₂.rightBaseAngle` (`∠ E A B > ∠ F B C`) or, after reversing the
chain, `T₂.reverse.leftBaseAngle > T₁.reverse.rightBaseAngle` (`∠ F C B > ∠ E B A`). -/
theorem IsIsosceles.strict_baseAngle_of_not_congruent {T₁ T₂ : TangentTriangle}
    (h₁ : T₁.IsIsosceles) (h₂ : T₂.IsIsosceles) (hbase : T₁.baseLength = T₂.baseLength)
    (hncong : ¬ T₁.Congruent T₂) :
    T₂.rightBaseAngle < T₁.leftBaseAngle ∨
      T₁.reverse.rightBaseAngle < T₂.reverse.leftBaseAngle := by
  have hne : T₁.leftBaseAngle ≠ T₂.leftBaseAngle :=
    mt (h₁.congruent_iff_leftBaseAngle_eq h₂ hbase).mpr hncong
  rw [h₂.baseAngles_eq] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    simp only [reverse_leftBaseAngle, reverse_rightBaseAngle]
    exact hlt
  · left
    exact hgt

end TangentTriangle

end Papers.arxiv_1609_08458
