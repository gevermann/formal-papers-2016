module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Nazarenko, Yu. A. Kulinich,
   "Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two", arXiv:1608.05340,
   https://arxiv.org/abs/1608.05340. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1608_05340.OctagonGeometry
public import TauCeti.Analysis.Complex.Conformal.Poincare.OrthogonalCircle
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Poincaré Geodesic Sides and Compact Convex Hyperbolic Octagon in `ℍ`

Identifies each side of the octagon `ℱ(a, α)` with `TauCeti.PoincareDisc.geodesicLine` via
`TauCeti.orthogonalCircleCenter` and `TauCeti.orthogonalCircleRadius`, transfers vertices via the
Cayley coordinate `UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I` (distance factor `2`),
and constructs `octagonH p : CompactConvexPolygon 8` in `ℍ`.

## Main declarations

* `exists_poincareGeodesic_side`, `orthogonalCircle_eq_of_mem_geodesicLine`: geodesic side circles.
* `vertexH`, `dist_discCoordinateHomeomorph_symm`, `dist_vertexH_eq_two_mul_dist_poincare`:
  vertices in `ℍ` and the factor-`2` Cayley-isometry bridge.
* `rotation_pi_div_four_smul_vertexH`, `rotation_neg_alpha_div_two_smul_vertexH`: `PSL(2, ℝ)`
  rotational and `ℤ₂`-dual actions on vertices in `ℍ`.
* `octagonH`, `octagonH_vertex`, `octagonH_dist_add_two`, `octagonH_dist_opposite_side`,
  `sum_dist_octagonH_vertex_eq_perimVal`: the compact convex hyperbolic octagon
  `CompactConvexPolygon 8`, its side-length symmetries, and its exact perimeter (`RieSurfKin.tex`,
  eq. (15)).

## Source correspondence

* `RieSurfKin.tex:104-109`: Poincaré disc geodesics as orthogonal Euclidean circles.
* `RieSurfKin.tex:131-135, 146-149, 186`: simply connected hyperbolic octagon `ℱ` in `𝔻` and
  opposite side-length equality.

## Formalization notes

None in `RieSurfKin.tex:104-186`.
-/

public section

noncomputable section

open Complex Matrix Real Set
open TauCeti (PoincareDisc orthogonalCircleCenter orthogonalCircleRadius
  orthogonalCircleRadius_pos norm_orthogonalCircleCenter_sq)
open TauCeti.UpperHalfPlane
open scoped ComplexConjugate MatrixGroups

namespace Papers.arxiv_1608_05340

open UpperHalfPlane

/-! ### 1. Poincaré Geodesic Line Characterization of Octagon Sides -/

section GeodesicSides

private lemma two_mul_re_conj_mul_eq {z c : ℂ} {R : ℝ} (horth : ‖c‖ ^ 2 = R ^ 2 + 1)
    (hz : z ∈ Metric.sphere c R) :
    2 * (conj c * z).re = Complex.normSq z + 1 := by
  have hzd : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
  have hsub := Complex.normSq_sub z c
  rw [Complex.normSq_eq_norm_sq (z - c), hzd, Complex.normSq_eq_norm_sq c, horth,
    show (z * conj c).re = (conj c * z).re by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring] at hsub
  linarith

private theorem orthogonalCircle_of_mem_sphere {c z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hz₀ : ‖z₀‖ < 1) (horth : ‖c‖ ^ 2 = R ^ 2 + 1) (hmem : z₀ ∈ Metric.sphere c R) :
    let u : ℂ := Complex.I * (z₀ - c) / (R : ℂ)
    ‖u‖ = 1 ∧ (conj u * z₀).im = (1 - ‖z₀‖ ^ 2) / (2 * R) ∧
      (conj u * z₀).im ≠ 0 ∧
      orthogonalCircleCenter u z₀ = c ∧ orthogonalCircleRadius u z₀ = R := by
  intro u
  have hdist : ‖z₀ - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hmem
  have hu : ‖u‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, hdist, Complex.norm_real,
      Real.norm_of_nonneg hR.le, div_self hR.ne']
  have hre_cz := two_mul_re_conj_mul_eq horth hmem
  have hconju : conj u = -Complex.I * (conj z₀ - conj c) / (R : ℂ) := by
    simp only [u, map_div₀, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]
  have hzz : conj z₀ * z₀ = (Complex.normSq z₀ : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have him_prod : (-Complex.I * (conj z₀ - conj c) * z₀).im = (1 - Complex.normSq z₀) / 2 := by
    rw [mul_assoc, sub_mul, hzz]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hA : (conj u * z₀).im = (1 - ‖z₀‖ ^ 2) / (2 * R) := by
    rw [hconju, div_mul_eq_mul_div, Complex.div_ofReal_im, him_prod, Complex.normSq_eq_norm_sq]
    ring
  have hA_pos : 0 < (conj u * z₀).im := by
    rw [hA]; exact div_pos (by nlinarith [norm_nonneg z₀]) (by positivity)
  have hR_eq : orthogonalCircleRadius u z₀ = R := by
    rw [TauCeti.orthogonalCircleRadius_def, abs_of_pos hA_pos, hA]
    field_simp [(by nlinarith [norm_nonneg z₀] : 1 - ‖z₀‖ ^ 2 ≠ 0), hR.ne']
  have hB : conj u - u * conj z₀ ^ 2 =
      (-Complex.I * (conj z₀ - conj c + (z₀ - c) * conj z₀ ^ 2)) / (R : ℂ) := by
    rw [hconju]; simp only [u]; ring
  have hcz_sum : conj c * z₀ + c * conj z₀ = ((Complex.normSq z₀ + 1 : ℝ) : ℂ) := by
    have hcc : c * conj z₀ = conj (conj c * z₀) := by simp
    rw [hcc, Complex.add_conj, hre_cz]
  have hid : z₀ - c + (conj z₀ - conj c) * z₀ ^ 2 = -c * ((1 - Complex.normSq z₀ : ℝ) : ℂ) := by
    have hcz0 : conj c * z₀ = ((Complex.normSq z₀ + 1 : ℝ) : ℂ) - c * conj z₀ := by
      linear_combination hcz_sum
    calc z₀ - c + (conj z₀ - conj c) * z₀ ^ 2
        = z₀ - c + (conj z₀ * z₀) * z₀ - (conj c * z₀) * z₀ := by ring
      _ = z₀ - c + (Complex.normSq z₀ : ℂ) * z₀ -
            (((Complex.normSq z₀ + 1 : ℝ) : ℂ) - c * conj z₀) * z₀ := by rw [hzz, hcz0]
      _ = -c + c * (conj z₀ * z₀) := by push_cast; ring
      _ = -c * ((1 - Complex.normSq z₀ : ℝ) : ℂ) := by rw [hzz]; push_cast; ring
  have hc_eq : orthogonalCircleCenter u z₀ = c := by
    rw [TauCeti.orthogonalCircleCenter_def, hB, map_div₀, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, show conj (conj z₀ - conj c + (z₀ - c) * conj z₀ ^ 2) =
        z₀ - c + (conj z₀ - conj c) * z₀ ^ 2 by simp,
      hid, hA, show ((1 - Complex.normSq z₀ : ℝ) : ℂ) = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.normSq_eq_norm_sq]]
    have h1zC : (1 - (‖z₀‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by nlinarith [norm_nonneg z₀] : 1 - ‖z₀‖ ^ 2 ≠ 0)
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR.ne', h1zC]
    simp [Complex.I_sq]
  exact ⟨hu, hA, hA_pos.ne', hc_eq, hR_eq⟩

/-- Every octagon side `(V p j, V p (j + 1))` lies on an explicit Poincaré geodesic line whose
`TauCeti.orthogonalCircleCenter` and `TauCeti.orthogonalCircleRadius` match `circleCenter p j` and
`sideRadius p j` (`RieSurfKin.tex:106-109, 171-181`). -/
theorem exists_poincareGeodesic_side (p : AdmissibleParam) (j : Fin 8) :
    ∃ u : Circle,
      (V p j).toPoincare ∈ Set.range (PoincareDisc.geodesicLine (V p j).toPoincare u) ∧
      (V p (j + 1)).toPoincare ∈ Set.range (PoincareDisc.geodesicLine (V p j).toPoincare u) ∧
      (conj (u : ℂ) * (V p j : ℂ)).im ≠ 0 ∧
      orthogonalCircleCenter (u : ℂ) (V p j : ℂ) = circleCenter p j ∧
      orthogonalCircleRadius (u : ℂ) (V p j : ℂ) = sideRadius p j := by
  obtain ⟨hu, _, hA, hc, hR⟩ := orthogonalCircle_of_mem_sphere (sideRadius_pos p j)
    (norm_coe_V_lt_one p j) (by rw [norm_circleCenter_sq, add_comm])
    (coe_V_mem_sphere_circleCenter p j)
  let u : Circle := ⟨Complex.I * ((V p j : ℂ) - circleCenter p j) / (sideRadius p j : ℂ),
    mem_sphere_zero_iff_norm.mpr hu⟩
  have hAu : (conj (u : ℂ) * (V p j : ℂ)).im ≠ 0 := hA
  have hcu : orthogonalCircleCenter (u : ℂ) (V p j : ℂ) = circleCenter p j := hc
  have hRu : orthogonalCircleRadius (u : ℂ) (V p j : ℂ) = sideRadius p j := hR
  have hrng := PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere
    (V p j).toPoincare u (by rwa [TauCeti.PoincareDisc.toUnitDisc_toPoincare])
  rw [TauCeti.PoincareDisc.toUnitDisc_toPoincare, hcu, hRu] at hrng
  have hj1_ball : (V p (j + 1) : ℂ) ∈
      Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (circleCenter p j) (sideRadius p j) :=
    ⟨mem_ball_zero_iff.mpr (norm_coe_V_lt_one p (j + 1)),
      coe_V_add_one_mem_sphere_circleCenter p j⟩
  rw [← hrng] at hj1_ball
  obtain ⟨t, ht⟩ := hj1_ball
  exact ⟨u, ⟨0, PoincareDisc.geodesicLine_zero _ _⟩,
    ⟨t, PoincareDisc.toUnitDisc.injective (Complex.UnitDisc.coe_injective ht)⟩, hAu, hcu, hRu⟩

/-- Any Poincaré geodesic line containing both `V p j` and `V p (j + 1)` misses the origin and has
unique `TauCeti.orthogonalCircleCenter` and `TauCeti.orthogonalCircleRadius` equal to
`circleCenter p j` and `sideRadius p j`. -/
theorem orthogonalCircle_eq_of_mem_geodesicLine (p : AdmissibleParam) (j : Fin 8)
    {a : PoincareDisc} {u : Circle}
    (hj : (V p j).toPoincare ∈ Set.range (PoincareDisc.geodesicLine a u))
    (hj1 : (V p (j + 1)).toPoincare ∈ Set.range (PoincareDisc.geodesicLine a u)) :
    (conj (u : ℂ) * (PoincareDisc.toUnitDisc a : ℂ)).im ≠ 0 ∧
      orthogonalCircleCenter (u : ℂ) (PoincareDisc.toUnitDisc a : ℂ) = circleCenter p j ∧
      orthogonalCircleRadius (u : ℂ) (PoincareDisc.toUnitDisc a : ℂ) = sideRadius p j := by
  have hA : (conj (u : ℂ) * (PoincareDisc.toUnitDisc a : ℂ)).im ≠ 0 := by
    intro h0
    have hrng := PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_setOf_im a u h0
    obtain ⟨t₀, ht₀⟩ := hj; obtain ⟨t₁, ht₁⟩ := hj1
    have hm0 : (V p j : ℂ) ∈ Set.range (fun t : ℝ ↦
        ((PoincareDisc.toUnitDisc (PoincareDisc.geodesicLine a u t) :
          Complex.UnitDisc) : ℂ)) := ⟨t₀, by simp [ht₀]⟩
    have hm1 : (V p (j + 1) : ℂ) ∈ Set.range (fun t : ℝ ↦
        ((PoincareDisc.toUnitDisc (PoincareDisc.geodesicLine a u t) :
          Complex.UnitDisc) : ℂ)) := ⟨t₁, by simp [ht₁]⟩
    rw [hrng] at hm0 hm1
    have h0' : (conj (u : ℂ) * (V p j : ℂ)).im = 0 := hm0.2
    have h1' : (conj (u : ℂ) * (V p (j + 1) : ℂ)).im = 0 := hm1.2
    have hcu : (u : ℂ) * conj (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    have heq : star (V p j : ℂ) * (V p (j + 1) : ℂ) =
        star (conj (u : ℂ) * (V p j : ℂ)) * (conj (u : ℂ) * (V p (j + 1) : ℂ)) := by
      simp only [Complex.star_def, map_mul, Complex.conj_conj]
      calc conj (V p j : ℂ) * (V p (j + 1) : ℂ)
          = ((u : ℂ) * conj (u : ℂ)) * (conj (V p j : ℂ) * (V p (j + 1) : ℂ)) := by
              rw [hcu, one_mul]
        _ = (u : ℂ) * conj (V p j : ℂ) * (conj (u : ℂ) * (V p (j + 1) : ℂ)) := by ring
    apply (im_star_V_mul_V_add_one_pos p j).ne'
    rw [heq, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, h0', h1']; ring
  have hrng := PoincareDisc.range_coe_toUnitDisc_geodesicLine_eq_ball_inter_sphere a u hA
  set c' : ℂ := orthogonalCircleCenter (u : ℂ) (PoincareDisc.toUnitDisc a : ℂ)
  set R' : ℝ := orthogonalCircleRadius (u : ℂ) (PoincareDisc.toUnitDisc a : ℂ)
  have hR'_pos : 0 < R' := orthogonalCircleRadius_pos (PoincareDisc.toUnitDisc a).norm_lt_one hA
  have horth' : ‖c'‖ ^ 2 = R' ^ 2 + 1 := norm_orthogonalCircleCenter_sq (Circle.norm_coe u) hA
  obtain ⟨t₀, ht₀⟩ := hj; obtain ⟨t₁, ht₁⟩ := hj1
  have hm0' : (V p j : ℂ) ∈ Metric.sphere c' R' := by
    have h : (V p j : ℂ) ∈ Set.range (fun t : ℝ ↦
        ((PoincareDisc.toUnitDisc (PoincareDisc.geodesicLine a u t) :
          Complex.UnitDisc) : ℂ)) := ⟨t₀, by simp [ht₀]⟩
    rw [hrng] at h; exact h.2
  have hm1' : (V p (j + 1) : ℂ) ∈ Metric.sphere c' R' := by
    have h : (V p (j + 1) : ℂ) ∈ Set.range (fun t : ℝ ↦
        ((PoincareDisc.toUnitDisc (PoincareDisc.geodesicLine a u t) :
          Complex.UnitDisc) : ℂ)) := ⟨t₁, by simp [ht₁]⟩
    rw [hrng] at h; exact h.2
  set d : ℂ := conj (c' - circleCenter p j)
  set z₀ : ℂ := (V p j : ℂ); set z₁ : ℂ := (V p (j + 1) : ℂ)
  have horth_j : ‖circleCenter p j‖ ^ 2 = sideRadius p j ^ 2 + 1 := by
    rw [norm_circleCenter_sq, add_comm]
  have hd_re_0 : d.re * z₀.re - d.im * z₀.im = 0 := by
    have ha' := two_mul_re_conj_mul_eq horth' hm0'
    have hb' := two_mul_re_conj_mul_eq horth_j (coe_V_mem_sphere_circleCenter p j)
    have : (d * z₀).re = 0 := by simp only [d, map_sub, sub_mul, Complex.sub_re]; linarith
    simpa [Complex.mul_re] using this
  have hd_re_1 : d.re * z₁.re - d.im * z₁.im = 0 := by
    have ha' := two_mul_re_conj_mul_eq horth' hm1'
    have hb' := two_mul_re_conj_mul_eq horth_j (coe_V_add_one_mem_sphere_circleCenter p j)
    have : (d * z₁).re = 0 := by simp only [d, map_sub, sub_mul, Complex.sub_re]; linarith
    simpa [Complex.mul_re] using this
  have hdet_eq : z₀.re * z₁.im - z₀.im * z₁.re ≠ 0 := fun h ↦
    (im_star_V_mul_V_add_one_pos p j).ne' (by
      simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination h)
  have hd_re : d.re = 0 := (mul_eq_zero.mp (by
    calc d.re * (z₀.re * z₁.im - z₀.im * z₁.re)
        = (d.re * z₀.re - d.im * z₀.im) * z₁.im -
            (d.re * z₁.re - d.im * z₁.im) * z₀.im := by ring
      _ = 0 := by rw [hd_re_0, hd_re_1]; ring)).resolve_right hdet_eq
  have hd_im : d.im = 0 := (mul_eq_zero.mp (by
    calc d.im * (z₀.re * z₁.im - z₀.im * z₁.re)
        = (d.re * z₀.re - d.im * z₀.im) * z₁.re -
            (d.re * z₁.re - d.im * z₁.im) * z₀.re := by ring
      _ = 0 := by rw [hd_re_0, hd_re_1]; ring)).resolve_right hdet_eq
  have hc_eq : c' = circleCenter p j :=
    sub_eq_zero.mp (star_eq_zero.mp (Complex.ext hd_re hd_im))
  have hR_eq : R' = sideRadius p j := by
    rw [hc_eq] at horth'
    have hsq : R' ^ 2 = sideRadius p j ^ 2 := by linarith [horth', horth_j]
    nlinarith [hR'_pos, sideRadius_pos p j]
  exact ⟨hA, hc_eq, hR_eq⟩

end GeodesicSides

/-! ### 2. Cayley Transport to `ℍ` and `octagonH : CompactConvexPolygon 8` -/

section OctagonH

/-- The eight vertices mapped to `ℍ` via `(discCoordinateHomeomorph UpperHalfPlane.I).symm`. -/
def vertexH (p : AdmissibleParam) (j : Fin 8) : ℍ :=
  (discCoordinateHomeomorph UpperHalfPlane.I).symm (V p j)

theorem vertexH_def (p : AdmissibleParam) (j : Fin 8) :
    vertexH p j = (discCoordinateHomeomorph UpperHalfPlane.I).symm (V p j) := by rfl

/-- Cayley coordinate `discCoordinateHomeomorph UpperHalfPlane.I` rescales hyperbolic distances by
exactly `1 / 2` between `ℍ` (curvature `-1`) and `TauCeti.PoincareDisc` (curvature `-4`). -/
theorem dist_discCoordinateHomeomorph_symm (w₁ w₂ : Complex.UnitDisc) :
    dist ((discCoordinateHomeomorph UpperHalfPlane.I).symm w₁)
        ((discCoordinateHomeomorph UpperHalfPlane.I).symm w₂) =
      2 * dist w₁.toPoincare w₂.toPoincare := by
  set z₁ : ℍ := (discCoordinateHomeomorph UpperHalfPlane.I).symm w₁
  set z₂ : ℍ := (discCoordinateHomeomorph UpperHalfPlane.I).symm w₂
  have hw₁ : (w₁ : ℂ) = ((z₁ : ℂ) - Complex.I) / ((z₁ : ℂ) + Complex.I) := by
    simpa [z₁, discCoordinate_def] using
      (discCoordinate_discCoordinateHomeomorph_symm UpperHalfPlane.I w₁).symm
  have hw₂ : (w₂ : ℂ) = ((z₂ : ℂ) - Complex.I) / ((z₂ : ℂ) + Complex.I) := by
    simpa [z₂, discCoordinate_def] using
      (discCoordinate_discCoordinateHomeomorph_symm UpperHalfPlane.I w₂).symm
  have hz₁I : (z₁ : ℂ) + Complex.I ≠ 0 := by
    simpa [Complex.conj_I] using coe_sub_conj_ne_zero UpperHalfPlane.I z₁
  have hz₂I : (z₂ : ℂ) + Complex.I ≠ 0 := by
    simpa [Complex.conj_I] using coe_sub_conj_ne_zero UpperHalfPlane.I z₂
  have hcj : star ((z₂ : ℂ) + Complex.I) = conj (z₂ : ℂ) - Complex.I := by
    simp [Complex.conj_I, sub_eq_add_neg]
  have hz₂Ic : conj (z₂ : ℂ) - Complex.I ≠ 0 := hcj ▸ star_ne_zero.mpr hz₂I
  have hz₁₂ : (z₁ : ℂ) - conj (z₂ : ℂ) ≠ 0 := coe_sub_conj_ne_zero z₂ z₁
  have hp_eq : TauCeti.pseudoHyperbolicExpr (w₁ : ℂ) (w₂ : ℂ) = Real.tanh (dist z₁ z₂ / 2) := by
    rw [TauCeti.pseudoHyperbolicExpr_def, ← UpperHalfPlane.norm_discCoordinate z₂ z₁,
      discCoordinate_def, hw₁, hw₂]
    have hnum : ((z₁ : ℂ) - Complex.I) / ((z₁ : ℂ) + Complex.I) -
        ((z₂ : ℂ) - Complex.I) / ((z₂ : ℂ) + Complex.I) =
        2 * Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) /
          (((z₁ : ℂ) + Complex.I) * ((z₂ : ℂ) + Complex.I)) := by
      field_simp [hz₁I, hz₂I]; ring
    have hden : 1 - starRingEnd ℂ (((z₂ : ℂ) - Complex.I) / ((z₂ : ℂ) + Complex.I)) *
        (((z₁ : ℂ) - Complex.I) / ((z₁ : ℂ) + Complex.I)) =
        2 * Complex.I * (conj (z₂ : ℂ) - (z₁ : ℂ)) /
          ((conj (z₂ : ℂ) - Complex.I) * ((z₁ : ℂ) + Complex.I)) := by
      rw [map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add,
        show conj (z₂ : ℂ) + -Complex.I = conj (z₂ : ℂ) - Complex.I from
          (sub_eq_add_neg _ _).symm]
      field_simp [hz₂Ic, hz₁I]; ring
    rw [hnum, hden, div_div_div_eq]
    have hsimp : (2 * Complex.I * ((z₁ : ℂ) - (z₂ : ℂ))) *
          ((conj (z₂ : ℂ) - Complex.I) * ((z₁ : ℂ) + Complex.I)) /
          (((z₁ : ℂ) + Complex.I) * ((z₂ : ℂ) + Complex.I) *
            (2 * Complex.I * (conj (z₂ : ℂ) - (z₁ : ℂ)))) =
        (((z₁ : ℂ) - (z₂ : ℂ)) / (conj (z₂ : ℂ) - (z₁ : ℂ))) *
          ((conj (z₂ : ℂ) - Complex.I) / ((z₂ : ℂ) + Complex.I)) := by
      have hz₂₁ : conj (z₂ : ℂ) - (z₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hz₁₂).symm
      field_simp [hz₁I, hz₂I, hz₂₁, Complex.I_ne_zero]
    have hnorm_unit : ‖(conj (z₂ : ℂ) - Complex.I) / ((z₂ : ℂ) + Complex.I)‖ = 1 := by
      rw [norm_div, ← hcj, norm_star, div_self (norm_ne_zero_iff.mpr hz₂I)]
    rw [hsimp, norm_mul, hnorm_unit, mul_one, norm_div, norm_div, norm_sub_rev (conj (z₂ : ℂ))]
  rw [TauCeti.PoincareDisc.dist_eq, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
    TauCeti.PoincareDisc.toUnitDisc_toPoincare, TauCeti.hyperbolicDist_def, hp_eq,
    Real.artanh_tanh]
  ring

theorem dist_vertexH_eq_two_mul_dist_poincare (p : AdmissibleParam) (j k : Fin 8) :
    dist (vertexH p j) (vertexH p k) = 2 * dist (V p j).toPoincare (V p k).toPoincare :=
  dist_discCoordinateHomeomorph_symm (V p j) (V p k)

theorem rotation_smul_discCoordinateHomeomorph_symm (φ : ℝ) (w : Complex.UnitDisc) :
    (↑(Matrix.SpecialLinearGroup.rotation (φ / 2)) : PSL(2, ℝ)) •
        (discCoordinateHomeomorph UpperHalfPlane.I).symm w =
      (discCoordinateHomeomorph UpperHalfPlane.I).symm (SU11.rot φ • w) := by
  apply (discCoordinateHomeomorph UpperHalfPlane.I).injective
  apply Complex.UnitDisc.coe_injective
  rw [coe_discCoordinateHomeomorph_apply, coe_discCoordinateHomeomorph_apply,
    discCoordinate_discCoordinateHomeomorph_symm, SU11.coe_rot_smul_unitDisc]
  have hfix : (↑(Matrix.SpecialLinearGroup.rotation (φ / 2)) : PSL(2, ℝ)) •
      UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.pslMk_smul]; exact TauCeti.UpperHalfPlane.rotation_smul_I (φ / 2)
  rw [discCoordinate_psl_smul_of_smul_eq_self hfix, discCoordinate_discCoordinateHomeomorph_symm]
  have hsmul : Matrix.ProjectiveSpecialLinearGroup.smulDeriv
      (↑(Matrix.SpecialLinearGroup.rotation (φ / 2)) : PSL(2, ℝ)) UpperHalfPlane.I =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    have hv := velocity_def (↑(Matrix.SpecialLinearGroup.rotation (φ / 2)) : PSL(2, ℝ)) 0
    rw [geodesicLine_zero, one_smul, Real.exp_zero, Complex.ofReal_one, mul_one,
      velocity_rotation_zero] at hv
    have hmul : Complex.I * Complex.exp (2 * ((φ / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.I := by
      rw [mul_comm Complex.I]; congr 2; push_cast; ring
    exact mul_right_cancel₀ Complex.I_ne_zero (hv.symm.trans hmul)
  rw [hsmul]

/-- `π / 4` rotation in `PSL(2, ℝ)` shifts `vertexH p` indices by `2`. -/
theorem rotation_pi_div_four_smul_vertexH (p : AdmissibleParam) (j : Fin 8) :
    (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 4)) : PSL(2, ℝ)) • vertexH p j =
      vertexH p (j + 2) := by
  rw [vertexH_def, vertexH_def, show (Real.pi / 4 : ℝ) = (Real.pi / 2) / 2 by ring,
    rotation_smul_discCoordinateHomeomorph_symm, rot_pi_div_two_smul_V]

theorem rotation_neg_alpha_div_two_smul_vertexH (p : AdmissibleParam) (j : Fin 8) :
    (↑(Matrix.SpecialLinearGroup.rotation (-p.α / 2)) : PSL(2, ℝ)) • vertexH p (j + 1) =
      vertexH p.dual j := by
  rw [vertexH_def, vertexH_def, rotation_smul_discCoordinateHomeomorph_symm,
    rot_neg_alpha_smul_V]

theorem discCoordinateHomeomorph_symm_re (w : Complex.UnitDisc) :
    ((discCoordinateHomeomorph UpperHalfPlane.I).symm w).re =
      -(2 * (w : ℂ).im) / Complex.normSq (1 - (w : ℂ)) := by
  rw [← UpperHalfPlane.coe_re, coe_discCoordinateHomeomorph_symm_apply, UpperHalfPlane.coe_I,
    Complex.conj_I]
  have hden : 1 - (w : ℂ) ≠ 0 := sub_ne_zero.mpr w.coe_ne_one.symm
  have hcj : conj (1 - (w : ℂ)) = 1 - conj (w : ℂ) := by simp
  have hden_c : 1 - conj (w : ℂ) ≠ 0 := hcj ▸ star_ne_zero.mpr hden
  have hmul : (1 - (w : ℂ)) * (1 - conj (w : ℂ)) = (Complex.normSq (1 - (w : ℂ)) : ℂ) := by
    rw [← hcj, Complex.mul_conj]
  have heq : (Complex.I - -Complex.I * (w : ℂ)) / (1 - (w : ℂ)) =
      (Complex.I * (1 + (w : ℂ)) * (1 - conj (w : ℂ))) / (Complex.normSq (1 - (w : ℂ)) : ℂ) := by
    rw [← hmul]
    calc (Complex.I - -Complex.I * (w : ℂ)) / (1 - (w : ℂ))
        = (Complex.I * (1 + (w : ℂ))) / (1 - (w : ℂ)) := by ring
      _ = (Complex.I * (1 + (w : ℂ)) * (1 - conj (w : ℂ))) /
            ((1 - (w : ℂ)) * (1 - conj (w : ℂ))) := (mul_div_mul_right _ _ hden_c).symm
  rw [heq, Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem vertexH_zero_eq (p : AdmissibleParam) :
    (vertexH p 0 : ℂ) = Complex.I * (((1 + p.a) / (1 - p.a) : ℝ) : ℂ) := by
  have hV0 : (V p 0 : ℂ) = (p.a : ℂ) := by rw [coe_V, vertexComplex_def]; simp
  rw [vertexH_def, coe_discCoordinateHomeomorph_symm_apply, UpperHalfPlane.coe_I, Complex.conj_I,
    hV0]
  push_cast
  field_simp [(by exact_mod_cast (sub_pos.mpr p.a_lt_one).ne' : (1 - (p.a : ℂ)) ≠ 0)]
  ring

theorem vertexH_zero_re (p : AdmissibleParam) : (vertexH p 0).re = 0 := by
  rw [← UpperHalfPlane.coe_re, vertexH_zero_eq, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem vertexH_one_re_neg (p : AdmissibleParam) : (vertexH p 1).re < 0 := by
  rw [vertexH_def, discCoordinateHomeomorph_symm_re]
  have him_eq : (V p 1 : ℂ).im = (1 + Real.tan p.αt) / (2 * p.a) := by
    rw [coe_V_one_eq, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : 0 < (V p 1 : ℂ).im := by
    rw [him_eq]; exact div_pos (one_add_tan_αt_pos p) (mul_pos two_pos p.a_pos)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith))
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr (V p 1).coe_ne_one.symm))

theorem cayley_circle_pullback (c : ℂ) (R : ℝ) (hc_re : c.re ≠ 1)
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) (w : Complex.UnitDisc) :
    Complex.normSq (((discCoordinateHomeomorph UpperHalfPlane.I).symm w : ℂ) + Complex.I) *
        (Complex.normSq ((w : ℂ) - c) - R ^ 2) =
      2 * (1 - c.re) *
        (Complex.normSq (((discCoordinateHomeomorph UpperHalfPlane.I).symm w : ℂ) -
          ((-c.im / (1 - c.re) : ℝ) : ℂ)) - (R / (1 - c.re)) ^ 2) := by
  set Z : ℍ := (discCoordinateHomeomorph UpperHalfPlane.I).symm w
  have hwZ : (w : ℂ) = ((Z : ℂ) - Complex.I) / ((Z : ℂ) + Complex.I) := by
    simpa [Z, discCoordinate_def] using
      (discCoordinate_discCoordinateHomeomorph_symm UpperHalfPlane.I w).symm
  have hZI : (Z : ℂ) + Complex.I ≠ 0 := by
    simpa [Complex.conj_I] using coe_sub_conj_ne_zero UpperHalfPlane.I Z
  have hcns : c.re ^ 2 + c.im ^ 2 = R ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at horth; linarith
  have hsub : (w : ℂ) - c = ((Z : ℂ) - Complex.I - c * ((Z : ℂ) + Complex.I)) /
      ((Z : ℂ) + Complex.I) := by
    rw [hwZ]; field_simp [hZI]
  rw [hsub, Complex.normSq_div, mul_sub, mul_div_cancel₀ _ (Complex.normSq_pos.mpr hZI).ne']
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have hd : 1 - c.re ≠ 0 := sub_ne_zero.mpr hc_re.symm
  have him2 : c.im ^ 2 = R ^ 2 + 1 - c.re ^ 2 := by linarith
  field_simp [hd]; ring_nf; rw [him2]; ring

private theorem circleCenter_zero_re_gt_one (p : AdmissibleParam) :
    1 < (circleCenter p 0).re := by
  have hre : (circleCenter p 0).re = (1 + p.a ^ 2) / (2 * p.a) := by
    rw [circleCenter_zero, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, lt_div_iff₀ (by positivity [p.a_pos])]
  nlinarith [sq_pos_of_pos (sub_pos.mpr p.a_lt_one)]

theorem circleCenter_vertexH_of_sphere {z w : ℍ} {vz vw : Complex.UnitDisc}
    (hz : z = (discCoordinateHomeomorph UpperHalfPlane.I).symm vz)
    (hw : w = (discCoordinateHomeomorph UpperHalfPlane.I).symm vw)
    (hre : z.re ≠ w.re) {c : ℂ} {R : ℝ} (hc1 : c.re ≠ 1) (horth : ‖c‖ ^ 2 = R ^ 2 + 1)
    (hvz : Complex.normSq ((vz : ℂ) - c) = R ^ 2)
    (hvw : Complex.normSq ((vw : ℂ) - c) = R ^ 2) :
    UpperHalfPlane.circleCenter z w = -c.im / (1 - c.re) := by
  have hpb0 := cayley_circle_pullback c R hc1 horth vz
  have hpb1 := cayley_circle_pullback c R hc1 horth vw
  rw [hvz, sub_self, mul_zero] at hpb0
  rw [hvw, sub_self, mul_zero] at hpb1
  have h2c : 2 * (1 - c.re) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hc1.symm)
  have hn0 : Complex.normSq ((z : ℂ) - ((-c.im / (1 - c.re) : ℝ) : ℂ)) =
      (R / (1 - c.re)) ^ 2 := by
    rw [hz]; exact sub_eq_zero.mp ((mul_eq_zero.mp hpb0.symm).resolve_left h2c)
  have hn1 : Complex.normSq ((w : ℂ) - ((-c.im / (1 - c.re) : ℝ) : ℂ)) =
      (R / (1 - c.re)) ^ 2 := by
    rw [hw]; exact sub_eq_zero.mp ((mul_eq_zero.mp hpb1.symm).resolve_left h2c)
  exact UpperHalfPlane.circleCenter_eq_of_normSq_eq hre (hn0.trans hn1.symm)

theorem circleCenter_vertexH_zero_one (p : AdmissibleParam) :
    UpperHalfPlane.circleCenter (vertexH p 0) (vertexH p 1) =
      -(circleCenter p 0).im / (1 - (circleCenter p 0).re) := by
  have h01_re : (vertexH p 0).re ≠ (vertexH p 1).re := by
    rw [vertexH_zero_re]; exact (vertexH_one_re_neg p).ne'
  have h1 := (normSq_V_mem_sphere p 0).2
  rw [show (0 + 1 : Fin 8) = 1 by decide] at h1
  exact circleCenter_vertexH_of_sphere (vertexH_def p 0) (vertexH_def p 1) h01_re
    (circleCenter_zero_re_gt_one p).ne' (by rw [norm_circleCenter_sq p 0, add_comm])
    (normSq_V_mem_sphere p 0).1 h1

private theorem normSq_V_sub_circleCenter_zero_gt (p : AdmissibleParam) {j : Fin 8}
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    sideRadius p 0 ^ 2 < Complex.normSq ((V p j : ℂ) - circleCenter p 0) := by
  have horth : Complex.normSq (circleCenter p 0) = sideRadius p 0 ^ 2 + 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleCenter_sq p 0, add_comm]
  rw [Complex.normSq_sub, horth, mul_comm (V p j : ℂ)]
  have hc0 : conj (circleCenter p 0) =
      (((1 + p.a ^ 2 : ℝ) : ℂ) - Complex.I * ((p.a ^ 2 + Real.tan p.αt : ℝ) : ℂ)) /
        ((2 * p.a : ℝ) : ℂ) := by
    rw [circleCenter_zero, TPlus_def, ← AdmissibleParam.αt_def, map_div₀, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have hre_formula (z : ℂ) :
      (conj (circleCenter p 0) * z).re =
        ((1 + p.a ^ 2) * z.re + (p.a ^ 2 + Real.tan p.αt) * z.im) / (2 * p.a) := by
    rw [hc0, div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.mul_im, one_mul, zero_add]
    ring
  have key (z : ℂ) (hpos : 0 < (Complex.normSq z + 1) * p.a - (1 + p.a ^ 2) * z.re -
      (p.a ^ 2 + Real.tan p.αt) * z.im) :
      sideRadius p 0 ^ 2 <
        Complex.normSq z + (sideRadius p 0 ^ 2 + 1) - 2 * (conj (circleCenter p 0) * z).re := by
    have hdiff : 0 < Complex.normSq z + 1 - 2 * (conj (circleCenter p 0) * z).re := by
      rw [hre_formula, show Complex.normSq z + 1 - 2 * (((1 + p.a ^ 2) * z.re +
          (p.a ^ 2 + Real.tan p.αt) * z.im) / (2 * p.a)) =
          ((Complex.normSq z + 1) * p.a - (1 + p.a ^ 2) * z.re -
            (p.a ^ 2 + Real.tan p.αt) * z.im) / p.a by field_simp [p.a_pos.ne']; ring]
      exact div_pos hpos p.a_pos
    linarith
  have ha0 : 0 < p.a := p.a_pos
  have ht1 : 0 < 1 - Real.tan p.αt := one_sub_tan_αt_pos p
  have hV1_re : (V p 1 : ℂ).re = (1 - Real.tan p.αt) / (2 * p.a) := by
    rw [coe_V_one_eq, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hV1_im : (V p 1 : ℂ).im = (1 + Real.tan p.αt) / (2 * p.a) := by
    rw [coe_V_one_eq, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hV1_ns : Complex.normSq (V p 1 : ℂ) = (1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) := by
    rw [Complex.normSq_eq_norm_sq, show ‖(V p 1 : ℂ)‖ = bParam p.a p.α by
      rw [norm_coe_V]; simp, bParam_sq_eq]
  have hV2 : (V p 2 : ℂ) = Complex.I * p.a := by rw [coe_V_eq_I_pow]; simp [mul_comm]
  have hV3 : (V p 3 : ℂ) = Complex.I * (V p 1 : ℂ) := by
    rw [show (3 : Fin 8) = 1 + 2 by decide, ← I_mul_coe_V]
  have hV4 : (V p 4 : ℂ) = -(p.a : ℂ) := by
    rw [show (4 : Fin 8) = 2 + 2 by decide, ← I_mul_coe_V, hV2, ← mul_assoc]
    simp only [Complex.I_mul_I]; ring
  have hV5 : (V p 5 : ℂ) = -(V p 1 : ℂ) := by
    rw [show (5 : Fin 8) = 3 + 2 by decide, ← I_mul_coe_V, hV3, ← mul_assoc]
    simp only [Complex.I_mul_I]; ring
  have hV6 : (V p 6 : ℂ) = -Complex.I * p.a := by
    rw [show (6 : Fin 8) = 4 + 2 by decide, ← I_mul_coe_V, hV4]; ring
  have hV7 : (V p 7 : ℂ) = -Complex.I * (V p 1 : ℂ) := by
    rw [show (7 : Fin 8) = 5 + 2 by decide, ← I_mul_coe_V, hV5]; ring
  have hj_cases : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    fin_cases j
    · exact absurd rfl hj0
    · exact absurd rfl hj1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  apply key
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hV2]; simp only [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith [sq_pos_of_pos ha0]
  · have h_eq : ((1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) + 1) * p.a -
        (1 + p.a ^ 2) * -((1 + Real.tan p.αt) / (2 * p.a)) -
        (p.a ^ 2 + Real.tan p.αt) * ((1 - Real.tan p.αt) / (2 * p.a)) =
        (p.a ^ 2 * (1 + Real.tan p.αt) + (1 + Real.tan p.αt ^ 2)) / p.a := by
      field_simp [ha0.ne']; ring
    rw [hV3, Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.I_mul_re, Complex.I_mul_im,
      hV1_ns, hV1_re, hV1_im, h_eq]
    exact div_pos
      (by nlinarith [one_add_tan_αt_pos p, sq_pos_of_pos ha0, sq_nonneg (Real.tan p.αt)]) ha0
  · rw [hV4]; simp only [Complex.normSq_neg, Complex.normSq_ofReal, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [sq_pos_of_pos ha0]
  · have h_eq : ((1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) + 1) * p.a -
        (1 + p.a ^ 2) * -((1 - Real.tan p.αt) / (2 * p.a)) -
        (p.a ^ 2 + Real.tan p.αt) * -((1 + Real.tan p.αt) / (2 * p.a)) =
        (2 * p.a ^ 2 + 1 + Real.tan p.αt ^ 2) / p.a := by
      field_simp [ha0.ne']; ring
    rw [hV5, Complex.normSq_neg, Complex.neg_re, Complex.neg_im, hV1_ns, hV1_re, hV1_im, h_eq]
    positivity
  · rw [hV6]; simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [one_add_tan_αt_pos p, sq_pos_of_pos ha0]
  · have h_eq : ((1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) + 1) * p.a -
        (1 + p.a ^ 2) * ((1 + Real.tan p.αt) / (2 * p.a)) -
        (p.a ^ 2 + Real.tan p.αt) * -((1 - Real.tan p.αt) / (2 * p.a)) =
        p.a * (1 - Real.tan p.αt) := by
      field_simp [ha0.ne']; ring
    rw [hV7, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      show (-Complex.I * (V p 1 : ℂ)).re = (V p 1 : ℂ).im by simp [neg_mul],
      show (-Complex.I * (V p 1 : ℂ)).im = -(V p 1 : ℂ).re by simp [neg_mul],
      hV1_ns, hV1_re, hV1_im, h_eq]
    exact mul_pos ha0 ht1

private theorem vertexH_mem_leftHalfPlane_zero (p : AdmissibleParam) {j : Fin 8}
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    vertexH p j ∈ leftHalfPlane (geodesicBetween (vertexH p 0) (vertexH p 1)) := by
  have h01_re : (vertexH p 0).re ≠ (vertexH p 1).re := by
    rw [vertexH_zero_re]; exact (vertexH_one_re_neg p).ne'
  rw [mem_leftHalfPlane_geodesicBetween_iff_of_re_ne h01_re, circleCenter_vertexH_zero_one]
  refine mul_neg_of_pos_of_neg (by linarith [vertexH_zero_re p, vertexH_one_re_neg p]) ?_
  set c := circleCenter p 0; set R := sideRadius p 0
  have hc1_neg : 1 - c.re < 0 := sub_neg.mpr (circleCenter_zero_re_gt_one p)
  have hc1_ne : c.re ≠ 1 := fun h ↦ hc1_neg.ne (by linarith)
  have horth : ‖c‖ ^ 2 = R ^ 2 + 1 := by rw [norm_circleCenter_sq p 0, add_comm]
  have hpb0 := cayley_circle_pullback c R hc1_ne horth (V p 0)
  have hpbj := cayley_circle_pullback c R hc1_ne horth (V p j)
  rw [← vertexH_def] at hpb0 hpbj
  rw [(normSq_V_mem_sphere p 0).1, sub_self, mul_zero] at hpb0
  have hn0 : Complex.normSq ((vertexH p 0 : ℂ) - ((-c.im / (1 - c.re) : ℝ) : ℂ)) =
      (R / (1 - c.re)) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hpb0.symm).resolve_left (mul_ne_zero two_ne_zero hc1_neg.ne))
  rw [hn0, sub_neg]
  have hZjI : (vertexH p j : ℂ) + Complex.I ≠ 0 := by
    simpa [Complex.conj_I] using coe_sub_conj_ne_zero UpperHalfPlane.I (vertexH p j)
  have hgt := normSq_V_sub_circleCenter_zero_gt p hj0 hj1
  have hlhs_pos : 0 < Complex.normSq ((vertexH p j : ℂ) + Complex.I) *
      (Complex.normSq ((V p j : ℂ) - c) - R ^ 2) :=
    mul_pos (Complex.normSq_pos.mpr hZjI) (sub_pos.mpr hgt)
  rw [hpbj] at hlhs_pos
  nlinarith [hc1_neg]

private theorem vertexH_mem_leftHalfPlane_one (p : AdmissibleParam) {j : Fin 8}
    (hj1 : j ≠ 1) (hj2 : j ≠ 2) :
    vertexH p j ∈ leftHalfPlane (geodesicBetween (vertexH p 1) (vertexH p 2)) := by
  set g : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (-p.α / 2))
  set k : Fin 8 := j - 1
  have hk0 : k ≠ 0 := fun h ↦ hj1 (by
    rw [← sub_add_cancel j 1]; change k + 1 = 1 at *; rw [h]; decide)
  have hk1 : k ≠ 1 := fun h ↦ hj2 (by
    rw [← sub_add_cancel j 1]; change k + 1 = 2 at *; rw [h]; decide)
  have hmem := vertexH_mem_leftHalfPlane_zero p.dual hk0 hk1
  have hv12 : vertexH p 1 ≠ vertexH p 2 := fun h ↦ by
    have h' := congrArg (fun z : ℍ ↦ (g • z).re) h
    rw [show (1 : Fin 8) = 0 + 1 by decide, show (2 : Fin 8) = 1 + 1 by decide,
      rotation_neg_alpha_div_two_smul_vertexH p 0,
      rotation_neg_alpha_div_two_smul_vertexH p 1, vertexH_zero_re] at h'
    exact (vertexH_one_re_neg p.dual).ne' h'
  rw [← rotation_neg_alpha_div_two_smul_vertexH p 0,
    ← rotation_neg_alpha_div_two_smul_vertexH p 1,
    ← rotation_neg_alpha_div_two_smul_vertexH p k,
    show k + 1 = j from sub_add_cancel j 1,
    show (0 + 1 : Fin 8) = 1 by decide, show (1 + 1 : Fin 8) = 2 by decide,
    geodesicBetween_smul g hv12, ← smul_leftHalfPlane,
    Set.smul_mem_smul_set_iff] at hmem
  exact hmem

private def modEight (m : ℕ) : Fin 8 := ⟨m % 8, Nat.mod_lt m (by decide)⟩

private theorem rotation_pi_div_four_pow_smul_vertexH (p : AdmissibleParam) (m : ℕ) (j : Fin 8) :
    ((↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 4)) : PSL(2, ℝ)) ^ m) • vertexH p j =
      vertexH p (j + modEight (2 * m)) := by
  induction m generalizing j with
  | zero =>
    have h0 : modEight 0 = 0 := rfl
    simp [h0]
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, rotation_pi_div_four_smul_vertexH]
    congr 1
    apply Fin.ext
    simp only [modEight, Fin.val_add]
    have h2 : (2 : Fin 8).val = 2 := rfl
    rw [h2]
    omega

/-- The octagon in the upper half-plane `ℍ` as a canonical `CompactConvexPolygon 8`. -/
def octagonH (p : AdmissibleParam) : CompactConvexPolygon 8 where
  vertex := vertexH p
  three_le := by norm_num
  vertex_mem_leftHalfPlane i j hij hij' := by
    let k : ℕ := i.val / 2
    set g : PSL(2, ℝ) :=
      (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 4)) : PSL(2, ℝ)) ^ k
    let sh : Fin 8 := modEight (2 * k)
    let r : Fin 8 := ⟨i.val % 2, Nat.lt_trans (Nat.mod_lt _ two_pos) (by decide)⟩
    have hi_eq : r + sh = i := by
      apply Fin.ext
      simp only [r, sh, modEight, Fin.val_add]
      have hdiv := Nat.mod_add_div i.val 2
      have hi8 := i.isLt
      omega
    let j0 : Fin 8 := j - sh
    have hj_eq : j0 + sh = j := sub_add_cancel j sh
    have hr_cases : r = 0 ∨ r = 1 := by
      rcases Nat.mod_two_eq_zero_or_one i.val with h | h
      · exact Or.inl (Fin.ext (by simp [r, h]))
      · exact Or.inr (Fin.ext (by simp [r, h]))
    have hj0_r : j0 ≠ r := fun h ↦ hij (by rw [← hj_eq, ← hi_eq, h])
    have hj0_r1 : j0 ≠ r + 1 := fun h ↦ hij' (by rw [← hj_eq, ← hi_eq, h, add_right_comm])
    have hr_mem :
        vertexH p j0 ∈ leftHalfPlane (geodesicBetween (vertexH p r) (vertexH p (r + 1))) :=
      match hr_cases with
      | Or.inl hr0 => by
        rw [hr0, zero_add]
        exact vertexH_mem_leftHalfPlane_zero p (by simpa [hr0] using hj0_r)
          (by simpa [hr0] using hj0_r1)
      | Or.inr hr1 => by
        rw [hr1]
        exact vertexH_mem_leftHalfPlane_one p (by simpa [hr1] using hj0_r)
          (by simpa [hr1] using hj0_r1)
    have hvr : vertexH p r ≠ vertexH p (r + 1) := by
      intro heq
      rcases hr_cases with hr0 | hr1
      · rw [hr0, zero_add] at heq
        have hre := congrArg UpperHalfPlane.re heq
        rw [vertexH_zero_re] at hre
        exact (vertexH_one_re_neg p).ne' hre
      · rw [hr1] at heq
        set rotA : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (-p.α / 2))
        have hre := congrArg (fun z : ℍ ↦ (rotA • z).re) heq
        rw [show (1 : Fin 8) = 0 + 1 by decide, show (0 + 1 + (0 + 1) : Fin 8) = 1 + 1 by decide,
          rotation_neg_alpha_div_two_smul_vertexH p 0,
          rotation_neg_alpha_div_two_smul_vertexH p 1, vertexH_zero_re] at hre
        exact (vertexH_one_re_neg p.dual).ne' hre
    have hsmul := Set.smul_mem_smul_set (a := g) hr_mem
    rw [smul_leftHalfPlane, ← geodesicBetween_smul g hvr, rotation_pi_div_four_pow_smul_vertexH,
      rotation_pi_div_four_pow_smul_vertexH, rotation_pi_div_four_pow_smul_vertexH,
      hj_eq, hi_eq, show r + 1 + sh = i + 1 by rw [← hi_eq, add_right_comm]] at hsmul
    exact hsmul

@[simp]
theorem octagonH_vertex (p : AdmissibleParam) (j : Fin 8) :
    (octagonH p).vertex j = vertexH p j := by rfl

theorem octagonH_dist_add_two (p : AdmissibleParam) (j : Fin 8) :
    dist ((octagonH p).vertex (j + 2)) ((octagonH p).vertex (j + 3)) =
      dist ((octagonH p).vertex j) ((octagonH p).vertex (j + 1)) := by
  simp only [octagonH_vertex, dist_vertexH_eq_two_mul_dist_poincare, dist_V_add_two]

theorem octagonH_dist_opposite_side (p : AdmissibleParam) (j : Fin 8) :
    dist ((octagonH p).vertex j) ((octagonH p).vertex (j + 1)) =
      dist ((octagonH p).vertex (j + 4)) ((octagonH p).vertex (j + 5)) := by
  simp only [octagonH_vertex, dist_vertexH_eq_two_mul_dist_poincare, dist_V_opposite_side]

private lemma cosh_dist_discCoordinateHomeomorph_symm (w₁ w₂ : Complex.UnitDisc) :
    Real.cosh (dist ((discCoordinateHomeomorph UpperHalfPlane.I).symm w₁)
        ((discCoordinateHomeomorph UpperHalfPlane.I).symm w₂)) =
      1 + 2 * Complex.normSq ((w₁ : ℂ) - (w₂ : ℂ)) /
        ((1 - Complex.normSq (w₁ : ℂ)) * (1 - Complex.normSq (w₂ : ℂ))) := by
  rw [dist_discCoordinateHomeomorph_symm, TauCeti.PoincareDisc.dist_eq,
    TauCeti.PoincareDisc.toUnitDisc_toPoincare, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
    TauCeti.hyperbolicDist_def]
  set r : ℝ := TauCeti.pseudoHyperbolicExpr (w₁ : ℂ) (w₂ : ℂ)
  set num : ℝ := Complex.normSq ((w₁ : ℂ) - (w₂ : ℂ))
  set den : ℝ := Complex.normSq (1 - conj (w₂ : ℂ) * (w₁ : ℂ))
  set prod : ℝ := (1 - Complex.normSq (w₁ : ℂ)) * (1 - Complex.normSq (w₂ : ℂ))
  have hdiff : den - num = prod := by
    simp only [den, num, prod, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hw1 : Complex.normSq (w₁ : ℂ) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [w₁.norm_lt_one, norm_nonneg (w₁ : ℂ)]
  have hw2 : Complex.normSq (w₂ : ℂ) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [w₂.norm_lt_one, norm_nonneg (w₂ : ℂ)]
  have hprod_pos : 0 < prod := mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hw2)
  have hden_pos : 0 < den := by linarith [Complex.normSq_nonneg ((w₁ : ℂ) - (w₂ : ℂ))]
  have hr_sq : r ^ 2 = num / den := by
    rw [show r = ‖((w₁ : ℂ) - (w₂ : ℂ)) / (1 - conj (w₂ : ℂ) * (w₁ : ℂ))‖ from
      TauCeti.pseudoHyperbolicExpr_def (w₁ : ℂ) (w₂ : ℂ),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_div]
  have hr_nonneg : 0 ≤ r := by
    rw [show r = ‖((w₁ : ℂ) - (w₂ : ℂ)) / (1 - conj (w₂ : ℂ) * (w₁ : ℂ))‖ from
      TauCeti.pseudoHyperbolicExpr_def (w₁ : ℂ) (w₂ : ℂ)]
    exact norm_nonneg _
  have hr_sq_lt : r ^ 2 < 1 := by rw [hr_sq, div_lt_one hden_pos]; linarith
  have hr_lt : r < 1 := by nlinarith
  have htanh : Real.tanh (Real.artanh r) = r := Real.tanh_artanh ⟨by linarith, hr_lt⟩
  set c : ℝ := Real.cosh (Real.artanh r)
  set s : ℝ := Real.sinh (Real.artanh r)
  have hc_pos : 0 < c := Real.cosh_pos _
  have hs_eq : s = r * c := by
    have h := Real.tanh_eq_sinh_div_cosh (Real.artanh r)
    rw [htanh] at h
    exact ((eq_div_iff hc_pos.ne').mp h).symm
  have hc_sq : c ^ 2 * (1 - r ^ 2) = 1 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (Real.artanh r)
    change c ^ 2 - s ^ 2 = 1 at hcs
    rw [hs_eq] at hcs; linarith
  have hcosh2 : Real.cosh (2 * Real.artanh r) = c ^ 2 * (1 + r ^ 2) := by
    rw [two_mul, Real.cosh_add]; change c * c + s * s = c ^ 2 * (1 + r ^ 2)
    rw [hs_eq]; ring
  have h1r : 1 - r ^ 2 ≠ 0 := by linarith
  have hfrac : Real.cosh (2 * Real.artanh r) = (1 + r ^ 2) / (1 - r ^ 2) := by
    rw [hcosh2, eq_div_iff h1r]
    calc c ^ 2 * (1 + r ^ 2) * (1 - r ^ 2) = c ^ 2 * (1 - r ^ 2) * (1 + r ^ 2) := by ring
      _ = 1 + r ^ 2 := by rw [hc_sq, one_mul]
  change Real.cosh (2 * Real.artanh r) = 1 + 2 * num / prod
  rw [hfrac, hr_sq]
  have hsub : 1 - num / den = prod / den := by
    rw [one_sub_div hden_pos.ne', hdiff]
  have hadd : 1 + num / den = (den + num) / den := by
    rw [one_add_div hden_pos.ne']
  rw [hadd, hsub, div_div_div_cancel_right₀ hden_pos.ne']
  have hden_eq : den = prod + num := by linarith
  rw [hden_eq, show prod + num + num = prod + 2 * num by ring, add_div, div_self hprod_pos.ne']

private lemma cosh_dist_vertexH_zero_one_and_one_two (p : AdmissibleParam) :
    let x := p.a ^ 2
    let y := bParam p.a p.α ^ 2
    let t := Real.tan p.αt
    let D := (1 - x) * (1 - y)
    D * Real.cosh (dist (vertexH p 0) (vertexH p 1)) = x + y + x * y - 1 + 2 * t ∧
    D * Real.cosh (dist (vertexH p 1) (vertexH p 2)) = x + y + x * y - 1 - 2 * t := by
  intro x y t D
  have ha0 : p.a ≠ 0 := p.a_pos.ne'
  have hD_pos : 0 < D := mul_pos (by nlinarith [p.a_lt_one, p.a_pos])
    (by nlinarith [bParam_lt_one p, bParam_pos p])
  have hy_eq : y = (1 + t ^ 2) / (2 * x) := bParam_sq_eq p
  have hV0 : (V p 0 : ℂ) = (p.a : ℂ) := by rw [coe_V, vertexComplex_def]; simp
  have hV2 : (V p 2 : ℂ) = Complex.I * (p.a : ℂ) := by
    rw [coe_V_eq_I_pow]; simp [mul_comm]
  have hV1_re : (V p 1 : ℂ).re = (1 - t) / (2 * p.a) := by
    rw [coe_V_one_eq, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hV1_im : (V p 1 : ℂ).im = (1 + t) / (2 * p.a) := by
    rw [coe_V_one_eq, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hns0 : Complex.normSq (V p 0 : ℂ) = x := by
    rw [Complex.normSq_eq_norm_sq, show ‖(V p 0 : ℂ)‖ = p.a by rw [norm_coe_V]; simp]
  have hns1 : Complex.normSq (V p 1 : ℂ) = y := by
    rw [Complex.normSq_eq_norm_sq, show ‖(V p 1 : ℂ)‖ = bParam p.a p.α by rw [norm_coe_V]; simp]
  have hns2 : Complex.normSq (V p 2 : ℂ) = x := by
    rw [Complex.normSq_eq_norm_sq, show ‖(V p 2 : ℂ)‖ = p.a by rw [norm_coe_V]; simp]
  have h01 : Complex.normSq ((V p 0 : ℂ) - (V p 1 : ℂ)) = x + y - 1 + t := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hV0, Complex.ofReal_re,
      Complex.ofReal_im, hV1_re, hV1_im]
    have hcalc : (p.a - (1 - t) / (2 * p.a)) ^ 2 + (0 - (1 + t) / (2 * p.a)) ^ 2 =
        x + (1 + t ^ 2) / (2 * x) - 1 + t := by
      dsimp only [x]; field_simp [ha0]; ring
    linarith [hcalc, hy_eq]
  have h12 : Complex.normSq ((V p 1 : ℂ) - (V p 2 : ℂ)) = x + y - 1 - t := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hV2, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hV1_re, hV1_im]
    have hcalc : ((1 - t) / (2 * p.a) - (0 * p.a - 1 * 0)) ^ 2 +
        ((1 + t) / (2 * p.a) - (0 * 0 + 1 * p.a)) ^ 2 =
        x + (1 + t ^ 2) / (2 * x) - 1 - t := by
      dsimp only [x]; field_simp [ha0]; ring
    linarith [hcalc, hy_eq]
  constructor
  · rw [vertexH_def, vertexH_def, cosh_dist_discCoordinateHomeomorph_symm, hns0, hns1, h01]
    have hD_eq : (1 - x) * (1 - y) = D := rfl
    rw [hD_eq, mul_add, mul_one, mul_div_cancel₀ _ hD_pos.ne']
    dsimp only [D]; ring
  · rw [vertexH_def, vertexH_def, cosh_dist_discCoordinateHomeomorph_symm, hns1, hns2, h12]
    have hD_eq : (1 - y) * (1 - x) = D := by dsimp only [D]; ring
    rw [hD_eq, mul_add, mul_one, mul_div_cancel₀ _ hD_pos.ne']
    dsimp only [D]; ring

/-- **Octagon hyperbolic perimeter formula (`RieSurfKin.tex`, eq. (15))**:
the sum of the eight hyperbolic side lengths of `octagonH p` equals `perimVal p.a p.α`. -/
theorem sum_dist_octagonH_vertex_eq_perimVal (p : AdmissibleParam) :
    ∑ j : Fin 8, dist ((octagonH p).vertex j) ((octagonH p).vertex (j + 1)) =
      perimVal p.a p.α := by
  set s₀ : ℝ := dist (vertexH p 0) (vertexH p 1)
  set s₁ : ℝ := dist (vertexH p 1) (vertexH p 2)
  have hsum : ∑ j : Fin 8, dist ((octagonH p).vertex j) ((octagonH p).vertex (j + 1)) =
      4 * (s₀ + s₁) := by
    have h2 : dist ((octagonH p).vertex 2) ((octagonH p).vertex 3) = s₀ :=
      octagonH_dist_add_two p 0
    have h3 : dist ((octagonH p).vertex 3) ((octagonH p).vertex 4) = s₁ :=
      octagonH_dist_add_two p 1
    have h4 : dist ((octagonH p).vertex 4) ((octagonH p).vertex 5) = s₀ :=
      (octagonH_dist_add_two p 2).trans h2
    have h5 : dist ((octagonH p).vertex 5) ((octagonH p).vertex 6) = s₁ :=
      (octagonH_dist_add_two p 3).trans h3
    have h6 : dist ((octagonH p).vertex 6) ((octagonH p).vertex 7) = s₀ :=
      (octagonH_dist_add_two p 4).trans h4
    have h7 : dist ((octagonH p).vertex 7) ((octagonH p).vertex 0) = s₁ :=
      (octagonH_dist_add_two p 5).trans h5
    rw [Fin.sum_univ_eight]
    change s₀ + s₁ +
        dist ((octagonH p).vertex 2) ((octagonH p).vertex 3) +
        dist ((octagonH p).vertex 3) ((octagonH p).vertex 4) +
        dist ((octagonH p).vertex 4) ((octagonH p).vertex 5) +
        dist ((octagonH p).vertex 5) ((octagonH p).vertex 6) +
        dist ((octagonH p).vertex 6) ((octagonH p).vertex 7) +
        dist ((octagonH p).vertex 7) ((octagonH p).vertex 0) = 4 * (s₀ + s₁)
    rw [h2, h3, h4, h5, h6, h7]
    ring
  rw [hsum, perimVal_def]
  set x : ℝ := p.a ^ 2
  set y : ℝ := bParam p.a p.α ^ 2
  set t : ℝ := Real.tan p.αt
  set D : ℝ := (1 - x) * (1 - y)
  set R : ℝ := Real.sqrt ((1 - x) ^ 2 + (1 - y) ^ 2)
  set A : ℝ := 1 - x * y
  set arg : ℝ := (A + R) / D
  have hx1 : x < 1 := by nlinarith [p.a_lt_one, p.a_pos]
  have hy1 : y < 1 := by nlinarith [bParam_lt_one p, bParam_pos p]
  have hD_pos : 0 < D := mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1)
  have hA_pos : 0 < A := by nlinarith [sq_nonneg p.a, sq_nonneg (bParam p.a p.α)]
  have hR_sq : R ^ 2 = (1 - x) ^ 2 + (1 - y) ^ 2 := Real.sq_sqrt (by positivity)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * x * y - 1 := by
    have hy_eq : y = (1 + t ^ 2) / (2 * x) := bParam_sq_eq p
    have hx0 : x ≠ 0 := pow_ne_zero 2 p.a_pos.ne'
    have h2xy : 2 * x * y = 1 + t ^ 2 := by rw [hy_eq]; field_simp [hx0]
    linarith
  obtain ⟨hc0, hc1⟩ := cosh_dist_vertexH_zero_one_and_one_two p
  have hc0' : D * Real.cosh s₀ = x + y + x * y - 1 + 2 * t := hc0
  have hc1' : D * Real.cosh s₁ = x + y + x * y - 1 - 2 * t := hc1
  have hsinh_sq : (D ^ 2 * (Real.sinh s₀ * Real.sinh s₁)) ^ 2 = (4 * A * R) ^ 2 := by
    have hs0 : (D * Real.sinh s₀) ^ 2 = (D * Real.cosh s₀) ^ 2 - D ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq s₀; linear_combination -D ^ 2 * h
    have hs1 : (D * Real.sinh s₁) ^ 2 = (D * Real.cosh s₁) ^ 2 - D ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq s₁; linear_combination -D ^ 2 * h
    calc (D ^ 2 * (Real.sinh s₀ * Real.sinh s₁)) ^ 2
        = (D * Real.sinh s₀) ^ 2 * (D * Real.sinh s₁) ^ 2 := by ring
      _ = ((x + y + x * y - 1 + 2 * t) ^ 2 - D ^ 2) *
            ((x + y + x * y - 1 - 2 * t) ^ 2 - D ^ 2) := by rw [hs0, hs1, hc0', hc1']
      _ = ((x + y + x * y - 1) ^ 2 - D ^ 2) ^ 2 + 16 * (t ^ 2) ^ 2 -
            8 * ((x + y + x * y - 1) ^ 2 + D ^ 2) * t ^ 2 := by ring
      _ = 16 * A ^ 2 * ((1 - x) ^ 2 + (1 - y) ^ 2) := by
          rw [ht2]; dsimp only [A, D]; ring
      _ = (4 * A * R) ^ 2 := by rw [mul_pow, mul_pow, hR_sq]; ring
  have hsinh_nonneg : 0 ≤ D ^ 2 * (Real.sinh s₀ * Real.sinh s₁) :=
    mul_nonneg (sq_nonneg D) (mul_nonneg (Real.sinh_nonneg_iff.mpr dist_nonneg)
      (Real.sinh_nonneg_iff.mpr dist_nonneg))
  have h4AR_nonneg : 0 ≤ 4 * A * R :=
    mul_nonneg (mul_nonneg (by norm_num) hA_pos.le) hR_nonneg
  have hsinh_eq : D ^ 2 * (Real.sinh s₀ * Real.sinh s₁) = 4 * A * R := by
    have hprod0 : (D ^ 2 * (Real.sinh s₀ * Real.sinh s₁) - 4 * A * R) *
        (D ^ 2 * (Real.sinh s₀ * Real.sinh s₁) + 4 * A * R) = 0 := by
      linear_combination hsinh_sq
    rcases mul_eq_zero.mp hprod0 with h | h <;> linarith
  have hcosh_prod : D ^ 2 * (Real.cosh s₀ * Real.cosh s₁) =
      2 * (A ^ 2 + R ^ 2) - D ^ 2 := by
    have h1 : D ^ 2 * (Real.cosh s₀ * Real.cosh s₁) =
        (D * Real.cosh s₀) * (D * Real.cosh s₁) := by ring
    rw [h1, hc0', hc1', hR_sq]
    have h2 : (x + y + x * y - 1 + 2 * t) * (x + y + x * y - 1 - 2 * t) =
        (x + y + x * y - 1) ^ 2 - 4 * t ^ 2 := by ring
    rw [h2, ht2]; dsimp only [A, D]; ring
  have hcosh_sum : Real.cosh (s₀ + s₁) = 2 * arg ^ 2 - 1 := by
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
    have hnum : D ^ 2 * Real.cosh (s₀ + s₁) = 2 * (A + R) ^ 2 - D ^ 2 := by
      rw [Real.cosh_add, mul_add, hcosh_prod, hsinh_eq]; ring
    have harg_sq : arg ^ 2 = (A + R) ^ 2 / D ^ 2 := by
      rw [show arg = (A + R) / D from rfl, div_pow]
    rw [harg_sq]
    exact mul_left_cancel₀ hD2 (by
      rw [hnum, mul_sub, mul_one, mul_left_comm, mul_div_cancel₀ _ hD2])
  have hhalf_sq : Real.cosh ((s₀ + s₁) / 2) ^ 2 = arg ^ 2 := by
    have hdbl : Real.cosh (s₀ + s₁) = 2 * Real.cosh ((s₀ + s₁) / 2) ^ 2 - 1 := by
      have h := Real.cosh_add ((s₀ + s₁) / 2) ((s₀ + s₁) / 2)
      rw [add_halves] at h
      have hcs := Real.cosh_sq_sub_sinh_sq ((s₀ + s₁) / 2)
      linear_combination h - hcs
    linarith [hdbl, hcosh_sum]
  have harg_nonneg : 0 ≤ arg := div_nonneg (add_nonneg hA_pos.le hR_nonneg) hD_pos.le
  have hhalf : Real.cosh ((s₀ + s₁) / 2) = arg := by
    have hpos : 0 < Real.cosh ((s₀ + s₁) / 2) := Real.cosh_pos _
    have hprod0 : (Real.cosh ((s₀ + s₁) / 2) - arg) * (Real.cosh ((s₀ + s₁) / 2) + arg) = 0 := by
      linear_combination hhalf_sq
    rcases mul_eq_zero.mp hprod0 with h | h <;> linarith
  have hnonneg : 0 ≤ (s₀ + s₁) / 2 := by
    have h0 : 0 ≤ s₀ := dist_nonneg
    have h1 : 0 ≤ s₁ := dist_nonneg
    linarith
  have harcosh : Real.arcosh arg = (s₀ + s₁) / 2 := by
    rw [← hhalf, Real.arcosh_cosh hnonneg]
  change 4 * (s₀ + s₁) = 8 * Real.arcosh arg
  rw [harcosh]; ring

end OctagonH

end Papers.arxiv_1608_05340

end
