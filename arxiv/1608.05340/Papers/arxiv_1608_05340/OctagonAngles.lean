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

public import Papers.arxiv_1608_05340.OctagonPolygon

import Mathlib.Analysis.Complex.Angle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Octagon Interior Angles, Gauss–Bonnet Area, and Regular Octagon Point

Computes all eight interior angles of `octagonH p : CompactConvexPolygon 8` (`β` at even vertices,
`π / 2 - β` at odd vertices), proves their sum is `2π` and the hyperbolic area is `4π` via
`CompactConvexPolygon.volume_carrier`, and verifies all special identities at the regular octagon
point `(aReg, alphaReg) = (2^(-1/4), π / 4)`.

## Main declarations

* `octagonH_interiorAngle`, `octagonH_interiorAngle_even`, `octagonH_interiorAngle_odd`: exact
  interior angles (`RieSurfKin.tex:152-156`).
* `sum_octagonH_interiorAngle`, `volume_octagonH_carrier`, `area_octagonH_carrier`: angle sum `2π`
  and Gauss–Bonnet hyperbolic area `4π` (`RieSurfKin.tex:148-149`).
* `aReg_sq`, `bParam_reg`, `TPlus_reg`, `TMinus_reg`, `RPlus_eq_RMinus_of_reg`,
  `phiPlus_add_phiMinus_of_reg`, `betaAngle_of_reg`, `rot_pi_div_four_smul_V_of_reg`,
  `dist_V_side_of_reg`, `octagonH_interiorAngle_of_reg`, `octagonH_dist_side_of_reg`,
  `octagonH_vertex_of_reg`: regular octagon properties (`RieSurfKin.tex:169`).

## Source correspondence

* `RieSurfKin.tex:146-158` (eq. (3)): interior angles `β` and `π / 2 - β`, angle sum
  `2π`, and hyperbolic area `4π`.
* `RieSurfKin.tex:169`: regular octagon point `(2^(-1/4), π / 4)`.

## Formalization notes

None in `RieSurfKin.tex:146-170`.
-/

public section

noncomputable section

open Complex Matrix Real Set
open TauCeti (PoincareDisc)
open TauCeti.UpperHalfPlane
open scoped ComplexConjugate MatrixGroups

namespace Papers.arxiv_1608_05340

open UpperHalfPlane

/-! ### 1. Private Helpers -/

section Helpers

private theorem two_mul_a_sq_mul_one_sub_b_sq (p : AdmissibleParam) :
    2 * p.a ^ 2 * (1 - bParam p.a p.α ^ 2) =
      TPlus p.a p.α * TMinus p.a p.α - (1 - p.a ^ 2) ^ 2 := by
  rw [bParam_sq_eq, TPlus_def, TMinus_def, ← AdmissibleParam.αt_def]
  have ha : p.a ≠ 0 := p.a_pos.ne'
  field_simp; ring

private theorem sum_fin_eight (f : Fin 8 → ℝ) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _
  ring

private lemma interiorAngle_eq_abs_arg_of_velocity {A B C : ℍ} {v₁ v₂ : ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hv₁ : velocity (geodesicBetween A B) 0 = (c₁ : ℂ) * v₁)
    (hv₂ : velocity (geodesicBetween A C) 0 = (c₂ : ℂ) * v₂) :
    UpperHalfPlane.interiorAngle A B C = |(v₁ / v₂).arg| := by
  rw [UpperHalfPlane.interiorAngle_def, geodesicAngle_eq_abs_arg, hv₁, hv₂,
    show ((c₁ : ℂ) * v₁) / ((c₂ : ℂ) * v₂) = ((c₁ / c₂ : ℝ) : ℂ) * (v₁ / v₂) by
      push_cast; ring,
    Complex.arg_real_mul _ (div_pos hc₁ hc₂)]

end Helpers

/-! ### 2. Interior Angles and Gauss–Bonnet Area `4π` -/

section AnglesAndArea

private theorem vertexH_seven_re_pos (p : AdmissibleParam) : 0 < (vertexH p 7).re := by
  rw [vertexH_def, discCoordinateHomeomorph_symm_re]
  have him_eq : (V p 7 : ℂ).im = -(1 - Real.tan p.αt) / (2 * p.a) := by
    have hV7 : (V p 7 : ℂ) = (V p 1 : ℂ) * (-Complex.I) := by
      rw [coe_V_eq_I_pow]
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -1 * Complex.I := by rw [Complex.I_sq]
          _ = -Complex.I := by ring
      simp [hI3]
    rw [hV7, coe_V_one_eq, div_mul_eq_mul_div, Complex.div_ofReal_im, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (V p 7 : ℂ).im < 0 := by
    rw [him_eq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (one_sub_tan_αt_pos p)) (mul_pos two_pos p.a_pos)
  exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (V p 7).coe_ne_one.symm))

private theorem circleCenter_seven_eq (p : AdmissibleParam) :
    circleCenter p 7 =
      (((1 + p.a ^ 2 : ℝ) : ℂ) - Complex.I * TMinus p.a p.α) / ((2 * p.a : ℝ) : ℂ) := by
  have hI3 : Complex.I * Complex.I * Complex.I = -Complex.I := by
    calc Complex.I * Complex.I * Complex.I = Complex.I ^ 2 * Complex.I := by ring
      _ = -1 * Complex.I := by rw [Complex.I_sq]
      _ = -Complex.I := by ring
  have hI2 : Complex.I * Complex.I = -1 := by
    calc Complex.I * Complex.I = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  rw [show (7 : Fin 8) = 1 + 2 + 2 + 2 by decide, circleCenter_add_two, circleCenter_add_two,
    circleCenter_add_two, circleCenter_one, ← mul_assoc, ← mul_assoc, hI3, mul_div_assoc']
  congr 1
  calc -Complex.I * ((TMinus p.a p.α : ℂ) + Complex.I * (1 + p.a ^ 2 : ℝ))
      = -(Complex.I * TMinus p.a p.α) - (Complex.I * Complex.I) * (1 + p.a ^ 2 : ℝ) := by ring
    _ = ((1 + p.a ^ 2 : ℝ) : ℂ) - Complex.I * TMinus p.a p.α := by
      rw [hI2]; push_cast; ring

private theorem circleCenter_vertexH_zero_seven (p : AdmissibleParam) :
    UpperHalfPlane.circleCenter (vertexH p 0) (vertexH p 7) =
      -(circleCenter p 7).im / (1 - (circleCenter p 7).re) := by
  have hc_re : (circleCenter p 7).re = (1 + p.a ^ 2) / (2 * p.a) := by
    rw [circleCenter_seven_eq, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hc1 : 1 < (circleCenter p 7).re := by
    rw [hc_re, lt_div_iff₀ (by positivity [p.a_pos])]
    nlinarith [sq_pos_of_pos (sub_pos.mpr p.a_lt_one)]
  have h07_re : (vertexH p 0).re ≠ (vertexH p 7).re := by
    rw [vertexH_zero_re]; exact (vertexH_seven_re_pos p).ne
  have h0 := (normSq_V_mem_sphere p 7).2
  rw [show (7 + 1 : Fin 8) = 0 by decide] at h0
  exact circleCenter_vertexH_of_sphere (vertexH_def p 0) (vertexH_def p 7) h07_re hc1.ne'
    (by rw [norm_circleCenter_sq p 7, add_comm]) h0 (normSq_V_mem_sphere p 7).1

private theorem octagonH_interiorAngle_zero (p : AdmissibleParam) :
    (octagonH p).interiorAngle 0 = betaAngle p.a p.α := by
  rw [CompactConvexPolygon.interiorAngle_def, octagonH_vertex, octagonH_vertex, octagonH_vertex,
    show (0 : Fin 8) - 1 = 7 by decide, show (0 : Fin 8) + 1 = 1 by decide]
  have h01_re : (vertexH p 0).re ≠ (vertexH p 1).re := by
    rw [vertexH_zero_re]; exact (vertexH_one_re_neg p).ne'
  have h07_re : (vertexH p 0).re ≠ (vertexH p 7).re := by
    rw [vertexH_zero_re]; exact (vertexH_seven_re_pos p).ne
  obtain ⟨μ₂, hμ₂_sign, hv₂⟩ := exists_velocity_geodesicBetween_zero_eq h01_re
  obtain ⟨μ₁, hμ₁_sign, hv₁⟩ := exists_velocity_geodesicBetween_zero_eq h07_re
  have hμ₂_pos : 0 < μ₂ := by
    have : (vertexH p 1).re - (vertexH p 0).re < 0 := by
      rw [vertexH_zero_re, sub_zero]; exact vertexH_one_re_neg p
    nlinarith
  have hμ₁_neg : μ₁ < 0 := by
    have : 0 < (vertexH p 7).re - (vertexH p 0).re := by
      rw [vertexH_zero_re, sub_zero]; exact vertexH_seven_re_pos p
    nlinarith
  have ha : p.a ≠ 0 := p.a_pos.ne'
  have h1a : 1 - p.a ≠ 0 := (sub_pos.mpr p.a_lt_one).ne'
  have hm₀ : UpperHalfPlane.circleCenter (vertexH p 0) (vertexH p 1) =
      TPlus p.a p.α / (1 - p.a) ^ 2 := by
    have hre0 : 1 - (circleCenter p 0).re = -(1 - p.a) ^ 2 / (2 * p.a) := by
      rw [circleCenter_zero, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [ha]; ring
    have him0 : -(circleCenter p 0).im = -TPlus p.a p.α / (2 * p.a) := by
      rw [circleCenter_zero, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [circleCenter_vertexH_zero_one, hre0, him0]; field_simp [ha, h1a]
  have hm₇ : UpperHalfPlane.circleCenter (vertexH p 0) (vertexH p 7) =
      -TMinus p.a p.α / (1 - p.a) ^ 2 := by
    have hre7 : 1 - (circleCenter p 7).re = -(1 - p.a) ^ 2 / (2 * p.a) := by
      rw [circleCenter_seven_eq, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [ha]; ring
    have him7 : -(circleCenter p 7).im = TMinus p.a p.α / (2 * p.a) := by
      rw [circleCenter_seven_eq, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [circleCenter_vertexH_zero_seven, hre7, him7]; field_simp [ha, h1a]
  have h1a_sq : 0 < (1 - p.a) ^ 2 := sq_pos_of_pos (sub_pos.mpr p.a_lt_one)
  set v₁ : ℂ := ((1 - p.a ^ 2 : ℝ) : ℂ) - Complex.I * TMinus p.a p.α
  set v₂ : ℂ := -((1 - p.a ^ 2 : ℝ) : ℂ) - Complex.I * TPlus p.a p.α
  have h1aC : (1 - (p.a : ℂ)) ≠ 0 := by exact_mod_cast h1a
  have hv₁' : velocity (geodesicBetween (vertexH p 0) (vertexH p 7)) 0 =
      ((-μ₁ / (1 - p.a) ^ 2 : ℝ) : ℂ) * v₁ := by
    rw [hv₁, hm₇, vertexH_zero_eq]
    have hv : (-Complex.I * (Complex.I * (((1 + p.a) / (1 - p.a) : ℝ) : ℂ) -
        (-TMinus p.a p.α / (1 - p.a) ^ 2))) * (1 - p.a) ^ 2 = v₁ := by
      simp only [v₁]; push_cast; field_simp [h1aC]; ring_nf; simp [Complex.I_sq]; ring
    rw [← hv]; push_cast; field_simp [h1a_sq.ne']
  have hv₂' : velocity (geodesicBetween (vertexH p 0) (vertexH p 1)) 0 =
      ((μ₂ / (1 - p.a) ^ 2 : ℝ) : ℂ) * v₂ := by
    rw [hv₂, hm₀, vertexH_zero_eq]
    have hv : (Complex.I * (Complex.I * (((1 + p.a) / (1 - p.a) : ℝ) : ℂ) -
        TPlus p.a p.α / (1 - p.a) ^ 2)) * (1 - p.a) ^ 2 = v₂ := by
      simp only [v₂]; push_cast; field_simp [h1aC]; ring_nf; simp [Complex.I_sq]; ring
    rw [← hv]; push_cast; field_simp [h1a_sq.ne']
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    ring_nf at hre; nlinarith [p.a_pos, p.a_lt_one]
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    ring_nf at hre; nlinarith [p.a_pos, p.a_lt_one]
  rw [interiorAngle_eq_abs_arg_of_velocity (div_pos (neg_pos.mpr hμ₁_neg) h1a_sq)
    (div_pos hμ₂_pos h1a_sq) hv₁' hv₂']
  have hprod : v₁ * conj v₂ = ((2 * p.a ^ 2 : ℝ) : ℂ) *
      (((1 - bParam p.a p.α ^ 2 : ℝ) : ℂ) + Complex.I * ((1 - p.a ^ 2 : ℝ) : ℂ)) := by
    have hcv₂ : conj v₂ = -((1 - p.a ^ 2 : ℝ) : ℂ) + Complex.I * TPlus p.a p.α := by
      simp only [v₂, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hTP : (TPlus p.a p.α : ℂ) + (TMinus p.a p.α : ℂ) = 2 * (p.a : ℂ) ^ 2 := by
      rw [TPlus_def, TMinus_def]; push_cast; ring
    have hTPm : (TPlus p.a p.α : ℂ) * (TMinus p.a p.α : ℂ) - ((1 - p.a ^ 2 : ℝ) : ℂ) ^ 2 =
        2 * (p.a : ℂ) ^ 2 * ((1 - bParam p.a p.α ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (two_mul_a_sq_mul_one_sub_b_sq p).symm
    rw [hcv₂]
    calc v₁ * (-((1 - p.a ^ 2 : ℝ) : ℂ) + Complex.I * TPlus p.a p.α)
        = (TPlus p.a p.α * TMinus p.a p.α - ((1 - p.a ^ 2 : ℝ) : ℂ) ^ 2) +
            Complex.I * ((1 - p.a ^ 2 : ℝ) * (TPlus p.a p.α + TMinus p.a p.α)) := by
          simp only [v₁]; ring_nf; simp [Complex.I_sq]
      _ = _ := by rw [hTP, hTPm]; push_cast; ring
  have hdiv : v₁ / v₂ = ((2 * p.a ^ 2 / Complex.normSq v₂ : ℝ) : ℂ) *
      (((1 - bParam p.a p.α ^ 2 : ℝ) : ℂ) + Complex.I * ((1 - p.a ^ 2 : ℝ) : ℂ)) := by
    calc v₁ / v₂ = (v₁ * conj v₂) / (v₂ * conj v₂) := by
          field_simp [hv₂_ne, star_ne_zero.mpr hv₂_ne]
      _ = (v₁ * conj v₂) / (Complex.normSq v₂ : ℂ) := by rw [Complex.mul_conj]
      _ = _ := by rw [hprod]; push_cast; ring
  set w : ℂ := ((1 - bParam p.a p.α ^ 2 : ℝ) : ℂ) + Complex.I * ((1 - p.a ^ 2 : ℝ) : ℂ)
  have hw_re : 0 < w.re := by
    rw [show w.re = 1 - bParam p.a p.α ^ 2 by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring]
    nlinarith [bParam_pos p, bParam_lt_one p]
  have hlt := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw_re)
  have harg_w : w.arg = betaAngle p.a p.α := by
    rw [← Real.arctan_tan (abs_lt.1 hlt).1 (abs_lt.1 hlt).2, Complex.tan_arg, betaAngle_def,
      show w.im / w.re = (1 - p.a ^ 2) / (1 - bParam p.a p.α ^ 2) by
        simp only [w, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring]
  rw [hdiv, Complex.arg_real_mul _ (div_pos (mul_pos two_pos (sq_pos_of_pos p.a_pos))
      (Complex.normSq_pos.mpr hv₂_ne)), harg_w, abs_of_pos (betaAngle_pos p)]

private theorem octagonH_interiorAngle_one (p : AdmissibleParam) :
    (octagonH p).interiorAngle 1 = Real.pi / 2 - betaAngle p.a p.α := by
  set g : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (-p.α / 2))
  have hrot : (octagonH p).interiorAngle 1 = (octagonH p.dual).interiorAngle 0 := by
    rw [CompactConvexPolygon.interiorAngle_def, CompactConvexPolygon.interiorAngle_def,
      ← interiorAngle_smul g ((octagonH p).vertex_ne_vertex_sub_one 1)
        ((octagonH p).vertex_ne_vertex_add_one 1),
      octagonH_vertex, octagonH_vertex, octagonH_vertex, octagonH_vertex, octagonH_vertex,
      octagonH_vertex, show (1 : Fin 8) - 1 = 0 by decide, show (1 : Fin 8) + 1 = 2 by decide,
      show (0 : Fin 8) - 1 = 7 by decide, show (0 : Fin 8) + 1 = 1 by decide,
      show (1 : Fin 8) = 0 + 1 by decide, show (2 : Fin 8) = 1 + 1 by decide,
      rotation_neg_alpha_div_two_smul_vertexH p 0,
      rotation_neg_alpha_div_two_smul_vertexH p 1,
      show (0 : Fin 8) + 1 = 1 by decide,
      show g • vertexH p 0 = vertexH p.dual 7 from by
        have h7 : (7 : Fin 8) + 1 = 0 := by decide
        simpa only [h7] using rotation_neg_alpha_div_two_smul_vertexH p 7]
  rw [hrot, octagonH_interiorAngle_zero p.dual, betaAngle_def, betaAngle_def,
    AdmissibleParam.bParam_dual, AdmissibleParam.dual_a]
  have hx_pos : 0 < (1 - p.a ^ 2) / (1 - bParam p.a p.α ^ 2) :=
    div_pos (by nlinarith [p.a_pos, p.a_lt_one]) (by nlinarith [bParam_pos p, bParam_lt_one p])
  rw [show (1 - bParam p.a p.α ^ 2) / (1 - p.a ^ 2) =
      ((1 - p.a ^ 2) / (1 - bParam p.a p.α ^ 2))⁻¹ by rw [inv_div],
    Real.arctan_inv_of_pos hx_pos]

/-- Exact interior angle at every vertex of `octagonH p` (`RieSurfKin.tex:152-156`):
`β` at even vertices `2k`, and `π / 2 - β` at odd vertices `2k + 1`. -/
theorem octagonH_interiorAngle (p : AdmissibleParam) (j : Fin 8) :
    (octagonH p).interiorAngle j =
      if j.val % 2 = 0 then betaAngle p.a p.α else Real.pi / 2 - betaAngle p.a p.α := by
  have hadd2 (k : Fin 8) : (octagonH p).interiorAngle (k + 2) = (octagonH p).interiorAngle k := by
    set g : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 4))
    rw [CompactConvexPolygon.interiorAngle_def, CompactConvexPolygon.interiorAngle_def,
      ← interiorAngle_smul g ((octagonH p).vertex_ne_vertex_sub_one k)
        ((octagonH p).vertex_ne_vertex_add_one k),
      octagonH_vertex, octagonH_vertex, octagonH_vertex, octagonH_vertex, octagonH_vertex,
      octagonH_vertex, rotation_pi_div_four_smul_vertexH p k,
      show g • vertexH p (k - 1) = vertexH p ((k + 2) - 1) by
        rw [rotation_pi_div_four_smul_vertexH, show k - 1 + 2 = k + 2 - 1 by abel],
      show g • vertexH p (k + 1) = vertexH p ((k + 2) + 1) by
        rw [rotation_pi_div_four_smul_vertexH, show k + 1 + 2 = k + 2 + 1 by abel]]
  have a0 := octagonH_interiorAngle_zero p
  have a1 := octagonH_interiorAngle_one p
  have a2 : (octagonH p).interiorAngle 2 = betaAngle p.a p.α := (hadd2 0).trans a0
  have a3 : (octagonH p).interiorAngle 3 = Real.pi / 2 - betaAngle p.a p.α := (hadd2 1).trans a1
  have a4 : (octagonH p).interiorAngle 4 = betaAngle p.a p.α := (hadd2 2).trans a2
  have a5 : (octagonH p).interiorAngle 5 = Real.pi / 2 - betaAngle p.a p.α := (hadd2 3).trans a3
  have a6 : (octagonH p).interiorAngle 6 = betaAngle p.a p.α := (hadd2 4).trans a4
  have a7 : (octagonH p).interiorAngle 7 = Real.pi / 2 - betaAngle p.a p.α := (hadd2 5).trans a5
  fin_cases j
  · simpa using a0
  · simpa using a1
  · simpa using a2
  · simpa using a3
  · simpa using a4
  · simpa using a5
  · simpa using a6
  · simpa using a7

theorem octagonH_interiorAngle_even (p : AdmissibleParam) (k : Fin 4) :
    (octagonH p).interiorAngle ⟨2 * k.val, by omega⟩ = betaAngle p.a p.α := by
  rw [octagonH_interiorAngle, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]

theorem octagonH_interiorAngle_odd (p : AdmissibleParam) (k : Fin 4) :
    (octagonH p).interiorAngle ⟨2 * k.val + 1, by omega⟩ = Real.pi / 2 - betaAngle p.a p.α := by
  rw [octagonH_interiorAngle, ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]

/-- The sum of the eight interior angles of `octagonH p` equals `2π` (`RieSurfKin.tex:148`). -/
theorem sum_octagonH_interiorAngle (p : AdmissibleParam) :
    ∑ j : Fin 8, (octagonH p).interiorAngle j = 2 * Real.pi := by
  rw [sum_fin_eight]
  simp only [octagonH_interiorAngle, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Fin.val_one,
    Nat.one_mod, Fin.val_two, Nat.mod_self]
  norm_num; ring

/-- The hyperbolic area of `octagonH p` equals `4π` via Gauss–Bonnet
(`RieSurfKin.tex:149`, `CompactConvexPolygon.volume_carrier`). -/
theorem volume_octagonH_carrier (p : AdmissibleParam) :
    MeasureTheory.volume (octagonH p).carrier = ENNReal.ofReal (4 * Real.pi) := by
  rw [CompactConvexPolygon.volume_carrier, sum_octagonH_interiorAngle]
  congr 1; norm_num; ring

theorem area_octagonH_carrier (p : AdmissibleParam) :
    (MeasureTheory.volume (octagonH p).carrier).toReal = 4 * Real.pi := by
  rw [volume_octagonH_carrier, ENNReal.toReal_ofReal (by positivity [Real.pi_pos])]

end AnglesAndArea

/-! ### 3. The Regular Octagon Point (`RieSurfKin.tex:169`) -/

section Regular

theorem aReg_sq : aReg ^ 2 = (Real.sqrt 2)⁻¹ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [aReg_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2.le,
    ← Real.rpow_neg h2.le]
  norm_num

theorem bParam_reg : bParam aReg alphaReg = aReg := by
  rw [bParam_def, alphaReg_def, tildeAlpha_pi_div_four, Real.cos_zero, mul_one]
  exact inv_eq_of_mul_eq_one_right (by
    rw [mul_assoc, ← sq, aReg_sq, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'])

theorem TPlus_reg : TPlus aReg alphaReg = 1 / Real.sqrt 2 := by
  rw [TPlus_def, alphaReg_def, tildeAlpha_pi_div_four, Real.tan_zero, add_zero, aReg_sq, one_div]

theorem TMinus_reg : TMinus aReg alphaReg = 1 / Real.sqrt 2 := by
  rw [TMinus_def, alphaReg_def, tildeAlpha_pi_div_four, Real.tan_zero, sub_zero, aReg_sq, one_div]

theorem RPlus_eq_RMinus_of_reg {p : AdmissibleParam} (ha : p.a = aReg) (hα : p.α = alphaReg) :
    RPlus p = RMinus p := by
  rw [RPlus_def, RMinus_def, ha, hα, TPlus_reg, TMinus_reg]

theorem phiPlus_add_phiMinus_of_reg {p : AdmissibleParam}
    (ha : p.a = aReg) (hα : p.α = alphaReg) :
    phiPlus p + phiMinus p = Real.pi / 2 := by
  rw [phiPlus_def, phiMinus_def, ha, hα, TPlus_reg, TMinus_reg]
  have hx : 0 < (1 / Real.sqrt 2) / (1 + aReg ^ 2) :=
    div_pos (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (by positivity)
  rw [show (1 + aReg ^ 2) / (1 / Real.sqrt 2) =
      ((1 / Real.sqrt 2) / (1 + aReg ^ 2))⁻¹ by rw [inv_div],
    Real.arctan_inv_of_pos hx]
  ring

theorem betaAngle_of_reg {p : AdmissibleParam} (ha : p.a = aReg) (hα : p.α = alphaReg) :
    betaAngle p.a p.α = Real.pi / 4 := by
  rw [ha, hα, betaAngle_def, bParam_reg]
  have ha1 : 1 - aReg ^ 2 ≠ 0 := by nlinarith [ha ▸ p.a_pos, ha ▸ p.a_lt_one]
  rw [div_self ha1, Real.arctan_one]

/-- At the regular point `(aReg, alphaReg)`, `SU11.rot (π / 4)` shifts vertices by `1`. -/
theorem rot_pi_div_four_smul_V_of_reg {p : AdmissibleParam} (ha : p.a = aReg)
    (hα : p.α = alphaReg) (j : Fin 8) :
    SU11.rot (Real.pi / 4) • V p j = V p (j + 1) := by
  ext
  rw [SU11.coe_rot_smul_unitDisc, coe_V, vertexComplex_def, coe_V, vertexComplex_def]
  have hb : (bParam p.a p.α : ℂ) = (p.a : ℂ) := by rw [ha, hα, bParam_reg]
  have hαC : (p.α : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by rw [hα, alphaReg_def]
  have hexp_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
  · have hj1 : (j + 1).val % 2 ≠ 0 := by simp [Fin.val_add]; omega
    have hdiv : (j + 1).val / 2 = j.val / 2 := by simp [Fin.val_add]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
      ite_eq_left_iff.mpr fun h ↦ absurd hj h, hdiv, hb, hαC, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hj0 : j.val % 2 ≠ 0 := by omega
    have hj1 : (j + 1).val % 2 = 0 := by simp [Fin.val_add]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj0, hb, hαC, mul_left_comm, ← Complex.exp_add]
    rcases (show (j + 1).val / 2 = j.val / 2 + 1 ∨
        (j.val / 2 = 3 ∧ (j + 1).val / 2 = 0) by simp only [Fin.val_add, Fin.val_one]; omega) with
      h | ⟨h3, h0⟩
    · rw [h]; congr 2; push_cast; ring
    · rw [h3, h0]
      conv_rhs =>
        rw [← mul_one ((p.a : ℂ) * _), ← hexp_two_pi, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring

theorem dist_V_side_of_reg {p : AdmissibleParam} (ha : p.a = aReg) (hα : p.α = alphaReg)
    (j : Fin 8) :
    dist (V p j).toPoincare (V p (j + 1)).toPoincare =
      dist (V p 0).toPoincare (V p 1).toPoincare := by
  have step (k : Fin 8) :
      dist (V p (k + 1)).toPoincare (V p (k + 2)).toPoincare =
        dist (V p k).toPoincare (V p (k + 1)).toPoincare := by
    have hk1 : SU11.rot (Real.pi / 4) • (V p k).toPoincare = (V p (k + 1)).toPoincare := by
      apply TauCeti.PoincareDisc.toUnitDisc.injective
      rw [SU11.toUnitDisc_smul, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
        TauCeti.PoincareDisc.toUnitDisc_toPoincare, rot_pi_div_four_smul_V_of_reg ha hα]
    have hk2 : SU11.rot (Real.pi / 4) • (V p (k + 1)).toPoincare = (V p (k + 2)).toPoincare := by
      apply TauCeti.PoincareDisc.toUnitDisc.injective
      rw [SU11.toUnitDisc_smul, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
        TauCeti.PoincareDisc.toUnitDisc_toPoincare, rot_pi_div_four_smul_V_of_reg ha hα,
        show k + 1 + 1 = k + 2 by abel]
    have h := (SU11.isometry_poincareDisc (SU11.rot (Real.pi / 4))).dist_eq
      (V p k).toPoincare (V p (k + 1)).toPoincare
    rwa [hk1, hk2] at h
  have s0 : dist (V p 0).toPoincare (V p 1).toPoincare =
      dist (V p 0).toPoincare (V p 1).toPoincare := rfl
  have s1 := (step 0).trans s0; have s2 := (step 1).trans s1; have s3 := (step 2).trans s2
  have s4 := (step 3).trans s3; have s5 := (step 4).trans s4; have s6 := (step 5).trans s5
  have s7 := (step 6).trans s6
  fin_cases j <;> [exact s0; exact s1; exact s2; exact s3; exact s4; exact s5; exact s6; exact s7]

theorem octagonH_interiorAngle_of_reg {p : AdmissibleParam} (ha : p.a = aReg)
    (hα : p.α = alphaReg) (j : Fin 8) :
    (octagonH p).interiorAngle j = Real.pi / 4 := by
  rw [octagonH_interiorAngle, betaAngle_of_reg ha hα]; split_ifs <;> ring

theorem octagonH_dist_side_of_reg {p : AdmissibleParam} (ha : p.a = aReg) (hα : p.α = alphaReg)
    (j : Fin 8) :
    dist ((octagonH p).vertex j) ((octagonH p).vertex (j + 1)) =
      dist ((octagonH p).vertex 0) ((octagonH p).vertex 1) := by
  simp only [octagonH_vertex, dist_vertexH_eq_two_mul_dist_poincare, dist_V_side_of_reg ha hα]

theorem octagonH_vertex_of_reg {p : AdmissibleParam} (ha : p.a = aReg) (hα : p.α = alphaReg)
    (j : Fin 8) :
    (octagonH p).vertex j =
      ((↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 8)) : PSL(2, ℝ)) ^ j.val) •
        geodesicLine 1 (2 * Real.artanh aReg) := by
  have hv0 : vertexH p 0 = geodesicLine 1 (2 * Real.artanh aReg) := by
    apply UpperHalfPlane.coe_injective
    rw [vertexH_zero_eq, ha, geodesicLine_one_apply, UpperHalfPlane.coe_mk]
    have ha0 : 0 < aReg := ha ▸ p.a_pos
    have ha1 : aReg < 1 := ha ▸ p.a_lt_one
    have hq_pos : 0 < (1 + aReg) / (1 - aReg) := div_pos (by linarith) (by linarith)
    have hexp : Real.exp (2 * Real.artanh aReg) = (1 + aReg) / (1 - aReg) := by
      rw [Real.artanh, show 2 * Real.log (Real.sqrt ((1 + aReg) / (1 - aReg))) =
          Real.log (Real.sqrt ((1 + aReg) / (1 - aReg))) +
            Real.log (Real.sqrt ((1 + aReg) / (1 - aReg))) by ring,
        Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hq_pos), ← sq, Real.sq_sqrt hq_pos.le]
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hstep : ∀ m : ℕ, ∀ k : Fin 8,
      ((↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 8)) : PSL(2, ℝ)) ^ m) • vertexH p k =
        vertexH p (k + ⟨m % 8, Nat.mod_lt m (by decide)⟩) := by
    intro m; induction m with
    | zero =>
      intro k
      rw [pow_zero, one_smul, show (⟨0 % 8, Nat.mod_lt 0 (by decide)⟩ : Fin 8) = 0 from rfl,
        add_zero]
    | succ m ih =>
      intro k
      rw [pow_succ', mul_smul, ih, vertexH_def, vertexH_def,
        show (Real.pi / 8 : ℝ) = (Real.pi / 4) / 2 by ring,
        rotation_smul_discCoordinateHomeomorph_symm, rot_pi_div_four_smul_V_of_reg ha hα]
      congr 2; apply Fin.ext; simp only [Fin.val_add]
      have h1 : (1 : Fin 8).val = 1 := rfl
      rw [h1]; omega
  have hj : (⟨j.val % 8, Nat.mod_lt j.val (by decide)⟩ : Fin 8) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [octagonH_vertex, ← hv0, hstep j.val 0, zero_add, hj]

end Regular

end Papers.arxiv_1608_05340

end
