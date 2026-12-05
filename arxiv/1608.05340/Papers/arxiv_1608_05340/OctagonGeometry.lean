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

public import Papers.arxiv_1608_05340.Defs
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

/-!
# Hyperbolic Octagon Vertices and Geodesic Circles in `𝔻`

Vertices `V p j`, rotational and `ℤ₂`-dual symmetries, geodesic side radii `R_±`, center angles
`φ_±`, circle centers `circleCenter p j`, unit-circle orthogonality, and Poincaré side-length
symmetries for the two-parametric hyperbolic octagon `ℱ(a, α)` (`RieSurfKin.tex:104-186`).

## Main declarations

* `vertexComplex`, `V`: the eight octagon vertices in `Complex.UnitDisc` (`RieSurfKin.tex:146-147`).
* `rot_pi_div_two_smul_V`, `rot_pi_div_two_smul_V_poincare`, `rot_neg_alpha_smul_V`: rotational
  symmetries and `ℤ₂`-duality action on vertices.
* `RPlus`, `RMinus`, `sideRadius`, `phiPlus`, `phiMinus`, `circleCenter`: geodesic circle radii,
  center angles, and centers (`RieSurfKin.tex:106-109, 171-181`), with
  `0 < φ_+ < α < φ_- < π / 2`, `‖c_j‖² = 1 + R_j²`, and vertex sphere incidence.
* `dist_V_add_two`, `dist_V_opposite_side`: `π / 2`-rotational and opposite-side length equality
  in `TauCeti.PoincareDisc`.

## Source correspondence

* `RieSurfKin.tex:104-109`: Poincaré disc geodesics as orthogonal Euclidean circles.
* `RieSurfKin.tex:146-158`: octagon vertices in `𝔻` and parameters `a, b, α`.
* `RieSurfKin.tex:171-181` (eq. (5)): radii `R_±`, angles `φ_±`, and ordering
  `0 < φ_+ < α < φ_- < π / 2`.
* `RieSurfKin.tex:186`: equality of opposite side lengths.

## Formalization notes

None in `RieSurfKin.tex:104-186`.
-/

public section

noncomputable section

open Complex Real Set
open TauCeti (PoincareDisc)
open scoped ComplexConjugate

namespace Papers.arxiv_1608_05340

/-! ### 1. Trigonometric & Parameter Helpers -/

section Helpers

private lemma exp_I_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem exp_I_mul_nat_pi_div_two (k : ℕ) :
    Complex.exp (Complex.I * ((k : ℝ) * Real.pi / 2)) = Complex.I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : Complex.I * (((k + 1 : ℕ) : ℝ) * Real.pi / 2) =
        Complex.I * ((k : ℝ) * Real.pi / 2) + (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ih, Complex.exp_pi_div_two_mul_I, pow_succ]

private lemma I_mul_I_pow_div_two (j : Fin 8) :
    Complex.I * Complex.I ^ (j.val / 2) = Complex.I ^ ((j + 2).val / 2) := by
  fin_cases j <;> simp [pow_succ]

private theorem tan_αt_mem_Ioo (p : AdmissibleParam) :
    Real.tan p.αt ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hlt1 : -(Real.pi / 2) < -(Real.pi / 4) := by linarith [Real.pi_pos]
  have hlt2 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hm := Real.strictMonoOn_tan
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = Real.tan (-(Real.pi / 4)) := by rw [Real.tan_neg, Real.tan_pi_div_four]
      _ < Real.tan p.αt := hm ⟨hlt1, by linarith [Real.pi_pos]⟩
          ⟨hlt1.trans p.αt_gt, p.αt_lt.trans hlt2⟩ p.αt_gt
  · calc Real.tan p.αt < Real.tan (Real.pi / 4) := hm ⟨hlt1.trans p.αt_gt, p.αt_lt.trans hlt2⟩
          ⟨by linarith [Real.pi_pos], hlt2⟩ p.αt_lt
      _ = 1 := Real.tan_pi_div_four

theorem one_sub_tan_αt_pos (p : AdmissibleParam) : 0 < 1 - Real.tan p.αt :=
  sub_pos.mpr (tan_αt_mem_Ioo p).2

theorem one_add_tan_αt_pos (p : AdmissibleParam) : 0 < 1 + Real.tan p.αt := by
  linarith [(tan_αt_mem_Ioo p).1]

private theorem tan_alpha_eq (p : AdmissibleParam) :
    Real.tan p.α = (1 + Real.tan p.αt) / (1 - Real.tan p.αt) := by
  have hα : p.α = p.αt + Real.pi / 4 := by rw [AdmissibleParam.αt_def, tildeAlpha_def]; ring
  have ne_odd {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) (k : ℤ) :
      x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    rcases le_or_gt (0 : ℤ) k with hk | hk
    · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have : Real.pi / 2 ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := by nlinarith [Real.pi_pos]
      linarith
    · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have : (2 * (k : ℝ) + 1) * Real.pi / 2 ≤ -(Real.pi / 2) := by nlinarith [Real.pi_pos]
      linarith
  rw [hα, Real.tan_add' ⟨ne_odd (by linarith [p.αt_gt, Real.pi_pos])
      (by linarith [p.αt_lt, Real.pi_pos]),
    ne_odd (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩,
    Real.tan_pi_div_four, mul_one, add_comm (Real.tan p.αt)]

private theorem one_add_tan_αt_sq (p : AdmissibleParam) :
    1 + Real.tan p.αt ^ 2 = (Real.cos p.αt ^ 2)⁻¹ := by
  rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 p.cos_αt_pos.ne'),
    Real.cos_sq_add_sin_sq, inv_eq_one_div]

theorem bParam_sq_eq (p : AdmissibleParam) :
    bParam p.a p.α ^ 2 = (1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) := by
  rw [bParam_def, ← AdmissibleParam.αt_def, inv_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num), one_add_tan_αt_sq]
  have ha : p.a ≠ 0 := p.a_pos.ne'
  have hc : Real.cos p.αt ≠ 0 := p.cos_αt_pos.ne'
  field_simp

private lemma pos_sq_add_mul_sq {x y c : ℝ} (hc : 0 < c) (hxy : x = 0 → y ≠ 0) :
    0 < x ^ 2 + c * y ^ 2 := by
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg x) (mul_nonneg hc.le (sq_nonneg y))) fun h ↦ ?_
  have hx : x = 0 := by nlinarith [sq_nonneg x, mul_nonneg hc.le (sq_nonneg y)]
  have hcy : c * y ^ 2 = 0 := by nlinarith [sq_nonneg x, mul_nonneg hc.le (sq_nonneg y)]
  exact hxy hx (sq_eq_zero_iff.mp ((mul_eq_zero.mp hcy).resolve_left hc.ne'))

end Helpers

/-! ### 2. Eight Vertices `V` and Rotational Symmetry in `𝔻` -/

section Vertices

/-- Complex coordinates of the eight octagon vertices in `ℂ` (`RieSurfKin.tex:146-147`):
`a exp(i k π / 2)` for even `2k` and `b exp(i (α + k π / 2))` for odd `2k + 1`. -/
def vertexComplex (p : AdmissibleParam) (j : Fin 8) : ℂ :=
  if j.val % 2 = 0 then
    (p.a : ℂ) * Complex.exp (Complex.I * (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2))
  else
    (bParam p.a p.α : ℂ) *
      Complex.exp (Complex.I * (p.α + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2))

theorem vertexComplex_def (p : AdmissibleParam) (j : Fin 8) :
    vertexComplex p j =
      if j.val % 2 = 0 then
        (p.a : ℂ) * Complex.exp (Complex.I * (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2))
      else
        (bParam p.a p.α : ℂ) *
          Complex.exp (Complex.I * (p.α + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2)) := by rfl

@[simp]
theorem vertexComplex_even (p : AdmissibleParam) (k : Fin 4) :
    vertexComplex p ⟨2 * k.val, by omega⟩ =
      (p.a : ℂ) * Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 2)) := by
  rw [vertexComplex_def, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h,
    show (⟨2 * k.val, by omega⟩ : Fin 8).val / 2 = k.val by dsimp; omega]

@[simp]
theorem vertexComplex_odd (p : AdmissibleParam) (k : Fin 4) :
    vertexComplex p ⟨2 * k.val + 1, by omega⟩ =
      (bParam p.a p.α : ℂ) * Complex.exp (Complex.I * (p.α + (k.val : ℝ) * Real.pi / 2)) := by
  rw [vertexComplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
    show (⟨2 * k.val + 1, by omega⟩ : Fin 8).val / 2 = k.val by dsimp; omega]

theorem norm_vertexComplex (p : AdmissibleParam) (j : Fin 8) :
    ‖vertexComplex p j‖ = if j.val % 2 = 0 then p.a else bParam p.a p.α := by
  rw [vertexComplex_def]
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.a_pos.le,
      show Complex.I * (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2 : ℂ) =
        (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2 : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bParam_pos p).le,
      show Complex.I * ((p.α : ℂ) + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) =
        ((p.α + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_vertexComplex_lt_one (p : AdmissibleParam) (j : Fin 8) :
    ‖vertexComplex p j‖ < 1 := by
  rw [norm_vertexComplex]; split_ifs <;> [exact p.a_lt_one; exact bParam_lt_one p]

/-- The eight vertices of the hyperbolic octagon in `Complex.UnitDisc`
(`RieSurfKin.tex:146-147`). -/
def V (p : AdmissibleParam) (j : Fin 8) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (vertexComplex p j) (norm_vertexComplex_lt_one p j)

theorem V_def (p : AdmissibleParam) (j : Fin 8) :
    V p j = Complex.UnitDisc.mk (vertexComplex p j) (norm_vertexComplex_lt_one p j) := by rfl

@[simp]
theorem coe_V (p : AdmissibleParam) (j : Fin 8) : (V p j : ℂ) = vertexComplex p j := by rfl

theorem norm_coe_V (p : AdmissibleParam) (j : Fin 8) :
    ‖(V p j : ℂ)‖ = if j.val % 2 = 0 then p.a else bParam p.a p.α := by
  rw [coe_V, norm_vertexComplex]

theorem norm_coe_V_lt_one (p : AdmissibleParam) (j : Fin 8) : ‖(V p j : ℂ)‖ < 1 :=
  (V p j).norm_lt_one

theorem coe_V_one_eq (p : AdmissibleParam) :
    (V p 1 : ℂ) =
      (((1 - Real.tan p.αt : ℝ) : ℂ) + Complex.I * ((1 + Real.tan p.αt : ℝ) : ℂ)) /
        ((2 * p.a : ℝ) : ℂ) := by
  have hV1 : (V p 1 : ℂ) = (bParam p.a p.α : ℂ) * Complex.exp (Complex.I * p.α) := by
    rw [coe_V, vertexComplex_def]; simp
  have hα : p.α = p.αt + Real.pi / 4 := by rw [AdmissibleParam.αt_def, tildeAlpha_def]; ring
  rw [hV1, bParam_def, ← AdmissibleParam.αt_def, hα, Complex.ofReal_add, mul_add, Complex.exp_add,
    exp_I_ofReal p.αt, exp_I_ofReal (Real.pi / 4), Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.tan_eq_sin_div_cos]
  simp only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  have ha : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.a_pos.ne'
  have hc : (Real.cos p.αt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.cos_αt_pos.ne'
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [ha, hc, hs2]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem coe_V_eq_I_pow (p : AdmissibleParam) (j : Fin 8) :
    (V p j : ℂ) =
      (if j.val % 2 = 0 then (p.a : ℂ) else (V p 1 : ℂ)) * Complex.I ^ (j.val / 2) := by
  rw [coe_V, vertexComplex_def]
  split_ifs
  · rw [exp_I_mul_nat_pi_div_two]
  · have hV1 : (V p 1 : ℂ) = (bParam p.a p.α : ℂ) * Complex.exp (Complex.I * p.α) := by
      rw [coe_V, vertexComplex_def]; simp
    rw [show Complex.I * ((p.α : ℂ) + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) =
        Complex.I * p.α + Complex.I * (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) by ring,
      Complex.exp_add, exp_I_mul_nat_pi_div_two, hV1, mul_assoc]

theorem I_mul_coe_V (p : AdmissibleParam) (j : Fin 8) :
    Complex.I * (V p j : ℂ) = (V p (j + 2) : ℂ) := by
  have hmod : (j + 2).val % 2 = j.val % 2 := by simp [Fin.val_add]
  rw [coe_V_eq_I_pow p j, coe_V_eq_I_pow p (j + 2), hmod, mul_left_comm, I_mul_I_pow_div_two]

/-- Rotational invariance of the octagon vertices under `SU11.rot (π / 2)`
(`RieSurfKin.tex:75, 146`). -/
theorem rot_pi_div_two_smul_V (p : AdmissibleParam) (j : Fin 8) :
    SU11.rot (Real.pi / 2) • V p j = V p (j + 2) := by
  ext
  rw [SU11.coe_rot_smul_unitDisc, exp_I_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]
  exact I_mul_coe_V p j

/-- Rotational invariance of the octagon vertices in `TauCeti.PoincareDisc`. -/
theorem rot_pi_div_two_smul_V_poincare (p : AdmissibleParam) (j : Fin 8) :
    SU11.rot (Real.pi / 2) • (V p j).toPoincare = (V p (j + 2)).toPoincare := by
  apply TauCeti.PoincareDisc.toUnitDisc.injective
  rw [SU11.toUnitDisc_smul, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
    TauCeti.PoincareDisc.toUnitDisc_toPoincare, rot_pi_div_two_smul_V]

/-- Rotating vertices by `-α` swaps `(a, α)` with its `ℤ₂` dual `p.dual = (b, π/2 - α)`. -/
theorem rot_neg_alpha_smul_V (p : AdmissibleParam) (j : Fin 8) :
    SU11.rot (-p.α) • V p (j + 1) = V p.dual j := by
  ext
  rw [SU11.coe_rot_smul_unitDisc, coe_V, vertexComplex_def, coe_V, vertexComplex_def]
  have hb_dual : (bParam p.dual.a p.dual.α : ℂ) = p.a := by
    exact_mod_cast AdmissibleParam.bParam_dual p
  have ha_dual : (p.dual.a : ℂ) = bParam p.a p.α := by rw [AdmissibleParam.dual_a]
  have hexp_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
  · have hj1 : (j + 1).val % 2 ≠ 0 := by simp [Fin.val_add]; omega
    have hdiv : (j + 1).val / 2 = j.val / 2 := by simp [Fin.val_add]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
      ite_eq_left_iff.mpr fun h ↦ absurd hj h, hdiv, ha_dual, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hj0 : j.val % 2 ≠ 0 := by omega
    have hj1 : (j + 1).val % 2 = 0 := by simp [Fin.val_add]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj0, hb_dual]
    have hdual : (p.dual.α : ℂ) = Real.pi / 2 - p.α := by
      rw [AdmissibleParam.dual_α]; push_cast; rfl
    rw [mul_left_comm, ← Complex.exp_add, hdual]
    rcases (show (j + 1).val / 2 = j.val / 2 + 1 ∨
        (j.val / 2 = 3 ∧ (j + 1).val / 2 = 0) by simp only [Fin.val_add, Fin.val_one]; omega) with
      h | ⟨h3, h0⟩
    · rw [h]; congr 2; push_cast; ring
    · rw [h3, h0]
      conv_lhs =>
        rw [← mul_one ((p.a : ℂ) * _), ← hexp_two_pi, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring

end Vertices

/-! ### 3. Orthogonal Geodesic Circles (`R_±`, `φ_±`, `circleCenter`) and Side Lengths -/

section Circles

/-- Euclidean radius `R_+ = (1 / (2a)) √(T_+² + (1 - a²)²)` (`RieSurfKin.tex:177`). -/
def RPlus (p : AdmissibleParam) : ℝ :=
  (1 / (2 * p.a)) * Real.sqrt (TPlus p.a p.α ^ 2 + (1 - p.a ^ 2) ^ 2)

/-- Euclidean radius `R_- = (1 / (2a)) √(T_-² + (1 - a²)²)` (`RieSurfKin.tex:177`). -/
def RMinus (p : AdmissibleParam) : ℝ :=
  (1 / (2 * p.a)) * Real.sqrt (TMinus p.a p.α ^ 2 + (1 - p.a ^ 2) ^ 2)

/-- Side-indexed Euclidean radius (`R_+` for even sides, `R_-` for odd sides). -/
def sideRadius (p : AdmissibleParam) (j : Fin 8) : ℝ :=
  if j.val % 2 = 0 then RPlus p else RMinus p

theorem RPlus_def (p : AdmissibleParam) :
    RPlus p = (1 / (2 * p.a)) * Real.sqrt (TPlus p.a p.α ^ 2 + (1 - p.a ^ 2) ^ 2) := by rfl

theorem RMinus_def (p : AdmissibleParam) :
    RMinus p = (1 / (2 * p.a)) * Real.sqrt (TMinus p.a p.α ^ 2 + (1 - p.a ^ 2) ^ 2) := by rfl

theorem sideRadius_def (p : AdmissibleParam) (j : Fin 8) :
    sideRadius p j = if j.val % 2 = 0 then RPlus p else RMinus p := by rfl

@[simp]
theorem sideRadius_even (p : AdmissibleParam) (k : Fin 4) :
    sideRadius p ⟨2 * k.val, by omega⟩ = RPlus p := by
  rw [sideRadius_def, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]

@[simp]
theorem sideRadius_odd (p : AdmissibleParam) (k : Fin 4) :
    sideRadius p ⟨2 * k.val + 1, by omega⟩ = RMinus p := by
  rw [sideRadius_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]

theorem RPlus_pos (p : AdmissibleParam) : 0 < RPlus p := by
  rw [RPlus_def]
  have ha : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  exact mul_pos (div_pos one_pos (mul_pos two_pos p.a_pos)) (Real.sqrt_pos.mpr (by positivity))

theorem RMinus_pos (p : AdmissibleParam) : 0 < RMinus p := by
  rw [RMinus_def]
  have ha : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  exact mul_pos (div_pos one_pos (mul_pos two_pos p.a_pos)) (Real.sqrt_pos.mpr (by positivity))

theorem sideRadius_pos (p : AdmissibleParam) (j : Fin 8) : 0 < sideRadius p j := by
  rw [sideRadius_def]; split_ifs <;> [exact RPlus_pos p; exact RMinus_pos p]

/-- Circle center angle `φ_+ = arctan (T_+ / (1 + a²))` (`RieSurfKin.tex:178`). -/
def phiPlus (p : AdmissibleParam) : ℝ := Real.arctan (TPlus p.a p.α / (1 + p.a ^ 2))

/-- Circle center angle `φ_- = arctan ((1 + a²) / T_-)` (`RieSurfKin.tex:178`). -/
def phiMinus (p : AdmissibleParam) : ℝ := Real.arctan ((1 + p.a ^ 2) / TMinus p.a p.α)

theorem phiPlus_def (p : AdmissibleParam) :
    phiPlus p = Real.arctan (TPlus p.a p.α / (1 + p.a ^ 2)) := by rfl

theorem phiMinus_def (p : AdmissibleParam) :
    phiMinus p = Real.arctan ((1 + p.a ^ 2) / TMinus p.a p.α) := by rfl

theorem phiPlus_pos (p : AdmissibleParam) : 0 < phiPlus p := by
  rw [phiPlus_def, Real.arctan_pos]; exact div_pos (TPlus_pos p) (by positivity)

theorem phiMinus_lt_pi_div_two (p : AdmissibleParam) : phiMinus p < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

theorem phiPlus_lt_alpha (p : AdmissibleParam) : phiPlus p < p.α := by
  rw [phiPlus_def]
  conv_rhs =>
    rw [← Real.arctan_tan (by linarith [p.α_pos, Real.pi_pos]) p.α_lt_pi_div_two]
  apply Real.arctan_strictMono
  rw [tan_alpha_eq, TPlus_def, ← AdmissibleParam.αt_def,
    div_lt_div_iff₀ (by positivity) (one_sub_tan_αt_pos p)]
  have ha4 : 0 < 1 - p.a ^ 4 := sub_pos.mpr (pow_lt_one₀ p.a_pos.le p.a_lt_one (by norm_num))
  have hpoly : 0 < (1 + p.a ^ 2 * Real.tan p.αt) ^ 2 + (1 - p.a ^ 4) * Real.tan p.αt ^ 2 :=
    pos_sq_add_mul_sq ha4 fun h ht ↦ by rw [ht, mul_zero, add_zero] at h; norm_num at h
  nlinarith

theorem alpha_lt_phiMinus (p : AdmissibleParam) : p.α < phiMinus p := by
  rw [phiMinus_def]
  conv_lhs =>
    rw [← Real.arctan_tan (by linarith [p.α_pos, Real.pi_pos]) p.α_lt_pi_div_two]
  apply Real.arctan_strictMono
  have hTm : 0 < p.a ^ 2 - Real.tan p.αt := by
    simpa [TMinus_def, AdmissibleParam.αt_def] using TMinus_pos p
  rw [tan_alpha_eq, TMinus_def, ← AdmissibleParam.αt_def,
    div_lt_div_iff₀ (one_sub_tan_αt_pos p) hTm]
  have ha4 : 0 < 1 - p.a ^ 4 := sub_pos.mpr (pow_lt_one₀ p.a_pos.le p.a_lt_one (by norm_num))
  have hpoly : 0 < (1 - p.a ^ 2 * Real.tan p.αt) ^ 2 + (1 - p.a ^ 4) * Real.tan p.αt ^ 2 :=
    pos_sq_add_mul_sq ha4 fun h ht ↦ by rw [ht, mul_zero, sub_zero] at h; norm_num at h
  nlinarith

/-- Strict angular ordering `0 < φ_+ < α < φ_- < π / 2` (`RieSurfKin.tex:181`). -/
theorem phiPlus_lt_alpha_lt_phiMinus (p : AdmissibleParam) :
    0 < phiPlus p ∧ phiPlus p < p.α ∧ p.α < phiMinus p ∧ phiMinus p < Real.pi / 2 :=
  ⟨phiPlus_pos p, phiPlus_lt_alpha p, alpha_lt_phiMinus p, phiMinus_lt_pi_div_two p⟩

/-- Euclidean centers `√(1 + R_±²) exp(i (φ_± + k π / 2))` of the side circles
(`RieSurfKin.tex:107, 173`). -/
def circleCenter (p : AdmissibleParam) (j : Fin 8) : ℂ :=
  (Real.sqrt (1 + sideRadius p j ^ 2) : ℂ) *
    Complex.exp (Complex.I * ((if j.val % 2 = 0 then phiPlus p else phiMinus p) +
      ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2))

theorem circleCenter_def (p : AdmissibleParam) (j : Fin 8) :
    circleCenter p j = (Real.sqrt (1 + sideRadius p j ^ 2) : ℂ) *
      Complex.exp (Complex.I * ((if j.val % 2 = 0 then phiPlus p else phiMinus p) +
        ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2)) := by rfl

@[simp]
theorem circleCenter_even (p : AdmissibleParam) (k : Fin 4) :
    circleCenter p ⟨2 * k.val, by omega⟩ =
      (Real.sqrt (1 + RPlus p ^ 2) : ℂ) *
        Complex.exp (Complex.I * (phiPlus p + (k.val : ℝ) * Real.pi / 2)) := by
  rw [circleCenter_def, sideRadius_even, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h,
    show (⟨2 * k.val, by omega⟩ : Fin 8).val / 2 = k.val by dsimp; omega]

@[simp]
theorem circleCenter_odd (p : AdmissibleParam) (k : Fin 4) :
    circleCenter p ⟨2 * k.val + 1, by omega⟩ =
      (Real.sqrt (1 + RMinus p ^ 2) : ℂ) *
        Complex.exp (Complex.I * (phiMinus p + (k.val : ℝ) * Real.pi / 2)) := by
  rw [circleCenter_def, sideRadius_odd, ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
    show (⟨2 * k.val + 1, by omega⟩ : Fin 8).val / 2 = k.val by dsimp; omega]

theorem circleCenter_zero (p : AdmissibleParam) :
    circleCenter p 0 =
      (((1 + p.a ^ 2 : ℝ) : ℂ) + Complex.I * TPlus p.a p.α) / ((2 * p.a : ℝ) : ℂ) := by
  have hc0 : circleCenter p 0 =
      (Real.sqrt (1 + RPlus p ^ 2) : ℂ) * Complex.exp (Complex.I * phiPlus p) := by
    simpa using circleCenter_even p 0
  rw [hc0, exp_I_ofReal, phiPlus_def, Real.cos_arctan, Real.sin_arctan]
  set x : ℝ := TPlus p.a p.α / (1 + p.a ^ 2)
  have ha0 : 0 < p.a := p.a_pos
  have h1a : (1 + p.a ^ 2 : ℝ) ≠ 0 := by positivity
  have hsq : 1 + x ^ 2 = (TPlus p.a p.α ^ 2 + (1 + p.a ^ 2) ^ 2) / (1 + p.a ^ 2) ^ 2 := by
    dsimp only [x]; field_simp [h1a]; ring
  have hR2 : 4 * p.a ^ 2 * (1 + RPlus p ^ 2) = TPlus p.a p.α ^ 2 + (1 + p.a ^ 2) ^ 2 := by
    rw [RPlus_def, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ha0.ne']; ring
  have hsqrt : Real.sqrt (1 + x ^ 2) =
      2 * p.a * Real.sqrt (1 + RPlus p ^ 2) / (1 + p.a ^ 2) := by
    rw [hsq, ← hR2, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), show (4 * p.a ^ 2 : ℝ) = (2 * p.a) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hsRC : (Real.sqrt (1 + RPlus p ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have haC : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have h1aC : (1 + (p.a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1a
  dsimp only [x]; push_cast; field_simp [haC, h1aC, hsRC]

theorem circleCenter_one (p : AdmissibleParam) :
    circleCenter p 1 =
      ((TMinus p.a p.α : ℂ) + Complex.I * (1 + p.a ^ 2 : ℝ)) / ((2 * p.a : ℝ) : ℂ) := by
  have hc1 : circleCenter p 1 =
      (Real.sqrt (1 + RMinus p ^ 2) : ℂ) * Complex.exp (Complex.I * phiMinus p) := by
    simpa using circleCenter_odd p 0
  rw [hc1, exp_I_ofReal, phiMinus_def, Real.cos_arctan, Real.sin_arctan]
  set x : ℝ := (1 + p.a ^ 2) / TMinus p.a p.α
  have ha0 : 0 < p.a := p.a_pos
  have hTm : TMinus p.a p.α ≠ 0 := (TMinus_pos p).ne'
  have hsq : 1 + x ^ 2 = (TMinus p.a p.α ^ 2 + (1 + p.a ^ 2) ^ 2) / TMinus p.a p.α ^ 2 := by
    dsimp only [x]; field_simp [hTm]
  have hR2 : 4 * p.a ^ 2 * (1 + RMinus p ^ 2) = TMinus p.a p.α ^ 2 + (1 + p.a ^ 2) ^ 2 := by
    rw [RMinus_def, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ha0.ne']; ring
  have hsqrt : Real.sqrt (1 + x ^ 2) =
      2 * p.a * Real.sqrt (1 + RMinus p ^ 2) / TMinus p.a p.α := by
    rw [hsq, ← hR2, Real.sqrt_div (by positivity), Real.sqrt_sq (TMinus_pos p).le,
      Real.sqrt_mul (by positivity), show (4 * p.a ^ 2 : ℝ) = (2 * p.a) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hsRC : (Real.sqrt (1 + RMinus p ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have haC : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hTmC : (TMinus p.a p.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTm
  dsimp only [x]; push_cast; field_simp [haC, hTmC, hsRC]

private theorem circleCenter_eq_I_pow (p : AdmissibleParam) (j : Fin 8) :
    circleCenter p j =
      (if j.val % 2 = 0 then circleCenter p 0 else circleCenter p 1) *
        Complex.I ^ (j.val / 2) := by
  have hc0 : circleCenter p 0 =
      (Real.sqrt (1 + RPlus p ^ 2) : ℂ) * Complex.exp (Complex.I * phiPlus p) := by
    simpa using circleCenter_even p 0
  have hc1 : circleCenter p 1 =
      (Real.sqrt (1 + RMinus p ^ 2) : ℂ) * Complex.exp (Complex.I * phiMinus p) := by
    simpa using circleCenter_odd p 0
  rw [circleCenter_def, sideRadius_def]
  split_ifs
  · rw [show Complex.I * ((phiPlus p : ℂ) + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) =
        Complex.I * phiPlus p + Complex.I * (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) by ring,
      Complex.exp_add, exp_I_mul_nat_pi_div_two, hc0, mul_assoc]
  · rw [show Complex.I * ((phiMinus p : ℂ) + ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) =
        Complex.I * phiMinus p + Complex.I * (((j.val / 2 : ℕ) : ℝ) * Real.pi / 2) by ring,
      Complex.exp_add, exp_I_mul_nat_pi_div_two, hc1, mul_assoc]

theorem circleCenter_add_two (p : AdmissibleParam) (j : Fin 8) :
    circleCenter p (j + 2) = Complex.I * circleCenter p j := by
  have hmod : (j + 2).val % 2 = j.val % 2 := by simp [Fin.val_add]
  rw [circleCenter_eq_I_pow p j, circleCenter_eq_I_pow p (j + 2), hmod, mul_left_comm,
    I_mul_I_pow_div_two]

/-- Orthogonality of the side circles to the unit circle: `‖c‖² = 1 + R²`
(`RieSurfKin.tex:107, 109`). -/
theorem norm_circleCenter_sq (p : AdmissibleParam) (j : Fin 8) :
    ‖circleCenter p j‖ ^ 2 = 1 + sideRadius p j ^ 2 := by
  rw [circleCenter_def, norm_mul, Complex.norm_real,
    show Complex.I * (((if j.val % 2 = 0 then phiPlus p else phiMinus p) : ℝ) +
      ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2 : ℂ) =
      (((if j.val % 2 = 0 then phiPlus p else phiMinus p) +
        ((j.val / 2 : ℕ) : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem sideRadius_add_two (p : AdmissibleParam) (j : Fin 8) :
    sideRadius p (j + 2) = sideRadius p j := by
  rw [sideRadius_def, sideRadius_def, show (j + 2).val % 2 = j.val % 2 by simp [Fin.val_add]]

/-- Both endpoints `V p j` and `V p (j + 1)` lie at squared Euclidean distance `sideRadius p j ^ 2`
from `circleCenter p j`. -/
theorem normSq_V_mem_sphere (p : AdmissibleParam) (j : Fin 8) :
    Complex.normSq ((V p j : ℂ) - circleCenter p j) = sideRadius p j ^ 2 ∧
      Complex.normSq ((V p (j + 1) : ℂ) - circleCenter p j) = sideRadius p j ^ 2 := by
  have ha : p.a ≠ 0 := p.a_pos.ne'
  have haC : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have check_div (re0 im0 rad : ℝ) (hsq : rad ^ 2 = (re0 ^ 2 + im0 ^ 2) / (4 * p.a ^ 2)) :
      Complex.normSq (((re0 : ℂ) + Complex.I * (im0 : ℂ)) / ((2 * p.a : ℝ) : ℂ)) = rad ^ 2 := by
    rw [Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply, hsq]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring
  have hRPs : RPlus p ^ 2 = (TPlus p.a p.α ^ 2 + (1 - p.a ^ 2) ^ 2) / (4 * p.a ^ 2) := by
    rw [RPlus_def, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ha]; ring
  have hRMs : RMinus p ^ 2 = (TMinus p.a p.α ^ 2 + (1 - p.a ^ 2) ^ 2) / (4 * p.a ^ 2) := by
    rw [RMinus_def, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ha]; ring
  have h0 : Complex.normSq ((V p 0 : ℂ) - circleCenter p 0) = sideRadius p 0 ^ 2 ∧
      Complex.normSq ((V p 1 : ℂ) - circleCenter p 0) = sideRadius p 0 ^ 2 := by
    have hsr0 : sideRadius p 0 = RPlus p := sideRadius_even p 0
    rw [hsr0]
    refine ⟨?_, ?_⟩
    · have hV0 : (V p 0 : ℂ) = (p.a : ℂ) := by rw [coe_V, vertexComplex_def]; simp
      rw [hV0, circleCenter_zero, show (p.a : ℂ) -
          (((1 + p.a ^ 2 : ℝ) : ℂ) + Complex.I * TPlus p.a p.α) / ((2 * p.a : ℝ) : ℂ) =
          (((-(1 - p.a ^ 2) : ℝ) : ℂ) + Complex.I * ((-TPlus p.a p.α : ℝ) : ℂ)) /
            ((2 * p.a : ℝ) : ℂ) by push_cast; field_simp [haC]; ring]
      exact check_div (-(1 - p.a ^ 2)) (-TPlus p.a p.α) (RPlus p) (by rw [hRPs]; ring)
    · rw [coe_V_one_eq, circleCenter_zero, show
          ((((1 - Real.tan p.αt : ℝ) : ℂ) + Complex.I * ((1 + Real.tan p.αt : ℝ) : ℂ)) /
            ((2 * p.a : ℝ) : ℂ)) -
          (((1 + p.a ^ 2 : ℝ) : ℂ) + Complex.I * TPlus p.a p.α) / ((2 * p.a : ℝ) : ℂ) =
          (((-TPlus p.a p.α : ℝ) : ℂ) + Complex.I * ((1 - p.a ^ 2 : ℝ) : ℂ)) /
            ((2 * p.a : ℝ) : ℂ) by
        rw [TPlus_def, ← AdmissibleParam.αt_def]; push_cast; ring]
      exact check_div (-TPlus p.a p.α) (1 - p.a ^ 2) (RPlus p) (by rw [hRPs]; ring)
  have h1 : Complex.normSq ((V p 1 : ℂ) - circleCenter p 1) = sideRadius p 1 ^ 2 ∧
      Complex.normSq ((V p 2 : ℂ) - circleCenter p 1) = sideRadius p 1 ^ 2 := by
    have hsr1 : sideRadius p 1 = RMinus p := sideRadius_odd p 0
    rw [hsr1]
    refine ⟨?_, ?_⟩
    · rw [coe_V_one_eq, circleCenter_one, show
          ((((1 - Real.tan p.αt : ℝ) : ℂ) + Complex.I * ((1 + Real.tan p.αt : ℝ) : ℂ)) /
            ((2 * p.a : ℝ) : ℂ)) -
          ((TMinus p.a p.α : ℂ) + Complex.I * (1 + p.a ^ 2 : ℝ)) / ((2 * p.a : ℝ) : ℂ) =
          (((1 - p.a ^ 2 : ℝ) : ℂ) + Complex.I * ((-TMinus p.a p.α : ℝ) : ℂ)) /
            ((2 * p.a : ℝ) : ℂ) by
        rw [TMinus_def, ← AdmissibleParam.αt_def]; push_cast; ring]
      exact check_div (1 - p.a ^ 2) (-TMinus p.a p.α) (RMinus p) (by rw [hRMs]; ring)
    · have hV2 : (V p 2 : ℂ) = Complex.I * p.a := by rw [coe_V_eq_I_pow]; simp [mul_comm]
      rw [hV2, circleCenter_one, show Complex.I * p.a -
          ((TMinus p.a p.α : ℂ) + Complex.I * (1 + p.a ^ 2 : ℝ)) / ((2 * p.a : ℝ) : ℂ) =
          (((-TMinus p.a p.α : ℝ) : ℂ) + Complex.I * ((-(1 - p.a ^ 2) : ℝ) : ℂ)) /
            ((2 * p.a : ℝ) : ℂ) by push_cast; field_simp [haC]; ring]
      exact check_div (-TMinus p.a p.α) (-(1 - p.a ^ 2)) (RMinus p) (by rw [hRMs]; ring)
  have step (k : Fin 8)
      (hk : Complex.normSq ((V p k : ℂ) - circleCenter p k) = sideRadius p k ^ 2 ∧
        Complex.normSq ((V p (k + 1) : ℂ) - circleCenter p k) = sideRadius p k ^ 2) :
      Complex.normSq ((V p (k + 2) : ℂ) - circleCenter p (k + 2)) = sideRadius p (k + 2) ^ 2 ∧
        Complex.normSq ((V p (k + 2 + 1) : ℂ) - circleCenter p (k + 2)) =
          sideRadius p (k + 2) ^ 2 := by
    rw [show (V p (k + 2) : ℂ) - circleCenter p (k + 2) =
        Complex.I * ((V p k : ℂ) - circleCenter p k) by
          rw [← I_mul_coe_V, circleCenter_add_two]; ring,
      show (V p (k + 2 + 1) : ℂ) - circleCenter p (k + 2) =
        Complex.I * ((V p (k + 1) : ℂ) - circleCenter p k) by
          rw [add_right_comm k 2 1, ← I_mul_coe_V, circleCenter_add_two]; ring,
      Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_mul, Complex.normSq_I,
      one_mul, sideRadius_add_two]
    exact hk
  have h2 := step 0 h0; have h3 := step 1 h1; have h4 := step 2 h2
  have h5 := step 3 h3; have h6 := step 4 h4; have h7 := step 5 h5
  fin_cases j <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6; exact h7]

/-- Vertex `V p j` lies on `Metric.sphere (circleCenter p j) (sideRadius p j)`. -/
theorem coe_V_mem_sphere_circleCenter (p : AdmissibleParam) (j : Fin 8) :
    (V p j : ℂ) ∈ Metric.sphere (circleCenter p j) (sideRadius p j) := by
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (sideRadius_pos p j).le,
    ← Complex.normSq_eq_norm_sq]
  exact (normSq_V_mem_sphere p j).1

/-- Vertex `V p (j + 1)` lies on `Metric.sphere (circleCenter p j) (sideRadius p j)`. -/
theorem coe_V_add_one_mem_sphere_circleCenter (p : AdmissibleParam) (j : Fin 8) :
    (V p (j + 1) : ℂ) ∈ Metric.sphere (circleCenter p j) (sideRadius p j) := by
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (sideRadius_pos p j).le,
    ← Complex.normSq_eq_norm_sq]
  exact (normSq_V_mem_sphere p j).2

/-- Counterclockwise orientation of consecutive vertices around the origin:
`Im(V̄ p j * V p (j + 1)) > 0`. -/
theorem im_star_V_mul_V_add_one_pos (p : AdmissibleParam) (j : Fin 8) :
    0 < (star (V p j : ℂ) * (V p (j + 1) : ℂ)).im := by
  have hrot (k : Fin 8) :
      star (V p (k + 2) : ℂ) * (V p (k + 3) : ℂ) = star (V p k : ℂ) * (V p (k + 1) : ℂ) := by
    rw [show k + 3 = (k + 1) + 2 by abel, ← I_mul_coe_V, ← I_mul_coe_V, Complex.star_def,
      map_mul, Complex.conj_I]
    calc (-Complex.I * starRingEnd ℂ (V p k : ℂ)) * (Complex.I * (V p (k + 1) : ℂ))
        = -(Complex.I ^ 2) * (starRingEnd ℂ (V p k : ℂ) * (V p (k + 1) : ℂ)) := by ring
      _ = star (V p k : ℂ) * (V p (k + 1) : ℂ) := by rw [Complex.I_sq]; simp
  have ha : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.a_pos.ne'
  have h0 : 0 < (star (V p 0 : ℂ) * (V p 1 : ℂ)).im := by
    have hV0 : (V p 0 : ℂ) = (p.a : ℂ) := by rw [coe_V, vertexComplex_def]; simp
    rw [hV0, coe_V_one_eq, Complex.star_def, Complex.conj_ofReal,
      show (p.a : ℂ) * ((((1 - Real.tan p.αt : ℝ) : ℂ) +
          Complex.I * ((1 + Real.tan p.αt : ℝ) : ℂ)) / ((2 * p.a : ℝ) : ℂ)) =
          (((1 - Real.tan p.αt) / 2 : ℝ) : ℂ) + Complex.I * (((1 + Real.tan p.αt) / 2 : ℝ) : ℂ)
        by push_cast; field_simp [ha],
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith [one_add_tan_αt_pos p]
  have h1 : 0 < (star (V p 1 : ℂ) * (V p 2 : ℂ)).im := by
    have hV2 : (V p 2 : ℂ) = Complex.I * p.a := by rw [coe_V_eq_I_pow]; simp [mul_comm]
    rw [coe_V_one_eq, hV2, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    have heq : ((((1 - Real.tan p.αt : ℝ) : ℂ) +
        (-Complex.I) * ((1 + Real.tan p.αt : ℝ) : ℂ)) / ((2 * p.a : ℝ) : ℂ)) * (Complex.I * p.a) =
        (((1 + Real.tan p.αt) / 2 : ℝ) : ℂ) +
          Complex.I * (((1 - Real.tan p.αt) / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [ha]; ring_nf; simp [Complex.I_sq]; ring
    rw [heq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith [one_sub_tan_αt_pos p]
  have hstep (k : Fin 8) (hk : 0 < (star (V p k : ℂ) * (V p (k + 1) : ℂ)).im) :
      0 < (star (V p (k + 2) : ℂ) * (V p (k + 3) : ℂ)).im := by rwa [hrot]
  have h2 := hstep 0 h0; have h3 := hstep 1 h1; have h4 := hstep 2 h2
  have h5 := hstep 3 h3; have h6 := hstep 4 h4; have h7 := hstep 5 h5
  fin_cases j <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6; exact h7]

/-- Rotational invariance of side lengths in `TauCeti.PoincareDisc`
(`RieSurfKin.tex:146, 186`). -/
theorem dist_V_add_two (p : AdmissibleParam) (j : Fin 8) :
    dist (V p (j + 2)).toPoincare (V p (j + 3)).toPoincare =
      dist (V p j).toPoincare (V p (j + 1)).toPoincare := by
  rw [show j + 3 = (j + 1) + 2 by abel,
    ← rot_pi_div_two_smul_V_poincare, ← rot_pi_div_two_smul_V_poincare]
  exact (SU11.isometry_poincareDisc (SU11.rot (Real.pi / 2))).dist_eq _ _

/-- Opposite sides of the octagon have equal hyperbolic length (`RieSurfKin.tex:186`). -/
theorem dist_V_opposite_side (p : AdmissibleParam) (j : Fin 8) :
    dist (V p j).toPoincare (V p (j + 1)).toPoincare =
      dist (V p (j + 4)).toPoincare (V p (j + 5)).toPoincare := by
  rw [show j + 4 = (j + 2) + 2 by abel, show j + 5 = (j + 2) + 3 by abel,
    dist_V_add_two, show j + 2 + 1 = j + 3 by abel, dist_V_add_two]

end Circles

end Papers.arxiv_1608_05340

end
