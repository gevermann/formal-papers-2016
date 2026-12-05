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

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Core Parameters, Domain `𝒜`, and `SU(1,1) ↔ SL(2, ℝ)` Conjugacy

Core parameters and algebraic-geometric primitives for Nazarenko & Kulinich (`arXiv:1608.05340`,
*Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two*, *Hadronic J.* 39 (2),
2016).

## Main declarations

* `Papers.arxiv_1608_05340.admissibleSet` (`𝒜`) and `AdmissibleParam`: the open parameter
  region `{(a, α) | α ∈ (0, π/2) ∧ (√2 cos(α - π/4))⁻¹ < a ∧ a < 1}` (`RieSurfKin.tex`, eq. (4)).
* `tildeAlpha`, `bParam`, `betaAngle`, `TPlus`, `TMinus`, `perimVal`, `tanhPerim`, `sheetSign`:
  auxiliary octagon parameters from `RieSurfKin.tex`, eqs. (3), (5), (15)–(16).
* `aReg`, `alphaReg`, `TReg`, `PReg`, `xMinus`, `xPlus`, `fFunc`: regular octagon constants and
  isoperimetric orbit endpoints (`RieSurfKin.tex:169, 331-338, 382-386`, eqs. (17), (21)).
* `SU11`, `SU11.mobiusC`, `SU11.toMatrix`, `SU11.sl2RealEquivSU11`: the matrix group `SU(1,1)`
  acting on `TauCeti.PoincareDisc` and its Cayley conjugation equivalence `SL(2, ℝ) ≃* SU(1,1)`
  intertwining `UpperHalfPlane.discCoordinate I`.

## Source correspondence

* `RieSurfKin.tex:104-130` (eqs. (1)–(2)): `SU(1,1)` group & Möbius action on `𝔻`.
* `RieSurfKin.tex:151-182` (eqs. (3)–(5)): `bParam`, `betaAngle`, `tildeAlpha`,
  `admissibleSet`, `aReg`, `alphaReg`, `TPlus`, `TMinus`.
* `RieSurfKin.tex:311-338, 382-388`: `perimVal`, `tanhPerim`, `sheetSign`, `xMinus`, `xPlus`,
  `TReg`, `PReg`, `fFunc`.

## Formalization notes

None in the definitions contained in this file.
-/

public section

noncomputable section

open Complex Matrix Real Set
open scoped ComplexConjugate MatrixGroups

namespace Papers.arxiv_1608_05340

open UpperHalfPlane

/-! ### 1. Admissible Parameter Domain `𝒜` and Octagon Parameters -/

section Parameters

/-- Auxiliary shifted angle `α̃ = α - π / 4` (`RieSurfKin.tex`, eq. (3)). -/
def tildeAlpha (α : ℝ) : ℝ := α - Real.pi / 4

theorem tildeAlpha_def (α : ℝ) : tildeAlpha α = α - Real.pi / 4 := by rfl

@[simp]
theorem tildeAlpha_pi_div_four : tildeAlpha (Real.pi / 4) = 0 := by
  rw [tildeAlpha_def, sub_self]

/-- The open parameter domain `𝒜 ⊂ ℝ²` of admissible pairs `(a, α)` (`RieSurfKin.tex`,
eq. (4)): `-π/4 < α - π/4 < π/4` (i.e. `0 < α < π/2`) and
`(√2 cos(α - π/4))⁻¹ < a < 1`. -/
def admissibleSet : Set (ℝ × ℝ) :=
  {p | -(Real.pi / 4) < tildeAlpha p.2 ∧ tildeAlpha p.2 < Real.pi / 4 ∧
    (Real.sqrt 2 * Real.cos (tildeAlpha p.2))⁻¹ < p.1 ∧ p.1 < 1}

theorem admissibleSet_def :
    admissibleSet = {p : ℝ × ℝ | -(Real.pi / 4) < tildeAlpha p.2 ∧
      tildeAlpha p.2 < Real.pi / 4 ∧
      (Real.sqrt 2 * Real.cos (tildeAlpha p.2))⁻¹ < p.1 ∧ p.1 < 1} := by rfl

@[simp]
theorem mem_admissibleSet_iff {a α : ℝ} :
    (a, α) ∈ admissibleSet ↔
      -(Real.pi / 4) < tildeAlpha α ∧ tildeAlpha α < Real.pi / 4 ∧
      (Real.sqrt 2 * Real.cos (tildeAlpha α))⁻¹ < a ∧ a < 1 := by
  rw [admissibleSet_def]; rfl

/-- An admissible parameter point `(a, α) ∈ 𝒜`. -/
@[ext]
structure AdmissibleParam where
  /-- Radial modulus `a ∈ ((√2 cos α̃)⁻¹, 1)` of vertices `a exp(i k π / 2)`. -/
  a : ℝ
  /-- Angular modulus `α ∈ (0, π / 2)` of vertices `b exp(i (α + k π / 2))`. -/
  α : ℝ
  /-- Membership of `(a, α)` in `admissibleSet`. -/
  mem : (a, α) ∈ admissibleSet

/-- Shifted angle `α̃ = p.α - π / 4` of an admissible parameter `p : AdmissibleParam`. -/
def AdmissibleParam.αt (p : AdmissibleParam) : ℝ := tildeAlpha p.α

theorem AdmissibleParam.αt_def (p : AdmissibleParam) : p.αt = tildeAlpha p.α := by rfl

theorem AdmissibleParam.αt_gt (p : AdmissibleParam) : -(Real.pi / 4) < p.αt := p.mem.1

theorem AdmissibleParam.αt_lt (p : AdmissibleParam) : p.αt < Real.pi / 4 := p.mem.2.1

theorem AdmissibleParam.α_pos (p : AdmissibleParam) : 0 < p.α := by
  have h := p.αt_gt; rw [AdmissibleParam.αt_def, tildeAlpha_def] at h; linarith

theorem AdmissibleParam.α_lt_pi_div_two (p : AdmissibleParam) : p.α < Real.pi / 2 := by
  have h := p.αt_lt; rw [AdmissibleParam.αt_def, tildeAlpha_def] at h; linarith

theorem AdmissibleParam.cos_αt_pos (p : AdmissibleParam) : 0 < Real.cos p.αt :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [p.αt_gt, Real.pi_pos],
    by linarith [p.αt_lt, Real.pi_pos]⟩

theorem AdmissibleParam.one_div_sqrt_two_lt_cos_αt (p : AdmissibleParam) :
    (Real.sqrt 2)⁻¹ < Real.cos p.αt := by
  have hcos : Real.cos (Real.pi / 4) < Real.cos p.αt := by
    rcases le_or_gt 0 p.αt with h | h
    · exact Real.strictAntiOn_cos ⟨h, by linarith [p.αt_lt, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ p.αt_lt
    · rw [← Real.cos_neg p.αt]
      have hneg_pos : 0 ≤ -p.αt := neg_nonneg.mpr h.le
      have hneg_lt : -p.αt < Real.pi / 4 := by linarith [p.αt_gt]
      exact Real.strictAntiOn_cos
        ⟨hneg_pos, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hneg_lt
  rw [Real.cos_pi_div_four] at hcos
  have hsq : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; linarith
  linarith [hsq]

theorem AdmissibleParam.a_gt_lower (p : AdmissibleParam) :
    (Real.sqrt 2 * Real.cos p.αt)⁻¹ < p.a := p.mem.2.2.1

theorem AdmissibleParam.a_lt_one (p : AdmissibleParam) : p.a < 1 := p.mem.2.2.2

theorem AdmissibleParam.a_pos (p : AdmissibleParam) : 0 < p.a := by
  have hpos : 0 < (Real.sqrt 2 * Real.cos p.αt)⁻¹ :=
    inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.cos_αt_pos)
  exact hpos.trans p.a_gt_lower

/-- Every admissible parameter satisfies `1 / √2 < a` (`RieSurfKin.tex`, eq. (4)). -/
theorem AdmissibleParam.one_div_sqrt_two_lt_a (p : AdmissibleParam) :
    (Real.sqrt 2)⁻¹ < p.a := by
  have hle : (Real.sqrt 2)⁻¹ ≤ (Real.sqrt 2 * Real.cos p.αt)⁻¹ := by
    refine inv_anti₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.cos_αt_pos) ?_
    calc Real.sqrt 2 * Real.cos p.αt ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _
  exact hle.trans_lt p.a_gt_lower

theorem AdmissibleParam.half_lt_a_sq (p : AdmissibleParam) : (1 / 2 : ℝ) < p.a ^ 2 := by
  have h := p.one_div_sqrt_two_lt_a
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 < p.a ^ 2 := by
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

theorem AdmissibleParam.two_mul_a_sq_mul_cos_sq_sub_one_pos (p : AdmissibleParam) :
    0 < 2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1 := by
  have hc := p.cos_αt_pos
  have ha := p.a_gt_lower
  have hden : 0 < Real.sqrt 2 * Real.cos p.αt :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc
  have h1 : 1 < Real.sqrt 2 * Real.cos p.αt * p.a := by
    have hmul := mul_lt_mul_of_pos_left ha hden
    rwa [mul_inv_cancel₀ hden.ne'] at hmul
  have hsq : 1 ^ 2 < (Real.sqrt 2 * Real.cos p.αt * p.a) ^ 2 := by nlinarith
  have heq : (Real.sqrt 2 * Real.cos p.αt * p.a) ^ 2 =
      2 * p.a ^ 2 * Real.cos p.αt ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  linarith

/-- Radial modulus `b(a, α) = (√2 a cos α̃)⁻¹` (`RieSurfKin.tex`, eq. (3)). -/
def bParam (a α : ℝ) : ℝ := (Real.sqrt 2 * a * Real.cos (tildeAlpha α))⁻¹

theorem bParam_def (a α : ℝ) :
    bParam a α = (Real.sqrt 2 * a * Real.cos (tildeAlpha α))⁻¹ := by rfl

theorem bParam_pos (p : AdmissibleParam) : 0 < bParam p.a p.α := by
  rw [bParam_def, ← AdmissibleParam.αt_def]
  exact inv_pos.mpr (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.a_pos) p.cos_αt_pos)

theorem bParam_lt_one (p : AdmissibleParam) : bParam p.a p.α < 1 := by
  rw [bParam_def, ← AdmissibleParam.αt_def]
  have hc := p.cos_αt_pos
  have ha := p.a_gt_lower
  have hden : 0 < Real.sqrt 2 * Real.cos p.αt :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc
  have hden_pos : 0 < Real.sqrt 2 * p.a * Real.cos p.αt :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.a_pos) hc
  rw [inv_lt_one_iff₀]
  right
  have hmul := mul_lt_mul_of_pos_right ha hden
  rw [inv_mul_cancel₀ hden.ne'] at hmul
  linarith

theorem bParam_lt_inv_sqrt_two_or_mem (p : AdmissibleParam) :
    (Real.sqrt 2 * Real.cos (tildeAlpha (Real.pi / 2 - p.α)))⁻¹ < bParam p.a p.α := by
  have hcos : Real.cos (tildeAlpha (Real.pi / 2 - p.α)) = Real.cos p.αt := by
    rw [AdmissibleParam.αt_def, tildeAlpha_def, tildeAlpha_def]
    rw [show Real.pi / 2 - p.α - Real.pi / 4 = -(p.α - Real.pi / 4) by ring, Real.cos_neg]
  rw [hcos, bParam_def, ← AdmissibleParam.αt_def]
  have hden : 0 < Real.sqrt 2 * Real.cos p.αt :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.cos_αt_pos
  have hden' : 0 < Real.sqrt 2 * p.a * Real.cos p.αt :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.a_pos) p.cos_αt_pos
  rw [inv_lt_inv₀ hden hden']
  calc Real.sqrt 2 * p.a * Real.cos p.αt = (Real.sqrt 2 * Real.cos p.αt) * p.a := by ring
    _ < (Real.sqrt 2 * Real.cos p.αt) * 1 := mul_lt_mul_of_pos_left p.a_lt_one hden
    _ = Real.sqrt 2 * Real.cos p.αt := mul_one _

/-- The `ℤ₂` dual parameter point `(b(a, α), π / 2 - α)` corresponding to `(a, α) ↔ (b, -α̃)`
(`RieSurfKin.tex`, eq. (14)). -/
def AdmissibleParam.dual (p : AdmissibleParam) : AdmissibleParam where
  a := bParam p.a p.α
  α := Real.pi / 2 - p.α
  mem := by
    have ht : tildeAlpha (Real.pi / 2 - p.α) = -p.αt := by
      rw [tildeAlpha_def, AdmissibleParam.αt_def, tildeAlpha_def]; ring
    refine ⟨?_, ?_, ?_, bParam_lt_one p⟩
    · rw [ht]; linarith [p.αt_lt]
    · rw [ht]; linarith [p.αt_gt]
    · exact bParam_lt_inv_sqrt_two_or_mem p

@[simp]
theorem AdmissibleParam.dual_a (p : AdmissibleParam) : p.dual.a = bParam p.a p.α := by rfl

@[simp]
theorem AdmissibleParam.dual_α (p : AdmissibleParam) : p.dual.α = Real.pi / 2 - p.α := by rfl

theorem AdmissibleParam.bParam_dual (p : AdmissibleParam) :
    bParam p.dual.a p.dual.α = p.a := by
  rw [AdmissibleParam.dual_a, AdmissibleParam.dual_α, bParam_def, bParam_def]
  have hcos_eq : Real.cos (tildeAlpha (Real.pi / 2 - p.α)) = Real.cos (tildeAlpha p.α) := by
    rw [tildeAlpha_def, tildeAlpha_def,
      show Real.pi / 2 - p.α - Real.pi / 4 = -(p.α - Real.pi / 4) by ring, Real.cos_neg]
  rw [hcos_eq]
  have hcos : Real.cos (tildeAlpha p.α) ≠ 0 := p.cos_αt_pos.ne'
  have ha : p.a ≠ 0 := p.a_pos.ne'
  have hmul : Real.sqrt 2 * (Real.sqrt 2 * p.a * Real.cos (tildeAlpha p.α))⁻¹ *
      Real.cos (tildeAlpha p.α) = p.a⁻¹ := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hcos, ha]
  rw [hmul, inv_inv]

@[simp]
theorem AdmissibleParam.dual_dual (p : AdmissibleParam) : p.dual.dual = p := by
  ext
  · exact AdmissibleParam.bParam_dual p
  · rw [AdmissibleParam.dual_α, AdmissibleParam.dual_α]; ring

/-- Interior half-angle `β` at vertices `a exp(i k π / 2)` satisfying
`tan β = (1 - a²) / (1 - b²)` (`RieSurfKin.tex`, eq. (3)). -/
def betaAngle (a α : ℝ) : ℝ := Real.arctan ((1 - a ^ 2) / (1 - bParam a α ^ 2))

theorem betaAngle_def (a α : ℝ) :
    betaAngle a α = Real.arctan ((1 - a ^ 2) / (1 - bParam a α ^ 2)) := by rfl

theorem betaAngle_pos (p : AdmissibleParam) : 0 < betaAngle p.a p.α := by
  rw [betaAngle_def, Real.arctan_pos]
  have ha1 : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  have hb1 : 0 < 1 - bParam p.a p.α ^ 2 := by nlinarith [bParam_pos p, bParam_lt_one p]
  exact div_pos ha1 hb1

theorem betaAngle_lt_pi_div_two (p : AdmissibleParam) : betaAngle p.a p.α < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- Geodesic circle parametrization scalars `T_± = a² ± tan α̃` (`RieSurfKin.tex:181`, eq. (5)). -/
def TPlus (a α : ℝ) : ℝ := a ^ 2 + Real.tan (tildeAlpha α)

/-- `T_- = a² - tan α̃` (`RieSurfKin.tex:181`, eq. (5)). -/
def TMinus (a α : ℝ) : ℝ := a ^ 2 - Real.tan (tildeAlpha α)

theorem TPlus_def (a α : ℝ) : TPlus a α = a ^ 2 + Real.tan (tildeAlpha α) := by rfl
theorem TMinus_def (a α : ℝ) : TMinus a α = a ^ 2 - Real.tan (tildeAlpha α) := by rfl

theorem TPlus_pos (p : AdmissibleParam) : 0 < TPlus p.a p.α := by
  rw [TPlus_def, ← AdmissibleParam.αt_def]
  have hc := p.cos_αt_pos
  have ha2 : (2 * Real.cos p.αt ^ 2)⁻¹ < p.a ^ 2 := by
    have h0 : 0 < (Real.sqrt 2 * Real.cos p.αt)⁻¹ :=
      inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc)
    have hsq : ((Real.sqrt 2 * Real.cos p.αt)⁻¹) ^ 2 < p.a ^ 2 := by
      nlinarith [p.a_gt_lower]
    rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have h1 : -Real.tan p.αt ≤ (2 * Real.cos p.αt ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, neg_le_iff_add_nonneg]
    have hcomb : (2 * Real.cos p.αt ^ 2)⁻¹ + Real.sin p.αt / Real.cos p.αt =
        (2 * Real.cos p.αt * Real.sin p.αt + 1) / (2 * Real.cos p.αt ^ 2) := by
      field_simp [hc.ne']
      ring
    rw [hcomb]
    refine div_nonneg ?_ (by positivity)
    have hsq := sq_nonneg (Real.cos p.αt + Real.sin p.αt)
    have htrig := Real.sin_sq_add_cos_sq p.αt
    linarith
  linarith [ha2, h1]

theorem TMinus_pos (p : AdmissibleParam) : 0 < TMinus p.a p.α := by
  rw [TMinus_def, ← AdmissibleParam.αt_def]
  have hc := p.cos_αt_pos
  have ha2 : (2 * Real.cos p.αt ^ 2)⁻¹ < p.a ^ 2 := by
    have h0 : 0 < (Real.sqrt 2 * Real.cos p.αt)⁻¹ :=
      inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc)
    have hsq : ((Real.sqrt 2 * Real.cos p.αt)⁻¹) ^ 2 < p.a ^ 2 := by
      nlinarith [p.a_gt_lower]
    rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have h1 : Real.tan p.αt ≤ (2 * Real.cos p.αt ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]
    have hsq := sq_nonneg (Real.cos p.αt - Real.sin p.αt)
    have htrig := Real.sin_sq_add_cos_sq p.αt
    have hmul : (2 * Real.cos p.αt ^ 2)⁻¹ * Real.cos p.αt = (2 * Real.cos p.αt)⁻¹ := by
      field_simp
    rw [hmul]
    have hc_inv : (2 * Real.cos p.αt)⁻¹ * (2 * Real.cos p.αt) = 1 :=
      inv_mul_cancel₀ (by positivity)
    nlinarith [hsq, htrig, hc_inv, inv_nonneg.mpr (by positivity : 0 ≤ 2 * Real.cos p.αt)]
  linarith [ha2, h1]

/-- Octagon hyperbolic perimeter `P(a, α)` (`RieSurfKin.tex`, eq. (15)):
`8 * arcosh((1 - a² b² + √((1 - a²)² + (1 - b²)²)) / ((1 - a²)(1 - b²)))`. -/
def perimVal (a α : ℝ) : ℝ :=
  8 * Real.arcosh ((1 - a ^ 2 * bParam a α ^ 2 +
    Real.sqrt ((1 - a ^ 2) ^ 2 + (1 - bParam a α ^ 2) ^ 2)) /
      ((1 - a ^ 2) * (1 - bParam a α ^ 2)))

theorem perimVal_def (a α : ℝ) :
    perimVal a α = 8 * Real.arcosh ((1 - a ^ 2 * bParam a α ^ 2 +
      Real.sqrt ((1 - a ^ 2) ^ 2 + (1 - bParam a α ^ 2) ^ 2)) /
        ((1 - a ^ 2) * (1 - bParam a α ^ 2))) := by rfl

/-- Auxiliary quantity `T = tanh(P / 16)` (`RieSurfKin.tex`, eq. (16)). -/
def tanhPerim (P : ℝ) : ℝ := Real.tanh (P / 16)

theorem tanhPerim_def (P : ℝ) : tanhPerim P = Real.tanh (P / 16) := by rfl

/-- Sheet sign `ε = sign(α̃)` (`RieSurfKin.tex`, eq. (16)): `+1` on `α̃ > 0`, `-1` on `α̃ < 0`,
`0` on the symmetry axis `α̃ = 0`. -/
def sheetSign (α : ℝ) : ℝ :=
  if 0 < tildeAlpha α then 1 else if tildeAlpha α < 0 then -1 else 0

theorem sheetSign_def (α : ℝ) :
    sheetSign α = if 0 < tildeAlpha α then 1 else if tildeAlpha α < 0 then -1 else 0 := by rfl

@[simp]
theorem sheetSign_of_pos {α : ℝ} (h : 0 < tildeAlpha α) : sheetSign α = 1 := by
  simp [sheetSign_def, h]

@[simp]
theorem sheetSign_of_neg {α : ℝ} (h : tildeAlpha α < 0) : sheetSign α = -1 := by
  simp [sheetSign_def, h.not_gt, h]

@[simp]
theorem sheetSign_of_zero {α : ℝ} (h : tildeAlpha α = 0) : sheetSign α = 0 := by
  simp [sheetSign_def, h]

/-- Regular octagon radial parameter `a_reg = 2^(-1/4)` (`RieSurfKin.tex`, line 169). -/
def aReg : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))

/-- Regular octagon angular parameter `α_reg = π / 4` (`RieSurfKin.tex`, line 169). -/
def alphaReg : ℝ := Real.pi / 4

/-- Regular octagon `T_reg = √(2√2 - 2)` (`RieSurfKin.tex`, line 335). -/
def TReg : ℝ := Real.sqrt (2 * Real.sqrt 2 - 2)

/-- Regular octagon perimeter `P_reg = 8 arcosh(5 + 4√2)` (`RieSurfKin.tex`, line 336). -/
def PReg : ℝ := 8 * Real.arcosh (5 + 4 * Real.sqrt 2)

theorem aReg_def : aReg = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by rfl
theorem alphaReg_def : alphaReg = Real.pi / 4 := by rfl
theorem TReg_def : TReg = Real.sqrt (2 * Real.sqrt 2 - 2) := by rfl
theorem PReg_def : PReg = 8 * Real.arcosh (5 + 4 * Real.sqrt 2) := by rfl

/-- Minimum squared modulus `x_-(T)` on an isoperimetric orbit
(`RieSurfKin.tex:382`, eq. (17)). -/
def xMinus (T : ℝ) : ℝ :=
  (2 + T ^ 2 - Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4

/-- Maximum squared modulus `x_+(T)` on an isoperimetric orbit
(`RieSurfKin.tex:382`, eq. (17)). -/
def xPlus (T : ℝ) : ℝ :=
  (2 + T ^ 2 + Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4

theorem xMinus_def (T : ℝ) :
    xMinus T = (2 + T ^ 2 - Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4 := by rfl

theorem xPlus_def (T : ℝ) :
    xPlus T = (2 + T ^ 2 + Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4 := by rfl

/-- Orbit function `f(x, T)` in `A_WP(P)` (`RieSurfKin.tex`, eq. (21)). -/
def fFunc (x T : ℝ) : ℝ :=
  (1 / Real.sqrt (1 - T ^ 2)) * Real.sqrt ((2 * x - 1) / x) *
    Real.sqrt ((T ^ 2 - x) / (T ^ 2 - 2 * x + 1))

theorem fFunc_def (x T : ℝ) :
    fFunc x T = (1 / Real.sqrt (1 - T ^ 2)) * Real.sqrt ((2 * x - 1) / x) *
      Real.sqrt ((T ^ 2 - x) / (T ^ 2 - 2 * x + 1)) := by rfl

/-- Weil--Petersson symplectic density `8 a / ((1 - a²)(2 a² cos² α̃ - 1))` on `𝒜`
(`RieSurfKin.tex`, eq. (13)). -/
def wpDensity (a α : ℝ) : ℝ :=
  8 * a / ((1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1))

theorem wpDensity_def (a α : ℝ) :
    wpDensity a α =
      8 * a / ((1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1)) := by rfl

end Parameters

/-! ### 2. `SU(1,1)` Group, Möbius Action on `PoincareDisc`, and `SL(2, ℝ)` Conjugacy -/

section SU11Group

/-- Elements of `SU(1,1)` parametrized by `u, v : ℂ` with `‖u‖² - ‖v‖² = 1`, representing
`![![u, v], ![star v, star u]]` (`RieSurfKin.tex`, eq. (2)). -/
@[ext]
structure SU11 where
  /-- Upper-left diagonal entry `u`. -/
  u : ℂ
  /-- Upper-right off-diagonal entry `v`. -/
  v : ℂ
  /-- Determinant / pseudo-unitary normalization `‖u‖² - ‖v‖² = 1`. -/
  norm_sq_sub : Complex.normSq u - Complex.normSq v = 1

namespace SU11

/-- Underlying `2 × 2` complex matrix `[[u, v], [v̄, ū]]` of `g : SU11`. -/
def toMatrix (g : SU11) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => g.u
    | ⟨0, _⟩, ⟨1, _⟩ => g.v
    | ⟨1, _⟩, ⟨0, _⟩ => star g.v
    | ⟨1, _⟩, ⟨1, _⟩ => star g.u

theorem toMatrix_def (g : SU11) :
    g.toMatrix = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => g.u
      | ⟨0, _⟩, ⟨1, _⟩ => g.v
      | ⟨1, _⟩, ⟨0, _⟩ => star g.v
      | ⟨1, _⟩, ⟨1, _⟩ => star g.u := by rfl

@[simp] theorem toMatrix_00 (g : SU11) : g.toMatrix 0 0 = g.u := by rfl
@[simp] theorem toMatrix_01 (g : SU11) : g.toMatrix 0 1 = g.v := by rfl
@[simp] theorem toMatrix_10 (g : SU11) : g.toMatrix 1 0 = star g.v := by rfl
@[simp] theorem toMatrix_11 (g : SU11) : g.toMatrix 1 1 = star g.u := by rfl

@[simp]
theorem det_toMatrix (g : SU11) : g.toMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [toMatrix_00, toMatrix_11, toMatrix_01, toMatrix_10, Complex.star_def]
  rw [Complex.mul_conj, Complex.mul_conj]
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) g.norm_sq_sub
  simpa using h

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro a b h
  ext1
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h

instance : Group SU11 where
  one := ⟨1, 0, by simp⟩
  mul a b :=
    { u := a.u * b.u + a.v * star b.v
      v := a.u * b.v + a.v * star b.u
      norm_sq_sub := by
        have h1 := a.norm_sq_sub
        have h2 := b.norm_sq_sub
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
        nlinarith [sq_nonneg a.u.re, sq_nonneg a.u.im, sq_nonneg a.v.re, sq_nonneg a.v.im,
          sq_nonneg b.u.re, sq_nonneg b.u.im, sq_nonneg b.v.re, sq_nonneg b.v.im] }
  inv a :=
    { u := star a.u
      v := -a.v
      norm_sq_sub := by simpa using a.norm_sq_sub }
  mul_assoc a b c := by
    ext
    · change (a.u * b.u + a.v * star b.v) * c.u + (a.u * b.v + a.v * star b.u) * star c.v =
        a.u * (b.u * c.u + b.v * star c.v) + a.v * star (b.u * c.v + b.v * star c.u)
      simp only [star_add, star_mul, star_star]; ring
    · change (a.u * b.u + a.v * star b.v) * c.v + (a.u * b.v + a.v * star b.u) * star c.u =
        a.u * (b.u * c.v + b.v * star c.u) + a.v * star (b.u * c.u + b.v * star c.v)
      simp only [star_add, star_mul, star_star]; ring
  one_mul a := by
    ext
    · change 1 * a.u + 0 * star a.v = a.u; ring
    · change 1 * a.v + 0 * star a.u = a.v; ring
  mul_one a := by
    ext
    · change a.u * 1 + a.v * star (0 : ℂ) = a.u; simp
    · change a.u * 0 + a.v * star (1 : ℂ) = a.v; simp
  inv_mul_cancel a := by
    have h : (starRingEnd ℂ a.u) * a.u - a.v * (starRingEnd ℂ a.v) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.mul_conj]
      exact_mod_cast a.norm_sq_sub
    ext
    · change star a.u * a.u + (-a.v) * star a.v = 1
      rw [Complex.star_def]
      linear_combination h
    · change star a.u * a.v + (-a.v) * star a.u = 0
      ring

@[simp] theorem one_u : (1 : SU11).u = 1 := by rfl
@[simp] theorem one_v : (1 : SU11).v = 0 := by rfl
@[simp] theorem mul_u (a b : SU11) : (a * b).u = a.u * b.u + a.v * star b.v := by rfl
@[simp] theorem mul_v (a b : SU11) : (a * b).v = a.u * b.v + a.v * star b.u := by rfl
@[simp] theorem inv_u (a : SU11) : a⁻¹.u = star a.u := by rfl
@[simp] theorem inv_v (a : SU11) : a⁻¹.v = -a.v := by rfl

theorem toMatrix_one : (1 : SU11).toMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toMatrix_mul (a b : SU11) : (a * b).toMatrix = a.toMatrix * b.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem toMatrix_inv (a : SU11) : a⁻¹.toMatrix = a.toMatrix⁻¹ := by
  rw [eq_comm]
  apply Matrix.inv_eq_left_inv
  rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- Homomorphism embedding `SU11` into `SL(2, ℂ)`. -/
def toSL2C : SU11 →* SL(2, ℂ) where
  toFun g := ⟨g.toMatrix, g.det_toMatrix⟩
  map_one' := Subtype.ext toMatrix_one
  map_mul' a b := Subtype.ext (toMatrix_mul a b)

/-- The indefinite Hermitian signature matrix `diag(1, -1)` in `M₂(ℂ)`. -/
def lorentzMetricC : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

theorem lorentzMetricC_def : lorentzMetricC = Matrix.diagonal ![1, -1] := by rfl

theorem mem_su11_iff_hermitian (g : SU11) :
    g.toMatrixᴴ * lorentzMetricC * g.toMatrix = lorentzMetricC := by
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) g.norm_sq_sub
  simp only [Complex.normSq_eq_conj_mul_self, Complex.ofReal_sub, Complex.ofReal_one] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lorentzMetricC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, toMatrix_00, toMatrix_01, toMatrix_10, toMatrix_11,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.star_def, Complex.conj_conj]
  · linear_combination h
  · ring
  · ring
  · linear_combination -h

/-- Trace of `g : SU11`, which is real (`2 * g.u.re`). -/
def trace (g : SU11) : ℝ := 2 * g.u.re

theorem trace_def (g : SU11) : g.trace = 2 * g.u.re := by rfl

theorem ofReal_trace_eq_matrix_trace (g : SU11) :
    (g.trace : ℂ) = Matrix.trace g.toMatrix := by
  rw [trace_def, Matrix.trace_fin_two]
  simp [Complex.add_conj]

/-- Fractional linear formula `z ↦ (u z + v) / (v̄ z + ū)` on `ℂ` (`RieSurfKin.tex`, eq. (1)). -/
def mobiusC (g : SU11) (z : ℂ) : ℂ :=
  (g.u * z + g.v) / (star g.v * z + star g.u)

theorem mobiusC_def (g : SU11) (z : ℂ) :
    g.mobiusC z = (g.u * z + g.v) / (star g.v * z + star g.u) := by rfl

theorem denom_ne_zero_of_norm_le_one (g : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    star g.v * z + star g.u ≠ 0 := by
  intro h
  have h1 : Complex.normSq (star g.v * z) = Complex.normSq (star g.u) := by
    rw [eq_neg_of_add_eq_zero_left h, Complex.normSq_neg]
  simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] at h1
  have hz2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hle : Complex.normSq g.v * Complex.normSq z ≤ Complex.normSq g.v :=
    mul_le_of_le_one_right (Complex.normSq_nonneg _) hz2
  linarith [g.norm_sq_sub]

theorem normSq_mobiusC_lt_one (g : SU11) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖g.mobiusC z‖ < 1 := by
  have hden : star g.v * z + star g.u ≠ 0 := g.denom_ne_zero_of_norm_le_one hz.le
  rw [mobiusC_def, norm_div, div_lt_one (norm_pos_iff.mpr hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hid : Complex.normSq (star g.v * z + star g.u) - Complex.normSq (g.u * z + g.v) =
      (1 - Complex.normSq z) := by
    have hns := g.norm_sq_sub
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hns ⊢
    linear_combination (1 - (z.re * z.re + z.im * z.im)) * hns
  have hz2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  linarith

theorem normSq_mobiusC_eq_one (g : SU11) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖g.mobiusC z‖ = 1 := by
  have hden : star g.v * z + star g.u ≠ 0 := g.denom_ne_zero_of_norm_le_one hz.le
  rw [mobiusC_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hid : Complex.normSq (star g.v * z + star g.u) - Complex.normSq (g.u * z + g.v) =
      (1 - Complex.normSq z) := by
    have hns := g.norm_sq_sub
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hns ⊢
    linear_combination (1 - (z.re * z.re + z.im * z.im)) * hns
  have hz2 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  linarith

/-- Action of `SU11` on `Complex.UnitDisc`. -/
def smulUnitDisc (g : SU11) (z : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (g.mobiusC (z : ℂ)) (g.normSq_mobiusC_lt_one z.norm_lt_one)

@[simp]
theorem coe_smulUnitDisc (g : SU11) (z : Complex.UnitDisc) :
    (g.smulUnitDisc z : ℂ) = g.mobiusC (z : ℂ) := by rfl

theorem mobiusC_mul (a b : SU11) {z : ℂ}
    (hb : star b.v * z + star b.u ≠ 0)
    (ha : star a.v * b.mobiusC z + star a.u ≠ 0) :
    (a * b).mobiusC z = a.mobiusC (b.mobiusC z) := by
  have ha' : star a.v * ((b.u * z + b.v) / (star b.v * z + star b.u)) + star a.u ≠ 0 := by
    simpa [mobiusC_def] using ha
  simp only [mobiusC_def, mul_u, mul_v, star_add, star_mul, star_star]
  field_simp [hb, ha']
  ring

theorem smulUnitDisc_one (z : Complex.UnitDisc) : (1 : SU11).smulUnitDisc z = z := by
  ext; simp [coe_smulUnitDisc, mobiusC_def]

theorem smulUnitDisc_mul (a b : SU11) (z : Complex.UnitDisc) :
    (a * b).smulUnitDisc z = a.smulUnitDisc (b.smulUnitDisc z) := by
  ext
  simp only [coe_smulUnitDisc]
  exact mobiusC_mul a b (b.denom_ne_zero_of_norm_le_one z.norm_lt_one.le)
    (a.denom_ne_zero_of_norm_le_one (b.normSq_mobiusC_lt_one z.norm_lt_one).le)

instance : MulAction SU11 Complex.UnitDisc where
  smul := smulUnitDisc
  one_smul := smulUnitDisc_one
  mul_smul := smulUnitDisc_mul

@[simp]
theorem coe_smul_unitDisc (g : SU11) (z : Complex.UnitDisc) :
    ((g • z : Complex.UnitDisc) : ℂ) = g.mobiusC (z : ℂ) := by rfl

/-- Action of `SU11` on `TauCeti.PoincareDisc` induced from `Complex.UnitDisc`. -/
instance : MulAction SU11 TauCeti.PoincareDisc where
  smul g z := Complex.UnitDisc.toPoincare (g • z.toUnitDisc)
  one_smul z := by change Complex.UnitDisc.toPoincare ((1 : SU11) • z.toUnitDisc) = z; simp
  mul_smul a b z := by
    change Complex.UnitDisc.toPoincare ((a * b) • z.toUnitDisc) =
      Complex.UnitDisc.toPoincare (a • (Complex.UnitDisc.toPoincare (b • z.toUnitDisc)).toUnitDisc)
    simp [mul_smul]

@[simp]
theorem toUnitDisc_smul (g : SU11) (z : TauCeti.PoincareDisc) :
    (g • z).toUnitDisc = g • z.toUnitDisc := by
  change (Complex.UnitDisc.toPoincare (g • z.toUnitDisc)).toUnitDisc = _
  simp

/-- Rotation matrix `R_φ = diag(e^{i φ / 2}, e^{-i φ / 2})` in `SU(1,1)`
(`RieSurfKin.tex:228-235`, eq. (9)). -/
def rot (φ : ℝ) : SU11 where
  u := Complex.exp (Complex.I * (φ / 2))
  v := 0
  norm_sq_sub := by
    rw [show Complex.I * ((φ : ℂ) / 2) = ((φ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp

@[simp] theorem rot_u (φ : ℝ) : (rot φ).u = Complex.exp (Complex.I * (φ / 2)) := by rfl
@[simp] theorem rot_v (φ : ℝ) : (rot φ).v = 0 := by rfl

theorem rot_add (φ ψ : ℝ) : rot (φ + ψ) = rot φ * rot ψ := by
  ext
  · simp only [mul_u, rot_u, rot_v, zero_mul, add_zero, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp

@[simp]
theorem rot_zero : rot 0 = 1 := by ext <;> simp

theorem rot_neg (φ : ℝ) : rot (-φ) = (rot φ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rot_add, neg_add_cancel, rot_zero]

@[simp]
theorem rot_mobiusC (φ : ℝ) (z : ℂ) :
    (rot φ).mobiusC z = Complex.exp (Complex.I * φ) * z := by
  rw [mobiusC_def, rot_u, rot_v]
  simp only [add_zero, star_zero, zero_mul, zero_add]
  have hstar : star (Complex.exp (Complex.I * ((φ : ℂ) / 2))) =
      Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) := by
    rw [show Complex.I * ((φ : ℂ) / 2) = ((φ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [hstar, div_eq_mul_inv, ← Complex.exp_neg, neg_neg, mul_right_comm, ← Complex.exp_add]
  congr 2; ring

theorem coe_rot_smul_unitDisc (φ : ℝ) (z : Complex.UnitDisc) :
    ((rot φ • z : Complex.UnitDisc) : ℂ) = Complex.exp (Complex.I * φ) * (z : ℂ) := by
  rw [coe_smul_unitDisc, rot_mobiusC]

/-- Standard Cayley group isomorphism `SL(2, ℝ) ≃* SU(1,1)` induced by the Cayley coordinate
`z ↦ (z - I)/(z + I)` from `ℍ` to `𝔻`: for `A = !![a, b; c, d]`,
`u = ((a + d) + i(b - c)) / 2`, `v = ((a - d) - i(b + c)) / 2`. -/
def sl2RealEquivSU11 : SL(2, ℝ) ≃* SU11 where
  toFun A :=
    { u := ((A 0 0 + A 1 1 : ℝ) + Complex.I * (A 0 1 - A 1 0 : ℝ)) / 2
      v := ((A 0 0 - A 1 1 : ℝ) - Complex.I * (A 0 1 + A 1 0 : ℝ)) / 2
      norm_sq_sub := by
        have hdet := A.det_coe
        rw [Matrix.det_fin_two] at hdet
        have hre1 : (((A 0 0 + A 1 1 : ℝ) + Complex.I * (A 0 1 - A 1 0 : ℝ)) / 2).re =
            (A 0 0 + A 1 1) / 2 := by simp
        have him1 : (((A 0 0 + A 1 1 : ℝ) + Complex.I * (A 0 1 - A 1 0 : ℝ)) / 2).im =
            (A 0 1 - A 1 0) / 2 := by simp
        have hre2 : (((A 0 0 - A 1 1 : ℝ) - Complex.I * (A 0 1 + A 1 0 : ℝ)) / 2).re =
            (A 0 0 - A 1 1) / 2 := by simp
        have him2 : (((A 0 0 - A 1 1 : ℝ) - Complex.I * (A 0 1 + A 1 0 : ℝ)) / 2).im =
            -(A 0 1 + A 1 0) / 2 := by simp
        rw [Complex.normSq_apply, Complex.normSq_apply, hre1, him1, hre2, him2]
        linarith }
  invFun g :=
    ⟨!![g.u.re + g.v.re, g.u.im - g.v.im; -(g.u.im + g.v.im), g.u.re - g.v.re], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      have h := g.norm_sq_sub
      simp only [Complex.normSq_apply] at h
      linarith⟩
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  right_inv g := by
    ext
    · apply Complex.ext <;> simp; ring
    · apply Complex.ext <;> simp; ring
  map_mul' A B := by
    ext
    · apply Complex.ext
      · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · apply Complex.ext
      · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem coe_sl2RealEquivSU11_smul (A : SL(2, ℝ)) (z : ℍ) :
    (UpperHalfPlane.discCoordinate UpperHalfPlane.I
      (Matrix.SpecialLinearGroup.mapGL ℝ A • z) : ℂ) =
      (sl2RealEquivSU11 A).mobiusC (UpperHalfPlane.discCoordinate UpperHalfPlane.I z) := by
  have hAz : ((Matrix.SpecialLinearGroup.mapGL ℝ A • z : ℍ) : ℂ) =
      ((A 0 0 : ℝ) * (z : ℂ) + (A 0 1 : ℝ)) /
      ((A 1 0 : ℝ) * (z : ℂ) + (A 1 1 : ℝ)) := by
    rw [UpperHalfPlane.coe_smul]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hdenz : (A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
    intro h
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet
    rcases eq_or_ne (A 1 0) 0 with h10 | h10
    · rw [h10, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at h
      rw [h10, h, mul_zero, mul_zero, sub_self] at hdet
      norm_num at hdet
    · have him : ((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)).im = A 1 0 * z.im := by
        simp [Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]
      rw [h, Complex.zero_im] at him
      exact h10 ((mul_eq_zero.mp him.symm).resolve_right z.im_pos.ne')
  have hzI : (z : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [UpperHalfPlane.coe_im] at this
    linarith [z.im_pos]
  have hu : (sl2RealEquivSU11 A).u =
      ((A 0 0 + A 1 1 : ℝ) + Complex.I * (A 0 1 - A 1 0 : ℝ)) / 2 := by rfl
  have hv : (sl2RealEquivSU11 A).v =
      ((A 0 0 - A 1 1 : ℝ) - Complex.I * (A 0 1 + A 1 0 : ℝ)) / 2 := by rfl
  have hsu : star (sl2RealEquivSU11 A).u =
      ((A 0 0 + A 1 1 : ℝ) - Complex.I * (A 0 1 - A 1 0 : ℝ)) / 2 := by
    rw [hu, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
    ring
  have hsv : star (sl2RealEquivSU11 A).v =
      ((A 0 0 - A 1 1 : ℝ) + Complex.I * (A 0 1 + A 1 0 : ℝ)) / 2 := by
    rw [hv, Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
    ring
  have hnum_lhs : ((A 0 0 : ℂ) * z + A 0 1) / ((A 1 0 : ℂ) * z + A 1 1) - Complex.I =
      (((A 0 0 : ℂ) * z + A 0 1) - Complex.I * ((A 1 0 : ℂ) * z + A 1 1)) /
        ((A 1 0 : ℂ) * z + A 1 1) := by
    rw [div_sub' hdenz]
    ring
  have hden_lhs : ((A 0 0 : ℂ) * z + A 0 1) / ((A 1 0 : ℂ) * z + A 1 1) + Complex.I =
      (((A 0 0 : ℂ) * z + A 0 1) + Complex.I * ((A 1 0 : ℂ) * z + A 1 1)) /
        ((A 1 0 : ℂ) * z + A 1 1) := by
    rw [div_add' _ _ _ hdenz]
  have hnum_rhs : ((A 0 0 + A 1 1 : ℂ) + Complex.I * (A 0 1 - A 1 0)) / 2 *
        (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) +
      ((A 0 0 - A 1 1 : ℂ) - Complex.I * (A 0 1 + A 1 0)) / 2 =
      (((A 0 0 : ℂ) * z + A 0 1) - Complex.I * ((A 1 0 : ℂ) * z + A 1 1)) /
        ((z : ℂ) + Complex.I) := by
    rw [div_mul_div_comm, div_add_div _ _ (mul_ne_zero two_ne_zero hzI) two_ne_zero,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hzI) two_ne_zero) hzI]
    calc ((((A 0 0 : ℂ) + A 1 1 + Complex.I * (A 0 1 - A 1 0)) * ((z : ℂ) - Complex.I) * 2 +
            (2 * ((z : ℂ) + Complex.I)) * ((A 0 0 - A 1 1) - Complex.I * (A 0 1 + A 1 0)))) *
          ((z : ℂ) + Complex.I)
        = (4 * ((A 0 0 : ℂ) * z - Complex.I * A 1 1 -
            Complex.I ^ 2 * A 0 1 - Complex.I * A 1 0 * z)) * ((z : ℂ) + Complex.I) := by ring
      _ = (((A 0 0 : ℂ) * z + A 0 1) - Complex.I * ((A 1 0 : ℂ) * z + A 1 1)) *
            (2 * ((z : ℂ) + Complex.I) * 2) := by rw [Complex.I_sq]; ring
  have hden_rhs : ((A 0 0 - A 1 1 : ℂ) + Complex.I * (A 0 1 + A 1 0)) / 2 *
        (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) +
      ((A 0 0 + A 1 1 : ℂ) - Complex.I * (A 0 1 - A 1 0)) / 2 =
      (((A 0 0 : ℂ) * z + A 0 1) + Complex.I * ((A 1 0 : ℂ) * z + A 1 1)) /
        ((z : ℂ) + Complex.I) := by
    rw [div_mul_div_comm, div_add_div _ _ (mul_ne_zero two_ne_zero hzI) two_ne_zero,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hzI) two_ne_zero) hzI]
    calc ((((A 0 0 : ℂ) - A 1 1 + Complex.I * (A 0 1 + A 1 0)) * ((z : ℂ) - Complex.I) * 2 +
            (2 * ((z : ℂ) + Complex.I)) * ((A 0 0 + A 1 1) - Complex.I * (A 0 1 - A 1 0)))) *
          ((z : ℂ) + Complex.I)
        = (4 * ((A 0 0 : ℂ) * z + Complex.I * A 1 1 -
            Complex.I ^ 2 * A 0 1 + Complex.I * A 1 0 * z)) * ((z : ℂ) + Complex.I) := by ring
      _ = (((A 0 0 : ℂ) * z + A 0 1) + Complex.I * ((A 1 0 : ℂ) * z + A 1 1)) *
            (2 * ((z : ℂ) + Complex.I) * 2) := by rw [Complex.I_sq]; ring
  rw [UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I, sub_neg_eq_add,
    hAz, hnum_lhs, hden_lhs, div_div_div_cancel_right₀ hdenz]
  rw [mobiusC_def, UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I,
    sub_neg_eq_add, hsu, hsv, hu, hv]
  push_cast
  rw [hnum_rhs, hden_rhs, div_div_div_cancel_right₀ hzI]

@[simp]
theorem coe_sl2RealEquivSU11_symm_mobiusC (g : SU11) (z : ℍ) :
    (UpperHalfPlane.discCoordinate UpperHalfPlane.I
      (Matrix.SpecialLinearGroup.mapGL ℝ (sl2RealEquivSU11.symm g) • z) : ℂ) =
      g.mobiusC (UpperHalfPlane.discCoordinate UpperHalfPlane.I z) := by
  have h := coe_sl2RealEquivSU11_smul (sl2RealEquivSU11.symm g) z
  simpa using h

theorem trace_sl2RealEquivSU11 (A : SL(2, ℝ)) :
    (sl2RealEquivSU11 A).trace = (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [trace_def, Matrix.trace_fin_two]
  have hu : (sl2RealEquivSU11 A).u.re = (A 0 0 + A 1 1) / 2 := by
    change (((A 0 0 + A 1 1 : ℝ) + Complex.I * (A 0 1 - A 1 0 : ℝ)) / 2).re = _
    simp
  rw [hu]
  ring

theorem isometry_poincareDisc (g : SU11) :
    Isometry (fun z : TauCeti.PoincareDisc ↦ g • z) := by
  refine TauCeti.PoincareDisc.isometry_of_hyperbolicDist_eq fun z w ↦ ?_
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]
  congr 1
  simp only [coe_smul_unitDisc, TauCeti.pseudoHyperbolicExpr_def, mobiusC_def]
  have hdz : star g.v * (z : ℂ) + star g.u ≠ 0 :=
    g.denom_ne_zero_of_norm_le_one z.norm_lt_one.le
  have hdw : star g.v * (w : ℂ) + star g.u ≠ 0 :=
    g.denom_ne_zero_of_norm_le_one w.norm_lt_one.le
  have hden_zw : 1 - starRingEnd ℂ (w : ℂ) * (z : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc z w
  have hns : g.u * star g.u - g.v * star g.v = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
    exact_mod_cast g.norm_sq_sub
  have hnum : (g.u * z + g.v) / (star g.v * z + star g.u) -
      (g.u * w + g.v) / (star g.v * w + star g.u) =
      ((z : ℂ) - w) / ((star g.v * z + star g.u) * (star g.v * w + star g.u)) := by
    rw [div_sub_div _ _ hdz hdw]
    congr 1
    linear_combination ((z : ℂ) - w) * hns
  have hdw_star : starRingEnd ℂ (star g.v * (w : ℂ) + star g.u) ≠ 0 :=
    star_ne_zero.mpr hdw
  have hden : 1 - starRingEnd ℂ ((g.u * w + g.v) / (star g.v * w + star g.u)) *
      ((g.u * z + g.v) / (star g.v * z + star g.u)) =
      (1 - starRingEnd ℂ (w : ℂ) * z) /
        ((star g.v * z + star g.u) * starRingEnd ℂ (star g.v * w + star g.u)) := by
    rw [map_div₀, div_mul_div_comm, one_sub_div (mul_ne_zero hdw_star hdz)]
    have hnum_eq : starRingEnd ℂ (star g.v * (w : ℂ) + star g.u) * (star g.v * (z : ℂ) + star g.u) -
        starRingEnd ℂ (g.u * (w : ℂ) + g.v) * (g.u * (z : ℂ) + g.v) =
        1 - starRingEnd ℂ (w : ℂ) * (z : ℂ) := by
      simp only [map_add, map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have hns' : g.u * starRingEnd ℂ g.u - g.v * starRingEnd ℂ g.v = 1 := hns
      linear_combination (1 - starRingEnd ℂ (w : ℂ) * (z : ℂ)) * hns'
    rw [hnum_eq, mul_comm (starRingEnd ℂ (star g.v * (w : ℂ) + star g.u))]
  have hquot : ((g.u * z + g.v) / (star g.v * z + star g.u) -
      (g.u * w + g.v) / (star g.v * w + star g.u)) /
      (1 - starRingEnd ℂ ((g.u * w + g.v) / (star g.v * w + star g.u)) *
        ((g.u * z + g.v) / (star g.v * z + star g.u))) =
      (((z : ℂ) - w) / (1 - starRingEnd ℂ (w : ℂ) * z)) *
        (starRingEnd ℂ (star g.v * w + star g.u) / (star g.v * w + star g.u)) := by
    rw [hnum, hden, div_div_div_eq, ← mul_div_mul_comm]
    refine (div_eq_div_iff ?_ ?_).mpr ?_
    · exact mul_ne_zero (mul_ne_zero hdz hdw) hden_zw
    · exact mul_ne_zero hden_zw hdw
    · ring
  rw [hquot, norm_mul, norm_div, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hdw), mul_one]

end SU11

/-- Intended-domain witness: the regular octagon parameters `(2^(-1/4), π/4) ∈ 𝒜`
(`RieSurfKin.tex`, line 169). -/
def regAdmissibleParam : AdmissibleParam where
  a := aReg
  α := alphaReg
  mem := by
    rw [mem_admissibleSet_iff, alphaReg_def, tildeAlpha_pi_div_four, Real.cos_zero, mul_one]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have ha4 : aReg ^ 4 = (2 : ℝ)⁻¹ := by
      rw [aReg_def, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      norm_num
    have ha_pos : 0 < aReg := Real.rpow_pos_of_pos h2pos _
    have hs4 : ((Real.sqrt 2)⁻¹) ^ 4 = (4 : ℝ)⁻¹ := by
      rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h2pos.le]
      norm_num
    have ha_gt : (Real.sqrt 2)⁻¹ < aReg := by
      by_contra hle
      push Not at hle
      have hpow : aReg ^ 4 ≤ ((Real.sqrt 2)⁻¹) ^ 4 :=
        pow_le_pow_left₀ ha_pos.le hle 4
      rw [ha4, hs4] at hpow
      norm_num at hpow
    have ha_lt : aReg < 1 := by
      by_contra hge
      push Not at hge
      have hpow : (1 : ℝ) ^ 4 ≤ aReg ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      rw [one_pow, ha4] at hpow
      norm_num at hpow
    exact ⟨by linarith, by linarith, ha_gt, ha_lt⟩

end SU11Group

end Papers.arxiv_1608_05340
