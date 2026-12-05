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

public import Papers.arxiv_1608_05340.OctagonAngles
public import Papers.arxiv_1608_05340.WeilPetersson
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Identification
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Presentation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Side.Presentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.LocalTiling
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Tessellation
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Vertex.Orbit
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Vertex.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.GroupTheory.Presentation.Tietze
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.Topology.Algebra.GroupAction.LocalTiling

/-!
# Fuchsian Group, Poincaré Polygon Presentation, and Closed Geodesic Traces

Constructs the side-pairing generators `g₀, g₁, g₂, g₃ ∈ SU(1, 1)` and `PSL(2, ℝ)` for
`octagonH p`, proves the single eightfold relator, applies the Poincaré polygon theorem in
`TauCeti` to obtain the tessellation of `ℍ`, free action, genus-two quotient surface, and
one-relator group presentation, computes exact traces and hyperbolic axes for `ℓ₁, ℓ₂, ℓ₃`, and
defines marking equivalence. Verified under standard Lean axioms.

## Main declarations

* `normFactor`, `g0`, `g1`, `g2`, `g3`, `inv_eq_rot_pi_conj`, `fuchsianRelator`: explicit
  `SU(1, 1)` generators, `π`-rotation inversion law, and eightfold relator
  (`RieSurfKin.tex:193-235`).
* `su11ToPSL`, `genPSL`, `sidePairing`: projective side pairing of `(octagonH p).toConvexPolygon`.
* `fuchsianGroup`, `locallyFinite_fuchsianGroup`, `disjoint_interior_fuchsianGroup`,
  `iUnion_smul_octagonH_eq_univ`, `fuchsianPresentationEquivGroup`, `carrierQuotientHomeomorph`,
  `stabilizer_fuchsianGroup_eq_bot`, `eulerChar_quotient_surface`: Poincaré polygon theorem,
  torsion-freeness, genus-2 Euler characteristic, and one-relator presentation.
* `closedGeodesic1`, `closedGeodesic2`, `closedGeodesic3`, `two_mul_cosh_half_fnLength12`,
  `two_mul_cosh_half_fnLength3`, `su11ToPSL_closedGeodesic3_eq_dilation`, `MarkingEquiv`:
  closed-geodesic traces, Fenchel–Nielsen axis displacements, and marking equivalence invariants
  (`RieSurfKin.tex:237-270`).

## Source correspondence

* `RieSurfKin.tex:186-196`: side identifications, single relator (eq. (6)), and quotient
  surface `𝔻/Γ`.
* `RieSurfKin.tex:198-235`: explicit matrices `g₀, g₁` (eqs. (7)–(8)), rotations `g₂, g₃`,
  and `π`-inversion (eq. (9)).
* `RieSurfKin.tex:237-247`: marking equivalence and genus-two surface `𝒮`.
* `RieSurfKin.tex:258-270`: closed geodesic lengths `ℓ₁, ℓ₂, ℓ₃` from `g₀ g₁⁻¹, g₂ g₃⁻¹`, and
  `g₀ g₁⁻¹ g₂ g₃⁻¹`.

## Formalization notes

None in `RieSurfKin.tex:183-270`.
-/

public section

noncomputable section

open Complex Matrix Real Set
open TauCeti.UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Pointwise

namespace Papers.arxiv_1608_05340

open UpperHalfPlane

/-! ### 1. Side-Pairing Generators `g₀, g₁, g₂, g₃` in `SU(1, 1)` and `PSL(2, ℝ)` -/

section Generators

/-- Normalization factor `N(a, α̃) = -cos α̃ / √((1 - a²)(2 a² cos² α̃ - 1))`
(`RieSurfKin.tex:218`). -/
def normFactor (a α : ℝ) : ℝ :=
  -Real.cos (tildeAlpha α) /
    Real.sqrt ((1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1))

theorem normFactor_def (a α : ℝ) :
    normFactor a α =
      -Real.cos (tildeAlpha α) /
        Real.sqrt ((1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1)) := by rfl

private lemma one_sub_a_sq_pos (p : AdmissibleParam) : 0 < 1 - p.a ^ 2 := by
  nlinarith [p.a_pos, p.a_lt_one]

private lemma normFactor_radicand_pos (p : AdmissibleParam) :
    0 < (1 - p.a ^ 2) * (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) :=
  mul_pos (one_sub_a_sq_pos p) p.two_mul_a_sq_mul_cos_sq_sub_one_pos

theorem normFactor_neg (p : AdmissibleParam) : normFactor p.a p.α < 0 := by
  rw [normFactor_def, ← AdmissibleParam.αt_def]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos p.cos_αt_pos)
    (Real.sqrt_pos.mpr (normFactor_radicand_pos p))

theorem normFactor_ne_zero (p : AdmissibleParam) : normFactor p.a p.α ≠ 0 :=
  (normFactor_neg p).ne

theorem normFactor_sq (p : AdmissibleParam) :
    normFactor p.a p.α ^ 2 =
      Real.cos p.αt ^ 2 / ((1 - p.a ^ 2) * (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1)) := by
  rw [normFactor_def, ← AdmissibleParam.αt_def, div_pow, neg_sq,
    Real.sq_sqrt (normFactor_radicand_pos p).le]

private lemma normSq_ofReal_add_I_mul_ofReal (x y : ℝ) :
    Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero,
    one_mul, zero_add]
  ring

private lemma cos_sq_mul_signed_denom (p : AdmissibleParam) {s : ℝ} (hs : s ^ 2 = 1) :
    Real.cos p.αt ^ 2 *
        (p.a ^ 2 * (1 + s * Real.tan p.αt) ^ 2 -
          ((p.a ^ 2 + s * Real.tan p.αt) ^ 2 + (1 - p.a ^ 2) ^ 2)) =
      (1 - p.a ^ 2) * (2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1) := by
  have hc : Real.cos p.αt ≠ 0 := p.cos_αt_pos.ne'
  have htrig := Real.sin_sq_add_cos_sq p.αt
  rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
  linear_combination (p.a ^ 2 - 1) * htrig - Real.sin p.αt ^ 2 * (1 - p.a ^ 2) * hs

private lemma normFactor_sq_mul_g0_g1_cancel (p : AdmissibleParam) :
    normFactor p.a p.α ^ 2 * (2 * p.a ^ 2 - 1 - Real.tan p.αt ^ 2) = (1 - p.a ^ 2)⁻¹ := by
  have hc : Real.cos p.αt ≠ 0 := p.cos_αt_pos.ne'
  have h1a : 1 - p.a ^ 2 ≠ 0 := (one_sub_a_sq_pos p).ne'
  have hΔ : 2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1 ≠ 0 :=
    p.two_mul_a_sq_mul_cos_sq_sub_one_pos.ne'
  have hnum : Real.cos p.αt ^ 2 * (2 * p.a ^ 2 - 1 - Real.tan p.αt ^ 2) =
      2 * p.a ^ 2 * Real.cos p.αt ^ 2 - 1 := by
    have htrig := Real.sin_sq_add_cos_sq p.αt
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; linarith
  rw [normFactor_sq, div_mul_eq_mul_div, hnum]; field_simp [h1a, hΔ]

private lemma normFactor_sq_mul_cancel_complex (p : AdmissibleParam) :
    (normFactor p.a p.α : ℂ) ^ 2 *
        (2 * (p.a : ℂ) ^ 2 - 1 - (Real.tan p.αt : ℂ) ^ 2) =
      (1 - (p.a : ℂ) ^ 2)⁻¹ := by
  have h : ((normFactor p.a p.α ^ 2 * (2 * p.a ^ 2 - 1 - Real.tan p.αt ^ 2) : ℝ) : ℂ) =
      ((1 - p.a ^ 2)⁻¹ : ℝ) := by rw [normFactor_sq_mul_g0_g1_cancel]
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_inv] using h

/-- Side-pairing generator `g₀ ∈ SU(1, 1)` mapping side `s₄` onto `s₀` (`RieSurfKin.tex:201`). -/
def g0 (p : AdmissibleParam) : SU11 where
  u := ((normFactor p.a p.α * p.a * (1 - Real.tan p.αt) : ℝ) : ℂ)
  v := (normFactor p.a p.α : ℂ) *
    (((p.a ^ 2 - Real.tan p.αt : ℝ) : ℂ) + Complex.I * ((1 - p.a ^ 2 : ℝ) : ℂ))
  norm_sq_sub := by
    rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_ofReal,
      normSq_ofReal_add_I_mul_ofReal]
    simp only [← sq]
    rw [show (normFactor p.a p.α * p.a * (1 - Real.tan p.αt)) ^ 2 -
          normFactor p.a p.α ^ 2 * ((p.a ^ 2 - Real.tan p.αt) ^ 2 + (1 - p.a ^ 2) ^ 2) =
        normFactor p.a p.α ^ 2 * (p.a ^ 2 * (1 + (-1 : ℝ) * Real.tan p.αt) ^ 2 -
          ((p.a ^ 2 + (-1 : ℝ) * Real.tan p.αt) ^ 2 + (1 - p.a ^ 2) ^ 2)) by ring,
      normFactor_sq, div_mul_eq_mul_div, cos_sq_mul_signed_denom p (s := -1) (by norm_num),
      div_self (normFactor_radicand_pos p).ne']

@[simp] theorem g0_u (p : AdmissibleParam) :
    (g0 p).u = ((normFactor p.a p.α * p.a * (1 - Real.tan p.αt) : ℝ) : ℂ) := by rfl

@[simp] theorem g0_v (p : AdmissibleParam) :
    (g0 p).v = (normFactor p.a p.α : ℂ) *
      (((p.a ^ 2 - Real.tan p.αt : ℝ) : ℂ) + Complex.I * ((1 - p.a ^ 2 : ℝ) : ℂ)) := by rfl

theorem g0_u_im (p : AdmissibleParam) : (g0 p).u.im = 0 := by simp

/-- Side-pairing generator `g₁ ∈ SU(1, 1)` mapping side `s₅` onto `s₁` (`RieSurfKin.tex:207`). -/
def g1 (p : AdmissibleParam) : SU11 where
  u := ((normFactor p.a p.α * p.a * (1 + Real.tan p.αt) : ℝ) : ℂ)
  v := (normFactor p.a p.α : ℂ) *
    (((1 - p.a ^ 2 : ℝ) : ℂ) + Complex.I * ((p.a ^ 2 + Real.tan p.αt : ℝ) : ℂ))
  norm_sq_sub := by
    rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_ofReal,
      normSq_ofReal_add_I_mul_ofReal]
    simp only [← sq]
    rw [show (normFactor p.a p.α * p.a * (1 + Real.tan p.αt)) ^ 2 -
          normFactor p.a p.α ^ 2 * ((1 - p.a ^ 2) ^ 2 + (p.a ^ 2 + Real.tan p.αt) ^ 2) =
        normFactor p.a p.α ^ 2 * (p.a ^ 2 * (1 + (1 : ℝ) * Real.tan p.αt) ^ 2 -
          ((p.a ^ 2 + (1 : ℝ) * Real.tan p.αt) ^ 2 + (1 - p.a ^ 2) ^ 2)) by ring,
      normFactor_sq, div_mul_eq_mul_div, cos_sq_mul_signed_denom p (s := 1) (by norm_num),
      div_self (normFactor_radicand_pos p).ne']

@[simp] theorem g1_u (p : AdmissibleParam) :
    (g1 p).u = ((normFactor p.a p.α * p.a * (1 + Real.tan p.αt) : ℝ) : ℂ) := by rfl

@[simp] theorem g1_v (p : AdmissibleParam) :
    (g1 p).v = (normFactor p.a p.α : ℂ) *
      (((1 - p.a ^ 2 : ℝ) : ℂ) + Complex.I * ((p.a ^ 2 + Real.tan p.αt : ℝ) : ℂ)) := by rfl

theorem g1_u_im (p : AdmissibleParam) : (g1 p).u.im = 0 := by simp

/-- Conjugation by `SU11.rot φ` preserves the diagonal entry `g.u`. -/
theorem rot_conj_u (φ : ℝ) (g : SU11) : (SU11.rot φ * g * (SU11.rot φ)⁻¹).u = g.u := by
  rw [← SU11.rot_neg]
  simp only [SU11.mul_u, SU11.mul_v, SU11.rot_u, SU11.rot_v, star_zero, zero_mul, add_zero,
    mul_zero]
  rw [mul_right_comm, ← Complex.exp_add,
    show Complex.I * ((φ : ℂ) / 2) + Complex.I * ((-φ : ℝ) / 2) = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

/-- Conjugation by `SU11.rot φ` multiplies the off-diagonal entry `g.v` by `exp(i φ)`. -/
theorem rot_conj_v (φ : ℝ) (g : SU11) :
    (SU11.rot φ * g * (SU11.rot φ)⁻¹).v = Complex.exp (Complex.I * (φ : ℂ)) * g.v := by
  rw [← SU11.rot_neg]
  simp only [SU11.mul_u, SU11.mul_v, SU11.rot_u, SU11.rot_v, zero_mul, add_zero, mul_zero]
  have hstar : star (Complex.exp (Complex.I * ((-φ : ℝ) / 2))) =
      Complex.exp (Complex.I * ((φ : ℂ) / 2)) := by
    rw [show Complex.I * ((-φ : ℝ) / 2 : ℂ) = ((-φ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [hstar, mul_assoc, mul_comm g.v, ← mul_assoc, ← Complex.exp_add,
    show Complex.I * ((φ : ℂ) / 2) + Complex.I * ((φ : ℂ) / 2) = Complex.I * (φ : ℂ) by ring,
    zero_add]

/-- `π`-rotation inversion law `g⁻¹ = R_π g R_π⁻¹` for elements with real diagonal (`u.im = 0`)
(`RieSurfKin.tex:225`). -/
theorem inv_eq_rot_pi_conj {g : SU11} (hu : g.u.im = 0) :
    g⁻¹ = SU11.rot Real.pi * g * (SU11.rot Real.pi)⁻¹ := by
  ext
  · rw [SU11.inv_u, rot_conj_u, Complex.star_def, Complex.conj_eq_iff_im.mpr hu]
  · rw [SU11.inv_v, rot_conj_v, mul_comm Complex.I, Complex.exp_pi_mul_I, neg_one_mul]

/-- Side-pairing generator `g₂ = R_{π/2} g₀ R_{π/2}⁻¹` mapping `s₆` onto `s₂`
(`RieSurfKin.tex:224`). -/
def g2 (p : AdmissibleParam) : SU11 :=
  SU11.rot (Real.pi / 2) * g0 p * (SU11.rot (Real.pi / 2))⁻¹

theorem g2_def (p : AdmissibleParam) :
    g2 p = SU11.rot (Real.pi / 2) * g0 p * (SU11.rot (Real.pi / 2))⁻¹ := by rfl

@[simp] theorem g2_u (p : AdmissibleParam) : (g2 p).u = (g0 p).u := by rw [g2_def, rot_conj_u]

@[simp] theorem g2_v (p : AdmissibleParam) : (g2 p).v = Complex.I * (g0 p).v := by
  rw [g2_def, rot_conj_v, show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

theorem g2_u_im (p : AdmissibleParam) : (g2 p).u.im = 0 := by simp

/-- Side-pairing generator `g₃ = R_{π/2} g₁ R_{π/2}⁻¹` mapping `s₇` onto `s₃`
(`RieSurfKin.tex:224`). -/
def g3 (p : AdmissibleParam) : SU11 :=
  SU11.rot (Real.pi / 2) * g1 p * (SU11.rot (Real.pi / 2))⁻¹

theorem g3_def (p : AdmissibleParam) :
    g3 p = SU11.rot (Real.pi / 2) * g1 p * (SU11.rot (Real.pi / 2))⁻¹ := by rfl

@[simp] theorem g3_u (p : AdmissibleParam) : (g3 p).u = (g1 p).u := by rw [g3_def, rot_conj_u]

@[simp] theorem g3_v (p : AdmissibleParam) : (g3 p).v = Complex.I * (g1 p).v := by
  rw [g3_def, rot_conj_v, show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

theorem g3_u_im (p : AdmissibleParam) : (g3 p).u.im = 0 := by simp

theorem g0_inv_eq_rot_pi_conj (p : AdmissibleParam) :
    (g0 p)⁻¹ = SU11.rot Real.pi * g0 p * (SU11.rot Real.pi)⁻¹ := inv_eq_rot_pi_conj (g0_u_im p)

theorem g1_inv_eq_rot_pi_conj (p : AdmissibleParam) :
    (g1 p)⁻¹ = SU11.rot Real.pi * g1 p * (SU11.rot Real.pi)⁻¹ := inv_eq_rot_pi_conj (g1_u_im p)

theorem g2_inv_eq_rot_pi_conj (p : AdmissibleParam) :
    (g2 p)⁻¹ = SU11.rot Real.pi * g2 p * (SU11.rot Real.pi)⁻¹ := inv_eq_rot_pi_conj (g2_u_im p)

theorem g3_inv_eq_rot_pi_conj (p : AdmissibleParam) :
    (g3 p)⁻¹ = SU11.rot Real.pi * g3 p * (SU11.rot Real.pi)⁻¹ := inv_eq_rot_pi_conj (g3_u_im p)

/-- The four `SU(1, 1)` side-pairing generators indexed by `Fin 4`. -/
def genSU11 (p : AdmissibleParam) : Fin 4 → SU11 := ![g0 p, g1 p, g2 p, g3 p]

theorem genSU11_def (p : AdmissibleParam) : genSU11 p = ![g0 p, g1 p, g2 p, g3 p] := by rfl
@[simp] theorem genSU11_zero (p : AdmissibleParam) : genSU11 p 0 = g0 p := by rfl
@[simp] theorem genSU11_one (p : AdmissibleParam) : genSU11 p 1 = g1 p := by rfl
@[simp] theorem genSU11_two (p : AdmissibleParam) : genSU11 p 2 = g2 p := by rfl
@[simp] theorem genSU11_three (p : AdmissibleParam) : genSU11 p 3 = g3 p := by rfl

/-- Projective Cayley isomorphism `SU(1, 1) →* PSL(2, ℝ)` induced by `sl2RealEquivSU11.symm`. -/
def su11ToPSL : SU11 →* PSL(2, ℝ) :=
  (QuotientGroup.mk' _).comp SU11.sl2RealEquivSU11.symm.toMonoidHom

theorem su11ToPSL_def :
    su11ToPSL = (QuotientGroup.mk' _).comp SU11.sl2RealEquivSU11.symm.toMonoidHom := by rfl

theorem su11ToPSL_apply (g : SU11) :
    su11ToPSL g = (↑(SU11.sl2RealEquivSU11.symm g) : PSL(2, ℝ)) := by rfl

/-- The four side-pairing generators in `PSL(2, ℝ)`. -/
def genPSL (p : AdmissibleParam) (k : Fin 4) : PSL(2, ℝ) := su11ToPSL (genSU11 p k)

theorem genPSL_def (p : AdmissibleParam) (k : Fin 4) :
    genPSL p k = su11ToPSL (genSU11 p k) := by rfl

@[simp] theorem genPSL_zero (p : AdmissibleParam) : genPSL p 0 = su11ToPSL (g0 p) := by rfl
@[simp] theorem genPSL_one (p : AdmissibleParam) : genPSL p 1 = su11ToPSL (g1 p) := by rfl
@[simp] theorem genPSL_two (p : AdmissibleParam) : genPSL p 2 = su11ToPSL (g2 p) := by rfl
@[simp] theorem genPSL_three (p : AdmissibleParam) : genPSL p 3 = su11ToPSL (g3 p) := by rfl

end Generators

/-! ### 2. Closed Geodesic Words, Exact Traces, and the Single Relator -/

section ClosedGeodesicsAndRelator

/-- First closed geodesic element `g₀ g₁⁻¹ ∈ SU(1, 1)` (`RieSurfKin.tex:266`). -/
def closedGeodesic1 (p : AdmissibleParam) : SU11 := g0 p * (g1 p)⁻¹

theorem closedGeodesic1_def (p : AdmissibleParam) :
    closedGeodesic1 p = g0 p * (g1 p)⁻¹ := by rfl

/-- Second closed geodesic element `g₂ g₃⁻¹ ∈ SU(1, 1)` (`RieSurfKin.tex:266`). -/
def closedGeodesic2 (p : AdmissibleParam) : SU11 := g2 p * (g3 p)⁻¹

theorem closedGeodesic2_def (p : AdmissibleParam) :
    closedGeodesic2 p = g2 p * (g3 p)⁻¹ := by rfl

/-- Third closed geodesic element `g₀ g₁⁻¹ g₂ g₃⁻¹ ∈ SU(1, 1)` (`RieSurfKin.tex:267`). -/
def closedGeodesic3 (p : AdmissibleParam) : SU11 := g0 p * (g1 p)⁻¹ * g2 p * (g3 p)⁻¹

theorem closedGeodesic3_def (p : AdmissibleParam) :
    closedGeodesic3 p = g0 p * (g1 p)⁻¹ * g2 p * (g3 p)⁻¹ := by rfl

theorem closedGeodesic3_eq_mul (p : AdmissibleParam) :
    closedGeodesic3 p = closedGeodesic1 p * closedGeodesic2 p := by
  rw [closedGeodesic3_def, closedGeodesic1_def, closedGeodesic2_def, mul_assoc]

theorem closedGeodesic2_eq_rot_conj (p : AdmissibleParam) :
    closedGeodesic2 p =
      SU11.rot (Real.pi / 2) * closedGeodesic1 p * (SU11.rot (Real.pi / 2))⁻¹ := by
  rw [closedGeodesic2_def, closedGeodesic1_def, g2_def, g3_def]; group

@[simp]
theorem closedGeodesic1_u (p : AdmissibleParam) :
    (closedGeodesic1 p).u = (((p.a ^ 2 : ℝ) : ℂ) + Complex.I) / ((1 - p.a ^ 2 : ℝ) : ℂ) := by
  rw [closedGeodesic1_def, SU11.mul_u, SU11.inv_u, SU11.inv_v, g0_u, g0_v, g1_u, g1_v]
  simp only [star_neg, star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]
  set tC : ℂ := (Real.tan p.αt : ℂ)
  set NC : ℂ := (normFactor p.a p.α : ℂ)
  set aC : ℂ := (p.a : ℂ)
  rw [show (NC * aC * (1 - tC)) * (NC * aC * (1 + tC)) +
      NC * ((aC ^ 2 - tC) + Complex.I * (1 - aC ^ 2)) *
        -((1 - aC ^ 2 + (aC ^ 2 + tC) * -Complex.I) * NC) =
      (NC ^ 2 * (2 * aC ^ 2 - 1 - tC ^ 2)) * (aC ^ 2 + Complex.I) by
      ring_nf; rw [Complex.I_sq]; ring,
    normFactor_sq_mul_cancel_complex p, inv_mul_eq_div]

@[simp]
theorem closedGeodesic1_v (p : AdmissibleParam) :
    (closedGeodesic1 p).v = (p.a : ℂ) * (1 - Complex.I) / ((1 - p.a ^ 2 : ℝ) : ℂ) := by
  rw [closedGeodesic1_def, SU11.mul_v, SU11.inv_u, SU11.inv_v, g0_u, g0_v, g1_u, g1_v]
  simp only [Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]
  set tC : ℂ := (Real.tan p.αt : ℂ)
  set NC : ℂ := (normFactor p.a p.α : ℂ)
  set aC : ℂ := (p.a : ℂ)
  rw [show (NC * aC * (1 - tC)) * -(NC * ((1 - aC ^ 2) + Complex.I * (aC ^ 2 + tC))) +
      NC * ((aC ^ 2 - tC) + Complex.I * (1 - aC ^ 2)) * (NC * aC * (1 + tC)) =
      (NC ^ 2 * (2 * aC ^ 2 - 1 - tC ^ 2)) * (aC * (1 - Complex.I)) by ring,
    normFactor_sq_mul_cancel_complex p, inv_mul_eq_div]

@[simp]
theorem closedGeodesic2_u (p : AdmissibleParam) :
    (closedGeodesic2 p).u = (((p.a ^ 2 : ℝ) : ℂ) + Complex.I) / ((1 - p.a ^ 2 : ℝ) : ℂ) := by
  rw [closedGeodesic2_eq_rot_conj, rot_conj_u, closedGeodesic1_u]

@[simp]
theorem closedGeodesic2_v (p : AdmissibleParam) :
    (closedGeodesic2 p).v = (p.a : ℂ) * (1 + Complex.I) / ((1 - p.a ^ 2 : ℝ) : ℂ) := by
  rw [closedGeodesic2_eq_rot_conj, rot_conj_v,
    show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm],
    Complex.exp_pi_div_two_mul_I, closedGeodesic1_v, mul_div_assoc']
  congr 1; ring_nf; rw [Complex.I_sq]; ring

@[simp]
theorem closedGeodesic3_u (p : AdmissibleParam) :
    (closedGeodesic3 p).u = -(((1 + p.a ^ 2) / (1 - p.a ^ 2) : ℝ) : ℂ) := by
  rw [closedGeodesic3_eq_mul, SU11.mul_u, closedGeodesic1_u, closedGeodesic2_u,
    closedGeodesic1_v, closedGeodesic2_v]
  have h1a : 1 - (p.a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (one_sub_a_sq_pos p).ne'
  simp only [Complex.star_def, map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast; field_simp [h1a]; ring_nf; rw [Complex.I_sq]; ring

@[simp]
theorem closedGeodesic3_v (p : AdmissibleParam) :
    (closedGeodesic3 p).v = -(((2 * p.a) / (1 - p.a ^ 2) : ℝ) : ℂ) := by
  rw [closedGeodesic3_eq_mul, SU11.mul_v, closedGeodesic1_u, closedGeodesic2_u,
    closedGeodesic1_v, closedGeodesic2_v]
  have h1a : 1 - (p.a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (one_sub_a_sq_pos p).ne'
  simp only [Complex.star_def, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast; field_simp [h1a]; ring_nf; rw [Complex.I_sq]; ring

theorem closedGeodesic3_u_im (p : AdmissibleParam) : (closedGeodesic3 p).u.im = 0 := by
  rw [closedGeodesic3_u, Complex.neg_im, Complex.ofReal_im, neg_zero]

theorem closedGeodesic1_trace (p : AdmissibleParam) :
    (closedGeodesic1 p).trace = 2 * p.a ^ 2 / (1 - p.a ^ 2) := by
  rw [SU11.trace_def, closedGeodesic1_u, Complex.div_ofReal_re, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, add_zero]; ring

theorem closedGeodesic2_trace (p : AdmissibleParam) :
    (closedGeodesic2 p).trace = 2 * p.a ^ 2 / (1 - p.a ^ 2) := by
  rw [SU11.trace_def, closedGeodesic2_u, Complex.div_ofReal_re, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, add_zero]; ring

theorem closedGeodesic3_trace (p : AdmissibleParam) :
    (closedGeodesic3 p).trace = -2 * (1 + p.a ^ 2) / (1 - p.a ^ 2) := by
  rw [SU11.trace_def, closedGeodesic3_u, Complex.neg_re, Complex.ofReal_re]; ring

/-- The single eightfold relator `g₀ g₁⁻¹ g₂ g₃⁻¹ g₀⁻¹ g₁ g₂⁻¹ g₃ = 1` in `SU(1, 1)`
(`RieSurfKin.tex:193`). -/
theorem fuchsianRelator (p : AdmissibleParam) :
    g0 p * (g1 p)⁻¹ * g2 p * (g3 p)⁻¹ * (g0 p)⁻¹ * g1 p * (g2 p)⁻¹ * g3 p = 1 := by
  have hg1 : g1 p = SU11.rot Real.pi * (g1 p)⁻¹ * (SU11.rot Real.pi)⁻¹ := by
    simpa using inv_eq_rot_pi_conj (by simp [SU11.inv_u, g1_u] : ((g1 p)⁻¹).u.im = 0)
  have hg3 : g3 p = SU11.rot Real.pi * (g3 p)⁻¹ * (SU11.rot Real.pi)⁻¹ := by
    simpa using inv_eq_rot_pi_conj (by simp [SU11.inv_u, g3_u] : ((g3 p)⁻¹).u.im = 0)
  have hconj : (g0 p)⁻¹ * g1 p * (g2 p)⁻¹ * g3 p =
      SU11.rot Real.pi * closedGeodesic3 p * (SU11.rot Real.pi)⁻¹ := by
    rw [closedGeodesic3_def]
    conv_lhs => rw [g0_inv_eq_rot_pi_conj, hg1, g2_inv_eq_rot_pi_conj, hg3]
    group
  calc g0 p * (g1 p)⁻¹ * g2 p * (g3 p)⁻¹ * (g0 p)⁻¹ * g1 p * (g2 p)⁻¹ * g3 p
      = closedGeodesic3 p * ((g0 p)⁻¹ * g1 p * (g2 p)⁻¹ * g3 p) := by
          rw [closedGeodesic3_def]; group
    _ = closedGeodesic3 p * (SU11.rot Real.pi * closedGeodesic3 p * (SU11.rot Real.pi)⁻¹) := by
          rw [hconj]
    _ = closedGeodesic3 p * (closedGeodesic3 p)⁻¹ := by
          rw [← inv_eq_rot_pi_conj (closedGeodesic3_u_im p)]
    _ = 1 := mul_inv_cancel _

/-- The single eightfold relator in `PSL(2, ℝ)` (`RieSurfKin.tex:193`). -/
theorem fuchsianRelator_psl (p : AdmissibleParam) :
    genPSL p 0 * (genPSL p 1)⁻¹ * genPSL p 2 * (genPSL p 3)⁻¹ *
      (genPSL p 0)⁻¹ * genPSL p 1 * (genPSL p 2)⁻¹ * genPSL p 3 = 1 := by
  simp only [genPSL_zero, genPSL_one, genPSL_two, genPSL_three,
    ← map_inv, ← map_mul, fuchsianRelator, map_one]

end ClosedGeodesicsAndRelator

/-! ### 3. Vertex Action and Side Pairing of `octagonH p` -/

section SidePairingSection

private lemma coe_V_zero (p : AdmissibleParam) : (V p 0 : ℂ) = (p.a : ℂ) := by
  rw [coe_V_eq_I_pow]; simp

private lemma coe_V_four (p : AdmissibleParam) : (V p 4 : ℂ) = -(p.a : ℂ) := by
  rw [coe_V_eq_I_pow]
  change (if (4 : ℕ) % 2 = 0 then (p.a : ℂ) else _) * Complex.I ^ (4 / 2 : ℕ) = _
  simp [Complex.I_sq]

private lemma coe_V_six (p : AdmissibleParam) : (V p 6 : ℂ) = -Complex.I * (p.a : ℂ) := by
  rw [coe_V_eq_I_pow]
  change (if (6 : ℕ) % 2 = 0 then (p.a : ℂ) else _) * Complex.I ^ (6 / 2 : ℕ) = _
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  simp [hI3]; ring

private lemma rot_pi_smul_V (p : AdmissibleParam) (j : Fin 8) :
    SU11.rot Real.pi • V p j = V p (j + 4) := by
  have hpi : Real.pi = Real.pi / 2 + Real.pi / 2 := by ring
  rw [hpi, SU11.rot_add, mul_smul, rot_pi_div_two_smul_V, rot_pi_div_two_smul_V, add_assoc]
  rfl

private lemma rot_pi_conj_smul_V {g : SU11} (hu : g.u.im = 0) {p : AdmissibleParam}
    {i j : Fin 8} (h : g • V p i = V p j) : g • V p (j + 4) = V p (i + 4) := by
  have h1 := congrArg (g⁻¹ • ·) h
  rw [inv_smul_smul, inv_eq_rot_pi_conj hu, mul_smul, mul_smul] at h1
  have hrj : (SU11.rot Real.pi)⁻¹ • V p j = V p (j + 4) := by
    rw [inv_smul_eq_iff, rot_pi_smul_V, add_assoc, show (4 + 4 : Fin 8) = 0 from rfl, add_zero]
  have hri : (SU11.rot Real.pi)⁻¹ • V p i = V p (i + 4) := by
    rw [inv_smul_eq_iff, rot_pi_smul_V, add_assoc, show (4 + 4 : Fin 8) = 0 from rfl, add_zero]
  rw [hrj] at h1
  have h2 := congrArg ((SU11.rot Real.pi)⁻¹ • ·) h1
  rwa [inv_smul_smul, hri, eq_comm] at h2

private lemma rot_pi_div_two_conj_smul_V {g : SU11} {p : AdmissibleParam} {i j : Fin 8}
    (h : g • V p i = V p j) :
    (SU11.rot (Real.pi / 2) * g * (SU11.rot (Real.pi / 2))⁻¹) • V p (i + 2) = V p (j + 2) := by
  rw [mul_smul, mul_smul, show (SU11.rot (Real.pi / 2))⁻¹ • V p (i + 2) = V p i by
    rw [inv_smul_eq_iff, rot_pi_div_two_smul_V], h, rot_pi_div_two_smul_V]

private lemma g0_smul_V_four (p : AdmissibleParam) : g0 p • V p 4 = V p 1 := by
  ext
  rw [SU11.coe_smul_unitDisc, SU11.mobiusC_def, g0_u, g0_v, coe_V_one_eq, coe_V_four]
  have hN : (normFactor p.a p.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normFactor_ne_zero p)
  have h1a : 1 - (p.a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (one_sub_a_sq_pos p).ne'
  have ha : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.a_pos.ne'
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  set tC : ℂ := (Real.tan p.αt : ℂ)
  set NC : ℂ := (normFactor p.a p.α : ℂ)
  set aC : ℂ := (p.a : ℂ)
  have hden : (aC ^ 2 - tC + (1 - aC ^ 2) * -Complex.I) * NC * -aC + NC * aC * (1 - tC) =
      NC * (1 - aC ^ 2) * aC * (1 + Complex.I) := by ring
  have hden_ne : (aC ^ 2 - tC + (1 - aC ^ 2) * -Complex.I) * NC * -aC + NC * aC * (1 - tC) ≠
      0 := by rw [hden]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN h1a) ha) h1I
  rw [div_eq_div_iff hden_ne (mul_ne_zero two_ne_zero ha)]
  ring_nf; rw [Complex.I_sq]; ring

private lemma g0_smul_V_five (p : AdmissibleParam) : g0 p • V p 5 = V p 0 :=
  rot_pi_conj_smul_V (g0_u_im p) (g0_smul_V_four p)

private lemma g1_smul_V_six (p : AdmissibleParam) : g1 p • V p 6 = V p 1 := by
  ext
  rw [SU11.coe_smul_unitDisc, SU11.mobiusC_def, g1_u, g1_v, coe_V_one_eq, coe_V_six]
  have hN : (normFactor p.a p.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normFactor_ne_zero p)
  have h1a : 1 - (p.a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (one_sub_a_sq_pos p).ne'
  have ha : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.a_pos.ne'
  have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  set tC : ℂ := (Real.tan p.αt : ℂ)
  set NC : ℂ := (normFactor p.a p.α : ℂ)
  set aC : ℂ := (p.a : ℂ)
  have hden : (1 - aC ^ 2 + (aC ^ 2 + tC) * -Complex.I) * NC * (-Complex.I * aC) +
      NC * aC * (1 + tC) = NC * (1 - aC ^ 2) * aC * (1 - Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hden_ne : (1 - aC ^ 2 + (aC ^ 2 + tC) * -Complex.I) * NC * (-Complex.I * aC) +
      NC * aC * (1 + tC) ≠ 0 := by
    rw [hden]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN h1a) ha) h1I
  rw [div_eq_div_iff hden_ne (mul_ne_zero two_ne_zero ha)]
  ring_nf; rw [Complex.I_sq, hI3]; ring

private lemma g1_smul_V_five (p : AdmissibleParam) : g1 p • V p 5 = V p 2 :=
  rot_pi_conj_smul_V (g1_u_im p) (g1_smul_V_six p)

private lemma g2_smul_V_six (p : AdmissibleParam) : g2 p • V p 6 = V p 3 := by
  rw [g2_def]; exact rot_pi_div_two_conj_smul_V (g0_smul_V_four p)

private lemma g2_smul_V_seven (p : AdmissibleParam) : g2 p • V p 7 = V p 2 := by
  rw [g2_def]; exact rot_pi_div_two_conj_smul_V (g0_smul_V_five p)

private lemma g3_smul_V_seven (p : AdmissibleParam) : g3 p • V p 7 = V p 4 := by
  rw [g3_def]; exact rot_pi_div_two_conj_smul_V (g1_smul_V_five p)

private lemma g3_smul_V_zero (p : AdmissibleParam) : g3 p • V p 0 = V p 3 := by
  rw [g3_def]; exact rot_pi_div_two_conj_smul_V (g1_smul_V_six p)

theorem su11ToPSL_smul_discCoordinateHomeomorph_symm (g : SU11) (w : Complex.UnitDisc) :
    su11ToPSL g • (discCoordinateHomeomorph UpperHalfPlane.I).symm w =
      (discCoordinateHomeomorph UpperHalfPlane.I).symm (g • w) := by
  apply (discCoordinateHomeomorph UpperHalfPlane.I).injective
  apply Complex.UnitDisc.coe_injective
  rw [coe_discCoordinateHomeomorph_apply, coe_discCoordinateHomeomorph_apply,
    discCoordinate_discCoordinateHomeomorph_symm, SU11.coe_smul_unitDisc, su11ToPSL_apply,
    UpperHalfPlane.pslMk_smul]
  have h := SU11.coe_sl2RealEquivSU11_symm_mobiusC g
    ((discCoordinateHomeomorph UpperHalfPlane.I).symm w)
  rw [discCoordinate_discCoordinateHomeomorph_symm] at h
  exact h

@[simp]
theorem su11ToPSL_smul_vertexH (g : SU11) (p : AdmissibleParam) (j : Fin 8) :
    su11ToPSL g • vertexH p j =
      (discCoordinateHomeomorph UpperHalfPlane.I).symm (g • V p j) := by
  rw [vertexH_def, su11ToPSL_smul_discCoordinateHomeomorph_symm]

private lemma su11ToPSL_smul_vertexH_eq {g : SU11} {p : AdmissibleParam} {i j : Fin 8}
    (h : g • V p i = V p j) : su11ToPSL g • vertexH p i = vertexH p j := by
  rw [su11ToPSL_smul_vertexH, h, ← vertexH_def]

private lemma su11ToPSL_inv_smul_vertexH_eq {g : SU11} {p : AdmissibleParam} {i j : Fin 8}
    (h : g • V p j = V p i) : (su11ToPSL g)⁻¹ • vertexH p i = vertexH p j := by
  rw [inv_smul_eq_iff, su11ToPSL_smul_vertexH_eq h]

/-- Side pairing of `(octagonH p).toConvexPolygon` identifying opposite sides `s_{k+4} ↔ s_k` via
`genPSL p k` (`RieSurfKin.tex:186-190`). -/
def sidePairing (p : AdmissibleParam) : (octagonH p).toConvexPolygon.SidePairing where
  pair := Equiv.addRight 4
  pair_pair i := by dsimp; rw [add_assoc, show (4 + 4 : Fin 8) = 0 from rfl, add_zero]
  map := ![(genPSL p 0)⁻¹, (genPSL p 1)⁻¹, (genPSL p 2)⁻¹, (genPSL p 3)⁻¹,
    genPSL p 0, genPSL p 1, genPSL p 2, genPSL p 3]
  map_pair i := by fin_cases i <;> simp
  map_smul_vertex i := by
    fin_cases i <;> dsimp <;>
      simp only [CompactConvexPolygon.vertex_toConvexPolygon, octagonH_vertex, Sum.smul_inl,
        Sum.inl.injEq, genPSL_zero, genPSL_one, genPSL_two, genPSL_three] <;>
      [exact su11ToPSL_inv_smul_vertexH_eq (g0_smul_V_five p);
       exact su11ToPSL_inv_smul_vertexH_eq (g1_smul_V_six p);
       exact su11ToPSL_inv_smul_vertexH_eq (g2_smul_V_seven p);
       exact su11ToPSL_inv_smul_vertexH_eq (g3_smul_V_zero p);
       exact su11ToPSL_smul_vertexH_eq (g0_smul_V_four p);
       exact su11ToPSL_smul_vertexH_eq (g1_smul_V_five p);
       exact su11ToPSL_smul_vertexH_eq (g2_smul_V_six p);
       exact su11ToPSL_smul_vertexH_eq (g3_smul_V_seven p)]
  map_smul_vertex_add_one i := by
    fin_cases i <;> dsimp <;>
      simp only [CompactConvexPolygon.vertex_toConvexPolygon, octagonH_vertex, Sum.smul_inl,
        Sum.inl.injEq, genPSL_zero, genPSL_one, genPSL_two, genPSL_three] <;>
      [exact su11ToPSL_inv_smul_vertexH_eq (g0_smul_V_four p);
       exact su11ToPSL_inv_smul_vertexH_eq (g1_smul_V_five p);
       exact su11ToPSL_inv_smul_vertexH_eq (g2_smul_V_six p);
       exact su11ToPSL_inv_smul_vertexH_eq (g3_smul_V_seven p);
       exact su11ToPSL_smul_vertexH_eq (g0_smul_V_five p);
       exact su11ToPSL_smul_vertexH_eq (g1_smul_V_six p);
       exact su11ToPSL_smul_vertexH_eq (g2_smul_V_seven p);
       exact su11ToPSL_smul_vertexH_eq (g3_smul_V_zero p)]

@[simp] theorem sidePairing_pair (p : AdmissibleParam) (i : Fin 8) :
    (sidePairing p).pair i = i + 4 := by rfl

theorem sidePairing_map (p : AdmissibleParam) :
    (sidePairing p).map = ![(genPSL p 0)⁻¹, (genPSL p 1)⁻¹, (genPSL p 2)⁻¹, (genPSL p 3)⁻¹,
      genPSL p 0, genPSL p 1, genPSL p 2, genPSL p 3] := by rfl

theorem sidePairing_next (p : AdmissibleParam) (j : Fin 8) :
    (sidePairing p).next j = j + 5 := by
  rw [TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.next_apply, sidePairing_pair, add_assoc]
  rfl

theorem cycle_sidePairing_zero (p : AdmissibleParam) :
    (sidePairing p).cycle 0 = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true,
    TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.mem_cycle_iff]
  fin_cases j <;>
    [exact ⟨0, rfl⟩; exact ⟨5, by simp⟩; exact ⟨2, by simp⟩; exact ⟨7, by simp⟩;
     exact ⟨4, by simp⟩; exact ⟨1, by simp⟩; exact ⟨6, by simp⟩; exact ⟨3, by simp⟩]

theorem cycleLength_sidePairing_zero (p : AdmissibleParam) :
    (sidePairing p).cycleLength 0 = 8 := by
  rw [← (sidePairing p).card_cycle 0, cycle_sidePairing_zero, Finset.card_univ, Fintype.card_fin]

theorem cycle_sidePairing (p : AdmissibleParam) (j : Fin 8) :
    (sidePairing p).cycle j = Finset.univ := by
  ext i
  have hj0 : j ∈ (sidePairing p).cycle 0 := by
    rw [cycle_sidePairing_zero]; exact Finset.mem_univ j
  have hi0 : i ∈ (sidePairing p).cycle 0 := by
    rw [cycle_sidePairing_zero]; exact Finset.mem_univ i
  simp only [Finset.mem_univ, iff_true]
  exact (sidePairing p).mem_cycle_trans ((sidePairing p).mem_cycle_comm.mp hj0) hi0

theorem cycleLength_sidePairing (p : AdmissibleParam) (j : Fin 8) :
    (sidePairing p).cycleLength j = 8 := by
  have hj : j ∈ (sidePairing p).cycle 0 := by
    rw [cycle_sidePairing_zero]; exact Finset.mem_univ j
  rw [(sidePairing p).cycleLength_eq_of_mem_cycle hj, cycleLength_sidePairing_zero]

theorem cycleMap_sidePairing_zero (p : AdmissibleParam) :
    (sidePairing p).cycleMap 0 = 1 := by
  rw [TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.cycleMap_def, cycleLength_sidePairing_zero]
  simp only [TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.partialCycleMap_succ,
    TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.partialCycleMap_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, sidePairing_next,
    Fin.reduceAdd, mul_one]
  rw [show (sidePairing p).map 0 = (genPSL p 0)⁻¹ from rfl,
    show (sidePairing p).map 5 = genPSL p 1 from rfl,
    show (sidePairing p).map 2 = (genPSL p 2)⁻¹ from rfl,
    show (sidePairing p).map 7 = genPSL p 3 from rfl,
    show (sidePairing p).map 4 = genPSL p 0 from rfl,
    show (sidePairing p).map 1 = (genPSL p 1)⁻¹ from rfl,
    show (sidePairing p).map 6 = genPSL p 2 from rfl,
    show (sidePairing p).map 3 = (genPSL p 3)⁻¹ from rfl]
  apply inv_injective; rw [inv_one]
  simp only [_root_.mul_inv_rev, inv_inv, ← mul_assoc]
  exact fuchsianRelator_psl p

theorem cycleMap_sidePairing (p : AdmissibleParam) (j : Fin 8) :
    (sidePairing p).cycleMap j = 1 := by
  have hj : j ∈ (sidePairing p).cycle 0 := by
    rw [cycle_sidePairing_zero]; exact Finset.mem_univ j
  exact ((sidePairing p).cycleMap_eq_one_iff_of_mem_cycle hj).mpr (cycleMap_sidePairing_zero p)

theorem orderOf_cycleMap_sidePairing (p : AdmissibleParam) (j : Fin 8) :
    orderOf ((sidePairing p).cycleMap j) = 1 := by rw [cycleMap_sidePairing, orderOf_one]

theorem cycleAngleSum_sidePairing (p : AdmissibleParam) (j : Fin 8) :
    (sidePairing p).cycleAngleSum j = 2 * Real.pi := by
  rw [TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.cycleAngleSum_def, cycle_sidePairing]
  simp_rw [CompactConvexPolygon.interiorAngle_toConvexPolygon]
  exact sum_octagonH_interiorAngle p

theorem angle_condition_sidePairing (p : AdmissibleParam) :
    ∀ j (z : ℍ), (octagonH p).toConvexPolygon.vertex j = .inl z →
      (orderOf ((sidePairing p).cycleMap j) : ℝ) * (sidePairing p).cycleAngleSum j =
        2 * Real.pi := by
  intro j _ _; rw [orderOf_cycleMap_sidePairing, Nat.cast_one, one_mul, cycleAngleSum_sidePairing]

end SidePairingSection

/-! ### 4. Poincaré Polygon Theorem, Quotient Surface, and One-Relator Presentation -/

section PoincarePolygon

/-- The Fuchsian group `Γ(a, α) ≤ PSL(2, ℝ)` generated by the side-pairing maps
(`RieSurfKin.tex:189-190`). -/
def fuchsianGroup (p : AdmissibleParam) : Subgroup PSL(2, ℝ) :=
  Subgroup.closure (Set.range (sidePairing p).map)

theorem fuchsianGroup_def (p : AdmissibleParam) :
    fuchsianGroup p = Subgroup.closure (Set.range (sidePairing p).map) := by rfl

theorem sidePairing_map_mem_fuchsianGroup (p : AdmissibleParam) (i : Fin 8) :
    (sidePairing p).map i ∈ fuchsianGroup p :=
  Subgroup.subset_closure ⟨i, rfl⟩

theorem genPSL_mem_fuchsianGroup (p : AdmissibleParam) (k : Fin 4) :
    genPSL p k ∈ fuchsianGroup p := by
  fin_cases k <;>
    [exact sidePairing_map_mem_fuchsianGroup p 4;
     exact sidePairing_map_mem_fuchsianGroup p 5;
     exact sidePairing_map_mem_fuchsianGroup p 6;
     exact sidePairing_map_mem_fuchsianGroup p 7]

private lemma isLocalTiling_sidePairing (p : AdmissibleParam) :
    TauCeti.IsLocalTiling (octagonH p).toConvexPolygon.carrier (sidePairing p).localNeighbors :=
  (sidePairing p).isLocalTiling (angle_condition_sidePairing p)

private lemma hasUniformTilingCharts_sidePairing (p : AdmissibleParam) :
    TauCeti.HasUniformTilingCharts (octagonH p).toConvexPolygon.carrier
      (sidePairing p).localNeighbors :=
  (isLocalTiling_sidePairing p).hasUniformTilingCharts_of_isCompact
    (by rw [CompactConvexPolygon.carrier_toConvexPolygon]; exact (octagonH p).isCompact_carrier)

/-- The `fuchsianGroup p`-translates of `(octagonH p).carrier` form a locally finite family. -/
theorem locallyFinite_fuchsianGroup (p : AdmissibleParam) :
    LocallyFinite fun γ : fuchsianGroup p ↦ (γ : PSL(2, ℝ)) • (octagonH p).carrier := by
  have hlf := (isLocalTiling_sidePairing p).locallyFinite_smul
    (hasUniformTilingCharts_sidePairing p)
  have hle : fuchsianGroup p ≤
      Subgroup.closure (⋃ x ∈ (octagonH p).toConvexPolygon.carrier,
        (sidePairing p).localNeighbors x) :=
    (sidePairing p).closure_biUnion_localNeighbors.symm.le
  have hlf' := hlf.comp_injective (Subgroup.inclusion_injective hle)
  simpa only [Function.comp_def, Subgroup.coe_inclusion,
    CompactConvexPolygon.carrier_toConvexPolygon] using hlf'

/-- Distinct `fuchsianGroup p`-translates of the interior of `octagonH p` are disjoint. -/
theorem disjoint_interior_fuchsianGroup (p : AdmissibleParam) (γ : fuchsianGroup p)
    (hγ : γ ≠ 1) :
    Disjoint ((γ : PSL(2, ℝ)) • interior (octagonH p).carrier)
      (interior (octagonH p).carrier) := by
  rw [← CompactConvexPolygon.carrier_toConvexPolygon, Set.disjoint_left]
  rintro w ⟨x, hx, hwx⟩ hw; dsimp only at hwx
  have hγ' : (γ : PSL(2, ℝ)) ∈
      Subgroup.closure (⋃ y ∈ (octagonH p).toConvexPolygon.carrier,
        (sidePairing p).localNeighbors y) := by
    rw [(sidePairing p).closure_biUnion_localNeighbors]; exact γ.2
  have hmem := (isLocalTiling_sidePairing p).mem_of_smul_mem
    (hasUniformTilingCharts_sidePairing p) hγ' (interior_subset hx)
    (by rw [hwx]; exact interior_subset hw)
  rw [hwx, (sidePairing p).localNeighbors_of_mem_interior hw, Set.mem_singleton_iff] at hmem
  exact hγ (Subtype.ext hmem)

private lemma locallyFinite_fuchsianGroup_toConvex (p : AdmissibleParam) :
    LocallyFinite fun γ : fuchsianGroup p ↦
      (γ : PSL(2, ℝ)) • (octagonH p).toConvexPolygon.carrier := by
  simpa only [CompactConvexPolygon.carrier_toConvexPolygon] using locallyFinite_fuchsianGroup p

private lemma disjoint_interior_fuchsianGroup_toConvex (p : AdmissibleParam) :
    ∀ γ : fuchsianGroup p, γ ≠ 1 →
      Disjoint ((γ : PSL(2, ℝ)) • interior (octagonH p).toConvexPolygon.carrier)
        (interior (octagonH p).toConvexPolygon.carrier) := fun γ hγ ↦ by
  simpa only [CompactConvexPolygon.carrier_toConvexPolygon] using
    disjoint_interior_fuchsianGroup p γ hγ

/-- The `fuchsianGroup p`-translates of `octagonH p` tessellate `ℍ` (`RieSurfKin.tex:196`). -/
theorem iUnion_smul_octagonH_eq_univ (p : AdmissibleParam) :
    ⋃ γ : fuchsianGroup p, (γ : PSL(2, ℝ)) • (octagonH p).carrier = Set.univ := by
  simpa only [CompactConvexPolygon.carrier_toConvexPolygon] using
    (sidePairing p).iUnion_smul_carrier_eq_univ (sidePairing_map_mem_fuchsianGroup p)
      (locallyFinite_fuchsianGroup_toConvex p)

theorem relatorQuotientTo_bijective (p : AdmissibleParam) :
    Function.Bijective
      ((sidePairing p).relatorQuotientTo (sidePairing_map_mem_fuchsianGroup p)) :=
  (sidePairing p).relatorQuotientTo_bijective (sidePairing_map_mem_fuchsianGroup p)
    (locallyFinite_fuchsianGroup_toConvex p) (disjoint_interior_fuchsianGroup_toConvex p)

/-- Reduced presentation isomorphism from `(sidePairing p).SidePresentation` to
`fuchsianGroup p`. -/
def sidePresentationEquivGroup (p : AdmissibleParam) :
    (sidePairing p).SidePresentation ≃* fuchsianGroup p :=
  (sidePairing p).sidePresentationEquivGroup (sidePairing_map_mem_fuchsianGroup p)
    (locallyFinite_fuchsianGroup_toConvex p) (disjoint_interior_fuchsianGroup_toConvex p)

/-- The canonical single relator `x₀ x₁⁻¹ x₂ x₃⁻¹ x₀⁻¹ x₁ x₂⁻¹ x₃` in `FreeGroup (Fin 4)`
(`RieSurfKin.tex:193`). -/
def fuchsianRelatorWord : FreeGroup (Fin 4) :=
  FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * (FreeGroup.of 3)⁻¹ *
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ * FreeGroup.of 3

theorem fuchsianRelatorWord_def :
    fuchsianRelatorWord =
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * (FreeGroup.of 3)⁻¹ *
        (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ * FreeGroup.of 3 := by rfl

/-- The explicit four-generator, one-relator group presentation
`⟨g₀, g₁, g₂, g₃ | g₀ g₁⁻¹ g₂ g₃⁻¹ g₀⁻¹ g₁ g₂⁻¹ g₃ = 1⟩` (`RieSurfKin.tex:189-194`). -/
abbrev FuchsianPresentedGroup : Type :=
  PresentedGroup ({fuchsianRelatorWord} : Set (FreeGroup (Fin 4)))

private def sideRepOfFin4 (p : AdmissibleParam) (k : Fin 4) :
    (sidePairing p).SideRepresentative :=
  ⟨⟨k.val, by omega⟩, by rw [sidePairing_pair]; change k.val ≤ (k.val + 4) % 8; omega⟩

private def fin4OfSideRep (p : AdmissibleParam) (i : (sidePairing p).SideRepresentative) :
    Fin 4 :=
  ⟨i.1.val, by
    have hi := i.2; rw [sidePairing_pair] at hi
    change i.1.val ≤ (i.1.val + 4) % 8 at hi; omega⟩

private lemma sideRepOfFin4_fin4OfSideRep (p : AdmissibleParam)
    (i : (sidePairing p).SideRepresentative) :
    sideRepOfFin4 p (fin4OfSideRep p i) = i := by ext; rfl

private lemma fin4OfSideRep_sideRepOfFin4 (p : AdmissibleParam) (k : Fin 4) :
    fin4OfSideRep p (sideRepOfFin4 p k) = k := by ext; rfl

private lemma sideSub_lt (p : AdmissibleParam) {i : Fin 8} {k : Fin 4} (hi : i.val = k.val) :
    (sidePairing p).sideSubstitution (FreeGroup.of i) = FreeGroup.of (sideRepOfFin4 p k) := by
  have hik : i = ⟨k.val, by omega⟩ := Fin.ext (by simpa using hi)
  rw [hik]; exact (sidePairing p).sideSubstitution_of_le (sideRepOfFin4 p k).2

private lemma sideSub_ge (p : AdmissibleParam) {i : Fin 8} {k : Fin 4}
    (hi : i.val = k.val + 4) :
    (sidePairing p).sideSubstitution (FreeGroup.of i) =
      (FreeGroup.of (sideRepOfFin4 p k))⁻¹ := by
  have hik : i = ⟨k.val + 4, by omega⟩ := Fin.ext (by simpa using hi)
  have hn : ¬ (⟨k.val + 4, by omega⟩ : Fin 8) ≤
      (sidePairing p).pair ⟨k.val + 4, by omega⟩ := by
    rw [sidePairing_pair]; change ¬ k.val + 4 ≤ (k.val + 4 + 4) % 8; omega
  rw [hik, (sidePairing p).sideSubstitution_of_not_le hn]
  congr 1; apply congrArg FreeGroup.of; apply Subtype.ext; apply Fin.ext
  change ((sidePairing p).pair ⟨k.val + 4, by omega⟩).val = k.val
  rw [sidePairing_pair]; change (k.val + 4 + 4) % 8 = k.val; omega

private lemma sideSubstitution_cycleWord_zero (p : AdmissibleParam) :
    (sidePairing p).sideSubstitution ((sidePairing p).cycleWord 0) =
      FreeGroup.of (sideRepOfFin4 p 3) * (FreeGroup.of (sideRepOfFin4 p 2))⁻¹ *
        FreeGroup.of (sideRepOfFin4 p 1) * (FreeGroup.of (sideRepOfFin4 p 0))⁻¹ *
        (FreeGroup.of (sideRepOfFin4 p 3))⁻¹ * FreeGroup.of (sideRepOfFin4 p 2) *
        (FreeGroup.of (sideRepOfFin4 p 1))⁻¹ * FreeGroup.of (sideRepOfFin4 p 0) := by
  rw [TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.cycleWord_def,
    cycleLength_sidePairing_zero]
  simp only [TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.partialCycleWord_succ,
    TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.partialCycleWord_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, sidePairing_next,
    Fin.reduceAdd, mul_one, map_mul]
  rw [sideSub_lt p (k := 3) rfl, sideSub_ge p (k := 2) rfl, sideSub_lt p (k := 1) rfl,
    sideSub_ge p (k := 0) rfl, sideSub_ge p (k := 3) rfl, sideSub_lt p (k := 2) rfl,
    sideSub_ge p (k := 1) rfl, sideSub_lt p (k := 0) rfl]
  simp only [mul_assoc]

private def fuchsianToSideWord (p : AdmissibleParam) (k : Fin 4) :
    FreeGroup (sidePairing p).SideRepresentative := (FreeGroup.of (sideRepOfFin4 p k))⁻¹

private def sideToFuchsianWord (p : AdmissibleParam)
    (i : (sidePairing p).SideRepresentative) : FreeGroup (Fin 4) :=
  (FreeGroup.of (fin4OfSideRep p i))⁻¹

private lemma fuchsianToSide_rel (p : AdmissibleParam) :
    ∀ r ∈ ({fuchsianRelatorWord} : Set (FreeGroup (Fin 4))),
      PresentedGroup.mk (sidePairing p).sidePresentationRelators
        (FreeGroup.lift (fuchsianToSideWord p) r) = 1 := by
  rintro r rfl
  have hlift : FreeGroup.lift (fuchsianToSideWord p) fuchsianRelatorWord =
      ((sidePairing p).sideSubstitution ((sidePairing p).cycleWord 0))⁻¹ := by
    rw [fuchsianRelatorWord_def, sideSubstitution_cycleWord_zero]
    simp only [fuchsianToSideWord, map_mul, map_inv, FreeGroup.lift_apply_of, inv_inv,
      _root_.mul_inv_rev]; group
  rw [hlift, map_inv, inv_eq_one]
  have hpow := (sidePairing p).sidePresentation_cycleWord_pow
    (CompactConvexPolygon.vertex_toConvexPolygon (octagonH p) 0)
  rwa [orderOf_cycleMap_sidePairing, pow_one] at hpow

private lemma sideToFuchsian_rel (p : AdmissibleParam) :
    ∀ s ∈ (sidePairing p).sidePresentationRelators,
      PresentedGroup.mk ({fuchsianRelatorWord} : Set (FreeGroup (Fin 4)))
        (FreeGroup.lift (sideToFuchsianWord p) s) = 1 := by
  intro s hs
  rcases (sidePairing p).mem_sidePresentationRelators_iff.mp hs with
    ⟨i, hi, rfl⟩ | ⟨j, _, _, rfl⟩
  · exfalso; rw [sidePairing_pair] at hi
    have hval := congrArg Fin.val hi; change (i.1.val + 4) % 8 = i.1.val at hval; omega
  · rw [orderOf_cycleMap_sidePairing, pow_one]
    have hj0 : j ∈ (sidePairing p).cycle 0 := by
      rw [cycle_sidePairing_zero]; exact Finset.mem_univ j
    obtain ⟨c, hc⟩ := (sidePairing p).isConj_cycleWord_of_mem_cycle hj0
    let φ : FreeGroup (Fin 8) →* FuchsianPresentedGroup :=
      (PresentedGroup.mk _).comp
        ((FreeGroup.lift (sideToFuchsianWord p)).comp (sidePairing p).sideSubstitution)
    have hsc : SemiconjBy (φ c) (φ ((sidePairing p).cycleWord 0))
        (φ ((sidePairing p).cycleWord j)) := hc.map φ
    have hlift : FreeGroup.lift (sideToFuchsianWord p)
        ((sidePairing p).sideSubstitution ((sidePairing p).cycleWord 0)) =
        fuchsianRelatorWord⁻¹ := by
      rw [fuchsianRelatorWord_def, sideSubstitution_cycleWord_zero]
      simp only [sideToFuchsianWord, map_mul, map_inv, FreeGroup.lift_apply_of, inv_inv,
        _root_.mul_inv_rev, fin4OfSideRep_sideRepOfFin4]; group
    have h0 : φ ((sidePairing p).cycleWord 0) = 1 := by
      simp only [φ, MonoidHom.comp_apply, hlift, map_inv, inv_eq_one]
      exact PresentedGroup.one_of_mem rfl
    rw [SemiconjBy, h0, mul_one] at hsc
    exact mul_right_cancel
      (by simpa using hsc.symm : φ ((sidePairing p).cycleWord j) * φ c = 1 * φ c)

private lemma sideToFuchsian_fuchsianToSide (p : AdmissibleParam) (k : Fin 4) :
    PresentedGroup.mk ({fuchsianRelatorWord} : Set (FreeGroup (Fin 4)))
      (FreeGroup.lift (sideToFuchsianWord p) (fuchsianToSideWord p k)) = PresentedGroup.of k := by
  simp only [fuchsianToSideWord, sideToFuchsianWord, map_inv, FreeGroup.lift_apply_of, inv_inv,
    fin4OfSideRep_sideRepOfFin4]; rfl

private lemma fuchsianToSide_sideToFuchsian (p : AdmissibleParam)
    (i : (sidePairing p).SideRepresentative) :
    PresentedGroup.mk (sidePairing p).sidePresentationRelators
      (FreeGroup.lift (fuchsianToSideWord p) (sideToFuchsianWord p i)) = PresentedGroup.of i := by
  simp only [fuchsianToSideWord, sideToFuchsianWord, map_inv, FreeGroup.lift_apply_of, inv_inv,
    sideRepOfFin4_fin4OfSideRep]; rfl

private def fuchsianPresentedEquivSide (p : AdmissibleParam) :
    FuchsianPresentedGroup ≃* (sidePairing p).SidePresentation :=
  PresentedGroup.equivOfGeneratorWords (fuchsianToSideWord p) (sideToFuchsianWord p)
    (fuchsianToSide_rel p) (sideToFuchsian_rel p)
    (sideToFuchsian_fuchsianToSide p) (fuchsianToSide_sideToFuchsian p)

/-- Presentation isomorphism from `FuchsianPresentedGroup` (4 generators, 1 relator) onto
`fuchsianGroup p` (`RieSurfKin.tex:189-194`). -/
def fuchsianPresentationEquivGroup (p : AdmissibleParam) :
    FuchsianPresentedGroup ≃* fuchsianGroup p :=
  (fuchsianPresentedEquivSide p).trans (sidePresentationEquivGroup p)

@[simp]
theorem fuchsianPresentationEquivGroup_of (p : AdmissibleParam) (k : Fin 4) :
    ((fuchsianPresentationEquivGroup p (PresentedGroup.of k) : fuchsianGroup p) : PSL(2, ℝ)) =
      genPSL p k := by
  rw [fuchsianPresentationEquivGroup, MulEquiv.trans_apply, fuchsianPresentedEquivSide,
    PresentedGroup.equivOfGeneratorWords_of, fuchsianToSideWord, map_inv, ← PresentedGroup.of,
    sidePresentationEquivGroup, map_inv,
    (sidePairing p).sidePresentationEquivGroup_of (sidePairing_map_mem_fuchsianGroup p)
      (locallyFinite_fuchsianGroup_toConvex p) (disjoint_interior_fuchsianGroup_toConvex p),
    Subgroup.coe_inv, (sidePairing p).coe_generatorsIn]
  fin_cases k <;> simp [sideRepOfFin4, sidePairing_map]

/-- Homeomorphism from the side-pairing identification quotient of `octagonH p` onto the Riemann
surface `Γ(a, α) \ ℍ` (`RieSurfKin.tex:188-196`). -/
def carrierQuotientHomeomorph (p : AdmissibleParam) :
    Quotient (sidePairing p).carrierSetoid ≃ₜ MulAction.orbitRel.Quotient (fuchsianGroup p) ℍ :=
  (sidePairing p).carrierQuotientHomeomorph (sidePairing_map_mem_fuchsianGroup p)
    (locallyFinite_fuchsianGroup_toConvex p) (disjoint_interior_fuchsianGroup_toConvex p)

/-- The Fuchsian group `Γ(a, α)` acts freely (is torsion-free) on `ℍ`. -/
theorem stabilizer_fuchsianGroup_eq_bot (p : AdmissibleParam) (z : ℍ) :
    MulAction.stabilizer (fuchsianGroup p) z = ⊥ := by
  by_contra hne
  have hcover : ⋃ γ : fuchsianGroup p,
      (γ : PSL(2, ℝ)) • (octagonH p).toConvexPolygon.carrier = Set.univ := by
    simpa only [CompactConvexPolygon.carrier_toConvexPolygon] using
      iUnion_smul_octagonH_eq_univ p
  obtain ⟨w, hw, ⟨i, hi⟩ | ⟨i, _, _, _, hself, _, _⟩⟩ :=
    (sidePairing p).exists_vertex_or_self_paired_side_of_stabilizer_ne_bot
      (sidePairing_map_mem_fuchsianGroup p) hcover
      (disjoint_interior_fuchsianGroup_toConvex p) hne
  · obtain ⟨g, hgw⟩ := MulAction.mem_orbit_iff.mp hw
    have hw_stab : MulAction.stabilizer (fuchsianGroup p) w = ⊥ :=
      ((sidePairing p).stabilizer_eq_bot_iff_cycleMap_eq_one hi
        (sidePairing_map_mem_fuchsianGroup p) (disjoint_interior_fuchsianGroup_toConvex p)).mpr
        (cycleMap_sidePairing p i)
    rw [← hgw, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective] at hw_stab
    exact hne hw_stab
  · rw [sidePairing_pair] at hself
    have hval := congrArg Fin.val hself; change (i.val + 4) % 8 = i.val at hval; omega

theorem natCard_finiteVertexCycle_eq_one (p : AdmissibleParam) :
    Nat.card (sidePairing p).FiniteVertexCycle = 1 := by
  have hrat : (Nat.card (sidePairing p).FiniteVertexCycle : ℚ) = 1 := by
    rw [(sidePairing p).natCard_finiteVertexCycle_eq_sum]
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.isLeft_inl, ↓reduceIte,
      cycleLength_sidePairing]; norm_num
  exact_mod_cast hrat

theorem natCard_sideRepresentative_eq_four (p : AdmissibleParam) :
    Nat.card (sidePairing p).SideRepresentative = 4 := by
  have h2 := (sidePairing p).two_mul_natCard_sideRepresentative
  have hself : Nat.card {i : Fin 8 // (sidePairing p).pair i = i} = 0 := by
    rw [Nat.card_eq_zero]; refine Or.inl ⟨fun i ↦ ?_⟩
    have hi := i.2; rw [sidePairing_pair] at hi
    have hval := congrArg Fin.val hi; change (i.1.val + 4) % 8 = i.1.val at hval; omega
  rw [hself, add_zero] at h2; omega

/-- Genus-two Euler characteristic `V - E + F = 1 - 4 + 1 = -2 = 2 - 2 · 2` of the surface
`Γ(a, α) \ ℍ` (`RieSurfKin.tex:188-196, 246`). -/
theorem eulerChar_quotient_surface (p : AdmissibleParam) :
    (Nat.card (sidePairing p).FiniteVertexCycle : ℤ) -
      (Nat.card (sidePairing p).SideRepresentative : ℤ) + 1 = 2 - 2 * 2 := by
  rw [natCard_finiteVertexCycle_eq_one, natCard_sideRepresentative_eq_four]; norm_num

/-- Gauss–Bonnet hyperbolic area `4π = 2π (2g - 2)` for genus `g = 2`. -/
theorem area_octagonH_genus_two (p : AdmissibleParam) :
    (MeasureTheory.volume (octagonH p).carrier).toReal = 2 * Real.pi * (2 * 2 - 2) := by
  rw [area_octagonH_carrier]; ring

end PoincarePolygon

/-! ### 5. Fenchel–Nielsen Lengths, Geodesic Axes, and Marking Equivalence -/

section TracesAxesAndMarking

theorem two_mul_cosh_half_fnLength12 (p : AdmissibleParam) :
    2 * Real.cosh (fnLength12 p.a / 2) = |(closedGeodesic1 p).trace| := by
  have htr : 0 < (closedGeodesic1 p).trace := by
    rw [closedGeodesic1_trace]
    exact div_pos (mul_pos two_pos (sq_pos_of_pos p.a_pos)) (one_sub_a_sq_pos p)
  rw [fnLength12_def, show 2 * Real.arcosh (p.a ^ 2 / (1 - p.a ^ 2)) / 2 =
      Real.arcosh (p.a ^ 2 / (1 - p.a ^ 2)) by ring,
    Real.cosh_arcosh (fnLength12_arg_gt_one p).le, abs_of_pos htr, closedGeodesic1_trace]; ring

theorem two_mul_cosh_half_fnLength12_second (p : AdmissibleParam) :
    2 * Real.cosh (fnLength12 p.a / 2) = |(closedGeodesic2 p).trace| := by
  rw [two_mul_cosh_half_fnLength12, closedGeodesic1_trace, closedGeodesic2_trace]

theorem two_mul_cosh_half_fnLength3 (p : AdmissibleParam) :
    2 * Real.cosh (fnLength3 p.a / 2) = |(closedGeodesic3 p).trace| := by
  have h1a : 0 < 1 - p.a ^ 2 := one_sub_a_sq_pos p
  have hq : 0 < (1 + p.a) / (1 - p.a) :=
    div_pos (by linarith [p.a_pos]) (by linarith [p.a_lt_one])
  have hneg : (closedGeodesic3 p).trace < 0 := by
    rw [closedGeodesic3_trace]; exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg p.a]) h1a
  rw [fnLength3_def, show 2 * Real.log ((1 + p.a) / (1 - p.a)) / 2 =
      Real.log ((1 + p.a) / (1 - p.a)) by ring,
    Real.cosh_eq, Real.exp_log hq, Real.exp_neg, Real.exp_log hq, inv_div,
    abs_of_neg hneg, closedGeodesic3_trace]
  field_simp [(by linarith [p.a_pos] : 1 + p.a ≠ 0),
    (by linarith [p.a_lt_one] : 1 - p.a ≠ 0), h1a.ne']
  ring

private lemma su11ToPSL_eq_dilation_of_ofReal {g : SU11} {c d s : ℝ}
    (hu : g.u = (c : ℂ)) (hv : g.v = (d : ℂ)) (hcd : c - d ≠ 0)
    (hexp : Real.exp s = (c + d) / (c - d)) :
    su11ToPSL g = ↑(Matrix.SpecialLinearGroup.dilation s) := by
  apply eq_of_smul_eq_smul (M := PSL(2, ℝ)) (α := ℍ); intro z
  apply (discCoordinateHomeomorph UpperHalfPlane.I).injective
  apply Complex.UnitDisc.coe_injective
  have hsu := SU11.coe_sl2RealEquivSU11_symm_mobiusC g z
  rw [coe_discCoordinateHomeomorph_apply, coe_discCoordinateHomeomorph_apply,
    su11ToPSL_apply, UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul,
    show (UpperHalfPlane.discCoordinate UpperHalfPlane.I
        (SU11.sl2RealEquivSU11.symm g • z) : ℂ) =
      g.mobiusC (UpperHalfPlane.discCoordinate UpperHalfPlane.I z) from hsu,
    SU11.mobiusC_def, hu, hv, UpperHalfPlane.discCoordinate_def,
    UpperHalfPlane.discCoordinate_def, TauCeti.UpperHalfPlane.coe_dilation_smul, hexp]
  have him_ne (w : ℍ) : (w : ℂ) + Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [UpperHalfPlane.coe_im, Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith [w.im_pos]
  have hdilI := him_ne (Matrix.SpecialLinearGroup.dilation s • z)
  rw [TauCeti.UpperHalfPlane.coe_dilation_smul, hexp] at hdilI
  have hdenom :
      (d : ℂ) * (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) + (c : ℂ) ≠ 0 := by
    have h := g.denom_ne_zero_of_norm_le_one
      (UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I z).norm_lt_one.le
    rw [coe_discCoordinateHomeomorph_apply] at h
    simpa [hu, hv, UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I,
      Complex.conj_I, sub_neg_eq_add] using h
  simp only [UpperHalfPlane.coe_I, Complex.conj_I, sub_neg_eq_add, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub]
  field_simp [him_ne z, hdilI, hdenom, (by exact_mod_cast hcd : (c : ℂ) - (d : ℂ) ≠ 0)]; ring

theorem su11ToPSL_closedGeodesic3_eq_dilation (p : AdmissibleParam) :
    su11ToPSL (closedGeodesic3 p) = ↑(Matrix.SpecialLinearGroup.dilation (fnLength3 p.a)) := by
  have h1p : 1 + p.a ≠ 0 := by linarith [p.a_pos]
  have h1m : 1 - p.a ≠ 0 := by linarith [p.a_lt_one]
  have h1a : 1 - p.a ^ 2 ≠ 0 := (one_sub_a_sq_pos p).ne'
  have hq : 0 < (1 + p.a) / (1 - p.a) :=
    div_pos (by linarith [p.a_pos]) (by linarith [p.a_lt_one])
  refine su11ToPSL_eq_dilation_of_ofReal
    (by rw [closedGeodesic3_u, ← Complex.ofReal_neg])
    (by rw [closedGeodesic3_v, ← Complex.ofReal_neg]) ?_ ?_
  · rw [show -((1 + p.a ^ 2) / (1 - p.a ^ 2)) - -(2 * p.a / (1 - p.a ^ 2)) =
        -(1 - p.a) / (1 + p.a) by field_simp [h1p, h1a]; ring]
    exact div_ne_zero (neg_ne_zero.mpr h1m) h1p
  · rw [fnLength3_def, show 2 * Real.log ((1 + p.a) / (1 - p.a)) =
        Real.log (((1 + p.a) / (1 - p.a)) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (pow_pos hq 2),
      show -((1 + p.a ^ 2) / (1 - p.a ^ 2)) + -(2 * p.a / (1 - p.a ^ 2)) =
        -((1 + p.a) ^ 2) / (1 - p.a ^ 2) by ring,
      show -((1 + p.a ^ 2) / (1 - p.a ^ 2)) - -(2 * p.a / (1 - p.a ^ 2)) =
        -((1 - p.a) ^ 2) / (1 - p.a ^ 2) by ring,
      div_div_div_cancel_right₀ h1a, neg_div_neg_eq, div_pow]

theorem sl2_closedGeodesic3_eq_neg_dilation (p : AdmissibleParam) :
    SU11.sl2RealEquivSU11.symm (closedGeodesic3 p) =
      -Matrix.SpecialLinearGroup.dilation (fnLength3 p.a) := by
  have hpsl : (↑(SU11.sl2RealEquivSU11.symm (closedGeodesic3 p)) : PSL(2, ℝ)) =
      ↑(Matrix.SpecialLinearGroup.dilation (fnLength3 p.a)) := by
    rw [← su11ToPSL_apply, su11ToPSL_closedGeodesic3_eq_dilation]
  rcases (Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff).mp hpsl with h | h
  · exfalso
    have ht := SU11.trace_sl2RealEquivSU11 (SU11.sl2RealEquivSU11.symm (closedGeodesic3 p))
    rw [MulEquiv.apply_symm_apply, ← h, closedGeodesic3_trace] at ht
    have hL : -2 * (1 + p.a ^ 2) / (1 - p.a ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [sq_nonneg p.a]) (one_sub_a_sq_pos p)
    have hR : 0 < ((Matrix.SpecialLinearGroup.dilation (fnLength3 p.a) : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [Matrix.SpecialLinearGroup.trace_dilation]; positivity
    linarith
  · exact neg_eq_iff_eq_neg.mp h.symm

theorem closedGeodesic3_smul_V_four (p : AdmissibleParam) :
    closedGeodesic3 p • V p 4 = V p 0 := by
  ext
  rw [SU11.coe_smul_unitDisc, SU11.mobiusC_def, closedGeodesic3_u, closedGeodesic3_v,
    coe_V_four, coe_V_zero]
  have h1a : 1 - (p.a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (one_sub_a_sq_pos p).ne'
  simp only [Complex.star_def, map_neg, Complex.conj_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [h1a]
  rw [div_eq_iff (by intro h; apply h1a; linear_combination -h)]; ring

theorem su11ToPSL_closedGeodesic3_smul_vertexH_four (p : AdmissibleParam) :
    su11ToPSL (closedGeodesic3 p) • vertexH p 4 = vertexH p 0 := by
  rw [su11ToPSL_smul_vertexH, closedGeodesic3_smul_V_four, ← vertexH_def]

theorem dist_vertexH_zero_four (p : AdmissibleParam) :
    dist (vertexH p 0) (vertexH p 4) = fnLength3 p.a := by
  have hre4 : (vertexH p 4).re = 0 := by
    rw [vertexH_def, discCoordinateHomeomorph_symm_re, coe_V_four]; simp
  have hcosh := Matrix.SpecialLinearGroup.cosh_dist_dilation_smul (fnLength3 p.a) (vertexH p 4)
  rw [hre4, zero_div, zero_pow two_ne_zero, add_zero, mul_one, add_sub_cancel,
    ← UpperHalfPlane.pslMk_smul, ← su11ToPSL_closedGeodesic3_eq_dilation,
    su11ToPSL_closedGeodesic3_smul_vertexH_four] at hcosh
  have hle (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Real.cosh x = Real.cosh y) : x ≤ y := by
    simpa [abs_of_nonneg hx, abs_of_nonneg hy] using Real.cosh_le_cosh.mp h.le
  exact le_antisymm (hle _ _ dist_nonneg (fnLength3_pos p).le hcosh)
    (hle _ _ (fnLength3_pos p).le dist_nonneg hcosh.symm)

theorem cosh_dist_closedGeodesic3_smul (p : AdmissibleParam) (z : ℍ) :
    Real.cosh (dist (su11ToPSL (closedGeodesic3 p) • z) z) =
      1 + (Real.cosh (fnLength3 p.a) - 1) * (1 + (z.re / z.im) ^ 2) := by
  rw [su11ToPSL_closedGeodesic3_eq_dilation, UpperHalfPlane.pslMk_smul]
  exact Matrix.SpecialLinearGroup.cosh_dist_dilation_smul (fnLength3 p.a) z

theorem fnLength3_le_dist_closedGeodesic3_smul (p : AdmissibleParam) (z : ℍ) :
    fnLength3 p.a ≤ dist (su11ToPSL (closedGeodesic3 p) • z) z := by
  simpa [su11ToPSL_closedGeodesic3_eq_dilation, UpperHalfPlane.pslMk_smul,
    abs_of_pos (fnLength3_pos p)] using
    Matrix.SpecialLinearGroup.abs_le_dist_dilation_smul (fnLength3 p.a) z

/-- Displacement of octagon vertices under the `π / 4` elliptic rotation fixing `UpperHalfPlane.I`
via `cosh_dist_smul_of_smul_eq_self`. -/
theorem cosh_dist_rot_pi_div_four_vertexH (p : AdmissibleParam) (j : Fin 8) :
    Real.cosh (dist (vertexH p (j + 2)) (vertexH p j)) =
      1 + Real.sinh (dist (vertexH p j) UpperHalfPlane.I) ^ 2 := by
  have h := Matrix.SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self
    (TauCeti.UpperHalfPlane.rotation_smul_I (Real.pi / 4)) (vertexH p j)
  have htr : ((Matrix.SpecialLinearGroup.rotation (Real.pi / 4) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace = Real.sqrt 2 := by
    rw [Matrix.SpecialLinearGroup.coe_rotation, Matrix.trace_fin_two]
    simp [Real.cos_pi_div_four]
  rw [htr, Real.sq_sqrt (by norm_num),
    show (4 - 2 : ℝ) / 2 = 1 by norm_num, one_mul, ← UpperHalfPlane.pslMk_smul,
    rotation_pi_div_four_smul_vertexH] at h
  exact h

private lemma sqrt_two_mul_a_gt_sqrt_two_a_sq_sub_one (p : AdmissibleParam) :
    Real.sqrt (2 * p.a ^ 2 - 1) < Real.sqrt 2 * p.a := by
  have hsq : 2 * p.a ^ 2 - 1 < (Real.sqrt 2 * p.a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (Real.sqrt_lt' (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.a_pos)).mpr hsq

/-- Explicit `SU(1, 1)` hyperbolic element conjugating `R_{π/4} (g₀ g₁⁻¹) R_{π/4}⁻¹` onto
real hyperbolic dilation along `(-1, 1)`. -/
def su11AxisConj1 (p : AdmissibleParam) : SU11 :=
  { u := ((Real.sqrt ((Real.sqrt 2 * p.a / Real.sqrt (2 * p.a ^ 2 - 1) + 1) / 2) : ℝ) : ℂ)
    v := Complex.I *
      ((-Real.sqrt ((Real.sqrt 2 * p.a / Real.sqrt (2 * p.a ^ 2 - 1) - 1) / 2) : ℝ) : ℂ)
    norm_sq_sub := by
      have h2a : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
      have hgt : 1 < Real.sqrt 2 * p.a / Real.sqrt (2 * p.a ^ 2 - 1) := by
        rw [one_lt_div (Real.sqrt_pos.mpr h2a)]
        exact sqrt_two_mul_a_gt_sqrt_two_a_sq_sub_one p
      rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I, one_mul,
        Complex.normSq_ofReal]; simp only [← sq, neg_sq]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]; ring } *
    SU11.rot (Real.pi / 4)

theorem su11AxisConj1_def (p : AdmissibleParam) :
    su11AxisConj1 p =
      { u := ((Real.sqrt ((Real.sqrt 2 * p.a /
          Real.sqrt (2 * p.a ^ 2 - 1) + 1) / 2) : ℝ) : ℂ)
        v := Complex.I * ((-Real.sqrt ((Real.sqrt 2 * p.a /
          Real.sqrt (2 * p.a ^ 2 - 1) - 1) / 2) : ℝ) : ℂ)
        norm_sq_sub := (by
          have h2a : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
          have hgt : 1 < Real.sqrt 2 * p.a / Real.sqrt (2 * p.a ^ 2 - 1) := by
            rw [one_lt_div (Real.sqrt_pos.mpr h2a),
              Real.sqrt_lt' (mul_pos (Real.sqrt_pos.mpr (by norm_num)) p.a_pos),
              mul_pow, Real.sq_sqrt (by norm_num)]; linarith
          rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I, one_mul,
            Complex.normSq_ofReal]; simp only [← sq, neg_sq]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]; ring) } *
        SU11.rot (Real.pi / 4) := by rfl

private theorem su11AxisConj1_conj_closedGeodesic1 (p : AdmissibleParam) :
    (su11AxisConj1 p * closedGeodesic1 p * (su11AxisConj1 p)⁻¹).u =
        ((p.a ^ 2 / (1 - p.a ^ 2) : ℝ) : ℂ) ∧
      (su11AxisConj1 p * closedGeodesic1 p * (su11AxisConj1 p)⁻¹).v =
        ((Real.sqrt (2 * p.a ^ 2 - 1) / (1 - p.a ^ 2) : ℝ) : ℂ) := by
  have h2a : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
  have hs2a : Real.sqrt (2 * p.a ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr h2a).ne'
  set r := Real.sqrt 2 * p.a / Real.sqrt (2 * p.a ^ 2 - 1)
  have hr : 1 < r :=
    (one_lt_div (Real.sqrt_pos.mpr h2a)).mpr (sqrt_two_mul_a_gt_sqrt_two_a_sq_sub_one p)
  set c := Real.sqrt ((r + 1) / 2)
  set s := -Real.sqrt ((r - 1) / 2)
  have hc2 : c ^ 2 = (r + 1) / 2 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = (r - 1) / 2 := by simp only [s, neg_sq]; exact Real.sq_sqrt (by linarith)
  have hcs_diff : c ^ 2 - s ^ 2 = 1 := by linarith
  have hcs_sum : c ^ 2 + s ^ 2 = r := by linarith
  have h2cs : 2 * c * s = -(Real.sqrt (2 * p.a ^ 2 - 1))⁻¹ := by
    have hr2 : r ^ 2 - 1 = (2 * p.a ^ 2 - 1)⁻¹ := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h2a.le]
      field_simp [h2a.ne']; ring
    have hsq : ((r + 1) / 2) * ((r - 1) / 2) = (2 * Real.sqrt (2 * p.a ^ 2 - 1))⁻¹ ^ 2 := by
      rw [inv_pow, mul_pow, Real.sq_sqrt h2a.le,
        show ((r + 1) / 2) * ((r - 1) / 2) = (r ^ 2 - 1) / 4 by ring, hr2]
      field_simp [h2a.ne']; norm_num
    have hprod : c * (-s) = (2 * Real.sqrt (2 * p.a ^ 2 - 1))⁻¹ := by
      simp only [c, s, neg_neg, ← Real.sqrt_mul (by linarith : 0 ≤ (r + 1) / 2), hsq]
      exact Real.sqrt_sq (by positivity)
    rw [show 2 * c * s = -(2 * (c * (-s))) by ring, hprod]; field_simp [hs2a]
  let h₁ := SU11.rot (Real.pi / 4) * closedGeodesic1 p * (SU11.rot (Real.pi / 4))⁻¹
  have hh1_u : h₁.u = (((p.a ^ 2 : ℝ) : ℂ) + Complex.I) / ((1 - p.a ^ 2 : ℝ) : ℂ) := by
    dsimp [h₁]; rw [rot_conj_u, closedGeodesic1_u]
  have hh1_v : h₁.v = (((Real.sqrt 2 * p.a / (1 - p.a ^ 2) : ℝ) : ℂ)) := by
    dsimp [h₁]; rw [rot_conj_v, closedGeodesic1_v,
      show Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_four, Real.sin_pi_div_four], mul_div_assoc']
    push_cast; congr 1; ring_nf; rw [Complex.I_sq]; ring
  let K : SU11 := { u := (c : ℂ), v := Complex.I * (s : ℂ), norm_sq_sub := (by
    rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal]; simp only [← sq]; exact hcs_diff) }
  have hassoc : su11AxisConj1 p * closedGeodesic1 p * (su11AxisConj1 p)⁻¹ = K * h₁ * K⁻¹ := by
    change K * SU11.rot (Real.pi / 4) * closedGeodesic1 p *
      (K * SU11.rot (Real.pi / 4))⁻¹ = _; dsimp [h₁]; group
  have hKu : K.u = (c : ℂ) := rfl
  have hKv : K.v = Complex.I * (s : ℂ) := rfl
  have h1aC : 1 - (p.a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (one_sub_a_sq_pos p).ne'
  have hcs_sumC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 =
      ((Real.sqrt 2 : ℂ) * p.a / Real.sqrt (2 * p.a ^ 2 - 1)) := by exact_mod_cast hcs_sum
  have hcs_diffC : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_diff
  have h2csC : 2 * (c : ℂ) * (s : ℂ) = -(Real.sqrt (2 * p.a ^ 2 - 1) : ℂ)⁻¹ := by
    exact_mod_cast h2cs
  have hs2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hr2sq : (Real.sqrt (2 * p.a ^ 2 - 1) : ℂ) ^ 2 = 2 * (p.a : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt h2a.le
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  rw [hassoc]; constructor
  · simp only [SU11.mul_u, SU11.mul_v, SU11.inv_u, SU11.inv_v, hKu, hKv, hh1_u, hh1_v,
      Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_add]
    push_cast
    rw [show ((c : ℂ) * (((p.a : ℂ) ^ 2 + Complex.I) / (1 - (p.a : ℂ) ^ 2)) +
          Complex.I * s * (Real.sqrt 2 * p.a / (1 - (p.a : ℂ) ^ 2))) * c +
          ((c : ℂ) * (Real.sqrt 2 * p.a / (1 - (p.a : ℂ) ^ 2)) +
            Complex.I * s * (((p.a : ℂ) ^ 2 + -Complex.I) / (1 - (p.a : ℂ) ^ 2))) *
          -(-Complex.I * s) =
        (((c : ℂ) ^ 2 - (s : ℂ) ^ 2) * (p.a : ℂ) ^ 2 +
          Complex.I * (((c : ℂ) ^ 2 + (s : ℂ) ^ 2) +
            (2 * (c : ℂ) * (s : ℂ)) * (Real.sqrt 2 * p.a))) / (1 - (p.a : ℂ) ^ 2) by
        field_simp [h1aC]; ring_nf; rw [Complex.I_sq, hI3]; ring,
      hcs_diffC, hcs_sumC, h2csC, one_mul,
      show (Real.sqrt 2 : ℂ) * p.a / Real.sqrt (2 * p.a ^ 2 - 1) +
        -(Real.sqrt (2 * p.a ^ 2 - 1) : ℂ)⁻¹ * (Real.sqrt 2 * p.a) = 0 by ring,
      mul_zero, add_zero]
  · simp only [SU11.mul_u, SU11.mul_v, SU11.inv_u, SU11.inv_v, hKu, hKv, hh1_u, hh1_v,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_add]
    push_cast
    rw [show ((c : ℂ) * (((p.a : ℂ) ^ 2 + Complex.I) / (1 - (p.a : ℂ) ^ 2)) +
          Complex.I * s * (Real.sqrt 2 * p.a / (1 - (p.a : ℂ) ^ 2))) * -(Complex.I * s) +
          ((c : ℂ) * (Real.sqrt 2 * p.a / (1 - (p.a : ℂ) ^ 2)) +
            Complex.I * s * (((p.a : ℂ) ^ 2 + -Complex.I) / (1 - (p.a : ℂ) ^ 2))) * c =
        (((c : ℂ) ^ 2 + (s : ℂ) ^ 2) * (Real.sqrt 2 * p.a) +
          (2 * (c : ℂ) * (s : ℂ))) / (1 - (p.a : ℂ) ^ 2) by
        field_simp [h1aC]; ring_nf; rw [Complex.I_sq]; ring,
      hcs_sumC, h2csC]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr hs2a]
    linear_combination (p.a : ℂ) ^ 2 * hs2sq - hr2sq

theorem su11ToPSL_closedGeodesic1_eq_conj_dilation (p : AdmissibleParam) :
    let σ := su11ToPSL (su11AxisConj1 p)⁻¹
    su11ToPSL (closedGeodesic1 p) =
      σ * ↑(Matrix.SpecialLinearGroup.dilation (fnLength12 p.a)) * σ⁻¹ := by
  intro σ
  have h2a : 0 < 2 * p.a ^ 2 - 1 := by linarith [p.half_lt_a_sq]
  have h1a : 1 - p.a ^ 2 ≠ 0 := (one_sub_a_sq_pos p).ne'
  have hsqrt : Real.sqrt ((p.a ^ 2 / (1 - p.a ^ 2)) ^ 2 - 1) =
      Real.sqrt (2 * p.a ^ 2 - 1) / (1 - p.a ^ 2) := by
    rw [show (p.a ^ 2 / (1 - p.a ^ 2)) ^ 2 - 1 = (2 * p.a ^ 2 - 1) / (1 - p.a ^ 2) ^ 2 by
        field_simp [h1a]; ring,
      Real.sqrt_div h2a.le, Real.sqrt_sq (one_sub_a_sq_pos p).le]
  have hexp : Real.exp (fnLength12 p.a / 2) =
      (p.a ^ 2 + Real.sqrt (2 * p.a ^ 2 - 1)) / (1 - p.a ^ 2) := by
    rw [fnLength12_def, show 2 * Real.arcosh (p.a ^ 2 / (1 - p.a ^ 2)) / 2 =
        Real.arcosh (p.a ^ 2 / (1 - p.a ^ 2)) by ring,
      Real.exp_arcosh (fnLength12_arg_gt_one p).le, hsqrt, add_div]
  have hconj := su11AxisConj1_conj_closedGeodesic1 p
  have hdil : su11ToPSL (su11AxisConj1 p * closedGeodesic1 p * (su11AxisConj1 p)⁻¹) =
      ↑(Matrix.SpecialLinearGroup.dilation (fnLength12 p.a)) := by
    refine su11ToPSL_eq_dilation_of_ofReal hconj.1 hconj.2 ?_ ?_
    · have hne : p.a ^ 2 - Real.sqrt (2 * p.a ^ 2 - 1) ≠ 0 := fun h ↦ by
        have hsq : p.a ^ 4 = 2 * p.a ^ 2 - 1 := by
          have := congrArg (· ^ 2) (eq_of_sub_eq_zero h)
          rwa [← pow_mul, Real.sq_sqrt h2a.le] at this
        exact h1a (by nlinarith [sq_nonneg (p.a ^ 2 - 1)])
      rw [← sub_div]; exact div_ne_zero hne h1a
    · have hprod : (p.a ^ 2 + Real.sqrt (2 * p.a ^ 2 - 1)) *
          (p.a ^ 2 - Real.sqrt (2 * p.a ^ 2 - 1)) = (1 - p.a ^ 2) ^ 2 := by
        rw [← sq_sub_sq, Real.sq_sqrt h2a.le]; ring
      rw [show fnLength12 p.a = fnLength12 p.a / 2 + fnLength12 p.a / 2 by ring,
        Real.exp_add, ← sq, hexp, ← add_div, ← sub_div, div_div_div_cancel_right₀ h1a, div_pow,
        div_eq_div_iff (pow_ne_zero 2 h1a) (fun h ↦ by
          have := congrArg (· * (p.a ^ 2 + Real.sqrt (2 * p.a ^ 2 - 1))) h
          rw [zero_mul, mul_comm, hprod] at this; exact pow_ne_zero 2 h1a this)]
      linear_combination (p.a ^ 2 + Real.sqrt (2 * p.a ^ 2 - 1)) * hprod
  simp only [map_mul, map_inv] at hdil
  dsimp only [σ]; rw [map_inv, inv_inv, ← hdil]; group

theorem su11ToPSL_closedGeodesic2_eq_conj_dilation (p : AdmissibleParam) :
    let σ := su11ToPSL (SU11.rot (Real.pi / 2) * (su11AxisConj1 p)⁻¹)
    su11ToPSL (closedGeodesic2 p) =
      σ * ↑(Matrix.SpecialLinearGroup.dilation (fnLength12 p.a)) * σ⁻¹ := by
  intro σ
  rw [closedGeodesic2_eq_rot_conj, map_mul, map_mul, map_inv,
    su11ToPSL_closedGeodesic1_eq_conj_dilation]
  dsimp only [σ]; simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv]; group

theorem exists_axis_point_closedGeodesic1 (p : AdmissibleParam) :
    ∃ z : ℍ, dist (su11ToPSL (closedGeodesic1 p) • z) z = fnLength12 p.a := by
  refine ⟨su11ToPSL (su11AxisConj1 p)⁻¹ • UpperHalfPlane.I, ?_⟩
  rw [su11ToPSL_closedGeodesic1_eq_conj_dilation,
    Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I, abs_of_pos (fnLength12_pos p)]

theorem fnLength12_le_dist_closedGeodesic1_smul (p : AdmissibleParam) (z : ℍ) :
    fnLength12 p.a ≤ dist (su11ToPSL (closedGeodesic1 p) • z) z := by
  have h := Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul
    (su11ToPSL (su11AxisConj1 p)⁻¹) (fnLength12 p.a) z
  rwa [← su11ToPSL_closedGeodesic1_eq_conj_dilation, abs_of_pos (fnLength12_pos p)] at h

theorem exists_axis_point_closedGeodesic2 (p : AdmissibleParam) :
    ∃ z : ℍ, dist (su11ToPSL (closedGeodesic2 p) • z) z = fnLength12 p.a := by
  refine ⟨su11ToPSL (SU11.rot (Real.pi / 2) * (su11AxisConj1 p)⁻¹) • UpperHalfPlane.I, ?_⟩
  rw [su11ToPSL_closedGeodesic2_eq_conj_dilation,
    Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I, abs_of_pos (fnLength12_pos p)]

theorem fnLength12_le_dist_closedGeodesic2_smul (p : AdmissibleParam) (z : ℍ) :
    fnLength12 p.a ≤ dist (su11ToPSL (closedGeodesic2 p) • z) z := by
  have h := Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul
    (su11ToPSL (SU11.rot (Real.pi / 2) * (su11AxisConj1 p)⁻¹)) (fnLength12 p.a) z
  rwa [← su11ToPSL_closedGeodesic2_eq_conj_dilation, abs_of_pos (fnLength12_pos p)] at h

/-- Two admissible parameter points give marking-equivalent Fuchsian groups if there exists
`γ ∈ PSL(2, ℝ)` conjugating `genPSL p₁ k` to `genPSL p₂ k` for all `k ∈ Fin 4`
(`RieSurfKin.tex:237-241`). -/
def MarkingEquiv (p₁ p₂ : AdmissibleParam) : Prop :=
  ∃ γ : PSL(2, ℝ), ∀ k : Fin 4, genPSL p₂ k = γ * genPSL p₁ k * γ⁻¹

theorem markingEquiv_def (p₁ p₂ : AdmissibleParam) :
    MarkingEquiv p₁ p₂ ↔
      ∃ γ : PSL(2, ℝ), ∀ k : Fin 4, genPSL p₂ k = γ * genPSL p₁ k * γ⁻¹ := Iff.rfl

@[simp]
theorem markingEquiv_iff (p₁ p₂ : AdmissibleParam) :
    MarkingEquiv p₁ p₂ ↔
      ∃ γ : PSL(2, ℝ), ∀ k : Fin 4, genPSL p₂ k = γ * genPSL p₁ k * γ⁻¹ := Iff.rfl

theorem equivalence_markingEquiv : Equivalence MarkingEquiv where
  refl _ := ⟨1, fun _ ↦ by simp⟩
  symm := by rintro _ _ ⟨γ, hγ⟩; refine ⟨γ⁻¹, fun k ↦ ?_⟩; rw [hγ k]; group
  trans := by rintro _ _ _ ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩; refine ⟨γ₂ * γ₁, fun k ↦ ?_⟩; rw [h₂ k, h₁ k]; group

private theorem abs_trace_eq_of_su11ToPSL_conj {g₁ g₂ : SU11} {γ : PSL(2, ℝ)}
    (hconj : su11ToPSL g₂ = γ * su11ToPSL g₁ * γ⁻¹) : |g₂.trace| = |g₁.trace| := by
  obtain ⟨C, rfl⟩ := QuotientGroup.mk_surjective γ
  let A₁ := SU11.sl2RealEquivSU11.symm g₁
  let A₂ := SU11.sl2RealEquivSU11.symm g₂
  have hmk : ((C * A₁ * C⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = (A₂ : PSL(2, ℝ)) := by
    change (↑C : PSL(2, ℝ)) * (↑A₁ : PSL(2, ℝ)) * (↑C : PSL(2, ℝ))⁻¹ = (↑A₂ : PSL(2, ℝ))
    rw [← su11ToPSL_apply, ← su11ToPSL_apply, hconj]
  have htr (g : SU11) :
      g.trace = ((SU11.sl2RealEquivSU11.symm g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have ht := SU11.trace_sl2RealEquivSU11 (SU11.sl2RealEquivSU11.symm g)
    rwa [MulEquiv.apply_symm_apply] at ht
  rw [htr g₂, htr g₁]
  change |((A₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| =
    |((A₁ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace|
  rcases (Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff).mp hmk with h | h
  · rw [h, Matrix.SpecialLinearGroup.trace_mul_mul_inv]
  · rw [h, SpecialLinearGroup.coe_neg, Matrix.trace_neg,
      Matrix.SpecialLinearGroup.trace_mul_mul_inv, abs_neg]

theorem MarkingEquiv.closedGeodesic1_trace_abs_eq {p₁ p₂ : AdmissibleParam}
    (h : MarkingEquiv p₁ p₂) : |(closedGeodesic1 p₂).trace| = |(closedGeodesic1 p₁).trace| := by
  obtain ⟨γ, hγ⟩ := h
  refine abs_trace_eq_of_su11ToPSL_conj (γ := γ) ?_
  rw [closedGeodesic1_def, closedGeodesic1_def, map_mul, map_inv, map_mul, map_inv,
    ← genPSL_zero, ← genPSL_one, ← genPSL_zero, ← genPSL_one, hγ 0, hγ 1]; group

theorem MarkingEquiv.closedGeodesic2_trace_abs_eq {p₁ p₂ : AdmissibleParam}
    (h : MarkingEquiv p₁ p₂) : |(closedGeodesic2 p₂).trace| = |(closedGeodesic2 p₁).trace| := by
  obtain ⟨γ, hγ⟩ := h
  refine abs_trace_eq_of_su11ToPSL_conj (γ := γ) ?_
  rw [closedGeodesic2_def, closedGeodesic2_def, map_mul, map_inv, map_mul, map_inv,
    ← genPSL_two, ← genPSL_three, ← genPSL_two, ← genPSL_three, hγ 2, hγ 3]; group

theorem MarkingEquiv.closedGeodesic3_trace_abs_eq {p₁ p₂ : AdmissibleParam}
    (h : MarkingEquiv p₁ p₂) : |(closedGeodesic3 p₂).trace| = |(closedGeodesic3 p₁).trace| := by
  obtain ⟨γ, hγ⟩ := h
  refine abs_trace_eq_of_su11ToPSL_conj (γ := γ) ?_
  simp only [closedGeodesic3_def, map_mul, map_inv, ← genPSL_zero, ← genPSL_one, ← genPSL_two,
    ← genPSL_three, hγ 0, hγ 1, hγ 2, hγ 3]; group

theorem MarkingEquiv.a_eq {p₁ p₂ : AdmissibleParam} (h : MarkingEquiv p₁ p₂) : p₁.a = p₂.a := by
  have htr := h.closedGeodesic1_trace_abs_eq
  have htr_pos (p : AdmissibleParam) :
      |(closedGeodesic1 p).trace| = 2 * p.a ^ 2 / (1 - p.a ^ 2) := by
    rw [closedGeodesic1_trace,
      abs_of_pos (div_pos (mul_pos two_pos (sq_pos_of_pos p.a_pos)) (one_sub_a_sq_pos p))]
  rw [htr_pos p₁, htr_pos p₂, mul_div_assoc, mul_div_assoc] at htr
  have hq : p₁.a ^ 2 / (1 - p₁.a ^ 2) = p₂.a ^ 2 / (1 - p₂.a ^ 2) := by linarith
  rw [div_eq_div_iff (one_sub_a_sq_pos p₁).ne' (one_sub_a_sq_pos p₂).ne'] at hq
  have hsq : p₁.a ^ 2 = p₂.a ^ 2 := by linarith
  nlinarith [p₁.a_pos, p₂.a_pos]

theorem MarkingEquiv.fnLength12_eq {p₁ p₂ : AdmissibleParam} (h : MarkingEquiv p₁ p₂) :
    fnLength12 p₁.a = fnLength12 p₂.a := by rw [h.a_eq]

theorem MarkingEquiv.fnLength3_eq {p₁ p₂ : AdmissibleParam} (h : MarkingEquiv p₁ p₂) :
    fnLength3 p₁.a = fnLength3 p₂.a := by rw [h.a_eq]

end TracesAxesAndMarking

end Papers.arxiv_1608_05340

end
