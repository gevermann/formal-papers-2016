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

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1608_05340.CanonicalVariables
public import Papers.arxiv_1608_05340.Defs

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1608_05340.IsoperimetricOrbits

/-!
# `su(1,1)` Discrete-Series Quantization and Weil--Petersson Area Spectrum

Formalization of the positive discrete-series representation `D_j^+` (`1 / 2 ≤ j`) of
`su(1,1)` on `ℓ²(ℕ, ℂ)` and the resulting discrete Weil--Petersson area spectrum at minimal spin
`j = 1 / 2` from §3.3, §4, and Appendix B of Nazarenko & Kulinich (`arXiv:1608.05340`), under
standard Lean axioms.

## Main declarations

* Hilbert space, basis, & dense core: `DiscreteSeriesHilbert`, `ketVec`, `orthonormal_ketVec`,
  `ketFiniteSpan`, `orthogonal_ketFiniteSpan_eq_bot`, `ketHilbertBasis`, `dense_ketFiniteSpan`,
  `ket`, `ketCoreBasis`.
* `su(1,1)` ladder, Casimir, & WP-area operators: `J0Op`, `JPlusOp`, `JMinusOp`, `casimirOp`,
  `areaWPOp`, exact Appendix B formulas (`J0Op_ket_eq_m`, `JPlusOp_ket_eq_m`,
  `JMinusOp_ket_eq_m`, `casimirOp_eq_smul_id`), Lie brackets & `IsSl2Triple`
  (`lie_J0Op_JPlusOp`, `lie_J0Op_JMinusOp`, `lie_JPlusOp_JMinusOp`,
  `isSl2Triple_discreteSeries`).
* Formal adjointness, real `su(1,1)` generators, & irreducibility: `J0Op_symmetric`,
  `JPlusOp_adjoint_JMinusOp`, `casimirOp_symmetric`, `K0Op`, `K1Op`, `K2Op` (skew-adjoint
  generators satisfying `[K0, K1] = K2`, `[K1, K2] = -K0`, `[K2, K0] = K1`),
  `submodule_eq_bot_or_top_of_invariant`, and positive-spin restriction checks
  (`negativeSpin_stepUp_radicand_neg`, `negativeSeries_eigenvalue_neg`,
  `JPlusOp_ket_zero_eq_zero_of_neg`).
* Minimal spin `j = 1 / 2` spectrum: `casimirOp_half`, `areaWPOp_half_ket`,
  `areaWPOp_half_eigenvalue_pos`, `areaWPOp_half_eigenvalue_eq_naive_add`,
  `areaWPOp_half_spectral_lower_bound`, `areaWPOp_half_min_gt_classical`,
  `areaWPOp_half_eigenvalue_gt_classical`, `actionJ_half_min_gt_classical`.

## Source correspondence

* `RieSurfKin.tex:455-462` (`A_WP ~ 4π n` asymptotic quantization estimate).
* `RieSurfKin.tex:484-512` (eqs. (31)–(32) & Casimir `C = J₀² - J_+ J_-`).
* `RieSurfKin.tex:615-631` (eq. (41): minimal spin `j = 1 / 2` spectrum `A_WP = 4π (n + 1/2)`
  and contrast with classical `A_WP(P_reg) = 0`).
* `RieSurfKin.tex:717-732` (Appendix B, eq. (46) & positive-spin restriction).
-/

public section

noncomputable section

open Complex Real
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_1608_05340

/-! ### 1. Canonical Hilbert Space `ℓ²(ℕ, ℂ)` and Dense Core -/

section HilbertCore

/-- Canonical separable Hilbert space `ℓ²(ℕ, ℂ)` carrying the positive discrete series. -/
abbrev DiscreteSeriesHilbert := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard orthonormal basis vector `|n⟩` in `ℓ²(ℕ, ℂ)`. -/
def ketVec (n : ℕ) : DiscreteSeriesHilbert := lp.single 2 n (1 : ℂ)

theorem ketVec_def (n : ℕ) : ketVec n = lp.single 2 n (1 : ℂ) := by rfl

@[simp]
theorem ketVec_apply (n m : ℕ) : ketVec n m = if m = n then (1 : ℂ) else 0 := by
  rw [ketVec_def, lp.single_apply, Pi.single_apply]

theorem inner_ketVec_left (n : ℕ) (x : DiscreteSeriesHilbert) : ⟪ketVec n, x⟫_ℂ = x n := by
  rw [ketVec_def, lp.inner_single_left]
  simp

@[simp]
theorem inner_ketVec_ketVec (m n : ℕ) :
    ⟪ketVec m, ketVec n⟫_ℂ = if m = n then (1 : ℂ) else 0 := by
  rw [inner_ketVec_left, ketVec_apply]

theorem orthonormal_ketVec : Orthonormal ℂ ketVec := by
  rw [orthonormal_iff_ite]
  exact inner_ketVec_ketVec

/-- Dense algebraic core spanned by finite linear combinations of `{ketVec n}`. -/
def ketFiniteSpan : Submodule ℂ DiscreteSeriesHilbert := Submodule.span ℂ (Set.range ketVec)

theorem ketFiniteSpan_def : ketFiniteSpan = Submodule.span ℂ (Set.range ketVec) := by rfl

theorem ketVec_mem_ketFiniteSpan (n : ℕ) : ketVec n ∈ ketFiniteSpan := by
  rw [ketFiniteSpan_def]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- The finite-span core has trivial orthogonal complement in `ℓ²(ℕ, ℂ)`. -/
theorem orthogonal_ketFiniteSpan_eq_bot : ketFiniteSpanᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext n
  have h0 := (Submodule.mem_orthogonal ketFiniteSpan x).mp hx (ketVec n)
    (ketVec_mem_ketFiniteSpan n)
  simpa [inner_ketVec_left] using h0

/-- Canonical Hilbert basis `{ketVec n}` of `DiscreteSeriesHilbert`. -/
def ketHilbertBasis : HilbertBasis ℕ ℂ DiscreteSeriesHilbert :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_ketVec orthogonal_ketFiniteSpan_eq_bot

@[simp]
theorem coe_ketHilbertBasis : ⇑ketHilbertBasis = ketVec :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_ketVec orthogonal_ketFiniteSpan_eq_bot

/-- Density of `ketFiniteSpan` in `DiscreteSeriesHilbert`. -/
theorem dense_ketFiniteSpan : ketFiniteSpan.topologicalClosure = ⊤ := by
  have h := ketHilbertBasis.dense_span
  rwa [coe_ketHilbertBasis, ← ketFiniteSpan_def] at h

/-- Basis ket `|j, j + n⟩` viewed as an element of the dense core `ketFiniteSpan`. -/
def ket (n : ℕ) : ketFiniteSpan :=
  ⟨ketVec n, ketVec_mem_ketFiniteSpan n⟩

@[simp]
theorem coe_ket (n : ℕ) : (ket n : DiscreteSeriesHilbert) = ketVec n := by rfl

theorem ket_ne_zero (n : ℕ) : ket n ≠ 0 := by
  intro h
  have h1 : ‖(ket n : DiscreteSeriesHilbert)‖ = 1 := orthonormal_ketVec.norm_eq_one n
  rw [h, ZeroMemClass.coe_zero, norm_zero] at h1
  norm_num at h1

/-- Algebraic Hamel basis `{ket n}` of the dense core `ketFiniteSpan`. -/
def ketCoreBasis : Module.Basis ℕ ℂ ketFiniteSpan :=
  Module.Basis.span orthonormal_ketVec.linearIndependent

@[simp]
theorem ketCoreBasis_apply (n : ℕ) : ketCoreBasis n = ket n :=
  Module.Basis.span_apply orthonormal_ketVec.linearIndependent n

/-- Inner product of dense-core basis elements `⟪ket m, ket n⟫ = δ_{m, n}`. -/
theorem inner_ket_ket (m n : ℕ) :
    ⟪(ket m : DiscreteSeriesHilbert), (ket n : DiscreteSeriesHilbert)⟫_ℂ =
      if m = n then (1 : ℂ) else 0 :=
  inner_ketVec_ketVec m n

end HilbertCore

/-! ### 2. Positive Discrete-Series Operators `J₀, J_±`, Casimir `C`, and `A_WP` -/

section DiscreteSeriesOps

private lemma ladder_radicand_pos {j : ℝ} (hj : 1 / 2 ≤ j) (n : ℕ) :
    0 < ((n : ℝ) + 1) * ((n : ℝ) + 2 * j) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 * j := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_pos h1 h2

/-- Cartan / WP-action generator `J₀ |j, j + n⟩ = (j + n) |j, j + n⟩`
(`RieSurfKin.tex`, eq. (46)). -/
def J0Op (j : ℝ) : Module.End ℂ ketFiniteSpan :=
  ketCoreBasis.constr ℂ fun n ↦ ((j + (n : ℝ) : ℝ) : ℂ) • ket n

/-- Raising operator `J_+ |j, j + n⟩ = √((n + 1)(n + 2j)) |j, j + n + 1⟩`
(`RieSurfKin.tex`, eq. (46)). -/
def JPlusOp (j : ℝ) : Module.End ℂ ketFiniteSpan :=
  ketCoreBasis.constr ℂ fun n ↦
    (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) • ket (n + 1)

/-- Lowering operator `J_- |j, j + n⟩ = √(n(n - 1 + 2j)) |j, j + n - 1⟩`
(`RieSurfKin.tex`, eq. (46)). -/
def JMinusOp (j : ℝ) : Module.End ℂ ketFiniteSpan :=
  ketCoreBasis.constr ℂ fun n ↦ match n with
    | 0 => 0
    | k + 1 => (Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2 * j)) : ℂ) • ket k

theorem J0Op_def (j : ℝ) :
    J0Op j = ketCoreBasis.constr ℂ fun n ↦ ((j + (n : ℝ) : ℝ) : ℂ) • ket n := by rfl

theorem JPlusOp_def (j : ℝ) :
    JPlusOp j = ketCoreBasis.constr ℂ fun n ↦
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) • ket (n + 1) := by rfl

theorem JMinusOp_def (j : ℝ) :
    JMinusOp j = ketCoreBasis.constr ℂ fun n ↦ match n with
      | 0 => 0
      | k + 1 => (Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2 * j)) : ℂ) • ket k := by rfl

@[simp]
theorem J0Op_ket (j : ℝ) (n : ℕ) : J0Op j (ket n) = ((j + (n : ℝ) : ℝ) : ℂ) • ket n := by
  have h := Module.Basis.constr_basis ketCoreBasis ℂ
    (fun k ↦ ((j + (k : ℝ) : ℝ) : ℂ) • ket k) n
  simpa only [← J0Op_def, ketCoreBasis_apply] using h

@[simp]
theorem JPlusOp_ket (j : ℝ) (n : ℕ) :
    JPlusOp j (ket n) =
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) • ket (n + 1) := by
  have h := Module.Basis.constr_basis ketCoreBasis ℂ
    (fun k ↦ (Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2 * j)) : ℂ) • ket (k + 1)) n
  simpa only [← JPlusOp_def, ketCoreBasis_apply] using h

@[simp]
theorem JMinusOp_ket_zero (j : ℝ) : JMinusOp j (ket 0) = 0 := by
  rw [JMinusOp_def, ← ketCoreBasis_apply, Module.Basis.constr_basis]

@[simp]
theorem JMinusOp_ket_succ (j : ℝ) (n : ℕ) :
    JMinusOp j (ket (n + 1)) =
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) • ket n := by
  rw [JMinusOp_def, ← ketCoreBasis_apply, Module.Basis.constr_basis]

/-- Eq. (46) (`J₀`) written in terms of the `J₀`-eigenvalue `m = j + n`. -/
theorem J0Op_ket_eq_m {j m : ℝ} {n : ℕ} (hm : m = j + (n : ℝ)) :
    J0Op j (ket n) = (m : ℂ) • ket n := by
  rw [hm, J0Op_ket]

/-- Eq. (46) (`J_+`) in terms of `m = j + n`:
`J_+ |j, m⟩ = √((m - j + 1)(m + j)) |j, m + 1⟩`. -/
theorem JPlusOp_ket_eq_m {j m : ℝ} {n : ℕ} (hm : m = j + (n : ℝ)) :
    JPlusOp j (ket n) = (Real.sqrt ((m - j + 1) * (m + j)) : ℂ) • ket (n + 1) := by
  rw [JPlusOp_ket, hm]
  congr 3
  ring

/-- Eq. (46) (`J_-`) in terms of `m = j + n`:
`J_- |j, m⟩ = √((m - j)(m + j - 1)) |j, m - 1⟩`. -/
theorem JMinusOp_ket_eq_m {j m : ℝ} {n : ℕ} (hm : m = j + (n : ℝ)) :
    JMinusOp j (ket n) = (Real.sqrt ((m - j) * (m + j - 1)) : ℂ) • ket (n - 1) := by
  cases n with
  | zero =>
    have hmj : m - j = 0 := by rw [hm, Nat.cast_zero, add_zero, sub_self]
    simp [hmj]
  | succ k =>
    rw [JMinusOp_ket_succ, Nat.succ_sub_one, hm, Nat.cast_succ]
    congr 3
    ring

/-- Symmetrized `su(1,1)` Casimir operator `C = J₀² - (1/2)(J_+ J_- + J_- J_+)`
(`RieSurfKin.tex:508`, eq. (46)). -/
def casimirOp (j : ℝ) : Module.End ℂ ketFiniteSpan :=
  J0Op j * J0Op j - (1 / 2 : ℂ) • (JPlusOp j * JMinusOp j + JMinusOp j * JPlusOp j)

theorem casimirOp_def (j : ℝ) :
    casimirOp j =
      J0Op j * J0Op j - (1 / 2 : ℂ) • (JPlusOp j * JMinusOp j + JMinusOp j * JPlusOp j) := by
  rfl

/-- Quantized Weil--Petersson area operator `A_WP = 4π J₀` (`RieSurfKin.tex`, eqs. (26), (41)). -/
def areaWPOp (j : ℝ) : Module.End ℂ ketFiniteSpan :=
  ((4 * Real.pi : ℝ) : ℂ) • J0Op j

theorem areaWPOp_def (j : ℝ) : areaWPOp j = ((4 * Real.pi : ℝ) : ℂ) • J0Op j := by rfl

@[simp]
theorem areaWPOp_ket (j : ℝ) (n : ℕ) :
    areaWPOp j (ket n) = ((4 * Real.pi * (j + (n : ℝ)) : ℝ) : ℂ) • ket n := by
  rw [areaWPOp_def, LinearMap.smul_apply, J0Op_ket, smul_smul, ← Complex.ofReal_mul]

end DiscreteSeriesOps

/-! ### 3. Casimir Eigenvalue, `sl₂` Triple, Adjointness, `su(1,1)`, and Irreducibility -/

section AlgebraAndIrreducibility

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma end_ext_ket {A B : Module.End ℂ ketFiniteSpan} (h : ∀ n : ℕ, A (ket n) = B (ket n)) :
    A = B :=
  ketCoreBasis.ext fun n ↦ by simpa only [ketCoreBasis_apply] using h n

private lemma mul_ket {A B : Module.End ℂ ketFiniteSpan} (x : ketFiniteSpan) :
    (A * B) x = A (B x) := rfl

private lemma sqrt_mul_sqrt_ladder {j : ℝ} (hj : 1 / 2 ≤ j) (n : ℕ) :
    (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) *
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) =
      ((((n : ℝ) + 1) * ((n : ℝ) + 2 * j) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ladder_radicand_pos hj n).le]

theorem casimirOp_ket {j : ℝ} (hj : 1 / 2 ≤ j) (n : ℕ) :
    casimirOp j (ket n) = ((j * (j - 1) : ℝ) : ℂ) • ket n := by
  rw [casimirOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_ket,
    mul_ket, mul_ket, J0Op_ket, map_smul, J0Op_ket, smul_smul]
  cases n with
  | zero =>
    rw [JMinusOp_ket_zero, map_zero, zero_add, JPlusOp_ket, map_smul, JMinusOp_ket_succ,
      smul_smul, smul_smul, mul_assoc, sqrt_mul_sqrt_ladder hj 0, ← sub_smul]
    congr 1
    push_cast
    ring
  | succ k =>
    rw [JMinusOp_ket_succ, map_smul, JPlusOp_ket, JPlusOp_ket, map_smul, JMinusOp_ket_succ,
      smul_smul, smul_smul, sqrt_mul_sqrt_ladder hj k, sqrt_mul_sqrt_ladder hj (k + 1),
      ← add_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring

/-- Casimir identity `C = j(j - 1) I` on `D_j^+` (`RieSurfKin.tex`, eq. (46)). -/
theorem casimirOp_eq_smul_id {j : ℝ} (hj : 1 / 2 ≤ j) :
    casimirOp j = ((j * (j - 1) : ℝ) : ℂ) • LinearMap.id :=
  end_ext_ket fun n ↦ by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using casimirOp_ket hj n

/-- `[J₀, J_+] = J_+` (`RieSurfKin.tex`, eq. (31), under Dirac quantization). -/
theorem lie_J0Op_JPlusOp (j : ℝ) : ⁅J0Op j, JPlusOp j⁆ = JPlusOp j := by
  refine end_ext_ket fun n ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, mul_ket, mul_ket, JPlusOp_ket, map_smul, J0Op_ket,
    J0Op_ket, map_smul, JPlusOp_ket, smul_smul, smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- `[J₀, J_-] = -J_-` (`RieSurfKin.tex`, eq. (31), under Dirac quantization). -/
theorem lie_J0Op_JMinusOp (j : ℝ) : ⁅J0Op j, JMinusOp j⁆ = -JMinusOp j := by
  refine end_ext_ket fun n ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.neg_apply, mul_ket, mul_ket]
  cases n with
  | zero => simp
  | succ k =>
    rw [JMinusOp_ket_succ, map_smul, J0Op_ket, J0Op_ket, map_smul, JMinusOp_ket_succ, smul_smul,
      smul_smul, ← sub_smul, ← neg_smul]
    congr 1
    push_cast
    ring

/-- `[J_+, J_-] = -2 J₀` (`RieSurfKin.tex`, eq. (31), under Dirac quantization). -/
theorem lie_JPlusOp_JMinusOp {j : ℝ} (hj : 1 / 2 ≤ j) :
    ⁅JPlusOp j, JMinusOp j⁆ = (-2 : ℂ) • J0Op j := by
  refine end_ext_ket fun n ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply, mul_ket, mul_ket, J0Op_ket,
    smul_smul]
  cases n with
  | zero =>
    rw [JMinusOp_ket_zero, map_zero, JPlusOp_ket, map_smul, JMinusOp_ket_succ, smul_smul,
      sqrt_mul_sqrt_ladder hj 0, zero_sub, ← neg_smul]
    congr 1
    push_cast
    ring
  | succ k =>
    rw [JMinusOp_ket_succ, map_smul, JPlusOp_ket, JPlusOp_ket, map_smul, JMinusOp_ket_succ,
      smul_smul, smul_smul, sqrt_mul_sqrt_ladder hj k, sqrt_mul_sqrt_ladder hj (k + 1),
      ← sub_smul]
    congr 1
    push_cast
    ring

/-- The scaled generators `(2 J₀, J_+, -J_-)` form an `sl₂` triple on `ketFiniteSpan`. -/
theorem isSl2Triple_discreteSeries {j : ℝ} (hj : 1 / 2 ≤ j) :
    IsSl2Triple (2 • J0Op j) (JPlusOp j) (-JMinusOp j) where
  h_ne_zero := by
    intro h0
    have hket := congr($h0 (ket 0))
    rw [LinearMap.smul_apply, two_smul, J0Op_ket, LinearMap.zero_apply, ← add_smul] at hket
    rcases smul_eq_zero.mp hket with hc | hk
    · have hjpos : (2 : ℝ) * j ≠ 0 := by linarith
      apply hjpos
      have hcast : ((j + (0 : ℕ) : ℝ) : ℂ) + ((j + (0 : ℕ) : ℝ) : ℂ) = ((2 * j : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_eq_zero] at hc
      exact hc
    · exact ket_ne_zero 0 hk
  lie_e_f := by
    rw [lie_neg, lie_JPlusOp_JMinusOp hj, neg_smul, neg_neg]
    ext x
    simp [two_smul]
  lie_h_e_nsmul := by rw [nsmul_lie, lie_J0Op_JPlusOp]
  lie_h_f_nsmul := by rw [nsmul_lie, lie_neg, lie_J0Op_JMinusOp, neg_neg, smul_neg, neg_neg]

private lemma inner_adjoint_of_ket {A B : Module.End ℂ ketFiniteSpan}
    (hket : ∀ m n : ℕ,
      ⟪(A (ket m) : DiscreteSeriesHilbert), (ket n : DiscreteSeriesHilbert)⟫_ℂ =
        ⟪(ket m : DiscreteSeriesHilbert), (B (ket n) : DiscreteSeriesHilbert)⟫_ℂ)
    (u v : ketFiniteSpan) :
    ⟪(A u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      ⟪(u : DiscreteSeriesHilbert), (B v : DiscreteSeriesHilbert)⟫_ℂ := by
  suffices hleft : ∀ m : ℕ, ∀ w : ketFiniteSpan,
      ⟪(A (ket m) : DiscreteSeriesHilbert), (w : DiscreteSeriesHilbert)⟫_ℂ =
        ⟪(ket m : DiscreteSeriesHilbert), (B w : DiscreteSeriesHilbert)⟫_ℂ by
    set f : ℕ →₀ ℂ := ketCoreBasis.repr u
    have hu : u = ketCoreBasis.repr.symm f := (ketCoreBasis.repr.symm_apply_apply u).symm
    rw [hu]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, inner_add_left,
        inner_add_left, ih₁, ih₂]
    | single m c =>
      have hsingle : ketCoreBasis.repr.symm (Finsupp.single m c) = c • ket m := by
        rw [← Finsupp.smul_single_one, map_smul, ← ketCoreBasis_apply]
        congr 1
      rw [hsingle, map_smul, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
        inner_smul_left, hleft m v]
  intro m w
  set g : ℕ →₀ ℂ := ketCoreBasis.repr w
  have hw : w = ketCoreBasis.repr.symm g := (ketCoreBasis.repr.symm_apply_apply w).symm
  rw [hw]
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, inner_add_right,
      inner_add_right, ih₁, ih₂]
  | single n c =>
    have hsingle : ketCoreBasis.repr.symm (Finsupp.single n c) = c • ket n := by
      rw [← Finsupp.smul_single_one, map_smul, ← ketCoreBasis_apply]
      congr 1
    rw [hsingle, map_smul, Submodule.coe_smul, Submodule.coe_smul, inner_smul_right,
      inner_smul_right, hket m n]

/-- Formal self-adjointness of `J₀` on `ketFiniteSpan`. -/
theorem J0Op_symmetric (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(J0Op j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      ⟪(u : DiscreteSeriesHilbert), (J0Op j v : DiscreteSeriesHilbert)⟫_ℂ := by
  refine inner_adjoint_of_ket (fun m n ↦ ?_) u v
  rw [J0Op_ket, J0Op_ket, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, inner_ket_ket]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Formal adjointness `J_+† = J_-` on `ketFiniteSpan`. -/
theorem JPlusOp_adjoint_JMinusOp (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(JPlusOp j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      ⟪(u : DiscreteSeriesHilbert), (JMinusOp j v : DiscreteSeriesHilbert)⟫_ℂ := by
  refine inner_adjoint_of_ket (fun m n ↦ ?_) u v
  cases n with
  | zero =>
    rw [JPlusOp_ket, JMinusOp_ket_zero, Submodule.coe_zero, inner_zero_right,
      Submodule.coe_smul, inner_smul_left, inner_ket_ket]
    simp
  | succ k =>
    rw [JPlusOp_ket, JMinusOp_ket_succ, Submodule.coe_smul, Submodule.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_ket_ket,
      inner_ket_ket]
    have hiff : m + 1 = k + 1 ↔ m = k := Nat.add_right_cancel_iff
    split_ifs with h1 h2 h2
    · exact (hiff.mp h1 ▸ rfl)
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp

/-- Formal adjointness `J_-† = J_+` on `ketFiniteSpan`. -/
theorem JMinusOp_adjoint_JPlusOp (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(JMinusOp j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      ⟪(u : DiscreteSeriesHilbert), (JPlusOp j v : DiscreteSeriesHilbert)⟫_ℂ := by
  rw [← inner_conj_symm, ← JPlusOp_adjoint_JMinusOp j v u, inner_conj_symm]

/-- Formal self-adjointness of the Casimir operator `C` on `ketFiniteSpan`. -/
theorem casimirOp_symmetric (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(casimirOp j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      ⟪(u : DiscreteSeriesHilbert), (casimirOp j v : DiscreteSeriesHilbert)⟫_ℂ := by
  rw [casimirOp_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_ket,
    Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add]
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, J0Op_symmetric j (J0Op j u) v, J0Op_symmetric j u (J0Op j v),
    JPlusOp_adjoint_JMinusOp j (JMinusOp j u) v, JMinusOp_adjoint_JPlusOp j u (JMinusOp j v),
    JMinusOp_adjoint_JPlusOp j (JPlusOp j u) v, JPlusOp_adjoint_JMinusOp j u (JPlusOp j v),
    map_div₀, map_one, map_ofNat]

/-- Real `su(1,1)` generator `K₀ = -i J₀` on `ketFiniteSpan`. -/
def K0Op (j : ℝ) : Module.End ℂ ketFiniteSpan := -Complex.I • J0Op j

/-- Real `su(1,1)` generator `K₁ = (1/2)(J_+ - J_-)` on `ketFiniteSpan`. -/
def K1Op (j : ℝ) : Module.End ℂ ketFiniteSpan := (1 / 2 : ℂ) • (JPlusOp j - JMinusOp j)

/-- Real `su(1,1)` generator `K₂ = -(i/2)(J_+ + J_-)` on `ketFiniteSpan`. -/
def K2Op (j : ℝ) : Module.End ℂ ketFiniteSpan := -(Complex.I / 2) • (JPlusOp j + JMinusOp j)

theorem K0Op_def (j : ℝ) : K0Op j = -Complex.I • J0Op j := by rfl

theorem K1Op_def (j : ℝ) : K1Op j = (1 / 2 : ℂ) • (JPlusOp j - JMinusOp j) := by rfl

theorem K2Op_def (j : ℝ) : K2Op j = -(Complex.I / 2) • (JPlusOp j + JMinusOp j) := by rfl

/-- Real `su(1,1)` bracket `[K₀, K₁] = K₂`. -/
theorem lie_K0Op_K1Op (j : ℝ) : ⁅K0Op j, K1Op j⁆ = K2Op j := by
  rw [K0Op_def, K1Op_def, K2Op_def, smul_lie, lie_smul, lie_sub, lie_J0Op_JPlusOp,
    lie_J0Op_JMinusOp, sub_neg_eq_add, smul_smul]
  congr 1
  ring

/-- Real `su(1,1)` bracket `[K₁, K₂] = -K₀`. -/
theorem lie_K1Op_K2Op {j : ℝ} (hj : 1 / 2 ≤ j) : ⁅K1Op j, K2Op j⁆ = -K0Op j := by
  rw [K1Op_def, K2Op_def, K0Op_def, smul_lie, lie_smul, sub_lie, lie_add, lie_add, lie_self,
    lie_self, zero_add, add_zero, ← lie_skew (JMinusOp j) (JPlusOp j), lie_JPlusOp_JMinusOp hj,
    sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-- Real `su(1,1)` bracket `[K₂, K₀] = K₁`. -/
theorem lie_K2Op_K0Op (j : ℝ) : ⁅K2Op j, K0Op j⁆ = K1Op j := by
  rw [K2Op_def, K0Op_def, K1Op_def, smul_lie, lie_smul, add_lie,
    ← lie_skew (JPlusOp j) (J0Op j), ← lie_skew (JMinusOp j) (J0Op j),
    lie_J0Op_JPlusOp, lie_J0Op_JMinusOp, neg_neg, smul_smul]
  have hcoeff : -(Complex.I / 2) * -Complex.I = -(1 / 2 : ℂ) := by
    calc -(Complex.I / 2) * -Complex.I = Complex.I ^ 2 / 2 := by ring
      _ = -(1 / 2 : ℂ) := by rw [Complex.I_sq]; ring
  rw [hcoeff, neg_smul, ← smul_neg]
  congr 1
  abel

/-- Skew-adjointness of `K₀` on `ketFiniteSpan`. -/
theorem K0Op_skewAdjoint (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(K0Op j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      -⟪(u : DiscreteSeriesHilbert), (K0Op j v : DiscreteSeriesHilbert)⟫_ℂ := by
  rw [K0Op_def, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
    Submodule.coe_smul, inner_smul_left, inner_smul_right, J0Op_symmetric j u v]
  rw [show (starRingEnd ℂ) (-Complex.I) = Complex.I by simp]
  ring

/-- Skew-adjointness of `K₁` on `ketFiniteSpan`. -/
theorem K1Op_skewAdjoint (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(K1Op j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      -⟪(u : DiscreteSeriesHilbert), (K1Op j v : DiscreteSeriesHilbert)⟫_ℂ := by
  rw [K1Op_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_sub,
    Submodule.coe_sub, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    JPlusOp_adjoint_JMinusOp j u v, JMinusOp_adjoint_JPlusOp j u v]
  simp only [one_div, map_inv₀, map_ofNat]
  ring

/-- Skew-adjointness of `K₂` on `ketFiniteSpan`. -/
theorem K2Op_skewAdjoint (j : ℝ) (u v : ketFiniteSpan) :
    ⟪(K2Op j u : DiscreteSeriesHilbert), (v : DiscreteSeriesHilbert)⟫_ℂ =
      -⟪(u : DiscreteSeriesHilbert), (K2Op j v : DiscreteSeriesHilbert)⟫_ℂ := by
  rw [K2Op_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.add_apply, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_add,
    Submodule.coe_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    JPlusOp_adjoint_JMinusOp j u v, JMinusOp_adjoint_JPlusOp j u v]
  simp only [map_neg, map_div₀, map_ofNat, Complex.conj_I]
  ring

private lemma JMinusOp_pow_ket_eq_zero (j : ℝ) :
    ∀ m i : ℕ, i < m → (JMinusOp j ^ m) (ket i) = 0 := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro i hi
    rw [pow_succ, mul_ket]
    cases i with
    | zero => rw [JMinusOp_ket_zero, map_zero]
    | succ k =>
      rw [JMinusOp_ket_succ, map_smul, ih k (Nat.lt_of_succ_lt_succ hi), smul_zero]

private lemma exists_ne_zero_smul_ket_zero_JMinusOp_pow {j : ℝ} (hj : 1 / 2 ≤ j) (N : ℕ) :
    ∃ α : ℂ, α ≠ 0 ∧ (JMinusOp j ^ N) (ket N) = α • ket 0 := by
  induction N with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ N ih =>
    obtain ⟨α, hα, hpow⟩ := ih
    have hrad := ladder_radicand_pos hj N
    have hc : (Real.sqrt (((N : ℝ) + 1) * ((N : ℝ) + 2 * j)) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
      linarith
    refine ⟨(Real.sqrt (((N : ℝ) + 1) * ((N : ℝ) + 2 * j)) : ℂ) * α, mul_ne_zero hc hα, ?_⟩
    rw [pow_succ, mul_ket, JMinusOp_ket_succ, map_smul, hpow, smul_smul]

private lemma submodule_pow_mem_of_invariant {A : Module.End ℂ ketFiniteSpan}
    {W : Submodule ℂ ketFiniteSpan} (hA : ∀ v ∈ W, A v ∈ W) :
    ∀ (m : ℕ) {v : ketFiniteSpan}, v ∈ W → (A ^ m) v ∈ W := by
  intro m
  induction m with
  | zero => intro v hv; simpa using hv
  | succ m ih => intro v hv; rw [pow_succ', mul_ket]; exact hA _ (ih hv)

private lemma repr_sum_ket (w : ketFiniteSpan) :
    ∑ n ∈ (ketCoreBasis.repr w).support, ketCoreBasis.repr w n • ket n = w := by
  have h := ketCoreBasis.linearCombination_repr w
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [ketCoreBasis_apply] using h

/-- Algebraic irreducibility of `D_j^+` (`1 / 2 ≤ j`) under the `su(1,1)` ladder operators. -/
theorem submodule_eq_bot_or_top_of_invariant {j : ℝ} (hj : 1 / 2 ≤ j)
    (W : Submodule ℂ ketFiniteSpan)
    (hPlus : ∀ v ∈ W, JPlusOp j v ∈ W)
    (hMinus : ∀ v ∈ W, JMinusOp j v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ w ∈ W, w ≠ 0 := by
      by_contra! hall
      exact hbot (Submodule.eq_bot_iff W |>.mpr hall)
    obtain ⟨w, hwW, hw0⟩ := hne
    set c : ℕ →₀ ℂ := ketCoreBasis.repr w
    have hsupp : c.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      intro hc0
      apply hw0
      rw [← ketCoreBasis.repr.symm_apply_apply w, show ketCoreBasis.repr w = 0 from hc0, map_zero]
    set N : ℕ := c.support.max' hsupp
    have hcN : c N ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem c.support hsupp)
    obtain ⟨α, hα, hpowN⟩ := exists_ne_zero_smul_ket_zero_JMinusOp_pow hj N
    have hpow_w : (JMinusOp j ^ N) w = (c N * α) • ket 0 := by
      conv_lhs => rw [← repr_sum_ket w]
      simp only [c, map_sum, map_smul]
      rw [Finset.sum_eq_single N]
      · rw [hpowN, smul_smul]
      · intro i hi hine
        have hlt : i < N := lt_of_le_of_ne (Finset.le_max' c.support i hi) hine
        rw [JMinusOp_pow_ket_eq_zero j N i hlt, smul_zero]
      · intro hNmem; exact absurd (Finset.max'_mem c.support hsupp) hNmem
    have hpow_mem : (JMinusOp j ^ N) w ∈ W := submodule_pow_mem_of_invariant hMinus N hwW
    rw [hpow_w] at hpow_mem
    have hket0 : ket 0 ∈ W := by
      have hsm := W.smul_mem (c N * α)⁻¹ hpow_mem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hcN hα), one_smul] at hsm
    have hket_all : ∀ n : ℕ, ket n ∈ W := by
      intro n
      induction n with
      | zero => exact hket0
      | succ n ih =>
        have hmem := hPlus (ket n) ih
        rw [JPlusOp_ket] at hmem
        have hrad := ladder_radicand_pos hj n
        have hc : (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ) ≠ 0 := by
          rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
          linarith
        have hsm := W.smul_mem ((Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * j)) : ℂ)⁻¹) hmem
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
    rw [Submodule.eq_top_iff']
    intro x
    rw [← repr_sum_ket x]
    exact W.sum_mem fun n _ ↦ W.smul_mem _ (hket_all n)

/-- Appendix B positive-spin restriction (`RieSurfKin.tex:729-731`): for `j ≤ -1/2`, the
`D_j^+` step-up radicand at `n = 0` (`m = j`) is `2j < 0`, so `J_+ |j, j⟩` vanishes and the
`su(1,1)` bracket fails on `|j, j⟩`, while the negative-series eigenvalues `m = j - n` are
strictly negative. -/
theorem negativeSpin_stepUp_radicand_neg {j : ℝ} (hj : j ≤ -1 / 2) :
    (((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2 * j) = 2 * j ∧
      (((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2 * j) < 0 := by
  refine ⟨by norm_num, ?_⟩
  norm_num
  linarith

theorem negativeSeries_eigenvalue_neg {j : ℝ} (hj : j ≤ -1 / 2) (n : ℕ) :
    j - (n : ℝ) < 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem JPlusOp_ket_zero_eq_zero_of_neg {j : ℝ} (hj : j ≤ -1 / 2) :
    JPlusOp j (ket 0) = 0 := by
  have hneg := (negativeSpin_stepUp_radicand_neg hj).2
  rw [JPlusOp_ket, Real.sqrt_eq_zero_of_nonpos hneg.le, Complex.ofReal_zero, zero_smul]

end AlgebraAndIrreducibility

/-! ### 4. Minimal Spin `j = 1 / 2` and Discrete Weil--Petersson Area Spectrum -/

section MinimalSpinSpectrum

/-- Minimal-spin Casimir value `C = -1 / 4` at `j = 1 / 2` (`RieSurfKin.tex:617-618`). -/
theorem casimirOp_half : casimirOp (1 / 2) = (-1 / 4 : ℂ) • LinearMap.id := by
  have h := casimirOp_eq_smul_id (j := (1 / 2 : ℝ)) (le_rfl)
  norm_num at h
  rw [h, neg_div, neg_smul]

/-- Discrete WP-area eigenvalues `A_WP = 4π (n + 1/2)` at `j = 1 / 2` (`RieSurfKin.tex`,
eq. (41)). -/
theorem areaWPOp_half_ket (n : ℕ) :
    areaWPOp (1 / 2) (ket n) = ((4 * Real.pi * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • ket n := by
  rw [areaWPOp_ket]
  congr 2
  ring

theorem areaWPOp_half_eigenvalue_pos (n : ℕ) : 0 < 4 * Real.pi * ((n : ℝ) + 1 / 2) := by
  positivity

theorem areaWPOp_half_eigenvalue_eq_naive_add (n : ℕ) :
    4 * Real.pi * ((n : ℝ) + 1 / 2) = 4 * Real.pi * (n : ℝ) + 2 * Real.pi := by
  ring

/-- Spectral lower bound on the dense core `ketFiniteSpan`:
`2π ‖v‖² ≤ Re ⟪v, A_WP v⟫` for every `v : ketFiniteSpan`. -/
theorem areaWPOp_half_spectral_lower_bound (v : ketFiniteSpan) :
    2 * Real.pi * ‖(v : DiscreteSeriesHilbert)‖ ^ 2 ≤
      (⟪(v : DiscreteSeriesHilbert), (areaWPOp (1 / 2) v : DiscreteSeriesHilbert)⟫_ℂ).re := by
  set c : ℕ →₀ ℂ := ketCoreBasis.repr v
  let s : Finset ℕ := c.support
  have hv_sum : (v : DiscreteSeriesHilbert) = ∑ n ∈ s, c n • ketVec n := by
    have hcoe := congrArg (Subtype.val : ketFiniteSpan → DiscreteSeriesHilbert) (repr_sum_ket v)
    rw [Submodule.coe_sum] at hcoe
    simpa only [Submodule.coe_smul, coe_ket] using hcoe.symm
  have hAv_sum : (areaWPOp (1 / 2) v : DiscreteSeriesHilbert) =
      ∑ n ∈ s, (c n * ((4 * Real.pi * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) • ketVec n := by
    have hmap := congrArg (areaWPOp (1 / 2)) (repr_sum_ket v)
    rw [map_sum] at hmap
    have hcoe := congrArg (Subtype.val : ketFiniteSpan → DiscreteSeriesHilbert) hmap
    rw [Submodule.coe_sum] at hcoe
    simp only [map_smul, areaWPOp_half_ket, smul_smul, Submodule.coe_smul, coe_ket] at hcoe
    simpa only [s, c, mul_comm] using hcoe.symm
  have hnorm_sq : ‖(v : DiscreteSeriesHilbert)‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv_sum, orthonormal_ketVec.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hre_inner :
      (⟪(v : DiscreteSeriesHilbert), (areaWPOp (1 / 2) v : DiscreteSeriesHilbert)⟫_ℂ).re =
        ∑ n ∈ s, (4 * Real.pi * ((n : ℝ) + 1 / 2)) * ‖c n‖ ^ 2 := by
    rw [hv_sum, hAv_sum, orthonormal_ketVec.inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmul : (conj (c n)) * (c n * ((4 * Real.pi * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) =
        (((4 * Real.pi * ((n : ℝ) + 1 / 2)) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm (conj (c n)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      push_cast
      ring
    rw [hmul, Complex.ofReal_re]
  rw [hnorm_sq, hre_inner, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hcoeff : 2 * Real.pi ≤ 4 * Real.pi * ((n : ℝ) + 1 / 2) := by
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖c n‖)

/-- Contrast with classical regular octagon (`RieSurfKin.tex:625-627`): classical
`A_WP(P_reg) = 0` is strictly below the minimal quantum eigenvalue `2π` (`n = 0`). -/
theorem areaWPOp_half_min_gt_classical : areaWP PReg < 2 * Real.pi := by
  rw [areaWP_PReg]
  positivity

/-- Every quantum WP-area eigenvalue `4π (n + 1/2)` strictly exceeds classical `A_WP(P_reg) = 0`. -/
theorem areaWPOp_half_eigenvalue_gt_classical (n : ℕ) :
    areaWP PReg < 4 * Real.pi * ((n : ℝ) + 1 / 2) := by
  rw [areaWP_PReg]
  exact areaWPOp_half_eigenvalue_pos n

/-- Minimal quantum `J₀`-eigenvalue `1 / 2` strictly exceeds classical `J(P_reg) = 0`. -/
theorem actionJ_half_min_gt_classical : actionJ PReg < 1 / 2 := by
  rw [actionJ_PReg]
  norm_num

end MinimalSpinSpectrum

end Papers.arxiv_1608_05340

end
