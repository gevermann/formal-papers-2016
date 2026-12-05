module

public import PaperLib.Analysis.Matrix.Heinz
public import Papers.arxiv_1606_06845.LogConvexAndMeans

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow

/-!
# Dyadic Refinements and Reversals of Heinz and Operator Mean Inequalities

This module formalizes Subsection 3.4 ("Operator versions") of Mohammad Sababheh, *Means refinements
via convexity* (`arXiv:1606.06845v1`), lifting the scalar dyadic convexity and log-convexity
machinery to unitarily invariant matrix seminorms and the Loewner partial order on matrices over any
`RCLike` scalar field `𝕜`:

1. **Heinz operator mean refinements and reversals**: for positive semidefinite `A, B`, arbitrary
   `X`, and any unitarily invariant seminorm `Φ`, convexity of `t ↦ Φ (toEuclideanLin (heinzMean t
   A X B))` yields the `N`-term dyadic Heinz refinement and both the sharp midpoint-doubled and
   literal paper reversals on `[0, 1 / 2]` and `[1 / 2, 1]`.
2. **Frobenius log-convexity and squared Heinz refinement**: multiplicative convexity of the
   Frobenius norm of `Matrix.heinzMean` yields `LogConvexOn` on `[0, 1]` and the repaired `N`-term
   squared Frobenius Heinz inequality, paired with a positive definite `Fin 2` counterexample to the
   paper's literal midpoint coefficient.
3. **Loewner-order operator Young and arithmetic--harmonic refinements and reversals**: via
   functional calculus monotonicity on `A ^ (-1 / 2) * B * A ^ (-1 / 2)` and congruence by
   `A ^ (1 / 2)`, we prove `N`-term operator Young and arithmetic--harmonic refinements and repaired
   `[0, 1 / 2]` and `[1 / 2, 1]` reversals, paired with `Fin 2` counterexamples to the two literal
   domain/weight slips.
4. **One-term Kantorovich operator geometric--harmonic refinement**: using Lagrange primary real
   powers (`Matrix.primaryRpow`) on the generally non-Hermitian Kantorovich operator
   `(4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • 1 + B⁻¹ * A)`, we prove self-adjointness and the Loewner bound
   `weightedHarmonicMean ν A B * K.primaryRpow (min ν (1 - ν)) ≤ weightedGeometricMean ν A B`.

## Main declarations

* Unitarily invariant Heinz norm inequalities:
  `heinz_unitarilyInvariant_refinement`,
  `heinz_unitarilyInvariant_reverse_le_half_sharp`,
  `heinz_unitarilyInvariant_reverse_le_half`,
  `heinz_unitarilyInvariant_reverse_half_le_sharp`,
  `heinz_unitarilyInvariant_reverse_half_le`.
* Frobenius Heinz log-convexity and squared refinement:
  `heinz_frobenius_logConvexOn`,
  `heinz_frobenius_sq_refinement`,
  `exists_heinz_frobenius_sq_literal_false`.
* Loewner-order operator mean refinements and reversals:
  `operator_young_refinement`,
  `operator_arith_harm_refinement`,
  `operator_arith_harm_reverse_le_half`,
  `exists_operator_arith_harm_reverse_first_gt_half_false`,
  `operator_arith_harm_reverse_half_le`,
  `exists_operator_arith_harm_reverse_second_literal_false`.
* Kantorovich operator geometric--harmonic refinement & non-commuting witness:
  `isHermitian_operator_harm_mul_kantorovich_primaryRpow`,
  `operator_geom_harm_kantorovich_refinement`,
  `nonvacuity_operator_inequalities_fin_two`.

## Source correspondence

Read against `arXiv:1606.06845v1` (`arxiv.tex`), Subsection 3.4 (lines 690--796):
* Theorem 3.13 (lines 692--709): `heinz_unitarilyInvariant_refinement`,
  `heinz_unitarilyInvariant_reverse_le_half_sharp`,
  `heinz_unitarilyInvariant_reverse_le_half`,
  `heinz_unitarilyInvariant_reverse_half_le_sharp`,
  `heinz_unitarilyInvariant_reverse_half_le`.
* Proposition 3.14 (lines 715--726): `heinz_frobenius_logConvexOn`.
* Corollary 3.15 (lines 728--734): `heinz_frobenius_sq_refinement`,
  `exists_heinz_frobenius_sq_literal_false`.
* Proposition 3.16 (lines 742--750): `operator_young_refinement`.
* Proposition 3.17 (lines 752--758): `operator_arith_harm_refinement`.
* Proposition 3.18 (lines 760--773): `operator_arith_harm_reverse_le_half`,
  `exists_operator_arith_harm_reverse_first_gt_half_false`,
  `operator_arith_harm_reverse_half_le`,
  `exists_operator_arith_harm_reverse_second_literal_false`.
* Theorem 3.19 (lines 775--795):
  `isHermitian_operator_harm_mul_kantorovich_primaryRpow`,
  `operator_geom_harm_kantorovich_refinement`.

## Formalization Notes

Three mathematical discrepancies (and one non-fatal slackening in Theorem 3.13) occur in
Subsection 3.4 of `arXiv:1606.06845v1`:

1. **Theorem 3.13 (lines 701, 706) vs. Corollary 3.15 (line 731) midpoint factor**: Since
   `f(1 / 2) = 2 ‖A ^ (1 / 2) X B ^ (1 / 2)‖`, `Δ_1 f = 2 (‖A X + X B‖ - 2 ‖A ^ (1 / 2) X
   B ^ (1 / 2)‖)` and `Δ_1 (f ^ 2) = 2 (‖A X + X B‖_2 ^ 2 - 4 ‖A ^ (1 / 2) X B ^ (1 / 2)‖_2 ^ 2)`.
   Omitting `2` in Theorem 3.13 weakens the upper bound (`heinz_unitarilyInvariant_reverse_le_half`,
   `heinz_unitarilyInvariant_reverse_half_le`; sharp forms in `*_sharp`), whereas writing `- 2` in
   place of `- 4` on the left-hand side of Corollary 3.15 fails for `A = B = X = 1` on `Fin 2` at
   `ν = 1 / 2`, `N = 2` (`exists_heinz_frobenius_sq_literal_false`).
2. **Proposition 3.18 first inequality (line 761)**: States `0 ≤ ν ≤ 1` instead of `0 ≤ ν ≤ 1 / 2`
   (compare Corollary 3.6, line 565); refuted on `A = 1`, `B = 3 • 1` (`Fin 2`), `ν = 3 / 4`,
   `N = 1` (`exists_operator_arith_harm_reverse_first_gt_half_false`).
3. **Proposition 3.18 second inequality (line 772)**: Uses denominator `2 ^ (j - 1)` instead of
   `2 ^ j` for the `[0, 1 / 2]` dyadic weights (compare Theorem 2.7, line 224, and Corollary 3.6,
   line 570); refuted on `A = 1`, `B = 3 • 1` (`Fin 2`), `ν = 3 / 4`, `N = 1`
   (`exists_operator_arith_harm_reverse_second_literal_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_1606_06845

open Convex Real Matrix Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

section GeneralDimension

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Heinz Norm Refinements, Reversals, and Frobenius Log-Convexity -/

private lemma unitarilyInvariant_heinzMean_half (A X B : Matrix n n 𝕜)
    (Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    Φ (toEuclideanLin (Matrix.heinzMean (1 / 2) A X B)) =
      2 * Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) := by
  rw [Matrix.heinzMean_half, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smul_eq_mul,
    RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < 2)]

/-- `N`-term dyadic refinement of the Heinz norm inequality for positive semidefinite `A, B`,
arbitrary `X`, and any unitarily invariant seminorm `Φ`. -/
theorem heinz_unitarilyInvariant_refinement {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    let f : ℝ → ℝ := fun t ↦ Φ (toEuclideanLin (Matrix.heinzMean t A X B))
    f ν + ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 ≤
      Φ (toEuclideanLin (A * X + X * B)) := by
  intro f
  have href := convex_refinement_unit_interval
    (hA.convexOn_unitarilyInvariant_heinzMean hB X Φ) N hν
  rw [hA.heinzMean_zero hB X, hA.heinzMean_one hB X] at href
  dsimp only [f]; linarith

/-- Sharp `N`-term reversed Heinz norm inequality on `[0, 1 / 2]` for positive semidefinite `A, B`,
arbitrary `X`, and any unitarily invariant seminorm `Φ`, retaining the exact midpoint factor `2`
before `Φ (toEuclideanLin (A ^ (1 / 2) * X * B ^ (1 / 2)))`. -/
theorem heinz_unitarilyInvariant_reverse_le_half_sharp {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    let f : ℝ → ℝ := fun t ↦ Φ (toEuclideanLin (Matrix.heinzMean t A X B))
    Φ (toEuclideanLin (A * X + X * B)) +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) * sababhehDelta f j (1 - 2 * ν) (1 / 2) 1 ≤
      f ν + 2 * (1 - ν) * (Φ (toEuclideanLin (A * X + X * B)) -
        2 * Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2)))) := by
  intro f
  have hrev := convex_secant_reverse_le_half zero_le_one
    (hA.convexOn_unitarilyInvariant_heinzMean hB X Φ) N hν
  rw [sababhehWeight_one_of_le_half hν,
    sababhehDelta_one_of_lt_one _ hν.1 (by linarith [hν.2]) 0 1] at hrev
  simp only [mul_zero, zero_add, mul_one] at hrev
  rw [hA.heinzMean_zero hB X, hA.heinzMean_one hB X,
    unitarilyInvariant_heinzMean_half A X B Φ] at hrev
  dsimp only [f]; linarith

/-- Reversed `N`-term Heinz norm inequality on `[0, 1 / 2]` in the literal form stated in the
source paper (without the factor `2` before `Φ (toEuclideanLin (A ^ (1 / 2) * X * B ^ (1 / 2)))`).
-/
theorem heinz_unitarilyInvariant_reverse_le_half {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    let f : ℝ → ℝ := fun t ↦ Φ (toEuclideanLin (Matrix.heinzMean t A X B))
    Φ (toEuclideanLin (A * X + X * B)) +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) * sababhehDelta f j (1 - 2 * ν) (1 / 2) 1 ≤
      f ν + 2 * (1 - ν) * (Φ (toEuclideanLin (A * X + X * B)) -
        Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2)))) := by
  intro f
  have hsharp := heinz_unitarilyInvariant_reverse_le_half_sharp hA hB X Φ N hν
  have hΦ0 : 0 ≤ Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) :=
    apply_nonneg Φ _
  dsimp only [f] at hsharp ⊢; nlinarith [hν.2]

/-- Sharp `N`-term reversed Heinz norm inequality on `[1 / 2, 1]` for positive semidefinite `A, B`,
arbitrary `X`, and any unitarily invariant seminorm `Φ`, retaining the exact midpoint factor `2`
before `Φ (toEuclideanLin (A ^ (1 / 2) * X * B ^ (1 / 2)))`. -/
theorem heinz_unitarilyInvariant_reverse_half_le_sharp {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    let f : ℝ → ℝ := fun t ↦ Φ (toEuclideanLin (Matrix.heinzMean t A X B))
    Φ (toEuclideanLin (A * X + X * B)) +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) * sababhehDelta f j (2 - 2 * ν) 0 (1 / 2) ≤
      f ν + 2 * ν * (Φ (toEuclideanLin (A * X + X * B)) -
        2 * Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2)))) := by
  intro f
  have hrev := convex_secant_reverse_half_le_midpoint zero_le_one
    (hA.convexOn_unitarilyInvariant_heinzMean hB X Φ) N hν
  rw [sababhehWeight_one_of_half_le hν] at hrev
  simp only [mul_zero, zero_add, mul_one] at hrev
  rw [hA.heinzMean_zero hB X, hA.heinzMean_one hB X,
    unitarilyInvariant_heinzMean_half A X B Φ] at hrev
  dsimp only [f]; linarith

/-- Reversed `N`-term Heinz norm inequality on `[1 / 2, 1]` in the literal form stated in the
source paper (without the factor `2` before `Φ (toEuclideanLin (A ^ (1 / 2) * X * B ^ (1 / 2)))`).
-/
theorem heinz_unitarilyInvariant_reverse_half_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    let f : ℝ → ℝ := fun t ↦ Φ (toEuclideanLin (Matrix.heinzMean t A X B))
    Φ (toEuclideanLin (A * X + X * B)) +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) * sababhehDelta f j (2 - 2 * ν) 0 (1 / 2) ≤
      f ν + 2 * ν * (Φ (toEuclideanLin (A * X + X * B)) -
        Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2)))) := by
  intro f
  have hsharp := heinz_unitarilyInvariant_reverse_half_le_sharp hA hB X Φ N hν
  have hΦ0 : 0 ≤ Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) :=
    apply_nonneg Φ _
  dsimp only [f] at hsharp ⊢; nlinarith [hν.1]

/-- Logarithmic convexity on `[0, 1]` of the Frobenius (Hilbert--Schmidt) norm of the Heinz
operator mean `ν ↦ ‖Matrix.heinzMean ν A X B‖_F` for positive semidefinite `A, B` and arbitrary
`X`. -/
theorem heinz_frobenius_logConvexOn {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix n n 𝕜) :
    LogConvexOn (Icc (0 : ℝ) 1) (fun ν ↦
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin (Matrix.heinzMean ν A X B))) := by
  refine logConvexOn_iff.mpr ⟨convex_Icc 0 1, fun _ _ ↦ apply_nonneg _ _,
    fun u hu v hv a b ha hb hab ↦ ?_⟩
  simpa only [smul_eq_mul] using hA.frobenius_heinzMean_geom_le hB X hu hv ha hb hab

/-- Repaired squared Frobenius Heinz refinement: for positive semidefinite `A, B`, arbitrary `X`,
`N : ℕ`, and `ν ∈ [0, 1]`, the squared Hilbert--Schmidt norm of `Matrix.heinzMean ν A X B`
satisfies the `N`-term dyadic refinement with midpoint term
`- 4 * F (toEuclideanLin (A ^ (1 / 2) * X * B ^ (1 / 2))) ^ 2`. -/
theorem heinz_frobenius_sq_refinement {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix n n 𝕜) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    let F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
    let f : ℝ → ℝ := fun t ↦ F (toEuclideanLin (Matrix.heinzMean t A X B))
    f ν ^ 2 +
        2 * sababhehWeight 1 ν ^ 2 *
          (F (toEuclideanLin (A * X + X * B)) ^ 2 -
            4 * F (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) ^ 2) +
        ∑ j ∈ Finset.Icc 2 N,
          sababhehWeight j ν * sababhehDelta (fun t ↦ f t ^ 2) j ν 0 1 ≤
      F (toEuclideanLin (A * X + X * B)) ^ 2 := by
  intro F f
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · have hsum : ∑ j ∈ Finset.Icc 2 N,
        sababhehWeight j 1 * sababhehDelta (fun t ↦ f t ^ 2) j 1 0 1 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        rw [sababhehWeight_one hj1, zero_mul]
    rw [sababhehWeight_one le_rfl, hsum]
    dsimp only [f]; rw [hA.heinzMean_one hB X]; linarith
  · have href := logConvex_sq_refinement zero_le_one (heinz_frobenius_logConvexOn hA hB X) N hν
    rw [sababhehDelta_one_of_lt_one _ hν.1 hν1 0 1] at href
    simp only [mul_zero, zero_add, mul_one] at href
    rw [hA.heinzMean_zero hB X, hA.heinzMean_one hB X,
      unitarilyInvariant_heinzMean_half A X B F] at href
    dsimp only [F, f] at href ⊢; linarith

/-! ### Functional Calculus and Congruence Transport for Operator Means -/

private lemma cfc_finset_sum_posDef {X : Matrix n n 𝕜} (hX : X.PosDef) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) :
    cfc (fun y : ℝ ↦ ∑ j ∈ s, g j y) X = ∑ j ∈ s, cfc (g j) X := by
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      (cfc_const (0 : ℝ) X hX.isHermitian.isSelfAdjoint).trans (map_zero _)
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    rw [cfc_add X (g a) (fun y ↦ ∑ j ∈ t, g j y) (hcont _) (hcont _), ih]

private def conjHermitianLinearMap (C : Matrix n n 𝕜) : Matrix n n 𝕜 →ₗ[ℝ] Matrix n n 𝕜 where
  toFun M := C * M * Cᴴ
  map_add' P Q := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c P := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [DecidableEq n] in
private lemma conjHermitian_mono (C : Matrix n n 𝕜) {P Q : Matrix n n 𝕜} (hPQ : P ≤ Q) :
    conjHermitianLinearMap C P ≤ conjHermitianLinearMap C Q := by
  rw [Matrix.le_iff] at hPQ ⊢
  change (C * Q * Cᴴ - C * P * Cᴴ).PosSemidef
  have hsub : C * Q * Cᴴ - C * P * Cᴴ = C * (Q - P) * Cᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hPQ.mul_mul_conjTranspose_same C

private lemma posDef_whitened_props {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    let C := A ^ ((1 : ℝ) / 2)
    let S := A ^ (-(1 : ℝ) / 2)
    let X := S * B * S
    C.PosDef ∧ S.PosDef ∧ X.PosDef ∧ C * S = 1 ∧ S * C = 1 ∧
      conjHermitianLinearMap C 1 = A ∧ conjHermitianLinearMap C X = B := by
  intro C S X
  have hC : C.PosDef := hA.rpow_posDef ((1 : ℝ) / 2)
  have hS : S.PosDef := hA.rpow_posDef (-(1 : ℝ) / 2)
  have hCS : C * S = 1 := by
    dsimp only [C, S]
    rw [← CFC.rpow_add hA.isUnit, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  have hSC : S * C = 1 := by
    dsimp only [C, S]
    rw [← CFC.rpow_add hA.isUnit, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  have hCC : C * C = A := by
    dsimp only [C]
    rw [← CFC.rpow_add hA.isUnit, add_halves, CFC.rpow_one A hA.posSemidef.nonneg]
  have hX : X.PosDef := by
    have hSstar : IsUnit Sᴴ := by rw [hS.isHermitian.eq]; exact hS.isUnit
    have heq : X = (Sᴴ)ᴴ * B * Sᴴ := by
      dsimp only [X]; rw [conjTranspose_conjTranspose, hS.isHermitian.eq]
    exact heq ▸ hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSstar)
  have hC1 : conjHermitianLinearMap C 1 = A := by
    change C * 1 * Cᴴ = A; rw [Matrix.mul_one, hC.isHermitian.eq, hCC]
  have hCX : conjHermitianLinearMap C X = B := by
    change C * (S * B * S) * Cᴴ = B
    calc C * (S * B * S) * Cᴴ
        = (C * S) * B * (S * C) := by rw [hC.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hCS, hSC, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hC, hS, hX, hCS, hSC, hC1, hCX⟩

private lemma cfc_weightedHarmonic_second_diff {X : Matrix n n 𝕜} (hX : X.PosDef)
    {u v w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (c : ℝ) :
    c • (Matrix.weightedHarmonicMean u 1 X + Matrix.weightedHarmonicMean v 1 X -
        (2 : ℝ) • Matrix.weightedHarmonicMean w 1 X) =
      cfc (fun y : ℝ ↦ c * (weightedHarmMean u 1 y + weightedHarmMean v 1 y -
        2 * weightedHarmMean w 1 y)) X := by
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  have hharm : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      Matrix.weightedHarmonicMean t 1 X = cfc (fun y : ℝ ↦ weightedHarmMean t 1 y) X := fun ht ↦ by
    rw [hX.weightedHarmonicMean_one_cfc ht]
    exact cfc_congr fun y _ ↦ by rw [weightedHarmMean_def, inv_one, mul_one]
  rw [hharm hu, hharm hv, hharm hw,
    ← cfc_const_mul (2 : ℝ) (fun y : ℝ ↦ weightedHarmMean w 1 y) X (hcont _),
    ← cfc_add X _ _ (hcont _) (hcont _), ← cfc_sub _ _ X (hcont _) (hcont _),
    ← cfc_const_mul c _ X (hcont _)]

private lemma conjHermitian_weightedHarmonic_apply {A B C X : Matrix n n 𝕜}
    (hC : IsUnit C) (hC1 : conjHermitianLinearMap C 1 = A)
    (hCX : conjHermitianLinearMap C X = B) (t : ℝ) :
    conjHermitianLinearMap C (Matrix.weightedHarmonicMean t 1 X) =
      Matrix.weightedHarmonicMean t A B := by
  change C * Matrix.weightedHarmonicMean t 1 X * Cᴴ = Matrix.weightedHarmonicMean t A B
  rw [Matrix.weightedHarmonicMean_congruence hC t 1 X]
  exact congrArg₂ (Matrix.weightedHarmonicMean t) hC1 hCX

private lemma conjHermitian_weightedHarmonic_second_diff {A B C X : Matrix n n 𝕜}
    (hC : IsUnit C) (hC1 : conjHermitianLinearMap C 1 = A)
    (hCX : conjHermitianLinearMap C X = B) (u v w c : ℝ) :
    conjHermitianLinearMap C (c • (Matrix.weightedHarmonicMean u 1 X +
        Matrix.weightedHarmonicMean v 1 X - (2 : ℝ) • Matrix.weightedHarmonicMean w 1 X)) =
      c • (Matrix.weightedHarmonicMean u A B + Matrix.weightedHarmonicMean v A B -
        (2 : ℝ) • Matrix.weightedHarmonicMean w A B) := by
  rw [map_smul, map_sub, map_add, map_smul,
    conjHermitian_weightedHarmonic_apply hC hC1 hCX u,
    conjHermitian_weightedHarmonic_apply hC hC1 hCX v,
    conjHermitian_weightedHarmonic_apply hC hC1 hCX w]

private lemma cfc_weightedArith_one {X : Matrix n n 𝕜} (hX : X.PosDef) (ν : ℝ) :
    (1 - ν) • (1 : Matrix n n 𝕜) + ν • X = cfc (fun y : ℝ ↦ weightedArithMean ν 1 y) X := by
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  have h1 : (1 - ν) • (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ 1 - ν) X := by
    rw [cfc_const (1 - ν) X hX.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have h2 : ν • X = cfc (fun y : ℝ ↦ ν * y) X := by
    conv_lhs => rw [← cfc_id' ℝ X hX.isHermitian.isSelfAdjoint]
    rw [← cfc_const_mul ν (fun y : ℝ ↦ y) X (hcont _)]
  rw [h1, h2, ← cfc_add X _ _ (hcont _) (hcont _)]
  exact cfc_congr fun y _ ↦ by rw [weightedArithMean_def, mul_one]

private lemma cfc_harm_reverse_rhs {X : Matrix n n 𝕜} (hX : X.PosDef) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    Matrix.weightedHarmonicMean ν 1 X +
        c • (1 + X - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) 1 X) =
      cfc (fun y : ℝ ↦ weightedHarmMean ν 1 y + c * (1 + y - 2 * harmMean 1 y)) X := by
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  have hharm : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      Matrix.weightedHarmonicMean t 1 X = cfc (fun y : ℝ ↦ weightedHarmMean t 1 y) X := fun ht ↦ by
    rw [hX.weightedHarmonicMean_one_cfc ht]
    exact cfc_congr fun y _ ↦ by rw [weightedHarmMean_def, inv_one, mul_one]
  have h1_cfc : (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ (1 : ℝ)) X := by
    simpa using (cfc_const (1 : ℝ) X hX.isHermitian.isSelfAdjoint).symm
  have hid_cfc : X = cfc (fun y : ℝ ↦ y) X := (cfc_id' ℝ X hX.isHermitian.isSelfAdjoint).symm
  rw [hharm hν, hharm ⟨by norm_num, by norm_num⟩, ← cfc_const_mul (2 : ℝ) _ X (hcont _)]
  conv_lhs => rw [h1_cfc]; arg 2; arg 2; arg 1; arg 2; rw [hid_cfc]
  rw [← cfc_add X _ _ (hcont _) (hcont _), ← cfc_sub _ _ X (hcont _) (hcont _),
    ← cfc_const_mul c _ X (hcont _), ← cfc_add X _ _ (hcont _) (hcont _)]
  exact cfc_congr fun y _ ↦ by rw [harmMean_def]

private lemma conjHermitian_harm_reverse_bound {A B C X : Matrix n n 𝕜}
    (hC : IsUnit C) (hC1 : conjHermitianLinearMap C 1 = A) (hCX : conjHermitianLinearMap C X = B)
    (N : ℕ) (ν μ c : ℝ) (α β : ℕ → ℝ)
    (hX_ineq : (1 - ν) • (1 : Matrix n n 𝕜) + ν • X +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j μ •
            (Matrix.weightedHarmonicMean (α j) 1 X + Matrix.weightedHarmonicMean (β j) 1 X -
              (2 : ℝ) • Matrix.weightedHarmonicMean ((α j + β j) / 2) 1 X) ≤
      Matrix.weightedHarmonicMean ν 1 X +
        c • (1 + X - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) 1 X)) :
    (1 - ν) • A + ν • B +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j μ •
            (Matrix.weightedHarmonicMean (α j) A B + Matrix.weightedHarmonicMean (β j) A B -
              (2 : ℝ) • Matrix.weightedHarmonicMean ((α j + β j) / 2) A B) ≤
      Matrix.weightedHarmonicMean ν A B +
        c • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B) := by
  have hconj := conjHermitian_mono C hX_ineq
  rw [map_add, map_add, map_smul, map_smul, map_sum, map_add, map_smul, map_sub, map_add,
    map_smul, hC1, hCX, conjHermitian_weightedHarmonic_apply hC hC1 hCX ν,
    conjHermitian_weightedHarmonic_apply hC hC1 hCX (1 / 2),
    Finset.sum_congr rfl fun j _ ↦
      conjHermitian_weightedHarmonic_second_diff hC hC1 hCX _ _ _ _] at hconj
  exact hconj

private lemma cfc_sum_weightedHarmonic_subinterval {X : Matrix n n 𝕜} (hX : X.PosDef)
    (N : ℕ) {μ a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (α β : ℕ → ℝ)
    (hα : ∀ j, 1 ≤ j → α j = sababhehNodeX j μ a b)
    (hβ : ∀ j, 1 ≤ j → β j = sababhehNodeY j μ a b) :
    ∑ j ∈ Finset.Icc 1 N,
        sababhehWeight j μ •
          (Matrix.weightedHarmonicMean (α j) 1 X + Matrix.weightedHarmonicMean (β j) 1 X -
            (2 : ℝ) • Matrix.weightedHarmonicMean ((α j + β j) / 2) 1 X) =
      cfc (fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 N,
        sababhehWeight j μ * sababhehDelta (fun t ↦ weightedHarmMean t 1 y) j μ a b) X := by
  rw [cfc_finset_sum_posDef hX]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha0 hb1
  rw [hα j hj1, hβ j hj1, (sababhehNodeZ_eq_midpoint hj1 μ a b).symm,
    cfc_weightedHarmonic_second_diff hX (hsub (sababhehNodeX_mem_Icc hab hμ0 hμ1))
      (hsub (sababhehNodeY_mem_Icc hab hμ0 hμ1))
      (hsub (sababhehNodeZ_mem_Icc hj1 hab hμ0 hμ1))]
  exact cfc_congr fun y _ ↦ by rw [sababhehDelta_def]

omit [Fintype n] [DecidableEq n] in
private lemma sum_Icc_sababhehWeight_smul_at_one (N : ℕ) (F : ℕ → Matrix n n 𝕜) {c : ℝ}
    (hc : c = 1) :
    ∑ j ∈ Finset.Icc 1 N, sababhehWeight j c • F j = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [hc, sababhehWeight_one (Finset.mem_Icc.mp hj).1, zero_smul]

/-- `N`-term Loewner-order operator Young inequality for positive definite matrices `A, B`, `N : ℕ`,
and `ν ∈ [0, 1]`. -/
theorem operator_young_refinement {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedGeometricMean ν A B +
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν •
          (Matrix.weightedGeometricMean (sababhehAlpha j ν) A B +
            Matrix.weightedGeometricMean (sababhehBeta j ν) A B -
            (2 : ℝ) • Matrix.weightedGeometricMean (sababhehGamma j ν) A B) ≤
      (1 - ν) • A + ν • B := by
  obtain ⟨hC, _, hX, _, _, hC1, hCX⟩ := posDef_whitened_props hA hB
  set C := A ^ ((1 : ℝ) / 2); set X := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  have hg_cfc : ∀ t : ℝ,
      Matrix.weightedGeometricMean t 1 X = cfc (fun y : ℝ ↦ weightedGeomMean t 1 y) X := fun t ↦ by
    rw [Matrix.one_weightedGeometricMean, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
    exact cfc_congr fun y _ ↦ by rw [weightedGeomMean_def, one_rpow, one_mul]
  have hterm_cfc : ∀ j : ℕ,
      sababhehWeight j ν • (Matrix.weightedGeometricMean (sababhehAlpha j ν) 1 X +
          Matrix.weightedGeometricMean (sababhehBeta j ν) 1 X -
          (2 : ℝ) • Matrix.weightedGeometricMean (sababhehGamma j ν) 1 X) =
        cfc (fun y : ℝ ↦ sababhehWeight j ν *
          sababhehDelta (fun t ↦ weightedGeomMean t 1 y) j ν 0 1) X := fun j ↦ by
    rw [hg_cfc, hg_cfc, hg_cfc, ← cfc_const_mul (2 : ℝ) _ X (hcont _),
      ← cfc_add X _ _ (hcont _) (hcont _), ← cfc_sub _ _ X (hcont _) (hcont _),
      ← cfc_const_mul (sababhehWeight j ν) _ X (hcont _)]
    exact cfc_congr fun y _ ↦ by rw [sababhehDelta_zero_one]
  have hX_ineq : Matrix.weightedGeometricMean ν 1 X +
      ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν •
        (Matrix.weightedGeometricMean (sababhehAlpha j ν) 1 X +
          Matrix.weightedGeometricMean (sababhehBeta j ν) 1 X -
          (2 : ℝ) • Matrix.weightedGeometricMean (sababhehGamma j ν) 1 X) ≤
      (1 - ν) • (1 : Matrix n n 𝕜) + ν • X := by
    rw [hg_cfc ν, Finset.sum_congr rfl (fun j _ ↦ hterm_cfc j), ← cfc_finset_sum_posDef hX,
      ← cfc_add X _ _ (hcont _) (hcont _), cfc_weightedArith_one hX ν]
    refine cfc_le_cfc_of_forall_spectrum hX.isHermitian fun y hy ↦ ?_
    have hsc := convex_refinement_unit_interval
      (convexOn_Icc_weightedGeomMean zero_lt_one (hX.isStrictlyPositive.spectrum_pos hy)) N hν
    simpa only [weightedGeomMean_zero, weightedGeomMean_one, weightedArithMean_def] using hsc
  have hconj := conjHermitian_mono C hX_ineq
  have hg_conj : ∀ t : ℝ, conjHermitianLinearMap C (Matrix.weightedGeometricMean t 1 X) =
      Matrix.weightedGeometricMean t A B := fun t ↦ by
    change C * Matrix.weightedGeometricMean t 1 X * Cᴴ = Matrix.weightedGeometricMean t A B
    rw [(Matrix.PosDef.one (n := n) (R := 𝕜)).weightedGeometricMean_congruence hX hC.isUnit t]
    exact congrArg₂ (Matrix.weightedGeometricMean t) hC1 hCX
  simpa only [map_add, map_sum, map_smul, map_sub, hg_conj, hC1, hCX] using hconj

/-- `N`-term Loewner-order operator arithmetic--harmonic mean inequality for positive definite
matrices `A, B`, `N : ℕ`, and `ν ∈ [0, 1]`. -/
theorem operator_arith_harm_refinement {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean ν A B +
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν •
          (Matrix.weightedHarmonicMean (sababhehAlpha j ν) A B +
            Matrix.weightedHarmonicMean (sababhehBeta j ν) A B -
            (2 : ℝ) • Matrix.weightedHarmonicMean (sababhehGamma j ν) A B) ≤
      (1 - ν) • A + ν • B := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · rw [sum_Icc_sababhehWeight_smul_at_one N _ rfl, add_zero, hB.weightedHarmonicMean_one A,
      sub_self, zero_smul, zero_add, one_smul]
  · obtain ⟨hC, _, hX, _, _, hC1, hCX⟩ := posDef_whitened_props hA hB
    set C := A ^ ((1 : ℝ) / 2); set X := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)
    have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
    have hν_cfc : Matrix.weightedHarmonicMean ν 1 X =
        cfc (fun y : ℝ ↦ weightedHarmMean ν 1 y) X := by
      rw [hX.weightedHarmonicMean_one_cfc hν]
      exact cfc_congr fun y _ ↦ by rw [weightedHarmMean_def, inv_one, mul_one]
    have hX_ineq : Matrix.weightedHarmonicMean ν 1 X +
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν •
          (Matrix.weightedHarmonicMean (sababhehAlpha j ν) 1 X +
            Matrix.weightedHarmonicMean (sababhehBeta j ν) 1 X -
            (2 : ℝ) • Matrix.weightedHarmonicMean (sababhehGamma j ν) 1 X) ≤
        (1 - ν) • (1 : Matrix n n 𝕜) + ν • X := by
      have hsum_cfc : ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν •
          (Matrix.weightedHarmonicMean (sababhehAlpha j ν) 1 X +
            Matrix.weightedHarmonicMean (sababhehBeta j ν) 1 X -
            (2 : ℝ) • Matrix.weightedHarmonicMean (sababhehGamma j ν) 1 X) =
          cfc (fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν *
            (weightedHarmMean (sababhehAlpha j ν) 1 y + weightedHarmMean (sababhehBeta j ν) 1 y -
              2 * weightedHarmMean (sababhehGamma j ν) 1 y)) X := by
        rw [cfc_finset_sum_posDef hX]
        exact Finset.sum_congr rfl fun j hj ↦ cfc_weightedHarmonic_second_diff hX
          (sababhehAlpha_mem_Icc hν.1 hν1) (sababhehBeta_mem_Icc hν.1 hν1)
          (sababhehGamma_mem_Icc (Finset.mem_Icc.mp hj).1 hν.1 hν1) _
      rw [hν_cfc, hsum_cfc, ← cfc_add X _ _ (hcont _) (hcont _), cfc_weightedArith_one hX ν]
      exact cfc_le_cfc_of_forall_spectrum hX.isHermitian fun y hy ↦
        arith_harm_refinement zero_lt_one (hX.isStrictlyPositive.spectrum_pos hy) N hν
    have hconj := conjHermitian_mono C hX_ineq
    rw [map_add, map_sum, map_add, map_smul, map_smul,
      conjHermitian_weightedHarmonic_apply hC.isUnit hC1 hCX ν, hC1, hCX,
      Finset.sum_congr rfl fun j _ ↦
        conjHermitian_weightedHarmonic_second_diff hC.isUnit hC1 hCX _ _ _ _] at hconj
    exact hconj

/-- Repaired `N`-term reversed operator arithmetic--harmonic mean inequality on `[0, 1 / 2]` for
positive definite matrices `A, B` and `N : ℕ`. -/
theorem operator_arith_harm_reverse_le_half {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    (1 - ν) • A + ν • B +
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j (1 - 2 * ν) •
          (Matrix.weightedHarmonicMean
              (1 / 2 * (1 - sababhehAlpha j (1 - 2 * ν)) + sababhehAlpha j (1 - 2 * ν)) A B +
            Matrix.weightedHarmonicMean
              (1 / 2 * (1 - sababhehBeta j (1 - 2 * ν)) + sababhehBeta j (1 - 2 * ν)) A B -
            (2 : ℝ) • Matrix.weightedHarmonicMean
              ((1 / 2 * (1 - sababhehAlpha j (1 - 2 * ν)) + sababhehAlpha j (1 - 2 * ν) +
                (1 / 2 * (1 - sababhehBeta j (1 - 2 * ν)) +
                  sababhehBeta j (1 - 2 * ν))) / 2) A B) ≤
      Matrix.weightedHarmonicMean ν A B +
        (1 - ν) • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B) := by
  rcases eq_or_lt_of_le hν.1 with hν0_eq | hν0
  · subst hν0_eq
    rw [sum_Icc_sababhehWeight_smul_at_one N _ (by ring), add_zero, sub_zero, one_smul, one_smul,
      zero_smul, add_zero, hA.weightedHarmonicMean_zero B]
    have hmid := smul_le_smul_of_nonneg_left
      (hA.weightedHarmonicMean_le_add hB (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1))
      (zero_le_two : (0 : ℝ) ≤ 2)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at hmid
    exact le_add_of_nonneg_right (sub_nonneg.mpr hmid)
  · obtain ⟨hC, _, hX, _, _, hC1, hCX⟩ := posDef_whitened_props hA hB
    set X := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2); set μ : ℝ := 1 - 2 * ν
    have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
    refine conjHermitian_harm_reverse_bound hC.isUnit hC1 hCX N ν μ (1 - ν)
      (fun j ↦ 1 / 2 * (1 - sababhehAlpha j μ) + sababhehAlpha j μ)
      (fun j ↦ 1 / 2 * (1 - sababhehBeta j μ) + sababhehBeta j μ) ?_
    rw [cfc_weightedArith_one hX ν,
      cfc_sum_weightedHarmonic_subinterval hX N (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
        le_rfl (by dsimp only [μ]; linarith [hν.2]) (by dsimp only [μ]; linarith [hν0]) _ _
        (fun j _ ↦ by rw [sababhehNodeX_def]; ring) (fun j _ ↦ by rw [sababhehNodeY_def]; ring),
      ← cfc_add X _ _ (hcont _) (hcont _), cfc_harm_reverse_rhs hX ⟨hν.1, by linarith [hν.2]⟩ _]
    exact cfc_le_cfc_of_forall_spectrum hX.isHermitian fun y hy ↦
      arith_harm_reverse_le_half zero_lt_one (hX.isStrictlyPositive.spectrum_pos hy) N hν

/-- Repaired `N`-term reversed operator arithmetic--harmonic mean inequality on `[1 / 2, 1]` for
positive definite matrices `A, B` and `N : ℕ`, using `[0, 1 / 2]` dyadic weights with denominator
`2 ^ j`. -/
theorem operator_arith_harm_reverse_half_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    (1 - ν) • A + ν • B +
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j (2 - 2 * ν) •
          (Matrix.weightedHarmonicMean ((sababhehK j (2 - 2 * ν) : ℝ) / (2 : ℝ) ^ j) A B +
            Matrix.weightedHarmonicMean (((sababhehK j (2 - 2 * ν) : ℝ) + 1) / (2 : ℝ) ^ j) A B -
            (2 : ℝ) • Matrix.weightedHarmonicMean
              (((sababhehK j (2 - 2 * ν) : ℝ) / (2 : ℝ) ^ j +
                ((sababhehK j (2 - 2 * ν) : ℝ) + 1) / (2 : ℝ) ^ j) / 2) A B) ≤
      Matrix.weightedHarmonicMean ν A B +
        ν • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B) := by
  rcases eq_or_lt_of_le hν.1 with hν_half | hν_gt
  · subst hν_half
    rw [sum_Icc_sababhehWeight_smul_at_one N _ (by ring), add_zero,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have heq : Matrix.weightedHarmonicMean (1 / 2) A B +
        ((1 : ℝ) / 2) • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B) =
        ((1 : ℝ) / 2) • A + ((1 : ℝ) / 2) • B := by
      rw [smul_sub, smul_add, smul_smul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, one_smul]; abel
    rw [heq]
  · obtain ⟨hC, _, hX, _, _, hC1, hCX⟩ := posDef_whitened_props hA hB
    set X := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2); set μ : ℝ := 2 - 2 * ν
    have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
    refine conjHermitian_harm_reverse_bound hC.isUnit hC1 hCX N ν μ ν
      (fun j ↦ (sababhehK j μ : ℝ) / (2 : ℝ) ^ j)
      (fun j ↦ ((sababhehK j μ : ℝ) + 1) / (2 : ℝ) ^ j) ?_
    have hpow : ∀ j : ℕ, 1 ≤ j → (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1) * 2 := fun j hj1 ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1; rw [Nat.add_sub_cancel, pow_succ]
    rw [cfc_weightedArith_one hX ν,
      cfc_sum_weightedHarmonic_subinterval hX N (a := 0) (b := 1 / 2) (by norm_num) le_rfl
        (by norm_num) (by dsimp only [μ]; linarith [hν.2]) (by dsimp only [μ]; linarith [hν_gt])
        _ _ (fun j hj1 ↦ by rw [sababhehNodeX_def, sababhehAlpha_def, hpow j hj1]; ring)
        (fun j hj1 ↦ by rw [sababhehNodeY_def, sababhehBeta_def, hpow j hj1]; ring),
      ← cfc_add X _ _ (hcont _) (hcont _), cfc_harm_reverse_rhs hX ⟨by linarith [hν.1], hν.2⟩ ν]
    exact cfc_le_cfc_of_forall_spectrum hX.isHermitian fun y hy ↦
      arith_harm_reverse_half_le zero_lt_one (hX.isStrictlyPositive.spectrum_pos hy) N hν

/-! ### Kantorovich Primary-Power Operator Geometric--Harmonic Refinement -/

private lemma scalar_kantorovich_harm_le_geom {y ν : ℝ} (hy : 0 < y) (hν : ν ∈ Icc (0 : ℝ) 1) :
    ((1 - ν) + ν * y⁻¹)⁻¹ * ((4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) ^ (min ν (1 - ν)) ≤ y ^ ν := by
  have hratio_sq : (arithMean 1 y / geomMean 1 y) ^ 2 = (4 : ℝ)⁻¹ * (y + 2 + y⁻¹) := by
    have hy0 : y ≠ 0 := hy.ne'
    rw [arithMean_eq_add_div_two, geomMean_eq_sqrt_mul zero_le_one hy.le, one_mul, div_pow,
      sq_sqrt hy.le]
    field_simp; ring
  have hratio_nonneg : 0 ≤ arithMean 1 y / geomMean 1 y :=
    div_nonneg (arithMean_pos zero_lt_one hy).le (geomMean_pos zero_lt_one hy).le
  have hrpow_eq : ∀ r : ℝ, (arithMean 1 y / geomMean 1 y) ^ (2 * r) =
      ((4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) ^ r := fun r ↦ by
    rw [rpow_mul hratio_nonneg, rpow_two, hratio_sq]
  have hharm : weightedHarmMean ν 1 y = ((1 - ν) + ν * y⁻¹)⁻¹ := by
    rw [weightedHarmMean_def, inv_one, mul_one]
  have hgeom : weightedGeomMean ν 1 y = y ^ ν := by rw [weightedGeomMean_def, one_rpow, one_mul]
  by_cases hle : ν ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := geom_harm_kantorovich_le_half zero_lt_one hy ⟨hν.1, hle⟩
    rwa [hharm, hgeom, hrpow_eq] at h
  · push Not at hle; rw [min_eq_right (by linarith)]
    have h := geom_harm_kantorovich_half_le zero_lt_one hy ⟨hle.le, hν.2⟩
    rwa [hharm, hgeom, hrpow_eq] at h

private lemma harm_mul_kantorovich_primaryRpow_eq_conj_cfc {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    let C := A ^ ((1 : ℝ) / 2)
    let S := A ^ (-(1 : ℝ) / 2)
    let X := S * B * S
    Matrix.weightedHarmonicMean ν A B *
        ((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix n n 𝕜) + B⁻¹ * A)).primaryRpow r =
      conjHermitianLinearMap C
        (cfc (fun y : ℝ ↦ ((1 - ν) + ν * y⁻¹)⁻¹ * ((4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) ^ r) X) := by
  intro C S X
  obtain ⟨hC, hS, hX, hCS, hSC, hC1, hCX⟩ := posDef_whitened_props hA hB
  have hS_inv : S⁻¹ = C := Matrix.inv_eq_right_inv hSC
  have hCC : C * C = A := by
    dsimp only [C]; rw [← CFC.rpow_add hA.isUnit, add_halves, CFC.rpow_one A hA.posSemidef.nonneg]
  have hA_inv : S * S = A⁻¹ := (Matrix.inv_eq_right_inv <| by
    calc A * (S * S) = (C * C) * (S * S) := by rw [hCC]
      _ = C * (C * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCS, Matrix.mul_one, hCS]).symm
  have hX_inv : X⁻¹ = C * B⁻¹ * C := Matrix.inv_eq_right_inv <| by
    have hBB : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
    dsimp only [X]
    calc S * B * S * (C * B⁻¹ * C)
        = S * (B * ((S * C) * B⁻¹)) * C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSC, Matrix.one_mul, hBB, Matrix.mul_one, hSC]
  set M : Matrix n n 𝕜 := (4 : ℝ)⁻¹ • (X + (2 : ℝ) • (1 : Matrix n n 𝕜) + X⁻¹)
  have hM_pd : M.PosDef :=
    ((hX.add ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul zero_lt_two)).add hX.inv).smul
      (by positivity)
  have hK_sim : (4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix n n 𝕜) + B⁻¹ * A) =
      S * M * S⁻¹ := by
    rw [hS_inv]; dsimp only [M]; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    have h1 : S * X * C = A⁻¹ * B := by
      dsimp only [X]
      calc S * (S * B * S) * C = (S * S) * B * (S * C) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * B := by rw [hA_inv, hSC, Matrix.mul_one]
    have h2 : S * ((2 : ℝ) • (1 : Matrix n n 𝕜)) * C = (2 : ℝ) • (1 : Matrix n n 𝕜) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSC]
    have h3 : S * X⁻¹ * C = B⁻¹ * A := by
      rw [hX_inv]
      calc S * (C * B⁻¹ * C) * C = (S * C) * B⁻¹ * (C * C) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * A := by rw [hSC, Matrix.one_mul, hCC]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, h1, h2, h3]
  have hprim :
      ((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix n n 𝕜) + B⁻¹ * A)).primaryRpow r =
        S * M ^ r * C := by
    rw [hK_sim, Matrix.primaryRpow_conj_isUnit hS.isUnit r, hM_pd.posSemidef.primaryRpow_eq_rpow r,
      hS_inv]
  have hharm_AB : Matrix.weightedHarmonicMean ν A B =
      C * Matrix.weightedHarmonicMean ν 1 X * C := by
    have h0 := conjHermitian_weightedHarmonic_apply hC.isUnit hC1 hCX ν
    change C * Matrix.weightedHarmonicMean ν 1 X * Cᴴ = Matrix.weightedHarmonicMean ν A B at h0
    rw [hC.isHermitian.eq] at h0; exact h0.symm
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  have hM_cfc : M = cfc (fun y : ℝ ↦ (4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) X := by
    have hid : X = cfc (fun y : ℝ ↦ y) X := (cfc_id' ℝ X hX.isHermitian.isSelfAdjoint).symm
    have h2 : (2 : ℝ) • (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ (2 : ℝ)) X := by
      rw [cfc_const (2 : ℝ) X hX.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    have hinv : X⁻¹ = cfc (fun y : ℝ ↦ y⁻¹) X := by
      rw [Matrix.nonsing_inv_eq_ringInverse]; conv_lhs => rw [hid]
      exact (cfc_inv (fun y : ℝ ↦ y) X (fun y hy ↦ (hX.isStrictlyPositive.spectrum_pos hy).ne')
        (hcont _) hX.isHermitian.isSelfAdjoint).symm
    dsimp only [M]; conv_lhs => arg 2; arg 1; arg 1; rw [hid]
    rw [h2, hinv, ← cfc_add X _ _ (hcont _) (hcont _), ← cfc_add X _ _ (hcont _) (hcont _),
      ← cfc_const_mul (4 : ℝ)⁻¹ _ X (hcont _)]
  have hMr_cfc : M ^ r = cfc (fun y : ℝ ↦ ((4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) ^ r) X := by
    have hcont_im : ContinuousOn (fun u : ℝ ↦ u ^ r)
        ((fun y : ℝ ↦ (4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) '' spectrum ℝ X) :=
      (X.finite_real_spectrum.image _).continuousOn _
    rw [CFC.rpow_eq_cfc_real hM_pd.posSemidef.nonneg]; conv_lhs => rw [hM_cfc]
    exact (cfc_comp (fun u : ℝ ↦ u ^ r) (fun y : ℝ ↦ (4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) X
      hX.isHermitian.isSelfAdjoint hcont_im (hcont _)).symm
  rw [hharm_AB, hprim]
  calc (C * Matrix.weightedHarmonicMean ν 1 X * C) * (S * M ^ r * C)
      = C * (Matrix.weightedHarmonicMean ν 1 X * ((C * S) * M ^ r)) * C := by
        simp only [Matrix.mul_assoc]
    _ = C * (Matrix.weightedHarmonicMean ν 1 X * M ^ r) * Cᴴ := by
        rw [hCS, Matrix.one_mul, hC.isHermitian.eq]
    _ = _ := by
        change _ = C * cfc _ X * Cᴴ
        rw [hX.weightedHarmonicMean_one_cfc hν, hMr_cfc, ← cfc_mul _ _ X (hcont _) (hcont _)]

/-- For positive definite `A, B` and `ν ∈ [0, 1]`, the product of `weightedHarmonicMean ν A B`
with the primary real power `((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • 1 + B⁻¹ * A)).primaryRpow
(min ν (1 - ν))` is Hermitian despite the base Kantorovich matrix generally failing to be
Hermitian. -/
theorem isHermitian_operator_harm_mul_kantorovich_primaryRpow {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    (Matrix.weightedHarmonicMean ν A B *
      ((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix n n 𝕜) + B⁻¹ * A)).primaryRpow
        (min ν (1 - ν))).IsHermitian := by
  obtain ⟨_, _, hX, _, _, _, _⟩ := posDef_whitened_props hA hB
  rw [harm_mul_kantorovich_primaryRpow_eq_conj_cfc hA hB hν (min ν (1 - ν))]
  set C := A ^ ((1 : ℝ) / 2); set X := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)
  let g : ℝ → ℝ := fun y ↦
    ((1 - ν) + ν * y⁻¹)⁻¹ * ((4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) ^ (min ν (1 - ν))
  have hQ_psd : (cfc g X).PosSemidef := by
    rw [← nonneg_iff_posSemidef, ← cfc_zero ℝ X]
    exact cfc_le_cfc_of_forall_spectrum hX.isHermitian fun y hy ↦ by
      have hy_pos : 0 < y := hX.isStrictlyPositive.spectrum_pos hy
      have hden : 0 ≤ (1 - ν) + ν * y⁻¹ :=
        add_nonneg (sub_nonneg.mpr hν.2) (mul_nonneg hν.1 (inv_nonneg.mpr hy_pos.le))
      dsimp only [g, Pi.zero_apply]
      exact mul_nonneg (inv_nonneg.mpr hden) (rpow_nonneg (by positivity) _)
  exact (hQ_psd.mul_mul_conjTranspose_same C).isHermitian

/-- One-term multiplicative Kantorovich refinement of the operator geometric--harmonic mean
inequality for positive definite matrices `A, B` and `ν ∈ [0, 1]`. -/
theorem operator_geom_harm_kantorovich_refinement {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean ν A B *
        ((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix n n 𝕜) + B⁻¹ * A)).primaryRpow
          (min ν (1 - ν)) ≤
      Matrix.weightedGeometricMean ν A B := by
  obtain ⟨hC, _, hX, _, _, hC1, hCX⟩ := posDef_whitened_props hA hB
  set C := A ^ ((1 : ℝ) / 2); set X := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)
  rw [harm_mul_kantorovich_primaryRpow_eq_conj_cfc hA hB hν (min ν (1 - ν))]
  have hle_X : cfc (fun y : ℝ ↦
        ((1 - ν) + ν * y⁻¹)⁻¹ * ((4 : ℝ)⁻¹ * (y + 2 + y⁻¹)) ^ (min ν (1 - ν))) X ≤
      Matrix.weightedGeometricMean ν 1 X := by
    rw [Matrix.one_weightedGeometricMean, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
    exact cfc_le_cfc_of_forall_spectrum hX.isHermitian fun y hy ↦
      scalar_kantorovich_harm_le_geom (hX.isStrictlyPositive.spectrum_pos hy) hν
  have hconj := conjHermitian_mono C hle_X
  have hg_conj : conjHermitianLinearMap C (Matrix.weightedGeometricMean ν 1 X) =
      Matrix.weightedGeometricMean ν A B := by
    change C * Matrix.weightedGeometricMean ν 1 X * Cᴴ = Matrix.weightedGeometricMean ν A B
    rw [(Matrix.PosDef.one (n := n) (R := 𝕜)).weightedGeometricMean_congruence hX hC.isUnit ν]
    exact congrArg₂ (Matrix.weightedGeometricMean ν) hC1 hCX
  rwa [hg_conj] at hconj

end GeneralDimension

/-! ### Source Discrepancy Counterexamples and Non-Commuting `Fin 2` Witness -/

section FinTwoCounterexamplesAndWitness

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma weightedHarmonicMean_one_smul_one {d t : ℝ} (hd : 0 < d) (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean t (1 : Matrix (Fin 2) (Fin 2) 𝕜)
        (d • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) =
      weightedHarmMean t 1 d • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hd_inv : (d • (1 : Matrix (Fin 2) (Fin 2) 𝕜))⁻¹ = d⁻¹ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hd.ne',
        one_smul]
  have hden_pos : 0 < (1 - t) + t * d⁻¹ := by
    have h := weightedArithMean_pos zero_lt_one (inv_pos.mpr hd) ht
    rwa [weightedArithMean_def, mul_one] at h
  rw [Matrix.weightedHarmonicMean_def, inv_one, hd_inv, smul_smul, ← add_smul,
    weightedHarmMean_def, inv_one, mul_one]
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hden_pos.ne', one_smul]

private lemma not_smul_one_le_smul_one_fin_two {p q : ℝ} (hqp : q < p) :
    ¬ (p • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ≤ q • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
  intro hle
  rw [Matrix.le_iff, ← sub_smul] at hle
  have hq := hle.re_dotProduct_nonneg ![1, 0]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_one,
    mul_zero, add_zero, Pi.star_apply, star_one, one_mul, RCLike.ofReal_re] at hq
  linarith

private lemma not_arith_harm_reverse_one_three_smul {ν μ c α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1)
    (hgt : weightedHarmMean ν 1 3 + c * (1 + 3 - 2 * weightedHarmMean (1 / 2) 1 3) <
      (1 - ν) + ν * 3 + sababhehWeight 1 μ *
        (weightedHarmMean α 1 3 + weightedHarmMean β 1 3 -
          2 * weightedHarmMean ((α + β) / 2) 1 3)) :
    let I : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := (3 : ℝ) • I
    ¬ ((1 - ν) • I + ν • B + sababhehWeight 1 μ •
        (Matrix.weightedHarmonicMean α I B + Matrix.weightedHarmonicMean β I B -
          (2 : ℝ) • Matrix.weightedHarmonicMean ((α + β) / 2) I B) ≤
      Matrix.weightedHarmonicMean ν I B +
        c • (I + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) I B)) := by
  intro I B
  have hγ : (α + β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
  rw [weightedHarmonicMean_one_smul_one (by positivity) hα,
    weightedHarmonicMean_one_smul_one (by positivity) hβ,
    weightedHarmonicMean_one_smul_one (by positivity) hγ,
    weightedHarmonicMean_one_smul_one (by positivity) hν,
    weightedHarmonicMean_one_smul_one (by positivity) ⟨by norm_num, by norm_num⟩]
  have hlhs : (1 - ν) • I + ν • B + sababhehWeight 1 μ •
      (weightedHarmMean α 1 3 • I + weightedHarmMean β 1 3 • I -
        (2 : ℝ) • weightedHarmMean ((α + β) / 2) 1 3 • I) =
      ((1 - ν) + ν * 3 + sababhehWeight 1 μ *
        (weightedHarmMean α 1 3 + weightedHarmMean β 1 3 -
          2 * weightedHarmMean ((α + β) / 2) 1 3)) • I := by
    dsimp only [B]; simp only [smul_smul, ← add_smul, ← sub_smul]
  have hrhs : weightedHarmMean ν 1 3 • I +
      c • (I + B - (2 : ℝ) • weightedHarmMean (1 / 2) 1 3 • I) =
      (weightedHarmMean ν 1 3 + c * (1 + 3 - 2 * weightedHarmMean (1 / 2) 1 3)) • I := by
    dsimp only [B]
    conv_lhs => arg 2; arg 2; arg 1; arg 1; rw [← one_smul ℝ I]
    simp only [smul_smul, ← add_smul, ← sub_smul]
  rw [hlhs, hrhs]; exact not_smul_one_le_smul_one_fin_two hgt

/-- Positive definite `Fin 2` counterexample (`A = B = X = 1`, `ν = 1 / 2`, `N = 2`) showing that
the literal `- 2 * F (toEuclideanLin (A ^ (1 / 2) * X * B ^ (1 / 2))) ^ 2` coefficient in the
source paper's squared Frobenius Heinz corollary fails strictly, both for `t ↦ f t ^ 2` and for its
`[0, 1]`-indicator extension. -/
theorem exists_heinz_frobenius_sq_literal_false :
    let F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))
    ∃ (A B X : Matrix (Fin 2) (Fin 2) 𝕜) (ν : ℝ) (N : ℕ),
      let f : ℝ → ℝ := fun t ↦ F (toEuclideanLin (Matrix.heinzMean t A X B))
      A.PosDef ∧ B.PosDef ∧ ν ∈ Icc (0 : ℝ) 1 ∧ 2 ≤ N ∧
        F (toEuclideanLin (A * X + X * B)) ^ 2 <
          f ν ^ 2 + 2 * sababhehWeight 1 ν ^ 2 *
            (F (toEuclideanLin (A * X + X * B)) ^ 2 -
              2 * F (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) ^ 2) +
            ∑ j ∈ Finset.Icc 2 N,
              sababhehWeight j ν * sababhehDelta (fun t ↦ f t ^ 2) j ν 0 1 ∧
        F (toEuclideanLin (A * X + X * B)) ^ 2 <
          f ν ^ 2 + 2 * sababhehWeight 1 ν ^ 2 *
            (F (toEuclideanLin (A * X + X * B)) ^ 2 -
              2 * F (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) ^ 2) +
            ∑ j ∈ Finset.Icc 2 N,
              sababhehWeight j ν *
                sababhehDelta ((Icc 0 1).indicator (fun t ↦ f t ^ 2)) j ν 0 1 := by
  intro F
  refine ⟨1, 1, 1, 1 / 2, 2, Matrix.PosDef.one, Matrix.PosDef.one, ⟨by norm_num, by norm_num⟩,
    le_rfl, ?_⟩
  let b := EuclideanSpace.basisFun (Fin 2) 𝕜
  have hF1 : F (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) 𝕜)) ^ 2 = 2 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq b b]
    have hentry : ∀ i j : Fin 2,
        ⟪b j, toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) 𝕜) (b i)⟫_𝕜 =
          (1 : Matrix (Fin 2) (Fin 2) 𝕜) j i := fun i j ↦ by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.inner_apply, Matrix.one_apply]
    simp_rw [hentry, Fin.sum_univ_two]; norm_num
  have hheinz : Matrix.heinzMean (1 / 2) (1 : Matrix (Fin 2) (Fin 2) 𝕜) 1 1 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [Matrix.heinzMean_def, CFC.one_rpow, CFC.one_rpow, Matrix.mul_one, Matrix.mul_one,
      ← two_smul ℝ]
  have hF2 : F (toEuclideanLin ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))) ^ 2 = 8 := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_pos zero_lt_two, mul_pow, hF1]; norm_num
  have h11 : (1 : Matrix (Fin 2) (Fin 2) 𝕜) * 1 + 1 * 1 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by rw [Matrix.mul_one, ← two_smul ℝ]
  have hmid : (1 : Matrix (Fin 2) (Fin 2) 𝕜) ^ ((1 : ℝ) / 2) * 1 *
      (1 : Matrix (Fin 2) (Fin 2) 𝕜) ^ ((1 : ℝ) / 2) = 1 := by
    rw [CFC.one_rpow, Matrix.mul_one, Matrix.mul_one]
  have hA1 : sababhehWeight 1 (1 / 2) = 1 / 2 := sababhehWeight_one_of_le_half ⟨by norm_num, le_rfl⟩
  have hA2 : sababhehWeight 2 (1 / 2) = 0 := by
    simpa using sababhehWeight_dyadic (j := 2) (k := 1) (by decide) 1
  have hIcc : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  dsimp only
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton, hA1, hA2, zero_mul, zero_mul, add_zero,
    hheinz, h11, hmid, hF2, hF1]
  exact ⟨by norm_num, by norm_num⟩

/-- Positive definite `Fin 2` counterexample (`A = 1`, `B = (3 : ℝ) • 1`, `ν = 3 / 4 ∈ [0, 1]`,
`N = 1`) showing that the `[0, 1 / 2]` reversed operator arithmetic--harmonic inequality fails if
stated on all of `0 ≤ ν ≤ 1`, even though all three harmonic weights at `j = 1, ν = 3 / 4`
(`0`, `1 / 2`, `1 / 4`) lie in `[0, 1]`. -/
theorem exists_operator_arith_harm_reverse_first_gt_half_false :
    ∃ (A B : Matrix (Fin 2) (Fin 2) 𝕜) (ν : ℝ),
      A.PosDef ∧ B.PosDef ∧ ν ∈ Icc (0 : ℝ) 1 ∧
        (1 / 2 * (1 - sababhehAlpha 1 (1 - 2 * ν)) + sababhehAlpha 1 (1 - 2 * ν)) ∈
          Icc (0 : ℝ) 1 ∧
        (1 / 2 * (1 - sababhehBeta 1 (1 - 2 * ν)) + sababhehBeta 1 (1 - 2 * ν)) ∈
          Icc (0 : ℝ) 1 ∧
        ((1 / 2 * (1 - sababhehAlpha 1 (1 - 2 * ν)) + sababhehAlpha 1 (1 - 2 * ν) +
          (1 / 2 * (1 - sababhehBeta 1 (1 - 2 * ν)) + sababhehBeta 1 (1 - 2 * ν))) / 2) ∈
          Icc (0 : ℝ) 1 ∧
        ¬ ((1 - ν) • A + ν • B +
            ∑ j ∈ Finset.Icc 1 1, sababhehWeight j (1 - 2 * ν) •
              (Matrix.weightedHarmonicMean
                  (1 / 2 * (1 - sababhehAlpha j (1 - 2 * ν)) +
                    sababhehAlpha j (1 - 2 * ν)) A B +
                Matrix.weightedHarmonicMean
                  (1 / 2 * (1 - sababhehBeta j (1 - 2 * ν)) +
                    sababhehBeta j (1 - 2 * ν)) A B -
                (2 : ℝ) • Matrix.weightedHarmonicMean
                  ((1 / 2 * (1 - sababhehAlpha j (1 - 2 * ν)) + sababhehAlpha j (1 - 2 * ν) +
                    (1 / 2 * (1 - sababhehBeta j (1 - 2 * ν)) +
                      sababhehBeta j (1 - 2 * ν))) / 2) A B) ≤
          Matrix.weightedHarmonicMean ν A B +
            (1 - ν) • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B)) := by
  refine ⟨1, (3 : ℝ) • 1, 3 / 4, Matrix.PosDef.one,
    (Matrix.PosDef.one (n := Fin 2) (R := 𝕜)).smul (by positivity), ⟨by norm_num, by norm_num⟩, ?_⟩
  have hk : sababhehK 1 (1 - 2 * ((3 : ℝ) / 4)) = -1 := by
    rw [sababhehK_def, show (2 : ℝ) ^ (1 - 1) * (1 - 2 * (3 / 4)) = -1 / 2 by norm_num,
      Int.floor_eq_iff]; norm_num
  have hα : sababhehAlpha 1 (1 - 2 * ((3 : ℝ) / 4)) = -1 := by rw [sababhehAlpha_def, hk]; norm_num
  have hβ : sababhehBeta 1 (1 - 2 * ((3 : ℝ) / 4)) = 0 := by rw [sababhehBeta_def, hk]; norm_num
  have hA1 : sababhehWeight 1 (1 - 2 * ((3 : ℝ) / 4)) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 * (3 / 4) = -(1 / 2) by norm_num, sababhehWeight_neg le_rfl]
    exact sababhehWeight_one_of_le_half ⟨by norm_num, le_rfl⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, hα, hβ]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    not_arith_harm_reverse_one_three_smul ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ?_⟩
  rw [hA1]; simp only [weightedHarmMean_def]; norm_num

/-- Positive definite `Fin 2` counterexample (`A = 1`, `B = (3 : ℝ) • 1`, `ν = 3 / 4 ∈ [1 / 2, 1]`,
`N = 1`) showing that the `[1 / 2, 1]` reversed operator arithmetic--harmonic inequality fails with
the literal denominator `2 ^ (j - 1)` (`sababhehAlpha j (2 - 2 * ν)` and
`sababhehBeta j (2 - 2 * ν)`), even though all three literal weights at `j = 1, ν = 3 / 4`
(`0`, `1`, `1 / 2`) lie in `[0, 1]`. -/
theorem exists_operator_arith_harm_reverse_second_literal_false :
    ∃ (A B : Matrix (Fin 2) (Fin 2) 𝕜) (ν : ℝ),
      A.PosDef ∧ B.PosDef ∧ ν ∈ Icc ((1 : ℝ) / 2) 1 ∧
        sababhehAlpha 1 (2 - 2 * ν) ∈ Icc (0 : ℝ) 1 ∧
        sababhehBeta 1 (2 - 2 * ν) ∈ Icc (0 : ℝ) 1 ∧
        ((sababhehAlpha 1 (2 - 2 * ν) + sababhehBeta 1 (2 - 2 * ν)) / 2) ∈ Icc (0 : ℝ) 1 ∧
        ¬ ((1 - ν) • A + ν • B +
            ∑ j ∈ Finset.Icc 1 1, sababhehWeight j (2 - 2 * ν) •
              (Matrix.weightedHarmonicMean (sababhehAlpha j (2 - 2 * ν)) A B +
                Matrix.weightedHarmonicMean (sababhehBeta j (2 - 2 * ν)) A B -
                (2 : ℝ) • Matrix.weightedHarmonicMean
                  ((sababhehAlpha j (2 - 2 * ν) + sababhehBeta j (2 - 2 * ν)) / 2) A B) ≤
          Matrix.weightedHarmonicMean ν A B +
            ν • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B)) := by
  refine ⟨1, (3 : ℝ) • 1, 3 / 4, Matrix.PosDef.one,
    (Matrix.PosDef.one (n := Fin 2) (R := 𝕜)).smul (by positivity), ⟨by norm_num, by norm_num⟩, ?_⟩
  have hk : sababhehK 1 (2 - 2 * ((3 : ℝ) / 4)) = 0 := by
    rw [sababhehK_def, show (2 : ℝ) ^ (1 - 1) * (2 - 2 * (3 / 4)) = 1 / 2 by norm_num,
      Int.floor_eq_iff]; norm_num
  have hα : sababhehAlpha 1 (2 - 2 * ((3 : ℝ) / 4)) = 0 := by rw [sababhehAlpha_def, hk]; norm_num
  have hβ : sababhehBeta 1 (2 - 2 * ((3 : ℝ) / 4)) = 1 := by rw [sababhehBeta_def, hk]; norm_num
  have hA1 : sababhehWeight 1 (2 - 2 * ((3 : ℝ) / 4)) = 1 / 2 := by
    rw [show (2 : ℝ) - 2 * (3 / 4) = 1 / 2 by norm_num]
    exact sababhehWeight_one_of_le_half ⟨by norm_num, le_rfl⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, hα, hβ]
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩,
    not_arith_harm_reverse_one_three_smul ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨by norm_num, by norm_num⟩ ?_⟩
  rw [hA1]; simp only [weightedHarmMean_def]; norm_num

/-- Joint non-commuting `Fin 2` witness instantiating the unitarily invariant Heinz refinements and
reversals, Frobenius Heinz log-convexity and repaired squared refinement, operator Young and
arithmetic--harmonic refinements, repaired reversed operator arithmetic--harmonic inequalities, and
Kantorovich primary-power geometric--harmonic refinement at `ν = 1 / 3` and `ν = 2 / 3`, `N = 2`,
on positive definite matrices `A, B` with `A * B ≠ B * A` and non-Hermitian Kantorovich matrix
`A⁻¹ * B + (2 : ℝ) • 1 + B⁻¹ * A`. -/
theorem nonvacuity_operator_inequalities_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 2], ![0, 1]]
    let F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))
    let fF : ℝ → ℝ := fun t ↦ F (toEuclideanLin (Matrix.heinzMean t A X B))
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧
      ¬ (A⁻¹ * B + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + B⁻¹ * A).IsHermitian ∧
      (∀ Φ : TauCeti.UnitarilyInvariantSeminorm 𝕜
          (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)),
        let f : ℝ → ℝ := fun t ↦ Φ (toEuclideanLin (Matrix.heinzMean t A X B))
        (f (1 / 3) + ∑ j ∈ Finset.Icc 1 2,
            sababhehWeight j (1 / 3) * sababhehDelta f j (1 / 3) 0 1 ≤
          Φ (toEuclideanLin (A * X + X * B))) ∧
        (Φ (toEuclideanLin (A * X + X * B)) +
            ∑ j ∈ Finset.Icc 1 2, sababhehWeight j (1 - 2 * (1 / 3)) *
              sababhehDelta f j (1 - 2 * (1 / 3)) (1 / 2) 1 ≤
          f (1 / 3) + 2 * (1 - 1 / 3) * (Φ (toEuclideanLin (A * X + X * B)) -
            2 * Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))))) ∧
        (Φ (toEuclideanLin (A * X + X * B)) +
            ∑ j ∈ Finset.Icc 1 2, sababhehWeight j (2 - 2 * (2 / 3)) *
              sababhehDelta f j (2 - 2 * (2 / 3)) 0 (1 / 2) ≤
          f (2 / 3) + 2 * (2 / 3) * (Φ (toEuclideanLin (A * X + X * B)) -
            2 * Φ (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2)))))) ∧
      LogConvexOn (Icc (0 : ℝ) 1) fF ∧
      (fF (1 / 3) ^ 2 + 2 * sababhehWeight 1 (1 / 3) ^ 2 *
          (F (toEuclideanLin (A * X + X * B)) ^ 2 -
            4 * F (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) ^ 2) +
          ∑ j ∈ Finset.Icc 2 2,
            sababhehWeight j (1 / 3) * sababhehDelta (fun t ↦ fF t ^ 2) j (1 / 3) 0 1 ≤
        F (toEuclideanLin (A * X + X * B)) ^ 2) ∧
      (Matrix.weightedGeometricMean (1 / 3) A B +
          ∑ j ∈ Finset.Icc 1 2, sababhehWeight j (1 / 3) •
            (Matrix.weightedGeometricMean (sababhehAlpha j (1 / 3)) A B +
              Matrix.weightedGeometricMean (sababhehBeta j (1 / 3)) A B -
              (2 : ℝ) • Matrix.weightedGeometricMean (sababhehGamma j (1 / 3)) A B) ≤
        (1 - (1 : ℝ) / 3) • A + ((1 : ℝ) / 3) • B) ∧
      (Matrix.weightedHarmonicMean (1 / 3) A B +
          ∑ j ∈ Finset.Icc 1 2, sababhehWeight j (1 / 3) •
            (Matrix.weightedHarmonicMean (sababhehAlpha j (1 / 3)) A B +
              Matrix.weightedHarmonicMean (sababhehBeta j (1 / 3)) A B -
              (2 : ℝ) • Matrix.weightedHarmonicMean (sababhehGamma j (1 / 3)) A B) ≤
        (1 - (1 : ℝ) / 3) • A + ((1 : ℝ) / 3) • B) ∧
      ((1 - (1 : ℝ) / 3) • A + ((1 : ℝ) / 3) • B +
          ∑ j ∈ Finset.Icc 1 2, sababhehWeight j (1 - 2 * (1 / 3)) •
            (Matrix.weightedHarmonicMean
                (1 / 2 * (1 - sababhehAlpha j (1 - 2 * (1 / 3))) +
                  sababhehAlpha j (1 - 2 * (1 / 3))) A B +
              Matrix.weightedHarmonicMean
                (1 / 2 * (1 - sababhehBeta j (1 - 2 * (1 / 3))) +
                  sababhehBeta j (1 - 2 * (1 / 3))) A B -
              (2 : ℝ) • Matrix.weightedHarmonicMean
                ((1 / 2 * (1 - sababhehAlpha j (1 - 2 * (1 / 3))) +
                  sababhehAlpha j (1 - 2 * (1 / 3)) +
                  (1 / 2 * (1 - sababhehBeta j (1 - 2 * (1 / 3))) +
                    sababhehBeta j (1 - 2 * (1 / 3)))) / 2) A B) ≤
        Matrix.weightedHarmonicMean (1 / 3) A B +
          (1 - (1 : ℝ) / 3) • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B)) ∧
      ((1 - (2 : ℝ) / 3) • A + ((2 : ℝ) / 3) • B +
          ∑ j ∈ Finset.Icc 1 2, sababhehWeight j (2 - 2 * (2 / 3)) •
            (Matrix.weightedHarmonicMean
                ((sababhehK j (2 - 2 * (2 / 3)) : ℝ) / (2 : ℝ) ^ j) A B +
              Matrix.weightedHarmonicMean
                (((sababhehK j (2 - 2 * (2 / 3)) : ℝ) + 1) / (2 : ℝ) ^ j) A B -
              (2 : ℝ) • Matrix.weightedHarmonicMean
                (((sababhehK j (2 - 2 * (2 / 3)) : ℝ) / (2 : ℝ) ^ j +
                  ((sababhehK j (2 - 2 * (2 / 3)) : ℝ) + 1) / (2 : ℝ) ^ j) / 2) A B) ≤
        Matrix.weightedHarmonicMean (2 / 3) A B +
          ((2 : ℝ) / 3) • (A + B - (2 : ℝ) • Matrix.weightedHarmonicMean (1 / 2) A B)) ∧
      (Matrix.weightedHarmonicMean (1 / 3) A B *
          ((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + B⁻¹ * A)).primaryRpow
            (min (1 / 3) (1 - 1 / 3)) ≤
        Matrix.weightedGeometricMean (1 / 3) A B) ∧
      (Matrix.weightedHarmonicMean (2 / 3) A B *
          ((4 : ℝ)⁻¹ • (A⁻¹ * B + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + B⁻¹ * A)).primaryRpow
            (min (2 / 3) (1 - 2 / 3)) ≤
        Matrix.weightedGeometricMean (2 / 3) A B) := by
  intro A B X F fF
  obtain ⟨hA, hB, hAB, _⟩ := Matrix.exists_noncommuting_heinz_harmonic_primaryRpow_fin_two (𝕜 := 𝕜)
  have hA_inv : A⁻¹ = (3⁻¹ : ℝ) • Matrix.of ![![2, -1], ![-1, 2]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [A, Matrix.mul_apply, Fin.sum_univ_two,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)]; norm_cast; norm_num)
  have hB_inv : B⁻¹ = Matrix.of ![![2, -1], ![-1, 1]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hnotHerm : ¬ (A⁻¹ * B + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + B⁻¹ * A).IsHermitian :=
    fun hherm ↦ by
      have h01 : (A⁻¹ * B + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + B⁻¹ * A)ᴴ 0 1 =
          (A⁻¹ * B + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) + B⁻¹ * A) 0 1 := by rw [hherm.eq]
      rw [hA_inv, hB_inv] at h01
      simp only [A, B, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_eq_mul, mul_zero, add_zero, RCLike.star_def, map_add, map_mul, map_neg, map_one,
        map_ofNat, RCLike.conj_ofReal] at h01
      norm_cast at h01; norm_num at h01
  have h13 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h13_half : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have h23 : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h23_half : (2 / 3 : ℝ) ∈ Icc ((1 : ℝ) / 2) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hA, hB, hAB, hnotHerm,
    fun Φ ↦ ⟨heinz_unitarilyInvariant_refinement hA.posSemidef hB.posSemidef X Φ 2 h13,
      heinz_unitarilyInvariant_reverse_le_half_sharp hA.posSemidef hB.posSemidef X Φ 2 h13_half,
      heinz_unitarilyInvariant_reverse_half_le_sharp hA.posSemidef hB.posSemidef X Φ 2 h23_half⟩,
    heinz_frobenius_logConvexOn hA.posSemidef hB.posSemidef X,
    heinz_frobenius_sq_refinement hA.posSemidef hB.posSemidef X 2 h13,
    operator_young_refinement hA hB 2 h13,
    operator_arith_harm_refinement hA hB 2 h13,
    operator_arith_harm_reverse_le_half hA hB 2 h13_half,
    operator_arith_harm_reverse_half_le hA hB 2 h23_half,
    operator_geom_harm_kantorovich_refinement hA hB h13,
    operator_geom_harm_kantorovich_refinement hA hB h23⟩

end FinTwoCounterexamplesAndWitness

end Papers.arxiv_1606_06845
