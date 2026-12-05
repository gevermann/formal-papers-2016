module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgis Petridis, "Products of Differences in Prime Order Finite Fields", arXiv:1602.02142v1
(2016-02-05), https://arxiv.org/abs/1602.02142v1. Original paper copyright (c) 2016 Giorgis
Petridis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence

/-!
# Three-Dimensional Point–Plane Incidence Bounds for Dilates and Shifted Ratios

This module formalizes the two six-variable three-dimensional point–plane incidence estimates over
prime fields `ZMod p` used in the explicit Bourgain-type energy theorems, together with the
statement analysis and repaired bounds for the multiplicative energy inequality `Eₘ[A] ≤ #A ^ 3`:

1. **Dilate–difference quadruple bound (`Papers.arxiv_1602_02142.dilateDiffQuadCount`,
   `Papers.arxiv_1602_02142.exists_const_dilateDiffQuadCount_le_zmod`)**: counts solutions to
   `x₁ * (a₁ - a₂) = x₂ * (a₃ - a₄)` with `x₁, x₂ ∈ X` and `a₁, a₂, a₃, a₄ ∈ A`. When `0 ∉ X`
   and `(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, injective embedding into affine points
   `(x₁, a₃, x₁ * a₁)` and planes `(a₂, x₂, -(x₂ * a₄))` in `ZMod p × ZMod p × ZMod p` with
   collinearity multiplicity at most `max (#A) (#X)` yields the upper bound
   `C * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) + (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ)))`.
2. **Shifted-ratio quadruple bound (`Papers.arxiv_1602_02142.shiftRatioQuadCount`,
   `Papers.arxiv_1602_02142.exists_const_shiftRatioQuadCount_le_zmod`)**: counts solutions to
   `(a₄ + x₁) * (a₂' + x₂) = (a₂ + x₁) * (a₄' + x₂)` with `a₂ + x₁ ≠ 0` and `a₂' + x₂ ≠ 0`
   over `x₁, x₂ ∈ X` and `a₂, a₄, a₂', a₄' ∈ A`. Under `(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`,
   embedding into affine points `(x₁, a₂, (a₂ + x₁) * a₄')` and planes `(a₂', -x₂, a₄ * (a₂' + x₂))`
   yields the same asymptotic bound.
3. **Multiplicative energy discrepancy
   (`Papers.arxiv_1602_02142.mulEnergy_pair_zero_one_zmod_five`,
   `Papers.arxiv_1602_02142.not_forall_mulEnergy_le_cube`,
   `Papers.arxiv_1602_02142.mulEnergy_le_cube_of_zero_notMem`,
   `Papers.arxiv_1602_02142.mulEnergy_le_two_mul_cube`)**: shows that `{0, 1} : Finset (ZMod 5)`
   has multiplicative energy `10 > 8 = #{0, 1} ^ 3`, and proves the sharp repaired inequalities
   `Eₘ[A] ≤ #A ^ 3` whenever `0 ∉ A` and `Eₘ[A] ≤ 2 * #A ^ 3` for arbitrary finite subsets `A` of
   any field.

## Main declarations

- `Papers.arxiv_1602_02142.dilateDiffQuadCount`,
  `Papers.arxiv_1602_02142.dilateDiffQuadCount_def`,
  `Papers.arxiv_1602_02142.dilateDiffQuadCount_empty_left`,
  `Papers.arxiv_1602_02142.dilateDiffQuadCount_empty_right`,
  `Papers.arxiv_1602_02142.exists_const_dilateDiffQuadCount_le_zmod`.
- `Papers.arxiv_1602_02142.shiftRatioQuadCount`,
  `Papers.arxiv_1602_02142.shiftRatioQuadCount_def`,
  `Papers.arxiv_1602_02142.shiftRatioQuadCount_empty_left`,
  `Papers.arxiv_1602_02142.shiftRatioQuadCount_empty_right`,
  `Papers.arxiv_1602_02142.exists_const_shiftRatioQuadCount_le_zmod`.
- `Papers.arxiv_1602_02142.mulEnergy_pair_zero_one_zmod_five`,
  `Papers.arxiv_1602_02142.not_forall_mulEnergy_le_cube`,
  `Papers.arxiv_1602_02142.mulEnergy_le_cube_of_zero_notMem`,
  `Papers.arxiv_1602_02142.mulEnergy_le_two_mul_cube`.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
- Section 4, proof of Theorem 2 (lines 307–310): `dilateDiffQuadCount`,
  `exists_const_dilateDiffQuadCount_le_zmod`.
- Section 4, Theorem 5 (lines 319–324): `shiftRatioQuadCount`,
  `exists_const_shiftRatioQuadCount_le_zmod`.
- Section 4, line 318 (`E_×(A) ≤ |A|^3`): `mulEnergy_pair_zero_one_zmod_five`,
  `not_forall_mulEnergy_le_cube`, `mulEnergy_le_cube_of_zero_notMem`,
  `mulEnergy_le_two_mul_cube`.

## Formalization notes

- **Section 4, line 318 (`E_×(A) ≤ |A|^3` when `0 ∈ A`)**: the remark that the multiplicative
  energy `E_×(A) = Eₘ[A]` satisfies `Eₘ[A] ≤ #A ^ 3` fails when `0 ∈ A`: in `ZMod 5`,
  `A = {0, 1}` gives `Eₘ[A] = 10 > 8 = #A ^ 3` (`mulEnergy_pair_zero_one_zmod_five`,
  `not_forall_mulEnergy_le_cube`). Under the zero-exclusion hypothesis `(0 : F) ∉ A`,
  `Eₘ[A] ≤ #A ^ 3` holds over every field `F` (`mulEnergy_le_cube_of_zero_notMem`), and
  unconditionally `Eₘ[A] ≤ 2 * #A ^ 3` holds for all finite `A ⊆ F` (`mulEnergy_le_two_mul_cube`);
  see also `README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Combinatorics.Additive BigOperators

/-! ### Shared real algebraic reduction from affine Rudnev bounds -/

private lemma affinePlaneIncidences_le_quad_bound {F : Type*} [Field F] {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {P Q : Finset (F × F × F)} {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hP_card : (#P : ℝ) ≤ a ^ 2 * x) (hQ_card : (#Q : ℝ) ≤ a ^ 2 * x)
    (hP_p : a ^ 2 * x ≤ C₀ * (p : ℝ) ^ 2)
    (hcol : (Projectivization.affineMaxCollinear P : ℝ) ≤ a + x) :
    (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
      (2 * Projectivization.rudnevPartitionConst C_rud C₀) *
        (a ^ 3 * x ^ (3 / 2 : ℝ) + a ^ 2 * x * (a + x)) := by
  have hCpart : 0 ≤ Projectivization.rudnevPartitionConst C_rud C₀ :=
    (Projectivization.rudnevPartitionConst_pos hRud.pos hC₀).le
  have hinc :=
    Projectivization.affinePlaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
      hRud hC₀ (Q := Q) (hP_card.trans hP_p)
  have hsqrtP : Real.sqrt (#P : ℝ) ≤ a * Real.sqrt x := by
    calc
      Real.sqrt (#P : ℝ) ≤ Real.sqrt (a ^ 2 * x) := Real.sqrt_le_sqrt hP_card
      _ = Real.sqrt (a ^ 2) * Real.sqrt x := Real.sqrt_mul (sq_nonneg a) x
      _ = a * Real.sqrt x := by rw [Real.sqrt_sq ha]
  have hsqrtQ : Real.sqrt (#Q : ℝ) ≤ a * Real.sqrt x := by
    calc
      Real.sqrt (#Q : ℝ) ≤ Real.sqrt (a ^ 2 * x) := Real.sqrt_le_sqrt hQ_card
      _ = Real.sqrt (a ^ 2) * Real.sqrt x := Real.sqrt_mul (sq_nonneg a) x
      _ = a * Real.sqrt x := by rw [Real.sqrt_sq ha]
  have hx_rpow : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · rw [Real.sqrt_eq_rpow]
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      norm_num
  have hQP_term : (#Q : ℝ) * Real.sqrt (#P : ℝ) ≤ a ^ 3 * x ^ (3 / 2 : ℝ) := by
    calc
      (#Q : ℝ) * Real.sqrt (#P : ℝ) ≤ (a ^ 2 * x) * (a * Real.sqrt x) :=
        mul_le_mul hQ_card hsqrtP (Real.sqrt_nonneg _) (by positivity)
      _ = a ^ 3 * (x * Real.sqrt x) := by ring
      _ = a ^ 3 * x ^ (3 / 2 : ℝ) := by rw [hx_rpow]
  have hPQ_term : (#P : ℝ) * Real.sqrt (#Q : ℝ) ≤ a ^ 3 * x ^ (3 / 2 : ℝ) := by
    calc
      (#P : ℝ) * Real.sqrt (#Q : ℝ) ≤ (a ^ 2 * x) * (a * Real.sqrt x) :=
        mul_le_mul hP_card hsqrtQ (Real.sqrt_nonneg _) (by positivity)
      _ = a ^ 3 * (x * Real.sqrt x) := by ring
      _ = a ^ 3 * x ^ (3 / 2 : ℝ) := by rw [hx_rpow]
  have hcol_term :
      (Projectivization.affineMaxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ)) ≤
        2 * (a ^ 2 * x * (a + x)) := by
    calc
      (Projectivization.affineMaxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))
          ≤ (a + x) * (a ^ 2 * x + a ^ 2 * x) :=
        mul_le_mul hcol (add_le_add hP_card hQ_card) (by positivity) (by positivity)
      _ = 2 * (a ^ 2 * x * (a + x)) := by ring
  calc
    (Projectivization.affinePlaneIncidences P Q : ℝ)
        ≤ Projectivization.rudnevPartitionConst C_rud C₀ *
            ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
              (Projectivization.affineMaxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))) := hinc
    _ ≤ Projectivization.rudnevPartitionConst C_rud C₀ *
          (2 * (a ^ 3 * x ^ (3 / 2 : ℝ) + a ^ 2 * x * (a + x))) := by
        refine mul_le_mul_of_nonneg_left ?_ hCpart
        linarith
    _ = (2 * Projectivization.rudnevPartitionConst C_rud C₀) *
          (a ^ 3 * x ^ (3 / 2 : ℝ) + a ^ 2 * x * (a + x)) := by ring

/-! ### First 6-variable incidence bound for dilates of differences -/

section DilateDiffQuad

/-- Number of solutions to `x₁ * (a₁ - a₂) = x₂ * (a₃ - a₄)` with `x₁, x₂ ∈ X` and
`a₁, a₂, a₃, a₄ ∈ A`, encoded as pairs `((x₁, a₁, a₂), (x₂, a₃, a₄))` in
`(X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A)`. -/
def dilateDiffQuadCount {R : Type*} [Ring R] [DecidableEq R] (A X : Finset R) : ℕ :=
  #{q ∈ (X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A) |
    q.1.1 * (q.1.2.1 - q.1.2.2) = q.2.1 * (q.2.2.1 - q.2.2.2)}

/-- Definitional unfolding of `Finset.dilateDiffQuadCount`. -/
lemma dilateDiffQuadCount_def {R : Type*} [Ring R] [DecidableEq R] (A X : Finset R) :
    dilateDiffQuadCount A X =
      #{q ∈ (X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A) |
        q.1.1 * (q.1.2.1 - q.1.2.2) = q.2.1 * (q.2.2.1 - q.2.2.2)} := rfl

/-- `dilateDiffQuadCount ∅ X` evaluates to `0`. -/
@[simp, grind =]
lemma dilateDiffQuadCount_empty_left {R : Type*} [Ring R] [DecidableEq R] (X : Finset R) :
    dilateDiffQuadCount ∅ X = 0 := by
  simp [dilateDiffQuadCount_def]

/-- `dilateDiffQuadCount A ∅` evaluates to `0`. -/
@[simp, grind =]
lemma dilateDiffQuadCount_empty_right {R : Type*} [Ring R] [DecidableEq R] (A : Finset R) :
    dilateDiffQuadCount A ∅ = 0 := by
  simp [dilateDiffQuadCount_def]

private lemma affineMaxCollinear_dilateDiff_le {F : Type*} [Field F] [DecidableEq F]
    {A X : Finset F} (hX0 : (0 : F) ∉ X) :
    Projectivization.affineMaxCollinear
      ((X ×ˢ A ×ˢ A).image fun u ↦ (u.1, u.2.2, u.1 * u.2.1)) ≤ max (#A) (#X) := by
  let toPt : F × F × F → F × F × F := fun u ↦ (u.1, u.2.2, u.1 * u.2.1)
  let P : Finset (F × F × F) := (X ×ˢ A ×ˢ A).image toPt
  refine Projectivization.affineMaxCollinear_le_iff.mpr fun L hLP hLcol ↦ ?_
  rcases L.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  obtain ⟨u₀, hu₀, hq₀_eq⟩ := mem_image.mp (hLP hq₀)
  rcases mem_product.mp hu₀ with ⟨hx₀, ha₀⟩
  rcases mem_product.mp ha₀ with ⟨ha₁₀, -⟩
  have hx₀_ne : u₀.1 ≠ 0 := fun h ↦ hX0 (h ▸ hx₀)
  have hApos : 1 ≤ #A := one_le_card.mpr ⟨u₀.2.1, ha₁₀⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 hq₀)).mp hLcol
  by_cases hv1 : v.1 ≠ 0
  · refine (card_le_card_of_injOn (fun p ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_))
      |>.trans (le_max_right (#A) (#X))
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
      exact (mem_product.mp hu).1
    · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
      obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
      have hmul : r₁ * v.1 = r₂ * v.1 := by simpa [vadd_eq_add] using hEq
      rw [mul_right_cancel₀ hv1 hmul]
  · by_cases hv22 : v.2.2 ≠ 0
    · by_cases hv21 : v.2.1 ≠ 0
      · refine (card_le_card_of_injOn (fun p ↦ p.2.1) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)) |>.trans (le_max_left (#A) (#X))
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
          exact (mem_product.mp (mem_product.mp hu).2).2
        · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
          obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
          have hmul : r₁ * v.2.1 = r₂ * v.2.1 := by simpa [vadd_eq_add] using hEq
          rw [mul_right_cancel₀ hv21 hmul]
      · have hv1_eq : v.1 = 0 := not_not.mp hv1
        refine (card_le_card_of_injOn (fun p ↦ u₀.1⁻¹ * p.2.2) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)) |>.trans (le_max_left (#A) (#X))
        · obtain ⟨r, hr⟩ := hv p (mem_coe.mpr hp)
          have hp1 : p.1 = q₀.1 := by
            have := congrArg Prod.fst hr
            simpa [vadd_eq_add, hv1_eq] using this
          obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
          have hu1 : u.1 = u₀.1 := hp1.trans (congrArg Prod.fst hq₀_eq).symm
          have ha₁ : u.2.1 ∈ A := (mem_product.mp (mem_product.mp hu).2).1
          change u₀.1⁻¹ * (u.1 * u.2.1) ∈ A
          simpa [hu1, hx₀_ne] using ha₁
        · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
          obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
          have hp22 : (r₁ • v +ᵥ q₀).2.2 = (r₂ • v +ᵥ q₀).2.2 :=
            mul_left_cancel₀ (inv_ne_zero hx₀_ne) hEq
          have hmul : r₁ * v.2.2 = r₂ * v.2.2 := by simpa [vadd_eq_add] using hp22
          rw [mul_right_cancel₀ hv22 hmul]
    · by_cases hv21 : v.2.1 ≠ 0
      · refine (card_le_card_of_injOn (fun p ↦ p.2.1) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)) |>.trans (le_max_left (#A) (#X))
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
          exact (mem_product.mp (mem_product.mp hu).2).2
        · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
          obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
          have hmul : r₁ * v.2.1 = r₂ * v.2.1 := by simpa [vadd_eq_add] using hEq
          rw [mul_right_cancel₀ hv21 hmul]
      · have hv0 : v = 0 := Prod.ext (not_not.mp hv1) (Prod.ext (not_not.mp hv21) (not_not.mp hv22))
        have hsub : L ⊆ {q₀} := fun p hp ↦ by
          obtain ⟨r, rfl⟩ := hv p (mem_coe.mpr hp)
          simp [hv0]
        exact (card_le_card hsub).trans (by simpa using hApos.trans (le_max_left (#A) (#X)))

/-- Uniform prime-field incidence bound for `dilateDiffQuadCount`: for every `0 ≤ C₀`, there
exists `0 < C` such that for every prime `p` and subsets `A, X : Finset (ZMod p)` with `0 ∉ X` and
`(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, `dilateDiffQuadCount A X` is at most
`C * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) + (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ)))`. -/
theorem exists_const_dilateDiffQuadCount_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (0 : ZMod p) ∉ X → (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (dilateDiffQuadCount A X : ℝ) ≤
            C * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) +
              (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ))) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{0}
  refine ⟨2 * Projectivization.rudnevPartitionConst C_rud C₀,
    by have := Projectivization.rudnevPartitionConst_pos hU.pos hC₀; positivity,
    fun p _ A X hX0 hcard ↦ ?_⟩
  classical
  let toPt : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun u ↦ (u.1, u.2.2, u.1 * u.2.1)
  let toPl : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun u ↦ (u.2.1, u.1, -(u.1 * u.2.2))
  let P : Finset (ZMod p × ZMod p × ZMod p) := (X ×ˢ A ×ˢ A).image toPt
  let Q : Finset (ZMod p × ZMod p × ZMod p) := (X ×ˢ A ×ˢ A).image toPl
  have hPt_inj : Set.InjOn toPt (X ×ˢ A ×ˢ A : Finset (ZMod p × ZMod p × ZMod p)) := by
    rintro ⟨x₁, a₁, a₃⟩ hu₁ ⟨x₂, a₂, a₄⟩ hu₂ hEq
    simp only [toPt, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, hmul⟩
    have hx₁ : x₁ ≠ 0 := fun h ↦ hX0 (h ▸ (mem_product.mp (mem_coe.mp hu₁)).1)
    rw [mul_left_cancel₀ hx₁ hmul]
  have hPl_inj : Set.InjOn toPl (X ×ˢ A ×ˢ A : Finset (ZMod p × ZMod p × ZMod p)) := by
    rintro ⟨x₁, a₁, a₃⟩ hu₁ ⟨x₂, a₂, a₄⟩ hu₂ hEq
    simp only [toPl, Prod.mk.injEq, neg_inj] at hEq
    rcases hEq with ⟨rfl, rfl, hmul⟩
    have hx₁ : x₁ ≠ 0 := fun h ↦ hX0 (h ▸ (mem_product.mp (mem_coe.mp hu₁)).1)
    rw [mul_left_cancel₀ hx₁ hmul]
  have hcount_le : dilateDiffQuadCount A X ≤ Projectivization.affinePlaneIncidences P Q := by
    rw [dilateDiffQuadCount_def, Projectivization.affinePlaneIncidences_eq_card_filter]
    let f : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) →
        (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) :=
      fun q ↦ (toPt (q.1.1, q.1.2.1, q.2.2.1), toPl (q.2.1, q.1.2.2, q.2.2.2))
    refine card_le_card_of_injOn f (fun q hq ↦ ?_) ?_
    · simp only [mem_coe, mem_filter, mem_product] at hq ⊢
      rcases hq with ⟨⟨⟨hx₁, ha₁, ha₂⟩, ⟨hx₂, ha₃, ha₄⟩⟩, heq⟩
      refine ⟨⟨mem_image_of_mem _ (mem_product.mpr ⟨hx₁, mem_product.mpr ⟨ha₁, ha₃⟩⟩),
        mem_image_of_mem _ (mem_product.mpr ⟨hx₂, mem_product.mpr ⟨ha₂, ha₄⟩⟩)⟩, ?_⟩
      change q.1.1 * q.1.2.1 = q.1.2.2 * q.1.1 + q.2.1 * q.2.2.1 + -(q.2.1 * q.2.2.2)
      linear_combination heq
    · rintro ⟨⟨x₁, a₁, a₂⟩, ⟨x₂, a₃, a₄⟩⟩ hq₁ ⟨⟨x₁', a₁', a₂'⟩, ⟨x₂', a₃', a₄'⟩⟩ hq₂ hEq
      simp only [mem_coe, mem_filter, mem_product] at hq₁ hq₂
      rcases hq₁ with ⟨⟨⟨hx₁, ha₁, ha₂⟩, ⟨hx₂, ha₃, ha₄⟩⟩, -⟩
      rcases hq₂ with ⟨⟨⟨hx₁', ha₁', ha₂'⟩, ⟨hx₂', ha₃', ha₄'⟩⟩, -⟩
      have h1 := hPt_inj (mem_coe.mpr (mem_product.mpr ⟨hx₁, mem_product.mpr ⟨ha₁, ha₃⟩⟩))
        (mem_coe.mpr (mem_product.mpr ⟨hx₁', mem_product.mpr ⟨ha₁', ha₃'⟩⟩)) (Prod.mk.inj hEq).1
      have h2 := hPl_inj (mem_coe.mpr (mem_product.mpr ⟨hx₂, mem_product.mpr ⟨ha₂, ha₄⟩⟩))
        (mem_coe.mpr (mem_product.mpr ⟨hx₂', mem_product.mpr ⟨ha₂', ha₄'⟩⟩)) (Prod.mk.inj hEq).2
      rcases Prod.mk.inj h1 with ⟨rfl, rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl, rfl⟩
      rfl
  have hP_card : (#P : ℝ) ≤ (#A : ℝ) ^ 2 * (#X : ℝ) := by
    have hP_nat : #P ≤ #A ^ 2 * #X := by
      calc
        #P ≤ #(X ×ˢ A ×ˢ A) := card_image_le
        _ = #A ^ 2 * #X := by rw [card_product, card_product, sq]; ring
    exact_mod_cast hP_nat
  have hQ_card : (#Q : ℝ) ≤ (#A : ℝ) ^ 2 * (#X : ℝ) := by
    have hQ_nat : #Q ≤ #A ^ 2 * #X := by
      calc
        #Q ≤ #(X ×ˢ A ×ˢ A) := card_image_le
        _ = #A ^ 2 * #X := by rw [card_product, card_product, sq]; ring
    exact_mod_cast hQ_nat
  have hcol : (Projectivization.affineMaxCollinear P : ℝ) ≤ (#A : ℝ) + (#X : ℝ) := by
    have h1 : Projectivization.affineMaxCollinear P ≤ #A + #X :=
      (affineMaxCollinear_dilateDiff_le hX0).trans
        (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    exact_mod_cast h1
  exact (by exact_mod_cast hcount_le :
      (dilateDiffQuadCount A X : ℝ) ≤ (Projectivization.affinePlaneIncidences P Q : ℝ)).trans
    (affinePlaneIncidences_le_quad_bound (hU.rudnevPointPlaneBound_zmod p) hC₀
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hP_card hQ_card hcard hcol)

end DilateDiffQuad

/-! ### Second 6-variable incidence bound for shifted ratios -/

section ShiftRatioQuad

/-- Number of solutions to `(a₄ + x₁) * (a₂' + x₂) = (a₂ + x₁) * (a₄' + x₂)` with
`a₂ + x₁ ≠ 0`, `a₂' + x₂ ≠ 0`, `x₁, x₂ ∈ X`, and `a₂, a₄, a₂', a₄' ∈ A`, encoded as pairs
`((x₁, a₂, a₄), (x₂, a₂', a₄'))` in `(X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A)`. -/
def shiftRatioQuadCount {R : Type*} [CommRing R] [DecidableEq R] (A X : Finset R) : ℕ :=
  #{q ∈ (X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A) |
    q.1.2.1 + q.1.1 ≠ 0 ∧ q.2.2.1 + q.2.1 ≠ 0 ∧
      (q.1.2.2 + q.1.1) * (q.2.2.1 + q.2.1) = (q.1.2.1 + q.1.1) * (q.2.2.2 + q.2.1)}

/-- Definitional unfolding of `Finset.shiftRatioQuadCount`. -/
lemma shiftRatioQuadCount_def {R : Type*} [CommRing R] [DecidableEq R] (A X : Finset R) :
    shiftRatioQuadCount A X =
      #{q ∈ (X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A) |
        q.1.2.1 + q.1.1 ≠ 0 ∧ q.2.2.1 + q.2.1 ≠ 0 ∧
          (q.1.2.2 + q.1.1) * (q.2.2.1 + q.2.1) = (q.1.2.1 + q.1.1) * (q.2.2.2 + q.2.1)} := rfl

/-- `shiftRatioQuadCount ∅ X` evaluates to `0`. -/
@[simp, grind =]
lemma shiftRatioQuadCount_empty_left {R : Type*} [CommRing R] [DecidableEq R] (X : Finset R) :
    shiftRatioQuadCount ∅ X = 0 := by
  simp [shiftRatioQuadCount_def]

/-- `shiftRatioQuadCount A ∅` evaluates to `0`. -/
@[simp, grind =]
lemma shiftRatioQuadCount_empty_right {R : Type*} [CommRing R] [DecidableEq R] (A : Finset R) :
    shiftRatioQuadCount A ∅ = 0 := by
  simp [shiftRatioQuadCount_def]

private lemma affineMaxCollinear_shiftRatio_le {F : Type*} [Field F] [DecidableEq F]
    (A X : Finset F) :
    Projectivization.affineMaxCollinear
      (((X ×ˢ A ×ˢ A).filter fun u ↦ u.2.1 + u.1 ≠ 0).image
        fun u ↦ (u.1, u.2.1, (u.2.1 + u.1) * u.2.2)) ≤ max (#A) (#X) := by
  let S : Finset (F × F × F) := (X ×ˢ A ×ˢ A).filter fun u ↦ u.2.1 + u.1 ≠ 0
  let toPt : F × F × F → F × F × F := fun u ↦ (u.1, u.2.1, (u.2.1 + u.1) * u.2.2)
  let P : Finset (F × F × F) := S.image toPt
  refine Projectivization.affineMaxCollinear_le_iff.mpr fun L hLP hLcol ↦ ?_
  rcases L.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  obtain ⟨u₀, hu₀, hq₀_eq⟩ := mem_image.mp (hLP hq₀)
  rcases mem_filter.mp hu₀ with ⟨hu₀_prod, hu₀_nz⟩
  rcases mem_product.mp hu₀_prod with ⟨-, ha₀⟩
  rcases mem_product.mp ha₀ with ⟨ha₂₀, -⟩
  have hApos : 1 ≤ #A := one_le_card.mpr ⟨u₀.2.1, ha₂₀⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 hq₀)).mp hLcol
  by_cases hv1 : v.1 ≠ 0
  · refine (card_le_card_of_injOn (fun p ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_))
      |>.trans (le_max_right (#A) (#X))
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
      exact (mem_product.mp (mem_filter.mp hu).1).1
    · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
      obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
      have hmul : r₁ * v.1 = r₂ * v.1 := by simpa [vadd_eq_add] using hEq
      rw [mul_right_cancel₀ hv1 hmul]
  · by_cases hv21 : v.2.1 ≠ 0
    · refine (card_le_card_of_injOn (fun p ↦ p.2.1) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)) |>.trans (le_max_left (#A) (#X))
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
        exact (mem_product.mp (mem_product.mp (mem_filter.mp hu).1).2).1
      · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
        obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
        have hmul : r₁ * v.2.1 = r₂ * v.2.1 := by simpa [vadd_eq_add] using hEq
        rw [mul_right_cancel₀ hv21 hmul]
    · by_cases hv22 : v.2.2 ≠ 0
      · have hv1_eq : v.1 = 0 := not_not.mp hv1
        have hv21_eq : v.2.1 = 0 := not_not.mp hv21
        refine (card_le_card_of_injOn (fun p ↦ (u₀.2.1 + u₀.1)⁻¹ * p.2.2) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)) |>.trans (le_max_left (#A) (#X))
        · obtain ⟨r, hr⟩ := hv p (mem_coe.mpr hp)
          have hp1 : p.1 = q₀.1 := by
            have := congrArg Prod.fst hr
            simpa [vadd_eq_add, hv1_eq] using this
          have hp21 : p.2.1 = q₀.2.1 := by
            have := congrArg (fun x ↦ x.2.1) hr
            simpa [vadd_eq_add, hv21_eq] using this
          obtain ⟨u, hu, rfl⟩ := mem_image.mp (hLP hp)
          have hu1 : u.1 = u₀.1 := hp1.trans (congrArg Prod.fst hq₀_eq).symm
          have hu21 : u.2.1 = u₀.2.1 := hp21.trans (congrArg (fun x ↦ x.2.1) hq₀_eq).symm
          have hu22 : u.2.2 ∈ A := (mem_product.mp (mem_product.mp (mem_filter.mp hu).1).2).2
          change (u₀.2.1 + u₀.1)⁻¹ * ((u.2.1 + u.1) * u.2.2) ∈ A
          simpa [hu1, hu21, hu₀_nz] using hu22
        · obtain ⟨r₁, rfl⟩ := hv p₁ (mem_coe.mpr hp₁)
          obtain ⟨r₂, rfl⟩ := hv p₂ (mem_coe.mpr hp₂)
          have hp22 : (r₁ • v +ᵥ q₀).2.2 = (r₂ • v +ᵥ q₀).2.2 :=
            mul_left_cancel₀ (inv_ne_zero hu₀_nz) hEq
          have hmul : r₁ * v.2.2 = r₂ * v.2.2 := by simpa [vadd_eq_add] using hp22
          rw [mul_right_cancel₀ hv22 hmul]
      · have hv0 : v = 0 := Prod.ext (not_not.mp hv1) (Prod.ext (not_not.mp hv21) (not_not.mp hv22))
        have hsub : L ⊆ {q₀} := fun p hp ↦ by
          obtain ⟨r, rfl⟩ := hv p (mem_coe.mpr hp)
          simp [hv0]
        exact (card_le_card hsub).trans (by simpa using hApos.trans (le_max_left (#A) (#X)))

/-- Uniform prime-field incidence bound for `shiftRatioQuadCount`: for every `0 ≤ C₀`, there exists
`0 < C` such that for every prime `p` and subsets `A, X : Finset (ZMod p)` with
`(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, `shiftRatioQuadCount A X` is at most
`C * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) + (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ)))`. -/
theorem exists_const_shiftRatioQuadCount_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (shiftRatioQuadCount A X : ℝ) ≤
            C * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) +
              (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ))) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{0}
  refine ⟨2 * Projectivization.rudnevPartitionConst C_rud C₀,
    by have := Projectivization.rudnevPartitionConst_pos hU.pos hC₀; positivity,
    fun p _ A X hcard ↦ ?_⟩
  classical
  let S : Finset (ZMod p × ZMod p × ZMod p) :=
    (X ×ˢ A ×ˢ A).filter fun u ↦ u.2.1 + u.1 ≠ 0
  let toPt : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun u ↦ (u.1, u.2.1, (u.2.1 + u.1) * u.2.2)
  let toPl : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun u ↦ (u.2.1, -u.1, u.2.2 * (u.2.1 + u.1))
  let P : Finset (ZMod p × ZMod p × ZMod p) := S.image toPt
  let Q : Finset (ZMod p × ZMod p × ZMod p) := S.image toPl
  have hPt_inj : Set.InjOn toPt (S : Set (ZMod p × ZMod p × ZMod p)) := by
    rintro ⟨x₁, a₁, b₁⟩ hu₁ ⟨x₂, a₂, b₂⟩ hu₂ hEq
    simp only [toPt, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, hmul⟩
    have hnz : a₁ + x₁ ≠ 0 := (mem_filter.mp (mem_coe.mp hu₁)).2
    rw [mul_left_cancel₀ hnz hmul]
  have hPl_inj : Set.InjOn toPl (S : Set (ZMod p × ZMod p × ZMod p)) := by
    rintro ⟨x₁, a₁, b₁⟩ hu₁ ⟨x₂, a₂, b₂⟩ hu₂ hEq
    simp only [toPl, Prod.mk.injEq, neg_inj] at hEq
    rcases hEq with ⟨rfl, rfl, hmul⟩
    have hnz : a₁ + x₁ ≠ 0 := (mem_filter.mp (mem_coe.mp hu₁)).2
    rw [mul_right_cancel₀ hnz hmul]
  have hcount_le : shiftRatioQuadCount A X ≤ Projectivization.affinePlaneIncidences P Q := by
    rw [shiftRatioQuadCount_def, Projectivization.affinePlaneIncidences_eq_card_filter]
    let f : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) →
        (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) :=
      fun q ↦ (toPt (q.1.1, q.1.2.1, q.2.2.2), toPl (q.2.1, q.2.2.1, q.1.2.2))
    refine card_le_card_of_injOn f (fun q hq ↦ ?_) ?_
    · simp only [mem_coe, mem_filter, mem_product] at hq ⊢
      rcases hq with ⟨⟨⟨hx₁, ha₂, ha₄⟩, ⟨hx₂, ha₂', ha₄'⟩⟩, hnz₁, hnz₂, heq⟩
      have hs₁ : (q.1.1, q.1.2.1, q.2.2.2) ∈ S :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx₁, mem_product.mpr ⟨ha₂, ha₄'⟩⟩, hnz₁⟩
      have hs₂ : (q.2.1, q.2.2.1, q.1.2.2) ∈ S :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx₂, mem_product.mpr ⟨ha₂', ha₄⟩⟩, hnz₂⟩
      refine ⟨⟨mem_image_of_mem _ hs₁, mem_image_of_mem _ hs₂⟩, ?_⟩
      change (q.1.2.1 + q.1.1) * q.2.2.2 =
        q.2.2.1 * q.1.1 + -q.2.1 * q.1.2.1 + q.1.2.2 * (q.2.2.1 + q.2.1)
      linear_combination -heq
    · rintro ⟨⟨x₁, a₂, a₄⟩, ⟨x₂, a₂', a₄'⟩⟩ hq₁ ⟨⟨x₁', b₂, b₄⟩, ⟨x₂', b₂', b₄'⟩⟩ hq₂ hEq
      simp only [mem_coe, mem_filter, mem_product] at hq₁ hq₂
      rcases hq₁ with ⟨⟨⟨hx₁, ha₂, ha₄⟩, ⟨hx₂, ha₂', ha₄'⟩⟩, hnz₁, hnz₂, -⟩
      rcases hq₂ with ⟨⟨⟨hx₁', hb₂, hb₄⟩, ⟨hx₂', hb₂', hb₄'⟩⟩, hnz₁', hnz₂', -⟩
      have h1 := hPt_inj
        (mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hx₁, mem_product.mpr ⟨ha₂, ha₄'⟩⟩, hnz₁⟩))
        (mem_coe.mpr
          (mem_filter.mpr ⟨mem_product.mpr ⟨hx₁', mem_product.mpr ⟨hb₂, hb₄'⟩⟩, hnz₁'⟩))
        (Prod.mk.inj hEq).1
      have h2 := hPl_inj
        (mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hx₂, mem_product.mpr ⟨ha₂', ha₄⟩⟩, hnz₂⟩))
        (mem_coe.mpr
          (mem_filter.mpr ⟨mem_product.mpr ⟨hx₂', mem_product.mpr ⟨hb₂', hb₄⟩⟩, hnz₂'⟩))
        (Prod.mk.inj hEq).2
      rcases Prod.mk.inj h1 with ⟨rfl, rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl, rfl⟩
      rfl
  have hP_card : (#P : ℝ) ≤ (#A : ℝ) ^ 2 * (#X : ℝ) := by
    have hP_nat : #P ≤ #A ^ 2 * #X := by
      calc
        #P ≤ #S := card_image_le
        _ ≤ #(X ×ˢ A ×ˢ A) := card_filter_le _ _
        _ = #A ^ 2 * #X := by rw [card_product, card_product, sq]; ring
    exact_mod_cast hP_nat
  have hQ_card : (#Q : ℝ) ≤ (#A : ℝ) ^ 2 * (#X : ℝ) := by
    have hQ_nat : #Q ≤ #A ^ 2 * #X := by
      calc
        #Q ≤ #S := card_image_le
        _ ≤ #(X ×ˢ A ×ˢ A) := card_filter_le _ _
        _ = #A ^ 2 * #X := by rw [card_product, card_product, sq]; ring
    exact_mod_cast hQ_nat
  have hcol : (Projectivization.affineMaxCollinear P : ℝ) ≤ (#A : ℝ) + (#X : ℝ) := by
    have h1 : Projectivization.affineMaxCollinear P ≤ #A + #X :=
      (affineMaxCollinear_shiftRatio_le A X).trans
        (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    exact_mod_cast h1
  exact (by exact_mod_cast hcount_le :
      (shiftRatioQuadCount A X : ℝ) ≤ (Projectivization.affinePlaneIncidences P Q : ℝ)).trans
    (affinePlaneIncidences_le_quad_bound (hU.rudnevPointPlaneBound_zmod p) hC₀
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hP_card hQ_card hcard hcol)

end ShiftRatioQuad

/-! ### Multiplicative energy cube bound discrepancy and sharp repairs -/

section MultiplicativeEnergyDiscrepancy

/-- Explicit counterexample to `Eₘ[A] ≤ #A ^ 3` in `ZMod 5`: for `A = {0, 1}`, `Eₘ[A] = 10`
while `#A ^ 3 = 8`. -/
theorem mulEnergy_pair_zero_one_zmod_five :
    let A : Finset (ZMod 5) := {0, 1}
    Eₘ[A] = 10 ∧ #A ^ 3 < Eₘ[A] := by
  decide

/-- Refutation of the unrestricted prime-field multiplicative energy cube inequality
`Eₘ[A] ≤ #A ^ 3` when `0` is allowed in `A`. -/
theorem not_forall_mulEnergy_le_cube :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), Eₘ[A] ≤ #A ^ 3 := by
  intro h
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 := h 5 ({0, 1} : Finset (ZMod 5))
  have h10 := mulEnergy_pair_zero_one_zmod_five
  omega

/-- Over any field `F`, if `(0 : F) ∉ A`, then `Eₘ[A] ≤ #A ^ 3`. -/
theorem mulEnergy_le_cube_of_zero_notMem {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (h0 : (0 : F) ∉ A) : Eₘ[A] ≤ #A ^ 3 := by
  rw [mulEnergy, show #A ^ 3 = #(A ×ˢ A ×ˢ A) by rw [card_product, card_product, pow_succ', sq]]
  refine card_le_card_of_injOn (fun x : (F × F) × F × F ↦ (x.1.1, x.1.2, x.2.1))
    (fun x hx ↦ ?_) (fun x hx y hy hEq ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_product] at hx ⊢
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1⟩
  · simp only [mem_coe, mem_filter, mem_product] at hx hy
    rcases Prod.mk.inj hEq with ⟨hx11, hx12_21⟩
    rcases Prod.mk.inj hx12_21 with ⟨hx12, hx21⟩
    have ha₂_ne : x.1.2 ≠ 0 := fun h ↦ h0 (h ▸ hx.1.1.2)
    have hmul : x.1.2 * x.2.2 = x.1.2 * y.2.2 := by
      calc
        x.1.2 * x.2.2 = x.1.1 * x.2.1 := hx.2.symm
        _ = y.1.1 * y.2.1 := by rw [hx11, hx21]
        _ = y.1.2 * y.2.2 := hy.2
        _ = x.1.2 * y.2.2 := by rw [hx12]
    exact Prod.ext (Prod.ext hx11 hx12) (Prod.ext hx21 (mul_left_cancel₀ ha₂_ne hmul))

/-- Unconditional multiplicative energy cube bound over any field `F`: `Eₘ[A] ≤ 2 * #A ^ 3`
for every finite subset `A ⊆ F` (including sets containing `0`). -/
theorem mulEnergy_le_two_mul_cube {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    Eₘ[A] ≤ 2 * #A ^ 3 := by
  by_cases h0 : (0 : F) ∈ A
  · let A₀ : Finset F := A.erase 0
    let k : ℕ := #A₀
    have hk_add : #A = k + 1 := (card_erase_add_one h0).symm
    have hnz : Eₘ[A₀] ≤ k ^ 3 := mulEnergy_le_cube_of_zero_notMem (notMem_erase 0 A)
    let Q : Finset ((F × F) × F × F) :=
      {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 * x.2.1 = x.1.2 * x.2.2}
    let Qnz : Finset ((F × F) × F × F) :=
      {x ∈ (A₀ ×ˢ A₀) ×ˢ A₀ ×ˢ A₀ | x.1.1 * x.2.1 = x.1.2 * x.2.2}
    let Z : Finset (F × F) := {p ∈ A ×ˢ A | p.1 = 0 ∨ p.2 = 0}
    let Qz : Finset ((F × F) × F × F) := (Z ×ˢ Z).image fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hQsub : Q ⊆ Qnz ∪ Qz := by
      rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
      simp only [Q, mem_filter, mem_product] at hx
      rcases hx with ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, heq⟩
      by_cases ha₁0 : a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
          ⟨mem_erase.mpr ⟨ha₁0.1, ha₁⟩, mem_erase.mpr ⟨ha₁0.2.1, ha₂⟩⟩,
          mem_product.mpr ⟨mem_erase.mpr ⟨ha₁0.2.2.1, hb₁⟩,
            mem_erase.mpr ⟨ha₁0.2.2.2, hb₂⟩⟩⟩, heq⟩)
      · refine mem_union_right _ ?_
        have hzero : (a₁ = 0 ∨ b₁ = 0) ∧ (a₂ = 0 ∨ b₂ = 0) := by
          by_cases h1 : a₁ = 0 ∨ b₁ = 0
          · have hmul0 : a₂ * b₂ = 0 := by
              rcases h1 with rfl | rfl <;> simpa using heq.symm
            exact ⟨h1, mul_eq_zero.mp hmul0⟩
          · have hmul0 : a₁ * b₁ = 0 := by
              have h2 : a₂ = 0 ∨ b₂ = 0 := by tauto
              rcases h2 with rfl | rfl <;> simpa using heq
            exact ⟨mul_eq_zero.mp hmul0, by tauto⟩
        refine mem_image.mpr ⟨((a₁, b₁), (a₂, b₂)), mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha₁, hb₁⟩, hzero.1⟩,
            mem_filter.mpr ⟨mem_product.mpr ⟨ha₂, hb₂⟩, hzero.2⟩⟩, rfl⟩
    have hZ_disj : Disjoint Z (A₀ ×ˢ A₀) := disjoint_left.mpr fun p hpZ hp0 ↦ by
      rcases mem_filter.mp hpZ with ⟨-, hp⟩
      rcases mem_product.mp hp0 with ⟨hp1, hp2⟩
      rcases hp with h1 | h2
      · exact (mem_erase.mp hp1).1 h1
      · exact (mem_erase.mp hp2).1 h2
    have hZ_union : Z ∪ (A₀ ×ˢ A₀) = A ×ˢ A := by
      ext ⟨x, y⟩
      simp only [Z, A₀, mem_union, mem_filter, mem_product, mem_erase]
      tauto
    have hZ_card : #Z = 2 * k + 1 := by
      have hsum : #Z + k ^ 2 = (k + 1) ^ 2 := by
        calc
          #Z + k ^ 2 = #Z + #(A₀ ×ˢ A₀) := by rw [card_product, sq]
          _ = #(Z ∪ (A₀ ×ˢ A₀)) := (card_union_of_disjoint hZ_disj).symm
          _ = #(A ×ˢ A) := by rw [hZ_union]
          _ = (k + 1) ^ 2 := by rw [card_product, hk_add, sq]
      nlinarith
    have hQz_card : #Qz ≤ (2 * k + 1) ^ 2 := by
      calc
        #Qz ≤ #(Z ×ˢ Z) := card_image_le
        _ = (2 * k + 1) ^ 2 := by rw [card_product, hZ_card, sq]
    calc
      Eₘ[A] = #Q := rfl
      _ ≤ #(Qnz ∪ Qz) := card_le_card hQsub
      _ ≤ #Qnz + #Qz := card_union_le _ _
      _ ≤ k ^ 3 + (2 * k + 1) ^ 2 := add_le_add hnz hQz_card
      _ ≤ 2 * (k + 1) ^ 3 := by nlinarith
      _ = 2 * #A ^ 3 := by rw [hk_add]
  · exact (mulEnergy_le_cube_of_zero_notMem h0).trans (Nat.le_mul_of_pos_left _ two_pos)

end MultiplicativeEnergyDiscrepancy

end Papers.arxiv_1602_02142
