module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tillay, "Spectra of Half-Infinite
   Quantum Graph Tubes", arXiv:1601.05029 (v1), https://arxiv.org/abs/1601.05029. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1601_05029.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1601_05029.DispersionMultiplicity
import Papers.arxiv_1601_05029.DispersionSystem
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Half-Infinite Quantum Graph Tube Cut Geometry and Scattering Matrix System

This module formalizes the oblique cut geometry, staircase boundary node count, self-adjoint
unitary boundary conditions, auxiliary sine modes, and linear scattering matrix system for
half-infinite quantum graph tubes in Jeremy Tillay's *Spectra of Half-Infinite Quantum Graph
Tubes* (`arXiv:1601.05029v1`), under standard Lean axioms.

## Main declarations

* `coprime_segment_avoids_lattice`, `staircaseCol`, `card_staircase_corners`, `inHalfTube`,
  `staircaseCutEdges`, `card_staircaseCutEdges`: cut segment lattice avoidance and the `α + β`
  boundary cut edge count along the staircase.
* `unitaryBoundaryCond`, `exists_unitaryBoundaryCond_iff`, `unitaryBoundaryCond_symm_inner`,
  `not_literal_unitary_norm_iff`, `unitaryBoundaryCond_nonvacuity`: self-adjoint unitary boundary
  conditions, non-vacuity witness, and disproof of the unprimed norm condition typo.
* `auxModePair`, `auxModePair_zero`, `auxModePair_flux_zero`, `auxModePair_eigenfunction`,
  `auxBoundaryVal`, `auxBoundaryDeriv`: auxiliary standing-wave sine modes on corner cut stubs.
* `halfTubeBoundaryMatrix`, `literalHalfTubeBoundaryMatrix`, `halfTubeSourceVec`,
  `unitaryBoundaryCond_iff_halfTubeBoundarySystem`, `not_literal_halfTubeBoundarySystem`,
  `halfTubeBoundarySystem_existsUnique_of_det_ne_zero`, `halfTubeBoundarySystem_homogeneous_iff`,
  `halfTubeScattering_nonvacuity`: half-tube scattering system, disproof of the unprimed
  auxiliary block typo, unique solvability, trapped-mode characterization, and concrete witnesses.
* `ncard_dispCond1_le_of_lt`, `dispCond1_inv_iff`: global mode bound `≤ δ * (2 * β)` and mode
  inversion symmetry `(z₁, z₂) ↔ (z₁⁻¹, z₂⁻¹)`.
-/

public section

namespace Papers.arxiv_1601_05029

open scoped Matrix

section CutGeometry

/-- For coprime positive integers `α, β`, the open segment from `(0, 0)` to `(α, β)` contains no
integer lattice point. -/
theorem coprime_segment_avoids_lattice {α β : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ ∃ m n : ℤ, t * (α : ℝ) = (m : ℝ) ∧ t * (β : ℝ) = (n : ℝ) := by
  rintro ⟨m, n, hm, hn⟩
  have hm_posR : (0 : ℝ) < m := hm ▸ mul_pos ht0 (Nat.cast_pos.mpr hα)
  have hm_ltR : (m : ℝ) < α := by
    rw [← hm]; exact (mul_lt_iff_lt_one_left (Nat.cast_pos.mpr hα)).mpr ht1
  have hn_posR : (0 : ℝ) < n := hn ▸ mul_pos ht0 (Nat.cast_pos.mpr hβ)
  have hm_pos : 0 < m := by exact_mod_cast hm_posR
  have hm_lt : m < α := by exact_mod_cast hm_ltR
  have hn_pos : 0 < n := by exact_mod_cast hn_posR
  have hcrossR : (m : ℝ) * (β : ℝ) = (n : ℝ) * (α : ℝ) := by
    rw [← hm, ← hn]; ring
  have hcrossZ : m * (β : ℤ) = n * (α : ℤ) := by exact_mod_cast hcrossR
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
  have hn_nat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
  have hcrossN : m.toNat * β = n.toNat * α := by
    have h : ((m.toNat * β : ℕ) : ℤ) = ((n.toNat * α : ℕ) : ℤ) := by
      push_cast; rw [hm_nat, hn_nat]; exact hcrossZ
    exact_mod_cast h
  have hdvd : α ∣ m.toNat * β := ⟨n.toNat, by rw [hcrossN, mul_comm]⟩
  have hdvd_m : α ∣ m.toNat := hcop.dvd_of_dvd_mul_right hdvd
  have hm_nat_pos : 0 < m.toNat := by omega
  have hle : α ≤ m.toNat := Nat.le_of_dvd hm_nat_pos hdvd_m
  omega

/-- Ceiling column index `⌈α * n / β⌉ = (α * n + β - 1) / β` of the `n`-th staircase vertex along
the cut of slope `β / α`. -/
def staircaseCol (α β n : ℕ) : ℕ :=
  (α * n + β - 1) / β

/-- Unapplied definitional equation for `staircaseCol`. -/
theorem staircaseCol_def :
    staircaseCol = fun α β n : ℕ ↦ (α * n + β - 1) / β := by
  rfl

/-- Applied definitional equation for `staircaseCol`. -/
@[simp]
theorem staircaseCol_apply (α β n : ℕ) :
    staircaseCol α β n = (α * n + β - 1) / β := by
  rfl

/-- At row `0`, the staircase column index is `0`. -/
theorem staircaseCol_zero (α β : ℕ) : staircaseCol α β 0 = 0 := by
  rw [staircaseCol_apply, mul_zero, zero_add]
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · simp
  · exact Nat.div_eq_of_lt (Nat.sub_lt hβ zero_lt_one)

/-- After one full vertical period `β`, the staircase column advances by `α`. -/
theorem staircaseCol_self {α β : ℕ} (hβ : 0 < β) : staircaseCol α β β = α := by
  rw [staircaseCol_apply]
  have hnum : α * β + β - 1 = (β - 1) + β * α := by
    rw [mul_comm α β]
    omega
  rw [hnum, Nat.add_mul_div_left _ _ hβ, Nat.div_eq_of_lt (Nat.sub_lt hβ zero_lt_one), zero_add]

/-- Consecutive staircase columns are nondecreasing and increase by at most `1` when `0 < α ≤ β`. -/
theorem staircaseCol_succ_sub_le {α β : ℕ} (hα : 0 < α) (hαβ : α ≤ β) (n : ℕ) :
    staircaseCol α β n ≤ staircaseCol α β (n + 1) ∧
      staircaseCol α β (n + 1) - staircaseCol α β n ≤ 1 := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hle1 : α * n + β - 1 ≤ α * (n + 1) + β - 1 := by
    have : α * n ≤ α * (n + 1) := Nat.mul_le_mul_left α (Nat.le_succ n)
    omega
  have hle2 : α * (n + 1) + β - 1 ≤ (α * n + β - 1) + β := by
    have : α * (n + 1) = α * n + α := Nat.mul_succ α n
    omega
  have hmono : staircaseCol α β n ≤ staircaseCol α β (n + 1) := by
    simpa only [staircaseCol_apply] using Nat.div_le_div_right hle1
  have hstep : staircaseCol α β (n + 1) ≤ staircaseCol α β n + 1 := by
    calc
      staircaseCol α β (n + 1) = (α * (n + 1) + β - 1) / β := rfl
      _ ≤ ((α * n + β - 1) + β) / β := Nat.div_le_div_right hle2
      _ = staircaseCol α β n + 1 := by rw [staircaseCol_apply, Nat.add_div_right _ hβ]
  exact ⟨hmono, Nat.sub_le_iff_le_add'.mpr (by omega)⟩

private lemma sum_staircaseCol_diff_range {α β : ℕ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    ∑ n ∈ Finset.range k, (staircaseCol α β (n + 1) - staircaseCol α β n) =
      staircaseCol α β k := by
  induction k with
  | zero => exact (staircaseCol_zero α β).symm ▸ rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hmono := (staircaseCol_succ_sub_le hα hαβ k).1
    omega

/-- The sum of consecutive staircase column increments across one vertical period `β` equals `α`. -/
theorem sum_staircaseCol_diff {α β : ℕ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∑ n ∈ Finset.range β, (staircaseCol α β (n + 1) - staircaseCol α β n) = α := by
  rw [sum_staircaseCol_diff_range hα hαβ β, staircaseCol_self (hα.trans_le hαβ)]

/-- Exactly `α` of the `β` rows in one period are staircase corners where the column advances by
`1`. -/
theorem card_staircase_corners {α β : ℕ} (hα : 0 < α) (hαβ : α ≤ β) :
    ((Finset.range β).filter fun n ↦
      staircaseCol α β (n + 1) = staircaseCol α β n + 1).card = α := by
  rw [Finset.card_filter]
  have hterm :
      ∑ n ∈ Finset.range β,
        (if staircaseCol α β (n + 1) = staircaseCol α β n + 1 then 1 else 0) =
      ∑ n ∈ Finset.range β, (staircaseCol α β (n + 1) - staircaseCol α β n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    obtain ⟨hmono, hle⟩ := staircaseCol_succ_sub_le hα hαβ n
    split_ifs with h <;> omega
  rw [hterm, sum_staircaseCol_diff hα hαβ]

/-- Half-tube membership predicate `α * y ≤ β * x` for lattice vertices `v = (x, y) ∈ ℤ × ℤ`. -/
def inHalfTube (α β : ℕ) (v : ℤ × ℤ) : Prop :=
  (α : ℤ) * v.2 ≤ (β : ℤ) * v.1

/-- Unapplied definitional equation for `inHalfTube`. -/
theorem inHalfTube_def :
    inHalfTube = fun (α β : ℕ) (v : ℤ × ℤ) ↦ (α : ℤ) * v.2 ≤ (β : ℤ) * v.1 := by
  rfl

/-- Applied equivalence for `inHalfTube`. -/
@[simp]
theorem inHalfTube_iff (α β : ℕ) (v : ℤ × ℤ) :
    inHalfTube α β v ↔ (α : ℤ) * v.2 ≤ (β : ℤ) * v.1 := by
  exact Iff.rfl

private lemma ceil_div_le_iff {a β q : ℕ} (hβ : 0 < β) :
    (a + β - 1) / β ≤ q ↔ a ≤ β * q := by
  have hdm := Nat.div_add_mod (a + β - 1) β
  have hml := Nat.mod_lt (a + β - 1) hβ
  constructor
  · intro h
    have hmul : β * ((a + β - 1) / β) ≤ β * q := Nat.mul_le_mul_left β h
    omega
  · intro h
    have hlt : a + β - 1 < β * (q + 1) := by
      have : β * (q + 1) = β * q + β := Nat.mul_succ β q
      omega
    have hdiv : (a + β - 1) / β < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul hβ]
      linarith
    omega

/-- Every staircase vertex `(staircaseCol α β n, n)` lies in the half-tube, its left neighbor lies
strictly outside (giving `β` horizontal cut edges per period), and its upper neighbor lies strictly
outside if and only if `n` is a staircase corner (giving `α` vertical cut edges, hence `α + β`
boundary cut edges per period). -/
theorem staircase_boundary_cut_edges {α β : ℕ} (hα : 0 < α) (hαβ : α ≤ β) (n : ℕ) :
    let v : ℤ × ℤ := ((staircaseCol α β n : ℤ), (n : ℤ))
    inHalfTube α β v ∧
      ¬ inHalfTube α β (v.1 - 1, v.2) ∧
      (¬ inHalfTube α β (v.1, v.2 + 1) ↔
        staircaseCol α β (n + 1) = staircaseCol α β n + 1) := by
  have hβ : 0 < β := hα.trans_le hαβ
  dsimp only
  simp only [inHalfTube_iff]
  have hdm := Nat.div_add_mod (α * n + β - 1) β
  have hml := Nat.mod_lt (α * n + β - 1) hβ
  have h1N : α * n ≤ β * staircaseCol α β n := by
    rw [staircaseCol_apply]; omega
  have h2N : β * staircaseCol α β n ≤ α * n + β - 1 := by
    rw [staircaseCol_apply]; omega
  refine ⟨by exact_mod_cast h1N, ?_, ?_⟩
  · push Not
    have hltZ : (β : ℤ) * (staircaseCol α β n : ℤ) - (β : ℤ) < (α : ℤ) * (n : ℤ) := by
      have h2Z : (β : ℤ) * (staircaseCol α β n : ℤ) ≤ (α : ℤ) * (n : ℤ) + (β : ℤ) - 1 := by
        omega
      linarith
    linarith
  · have hiff : (α : ℤ) * ((n : ℤ) + 1) ≤ (β : ℤ) * (staircaseCol α β n : ℤ) ↔
        staircaseCol α β (n + 1) ≤ staircaseCol α β n := by
      have hnat : (α : ℤ) * ((n : ℤ) + 1) ≤ (β : ℤ) * (staircaseCol α β n : ℤ) ↔
          α * (n + 1) ≤ β * staircaseCol α β n := by
        exact_mod_cast Iff.rfl
      rw [hnat, ← ceil_div_le_iff hβ]
      simp only [staircaseCol_apply]
    rw [hiff]
    obtain ⟨hmono, hle⟩ := staircaseCol_succ_sub_le hα hαβ n
    omega

/-- Period-`β` staircase boundary cut edges `((m, k), dir)` leaving `inHalfTube α β`: the `β`
horizontal edges entering `(staircaseCol α β n, n)` from the left (`dir = false`) together with the
`α` vertical edges entering from above (`dir = true`) at staircase corners. -/
def staircaseCutEdges (α β : ℕ) : Finset ((ℤ × ℤ) × Bool) :=
  ((Finset.range β).image fun n ↦ (((staircaseCol α β n : ℤ) - 1, (n : ℤ)), false)) ∪
    (((Finset.range β).filter fun n ↦
      (β : ℤ) * (staircaseCol α β n : ℤ) < (α : ℤ) * ((n : ℤ) + 1)).image
      fun n ↦ (((staircaseCol α β n : ℤ), (n : ℤ) + 1), true))

/-- When `0 < α ≤ β`, the period-`β` staircase boundary has exactly `α + β` cut edges, each
connecting an exterior source vertex (`¬ inHalfTube`) to a staircase target (`inHalfTube`). -/
theorem card_staircaseCutEdges {α β : ℕ} (hα : 0 < α) (hαβ : α ≤ β) :
    (staircaseCutEdges α β).card = α + β ∧
      ∀ e ∈ staircaseCutEdges α β,
        ¬ inHalfTube α β e.1 ∧
          inHalfTube α β (if e.2 then (e.1.1, e.1.2 - 1) else (e.1.1 + 1, e.1.2)) := by
  let H := (Finset.range β).image fun n ↦ (((staircaseCol α β n : ℤ) - 1, (n : ℤ)), false)
  let V := ((Finset.range β).filter fun n ↦
      (β : ℤ) * (staircaseCol α β n : ℤ) < (α : ℤ) * ((n : ℤ) + 1)).image
      fun n ↦ (((staircaseCol α β n : ℤ), (n : ℤ) + 1), true)
  have hdisj : Disjoint H V := by
    rw [Finset.disjoint_left]
    intro e heH heV
    rcases Finset.mem_image.mp heH with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp heV with ⟨_, _, h⟩
    have hb := congrArg Prod.snd h
    simp at hb
  have hH_card : H.card = β := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congrArg (fun x : (ℤ × ℤ) × Bool ↦ x.1.2) h
      exact Int.ofNat.inj this), Finset.card_range]
  have hV_filter : ((Finset.range β).filter fun n ↦
      (β : ℤ) * (staircaseCol α β n : ℤ) < (α : ℤ) * ((n : ℤ) + 1)) =
      (Finset.range β).filter fun n ↦ staircaseCol α β (n + 1) = staircaseCol α β n + 1 := by
    ext n
    simp only [Finset.mem_filter, ← not_le]
    exact and_congr_right fun _ ↦ (staircase_boundary_cut_edges hα hαβ n).2.2
  have hV_card : V.card = α := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congrArg (fun x : (ℤ × ℤ) × Bool ↦ x.1.2) h
      dsimp only at this
      omega), hV_filter, card_staircase_corners hα hαβ]
  refine ⟨?_, ?_⟩
  · change (H ∪ V).card = α + β
    rw [Finset.card_union_of_disjoint hdisj, hH_card, hV_card, add_comm]
  · intro e he
    rcases Finset.mem_union.mp he with heH | heV
    · rcases Finset.mem_image.mp heH with ⟨n, _, rfl⟩
      obtain ⟨h_in, h_out, _⟩ := staircase_boundary_cut_edges hα hαβ n
      simpa only [Bool.false_eq_true, ↓reduceIte, sub_add_cancel] using And.intro h_out h_in
    · rcases Finset.mem_image.mp heV with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter] at hn
      obtain ⟨h_in, _, _⟩ := staircase_boundary_cut_edges hα hαβ n
      refine ⟨by simpa [inHalfTube_iff] using not_le.mpr hn.2, ?_⟩
      simpa only [↓reduceIte, add_sub_cancel_right] using h_in

end CutGeometry

section UnitaryBoundaryConditions

open scoped ComplexInnerProductSpace InnerProductSpace

/-- Self-adjoint unitary boundary condition `U (F + i F') = F - i F'` at `N` cut boundary nodes. -/
def unitaryBoundaryCond {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (F F' : Fin N → ℂ) : Prop :=
  (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ (F + Complex.I • F') = F - Complex.I • F'

/-- Unapplied definitional equation for `unitaryBoundaryCond`. -/
theorem unitaryBoundaryCond_def {N : ℕ} :
    unitaryBoundaryCond (N := N) =
      fun (U : Matrix.unitaryGroup (Fin N) ℂ) (F F' : Fin N → ℂ) ↦
        (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ (F + Complex.I • F') = F - Complex.I • F' := by
  rfl

/-- Applied equivalence for `unitaryBoundaryCond`. -/
@[simp]
theorem unitaryBoundaryCond_iff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (F F' : Fin N → ℂ) :
    unitaryBoundaryCond U F F' ↔
      (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ (F + Complex.I • F') = F - Complex.I • F' := by
  exact Iff.rfl

/-- A pair `(F, F')` satisfies the unitary boundary condition for some unitary matrix `U` if and
only if `‖F + i F'‖₂ = ‖F - i F'‖₂`. -/
theorem exists_unitaryBoundaryCond_iff {N : ℕ} (F F' : Fin N → ℂ) :
    (∃ U : Matrix.unitaryGroup (Fin N) ℂ, unitaryBoundaryCond U F F') ↔
      ‖WithLp.toLp 2 (F + Complex.I • F')‖ = ‖WithLp.toLp 2 (F - Complex.I • F')‖ := by
  set u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (F + Complex.I • F')
  set v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (F - Complex.I • F')
  have hcond : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
      unitaryBoundaryCond U F F' ↔ Matrix.UnitaryGroup.toLinearIsometryEquiv U u = v := by
    intro U
    rw [unitaryBoundaryCond_iff, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact ⟨fun h ↦ by simp [u, v, h], fun h ↦ by simpa [u, v] using congrArg WithLp.ofLp h⟩
  constructor
  · rintro ⟨U, hU⟩
    rw [← (hcond U).mp hU, LinearIsometryEquiv.norm_map]
  · intro hnorm
    by_cases hu : u = 0
    · have hv : v = 0 := norm_eq_zero.mp (by rw [← hnorm, hu, norm_zero])
      refine ⟨1, (hcond 1).mpr ?_⟩
      rw [hu, hv, map_zero]
    · set r : ℝ := ‖u‖
      have hr : 0 < r := norm_pos_iff.mpr hu
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hu_sphere : ((r : ℂ)⁻¹ • u) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
      have hv_sphere : ((r : ℂ)⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr.le, ← hnorm, inv_mul_cancel₀ hr.ne']
      let u₁ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := ⟨(r : ℂ)⁻¹ • u, hu_sphere⟩
      let v₁ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := ⟨(r : ℂ)⁻¹ • v, hv_sphere⟩
      obtain ⟨e, he⟩ := MulAction.exists_smul_eq (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin N)) u₁ v₁
      have he_val : e ((r : ℂ)⁻¹ • u) = (r : ℂ)⁻¹ • v := by
        have h := congrArg Subtype.val he
        simpa only [u₁, v₁, LinearIsometryEquiv.coe_smul_unitSphere] using h
      have he_uv : e u = v := by
        rw [map_smul] at he_val
        have h := congrArg ((r : ℂ) • ·) he_val
        simpa only [smul_smul, mul_inv_cancel₀ hrC, one_smul] using h
      obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective
        (ι := Fin N) (𝕜 := ℂ) e
      exact ⟨U, (hcond U).mpr (by rw [hU, he_uv])⟩

/-- Boundary Green-symmetry identity: any two pairs satisfying the same unitary boundary condition
satisfy `⟪F₁', F₂⟫₂ = ⟪F₁, F₂'⟫₂`. -/
theorem unitaryBoundaryCond_symm_inner {N : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {F₁ F₁' F₂ F₂' : Fin N → ℂ}
    (h₁ : unitaryBoundaryCond U F₁ F₁') (h₂ : unitaryBoundaryCond U F₂ F₂') :
    ⟪WithLp.toLp 2 F₁', WithLp.toLp 2 F₂⟫_ℂ = ⟪WithLp.toLp 2 F₁, WithLp.toLp 2 F₂'⟫_ℂ := by
  let f₁ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 F₁
  let f₁' : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 F₁'
  let f₂ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 F₂
  let f₂' : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 F₂'
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have he₁ : e (f₁ + Complex.I • f₁') = f₁ - Complex.I • f₁' := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact congrArg (WithLp.toLp 2) h₁
  have he₂ : e (f₂ + Complex.I • f₂') = f₂ - Complex.I • f₂' := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact congrArg (WithLp.toLp 2) h₂
  have hinner : ⟪f₁ - Complex.I • f₁', f₂ - Complex.I • f₂'⟫_ℂ =
      ⟪f₁ + Complex.I • f₁', f₂ + Complex.I • f₂'⟫_ℂ := by
    rw [← he₁, ← he₂, e.inner_map_map]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_I] at hinner
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2I
  linear_combination hinner

/-- Counterexample and disproof of the unprimed norm condition typo `‖F + i F‖ = ‖F - i F‖`:
at `N = 1`, `F = ![1]`, `F' = ![i]`, the unprimed norms are equal while no unitary matrix satisfies
the boundary condition. -/
theorem not_literal_unitary_norm_iff :
    ¬ (∀ (N : ℕ) (F F' : Fin N → ℂ),
      (∃ U : Matrix.unitaryGroup (Fin N) ℂ, unitaryBoundaryCond U F F') ↔
        ‖WithLp.toLp 2 (F + Complex.I • F)‖ = ‖WithLp.toLp 2 (F - Complex.I • F)‖) := by
  intro h
  let F : Fin 1 → ℂ := ![1]
  let F' : Fin 1 → ℂ := ![Complex.I]
  have hlit : ‖WithLp.toLp 2 (F + Complex.I • F)‖ = ‖WithLp.toLp 2 (F - Complex.I • F)‖ := by
    have h1 : WithLp.toLp 2 (F + Complex.I • F) = (1 + Complex.I) • WithLp.toLp 2 F := by
      ext i; fin_cases i; simp [F]
    have h2 : WithLp.toLp 2 (F - Complex.I • F) = (1 - Complex.I) • WithLp.toLp 2 F := by
      ext i; fin_cases i; simp [F]
    rw [h1, h2, norm_smul, norm_smul]
    have hnormI : ‖(1 + Complex.I : ℂ)‖ = ‖(1 - Complex.I : ℂ)‖ := by
      rw [← Complex.norm_conj]
      congr 1
      simp only [map_add, map_one, Complex.conj_I]
      ring
    rw [hnormI]
  have hex : ∃ U : Matrix.unitaryGroup (Fin 1) ℂ, unitaryBoundaryCond U F F' :=
    (h 1 F F').mpr hlit
  have htrue := (exists_unitaryBoundaryCond_iff F F').mp hex
  have hzero : WithLp.toLp 2 (F + Complex.I • F') = 0 := by
    ext i; fin_cases i; simp [F, F']
  have hnz : WithLp.toLp 2 (F - Complex.I • F') ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F, F',
      Matrix.cons_val_zero, Complex.I_mul_I, sub_neg_eq_add, PiLp.zero_apply] at h0'
    norm_num at h0'
  rw [hzero, norm_zero] at htrue
  exact hnz (norm_eq_zero.mp htrue.symm)

/-- Unconditional non-degenerate witness for `unitaryBoundaryCond` with `N = 1`, `U ≠ 1`,
`F ≠ 0`, and `F' ≠ 0`. -/
theorem unitaryBoundaryCond_nonvacuity :
    ∃ (U : Matrix.unitaryGroup (Fin 1) ℂ) (F F' : Fin 1 → ℂ),
      (U : Matrix (Fin 1) (Fin 1) ℂ) ≠ 1 ∧ F ≠ 0 ∧ F' ≠ 0 ∧ unitaryBoundaryCond U F F' := by
  let Umat : Matrix (Fin 1) (Fin 1) ℂ := !![-Complex.I]
  have hUmem : Umat ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Umat, Matrix.mul_apply, Complex.conj_I]
  refine ⟨⟨Umat, hUmem⟩, ![1], ![1], ?_, ?_, ?_, ?_⟩
  · intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Umat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.one_apply_eq] at h00
    exact absurd (congrArg Complex.im h00) (by norm_num)
  · intro h0
    simpa using congrFun h0 0
  · intro h0
    simpa using congrFun h0 0
  · rw [unitaryBoundaryCond_iff]
    ext i
    fin_cases i
    simp [Umat, Matrix.mulVec, dotProduct]
    linear_combination -Complex.I_sq

end UnitaryBoundaryConditions

section AuxiliarySineModes

/-- Pair of auxiliary standing-wave sine modes `(c sin(k x), -c sin(k x))` supported on the
horizontal and vertical cut stubs meeting at an interior corner vertex. -/
noncomputable def auxModePair (c k : ℂ) (x : ℝ) : ℂ × ℂ :=
  (c * Complex.sin (k * x), -c * Complex.sin (k * x))

/-- Unapplied definitional equation for `auxModePair`. -/
theorem auxModePair_def :
    auxModePair = fun (c k : ℂ) (x : ℝ) ↦ (c * Complex.sin (k * x), -c * Complex.sin (k * x)) := by
  rfl

/-- Applied definitional equation for `auxModePair`. -/
@[simp]
theorem auxModePair_apply (c k : ℂ) (x : ℝ) :
    auxModePair c k x = (c * Complex.sin (k * x), -c * Complex.sin (k * x)) := by
  rfl

/-- Continuity at the interior corner vertex `x = 0`: both auxiliary mode branches vanish. -/
theorem auxModePair_zero (c k : ℂ) : auxModePair c k 0 = (0, 0) := by
  simp [auxModePair_apply]

private lemma deriv_mul_sin (a k : ℂ) :
    deriv (fun x : ℝ ↦ a * Complex.sin (k * (x : ℂ))) =
      fun x : ℝ ↦ a * k * Complex.cos (k * (x : ℂ)) := by
  ext x
  have h2 := ((Complex.hasDerivAt_sin (k * (x : ℂ))).comp (x : ℂ)
    (by simpa using (hasDerivAt_id (x : ℂ)).const_mul k)).const_mul a
  simpa [Function.comp_apply, mul_comm, mul_assoc] using h2.comp_ofReal.deriv

private lemma deriv_mul_cos (a k : ℂ) :
    deriv (fun x : ℝ ↦ a * Complex.cos (k * (x : ℂ))) =
      fun x : ℝ ↦ -(a * k * Complex.sin (k * (x : ℂ))) := by
  ext x
  have h2 := ((Complex.hasDerivAt_cos (k * (x : ℂ))).comp (x : ℂ)
    (by simpa using (hasDerivAt_id (x : ℂ)).const_mul k)).const_mul a
  simpa [Function.comp_apply, mul_comm, mul_assoc, neg_mul, mul_neg] using h2.comp_ofReal.deriv

/-- Kirchhoff zero-flux condition at the interior corner vertex `x = 0`: the outgoing derivatives
are `c * k` and `-c * k`, summing to `0`. -/
theorem auxModePair_flux_zero (c k : ℂ) :
    deriv (fun x : ℝ ↦ (auxModePair c k x).1) 0 = c * k ∧
      deriv (fun x : ℝ ↦ (auxModePair c k x).2) 0 = -(c * k) ∧
      deriv (fun x : ℝ ↦ (auxModePair c k x).1) 0 +
        deriv (fun x : ℝ ↦ (auxModePair c k x).2) 0 = 0 := by
  have h1 : deriv (fun x : ℝ ↦ (auxModePair c k x).1) 0 = c * k := by
    simp only [auxModePair_apply, deriv_mul_sin, Complex.ofReal_zero, mul_zero, Complex.cos_zero,
      mul_one]
  have h2 : deriv (fun x : ℝ ↦ (auxModePair c k x).2) 0 = -(c * k) := by
    rw [show (fun x : ℝ ↦ (auxModePair c k x).2) = fun x : ℝ ↦ (-c) * Complex.sin (k * (x : ℂ))
      from rfl, deriv_mul_sin]
    simp
  exact ⟨h1, h2, by rw [h1, h2, add_neg_cancel]⟩

/-- Both branches of `auxModePair c k` solve the 1D Schrödinger eigenvalue equation
`-d²u/dx² = k² u`. -/
theorem auxModePair_eigenfunction (c k : ℂ) (x : ℝ) :
    -(deriv (deriv (fun t : ℝ ↦ (auxModePair c k t).1)) x) = k ^ 2 * (auxModePair c k x).1 ∧
      -(deriv (deriv (fun t : ℝ ↦ (auxModePair c k t).2)) x) = k ^ 2 * (auxModePair c k x).2 := by
  simp only [auxModePair_apply, deriv_mul_sin, deriv_mul_cos, neg_neg]
  constructor <;> ring

/-- Boundary value vector `X` of an auxiliary sine mode supported on two cut nodes `p, q`. -/
noncomputable def auxBoundaryVal {N : ℕ} (p q : Fin N) (k : ℂ) (x₁ x₂ : ℝ) : Fin N → ℂ :=
  Pi.single p (Complex.sin (k * x₁)) + Pi.single q (-Complex.sin (k * x₂))

/-- Unapplied definitional equation for `auxBoundaryVal`. -/
theorem auxBoundaryVal_def {N : ℕ} :
    auxBoundaryVal (N := N) = fun (p q : Fin N) (k : ℂ) (x₁ x₂ : ℝ) ↦
      (Pi.single p (Complex.sin (k * x₁)) : Fin N → ℂ) +
        (Pi.single q (-Complex.sin (k * x₂)) : Fin N → ℂ) := by
  rfl

/-- Applied definitional equation for `auxBoundaryVal`. -/
@[simp]
theorem auxBoundaryVal_apply {N : ℕ} (p q : Fin N) (k : ℂ) (x₁ x₂ : ℝ) (r : Fin N) :
    auxBoundaryVal p q k x₁ x₂ r =
      (Pi.single p (Complex.sin (k * x₁)) : Fin N → ℂ) r +
        (Pi.single q (-Complex.sin (k * x₂)) : Fin N → ℂ) r := by
  rfl

/-- Boundary derivative vector `X'` of an auxiliary sine mode supported on two cut nodes `p, q`. -/
noncomputable def auxBoundaryDeriv {N : ℕ} (p q : Fin N) (k : ℂ) (x₁ x₂ : ℝ) : Fin N → ℂ :=
  Pi.single p (k * Complex.cos (k * x₁)) + Pi.single q (-k * Complex.cos (k * x₂))

/-- Unapplied definitional equation for `auxBoundaryDeriv`. -/
theorem auxBoundaryDeriv_def {N : ℕ} :
    auxBoundaryDeriv (N := N) = fun (p q : Fin N) (k : ℂ) (x₁ x₂ : ℝ) ↦
      (Pi.single p (k * Complex.cos (k * x₁)) : Fin N → ℂ) +
        (Pi.single q (-k * Complex.cos (k * x₂)) : Fin N → ℂ) := by
  rfl

/-- Applied definitional equation for `auxBoundaryDeriv`. -/
@[simp]
theorem auxBoundaryDeriv_apply {N : ℕ} (p q : Fin N) (k : ℂ) (x₁ x₂ : ℝ) (r : Fin N) :
    auxBoundaryDeriv p q k x₁ x₂ r =
      (Pi.single p (k * Complex.cos (k * x₁)) : Fin N → ℂ) r +
        (Pi.single q (-k * Complex.cos (k * x₂)) : Fin N → ℂ) r := by
  rfl

/-- Entry values of `auxBoundaryVal` and `auxBoundaryDeriv` for distinct cut indices `p ≠ q`. -/
theorem auxBoundary_entries_of_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (k : ℂ) (x₁ x₂ : ℝ) :
    auxBoundaryVal p q k x₁ x₂ p = Complex.sin (k * x₁) ∧
      auxBoundaryVal p q k x₁ x₂ q = -Complex.sin (k * x₂) ∧
      (∀ r : Fin N, r ≠ p → r ≠ q → auxBoundaryVal p q k x₁ x₂ r = 0) ∧
      auxBoundaryDeriv p q k x₁ x₂ p = k * Complex.cos (k * x₁) ∧
      auxBoundaryDeriv p q k x₁ x₂ q = -k * Complex.cos (k * x₂) ∧
      (∀ r : Fin N, r ≠ p → r ≠ q → auxBoundaryDeriv p q k x₁ x₂ r = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [auxBoundaryVal_apply, Pi.single_eq_of_ne hpq]
  · simp [auxBoundaryVal_apply, Pi.single_eq_of_ne hpq.symm]
  · intro r hrp hrq
    simp [auxBoundaryVal_apply, Pi.single_eq_of_ne hrp, Pi.single_eq_of_ne hrq]
  · simp [auxBoundaryDeriv_apply, Pi.single_eq_of_ne hpq]
  · simp [auxBoundaryDeriv_apply, Pi.single_eq_of_ne hpq.symm]
  · intro r hrp hrq
    simp [auxBoundaryDeriv_apply, Pi.single_eq_of_ne hrp, Pi.single_eq_of_ne hrq]

end AuxiliarySineModes

section ScatteringSystem

/-- The `(β + α) × (β + α)` half-tube boundary scattering matrix
`(U - I) [F_1, ..., F_β, X_1, ..., X_α] + i (U + I) [F_1', ..., F_β', X_1', ..., X_α']`. -/
def halfTubeBoundaryMatrix {α β : ℕ} (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp : Fin β → Fin (β + α) → ℂ) (X X' : Fin α → Fin (β + α) → ℂ) :
    Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ :=
  ((U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) - 1) *
      Matrix.of (fun r j ↦ Sum.elim F_resp X j r) +
    Complex.I • (((U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) + 1) *
      Matrix.of (fun r j ↦ Sum.elim F'_resp X' j r))

/-- Unapplied definitional equation for `halfTubeBoundaryMatrix`. -/
theorem halfTubeBoundaryMatrix_def {α β : ℕ} :
    halfTubeBoundaryMatrix (α := α) (β := β) =
      fun (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
        (F_resp F'_resp : Fin β → Fin (β + α) → ℂ) (X X' : Fin α → Fin (β + α) → ℂ) ↦
        ((U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) - 1) *
            (Matrix.of (fun r j ↦ Sum.elim F_resp X j r) :
              Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ) +
          Complex.I • (((U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) + 1) *
            (Matrix.of (fun r j ↦ Sum.elim F'_resp X' j r) :
              Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ)) := by
  rfl

/-- Entry formula for `halfTubeBoundaryMatrix`. -/
@[simp]
theorem halfTubeBoundaryMatrix_apply {α β : ℕ} (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp : Fin β → Fin (β + α) → ℂ) (X X' : Fin α → Fin (β + α) → ℂ)
    (r : Fin (β + α)) (j : Fin β ⊕ Fin α) :
    halfTubeBoundaryMatrix U F_resp F'_resp X X' r j =
      ((((U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) - 1) *
          Matrix.of (fun r j ↦ Sum.elim F_resp X j r) :
            Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ) r j) +
        Complex.I * (((((U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) + 1) *
          Matrix.of (fun r j ↦ Sum.elim F'_resp X' j r) :
            Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ) r j)) := by
  rfl

/-- The literal unprimed-auxiliary matrix from the source formula, placing `X` instead of `X'` in
the `i (U + I)` derivative block. -/
def literalHalfTubeBoundaryMatrix {α β : ℕ} (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp : Fin β → Fin (β + α) → ℂ) (X : Fin α → Fin (β + α) → ℂ) :
    Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ :=
  halfTubeBoundaryMatrix U F_resp F'_resp X X

/-- Unapplied definitional equation for `literalHalfTubeBoundaryMatrix`. -/
theorem literalHalfTubeBoundaryMatrix_def {α β : ℕ} :
    literalHalfTubeBoundaryMatrix (α := α) (β := β) =
      fun (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
        (F_resp F'_resp : Fin β → Fin (β + α) → ℂ) (X : Fin α → Fin (β + α) → ℂ) ↦
        halfTubeBoundaryMatrix U F_resp F'_resp X X := by
  rfl

/-- Applied definitional equation for `literalHalfTubeBoundaryMatrix`. -/
@[simp]
theorem literalHalfTubeBoundaryMatrix_apply {α β : ℕ} (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp : Fin β → Fin (β + α) → ℂ) (X : Fin α → Fin (β + α) → ℂ) :
    literalHalfTubeBoundaryMatrix U F_resp F'_resp X =
      halfTubeBoundaryMatrix U F_resp F'_resp X X := by
  rfl

/-- Right-hand side source vector
`∑ n, J n • ((-U + I) F_src n + i (-U - I) F'_src n)` of the half-tube scattering system. -/
def halfTubeSourceVec {α β : ℕ} (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_src F'_src : Fin β → Fin (β + α) → ℂ) (J : Fin β → ℂ) : Fin (β + α) → ℂ :=
  ∑ n : Fin β, J n •
    (((-(U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) + 1) *ᵥ F_src n) +
      Complex.I • ((-(U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) - 1) *ᵥ F'_src n))

/-- Unapplied definitional equation for `halfTubeSourceVec`. -/
theorem halfTubeSourceVec_def {α β : ℕ} :
    halfTubeSourceVec (α := α) (β := β) =
      fun (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
        (F_src F'_src : Fin β → Fin (β + α) → ℂ) (J : Fin β → ℂ) ↦
        ∑ n : Fin β, J n •
          (((-(U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) + 1) *ᵥ F_src n) +
            Complex.I • ((-(U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) - 1) *ᵥ F'_src n)) := by
  rfl

/-- Applied definitional equation for `halfTubeSourceVec`. -/
@[simp]
theorem halfTubeSourceVec_apply {α β : ℕ} (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_src F'_src : Fin β → Fin (β + α) → ℂ) (J : Fin β → ℂ) :
    halfTubeSourceVec U F_src F'_src J =
      ∑ n : Fin β, J n •
        (((-(U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) + 1) *ᵥ F_src n) +
          Complex.I • ((-(U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ) - 1) *ᵥ F'_src n)) := by
  rfl

private lemma colMat_mulVec_sum_elim {α β : ℕ} (A : Fin β → Fin (β + α) → ℂ)
    (B : Fin α → Fin (β + α) → ℂ) (R : Fin β → ℂ) (C : Fin α → ℂ) :
    Matrix.of (fun r j ↦ Sum.elim A B j r) *ᵥ Sum.elim R C =
      (∑ m : Fin β, R m • A m) + (∑ i : Fin α, C i • B i) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Equivalence between the self-adjoint unitary boundary condition on the superposed half-tube
wave function and the linear scattering matrix system. -/
theorem unitaryBoundaryCond_iff_halfTubeBoundarySystem {α β : ℕ}
    (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp F_src F'_src : Fin β → Fin (β + α) → ℂ)
    (X X' : Fin α → Fin (β + α) → ℂ) (R J : Fin β → ℂ) (C : Fin α → ℂ) :
    let F_tot := (∑ m : Fin β, R m • F_resp m) + (∑ i : Fin α, C i • X i) +
      (∑ n : Fin β, J n • F_src n)
    let F'_tot := (∑ m : Fin β, R m • F'_resp m) + (∑ i : Fin α, C i • X' i) +
      (∑ n : Fin β, J n • F'_src n)
    unitaryBoundaryCond U F_tot F'_tot ↔
      halfTubeBoundaryMatrix U F_resp F'_resp X X' *ᵥ Sum.elim R C =
        halfTubeSourceVec U F_src F'_src J := by
  dsimp only
  set Um : Matrix (Fin (β + α)) (Fin (β + α)) ℂ := (U : Matrix (Fin (β + α)) (Fin (β + α)) ℂ)
  set F_u : Fin (β + α) → ℂ := (∑ m : Fin β, R m • F_resp m) + (∑ i : Fin α, C i • X i)
  set F'_u : Fin (β + α) → ℂ := (∑ m : Fin β, R m • F'_resp m) + (∑ i : Fin α, C i • X' i)
  set F_s : Fin (β + α) → ℂ := ∑ n : Fin β, J n • F_src n
  set F'_s : Fin (β + α) → ℂ := ∑ n : Fin β, J n • F'_src n
  have hlhs : halfTubeBoundaryMatrix U F_resp F'_resp X X' *ᵥ Sum.elim R C =
      (Um - 1) *ᵥ F_u + Complex.I • ((Um + 1) *ᵥ F'_u) := by
    rw [halfTubeBoundaryMatrix_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      colMat_mulVec_sum_elim, Um, F_u, F'_u]
  have hrhs : halfTubeSourceVec U F_src F'_src J =
      -((Um - 1) *ᵥ F_s + Complex.I • ((Um + 1) *ᵥ F'_s)) := by
    rw [halfTubeSourceVec_apply]
    have hneg1 : (-Um + 1) = -(Um - 1) := by abel
    have hneg2 : (-Um - 1) = -(Um + 1) := by abel
    simp only [Um, hneg1, hneg2, Matrix.neg_mulVec, smul_neg, ← neg_add, smul_neg,
      Finset.sum_neg_distrib, smul_add, Finset.sum_add_distrib, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_sum, F_s, F'_s]
    simp only [smul_comm (J _) Complex.I, ← Finset.smul_sum]
  rw [unitaryBoundaryCond_iff, hlhs, hrhs]
  have hrearr :
      Um *ᵥ (F_u + F_s + Complex.I • (F'_u + F'_s)) = F_u + F_s - Complex.I • (F'_u + F'_s) ↔
        (Um - 1) *ᵥ F_u + Complex.I • ((Um + 1) *ᵥ F'_u) =
          -((Um - 1) *ᵥ F_s + Complex.I • ((Um + 1) *ᵥ F'_s)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, smul_add, neg_add]
    constructor
    · intro h
      ext r
      have hr := congrFun h r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hr
    · intro h
      ext r
      have hr := congrFun h r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hr
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hr
  exact hrearr

/-- Counterexample and disproof of the unprimed auxiliary block typo in the scattering system:
placing `X` instead of `X'` in the `i (U + I)` block breaks the equivalence with
`unitaryBoundaryCond`. -/
theorem not_literal_halfTubeBoundarySystem :
    ¬ (∀ (α β : ℕ) (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
      (F_resp F'_resp F_src F'_src : Fin β → Fin (β + α) → ℂ)
      (X X' : Fin α → Fin (β + α) → ℂ) (R J : Fin β → ℂ) (C : Fin α → ℂ),
      unitaryBoundaryCond U
          ((∑ m : Fin β, R m • F_resp m) + (∑ i : Fin α, C i • X i) +
            (∑ n : Fin β, J n • F_src n))
          ((∑ m : Fin β, R m • F'_resp m) + (∑ i : Fin α, C i • X' i) +
            (∑ n : Fin β, J n • F'_src n)) ↔
        literalHalfTubeBoundaryMatrix U F_resp F'_resp X *ᵥ Sum.elim R C =
          halfTubeSourceVec U F_src F'_src J) := by
  intro h
  let X : Fin 1 → Fin (1 + 1) → ℂ := ![auxBoundaryVal 0 1 1 0 0]
  let X' : Fin 1 → Fin (1 + 1) → ℂ := ![auxBoundaryDeriv 0 1 1 0 0]
  have hX0 : X 0 = 0 := by
    ext r; simp [X, auxBoundaryVal_apply]
  have hX'0 : X' 0 0 = 1 := by
    simp [X', auxBoundaryDeriv_apply]
  have heq := h 1 1 1 0 0 0 0 X X' 0 0 ![1]
  have hlit : literalHalfTubeBoundaryMatrix 1 (0 : Fin 1 → Fin (1 + 1) → ℂ) 0 X *ᵥ
      Sum.elim 0 ![1] = halfTubeSourceVec 1 0 0 0 := by
    rw [literalHalfTubeBoundaryMatrix_apply, halfTubeBoundaryMatrix_def, halfTubeSourceVec_apply]
    ext r
    simp only [Matrix.UnitaryGroup.one_val, sub_self, Matrix.zero_mul, zero_add,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, colMat_mulVec_sum_elim, Pi.zero_apply,
      Finset.sum_const_zero, Fin.sum_univ_one, Matrix.cons_val_zero, hX0,
      add_zero, Matrix.mulVec_zero, smul_zero]
  have hbc := heq.mpr hlit
  rw [unitaryBoundaryCond_iff] at hbc
  have hr := congrFun hbc 0
  simp only [Matrix.UnitaryGroup.one_val, Matrix.one_mulVec, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, hX0, zero_add,
    add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hX'0, mul_one,
    zero_sub] at hr
  have : (2 * Complex.I : ℂ) = 0 := by linear_combination hr
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero this

private lemma reindex_mulVec_comp {α β : ℕ} (A : Matrix (Fin (β + α)) (Fin β ⊕ Fin α) ℂ)
    (v : Fin β ⊕ Fin α → ℂ) :
    Matrix.reindex (Equiv.refl (Fin (β + α))) finSumFinEquiv A *ᵥ
        (v ∘ finSumFinEquiv.symm) = A *ᵥ v := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j ↦ by simp

/-- Unique solvability of the half-tube scattering system for any source vector `J` whenever the
reindexed square boundary matrix is nonsingular. -/
theorem halfTubeBoundarySystem_existsUnique_of_det_ne_zero {α β : ℕ}
    (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp F_src F'_src : Fin β → Fin (β + α) → ℂ)
    (X X' : Fin α → Fin (β + α) → ℂ)
    (hdet : (Matrix.reindex (Equiv.refl (Fin (β + α))) finSumFinEquiv
      (halfTubeBoundaryMatrix U F_resp F'_resp X X')).det ≠ 0) (J : Fin β → ℂ) :
    ∃! p : (Fin β → ℂ) × (Fin α → ℂ),
      halfTubeBoundaryMatrix U F_resp F'_resp X X' *ᵥ Sum.elim p.1 p.2 =
        halfTubeSourceVec U F_src F'_src J := by
  set A := halfTubeBoundaryMatrix U F_resp F'_resp X X'
  set M := Matrix.reindex (Equiv.refl (Fin (β + α))) finSumFinEquiv A
  set b := halfTubeSourceVec U F_src F'_src J
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let w : Fin (β + α) → ℂ := M⁻¹ *ᵥ b
  let R₀ : Fin β → ℂ := fun m ↦ w (finSumFinEquiv (Sum.inl m))
  let C₀ : Fin α → ℂ := fun i ↦ w (finSumFinEquiv (Sum.inr i))
  have hcomp : Sum.elim R₀ C₀ ∘ finSumFinEquiv.symm = w := by
    ext k
    rcases finSumFinEquiv.surjective k with ⟨m | i, rfl⟩ <;> simp [R₀, C₀]
  refine ⟨(R₀, C₀), ?_, ?_⟩
  · dsimp only
    rw [← reindex_mulVec_comp A (Sum.elim R₀ C₀), hcomp]
    dsimp only [w]
    rw [Matrix.mulVec_mulVec]
    change (M * M⁻¹) *ᵥ b = b
    rw [Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  · rintro ⟨R, C⟩ hRC
    have hM : M *ᵥ (Sum.elim R C ∘ finSumFinEquiv.symm) = b := by
      rw [reindex_mulVec_comp A (Sum.elim R C)]
      exact hRC
    have hw : Sum.elim R C ∘ finSumFinEquiv.symm = w := by
      calc
        Sum.elim R C ∘ finSumFinEquiv.symm = (M⁻¹ * M) *ᵥ (Sum.elim R C ∘ finSumFinEquiv.symm) :=
          by rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
        _ = M⁻¹ *ᵥ (M *ᵥ (Sum.elim R C ∘ finSumFinEquiv.symm)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = w := by rw [hM]
    ext m
    · simpa [R₀] using congrFun hw (finSumFinEquiv (Sum.inl m))
    · simpa [C₀] using congrFun hw (finSumFinEquiv (Sum.inr m))

/-- Homogeneous trapped-mode characterization: when all source amplitudes vanish (`J = 0`), a
nontrivial solution `(R, C) ≠ 0` exists if and only if `halfTubeBoundaryMatrix` has a nontrivial
kernel, which holds if and only if the reindexed square boundary matrix has determinant `0`. -/
theorem halfTubeBoundarySystem_homogeneous_iff {α β : ℕ}
    (U : Matrix.unitaryGroup (Fin (β + α)) ℂ)
    (F_resp F'_resp F_src F'_src : Fin β → Fin (β + α) → ℂ)
    (X X' : Fin α → Fin (β + α) → ℂ) :
    ((∃ p : (Fin β → ℂ) × (Fin α → ℂ), p ≠ 0 ∧
        halfTubeBoundaryMatrix U F_resp F'_resp X X' *ᵥ Sum.elim p.1 p.2 =
          halfTubeSourceVec U F_src F'_src 0) ↔
      (∃ v : Fin β ⊕ Fin α → ℂ, v ≠ 0 ∧
        v ∈ LinearMap.ker (halfTubeBoundaryMatrix U F_resp F'_resp X X').mulVecLin)) ∧
    ((∃ v : Fin β ⊕ Fin α → ℂ, v ≠ 0 ∧
        v ∈ LinearMap.ker (halfTubeBoundaryMatrix U F_resp F'_resp X X').mulVecLin) ↔
      (Matrix.reindex (Equiv.refl (Fin (β + α))) finSumFinEquiv
        (halfTubeBoundaryMatrix U F_resp F'_resp X X')).det = 0) := by
  set A := halfTubeBoundaryMatrix U F_resp F'_resp X X'
  set M := Matrix.reindex (Equiv.refl (Fin (β + α))) finSumFinEquiv A
  have hsrc0 : halfTubeSourceVec U F_src F'_src 0 = 0 := by
    simp [halfTubeSourceVec_apply]
  constructor
  · rw [hsrc0]
    constructor
    · rintro ⟨⟨R, C⟩, hp0, hmul⟩
      refine ⟨Sum.elim R C, ?_, hmul⟩
      intro h0
      apply hp0
      ext m
      · exact congrFun h0 (Sum.inl m)
      · exact congrFun h0 (Sum.inr m)
    · rintro ⟨v, hv0, hker⟩
      refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), ?_, ?_⟩
      · intro h0
        apply hv0
        ext j
        cases j with
        | inl m => exact congrFun (congrArg Prod.fst h0) m
        | inr i => exact congrFun (congrArg Prod.snd h0) i
      · have hsum : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
          ext j; cases j <;> rfl
        rw [hsum]
        exact hker
  · rw [← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨v, hv0, hker⟩
      refine ⟨v ∘ finSumFinEquiv.symm, ?_, ?_⟩
      · intro h0
        apply hv0
        ext j
        simpa using congrFun h0 (finSumFinEquiv j)
      · rw [reindex_mulVec_comp A v]
        exact hker
    · rintro ⟨w, hw0, hmul⟩
      refine ⟨w ∘ finSumFinEquiv, ?_, ?_⟩
      · intro h0
        apply hw0
        ext k
        simpa using congrFun h0 (finSumFinEquiv.symm k)
      · change A *ᵥ (w ∘ finSumFinEquiv) = 0
        rw [← reindex_mulVec_comp A (w ∘ finSumFinEquiv)]
        have hcomp : (w ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm = w := by
          ext k; simp
        rw [hcomp]
        exact hmul

/-- Concrete non-degenerate scattering and trapped-mode witnesses for the `(α, β) = (2, 3)` tube
with `U = 1`: at `k = π / 4` the scattering matrix is nonsingular and uniquely solvable for every
source `J`, whereas at `k = π / 2` a nonzero auxiliary standing wave yields a trapped mode with
`det = 0` and `J = 0`. -/
theorem halfTubeScattering_nonvacuity :
    let F_resp : Fin 3 → Fin (3 + 2) → ℂ := ![0, 0, 0]
    let F'_resp : Fin 3 → Fin (3 + 2) → ℂ := ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
    let X : Fin 2 → Fin (3 + 2) → ℂ :=
      ![auxBoundaryVal 0 3 (Real.pi / 4) 1 1, auxBoundaryVal 1 4 (Real.pi / 4) 1 1]
    let X' : Fin 2 → Fin (3 + 2) → ℂ :=
      ![auxBoundaryDeriv 0 3 (Real.pi / 4) 1 1, auxBoundaryDeriv 1 4 (Real.pi / 4) 1 1]
    let X_trap : Fin 2 → Fin (3 + 2) → ℂ :=
      ![auxBoundaryVal 0 3 (Real.pi / 2) 1 1, auxBoundaryVal 1 4 (Real.pi / 2) 1 1]
    let X'_trap : Fin 2 → Fin (3 + 2) → ℂ :=
      ![auxBoundaryDeriv 0 3 (Real.pi / 2) 1 1, auxBoundaryDeriv 1 4 (Real.pi / 2) 1 1]
    (Matrix.reindex (Equiv.refl (Fin (3 + 2))) finSumFinEquiv
      (halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
        F_resp F'_resp X X')).det ≠ 0 ∧
    (∀ (F_src F'_src : Fin 3 → Fin (3 + 2) → ℂ) (J : Fin 3 → ℂ),
      ∃! p : (Fin 3 → ℂ) × (Fin 2 → ℂ),
        halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
          F_resp F'_resp X X' *ᵥ Sum.elim p.1 p.2 =
          halfTubeSourceVec (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ) F_src F'_src J) ∧
    (Matrix.reindex (Equiv.refl (Fin (3 + 2))) finSumFinEquiv
      (halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
        F_resp F'_resp X_trap X'_trap)).det = 0 ∧
    (∃ p : (Fin 3 → ℂ) × (Fin 2 → ℂ), p ≠ 0 ∧
      halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
        F_resp F'_resp X_trap X'_trap *ᵥ Sum.elim p.1 p.2 =
        halfTubeSourceVec (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ) 0 0 0) := by
  dsimp only
  set F_resp : Fin 3 → Fin (3 + 2) → ℂ := ![0, 0, 0]
  set F'_resp : Fin 3 → Fin (3 + 2) → ℂ := ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
  set X : Fin 2 → Fin (3 + 2) → ℂ :=
    ![auxBoundaryVal 0 3 (Real.pi / 4) 1 1, auxBoundaryVal 1 4 (Real.pi / 4) 1 1]
  set X' : Fin 2 → Fin (3 + 2) → ℂ :=
    ![auxBoundaryDeriv 0 3 (Real.pi / 4) 1 1, auxBoundaryDeriv 1 4 (Real.pi / 4) 1 1]
  set X_trap : Fin 2 → Fin (3 + 2) → ℂ :=
    ![auxBoundaryVal 0 3 (Real.pi / 2) 1 1, auxBoundaryVal 1 4 (Real.pi / 2) 1 1]
  set X'_trap : Fin 2 → Fin (3 + 2) → ℂ :=
    ![auxBoundaryDeriv 0 3 (Real.pi / 2) 1 1, auxBoundaryDeriv 1 4 (Real.pi / 2) 1 1]
  have hc_ne : ((Real.pi : ℂ) / 4) * Complex.cos ((Real.pi : ℂ) / 4) ≠ 0 := by
    have hpi : ((Real.pi : ℂ) / 4) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by norm_num)
    have hcos : Complex.cos ((Real.pi : ℂ) / 4) ≠ 0 := by
      have h : Complex.cos ((Real.pi : ℂ) / 4) = ((Real.cos (Real.pi / 4) : ℝ) : ℂ) := by
        rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cos]
      rw [h, Real.cos_pi_div_four]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero hpi hcos
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdet_ne :
      (Matrix.reindex (Equiv.refl (Fin (3 + 2))) finSumFinEquiv
        (halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
          F_resp F'_resp X X')).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hker⟩ :=
      (halfTubeBoundarySystem_homogeneous_iff 1 F_resp F'_resp 0 0 X X').2.mpr hdet0
    have hmul : (2 * Complex.I : ℂ) •
        (Matrix.of (fun r j ↦ Sum.elim F'_resp X' j r) *ᵥ v) = 0 := by
      have hker' : halfTubeBoundaryMatrix 1 F_resp F'_resp X X' *ᵥ v = 0 := hker
      rw [halfTubeBoundaryMatrix_def] at hker'
      simp only [Matrix.UnitaryGroup.one_val, sub_self, Matrix.zero_mul, zero_add,
        Matrix.smul_mulVec, Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec] at hker'
      rwa [← two_smul ℂ, smul_smul, mul_comm Complex.I 2] at hker'
    have hcol0 : Matrix.of (fun r j ↦ Sum.elim F'_resp X' j r) *ᵥ v = 0 :=
      (smul_eq_zero.mp hmul).resolve_left h2I
    have hrow : ∀ r : Fin 5,
        F'_resp 0 r * v (Sum.inl 0) + F'_resp 1 r * v (Sum.inl 1) +
          F'_resp 2 r * v (Sum.inl 2) + X' 0 r * v (Sum.inr 0) +
          X' 1 r * v (Sum.inr 1) = 0 := by
      intro r
      have hr := congrFun hcol0 r
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hr
      linear_combination hr
    have hr3 := hrow 3
    have hr4 := hrow 4
    have hr0 := hrow 0
    have hr1 := hrow 1
    have hr2 := hrow 2
    simp only [F'_resp, X', auxBoundaryDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.reduceEq,
      ite_false, ite_true, zero_mul, one_mul, zero_add, add_zero, Complex.ofReal_one,
      mul_one] at hr0 hr1 hr2 hr3 hr4
    have hv3 : v (Sum.inr 0) = 0 :=
      (mul_eq_zero.mp (by linear_combination hr3)).resolve_left (neg_ne_zero.mpr hc_ne)
    have hv4 : v (Sum.inr 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination hr4)).resolve_left (neg_ne_zero.mpr hc_ne)
    have hv0' : v (Sum.inl 0) = 0 := by rw [hv3] at hr0; linear_combination hr0
    have hv1' : v (Sum.inl 1) = 0 := by rw [hv4] at hr1; linear_combination hr1
    have hv2' : v (Sum.inl 2) = 0 := by linear_combination hr2
    apply hv0
    ext j
    rcases j with m | i
    · fin_cases m <;> assumption
    · fin_cases i <;> assumption
  have htrap_col : X'_trap 0 = 0 := by
    ext r
    simp [X'_trap, auxBoundaryDeriv_apply, Complex.cos_pi_div_two]
  have htrap_sol :
      halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
        F_resp F'_resp X_trap X'_trap *ᵥ Sum.elim 0 ![1, 0] =
        halfTubeSourceVec (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ) 0 0 0 := by
    rw [halfTubeBoundaryMatrix_def, halfTubeSourceVec_apply]
    ext r
    simp only [Matrix.UnitaryGroup.one_val, sub_self, Matrix.zero_mul, zero_add,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, colMat_mulVec_sum_elim, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, htrap_col, add_zero, Matrix.mulVec_zero, smul_zero]
  have hp_ne : ((0 : Fin 3 → ℂ), (![1, 0] : Fin 2 → ℂ)) ≠ 0 := by
    intro h0
    have := congrFun (congrArg Prod.snd h0) 0
    simp at this
  have hdet_trap :
      (Matrix.reindex (Equiv.refl (Fin (3 + 2))) finSumFinEquiv
        (halfTubeBoundaryMatrix (1 : Matrix.unitaryGroup (Fin (3 + 2)) ℂ)
          F_resp F'_resp X_trap X'_trap)).det = 0 :=
    (halfTubeBoundarySystem_homogeneous_iff 1 F_resp F'_resp 0 0 X_trap X'_trap).2.mp
      ((halfTubeBoundarySystem_homogeneous_iff 1 F_resp F'_resp 0 0 X_trap X'_trap).1.mp
        ⟨(0, ![1, 0]), hp_ne, htrap_sol⟩)
  exact ⟨hdet_ne, fun F_src F'_src J ↦
    halfTubeBoundarySystem_existsUnique_of_det_ne_zero 1 F_resp F'_resp F_src F'_src X X'
      hdet_ne J, hdet_trap, ⟨(0, ![1, 0]), hp_ne, htrap_sol⟩⟩

end ScatteringSystem

section GlobalModeBound

private lemma ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Global mode bound on the full Floquet dispersion set when `0 < α < β`, `Nat.Coprime α β`, and
`0 < δ`: the solution set of `dispCond1` is finite with cardinality at most `δ * (2 * β)`. -/
theorem ncard_dispCond1_le_of_lt {α β δ : ℕ} (hα : 0 < α) (hαβ : α < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) (μ : ℂ) :
    ({p : ℂ × ℂ | dispCond1 α β δ μ p.1 p.2}).Finite ∧
      ({p : ℂ × ℂ | dispCond1 α β δ μ p.1 p.2}).ncard ≤ δ * (2 * β) := by
  rw [dispCond1_set_eq_iUnion hα (hα.trans hαβ) hcop hδ μ]
  refine ⟨Set.finite_iUnion fun ℓ ↦ finite_dispersionBranch μ ℓ.1 (Or.inl ⟨hα, hαβ⟩), ?_⟩
  have hbi : (⋃ ℓ : Fin δ, dispersionBranch α β δ μ ℓ.1) =
      ⋃ ℓ ∈ (Finset.univ : Finset (Fin δ)), dispersionBranch α β δ μ ℓ.1 := by
    simp
  rw [hbi]
  calc
    (⋃ ℓ ∈ (Finset.univ : Finset (Fin δ)), dispersionBranch α β δ μ ℓ.1).ncard
        ≤ ∑ ℓ : Fin δ, (dispersionBranch α β δ μ ℓ.1).ncard :=
      ncard_biUnion_finset_le Finset.univ fun ℓ : Fin δ ↦ dispersionBranch α β δ μ ℓ.1
    _ ≤ ∑ _ℓ : Fin δ, (2 * β) :=
      Finset.sum_le_sum fun ℓ _ ↦ ncard_dispersionBranch_le μ ℓ.1 (Or.inl ⟨hα, hαβ⟩)
    _ = δ * (2 * β) := by simp

/-- Inversion symmetry of the Floquet dispersion system (`thesis.tex:495`): `(z₁⁻¹, z₂⁻¹)` solves
`dispCond1` if and only if `(z₁, z₂)` does, pairing incoming modes `(z₁, z₂)` with outgoing modes
`(z₁⁻¹, z₂⁻¹)`. -/
theorem dispCond1_inv_iff (α β δ : ℕ) (μ z₁ z₂ : ℂ) :
    dispCond1 α β δ μ z₁⁻¹ z₂⁻¹ ↔ dispCond1 α β δ μ z₁ z₂ := by
  have haux : ∀ u v : ℂ, dispCond1 α β δ μ u v → dispCond1 α β δ μ u⁻¹ v⁻¹ := by
    rintro u v ⟨hu, hv, hpow, hcos⟩
    refine ⟨inv_ne_zero hu, inv_ne_zero hv, ?_, ?_⟩
    · rw [inv_pow, inv_pow, ← mul_inv, hpow, inv_one]
    · rw [inv_inv, inv_inv]
      linear_combination hcos
  exact ⟨fun h ↦ by simpa only [inv_inv] using haux z₁⁻¹ z₂⁻¹ h, haux z₁ z₂⟩

end GlobalModeBound

end Papers.arxiv_1601_05029
