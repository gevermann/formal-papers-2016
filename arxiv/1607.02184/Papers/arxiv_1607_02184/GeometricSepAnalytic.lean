module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_02184.GeometricPlyDegeneracy
public import Papers.arxiv_1607_02184.RealRAM
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Ball Separator Foundations: Frames, Packing Bounds, Quantile Box & Dense Pivot

Provides the bi-Lipschitz coordinate frame interface `CoordSpace`, the Haar-measure volume and
covering-number bounds for bounded-ply ball systems, and Steps 1–2 (`findQuantileBoxM` and
`findDensePivotM`) of the deterministic linear-time geometric separator engine for Sections
6.3–6.4 (`main.tex:479-514`) of David Eppstein, *"Maximizing the Sum of Radii of Disjoint Balls or
Disks"* (`arXiv:1607.02184`).

## Main definitions

* `CoordSpace`, `euclidCoordSpace`, `convexDistCoordSpace`: bi-Lipschitz coordinate frames on
  `EuclideanSpace ℝ (Fin d)` and `ConvexDistSpace B`.
* `dyadicSteps`: smallest `k` with `p ≤ (2 ^ k) ^ d`.
* `findQuantileBoxM`, `findDensePivotM`: deterministic `O(p)` Steps 1–2 in `RealM`.

## Main results

* `pow_sum_le_card_pow_mul_sum_pow`: power-mean inequality via `convexOn_pow`.
* `large_ball_card_le`, `small_ball_radius_pow_sum_le`, `small_ball_radius_sum_le`: covering and
  Haar-volume bounds on balls intersecting `[R, 2 R]`.
* `eval_findQuantileBoxM`, `cost_findQuantileBoxM`, `eval_findDensePivotM`,
  `cost_findDensePivotM`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Finset Metric

/-! ### Bi-Lipschitz Coordinate Frames -/

section CoordFrames

/-- A `d`-dimensional real normed space `E` equipped with a coordinate isomorphism
`E ≃ₗ[ℝ] (Fin d → ℝ)` and explicit integer bi-Lipschitz constants `M_L, M_U ≥ 1` relating `‖·‖`
to the `ℓ_∞` coordinate norm. -/
structure CoordSpace (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Coordinate linear isomorphism `E ≃ₗ[ℝ] (Fin d → ℝ)`. -/
  equiv : E ≃ₗ[ℝ] (Fin d → ℝ)
  /-- Lower comparison integer `‖x‖_∞ ≤ M_L · ‖x‖`. -/
  ML : ℕ
  /-- Upper comparison integer `‖x‖ ≤ M_U · ‖x‖_∞`. -/
  MU : ℕ
  /-- Positivity of `M_L`. -/
  hML : 1 ≤ ML
  /-- Positivity of `M_U`. -/
  hMU : 1 ≤ MU
  /-- Coordinate-wise lower norm bound. -/
  hLower : ∀ (x : E) (a : Fin d), |equiv x a| ≤ (ML : ℝ) * ‖x‖
  /-- Coordinate-wise upper norm bound. -/
  hUpper : ∀ (x : E) (M : ℝ), 0 ≤ M → (∀ a : Fin d, |equiv x a| ≤ M) → ‖x‖ ≤ (MU : ℝ) * M

/-- Any space with a `CoordSpace d` frame has real dimension `d`. -/
theorem CoordSpace.finrank_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) : Module.finrank ℝ E = d := by
  rw [CS.equiv.finrank_eq, Module.finrank_fin_fun]

/-- Any space with a `CoordSpace d` frame is finite-dimensional over `ℝ`. -/
theorem CoordSpace.finiteDimensional {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) : FiniteDimensional ℝ E :=
  CS.equiv.symm.finiteDimensional

/-- Any space with a `CoordSpace d` frame and `1 ≤ d` is nontrivial. -/
theorem CoordSpace.nontrivial {d : ℕ} (hd : 1 ≤ d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (CS : CoordSpace d E) : Nontrivial E := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact CS.equiv.symm.injective.nontrivial

/-- Grid subdivision parameter `K = 5 * M_L * M_U ≥ 5`. -/
@[expose]
def CoordSpace.gridK {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) : ℕ :=
  5 * CS.ML * CS.MU

theorem CoordSpace.gridK_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) : CS.gridK = 5 * CS.ML * CS.MU := by
  rfl

theorem CoordSpace.five_le_gridK {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) : 5 ≤ CS.gridK := by
  have h1 := CS.hML
  have h2 := CS.hMU
  unfold CoordSpace.gridK
  nlinarith

/-- Canonical `CoordSpace d` frame on `EuclideanSpace ℝ (Fin d)` for `1 ≤ d`. -/
noncomputable def euclidCoordSpace (d : ℕ) (hd : 1 ≤ d) :
    CoordSpace d (EuclideanSpace ℝ (Fin d)) where
  equiv := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  ML := 1
  MU := d
  hML := le_rfl
  hMU := hd
  hLower x a := by
    rw [Nat.cast_one, one_mul]
    have h := PiLp.norm_apply_le x a
    simpa [Real.norm_eq_abs] using h
  hUpper x M hM hbound := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ a : Fin d, ‖x a‖ ^ 2 ≤ ((d : ℝ) * M) ^ 2 := by
      have h1 : ∑ a : Fin d, ‖x a‖ ^ 2 ≤ ∑ _a : Fin d, M ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have ha : |x a| ≤ M := hbound a
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (x a)]
      have h2 : ∑ _a : Fin d, M ^ 2 = (d : ℝ) * M ^ 2 := by simp
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [sq_nonneg M]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

theorem euclidCoordSpace_equiv_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (a : Fin d) : (euclidCoordSpace d hd).equiv x a = x a := by
  rfl

/-- Canonical `CoordSpace d` frame on `ConvexDistSpace B` for any centrally symmetric convex body
`B` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
noncomputable def convexDistCoordSpace {d : ℕ} (hd : 1 ≤ d)
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d))) :
    CoordSpace d (ConvexDistSpace B) :=
  let hbi := B.gauge_biLipschitz
  let cB := Classical.choose hbi
  let CB := Classical.choose (Classical.choose_spec hbi)
  { equiv := (ConvexDistSpace.toLinearEquiv B).trans
      (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
    ML := max 1 (Nat.ceil (1 / cB))
    MU := max 1 (Nat.ceil (CB * (d : ℝ)))
    hML := le_max_left _ _
    hMU := le_max_left _ _
    hLower := fun x a ↦ by
      have hspec := Classical.choose_spec (Classical.choose_spec hbi)
      obtain ⟨hcB, _, hbound⟩ := hspec
      have hx1 : cB * ‖x.toPoint‖ ≤ ‖x‖ := by
        rw [ConvexDistSpace.norm_eq_gauge]
        exact (hbound x.toPoint).1
      have hcoord : |x.toPoint a| ≤ ‖x.toPoint‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.toPoint a
      have hceil : 1 / cB ≤ ((max 1 (Nat.ceil (1 / cB)) : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / cB)))
      have h2 : ‖x.toPoint‖ ≤ (1 / cB) * ‖x‖ := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hcB]; linarith
      have h3 : (1 / cB) * ‖x‖ ≤ ((max 1 (Nat.ceil (1 / cB)) : ℕ) : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hceil (norm_nonneg x)
      have hev : ((ConvexDistSpace.toLinearEquiv B).trans
          (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv) x a = x.toPoint a := by
        simp [LinearEquiv.trans_apply, ConvexDistSpace.toLinearEquiv_apply]
      rw [hev]
      exact hcoord.trans (h2.trans h3)
    hUpper := fun x M hM hcoord ↦ by
      have hspec := Classical.choose_spec (Classical.choose_spec hbi)
      obtain ⟨_, hCB, hbound⟩ := hspec
      have hcoord' : ∀ a : Fin d, |(euclidCoordSpace d hd).equiv x.toPoint a| ≤ M := by
        intro a
        have hev : ((ConvexDistSpace.toLinearEquiv B).trans
            (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv) x a =
            (euclidCoordSpace d hd).equiv x.toPoint a := by
          simp [LinearEquiv.trans_apply, ConvexDistSpace.toLinearEquiv_apply,
            euclidCoordSpace_equiv_apply]
        exact hev ▸ hcoord a
      have heuc : ‖x.toPoint‖ ≤ (d : ℝ) * M :=
        (euclidCoordSpace d hd).hUpper x.toPoint M hM hcoord'
      have hx2 : ‖x‖ ≤ CB * ‖x.toPoint‖ := by
        rw [ConvexDistSpace.norm_eq_gauge]
        exact (hbound x.toPoint).2
      have hceil : CB * (d : ℝ) ≤ ((max 1 (Nat.ceil (CB * (d : ℝ))) : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (CB * (d : ℝ))))
      calc
        ‖x‖ ≤ CB * ‖x.toPoint‖ := hx2
        _ ≤ CB * ((d : ℝ) * M) := mul_le_mul_of_nonneg_left heuc hCB.le
        _ = (CB * (d : ℝ)) * M := by ring
        _ ≤ ((max 1 (Nat.ceil (CB * (d : ℝ))) : ℕ) : ℝ) * M :=
          mul_le_mul_of_nonneg_right hceil hM }

theorem convexDistCoordSpace_equiv_apply {d : ℕ} (hd : 1 ≤ d)
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : ConvexDistSpace B) (a : Fin d) :
    (convexDistCoordSpace hd B).equiv x a = x.toPoint a := by
  simp [convexDistCoordSpace, LinearEquiv.trans_apply, ConvexDistSpace.toLinearEquiv_apply]

end CoordFrames

/-! ### Analytic Volume, Covering, and Power-Mean Bounds -/

section AnalyticBounds

/-- Power-mean inequality `(∑_{i ∈ S} f i)^d ≤ |S|^{d-1} ∑_{i ∈ S} (f i)^d` via convexity of
`x ↦ x^d` on `[0, ∞)`. -/
theorem pow_sum_le_card_pow_mul_sum_pow {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {d : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ S, f i) ^ d ≤ (S.card : ℝ) ^ (d - 1) * ∑ i ∈ S, f i ^ d := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [zero_pow (by omega : d ≠ 0)]
  · have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hconv := (convexOn_pow d).map_sum_le (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
      (p := f) (fun _ _ ↦ inv_nonneg.mpr hc_pos.le)
      (by simp [hc_pos.ne']) (fun i hi ↦ hf i hi)
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hc_pos.le d)
    have hlhs : (S.card : ℝ) ^ d * (((S.card : ℝ)⁻¹) ^ d * (∑ i ∈ S, f i) ^ d) =
        (∑ i ∈ S, f i) ^ d := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow, one_mul]
    have hrhs : (S.card : ℝ) ^ d * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ^ d) =
        (S.card : ℝ) ^ (d - 1) * ∑ i ∈ S, f i ^ d := by
      have hd_eq : (S.card : ℝ) ^ d * (S.card : ℝ)⁻¹ = (S.card : ℝ) ^ (d - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp [pow_succ, mul_assoc, mul_inv_cancel₀ hc_pos.ne']
      rw [← mul_assoc, hd_eq]
    linarith

/-- Covering-number bound on large balls (`r_i ≥ R / 2`) hitting `[R, 2 R]` around `c₀`:
at most `60^d · ply`. -/
theorem large_ball_card_le {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {b : ι → MetricBall E} {ply : ℕ}
    (hply : ballPly b ≤ ply) (c₀ : E) {R : ℝ} (hR : 0 < R) (U : Finset ι) :
    (U.filter fun i ↦ R / 2 ≤ (b i).radius ∧ dist (b i).center c₀ - (b i).radius ≤ 2 * R).card ≤
      60 ^ Module.finrank ℝ E * ply := by
  classical
  let _ := Fintype.ofFinite ι
  have hcov_lt : Cslib.Metric.coveringNumber (Metric.closedBall c₀ ((5 / 2) * R)) (R / 8) < ⊤ :=
    Cslib.Metric.coveringNumber_lt_top_of_totallyBounded
      (isCompact_closedBall c₀ ((5 / 2) * R)).totallyBounded (by linarith)
  obtain ⟨T, hT_card_eq, hT_cov⟩ := Cslib.Metric.exists_cover_of_coveringNumber_lt_top hcov_lt
  have hT_card_le : T.card ≤ 60 ^ Module.finrank ℝ E := by
    have hbound := Cslib.Metric.coveringNumber_closedBall_toNat_le_three_pow (E := E) c₀
      (R := (5 / 2) * R) (ε := R / 8) (by linarith) (by linarith)
    have hratio : 3 * ((5 / 2) * R) / (R / 8) = 60 := by field_simp [hR.ne']; ring
    rw [hratio] at hbound
    have htoNat :
        (Cslib.Metric.coveringNumber (Metric.closedBall c₀ ((5 / 2) * R)) (R / 8)).toNat =
          T.card := by
      rw [← hT_card_eq]; simp
    rw [htoNat] at hbound
    exact_mod_cast hbound
  let Large := U.filter fun i ↦ R / 2 ≤ (b i).radius ∧ dist (b i).center c₀ - (b i).radius ≤ 2 * R
  have hsub : Large ⊆ T.biUnion fun z ↦ Finset.univ.filter fun j ↦ (b j).contains z := by
    intro j hj
    obtain ⟨_, hrj, hhit⟩ := Finset.mem_filter.mp hj
    set D : ℝ := dist (b j).center c₀
    have hy_ex : ∃ y ∈ Metric.closedBall c₀ ((5 / 2) * R),
        dist (b j).center y ≤ (b j).radius - R / 4 := by
      by_cases hD : D ≤ (b j).radius - R / 4
      · exact ⟨c₀, Metric.mem_closedBall_self (by linarith), hD⟩
      · have hnum : 0 < (b j).radius - R / 4 := by linarith
        have hD_pos : 0 < D := lt_trans hnum (lt_of_not_ge hD)
        let t : ℝ := ((b j).radius - R / 4) / D
        have ht0 : 0 ≤ t := div_nonneg hnum.le hD_pos.le
        have ht1 : t ≤ 1 := (div_le_one hD_pos).mpr (le_of_not_ge hD)
        let y : E := (b j).center + t • (c₀ - (b j).center)
        have hdist_j : dist (b j).center y = (b j).radius - R / 4 := by
          rw [dist_eq_norm]
          have h1 : (b j).center - y = -(t • (c₀ - (b j).center)) := by simp [y]
          rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm]
          exact div_mul_cancel₀ _ hD_pos.ne'
        have hdist_0 : dist y c₀ ≤ (5 / 2) * R := by
          rw [dist_comm, dist_eq_norm]
          have h1 : c₀ - y = (1 - t) • (c₀ - (b j).center) := by
            simp only [y, sub_smul, one_smul]; abel
          rw [h1, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm]
          have h2 : (1 - t) * D = D - ((b j).radius - R / 4) := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hD_pos.ne']
          linarith
        exact ⟨y, Metric.mem_closedBall.mpr hdist_0, hdist_j.le⟩
    obtain ⟨y, hy_cb, hy_j⟩ := hy_ex
    obtain ⟨z, hzT, hyz⟩ := hT_cov y hy_cb
    refine Finset.mem_biUnion.mpr ⟨z, hzT, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    rw [MetricBall.contains_iff]
    linarith [dist_triangle (b j).center y z]
  calc
    Large.card ≤ (T.biUnion fun z ↦ Finset.univ.filter fun j ↦ (b j).contains z).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ z ∈ T, (Finset.univ.filter fun j ↦ (b j).contains z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ T, ply := Finset.sum_le_sum fun z _ ↦ by
      have hp := hasBoundedPly_iff.mp (ballPly_le_iff.mp hply) z
      rw [ballPlyAt_eq] at hp
      have heq : ({j : ι | (b j).contains z} : Set ι) =
          ((Finset.univ.filter fun j ↦ (b j).contains z : Finset ι) : Set ι) := by
        ext j; simp
      rwa [heq, Set.ncard_coe_finset] at hp
    _ = T.card * ply := by simp
    _ ≤ 60 ^ Module.finrank ℝ E * ply := Nat.mul_le_mul_right _ hT_card_le

private theorem lintegral_finset_sum_meas {ι α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (S : Finset ι) (f : ι → α → ENNReal)
    (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ S, f i x) ∂μ = ∑ i ∈ S, ∫⁻ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.lintegral_add_left hfa, ih hfs]

/-- Haar-measure volume bound for small balls (`r_i < R / 2`) hitting `[R, 2 R]` around `c₀`:
`∑_{i ∈ Small} r_i^d ≤ ply · (3 R)^d`. -/
theorem small_ball_radius_pow_sum_le {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {b : ι → MetricBall E} {ply : ℕ}
    (hply : ballPly b ≤ ply) (c₀ : E) {R : ℝ} (hR : 0 < R) (U : Finset ι) :
    (∑ i ∈ U.filter (fun i ↦ (b i).radius < R / 2 ∧ dist (b i).center c₀ - (b i).radius ≤ 2 * R),
        (b i).radius ^ Module.finrank ℝ E) ≤
      (ply : ℝ) * (3 * R) ^ Module.finrank ℝ E := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  let Small := U.filter fun i ↦ (b i).radius < R / 2 ∧ dist (b i).center c₀ - (b i).radius ≤ 2 * R
  have hsub : ∀ i ∈ Small, Metric.ball (b i).center (b i).radius ⊆ Metric.ball c₀ (3 * R) := by
    intro i hi x hx
    obtain ⟨_, hri, hhit⟩ := Finset.mem_filter.mp hi
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x (b i).center c₀]
  have hpt : ∀ x : E,
      (∑ i ∈ Small, (Metric.ball (b i).center (b i).radius).indicator (fun _ ↦ (1 : ENNReal)) x) ≤
        (Metric.ball c₀ (3 * R)).indicator (fun _ ↦ (ply : ENNReal)) x := by
    intro x
    by_cases hx : x ∈ Metric.ball c₀ (3 * R)
    · rw [Set.indicator_of_mem hx]
      have hcnt :
          ∑ i ∈ Small, (Metric.ball (b i).center (b i).radius).indicator (fun _ ↦ (1 : ENNReal)) x =
            ((Small.filter fun i ↦ (b i).contains x).card : ENNReal) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hix : (b i).contains x
        · have hmem : x ∈ Metric.ball (b i).center (b i).radius := by
            rw [Metric.mem_ball, dist_comm]; exact MetricBall.contains_iff.mp hix
          simp [hix, hmem]
        · have hmem : x ∉ Metric.ball (b i).center (b i).radius := by
            rw [Metric.mem_ball, dist_comm]; exact mt MetricBall.contains_iff.mpr hix
          simp [hix, hmem]
      rw [hcnt]
      have hp := hasBoundedPly_iff.mp (ballPly_le_iff.mp hply) x
      rw [ballPlyAt_eq] at hp
      have hle_univ : (Small.filter fun i ↦ (b i).contains x).card ≤
          (Finset.univ.filter fun i ↦ (b i).contains x).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have heq : ({i : ι | (b i).contains x} : Set ι) =
          ((Finset.univ.filter fun i ↦ (b i).contains x : Finset ι) : Set ι) := by
        ext i; simp
      rw [heq, Set.ncard_coe_finset] at hp
      exact_mod_cast hle_univ.trans hp
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ i ∈ Small,
          (Metric.ball (b i).center (b i).radius).indicator (fun _ ↦ (1 : ENNReal)) x = 0 := by
        intro i hi
        exact Set.indicator_of_notMem (fun hm ↦ hx (hsub i hi hm)) _
      rw [Finset.sum_eq_zero hzero]
  have hlint : ∑ i ∈ Small, μ (Metric.ball (b i).center (b i).radius) ≤
      (ply : ENNReal) * μ (Metric.ball c₀ (3 * R)) := by
    have h1 : ∑ i ∈ Small, μ (Metric.ball (b i).center (b i).radius) =
        ∫⁻ x, (∑ i ∈ Small,
          (Metric.ball (b i).center (b i).radius).indicator (fun _ ↦ (1 : ENNReal)) x) ∂μ := by
      rw [lintegral_finset_sum_meas μ Small _ (fun i _ ↦
        measurable_const.indicator Metric.isOpen_ball.measurableSet)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
        MeasureTheory.setLIntegral_const, one_mul]
    have h2 : ∫⁻ x, (Metric.ball c₀ (3 * R)).indicator (fun _ ↦ (ply : ENNReal)) x ∂μ =
        (ply : ENNReal) * μ (Metric.ball c₀ (3 * R)) := by
      rw [MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
        MeasureTheory.setLIntegral_const]
    rw [h1, ← h2]
    exact MeasureTheory.lintegral_mono hpt
  have hball_eq : ∀ (c : E) {r : ℝ}, 0 ≤ r →
      μ (Metric.ball c r) =
        ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) := by
    intro c r hr
    rw [MeasureTheory.Measure.addHaar_ball_center μ c r,
      MeasureTheory.Measure.addHaar_ball μ (0 : E) hr]
  have hlhs_eq : ∑ i ∈ Small, μ (Metric.ball (b i).center (b i).radius) =
      (∑ i ∈ Small, ENNReal.ofReal ((b i).radius ^ Module.finrank ℝ E)) *
        μ (Metric.ball (0 : E) 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ hball_eq (b i).center (b i).nonneg
  rw [hlhs_eq, hball_eq c₀ (by linarith), ← mul_assoc] at hlint
  have hpos : μ (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hfin : μ (Metric.ball (0 : E) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  have htop : (ply : ENNReal) * ENNReal.ofReal ((3 * R) ^ Module.finrank ℝ E) *
      μ (Metric.ball (0 : E) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hfin
  have hreal := ENNReal.toReal_mono htop hlint
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) _),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at hreal
  have hsum_eq : ∑ i ∈ Small, (ENNReal.ofReal ((b i).radius ^ Module.finrank ℝ E)).toReal =
      ∑ i ∈ Small, (b i).radius ^ Module.finrank ℝ E :=
    Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (pow_nonneg (b i).nonneg _)
  rw [hsum_eq] at hreal
  have hposR : 0 < (μ (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_pos hpos hfin
  nlinarith

/-- Linear-radius sum bound for small balls hitting `[R, 2 R]` around `c₀`:
`∑_{i ∈ Small} r_i ≤ 3 · ply · R · |U|^{1 - 1/d}`. -/
theorem small_ball_radius_sum_le {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {b : ι → MetricBall E} {ply : ℕ}
    (hply : ballPly b ≤ ply) (hply1 : 1 ≤ ply) (c₀ : E) {R : ℝ} (hR : 0 < R) (U : Finset ι) :
    (∑ i ∈ U.filter (fun i ↦ (b i).radius < R / 2 ∧ dist (b i).center c₀ - (b i).radius ≤ 2 * R),
        (b i).radius) ≤
      3 * (ply : ℝ) * R * (U.card : ℝ) ^ (1 - 1 / (Module.finrank ℝ E : ℝ)) := by
  classical
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Nat.succ_le_of_lt Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let Small := U.filter fun i ↦ (b i).radius < R / 2 ∧ dist (b i).center c₀ - (b i).radius ≤ 2 * R
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp only [Finset.filter_empty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hvol := small_ball_radius_pow_sum_le hply c₀ hR U
    have hpm := pow_sum_le_card_pow_mul_sum_pow Small (fun i ↦ (b i).radius)
      (fun i _ ↦ (b i).nonneg) hd
    have hcard_le : (Small.card : ℝ) ≤ (U.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hply_le_pow : (ply : ℝ) ≤ (ply : ℝ) ^ d := by
      have h1 : (1 : ℝ) ≤ (ply : ℝ) := by exact_mod_cast hply1
      exact le_self_pow₀ h1 (by omega)
    have hpow_exp : ((U.card : ℝ) ^ (1 - 1 / (d : ℝ))) ^ d = (U.card : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]
      have hexp : (1 - 1 / (d : ℝ)) * (d : ℝ) = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd, Nat.cast_one]; field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_natCast]
    have hpow_le : (∑ i ∈ Small, (b i).radius) ^ d ≤
        (3 * (ply : ℝ) * R * (U.card : ℝ) ^ (1 - 1 / (d : ℝ))) ^ d := by
      rw [mul_pow, hpow_exp]
      have h1 : (Small.card : ℝ) ^ (d - 1) ≤ (U.card : ℝ) ^ (d - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le (d - 1)
      have h2 : (ply : ℝ) * (3 * R) ^ d ≤ (3 * (ply : ℝ) * R) ^ d := by
        have hrhs : (3 * (ply : ℝ) * R) ^ d = (ply : ℝ) ^ d * (3 * R) ^ d := by ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_right hply_le_pow (pow_nonneg (by linarith) d)
      calc
        (∑ i ∈ Small, (b i).radius) ^ d
            ≤ (Small.card : ℝ) ^ (d - 1) * ∑ i ∈ Small, (b i).radius ^ d := hpm
        _ ≤ (U.card : ℝ) ^ (d - 1) * ((ply : ℝ) * (3 * R) ^ d) :=
            mul_le_mul h1 hvol (Finset.sum_nonneg fun i _ ↦ pow_nonneg (b i).nonneg d)
              (pow_nonneg hU_pos.le _)
        _ ≤ (U.card : ℝ) ^ (d - 1) * (3 * (ply : ℝ) * R) ^ d :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hU_pos.le _)
        _ = (3 * (ply : ℝ) * R) ^ d * (U.card : ℝ) ^ (d - 1) := mul_comm _ _
    exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity) hpow_le

end AnalyticBounds

/-! ### Dyadic Step Counter & Steps 1–2 (`findQuantileBoxM`, `findDensePivotM`) -/

section Steps12Defs

variable {R Q : Type}

/-- Smallest `k ≤ p` such that `p ≤ (2 ^ k) ^ d` (`2^k ≥ p^{1/d}`). -/
@[expose]
def dyadicStepsAux (d p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if p ≤ (2 ^ k) ^ d then k else dyadicStepsAux d p fuel (k + 1)

/-- Number of dyadic halving levels `k` for `p` balls in dimension `d`. -/
@[expose]
def dyadicSteps (d p : ℕ) : ℕ :=
  dyadicStepsAux d p p 0

/-- Extract coordinate list `[(v, coord v a) | v ∈ vs]` along axis `a`. -/
def extractCoordListM {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R) (a : Fin d) :
    List (Fin n) → RealM R Q (List (Fin n × R))
  | [] => pure []
  | v :: rest => do
    let _ ← rStep
    let x ← coordM v a
    let tail ← extractCoordListM coordM a rest
    pure ((v, x) :: tail)

/-- Compute lower and upper quantile endpoints along axis `a` via BFPRT `selectM`. -/
def findQuantileAxisM {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R) (defaultV : Fin n)
    (kLo kHi : ℕ) (vs : List (Fin n)) (a : Fin d) : RealM R Q (R × R) := do
  let z ← rOfNat 0
  let xs ← extractCoordListM coordM a vs
  let pLo ← selectM (defaultV, z) xs kLo
  let pHi ← selectM (defaultV, z) xs kHi
  pure (pLo.2, pHi.2)

/-- One axis step of `findQuantileBoxM`: fills `loVec[a]`, `hiVec[a]`, and updates max width `W`. -/
def quantileBoxStepM {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R) (defaultV : Fin n)
    (kLo kHi : ℕ) (vs : List (Fin n)) (a : Fin d) (acc : Vector R d × Vector R d × R) :
    RealM R Q (Vector R d × Vector R d × R) := do
  let (loA, hiA) ← findQuantileAxisM coordM defaultV kLo kHi vs a
  let wA ← rSub hiA loA
  let wMax ← rMax acc.2.2 wA
  pure (acc.1.set a.val loA, acc.2.1.set a.val hiA, wMax)

/-- Step 1: compute the `d`-dimensional quantile box `∏ [lo_a, hi_a]` and its maximum side `W`. -/
def findQuantileBoxM {n : ℕ} (d : ℕ) (coordM : Fin n → Fin d → RealM R Q R) (defaultV : Fin n)
    (vs : List (Fin n)) : RealM R Q (Vector R d × Vector R d × R) := do
  let z ← rOfNat 0
  let kLo := vs.length / (4 * d)
  let kHi := vs.length - 1 - vs.length / (4 * d)
  forFinM d (Vector.replicate d z, Vector.replicate d z, z)
    (quantileBoxStepM coordM defaultV kLo kHi vs)

/-- Compute `[subLo_a, subHi_a]` for grid cell `m < K^d` along axis `a`. -/
def subBoxBoundsStepM {d : ℕ} (K m : ℕ) (loVec : Vector R d) (cellW : R) (a : Fin d)
    (acc : Vector R d × Vector R d) : RealM R Q (Vector R d × Vector R d) := do
  let g := (m / K ^ a.val) % K
  let gR ← rOfNat g
  let g1R ← rOfNat (g + 1)
  let offL ← rMul gR cellW
  let offH ← rMul g1R cellW
  let sLo ← rAdd (loVec[a.val]'a.isLt) offL
  let sHi ← rAdd (loVec[a.val]'a.isLt) offH
  pure (acc.1.set a.val sLo, acc.2.set a.val sHi)

/-- Test whether vertex `v` lies in `[subLo_a, subHi_a]` on axis `a`. -/
def inSubBoxAxisM {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R) (subLo subHi : Vector R d)
    (v : Fin n) (a : Fin d) (ok : Bool) : RealM R Q Bool := do
  if ok then
    let c ← coordM v a
    let geLo ← rLe (subLo[a.val]'a.isLt) c
    let leHi ← rLe c (subHi[a.val]'a.isLt)
    pure (geLo && leHi)
  else
    pure false

/-- Count vertices of `vs` inside `∏ [subLo_a, subHi_a]` and remember a hit witness. -/
def countSubBoxM {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R) (subLo subHi : Vector R d)
    (defaultV : Fin n) : List (Fin n) → RealM R Q (ℕ × Fin n)
  | [] => pure (0, defaultV)
  | v :: rest => do
    let _ ← rStep
    let inside ← forFinM d true (inSubBoxAxisM coordM subLo subHi v)
    let (cnt, wit) ← countSubBoxM coordM subLo subHi defaultV rest
    if inside then pure (cnt + 1, v) else pure (cnt, wit)

/-- Evaluate one grid cell `m < K^d` and update `(bestCnt, bestV)`. -/
def densePivotStepM {n d : ℕ} (K : ℕ) (coordM : Fin n → Fin d → RealM R Q R) (defaultV : Fin n)
    (loVec : Vector R d) (cellW : R) (vs : List (Fin n)) (m : Fin (K ^ d))
    (best : ℕ × Fin n) : RealM R Q (ℕ × Fin n) := do
  let z ← rOfNat 0
  let (subLo, subHi) ← forFinM d (Vector.replicate d z, Vector.replicate d z)
    (subBoxBoundsStepM K m.val loVec cellW)
  let (cnt, wit) ← countSubBoxM coordM subLo subHi defaultV vs
  if best.1 < cnt then pure (cnt, wit) else pure best

/-- Step 2: find a pivot vertex `i₀ ∈ vs` in a densest `K`-grid subbox and shell radius
`R = M_U · (W / K)`. -/
def findDensePivotM {n d : ℕ} (K MU : ℕ) (coordM : Fin n → Fin d → RealM R Q R) (defaultV : Fin n)
    (loVec : Vector R d) (W : R) (vs : List (Fin n)) : RealM R Q (Fin n × R) := do
  let kR ← rOfNat K
  let cellW ← rDiv W kR
  let muR ← rOfNat MU
  let rad ← rMul muR cellW
  let (_, piv) ← forFinM (K ^ d) (0, defaultV) (densePivotStepM K coordM defaultV loVec cellW vs)
  pure (piv, rad)

end Steps12Defs

/-! ### Proofs for `dyadicSteps`, `findQuantileBoxM`, and `findDensePivotM` -/

section Steps12Proofs

variable {Q : Type} (inp : Q → ℝ)

private theorem two_pow_ge_self (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]; omega

private theorem dyadicStepsAux_spec (d p : ℕ) :
    ∀ fuel k, p ≤ (2 ^ (k + fuel)) ^ d → (∀ j < k, (2 ^ j) ^ d < p) →
      let s := dyadicStepsAux d p fuel k
      s ≤ k + fuel ∧ p ≤ (2 ^ s) ^ d ∧ (∀ j < s, (2 ^ j) ^ d < p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hle hlt
    exact ⟨le_rfl, hle, hlt⟩
  | succ fuel ih =>
    intro k hle hlt
    dsimp only [dyadicStepsAux]
    by_cases h : p ≤ (2 ^ k) ^ d
    · rw [ite_eq_left h]
      exact ⟨by omega, h, hlt⟩
    · rw [ite_eq_right h]
      have hlt' : ∀ j < k + 1, (2 ^ j) ^ d < p := fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
        · exact hlt j h1
        · omega
      have heq : k + 1 + fuel = k + (fuel + 1) := by omega
      have hres := ih (k + 1) (heq ▸ hle) hlt'
      exact ⟨by omega, hres.2.1, hres.2.2⟩

theorem dyadicSteps_spec {d p : ℕ} (hd : 1 ≤ d) :
    dyadicSteps d p ≤ p ∧
    p ≤ (2 ^ dyadicSteps d p) ^ d ∧
    (0 < dyadicSteps d p → (2 ^ (dyadicSteps d p - 1)) ^ d < p) := by
  have htop : p ≤ (2 ^ (0 + p)) ^ d := by
    rw [zero_add]
    calc
      p ≤ 2 ^ p := two_pow_ge_self p
      _ ≤ (2 ^ p) ^ d := Nat.le_self_pow (by omega) _
  have h := dyadicStepsAux_spec d p p 0 htop (fun _ hj ↦ by omega)
  unfold dyadicSteps
  exact ⟨by simpa using h.1, h.2.1, fun hpos ↦ h.2.2 (dyadicStepsAux d p p 0 - 1) (by omega)⟩

theorem two_pow_dyadicSteps_bounds {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) :
    (p : ℝ) ^ (1 / (d : ℝ)) ≤ (2 ^ dyadicSteps d p : ℝ) ∧
    (2 ^ dyadicSteps d p : ℝ) ≤ 2 * (p : ℝ) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hge, hlt⟩ := dyadicSteps_spec (p := p) hd
  constructor
  · have hpow : ((p : ℝ) ^ (1 / (d : ℝ))) ^ d ≤ (2 ^ dyadicSteps d p : ℝ) ^ d := by
      conv_lhs =>
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, one_div, inv_mul_cancel₀ hd_pos.ne',
          Real.rpow_one]
      exact_mod_cast hge
    exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity) hpow
  · by_cases hk0 : dyadicSteps d p = 0
    · rw [hk0, pow_zero]
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / (d : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hp) (by positivity)
      linarith
    · have hprev : (2 ^ (dyadicSteps d p - 1) : ℝ) ^ d < (p : ℝ) := by
        exact_mod_cast hlt (Nat.pos_of_ne_zero hk0)
      have hpow : (2 ^ (dyadicSteps d p - 1) : ℝ) ^ d ≤ ((p : ℝ) ^ (1 / (d : ℝ))) ^ d := by
        conv_rhs =>
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, one_div, inv_mul_cancel₀ hd_pos.ne',
            Real.rpow_one]
        exact hprev.le
      have hle := le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity) hpow
      have h2 : (2 ^ dyadicSteps d p : ℝ) = 2 * (2 ^ (dyadicSteps d p - 1) : ℝ) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [hm, Nat.succ_sub_one, pow_succ, mul_comm]
      linarith

theorem two_mul_le_pow {K d : ℕ} (hK : 5 ≤ K) (hd : 1 ≤ d) : 2 * d ≤ K ^ d := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp; omega
    · have h1 := ih (by omega)
      rw [pow_succ]
      nlinarith

private theorem finset_card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter fun x ↦ ¬ P x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if P x then 1 else 0) + (if ¬ P x then 1 else 0) = 1 := by
    intro x _
    by_cases h : P x <;> simp [h]
  rw [Finset.sum_congr rfl h1]
  simp

private theorem vec_get_set_ne {α : Type*} {d : ℕ} (v : Vector α d) (i j : Fin d) (val : α)
    (h : i.val ≠ j.val) : (v.set i.val val)[j.val]'j.isLt = v[j.val]'j.isLt := by
  simp [h]

private theorem eval_extractCoordListM {n d : ℕ} {c : Fin n → Fin d → ℝ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = c v a) (a : Fin d) (vs : List (Fin n)) :
    (extractCoordListM coordM a vs).eval (RealOp.honest inp) = vs.map fun v ↦ (v, c v a) := by
  induction vs with
  | nil => simp [extractCoordListM]
  | cons v rest ih => simp [extractCoordListM, hc, ih]

private theorem cost_extractCoordListM {n d Bc : ℕ} {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc) (a : Fin d)
    (vs : List (Fin n)) :
    (extractCoordListM coordM a vs).countQueries (RealOp.honest inp) ≤ vs.length * (Bc + 1) := by
  induction vs with
  | nil => simp [extractCoordListM]
  | cons v rest ih =>
    simp only [extractCoordListM, FreeM.countQueries_bind, FreeM.countQueries_pure, cost_rStep,
      List.length_cons, add_zero]
    have h1 := hcB v a
    nlinarith

theorem eval_findQuantileBoxM {n d : ℕ} (hd : 1 ≤ d) {c : Fin n → Fin d → ℝ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = c v a) (defaultV : Fin n)
    {vs : List (Fin n)} (hnd : vs.Nodup) (hne : 1 ≤ vs.length) :
    let res := (findQuantileBoxM d coordM defaultV vs).eval (RealOp.honest inp)
    (∀ a : Fin d, res.1[a.val] ≤ res.2.1[a.val]) ∧
    (∀ a : Fin d, res.2.1[a.val] - res.1[a.val] ≤ res.2.2) ∧
    (∃ a₀ : Fin d, res.2.1[a₀.val] - res.1[a₀.val] = res.2.2) ∧
    (∀ a : Fin d,
      (vs.toFinset.filter fun v ↦ c v a < res.1[a.val]).card ≤
        vs.length / (4 * d) ∧
      (vs.toFinset.filter fun v ↦ res.2.1[a.val] < c v a).card ≤
        vs.length / (4 * d) ∧
      vs.length / (4 * d) + 1 ≤
        (vs.toFinset.filter fun v ↦ c v a ≤ res.1[a.val]).card ∧
      vs.length / (4 * d) + 1 ≤
        (vs.toFinset.filter fun v ↦ res.2.1[a.val] ≤ c v a).card) := by
  classical
  set kLo := vs.length / (4 * d)
  set kHi := vs.length - 1 - vs.length / (4 * d)
  have hkLo_le4 : kLo ≤ vs.length / 4 := Nat.div_le_div_left (by omega) (by omega)
  have hkLo_lt : kLo < vs.length := by omega
  have hkHi_lt : kHi < vs.length := by
    have hsub : kHi ≤ vs.length - 1 := Nat.sub_le _ _
    omega
  have hk_le : kLo ≤ kHi := by omega
  have haxis : ∀ a : Fin d,
      let q := (findQuantileAxisM coordM defaultV kLo kHi vs a).eval (RealOp.honest inp)
      q.1 ≤ q.2 ∧
      (vs.toFinset.filter fun v ↦ c v a < q.1).card ≤ kLo ∧
      (vs.toFinset.filter fun v ↦ q.2 < c v a).card ≤ kLo ∧
      kLo + 1 ≤ (vs.toFinset.filter fun v ↦ c v a ≤ q.1).card ∧
      kLo + 1 ≤ (vs.toFinset.filter fun v ↦ q.2 ≤ c v a).card := by
    intro a
    set xs := vs.map fun v ↦ (v, c v a)
    have hxs_len : xs.length = vs.length := by simp [xs]
    have hlo_st := selectM_correct inp (defaultV, (0 : ℝ)) (xs := xs) (k := kLo)
      (hxs_len.symm ▸ hkLo_lt)
    have hhi_st := selectM_correct inp (defaultV, (0 : ℝ)) (xs := xs) (k := kHi)
      (hxs_len.symm ▸ hkHi_lt)
    set pLo := (selectM (Q := Q) (defaultV, (0 : ℝ)) xs kLo).eval (RealOp.honest inp)
    set pHi := (selectM (Q := Q) (defaultV, (0 : ℝ)) xs kHi).eval (RealOp.honest inp)
    have hq_eq : (findQuantileAxisM coordM defaultV kLo kHi vs a).eval (RealOp.honest inp) =
        (pLo.2, pHi.2) := by
      simp [findQuantileAxisM, eval_extractCoordListM inp hc, xs, pLo, pHi]
    rw [hq_eq]
    dsimp only
    have hcard_eq : ∀ (P : ℝ → Prop),
        (vs.toFinset.filter fun v ↦ P (c v a)).card =
          (xs.filter fun x ↦ decide (P x.2)).length := by
      intro P
      have h1 : (xs.filter fun x ↦ decide (P x.2)).length =
          (vs.filter fun v ↦ decide (P (c v a))).length := by
        simp [xs, List.filter_map, Function.comp_def]
      rw [h1, ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext v; simp
    have hlt_lo : (vs.toFinset.filter fun v ↦ c v a < pLo.2).card ≤ kLo := by
      rw [hcard_eq (fun t ↦ t < pLo.2)]
      exact isOrderStat_count_lt_le hlo_st (fun t ↦ decide (t < pLo.2)) (fun _ ↦ decide_eq_true_iff)
    have hle_lo : kLo + 1 ≤ (vs.toFinset.filter fun v ↦ c v a ≤ pLo.2).card := by
      rw [hcard_eq (fun t ↦ t ≤ pLo.2)]
      exact isOrderStat_lt_count_le hlo_st (fun t ↦ decide (t ≤ pLo.2)) (fun _ ↦ decide_eq_true_iff)
    have hlt_hi : (vs.toFinset.filter fun v ↦ c v a < pHi.2).card ≤ kHi := by
      rw [hcard_eq (fun t ↦ t < pHi.2)]
      exact isOrderStat_count_lt_le hhi_st (fun t ↦ decide (t < pHi.2)) (fun _ ↦ decide_eq_true_iff)
    have hle_hi : kHi + 1 ≤ (vs.toFinset.filter fun v ↦ c v a ≤ pHi.2).card := by
      rw [hcard_eq (fun t ↦ t ≤ pHi.2)]
      exact isOrderStat_lt_count_le hhi_st (fun t ↦ decide (t ≤ pHi.2)) (fun _ ↦ decide_eq_true_iff)
    have hlo_le_hi : pLo.2 ≤ pHi.2 := by
      by_contra hgt
      push Not at hgt
      have hsub : (vs.toFinset.filter fun v ↦ c v a ≤ pHi.2) ⊆
          (vs.toFinset.filter fun v ↦ c v a < pLo.2) := by
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, lt_of_le_of_lt hv.2 hgt⟩
      have hcc := Finset.card_le_card hsub
      omega
    have hpart1 : (vs.toFinset.filter fun v ↦ c v a ≤ pHi.2).card +
        (vs.toFinset.filter fun v ↦ pHi.2 < c v a).card = vs.length := by
      have h1 := finset_card_filter_add_not vs.toFinset (fun v ↦ c v a ≤ pHi.2)
      have h2 : (vs.toFinset.filter fun v ↦ ¬ c v a ≤ pHi.2) =
          vs.toFinset.filter fun v ↦ pHi.2 < c v a := by
        ext v; simp [not_le]
      rw [h2, List.toFinset_card_of_nodup hnd] at h1
      exact h1
    have hpart2 : (vs.toFinset.filter fun v ↦ c v a < pHi.2).card +
        (vs.toFinset.filter fun v ↦ pHi.2 ≤ c v a).card = vs.length := by
      have h1 := finset_card_filter_add_not vs.toFinset (fun v ↦ c v a < pHi.2)
      have h2 : (vs.toFinset.filter fun v ↦ ¬ c v a < pHi.2) =
          vs.toFinset.filter fun v ↦ pHi.2 ≤ c v a := by
        ext v; simp [not_lt]
      rw [h2, List.toFinset_card_of_nodup hnd] at h1
      exact h1
    exact ⟨hlo_le_hi, hlt_lo, by omega, hle_lo, by omega⟩
  have hinv := eval_forFinM_inv (Q := Q) inp
    (init := (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ), (0 : ℝ)))
    (f := quantileBoxStepM coordM defaultV kLo kHi vs)
    (P := fun m acc ↦
      (∀ a : Fin d, a.val < m → acc.1[a.val] ≤ acc.2.1[a.val] ∧
        acc.2.1[a.val] - acc.1[a.val] ≤ acc.2.2 ∧
        (vs.toFinset.filter fun v ↦ c v a < acc.1[a.val]).card ≤ kLo ∧
        (vs.toFinset.filter fun v ↦ acc.2.1[a.val] < c v a).card ≤ kLo ∧
        kLo + 1 ≤ (vs.toFinset.filter fun v ↦ c v a ≤ acc.1[a.val]).card ∧
        kLo + 1 ≤ (vs.toFinset.filter fun v ↦ acc.2.1[a.val] ≤ c v a).card) ∧
      (0 < m → ∃ a₀ : Fin d, a₀.val < m ∧ acc.2.1[a₀.val] - acc.1[a₀.val] = acc.2.2) ∧
      (m = 0 → acc.2.2 = 0))
    ⟨fun _ h ↦ by omega, fun h ↦ by omega, fun _ ↦ rfl⟩
    (fun a acc ⟨hprev, hmaxEx, hzero⟩ ↦ by
      dsimp only [quantileBoxStepM]
      simp only [FreeM.eval_bind, eval_rSub, eval_rMax, FreeM.eval_pure]
      obtain ⟨h1, h2, h3, h4, h5⟩ := haxis a
      set q := (findQuantileAxisM coordM defaultV kLo kHi vs a).eval (RealOp.honest inp)
      refine ⟨fun b hb ↦ ?_, fun _ ↦ ?_, fun h0 ↦ by omega⟩
      · by_cases hab : b.val = a.val
        · have heq : b = a := Fin.ext hab
          subst heq
          simp only [Vector.getElem_set_self]
          exact ⟨h1, le_max_right _ _, h2, h3, h4, h5⟩
        · have hlt : b.val < a.val := by omega
          rw [vec_get_set_ne acc.1 a b q.1 (Ne.symm hab),
            vec_get_set_ne acc.2.1 a b q.2 (Ne.symm hab)]
          obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hprev b hlt
          exact ⟨p1, p2.trans (le_max_left _ _), p3, p4, p5, p6⟩
      · by_cases ha0 : a.val = 0
        · refine ⟨a, by omega, ?_⟩
          simp only [Vector.getElem_set_self, hzero ha0]
          exact (max_eq_right (by linarith)).symm
        · obtain ⟨a₀, ha₀_lt, ha₀_eq⟩ := hmaxEx (by omega)
          rcases le_total acc.2.2 (q.2 - q.1) with hle | hle
          · refine ⟨a, by omega, ?_⟩
            rw [Vector.getElem_set_self, Vector.getElem_set_self, max_eq_right hle]
          · refine ⟨a₀, by omega, ?_⟩
            have hne' : a.val ≠ a₀.val := by omega
            rw [vec_get_set_ne acc.1 a a₀ q.1 hne', vec_get_set_ne acc.2.1 a a₀ q.2 hne',
              max_eq_left hle, ha₀_eq])
  have heval : (findQuantileBoxM d coordM defaultV vs).eval (RealOp.honest inp) =
      (forFinM d (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ), (0 : ℝ))
        (quantileBoxStepM coordM defaultV kLo kHi vs)).eval (RealOp.honest inp) := by
    simp [findQuantileBoxM, kLo, kHi]
  rw [heval]
  obtain ⟨a₀, _, ha₀⟩ := hinv.2.1 (by omega)
  exact ⟨fun a ↦ (hinv.1 a a.isLt).1, fun a ↦ (hinv.1 a a.isLt).2.1, ⟨a₀, ha₀⟩,
    fun a ↦ (hinv.1 a a.isLt).2.2⟩

theorem cost_findQuantileBoxM {n d Bc : ℕ} {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc) (defaultV : Fin n)
    {vs : List (Fin n)} (hd : 1 ≤ d) (hne : 1 ≤ vs.length) :
    (findQuantileBoxM d coordM defaultV vs).countQueries (RealOp.honest inp) ≤
      d * (vs.length * (Bc + 2001) + 5) + 1 := by
  have hkLo_le4 : vs.length / (4 * d) ≤ vs.length / 4 := Nat.div_le_div_left (by omega) (by omega)
  have hkLo : vs.length / (4 * d) < vs.length := by omega
  have hkHi : vs.length - 1 - vs.length / (4 * d) < vs.length := by
    have hsub : vs.length - 1 - vs.length / (4 * d) ≤ vs.length - 1 := Nat.sub_le _ _
    omega
  unfold findQuantileBoxM
  rw [FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero]
  have hloop := cost_forFinM_le (Q := Q) inp
    (init := (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ), (0 : ℝ)))
    (f := quantileBoxStepM coordM defaultV (vs.length / (4 * d))
      (vs.length - 1 - vs.length / (4 * d)) vs)
    (B := vs.length * (Bc + 2001) + 4) fun a acc ↦ by
      dsimp only [quantileBoxStepM, findQuantileAxisM]
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, cost_rOfNat, eval_rOfNat,
        Nat.cast_zero, cost_rSub, cost_rMax, add_zero]
      have h1 := cost_extractCoordListM inp hcB a vs
      set xs := (extractCoordListM coordM a vs).eval (RealOp.honest inp)
      have hlen : xs.length = vs.length := by
        have hlen_aux : ∀ l : List (Fin n),
            ((extractCoordListM coordM a l).eval (RealOp.honest inp)).length = l.length := by
          intro l
          induction l with
          | nil => simp [extractCoordListM]
          | cons v rest ih => simp [extractCoordListM, ih]
        exact hlen_aux vs
      have h2 := selectM_cost inp (defaultV, (0 : ℝ)) (xs := xs)
        (k := vs.length / (4 * d)) (hlen.symm ▸ hkLo)
      have h3 := selectM_cost inp (defaultV, (0 : ℝ)) (xs := xs)
        (k := vs.length - 1 - vs.length / (4 * d)) (hlen.symm ▸ hkHi)
      rw [hlen] at h2 h3
      have hmul : vs.length * (Bc + 2001) = vs.length * (Bc + 1) + 2000 * vs.length := by ring
      omega
  have hmul2 : d * (vs.length * (Bc + 2001) + 4 + 1) = d * (vs.length * (Bc + 2001) + 5) := by ring
  dsimp only
  omega

private theorem baseK_encode_decode {K : ℕ} (hK : 1 ≤ K) :
    ∀ d (g : Fin d → Fin K),
      (∑ a : Fin d, (g a).val * K ^ a.val) < K ^ d ∧
      ∀ a : Fin d, ((∑ b : Fin d, (g b).val * K ^ b.val) / K ^ a.val) % K = (g a).val := by
  intro d
  induction d with
  | zero => intro g; exact ⟨by simp, fun a ↦ Fin.elim0 a⟩
  | succ m ih =>
    intro g
    let g' : Fin m → Fin K := fun i ↦ g i.succ
    obtain ⟨hbd', hdec'⟩ := ih g'
    have hsum_eq : (∑ a : Fin (m + 1), (g a).val * K ^ a.val) =
        (g 0).val + K * (∑ i : Fin m, (g' i).val * K ^ i.val) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, g', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]; ring
    rw [hsum_eq]
    have hg0 : (g 0).val < K := (g 0).isLt
    constructor
    · rw [pow_succ']
      have hle : (∑ i : Fin m, (g' i).val * K ^ i.val) + 1 ≤ K ^ m := hbd'
      nlinarith
    · intro a
      refine Fin.cases ?_ (fun i ↦ ?_) a
      · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hg0]
      · simp only [Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by omega : 0 < K),
          Nat.div_eq_of_lt hg0, zero_add]
        exact hdec' i

private theorem exists_grid_slot {K : ℕ} (hK : 1 ≤ K) {cellW t : ℝ}
    (ht0 : 0 ≤ t) (htW : t ≤ (K : ℝ) * cellW) :
    ∃ g : Fin K, (g.val : ℝ) * cellW ≤ t ∧ t ≤ ((g.val + 1 : ℕ) : ℝ) * cellW := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · simpa using ht0
      · simpa using htW
    · by_cases hle : t ≤ ((m + 1 : ℕ) : ℝ) * cellW
      · obtain ⟨g, h1, h2⟩ := ih (by omega) hle
        exact ⟨⟨g.val, by omega⟩, h1, h2⟩
      · refine ⟨⟨m + 1, by omega⟩, by linarith, ?_⟩
        exact_mod_cast htW

private theorem eval_inSubBox {n d : ℕ} {c : Fin n → Fin d → ℝ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = c v a) (subLo subHi : Vector ℝ d)
    (v : Fin n) :
    (forFinM d true (inSubBoxAxisM coordM subLo subHi v)).eval (RealOp.honest inp) = true ↔
      ∀ a : Fin d, subLo[a.val] ≤ c v a ∧ c v a ≤ subHi[a.val] := by
  classical
  have hinv := eval_forFinM_inv (Q := Q) inp (init := true) (f :=
    inSubBoxAxisM coordM subLo subHi v)
    (P := fun k acc ↦ acc = true ↔
      ∀ a : Fin d, a.val < k → subLo[a.val] ≤ c v a ∧ c v a ≤ subHi[a.val])
    (by simp)
    (fun a acc ih ↦ by
      dsimp only [inSubBoxAxisM]
      by_cases hacc : acc = true
      · subst hacc
        simp only [↓reduceIte, FreeM.eval_bind, hc, eval_rLe, FreeM.eval_pure, Bool.and_eq_true,
          decide_eq_true_iff]
        constructor
        · rintro ⟨h1, h2⟩ b hb
          by_cases hba : b.val = a.val
          · have : b = a := Fin.ext hba; subst this; exact ⟨h1, h2⟩
          · exact ih.mp rfl b (by omega)
        · intro hall; exact hall a (by omega)
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, false_iff, not_forall]
        have hnot : ¬ ∀ b : Fin d, b.val < a.val → subLo[b.val] ≤ c v b ∧ c v b ≤ subHi[b.val] :=
          fun hall ↦ hacc (ih.mpr hall)
        push Not at hnot
        obtain ⟨b, hb, hbad⟩ := hnot
        exact ⟨b, by omega, fun ⟨h1, h2⟩ ↦ lt_irrefl _ (lt_of_le_of_lt h2 (hbad h1))⟩)
  exact ⟨fun h a ↦ hinv.mp h a a.isLt, fun hall ↦ hinv.mpr fun a _ ↦ hall a⟩

private theorem cost_inSubBox {n d Bc : ℕ} {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc) (subLo subHi : Vector ℝ d)
    (v : Fin n) :
    (forFinM d true (inSubBoxAxisM coordM subLo subHi v)).countQueries (RealOp.honest inp) ≤
      d * (Bc + 3) := by
  refine cost_forFinM_le inp (B := Bc + 2) fun a ok ↦ ?_
  dsimp only [inSubBoxAxisM]
  cases ok
  · simp
  · simp only [↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, cost_rLe, add_zero]
    have h := hcB v a
    omega

private theorem eval_countSubBoxM {n d : ℕ} {c : Fin n → Fin d → ℝ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = c v a) (subLo subHi : Vector ℝ d)
    (defaultV : Fin n) {vs : List (Fin n)} (hnd : vs.Nodup) :
    let res := (countSubBoxM coordM subLo subHi defaultV vs).eval (RealOp.honest inp)
    res.1 =
      (vs.toFinset.filter fun v ↦ ∀ a : Fin d, subLo[a.val] ≤ c v a ∧ c v a ≤ subHi[a.val]).card ∧
    (0 < res.1 → res.2 ∈ vs ∧
      ∀ a : Fin d, subLo[a.val] ≤ c res.2 a ∧ c res.2 a ≤ subHi[a.val]) := by
  classical
  induction vs with
  | nil => simp [countSubBoxM]
  | cons v rest ih =>
    obtain ⟨hv_notin, hrest_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2⟩ := ih hrest_nd
    simp only [countSubBoxM, FreeM.eval_bind]
    set ins := (forFinM d true (inSubBoxAxisM coordM subLo subHi v)).eval (RealOp.honest inp)
    have hins : ins = true ↔ ∀ a : Fin d, subLo[a.val] ≤ c v a ∧ c v a ≤ subHi[a.val] :=
      eval_inSubBox inp hc subLo subHi v
    have hnotin_fin : v ∉ rest.toFinset := by simpa using hv_notin
    by_cases hv : ins = true
    · simp only [hv, ↓reduceIte, FreeM.eval_pure]
      have hv_in : ∀ a : Fin d, subLo[a.val] ≤ c v a ∧ c v a ≤ subHi[a.val] := hins.mp hv
      refine ⟨?_, fun _ ↦ ⟨List.mem_cons_self .., hv_in⟩⟩
      rw [List.toFinset_cons, Finset.filter_insert, ite_eq_left hv_in,
        Finset.card_insert_of_notMem (fun h ↦ hnotin_fin (Finset.mem_filter.mp h).1), ih1]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      have hv_out : ¬ ∀ a : Fin d, subLo[a.val] ≤ c v a ∧ c v a ≤ subHi[a.val] :=
        fun h ↦ hv (hins.mpr h)
      refine ⟨?_, fun hpos ↦ ?_⟩
      · rw [List.toFinset_cons, Finset.filter_insert, ite_eq_right hv_out, ih1]
      · obtain ⟨hm, hb⟩ := ih2 hpos
        exact ⟨List.mem_cons_of_mem _ hm, hb⟩

private theorem cost_countSubBoxM {n d Bc : ℕ} {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc) (subLo subHi : Vector ℝ d)
    (defaultV : Fin n) (vs : List (Fin n)) :
    (countSubBoxM coordM subLo subHi defaultV vs).countQueries (RealOp.honest inp) ≤
      vs.length * (d * (Bc + 3) + 1) := by
  induction vs with
  | nil => simp [countSubBoxM]
  | cons v rest ih =>
    simp only [countSubBoxM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
    have h1 := cost_inSubBox inp hcB subLo subHi v
    split_ifs <;> (simp only [FreeM.countQueries_pure, add_zero]; nlinarith)

private theorem eval_subBoxBounds {d : ℕ} (K m : ℕ) (loVec : Vector ℝ d) (cellW : ℝ) :
    let res := (forFinM (Q := Q) d (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ))
      (subBoxBoundsStepM K m loVec cellW)).eval (RealOp.honest inp)
    ∀ a : Fin d,
      res.1[a.val] = loVec[a.val] + (((m / K ^ a.val) % K : ℕ) : ℝ) * cellW ∧
      res.2[a.val] = loVec[a.val] + ((((m / K ^ a.val) % K + 1 : ℕ) : ℝ) * cellW) := by
  have hinv := eval_forFinM_inv (Q := Q) inp
    (init := (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ)))
    (f := subBoxBoundsStepM K m loVec cellW)
    (P := fun k acc ↦ ∀ a : Fin d, a.val < k →
      acc.1[a.val] = loVec[a.val] + (((m / K ^ a.val) % K : ℕ) : ℝ) * cellW ∧
      acc.2[a.val] = loVec[a.val] + ((((m / K ^ a.val) % K + 1 : ℕ) : ℝ) * cellW))
    (fun _ h ↦ by omega)
    (fun a acc ih b hb ↦ by
      dsimp only [subBoxBoundsStepM]
      simp only [FreeM.eval_bind, eval_rOfNat, eval_rMul, eval_rAdd, FreeM.eval_pure]
      by_cases hab : b.val = a.val
      · have heq : b = a := Fin.ext hab; subst heq
        rw [Vector.getElem_set_self, Vector.getElem_set_self]; exact ⟨rfl, rfl⟩
      · rw [vec_get_set_ne acc.1 a b _ (Ne.symm hab), vec_get_set_ne acc.2 a b _ (Ne.symm hab)]
        exact ih b (by omega))
  exact fun a ↦ hinv a a.isLt

theorem eval_findDensePivotM {n d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (CS : CoordSpace d E) {b : Fin n → MetricBall E}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a)
    (defaultV : Fin n) (loVec hiVec : Vector ℝ d) {W : ℝ} (hW : 0 < W)
    (hlo_hi : ∀ a : Fin d, hiVec[a.val] - loVec[a.val] ≤ W)
    {vs : List (Fin n)} (hnd : vs.Nodup)
    (hbox_card : vs.length ≤ 2 *
      (vs.toFinset.filter fun v ↦
        ∀ a : Fin d, loVec[a.val] ≤ CS.equiv (b v).center a ∧
          CS.equiv (b v).center a ≤ hiVec[a.val]).card) :
    let res := (findDensePivotM CS.gridK CS.MU coordM defaultV loVec W vs).eval (RealOp.honest inp)
    res.2 = (CS.MU : ℝ) * (W / (CS.gridK : ℝ)) ∧
    0 < res.2 ∧
    (vs.length ≥ 1 →
      res.1 ∈ vs ∧
      vs.length ≤ 2 * CS.gridK ^ d *
        (vs.toFinset.filter fun v ↦ dist (b v).center (b res.1).center ≤ res.2).card) := by
  classical
  set K := CS.gridK
  have hK5 : 5 ≤ K := CS.five_le_gridK
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set cellW : ℝ := W / (K : ℝ)
  have hcw : 0 < cellW := div_pos hW hKpos
  set Rrad : ℝ := (CS.MU : ℝ) * cellW
  have hR_pos : 0 < Rrad := mul_pos (Nat.cast_pos.mpr (by have := CS.hMU; omega)) hcw
  let cellSet (m : Fin (K ^ d)) : Finset (Fin n) :=
    vs.toFinset.filter fun v ↦ ∀ a : Fin d,
      loVec[a.val] + (((m.val / K ^ a.val) % K : ℕ) : ℝ) * cellW ≤ CS.equiv (b v).center a ∧
      CS.equiv (b v).center a ≤
        loVec[a.val] + ((((m.val / K ^ a.val) % K + 1 : ℕ) : ℝ) * cellW)
  have hinv := eval_forFinM_inv (Q := Q) inp (init := (0, defaultV))
    (f := densePivotStepM K coordM defaultV loVec cellW vs)
    (P := fun k best ↦
      (∀ m : Fin (K ^ d), m.val < k → (cellSet m).card ≤ best.1) ∧
      (0 < best.1 → ∃ m : Fin (K ^ d), m.val < k ∧ best.1 = (cellSet m).card ∧
        best.2 ∈ cellSet m))
    ⟨fun _ h ↦ by omega, fun h ↦ by omega⟩
    (fun m best ⟨hle, hex⟩ ↦ by
      dsimp only [densePivotStepM]
      rw [FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, FreeM.eval_bind, FreeM.eval_bind]
      have hsb := eval_subBoxBounds (Q := Q) inp K m.val loVec cellW
      set sb := (forFinM (Q := Q) d (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ))
        (subBoxBoundsStepM K m.val loVec cellW)).eval (RealOp.honest inp)
      have hcnt := eval_countSubBoxM inp hc sb.1 sb.2 defaultV hnd
      set cr := (countSubBoxM coordM sb.1 sb.2 defaultV vs).eval (RealOp.honest inp)
      have hset_eq : (vs.toFinset.filter fun v ↦
          ∀ a : Fin d, sb.1[a.val] ≤ CS.equiv (b v).center a ∧
            CS.equiv (b v).center a ≤ sb.2[a.val]) = cellSet m := by
        ext v; simp only [cellSet, Finset.mem_filter, hsb]
      have hcr1 : cr.1 = (cellSet m).card := by rw [hcnt.1, hset_eq]
      change (∀ m' : Fin (K ^ d), m'.val < m.val + 1 →
          (cellSet m').card ≤ ((if best.1 < cr.1 then pure (cr.1, cr.2) else pure best :
            RealM ℝ Q (ℕ × Fin n)).eval (RealOp.honest inp)).1) ∧
        (0 < ((if best.1 < cr.1 then pure (cr.1, cr.2) else pure best :
            RealM ℝ Q (ℕ × Fin n)).eval (RealOp.honest inp)).1 →
          ∃ m' : Fin (K ^ d), m'.val < m.val + 1 ∧
            ((if best.1 < cr.1 then pure (cr.1, cr.2) else pure best :
              RealM ℝ Q (ℕ × Fin n)).eval (RealOp.honest inp)).1 = (cellSet m').card ∧
            ((if best.1 < cr.1 then pure (cr.1, cr.2) else pure best :
              RealM ℝ Q (ℕ × Fin n)).eval (RealOp.honest inp)).2 ∈ cellSet m')
      by_cases hgt : best.1 < cr.1
      · rw [ite_eq_left hgt, FreeM.eval_pure]
        obtain ⟨hm_vs, hm_in⟩ := hcnt.2 (by omega)
        have hmem_cell : cr.2 ∈ cellSet m := by
          rw [← hset_eq]; exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm_vs, hm_in⟩
        refine ⟨fun m' hm' ↦ ?_, fun _ ↦ ⟨m, by omega, hcr1, hmem_cell⟩⟩
        by_cases hmeq : m'.val = m.val
        · have : m' = m := Fin.ext hmeq; subst this; omega
        · exact (hle m' (by omega)).trans (by omega)
      · rw [ite_eq_right hgt, FreeM.eval_pure]
        refine ⟨fun m' hm' ↦ ?_, fun hpos ↦ ?_⟩
        · by_cases hmeq : m'.val = m.val
          · have : m' = m := Fin.ext hmeq; subst this; omega
          · exact hle m' (by omega)
        · obtain ⟨m0, hm0, heq0, hmem0⟩ := hex hpos
          exact ⟨m0, by omega, heq0, hmem0⟩)
  have heval : (findDensePivotM K CS.MU coordM defaultV loVec W vs).eval (RealOp.honest inp) =
      ((forFinM (Q := Q) (K ^ d) (0, defaultV)
        (densePivotStepM K coordM defaultV loVec cellW vs)).eval (RealOp.honest inp) |>.2,
       Rrad) := by
    simp [findDensePivotM, K, cellW, Rrad]
  rw [heval]
  refine ⟨rfl, hR_pos, fun hne ↦ ?_⟩
  let Bbox := vs.toFinset.filter fun v ↦
    ∀ a : Fin d, loVec[a.val] ≤ CS.equiv (b v).center a ∧
      CS.equiv (b v).center a ≤ hiVec[a.val]
  have hcov : Bbox ⊆ Finset.univ.biUnion cellSet := by
    intro v hv
    obtain ⟨hv_vs, hv_box⟩ := Finset.mem_filter.mp hv
    have hex_g : ∀ a : Fin d, ∃ g : Fin K,
        (g.val : ℝ) * cellW ≤ CS.equiv (b v).center a - loVec[a.val] ∧
        CS.equiv (b v).center a - loVec[a.val] ≤ ((g.val + 1 : ℕ) : ℝ) * cellW := by
      intro a
      obtain ⟨h1, h2⟩ := hv_box a
      have h3 := hlo_hi a
      have hKW : (K : ℝ) * cellW = W := mul_div_cancel₀ W hKpos.ne'
      exact exists_grid_slot hK1 (by linarith) (by linarith)
    choose g hg using hex_g
    obtain ⟨hm_lt, hm_dec⟩ := baseK_encode_decode hK1 d g
    refine Finset.mem_biUnion.mpr
      ⟨⟨∑ a : Fin d, (g a).val * K ^ a.val, hm_lt⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨hv_vs, fun a ↦ ?_⟩
    dsimp only
    rw [hm_dec a]
    obtain ⟨h1, h2⟩ := hg a
    exact ⟨by linarith, by linarith⟩
  set best := (forFinM (Q := Q) (K ^ d) (0, defaultV)
    (densePivotStepM K coordM defaultV loVec cellW vs)).eval (RealOp.honest inp)
  have hcard_box : Bbox.card ≤ K ^ d * best.1 := by
    calc
      Bbox.card ≤ (Finset.univ.biUnion cellSet).card := Finset.card_le_card hcov
      _ ≤ ∑ m : Fin (K ^ d), (cellSet m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m : Fin (K ^ d), best.1 := Finset.sum_le_sum fun m _ ↦ hinv.1 m m.isLt
      _ = K ^ d * best.1 := by simp
  have hbest_pos : 0 < best.1 := by
    have hbox' : vs.length ≤ 2 * Bbox.card := hbox_card
    have hB_pos : 0 < Bbox.card := by omega
    by_contra h0
    have hbe0 : best.1 = 0 := by omega
    rw [hbe0, mul_zero] at hcard_box
    omega
  obtain ⟨mStar, _, hmStar_card, hpiv_mem⟩ := hinv.2 hbest_pos
  have hpiv_vs : best.2 ∈ vs := List.mem_toFinset.mp (Finset.mem_filter.mp hpiv_mem).1
  have hsub_ball : cellSet mStar ⊆ vs.toFinset.filter fun v ↦
      dist (b v).center (b best.2).center ≤ Rrad := by
    intro v hv
    obtain ⟨hv_vs, hv_cell⟩ := Finset.mem_filter.mp hv
    have hp_cell := (Finset.mem_filter.mp hpiv_mem).2
    refine Finset.mem_filter.mpr ⟨hv_vs, ?_⟩
    rw [dist_eq_norm]
    refine CS.hUpper ((b v).center - (b best.2).center) cellW hcw.le fun a ↦ ?_
    rw [map_sub, Pi.sub_apply]
    obtain ⟨v1, v2⟩ := hv_cell a
    obtain ⟨p1, p2⟩ := hp_cell a
    have hdiff :
        ((((mStar.val / K ^ a.val) % K + 1 : ℕ) : ℝ) * cellW) -
          (((mStar.val / K ^ a.val) % K : ℕ) : ℝ) * cellW = cellW := by
      push_cast; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard_ball : best.1 ≤ (vs.toFinset.filter fun v ↦
      dist (b v).center (b best.2).center ≤ Rrad).card := by
    rw [hmStar_card]
    exact Finset.card_le_card hsub_ball
  refine ⟨hpiv_vs, ?_⟩
  have hbox' : vs.length ≤ 2 * Bbox.card := hbox_card
  have hmul : K ^ d * best.1 ≤ K ^ d * (vs.toFinset.filter fun v ↦
      dist (b v).center (b best.2).center ≤ Rrad).card := Nat.mul_le_mul_left _ hcard_ball
  dsimp only
  calc
    vs.length ≤ 2 * Bbox.card := hbox'
    _ ≤ 2 * (K ^ d * best.1) := Nat.mul_le_mul_left 2 hcard_box
    _ ≤ 2 * (K ^ d * (vs.toFinset.filter fun v ↦
        dist (b v).center (b best.2).center ≤ Rrad).card) := Nat.mul_le_mul_left 2 hmul
    _ = 2 * CS.gridK ^ d * (vs.toFinset.filter fun v ↦
        dist (b v).center (b best.2).center ≤ Rrad).card := by ring

theorem cost_findDensePivotM {n d Bc : ℕ} (K MU : ℕ)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (defaultV : Fin n) (loVec : Vector ℝ d) (W : ℝ) (vs : List (Fin n)) :
    (findDensePivotM K MU coordM defaultV loVec W vs).countQueries (RealOp.honest inp) ≤
      K ^ d * (d * 8 + vs.length * (d * (Bc + 3) + 1) + 2) + 4 := by
  unfold findDensePivotM
  simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, cost_rOfNat, eval_rOfNat,
    cost_rDiv, eval_rDiv, cost_rMul, add_zero]
  have hloop := cost_forFinM_le (Q := Q) inp (init := (0, defaultV))
    (f := densePivotStepM K coordM defaultV loVec (W / (K : ℝ)) vs)
    (B := d * 8 + vs.length * (d * (Bc + 3) + 1) + 1) fun m best ↦ by
      dsimp only [densePivotStepM]
      simp only [FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero]
      have h1 : (forFinM (Q := Q) d (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ))
          (subBoxBoundsStepM K m.val loVec (W / (K : ℝ)))).countQueries (RealOp.honest inp) ≤
          d * 8 := by
        refine cost_forFinM_le inp (B := 7) fun a acc ↦ ?_
        simp [subBoxBoundsStepM]
      set sb := (forFinM (Q := Q) d (Vector.replicate d (0 : ℝ), Vector.replicate d (0 : ℝ))
        (subBoxBoundsStepM K m.val loVec (W / (K : ℝ)))).eval (RealOp.honest inp)
      have h2 := cost_countSubBoxM inp hcB sb.1 sb.2 defaultV vs
      split_ifs <;> (simp only [FreeM.countQueries_pure, add_zero]; omega)
  have hmul : K ^ d * (d * 8 + vs.length * (d * (Bc + 3) + 1) + 1 + 1) =
      K ^ d * (d * 8 + vs.length * (d * (Bc + 3) + 1) + 2) := by ring
  omega

end Steps12Proofs

end Papers.arxiv_1607_02184
