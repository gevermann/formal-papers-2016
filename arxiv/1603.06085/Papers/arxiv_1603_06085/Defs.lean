module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zipeng Wang, Xianfeng Zhao, "Toeplitz
   operators on the weighted harmonic Bergman spaces", arXiv:1603.06085v1,
   https://arxiv.org/abs/1603.06085v1, DOI: https://doi.org/10.1215/17358787-2017-0049. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicSubmean
public import TauCeti.Analysis.Complex.Conformal.Poincare.Ball
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Bases

/-!
# Unit-Disc Geometry, Pseudohyperbolic Lattices, and Harmonic Subharmonicity (`arXiv:1603.06085v1`)

Shared unit-disc Euclidean, pseudohyperbolic, and Whitney balls, existence and disjointness of
pseudohyperbolic $\epsilon$-lattices, and Lemma 2.1 (Kuran subharmonic mean-value and Wirtinger
gradient bounds on Euclidean and pseudohyperbolic discs) for Zipeng Wang and Xianfeng Zhao,
*Toeplitz operators on the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), formalized
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

private lemma nnreal_pi_eq_ofReal : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
  rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl

private lemma inv_pi_mul_volume_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal Real.pi⁻¹ * volume (Metric.ball c r) = ENNReal.ofReal (r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, nnreal_pi_eq_ofReal,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1; field_simp [Real.pi_pos.ne']

/-- Upper bound `Complex.diskAreaMeasure (Metric.ball c r) ≤ ENNReal.ofReal (r ^ 2)`. -/
theorem diskAreaMeasure_ball_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Complex.diskAreaMeasure (Metric.ball c r) ≤ ENNReal.ofReal (r ^ 2) := by
  rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' isOpen_ball.measurableSet]
  exact (mul_le_mul_right (measure_mono inter_subset_left) _).trans_eq
    (inv_pi_mul_volume_ball c hr)

/-! ### 1. Unit-Disc Euclidean, Pseudohyperbolic, and Whitney Disks -/

/-- Unit-disc Euclidean intersection `B(a, r) = 𝔻 ∩ B_ℂ(a, r)`. -/
noncomputable def diskBall (a : ℂ) (r : ℝ) : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball a r

/-- Definitional expansion of `diskBall`. -/
theorem diskBall_def (a : ℂ) (r : ℝ) :
    diskBall a r = Metric.ball (0 : ℂ) 1 ∩ Metric.ball a r := by unfold diskBall; rfl

/-- Membership characterization for `diskBall`. -/
@[simp] theorem mem_diskBall_iff (a z : ℂ) (r : ℝ) :
    z ∈ diskBall a r ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ z ∈ Metric.ball a r :=
  diskBall_def a r ▸ Iff.rfl

/-- Every `diskBall a r` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem diskBall_subset_unitDisc (a : ℂ) (r : ℝ) :
    diskBall a r ⊆ Metric.ball (0 : ℂ) 1 := diskBall_def a r ▸ inter_subset_left

/-- `diskBall a r` is open in `ℂ`. -/
theorem isOpen_diskBall (a : ℂ) (r : ℝ) : IsOpen (diskBall a r) :=
  diskBall_def a r ▸ isOpen_ball.inter isOpen_ball

/-- `diskBall a r` is Borel measurable. -/
theorem measurableSet_diskBall (a : ℂ) (r : ℝ) : MeasurableSet (diskBall a r) :=
  (isOpen_diskBall a r).measurableSet

/-- When `‖a‖ + r ≤ 1`, `diskBall a r = Metric.ball a r`. -/
theorem diskBall_eq_ball_of_subset {a : ℂ} {r : ℝ} (h : ‖a‖ + r ≤ 1) :
    diskBall a r = Metric.ball a r :=
  diskBall_def a r ▸ inter_eq_right.mpr fun z hz ↦ mem_ball_zero_iff.mpr <| by
    have := norm_add_le (z - a) a; rw [sub_add_cancel] at this; linarith [mem_ball_iff_norm.mp hz]

/-- Exact normalized area of `Metric.ball a r` when `Metric.ball a r ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem diskAreaMeasure_ball_of_subset {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.ball a r ⊆ Metric.ball (0 : ℂ) 1) :
    Complex.diskAreaMeasure (Metric.ball a r) = ENNReal.ofReal (r ^ 2) := by
  rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_self_of_subset_left hsub]
  exact inv_pi_mul_volume_ball a hr

/-- Every `diskBall a r` with `a ∈ 𝔻`, `0 < r ≤ 1` contains a Euclidean ball of radius `r / 2`. -/
theorem exists_ball_half_subset_diskBall {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : ∃ c : ℂ, Metric.ball c (r / 2) ⊆ diskBall a r := by
  rw [mem_ball_zero_iff] at ha
  have tri {x y : ℂ} (hy : r / 2 + ‖y‖ ≤ 1) (hx : x ∈ Metric.ball y (r / 2)) : ‖x‖ < 1 := by
    have := norm_add_le (x - y) y; rw [sub_add_cancel] at this; linarith [mem_ball_iff_norm.mp hx]
  by_cases hle : ‖a‖ ≤ 1 - r / 2
  · exact ⟨a, fun z hz ↦ (mem_diskBall_iff a z r).mpr ⟨mem_ball_zero_iff.mpr (tri (by linarith) hz),
      mem_ball_iff_norm.mpr (by linarith [mem_ball_iff_norm.mp hz])⟩⟩
  · push Not at hle; have ha_pos : 0 < ‖a‖ := by linarith
    set c : ℂ := (((‖a‖ - r / 2) / ‖a‖ : ℝ) : ℂ) * a
    have hcn : ‖c‖ = ‖a‖ - r / 2 := by
      dsimp [c]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by linarith) ha_pos.le)]; field_simp [ha_pos.ne']
    have hca : ‖c - a‖ = r / 2 := by
      rw [show c - a = ((-(r / 2) / ‖a‖ : ℝ) : ℂ) * a by
          dsimp [c]; push_cast; field_simp [ha_pos.ne']; ring,
        norm_mul, Complex.norm_real, norm_div, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg ha_pos.le]; field_simp [ha_pos.ne']
    exact ⟨c, fun z hz ↦ (mem_diskBall_iff a z r).mpr
      ⟨mem_ball_zero_iff.mpr (tri (by linarith) hz), mem_ball_iff_norm.mpr <| by
        have := norm_add_le (z - c) (c - a); rw [sub_add_sub_cancel] at this
        linarith [mem_ball_iff_norm.mp hz]⟩⟩

/-- Lower bound `r ^ 2 / 4 ≤ diskAreaMeasure.real (diskBall a r)` for `a ∈ 𝔻`, `0 < r ≤ 1`. -/
theorem quarter_sq_le_diskAreaMeasure_real_diskBall {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 / 4 ≤ Complex.diskAreaMeasure.real (diskBall a r) := by
  obtain ⟨c, hsub⟩ := exists_ball_half_subset_diskBall ha hr0 hr1
  have hreal :=
    ENNReal.toReal_mono (measure_lt_top Complex.diskAreaMeasure _).ne (measure_mono hsub)
  rw [diskAreaMeasure_ball_of_subset (by positivity) (hsub.trans (diskBall_subset_unitDisc a r)),
    ENNReal.toReal_ofReal (sq_nonneg _), ← Measure.real_def] at hreal
  linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]

/-- Lower bound `(1 / 16) * r ^ 2 ≤ diskAreaMeasure.real (diskBall a r)` for `a ∈ 𝔻`,
`r ∈ (0, 1)`. -/
theorem sixteenth_sq_le_diskAreaMeasure_real_diskBall {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 / 16 : ℝ) * r ^ 2 ≤ Complex.diskAreaMeasure.real (diskBall a r) := by
  linarith [quarter_sq_le_diskAreaMeasure_real_diskBall ha hr0 hr1.le, sq_nonneg r]

/-- Positivity of `Complex.diskAreaMeasure (diskBall a r)` for `a ∈ 𝔻` and `r > 0`. -/
theorem diskAreaMeasure_diskBall_pos {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) : 0 < Complex.diskAreaMeasure (diskBall a r) := by
  set r' := min r 1; have hr'0 : 0 < r' := lt_min hr0 zero_lt_one
  have hq : 0 < Complex.diskAreaMeasure.real (diskBall a r') := by
    linarith [quarter_sq_le_diskAreaMeasure_real_diskBall ha hr'0 (min_le_right _ _),
      show 0 < r' ^ 2 / 4 by positivity]
  exact (ENNReal.toReal_pos_iff.mp (Measure.real_def _ _ ▸ hq)).1.trans_le <|
    measure_mono fun z hz ↦ (mem_diskBall_iff a z r).mpr ⟨((mem_diskBall_iff a z r').mp hz).1,
      (Metric.ball_subset_ball (min_le_left _ _)) ((mem_diskBall_iff a z r').mp hz).2⟩

/-- Finiteness of `Complex.diskAreaMeasure (diskBall a r)`. -/
theorem diskAreaMeasure_diskBall_lt_top (a : ℂ) (r : ℝ) :
    Complex.diskAreaMeasure (diskBall a r) < ∞ := measure_lt_top Complex.diskAreaMeasure _

/-- Pseudohyperbolic disc `D(a, r) = {z ∈ 𝔻 : ρ(z, a) < r}`. -/
noncomputable def pseudoDisk (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr z a < r}

/-- Definitional expansion of `pseudoDisk`. -/
theorem pseudoDisk_def (a : ℂ) (r : ℝ) :
    pseudoDisk a r = {z ∈ Metric.ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr z a < r} := by
  unfold pseudoDisk; rfl

/-- Membership characterization for `pseudoDisk`. -/
@[simp] theorem mem_pseudoDisk_iff (a z : ℂ) (r : ℝ) :
    z ∈ pseudoDisk a r ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ TauCeti.pseudoHyperbolicExpr z a < r :=
  pseudoDisk_def a r ▸ Iff.rfl

/-- Symmetry `z ∈ pseudoDisk a r ↔ a ∈ pseudoDisk z r` for `z, a ∈ 𝔻`. -/
theorem mem_pseudoDisk_comm {z a : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (r : ℝ) : z ∈ pseudoDisk a r ↔ a ∈ pseudoDisk z r := by
  simp only [mem_pseudoDisk_iff, hz, ha, true_and, TauCeti.pseudoHyperbolicExpr_comm z a]

/-- Every `pseudoDisk a r` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem pseudoDisk_subset_unitDisc (a : ℂ) (r : ℝ) :
    pseudoDisk a r ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ ((mem_pseudoDisk_iff a _ r).mp hz).1

/-- For `a ∈ 𝔻`, `0 ≤ r ≤ 1`, `pseudoDisk a r` equals a Euclidean disc. -/
theorem pseudoDisk_eq_ball {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    pseudoDisk a r =
      Metric.ball (TauCeti.pseudoHyperbolicCenter a r) (TauCeti.pseudoHyperbolicRadius a r) :=
  pseudoDisk_def a r ▸ TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball (mem_ball_zero_iff.mp ha)
    (TauCeti.one_sub_sq_mul_sq_norm_pos (mem_ball_zero_iff.mp ha) (by linarith) hr1) hr1

/-- Every `pseudoDisk a r` is open in `ℂ` when `a ∈ 𝔻`. -/
theorem isOpen_pseudoDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (r : ℝ) :
    IsOpen (pseudoDisk a r) := by
  by_cases hr0 : r ≤ 0
  · convert isOpen_empty; ext z; simp only [mem_pseudoDisk_iff, mem_empty_iff_false, iff_false,
      not_and]; exact fun _ ↦ not_lt.mpr (hr0.trans (TauCeti.pseudoHyperbolicExpr_nonneg z a))
  · by_cases hr1 : r ≤ 1
    · rw [pseudoDisk_eq_ball ha (not_le.mp hr0).le hr1]; exact isOpen_ball
    · convert isOpen_ball (x := (0 : ℂ)) (ε := 1); ext z
      exact ⟨fun h ↦ ((mem_pseudoDisk_iff _ _ _).mp h).1, fun hz ↦ (mem_pseudoDisk_iff _ _ _).mpr
        ⟨hz, (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz ha).trans (not_le.mp hr1)⟩⟩

/-- Every `pseudoDisk a r` is Borel measurable. -/
theorem measurableSet_pseudoDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (r : ℝ) :
    MeasurableSet (pseudoDisk a r) := (isOpen_pseudoDisk ha r).measurableSet

/-- `a ∈ pseudoDisk a r` whenever `a ∈ 𝔻` and `0 < r`. -/
theorem self_mem_pseudoDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    a ∈ pseudoDisk a r :=
  (mem_pseudoDisk_iff a a r).mpr ⟨ha, by simpa [TauCeti.pseudoHyperbolicExpr_self] using hr⟩

/-- Monotonicity of `pseudoDisk a r` in `r`. -/
theorem pseudoDisk_mono (a : ℂ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    pseudoDisk a r₁ ⊆ pseudoDisk a r₂ := fun _ hz ↦
  let ⟨hz1, hz2⟩ := (mem_pseudoDisk_iff a _ r₁).mp hz
  (mem_pseudoDisk_iff a _ r₂).mpr ⟨hz1, hz2.trans_le h⟩

/-- Triangle inclusion: `ξ ∈ pseudoDisk z r → pseudoDisk z r ⊆ pseudoDisk ξ (2 * r)`. -/
theorem pseudoDisk_subset_pseudoDisk_of_mem {z ξ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hξ : ξ ∈ pseudoDisk z r) : pseudoDisk z r ⊆ pseudoDisk ξ (2 * r) := fun w hw ↦ by
  rw [mem_pseudoDisk_iff] at hξ hw ⊢
  have := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hw.1)
    (mem_ball_zero_iff.mp hξ.1) (mem_ball_zero_iff.mp hz)
  have := TauCeti.pseudoHyperbolicExpr_comm z ξ; exact ⟨hw.1, by linarith [hw.2, hξ.2]⟩

/-- Symmetric triangle inclusion: `ξ ∈ pseudoDisk z r → pseudoDisk ξ r ⊆ pseudoDisk z (2 * r)`. -/
theorem pseudoDisk_mem_subset_two_mul {z ξ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hξ : ξ ∈ pseudoDisk z r) : pseudoDisk ξ r ⊆ pseudoDisk z (2 * r) :=
  let h1 := ((mem_pseudoDisk_iff z ξ r).mp hξ).1
  pseudoDisk_subset_pseudoDisk_of_mem h1 ((mem_pseudoDisk_comm hz h1 r).mpr hξ)

/-- Exact normalized area formula for `pseudoDisk a r`. -/
theorem diskAreaMeasure_pseudoDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Complex.diskAreaMeasure (pseudoDisk a r) =
      ENNReal.ofReal ((TauCeti.pseudoHyperbolicRadius a r) ^ 2) := by
  rw [pseudoDisk_eq_ball ha hr0 hr1]; have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  exact diskAreaMeasure_ball_of_subset (TauCeti.pseudoHyperbolicRadius_nonneg ha'
      (TauCeti.one_sub_sq_mul_sq_norm_pos ha' (by linarith) hr1) hr0)
    (TauCeti.ball_pseudoHyperbolicCenter_subset_ball ha' hr0 hr1)

/-- Explicit closed form for `diskAreaMeasure (pseudoDisk a r)` in terms of `‖a‖` and `r`. -/
theorem diskAreaMeasure_pseudoDisk_explicit {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Complex.diskAreaMeasure (pseudoDisk a r) =
      ENNReal.ofReal (((1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) * r) ^ 2) := by
  rw [diskAreaMeasure_pseudoDisk ha hr0 hr1, TauCeti.pseudoHyperbolicRadius_def]; congr 1; ring

/-- Positivity of `Complex.diskAreaMeasure (pseudoDisk a r)` for `a ∈ 𝔻` and `0 < r`. -/
theorem diskAreaMeasure_pseudoDisk_pos {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) : 0 < Complex.diskAreaMeasure (pseudoDisk a r) := by
  set r' := min r 1; have hr'0 : 0 < r' := lt_min hr0 zero_lt_one
  have ha' := mem_ball_zero_iff.mp ha
  refine (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (TauCeti.pseudoHyperbolicRadius_pos ha'
    (TauCeti.one_sub_sq_mul_sq_norm_pos ha' (by linarith) (min_le_right _ _)) hr'0))).trans_le ?_
  rw [← diskAreaMeasure_pseudoDisk ha hr'0.le (min_le_right _ _)]
  exact measure_mono (pseudoDisk_mono a (min_le_left _ _))

/-- Closure of `pseudoDisk a r` stays inside `Metric.ball (0 : ℂ) 1` for `a ∈ 𝔻`, `0 ≤ r < 1`. -/
theorem closedBall_pseudoHyperbolicCenter_subset_unitDisc {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Metric.closedBall (TauCeti.pseudoHyperbolicCenter a r)
      (TauCeti.pseudoHyperbolicRadius a r) ⊆ Metric.ball (0 : ℂ) 1 :=
  TauCeti.closedBall_pseudoHyperbolicCenter_subset_ball (mem_ball_zero_iff.mp ha) hr0 hr1

/-- Whitney sub-disc `S(a, r) = {z ∈ 𝔻 : |z - a| < r (1 - |a|)}`. -/
noncomputable def whitneyDisk (a : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) 1 ∩ Metric.ball a (r * (1 - ‖a‖))

/-- Definitional expansion of `whitneyDisk`. -/
theorem whitneyDisk_def (a : ℂ) (r : ℝ) :
    whitneyDisk a r = Metric.ball (0 : ℂ) 1 ∩ Metric.ball a (r * (1 - ‖a‖)) := by
  unfold whitneyDisk; rfl

/-- Membership characterization for `whitneyDisk`. -/
@[simp] theorem mem_whitneyDisk_iff (a z : ℂ) (r : ℝ) :
    z ∈ whitneyDisk a r ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ z ∈ Metric.ball a (r * (1 - ‖a‖)) :=
  whitneyDisk_def a r ▸ Iff.rfl

/-- Every `whitneyDisk a r` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem whitneyDisk_subset_unitDisc (a : ℂ) (r : ℝ) :
    whitneyDisk a r ⊆ Metric.ball (0 : ℂ) 1 := whitneyDisk_def a r ▸ inter_subset_left

/-- When `a ∈ 𝔻` and `r ≤ 1`, `whitneyDisk a r = Metric.ball a (r * (1 - ‖a‖))`. -/
theorem whitneyDisk_eq_ball {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr1 : r ≤ 1) :
    whitneyDisk a r = Metric.ball a (r * (1 - ‖a‖)) :=
  (whitneyDisk_def a r ▸ diskBall_def a (r * (1 - ‖a‖)) ▸
    diskBall_eq_ball_of_subset (by nlinarith [sub_pos.mpr (mem_ball_zero_iff.mp ha)]))

/-- `whitneyDisk a r` is open in `ℂ`. -/
theorem isOpen_whitneyDisk (a : ℂ) (r : ℝ) : IsOpen (whitneyDisk a r) :=
  whitneyDisk_def a r ▸ isOpen_ball.inter isOpen_ball

/-- `whitneyDisk a r` is Borel measurable. -/
theorem measurableSet_whitneyDisk (a : ℂ) (r : ℝ) : MeasurableSet (whitneyDisk a r) :=
  (isOpen_whitneyDisk a r).measurableSet

/-- `whitneyDisk a r ⊆ pseudoDisk a r` for `a ∈ 𝔻` and `0 < r ≤ 1`. -/
theorem whitneyDisk_subset_pseudoDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) : whitneyDisk a r ⊆ pseudoDisk a r := fun z hz ↦ by
  rw [mem_whitneyDisk_iff] at hz; rw [mem_pseudoDisk_iff]; refine ⟨hz.1, ?_⟩
  have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z)
  have h2 : ‖starRingEnd ℂ a * z‖ ≤ ‖a‖ := by
    rw [norm_mul, RingHomIsometric.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg a) (mem_ball_zero_iff.mp hz.1).le
  have hden : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by simp only [norm_one] at h1; linarith
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    div_lt_iff₀ (lt_of_lt_of_le (sub_pos.mpr (mem_ball_zero_iff.mp ha)) hden)]
  exact (mem_ball_iff_norm.mp hz.2).trans_le (mul_le_mul_of_nonneg_left hden hr0.le)

/-- Exact normalized area formula for `whitneyDisk a r` when `a ∈ 𝔻` and `0 ≤ r ≤ 1`. -/
theorem diskAreaMeasure_whitneyDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Complex.diskAreaMeasure (whitneyDisk a r) = ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2) := by
  rw [whitneyDisk_eq_ball ha hr1, diskAreaMeasure_ball_of_subset
    (mul_nonneg hr0 (sub_nonneg.mpr (mem_ball_zero_iff.mp ha).le))
    (whitneyDisk_eq_ball ha hr1 ▸ whitneyDisk_subset_unitDisc a r)]; congr 1; ring

/-- Positivity of `Complex.diskAreaMeasure (whitneyDisk a r)` for `a ∈ 𝔻` and `0 < r`. -/
theorem diskAreaMeasure_whitneyDisk_pos {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) : 0 < Complex.diskAreaMeasure (whitneyDisk a r) := by
  rw [show whitneyDisk a r = diskBall a (r * (1 - ‖a‖)) by rw [whitneyDisk_def, diskBall_def]]
  exact diskAreaMeasure_diskBall_pos ha (mul_pos hr0 (sub_pos.mpr (mem_ball_zero_iff.mp ha)))

/-! ### 2. Pseudohyperbolic $\epsilon$-Lattices -/

/-- A sequence `a : ℕ → ℂ` in `𝔻` is an `ε`-lattice if `𝔻 ⊆ ⋃ n, D(a n, ε)` and
`ρ(a n, a m) ≥ ε / 2` for `n ≠ m`. -/
def IsPseudoLattice (ε : ℝ) (a : ℕ → ℂ) : Prop :=
  (∀ n, a n ∈ Metric.ball (0 : ℂ) 1) ∧ (Metric.ball (0 : ℂ) 1 ⊆ ⋃ n, pseudoDisk (a n) ε) ∧
    Pairwise (fun n m ↦ ε / 2 ≤ TauCeti.pseudoHyperbolicExpr (a n) (a m))

/-- Definitional expansion of `IsPseudoLattice`. -/
theorem isPseudoLattice_def (ε : ℝ) (a : ℕ → ℂ) :
    IsPseudoLattice ε a = ((∀ n, a n ∈ Metric.ball (0 : ℂ) 1) ∧
      (Metric.ball (0 : ℂ) 1 ⊆ ⋃ n, pseudoDisk (a n) ε) ∧
      Pairwise (fun n m ↦ ε / 2 ≤ TauCeti.pseudoHyperbolicExpr (a n) (a m))) := by
  unfold IsPseudoLattice; rfl

/-- Equivalent characterization of `IsPseudoLattice`. -/
@[simp] theorem isPseudoLattice_iff (ε : ℝ) (a : ℕ → ℂ) :
    IsPseudoLattice ε a ↔ (∀ n, a n ∈ Metric.ball (0 : ℂ) 1) ∧
      (Metric.ball (0 : ℂ) 1 ⊆ ⋃ n, pseudoDisk (a n) ε) ∧
      Pairwise (fun n m ↦ ε / 2 ≤ TauCeti.pseudoHyperbolicExpr (a n) (a m)) :=
  (isPseudoLattice_def ε a).to_iff

private lemma pseudoDisk_quarter_disjoint {ε : ℝ} {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hsep : ε / 2 ≤ TauCeti.pseudoHyperbolicExpr z w) :
    Disjoint (pseudoDisk z (ε / 4)) (pseudoDisk w (ε / 4)) := by
  rw [disjoint_iff_inter_eq_empty]; ext x
  simp only [mem_inter_iff, mem_pseudoDisk_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hx, hz_lt⟩ _ hw_lt
  have := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hz)
    (mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp hx)
  have := TauCeti.pseudoHyperbolicExpr_comm z x
  have := TauCeti.pseudoHyperbolicExpr_comm w x; linarith

/-- The quarter-radius pseudohyperbolic discs `D(a n, ε / 4)` of an `ε`-lattice are pairwise
disjoint. -/
theorem IsPseudoLattice.pairwise_disjoint_quarter {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1)
    {a : ℕ → ℂ} (ha : IsPseudoLattice ε a) :
    Pairwise (Function.onFun Disjoint fun n ↦ pseudoDisk (a n) (ε / 4)) := by
  rw [isPseudoLattice_iff] at ha
  exact fun _ _ hnm ↦ pseudoDisk_quarter_disjoint (ha.1 _) (ha.1 _) (ha.2.2 hnm)

/-- Existence of a pseudohyperbolic `ε`-lattice for every `ε ∈ (0, 1)`. -/
theorem exists_isPseudoLattice {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ a : ℕ → ℂ, IsPseudoLattice ε a := by
  classical
  set ℱ : Set (Set ℂ) := {S : Set ℂ | S ⊆ Metric.ball (0 : ℂ) 1 ∧
      S.Pairwise fun z w ↦ ε / 2 ≤ TauCeti.pseudoHyperbolicExpr z w}
  obtain ⟨S, _, hSmax⟩ := zorn_subset_nonempty ℱ (fun c hc hch _ ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1, fun z hz w hw hzw ↦ by
      rcases mem_sUnion.mp hz with ⟨s₁, hs₁, h1⟩; rcases mem_sUnion.mp hw with ⟨s₂, hs₂, h2⟩
      rcases hch.total hs₁ hs₂ with hs | hs
      · exact (hc hs₂).2 (hs h1) h2 hzw
      · exact (hc hs₁).2 h1 (hs h2) hzw⟩, fun _ hs ↦ subset_sUnion_of_mem hs⟩)
    {(0 : ℂ)} ⟨singleton_subset_iff.mpr (by simp), pairwise_singleton _ _⟩
  have hS_mem : S ∈ ℱ := hSmax.prop
  have hS_cov : Metric.ball (0 : ℂ) 1 ⊆ ⋃ z ∈ S, pseudoDisk z ε := fun w hw ↦ by
    by_contra hnot; simp only [mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have hS' : insert w S ∈ ℱ := ⟨insert_subset_iff.mpr ⟨hw, hS_mem.1⟩,
      hS_mem.2.insert fun z hz _ ↦ by
        have := not_lt.mp fun h ↦ hnot z hz ((mem_pseudoDisk_iff z w ε).mpr ⟨hw, h⟩)
        have := TauCeti.pseudoHyperbolicExpr_comm z w; exact ⟨by linarith, by linarith⟩⟩
    exact hnot w ((hSmax.eq_of_subset hS' (subset_insert w S)).symm.subset (mem_insert w S))
      (self_mem_pseudoDisk hw hε0)
  have hS_inf : S.Infinite := fun hfin ↦ by
    have hclosed : IsClosed (Metric.ball (0 : ℂ) 1) :=
      (Subset.antisymm (iUnion₂_subset fun z hz ↦
          closedBall_pseudoHyperbolicCenter_subset_unitDisc (hS_mem.1 hz) hε0.le hε1)
        (hS_cov.trans (iUnion₂_mono fun z hz ↦
          pseudoDisk_eq_ball (hS_mem.1 hz) hε0.le hε1.le ▸ Metric.ball_subset_closedBall))) ▸
        (hfin.isCompact_biUnion fun z _ ↦ isCompact_closedBall
          (TauCeti.pseudoHyperbolicCenter z ε) (TauCeti.pseudoHyperbolicRadius z ε)).isClosed
    have hmem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← hclosed.closure_eq, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_one]
    rw [mem_ball_zero_iff, norm_one] at hmem; exact lt_irrefl 1 hmem
  have hS_cnt : S.Countable := by
    have : TopologicalSpace.SeparableSpace ℂ :=
      TopologicalSpace.SecondCountableTopology.to_separableSpace
    exact Set.countable_coe_iff.mp <| Pairwise.countable_of_isOpen_disjoint
      (ι := S) (s := fun z : S ↦ pseudoDisk z.1 (ε / 4))
      (fun z w hzw ↦ pseudoDisk_quarter_disjoint (hS_mem.1 z.2) (hS_mem.1 w.2)
        (hS_mem.2 z.2 w.2 (Subtype.coe_ne_coe.mpr hzw)))
      (fun z ↦ isOpen_pseudoDisk (hS_mem.1 z.2) (ε / 4))
      (fun z ↦ ⟨z.1, self_mem_pseudoDisk (hS_mem.1 z.2) (by positivity)⟩)
  have hcnt : Countable S := hS_cnt.to_subtype; have hinf : Infinite S := hS_inf.to_subtype
  let _ : Encodable S := Encodable.ofCountable S
  let _ : Denumerable S := Denumerable.ofEncodableOfInfinite S
  let e : ℕ ≃ S := (Denumerable.eqv S).symm
  refine ⟨fun n ↦ (e n).1, (isPseudoLattice_iff ε _).mpr ⟨fun n ↦ hS_mem.1 (e n).2, fun z hz ↦ ?_,
    fun n m hnm ↦ hS_mem.2 (e n).2 (e m).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hnm))⟩⟩
  obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS_cov hz)
  exact mem_iUnion.mpr ⟨e.symm ⟨w, hwS⟩, by simpa using hzw⟩

/-! ### 3. Subharmonic Mean-Value and Wirtinger Gradient Bounds -/

/-- **Lemma 2.1 (Euclidean ball, $0 < p < \infty$)**. -/
theorem exists_harmonic_submean_ball {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {a : ℂ} {r : ℝ}, 0 < r → Metric.ball a r ⊆ Metric.ball (0 : ℂ) 1 →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (diskBall a r) Complex.diskAreaMeasure →
      ‖f a‖ ^ p ≤ (C / Complex.diskAreaMeasure.real (diskBall a r)) *
        ∫ z in diskBall a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure := by
  obtain ⟨C, hC, hsub⟩ := Complex.exists_harmonic_submean_diskAreaMeasure_const p hp
  refine ⟨C, hC, fun {f} hf {a} {r} hr hsub_disc hint ↦ ?_⟩
  have hdb : diskBall a r = Metric.ball a r := diskBall_def a r ▸ inter_eq_right.mpr hsub_disc
  rw [hdb] at hint ⊢
  simpa only [div_eq_mul_inv] using hsub f a r hr hsub_disc (hf.mono hsub_disc) hint

/-- **Lemma 2.1 (Euclidean ball, $p \ge 1$, sharp $C = 1$)**. -/
theorem harmonic_submean_ball_of_one_le {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hsub_disc : Metric.ball a r ⊆ Metric.ball (0 : ℂ) 1)
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (diskBall a r) Complex.diskAreaMeasure) :
    ‖f a‖ ^ p ≤ (Complex.diskAreaMeasure.real (diskBall a r))⁻¹ *
      ∫ z in diskBall a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure := by
  have hdb : diskBall a r = Metric.ball a r := diskBall_def a r ▸ inter_eq_right.mpr hsub_disc
  rw [hdb] at hint ⊢
  exact Complex.norm_rpow_le_ball_diskAreaMeasure_of_harmonicOnNhd hp hr hsub_disc
    (hf.mono hsub_disc) hint

private lemma pseudoDisk_submean_setup {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let R := TauCeti.pseudoHyperbolicRadius a r; let ρ := (1 - r) * R
    0 < R ∧ 0 < ρ ∧ Metric.ball a ρ ⊆ pseudoDisk a r ∧
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (pseudoDisk a r) Complex.diskAreaMeasure ∧
      Complex.diskAreaMeasure.real (Metric.ball a ρ) = ρ ^ 2 ∧
      Complex.diskAreaMeasure.real (pseudoDisk a r) = R ^ 2 := by
  set c := TauCeti.pseudoHyperbolicCenter a r; set R := TauCeti.pseudoHyperbolicRadius a r
  set ρ := (1 - r) * R; have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hD := TauCeti.one_sub_sq_mul_sq_norm_pos ha' (by linarith) hr1.le
  have hR : 0 < R := TauCeti.pseudoHyperbolicRadius_pos ha' hD hr0
  have hρ : 0 < ρ := mul_pos (sub_pos.mpr hr1) hR
  have hball : Metric.ball a ρ ⊆ pseudoDisk a r := fun z hz ↦ by
    rw [pseudoDisk_eq_ball ha hr0.le hr1.le, mem_ball_iff_norm]
    have hca : ‖a - c‖ = r * ‖a‖ * R := by
      have hac : a - c = ((1 - (1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) : ℂ) * a := by
        dsimp [c]; rw [TauCeti.pseudoHyperbolicCenter_def, Complex.real_smul]; push_cast; ring
      rw [hac, show 1 - (1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) =
          r ^ 2 * (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) by field_simp [hD.ne']; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg r)
          (by nlinarith [norm_nonneg a])) hD.le),
        show R = r * (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) from
          TauCeti.pseudoHyperbolicRadius_def a r]; ring
    have := show ‖z - c‖ ≤ ‖z - a‖ + ‖a - c‖ by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - a) (a - c)
    have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le ha'.le) hR.le
    linarith [mem_ball_iff_norm.mp hz]
  have hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (pseudoDisk a r) Complex.diskAreaMeasure :=
    (((hf.continuousOn.mono
        (closedBall_pseudoHyperbolicCenter_subset_unitDisc ha hr0.le hr1)).norm.rpow_const
      fun _ _ ↦ Or.inr hp.le).integrableOn_compact (isCompact_closedBall c R)).mono_set
      ((pseudoDisk_eq_ball ha hr0.le hr1.le).symm ▸ Metric.ball_subset_closedBall)
  exact ⟨hR, hρ, hball, hint,
    by rw [Measure.real_def, diskAreaMeasure_ball_of_subset hρ.le
        (hball.trans (pseudoDisk_subset_unitDisc a r)), ENNReal.toReal_ofReal (sq_nonneg ρ)],
    by rw [Measure.real_def, diskAreaMeasure_pseudoDisk ha hr0.le hr1.le,
        ENNReal.toReal_ofReal (sq_nonneg R)]⟩

/-- **Lemma 2.1 (Pseudohyperbolic disc, $0 < p < \infty$)**. -/
theorem exists_harmonic_submean_pseudoDisk {p : ℝ} (hp : 0 < p) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {a : ℂ}, a ∈ Metric.ball (0 : ℂ) 1 → ∀ {r : ℝ}, 0 < r → r < 1 →
      ‖f a‖ ^ p ≤ C₁ / (1 - r) ^ 2 * (Complex.diskAreaMeasure.real (pseudoDisk a r))⁻¹ *
        ∫ z in pseudoDisk a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure := by
  obtain ⟨C, hC, hsub⟩ := Complex.exists_harmonic_submean_diskAreaMeasure_const p hp
  refine ⟨C, hC, fun {f} hf {a} ha {r} hr0 hr1 ↦ ?_⟩
  rcases pseudoDisk_submean_setup hp hf ha hr0 hr1 with ⟨_, hρ, hball, hint, harea_b, harea_p⟩
  set ρ := (1 - r) * TauCeti.pseudoHyperbolicRadius a r
  have hdisc := hball.trans (pseudoDisk_subset_unitDisc a r)
  have hmono := setIntegral_mono_set hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hball)
  calc ‖f a‖ ^ p
    _ ≤ C * (Complex.diskAreaMeasure.real (Metric.ball a ρ))⁻¹ *
          ∫ z in Metric.ball a ρ, ‖f z‖ ^ p ∂Complex.diskAreaMeasure :=
        hsub f a ρ hρ hdisc (hf.mono hdisc) (hint.mono_set hball)
    _ ≤ C * (Complex.diskAreaMeasure.real (Metric.ball a ρ))⁻¹ *
          ∫ z in pseudoDisk a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hC.le (inv_nonneg.mpr ENNReal.toReal_nonneg))
    _ = C / (1 - r) ^ 2 * (Complex.diskAreaMeasure.real (pseudoDisk a r))⁻¹ *
          ∫ z in pseudoDisk a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure := by
        rw [harea_b, harea_p]; dsimp [ρ]; rw [mul_pow, mul_inv, div_eq_mul_inv]; ring

/-- **Lemma 2.1 (Wirtinger gradient on pseudohyperbolic disc, $0 < p < \infty$)**. -/
theorem exists_planarWirtingerDeriv_submean_pseudoDisk {p : ℝ} (hp : 0 < p) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {a : ℂ}, a ∈ Metric.ball (0 : ℂ) 1 → ∀ {r : ℝ}, 0 < r → r < 1 →
      ‖Complex.planarWirtingerDeriv f a‖ ^ p ≤ C₂ / (1 - r) ^ (2 + p) *
        ((Complex.diskAreaMeasure.real (pseudoDisk a r)) ^ ((p + 2) / 2))⁻¹ *
        ∫ z in pseudoDisk a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure := by
  obtain ⟨C, hC, hsub⟩ := Complex.exists_planarWirtingerDeriv_submean_diskAreaMeasure_const p hp
  refine ⟨C, hC, fun {f} hf {a} ha {r} hr0 hr1 ↦ ?_⟩
  rcases pseudoDisk_submean_setup hp hf ha hr0 hr1 with ⟨hR, hρ, hball, hint, harea_b, harea_p⟩
  set R := TauCeti.pseudoHyperbolicRadius a r; set ρ := (1 - r) * R
  have hdisc := hball.trans (pseudoDisk_subset_unitDisc a r)
  have hmono := setIntegral_mono_set hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hball)
  have hpre : ρ ^ (-p) * (Complex.diskAreaMeasure.real (Metric.ball a ρ))⁻¹ =
      ((1 - r) ^ (2 + p))⁻¹ *
        ((Complex.diskAreaMeasure.real (pseudoDisk a r)) ^ ((p + 2) / 2))⁻¹ := by
    rw [harea_b, harea_p, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
      show (2 : ℕ) * ((p + 2) / 2) = p + 2 by norm_num; ring,
      ← Real.rpow_natCast ρ 2, ← Real.rpow_neg hρ.le, Nat.cast_ofNat, ← Real.rpow_add hρ,
      show -p + (-2 : ℝ) = -(p + 2) by ring, Real.rpow_neg hρ.le,
      Real.mul_rpow (sub_pos.mpr hr1).le hR.le, mul_inv, add_comm p 2]
  calc ‖Complex.planarWirtingerDeriv f a‖ ^ p
    _ ≤ C * ρ ^ (-p) * (Complex.diskAreaMeasure.real (Metric.ball a ρ))⁻¹ *
          ∫ z in Metric.ball a ρ, ‖f z‖ ^ p ∂Complex.diskAreaMeasure :=
        hsub f a ρ hρ hdisc (hf.mono hdisc) (hint.mono_set hball)
    _ ≤ C * ρ ^ (-p) * (Complex.diskAreaMeasure.real (Metric.ball a ρ))⁻¹ *
          ∫ z in pseudoDisk a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg
          (mul_nonneg hC.le (Real.rpow_nonneg hρ.le _)) (inv_nonneg.mpr ENNReal.toReal_nonneg))
    _ = C / (1 - r) ^ (2 + p) *
          ((Complex.diskAreaMeasure.real (pseudoDisk a r)) ^ ((p + 2) / 2))⁻¹ *
          ∫ z in pseudoDisk a r, ‖f z‖ ^ p ∂Complex.diskAreaMeasure := by
        rw [mul_assoc C, hpre, div_eq_mul_inv]; ring

end Papers.arxiv_1603_06085
