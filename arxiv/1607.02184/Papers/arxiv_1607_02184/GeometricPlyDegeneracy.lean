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

public import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1607_02184.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Ply Neighborhood Systems, Kissing Numbers, Degeneracy, and Convex Distance Functions

Formalizes Sections 6.3–6.4 (`main.tex:443-508`) of David Eppstein, *"Maximizing the Sum of Radii
of Disjoint Balls or Disks"* (`arXiv:1607.02184`), covering:

* Nearest-neighbor balls form a `1`-neighborhood system (`main.tex:451`).
* Equivalence between convex distance functions of centrally symmetric convex bodies and norms on
  finite-dimensional real vector spaces (`main.tex:497`).
* Universal kissing-number bound `2 ≤ τ(E) ≤ 3^d - 1` for every nontrivial `d`-dimensional real
  normed space `E` via Haar-measure volume packing (`MeasureTheory.Measure.addHaar_ball`).
* **Lemmas 20 & 25** (`lem:ply`, Teng Lemmas 3.2 & 7.2, `main.tex:459-463, 499-503`): every
  `k`-neighborhood system in a nontrivial `d`-dimensional normed space (in particular Euclidean
  space or any convex distance function) has ply at most `τ(E) · k ≤ (3^d - 1) · k`.
* **Lemmas 22 & 26** (Teng Theorem 4.2 & Lemma 7.4, `main.tex:471-474, 505-507`): the intersection
  graph of any positive-radius `k`-neighborhood system has bounded degeneracy
  `≤ 18^d · τ(E) · k ≤ 18^d · (3^d - 1) · k`, proved via `Cslib.Metric.coveringNumber` and
  `PaperLib.Combinatorics.SimpleGraph.Degeneracy`.

## Main definitions

* `nearestNeighborBalls`: system of nearest-neighbor balls `(p_i, δ_i)`.
* `CentrallySymmetricConvexBody`, `convexDist`, `ConvexDistSpace`: convex distance functions from
  centrally symmetric convex bodies (`main.tex:497`).

## Main results

* `nearestNeighborBalls_isOneNeighborhood`, `ballIntersectionGraph_nearestNeighborBalls`.
* `convexDist_biLipschitz`, `unitBall_centrallySymmetricConvexBody`.
* `two_le_kissingNumber`, `kissingNumber_le_three_pow_sub_one`.
* `lemma_ply_normed` (Lemma 25), `lemma_ply` (Lemma 20).
* `lemma_degeneracy_normed` (Lemma 26), `lemma_degeneracy` (Lemma 22),
  `nearestNeighborOverlapGraph_degeneracy_le`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Metric Pointwise

/-! ### Nearest-Neighbor Balls as a `1`-Neighborhood System (`main.tex:451`) -/

section NearestNeighborSystem

variable {ι X : Type*}

/-- The system of nearest-neighbor balls `(p_i, δ_i)` for a finite point set with `|ι| ≥ 2`
(`main.tex:345-355, 451`). -/
noncomputable def nearestNeighborBalls [PseudoMetricSpace X] [Fintype ι] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) : ι → MetricBall X :=
  fun i ↦ ⟨p i, nearestNeighborDist p i, nearestNeighborDist_nonneg p hcard i⟩

@[simp]
theorem nearestNeighborBalls_center [PseudoMetricSpace X] [Fintype ι] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    (nearestNeighborBalls p hcard i).center = p i := by
  rfl

@[simp]
theorem nearestNeighborBalls_radius [PseudoMetricSpace X] [Fintype ι] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    (nearestNeighborBalls p hcard i).radius = nearestNeighborDist p i := by
  rfl

/-- The nearest-neighbor balls form a `1`-neighborhood system, because each open ball
`B(p_i, δ_i)` contains at most its own center `p_i` (`main.tex:451`). -/
theorem nearestNeighborBalls_isOneNeighborhood [PseudoMetricSpace X] [Fintype ι] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) :
    IsKNeighborhoodSystem (nearestNeighborBalls p hcard) 1 := by
  rw [isKNeighborhoodSystem_iff]
  intro i
  have hsub : {j : ι | (nearestNeighborBalls p hcard i).contains
      (nearestNeighborBalls p hcard j).center} ⊆ {i} := by
    intro j hj
    simp only [Set.mem_ofPred_eq, MetricBall.contains_iff, nearestNeighborBalls] at hj
    simp only [Set.mem_singleton_iff]
    by_contra hji
    have hle := nearestNeighborDist_le p (Ne.symm hji)
    linarith
  calc
    ({j : ι | (nearestNeighborBalls p hcard i).contains
        (nearestNeighborBalls p hcard j).center} : Set ι).ncard
        ≤ ({i} : Set ι).ncard := Set.ncard_le_ncard hsub
    _ = 1 := Set.ncard_singleton i

/-- The intersection graph of `nearestNeighborBalls p` coincides with
`nearestNeighborOverlapGraph p` (`main.tex:352-355`). -/
theorem ballIntersectionGraph_nearestNeighborBalls [PseudoMetricSpace X] [Fintype ι] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) :
    ballIntersectionGraph (nearestNeighborBalls p hcard) = nearestNeighborOverlapGraph p := by
  ext i j
  simp [ballIntersectionGraph_adj, nearestNeighborOverlapGraph_adj, nearestNeighborBalls]

/-- Distinct points in a metric space have strictly positive nearest-neighbor distances. -/
theorem nearestNeighborBalls_radius_pos [MetricSpace X] [Fintype ι] {p : ι → X}
    (hcard : 2 ≤ Fintype.card ι) (hinj : Function.Injective p) (i : ι) :
    0 < (nearestNeighborBalls p hcard i).radius := by
  obtain ⟨j, hji, hjeq⟩ := exists_nearestNeighbor p hcard i
  unfold nearestNeighborBalls
  dsimp only
  rw [← hjeq]
  exact dist_pos.mpr fun h ↦ hji (hinj h.symm)

end NearestNeighborSystem

/-! ### Convex Distance Functions and Norms (`main.tex:497`) -/

section ConvexDistanceFunctions

/-- A centrally symmetric convex body `B` in a real normed space `E` with `0 ∈ int(B)`
(`main.tex:497`). -/
structure CentrallySymmetricConvexBody (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying compact nonempty convex body. -/
  toConvexBody : ConvexBody E
  /-- The origin lies in the interior of `B`. -/
  zero_mem_interior : (0 : E) ∈ interior (toConvexBody : Set E)
  /-- Central symmetry: `x ∈ B → -x ∈ B`. -/
  symmetric : ∀ x ∈ (toConvexBody : Set E), -x ∈ (toConvexBody : Set E)

/-- The convex distance function `d_B(p, q) = inf { s > 0 | q - p ∈ s • B }` (`main.tex:497`). -/
noncomputable def convexDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : CentrallySymmetricConvexBody E) (p q : E) : ℝ :=
  gauge (B.toConvexBody : Set E) (q - p)

/-- Type synonym equipping `E` with the norm induced by a centrally symmetric convex body `B`
(`main.tex:497`). -/
@[ext]
structure ConvexDistSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_B : CentrallySymmetricConvexBody E) where
  /-- Underlying vector in `E`. -/
  toPoint : E

namespace CentrallySymmetricConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : CentrallySymmetricConvexBody E)

theorem zero_mem : (0 : E) ∈ (B.toConvexBody : Set E) :=
  interior_subset B.zero_mem_interior

theorem mem_nhds_zero : (B.toConvexBody : Set E) ∈ nhds (0 : E) :=
  mem_interior_iff_mem_nhds.mp B.zero_mem_interior

theorem absorbent : Absorbent ℝ (B.toConvexBody : Set E) :=
  absorbent_nhds_zero B.mem_nhds_zero

theorem balanced : Balanced ℝ (B.toConvexBody : Set E) := by
  intro r hr x hx
  rcases hx with ⟨y, hy, rfl⟩
  have hrabs : |r| ≤ 1 := by simpa [Real.norm_eq_abs] using hr
  by_cases h0 : 0 ≤ r
  · have h1 : r ≤ 1 := by linarith [abs_of_nonneg h0]
    have hcomb := B.toConvexBody.convex B.zero_mem hy (by linarith : 0 ≤ 1 - r) h0 (by ring)
    simpa using hcomb
  · have hneg : 0 ≤ -r := by linarith
    have h1 : -r ≤ 1 := by linarith [abs_of_neg (lt_of_not_ge h0)]
    have hcomb := B.toConvexBody.convex B.zero_mem (B.symmetric y hy)
      (by linarith : 0 ≤ 1 - (-r)) hneg (by ring)
    simpa [neg_smul, smul_neg] using hcomb

/-- The Minkowski gauge of `B` is bi-Lipschitz equivalent to the ambient norm on `E`. -/
theorem gauge_biLipschitz :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : E, c * ‖x‖ ≤ gauge (B.toConvexBody : Set E) x ∧
        gauge (B.toConvexBody : Set E) x ≤ C * ‖x‖ := by
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.mem_nhds_iff.mp B.mem_nhds_zero
  obtain ⟨R, hR_sub⟩ := B.toConvexBody.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub_R' : (B.toConvexBody : Set E) ⊆ Metric.closedBall (0 : E) R' :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  refine ⟨1 / R', 1 / r₀, by positivity, by positivity, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlb : ∀ s ∈ {r : ℝ | 0 < r ∧ x ∈ r • (B.toConvexBody : Set E)}, (1 / R') * ‖x‖ ≤ s := by
      rintro s ⟨hs, ⟨y, hy, rfl⟩⟩
      have hyR : ‖y‖ ≤ R' := by simpa [dist_zero_right] using hsub_R' hy
      have hnx : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      rw [hnx, one_div]
      calc
        R'⁻¹ * (s * ‖y‖) = s * (R'⁻¹ * ‖y‖) := by ring
        _ ≤ s * (R'⁻¹ * R') := by gcongr
        _ = s := by rw [inv_mul_cancel₀ hR'_pos.ne', mul_one]
    have hne : {r : ℝ | 0 < r ∧ x ∈ r • (B.toConvexBody : Set E)}.Nonempty := by
      set t : ℝ := (1 / r₀) * ‖x‖ + 1
      have ht_pos : 0 < t := by positivity
      have hmem_ball : t⁻¹ • x ∈ Metric.ball (0 : E) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        have h1 : ‖x‖ < r₀ * t := by
          have : r₀ * ((1 / r₀) * ‖x‖ + 1) = ‖x‖ + r₀ := by field_simp [hr₀.ne']
          linarith
        calc
          t⁻¹ * ‖x‖ < t⁻¹ * (r₀ * t) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht_pos)
          _ = r₀ := by field_simp [ht_pos.ne']
      refine ⟨t, ht_pos, ⟨t⁻¹ • x, hball_sub hmem_ball, ?_⟩⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    exact le_csInf hne hlb
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := (1 / r₀) * ‖x‖ + ε
    have ht_pos : 0 < t := by positivity
    have hmem_ball : t⁻¹ • x ∈ Metric.ball (0 : E) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have h1 : ‖x‖ < r₀ * t := by
        have : r₀ * ((1 / r₀) * ‖x‖ + ε) = ‖x‖ + r₀ * ε := by field_simp [hr₀.ne']
        nlinarith [mul_pos hr₀ hε]
      calc
        t⁻¹ * ‖x‖ < t⁻¹ * (r₀ * t) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht_pos)
        _ = r₀ := by field_simp [ht_pos.ne']
    have hmem_s : x ∈ t • (B.toConvexBody : Set E) := by
      refine ⟨t⁻¹ • x, hball_sub hmem_ball, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht_pos, hmem_s⟩

theorem gauge_eq_zero_iff (x : E) : gauge (B.toConvexBody : Set E) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨c, _, hc, _, hbilip⟩ := B.gauge_biLipschitz
    have h1 := (hbilip x).1
    rw [h] at h1
    have hnx : ‖x‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (le_antisymm hnx (norm_nonneg x))
  · rintro rfl; exact gauge_zero

theorem convexDist_biLipschitz :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ p q : E, c * dist p q ≤ convexDist B p q ∧ convexDist B p q ≤ C * dist p q := by
  obtain ⟨c, C, hc, hC, h⟩ := B.gauge_biLipschitz
  refine ⟨c, C, hc, hC, fun p q ↦ ?_⟩
  simpa [convexDist, dist_eq_norm, norm_sub_rev] using h (q - p)

theorem convexDist_nonneg (p q : E) : 0 ≤ convexDist B p q :=
  gauge_nonneg _

end CentrallySymmetricConvexBody

section ConvexDistNormInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : CentrallySymmetricConvexBody E)

instance : AddCommGroup (ConvexDistSpace B) where
  zero := ⟨0⟩
  add x y := ⟨x.toPoint + y.toPoint⟩
  neg x := ⟨-x.toPoint⟩
  sub x y := ⟨x.toPoint - y.toPoint⟩
  nsmul n x := ⟨n • x.toPoint⟩
  zsmul n x := ⟨n • x.toPoint⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.toPoint
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.toPoint
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

@[simp] theorem ConvexDistSpace.toPoint_zero : (0 : ConvexDistSpace B).toPoint = 0 := by rfl
@[simp] theorem ConvexDistSpace.toPoint_add (x y : ConvexDistSpace B) :
    (x + y).toPoint = x.toPoint + y.toPoint := by rfl
@[simp] theorem ConvexDistSpace.toPoint_neg (x : ConvexDistSpace B) :
    (-x).toPoint = -x.toPoint := by rfl
@[simp] theorem ConvexDistSpace.toPoint_sub (x y : ConvexDistSpace B) :
    (x - y).toPoint = x.toPoint - y.toPoint := by rfl

instance : Module ℝ (ConvexDistSpace B) where
  smul r x := ⟨r • x.toPoint⟩
  one_smul x := by ext; exact one_smul ℝ _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by
    ext; change r • (0 : ConvexDistSpace B).toPoint = (0 : ConvexDistSpace B).toPoint
    rw [ConvexDistSpace.toPoint_zero, smul_zero]
  smul_add r x y := by
    ext; change r • (x + y).toPoint =
      (⟨r • x.toPoint⟩ + ⟨r • y.toPoint⟩ : ConvexDistSpace B).toPoint
    rw [ConvexDistSpace.toPoint_add, ConvexDistSpace.toPoint_add, smul_add]
  add_smul r s x := by
    ext; change (r + s) • x.toPoint =
      (⟨r • x.toPoint⟩ + ⟨s • x.toPoint⟩ : ConvexDistSpace B).toPoint
    rw [ConvexDistSpace.toPoint_add, add_smul]
  zero_smul x := by
    ext; change (0 : ℝ) • x.toPoint = (0 : ConvexDistSpace B).toPoint
    rw [ConvexDistSpace.toPoint_zero, zero_smul]

@[simp] theorem ConvexDistSpace.toPoint_smul (r : ℝ) (x : ConvexDistSpace B) :
    (r • x).toPoint = r • x.toPoint := by rfl

/-- Linear equivalence between `ConvexDistSpace B` and the ambient space `E`. -/
def ConvexDistSpace.toLinearEquiv : ConvexDistSpace B ≃ₗ[ℝ] E where
  toFun := ConvexDistSpace.toPoint
  invFun := ConvexDistSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := ConvexDistSpace.toPoint_add B
  map_smul' := ConvexDistSpace.toPoint_smul B

@[simp]
theorem ConvexDistSpace.toLinearEquiv_apply (x : ConvexDistSpace B) :
    ConvexDistSpace.toLinearEquiv B x = x.toPoint := by
  rfl

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (ConvexDistSpace B) :=
  (ConvexDistSpace.toLinearEquiv B).symm.finiteDimensional

instance [Nontrivial E] : Nontrivial (ConvexDistSpace B) :=
  (ConvexDistSpace.toLinearEquiv B).symm.injective.nontrivial

theorem finrank_convexDistSpace :
    Module.finrank ℝ (ConvexDistSpace B) = Module.finrank ℝ E :=
  (ConvexDistSpace.toLinearEquiv B).finrank_eq

/-- Normed-group structure on `ConvexDistSpace B` induced by the Minkowski gauge of `B`
(`main.tex:497`). -/
noncomputable instance : NormedAddCommGroup (ConvexDistSpace B) where
  norm x := gauge (B.toConvexBody : Set E) x.toPoint
  dist p q := convexDist B p.toPoint q.toPoint
  dist_self x := by simp [convexDist]
  dist_comm p q := by
    simp only [convexDist]
    have hneg : p.toPoint - q.toPoint = (-1 : ℝ) • (q.toPoint - p.toPoint) := by simp
    rw [hneg, gauge_smul B.balanced (-1 : ℝ)]
    simp
  dist_triangle x y z := by
    simp only [convexDist]
    have h : z.toPoint - x.toPoint = (z.toPoint - y.toPoint) + (y.toPoint - x.toPoint) := by abel
    rw [h]
    linarith [gauge_add_le B.toConvexBody.convex B.absorbent (z.toPoint - y.toPoint)
      (y.toPoint - x.toPoint)]
  edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (B.convexDist_nonneg x.toPoint y.toPoint)).symm
  eq_of_dist_eq_zero {p q} h := by
    have h0 : q.toPoint - p.toPoint = 0 := (B.gauge_eq_zero_iff _).mp h
    ext
    exact (sub_eq_zero.mp h0).symm
  dist_eq x y := by
    simp only [convexDist, ConvexDistSpace.toPoint_add, ConvexDistSpace.toPoint_neg]
    rw [neg_add_eq_sub]

theorem ConvexDistSpace.dist_eq_convexDist (p q : ConvexDistSpace B) :
    dist p q = convexDist B p.toPoint q.toPoint := by
  rfl

theorem ConvexDistSpace.norm_eq_gauge (x : ConvexDistSpace B) :
    ‖x‖ = gauge (B.toConvexBody : Set E) x.toPoint := by
  rfl

/-- `NormedSpace ℝ` structure on `ConvexDistSpace B` induced by the Minkowski gauge of `B`. -/
noncomputable instance : NormedSpace ℝ (ConvexDistSpace B) where
  norm_smul_le r x := by
    rw [ConvexDistSpace.norm_eq_gauge, ConvexDistSpace.norm_eq_gauge,
      ConvexDistSpace.toPoint_smul, gauge_smul B.balanced r x.toPoint]

end ConvexDistNormInstance

/-- Converse of `main.tex:497`: in any finite-dimensional real normed space `E`, the closed unit
ball is a centrally symmetric convex body whose convex distance function recovers the ambient
metric `dist`. -/
noncomputable def unitBall_centrallySymmetricConvexBody (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CentrallySymmetricConvexBody E where
  toConvexBody :=
    ⟨Metric.closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
      Metric.nonempty_closedBall.mpr zero_le_one⟩
  zero_mem_interior :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  symmetric := fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx

theorem convexDist_unitBall_eq_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : E) :
    convexDist (unitBall_centrallySymmetricConvexBody E) p q = dist p q := by
  change gauge (Metric.closedBall (0 : E) 1) (q - p) = dist p q
  rw [dist_comm, dist_eq_norm]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := ‖q - p‖ + ε
    have ht : 0 < t := by linarith [norm_nonneg (q - p)]
    have hmem : q - p ∈ t • Metric.closedBall (0 : E) 1 := by
      refine ⟨t⁻¹ • (q - p), ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      calc
        t⁻¹ * ‖q - p‖ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
        _ = 1 := inv_mul_cancel₀ ht.ne'
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht, hmem⟩
  · have hne : {r : ℝ | 0 < r ∧ q - p ∈ r • Metric.closedBall (0 : E) 1}.Nonempty := by
      refine ⟨‖q - p‖ + 1, by positivity, ?_⟩
      refine ⟨(‖q - p‖ + 1)⁻¹ • (q - p), ?_,
        by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have hpos : (0 : ℝ) < ‖q - p‖ + 1 := by positivity
      calc
        (‖q - p‖ + 1)⁻¹ * ‖q - p‖ ≤ (‖q - p‖ + 1)⁻¹ * (‖q - p‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    refine le_csInf hne ?_
    rintro s ⟨hs, ⟨y, hy, heq⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [← heq, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith

end ConvexDistanceFunctions

/-! ### Kissing Number Bounds (`main.tex:454-457, 500-503`) -/

section KissingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Volume-packing bound `S.card ≤ 3^d - 1` for any kissing configuration `S` in a nontrivial
`d`-dimensional real normed space `E` (`main.tex:502`). -/
private theorem card_kissingConfig_le [FiniteDimensional ℝ E] [Nontrivial E] {T : Finset E}
    (hT : IsKissingConfig E 0 T) : T.card ≤ 3 ^ Module.finrank ℝ E - 1 := by
  classical
  rw [isKissingConfig_iff] at hT
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  have h0_notin : (0 : E) ∉ T := fun h0 ↦ by have := hT.1 0 h0; simp at this
  let T' : Finset E := insert (0 : E) T
  have hdisj : (T' : Set E).PairwiseDisjoint fun c ↦ Metric.ball c 1 := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    rw [Metric.mem_ball] at hy₁ hy₂
    have h2 : 2 ≤ dist c₁ c₂ := by
      simp only [T', Finset.mem_coe, Finset.mem_insert] at hc₁ hc₂
      rcases hc₁ with rfl | h1 <;> rcases hc₂ with rfl | h2
      · exact absurd rfl hne
      · rw [dist_comm]; exact (hT.1 c₂ h2).ge
      · exact (hT.1 c₁ h1).ge
      · exact hT.2 c₁ h1 c₂ h2 hne
    linarith [dist_triangle_left c₁ c₂ y]
  have hsub : (⋃ c ∈ T', Metric.ball c 1) ⊆ Metric.ball (0 : E) 3 := by
    intro y hy
    simp only [Set.mem_iUnion, Metric.mem_ball] at hy ⊢
    obtain ⟨c, hc, hyc⟩ := hy
    simp only [T', Finset.mem_insert] at hc
    rcases hc with rfl | hcT
    · linarith
    · have hc2 : dist c 0 = 2 := hT.1 c hcT
      linarith [dist_triangle y c 0]
  have hmeas_sum : ∑ c ∈ T', μ (Metric.ball c 1) ≤ μ (Metric.ball (0 : E) 3) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact MeasureTheory.measure_mono hsub
  have heq_one : ∀ c : E, μ (Metric.ball c 1) = μ (Metric.ball (0 : E) 1) := fun c ↦
    MeasureTheory.Measure.addHaar_ball_center μ c 1
  simp only [heq_one, Finset.sum_const, nsmul_eq_mul, T', Finset.card_insert_of_notMem h0_notin]
    at hmeas_sum
  have hvol3 : μ (Metric.ball (0 : E) 3) =
      ((3 ^ Module.finrank ℝ E : ℕ) : ENNReal) * μ (Metric.ball (0 : E) 1) := by
    rw [MeasureTheory.Measure.addHaar_ball μ (0 : E) (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    rw [show ((3 : ℝ) ^ Module.finrank ℝ E) = ((3 ^ Module.finrank ℝ E : ℕ) : ℝ) by norm_cast,
      ENNReal.ofReal_natCast]
  rw [hvol3] at hmeas_sum
  have hpos : μ (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hfin : μ (Metric.ball (0 : E) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) hmeas_sum
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hposR : 0 < (μ (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_pos hpos hfin
  have hnatR : ((T.card + 1 : ℕ) : ℝ) ≤ ((3 ^ Module.finrank ℝ E : ℕ) : ℝ) := by nlinarith
  have hnat : T.card + 1 ≤ 3 ^ Module.finrank ℝ E := by exact_mod_cast hnatR
  omega

/-- Every kissing configuration in a finite-dimensional nontrivial real normed space has size at
most `kissingNumber E`. -/
theorem card_le_kissingNumber [FiniteDimensional ℝ E] [Nontrivial E] {S : Finset E}
    (hS : IsKissingConfig E 0 S) : S.card ≤ kissingNumber E := by
  rw [kissingNumber_eq]
  have hbdd : BddAbove {m : ℕ | ∃ T : Finset E, T.card = m ∧ IsKissingConfig E 0 T} :=
    ⟨3 ^ Module.finrank ℝ E - 1, fun _ ⟨_, hTm, hT⟩ ↦ hTm ▸ card_kissingConfig_le hT⟩
  have hmem : S.card ∈ {m : ℕ | ∃ T : Finset E, T.card = m ∧ IsKissingConfig E 0 T} :=
    ⟨S, rfl, hS⟩
  exact le_csSup hbdd hmem

/-- Every nontrivial real normed space has kissing number at least `2` (antipodal unit balls). -/
theorem two_le_kissingNumber [FiniteDimensional ℝ E] [Nontrivial E] :
    2 ≤ kissingNumber E := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : E := (2 / ‖x‖) • x
  have hnv : ‖v‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hnx.le),
      div_mul_cancel₀ _ hnx.ne']
  have hv_ne : v ≠ -v := by
    intro h
    have h2 : v + v = 0 := by rw [← sub_neg_eq_add, ← h, sub_self]
    have h0 : ‖(2 : ℝ) • v‖ = 0 := by rw [two_smul, h2, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnv] at h0; norm_num at h0
  let S : Finset E := {v, -v}
  have hkiss : IsKissingConfig E 0 S := by
    rw [isKissingConfig_iff]
    refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [dist_zero_right, hnv]
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul,
          Real.norm_of_nonneg (by norm_num), hnv]; norm_num
      · rw [dist_eq_norm, neg_sub_left, norm_neg, ← two_smul ℝ v, norm_smul,
          Real.norm_of_nonneg (by norm_num), hnv]; norm_num
      · exact absurd rfl hne
  simpa [S, Finset.card_pair hv_ne] using card_le_kissingNumber hkiss

/-- Volume-packing bound `τ(E) ≤ 3^d - 1` for every nontrivial `d`-dimensional real normed space
`E` (`main.tex:502`). -/
theorem kissingNumber_le_three_pow_sub_one [FiniteDimensional ℝ E] [Nontrivial E] :
    kissingNumber E ≤ 3 ^ Module.finrank ℝ E - 1 := by
  rw [kissingNumber_eq]
  refine csSup_le ⟨0, ∅, rfl, ?_⟩ ?_
  · rw [isKissingConfig_iff]
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · rintro _ ⟨_, rfl, hT⟩
    exact card_kissingConfig_le hT

end KissingNumber

/-! ### Ply Bounds: Lemmas 20 & 25 (`main.tex:459-463, 499-503`) -/

section PlyBounds

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ray-projection separation lemma valid in any real normed space: two balls containing `x` whose
centers lie outside `x` and fail to lie inside each other project onto the sphere of radius `2` at
distance strictly greater than `2`. -/
private theorem ray_proj_dist_gt_two {x c₁ c₂ : E} {r₁ r₂ : ℝ}
    (hc₁ : c₁ ≠ x) (hc₂ : c₂ ≠ x)
    (hx₁ : dist c₁ x < r₁) (hx₂ : dist c₂ x < r₂)
    (hsep₁ : r₁ ≤ dist c₁ c₂) (hsep₂ : r₂ ≤ dist c₁ c₂) :
    2 < dist ((2 / ‖c₁ - x‖) • (c₁ - x)) ((2 / ‖c₂ - x‖) • (c₂ - x)) := by
  have haux : ∀ (a b : E) (ra rb : ℝ), a ≠ 0 → b ≠ 0 → ‖a‖ ≤ ‖b‖ →
      ‖a‖ < ra → ‖b‖ < rb → rb ≤ ‖a - b‖ →
      2 < ‖(2 / ‖a‖) • a - (2 / ‖b‖) • b‖ := by
    intro a b ra rb ha hb hle _ hbr hsep
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
    let v : E := (‖a‖ / ‖b‖) • b
    have hscale : (2 / ‖a‖) • a - (2 / ‖b‖) • b = (2 / ‖a‖) • (a - v) := by
      rw [smul_sub, smul_smul]
      congr 2
      field_simp [hna.ne', hnb.ne']
    have hbv : ‖b - v‖ = ‖b‖ - ‖a‖ := by
      have h1 : b - v = (1 - ‖a‖ / ‖b‖) • b := by
        rw [sub_smul, one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (by
        have : ‖a‖ / ‖b‖ ≤ 1 := (div_le_one hnb).mpr hle
        linarith)]
      field_simp [hnb.ne']
    have htri : ‖a - b‖ ≤ ‖a - v‖ + ‖b - v‖ := by
      have h1 : a - b = (a - v) - (b - v) := by abel
      rw [h1]
      exact norm_sub_le (a - v) (b - v)
    have hav : ‖a‖ < ‖a - v‖ := by linarith
    rw [hscale, norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hna.le)]
    calc
      2 = (2 / ‖a‖) * ‖a‖ := by field_simp [hna.ne']
      _ < (2 / ‖a‖) * ‖a - v‖ := mul_lt_mul_of_pos_left hav (div_pos (by norm_num) hna)
  rw [dist_eq_norm] at hx₁ hx₂ hsep₁ hsep₂ ⊢
  have hsub : (c₁ - x) - (c₂ - x) = c₁ - c₂ := by abel
  by_cases hle : ‖c₁ - x‖ ≤ ‖c₂ - x‖
  · exact haux (c₁ - x) (c₂ - x) r₁ r₂ (sub_ne_zero.mpr hc₁) (sub_ne_zero.mpr hc₂)
      hle hx₁ hx₂ (by rwa [hsub])
  · rw [norm_sub_rev]
    have hsub' : (c₂ - x) - (c₁ - x) = -(c₁ - c₂) := by abel
    exact haux (c₂ - x) (c₁ - x) r₂ r₁ (sub_ne_zero.mpr hc₂) (sub_ne_zero.mpr hc₁)
      (le_of_not_ge hle) hx₂ hx₁ (by rw [hsub', norm_neg]; exact hsep₁)

/-- Greedy dominating independent subset of `A`: selects balls in decreasing order of radius,
covering all of `A` by their open balls while ensuring selected balls do not contain each other's
centers. -/
private theorem exists_greedy_radius_cover {ι' E' : Type*}
    [NormedAddCommGroup E'] (b : ι' → MetricBall E')
    (S : Finset ι') (hS_pos : ∀ i ∈ S, 0 < (b i).radius) :
    ∃ P : Finset ι', P ⊆ S ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → ¬ (b i).contains (b j).center) ∧
      ∀ j ∈ S, ∃ i ∈ P, (b i).contains (b j).center := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨i₀, hi₀S, hi₀_max⟩ := S.exists_max_image (fun i ↦ (b i).radius) hne
      let rem := S.filter fun j ↦ ¬ (b i₀).contains (b j).center
      have hi₀_not_rem : i₀ ∉ rem := by
        simp only [rem, Finset.mem_filter, not_and, not_not]
        intro _
        simp [MetricBall.contains_iff, hS_pos i₀ hi₀S]
      have hrem_ssub : rem ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ hi₀_not_rem (h ▸ hi₀S)⟩
      have hrem_lt : rem.card < m := hn ▸ Finset.card_lt_card hrem_ssub
      obtain ⟨P', hP'sub, hP'ind, hP'cov⟩ :=
        ih rem.card hrem_lt rem (fun j hj ↦ hS_pos j (hrem_ssub.subset hj)) rfl
      refine ⟨insert i₀ P', Finset.insert_subset hi₀S (hP'sub.trans hrem_ssub.subset), ?_, ?_⟩
      · intro i hi j hj hij
        simp only [Finset.mem_insert] at hi hj
        rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
        · exact absurd rfl hij
        · exact (Finset.mem_filter.mp (hP'sub hj')).2
        · have hnot : ¬ (b j).contains (b i).center := (Finset.mem_filter.mp (hP'sub hi')).2
          have hrad : (b i).radius ≤ (b j).radius := hi₀_max i (hrem_ssub.subset (hP'sub hi'))
          rw [MetricBall.contains_iff] at hnot ⊢
          rw [dist_comm] at hnot
          linarith
        · exact hP'ind i hi' j hj' hij
      · intro j hjS
        by_cases hc : (b i₀).contains (b j).center
        · exact ⟨i₀, Finset.mem_insert_self _ _, hc⟩
        · obtain ⟨i, hiP', hic⟩ := hP'cov j (Finset.mem_filter.mpr ⟨hjS, hc⟩)
          exact ⟨i, Finset.mem_insert_of_mem hiP', hic⟩

/-- **Lemma 25** (Teng Lemma 7.2, `main.tex:499-503`):
Every `k`-neighborhood system in a nontrivial `d`-dimensional real normed space `E` (including any
convex distance function space) has ply at most `τ(E) · k ≤ (3^d - 1) · k`. -/
theorem lemma_ply_normed [FiniteDimensional ℝ E] [Nontrivial E] {b : ι → MetricBall E} {k : ℕ}
    (hk : IsKNeighborhoodSystem b k) :
    ballPly b ≤ kissingNumber E * k ∧
    kissingNumber E * k ≤ (3 ^ Module.finrank ℝ E - 1) * k := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨?_, Nat.mul_le_mul_right k kissingNumber_le_three_pow_sub_one⟩
  rw [ballPly_le_iff, hasBoundedPly_iff]
  intro x
  rw [ballPlyAt_eq]
  let S : Finset ι := Finset.univ.filter fun i ↦ (b i).contains x
  have hS_card : ({i : ι | (b i).contains x} : Set ι).ncard = S.card := by
    have heq : ({i : ι | (b i).contains x} : Set ι) = (S : Set ι) := by
      ext i; simp [S]
    rw [heq, Set.ncard_coe_finset]
  rw [hS_card]
  have hS_pos : ∀ i ∈ S, 0 < (b i).radius := fun i hi ↦ by
    have h := MetricBall.contains_iff.mp (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_lt dist_nonneg h
  obtain ⟨P, hPsub, hPind, hPcov⟩ := exists_greedy_radius_cover b S hS_pos
  have hS_le_Pk : S.card ≤ P.card * k := by
    have hsub : S ⊆ P.biUnion fun i ↦ Finset.univ.filter fun j ↦ (b i).contains (b j).center := by
      intro j hj
      obtain ⟨i, hiP, hic⟩ := hPcov j hj
      exact Finset.mem_biUnion.mpr ⟨i, hiP, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hic⟩⟩
    calc
      S.card ≤ (P.biUnion fun i ↦ Finset.univ.filter fun j ↦ (b i).contains (b j).center).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ i ∈ P, (Finset.univ.filter fun j ↦ (b i).contains (b j).center).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ P, k := Finset.sum_le_sum fun i _ ↦ by
        have h := isKNeighborhoodSystem_iff.mp hk i
        have heq : ({j : ι | (b i).contains (b j).center} : Set ι) =
            ((Finset.univ.filter fun j ↦ (b i).contains (b j).center : Finset ι) : Set ι) := by
          ext j; simp
        rwa [heq, Set.ncard_coe_finset] at h
      _ = P.card * k := by simp
  have hP_le_tau : P.card ≤ kissingNumber E := by
    by_cases hcenter : ∃ i₀ ∈ P, (b i₀).center = x
    · obtain ⟨i₀, hi₀P, hcx⟩ := hcenter
      have hP_eq : P = {i₀} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hjP
          by_contra hji
          have hnot := hPind j hjP i₀ hi₀P hji
          have hmem : (b j).contains x := (Finset.mem_filter.mp (hPsub hjP)).2
          exact hnot (hcx.symm ▸ hmem)
        · rintro rfl; exact hi₀P
      rw [hP_eq, Finset.card_singleton]
      exact le_trans (by norm_num : 1 ≤ 2) two_le_kissingNumber
    · push Not at hcenter
      let proj : ι → E := fun i ↦ (2 / ‖(b i).center - x‖) • ((b i).center - x)
      have hproj_dist : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 2 < dist (proj i) (proj j) := by
        intro i hi j hj hij
        have hci : (b i).center ≠ x := hcenter i hi
        have hcj : (b j).center ≠ x := hcenter j hj
        have hxi : dist (b i).center x < (b i).radius :=
          MetricBall.contains_iff.mp (Finset.mem_filter.mp (hPsub hi)).2
        have hxj : dist (b j).center x < (b j).radius :=
          MetricBall.contains_iff.mp (Finset.mem_filter.mp (hPsub hj)).2
        have hsep₁ : (b i).radius ≤ dist (b i).center (b j).center :=
          le_of_not_gt (mt MetricBall.contains_iff.mpr (hPind i hi j hj hij))
        have hsep₂ : (b j).radius ≤ dist (b i).center (b j).center := by
          rw [dist_comm]
          exact le_of_not_gt (mt MetricBall.contains_iff.mpr (hPind j hj i hi hij.symm))
        exact ray_proj_dist_gt_two hci hcj hxi hxj hsep₁ hsep₂
      have hinj : Set.InjOn proj (P : Set ι) := fun i hi j hj heq ↦ by
        by_contra hij
        have hgt := hproj_dist i hi j hj hij
        rw [heq, dist_self] at hgt
        linarith
      have hkiss : IsKissingConfig E 0 (P.image proj) := by
        rw [isKissingConfig_iff]
        refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
        · obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp hc
          have hpos : 0 < ‖(b i).center - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcenter i hiP))
          rw [dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
        · obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp hc₁
          obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hc₂
          exact (hproj_dist i hiP j hjP (fun h ↦ hne (congrArg proj h))).le
      calc
        P.card = (P.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ kissingNumber E := card_le_kissingNumber hkiss
  exact hS_le_Pk.trans (Nat.mul_le_mul_right k hP_le_tau)

/-- **Lemma 20** (`lem:ply`, Teng Lemma 3.2, `main.tex:459-463`):
Every `k`-neighborhood system in `d`-dimensional Euclidean space (`d ≥ 1`) has ply at most
`τ_d · k ≤ (3^d - 1) · k`. -/
theorem lemma_ply {d : ℕ} (hd : 1 ≤ d) {b : ι → MetricBall (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hk : IsKNeighborhoodSystem b k) :
    ballPly b ≤ kissingNumber (EuclideanSpace ℝ (Fin d)) * k ∧
    kissingNumber (EuclideanSpace ℝ (Fin d)) * k ≤ (3 ^ d - 1) * k := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := lemma_ply_normed (E := EuclideanSpace ℝ (Fin d)) hk
  simpa [finrank_euclideanSpace_fin] using h

end PlyBounds

/-! ### Degeneracy Bounds: Lemmas 22 & 26 (`main.tex:471-474, 505-507`) -/

section DegeneracyBounds

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 26** (Teng Lemma 7.4, `main.tex:505-507`):
For any positive-radius `k`-neighborhood system in a nontrivial `d`-dimensional real normed space
`E` (including any convex distance function space), the intersection graph of the balls has
degeneracy at most `18^d · τ(E) · k ≤ 18^d · (3^d - 1) · k`. -/
theorem lemma_degeneracy_normed [Finite ι] [FiniteDimensional ℝ E] [Nontrivial E]
    {b : ι → MetricBall E} {k : ℕ} (hk : IsKNeighborhoodSystem b k)
    (hpos : ∀ i, 0 < (b i).radius) :
    graphDegeneracy (ballIntersectionGraph b) ≤
      18 ^ Module.finrank ℝ E * (kissingNumber E * k) ∧
    18 ^ Module.finrank ℝ E * (kissingNumber E * k) ≤
      18 ^ Module.finrank ℝ E * ((3 ^ Module.finrank ℝ E - 1) * k) := by
  classical
  let _ := Fintype.ofFinite ι
  have hply := (lemma_ply_normed hk).1
  refine ⟨?_, Nat.mul_le_mul_left _ (Nat.mul_le_mul_right k kissingNumber_le_three_pow_sub_one)⟩
  apply SimpleGraph.IsSubgraphDegenerate.degeneracy_le
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S _ hSne
  let SF : Finset ι := S.toFinite.toFinset
  have hSF_ne : SF.Nonempty := by
    obtain ⟨v, hv⟩ := hSne; exact ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩
  obtain ⟨i₀, hi₀SF, hi₀_min⟩ := SF.exists_min_image (fun i ↦ (b i).radius) hSF_ne
  refine ⟨i₀, (Set.Finite.mem_toFinset _).mp hi₀SF, ?_⟩
  let r₀ : ℝ := (b i₀).radius
  let c₀ : E := (b i₀).center
  have hr₀ : 0 < r₀ := hpos i₀
  have hcov_lt : Cslib.Metric.coveringNumber (Metric.closedBall c₀ ((3 / 2) * r₀)) (r₀ / 4) < ⊤ :=
    Cslib.Metric.coveringNumber_lt_top_of_totallyBounded
      (isCompact_closedBall c₀ ((3 / 2) * r₀)).totallyBounded (by linarith)
  obtain ⟨T, hT_card_eq, hT_cov⟩ := Cslib.Metric.exists_cover_of_coveringNumber_lt_top hcov_lt
  have hT_card_le : T.card ≤ 18 ^ Module.finrank ℝ E := by
    have hbound := Cslib.Metric.coveringNumber_closedBall_toNat_le_three_pow (E := E) c₀
      (R := (3 / 2) * r₀) (ε := r₀ / 4) (by linarith) (by linarith)
    have hratio : 3 * ((3 / 2) * r₀) / (r₀ / 4) = 18 := by field_simp [hr₀.ne']; ring
    rw [hratio] at hbound
    have htoNat :
        (Cslib.Metric.coveringNumber (Metric.closedBall c₀ ((3 / 2) * r₀)) (r₀ / 4)).toNat =
          T.card := by
      rw [← hT_card_eq]; simp
    rw [htoNat] at hbound
    exact_mod_cast hbound
  let N : Finset ι := SF.filter fun j ↦ (ballIntersectionGraph b).Adj i₀ j
  have hN_eq : {w ∈ S | (ballIntersectionGraph b).Adj i₀ w}.ncard = N.card := by
    have heq : {w ∈ S | (ballIntersectionGraph b).Adj i₀ w} = (N : Set ι) := by
      ext w; simp [N, SF]
    rw [heq, Set.ncard_coe_finset]
  rw [hN_eq]
  have hN_sub : N ⊆ T.biUnion fun z ↦ Finset.univ.filter fun j ↦ (b j).contains z := by
    intro j hjN
    obtain ⟨hjSF, hadj⟩ := Finset.mem_filter.mp hjN
    obtain ⟨_, hdist⟩ := ballIntersectionGraph_adj.mp hadj
    have hrj : r₀ ≤ (b j).radius := hi₀_min j hjSF
    set D : ℝ := dist (b j).center c₀
    have hD_le : D ≤ r₀ + (b j).radius := by rwa [dist_comm] at hdist
    have hy_ex : ∃ y ∈ Metric.closedBall c₀ ((3 / 2) * r₀),
        dist (b j).center y ≤ (b j).radius - r₀ / 2 := by
      by_cases hD : D ≤ (b j).radius - r₀ / 2
      · exact ⟨c₀, Metric.mem_closedBall_self (by linarith), hD⟩
      · have hnum : 0 < (b j).radius - r₀ / 2 := by linarith
        have hD_pos : 0 < D := lt_trans hnum (lt_of_not_ge hD)
        let t : ℝ := ((b j).radius - r₀ / 2) / D
        have ht0 : 0 ≤ t := div_nonneg hnum.le hD_pos.le
        have ht1 : t ≤ 1 := (div_le_one hD_pos).mpr (le_of_not_ge hD)
        let y : E := (b j).center + t • (c₀ - (b j).center)
        have hdist_j : dist (b j).center y = (b j).radius - r₀ / 2 := by
          rw [dist_eq_norm]
          have h1 : (b j).center - y = -(t • (c₀ - (b j).center)) := by simp [y]
          rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm]
          exact div_mul_cancel₀ _ hD_pos.ne'
        have hdist_0 : dist y c₀ ≤ (3 / 2) * r₀ := by
          rw [dist_comm, dist_eq_norm]
          have h1 : c₀ - y = (1 - t) • (c₀ - (b j).center) := by
            simp only [y, sub_smul, one_smul]; abel
          rw [h1, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm]
          have h2 : (1 - t) * D = D - ((b j).radius - r₀ / 2) := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hD_pos.ne']
          linarith
        exact ⟨y, Metric.mem_closedBall.mpr hdist_0, hdist_j.le⟩
    obtain ⟨y, hy_cb, hy_j⟩ := hy_ex
    obtain ⟨z, hzT, hyz⟩ := hT_cov y hy_cb
    refine Finset.mem_biUnion.mpr ⟨z, hzT, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    rw [MetricBall.contains_iff]
    linarith [dist_triangle (b j).center y z]
  calc
    N.card ≤ (T.biUnion fun z ↦ Finset.univ.filter fun j ↦ (b j).contains z).card :=
      Finset.card_le_card hN_sub
    _ ≤ ∑ z ∈ T, (Finset.univ.filter fun j ↦ (b j).contains z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ T, kissingNumber E * k := Finset.sum_le_sum fun z _ ↦ by
      have hp := hasBoundedPly_iff.mp (ballPly_le_iff.mp hply) z
      rw [ballPlyAt_eq] at hp
      have heq : ({j : ι | (b j).contains z} : Set ι) =
          ((Finset.univ.filter fun j ↦ (b j).contains z : Finset ι) : Set ι) := by
        ext j; simp
      rwa [heq, Set.ncard_coe_finset] at hp
    _ = T.card * (kissingNumber E * k) := by simp
    _ ≤ 18 ^ Module.finrank ℝ E * (kissingNumber E * k) := Nat.mul_le_mul_right _ hT_card_le

/-- **Lemma 22** (Teng Theorem 4.2, `main.tex:471-474`):
For any positive-radius `k`-neighborhood system in `d`-dimensional Euclidean space (`d ≥ 1`),
the intersection graph of the balls has bounded degeneracy
`≤ 18^d · τ_d · k ≤ 18^d · (3^d - 1) · k`. -/
theorem lemma_degeneracy [Finite ι] {d : ℕ} (hd : 1 ≤ d)
    {b : ι → MetricBall (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hk : IsKNeighborhoodSystem b k) (hpos : ∀ i, 0 < (b i).radius) :
    graphDegeneracy (ballIntersectionGraph b) ≤
      18 ^ d * (kissingNumber (EuclideanSpace ℝ (Fin d)) * k) ∧
    18 ^ d * (kissingNumber (EuclideanSpace ℝ (Fin d)) * k) ≤
      18 ^ d * ((3 ^ d - 1) * k) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := lemma_degeneracy_normed (E := EuclideanSpace ℝ (Fin d)) hk hpos
  simpa [finrank_euclideanSpace_fin] using h

/-- Corollary (`main.tex:476`): for any finite set of `n ≥ 2` distinct points in a nontrivial
`d`-dimensional real normed space `E`, the nearest-neighbor overlap graph `𝒩` has bounded
degeneracy `≤ 18^d · (3^d - 1)` and hence `O(n)` edges. -/
theorem nearestNeighborOverlapGraph_degeneracy_le [Fintype ι] [FiniteDimensional ℝ E]
    [Nontrivial E] {p : ι → E} (hcard : 2 ≤ Fintype.card ι) (hinj : Function.Injective p) :
    graphDegeneracy (nearestNeighborOverlapGraph p) ≤
      18 ^ Module.finrank ℝ E * (3 ^ Module.finrank ℝ E - 1) := by
  rw [← ballIntersectionGraph_nearestNeighborBalls p hcard]
  have h := lemma_degeneracy_normed (nearestNeighborBalls_isOneNeighborhood p hcard)
    (nearestNeighborBalls_radius_pos hcard hinj)
  simpa using h.1.trans h.2

end DegeneracyBounds

end Papers.arxiv_1607_02184
