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

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_1607_02184.GeometricSepTree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Geometric Separator Theorems (Lemmas 23, 24, and 27)

Formalizes the headline geometric separator and overlap-graph construction theorems of Section 6.3
and Section 6.4 (`main.tex:479-513`):

* **Lemma 23** (Teng Theorem 5.3, `main.tex:479-482`): existence of `O(n^{1 - 1/d})` balanced
  separators for bounded-ply ball systems in `ℝ^d`.
* **Lemma 24** (`lem:deterministic-separator`, Eppstein–Miller–Teng Theorems 5.1 & 5.8,
  `main.tex:486-491`): deterministic `O(n)` single separator and `O(n log n)` separator-hierarchy
  and overlap-graph construction in `ℝ^d`.
* **Lemma 27** (`lem:cdf-separator`, Teng Theorem 7.1, `main.tex:509-513`): randomized expected
  `O(n)` single separator and `O(n log n)` separator-hierarchy and overlap-graph construction for
  `k`-neighborhood systems under any `d`-dimensional convex distance function (`ConvexDistSpace B`).

## Main definitions

* `RandRealM`, `expectedQueries`, `ExpectedCostIsBigO`: `PMF`-valued randomized Real-RAM algorithms
  and asymptotic expected query-cost bounds.
* `EuclidBallQuery`, `euclidBallInput`, `EuclidBallInstance`: Euclidean ball-system input oracle
  and instance structure for Lemma 24.
* `ConvexBallQuery`, `convexBallInput`, `ConvexKNeighborhoodInstance`: convex-distance-function
  `k`-neighborhood input oracle and instance structure for Lemma 27.

## Main results

* `lemma_geometric_separator` (Lemma 23), `lemma_deterministic_separator` (Lemma 24), and
  `lemma_cdf_separator` (Lemma 27).
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Randomized Real-RAM Interface & Asymptotic Helpers -/

section RandomizedAndAsymptotics

/-- A randomized Real-RAM algorithm is a probability mass function over strongly-polynomial
`RealM R Q α` programs, polymorphic in the opaque scalar type `R`. -/
abbrev RandRealM (R Q α : Type) : Type 1 :=
  PMF.{1} (RealM R Q α)

/-- Expected Real-RAM query count of a randomized algorithm `μ` on input oracle `inp`. -/
noncomputable def expectedQueries {Q α : Type} (inp : Q → ℝ) (μ : RandRealM ℝ Q α) : ℝ :=
  ∑' prog, (μ prog).toReal * (prog.countQueries (RealOp.honest inp) : ℝ)

theorem expectedQueries_pure {Q α : Type} (inp : Q → ℝ) (prog : RealM ℝ Q α) :
    expectedQueries inp (PMF.pure prog) = (prog.countQueries (RealOp.honest inp) : ℝ) := by
  unfold expectedQueries
  rw [tsum_eq_single prog]
  · simp
  · intro p hp
    simp [hp]

/-- Asymptotic `O(g)` bound for a real-valued expected cost function `cost : α → ℝ` (exact
real-valued analogue of `Cslib.CostIsBigO`). -/
def ExpectedCostIsBigO {ι α : Type*} [Preorder ι] (l : Filter ι) (g : ι → ℝ)
    (size : α → ι) (cost : α → ℝ) : Prop :=
  ∃ f : ι → ℝ, Monotone f ∧ (∀ n, 0 ≤ f n) ∧ f =O[l] g ∧ ∀ a, cost a ≤ f (size a)

theorem expectedCostIsBigO_linear {α : Type*} {size : α → ℕ} {cost : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x, cost x ≤ C * ((size x : ℝ) + 1)) :
    ExpectedCostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ)) size cost := by
  refine ⟨fun n ↦ C * ((n : ℝ) + 1), ?_, ?_, ?_, hbound⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hab 1) hC
  · intro n; positivity
  · refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    nlinarith

theorem costIsBigO_linear {α : Type*} {size : α → ℕ} {cost : α → ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x, (cost x : ℝ) ≤ C * ((size x : ℝ) + 1)) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ)) size cost :=
  expectedCostIsBigO_linear hC hbound

theorem expectedCostIsBigO_nlogn {α : Type*} {size : α → ℕ} {cost : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ x, cost x ≤ C * ((size x : ℝ) * Real.log (max 2 (size x : ℝ)) + 1)) :
    ExpectedCostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) size cost := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun n ↦ C * ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1), ?_, ?_, ?_, hbound⟩
  · intro a b hab
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hmax_le : max (2 : ℝ) (a : ℝ) ≤ max (2 : ℝ) (b : ℝ) := max_le_max_left 2 habR
    have hlog_le : Real.log (max (2 : ℝ) (a : ℝ)) ≤ Real.log (max (2 : ℝ) (b : ℝ)) :=
      Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hmax_le
    have hlog_nn : 0 ≤ Real.log (max (2 : ℝ) (a : ℝ)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
    have hmul : (a : ℝ) * Real.log (max (2 : ℝ) (a : ℝ)) ≤
        (b : ℝ) * Real.log (max (2 : ℝ) (b : ℝ)) :=
      mul_le_mul habR hlog_le hlog_nn (Nat.cast_nonneg b)
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  · intro n
    have hlog_nn : 0 ≤ Real.log (max (2 : ℝ) (n : ℝ)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
    positivity
  · refine Asymptotics.IsBigO.of_bound (C * (1 + 1 / (2 * Real.log 2))) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmax_eq : max (2 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right hn2
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlog_ge
    have hprod_ge : 2 * Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul hn2 hlog_ge hlog2_pos.le (by linarith)
    have h1_le : (1 : ℝ) ≤ (1 / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hcoef_nn : 0 ≤ 1 / (2 * Real.log 2) := div_nonneg zero_le_one (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hprod_ge hcoef_nn
      have hrew : 1 / (2 * Real.log 2) * (2 * Real.log 2) = 1 := by field_simp [hlog2_pos.ne']
      linarith
    rw [hmax_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hsum : (n : ℝ) * Real.log (n : ℝ) + 1 ≤
        (1 + 1 / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hC
    linarith

theorem costIsBigO_nlogn {α : Type*} {size : α → ℕ} {cost : α → ℕ} {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ x, (cost x : ℝ) ≤ C * ((size x : ℝ) * Real.log (max 2 (size x : ℝ)) + 1)) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) size cost :=
  expectedCostIsBigO_nlogn hC hbound

theorem expectedCostIsBigO_rpow {α : Type*} {size : α → ℕ} {cost : α → ℝ} {C e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hbound : ∀ x, cost x ≤ C * (size x : ℝ) ^ e) :
    ExpectedCostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ e) size cost := by
  refine ⟨fun n ↦ C * (n : ℝ) ^ e, ?_, ?_, ?_, hbound⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) he) hC
  · intro n
    exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) e)
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) e)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) e)]

theorem costIsBigO_rpow {α : Type*} {size : α → ℕ} {cost : α → ℕ} {C e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hbound : ∀ x, (cost x : ℝ) ≤ C * (size x : ℝ) ^ e) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ e) size cost :=
  expectedCostIsBigO_rpow hC he hbound

end RandomizedAndAsymptotics

/-! ### Headline Geometric Separator Theorems: Lemmas 23, 24, and 27 -/

section HeadlineGeometricSeparators

/-- Input-oracle query index for a system of `n` balls in `ℝ^d`: center coordinates and radii
(Euclidean distances are computed inside `RealM`, never queried). -/
abbrev EuclidBallQuery (n d : ℕ) : Type :=
  (Fin n × Fin d) ⊕ Fin n

/-- Honest Real-RAM input oracle for `n` balls in `ℝ^d`. -/
def euclidBallInput {n d : ℕ} (b : Fin n → MetricBall (EuclideanSpace ℝ (Fin d))) :
    EuclidBallQuery n d → ℝ
  | .inl (i, a) => (b i).center.ofLp a
  | .inr i => (b i).radius

/-- Problem instance for Lemma 24 (`lem:deterministic-separator`): a positive-radius ball system
in `ℝ^d` of ply at most `ply`. -/
structure EuclidBallInstance (d ply : ℕ) where
  /-- Number of balls in the system. -/
  n : ℕ
  /-- Family of `n` metric balls in `ℝ^d`. -/
  b : Fin n → MetricBall (EuclideanSpace ℝ (Fin d))
  hply : ballPly b ≤ ply
  hpos : ∀ i, 0 < (b i).radius

private theorem euclidBall_oracle_props {n d : ℕ} (hd : 1 ≤ d)
    (b : Fin n → MetricBall (EuclideanSpace ℝ (Fin d))) :
    let inp := euclidBallInput b
    let coordM : Fin n → Fin d → RealM ℝ (EuclidBallQuery n d) ℝ :=
      fun i a ↦ rQuery (.inl (i, a))
    let radM : Fin n → RealM ℝ (EuclidBallQuery n d) ℝ := fun i ↦ rQuery (.inr i)
    (∀ v a, (coordM v a).eval (RealOp.honest inp) =
      (euclidCoordSpace d hd).equiv (b v).center a) ∧
    (∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ 1) ∧
    (∀ u v, (euclidDistM coordM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center) ∧
    (∀ u v, (euclidDistM coordM u v).countQueries (RealOp.honest inp) ≤ d * 6 + 2) ∧
    (∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius) ∧
    (∀ v, (radM v).countQueries (RealOp.honest inp) ≤ 1) := by
  have hcB : ∀ v a, (rQuery (R := ℝ) (Q := EuclidBallQuery n d) (.inl (v, a))).countQueries
      (RealOp.honest (euclidBallInput b)) ≤ 1 := fun _ _ ↦ by simp
  refine ⟨fun v a ↦ by simp [euclidBallInput, euclidCoordSpace_equiv_apply], hcB, ?_, ?_,
    fun v ↦ by simp [euclidBallInput], fun _ ↦ by simp⟩
  · intro u v
    exact eval_euclidDistM (euclidBallInput b) (p := fun i ↦ (b i).center)
      (fun w a ↦ by simp [euclidBallInput]) u v
  · intro u v
    simpa using cost_euclidDistM (euclidBallInput b) hcB u v

/-- **Lemma 23** (Teng Theorem 5.3, `main.tex:479-482`):
For any positive-radius system of `n` balls of ply at most `ply` in `d`-dimensional Euclidean space
(`d ≥ 1`), the intersection graph of the balls has a balanced `s`-separator of size at most
`α · n^{1 - 1/d}` for constants `s ∈ (0, 1)` and `α > 0` depending only on `d` and `ply`. -/
theorem lemma_geometric_separator (d ply : ℕ) (hd : 1 ≤ d) :
    ∃ s α : ℝ, 0 < s ∧ s < 1 ∧ 0 < α ∧
      ∀ (n : ℕ) (b : Fin n → MetricBall (EuclideanSpace ℝ (Fin d))),
        ballPly b ≤ ply → (∀ i, 0 < (b i).radius) →
        ∃ S : Finset (Fin n),
          IsSeparator (ballIntersectionGraph b) s S ∧
          (S.card : ℝ) ≤ α * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  let CS := euclidCoordSpace d hd
  refine ⟨geoSepBalance d CS.gridK, geoSepAlpha d (max 1 ply),
    geoSepBalance_pos CS.five_le_gridK, geoSepBalance_lt_one CS.five_le_gridK,
    geoSepAlpha_pos d (max 1 ply), ?_⟩
  intro n b hply hpos
  obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := euclidBall_oracle_props hd b
  obtain ⟨_, hsep, hcard, _⟩ := geoSepRootM_spec_and_cost (euclidBallInput b) hd CS hply hpos
    hc hcB hd_ev hdB hr_ev hrB
  exact ⟨_, hsep, hcard⟩

/-- **Lemma 24** (`lem:deterministic-separator`, Eppstein–Miller–Teng Theorems 5.1 & 5.8,
`main.tex:486-491`):
For any fixed dimension `d ≥ 1` and ply bound `ply`, there exist validated separator parameters `P`
(with `0 < P.s < 1`, `P.c = 1 - 1/d` for `d ≥ 2`), a deterministic strongly-polynomial Real-RAM
algorithm `sepAlg` finding an `O(n^{1 - 1/d})` `P.s`-separator in linear time `O(n)`, and a
deterministic strongly-polynomial Real-RAM algorithm `graphAlg` recursively constructing both a
valid separator hierarchy `T` and duplicate-free adjacency lists of the ball intersection (overlap)
graph in time `O(n log n)`. -/
theorem lemma_deterministic_separator (d ply : ℕ) (hd : 1 ≤ d) :
    let CS := euclidCoordSpace d hd
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    ∃ (sepAlg : ∀ {R : Type} (n : ℕ), RealM R (EuclidBallQuery n d) (List (Fin n)))
      (graphAlg : ∀ {R : Type} (n : ℕ),
        RealM R (EuclidBallQuery n d) (SepTree (Fin n) × Vector (List (Fin n)) n)),
      (2 ≤ d → P.c = 1 - 1 / (d : ℝ)) ∧
      (∀ inst : EuclidBallInstance d ply,
        let S := (sepAlg (R := ℝ) inst.n).eval (RealOp.honest (euclidBallInput inst.b))
        S.Nodup ∧
        IsSeparator (ballIntersectionGraph inst.b) P.s S.toFinset ∧
        (S.toFinset.card : ℝ) ≤ P.α * (inst.n : ℝ) ^ (1 - 1 / (d : ℝ))) ∧
      CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
        (fun inst : EuclidBallInstance d ply ↦ inst.n)
        (fun inst ↦ (sepAlg (R := ℝ) inst.n).countQueries
          (RealOp.honest (euclidBallInput inst.b))) ∧
      (∀ inst : EuclidBallInstance d ply,
        let res := (graphAlg (R := ℝ) inst.n).eval (RealOp.honest (euclidBallInput inst.b))
        IsSepHierarchy (ballIntersectionGraph inst.b) P res.1 ∧
        (∀ u, (vget res.2 u).Nodup) ∧
        (∀ u v, v ∈ vget res.2 u ↔ (ballIntersectionGraph inst.b).Adj u v)) ∧
      CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))
        (fun inst : EuclidBallInstance d ply ↦ inst.n)
        (fun inst ↦ (graphAlg (R := ℝ) inst.n).countQueries
          (RealOp.honest (euclidBallInput inst.b))) := by
  intro CS P
  let sepAlg : ∀ {R : Type} (n : ℕ), RealM R (EuclidBallQuery n d) (List (Fin n)) :=
    fun {R} n ↦
      let coordM : Fin n → Fin d → RealM R (EuclidBallQuery n d) R :=
        fun i a ↦ rQuery (.inl (i, a))
      let radM : Fin n → RealM R (EuclidBallQuery n d) R := fun i ↦ rQuery (.inr i)
      geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM (euclidDistM coordM) radM
  let graphAlg : ∀ {R : Type} (n : ℕ),
      RealM R (EuclidBallQuery n d) (SepTree (Fin n) × Vector (List (Fin n)) n) :=
    fun {R} n ↦
      let coordM : Fin n → Fin d → RealM R (EuclidBallQuery n d) R :=
        fun i a ↦ rQuery (.inl (i, a))
      let radM : Fin n → RealM R (EuclidBallQuery n d) R := fun i ↦ rQuery (.inr i)
      buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM (euclidDistM coordM) radM
  refine ⟨sepAlg, graphAlg, fun h2 ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [geoSepParams_c]; exact geoSepExp_of_two_le h2
  · intro inst
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := euclidBall_oracle_props hd inst.b
    obtain ⟨hnd, hsep, hcard, _⟩ := geoSepRootM_spec_and_cost (euclidBallInput inst.b) hd CS
      inst.hply inst.hpos hc hcB hd_ev hdB hr_ev hrB
    rw [geoSepParams_s, geoSepParams_α]
    exact ⟨hnd, hsep, hcard⟩
  · refine costIsBigO_linear (C := geoSepStepConst d CS.gridK (max 1 ply) 1 (d * 6 + 2) 1 + 1)
      (by linarith [geoSepStepConst_nonneg d CS.gridK (max 1 ply) 1 (d * 6 + 2) 1]) ?_
    intro inst
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := euclidBall_oracle_props hd inst.b
    exact (geoSepRootM_spec_and_cost (euclidBallInput inst.b) hd CS
      inst.hply inst.hpos hc hcB hd_ev hdB hr_ev hrB).2.2.2
  · intro inst
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := euclidBall_oracle_props hd inst.b
    obtain ⟨hT, hnd, hmem, _⟩ := buildOverlapGraphM_spec_and_cost (euclidBallInput inst.b) hd CS
      inst.hply inst.hpos hc hcB hd_ev hdB hr_ev hrB
    exact ⟨hT, hnd, hmem⟩
  · refine costIsBigO_nlogn
      (C := buildOverlapGraphConst d CS.gridK ply 1 (d * 6 + 2) 1 CS.five_le_gridK)
      (buildOverlapGraphConst_nonneg d CS.gridK ply 1 (d * 6 + 2) 1 CS.five_le_gridK) ?_
    intro inst
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := euclidBall_oracle_props hd inst.b
    exact (buildOverlapGraphM_spec_and_cost (euclidBallInput inst.b) hd CS
      inst.hply inst.hpos hc hcB hd_ev hdB hr_ev hrB).2.2.2

/-- Input-oracle query index for a system of `n` balls in a `d`-dimensional convex distance space
`ConvexDistSpace B`: center coordinates, radii, and pairwise convex distances. -/
abbrev ConvexBallQuery (n d : ℕ) : Type :=
  (Fin n × Fin d) ⊕ Fin n ⊕ (Fin n × Fin n)

/-- Honest Real-RAM input oracle for `n` balls in `ConvexDistSpace B`. -/
noncomputable def convexBallInput {n d : ℕ}
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d)))
    (b : Fin n → MetricBall (ConvexDistSpace B)) :
    ConvexBallQuery n d → ℝ
  | .inl (i, a) => (b i).center.toPoint a
  | .inr (.inl i) => (b i).radius
  | .inr (.inr (u, v)) => dist (b u).center (b v).center

/-- Problem instance for Lemma 27 (`lem:cdf-separator`): a positive-radius `k`-neighborhood system
in the `d`-dimensional convex distance space `ConvexDistSpace B`. -/
structure ConvexKNeighborhoodInstance (d : ℕ)
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d))) (k : ℕ) where
  /-- Number of balls in the `k`-neighborhood system. -/
  n : ℕ
  /-- Family of `n` metric balls in `ConvexDistSpace B`. -/
  b : Fin n → MetricBall (ConvexDistSpace B)
  hk : IsKNeighborhoodSystem b k
  hpos : ∀ i, 0 < (b i).radius

private theorem convexBall_oracle_props {n d : ℕ} (hd : 1 ≤ d)
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d)))
    (b : Fin n → MetricBall (ConvexDistSpace B)) :
    let inp := convexBallInput B b
    let CS := convexDistCoordSpace hd B
    let coordM : Fin n → Fin d → RealM ℝ (ConvexBallQuery n d) ℝ :=
      fun i a ↦ rQuery (.inl (i, a))
    let radM : Fin n → RealM ℝ (ConvexBallQuery n d) ℝ := fun i ↦ rQuery (.inr (.inl i))
    let distM : Fin n → Fin n → RealM ℝ (ConvexBallQuery n d) ℝ :=
      fun u v ↦ rQuery (.inr (.inr (u, v)))
    (∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a) ∧
    (∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ 1) ∧
    (∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center) ∧
    (∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ 1) ∧
    (∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius) ∧
    (∀ v, (radM v).countQueries (RealOp.honest inp) ≤ 1) :=
  ⟨fun v a ↦ by simp [convexBallInput, convexDistCoordSpace_equiv_apply],
   fun _ _ ↦ by simp,
   fun u v ↦ by simp [convexBallInput],
   fun _ _ ↦ by simp,
   fun v ↦ by simp [convexBallInput],
   fun _ ↦ by simp⟩

/-- **Lemma 27** (`lem:cdf-separator`, Teng Theorem 7.1, `main.tex:509-513`):
For any fixed dimension `d ≥ 1`, centrally symmetric convex body `B`, and constant `k`, there exist
validated separator parameters `P` (with `0 < P.s < 1`, `P.c = 1 - 1/d` for `d ≥ 2`), a randomized
Real-RAM algorithm `sepAlg` finding an `O(n^{1 - 1/d})` `P.s`-separator of the intersection graph
of any positive-radius `k`-neighborhood system in linear expected time `O(n)`, and a randomized
Real-RAM algorithm `graphAlg` recursively constructing both a valid separator hierarchy `T` and
duplicate-free adjacency lists of the overlap graph in randomized expected time `O(n log n)`. -/
theorem lemma_cdf_separator (d : ℕ) (hd : 1 ≤ d)
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    let CS := convexDistCoordSpace hd B
    let ply := (3 ^ d - 1) * k
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    ∃ (sepAlg : ∀ {R : Type} (n : ℕ), RandRealM R (ConvexBallQuery n d) (List (Fin n)))
      (graphAlg : ∀ {R : Type} (n : ℕ),
        RandRealM R (ConvexBallQuery n d) (SepTree (Fin n) × Vector (List (Fin n)) n)),
      (2 ≤ d → P.c = 1 - 1 / (d : ℝ)) ∧
      (∀ inst : ConvexKNeighborhoodInstance d B k,
        ∀ prog ∈ (sepAlg (R := ℝ) inst.n).support,
          let S := prog.eval (RealOp.honest (convexBallInput B inst.b))
          S.Nodup ∧
          IsSeparator (ballIntersectionGraph inst.b) P.s S.toFinset ∧
          (S.toFinset.card : ℝ) ≤ P.α * (inst.n : ℝ) ^ (1 - 1 / (d : ℝ))) ∧
      ExpectedCostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
        (fun inst : ConvexKNeighborhoodInstance d B k ↦ inst.n)
        (fun inst ↦ expectedQueries (convexBallInput B inst.b) (sepAlg (R := ℝ) inst.n)) ∧
      (∀ inst : ConvexKNeighborhoodInstance d B k,
        ∀ prog ∈ (graphAlg (R := ℝ) inst.n).support,
          let res := prog.eval (RealOp.honest (convexBallInput B inst.b))
          IsSepHierarchy (ballIntersectionGraph inst.b) P res.1 ∧
          (∀ u, (vget res.2 u).Nodup) ∧
          (∀ u v, v ∈ vget res.2 u ↔ (ballIntersectionGraph inst.b).Adj u v)) ∧
      ExpectedCostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))
        (fun inst : ConvexKNeighborhoodInstance d B k ↦ inst.n)
        (fun inst ↦ expectedQueries (convexBallInput B inst.b) (graphAlg (R := ℝ) inst.n)) := by
  intro CS ply P
  let sepDet : ∀ {R : Type} (n : ℕ), RealM R (ConvexBallQuery n d) (List (Fin n)) :=
    fun {R} n ↦
      let coordM : Fin n → Fin d → RealM R (ConvexBallQuery n d) R :=
        fun i a ↦ rQuery (.inl (i, a))
      let radM : Fin n → RealM R (ConvexBallQuery n d) R := fun i ↦ rQuery (.inr (.inl i))
      let distM : Fin n → Fin n → RealM R (ConvexBallQuery n d) R :=
        fun u v ↦ rQuery (.inr (.inr (u, v)))
      geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM
  let graphDet : ∀ {R : Type} (n : ℕ),
      RealM R (ConvexBallQuery n d) (SepTree (Fin n) × Vector (List (Fin n)) n) :=
    fun {R} n ↦
      let coordM : Fin n → Fin d → RealM R (ConvexBallQuery n d) R :=
        fun i a ↦ rQuery (.inl (i, a))
      let radM : Fin n → RealM R (ConvexBallQuery n d) R := fun i ↦ rQuery (.inr (.inl i))
      let distM : Fin n → Fin n → RealM R (ConvexBallQuery n d) R :=
        fun u v ↦ rQuery (.inr (.inr (u, v)))
      buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM
  let sepAlg : ∀ {R : Type} (n : ℕ), RandRealM R (ConvexBallQuery n d) (List (Fin n)) :=
    fun {R} n ↦ PMF.pure (sepDet (R := R) n)
  let graphAlg : ∀ {R : Type} (n : ℕ),
      RandRealM R (ConvexBallQuery n d) (SepTree (Fin n) × Vector (List (Fin n)) n) :=
    fun {R} n ↦ PMF.pure (graphDet (R := R) n)
  have hply_of : ∀ inst : ConvexKNeighborhoodInstance d B k, ballPly inst.b ≤ ply := fun inst ↦ by
    have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h := lemma_ply_normed (E := ConvexDistSpace B) inst.hk
    rw [finrank_convexDistSpace, finrank_euclideanSpace_fin] at h
    exact h.1.trans h.2
  refine ⟨sepAlg, graphAlg, fun h2 ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [geoSepParams_c]; exact geoSepExp_of_two_le h2
  · intro inst prog hmem
    rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := convexBall_oracle_props hd B inst.b
    obtain ⟨hnd, hsep, hcard, _⟩ := geoSepRootM_spec_and_cost (convexBallInput B inst.b) hd CS
      (hply_of inst) inst.hpos hc hcB hd_ev hdB hr_ev hrB
    rw [geoSepParams_s, geoSepParams_α]
    exact ⟨hnd, hsep, hcard⟩
  · refine expectedCostIsBigO_linear (C := geoSepStepConst d CS.gridK (max 1 ply) 1 1 1 + 1)
      (by linarith [geoSepStepConst_nonneg d CS.gridK (max 1 ply) 1 1 1]) ?_
    intro inst
    rw [expectedQueries_pure]
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := convexBall_oracle_props hd B inst.b
    exact (geoSepRootM_spec_and_cost (convexBallInput B inst.b) hd CS
      (hply_of inst) inst.hpos hc hcB hd_ev hdB hr_ev hrB).2.2.2
  · intro inst prog hmem
    rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := convexBall_oracle_props hd B inst.b
    obtain ⟨hT, hnd, hmem', _⟩ := buildOverlapGraphM_spec_and_cost (convexBallInput B inst.b) hd CS
      (hply_of inst) inst.hpos hc hcB hd_ev hdB hr_ev hrB
    exact ⟨hT, hnd, hmem'⟩
  · refine expectedCostIsBigO_nlogn
      (C := buildOverlapGraphConst d CS.gridK ply 1 1 1 CS.five_le_gridK)
      (buildOverlapGraphConst_nonneg d CS.gridK ply 1 1 1 CS.five_le_gridK) ?_
    intro inst
    rw [expectedQueries_pure]
    obtain ⟨hc, hcB, hd_ev, hdB, hr_ev, hrB⟩ := convexBall_oracle_props hd B inst.b
    exact (buildOverlapGraphM_spec_and_cost (convexBallInput B inst.b) hd CS
      (hply_of inst) inst.hpos hc hcB hd_ev hdB hr_ev hrB).2.2.2

end HeadlineGeometricSeparators

end Papers.arxiv_1607_02184
