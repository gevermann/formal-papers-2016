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

public import Papers.arxiv_1607_02184.AllNearestNeighbors
public import Papers.arxiv_1607_02184.CubicAlgorithm
public import Papers.arxiv_1607_02184.GeometricSeparators
public import Papers.arxiv_1607_02184.LowerBoundedRadii
public import Papers.arxiv_1607_02184.SeparatorMatching
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subquadratic Algorithm for Low-Dimensional Euclidean & Convex Distance Spaces (Theorem 28)

Formalizes Section 6.5 (`main.tex:515-531`) of David Eppstein, *"Maximizing the Sum of Radii of
Disjoint Balls or Disks"* (`arXiv:1607.02184`), combining:

1. Vaidya's all-nearest-neighbors algorithm (`allNearestNeighborsM`, `O(n log^2 n)`),
2. Geometric separator-hierarchy and overlap-graph construction (`buildOverlapGraphM`,
   `O(n log n)`, Lemmas 24 & 27),
3. Bipartite double-cover separator matching (`doubleCoverMatchingM`, `O(n^{2 - 1/d})`, Lemma 17),
   and
4. Linear-time radius recovery (`clampedAvgRadiiM`, `O(n)`, repaired Lemma 10)

to obtain a deterministic `O(n^{2 - 1/d})` Real-RAM algorithm in `EuclideanSpace ℝ (Fin d)`
(`d ≥ 2`) and a randomized `O(n^{2 - 1/d})` expected-time Real-RAM algorithm in any
`d`-dimensional convex distance space `ConvexDistSpace B` (`d ≥ 2`).

Also records unconditional non-degenerate intended-domain joint-hypothesis witnesses for the
paper's headline theorems (`theorem_euclidean_max_radii`, `lemma_deterministic_separator`,
`lemma_cdf_separator`, `theorem_lower_bounded_radii`, `theorem_dual`, `theorem_cubic`).

## Main definitions

* `nngAdjM`: constant-time nearest-neighbor overlap adjacency test in `RealM`.
* `geoMaxRadiiM`: end-to-end subquadratic Real-RAM radius-sum solver for any `CoordSpace d E`.
* `EuclidPointQuery`, `euclidPointInput`, `EuclidPointInstance`: Euclidean point-set oracle and
  instance bundle.
* `ConvexPointQuery`, `convexPointInput`, `ConvexPointInstance`: convex-distance-function point-set
  oracle and instance bundle.

## Main results

* `geoMaxRadiiM_spec_and_cost`: exact `IsMaxRadiusSum p` optimality and `O(n^{2 - 1/d})` query
  bound for any `CoordSpace d E` with `2 ≤ d`.
* `theorem_euclidean_max_radii`: **Theorem 28** (`main.tex:519-522`).
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Nearest-Neighbor Overlap Oracle & End-to-End Geometric Solver -/

section GeoSolver

/-- Constant-time adjacency test for the nearest-neighbor overlap graph `𝒩` given exact
nearest-neighbor radii `est` and pairwise distance oracle `distM`. -/
def nngAdjM {R Q : Type} {n : ℕ} (est : Vector R n)
    (distM : Fin n → Fin n → RealM R Q R) (i j : Fin n) : RealM R Q Bool :=
  if i = j then pure false
  else do
    let d ← distM i j
    let s ← rAdd (vget est i) (vget est j)
    rLe d s

private theorem nngAdjM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n Bd : ℕ}
    {X : Type*} [PseudoMetricSpace X] {p : Fin n → X}
    [DecidableRel (nearestNeighborOverlapGraph p).Adj]
    {est : Vector ℝ n} (hest : ∀ i, vget est i = nearestNeighborDist p i)
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (p u) (p v))
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    (i j : Fin n) :
    (nngAdjM est distM i j).eval (RealOp.honest inp) =
      decide ((nearestNeighborOverlapGraph p).Adj i j) ∧
    (nngAdjM est distM i j).countQueries (RealOp.honest inp) ≤ Bd + 2 := by
  unfold nngAdjM
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [ite_eq_right hij, FreeM.eval_bind, hd_ev, eval_rAdd, eval_rLe, hest,
      FreeM.countQueries_bind, cost_rAdd, cost_rLe]
    refine ⟨?_, ?_⟩
    · rw [decide_eq_decide]
      simp [nearestNeighborOverlapGraph_adj, hij]
    · have h1 := hdB i j
      omega

/-- End-to-end subquadratic Real-RAM algorithm for maximum-radius-sum disjoint balls in any
`d`-dimensional `CoordSpace d E` (`main.tex:524-531`). -/
noncomputable def geoMaxRadiiM {Q : Type} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (P : SepParams) (ml mu gridK : ℕ)
    (coordM : Fin n → Fin d → RealM ℝ Q ℝ)
    (distM : Fin n → Fin n → RealM ℝ Q ℝ) : RealM ℝ Q (Vector ℝ n) := do
  let est ← allNearestNeighborsM hn hd ml mu coordM distM
  let radM : Fin n → RealM ℝ Q ℝ := fun i ↦ pure (vget est i)
  let og ← buildOverlapGraphM P.p₀ gridK mu coordM distM radM
  let res ← doubleCoverMatchingM P og.1 (nngAdjM est distM) distM
  clampedAvgRadiiM distM (vget res.1) (vget res.2.1) (vget res.2.2)

/-- Explicit nonnegative constant factor in the `O(n^{2 - 1/d})` query bound of `geoMaxRadiiM`. -/
noncomputable def geoMaxRadiiConst (d gridK ML MU ply Bc Bd : ℕ) (hK : 5 ≤ gridK) : ℝ :=
  let P := geoSepParams d gridK ply hK
  17 * vaidyaConst d ML MU Bc Bd +
  5 * buildOverlapGraphConst d gridK ply Bc Bd 0 hK +
  max 0 (doubleCoverMatchConst P (2 * Bd + 2)) +
  ((Bd + 14 : ℕ) : ℝ)

theorem geoMaxRadiiConst_nonneg (d gridK ML MU ply Bc Bd : ℕ) (hK : 5 ≤ gridK) :
    0 ≤ geoMaxRadiiConst d gridK ML MU ply Bc Bd hK := by
  unfold geoMaxRadiiConst
  have h1 := vaidyaConst_nonneg d ML MU Bc Bd
  have h2 := buildOverlapGraphConst_nonneg d gridK ply Bc Bd 0 hK
  have h3 : 0 ≤ max (0 : ℝ) (doubleCoverMatchConst (geoSepParams d gridK ply hK) (2 * Bd + 2)) :=
    le_max_left _ _
  positivity

private theorem mul_log_sq_le_rpow {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    linarith
  have hrpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hn_pos.le _
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    nlinarith [sq_nonneg (4 * (n : ℝ) ^ ((1 : ℝ) / 4) - Real.log (n : ℝ))]
  have hrpow_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hmul : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hexp : (3 : ℝ) / 2 ≤ 2 - 1 / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiv : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  have hrpow_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  rw [hrpow_sq] at hsq
  have h1 : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) * (16 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hsq hn_pos.le
  linarith

private theorem mul_log_le_rpow {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (n : ℝ) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    linarith
  have hmul : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((5 : ℝ) / 4) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hexp : (5 : ℝ) / 4 ≤ 2 - 1 / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiv : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  have hrpow_le : (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hlog_le hn_pos.le
  linarith

private theorem exists_perm_in_NNG {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (p : Fin n → X) (hn : 2 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (nearestNeighborOverlapGraph p).Adj i (σ i) := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨C, _, _⟩ := exists_minCycleCover_in_NNG p hcard
  obtain ⟨M, hM, _, _⟩ := lemma_cover2match_surjective C (edgeDist p)
  obtain ⟨σ, hσ⟩ := exists_eq_permMatching hM
  refine ⟨σ, fun i ↦ ?_⟩
  have hmem : (i, σ i) ∈ M := hσ ▸ (mem_permMatching (σ := σ)).mpr rfl
  exact (bipartiteDoubleCoverAdj_eq_true_iff_adj _ i (σ i)).mp (hM.1.1 _ hmem)

/-- Correctness and `O(n^{2 - 1/d})` Real-RAM query-cost theorem for `geoMaxRadiiM` in any
`CoordSpace d E` with `2 ≤ d`. -/
theorem geoMaxRadiiM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d ply Bc Bd : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} (hinj : Function.Injective p)
    (hply : ballPly (nearestNeighborBalls p (by simpa using hn)) ≤ ply)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (p v) a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (p u) (p v))
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd) :
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    let out := (geoMaxRadiiM hn (by omega) P CS.ML CS.MU CS.gridK coordM distM).eval
      (RealOp.honest inp)
    IsMaxRadiusSum p (vget out) ∧
    ((geoMaxRadiiM hn (by omega) P CS.ML CS.MU CS.gridK coordM distM).countQueries
      (RealOp.honest inp) : ℝ) ≤
      geoMaxRadiiConst d CS.gridK CS.ML CS.MU ply Bc Bd CS.five_le_gridK *
        (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let P := geoSepParams d CS.gridK ply CS.five_le_gridK
  let b := nearestNeighborBalls p hcard
  have hpos : ∀ i, 0 < (b i).radius := nearestNeighborBalls_radius_pos hcard hinj
  have hG_eq : ballIntersectionGraph b = nearestNeighborOverlapGraph p :=
    ballIntersectionGraph_nearestNeighborBalls p hcard
  -- 1. All-nearest-neighbors phase (`Vaidya`)
  obtain ⟨hest_eq, hest_cost⟩ :=
    allNearestNeighborsM_spec_and_cost (Q := Q) inp hn hd1 CS hinj hc_ev hcB hd_ev hdB
  set est := (allNearestNeighborsM hn hd1 CS.ML CS.MU coordM distM).eval (RealOp.honest inp)
  have hest_ev : (allNearestNeighborsM hn hd1 CS.ML CS.MU coordM distM).eval
      (RealOp.honest inp) = est := rfl
  let radM : Fin n → RealM ℝ Q ℝ := fun i ↦ pure (vget est i)
  have hrad_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius := fun v ↦ by
    simpa [radM, b] using hest_eq v
  have hrad_B : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ 0 := fun _ ↦ by
    simp [radM]
  -- 2. Geometric separator hierarchy and overlap graph phase
  obtain ⟨hT_b, _, _, hog_cost⟩ :=
    buildOverlapGraphM_spec_and_cost (Q := Q) inp hd1 CS hply hpos
      (fun v a ↦ by simpa [b] using hc_ev v a) hcB
      (fun u v ↦ by simpa [b] using hd_ev u v) hdB
      hrad_ev hrad_B
  set og := (buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).eval (RealOp.honest inp)
  have hog_ev : (buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).eval
      (RealOp.honest inp) = og := rfl
  have hT_nng : IsSepHierarchy (nearestNeighborOverlapGraph p) P og.1 := hG_eq ▸ hT_b
  -- 3. Bipartite double-cover matching phase
  have hadj_ev : ∀ i j, (nngAdjM est distM i j).eval (RealOp.honest inp) =
      decide ((nearestNeighborOverlapGraph p).Adj i j) := fun i j ↦
    (nngAdjM_spec_and_cost inp hest_eq hd_ev hdB i j).1
  have hadj_B : ∀ i j, (nngAdjM est distM i j).countQueries (RealOp.honest inp) +
      (distM i j).countQueries (RealOp.honest inp) ≤ 2 * Bd + 2 := fun i j ↦ by
    have h1 := (nngAdjM_spec_and_cost inp hest_eq hd_ev hdB i j).2
    have h2 := hdB i j
    omega
  obtain ⟨σ₀, hσ₀_eq, hM_σ₀, hfeas_σ₀, htight_σ₀⟩ :=
    doubleCoverMatchingM_spec (Q := Q) inp hT_nng (fun _ _ ↦ dist_nonneg)
      (nngAdjM est distM) hadj_ev distM hd_ev (exists_perm_in_NNG p hn)
  have hdc_cost :=
    doubleCoverMatchingM_cost (Q := Q) inp hT_nng (fun _ _ ↦ dist_nonneg)
      (nngAdjM est distM) hadj_ev distM hd_ev hadj_B (by omega : 1 ≤ n)
  set res := (doubleCoverMatchingM P og.1 (nngAdjM est distM) distM).eval (RealOp.honest inp)
  have hres_ev : (doubleCoverMatchingM P og.1 (nngAdjM est distM) distM).eval
      (RealOp.honest inp) = res := rfl
  -- 4. Linear-time radius recovery phase
  have hperm_fun : vget res.1 = σ₀ := funext hσ₀_eq
  have hrad_ok : IsMaxRadiusSum p (vget ((clampedAvgRadiiM distM (vget res.1)
      (vget res.2.1) (vget res.2.2)).eval (RealOp.honest inp))) := by
    rw [hperm_fun]
    exact clampedAvgRadiiM_correct inp hn le_rfl hM_σ₀ hfeas_σ₀ htight_σ₀ hd_ev
  have hrec_cost := clampedAvgRadiiM_cost inp hdB (vget res.1) (vget res.2.1) (vget res.2.2)
  -- Combine evaluation and total cost
  have heval : (geoMaxRadiiM hn hd1 P CS.ML CS.MU CS.gridK coordM distM).eval (RealOp.honest inp) =
      (clampedAvgRadiiM distM (vget res.1) (vget res.2.1) (vget res.2.2)).eval
        (RealOp.honest inp) := by
    unfold geoMaxRadiiM
    rw [FreeM.eval_bind, hest_ev, FreeM.eval_bind, hog_ev, FreeM.eval_bind, hres_ev]
  have hcq : (geoMaxRadiiM hn hd1 P CS.ML CS.MU CS.gridK coordM distM).countQueries
        (RealOp.honest inp) =
      (allNearestNeighborsM hn hd1 CS.ML CS.MU coordM distM).countQueries (RealOp.honest inp) +
      ((buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).countQueries (RealOp.honest inp) +
      ((doubleCoverMatchingM P og.1 (nngAdjM est distM) distM).countQueries (RealOp.honest inp) +
      (clampedAvgRadiiM distM (vget res.1) (vget res.2.1) (vget res.2.2)).countQueries
        (RealOp.honest inp))) := by
    unfold geoMaxRadiiM
    rw [FreeM.countQueries_bind, hest_ev, FreeM.countQueries_bind, hog_ev,
      FreeM.countQueries_bind, hres_ev]
  refine ⟨?_, ?_⟩
  · rw [heval]; exact hrad_ok
  · have hPc : P.c = 1 - 1 / (d : ℝ) := by
      dsimp only [P]; rw [geoSepParams_c]; exact geoSepExp_of_two_le hd
    have h1Pc : 1 + P.c = 2 - 1 / (d : ℝ) := by rw [hPc]; ring
    rw [h1Pc] at hdc_cost
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hmax_eq : max (2 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right hnR
    rw [hmax_eq] at hest_cost hog_cost
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hexp_ge1 : (1 : ℝ) ≤ 2 - 1 / (d : ℝ) := by
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
      linarith
    have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) :=
      Real.one_le_rpow hn1 (by linarith)
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hexp_ge1
    have hlog2 := mul_log_sq_le_rpow hn hd
    have hlog1 := mul_log_le_rpow hn hd
    have hc1_nn := vaidyaConst_nonneg d CS.ML CS.MU Bc Bd
    have hc2_nn := buildOverlapGraphConst_nonneg d CS.gridK ply Bc Bd 0 CS.five_le_gridK
    have ht1 : ((allNearestNeighborsM hn hd1 CS.ML CS.MU coordM distM).countQueries
          (RealOp.honest inp) : ℝ) ≤
        17 * vaidyaConst d CS.ML CS.MU Bc Bd * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      have hsub : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 1 ≤ 17 * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hc1_nn
      linarith
    have ht2 : ((buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).countQueries
          (RealOp.honest inp) : ℝ) ≤
        5 * buildOverlapGraphConst d CS.gridK ply Bc Bd 0 CS.five_le_gridK *
          (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      have hsub : (n : ℝ) * Real.log (n : ℝ) + 1 ≤ 5 * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hc2_nn
      linarith
    have ht3 : ((doubleCoverMatchingM P og.1 (nngAdjM est distM) distM).countQueries
          (RealOp.honest inp) : ℝ) ≤
        max 0 (doubleCoverMatchConst P (2 * Bd + 2)) * (n : ℝ) ^ (2 - 1 / (d : ℝ)) :=
      hdc_cost.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (by positivity) _))
    have ht4 : ((clampedAvgRadiiM distM (vget res.1) (vget res.2.1) (vget res.2.2)).countQueries
          (RealOp.honest inp) : ℝ) ≤
        ((Bd + 14 : ℕ) : ℝ) * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      have hr : ((clampedAvgRadiiM distM (vget res.1) (vget res.2.1) (vget res.2.2)).countQueries
            (RealOp.honest inp) : ℝ) ≤ ((Bd + 11 : ℕ) : ℝ) * (n : ℝ) + 3 := by
        exact_mod_cast hrec_cost
      have hBd_nn : (0 : ℝ) ≤ ((Bd + 11 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul : ((Bd + 11 : ℕ) : ℝ) * (n : ℝ) ≤
          ((Bd + 11 : ℕ) : ℝ) * (n : ℝ) ^ (2 - 1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_le_pow hBd_nn
      push_cast at hmul hr ⊢
      linarith
    rw [hcq]
    push_cast
    unfold geoMaxRadiiConst
    dsimp only [P] at ht3 ⊢
    linarith

end GeoSolver

/-! ### Headline Theorem 28 (`main.tex:519-522`) -/

section Theorem28

/-- Input-oracle query index for `n` points in `ℝ^d`: center coordinates only (Euclidean distances
are computed inside `RealM`, never queried). -/
abbrev EuclidPointQuery (n d : ℕ) : Type :=
  Fin n × Fin d

/-- Honest Real-RAM input oracle for `n` points in `ℝ^d`. -/
def euclidPointInput {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclidPointQuery n d → ℝ :=
  fun q ↦ p q.1 q.2

/-- Problem instance for Theorem 28 (Euclidean part): a finite set of `n ≥ 2` distinct points in
`d`-dimensional Euclidean space. -/
structure EuclidPointInstance (d : ℕ) where
  /-- Number of input points (`n ≥ 2`). -/
  n : ℕ
  hn : 2 ≤ n
  /-- Distinct input points in `d`-dimensional Euclidean space. -/
  p : Fin n → EuclideanSpace ℝ (Fin d)
  hinj : Function.Injective p

/-- Input-oracle query index for `n` points in a `d`-dimensional convex distance space
`ConvexDistSpace B`: point coordinates and pairwise convex distances. -/
abbrev ConvexPointQuery (n d : ℕ) : Type :=
  (Fin n × Fin d) ⊕ (Fin n × Fin n)

/-- Honest Real-RAM input oracle for `n` points in `ConvexDistSpace B`. -/
noncomputable def convexPointInput {n d : ℕ}
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d)))
    (p : Fin n → ConvexDistSpace B) : ConvexPointQuery n d → ℝ
  | .inl (i, a) => (p i).toPoint a
  | .inr (u, v) => dist (p u) (p v)

/-- Problem instance for Theorem 28 (convex-distance part): a finite set of `n ≥ 2` distinct points
in the `d`-dimensional convex distance space `ConvexDistSpace B`. -/
structure ConvexPointInstance (d : ℕ)
    (B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d))) where
  /-- Number of input points (`n ≥ 2`). -/
  n : ℕ
  hn : 2 ≤ n
  /-- Distinct input points in the convex distance space `ConvexDistSpace B`. -/
  p : Fin n → ConvexDistSpace B
  hinj : Function.Injective p

/-- **Theorem 28** (`main.tex:519-522`):
1. Given `n ≥ 2` distinct points in a Euclidean space of constant dimension `d ≥ 2`, a deterministic
   Real-RAM algorithm constructs a system of nonoverlapping balls centered at the points maximizing
   the sum of radii in time `O(n^{2 - 1/d})` (`CostIsBigO`).
2. For `n ≥ 2` distinct points in a `d`-dimensional metric space defined by a convex distance
   function (`ConvexDistSpace B`, `d ≥ 2`), a randomized Real-RAM algorithm solves the same problem
   in randomized expected time `O(n^{2 - 1/d})` (`ExpectedCostIsBigO`). -/
theorem theorem_euclidean_max_radii (d : ℕ) (hd : 2 ≤ d) :
    (∃ alg : ∀ (n : ℕ), RealM ℝ (EuclidPointQuery n d) (Vector ℝ n),
      (∀ inst : EuclidPointInstance d,
        IsMaxRadiusSum inst.p
          (vget ((alg inst.n).eval (RealOp.honest (euclidPointInput inst.p))))) ∧
      CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ)))
        (fun inst : EuclidPointInstance d ↦ inst.n)
        (fun inst ↦ (alg inst.n).countQueries
          (RealOp.honest (euclidPointInput inst.p)))) ∧
    (∀ B : CentrallySymmetricConvexBody (EuclideanSpace ℝ (Fin d)),
      ∃ alg : ∀ (n : ℕ), RandRealM ℝ (ConvexPointQuery n d) (Vector ℝ n),
        (∀ inst : ConvexPointInstance d B,
          ∀ prog ∈ (alg inst.n).support,
            IsMaxRadiusSum inst.p
              (vget (prog.eval (RealOp.honest (convexPointInput B inst.p))))) ∧
        ExpectedCostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ)))
          (fun inst : ConvexPointInstance d B ↦ inst.n)
          (fun inst ↦ expectedQueries (convexPointInput B inst.p) (alg inst.n))) := by
  have hd1 : 1 ≤ d := by omega
  have hexp_nn : 0 ≤ 2 - 1 / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  constructor
  · let CS := euclidCoordSpace d hd1
    let ply := 3 ^ d - 1
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    let alg : ∀ (n : ℕ), RealM ℝ (EuclidPointQuery n d) (Vector ℝ n) := fun n ↦
      if hn : 2 ≤ n then
        let coordM : Fin n → Fin d → RealM ℝ (EuclidPointQuery n d) ℝ :=
          fun i a ↦ rQuery (i, a)
        geoMaxRadiiM hn hd1 P CS.ML CS.MU CS.gridK coordM (euclidDistM coordM)
      else
        pure (Vector.replicate n 0)
    have hply_euclid : ∀ inst : EuclidPointInstance d,
        ballPly (nearestNeighborBalls inst.p (by simpa using inst.hn)) ≤ ply := fun inst ↦ by
      have h1 := lemma_ply hd1
        (nearestNeighborBalls_isOneNeighborhood inst.p (by simpa using inst.hn))
      simpa [ply] using h1.1.trans h1.2
    have hspec : ∀ inst : EuclidPointInstance d,
        IsMaxRadiusSum inst.p
          (vget ((alg inst.n).eval (RealOp.honest (euclidPointInput inst.p)))) ∧
        ((alg inst.n).countQueries (RealOp.honest (euclidPointInput inst.p)) : ℝ) ≤
          geoMaxRadiiConst d CS.gridK CS.ML CS.MU ply 1 (d * 6 + 2) CS.five_le_gridK *
            (inst.n : ℝ) ^ (2 - 1 / (d : ℝ)) := fun inst ↦ by
      have hcB : ∀ v a, (rQuery (R := ℝ) (Q := EuclidPointQuery inst.n d) (v, a)).countQueries
          (RealOp.honest (euclidPointInput inst.p)) ≤ 1 := fun _ _ ↦ by simp
      have hd_ev : ∀ u v, (euclidDistM (fun i a ↦ rQuery (R := ℝ)
          (Q := EuclidPointQuery inst.n d) (i, a)) u v).eval
          (RealOp.honest (euclidPointInput inst.p)) = dist (inst.p u) (inst.p v) := fun u v ↦
        eval_euclidDistM (euclidPointInput inst.p) (p := inst.p)
          (fun _ _ ↦ by simp [euclidPointInput]) u v
      have hdB : ∀ u v, (euclidDistM (fun i a ↦ rQuery (R := ℝ)
          (Q := EuclidPointQuery inst.n d) (i, a)) u v).countQueries
          (RealOp.honest (euclidPointInput inst.p)) ≤ d * 6 + 2 := fun u v ↦ by
        simpa using cost_euclidDistM (euclidPointInput inst.p) hcB u v
      simpa [alg, dite_eq_left inst.hn] using
        geoMaxRadiiM_spec_and_cost (euclidPointInput inst.p) inst.hn hd CS inst.hinj
          (hply_euclid inst)
          (fun _ _ ↦ by simp [euclidPointInput, CS, euclidCoordSpace_equiv_apply]) hcB hd_ev hdB
    refine ⟨alg, fun inst ↦ (hspec inst).1,
      costIsBigO_rpow
        (geoMaxRadiiConst_nonneg d CS.gridK CS.ML CS.MU ply 1 (d * 6 + 2) CS.five_le_gridK)
        hexp_nn (fun inst ↦ (hspec inst).2)⟩
  · intro B
    let CS := convexDistCoordSpace hd1 B
    let ply := 3 ^ d - 1
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    let detAlg : ∀ (n : ℕ), RealM ℝ (ConvexPointQuery n d) (Vector ℝ n) := fun n ↦
      if hn : 2 ≤ n then
        let coordM : Fin n → Fin d → RealM ℝ (ConvexPointQuery n d) ℝ :=
          fun i a ↦ rQuery (.inl (i, a))
        let distM : Fin n → Fin n → RealM ℝ (ConvexPointQuery n d) ℝ :=
          fun u v ↦ rQuery (.inr (u, v))
        geoMaxRadiiM hn hd1 P CS.ML CS.MU CS.gridK coordM distM
      else
        pure (Vector.replicate n 0)
    let alg : ∀ (n : ℕ), RandRealM ℝ (ConvexPointQuery n d) (Vector ℝ n) :=
      fun n ↦ PMF.pure (detAlg n)
    have hply_conv : ∀ inst : ConvexPointInstance d B,
        ballPly (nearestNeighborBalls inst.p (by simpa using inst.hn)) ≤ ply := fun inst ↦ by
      have _ : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      have h1 := lemma_ply_normed (E := ConvexDistSpace B)
        (nearestNeighborBalls_isOneNeighborhood inst.p (by simpa using inst.hn))
      rw [finrank_convexDistSpace, finrank_euclideanSpace_fin] at h1
      simpa [ply] using h1.1.trans h1.2
    have hspec : ∀ inst : ConvexPointInstance d B,
        IsMaxRadiusSum inst.p
          (vget ((detAlg inst.n).eval (RealOp.honest (convexPointInput B inst.p)))) ∧
        ((detAlg inst.n).countQueries (RealOp.honest (convexPointInput B inst.p)) : ℝ) ≤
          geoMaxRadiiConst d CS.gridK CS.ML CS.MU ply 1 1 CS.five_le_gridK *
            (inst.n : ℝ) ^ (2 - 1 / (d : ℝ)) := fun inst ↦ by
      simpa [detAlg, dite_eq_left inst.hn] using
        geoMaxRadiiM_spec_and_cost (convexPointInput B inst.p) inst.hn hd CS inst.hinj
          (hply_conv inst)
          (fun _ _ ↦ by simp [convexPointInput, CS, convexDistCoordSpace_equiv_apply])
          (fun _ _ ↦ by simp)
          (fun _ _ ↦ by simp [convexPointInput])
          (fun _ _ ↦ by simp)
    refine ⟨alg, ?_, ?_⟩
    · intro inst prog hmem
      rw [PMF.mem_support_pure_iff] at hmem
      subst hmem
      exact (hspec inst).1
    · refine expectedCostIsBigO_rpow
        (geoMaxRadiiConst_nonneg d CS.gridK CS.ML CS.MU ply 1 1 CS.five_le_gridK)
        hexp_nn (fun inst ↦ ?_)
      rw [expectedQueries_pure]
      exact (hspec inst).2

end Theorem28

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate 3-point right-triangle configuration in `ℝ²`:
`p₀ = (0, 0)`, `p₁ = (2, 0)`, `p₂ = (0, 2)`. -/
private noncomputable def witnessTriangle2D : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  | ⟨1, _⟩ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
  | ⟨2, _⟩ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 2]

private theorem witnessTriangle2D_injective : Function.Injective witnessTriangle2D := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (
    have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) hij) 0
    have h1 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) hij) 1
    simp [witnessTriangle2D] at h0 h1)

private theorem witnessTriangle2D_dist_ge_two :
    ∀ i j : Fin 3, i ≠ j → 2 ≤ dist (witnessTriangle2D i) (witnessTriangle2D j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
       simp only [witnessTriangle2D, Real.dist_eq]
       rw [Real.le_sqrt (by norm_num) (by positivity)]
       norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])

/-- Joint intended-domain witness for `EuclidPointInstance 2` (Theorem 28, Euclidean case) and
`EuclidBallInstance 2 (3 ^ 2 - 1)` (Lemmas 20–24), on 3 non-collinear points in `ℝ²`. -/
theorem witness_euclid_nonvacuous :
    (∃ inst : EuclidPointInstance 2, inst.n = 3) ∧
    (∃ inst : EuclidBallInstance 2 (3 ^ 2 - 1), inst.n = 3) := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  refine ⟨⟨⟨3, by decide, witnessTriangle2D, witnessTriangle2D_injective⟩, rfl⟩, ?_⟩
  have h1 := lemma_ply (by decide : 1 ≤ 2)
    (nearestNeighborBalls_isOneNeighborhood witnessTriangle2D hcard)
  exact ⟨⟨3, nearestNeighborBalls witnessTriangle2D hcard, by simpa using h1.1.trans h1.2,
    nearestNeighborBalls_radius_pos hcard witnessTriangle2D_injective⟩, rfl⟩

/-- Joint intended-domain witness for `ConvexPointInstance 2 B` (Theorem 28, convex distance
function case) and `ConvexKNeighborhoodInstance 2 B 1` (Lemmas 25–27) for the closed Euclidean unit
ball `B` in `ℝ²`. -/
theorem witness_convex_nonvacuous :
    let B := unitBall_centrallySymmetricConvexBody (EuclideanSpace ℝ (Fin 2))
    (∃ inst : ConvexPointInstance 2 B, inst.n = 3) ∧
    (∃ inst : ConvexKNeighborhoodInstance 2 B 1, inst.n = 3) := by
  intro B
  let p : Fin 3 → ConvexDistSpace B := fun i ↦ ⟨witnessTriangle2D i⟩
  have hinj : Function.Injective p := fun i j h ↦
    witnessTriangle2D_injective (congrArg ConvexDistSpace.toPoint h)
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  exact ⟨⟨⟨3, by decide, p, hinj⟩, rfl⟩,
    ⟨⟨3, nearestNeighborBalls p hcard, nearestNeighborBalls_isOneNeighborhood p hcard,
      nearestNeighborBalls_radius_pos hcard hinj⟩, rfl⟩⟩

/-- Joint intended-domain witness for `theorem_lower_bounded_radii` (Theorem 29) on 3 non-collinear
points in `ℝ²` with positive lower bound `δ = 1 / 2` satisfying `∀ i ≠ j, 2 * δ ≤ d(p_i, p_j)`. -/
theorem witness_lower_bounded_nonvacuous :
    ∃ (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (r : Fin 3 → ℝ),
      Function.Injective p ∧
      IsMaxLowerBoundedRadiusSum p (1 / 2) r ∧
      ∀ i, (1 / 2 : ℝ) ≤ r i := by
  have hδ : ∀ i j : Fin 3, i ≠ j → 2 * (1 / 2 : ℝ) ≤ dist (witnessTriangle2D i)
      (witnessTriangle2D j) := fun i j hij ↦ by
    have := witnessTriangle2D_dist_ge_two i j hij
    linarith
  let _ : PseudoMetricSpace (Fin 3) := lowerBoundPseudoMetricSpace hδ
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  obtain ⟨rStar, _, hrStar, _, _⟩ :=
    exists_maxRadiusSum_and_minCycleCover (X := Fin 3) (id : Fin 3 → Fin 3) hcard
  have hopt := (theorem_lower_bounded_radii (p := witnessTriangle2D) (δ := 1 / 2)
    (by norm_num) hδ rStar).mp hrStar
  exact ⟨witnessTriangle2D, fun i ↦ rStar i + 1 / 2, witnessTriangle2D_injective, hopt,
    (isLowerBoundedNonoverlappingRadii_iff.mp (isMaxLowerBoundedRadiusSum_iff.mp hopt).1).1⟩

end NonVacuityWitnesses

end Papers.arxiv_1607_02184
