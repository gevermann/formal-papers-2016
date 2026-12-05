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

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Maximizing the Sum of Radii of Disjoint Balls or Disks

Core definitions for David Eppstein, *"Maximizing the Sum of Radii of Disjoint Balls or Disks"*
(`arXiv:1607.02184`, `main.tex`).

## Main definitions

* `MetricBall`, `MetricBall.contains`, `MetricBall.Overlaps`, `MetricBall.Nonoverlapping`,
  `MetricBall.Touches`: metric balls and pairwise relations (Definition 1, `main.tex:49-53`).
* `IsNonoverlappingRadii`, `radiusSum`, `IsMaxRadiusSum`: primal radius-sum optimization problem
  (`main.tex:148-155`).
* `edgeDist`, `vertexWeight`, `IsDualFeasible`, `IsDualExact`, `dualObjective`: dual linear program
  (`main.tex:157-169`).
* `CycleCover`, `CycleCover.weight`, `IsMinCycleCover`: cycle covers of weighted graphs
  (Definition 3, `main.tex:178-181`).
* `touchingGraph`: touching graph of a ball system (Definition 5, `main.tex:204-206`).
* `bipartiteDoubleCover`: bipartite double cover `2G`, referencing Mathlib's
  `SimpleGraph.bipartiteDoubleCover` (Definition 7, `main.tex:233-235`).
* `nearestNeighborDist`, `nearestNeighborOverlapGraph`: nearest-neighbor distance `δ_i` and
  nearest-neighbor overlap graph `𝒩` (Definitions 12–13, `main.tex:345-355`).
* `IsSeparator`: balanced `s`-separators (Definition 16, `main.tex:388-392`).
* `IsKNeighborhoodSystem`, `ballPlyAt`, `HasBoundedPly`, `ballPly`, `IsKissingConfig`,
  `kissingNumber`, `ballIntersectionGraph`, `graphDegeneracy`: low-ply neighborhood systems,
  kissing numbers, and graph degeneracy (Definitions 18, 19, 21, `main.tex:447-469`).
-/

public section

namespace Papers.arxiv_1607_02184

open Finset

/-! ### Section 1: Metric Balls and Pairwise Relations (`main.tex:49-53`) -/

/-- A metric ball `(c, r)` consists of a center `c` in a metric space and a nonnegative real
radius `r ≥ 0` (Definition 1, `main.tex:49-53`). -/
@[ext]
structure MetricBall (X : Type*) where
  /-- Center point of the ball. -/
  center : X
  /-- Radius of the ball. -/
  radius : ℝ
  /-- Nonnegativity of the radius. -/
  nonneg : 0 ≤ radius

namespace MetricBall

variable {X : Type*}

/-- A ball `(c, r)` contains a point `p` if `dist c p < r` (`main.tex:50`). -/
def contains [Dist X] (b : MetricBall X) (p : X) : Prop :=
  dist b.center p < b.radius

/-- Two balls overlap when their sum of radii exceeds the center distance (`main.tex:51`). -/
def Overlaps [Dist X] (b₁ b₂ : MetricBall X) : Prop :=
  dist b₁.center b₂.center < b₁.radius + b₂.radius

/-- Two balls are nonoverlapping when their sum of radii is at most the center distance
(`main.tex:51`). -/
def Nonoverlapping [Dist X] (b₁ b₂ : MetricBall X) : Prop :=
  b₁.radius + b₂.radius ≤ dist b₁.center b₂.center

/-- Two balls touch when their sum of radii equals the center distance (`main.tex:52`). -/
def Touches [Dist X] (b₁ b₂ : MetricBall X) : Prop :=
  b₁.radius + b₂.radius = dist b₁.center b₂.center

theorem contains_iff [Dist X] {b : MetricBall X} {p : X} :
    b.contains p ↔ dist b.center p < b.radius :=
  Iff.rfl

theorem overlaps_iff [Dist X] {b₁ b₂ : MetricBall X} :
    b₁.Overlaps b₂ ↔ dist b₁.center b₂.center < b₁.radius + b₂.radius :=
  Iff.rfl

theorem nonoverlapping_iff [Dist X] {b₁ b₂ : MetricBall X} :
    b₁.Nonoverlapping b₂ ↔ b₁.radius + b₂.radius ≤ dist b₁.center b₂.center :=
  Iff.rfl

theorem touches_iff [Dist X] {b₁ b₂ : MetricBall X} :
    b₁.Touches b₂ ↔ b₁.radius + b₂.radius = dist b₁.center b₂.center :=
  Iff.rfl

theorem not_overlaps_iff_nonoverlapping [Dist X] {b₁ b₂ : MetricBall X} :
    ¬ b₁.Overlaps b₂ ↔ b₁.Nonoverlapping b₂ :=
  not_lt

theorem Touches.nonoverlapping [Dist X] {b₁ b₂ : MetricBall X} (h : b₁.Touches b₂) :
    b₁.Nonoverlapping b₂ :=
  le_of_eq h

theorem Nonoverlapping.symm [PseudoMetricSpace X] {b₁ b₂ : MetricBall X}
    (h : b₁.Nonoverlapping b₂) : b₂.Nonoverlapping b₁ := by
  rw [nonoverlapping_iff, add_comm, dist_comm]
  exact h

theorem Touches.symm [PseudoMetricSpace X] {b₁ b₂ : MetricBall X}
    (h : b₁.Touches b₂) : b₂.Touches b₁ := by
  rw [touches_iff, add_comm, dist_comm]
  exact h

end MetricBall

/-! ### Section 3: Primal LP, Dual LP, Cycle Covers, and Touching Graph -/

section PrimalDual

variable {ι X : Type*}

/-- A radius assignment `r : ι → ℝ` defines a system of nonoverlapping metric balls centered at
`p : ι → X` if every radius is nonnegative and `r i + r j ≤ dist (p i) (p j)` for all `i ≠ j`
(`main.tex:148-155`). -/
def IsNonoverlappingRadii [Dist X] (p : ι → X) (r : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∀ i j, i ≠ j → r i + r j ≤ dist (p i) (p j)

theorem isNonoverlappingRadii_iff [Dist X] {p : ι → X} {r : ι → ℝ} :
    IsNonoverlappingRadii p r ↔
      (∀ i, 0 ≤ r i) ∧ ∀ i j, i ≠ j → r i + r j ≤ dist (p i) (p j) :=
  Iff.rfl

/-- Convert a nonoverlapping radius assignment into a family of `MetricBall`s. -/
def toMetricBalls [Dist X] (p : ι → X) {r : ι → ℝ} (hr : IsNonoverlappingRadii p r) (i : ι) :
    MetricBall X :=
  ⟨p i, r i, hr.1 i⟩

theorem toMetricBalls_nonoverlapping [Dist X] {p : ι → X} {r : ι → ℝ}
    (hr : IsNonoverlappingRadii p r) {i j : ι} (hij : i ≠ j) :
    (toMetricBalls p hr i).Nonoverlapping (toMetricBalls p hr j) :=
  hr.2 i j hij

/-- Total sum of radii `∑ i, r i` (`main.tex:149`). -/
def radiusSum [Fintype ι] (r : ι → ℝ) : ℝ :=
  ∑ i, r i

theorem radiusSum_eq_sum [Fintype ι] (r : ι → ℝ) : radiusSum r = ∑ i, r i := by
  rfl

/-- `r` achieves the maximum sum of radii among all nonoverlapping ball systems centered at `p`
(`main.tex:148-155`). -/
def IsMaxRadiusSum [Fintype ι] [Dist X] (p : ι → X) (r : ι → ℝ) : Prop :=
  IsNonoverlappingRadii p r ∧ ∀ r', IsNonoverlappingRadii p r' → radiusSum r' ≤ radiusSum r

theorem isMaxRadiusSum_iff [Fintype ι] [Dist X] {p : ι → X} {r : ι → ℝ} :
    IsMaxRadiusSum p r ↔
      IsNonoverlappingRadii p r ∧ ∀ r', IsNonoverlappingRadii p r' → radiusSum r' ≤ radiusSum r :=
  Iff.rfl

/-- The zero radius assignment is always nonoverlapping in a pseudometric space. -/
theorem isNonoverlappingRadii_zero [PseudoMetricSpace X] (p : ι → X) :
    IsNonoverlappingRadii p 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩

/-- Edge length `d(p_i, p_j)` lifted to unordered pairs `Sym2 ι`. -/
def edgeDist [PseudoMetricSpace X] (p : ι → X) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j ↦ dist (p i) (p j), fun _ _ ↦ dist_comm _ _⟩

@[simp]
theorem edgeDist_mk [PseudoMetricSpace X] (p : ι → X) (i j : ι) :
    edgeDist p s(i, j) = dist (p i) (p j) := by
  rfl

theorem edgeDist_nonneg [PseudoMetricSpace X] (p : ι → X) (e : Sym2 ι) :
    0 ≤ edgeDist p e := by
  induction e using Sym2.ind with
  | _ i j => exact dist_nonneg

theorem edgeDist_diag [PseudoMetricSpace X] (p : ι → X) (i : ι) :
    edgeDist p s(i, i) = 0 :=
  dist_self (p i)

/-- Total incident edge weight at vertex `i` for an unordered-pair weight function `w`
(`main.tex:161`). -/
def vertexWeight [Fintype ι] [DecidableEq ι] (w : Sym2 ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ univ.erase i, w s(i, j)

theorem vertexWeight_eq [Fintype ι] [DecidableEq ι] (w : Sym2 ι → ℝ) (i : ι) :
    vertexWeight w i = ∑ j ∈ univ.erase i, w s(i, j) := by
  rfl

/-- Feasibility for the dual linear program: `w` vanishes on diagonal pairs, is nonnegative, and
has total incident edge weight at least `1` at every vertex (`main.tex:157-162`). -/
def IsDualFeasible [Fintype ι] [DecidableEq ι] (w : Sym2 ι → ℝ) : Prop :=
  (∀ e, e.IsDiag → w e = 0) ∧ (∀ e, 0 ≤ w e) ∧ ∀ i, 1 ≤ vertexWeight w i

theorem isDualFeasible_iff [Fintype ι] [DecidableEq ι] {w : Sym2 ι → ℝ} :
    IsDualFeasible w ↔
      (∀ e, e.IsDiag → w e = 0) ∧ (∀ e, 0 ≤ w e) ∧ ∀ i, 1 ≤ vertexWeight w i :=
  Iff.rfl

/-- Exactness for the dual linear program: incident edge weights at every vertex total exactly `1`
(Lemma 2, `main.tex:165-169`). -/
def IsDualExact [Fintype ι] [DecidableEq ι] (w : Sym2 ι → ℝ) : Prop :=
  (∀ e, e.IsDiag → w e = 0) ∧ (∀ e, 0 ≤ w e) ∧ ∀ i, vertexWeight w i = 1

theorem isDualExact_iff [Fintype ι] [DecidableEq ι] {w : Sym2 ι → ℝ} :
    IsDualExact w ↔
      (∀ e, e.IsDiag → w e = 0) ∧ (∀ e, 0 ≤ w e) ∧ ∀ i, vertexWeight w i = 1 :=
  Iff.rfl

theorem IsDualExact.isDualFeasible [Fintype ι] [DecidableEq ι] {w : Sym2 ι → ℝ}
    (hw : IsDualExact w) : IsDualFeasible w :=
  ⟨hw.1, hw.2.1, fun i ↦ le_of_eq (hw.2.2 i).symm⟩

/-- Objective value `∑_e w_e d(e)` of the dual linear program (`main.tex:157`). -/
def dualObjective [Fintype ι] [PseudoMetricSpace X]
    (p : ι → X) (w : Sym2 ι → ℝ) : ℝ :=
  ∑ e : Sym2 ι, w e * edgeDist p e

theorem dualObjective_eq_sum [Fintype ι] [PseudoMetricSpace X]
    (p : ι → X) (w : Sym2 ι → ℝ) :
    dualObjective p w = ∑ e : Sym2 ι, w e * edgeDist p e := by
  rfl

/-- Optimality for the dual linear program (`main.tex:157-169`). -/
def IsDualOptimal [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    (p : ι → X) (w : Sym2 ι → ℝ) : Prop :=
  IsDualFeasible w ∧ ∀ w', IsDualFeasible w' → dualObjective p w ≤ dualObjective p w'

theorem isDualOptimal_iff [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    {p : ι → X} {w : Sym2 ι → ℝ} :
    IsDualOptimal p w ↔
      IsDualFeasible w ∧ ∀ w', IsDualFeasible w' → dualObjective p w ≤ dualObjective p w' :=
  Iff.rfl

/-- Fundamental double-counting identity for unordered-pair weights vanishing on the diagonal:
`∑_{e = {i, j}} w(e) (f i + f j) = ∑_i f i * vertexWeight w i`. -/
theorem sum_sym2_mul_add [Fintype ι] [DecidableEq ι] {w : Sym2 ι → ℝ}
    (hdiag : ∀ e, e.IsDiag → w e = 0) (f : ι → ℝ) :
    ∑ e : Sym2 ι, w e * Sym2.lift ⟨fun i j ↦ f i + f j, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ i : ι, f i * vertexWeight w i := by
  have h1 : ∀ i : ι, f i * vertexWeight w i = ∑ j : ι, f i * w s(i, j) := by
    intro i
    rw [vertexWeight_eq, mul_sum, ← Finset.add_sum_erase _ _ (mem_univ i)]
    have h0 : w s(i, i) = 0 := hdiag s(i, i) (Sym2.mk_isDiag_iff.mpr rfl)
    simp [h0]
  simp_rw [h1]
  have hdouble :
      2 * ∑ e : Sym2 ι, w e * Sym2.lift ⟨fun i j ↦ f i + f j, fun _ _ ↦ add_comm _ _⟩ e =
        ∑ i : ι, ∑ j : ι, w s(i, j) * (f i + f j) := by
    rw [← Fintype.sum_prod_type', mul_sum]
    have hpart :
        ∑ x : ι × ι, w s(x.1, x.2) * (f x.1 + f x.2) =
          ∑ e : Sym2 ι, ∑ x ∈ univ.filter (fun p : ι × ι ↦ s(p.1, p.2) = e),
            w s(x.1, x.2) * (f x.1 + f x.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ι ↦ s(p.1, p.2))
        (fun _ _ ↦ mem_univ _)]
    rw [hpart]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst hab
        have h0 : w s(a, a) = 0 := hdiag s(a, a) (Sym2.mk_isDiag_iff.mpr rfl)
        have hfib : (univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, a)) = {(a, a)} := by
          ext ⟨u, v⟩
          simp
        rw [hfib, Finset.sum_singleton]
        simp [h0]
      · have hfib : (univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp
        have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
        rw [hfib, Finset.sum_pair hne, Sym2.eq_swap]
        simp only [Sym2.lift_mk]
        ring
  have hsplit :
      ∑ i : ι, ∑ j : ι, w s(i, j) * (f i + f j) =
        2 * ∑ i : ι, ∑ j : ι, f i * w s(i, j) := by
    have hcomm :
        ∑ i : ι, ∑ j : ι, w s(i, j) * f j = ∑ i : ι, ∑ j : ι, f i * w s(i, j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Sym2.eq_swap, mul_comm]
    calc
      ∑ i : ι, ∑ j : ι, w s(i, j) * (f i + f j)
          = ∑ i : ι, ∑ j : ι, (w s(i, j) * f i + w s(i, j) * f j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : ι, ∑ j : ι, w s(i, j) * f i) + (∑ i : ι, ∑ j : ι, w s(i, j) * f j) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ i : ι, ∑ j : ι, f i * w s(i, j)) + (∑ i : ι, ∑ j : ι, f i * w s(i, j)) := by
            rw [hcomm]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = 2 * ∑ i : ι, ∑ j : ι, f i * w s(i, j) := by ring
  linarith

/-- Weak LP duality: every nonoverlapping radius assignment has total radius at most the objective
value of any feasible dual solution (`main.tex:148-162`). -/
theorem radiusSum_le_dualObjective [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    {p : ι → X} {r : ι → ℝ} {w : Sym2 ι → ℝ}
    (hr : IsNonoverlappingRadii p r) (hw : IsDualFeasible w) :
    radiusSum r ≤ dualObjective p w := by
  calc
    radiusSum r = ∑ i : ι, r i * 1 := by simp [radiusSum]
    _ ≤ ∑ i : ι, r i * vertexWeight w i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw.2.2 i) (hr.1 i)
    _ = ∑ e : Sym2 ι, w e * Sym2.lift ⟨fun i j ↦ r i + r j, fun _ _ ↦ add_comm _ _⟩ e :=
      (sum_sym2_mul_add hw.1 r).symm
    _ ≤ ∑ e : Sym2 ι, w e * edgeDist p e := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ i j =>
        by_cases hij : i = j
        · subst hij
          rw [hw.1 s(i, i) (Sym2.mk_isDiag_iff.mpr rfl)]
          simp
        · exact mul_le_mul_of_nonneg_left (hr.2 i j hij) (hw.2.1 s(i, j))

/-! ### Cycle Covers (Definition 3, `main.tex:178-181`) -/

/-- A cycle cover of a graph `G` is a multigraph using only edges of `G` in which every vertex has
degree exactly `2` (Definition 3, `main.tex:178-181`). -/
@[ext]
structure CycleCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Multiplicity of each unordered pair in the cycle cover. -/
  mult : Sym2 V → ℕ
  /-- Only edges of `G` may appear with positive multiplicity. -/
  mem_edgeSet : ∀ e, 0 < mult e → e ∈ G.edgeSet
  /-- Every vertex has exactly two incident edges (counted with multiplicity). -/
  degree_two : ∀ v : V, ∑ u ∈ univ.erase v, mult s(v, u) = 2

namespace CycleCover

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem mult_eq_zero_of_isDiag (C : CycleCover G) {e : Sym2 V} (he : e.IsDiag) :
    C.mult e = 0 := by
  by_contra hne
  have hmem := C.mem_edgeSet e (Nat.pos_of_ne_zero hne)
  exact G.not_isDiag_of_mem_edgeSet hmem he

theorem mult_le_two (C : CycleCover G) (e : Sym2 V) : C.mult e ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      rw [C.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl)]
      omega
    · have hv : v ∈ univ.erase u := mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩
      calc
        C.mult s(u, v) ≤ ∑ w ∈ univ.erase u, C.mult s(u, w) :=
          Finset.single_le_sum (f := fun w ↦ C.mult s(u, w)) (fun _ _ ↦ Nat.zero_le _) hv
        _ = 2 := C.degree_two u

/-- Total weight of a cycle cover counted with multiplicity (`main.tex:179`). -/
def weight (C : CycleCover G) (w : Sym2 V → ℝ) : ℝ :=
  ∑ e : Sym2 V, (C.mult e : ℝ) * w e

theorem weight_eq_sum (C : CycleCover G) (w : Sym2 V → ℝ) :
    C.weight w = ∑ e : Sym2 V, (C.mult e : ℝ) * w e := by
  rfl

/-- Half of a cycle cover's edge multiplicities forms an exact dual LP solution. -/
noncomputable def halfDual (C : CycleCover G) : Sym2 V → ℝ :=
  fun e ↦ (C.mult e : ℝ) / 2

theorem isDualExact_halfDual (C : CycleCover G) : IsDualExact C.halfDual := by
  refine ⟨fun e he ↦ ?_, fun e ↦ div_nonneg (Nat.cast_nonneg _) (by norm_num), fun v ↦ ?_⟩
  · simp [halfDual, C.mult_eq_zero_of_isDiag he]
  · rw [vertexWeight_eq]
    simp only [halfDual, ← Finset.sum_div, ← Nat.cast_sum, C.degree_two v]
    norm_num

theorem dualObjective_halfDual [PseudoMetricSpace X] (p : V → X) (C : CycleCover G) :
    dualObjective p C.halfDual = C.weight (edgeDist p) / 2 := by
  rw [dualObjective_eq_sum, weight_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ ↦ by simp only [halfDual]; ring

/-- Weak duality between radii and cycle covers: `radiusSum r ≤ C.weight (edgeDist p) / 2`. -/
theorem radiusSum_le_half_weight [PseudoMetricSpace X] {p : V → X} {r : V → ℝ}
    (hr : IsNonoverlappingRadii p r) (C : CycleCover G) :
    radiusSum r ≤ C.weight (edgeDist p) / 2 := by
  rw [← dualObjective_halfDual p C]
  exact radiusSum_le_dualObjective hr C.isDualExact_halfDual.isDualFeasible

/-- Embed a cycle cover of a subgraph `H ≤ G` into `G`. -/
def mapMono {H : SimpleGraph V} (hHG : H ≤ G) (C : CycleCover H) : CycleCover G where
  mult := C.mult
  mem_edgeSet e he := SimpleGraph.edgeSet_mono hHG (C.mem_edgeSet e he)
  degree_two := C.degree_two

@[simp]
theorem mapMono_mult {H : SimpleGraph V} (hHG : H ≤ G) (C : CycleCover H) (e : Sym2 V) :
    (C.mapMono hHG).mult e = C.mult e := by
  rfl

@[simp]
theorem weight_mapMono {H : SimpleGraph V} (hHG : H ≤ G) (C : CycleCover H) (w : Sym2 V → ℝ) :
    (C.mapMono hHG).weight w = C.weight w := by
  rfl

end CycleCover

/-- A minimum cycle cover of `G` with respect to edge weights `w` (Definition 3,
`main.tex:180-181`). -/
def IsMinCycleCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (C : CycleCover G) : Prop :=
  ∀ C' : CycleCover G, C.weight w ≤ C'.weight w

theorem isMinCycleCover_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {C : CycleCover G} :
    IsMinCycleCover G w C ↔ ∀ C' : CycleCover G, C.weight w ≤ C'.weight w :=
  Iff.rfl

/-! ### Touching Graph (Definition 5, `main.tex:204-206`) -/

/-- The touching graph of a system of balls centered at `p` with radii `r`: vertices `i ≠ j` are
adjacent iff `r i + r j = dist (p i) (p j)` (Definition 5, `main.tex:204-206`). -/
def touchingGraph [PseudoMetricSpace X] (p : ι → X) (r : ι → ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ r i + r j = dist (p i) (p j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [add_comm, dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem touchingGraph_adj [PseudoMetricSpace X] {p : ι → X} {r : ι → ℝ} {i j : ι} :
    (touchingGraph p r).Adj i j ↔ i ≠ j ∧ r i + r j = dist (p i) (p j) :=
  Iff.rfl

end PrimalDual

/-! ### Section 4: Bipartite Double Cover (Definition 7, `main.tex:233-235`) -/

/-- The bipartite double cover `2G` of a simple graph `G`, directly referencing Mathlib's
`SimpleGraph.bipartiteDoubleCover` (Definition 7, `main.tex:233-235`). -/
abbrev bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  G.bipartiteDoubleCover

theorem bipartiteDoubleCover_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    (bipartiteDoubleCover G).Adj (Sum.inl u) (Sum.inr v) ↔ G.Adj u v := by
  rfl

theorem bipartiteDoubleCover_adj_inr_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (bipartiteDoubleCover G).Adj (Sum.inr u) (Sum.inl v) ↔ G.Adj u v := by
  rfl

theorem bipartiteDoubleCover_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (bipartiteDoubleCover G).Adj (Sum.inl u) (Sum.inl v) := by
  intro h; exact h

theorem bipartiteDoubleCover_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (bipartiteDoubleCover G).Adj (Sum.inr u) (Sum.inr v) := by
  intro h; exact h

/-! ### Section 6.1: Nearest-Neighbor Overlap Graph (Definitions 12–13, `main.tex:345-355`) -/

section NearestNeighbor

variable {ι X : Type*}

/-- Nearest-neighbor distance `δ_i = min_{j ≠ i} d(p_i, p_j)` (Definition 12,
`main.tex:345-348`). -/
noncomputable def nearestNeighborDist [Dist X] (p : ι → X) (i : ι) : ℝ :=
  sInf ((fun j ↦ dist (p i) (p j)) '' {j : ι | j ≠ i})

theorem nearestNeighborDist_eq_inf' [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    (p : ι → X) (i : ι) (hne : (univ.erase i).Nonempty) :
    nearestNeighborDist p i = (univ.erase i).inf' hne (fun j ↦ dist (p i) (p j)) := by
  have himg : ((fun j ↦ dist (p i) (p j)) '' {j : ι | j ≠ i}) =
      ((univ.erase i).image (fun j ↦ dist (p i) (p j)) : Set ℝ) := by
    ext x
    simp
  rw [nearestNeighborDist, himg]
  have hne' : ((univ.erase i).image (fun j ↦ dist (p i) (p j))).Nonempty := hne.image _
  have hcs := Finset.isLeast_min' ((univ.erase i).image (fun j ↦ dist (p i) (p j))) hne'
  rw [hcs.csInf_eq]
  apply le_antisymm
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ dist (p i) (p j))
    rw [hjeq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
  · rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.inf'_le _ hj

theorem nearestNeighborDist_le [Finite ι] [PseudoMetricSpace X]
    (p : ι → X) {i j : ι} (hij : i ≠ j) :
    nearestNeighborDist p i ≤ dist (p i) (p j) := by
  classical
  let _ := Fintype.ofFinite ι
  have hne : (univ.erase i).Nonempty := ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ j⟩⟩
  rw [nearestNeighborDist_eq_inf' p i hne]
  exact Finset.inf'_le _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)

theorem exists_nearestNeighbor [Fintype ι] [PseudoMetricSpace X]
    (p : ι → X) (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    ∃ j : ι, j ≠ i ∧ dist (p i) (p j) = nearestNeighborDist p i := by
  classical
  have hne : (univ.erase i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : (univ.erase i).card = 0 := by simp [hemp]
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ] at h1
    omega
  rw [nearestNeighborDist_eq_inf' p i hne]
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ dist (p i) (p j))
  exact ⟨j, (mem_erase.mp hj).1, hjeq.symm⟩

theorem nearestNeighborDist_nonneg [Fintype ι] [PseudoMetricSpace X]
    (p : ι → X) (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    0 ≤ nearestNeighborDist p i := by
  obtain ⟨j, _, hjeq⟩ := exists_nearestNeighbor p hcard i
  rw [← hjeq]
  exact dist_nonneg

/-- The nearest-neighbor overlap graph `𝒩`: vertices `i ≠ j` are adjacent iff
`d(p_i, p_j) ≤ δ_i + δ_j` (Definition 13, `main.tex:352-355`). -/
noncomputable def nearestNeighborOverlapGraph [PseudoMetricSpace X] (p : ι → X) :
    SimpleGraph ι where
  Adj i j := i ≠ j ∧ dist (p i) (p j) ≤ nearestNeighborDist p i + nearestNeighborDist p j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem nearestNeighborOverlapGraph_adj [PseudoMetricSpace X] {p : ι → X} {i j : ι} :
    (nearestNeighborOverlapGraph p).Adj i j ↔
      i ≠ j ∧ dist (p i) (p j) ≤ nearestNeighborDist p i + nearestNeighborDist p j :=
  Iff.rfl

end NearestNeighbor

/-! ### Section 6.2: Balanced `s`-Separators (Definition 16, `main.tex:388-392`) -/

section Separators

/-- An `s`-separator (`0 < s < 1`) of a finite graph `G` is a vertex subset `S` whose removal
partitions the remaining vertices into two non-adjacent sets `L` and `R`, each of size at most
`s · |V|` (Definition 16, `main.tex:388-392`). -/
def IsSeparator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : ℝ) (S : Finset V) : Prop :=
  ∃ L R : Finset V,
    Disjoint L R ∧ Disjoint L S ∧ Disjoint R S ∧
    L ∪ R ∪ S = univ ∧
    (∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v) ∧
    (L.card : ℝ) ≤ s * Fintype.card V ∧
    (R.card : ℝ) ≤ s * Fintype.card V

theorem isSeparator_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℝ} {S : Finset V} :
    IsSeparator G s S ↔
      ∃ L R : Finset V,
        Disjoint L R ∧ Disjoint L S ∧ Disjoint R S ∧
        L ∪ R ∪ S = univ ∧
        (∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v) ∧
        (L.card : ℝ) ≤ s * Fintype.card V ∧
        (R.card : ℝ) ≤ s * Fintype.card V :=
  Iff.rfl

end Separators

/-! ### Section 6.3: Neighborhood Systems, Ply, Kissing Number, Degeneracy (`main.tex:447-469`) -/

section NeighborhoodSystems

variable {ι X : Type*}

/-- A `k`-neighborhood system is a system of balls such that each ball contains at most `k` centers
of balls in the system (Definition 18, `main.tex:447-449`). -/
def IsKNeighborhoodSystem [Dist X] (b : ι → MetricBall X) (k : ℕ) : Prop :=
  ∀ i : ι, ({j : ι | (b i).contains (b j).center} : Set ι).ncard ≤ k

theorem isKNeighborhoodSystem_iff [Dist X] {b : ι → MetricBall X} {k : ℕ} :
    IsKNeighborhoodSystem b k ↔
      ∀ i : ι, ({j : ι | (b i).contains (b j).center} : Set ι).ncard ≤ k :=
  Iff.rfl

/-- Pointwise ply at `x`: the number of balls in the system containing `x` (`main.tex:454`). -/
noncomputable def ballPlyAt [Dist X] (b : ι → MetricBall X) (x : X) : ℕ :=
  ({i : ι | (b i).contains x} : Set ι).ncard

theorem ballPlyAt_eq [Dist X] (b : ι → MetricBall X) (x : X) :
    ballPlyAt b x = ({i : ι | (b i).contains x} : Set ι).ncard := by
  rfl

/-- A system of balls has ply at most `p` if every point lies in at most `p` balls
(Definition 19, `main.tex:453-455`). -/
def HasBoundedPly [Dist X] (b : ι → MetricBall X) (p : ℕ) : Prop :=
  ∀ x : X, ballPlyAt b x ≤ p

theorem hasBoundedPly_iff [Dist X] {b : ι → MetricBall X} {p : ℕ} :
    HasBoundedPly b p ↔ ∀ x : X, ballPlyAt b x ≤ p :=
  Iff.rfl

/-- The ply of a finite system of balls: maximum number of balls sharing a common point
(Definition 19, `main.tex:453-455`). -/
noncomputable def ballPly [Dist X] (b : ι → MetricBall X) : ℕ :=
  sSup (Set.range (ballPlyAt b))

theorem ballPly_le_iff [Dist X] [Finite ι] [Nonempty X] {b : ι → MetricBall X} {p : ℕ} :
    ballPly b ≤ p ↔ HasBoundedPly b p := by
  let _ := Fintype.ofFinite ι
  have hbdd : BddAbove (Set.range (ballPlyAt b)) := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      ballPlyAt b x ≤ (Set.univ : Set ι).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card ι := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [ballPly, csSup_le_iff hbdd (Set.range_nonempty _)]
  simp [HasBoundedPly]

/-- A finite configuration of unit balls touching the unit ball centered at `c₀` without
overlapping each other: centers sit at distance `2` from `c₀` and at pairwise distance `≥ 2`
(Definition 19, `main.tex:454-455`). -/
def IsKissingConfig (X : Type*) [PseudoMetricSpace X] (c₀ : X) (S : Finset X) : Prop :=
  (∀ c ∈ S, dist c c₀ = 2) ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 2 ≤ dist c₁ c₂

theorem isKissingConfig_iff (X : Type*) [PseudoMetricSpace X] {c₀ : X} {S : Finset X} :
    IsKissingConfig X c₀ S ↔
      (∀ c ∈ S, dist c c₀ = 2) ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 2 ≤ dist c₁ c₂ :=
  Iff.rfl

/-- The kissing number `τ(E)` of a normed space `E`: maximum number of mutually nonoverlapping
unit balls touching a central unit ball (Definition 19, `main.tex:454-455`). -/
noncomputable def kissingNumber (E : Type*) [NormedAddCommGroup E] : ℕ :=
  sSup {m : ℕ | ∃ S : Finset E, S.card = m ∧ IsKissingConfig E 0 S}

theorem kissingNumber_eq (E : Type*) [NormedAddCommGroup E] :
    kissingNumber E = sSup {m : ℕ | ∃ S : Finset E, S.card = m ∧ IsKissingConfig E 0 S} := by
  rfl

/-- The intersection (overlap-or-touch) graph of a system of balls: distinct balls `i ≠ j` are
adjacent iff `dist (b i).center (b j).center ≤ (b i).radius + (b j).radius` (`main.tex:353-355`,
`main.tex:472`). -/
def ballIntersectionGraph [PseudoMetricSpace X] (b : ι → MetricBall X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ dist (b i).center (b j).center ≤ (b i).radius + (b j).radius
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem ballIntersectionGraph_adj [PseudoMetricSpace X] {b : ι → MetricBall X} {i j : ι} :
    (ballIntersectionGraph b).Adj i j ↔
      i ≠ j ∧ dist (b i).center (b j).center ≤ (b i).radius + (b j).radius :=
  Iff.rfl

/-- Graph degeneracy, directly referencing `PaperLib.Combinatorics.SimpleGraph.Degeneracy`'s
`SimpleGraph.degeneracy` (Definition 21, `main.tex:467-469`). -/
noncomputable abbrev graphDegeneracy {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.degeneracy

end NeighborhoodSystems

end Papers.arxiv_1607_02184
