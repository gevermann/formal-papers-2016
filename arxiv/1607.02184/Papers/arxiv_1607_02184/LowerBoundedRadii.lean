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

public import Papers.arxiv_1607_02184.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower-Bounded Radii via Shortest-Path Metric Reduction (Section 7, Theorem 29)

Formalizes Section 7 (`sec:constrained`, `main.tex:533-570`) of David Eppstein, *"Maximizing the
Sum of Radii of Disjoint Balls or Disks"* (`arXiv:1607.02184`).

Given a lower bound `δ ≥ 0` whose `δ`-balls are mutually nonoverlapping (`2δ ≤ d(p_i, p_j)` for all
`i ≠ j`), define the reduced edge weight `d^\circ(i, j) = d(p_i, p_j) - 2δ` (`0` on the diagonal)
and the shortest-path metric `d^*(i, j)` in the complete graph with edge weights `d^\circ`. Then
`r^*` maximizes the sum of nonoverlapping radii in `(ι, d^*)` if and only if `r_i = r^*_i + δ`
maximizes the sum of nonoverlapping radii in `(X, d)` subject to `∀ i, δ ≤ r_i`.

## Main definitions

* `lowerBoundEdgeWeight`: reduced weight `d^\circ(i, j) = d(p_i, p_j) - 2δ` (`0` if `i = j`).
* `walkWeight`, `lowerBoundShortestPathDist`, `lowerBoundPseudoMetricSpace`: shortest-path
  pseudometric `d^*` on the complete graph weighted by `d^\circ`.
* `IsLowerBoundedNonoverlappingRadii`, `IsMaxLowerBoundedRadiusSum`: feasible and optimal
  nonoverlapping ball packings with all radii `≥ δ`.

## Main results

* `lowerBoundShortestPathDist_le_edgeWeight`: `d^*(i, j) ≤ d^\circ(i, j)`.
* `nonoverlapping_iff_lowerBoundShortestPath`: exact equivalence between nonoverlapping radii in
  `(ι, d^*)` and lower-bounded nonoverlapping radii `r_i = r^*_i + δ` in `(X, d)`.
* `theorem_lower_bounded_radii`: **Theorem 29** (`main.tex:547-569`).
-/

public section

namespace Papers.arxiv_1607_02184

open Finset

variable {ι X : Type*} [PseudoMetricSpace X]

/-- Reduced edge weight `d^\circ(i, j) = d(p_i, p_j) - 2δ` for `i ≠ j` and `0` on the diagonal
(`main.tex:541`). -/
noncomputable def lowerBoundEdgeWeight [DecidableEq ι] (p : ι → X) (δ : ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else dist (p i) (p j) - 2 * δ

theorem lowerBoundEdgeWeight_self [DecidableEq ι] (p : ι → X) (δ : ℝ) (i : ι) :
    lowerBoundEdgeWeight p δ i i = 0 := by
  simp [lowerBoundEdgeWeight]

theorem lowerBoundEdgeWeight_comm [DecidableEq ι] (p : ι → X) (δ : ℝ) (i j : ι) :
    lowerBoundEdgeWeight p δ i j = lowerBoundEdgeWeight p δ j i := by
  unfold lowerBoundEdgeWeight
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, dist_comm]

theorem lowerBoundEdgeWeight_nonneg [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j : ι) :
    0 ≤ lowerBoundEdgeWeight p δ i j := by
  unfold lowerBoundEdgeWeight
  split_ifs with h
  · exact le_rfl
  · linarith [hδ i j h]

/-- Total weight of the walk `i → v_1 → … → v_k → j` with intermediate vertices `w = [v_1, …, v_k]`.
-/
def walkWeight (wgt : ι → ι → ℝ) : ι → List ι → ι → ℝ
  | i, [], j => wgt i j
  | i, v :: vs, j => wgt i v + walkWeight wgt v vs j

private theorem walkWeight_nonneg {wgt : ι → ι → ℝ} (hnn : ∀ a b, 0 ≤ wgt a b) :
    ∀ (w : List ι) (i j : ι), 0 ≤ walkWeight wgt i w j
  | [], i, j => hnn i j
  | v :: vs, i, j => add_nonneg (hnn i v) (walkWeight_nonneg hnn vs v j)

private theorem walkWeight_append (wgt : ι → ι → ℝ) :
    ∀ (w₁ w₂ : List ι) (i j k : ι),
      walkWeight wgt i (w₁ ++ j :: w₂) k = walkWeight wgt i w₁ j + walkWeight wgt j w₂ k
  | [], _, _, _, _ => rfl
  | v :: vs, w₂, i, j, k => by
    simp only [List.cons_append, walkWeight, walkWeight_append wgt vs w₂ v j k, add_assoc]

private theorem walkWeight_reverse {wgt : ι → ι → ℝ} (hsym : ∀ a b, wgt a b = wgt b a) :
    ∀ (w : List ι) (i j : ι), walkWeight wgt i w.reverse j = walkWeight wgt j w i
  | [], i, j => hsym i j
  | v :: vs, i, j => by
    rw [List.reverse_cons]
    have h1 : walkWeight wgt i (vs.reverse ++ [v]) j =
        walkWeight wgt i vs.reverse v + walkWeight wgt v [] j :=
      walkWeight_append wgt vs.reverse [] i v j
    rw [h1, walkWeight_reverse hsym vs i v, walkWeight, walkWeight, hsym v j, add_comm]

/-- Shortest-path distance `d^*(i, j)` in the complete graph weighted by `d^\circ`
(`main.tex:542`). -/
noncomputable def lowerBoundShortestPathDist [DecidableEq ι] (p : ι → X) (δ : ℝ) (i j : ι) : ℝ :=
  ⨅ (w : List ι), walkWeight (lowerBoundEdgeWeight p δ) i w j

theorem lowerBoundShortestPathDist_nonneg [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j : ι) :
    0 ≤ lowerBoundShortestPathDist p δ i j :=
  Real.iInf_nonneg fun w ↦ walkWeight_nonneg (lowerBoundEdgeWeight_nonneg hδ) w i j

theorem lowerBoundShortestPathDist_le_walk [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j : ι) (w : List ι) :
    lowerBoundShortestPathDist p δ i j ≤ walkWeight (lowerBoundEdgeWeight p δ) i w j :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun u ↦
    walkWeight_nonneg (lowerBoundEdgeWeight_nonneg hδ) u i j⟩ w

/-- `d^*(i, j) ≤ d^\circ(i, j)` (`main.tex:563`). -/
theorem lowerBoundShortestPathDist_le_edgeWeight [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j : ι) :
    lowerBoundShortestPathDist p δ i j ≤ lowerBoundEdgeWeight p δ i j :=
  lowerBoundShortestPathDist_le_walk hδ i j []

theorem lowerBoundShortestPathDist_self [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i : ι) :
    lowerBoundShortestPathDist p δ i i = 0 :=
  le_antisymm
    ((lowerBoundShortestPathDist_le_edgeWeight hδ i i).trans_eq (lowerBoundEdgeWeight_self p δ i))
    (lowerBoundShortestPathDist_nonneg hδ i i)

theorem lowerBoundShortestPathDist_comm [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j : ι) :
    lowerBoundShortestPathDist p δ i j = lowerBoundShortestPathDist p δ j i := by
  have hle : ∀ a b : ι,
      lowerBoundShortestPathDist p δ a b ≤ lowerBoundShortestPathDist p δ b a := by
    intro a b
    refine le_ciInf fun w ↦ ?_
    rw [← walkWeight_reverse (lowerBoundEdgeWeight_comm p δ) w a b]
    exact lowerBoundShortestPathDist_le_walk hδ a b w.reverse
  exact le_antisymm (hle i j) (hle j i)

theorem lowerBoundShortestPathDist_triangle [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j k : ι) :
    lowerBoundShortestPathDist p δ i k ≤
      lowerBoundShortestPathDist p δ i j + lowerBoundShortestPathDist p δ j k := by
  have h1 : ∀ w₁ : List ι,
      lowerBoundShortestPathDist p δ i k - walkWeight (lowerBoundEdgeWeight p δ) i w₁ j ≤
        lowerBoundShortestPathDist p δ j k := fun w₁ ↦ by
    refine le_ciInf fun w₂ ↦ ?_
    have hcat := lowerBoundShortestPathDist_le_walk hδ i k (w₁ ++ j :: w₂)
    rw [walkWeight_append] at hcat
    linarith
  have h2 : lowerBoundShortestPathDist p δ i k - lowerBoundShortestPathDist p δ j k ≤
      lowerBoundShortestPathDist p δ i j := by
    refine le_ciInf fun w₁ ↦ ?_
    linarith [h1 w₁]
  linarith

/-- The shortest-path distance `d^*` defines a pseudometric space on `ι` (`main.tex:542`). -/
@[instance_reducible]
noncomputable def lowerBoundPseudoMetricSpace [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) : PseudoMetricSpace ι where
  dist := lowerBoundShortestPathDist p δ
  dist_self := lowerBoundShortestPathDist_self hδ
  dist_comm := lowerBoundShortestPathDist_comm hδ
  dist_triangle := lowerBoundShortestPathDist_triangle hδ

theorem lowerBoundPseudoMetricSpace_dist [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (i j : ι) :
    (lowerBoundPseudoMetricSpace hδ).dist i j = lowerBoundShortestPathDist p δ i j := by
  rfl

/-- Nonoverlapping balls centered at `p` with all radii at least `δ` (`main.tex:536, 549`). -/
def IsLowerBoundedNonoverlappingRadii (p : ι → X) (δ : ℝ) (r : ι → ℝ) : Prop :=
  (∀ i, δ ≤ r i) ∧ IsNonoverlappingRadii p r

theorem isLowerBoundedNonoverlappingRadii_iff {p : ι → X} {δ : ℝ} {r : ι → ℝ} :
    IsLowerBoundedNonoverlappingRadii p δ r ↔ (∀ i, δ ≤ r i) ∧ IsNonoverlappingRadii p r :=
  Iff.rfl

/-- `r` maximizes the sum of radii among all nonoverlapping ball systems with all radii `≥ δ`
(`main.tex:549`). -/
def IsMaxLowerBoundedRadiusSum [Fintype ι] (p : ι → X) (δ : ℝ) (r : ι → ℝ) : Prop :=
  IsLowerBoundedNonoverlappingRadii p δ r ∧
    ∀ r', IsLowerBoundedNonoverlappingRadii p δ r' → radiusSum r' ≤ radiusSum r

theorem isMaxLowerBoundedRadiusSum_iff [Fintype ι] {p : ι → X} {δ : ℝ} {r : ι → ℝ} :
    IsMaxLowerBoundedRadiusSum p δ r ↔
      IsLowerBoundedNonoverlappingRadii p δ r ∧
        ∀ r', IsLowerBoundedNonoverlappingRadii p δ r' → radiusSum r' ≤ radiusSum r :=
  Iff.rfl

private theorem add_le_walkWeight [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) {r : ι → ℝ}
    (hnn : ∀ i, 0 ≤ r i) (hpair : ∀ i j, i ≠ j → r i + r j ≤ lowerBoundEdgeWeight p δ i j) :
    ∀ (w : List ι) (i j : ι), i ≠ j → r i + r j ≤ walkWeight (lowerBoundEdgeWeight p δ) i w j
  | [], i, j, hij => hpair i j hij
  | v :: vs, i, j, hij => by
    simp only [walkWeight]
    by_cases hvi : v = i
    · subst hvi
      rw [lowerBoundEdgeWeight_self, zero_add]
      exact add_le_walkWeight hδ hnn hpair vs v j hij
    · by_cases hvj : v = j
      · subst hvj
        have h1 := hpair i v hij
        have h2 := walkWeight_nonneg (lowerBoundEdgeWeight_nonneg hδ) vs v v
        linarith
      · have h1 := hpair i v (Ne.symm hvi)
        have h2 := add_le_walkWeight hδ hnn hpair vs v j hvj
        have hrv := hnn v
        linarith

/-- Core constraint equivalence of Section 7 (`main.tex:553-569`): `r^*` is a valid nonoverlapping
radius assignment for the shortest-path metric `d^*` iff `r_i = r^*_i + δ` is a valid
nonoverlapping radius assignment for `p` with all radii `≥ δ`. -/
theorem nonoverlapping_iff_lowerBoundShortestPath [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (rstar : ι → ℝ) :
    @IsNonoverlappingRadii ι ι (lowerBoundPseudoMetricSpace hδ).toDist id rstar ↔
      IsLowerBoundedNonoverlappingRadii p δ (fun i ↦ rstar i + δ) := by
  rw [@isNonoverlappingRadii_iff ι ι (lowerBoundPseudoMetricSpace hδ).toDist,
    isLowerBoundedNonoverlappingRadii_iff, isNonoverlappingRadii_iff]
  constructor
  · rintro ⟨hnn, hpair⟩
    refine ⟨fun i ↦ by linarith [hnn i], fun i ↦ by linarith [hnn i], fun i j hij ↦ ?_⟩
    have h1 : rstar i + rstar j ≤ lowerBoundShortestPathDist p δ i j := hpair i j hij
    have h2 : lowerBoundShortestPathDist p δ i j ≤ lowerBoundEdgeWeight p δ i j :=
      lowerBoundShortestPathDist_le_edgeWeight hδ i j
    simp only [lowerBoundEdgeWeight, hij, ↓reduceIte] at h2
    linarith
  · rintro ⟨hge, _, hpair⟩
    have hnn : ∀ i, 0 ≤ rstar i := fun i ↦ by linarith [hge i]
    have hcirc : ∀ i j, i ≠ j → rstar i + rstar j ≤ lowerBoundEdgeWeight p δ i j := by
      intro i j hij
      simp only [lowerBoundEdgeWeight, hij, ↓reduceIte]
      linarith [hpair i j hij]
    refine ⟨hnn, fun i j hij ↦ ?_⟩
    exact le_ciInf fun w ↦ add_le_walkWeight hδ hnn hcirc w i j hij

/-- **Theorem 29 (`main.tex:547-569`)**:
given `δ ≥ 0` such that the `δ`-balls around `p_i` are mutually nonoverlapping, a radius vector
`r^*` maximizes the sum of nonoverlapping radii in the shortest-path pseudometric space `(ι, d^*)`
if and only if `r_i = r^*_i + δ` has every radius `≥ δ`, is nonoverlapping for `p`, and maximizes
the total radius among all nonoverlapping systems of balls of radius at least `δ`. -/
theorem theorem_lower_bounded_radii [Fintype ι] [DecidableEq ι] {p : ι → X} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j)) (rstar : ι → ℝ) :
    @IsMaxRadiusSum ι ι _ (lowerBoundPseudoMetricSpace hδ).toDist id rstar ↔
      IsMaxLowerBoundedRadiusSum p δ (fun i ↦ rstar i + δ) := by
  rw [@isMaxRadiusSum_iff ι ι _ (lowerBoundPseudoMetricSpace hδ).toDist,
    isMaxLowerBoundedRadiusSum_iff,
    nonoverlapping_iff_lowerBoundShortestPath hδ0 hδ rstar]
  constructor
  · rintro ⟨hfeas, hmax⟩
    refine ⟨hfeas, fun r' hr' ↦ ?_⟩
    let r'star : ι → ℝ := fun i ↦ r' i - δ
    have hr'eq : (fun i ↦ r'star i + δ) = r' := by funext i; dsimp only [r'star]; ring
    have hr'feas : @IsNonoverlappingRadii ι ι (lowerBoundPseudoMetricSpace hδ).toDist id r'star :=
      (nonoverlapping_iff_lowerBoundShortestPath hδ0 hδ r'star).mpr (hr'eq.symm ▸ hr')
    have hle := hmax r'star hr'feas
    simp only [radiusSum_eq_sum, r'star, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hle ⊢
    linarith
  · rintro ⟨hfeas, hmax⟩
    refine ⟨hfeas, fun r'star hr'star ↦ ?_⟩
    have hr'feas : IsLowerBoundedNonoverlappingRadii p δ (fun i ↦ r'star i + δ) :=
      (nonoverlapping_iff_lowerBoundShortestPath hδ0 hδ r'star).mp hr'star
    have hle := hmax (fun i ↦ r'star i + δ) hr'feas
    simp only [radiusSum_eq_sum, Finset.sum_add_distrib] at hle ⊢
    linarith

end Papers.arxiv_1607_02184
