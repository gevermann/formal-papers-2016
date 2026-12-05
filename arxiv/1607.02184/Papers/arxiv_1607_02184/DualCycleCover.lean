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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1607_02184.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Mul
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LP Duality, Cycle Covers, and the Touching-Graph Optimality Certificate

Formalizes Section 3 of David Eppstein, *"Maximizing the Sum of Radii of Disjoint Balls or
Disks"* (`arXiv:1607.02184`, `main.tex:146-215`).

## Main definitions

* `permToCycleCover`: cycle cover induced by a permutation `σ` with `∀ i, G.Adj i (σ i)`.
* `PermHasNoLongEvenCycles`: predicate that every cycle of `σ` has length `2` or odd length `≥ 3`.
* `IsIsolatedEdgeComponent`, `IsOddCycleComponent`: touching-graph component predicates
  (Corollary 6, `main.tex:208-211`).

## Main results

* `exists_dualExact_le`, `lemma_dual_equality`: Lemma 2 (`lem:dual-equality`, `main.tex:165-174`).
* `exists_perm_le_doublyStochastic_cost`: Birkhoff–von Neumann linear-cost optimization lemma.
* `exists_primal_dual_eq`, `exists_maxRadiusSum_and_minCycleCover`, `theorem_dual`:
  Theorem 4 (`thm:dual`, `main.tex:183-190`).
* `exists_perm_no_long_even_cycles`, `exists_minCycleCover_no_long_even_cycles`:
  eliminating even cycles of length `≥ 4` (`main.tex:200`).
* `corollary_opt`: Corollary 6 (`cor:opt`, `main.tex:208-215`).
-/

public section

namespace Papers.arxiv_1607_02184

open Finset

/-! ### Lemma 2 (`lem:dual-equality`, `main.tex:165-174`) -/

section DualEquality

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]

private theorem exists_two_pos_of_gt_one {w : Sym2 ι → ℝ} (hle : ∀ e, w e ≤ 1)
    {v : ι} (hgt : 1 < vertexWeight w v) :
    ∃ u₁ u₂ : ι, u₁ ≠ v ∧ u₂ ≠ v ∧ u₁ ≠ u₂ ∧ 0 < w s(v, u₁) ∧ 0 < w s(v, u₂) := by
  have hex1 : ∃ u₁ ∈ univ.erase v, 0 < w s(v, u₁) := by
    by_contra h
    push Not at h
    have : vertexWeight w v ≤ 0 := by
      rw [vertexWeight_eq]
      exact Finset.sum_nonpos fun u hu ↦ h u hu
    linarith
  obtain ⟨u₁, hu₁, hpos1⟩ := hex1
  have hu₁_ne : u₁ ≠ v := (mem_erase.mp hu₁).1
  have hex2 : ∃ u₂ ∈ (univ.erase v).erase u₁, 0 < w s(v, u₂) := by
    by_contra h
    push Not at h
    have hsplit : vertexWeight w v = w s(v, u₁) + ∑ u ∈ (univ.erase v).erase u₁, w s(v, u) := by
      rw [vertexWeight_eq, ← Finset.add_sum_erase _ _ hu₁]
    have hrest : ∑ u ∈ (univ.erase v).erase u₁, w s(v, u) ≤ 0 :=
      Finset.sum_nonpos fun u hu ↦ h u hu
    have h1 := hle s(v, u₁)
    linarith
  obtain ⟨u₂, hu₂, hpos2⟩ := hex2
  have hu₂_ne1 : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
  have hu₂_ne : u₂ ≠ v := (mem_erase.mp (mem_erase.mp hu₂).2).1
  exact ⟨u₁, u₂, hu₁_ne, hu₂_ne, hu₂_ne1.symm, hpos1, hpos2⟩

/-- **Excess elimination (key step of Lemma 2)**: for any dual-feasible solution `w`, there exists
an exact dual solution `w'` (`vertexWeight w' i = 1` for all `i`) with no larger dual objective
(`main.tex:165-174`). -/
theorem exists_dualExact_le (p : ι → X) {w : Sym2 ι → ℝ} (hw : IsDualFeasible w) :
    ∃ w' : Sym2 ι → ℝ, IsDualExact w' ∧ dualObjective p w' ≤ dualObjective p w := by
  rw [isDualFeasible_iff] at hw
  -- Step 1: clamp `w` to `[0, 1]` without losing feasibility or increasing objective.
  let w₀ : Sym2 ι → ℝ := fun e ↦ min (w e) 1
  have hw₀_diag : ∀ e, e.IsDiag → w₀ e = 0 := fun e he ↦ by simp [w₀, hw.1 e he]
  have hw₀_bounds : ∀ e, 0 ≤ w₀ e ∧ w₀ e ≤ 1 := fun e ↦
    ⟨le_min (hw.2.1 e) zero_le_one, min_le_right _ _⟩
  have hw₀_deg : ∀ i, 1 ≤ vertexWeight w₀ i := by
    intro i
    by_cases hex : ∃ j ∈ univ.erase i, 1 ≤ w s(i, j)
    · obtain ⟨j, hj, hge⟩ := hex
      rw [vertexWeight_eq]
      calc
        (1 : ℝ) = w₀ s(i, j) := (min_eq_right hge).symm
        _ ≤ ∑ k ∈ univ.erase i, w₀ s(i, k) :=
          Finset.single_le_sum (fun k _ ↦ (hw₀_bounds _).1) hj
    · push Not at hex
      have heq : vertexWeight w₀ i = vertexWeight w i := by
        rw [vertexWeight_eq, vertexWeight_eq]
        exact Finset.sum_congr rfl fun j hj ↦ min_eq_left (le_of_lt (hex j hj))
      rw [heq]
      exact hw.2.2 i
  have hw₀_obj : dualObjective p w₀ ≤ dualObjective p w := by
    rw [dualObjective_eq_sum, dualObjective_eq_sum]
    exact Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (edgeDist_nonneg p e)
  -- Step 2: minimize `∑ e, u e` over the compact set `S` of feasible `[0, 1]`-bounded solutions
  -- with objective at most `dualObjective p w`.
  let S : Set (Sym2 ι → ℝ) :=
    {u | (∀ e, e.IsDiag → u e = 0) ∧ (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 1 ≤ vertexWeight u i) ∧ dualObjective p u ≤ dualObjective p w}
  have hS_ne : S.Nonempty := ⟨w₀, hw₀_diag, hw₀_bounds, hw₀_deg, hw₀_obj⟩
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Sym2 ι ↦ Set.Icc (0 : ℝ) 1) :=
    fun u hu e _ ↦ hu.2.1 e
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {u : Sym2 ι → ℝ | ∀ e, e.IsDiag → u e = 0} := by
      have hset : {u : Sym2 ι → ℝ | ∀ e, e.IsDiag → u e = 0} =
          ⋂ e : Sym2 ι, ⋂ (_ : e.IsDiag), {u : Sym2 ι → ℝ | u e = 0} := by
        ext u; simp
      rw [hset]
      exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply e) continuous_const
    have h2 : IsClosed {u : Sym2 ι → ℝ | ∀ e, u e ∈ Set.Icc (0 : ℝ) 1} := by
      have hset : {u : Sym2 ι → ℝ | ∀ e, u e ∈ Set.Icc (0 : ℝ) 1} =
          ⋂ e : Sym2 ι, (fun u : Sym2 ι → ℝ ↦ u e) ⁻¹' Set.Icc (0 : ℝ) 1 := by
        ext u; simp
      rw [hset]
      exact isClosed_iInter fun e ↦ isClosed_Icc.preimage (continuous_apply e)
    have h3 : IsClosed {u : Sym2 ι → ℝ | ∀ i, 1 ≤ vertexWeight u i} := by
      have hset : {u : Sym2 ι → ℝ | ∀ i, 1 ≤ vertexWeight u i} =
          ⋂ i : ι, {u : Sym2 ι → ℝ | 1 ≤ ∑ j ∈ univ.erase i, u s(i, j)} := by
        ext u; simp [vertexWeight_eq]
      rw [hset]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const (continuous_finsetSum _ fun j _ ↦ continuous_apply _)
    have h4 : IsClosed {u : Sym2 ι → ℝ | dualObjective p u ≤ dualObjective p w} := by
      have hset : {u : Sym2 ι → ℝ | dualObjective p u ≤ dualObjective p w} =
          {u : Sym2 ι → ℝ | ∑ e : Sym2 ι, u e * edgeDist p e ≤ dualObjective p w} := by
        ext u; simp [dualObjective_eq_sum]
      rw [hset]
      exact isClosed_le (continuous_finsetSum _ fun e _ ↦ (continuous_apply e).mul continuous_const)
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hcont : ContinuousOn (fun u : Sym2 ι → ℝ ↦ ∑ e : Sym2 ι, u e) S :=
    (continuous_finsetSum _ fun e _ ↦ continuous_apply e).continuousOn
  obtain ⟨u, huS, humin⟩ := hS_compact.exists_isMinOn hS_ne hcont
  refine ⟨u, ?_, huS.2.2.2⟩
  rw [isDualExact_iff]
  refine ⟨huS.1, fun e ↦ (huS.2.1 e).1, fun v ↦ ?_⟩
  -- Step 3: show `vertexWeight u v = 1` by contradiction using triangle-inequality shortcutting.
  apply le_antisymm _ (huS.2.2.1 v)
  by_contra hgt
  push Not at hgt
  obtain ⟨a, b, hav, hbv, hab, hpa, hpb⟩ :=
    exists_two_pos_of_gt_one (fun e ↦ (huS.2.1 e).2) hgt
  set δ := min (min (u s(v, a)) (u s(v, b))) ((vertexWeight u v - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hpa hpb) (by linarith)
  have hδ_a : δ ≤ u s(v, a) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_b : δ ≤ u s(v, b) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_exc : 2 * δ ≤ vertexWeight u v - 1 := by
    have : δ ≤ (vertexWeight u v - 1) / 2 := min_le_right _ _
    linarith
  have he1_ne_e2 : s(v, a) ≠ s(v, b) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hab rfl
    · exact hbv rfl
  have he1_ne_e3 : s(v, a) ≠ s(a, b) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hav h1.symm
    · exact hbv h1.symm
  have he2_ne_e3 : s(v, b) ≠ s(a, b) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hav h1.symm
    · exact hbv h1.symm
  let u' : Sym2 ι → ℝ := fun e ↦
    if e = s(v, a) then u e - δ
    else if e = s(v, b) then u e - δ
    else if e = s(a, b) then min 1 (u e + δ)
    else u e
  have hu'_va : u' s(v, a) = u s(v, a) - δ := by simp [u']
  have hu'_vb : u' s(v, b) = u s(v, b) - δ := by simp [u', he1_ne_e2.symm]
  have hu'_ab : u' s(a, b) = min 1 (u s(a, b) + δ) := by
    simp [u', he1_ne_e3.symm, he2_ne_e3.symm]
  have hu'_other : ∀ e, e ≠ s(v, a) → e ≠ s(v, b) → e ≠ s(a, b) → u' e = u e := by
    intro e h1 h2 h3; simp [u', h1, h2, h3]
  have hu'_S : u' ∈ S := by
    refine ⟨fun e he ↦ ?_, fun e ↦ ?_, fun x ↦ ?_, ?_⟩
    · have h1 : e ≠ s(v, a) := fun h ↦ hav (Sym2.mk_isDiag_iff.mp (h ▸ he)).symm
      have h2 : e ≠ s(v, b) := fun h ↦ hbv (Sym2.mk_isDiag_iff.mp (h ▸ he)).symm
      have h3 : e ≠ s(a, b) := fun h ↦ hab (Sym2.mk_isDiag_iff.mp (h ▸ he))
      rw [hu'_other e h1 h2 h3]
      exact huS.1 e he
    · by_cases h1 : e = s(v, a)
      · subst h1; rw [hu'_va]; constructor <;> linarith [(huS.2.1 s(v, a)).2]
      · by_cases h2 : e = s(v, b)
        · subst h2; rw [hu'_vb]; constructor <;> linarith [(huS.2.1 s(v, b)).2]
        · by_cases h3 : e = s(a, b)
          · subst h3; rw [hu'_ab]
            exact ⟨le_min zero_le_one (by linarith [(huS.2.1 s(a, b)).1]), min_le_left _ _⟩
          · rw [hu'_other e h1 h2 h3]; exact huS.2.1 e
    · by_cases hxv : x = v
      · subst hxv
        have hdiff : vertexWeight u' x = vertexWeight u x - 2 * δ := by
          rw [vertexWeight_eq, vertexWeight_eq]
          have ha_mem : a ∈ univ.erase x := mem_erase.mpr ⟨hav, mem_univ a⟩
          have hb_mem : b ∈ (univ.erase x).erase a :=
            mem_erase.mpr ⟨hab.symm, mem_erase.mpr ⟨hbv, mem_univ b⟩⟩
          rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem,
            ← Finset.add_sum_erase _ (fun j ↦ u s(x, j)) ha_mem,
            ← Finset.add_sum_erase _ (fun j ↦ u s(x, j)) hb_mem]
          have hrest : ∑ j ∈ (univ.erase x).erase a |>.erase b, u' s(x, j) =
              ∑ j ∈ (univ.erase x).erase a |>.erase b, u s(x, j) := by
            refine Finset.sum_congr rfl fun j hj ↦ hu'_other s(x, j) ?_ ?_ ?_
            · intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (mem_erase.mp (mem_erase.mp hj).2).1 rfl
              · exact hav rfl
            · intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (mem_erase.mp hj).1 rfl
              · exact hbv rfl
            · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hav rfl
              · exact hbv rfl
          rw [hrest, hu'_va, hu'_vb]; ring
        linarith
      · by_cases hxa : x = a
        · subst hxa
          by_cases hcap : 1 ≤ u s(x, b) + δ
          · have hb_mem : b ∈ univ.erase x := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
            have h1 : u' s(x, b) = 1 := by rw [hu'_ab, min_eq_left hcap]
            rw [vertexWeight_eq]
            calc
              (1 : ℝ) = u' s(x, b) := h1.symm
              _ ≤ ∑ j ∈ univ.erase x, u' s(x, j) := by
                refine Finset.single_le_sum (f := fun j ↦ u' s(x, j)) (fun j _ ↦ ?_) hb_mem
                by_cases h1' : s(x, j) = s(v, x)
                · rw [h1', hu'_va]; linarith
                · by_cases h2' : s(x, j) = s(v, b)
                  · rw [h2', hu'_vb]; linarith
                  · by_cases h3' : s(x, j) = s(x, b)
                    · rw [h3', hu'_ab]
                      exact le_min zero_le_one (by linarith [(huS.2.1 s(x, b)).1])
                    · rw [hu'_other _ h1' h2' h3']; exact (huS.2.1 _).1
          · push Not at hcap
            have hv_mem : v ∈ univ.erase x := mem_erase.mpr ⟨Ne.symm hav, mem_univ v⟩
            have hb_mem : b ∈ (univ.erase x).erase v :=
              mem_erase.mpr ⟨hbv, mem_erase.mpr ⟨hab.symm, mem_univ b⟩⟩
            have heq : vertexWeight u' x = vertexWeight u x := by
              rw [vertexWeight_eq, vertexWeight_eq]
              rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hb_mem,
                ← Finset.add_sum_erase _ (fun j ↦ u s(x, j)) hv_mem,
                ← Finset.add_sum_erase _ (fun j ↦ u s(x, j)) hb_mem]
              have hrest : ∑ j ∈ ((univ.erase x).erase v).erase b, u' s(x, j) =
                  ∑ j ∈ ((univ.erase x).erase v).erase b, u s(x, j) := by
                refine Finset.sum_congr rfl fun j hj ↦ hu'_other s(x, j) ?_ ?_ ?_
                · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                  · exact hav rfl
                  · exact (mem_erase.mp (mem_erase.mp hj).2).1 rfl
                · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hav rfl
                  · exact hab rfl
                · intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · exact (mem_erase.mp hj).1 rfl
                  · exact hab rfl
              rw [hrest, Sym2.eq_swap (a := x) (b := v), hu'_va, hu'_ab,
                min_eq_right (le_of_lt hcap)]
              ring
            rw [heq]; exact huS.2.2.1 x
        · by_cases hxb : x = b
          · subst hxb
            by_cases hcap : 1 ≤ u s(a, x) + δ
            · have ha_mem : a ∈ univ.erase x := mem_erase.mpr ⟨hab, mem_univ a⟩
              have h1 : u' s(x, a) = 1 := by
                rw [Sym2.eq_swap, hu'_ab, min_eq_left hcap]
              rw [vertexWeight_eq]
              calc
                (1 : ℝ) = u' s(x, a) := h1.symm
                _ ≤ ∑ j ∈ univ.erase x, u' s(x, j) := by
                  refine Finset.single_le_sum (f := fun j ↦ u' s(x, j)) (fun j _ ↦ ?_) ha_mem
                  by_cases h1' : s(x, j) = s(v, a)
                  · rw [h1', hu'_va]; linarith
                  · by_cases h2' : s(x, j) = s(v, x)
                    · rw [h2', hu'_vb]; linarith
                    · by_cases h3' : s(x, j) = s(a, x)
                      · rw [h3', hu'_ab]
                        exact le_min zero_le_one (by linarith [(huS.2.1 s(a, x)).1])
                      · rw [hu'_other _ h1' h2' h3']; exact (huS.2.1 _).1
            · push Not at hcap
              have hv_mem : v ∈ univ.erase x := mem_erase.mpr ⟨Ne.symm hbv, mem_univ v⟩
              have ha_mem : a ∈ (univ.erase x).erase v :=
                mem_erase.mpr ⟨hav, mem_erase.mpr ⟨hab, mem_univ a⟩⟩
              have heq : vertexWeight u' x = vertexWeight u x := by
                rw [vertexWeight_eq, vertexWeight_eq]
                rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ ha_mem,
                  ← Finset.add_sum_erase _ (fun j ↦ u s(x, j)) hv_mem,
                  ← Finset.add_sum_erase _ (fun j ↦ u s(x, j)) ha_mem]
                have hrest : ∑ j ∈ ((univ.erase x).erase v).erase a, u' s(x, j) =
                    ∑ j ∈ ((univ.erase x).erase v).erase a, u s(x, j) := by
                  refine Finset.sum_congr rfl fun j hj ↦ hu'_other s(x, j) ?_ ?_ ?_
                  · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hbv rfl
                    · exact hab rfl
                  · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                    · exact hbv rfl
                    · exact (mem_erase.mp (mem_erase.mp hj).2).1 rfl
                  · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                    · exact hab rfl
                    · exact (mem_erase.mp hj).1 rfl
                rw [hrest, Sym2.eq_swap (a := x) (b := v), Sym2.eq_swap (a := x) (b := a),
                  hu'_vb, hu'_ab, min_eq_right (le_of_lt hcap)]
                ring
              rw [heq]; exact huS.2.2.1 x
          · have heq : vertexWeight u' x = vertexWeight u x := by
              rw [vertexWeight_eq, vertexWeight_eq]
              refine Finset.sum_congr rfl fun j _ ↦ hu'_other s(x, j) ?_ ?_ ?_
              · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hxv rfl
                · exact hxa rfl
              · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hxv rfl
                · exact hxb rfl
              · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hxa rfl
                · exact hxb rfl
            rw [heq]; exact huS.2.2.1 x
    · have hdiff : dualObjective p u' ≤ dualObjective p u := by
        rw [dualObjective_eq_sum, dualObjective_eq_sum]
        have hmem1 : s(v, a) ∈ (univ : Finset (Sym2 ι)) := mem_univ _
        have hmem2 : s(v, b) ∈ (univ : Finset (Sym2 ι)).erase s(v, a) :=
          mem_erase.mpr ⟨he1_ne_e2.symm, mem_univ _⟩
        have hmem3 : s(a, b) ∈ ((univ : Finset (Sym2 ι)).erase s(v, a)).erase s(v, b) :=
          mem_erase.mpr ⟨he2_ne_e3.symm, mem_erase.mpr ⟨he1_ne_e3.symm, mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
          ← Finset.add_sum_erase _ _ hmem3,
          ← Finset.add_sum_erase _ (fun e ↦ u e * edgeDist p e) hmem1,
          ← Finset.add_sum_erase _ (fun e ↦ u e * edgeDist p e) hmem2,
          ← Finset.add_sum_erase _ (fun e ↦ u e * edgeDist p e) hmem3]
        have hrest :
            ∑ e ∈ (((univ : Finset (Sym2 ι)).erase s(v, a)).erase s(v, b)).erase s(a, b),
              u' e * edgeDist p e =
            ∑ e ∈ (((univ : Finset (Sym2 ι)).erase s(v, a)).erase s(v, b)).erase s(a, b),
              u e * edgeDist p e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [hu'_other e (mem_erase.mp (mem_erase.mp (mem_erase.mp he).2).2).1
            (mem_erase.mp (mem_erase.mp he).2).1 (mem_erase.mp he).1]
        rw [hrest, hu'_va, hu'_vb, hu'_ab]
        have hmin : min 1 (u s(a, b) + δ) * edgeDist p s(a, b) ≤
            (u s(a, b) + δ) * edgeDist p s(a, b) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (edgeDist_nonneg p _)
        have htri : edgeDist p s(a, b) ≤ edgeDist p s(v, a) + edgeDist p s(v, b) := by
          simp only [edgeDist_mk]
          rw [dist_comm (p v) (p a)]
          exact dist_triangle (p a) (p v) (p b)
        nlinarith
      exact hdiff.trans huS.2.2.2
  -- Step 4: `∑ e, u' e ≤ ∑ e, u e - δ < ∑ e, u e`, contradicting minimality of `u`.
  have hsum_lt : ∑ e : Sym2 ι, u' e < ∑ e : Sym2 ι, u e := by
    have hmem1 : s(v, a) ∈ (univ : Finset (Sym2 ι)) := mem_univ _
    have hmem2 : s(v, b) ∈ (univ : Finset (Sym2 ι)).erase s(v, a) :=
      mem_erase.mpr ⟨he1_ne_e2.symm, mem_univ _⟩
    have hmem3 : s(a, b) ∈ ((univ : Finset (Sym2 ι)).erase s(v, a)).erase s(v, b) :=
      mem_erase.mpr ⟨he2_ne_e3.symm, mem_erase.mpr ⟨he1_ne_e3.symm, mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
      ← Finset.add_sum_erase _ _ hmem3,
      ← Finset.add_sum_erase _ u hmem1, ← Finset.add_sum_erase _ u hmem2,
      ← Finset.add_sum_erase _ u hmem3]
    have hrest :
        ∑ e ∈ (((univ : Finset (Sym2 ι)).erase s(v, a)).erase s(v, b)).erase s(a, b), u' e =
        ∑ e ∈ (((univ : Finset (Sym2 ι)).erase s(v, a)).erase s(v, b)).erase s(a, b), u e :=
      Finset.sum_congr rfl fun e he ↦
        hu'_other e (mem_erase.mp (mem_erase.mp (mem_erase.mp he).2).2).1
          (mem_erase.mp (mem_erase.mp he).2).1 (mem_erase.mp he).1
    rw [hrest, hu'_va, hu'_vb, hu'_ab]
    have hmin : min 1 (u s(a, b) + δ) ≤ u s(a, b) + δ := min_le_right _ _
    linarith
  have hle_min : ∑ e : Sym2 ι, u e ≤ ∑ e : Sym2 ι, u' e := humin hu'_S
  linarith

end DualEquality

/-! ### Birkhoff–von Neumann Linear Optimization & Theorem 4 (`thm:dual`, `main.tex:183-190`) -/

section BirkhoffAndDual

open Matrix

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- **Birkhoff–von Neumann optimization lemma**: for any doubly stochastic matrix `M` and cost
matrix `c`, there is a permutation `σ` supported on positive entries of `M` whose permutation cost
is at most the fractional cost `∑ i, ∑ j, M i j * c i j`. -/
theorem exists_perm_le_doublyStochastic_cost (M : Matrix ι ι ℝ)
    (hM : M ∈ doublyStochastic ℝ ι) (c : ι → ι → ℝ) :
    ∃ σ : Equiv.Perm ι, (∀ i, 0 < M i (σ i)) ∧
      ∑ i, c i (σ i) ≤ ∑ i, ∑ j, M i j * c i j := by
  suffices ∀ k : ℕ, ∀ M : Matrix ι ι ℝ, M ∈ doublyStochastic ℝ ι →
      (univ.filter fun p : ι × ι ↦ 0 < M p.1 p.2).card ≤ k →
      ∃ σ : Equiv.Perm ι, (∀ i, 0 < M i (σ i)) ∧
        ∑ i, c i (σ i) ≤ ∑ i, ∑ j, M i j * c i j from
    this _ M hM le_rfl
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hemp : (univ.filter fun p : ι × ι ↦ 0 < M p.1 p.2) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hsum := sum_row_of_mem_doublyStochastic hM i₀
      have hzero : ∀ j, M i₀ j = 0 := fun j ↦ by
        have hnot : (i₀, j) ∉ univ.filter (fun p : ι × ι ↦ 0 < M p.1 p.2) := by
          simp [hemp]
        simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (nonneg_of_mem_doublyStochastic hM)
      simp [hzero] at hsum
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      exact ⟨Equiv.refl ι, fun i ↦ isEmptyElim i, by simp⟩
  | succ k ih =>
    intro M hM hk
    by_cases hne : Nonempty ι
    · let t : ι → Finset ι := fun i ↦ univ.filter fun j ↦ 0 < M i j
      have hHall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
        intro s
        have hcast : (s.card : ℝ) ≤ ((s.biUnion t).card : ℝ) := by
          calc
            (s.card : ℝ) = ∑ i ∈ s, (1 : ℝ) := by simp
            _ = ∑ i ∈ s, ∑ j : ι, M i j :=
              Finset.sum_congr rfl fun i _ ↦ (sum_row_of_mem_doublyStochastic hM i).symm
            _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
              have hnot : j ∉ t i := fun hmem ↦ hj (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
              simp only [t, mem_filter, mem_univ, true_and, not_lt] at hnot
              exact le_antisymm hnot (nonneg_of_mem_doublyStochastic hM)
            _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j := Finset.sum_comm
            _ ≤ ∑ j ∈ s.biUnion t, ∑ i : ι, M i j :=
              Finset.sum_le_sum fun j _ ↦
                Finset.sum_le_univ_sum_of_nonneg fun i ↦ nonneg_of_mem_doublyStochastic hM
            _ = ∑ j ∈ s.biUnion t, (1 : ℝ) :=
              Finset.sum_congr rfl fun j _ ↦ sum_col_of_mem_doublyStochastic hM j
            _ = ((s.biUnion t).card : ℝ) := by simp
        exact_mod_cast hcast
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
      let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hσ_pos : ∀ i, 0 < M i (σ i) := fun i ↦ by
        have := hfmem i
        simp only [t, mem_filter, mem_univ, true_and] at this
        exact this
      have huniv_ne : (univ : Finset ι).Nonempty := Finset.univ_nonempty
      set lam := univ.inf' huniv_ne (fun i ↦ M i (σ i)) with hlam_def
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' huniv_ne (fun i ↦ M i (σ i))
      have hi₀' : lam = M i₀ (σ i₀) := hlam_def.trans hi₀
      have hlam_pos : 0 < lam := by rw [hi₀']; exact hσ_pos i₀
      have hlam_le : ∀ i, lam ≤ M i (σ i) := fun i ↦ Finset.inf'_le _ (mem_univ i)
      have hlam_le_one : lam ≤ 1 := (hlam_le i₀).trans (le_one_of_mem_doublyStochastic hM)
      by_cases hlam1 : lam = 1
      · have hM_eq : ∀ i j, M i j = if j = σ i then 1 else 0 := by
          intro i j
          have h1 : M i (σ i) = 1 :=
            le_antisymm (le_one_of_mem_doublyStochastic hM) (hlam1 ▸ hlam_le i)
          by_cases hj : j = σ i
          · subst hj; simp [h1]
          · simp only [hj, ↓reduceIte]
            have hsum := sum_row_of_mem_doublyStochastic hM i
            rw [← Finset.add_sum_erase _ _ (mem_univ (σ i)), h1] at hsum
            have hrest0 : ∑ x ∈ univ.erase (σ i), M i x = 0 := by linarith
            have hjmem : j ∈ univ.erase (σ i) := mem_erase.mpr ⟨hj, mem_univ j⟩
            exact (Finset.sum_eq_zero_iff_of_nonneg
              (fun x _ ↦ nonneg_of_mem_doublyStochastic hM)).mp hrest0 j hjmem
        refine ⟨σ, hσ_pos, le_of_eq ?_⟩
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hM_eq]
      · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam_le_one hlam1
        have h1m : 0 < 1 - lam := sub_pos.mpr hlam_lt
        let M' : Matrix ι ι ℝ :=
          fun i j ↦ (M i j - if j = σ i then lam else 0) / (1 - lam)
        have hM'_ds : M' ∈ doublyStochastic ℝ ι := by
          rw [mem_doublyStochastic_iff_sum]
          refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
          · refine div_nonneg ?_ h1m.le
            split_ifs with hj
            · subst hj; linarith [hlam_le i]
            · linarith [nonneg_of_mem_doublyStochastic hM (i := i) (j := j)]
          · simp only [M', ← Finset.sum_div, Finset.sum_sub_distrib,
              sum_row_of_mem_doublyStochastic hM i, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
            exact div_self h1m.ne'
          · simp only [M', ← Finset.sum_div, Finset.sum_sub_distrib,
              sum_col_of_mem_doublyStochastic hM j]
            have hcol : ∑ i : ι, (if j = σ i then lam else 0) = lam := by
              have hEq : (fun i : ι ↦ if j = σ i then lam else 0) =
                  fun i : ι ↦ if i = σ.symm j then lam else 0 := by
                ext i; simp [Equiv.eq_symm_apply, eq_comm]
              rw [hEq, Finset.sum_ite_eq']
              simp
            rw [hcol]
            exact div_self h1m.ne'
        have hsupp_sub :
            (univ.filter fun p : ι × ι ↦ 0 < M' p.1 p.2) ⊂
              (univ.filter fun p : ι × ι ↦ 0 < M p.1 p.2) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun ⟨i, j⟩ hp ↦ ?_, fun heq ↦ ?_⟩
          · simp only [mem_filter, mem_univ, true_and, M'] at hp ⊢
            have hnum : 0 < M i j - if j = σ i then lam else 0 :=
              (div_pos_iff_of_pos_right h1m).mp hp
            split_ifs at hnum <;> linarith
          · have hmem : (i₀, σ i₀) ∈ univ.filter (fun p : ι × ι ↦ 0 < M p.1 p.2) := by
              simp [hσ_pos i₀]
            rw [← heq] at hmem
            simp only [mem_filter, mem_univ, true_and, M', ↓reduceIte] at hmem
            rw [← hi₀', sub_self, zero_div] at hmem
            exact lt_irrefl 0 hmem
        have hcard_lt :
            (univ.filter fun p : ι × ι ↦ 0 < M' p.1 p.2).card ≤ k :=
          Nat.lt_succ_iff.mp ((Finset.card_lt_card hsupp_sub).trans_le hk)
        obtain ⟨τ, hτ_pos', hτ_cost⟩ := ih M' hM'_ds hcard_lt
        have hτ_pos : ∀ i, 0 < M i (τ i) := fun i ↦ by
          have hmem : (i, τ i) ∈ univ.filter (fun p : ι × ι ↦ 0 < M' p.1 p.2) := by
            simp [hτ_pos' i]
          have hmem2 := hsupp_sub.1 hmem
          simpa using hmem2
        have hconv :
            ∑ i, ∑ j, M i j * c i j =
              lam * ∑ i, c i (σ i) + (1 - lam) * ∑ i, ∑ j, M' i j * c i j := by
          have hterm : ∀ i j, M i j * c i j =
              (if j = σ i then lam else 0) * c i j + (1 - lam) * (M' i j * c i j) := by
            intro i j
            simp only [M']
            field_simp [h1m.ne']
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Finset.sum_ite_eq']
        rcases le_total (∑ i, c i (σ i)) (∑ i, c i (τ i)) with hστ | hτσ
        · refine ⟨σ, hσ_pos, ?_⟩
          nlinarith
        · refine ⟨τ, hτ_pos, ?_⟩
          nlinarith
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      exact ⟨Equiv.refl ι, fun i ↦ isEmptyElim i, by simp⟩

/-- Build a cycle cover of `G` from a permutation `σ` with `∀ i, G.Adj i (σ i)`. -/
def permToCycleCover {G : SimpleGraph ι} (σ : Equiv.Perm ι) (hadj : ∀ i, G.Adj i (σ i)) :
    CycleCover G where
  mult e := (univ.filter fun i : ι ↦ s(i, σ i) = e).card
  mem_edgeSet e he := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp he
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [← hi, SimpleGraph.mem_edgeSet]
    exact hadj i
  degree_two v := by
    have hneq : σ v ≠ v := (hadj v).ne'
    have hneq' : σ.symm v ≠ v := by
      intro h; exact hneq (by simpa [h] using Equiv.apply_symm_apply σ v)
    have hsum :
        ∑ u ∈ univ.erase v, (univ.filter fun i : ι ↦ s(i, σ i) = s(v, u)).card =
          (univ.filter fun i : ι ↦ v ∈ s(i, σ i)).card := by
      have hbi :
          (univ.erase v).biUnion (fun u ↦ univ.filter fun i : ι ↦ s(i, σ i) = s(v, u)) =
            univ.filter (fun i : ι ↦ v ∈ s(i, σ i)) := by
        ext i
        simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, true_and]
        constructor
        · rintro ⟨u, _, hu⟩
          rw [hu]
          exact Sym2.mem_mk_left v u
        · intro hv
          rcases Sym2.mem_iff.mp hv with rfl | hEq
          · exact ⟨σ v, hneq, rfl⟩
          · refine ⟨i, ?_, by rw [← hEq, Sym2.eq_swap]⟩
            intro hi
            subst hi
            exact (hadj i).ne hEq
      rw [← hbi, Finset.card_biUnion]
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
      have heq : s(v, u₁) = s(v, u₂) := hi₁.symm.trans hi₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
      · exact hne h
      · exact hne (h₂.trans h₁)
    rw [hsum]
    have hfilt : (univ.filter fun i : ι ↦ v ∈ s(i, σ i)) = {v, σ.symm v} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | h)
        · left; rfl
        · right; exact (Equiv.eq_symm_apply σ).mpr h.symm
      · rintro (rfl | rfl)
        · left; rfl
        · right; simp
    rw [hfilt, Finset.card_pair hneq'.symm]

theorem permToCycleCover_mult {G : SimpleGraph ι} (σ : Equiv.Perm ι)
    (hadj : ∀ i, G.Adj i (σ i)) (e : Sym2 ι) :
    (permToCycleCover σ hadj).mult e = (univ.filter fun i : ι ↦ s(i, σ i) = e).card := by
  rfl

theorem permToCycleCover_weight {G : SimpleGraph ι} (σ : Equiv.Perm ι)
    (hadj : ∀ i, G.Adj i (σ i)) (w : Sym2 ι → ℝ) :
    (permToCycleCover σ hadj).weight w = ∑ i : ι, w s(i, σ i) := by
  rw [CycleCover.weight_eq_sum]
  simp only [permToCycleCover]
  have hfib :
      ∑ i : ι, w s(i, σ i) =
        ∑ e : Sym2 ι, ∑ i ∈ univ.filter (fun i : ι ↦ s(i, σ i) = e), w s(i, σ i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ι ↦ s(i, σ i)) (fun _ _ ↦ mem_univ _)]
  rw [hfib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hconst : ∑ i ∈ univ.filter (fun i : ι ↦ s(i, σ i) = e), w s(i, σ i) =
      ∑ _i ∈ univ.filter (fun i : ι ↦ s(i, σ i) = e), w e :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- **LP Strong Duality for Radius-Sum Maximization**: for `n ≥ 2` points in any pseudometric
space, primal and dual optima exist and are equal (`main.tex:156-163`). -/
theorem exists_primal_dual_eq [PseudoMetricSpace X] (p : ι → X) (hcard : 2 ≤ Fintype.card ι) :
    ∃ (r : ι → ℝ) (w : Sym2 ι → ℝ),
      IsMaxRadiusSum p r ∧ IsDualOptimal p w ∧ radiusSum r = dualObjective p w := by
  let A : Matrix (Sym2 ι) ι ℝ := fun e i ↦ if ¬ e.IsDiag ∧ i ∈ e then 1 else 0
  let b : Sym2 ι → ℝ := edgeDist p
  let c : ι → ℝ := fun _ ↦ 1
  have hmulVec : ∀ (r : ι → ℝ) (e : Sym2 ι),
      (A *ᵥ r) e =
        if e.IsDiag then 0 else Sym2.lift ⟨fun i j ↦ r i + r j, fun _ _ ↦ add_comm _ _⟩ e := by
    intro r e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Matrix.mulVec, dotProduct, A, Sym2.mk_isDiag_iff, Sym2.lift_mk]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, not_false_eq_true, true_and, ↓reduceIte, Sym2.mem_iff, ite_mul, one_mul,
          zero_mul]
        rw [← Finset.sum_filter]
        have hfilt : (univ.filter fun k : ι ↦ k = i ∨ k = j) = {i, j} := by
          ext k; simp
        rw [hfilt, Finset.sum_pair hij]
  have hprimal_iff : ∀ r : ι → ℝ, (0 ≤ r ∧ A *ᵥ r ≤ b) ↔ IsNonoverlappingRadii p r := by
    intro r
    rw [isNonoverlappingRadii_iff]
    constructor
    · rintro ⟨hr0, hAr⟩
      refine ⟨hr0, fun i j hij ↦ ?_⟩
      have h := hAr s(i, j)
      rw [hmulVec] at h
      simpa [b, Sym2.mk_isDiag_iff, hij] using h
    · intro hr
      refine ⟨hr.1, fun e ↦ ?_⟩
      rw [hmulVec]
      induction e using Sym2.ind with
      | _ i j =>
        by_cases hij : i = j
        · subst hij; simp [b]
        · simpa [b, Sym2.mk_isDiag_iff, hij] using hr.2 i j hij
  have hvecMul : ∀ (y : Sym2 ι → ℝ) (i : ι),
      (y ᵥ* A) i = vertexWeight (fun e ↦ if e.IsDiag then 0 else y e) i := by
    intro y i
    simp only [Matrix.vecMul, dotProduct, A, vertexWeight_eq]
    have hbij :
        ∑ e : Sym2 ι, y e * (if ¬ e.IsDiag ∧ i ∈ e then (1 : ℝ) else 0) =
          ∑ j ∈ univ.erase i, y s(i, j) := by
      have hsupp :
          ∑ e : Sym2 ι, y e * (if ¬ e.IsDiag ∧ i ∈ e then (1 : ℝ) else 0) =
            ∑ e ∈ (univ.erase i).image (fun j ↦ s(i, j)), y e := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter (s := univ) (p := fun e : Sym2 ι ↦ ¬ e.IsDiag ∧ i ∈ e)]
        have hfilt :
            (univ.filter fun e : Sym2 ι ↦ ¬ e.IsDiag ∧ i ∈ e) =
              (univ.erase i).image (fun j ↦ s(i, j)) := by
          ext e
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨hab, rfl | rfl⟩
              · exact ⟨b, Ne.symm hab, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨a, hab, Or.inr ⟨rfl, rfl⟩⟩
            · rintro ⟨j, hji, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨Ne.symm hji, Or.inl rfl⟩
              · exact ⟨hji, Or.inr rfl⟩
        rw [hfilt]
      rw [hsupp, Finset.sum_image]
      intro j₁ hj₁ j₂ hj₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, _⟩
      · exact h
      · exact ((mem_erase.mp hj₂).1 h₁.symm).elim
    rw [hbij]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    simp [Sym2.mk_isDiag_iff, hij]
  have hP : ∃ x : ι → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b :=
    ⟨0, (hprimal_iff 0).mpr (isNonoverlappingRadii_zero p)⟩
  have hD : ∃ y : Sym2 ι → ℝ, 0 ≤ y ∧ c ≤ y ᵥ* A := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun i ↦ ?_⟩
    rw [hvecMul]
    simp only [c, vertexWeight_eq]
    have h1 : ∑ j ∈ univ.erase i, (if (s(i, j) : Sym2 ι).IsDiag then (0 : ℝ) else 1) =
        ((univ.erase i).card : ℝ) := by
      have hcongr : ∑ j ∈ univ.erase i, (if (s(i, j) : Sym2 ι).IsDiag then (0 : ℝ) else 1) =
          ∑ _j ∈ univ.erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [Sym2.mk_isDiag_iff, (mem_erase.mp hj).1.symm]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]
    have : 1 ≤ Fintype.card ι - 1 := by omega
    exact_mod_cast this
  obtain ⟨v, ⟨⟨r, hr_mem, hr_val⟩, hr_max⟩, ⟨⟨y, hy_mem, hy_val⟩, hy_min⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  dsimp only at hr_val hy_val
  let w : Sym2 ι → ℝ := fun e ↦ if e.IsDiag then 0 else y e
  have hr_feas : IsNonoverlappingRadii p r := (hprimal_iff r).mp hr_mem
  have hw_feas : IsDualFeasible w := by
    rw [isDualFeasible_iff]
    refine ⟨fun e he ↦ by simp [w, he], fun e ↦ ?_, fun i ↦ ?_⟩
    · simp only [w]; split_ifs
      · exact le_rfl
      · exact hy_mem.1 e
    · rw [← hvecMul y i]; exact hy_mem.2 i
  have hr_sum : c ⬝ᵥ r = radiusSum r := by simp [dotProduct, c, radiusSum_eq_sum]
  have hw_obj : y ⬝ᵥ b = dualObjective p w := by
    rw [dualObjective_eq_sum]
    simp only [dotProduct, b, w]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij; simp
      · simp [Sym2.mk_isDiag_iff, hij]
  refine ⟨r, w, ?_, ?_, ?_⟩
  · rw [isMaxRadiusSum_iff]
    refine ⟨hr_feas, fun r' hr' ↦ ?_⟩
    rw [← hr_sum, hr_val]
    have := hr_max ⟨r', (hprimal_iff r').mpr hr', rfl⟩
    simpa [dotProduct, c, radiusSum_eq_sum] using this
  · rw [isDualOptimal_iff]
    refine ⟨hw_feas, fun w' hw' ↦ ?_⟩
    rw [isDualFeasible_iff] at hw'
    rw [← hw_obj, hy_val]
    have hw'_mem : 0 ≤ w' ∧ c ≤ w' ᵥ* A := by
      refine ⟨hw'.2.1, fun i ↦ ?_⟩
      rw [hvecMul]
      have heq : (fun e ↦ if e.IsDiag then 0 else w' e) = w' := by
        ext e; split_ifs with he
        · exact (hw'.1 e he).symm
        · rfl
      rw [heq]; exact hw'.2.2 i
    have := hy_min ⟨w', hw'_mem, rfl⟩
    simpa [dotProduct, b, dualObjective_eq_sum] using this
  · rw [← hr_sum, hr_val, ← hy_val, hw_obj]

/-- **Lemma 2 (`lem:dual-equality`, `main.tex:165-174`)**: for distances obeying the triangle
inequality (`n ≥ 2`), there is an optimal solution to the dual linear program in which the incident
edge weights at each vertex total exactly `1`. -/
theorem lemma_dual_equality [PseudoMetricSpace X] (p : ι → X) (hcard : 2 ≤ Fintype.card ι) :
    ∃ w : Sym2 ι → ℝ, IsDualOptimal p w ∧ IsDualExact w := by
  obtain ⟨_, w₀, _, hw₀_opt, _⟩ := exists_primal_dual_eq p hcard
  rw [isDualOptimal_iff] at hw₀_opt
  obtain ⟨w, hw_ex, hw_le⟩ := exists_dualExact_le p hw₀_opt.1
  refine ⟨w, ?_, hw_ex⟩
  rw [isDualOptimal_iff]
  exact ⟨hw_ex.isDualFeasible, fun w' hw' ↦ hw_le.trans (hw₀_opt.2 w' hw')⟩

/-- Existence of a simultaneous maximum-radius-sum ball system and minimum cycle cover of `K_n`
whose weights satisfy `radiusSum r = C.weight (edgeDist p) / 2` (`main.tex:183-190`). -/
theorem exists_maxRadiusSum_and_minCycleCover [PseudoMetricSpace X] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) :
    ∃ (r : ι → ℝ) (C : CycleCover (⊤ : SimpleGraph ι)),
      IsMaxRadiusSum p r ∧ IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) C ∧
      radiusSum r = C.weight (edgeDist p) / 2 := by
  obtain ⟨r, w₀, hr_opt, hw₀_opt, hval⟩ := exists_primal_dual_eq p hcard
  rw [isDualOptimal_iff] at hw₀_opt
  obtain ⟨w, hw_ex, hw_le⟩ := exists_dualExact_le p hw₀_opt.1
  have hr_feas : IsNonoverlappingRadii p r := (isMaxRadiusSum_iff.mp hr_opt).1
  have hw_obj : dualObjective p w = radiusSum r :=
    le_antisymm (hw_le.trans hval.symm.le) (radiusSum_le_dualObjective hr_feas hw_ex.isDualFeasible)
  have hw_ex' := isDualExact_iff.mp hw_ex
  let M : Matrix ι ι ℝ := fun i j ↦ w s(i, j)
  have hM_ds : M ∈ doublyStochastic ℝ ι := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ hw_ex'.2.1 s(i, j), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have h0 : w s(i, i) = 0 := hw_ex'.1 s(i, i) (Sym2.mk_isDiag_iff.mpr rfl)
      have hrow := hw_ex'.2.2 i
      rw [vertexWeight_eq] at hrow
      simpa [M, h0] using hrow
    · rw [← Finset.add_sum_erase _ _ (mem_univ j)]
      have h0 : w s(j, j) = 0 := hw_ex'.1 s(j, j) (Sym2.mk_isDiag_iff.mpr rfl)
      have hcomm : ∑ i ∈ univ.erase j, M i j = ∑ i ∈ univ.erase j, w s(j, i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [M]; rw [Sym2.eq_swap]
      have hcol := hw_ex'.2.2 j
      rw [vertexWeight_eq] at hcol
      simpa [M, h0, hcomm] using hcol
  obtain ⟨σ, hσ_pos, hσ_cost⟩ :=
    exists_perm_le_doublyStochastic_cost M hM_ds (fun i j ↦ dist (p i) (p j))
  have hσ_adj : ∀ i, (⊤ : SimpleGraph ι).Adj i (σ i) := by
    intro i hi
    have h0 : M i (σ i) = 0 := by
      dsimp only [M]
      rw [← hi]
      exact hw_ex'.1 s(i, i) (Sym2.mk_isDiag_iff.mpr rfl)
    linarith [hσ_pos i]
  let C : CycleCover (⊤ : SimpleGraph ι) := permToCycleCover σ hσ_adj
  have hM_cost : ∑ i, ∑ j, M i j * dist (p i) (p j) = 2 * dualObjective p w := by
    rw [dualObjective_eq_sum]
    simp only [M]
    rw [← Fintype.sum_prod_type', Finset.mul_sum]
    have hpart :
        ∑ x : ι × ι, w s(x.1, x.2) * dist (p x.1) (p x.2) =
          ∑ e : Sym2 ι, ∑ x ∈ univ.filter (fun q : ι × ι ↦ s(q.1, q.2) = e),
            w s(x.1, x.2) * dist (p x.1) (p x.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ι × ι ↦ s(q.1, q.2))
        (fun _ _ ↦ mem_univ _)]
    rw [hpart]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst hab
        have h0 : w s(a, a) = 0 := hw_ex'.1 s(a, a) (Sym2.mk_isDiag_iff.mpr rfl)
        have hfib : (univ.filter fun q : ι × ι ↦ s(q.1, q.2) = s(a, a)) = {(a, a)} := by
          ext ⟨u, v⟩; simp
        rw [hfib, Finset.sum_singleton]
        simp [h0]
      · have hfib : (univ.filter fun q : ι × ι ↦ s(q.1, q.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩; simp
        have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
        rw [hfib, Finset.sum_pair hne, edgeDist_mk, dist_comm (p b) (p a),
          Sym2.eq_swap (a := b) (b := a)]
        ring
  have hC_weight : C.weight (edgeDist p) ≤ 2 * radiusSum r := by
    rw [permToCycleCover_weight]
    have hsum_eq : ∑ i : ι, edgeDist p s(i, σ i) = ∑ i : ι, dist (p i) (p (σ i)) :=
      Finset.sum_congr rfl fun i _ ↦ edgeDist_mk p i (σ i)
    rw [hsum_eq]
    linarith [hσ_cost, hM_cost, hw_obj]
  have hC_ge : radiusSum r ≤ C.weight (edgeDist p) / 2 :=
    C.radiusSum_le_half_weight hr_feas
  have hC_eq : radiusSum r = C.weight (edgeDist p) / 2 := by linarith
  refine ⟨r, C, hr_opt, ?_, hC_eq⟩
  rw [isMinCycleCover_iff]
  intro C'
  have hC'_ge : radiusSum r ≤ C'.weight (edgeDist p) / 2 := C'.radiusSum_le_half_weight hr_feas
  linarith

/-- **Theorem 4 (`thm:dual`, `main.tex:183-190`)**: the maximum sum of radii of nonoverlapping
balls centered at points `p_i` (`n ≥ 2`) equals half the weight of any minimum cycle cover of the
complete geometric graph on `p_i`. -/
theorem theorem_dual [PseudoMetricSpace X] {p : ι → X} (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {C : CycleCover (⊤ : SimpleGraph ι)}
    (hr : IsMaxRadiusSum p r) (hC : IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) C) :
    radiusSum r = C.weight (edgeDist p) / 2 := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hEq⟩ := exists_maxRadiusSum_and_minCycleCover p hcard
  rw [isMaxRadiusSum_iff] at hr hr₀
  rw [isMinCycleCover_iff] at hC hC₀
  have hrr : radiusSum r = radiusSum r₀ := le_antisymm (hr₀.2 r hr.1) (hr.2 r₀ hr₀.1)
  have hCC : C.weight (edgeDist p) = C₀.weight (edgeDist p) := le_antisymm (hC C₀) (hC₀ C)
  rw [hrr, hCC, hEq]

end BirkhoffAndDual

/-! ### Even-Cycle Elimination (`main.tex:200`) & Corollary 6 (`cor:opt`, `main.tex:208-215`) -/

section EvenCyclesAndCorollary

variable {ι X : Type*} [Fintype ι]

/-- A permutation `σ` has no even cycles of length `≥ 4` if every cycle of `σ` has length `2` or
odd length `≥ 3` (`main.tex:200`). -/
def PermHasNoLongEvenCycles (σ : Equiv.Perm ι) : Prop :=
  ∀ i : ι, (σ (σ i) = i ∧ σ i ≠ i) ∨ Odd (Function.minimalPeriod σ i)

omit [Fintype ι] in
theorem permHasNoLongEvenCycles_iff {σ : Equiv.Perm ι} :
    PermHasNoLongEvenCycles σ ↔
      ∀ i : ι, (σ (σ i) = i ∧ σ i ≠ i) ∨ Odd (Function.minimalPeriod σ i) :=
  Iff.rfl

/-- Every permutation `σ` with `∀ i, G.Adj i (σ i)` can be replaced by a permutation `σ'` with
`∀ i, G.Adj i (σ' i)`, no even cycles of length `≥ 4`, and no larger total weight
(`main.tex:200`). -/
theorem exists_perm_no_long_even_cycles {G : SimpleGraph ι} (w : Sym2 ι → ℝ)
    (σ : Equiv.Perm ι) (hadj : ∀ i, G.Adj i (σ i)) :
    ∃ σ' : Equiv.Perm ι, (∀ i, G.Adj i (σ' i)) ∧ PermHasNoLongEvenCycles σ' ∧
      ∑ i, w s(i, σ' i) ≤ ∑ i, w s(i, σ i) := by
  classical
  suffices ∀ k : ℕ, ∀ σ : Equiv.Perm ι, (∀ i, G.Adj i (σ i)) →
      (univ.filter fun i ↦
          Even (Function.minimalPeriod σ i) ∧ 4 ≤ Function.minimalPeriod σ i).card ≤ k →
      ∃ σ' : Equiv.Perm ι, (∀ i, G.Adj i (σ' i)) ∧ PermHasNoLongEvenCycles σ' ∧
        ∑ i, w s(i, σ' i) ≤ ∑ i, w s(i, σ i) from
    this _ σ hadj le_rfl
  intro k
  induction k with
  | zero =>
    intro σ hadj hk
    have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    refine ⟨σ, hadj, ?_, le_rfl⟩
    rw [permHasNoLongEvenCycles_iff]
    intro i
    by_cases hodd : Odd (Function.minimalPeriod σ i)
    · exact Or.inr hodd
    · left
      have heven : Even (Function.minimalPeriod σ i) := Nat.not_odd_iff_even.mp hodd
      have hlt4 : Function.minimalPeriod σ i < 4 := by
        by_contra hge
        push Not at hge
        have : i ∈ univ.filter
            (fun j ↦ Even (Function.minimalPeriod σ j) ∧ 4 ≤ Function.minimalPeriod σ j) := by
          simp [heven, hge]
        simp [hemp] at this
      have hpos : 0 < Function.minimalPeriod σ i :=
        Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)
      have hne1 : Function.minimalPeriod σ i ≠ 1 := by
        intro h1
        have hfix : σ i = i := by
          have := Function.iterate_minimalPeriod (f := (σ : ι → ι)) (x := i)
          simpa [h1] using this
        exact (hadj i).ne hfix.symm
      obtain ⟨m, hm⟩ := heven
      have hp2 : Function.minimalPeriod σ i = 2 := by omega
      have hiter := Function.iterate_minimalPeriod (f := (σ : ι → ι)) (x := i)
      rw [hp2] at hiter
      exact ⟨by simpa using hiter, (hadj i).ne'⟩
  | succ k ih =>
    intro σ hadj hk
    let bad := univ.filter fun i ↦
      Even (Function.minimalPeriod σ i) ∧ 4 ≤ Function.minimalPeriod σ i
    by_cases hbad : bad.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hbad
      have hx₀' := (mem_filter.mp hx₀).2
      set L := Function.minimalPeriod σ x₀
      obtain ⟨m, hm⟩ := hx₀'.1
      have hL_eq : L = 2 * m := by omega
      have hm2 : 2 ≤ m := by omega
      have hL_pos : 0 < L := by omega
      let orb : Finset ι := (Finset.range L).image fun t ↦ (σ^[t]) x₀
      have horb_inj : Set.InjOn (fun t : ℕ ↦ (σ^[t]) x₀) (Finset.range L : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        exact Function.iterate_injOn_Iio_minimalPeriod
          (Finset.mem_range.mp ht₁) (Finset.mem_range.mp ht₂) heq
      have hσ_orb : ∀ t, (σ^[t]) x₀ ∈ orb := by
        intro t
        have hmod : (σ^[t]) x₀ = (σ^[t % L]) x₀ :=
          ((Function.isPeriodicPt_minimalPeriod σ x₀).iterate_mod_apply t).symm
        rw [hmod]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt t hL_pos))
      let idxOf (y : ι) (hy : y ∈ orb) : ℕ :=
        Classical.choose (Finset.mem_image.mp hy)
      have hidx_spec : ∀ (y : ι) (hy : y ∈ orb),
          idxOf y hy < L ∧ (σ^[idxOf y hy]) x₀ = y := fun y hy ↦ by
        have h := Classical.choose_spec (Finset.mem_image.mp hy)
        exact ⟨Finset.mem_range.mp h.1, h.2⟩
      have hidx_eq : ∀ t < L, idxOf ((σ^[t]) x₀) (hσ_orb t) = t := fun t ht ↦ by
        have hs := hidx_spec _ (hσ_orb t)
        exact horb_inj (Finset.mem_range.mpr hs.1) (Finset.mem_range.mpr ht) hs.2
      let stepPair (parity : ℕ) (t : ℕ) : ℕ :=
        if t % 2 = parity then (t + 1) % L else (t + L - 1) % L
      have hstep_lt : ∀ parity t, stepPair parity t < L := fun parity t ↦ by
        unfold stepPair; split_ifs <;> exact Nat.mod_lt _ hL_pos
      have hstep_invol : ∀ parity, parity < 2 → ∀ t < L,
          stepPair parity (stepPair parity t) = t := by
        intro parity hp t ht
        unfold stepPair
        split_ifs with h1 h2 h3
        · have hpar : ((t + 1) % L) % 2 = (t + 1) % 2 := by
            rw [Nat.mod_mod_of_dvd _ ⟨m, hL_eq⟩]
          omega
        · have h1' : (t + 1) % L + L - 1 = t + L ∨ (t + 1) % L + L - 1 = t := by
            by_cases ht1 : t + 1 < L
            · rw [Nat.mod_eq_of_lt ht1]; omega
            · have : t + 1 = L := by omega
              rw [this, Nat.mod_self]; omega
          rcases h1' with h | h
          · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · rw [h, Nat.mod_eq_of_lt ht]
        · have h1' : (t + L - 1) % L + 1 = t + L ∨ (t + L - 1) % L + 1 = t := by
            by_cases ht0 : t = 0
            · subst ht0
              have : (0 + L - 1) % L = L - 1 := by
                have hlt : L - 1 < L := by omega
                rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]
              rw [this]; omega
            · have hsub : t + L - 1 = (t - 1) + L := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          rcases h1' with h | h
          · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · rw [h, Nat.mod_eq_of_lt ht]
        · have hpar : ((t + L - 1) % L) % 2 = (t + L - 1) % 2 := by
            rw [Nat.mod_mod_of_dvd _ ⟨m, hL_eq⟩]
          omega
      let buildPerm (parity : ℕ) (hp : parity < 2) : Equiv.Perm ι :=
        let f : ι → ι := fun y ↦
          if hy : y ∈ orb then (σ^[stepPair parity (idxOf y hy)]) x₀ else σ y
        have hbi : Function.Bijective f := by
          refine Finite.injective_iff_bijective.mp fun y₁ y₂ heq ↦ ?_
          dsimp only [f] at heq
          by_cases h1 : y₁ ∈ orb <;> by_cases h2 : y₂ ∈ orb
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hstep_eq := horb_inj (Finset.mem_range.mpr (hstep_lt parity _))
              (Finset.mem_range.mpr (hstep_lt parity _)) heq
            have hi_eq : idxOf y₁ h1 = idxOf y₂ h2 := by
              have e1 := hstep_invol parity hp _ (hidx_spec y₁ h1).1
              have e2 := hstep_invol parity hp _ (hidx_spec y₂ h2).1
              rw [hstep_eq] at e1; exact e1.symm.trans e2
            rw [← (hidx_spec y₁ h1).2, ← (hidx_spec y₂ h2).2, hi_eq]
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hmem : σ y₂ ∈ orb := heq ▸ hσ_orb _
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
            have hy2 : y₂ = (σ^[t + L - 1]) x₀ := by
              apply σ.injective
              rw [← ht, ← Function.iterate_succ_apply' σ]
              have hsucc : (t + L - 1).succ = t + L := by omega
              rw [hsucc, Function.iterate_add_apply,
                (Function.isPeriodicPt_minimalPeriod σ x₀).eq]
            exact (h2 (hy2 ▸ hσ_orb _)).elim
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hmem : σ y₁ ∈ orb := heq.symm ▸ hσ_orb _
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
            have hy1 : y₁ = (σ^[t + L - 1]) x₀ := by
              apply σ.injective
              rw [← ht, ← Function.iterate_succ_apply' σ]
              have hsucc : (t + L - 1).succ = t + L := by omega
              rw [hsucc, Function.iterate_add_apply,
                (Function.isPeriodicPt_minimalPeriod σ x₀).eq]
            exact (h1 (hy1 ▸ hσ_orb _)).elim
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact σ.injective heq
        Equiv.ofBijective f hbi
      have hbuild_adj : ∀ parity (hp : parity < 2) (y : ι),
          G.Adj y (buildPerm parity hp y) := by
        intro parity hp y
        change G.Adj y (if hy : y ∈ orb then (σ^[stepPair parity (idxOf y hy)]) x₀ else σ y)
        split_ifs with hy
        · set t := idxOf y hy
          have hy_eq : (σ^[t]) x₀ = y := (hidx_spec y hy).2
          unfold stepPair
          split_ifs with hpar
          · have hnext : (σ^[(t + 1) % L]) x₀ = σ y := by
              rw [← hy_eq, ← Function.iterate_succ_apply' σ]
              exact (Function.isPeriodicPt_minimalPeriod σ x₀).iterate_mod_apply (t + 1)
            rw [hnext]; exact hadj y
          · have hprev : σ ((σ^[(t + L - 1) % L]) x₀) = y := by
              rw [← Function.iterate_succ_apply' σ, ← hy_eq]
              have h1 :=
                (Function.isPeriodicPt_minimalPeriod σ x₀).iterate_mod_apply (t + L - 1)
              have h2 : (σ^[(t + L - 1) % L + 1]) x₀ = (σ^[t + L - 1 + 1]) x₀ := by
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
              rw [h2]
              have h3 : t + L - 1 + 1 = t + L := by omega
              rw [h3, Function.iterate_add_apply, (Function.isPeriodicPt_minimalPeriod σ x₀).eq]
            rw [← hprev]
            exact (hadj _).symm
        · exact hadj y
      have hsum_pair :
          ∑ i ∈ orb, w s(i, buildPerm 0 (by omega) i) +
            ∑ i ∈ orb, w s(i, buildPerm 1 (by omega) i) =
          2 * ∑ i ∈ orb, w s(i, σ i) := by
        have hrew : ∀ (g : ι → ℝ), ∑ i ∈ orb, g i = ∑ t ∈ Finset.range L, g ((σ^[t]) x₀) :=
          fun g ↦ Finset.sum_image (fun a ha b hb heq ↦ horb_inj ha hb heq)
        rw [hrew, hrew, hrew, ← Finset.sum_add_distrib]
        have hstep_sum : ∀ t ∈ Finset.range L,
            w s((σ^[t]) x₀, buildPerm 0 (by omega) ((σ^[t]) x₀)) +
              w s((σ^[t]) x₀, buildPerm 1 (by omega) ((σ^[t]) x₀)) =
            w s((σ^[t]) x₀, (σ^[(t + 1) % L]) x₀) +
              w s((σ^[t]) x₀, (σ^[(t + L - 1) % L]) x₀) := by
          intro t ht
          have htL := Finset.mem_range.mp ht
          have h0 : buildPerm 0 (by omega) ((σ^[t]) x₀) = (σ^[stepPair 0 t]) x₀ := by
            change (if hy : (σ^[t]) x₀ ∈ orb then _ else _) = _
            simp only [hσ_orb t, ↓reduceDIte, hidx_eq t htL]
          have h1 : buildPerm 1 (by omega) ((σ^[t]) x₀) = (σ^[stepPair 1 t]) x₀ := by
            change (if hy : (σ^[t]) x₀ ∈ orb then _ else _) = _
            simp only [hσ_orb t, ↓reduceDIte, hidx_eq t htL]
          rw [h0, h1]
          unfold stepPair
          rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar <;> simp [hpar, add_comm]
        rw [Finset.sum_congr rfl hstep_sum, Finset.sum_add_distrib]
        have hfwd : ∀ t ∈ Finset.range L, (σ^[(t + 1) % L]) x₀ = σ ((σ^[t]) x₀) := fun t _ ↦ by
          rw [← Function.iterate_succ_apply' σ]
          exact (Function.isPeriodicPt_minimalPeriod σ x₀).iterate_mod_apply (t + 1)
        have hsum1 : ∑ t ∈ Finset.range L, w s((σ^[t]) x₀, (σ^[(t + 1) % L]) x₀) =
            ∑ t ∈ Finset.range L, w s((σ^[t]) x₀, σ ((σ^[t]) x₀)) :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hfwd t ht]
        have hsum2 : ∑ t ∈ Finset.range L, w s((σ^[t]) x₀, (σ^[(t + L - 1) % L]) x₀) =
            ∑ t ∈ Finset.range L, w s((σ^[t]) x₀, σ ((σ^[t]) x₀)) := by
          refine Finset.sum_bij (fun t _ ↦ (t + L - 1) % L)
            (fun t _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hL_pos))
            (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
            (fun s hs ↦ ⟨(s + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), ?_⟩)
            (fun t ht ↦ ?_)
          · have h1 := Finset.mem_range.mp ht₁
            have h2 := Finset.mem_range.mp ht₂
            have hadd : ((t₁ + L - 1) % L + 1) % L = ((t₂ + L - 1) % L + 1) % L := by rw [heq]
            have hsimpl : ∀ a < L, ((a + L - 1) % L + 1) % L = a := fun a ha ↦ by
              rw [Nat.mod_add_mod]
              have : a + L - 1 + 1 = a + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            rw [hsimpl t₁ h1, hsimpl t₂ h2] at hadd; exact hadd
          · have hsL := Finset.mem_range.mp hs
            by_cases hs1 : s + 1 < L
            · rw [Nat.mod_eq_of_lt hs1]
              have : s + 1 + L - 1 = s + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsL]
            · have : s + 1 = L := by omega
              rw [this, Nat.mod_self]
              have : 0 + L - 1 = s := by omega
              rw [this, Nat.mod_eq_of_lt hsL]
          · rw [Sym2.eq_swap, ← hfwd _ (Finset.mem_range.mpr (Nat.mod_lt _ hL_pos))]
            have htL := Finset.mem_range.mp ht
            have hback : ((t + L - 1) % L + 1) % L = t := by
              rw [Nat.mod_add_mod]
              have : t + L - 1 + 1 = t + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt htL]
            rw [hback]
        rw [hsum1, hsum2]; ring
      have hchoose : ∃ parity : ℕ, ∃ hp : parity < 2,
          ∑ i : ι, w s(i, buildPerm parity hp i) ≤ ∑ i : ι, w s(i, σ i) := by
        have hsplit : ∀ parity (hp : parity < 2),
            ∑ i : ι, w s(i, buildPerm parity hp i) - ∑ i : ι, w s(i, σ i) =
              ∑ i ∈ orb, w s(i, buildPerm parity hp i) - ∑ i ∈ orb, w s(i, σ i) := by
          intro parity hp
          rw [← Finset.sum_sdiff (Finset.subset_univ orb),
            ← Finset.sum_sdiff (Finset.subset_univ orb)]
          have hout : ∑ i ∈ univ \ orb, w s(i, buildPerm parity hp i) =
              ∑ i ∈ univ \ orb, w s(i, σ i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hnot : i ∉ orb := (mem_sdiff.mp hi).2
            change w s(i, if hy : i ∈ orb then _ else σ i) = _
            simp only [hnot, ↓reduceDIte]
          rw [hout]; ring
        rcases le_total (∑ i ∈ orb, w s(i, buildPerm 0 (by omega) i))
            (∑ i ∈ orb, w s(i, buildPerm 1 (by omega) i)) with hle | hle
        · refine ⟨0, by omega, ?_⟩
          have := hsplit 0 (by omega); linarith
        · refine ⟨1, by omega, ?_⟩
          have := hsplit 1 (by omega); linarith
      obtain ⟨parity, hp, hcost_le⟩ := hchoose
      let σ₁ := buildPerm parity hp
      have hbad_sub :
          (univ.filter fun i ↦ Even (Function.minimalPeriod σ₁ i) ∧
            4 ≤ Function.minimalPeriod σ₁ i) ⊂ bad := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hy
          have hnot : y ∉ orb := by
            intro horb
            have hsq : σ₁ (σ₁ y) = y := by
              have h1 : σ₁ y = (σ^[stepPair parity (idxOf y horb)]) x₀ := by
                change (if hy' : y ∈ orb then _ else _) = _
                simp only [horb, ↓reduceDIte]
              change (if hy' : σ₁ y ∈ orb then _ else _) = y
              rw [h1]
              simp only [hσ_orb _, ↓reduceDIte, hidx_eq _ (hstep_lt parity _),
                hstep_invol parity hp _ (hidx_spec y horb).1, (hidx_spec y horb).2]
            have hper2 : Function.IsPeriodicPt (σ₁ : ι → ι) 2 y := by
              change σ₁ (σ₁ y) = y; exact hsq
            have hle2 : Function.minimalPeriod σ₁ y ≤ 2 := hper2.minimalPeriod_le (by omega)
            omega
          have hiter_eq : ∀ n : ℕ, (σ₁^[n]) y = (σ^[n]) y ∧ (σ^[n]) y ∉ orb := by
            intro n
            induction n with
            | zero => exact ⟨rfl, hnot⟩
            | succ n ihn =>
              have hstep_out : σ₁ ((σ^[n]) y) = σ ((σ^[n]) y) := by
                change (if hy' : (σ^[n]) y ∈ orb then _ else _) = _
                simp only [ihn.2, ↓reduceDIte]
              have hnext_out : σ ((σ^[n]) y) ∉ orb := by
                intro hmem
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
                have hprev : (σ^[n]) y = (σ^[t + L - 1]) x₀ := by
                  apply σ.injective
                  rw [← ht, ← Function.iterate_succ_apply' σ]
                  have hsucc : (t + L - 1).succ = t + L := by omega
                  rw [hsucc, Function.iterate_add_apply,
                    (Function.isPeriodicPt_minimalPeriod σ x₀).eq]
                exact ihn.2 (hprev ▸ hσ_orb _)
              exact ⟨by rw [Function.iterate_succ_apply', ihn.1, hstep_out,
                ← Function.iterate_succ_apply' σ], by rwa [Function.iterate_succ_apply']⟩
          have hper_eq : Function.minimalPeriod σ₁ y = Function.minimalPeriod σ y := by
            apply le_antisymm
            · have hp1 : Function.IsPeriodicPt (σ₁ : ι → ι) (Function.minimalPeriod σ y) y := by
                change (σ₁^[Function.minimalPeriod σ y]) y = y
                rw [(hiter_eq _).1]
                exact (Function.isPeriodicPt_minimalPeriod σ y).eq
              exact hp1.minimalPeriod_le
                (Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts y))
            · have hp2 : Function.IsPeriodicPt (σ : ι → ι) (Function.minimalPeriod σ₁ y) y := by
                change (σ^[Function.minimalPeriod σ₁ y]) y = y
                rw [← (hiter_eq _).1]
                exact (Function.isPeriodicPt_minimalPeriod σ₁ y).eq
              exact hp2.minimalPeriod_le
                (Function.minimalPeriod_pos_of_mem_periodicPts (σ₁.injective.mem_periodicPts y))
          simp only [bad, mem_filter, mem_univ, true_and, ← hper_eq]
          exact hy
        · have hx₀_mem : x₀ ∈ univ.filter (fun i ↦
              Even (Function.minimalPeriod σ₁ i) ∧ 4 ≤ Function.minimalPeriod σ₁ i) :=
            heq.symm ▸ hx₀
          have hge4 := (mem_filter.mp hx₀_mem).2.2
          have horb0 : x₀ ∈ orb := by simpa using hσ_orb 0
          have hsq : σ₁ (σ₁ x₀) = x₀ := by
            have h1 : σ₁ x₀ = (σ^[stepPair parity (idxOf x₀ horb0)]) x₀ := by
              change (if hy' : x₀ ∈ orb then _ else _) = _
              simp only [horb0, ↓reduceDIte]
            change (if hy' : σ₁ x₀ ∈ orb then _ else _) = x₀
            rw [h1]
            simp only [hσ_orb _, ↓reduceDIte, hidx_eq _ (hstep_lt parity _),
              hstep_invol parity hp _ (hidx_spec x₀ horb0).1, (hidx_spec x₀ horb0).2]
          have hper2 : Function.IsPeriodicPt (σ₁ : ι → ι) 2 x₀ := by
            change σ₁ (σ₁ x₀) = x₀; exact hsq
          have hle2 : Function.minimalPeriod σ₁ x₀ ≤ 2 := hper2.minimalPeriod_le (by omega)
          omega
      have hcard_le : (univ.filter fun i ↦
          Even (Function.minimalPeriod σ₁ i) ∧ 4 ≤ Function.minimalPeriod σ₁ i).card ≤ k :=
        Nat.lt_succ_iff.mp ((Finset.card_lt_card hbad_sub).trans_le hk)
      obtain ⟨σ', hσ'_adj, hσ'_no, hσ'_cost⟩ := ih σ₁ (hbuild_adj parity hp) hcard_le
      exact ⟨σ', hσ'_adj, hσ'_no, hσ'_cost.trans hcost_le⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hbad
      refine ⟨σ, hadj, ?_, le_rfl⟩
      rw [permHasNoLongEvenCycles_iff]
      intro i
      by_cases hodd : Odd (Function.minimalPeriod σ i)
      · exact Or.inr hodd
      · left
        have heven : Even (Function.minimalPeriod σ i) := Nat.not_odd_iff_even.mp hodd
        have hlt4 : Function.minimalPeriod σ i < 4 := by
          by_contra hge; push Not at hge
          have : i ∈ bad := by simp [bad, heven, hge]
          simp [hbad] at this
        have hpos : 0 < Function.minimalPeriod σ i :=
          Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)
        have hne1 : Function.minimalPeriod σ i ≠ 1 := by
          intro h1
          have hfix : σ i = i := by
            have := Function.iterate_minimalPeriod (f := (σ : ι → ι)) (x := i)
            simpa [h1] using this
          exact (hadj i).ne hfix.symm
        obtain ⟨m, hm⟩ := heven
        have hp2 : Function.minimalPeriod σ i = 2 := by omega
        have hiter := Function.iterate_minimalPeriod (f := (σ : ι → ι)) (x := i)
        rw [hp2] at hiter
        exact ⟨by simpa using hiter, (hadj i).ne'⟩

/-- **Eliminating long even cycles (`main.tex:200`)**: for `n ≥ 2` points in any pseudometric
space, there exists a minimum cycle cover of `K_n` induced by a permutation having only `2`-cycles
and odd cycles. -/
theorem exists_minCycleCover_no_long_even_cycles [DecidableEq ι] [PseudoMetricSpace X] (p : ι → X)
    (hcard : 2 ≤ Fintype.card ι) :
    ∃ (σ : Equiv.Perm ι) (hadj : ∀ i, (⊤ : SimpleGraph ι).Adj i (σ i)),
      PermHasNoLongEvenCycles σ ∧
      IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) (permToCycleCover σ hadj) := by
  obtain ⟨r, C₀, hr₀, hC₀, hEq⟩ := exists_maxRadiusSum_and_minCycleCover p hcard
  rw [isMinCycleCover_iff] at hC₀
  let M : Matrix ι ι ℝ := fun i j ↦ (C₀.mult s(i, j) : ℝ) / 2
  have hM_ds : M ∈ doublyStochastic ℝ ι := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by positivity, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have h0 : C₀.mult s(i, i) = 0 := C₀.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl)
      have hsum :
          ∑ j ∈ univ.erase i, M i j =
            ((∑ j ∈ univ.erase i, C₀.mult s(i, j) : ℕ) : ℝ) / 2 := by
        simp only [M, ← Finset.sum_div, Nat.cast_sum]
      rw [hsum, C₀.degree_two i]
      simp only [M, h0, Nat.cast_zero, zero_div, zero_add]
      norm_num
    · rw [← Finset.add_sum_erase _ _ (mem_univ j)]
      have h0 : C₀.mult s(j, j) = 0 := C₀.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl)
      have hsum :
          ∑ i ∈ univ.erase j, M i j =
            ((∑ i ∈ univ.erase j, C₀.mult s(j, i) : ℕ) : ℝ) / 2 := by
        have hcomm : ∑ i ∈ univ.erase j, M i j = ∑ i ∈ univ.erase j, (C₀.mult s(j, i) : ℝ) / 2 :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp only [M]; rw [Sym2.eq_swap]
        rw [hcomm, ← Finset.sum_div, Nat.cast_sum]
      rw [hsum, C₀.degree_two j]
      simp only [M, h0, Nat.cast_zero, zero_div, zero_add]
      norm_num
  obtain ⟨σ₀, hσ₀_pos, hσ₀_cost⟩ :=
    exists_perm_le_doublyStochastic_cost M hM_ds (fun i j ↦ dist (p i) (p j))
  have hσ₀_adj : ∀ i, (⊤ : SimpleGraph ι).Adj i (σ₀ i) := by
    intro i hi
    have h0 : M i (σ₀ i) = 0 := by
      dsimp only [M]
      rw [← hi, C₀.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl), Nat.cast_zero, zero_div]
    linarith [hσ₀_pos i]
  have hM_cost : ∑ i, ∑ j, M i j * dist (p i) (p j) = C₀.weight (edgeDist p) := by
    rw [CycleCover.weight_eq_sum]
    simp only [M]
    rw [← Fintype.sum_prod_type']
    have hpart :
        ∑ x : ι × ι, ((C₀.mult s(x.1, x.2) : ℝ) / 2) * dist (p x.1) (p x.2) =
          ∑ e : Sym2 ι, ∑ x ∈ univ.filter (fun q : ι × ι ↦ s(q.1, q.2) = e),
            ((C₀.mult s(x.1, x.2) : ℝ) / 2) * dist (p x.1) (p x.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ι × ι ↦ s(q.1, q.2))
        (fun _ _ ↦ mem_univ _)]
    rw [hpart]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst hab
        have h0 : C₀.mult s(a, a) = 0 := C₀.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl)
        have hfib : (univ.filter fun q : ι × ι ↦ s(q.1, q.2) = s(a, a)) = {(a, a)} := by
          ext ⟨u, v⟩; simp
        rw [hfib, Finset.sum_singleton]
        simp [h0]
      · have hfib : (univ.filter fun q : ι × ι ↦ s(q.1, q.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩; simp
        have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
        rw [hfib, Finset.sum_pair hne, edgeDist_mk, dist_comm (p b) (p a),
          Sym2.eq_swap (a := b) (b := a)]
        ring
  obtain ⟨σ, hadj, hno, hcost⟩ := exists_perm_no_long_even_cycles (edgeDist p) σ₀ hσ₀_adj
  refine ⟨σ, hadj, hno, ?_⟩
  rw [isMinCycleCover_iff]
  intro C'
  rw [permToCycleCover_weight]
  have hle0 : ∑ i : ι, edgeDist p s(i, σ₀ i) ≤ C₀.weight (edgeDist p) := by
    have hsum_eq : ∑ i : ι, edgeDist p s(i, σ₀ i) = ∑ i : ι, dist (p i) (p (σ₀ i)) :=
      Finset.sum_congr rfl fun i _ ↦ edgeDist_mk p i (σ₀ i)
    rw [hsum_eq, ← hM_cost]
    exact hσ₀_cost
  exact (hcost.trans hle0).trans (hC₀ C')

/-- A connected component `C` of `G` is an isolated edge if its induced subgraph is isomorphic to
`K_2` (`main.tex:209-210`). -/
def IsIsolatedEdgeComponent {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  Nonempty ((G.induce C.supp) ≃g (⊤ : SimpleGraph (Fin 2)))

/-- A connected component `C` of `G` is an odd cycle if its induced subgraph is isomorphic to
`cycleGraph k` for some odd `k ≥ 3` (`main.tex:209-210`). -/
def IsOddCycleComponent {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧ Nonempty ((G.induce C.supp) ≃g SimpleGraph.cycleGraph k)

/-- **Corollary 6 (`cor:opt`, `main.tex:208-215`)**: if no two balls overlap and every connected
component of the touching graph is an odd cycle or an isolated edge, then the family of balls
maximizes the sum of radii among all nonoverlapping families with the same centers. -/
theorem corollary_opt [PseudoMetricSpace X] {p : ι → X} {r : ι → ℝ}
    (hr : IsNonoverlappingRadii p r)
    (hcomp : ∀ C : (touchingGraph p r).ConnectedComponent,
      IsOddCycleComponent (touchingGraph p r) C ∨ IsIsolatedEdgeComponent (touchingGraph p r) C) :
    IsMaxRadiusSum p r := by
  classical
  let G := touchingGraph p r
  let m : Sym2 ι → ℕ :=
    Sym2.lift ⟨fun u v ↦
      if G.Adj u v then
        if IsIsolatedEdgeComponent G (G.connectedComponentMk u) then 2 else 1
      else 0,
      fun u v ↦ by
        by_cases huv : G.Adj u v
        · have hvu : G.Adj v u := huv.symm
          have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
          simp only [huv, hvu, ↓reduceIte, hcomp_eq]
        · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
          simp only [huv, hvu, ↓reduceIte]⟩
  have hdeg_comp : ∀ (C : G.ConnectedComponent) (v : ι), G.connectedComponentMk v = C →
      (IsIsolatedEdgeComponent G C →
        (univ.filter fun u ↦ G.Adj v u).card = 1) ∧
      (IsOddCycleComponent G C →
        (univ.filter fun u ↦ G.Adj v u).card = 2) := by
    intro C v hv
    have hv_supp : v ∈ C.supp := hv
    have hnb_bij : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (φ : (G.induce C.supp) ≃g H),
        (univ.filter fun u ↦ G.Adj v u).card =
          (univ.filter fun w : W ↦ H.Adj (φ ⟨v, hv_supp⟩) w).card := by
      intro W _ _ H _ φ
      refine Finset.card_bij (fun u hu ↦ φ ⟨u, ?_⟩) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
        (fun w hw ↦ ?_)
      · have hadj : G.Adj v u := (mem_filter.mp hu).2
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hv
      · simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact φ.map_rel_iff.mpr hu
      · have := φ.injective heq
        exact congrArg Subtype.val this
      · simp only [mem_filter, mem_univ, true_and] at hw
        refine ⟨(φ.symm w).1, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          have h1 : (G.induce C.supp).Adj ⟨v, hv_supp⟩ (φ.symm w) := by
            rw [← φ.map_rel_iff, φ.apply_symm_apply]
            exact hw
          exact h1
        · exact φ.apply_symm_apply w
    refine ⟨fun hiso ↦ ?_, fun hodd ↦ ?_⟩
    · obtain ⟨φ⟩ := hiso
      rw [hnb_bij (Fin 2) (⊤ : SimpleGraph (Fin 2)) φ]
      generalize φ ⟨v, hv_supp⟩ = x
      fin_cases x <;> decide
    · obtain ⟨k, hk3, _, ⟨φ⟩⟩ := hodd
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [hnb_bij (Fin (m + 3)) (SimpleGraph.cycleGraph (m + 3)) φ]
      have hcard := SimpleGraph.card_neighborFinset_eq_degree
        (G := SimpleGraph.cycleGraph (m + 3)) (v := φ ⟨v, hv_supp⟩)
      have hdeg2 := SimpleGraph.cycleGraph_degree_three_le (n := m) (v := φ ⟨v, hv_supp⟩)
      simpa [SimpleGraph.neighborFinset_def] using hcard.trans hdeg2
  have hm_edge : ∀ e, 0 < m e → e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      by_contra hnot
      simp [m, hnot] at he
  have hm_deg : ∀ v : ι, ∑ u ∈ univ.erase v, m s(v, u) = 2 := by
    intro v
    have hfilt : ∑ u ∈ univ.erase v, m s(v, u) =
        ∑ u ∈ univ.filter (fun u ↦ G.Adj v u),
          (if IsIsolatedEdgeComponent G (G.connectedComponentMk v) then 2 else 1) := by
      have hsub : univ.filter (fun u ↦ G.Adj v u) ⊆ univ.erase v := by
        intro u hu
        have hadj : G.Adj v u := (mem_filter.mp hu).2
        exact mem_erase.mpr ⟨hadj.ne', mem_univ u⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hadj : G.Adj v u := (mem_filter.mp hu).2
        simp [m, hadj]
      · intro u _ hnot
        have hnotadj : ¬ G.Adj v u := by simpa using hnot
        simp [m, hnotadj]
    rw [hfilt, Finset.sum_const, smul_eq_mul]
    rcases hcomp (G.connectedComponentMk v) with hodd | hiso
    · have hnotiso : ¬ IsIsolatedEdgeComponent G (G.connectedComponentMk v) := by
        intro hiso
        have h1 := (hdeg_comp _ v rfl).1 hiso
        have h2 := (hdeg_comp _ v rfl).2 hodd
        omega
      rw [(hdeg_comp _ v rfl).2 hodd]
      simp [hnotiso]
    · have hiso' : IsIsolatedEdgeComponent G (G.connectedComponentMk v) := hiso
      rw [(hdeg_comp _ v rfl).1 hiso']
      simp [hiso']
  let C : CycleCover (⊤ : SimpleGraph ι) :=
    ⟨m, fun e he ↦ SimpleGraph.edgeSet_mono le_top (hm_edge e he), hm_deg⟩
  have hwt : C.weight (edgeDist p) = 2 * radiusSum r := by
    have h1 := sum_sym2_mul_add (w := fun e ↦ (C.mult e : ℝ)) (fun e he ↦ by
      simp [C.mult_eq_zero_of_isDiag he]) r
    have hdegR : ∀ i : ι, vertexWeight (fun e ↦ (C.mult e : ℝ)) i = 2 := by
      intro i
      simp only [vertexWeight_eq, ← Nat.cast_sum, C.degree_two i, Nat.cast_ofNat]
    have hEq :
        ∑ e : Sym2 ι, (C.mult e : ℝ) * edgeDist p e =
          ∑ e : Sym2 ι,
            (C.mult e : ℝ) * Sym2.lift ⟨fun i j ↦ r i + r j, fun _ _ ↦ add_comm _ _⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h0 : C.mult e = 0
      · simp [h0]
      · have hmem : e ∈ G.edgeSet := hm_edge e (Nat.pos_of_ne_zero h0)
        induction e using Sym2.ind with
        | _ i j =>
          rw [SimpleGraph.mem_edgeSet] at hmem
          have htouch := (touchingGraph_adj.mp hmem).2
          simp only [edgeDist_mk, Sym2.lift_mk, htouch]
    rw [CycleCover.weight_eq_sum, hEq, h1]
    simp_rw [hdegR, radiusSum_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [isMaxRadiusSum_iff]
  refine ⟨hr, fun r' hr' ↦ ?_⟩
  have hle := C.radiusSum_le_half_weight hr'
  linarith

end EvenCyclesAndCorollary

end Papers.arxiv_1607_02184
