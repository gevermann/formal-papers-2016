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

public import Papers.arxiv_1607_02184.BipartiteDoubleCover
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal Radii Recovery and the Nearest-Neighbor Overlap Graph

Formalizes Sections 5 (combinatorial results) and 6.1 of David Eppstein, *"Maximizing the Sum of
Radii of Disjoint Balls or Disks"* (`arXiv:1607.02184`,
`main.tex:263-383`).

## Main definitions

* `oddCycleRadius`: closed-form alternating-sign radius formula for odd cycles
  (`main.tex:265-268`).
* `avgRadius`: dual-variable average `(a_i + b_i) / 2` (`main.tex:321`).
* `clampedAvgRadius`: nonnegative `O(n)`-computable clamped radius recovery on `2`-cycles
  (`main.tex:315-326`, `main.tex:382`).

## Main results

* `oddCycleRadius_unique`, `lemma_odd_rad`, `lemma_odd_rad_of_component`:
  Lemma 9 (`lem:odd-rad`, `main.tex:275-288`).
* `lemma_cover_subgraph`, `exists_minCycleCover_in_NNG`:
  Lemma 14 (`lem:cover-subgraph`, `main.tex:363-371`).
* `lemma_NNG_conflicts`: Lemma 15 (`lem:NNG-conflicts`, `main.tex:373-380`).
* `counterexample_avgRadius_negative_complete`, `counterexample_avgRadius_negative_hungarian`,
  `counterexample_avgRadius_negative_NNG`: compiled counterexamples showing raw dual averaging
  can produce negative radii (and non-edge overlaps on `2𝒩`) without `2`-cycle clamping.
* `avgRadius_isMaxRadiusSum_of_nonneg`, `clampedAvgRadius_isMaxRadiusSum`,
  `exists_clampedAvgRadius_from_duals`: Lemma 10 (`lem:avg-radius`, `main.tex:315-326`) and
  its sharp repair working on both `2K_n` and `2𝒩` (`main.tex:382`).
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib.Algorithms.Lean.MaxFlow

/-! ### Section 5: Odd-Cycle Radii (Lemma 9, `lem:odd-rad`, `main.tex:265-288`) -/

section OddCycleRadii

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-form alternating-sign radius assignment for a `k`-cycle `q : Fin k → X`
(`main.tex:265-268`). -/
noncomputable def oddCycleRadius {k : ℕ} [NeZero k] (q : Fin k → X) (j : Fin k) : ℝ :=
  ∑ t : Fin k,
    ((-1 : ℝ) ^ t.val *
      dist (q ⟨(j.val + t.val) % k, Nat.mod_lt _ (NeZero.pos k)⟩)
           (q ⟨(j.val + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) / 2

/-- Any assignment `r : Fin k → ℝ` (`k` odd) whose consecutive sums equal the cycle edge lengths
must coincide with `oddCycleRadius q` (`main.tex:281-287`). -/
theorem oddCycleRadius_unique {k : ℕ} [NeZero k] (hodd : Odd k) (q : Fin k → X)
    {r : Fin k → ℝ}
    (htouch : ∀ j : Fin k,
      r j + r ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ =
        dist (q j) (q ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) :
    r = oddCycleRadius q := by
  ext j
  have hk_pos : 0 < k := NeZero.pos k
  let f (t : ℕ) : ℝ := r ⟨(j.val + t) % k, Nat.mod_lt _ hk_pos⟩
  have hstep : ∀ t : Fin k,
      (-1 : ℝ) ^ t.val * (f t.val + f (t.val + 1)) =
        (-1 : ℝ) ^ t.val *
          dist (q ⟨(j.val + t.val) % k, Nat.mod_lt _ hk_pos⟩)
               (q ⟨(j.val + t.val + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
    intro t
    congr 1
    have h1 := htouch ⟨(j.val + t.val) % k, Nat.mod_lt _ hk_pos⟩
    have hmod : ((j.val + t.val) % k + 1) % k = (j.val + t.val + 1) % k := by
      rw [Nat.mod_add_mod]
    have hmod' : (j.val + (t.val + 1)) % k = (j.val + t.val + 1) % k := by
      rw [← Nat.add_assoc]
    dsimp only [f]
    simpa only [hmod, hmod'] using h1
  have hsum_eq : ∑ t : Fin k, (-1 : ℝ) ^ t.val * (f t.val + f (t.val + 1)) = 2 * r j := by
    have hterm : ∀ t : ℕ, (-1 : ℝ) ^ t * (f t + f (t + 1)) =
        (-1 : ℝ) ^ t * f t - (-1 : ℝ) ^ (t + 1) * f (t + 1) := fun t ↦ by
      rw [pow_succ]; ring
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ (-1 : ℝ) ^ t * (f t + f (t + 1)))]
    simp_rw [hterm]
    rw [Finset.sum_range_sub']
    have hfk : f k = f 0 := by
      dsimp only [f]
      congr 1
      apply Fin.ext
      simp [Nat.add_mod_right]
    have hf0 : f 0 = r j := by
      dsimp only [f]
      congr 1
      apply Fin.ext
      simpa using Nat.mod_eq_of_lt j.isLt
    have hneg1 : (-1 : ℝ) ^ k = -1 := hodd.neg_one_pow
    rw [hfk, hf0, pow_zero, one_mul, hneg1]
    ring
  rw [oddCycleRadius, ← Finset.sum_div]
  have hsum2 : ∑ t : Fin k, (-1 : ℝ) ^ t.val *
      dist (q ⟨(j.val + t.val) % k, Nat.mod_lt _ hk_pos⟩)
           (q ⟨(j.val + t.val + 1) % k, Nat.mod_lt _ hk_pos⟩) = 2 * r j := by
    rw [← hsum_eq]
    exact Finset.sum_congr rfl fun t _ ↦ (hstep t).symm
  linarith

/-- Consecutive vertices of `oddCycleRadius q` touch (`main.tex:281-282`). -/
theorem oddCycleRadius_add_next {k : ℕ} [NeZero k] (hodd : Odd k) (q : Fin k → X) (j : Fin k) :
    oddCycleRadius q j + oddCycleRadius q ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ =
      dist (q j) (q ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) := by
  have hk_pos : 0 < k := NeZero.pos k
  let ℓ (t : ℕ) : ℝ :=
    dist (q ⟨(j.val + t) % k, Nat.mod_lt _ hk_pos⟩)
         (q ⟨(j.val + t + 1) % k, Nat.mod_lt _ hk_pos⟩)
  have h1 : oddCycleRadius q j = (∑ t ∈ Finset.range k, (-1 : ℝ) ^ t * ℓ t) / 2 := by
    rw [oddCycleRadius, ← Finset.sum_div]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun t ↦ (-1 : ℝ) ^ t * ℓ t) k
  have h2 : oddCycleRadius q ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ =
      (∑ t ∈ Finset.range k, (-1 : ℝ) ^ t * ℓ (t + 1)) / 2 := by
    rw [oddCycleRadius, ← Finset.sum_div]
    congr 1
    have hcongr :
        ∑ t : Fin k, (-1 : ℝ) ^ t.val *
          dist (q ⟨((j.val + 1) % k + t.val) % k, Nat.mod_lt _ hk_pos⟩)
               (q ⟨((j.val + 1) % k + t.val + 1) % k, Nat.mod_lt _ hk_pos⟩) =
        ∑ t : Fin k, (-1 : ℝ) ^ t.val * ℓ (t.val + 1) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [ℓ]
      have hm1 : ((j.val + 1) % k + t.val) % k = (j.val + (t.val + 1)) % k := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hm2 : ((j.val + 1) % k + t.val + 1) % k = (j.val + (t.val + 1) + 1) % k := by
        rw [Nat.add_assoc, Nat.mod_add_mod]; congr 1; omega
      simp only [hm1, hm2]
    rw [hcongr]
    exact Fin.sum_univ_eq_sum_range (fun t ↦ (-1 : ℝ) ^ t * ℓ (t + 1)) k
  rw [h1, h2, ← add_div, ← Finset.sum_add_distrib]
  have hterm : ∀ t : ℕ, (-1 : ℝ) ^ t * ℓ t + (-1 : ℝ) ^ t * ℓ (t + 1) =
      (-1 : ℝ) ^ t * ℓ t - (-1 : ℝ) ^ (t + 1) * ℓ (t + 1) := fun t ↦ by
    rw [pow_succ]; ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub']
  have hℓk : ℓ k = ℓ 0 := by
    dsimp only [ℓ]
    have ha : (j.val + k) % k = (j.val + 0) % k := by rw [Nat.add_mod_right, Nat.add_zero]
    have hb : (j.val + k + 1) % k = (j.val + 0 + 1) % k := by
      rw [show j.val + k + 1 = (j.val + 1) + k by omega, Nat.add_mod_right, Nat.add_zero]
    simp only [ha, hb]
  have hℓ0 : ℓ 0 = dist (q j) (q ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
    dsimp only [ℓ]
    have ha : (⟨(j.val + 0) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = j := by
      apply Fin.ext; simpa using Nat.mod_eq_of_lt j.isLt
    have hb : (⟨(j.val + 0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
        ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
      apply Fin.ext; simp
    rw [ha, hb]
  rw [hℓk, hℓ0, pow_zero, one_mul, hodd.neg_one_pow]
  ring

/-- The cyclic permutation `j ↦ (j + 1) mod k` on `Fin k`. -/
def cyclePerm (k : ℕ) [NeZero k] : Equiv.Perm (Fin k) where
  toFun j := ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩
  invFun j := ⟨(j.val + k - 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    have hk := NeZero.pos k
    have hj := j.isLt
    by_cases h1 : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1]
      have : j.val + 1 + k - 1 = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self]
      have : 0 + k - 1 = j.val := by omega
      rw [this, Nat.mod_eq_of_lt hj]
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hk := NeZero.pos k
    have hj := j.isLt
    rw [Nat.mod_add_mod]
    have : j.val + k - 1 + 1 = j.val + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem cyclePerm_adj {k : ℕ} [NeZero k] (hk : 2 ≤ k) (j : Fin k) :
    (⊤ : SimpleGraph (Fin k)).Adj j (cyclePerm k j) := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [cyclePerm, Equiv.coe_fn_mk] at hval
  have hj := j.isLt
  by_cases h1 : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · have : j.val + 1 = k := by omega
    rw [this, Nat.mod_self] at hval; omega

/-- **Lemma 9 (`lem:odd-rad`, `main.tex:275-288`)**: if the `k`-cycle (`k ≥ 3` odd) is a minimum
cycle cover of `q : Fin k → X`, then `oddCycleRadius q` is the unique system of nonoverlapping
balls maximizing the sum of radii. -/
theorem lemma_odd_rad {k : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k) (q : Fin k → X)
    (hmin : IsMinCycleCover (⊤ : SimpleGraph (Fin k)) (edgeDist q)
      (permToCycleCover (cyclePerm k) (cyclePerm_adj (by omega)))) :
    IsMaxRadiusSum q (oddCycleRadius q) ∧
      ∀ r : Fin k → ℝ, IsMaxRadiusSum q r → r = oddCycleRadius q := by
  have hcard : 2 ≤ Fintype.card (Fin k) := by simp; omega
  obtain ⟨r₀, C₀, hr₀, hC₀, _⟩ := exists_maxRadiusSum_and_minCycleCover q hcard
  have huniq : ∀ r : Fin k → ℝ, IsMaxRadiusSum q r → r = oddCycleRadius q := by
    intro r hr
    have heq := theorem_dual hcard hr hmin
    rw [permToCycleCover_weight] at heq
    have hr' := isMaxRadiusSum_iff.mp hr
    have hfeas := isNonoverlappingRadii_iff.mp hr'.1
    have hsum_gap : ∑ j : Fin k,
        (dist (q j) (q (cyclePerm k j)) - (r j + r (cyclePerm k j))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hperm_sum : ∑ j : Fin k, r (cyclePerm k j) = ∑ j : Fin k, r j :=
        Equiv.sum_comp (cyclePerm k) r
      have hdist_sum : ∑ j : Fin k, dist (q j) (q (cyclePerm k j)) =
          ∑ j : Fin k, edgeDist q s(j, cyclePerm k j) :=
        Finset.sum_congr rfl fun j _ ↦ (edgeDist_mk q j (cyclePerm k j)).symm
      rw [radiusSum_eq_sum] at heq
      rw [hperm_sum, hdist_sum]
      linarith
    have hgap_nonneg : ∀ j ∈ (univ : Finset (Fin k)),
        0 ≤ dist (q j) (q (cyclePerm k j)) - (r j + r (cyclePerm k j)) := fun j _ ↦
      sub_nonneg.mpr (hfeas.2 j (cyclePerm k j) (cyclePerm_adj (by omega) j))
    have htouch : ∀ j : Fin k,
        r j + r ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ =
          dist (q j) (q ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) := fun j ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hsum_gap j (mem_univ j)
      change dist (q j) (q ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) -
        (r j + r ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) = 0 at h0
      linarith
    exact oddCycleRadius_unique hodd q htouch
  have hr₀_eq : r₀ = oddCycleRadius q := huniq r₀ hr₀
  exact ⟨hr₀_eq ▸ hr₀, huniq⟩

/-- Complementary slackness on any minimum cycle cover: every edge of positive multiplicity is
tight for every optimal radius assignment (`main.tex:195-198`, `main.tex:369`). -/
theorem tight_of_mem_minCycleCover {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → X} (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ}
    {C : CycleCover (⊤ : SimpleGraph ι)}
    (hr : IsMaxRadiusSum p r) (hC : IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) C)
    {i j : ι} (hpos : 0 < C.mult s(i, j)) :
    i ≠ j ∧ r i + r j = dist (p i) (p j) := by
  have hij : i ≠ j := by
    intro h; subst h
    rw [C.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl)] at hpos
    omega
  refine ⟨hij, ?_⟩
  have heq := theorem_dual hcard hr hC
  have hfeas := isNonoverlappingRadii_iff.mp (isMaxRadiusSum_iff.mp hr).1
  have hsum_id := sum_sym2_mul_add (w := fun e ↦ (C.mult e : ℝ))
    (fun e he ↦ by simp [C.mult_eq_zero_of_isDiag he]) r
  have hdegR : ∀ v : ι, vertexWeight (fun e ↦ (C.mult e : ℝ)) v = 2 := fun v ↦ by
    simp only [vertexWeight_eq, ← Nat.cast_sum, C.degree_two v, Nat.cast_ofNat]
  have hsum_lhs :
      ∑ e : Sym2 ι, (C.mult e : ℝ) *
        (edgeDist p e - Sym2.lift ⟨fun a b ↦ r a + r b, fun _ _ ↦ add_comm _ _⟩ e) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← CycleCover.weight_eq_sum, hsum_id]
    simp_rw [hdegR, ← Finset.sum_mul, ← radiusSum_eq_sum]
    linarith
  have hnonneg : ∀ e ∈ (univ : Finset (Sym2 ι)),
      0 ≤ (C.mult e : ℝ) *
        (edgeDist p e - Sym2.lift ⟨fun a b ↦ r a + r b, fun _ _ ↦ add_comm _ _⟩ e) := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst hab; simp [C.mult_eq_zero_of_isDiag (Sym2.mk_isDiag_iff.mpr rfl)]
      · refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
        simpa [edgeDist_mk] using hfeas.2 a b hab
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_lhs s(i, j) (mem_univ _)
  have hmpos : (0 : ℝ) < (C.mult s(i, j) : ℝ) := by exact_mod_cast hpos
  simp only [edgeDist_mk, Sym2.lift_mk] at h0
  rcases mul_eq_zero.mp h0 with hm0 | hdiff0
  · linarith
  · linarith

/-- **Lemma 9 (global odd-cycle component, `lem:odd-rad`, `main.tex:275-288`)**: on any odd cycle
appearing inside a minimum cycle cover `C` of `K_n`, every globally optimal radius assignment
agrees with `oddCycleRadius` on the cycle vertices. -/
theorem lemma_odd_rad_of_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → X} (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ}
    {C : CycleCover (⊤ : SimpleGraph ι)}
    (hr : IsMaxRadiusSum p r) (hC : IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) C)
    {k : ℕ} [NeZero k] (hodd : Odd k) (q : Fin k → ι)
    (hcycle : ∀ j : Fin k,
      0 < C.mult s(q j, q ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) :
    ∀ j : Fin k, r (q j) = oddCycleRadius (p ∘ q) j := by
  have htouch : ∀ j : Fin k,
      (r ∘ q) j + (r ∘ q) ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ =
        dist ((p ∘ q) j) ((p ∘ q) ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) := fun j ↦
    (tight_of_mem_minCycleCover hcard hr hC (hcycle j)).2
  exact congrFun (oddCycleRadius_unique hodd (p ∘ q) htouch)

end OddCycleRadii

/-! ### Section 6.1: Lemmas 14 and 15 (`lem:cover-subgraph`, `lem:NNG-conflicts`) -/

section NearestNeighborLemmas

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- In any nonoverlapping system of balls (`n ≥ 2`), every radius is bounded by the nearest-neighbor
distance `r_i ≤ δ_i` (`main.tex:370`). -/
theorem radius_le_nearestNeighborDist {p : ι → X} (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr : IsNonoverlappingRadii p r) (i : ι) :
    r i ≤ nearestNeighborDist p i := by
  have hfeas := isNonoverlappingRadii_iff.mp hr
  obtain ⟨j, hji, hdist⟩ := exists_nearestNeighbor p hcard i
  rw [← hdist]
  linarith [hfeas.1 j, hfeas.2 i j hji.symm]

/-- **Lemma 14 (`lem:cover-subgraph`, `main.tex:363-371`)**: every edge of positive multiplicity in
any minimum cycle cover of the complete geometric graph `K_n` (`n ≥ 2`) belongs to the
nearest-neighbor overlap graph `𝒩`. -/
theorem lemma_cover_subgraph [DecidableEq ι] {p : ι → X} (hcard : 2 ≤ Fintype.card ι)
    {C : CycleCover (⊤ : SimpleGraph ι)}
    (hC : IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) C)
    {e : Sym2 ι} (he : 0 < C.mult e) :
    e ∈ (nearestNeighborOverlapGraph p).edgeSet := by
  obtain ⟨r, _, hr, _, _⟩ := exists_maxRadiusSum_and_minCycleCover p hcard
  have hr_feas := (isMaxRadiusSum_iff.mp hr).1
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hij, htouch⟩ := tight_of_mem_minCycleCover hcard hr hC he
    rw [SimpleGraph.mem_edgeSet, nearestNeighborOverlapGraph_adj]
    refine ⟨hij, ?_⟩
    have hi := radius_le_nearestNeighborDist hcard hr_feas i
    have hj := radius_le_nearestNeighborDist hcard hr_feas j
    linarith

/-- Corollary of Lemma 14: restricting a minimum cycle cover of `K_n` yields a minimum cycle cover
of `𝒩` with the same weight (`main.tex:382`). -/
theorem exists_minCycleCover_in_NNG [DecidableEq ι] (p : ι → X) (hcard : 2 ≤ Fintype.card ι) :
    ∃ C : CycleCover (nearestNeighborOverlapGraph p),
      IsMinCycleCover (nearestNeighborOverlapGraph p) (edgeDist p) C ∧
      IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) (C.mapMono le_top) := by
  obtain ⟨_, C₀, _, hC₀, _⟩ := exists_maxRadiusSum_and_minCycleCover p hcard
  let C : CycleCover (nearestNeighborOverlapGraph p) :=
    ⟨C₀.mult, fun e he ↦ lemma_cover_subgraph hcard hC₀ he, C₀.degree_two⟩
  have hmap : C.mapMono le_top = C₀ := by
    ext e; rw [CycleCover.mapMono_mult]
  have hwt_eq : C.weight (edgeDist p) = C₀.weight (edgeDist p) := by
    rw [← CycleCover.weight_mapMono le_top C, hmap]
  refine ⟨C, ?_, hmap ▸ hC₀⟩
  rw [isMinCycleCover_iff] at hC₀ ⊢
  intro C'
  rw [hwt_eq, ← CycleCover.weight_mapMono le_top C']
  exact hC₀ (C'.mapMono le_top)

/-- **Lemma 15 (`lem:NNG-conflicts`, `main.tex:373-380`)**: a system of nonnegative-radius balls
centered at `p_i` (`n ≥ 2`) is nonoverlapping iff for every edge `{i, j}` of the nearest-neighbor
overlap graph `𝒩`, the balls at `i` and `j` are nonoverlapping. -/
theorem lemma_NNG_conflicts {p : ι → X} (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ r i) :
    IsNonoverlappingRadii p r ↔
      ∀ i j : ι, (nearestNeighborOverlapGraph p).Adj i j → r i + r j ≤ dist (p i) (p j) := by
  rw [isNonoverlappingRadii_iff]
  constructor
  · intro hr i j hadj
    exact hr.2 i j hadj.ne
  · intro hNNG
    refine ⟨hnonneg, fun i j hij ↦ ?_⟩
    have hle_nn : ∀ v : ι, r v ≤ nearestNeighborDist p v := fun v ↦ by
      obtain ⟨w, hwv, hdist⟩ := exists_nearestNeighbor p hcard v
      have hadj : (nearestNeighborOverlapGraph p).Adj v w := by
        rw [nearestNeighborOverlapGraph_adj]
        refine ⟨hwv.symm, ?_⟩
        have hdw := nearestNeighborDist_nonneg p hcard w
        linarith
      have hvw := hNNG v w hadj
      linarith [hnonneg w]
    by_cases hadj : (nearestNeighborOverlapGraph p).Adj i j
    · exact hNNG i j hadj
    · rw [nearestNeighborOverlapGraph_adj] at hadj
      push Not at hadj
      have hgt := hadj hij
      linarith [hle_nn i, hle_nn j]

end NearestNeighborLemmas

/-! ### Section 5: Lemma 10 (`lem:avg-radius`), Counterexamples & Sharp Repair -/

section AvgRadiusAndRepair

/-- Raw dual-variable average `r_i = (a_i + b_i) / 2` (`main.tex:321`). -/
noncomputable def avgRadius {ι : Type*} (a b : ι → ℝ) (i : ι) : ℝ :=
  (a i + b i) / 2

theorem avgRadius_eq {ι : Type*} (a b : ι → ℝ) (i : ι) : avgRadius a b i = (a i + b i) / 2 := by
  rfl

private def swapPairs4 : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **Counterexample 1 (`main.tex:315-326`)**: on `2` points `p = (0, 1) ∈ ℝ`, the dual variables
`a = b = (-1, 2)` are feasible and tight for the unique perfect matching of `2K_2`, yet raw
averaging yields `r_0 = -1 < 0`, violating `IsNonoverlappingRadii` (Definition 1). -/
theorem counterexample_avgRadius_negative_complete :
    ∃ (p : Fin 2 → ℝ) (M : Finset (Fin 2 × Fin 2)) (a b : Fin 2 → ℝ),
      IsPerfectMatching (bipartiteDoubleCoverAdj (⊤ : SimpleGraph (Fin 2))) M ∧
      IsFeasiblePotential (bipartiteDoubleCoverAdj (⊤ : SimpleGraph (Fin 2)))
        (fun q ↦ dist (p q.1) (p q.2)) a b ∧
      (∀ e ∈ M, a e.1 + b e.2 = dist (p e.1) (p e.2)) ∧
      avgRadius a b 0 < 0 ∧ ¬ IsNonoverlappingRadii p (avgRadius a b) := by
  let p : Fin 2 → ℝ := ![0, 1]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let M : Finset (Fin 2 × Fin 2) := permMatching σ
  let a : Fin 2 → ℝ := ![-1, 2]
  have hadj : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj i (σ i) := by
    intro i; fin_cases i <;> decide
  have hM := isPerfectMatching_permMatching_of_adj σ hadj
  refine ⟨p, M, a, a, hM, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [bipartiteDoubleCoverAdj_eq_true_iff_adj] at huv
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · simp [p, a, Real.dist_eq]; norm_num
    · simp [p, a]; norm_num
    · exact (huv rfl).elim
  · intro e he
    have hEq : σ e.1 = e.2 := (mem_permMatching (σ := σ)).mp he
    rcases e with ⟨u, v⟩
    dsimp only at hEq
    subst hEq
    fin_cases u <;> (simp [p, a, σ, Real.dist_eq]; norm_num)
  · dsimp only [avgRadius, a]; norm_num
  · intro hfeas
    have h0 := (isNonoverlappingRadii_iff.mp hfeas).1 0
    simp [avgRadius, a] at h0
    linarith

/-- **Counterexample 2 (`main.tex:300-326`)**: on `4` points `p = (0, 1, 10, 20) ∈ ℝ`, the dual
variables `a = (-18, -19, -28, 0)`, `b = (20, 19, 10, 38)` (matching the Hungarian algorithm dual
updates from `a = b = 0`) are feasible and tight on `2K_4` for `M = {(0,1), (1,0), (2,3), (3,2)}`,
yet `avgRadius a b 2 = -9 < 0`. -/
theorem counterexample_avgRadius_negative_hungarian :
    ∃ (p : Fin 4 → ℝ) (M : Finset (Fin 4 × Fin 4)) (a b : Fin 4 → ℝ),
      IsPerfectMatching (bipartiteDoubleCoverAdj (⊤ : SimpleGraph (Fin 4))) M ∧
      IsFeasiblePotential (bipartiteDoubleCoverAdj (⊤ : SimpleGraph (Fin 4)))
        (fun q ↦ dist (p q.1) (p q.2)) a b ∧
      (∀ e ∈ M, a e.1 + b e.2 = dist (p e.1) (p e.2)) ∧
      avgRadius a b 2 < 0 ∧ ¬ IsNonoverlappingRadii p (avgRadius a b) := by
  let p : Fin 4 → ℝ := ![0, 1, 10, 20]
  let M : Finset (Fin 4 × Fin 4) := permMatching swapPairs4
  let a : Fin 4 → ℝ := ![-18, -19, -28, 0]
  let b : Fin 4 → ℝ := ![20, 19, 10, 38]
  have hadj : ∀ i : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj i (swapPairs4 i) := by
    intro i; fin_cases i <;> decide
  have hM := isPerfectMatching_permMatching_of_adj swapPairs4 hadj
  refine ⟨p, M, a, b, hM, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [bipartiteDoubleCoverAdj_eq_true_iff_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact (huv rfl).elim
      | (dsimp only [p, a, b]; rw [Real.dist_eq]; norm_num)
  · intro e he
    have hEq : swapPairs4 e.1 = e.2 := (mem_permMatching (σ := swapPairs4)).mp he
    rcases e with ⟨u, v⟩
    dsimp only at hEq
    subst hEq
    fin_cases u <;> (dsimp only [p, a, b, swapPairs4, Equiv.coe_fn_mk]; rw [Real.dist_eq]; norm_num)
  · dsimp only [avgRadius, a, b]; norm_num
  · intro hfeas
    have h2 := (isNonoverlappingRadii_iff.mp hfeas).1 2
    dsimp only [avgRadius, a, b] at h2
    norm_num at h2

/-- **Counterexample 3 (`main.tex:382`)**: on `4` points `p = (0, 2, 3, 5) ∈ ℝ`, the dual variables
`a = b = (4, -2, -1, 3)` are feasible and tight for a min-cost perfect matching of `2𝒩`, yet
`avgRadius a b 1 = -2 < 0` and the non-adjacent pair `(0, 3)` violates nonoverlap
(`r_0 + r_3 = 7 > 5 = d(p_0, p_3)`). -/
theorem counterexample_avgRadius_negative_NNG :
    ∃ (p : Fin 4 → ℝ) (M : Finset (Fin 4 × Fin 4)) (a b : Fin 4 → ℝ),
      ∀ [DecidableRel (nearestNeighborOverlapGraph p).Adj],
        IsPerfectMatching (bipartiteDoubleCoverAdj (nearestNeighborOverlapGraph p)) M ∧
        IsFeasiblePotential (bipartiteDoubleCoverAdj (nearestNeighborOverlapGraph p))
          (fun q ↦ dist (p q.1) (p q.2)) a b ∧
        (∀ e ∈ M, a e.1 + b e.2 = dist (p e.1) (p e.2)) ∧
        avgRadius a b 1 < 0 ∧
        dist (p 0) (p 3) < avgRadius a b 0 + avgRadius a b 3 ∧
        ¬ IsNonoverlappingRadii p (avgRadius a b) := by
  let p : Fin 4 → ℝ := ![0, 2, 3, 5]
  let M : Finset (Fin 4 × Fin 4) := permMatching swapPairs4
  let a : Fin 4 → ℝ := ![4, -2, -1, 3]
  have hδ0 : nearestNeighborDist p 0 = 2 := by
    apply le_antisymm
    · exact (nearestNeighborDist_le p (by decide : (0 : Fin 4) ≠ 1)).trans_eq
        (by dsimp only [p]; rw [Real.dist_eq]; norm_num)
    · obtain ⟨j, hj, hjeq⟩ := exists_nearestNeighbor p (by simp) 0
      rw [← hjeq]; fin_cases j
      · exact (hj rfl).elim
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
  have hδ1 : nearestNeighborDist p 1 = 1 := by
    apply le_antisymm
    · exact (nearestNeighborDist_le p (by decide : (1 : Fin 4) ≠ 2)).trans_eq
        (by dsimp only [p]; rw [Real.dist_eq]; norm_num)
    · obtain ⟨j, hj, hjeq⟩ := exists_nearestNeighbor p (by simp) 1
      rw [← hjeq]; fin_cases j
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · exact (hj rfl).elim
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
  have hδ2 : nearestNeighborDist p 2 = 1 := by
    apply le_antisymm
    · exact (nearestNeighborDist_le p (by decide : (2 : Fin 4) ≠ 1)).trans_eq
        (by dsimp only [p]; rw [Real.dist_eq]; norm_num)
    · obtain ⟨j, hj, hjeq⟩ := exists_nearestNeighbor p (by simp) 2
      rw [← hjeq]; fin_cases j
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · exact (hj rfl).elim
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
  have hδ3 : nearestNeighborDist p 3 = 2 := by
    apply le_antisymm
    · exact (nearestNeighborDist_le p (by decide : (3 : Fin 4) ≠ 2)).trans_eq
        (by dsimp only [p]; rw [Real.dist_eq]; norm_num)
    · obtain ⟨j, hj, hjeq⟩ := exists_nearestNeighbor p (by simp) 3
      rw [← hjeq]; fin_cases j
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · dsimp only [p]; rw [Real.dist_eq]; norm_num
      · exact (hj rfl).elim
  have hadj : ∀ i : Fin 4, (nearestNeighborOverlapGraph p).Adj i (swapPairs4 i) := by
    intro i
    rw [nearestNeighborOverlapGraph_adj]
    fin_cases i
    · refine ⟨by decide, ?_⟩
      change dist (p 0) (p 1) ≤ nearestNeighborDist p 0 + nearestNeighborDist p 1
      rw [hδ0, hδ1]; dsimp only [p]; rw [Real.dist_eq]; norm_num
    · refine ⟨by decide, ?_⟩
      change dist (p 1) (p 0) ≤ nearestNeighborDist p 1 + nearestNeighborDist p 0
      rw [hδ1, hδ0]; dsimp only [p]; rw [Real.dist_eq]; norm_num
    · refine ⟨by decide, ?_⟩
      change dist (p 2) (p 3) ≤ nearestNeighborDist p 2 + nearestNeighborDist p 3
      rw [hδ2, hδ3]; dsimp only [p]; rw [Real.dist_eq]; norm_num
    · refine ⟨by decide, ?_⟩
      change dist (p 3) (p 2) ≤ nearestNeighborDist p 3 + nearestNeighborDist p 2
      rw [hδ3, hδ2]; dsimp only [p]; rw [Real.dist_eq]; norm_num
  have hδ : ∀ i : Fin 4, nearestNeighborDist p i = (![2, 1, 1, 2] : Fin 4 → ℝ) i := by
    intro i; fin_cases i
    · exact hδ0
    · exact hδ1
    · exact hδ2
    · exact hδ3
  refine ⟨p, M, a, a, ?_⟩
  intro _
  refine ⟨isPerfectMatching_permMatching_of_adj swapPairs4 hadj, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [bipartiteDoubleCoverAdj_eq_true_iff_adj, nearestNeighborOverlapGraph_adj] at huv
    have hle := huv.2
    rw [hδ u, hδ v] at hle
    fin_cases u <;> fin_cases v <;>
      first
      | exact (huv.1 rfl).elim
      | (dsimp only [p, a] at hle ⊢; rw [Real.dist_eq] at hle ⊢
         first | (norm_num at hle; done) | norm_num)
  · intro e he
    have hEq : swapPairs4 e.1 = e.2 := (mem_permMatching (σ := swapPairs4)).mp he
    rcases e with ⟨u, v⟩
    dsimp only at hEq
    subst hEq
    fin_cases u <;> (dsimp only [p, a, swapPairs4, Equiv.coe_fn_mk]; rw [Real.dist_eq]; norm_num)
  · dsimp only [avgRadius, a]; norm_num
  · dsimp only [avgRadius, p, a]; rw [Real.dist_eq]; norm_num
  · intro hfeas
    have h1 := (isNonoverlappingRadii_iff.mp hfeas).1 1
    dsimp only [avgRadius, a] at h1
    norm_num at h1

variable {ι X : Type*} [PseudoMetricSpace X]

/-- **Lemma 10 (under nonnegativity, `lem:avg-radius`, `main.tex:315-326`, `main.tex:382`)**:
for any subgraph `G` containing `𝒩` (`G = ⊤` or `G = 𝒩`), if `(a, b)` are feasible tight dual
variables for a perfect matching `M` of `2G` and every averaged radius `r_i = (a_i + b_i) / 2` is
nonnegative, then `r` is an optimal nonoverlapping radius assignment. -/
theorem avgRadius_isMaxRadiusSum_of_nonneg [Fintype ι] [DecidableEq ι] {p : ι → X}
    (hcard : 2 ≤ Fintype.card ι)
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hNG : nearestNeighborOverlapGraph p ≤ G)
    {M : Finset (ι × ι)} (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M)
    {a b : ι → ℝ}
    (hfeas : IsFeasiblePotential (bipartiteDoubleCoverAdj G) (fun q ↦ dist (p q.1) (p q.2)) a b)
    (htight : ∀ e ∈ M, a e.1 + b e.2 = dist (p e.1) (p e.2))
    (hnonneg : ∀ i, 0 ≤ avgRadius a b i) :
    IsMaxRadiusSum p (avgRadius a b) := by
  have hpairG : ∀ i j, G.Adj i j → avgRadius a b i + avgRadius a b j ≤ dist (p i) (p j) := by
    intro i j hadj
    have h1 := hfeas i j ((bipartiteDoubleCoverAdj_eq_true_iff_adj G i j).mpr hadj)
    have h2 := hfeas j i ((bipartiteDoubleCoverAdj_eq_true_iff_adj G j i).mpr hadj.symm)
    dsimp only at h1 h2
    rw [dist_comm (p j) (p i)] at h2
    simp only [avgRadius]
    linarith
  have hnonov : IsNonoverlappingRadii p (avgRadius a b) :=
    (lemma_NNG_conflicts hcard hnonneg).mpr fun i j hadj ↦ hpairG i j (hNG hadj)
  have hsum : radiusSum (avgRadius a b) = (matchingToCycleCover hM).weight (edgeDist p) / 2 := by
    rw [matchingToCycleCover_weight hM (edgeDist p), radiusSum_eq_sum]
    have hpot := (hM.potential_eq_cost_iff (c := fun q : ι × ι ↦ dist (p q.1) (p q.2)) hfeas).mpr
      htight
    have hcost_eq : matchingCost (fun q : ι × ι ↦ edgeDist p s(q.1, q.2)) M =
        matchingCost (fun q : ι × ι ↦ dist (p q.1) (p q.2)) M := by
      simp only [matchingCost]
      exact Finset.sum_congr rfl fun q _ ↦ edgeDist_mk p q.1 q.2
    rw [hcost_eq, ← hpot]
    simp only [avgRadius, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [isMaxRadiusSum_iff]
  refine ⟨hnonov, fun r' hr' ↦ ?_⟩
  have hle := (matchingToCycleCover hM).radiusSum_le_half_weight hr'
  linarith

/-- Clamped radius recovery on a permutation `σ` with no long even cycles (`2`-cycles with a
negative averaged radius are clamped to `(0, d(p_i, p_j))`; odd cycles are untouched). -/
@[expose] noncomputable def clampedAvgRadius [DecidableEq ι] (p : ι → X) (σ : Equiv.Perm ι)
    (r : ι → ℝ) (i : ι) : ℝ :=
  if σ (σ i) = i ∧ r i < 0 then 0
  else if σ (σ i) = i ∧ r (σ i) < 0 then dist (p i) (p (σ i))
  else r i

theorem clampedAvgRadius_eq [DecidableEq ι] (p : ι → X) (σ : Equiv.Perm ι) (r : ι → ℝ) (i : ι) :
    clampedAvgRadius p σ r i =
      if σ (σ i) = i ∧ r i < 0 then 0
      else if σ (σ i) = i ∧ r (σ i) < 0 then dist (p i) (p (σ i))
      else r i := by
  rfl

/-- Splitting every even cycle of length `≥ 4` of a tight permutation `σ₀` into `2`-cycles
preserves adjacency in `G`, tightness on every edge, and yields `PermHasNoLongEvenCycles σ`. -/
theorem exists_split_even_cycles_tight [Finite ι] {p : ι → X} {G : SimpleGraph ι}
    {σ₀ : Equiv.Perm ι} (hadj : ∀ i, G.Adj i (σ₀ i))
    {r : ι → ℝ} (htight : ∀ i, r i + r (σ₀ i) = dist (p i) (p (σ₀ i))) :
    ∃ σ : Equiv.Perm ι, (∀ i, G.Adj i (σ i)) ∧ PermHasNoLongEvenCycles σ ∧
      ∀ i, r i + r (σ i) = dist (p i) (p (σ i)) := by
  classical
  let _ := Fintype.ofFinite ι
  let w : Sym2 ι → ℝ := fun e ↦ if ∃ i : ι, s(i, σ₀ i) = e then 0 else 1
  obtain ⟨σ, hσ_adj, hσ_no, hσ_cost⟩ := exists_perm_no_long_even_cycles w σ₀ hadj
  have hw0 : ∀ i, w s(i, σ₀ i) = 0 := fun i ↦ by simp [w]
  have hsum0 : ∑ i : ι, w s(i, σ₀ i) = 0 := Finset.sum_eq_zero fun i _ ↦ hw0 i
  have hnonneg : ∀ i ∈ (univ : Finset ι), 0 ≤ w s(i, σ i) := fun i _ ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hsum_eq0 : ∑ i : ι, w s(i, σ i) = 0 :=
    le_antisymm (hσ_cost.trans_eq hsum0) (Finset.sum_nonneg hnonneg)
  refine ⟨σ, hσ_adj, hσ_no, fun i ↦ ?_⟩
  have hwi : w s(i, σ i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq0 i (mem_univ i)
  have hex : ∃ j : ι, s(j, σ₀ j) = s(i, σ i) := by
    by_contra hnot
    dsimp only [w] at hwi
    simp only [hnot, ↓reduceIte] at hwi
    norm_num at hwi
  obtain ⟨j, hj⟩ := hex
  rcases Sym2.eq_iff.mp hj with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · rw [← h2]; exact htight j
  · rw [← h1, ← h2, add_comm, dist_comm]; exact htight j

/-- **Sharp Repair of Lemma 10 (`lem:avg-radius`, `main.tex:315-326`, `main.tex:382`)**:
for any subgraph `G` containing `𝒩` (`G = ⊤` or `G = 𝒩`), given `r` satisfying `G`-feasibility
(`∀ i j, G.Adj i j → r i + r j ≤ dist (p i) (p j)`) and tightness along a permutation `σ` in `G`
with no even cycles of length `≥ 4`, `clampedAvgRadius p σ r` is an optimal nonnegative
nonoverlapping radius assignment (`IsMaxRadiusSum p`). -/
theorem clampedAvgRadius_isMaxRadiusSum [Fintype ι] [DecidableEq ι] {p : ι → X}
    (hcard : 2 ≤ Fintype.card ι)
    {G : SimpleGraph ι} (hNG : nearestNeighborOverlapGraph p ≤ G)
    {σ : Equiv.Perm ι} (hσ_adj : ∀ i, G.Adj i (σ i)) (hσ_no : PermHasNoLongEvenCycles σ)
    {r : ι → ℝ}
    (hpairG : ∀ i j, G.Adj i j → r i + r j ≤ dist (p i) (p j))
    (htight : ∀ i, r i + r (σ i) = dist (p i) (p (σ i))) :
    IsMaxRadiusSum p (clampedAvgRadius p σ r) := by
  let Cσ : CycleCover (⊤ : SimpleGraph ι) :=
    permToCycleCover σ fun i ↦ (hσ_adj i).ne
  have hCσ_min : IsMinCycleCover (⊤ : SimpleGraph ι) (edgeDist p) Cσ := by
    obtain ⟨C_N, _, hC_N_min⟩ := exists_minCycleCover_in_NNG p hcard
    rw [isMinCycleCover_iff] at hC_N_min ⊢
    intro C'
    have hwt_Cσ : Cσ.weight (edgeDist p) = 2 * ∑ i : ι, r i := by
      rw [permToCycleCover_weight]
      have h1 : ∑ i : ι, edgeDist p s(i, σ i) = ∑ i : ι, (r i + r (σ i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [edgeDist_mk, htight i]
      rw [h1, Finset.sum_add_distrib, Equiv.sum_comp σ r]
      ring
    have hwt_CN : 2 * ∑ i : ι, r i ≤ (C_N.mapMono le_top).weight (edgeDist p) := by
      rw [CycleCover.weight_mapMono, CycleCover.weight_eq_sum]
      have h1 := sum_sym2_mul_add (w := fun e ↦ (C_N.mult e : ℝ))
        (fun e he ↦ by simp [C_N.mult_eq_zero_of_isDiag he]) r
      have hdegR : ∀ i : ι, vertexWeight (fun e ↦ (C_N.mult e : ℝ)) i = 2 := fun i ↦ by
        simp only [vertexWeight_eq, ← Nat.cast_sum, C_N.degree_two i, Nat.cast_ofNat]
      have hle : ∑ e : Sym2 ι, (C_N.mult e : ℝ) *
            Sym2.lift ⟨fun a b ↦ r a + r b, fun _ _ ↦ add_comm _ _⟩ e ≤
          ∑ e : Sym2 ι, (C_N.mult e : ℝ) * edgeDist p e := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases h0 : C_N.mult e = 0
        · simp [h0]
        · have hmem : e ∈ (nearestNeighborOverlapGraph p).edgeSet :=
            C_N.mem_edgeSet e (Nat.pos_of_ne_zero h0)
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at hmem
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            simpa [edgeDist_mk] using hpairG a b (hNG hmem)
      rw [h1] at hle
      simp_rw [hdegR, ← Finset.sum_mul] at hle
      linarith
    exact (hwt_Cσ.le.trans hwt_CN).trans (hC_N_min C')
  obtain ⟨r₀, _, hr₀, _, _⟩ := exists_maxRadiusSum_and_minCycleCover p hcard
  have hr₀_feas := isNonoverlappingRadii_iff.mp (isMaxRadiusSum_iff.mp hr₀).1
  have hodd_nonneg : ∀ i : ι, ¬ (σ (σ i) = i) → 0 ≤ r i := by
    intro i hnot2
    rcases (permHasNoLongEvenCycles_iff.mp hσ_no) i with ⟨h2, _⟩ | hodd
    · exact (hnot2 h2).elim
    · set k := Function.minimalPeriod σ i
      have hk_pos : 0 < k :=
        Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)
      let _ : NeZero k := ⟨hk_pos.ne'⟩
      let q : Fin k → ι := fun t ↦ (σ^[t.val]) i
      have hq_next : ∀ t : Fin k,
          q ⟨(t.val + 1) % k, Nat.mod_lt _ hk_pos⟩ = σ (q t) := fun t ↦ by
        dsimp only [q]
        rw [← Function.iterate_succ_apply' σ]
        exact (Function.isPeriodicPt_minimalPeriod σ i).iterate_mod_apply (t.val + 1)
      have hq_mult : ∀ t : Fin k,
          0 < Cσ.mult s(q t, q ⟨(t.val + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun t ↦ by
        rw [hq_next t, permToCycleCover_mult]
        exact Finset.card_pos.mpr ⟨q t, by simp⟩
      have hr₀_eq := lemma_odd_rad_of_component hcard hr₀ hCσ_min hodd q hq_mult ⟨0, hk_pos⟩
      have hr_eq : r (q ⟨0, hk_pos⟩) = oddCycleRadius (p ∘ q) ⟨0, hk_pos⟩ := by
        have htouch : ∀ t : Fin k,
            (r ∘ q) t + (r ∘ q) ⟨(t.val + 1) % k, Nat.mod_lt _ hk_pos⟩ =
              dist ((p ∘ q) t) ((p ∘ q) ⟨(t.val + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun t ↦ by
          simp only [Function.comp_apply, hq_next t]
          exact htight (q t)
        exact congrFun (oddCycleRadius_unique hodd (p ∘ q) htouch) ⟨0, hk_pos⟩
      have hq0 : q ⟨0, hk_pos⟩ = i := rfl
      rw [hq0] at hr₀_eq hr_eq
      rw [hr_eq, ← hr₀_eq]
      exact hr₀_feas.1 i
  let r' := clampedAvgRadius p σ r
  have hr'_nonneg : ∀ i, 0 ≤ r' i := by
    intro i
    dsimp only [r', clampedAvgRadius]
    split_ifs with h1 h2
    · exact le_rfl
    · exact dist_nonneg
    · by_cases htwo : σ (σ i) = i
      · have : ¬ r i < 0 := fun hlt ↦ h1 ⟨htwo, hlt⟩
        linarith
      · exact hodd_nonneg i htwo
  have hr'_tight : ∀ i, r' i + r' (σ i) = dist (p i) (p (σ i)) := by
    intro i
    dsimp only [r', clampedAvgRadius]
    by_cases htwo : σ (σ i) = i
    · have hsum := htight i
      have hdn : 0 ≤ dist (p i) (p (σ i)) := dist_nonneg
      by_cases hi : r i < 0
      · have hσi : ¬ r (σ i) < 0 := by linarith
        simp only [htwo, hi, hσi, and_true, and_false, ↓reduceIte, zero_add, dist_comm]
      · by_cases hσi : r (σ i) < 0
        · simp only [htwo, hi, hσi, and_true, and_false, ↓reduceIte, add_zero]
        · simp only [htwo, hi, hσi, and_false, ↓reduceIte, hsum]
    · have htwo' : ¬ σ (σ (σ i)) = σ i := fun h ↦ htwo (σ.injective h)
      simp only [htwo, htwo', false_and, ↓reduceIte, htight i]
  have hr'_le_nn : ∀ v : ι, r' v ≤ nearestNeighborDist p v := by
    by_contra hnot
    push Not at hnot
    let S : Finset ι := univ.filter fun v ↦ nearestNeighborDist p v < r' v
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := hnot
      exact ⟨v, by simp [S, hv]⟩
    obtain ⟨v, hvS, hvmax⟩ :=
      Finset.exists_max_image S (fun x ↦ r x - nearestNeighborDist p x) hSne
    have hv_gt : nearestNeighborDist p v < r' v := (mem_filter.mp hvS).2
    have hrv_ge : r' v ≤ r v := by
      dsimp only [r', clampedAvgRadius]
      split_ifs with h1 h2
      · exfalso
        have hnn0 := nearestNeighborDist_nonneg p hcard v
        dsimp only [r', clampedAvgRadius] at hv_gt
        simp only [h1.1, h1.2, and_self, ↓reduceIte] at hv_gt
        linarith
      · have := htight v; linarith [h2.2]
      · exact le_rfl
    have hrv_gt : nearestNeighborDist p v < r v := hv_gt.trans_le hrv_ge
    obtain ⟨w, hwv, hvw_dist⟩ := exists_nearestNeighbor p hcard v
    have hN_vw : (nearestNeighborOverlapGraph p).Adj v w := by
      rw [nearestNeighborOverlapGraph_adj]
      exact ⟨hwv.symm, by linarith [nearestNeighborDist_nonneg p hcard w]⟩
    have hvw_le : r v + r w ≤ dist (p v) (p w) := hpairG v w (hNG hN_vw)
    have hrw_neg : r w < 0 := by linarith
    have hw_two : σ (σ w) = w := by
      by_contra hnot2
      linarith [hodd_nonneg w hnot2]
    set z := σ w
    have hzv : z ≠ v := by
      intro hEq
      have hσv : σ v = w := by rw [← hEq, hw_two]
      have hv_two : σ (σ v) = v := by rw [hσv]; exact hEq
      have hrv_neg : ¬ r v < 0 := by linarith [nearestNeighborDist_nonneg p hcard v]
      have hr'v_eq : r' v = dist (p v) (p w) := by
        dsimp only [r', clampedAvgRadius]
        split_ifs with h1 h2
        · exact (hrv_neg h1.2).elim
        · rw [hσv]
        · exact (h2 ⟨hv_two, by rwa [hσv]⟩).elim
      linarith
    have hnotN_vz : ¬ (nearestNeighborOverlapGraph p).Adj v z := by
      intro hN_vz
      have hvz_le : r v + r z ≤ dist (p v) (p z) := hpairG v z (hNG hN_vz)
      have htri := dist_triangle (p v) (p w) (p z)
      have hwz_eq : r w + r z = dist (p w) (p z) := htight w
      linarith
    rw [nearestNeighborOverlapGraph_adj] at hnotN_vz
    push Not at hnotN_vz
    have hdvz_gt : nearestNeighborDist p v + nearestNeighborDist p z < dist (p v) (p z) :=
      hnotN_vz hzv.symm
    have htri := dist_triangle (p v) (p w) (p z)
    have hdwz_gt : nearestNeighborDist p z < dist (p w) (p z) := by linarith
    have hz_two : σ (σ z) = z := by simp [z, hw_two]
    have hσz : σ z = w := hw_two
    have hrz_pos : 0 < r z := by
      have hwz_eq : r w + r z = dist (p w) (p z) := htight w
      have hdn : 0 ≤ dist (p w) (p z) := dist_nonneg
      linarith
    have hr'z_eq : r' z = dist (p w) (p z) := by
      dsimp only [r', clampedAvgRadius]
      split_ifs with h1 h2
      · exfalso; linarith [h1.2]
      · rw [hσz, dist_comm]
      · exact (h2 ⟨hz_two, by rwa [hσz]⟩).elim
    have hzS : z ∈ S := by simp [S, hr'z_eq, hdwz_gt]
    have hle_max := hvmax z hzS
    have hwz_eq : r w + r z = dist (p w) (p z) := htight w
    linarith
  have hr'_nonov : IsNonoverlappingRadii p r' := by
    rw [lemma_NNG_conflicts hcard hr'_nonneg]
    intro u v hadj
    by_cases hu : r' u ≤ r u
    · by_cases hv : r' v ≤ r v
      · exact (add_le_add hu hv).trans (hpairG u v (hNG hadj))
      · have hv_zero : r' v = 0 := by
          dsimp only [r', clampedAvgRadius] at hv ⊢
          split_ifs at hv ⊢ with h1 h2
          · rfl
          · exfalso; linarith [htight v, h2.2]
          · exact (hv le_rfl).elim
        rw [hv_zero, add_zero]
        exact (hr'_le_nn u).trans (nearestNeighborDist_le p hadj.ne)
    · have hu_zero : r' u = 0 := by
        dsimp only [r', clampedAvgRadius] at hu ⊢
        split_ifs at hu ⊢ with h1 h2
        · rfl
        · exfalso; linarith [htight u, h2.2]
        · exact (hu le_rfl).elim
      rw [hu_zero, zero_add]
      exact (hr'_le_nn v).trans (by rw [dist_comm]; exact nearestNeighborDist_le p hadj.ne.symm)
  have hsum_r' : radiusSum r' = Cσ.weight (edgeDist p) / 2 := by
    rw [permToCycleCover_weight, radiusSum_eq_sum]
    have h1 : ∑ i : ι, edgeDist p s(i, σ i) = ∑ i : ι, (r' i + r' (σ i)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [edgeDist_mk, hr'_tight i]
    rw [h1, Finset.sum_add_distrib, Equiv.sum_comp σ r']
    ring
  rw [isMaxRadiusSum_iff]
  refine ⟨hr'_nonov, fun r'' hr'' ↦ ?_⟩
  have hle := Cσ.radiusSum_le_half_weight hr''
  linarith

/-- **Complete Repaired Lemma 10 (`lem:avg-radius`, `main.tex:315-326`, `main.tex:382`)**:
for any subgraph `G` containing `𝒩` (in particular `G = ⊤` or `G = 𝒩`), given any perfect
matching `M` of `2G` and feasible tight duals `(a, b)`, splitting even cycles of length `≥ 4` into
`2`-cycles and clamping negative `2`-cycle endpoints yields an optimal nonoverlapping radius
assignment `r'` (`IsMaxRadiusSum p r'`). -/
theorem exists_clampedAvgRadius_from_duals [Fintype ι] [DecidableEq ι] {p : ι → X}
    (hcard : 2 ≤ Fintype.card ι)
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hNG : nearestNeighborOverlapGraph p ≤ G)
    {M : Finset (ι × ι)} (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M)
    {a b : ι → ℝ}
    (hfeas : IsFeasiblePotential (bipartiteDoubleCoverAdj G) (fun q ↦ dist (p q.1) (p q.2)) a b)
    (htight : ∀ e ∈ M, a e.1 + b e.2 = dist (p e.1) (p e.2)) :
    ∃ (σ : Equiv.Perm ι),
      (∀ i, G.Adj i (σ i)) ∧ PermHasNoLongEvenCycles σ ∧
      IsMaxRadiusSum p (clampedAvgRadius p σ (avgRadius a b)) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_eq_permMatching hM
  have hadj₀ : ∀ i, G.Adj i (σ₀ i) := fun i ↦ by
    have hmem : (i, σ₀ i) ∈ M := hσ₀ ▸ (mem_permMatching (σ := σ₀)).mpr rfl
    exact (bipartiteDoubleCoverAdj_eq_true_iff_adj G i (σ₀ i)).mp (hM.1.1 _ hmem)
  have hpairG : ∀ i j, G.Adj i j → avgRadius a b i + avgRadius a b j ≤ dist (p i) (p j) := by
    intro i j hadj
    have h1 := hfeas i j ((bipartiteDoubleCoverAdj_eq_true_iff_adj G i j).mpr hadj)
    have h2 := hfeas j i ((bipartiteDoubleCoverAdj_eq_true_iff_adj G j i).mpr hadj.symm)
    dsimp only at h1 h2
    rw [dist_comm (p j) (p i)] at h2
    simp only [avgRadius]
    linarith
  have htight₀ : ∀ i, avgRadius a b i + avgRadius a b (σ₀ i) = dist (p i) (p (σ₀ i)) := by
    have hsum0 : ∑ i : ι,
        (dist (p i) (p (σ₀ i)) - (avgRadius a b i + avgRadius a b (σ₀ i))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ₀ (avgRadius a b)]
      have hpot := (hM.potential_eq_cost_iff (c := fun q : ι × ι ↦ dist (p q.1) (p q.2)) hfeas).mpr
        htight
      rw [hσ₀, matchingCost_permMatching] at hpot
      simp only [avgRadius, ← Finset.sum_div, Finset.sum_add_distrib]
      linarith
    have hnn : ∀ i ∈ (univ : Finset ι),
        0 ≤ dist (p i) (p (σ₀ i)) - (avgRadius a b i + avgRadius a b (σ₀ i)) := fun i _ ↦
      sub_nonneg.mpr (hpairG i (σ₀ i) (hadj₀ i))
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (mem_univ i)
    linarith
  obtain ⟨σ, hσ_adj, hσ_no, hσ_tight⟩ := exists_split_even_cycles_tight hadj₀ htight₀
  exact ⟨σ, hσ_adj, hσ_no,
    clampedAvgRadius_isMaxRadiusSum hcard hNG hσ_adj hσ_no hpairG hσ_tight⟩

end AvgRadiusAndRepair

end Papers.arxiv_1607_02184
