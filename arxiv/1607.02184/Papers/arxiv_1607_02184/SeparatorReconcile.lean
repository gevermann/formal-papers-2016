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

public import Papers.arxiv_1607_02184.SeparatorMatchingOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separator Tree Power-Sum Recurrence, Localization, and Dual Reconciliation

Provides the tree recurrence and subproblem-reconciliation primitives for the divide-and-conquer
bipartite matching algorithm of Section 6.2 (`lem:sparse-bipartite-matching`, `main.tex:394-441`):

1. **`(1 + c)`-power tree sum (`SepTree.powSum`, `sepTree_powSum_le`)**: proves
   `∑_{w ∈ T} |V_w|^{1 + c} ≤ C_pow(P) · |V(T)|^{1 + c}` and `T.listSizeSum ≤ 2 · T.powSum P.c`.
2. **Vertex localization (`markPosM`, `clearPosM`, `remapSepTreeM`)**: maps subproblem vertex
   sets onto `Fin p` in `O(|V_w|^{1 + c})` steps using a threaded scratch array restored to `none`.
3. **Separator reconciliation (`reconcileSepM`)**: combines optimal subproblem solutions on
   `G[L ∪ S]` and `G[R ∪ S]` in `O(|V_w|)` operations by taking the minimum dual on `S` and
   dropping at most `|S|` matched edges (`main.tex:417, 440`).

## Main definitions

* `SepTree.powSum`, `SepTree.listSizeSum`, `SepParams.powSumConst`.
* `lookupPos`, `markPosM`, `clearPosM`, `remapListM`, `remapSepTreeM`.
* `ReconcileDualState`, `reconcileDualRStepM`, `reconcileMateStepM`, `reconcileSepM`.

## Main results

* `sepTree_powSum_le`, `sepTree_listSizeSum_le_two_powSum`, `cloneCount_pos_of_size_pos`.
* `isSepHierarchy_map_subset`, `eval_markPosM`, `eval_clearPosM`, `eval_remapSepTreeM`.
* `eval_reconcileSepM_spec`, `cost_reconcileSepM`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### `(1 + c)`-Power Tree Sum Recurrence -/

section PowerSumRecurrence

/-- Sum of `|V_w|^{1 + c}` over all nodes `w` (leaves and internal nodes) of `T`. -/
@[expose] noncomputable def SepTree.powSum {V : Type} (c : ℝ) : SepTree V → ℝ
  | .leaf vs => (vs.length : ℝ) ^ (1 + c)
  | .node vs _ _ _ tl tr => (vs.length : ℝ) ^ (1 + c) + tl.powSum c + tr.powSum c

theorem SepTree.powSum_leaf {V : Type} (c : ℝ) (vs : List V) :
    (SepTree.leaf vs).powSum c = (vs.length : ℝ) ^ (1 + c) := by rfl
theorem SepTree.powSum_node {V : Type} (c : ℝ) (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).powSum c =
      (vs.length : ℝ) ^ (1 + c) + tl.powSum c + tr.powSum c := by rfl
/-- Total number of list entries stored across all vertex, left, right, and separator lists. -/
@[expose] def SepTree.listSizeSum {V : Type} : SepTree V → ℕ
  | .leaf vs => vs.length
  | .node vs l r s tl tr =>
    vs.length + l.length + r.length + s.length + tl.listSizeSum + tr.listSizeSum
theorem SepTree.listSizeSum_leaf {V : Type} (vs : List V) :
    (SepTree.leaf vs).listSizeSum = vs.length := by rfl
theorem SepTree.listSizeSum_node {V : Type} (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).listSizeSum =
      vs.length + l.length + r.length + s.length + tl.listSizeSum + tr.listSizeSum := by rfl
private noncomputable def powThresh (P : SepParams) : ℝ :=
  max 1 ((2 * P.α / (1 - P.s' ^ P.c)) ^ ((1 - P.c)⁻¹))
/-- Universal constant `C_pow(P)` such that `T.powSum P.c ≤ C_pow(P) * |V(T)|^{1 + P.c}`. -/
noncomputable def SepParams.powSumConst (P : SepParams) : ℝ :=
  max (max 1 (powThresh P ^ (1 + P.c) * (P.linConst 1 0 1 + 1))) (2 / (1 - P.s' ^ P.c))
private theorem sepParams_s'_rpow_c_lt_one (P : SepParams) : P.s' ^ P.c < 1 :=
  Real.rpow_lt_one P.s'_pos.le P.s'_lt_one P.hc0
theorem SepParams.powSumConst_ge_one (P : SepParams) : 1 ≤ P.powSumConst :=
  le_trans (le_max_left _ _) (le_max_left _ _)
theorem SepParams.powSumConst_pos (P : SepParams) : 0 < P.powSumConst :=
  lt_of_lt_of_le zero_lt_one P.powSumConst_ge_one
theorem SepTree.powSum_nonneg {V : Type} {c : ℝ} (T : SepTree V) : 0 ≤ T.powSum c := by
  induction T with
  | leaf vs => exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  | node vs _ _ _ tl tr ihl ihr =>
    unfold SepTree.powSum; have h0 := Real.rpow_nonneg (Nat.cast_nonneg vs.length) (1 + c)
    linarith
theorem nat_cast_le_rpow_one_add {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : (m : ℝ) ≤ (m : ℝ) ^ (1 + c) := by
  cases m with
  | zero => rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  | succ k =>
    have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 : ℝ) ≤ 1 + c)

variable {V : Type} [DecidableEq V]

/-- Every node of a valid separator hierarchy satisfies `|l| + |r| + |s| = |vs|`, so the total
stored list size is at most `2 * T.powSum P.c`. -/
theorem sepTree_listSizeSum_le_two_powSum {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.listSizeSum : ℝ) ≤ 2 * T.powSum P.c := by
  induction h with
  | @leaf U vs _ _ _ =>
    simp only [SepTree.listSizeSum, SepTree.powSum]
    have h1 := nat_cast_le_rpow_one_add P.hc0.le vs.length
    have hnn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion _ _ _ _ _ _ _ ihl ihr =>
    have hcard : l.length + r.length + s.length = vs.length := by
      have hlr_s : Disjoint (l.toFinset ∪ r.toFinset) s.toFinset :=
        Finset.disjoint_union_left.mpr ⟨hls, hrs⟩
      have hc1 : (l.toFinset ∪ r.toFinset ∪ s.toFinset).card =
          l.toFinset.card + r.toFinset.card + s.toFinset.card := by
        rw [Finset.card_union_of_disjoint hlr_s, Finset.card_union_of_disjoint hlr]
      rw [hunion, ← hset, List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hl_nd,
        List.toFinset_card_of_nodup hr_nd, List.toFinset_card_of_nodup hs_nd] at hc1
      exact hc1.symm
    have h1 := nat_cast_le_rpow_one_add P.hc0.le vs.length
    simp only [SepTree.listSizeSum, SepTree.powSum, Nat.cast_add]
    have hcr : (l.length : ℝ) + (r.length : ℝ) + (s.length : ℝ) = (vs.length : ℝ) := by
      exact_mod_cast hcard
    linarith

private theorem node_children_size_le_s' {G : SimpleGraph V} {P : SepParams}
    {U : Finset V} {vs l r s : List V} {tl tr : SepTree V}
    (h : IsSepHierarchyOn G P U (.node vs l r s tl tr)) :
    (tl.size : ℝ) ≤ P.s' * (vs.length : ℝ) ∧
    (tr.size : ℝ) ≤ P.s' * (vs.length : ℝ) ∧
    (tl.size : ℝ) + (tr.size : ℝ) ≤ (vs.length : ℝ) + P.α * (vs.length : ℝ) ^ P.c ∧
    0 < tl.size ∧ 0 < tr.size := by
  cases h with
  | node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion _ hbig hl_le hr_le hs_le htl htr =>
    have hLcard : tl.size = l.length + s.length := by
      rw [htl.size_eq_card, Finset.card_union_of_disjoint hls,
        List.toFinset_card_of_nodup hl_nd, List.toFinset_card_of_nodup hs_nd]
    have hRcard : tr.size = r.length + s.length := by
      rw [htr.size_eq_card, Finset.card_union_of_disjoint hrs,
        List.toFinset_card_of_nodup hr_nd, List.toFinset_card_of_nodup hs_nd]
    have hUcard : l.length + r.length + s.length = vs.length := by
      have hlr_s : Disjoint (l.toFinset ∪ r.toFinset) s.toFinset :=
        Finset.disjoint_union_left.mpr ⟨hls, hrs⟩
      have hc1 : (l.toFinset ∪ r.toFinset ∪ s.toFinset).card =
          l.toFinset.card + r.toFinset.card + s.toFinset.card := by
        rw [Finset.card_union_of_disjoint hlr_s, Finset.card_union_of_disjoint hlr]
      rw [hunion, ← hset, List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hl_nd,
        List.toFinset_card_of_nodup hr_nd, List.toFinset_card_of_nodup hs_nd] at hc1
      exact hc1.symm
    have hv_ge : (P.p₀ : ℝ) ≤ (vs.length : ℝ) := by exact_mod_cast hbig.le
    have hsh := P.s_add_sep_le_s' hv_ge
    have hL_le : (tl.size : ℝ) ≤ P.s' * (vs.length : ℝ) := by
      rw [hLcard, Nat.cast_add]; linarith
    have hR_le : (tr.size : ℝ) ≤ P.s' * (vs.length : ℝ) := by
      rw [hRcard, Nat.cast_add]; linarith
    have hsum : (tl.size : ℝ) + (tr.size : ℝ) ≤ (vs.length : ℝ) + P.α * (vs.length : ℝ) ^ P.c := by
      rw [hLcard, hRcard]; push_cast
      have : (l.length : ℝ) + (r.length : ℝ) + (s.length : ℝ) = (vs.length : ℝ) := by
        exact_mod_cast hUcard
      linarith
    have hv_pos : (0 : ℝ) < (vs.length : ℝ) := by
      have := P.hp₀; exact_mod_cast (by omega : 0 < vs.length)
    have h1 : (0 : ℝ) < (1 - P.s) * (vs.length : ℝ) := mul_pos (by linarith [P.hs1]) hv_pos
    have hU : (l.length : ℝ) + (r.length : ℝ) + (s.length : ℝ) = (vs.length : ℝ) := by
      exact_mod_cast hUcard
    have hL_pos : 0 < tl.size := by
      have : (0 : ℝ) < (tl.size : ℝ) := by rw [hLcard, Nat.cast_add]; linarith
      exact_mod_cast this
    have hR_pos : 0 < tr.size := by
      have : (0 : ℝ) < (tr.size : ℝ) := by rw [hRcard, Nat.cast_add]; linarith
      exact_mod_cast this
    exact ⟨hL_le, hR_le, hsum, hL_pos, hR_pos⟩

/-- Every nonempty separator hierarchy has strictly positive clone count. -/
theorem cloneCount_pos_of_size_pos {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) (hpos : 0 < T.size) :
    0 < T.cloneCount := by
  induction h with
  | leaf _ _ _ =>
    rw [SepTree.size_leaf] at hpos
    rw [SepTree.cloneCount_leaf]
    omega
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl _ =>
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    obtain ⟨_, _, _, hL_pos, _⟩ := node_children_size_le_s' hfull
    have hcl := ihl hL_pos
    rw [SepTree.cloneCount_node]
    omega

/-- Global `(1 + c)`-power tree sum bound `∑_{w ∈ T} |V_w|^{1 + c} ≤ C_pow(P) · |V(T)|^{1 + c}`. -/
theorem sepTree_powSum_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    T.powSum P.c ≤ P.powSumConst * (T.size : ℝ) ^ (1 + P.c) := by
  have h1ms : 0 < 1 - P.s' ^ P.c := by linarith [sepParams_s'_rpow_c_lt_one P]
  have h1mc : 0 < 1 - P.c := by linarith [P.hc1]
  have hM_ge1 : 1 ≤ powThresh P := le_max_left _ _
  have hC_ge1 : 1 ≤ P.powSumConst := P.powSumConst_ge_one
  have hC_pos : 0 < P.powSumConst := P.powSumConst_pos
  induction h with
  | @leaf U vs _ _ _ =>
    rw [SepTree.size_leaf]
    simp only [SepTree.powSum]
    have hnn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    by_cases hsmall : (vs.length : ℝ) ≤ powThresh P
    · have hle_nc : ∀ {U' : Finset V} {T' : SepTree V},
          IsSepHierarchyOn G P U' T' → (T'.size : ℝ) ≤ powThresh P →
          T'.powSum P.c ≤ powThresh P ^ (1 + P.c) * (T'.nodeCount : ℝ) := by
        intro U' T' h' hsz'
        induction h' with
        | leaf _ _ _ =>
          rw [SepTree.size_leaf] at hsz'
          rw [SepTree.nodeCount_leaf, Nat.cast_one, mul_one]
          simp only [SepTree.powSum]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hsz' (by linarith [P.hc0])
        | @node U' vs' l' r' s' tl' tr' hnd' hset' hl_nd' hr_nd' hs_nd' hlr' hls' hrs' hunion'
            hsep' hbig' hl_le' hr_le' hs_le' htl' htr' ihl' ihr' =>
          rw [SepTree.size_node] at hsz'
          have hfull' := IsSepHierarchyOn.node hnd' hset' hl_nd' hr_nd' hs_nd' hlr' hls' hrs'
            hunion' hsep' hbig' hl_le' hr_le' hs_le' htl' htr'
          obtain ⟨hL', hR', _, _, _⟩ := node_children_size_le_s' hfull'
          have h1 := ihl' (hL'.trans (by nlinarith [P.s'_lt_one, P.s'_pos]))
          have h2 := ihr' (hR'.trans (by nlinarith [P.s'_lt_one, P.s'_pos]))
          have h0 : (vs'.length : ℝ) ^ (1 + P.c) ≤ powThresh P ^ (1 + P.c) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsz' (by linarith [P.hc0])
          rw [SepTree.nodeCount_node]
          simp only [SepTree.powSum, Nat.cast_add, Nat.cast_one]
          linarith
      have h1 := hle_nc hfull (by rw [SepTree.size_node]; exact hsmall)
      have hnc := sepTree_nodeCount_le hfull
      rw [SepTree.size_node] at hnc ⊢
      have hv1 : (1 : ℝ) ≤ (vs.length : ℝ) := by
        have := P.hp₀; exact_mod_cast (by omega : 1 ≤ vs.length)
      have hnc2 : ((SepTree.node vs l r s tl tr).nodeCount : ℝ) ≤
          (P.linConst 1 0 1 + 1) * (vs.length : ℝ) := by linarith
      have hv_pow := nat_cast_le_rpow_one_add P.hc0.le vs.length
      have hM_nn : 0 ≤ powThresh P ^ (1 + P.c) :=
        Real.rpow_nonneg (le_trans zero_le_one hM_ge1) _
      have hC_ge_small :
          powThresh P ^ (1 + P.c) * (P.linConst 1 0 1 + 1) ≤ P.powSumConst :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have h3 : (SepTree.node vs l r s tl tr).powSum P.c ≤
          powThresh P ^ (1 + P.c) * (P.linConst 1 0 1 + 1) * (vs.length : ℝ) := by
        have := mul_le_mul_of_nonneg_left hnc2 hM_nn
        linarith
      have h4 : powThresh P ^ (1 + P.c) * (P.linConst 1 0 1 + 1) * (vs.length : ℝ) ≤
          P.powSumConst * (vs.length : ℝ) ^ (1 + P.c) :=
        le_trans (mul_le_mul_of_nonneg_right hC_ge_small (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hv_pow hC_pos.le)
      exact h3.trans h4
    · push Not at hsmall
      obtain ⟨hL_le, hR_le, hsum_le, _, _⟩ := node_children_size_le_s' hfull
      have hp_pos : (0 : ℝ) < (vs.length : ℝ) :=
        lt_of_lt_of_le zero_lt_one (hM_ge1.trans hsmall.le)
      have hpL_nn : (0 : ℝ) ≤ (tl.size : ℝ) := Nat.cast_nonneg _
      have hpR_nn : (0 : ℝ) ≤ (tr.size : ℝ) := Nat.cast_nonneg _
      have hL_pow : (tl.size : ℝ) ^ (1 + P.c) ≤
          (tl.size : ℝ) * (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) := by
        have h1 : (tl.size : ℝ) ^ P.c ≤ (P.s' * (vs.length : ℝ)) ^ P.c :=
          Real.rpow_le_rpow hpL_nn hL_le P.hc0.le
        rw [Real.mul_rpow P.s'_pos.le hp_pos.le] at h1
        rw [Real.rpow_one_add' hpL_nn (by linarith [P.hc0])]
        exact mul_le_mul_of_nonneg_left h1 hpL_nn
      have hR_pow : (tr.size : ℝ) ^ (1 + P.c) ≤
          (tr.size : ℝ) * (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) := by
        have h1 : (tr.size : ℝ) ^ P.c ≤ (P.s' * (vs.length : ℝ)) ^ P.c :=
          Real.rpow_le_rpow hpR_nn hR_le P.hc0.le
        rw [Real.mul_rpow P.s'_pos.le hp_pos.le] at h1
        rw [Real.rpow_one_add' hpR_nn (by linarith [P.hc0])]
        exact mul_le_mul_of_nonneg_left h1 hpR_nn
      have hαp : P.α * (vs.length : ℝ) ^ (P.c - 1) ≤ (1 - P.s' ^ P.c) / 2 := by
        have hge : (2 * P.α / (1 - P.s' ^ P.c)) ^ ((1 - P.c)⁻¹) ≤ (vs.length : ℝ) :=
          (le_max_right _ _).trans hsmall.le
        have hbase_pos : 0 < 2 * P.α / (1 - P.s' ^ P.c) := div_pos (by linarith [P.hα]) h1ms
        have hpow : 2 * P.α / (1 - P.s' ^ P.c) ≤ (vs.length : ℝ) ^ (1 - P.c) := by
          have h1 : ((2 * P.α / (1 - P.s' ^ P.c)) ^ ((1 - P.c)⁻¹)) ^ (1 - P.c) ≤
              (vs.length : ℝ) ^ (1 - P.c) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hge h1mc.le
          rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1mc.ne', Real.rpow_one] at h1
          exact h1
        have hneg : (vs.length : ℝ) ^ (P.c - 1) = ((vs.length : ℝ) ^ (1 - P.c))⁻¹ := by
          rw [← Real.rpow_neg hp_pos.le]; congr 1; ring
        rw [hneg]
        have hmul : 2 * P.α * ((vs.length : ℝ) ^ (1 - P.c))⁻¹ ≤ 1 - P.s' ^ P.c := by
          rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
          have := (div_le_iff₀ h1ms).mp hpow
          linarith
        linarith
      have hα_pc : P.α * (vs.length : ℝ) ^ P.c ≤ ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hαp hp_pos.le
        have heq : P.α * (vs.length : ℝ) ^ (P.c - 1) * (vs.length : ℝ) =
            P.α * (vs.length : ℝ) ^ P.c := by
          rw [mul_assoc, ← Real.rpow_add_one hp_pos.ne']; congr 2; ring
        linarith
      have hsc_pos : 0 < P.s' ^ P.c := Real.rpow_pos_of_pos P.s'_pos _
      have hsum_pow : (tl.size : ℝ) ^ (1 + P.c) + (tr.size : ℝ) ^ (1 + P.c) ≤
          ((1 + P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c) := by
        have h1 : ((tl.size : ℝ) + (tr.size : ℝ)) * (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) ≤
            ((vs.length : ℝ) + ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ)) *
              (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hsc_pos.le (Real.rpow_nonneg hp_pos.le _))
          linarith
        have hcoef : (1 + (1 - P.s' ^ P.c) / 2) * P.s' ^ P.c ≤ (1 + P.s' ^ P.c) / 2 := by
          nlinarith [sq_nonneg (1 - P.s' ^ P.c)]
        have hp_split :
            (vs.length : ℝ) * (vs.length : ℝ) ^ P.c = (vs.length : ℝ) ^ (1 + P.c) := by
          rw [Real.rpow_one_add' hp_pos.le (by linarith [P.hc0])]
        have hp1c_nn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg hp_pos.le _
        have h2 : ((vs.length : ℝ) + ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ)) *
              (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) =
            ((1 + (1 - P.s' ^ P.c) / 2) * P.s' ^ P.c) * (vs.length : ℝ) ^ (1 + P.c) := by
          rw [← hp_split]; ring
        have h3 := mul_le_mul_of_nonneg_right hcoef hp1c_nn
        linarith
      have hC_ge2 : 1 ≤ P.powSumConst * ((1 - P.s' ^ P.c) / 2) := by
        have hge : 2 / (1 - P.s' ^ P.c) ≤ P.powSumConst := le_max_right _ _
        have hmul := (div_le_iff₀ h1ms).mp hge
        linarith
      have hp1c_nn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg hp_pos.le _
      have hC_step : P.powSumConst * ((tl.size : ℝ) ^ (1 + P.c) + (tr.size : ℝ) ^ (1 + P.c)) ≤
          P.powSumConst * (((1 + P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c)) :=
        mul_le_mul_of_nonneg_left hsum_pow hC_pos.le
      have hC2_mul : (vs.length : ℝ) ^ (1 + P.c) ≤
          P.powSumConst * ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hC_ge2 hp1c_nn
      rw [SepTree.size_node]
      simp only [SepTree.powSum]
      linarith

end PowerSumRecurrence

/-! ### Local Indexing, Tree Remapping & Separator Reconciliation -/

section LocalizeAndReconcile

/-- Pure lookup of a global vertex `v : Fin n` in the temporary local index table `pos`. -/
@[expose] def lookupPos {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n) (v : Fin n) : Fin p :=
  match vget pos v with
  | some k => if h : k < p then ⟨k, h⟩ else ⟨0, hp⟩
  | none => ⟨0, hp⟩

theorem lookupPos_eq_some {n p : ℕ} {hp : 0 < p} {pos : Vector (Option ℕ) n} {v : Fin n} {k : ℕ}
    (hv : vget pos v = some k) (hk : k < p) :
    lookupPos hp pos v = ⟨k, hk⟩ := by
  simp [lookupPos, hv, hk]

/-- Populate `pos[vs[i]] := some i.val` in `O(|vs|)` steps. -/
def markPosM {R Q : Type} {n : ℕ} (vs : List (Fin n)) (pos : Vector (Option ℕ) n) :
    RealM R Q (Vector (Option ℕ) n) :=
  forFinM vs.length pos fun i acc ↦ pure (vset acc (vs[i.val]'i.isLt) (some i.val))

/-- Clear `pos[vs[i]] := none` in `O(|vs|)` steps. -/
def clearPosM {R Q : Type} {n : ℕ} (vs : List (Fin n)) (pos : Vector (Option ℕ) n) :
    RealM R Q (Vector (Option ℕ) n) :=
  forFinM vs.length pos fun i acc ↦ pure (vset acc (vs[i.val]'i.isLt) none)

/-- Remap a list of global vertices into `Fin p` using `pos`, charging one `.step` per element. -/
def remapListM {R Q : Type} {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n) :
    List (Fin n) → RealM R Q (List (Fin p))
  | [] => pure []
  | v :: rest => do
    let _ ← rStep
    let rest' ← remapListM hp pos rest
    pure (lookupPos hp pos v :: rest')

/-- Remap every vertex list in a separator tree `T` into `Fin p` using `pos`. -/
def remapSepTreeM {R Q : Type} {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n) :
    SepTree (Fin n) → RealM R Q (SepTree (Fin p))
  | .leaf vs => do
    let vs' ← remapListM hp pos vs
    pure (.leaf vs')
  | .node vs l r s tl tr => do
    let vs' ← remapListM hp pos vs
    let l' ← remapListM hp pos l
    let r' ← remapListM hp pos r
    let s' ← remapListM hp pos s
    let tl' ← remapSepTreeM hp pos tl
    let tr' ← remapSepTreeM hp pos tr
    pure (.node vs' l' r' s' tl' tr')

/-- Intermediate state while merging left and right dual potentials across a separator. -/
structure ReconcileDualState (R : Type) (p : ℕ) where
  /-- Optional dual value imported from the left child subproblem. -/
  dualLOpt : Vector (Option R) p
  /-- Reconciled dual potential taking the minimum on shared separator vertices. -/
  dual0 : Vector R p
  /-- Flag indicating whether the left child supplied the minimum dual at each vertex. -/
  keepL : Vector Bool p
  /-- Flag indicating whether the right child supplied the minimum dual at each vertex. -/
  keepR : Vector Bool p

/-- Left-child dual initialization step for vertex `i : Fin tlVerts.length`. -/
def reconcileDualLStepM {R Q : Type} {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (tlVerts : List (Fin n)) (stL : BipartiteMatchState R tlVerts.length)
    (i : Fin tlVerts.length) (acc : ReconcileDualState R p) :
    RealM R Q (ReconcileDualState R p) :=
  let u := lookupPos hp pos (tlVerts[i.val]'i.isLt)
  let dL := vget stL.dual i
  pure { acc with dualLOpt := vset acc.dualLOpt u (some dL), dual0 := vset acc.dual0 u dL }

/-- Right-child dual reconciliation step for vertex `j : Fin trVerts.length`. -/
def reconcileDualRStepM {Q : Type} {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (trVerts : List (Fin n)) (stR : BipartiteMatchState ℝ trVerts.length)
    (j : Fin trVerts.length) (acc : ReconcileDualState ℝ p) :
    RealM ℝ Q (ReconcileDualState ℝ p) :=
  let u := lookupPos hp pos (trVerts[j.val]'j.isLt)
  let dR := vget stR.dual j
  match vget acc.dualLOpt u with
  | none => pure { acc with dual0 := vset acc.dual0 u dR }
  | some dL => do
    let le ← rLe dL dR
    if le then
      pure { acc with dual0 := vset acc.dual0 u dL, keepR := vset acc.keepR u false }
    else
      pure { acc with dual0 := vset acc.dual0 u dR, keepL := vset acc.keepL u false }

/-- Single kept-edge insertion step for either subproblem matching (`L` or `R`). -/
def reconcileMateStepM {R Q : Type} {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (subVerts : List (Fin n)) (mate : Vector (Option (Fin subVerts.length)) subVerts.length)
    (keep : Vector Bool p) (i : Fin subVerts.length) (acc : Vector (Option (Fin p)) p) :
    RealM R Q (Vector (Option (Fin p)) p) :=
  match vget mate i with
  | none => pure acc
  | some i' =>
    let u := lookupPos hp pos (subVerts[i.val]'i.isLt)
    let v := lookupPos hp pos (subVerts[i'.val]'i'.isLt)
    if vget keep u = true then
      if vget keep v = true then pure (vset acc u (some v)) else pure acc
    else pure acc

/-- Reconcile subproblem matchings and duals `(stL, stR)` on `G[L ∪ S]` and `G[R ∪ S]` into a
valid matching and dual system on `Fin p` (`main.tex:417`). -/
def reconcileSepM {Q : Type} {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (tlVerts : List (Fin n)) (stL : BipartiteMatchState ℝ tlVerts.length)
    (trVerts : List (Fin n)) (stR : BipartiteMatchState ℝ trVerts.length) :
    RealM ℝ Q (BipartiteMatchState ℝ p) := do
  let initD : ReconcileDualState ℝ p :=
    { dualLOpt := Vector.replicate p none
      dual0 := Vector.replicate p 0
      keepL := Vector.replicate p true
      keepR := Vector.replicate p true }
  let d1 ← forFinM tlVerts.length initD (reconcileDualLStepM hp pos tlVerts stL)
  let d2 ← forFinM trVerts.length d1 (reconcileDualRStepM hp pos trVerts stR)
  let m1 ← forFinM tlVerts.length (Vector.replicate p none)
    (reconcileMateStepM hp pos tlVerts stL.mate d2.keepL)
  let m2 ← forFinM trVerts.length m1
    (reconcileMateStepM hp pos trVerts stR.mate d2.keepR)
  pure ⟨m2, d2.dual0⟩

end LocalizeAndReconcile

/-! ### Correctness & Cost of Localization and Reconciliation -/

section LocalizeProofs

variable {Q : Type} (inp : Q → ℝ)

theorem eval_markPosM {n : ℕ} (vs : List (Fin n)) (hnd : vs.Nodup)
    (pos : Vector (Option ℕ) n) (hpos0 : ∀ x, vget pos x = none) :
    (∀ i : Fin vs.length,
      vget ((markPosM (R := ℝ) (Q := Q) vs pos).eval (RealOp.honest inp)) (vs[i.val]'i.isLt) =
        some i.val) ∧
    (∀ x : Fin n, x ∉ vs →
      vget ((markPosM (R := ℝ) (Q := Q) vs pos).eval (RealOp.honest inp)) x = none) := by
  classical
  have hinv : ∀ x : Fin n,
      vget ((markPosM (R := ℝ) (Q := Q) vs pos).eval (RealOp.honest inp)) x =
        if h : ∃ i : Fin vs.length, i.val < vs.length ∧ vs[i.val]'i.isLt = x then
          some (Classical.choose h).val
        else none := by
    unfold markPosM
    refine eval_forFinM_inv (Q := Q) inp (P := fun k acc ↦ ∀ x : Fin n,
      vget acc x =
        if h : ∃ i : Fin vs.length, i.val < k ∧ vs[i.val]'i.isLt = x then
          some (Classical.choose h).val
        else none) (fun x ↦ by simp [hpos0 x]) (fun j acc ih x ↦ ?_)
    rw [FreeM.eval_pure]
    by_cases hxj : x = vs[j.val]'j.isLt
    · subst hxj
      rw [vget_vset_self]
      have hex : ∃ i : Fin vs.length, i.val < j.val + 1 ∧ vs[i.val]'i.isLt = vs[j.val]'j.isLt :=
        ⟨j, by omega, rfl⟩
      rw [dite_eq_left hex]
      have hch := (Classical.choose_spec hex).2
      have hjeq : (Classical.choose hex).val = j.val :=
        (List.Nodup.getElem_inj_iff hnd).mp hch
      rw [hjeq]
    · rw [vget_vset_ne _ _ (Ne.symm hxj), ih x]
      by_cases h1 : ∃ i : Fin vs.length, i.val < j.val ∧ vs[i.val]'i.isLt = x
      · have h2 : ∃ i : Fin vs.length, i.val < j.val + 1 ∧ vs[i.val]'i.isLt = x := by
          obtain ⟨i, hi, heq⟩ := h1; exact ⟨i, by omega, heq⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 1
        exact (List.Nodup.getElem_inj_iff hnd).mp
          ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
      · have h2 : ¬ ∃ i : Fin vs.length, i.val < j.val + 1 ∧ vs[i.val]'i.isLt = x := by
          rintro ⟨i, hi, heq⟩
          by_cases hij : i.val = j.val
          · exact hxj (heq.symm.trans (by congr 1))
          · exact h1 ⟨i, by omega, heq⟩
        rw [dite_eq_right h1, dite_eq_right h2]
  constructor
  · intro i
    rw [hinv]
    have hex : ∃ j : Fin vs.length, j.val < vs.length ∧ vs[j.val]'j.isLt = vs[i.val]'i.isLt :=
      ⟨i, i.isLt, rfl⟩
    rw [dite_eq_left hex]
    congr 1
    exact (List.Nodup.getElem_inj_iff hnd).mp (Classical.choose_spec hex).2
  · intro x hx
    rw [hinv]
    have hno : ¬ ∃ j : Fin vs.length, j.val < vs.length ∧ vs[j.val]'j.isLt = x := by
      rintro ⟨j, _, rfl⟩; exact hx (List.getElem_mem j.isLt)
    rw [dite_eq_right hno]

theorem eval_clearPosM {n : ℕ} (vs : List (Fin n)) (pos : Vector (Option ℕ) n)
    (hout : ∀ x : Fin n, x ∉ vs → vget pos x = none) :
    ∀ x : Fin n,
      vget ((clearPosM (R := ℝ) (Q := Q) vs pos).eval (RealOp.honest inp)) x = none := by
  have hinv : ∀ x : Fin n,
      (x ∉ vs ∨ ∃ i : Fin vs.length, i.val < vs.length ∧ vs[i.val]'i.isLt = x) →
      vget ((clearPosM (R := ℝ) (Q := Q) vs pos).eval (RealOp.honest inp)) x = none := by
    unfold clearPosM
    refine eval_forFinM_inv (Q := Q) inp (P := fun k acc ↦ ∀ x : Fin n,
      (x ∉ vs ∨ ∃ i : Fin vs.length, i.val < k ∧ vs[i.val]'i.isLt = x) → vget acc x = none)
      (fun x hx ↦ by
        rcases hx with h | ⟨_, h0, _⟩
        · exact hout x h
        · omega)
      (fun j acc ih x hx ↦ by
        rw [FreeM.eval_pure]
        by_cases hxj : x = vs[j.val]'j.isLt
        · subst hxj; rw [vget_vset_self]
        · rw [vget_vset_ne _ _ (Ne.symm hxj)]
          refine ih x ?_
          rcases hx with h | ⟨i, hi, heq⟩
          · exact Or.inl h
          · right
            refine ⟨i, ?_, heq⟩
            by_cases hij : i.val = j.val
            · exact absurd (heq.symm.trans (by congr 1)) hxj
            · omega)
  intro x
  refine hinv x ?_
  by_cases hmem : x ∈ vs
  · right
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨k, hk⟩, hk, rfl⟩
  · exact Or.inl hmem

theorem cost_markPosM {n : ℕ} (vs : List (Fin n)) (pos : Vector (Option ℕ) n) :
    (markPosM (R := ℝ) (Q := Q) vs pos).countQueries (RealOp.honest inp) ≤ vs.length := by
  unfold markPosM
  simpa using cost_forFinM_le (Q := Q) inp (B := 0) (fun _ _ ↦ by simp)

theorem cost_clearPosM {n : ℕ} (vs : List (Fin n)) (pos : Vector (Option ℕ) n) :
    (clearPosM (R := ℝ) (Q := Q) vs pos).countQueries (RealOp.honest inp) ≤ vs.length := by
  unfold clearPosM
  simpa using cost_forFinM_le (Q := Q) inp (B := 0) (fun _ _ ↦ by simp)

theorem eval_remapListM {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (L : List (Fin n)) :
    (remapListM (R := ℝ) (Q := Q) hp pos L).eval (RealOp.honest inp) =
      L.map (lookupPos hp pos) := by
  induction L with
  | nil => simp [remapListM]
  | cons v rest ih => simp [remapListM, ih]

theorem cost_remapListM {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (L : List (Fin n)) :
    (remapListM (R := ℝ) (Q := Q) hp pos L).countQueries (RealOp.honest inp) = L.length := by
  induction L with
  | nil => simp [remapListM]
  | cons v rest ih =>
    simp only [remapListM, FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_pure,
      List.length_cons, ih]
    omega

theorem eval_remapSepTreeM {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (T : SepTree (Fin n)) :
    (remapSepTreeM (R := ℝ) (Q := Q) hp pos T).eval (RealOp.honest inp) =
      T.map (lookupPos hp pos) := by
  induction T with
  | leaf vs => simp [remapSepTreeM, eval_remapListM]
  | node vs l r s tl tr ihl ihr => simp [remapSepTreeM, eval_remapListM, ihl, ihr]

theorem cost_remapSepTreeM {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (T : SepTree (Fin n)) :
    (remapSepTreeM (R := ℝ) (Q := Q) hp pos T).countQueries (RealOp.honest inp) =
      T.listSizeSum := by
  induction T with
  | leaf vs => simp [remapSepTreeM, SepTree.listSizeSum, cost_remapListM]
  | node vs l r s tl tr ihl ihr =>
    simp only [remapSepTreeM, SepTree.listSizeSum, FreeM.countQueries_bind,
      FreeM.countQueries_pure, cost_remapListM, ihl, ihr]
    omega

theorem cloneCount_map {V W : Type} (f : V → W) (T : SepTree V) :
    (T.map f).cloneCount = T.cloneCount := by
  induction T with
  | leaf vs => rw [SepTree.map_leaf, SepTree.cloneCount_leaf, SepTree.cloneCount_leaf]; simp
  | node vs l r s tl tr ihl ihr =>
    rw [SepTree.map_node, SepTree.cloneCount_node, SepTree.cloneCount_node, ihl, ihr]; simp

private theorem isSepHierarchyOn_map_subset {n p : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {U : Finset (Fin n)} (f : Fin p → Fin n) (g : Fin n → Fin p)
    (hfg : ∀ v ∈ U, f (g v) = v) :
    ∀ {U' : Finset (Fin n)} {T' : SepTree (Fin n)},
      IsSepHierarchyOn G P U' T' → U' ⊆ U →
      IsSepHierarchyOn (G.comap f) P (U'.image g) (T'.map g) := by
  have hginj : Set.InjOn g U := fun x hx y hy hxy ↦ by
    rw [← hfg x hx, ← hfg y hy, hxy]
  intro U' T' h hsub
  induction h with
  | @leaf U' vs hnd hset hsmall =>
    rw [SepTree.map_leaf]
    have hnd' : (vs.map g).Nodup := hnd.map_on fun x hx y hy hxy ↦
      hginj (hsub (hset ▸ List.mem_toFinset.mpr hx)) (hsub (hset ▸ List.mem_toFinset.mpr hy)) hxy
    refine IsSepHierarchyOn.leaf hnd' ?_ (by simpa using hsmall)
    ext w
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, ← hset]
  | @node U' vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    rw [SepTree.map_node]
    have hl_sub : l.toFinset ⊆ U := fun x hx ↦
      hsub (hunion ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hr_sub : r.toFinset ⊆ U := fun x hx ↦
      hsub (hunion ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hs_sub : s.toFinset ⊆ U := fun x hx ↦
      hsub (hunion ▸ Finset.mem_union_right _ hx)
    have hnd_of : ∀ {A : List (Fin n)}, A.Nodup → A.toFinset ⊆ U → (A.map g).Nodup :=
      fun hA hAsub ↦ hA.map_on fun x hx y hy hxy ↦
        hginj (hAsub (List.mem_toFinset.mpr hx)) (hAsub (List.mem_toFinset.mpr hy)) hxy
    have hdisj_of : ∀ {A B : List (Fin n)}, A.toFinset ⊆ U → B.toFinset ⊆ U →
        Disjoint A.toFinset B.toFinset → Disjoint (A.map g).toFinset (B.map g).toFinset := by
      intro A B hAs hBs hd
      rw [Finset.disjoint_left]
      intro w hwA hwB
      rw [List.mem_toFinset, List.mem_map] at hwA hwB
      obtain ⟨a, ha, rfl⟩ := hwA
      obtain ⟨b, hb, heq⟩ := hwB
      have hab : a = b := hginj (hAs (List.mem_toFinset.mpr ha)) (hBs (List.mem_toFinset.mpr hb))
        heq.symm
      subst hab
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
    have hvs_sub : vs.toFinset ⊆ U := hset ▸ hsub
    refine IsSepHierarchyOn.node (hnd_of hnd hvs_sub) ?_ (hnd_of hl_nd hl_sub)
      (hnd_of hr_nd hr_sub) (hnd_of hs_nd hs_sub)
      (hdisj_of hl_sub hr_sub hlr) (hdisj_of hl_sub hs_sub hls) (hdisj_of hr_sub hs_sub hrs)
      ?_ ?_ (by simpa using hbig) (by simpa using hl_le) (by simpa using hr_le)
      (by simpa using hs_le) ?_ ?_
    · ext w; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, ← hset]
    · rw [← hunion, Finset.image_union, Finset.image_union]
      ext w; simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image]
    · intro u hu v hv hadj
      simp only [List.mem_map] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      rw [SimpleGraph.comap_adj, hfg a (hl_sub (List.mem_toFinset.mpr ha)),
        hfg b (hr_sub (List.mem_toFinset.mpr hb))] at hadj
      exact hsep a ha b hb hadj
    · rw [Finset.image_union] at ihl; convert ihl (Finset.union_subset hl_sub hs_sub) using 1
      ext w; simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image]
    · rw [Finset.image_union] at ihr; convert ihr (Finset.union_subset hr_sub hs_sub) using 1
      ext w; simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image]

/-- Restricting a separator hierarchy on `U ⊆ Fin n` along a bijection `f : Fin p → U` yields a
valid `IsSepHierarchy` on `Fin p`. -/
theorem isSepHierarchy_map_subset {n p : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {U : Finset (Fin n)} {T : SepTree (Fin n)} (h : IsSepHierarchyOn G P U T)
    (f : Fin p → Fin n) (g : Fin n → Fin p)
    (hfU : ∀ i : Fin p, f i ∈ U) (hgf : ∀ i : Fin p, g (f i) = i)
    (hfg : ∀ v ∈ U, f (g v) = v) :
    IsSepHierarchy (G.comap f) P (T.map g) := by
  rw [isSepHierarchy_iff]
  have h1 := isSepHierarchyOn_map_subset f g hfg h (Finset.Subset.refl U)
  convert h1 using 1
  ext i
  simp only [Finset.mem_univ, Finset.mem_image, true_iff]
  exact ⟨f i, hfU i, hgf i⟩

theorem cost_reconcileSepM {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (tlVerts : List (Fin n)) (stL : BipartiteMatchState ℝ tlVerts.length)
    (trVerts : List (Fin n)) (stR : BipartiteMatchState ℝ trVerts.length) :
    (reconcileSepM (Q := Q) hp pos tlVerts stL trVerts stR).countQueries (RealOp.honest inp) ≤
      2 * tlVerts.length + 3 * trVerts.length := by
  unfold reconcileSepM
  simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  set initD : ReconcileDualState ℝ p :=
    { dualLOpt := Vector.replicate p none, dual0 := Vector.replicate p 0
      keepL := Vector.replicate p true, keepR := Vector.replicate p true }
  have h1 : (forFinM (Q := Q) tlVerts.length initD
      (reconcileDualLStepM hp pos tlVerts stL)).countQueries (RealOp.honest inp) ≤
      tlVerts.length := by
    simpa using cost_forFinM_le (Q := Q) inp (B := 0) (init := initD)
      (f := reconcileDualLStepM hp pos tlVerts stL) (fun _ _ ↦ by simp [reconcileDualLStepM])
  set d1 := (forFinM (Q := Q) tlVerts.length initD
    (reconcileDualLStepM hp pos tlVerts stL)).eval (RealOp.honest inp)
  have h2 : (forFinM (Q := Q) trVerts.length d1
      (reconcileDualRStepM hp pos trVerts stR)).countQueries (RealOp.honest inp) ≤
      trVerts.length * 2 := by
    refine cost_forFinM_le (Q := Q) inp (B := 1) (init := d1)
      (f := reconcileDualRStepM hp pos trVerts stR) fun j acc ↦ ?_
    dsimp only [reconcileDualRStepM]
    cases vget acc.dualLOpt (lookupPos hp pos (trVerts[j.val]'j.isLt)) with
    | none => simp
    | some dL =>
      dsimp only
      rw [FreeM.countQueries_bind, cost_rLe]
      split_ifs <;> simp
  set d2 := (forFinM (Q := Q) trVerts.length d1
    (reconcileDualRStepM hp pos trVerts stR)).eval (RealOp.honest inp)
  have h3 : (forFinM (Q := Q) tlVerts.length (Vector.replicate p none)
      (reconcileMateStepM hp pos tlVerts stL.mate d2.keepL)).countQueries (RealOp.honest inp) ≤
      tlVerts.length := by
    refine (cost_forFinM_le (Q := Q) inp (B := 0) (init := Vector.replicate p none)
      (f := reconcileMateStepM hp pos tlVerts stL.mate d2.keepL) fun i acc ↦ ?_).trans (by omega)
    unfold reconcileMateStepM
    cases vget stL.mate i with
    | none => simp
    | some i' => dsimp only; split_ifs <;> simp
  set m1 := (forFinM (Q := Q) tlVerts.length (Vector.replicate p none)
    (reconcileMateStepM hp pos tlVerts stL.mate d2.keepL)).eval (RealOp.honest inp)
  have h4 : (forFinM (Q := Q) trVerts.length m1
      (reconcileMateStepM hp pos trVerts stR.mate d2.keepR)).countQueries (RealOp.honest inp) ≤
      trVerts.length := by
    refine (cost_forFinM_le (Q := Q) inp (B := 0) (init := m1)
      (f := reconcileMateStepM hp pos trVerts stR.mate d2.keepR) fun j acc ↦ ?_).trans (by omega)
    unfold reconcileMateStepM
    cases vget stR.mate j with
    | none => simp
    | some j' => dsimp only; split_ifs <;> simp
  omega

/-- Parameterized specification for one pass of `reconcileMateStepM`. -/
private theorem eval_reconcileMateLoop {n p : ℕ} (hp : 0 < p) (pos : Vector (Option ℕ) n)
    (subVerts : List (Fin n)) (mate : Vector (Option (Fin subVerts.length)) subVerts.length)
    (keep : Vector Bool p) (init : Vector (Option (Fin p)) p)
    (hinj : Function.Injective (fun i : Fin subVerts.length ↦
      lookupPos hp pos (subVerts[i.val]'i.isLt))) :
    let idx : Fin subVerts.length → Fin p := fun i ↦ lookupPos hp pos (subVerts[i.val]'i.isLt)
    let out := (forFinM (Q := Q) subVerts.length init
      (reconcileMateStepM hp pos subVerts mate keep)).eval (RealOp.honest inp)
    (∀ i i', vget mate i = some i' → vget keep (idx i) = true → vget keep (idx i') = true →
      vget out (idx i) = some (idx i')) ∧
    (∀ u v, vget out u = some v →
      (∃ (i : Fin subVerts.length) (i' : Fin subVerts.length),
        idx i = u ∧ idx i' = v ∧ vget mate i = some i' ∧
        vget keep (idx i) = true ∧ vget keep (idx i') = true) ∨
      vget init u = some v) ∧
    (∀ u, (∀ i, idx i = u → vget keep (idx i) = false) → vget out u = vget init u) := by
  set idx : Fin subVerts.length → Fin p := fun i ↦ lookupPos hp pos (subVerts[i.val]'i.isLt)
  have hinv :
      (∀ u : Fin p,
        (∀ i : Fin subVerts.length, i.val < subVerts.length → ∀ i', idx i = u →
          vget mate i = some i' → vget keep (idx i) = true → vget keep (idx i') = true →
          vget ((forFinM (Q := Q) subVerts.length init
            (reconcileMateStepM hp pos subVerts mate keep)).eval (RealOp.honest inp)) u =
              some (idx i')) ∧
        (∀ v, vget ((forFinM (Q := Q) subVerts.length init
            (reconcileMateStepM hp pos subVerts mate keep)).eval (RealOp.honest inp)) u = some v →
          (∃ (i : Fin subVerts.length) (i' : Fin subVerts.length), i.val < subVerts.length ∧
            idx i = u ∧ idx i' = v ∧ vget mate i = some i' ∧
            vget keep (idx i) = true ∧ vget keep (idx i') = true) ∨
          vget init u = some v) ∧
        ((∀ i : Fin subVerts.length, i.val < subVerts.length → idx i = u →
            vget keep (idx i) = false) →
          vget ((forFinM (Q := Q) subVerts.length init
            (reconcileMateStepM hp pos subVerts mate keep)).eval (RealOp.honest inp)) u =
              vget init u)) := by
    refine eval_forFinM_inv (Q := Q) inp (init := init)
      (f := reconcileMateStepM hp pos subVerts mate keep)
      (P := fun k acc ↦ ∀ u : Fin p,
        (∀ i : Fin subVerts.length, i.val < k → ∀ i', idx i = u →
          vget mate i = some i' → vget keep (idx i) = true → vget keep (idx i') = true →
          vget acc u = some (idx i')) ∧
        (∀ v, vget acc u = some v →
          (∃ (i : Fin subVerts.length) (i' : Fin subVerts.length), i.val < k ∧
            idx i = u ∧ idx i' = v ∧ vget mate i = some i' ∧
            vget keep (idx i) = true ∧ vget keep (idx i') = true) ∨
          vget init u = some v) ∧
        ((∀ i : Fin subVerts.length, i.val < k → idx i = u → vget keep (idx i) = false) →
          vget acc u = vget init u))
      (fun u ↦ ⟨fun _ h0 _ _ _ _ _ ↦ by omega, fun _ hv ↦ Or.inr hv, fun _ ↦ rfl⟩)
      (fun j acc ih u ↦ by
        obtain ⟨ih1, ih2, ih3⟩ := ih u
        unfold reconcileMateStepM
        cases hm : vget mate j with
        | none =>
          dsimp only; rw [FreeM.eval_pure]
          refine ⟨fun i hik i' hiu hmi hk1 hk2 ↦ ?_, fun v hv ↦ ?_,
            fun hno ↦ ih3 fun i hik ↦ hno i (by omega)⟩
          · have hij : i ≠ j := fun h ↦ by rw [h, hm] at hmi; simp at hmi
            exact ih1 i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega)
              i' hiu hmi hk1 hk2
          · rcases ih2 v hv with ⟨i, i', hik, hrest⟩ | h0
            · exact Or.inl ⟨i, i', by omega, hrest⟩
            · exact Or.inr h0
        | some j' =>
          dsimp only
          by_cases hkj : vget keep (idx j) = true
          · rw [ite_eq_left hkj]
            by_cases hkj' : vget keep (idx j') = true
            · rw [ite_eq_left hkj', FreeM.eval_pure]
              by_cases hju : idx j = u
              · subst hju
                refine ⟨fun i _ i' hiu hmi _ _ ↦ ?_, fun v hv ↦ ?_, fun hno ↦ ?_⟩
                · have hij : i = j := hinj hiu; subst hij
                  rw [hm] at hmi; cases Option.some.inj hmi
                  change vget (vset acc (idx i) (some (idx j'))) (idx i) = some (idx j')
                  rw [vget_vset_self]
                · change vget (vset acc (idx j) (some (idx j'))) (idx j) = some v at hv
                  rw [vget_vset_self] at hv; cases Option.some.inj hv
                  exact Or.inl ⟨j, j', by omega, rfl, rfl, hm, hkj, hkj'⟩
                · have hf := hno j (by omega) rfl
                  rw [hkj] at hf; simp at hf
              · have hvset : vget (vset acc (idx j) (some (idx j'))) u = vget acc u :=
                  vget_vset_ne _ _ hju
                refine ⟨fun i hik i' hiu hmi hk1 hk2 ↦ ?_, fun v hv ↦ ?_, fun hno ↦ ?_⟩
                · change vget (vset acc (idx j) (some (idx j'))) u = _
                  rw [hvset]
                  have hij : i ≠ j := fun h ↦ hju (h ▸ hiu)
                  exact ih1 i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega)
                    i' hiu hmi hk1 hk2
                · change vget (vset acc (idx j) (some (idx j'))) u = some v at hv
                  rw [hvset] at hv
                  rcases ih2 v hv with ⟨i, i', hik, hrest⟩ | h0
                  · exact Or.inl ⟨i, i', by omega, hrest⟩
                  · exact Or.inr h0
                · change vget (vset acc (idx j) (some (idx j'))) u = _
                  rw [hvset]; exact ih3 fun i hik ↦ hno i (by omega)
            · rw [ite_eq_right hkj', FreeM.eval_pure]
              refine ⟨fun i hik i' hiu hmi hk1 hk2 ↦ ?_, fun v hv ↦ ?_,
                fun hno ↦ ih3 fun i hik ↦ hno i (by omega)⟩
              · have hij : i ≠ j := fun h ↦ by
                  subst h; rw [hm] at hmi; cases Option.some.inj hmi; exact hkj' hk2
                exact ih1 i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega)
                  i' hiu hmi hk1 hk2
              · rcases ih2 v hv with ⟨i, i', hik, hrest⟩ | h0
                · exact Or.inl ⟨i, i', by omega, hrest⟩
                · exact Or.inr h0
          · rw [ite_eq_right hkj, FreeM.eval_pure]
            refine ⟨fun i hik i' hiu hmi hk1 hk2 ↦ ?_, fun v hv ↦ ?_,
              fun hno ↦ ih3 fun i hik ↦ hno i (by omega)⟩
            · have hij : i ≠ j := fun h ↦ by subst h; exact hkj hk1
              exact ih1 i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega)
                i' hiu hmi hk1 hk2
            · rcases ih2 v hv with ⟨i, i', hik, hrest⟩ | h0
              · exact Or.inl ⟨i, i', by omega, hrest⟩
              · exact Or.inr h0)
  refine ⟨fun i i' hmi hk1 hk2 ↦ (hinv (idx i)).1 i i.isLt i' rfl hmi hk1 hk2,
    fun u v hv ↦ ?_, fun u hno ↦ (hinv u).2.2 fun i _ ↦ hno i⟩
  rcases (hinv u).2.1 v hv with ⟨i, i', _, hrest⟩ | h0
  · exact Or.inl ⟨i, i', hrest⟩
  · exact Or.inr h0

/-- Restrict a matching on `Fin p` to a subproblem indexed via `idx : Fin m → Fin p`. -/
private noncomputable def restrictMatching {p m : ℕ} (idx : Fin m → Fin p)
    (mate' : Vector (Option (Fin p)) p) : Vector (Option (Fin m)) m := by
  classical
  exact Vector.ofFn fun i ↦
    match vget mate' (idx i) with
    | none => none
    | some v => if hv : ∃ i', idx i' = v then some (Classical.choose hv) else none

/-- Restricting a valid matching along an injective map yields a valid induced matching. -/
private theorem restrictMatching_valid {p m : ℕ} {G : SimpleGraph (Fin p)}
    (idx : Fin m → Fin p) (hinj : Function.Injective idx)
    (mate' : Vector (Option (Fin p)) p) (hmate' : IsValidMatching G mate') :
    IsValidMatching (G.comap idx) (restrictMatching idx mate') := by
  classical
  refine ⟨fun i₁ i₂ h12 ↦ ?_, fun i₁ i₂ h12 ↦ ?_⟩
  · unfold restrictMatching at h12 ⊢
    rw [vget, Vector.getElem_ofFn] at h12 ⊢
    cases hm : vget mate' (idx i₁) with
    | none => rw [hm] at h12; simp at h12
    | some v =>
      rw [hm] at h12; dsimp only at h12
      by_cases hv : ∃ i', idx i' = v
      · rw [dite_eq_left hv] at h12
        have hv_eq : idx i₂ = v := (Option.some.inj h12) ▸ Classical.choose_spec hv
        have hsym := hmate'.1 (idx i₁) v hm
        rw [← hv_eq] at hsym; rw [hsym]; dsimp only
        have hex : ∃ i', idx i' = idx i₁ := ⟨i₁, rfl⟩
        rw [dite_eq_left hex]; congr 1; exact hinj (Classical.choose_spec hex)
      · rw [dite_eq_right hv] at h12; simp at h12
  · unfold restrictMatching at h12
    rw [vget, Vector.getElem_ofFn] at h12
    cases hm : vget mate' (idx i₁) with
    | none => rw [hm] at h12; simp at h12
    | some v =>
      rw [hm] at h12; dsimp only at h12
      by_cases hv : ∃ i', idx i' = v
      · rw [dite_eq_left hv] at h12
        have hv_eq : idx i₂ = v := (Option.some.inj h12) ▸ Classical.choose_spec hv
        have hadj := hmate'.2 (idx i₁) v hm
        rw [← hv_eq] at hadj; exact hadj
      · rw [dite_eq_right hv] at h12; simp at h12

/-- Each dropped matched edge of a subproblem contributes a distinct separator vertex whose keep
flag is `false`. -/
private theorem dropped_edges_card_le {p m : ℕ} {G : SimpleGraph (Fin m)}
    {side : Fin p → Bool} (idx : Fin m → Fin p) (hinj : Function.Injective idx)
    (hBip : ∀ i j, G.Adj i j → side (idx i) ≠ side (idx j))
    (mate : Vector (Option (Fin m)) m) (hval : IsValidMatching G mate)
    (keep : Vector Bool p) (S : Finset (Fin p))
    (hfalse_mem : ∀ i, vget keep (idx i) = false → idx i ∈ S) :
    (Finset.univ.filter fun i : Fin m ↦
      side (idx i) = false ∧ ∃ i', vget mate i = some i' ∧
        (vget keep (idx i) = false ∨ vget keep (idx i') = false)).card ≤
    (S.filter fun u : Fin p ↦ vget keep u = false).card := by
  classical
  let drop : Fin m → Fin p := fun i ↦
    if vget keep (idx i) = false then idx i
    else match vget mate i with | some i' => idx i' | none => idx i
  refine Finset.card_le_card_of_injOn drop (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
  · simp only [Finset.mem_coe] at hi ⊢
    obtain ⟨_, _, i', hmi, hdrop⟩ := Finset.mem_filter.mp hi
    by_cases h1 : vget keep (idx i) = false
    · have hd : drop i = idx i := by simp [drop, h1]
      rw [hd]; exact Finset.mem_filter.mpr ⟨hfalse_mem i h1, h1⟩
    · have h2 : vget keep (idx i') = false := hdrop.resolve_left h1
      have hd : drop i = idx i' := by simp [drop, h1, hmi]
      rw [hd]; exact Finset.mem_filter.mpr ⟨hfalse_mem i' h2, h2⟩
  · simp only [Finset.mem_coe] at hi₁ hi₂
    obtain ⟨_, hs1, i₁', hm1', _⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨_, hs2, i₂', hm2', _⟩ := Finset.mem_filter.mp hi₂
    have hs1' : side (idx i₁') = true := by
      have hne := hBip i₁ i₁' (hval.2 i₁ i₁' hm1')
      rw [hs1] at hne; cases h : side (idx i₁') <;> simp_all
    have hs2' : side (idx i₂') = true := by
      have hne := hBip i₂ i₂' (hval.2 i₂ i₂' hm2')
      rw [hs2] at hne; cases h : side (idx i₂') <;> simp_all
    dsimp only [drop] at heq
    by_cases h1 : vget keep (idx i₁) = false <;> by_cases h2 : vget keep (idx i₂) = false
    · rw [ite_eq_left h1, ite_eq_left h2] at heq; exact hinj heq
    · rw [ite_eq_left h1, ite_eq_right h2, hm2'] at heq
      have := congrArg side heq; rw [hs1, hs2'] at this; simp at this
    · rw [ite_eq_right h1, ite_eq_left h2, hm1'] at heq
      have := congrArg side heq; rw [hs1', hs2] at this; simp at this
    · rw [ite_eq_right h1, ite_eq_right h2, hm1', hm2'] at heq
      have hi'eq : i₁' = i₂' := hinj heq; subst hi'eq
      have hsym1 := hval.1 i₁ i₁' hm1'; have hsym2 := hval.1 i₂ i₁' hm2'
      rw [hsym1] at hsym2; exact Option.some.inj hsym2

/-- Exact correctness and cardinality-deficit bound for `reconcileSepM` (`main.tex:417, 440`). -/
theorem eval_reconcileSepM_spec {n : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {U : Finset (Fin n)} {vs l r s : List (Fin n)} {tl tr : SepTree (Fin n)}
    (hnode : IsSepHierarchyOn G P U (.node vs l r s tl tr))
    (hp : 0 < vs.length) (pos : Vector (Option ℕ) n)
    (hpos : ∀ i : Fin vs.length, vget pos (vs[i.val]'i.isLt) = some i.val)
    {side : Fin n → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin n → Fin n → Option ℝ}
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {stL : BipartiteMatchState ℝ tl.verts.length} {stR : BipartiteMatchState ℝ tr.verts.length}
    (hvalL : MatchDualValid (G.comap fun i : Fin tl.verts.length ↦ tl.verts[i.val]'i.isLt)
      (fun i j ↦ w (tl.verts[i.val]'i.isLt) (tl.verts[j.val]'j.isLt)) stL)
    (hmaxL : IsMaxCardMatching (G.comap fun i : Fin tl.verts.length ↦ tl.verts[i.val]'i.isLt)
      (fun i ↦ side (tl.verts[i.val]'i.isLt)) stL.mate)
    (hvalR : MatchDualValid (G.comap fun j : Fin tr.verts.length ↦ tr.verts[j.val]'j.isLt)
      (fun i j ↦ w (tr.verts[i.val]'i.isLt) (tr.verts[j.val]'j.isLt)) stR)
    (hmaxR : IsMaxCardMatching (G.comap fun j : Fin tr.verts.length ↦ tr.verts[j.val]'j.isLt)
      (fun j ↦ side (tr.verts[j.val]'j.isLt)) stR.mate) :
    let f : Fin vs.length → Fin n := fun i ↦ vs[i.val]'i.isLt
    let st0 := (reconcileSepM (Q := Q) hp pos tl.verts stL tr.verts stR).eval (RealOp.honest inp)
    MatchDualValid (G.comap f) (fun i j ↦ w (f i) (f j)) st0 ∧
    (∀ mate', IsValidMatching (G.comap f) mate' →
      matchCard (fun i ↦ side (f i)) mate' ≤
        matchCard (fun i ↦ side (f i)) st0.mate + s.length) := by
  classical
  cases hnode with
  | node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig _ _ _ htl htr =>
  set p := vs.length
  set f : Fin p → Fin n := fun i ↦ vs[i.val]'i.isLt
  set g : Fin n → Fin p := lookupPos hp pos
  set fL : Fin tl.verts.length → Fin n := fun i ↦ tl.verts[i.val]'i.isLt
  set fR : Fin tr.verts.length → Fin n := fun j ↦ tr.verts[j.val]'j.isLt
  have htl_nd : tl.verts.Nodup := htl.verts_nodup
  have htr_nd : tr.verts.Nodup := htr.verts_nodup
  have htl_set : tl.verts.toFinset = l.toFinset ∪ s.toFinset := htl.verts_toFinset
  have htr_set : tr.verts.toFinset = r.toFinset ∪ s.toFinset := htr.verts_toFinset
  have hgf : ∀ i : Fin p, g (f i) = i := fun i ↦ by
    dsimp only [g, f, lookupPos]; rw [hpos i]; dsimp only; rw [dite_eq_left i.isLt]
  have hfg : ∀ v ∈ U, f (g v) = v := fun v hv ↦ by
    have hv' : v ∈ vs := List.mem_toFinset.mp (hset ▸ hv)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv'
    exact congrArg f (hgf ⟨k, hk⟩)
  have hfL_inj : Function.Injective fL := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff htl_nd).mp h)
  have hfR_inj : Function.Injective fR := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff htr_nd).mp h)
  have hfL_mem : ∀ i, fL i ∈ U := fun i ↦ by
    have hm : fL i ∈ tl.verts.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
    rw [htl_set] at hm; rw [← hunion]
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ h2
  have hfR_mem : ∀ j, fR j ∈ U := fun j ↦ by
    have hm : fR j ∈ tr.verts.toFinset := List.mem_toFinset.mpr (List.getElem_mem j.isLt)
    rw [htr_set] at hm; rw [← hunion]
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    · exact Finset.mem_union_right _ h2
  have hgfL_inj : Function.Injective (fun i ↦ g (fL i)) := fun i₁ i₂ h ↦ by
    have := congrArg f h
    rw [hfg _ (hfL_mem i₁), hfg _ (hfL_mem i₂)] at this
    exact hfL_inj this
  have hgfR_inj : Function.Injective (fun j ↦ g (fR j)) := fun j₁ j₂ h ↦ by
    have := congrArg f h
    rw [hfg _ (hfR_mem j₁), hfg _ (hfR_mem j₂)] at this
    exact hfR_inj this
  -- Phase 1: left dual initialization
  set initD : ReconcileDualState ℝ p :=
    { dualLOpt := Vector.replicate p none, dual0 := Vector.replicate p 0
      keepL := Vector.replicate p true, keepR := Vector.replicate p true }
  set d1 := (forFinM (Q := Q) tl.verts.length initD
    (reconcileDualLStepM hp pos tl.verts stL)).eval (RealOp.honest inp)
  have hd1 : ∀ u : Fin p,
      vget d1.keepL u = true ∧ vget d1.keepR u = true ∧
      (∀ i, g (fL i) = u → vget d1.dualLOpt u = some (vget stL.dual i) ∧
        vget d1.dual0 u = vget stL.dual i) ∧
      ((∀ i, g (fL i) ≠ u) → vget d1.dualLOpt u = none ∧ vget d1.dual0 u = 0) := by
    have hinv : ∀ u : Fin p,
        vget d1.keepL u = true ∧ vget d1.keepR u = true ∧
        (∀ i : Fin tl.verts.length, i.val < tl.verts.length → g (fL i) = u →
          vget d1.dualLOpt u = some (vget stL.dual i) ∧ vget d1.dual0 u = vget stL.dual i) ∧
        ((∀ i : Fin tl.verts.length, i.val < tl.verts.length → g (fL i) ≠ u) →
          vget d1.dualLOpt u = none ∧ vget d1.dual0 u = 0) :=
      eval_forFinM_inv (Q := Q) inp (init := initD) (f := reconcileDualLStepM hp pos tl.verts stL)
        (P := fun k acc ↦ ∀ u : Fin p,
          vget acc.keepL u = true ∧ vget acc.keepR u = true ∧
          (∀ i : Fin tl.verts.length, i.val < k → g (fL i) = u →
            vget acc.dualLOpt u = some (vget stL.dual i) ∧ vget acc.dual0 u = vget stL.dual i) ∧
          ((∀ i : Fin tl.verts.length, i.val < k → g (fL i) ≠ u) →
            vget acc.dualLOpt u = none ∧ vget acc.dual0 u = 0))
        (fun u ↦ ⟨by simp [initD], by simp [initD], fun _ h0 _ ↦ by omega,
          fun _ ↦ ⟨by simp [initD], by simp [initD]⟩⟩)
        (fun j acc ih u ↦ by
          dsimp only [reconcileDualLStepM]; rw [FreeM.eval_pure]
          obtain ⟨hkL, hkR, hsome, hnone⟩ := ih u
          refine ⟨hkL, hkR, ?_, ?_⟩
          · intro i hik hiu
            by_cases hij : i = j
            · subst hij; subst hiu
              exact ⟨vget_vset_self _ _ _, vget_vset_self _ _ _⟩
            · have hne : g (fL j) ≠ u := by rw [← hiu]; exact fun h ↦ hij (hgfL_inj h.symm)
              change vget (vset acc.dualLOpt (g (fL j)) (some (vget stL.dual j))) u = _ ∧
                vget (vset acc.dual0 (g (fL j)) (vget stL.dual j)) u = _
              rw [vget_vset_ne _ _ hne, vget_vset_ne _ _ hne]
              exact hsome i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega) hiu
          · intro hall
            have hne : g (fL j) ≠ u := hall j (by omega)
            change vget (vset acc.dualLOpt (g (fL j)) (some (vget stL.dual j))) u = _ ∧
              vget (vset acc.dual0 (g (fL j)) (vget stL.dual j)) u = _
            rw [vget_vset_ne _ _ hne, vget_vset_ne _ _ hne]
            exact hnone fun i hik ↦ hall i (by omega))
    intro u
    obtain ⟨h1, h2, h3, h4⟩ := hinv u
    exact ⟨h1, h2, fun i ↦ h3 i i.isLt, fun h ↦ h4 fun i _ ↦ h i⟩
  -- Phase 2: right dual reconciliation
  set d2 := (forFinM (Q := Q) tr.verts.length d1
    (reconcileDualRStepM hp pos tr.verts stR)).eval (RealOp.honest inp)
  have hd2 : ∀ u : Fin p,
      vget d2.dualLOpt u = vget d1.dualLOpt u ∧
      (∀ i j, g (fL i) = u → g (fR j) = u →
        vget d2.dual0 u = min (vget stL.dual i) (vget stR.dual j) ∧
        vget d2.keepL u = decide (vget stL.dual i ≤ vget stR.dual j) ∧
        vget d2.keepR u = !decide (vget stL.dual i ≤ vget stR.dual j)) ∧
      (∀ i, g (fL i) = u → (∀ j, g (fR j) ≠ u) →
        vget d2.dual0 u = vget stL.dual i ∧ vget d2.keepL u = true ∧ vget d2.keepR u = true) ∧
      (∀ j, g (fR j) = u → (∀ i, g (fL i) ≠ u) →
        vget d2.dual0 u = vget stR.dual j ∧ vget d2.keepL u = true ∧ vget d2.keepR u = true) := by
    have hinv : ∀ u : Fin p,
        vget d2.dualLOpt u = vget d1.dualLOpt u ∧
        (∀ i (j : Fin tr.verts.length), j.val < tr.verts.length → g (fL i) = u → g (fR j) = u →
          vget d2.dual0 u = min (vget stL.dual i) (vget stR.dual j) ∧
          vget d2.keepL u = decide (vget stL.dual i ≤ vget stR.dual j) ∧
          vget d2.keepR u = !decide (vget stL.dual i ≤ vget stR.dual j)) ∧
        ((∀ j : Fin tr.verts.length, j.val < tr.verts.length → g (fR j) ≠ u) →
          vget d2.dual0 u = vget d1.dual0 u ∧ vget d2.keepL u = true ∧ vget d2.keepR u = true) ∧
        (∀ j : Fin tr.verts.length, j.val < tr.verts.length → g (fR j) = u →
          (∀ i, g (fL i) ≠ u) →
          vget d2.dual0 u = vget stR.dual j ∧ vget d2.keepL u = true ∧ vget d2.keepR u = true) :=
      eval_forFinM_inv (Q := Q) inp (init := d1) (f := reconcileDualRStepM hp pos tr.verts stR)
        (P := fun k acc ↦ ∀ u : Fin p,
          vget acc.dualLOpt u = vget d1.dualLOpt u ∧
          (∀ i (j : Fin tr.verts.length), j.val < k → g (fL i) = u → g (fR j) = u →
            vget acc.dual0 u = min (vget stL.dual i) (vget stR.dual j) ∧
            vget acc.keepL u = decide (vget stL.dual i ≤ vget stR.dual j) ∧
            vget acc.keepR u = !decide (vget stL.dual i ≤ vget stR.dual j)) ∧
          ((∀ j : Fin tr.verts.length, j.val < k → g (fR j) ≠ u) →
            vget acc.dual0 u = vget d1.dual0 u ∧ vget acc.keepL u = true ∧
            vget acc.keepR u = true) ∧
          (∀ j : Fin tr.verts.length, j.val < k → g (fR j) = u → (∀ i, g (fL i) ≠ u) →
            vget acc.dual0 u = vget stR.dual j ∧ vget acc.keepL u = true ∧
            vget acc.keepR u = true))
        (fun u ↦ ⟨rfl, fun _ _ h0 _ _ ↦ by omega, fun _ ↦ ⟨rfl, (hd1 u).1, (hd1 u).2.1⟩,
          fun _ h0 _ _ ↦ by omega⟩)
        (fun j0 acc ih u ↦ by
          by_cases hju : g (fR j0) = u
          · subst hju
            obtain ⟨hLopt, _, hnoR, _⟩ := ih (g (fR j0))
            have hnoR' : ∀ j : Fin tr.verts.length, j.val < j0.val → g (fR j) ≠ g (fR j0) :=
              fun j hlt heq ↦ by have := hgfR_inj heq; omega
            obtain ⟨_, hkL, hkR⟩ := hnoR hnoR'
            dsimp only [reconcileDualRStepM]
            cases hopt : vget acc.dualLOpt (lookupPos hp pos (tr.verts[j0.val]'j0.isLt)) with
            | none =>
              dsimp only; rw [FreeM.eval_pure]
              have hnoL : ∀ i, g (fL i) ≠ g (fR j0) := fun i hi ↦ by
                have h1 := ((hd1 (g (fR j0))).2.2.1 i hi).1
                rw [← hLopt] at h1; change vget acc.dualLOpt (g (fR j0)) = none at hopt
                rw [hopt] at h1; simp at h1
              refine ⟨hLopt, fun i _ _ hi _ ↦ absurd hi (hnoL i),
                fun h ↦ absurd rfl (h j0 (by omega)), fun j _ hj _ ↦ ?_⟩
              have hjj : j = j0 := hgfR_inj hj; subst hjj
              exact ⟨vget_vset_self _ _ _, hkL, hkR⟩
            | some dL =>
              dsimp only; rw [FreeM.eval_bind, eval_rLe]
              have hexL : ∃ i, g (fL i) = g (fR j0) ∧ dL = vget stL.dual i := by
                by_contra hnone; push Not at hnone
                have hall : ∀ i, g (fL i) ≠ g (fR j0) := fun i hi ↦ by
                  have h1 := ((hd1 (g (fR j0))).2.2.1 i hi).1
                  rw [← hLopt] at h1; change vget acc.dualLOpt (g (fR j0)) = some dL at hopt
                  rw [hopt] at h1; exact hnone i hi (Option.some.inj h1)
                have h0 := ((hd1 (g (fR j0))).2.2.2 hall).1
                rw [← hLopt] at h0; change vget acc.dualLOpt (g (fR j0)) = some dL at hopt
                rw [hopt] at h0; simp at h0
              obtain ⟨i0, hi0, rfl⟩ := hexL
              by_cases hle : vget stL.dual i0 ≤ vget stR.dual j0
              · simp only [decide_eq_true_eq.mpr hle, ite_true, FreeM.eval_pure]
                refine ⟨hLopt, fun i j _ hi hj ↦ ?_, fun h ↦ absurd rfl (h j0 (by omega)),
                  fun _ _ _ hnoL ↦ absurd hi0 (hnoL i0)⟩
                have hii : i = i0 := hgfL_inj (hi.trans hi0.symm)
                have hjj : j = j0 := hgfR_inj hj; subst hii; subst hjj
                exact ⟨by rw [vget_vset_self, min_eq_left hle],
                  by rw [hkL]; simp [hle], by rw [vget_vset_self]; simp [hle]⟩
              · simp only [decide_eq_false_iff_not.mpr hle, Bool.false_eq_true, ite_false,
                  FreeM.eval_pure]
                refine ⟨hLopt, fun i j _ hi hj ↦ ?_, fun h ↦ absurd rfl (h j0 (by omega)),
                  fun _ _ _ hnoL ↦ absurd hi0 (hnoL i0)⟩
                have hii : i = i0 := hgfL_inj (hi.trans hi0.symm)
                have hjj : j = j0 := hgfR_inj hj; subst hii; subst hjj
                exact ⟨by rw [vget_vset_self, min_eq_right (le_of_not_ge hle)],
                  by rw [vget_vset_self]; simp [hle], by rw [hkR]; simp [hle]⟩
          · have hpres :
                vget ((reconcileDualRStepM (Q := Q) hp pos tr.verts stR j0 acc).eval
                  (RealOp.honest inp)).dualLOpt u = vget acc.dualLOpt u ∧
                vget ((reconcileDualRStepM (Q := Q) hp pos tr.verts stR j0 acc).eval
                  (RealOp.honest inp)).dual0 u = vget acc.dual0 u ∧
                vget ((reconcileDualRStepM (Q := Q) hp pos tr.verts stR j0 acc).eval
                  (RealOp.honest inp)).keepL u = vget acc.keepL u ∧
                vget ((reconcileDualRStepM (Q := Q) hp pos tr.verts stR j0 acc).eval
                  (RealOp.honest inp)).keepR u = vget acc.keepR u := by
              dsimp only [reconcileDualRStepM]
              cases vget acc.dualLOpt (lookupPos hp pos (tr.verts[j0.val]'j0.isLt)) with
              | none =>
                dsimp only; rw [FreeM.eval_pure]
                exact ⟨rfl, vget_vset_ne _ _ hju, rfl, rfl⟩
              | some dL =>
                dsimp only; rw [FreeM.eval_bind, eval_rLe]
                split_ifs <;>
                  (rw [FreeM.eval_pure];
                   exact ⟨rfl, vget_vset_ne _ _ hju, by first | rfl | exact vget_vset_ne _ _ hju,
                     by first | rfl | exact vget_vset_ne _ _ hju⟩)
            obtain ⟨hO, hD, hKL, hKR⟩ := hpres
            obtain ⟨ihO, ihBoth, ihNoR, ihOnlyR⟩ := ih u
            refine ⟨hO.trans ihO, fun i j hj hi hju' ↦ ?_, fun hno ↦ ?_,
              fun j hj hju' hnoL ↦ ?_⟩
            · have hjj : j ≠ j0 := fun h ↦ hju (h ▸ hju')
              have hjlt : j.val < j0.val := by
                have : j.val ≠ j0.val := fun h ↦ hjj (Fin.ext h); omega
              rw [hD, hKL, hKR]; exact ihBoth i j hjlt hi hju'
            · rw [hD, hKL, hKR]; exact ihNoR fun j hj ↦ hno j (by omega)
            · have hjj : j ≠ j0 := fun h ↦ hju (h ▸ hju')
              have hjlt : j.val < j0.val := by
                have : j.val ≠ j0.val := fun h ↦ hjj (Fin.ext h); omega
              rw [hD, hKL, hKR]; exact ihOnlyR j hjlt hju' hnoL)
    intro u
    obtain ⟨hO, hBoth, hNoR, hOnlyR⟩ := hinv u
    refine ⟨hO, fun i j hi hj ↦ hBoth i j j.isLt hi hj, fun i hi hnoR ↦ ?_,
      fun j hj hnoL ↦ hOnlyR j j.isLt hj hnoL⟩
    obtain ⟨hd0, hkL, hkR⟩ := hNoR fun j _ ↦ hnoR j
    exact ⟨hd0.trans ((hd1 u).2.2.1 i hi).2, hkL, hkR⟩
  -- Basic dual & keep-flag properties
  have hdual_le_L : ∀ i, vget d2.dual0 (g (fL i)) ≤ vget stL.dual i := fun i ↦ by
    by_cases hexR : ∃ j, g (fR j) = g (fL i)
    · obtain ⟨j, hj⟩ := hexR; rw [((hd2 (g (fL i))).2.1 i j rfl hj).1]; exact min_le_left _ _
    · push Not at hexR; rw [((hd2 (g (fL i))).2.2.1 i rfl hexR).1]
  have hdual_le_R : ∀ j, vget d2.dual0 (g (fR j)) ≤ vget stR.dual j := fun j ↦ by
    by_cases hexL : ∃ i, g (fL i) = g (fR j)
    · obtain ⟨i, hi⟩ := hexL; rw [((hd2 (g (fR j))).2.1 i j hi rfl).1]; exact min_le_right _ _
    · push Not at hexL; rw [((hd2 (g (fR j))).2.2.2 j rfl hexL).1]
  have hdual_eq_L : ∀ i, vget d2.keepL (g (fL i)) = true →
      vget d2.dual0 (g (fL i)) = vget stL.dual i := fun i hk ↦ by
    by_cases hexR : ∃ j, g (fR j) = g (fL i)
    · obtain ⟨j, hj⟩ := hexR
      obtain ⟨hd0, hkL, _⟩ := (hd2 (g (fL i))).2.1 i j rfl hj
      rw [hk] at hkL
      rw [hd0, min_eq_left (decide_eq_true_eq.mp hkL.symm)]
    · push Not at hexR; exact ((hd2 (g (fL i))).2.2.1 i rfl hexR).1
  have hdual_eq_R : ∀ j, vget d2.keepR (g (fR j)) = true →
      vget d2.dual0 (g (fR j)) = vget stR.dual j := fun j hk ↦ by
    by_cases hexL : ∃ i, g (fL i) = g (fR j)
    · obtain ⟨i, hi⟩ := hexL
      obtain ⟨hd0, _, hkR⟩ := (hd2 (g (fR j))).2.1 i j hi rfl
      rw [hk] at hkR
      have hgt : ¬ vget stL.dual i ≤ vget stR.dual j := fun hle ↦ by simp [hle] at hkR
      rw [hd0, min_eq_right (le_of_not_ge hgt)]
    · push Not at hexL; exact ((hd2 (g (fR j))).2.2.2 j rfl hexL).1
  have hdisj_keep : ∀ i j, g (fL i) = g (fR j) →
      ¬ (vget d2.keepL (g (fL i)) = true ∧ vget d2.keepR (g (fR j)) = true) := by
    intro i j hij ⟨hL, hR⟩
    obtain ⟨_, hkL, hkR⟩ := (hd2 (g (fL i))).2.1 i j rfl hij.symm
    rw [← hij] at hR; rw [hL] at hkL; rw [hR] at hkR; rw [← hkL] at hkR; simp at hkR
  -- Phase 3 & 4: matching loops via `eval_reconcileMateLoop`
  set m1 := (forFinM (Q := Q) tl.verts.length (Vector.replicate p none)
    (reconcileMateStepM hp pos tl.verts stL.mate d2.keepL)).eval (RealOp.honest inp)
  obtain ⟨hm1_fwd, hm1_back, _⟩ := eval_reconcileMateLoop inp hp pos tl.verts stL.mate d2.keepL
    (Vector.replicate p none) hgfL_inj
  set m2 := (forFinM (Q := Q) tr.verts.length m1
    (reconcileMateStepM hp pos tr.verts stR.mate d2.keepR)).eval (RealOp.honest inp)
  obtain ⟨hm2_R, hm2_back, hm2_pres⟩ := eval_reconcileMateLoop inp hp pos tr.verts stR.mate
    d2.keepR m1 hgfR_inj
  have hm2_L : ∀ i i', vget stL.mate i = some i' → vget d2.keepL (g (fL i)) = true →
      vget d2.keepL (g (fL i')) = true → vget m2 (g (fL i)) = some (g (fL i')) := by
    intro i i' hmi hk1 hk2
    have hnoR : ∀ j, g (fR j) = g (fL i) → vget d2.keepR (g (fR j)) = false := by
      intro j hj
      cases hk : vget d2.keepR (g (fR j))
      · rfl
      · exact absurd ⟨hk1, hk⟩ (hdisj_keep i j hj.symm)
    rw [hm2_pres (g (fL i)) hnoR]
    exact hm1_fwd i i' hmi hk1 hk2
  have hm2_either : ∀ u v, vget m2 u = some v →
      (∃ (i : Fin tl.verts.length) (i' : Fin tl.verts.length), g (fL i) = u ∧ g (fL i') = v ∧
        vget stL.mate i = some i' ∧ vget d2.keepL (g (fL i)) = true ∧
        vget d2.keepL (g (fL i')) = true) ∨
      (∃ (j : Fin tr.verts.length) (j' : Fin tr.verts.length), g (fR j) = u ∧ g (fR j') = v ∧
        vget stR.mate j = some j' ∧ vget d2.keepR (g (fR j)) = true ∧
        vget d2.keepR (g (fR j')) = true) := by
    intro u v hv
    rcases hm2_back u v hv with hR | h1
    · exact Or.inr hR
    · rcases hm1_back u v h1 with hL | h0
      · exact Or.inl hL
      · simp at h0
  have hst0_eq : (reconcileSepM (Q := Q) hp pos tl.verts stL tr.verts stR).eval
      (RealOp.honest inp) = ⟨m2, d2.dual0⟩ := by
    simp [reconcileSepM, d1, d2, m1, m2, initD]
  dsimp only
  rw [hst0_eq]
  have hmemL : ∀ u : Fin p, f u ∈ l.toFinset ∪ s.toFinset → ∃ i, g (fL i) = u := fun u hu ↦ by
    have hm : f u ∈ tl.verts := List.mem_toFinset.mp (htl_set ▸ hu)
    obtain ⟨k, hk, hfk⟩ := List.getElem_of_mem hm
    exact ⟨⟨k, hk⟩, by dsimp only [fL]; rw [hfk, hgf]⟩
  have hmemR : ∀ u : Fin p, f u ∈ r.toFinset ∪ s.toFinset → ∃ j, g (fR j) = u := fun u hu ↦ by
    have hm : f u ∈ tr.verts := List.mem_toFinset.mp (htr_set ▸ hu)
    obtain ⟨k, hk, hfk⟩ := List.getElem_of_mem hm
    exact ⟨⟨k, hk⟩, by dsimp only [fR]; rw [hfk, hgf]⟩
  have hedge_side : ∀ u v : Fin p, G.Adj (f u) (f v) →
      (f u ∈ l.toFinset ∪ s.toFinset ∧ f v ∈ l.toFinset ∪ s.toFinset) ∨
      (f u ∈ r.toFinset ∪ s.toFinset ∧ f v ∈ r.toFinset ∪ s.toFinset) := by
    intro u v hadj
    have huU : f u ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := by
      rw [hunion, ← hset]; exact List.mem_toFinset.mpr (List.getElem_mem u.isLt)
    have hvU : f v ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := by
      rw [hunion, ← hset]; exact List.mem_toFinset.mpr (List.getElem_mem v.isLt)
    simp only [Finset.mem_union] at huU hvU ⊢
    rcases huU with (huL | huR) | huS <;> rcases hvU with (hvL | hvR) | hvS
    · exact Or.inl ⟨Or.inl huL, Or.inl hvL⟩
    · exact absurd hadj (hsep _ (List.mem_toFinset.mp huL) _ (List.mem_toFinset.mp hvR))
    · exact Or.inl ⟨Or.inl huL, Or.inr hvS⟩
    · exact absurd hadj.symm (hsep _ (List.mem_toFinset.mp hvL) _ (List.mem_toFinset.mp huR))
    · exact Or.inr ⟨Or.inl huR, Or.inl hvR⟩
    · exact Or.inr ⟨Or.inl huR, Or.inr hvS⟩
    · exact Or.inl ⟨Or.inr huS, Or.inl hvL⟩
    · exact Or.inr ⟨Or.inr huS, Or.inl hvR⟩
    · exact Or.inl ⟨Or.inr huS, Or.inr hvS⟩
  -- Part 1: `MatchDualValid`
  have hvalid : MatchDualValid (G.comap f) (fun i j ↦ w (f i) (f j)) ⟨m2, d2.dual0⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v huv
      rcases hm2_either u v huv with
        ⟨i, i', rfl, rfl, hmi, hk1, hk2⟩ | ⟨j, j', rfl, rfl, hmj, hk1, hk2⟩
      · exact hm2_L i' i (hvalL.1.1 i i' hmi) hk2 hk1
      · exact hm2_R j' j (hvalR.1.1 j j' hmj) hk2 hk1
    · intro u v huv
      rcases hm2_either u v huv with
        ⟨i, i', rfl, rfl, hmi, _, _⟩ | ⟨j, j', rfl, rfl, hmj, _, _⟩
      · rw [SimpleGraph.comap_adj, hfg _ (hfL_mem i), hfg _ (hfL_mem i')]
        exact hvalL.1.2 i i' hmi
      · rw [SimpleGraph.comap_adj, hfg _ (hfR_mem j), hfg _ (hfR_mem j')]
        exact hvalR.1.2 j j' hmj
    · intro u v d hwuv
      dsimp only at hwuv
      rcases hedge_side u v (hw_supp (f u) (f v) d hwuv) with ⟨huL, hvL⟩ | ⟨huR, hvR⟩
      · obtain ⟨i, rfl⟩ := hmemL u huL; obtain ⟨i', rfl⟩ := hmemL v hvL
        rw [hfg _ (hfL_mem i), hfg _ (hfL_mem i')] at hwuv
        linarith [hvalL.2.1 i i' d hwuv, hdual_le_L i, hdual_le_L i']
      · obtain ⟨j, rfl⟩ := hmemR u huR; obtain ⟨j', rfl⟩ := hmemR v hvR
        rw [hfg _ (hfR_mem j), hfg _ (hfR_mem j')] at hwuv
        linarith [hvalR.2.1 j j' d hwuv, hdual_le_R j, hdual_le_R j']
    · intro u v d huv hwuv
      dsimp only at hwuv
      rcases hm2_either u v huv with
        ⟨i, i', rfl, rfl, hmi, hk1, hk2⟩ | ⟨j, j', rfl, rfl, hmj, hk1, hk2⟩
      · rw [hfg _ (hfL_mem i), hfg _ (hfL_mem i')] at hwuv
        rw [hdual_eq_L i hk1, hdual_eq_L i' hk2]; exact hvalL.2.2 i i' d hmi hwuv
      · rw [hfg _ (hfR_mem j), hfg _ (hfR_mem j')] at hwuv
        rw [hdual_eq_R j hk1, hdual_eq_R j' hk2]; exact hvalR.2.2 j j' d hmj hwuv
  -- Part 2: Cardinality deficit ≤ `s.length`
  refine ⟨hvalid, fun mate' hmate' ↦ ?_⟩
  let A_all := Finset.univ.filter fun u : Fin p ↦ side (f u) = false ∧ (vget mate' u).isSome
  let A_L := A_all.filter fun u : Fin p ↦
    match vget mate' u with
    | none => False
    | some v => f u ∈ l.toFinset ∪ s.toFinset ∧ f v ∈ l.toFinset ∪ s.toFinset
  let A_R := A_all.filter fun u : Fin p ↦
    match vget mate' u with
    | none => False
    | some v => ¬ (f u ∈ l.toFinset ∪ s.toFinset ∧ f v ∈ l.toFinset ∪ s.toFinset)
  have hsplit_card : matchCard (fun i ↦ side (f i)) mate' ≤ A_L.card + A_R.card := by
    change A_all.card ≤ A_L.card + A_R.card
    refine (Finset.card_le_card fun u hu ↦ ?_).trans (Finset.card_union_le _ _)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2.2
    by_cases h : f u ∈ l.toFinset ∪ s.toFinset ∧ f v ∈ l.toFinset ∪ s.toFinset
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, by simpa [hv] using h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, by simpa [hv] using h⟩)
  let mateL' := restrictMatching (fun i ↦ g (fL i)) mate'
  have hmateL'_val : IsValidMatching (G.comap fL) mateL' := by
    have hv := restrictMatching_valid (fun i ↦ g (fL i)) hgfL_inj mate' hmate'
    refine ⟨hv.1, fun i₁ i₂ h12 ↦ ?_⟩
    have hadj := hv.2 i₁ i₂ h12
    rwa [SimpleGraph.comap_adj, SimpleGraph.comap_adj, hfg _ (hfL_mem i₁),
      hfg _ (hfL_mem i₂)] at hadj
  have hAL_le : A_L.card ≤ matchCard (fun i ↦ side (fL i)) stL.mate := by
    have hsub : A_L ⊆ (Finset.univ.filter fun i : Fin tl.verts.length ↦
        side (fL i) = false ∧ (vget mateL' i).isSome).image (fun i ↦ g (fL i)) := by
      intro u hu
      obtain ⟨hu_all, huL⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hsu, hms⟩ := Finset.mem_filter.mp hu_all
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hms; rw [hv] at huL
      obtain ⟨i, rfl⟩ := hmemL u huL.1; obtain ⟨i', rfl⟩ := hmemL v huL.2
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩, rfl⟩
      · rwa [hfg _ (hfL_mem i)] at hsu
      · dsimp only [mateL']; unfold restrictMatching
        rw [vget, Vector.getElem_ofFn, hv]; dsimp only
        rw [dite_eq_left (⟨i', rfl⟩ : ∃ k, g (fL k) = g (fL i'))]; rfl
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hmaxL.2 mateL' hmateL'_val)
  let mateR' := restrictMatching (fun j ↦ g (fR j)) mate'
  have hmateR'_val : IsValidMatching (G.comap fR) mateR' := by
    have hv := restrictMatching_valid (fun j ↦ g (fR j)) hgfR_inj mate' hmate'
    refine ⟨hv.1, fun j₁ j₂ h12 ↦ ?_⟩
    have hadj := hv.2 j₁ j₂ h12
    rwa [SimpleGraph.comap_adj, SimpleGraph.comap_adj, hfg _ (hfR_mem j₁),
      hfg _ (hfR_mem j₂)] at hadj
  have hAR_le : A_R.card ≤ matchCard (fun j ↦ side (fR j)) stR.mate := by
    have hsub : A_R ⊆ (Finset.univ.filter fun j : Fin tr.verts.length ↦
        side (fR j) = false ∧ (vget mateR' j).isSome).image (fun j ↦ g (fR j)) := by
      intro u hu
      obtain ⟨hu_all, huR⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hsu, hms⟩ := Finset.mem_filter.mp hu_all
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hms; rw [hv] at huR
      have hbothR := (hedge_side u v (hmate'.2 u v hv)).resolve_left huR
      obtain ⟨j, rfl⟩ := hmemR u hbothR.1; obtain ⟨j', rfl⟩ := hmemR v hbothR.2
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩, rfl⟩
      · rwa [hfg _ (hfR_mem j)] at hsu
      · dsimp only [mateR']; unfold restrictMatching
        rw [vget, Vector.getElem_ofFn, hv]; dsimp only
        rw [dite_eq_left (⟨j', rfl⟩ : ∃ k, g (fR k) = g (fR j'))]; rfl
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hmaxR.2 mateR' hmateR'_val)
  let K_L := Finset.univ.filter fun i : Fin tl.verts.length ↦
    side (fL i) = false ∧ ∃ i', vget stL.mate i = some i' ∧
      vget d2.keepL (g (fL i)) = true ∧ vget d2.keepL (g (fL i')) = true
  let D_L := Finset.univ.filter fun i : Fin tl.verts.length ↦
    side (fL i) = false ∧ ∃ i', vget stL.mate i = some i' ∧
      (vget d2.keepL (g (fL i)) = false ∨ vget d2.keepL (g (fL i')) = false)
  let K_R := Finset.univ.filter fun j : Fin tr.verts.length ↦
    side (fR j) = false ∧ ∃ j', vget stR.mate j = some j' ∧
      vget d2.keepR (g (fR j)) = true ∧ vget d2.keepR (g (fR j')) = true
  let D_R := Finset.univ.filter fun j : Fin tr.verts.length ↦
    side (fR j) = false ∧ ∃ j', vget stR.mate j = some j' ∧
      (vget d2.keepR (g (fR j)) = false ∨ vget d2.keepR (g (fR j')) = false)
  have hL_split : matchCard (fun i ↦ side (fL i)) stL.mate ≤ K_L.card + D_L.card := by
    rw [matchCard_eq]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
    obtain ⟨_, hsi, hms⟩ := Finset.mem_filter.mp hi
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hms
    cases hk1 : vget d2.keepL (g (fL i)) <;> cases hk2 : vget d2.keepL (g (fL i')) <;>
      simp [K_L, D_L, hsi, hi', hk1, hk2]
  have hR_split : matchCard (fun j ↦ side (fR j)) stR.mate ≤ K_R.card + D_R.card := by
    rw [matchCard_eq]
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
    obtain ⟨_, hsj, hms⟩ := Finset.mem_filter.mp hj
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hms
    cases hk1 : vget d2.keepR (g (fR j)) <;> cases hk2 : vget d2.keepR (g (fR j')) <;>
      simp [K_R, D_R, hsj, hj', hk1, hk2]
  have hkept_le : K_L.card + K_R.card ≤ matchCard (fun u ↦ side (f u)) m2 := by
    rw [matchCard_eq]
    have hdisj : Disjoint (K_L.image fun i ↦ g (fL i)) (K_R.image fun j ↦ g (fR j)) := by
      rw [Finset.disjoint_left]; intro u huL huR
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huL; obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp huR
      exact hdisj_keep i j hij.symm
        ⟨(Finset.mem_filter.mp hi).2.2.choose_spec.2.1,
          (Finset.mem_filter.mp hj).2.2.choose_spec.2.1⟩
    have hsub : (K_L.image fun i ↦ g (fL i)) ∪ (K_R.image fun j ↦ g (fR j)) ⊆
        Finset.univ.filter fun u : Fin p ↦ side (f u) = false ∧ (vget m2 u).isSome := by
      intro u hu
      rcases Finset.mem_union.mp hu with huL | huR
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huL
        obtain ⟨_, hsi, i', hmi, hk1, hk2⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hfg _ (hfL_mem i)],
          by rw [hm2_L i i' hmi hk1 hk2]; rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huR
        obtain ⟨_, hsj, j', hmj, hk1, hk2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hfg _ (hfR_mem j)],
          by rw [hm2_R j j' hmj hk1 hk2]; rfl⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hgfL_inj,
      Finset.card_image_of_injective _ hgfR_inj] at hcard
  let S_dropL := (s.toFinset.image g).filter fun u : Fin p ↦ vget d2.keepL u = false
  let S_dropR := (s.toFinset.image g).filter fun u : Fin p ↦ vget d2.keepR u = false
  have hboth_mem_s : ∀ i j, g (fL i) = g (fR j) → g (fL i) ∈ s.toFinset.image g := fun i j hij ↦ by
    have hfeq : fL i = fR j := by
      have := congrArg f hij; rwa [hfg _ (hfL_mem i), hfg _ (hfR_mem j)] at this
    have h1 : fL i ∈ l.toFinset ∪ s.toFinset :=
      htl_set ▸ List.mem_toFinset.mpr (List.getElem_mem i.isLt)
    have h2 : fL i ∈ r.toFinset ∪ s.toFinset :=
      hfeq ▸ htr_set ▸ List.mem_toFinset.mpr (List.getElem_mem j.isLt)
    have hmemS : fL i ∈ s.toFinset := by
      rcases Finset.mem_union.mp h1 with hl | hs
      · rcases Finset.mem_union.mp h2 with hr | hs
        · exact absurd hr (Finset.disjoint_left.mp hlr hl)
        · exact hs
      · exact hs
    exact Finset.mem_image.mpr ⟨fL i, hmemS, rfl⟩
  have hDL_le : D_L.card ≤ S_dropL.card := by
    have h := dropped_edges_card_le (side := fun u ↦ side (f u)) (fun i ↦ g (fL i)) hgfL_inj
      (fun i₁ i₂ hadj ↦ by rw [hfg _ (hfL_mem i₁), hfg _ (hfL_mem i₂)]; exact hBip _ _ hadj)
      stL.mate hvalL.1 d2.keepL (s.toFinset.image g) fun i hfk ↦ by
        have hexR : ∃ j, g (fR j) = g (fL i) := by
          by_contra hno; push Not at hno
          have ht := ((hd2 (g (fL i))).2.2.1 i rfl hno).2.1; rw [hfk] at ht; simp at ht
        obtain ⟨j, hj⟩ := hexR; exact hboth_mem_s i j hj.symm
    convert h using 2
    ext i; simp only [D_L, Finset.mem_filter, Finset.mem_univ, true_and, hfg _ (hfL_mem i)]
  have hDR_le : D_R.card ≤ S_dropR.card := by
    have h := dropped_edges_card_le (side := fun u ↦ side (f u)) (fun j ↦ g (fR j)) hgfR_inj
      (fun j₁ j₂ hadj ↦ by rw [hfg _ (hfR_mem j₁), hfg _ (hfR_mem j₂)]; exact hBip _ _ hadj)
      stR.mate hvalR.1 d2.keepR (s.toFinset.image g) fun j hfk ↦ by
        have hexL : ∃ i, g (fL i) = g (fR j) := by
          by_contra hno; push Not at hno
          have ht := ((hd2 (g (fR j))).2.2.2 j rfl hno).2.2; rw [hfk] at ht; simp at ht
        obtain ⟨i, hi⟩ := hexL; rw [← hi]; exact hboth_mem_s i j hi
    convert h using 2
    ext j; simp only [D_R, Finset.mem_filter, Finset.mem_univ, true_and, hfg _ (hfR_mem j)]
  have hS_drops : S_dropL.card + S_dropR.card ≤ s.length := by
    have hdisj : Disjoint S_dropL S_dropR := by
      rw [Finset.disjoint_left]; intro u huL huR
      obtain ⟨huS, hkL⟩ := Finset.mem_filter.mp huL; obtain ⟨_, hkR⟩ := Finset.mem_filter.mp huR
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp huS
      have hfu : f (g v) = v := hfg v (hunion ▸ Finset.mem_union_right _ hvS)
      obtain ⟨i, hi⟩ := hmemL (g v) (hfu.symm ▸ Finset.mem_union_right _ hvS)
      obtain ⟨j, hj⟩ := hmemR (g v) (hfu.symm ▸ Finset.mem_union_right _ hvS)
      obtain ⟨_, hk1, hk2⟩ := (hd2 (g v)).2.1 i j hi hj
      rw [hkL] at hk1; rw [hkR] at hk2; rw [← hk1] at hk2; simp at hk2
    calc
      S_dropL.card + S_dropR.card = (S_dropL ∪ S_dropR).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (s.toFinset.image g).card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      _ ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ s.length := List.toFinset_card_le s
  calc
    matchCard (fun i ↦ side (f i)) mate' ≤ A_L.card + A_R.card := hsplit_card
    _ ≤ matchCard (fun i ↦ side (fL i)) stL.mate + matchCard (fun j ↦ side (fR j)) stR.mate :=
      Nat.add_le_add hAL_le hAR_le
    _ ≤ (K_L.card + D_L.card) + (K_R.card + D_R.card) := Nat.add_le_add hL_split hR_split
    _ = (K_L.card + K_R.card) + (D_L.card + D_R.card) := by omega
    _ ≤ matchCard (fun u ↦ side (f u)) m2 + (S_dropL.card + S_dropR.card) :=
      Nat.add_le_add hkept_le (Nat.add_le_add hDL_le hDR_le)
    _ ≤ matchCard (fun u ↦ side (f u)) m2 + s.length := Nat.add_le_add_left hS_drops _

end LocalizeProofs

end Papers.arxiv_1607_02184
