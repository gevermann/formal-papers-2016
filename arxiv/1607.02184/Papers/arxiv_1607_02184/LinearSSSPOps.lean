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

public import Papers.arxiv_1607_02184.LinearSSSPDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HKRS Single-Step Operation Specifications & Cost Bounds

Proves per-operation correctness, heap-invariant preservation, transition locality, and exact
Real-RAM query-cost bounds for the core operations defined in `LinearSSSPDef.lean`:
`initHKRSM`, `propagateUpM`, `relaxEdgeM`, `relaxListM`, and `processVertexM`.

## Main definitions

* `hkrsHeapOpCost`, `hkrsInitConst`, `vertexProcessCost`: explicit real-valued query-cost bounds
  per heap operation, initialization, and level-0 vertex processing.
* `DistValidPartial`: relaxed-edge invariant during `relaxListM` traversal.
* `HeapsValidExceptW`: partial heap invariant during upward propagation `propagateUpM`.

## Main results

* `initHKRSM_cost`: linear `O(N + n)` initialization cost bound.
* `propagateUpM_spec`, `propagateUpM_cost`: exact upward heap-restoration and LCA-bounded cost.
* `relaxEdgeM_spec`, `relaxListM_spec`, `processVertexM_spec`, `processVertexM_cost`: exact
  invariant preservation, edge-witness tracking, and static cut-edge cost bound.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Heap Operation Cost Bounds & `initHKRSM_cost` -/

section HeapAndInitCosts

variable {Q : Type} (inp : Q → ℝ)

/-- Per-operation query cost bound for any heap at level `m` (`O(1)` at `m = 0`,
`O(r_m^δ)` at `m ≥ 1`). -/
noncomputable def hkrsHeapOpCost (P : SepParams) (C_reg : ℕ) (m : ℕ) : ℝ :=
  if m = 0 then
    (3 * Nat.clog 2 (C_reg * hkrsRSeq P 1 + 1) + 5 : ℝ)
  else
    (3 * (Nat.clog 2 C_reg : ℝ) + 17) * (hkrsRSeq P m : ℝ) ^ hkrsDelta P

theorem hkrsHeapOpCost_zero (P : SepParams) (C_reg : ℕ) :
    hkrsHeapOpCost P C_reg 0 = (3 * Nat.clog 2 (C_reg * hkrsRSeq P 1 + 1) + 5 : ℝ) := by
  simp [hkrsHeapOpCost]

theorem hkrsHeapOpCost_pos_level (P : SepParams) (C_reg : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    hkrsHeapOpCost P C_reg m =
      (3 * (Nat.clog 2 C_reg : ℝ) + 17) * (hkrsRSeq P m : ℝ) ^ hkrsDelta P := by
  have hne : m ≠ 0 := by omega
  simp [hkrsHeapOpCost, hne]

theorem hkrsHeapOpCost_pos (P : SepParams) (C_reg : ℕ) (m : ℕ) :
    0 < hkrsHeapOpCost P C_reg m := by
  unfold hkrsHeapOpCost
  split_ifs with hm0
  · positivity
  · have hm1 : 1 ≤ m := by omega
    have hr : (0 : ℝ) < (hkrsRSeq P m : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm1)
      exact_mod_cast (by omega : 0 < hkrsRSeq P m)
    have hpow : 0 < (hkrsRSeq P m : ℝ) ^ hkrsDelta P := Real.rpow_pos_of_pos hr _
    positivity

theorem hkrsHeapOpCost_ge_one (P : SepParams) (C_reg : ℕ) (m : ℕ) :
    1 ≤ hkrsHeapOpCost P C_reg m := by
  unfold hkrsHeapOpCost
  split_ifs with hm0
  · have : (0 : ℝ) ≤ (Nat.clog 2 (C_reg * hkrsRSeq P 1 + 1) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hm1 : 1 ≤ m := by omega
    have hr1 : (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm1)
      exact_mod_cast (by omega : 1 ≤ hkrsRSeq P m)
    have hpow1 : (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) ^ hkrsDelta P :=
      Real.one_le_rpow hr1 (hkrsDelta_pos P).le
    have hcl : (0 : ℝ) ≤ (Nat.clog 2 C_reg : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem clog_childCap_le_hkrs {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ)) :
    (3 * Nat.clog 2 (vget (H.childCap lvl) R + 1) + 5 : ℝ) ≤
      hkrsHeapOpCost P C_reg lvl.val := by
  have hcap := hV.childCap_le lvl R
  rw [hV.rSeq_eq lvl.succ, Fin.val_succ] at hcap
  have hcl : Nat.clog 2 (vget (H.childCap lvl) R + 1) ≤
      Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hclR : (Nat.clog 2 (vget (H.childCap lvl) R + 1) : ℝ) ≤
      (Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) : ℝ) := by exact_mod_cast hcl
  by_cases hm0 : lvl.val = 0
  · rw [hm0, hkrsHeapOpCost_zero]
    rw [hm0] at hclR
    linarith
  · have hm1 : 1 ≤ lvl.val := by omega
    rw [hkrsHeapOpCost_pos_level P C_reg hm1]
    have hlog := hkrsLogCap_le P C_reg hm1
    have hr1 : (1 : ℝ) ≤ (hkrsRSeq P lvl.val : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm1)
      exact_mod_cast (by omega : 1 ≤ hkrsRSeq P lvl.val)
    have hpow1 : (1 : ℝ) ≤ (hkrsRSeq P lvl.val : ℝ) ^ hkrsDelta P :=
      Real.one_le_rpow hr1 (hkrsDelta_pos P).le
    nlinarith

theorem upsertM_cost_le_hkrs {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ))
    (h : IdxMinHeap ℝ (vget (H.childCap lvl) R))
    (id : Fin (vget (H.childCap lvl) R)) (k : ℝ) :
    ((IdxMinHeap.upsertM (Q := Q) h id k).countQueries (RealOp.honest inp) : ℝ) ≤
      hkrsHeapOpCost P C_reg lvl.val := by
  have h1 : ((IdxMinHeap.upsertM (Q := Q) h id k).countQueries (RealOp.honest inp) : ℝ) ≤
      (3 * Nat.clog 2 (vget (H.childCap lvl) R + 1) + 5 : ℝ) := by
    exact_mod_cast IdxMinHeap.upsertM_cost (Q := Q) inp h id k
  exact h1.trans (clog_childCap_le_hkrs hV lvl R)

theorem extractMinM_cost_le_hkrs {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ))
    (h : IdxMinHeap ℝ (vget (H.childCap lvl) R)) :
    ((IdxMinHeap.extractMinM (Q := Q) h).countQueries (RealOp.honest inp) : ℝ) ≤
      hkrsHeapOpCost P C_reg lvl.val := by
  have h1 : ((IdxMinHeap.extractMinM (Q := Q) h).countQueries (RealOp.honest inp) : ℝ) ≤
      (3 * Nat.clog 2 (vget (H.childCap lvl) R + 1) + 4 : ℝ) := by
    exact_mod_cast IdxMinHeap.extractMinM_cost (Q := Q) inp h
  have h2 := clog_childCap_le_hkrs hV lvl R
  linarith

/-- Linear-time initialization constant depending only on `(P, C_div, C_reg)`. -/
noncomputable def hkrsInitConst (P : SepParams) (C_div : ℝ) (C_reg : ℕ) : ℝ :=
  (hkrsHeapOpCost P C_reg 0 + 3) +
    max 0 C_div * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
      (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ + 2

/-- Upper bound `H.K ≤ n + 2` from the exponential growth of `hkrsRSeq`. -/
theorem RegionHierarchy.Valid.K_le {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) : H.K ≤ n + 2 := by
  by_cases hK1 : H.K ≤ 1
  · omega
  · have hm1 : 1 ≤ H.K - 1 := by omega
    have hmK : H.K - 1 < H.K := by omega
    have hlt := hV.rSeq_mid_lt (H.K - 1) hm1 hmK
    rw [hV.rSeq_eq] at hlt
    dsimp only at hlt
    have hpow := hkrsRSeq_ge_two_pow P hm1
    have hlin : H.K - 1 - 1 < 2 ^ (H.K - 1 - 1) := Nat.lt_two_pow_self
    omega

/-- `initHKRSM` runs in `O(N + n)` Real-RAM queries. -/
theorem initHKRSM_cost {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (isSource : Vector Bool N) :
    ((initHKRSM (R := ℝ) (Q := Q) H hV.numRegions_zero isSource).countQueries
        (RealOp.honest inp) : ℝ) ≤
      hkrsInitConst P C_div C_reg * ((N : ℝ) + (n : ℝ) + 1) := by
  classical
  rw [initHKRSM_eq, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
    FreeM.countQueries_bind]
  let st0 : HKRSState ℝ N H :=
    { dist := Vector.replicate N none
      pred := Vector.replicate N none
      active := Vector.replicate N false
      heaps := fun lvl reg ↦ IdxMinHeap.empty' (vget (H.childCap lvl) reg) (0 : ℝ) }
  let stepSrc : Fin N → HKRSState ℝ N H → RealM ℝ Q (HKRSState ℝ N H) := fun x st ↦
    if vget isSource x then
      pure { st with dist := vset st.dist x (some 0), active := vset st.active x true }
    else pure st
  -- Source-marking loop costs `N` queries.
  have hsrc_le : (forFinM N st0 stepSrc).countQueries (RealOp.honest inp) ≤ N := by
    have h1 := forFinM_cost_sum (Q := Q) inp N st0 stepSrc (fun _ ↦ 0)
      (fun x st ↦ by dsimp [stepSrc]; split_ifs <;> simp)
    simpa using h1
  -- Per-level upper bound on `forFinM (H.numRegions lvl.castSucc) _ (initInnerStepM ...)`.
  let levelCap (lvl : ℕ) : ℕ :=
    if hlt : lvl < H.K then
      H.numRegions ⟨lvl, by omega⟩ *
        (1 + (3 * Nat.clog 2 (C_reg * hkrsRSeq P (lvl + 1) + 1) + 5))
    else 0
  have hinner_le : ∀ (lvl : Fin H.K) (stL : HKRSState ℝ N H),
      (forFinM (H.numRegions lvl.castSucc) stL
        (initInnerStepM (Q := Q) H hV.numRegions_zero lvl)).countQueries
          (RealOp.honest inp) ≤ levelCap lvl.val := by
    intro lvl stL
    have hstep : ∀ (child : Fin (H.numRegions lvl.castSucc)) (st : HKRSState ℝ N H),
        (initInnerStepM (Q := Q) H hV.numRegions_zero lvl child st).countQueries
          (RealOp.honest inp) ≤ 3 * Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) + 5 := by
      intro child st
      rw [initInnerStepM_eq]
      dsimp only
      split_ifs with hslot
      · cases initChildKey H hV.numRegions_zero lvl child st with
        | none => simp
        | some k =>
          rw [FreeM.countQueries_bind, FreeM.countQueries_pure]
          have hc1 := IdxMinHeap.upsertM_cost (Q := Q) inp
            (st.heaps lvl (vget (H.parent lvl) child))
            ⟨vget (H.childSlot lvl) child, hslot⟩ k
          have hcap := hV.childCap_le lvl (vget (H.parent lvl) child)
          rw [hV.rSeq_eq lvl.succ, Fin.val_succ] at hcap
          have hcl : Nat.clog 2 (vget (H.childCap lvl) (vget (H.parent lvl) child) + 1) ≤
              Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) :=
            Nat.clog_mono_right 2 (by omega)
          omega
      · simp
    have hsum := forFinM_cost_sum (Q := Q) inp (H.numRegions lvl.castSucc) stL
      (initInnerStepM (Q := Q) H hV.numRegions_zero lvl)
      (fun _ ↦ 3 * Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) + 5) hstep
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hcap_eq : levelCap lvl.val = H.numRegions lvl.castSucc *
        (1 + (3 * Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) + 5)) := by
      dsimp only [levelCap]
      rw [dite_eq_left lvl.isLt]; rfl
    rw [hcap_eq]
    calc
      _ ≤ H.numRegions lvl.castSucc +
            H.numRegions lvl.castSucc *
              (3 * Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) + 5) := hsum
      _ = H.numRegions lvl.castSucc *
            (1 + (3 * Nat.clog 2 (C_reg * hkrsRSeq P (lvl.val + 1) + 1) + 5)) := by ring
  have houter := forFinM_cost_sum (Q := Q) inp H.K
    ((forFinM N st0 stepSrc).eval (RealOp.honest inp))
    (fun lvl stL ↦ forFinM (H.numRegions lvl.castSucc) stL
      (initInnerStepM (Q := Q) H hV.numRegions_zero lvl))
    levelCap hinner_le
  -- Bound the sum over levels `0 .. H.K - 1` in `ℝ`.
  have hK1 : 1 ≤ H.K := H.hK
  have hrange_split : ∑ lvl ∈ Finset.range H.K, (levelCap lvl : ℝ) =
      (levelCap 0 : ℝ) + ∑ lvl ∈ Finset.Icc 1 (H.K - 1), (levelCap lvl : ℝ) := by
    have h1 : Finset.range H.K = insert 0 (Finset.Icc 1 (H.K - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h0_eq : (levelCap 0 : ℝ) = (N : ℝ) * (hkrsHeapOpCost P C_reg 0 + 1) := by
    dsimp only [levelCap]
    rw [dite_eq_left (by omega : 0 < H.K)]
    have hN0 : H.numRegions ⟨0, by omega⟩ = N := hV.numRegions_zero
    rw [hN0, hkrsHeapOpCost_zero]
    push_cast; ring
  have hmid_term : ∀ m ∈ Finset.Icc 1 (H.K - 1),
      (levelCap m : ℝ) ≤
        max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
          ((hkrsRSeq P m : ℝ) ^ (6 * hkrsDelta P))⁻¹ := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmK : m < H.K := by omega
    dsimp only [levelCap]
    rw [dite_eq_left hmK]
    push_cast
    have hnum := hV.numRegions_le m hm.1 hmK
    rw [hV.rSeq_eq] at hnum
    have hnum' : (H.numRegions ⟨m, by omega⟩ : ℝ) ≤
        max 0 C_div * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c) := by
      have hC : C_div ≤ max 0 C_div := le_max_right _ _
      have hrpos : 0 < (hkrsRSeq P m : ℝ) ^ (1 - P.c) := by
        have hr : (0 : ℝ) < (hkrsRSeq P m : ℝ) := by
          have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm.1)
          exact_mod_cast (by omega : 0 < hkrsRSeq P m)
        exact Real.rpow_pos_of_pos hr _
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hmul : C_div * (n : ℝ) ≤ max 0 C_div * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hC hn_nn
      exact hnum.trans (div_le_div_of_nonneg_right hmul hrpos.le)
    have hlog := hkrsLogCap_le P C_reg hm.1
    have hrpos : (0 : ℝ) < (hkrsRSeq P m : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm.1)
      exact_mod_cast (by omega : 0 < hkrsRSeq P m)
    have hr1 : (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm.1)
      exact_mod_cast (by omega : 1 ≤ hkrsRSeq P m)
    have hpow1 : (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) ^ hkrsDelta P :=
      Real.one_le_rpow hr1 (hkrsDelta_pos P).le
    have hstep_le : (1 : ℝ) + (3 * (Nat.clog 2 (C_reg * hkrsRSeq P (m + 1) + 1) : ℝ) + 5) ≤
        (3 * (Nat.clog 2 C_reg : ℝ) + 18) * (hkrsRSeq P m : ℝ) ^ hkrsDelta P := by nlinarith
    have hmul := mul_le_mul hnum' hstep_le (by positivity) (by positivity)
    have hpow_split : (hkrsRSeq P m : ℝ) ^ hkrsDelta P / (hkrsRSeq P m : ℝ) ^ (1 - P.c) =
        ((hkrsRSeq P m : ℝ) ^ (6 * hkrsDelta P))⁻¹ := by
      have hadd : 6 * hkrsDelta P + hkrsDelta P = 1 - P.c := by rw [hkrsDelta_eq]; ring
      rw [← hadd, Real.rpow_add hrpos, div_eq_mul_inv, mul_inv]
      have hne : (hkrsRSeq P m : ℝ) ^ hkrsDelta P ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
      field_simp [hne]
    calc
      (H.numRegions ⟨m, by omega⟩ : ℝ) *
          (1 + (3 * (Nat.clog 2 (C_reg * hkrsRSeq P (m + 1) + 1) : ℝ) + 5))
          ≤ (max 0 C_div * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c)) *
              ((3 * (Nat.clog 2 C_reg : ℝ) + 18) * (hkrsRSeq P m : ℝ) ^ hkrsDelta P) := hmul
      _ = max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
            ((hkrsRSeq P m : ℝ) ^ hkrsDelta P / (hkrsRSeq P m : ℝ) ^ (1 - P.c)) := by ring
      _ = max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
            ((hkrsRSeq P m : ℝ) ^ (6 * hkrsDelta P))⁻¹ := by rw [hpow_split]
  have hmid_sum : ∑ m ∈ Finset.Icc 1 (H.K - 1), (levelCap m : ℝ) ≤
      max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
        (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ := by
    calc
      ∑ m ∈ Finset.Icc 1 (H.K - 1), (levelCap m : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 (H.K - 1),
              max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
                ((hkrsRSeq P m : ℝ) ^ (6 * hkrsDelta P))⁻¹ :=
        Finset.sum_le_sum hmid_term
      _ = max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
            ∑ m ∈ Finset.Icc 1 (H.K - 1), ((hkrsRSeq P m : ℝ) ^ (6 * hkrsDelta P))⁻¹ := by
        rw [← Finset.mul_sum]
      _ ≤ max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
            ((1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ *
              ((hkrsRSeq P 1 : ℝ) ^ (6 * hkrsDelta P))⁻¹) := by
        apply mul_le_mul_of_nonneg_left
        · exact hkrsGeomSum_le P (by linarith [hkrsDelta_pos P]) le_rfl (H.K - 1)
        · positivity
      _ ≤ max 0 C_div * (n : ℝ) * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
            (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ := by
        have hinv1 : ((hkrsRSeq P 1 : ℝ) ^ (6 * hkrsDelta P))⁻¹ ≤ 1 := by
          have hr1 : (1 : ℝ) ≤ (hkrsRSeq P 1 : ℝ) := by
            have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P le_rfl)
            exact_mod_cast (by omega : 1 ≤ hkrsRSeq P 1)
          have hp1 : (1 : ℝ) ≤ (hkrsRSeq P 1 : ℝ) ^ (6 * hkrsDelta P) :=
            Real.one_le_rpow hr1 (by linarith [hkrsDelta_pos P])
          exact inv_le_one_of_one_le₀ hp1
        have hden : 0 < 1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)) := by
          have hlt : (2 : ℝ) ^ (-(6 * hkrsDelta P)) < 1 := by
            rw [Real.rpow_neg (by norm_num)]
            exact inv_lt_one_of_one_lt₀
              (Real.one_lt_rpow (by norm_num) (by linarith [hkrsDelta_pos P]))
          linarith
        have hstep : (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ *
              ((hkrsRSeq P 1 : ℝ) ^ (6 * hkrsDelta P))⁻¹ ≤
            (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hinv1 (inv_nonneg.mpr hden.le)
        rw [mul_one] at hstep
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hK_le : (H.K : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hV.K_le
  have htot_nat : 1 + ((forFinM N st0 stepSrc).countQueries (RealOp.honest inp) +
      (forFinM H.K ((forFinM N st0 stepSrc).eval (RealOp.honest inp))
        (fun lvl stL ↦ forFinM (H.numRegions lvl.castSucc) stL
          (initInnerStepM (Q := Q) H hV.numRegions_zero lvl))).countQueries
            (RealOp.honest inp)) ≤
      1 + N + H.K + ∑ lvl ∈ Finset.range H.K, levelCap lvl := by omega
  have htot_R : ((1 + ((forFinM N st0 stepSrc).countQueries (RealOp.honest inp) +
      (forFinM H.K ((forFinM N st0 stepSrc).eval (RealOp.honest inp))
        (fun lvl stL ↦ forFinM (H.numRegions lvl.castSucc) stL
          (initInnerStepM (Q := Q) H hV.numRegions_zero lvl))).countQueries
            (RealOp.honest inp)) : ℕ) : ℝ) ≤
      1 + (N : ℝ) + (H.K : ℝ) + ∑ lvl ∈ Finset.range H.K, (levelCap lvl : ℝ) := by
    exact_mod_cast htot_nat
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)) := by
    have hlt : (2 : ℝ) ^ (-(6 * hkrsDelta P)) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀
        (Real.one_lt_rpow (by norm_num) (by linarith [hkrsDelta_pos P]))
    linarith
  have hB_nn : 0 ≤ max 0 C_div * (3 * (Nat.clog 2 C_reg : ℝ) + 18) *
      (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹ := by positivity
  have hA_ge : 1 ≤ hkrsHeapOpCost P C_reg 0 := hkrsHeapOpCost_ge_one P C_reg 0
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  refine htot_R.trans ?_
  rw [hrange_split, h0_eq]
  unfold hkrsInitConst
  nlinarith

end HeapAndInitCosts

/-! ### Ancestor Helpers & `propagateUpM` Specification / Cost -/

section PropagateUp

variable {Q : Type} (inp : Q → ℝ)

theorem regAnc_zero_eq_anc {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (ℓ : ℕ) (hℓ : ℓ ≤ H.K) (x : Fin N) :
    H.regAnc 0 ℓ (Nat.zero_le _) hℓ (Fin.cast hN0.symm x) = H.anc hN0 ℓ hℓ x := by
  induction ℓ with
  | zero => rw [RegionHierarchy.regAnc_self, RegionHierarchy.anc_zero]; rfl
  | succ ℓ ih =>
    rw [H.regAnc_succ (Nat.zero_le _) hℓ, H.anc_succ, ih (Nat.le_of_succ_le hℓ)]

theorem anc_val_eq {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    {a b : ℕ} (ha : a ≤ H.K) (hb : b ≤ H.K) (x : Fin N) (hab : a = b) :
    (H.anc hN0 a ha x).val = (H.anc hN0 b hb x).val := by
  subst hab; rfl

theorem anc_eq_of_eq {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    {m ℓ : ℕ} (hmℓ : m ≤ ℓ) (hℓ : ℓ ≤ H.K) {x y : Fin N}
    (heq : H.anc hN0 m (hmℓ.trans hℓ) x = H.anc hN0 m (hmℓ.trans hℓ) y) :
    H.anc hN0 ℓ hℓ x = H.anc hN0 ℓ hℓ y := by
  induction ℓ with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact heq
  | succ ℓ ih =>
    by_cases hlt : m ≤ ℓ
    · rw [H.anc_succ, H.anc_succ, ih hlt (Nat.le_of_succ_le hℓ) heq]
    · have hmeq : m = ℓ + 1 := by omega
      subst hmeq; exact heq

theorem anc_regAnc_eq {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    {m ℓ : ℕ} (hmℓ : m ≤ ℓ) (hℓ : ℓ ≤ H.K) (x : Fin N) :
    H.anc hN0 ℓ hℓ x = H.regAnc m ℓ hmℓ hℓ (H.anc hN0 m (hmℓ.trans hℓ) x) := by
  induction ℓ with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rw [RegionHierarchy.regAnc_self]
  | succ ℓ ih =>
    by_cases hlt : m ≤ ℓ
    · rw [H.anc_succ, H.regAnc_succ hlt hℓ, ih hlt (Nat.le_of_succ_le hℓ)]
    · have hmeq : m = ℓ + 1 := by omega
      subst hmeq; rw [H.regAnc_self]

/-- Partial heap invariant during `propagateUpM`: all levels `< m` and all unpopped regions off
the ancestor chain of `w` satisfy `HeapsValid.unpopped_spec`. -/
structure HeapsValidExceptW {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v w : Fin N) (m : ℕ) (st : HKRSState ℝ N H) : Prop where
  heap_valid : ∀ (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ)), (st.heaps lvl R).Valid
  popped_not_mem : ∀ (lvl : Fin H.K),
    let r := H.anc hN0 lvl.val lvl.isLt.le v
    let par := vget (H.parent lvl) r
    ∀ hslot : vget (H.childSlot lvl) r < vget (H.childCap lvl) par,
      ¬ (st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩
  unpopped_spec : ∀ (lvl : Fin H.K) (r : Fin (H.numRegions lvl.castSucc)),
    r ≠ H.anc hN0 lvl.val lvl.isLt.le v →
    (lvl.val < m ∨ r ≠ H.anc hN0 lvl.val lvl.isLt.le w) →
    let par := vget (H.parent lvl) r
    ∀ hslot : vget (H.childSlot lvl) r < vget (H.childCap lvl) par,
      ((st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩ ↔
        ∃ x : Fin N, H.anc hN0 lvl.val lvl.isLt.le x = r ∧ vget st.active x = true) ∧
      ((st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩ →
        let k := vget (st.heaps lvl par).key ⟨vget (H.childSlot lvl) r, hslot⟩
        (∃ x : Fin N, H.anc hN0 lvl.val lvl.isLt.le x = r ∧
          vget st.active x = true ∧ vget st.dist x = some k) ∧
        (∀ x d, H.anc hN0 lvl.val lvl.isLt.le x = r →
          vget st.active x = true → vget st.dist x = some d → k ≤ d))

/-- Once `H.anc m v = H.anc m w`, `HeapsValidExceptW ... m` implies full `HeapsValid` at level `0`
rooted at `v`. -/
theorem HeapsValidExceptW.toHeapsValid {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {v w : Fin N} {m : ℕ} (hm : m ≤ H.K) {st : HKRSState ℝ N H}
    (hE : HeapsValidExceptW H hN0 v w m st)
    (heq : H.anc hN0 m hm v = H.anc hN0 m hm w) :
    HeapsValid H hN0 0 (Nat.zero_le _) (Fin.cast hN0.symm v) st := by
  refine ⟨hE.heap_valid, fun lvl _ hslot ↦ ?_, fun lvl r hne hslot ↦ ?_⟩
  · have hanc := regAnc_zero_eq_anc H hN0 lvl.val lvl.isLt.le v
    have hpop := hE.popped_not_mem lvl (by rwa [← hanc])
    intro hm'
    exact hpop (heap_mem_of_reg_eq (st := st) (lvl := lvl)
      (congrArg (vget (H.parent lvl)) hanc.symm)
      (congrArg (vget (H.childSlot lvl)) hanc.symm) hm')
  · have hne' : r ≠ H.anc hN0 lvl.val lvl.isLt.le v := by
      rw [← regAnc_zero_eq_anc H hN0 lvl.val lvl.isLt.le v]
      exact hne (Nat.zero_le _)
    have hcond : lvl.val < m ∨ r ≠ H.anc hN0 lvl.val lvl.isLt.le w := by
      by_cases hlt : lvl.val < m
      · exact Or.inl hlt
      · right
        have hge : m ≤ lvl.val := by omega
        rw [← anc_eq_of_eq H hN0 hge lvl.isLt.le heq]
        exact hne'
    exact hE.unpopped_spec lvl r hne' hcond hslot

/-- Exact correctness of `propagateUpM`: preserves `dist`/`pred`/`active` and restores full
`HeapsValid` rooted at `v` once `curU = anc m v` and `curV = anc m w` meet at their LCA. -/
theorem propagateUpM_spec {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {v w : Fin N} {cand : ℝ} :
    ∀ (k : ℕ) (m : ℕ) (hm : m ≤ H.K), H.K - m = k → ∀ (st : HKRSState ℝ N H),
      H.anc hV.numRegions_zero m hm v ≠ H.anc hV.numRegions_zero m hm w →
      vget st.active w = true →
      vget st.dist w = some cand →
      HeapsValidExceptW H hV.numRegions_zero v w m st →
      let st' := (propagateUpM (R := ℝ) (Q := Q) H cand m hm
        (H.anc hV.numRegions_zero m hm v) (H.anc hV.numRegions_zero m hm w) st).eval
          (RealOp.honest inp)
      st'.dist = st.dist ∧ st'.pred = st.pred ∧ st'.active = st.active ∧
      HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st' := by
  classical
  intro k
  induction k with
  | zero =>
    intro m hm hk _ hne _ _ _
    have hmK : m = H.K := by omega
    subst hmK
    exfalso
    apply hne
    apply Fin.ext
    have htop := hV.numRegions_top
    have h1 := (H.anc hV.numRegions_zero H.K le_rfl v).isLt
    have h2 := (H.anc hV.numRegions_zero H.K le_rfl w).isLt
    omega
  | succ k ih =>
    intro m hm hk st hne hactw hdistw hE
    have hlt : m < H.K := by omega
    let lvl : Fin H.K := ⟨m, hlt⟩
    let curU := H.anc hV.numRegions_zero m hm v
    let curV := H.anc hV.numRegions_zero m hm w
    let parU := vget (H.parent lvl) curU
    let parV := vget (H.parent lvl) curV
    have hparU_eq : parU = H.anc hV.numRegions_zero (m + 1) hlt v :=
      (H.anc_succ hV.numRegions_zero m hlt v).symm
    have hparV_eq : parV = H.anc hV.numRegions_zero (m + 1) hlt w :=
      (H.anc_succ hV.numRegions_zero m hlt w).symm
    have hslot := hV.slot_lt lvl curV
    rw [propagateUpM_eq, dite_eq_left hlt]
    let slotV : Fin (vget (H.childCap lvl) parV) := ⟨vget (H.childSlot lvl) curV, hslot⟩
    let keyV : ℝ :=
      if hm0 : m = 0 then cand
      else
        let prevLvl : Fin H.K := ⟨m - 1, by omega⟩
        let curV' : Fin (H.numRegions prevLvl.succ) :=
          Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) curV
        match (st.heaps prevLvl curV').peekMin with
        | some (_, k0) => k0
        | none => cand
    have hkeyV_spec :
        (∃ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = curV ∧
          vget st.active x = true ∧ vget st.dist x = some keyV) ∧
        (∀ x d, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = curV →
          vget st.active x = true → vget st.dist x = some d → keyV ≤ d) := by
      dsimp only [keyV]
      by_cases hm0 : m = 0
      · rw [dite_eq_left hm0]
        subst hm0
        refine ⟨⟨w, rfl, hactw, hdistw⟩, fun x d hx _ hd ↦ ?_⟩
        have hxw : x = w := by
          dsimp only [lvl, curV] at hx
          rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hx
          exact Fin.ext (by simpa using congrArg Fin.val hx)
        subst hxw
        rw [hdistw] at hd; cases hd; exact le_rfl
      · rw [dite_eq_right hm0]
        let prevLvl : Fin H.K := ⟨m - 1, by omega⟩
        let curV' : Fin (H.numRegions prevLvl.succ) :=
          Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) curV
        have hanc_eq : ∀ x : Fin N,
            H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = curV ↔
            H.anc hV.numRegions_zero (prevLvl.val + 1) prevLvl.isLt x = curV' := by
          intro x
          have hv1 := anc_val_eq H hV.numRegions_zero lvl.isLt.le prevLvl.isLt x
            (by dsimp [lvl, prevLvl]; omega)
          have hv2 : curV'.val = curV.val := rfl
          constructor <;> intro h <;> apply Fin.ext
          · have hv3 := congrArg Fin.val h; rw [← hv1, hv3, ← hv2]
          · have hv3 := congrArg Fin.val h; rw [hv1, hv3, hv2]
        have hchild_ok : ∀ rc : Fin (H.numRegions prevLvl.castSucc),
            vget (H.parent prevLvl) rc = curV' →
            rc ≠ H.anc hV.numRegions_zero prevLvl.val prevLvl.isLt.le v := by
          intro rc hrc heq
          apply hne
          apply (hanc_eq v).mpr
          rw [H.anc_succ, ← heq, hrc]
        have hhv := hE.heap_valid prevLvl curV'
        obtain ⟨hnoneP, hsomeP⟩ := hhv.peekMin_spec
        -- `curV'` contains active `w`, so `peekMin` cannot be `none`.
        cases hpk : (st.heaps prevLvl curV').peekMin with
        | none =>
          exfalso
          have hnomem := (hnoneP.mp hpk).2
          set rw0 := H.anc hV.numRegions_zero prevLvl.val prevLvl.isLt.le w
          have hrwp : vget (H.parent prevLvl) rw0 = curV' := by
            rw [← H.anc_succ]; exact (hanc_eq w).mp rfl
          have hsw := hV.slot_lt prevLvl rw0
          have hspec := hE.unpopped_spec prevLvl rw0 (hchild_ok rw0 hrwp)
            (Or.inl (by dsimp [prevLvl]; omega)) hsw
          have hmem := hspec.1.mpr ⟨w, rfl, hactw⟩
          exact hnomem ⟨vget (H.childSlot prevLvl) rw0, by rw [← hrwp]; exact hsw⟩
            (heap_mem_of_reg_eq hrwp.symm rfl hmem)
        | some sk =>
          obtain ⟨hmem, hkey, hmin⟩ := hsomeP sk.1 sk.2 hpk
          obtain ⟨hltc, hp, hsl⟩ := hV.child_slice_bij prevLvl curV' sk.1.val sk.1.isLt
          let rc : Fin (H.numRegions prevLvl.castSucc) :=
            ⟨vget (H.childStart prevLvl) curV' + sk.1.val, hltc⟩
          have hsc := hV.slot_lt prevLvl rc
          have hspec := hE.unpopped_spec prevLvl rc (hchild_ok rc hp)
            (Or.inl (by dsimp [prevLvl]; omega)) hsc
          have hmem_r : (st.heaps prevLvl (vget (H.parent prevLvl) rc)).mem
              ⟨vget (H.childSlot prevLvl) rc, hsc⟩ :=
            heap_mem_of_reg_eq hp hsl hmem
          have hkey_r : vget (st.heaps prevLvl (vget (H.parent prevLvl) rc)).key
              ⟨vget (H.childSlot prevLvl) rc, hsc⟩ = sk.2 :=
            (heap_key_of_reg_eq hp hsl).trans hkey
          obtain ⟨⟨x, hxr, hxact, hxd⟩, _⟩ := hspec.2 hmem_r
          rw [hkey_r] at hxd
          refine ⟨⟨x, (hanc_eq x).mpr (by rw [H.anc_succ, hxr, hp]), hxact, hxd⟩,
            fun y dy hy hyact hyd ↦ ?_⟩
          rw [hanc_eq] at hy
          set ry := H.anc hV.numRegions_zero prevLvl.val prevLvl.isLt.le y
          have hryp : vget (H.parent prevLvl) ry = curV' := by rw [← H.anc_succ]; exact hy
          have hsy := hV.slot_lt prevLvl ry
          have hspecY := hE.unpopped_spec prevLvl ry (hchild_ok ry hryp)
            (Or.inl (by dsimp [prevLvl]; omega)) hsy
          have hmemY := hspecY.1.mpr ⟨y, rfl, hyact⟩
          have hleY := (hspecY.2 hmemY).2 y dy rfl hyact hyd
          have hleK : sk.2 ≤ vget (st.heaps prevLvl (vget (H.parent prevLvl) ry)).key
              ⟨vget (H.childSlot prevLvl) ry, hsy⟩ := by
            have hmemYR : (st.heaps prevLvl curV').mem
                ⟨vget (H.childSlot prevLvl) ry, by rw [← hryp]; exact hsy⟩ :=
              heap_mem_of_reg_eq hryp.symm rfl hmemY
            have h1 := hmin ⟨vget (H.childSlot prevLvl) ry, by rw [← hryp]; exact hsy⟩ hmemYR
            rw [heap_key_of_reg_eq hryp
              (s2 := ⟨vget (H.childSlot prevLvl) ry, by rw [← hryp]; exact hsy⟩) rfl]
            exact h1
          exact hleK.trans hleY
    dsimp only
    rw [dite_eq_left hslot, FreeM.eval_bind]
    set h' := (IdxMinHeap.upsertM (Q := Q) (st.heaps lvl parV) slotV keyV).eval
      (RealOp.honest inp)
    set st1 := st.setHeap lvl parV h'
    obtain ⟨hv', hmem', hmem_ne, hkey', hkey_ne⟩ :=
      IdxMinHeap.upsertM_spec inp (hE.heap_valid lvl parV) slotV keyV
    -- Helper: distinct children of `parV` at level `lvl` have distinct slots.
    have hslot_ne : ∀ (r : Fin (H.numRegions lvl.castSucc)),
        r ≠ curV → (hrp : vget (H.parent lvl) r = parV) →
        ∀ hsr : vget (H.childSlot lvl) r < vget (H.childCap lvl) (vget (H.parent lvl) r),
          (⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hsr⟩ :
            Fin (vget (H.childCap lvl) parV)) ≠ slotV := by
      intro r hrne hrp hsr heq
      have hval := congrArg Fin.val heq
      dsimp only [slotV] at hval
      have h1 := hV.child_slice_eq lvl r
      have h2 := hV.child_slice_eq lvl curV
      dsimp only [parV] at hrp
      rw [hrp] at h1
      exact hrne (Fin.ext (by omega))
    -- Establish `HeapsValidExceptW H _ v w (m + 1) st1`.
    have hE1 : HeapsValidExceptW H hV.numRegions_zero v w (m + 1) st1 := by
      refine ⟨fun l R ↦ ?_, fun l hsr ↦ ?_, fun l r hrne hcond hsr ↦ ?_⟩
      · by_cases hl : l = lvl
        · subst hl
          by_cases hR : R = parV
          · subst hR; rw [HKRSState.heaps_setHeap_self]; exact hv'
          · rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hR]; exact hE.heap_valid lvl R
        · rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl]; exact hE.heap_valid l R
      · by_cases hl : l = lvl
        · subst hl
          by_cases hrp : vget (H.parent lvl) (H.anc hV.numRegions_zero lvl.val lvl.isLt.le v) = parV
          · have hsne := hslot_ne (H.anc hV.numRegions_zero lvl.val lvl.isLt.le v) hne hrp hsr
            intro hm1
            have hm2 : (st1.heaps lvl parV).mem
                ⟨vget (H.childSlot lvl) (H.anc hV.numRegions_zero lvl.val lvl.isLt.le v),
                  by rw [← hrp]; exact hsr⟩ :=
              heap_mem_of_reg_eq hrp.symm rfl hm1
            rw [HKRSState.heaps_setHeap_self, hmem_ne _ hsne] at hm2
            exact hE.popped_not_mem lvl hsr (heap_mem_of_reg_eq hrp rfl hm2)
          · rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hrp]
            exact hE.popped_not_mem lvl hsr
        · rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl]
          exact hE.popped_not_mem l hsr
      · by_cases hl : l = lvl
        · subst hl
          by_cases hrc : r = curV
          · subst hrc
            change ((((st.setHeap lvl parV h').heaps lvl parV).mem slotV ↔ _) ∧ _)
            rw [HKRSState.heaps_setHeap_self]
            obtain ⟨⟨x0, hx0r, hx0a, hx0d⟩, hmink⟩ := hkeyV_spec
            refine ⟨⟨fun _ ↦ ⟨x0, hx0r, by rw [HKRSState.active_setHeap]; exact hx0a⟩,
              fun _ ↦ hmem'⟩, fun _ ↦ ?_⟩
            rw [hkey', HKRSState.active_setHeap, HKRSState.dist_setHeap]
            exact ⟨⟨x0, hx0r, hx0a, hx0d⟩, hmink⟩
          · have hprev := hE.unpopped_spec lvl r hrne (Or.inr hrc) hsr
            by_cases hrp : vget (H.parent lvl) r = parV
            · have hsne := hslot_ne r hrc hrp hsr
              let sPar : Fin (vget (H.childCap lvl) parV) :=
                ⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hsr⟩
              have hmem_iff :
                  (st1.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hsr⟩ ↔
                  (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hsr⟩ := by
                constructor
                · intro hm0
                  have hm1 : (st1.heaps lvl parV).mem sPar := heap_mem_of_reg_eq hrp.symm rfl hm0
                  rw [HKRSState.heaps_setHeap_self, hmem_ne sPar hsne] at hm1
                  exact heap_mem_of_reg_eq hrp rfl hm1
                · intro hm0
                  have hm1 : (st.heaps lvl parV).mem sPar := heap_mem_of_reg_eq hrp.symm rfl hm0
                  have hm2 : (st1.heaps lvl parV).mem sPar := by
                    rw [HKRSState.heaps_setHeap_self, hmem_ne sPar hsne]; exact hm1
                  exact heap_mem_of_reg_eq hrp rfl hm2
              have hkey_eq :
                  vget (st1.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩ =
                  vget (st.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r,
                    hsr⟩ := by
                calc
                  vget (st1.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩
                      = vget (st1.heaps lvl parV).key sPar := heap_key_of_reg_eq hrp rfl
                  _ = vget (st.heaps lvl parV).key sPar := by
                        rw [HKRSState.heaps_setHeap_self, hkey_ne sPar hsne]
                  _ = vget (st.heaps lvl (vget (H.parent lvl) r)).key
                        ⟨vget (H.childSlot lvl) r, hsr⟩ := heap_key_of_reg_eq hrp.symm rfl
              refine ⟨hmem_iff.trans (by
                  simpa [st1, HKRSState.active_setHeap] using hprev.1), fun hm0 ↦ ?_⟩
              dsimp only
              rw [hkey_eq, HKRSState.active_setHeap, HKRSState.dist_setHeap]
              exact hprev.2 (hmem_iff.mp hm0)
            · change (((st1.heaps lvl (vget (H.parent lvl) r)).mem
                ⟨vget (H.childSlot lvl) r, hsr⟩ ↔ _) ∧ _)
              rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hrp,
                HKRSState.active_setHeap, HKRSState.dist_setHeap]
              exact hprev
        · have hcond' : l.val < m ∨ r ≠ H.anc hV.numRegions_zero l.val l.isLt.le w := by
            rcases hcond with hlt1 | hneW
            · have : l.val ≠ m := fun heq ↦ hl (Fin.ext heq)
              exact Or.inl (by omega)
            · exact Or.inr hneW
          have hprev := hE.unpopped_spec l r hrne hcond' hsr
          change (((st1.heaps l (vget (H.parent l) r)).mem ⟨vget (H.childSlot l) r, hsr⟩ ↔ _) ∧ _)
          rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl,
            HKRSState.active_setHeap, HKRSState.dist_setHeap]
          exact hprev
    -- Rewrite `keyV` in the goal directly to match `st1` without duplicating `match` helpers.
    have hgoal_key : ∀ (k0 : ℝ), k0 = keyV →
        let r := (if parU = parV then pure (f := RealM ℝ Q) (st.setHeap lvl parV
          ((IdxMinHeap.upsertM (Q := Q) (st.heaps lvl parV) slotV k0).eval (RealOp.honest inp)))
         else propagateUpM H cand (m + 1) hlt parU parV (st.setHeap lvl parV
          ((IdxMinHeap.upsertM (Q := Q) (st.heaps lvl parV) slotV k0).eval
            (RealOp.honest inp)))).eval (RealOp.honest inp)
        r.dist = st.dist ∧ r.pred = st.pred ∧ r.active = st.active ∧
        HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
          (Fin.cast hV.numRegions_zero.symm v) r := by
      intro k0 hk0
      subst hk0
      by_cases hpEq : parU = parV
      · rw [ite_eq_left hpEq, FreeM.eval_pure]
        have hfin := hE1.toHeapsValid hlt (hparU_eq.symm.trans (hpEq.trans hparV_eq))
        exact ⟨HKRSState.dist_setHeap .., HKRSState.pred_setHeap .., HKRSState.active_setHeap ..,
          hfin⟩
      · rw [ite_eq_right hpEq]
        have hpNe : H.anc hV.numRegions_zero (m + 1) hlt v ≠
            H.anc hV.numRegions_zero (m + 1) hlt w := by
          rw [← hparU_eq, ← hparV_eq]; exact hpEq
        have hrec := ih (m + 1) hlt (by omega) st1 hpNe
          (by rw [HKRSState.active_setHeap]; exact hactw)
          (by rw [HKRSState.dist_setHeap]; exact hdistw) hE1
        rw [← hparU_eq, ← hparV_eq] at hrec
        simpa [st1, HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
          using hrec
    apply hgoal_key
    dsimp only [keyV]
    by_cases hm0 : m = 0
    · rw [dite_eq_left hm0, dite_eq_left hm0]
    · rw [dite_eq_right hm0, dite_eq_right hm0]
      cases (st.heaps ⟨m - 1, by omega⟩
        (Fin.cast (by congr 1; exact Fin.ext (by dsimp; omega)) curV)).peekMin <;> rfl

/-- Query-cost bound of `propagateUpM`: sums `hkrsHeapOpCost` strictly over levels
`m ≤ ℓ < H.lcaLevel hN0 v w`. -/
theorem propagateUpM_cost {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {v w : Fin N} {cand : ℝ} :
    ∀ (k : ℕ) (m : ℕ) (hm : m ≤ H.K), H.K - m = k → ∀ (st : HKRSState ℝ N H),
      H.anc hV.numRegions_zero m hm v ≠ H.anc hV.numRegions_zero m hm w →
      ((propagateUpM (R := ℝ) (Q := Q) H cand m hm
        (H.anc hV.numRegions_zero m hm v) (H.anc hV.numRegions_zero m hm w) st).countQueries
          (RealOp.honest inp) : ℝ) ≤
        ∑ ℓ ∈ Finset.Ico m H.K,
          if hℓ : ℓ < H.K then
            if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le w then
              hkrsHeapOpCost P C_reg ℓ
            else 0
          else 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro m hm hk _ hne
    have hmK : m = H.K := by omega
    subst hmK
    exfalso
    apply hne
    apply Fin.ext
    have htop := hV.numRegions_top
    have h1 := (H.anc hV.numRegions_zero H.K le_rfl v).isLt
    have h2 := (H.anc hV.numRegions_zero H.K le_rfl w).isLt
    omega
  | succ k ih =>
    intro m hm hk st hne
    have hlt : m < H.K := by omega
    let lvl : Fin H.K := ⟨m, hlt⟩
    let curU := H.anc hV.numRegions_zero m hm v
    let curV := H.anc hV.numRegions_zero m hm w
    let parU := vget (H.parent lvl) curU
    let parV := vget (H.parent lvl) curV
    have hparU_eq : parU = H.anc hV.numRegions_zero (m + 1) hlt v :=
      (H.anc_succ hV.numRegions_zero m hlt v).symm
    have hparV_eq : parV = H.anc hV.numRegions_zero (m + 1) hlt w :=
      (H.anc_succ hV.numRegions_zero m hlt w).symm
    have hslot := hV.slot_lt lvl curV
    rw [propagateUpM_eq, dite_eq_left hlt]
    dsimp only
    rw [dite_eq_left hslot, FreeM.countQueries_bind]
    have hIco : Finset.Ico m H.K = insert m (Finset.Ico (m + 1) H.K) := by
      ext ℓ; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    rw [dite_eq_left hlt, ite_eq_left hne]
    by_cases hpEq : parU = parV
    · rw [ite_eq_left hpEq, FreeM.countQueries_pure, add_zero]
      have hrest_nn : 0 ≤ ∑ ℓ ∈ Finset.Ico (m + 1) H.K,
          if hℓ : ℓ < H.K then
            if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le w then
              hkrsHeapOpCost P C_reg ℓ
            else 0
          else 0 := Finset.sum_nonneg fun ℓ _ ↦ by
        split_ifs
        · exact (hkrsHeapOpCost_pos P C_reg ℓ).le
        · exact le_rfl
        · exact le_rfl
      exact (upsertM_cost_le_hkrs (Q := Q) inp hV lvl parV
        (st.heaps lvl parV) ⟨vget (H.childSlot lvl) curV, hslot⟩ _).trans
        (le_add_of_nonneg_right hrest_nn)
    · rw [ite_eq_right hpEq, Nat.cast_add]
      have hpNe : H.anc hV.numRegions_zero (m + 1) hlt v ≠
          H.anc hV.numRegions_zero (m + 1) hlt w := by
        rw [← hparU_eq, ← hparV_eq]; exact hpEq
      refine add_le_add (upsertM_cost_le_hkrs (Q := Q) inp hV lvl parV
        (st.heaps lvl parV) ⟨vget (H.childSlot lvl) curV, hslot⟩ _) ?_
      have hrec : ∀ stNext,
          ((propagateUpM (R := ℝ) (Q := Q) H cand (m + 1) hlt parU parV stNext).countQueries
            (RealOp.honest inp) : ℝ) ≤
          ∑ ℓ ∈ Finset.Ico (m + 1) H.K,
            if hℓ : ℓ < H.K then
              if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le w then
                hkrsHeapOpCost P C_reg ℓ
              else 0
            else 0 := fun stNext ↦ by
        have h := ih (m + 1) hlt (by omega) stNext hpNe
        rw [H.anc_succ, H.anc_succ] at h
        exact h
      exact hrec _

end PropagateUp

/-! ### `relaxEdgeM`, `relaxListM`, and `processVertexM` Specifications & Costs -/

section VertexRelaxation

variable {Q : Type} (inp : Q → ℝ)

/-- Partial distance validity during `relaxListM` on vertex `v`, where edges still in `rest`
from `v` have not yet been relaxed. -/
structure DistValidPartial {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (v : Fin N) (rest : List (Fin N × ℝ))
    (dist : Vector (Option ℝ) N) (pred : Vector (Option (Fin N)) N)
    (active : Vector Bool N) : Prop where
  source_dist : ∀ x, vget isSource x = true → vget dist x = some 0
  active_some : ∀ x, vget active x = true → (vget dist x).isSome
  dist_ge_true : ∀ x, digraphDist g (maskSources isSource) x ≤ optToEReal (vget dist x)
  dist_upper : ∀ x d, vget dist x = some d →
    ∃ u, maskSources isSource u ∧ ∃ p : DWalk g u x, p.weight ≤ d
  inactive_relaxed : ∀ x dx, vget dist x = some dx → vget active x = false →
    ∀ y wt, g.HasEdge x y wt → (x = v → (y, wt) ∉ rest) →
      optToEReal (vget dist y) ≤ ((dx + wt : ℝ) : EReal)
  pred_acyclic : ∃ ts : Fin N → ℕ, ∀ x dx, vget dist x = some dx →
    vget isSource x = true ∨
      ∃ u du wt, vget pred x = some u ∧ vget dist u = some du ∧ g.HasEdge u x wt ∧
        du + wt ≤ dx ∧ (du < dx ∨ (du = dx ∧ ts u < ts x))

theorem DistValidPartial.toDistValid {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {v : Fin N} {dist : Vector (Option ℝ) N} {pred : Vector (Option (Fin N)) N}
    {active : Vector Bool N} (h : DistValidPartial g isSource v [] dist pred active) :
    DistValid g isSource dist pred active :=
  ⟨h.source_dist, h.active_some, h.dist_ge_true, h.dist_upper,
    fun x dx hdx ha y wt he ↦ h.inactive_relaxed x dx hdx ha y wt he (fun _ hmem ↦ by cases hmem),
    h.pred_acyclic⟩

theorem relaxEdgeM_spec {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N}
    {v w : Fin N} {dv wt : ℝ} {rest : List (Fin N × ℝ)} {st : HKRSState ℝ N H}
    (hdv : DistValidPartial g isSource v ((w, wt) :: rest) st.dist st.pred st.active)
    (hH : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st)
    (hdistv : vget st.dist v = some dv)
    (he : g.HasEdge v w wt) :
    let st' := (relaxEdgeM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv w wt st).eval
      (RealOp.honest inp)
    DistValidPartial g isSource v rest st'.dist st'.pred st'.active ∧
    HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st' ∧
    vget st'.dist v = some dv ∧
    vget st'.active v = vget st.active v ∧
    (∀ x, optToEReal (vget st'.dist x) ≤ optToEReal (vget st.dist x)) ∧
    (∀ x, vget st.active x = true → vget st'.active x = true) ∧
    (∀ x, vget st.active x = false → vget st'.active x = true →
      optToEReal (vget st'.dist x) < optToEReal (vget st.dist x)) ∧
    (∀ x, vget st'.dist x ≠ vget st.dist x →
      x = w ∧ vget st'.dist w = some (dv + wt) ∧ vget st'.active w = true ∧
      optToEReal (vget st'.dist w) < optToEReal (vget st.dist w)) ∧
    (∀ (S : Fin N → Prop) (μ : EReal), μ ≤ (dv : EReal) →
      (∀ y, S y → vget st.active y = true → μ ≤ optToEReal (vget st.dist y)) →
      ∀ y, S y → vget st'.active y = true → μ ≤ optToEReal (vget st'.dist y)) := by
  classical
  have hwt_nn : 0 ≤ wt := (AdjDigraph.nonnegWeights_iff g).mp hg v w wt he
  have hrelax_eval :
      (relaxEdgeM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv w wt st).eval
        (RealOp.honest inp) =
      if ((dv + wt : ℝ) : EReal) < optToEReal (vget st.dist w) then
        (propagateUpM (R := ℝ) (Q := Q) H (dv + wt) 0 (Nat.zero_le _)
          (Fin.cast hV.numRegions_zero.symm v) (Fin.cast hV.numRegions_zero.symm w)
          { st with
            dist := vset st.dist w (some (dv + wt))
            pred := vset st.pred w (some v)
            active := vset st.active w true }).eval (RealOp.honest inp)
      else st := by
    rw [relaxEdgeM_eq, FreeM.eval_bind, eval_rAdd]
    cases hdw : vget st.dist w with
    | none =>
      simp only [FreeM.eval_bind, FreeM.eval_pure, ite_true, optToEReal_none, EReal.coe_lt_top]
    | some oldD =>
      simp only [FreeM.eval_bind, eval_rLt, optToEReal_some, EReal.coe_lt_coe_iff,
        decide_eq_true_eq]
      split_ifs <;> simp
  rw [hrelax_eval]
  by_cases himp : ((dv + wt : ℝ) : EReal) < optToEReal (vget st.dist w)
  · rw [ite_eq_left himp]
    -- Strict improvement implies `w ≠ v` and `vget isSource w = false`.
    have hw_ne_v : w ≠ v := by
      intro hEq; subst hEq
      rw [hdistv, optToEReal_some, EReal.coe_lt_coe_iff] at himp
      linarith
    have hcand_ge_true : digraphDist g (maskSources isSource) w ≤ ((dv + wt : ℝ) : EReal) := by
      have hv_ge := hdv.dist_ge_true v
      rw [hdistv, optToEReal_some] at hv_ge
      have htri := digraphDist_le_add (g := g) (sources := maskSources isSource) he
      have h1 : digraphDist g (maskSources isSource) v + (wt : EReal) ≤
          (dv : EReal) + (wt : EReal) := add_le_add hv_ge le_rfl
      rw [← EReal.coe_add] at h1
      exact htri.trans h1
    have hnot_src : vget isSource w = false := by
      cases hs : vget isSource w
      · rfl
      · exfalso
        have hw0 := hdv.source_dist w hs
        rw [hw0, optToEReal_some, EReal.coe_lt_coe_iff] at himp
        have h0 := digraphDist_source_eq_zero hg (sources := maskSources isSource) hs
        rw [h0] at hcand_ge_true
        have hnn : (0 : ℝ) ≤ dv + wt := by exact_mod_cast hcand_ge_true
        linarith
    let st1 : HKRSState ℝ N H :=
      { st with
        dist := vset st.dist w (some (dv + wt))
        pred := vset st.pred w (some v)
        active := vset st.active w true }
    -- Prove `HeapsValidExceptW H _ v w 0 st1`.
    have hE0 : HeapsValidExceptW H hV.numRegions_zero v w 0 st1 := by
      refine ⟨hH.heap_valid, fun lvl hslot ↦ ?_, fun lvl r hrne hcond hslot ↦ ?_⟩
      · have hanc := regAnc_zero_eq_anc H hV.numRegions_zero lvl.val lvl.isLt.le v
        have hpop := hH.popped_not_mem lvl (Nat.zero_le _) (by rwa [hanc])
        intro hm'
        exact hpop (heap_mem_of_reg_eq (st := st) (lvl := lvl)
          (congrArg (vget (H.parent lvl)) hanc)
          (congrArg (vget (H.childSlot lvl)) hanc) hm')
      · have hrneW : r ≠ H.anc hV.numRegions_zero lvl.val lvl.isLt.le w := by
          rcases hcond with hlt0 | hneW
          · omega
          · exact hneW
        have hrneV : ∀ _ : 0 ≤ lvl.val, r ≠ H.regAnc 0 lvl.val (Nat.zero_le _) lvl.isLt.le
            (Fin.cast hV.numRegions_zero.symm v) := fun _ ↦ by
          rw [regAnc_zero_eq_anc]; exact hrne
        have hprev := hH.unpopped_spec lvl r hrneV hslot
        have hnoW : ∀ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r → x ≠ w := by
          intro x hx hxw; subst hxw; exact hrneW hx.symm
        dsimp only [st1]
        refine ⟨hprev.1.trans ⟨fun ⟨x, hx, ha⟩ ↦ ⟨x, hx, by
            rw [vget_vset_ne _ _ (hnoW x hx).symm]; exact ha⟩,
          fun ⟨x, hx, ha⟩ ↦ ⟨x, hx, by
            rw [vget_vset_ne _ _ (hnoW x hx).symm] at ha; exact ha⟩⟩, fun hm ↦ ?_⟩
        obtain ⟨⟨x, hx, ha, hd⟩, hmin⟩ := hprev.2 hm
        refine ⟨⟨x, hx, by rw [vget_vset_ne _ _ (hnoW x hx).symm]; exact ha,
            by rw [vget_vset_ne _ _ (hnoW x hx).symm]; exact hd⟩,
          fun y dy hy hya hyd ↦ ?_⟩
        rw [vget_vset_ne _ _ (hnoW y hy).symm] at hya hyd
        exact hmin y dy hy hya hyd
    have hanc0_ne : H.anc hV.numRegions_zero 0 (Nat.zero_le _) v ≠
        H.anc hV.numRegions_zero 0 (Nat.zero_le _) w := fun hEq ↦ by
      rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hEq
      exact hw_ne_v (Fin.ext (by simpa using congrArg Fin.val hEq.symm))
    obtain ⟨hdistP, hpredP, hactP, hHP⟩ := propagateUpM_spec (Q := Q) inp hV (cand := dv + wt)
      H.K 0 (Nat.zero_le _) (by omega) st1 hanc0_ne
      (by simp [st1, vget_vset_self]) (by simp [st1, vget_vset_self]) hE0
    rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hdistP hpredP hactP hHP
    set st' := (propagateUpM (R := ℝ) (Q := Q) H (dv + wt) 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) (Fin.cast hV.numRegions_zero.symm w) st1).eval
        (RealOp.honest inp)
    have hdist'_eq : st'.dist = vset st.dist w (some (dv + wt)) := hdistP
    have hpred'_eq : st'.pred = vset st.pred w (some v) := hpredP
    have hact'_eq : st'.active = vset st.active w true := hactP
    have hmono : ∀ x, optToEReal (vget st'.dist x) ≤ optToEReal (vget st.dist x) := by
      intro x
      rw [hdist'_eq]
      by_cases hxw : x = w
      · subst hxw; rw [vget_vset_self, optToEReal_some]; exact himp.le
      · rw [vget_vset_ne _ _ (Ne.symm hxw)]
    -- Prove `DistValidPartial` for `st'` with tail `rest`.
    have hdv' : DistValidPartial g isSource v rest st'.dist st'.pred st'.active := by
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x d hd ↦ ?_,
        fun x dx hdx hact y wt' hey hnot ↦ ?_, ?_⟩
      · have hxw : x ≠ w := fun hEq ↦ by subst hEq; rw [hnot_src] at hx; cases hx
        rw [hdist'_eq, vget_vset_ne _ _ (Ne.symm hxw)]
        exact hdv.source_dist x hx
      · rw [hdist'_eq]
        by_cases hxw : x = w
        · subst hxw; rw [vget_vset_self]; rfl
        · rw [hact'_eq, vget_vset_ne _ _ (Ne.symm hxw)] at hx
          rw [vget_vset_ne _ _ (Ne.symm hxw)]
          exact hdv.active_some x hx
      · rw [hdist'_eq]
        by_cases hxw : x = w
        · subst hxw; rw [vget_vset_self, optToEReal_some]; exact hcand_ge_true
        · rw [vget_vset_ne _ _ (Ne.symm hxw)]; exact hdv.dist_ge_true x
      · rw [hdist'_eq] at hd
        by_cases hxw : x = w
        · subst hxw; rw [vget_vset_self] at hd; cases hd
          obtain ⟨u, hu, p, hpw⟩ := hdv.dist_upper v dv hdistv
          exact ⟨u, hu, p.append (.cons he .nil), by
            rw [DWalk.weight_append, DWalk.weight_cons, DWalk.weight_nil]; linarith⟩
        · rw [vget_vset_ne _ _ (Ne.symm hxw)] at hd
          exact hdv.dist_upper x d hd
      · have hxw : x ≠ w := fun hEq ↦ by
          subst hEq; rw [hact'_eq, vget_vset_self] at hact; cases hact
        rw [hdist'_eq, vget_vset_ne _ _ (Ne.symm hxw)] at hdx
        rw [hact'_eq, vget_vset_ne _ _ (Ne.symm hxw)] at hact
        by_cases hhit : x = v ∧ y = w ∧ wt' = wt
        · rcases hhit with ⟨rfl, rfl, rfl⟩
          rw [hdistv] at hdx; cases hdx
          rw [hdist'_eq, vget_vset_self, optToEReal_some]
        · have hnot' : x = v → (y, wt') ∉ (w, wt) :: rest := by
            intro hxv hmem
            rw [List.mem_cons] at hmem
            rcases hmem with heq | hmemR
            · cases heq; exact hhit ⟨hxv, rfl, rfl⟩
            · exact hnot hxv hmemR
          exact (hmono y).trans (hdv.inactive_relaxed x dx hdx hact y wt' hey hnot')
      · obtain ⟨ts, hts⟩ := hdv.pred_acyclic
        let newTs : ℕ := 1 + Finset.univ.sup ts
        refine ⟨Function.update ts w newTs, fun x dx hdx ↦ ?_⟩
        rw [hdist'_eq] at hdx
        by_cases hxw : x = w
        · subst hxw
          rw [vget_vset_self] at hdx; cases hdx
          right
          refine ⟨v, dv, wt, ?_, ?_, he, le_rfl, ?_⟩
          · rw [hpred'_eq, vget_vset_self]
          · rw [hdist'_eq, vget_vset_ne _ _ hw_ne_v]; exact hdistv
          · by_cases hwt0 : wt = 0
            · right
              refine ⟨by linarith, ?_⟩
              rw [Function.update_of_ne hw_ne_v.symm, Function.update_self]
              have hle : ts v ≤ Finset.univ.sup ts := Finset.le_sup (Finset.mem_univ v)
              omega
            · left; have : 0 < wt := lt_of_le_of_ne hwt_nn (Ne.symm hwt0); linarith
        · rw [vget_vset_ne _ _ (Ne.symm hxw)] at hdx
          rcases hts x dx hdx with hsrc | ⟨u, du, wt', hpu, hdu, heu, hle, hlex⟩
          · exact Or.inl hsrc
          · right
            by_cases huw : u = w
            · subst huw
              have hlt_old : dv + wt < du := by
                rw [hdu, optToEReal_some, EReal.coe_lt_coe_iff] at himp; exact himp
              refine ⟨u, dv + wt, wt', ?_, ?_, heu, by linarith, Or.inl ?_⟩
              · rw [hpred'_eq, vget_vset_ne _ _ (Ne.symm hxw)]; exact hpu
              · rw [hdist'_eq, vget_vset_self]
              · rcases hlex with h1 | ⟨rfl, _⟩ <;> linarith
            · refine ⟨u, du, wt', ?_, ?_, heu, hle, ?_⟩
              · rw [hpred'_eq, vget_vset_ne _ _ (Ne.symm hxw)]; exact hpu
              · rw [hdist'_eq, vget_vset_ne _ _ (Ne.symm huw)]; exact hdu
              · rcases hlex with h1 | ⟨h1, h2⟩
                · exact Or.inl h1
                · right
                  rw [Function.update_of_ne huw, Function.update_of_ne hxw]
                  exact ⟨h1, h2⟩
    refine ⟨hdv', hHP, ?_, ?_, hmono, fun x hx ↦ ?_, fun x hfa hta ↦ ?_, fun x hne ↦ ?_,
      fun S μ hμ hS y hyS hya ↦ ?_⟩
    · rw [hdist'_eq, vget_vset_ne _ _ hw_ne_v]; exact hdistv
    · rw [hact'_eq, vget_vset_ne _ _ hw_ne_v]
    · rw [hact'_eq]
      by_cases hxw : x = w
      · subst hxw; rw [vget_vset_self]
      · rw [vget_vset_ne _ _ (Ne.symm hxw)]; exact hx
    · rw [hact'_eq] at hta
      by_cases hxw : x = w
      · subst hxw; rw [hdist'_eq, vget_vset_self, optToEReal_some]; exact himp
      · rw [vget_vset_ne _ _ (Ne.symm hxw)] at hta; rw [hfa] at hta; cases hta
    · rw [hdist'_eq] at hne
      by_cases hxw : x = w
      · subst hxw
        rw [hdist'_eq, hact'_eq, vget_vset_self, vget_vset_self, optToEReal_some]
        exact ⟨rfl, rfl, rfl, himp⟩
      · rw [vget_vset_ne _ _ (Ne.symm hxw)] at hne; exact absurd rfl hne
    · by_cases hyw : y = w
      · subst hyw
        rw [hdist'_eq, vget_vset_self, optToEReal_some]
        exact hμ.trans (by exact_mod_cast (by linarith : dv ≤ dv + wt))
      · rw [hact'_eq, vget_vset_ne _ _ (Ne.symm hyw)] at hya
        rw [hdist'_eq, vget_vset_ne _ _ (Ne.symm hyw)]
        exact hS y hyS hya
  · rw [ite_eq_right himp]
    have hle_w : optToEReal (vget st.dist w) ≤ ((dv + wt : ℝ) : EReal) := not_lt.mp himp
    have hdv' : DistValidPartial g isSource v rest st.dist st.pred st.active := by
      refine ⟨hdv.source_dist, hdv.active_some, hdv.dist_ge_true, hdv.dist_upper,
        fun x dx hdx hact y wt' hey hnot ↦ ?_, hdv.pred_acyclic⟩
      by_cases hhit : x = v ∧ y = w ∧ wt' = wt
      · rcases hhit with ⟨rfl, rfl, rfl⟩
        rw [hdistv] at hdx; cases hdx; exact hle_w
      · have hnot' : x = v → (y, wt') ∉ (w, wt) :: rest := by
          intro hxv hmem
          rw [List.mem_cons] at hmem
          rcases hmem with heq | hmemR
          · cases heq; exact hhit ⟨hxv, rfl, rfl⟩
          · exact hnot hxv hmemR
        exact hdv.inactive_relaxed x dx hdx hact y wt' hey hnot'
    exact ⟨hdv', hH, hdistv, rfl, fun _ ↦ le_rfl, fun _ h ↦ h,
      (fun _ hfa hta ↦ by rw [hfa] at hta; cases hta),
      fun _ hne ↦ absurd rfl hne, fun _ _ _ hS y hyS hya ↦ hS y hyS hya⟩

theorem relaxEdgeM_cost {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {v w : Fin N} {dv wt : ℝ} {st : HKRSState ℝ N H}
    (hdistv : vget st.dist v = some dv) (he : g.HasEdge v w wt) :
    ((relaxEdgeM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv w wt st).countQueries
        (RealOp.honest inp) : ℝ) ≤
      2 + hkrsHeapOpCost P C_reg 0 +
      ∑ ℓ ∈ Finset.Ico 1 H.K,
        if hℓ : ℓ < H.K then
          if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le w then
            hkrsHeapOpCost P C_reg ℓ
          else 0
        else 0 := by
  classical
  have hwt_nn : 0 ≤ wt := (AdjDigraph.nonnegWeights_iff g).mp hg v w wt he
  have hrelax_cost :
      (relaxEdgeM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv w wt st).countQueries
        (RealOp.honest inp) ≤
      2 + if ((dv + wt : ℝ) : EReal) < optToEReal (vget st.dist w) then
        (propagateUpM (R := ℝ) (Q := Q) H (dv + wt) 0 (Nat.zero_le _)
          (Fin.cast hV.numRegions_zero.symm v) (Fin.cast hV.numRegions_zero.symm w)
          { st with
            dist := vset st.dist w (some (dv + wt))
            pred := vset st.pred w (some v)
            active := vset st.active w true }).countQueries (RealOp.honest inp)
      else 0 := by
    rw [relaxEdgeM_eq, FreeM.countQueries_bind, cost_rAdd, eval_rAdd]
    cases hdw : vget st.dist w with
    | none =>
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, FreeM.eval_pure, ite_true,
        optToEReal_none, EReal.coe_lt_top]
      omega
    | some oldD =>
      simp only [FreeM.countQueries_bind, cost_rLt, eval_rLt, optToEReal_some, EReal.coe_lt_coe_iff,
        decide_eq_true_eq]
      split_ifs
      · omega
      · simp
  have hrelax_costR :
      ((relaxEdgeM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv w wt st).countQueries
          (RealOp.honest inp) : ℝ) ≤
      2 + if ((dv + wt : ℝ) : EReal) < optToEReal (vget st.dist w) then
        ((propagateUpM (R := ℝ) (Q := Q) H (dv + wt) 0 (Nat.zero_le _)
          (Fin.cast hV.numRegions_zero.symm v) (Fin.cast hV.numRegions_zero.symm w)
          { st with
            dist := vset st.dist w (some (dv + wt))
            pred := vset st.pred w (some v)
            active := vset st.active w true }).countQueries (RealOp.honest inp) : ℝ)
      else 0 := by
    split_ifs at hrelax_cost ⊢ <;> exact_mod_cast hrelax_cost
  have htail_nn : 0 ≤ ∑ ℓ ∈ Finset.Ico 1 H.K,
      if hℓ : ℓ < H.K then
        if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le w then
          hkrsHeapOpCost P C_reg ℓ
        else 0
      else 0 := Finset.sum_nonneg fun ℓ _ ↦ by
    split_ifs
    · exact (hkrsHeapOpCost_pos P C_reg ℓ).le
    · exact le_rfl
    · exact le_rfl
  refine hrelax_costR.trans ?_
  by_cases himp : ((dv + wt : ℝ) : EReal) < optToEReal (vget st.dist w)
  · rw [ite_eq_left himp]
    have hw_ne_v : w ≠ v := by
      intro hEq; subst hEq
      rw [hdistv, optToEReal_some, EReal.coe_lt_coe_iff] at himp; linarith
    have hanc0_ne : H.anc hV.numRegions_zero 0 (Nat.zero_le _) v ≠
        H.anc hV.numRegions_zero 0 (Nat.zero_le _) w := fun hEq ↦ by
      rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hEq
      exact hw_ne_v (Fin.ext (by simpa using congrArg Fin.val hEq.symm))
    have hprop := propagateUpM_cost (Q := Q) inp hV (cand := dv + wt) H.K 0 (Nat.zero_le _)
      (by omega)
      { st with
        dist := vset st.dist w (some (dv + wt))
        pred := vset st.pred w (some v)
        active := vset st.active w true } hanc0_ne
    have hIco : Finset.Ico 0 H.K = insert 0 (Finset.Ico 1 H.K) := by
      have hK1 := H.hK
      ext ℓ; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), dite_eq_left (by have := H.hK; omega),
      ite_eq_left hanc0_ne] at hprop
    rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hprop
    rw [add_assoc]
    exact add_le_add (le_refl (2 : ℝ)) hprop
  · rw [ite_eq_right himp]
    have h0_pos := (hkrsHeapOpCost_pos P C_reg 0).le
    linarith

/-- Static upper bound on the Real-RAM query cost of a single `processVertexM` execution on `v`. -/
@[expose] noncomputable def vertexProcessCost {N : ℕ} (g : AdjDigraph ℝ N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (P : SepParams) (C_reg : ℕ) (v : Fin N) : ℝ :=
  ((vget g.outAdj v).map fun e ↦
    2 + hkrsHeapOpCost P C_reg 0 +
    ∑ ℓ ∈ Finset.Ico 1 H.K,
      if hℓ : ℓ < H.K then
        if H.anc hN0 ℓ hℓ.le v ≠ H.anc hN0 ℓ hℓ.le e.1 then
          hkrsHeapOpCost P C_reg ℓ
        else 0
      else 0).sum

theorem vertexProcessCost_eq {N : ℕ} (g : AdjDigraph ℝ N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (P : SepParams) (C_reg : ℕ) (v : Fin N) :
    vertexProcessCost g H hN0 P C_reg v =
      ((vget g.outAdj v).map fun e ↦
        2 + hkrsHeapOpCost P C_reg 0 +
        ∑ ℓ ∈ Finset.Ico 1 H.K,
          if hℓ : ℓ < H.K then
            if H.anc hN0 ℓ hℓ.le v ≠ H.anc hN0 ℓ hℓ.le e.1 then
              hkrsHeapOpCost P C_reg ℓ
            else 0
          else 0).sum := by
  rfl

theorem relaxListM_spec {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} {v : Fin N} {dv : ℝ} :
    ∀ (edges : List (Fin N × ℝ)) (st : HKRSState ℝ N H),
      (∀ e ∈ edges, g.HasEdge v e.1 e.2) →
      DistValidPartial g isSource v edges st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st →
      vget st.dist v = some dv →
      let st' := (relaxListM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv edges st).eval
        (RealOp.honest inp)
      DistValid g isSource st'.dist st'.pred st'.active ∧
      HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st' ∧
      vget st'.dist v = some dv ∧
      vget st'.active v = vget st.active v ∧
      (∀ x, optToEReal (vget st'.dist x) ≤ optToEReal (vget st.dist x)) ∧
      (∀ x, vget st.active x = true → vget st'.active x = true) ∧
      (∀ x, vget st.active x = false → vget st'.active x = true →
        optToEReal (vget st'.dist x) < optToEReal (vget st.dist x)) ∧
      (∀ x, vget st'.dist x ≠ vget st.dist x → vget st'.active x = true) ∧
      (∀ x, vget st'.dist x ≠ vget st.dist x →
        ∃ wt, (x, wt) ∈ edges ∧ vget st'.dist x = some (dv + wt) ∧
          optToEReal (vget st'.dist x) < optToEReal (vget st.dist x)) ∧
      (∀ (S : Fin N → Prop) (μ : EReal), μ ≤ (dv : EReal) →
        (∀ y, S y → vget st.active y = true → μ ≤ optToEReal (vget st.dist y)) →
        ∀ y, S y → vget st'.active y = true → μ ≤ optToEReal (vget st'.dist y)) := by
  intro edges
  induction edges with
  | nil =>
    intro st _ hdv hH hdistv
    rw [relaxListM_nil, FreeM.eval_pure]
    exact ⟨hdv.toDistValid, hH, hdistv, rfl, fun _ ↦ le_rfl, fun _ h ↦ h,
      (fun _ hfa hta ↦ by rw [hfa] at hta; cases hta),
      fun _ hne ↦ absurd rfl hne, fun _ hne ↦ absurd rfl hne,
      fun _ _ _ hS y hyS hya ↦ hS y hyS hya⟩
  | cons e rest ih =>
    rcases e with ⟨w, wt⟩
    intro st hedges hdv hH hdistv
    rw [relaxListM_cons, FreeM.eval_bind]
    have he : g.HasEdge v w wt := hedges (w, wt) (List.mem_cons_self ..)
    obtain ⟨hdv1, hH1, hdistv1, hactv1, hmono1, hact1, hreact1, hchg1, hmin1⟩ :=
      relaxEdgeM_spec (Q := Q) inp hg hV hdv hH hdistv he
    set st1 := (relaxEdgeM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv w wt st).eval
      (RealOp.honest inp)
    obtain ⟨hdv2, hH2, hdistv2, hactv2, hmono2, hact2, hreact2, hactchg2, hwit2, hmin2⟩ :=
      ih st1 (fun e' he' ↦ hedges e' (List.mem_cons_of_mem _ he')) hdv1 hH1 hdistv1
    refine ⟨hdv2, hH2, hdistv2, hactv2.trans hactv1, fun x ↦ (hmono2 x).trans (hmono1 x),
      fun x hx ↦ hact2 x (hact1 x hx), fun x hfa hta ↦ ?_, fun x hne ↦ ?_, fun x hne ↦ ?_,
      fun S μ hμ hS ↦ hmin2 S μ hμ (hmin1 S μ hμ hS)⟩
    · cases ha1 : vget st1.active x with
      | true => exact lt_of_le_of_lt (hmono2 x) (hreact1 x hfa ha1)
      | false => exact lt_of_lt_of_le (hreact2 x ha1 hta) (hmono1 x)
    · by_cases h21 : vget ((relaxListM H hV.numRegions_zero v dv rest st1).eval
          (RealOp.honest inp)).dist x ≠ vget st1.dist x
      · exact hactchg2 x h21
      · push Not at h21
        have h10 : vget st1.dist x ≠ vget st.dist x := by rwa [← h21]
        obtain ⟨rfl, _, hactw, _⟩ := hchg1 x h10
        exact hact2 x hactw
    · by_cases h21 : vget ((relaxListM H hV.numRegions_zero v dv rest st1).eval
          (RealOp.honest inp)).dist x ≠ vget st1.dist x
      · obtain ⟨wt', hmem', hd', hlt'⟩ := hwit2 x h21
        exact ⟨wt', List.mem_cons_of_mem _ hmem', hd', lt_of_lt_of_le hlt' (hmono1 x)⟩
      · push Not at h21
        have h10 : vget st1.dist x ≠ vget st.dist x := by rwa [← h21]
        obtain ⟨rfl, hd1, _, hlt1⟩ := hchg1 x h10
        exact ⟨wt, List.mem_cons_self .., h21.trans hd1, by rw [h21]; exact hlt1⟩

theorem relaxListM_cost {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} {v : Fin N} {dv : ℝ} :
    ∀ (edges : List (Fin N × ℝ)) (st : HKRSState ℝ N H),
      (∀ e ∈ edges, g.HasEdge v e.1 e.2) →
      DistValidPartial g isSource v edges st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st →
      vget st.dist v = some dv →
      ((relaxListM (R := ℝ) (Q := Q) H hV.numRegions_zero v dv edges st).countQueries
          (RealOp.honest inp) : ℝ) ≤
        (edges.map fun e ↦
          2 + hkrsHeapOpCost P C_reg 0 +
          ∑ ℓ ∈ Finset.Ico 1 H.K,
            if hℓ : ℓ < H.K then
              if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le e.1 then
                hkrsHeapOpCost P C_reg ℓ
              else 0
            else 0).sum := by
  intro edges
  induction edges with
  | nil => intro st _ _ _ _; simp
  | cons e rest ih =>
    rcases e with ⟨w, wt⟩
    intro st hedges hdv hH hdistv
    rw [relaxListM_cons, FreeM.countQueries_bind, Nat.cast_add, List.map_cons, List.sum_cons]
    have he : g.HasEdge v w wt := hedges (w, wt) (List.mem_cons_self ..)
    have hc1 := relaxEdgeM_cost (Q := Q) inp hg hV hdistv he
    obtain ⟨hdv1, hH1, hdistv1, _⟩ := relaxEdgeM_spec (Q := Q) inp hg hV hdv hH hdistv he
    have hc2 := ih _ (fun e' he' ↦ hedges e' (List.mem_cons_of_mem _ he')) hdv1 hH1 hdistv1
    linarith

/-- Full specification of `processVertexM` on an active level-0 vertex `v`. -/
theorem processVertexM_spec {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} {v : Fin N}
    {st : HKRSState ℝ N H}
    (hdv : DistValid g isSource st.dist st.pred st.active)
    (hH : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st)
    (hactv : vget st.active v = true) :
    let st' := (processVertexM (R := ℝ) (Q := Q) g H hV.numRegions_zero v st).eval
      (RealOp.honest inp)
    DistValid g isSource st'.dist st'.pred st'.active ∧
    HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st' ∧
    vget st'.active v = false ∧
    vget st'.dist v = vget st.dist v ∧
    (∀ x, optToEReal (vget st'.dist x) ≤ optToEReal (vget st.dist x)) ∧
    (∀ x, x ≠ v → vget st.active x = true → vget st'.active x = true) ∧
    (∀ x, vget st.active x = false → vget st'.active x = true →
      optToEReal (vget st'.dist x) < optToEReal (vget st.dist x)) ∧
    (∀ x, x ≠ v → vget st'.dist x ≠ vget st.dist x → vget st'.active x = true) ∧
    (∀ x, vget st'.dist x ≠ vget st.dist x →
      ∃ dv wt, vget st.dist v = some dv ∧ g.HasEdge v x wt ∧
        vget st'.dist x = some (dv + wt) ∧
        optToEReal (vget st'.dist x) < optToEReal (vget st.dist x)) ∧
    (∀ (S : Fin N → Prop) (μ : EReal), μ ≤ optToEReal (vget st.dist v) →
      (∀ y, S y → vget st.active y = true → μ ≤ optToEReal (vget st.dist y)) →
      ∀ y, S y → vget st'.active y = true → μ ≤ optToEReal (vget st'.dist y)) := by
  classical
  obtain ⟨dv, hdistv⟩ := Option.isSome_iff_exists.mp (hdv.active_some v hactv)
  let st0 : HKRSState ℝ N H := { st with active := vset st.active v false }
  have hdv0 : DistValidPartial g isSource v (vget g.outAdj v) st0.dist st0.pred st0.active := by
    refine ⟨hdv.source_dist, fun x hx ↦ ?_, hdv.dist_ge_true, hdv.dist_upper,
      fun x dx hdx hact y wt he hnot ↦ ?_, hdv.pred_acyclic⟩
    · have hxv : x ≠ v := fun hEq ↦ by subst hEq; simp [st0, vget_vset_self] at hx
      dsimp only [st0] at hx ⊢
      rw [vget_vset_ne _ _ (Ne.symm hxv)] at hx
      exact hdv.active_some x hx
    · by_cases hxv : x = v
      · subst hxv
        exact False.elim (hnot rfl ((AdjDigraph.hasEdge_iff g x y wt).mp he))
      · dsimp only [st0] at hact
        rw [vget_vset_ne _ _ (Ne.symm hxv)] at hact
        exact hdv.inactive_relaxed x dx hdx hact y wt he
  have hH0 : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st0 := by
    refine ⟨hH.heap_valid, hH.popped_not_mem, fun lvl r hrne hslot ↦ ?_⟩
    have hprev := hH.unpopped_spec lvl r hrne hslot
    have hnoV : ∀ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r → x ≠ v := by
      intro x hx hxv; subst hxv
      apply hrne (Nat.zero_le _)
      rw [regAnc_zero_eq_anc]; exact hx.symm
    dsimp only [st0]
    refine ⟨hprev.1.trans ⟨fun ⟨x, hx, ha⟩ ↦ ⟨x, hx, by
        rw [vget_vset_ne _ _ (hnoV x hx).symm]; exact ha⟩,
      fun ⟨x, hx, ha⟩ ↦ ⟨x, hx, by
        rw [vget_vset_ne _ _ (hnoV x hx).symm] at ha; exact ha⟩⟩, fun hm ↦ ?_⟩
    obtain ⟨⟨x, hx, ha, hd⟩, hmin⟩ := hprev.2 hm
    refine ⟨⟨x, hx, by rw [vget_vset_ne _ _ (hnoV x hx).symm]; exact ha, hd⟩,
      fun y dy hy hya hyd ↦ ?_⟩
    rw [vget_vset_ne _ _ (hnoV y hy).symm] at hya
    exact hmin y dy hy hya hyd
  have hproc_eq : processVertexM (R := ℝ) (Q := Q) g H hV.numRegions_zero v st =
      relaxListM H hV.numRegions_zero v dv (vget g.outAdj v) st0 := by
    rw [processVertexM_eq]
    dsimp only
    rw [hdistv]
  rw [hproc_eq]
  obtain ⟨hdv', hH', hdistv', hactv', hmono, hact', hreact', hactchg, hwit, hmin'⟩ :=
    relaxListM_spec (Q := Q) inp hg hV (vget g.outAdj v) st0
      (fun e he ↦ (AdjDigraph.hasEdge_iff g v e.1 e.2).mpr he) hdv0 hH0 hdistv
  have hactv0 : vget st0.active v = false := by simp [st0, vget_vset_self]
  refine ⟨hdv', hH', hactv'.trans hactv0, hdistv'.trans hdistv.symm, hmono,
    fun x hxv hxa ↦ hact' x (by dsimp [st0]; rw [vget_vset_ne _ _ (Ne.symm hxv)]; exact hxa),
    fun x hfa hta ↦ ?_, fun x _ hne ↦ hactchg x hne,
    fun x hne ↦ ?_, fun S μ hμ hS ↦ ?_⟩
  · by_cases hxv : x = v
    · subst hxv; rw [hactv'.trans hactv0] at hta; cases hta
    · exact hreact' x (by dsimp [st0]; rw [vget_vset_ne _ _ (Ne.symm hxv)]; exact hfa) hta
  · obtain ⟨wt, hmem, hd', hlt'⟩ := hwit x hne
    exact ⟨dv, wt, hdistv, (AdjDigraph.hasEdge_iff g v x wt).mpr hmem, hd', hlt'⟩
  · rw [hdistv, optToEReal_some] at hμ
    apply hmin' S μ hμ
    intro y hyS hya
    by_cases hyv : y = v
    · subst hyv; simp [st0, vget_vset_self] at hya
    · dsimp only [st0] at hya ⊢
      rw [vget_vset_ne _ _ (Ne.symm hyv)] at hya
      exact hS y hyS hya

theorem processVertexM_cost {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} {v : Fin N}
    {st : HKRSState ℝ N H}
    (hdv : DistValid g isSource st.dist st.pred st.active)
    (hH : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st)
    (hactv : vget st.active v = true) :
    ((processVertexM (R := ℝ) (Q := Q) g H hV.numRegions_zero v st).countQueries
        (RealOp.honest inp) : ℝ) ≤
      vertexProcessCost g H hV.numRegions_zero P C_reg v := by
  classical
  obtain ⟨dv, hdistv⟩ := Option.isSome_iff_exists.mp (hdv.active_some v hactv)
  let st0 : HKRSState ℝ N H := { st with active := vset st.active v false }
  have hdv0 : DistValidPartial g isSource v (vget g.outAdj v) st0.dist st0.pred st0.active := by
    refine ⟨hdv.source_dist, fun x hx ↦ ?_, hdv.dist_ge_true, hdv.dist_upper,
      fun x dx hdx hact y wt he hnot ↦ ?_, hdv.pred_acyclic⟩
    · have hxv : x ≠ v := fun hEq ↦ by subst hEq; simp [st0, vget_vset_self] at hx
      dsimp only [st0] at hx ⊢
      rw [vget_vset_ne _ _ (Ne.symm hxv)] at hx
      exact hdv.active_some x hx
    · by_cases hxv : x = v
      · subst hxv
        exact False.elim (hnot rfl ((AdjDigraph.hasEdge_iff g x y wt).mp he))
      · dsimp only [st0] at hact
        rw [vget_vset_ne _ _ (Ne.symm hxv)] at hact
        exact hdv.inactive_relaxed x dx hdx hact y wt he
  have hH0 : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
      (Fin.cast hV.numRegions_zero.symm v) st0 := by
    refine ⟨hH.heap_valid, hH.popped_not_mem, fun lvl r hrne hslot ↦ ?_⟩
    have hprev := hH.unpopped_spec lvl r hrne hslot
    have hnoV : ∀ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r → x ≠ v := by
      intro x hx hxv; subst hxv
      apply hrne (Nat.zero_le _)
      rw [regAnc_zero_eq_anc]; exact hx.symm
    dsimp only [st0]
    refine ⟨hprev.1.trans ⟨fun ⟨x, hx, ha⟩ ↦ ⟨x, hx, by
        rw [vget_vset_ne _ _ (hnoV x hx).symm]; exact ha⟩,
      fun ⟨x, hx, ha⟩ ↦ ⟨x, hx, by
        rw [vget_vset_ne _ _ (hnoV x hx).symm] at ha; exact ha⟩⟩, fun hm ↦ ?_⟩
    obtain ⟨⟨x, hx, ha, hd⟩, hmin⟩ := hprev.2 hm
    refine ⟨⟨x, hx, by rw [vget_vset_ne _ _ (hnoV x hx).symm]; exact ha, hd⟩,
      fun y dy hy hya hyd ↦ ?_⟩
    rw [vget_vset_ne _ _ (hnoV y hy).symm] at hya
    exact hmin y dy hy hya hyd
  have hproc_eq : processVertexM (R := ℝ) (Q := Q) g H hV.numRegions_zero v st =
      relaxListM H hV.numRegions_zero v dv (vget g.outAdj v) st0 := by
    rw [processVertexM_eq]
    dsimp only
    rw [hdistv]
  rw [hproc_eq]
  exact relaxListM_cost (Q := Q) inp hg hV (vget g.outAdj v) st0
    (fun e he ↦ (AdjDigraph.hasEdge_iff g v e.1 e.2).mpr he) hdv0 hH0 hdistv

end VertexRelaxation

end Papers.arxiv_1607_02184
