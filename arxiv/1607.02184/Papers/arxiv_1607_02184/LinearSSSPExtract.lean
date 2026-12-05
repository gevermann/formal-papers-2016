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

public import Papers.arxiv_1607_02184.LinearSSSPOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HKRS Recursive Extraction Preservation, Shortest-Path Forest, and Exact Correctness

Proves heap-invariant and transition preservation across recursive `extractRegionM` calls,
constructs a minimum-hop shortest-path spanning forest `T*` of all reachable vertices, proves
the Core Exactness / Boundary-Crossing Lemma (`exists_unsettled_tree_bdy_of_lt_minIn`), and
deduces exact multi-source shortest-path correctness `hkrsSSSPM_correct` with `topFuel = N + 1`.

## Main definitions

* `ExtractStepProps`: monotonicity, outside-region locality, strict reactivation, and active-min
  preservation across any `extractRegionM` transition.
* `trueDist`, `Settled`, `Unsettled`, `spDepth`, `spParent`, `spWt`, `IsTreeEdge`: canonical
  minimum-hop shortest-path forest `T*`.
* `MinIn`, `TrueBdyMin`: per-region active minimum and unsettled tree-boundary minimum in `EReal`.

## Main results

* `heapsValid_pop_child`, `heapsValid_reinsert_empty`, `heapsValid_reinsert_nonempty`: exact
  heap-stack transitions across child extraction and reinsertion.
* `extractRegionM_preserves`: full preservation of `DistValid`, `HeapsValid`, and
  `ExtractStepProps`.
* `exists_unsettled_tree_bdy_of_lt_minIn`, `exact_of_minIn_le_trueBdyMin`: core boundary-crossing
  and exactness lemmas.
* `hkrsSSSPM_correct`: `hkrsSSSPM` with `topFuel = N + 1` computes exact `digraphDist` and
  `< N`-edge shortest predecessor walks for every vertex.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### `extractRegionM` Child Pop / Reinsert Heap Preservation & Transition Properties -/

section ExtractPreservation

variable {Q : Type} (inp : Q → ℝ)

/-- One-step evaluation equation for `repeatWhileM (fuel + 1)`. -/
theorem eval_repeatWhileM_succ {α : Type} (fuel : ℕ) (st : α)
    (step : α → RealM ℝ Q (Option α)) :
    (repeatWhileM (fuel + 1) st step).eval (RealOp.honest inp) =
      match (step st).eval (RealOp.honest inp) with
      | none => st
      | some st' => (repeatWhileM fuel st' step).eval (RealOp.honest inp) := by
  rw [repeatWhileM_succ, FreeM.eval_bind, FreeM.eval_bind]
  cases (step st).eval (RealOp.honest inp) <;> simp [FreeM.eval_pure]

/-- Splitting off the first step of `repeatWhileM (k + 1)`. -/
theorem eval_repeatWhileM_split_one {α : Type} (k : ℕ) (st : α)
    (step : α → RealM ℝ Q (Option α)) :
    (repeatWhileM (k + 1) st step).eval (RealOp.honest inp) =
      (repeatWhileM k ((repeatWhileM 1 st step).eval (RealOp.honest inp)) step).eval
        (RealOp.honest inp) := by
  rw [eval_repeatWhileM_succ, eval_repeatWhileM_succ]
  cases h : (step st).eval (RealOp.honest inp) with
  | none =>
    cases k with
    | zero => simp [repeatWhileM_zero, FreeM.eval_pure]
    | succ k' => rw [eval_repeatWhileM_succ, h]
  | some st' => simp [repeatWhileM_zero, FreeM.eval_pure]

/-- General invariant + reflexive-transitive relation preservation across `repeatWhileM`. -/
theorem eval_repeatWhileM_inv {α : Type} (I : α → Prop) (R : α → α → Prop)
    (hRefl : ∀ a, R a a) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (step : α → RealM ℝ Q (Option α))
    (hStep : ∀ a b, I a → (step a).eval (RealOp.honest inp) = some b → I b ∧ R a b) :
    ∀ limit a, I a →
      let a' := (repeatWhileM limit a step).eval (RealOp.honest inp)
      I a' ∧ R a a' := by
  intro limit
  induction limit with
  | zero =>
    intro a ha; dsimp only; rw [repeatWhileM_zero, FreeM.eval_pure]; exact ⟨ha, hRefl a⟩
  | succ k ih =>
    intro a ha
    dsimp only
    rw [eval_repeatWhileM_succ]
    cases h : (step a).eval (RealOp.honest inp) with
    | none => exact ⟨ha, hRefl a⟩
    | some b =>
      obtain ⟨hb, hab⟩ := hStep a b ha h
      obtain ⟨hc, hbc⟩ := ih b hb
      exact ⟨hc, hTrans a b _ hab hbc⟩

/-- Popping the minimum child `child` from `reg`'s heap at level `m + 1` shifts `HeapsValid` down
one level from `(m + 1, reg)` to `(m, child)`. -/
theorem heapsValid_pop_child {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {m : ℕ} (hm : m + 1 ≤ H.K)
    (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩))
    {st : HKRSState ℝ N H}
    (hH : HeapsValid H hV.numRegions_zero (m + 1) hm reg st)
    (slot : Fin (vget (H.childCap ⟨m, hm⟩) reg)) (k : ℝ)
    (hres : ((IdxMinHeap.extractMinM (Q := Q) (st.heaps ⟨m, hm⟩ reg)).eval
        (RealOp.honest inp)).1 = some (slot, k)) :
    let lvl : Fin H.K := ⟨m, hm⟩
    let h' := ((IdxMinHeap.extractMinM (Q := Q) (st.heaps lvl reg)).eval (RealOp.honest inp)).2
    ∃ hlt : vget (H.childStart lvl) reg + slot.val < H.numRegions lvl.castSucc,
      let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
        ⟨vget (H.childStart lvl) reg + slot.val, hlt⟩
      vget (H.parent lvl) child = reg ∧
      vget (H.childSlot lvl) child = slot.val ∧
      HeapsValid H hV.numRegions_zero m (Nat.le_of_succ_le hm) child (st.setHeap lvl reg h') ∧
      (∃ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child ∧
        vget st.active x = true ∧ vget st.dist x = some k) ∧
      (∀ x d, H.anc hV.numRegions_zero (m + 1) hm x = reg →
        vget st.active x = true → vget st.dist x = some d → k ≤ d) := by
  let lvl : Fin H.K := ⟨m, hm⟩
  set res := (IdxMinHeap.extractMinM (Q := Q) (st.heaps lvl reg)).eval (RealOp.honest inp)
  obtain ⟨hv', hpeek_eq, _, hsome_spec⟩ :=
    IdxMinHeap.extractMinM_spec (Q := Q) inp (hH.heap_valid lvl reg)
  obtain ⟨_, hnotmem, hmem_ne, hkey_eq⟩ := hsome_spec slot k hres
  have hpeek : (st.heaps lvl reg).peekMin = some (slot, k) := hpeek_eq.symm.trans hres
  obtain ⟨hlt, hpar, hslot⟩ := hV.child_slice_bij lvl reg slot.val slot.isLt
  let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
    ⟨vget (H.childStart lvl) reg + slot.val, hlt⟩
  have hregAnc_above : ∀ (l : Fin H.K) (hm1 : m + 1 ≤ l.val),
      H.regAnc m l.val (by omega) l.isLt.le child = H.regAnc (m + 1) l.val hm1 l.isLt.le reg := by
    intro l hm1
    have hrec : ∀ t (ht : m + 1 ≤ t) (htK : t ≤ H.K),
        H.regAnc m t (by omega) htK child = H.regAnc (m + 1) t ht htK reg := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        intro ht htK
        by_cases htm : m + 1 ≤ t
        · rw [H.regAnc_succ (by omega) htK, H.regAnc_succ htm htK,
            ih htm (Nat.le_of_succ_le htK)]
        · have hteq : t = m := by omega
          subst hteq
          rw [H.regAnc_succ le_rfl htK, H.regAnc_self, H.regAnc_self]
          exact hpar
    exact hrec l.val hm1 l.isLt.le
  have hchild_unpop : ∀ hm1 : m + 1 ≤ lvl.val,
      child ≠ H.regAnc (m + 1) lvl.val hm1 lvl.isLt.le reg := fun hm1 ↦ by
    dsimp [lvl] at hm1; omega
  have hsc := hV.slot_lt lvl child
  have hcspec := hH.unpopped_spec lvl child hchild_unpop hsc
  have hmem_slot : (st.heaps lvl reg).mem slot :=
    ((hH.heap_valid lvl reg).peekMin_spec.2 slot k hpeek).1
  have hkey_slot : vget (st.heaps lvl reg).key slot = k :=
    ((hH.heap_valid lvl reg).peekMin_spec.2 slot k hpeek).2.1
  have hmem_c : (st.heaps lvl (vget (H.parent lvl) child)).mem ⟨vget (H.childSlot lvl) child,
    hsc⟩ :=
    heap_mem_of_reg_eq hpar hslot hmem_slot
  have hkey_c : vget (st.heaps lvl (vget (H.parent lvl) child)).key
      ⟨vget (H.childSlot lvl) child, hsc⟩ = k :=
    (heap_key_of_reg_eq hpar hslot).trans hkey_slot
  obtain ⟨⟨x0, hx0c, hx0a, hx0d⟩, _⟩ := hcspec.2 hmem_c
  rw [hkey_c] at hx0d
  have hmin_reg := (hH.peekMin_region hV lvl reg (fun hm1 ↦ by dsimp [lvl] at hm1; omega)).2
    slot k hpeek
  refine ⟨hlt, hpar, hslot, ?_, ⟨x0, hx0c, hx0a, hx0d⟩, hmin_reg.2⟩
  set st1 := st.setHeap lvl reg res.2
  refine ⟨fun l R ↦ ?_, fun l hml hsr ↦ ?_, fun l r hrne hsr ↦ ?_⟩
  · by_cases hl : l = lvl
    · subst hl
      by_cases hR : R = reg
      · subst hR; rw [HKRSState.heaps_setHeap_self]; exact hv'
      · rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hR]; exact hH.heap_valid lvl R
    · rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl]; exact hH.heap_valid l R
  · by_cases hl : l = lvl
    · subst hl
      have hrc : H.regAnc m lvl.val hml lvl.isLt.le child = child := H.regAnc_self m _ child
      intro hm1
      have hm2 : (st1.heaps lvl reg).mem slot := by
        have hp' : vget (H.parent lvl) (H.regAnc m lvl.val hml lvl.isLt.le child) = reg := by
          rw [hrc]; exact hpar
        have hs' : vget (H.childSlot lvl) (H.regAnc m lvl.val hml lvl.isLt.le child) =
          slot.val := by
          rw [hrc]; exact hslot
        exact heap_mem_of_reg_eq hp'.symm hs'.symm hm1
      rw [HKRSState.heaps_setHeap_self] at hm2
      exact hnotmem hm2
    · have hm1 : m + 1 ≤ l.val := by
        have : l.val ≠ m := fun heq ↦ hl (Fin.ext heq)
        omega
      rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl]
      have hreq := hregAnc_above l hm1
      have hpop := hH.popped_not_mem l hm1 (by rwa [← hreq])
      exact fun hm1' ↦ hpop (heap_mem_of_reg_eq (congrArg (vget (H.parent l)) hreq.symm)
        (congrArg (vget (H.childSlot l)) hreq.symm) hm1')
  · by_cases hl : l = lvl
    · subst hl
      have hrc : r ≠ child := by
        have := hrne le_rfl
        rwa [H.regAnc_self] at this
      have hprev := hH.unpopped_spec lvl r (fun hm1 ↦ by dsimp [lvl] at hm1; omega) hsr
      by_cases hrp : vget (H.parent lvl) r = reg
      · have hsne : (⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hsr⟩ :
            Fin (vget (H.childCap lvl) reg)) ≠ slot := by
          intro heq
          have hval : vget (H.childSlot lvl) r = slot.val := congrArg Fin.val heq
          have h1 := hV.child_slice_eq lvl r
          have h2 := hV.child_slice_eq lvl child
          rw [hrp] at h1; rw [hpar, hslot] at h2
          exact hrc (Fin.ext (by omega))
        let sReg : Fin (vget (H.childCap lvl) reg) :=
          ⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hsr⟩
        have hmem_iff :
            (st1.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hsr⟩ ↔
            (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hsr⟩ := by
          constructor
          · intro hm0
            have hm1 : (st1.heaps lvl reg).mem sReg :=
              heap_mem_of_reg_eq (R2 := vget (H.parent lvl) r) hrp.symm rfl hm0
            rw [HKRSState.heaps_setHeap_self, hmem_ne sReg hsne] at hm1
            exact heap_mem_of_reg_eq hrp rfl hm1
          · intro hm0
            have hm1 : (st.heaps lvl reg).mem sReg :=
              heap_mem_of_reg_eq (R2 := vget (H.parent lvl) r) hrp.symm rfl hm0
            have hm2 : (st1.heaps lvl reg).mem sReg := by
              rw [HKRSState.heaps_setHeap_self, hmem_ne sReg hsne]; exact hm1
            exact heap_mem_of_reg_eq hrp rfl hm2
        have hkey_r :
            vget (st1.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩ =
            vget (st.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩ := by
          calc
            vget (st1.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩
                = vget (st1.heaps lvl reg).key sReg := heap_key_of_reg_eq hrp rfl
            _ = vget (st.heaps lvl reg).key sReg := by rw [HKRSState.heaps_setHeap_self, hkey_eq]
            _ = vget (st.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩ :=
                  heap_key_of_reg_eq hrp.symm rfl
        refine ⟨hmem_iff.trans (by
            simpa [st1, HKRSState.active_setHeap] using hprev.1), fun hm0 ↦ ?_⟩
        dsimp only [st1]
        rw [hkey_r, HKRSState.active_setHeap, HKRSState.dist_setHeap]
        exact hprev.2 (hmem_iff.mp hm0)
      · change (((st1.heaps lvl (vget (H.parent lvl) r)).mem
          ⟨vget (H.childSlot lvl) r, hsr⟩ ↔ _) ∧ _)
        rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hrp,
          HKRSState.active_setHeap, HKRSState.dist_setHeap]
        exact hprev
    · have hrne' : ∀ hm1 : m + 1 ≤ l.val, r ≠ H.regAnc (m + 1) l.val hm1 l.isLt.le reg := by
        intro hm1
        rw [← hregAnc_above l hm1]
        exact hrne (by omega)
      have hprev := hH.unpopped_spec l r hrne' hsr
      change (((st1.heaps l (vget (H.parent l) r)).mem ⟨vget (H.childSlot l) r, hsr⟩ ↔ _) ∧ _)
      rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl,
        HKRSState.active_setHeap, HKRSState.dist_setHeap]
      exact hprev

/-- Dropping an empty finished child `child` restores `HeapsValid` from `(m, child)` back up to
`(m + 1, reg)`. -/
theorem heapsValid_reinsert_empty {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {m : ℕ} (hm : m + 1 ≤ H.K)
    (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩))
    (child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))
    (hpar : vget (H.parent ⟨m, hm⟩) child = reg)
    {st : HKRSState ℝ N H}
    (hH : HeapsValid H hV.numRegions_zero m (Nat.le_of_succ_le hm) child st)
    (hall : ∀ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child →
      vget st.active x = false) :
    HeapsValid H hV.numRegions_zero (m + 1) hm reg st := by
  have hregAnc_above : ∀ (l : Fin H.K) (hm1 : m + 1 ≤ l.val),
      H.regAnc (m + 1) l.val hm1 l.isLt.le reg = H.regAnc m l.val (by omega) l.isLt.le child := by
    intro l hm1
    have hrec : ∀ t (ht : m + 1 ≤ t) (htK : t ≤ H.K),
        H.regAnc (m + 1) t ht htK reg = H.regAnc m t (by omega) htK child := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        intro ht htK
        by_cases htm : m + 1 ≤ t
        · rw [H.regAnc_succ htm htK, H.regAnc_succ (by omega) htK,
            ih htm (Nat.le_of_succ_le htK)]
        · have hteq : t = m := by omega
          subst hteq
          rw [H.regAnc_succ le_rfl htK, H.regAnc_self, H.regAnc_self, hpar]
    exact hrec l.val hm1 l.isLt.le
  refine ⟨hH.heap_valid, fun l hm1 hsr ↦ ?_, fun l r hrne hsr ↦ ?_⟩
  · have hreq := hregAnc_above l hm1
    have hpop := hH.popped_not_mem l (by omega) (by rwa [← hreq])
    exact fun hm0 ↦ hpop (heap_mem_of_reg_eq (congrArg (vget (H.parent l)) hreq.symm)
      (congrArg (vget (H.childSlot l)) hreq.symm) hm0)
  · by_cases hl : l.val = m
    · have hl_eq : l = ⟨m, hm⟩ := Fin.ext hl
      subst hl_eq
      by_cases hrc : r = child
      · subst hrc
        have hreq : H.regAnc m m le_rfl (Nat.le_of_succ_le hm) r = r :=
          H.regAnc_self m (Nat.le_of_succ_le hm) r
        have hpop := hH.popped_not_mem ⟨m, hm⟩ le_rfl (by rwa [hreq])
        have hnotmem : ¬ (st.heaps ⟨m, hm⟩ (vget (H.parent ⟨m, hm⟩) r)).mem
            ⟨vget (H.childSlot ⟨m, hm⟩) r, hsr⟩ :=
          fun hm0 ↦ hpop (heap_mem_of_reg_eq (congrArg (vget (H.parent ⟨m, hm⟩)) hreq)
            (congrArg (vget (H.childSlot ⟨m, hm⟩)) hreq) hm0)
        refine ⟨⟨fun hm0 ↦ False.elim (hnotmem hm0), fun ⟨x, hx, ha⟩ ↦ ?_⟩,
          fun hm0 ↦ False.elim (hnotmem hm0)⟩
        rw [hall x hx] at ha; cases ha
      · exact hH.unpopped_spec ⟨m, hm⟩ r (fun _ ↦ by simpa [H.regAnc_self] using hrc) hsr
    · have hrne' : ∀ hml : m ≤ l.val, r ≠ H.regAnc m l.val hml l.isLt.le child := by
        intro hml
        have hm1 : m + 1 ≤ l.val := by omega
        rw [← hregAnc_above l hm1]
        exact hrne hm1
      exact hH.unpopped_spec l r hrne' hsr

/-- Reinserting a nonempty finished child `child` restores `HeapsValid` from `(m, child)` back up
to `(m + 1, reg)`. -/
theorem heapsValid_reinsert_nonempty {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {m : ℕ} (hm : m + 1 ≤ H.K)
    (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩))
    (child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))
    (slot : Fin (vget (H.childCap ⟨m, hm⟩) reg))
    (hpar : vget (H.parent ⟨m, hm⟩) child = reg)
    (hslot : vget (H.childSlot ⟨m, hm⟩) child = slot.val)
    {st : HKRSState ℝ N H}
    (hH : HeapsValid H hV.numRegions_zero m (Nat.le_of_succ_le hm) child st)
    (newK : ℝ)
    (hmin_ex : ∃ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child ∧
      vget st.active x = true ∧ vget st.dist x = some newK)
    (hmin_le : ∀ x d, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child →
      vget st.active x = true → vget st.dist x = some d → newK ≤ d) :
    let lvl : Fin H.K := ⟨m, hm⟩
    let h'' := (IdxMinHeap.upsertM (Q := Q) (st.heaps lvl reg) slot newK).eval (RealOp.honest inp)
    HeapsValid H hV.numRegions_zero (m + 1) hm reg (st.setHeap lvl reg h'') := by
  let lvl : Fin H.K := ⟨m, hm⟩
  set h'' := (IdxMinHeap.upsertM (Q := Q) (st.heaps lvl reg) slot newK).eval (RealOp.honest inp)
  set st' := st.setHeap lvl reg h''
  obtain ⟨hv'', hmem'', hmem_ne, hkey'', hkey_ne⟩ :=
    IdxMinHeap.upsertM_spec (Q := Q) inp (hH.heap_valid lvl reg) slot newK
  have hregAnc_above : ∀ (l : Fin H.K) (hm1 : m + 1 ≤ l.val),
      H.regAnc (m + 1) l.val hm1 l.isLt.le reg = H.regAnc m l.val (by omega) l.isLt.le child := by
    intro l hm1
    have hrec : ∀ t (ht : m + 1 ≤ t) (htK : t ≤ H.K),
        H.regAnc (m + 1) t ht htK reg = H.regAnc m t (by omega) htK child := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        intro ht htK
        by_cases htm : m + 1 ≤ t
        · rw [H.regAnc_succ htm htK, H.regAnc_succ (by omega) htK,
            ih htm (Nat.le_of_succ_le htK)]
        · have hteq : t = m := by omega
          subst hteq
          rw [H.regAnc_succ le_rfl htK, H.regAnc_self, H.regAnc_self, hpar]
    exact hrec l.val hm1 l.isLt.le
  refine ⟨fun l R ↦ ?_, fun l hm1 hsr ↦ ?_, fun l r hrne hsr ↦ ?_⟩
  · by_cases hl : l = lvl
    · subst hl
      by_cases hR : R = reg
      · subst hR; rw [HKRSState.heaps_setHeap_self]; exact hv''
      · rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hR]; exact hH.heap_valid lvl R
    · rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl]; exact hH.heap_valid l R
  · have hlne : l ≠ lvl := fun heq ↦ by subst heq; dsimp [lvl] at hm1; omega
    rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hlne]
    have hreq := hregAnc_above l hm1
    have hpop := hH.popped_not_mem l (by omega) (by rwa [← hreq])
    exact fun hm0 ↦ hpop (heap_mem_of_reg_eq (congrArg (vget (H.parent l)) hreq.symm)
      (congrArg (vget (H.childSlot l)) hreq.symm) hm0)
  · by_cases hl : l = lvl
    · subst hl
      by_cases hrc : r = child
      · subst hrc
        obtain ⟨x0, hx0c, hx0a, hx0d⟩ := hmin_ex
        have hmem_c : (st'.heaps lvl (vget (H.parent lvl) r)).mem
            ⟨vget (H.childSlot lvl) r, hsr⟩ := by
          have hm1 : (st'.heaps lvl reg).mem slot := by
            rw [HKRSState.heaps_setHeap_self]; exact hmem''
          exact heap_mem_of_reg_eq hpar hslot hm1
        have hkey_c : vget (st'.heaps lvl (vget (H.parent lvl) r)).key
            ⟨vget (H.childSlot lvl) r, hsr⟩ = newK := by
          calc
            vget (st'.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩
                = vget (st'.heaps lvl reg).key slot := heap_key_of_reg_eq hpar hslot
            _ = newK := by rw [HKRSState.heaps_setHeap_self]; exact hkey''
        refine ⟨⟨fun _ ↦ ⟨x0, hx0c, by rw [HKRSState.active_setHeap]; exact hx0a⟩,
            fun _ ↦ hmem_c⟩, fun _ ↦ ?_⟩
        dsimp only [st']
        rw [hkey_c, HKRSState.active_setHeap, HKRSState.dist_setHeap]
        exact ⟨⟨x0, hx0c, hx0a, hx0d⟩, hmin_le⟩
      · have hprev := hH.unpopped_spec lvl r (fun _ ↦ by
            change r ≠ H.regAnc m m le_rfl _ child; rw [H.regAnc_self]; exact hrc) hsr
        by_cases hrp : vget (H.parent lvl) r = reg
        · have hsne : (⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hsr⟩ :
              Fin (vget (H.childCap lvl) reg)) ≠ slot := by
            intro heq
            have hval : vget (H.childSlot lvl) r = slot.val := congrArg Fin.val heq
            have h1 := hV.child_slice_eq lvl r
            have h2 := hV.child_slice_eq lvl child
            rw [hrp] at h1; rw [hpar, hslot] at h2
            exact hrc (Fin.ext (by omega))
          let sReg : Fin (vget (H.childCap lvl) reg) :=
            ⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hsr⟩
          have hmem_iff :
              (st'.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hsr⟩ ↔
              (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hsr⟩ := by
            constructor
            · intro hm0
              have hm1 : (st'.heaps lvl reg).mem sReg :=
                heap_mem_of_reg_eq (R2 := vget (H.parent lvl) r) hrp.symm rfl hm0
              rw [HKRSState.heaps_setHeap_self, hmem_ne sReg hsne] at hm1
              exact heap_mem_of_reg_eq hrp rfl hm1
            · intro hm0
              have hm1 : (st.heaps lvl reg).mem sReg :=
                heap_mem_of_reg_eq (R2 := vget (H.parent lvl) r) hrp.symm rfl hm0
              have hm2 : (st'.heaps lvl reg).mem sReg := by
                rw [HKRSState.heaps_setHeap_self, hmem_ne sReg hsne]; exact hm1
              exact heap_mem_of_reg_eq hrp rfl hm2
          have hkey_r :
              vget (st'.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩ =
              vget (st.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩ := by
            calc
              vget (st'.heaps lvl (vget (H.parent lvl) r)).key ⟨vget (H.childSlot lvl) r, hsr⟩
                  = vget (st'.heaps lvl reg).key sReg := heap_key_of_reg_eq hrp rfl
              _ = vget (st.heaps lvl reg).key sReg := by
                    rw [HKRSState.heaps_setHeap_self, hkey_ne sReg hsne]
              _ = vget (st.heaps lvl (vget (H.parent lvl) r)).key
                    ⟨vget (H.childSlot lvl) r, hsr⟩ := heap_key_of_reg_eq hrp.symm rfl
          refine ⟨hmem_iff.trans (by
              simpa [st', HKRSState.active_setHeap] using hprev.1), fun hm0 ↦ ?_⟩
          dsimp only [st']
          rw [hkey_r, HKRSState.active_setHeap, HKRSState.dist_setHeap]
          exact hprev.2 (hmem_iff.mp hm0)
        · change (((st'.heaps lvl (vget (H.parent lvl) r)).mem
            ⟨vget (H.childSlot lvl) r, hsr⟩ ↔ _) ∧ _)
          rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hrp,
            HKRSState.active_setHeap, HKRSState.dist_setHeap]
          exact hprev
    · have hrne' : ∀ hml : m ≤ l.val, r ≠ H.regAnc m l.val hml l.isLt.le child := by
        intro hml
        have hm1 : m + 1 ≤ l.val := by
          have : l.val ≠ m := fun heq ↦ hl (Fin.ext heq)
          omega
        rw [← hregAnc_above l hm1]
        exact hrne hm1
      have hprev := hH.unpopped_spec l r hrne' hsr
      change (((st'.heaps l (vget (H.parent l) r)).mem ⟨vget (H.childSlot l) r, hsr⟩ ↔ _) ∧ _)
      rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl,
        HKRSState.active_setHeap, HKRSState.dist_setHeap]
      exact hprev

/-- Locality, distance monotonicity, strict reactivation, and active-minimum preservation across
any transition performed inside region `(m, reg)`. -/
structure ExtractStepProps {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
    (st st' : HKRSState ℝ N H) : Prop where
  dist_mono : ∀ x, optToEReal (vget st'.dist x) ≤ optToEReal (vget st.dist x)
  active_preserved_outside : ∀ x, H.anc hN0 m hm x ≠ reg →
    vget st.active x = true → vget st'.active x = true
  reactivate_strict : ∀ x, vget st.active x = false → vget st'.active x = true →
    optToEReal (vget st'.dist x) < optToEReal (vget st.dist x)
  dist_chg_active_outside : ∀ x, H.anc hN0 m hm x ≠ reg →
    vget st'.dist x ≠ vget st.dist x → vget st'.active x = true
  min_active_preserved : ∀ (S : Fin N → Prop) (μ : EReal),
    (∀ z, H.anc hN0 m hm z = reg → S z) →
    (∀ y, S y → vget st.active y = true → μ ≤ optToEReal (vget st.dist y)) →
    (∀ y, S y → vget st'.active y = true → μ ≤ optToEReal (vget st'.dist y))

theorem ExtractStepProps.refl {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
    (st : HKRSState ℝ N H) : ExtractStepProps H hN0 m hm reg st st :=
  ⟨fun _ ↦ le_rfl, fun _ _ h ↦ h, (fun _ hfa hta ↦ by rw [hfa] at hta; cases hta),
    fun _ _ hne ↦ absurd rfl hne, fun _ _ _ h ↦ h⟩

theorem ExtractStepProps.trans {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st0 st1 st2 : HKRSState ℝ N H}
    (h01 : ExtractStepProps H hN0 m hm reg st0 st1)
    (h12 : ExtractStepProps H hN0 m hm reg st1 st2) :
    ExtractStepProps H hN0 m hm reg st0 st2 := by
  refine ⟨fun x ↦ (h12.dist_mono x).trans (h01.dist_mono x),
    fun x hx ha ↦ h12.active_preserved_outside x hx (h01.active_preserved_outside x hx ha),
    fun x hfa hta ↦ ?_, fun x hx hne ↦ ?_,
    fun S μ hS hμ ↦ h12.min_active_preserved S μ hS (h01.min_active_preserved S μ hS hμ)⟩
  · cases ha1 : vget st1.active x with
    | true => exact lt_of_le_of_lt (h12.dist_mono x) (h01.reactivate_strict x hfa ha1)
    | false => exact lt_of_lt_of_le (h12.reactivate_strict x ha1 hta) (h01.dist_mono x)
  · by_cases h21 : vget st2.dist x ≠ vget st1.dist x
    · exact h12.dist_chg_active_outside x hx h21
    · push Not at h21
      exact h12.active_preserved_outside x hx (h01.dist_chg_active_outside x hx (h21 ▸ hne))

theorem ExtractStepProps.lift {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m + 1 ≤ H.K}
    {reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩)}
    {child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)}
    (hpar : vget (H.parent ⟨m, hm⟩) child = reg)
    {st st' : HKRSState ℝ N H}
    (hsub : ExtractStepProps H hN0 m (Nat.le_of_succ_le hm) child st st') :
    ExtractStepProps H hN0 (m + 1) hm reg st st' := by
  have hne_child : ∀ x, H.anc hN0 (m + 1) hm x ≠ reg →
      H.anc hN0 m (Nat.le_of_succ_le hm) x ≠ child := fun x hx hxc ↦
    hx (by rw [H.anc_succ, hxc, hpar])
  exact ⟨hsub.dist_mono, fun x hx ha ↦ hsub.active_preserved_outside x (hne_child x hx) ha,
    hsub.reactivate_strict,
    fun x hx hne ↦ hsub.dist_chg_active_outside x (hne_child x hx) hne,
    fun S μ hS hμ ↦ hsub.min_active_preserved S μ
      (fun z hzc ↦ hS z (by rw [H.anc_succ, hzc, hpar])) hμ⟩

theorem ExtractStepProps.of_eq {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st1 st1' st2 st2' : HKRSState ℝ N H}
    (h1d : st1.dist = st1'.dist) (h1a : st1.active = st1'.active)
    (h2d : st2.dist = st2'.dist) (h2a : st2.active = st2'.active)
    (h : ExtractStepProps H hN0 m hm reg st1 st2) :
    ExtractStepProps H hN0 m hm reg st1' st2' := by
  refine ⟨fun x ↦ by rw [← h1d, ← h2d]; exact h.dist_mono x,
    fun x hx ha ↦ by rw [← h1a] at ha; rw [← h2a]; exact h.active_preserved_outside x hx ha,
    fun x hfa hta ↦ by
      rw [← h1a] at hfa; rw [← h2a] at hta; rw [← h1d, ← h2d]
      exact h.reactivate_strict x hfa hta,
    fun x hx hne ↦ by
      rw [← h1d, ← h2d] at hne; rw [← h2a]; exact h.dist_chg_active_outside x hx hne,
    fun S μ hS hμ y hyS hya ↦ by
      rw [← h2a] at hya; rw [← h2d]
      exact h.min_active_preserved S μ hS (fun z hz hza ↦ by
        rw [h1a] at hza; rw [h1d]; exact hμ z hz hza) y hyS hya⟩

/-- `extractRegionM` preserves `DistValid`, `HeapsValid`, and `ExtractStepProps` at every level. -/
theorem extractRegionM_preserves {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} :
    ∀ (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
      (limit : ℕ) (st : HKRSState ℝ N H),
      DistValid g isSource st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero m hm reg st →
      (m = 0 → ∀ x : Fin N, H.anc hV.numRegions_zero m hm x = reg → vget st.active x = true) →
      let st' := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m hm reg limit st).eval
        (RealOp.honest inp)
      DistValid g isSource st'.dist st'.pred st'.active ∧
      HeapsValid H hV.numRegions_zero m hm reg st' ∧
      ExtractStepProps H hV.numRegions_zero m hm reg st st' := by
  classical
  intro m
  induction m with
  | zero =>
    intro hm reg limit st hdv hH hact0
    rw [extractRegionM_zero]
    let v : Fin N := Fin.cast hV.numRegions_zero reg
    have hv_reg : Fin.cast hV.numRegions_zero.symm v = reg := Fin.cast_cast _ _
    have hactv : vget st.active v = true := hact0 rfl v (by
      rw [RegionHierarchy.anc_zero]; exact hv_reg)
    have hHv : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st := by convert hH; exact hv_reg
    obtain ⟨hdv', hHv', _, _, hmono, hact_out, hreact, hchg_out, _, hmin'⟩ :=
      processVertexM_spec (Q := Q) inp hg hV hdv hHv hactv
    refine ⟨hdv', (by convert hHv'; exact hv_reg.symm), ⟨hmono, fun x hx ha ↦ ?_,
      hreact, fun x hx hne ↦ ?_, fun S μ hS hμ ↦ ?_⟩⟩
    · have hxv : x ≠ v := fun hEq ↦ hx (by rw [RegionHierarchy.anc_zero, hEq, hv_reg])
      exact hact_out x hxv ha
    · have hxv : x ≠ v := fun hEq ↦ hx (by rw [RegionHierarchy.anc_zero, hEq, hv_reg])
      exact hchg_out x hxv hne
    · apply hmin' S μ _ hμ
      exact hμ v (hS v (by rw [RegionHierarchy.anc_zero, hv_reg])) hactv
  | succ m ih =>
    intro hm reg limit st hdv hH _
    rw [extractRegionM_succ]
    let lvl : Fin H.K := ⟨m, hm⟩
    suffices hres_inv :
        let st' := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero (m + 1) hm reg
          limit st).eval (RealOp.honest inp)
        (DistValid g isSource st'.dist st'.pred st'.active ∧
          HeapsValid H hV.numRegions_zero (m + 1) hm reg st') ∧
        ExtractStepProps H hV.numRegions_zero (m + 1) hm reg st st' by
      rw [extractRegionM_succ] at hres_inv
      exact ⟨hres_inv.1.1, hres_inv.1.2, hres_inv.2⟩
    rw [extractRegionM_succ]
    refine eval_repeatWhileM_inv (Q := Q) inp
      (fun s ↦ DistValid g isSource s.dist s.pred s.active ∧
        HeapsValid H hV.numRegions_zero (m + 1) hm reg s)
      (fun s1 s2 ↦ ExtractStepProps H hV.numRegions_zero (m + 1) hm reg s1 s2)
      (fun s ↦ ExtractStepProps.refl H hV.numRegions_zero (m + 1) hm reg s)
      (fun _ _ _ h1 h2 ↦ h1.trans h2)
      _ (fun stCur stNext ⟨hdvCur, hHCur⟩ hNext ↦ ?_) limit st ⟨hdv, hH⟩
    rw [FreeM.eval_bind] at hNext
    cases hextr : (IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
        (RealOp.honest inp) with
    | mk omin h' =>
      cases omin with
      | none =>
        rw [hextr] at hNext
        dsimp only at hNext
        rw [FreeM.eval_pure] at hNext; cases hNext
      | some sk =>
        rcases sk with ⟨slot, k⟩
        have hres : ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
            (RealOp.honest inp)).1 = some (slot, k) := congrArg Prod.fst hextr
        have hh' : h' = ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
            (RealOp.honest inp)).2 := (congrArg Prod.snd hextr).symm
        obtain ⟨hlt, hpar, hslot, hH1, ⟨x0, hx0c, hx0a, _⟩, _⟩ :=
          heapsValid_pop_child (Q := Q) inp hV hm reg hHCur slot k hres
        rw [← hh'] at hH1
        set st1 := stCur.setHeap lvl reg h'
        let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
          ⟨vget (H.childStart lvl) reg + slot.val, hlt⟩
        rw [hextr] at hNext
        dsimp only at hNext
        rw [dite_eq_left hlt, FreeM.eval_bind] at hNext
        have hact0_child : m = 0 → ∀ x : Fin N,
            H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child →
            vget st1.active x = true := by
          intro hm0 x hx
          have hxx0 : x = x0 := by
            have hv1 : (H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x).val =
                (H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x0).val :=
              congrArg Fin.val (hx.trans hx0c.symm)
            subst hm0
            rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hv1
            exact Fin.ext hv1
          subst hxx0; rw [HKRSState.active_setHeap]; exact hx0a
        have hdv1 : DistValid g isSource st1.dist st1.pred st1.active := by
          simpa [st1, HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
            using hdvCur
        obtain ⟨hdv2, hH2, hstep2⟩ :=
          ih (Nat.le_of_succ_le hm) child (H.alpha lvl) st1 hdv1 hH1 hact0_child
        set st2 := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m
          (Nat.le_of_succ_le hm) child (H.alpha lvl) st1).eval (RealOp.honest inp)
        have hlift2 : ExtractStepProps H hV.numRegions_zero (m + 1) hm reg stCur st2 :=
          (hstep2.lift hpar).of_eq (HKRSState.dist_setHeap ..) (HKRSState.active_setHeap ..)
            rfl rfl
        cases m with
        | zero =>
          dsimp only at hNext
          rw [FreeM.eval_pure] at hNext
          have hEq : stNext = st2 := (Option.some.inj hNext).symm
          subst hEq
          have hv2_inact : ∀ x : Fin N,
              H.anc hV.numRegions_zero 0 (Nat.le_of_succ_le hm) x = child →
              vget st2.active x = false := by
            intro x hx
            rw [RegionHierarchy.anc_zero] at hx
            have hxv : x = Fin.cast hV.numRegions_zero child := by
              have hval := congrArg Fin.val hx; exact Fin.ext hval
            subst hxv
            have hH1' : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
                (Fin.cast hV.numRegions_zero.symm (Fin.cast hV.numRegions_zero child)) st1 := by
              convert hH1 using 1; exact Fin.cast_cast _ _
            have hproc := processVertexM_spec (Q := Q) inp hg hV hdv1 hH1'
              (hact0_child rfl (Fin.cast hV.numRegions_zero child) (by
                rw [RegionHierarchy.anc_zero]; exact Fin.cast_cast _ _))
            dsimp only [st2]; rw [extractRegionM_zero]
            exact hproc.2.2.1
          exact ⟨⟨hdv2, heapsValid_reinsert_empty hV hm reg child hpar hH2 hv2_inact⟩, hlift2⟩
        | succ m' =>
          dsimp only at hNext
          let prevLvl : Fin H.K := ⟨m', by omega⟩
          let child' : Fin (H.numRegions prevLvl.succ) := Fin.cast (by congr 1) child
          have hanc_eq : ∀ x : Fin N,
              H.anc hV.numRegions_zero (m' + 1) (Nat.le_of_succ_le hm) x = child ↔
              H.anc hV.numRegions_zero (prevLvl.val + 1) prevLvl.isLt x = child' :=
            fun _ ↦ Iff.rfl
          have hpk_spec := hH2.peekMin_region hV prevLvl child'
            (fun hle ↦ by dsimp [prevLvl] at hle; omega)
          cases hpk : (st2.heaps prevLvl child').peekMin with
          | none =>
            rw [hpk, FreeM.eval_pure] at hNext
            have hEq : stNext = st2 := (Option.some.inj hNext).symm
            subst hEq
            have hall : ∀ x : Fin N,
                H.anc hV.numRegions_zero (m' + 1) (Nat.le_of_succ_le hm) x = child →
                vget st2.active x = false :=
              fun x hx ↦ hpk_spec.1.mp hpk x ((hanc_eq x).mp hx)
            exact ⟨⟨hdv2, heapsValid_reinsert_empty hV hm reg child hpar hH2 hall⟩, hlift2⟩
          | some sk2 =>
            rw [hpk, FreeM.eval_bind, FreeM.eval_pure] at hNext
            have hEq := (Option.some.inj hNext).symm
            subst hEq
            obtain ⟨⟨x1, hx1, ha1, hd1⟩, hmin1⟩ := hpk_spec.2 sk2.1 sk2.2 hpk
            have hH3 := heapsValid_reinsert_nonempty (Q := Q) inp hV hm reg child slot hpar hslot
              hH2 sk2.2 ⟨x1, (hanc_eq x1).mpr hx1, ha1, hd1⟩
              (fun y dy hy hya hyd ↦ hmin1 y dy ((hanc_eq y).mp hy) hya hyd)
            refine ⟨⟨?_, hH3⟩,
              hlift2.of_eq rfl rfl (HKRSState.dist_setHeap ..).symm
                (HKRSState.active_setHeap ..).symm⟩
            rw [HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
            exact hdv2

end ExtractPreservation

/-! ### Minimum-Hop Shortest-Path Forest `T*`, `MinIn`, `TrueBdyMin`, and Exactness -/

section ShortestPathForest

/-- Shorthand for exact multi-source shortest-path distance from `maskSources isSource`. -/
noncomputable abbrev trueDist {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N) (x : Fin N) :
    EReal :=
  digraphDist g (maskSources isSource) x

/-- A vertex `x` is permanently settled once its distance is exact and it is inactive. -/
@[expose] def Settled {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    {H : RegionHierarchy N} (st : HKRSState ℝ N H) (x : Fin N) : Prop :=
  optToEReal (vget st.dist x) = trueDist g isSource x ∧ vget st.active x = false

/-- Complement of `Settled`. -/
abbrev Unsettled {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N) {H : RegionHierarchy N}
    (st : HKRSState ℝ N H) (x : Fin N) : Prop :=
  ¬ Settled g isSource st x

theorem settled_iff {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {st : HKRSState ℝ N H} {x : Fin N} :
    Settled g isSource st x ↔
      optToEReal (vget st.dist x) = trueDist g isSource x ∧ vget st.active x = false := by
  rfl

/-- Permanence of `Settled`: under distance monotonicity, strict reactivation, and `DistValid`,
once settled a vertex stays settled forever. -/
theorem settled_preserved {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {st st' : HKRSState ℝ N H}
    (hdv' : DistValid g isSource st'.dist st'.pred st'.active)
    (hmono : ∀ x, optToEReal (vget st'.dist x) ≤ optToEReal (vget st.dist x))
    (hreact : ∀ x, vget st.active x = false → vget st'.active x = true →
      optToEReal (vget st'.dist x) < optToEReal (vget st.dist x))
    {x : Fin N} (hs : Settled g isSource st x) : Settled g isSource st' x := by
  obtain ⟨hd, ha⟩ := hs
  have hd' : optToEReal (vget st'.dist x) = trueDist g isSource x :=
    le_antisymm ((hmono x).trans hd.le) (hdv'.dist_ge_true x)
  have ha' : vget st'.active x = false := by
    cases hb : vget st'.active x
    · rfl
    · exfalso
      have hlt := hreact x ha hb
      rw [hd', hd] at hlt
      exact lt_irrefl _ hlt
  exact ⟨hd', ha'⟩

/-- Outside region `(m, reg)`, any `Unsettled` vertex stays `Unsettled` across an
`ExtractStepProps` transition. -/
theorem unsettled_preserved_outside {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st st' : HKRSState ℝ N H} (hsp : ExtractStepProps H hN0 m hm reg st st')
    {x : Fin N} (hx : H.anc hN0 m hm x ≠ reg) (hu : Unsettled g isSource st x) :
    Unsettled g isSource st' x := by
  intro ⟨hd', ha'⟩
  apply hu
  cases ha : vget st.active x with
  | true =>
    have := hsp.active_preserved_outside x hx ha
    rw [ha'] at this; cases this
  | false =>
    by_cases hchg : vget st'.dist x = vget st.dist x
    · exact ⟨hchg ▸ hd', ha⟩
    · have := hsp.dist_chg_active_outside x hx hchg
      rw [ha'] at this; cases this

/-- Minimum edge-length among shortest directed walks from `maskSources isSource` to `v`
(`0` if `v` is unreachable). -/
noncomputable def spDepth {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (v : Fin N) : ℕ := by
  classical
  exact if h : ∃ k, ∃ (s : Fin N) (p : DWalk g s v),
      maskSources isSource s ∧ (p.weight : EReal) = trueDist g isSource v ∧ p.length = k then
    Nat.find h
  else 0

private theorem spDepth_exists {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {v : Fin N} (hreach : trueDist g isSource v < ⊤) :
    ∃ k, ∃ (s : Fin N) (p : DWalk g s v),
      maskSources isSource s ∧ (p.weight : EReal) = trueDist g isSource v ∧ p.length = k := by
  obtain ⟨s, p, hs, _, _, hw⟩ := exists_shortest_dwalk hg hreach.ne
  exact ⟨p.length, s, p, hs, hw, rfl⟩

theorem spDepth_spec {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {v : Fin N} (hreach : trueDist g isSource v < ⊤) :
    (∃ (s : Fin N) (p : DWalk g s v),
      maskSources isSource s ∧ (p.weight : EReal) = trueDist g isSource v ∧
        p.length = spDepth g isSource v) ∧
    (∀ (s : Fin N) (p : DWalk g s v),
      maskSources isSource s → (p.weight : EReal) = trueDist g isSource v →
        spDepth g isSource v ≤ p.length) := by
  classical
  have hex := spDepth_exists hg hreach
  unfold spDepth
  rw [dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun s p hs hw ↦ Nat.find_min' hex ⟨s, p, hs, hw, rfl⟩⟩

private theorem dwalk_split_last {N : ℕ} {g : AdjDigraph ℝ N} :
    ∀ {a b : Fin N} (q : DWalk g a b), 0 < q.length →
      ∃ (x : Fin N) (w : ℝ) (q' : DWalk g a x),
        g.HasEdge x b w ∧ q'.length + 1 = q.length ∧ q.weight = q'.weight + w := by
  intro a b q hpos
  induction q with
  | nil => simp at hpos
  | @cons a1 a2 t w1 he1 rest ihr =>
    cases rest with
    | nil => exact ⟨a1, w1, .nil, he1, by simp, by simp⟩
    | @cons b1 b2 t2 w2 he2 rest2 =>
      obtain ⟨x, wx, q', hex, hqlen, hqw⟩ := ihr (by simp)
      refine ⟨x, wx, .cons he1 q', hex, ?_, ?_⟩
      · simp only [DWalk.length_cons] at hqlen ⊢; omega
      · simp only [DWalk.weight_cons] at hqw ⊢; linarith

/-- Existence of a strictly shallower shortest-path parent for every reachable non-source vertex. -/
theorem exists_spParent {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {v : Fin N} (hreach : trueDist g isSource v < ⊤)
    (hpos : 0 < spDepth g isSource v) :
    ∃ (u : Fin N) (wt : ℝ),
      g.HasEdge u v wt ∧
      trueDist g isSource u < ⊤ ∧
      trueDist g isSource u + (wt : EReal) = trueDist g isSource v ∧
      spDepth g isSource u < spDepth g isSource v := by
  obtain ⟨⟨s, p, hs, hpw, hplen⟩, hmin⟩ := spDepth_spec hg hreach
  obtain ⟨u, wt, q, he, hqlen, hqw⟩ := dwalk_split_last p (by omega)
  have hqu : trueDist g isSource u ≤ (q.weight : EReal) := digraphDist_le_weight hs q
  have htri : trueDist g isSource v ≤ trueDist g isSource u + (wt : EReal) :=
    digraphDist_le_add he
  have hsum : (q.weight : EReal) + (wt : EReal) = trueDist g isSource v := by
    rw [← EReal.coe_add, ← hqw, hpw]
  have hu_le_sum : trueDist g isSource u + (wt : EReal) ≤ (q.weight : EReal) + (wt : EReal) :=
    add_le_add hqu le_rfl
  have hu_add : trueDist g isSource u + (wt : EReal) = trueDist g isSource v :=
    le_antisymm (hu_le_sum.trans hsum.le) htri
  have hu_reach : trueDist g isSource u < ⊤ := lt_of_le_of_lt hqu (EReal.coe_lt_top _)
  have hu_eq : (q.weight : EReal) = trueDist g isSource u := by
    apply le_antisymm _ hqu
    have hq_eq : (q.weight : EReal) + (wt : EReal) = trueDist g isSource u + (wt : EReal) :=
      hsum.trans hu_add.symm
    cases htu : trueDist g isSource u with
    | bot =>
      have hnn := digraphDist_nonneg hg (maskSources isSource) u
      change (0 : EReal) ≤ trueDist g isSource u at hnn
      rw [htu] at hnn
      exact False.elim (not_lt_of_ge hnn (EReal.bot_lt_coe 0))
    | top =>
      rw [htu] at hu_reach
      exact False.elim (lt_irrefl _ hu_reach)
    | coe du =>
      rw [htu, ← EReal.coe_add, ← EReal.coe_add] at hq_eq
      have : q.weight + wt = du + wt := EReal.coe_eq_coe_iff.mp hq_eq
      exact_mod_cast (show q.weight ≤ du by linarith)
  have hdep : spDepth g isSource u ≤ q.length := (spDepth_spec hg hu_reach).2 s q hs hu_eq
  exact ⟨u, wt, he, hu_reach, hu_add, by omega⟩

/-- Fixed parent-edge choice `(spParent, spWt)` in the canonical shortest-path forest `T*`. -/
noncomputable def spParent {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (v : Fin N) : Fin N := by
  classical
  exact if h : ∃ (u : Fin N) (wt : ℝ),
      g.HasEdge u v wt ∧ trueDist g isSource u < ⊤ ∧
      trueDist g isSource u + (wt : EReal) = trueDist g isSource v ∧
      spDepth g isSource u < spDepth g isSource v then
    Classical.choose h
  else v

/-- Edge weight of the fixed tree edge `(spParent v, v)` in `T*`. -/
noncomputable def spWt {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (v : Fin N) : ℝ := by
  classical
  exact if h : ∃ (u : Fin N) (wt : ℝ),
      g.HasEdge u v wt ∧ trueDist g isSource u < ⊤ ∧
      trueDist g isSource u + (wt : EReal) = trueDist g isSource v ∧
      spDepth g isSource u < spDepth g isSource v then
    Classical.choose (Classical.choose_spec h)
  else 0

theorem spParent_spec {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {v : Fin N} (hreach : trueDist g isSource v < ⊤)
    (hpos : 0 < spDepth g isSource v) :
    g.HasEdge (spParent g isSource v) v (spWt g isSource v) ∧
    trueDist g isSource (spParent g isSource v) < ⊤ ∧
    trueDist g isSource (spParent g isSource v) + (spWt g isSource v : EReal) =
      trueDist g isSource v ∧
    spDepth g isSource (spParent g isSource v) < spDepth g isSource v := by
  classical
  have hex := exists_spParent hg hreach hpos
  unfold spParent spWt
  rw [dite_eq_left hex, dite_eq_left hex]
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- Predicate asserting `(x, y)` is a directed edge of the fixed shortest-path forest `T*`. -/
@[expose] def IsTreeEdge {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (x y : Fin N) : Prop :=
  trueDist g isSource y < ⊤ ∧ 0 < spDepth g isSource y ∧ spParent g isSource y = x

/-- Minimum active tentative distance inside region `(m, reg)` in `EReal` (`⊤` if none active). -/
@[expose] noncomputable def MinIn {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
    (st : HKRSState ℝ N H) : EReal :=
  ⨅ (x : Fin N) (_ : H.anc hN0 m hm x = reg ∧ vget st.active x = true),
    optToEReal (vget st.dist x)

/-- Minimum exact distance of an unsettled tail `x ∉ reg` entering `reg` along a `T*`-edge. -/
@[expose] noncomputable def TrueBdyMin {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
    (st : HKRSState ℝ N H) : EReal :=
  ⨅ (x : Fin N) (_ : H.anc hN0 m hm x ≠ reg ∧ Unsettled g isSource st x ∧
      ∃ y : Fin N, H.anc hN0 m hm y = reg ∧ IsTreeEdge g isSource x y),
    trueDist g isSource x

theorem minIn_le {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} {x : Fin N} (hx : H.anc hN0 m hm x = reg)
    (ha : vget st.active x = true) :
    MinIn H hN0 m hm reg st ≤ optToEReal (vget st.dist x) :=
  iInf₂_le x ⟨hx, ha⟩

theorem le_minIn {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} {μ : EReal}
    (h : ∀ x : Fin N, H.anc hN0 m hm x = reg → vget st.active x = true →
      μ ≤ optToEReal (vget st.dist x)) :
    μ ≤ MinIn H hN0 m hm reg st :=
  le_iInf₂ fun x ⟨hx, ha⟩ ↦ h x hx ha

theorem trueBdyMin_le {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} {x y : Fin N} (hx : H.anc hN0 m hm x ≠ reg)
    (hu : Unsettled g isSource st x) (hy : H.anc hN0 m hm y = reg)
    (ht : IsTreeEdge g isSource x y) :
    TrueBdyMin g isSource H hN0 m hm reg st ≤ trueDist g isSource x :=
  iInf₂_le x ⟨hx, hu, y, hy, ht⟩

theorem exists_minIn_attained {N : ℕ} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H}
    (hex : ∃ x : Fin N, H.anc hN0 m hm x = reg ∧ vget st.active x = true) :
    ∃ x : Fin N, H.anc hN0 m hm x = reg ∧ vget st.active x = true ∧
      optToEReal (vget st.dist x) = MinIn H hN0 m hm reg st := by
  classical
  let S : Finset (Fin N) :=
    Finset.univ.filter fun x ↦ H.anc hN0 m hm x = reg ∧ vget st.active x = true
  have hne : S.Nonempty := by
    obtain ⟨x, hx, ha⟩ := hex
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, ha⟩⟩
  obtain ⟨x, hxS, hmin⟩ := Finset.exists_min_image S (fun y ↦ optToEReal (vget st.dist y)) hne
  obtain ⟨_, hxr, hxa⟩ := Finset.mem_filter.mp hxS
  refine ⟨x, hxr, hxa, le_antisymm ?_ (minIn_le hxr hxa)⟩
  apply le_minIn
  intro y hyr hya
  exact hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyr, hya⟩)

theorem exists_trueBdyMin_attained {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} {μ : EReal}
    (hlt : TrueBdyMin g isSource H hN0 m hm reg st < μ) :
    ∃ x y : Fin N, H.anc hN0 m hm x ≠ reg ∧ Unsettled g isSource st x ∧
      H.anc hN0 m hm y = reg ∧ IsTreeEdge g isSource x y ∧
      trueDist g isSource x = TrueBdyMin g isSource H hN0 m hm reg st ∧
      trueDist g isSource x < μ := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun x ↦
    H.anc hN0 m hm x ≠ reg ∧ Unsettled g isSource st x ∧
    ∃ y : Fin N, H.anc hN0 m hm y = reg ∧ IsTreeEdge g isSource x y
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : TrueBdyMin g isSource H hN0 m hm reg st = ⊤ := by
      apply le_antisymm le_top
      apply le_iInf₂
      intro x hx
      exfalso
      have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at hmem; cases hmem
    rw [htop] at hlt
    exact not_top_lt hlt
  obtain ⟨x, hxS, hmin⟩ := Finset.exists_min_image S (fun z ↦ trueDist g isSource z) hne
  obtain ⟨_, hxne, hxu, y, hyr, ht⟩ := Finset.mem_filter.mp hxS
  have heq : trueDist g isSource x = TrueBdyMin g isSource H hN0 m hm reg st := by
    apply le_antisymm _ (trueBdyMin_le hxne hxu hyr ht)
    apply le_iInf₂
    intro z hz
    exact hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
  exact ⟨x, y, hxne, hxu, hyr, ht, heq, heq.symm ▸ hlt⟩

/-- Core Boundary-Crossing Lemma: any reachable unsettled vertex `y ∈ reg` whose exact distance lies
strictly below `MinIn(m, reg, st)` has an unsettled `T*`-ancestor crossing into `reg` at exact
distance `≤ trueDist y`. -/
theorem exists_unsettled_tree_bdy_of_lt_minIn {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} (hdv : DistValid g isSource st.dist st.pred st.active) :
    ∀ (k : ℕ) (y : Fin N), spDepth g isSource y = k →
      trueDist g isSource y < ⊤ →
      H.anc hN0 m hm y = reg →
      Unsettled g isSource st y →
      trueDist g isSource y < MinIn H hN0 m hm reg st →
      ∃ x y' : Fin N, H.anc hN0 m hm x ≠ reg ∧ H.anc hN0 m hm y' = reg ∧
        IsTreeEdge g isSource x y' ∧ Unsettled g isSource st x ∧
        trueDist g isSource x ≤ trueDist g isSource y := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hdep hreach hyR hyu hlt
    by_cases hk0 : k = 0
    · exfalso
      obtain ⟨⟨s, p, hs, _, hplen⟩, _⟩ := spDepth_spec hg hreach
      rw [hdep, hk0] at hplen
      cases p with
      | nil =>
        have hdy : vget st.dist y = some 0 := hdv.source_dist y hs
        have hty : trueDist g isSource y = 0 :=
          digraphDist_source_eq_zero hg (sources := maskSources isSource) hs
        have hyact : vget st.active y = true := by
          cases hb : vget st.active y
          · exact False.elim (hyu ⟨by rw [hdy, optToEReal_some, hty]; rfl, hb⟩)
          · rfl
        have hle := minIn_le hyR hyact
        rw [hdy, optToEReal_some, EReal.coe_zero, ← hty] at hle
        exact not_lt_of_ge hle hlt
      | cons _ _ => simp at hplen
    · have hpos : 0 < spDepth g isSource y := by omega
      obtain ⟨he, hreachX, hadd, hdepX⟩ := spParent_spec hg hreach hpos
      set x := spParent g isSource y
      set wt := spWt g isSource y
      have hwt_nn : 0 ≤ wt := (AdjDigraph.nonnegWeights_iff g).mp hg x y wt he
      have hx_le_y : trueDist g isSource x ≤ trueDist g isSource y := by
        rw [← hadd]
        have h0 : (0 : EReal) ≤ (wt : EReal) := by exact_mod_cast hwt_nn
        simpa using add_le_add (le_refl (trueDist g isSource x)) h0
      have hxu : Unsettled g isSource st x := by
        intro ⟨hdx_eq, hax⟩
        have hdx_ne_top : optToEReal (vget st.dist x) ≠ ⊤ := hdx_eq ▸ hreachX.ne
        cases hdx : vget st.dist x with
        | none => rw [hdx, optToEReal_none] at hdx_ne_top; exact hdx_ne_top rfl
        | some dx =>
          have hrel := hdv.inactive_relaxed x dx hdx hax y wt he
          rw [hdx, optToEReal_some] at hdx_eq
          have hdy_le : optToEReal (vget st.dist y) ≤ trueDist g isSource y := by
            rw [← hadd, ← hdx_eq, ← EReal.coe_add]; exact hrel
          have hdy_eq : optToEReal (vget st.dist y) = trueDist g isSource y :=
            le_antisymm hdy_le (hdv.dist_ge_true y)
          have hyact : vget st.active y = true := by
            cases hb : vget st.active y
            · exact False.elim (hyu ⟨hdy_eq, hb⟩)
            · rfl
          have hle := minIn_le hyR hyact
          rw [hdy_eq] at hle
          exact not_lt_of_ge hle hlt
      by_cases hxR : H.anc hN0 m hm x = reg
      · obtain ⟨x', y', hx'ne, hy'R, ht', hx'u, hle'⟩ :=
          ih (spDepth g isSource x) (by omega) x rfl hreachX hxR hxu (lt_of_le_of_lt hx_le_y hlt)
        exact ⟨x', y', hx'ne, hy'R, ht', hx'u, hle'.trans hx_le_y⟩
      · exact ⟨x, y, hxR, hyR, ⟨hreach, hpos, rfl⟩, hxu, hx_le_y⟩

/-- Core Exactness Lemma: if `v ∈ reg` is active, attains `MinIn(m, reg, st)`, and
`MinIn(m, reg, st) ≤ TrueBdyMin(m, reg, st)`, then `dist[v]` equals the exact `trueDist v`. -/
theorem exact_of_minIn_le_trueBdyMin {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} (hdv : DistValid g isSource st.dist st.pred st.active)
    {v : Fin N} (hvR : H.anc hN0 m hm v = reg) (hva : vget st.active v = true)
    (hmin : optToEReal (vget st.dist v) = MinIn H hN0 m hm reg st)
    (hle : MinIn H hN0 m hm reg st ≤ TrueBdyMin g isSource H hN0 m hm reg st) :
    optToEReal (vget st.dist v) = trueDist g isSource v := by
  apply le_antisymm _ (hdv.dist_ge_true v)
  by_contra hnot
  have hlt : trueDist g isSource v < optToEReal (vget st.dist v) := lt_of_not_ge hnot
  have hreach : trueDist g isSource v < ⊤ := lt_of_lt_of_le hlt le_top
  have hvu : Unsettled g isSource st v := fun ⟨_, hfa⟩ ↦ by rw [hva] at hfa; cases hfa
  rw [hmin] at hlt
  obtain ⟨x, y', hxne, hy'R, ht, hxu, hxle⟩ :=
    exists_unsettled_tree_bdy_of_lt_minIn hg hdv (spDepth g isSource v) v rfl hreach hvR hvu hlt
  have hbdy : TrueBdyMin g isSource H hN0 m hm reg st ≤ trueDist g isSource x :=
    trueBdyMin_le hxne hxu hy'R ht
  exact not_lt_of_ge (hle.trans (hbdy.trans hxle)) hlt

/-- Upward-propagation / downward-inheritance helper: if `child ⊆ reg` attains
`MinIn(m, child, st) = MinIn(m + 1, reg, st)` and `TrueBdyMin(m, child, st) < MinIn(m, child, st)`,
then `TrueBdyMin(m + 1, reg, st) < MinIn(m + 1, reg, st)` as well. -/
theorem trueBdyMin_parent_lt_of_child_lt {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {m : ℕ} {hm : m + 1 ≤ H.K}
    {reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩)}
    {child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)}
    (hpar : vget (H.parent ⟨m, hm⟩) child = reg)
    {st : HKRSState ℝ N H} (hdv : DistValid g isSource st.dist st.pred st.active)
    (hmin_eq : MinIn H hN0 m (Nat.le_of_succ_le hm) child st = MinIn H hN0 (m + 1) hm reg st)
    (hlt : TrueBdyMin g isSource H hN0 m (Nat.le_of_succ_le hm) child st <
      MinIn H hN0 m (Nat.le_of_succ_le hm) child st) :
    ∃ x' y' : Fin N, H.anc hN0 (m + 1) hm x' ≠ reg ∧ H.anc hN0 (m + 1) hm y' = reg ∧
      IsTreeEdge g isSource x' y' ∧ Unsettled g isSource st x' ∧
      trueDist g isSource x' < MinIn H hN0 (m + 1) hm reg st := by
  obtain ⟨x, y, _, hxu, hyc, ht, _, hxlt⟩ := exists_trueBdyMin_attained hlt
  rw [hmin_eq] at hxlt
  have hreachX : trueDist g isSource x < ⊤ := lt_of_lt_of_le hxlt le_top
  have hyR : H.anc hN0 (m + 1) hm y = reg := by rw [H.anc_succ, hyc, hpar]
  by_cases hxR : H.anc hN0 (m + 1) hm x = reg
  · obtain ⟨x', y', hx'ne, hy'R, ht', hx'u, hx'le⟩ :=
      exists_unsettled_tree_bdy_of_lt_minIn hg hdv (spDepth g isSource x) x rfl hreachX hxR hxu hxlt
    exact ⟨x', y', hx'ne, hy'R, ht', hx'u, lt_of_le_of_lt hx'le hxlt⟩
  · exact ⟨x, y, hxR, hyR, ht, hxu, hxlt⟩

end ShortestPathForest

/-! ### Exact Correctness of `hkrsSSSPM` with `topFuel = N + 1` -/

section Correctness

variable {Q : Type} (inp : Q → ℝ)

/-- Whenever `reg` has an active vertex and `MinIn(m, reg, st) ≤ TrueBdyMin(m, reg, st)`, any
call `extractRegionM ... m hm reg limit st` with `limit ≥ 1` settles at least one previously
unsettled vertex inside `reg`. -/
theorem extractRegionM_settles_of_not_overStart {N : ℕ} {g : AdjDigraph ℝ N}
    (hg : g.NonnegWeights) {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} :
    ∀ (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
      (limit : ℕ) (st : HKRSState ℝ N H),
      1 ≤ limit →
      DistValid g isSource st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero m hm reg st →
      (∃ x : Fin N, H.anc hV.numRegions_zero m hm x = reg ∧ vget st.active x = true) →
      MinIn H hV.numRegions_zero m hm reg st ≤
        TrueBdyMin g isSource H hV.numRegions_zero m hm reg st →
      let st' := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m hm reg limit st).eval
        (RealOp.honest inp)
      ∃ v : Fin N, H.anc hV.numRegions_zero m hm v = reg ∧
        Unsettled g isSource st v ∧ Settled g isSource st' v := by
  classical
  intro m
  induction m with
  | zero =>
    intro hm reg limit st _ hdv hH hex hle
    rw [extractRegionM_zero]
    let v : Fin N := Fin.cast hV.numRegions_zero reg
    have hv_reg : Fin.cast hV.numRegions_zero.symm v = reg := Fin.cast_cast _ _
    have hv_anc : H.anc hV.numRegions_zero 0 hm v = reg := by
      rw [RegionHierarchy.anc_zero]; exact hv_reg
    obtain ⟨x0, hx0r, hx0a⟩ := hex
    have hxv : x0 = v := by
      rw [RegionHierarchy.anc_zero] at hx0r
      have hval := congrArg Fin.val hx0r; exact Fin.ext hval
    subst hxv
    have hmin : optToEReal (vget st.dist v) = MinIn H hV.numRegions_zero 0 hm reg st := by
      apply le_antisymm _ (minIn_le hv_anc hx0a)
      apply le_minIn
      intro y hyr _
      have hyx : y = v := by
        rw [RegionHierarchy.anc_zero] at hyr
        have h1 : y.val = reg.val := congrArg Fin.val hyr
        have h2 : v.val = reg.val := Fin.val_cast _ _
        exact Fin.ext (by omega)
      subst hyx; exact le_rfl
    have hexact := exact_of_minIn_le_trueBdyMin hg hdv hv_anc hx0a hmin hle
    have hHv : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st := by convert hH; exact hv_reg
    obtain ⟨_, _, hact', hdist', _⟩ := processVertexM_spec (Q := Q) inp hg hV hdv hHv hx0a
    refine ⟨v, hv_anc, (fun ⟨_, hfa⟩ ↦ by rw [hx0a] at hfa; cases hfa), ?_, hact'⟩
    rw [hdist']; exact hexact
  | succ m ih =>
    intro hm reg limit st hlim hdv hH hex hle
    cases limit with
    | zero => omega
    | succ k =>
      dsimp only
      rw [extractRegionM_succ, eval_repeatWhileM_succ]
      let lvl : Fin H.K := ⟨m, hm⟩
      -- Since `reg` has an active vertex, `extractMinM` returns `some (slot, dMin)`.
      have hpk_spec := hH.peekMin_region hV lvl reg (fun hle' ↦ by dsimp [lvl] at hle'; omega)
      have hpk_ne : (st.heaps lvl reg).peekMin ≠ none := by
        intro hnone
        obtain ⟨x, hx, ha⟩ := hex
        rw [hpk_spec.1.mp hnone x hx] at ha; cases ha
      obtain ⟨⟨slot, dMin⟩, hpk⟩ := Option.ne_none_iff_exists'.mp hpk_ne
      have hres : ((IdxMinHeap.extractMinM (Q := Q) (st.heaps lvl reg)).eval
          (RealOp.honest inp)).1 = some (slot, dMin) := by
        have := (IdxMinHeap.extractMinM_spec (Q := Q) inp (hH.heap_valid lvl reg)).2.1
        exact this.trans hpk
      obtain ⟨hlt, hpar, hslot, hH1, ⟨x0, hx0c, hx0a, hx0d⟩, hmin_reg⟩ :=
        heapsValid_pop_child (Q := Q) inp hV hm reg hH slot dMin hres
      set h' := ((IdxMinHeap.extractMinM (Q := Q) (st.heaps lvl reg)).eval (RealOp.honest inp)).2
      set st1 := st.setHeap lvl reg h'
      let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
        ⟨vget (H.childStart lvl) reg + slot.val, hlt⟩
      -- `MinIn(m, child, st1) = dMin = MinIn(m + 1, reg, st1)`.
      have hmin_child_eq : MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) child st1 =
          (dMin : EReal) := by
        apply le_antisymm
        · have h1 := minIn_le (st := st1) hx0c (by rw [HKRSState.active_setHeap]; exact hx0a)
          rw [HKRSState.dist_setHeap, hx0d, optToEReal_some] at h1
          exact h1
        · apply le_minIn
          intro y hyc hya
          rw [HKRSState.active_setHeap] at hya
          rw [HKRSState.dist_setHeap]
          obtain ⟨dy, hdy⟩ := Option.isSome_iff_exists.mp (hdv.active_some y hya)
          rw [hdy, optToEReal_some]
          exact_mod_cast hmin_reg y dy (by rw [H.anc_succ, hyc, hpar]) hya hdy
      have hmin_reg_eq : MinIn H hV.numRegions_zero (m + 1) hm reg st1 = (dMin : EReal) := by
        apply le_antisymm
        · have hx0R : H.anc hV.numRegions_zero (m + 1) hm x0 = reg := by
            rw [H.anc_succ, hx0c, hpar]
          have h1 := minIn_le (st := st1) hx0R (by rw [HKRSState.active_setHeap]; exact hx0a)
          rw [HKRSState.dist_setHeap, hx0d, optToEReal_some] at h1
          exact h1
        · apply le_minIn
          intro y hyr hya
          rw [HKRSState.active_setHeap] at hya
          rw [HKRSState.dist_setHeap]
          obtain ⟨dy, hdy⟩ := Option.isSome_iff_exists.mp (hdv.active_some y hya)
          rw [hdy, optToEReal_some]
          exact_mod_cast hmin_reg y dy hyr hya hdy
      have hdv1 : DistValid g isSource st1.dist st1.pred st1.active := by
        simpa [st1, HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
          using hdv
      have hmin_eq : MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) child st1 =
          MinIn H hV.numRegions_zero (m + 1) hm reg st1 :=
        hmin_child_eq.trans hmin_reg_eq.symm
      have hle_child : MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) child st1 ≤
          TrueBdyMin g isSource H hV.numRegions_zero m (Nat.le_of_succ_le hm) child st1 := by
        by_contra hnot
        have hlt_c := lt_of_not_ge hnot
        obtain ⟨x', y', hx'ne, hy'R, ht', hx'u, hx'lt⟩ :=
          trueBdyMin_parent_lt_of_child_lt hg hpar hdv1 hmin_eq hlt_c
        have hx'u0 : Unsettled g isSource st x' := by
          simpa [Unsettled, Settled, st1, HKRSState.dist_setHeap, HKRSState.active_setHeap]
            using hx'u
        have hmin0 : MinIn H hV.numRegions_zero (m + 1) hm reg st1 =
            MinIn H hV.numRegions_zero (m + 1) hm reg st := by
          simp [MinIn, st1, HKRSState.dist_setHeap, HKRSState.active_setHeap]
        rw [hmin0] at hx'lt
        have hbdy0 := trueBdyMin_le hx'ne hx'u0 hy'R ht'
        exact not_lt_of_ge (hle.trans hbdy0) hx'lt
      have halpha_pos : 1 ≤ H.alpha lvl := by
        rw [hV.alpha_eq lvl]; exact hkrsAlphaSeq_pos P lvl.val
      obtain ⟨v, hvc, hvu1, hvs2⟩ :=
        ih (Nat.le_of_succ_le hm) child (H.alpha lvl) st1 halpha_pos hdv1 hH1
          ⟨x0, hx0c, by rw [HKRSState.active_setHeap]; exact hx0a⟩ hle_child
      set st2 := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m
        (Nat.le_of_succ_le hm) child (H.alpha lvl) st1).eval (RealOp.honest inp)
      -- Evaluate the first iteration body (`some stNext`) and preserve `Settled v` across remaining
      -- `k` iterations!
      have hvu0 : Unsettled g isSource st v := by
        simpa [Unsettled, Settled, st1, HKRSState.dist_setHeap, HKRSState.active_setHeap] using hvu1
      have hvR : H.anc hV.numRegions_zero (m + 1) hm v = reg := by rw [H.anc_succ, hvc, hpar]
      have hact0_child : m = 0 → ∀ x : Fin N,
          H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child →
          vget st1.active x = true := by
        intro hm0 x hx
        have hxx0 : x = x0 := by
          have hv1 := congrArg Fin.val (hx.trans hx0c.symm)
          subst hm0; rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hv1
          exact Fin.ext hv1
        subst hxx0; rw [HKRSState.active_setHeap]; exact hx0a
      obtain ⟨hdv2, hH2, _⟩ := extractRegionM_preserves (Q := Q) inp hg hV m
        (Nat.le_of_succ_le hm) child (H.alpha lvl) st1 hdv1 hH1 hact0_child
      -- Evaluate the first iteration directly in the goal and preserve `Settled v` across the
      -- remaining `k` iterations.
      have hfinish : ∀ stNext,
          DistValid g isSource stNext.dist stNext.pred stNext.active →
          HeapsValid H hV.numRegions_zero (m + 1) hm reg stNext →
          Settled g isSource stNext v →
          let st' := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero (m + 1) hm reg k
            stNext).eval (RealOp.honest inp)
          ∃ v', H.anc hV.numRegions_zero (m + 1) hm v' = reg ∧
            Unsettled g isSource st v' ∧ Settled g isSource st' v' := by
        intro stNext hdvN hHN hvsN
        obtain ⟨hdvE, _, hspE⟩ := extractRegionM_preserves (Q := Q) inp hg hV (m + 1) hm reg k
          stNext hdvN hHN (fun h0 ↦ by omega)
        exact ⟨v, hvR, hvu0, settled_preserved hdvE hspE.dist_mono hspE.reactivate_strict hvsN⟩
      have hpair : (IdxMinHeap.extractMinM (Q := Q) (st.heaps lvl reg)).eval (RealOp.honest inp) =
          (some (slot, dMin), h') := Prod.ext hres rfl
      rw [FreeM.eval_bind, hpair]
      dsimp only
      rw [dite_eq_left hlt, FreeM.eval_bind]
      cases m with
      | zero =>
        dsimp only
        rw [FreeM.eval_pure]
        have hv2_inact : ∀ x : Fin N,
            H.anc hV.numRegions_zero 0 (Nat.le_of_succ_le hm) x = child →
            vget st2.active x = false := by
          intro x hx
          rw [RegionHierarchy.anc_zero] at hx
          have hxv : x = Fin.cast hV.numRegions_zero child := by
            have hval := congrArg Fin.val hx; exact Fin.ext hval
          subst hxv
          have hH1' : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
              (Fin.cast hV.numRegions_zero.symm (Fin.cast hV.numRegions_zero child)) st1 := by
            convert hH1 using 1; exact Fin.cast_cast _ _
          dsimp only [st2]; rw [extractRegionM_zero]
          exact (processVertexM_spec (Q := Q) inp hg hV hdv1 hH1'
            (hact0_child rfl (Fin.cast hV.numRegions_zero child) (by
              rw [RegionHierarchy.anc_zero]; exact Fin.cast_cast _ _))).2.2.1
        have hret := hfinish st2 hdv2 (heapsValid_reinsert_empty hV hm reg child hpar hH2 hv2_inact)
          hvs2
        rw [extractRegionM_succ] at hret
        exact hret
      | succ m' =>
        dsimp only
        let prevLvl : Fin H.K := ⟨m', by omega⟩
        let child' : Fin (H.numRegions prevLvl.succ) := Fin.cast (by congr 1) child
        have hpk2_spec := hH2.peekMin_region hV prevLvl child'
          (fun hle' ↦ by dsimp [prevLvl] at hle'; omega)
        cases hpk2 : (st2.heaps prevLvl child').peekMin with
        | none =>
          rw [FreeM.eval_pure]
          have hall : ∀ x : Fin N,
              H.anc hV.numRegions_zero (m' + 1) (Nat.le_of_succ_le hm) x = child →
              vget st2.active x = false :=
            fun x hx ↦ hpk2_spec.1.mp hpk2 x hx
          have hret := hfinish st2 hdv2 (heapsValid_reinsert_empty hV hm reg child hpar hH2 hall)
            hvs2
          rw [extractRegionM_succ] at hret
          exact hret
        | some sk2 =>
          rw [FreeM.eval_bind, FreeM.eval_pure]
          obtain ⟨⟨x1, hx1, ha1, hd1⟩, hmin1⟩ := hpk2_spec.2 sk2.1 sk2.2 hpk2
          have hH3 := heapsValid_reinsert_nonempty (Q := Q) inp hV hm reg child slot hpar hslot
            hH2 sk2.2 ⟨x1, hx1, ha1, hd1⟩ hmin1
          set h'' := (IdxMinHeap.upsertM (Q := Q) (st2.heaps lvl reg) slot sk2.2).eval
            (RealOp.honest inp)
          have hdv3 : DistValid g isSource (st2.setHeap lvl reg h'').dist
              (st2.setHeap lvl reg h'').pred (st2.setHeap lvl reg h'').active := by
            rw [HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
            exact hdv2
          have hvs3 : Settled g isSource (st2.setHeap lvl reg h'') v := by
            unfold Settled
            rw [HKRSState.dist_setHeap, HKRSState.active_setHeap]
            exact hvs2
          have hret := hfinish (st2.setHeap lvl reg h'') hdv3 hH3 hvs3
          rw [extractRegionM_succ] at hret
          exact hret

/-- Splitting the first iteration off `extractRegionM` at any positive level `m0 > 0`. -/
private theorem extractRegionM_split_one {Q : Type} (inp : Q → ℝ) {N : ℕ} {g : AdjDigraph ℝ N}
    {H : RegionHierarchy N} (hN0 : H.numRegions 0 = N) {m0 : ℕ} (hm0_pos : 0 < m0)
    (hm0 : m0 ≤ H.K) (r0 : Fin (H.numRegions ⟨m0, Nat.lt_succ_of_le hm0⟩))
    (k : ℕ) (stA : HKRSState ℝ N H) :
    (extractRegionM (R := ℝ) (Q := Q) g H hN0 m0 hm0 r0 (k + 1) stA).eval (RealOp.honest inp) =
    (extractRegionM (R := ℝ) (Q := Q) g H hN0 m0 hm0 r0 k
      ((extractRegionM (R := ℝ) (Q := Q) g H hN0 m0 hm0 r0 1 stA).eval (RealOp.honest inp))).eval
      (RealOp.honest inp) := by
  cases m0 with
  | zero => omega
  | succ m =>
    rw [extractRegionM_succ, extractRegionM_succ, extractRegionM_succ]
    exact eval_repeatWhileM_split_one (Q := Q) inp k stA _

/-- When all vertices are inactive, `extractRegionM` at any positive level returns `st`. -/
private theorem extractRegionM_eq_self_of_all_inactive {Q : Type} (inp : Q → ℝ) {N : ℕ}
    {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} (hV : H.Valid g P n C_div C_reg) {m0 : ℕ} (hm0_pos : 0 < m0)
    (hm0 : m0 ≤ H.K) (r0 : Fin (H.numRegions ⟨m0, Nat.lt_succ_of_le hm0⟩))
    (k : ℕ) {st : HKRSState ℝ N H} (hHr0 : HeapsValid H hV.numRegions_zero m0 hm0 r0 st)
    (hall : ∀ x : Fin N, vget st.active x = false) :
    (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m0 hm0 r0 (k + 1) st).eval
      (RealOp.honest inp) = st := by
  cases m0 with
  | zero => omega
  | succ m =>
    rw [extractRegionM_succ, eval_repeatWhileM_succ]
    have hpk_none : (st.heaps ⟨m, hm0⟩ r0).peekMin = none :=
      (hHr0.peekMin_region hV ⟨m, hm0⟩ r0 (fun hle' ↦ by dsimp at hle'; omega)).1.mpr
        (fun x _ ↦ hall x)
    have hres_none : ((IdxMinHeap.extractMinM (Q := Q) (st.heaps ⟨m, hm0⟩ r0)).eval
        (RealOp.honest inp)).1 = none :=
      (IdxMinHeap.extractMinM_spec (Q := Q) inp (hHr0.heap_valid ⟨m, hm0⟩ r0)).2.1.trans hpk_none
    dsimp only
    rw [FreeM.eval_bind, hres_none, FreeM.eval_pure]

/-- Top-level exactness of `hkrsSSSPM` with `topFuel = N + 1`: computes exact `digraphDist` for
every vertex `x : Fin N` and produces valid `< N`-edge shortest predecessor walks. -/
theorem hkrsSSSPM_correct {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (isSource : Vector Bool N) :
    let st := (hkrsSSSPM (R := ℝ) (Q := Q) g H hV.numRegions_zero hV.numRegions_top isSource
      (N + 1)).eval (RealOp.honest inp)
    DistValid g isSource st.dist st.pred st.active ∧
    (∀ x : Fin N, vget st.active x = false) ∧
    (∀ x : Fin N, optToEReal (vget st.dist x) = digraphDist g (maskSources isSource) x) ∧
    (∀ x dx, vget st.dist x = some dx →
      ∃ (s : Fin N) (p : DWalk g s x),
        maskSources isSource s ∧ p.length < N ∧
          (p.weight : EReal) = digraphDist g (maskSources isSource) x ∧
        (∀ y ∈ p.vertices, y ≠ s → ∃ u, vget st.pred y = some u)) := by
  classical
  rw [hkrsSSSPM_eq, FreeM.eval_bind]
  obtain ⟨hdv0, hH0⟩ := initHKRSM_spec (Q := Q) inp hg hV isSource
  set st0 := (initHKRSM (R := ℝ) (Q := Q) H hV.numRegions_zero isSource).eval (RealOp.honest inp)
  let root : Fin (H.numRegions ⟨H.K, Nat.lt_succ_self _⟩) := ⟨0, by rw [hV.numRegions_top]; omega⟩
  have hall_root : ∀ x : Fin N, H.anc hV.numRegions_zero H.K le_rfl x = root := by
    intro x
    apply Fin.ext
    have htop := hV.numRegions_top
    have hlt := (H.anc hV.numRegions_zero H.K le_rfl x).isLt
    change (H.anc hV.numRegions_zero H.K le_rfl x).val = 0
    omega
  have hK_pos : 0 < H.K := H.hK
  have hterm : ∀ k (st : HKRSState ℝ N H),
      DistValid g isSource st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero H.K le_rfl root st →
      (Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st x).card < k →
      let stF := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero H.K le_rfl root k st).eval
        (RealOp.honest inp)
      DistValid g isSource stF.dist stF.pred stF.active ∧
      ∀ x : Fin N, vget stF.active x = false := by
    intro k
    induction k with
    | zero => intro _ _ _ hlt; omega
    | succ k ih =>
      intro st hdv hH hcard
      by_cases hex : ∃ x : Fin N, vget st.active x = true
      · have hstep1 := extractRegionM_settles_of_not_overStart (Q := Q) inp hg hV H.K le_rfl root
          1 st le_rfl hdv hH (by obtain ⟨x, ha⟩ := hex; exact ⟨x, hall_root x, ha⟩) (by
            apply le_iInf₂; intro x ⟨hxne, _⟩; exact False.elim (hxne (hall_root x)))
        dsimp only
        rw [extractRegionM_split_one (Q := Q) inp hV.numRegions_zero hK_pos le_rfl root k st]
        obtain ⟨hdv1, hH1, hsp1⟩ := extractRegionM_preserves (Q := Q) inp hg hV H.K le_rfl root 1
          st hdv hH (fun h0 ↦ by omega)
        set st1 := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero H.K le_rfl root 1
          st).eval (RealOp.honest inp)
        obtain ⟨v, _, hvu, hvs⟩ := hstep1
        have hss : (Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st1 x) ⊂
            (Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            intro hs
            exact hx (settled_preserved hdv1 hsp1.dist_mono hsp1.reactivate_strict hs)
          · have hv_mem : v ∈ Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st x :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvu⟩
            rw [← heq] at hv_mem
            exact (Finset.mem_filter.mp hv_mem).2 hvs
        have hcard1 : (Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st1 x).card < k := by
          have := Finset.card_lt_card hss; omega
        exact ih st1 hdv1 hH1 hcard1
      · push Not at hex
        have hall_inact : ∀ x : Fin N, vget st.active x = false := fun x ↦ by
          cases hb : vget st.active x
          · rfl
          · exact False.elim (hex x hb)
        dsimp only
        rw [extractRegionM_eq_self_of_all_inactive (Q := Q) inp hV hK_pos le_rfl root k hH
          hall_inact]
        exact ⟨hdv, hall_inact⟩
  have hcard0 : (Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st0 x).card < N + 1 := by
    have hle : (Finset.univ.filter fun x : Fin N ↦ Unsettled g isSource st0 x).card ≤
        (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
    simpa [Fintype.card_fin] using Nat.lt_succ_of_le hle
  obtain ⟨hdvF, hinactF⟩ := hterm (N + 1) st0 hdv0 hH0 hcard0
  set stF := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero H.K le_rfl root (N + 1)
    st0).eval (RealOp.honest inp)
  have hexactF : ∀ x : Fin N, optToEReal (vget stF.dist x) =
    digraphDist g (maskSources isSource) x :=
    hdvF.exact_of_all_inactive hinactF
  refine ⟨hdvF, hinactF, hexactF, fun x dx hdx ↦ ?_⟩
  obtain ⟨s, p, hs, hlen, hpw, hpv⟩ := hdvF.exists_pred_walk x dx hdx
  have hpw_eq : (p.weight : EReal) = digraphDist g (maskSources isSource) x := by
    apply le_antisymm _ (digraphDist_le_weight hs p)
    rw [← hexactF x, hdx, optToEReal_some]
    exact_mod_cast hpw
  exact ⟨s, p, hs, hlen, hpw_eq, hpv⟩

end Correctness

end Papers.arxiv_1607_02184
