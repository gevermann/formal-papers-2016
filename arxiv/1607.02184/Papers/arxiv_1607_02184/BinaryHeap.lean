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

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Papers.arxiv_1607_02184.RealRAM
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counted Indexed Binary Min-Heap in `RealM`

Implements an indexed binary min-heap `IdxMinHeap R m` in the strongly-polynomial Real-RAM model
`RealM R Q`, supporting `peekMin` in `O(1)` and `upsertM` (insert / decrease-key / increase-key)
and `extractMinM` in `O(log (m + 1))` scalar comparisons and control-flow steps. Used by the
multi-level HKRS linear-time shortest-path algorithm in `LinearSSSP.lean`.

## Main definitions

* `IdxMinHeap`: indexed binary min-heap on keys `Fin m` with scalar priorities in `R`.
* `IdxMinHeap.empty`, `IdxMinHeap.peekMin`, `IdxMinHeap.upsertM`, `IdxMinHeap.extractMinM`.
* `IdxMinHeap.Valid`: structural, bijection, and min-heap ordering invariant.

## Main results

* `IdxMinHeap.Valid.peekMin_spec`: `peekMin` returns the exact minimum active key in the heap.
* `IdxMinHeap.upsertM_spec`, `IdxMinHeap.upsertM_cost`: correctness and `O(log (m + 1))` cost.
* `IdxMinHeap.extractMinM_spec`, `IdxMinHeap.extractMinM_cost`: correctness and `O(log (m + 1))`
  cost.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Indexed Binary Min-Heap Data Structure & Operations -/

/-- Indexed binary min-heap over identifiers `Fin m` with scalar priorities in `R`. -/
structure IdxMinHeap (R : Type) (m : ℕ) where
  /-- Number of elements currently stored in the heap (`size ≤ m`). -/
  size : ℕ
  /-- Heap array; entries `0, ..., size - 1` hold the active identifiers. -/
  heap : Vector (Fin m) m
  /-- Position map: `pos[id] = some idx` iff `id` is stored at index `idx` (`idx.val < size`). -/
  pos : Vector (Option (Fin m)) m
  /-- Priority key associated with each identifier. -/
  key : Vector R m

namespace IdxMinHeap

section Ops

variable {R Q : Type} {m : ℕ}

/-- Empty indexed binary min-heap on `Fin m` (using default entries when `m > 0`). -/
def empty (m : ℕ) (z0 : R) (d0 : Fin m) : IdxMinHeap R m :=
  ⟨0, Vector.replicate m d0, Vector.replicate m none, Vector.replicate m z0⟩

/-- Empty indexed binary min-heap on `Fin m` (handling `m = 0` cleanly). -/
def empty' : (m : ℕ) → R → IdxMinHeap R m
  | 0, _ => ⟨0, Vector.ofFn Fin.elim0, Vector.replicate 0 none, Vector.ofFn Fin.elim0⟩
  | k + 1, z0 => empty (k + 1) z0 ⟨0, Nat.succ_pos k⟩

/-- Return whether the heap is empty. -/
def isEmpty (h : IdxMinHeap R m) : Bool :=
  h.size = 0

/-- Peek at the minimum `(id, key)` pair in `O(1)` time. -/
def peekMin (h : IdxMinHeap R m) : Option (Fin m × R) :=
  if hlt : 0 < h.size ∧ 0 < m then
    let id := vget h.heap ⟨0, hlt.2⟩
    some (id, vget h.key id)
  else none

/-- Swap the two heap entries at positions `i` and `j`, updating `pos` accordingly. -/
def swapIdx (h : IdxMinHeap R m) (i j : Fin m) : IdxMinHeap R m :=
  if i = j then h
  else
    let a := vget h.heap i
    let b := vget h.heap j
    { h with
      heap := vset (vset h.heap i b) j a
      pos := vset (vset h.pos a (some j)) b (some i) }

/-- Sift the entry at index `idx` upward toward the root (`≤ fuel` steps). -/
def siftUpM : ℕ → IdxMinHeap R m → Fin m → RealM R Q (IdxMinHeap R m)
  | 0, h, _ => pure h
  | fuel + 1, h, idx => do
    let _ ← rStep
    if hpos : 0 < idx.val then
      let p : Fin m := ⟨(idx.val - 1) / 2, by omega⟩
      let lt ← rLt (vget h.key (vget h.heap idx)) (vget h.key (vget h.heap p))
      if lt then
        siftUpM fuel (swapIdx h idx p) p
      else
        pure h
    else
      pure h

/-- Choose the smaller child of `idx` when `2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m`. -/
def bestChildM (h : IdxMinHeap R m) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) : RealM R Q (Fin m) :=
  let l : Fin m := ⟨2 * idx.val + 1, hl.2⟩
  if hr : 2 * idx.val + 2 < h.size ∧ 2 * idx.val + 2 < m then
    let r : Fin m := ⟨2 * idx.val + 2, hr.2⟩
    rLt (vget h.key (vget h.heap r)) (vget h.key (vget h.heap l)) >>= fun rlt ↦
      pure (if rlt then r else l)
  else
    pure l

/-- Sift the entry at index `idx` downward toward the leaves (`≤ fuel` steps). -/
def siftDownM : ℕ → IdxMinHeap R m → Fin m → RealM R Q (IdxMinHeap R m)
  | 0, h, _ => pure h
  | fuel + 1, h, idx => do
    let _ ← rStep
    if hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m then
      let best ← bestChildM h idx hl
      let blt ← rLt (vget h.key (vget h.heap best)) (vget h.key (vget h.heap idx))
      if blt then
        siftDownM fuel (swapIdx h idx best) best
      else
        pure h
    else
      pure h

/-- Insert `id` with key `k` or update its existing key to `k` in `O(log (m + 1))` operations. -/
def upsertM (h : IdxMinHeap R m) (id : Fin m) (k : R) : RealM R Q (IdxMinHeap R m) := do
  let _ ← rStep
  let fuel := Nat.clog 2 (m + 1) + 1
  match vget h.pos id with
  | some idx =>
    let lt ← rLt k (vget h.key id)
    let h1 : IdxMinHeap R m := { h with key := vset h.key id k }
    if lt then
      siftUpM fuel h1 idx
    else
      siftDownM fuel h1 idx
  | none =>
    if hsz : h.size < m then
      let idx : Fin m := ⟨h.size, hsz⟩
      let h1 : IdxMinHeap R m :=
        { size := h.size + 1
          heap := vset h.heap idx id
          pos := vset h.pos id (some idx)
          key := vset h.key id k }
      siftUpM fuel h1 idx
    else
      pure h

/-- Extract and return the minimum `(id, key)` pair in `O(log (m + 1))` operations. -/
def extractMinM (h : IdxMinHeap R m) : RealM R Q (Option (Fin m × R) × IdxMinHeap R m) := do
  let _ ← rStep
  if hlt : 0 < h.size ∧ h.size ≤ m then
    let rootIdx : Fin m := ⟨0, by omega⟩
    let rootId := vget h.heap rootIdx
    let rootKey := vget h.key rootId
    let lastIdx : Fin m := ⟨h.size - 1, by omega⟩
    let lastId := vget h.heap lastIdx
    if h.size = 1 then
      let h' : IdxMinHeap R m :=
        { h with size := 0, pos := vset h.pos rootId none }
      pure (some (rootId, rootKey), h')
    else
      let h1 : IdxMinHeap R m :=
        { h with
          size := h.size - 1
          heap := vset h.heap rootIdx lastId
          pos := vset (vset h.pos rootId none) lastId (some rootIdx) }
      let h2 ← siftDownM (Nat.clog 2 (m + 1) + 1) h1 rootIdx
      pure (some (rootId, rootKey), h2)
  else
    pure (none, h)

end Ops

/-! ### Correctness and `O(log (m + 1))` Complexity Proofs -/

section Proofs

variable {Q : Type} (inp : Q → ℝ) {m : ℕ}

/-- Structural bijection invariant (without heap-order). -/
structure Shape (h : IdxMinHeap ℝ m) : Prop where
  size_le : h.size ≤ m
  pos_valid : ∀ (id idx : Fin m), vget h.pos id = some idx →
    idx.val < h.size ∧ vget h.heap idx = id
  heap_valid : ∀ (idx : Fin m), idx.val < h.size →
    vget h.pos (vget h.heap idx) = some idx

/-- Full indexed binary min-heap invariant. -/
structure Valid (h : IdxMinHeap ℝ m) : Prop extends Shape h where
  heap_order : ∀ (idx : Fin m), 0 < idx.val → idx.val < h.size →
    vget h.key (vget h.heap ⟨(idx.val - 1) / 2, by omega⟩) ≤ vget h.key (vget h.heap idx)

/-- Active membership predicate for identifier `id` in `h`. -/
def mem (h : IdxMinHeap ℝ m) (id : Fin m) : Prop :=
  (vget h.pos id).isSome

theorem mem_iff_exists {h : IdxMinHeap ℝ m} {id : Fin m} :
    h.mem id ↔ ∃ idx : Fin m, vget h.pos id = some idx := by
  simp [mem, Option.isSome_iff_exists]

theorem Valid.empty' (m : ℕ) (z0 : ℝ) : (IdxMinHeap.empty' m z0).Valid := by
  cases m with
  | zero =>
    refine ⟨⟨le_rfl, fun id ↦ Fin.elim0 id, fun idx ↦ Fin.elim0 idx⟩, fun idx ↦ Fin.elim0 idx⟩
  | succ k =>
    refine ⟨⟨Nat.zero_le _, fun id idx h ↦ ?_, fun idx h ↦ ?_⟩, fun idx _ h ↦ ?_⟩
    · change vget (Vector.replicate (k + 1) none) id = some idx at h
      rw [vget_replicate] at h
      cases h
    · exact absurd h (Nat.not_lt_zero _)
    · exact absurd h (Nat.not_lt_zero _)

theorem mem_empty' (m : ℕ) (z0 : ℝ) (id : Fin m) : ¬ (IdxMinHeap.empty' m z0).mem id := by
  cases m with
  | zero => exact Fin.elim0 id
  | succ k => simp [empty', empty, mem, vget_replicate]

private theorem Shape.heap_inj {h : IdxMinHeap ℝ m} (hs : h.Shape) {i j : Fin m}
    (hi : i.val < h.size) (hj : j.val < h.size) (heq : vget h.heap i = vget h.heap j) : i = j := by
  have h1 := hs.heap_valid i hi
  have h2 := hs.heap_valid j hj
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Every active entry in a valid min-heap has key at least the root's key. -/
theorem Valid.root_le {h : IdxMinHeap ℝ m} (hv : h.Valid) (hpos : 0 < h.size) (idx : Fin m)
    (hidx : idx.val < h.size) :
    vget h.key (vget h.heap ⟨0, by have := hv.size_le; omega⟩) ≤
      vget h.key (vget h.heap idx) := by
  have hrec : ∀ k (idx : Fin m), idx.val = k → idx.val < h.size →
      vget h.key (vget h.heap ⟨0, by have := hv.size_le; omega⟩) ≤
        vget h.key (vget h.heap idx) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro idx hval hlt
      by_cases h0 : k = 0
      · have hidx0 : idx = ⟨0, by have := hv.size_le; omega⟩ :=
          Fin.ext (by change idx.val = 0; omega)
        rw [hidx0]
      · have hlt_p : (idx.val - 1) / 2 < k := by omega
        let p : Fin m := ⟨(idx.val - 1) / 2, by omega⟩
        have hp_le := ih ((idx.val - 1) / 2) hlt_p p rfl (by dsimp [p]; omega)
        exact hp_le.trans (hv.heap_order idx (by omega) hlt)
  exact hrec idx.val idx rfl hidx

/-- Specification of `peekMin` on a valid min-heap. -/
theorem Valid.peekMin_spec {h : IdxMinHeap ℝ m} (hv : h.Valid) :
    (h.peekMin = none ↔ h.size = 0 ∧ ∀ id : Fin m, ¬ h.mem id) ∧
    (∀ id k, h.peekMin = some (id, k) →
      h.mem id ∧ vget h.key id = k ∧ ∀ id', h.mem id' → k ≤ vget h.key id') := by
  have hsz := hv.size_le
  constructor
  · constructor
    · intro hnone
      unfold peekMin at hnone
      by_cases h0 : 0 < h.size ∧ 0 < m
      · rw [dite_eq_left h0] at hnone; cases hnone
      · have hzero : h.size = 0 := by omega
        refine ⟨hzero, fun id hmem ↦ ?_⟩
        obtain ⟨idx, hidx⟩ := mem_iff_exists.mp hmem
        have := (hv.pos_valid id idx hidx).1
        omega
    · rintro ⟨hzero, _⟩
      unfold peekMin
      simp [hzero]
  · intro id k hsome
    unfold peekMin at hsome
    by_cases h0 : 0 < h.size ∧ 0 < m
    · rw [dite_eq_left h0] at hsome
      cases hsome
      refine ⟨mem_iff_exists.mpr ⟨⟨0, h0.2⟩, hv.heap_valid ⟨0, h0.2⟩ h0.1⟩, rfl, fun id' hm' ↦ ?_⟩
      obtain ⟨idx', hidx'⟩ := mem_iff_exists.mp hm'
      obtain ⟨hlt', heq'⟩ := hv.pos_valid id' idx' hidx'
      rw [← heq']
      exact hv.root_le h0.1 idx' hlt'
    · rw [dite_eq_right h0] at hsome; cases hsome

private theorem swapIdx_size (h : IdxMinHeap ℝ m) (i j : Fin m) :
    (swapIdx h i j).size = h.size := by
  unfold swapIdx; split_ifs <;> rfl

private theorem swapIdx_key (h : IdxMinHeap ℝ m) (i j : Fin m) :
    (swapIdx h i j).key = h.key := by
  unfold swapIdx; split_ifs <;> rfl

private theorem swapIdx_shape {h : IdxMinHeap ℝ m} (hs : h.Shape) {i j : Fin m}
    (hi : i.val < h.size) (hj : j.val < h.size) :
    (swapIdx h i j).Shape ∧
    (∀ id, (swapIdx h i j).mem id ↔ h.mem id) ∧
    (vget (swapIdx h i j).heap i = vget h.heap j) ∧
    (vget (swapIdx h i j).heap j = vget h.heap i) ∧
    (∀ k, k ≠ i → k ≠ j → vget (swapIdx h i j).heap k = vget h.heap k) := by
  unfold swapIdx
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact ⟨hs, fun _ ↦ Iff.rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩
  · rw [ite_eq_right hij]
    set a := vget h.heap i
    set b := vget h.heap j
    have hab : a ≠ b := fun heq ↦ hij (hs.heap_inj hi hj heq)
    have hheap_i : vget (vset (vset h.heap i b) j a) i = b := by
      rw [vget_vset_ne _ _ (Ne.symm hij), vget_vset_self]
    have hheap_j : vget (vset (vset h.heap i b) j a) j = a := vget_vset_self _ _ _
    have hheap_o : ∀ k, k ≠ i → k ≠ j → vget (vset (vset h.heap i b) j a) k = vget h.heap k :=
      fun k hki hkj ↦ by rw [vget_vset_ne _ _ (Ne.symm hkj), vget_vset_ne _ _ (Ne.symm hki)]
    refine ⟨⟨hs.size_le, ?_, ?_⟩, ?_, hheap_i, hheap_j, hheap_o⟩
    · intro id idx hpos
      by_cases hidb : id = b
      · subst hidb
        rw [vget_vset_self] at hpos
        cases Option.some.inj hpos
        exact ⟨hi, hheap_i⟩
      · rw [vget_vset_ne _ _ (Ne.symm hidb)] at hpos
        by_cases hida : id = a
        · subst hida
          rw [vget_vset_self] at hpos
          cases Option.some.inj hpos
          exact ⟨hj, hheap_j⟩
        · rw [vget_vset_ne _ _ (Ne.symm hida)] at hpos
          obtain ⟨hlt, heq⟩ := hs.pos_valid id idx hpos
          have hne_i : idx ≠ i := fun hEq ↦ hida (heq.symm.trans (hEq ▸ rfl))
          have hne_j : idx ≠ j := fun hEq ↦ hidb (heq.symm.trans (hEq ▸ rfl))
          exact ⟨hlt, (hheap_o idx hne_i hne_j).trans heq⟩
    · intro idx hlt
      by_cases hidx_j : idx = j
      · subst hidx_j
        rw [hheap_j, vget_vset_ne _ _ hab.symm, vget_vset_self]
      · by_cases hidx_i : idx = i
        · subst hidx_i
          rw [hheap_i, vget_vset_self]
        · rw [hheap_o idx hidx_i hidx_j]
          have hne_b : vget h.heap idx ≠ b := fun heq ↦ hidx_j (hs.heap_inj hlt hj heq)
          have hne_a : vget h.heap idx ≠ a := fun heq ↦ hidx_i (hs.heap_inj hlt hi heq)
          rw [vget_vset_ne _ _ hne_b.symm, vget_vset_ne _ _ hne_a.symm]
          exact hs.heap_valid idx hlt
    · intro id
      simp only [mem]
      by_cases hidb : id = b
      · subst hidb
        rw [vget_vset_self, hs.heap_valid j hj]
        simp
      · rw [vget_vset_ne _ _ (Ne.symm hidb)]
        by_cases hida : id = a
        · subst hida
          rw [vget_vset_self, hs.heap_valid i hi]
          simp
        · rw [vget_vset_ne _ _ (Ne.symm hida)]

/-- Heap invariant with a single possible upward violation at index `bad`. -/
private structure ValidExceptUp (h : IdxMinHeap ℝ m) (bad : Fin m) : Prop extends Shape h where
  order_other : ∀ (c : Fin m), 0 < c.val → c.val < h.size → c ≠ bad →
    vget h.key (vget h.heap ⟨(c.val - 1) / 2, by omega⟩) ≤ vget h.key (vget h.heap c)
  grandparent : ∀ (c : Fin m), 0 < bad.val → c.val < h.size → (c.val - 1) / 2 = bad.val →
    vget h.key (vget h.heap ⟨(bad.val - 1) / 2, by omega⟩) ≤ vget h.key (vget h.heap c)

private theorem siftUpM_spec :
    ∀ (fuel : ℕ) (h : IdxMinHeap ℝ m) (idx : Fin m),
      ValidExceptUp h idx → idx.val < h.size → idx.val + 1 ≤ 2 ^ fuel →
      let h' := (siftUpM (Q := Q) fuel h idx).eval (RealOp.honest inp)
      h'.Valid ∧ h'.size = h.size ∧ h'.key = h.key ∧ (∀ id, h'.mem id ↔ h.mem id) ∧
      (siftUpM (Q := Q) fuel h idx).countQueries (RealOp.honest inp) ≤ 2 * fuel := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro h idx hv hlt hpow
    have h0 : idx.val = 0 := by simp at hpow; omega
    dsimp only [siftUpM]
    rw [FreeM.eval_pure, FreeM.countQueries_pure]
    refine ⟨⟨hv.toShape, fun c hc0 hclt ↦ hv.order_other c hc0 hclt (fun heq ↦ by omega)⟩,
      rfl, rfl, fun _ ↦ Iff.rfl, le_rfl⟩
  | succ fuel ih =>
    intro h idx hv hlt hpow
    dsimp only [siftUpM]
    rw [FreeM.eval_bind, FreeM.countQueries_bind, cost_rStep]
    by_cases hpos : 0 < idx.val
    · rw [dite_eq_left hpos, FreeM.eval_bind, FreeM.countQueries_bind, eval_rLt, cost_rLt]
      set p : Fin m := ⟨(idx.val - 1) / 2, by omega⟩
      by_cases hlt_k : vget h.key (vget h.heap idx) < vget h.key (vget h.heap p)
      · rw [ite_eq_left (by simp [hlt_k])]
        have hp_lt : p.val < h.size := by dsimp [p]; omega
        obtain ⟨hsh', hmem', hhi, hhp, hho⟩ := swapIdx_shape hv.toShape hlt hp_lt
        have hne_ip : idx ≠ p := fun heq ↦ by
          have : idx.val = p.val := congrArg Fin.val heq
          dsimp [p] at this; omega
        have hvu' : ValidExceptUp (swapIdx h idx p) p := by
          refine ⟨hsh', fun c hc0 hclt hcp ↦ ?_, fun c hp0 hclt hcp ↦ ?_⟩
          · rw [swapIdx_size] at hclt
            rw [swapIdx_key]
            set par : Fin m := ⟨(c.val - 1) / 2, by omega⟩
            have hpar_ne_c : par ≠ c := fun heq ↦ by
              have : par.val = c.val := congrArg Fin.val heq
              dsimp [par] at this; omega
            by_cases hc_idx : c = idx
            · subst hc_idx
              have hpar_eq : par = p := Fin.ext rfl
              rw [hpar_eq, hhp, hhi]
              exact hlt_k.le
            · by_cases hpar_idx : par = idx
              · have hc_child : (c.val - 1) / 2 = idx.val := congrArg Fin.val hpar_idx
                rw [hpar_idx, hhi, hho c hc_idx hcp]
                exact hv.grandparent c hpos hclt hc_child
              · by_cases hpar_p : par = p
                · rw [hpar_p, hhp, hho c hc_idx hcp]
                  have h1 := hv.order_other c hc0 hclt hc_idx
                  have hpar_val : (⟨(c.val - 1) / 2, by omega⟩ : Fin m) = p := hpar_p
                  rw [hpar_val] at h1
                  exact hlt_k.le.trans h1
                · rw [hho par hpar_idx hpar_p, hho c hc_idx hcp]
                  exact hv.order_other c hc0 hclt hc_idx
          · rw [swapIdx_size] at hclt
            rw [swapIdx_key]
            set gp : Fin m := ⟨(p.val - 1) / 2, by omega⟩
            have hgp_ne_idx : gp ≠ idx := fun heq ↦ by
              have : gp.val = idx.val := congrArg Fin.val heq
              dsimp [gp, p] at this; omega
            have hgp_ne_p : gp ≠ p := fun heq ↦ by
              have : gp.val = p.val := congrArg Fin.val heq
              dsimp [gp] at this; omega
            have hc_ne_p : c ≠ p := fun heq ↦ by
              have : c.val = p.val := congrArg Fin.val heq; omega
            rw [hho gp hgp_ne_idx hgp_ne_p]
            by_cases hc_idx : c = idx
            · subst hc_idx
              rw [hhi]
              exact hv.order_other p hp0 hp_lt hne_ip.symm
            · rw [hho c hc_idx hc_ne_p]
              have h1 := hv.order_other p hp0 hp_lt hne_ip.symm
              have h2 := hv.order_other c (by omega) hclt hc_idx
              have hcp_fin : (⟨(c.val - 1) / 2, by omega⟩ : Fin m) = p := Fin.ext hcp
              rw [hcp_fin] at h2
              exact h1.trans h2
        have hp_pow : p.val + 1 ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          dsimp [p]; omega
        have hrec := ih (swapIdx h idx p) p hvu' (by rw [swapIdx_size]; exact hp_lt) hp_pow
        refine ⟨hrec.1, hrec.2.1.trans (swapIdx_size h idx p),
          hrec.2.2.1.trans (swapIdx_key h idx p), fun id ↦ (hrec.2.2.2.1 id).trans (hmem' id), ?_⟩
        have hc := hrec.2.2.2.2
        omega
      · rw [ite_eq_right (by simp [hlt_k]), FreeM.eval_pure, FreeM.countQueries_pure]
        refine ⟨⟨hv.toShape, fun c hc0 hclt ↦ ?_⟩, rfl, rfl, fun _ ↦ Iff.rfl, by omega⟩
        by_cases hci : c = idx
        · subst hci; exact not_lt.mp hlt_k
        · exact hv.order_other c hc0 hclt hci
    · rw [dite_eq_right hpos, FreeM.eval_pure, FreeM.countQueries_pure]
      refine ⟨⟨hv.toShape, fun c hc0 hclt ↦ hv.order_other c hc0 hclt (fun hEq ↦ by omega)⟩,
        rfl, rfl, fun _ ↦ Iff.rfl, by omega⟩

/-- Heap invariant with a single possible downward violation at index `bad`. -/
private structure ValidExceptDown (h : IdxMinHeap ℝ m) (bad : Fin m) : Prop extends Shape h where
  order_other : ∀ (c : Fin m), 0 < c.val → c.val < h.size → (c.val - 1) / 2 ≠ bad.val →
    vget h.key (vget h.heap ⟨(c.val - 1) / 2, by omega⟩) ≤ vget h.key (vget h.heap c)
  parent_children : ∀ (c : Fin m), 0 < bad.val → c.val < h.size → (c.val - 1) / 2 = bad.val →
    vget h.key (vget h.heap ⟨(bad.val - 1) / 2, by omega⟩) ≤ vget h.key (vget h.heap c)

private theorem bestChildM_spec {h : IdxMinHeap ℝ m} (hs : h.Shape) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) :
    let best := (bestChildM (Q := Q) h idx hl).eval (RealOp.honest inp)
    best.val < h.size ∧ (best.val - 1) / 2 = idx.val ∧ 2 * idx.val + 1 ≤ best.val ∧
    (∀ c : Fin m, 0 < c.val → c.val < h.size → (c.val - 1) / 2 = idx.val →
      vget h.key (vget h.heap best) ≤ vget h.key (vget h.heap c)) ∧
    (bestChildM (Q := Q) h idx hl).countQueries (RealOp.honest inp) ≤ 1 := by
  classical
  dsimp only [bestChildM]
  set l : Fin m := ⟨2 * idx.val + 1, hl.2⟩
  by_cases hr : 2 * idx.val + 2 < h.size ∧ 2 * idx.val + 2 < m
  · rw [dite_eq_left hr, FreeM.eval_bind, eval_rLt, FreeM.eval_pure,
      FreeM.countQueries_bind, cost_rLt, FreeM.countQueries_pure]
    set r : Fin m := ⟨2 * idx.val + 2, hr.2⟩
    by_cases hrlt : vget h.key (vget h.heap r) < vget h.key (vget h.heap l)
    · rw [ite_eq_left (by simp [hrlt])]
      refine ⟨hr.1, by change (2 * idx.val + 2 - 1) / 2 = idx.val; omega,
        by change 2 * idx.val + 1 ≤ 2 * idx.val + 2; omega, fun c hc0 hclt hcp ↦ ?_, by omega⟩
      have hcases : c.val = 2 * idx.val + 1 ∨ c.val = 2 * idx.val + 2 := by omega
      rcases hcases with h1 | h2
      · have : c = l := Fin.ext h1; rw [this]; exact hrlt.le
      · have : c = r := Fin.ext h2; rw [this]
    · rw [ite_eq_right (by simp [hrlt])]
      refine ⟨hl.1, by change (2 * idx.val + 1 - 1) / 2 = idx.val; omega,
        by change 2 * idx.val + 1 ≤ 2 * idx.val + 1; omega, fun c hc0 hclt hcp ↦ ?_, by omega⟩
      have hcases : c.val = 2 * idx.val + 1 ∨ c.val = 2 * idx.val + 2 := by omega
      rcases hcases with h1 | h2
      · have : c = l := Fin.ext h1; rw [this]
      · have : c = r := Fin.ext h2; rw [this]; exact not_lt.mp hrlt
  · rw [dite_eq_right hr, FreeM.eval_pure, FreeM.countQueries_pure]
    refine ⟨hl.1, by change (2 * idx.val + 1 - 1) / 2 = idx.val; omega,
      by change 2 * idx.val + 1 ≤ 2 * idx.val + 1; omega, fun c hc0 hclt hcp ↦ ?_, by omega⟩
    have hsz := hs.size_le
    have hno2 : ¬ (2 * idx.val + 2 < h.size) := fun h2 ↦ hr ⟨h2, by omega⟩
    have h1 : c.val = 2 * idx.val + 1 := by omega
    have : c = l := Fin.ext h1; rw [this]

private theorem bestChildM_cost (h : IdxMinHeap ℝ m) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) :
    (bestChildM (Q := Q) h idx hl).countQueries (RealOp.honest inp) ≤ 1 := by
  dsimp only [bestChildM]
  split_ifs <;> simp

private theorem siftDownM_spec :
    ∀ (fuel : ℕ) (h : IdxMinHeap ℝ m) (idx : Fin m),
      ValidExceptDown h idx → idx.val < h.size → h.size < 2 ^ fuel * (idx.val + 1) →
      let h' := (siftDownM (Q := Q) fuel h idx).eval (RealOp.honest inp)
      h'.Valid ∧ h'.size = h.size ∧ h'.key = h.key ∧ (∀ id, h'.mem id ↔ h.mem id) ∧
      (siftDownM (Q := Q) fuel h idx).countQueries (RealOp.honest inp) ≤ 3 * fuel := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro h idx hv hlt hpow
    have : 2 * idx.val + 1 ≥ h.size := by simp at hpow; omega
    dsimp only [siftDownM]
    rw [FreeM.eval_pure, FreeM.countQueries_pure]
    refine ⟨⟨hv.toShape, fun c hc0 hclt ↦ hv.order_other c hc0 hclt (by omega)⟩,
      rfl, rfl, fun _ ↦ Iff.rfl, le_rfl⟩
  | succ fuel ih =>
    intro h idx hv hlt hpow
    dsimp only [siftDownM]
    rw [FreeM.eval_bind, FreeM.countQueries_bind, cost_rStep]
    by_cases hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m
    · rw [dite_eq_left hl, FreeM.eval_bind, FreeM.countQueries_bind]
      set best : Fin m := (bestChildM (Q := Q) h idx hl).eval (RealOp.honest inp)
      obtain ⟨hblt_sz, hb_par, hb_ge, hb_min, hbest_cost⟩ :=
        bestChildM_spec (Q := Q) inp hv.toShape idx hl
      have hne_ib : idx ≠ best := fun heq ↦ by
        have : idx.val = best.val := congrArg Fin.val heq; omega
      rw [FreeM.eval_bind, FreeM.countQueries_bind, eval_rLt, cost_rLt]
      by_cases hblt : vget h.key (vget h.heap best) < vget h.key (vget h.heap idx)
      · rw [ite_eq_left (by simp [hblt])]
        obtain ⟨hsh', hmem', hhi, hhb, hho⟩ := swapIdx_shape hv.toShape hlt hblt_sz
        have hvd' : ValidExceptDown (swapIdx h idx best) best := by
          refine ⟨hsh', fun c hc0 hclt hcb ↦ ?_, fun c _ hclt hcb ↦ ?_⟩
          · rw [swapIdx_size] at hclt
            rw [swapIdx_key]
            set par : Fin m := ⟨(c.val - 1) / 2, by omega⟩
            by_cases hc_idx : c = idx
            · subst hc_idx
              have hpar_ne_c : par ≠ c := fun heq ↦ by
                have : par.val = c.val := congrArg Fin.val heq; dsimp [par] at this; omega
              have hpar_ne_b : par ≠ best := fun heq ↦ by
                have : par.val = best.val := congrArg Fin.val heq; dsimp [par] at this; omega
              rw [hho par hpar_ne_c hpar_ne_b, hhi]
              exact hv.parent_children best hc0 hblt_sz hb_par
            · by_cases hc_best : c = best
              · subst hc_best
                have hpar_eq : par = idx := Fin.ext hb_par
                rw [hpar_eq, hhi, hhb]
                exact hblt.le
              · by_cases hpar_idx : par = idx
                · have hc_par : (c.val - 1) / 2 = idx.val := congrArg Fin.val hpar_idx
                  rw [hpar_idx, hhi, hho c hc_idx hc_best]
                  exact hb_min c hc0 hclt hc_par
                · have hpar_ne_b : par ≠ best := fun heq ↦ hcb (congrArg Fin.val heq)
                  rw [hho par hpar_idx hpar_ne_b, hho c hc_idx hc_best]
                  exact hv.order_other c hc0 hclt (fun hEq ↦ hpar_idx (Fin.ext hEq))
          · rw [swapIdx_size] at hclt
            rw [swapIdx_key]
            have hpar_b : (⟨(best.val - 1) / 2, by omega⟩ : Fin m) = idx := Fin.ext hb_par
            have hc_ne_idx : c ≠ idx := fun heq ↦ by
              have : c.val = idx.val := congrArg Fin.val heq; omega
            have hc_ne_b : c ≠ best := fun heq ↦ by
              have : c.val = best.val := congrArg Fin.val heq; omega
            rw [hpar_b, hhi, hho c hc_ne_idx hc_ne_b]
            have h1 := hv.order_other c (by omega) hclt (by omega)
            have hc_fin : (⟨(c.val - 1) / 2, by omega⟩ : Fin m) = best := Fin.ext hcb
            rw [hc_fin] at h1
            exact h1
        have hpow' : h.size < 2 ^ fuel * (best.val + 1) := by
          have : 2 ^ (fuel + 1) * (idx.val + 1) = 2 ^ fuel * (2 * idx.val + 2) := by ring
          have hmul : 2 ^ fuel * (2 * idx.val + 2) ≤ 2 ^ fuel * (best.val + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hrec := ih (swapIdx h idx best) best hvd' (by rw [swapIdx_size]; exact hblt_sz)
          (by rw [swapIdx_size]; exact hpow')
        refine ⟨hrec.1, hrec.2.1.trans (swapIdx_size h idx best),
          hrec.2.2.1.trans (swapIdx_key h idx best),
          fun id ↦ (hrec.2.2.2.1 id).trans (hmem' id), ?_⟩
        have hc := hrec.2.2.2.2
        omega
      · rw [ite_eq_right (by simp [hblt]), FreeM.eval_pure, FreeM.countQueries_pure]
        refine ⟨⟨hv.toShape, fun c hc0 hclt ↦ ?_⟩, rfl, rfl, fun _ ↦ Iff.rfl, by omega⟩
        by_cases hcp : (c.val - 1) / 2 = idx.val
        · have hc_fin : (⟨(c.val - 1) / 2, by omega⟩ : Fin m) = idx := Fin.ext hcp
          rw [hc_fin]
          exact (not_lt.mp hblt).trans (hb_min c hc0 hclt hcp)
        · exact hv.order_other c hc0 hclt hcp
    · rw [dite_eq_right hl, FreeM.eval_pure, FreeM.countQueries_pure]
      have hsz := hv.size_le
      refine ⟨⟨hv.toShape, fun c hc0 hclt ↦ hv.order_other c hc0 hclt (by omega)⟩,
        rfl, rfl, fun _ ↦ Iff.rfl, by omega⟩

private theorem pow_clog_gt (m : ℕ) : m < 2 ^ (Nat.clog 2 (m + 1) + 1) := by
  have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
  have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ (Nat.clog 2 (m + 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  omega

private theorem siftUpM_cost :
    ∀ (fuel : ℕ) (h : IdxMinHeap ℝ m) (idx : Fin m),
      (siftUpM (Q := Q) fuel h idx).countQueries (RealOp.honest inp) ≤ 2 * fuel := by
  classical
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [siftUpM]
  | succ fuel ih =>
    intro h idx
    dsimp only [siftUpM]
    rw [FreeM.countQueries_bind, cost_rStep]
    by_cases hpos : 0 < idx.val
    · rw [dite_eq_left hpos, FreeM.countQueries_bind, cost_rLt, eval_rLt]
      split_ifs
      · have := ih (swapIdx h idx ⟨(idx.val - 1) / 2, by omega⟩) ⟨(idx.val - 1) / 2, by omega⟩
        omega
      · rw [FreeM.countQueries_pure]; omega
    · rw [dite_eq_right hpos, FreeM.countQueries_pure]; omega

private theorem siftDownM_cost :
    ∀ (fuel : ℕ) (h : IdxMinHeap ℝ m) (idx : Fin m),
      (siftDownM (Q := Q) fuel h idx).countQueries (RealOp.honest inp) ≤ 3 * fuel := by
  classical
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [siftDownM]
  | succ fuel ih =>
    intro h idx
    dsimp only [siftDownM]
    rw [FreeM.countQueries_bind, cost_rStep]
    by_cases hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m
    · rw [dite_eq_left hl, FreeM.countQueries_bind]
      have hbc := bestChildM_cost (Q := Q) inp h idx hl
      set best := (bestChildM (Q := Q) h idx hl).eval (RealOp.honest inp)
      rw [FreeM.countQueries_bind, cost_rLt, eval_rLt]
      split_ifs
      · have := ih (swapIdx h idx best) best
        omega
      · rw [FreeM.countQueries_pure]; omega
    · rw [dite_eq_right hl, FreeM.countQueries_pure]; omega

private theorem Shape.size_lt_of_pos_none {h : IdxMinHeap ℝ m} (hs : h.Shape) {id : Fin m}
    (hnone : vget h.pos id = none) : h.size < m := by
  by_contra hge
  have heq : h.size = m := by have := hs.size_le; omega
  have hinj : Function.Injective (fun idx : Fin m ↦ vget h.heap idx) := by
    intro i j hij
    exact hs.heap_inj (by omega) (by omega) hij
  have hsurj : Function.Surjective (fun idx : Fin m ↦ vget h.heap idx) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨idx, hidx⟩ := hsurj id
  dsimp only at hidx
  have hpos := hs.heap_valid idx (by omega)
  rw [hidx, hnone] at hpos
  cases hpos

/-- Unconditional `O(log (m + 1))` query-cost bound for `upsertM`. -/
theorem upsertM_cost (h : IdxMinHeap ℝ m) (id : Fin m) (k : ℝ) :
    (upsertM (Q := Q) h id k).countQueries (RealOp.honest inp) ≤
      3 * Nat.clog 2 (m + 1) + 5 := by
  classical
  dsimp only [upsertM]
  rw [FreeM.countQueries_bind, cost_rStep]
  set fuel := Nat.clog 2 (m + 1) + 1
  cases vget h.pos id with
  | some idx =>
    dsimp only
    rw [FreeM.countQueries_bind, cost_rLt, eval_rLt]
    split_ifs
    · have := siftUpM_cost (Q := Q) inp fuel { h with key := vset h.key id k } idx
      omega
    · have := siftDownM_cost (Q := Q) inp fuel { h with key := vset h.key id k } idx
      omega
  | none =>
    dsimp only
    split_ifs
    · have := siftUpM_cost (Q := Q) inp fuel
        { size := h.size + 1, heap := vset h.heap ⟨h.size, ‹_›⟩ id,
          pos := vset h.pos id (some ⟨h.size, ‹_›⟩), key := vset h.key id k } ⟨h.size, ‹_›⟩
      omega
    · rw [FreeM.countQueries_pure]; omega

/-- Correctness of `upsertM`: preserves `Valid`, inserts/updates `id` with priority `k`, and leaves
all other memberships and keys unchanged. -/
theorem upsertM_spec {h : IdxMinHeap ℝ m} (hv : h.Valid) (id : Fin m) (k : ℝ) :
    let h' := (upsertM (Q := Q) h id k).eval (RealOp.honest inp)
    h'.Valid ∧
    h'.mem id ∧
    (∀ id', id' ≠ id → (h'.mem id' ↔ h.mem id')) ∧
    vget h'.key id = k ∧
    (∀ id', id' ≠ id → vget h'.key id' = vget h.key id') := by
  classical
  dsimp only [upsertM]
  rw [FreeM.eval_bind]
  set fuel := Nat.clog 2 (m + 1) + 1
  have hpow : m < 2 ^ fuel := pow_clog_gt m
  cases hpos : vget h.pos id with
  | some idx =>
    dsimp only
    obtain ⟨hidx_lt, hidx_eq⟩ := hv.pos_valid id idx hpos
    have hmem_id : h.mem id := mem_iff_exists.mpr ⟨idx, hpos⟩
    let h1 : IdxMinHeap ℝ m := { h with key := vset h.key id k }
    have hsh1 : h1.Shape := ⟨hv.size_le, hv.pos_valid, hv.heap_valid⟩
    rw [FreeM.eval_bind, eval_rLt]
    by_cases hlt_k : k < vget h.key id
    · rw [ite_eq_left (by simp [hlt_k])]
      have hvu : ValidExceptUp h1 idx := by
        refine ⟨hsh1, fun c hc0 hclt hci ↦ ?_, fun c hidx0 hclt hcpar ↦ ?_⟩
        · dsimp only [h1] at hclt ⊢
          have hc_ne_id : vget h.heap c ≠ id := fun heq ↦
            hci (hv.heap_inj hclt hidx_lt (heq.trans hidx_eq.symm))
          rw [vget_vset_ne h.key k hc_ne_id.symm]
          set par : Fin m := ⟨(c.val - 1) / 2, by omega⟩
          by_cases hpar_id : vget h.heap par = id
          · rw [hpar_id, vget_vset_self]
            have hord := hv.heap_order c hc0 hclt
            change vget h.key (vget h.heap par) ≤ vget h.key (vget h.heap c) at hord
            rw [hpar_id] at hord
            exact hlt_k.le.trans hord
          · rw [vget_vset_ne h.key k (Ne.symm hpar_id)]
            exact hv.heap_order c hc0 hclt
        · dsimp only [h1] at hclt ⊢
          set gp : Fin m := ⟨(idx.val - 1) / 2, by omega⟩
          have hgp_lt : gp.val < h.size := by dsimp [gp]; omega
          have hgp_ne : gp ≠ idx := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp [gp] at this; omega
          have hc_ne : c ≠ idx := fun heq ↦ by
            have := congrArg Fin.val heq; omega
          have hgp_id : vget h.heap gp ≠ id := fun heq ↦
            hgp_ne (hv.heap_inj hgp_lt hidx_lt (heq.trans hidx_eq.symm))
          have hc_id : vget h.heap c ≠ id := fun heq ↦
            hc_ne (hv.heap_inj hclt hidx_lt (heq.trans hidx_eq.symm))
          rw [vget_vset_ne h.key k hgp_id.symm, vget_vset_ne h.key k hc_id.symm]
          have h1o := hv.heap_order idx hidx0 hidx_lt
          have h2o := hv.heap_order c (by omega) hclt
          have hcpar_fin : (⟨(c.val - 1) / 2, by omega⟩ : Fin m) = idx := Fin.ext hcpar
          rw [hcpar_fin] at h2o
          exact h1o.trans h2o
      have hidx_pow : idx.val + 1 ≤ 2 ^ fuel := by omega
      obtain ⟨hv', _, hkey', hmem', _⟩ :=
        siftUpM_spec (Q := Q) inp fuel h1 idx hvu hidx_lt hidx_pow
      refine ⟨hv', (hmem' id).mpr hmem_id, fun id' _ ↦ hmem' id', ?_, fun id' hne ↦ ?_⟩
      · rw [hkey']; exact vget_vset_self h.key id k
      · rw [hkey']; exact vget_vset_ne h.key k hne.symm
    · rw [ite_eq_right (by simp [hlt_k])]
      have hge_k : vget h.key id ≤ k := not_lt.mp hlt_k
      have hvd : ValidExceptDown h1 idx := by
        refine ⟨hsh1, fun c hc0 hclt hcpar ↦ ?_, fun c hidx0 hclt hcpar ↦ ?_⟩
        · dsimp only [h1] at hclt ⊢
          set par : Fin m := ⟨(c.val - 1) / 2, by omega⟩
          have hpar_lt : par.val < h.size := by dsimp [par]; omega
          have hpar_ne : par ≠ idx := fun heq ↦ hcpar (congrArg Fin.val heq)
          have hpar_id : vget h.heap par ≠ id := fun heq ↦
            hpar_ne (hv.heap_inj hpar_lt hidx_lt (heq.trans hidx_eq.symm))
          rw [vget_vset_ne h.key k hpar_id.symm]
          by_cases hc_id : vget h.heap c = id
          · rw [hc_id, vget_vset_self]
            have hord := hv.heap_order c hc0 hclt
            rw [hc_id] at hord
            exact hord.trans hge_k
          · rw [vget_vset_ne h.key k (Ne.symm hc_id)]
            exact hv.heap_order c hc0 hclt
        · dsimp only [h1] at hclt ⊢
          set gp : Fin m := ⟨(idx.val - 1) / 2, by omega⟩
          have hgp_lt : gp.val < h.size := by dsimp [gp]; omega
          have hgp_ne : gp ≠ idx := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp [gp] at this; omega
          have hc_ne : c ≠ idx := fun heq ↦ by
            have := congrArg Fin.val heq; omega
          have hgp_id : vget h.heap gp ≠ id := fun heq ↦
            hgp_ne (hv.heap_inj hgp_lt hidx_lt (heq.trans hidx_eq.symm))
          have hc_id : vget h.heap c ≠ id := fun heq ↦
            hc_ne (hv.heap_inj hclt hidx_lt (heq.trans hidx_eq.symm))
          rw [vget_vset_ne h.key k hgp_id.symm, vget_vset_ne h.key k hc_id.symm]
          have h1o := hv.heap_order idx hidx0 hidx_lt
          have h2o := hv.heap_order c (by omega) hclt
          have hcpar_fin : (⟨(c.val - 1) / 2, by omega⟩ : Fin m) = idx := Fin.ext hcpar
          rw [hcpar_fin] at h2o
          exact h1o.trans h2o
      have hpow' : h1.size < 2 ^ fuel * (idx.val + 1) := by
        have hsz := hv.size_le
        have hmul : 2 ^ fuel * 1 ≤ 2 ^ fuel * (idx.val + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [h1]; omega
      obtain ⟨hv', _, hkey', hmem', _⟩ :=
        siftDownM_spec (Q := Q) inp fuel h1 idx hvd hidx_lt hpow'
      refine ⟨hv', (hmem' id).mpr hmem_id, fun id' _ ↦ hmem' id', ?_, fun id' hne ↦ ?_⟩
      · rw [hkey']; exact vget_vset_self h.key id k
      · rw [hkey']; exact vget_vset_ne h.key k hne.symm
  | none =>
    dsimp only
    have hsz : h.size < m := hv.toShape.size_lt_of_pos_none hpos
    rw [dite_eq_left hsz]
    let idx : Fin m := ⟨h.size, hsz⟩
    let h1 : IdxMinHeap ℝ m :=
      { size := h.size + 1
        heap := vset h.heap idx id
        pos := vset h.pos id (some idx)
        key := vset h.key id k }
    have hsh1 : h1.Shape := by
      refine ⟨by dsimp [h1]; omega, fun id' idx' hp' ↦ ?_, fun idx' hlt' ↦ ?_⟩
      · dsimp only [h1] at hp' ⊢
        by_cases heq : id' = id
        · subst heq
          rw [vget_vset_self] at hp'
          cases Option.some.inj hp'
          exact ⟨by dsimp [idx]; omega, vget_vset_self _ _ _⟩
        · rw [vget_vset_ne _ _ (Ne.symm heq)] at hp'
          obtain ⟨hlt', hheq⟩ := hv.pos_valid id' idx' hp'
          have hne_idx : idx' ≠ idx := fun hEq ↦ by
            have := congrArg Fin.val hEq; dsimp [idx] at this; omega
          exact ⟨by omega, (vget_vset_ne _ _ hne_idx.symm).trans hheq⟩
      · dsimp only [h1] at hlt' ⊢
        by_cases heq : idx' = idx
        · subst heq
          rw [vget_vset_self, vget_vset_self]
        · have hlt0 : idx'.val < h.size := by
            have : idx'.val ≠ idx.val := fun hval ↦ heq (Fin.ext hval)
            dsimp [idx] at this; omega
          rw [vget_vset_ne _ _ (Ne.symm heq)]
          have hne_id : vget h.heap idx' ≠ id := fun hEq ↦ by
            have hv0 := hv.heap_valid idx' hlt0
            rw [hEq, hpos] at hv0
            cases hv0
          rw [vget_vset_ne _ _ hne_id.symm]
          exact hv.heap_valid idx' hlt0
    have hvu : ValidExceptUp h1 idx := by
      refine ⟨hsh1, fun c hc0 hclt hci ↦ ?_, fun c hidx0 hclt hcpar ↦ ?_⟩
      · have hclt0 : c.val < h.size := by
          have : c.val ≠ idx.val := fun hval ↦ hci (Fin.ext hval)
          dsimp [h1, idx] at hclt this; omega
        set par : Fin m := ⟨(c.val - 1) / 2, by omega⟩
        have hpar_lt0 : par.val < h.size := by dsimp [par]; omega
        have hpar_ne : par ≠ idx := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp [par, idx] at this; omega
        have hc_ne_id : vget h.heap c ≠ id := fun heq ↦ by
          have hv0 := hv.heap_valid c hclt0; rw [heq, hpos] at hv0; cases hv0
        have hpar_ne_id : vget h.heap par ≠ id := fun heq ↦ by
          have hv0 := hv.heap_valid par hpar_lt0; rw [heq, hpos] at hv0; cases hv0
        dsimp only [h1]
        rw [vget_vset_ne _ _ hpar_ne.symm, vget_vset_ne _ _ hci.symm,
          vget_vset_ne h.key k hpar_ne_id.symm, vget_vset_ne h.key k hc_ne_id.symm]
        exact hv.heap_order c hc0 hclt0
      · change 0 < h.size at hidx0
        change c.val < h.size + 1 at hclt
        change (c.val - 1) / 2 = h.size at hcpar
        omega
    have hidx_pow : idx.val + 1 ≤ 2 ^ fuel := by
      change h.size + 1 ≤ 2 ^ fuel; omega
    obtain ⟨hv', _, hkey', hmem', _⟩ :=
      siftUpM_spec (Q := Q) inp fuel h1 idx hvu (by dsimp [h1, idx]; omega) hidx_pow
    refine ⟨hv', (hmem' id).mpr (by simp [h1, mem, vget_vset_self]), fun id' hne ↦ ?_,
      ?_, fun id' hne ↦ ?_⟩
    · rw [hmem' id']
      simp [h1, mem, vget_vset_ne _ _ hne.symm]
    · rw [hkey']; exact vget_vset_self h.key id k
    · rw [hkey']; exact vget_vset_ne h.key k hne.symm

/-- Unconditional `O(log (m + 1))` query-cost bound for `extractMinM`. -/
theorem extractMinM_cost (h : IdxMinHeap ℝ m) :
    (extractMinM (Q := Q) h).countQueries (RealOp.honest inp) ≤
      3 * Nat.clog 2 (m + 1) + 4 := by
  classical
  dsimp only [extractMinM]
  rw [FreeM.countQueries_bind, cost_rStep]
  split_ifs with hlt h1
  · rw [FreeM.countQueries_pure]; omega
  · rw [FreeM.countQueries_bind, FreeM.countQueries_pure]
    have := siftDownM_cost (Q := Q) inp (Nat.clog 2 (m + 1) + 1)
      { h with
        size := h.size - 1
        heap := vset h.heap ⟨0, by omega⟩ (vget h.heap ⟨h.size - 1, by omega⟩)
        pos := vset (vset h.pos (vget h.heap ⟨0, by omega⟩) none)
          (vget h.heap ⟨h.size - 1, by omega⟩) (some ⟨0, by omega⟩) }
      ⟨0, by omega⟩
    omega
  · rw [FreeM.countQueries_pure]; omega

/-- Correctness of `extractMinM`: returns `h.peekMin`, preserves `Valid`, removes the extracted
minimum identifier while keeping all other memberships and all keys unchanged. -/
theorem extractMinM_spec {h : IdxMinHeap ℝ m} (hv : h.Valid) :
    let res := (extractMinM (Q := Q) h).eval (RealOp.honest inp)
    res.2.Valid ∧
    res.1 = h.peekMin ∧
    (res.1 = none → res.2 = h) ∧
    (∀ id k, res.1 = some (id, k) →
      res.2.size = h.size - 1 ∧
      ¬ res.2.mem id ∧
      (∀ id', id' ≠ id → (res.2.mem id' ↔ h.mem id')) ∧
      res.2.key = h.key) := by
  classical
  have hsz := hv.size_le
  dsimp only [extractMinM]
  rw [FreeM.eval_bind]
  by_cases hlt : 0 < h.size ∧ h.size ≤ m
  · rw [dite_eq_left hlt]
    have hm0 : 0 < m := by omega
    have hpeek : h.peekMin = some (vget h.heap ⟨0, hm0⟩, vget h.key (vget h.heap ⟨0, hm0⟩)) := by
      unfold peekMin; simp [hlt.1, hm0]
    let rootIdx : Fin m := ⟨0, hm0⟩
    let rootId := vget h.heap rootIdx
    let rootKey := vget h.key rootId
    by_cases h1 : h.size = 1
    · rw [ite_eq_left h1, FreeM.eval_pure]
      let h' : IdxMinHeap ℝ m := { h with size := 0, pos := vset h.pos rootId none }
      have hv' : h'.Valid := by
        refine ⟨⟨Nat.zero_le _, fun id' idx' hp' ↦ ?_, fun idx' hlt' ↦ by simp [h'] at hlt'⟩,
          fun idx' _ hlt' ↦ by simp [h'] at hlt'⟩
        dsimp only [h'] at hp'
        by_cases heq : id' = rootId
        · subst heq; rw [vget_vset_self] at hp'; cases hp'
        · rw [vget_vset_ne _ _ (Ne.symm heq)] at hp'
          obtain ⟨hlt', hheq⟩ := hv.pos_valid id' idx' hp'
          have hidx0 : idx' = rootIdx := Fin.ext (by dsimp [rootIdx]; omega)
          exact absurd (hheq.symm.trans (hidx0 ▸ rfl)) heq
      refine ⟨hv', hpeek.symm, (fun hnone ↦ by cases hnone), fun id k hsome ↦ ?_⟩
      cases hsome
      exact ⟨by simp [h1], by simp [mem, vget_vset_self],
        fun id' hne ↦ by simp [mem, vget_vset_ne _ _ hne.symm], rfl⟩
    · rw [ite_eq_right h1, FreeM.eval_bind, FreeM.eval_pure]
      let lastIdx : Fin m := ⟨h.size - 1, by omega⟩
      let lastId := vget h.heap lastIdx
      have hne_idx : lastIdx ≠ rootIdx := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [lastIdx, rootIdx] at this; omega
      have hne_id : lastId ≠ rootId := fun heq ↦
        hne_idx (hv.heap_inj (by dsimp [lastIdx]; omega) hlt.1 heq)
      let h1' : IdxMinHeap ℝ m :=
        { h with
          size := h.size - 1
          heap := vset h.heap rootIdx lastId
          pos := vset (vset h.pos rootId none) lastId (some rootIdx) }
      have hsh1 : h1'.Shape := by
        refine ⟨by dsimp [h1']; omega, fun id' idx' hp' ↦ ?_, fun idx' hlt' ↦ ?_⟩
        · dsimp only [h1'] at hp' ⊢
          by_cases heql : id' = lastId
          · subst heql
            rw [vget_vset_self] at hp'
            cases Option.some.inj hp'
            exact ⟨by dsimp [rootIdx]; omega, vget_vset_self _ _ _⟩
          · rw [vget_vset_ne _ _ (Ne.symm heql)] at hp'
            by_cases heqr : id' = rootId
            · subst heqr
              rw [vget_vset_self] at hp'
              cases hp'
            · rw [vget_vset_ne _ _ (Ne.symm heqr)] at hp'
              obtain ⟨hlt', hheq⟩ := hv.pos_valid id' idx' hp'
              have hne_r : idx' ≠ rootIdx := fun hEq ↦ heqr (hheq.symm.trans (hEq ▸ rfl))
              have hne_l : idx' ≠ lastIdx := fun hEq ↦ heql (hheq.symm.trans (hEq ▸ rfl))
              have hlt1 : idx'.val < h.size - 1 := by
                have : idx'.val ≠ lastIdx.val := fun hv0 ↦ hne_l (Fin.ext hv0)
                dsimp [lastIdx] at this; omega
              exact ⟨hlt1, (vget_vset_ne _ _ hne_r.symm).trans hheq⟩
        · dsimp only [h1'] at hlt' ⊢
          by_cases heqr : idx' = rootIdx
          · subst heqr
            rw [vget_vset_self, vget_vset_self]
          · rw [vget_vset_ne _ _ (Ne.symm heqr)]
            have hlt0 : idx'.val < h.size := by omega
            have hne_l : idx' ≠ lastIdx := fun hEq ↦ by
              have := congrArg Fin.val hEq; dsimp [lastIdx] at this; omega
            have hid_ne_l : vget h.heap idx' ≠ lastId := fun hEq ↦
              hne_l (hv.heap_inj hlt0 (by dsimp [lastIdx]; omega) hEq)
            have hid_ne_r : vget h.heap idx' ≠ rootId := fun hEq ↦
              heqr (hv.heap_inj hlt0 hlt.1 hEq)
            rw [vget_vset_ne _ _ hid_ne_l.symm, vget_vset_ne _ _ hid_ne_r.symm]
            exact hv.heap_valid idx' hlt0
      have hvd : ValidExceptDown h1' rootIdx := by
        refine ⟨hsh1, fun c hc0 hclt hcpar ↦ ?_, fun c h0 _ _ ↦ by dsimp [rootIdx] at h0; omega⟩
        dsimp only [h1'] at hclt ⊢
        set par : Fin m := ⟨(c.val - 1) / 2, by omega⟩
        have hc_ne : c ≠ rootIdx := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp [rootIdx] at this; omega
        have hpar_ne : par ≠ rootIdx := fun heq ↦ hcpar (congrArg Fin.val heq)
        rw [vget_vset_ne _ _ hpar_ne.symm, vget_vset_ne _ _ hc_ne.symm]
        exact hv.heap_order c hc0 (by omega)
      have hpow : h1'.size < 2 ^ (Nat.clog 2 (m + 1) + 1) * (rootIdx.val + 1) := by
        have hp := pow_clog_gt m
        dsimp only [h1', rootIdx]; omega
      obtain ⟨hv', hsz', hkey', hmem', _⟩ :=
        siftDownM_spec (Q := Q) inp (Nat.clog 2 (m + 1) + 1) h1' rootIdx hvd
          (by dsimp [h1', rootIdx]; omega) hpow
      refine ⟨hv', hpeek.symm, (fun hnone ↦ by cases hnone), fun id k hsome ↦ ?_⟩
      cases hsome
      refine ⟨hsz', ?_, fun id' hne ↦ ?_, hkey'⟩
      · rw [hmem' rootId]
        simp [h1', mem, vget_vset_ne _ _ hne_id, vget_vset_self]
      · rw [hmem' id']
        by_cases heql : id' = lastId
        · subst heql
          simp only [h1', mem, vget_vset_self, Option.isSome_some, true_iff]
          exact mem_iff_exists.mpr ⟨lastIdx, hv.heap_valid lastIdx (by dsimp [lastIdx]; omega)⟩
        · have hner : id' ≠ rootId := hne
          simp [h1', mem, vget_vset_ne _ _ (Ne.symm heql), vget_vset_ne _ _ hner.symm]
  · rw [dite_eq_right hlt, FreeM.eval_pure]
    have h0 : h.size = 0 := by omega
    have hpeek : h.peekMin = none := by unfold peekMin; simp [h0]
    exact ⟨hv, hpeek.symm, fun _ ↦ rfl, fun _ _ hs ↦ by cases hs⟩

end Proofs

end IdxMinHeap

end Papers.arxiv_1607_02184
