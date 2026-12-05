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

public import Papers.arxiv_1607_02184.BinaryHeap
public import Papers.arxiv_1607_02184.VaidyaDLL
public import Papers.arxiv_1607_02184.VaidyaPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaidya Box-Splitting State and Atomic Subroutines

Defines the state structure (`VaidyaBox`, `VaidyaState`) and atomic Real-RAM subroutines for
Vaidya's all-nearest-neighbors algorithm (`main.tex:526-527`), each paired with its exact
specification and query-cost bound:

* `listRemoveM`: `O(|L|)` element removal from a `Near` list.
* `updateNearPeerM`, `updateNearPeersM`, `filterNearChildM`: `O(|Near| · d)` maintenance of the
  exact `Near(b)` relation across a box split.
* `processAttractorsM`: scans `Attractors(b*)`, drops non-surviving attractors in `O(1)` each, and
  propagates surviving attractors to the two children while updating `est`.
* `processNewSingletonM`: initializes `est` and `Attractors` for a newly created singleton box
  against its sibling and `Near(b*)`.
* `initEstM`, `initAxesM`: `O(n)` initial distance estimates and `O(d · n log n)` multi-axis DLL
  construction.

## Main definitions

* `VaidyaBox`, `VaidyaBox.empty`, `VaidyaState`.
* `updateNearPeersM`, `filterNearChildM`, `processAttractorsM`, `processNewSingletonM`,
  `initEstM`, `initAxesM`.

## Main results

* `updateNearPeersM_spec_and_cost`, `filterNearChildM_spec_and_cost`.
* `processAttractorsM_spec_and_cost`, `processNewSingletonM_spec_and_cost`.
* `initEstM_spec_and_cost`, `initAxesM_spec_and_cost`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Vaidya Box & State Structures -/

section StateDefs

/-- Metadata stored for one box slot in Vaidya's hierarchy (capacity `2 * n`). -/
structure VaidyaBox (R : Type) (n d : ℕ) where
  /-- Whether this box slot is currently active in the partition. -/
  active : Bool
  /-- Number of input points currently contained in this box. -/
  cnt : ℕ
  /-- Representative point belonging to this box. -/
  rep : Fin n
  /-- Per-axis doubly-linked list head pointer. -/
  heads : Vector (Option (Fin n)) d
  /-- Per-axis doubly-linked list tail pointer. -/
  tails : Vector (Option (Fin n)) d
  /-- Tight bounding-box lower coordinates along each axis. -/
  lo : Vector R d
  /-- Tight bounding-box upper coordinates along each axis. -/
  hi : Vector R d
  /-- Unshrunk cube lower coordinates along each axis. -/
  ulo : Vector R d
  /-- Unshrunk cube upper coordinates along each axis. -/
  uhi : Vector R d
  /-- Maximum coordinate side length of the tight bounding box. -/
  dmax : R
  /-- Coordinate axis attaining the maximum side length `dmax`. -/
  longAxis : Fin d
  /-- List of active boxes within the `Near` distance threshold of this box. -/
  near : List (Fin (2 * n))
  /-- List of singleton points currently attracted to this box. -/
  attractors : List (Fin n)

/-- Placeholder inactive box for unallocated slots. -/
def VaidyaBox.empty {R : Type} {n d : ℕ} (z0 : R) (p0 : Fin n) (a0 : Fin d) :
    VaidyaBox R n d where
  active := false
  cnt := 0
  rep := p0
  heads := Vector.replicate d none
  tails := Vector.replicate d none
  lo := Vector.replicate d z0
  hi := Vector.replicate d z0
  ulo := Vector.replicate d z0
  uhi := Vector.replicate d z0
  dmax := z0
  longAxis := a0
  near := []
  attractors := []

@[simp]
theorem VaidyaBox.empty_active {R : Type} {n d : ℕ} (z0 : R) (p0 : Fin n) (a0 : Fin d) :
    (VaidyaBox.empty z0 p0 a0).active = false := by rfl

@[simp]
theorem VaidyaBox.empty_cnt {R : Type} {n d : ℕ} (z0 : R) (p0 : Fin n) (a0 : Fin d) :
    (VaidyaBox.empty z0 p0 a0).cnt = 0 := by rfl

@[simp]
theorem VaidyaBox.empty_attractors {R : Type} {n d : ℕ} (z0 : R) (p0 : Fin n) (a0 : Fin d) :
    (VaidyaBox.empty z0 p0 a0).attractors = [] := by rfl

/-- Full mutable state of Vaidya's box-splitting all-nearest-neighbors algorithm. -/
structure VaidyaState (R : Type) (n d : ℕ) where
  /-- Per-axis static doubly-linked lists storing sorted coordinates within each box. -/
  dlls : Vector (AxisDLL n) d
  /-- Preallocated table of `2 * n` box slots. -/
  boxes : Vector (VaidyaBox R n d) (2 * n)
  /-- Current upper-bound nearest-neighbor distance estimate for each point. -/
  est : Vector R n
  /-- Indexed binary min-heap of non-singleton active boxes keyed by `-dmax`. -/
  heap : IdxMinHeap R (2 * n)
  /-- Next free box-slot index to allocate during a split. -/
  nextId : ℕ

end StateDefs

/-! ### Counted `Near`-List Maintenance Subroutines -/

section NearOps

/-- Counted removal of all occurrences of `target` from a list `xs` in `O(|xs|)` steps. -/
def listRemoveM {R Q α : Type} [DecidableEq α] (target : α) : List α → RealM R Q (List α)
  | [] => pure []
  | x :: rest => do
    let _ ← rStep
    let rest' ← listRemoveM target rest
    pure (if x = target then rest' else x :: rest')

theorem listRemoveM_spec_and_cost {Q α : Type} [DecidableEq α] (inp : Q → ℝ)
    (target : α) (xs : List α) :
    (listRemoveM (R := ℝ) (Q := Q) target xs).eval (RealOp.honest inp) =
      xs.filter (fun x ↦ decide (x ≠ target)) ∧
    (listRemoveM (R := ℝ) (Q := Q) target xs).countQueries (RealOp.honest inp) = xs.length := by
  induction xs with
  | nil => simp [listRemoveM]
  | cons x rest ih =>
    simp only [listRemoveM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      cost_rStep, FreeM.countQueries_pure, add_zero, ih.1, ih.2, List.filter_cons,
      List.length_cons]
    by_cases hx : x = target
    · simp [hx]; omega
    · simp [hx]; omega

/-- Update `near` of one peer box `b'` after `bStar` splits into `idL` and `idR`: remove `bStar`,
and (if `cnt(b') ≥ 2`) prepend `idL` / `idR` whenever within `threshScale * dmax(b')`. -/
def updateNearPeerM {R Q : Type} {n d : ℕ} (threshScale : R)
    (bStar idL idR b' : Fin (2 * n)) (boxes : Vector (VaidyaBox R n d) (2 * n)) :
    RealM R Q (Vector (VaidyaBox R n d) (2 * n)) := do
  let _ ← rStep
  let bx := vget boxes b'
  let near0 ← listRemoveM bStar bx.near
  if 2 ≤ bx.cnt then do
    let lim ← rMul threshScale bx.dmax
    let bxL := vget boxes idL
    let dL ← boxesDistInfM bx.lo bx.hi bxL.lo bxL.hi
    let okL ← rLe dL lim
    let near1 := if okL then idL :: near0 else near0
    let bxR := vget boxes idR
    let dR ← boxesDistInfM bx.lo bx.hi bxR.lo bxR.hi
    let okR ← rLe dR lim
    let near2 := if okR then idR :: near1 else near1
    pure (vset boxes b' { bx with near := near2 })
  else
    pure (vset boxes b' { bx with near := near0 })

/-- Loop `updateNearPeerM` over every `b' ∈ peers`. -/
def updateNearPeersM {R Q : Type} {n d : ℕ} (threshScale : R)
    (bStar idL idR : Fin (2 * n)) :
    List (Fin (2 * n)) → Vector (VaidyaBox R n d) (2 * n) →
    RealM R Q (Vector (VaidyaBox R n d) (2 * n))
  | [], boxes => pure boxes
  | b' :: rest, boxes => do
    let boxes1 ← updateNearPeerM threshScale bStar idL idR b' boxes
    updateNearPeersM threshScale bStar idL idR rest boxes1

/-- Filter candidate boxes `cands` to build `near` of a newly created non-singleton child `idC`. -/
def filterNearChildM {R Q : Type} {n d : ℕ} (threshScale : R)
    (idC : Fin (2 * n)) (boxes : Vector (VaidyaBox R n d) (2 * n)) :
    List (Fin (2 * n)) → RealM R Q (List (Fin (2 * n)))
  | [] => pure []
  | b' :: rest => do
    let _ ← rStep
    let bxC := vget boxes idC
    let lim ← rMul threshScale bxC.dmax
    let bx' := vget boxes b'
    let distB ← boxesDistInfM bxC.lo bxC.hi bx'.lo bx'.hi
    let ok ← rLe distB lim
    let rest' ← filterNearChildM threshScale idC boxes rest
    pure (if ok then b' :: rest' else rest')

theorem updateNearPeerM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d : ℕ} (threshScale : ℝ)
    (bStar idL idR b' : Fin (2 * n)) (boxes : Vector (VaidyaBox ℝ n d) (2 * n))
    (hneL : b' ≠ idL) (hneR : b' ≠ idR) :
    let out := (updateNearPeerM (Q := Q) threshScale bStar idL idR b' boxes).eval
      (RealOp.honest inp)
    let bx := vget boxes b'
    (∀ c, c ≠ b' → vget out c = vget boxes c) ∧
    (vget out b').active = bx.active ∧
    (vget out b').cnt = bx.cnt ∧
    (vget out b').rep = bx.rep ∧
    (vget out b').heads = bx.heads ∧
    (vget out b').tails = bx.tails ∧
    (vget out b').lo = bx.lo ∧
    (vget out b').hi = bx.hi ∧
    (vget out b').ulo = bx.ulo ∧
    (vget out b').uhi = bx.uhi ∧
    (vget out b').dmax = bx.dmax ∧
    (vget out b').longAxis = bx.longAxis ∧
    (vget out b').attractors = bx.attractors ∧
    (idL ∉ bx.near → idR ∉ bx.near → idL ≠ idR → bx.near.Nodup → (vget out b').near.Nodup) ∧
    (2 ≤ bx.cnt → ∀ c, c ∈ (vget out b').near ↔
      (c ∈ bx.near ∧ c ≠ bStar) ∨
      (c = idL ∧ boxesDistInf (vget bx.lo) (vget bx.hi)
        (vget (vget boxes idL).lo) (vget (vget boxes idL).hi) ≤ threshScale * bx.dmax) ∨
      (c = idR ∧ boxesDistInf (vget bx.lo) (vget bx.hi)
        (vget (vget boxes idR).lo) (vget (vget boxes idR).hi) ≤ threshScale * bx.dmax)) ∧
    (¬ 2 ≤ bx.cnt → bx.near = [] → (vget out b').near = []) ∧
    (updateNearPeerM (Q := Q) threshScale bStar idL idR b' boxes).countQueries
      (RealOp.honest inp) ≤ bx.near.length + 12 * d + 6 := by
  classical
  have _ := hneL; have _ := hneR
  set bx := vget boxes b'
  set bxL := vget boxes idL
  set bxR := vget boxes idR
  obtain ⟨hrem_ev, hrem_c⟩ := listRemoveM_spec_and_cost (Q := Q) inp bStar bx.near
  set near0 := bx.near.filter fun x ↦ decide (x ≠ bStar)
  have hdL_ev := eval_boxesDistInfM (Q := Q) inp bx.lo bx.hi bxL.lo bxL.hi
  have hdR_ev := eval_boxesDistInfM (Q := Q) inp bx.lo bx.hi bxR.lo bxR.hi
  have hdL_c := cost_boxesDistInfM (Q := Q) inp bx.lo bx.hi bxL.lo bxL.hi
  have hdR_c := cost_boxesDistInfM (Q := Q) inp bx.lo bx.hi bxR.lo bxR.hi
  by_cases h2 : 2 ≤ bx.cnt
  · set okL := decide (boxesDistInf (vget bx.lo) (vget bx.hi) (vget bxL.lo) (vget bxL.hi) ≤
      threshScale * bx.dmax)
    set okR := decide (boxesDistInf (vget bx.lo) (vget bx.hi) (vget bxR.lo) (vget bxR.hi) ≤
      threshScale * bx.dmax)
    set near1 := if okL then idL :: near0 else near0
    set near2 := if okR then idR :: near1 else near1
    have hev : (updateNearPeerM (Q := Q) threshScale bStar idL idR b' boxes).eval
        (RealOp.honest inp) = vset boxes b' { bx with near := near2 } := by
      simp [updateNearPeerM, bx, hrem_ev, near0, h2, bxL, bxR, hdL_ev, hdR_ev, okL, okR,
        near1, near2]
    have hcost : (updateNearPeerM (Q := Q) threshScale bStar idL idR b' boxes).countQueries
        (RealOp.honest inp) ≤ bx.near.length + 12 * d + 6 := by
      unfold updateNearPeerM
      simp only [FreeM.countQueries_bind, cost_rStep]
      change 1 + ((listRemoveM (R := ℝ) (Q := Q) bStar bx.near).countQueries (RealOp.honest inp) +
        FreeM.countQueries (RealOp.honest inp) (if 2 ≤ bx.cnt then _ else _)) ≤ _
      rw [hrem_c, ite_eq_left h2]
      simp only [FreeM.countQueries_bind, cost_rMul, eval_rMul, cost_rLe, eval_rLe,
        FreeM.countQueries_pure, add_zero]
      change 1 + (bx.near.length + (1 + ((boxesDistInfM (Q := Q) bx.lo bx.hi bxL.lo
        bxL.hi).countQueries (RealOp.honest inp) + (1 + ((boxesDistInfM (Q := Q) bx.lo bx.hi bxR.lo
        bxR.hi).countQueries (RealOp.honest inp) + 1))))) ≤ _
      omega
    rw [hev]
    refine ⟨fun c hc ↦ vget_vset_ne _ _ hc.symm, by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], ?_, ?_, fun hbad _ ↦ absurd h2 hbad, hcost⟩
    · intro hLnot hRnot hLR hnd
      rw [vget_vset_self]
      have hnd0 : near0.Nodup := hnd.filter _
      have hLnot0 : idL ∉ near0 := fun h ↦ hLnot (List.mem_filter.mp h).1
      have hRnot0 : idR ∉ near0 := fun h ↦ hRnot (List.mem_filter.mp h).1
      have hnd1 : near1.Nodup := by
        dsimp only [near1]; split_ifs
        · exact List.nodup_cons.mpr ⟨hLnot0, hnd0⟩
        · exact hnd0
      have hRnot1 : idR ∉ near1 := by
        dsimp only [near1]; split_ifs
        · simp [Ne.symm hLR, hRnot0]
        · exact hRnot0
      dsimp only [near2]; split_ifs
      · exact List.nodup_cons.mpr ⟨hRnot1, hnd1⟩
      · exact hnd1
    · intro _ c
      rw [vget_vset_self]
      dsimp only [near2, near1, okR, okL, near0]
      by_cases hL : boxesDistInf (vget bx.lo) (vget bx.hi) (vget bxL.lo) (vget bxL.hi) ≤
          threshScale * bx.dmax <;>
      by_cases hR : boxesDistInf (vget bx.lo) (vget bx.hi) (vget bxR.lo) (vget bxR.hi) ≤
          threshScale * bx.dmax <;>
      simp [hL, hR] <;> tauto
  · have hev : (updateNearPeerM (Q := Q) threshScale bStar idL idR b' boxes).eval
        (RealOp.honest inp) = vset boxes b' { bx with near := near0 } := by
      simp [updateNearPeerM, bx, hrem_ev, near0, h2]
    have hcost : (updateNearPeerM (Q := Q) threshScale bStar idL idR b' boxes).countQueries
        (RealOp.honest inp) ≤ bx.near.length + 12 * d + 6 := by
      unfold updateNearPeerM
      simp only [FreeM.countQueries_bind, cost_rStep]
      change 1 + ((listRemoveM (R := ℝ) (Q := Q) bStar bx.near).countQueries (RealOp.honest inp) +
        FreeM.countQueries (RealOp.honest inp) (if 2 ≤ bx.cnt then _ else _)) ≤ _
      rw [hrem_c, ite_eq_right h2, FreeM.countQueries_pure]
      omega
    rw [hev]
    refine ⟨fun c hc ↦ vget_vset_ne _ _ hc.symm, by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], by simp [vget_vset_self], by simp [vget_vset_self],
      by simp [vget_vset_self], fun _ _ _ hnd ↦ ?_, fun hbad ↦ absurd hbad h2,
      fun _ hnil ↦ by simp [vget_vset_self, near0, hnil], hcost⟩
    rw [vget_vset_self]
    exact hnd.filter _

theorem updateNearPeersM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d cap : ℕ} (threshScale : ℝ)
    (bStar idL idR : Fin (2 * n)) (peers : List (Fin (2 * n)))
    (boxes : Vector (VaidyaBox ℝ n d) (2 * n))
    (hp_nd : peers.Nodup) (hLnot : idL ∉ peers) (hRnot : idR ∉ peers) (hLR : idL ≠ idR)
    (hcap : ∀ b' ∈ peers, (vget boxes b').near.length ≤ cap)
    (hnd_in : ∀ b' ∈ peers, (vget boxes b').near.Nodup ∧ idL ∉ (vget boxes b').near ∧
      idR ∉ (vget boxes b').near) :
    let out := (updateNearPeersM (Q := Q) threshScale bStar idL idR peers boxes).eval
      (RealOp.honest inp)
    (∀ c, c ∉ peers → vget out c = vget boxes c) ∧
    (∀ b', (vget out b').active = (vget boxes b').active ∧
      (vget out b').cnt = (vget boxes b').cnt ∧
      (vget out b').rep = (vget boxes b').rep ∧
      (vget out b').heads = (vget boxes b').heads ∧
      (vget out b').tails = (vget boxes b').tails ∧
      (vget out b').lo = (vget boxes b').lo ∧
      (vget out b').hi = (vget boxes b').hi ∧
      (vget out b').ulo = (vget boxes b').ulo ∧
      (vget out b').uhi = (vget boxes b').uhi ∧
      (vget out b').dmax = (vget boxes b').dmax ∧
      (vget out b').longAxis = (vget boxes b').longAxis ∧
      (vget out b').attractors = (vget boxes b').attractors) ∧
    (∀ b' ∈ peers, (vget out b').near.Nodup) ∧
    (∀ b' ∈ peers, 2 ≤ (vget boxes b').cnt → ∀ c, c ∈ (vget out b').near ↔
      (c ∈ (vget boxes b').near ∧ c ≠ bStar) ∨
      (c = idL ∧ boxesDistInf (vget (vget boxes b').lo) (vget (vget boxes b').hi)
        (vget (vget boxes idL).lo) (vget (vget boxes idL).hi) ≤
          threshScale * (vget boxes b').dmax) ∨
      (c = idR ∧ boxesDistInf (vget (vget boxes b').lo) (vget (vget boxes b').hi)
        (vget (vget boxes idR).lo) (vget (vget boxes idR).hi) ≤
          threshScale * (vget boxes b').dmax)) ∧
    (∀ b' ∈ peers, ¬ 2 ≤ (vget boxes b').cnt → (vget boxes b').near = [] →
      (vget out b').near = []) ∧
    (updateNearPeersM (Q := Q) threshScale bStar idL idR peers boxes).countQueries
      (RealOp.honest inp) ≤ peers.length * (cap + 12 * d + 6) := by
  induction peers generalizing boxes with
  | nil =>
    simp [updateNearPeersM]
  | cons p rest ih =>
    obtain ⟨hp_not, hrest_nd⟩ := List.nodup_cons.mp hp_nd
    have hpL : p ≠ idL := fun h ↦ hLnot (h ▸ List.mem_cons_self)
    have hpR : p ≠ idR := fun h ↦ hRnot (h ▸ List.mem_cons_self)
    have hLrest : idL ∉ rest := fun h ↦ hLnot (List.mem_cons_of_mem _ h)
    have hRrest : idR ∉ rest := fun h ↦ hRnot (List.mem_cons_of_mem _ h)
    set boxes1 := (updateNearPeerM (Q := Q) threshScale bStar idL idR p boxes).eval
      (RealOp.honest inp)
    have h1 := updateNearPeerM_spec_and_cost (Q := Q) inp threshScale bStar idL idR p boxes hpL hpR
    obtain ⟨h1_ot, h1_act, h1_cnt, h1_rep, h1_hd, h1_tl, h1_lo, h1_hi, h1_ulo, h1_uhi,
      h1_dm, h1_ax, h1_att, h1_nd, h1_iff, h1_nil, h1_cost⟩ := h1
    have hcap_rest : ∀ b' ∈ rest, (vget boxes1 b').near.length ≤ cap := fun b' hb' ↦ by
      have hne : b' ≠ p := fun h ↦ hp_not (h ▸ hb')
      rw [h1_ot b' hne]; exact hcap b' (List.mem_cons_of_mem _ hb')
    have hnd_rest : ∀ b' ∈ rest, (vget boxes1 b').near.Nodup ∧ idL ∉ (vget boxes1 b').near ∧
        idR ∉ (vget boxes1 b').near := fun b' hb' ↦ by
      have hne : b' ≠ p := fun h ↦ hp_not (h ▸ hb')
      rw [h1_ot b' hne]; exact hnd_in b' (List.mem_cons_of_mem _ hb')
    obtain ⟨h2_ot, h2_flds, h2_nd, h2_iff, h2_nil, h2_cost⟩ := ih boxes1 hrest_nd hLrest hRrest
      hcap_rest hnd_rest
    have hev : (updateNearPeersM (Q := Q) threshScale bStar idL idR (p :: rest) boxes).eval
        (RealOp.honest inp) =
        (updateNearPeersM (Q := Q) threshScale bStar idL idR rest boxes1).eval
          (RealOp.honest inp) := by
      simp [updateNearPeersM, boxes1]
    have hcost : (updateNearPeersM (Q := Q) threshScale bStar idL idR (p :: rest)
        boxes).countQueries (RealOp.honest inp) =
        (updateNearPeerM (Q := Q) threshScale bStar idL idR p boxes).countQueries
          (RealOp.honest inp) +
        (updateNearPeersM (Q := Q) threshScale bStar idL idR rest boxes1).countQueries
          (RealOp.honest inp) := by
      simp [updateNearPeersM, boxes1]
    refine ⟨fun c hc ↦ ?_, fun b' ↦ ?_, fun b' hb' ↦ ?_, fun b' hb' h2cnt c ↦ ?_,
      fun b' hb' hnot2 hnil ↦ ?_, ?_⟩
    · rw [hev, h2_ot c (fun h ↦ hc (List.mem_cons_of_mem _ h)),
        h1_ot c (fun h ↦ hc (h ▸ List.mem_cons_self))]
    · rw [hev]
      have hf2 := h2_flds b'
      by_cases hbp : b' = p
      · subst hbp
        exact ⟨hf2.1.trans h1_act, hf2.2.1.trans h1_cnt, hf2.2.2.1.trans h1_rep,
          hf2.2.2.2.1.trans h1_hd, hf2.2.2.2.2.1.trans h1_tl, hf2.2.2.2.2.2.1.trans h1_lo,
          hf2.2.2.2.2.2.2.1.trans h1_hi, hf2.2.2.2.2.2.2.2.1.trans h1_ulo,
          hf2.2.2.2.2.2.2.2.2.1.trans h1_uhi, hf2.2.2.2.2.2.2.2.2.2.1.trans h1_dm,
          hf2.2.2.2.2.2.2.2.2.2.2.1.trans h1_ax, hf2.2.2.2.2.2.2.2.2.2.2.2.trans h1_att⟩
      · rw [h1_ot b' hbp] at hf2
        exact hf2
    · rw [hev]
      rcases List.mem_cons.mp hb' with hbp | hb''
      · rw [hbp, h2_ot p hp_not]
        obtain ⟨hnp, hLp, hRp⟩ := hnd_in p List.mem_cons_self
        exact h1_nd hLp hRp hLR hnp
      · exact h2_nd b' hb''
    · rw [hev]
      rcases List.mem_cons.mp hb' with hbp | hb''
      · rw [hbp, h2_ot p hp_not]
        exact h1_iff (by rwa [← hbp]) c
      · have hne : b' ≠ p := fun h ↦ hp_not (h ▸ hb'')
        have hbox_eq : vget boxes1 b' = vget boxes b' := h1_ot b' hne
        have hL_eq : vget boxes1 idL = vget boxes idL := h1_ot idL hpL.symm
        have hR_eq : vget boxes1 idR = vget boxes idR := h1_ot idR hpR.symm
        have h2cnt' : 2 ≤ (vget boxes1 b').cnt := by rw [hbox_eq]; exact h2cnt
        have hi := h2_iff b' hb'' h2cnt' c
        rwa [hbox_eq, hL_eq, hR_eq] at hi
    · rw [hev]
      rcases List.mem_cons.mp hb' with hbp | hb''
      · rw [hbp, h2_ot p hp_not]
        exact h1_nil (by rwa [← hbp]) (by rwa [← hbp])
      · have hne : b' ≠ p := fun h ↦ hp_not (h ▸ hb'')
        have hbox_eq : vget boxes1 b' = vget boxes b' := h1_ot b' hne
        exact h2_nil b' hb'' (by rwa [hbox_eq]) (by rwa [hbox_eq])
    · rw [hcost, List.length_cons, Nat.add_mul, one_mul]
      have hcap_p := hcap p List.mem_cons_self
      omega

theorem filterNearChildM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d : ℕ} (threshScale : ℝ)
    (idC : Fin (2 * n)) (boxes : Vector (VaidyaBox ℝ n d) (2 * n)) (cands : List (Fin (2 * n))) :
    let out := (filterNearChildM (Q := Q) threshScale idC boxes cands).eval (RealOp.honest inp)
    (cands.Nodup → out.Nodup) ∧
    (∀ b', b' ∈ out ↔ b' ∈ cands ∧
      boxesDistInf (vget (vget boxes idC).lo) (vget (vget boxes idC).hi)
        (vget (vget boxes b').lo) (vget (vget boxes b').hi) ≤
        threshScale * (vget boxes idC).dmax) ∧
    (filterNearChildM (Q := Q) threshScale idC boxes cands).countQueries (RealOp.honest inp) ≤
      cands.length * (6 * d + 4) := by
  classical
  induction cands with
  | nil => simp [filterNearChildM]
  | cons b' rest ih =>
    set bxC := vget boxes idC
    set bx' := vget boxes b'
    have hd_ev := eval_boxesDistInfM (Q := Q) inp bxC.lo bxC.hi bx'.lo bx'.hi
    have hd_c := cost_boxesDistInfM (Q := Q) inp bxC.lo bxC.hi bx'.lo bx'.hi
    set ok := decide (boxesDistInf (vget bxC.lo) (vget bxC.hi) (vget bx'.lo) (vget bx'.hi) ≤
      threshScale * bxC.dmax)
    set restOut := (filterNearChildM (Q := Q) threshScale idC boxes rest).eval (RealOp.honest inp)
    have hev : (filterNearChildM (Q := Q) threshScale idC boxes (b' :: rest)).eval
        (RealOp.honest inp) = if ok then b' :: restOut else restOut := by
      simp [filterNearChildM, bxC, bx', hd_ev, ok, restOut]
    have hcost : (filterNearChildM (Q := Q) threshScale idC boxes (b' :: rest)).countQueries
        (RealOp.honest inp) ≤ (6 * d + 4) +
        (filterNearChildM (Q := Q) threshScale idC boxes rest).countQueries
          (RealOp.honest inp) := by
      simp only [filterNearChildM, FreeM.countQueries_bind, cost_rStep, cost_rMul, eval_rMul,
        cost_rLe, eval_rLe, FreeM.countQueries_pure, add_zero]
      change 1 + (1 + ((boxesDistInfM (Q := Q) bxC.lo bxC.hi bx'.lo bx'.hi).countQueries
        (RealOp.honest inp) + (1 +
        (filterNearChildM (Q := Q) threshScale idC boxes rest).countQueries
          (RealOp.honest inp)))) ≤ _
      omega
    refine ⟨fun hnd ↦ ?_, fun x ↦ ?_, ?_⟩
    · rw [hev]
      obtain ⟨hb'_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      split_ifs
      · refine List.nodup_cons.mpr ⟨fun hm ↦ hb'_not ((ih.2.1 b').mp hm).1, ih.1 hrest_nd⟩
      · exact ih.1 hrest_nd
    · rw [hev]
      by_cases hok : boxesDistInf (vget bxC.lo) (vget bxC.hi) (vget bx'.lo) (vget bx'.hi) ≤
          threshScale * bxC.dmax
      · have hok' : ok = true := decide_eq_true hok
        rw [ite_eq_left hok', List.mem_cons, ih.2.1 x, List.mem_cons]
        constructor
        · rintro (rfl | ⟨hx, hdist⟩)
          · exact ⟨Or.inl rfl, hok⟩
          · exact ⟨Or.inr hx, hdist⟩
        · rintro ⟨rfl | hx, hdist⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hdist⟩
      · have hok' : ¬ ok = true := by simp [ok, hok]
        rw [ite_eq_right hok', ih.2.1 x, List.mem_cons]
        constructor
        · rintro ⟨hx, hdist⟩; exact ⟨Or.inr hx, hdist⟩
        · rintro ⟨rfl | hx, hdist⟩
          · exact absurd hdist hok
          · exact ⟨hx, hdist⟩
    · rw [List.length_cons, Nat.add_mul, one_mul]
      have h2 := ih.2.2
      omega

end NearOps

/-! ### Attractor Propagation, New-Singleton Updates, and Initialization -/

section AttractorAndInitOps

/-- Helper testing whether surviving attractor `i` stays in a child's attractor list. -/
def maybeKeepAttrM {R Q : Type} {n : ℕ} (cnt : ℕ) (muR dChild dmaxChild e : R)
    (i : Fin n) (acc : List (Fin n)) : RealM R Q (List (Fin n)) :=
  if 2 ≤ cnt then do
    let rad ← rMul muR dmaxChild
    let lb ← rSub dChild rad
    let keep ← rLe lb e
    pure (if keep then i :: acc else acc)
  else
    pure acc

private theorem eval_maybeKeepAttrM {Q : Type} (inp : Q → ℝ) {n : ℕ}
    (cnt : ℕ) (muR dChild dmaxChild e : ℝ) (i : Fin n) (acc : List (Fin n)) :
    (maybeKeepAttrM (Q := Q) cnt muR dChild dmaxChild e i acc).eval (RealOp.honest inp) =
      if 2 ≤ cnt ∧ dChild - muR * dmaxChild ≤ e then i :: acc else acc := by
  classical
  unfold maybeKeepAttrM
  by_cases h2 : 2 ≤ cnt
  · by_cases hle : dChild - muR * dmaxChild ≤ e <;> simp [h2, hle]
  · simp [h2]

private theorem cost_maybeKeepAttrM {Q : Type} (inp : Q → ℝ) {n : ℕ}
    (cnt : ℕ) (muR dChild dmaxChild e : ℝ) (i : Fin n) (acc : List (Fin n)) :
    (maybeKeepAttrM (Q := Q) cnt muR dChild dmaxChild e i acc).countQueries
      (RealOp.honest inp) ≤ 3 := by
  unfold maybeKeepAttrM
  by_cases h2 : 2 ≤ cnt <;> simp [h2]

/-- Propagate `Attractors(b*)` to the two children `bL` and `bR`, dropping pruned attractors in
`O(1)` each and updating `est` for surviving attractors. -/
def processAttractorsAuxM {R Q : Type} {n : ℕ}
    (distM : Fin n → Fin n → RealM R Q R) (muR : R)
    (repStar : Fin n) (dmaxStar : R)
    (cntL : ℕ) (repL : Fin n) (dmaxL : R)
    (cntR : ℕ) (repR : Fin n) (dmaxR : R) :
    List (Fin n) → Vector R n → List (Fin n) → List (Fin n) →
    RealM R Q (Vector R n × List (Fin n) × List (Fin n))
  | [], est, accL, accR => pure (est, accL, accR)
  | i :: rest, est, accL, accR => do
    let _ ← rStep
    let dS ← distM i repStar
    let radS ← rMul muR dmaxStar
    let lbS ← rSub dS radS
    let surv ← rLe lbS (vget est i)
    if surv then do
      let dL ← distM i repL
      let e1 ← rMin (vget est i) dL
      let accL' ← maybeKeepAttrM cntL muR dL dmaxL e1 i accL
      let dR ← distM i repR
      let e2 ← rMin e1 dR
      let accR' ← maybeKeepAttrM cntR muR dR dmaxR e2 i accR
      processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
        rest (vset est i e2) accL' accR'
    else
      processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
        rest est accL accR

private theorem processAttractorsAuxM_acc_mono {Q : Type} (inp : Q → ℝ) {n : ℕ}
    {distF : Fin n → Fin n → ℝ} {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = distF u v)
    (muR : ℝ) (repStar : Fin n) (dmaxStar : ℝ)
    (cntL : ℕ) (repL : Fin n) (dmaxL : ℝ) (cntR : ℕ) (repR : Fin n) (dmaxR : ℝ)
    (atts : List (Fin n)) (est : Vector ℝ n) (accL accR : List (Fin n)) :
    let out := (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
      atts est accL accR).eval (RealOp.honest inp)
    (∀ x ∈ accL, x ∈ out.2.1) ∧ (∀ x ∈ accR, x ∈ out.2.2) := by
  classical
  induction atts generalizing est accL accR with
  | nil => simp [processAttractorsAuxM]
  | cons y ys ih =>
    by_cases hs : distF y repStar - muR * dmaxStar ≤ vget est y
    · simp only [processAttractorsAuxM, FreeM.eval_bind, hd_ev, eval_rMul, eval_rSub,
        eval_rLe, decide_eq_true hs, ↓reduceIte, eval_rMin, eval_maybeKeepAttrM]
      constructor
      · intro x hx
        apply (ih _ _ _).1
        split_ifs
        · exact List.mem_cons_of_mem _ hx
        · exact hx
      · intro x hx
        apply (ih _ _ _).2
        split_ifs
        · exact List.mem_cons_of_mem _ hx
        · exact hx
    · simp only [processAttractorsAuxM, FreeM.eval_bind, hd_ev, eval_rMul, eval_rSub,
        eval_rLe, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
      exact ih est accL accR

theorem processAttractorsAuxM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n Bd : ℕ}
    {distF : Fin n → Fin n → ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = distF u v)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    (muR : ℝ) (repStar : Fin n) (dmaxStar : ℝ)
    (cntL : ℕ) (repL : Fin n) (dmaxL : ℝ)
    (cntR : ℕ) (repR : Fin n) (dmaxR : ℝ)
    (atts : List (Fin n)) (est : Vector ℝ n) (accL accR : List (Fin n))
    (hatts_nd : atts.Nodup) (haccL_nd : accL.Nodup) (haccR_nd : accR.Nodup)
    (hdisjL : ∀ i ∈ atts, i ∉ accL) (hdisjR : ∀ i ∈ atts, i ∉ accR) :
    let out := (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
      atts est accL accR).eval (RealOp.honest inp)
    let survList := atts.filter fun i ↦
      decide (distF i repStar - muR * dmaxStar ≤ vget est i)
    (∀ j, j ∉ atts → vget out.1 j = vget est j) ∧
    (∀ j, vget out.1 j ≤ vget est j) ∧
    (∀ i ∈ atts,
      vget out.1 i = vget est i ∨
      vget out.1 i = distF i repL ∨
      vget out.1 i = distF i repR) ∧
    (∀ i ∈ atts,
      (vget out.1 i < distF i repStar - muR * dmaxStar) ∨
      (vget out.1 i ≤ distF i repL ∧ vget out.1 i ≤ distF i repR ∧
        (2 ≤ cntL → vget out.1 i < distF i repL - muR * dmaxL ∨ i ∈ out.2.1) ∧
        (2 ≤ cntR → vget out.1 i < distF i repR - muR * dmaxR ∨ i ∈ out.2.2))) ∧
    out.2.1.Nodup ∧ out.2.2.Nodup ∧
    (∀ i, i ∈ out.2.1 → i ∈ accL ∨ (2 ≤ cntL ∧ i ∈ survList ∧ vget out.1 i ≤ distF i repL)) ∧
    (∀ i, i ∈ out.2.2 → i ∈ accR ∨ (2 ≤ cntR ∧ i ∈ survList ∧ vget out.1 i ≤ distF i repR)) ∧
    out.2.1.length ≤ accL.length + survList.length ∧
    out.2.2.length ≤ accR.length + survList.length ∧
    (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
      atts est accL accR).countQueries (RealOp.honest inp) ≤
      atts.length * (Bd + 4) + survList.length * (2 * Bd + 8) := by
  classical
  induction atts generalizing est accL accR with
  | nil =>
    simp [processAttractorsAuxM, haccL_nd, haccR_nd]
  | cons i rest ih =>
    obtain ⟨hi_not, hrest_nd⟩ := List.nodup_cons.mp hatts_nd
    have hdisjL_rest : ∀ x ∈ rest, x ∉ accL := fun x hx ↦ hdisjL x (List.mem_cons_of_mem _ hx)
    have hdisjR_rest : ∀ x ∈ rest, x ∉ accR := fun x hx ↦ hdisjR x (List.mem_cons_of_mem _ hx)
    have hi_notL : i ∉ accL := hdisjL i List.mem_cons_self
    have hi_notR : i ∉ accR := hdisjR i List.mem_cons_self
    by_cases hsurv : distF i repStar - muR * dmaxStar ≤ vget est i
    · set e1 := min (vget est i) (distF i repL)
      set e2 := min e1 (distF i repR)
      set keepL : Bool := decide (2 ≤ cntL ∧ distF i repL - muR * dmaxL ≤ e1)
      set keepR : Bool := decide (2 ≤ cntR ∧ distF i repR - muR * dmaxR ≤ e2)
      set accL' := if keepL then i :: accL else accL
      set accR' := if keepR then i :: accR else accR
      set est' := vset est i e2
      have haccL'_nd : accL'.Nodup := by
        dsimp only [accL']; split_ifs
        · exact List.nodup_cons.mpr ⟨hi_notL, haccL_nd⟩
        · exact haccL_nd
      have haccR'_nd : accR'.Nodup := by
        dsimp only [accR']; split_ifs
        · exact List.nodup_cons.mpr ⟨hi_notR, haccR_nd⟩
        · exact haccR_nd
      have hdisjL' : ∀ x ∈ rest, x ∉ accL' := fun x hx ↦ by
        have hxi : x ≠ i := fun h ↦ hi_not (h ▸ hx)
        dsimp only [accL']; split_ifs
        · simp [hxi, hdisjL_rest x hx]
        · exact hdisjL_rest x hx
      have hdisjR' : ∀ x ∈ rest, x ∉ accR' := fun x hx ↦ by
        have hxi : x ≠ i := fun h ↦ hi_not (h ▸ hx)
        dsimp only [accR']; split_ifs
        · simp [hxi, hdisjR_rest x hx]
        · exact hdisjR_rest x hx
      have hfilt_rest :
          (rest.filter fun x ↦ decide (distF x repStar - muR * dmaxStar ≤ vget est' x)) =
          (rest.filter fun x ↦ decide (distF x repStar - muR * dmaxStar ≤ vget est x)) := by
        refine List.filter_congr fun x hx ↦ ?_
        have hxi : i ≠ x := fun h ↦ hi_not (h ▸ hx)
        simp [est', vget_vset_ne _ _ hxi]
      have hfilt_cons : ((i :: rest).filter fun x ↦
            decide (distF x repStar - muR * dmaxStar ≤ vget est x)) =
          i :: (rest.filter fun x ↦ decide (distF x repStar - muR * dmaxStar ≤ vget est x)) := by
        simp only [List.filter_cons, decide_eq_true hsurv, ↓reduceIte]
      obtain ⟨hr_ot, hr_le, hr_val, hr_spec, hr_ndL, hr_ndR, hr_memL, hr_memR, hr_lenL, hr_lenR,
        hr_cost⟩ := ih est' accL' accR' hrest_nd haccL'_nd haccR'_nd hdisjL' hdisjR'
      rw [hfilt_rest] at hr_memL hr_memR hr_lenL hr_lenR hr_cost
      have hevL : (maybeKeepAttrM (Q := Q) cntL muR (distF i repL) dmaxL e1 i accL).eval
          (RealOp.honest inp) = accL' := by
        rw [eval_maybeKeepAttrM]; simp [accL', keepL]
      have hevR : (maybeKeepAttrM (Q := Q) cntR muR (distF i repR) dmaxR e2 i accR).eval
          (RealOp.honest inp) = accR' := by
        rw [eval_maybeKeepAttrM]; simp [accR', keepR]
      have hev : (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            (i :: rest) est accL accR).eval (RealOp.honest inp) =
          (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            rest est' accL' accR').eval (RealOp.honest inp) := by
        simp [processAttractorsAuxM, hd_ev, hsurv, e1, e2, hevL, hevR, est']
      have hcost_step : (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR
            dmaxR (i :: rest) est accL accR).countQueries (RealOp.honest inp) ≤
          (3 * Bd + 12) +
          (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            rest est' accL' accR').countQueries (RealOp.honest inp) := by
        simp only [processAttractorsAuxM, FreeM.countQueries_bind, cost_rStep, hd_ev, cost_rMul,
          eval_rMul, cost_rSub, eval_rSub, cost_rLe, eval_rLe, decide_eq_true hsurv, ↓reduceIte,
          cost_rMin, eval_rMin]
        have hcL := cost_maybeKeepAttrM (Q := Q) inp cntL muR (distF i repL) dmaxL e1 i accL
        have hcR := cost_maybeKeepAttrM (Q := Q) inp cntR muR (distF i repR) dmaxR e2 i accR
        have hbS := hdB i repStar
        have hbL := hdB i repL
        have hbR := hdB i repR
        change 1 + ((distM i repStar).countQueries (RealOp.honest inp) + (1 + (1 + (1 +
          ((distM i repL).countQueries (RealOp.honest inp) + (1 +
          ((maybeKeepAttrM (Q := Q) cntL muR (distF i repL) dmaxL e1 i accL).countQueries
            (RealOp.honest inp) +
          ((distM i repR).countQueries (RealOp.honest inp) + (1 +
          ((maybeKeepAttrM (Q := Q) cntR muR (distF i repR) dmaxR e2 i accR).countQueries
            (RealOp.honest inp) +
          (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            rest est'
            ((maybeKeepAttrM (Q := Q) cntL muR (distF i repL) dmaxL e1 i accL).eval
              (RealOp.honest inp))
            ((maybeKeepAttrM (Q := Q) cntR muR (distF i repR) dmaxR e2 i accR).eval
              (RealOp.honest inp))).countQueries (RealOp.honest inp))))))))))) ≤ _
        rw [hevL, hevR]
        omega
      have he2_le_est : e2 ≤ vget est i := (min_le_left _ _).trans (min_le_left _ _)
      have he2_le_L : e2 ≤ distF i repL := (min_le_left _ _).trans (min_le_right _ _)
      have he2_le_R : e2 ≤ distF i repR := min_le_right _ _
      have hi_out_eq : vget ((processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL
          cntR repR dmaxR rest est' accL' accR').eval (RealOp.honest inp)).1 i = e2 := by
        rw [hr_ot i hi_not]; simp [est', vget_vset_self]
      obtain ⟨haccL_sub, haccR_sub⟩ := processAttractorsAuxM_acc_mono (Q := Q) inp hd_ev muR
        repStar dmaxStar cntL repL dmaxL cntR repR dmaxR rest est' accL' accR'
      dsimp only
      rw [hev, hfilt_cons]
      refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, hr_ndL, hr_ndR,
        fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · have hji : i ≠ j := fun h ↦ hj (h ▸ List.mem_cons_self)
        rw [hr_ot j (fun h ↦ hj (List.mem_cons_of_mem _ h))]
        exact vget_vset_ne _ _ hji
      · by_cases hji : j = i
        · subst hji; rw [hi_out_eq]; exact he2_le_est
        · exact (hr_le j).trans (by rw [vget_vset_ne _ _ (Ne.symm hji)])
      · rcases List.mem_cons.mp hx with hxi | hx'
        · rw [hxi, hi_out_eq]
          dsimp only [e2]
          rcases min_choice e1 (distF i repR) with h2 | h2
          · rw [h2]
            dsimp only [e1]
            rcases min_choice (vget est i) (distF i repL) with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · have hxi : i ≠ x := fun h ↦ hi_not (h ▸ hx')
          have hv := hr_val x hx'
          rwa [vget_vset_ne _ _ hxi] at hv
      · rcases List.mem_cons.mp hx with hxi | hx'
        · rw [hxi, hi_out_eq]
          refine Or.inr ⟨he2_le_L, he2_le_R, fun h2L ↦ ?_, fun h2R ↦ ?_⟩
          · by_cases hkL : distF i repL - muR * dmaxL ≤ e1
            · right
              apply haccL_sub
              simp [accL', keepL, h2L, hkL]
            · left
              have : e2 ≤ e1 := min_le_left _ _
              linarith
          · by_cases hkR : distF i repR - muR * dmaxR ≤ e2
            · right
              apply haccR_sub
              simp [accR', keepR, h2R, hkR]
            · left; linarith
        · exact hr_spec x hx'
      · rcases hr_memL x hx with hxL' | ⟨h2L, hxs, hle⟩
        · dsimp only [accL'] at hxL'
          split_ifs at hxL' with hkL
          · rcases List.mem_cons.mp hxL' with rfl | hxL
            · have hkL' := decide_eq_true_eq.mp hkL
              exact Or.inr ⟨hkL'.1, List.mem_cons_self, by rw [hi_out_eq]; exact he2_le_L⟩
            · exact Or.inl hxL
          · exact Or.inl hxL'
        · exact Or.inr ⟨h2L, List.mem_cons_of_mem _ hxs, hle⟩
      · rcases hr_memR x hx with hxR' | ⟨h2R, hxs, hle⟩
        · dsimp only [accR'] at hxR'
          split_ifs at hxR' with hkR
          · rcases List.mem_cons.mp hxR' with rfl | hxR
            · have hkR' := decide_eq_true_eq.mp hkR
              exact Or.inr ⟨hkR'.1, List.mem_cons_self, by rw [hi_out_eq]; exact he2_le_R⟩
            · exact Or.inl hxR
          · exact Or.inl hxR'
        · exact Or.inr ⟨h2R, List.mem_cons_of_mem _ hxs, hle⟩
      · have hlenL : accL'.length ≤ accL.length + 1 := by
          dsimp only [accL']; split_ifs <;> simp
        simp only [List.length_cons]; omega
      · have hlenR : accR'.length ≤ accR.length + 1 := by
          dsimp only [accR']; split_ifs <;> simp
        simp only [List.length_cons]; omega
      · simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    · have hfilt_cons : ((i :: rest).filter fun x ↦
            decide (distF x repStar - muR * dmaxStar ≤ vget est x)) =
          rest.filter fun x ↦ decide (distF x repStar - muR * dmaxStar ≤ vget est x) := by
        simp only [List.filter_cons, decide_eq_false hsurv, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hr_ot, hr_le, hr_val, hr_spec, hr_ndL, hr_ndR, hr_memL, hr_memR, hr_lenL, hr_lenR,
        hr_cost⟩ := ih est accL accR hrest_nd haccL_nd haccR_nd hdisjL_rest hdisjR_rest
      have hev : (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            (i :: rest) est accL accR).eval (RealOp.honest inp) =
          (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            rest est accL accR).eval (RealOp.honest inp) := by
        simp [processAttractorsAuxM, hd_ev, hsurv]
      have hcost_step : (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR
            dmaxR (i :: rest) est accL accR).countQueries (RealOp.honest inp) ≤
          (Bd + 4) +
          (processAttractorsAuxM distM muR repStar dmaxStar cntL repL dmaxL cntR repR dmaxR
            rest est accL accR).countQueries (RealOp.honest inp) := by
        simp only [processAttractorsAuxM, FreeM.countQueries_bind, cost_rStep, hd_ev, cost_rMul,
          eval_rMul, cost_rSub, eval_rSub, cost_rLe, eval_rLe, decide_eq_false hsurv,
          Bool.false_eq_true, ↓reduceIte]
        have hbS := hdB i repStar
        omega
      dsimp only
      rw [hev, hfilt_cons]
      refine ⟨fun j hj ↦ hr_ot j (fun h ↦ hj (List.mem_cons_of_mem _ h)), hr_le, fun x hx ↦ ?_,
        fun x hx ↦ ?_, hr_ndL, hr_ndR, hr_memL, hr_memR, hr_lenL, hr_lenR, ?_⟩
      · rcases List.mem_cons.mp hx with hxi | hx'
        · rw [hxi]; exact Or.inl (hr_ot i hi_not)
        · exact hr_val x hx'
      · rcases List.mem_cons.mp hx with hxi | hx'
        · rw [hxi]; left
          rw [hr_ot i hi_not]
          exact lt_of_not_ge hsurv
        · exact hr_spec x hx'
      · simp only [List.length_cons, Nat.add_mul, one_mul]; omega

/-- Helper testing whether new singleton `i` should be inserted into `Attractors(b')`. -/
def maybePushAttrM {R Q : Type} {n d : ℕ} (muR d' e' : R) (i : Fin n) (b' : Fin (2 * n))
    (boxes : Vector (VaidyaBox R n d) (2 * n)) :
    RealM R Q (Vector (VaidyaBox R n d) (2 * n)) :=
  let bx := vget boxes b'
  if 2 ≤ bx.cnt then do
    let rad ← rMul muR bx.dmax
    let lb ← rSub d' rad
    let keep ← rLe lb e'
    pure (if keep then vset boxes b' { bx with attractors := i :: bx.attractors } else boxes)
  else
    pure boxes

private theorem eval_maybePushAttrM {Q : Type} (inp : Q → ℝ) {n d : ℕ} (muR d' e' : ℝ)
    (i : Fin n) (b' : Fin (2 * n)) (boxes : Vector (VaidyaBox ℝ n d) (2 * n)) :
    (maybePushAttrM (Q := Q) muR d' e' i b' boxes).eval (RealOp.honest inp) =
      let bx := vget boxes b'
      if 2 ≤ bx.cnt ∧ d' - muR * bx.dmax ≤ e' then
        vset boxes b' { bx with attractors := i :: bx.attractors }
      else boxes := by
  classical
  unfold maybePushAttrM
  by_cases h2 : 2 ≤ (vget boxes b').cnt
  · by_cases hle : d' - muR * (vget boxes b').dmax ≤ e' <;> simp [h2, hle]
  · simp [h2]

private theorem cost_maybePushAttrM {Q : Type} (inp : Q → ℝ) {n d : ℕ} (muR d' e' : ℝ)
    (i : Fin n) (b' : Fin (2 * n)) (boxes : Vector (VaidyaBox ℝ n d) (2 * n)) :
    (maybePushAttrM (Q := Q) muR d' e' i b' boxes).countQueries (RealOp.honest inp) ≤ 3 := by
  unfold maybePushAttrM
  by_cases h2 : 2 ≤ (vget boxes b').cnt <;> simp [h2]

/-- For a newly created singleton box `{p_i}`, scan candidate neighbor boxes `cands` (`sibling ::
Near(b*)`), updating `est[i]` against every `rep(b')` and inserting `i` into `Attractors(b')`
whenever `b'` is non-singleton and `dist(p_i, rep(b')) - MU * dmax(b') ≤ est[i]`. -/
def processNewSingletonM {R Q : Type} {n d : ℕ}
    (distM : Fin n → Fin n → RealM R Q R) (muR : R) (i : Fin n) :
    List (Fin (2 * n)) → Vector R n → Vector (VaidyaBox R n d) (2 * n) →
    RealM R Q (Vector R n × Vector (VaidyaBox R n d) (2 * n))
  | [], est, boxes => pure (est, boxes)
  | b' :: rest, est, boxes => do
    let _ ← rStep
    let bx := vget boxes b'
    let d' ← distM i bx.rep
    let e' ← rMin (vget est i) d'
    let est1 := vset est i e'
    let boxes1 ← maybePushAttrM muR d' e' i b' boxes
    processNewSingletonM distM muR i rest est1 boxes1

theorem processNewSingletonM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bd : ℕ}
    {distF : Fin n → Fin n → ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = distF u v)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    (muR : ℝ) (i : Fin n) (cands : List (Fin (2 * n)))
    (est : Vector ℝ n) (boxes : Vector (VaidyaBox ℝ n d) (2 * n))
    (hc_nd : cands.Nodup) (hnot : ∀ b' ∈ cands, i ∉ (vget boxes b').attractors) :
    let out := (processNewSingletonM distM muR i cands est boxes).eval (RealOp.honest inp)
    (∀ j, j ≠ i → vget out.1 j = vget est j) ∧
    vget out.1 i ≤ vget est i ∧
    (vget out.1 i = vget est i ∨ ∃ b' ∈ cands, vget out.1 i = distF i (vget boxes b').rep) ∧
    (∀ b' ∈ cands, vget out.1 i ≤ distF i (vget boxes b').rep ∧
      (2 ≤ (vget boxes b').cnt →
        vget out.1 i < distF i (vget boxes b').rep - muR * (vget boxes b').dmax ∨
        i ∈ (vget out.2 b').attractors)) ∧
    (∀ b', b' ∉ cands → vget out.2 b' = vget boxes b') ∧
    (∀ b', (vget out.2 b').active = (vget boxes b').active ∧
      (vget out.2 b').cnt = (vget boxes b').cnt ∧
      (vget out.2 b').rep = (vget boxes b').rep ∧
      (vget out.2 b').heads = (vget boxes b').heads ∧
      (vget out.2 b').tails = (vget boxes b').tails ∧
      (vget out.2 b').lo = (vget boxes b').lo ∧
      (vget out.2 b').hi = (vget boxes b').hi ∧
      (vget out.2 b').ulo = (vget boxes b').ulo ∧
      (vget out.2 b').uhi = (vget boxes b').uhi ∧
      (vget out.2 b').dmax = (vget boxes b').dmax ∧
      (vget out.2 b').longAxis = (vget boxes b').longAxis ∧
      (vget out.2 b').near = (vget boxes b').near) ∧
    (∀ b' ∈ cands, (vget boxes b').attractors.Nodup → (vget out.2 b').attractors.Nodup) ∧
    (∀ b' x, x ∈ (vget out.2 b').attractors →
      x ∈ (vget boxes b').attractors ∨
      (b' ∈ cands ∧ x = i ∧ 2 ≤ (vget boxes b').cnt ∧
        vget out.1 i ≤ distF i (vget boxes b').rep)) ∧
    (∀ b' x, x ∈ (vget boxes b').attractors → x ∈ (vget out.2 b').attractors) ∧
    (∑ b' : Fin (2 * n), (vget out.2 b').attractors.length) ≤
      (∑ b' : Fin (2 * n), (vget boxes b').attractors.length) + cands.length ∧
    (processNewSingletonM distM muR i cands est boxes).countQueries (RealOp.honest inp) ≤
      cands.length * (Bd + 5) := by
  classical
  induction cands generalizing est boxes with
  | nil =>
    simp [processNewSingletonM]
  | cons b' rest ih =>
    obtain ⟨hb'_not, hrest_nd⟩ := List.nodup_cons.mp hc_nd
    set bx := vget boxes b'
    set e' := min (vget est i) (distF i bx.rep)
    set est1 := vset est i e'
    set keep : Bool := decide (2 ≤ bx.cnt ∧ distF i bx.rep - muR * bx.dmax ≤ e')
    set boxes1 := if keep then vset boxes b' { bx with attractors := i :: bx.attractors } else boxes
    have hboxes1_ne : ∀ c, c ≠ b' → vget boxes1 c = vget boxes c := fun c hc ↦ by
      dsimp only [boxes1]; split_ifs
      · exact vget_vset_ne _ _ hc.symm
      · rfl
    have hnot_rest : ∀ c ∈ rest, i ∉ (vget boxes1 c).attractors := fun c hc ↦ by
      have hcb : c ≠ b' := fun h ↦ hb'_not (h ▸ hc)
      rw [hboxes1_ne c hcb]; exact hnot c (List.mem_cons_of_mem _ hc)
    obtain ⟨hr_ot, hr_le, hr_val, hr_cand, hr_box_ot, hr_flds, hr_nd, hr_mem, hr_mono, hr_sum,
      hr_cost⟩ := ih est1 boxes1 hrest_nd hnot_rest
    have hev_b1 : (maybePushAttrM (Q := Q) muR (distF i bx.rep) e' i b' boxes).eval
        (RealOp.honest inp) = boxes1 := by
      rw [eval_maybePushAttrM]; simp [bx, boxes1, keep]
    have hev : (processNewSingletonM distM muR i (b' :: rest) est boxes).eval (RealOp.honest inp) =
        (processNewSingletonM distM muR i rest est1 boxes1).eval (RealOp.honest inp) := by
      simp [processNewSingletonM, bx, hd_ev, e', est1, hev_b1]
    have hcost_step : (processNewSingletonM distM muR i (b' :: rest) est boxes).countQueries
        (RealOp.honest inp) ≤ (Bd + 5) +
        (processNewSingletonM distM muR i rest est1 boxes1).countQueries (RealOp.honest inp) := by
      simp only [processNewSingletonM, FreeM.countQueries_bind, cost_rStep, hd_ev, cost_rMin,
        eval_rMin]
      have hcb1 := cost_maybePushAttrM (Q := Q) inp muR (distF i bx.rep) e' i b' boxes
      have hbd := hdB i bx.rep
      change 1 + ((distM i bx.rep).countQueries (RealOp.honest inp) + (1 +
        ((maybePushAttrM (Q := Q) muR (distF i bx.rep) e' i b' boxes).countQueries
          (RealOp.honest inp) +
        (processNewSingletonM distM muR i rest est1
          ((maybePushAttrM (Q := Q) muR (distF i bx.rep) e' i b' boxes).eval
            (RealOp.honest inp))).countQueries (RealOp.honest inp)))) ≤ _
      rw [hev_b1]
      omega
    have hsum_b1 : (∑ c : Fin (2 * n), (vget boxes1 c).attractors.length) ≤
        (∑ c : Fin (2 * n), (vget boxes c).attractors.length) + 1 := by
      dsimp only [boxes1]; split_ifs
      · have h1 : ∀ c : Fin (2 * n),
            (vget (vset boxes b' { bx with attractors := i :: bx.attractors }) c).attractors.length
            = (vget boxes c).attractors.length + if c = b' then 1 else 0 := by
          intro c
          by_cases hcb : c = b'
          · subst hcb; simp [vget_vset_self, bx]
          · simp [vget_vset_ne _ _ (Ne.symm hcb), hcb]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      · omega
    have hout_le_e' : vget ((processNewSingletonM distM muR i rest est1 boxes1).eval
        (RealOp.honest inp)).1 i ≤ e' := by
      simpa [est1, vget_vset_self] using hr_le
    dsimp only
    rw [hev]
    refine ⟨fun j hj ↦ ?_, hout_le_e'.trans (min_le_left _ _), ?_, fun c hc ↦ ?_, fun c hc ↦ ?_,
      fun c ↦ ?_, fun c hc hnd ↦ ?_, fun c x hx ↦ ?_, fun c x hx ↦ ?_, ?_, ?_⟩
    · rw [hr_ot j hj, vget_vset_ne _ _ hj.symm]
    · rcases hr_val with heq | ⟨c, hc, heq⟩
      · rw [vget_vset_self] at heq
        rcases min_choice (vget est i) (distF i bx.rep) with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨b', List.mem_cons_self, heq.trans hm⟩
      · have hcb : c ≠ b' := fun h ↦ hb'_not (h ▸ hc)
        rw [hboxes1_ne c hcb] at heq
        exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, heq⟩
    · rcases List.mem_cons.mp hc with hcb | hc'
      · rw [hcb]
        refine ⟨hout_le_e'.trans (min_le_right _ _), fun h2 ↦ ?_⟩
        by_cases hlb : distF i bx.rep - muR * bx.dmax ≤ e'
        · right
          rw [hr_box_ot b' hb'_not]
          have hk : keep = true := decide_eq_true ⟨h2, hlb⟩
          simp [boxes1, hk, vget_vset_self]
        · left; linarith
      · have hcb : c ≠ b' := fun h ↦ hb'_not (h ▸ hc')
        have hrc := hr_cand c hc'
        rwa [hboxes1_ne c hcb] at hrc
    · rw [hr_box_ot c (fun h ↦ hc (List.mem_cons_of_mem _ h)),
        hboxes1_ne c (fun h ↦ hc (h ▸ List.mem_cons_self))]
    · have hf := hr_flds c
      by_cases hcb : c = b'
      · rw [hcb] at hf ⊢
        have h1 : (vget boxes1 b').active = bx.active ∧ (vget boxes1 b').cnt = bx.cnt ∧
            (vget boxes1 b').rep = bx.rep ∧ (vget boxes1 b').heads = bx.heads ∧
            (vget boxes1 b').tails = bx.tails ∧ (vget boxes1 b').lo = bx.lo ∧
            (vget boxes1 b').hi = bx.hi ∧ (vget boxes1 b').ulo = bx.ulo ∧
            (vget boxes1 b').uhi = bx.uhi ∧ (vget boxes1 b').dmax = bx.dmax ∧
            (vget boxes1 b').longAxis = bx.longAxis ∧ (vget boxes1 b').near = bx.near := by
          dsimp only [boxes1]; split_ifs <;> simp [vget_vset_self, bx]
        exact ⟨hf.1.trans h1.1, hf.2.1.trans h1.2.1, hf.2.2.1.trans h1.2.2.1,
          hf.2.2.2.1.trans h1.2.2.2.1, hf.2.2.2.2.1.trans h1.2.2.2.2.1,
          hf.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, hf.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2⟩
      · rwa [hboxes1_ne c hcb] at hf
    · rcases List.mem_cons.mp hc with hcb | hc'
      · rw [hcb] at hnd ⊢
        rw [hr_box_ot b' hb'_not]
        dsimp only [boxes1]; split_ifs
        · rw [vget_vset_self]
          exact List.nodup_cons.mpr ⟨hnot b' List.mem_cons_self, hnd⟩
        · exact hnd
      · have hcb : c ≠ b' := fun h ↦ hb'_not (h ▸ hc')
        exact hr_nd c hc' (by rwa [hboxes1_ne c hcb])
    · rcases hr_mem c x hx with hx1 | ⟨hc', rfl, h2c, hle⟩
      · by_cases hcb : c = b'
        · rw [hcb] at hx1 ⊢
          dsimp only [boxes1] at hx1
          split_ifs at hx1 with hk
          · rw [vget_vset_self] at hx1
            rcases List.mem_cons.mp hx1 with rfl | hx0
            · have hk' := decide_eq_true_eq.mp hk
              exact Or.inr ⟨List.mem_cons_self, rfl, hk'.1, hout_le_e'.trans (min_le_right _ _)⟩
            · exact Or.inl hx0
          · exact Or.inl hx1
        · rw [hboxes1_ne c hcb] at hx1; exact Or.inl hx1
      · have hcb : c ≠ b' := fun h ↦ hb'_not (h ▸ hc')
        rw [hboxes1_ne c hcb] at h2c hle
        exact Or.inr ⟨List.mem_cons_of_mem _ hc', rfl, h2c, hle⟩
    · apply hr_mono
      by_cases hcb : c = b'
      · rw [hcb] at hx ⊢
        dsimp only [boxes1]; split_ifs
        · rw [vget_vset_self]; exact List.mem_cons_of_mem _ hx
        · exact hx
      · rw [hboxes1_ne c hcb]; exact hx
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons, Nat.add_mul, one_mul]; omega

/-- Initialize `est[i] := distM i ((i + 1) mod n)` for every `i : Fin n` (`2 ≤ n`). -/
def initEstM {R Q : Type} {n : ℕ} (hn : 2 ≤ n) (z0 : R)
    (distM : Fin n → Fin n → RealM R Q R) : RealM R Q (Vector R n) :=
  forFinM n (Vector.replicate n z0) fun i est ↦ do
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let d ← distM i j
    pure (vset est i d)

theorem initEstM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n Bd : ℕ} (hn : 2 ≤ n)
    {distF : Fin n → Fin n → ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = distF u v)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd) :
    let out := (initEstM hn (0 : ℝ) distM).eval (RealOp.honest inp)
    (∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ distF i k = vget out i) ∧
    (initEstM hn (0 : ℝ) distM).countQueries (RealOp.honest inp) ≤ n * (Bd + 1) := by
  let step : Fin n → Vector ℝ n → RealM ℝ Q (Vector ℝ n) := fun i est ↦ do
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let d ← distM i j
    pure (vset est i d)
  have hloop : ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), i.val < k →
      vget ((forFinAux n step k hk (Vector.replicate n 0)).eval (RealOp.honest inp)) i =
        distF i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [eval_forFinAux_succ]
      simp only [step, FreeM.eval_bind, hd_ev, FreeM.eval_pure]
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp [vget_vset_self]
      · have hi_lt : i.val < k := by
          have : i.val ≠ k := fun h ↦ hik (Fin.ext h)
          omega
        rw [vget_vset_ne _ _ (Ne.symm hik)]
        exact ih (Nat.le_of_succ_le hk) i hi_lt
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine ⟨⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hi := i.isLt
      by_cases hlast : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have heq' : i.val + 1 = n := by omega
        rw [heq', Nat.mod_self] at hval; omega
    · unfold initEstM
      change _ = vget ((forFinM n (Vector.replicate n 0) step).eval (RealOp.honest inp)) i
      rw [eval_forFinM, hloop n le_rfl i i.isLt]
  · unfold initEstM
    exact cost_forFinM_le (Q := Q) inp (B := Bd) fun i _ ↦ by
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      exact hdB i _

/-- Build initial `d`-axis sorted DLLs over `List.finRange n` in `O(d · n log n)` queries. -/
def initAxesM {R Q : Type} {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R) :
    RealM R Q (Vector (AxisDLL n) d × Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) :=
  forFinM d
    (Vector.replicate d (AxisDLL.empty n), Vector.replicate d none, Vector.replicate d none)
    fun a st ↦ do
      let res ← sortAndLinkAxisM (fun x ↦ coordM x a) (List.finRange n) (vget st.1 a)
      pure (vset st.1 a res.1, vset st.2.1 a res.2.1, vset st.2.2 a res.2.2)

theorem initAxesM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc : ℕ}
    {coords : Fin n → Fin d → ℝ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = coords v a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc) :
    let out := (initAxesM coordM).eval (RealOp.honest inp)
    (∀ a : Fin d, ∃ L : List (Fin n), L.Perm (List.finRange n) ∧
      (L.Pairwise fun u v ↦ coords u a ≤ coords v a) ∧
      (vget out.1 a).Represents (vget out.2.1 a) (vget out.2.2 a) L) ∧
    (initAxesM coordM).countQueries (RealOp.honest inp) ≤
      d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 1) := by
  let step : Fin d →
      (Vector (AxisDLL n) d × Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) →
      RealM ℝ Q (Vector (AxisDLL n) d × Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) :=
    fun a st ↦ do
      let res ← sortAndLinkAxisM (fun x ↦ coordM x a) (List.finRange n) (vget st.1 a)
      pure (vset st.1 a res.1, vset st.2.1 a res.2.1, vset st.2.2 a res.2.2)
  let init : Vector (AxisDLL n) d × Vector (Option (Fin n)) d × Vector (Option (Fin n)) d :=
    (Vector.replicate d (AxisDLL.empty n), Vector.replicate d none, Vector.replicate d none)
  have hloop : ∀ (k : ℕ) (hk : k ≤ d) (a : Fin d), a.val < k →
      ∃ L : List (Fin n), L.Perm (List.finRange n) ∧
        (L.Pairwise fun u v ↦ coords u a ≤ coords v a) ∧
        (vget ((forFinAux d step k hk init).eval (RealOp.honest inp)).1 a).Represents
          (vget ((forFinAux d step k hk init).eval (RealOp.honest inp)).2.1 a)
          (vget ((forFinAux d step k hk init).eval (RealOp.honest inp)).2.2 a) L := by
    intro k hk
    induction k with
    | zero => intro a ha; omega
    | succ k ih =>
      intro a ha
      rw [eval_forFinAux_succ]
      simp only [step, FreeM.eval_bind, FreeM.eval_pure]
      by_cases hak : a = ⟨k, hk⟩
      · subst hak
        simp only [vget_vset_self]
        exact (sortAndLinkAxisM_spec_and_cost inp (f := fun x ↦ coords x ⟨k, hk⟩)
          (fun x ↦ hc_ev x ⟨k, hk⟩) (fun x ↦ hcB x ⟨k, hk⟩) (List.nodup_finRange n) _).1
      · have ha_lt : a.val < k := by
          have : a.val ≠ k := fun h ↦ hak (Fin.ext h)
          omega
        simp only [vget_vset_ne _ _ (Ne.symm hak)]
        exact ih (Nat.le_of_succ_le hk) a ha_lt
  refine ⟨fun a ↦ ?_, ?_⟩
  · unfold initAxesM
    change ∃ L, L.Perm (List.finRange n) ∧ (L.Pairwise fun u v ↦ coords u a ≤ coords v a) ∧
      (vget ((forFinM d init step).eval (RealOp.honest inp)).1 a).Represents _ _ L
    rw [eval_forFinM]
    exact hloop d le_rfl a a.isLt
  · unfold initAxesM
    have h1 := cost_forFinM_le (Q := Q) inp (n := d) (init := init) (f := step)
      (B := n * (Bc + 3 + 2 * Nat.clog 2 n)) (fun a st ↦ by
        simp only [step, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
        have hc := (sortAndLinkAxisM_spec_and_cost inp (f := fun x ↦ coords x a)
          (fun x ↦ hc_ev x a) (fun x ↦ hcB x a) (List.nodup_finRange n) (vget st.1 a)).2.2
        simpa [List.length_finRange] using hc)
    exact h1

end AttractorAndInitOps

end Papers.arxiv_1607_02184
