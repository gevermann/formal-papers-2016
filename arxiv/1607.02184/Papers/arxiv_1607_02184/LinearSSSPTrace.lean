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

public import Papers.arxiv_1607_02184.LinearSSSPExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HKRS Execution Trace (`Level0Event`, `EventChain`, `HKRSCall`) & Cost Telescope

Defines the structured execution trace `HKRSCall` and flat level-0 event chain `EventChain` for
`extractRegionM`, proves the gap-witness lemma `EventChain.exists_settled_tail_of_minIn_drop`,
the exact cost telescope `HKRSCall.Valid.cost_telescope`, and `extractRegionM_exists_call`.

## Main definitions

* `StateDAEq`, `Level0Event`, `EventChain`, `TailIn`: level-0 event trace and boundary tails.
* `HKRSCall`, `HKRSCall.callsAtLevel`, `HKRSCall.CallListChain`, `HKRSCall.Valid`: recursive
  execution tree and level-wise call-list decomposition.

## Main results

* `EventChain.exists_settled_tail_of_minIn_drop`: outside-region gap witness for `MinIn` drops.
* `HKRSCall.Valid.callsAtLevel_chain`: level-wise validity, active start, and `CallListChain`.
* `HKRSCall.Valid.cost_telescope`: exact level-by-level heap + vertex query cost decomposition.
* `extractRegionM_exists_call`: every `extractRegionM` run realizes a valid `HKRSCall` tree.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Execution Trace (`Level0Event`, `EventChain`, `HKRSCall`) -/

section ExecutionTrace

/-- Agreement of two `HKRSState`s on `dist` and `active` vectors (invariant under `setHeap`). -/
@[expose] def StateDAEq {N : ℕ} {H : RegionHierarchy N} (s1 s2 : HKRSState ℝ N H) : Prop :=
  s1.dist = s2.dist ∧ s1.active = s2.active

theorem StateDAEq.refl {N : ℕ} {H : RegionHierarchy N} (s : HKRSState ℝ N H) :
    StateDAEq s s := ⟨rfl, rfl⟩

theorem StateDAEq.symm {N : ℕ} {H : RegionHierarchy N} {s1 s2 : HKRSState ℝ N H}
    (h : StateDAEq s1 s2) : StateDAEq s2 s1 := ⟨h.1.symm, h.2.symm⟩

theorem StateDAEq.trans {N : ℕ} {H : RegionHierarchy N} {s1 s2 s3 : HKRSState ℝ N H}
    (h12 : StateDAEq s1 s2) (h23 : StateDAEq s2 s3) : StateDAEq s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

theorem stateDAEq_setHeap {N : ℕ} {H : RegionHierarchy N} (st : HKRSState ℝ N H)
    (lvl : Fin H.K) (reg : Fin (H.numRegions lvl.succ))
    (hNew : IdxMinHeap ℝ (vget (H.childCap lvl) reg)) :
    StateDAEq (st.setHeap lvl reg hNew) st :=
  ⟨HKRSState.dist_setHeap .., HKRSState.active_setHeap ..⟩

/-- Single level-0 `processVertexM` event in the flattened execution trace. -/
structure Level0Event {N : ℕ} (H : RegionHierarchy N) where
  /-- Extracted level-0 vertex processed in this event. -/
  vertex : Fin N
  /-- HKRS state immediately before processing `vertex`. -/
  stBefore : HKRSState ℝ N H
  /-- HKRS state immediately after processing `vertex`. -/
  stAfter : HKRSState ℝ N H

/-- Validity of a level-0 vertex-processing event. -/
structure Level0Event.Valid {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) (e : Level0Event H) : Prop where
  dvBefore : DistValid g isSource e.stBefore.dist e.stBefore.pred e.stBefore.active
  dvAfter : DistValid g isSource e.stAfter.dist e.stAfter.pred e.stAfter.active
  actBefore : vget e.stBefore.active e.vertex = true
  actAfter : vget e.stAfter.active e.vertex = false
  distSelf : vget e.stAfter.dist e.vertex = vget e.stBefore.dist e.vertex
  stepProps : ExtractStepProps H hN0 0 (Nat.zero_le _) (Fin.cast hN0.symm e.vertex)
    e.stBefore e.stAfter
  edgeWitness : ∀ y, vget e.stAfter.dist y ≠ vget e.stBefore.dist y →
    ∃ dv wt, vget e.stBefore.dist e.vertex = some dv ∧ g.HasEdge e.vertex y wt ∧
      vget e.stAfter.dist y = some (dv + wt) ∧
      optToEReal (vget e.stAfter.dist y) < optToEReal (vget e.stBefore.dist y)

/-- Contiguous chain of valid level-0 events connecting `sStart` to `sEnd` (up to `StateDAEq`). -/
@[expose] def EventChain {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) :
    List (Level0Event H) → HKRSState ℝ N H → HKRSState ℝ N H → Prop
  | [], sStart, sEnd => StateDAEq sStart sEnd
  | e :: rest, sStart, sEnd =>
    e.Valid g isSource H hN0 ∧ StateDAEq sStart e.stBefore ∧
      EventChain g isSource H hN0 rest e.stAfter sEnd

theorem EventChain.congr {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N} {evts : List (Level0Event H)}
    {s1 s1' s2 s2' : HKRSState ℝ N H}
    (h1 : StateDAEq s1 s1') (h2 : StateDAEq s2 s2')
    (hc : EventChain g isSource H hN0 evts s1 s2) :
    EventChain g isSource H hN0 evts s1' s2' := by
  cases evts with
  | nil => exact (h1.symm.trans hc).trans h2
  | cons e rest =>
    rcases hc with ⟨hv, hs, hr⟩
    refine ⟨hv, h1.symm.trans hs, ?_⟩
    clear h1 hs hv
    induction rest generalizing e with
    | nil => exact hr.trans h2
    | cons e2 rest2 ih =>
      rcases hr with ⟨hv2, hs2, hr2⟩
      exact ⟨hv2, hs2, ih e2 hr2⟩

theorem EventChain.append {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {l1 l2 : List (Level0Event H)} {s0 s1 s2 : HKRSState ℝ N H}
    (h1 : EventChain g isSource H hN0 l1 s0 s1)
    (h2 : EventChain g isSource H hN0 l2 s1 s2) :
    EventChain g isSource H hN0 (l1 ++ l2) s0 s2 := by
  induction l1 generalizing s0 with
  | nil => exact h2.congr h1.symm (StateDAEq.refl s2)
  | cons e rest ih =>
    rcases h1 with ⟨hv, hs, hr⟩
    exact ⟨hv, hs, ih hr⟩

theorem EventChain.dist_mono {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {evts : List (Level0Event H)} {sStart sEnd : HKRSState ℝ N H}
    (hc : EventChain g isSource H hN0 evts sStart sEnd) (x : Fin N) :
    optToEReal (vget sEnd.dist x) ≤ optToEReal (vget sStart.dist x) := by
  induction evts generalizing sStart with
  | nil => rw [hc.1]
  | cons e rest ih =>
    rcases hc with ⟨hv, hs, hr⟩
    exact (ih hr).trans ((hv.stepProps.dist_mono x).trans (by rw [hs.1]))

theorem EventChain.reactivate_strict {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {evts : List (Level0Event H)} {sStart sEnd : HKRSState ℝ N H}
    (hc : EventChain g isSource H hN0 evts sStart sEnd) (x : Fin N)
    (hfa : vget sStart.active x = false) (hta : vget sEnd.active x = true) :
    optToEReal (vget sEnd.dist x) < optToEReal (vget sStart.dist x) := by
  induction evts generalizing sStart with
  | nil => rw [hc.2] at hfa; rw [hfa] at hta; cases hta
  | cons e rest ih =>
    rcases hc with ⟨hv, hs, hr⟩
    rw [hs.2] at hfa
    rw [hs.1]
    cases ha1 : vget e.stAfter.active x with
    | true => exact lt_of_le_of_lt (hr.dist_mono x) (hv.stepProps.reactivate_strict x hfa ha1)
    | false => exact lt_of_lt_of_le (ih hr ha1) (hv.stepProps.dist_mono x)

theorem EventChain.settled_preserved {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {evts : List (Level0Event H)} {sStart sEnd : HKRSState ℝ N H}
    (hc : EventChain g isSource H hN0 evts sStart sEnd)
    (hdvEnd : DistValid g isSource sEnd.dist sEnd.pred sEnd.active)
    {x : Fin N} (hs : Settled g isSource sStart x) : Settled g isSource sEnd x :=
  _root_.Papers.arxiv_1607_02184.settled_preserved hdvEnd hc.dist_mono hc.reactivate_strict hs

/-- If `dist y` strictly changes across an `EventChain`, there exists a LAST event `e` in the
chain modifying `dist y`, with `e.stAfter.dist y = sEnd.dist y` and `e.stBefore` / `e.stAfter`
linked by sub-chains to `sStart` and `sEnd`. -/
theorem EventChain.exists_last_dist_change {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N}
    {evts : List (Level0Event H)} {sStart sEnd : HKRSState ℝ N H}
    (hc : EventChain g isSource H hN0 evts sStart sEnd) {y : Fin N}
    (hne : vget sEnd.dist y ≠ vget sStart.dist y) :
    ∃ (pre suf : List (Level0Event H)) (e : Level0Event H),
      evts = pre ++ e :: suf ∧
      e.Valid g isSource H hN0 ∧
      EventChain g isSource H hN0 pre sStart e.stBefore ∧
      EventChain g isSource H hN0 suf e.stAfter sEnd ∧
      vget e.stAfter.dist y ≠ vget e.stBefore.dist y ∧
      vget e.stAfter.dist y = vget sEnd.dist y := by
  induction evts generalizing sStart with
  | nil => exact absurd hc.1.symm (fun h ↦ hne (congrArg (fun v ↦ vget v y) h))
  | cons e rest ih =>
    rcases hc with ⟨hv, hs, hr⟩
    by_cases hrest : vget sEnd.dist y ≠ vget e.stAfter.dist y
    · obtain ⟨pre, suf, e', heq, hv', hpre, hsuf, hchg, hend⟩ := ih hr hrest
      exact ⟨e :: pre, suf, e', by rw [heq]; rfl, hv', ⟨hv, hs, hpre⟩, hsuf, hchg, hend⟩
    · push Not at hrest
      have hchg : vget e.stAfter.dist y ≠ vget e.stBefore.dist y := by
        rw [← hrest, ← hs.1]; exact hne
      exact ⟨[], rest, e, rfl, hv, hs, hr, hchg, hrest.symm⟩

/-- Incoming boundary tails of region `(m, R)` in digraph `g`. -/
noncomputable def TailIn {N : ℕ} (g : AdjDigraph ℝ N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (m : ℕ) (hm : m ≤ H.K)
    (R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x : Fin N ↦
    H.anc hN0 m hm x ≠ R ∧ ∃ y wt, H.anc hN0 m hm y = R ∧ g.HasEdge x y wt

theorem mem_tailIn_iff {N : ℕ} {g : AdjDigraph ℝ N} {H : RegionHierarchy N}
    {hN0 : H.numRegions 0 = N} {m : ℕ} {hm : m ≤ H.K}
    {R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)} {x : Fin N} :
    x ∈ TailIn g H hN0 m hm R ↔
      H.anc hN0 m hm x ≠ R ∧ ∃ y wt, H.anc hN0 m hm y = R ∧ g.HasEdge x y wt := by
  classical
  simp [TailIn]

/-- Gap Witness Lemma: across any `EventChain` with no vertex processed inside `R`, if `MinIn(R)`
strictly drops and `MinIn(R, sEnd) ≤ TrueBdyMin(R, sEnd)`, then some `x ∈ TailIn(m, R)` transitions
from `Unsettled` at `sStart` to `Settled` at `sEnd`. -/
theorem EventChain.exists_settled_tail_of_minIn_drop {N : ℕ} {g : AdjDigraph ℝ N}
    (hg : g.NonnegWeights) {isSource : Vector Bool N} {H : RegionHierarchy N}
    {hN0 : H.numRegions 0 = N} {m : ℕ} {hm : m ≤ H.K}
    {R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {evts : List (Level0Event H)} {sStart sEnd : HKRSState ℝ N H}
    (hc : EventChain g isSource H hN0 evts sStart sEnd)
    (hdvEnd : DistValid g isSource sEnd.dist sEnd.pred sEnd.active)
    (hout : ∀ e ∈ evts, H.anc hN0 m hm e.vertex ≠ R)
    (hdrop : MinIn H hN0 m hm R sEnd < MinIn H hN0 m hm R sStart)
    (hgood : MinIn H hN0 m hm R sEnd ≤ TrueBdyMin g isSource H hN0 m hm R sEnd) :
    ∃ x ∈ TailIn g H hN0 m hm R,
      Unsettled g isSource sStart x ∧ Settled g isSource sEnd x := by
  classical
  have hexEnd : ∃ y : Fin N, H.anc hN0 m hm y = R ∧ vget sEnd.active y = true := by
    by_contra hno
    push Not at hno
    have htop : MinIn H hN0 m hm R sEnd = ⊤ := by
      apply le_antisymm le_top
      apply le_minIn
      intro y hyR hya
      exact False.elim (hno y hyR hya)
    rw [htop] at hdrop
    exact not_top_lt hdrop
  obtain ⟨y, hyR, hya, hymin⟩ := exists_minIn_attained hexEnd
  have hyexact : optToEReal (vget sEnd.dist y) = trueDist g isSource y :=
    exact_of_minIn_le_trueBdyMin hg hdvEnd hyR hya hymin hgood
  have hylt : optToEReal (vget sEnd.dist y) < optToEReal (vget sStart.dist y) := by
    cases ha0 : vget sStart.active y with
    | true =>
      rw [hymin]
      exact lt_of_lt_of_le hdrop (minIn_le hyR ha0)
    | false => exact hc.reactivate_strict y ha0 hya
  have hyne : vget sEnd.dist y ≠ vget sStart.dist y := fun heq ↦ by
    rw [heq] at hylt; exact lt_irrefl _ hylt
  obtain ⟨pre, suf, e, heq_evts, hv, hpre, hsuf, hchg, hend⟩ := hc.exists_last_dist_change hyne
  obtain ⟨dv, wt, hdistX, heXY, hdistY', _⟩ := hv.edgeWitness y hchg
  have hxneR : H.anc hN0 m hm e.vertex ≠ R :=
    hout e (by rw [heq_evts]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hxTail : e.vertex ∈ TailIn g H hN0 m hm R := by
    simp only [TailIn, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxneR, y, wt, hyR, heXY⟩
  -- Deduce `optToEReal (vget e.stBefore.dist e.vertex) = trueDist e.vertex`.
  have htrueY_eq : trueDist g isSource y = ((dv + wt : ℝ) : EReal) := by
    rw [← hyexact, ← hend, hdistY', optToEReal_some]
  have htri := digraphDist_le_add (g := g) (sources := maskSources isSource) heXY
  have hgeX := hv.dvBefore.dist_ge_true e.vertex
  rw [hdistX, optToEReal_some] at hgeX
  have hadd_eq : trueDist g isSource e.vertex + (wt : EReal) = (dv : EReal) + (wt : EReal) := by
    apply le_antisymm (add_le_add hgeX le_rfl)
    rw [← EReal.coe_add, ← htrueY_eq]; exact htri
  have hxexact : optToEReal (vget e.stBefore.dist e.vertex) = trueDist g isSource e.vertex := by
    rw [hdistX, optToEReal_some]
    cases htu : trueDist g isSource e.vertex with
    | bot =>
      have hnn := digraphDist_nonneg hg (maskSources isSource) e.vertex
      change (0 : EReal) ≤ trueDist g isSource e.vertex at hnn
      rw [htu] at hnn
      exact False.elim (not_lt_of_ge hnn (EReal.bot_lt_coe 0))
    | top =>
      change trueDist g isSource e.vertex ≤ (dv : EReal) at hgeX
      rw [htu] at hgeX
      exact False.elim (not_lt_of_ge hgeX (EReal.coe_lt_top dv))
    | coe du =>
      rw [htu, ← EReal.coe_add, ← EReal.coe_add] at hadd_eq
      have : du + wt = dv + wt := EReal.coe_eq_coe_iff.mp hadd_eq
      exact_mod_cast (show dv = du by linarith)
  have hx_unsettled_before : Unsettled g isSource e.stBefore e.vertex := fun ⟨_, hfa⟩ ↦ by
    rw [hv.actBefore] at hfa; cases hfa
  have hx_unsettled_start : Unsettled g isSource sStart e.vertex := fun hs0 ↦
    hx_unsettled_before (hpre.settled_preserved hv.dvBefore hs0)
  have hx_settled_after : Settled g isSource e.stAfter e.vertex :=
    ⟨by rw [hv.distSelf]; exact hxexact, hv.actAfter⟩
  have hx_settled_end : Settled g isSource sEnd e.vertex :=
    hsuf.settled_preserved hdvEnd hx_settled_after
  exact ⟨e.vertex, hxTail, hx_unsettled_start, hx_settled_end⟩

/-- Raw payload of one `extractRegionM` execution call at level `m` with child type `Child`. -/
structure HKRSCallNode {N : ℕ} (H : RegionHierarchy N) (m : ℕ) (hm : m ≤ H.K)
    (Child : Type) where
  /-- Region extracted by this call. -/
  reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)
  /-- HKRS state at call entry. -/
  stStart : HKRSState ℝ N H
  /-- HKRS state at call exit. -/
  stEnd : HKRSState ℝ N H
  /-- Real-RAM query count spent during this call. -/
  cost : ℕ
  /-- Child recursive calls invoked by this call. -/
  children : List Child

/-- Recursive execution tree of `extractRegionM` at level `m ≤ H.K`, defined by structural
recursion on `m`. -/
@[expose] def HKRSCall {N : ℕ} (H : RegionHierarchy N) : (m : ℕ) → (hm : m ≤ H.K) → Type
  | 0, hm => HKRSCallNode H 0 hm PEmpty
  | m + 1, hm => HKRSCallNode H (m + 1) hm (HKRSCall H m (Nat.le_of_succ_le hm))

namespace HKRSCall

/-- Construct a level-0 leaf call record. -/
@[expose] def leaf {N : ℕ} {H : RegionHierarchy N} (hm : 0 ≤ H.K)
    (reg : Fin (H.numRegions ⟨0, Nat.lt_succ_of_le hm⟩))
    (stStart stEnd : HKRSState ℝ N H) (cost : ℕ) : HKRSCall H 0 hm :=
  ⟨reg, stStart, stEnd, cost, []⟩

/-- Construct a level-`(m + 1)` internal call record. -/
@[expose] def node {N : ℕ} {H : RegionHierarchy N} (m : ℕ) (hm : m + 1 ≤ H.K)
    (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩))
    (stStart stEnd : HKRSState ℝ N H) (cost : ℕ)
    (children : List (HKRSCall H m (Nat.le_of_succ_le hm))) : HKRSCall H (m + 1) hm :=
  ⟨reg, stStart, stEnd, cost, children⟩

/-- Extracted region of a call node. -/
@[expose] def reg {N : ℕ} {H : RegionHierarchy N} :
    {m : ℕ} → {hm : m ≤ H.K} → HKRSCall H m hm → Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, _, c => HKRSCallNode.reg c
  | _ + 1, _, c => HKRSCallNode.reg c

/-- Entry state of a call node. -/
@[expose] def stStart {N : ℕ} {H : RegionHierarchy N} :
    {m : ℕ} → {hm : m ≤ H.K} → HKRSCall H m hm → HKRSState ℝ N H
  | 0, _, c => HKRSCallNode.stStart c
  | _ + 1, _, c => HKRSCallNode.stStart c

/-- Exit state of a call node. -/
@[expose] def stEnd {N : ℕ} {H : RegionHierarchy N} :
    {m : ℕ} → {hm : m ≤ H.K} → HKRSCall H m hm → HKRSState ℝ N H
  | 0, _, c => HKRSCallNode.stEnd c
  | _ + 1, _, c => HKRSCallNode.stEnd c

/-- Query cost of a call node. -/
@[expose] def cost {N : ℕ} {H : RegionHierarchy N} :
    {m : ℕ} → {hm : m ≤ H.K} → HKRSCall H m hm → ℕ
  | 0, _, c => HKRSCallNode.cost c
  | _ + 1, _, c => HKRSCallNode.cost c

/-- Child call list of an internal call node. -/
@[expose] def children {N : ℕ} {H : RegionHierarchy N} {m : ℕ} {hm : m + 1 ≤ H.K}
    (c : HKRSCall H (m + 1) hm) : List (HKRSCall H m (Nat.le_of_succ_le hm)) :=
  HKRSCallNode.children c

theorem reg_mk_zero {N : ℕ} {H : RegionHierarchy N} {hm : 0 ≤ H.K}
    (r : Fin (H.numRegions ⟨0, Nat.lt_succ_of_le hm⟩)) (sA sB : HKRSState ℝ N H) (co : ℕ)
    (ch : List PEmpty) :
    HKRSCall.reg (H := H) (m := 0) (hm := hm) ⟨r, sA, sB, co, ch⟩ = r := by rfl

theorem stStart_mk_zero {N : ℕ} {H : RegionHierarchy N} {hm : 0 ≤ H.K}
    (r : Fin (H.numRegions ⟨0, Nat.lt_succ_of_le hm⟩)) (sA sB : HKRSState ℝ N H) (co : ℕ)
    (ch : List PEmpty) :
    HKRSCall.stStart (H := H) (m := 0) (hm := hm) ⟨r, sA, sB, co, ch⟩ = sA := by rfl

theorem stEnd_mk_zero {N : ℕ} {H : RegionHierarchy N} {hm : 0 ≤ H.K}
    (r : Fin (H.numRegions ⟨0, Nat.lt_succ_of_le hm⟩)) (sA sB : HKRSState ℝ N H) (co : ℕ)
    (ch : List PEmpty) :
    HKRSCall.stEnd (H := H) (m := 0) (hm := hm) ⟨r, sA, sB, co, ch⟩ = sB := by rfl

/-- Flattened list of level-0 events performed inside call `c`. -/
@[expose] def events {N : ℕ} {H : RegionHierarchy N} (hN0 : H.numRegions 0 = N) :
    {m : ℕ} → {hm : m ≤ H.K} → HKRSCall H m hm → List (Level0Event H)
  | 0, _, c => [⟨Fin.cast hN0 c.reg, c.stStart, c.stEnd⟩]
  | _ + 1, _, c => (c.children.map (events hN0)).flatten

/-- All calls at level `j ≤ m` inside `c`, in exact execution order. -/
@[expose] def callsAtLevel {N : ℕ} {H : RegionHierarchy N} :
    (j : ℕ) → {m : ℕ} → {hm : m ≤ H.K} → (hjm : j ≤ m) → HKRSCall H m hm →
      List (HKRSCall H j (hjm.trans hm))
  | j, 0, _, hjm, c =>
    have hj0 : j = 0 := by omega
    [hj0 ▸ c]
  | j, m + 1, _, hjm, c =>
    if hEq : j = m + 1 then
      [hEq ▸ c]
    else
      (c.children.map (callsAtLevel j (by omega : j ≤ m))).flatten

theorem callsAtLevel_self {N : ℕ} {H : RegionHierarchy N} {m : ℕ} {hm : m ≤ H.K}
    (c : HKRSCall H m hm) : c.callsAtLevel m le_rfl = [c] := by
  cases m with
  | zero => rfl
  | succ m => simp [callsAtLevel]

theorem callsAtLevel_step {N : ℕ} {H : RegionHierarchy N} {j m : ℕ} {hm : m ≤ H.K}
    (hjm : j + 1 ≤ m) (c : HKRSCall H m hm) :
    c.callsAtLevel j (Nat.le_of_succ_le hjm) =
      ((c.callsAtLevel (j + 1) hjm).map HKRSCall.children).flatten := by
  induction m with
  | zero => omega
  | succ m' ih =>
    have hne : j ≠ m' + 1 := by omega
    unfold callsAtLevel
    rw [dite_eq_right hne]
    by_cases hEq : j + 1 = m' + 1
    · have hmj : m' = j := by omega
      subst hmj
      rw [dite_eq_left rfl]
      dsimp only
      rw [List.map_singleton, List.flatten_singleton]
      have hmap : c.children.map (callsAtLevel m' le_rfl) = c.children.map (fun ch ↦ [ch]) :=
        List.map_congr_left fun ch _ ↦ callsAtLevel_self ch
      rw [hmap]
      change (List.map (fun ch ↦ [ch]) c.children).flatten = c.children
      induction c.children with
      | nil => rfl
      | cons x xs ihL => simp [ihL]
    · simp only [dite_eq_right hEq, List.map_flatten, List.flatten_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro ch _
      exact ih (by omega) ch

/-- Contiguous chain of child calls of `(m + 1, reg)` from `sStart` to `sEnd`. -/
@[expose] def ChildChain {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N) (P : SepParams)
    (n : ℕ) (C_div : ℝ) (C_reg : ℕ) {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) {m : ℕ} (hm : m + 1 ≤ H.K)
    (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩))
    (ValidChild : HKRSCall H m (Nat.le_of_succ_le hm) → Prop) :
    List (HKRSCall H m (Nat.le_of_succ_le hm)) → HKRSState ℝ N H → HKRSState ℝ N H → Prop
  | [], sStart, sEnd => StateDAEq sStart sEnd
  | ch :: rest, sStart, sEnd =>
    vget (H.parent ⟨m, hm⟩) ch.reg = reg ∧
    ValidChild ch ∧
    StateDAEq sStart ch.stStart ∧
    MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) ch.reg ch.stStart =
      MinIn H hV.numRegions_zero (m + 1) hm reg ch.stStart ∧
    (∃ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = ch.reg ∧
      vget ch.stStart.active x = true) ∧
    ChildChain g isSource P n C_div C_reg hV hm reg ValidChild rest ch.stEnd sEnd

/-- Full validity predicate for an `HKRSCall` execution tree with budget `limit`. -/
@[expose] def Valid {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N) (P : SepParams)
    (n : ℕ) (C_div : ℝ) (C_reg : ℕ) {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) :
    {m : ℕ} → {hm : m ≤ H.K} → (limit : ℕ) → HKRSCall H m hm → Prop
  | 0, _, _, c =>
    EventChain g isSource H hV.numRegions_zero
      [⟨Fin.cast hV.numRegions_zero c.reg, c.stStart, c.stEnd⟩] c.stStart c.stEnd ∧
    (c.cost : ℝ) ≤ vertexProcessCost g H hV.numRegions_zero P C_reg
      (Fin.cast hV.numRegions_zero c.reg)
  | m + 1, hm, limit, c =>
    DistValid g isSource c.stStart.dist c.stStart.pred c.stStart.active ∧
    DistValid g isSource c.stEnd.dist c.stEnd.pred c.stEnd.active ∧
    c.children.length ≤ limit ∧
    (c.children.length < limit →
      ∀ x : Fin N, H.anc hV.numRegions_zero (m + 1) hm x = c.reg →
        vget c.stEnd.active x = false) ∧
    (c.cost : ℝ) ≤ hkrsHeapOpCost P C_reg m +
      (c.children.map fun ch ↦ 2 * hkrsHeapOpCost P C_reg m + (ch.cost : ℝ)).sum ∧
    ExtractStepProps H hV.numRegions_zero (m + 1) hm c.reg c.stStart c.stEnd ∧
    ChildChain g isSource P n C_div C_reg hV hm c.reg
      (Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hm⟩)) c.children c.stStart c.stEnd

theorem Valid.distValid_start {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {m : ℕ} {hm : m ≤ H.K} {limit : ℕ}
    {c : HKRSCall H m hm} (hv : c.Valid g isSource P n C_div C_reg hV limit) :
    DistValid g isSource c.stStart.dist c.stStart.pred c.stStart.active := by
  cases m with
  | zero => exact hv.1.1.dvBefore
  | succ m => exact hv.1

theorem Valid.distValid_end {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {m : ℕ} {hm : m ≤ H.K} {limit : ℕ}
    {c : HKRSCall H m hm} (hv : c.Valid g isSource P n C_div C_reg hV limit) :
    DistValid g isSource c.stEnd.dist c.stEnd.pred c.stEnd.active := by
  cases m with
  | zero => exact hv.1.1.dvAfter
  | succ m => exact hv.2.1

theorem Valid.stepProps {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {m : ℕ} {hm : m ≤ H.K} {limit : ℕ}
    {c : HKRSCall H m hm} (hv : c.Valid g isSource P n C_div C_reg hV limit) :
    ExtractStepProps H hV.numRegions_zero m hm c.reg c.stStart c.stEnd := by
  cases m with
  | zero =>
    have hsp := hv.1.1.stepProps
    convert hsp using 1
    exact (Fin.cast_cast hV.numRegions_zero hV.numRegions_zero.symm).symm
  | succ m => exact hv.2.2.2.2.2.1

theorem Valid.eventChain_and_inRegion {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} :
    ∀ {m : ℕ} {hm : m ≤ H.K} {limit : ℕ} (c : HKRSCall H m hm),
      c.Valid g isSource P n C_div C_reg hV limit →
      EventChain g isSource H hV.numRegions_zero (c.events hV.numRegions_zero) c.stStart c.stEnd ∧
      (∀ e ∈ c.events hV.numRegions_zero, H.anc hV.numRegions_zero m hm e.vertex = c.reg) := by
  intro m
  induction m with
  | zero =>
    intro hm limit c hv
    refine ⟨hv.1, fun e he ↦ ?_⟩
    simp only [events, List.mem_singleton] at he
    subst he
    rw [RegionHierarchy.anc_zero]
    exact Fin.cast_cast hV.numRegions_zero hV.numRegions_zero.symm
  | succ m ih =>
    intro hm limit c hv
    rcases c with ⟨r, s1, s2, co, chs⟩
    have hcc := hv.2.2.2.2.2.2
    dsimp only [HKRSCall.reg, HKRSCall.stStart, HKRSCall.stEnd, HKRSCall.children] at hcc ⊢
    clear hv
    induction chs generalizing s1 with
    | nil =>
      exact ⟨hcc, fun e he ↦ by simp [events, children] at he⟩
    | cons ch rest ihL =>
      rcases hcc with ⟨hpar, hvc, hs0, _, _, hrest⟩
      obtain ⟨hevCh, hinCh⟩ := ih ch hvc
      obtain ⟨hevR, hinR⟩ := ihL ch.stEnd hrest
      refine ⟨(hevCh.congr hs0.symm (StateDAEq.refl _)).append hevR, fun e he ↦ ?_⟩
      simp only [events, children, List.map_cons, List.flatten_cons, List.mem_append] at he
      rcases he with h1 | h2
      · rw [H.anc_succ, hinCh e h1, hpar]
      · exact hinR e h2

/-- Every child `ch` in a valid `ChildChain` has an `ExtractStepProps` transition from
`ch.stStart` to the parent's `stEnd`. -/
theorem ChildChain.stepProps_to_end {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {m : ℕ} {hm : m + 1 ≤ H.K}
    {r : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩)} :
    ∀ {chs : List (HKRSCall H m (Nat.le_of_succ_le hm))} {s1 s2 : HKRSState ℝ N H},
      ChildChain g isSource P n C_div C_reg hV hm r
        (Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hm⟩)) chs s1 s2 →
      ExtractStepProps H hV.numRegions_zero (m + 1) hm r s1 s2 ∧
      ∀ ch ∈ chs,
        vget (H.parent ⟨m, hm⟩) ch.reg = r ∧
        ch.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hm⟩) ∧
        MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) ch.reg ch.stStart =
          MinIn H hV.numRegions_zero (m + 1) hm r ch.stStart ∧
        (∃ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = ch.reg ∧
          vget ch.stStart.active x = true) ∧
        ExtractStepProps H hV.numRegions_zero (m + 1) hm r ch.stStart s2 := by
  intro chs
  induction chs with
  | nil =>
    intro s1 s2 hcc
    exact ⟨(ExtractStepProps.refl H hV.numRegions_zero (m + 1) hm r s1).of_eq
        rfl rfl hcc.1 hcc.2,
      fun _ hmem ↦ by cases hmem⟩
  | cons ch rest ih =>
    intro s1 s2 ⟨hpar, hvc, hs0, hmin, hex, hrest⟩
    obtain ⟨hspR, hallR⟩ := ih hrest
    have hspCh : ExtractStepProps H hV.numRegions_zero (m + 1) hm r ch.stStart ch.stEnd :=
      hvc.stepProps.lift hpar
    have hspChEnd : ExtractStepProps H hV.numRegions_zero (m + 1) hm r ch.stStart s2 :=
      hspCh.trans hspR
    refine ⟨hspChEnd.of_eq hs0.1.symm hs0.2.symm rfl rfl, fun c hc ↦ ?_⟩
    rw [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact ⟨hpar, hvc, hmin, hex, hspChEnd⟩
    · exact hallR c hmem

/-- Contiguous chain of level-`j` calls linking `s1` to `s2` via their level-0 `EventChain`s. -/
@[expose] def CallListChain {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) {j : ℕ} {hj : j ≤ H.K} :
    List (HKRSCall H j hj) → HKRSState ℝ N H → HKRSState ℝ N H → Prop
  | [], s1, s2 => StateDAEq s1 s2
  | u :: rest, s1, s2 =>
    StateDAEq s1 u.stStart ∧
    EventChain g isSource H hN0 (u.events hN0) u.stStart u.stEnd ∧
    CallListChain g isSource H hN0 rest u.stEnd s2

theorem CallListChain.append {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N} {j : ℕ} {hj : j ≤ H.K}
    {L1 L2 : List (HKRSCall H j hj)} {s0 s1 s2 : HKRSState ℝ N H}
    (h1 : CallListChain g isSource H hN0 L1 s0 s1)
    (h2 : CallListChain g isSource H hN0 L2 s1 s2) :
    CallListChain g isSource H hN0 (L1 ++ L2) s0 s2 := by
  induction L1 generalizing s0 with
  | nil =>
    cases L2 with
    | nil => exact h1.trans h2
    | cons u r => exact ⟨h1.trans h2.1, h2.2.1, h2.2.2⟩
  | cons u r ih =>
    rcases h1 with ⟨hs, hev, hr⟩
    exact ⟨hs, hev, ih hr⟩

theorem CallListChain.toEventChain {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N} {j : ℕ} {hj : j ≤ H.K}
    {L : List (HKRSCall H j hj)} {s1 s2 : HKRSState ℝ N H}
    (h : CallListChain g isSource H hN0 L s1 s2) :
    EventChain g isSource H hN0 (L.map (events hN0)).flatten s1 s2 := by
  induction L generalizing s1 with
  | nil => exact h
  | cons u r ih =>
    rcases h with ⟨hs, hev, hr⟩
    simp only [List.map_cons, List.flatten_cons]
    exact (hev.congr hs.symm (StateDAEq.refl _)).append (ih hr)

theorem CallListChain.split {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {H : RegionHierarchy N} {hN0 : H.numRegions 0 = N} {j : ℕ} {hj : j ≤ H.K}
    {L1 L2 : List (HKRSCall H j hj)} {u : HKRSCall H j hj} {s1 s2 : HKRSState ℝ N H}
    (h : CallListChain g isSource H hN0 (L1 ++ u :: L2) s1 s2) :
    CallListChain g isSource H hN0 L1 s1 u.stStart ∧
    CallListChain g isSource H hN0 L2 u.stEnd s2 := by
  induction L1 generalizing s1 with
  | nil => exact ⟨h.1, h.2.2⟩
  | cons a r ih =>
    rcases h with ⟨hs, hev, hr⟩
    obtain ⟨h1, h2⟩ := ih hr
    exact ⟨⟨hs, hev, h1⟩, h2⟩

/-- Every call in `callsAtLevel j` (`j ≤ m`) is valid (with budget `H.alpha ⟨j, _⟩` and an active
vertex in its region whenever `j < m`), and `callsAtLevel j` forms a `CallListChain`. -/
theorem Valid.callsAtLevel_chain {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} :
    ∀ {m : ℕ} {hm : m ≤ H.K} {limit : ℕ} (c : HKRSCall H m hm),
      c.Valid g isSource P n C_div C_reg hV limit →
      ∀ (j : ℕ) (hjm : j ≤ m),
        (∀ ch ∈ c.callsAtLevel j hjm,
          ch.Valid g isSource P n C_div C_reg hV
            (if hlt : j < m then H.alpha ⟨j, lt_of_lt_of_le hlt hm⟩ else limit) ∧
          (j < m → ∃ x : Fin N, H.anc hV.numRegions_zero j (hjm.trans hm) x = ch.reg ∧
            vget ch.stStart.active x = true)) ∧
        CallListChain g isSource H hV.numRegions_zero (c.callsAtLevel j hjm) c.stStart c.stEnd := by
  intro m
  induction m with
  | zero =>
    intro hm limit c hv j hjm
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨fun ch hch ↦ ?_, ?_⟩
    · simp only [callsAtLevel, List.mem_singleton] at hch
      subst hch; exact ⟨by simpa using hv, fun hlt ↦ by omega⟩
    · exact ⟨StateDAEq.refl _, hv.1, StateDAEq.refl _⟩
  | succ m ih =>
    intro hm limit c hv j hjm
    by_cases hEq : j = m + 1
    · subst hEq
      have hself : c.callsAtLevel (m + 1) le_rfl = [c] := callsAtLevel_self c
      rw [hself]
      refine ⟨fun ch hch ↦ ?_, StateDAEq.refl _, (hv.eventChain_and_inRegion).1, StateDAEq.refl _⟩
      simp only [List.mem_singleton] at hch; subst hch
      exact ⟨by simpa using hv, fun hlt ↦ by omega⟩
    · have hjlt : j < m + 1 := by omega
      have hjm' : j ≤ m := by omega
      have hrew : c.callsAtLevel j hjm = (c.children.map (callsAtLevel j hjm')).flatten := by
        unfold callsAtLevel; rw [dite_eq_right hEq]
      rw [hrew]
      rcases c with ⟨r, s1, s2, co, chs⟩
      have hcc := hv.2.2.2.2.2.2
      dsimp only [HKRSCall.reg, HKRSCall.stStart, HKRSCall.stEnd, HKRSCall.children] at hcc ⊢
      clear hv hrew
      induction chs generalizing s1 with
      | nil => exact ⟨(fun _ h ↦ by cases h), hcc⟩
      | cons ch rest ihL =>
        rcases hcc with ⟨_, hvc, hs0, _, hexCh, hrest⟩
        obtain ⟨hvalCh, hclcCh⟩ := ih ch hvc j hjm'
        obtain ⟨hvalR, hclcR⟩ := ihL ch.stEnd hrest
        simp only [List.map_cons, List.flatten_cons]
        refine ⟨fun u hu ↦ ?_, ?_⟩
        · rw [List.mem_append] at hu
          rcases hu with hu1 | hu2
          · obtain ⟨h1v, h1a⟩ := hvalCh u hu1
            rw [dite_eq_left hjlt]
            by_cases hjlt' : j < m
            · exact ⟨by rwa [dite_eq_left hjlt'] at h1v, fun _ ↦ h1a hjlt'⟩
            · have hjm_eq : j = m := by omega
              subst hjm_eq
              have hself : ch.callsAtLevel j le_rfl = [ch] := callsAtLevel_self ch
              rw [hself, List.mem_singleton] at hu1
              subst hu1
              exact ⟨by simpa using h1v, fun _ ↦ hexCh⟩
          · exact hvalR u hu2
        · have hclcCh' : CallListChain g isSource H hV.numRegions_zero
              (ch.callsAtLevel j hjm') s1 ch.stEnd := by
            cases hL : ch.callsAtLevel j hjm' with
            | nil => rw [hL] at hclcCh; exact hs0.trans hclcCh
            | cons a r' => rw [hL] at hclcCh; exact ⟨hs0.trans hclcCh.1, hclcCh.2.1, hclcCh.2.2⟩
          exact hclcCh'.append hclcR

/-- Exact cost telescope of a valid `HKRSCall` across all levels `0 .. H.K - 1`. -/
theorem Valid.cost_telescope {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} :
    ∀ {m : ℕ} {hm : m ≤ H.K} {limit : ℕ} (c : HKRSCall H m hm),
      c.Valid g isSource P n C_div C_reg hV limit →
      (c.cost : ℝ) ≤
        (∑ j ∈ Finset.range m,
          if hj : j + 1 ≤ m then
            hkrsHeapOpCost P C_reg j *
              (((c.callsAtLevel (j + 1) hj).length : ℝ) +
                2 * ((c.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
          else 0) +
        ((c.callsAtLevel 0 (Nat.zero_le _)).map fun u ↦
          vertexProcessCost g H hV.numRegions_zero P C_reg
            (Fin.cast hV.numRegions_zero u.reg)).sum := by
  intro m
  induction m with
  | zero =>
    intro hm limit c hv
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    have hself : c.callsAtLevel 0 le_rfl = [c] := callsAtLevel_self c
    rw [hself]
    simpa [cost, reg] using hv.2
  | succ m ih =>
    intro hm limit c hv
    have hcost_node := hv.2.2.2.2.1
    have hch_all := (ChildChain.stepProps_to_end hv.2.2.2.2.2.2).2
    have hsum_ch :
        (c.children.map fun ch ↦ (ch.cost : ℝ)).sum ≤
          (∑ j ∈ Finset.range m,
            if hj : j + 1 ≤ m then
              hkrsHeapOpCost P C_reg j *
                ((((c.children.map (callsAtLevel (j + 1) hj)).flatten.length : ℕ) : ℝ) +
                  2 * (((c.children.map (callsAtLevel j (Nat.le_of_succ_le hj))).flatten.length :
                    ℕ) : ℝ))
            else 0) +
          (((c.children.map (callsAtLevel 0 (Nat.zero_le _))).flatten).map fun u ↦
            vertexProcessCost g H hV.numRegions_zero P C_reg
              (Fin.cast hV.numRegions_zero u.reg)).sum := by
      have hlist : ∀ (L : List (HKRSCall H m (Nat.le_of_succ_le hm))),
          (∀ ch ∈ L, ch.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hm⟩)) →
          (L.map fun ch ↦ (ch.cost : ℝ)).sum ≤
            (∑ j ∈ Finset.range m,
              if hj : j + 1 ≤ m then
                hkrsHeapOpCost P C_reg j *
                  ((((L.map (callsAtLevel (j + 1) hj)).flatten.length : ℕ) : ℝ) +
                    2 * (((L.map (callsAtLevel j (Nat.le_of_succ_le hj))).flatten.length : ℕ) :
                      ℝ))
              else 0) +
            (((L.map (callsAtLevel 0 (Nat.zero_le _))).flatten).map fun u ↦
              vertexProcessCost g H hV.numRegions_zero P C_reg
                (Fin.cast hV.numRegions_zero u.reg)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons ch rest ihL =>
          intro hvs
          have h1 := ih ch (hvs ch (List.mem_cons_self ..))
          have h2 := ihL (fun c' hc' ↦ hvs c' (List.mem_cons_of_mem _ hc'))
          simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
            List.map_append, List.sum_append, Nat.cast_add]
          have hsum_add :
              (∑ j ∈ Finset.range m,
                if hj : j + 1 ≤ m then
                  hkrsHeapOpCost P C_reg j *
                    (((ch.callsAtLevel (j + 1) hj).length : ℝ) +
                      2 * ((ch.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
                else 0) +
              (∑ j ∈ Finset.range m,
                if hj : j + 1 ≤ m then
                  hkrsHeapOpCost P C_reg j *
                    ((((rest.map (callsAtLevel (j + 1) hj)).flatten.length : ℕ) : ℝ) +
                      2 * (((rest.map (callsAtLevel j (Nat.le_of_succ_le hj))).flatten.length : ℕ)
                        : ℝ))
                else 0) =
              ∑ j ∈ Finset.range m,
                if hj : j + 1 ≤ m then
                  hkrsHeapOpCost P C_reg j *
                    ((((ch.callsAtLevel (j + 1) hj).length : ℝ) +
                      ((rest.map (callsAtLevel (j + 1) hj)).flatten.length : ℝ)) +
                      2 * (((ch.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ) +
                        ((rest.map (callsAtLevel j (Nat.le_of_succ_le hj))).flatten.length : ℝ)))
                else 0 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> ring
          linarith
      exact hlist c.children (fun ch hch ↦ (hch_all ch hch).2.1)
    have hsplit_map : ∀ (L : List (HKRSCall H m (Nat.le_of_succ_le hm))),
        (L.map fun ch ↦ 2 * hkrsHeapOpCost P C_reg m + (ch.cost : ℝ)).sum =
        2 * hkrsHeapOpCost P C_reg m * (L.length : ℝ) + (L.map fun ch ↦ (ch.cost : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons ch rest ihL =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have hsplit := hsplit_map c.children
    rw [Finset.sum_range_succ, dite_eq_left le_rfl]
    have hself_m1 : c.callsAtLevel (m + 1) le_rfl = [c] := callsAtLevel_self c
    have hlev_m : c.callsAtLevel m (Nat.le_succ m) = c.children := by
      rw [callsAtLevel_step le_rfl, hself_m1]; simp
    have hlev_0 : c.callsAtLevel 0 (Nat.zero_le _) =
        (c.children.map (callsAtLevel 0 (Nat.zero_le _))).flatten := by
      unfold callsAtLevel; rw [dite_eq_right (by omega)]
    have hsum_congr :
        ∑ j ∈ Finset.range m,
          (if hj : j + 1 ≤ m + 1 then
            hkrsHeapOpCost P C_reg j *
              (((c.callsAtLevel (j + 1) hj).length : ℝ) +
                2 * ((c.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
          else 0) =
        ∑ j ∈ Finset.range m,
          (if hj : j + 1 ≤ m then
            hkrsHeapOpCost P C_reg j *
              ((((c.children.map (callsAtLevel (j + 1) hj)).flatten.length : ℕ) : ℝ) +
                2 * (((c.children.map (callsAtLevel j (Nat.le_of_succ_le hj))).flatten.length :
                  ℕ) : ℝ))
          else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hj1 : j + 1 ≤ m := by omega
      have hj2 : j + 1 ≤ m + 1 := by omega
      rw [dite_eq_left hj2, dite_eq_left hj1]
      have h1 : c.callsAtLevel (j + 1) hj2 =
        (c.children.map (callsAtLevel (j + 1) hj1)).flatten := by
        unfold callsAtLevel; rw [dite_eq_right (by omega)]
      have h2 : c.callsAtLevel j (Nat.le_of_succ_le hj2) =
          (c.children.map (callsAtLevel j (Nat.le_of_succ_le hj1))).flatten := by
        unfold callsAtLevel; rw [dite_eq_right (by omega)]
      rw [h1, h2]
    rw [hself_m1, hlev_m, hlev_0, hsum_congr]
    simp only [List.length_singleton, Nat.cast_one]
    linarith

end HKRSCall

/-- One-step query count equation for `repeatWhileM (fuel + 1)`. -/
private theorem cost_repeatWhileM_succ {Q α : Type} (inp : Q → ℝ) (fuel : ℕ) (st : α)
    (step : α → RealM ℝ Q (Option α)) :
    (repeatWhileM (fuel + 1) st step).countQueries (RealOp.honest inp) =
      1 + (step st).countQueries (RealOp.honest inp) +
        match (step st).eval (RealOp.honest inp) with
        | none => 0
        | some st' => (repeatWhileM fuel st' step).countQueries (RealOp.honest inp) := by
  rw [repeatWhileM_succ, FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_bind]
  cases (step st).eval (RealOp.honest inp) <;> simp [FreeM.countQueries_pure, Nat.add_assoc]

/-- Generic inductive trace builder for `repeatWhileM` at level `m + 1`. -/
private theorem repeatWhileM_exists_trace {Q : Type} (inp : Q → ℝ) {N : ℕ}
    {g : AdjDigraph ℝ N} {isSource : Vector Bool N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N} (hV : H.Valid g P n C_div C_reg)
    {m : ℕ} (hm : m + 1 ≤ H.K) (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩))
    (step : HKRSState ℝ N H → RealM ℝ Q (Option (HKRSState ℝ N H)))
    (hStep : ∀ st, DistValid g isSource st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero (m + 1) hm reg st →
      ((step st).eval (RealOp.honest inp) = none ∧
        (∀ x : Fin N, H.anc hV.numRegions_zero (m + 1) hm x = reg → vget st.active x = false) ∧
        (1 + (step st).countQueries (RealOp.honest inp) : ℝ) ≤ hkrsHeapOpCost P C_reg m) ∨
      (∃ (stNext : HKRSState ℝ N H) (ch : HKRSCall H m (Nat.le_of_succ_le hm)),
        (step st).eval (RealOp.honest inp) = some stNext ∧
        DistValid g isSource stNext.dist stNext.pred stNext.active ∧
        HeapsValid H hV.numRegions_zero (m + 1) hm reg stNext ∧
        vget (H.parent ⟨m, hm⟩) ch.reg = reg ∧
        ch.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hm⟩) ∧
        StateDAEq st ch.stStart ∧
        StateDAEq ch.stEnd stNext ∧
        MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) ch.reg ch.stStart =
          MinIn H hV.numRegions_zero (m + 1) hm reg ch.stStart ∧
        (∃ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = ch.reg ∧
          vget ch.stStart.active x = true) ∧
        ExtractStepProps H hV.numRegions_zero (m + 1) hm reg st stNext ∧
        (1 + (step st).countQueries (RealOp.honest inp) : ℝ) ≤
          2 * hkrsHeapOpCost P C_reg m + (ch.cost : ℝ))) :
    ∀ limit st, DistValid g isSource st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero (m + 1) hm reg st →
      ∃ c : HKRSCall H (m + 1) hm,
        c.reg = reg ∧ c.stStart = st ∧
        c.stEnd = (repeatWhileM limit st step).eval (RealOp.honest inp) ∧
        c.cost = (repeatWhileM limit st step).countQueries (RealOp.honest inp) ∧
        c.Valid g isSource P n C_div C_reg hV limit := by
  intro limit
  induction limit with
  | zero =>
    intro st hdv hH
    rw [repeatWhileM_zero, FreeM.eval_pure, FreeM.countQueries_pure]
    refine ⟨HKRSCall.node m hm reg st st 0 [], rfl, rfl, rfl, rfl, hdv, hdv, le_rfl,
      fun hlt ↦ by omega, ?_, ExtractStepProps.refl H hV.numRegions_zero (m + 1) hm reg st,
      StateDAEq.refl st⟩
    simpa [HKRSCall.node, HKRSCall.cost, HKRSCall.children] using (hkrsHeapOpCost_pos P C_reg m).le
  | succ k ihk =>
    intro st hdv hH
    rw [eval_repeatWhileM_succ, cost_repeatWhileM_succ]
    rcases hStep st hdv hH with ⟨hnone, hall, hcost⟩ |
      ⟨stNext, ch, hsome, hdvN, hHN, hpar, hchV, hda1, hda2, hmin, hex, hsp1, hcost⟩
    · rw [hnone]; dsimp only
      refine ⟨HKRSCall.node m hm reg st st
          (1 + (step st).countQueries (RealOp.honest inp)) [],
        rfl, rfl, rfl, rfl, hdv, hdv, Nat.zero_le _, fun _ ↦ hall, ?_,
        ExtractStepProps.refl H hV.numRegions_zero (m + 1) hm reg st, StateDAEq.refl st⟩
      simpa [HKRSCall.node, HKRSCall.cost, HKRSCall.children] using hcost
    · rw [hsome]; dsimp only
      obtain ⟨cTail, htr, hts, hte, htc, htV⟩ := ihk stNext hdvN hHN
      rcases cTail with ⟨regT, sT1, sT2, coT, chsT⟩
      dsimp only [HKRSCall.reg, HKRSCall.stStart, HKRSCall.stEnd, HKRSCall.cost] at htr hts hte htc
      cases htr; cases hts
      have hcc_tail : HKRSCall.ChildChain g isSource P n C_div C_reg hV hm reg
          (HKRSCall.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hm⟩)) chsT ch.stEnd sT2 := by
        have hcc0 := htV.2.2.2.2.2.2
        cases chsT with
        | nil => exact hda2.trans hcc0
        | cons a r' => exact ⟨hcc0.1, hcc0.2.1, hda2.trans hcc0.2.2.1, hcc0.2.2.2⟩
      refine ⟨HKRSCall.node m hm reg st sT2
          (1 + (step st).countQueries (RealOp.honest inp) + coT) (ch :: chsT),
        rfl, rfl, hte, congrArg _ htc, hdv, htV.2.1,
        by
          have hlen := htV.2.2.1
          dsimp only [HKRSCall.children] at hlen
          simp only [HKRSCall.node, HKRSCall.children, List.length_cons]
          omega,
        fun hlt ↦ htV.2.2.2.1 (by
          dsimp only [HKRSCall.children]
          simp only [HKRSCall.node, HKRSCall.children, List.length_cons] at hlt
          omega),
        ?_, hsp1.trans htV.2.2.2.2.2.1,
        ⟨hpar, hchV, hda1, hmin, hex, hcc_tail⟩⟩
      have hct : (coT : ℝ) ≤ hkrsHeapOpCost P C_reg m +
          (chsT.map fun c' ↦ 2 * hkrsHeapOpCost P C_reg m + (c'.cost : ℝ)).sum := htV.2.2.2.2.1
      change ((1 + (step st).countQueries (RealOp.honest inp) + coT : ℕ) : ℝ) ≤
        hkrsHeapOpCost P C_reg m +
          ((ch :: chsT).map fun c' ↦ 2 * hkrsHeapOpCost P C_reg m + (c'.cost : ℝ)).sum
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      push_cast at hcost ⊢
      linarith

/-- Every `extractRegionM` execution produces a valid `HKRSCall` execution tree with exact final
state and exact query count. -/
theorem extractRegionM_exists_call {Q : Type} (inp : Q → ℝ) {N : ℕ} {g : AdjDigraph ℝ N}
    (hg : g.NonnegWeights) {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} (hV : H.Valid g P n C_div C_reg) {isSource : Vector Bool N} :
    ∀ (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
      (limit : ℕ) (st : HKRSState ℝ N H),
      DistValid g isSource st.dist st.pred st.active →
      HeapsValid H hV.numRegions_zero m hm reg st →
      (m = 0 → ∀ x : Fin N, H.anc hV.numRegions_zero m hm x = reg → vget st.active x = true) →
      ∃ c : HKRSCall H m hm,
        c.reg = reg ∧ c.stStart = st ∧
        c.stEnd = (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m hm reg limit st).eval
          (RealOp.honest inp) ∧
        c.cost = (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m hm reg limit
          st).countQueries (RealOp.honest inp) ∧
        c.Valid g isSource P n C_div C_reg hV limit := by
  classical
  intro m
  induction m with
  | zero =>
    intro hm reg limit st hdv hH hact0
    rw [extractRegionM_zero]
    let v : Fin N := Fin.cast hV.numRegions_zero reg
    have hv_reg : Fin.cast hV.numRegions_zero.symm v = reg := Fin.cast_cast _ _
    have hactv : vget st.active v = true := hact0 rfl v (by rw [RegionHierarchy.anc_zero, hv_reg])
    have hHv : HeapsValid H hV.numRegions_zero 0 (Nat.zero_le _)
        (Fin.cast hV.numRegions_zero.symm v) st := by convert hH; exact hv_reg
    obtain ⟨hdv', _, hact', hdist', hmono, hact_out, hreact, hchg_out, hwit, hmin'⟩ :=
      processVertexM_spec (Q := Q) inp hg hV hdv hHv hactv
    have hcost := processVertexM_cost (Q := Q) inp hg hV hdv hHv hactv
    set st' := (processVertexM (R := ℝ) (Q := Q) g H hV.numRegions_zero v st).eval
      (RealOp.honest inp)
    set co := (processVertexM (R := ℝ) (Q := Q) g H hV.numRegions_zero v st).countQueries
      (RealOp.honest inp)
    refine ⟨HKRSCall.leaf hm reg st st' co, rfl, rfl, rfl, rfl, ?_, hcost⟩
    refine ⟨⟨hdv, hdv', hactv, hact', hdist', ⟨hmono, fun x hx ha ↦ ?_, hreact, fun x hx hne ↦ ?_,
      fun S μ hS hμ ↦ ?_⟩, hwit⟩, StateDAEq.refl st, StateDAEq.refl st'⟩
    · have hxv : x ≠ v := fun hEq ↦ hx (by rw [RegionHierarchy.anc_zero, hEq]; rfl)
      exact hact_out x hxv ha
    · have hxv : x ≠ v := fun hEq ↦ hx (by rw [RegionHierarchy.anc_zero, hEq]; rfl)
      exact hchg_out x hxv hne
    · apply hmin' S μ _ hμ
      exact hμ v (hS v (by rw [RegionHierarchy.anc_zero]; rfl)) hactv
  | succ m ih =>
    intro hm reg limit st hdv hH _
    rw [extractRegionM_succ]
    let lvl : Fin H.K := ⟨m, hm⟩
    refine repeatWhileM_exists_trace (Q := Q) inp hV hm reg _ (fun stCur hdvCur hHCur ↦ ?_)
      limit st hdv hH
    have hpk_spec := hHCur.peekMin_region hV lvl reg (fun hle ↦ by dsimp [lvl] at hle; omega)
    have hex_plus1 : (1 + ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).countQueries
        (RealOp.honest inp) : ℝ)) ≤ hkrsHeapOpCost P C_reg m := by
      have h1 : ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).countQueries
          (RealOp.honest inp) : ℝ) ≤
          (3 * Nat.clog 2 (vget (H.childCap lvl) reg + 1) + 4 : ℝ) := by
        exact_mod_cast IdxMinHeap.extractMinM_cost (Q := Q) inp (stCur.heaps lvl reg)
      have h2 := clog_childCap_le_hkrs hV lvl reg
      linarith
    cases hextr : (IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
        (RealOp.honest inp) with
    | mk omin h' =>
      cases omin with
      | none =>
        left
        have hres : ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
            (RealOp.honest inp)).1 = none := congrArg Prod.fst hextr
        have hpk_none : (stCur.heaps lvl reg).peekMin = none :=
          (IdxMinHeap.extractMinM_spec (Q := Q) inp (hHCur.heap_valid lvl reg)).2.1.symm.trans hres
        refine ⟨by rw [FreeM.eval_bind, hextr]; dsimp only; rw [FreeM.eval_pure],
          hpk_spec.1.mp hpk_none, ?_⟩
        rw [FreeM.countQueries_bind, hextr]
        dsimp only
        rw [FreeM.countQueries_pure, add_zero]
        exact hex_plus1
      | some sk =>
        right
        rcases sk with ⟨slot, dMin⟩
        have hres : ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
            (RealOp.honest inp)).1 = some (slot, dMin) := congrArg Prod.fst hextr
        have hh' : h' = ((IdxMinHeap.extractMinM (Q := Q) (stCur.heaps lvl reg)).eval
            (RealOp.honest inp)).2 := (congrArg Prod.snd hextr).symm
        obtain ⟨hlt, hpar, hslot, hH1, ⟨x0, hx0c, hx0a, hx0d⟩, hmin_reg⟩ :=
          heapsValid_pop_child (Q := Q) inp hV hm reg hHCur slot dMin hres
        rw [← hh'] at hH1
        set st1 := stCur.setHeap lvl reg h'
        let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
          ⟨vget (H.childStart lvl) reg + slot.val, hlt⟩
        have hdv1 : DistValid g isSource st1.dist st1.pred st1.active := by
          simpa [st1, HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
            using hdvCur
        have hact0_child : m = 0 → ∀ x : Fin N,
            H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = child →
            vget st1.active x = true := by
          intro hm0 x hx
          have hxx0 : x = x0 := by
            have hv1 := congrArg Fin.val (hx.trans hx0c.symm)
            subst hm0; rw [RegionHierarchy.anc_zero, RegionHierarchy.anc_zero] at hv1
            exact Fin.ext hv1
          subst hxx0; rw [HKRSState.active_setHeap]; exact hx0a
        obtain ⟨ch, hch_reg, hch_start, hch_end, hch_cost, hch_val⟩ :=
          ih (Nat.le_of_succ_le hm) child (H.alpha lvl) st1 hdv1 hH1 hact0_child
        set st2 := (extractRegionM (R := ℝ) (Q := Q) g H hV.numRegions_zero m
          (Nat.le_of_succ_le hm) child (H.alpha lvl) st1).eval (RealOp.honest inp)
        obtain ⟨hdv2, hH2, hsp2⟩ := extractRegionM_preserves (Q := Q) inp hg hV m
          (Nat.le_of_succ_le hm) child (H.alpha lvl) st1 hdv1 hH1 hact0_child
        have hmin_eq : MinIn H hV.numRegions_zero m (Nat.le_of_succ_le hm) ch.reg ch.stStart =
            MinIn H hV.numRegions_zero (m + 1) hm reg ch.stStart := by
          rw [hch_reg, hch_start]
          apply le_antisymm
          · have h1 := minIn_le (st := st1) hx0c (by rw [HKRSState.active_setHeap]; exact hx0a)
            rw [HKRSState.dist_setHeap, hx0d, optToEReal_some] at h1
            refine h1.trans (le_minIn fun y hyr hya ↦ ?_)
            rw [HKRSState.active_setHeap] at hya
            rw [HKRSState.dist_setHeap]
            obtain ⟨dy, hdy⟩ := Option.isSome_iff_exists.mp (hdvCur.active_some y hya)
            rw [hdy, optToEReal_some]
            exact_mod_cast hmin_reg y dy hyr hya hdy
          · exact le_minIn fun y hyc hya ↦ minIn_le (by rw [H.anc_succ, hyc, hpar]) hya
        have hex_ch : ∃ x : Fin N, H.anc hV.numRegions_zero m (Nat.le_of_succ_le hm) x = ch.reg ∧
            vget ch.stStart.active x = true :=
          ⟨x0, hch_reg ▸ hx0c, by rw [hch_start, HKRSState.active_setHeap]; exact hx0a⟩
        have hpos_m := (hkrsHeapOpCost_pos P C_reg m).le
        cases m with
        | zero =>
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
          refine ⟨st2, ch, ?_, hdv2,
            heapsValid_reinsert_empty hV hm reg child hpar hH2 hv2_inact,
            hch_reg ▸ hpar, hch_val, hch_start ▸ (stateDAEq_setHeap ..).symm,
            hch_end ▸ StateDAEq.refl st2, hmin_eq, hex_ch,
            (hsp2.lift hpar).of_eq (HKRSState.dist_setHeap ..) (HKRSState.active_setHeap ..)
              rfl rfl, ?_⟩
          · rw [FreeM.eval_bind, hextr]; dsimp only
            rw [dite_eq_left hlt, FreeM.eval_bind, FreeM.eval_pure]
          · rw [FreeM.countQueries_bind, hextr]; dsimp only
            rw [dite_eq_left hlt, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
              Nat.cast_add, ← hch_cost]
            linarith
        | succ m' =>
          let prevLvl : Fin H.K := ⟨m', by omega⟩
          let child' : Fin (H.numRegions prevLvl.succ) := Fin.cast (by congr 1) child
          have hpk2_spec := hH2.peekMin_region hV prevLvl child'
            (fun hle' ↦ by dsimp [prevLvl] at hle'; omega)
          cases hpk2 : (st2.heaps prevLvl child').peekMin with
          | none =>
            have hall : ∀ x : Fin N,
                H.anc hV.numRegions_zero (m' + 1) (Nat.le_of_succ_le hm) x = child →
                vget st2.active x = false := fun x hx ↦ hpk2_spec.1.mp hpk2 x hx
            refine ⟨st2, ch, ?_, hdv2,
              heapsValid_reinsert_empty hV hm reg child hpar hH2 hall,
              hch_reg ▸ hpar, hch_val, hch_start ▸ (stateDAEq_setHeap ..).symm,
              hch_end ▸ StateDAEq.refl st2, hmin_eq, hex_ch,
              (hsp2.lift hpar).of_eq (HKRSState.dist_setHeap ..) (HKRSState.active_setHeap ..)
                rfl rfl, ?_⟩
            · rw [FreeM.eval_bind, hextr]; dsimp only
              rw [dite_eq_left hlt, FreeM.eval_bind, hpk2, FreeM.eval_pure]
            · rw [FreeM.countQueries_bind, hextr]; dsimp only
              rw [dite_eq_left hlt, FreeM.countQueries_bind, hpk2, FreeM.countQueries_pure,
                add_zero, Nat.cast_add, ← hch_cost]
              linarith
          | some sk2 =>
            obtain ⟨⟨x1, hx1, ha1, hd1⟩, hmin1⟩ := hpk2_spec.2 sk2.1 sk2.2 hpk2
            have hH3 := heapsValid_reinsert_nonempty (Q := Q) inp hV hm reg child slot hpar hslot
              hH2 sk2.2 ⟨x1, hx1, ha1, hd1⟩ hmin1
            have hup_cost := upsertM_cost_le_hkrs (Q := Q) inp hV lvl reg
              (st2.heaps lvl reg) slot sk2.2
            set h'' := (IdxMinHeap.upsertM (Q := Q) (st2.heaps lvl reg) slot sk2.2).eval
              (RealOp.honest inp)
            have hdv3 : DistValid g isSource (st2.setHeap lvl reg h'').dist
                (st2.setHeap lvl reg h'').pred (st2.setHeap lvl reg h'').active := by
              rw [HKRSState.dist_setHeap, HKRSState.pred_setHeap, HKRSState.active_setHeap]
              exact hdv2
            refine ⟨st2.setHeap lvl reg h'', ch, ?_, hdv3, hH3,
              hch_reg ▸ hpar, hch_val, hch_start ▸ (stateDAEq_setHeap ..).symm,
              hch_end ▸ (stateDAEq_setHeap ..).symm, hmin_eq, hex_ch,
              (hsp2.lift hpar).of_eq (HKRSState.dist_setHeap ..) (HKRSState.active_setHeap ..)
                (HKRSState.dist_setHeap ..).symm (HKRSState.active_setHeap ..).symm, ?_⟩
            · rw [FreeM.eval_bind, hextr]; dsimp only
              rw [dite_eq_left hlt, FreeM.eval_bind, hpk2, FreeM.eval_bind, FreeM.eval_pure]
            · rw [FreeM.countQueries_bind, hextr]; dsimp only
              rw [dite_eq_left hlt, FreeM.countQueries_bind, hpk2, FreeM.countQueries_bind,
                FreeM.countQueries_pure, add_zero]
              push_cast
              rw [← hch_cost]
              linarith

end ExecutionTrace

end Papers.arxiv_1607_02184
