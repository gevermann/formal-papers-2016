module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_00912.SmallProgressMeasures

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Local SCC Parity Subgames and Polarity Duality

Provides the descending priority-table sort `sortDescDedup`, component-index lookup `lookupInList`,
local SCC parity games `sccSubgame` and polarity-flipped `sccDualSubgame` (with even-priority
dead-end sinks so sinks contribute zero odd priorities), and exact winning-region equivalence
`sccSubgame_player0Wins_iff` and `sccDualSubgame_player0Wins_iff`.

## Main definitions

- `insertDesc`, `sortDescDedup`: computable descending duplicate-free priority sort.
- `lookupInList`: component-index lookup for vertices in an SCC list `C`.
- `sccSubgame`, `sccDualSubgame`: local parity games on an SCC `C` with two dead-end sinks.

## Main results

- `strictAnti_sortDescDedup`, `length_sortDescDedup_eq_card`: strict monotonicity and cardinality.
- `sccSubgame_numEdges`, `sccDualSubgame_numEdges`: exact edge counts.
- `sccDualSubgame_player0Wins_iff`: Player 0 wins `sccDualSubgame` iff Player 1 wins `sccSubgame`.
- `sccSubgame_player0Wins_iff`: local SCC winning region matches global winning region when all
  strictly downstream SCCs are already resolved.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-! ### Priority Sorting & List Lookup Helpers -/

/-- Insert `x` into a strictly descending duplicate-free list. -/
@[expose] def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
      if x > y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertDesc x ys

/-- Computably sort and deduplicate a list of natural numbers in strictly descending order. -/
@[expose] def sortDescDedup : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDescDedup xs)

private theorem mem_insertDesc (x z : ℕ) (l : List ℕ) :
    z ∈ insertDesc x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs with hgt heq
    · simp only [List.mem_cons]
    · subst heq; simp only [List.mem_cons, or_self_left]
    · simp only [List.mem_cons, ih]
      tauto

theorem mem_sortDescDedup (z : ℕ) (l : List ℕ) : z ∈ sortDescDedup l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortDescDedup]
  | cons x xs ih =>
    simp only [sortDescDedup, mem_insertDesc, List.mem_cons, ih]

private theorem pairwise_gt_insertDesc (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    (insertDesc x l).Pairwise (· > ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs with hgt heq
    · refine List.pairwise_cons.mpr ⟨?_, hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hgt
      · exact lt_trans (List.rel_of_pairwise_cons hl hmem) hgt
    · exact hl
    · have hlt : x < y := by omega
      have hys := (List.pairwise_cons.mp hl).2
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases (mem_insertDesc x z ys).mp hz with rfl | hmem
      · exact hlt
      · exact List.rel_of_pairwise_cons hl hmem

theorem pairwise_gt_sortDescDedup (l : List ℕ) : (sortDescDedup l).Pairwise (· > ·) := by
  induction l with
  | nil => simp [sortDescDedup]
  | cons x xs ih => exact pairwise_gt_insertDesc x ih

theorem strictAnti_sortDescDedup (l : List ℕ) :
    StrictAnti (fun j : Fin (sortDescDedup l).length => (sortDescDedup l)[j]) := by
  intro i j hij
  exact List.pairwise_iff_getElem.mp (pairwise_gt_sortDescDedup l) i.1 j.1 i.2 j.2 hij

theorem nodup_sortDescDedup (l : List ℕ) : (sortDescDedup l).Nodup :=
  (pairwise_gt_sortDescDedup l).imp fun h => ne_of_gt h

theorem length_sortDescDedup_eq_card (l : List ℕ) :
    (sortDescDedup l).length = l.toFinset.card := by
  have heq : (sortDescDedup l).toFinset = l.toFinset := by
    ext z; simp [mem_sortDescDedup]
  rw [← heq, List.toFinset_card_of_nodup (nodup_sortDescDedup l)]

/-- Find the index of `w` inside `C : List (Fin N)`. -/
@[expose] def lookupInList {N : ℕ} : (C : List (Fin N)) → Fin N → Option (Fin C.length)
  | [], _ => none
  | c :: cs, w =>
      if w = c then some ⟨0, Nat.succ_pos _⟩
      else (lookupInList cs w).map Fin.succ

theorem lookupInList_eq_some {N : ℕ} {C : List (Fin N)} {w : Fin N} {j : Fin C.length}
    (h : lookupInList C w = some j) : C[j.1] = w := by
  induction C with
  | nil => exact Fin.elim0 j
  | cons c cs ih =>
    simp only [lookupInList] at h
    split_ifs at h with hwc
    · injection h with hj; subst hj; exact hwc.symm
    · cases hlu : lookupInList cs w with
      | none => rw [hlu] at h; cases h
      | some j' =>
        rw [hlu] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hlu

theorem lookupInList_eq_none_iff {N : ℕ} {C : List (Fin N)} {w : Fin N} :
    lookupInList C w = none ↔ w ∉ C := by
  induction C with
  | nil => simp [lookupInList]
  | cons c cs ih =>
    simp only [lookupInList, List.mem_cons, not_or]
    split_ifs with hwc
    · simp [hwc]
    · simp only [Option.map_eq_none_iff, ih, hwc, not_false_eq_true, true_and]

theorem lookupInList_getElem_nat {N : ℕ} {C : List (Fin N)} (hnd : C.Nodup)
    (j : ℕ) (hj : j < C.length) :
    lookupInList C (C[j]'hj) = some ⟨j, hj⟩ := by
  induction C generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    obtain ⟨hc_not, hnd_cs⟩ := List.nodup_cons.mp hnd
    cases j with
    | zero => simp [lookupInList]
    | succ j' =>
      have hj' : j' < cs.length := by simpa using hj
      have hne : cs[j']'hj' ≠ c := fun heq => hc_not (heq ▸ List.getElem_mem hj')
      simp only [List.getElem_cons_succ, lookupInList, hne, ↓reduceIte, ih hnd_cs j' hj']
      rfl

theorem lookupInList_getElem {N : ℕ} {C : List (Fin N)} (hnd : C.Nodup) (i : Fin C.length) :
    lookupInList C C[i] = some i :=
  lookupInList_getElem_nat hnd i.1 i.2

/-! ### Local SCC Parity Games and Polarity Duality -/

/-- Local parity game on SCC `C` (size `m = C.length`) augmented with two even-priority dead-end
sinks: `m` (`sink0`, won by Player 0) and `m + 1` (`sink1`, won by Player 1). -/
@[expose, simps] def sccSubgame {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) : FinParityGame (C.length + 2) where
  owner v :=
    if h : v.1 < C.length then G.owner C[v.1]
    else if v.1 = C.length then .one
    else .zero
  prio v :=
    if h : v.1 < C.length then G.prio C[v.1]
    else 0
  adj v :=
    if h : v.1 < C.length then
      (G.adj C[v.1]).map fun w =>
        match lookupInList C w with
        | some j => ⟨j.1, by omega⟩
        | none => if win w then ⟨C.length, by omega⟩ else ⟨C.length + 1, by omega⟩
    else []

/-- Polarity-flipped local parity game on SCC `C`: swaps owners and increments priorities by `1`
inside `C`, while keeping both dead-end sinks at even priority `0`. -/
@[expose, simps] def sccDualSubgame {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) : FinParityGame (C.length + 2) where
  owner v :=
    if h : v.1 < C.length then (G.owner C[v.1]).opp
    else if v.1 = C.length then .zero
    else .one
  prio v :=
    if h : v.1 < C.length then G.prio C[v.1] + 1
    else 0
  adj v := (sccSubgame G win C).adj v

private theorem sum_map_finRange_getElem {α : Type*} (l : List α) (f : α → ℕ) :
    ((List.finRange l.length).map fun i => f l[i.1]).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
      Fin.val_zero, List.getElem_cons_zero]
    exact congrArg (f a + ·) (by simpa [Function.comp_def] using ih)

theorem sccSubgame_numEdges {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) :
    (sccSubgame G win C).numEdges = (C.map fun u => (G.adj u).length).sum := by
  rw [FinParityGame.numEdges_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hs0 : ((sccSubgame G win C).adj ⟨C.length, by omega⟩).length = 0 := by
    simp [sccSubgame]
  have hs1 : ((sccSubgame G win C).adj ⟨C.length + 1, by omega⟩).length = 0 := by
    simp [sccSubgame]
  change (∑ i : Fin C.length, ((sccSubgame G win C).adj ⟨i.1, by omega⟩).length) +
      ((sccSubgame G win C).adj ⟨C.length, by omega⟩).length +
      ((sccSubgame G win C).adj ⟨C.length + 1, by omega⟩).length = _
  rw [hs0, hs1, add_zero, add_zero]
  have hinner : ∀ i : Fin C.length,
      ((sccSubgame G win C).adj ⟨i.1, by omega⟩).length = (G.adj C[i.1]).length := fun i => by
    simp [sccSubgame, i.2]
  simp_rw [hinner]
  rw [Fin.sum_univ_def]
  exact sum_map_finRange_getElem C fun u => (G.adj u).length

theorem sccDualSubgame_numEdges {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) :
    (sccDualSubgame G win C).numEdges = (C.map fun u => (G.adj u).length).sum := by
  simpa [FinParityGame.numEdges_eq_sum, sccDualSubgame] using sccSubgame_numEdges G win C

theorem sccDualSubgame_player0Wins_iff {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (v : Fin (C.length + 2)) :
    PlayerWinsOn (sccDualSubgame G win C).toParityGame.toGame .zero {v} ↔
      PlayerWinsOn (sccSubgame G win C).toParityGame.toGame .one {v} := by
  have howner : ∀ u, (sccDualSubgame G win C).owner u = ((sccSubgame G win C).owner u).opp := by
    intro u; simp only [sccDualSubgame, sccSubgame]; split_ifs <;> rfl
  have howner_zero_iff : ∀ u,
      (sccDualSubgame G win C).owner u = .zero ↔ (sccSubgame G win C).owner u = .one := fun u => by
    rw [howner u]; cases (sccSubgame G win C).owner u <;> simp
  have hident : ∀ π : Play (sccDualSubgame G win C).toParityGame.toGame.arena,
      (sccDualSubgame G win C).toParityGame.toGame.PlayerWinsPlay .zero π ↔
      (sccSubgame G win C).toParityGame.toGame.PlayerWinsPlay .one
        (match π with
         | Play.finite verts hne hstep hdead => Play.finite verts hne hstep hdead
         | Play.infinite seq hstep => Play.infinite seq hstep) := by
    intro π
    cases π with
    | finite verts hne hstep hdead =>
      change (sccDualSubgame G win C).owner (verts.getLast hne) = .one ↔
        (sccSubgame G win C).owner (verts.getLast hne) = .zero
      rw [howner]
      cases (sccSubgame G win C).owner (verts.getLast hne) <;> simp
    | infinite seq hstep =>
      have hstay : ∀ i, (seq i).1 < C.length := fun i => by
        have hstep_i : seq (i + 1) ∈ (sccSubgame G win C).adj (seq i) := hstep i
        by_contra hge
        simp only [sccSubgame, hge, ↓reduceDIte, List.not_mem_nil] at hstep_i
      have hprio_eq : ∀ i, (sccDualSubgame G win C).prio (seq i) =
          (sccSubgame G win C).prio (seq i) + 1 := fun i => by
        simp [sccDualSubgame, sccSubgame, hstay i]
      change seq ∈ MaxParityWin (sccDualSubgame G win C).prio ↔
        seq ∉ MaxParityWin (sccSubgame G win C).prio
      rw [mem_maxParityWin_iff_of_bdd (sccDualSubgame G win C).prio_le_maxPrio,
        not_mem_maxParityWin_iff_of_bdd (sccSubgame G win C).prio_le_maxPrio]
      constructor
      · rintro ⟨p, hp_ev, hfreq, hev⟩
        have hp_pos : 0 < p := by
          obtain ⟨i, _, hi⟩ := Filter.frequently_atTop.mp hfreq 0
          rw [hprio_eq i] at hi; omega
        refine ⟨p - 1, ?_, ?_, ?_⟩
        · rcases hp_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · exact hfreq.mono fun i hi => by rw [hprio_eq i] at hi; omega
        · exact hev.mono fun i hi => by rw [hprio_eq i] at hi; omega
      · rintro ⟨p, hp_odd, hfreq, hev⟩
        refine ⟨p + 1, ?_, ?_, ?_⟩
        · rcases hp_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        · exact hfreq.mono fun i hi => by rw [hprio_eq i, hi]
        · exact hev.mono fun i hi => by rw [hprio_eq i]; omega
  constructor
  · rintro ⟨f, hfS, hfW⟩
    refine ⟨f, ?_, ?_⟩
    · intro hist u hp ho hnd
      exact hfS hist u ⟨hp.1, hp.2.1, fun i hi ho' => hp.2.2 i hi ((howner_zero_iff _).mp ho')⟩
        ((howner_zero_iff u).mpr ho) hnd
    · intro π hst hc
      let π' : Play (sccDualSubgame G win C).toParityGame.toGame.arena :=
        match π with
        | Play.finite verts hne hstep hdead => Play.finite verts hne hstep hdead
        | Play.infinite seq hstep => Play.infinite seq hstep
      have hwin' : (sccDualSubgame G win C).toParityGame.toGame.PlayerWinsPlay .zero π' := by
        apply hfW π'
        · cases π <;> exact hst
        · cases π with
          | finite _ _ _ _ => intro i hi ho'; exact hc i hi ((howner_zero_iff _).mp ho')
          | infinite _ _ => intro i ho'; exact hc i ((howner_zero_iff _).mp ho')
      have := (hident π').mp hwin'
      cases π <;> exact this
  · rintro ⟨f, hfS, hfW⟩
    refine ⟨f, ?_, ?_⟩
    · intro hist u hp ho hnd
      exact hfS hist u ⟨hp.1, hp.2.1, fun i hi ho' => hp.2.2 i hi ((howner_zero_iff _).mpr ho')⟩
        ((howner_zero_iff u).mp ho) hnd
    · intro π hst hc
      let π' : Play (sccSubgame G win C).toParityGame.toGame.arena :=
        match π with
        | Play.finite verts hne hstep hdead => Play.finite verts hne hstep hdead
        | Play.infinite seq hstep => Play.infinite seq hstep
      have hwin' : (sccSubgame G win C).toParityGame.toGame.PlayerWinsPlay .one π' := by
        apply hfW π'
        · cases π <;> exact hst
        · cases π with
          | finite _ _ _ _ => intro i hi ho'; exact hc i hi ((howner_zero_iff _).mpr ho')
          | infinite _ _ => intro i ho'; exact hc i ((howner_zero_iff _).mpr ho')
      cases π with
      | finite verts hne hstep hdead => exact (hident _).mpr hwin'
      | infinite seq hstep => exact (hident _).mpr hwin'

/-! ### Exact Local-to-Global Winning Region Equivalence on SCCs -/

private def sccGoodSink (m : ℕ) : Player → Fin (m + 2)
  | .zero => ⟨m, by omega⟩
  | .one => ⟨m + 1, by omega⟩

private def sccBadSink (m : ℕ) : Player → Fin (m + 2)
  | .zero => ⟨m + 1, by omega⟩
  | .one => ⟨m, by omega⟩

private def sccIsGood : Player → Bool → Bool
  | .zero, b => b
  | .one, b => !b

private noncomputable def sccExitTarget {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (σ : Player) (u : Fin N) : Option (Fin N) := by
  classical
  exact if h : ∃ w ∈ G.adj u, w ∉ C ∧ sccIsGood σ (win w) = true then some h.choose else none

private noncomputable def sccGlobStrat {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (σ : Player)
    (m_loc : MemorylessStrategy (Fin (C.length + 2)))
    (m_out : MemorylessStrategy (Fin N)) : MemorylessStrategy (Fin N) := fun u =>
  match lookupInList C u with
  | some j =>
      match m_loc ⟨j.1, by omega⟩ with
      | some v =>
          if hv : v.1 < C.length then some (C[v.1]'hv)
          else if v = sccGoodSink C.length σ then sccExitTarget G win C σ u
          else none
      | none => none
  | none => m_out u

private theorem playerWinsMemorylessOn_singleton {V : Type*} {G : Game V} {σ : Player} {W : Set V}
    (hm : PlayerWinsMemorylessOn G σ W) {v : V} (hv : v ∈ W) :
    PlayerWinsOn G σ {v} := by
  obtain ⟨m, hmS, hmW⟩ := hm
  refine ⟨m.toStrategy, ?_, ?_⟩
  · intro hist u hp ho hnd
    have h0 : (hist ++ [u])[0] = v := hp.1
    exact hmS hist u ⟨h0.symm ▸ hv, hp.2.1, hp.2.2⟩ ho hnd
  · intro π hst hc
    have h0 : π.start = v := hst
    exact hmW π (h0.symm ▸ hv) hc

private theorem sccSubgame_proj_edge {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (σ : Player) (j : Fin C.length) (w : Fin N) (hw : w ∈ G.adj C[j.1]) :
    match lookupInList C w with
    | some k => (sccSubgame G win C).toParityGame.arena.edge ⟨j.1, by omega⟩ ⟨k.1, by omega⟩
    | none => (sccSubgame G win C).toParityGame.arena.edge ⟨j.1, by omega⟩
        (if sccIsGood σ (win w) = true then sccGoodSink C.length σ else sccBadSink C.length σ) := by
  have hmem : (match lookupInList C w with
      | some k => (⟨k.1, by omega⟩ : Fin (C.length + 2))
      | none => if win w then ⟨C.length, by omega⟩ else ⟨C.length + 1, by omega⟩) ∈
      (sccSubgame G win C).adj ⟨j.1, by omega⟩ := by
    simp only [sccSubgame, j.2, ↓reduceDIte]
    exact List.mem_map_of_mem hw
  cases hlu : lookupInList C w with
  | some k =>
    simp only [hlu] at hmem
    exact hmem
  | none =>
    simp only [hlu] at hmem
    cases σ <;> cases hww : win w <;>
      simpa [sccIsGood, sccGoodSink, sccBadSink, hww] using hmem

private theorem sccGlobStrat_inside {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup) (σ : Player)
    (m_loc : MemorylessStrategy (Fin (C.length + 2)))
    (m_out : MemorylessStrategy (Fin N))
    (j : Fin C.length) (w : Fin N)
    (hm : sccGlobStrat G win C σ m_loc m_out C[j.1] = some w) :
    match lookupInList C w with
    | some k => m_loc ⟨j.1, by omega⟩ = some ⟨k.1, by omega⟩
    | none => m_loc ⟨j.1, by omega⟩ = some (sccGoodSink C.length σ) ∧
        sccIsGood σ (win w) = true := by
  have hlu_j : lookupInList C C[j.1] = some j := lookupInList_getElem_nat hnd j.1 j.2
  simp only [sccGlobStrat, hlu_j] at hm
  cases hml : m_loc ⟨j.1, by omega⟩ with
  | none => rw [hml] at hm; cases hm
  | some v =>
    rw [hml] at hm
    dsimp only at hm
    split_ifs at hm with hv hvg
    · injection hm with hw; subst hw
      have hlu_v : lookupInList C (C[v.1]'hv) = some ⟨v.1, hv⟩ :=
        lookupInList_getElem_nat hnd v.1 hv
      simp only [hlu_v]
    · subst hvg
      dsimp only [sccExitTarget] at hm
      split_ifs at hm with hex
      injection hm with hw; subst hw
      have hspec := hex.choose_spec
      simp only [lookupInList_eq_none_iff.mpr hspec.2.1, true_and]
      exact hspec.2.2

private theorem badSink_reach_contradiction {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (σ : Player) (i : Fin C.length)
    (m_loc : MemorylessStrategy (Fin (C.length + 2)))
    (hm_loc : IsWinningStrategyOn (sccSubgame G win C).toParityGame.toGame σ m_loc.toStrategy
      {⟨i.1, by omega⟩})
    (l' : List (Fin (C.length + 2))) (hne' : l' ≠ [])
    (hpref : IsConformPrefix (sccSubgame G win C).toParityGame.toGame.arena σ m_loc.toStrategy
      {⟨i.1, by omega⟩} l'.dropLast (l'.getLast hne'))
    (hed : (sccSubgame G win C).toParityGame.arena.edge (l'.getLast hne')
      (sccBadSink C.length σ))
    (hconf_last : (sccSubgame G win C).owner (l'.getLast hne') = σ →
      m_loc (l'.getLast hne') = some (sccBadSink C.length σ)) : False := by
  let bS := sccBadSink C.length σ
  have hbad_own : (sccSubgame G win C).owner bS = σ := by
    cases σ <;> simp [bS, sccBadSink, sccSubgame]
  have hbad_dead : (sccSubgame G win C).toParityGame.toGame.arena.IsDeadEnd bS := by
    intro x hx; cases σ <;> simp [bS, sccBadSink,
      sccSubgame] at hx
  have hconcat : l'.dropLast ++ [l'.getLast hne'] = l' := List.dropLast_append_getLast hne'
  simp only [isConformPrefix_iff, hconcat] at hpref
  have hstep_full : ∀ t (ht : t + 1 < (l' ++ [bS]).length),
      (sccSubgame G win C).toParityGame.toGame.arena.edge ((l' ++ [bS])[t]'(by omega))
        ((l' ++ [bS])[t + 1]'ht) := by
    intro t ht
    simp only [List.length_append, List.length_singleton] at ht
    by_cases hlt : t + 1 < l'.length
    · rw [List.getElem_append_left (by omega : t < l'.length), List.getElem_append_left hlt]
      exact hpref.2.1 t hlt
    · have ht_eq : t = l'.length - 1 := by omega
      have h1 : (l' ++ [bS])[t]'(by omega) = l'.getLast hne' := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1
      have h2 : (l' ++ [bS])[t + 1]'(by simp; omega) = bS := by
        rw [List.getElem_append_right (by omega)]
        simp [ht_eq, Nat.sub_add_cancel (List.length_pos_of_ne_nil hne')]
      rw [h1, h2]; exact hed
  have hconf_full : IsConformPlay (sccSubgame G win C).toParityGame.toGame.arena σ
      m_loc.toStrategy (Play.finite (l' ++ [bS]) (by simp) hstep_full
        (by rw [List.getLast_append_singleton]; exact hbad_dead)) := by
    intro t ht ho'
    simp only [List.length_append, List.length_singleton] at ht
    simp only [MemorylessStrategy.toStrategy_apply]
    by_cases hlt : t + 1 < l'.length
    · rw [List.getElem_append_left (by omega : t < l'.length)] at ho' ⊢
      rw [List.getElem_append_left hlt]
      simpa [MemorylessStrategy.toStrategy_apply] using hpref.2.2 t hlt ho'
    · have ht_eq : t = l'.length - 1 := by omega
      have h1 : (l' ++ [bS])[t]'(by omega) = l'.getLast hne' := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1
      have h2 : (l' ++ [bS])[t + 1]'(by simp; omega) = bS := by
        rw [List.getElem_append_right (by omega)]
        simp [ht_eq, Nat.sub_add_cancel (List.length_pos_of_ne_nil hne')]
      rw [h1] at ho' ⊢; rw [h2]; exact hconf_last ho'
  have hst_full : (Play.finite (l' ++ [bS]) (by simp) hstep_full
      (by rw [List.getLast_append_singleton]; exact hbad_dead)).start ∈
      ({⟨i.1, by omega⟩} : Set _) := by
    change (l' ++ [bS]).head _ = ⟨i.1, by omega⟩
    rw [List.head_append_of_ne_nil hne', List.head_eq_getElem_zero]
    exact hpref.1
  have hwin_full := hm_loc.2 _ hst_full hconf_full
  have hown_last : (sccSubgame G win C).owner ((l' ++ [bS]).getLast (by simp)) = σ.opp := by
    cases σ <;> exact hwin_full
  rw [List.getLast_append_singleton, hbad_own] at hown_last
  cases σ <;> cases hown_last

private theorem sccGlobStrat_lift_prefix {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup) (σ : Player) (i : Fin C.length)
    (m_loc : MemorylessStrategy (Fin (C.length + 2)))
    (m_out : MemorylessStrategy (Fin N))
    (l : List (Fin N)) (hne : l ≠ []) (hhd : l.head hne = C[i.1])
    (hstep : ∀ t (ht : t + 1 < l.length), l[t + 1]'ht ∈ G.adj (l[t]'(by omega)))
    (hconf : ∀ t (ht : t + 1 < l.length), G.owner (l[t]'(by omega)) = σ →
      sccGlobStrat G win C σ m_loc m_out (l[t]'(by omega)) = some (l[t + 1]'ht))
    (hallC : ∀ t (ht : t < l.length), l[t]'ht ∈ C) :
    ∃ l' : List (Fin (C.length + 2)), ∃ hne' : l' ≠ [],
      ∃ hlen : l'.length = l.length,
      (∀ t (ht : t < l.length), ∃ hlt : (l'[t]'(hlen.symm ▸ ht)).1 < C.length,
        C[(l'[t]'(hlen.symm ▸ ht)).1]'hlt = l[t]'ht) ∧
      IsConformPrefix (sccSubgame G win C).toParityGame.toGame.arena σ m_loc.toStrategy
        {⟨i.1, by omega⟩} l'.dropLast (l'.getLast hne') := by
  let l' : List (Fin (C.length + 2)) := l.map fun u =>
    match lookupInList C u with
    | some j => ⟨j.1, by omega⟩
    | none => sccGoodSink C.length σ
  have hne' : l' ≠ [] := by simp [l', hne]
  have hlen : l'.length = l.length := List.length_map _
  have hget : ∀ t (ht : t < l.length), ∃ hlt : (l'[t]'(hlen.symm ▸ ht)).1 < C.length,
      C[(l'[t]'(hlen.symm ▸ ht)).1]'hlt = l[t]'ht := by
    intro t ht
    cases hlu : lookupInList C (l[t]'ht) with
    | none => exact absurd (hallC t ht) (lookupInList_eq_none_iff.mp hlu)
    | some j =>
      refine ⟨by simp [l', hlu, j.2], ?_⟩
      simpa [l', hlu] using lookupInList_eq_some hlu
  refine ⟨l', hne', hlen, hget, ?_⟩
  simp only [isConformPrefix_iff, List.dropLast_append_getLast hne']
  refine ⟨?_, ?_, ?_⟩
  · have h0 : l[0]'(List.length_pos_of_ne_nil hne) = C[i.1] := by
      rw [← List.head_eq_getElem_zero hne]; exact hhd
    have hlu0 : lookupInList C (l[0]'(List.length_pos_of_ne_nil hne)) = some i := by
      rw [h0]; exact lookupInList_getElem_nat hnd i.1 i.2
    change l'[0]'(by rw [hlen]; exact List.length_pos_of_ne_nil hne) = ⟨i.1, by omega⟩
    simp [l', hlu0]
  · intro t ht
    have ht_l : t + 1 < l.length := by omega
    obtain ⟨hlt_t, heq_t⟩ := hget t (by omega)
    obtain ⟨hlt_t1, heq_t1⟩ := hget (t + 1) ht_l
    have hed := hstep t ht_l; rw [← heq_t] at hed
    have hp := sccSubgame_proj_edge G win C σ ⟨(l'[t]'(by omega)).1, hlt_t⟩ (l[t + 1]'ht_l) hed
    have hlu1 : lookupInList C (l[t + 1]'ht_l) = some ⟨(l'[t + 1]'ht).1, hlt_t1⟩ := by
      rw [← heq_t1]; exact lookupInList_getElem_nat hnd _ hlt_t1
    simpa [hlu1] using hp
  · intro t ht ho
    have ht_l : t + 1 < l.length := by omega
    obtain ⟨hlt_t, heq_t⟩ := hget t (by omega)
    obtain ⟨hlt_t1, heq_t1⟩ := hget (t + 1) ht_l
    have hoG : G.owner (C[(l'[t]'(by omega)).1]'hlt_t) = σ := by
      simpa [ sccSubgame, hlt_t] using ho
    have hmg := hconf t ht_l (by rwa [← heq_t])
    rw [← heq_t] at hmg
    have hmi := sccGlobStrat_inside G win C hnd σ m_loc m_out
      ⟨(l'[t]'(by omega)).1, hlt_t⟩ (l[t + 1]'ht_l) hmg
    have hlu1 : lookupInList C (l[t + 1]'ht_l) = some ⟨(l'[t + 1]'ht).1, hlt_t1⟩ := by
      rw [← heq_t1]; exact lookupInList_getElem_nat hnd _ hlt_t1
    simpa [hlu1, MemorylessStrategy.toStrategy_apply] using hmi

private theorem sccGlobStrat_exit_good {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup) (σ : Player) (i : Fin C.length)
    (m_loc : MemorylessStrategy (Fin (C.length + 2)))
    (hm_loc : IsWinningStrategyOn (sccSubgame G win C).toParityGame.toGame σ m_loc.toStrategy
      {⟨i.1, by omega⟩})
    (m_out : MemorylessStrategy (Fin N))
    (l : List (Fin N)) (hne : l ≠ []) (w : Fin N) (hhd : l.head hne = C[i.1])
    (hstep : ∀ t (ht : t + 1 < l.length), l[t + 1]'ht ∈ G.adj (l[t]'(by omega)))
    (hconf : ∀ t (ht : t + 1 < l.length), G.owner (l[t]'(by omega)) = σ →
      sccGlobStrat G win C σ m_loc m_out (l[t]'(by omega)) = some (l[t + 1]'ht))
    (hallC : ∀ t (ht : t < l.length), l[t]'ht ∈ C)
    (hwe : w ∈ G.adj (l.getLast hne)) (hwnot : w ∉ C)
    (hconf_last : G.owner (l.getLast hne) = σ →
      sccGlobStrat G win C σ m_loc m_out (l.getLast hne) = some w) :
    sccIsGood σ (win w) = true := by
  obtain ⟨l', hne', hlen, hget, hpref⟩ :=
    sccGlobStrat_lift_prefix G win C hnd σ i m_loc m_out l hne hhd hstep hconf hallC
  have hlast_idx : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)
  obtain ⟨hlt_last, heq_last⟩ := hget (l.length - 1) hlast_idx
  have hlast_eq : l.getLast hne = C[(l'[l.length - 1]'(by omega)).1]'hlt_last := by
    rw [List.getLast_eq_getElem, heq_last]
  have hlast'_eq : l'.getLast hne' = l'[l.length - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  by_cases ho : G.owner (l.getLast hne) = σ
  · have hmg := hconf_last ho; rw [hlast_eq] at hmg
    have hmi := sccGlobStrat_inside G win C hnd σ m_loc m_out
      ⟨(l'[l.length - 1]'(by omega)).1, hlt_last⟩ w hmg
    rw [lookupInList_eq_none_iff.mpr hwnot] at hmi; exact hmi.2
  · by_contra hnotgood
    have hwe' : w ∈ G.adj (C[(l'[l.length - 1]'(by omega)).1]'hlt_last) := by rwa [← hlast_eq]
    have hed := sccSubgame_proj_edge G win C σ ⟨(l'[l.length - 1]'(by omega)).1, hlt_last⟩ w hwe'
    rw [lookupInList_eq_none_iff.mpr hwnot] at hed
    simp only [hnotgood, ↓reduceIte] at hed
    exact badSink_reach_contradiction G win C σ i m_loc hm_loc l' hne' hpref
      (by rwa [hlast'_eq]) (fun ho' => by
        rw [hlast'_eq] at ho'
        have hoG : G.owner (l.getLast hne) = σ := by
          rw [hlast_eq]; simpa [sccSubgame, hlt_last] using ho'
        exact absurd hoG ho)

private theorem sccGlobStrat_list_exit {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup) (σ : Player) (i : Fin C.length)
    (Wσ : Set (Fin N))
    (hgood_Wσ : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C → sccIsGood σ (win w) = true → w ∈ Wσ)
    (hno_reenter : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      ∀ z, Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj) w z → z ∉ C)
    (m_loc : MemorylessStrategy (Fin (C.length + 2)))
    (hm_loc : IsWinningStrategyOn (sccSubgame G win C).toParityGame.toGame σ m_loc.toStrategy
      {⟨i.1, by omega⟩})
    (m_out : MemorylessStrategy (Fin N))
    (verts : List (Fin N)) (hne : verts ≠ []) (hhd : verts.head hne = C[i.1])
    (hstep : ∀ t (ht : t + 1 < verts.length), verts[t + 1]'ht ∈ G.adj (verts[t]'(by omega)))
    (hconf : ∀ t (ht : t + 1 < verts.length), G.owner (verts[t]'(by omega)) = σ →
      sccGlobStrat G win C σ m_loc m_out (verts[t]'(by omega)) = some (verts[t + 1]'ht))
    (hnotall : ¬ ∀ t (ht : t < verts.length), verts[t]'ht ∈ C) :
    ∃ t₀ : ℕ, ∃ ht₀ : t₀ < verts.length,
      verts[t₀]'ht₀ ∈ Wσ ∧ ∀ k (hk : t₀ + k < verts.length), verts[t₀ + k]'hk ∉ C := by
  push Not at hnotall
  let S := Finset.univ.filter fun t : Fin verts.length => verts[t.1] ∉ C
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hn⟩ := hnotall
    exact ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
  let t₀ := S.min' hSne
  have ht₀_not : verts[t₀.1] ∉ C := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have ht₀_pos : 0 < t₀.1 := by
    by_contra h0
    have ht0 : t₀.1 = 0 := by omega
    have h0_eq : verts[t₀.1] = C[i.1] := by
      have hhead : verts[0]'(List.length_pos_of_ne_nil hne) = C[i.1] := by
        rw [← List.head_eq_getElem_zero hne]; exact hhd
      simpa [ht0] using hhead
    exact ht₀_not (h0_eq ▸ List.getElem_mem i.2)
  let pref := verts.take t₀.1
  have hpref_len : pref.length = t₀.1 := List.length_take_of_le (by omega)
  have hpref_ne : pref ≠ [] := by intro he; simp [he] at hpref_len; omega
  have hpref_C : ∀ t (ht : t < pref.length), pref[t]'ht ∈ C := fun t ht => by
    by_contra hn
    have hmem : (⟨t, by omega⟩ : Fin verts.length) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pref] using hn⟩
    exact Nat.not_le_of_lt (show t < t₀.1 by omega) (Finset.min'_le S ⟨t, by omega⟩ hmem)
  have hpref_last : pref.getLast hpref_ne = verts[t₀.1 - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [pref, hpref_len]
  have hstep_exit : verts[t₀.1] ∈ G.adj (verts[t₀.1 - 1]'(by omega)) := by
    simpa [Nat.sub_add_cancel ht₀_pos] using hstep (t₀.1 - 1) (by omega)
  have hgood : sccIsGood σ (win verts[t₀.1]) = true :=
    sccGlobStrat_exit_good G win C hnd σ i m_loc hm_loc m_out pref hpref_ne verts[t₀.1]
      (by rw [List.head_eq_getElem_zero]; simpa [pref, ← List.head_eq_getElem_zero hne] using hhd)
      (fun t ht => by simpa [pref, List.getElem_take] using hstep t (by omega))
      (fun t ht ho' => by
        simpa [pref, List.getElem_take] using hconf t (by omega)
          (by simpa [pref, List.getElem_take] using ho'))
      hpref_C (by rw [hpref_last]; exact hstep_exit) ht₀_not
      (fun ho' => by
        rw [hpref_last] at ho' ⊢
        simpa [Nat.sub_add_cancel ht₀_pos] using hconf (t₀.1 - 1) (by omega) ho')
  have hprev_inC : verts[t₀.1 - 1]'(by omega) ∈ C := by
    rw [← hpref_last, List.getLast_eq_getElem]; exact hpref_C (pref.length - 1) (by omega)
  refine ⟨t₀.1, t₀.2, hgood_Wσ _ hprev_inC _ hstep_exit ht₀_not hgood, fun k hk => ?_⟩
  have hreach : Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj)
      verts[t₀.1] (verts[t₀.1 + k]'hk) := by
    clear hgood
    induction k with
    | zero => exact .refl
    | succ m ihm => exact (ihm (by omega)).tail (hstep (t₀.1 + m) (by omega))
  exact hno_reenter _ hprev_inC _ hstep_exit ht₀_not _ hreach

private theorem sccSubgame_playerWins_implies {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup)
    (hclosed : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      (win w = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {w}))
    (hno_reenter : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      ∀ z, Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj) w z → z ∉ C)
    (σ : Player) (i : Fin C.length)
    (hloc : PlayerWinsOn (sccSubgame G win C).toParityGame.toGame σ {⟨i.1, by omega⟩}) :
    PlayerWinsOn G.toParityGame.toGame σ {C[i.1]} := by
  classical
  obtain ⟨W₀, W₁, hunion, _, hm₀, hm₁⟩ :=
    parityGame_positional_determinacy G.toParityGame G.prio_le_maxPrio
  have hW₀_iff := mem_W₀_iff_playerWinsOn G.toParityGame hunion hm₀ hm₁
  let Wσ : Set (Fin N) := match σ with | .zero => W₀ | .one => W₁
  have hm_out_ex : ∃ m_out : MemorylessStrategy (Fin N),
      IsWinningStrategyOn G.toParityGame.toGame σ m_out.toStrategy Wσ := by
    cases σ with
    | zero => exact hm₀
    | one => exact hm₁
  obtain ⟨m_out, hm_out⟩ := hm_out_ex
  have hgood_Wσ : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C → sccIsGood σ (win w) = true → w ∈ Wσ := by
    intro u hu w hw hwnot hgw
    have h0 := hclosed u hu w hw hwnot
    cases σ with
    | zero => exact (hW₀_iff w).mpr (h0.mp hgw)
    | one =>
      have hfalse : win w = false := by simpa [sccIsGood] using hgw
      have hnot0 : ¬ PlayerWinsOn G.toParityGame.toGame .zero {w} := by rw [← h0, hfalse]; simp
      rcases Set.mem_union _ _ _ |>.mp (hunion.symm ▸ Set.mem_univ w) with hw0 | hw1
      · exact absurd ((hW₀_iff w).mp hw0) hnot0
      · exact hw1
  obtain ⟨m_loc, hm_loc⟩ :=
    (playerWinsOn_iff_memoryless_of_bdd (sccSubgame G win C).toParityGame
      (sccSubgame G win C).prio_le_maxPrio σ ⟨i.1, by omega⟩).mp hloc
  let m_glob := sccGlobStrat G win C σ m_loc m_out
  refine playerWinsMemorylessOn_singleton (W := {C[i.1]}) ⟨m_glob, ?_, ?_⟩ rfl
  · intro hist u hp ho hnd_u
    by_cases hallC : ∀ t (ht : t < (hist ++ [u]).length), (hist ++ [u])[t]'ht ∈ C
    · have hne : hist ++ [u] ≠ [] := by simp
      have hhd : (hist ++ [u]).head hne = C[i.1] := by rw [List.head_eq_getElem_zero]; exact hp.1
      obtain ⟨l', hne', hlen, hget, hpref⟩ :=
        sccGlobStrat_lift_prefix G win C hnd σ i m_loc m_out (hist ++ [u]) hne hhd
          hp.2.1 hp.2.2 hallC
      have hlast_idx : (hist ++ [u]).length - 1 < (hist ++ [u]).length :=
        Nat.sub_lt (by simp) (by omega)
      obtain ⟨hlt_last, heq_last⟩ := hget ((hist ++ [u]).length - 1) hlast_idx
      set idx_u := (l'[(hist ++ [u]).length - 1]'(by omega)).1
      have hu_eq : u = C[idx_u]'hlt_last := by
        have hgl : (hist ++ [u]).getLast hne = u := List.getLast_append_singleton hist
        rw [← hgl, List.getLast_eq_getElem]; exact heq_last.symm
      have hlast'_eq : l'.getLast hne' = ⟨idx_u, by omega⟩ := by
        apply Fin.ext
        rw [List.getLast_eq_getElem]
        change (l'[l'.length - 1]'_).1 = (l'[(hist ++ [u]).length - 1]'_).1
        simp only [hlen]
      have hnd_H : ¬ (sccSubgame G win C).toParityGame.toGame.arena.IsDeadEnd (l'.getLast hne')
        := by
        intro hdead
        obtain ⟨w, hw⟩ := not_forall.mp hnd_u; rw [not_not] at hw
        have hw' : w ∈ G.adj (C[idx_u]'hlt_last) := by rwa [← hu_eq]
        have hp_e := sccSubgame_proj_edge G win C σ ⟨idx_u, hlt_last⟩ w hw'
        cases hlu : lookupInList C w with
        | some k =>
          rw [hlu] at hp_e
          exact hdead ⟨k.1, by omega⟩ (by rw [hlast'_eq]; exact hp_e)
        | none =>
          rw [hlu] at hp_e
          exact hdead _ (by rw [hlast'_eq]; exact hp_e)
      have ho_H : (sccSubgame G win C).owner (l'.getLast hne') = σ := by
        rw [hlast'_eq]; simp only [sccSubgame, hlt_last, ↓reduceDIte]; rwa [← hu_eq]
      obtain ⟨v, hmv, hed_v⟩ := hm_loc.1 l'.dropLast (l'.getLast hne') hpref ho_H hnd_H
      change m_loc (l'.getLast hne') = some v at hmv
      have hlu_u : lookupInList C u = some ⟨idx_u, hlt_last⟩ := by
        rw [hu_eq]; exact lookupInList_getElem_nat hnd idx_u hlt_last
      have hmv' : m_loc ⟨idx_u, by omega⟩ = some v := by rwa [← hlast'_eq]
      have hed_v' : v ∈ (sccSubgame G win C).adj ⟨idx_u, by omega⟩ := by rwa [← hlast'_eq]
      by_cases hv : v.1 < C.length
      · have hwe : C[v.1]'hv ∈ G.adj u := by
          simp only [sccSubgame, hlt_last, ↓reduceDIte, List.mem_map] at hed_v'
          obtain ⟨w, hw, hweq⟩ := hed_v'
          cases hluw : lookupInList C w with
          | none =>
            rw [hluw] at hweq
            split_ifs at hweq <;> (have := congrArg Fin.val hweq; dsimp at this; omega)
          | some k =>
            rw [hluw] at hweq
            have hk : k.1 = v.1 := congrArg Fin.val hweq
            have hwk : C[v.1]'hv = w := by
              have := lookupInList_eq_some hluw; simpa [hk] using this
            rw [hu_eq, hwk]; exact hw
        refine ⟨C[v.1]'hv, ?_, hwe⟩
        simp only [MemorylessStrategy.toStrategy_apply, m_glob, sccGlobStrat, hlu_u, hmv', hv,
          ↓reduceDIte]
      · have hnotbad : v ≠ sccBadSink C.length σ := fun hvb =>
          badSink_reach_contradiction G win C σ i m_loc hm_loc l' hne' hpref
            (by rw [← hvb]; exact hed_v) (fun _ => by rw [← hvb]; exact hmv)
        have hvg : v = sccGoodSink C.length σ := by
          cases σ <;>
          · apply Fin.ext
            have hne_b : v.1 ≠ (sccBadSink C.length _).1 := fun h => hnotbad (Fin.ext h)
            simp only [sccGoodSink, sccBadSink] at hne_b ⊢; omega
        have hex : ∃ w ∈ G.adj u, w ∉ C ∧ sccIsGood σ (win w) = true := by
          simp only [sccSubgame, hlt_last, ↓reduceDIte, List.mem_map] at hed_v'
          obtain ⟨w, hw, hweq⟩ := hed_v'
          cases hluw : lookupInList C w with
          | some k => rw [hluw] at hweq; have := congrArg Fin.val hweq; dsimp at this; omega
          | none =>
            rw [hluw] at hweq
            refine ⟨w, hu_eq.symm ▸ hw, lookupInList_eq_none_iff.mp hluw, ?_⟩
            rw [hvg] at hweq
            cases σ <;> cases hww : win w <;> simp [sccIsGood, sccGoodSink, hww] at hweq ⊢
        have hv' : ¬ (sccGoodSink C.length σ).1 < C.length := hvg ▸ hv
        refine ⟨hex.choose, ?_, hex.choose_spec.1⟩
        simp only [MemorylessStrategy.toStrategy_apply, m_glob, sccGlobStrat, hlu_u, hmv', hvg, hv',
          ↓reduceDIte, ↓reduceIte, sccExitTarget, hex]
    · obtain ⟨t₀, ht₀, hw_Wσ, hall_out⟩ :=
        sccGlobStrat_list_exit G win C hnd σ i Wσ hgood_Wσ hno_reenter m_loc hm_loc m_out
          (hist ++ [u]) (by simp) (by rw [List.head_eq_getElem_zero]; exact hp.1)
          hp.2.1 hp.2.2 hallC
      let suff := (hist ++ [u]).drop t₀
      have hsuff_ne : suff ≠ [] := by
        intro he; have : suff.length = 0 := by simp [he]
        simp only [suff, List.length_drop] at this; omega
      have hsuff_last : suff.getLast hsuff_ne = u := by
        simp [suff]
      have hsuff_pref : IsConformPrefix G.toParityGame.toGame.arena σ m_out.toStrategy Wσ
          suff.dropLast u := by
        have hcat : suff.dropLast ++ [u] = suff := by
          rw [← hsuff_last, List.dropLast_append_getLast hsuff_ne]
        simp only [isConformPrefix_iff, hcat]
        refine ⟨by simpa [suff] using hw_Wσ, fun k hk => ?_, fun k hk hok => ?_⟩
        · simp only [suff, List.length_drop] at hk
          simpa [suff, List.getElem_drop, Nat.add_assoc] using hp.2.1 (t₀ + k) (by omega)
        · simp only [suff, List.length_drop] at hk
          have hnotC := hall_out k (by omega)
          have hmg := hp.2.2 (t₀ + k) (by omega) (by simpa [suff, List.getElem_drop] using hok)
          simp only [MemorylessStrategy.toStrategy_apply, m_glob, sccGlobStrat,
            lookupInList_eq_none_iff.mpr hnotC] at hmg
          simpa [suff, List.getElem_drop, Nat.add_assoc, MemorylessStrategy.toStrategy_apply]
            using hmg
      obtain ⟨w, hmw, hed⟩ := hm_out.1 suff.dropLast u hsuff_pref ho hnd_u
      have hu_notC : u ∉ C := by
        have hlen_hu : (hist ++ [u]).length = hist.length + 1 := by simp
        have hlt_k : t₀ + (hist.length - t₀) < (hist ++ [u]).length := by omega
        have hnot := hall_out (hist.length - t₀) hlt_k
        have hidx : t₀ + (hist.length - t₀) = hist.length := by omega
        have heq_u : (hist ++ [u])[t₀ + (hist.length - t₀)]'hlt_k = u := by
          simp [hidx]
        rwa [heq_u] at hnot
      exact ⟨w, by simpa [MemorylessStrategy.toStrategy_apply, m_glob, sccGlobStrat,
        lookupInList_eq_none_iff.mpr hu_notC] using hmw, hed⟩
  · intro π hst hc
    cases π with
    | finite verts hne hstep hdead =>
      by_cases hallC : ∀ t (ht : t < verts.length), verts[t]'ht ∈ C
      · obtain ⟨l', hne', hlen, hget, hpref⟩ :=
          sccGlobStrat_lift_prefix G win C hnd σ i m_loc m_out verts hne hst hstep hc hallC
        have hlast_idx : verts.length - 1 < verts.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)
        obtain ⟨hlt_last, heq_last⟩ := hget (verts.length - 1) hlast_idx
        set idx_u := (l'[verts.length - 1]'(by omega)).1
        have hlast_eq : verts.getLast hne = C[idx_u]'hlt_last := by
          rw [List.getLast_eq_getElem]; exact heq_last.symm
        have hlast'_eq : l'.getLast hne' = ⟨idx_u, by omega⟩ := by
          apply Fin.ext
          rw [List.getLast_eq_getElem]
          change (l'[l'.length - 1]'_).1 = (l'[verts.length - 1]'_).1
          simp only [hlen]
        have hdead' : (sccSubgame G win C).toParityGame.toGame.arena.IsDeadEnd (l'.getLast hne')
          := by
          intro v hv; rw [hlast'_eq] at hv
          change v ∈ (sccSubgame G win C).adj ⟨idx_u, by omega⟩ at hv
          simp only [sccSubgame, hlt_last, ↓reduceDIte, List.mem_map] at hv
          obtain ⟨w, hw, _⟩ := hv; exact hdead w (hlast_eq.symm ▸ hw)
        simp only [isConformPrefix_iff, List.dropLast_append_getLast hne'] at hpref
        have hwin' := hm_loc.2 (Play.finite l' hne' hpref.2.1 hdead')
            (by change l'.head hne' =
              ⟨i.1, by omega⟩; rw [List.head_eq_getElem_zero]; exact hpref.1)
            hpref.2.2
        have hown_h : (sccSubgame G win C).owner (l'.getLast hne') = σ.opp := by
          cases σ <;> exact hwin'
        rw [hlast'_eq] at hown_h
        have hown_g : G.owner (verts.getLast hne) = σ.opp := by
          rw [hlast_eq]; simpa [sccSubgame, hlt_last] using hown_h
        cases σ <;> exact hown_g
      · obtain ⟨t₀, ht₀, hw_Wσ, hall_out⟩ :=
          sccGlobStrat_list_exit G win C hnd σ i Wσ hgood_Wσ hno_reenter m_loc hm_loc m_out
            verts hne hst hstep hc hallC
        let suff := verts.drop t₀
        have hsuff_ne : suff ≠ [] := by
          intro he; have : suff.length = 0 := by simp [he]
          simp only [suff, List.length_drop] at this; omega
        have hsuff_last : suff.getLast hsuff_ne = verts.getLast hne := List.getLast_drop hsuff_ne
        let π_suff : Play G.toParityGame.toGame.arena :=
          Play.finite suff hsuff_ne
            (fun k hk => by
              simp only [suff, List.length_drop] at hk
              simpa [suff, List.getElem_drop, Nat.add_assoc] using hstep (t₀ + k) (by omega))
            (by rwa [hsuff_last])
        have hwin_suff := hm_out.2 π_suff
          (by change suff.head hsuff_ne ∈ Wσ; rw [List.head_eq_getElem_zero]
              simpa [suff] using hw_Wσ)
          (fun k hk hok => by
            simp only [suff, List.length_drop] at hk
            have hnotC := hall_out k (by omega)
            have hmg := hc (t₀ + k) (by omega) (by simpa [suff, List.getElem_drop] using hok)
            simp only [MemorylessStrategy.toStrategy_apply, m_glob, sccGlobStrat,
              lookupInList_eq_none_iff.mpr hnotC] at hmg
            simpa [suff, List.getElem_drop, Nat.add_assoc, MemorylessStrategy.toStrategy_apply]
            using hmg)
        have hwin' : G.toParityGame.arena.owner (suff.getLast hsuff_ne) = σ.opp := by
          cases σ <;> exact hwin_suff
        rw [hsuff_last] at hwin'
        cases σ <;> exact hwin'
    | infinite seq hstep =>
      by_cases hallC : ∀ t, seq t ∈ C
      · let seq' : ωSequence (Fin (C.length + 2)) :=
          ⟨fun t => match lookupInList C (seq t) with
            | some j => ⟨j.1, by omega⟩
            | none => sccGoodSink C.length σ⟩
        have hget : ∀ t, ∃ hlt : (seq' t).1 < C.length, C[(seq' t).1]'hlt = seq t := fun t => by
          cases hlu : lookupInList C (seq t) with
          | none => exact absurd (hallC t) (lookupInList_eq_none_iff.mp hlu)
          | some j =>
            have hseq't : seq' t = ⟨j.1, by omega⟩ := by
              change (match lookupInList C (seq t) with
                | some k => (⟨k.1, by omega⟩ : Fin (C.length + 2))
                | none => sccGoodSink C.length σ) = _
              rw [hlu]
            refine ⟨by rw [hseq't]; exact j.2, ?_⟩
            have hval : (seq' t).1 = j.1 := by rw [hseq't]
            simpa [hval] using lookupInList_eq_some hlu
        have hstep' : ∀ t, (sccSubgame G win C).toParityGame.arena.edge (seq' t) (seq' (t + 1)) :=
          fun t => by
            obtain ⟨hlt_t, heq_t⟩ := hget t; obtain ⟨hlt_t1, heq_t1⟩ := hget (t + 1)
            have hed := hstep t; rw [← heq_t] at hed
            have hp := sccSubgame_proj_edge G win C σ ⟨(seq' t).1, hlt_t⟩ (seq (t + 1)) hed
            have hlu1 : lookupInList C (seq (t + 1)) = some ⟨(seq' (t + 1)).1, hlt_t1⟩ := by
              rw [← heq_t1]; exact lookupInList_getElem_nat hnd _ hlt_t1
            simpa [hlu1] using hp
        have hconf' : IsConformPlay (sccSubgame G win C).toParityGame.toGame.arena σ
            m_loc.toStrategy (Play.infinite seq' hstep') := fun t ho => by
          obtain ⟨hlt_t, heq_t⟩ := hget t; obtain ⟨hlt_t1, heq_t1⟩ := hget (t + 1)
          have hmg := hc t (by
            rw [← heq_t]; simpa [ sccSubgame, hlt_t]
              using ho)
          rw [← heq_t] at hmg
          have hmi := sccGlobStrat_inside G win C hnd σ m_loc m_out
            ⟨(seq' t).1, hlt_t⟩ (seq (t + 1)) hmg
          have hlu1 : lookupInList C (seq (t + 1)) = some ⟨(seq' (t + 1)).1, hlt_t1⟩ := by
            rw [← heq_t1]; exact lookupInList_getElem_nat hnd _ hlt_t1
          simpa [hlu1, MemorylessStrategy.toStrategy_apply] using hmi
        have hwin' := hm_loc.2 (Play.infinite seq' hstep')
          (by change (match lookupInList C (seq 0) with
                | some k => (⟨k.1, by omega⟩ : Fin (C.length + 2))
                | none => sccGoodSink C.length σ) = ⟨i.1, by omega⟩
              have h0 : seq 0 = C[i.1] := hst
              have hlu0 : lookupInList C (seq 0) = some i := by
                rw [h0]; exact lookupInList_getElem_nat hnd i.1 i.2
              rw [hlu0])
          hconf'
        have hprio_eq : ∀ t, (sccSubgame G win C).prio (seq' t) = G.prio (seq t) := fun t => by
          obtain ⟨hlt_t, heq_t⟩ := hget t; simp [sccSubgame, hlt_t, heq_t]
        have hmap : seq'.map (sccSubgame G win C).prio = seq.map G.prio := by
          apply DFunLike.ext; intro t; exact hprio_eq t
        have hmax_iff : seq' ∈ MaxParityWin (sccSubgame G win C).prio ↔
          seq ∈ MaxParityWin G.prio := by
          simp only [mem_maxParityWin_iff, hmap]
        cases σ with
        | zero => exact hmax_iff.mp hwin'
        | one => exact fun h => hwin' (hmax_iff.mpr h)
      · push Not at hallC
        let t₀ := Nat.find hallC
        have ht₀_not : seq t₀ ∉ C := Nat.find_spec hallC
        have ht₀_min : ∀ t < t₀, seq t ∈ C := fun t ht => not_not.mp (Nat.find_min hallC ht)
        have ht₀_pos : 0 < t₀ := by
          by_contra h0
          have ht0 : t₀ = 0 := by omega
          have h0_eq : seq t₀ = C[i.1] := by rw [ht0]; exact hst
          exact ht₀_not (h0_eq ▸ List.getElem_mem i.2)
        let pref : List (Fin N) := (List.range t₀).map fun t => seq t
        have hpref_len : pref.length = t₀ := by simp [pref]
        have hpref_ne : pref ≠ [] := by intro he; simp [he] at hpref_len; omega
        have hpref_get : ∀ t (ht : t < pref.length), pref[t]'ht = seq t := fun t ht => by
          simp [pref]
        have hpref_last : pref.getLast hpref_ne = seq (t₀ - 1) := by
          rw [List.getLast_eq_getElem, hpref_get, hpref_len]
        have hstep_exit : seq t₀ ∈ G.adj (seq (t₀ - 1)) := by
          have hs := hstep (t₀ - 1)
          rw [Nat.sub_add_cancel ht₀_pos] at hs
          exact hs
        have hgood : sccIsGood σ (win (seq t₀)) = true :=
          sccGlobStrat_exit_good G win C hnd σ i m_loc hm_loc m_out pref hpref_ne (seq t₀)
            (by rw [List.head_eq_getElem_zero, hpref_get]; exact hst)
            (fun t ht => by rw [hpref_get, hpref_get]; exact hstep t)
            (fun t ht ho' => by rw [hpref_get] at ho' ⊢; rw [hpref_get]; exact hc t ho')
            (fun t ht => by rw [hpref_get]; exact ht₀_min t (by omega))
            (by rw [hpref_last]; exact hstep_exit) ht₀_not
            (fun ho' => by
              rw [hpref_last] at ho' ⊢
              have hc' := hc (t₀ - 1) ho'
              rw [Nat.sub_add_cancel ht₀_pos] at hc'
              exact hc')
        have hw_Wσ : seq t₀ ∈ Wσ :=
          hgood_Wσ _ (ht₀_min (t₀ - 1) (by omega)) _ hstep_exit ht₀_not hgood
        have hall_out : ∀ k, seq (t₀ + k) ∉ C := fun k => by
          have hreach : Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj)
              (seq t₀) (seq (t₀ + k)) := by
            induction k with
            | zero => exact .refl
            | succ m ihm => exact ihm.tail (hstep (t₀ + m))
          exact hno_reenter _ (ht₀_min (t₀ - 1) (by omega)) _ hstep_exit ht₀_not _ hreach
        let seq_suff : ωSequence (Fin N) := seq.drop t₀
        have hseq_suff : ∀ k, seq_suff k = seq (t₀ + k) := fun k => by
          change seq (k + t₀) = seq (t₀ + k)
          rw [Nat.add_comm]
        have hstep_suff : ∀ k, G.toParityGame.arena.edge (seq_suff k) (seq_suff (k + 1)) :=
          fun k => by
          rw [hseq_suff k, hseq_suff (k + 1), ← Nat.add_assoc]
          exact hstep (t₀ + k)
        have hwin_suff := hm_out.2 (Play.infinite seq_suff hstep_suff)
          (by change seq_suff 0 ∈ Wσ; rw [hseq_suff 0]; simpa using hw_Wσ)
          (fun k hok => by
            have hnotC := hall_out k
            rw [hseq_suff k] at hok
            have hmg := hc (t₀ + k) hok
            simp only [MemorylessStrategy.toStrategy_apply, m_glob, sccGlobStrat,
              lookupInList_eq_none_iff.mpr hnotC] at hmg
            change m_out (seq_suff k) = some (seq_suff (k + 1))
            rw [hseq_suff k, hseq_suff (k + 1), ← Nat.add_assoc]
            exact hmg)
        have hdrop_iff : seq_suff ∈ MaxParityWin G.prio ↔ seq ∈ MaxParityWin G.prio :=
          maxParityWin_drop_iff G.prio seq t₀
        cases σ with
        | zero => exact hdrop_iff.mp hwin_suff
        | one => exact fun h => hwin_suff (hdrop_iff.mpr h)

/-- Local SCC winning equivalence: when `win` is exact on all vertices outside `C` reachable in one
step from `C`, and no path leaving `C` can re-enter `C`, Player 0 wins `sccSubgame G win C` from
`i` iff Player 0 wins `G` from `C[i]`. -/
theorem sccSubgame_player0Wins_iff {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup)
    (hclosed : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      (win w = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {w}))
    (hno_reenter : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      ∀ z, Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj) w z → z ∉ C)
    (i : Fin C.length) :
    PlayerWinsOn (sccSubgame G win C).toParityGame.toGame .zero {⟨i.1, by omega⟩} ↔
      PlayerWinsOn G.toParityGame.toGame .zero {C[i.1]} := by
  constructor
  · exact sccSubgame_playerWins_implies G win C hnd hclosed hno_reenter .zero i
  · intro hG0
    by_contra hnot
    have hH1 : PlayerWinsOn (sccSubgame G win C).toParityGame.toGame .one {⟨i.1, by omega⟩} := by
      rcases parityGame_determined_vertex (sccSubgame G win C).toParityGame
          (sccSubgame G win C).prio_le_maxPrio ⟨i.1, by omega⟩ with h0 | h1
      · exact absurd h0 hnot
      · exact h1
    exact not_both_playerWinsOn hG0
      (sccSubgame_playerWins_implies G win C hnd hclosed hno_reenter .one i hH1)

end Papers.arxiv_1602_00912
