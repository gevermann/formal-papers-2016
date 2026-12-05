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

public import Papers.arxiv_1602_00912.SPMCore
public import CslibFrontier.Algorithms.Lean.DFS.SCC

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Cyclic-Pointer Small Progress Measures Solver

Implements Jurdziński's (2000) cyclic-pointer worklist Small Progress Measures algorithm
`spmSolve` on finite max-parity games (`FinParityGame N`), proving both exact winning-region
correctness and the verified elementary step-count bound
`5 * (N + G.numEdges) * (tupleMax cap + 1)` via a Banker's method potential invariant.

## Main definitions

- `SPMState`, `notifyPred`, `spmStep`, `spmPot`, `spmInit`, `spmLoop`, `spmSolve`.

## Main results

- `spmSolve_correct`: `(spmSolve G odds cap).1 v ≠ .top` iff Player 0 wins `G` from `v`.
- `spmSolve_steps_le`: `(spmSolve G odds cap).2 ≤ 5 * (N + G.numEdges) * (tupleMax cap + 1)`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-- State of the cyclic-pointer worklist Small Progress Measures solver. -/
structure SPMState (N : ℕ) {t : ℕ} (cap : Fin t → ℕ) where
  /-- Current progress-measure assignment. -/
  ρ : Fin N → SPMVal cap
  /-- Current candidate successor index in `G.adj u` for Player-0 vertices. -/
  ptr : Fin N → ℕ
  /-- Queue of vertices whose `ρ` increased and must notify their predecessors. -/
  liftQ : List (Fin N)
  /-- Queue of Player-0 vertices whose witness may have become stale. -/
  scanQ : List (Fin N)
  /-- Verified elementary operation counter. -/
  steps : ℕ

/-- Notify one predecessor `u` of a lifted vertex `w`. -/
@[expose] def notifyPred {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (w : Fin N) (st : SPMState N cap) (u : Fin N) : SPMState N cap :=
  match G.owner u with
  | .zero =>
      { st with scanQ := u :: st.scanQ, steps := st.steps + 1 }
  | .one =>
      let cand := prog odds cap (G.prio u) (st.ρ w)
      if st.ρ u < cand then
        { st with
          ρ := Function.update st.ρ u cand
          liftQ := u :: st.liftQ
          steps := st.steps + 1 }
      else
        { st with steps := st.steps + 1 }

/-- One outer iteration of the cyclic-pointer worklist SPM algorithm. -/
@[expose] def spmStep {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (inAdj : Fin N → List (Fin N)) (st : SPMState N cap) : SPMState N cap :=
  match st.liftQ with
  | w :: ws =>
      let st0 : SPMState N cap := { st with liftQ := ws, steps := st.steps + 1 }
      (inAdj w).foldl (notifyPred G odds cap w) st0
  | [] =>
      match st.scanQ with
      | [] => st
      | u :: us =>
          match G.owner u with
          | .one => { st with scanQ := us, steps := st.steps + 1 }
          | .zero =>
              if st.ρ u = .top then { st with scanQ := us, steps := st.steps + 1 }
              else if h : st.ptr u < (G.adj u).length then
                let w := (G.adj u)[st.ptr u]'h
                if prog odds cap (G.prio u) (st.ρ w) ≤ st.ρ u then
                  { st with scanQ := us, steps := st.steps + 1 }
                else
                  { st with
                    ptr := Function.update st.ptr u (st.ptr u + 1)
                    steps := st.steps + 1 }
              else
                let newVal := liftAt G odds cap st.ρ u
                { st with
                  ρ := Function.update st.ρ u newVal
                  ptr := Function.update st.ptr u 0
                  liftQ := u :: st.liftQ
                  steps := st.steps + (G.adj u).length + 1 }

/-- Banker's potential function bounding remaining elementary operations of `spmStep`. -/
@[expose] def spmPot {N t : ℕ} (G : FinParityGame N) (cap : Fin t → ℕ)
    (inAdj : Fin N → List (Fin N)) (st : SPMState N cap) : ℕ :=
  (∑ u : Fin N,
    ((tupleMax cap - (st.ρ u).rank) * (2 * (G.adj u).length + 2 * (inAdj u).length + 4) +
      if G.owner u = .zero then (G.adj u).length - st.ptr u else 0)) +
  (st.liftQ.map fun w => 2 * (inAdj w).length + 2).sum +
  st.scanQ.length

/-- Initial state of the cyclic-pointer SPM solver. -/
@[expose] def spmInit {N t : ℕ} (cap : Fin t → ℕ) : SPMState N cap where
  ρ := fun _ => SPMVal.zero
  ptr := fun _ => 0
  liftQ := List.finRange N
  scanQ := List.finRange N
  steps := 0

/-- Fuel-bounded execution of `spmStep`. -/
@[expose] def spmLoop {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (inAdj : Fin N → List (Fin N)) : ℕ → SPMState N cap → SPMState N cap
  | 0, st => st
  | fuel + 1, st =>
      if st.liftQ.isEmpty && st.scanQ.isEmpty then st
      else spmLoop G odds cap inAdj fuel (spmStep G odds cap inAdj st)

/-- Executable Jurdziński (2000) Small Progress Measures solver on a finite parity game.
Returns `(ρ, steps)` where `ρ v ≠ .top` iff Player 0 wins from `v`, and `steps` is the verified
elementary operation count. -/
@[expose] def spmSolve {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ) :
    (Fin N → SPMVal cap) × ℕ :=
  let inAdj := Cslib.Algorithms.Lean.DFS.transposeAdj G.adj (List.finRange N)
  let st0 := spmInit (N := N) cap
  let fuel := spmPot G cap inAdj st0
  let stFinal := spmLoop G odds cap inAdj fuel st0
  (stFinal.ρ, stFinal.steps)

/-- Structural invariant preserved by `notifyPred` and `spmStep`. -/
private structure SPMInv {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (st : SPMState N cap) : Prop where
  le_pre : ∀ μ : Fin N → SPMVal cap, (∀ v, liftAt G odds cap μ v ≤ μ v) → ∀ v, st.ρ v ≤ μ v
  ptr_le : ∀ u, st.ptr u ≤ (G.adj u).length
  ptr_gt : ∀ u, G.owner u = .zero →
    ∀ j (hj : j < st.ptr u), st.ρ u < prog odds cap (G.prio u) (st.ρ ((G.adj u)[j]'(by
      have := ptr_le u; omega)))
  own0 : ∀ u, G.owner u = .zero → u ∉ st.scanQ →
    if h : st.ptr u < (G.adj u).length then
      (G.adj u)[st.ptr u]'h ∈ st.liftQ ∨
        prog odds cap (G.prio u) (st.ρ ((G.adj u)[st.ptr u]'h)) ≤ st.ρ u
    else st.ρ u = .top
  own1 : ∀ u, G.owner u = .one → ∀ w ∈ G.adj u,
    w ∈ st.liftQ ∨ prog odds cap (G.prio u) (st.ρ w) ≤ st.ρ u

private theorem vertexPot_update_le {N : ℕ} (f g : Fin N → ℕ) (u : Fin N)
    (hother : ∀ v, v ≠ u → g v = f v) :
    (∑ v : Fin N, g v) + f u = (∑ v : Fin N, f v) + g u := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)
  have heq : ∑ v ∈ Finset.univ.erase u, g v = ∑ v ∈ Finset.univ.erase u, f v :=
    Finset.sum_congr rfl fun v hv => hother v (Finset.ne_of_mem_erase hv)
  omega

private theorem spmPot_notifyPred {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (inAdj : Fin N → List (Fin N)) (w : Fin N) (st : SPMState N cap) (u : Fin N) :
    spmPot G cap inAdj (notifyPred G odds cap w st u) ≤ spmPot G cap inAdj st + 1 ∧
      (notifyPred G odds cap w st u).steps = st.steps + 1 := by
  dsimp only [notifyPred]
  cases ho : G.owner u with
  | zero =>
    refine ⟨?_, rfl⟩
    simp only [spmPot, List.length_cons]
    omega
  | one =>
    split_ifs with hlt
    · refine ⟨?_, rfl⟩
      let cand := prog odds cap (G.prio u) (st.ρ w)
      have hrank_lt : (st.ρ u).rank < cand.rank := hlt
      have hrank_le : cand.rank ≤ tupleMax cap := cand.rank_le
      let F : (Fin N → SPMVal cap) → Fin N → ℕ := fun ρ v =>
        (tupleMax cap - (ρ v).rank) * (2 * (G.adj v).length + 2 * (inAdj v).length + 4) +
          if G.owner v = .zero then (G.adj v).length - st.ptr v else 0
      have hsum := vertexPot_update_le (F st.ρ) (F (Function.update st.ρ u cand)) u
        (fun v hv => by simp [F, Function.update_of_ne hv])
      have hFu_drop : F (Function.update st.ρ u cand) u +
          (2 * (G.adj u).length + 2 * (inAdj u).length + 4) ≤ F st.ρ u := by
        simp only [F, Function.update_self, ho, reduceCtorEq, ↓reduceIte, add_zero]
        have : tupleMax cap - cand.rank + 1 ≤ tupleMax cap - (st.ρ u).rank := by omega
        nlinarith
      simp only [spmPot, List.map_cons, List.sum_cons]
      change (∑ v, F (Function.update st.ρ u cand) v) +
          (2 * (inAdj u).length + 2 + (st.liftQ.map _).sum) + st.scanQ.length ≤
          (∑ v, F st.ρ v) + (st.liftQ.map _).sum + st.scanQ.length + 1
      omega
    · exact ⟨by simp [spmPot], rfl⟩

private theorem notifyPred_mono_ρ {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (w : Fin N) (st : SPMState N cap) (u : Fin N) :
    ∀ v, st.ρ v ≤ (notifyPred G odds cap w st u).ρ v := by
  intro v
  dsimp only [notifyPred]
  cases G.owner u with
  | zero => exact le_rfl
  | one =>
    split_ifs with hlt
    · by_cases hvu : v = u
      · subst hvu; simp only [Function.update_self]; exact le_of_lt hlt
      · simp [Function.update_of_ne hvu]
    · exact le_rfl

private theorem notifyPred_ptr_eq {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (w : Fin N) (st : SPMState N cap) (u : Fin N) :
    (notifyPred G odds cap w st u).ptr = st.ptr := by
  dsimp only [notifyPred]; cases G.owner u <;> split_ifs <;> rfl

private theorem notifyPred_liftQ_sub {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (w : Fin N) (st : SPMState N cap) (u : Fin N) {x : Fin N} (hx : x ∈ st.liftQ) :
    x ∈ (notifyPred G odds cap w st u).liftQ := by
  dsimp only [notifyPred]; cases G.owner u with
  | zero => exact hx
  | one =>
    split_ifs
    · exact List.mem_cons_of_mem _ hx
    · exact hx

private theorem notifyPred_scanQ_sub {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (w : Fin N) (st : SPMState N cap) (u : Fin N) {x : Fin N} (hx : x ∈ st.scanQ) :
    x ∈ (notifyPred G odds cap w st u).scanQ := by
  dsimp only [notifyPred]; cases G.owner u with
  | zero => exact List.mem_cons_of_mem _ hx
  | one => split_ifs <;> exact hx

private theorem notifyPred_ρ_zero_eq {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (w : Fin N) (st : SPMState N cap) (u v : Fin N) (hv : G.owner v = .zero) :
    (notifyPred G odds cap w st u).ρ v = st.ρ v := by
  dsimp only [notifyPred]
  cases ho : G.owner u with
  | zero => rfl
  | one =>
    split_ifs
    · have hne : v ≠ u := fun h => by rw [h, ho] at hv; cases hv
      simp [Function.update_of_ne hne]
    · rfl

private theorem spmStep_preserves {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (inAdj : Fin N → List (Fin N))
    (hin : ∀ u w, u ∈ inAdj w ↔ w ∈ G.adj u)
    (st : SPMState N cap) (hinv : SPMInv G odds cap st)
    (hne : !(st.liftQ.isEmpty && st.scanQ.isEmpty)) :
    SPMInv G odds cap (spmStep G odds cap inAdj st) ∧
      spmPot G cap inAdj (spmStep G odds cap inAdj st) +
        ((spmStep G odds cap inAdj st).steps - st.steps) ≤ spmPot G cap inAdj st ∧
      st.steps < (spmStep G odds cap inAdj st).steps := by
  cases hq : st.liftQ with
  | cons w ws =>
    let st0 : SPMState N cap := { st with liftQ := ws, steps := st.steps + 1 }
    have hfold_spec : ∀ (l : List (Fin N)) (s : SPMState N cap),
        (∀ μ : Fin N → SPMVal cap, (∀ v, liftAt G odds cap μ v ≤ μ v) → ∀ v, s.ρ v ≤ μ v) →
        (∀ u, s.ptr u = st.ptr u) →
        (∀ u, G.owner u = .zero → s.ρ u = st.ρ u) →
        (∀ v, st.ρ v ≤ s.ρ v) →
        (∀ u ∈ l, u ∈ inAdj w) →
        (∀ x ∈ ws, x ∈ s.liftQ) →
        (∀ x ∈ st.scanQ, x ∈ s.scanQ) →
        (∀ u, G.owner u = .zero → u ∉ s.scanQ →
          if h : s.ptr u < (G.adj u).length then
            ((G.adj u)[s.ptr u]'h ∈ s.liftQ ∨ (G.adj u)[s.ptr u]'h = w ∧ u ∈ l) ∨
              prog odds cap (G.prio u) (s.ρ ((G.adj u)[s.ptr u]'h)) ≤ s.ρ u
          else s.ρ u = .top) →
        (∀ u, G.owner u = .one → ∀ x ∈ G.adj u,
          (x ∈ s.liftQ ∨ x = w ∧ u ∈ l) ∨ prog odds cap (G.prio u) (s.ρ x) ≤ s.ρ u) →
        let sf := l.foldl (notifyPred G odds cap w) s
        SPMInv G odds cap sf ∧
          spmPot G cap inAdj sf ≤ spmPot G cap inAdj s + l.length ∧
          sf.steps = s.steps + l.length := by
      intro l
      induction l with
      | nil =>
        intro s hle hptr hρ0 hmono _ hws hsc h0 h1
        dsimp only [List.foldl]
        refine ⟨⟨hle, fun u => by rw [hptr]; exact hinv.ptr_le u, ?_, ?_, ?_⟩, by simp, by simp⟩
        · intro u hou j hj
          rw [hptr u] at hj
          have hgt := hinv.ptr_gt u hou j hj
          rw [hρ0 u hou]
          exact lt_of_lt_of_le hgt (prog_mono odds cap (G.prio u) (hmono _))
        · intro u hou hnot
          have h0u := h0 u hou hnot
          split_ifs at h0u ⊢ with h
          · rcases h0u with (hmem | ⟨_, hnil⟩) | hle'
            · exact Or.inl hmem
            · cases hnil
            · exact Or.inr hle'
          · exact h0u
        · intro u hou x hx
          rcases h1 u hou x hx with (hmem | ⟨_, hnil⟩) | hle'
          · exact Or.inl hmem
          · cases hnil
          · exact Or.inr hle'
      | cons u rest ih =>
        intro s hle hptr hρ0 hmono hl hws hsc h0 h1
        let s' := notifyPred G odds cap w s u
        have hstep_pot := spmPot_notifyPred G odds cap inAdj w s u
        have hu_in : w ∈ G.adj u := (hin u w).mp (hl u List.mem_cons_self)
        have hle' : ∀ μ : Fin N → SPMVal cap, (∀ v, liftAt G odds cap μ v ≤ μ v) →
            ∀ v, s'.ρ v ≤ μ v := by
          intro μ hμ v
          dsimp only [s', notifyPred]
          cases ho : G.owner u with
          | zero => exact hle μ hμ v
          | one =>
            split_ifs with hlt
            · by_cases hvu : v = u
              · subst hvu
                simp only [Function.update_self]
                exact (prog_mono odds cap (G.prio v) (hle μ hμ w)).trans
                  ((prog_le_iff odds cap (G.prio v) _ _).mpr
                    ((liftAt_le_iff_of_one G odds cap μ ho (μ v)).mp (hμ v) w hu_in))
              · simp only [Function.update_of_ne hvu]; exact hle μ hμ v
            · exact hle μ hμ v
        have hptr' : ∀ v, s'.ptr v = st.ptr v := fun v => by
          rw [notifyPred_ptr_eq, hptr v]
        have hρ0' : ∀ v, G.owner v = .zero → s'.ρ v = st.ρ v := fun v hv => by
          rw [notifyPred_ρ_zero_eq G odds cap w s u v hv, hρ0 v hv]
        have hmono' : ∀ v, st.ρ v ≤ s'.ρ v := fun v =>
          (hmono v).trans (notifyPred_mono_ρ G odds cap w s u v)
        have hws' : ∀ x ∈ ws, x ∈ s'.liftQ := fun x hx =>
          notifyPred_liftQ_sub G odds cap w s u (hws x hx)
        have hsc' : ∀ x ∈ st.scanQ, x ∈ s'.scanQ := fun x hx =>
          notifyPred_scanQ_sub G odds cap w s u (hsc x hx)
        have h0' : ∀ v, G.owner v = .zero → v ∉ s'.scanQ →
            if h : s'.ptr v < (G.adj v).length then
              ((G.adj v)[s'.ptr v]'h ∈ s'.liftQ ∨ (G.adj v)[s'.ptr v]'h = w ∧ v ∈ rest) ∨
                prog odds cap (G.prio v) (s'.ρ ((G.adj v)[s'.ptr v]'h)) ≤ s'.ρ v
            else s'.ρ v = .top := by
          intro v hv hnot'
          have hnot : v ∉ s.scanQ := fun hm => hnot' (notifyPred_scanQ_sub G odds cap w s u hm)
          have h0v := h0 v hv hnot
          have hpv : s'.ptr v = s.ptr v := notifyPred_ptr_eq G odds cap w s u ▸ rfl
          have hρv : s'.ρ v = s.ρ v := notifyPred_ρ_zero_eq G odds cap w s u v hv
          simp only [hpv, hρv]
          split_ifs at h0v ⊢ with h
          · set x := (G.adj v)[s.ptr v]'h
            rcases h0v with (hmem | ⟨hxw, hvin⟩) | hle_v
            · exact Or.inl (Or.inl (notifyPred_liftQ_sub G odds cap w s u hmem))
            · rcases List.mem_cons.mp hvin with rfl | hrest
              · exfalso; apply hnot'
                simp [s', notifyPred, hv]
              · exact Or.inl (Or.inr ⟨hxw, hrest⟩)
            · by_cases hxu : x = u ∧ G.owner u = .one ∧ s.ρ u < prog odds cap (G.prio u) (s.ρ w)
              · rcases hxu with ⟨rfl, hou, hltu⟩
                exact Or.inl (Or.inl (by simp [s', notifyPred, hou, hltu]))
              · have hρx : s'.ρ x = s.ρ x := by
                  dsimp only [s', notifyPred]
                  cases hou : G.owner u with
                  | zero => rfl
                  | one =>
                    split_ifs with hltu
                    · have hne : x ≠ u := fun heq => hxu ⟨heq, hou, hltu⟩
                      simp [Function.update_of_ne hne]
                    · rfl
                rw [hρx]; exact Or.inr hle_v
          · exact h0v
        have h1' : ∀ v, G.owner v = .one → ∀ x ∈ G.adj v,
            (x ∈ s'.liftQ ∨ x = w ∧ v ∈ rest) ∨ prog odds cap (G.prio v) (s'.ρ x) ≤ s'.ρ v := by
          intro v hv x hx
          by_cases hxu : x = u ∧ G.owner u = .one ∧ s.ρ u < prog odds cap (G.prio u) (s.ρ w)
          · rcases hxu with ⟨rfl, hou, hltu⟩
            exact Or.inl (Or.inl (by simp [s', notifyPred, hou, hltu]))
          · have hρx : s'.ρ x = s.ρ x := by
              dsimp only [s', notifyPred]
              cases hou : G.owner u with
              | zero => rfl
              | one =>
                split_ifs with hltu
                · have hne : x ≠ u := fun heq => hxu ⟨heq, hou, hltu⟩
                  simp [Function.update_of_ne hne]
                · rfl
            rw [hρx]
            rcases h1 v hv x hx with (hmem | ⟨hxw, hvin⟩) | hle_v
            · exact Or.inl (Or.inl (notifyPred_liftQ_sub G odds cap w s u hmem))
            · rcases List.mem_cons.mp hvin with rfl | hrest
              · subst hxw
                refine Or.inr ?_
                dsimp only [s', notifyPred]
                rw [hv]
                split_ifs with hltu
                · simp only [Function.update_self]; exact le_rfl
                · exact not_lt.mp hltu
              · exact Or.inl (Or.inr ⟨hxw, hrest⟩)
            · exact Or.inr (hle_v.trans (notifyPred_mono_ρ G odds cap w s u v))
        obtain ⟨hinv_f, hpot_f, hsteps_f⟩ := ih s' hle' hptr' hρ0' hmono'
          (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hws' hsc' h0' h1'
        refine ⟨hinv_f, ?_, ?_⟩
        · simp only [List.foldl_cons, List.length_cons]
          have := hstep_pot.1
          dsimp only [s'] at hpot_f
          omega
        · simp only [List.foldl_cons, List.length_cons]
          rw [hsteps_f, hstep_pot.2]; omega
    have hspec := hfold_spec (inAdj w) st0 hinv.le_pre (fun _ => rfl) (fun _ _ => rfl)
      (fun _ => le_rfl) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun u hu hnot => by
        have h0 := hinv.own0 u hu hnot
        split_ifs at h0 ⊢ with h
        · rcases h0 with hmem | hle
          · rw [hq] at hmem
            rcases List.mem_cons.mp hmem with heq | hws
            · exact Or.inl (Or.inr ⟨heq, (hin u w).mpr (heq ▸ List.getElem_mem h)⟩)
            · exact Or.inl (Or.inl hws)
          · exact Or.inr hle
        · exact h0)
      (fun u hu x hx => by
        rcases hinv.own1 u hu x hx with hmem | hle
        · rw [hq] at hmem
          rcases List.mem_cons.mp hmem with rfl | hws
          · exact Or.inl (Or.inr ⟨rfl, (hin u x).mpr hx⟩)
          · exact Or.inl (Or.inl hws)
        · exact Or.inr hle)
    simp only [spmStep, hq]
    have hpot0 : spmPot G cap inAdj st = spmPot G cap inAdj st0 + (2 * (inAdj w).length + 2) := by
      simp only [spmPot, st0, hq, List.map_cons, List.sum_cons]; omega
    refine ⟨hspec.1, ?_, ?_⟩
    · have h1 := hspec.2.1
      have h2 := hspec.2.2
      dsimp only [st0] at h1 h2 hpot0
      omega
    · have h2 := hspec.2.2; dsimp only [st0] at h2; omega
  | nil =>
    cases hs : st.scanQ with
    | nil => simp [hq, hs] at hne
    | cons u us =>
      simp only [spmStep, hq, hs]
      have hown1_nil : ∀ v, G.owner v = .one → ∀ x ∈ G.adj v,
          x ∈ ([] : List (Fin N)) ∨ prog odds cap (G.prio v) (st.ρ x) ≤ st.ρ v := by
        intro v hv x hx
        have h1 := hinv.own1 v hv x hx
        rwa [hq] at h1
      cases hou : G.owner u with
      | one =>
        refine ⟨⟨hinv.le_pre, hinv.ptr_le, hinv.ptr_gt, fun v hv hnot => ?_, hown1_nil⟩,
          by simp only [spmPot, hq, hs, List.length_cons]; omega, by simp⟩
        have hne_vu : v ≠ u := fun h => by rw [h, hou] at hv; cases hv
        have h0 := hinv.own0 v hv (by rw [hs]; simp [hne_vu, hnot])
        rwa [hq] at h0
      | zero =>
        by_cases htop : st.ρ u = .top
        · simp only [htop, ↓reduceIte]
          refine ⟨⟨hinv.le_pre, hinv.ptr_le, hinv.ptr_gt, fun v hv hnot => ?_, hown1_nil⟩,
            by simp only [spmPot, hq, hs, List.length_cons]; omega, by simp⟩
          by_cases hvu : v = u
          · subst hvu
            split_ifs with h
            · exact Or.inr (by rw [htop]; exact SPMVal.le_top _)
            · exact htop
          · have h0 := hinv.own0 v hv (by rw [hs]; simp [hvu, hnot])
            rwa [hq] at h0
        · simp only [htop, ↓reduceIte]
          by_cases hptr : st.ptr u < (G.adj u).length
          · simp only [hptr, ↓reduceDIte]
            by_cases hle : prog odds cap (G.prio u) (st.ρ ((G.adj u)[st.ptr u]'hptr)) ≤ st.ρ u
            · simp only [hle, ↓reduceIte]
              refine ⟨⟨hinv.le_pre, hinv.ptr_le, hinv.ptr_gt, fun v hv hnot => ?_, hown1_nil⟩,
                by simp only [spmPot, hq, hs, List.length_cons]; omega, by simp⟩
              by_cases hvu : v = u
              · subst hvu; simp only [hptr, ↓reduceDIte]; exact Or.inr hle
              · have h0 := hinv.own0 v hv (by rw [hs]; simp [hvu, hnot])
                rwa [hq] at h0
            · simp only [hle, ↓reduceIte]
              have hlt : st.ρ u < prog odds cap (G.prio u) (st.ρ ((G.adj u)[st.ptr u]'hptr)) :=
                lt_of_not_ge hle
              refine ⟨⟨hinv.le_pre, fun v => ?_, fun v hv j hj => ?_, fun v hv hnot => ?_,
                hown1_nil⟩, ?_, by simp⟩
              · by_cases hvu : v = u
                · subst hvu; simp [Function.update_self]; omega
                · simp only [Function.update_of_ne hvu]; exact hinv.ptr_le v
              · by_cases hvu : v = u
                · subst hvu
                  simp only [Function.update_self] at hj
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
                  · exact hinv.ptr_gt v hv j hltj
                  · exact hlt
                · simp only [Function.update_of_ne hvu] at hj
                  exact hinv.ptr_gt v hv j hj
              · have hnot' : v ∉ u :: us := hnot
                have hne_vu : v ≠ u := fun h => hnot' (by rw [h]; simp)
                simp only [Function.update_of_ne hne_vu]
                have h0 := hinv.own0 v hv (by rw [hs]; exact hnot')
                rwa [hq] at h0
              · let F : (Fin N → ℕ) → Fin N → ℕ := fun p v =>
                  (tupleMax cap - (st.ρ v).rank) *
                      (2 * (G.adj v).length + 2 * (inAdj v).length + 4) +
                    if G.owner v = .zero then (G.adj v).length - p v else 0
                have hsum := vertexPot_update_le (F st.ptr)
                  (F (Function.update st.ptr u (st.ptr u + 1))) u
                  (fun v hv => by simp [F, Function.update_of_ne hv])
                have hdrop : F (Function.update st.ptr u (st.ptr u + 1)) u + 1 = F st.ptr u := by
                  simp only [F, Function.update_self, hou, ↓reduceIte]; omega
                simp only [spmPot, hq, hs]
                change (∑ v, F (Function.update st.ptr u (st.ptr u + 1)) v) + _ + _ + _ ≤
                  (∑ v, F st.ptr v) + _ + _
                omega
          · simp only [hptr, ↓reduceDIte]
            have hpeq : st.ptr u = (G.adj u).length :=
              le_antisymm (hinv.ptr_le u) (not_lt.mp hptr)
            let newVal := liftAt G odds cap st.ρ u
            have hlt_new : st.ρ u < newVal := by
              by_cases htop_new : newVal = .top
              · rw [htop_new]; exact SPMVal.lt_top_iff.mpr htop
              · have hnot : ¬ newVal ≤ st.ρ u := by
                  rw [liftAt_le_iff_of_zero G odds cap st.ρ hou htop]
                  rintro ⟨w, hw, hprog⟩
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
                  have hgt := hinv.ptr_gt u hou j (by omega)
                  have hle' := (prog_le_iff odds cap (G.prio u) _ _).mpr hprog
                  exact not_lt_of_ge hle' hgt
                exact lt_of_not_ge hnot
            refine ⟨⟨fun μ hμ v => ?_, fun v => ?_, fun v hv j hj => ?_, fun v hv hnot => ?_,
              fun v hv x hx => ?_⟩, ?_, by omega⟩
            · by_cases hvu : v = u
              · subst hvu; simp only [Function.update_self]
                exact (liftAt_mono G odds cap (hinv.le_pre μ hμ) v).trans (hμ v)
              · simp only [Function.update_of_ne hvu]; exact hinv.le_pre μ hμ v
            · by_cases hvu : v = u
              · subst hvu; simp [Function.update_self]
              · simp only [Function.update_of_ne hvu]; exact hinv.ptr_le v
            · by_cases hvu : v = u
              · subst hvu; simp [Function.update_self] at hj
              · simp only [Function.update_of_ne hvu] at hj ⊢
                have hgt := hinv.ptr_gt v hv j hj
                have hmono_u : ∀ z, st.ρ z ≤ Function.update st.ρ u newVal z := fun z => by
                  by_cases hzu : z = u
                  · subst hzu; simp only [Function.update_self]; exact le_of_lt hlt_new
                  · simp [Function.update_of_ne hzu]
                exact lt_of_lt_of_le hgt (prog_mono odds cap (G.prio v) (hmono_u _))
            · have hnot' : v ∉ u :: us := hnot
              have hne_vu : v ≠ u := fun h => hnot' (by rw [h]; simp)
              simp only [Function.update_of_ne hne_vu]
              have h0v := hinv.own0 v hv (by rw [hs]; exact hnot')
              rw [hq] at h0v
              split_ifs at h0v ⊢ with h
              · by_cases hxu : (G.adj v)[st.ptr v]'h = u
                · exact Or.inl (by simp [hxu])
                · simp only [Function.update_of_ne hxu]
                  rcases h0v with hmem | hle'
                  · cases hmem
                  · exact Or.inr hle'
              · exact h0v
            · by_cases hxu : x = u
              · exact Or.inl (by simp [hxu])
              · have hne_vu : v ≠ u := fun h => by rw [h, hou] at hv; cases hv
                simp only [Function.update_of_ne hxu, Function.update_of_ne hne_vu]
                rcases hown1_nil v hv x hx with hmem | hle'
                · cases hmem
                · exact Or.inr hle'
            · let F : (Fin N → SPMVal cap) → (Fin N → ℕ) → Fin N → ℕ := fun ρ p v =>
                (tupleMax cap - (ρ v).rank) *
                    (2 * (G.adj v).length + 2 * (inAdj v).length + 4) +
                  if G.owner v = .zero then (G.adj v).length - p v else 0
              have hsum := vertexPot_update_le (F st.ρ st.ptr)
                (F (Function.update st.ρ u newVal) (Function.update st.ptr u 0)) u
                (fun v hv => by simp [F, Function.update_of_ne hv])
              have hrank_lt : (st.ρ u).rank < newVal.rank := hlt_new
              have hrank_le : newVal.rank ≤ tupleMax cap := newVal.rank_le
              have hdrop : F (Function.update st.ρ u newVal) (Function.update st.ptr u 0) u +
                  ((G.adj u).length + 2 * (inAdj u).length + 4) ≤ F st.ρ st.ptr u := by
                simp only [F, Function.update_self, hou, ↓reduceIte, Nat.sub_zero, hpeq,
                  Nat.sub_self, add_zero]
                have hdiff : tupleMax cap - newVal.rank + 1 ≤ tupleMax cap - (st.ρ u).rank := by
                  omega
                nlinarith
              simp only [spmPot, hq, hs, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
              change (∑ v, F (Function.update st.ρ u newVal) (Function.update st.ptr u 0) v) +
                (2 * (inAdj u).length + 2 + 0) + (u :: us).length +
                (st.steps + (G.adj u).length + 1 - st.steps) ≤
                (∑ v, F st.ρ st.ptr v) + 0 + (u :: us).length
              omega

private theorem spmLoop_spec {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (inAdj : Fin N → List (Fin N)) (hin : ∀ u w, u ∈ inAdj w ↔ w ∈ G.adj u) :
    ∀ (fuel : ℕ) (st : SPMState N cap),
      SPMInv G odds cap st →
      spmPot G cap inAdj st ≤ fuel →
      let sf := spmLoop G odds cap inAdj fuel st
      SPMInv G odds cap sf ∧
        sf.liftQ = [] ∧ sf.scanQ = [] ∧
        sf.steps ≤ st.steps + spmPot G cap inAdj st := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hpot
    have hq : st.liftQ = [] := by
      cases h : st.liftQ with
      | nil => rfl
      | cons w ws =>
        simp only [spmPot, h, List.map_cons, List.sum_cons] at hpot; omega
    have hs : st.scanQ = [] := by
      cases h : st.scanQ with
      | nil => rfl
      | cons u us =>
        simp only [spmPot, h, List.length_cons] at hpot; omega
    exact ⟨hinv, hq, hs, by simp [spmLoop]⟩
  | succ f ih =>
    intro st hinv hpot
    by_cases hdone : st.liftQ.isEmpty && st.scanQ.isEmpty
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
      have hloop : spmLoop G odds cap inAdj (f + 1) st = st := by
        simp [spmLoop, hdone.1, hdone.2]
      rw [hloop]
      exact ⟨hinv, hdone.1, hdone.2, Nat.le_add_right _ _⟩
    · have hne : !(st.liftQ.isEmpty && st.scanQ.isEmpty) := by simp [hdone]
      obtain ⟨hinv', hpot', hst_lt⟩ := spmStep_preserves G odds cap inAdj hin st hinv hne
      have hf' : spmPot G cap inAdj (spmStep G odds cap inAdj st) ≤ f := by omega
      obtain ⟨hinv_f, hq_f, hs_f, hsteps_f⟩ := ih (spmStep G odds cap inAdj st) hinv' hf'
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [spmLoop, hdone] using hinv_f
      · simpa [spmLoop, hdone] using hq_f
      · simpa [spmLoop, hdone] using hs_f
      · simp only [spmLoop, hdone, Bool.false_eq_true, ↓reduceIte]; omega

/-- **Correctness of `spmSolve`** (Jurdziński 2000):
`(spmSolve G odds cap).1 v ≠ .top` iff Player 0 wins `G` from `v`. -/
theorem spmSolve_correct {N t : ℕ} (G : FinParityGame N) {odds cap : Fin t → ℕ}
    (hanti : StrictAnti odds) (hodd : ∀ j, Odd (odds j))
    (hcov : ∀ v, Odd (G.prio v) → ∃ j, odds j = G.prio v)
    (hcap : ∀ j, (Finset.univ.filter fun v : Fin N => G.prio v = odds j).card ≤ cap j)
    (v : Fin N) :
    (spmSolve G odds cap).1 v ≠ .top ↔ PlayerWinsOn G.toParityGame.toGame .zero {v} := by
  let inAdj := Cslib.Algorithms.Lean.DFS.transposeAdj G.adj (List.finRange N)
  have hin : ∀ u w, u ∈ inAdj w ↔ w ∈ G.adj u := fun u w => by
    simp [inAdj, Cslib.Algorithms.Lean.DFS.mem_transposeAdj]
  let st0 := spmInit (N := N) cap
  have hinv0 : SPMInv G odds cap st0 :=
    ⟨fun _ _ _ => SPMVal.zero_le _, fun _ => Nat.zero_le _,
      fun _ _ _ hj => by simp [st0, spmInit] at hj,
      fun u _ hnot => absurd (List.mem_finRange u) hnot,
      fun _ _ w _ => Or.inl (List.mem_finRange w)⟩
  obtain ⟨hinv_f, hq_f, hs_f, _⟩ := spmLoop_spec G odds cap inAdj hin (spmPot G cap inAdj st0) st0
    hinv0 le_rfl
  have hpre : ∀ u, liftAt G odds cap (spmSolve G odds cap).1 u ≤ (spmSolve G odds cap).1 u := by
    intro u
    change liftAt G odds cap (spmLoop G odds cap inAdj (spmPot G cap inAdj st0) st0).ρ u ≤
      (spmLoop G odds cap inAdj (spmPot G cap inAdj st0) st0).ρ u
    cases ho : G.owner u with
    | zero =>
      by_cases htop : (spmLoop G odds cap inAdj (spmPot G cap inAdj st0) st0).ρ u = .top
      · rw [htop]; exact SPMVal.le_top _
      · rw [liftAt_le_iff_of_zero G odds cap _ ho htop]
        have h0u := hinv_f.own0 u ho (by rw [hs_f]; simp)
        split_ifs at h0u with h
        · rcases h0u with hmem | hle
          · rw [hq_f] at hmem; cases hmem
          · exact ⟨_, List.getElem_mem h, (prog_le_iff odds cap (G.prio u) _ _).mp hle⟩
        · exact absurd h0u htop
    | one =>
      rw [liftAt_le_iff_of_one G odds cap _ ho]
      intro w hw
      rcases hinv_f.own1 u ho w hw with hmem | hle
      · rw [hq_f] at hmem; cases hmem
      · exact (prog_le_iff odds cap (G.prio u) _ _).mp hle
  constructor
  · intro hnt
    exact spm_sound G (spmSolve G odds cap).1 hpre hnt
  · intro hwin
    obtain ⟨μ, hμ_pre, hμ_nt⟩ := spm_complete G hanti hodd hcov hcap
    have hle : (spmSolve G odds cap).1 v ≤ μ v := hinv_f.le_pre μ hμ_pre v
    intro htop
    rw [htop] at hle
    exact hμ_nt v hwin (le_antisymm (SPMVal.le_top _) hle)

/-- **Verified elementary step-count upper bound for `spmSolve`** (Jurdziński 2000):
`spmSolve` terminates in at most `5 * (N + G.numEdges) * (tupleMax cap + 1)` elementary steps. -/
theorem spmSolve_steps_le {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ) :
    (spmSolve G odds cap).2 ≤ 5 * (N + G.numEdges) * (tupleMax cap + 1) := by
  let inAdj := Cslib.Algorithms.Lean.DFS.transposeAdj G.adj (List.finRange N)
  have hin : ∀ u w, u ∈ inAdj w ↔ w ∈ G.adj u := fun u w => by
    simp [inAdj, Cslib.Algorithms.Lean.DFS.mem_transposeAdj]
  let st0 := spmInit (N := N) cap
  have hinv0 : SPMInv G odds cap st0 :=
    ⟨fun _ _ _ => SPMVal.zero_le _, fun _ => Nat.zero_le _,
      fun _ _ _ hj => by simp [st0, spmInit] at hj,
      fun u _ hnot => absurd (List.mem_finRange u) hnot,
      fun _ _ w _ => Or.inl (List.mem_finRange w)⟩
  obtain ⟨_, _, _, hsteps⟩ := spmLoop_spec G odds cap inAdj hin (spmPot G cap inAdj st0) st0
    hinv0 le_rfl
  have hsum_in : (∑ w : Fin N, (inAdj w).length) = G.numEdges := by
    have h := Cslib.Algorithms.Lean.DFS.sum_length_transposeAdj G.adj (List.finRange N)
    simpa [inAdj, FinParityGame.numEdges_eq_sum, Cslib.Algorithms.Lean.DFS.outDegreeSum,
      ← Fin.sum_univ_def] using h
  have hsum_list_in : ((List.finRange N).map fun w => 2 * (inAdj w).length + 2).sum =
      2 * G.numEdges + 2 * N := by
    have h1 : ((List.finRange N).map fun w => 2 * (inAdj w).length + 2).sum =
        ∑ w : Fin N, (2 * (inAdj w).length + 2) := (Fin.sum_univ_def _).symm
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_in]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hpot0 : spmPot G cap inAdj st0 ≤ 5 * (N + G.numEdges) * (tupleMax cap + 1) := by
    simp only [spmPot, st0, spmInit, SPMVal.rank_zero, Nat.sub_zero, List.length_finRange,
      hsum_list_in]
    have hsum_v : (∑ u : Fin N,
        (tupleMax cap * (2 * (G.adj u).length + 2 * (inAdj u).length + 4) +
          if G.owner u = .zero then (G.adj u).length else 0)) ≤
        tupleMax cap * (4 * G.numEdges + 4 * N) + G.numEdges := by
      rw [Finset.sum_add_distrib]
      have hA : (∑ u : Fin N, tupleMax cap * (2 * (G.adj u).length + 2 * (inAdj u).length + 4)) =
          tupleMax cap * (4 * G.numEdges + 4 * N) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hsum_in]
        simp only [FinParityGame.numEdges_eq_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        ring
      have hB : (∑ u : Fin N, if G.owner u = .zero then (G.adj u).length else 0) ≤ G.numEdges := by
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs <;> omega
      omega
    nlinarith
  change (spmLoop G odds cap inAdj (spmPot G cap inAdj st0) st0).steps ≤ _
  simp only [st0, spmInit, zero_add] at hsteps
  exact hsteps.trans hpot0

end Papers.arxiv_1602_00912
