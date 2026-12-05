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

public import Papers.arxiv_1602_00912.EmptinessGameCodeDefs

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Bisimulation and Exponential Padding Bound for `emptinessFinGame`

Proves callback-by-callback semantic equivalence between the concrete integer-indexed game
`emptinessFinGame A` (from `EmptinessGameCodeDefs.lean`) and `emptinessGame A.toATA`, yielding the
exact bisimulation theorem `emptinessFinGame_wins_iff` and the explicit polynomial-exponent padding
bound `empExpBound_spec`.

## Main definitions

- `empExpBound`: polynomial-in-`|A|` exponent bounding the synchronous SPM iteration budget.

## Main results

- `emptinessFinGame_wins_iff`: Player 0 wins `emptinessFinGame A` from `empInitCode A` iff Player 0
  wins `emptinessGame A.toATA` from `emptinessInit A.toATA`.
- `empExpBound_spec`: `empNumVerts n * (empNumVerts n + 1) ^ (m + 1) + 1 ≤ 2 ^ empExpBound A`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

private theorem list_range_eq_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

private theorem empPrioA_eq (A : FinATAInst) (q : Fin A.states.length) :
    empPrioA A.states q.1 = prioA A.toATA q := by
  rw [empPrioA_eq_countP, prioA_eq_compressedPrio, compressedPrio_eq]
  dsimp only
  have hget : ∀ u : Fin A.states.length,
      (A.states.getD u.1 (0, 0, 0, 0, 0)).1 = A.toATA.priority u := fun u => by
    simp [List.getD, u.2]
  rw [hget q]
  congr 2
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    list_range_eq_map_finRange A.states.length, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun u _ => ?_
  simp only [Function.comp_apply, hget u]

private theorem finATA_tag_cases (A : FinATAInst) (q : Fin A.states.length) :
    (A.states[q.1]'q.2).2.1 = 0 ∨ (A.states[q.1]'q.2).2.1 = 1 ∨
    (A.states[q.1]'q.2).2.1 = 2 ∨ (A.states[q.1]'q.2).2.1 = 3 ∨
    (A.states[q.1]'q.2).2.1 = 4 ∨ (A.states[q.1]'q.2).2.1 = 5 ∨
    (A.states[q.1]'q.2).2.1 = 6 ∨ (A.states[q.1]'q.2).2.1 = 7 ∨
    (A.states[q.1]'q.2).2.1 = 8 := by
  have htag := A.htag _ (List.getElem_mem q.2)
  omega

private theorem empLocalEdge_eq (A : FinATAInst) (cCode : ℕ) (q : Fin A.states.length) :
    empLocalEdge A.states cCode q.1 =
      (localEdge A.toATA (empDecodeChoice A.states.length cCode) q).map Fin.val := by
  rw [empLocalEdge_eq_ite, localEdge_eq_match]
  have hget : A.states.getD q.1 (0, 0, 0, 0, 0) = A.states[q.1]'q.2 := by
    simp [List.getD, q.2]
  rw [hget]
  dsimp only
  have hcases := finATA_tag_cases A q
  simp only [FinATAInst.toATA_trans]
  rcases hcases with h | h | h | h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp only [h, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte, beq_self_eq_true, beq_iff_eq,
      List.map_singleton, empDecodeChoice_eq]
    by_cases hb : cCode.testBit (A.states.length + q.1) = true <;> simp [hb]

private theorem empReachLocal_eq (A : FinATAInst) (cCode sCode : ℕ) (q : Fin A.states.length) :
    (empReachLocal A.states cCode sCode).getD q.1 false =
      decide (q ∈ reachLocal A.toATA (empDecodeChoice A.states.length cCode)
        (empDecodeFinset A.states.length sCode)) := by
  set c := empDecodeChoice A.states.length cCode
  set S := empDecodeFinset A.states.length sCode
  have hiter : ∀ k (r : Fin A.states.length),
      ((empReachStep A.states cCode)^[k] (empMaskToBoolList A.states.length sCode)).getD r.1 false =
        decide (r ∈ (reachLocalStep A.toATA c)^[k] S) := by
    intro k
    induction k with
    | zero =>
      intro r
      simp [empMaskToBoolList_eq, List.getD, r.2, S, mem_empDecodeFinset_iff]
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set cur := (empReachStep A.states cCode)^[k] (empMaskToBoolList A.states.length sCode)
      set T := (reachLocalStep A.toATA c)^[k] S
      have hlt : r.1 < (empReachStep A.states cCode cur).length := by simp [empReachStep_eq_map]
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [empReachStep_eq_map, List.getElem_map, List.getElem_range, reachLocalStep_eq_union]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro (hcur | ⟨u, hu, hcu, hedge⟩)
        · left; exact decide_eq_true_eq.mp (ih r ▸ hcur)
        · right
          refine ⟨⟨u, hu⟩, decide_eq_true_eq.mp (ih ⟨u, hu⟩ ▸ hcu), ?_⟩
          rw [empLocalEdge_eq A cCode ⟨u, hu⟩] at hedge
          obtain ⟨w, hw, hweq⟩ := hedge
          obtain ⟨w', hw', hval⟩ := List.mem_map.mp hw
          have : w' = r := Fin.ext (hval.trans hweq)
          rwa [← this]
      · rintro (hr | ⟨u, hu, hedge⟩)
        · left; rw [ih r]; exact decide_eq_true hr
        · right
          refine ⟨u.1, u.2, by rw [ih u]; exact decide_eq_true hu, r.1, ?_, rfl⟩
          rw [empLocalEdge_eq A cCode u]
          exact List.mem_map.mpr ⟨r, hedge, rfl⟩
  exact hiter A.states.length q

private theorem empCanReachLe_eq (A : FinATAInst) (cCode p : ℕ) (q r : Fin A.states.length) :
    (empCanReachLe A.states cCode p q.1).getD r.1 false =
      canReachLe A.toATA (empDecodeChoice A.states.length cCode) p q r := by
  set c := empDecodeChoice A.states.length cCode
  let S_fin (k : ℕ) : Finset (Fin A.states.length) :=
    Finset.univ.filter fun u =>
      ((empCanReachLeStep A.states cCode p)^[k]
        ((List.range A.states.length).map fun x =>
          decide (x = q.1 ∧ empPrioA A.states q.1 ≤ p))).getD u.1 false = true
  have hstep : ∀ k (u : Fin A.states.length),
      u ∈ S_fin (k + 1) ↔
        u ∈ S_fin k ∨ (prioA A.toATA u ≤ p ∧ ∃ w ∈ S_fin k, u ∈ localEdge A.toATA c w) := by
    intro k u
    simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Function.iterate_succ_apply']
    set cur := (empCanReachLeStep A.states cCode p)^[k] _
    have hlt : u.1 < (empCanReachLeStep A.states cCode p cur).length := by
      simp [empCanReachLeStep_eq_map]
    rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [empCanReachLeStep_eq_map, List.getElem_map, List.getElem_range, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq,
      empPrioA_eq A u]
    constructor
    · rintro (h | ⟨hp, w, hw, hcw, hedge⟩)
      · exact Or.inl h
      · refine Or.inr ⟨hp, ⟨w, hw⟩, hcw, ?_⟩
        rw [empLocalEdge_eq A cCode ⟨w, hw⟩] at hedge
        obtain ⟨x, hx, hxe⟩ := hedge
        obtain ⟨x', hx', hval⟩ := List.mem_map.mp hx
        have : x' = u := Fin.ext (hval.trans hxe)
        rwa [← this]
    · rintro (h | ⟨hp, w, hcw, hedge⟩)
      · exact Or.inl h
      · refine Or.inr ⟨hp, w.1, w.2, hcw, u.1, ?_, rfl⟩
        rw [empLocalEdge_eq A cCode w]
        exact List.mem_map.mpr ⟨u, hedge, rfl⟩
  have hmem_iff : ∀ k (u : Fin A.states.length),
      u ∈ S_fin k ↔
        ∃ l, LocalPath A.toATA c l ∧ l.length ≤ k + 1 ∧ l.head? = some q ∧ l.getLast? = some u ∧
          ∀ x ∈ l, prioA A.toATA x ≤ p := by
    intro k
    induction k with
    | zero =>
      intro u
      dsimp only [S_fin]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Function.iterate_zero_apply]
      have hlt : u.1 < ((List.range A.states.length).map fun x =>
          decide (x = q.1 ∧ empPrioA A.states q.1 ≤ p)).length := by simp
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, empPrioA_eq A q]
      constructor
      · rintro ⟨huq, hpq⟩
        have hEq : u = q := Fin.ext huq
        subst hEq
        exact ⟨[u], localPath_singleton _ _ _, by simp, rfl, rfl, fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact hpq⟩
      · rintro ⟨l, hlp, hlen, hh, hl, hpb⟩
        cases l with
        | nil => exact absurd rfl hlp.1
        | cons a tl =>
          cases tl with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst hh; subst hl
            exact ⟨rfl, hpb _ List.mem_cons_self⟩
          | cons _ _ => simp at hlen
    | succ k ih =>
      intro u
      rw [hstep k u, ih u]
      constructor
      · rintro (⟨l, hlp, hlen, hh, hl, hpb⟩ | ⟨hpu, w, hw, hedge⟩)
        · exact ⟨l, hlp, by omega, hh, hl, hpb⟩
        · obtain ⟨l, hlp, hlen, hh, hl, hpb⟩ := (ih w).mp hw
          refine ⟨l ++ [u], ⟨by simp, fun i hi => ?_⟩, by simp; omega,
            by rw [List.head?_append_of_ne_nil _ hlp.1]; exact hh, by simp, fun x hx => ?_⟩
          · rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hlp.2 i hlt
            · have hi_eq : i = l.length - 1 := by omega
              have hpos := List.length_pos_of_ne_nil hlp.1
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hl_last : l[i]'(by omega) = w := by
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                  Option.some.injEq] at hl
                simpa [hi_eq] using hl
              simp [hl_last, hedge]
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | rfl
            · exact hpb x h
            · exact hpu
      · rintro ⟨l, hlp, hlen, hh, hl, hpb⟩
        by_cases hle : l.length ≤ k + 1
        · exact Or.inl ⟨l, hlp, hle, hh, hl, hpb⟩
        · have hlen2 : 2 ≤ l.length := by omega
          have hdl_ne : l.dropLast ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have hl_eq : l = l.dropLast ++ [u] := by
            have := List.dropLast_append_getLast hlp.1
            have hgl : l.getLast hlp.1 = u := by
              rw [List.getLast?_eq_some_getLast hlp.1, Option.some.injEq] at hl; exact hl
            rw [hgl] at this; exact this.symm
          have hpu : prioA A.toATA u ≤ p := hpb u (hl_eq ▸ by simp)
          let w := l.dropLast.getLast hdl_ne
          have hdl_lp : LocalPath A.toATA c l.dropLast := by
            refine ⟨hdl_ne, fun i hi => ?_⟩
            simp only [List.length_dropLast] at hi
            have := hlp.2 i (by omega)
            simpa [List.getElem_dropLast] using this
          have hw_mem : w ∈ S_fin k := (ih w).mpr ⟨l.dropLast, hdl_lp, by simp; omega,
            by rw [hl_eq, List.head?_append_of_ne_nil _ hdl_ne] at hh; exact hh,
            List.getLast?_eq_some_getLast hdl_ne,
            fun x hx => hpb x (hl_eq ▸ List.mem_append_left _ hx)⟩
          have hedge : u ∈ localEdge A.toATA c w := by
            have hstep_last := hlp.2 (l.length - 2) (by omega)
            have h1 : l[l.length - 2]'(by omega) = w := by
              dsimp only [w]
              rw [List.getLast_eq_getElem]
              simp only [List.length_dropLast, List.getElem_dropLast]
              rfl
            have h2 : l[l.length - 2 + 1]'(by omega) = u := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                Option.some.injEq] at hl
              simpa [show l.length - 2 + 1 = l.length - 1 by omega] using hl
            rwa [h1, h2] at hstep_last
          exact Or.inr ⟨hpu, w, hw_mem, hedge⟩
  apply Bool.eq_iff_iff.mpr
  rw [canReachLe_iff_exists_localPath]
  have hS : (empCanReachLe A.states cCode p q.1).getD r.1 false = true ↔
      r ∈ S_fin A.states.length := by
    simp [S_fin, empCanReachLe_eq_iter]
  rw [hS, hmem_iff A.states.length r]
  constructor
  · rintro ⟨l, hlp, _, hh, hl, hpb⟩; exact ⟨l, hlp, hh, hl, hpb⟩
  · rintro ⟨l, hlp, hh, hl, hpb⟩
    -- Shorten to a simple path of length `≤ n` (`< n + 1`)!
    have hshort : ∀ (k : ℕ) (l : List (Fin A.states.length)), l.length = k →
        LocalPath A.toATA c l → l.head? = some q → l.getLast? = some r →
        (∀ x ∈ l, prioA A.toATA x ≤ p) →
        ∃ l', LocalPath A.toATA c l' ∧ l'.length ≤ A.states.length + 1 ∧
          l'.head? = some q ∧ l'.getLast? = some r ∧ ∀ x ∈ l', prioA A.toATA x ≤ p := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro l hlk hlp hh hl hpb
        by_cases hle : l.length ≤ A.states.length + 1
        · exact ⟨l, hlp, hle, hh, hl, hpb⟩
        · have hnotnd : ¬ l.Nodup := fun hnd => by
            have := hnd.length_le_card; simp at this; omega
          rw [List.nodup_iff_injective_getElem] at hnotnd
          simp only [Function.Injective, not_forall] at hnotnd
          obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnotnd
          have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
          wlog hlt : i < j generalizing i j
          · exact this j hj i hi heq.symm (fun h => hne h.symm) hij_ne.symm (by omega)
          let l' := l.take i ++ l.drop j
          have hl'_len : l'.length < k := by simp [l']; omega
          have hl'_ne : l' ≠ [] := by
            intro h; have := congrArg List.length h; simp [l'] at this; omega
          refine ih l'.length hl'_len l' rfl ⟨hl'_ne, fun idx hidx => ?_⟩ ?_ ?_ ?_
          · simp only [l', List.length_append, List.length_take, List.length_drop,
              Nat.min_eq_left (le_of_lt hi)] at hidx
            by_cases h1 : idx + 1 < i
            · simp only [l']
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
              exact hlp.2 idx (by omega)
            · by_cases h2 : idx + 1 = i
              · simp only [l']
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
                have hidx_eq : j + (idx + 1 - (l.take i).length) = j := by
                  rw [List.length_take, Nat.min_eq_left (le_of_lt hi)]; omega
                have hgt : l[j + (idx + 1 - (l.take i).length)]'(by simp; omega) = l[i]'hi := by
                  have := congrArg (fun m => l[m]?) hidx_eq
                  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hj,
                    Option.some.injEq] at this
                  exact this.trans heq.symm
                rw [hgt]
                have := hlp.2 idx (by omega)
                simpa [h2] using this
              · simp only [l']
                rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_drop]
                have := hlp.2 (j + (idx - i)) (by omega)
                simpa [show j + (idx + 1 - min i l.length) = j + (idx - i) + 1 by omega,
                  show j + (idx - min i l.length) = j + (idx - i) by omega] using this
          · cases hi0 : i with
            | zero =>
              simp only [l', hi0, List.take_zero, List.nil_append]
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
              simp only [List.getElem_drop, Nat.add_zero]
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
              rw [← heq]; simpa [hi0] using hh
            | succ i' =>
              have hi'_lt : i' + 1 < l.length := hi0 ▸ hi
              have hne_tk : l.take (i' + 1) ≠ [] := by
                intro h; have := congrArg List.length h
                simp [Nat.min_eq_left (le_of_lt hi'_lt)] at this
              rw [show l' = l.take (i' + 1) ++ l.drop j by simp [l', hi0],
                List.head?_append_of_ne_nil _ hne_tk]
              rw [List.head?_eq_getElem?,
                List.getElem?_eq_getElem (by simp [Nat.min_eq_left (le_of_lt hi'_lt)]),
                List.getElem_take]
              rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
          · have hne_dr : l.drop j ≠ [] := by simp; omega
            rw [show l' = l.take i ++ l.drop j from rfl, List.getLast?_append_of_ne_nil _ hne_dr]
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
              List.getElem_drop]
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
            simpa [show j + (l.length - j - 1) = l.length - 1 by omega] using hl
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with h1 | h2
            · exact hpb x (List.mem_of_mem_take h1)
            · exact hpb x (List.mem_of_mem_drop h2)
    exact hshort l.length l rfl hlp hh hl hpb

private theorem empCanReachPosLe_eq (A : FinATAInst) (cCode p : ℕ) (q r : Fin A.states.length) :
    empCanReachPosLe A.states cCode p q.1 r.1 =
      canReachPosLe A.toATA (empDecodeChoice A.states.length cCode) p q r := by
  apply Bool.eq_iff_iff.mpr
  rw [canReachPosLe_iff_exists_localPath]
  simp only [empCanReachPosLe_eq_and, Bool.and_eq_true, decide_eq_true_eq, empPrioA_eq A q,
    List.any_eq_true, empLocalEdge_eq A cCode q, List.mem_map]
  constructor
  · rintro ⟨hpq, _, ⟨u, hu, rfl⟩, hreach⟩
    rw [empCanReachLe_eq A cCode p u r, canReachLe_iff_exists_localPath] at hreach
    obtain ⟨l, hlp, hh, hl, hpb⟩ := hreach
    cases l with
    | nil => exact absurd rfl hlp.1
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh; rcases hh with rfl
      refine ⟨q :: x :: xs, localPath_cons _ _ hu hlp, by simp, rfl, by simpa using hl, ?_⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact hpq
      · exact hpb y hmem
  · rintro ⟨l, hlp, hlen2, hh, hl, hpb⟩
    cases l with
    | nil => simp at hlen2
    | cons a tl =>
      cases tl with
      | nil => simp at hlen2
      | cons u xs =>
        simp only [List.head?_cons, Option.some.injEq] at hh; rcases hh with rfl
        have hu : u ∈ localEdge A.toATA (empDecodeChoice A.states.length cCode) a := by
          simpa using hlp.2 0 (by simp)
        refine ⟨hpb a List.mem_cons_self, u.1, ⟨u, hu, rfl⟩, ?_⟩
        rw [empCanReachLe_eq A cCode p u r, canReachLe_iff_exists_localPath]
        refine ⟨u :: xs, ⟨List.cons_ne_nil _ _, fun i hi => ?_⟩, rfl, by simpa using hl,
          fun y hy => hpb y (List.mem_cons_of_mem _ hy)⟩
        have hstep := hlp.2 (i + 1) (by simp at hi ⊢; omega)
        exact hstep

private theorem empCanReachEq_eq (A : FinATAInst) (cCode p : ℕ) (q r : Fin A.states.length) :
    empCanReachEq A.states cCode p q.1 r.1 =
      canReachEq A.toATA (empDecodeChoice A.states.length cCode) p q r := by
  apply Bool.eq_iff_iff.mpr
  simp only [empCanReachEq_eq_any, canReachEq_eq_any, List.any_eq_true, List.mem_range,
    List.mem_finRange,
    true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, ⟨hpy, h1⟩, h2⟩
    refine ⟨⟨y, hy⟩, ⟨?_, ?_⟩, ?_⟩
    · rwa [← empPrioA_eq A ⟨y, hy⟩]
    · rwa [← empCanReachLe_eq A cCode p q ⟨y, hy⟩]
    · rwa [← empCanReachLe_eq A cCode p ⟨y, hy⟩ r]
  · rintro ⟨y, ⟨hpy, h1⟩, h2⟩
    refine ⟨y.1, y.2, ⟨?_, ?_⟩, ?_⟩
    · rwa [empPrioA_eq A y]
    · rwa [empCanReachLe_eq A cCode p q y]
    · rwa [empCanReachLe_eq A cCode p y r]

private theorem finATA_propOf_eq (A : FinATAInst) (q : Fin A.states.length) :
    let ent := A.states.getD q.1 (0, 0, 0, 0, 0)
    propOf A.toATA q = if ent.2.1 == 2 || ent.2.1 == 3 then some ent.2.2.1 else none := by
  have hget : A.states.getD q.1 (0, 0, 0, 0, 0) = A.states[q.1]'q.2 := by simp [List.getD, q.2]
  dsimp only
  rw [hget]
  rw [propOf_eq_match]
  simp only [FinATAInst.toATA_trans]
  have hcases := finATA_tag_cases A q
  rcases hcases with h | h | h | h | h | h | h | h | h <;> simp [h]

private theorem empIsValidLocal_eq (A : FinATAInst) (sCode cCode : ℕ) :
    empIsValidLocal A.states sCode cCode =
      isValidLocal A.toATA (empDecodeFinset A.states.length sCode)
        (empDecodeChoice A.states.length cCode) := by
  apply Bool.eq_iff_iff.mpr
  rw [isValidLocal_iff]
  rw [empIsValidLocal_eq_and]
  dsimp only
  rw [Bool.and_eq_true]
  simp only [List.all_eq_true, List.mem_range]
  have hprop_iff :
      (∀ q₁ < A.states.length, ∀ q₂ < A.states.length,
        (if ((A.states.getD q₁ (0, 0, 0, 0, 0)).2.1 == 2 ||
              (A.states.getD q₁ (0, 0, 0, 0, 0)).2.1 == 3) &&
            ((A.states.getD q₂ (0, 0, 0, 0, 0)).2.1 == 2 ||
              (A.states.getD q₂ (0, 0, 0, 0, 0)).2.1 == 3) &&
            decide ((A.states.getD q₁ (0, 0, 0, 0, 0)).2.2.1 =
              (A.states.getD q₂ (0, 0, 0, 0, 0)).2.2.1) then
          cCode.testBit q₁ == cCode.testBit q₂ else true) = true) ↔
      (∀ q₁ q₂ : Fin A.states.length, ∀ p : ℕ, propOf A.toATA q₁ = some p →
        propOf A.toATA q₂ = some p →
        (empDecodeChoice A.states.length cCode).1 q₁ =
          (empDecodeChoice A.states.length cCode).1 q₂) := by
    constructor
    · intro h q₁ q₂ p h1 h2
      have hp1 := finATA_propOf_eq A q₁; dsimp only at hp1; rw [h1] at hp1
      have hp2 := finATA_propOf_eq A q₂; dsimp only at hp2; rw [h2] at hp2
      split_ifs at hp1 with hb1; simp only [Option.some.injEq] at hp1
      split_ifs at hp2 with hb2; simp only [Option.some.injEq] at hp2
      have h12 := h q₁.1 q₁.2 q₂.1 q₂.2
      simp only [hb1, hb2, hp1.symm.trans hp2, decide_true, Bool.and_self, ↓reduceIte,
        beq_iff_eq] at h12
      exact h12
    · intro h q₁ hq₁ q₂ hq₂
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hp1 : propOf A.toATA ⟨q₁, hq₁⟩ = some (A.states.getD q₁ (0, 0, 0, 0, 0)).2.2.1 := by
          rw [finATA_propOf_eq A ⟨q₁, hq₁⟩]; dsimp only; rw [hc.1.1]; rfl
        have hp2 : propOf A.toATA ⟨q₂, hq₂⟩ = some (A.states.getD q₁ (0, 0, 0, 0, 0)).2.2.1 := by
          rw [finATA_propOf_eq A ⟨q₂, hq₂⟩]; dsimp only; rw [hc.1.2, hc.2]; rfl
        have heq := h ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ _ hp1 hp2
        simp [empDecodeChoice_eq] at heq; simp [heq]
      · rfl
  refine and_congr hprop_iff ?_
  have hlit_iff : ∀ q : Fin A.states.length,
      ((if (A.states.getD q.1 (0, 0, 0, 0, 0)).2.1 == 0 then false
        else if (A.states.getD q.1 (0, 0, 0, 0, 0)).2.1 == 2 then cCode.testBit q.1
        else if (A.states.getD q.1 (0, 0, 0, 0, 0)).2.1 == 3 then !cCode.testBit q.1
        else true) = true) ↔
      (match A.toATA.trans q with
       | .false => False
       | .prop _ => (empDecodeChoice A.states.length cCode).1 q = true
       | .negProp _ => (empDecodeChoice A.states.length cCode).1 q = false
       | _ => True) := by
    intro q
    have hget : A.states.getD q.1 (0, 0, 0, 0, 0) = A.states[q.1]'q.2 := by simp [List.getD, q.2]
    rw [hget]
    simp only [FinATAInst.toATA_trans, empDecodeChoice_eq]
    have hcases := finATA_tag_cases A q
    rcases hcases with h | h | h | h | h | h | h | h | h <;> simp [h]
  constructor
  · intro h q hq
    have h1 := h q.1 q.2
    rw [empReachLocal_eq A cCode sCode q] at h1
    simp only [decide_eq_true hq, ↓reduceIte, Bool.and_eq_true, empPrioA_eq A q,
      empCanReachPosLe_eq A cCode _ q q] at h1
    refine ⟨?_, fun hodd => ?_⟩
    · have hlit := (hlit_iff q).mp h1.1
      cases htr : A.toATA.trans q <;> rw [htr] at hlit <;> exact hlit
    · have hmod : prioA A.toATA q % 2 = 1 := Nat.odd_iff.mp hodd
      have h2 := h1.2
      simpa [hmod] using h2
  · intro h q hq
    rw [empReachLocal_eq A cCode sCode ⟨q, hq⟩]
    by_cases hmem : ⟨q, hq⟩ ∈ reachLocal A.toATA (empDecodeChoice A.states.length cCode)
        (empDecodeFinset A.states.length sCode)
    · simp only [decide_eq_true hmem, ↓reduceIte, Bool.and_eq_true, empPrioA_eq A ⟨q, hq⟩,
        empCanReachPosLe_eq A cCode _ ⟨q, hq⟩ ⟨q, hq⟩]
      obtain ⟨hlit, hcyc⟩ := h ⟨q, hq⟩ hmem
      refine ⟨(hlit_iff ⟨q, hq⟩).mpr (by
          cases htr : A.toATA.trans ⟨q, hq⟩ <;> rw [htr] at hlit <;> exact hlit), ?_⟩
      split_ifs with hmod
      · simp only [beq_iff_eq] at hmod
        simp [hcyc (Nat.odd_iff.mpr hmod)]
      · rfl
    · simp [hmem]

private theorem finATA_isDiamondTo_eq (A : FinATAInst) (q q' : Fin A.states.length) :
    ((A.states.getD q.1 (0, 0, 0, 0, 0)).2.1 == 6 &&
      (A.states.getD q.1 (0, 0, 0, 0, 0)).2.2.2.1 == q'.1) = isDiamondTo A.toATA q q' := by
  have hget : A.states.getD q.1 (0, 0, 0, 0, 0) = A.states[q.1]'q.2 := by simp [List.getD, q.2]
  rw [hget]
  rw [isDiamondTo_eq_match]; simp only [FinATAInst.toATA_trans]
  have hcases := finATA_tag_cases A q
  rcases hcases with h | h | h | h | h | h | h | h | h <;> simp [h, Fin.ext_iff]

private theorem finATA_isBoxTo_eq (A : FinATAInst) (q q' : Fin A.states.length) :
    ((A.states.getD q.1 (0, 0, 0, 0, 0)).2.1 == 5 &&
      (A.states.getD q.1 (0, 0, 0, 0, 0)).2.2.2.1 == q'.1) = isBoxTo A.toATA q q' := by
  have hget : A.states.getD q.1 (0, 0, 0, 0, 0) = A.states[q.1]'q.2 := by simp [List.getD, q.2]
  rw [hget]
  rw [isBoxTo_eq_match]; simp only [FinATAInst.toATA_trans]
  have hcases := finATA_tag_cases A q
  rcases hcases with h | h | h | h | h | h | h | h | h <;> simp [h, Fin.ext_iff]

private theorem finATA_isDiamond_eq (A : FinATAInst) (q : Fin A.states.length) :
    ((A.states.getD q.1 (0, 0, 0, 0, 0)).2.1 == 6) = isDiamond A.toATA q := by
  have hget : A.states.getD q.1 (0, 0, 0, 0, 0) = A.states[q.1]'q.2 := by simp [List.getD, q.2]
  rw [hget]
  rw [isDiamond_eq_match]; simp only [FinATAInst.toATA_trans]
  have hcases := finATA_tag_cases A q
  rcases hcases with h | h | h | h | h | h | h | h | h <;> simp [h]

private theorem empNextActive_eq (A : FinATAInst) (cCode sCode : ℕ) (d : Fin A.states.length) :
    empNextActive A.states cCode sCode d.1 =
      empEncodeFinset (nextActive A.toATA (empDecodeChoice A.states.length cCode)
        (empDecodeFinset A.states.length sCode) d) := by
  rw [empNextActive_eq_bits, empEncodeFinset_eq]
  dsimp only
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, mem_nextActive_iff]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    finATA_isDiamondTo_eq A d ⟨i, hi1⟩, isDiamondTo_iff]
  constructor
  · rintro (h | ⟨b, hb, hbr, hbox⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨b, hb⟩, ?_, ?_⟩
      · rw [empReachLocal_eq A cCode sCode ⟨b, hb⟩] at hbr
        exact decide_eq_true_eq.mp hbr
      · simp only [Fin.cast_mk]
        rw [← isBoxTo_iff, ← finATA_isBoxTo_eq A ⟨b, hb⟩ ⟨i, hi1⟩, Bool.and_eq_true]
        exact hbox
  · rintro (h | ⟨b, hbr, hbox⟩)
    · exact Or.inl h
    · refine Or.inr ⟨b.1, b.2, ?_, ?_⟩
      · rw [empReachLocal_eq A cCode sCode b]; exact decide_eq_true hbr
      · simp only [Fin.cast_mk] at hbox
        rw [← Bool.and_eq_true, finATA_isBoxTo_eq A b ⟨i, hi1⟩, isBoxTo_iff]
        exact hbox

private theorem empBadBranchStep_eq (A : FinATAInst) (cCode : ℕ) (d : Fin A.states.length)
    (s s' : Fin (badBranchStates A.states.length)) :
    empBadBranchStep A.states cCode d.1 s.1 s'.1 =
      badBranchStep A.toATA s (empDecodeChoice A.states.length cCode, d) s' := by
  apply Bool.eq_iff_iff.mpr
  simp only [empBadBranchStep_eq_any, badBranchStep_eq, List.any_eq_true, List.mem_range,
    List.mem_finRange,
    true_and, Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨x, hx, htr, p, hp, hreach, hmode⟩
    refine ⟨⟨x, hx⟩, ?_, p, hp, ?_, ?_⟩
    · rcases htr with ⟨⟨hxd, hd1⟩, hd2⟩ | ⟨hb1, hb2⟩
      · left
        have hxd' : (⟨x, hx⟩ : Fin _) = d := Fin.ext (beq_iff_eq.mp hxd)
        have hdia : isDiamondTo A.toATA d (badStateQ s') = true := by
          rw [← finATA_isDiamondTo_eq A d (badStateQ s'), Bool.and_eq_true]
          exact ⟨hd1, by simpa [badStateQ_val] using hd2⟩
        exact ⟨beq_iff_eq.mpr hxd', hdia⟩
      · right
        rw [← finATA_isBoxTo_eq A ⟨x, hx⟩ (badStateQ s'), Bool.and_eq_true]
        exact ⟨hb1, by simpa [badStateQ_val] using hb2⟩
    · have h1 := empCanReachEq_eq A cCode p (badStateQ s) ⟨x, hx⟩
      simpa [badStateQ_val] using h1.symm.trans hreach
    · by_cases hm0 : s.1 % (2 * A.states.length + 1) = 0
      · simp only [badStateMode_val, hm0, beq_self_eq_true, ↓reduceIte] at hmode ⊢
        exact hmode
      · simp only [badStateMode_val, hm0, beq_iff_eq, ↓reduceIte] at hmode ⊢
        exact hmode
  · rintro ⟨x, htr, p, hp, hreach, hmode⟩
    refine ⟨x.1, x.2, ?_, p, hp, ?_, ?_⟩
    · rcases htr with ⟨hxd, hdia⟩ | hbox
      · left
        rw [← finATA_isDiamondTo_eq A d (badStateQ s')] at hdia
        simp only [Bool.and_eq_true, badStateQ_val] at hdia
        exact ⟨⟨beq_iff_eq.mpr (congrArg Fin.val (beq_iff_eq.mp hxd)), hdia.1⟩, hdia.2⟩
      · right
        rw [← finATA_isBoxTo_eq A x (badStateQ s')] at hbox
        simpa [Bool.and_eq_true, badStateQ_val] using hbox
    · have h1 := empCanReachEq_eq A cCode p (badStateQ s) x
      simpa [badStateQ_val] using h1.trans hreach
    · by_cases hm0 : s.1 % (2 * A.states.length + 1) = 0
      · simp only [badStateMode_val, hm0, beq_self_eq_true, ↓reduceIte] at hmode ⊢
        exact hmode
      · simp only [badStateMode_val, hm0, beq_iff_eq, ↓reduceIte] at hmode ⊢
        exact hmode

private theorem empIsAnc_eq {m : ℕ} (T : PTree m) (par : List ℕ)
    (hpar : ∀ v : Fin m, par.getD v.1 0 = match T.parent v with | none => 0 | some u => u.1 + 1)
    (k : ℕ) (u v : Fin m) :
    ((empIsAncStep par u.1)^[k + 1] (false, v.1 + 1)).1 = PTree.isAncAux T.parent k u v := by
  induction k generalizing v with
  | zero =>
    change (empIsAncStep par u.1 (false, v.1 + 1)).1 = PTree.isAncAux T.parent 0 u v
    rw [empIsAncStep_eq_ite, PTree.isAncAux_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      beq_iff_eq, Nat.add_sub_cancel]
    by_cases h : v.1 = u.1
    · have hEq : u = v := Fin.ext h.symm
      subst hEq; simp
    · have hne : u ≠ v := fun heq => h (congrArg Fin.val heq).symm
      simp [h, hne]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [empIsAncStep_eq_ite, PTree.isAncAux_succ, Bool.false_eq_true, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, Nat.add_sub_cancel]
    by_cases huv : v.1 = u.1
    · have hEq : u = v := Fin.ext huv.symm
      subst hEq
      have htrue : ∀ r, ((empIsAncStep par u.1)^[r] (true, 0)).1 = true := fun r => by
        induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; simpa [empIsAncStep_eq_ite] using ihr
      simp only [↓reduceIte]
      exact htrue (k + 1)
    · have hne : u ≠ v := fun h => huv (congrArg Fin.val h).symm
      simp only [huv, hne, ↓reduceIte, hpar v]
      cases hp : T.parent v with
      | none =>
        have hfalse : ∀ r, ((empIsAncStep par u.1)^[r] (false, 0)).1 = false := fun r => by
          induction r with
          | zero => rfl
          | succ r ihr => rw [Function.iterate_succ_apply]; simpa [empIsAncStep_eq_ite] using ihr
        exact hfalse (k + 1)
      | some p =>
        exact ih p

private theorem foldl_append_length {α : Type*} (f : List α → ℕ → α) (k : ℕ) :
    ((List.range k).foldl (fun a i => a ++ [f a i]) []).length = k := by
  have h : ∀ (l : List ℕ) (acc : List α),
      (l.foldl (fun a i => a ++ [f a i]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
  simpa using h (List.range k) []

private theorem foldl_append_take {α : Type*} (f : List α → ℕ → α) (k j : ℕ) (hj : j ≤ k) :
    ((List.range k).foldl (fun a r => a ++ [f a r]) []).take j =
      (List.range j).foldl (fun a r => a ++ [f a r]) [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero =>
    rw [Nat.add_zero, List.take_of_length_le (by rw [foldl_append_length])]
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.take_append_of_le_length (by rw [foldl_append_length]; omega)]
    exact ih (by omega)

private theorem foldl_append_prefix {α : Type*} (f : List α → ℕ → α) (k : ℕ)
    {i j : ℕ} (hi : i < j) (hj : j ≤ k) :
    ((List.range j).foldl (fun a r => a ++ [f a r]) [])[i]'(by rw [foldl_append_length]; omega) =
      ((List.range k).foldl (fun a r => a ++ [f a r]) [])[i]'(by
        rw [foldl_append_length]; omega) := by
  have htake := foldl_append_take f k j hj
  have h := congrArg (fun l => l[i]?) htake
  rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by rw [foldl_append_length]; omega),
    List.getElem?_eq_getElem (by rw [foldl_append_length]; omega), Option.some.injEq] at h
  exact h.symm

private theorem foldl_append_getElem {α : Type*} (f : List α → ℕ → α) (k i : ℕ) (hi : i < k) :
    ((List.range k).foldl (fun a r => a ++ [f a r]) [])[i]'(by rw [foldl_append_length]; exact hi) =
      f ((List.range i).foldl (fun a r => a ++ [f a r]) []) i := by
  rw [← foldl_append_prefix f k (Nat.lt_succ_self i) (Nat.succ_le_of_lt hi)]
  have h1 : (List.range (i + 1)).foldl (fun a r => a ++ [f a r]) [] =
      (List.range i).foldl (fun a r => a ++ [f a r]) [] ++
        [f ((List.range i).foldl (fun a r => a ++ [f a r]) []) i] := by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h := congrArg (fun l => l[i]?) h1
  rw [List.getElem?_eq_getElem (by rw [foldl_append_length]; exact Nat.lt_succ_self i),
    List.getElem?_append_right (by rw [foldl_append_length])] at h
  simp only [foldl_append_length, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
  exact h

private theorem empPitermanStep_eq (A : FinATAInst) (cCode : ℕ) (d : Fin A.states.length)
    (T : PTree (badBranchStates A.states.length)) :
    empPitermanStep A.states cCode d.1 (empEncodeTree T) =
      (empEncodeTree (pitermanNext (badBranchNBA A.toATA) T
          (empDecodeChoice A.states.length cCode, d)),
       pitermanMinPrio (badBranchNBA A.toATA) T (empDecodeChoice A.states.length cCode, d)) := by
  let m := badBranchStates A.states.length
  rw [empPitermanStep_eq_pair]
  dsimp only
  let B := badBranchNBA A.toATA
  let a := (empDecodeChoice A.states.length cCode, d)
  let base := m + 1
  let par : List ℕ := (List.range m).map fun i => (empEncodeTree T / base ^ i) % base
  let deep : List ℕ := (List.range m).map fun i => (empEncodeTree T / base ^ (m + i)) % base
  have hpar : ∀ v : Fin m, par.getD v.1 0 = match T.parent v with | none => 0 | some u => u.1 + 1 :=
    fun v => by
      have hlt : v.1 < par.length := by simp [par]
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [par, List.getElem_map, List.getElem_range]
      dsimp only [base, m]
      convert empEncodeTree_par_digit T v using 1
      cases T.parent v <;> rfl
  have hdeep : ∀ q : Fin m, deep.getD q.1 0 =
      match T.deepest q with | none => 0 | some v => v.1 + 1 := fun q => by
    have hlt : q.1 < deep.length := by simp [deep]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [deep, List.getElem_map, List.getElem_range]
    dsimp only [base, m]
    convert empEncodeTree_deep_digit T q using 1
    cases T.deepest q <;> rfl
  let labelTab : List (List Bool) :=
    (List.range m).map fun v =>
      (List.range m).map fun q =>
        let dq := deep.getD q 0
        !(dq == 0) && empIsAnc par m v (dq - 1)
  have hlab : ∀ v q : Fin m, (labelTab.getD v.1 []).getD q.1 false = decide (q ∈ T.label v) := by
    intro v q
    have hv : v.1 < labelTab.length := by simp [labelTab]
    rw [List.getD_eq_getElem _ _ hv]
    simp only [labelTab, List.getElem_map, List.getElem_range]
    have hq : q.1 < ((List.range m).map fun q =>
        !(deep.getD q 0 == 0) && empIsAnc par m v.1 (deep.getD q 0 - 1)).length := by simp
    rw [List.getD_eq_getElem _ _ hq]
    simp only [List.getElem_map, List.getElem_range, hdeep q]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, PTree.label_iff_isAnc_deepest]
    cases hd : T.deepest q with
    | none => simp
    | some w =>
      simp only [Option.some.injEq, exists_eq_left', Nat.add_sub_cancel]
      rw [empIsAnc_eq_iter, empIsAnc_eq (m := m) T par
        (fun u => by convert hpar u using 1; cases T.parent u <;> rfl) m v w]
      simp [m]
  let sz : ℕ := (List.range m).countP fun v => (labelTab.getD v []).any id
  have hsz : sz = T.size := by
    have hcnt : ∀ v : Fin m, (labelTab.getD v.1 []).any id = decide (v.1 < T.size) := fun v => by
      have hv : v.1 < labelTab.length := by simp [labelTab]
      have hlen_row : (labelTab.getD v.1 []).length = m := by
        rw [List.getD_eq_getElem _ _ hv]; simp [labelTab]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, ← T.hactive v, Finset.Nonempty]
      simp only [List.any_eq_true, id_eq]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hb
        have hqm : q < m := by omega
        refine ⟨⟨q, hqm⟩, decide_eq_true_eq.mp ?_⟩
        rw [← hlab v ⟨q, hqm⟩, List.getD_eq_getElem _ _ hq]
        exact hget
      · rintro ⟨q, hq⟩
        refine ⟨true, ?_, rfl⟩
        have h1 := hlab v q
        have hql : q.1 < (labelTab.getD v.1 []).length := by omega
        rw [decide_eq_true hq, List.getD_eq_getElem _ _ hql] at h1
        rw [← h1]
        exact List.getElem_mem _
    have hsub : ∀ v, v ∈ (List.range m).filter (fun v => (labelTab.getD v []).any id) ↔
        v < T.size := fun v => by
      rw [List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hvm, ha⟩
        rw [hcnt ⟨v, hvm⟩] at ha; exact decide_eq_true_eq.mp ha
      · intro hvs
        have hvm : v < m := lt_of_lt_of_le hvs T.hsize
        exact ⟨hvm, by rw [hcnt ⟨v, hvm⟩]; exact decide_eq_true hvs⟩
    have hlen : ((List.range m).filter
        (fun v => (labelTab.getD v []).any id)).length = T.size := by
      have hnd := List.Nodup.filter (fun v => (labelTab.getD v []).any id)
        (List.nodup_range (n := m))
      rw [← List.toFinset_card_of_nodup hnd]
      have heq : ((List.range m).filter (fun v => (labelTab.getD v []).any id)).toFinset =
          Finset.range T.size := by
        ext x; rw [List.mem_toFinset, Finset.mem_range]; exact hsub x
      rw [heq, Finset.card_range]
    rw [show sz = ((List.range m).filter fun v => (labelTab.getD v []).any id).length from
      List.countP_eq_length_filter, hlen]
  let rawPar : List ℕ :=
    (List.range (2 * m)).map fun w =>
      if decide (w < sz) then par.getD w 0
      else if decide (w < 2 * sz) then (w - sz) + 1
      else 0
  have hrawPar : ∀ w : Fin (2 * m),
      rawPar.getD w.1 0 = match rawParent T w with | none => 0 | some p => p.1 + 1 := fun w => by
    have hw : w.1 < rawPar.length := by simp [rawPar]
    rw [List.getD_eq_getElem _ _ hw]
    simp only [rawPar, List.getElem_map, List.getElem_range, rawParent_eq, hsz, decide_eq_true_eq]
    split_ifs with h1 h2
    · rw [hpar ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩]
      cases T.parent ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩ <;> rfl
    · rfl
    · rfl
  let stepMat : List (List Bool) :=
    (List.range m).map fun q =>
      (List.range m).map fun q' => empBadBranchStep A.states cCode d.1 q q'
  have hstepMat : ∀ q q' : Fin m,
      (stepMat.getD q.1 []).getD q'.1 false = decide (q' ∈ B.trans q a) := fun q q' => by
    have h1 : q.1 < stepMat.length := by simp [stepMat]
    rw [List.getD_eq_getElem _ _ h1]
    simp only [stepMat, List.getElem_map, List.getElem_range]
    have h2 : q'.1 < ((List.range m).map fun q' =>
        empBadBranchStep A.states cCode d.1 q.1 q').length := by
      simp
    rw [List.getD_eq_getElem _ _ h2]
    simp only [List.getElem_map, List.getElem_range, empBadBranchStep_eq A cCode d q q']
    apply Bool.eq_iff_iff.mpr
    simp [B, a]
  let rawLab : List (List Bool) :=
    (List.range (2 * m)).map fun w =>
      if decide (w < sz) then
        let row := labelTab.getD w []
        (List.range m).map fun q' =>
          (List.range m).any fun q => row.getD q false && (stepMat.getD q []).getD q' false
      else if decide (w < 2 * sz) then
        let row := labelTab.getD (w - sz) []
        (List.range m).map fun q' =>
          let mode' := q' % (2 * A.states.length + 1)
          decide (0 < mode' ∧ mode' % 2 = 0) &&
            (List.range m).any fun q => row.getD q false && (stepMat.getD q []).getD q' false
      else List.replicate m false
  have hrawLab : ∀ (w : Fin (2 * m)) (q' : Fin m),
      (rawLab.getD w.1 (List.replicate m false)).getD q'.1 false =
        decide (q' ∈ rawLabel B T a w) := by
    intro w q'
    have hw : w.1 < rawLab.length := by simp [rawLab]
    rw [List.getD_eq_getElem _ _ hw]
    simp only [rawLab, List.getElem_map, List.getElem_range, rawLabel_eq, hsz, decide_eq_true_eq]
    split_ifs with h1 h2
    · have hq' : q'.1 < ((List.range m).map fun q' =>
          (List.range m).any fun q =>
            (labelTab.getD w.1 []).getD q false && (stepMat.getD q []).getD q' false).length := by
        simp
      rw [List.getD_eq_getElem _ _ hq']
      simp only [List.getElem_map, List.getElem_range]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨q, hq, hl, hs⟩
        exact ⟨⟨q, hq⟩, decide_eq_true_eq.mp (hlab ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩ ⟨q, hq⟩ ▸ hl),
          decide_eq_true_eq.mp (hstepMat ⟨q, hq⟩ q' ▸ hs)⟩
      · rintro ⟨q, hl, hs⟩
        exact ⟨q.1, q.2, by rw [hlab ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩ q]; exact decide_eq_true hl,
          by rw [hstepMat q q']; exact decide_eq_true hs⟩
    · have hq' : q'.1 < ((List.range m).map fun q' =>
          decide (0 < q' % (2 * A.states.length + 1) ∧ q' % (2 * A.states.length + 1) % 2 = 0) &&
            (List.range m).any fun q =>
              (labelTab.getD (w.1 - T.size) []).getD q false &&
                (stepMat.getD q []).getD q' false).length := by simp
      rw [List.getD_eq_getElem _ _ hq']
      simp only [List.getElem_map, List.getElem_range]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        Finset.mem_inter, Finset.mem_biUnion]
      have hacc : (0 < q'.1 % (2 * A.states.length + 1) ∧
          q'.1 % (2 * A.states.length + 1) % 2 = 0) ↔ q' ∈ B.acc := by
        simp only [B, badBranchNBA_acc]
        rw [Finset.mem_filter]
        simp only [badStateMode_val]
        exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
      rw [hacc]
      have hwsub : w.1 - T.size < m := by have := T.hsize; omega
      constructor
      · rintro ⟨ha', q, hq, hl, hs⟩
        exact ⟨⟨⟨q, hq⟩, decide_eq_true_eq.mp (hlab ⟨w.1 - T.size, hwsub⟩ ⟨q, hq⟩ ▸ hl),
          decide_eq_true_eq.mp (hstepMat ⟨q, hq⟩ q' ▸ hs)⟩, ha'⟩
      · rintro ⟨⟨q, hl, hs⟩, ha'⟩
        exact ⟨ha', q.1, q.2, by rw [hlab ⟨w.1 - T.size, hwsub⟩ q]; exact decide_eq_true hl,
          by rw [hstepMat q q']; exact decide_eq_true hs⟩
    · simp [List.getD, q'.2]
  let mergeLab : List (List Bool) :=
    (List.range (2 * m)).foldl (fun acc w => acc ++ [empMergeRow m sz rawPar rawLab acc w]) []
  have hmergeLab : ∀ (w : Fin (2 * m)) (q : Fin m),
      (mergeLab.getD w.1 []).getD q.1 false = decide (q ∈ mergeLabel B T a w) := by
    have hstr : ∀ (idx : ℕ) (hidx : idx < 2 * m) (q : Fin m),
        (mergeLab.getD idx []).getD q.1 false = decide (q ∈ mergeLabel B T a ⟨idx, hidx⟩) := by
      intro idx
      induction idx using Nat.strongRecOn with
      | ind idx ih =>
        intro hidx q
        have hml : idx < mergeLab.length := by rw [foldl_append_length]; exact hidx
        rw [List.getD_eq_getElem _ _ hml]
        rw [show mergeLab[idx]'hml =
            empMergeRow m sz rawPar rawLab
              ((List.range idx).foldl (fun acc w => acc ++ [empMergeRow m sz rawPar rawLab acc w])
                []) idx from foldl_append_getElem _ (2 * m) idx hidx]
        generalize hacc_def :
          (List.range idx).foldl (fun acc w => acc ++ [empMergeRow m sz rawPar rawLab acc w]) [] =
            acc
        rw [empMergeRow_eq_ite]
        dsimp only
        rw [hrawPar ⟨idx, hidx⟩]
        cases hp : rawParent T ⟨idx, hidx⟩ with
        | none =>
          rw [mergeLabel_none B T a hp]
          simp only [beq_self_eq_true, ↓reduceIte, hsz, decide_eq_true_eq]
          split_ifs with hlt
          · exact hrawLab ⟨idx, hidx⟩ q
          · simp [List.getD, q.2]
        | some p =>
          have hplt : p.1 < idx := rawParent_lt T hp
          rw [mergeLabel_some B T a hp]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
            Nat.add_sub_cancel]
          have hqlt : q.1 < ((List.range m).map fun q =>
              (rawLab.getD idx (List.replicate m false)).getD q false &&
                (acc.getD p.1 (List.replicate m false)).getD q false &&
                !(List.range idx).any fun w' =>
                  rawPar.getD w' 0 == p.1 + 1 &&
                    (acc.getD w' (List.replicate m false)).getD q false).length := by simp
          rw [List.getD_eq_getElem _ _ hqlt]
          simp only [List.getElem_map, List.getElem_range]
          have hacc_eq : ∀ (r : ℕ) (hr : r < idx),
              (acc.getD r (List.replicate m false)).getD q.1 false =
                decide (q ∈ mergeLabel B T a ⟨r, lt_trans hr hidx⟩) := fun r hr => by
            rw [← hacc_def]
            have hr1 : r < ((List.range idx).foldl (fun acc w =>
                acc ++ [empMergeRow m sz rawPar rawLab acc w]) []).length := by
              rw [foldl_append_length]; exact hr
            rw [List.getD_eq_getElem _ _ hr1,
              foldl_append_prefix _ (2 * m) hr (le_of_lt hidx)]
            have hr2 : r < mergeLab.length := by rw [foldl_append_length]; omega
            have hget := ih r hr (lt_trans hr hidx) q
            rwa [List.getD_eq_getElem _ _ hr2] at hget
          rw [hrawLab ⟨idx, hidx⟩ q, hacc_eq p.1 hplt]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
            decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion,
            Finset.mem_univ, true_and, not_exists]
          refine and_congr Iff.rfl ⟨fun h w' => ?_, fun h w' hw' => ?_⟩
          · split_ifs with hw' hpw'
            · intro hqw'
              have := h w'.1 hw'
              rw [hrawPar w', hpw', hacc_eq w'.1 hw'] at this
              exact this ⟨by simp, decide_eq_true hqw'⟩
            · simp
            · simp
          · have h1 := h ⟨w', lt_trans hw' hidx⟩
            simp only [hw', ↓reduceIte] at h1
            rw [hrawPar ⟨w', lt_trans hw' hidx⟩, hacc_eq w' hw']
            intro ⟨hp1, hq1⟩
            cases hpw' : rawParent T ⟨w', lt_trans hw' hidx⟩ with
            | none => rw [hpw'] at hp1; simp at hp1
            | some p' =>
              rw [hpw'] at hp1
              by_cases hpp : p' = p
              · subst hpp
                simp only [hpw', ↓reduceIte] at h1
                exact h1 (decide_eq_true_eq.mp hq1)
              · have : p'.1 ≠ p.1 := fun heq => hpp (Fin.ext heq)
                simp [this] at hp1
    intro w q; exact hstr w.1 w.2 q
  have hmergeLab_nonempty : ∀ w : Fin (2 * m),
      (mergeLab.getD w.1 []).any id = decide (mergeLabel B T a w).Nonempty := fun w => by
    have hw : w.1 < mergeLab.length := by rw [foldl_append_length]; exact w.2
    have hrow_len : (mergeLab.getD w.1 []).length = m := by
      rw [List.getD_eq_getElem _ _ hw, foldl_append_getElem _ (2 * m) w.1 w.2]
      generalize
        (List.range w.1).foldl (fun acc w => acc ++ [empMergeRow m sz rawPar rawLab acc w]) [] = acc
      rw [empMergeRow_eq_ite]
      dsimp only
      split_ifs
      · have hrl : w.1 < rawLab.length := by simp [rawLab]
        rw [List.getD_eq_getElem _ _ hrl]
        simp only [rawLab, List.getElem_map, List.getElem_range]
        split_ifs; simp
      · simp
      · simp
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Finset.Nonempty]
    simp only [List.any_eq_true, id_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hb
      have hqm : q < m := by omega
      refine ⟨⟨q, hqm⟩, decide_eq_true_eq.mp ?_⟩
      rw [← hmergeLab w ⟨q, hqm⟩, List.getD_eq_getElem _ _ hq]
      exact hget
    · rintro ⟨q, hq⟩
      refine ⟨true, ?_, rfl⟩
      have h1 := hmergeLab w q
      have hql : q.1 < (mergeLab.getD w.1 []).length := by omega
      rw [decide_eq_true hq, List.getD_eq_getElem _ _ hql] at h1
      rw [← h1]
      exact List.getElem_mem _
  let greenList : List Bool :=
    (List.range (2 * m)).map fun u =>
      let rowU := mergeLab.getD u []
      rowU.any id &&
      (List.range m).all fun q =>
        !(rowU.getD q false) ||
        (List.range (2 * m)).any fun w =>
          rawPar.getD w 0 == u + 1 && (mergeLab.getD w []).getD q false
  have hgreen : ∀ u : Fin (2 * m), greenList.getD u.1 false = isGreen B T a u := fun u => by
    have hu : u.1 < greenList.length := by simp [greenList]
    rw [List.getD_eq_getElem _ _ hu]
    simp only [greenList, List.getElem_map, List.getElem_range, hmergeLab_nonempty u]
    apply Bool.eq_iff_iff.mpr
    simp only [isGreen_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq]
    refine and_congr Iff.rfl ⟨fun h q hq => ?_, fun h q hq => ?_⟩
    · have h1 := h q.1 q.2
      rw [hmergeLab u q, decide_eq_true hq] at h1
      rcases h1 with hf | ⟨w, hw, hpw, hqw⟩
      · cases hf
      · refine ⟨⟨w, hw⟩, ?_, decide_eq_true_eq.mp (hmergeLab ⟨w, hw⟩ q ▸ hqw)⟩
        rw [hrawPar ⟨w, hw⟩] at hpw
        cases hp : rawParent T ⟨w, hw⟩ with
        | none => rw [hp] at hpw; dsimp only at hpw; omega
        | some p =>
          rw [hp] at hpw; dsimp only at hpw
          exact congrArg some (Fin.ext (Nat.succ.inj hpw))
    · rw [hmergeLab u ⟨q, hq⟩]
      by_cases hmem : ⟨q, hq⟩ ∈ mergeLabel B T a u
      · right
        obtain ⟨w, hpw, hqw⟩ := h ⟨q, hq⟩ hmem
        refine ⟨w.1, w.2, ?_, ?_⟩
        · rw [hrawPar w, hpw]
        · rw [hmergeLab w ⟨q, hq⟩]; exact decide_eq_true hqw
      · left; exact decide_eq_false hmem
  let aliveList : List Bool :=
    (List.range (2 * m)).foldl
      (fun acc u => acc ++ [empAliveStep sz rawPar mergeLab greenList acc u]) []
  have halive : ∀ u : Fin (2 * m), aliveList.getD u.1 false = isAlive B T a u := by
    have hstr : ∀ (idx : ℕ) (hidx : idx < 2 * m),
        aliveList.getD idx false = isAlive B T a ⟨idx, hidx⟩ := by
      intro idx
      induction idx using Nat.strongRecOn with
      | ind idx ih =>
        intro hidx
        have hal : idx < aliveList.length := by rw [foldl_append_length]; exact hidx
        rw [List.getD_eq_getElem _ _ hal]
        rw [show aliveList[idx]'hal =
            empAliveStep sz rawPar mergeLab greenList
              ((List.range idx).foldl (fun acc u =>
                acc ++ [empAliveStep sz rawPar mergeLab greenList acc u]) []) idx from
          foldl_append_getElem _ (2 * m) idx hidx]
        generalize hacc_def :
          (List.range idx).foldl
            (fun acc u => acc ++ [empAliveStep sz rawPar mergeLab greenList acc u]) [] = acc
        rw [empAliveStep_eq_ite]
        dsimp only
        rw [hsz, hmergeLab_nonempty ⟨idx, hidx⟩, hrawPar ⟨idx, hidx⟩]
        cases hp : rawParent T ⟨idx, hidx⟩ with
        | none =>
          rw [isAlive_none B T a hp]
          dsimp only
          simp only [decide_eq_true_eq, beq_self_eq_true, ↓reduceIte]
          split_ifs <;> simp
        | some p =>
          have hplt : p.1 < idx := rawParent_lt T hp
          rw [isAlive_some B T a hp]
          have hp_acc : acc.getD p.1 false = isAlive B T a p := by
            rw [← hacc_def]
            have hp1 : p.1 < ((List.range idx).foldl (fun acc u =>
                acc ++ [empAliveStep sz rawPar mergeLab greenList acc u]) []).length := by
              rw [foldl_append_length]; exact hplt
            rw [List.getD_eq_getElem _ _ hp1,
              foldl_append_prefix _ (2 * m) hplt (le_of_lt hidx)]
            have hp2 : p.1 < aliveList.length := by rw [foldl_append_length]; omega
            have := ih p.1 hplt (lt_trans hplt hidx)
            rwa [List.getD_eq_getElem _ _ hp2] at this
          dsimp only
          simp only [decide_eq_true_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq,
            ↓reduceIte, Nat.add_sub_cancel]
          rw [hp_acc, hgreen p]
    intro u; exact hstr u.1 u.2
  let surv : List ℕ := (List.range (2 * m)).filter fun u => aliveList.getD u false
  have hsurv_eq : surv = (survivingNodes B T a).map Fin.val := by
    rw [survivingNodes_eq_filter]
    dsimp only [surv]
    rw [list_range_eq_map_finRange (2 * m), List.filter_map]
    congr 1
    refine List.filter_congr fun u _ => ?_
    exact halive u
  have hsurv_len : surv.length = (survivingNodes B T a).length := by rw [hsurv_eq, List.length_map]
  have hsurv_min : min surv.length m = (survivingNodes B T a).length := by
    rw [hsurv_len]; exact Nat.min_eq_left (survivingNodes_length_le B T a)
  have hsurv_get : ∀ i (hi : i < (survivingNodes B T a).length),
      surv.getD i 0 = ((survivingNodes B T a)[i]'hi).1 := fun i hi => by
    have hi' : i < surv.length := hsurv_len ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    simp [hsurv_eq]
  change (empDigitsToNat base
      (((List.range m).map fun i =>
          if decide (i < min surv.length m) then
            let pCode := rawPar.getD (surv.getD i 0) 0
            if pCode == 0 then 0
            else empLastWherePlusOne (min surv.length m) fun j => surv.getD j 0 == pCode - 1
          else 0) ++
       ((List.range m).map fun q =>
          empLastWherePlusOne (min surv.length m) fun i =>
            (mergeLab.getD (surv.getD i 0) []).getD q false)),
      if sz == 0 then 1
      else min (2 * empFirstWhere sz (fun u => !(aliveList.getD u false)) m + 1)
        (min (2 * empFirstWhere sz (fun u => aliveList.getD u false && greenList.getD u false) m +
          2) (2 * m + 1))) =
    (empEncodeTree (pitermanNext B T a), pitermanMinPrio B T a)
  apply Prod.ext
  · -- Show `tCode' = empEncodeTree (pitermanNext B T a)`!
    rw [empEncodeTree_eq]
    dsimp only
    congr 1
    rw [hsurv_min]
    congr 1
    · -- `newPar` matches `(pitermanNext B T a).parent`!
      apply List.ext_getElem (by simp [m])
      intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk,
        pitermanNext_parent]
      by_cases hlt : i < (survivingNodes B T a).length
      · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, hsurv_get i hlt,
          hrawPar ((survivingNodes B T a)[i]'hlt)]
        cases hp : rawParent T ((survivingNodes B T a)[i]'hlt) with
        | none => rfl
        | some p =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
            Nat.add_sub_cancel]
          have hav := (List.mem_filter.mp (List.getElem_mem hlt)).2
          have hap := (isAlive_parent B T a hav hp).1
          obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B T a hap
          rw [hidx, empLastWherePlusOne_eq_find?]
          have hmem : idx.1 ∈ (List.range (survivingNodes B T a).length).reverse := by
            simp [hlt_idx]
          cases hf : (List.range (survivingNodes B T a).length).reverse.find?
              (fun j => surv.getD j 0 == p.1) with
          | none =>
            have := List.find?_eq_none.mp hf idx.1 hmem
            rw [hsurv_get idx.1 hlt_idx, hget_idx] at this; simp at this
          | some j =>
            have hj_mem := List.mem_of_find?_eq_some hf
            rw [List.mem_reverse, List.mem_range] at hj_mem
            have hj_sat := List.find?_some hf
            have hj_eq := beq_iff_eq.mp hj_sat
            rw [hsurv_get j hj_mem] at hj_eq
            have hnodup : (survivingNodes B T a).Nodup :=
              (survivingNodes_pairwise B T a).imp fun h => fun heq => by subst heq; omega
            have hfin : (survivingNodes B T a)[j]'hj_mem = (survivingNodes B T a)[idx.1]'hlt_idx :=
              Fin.ext (hj_eq.trans (congrArg Fin.val hget_idx).symm)
            have hji : j = idx.1 := (List.Nodup.getElem_inj_iff hnodup).mp hfin
            rw [hji]
      · simp [hlt]
    · -- `newDeep` matches `(pitermanNext B T a).deepest`!
      apply List.ext_getElem (by simp [m])
      intro q hq1 hq2
      simp only [List.length_map, List.length_range] at hq1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk,
        empLastWherePlusOne_eq_find?, PTree.deepest_eq_find]
      dsimp only [m] at hq1 ⊢
      set qf : Fin (badBranchStates A.states.length) := ⟨q, hq1⟩
      have hpred : ∀ i (hi : i < (survivingNodes B T a).length),
          (mergeLab.getD (surv.getD i 0) []).getD q false =
            decide (qf ∈ (pitermanNext B T a).label ⟨i, lt_of_lt_of_le hi
              (survivingNodes_length_le B T a)⟩) := fun i hi => by
        rw [hsurv_get i hi, hmergeLab ((survivingNodes B T a)[i]'hi) qf]
        simp [pitermanNext_label, hi]
      have hgt_false : ∀ v : Fin (badBranchStates A.states.length),
          (survivingNodes B T a).length ≤ v.1 →
          decide (qf ∈ (pitermanNext B T a).label v) = false := fun v hv => by
        have hnot : ¬ v.1 < (survivingNodes B T a).length := by omega
        simp [pitermanNext_label, hnot]
      cases hf1 : (List.range (survivingNodes B T a).length).reverse.find?
          (fun i => (mergeLab.getD (surv.getD i 0) []).getD q false) with
      | none =>
        have hf2 : (List.finRange (badBranchStates A.states.length)).reverse.find?
            (fun v => decide (qf ∈ (pitermanNext B T a).label v)) = none := by
          apply List.find?_eq_none.mpr
          intro v _
          by_cases hv : v.1 < (survivingNodes B T a).length
          · have hmem : v.1 ∈ (List.range (survivingNodes B T a).length).reverse := by
              simp [hv]
            have h0 := List.find?_eq_none.mp hf1 v.1 hmem
            rw [← hpred v.1 hv]
            exact h0
          · rw [hgt_false v (by omega)]
            exact Bool.false_ne_true
        rw [hf2]
      | some i =>
        have hi_mem := List.mem_of_find?_eq_some hf1
        rw [List.mem_reverse, List.mem_range] at hi_mem
        have hi_sat := List.find?_some hf1
        let vi : Fin (badBranchStates A.states.length) :=
          ⟨i, lt_of_lt_of_le hi_mem (survivingNodes_length_le B T a)⟩
        have hvi_sat : decide (qf ∈ (pitermanNext B T a).label vi) = true := by
          rw [← hpred i hi_mem]; exact hi_sat
        cases hf2 : (List.finRange (badBranchStates A.states.length)).reverse.find?
            (fun v => decide (qf ∈ (pitermanNext B T a).label v)) with
        | none =>
          have hmem : vi ∈ (List.finRange (badBranchStates A.states.length)).reverse := by simp
          have h0 := List.find?_eq_none.mp hf2 vi hmem
          exact (h0 hvi_sat).elim
        | some v =>
          have hv_sat := List.find?_some hf2
          have hv_lt : v.1 < (survivingNodes B T a).length := by
            by_contra hge
            have h0 := hgt_false v (by omega)
            rw [hv_sat] at h0; exact Bool.noConfusion h0
          have hv_le_i : v.1 ≤ i := by
            by_contra hlt
            push Not at hlt
            obtain ⟨_, idx, hidx_lt, hidx_eq, hbefore⟩ :=
              List.find?_eq_some_iff_getElem.mp hf1
            simp only [List.length_reverse, List.length_range, List.getElem_reverse,
              List.getElem_range] at hidx_lt hidx_eq hbefore
            let j : ℕ := (survivingNodes B T a).length - 1 - v.1
            have hj_lt : j < idx := by omega
            have hbj := hbefore j hj_lt
            have hval : (survivingNodes B T a).length - 1 - j = v.1 := by omega
            rw [hval, hpred v.1 hv_lt] at hbj
            rw [hv_sat] at hbj
            exact Bool.noConfusion hbj
          have hi_le_v : i ≤ v.1 := by
            by_contra hlt
            push Not at hlt
            obtain ⟨_, idx, hidx_lt, hidx_eq, hbefore⟩ :=
              List.find?_eq_some_iff_getElem.mp hf2
            simp only [List.length_reverse, List.length_finRange, List.getElem_reverse,
              List.getElem_finRange] at hidx_lt hidx_eq hbefore
            have hidx_val : badBranchStates A.states.length - 1 - idx = v.1 :=
              congrArg Fin.val hidx_eq
            let j : ℕ := badBranchStates A.states.length - 1 - i
            have hj_lt : j < idx := by omega
            have hbj := hbefore j hj_lt
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, Fin.cast_mk] at hbj
            have hfin : (⟨badBranchStates A.states.length - 1 - j, by omega⟩ :
                Fin (badBranchStates A.states.length)) = vi := Fin.ext (by dsimp [vi]; omega)
            rw [hfin] at hbj
            exact hbj (decide_eq_true_eq.mp hvi_sat)
          have heq : i = v.1 := le_antisymm hi_le_v hv_le_i
          rw [heq]
  · -- Show `minPrio = pitermanMinPrio B T a`!
    rw [pitermanMinPrio_eq, pitermanE_eq_find, pitermanF_eq_find]
    simp only [hsz, beq_iff_eq]
    split_ifs with h0
    · rfl
    · have hE : empFirstWhere T.size (fun u => aliveList.getD u false && greenList.getD u false) m =
          ((List.range T.size).find? fun u =>
            if hu : u < 2 * m then isAlive B T a ⟨u, hu⟩ && isGreen B T a ⟨u, hu⟩ else false).getD
            m := by
        rw [empFirstWhere_eq_find?]
        congr 1
        refine List.find?_congr fun u hu => ?_
        rw [List.mem_range] at hu
        have hu2 : u < 2 * m := by have := T.hsize; dsimp only [m]; omega
        simp only [hu2, ↓reduceDIte, halive ⟨u, hu2⟩, hgreen ⟨u, hu2⟩]
      have hF : empFirstWhere T.size (fun u => !(aliveList.getD u false)) m =
          ((List.range T.size).find? fun u =>
            if hu : u < 2 * m then !(isAlive B T a ⟨u, hu⟩) else false).getD m := by
        rw [empFirstWhere_eq_find?]
        congr 1
        refine List.find?_congr fun u hu => ?_
        rw [List.mem_range] at hu
        have hu2 : u < 2 * m := by have := T.hsize; dsimp only [m]; omega
        simp only [hu2, ↓reduceDIte, halive ⟨u, hu2⟩]
      rw [hE, hF]

/-- **Bisimulation Equivalence**: Player 0 wins the concrete finite parity game `emptinessFinGame A`
from `empInitCode A` iff Player 0 wins `emptinessGame A.toATA` from `emptinessInit A.toATA`. -/
theorem emptinessFinGame_wins_iff (A : FinATAInst) :
    PlayerWinsOn (emptinessFinGame A).toParityGame.toGame .zero
        {⟨empInitCode A, empInitCode_lt A⟩} ↔
      PlayerWinsOn (emptinessGame A.toATA).toGame .zero {emptinessInit A.toATA} := by
  have hinit : empEncodeVert (emptinessInit A.toATA) = ⟨empInitCode A, empInitCode_lt A⟩ :=
    Fin.ext (empInitCode_eq A)
  rw [← hinit]
  refine (parityGame_bisim_playerWinsOn (emptinessGame A.toATA)
    (emptinessFinGame A).toParityGame empEncodeVert (emptinessFinGame_prio_le A)
    ?_ ?_ ?_ ?_ (emptinessInit A.toATA)).symm
  · intro x
    cases x with
    | p0 T S prio =>
      have hlt := empEncodeP0_lt (empEncodeTree_lt T) (empEncodeFinset_lt S) prio.2
      have hnot : ¬ empP0Count A.states.length ≤
          empEncodeP0 A.states.length (empEncodeTree T) (empEncodeFinset S) prio.1 := by omega
      simp [empOwnerIsOne_eq, hnot]
    | p1 T S c =>
      simp [empOwnerIsOne_eq, empEncodeP1_eq]
      omega
  · intro x y hxy
    cases x with
    | p0 T S prio =>
      cases y with
      | p0 _ _ _ => exact False.elim hxy
      | p1 T' S' c =>
        rcases hxy with ⟨rfl, rfl, hval⟩
        change empEncodeVert (.p1 T' S' c) ∈
          (emptinessFinGame A).adj (empEncodeVert (.p0 T' S' prio))
        simp only [emptinessFinGame_adj, List.mem_pmap, Fin.ext_iff, exists_prop, exists_eq_right]
        rw [empAdj_eq]; dsimp only
        have hlt := empEncodeP0_lt (empEncodeTree_lt T') (empEncodeFinset_lt S') prio.2
        simp only [empEncodeVert_p0_val, hlt, decide_true, ↓reduceIte]
        obtain ⟨_, hsdec, htdec⟩ := empEncodeP0_decode (empEncodeFinset_lt S') prio.2
        rw [hsdec, htdec]
        refine List.mem_map.mpr ⟨empEncodeChoice c, ?_, rfl⟩
        rw [List.mem_filter, List.mem_range]
        refine ⟨empEncodeChoice_lt c, ?_⟩
        rw [empIsValidLocal_eq A, empDecodeFinset_encodeFinset, empDecodeChoice_encodeChoice]
        exact hval
    | p1 T S c =>
      obtain ⟨d, hd_mem, hd_dia, rfl⟩ := hxy
      change empEncodeVert (emptinessStepP0 A.toATA T S c d) ∈
        (emptinessFinGame A).adj (empEncodeVert (.p1 T S c))
      simp only [emptinessFinGame_adj, List.mem_pmap, Fin.ext_iff, exists_prop, exists_eq_right]
      rw [empAdj_eq]; dsimp only
      have hge : ¬ empEncodeP1 A.states.length (empEncodeTree T) (empEncodeFinset S)
          (empEncodeChoice c) < empP0Count A.states.length := by
        rw [empEncodeP1_eq]; omega
      simp only [empEncodeVert_p1_val, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hcdec, hsdec, htdec⟩ :=
        empEncodeP1_decode (empEncodeFinset_lt S) (empEncodeChoice_lt c)
      rw [hcdec, hsdec, htdec]
      refine List.mem_map.mpr ⟨d.1, ?_, ?_⟩
      · rw [List.mem_filter, List.mem_range]
        refine ⟨d.2, ?_⟩
        rw [Bool.and_eq_true, empReachLocal_eq A, empDecodeChoice_encodeChoice,
          empDecodeFinset_encodeFinset, finATA_isDiamond_eq A d]
        exact ⟨decide_eq_true hd_mem, hd_dia⟩
      · rw [empPitermanStep_eq A, empNextActive_eq A, empDecodeChoice_encodeChoice,
          empDecodeFinset_encodeFinset]
        rfl
  · intro x y' hxy'
    cases x with
    | p0 T S prio =>
      change y' ∈ (emptinessFinGame A).adj (empEncodeVert (.p0 T S prio)) at hxy'
      simp only [emptinessFinGame_adj, List.mem_pmap] at hxy'
      obtain ⟨u, hu, rfl⟩ := hxy'
      rw [empAdj_eq] at hu; dsimp only at hu
      have hlt := empEncodeP0_lt (empEncodeTree_lt T) (empEncodeFinset_lt S) prio.2
      simp only [empEncodeVert_p0_val, hlt, decide_true, ↓reduceIte] at hu
      obtain ⟨_, hsdec, htdec⟩ := empEncodeP0_decode (empEncodeFinset_lt S) prio.2
      rw [hsdec, htdec] at hu
      obtain ⟨cCode, hcMem, rfl⟩ := List.mem_map.mp hu
      rw [List.mem_filter, List.mem_range] at hcMem
      let c := empDecodeChoice A.states.length cCode
      refine ⟨.p1 T S c, ⟨rfl, rfl, ?_⟩, Fin.ext ?_⟩
      · rw [empIsValidLocal_eq A, empDecodeFinset_encodeFinset] at hcMem
        exact hcMem.2
      · dsimp only [c]
        simp only [empEncodeVert_p1_val, empEncodeChoice_decodeChoice hcMem.1]
    | p1 T S c =>
      change y' ∈ (emptinessFinGame A).adj (empEncodeVert (.p1 T S c)) at hxy'
      simp only [emptinessFinGame_adj, List.mem_pmap] at hxy'
      obtain ⟨u, hu, rfl⟩ := hxy'
      rw [empAdj_eq] at hu; dsimp only at hu
      have hge : ¬ empEncodeP1 A.states.length (empEncodeTree T) (empEncodeFinset S)
          (empEncodeChoice c) < empP0Count A.states.length := by
        rw [empEncodeP1_eq]; omega
      simp only [empEncodeVert_p1_val, hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hu
      obtain ⟨hcdec, hsdec, htdec⟩ :=
        empEncodeP1_decode (empEncodeFinset_lt S) (empEncodeChoice_lt c)
      rw [hcdec, hsdec, htdec] at hu
      obtain ⟨d, hdMem, rfl⟩ := List.mem_map.mp hu
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at hdMem
      let df : Fin A.states.length := ⟨d, hdMem.1⟩
      rw [empReachLocal_eq A _ _ df, empDecodeChoice_encodeChoice, empDecodeFinset_encodeFinset,
        finATA_isDiamond_eq A df, decide_eq_true_eq] at hdMem
      refine ⟨emptinessStepP0 A.toATA T S c df, ⟨df, hdMem.2.1, hdMem.2.2, rfl⟩, Fin.ext ?_⟩
      simp only [empEncodeVert_p0_val, emptinessStepP0_eq]
      rw [empPitermanStep_eq A _ df T, empNextActive_eq A _ _ df, empDecodeChoice_encodeChoice,
        empDecodeFinset_encodeFinset]
  · intro seq _
    have hprio_eq : ∀ k, (emptinessFinGame A).toParityGame.priority (empEncodeVert (seq k)) =
        (emptinessGame A.toATA).priority (seq k) := fun k => by
      cases h : seq k with
      | p0 T S prio =>
        have hlt := empEncodeP0_lt (empEncodeTree_lt T) (empEncodeFinset_lt S) prio.2
        have hmod :=
          (empEncodeP0_decode (tCode := empEncodeTree T) (empEncodeFinset_lt S) prio.2).1
        simp [empPrio_eq, hlt, hmod]
      | p1 T S c =>
        have hge : ¬ empEncodeP1 A.states.length (empEncodeTree T) (empEncodeFinset S)
            (empEncodeChoice c) < empP0Count A.states.length := by
          rw [empEncodeP1_eq]; omega
        simp [empPrio_eq, hge]
    have hmap : seq.map (emptinessGame A.toATA).priority =
        (seq.map empEncodeVert).map (emptinessFinGame A).toParityGame.priority :=
      DFunLike.ext _ _ fun k => (hprio_eq k).symm
    simp [mem_maxParityWin_iff, hmap]

/-! ### Part 5: Explicit Polynomial-Exponent Bound `empExpBound` -/

/-- Explicit polynomial-in-`n` exponent `L(A)` satisfying
`empNumVerts n * (empNumVerts n + 1) ^ (empM n + 1) + 1 ≤ 2 ^ empExpBound A`. -/
@[expose] def empExpBound (A : FinATAInst) : ℕ :=
  let n := A.states.length
  let m := empM n
  let eV := 2 * m * (m + 1) + 3 * n + 2 * m + 4
  (eV + 1) * (m + 2)

theorem empExpBound_eq_mul (A : FinATAInst) :
    empExpBound A =
      let n := A.states.length
      let m := empM n
      let eV := 2 * m * (m + 1) + 3 * n + 2 * m + 4
      (eV + 1) * (m + 2) := rfl

theorem empNumVerts_le_two_pow (n : ℕ) :
    let m := empM n
    empNumVerts n ≤ 2 ^ (2 * m * (m + 1) + 3 * n + 2 * m + 4) := by
  intro m
  have h1 : m + 1 ≤ 2 ^ (m + 1) := le_of_lt Nat.lt_two_pow_self
  have hT : empTBound n ≤ 2 ^ (2 * m * (m + 1)) := by
    rw [empTBound_eq]
    calc (m + 1) ^ (2 * m) ≤ (2 ^ (m + 1)) ^ (2 * m) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((m + 1) * (2 * m)) := (Nat.pow_mul 2 (m + 1) (2 * m)).symm
      _ = 2 ^ (2 * m * (m + 1)) := by rw [Nat.mul_comm]
  have hPC : empPBound n + empCBound n ≤ 2 ^ (2 * n + 2 * m + 4) := by
    rw [empPBound_eq, empCBound_eq]
    have hp : 2 * m + 3 ≤ 2 ^ (2 * n + 2 * m + 3) :=
      (le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : 2 ^ (2 * n) ≤ 2 ^ (2 * n + 2 * m + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * m + 3 + 2 ^ (2 * n) ≤ 2 ^ (2 * n + 2 * m + 3) + 2 ^ (2 * n + 2 * m + 3) :=
          Nat.add_le_add hp hc
      _ = 2 ^ (2 * n + 2 * m + 4) := by
          conv_rhs => rw [show 2 * n + 2 * m + 4 = (2 * n + 2 * m + 3) + 1 by omega, Nat.pow_succ]
          omega
  rw [empNumVerts_eq, empP0Count_eq, empP1Count_eq, empSBound_eq]
  calc empTBound n * 2 ^ n * empPBound n + empTBound n * 2 ^ n * empCBound n
      = empTBound n * 2 ^ n * (empPBound n + empCBound n) := by rw [Nat.mul_add]
    _ ≤ 2 ^ (2 * m * (m + 1)) * 2 ^ n * 2 ^ (2 * n + 2 * m + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hT) hPC
    _ = 2 ^ (2 * m * (m + 1) + n + (2 * n + 2 * m + 4)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
    _ = 2 ^ (2 * m * (m + 1) + 3 * n + 2 * m + 4) := by congr 1; omega

/-- Exponential padding bound: the synchronous SPM iteration budget fits in `2 ^ empExpBound A`. -/
theorem empExpBound_spec (A : FinATAInst) :
    empNumVerts A.states.length * (empNumVerts A.states.length + 1) ^ (empM A.states.length + 1) +
        1 ≤
      2 ^ empExpBound A := by
  set n := A.states.length
  set m := empM n
  set eV := 2 * m * (m + 1) + 3 * n + 2 * m + 4
  have hV : empNumVerts n ≤ 2 ^ eV := empNumVerts_le_two_pow n
  have hV1 : empNumVerts n + 1 ≤ 2 ^ (eV + 1) := by
    have hpos : 1 ≤ 2 ^ eV := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  calc empNumVerts n * (empNumVerts n + 1) ^ (m + 1) + 1
      ≤ (empNumVerts n + 1) * (empNumVerts n + 1) ^ (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        have : 1 ≤ (empNumVerts n + 1) ^ (m + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega
    _ = (empNumVerts n + 1) ^ (m + 2) := by ring
    _ ≤ (2 ^ (eV + 1)) ^ (m + 2) := Nat.pow_le_pow_left hV1 _
    _ = 2 ^ ((eV + 1) * (m + 2)) := (Nat.pow_mul 2 _ _).symm

end Papers.arxiv_1602_00912

