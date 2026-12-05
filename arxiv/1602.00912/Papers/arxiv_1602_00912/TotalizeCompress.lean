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

import Mathlib.Data.Finset.Card

/-!
# Dead-End Totalization and Priority Compression for Finite Parity Games

Provides two winning-region-preserving transformations on finite parity games `FinParityGame`:

1. `totalizeGame` (`Fin N → Fin (N + 2)`): eliminates dead ends by routing Player-1 dead ends to
   an absorbing even self-loop sink (`N`, priority `0`) and Player-0 dead ends to an absorbing odd
   self-loop sink (`N + 1`, priority `1`).
2. `compressGame` (`Fin M → Fin M`): compresses arbitrary natural-number priorities into
   `{0, ..., 2 * M - 1}` while strictly preserving priority order and parity using raw
   strict-predecessor counts `compressedPrio` (requiring no deduplication).

## Main definitions

- `totalizeGame`: dead-end-free extension of `FinParityGame N` on `Fin (N + 2)`.
- `compressedPrio`: strictly monotone, parity-preserving priority compression `< 2 * M`.
- `compressGame`: priority-compressed `FinParityGame M`.

## Main results

- `totalizeGame_adj_ne_nil`: every vertex of `totalizeGame G` has at least one outgoing edge.
- `totalizeGame_wins_iff`: Player 0 wins `totalizeGame G` from `v` iff Player 0 wins `G` from `v`.
- `compressedPrio_lt`, `compressedPrio_even_iff`, `compressedPrio_lt_of_lt`: order and parity
  properties of `compressedPrio`.
- `compressGame_wins_iff`: Player 0 wins `compressGame G` from `v` iff Player 0 wins `G` from `v`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-- Totalize a finite parity game `G` on `Fin N` into a dead-end-free parity game on `Fin (N + 2)`
by redirecting Player-1 dead-ends to an even self-loop sink `N` (priority `0`) and Player-0
dead-ends to an odd self-loop sink `N + 1` (priority `1`). -/
@[expose, simps] def totalizeGame {N : ℕ} (G : FinParityGame N) : FinParityGame (N + 2) where
  owner v :=
    if h : v.1 < N then G.owner ⟨v.1, h⟩
    else .zero
  prio v :=
    if h : v.1 < N then G.prio ⟨v.1, h⟩
    else if v.1 = N then 0
    else 1
  adj v :=
    if h : v.1 < N then
      let u : Fin N := ⟨v.1, h⟩
      if (G.adj u).isEmpty then
        match G.owner u with
        | .zero => [⟨N + 1, by omega⟩]
        | .one => [⟨N, by omega⟩]
      else
        (G.adj u).map fun w => ⟨w.1, by omega⟩
    else if v.1 = N then [⟨N, by omega⟩]
    else [⟨N + 1, by omega⟩]

theorem totalizeGame_adj_ne_nil {N : ℕ} (G : FinParityGame N) (v : Fin (N + 2)) :
    (totalizeGame G).adj v ≠ [] := by
  simp only [totalizeGame]
  split_ifs with h1 h2 h3
  · cases G.owner ⟨v.1, h1⟩ <;> simp
  · simp only [List.isEmpty_iff] at h2
    simp only [ne_eq, List.map_eq_nil_iff]
    exact h2
  · simp
  · simp

private theorem totalizeGame_playerWins_dir {N : ℕ} (G : FinParityGame N) (σ : Player)
    (v : Fin N) (hG : PlayerWinsOn G.toParityGame.toGame σ {v}) :
    PlayerWinsOn (totalizeGame G).toParityGame.toGame σ {⟨v.1, by omega⟩} := by
  obtain ⟨m, hm⟩ :=
    (playerWinsOn_iff_memoryless_of_bdd G.toParityGame G.prio_le_maxPrio σ v).mp hG
  let m' : MemorylessStrategy (Fin (N + 2)) := fun x =>
    if h : x.1 < N then
      match m ⟨x.1, h⟩ with
      | some w => some ⟨w.1, by omega⟩
      | none =>
          if (G.adj ⟨x.1, h⟩).isEmpty then
            match G.owner ⟨x.1, h⟩ with
            | .zero => some ⟨N + 1, by omega⟩
            | .one => some ⟨N, by omega⟩
          else none
    else if x.1 = N then some ⟨N, by omega⟩
    else some ⟨N + 1, by omega⟩
  have hstep_stay : ∀ (x y : Fin (N + 2)), (hx : x.1 < N) →
      y ∈ (totalizeGame G).adj x →
      (G.adj ⟨x.1, hx⟩ = [] ∧ y = match G.owner ⟨x.1, hx⟩ with
          | .zero => ⟨N + 1, by omega⟩ | .one => ⟨N, by omega⟩) ∨
      ∃ hy : y.1 < N, ⟨y.1, hy⟩ ∈ G.adj ⟨x.1, hx⟩ := by
    intro x y hx hed
    simp only [totalizeGame, hx, ↓reduceDIte] at hed
    split_ifs at hed with hemp
    · left
      refine ⟨List.isEmpty_iff.mp hemp, ?_⟩
      cases ho : G.owner ⟨x.1, hx⟩ <;> (rw [ho] at hed; simpa using hed)
    · right
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hed
      exact ⟨w.2, hw⟩
  have hm_prefix : ∀ (l : List (Fin (N + 2))) (hne : l ≠ []),
      l.head hne = ⟨v.1, by omega⟩ →
      (∀ t (ht : t + 1 < l.length), l[t + 1]'ht ∈ (totalizeGame G).adj (l[t]'(by omega))) →
      (∀ t (ht : t + 1 < l.length), (totalizeGame G).owner (l[t]'(by omega)) = σ →
        m' (l[t]'(by omega)) = some (l[t + 1]'ht)) →
      (∀ t (ht : t < l.length), (l[t]'ht).1 < N) →
      ∃ l₀ : List (Fin N), ∃ hne₀ : l₀ ≠ [],
        (l₀.getLast hne₀).1 = (l.getLast hne).1 ∧
        IsConformPrefix G.toParityGame.toGame.arena σ m.toStrategy {v}
          l₀.dropLast (l₀.getLast hne₀) := by
    intro l hne hhd hstep hconf hallN
    let l₀ : List (Fin N) := l.map fun x => if h : x.1 < N then ⟨x.1, h⟩ else v
    have hne₀ : l₀ ≠ [] := by simp [l₀, hne]
    have hlen : l₀.length = l.length := List.length_map _
    have hval : ∀ t (ht : t < l.length), (l₀[t]'(hlen.symm ▸ ht)).1 = (l[t]'ht).1 := fun t ht => by
      simp [l₀, hallN t ht]
    refine ⟨l₀, hne₀, ?_, ?_⟩
    · rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
      have hidx : l₀.length - 1 = l.length - 1 := by omega
      have hget : l₀[l₀.length - 1]'(by omega) = l₀[l.length - 1]'(by omega) := by congr 1
      rw [hget]
      exact hval (l.length - 1) (by omega)
    · simp only [isConformPrefix_iff, List.dropLast_append_getLast hne₀]
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.ext
        have h0 : l[0]'(List.length_pos_of_ne_nil hne) = ⟨v.1, by omega⟩ := by
          rw [← List.head_eq_getElem_zero hne]; exact hhd
        have := hval 0 (List.length_pos_of_ne_nil hne)
        rw [this, h0]
      · intro t ht
        have ht' : t + 1 < l.length := by omega
        have h1 := hstep_stay (l[t]'(by omega)) (l[t + 1]'ht') (hallN t (by omega)) (hstep t ht')
        rcases h1 with ⟨_, hy⟩ | ⟨hy, hmem⟩
        · have hlt := hallN (t + 1) ht'
          cases ho : G.owner ⟨(l[t]'(by omega)).1, hallN t (by omega)⟩ <;>
            (rw [ho] at hy; rw [hy] at hlt; dsimp at hlt; omega)
        · have he1 : l₀[t]'(by omega) = ⟨(l[t]'(by omega)).1, hallN t (by omega)⟩ :=
            Fin.ext (hval t (by omega))
          have he2 : l₀[t + 1]'ht = ⟨(l[t + 1]'ht').1, hy⟩ := Fin.ext (hval (t + 1) ht')
          change l₀[t + 1]'ht ∈ G.adj (l₀[t]'(by omega))
          rw [he1, he2]; exact hmem
      · intro t ht ho
        have ht' : t + 1 < l.length := by omega
        have he1 : l₀[t]'(by omega) = ⟨(l[t]'(by omega)).1, hallN t (by omega)⟩ :=
          Fin.ext (hval t (by omega))
        have he2 : l₀[t + 1]'ht = ⟨(l[t + 1]'ht').1, hallN (t + 1) ht'⟩ :=
          Fin.ext (hval (t + 1) ht')
        have ho' : (totalizeGame G).owner (l[t]'(by omega)) = σ := by
          simp only [totalizeGame, hallN t (by omega), ↓reduceDIte]
          change G.owner (l₀[t]'(by omega)) = σ at ho
          rw [← he1]; exact ho
        have hmc := hconf t ht' ho'
        simp only [m', hallN t (by omega), ↓reduceDIte] at hmc
        cases hm_val : m ⟨(l[t]'(by omega)).1, hallN t (by omega)⟩ with
        | none =>
          rw [hm_val] at hmc
          by_cases hemp : (G.adj ⟨(l[t]'(by omega)).1, hallN t (by omega)⟩).isEmpty
          · simp only [hemp, ↓reduceIte] at hmc
            have hlt := hallN (t + 1) ht'
            cases hoG : G.owner ⟨(l[t]'(by omega)).1, hallN t (by omega)⟩ <;>
              (simp only [hoG, Option.some.injEq] at hmc; rw [← hmc] at hlt; dsimp at hlt; omega)
          · simp only [hemp] at hmc
            simp at hmc
        | some w =>
          rw [hm_val] at hmc
          simp only [Option.some.injEq] at hmc
          change m (l₀[t]'(by omega)) = some (l₀[t + 1]'ht)
          rw [he1, hm_val, he2]
          exact congrArg some (Fin.ext (show w.1 = (l[t + 1]'ht').1 from congrArg Fin.val hmc))
  refine playerWinsOn_of_memoryless ⟨m', ?_, ?_⟩
  · intro hist u hp ho _
    by_cases hu : u.1 < N
    · have hallN : ∀ t (ht : t < (hist ++ [u]).length), ((hist ++ [u])[t]'ht).1 < N := by
        intro t ht
        by_contra hge
        have hge' : N ≤ ((hist ++ [u])[t]'ht).1 := by omega
        have hstay_sink : ∀ k (hk : t + k < (hist ++ [u]).length),
            N ≤ ((hist ++ [u])[t + k]'hk).1 := by
          intro k
          induction k with
          | zero => intro _; exact hge'
          | succ r ihr =>
            intro hk
            have hr := ihr (by omega)
            have hed : (hist ++ [u])[t + (r + 1)]'hk ∈
                (totalizeGame G).adj ((hist ++ [u])[t + r]'(by omega)) := by
              have hstep_r := hp.2.1 (t + r) (by omega)
              change (hist ++ [u])[t + r + 1]'(by omega) ∈
                (totalizeGame G).adj ((hist ++ [u])[t + r]'(by omega)) at hstep_r
              simpa only [Nat.add_assoc] using hstep_r
            simp only [totalizeGame, show ¬ ((hist ++ [u])[t + r]'(by omega)).1 < N by omega,
              ↓reduceDIte] at hed
            by_cases heqN : ((hist ++ [u])[t + r]'(by omega)).1 = N
            · simp only [heqN, ↓reduceIte, List.mem_singleton] at hed
              rw [hed]
            · simp only [heqN, ↓reduceIte, List.mem_singleton] at hed
              rw [hed]; exact Nat.le_succ N
        have hlen_hu : (hist ++ [u]).length = hist.length + 1 := by simp
        have hk_lt : t + (hist.length - t) < (hist ++ [u]).length := by omega
        have hst := hstay_sink (hist.length - t) hk_lt
        have hidx : t + (hist.length - t) = hist.length := by omega
        have heq : (hist ++ [u])[t + (hist.length - t)]'hk_lt = u := by
          have h1 : (hist ++ [u])[t + (hist.length - t)]'hk_lt =
              (hist ++ [u])[hist.length]'(by omega) := by congr 1
          rw [h1]
          simp
        rw [heq] at hst; omega
      obtain ⟨l₀, hne₀, hlast_val, hpref⟩ := hm_prefix (hist ++ [u]) (by simp)
        (by rw [List.head_eq_getElem_zero]; exact hp.1) hp.2.1 hp.2.2 hallN
      have hlast_eq : l₀.getLast hne₀ = ⟨u.1, hu⟩ := by
        apply Fin.ext
        rw [hlast_val, List.getLast_append_singleton]
      have hoG_eq : G.owner ⟨u.1, hu⟩ = σ := by
        change (totalizeGame G).owner u = σ at ho
        simpa only [totalizeGame, hu, ↓reduceDIte] using ho
      by_cases hemp : (G.adj ⟨u.1, hu⟩).isEmpty
      · by_cases hmv : (m ⟨u.1, hu⟩).isSome
        · have hdead : G.toParityGame.arena.IsDeadEnd (l₀.getLast hne₀) := by
            rw [hlast_eq]; intro z hz
            change z ∈ G.adj ⟨u.1, hu⟩ at hz
            rw [List.isEmpty_iff.mp hemp] at hz; cases hz
          simp only [isConformPrefix_iff, List.dropLast_append_getLast hne₀] at hpref
          have hwin := hm.2 (Play.finite l₀ hne₀ hpref.2.1 hdead)
            (by change l₀.head hne₀ = v; rw [List.head_eq_getElem_zero]; exact hpref.1) hpref.2.2
          have hown_g : G.owner (l₀.getLast hne₀) = σ.opp := by cases σ <;> exact hwin
          rw [hlast_eq, hoG_eq] at hown_g; cases σ <;> cases hown_g
        · have hm_none : m ⟨u.1, hu⟩ = none := Option.not_isSome_iff_eq_none.mp hmv
          cases hoG : G.owner ⟨u.1, hu⟩ with
          | zero =>
            refine ⟨⟨N + 1, by omega⟩, ?_, ?_⟩
            · change m' u = some ⟨N + 1, by omega⟩
              simp only [m', hu, ↓reduceDIte, hm_none, hemp, ↓reduceIte, hoG]
            · change ⟨N + 1, by omega⟩ ∈ (totalizeGame G).adj u
              simp only [totalizeGame, hu, ↓reduceDIte, hemp, ↓reduceIte, hoG, List.mem_singleton]
          | one =>
            refine ⟨⟨N, by omega⟩, ?_, ?_⟩
            · change m' u = some ⟨N, by omega⟩
              simp only [m', hu, ↓reduceDIte, hm_none, hemp, ↓reduceIte, hoG]
            · change ⟨N, by omega⟩ ∈ (totalizeGame G).adj u
              simp only [totalizeGame, hu, ↓reduceDIte, hemp, ↓reduceIte, hoG, List.mem_singleton]
      · have hnd₀ : ¬ G.toParityGame.arena.IsDeadEnd (l₀.getLast hne₀) := by
          rw [hlast_eq]; intro hd
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hemp)
          exact hd z hz
        have ho₀ : G.toParityGame.toGame.arena.owner (l₀.getLast hne₀) = σ := by
          rw [hlast_eq]; exact hoG_eq
        obtain ⟨w, hmw, hedw⟩ := hm.1 l₀.dropLast (l₀.getLast hne₀) hpref ho₀ hnd₀
        change m (l₀.getLast hne₀) = some w at hmw
        change w ∈ G.adj (l₀.getLast hne₀) at hedw
        rw [hlast_eq] at hmw hedw
        refine ⟨⟨w.1, by omega⟩, ?_, ?_⟩
        · change m' u = some ⟨w.1, by omega⟩
          simp only [m', hu, ↓reduceDIte, hmw]
        · change ⟨w.1, by omega⟩ ∈ (totalizeGame G).adj u
          simp only [totalizeGame, hu, ↓reduceDIte]
          simp only [hemp]
          exact List.mem_map_of_mem hedw
    · by_cases huN : u.1 = N
      · refine ⟨⟨N, by omega⟩, ?_, ?_⟩
        · change m' u = some ⟨N, by omega⟩
          simp only [m', hu, ↓reduceDIte]
          simp only [huN, ↓reduceIte]
        · change ⟨N, by omega⟩ ∈ (totalizeGame G).adj u
          simp only [totalizeGame, hu, ↓reduceDIte]
          simp only [huN, ↓reduceIte, List.mem_singleton]
      · refine ⟨⟨N + 1, by omega⟩, ?_, ?_⟩
        · change m' u = some ⟨N + 1, by omega⟩
          simp only [m', hu, ↓reduceDIte]
          simp only [huN, ↓reduceIte]
        · change ⟨N + 1, by omega⟩ ∈ (totalizeGame G).adj u
          simp only [totalizeGame, hu, ↓reduceDIte]
          simp only [huN, ↓reduceIte, List.mem_singleton]
  · intro π hst hc
    cases π with
    | finite verts hne _ hdead =>
      exact absurd (List.exists_mem_of_ne_nil _ (totalizeGame_adj_ne_nil G (verts.getLast hne)))
        (by push Not; exact hdead)
    | infinite seq hstep =>
      by_cases hallN : ∀ t, (seq t).1 < N
      · let seq₀ : ωSequence (Fin N) := ⟨fun t => ⟨(seq t).1, hallN t⟩⟩
        have hstep₀ : ∀ t, G.toParityGame.arena.edge (seq₀ t) (seq₀ (t + 1)) := fun t => by
          rcases hstep_stay (seq t) (seq (t + 1)) (hallN t) (hstep t) with ⟨_, hy⟩ | ⟨_, hm⟩
          · have hlt := hallN (t + 1)
            cases ho : G.owner ⟨(seq t).1, hallN t⟩ <;>
              (rw [ho] at hy; rw [hy] at hlt; dsimp at hlt; omega)
          · exact hm
        have hconf₀ : IsConformPlay G.toParityGame.toGame.arena σ m.toStrategy
            (Play.infinite seq₀ hstep₀) := fun t ho => by
          have ho' : (totalizeGame G).owner (seq t) = σ := by
            simp only [totalizeGame, hallN t, ↓reduceDIte]; exact ho
          have hmc := hc t ho'
          simp only [MemorylessStrategy.toStrategy_apply, m', hallN t, ↓reduceDIte] at hmc
          cases hm_val : m ⟨(seq t).1, hallN t⟩ with
          | none =>
            rw [hm_val] at hmc
            by_cases hemp : (G.adj ⟨(seq t).1, hallN t⟩).isEmpty
            · simp only [hemp, ↓reduceIte] at hmc
              have hlt := hallN (t + 1)
              cases hoG : G.owner ⟨(seq t).1, hallN t⟩ <;>
                (simp only [hoG, Option.some.injEq] at hmc; rw [← hmc] at hlt; dsimp at hlt; omega)
            · simp only [hemp] at hmc
              simp at hmc
          | some w =>
            rw [hm_val] at hmc
            simp only [Option.some.injEq] at hmc
            change m ⟨(seq t).1, hallN t⟩ = some ⟨(seq (t + 1)).1, hallN (t + 1)⟩
            rw [hm_val]
            exact congrArg some (Fin.ext (show w.1 = (seq (t + 1)).1 from congrArg Fin.val hmc))
        have hst₀ : seq₀ 0 = v := by
          change (⟨(seq 0).1, hallN 0⟩ : Fin N) = v
          have hst_val : (seq 0).1 = v.1 := congrArg Fin.val hst
          exact Fin.ext hst_val
        have hwin₀ := hm.2 (Play.infinite seq₀ hstep₀) hst₀ hconf₀
        have hmap : seq.map (totalizeGame G).prio = seq₀.map G.prio := by
          apply DFunLike.ext; intro t
          change (totalizeGame G).prio (seq t) = G.prio ⟨(seq t).1, hallN t⟩
          simp [totalizeGame, hallN t]
        have hmax_iff : seq ∈ MaxParityWin (totalizeGame G).prio ↔ seq₀ ∈ MaxParityWin G.prio := by
          simp only [mem_maxParityWin_iff, hmap]
        cases σ with
        | zero => exact hmax_iff.mpr hwin₀
        | one => exact fun h => hwin₀ (hmax_iff.mp h)
      · push Not at hallN
        let t₀ := Nat.find hallN
        have ht₀_ge : N ≤ (seq t₀).1 := Nat.find_spec hallN
        have ht₀_min : ∀ t < t₀, (seq t).1 < N := fun t ht =>
          Nat.lt_of_not_ge (Nat.find_min hallN ht)
        have ht₀_pos : 0 < t₀ := by
          by_contra h0
          have ht0 : t₀ = 0 := by omega
          have h0_eq : seq t₀ = ⟨v.1, by omega⟩ := by rw [ht0]; exact hst
          have := v.2; rw [h0_eq] at ht₀_ge; dsimp at ht₀_ge; omega
        let pref : List (Fin (N + 2)) := (List.range t₀).map fun t => seq t
        have hpref_ne : pref ≠ [] := by
          intro h
          have hlen0 : pref.length = 0 := by simp [h]
          simp [pref] at hlen0; omega
        obtain ⟨l₀, hne₀, hlast_val, hpref⟩ := hm_prefix pref hpref_ne
          (by rw [List.head_eq_getElem_zero]
              simp only [pref, List.getElem_map, List.getElem_range]
              exact hst)
          (fun t ht => by
            simp only [pref, List.length_map, List.length_range] at ht
            simp only [pref, List.getElem_map, List.getElem_range]; exact hstep t)
          (fun t ht ho => by
            simp only [pref, List.length_map, List.length_range] at ht
            simp only [pref, List.getElem_map, List.getElem_range] at ho ⊢
            exact hc t ho)
          (fun t ht => by
            simp only [pref, List.length_map, List.length_range] at ht
            simp only [pref, List.getElem_map, List.getElem_range]; exact ht₀_min t ht)
        have hprev_lt : (seq (t₀ - 1)).1 < N := ht₀_min (t₀ - 1) (by omega)
        have hstep_exit : seq t₀ ∈ (totalizeGame G).adj (seq (t₀ - 1)) := by
          have hs := hstep (t₀ - 1); rw [Nat.sub_add_cancel ht₀_pos] at hs; exact hs
        rcases hstep_stay (seq (t₀ - 1)) (seq t₀) hprev_lt hstep_exit with ⟨hemp, hsink⟩ | ⟨hlt, _⟩
        · have hlast_eq : l₀.getLast hne₀ = ⟨(seq (t₀ - 1)).1, hprev_lt⟩ := by
            apply Fin.ext
            rw [hlast_val, List.getLast_eq_getElem]
            have hpl : pref.length = t₀ := by simp [pref]
            have hgl : pref[pref.length - 1]'(by omega) = pref[t₀ - 1]'(by omega) := by
              congr 1; omega
            rw [hgl]; simp [pref]
          have hdead : G.toParityGame.arena.IsDeadEnd (l₀.getLast hne₀) := by
            rw [hlast_eq]; intro z hz
            change z ∈ G.adj _ at hz; rw [hemp] at hz; cases hz
          simp only [isConformPrefix_iff, List.dropLast_append_getLast hne₀] at hpref
          have hwin := hm.2 (Play.finite l₀ hne₀ hpref.2.1 hdead)
            (by change l₀.head hne₀ = v; rw [List.head_eq_getElem_zero]; exact hpref.1) hpref.2.2
          have hown_g : G.owner ⟨(seq (t₀ - 1)).1, hprev_lt⟩ = σ.opp := by
            rw [← hlast_eq]; cases σ <;> exact hwin
          rw [hown_g] at hsink
          cases σ with
          | zero =>
            simp only [Player.opp_zero] at hsink
            have hstay0 : ∀ k, seq (t₀ + k) = ⟨N, by omega⟩ := by
              intro k
              induction k with
              | zero => simpa using hsink
              | succ r ihr =>
                have hed : seq (t₀ + r + 1) ∈ (totalizeGame G).adj (seq (t₀ + r)) := hstep (t₀ + r)
                rw [ihr] at hed
                rw [← Nat.add_assoc]
                simpa [totalizeGame] using hed
            have hprio : ∀ k, (totalizeGame G).prio (seq (t₀ + k)) = 0 := fun k => by
              rw [hstay0 k]; simp [totalizeGame]
            exact (mem_maxParityWin_iff_of_bdd (totalizeGame G).prio_le_maxPrio seq).mpr
              ⟨0, ⟨0, rfl⟩,
               Filter.frequently_atTop.mpr fun M => ⟨t₀ + M, by omega, hprio M⟩,
               Filter.eventually_atTop.mpr ⟨t₀, fun m hm => by
                 have : m = t₀ + (m - t₀) := by omega
                 rw [this, hprio]⟩⟩
          | one =>
            simp only [Player.opp_one] at hsink
            have hstay1 : ∀ k, seq (t₀ + k) = ⟨N + 1, by omega⟩ := by
              intro k
              induction k with
              | zero => simpa using hsink
              | succ r ihr =>
                have hed : seq (t₀ + r + 1) ∈ (totalizeGame G).adj (seq (t₀ + r)) := hstep (t₀ + r)
                rw [ihr] at hed
                rw [← Nat.add_assoc]
                simpa [totalizeGame] using hed
            have hprio : ∀ k, (totalizeGame G).prio (seq (t₀ + k)) = 1 := fun k => by
              rw [hstay1 k]; simp [totalizeGame]
            exact (not_mem_maxParityWin_iff_of_bdd (totalizeGame G).prio_le_maxPrio seq).mpr
              ⟨1, ⟨0, rfl⟩,
               Filter.frequently_atTop.mpr fun M => ⟨t₀ + M, by omega, hprio M⟩,
               Filter.eventually_atTop.mpr ⟨t₀, fun m hm => by
                 have : m = t₀ + (m - t₀) := by omega
                 rw [this, hprio]⟩⟩
        · omega

/-- `totalizeGame G` preserves exact Player-0 winning regions on all original vertices. -/
theorem totalizeGame_wins_iff {N : ℕ} (G : FinParityGame N) (v : Fin N) :
    PlayerWinsOn (totalizeGame G).toParityGame.toGame .zero {⟨v.1, by omega⟩} ↔
      PlayerWinsOn G.toParityGame.toGame .zero {v} := by
  constructor
  · intro h0'
    rcases parityGame_determined_vertex G.toParityGame G.prio_le_maxPrio v with h0 | h1
    · exact h0
    · exact absurd h0' fun h =>
        not_both_playerWinsOn h (totalizeGame_playerWins_dir G .one v h1)
  · exact totalizeGame_playerWins_dir G .zero v

/-- Order- and parity-preserving priority compression into `{0, ..., 2 * M - 1}`. -/
@[expose] def compressedPrio {M : ℕ} (prio : Fin M → ℕ) (v : Fin M) : ℕ :=
  2 * ((List.finRange M).countP fun u => decide (prio u < prio v)) + prio v % 2

theorem compressedPrio_eq {M : ℕ} (prio : Fin M → ℕ) (v : Fin M) :
    compressedPrio prio v =
      2 * ((List.finRange M).countP fun u => decide (prio u < prio v)) + prio v % 2 :=
  rfl

theorem compressedPrio_lt {M : ℕ} (prio : Fin M → ℕ) (v : Fin M) :
    compressedPrio prio v < 2 * M := by
  have hcount : ((List.finRange M).countP fun u => decide (prio u < prio v)) < M := by
    have hle : ((List.finRange M).countP fun u => decide (prio u < prio v)) =
        (Finset.univ.filter fun u : Fin M => prio u < prio v).card := by
      rw [List.countP_eq_length_filter]
      have hnd : ((List.finRange M).filter fun u => decide (prio u < prio v)).Nodup :=
        (List.nodup_finRange M).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext u; simp
    rw [hle]
    have hss : (Finset.univ.filter fun u : Fin M => prio u < prio v) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hv : v ∈ Finset.univ.filter fun u : Fin M => prio u < prio v := by
        rw [heq]; exact Finset.mem_univ v
      simp at hv
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  simp only [compressedPrio]; omega

theorem compressedPrio_even_iff {M : ℕ} (prio : Fin M → ℕ) (v : Fin M) :
    Even (compressedPrio prio v) ↔ Even (prio v) := by
  simp only [compressedPrio, Nat.even_iff]
  omega

theorem compressedPrio_lt_of_lt {M : ℕ} (prio : Fin M → ℕ) {u v : Fin M}
    (h : prio u < prio v) : compressedPrio prio u < compressedPrio prio v := by
  have hcount_lt : ((List.finRange M).countP fun x => decide (prio x < prio u)) <
      ((List.finRange M).countP fun x => decide (prio x < prio v)) := by
    have hcard : ∀ w : Fin M, ((List.finRange M).countP fun x => decide (prio x < prio w)) =
        (Finset.univ.filter fun x : Fin M => prio x < prio w).card := fun w => by
      rw [List.countP_eq_length_filter]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      congr 1; ext x; simp
    rw [hcard u, hcard v]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx h
    · have hu : u ∈ Finset.univ.filter fun x : Fin M => prio x < prio v := by simp [h]
      rw [← heq] at hu; simp at hu
  simp only [compressedPrio]; omega

theorem compressedPrio_eq_of_eq {M : ℕ} (prio : Fin M → ℕ) {u v : Fin M}
    (h : prio u = prio v) : compressedPrio prio u = compressedPrio prio v := by
  simp [compressedPrio, h]

/-- Parity game with priorities compressed into `{0, ..., 2 * M - 1}`. -/
@[expose, simps] def compressGame {M : ℕ} (G : FinParityGame M) : FinParityGame M where
  owner := G.owner
  prio := compressedPrio G.prio
  adj := G.adj

theorem compressGame_wins_iff {M : ℕ} (G : FinParityGame M) (v : Fin M) :
    PlayerWinsOn (compressGame G).toParityGame.toGame .zero {v} ↔
      PlayerWinsOn G.toParityGame.toGame .zero {v} := by
  have hmax_iff : ∀ seq : ωSequence (Fin M),
      seq ∈ MaxParityWin (compressGame G).prio ↔ seq ∈ MaxParityWin G.prio := by
    intro seq
    rw [mem_maxParityWin_iff_of_bdd (compressGame G).prio_le_maxPrio,
      mem_maxParityWin_iff_of_bdd G.prio_le_maxPrio]
    constructor
    · rintro ⟨p, hp_ev, hfreq, hev⟩
      obtain ⟨N₀, _⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨i₀, _, hp₀⟩ := Filter.frequently_atTop.mp hfreq N₀
      change compressedPrio G.prio (seq i₀) = p at hp₀
      refine ⟨G.prio (seq i₀), ?_, ?_, ?_⟩
      · rw [← hp₀] at hp_ev
        exact (compressedPrio_even_iff G.prio (seq i₀)).mp hp_ev
      · exact hfreq.mono fun i hi => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := compressedPrio_lt_of_lt G.prio hlt
            change compressedPrio G.prio (seq i) = p at hi
            omega
          · have := compressedPrio_lt_of_lt G.prio hgt
            change compressedPrio G.prio (seq i) = p at hi
            omega
      · exact hev.mono fun i hi => by
          by_contra hgt
          have := compressedPrio_lt_of_lt G.prio (Nat.lt_of_not_ge hgt)
          change compressedPrio G.prio (seq i) ≤ p at hi
          omega
    · rintro ⟨p, hp_ev, hfreq, hev⟩
      obtain ⟨N₀, _⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨i₀, _, hp₀⟩ := Filter.frequently_atTop.mp hfreq N₀
      refine ⟨compressedPrio G.prio (seq i₀), ?_, ?_, ?_⟩
      · exact (compressedPrio_even_iff G.prio (seq i₀)).mpr (hp₀ ▸ hp_ev)
      · exact hfreq.mono fun i hi => compressedPrio_eq_of_eq G.prio (hi.trans hp₀.symm)
      · exact hev.mono fun i hi => by
          have hle : G.prio (seq i) ≤ G.prio (seq i₀) := hp₀ ▸ hi
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Nat.le_of_lt (compressedPrio_lt_of_lt G.prio hlt)
          · exact le_of_eq (compressedPrio_eq_of_eq G.prio heq)
  constructor <;> rintro ⟨f, hfS, hfW⟩ <;> refine ⟨f, hfS, fun π hst hc => ?_⟩
  · cases π with
    | finite _ _ _ _ => exact hfW _ hst hc
    | infinite seq hstep => exact (hmax_iff seq).mp (hfW (Play.infinite seq hstep) hst hc)
  · cases π with
    | finite _ _ _ _ => exact hfW _ hst hc
    | infinite seq hstep => exact (hmax_iff seq).mpr (hfW (Play.infinite seq hstep) hst hc)

end Papers.arxiv_1602_00912
