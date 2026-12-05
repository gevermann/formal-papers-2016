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

public import Papers.arxiv_1602_00912.ParityGames

import Mathlib.Order.WellFoundedSet

/-!
# Positional Determinacy of Bounded-Priority Parity Games

Proves Zielonka's positional determinacy theorem for max-parity games with finitely many priorities
on arbitrary (finite or infinite) arenas, used throughout Sections 3, 5, 6, 7, and the Appendix of
`arXiv:1602.00912`:

## Main results

- `parityGame_positional_determinacy`: Every parity game `G` with bounded priorities
  (`∀ v, G.priority v ≤ d`) partitions its vertex set into disjoint sets `W₀, W₁` such that
  Player 0 has a memoryless winning strategy on `W₀` and Player 1 has a memoryless winning
  strategy on `W₁`.
- `playerWinsOn_iff_memoryless_of_bdd`: In a bounded-priority parity game, having any winning
  strategy on `{v}` is equivalent to having a memoryless winning strategy on `{v}`.
- `parityGame_determined_vertex`: Every vertex in a bounded-priority parity game is won by
  Player 0 or Player 1.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-- A `σ`-winning trap `U ⊆ V` in parity game `G`: `σ.opp` cannot leave `U`, and `σ` has a
memoryless strategy keeping all plays inside `U` and winning them. -/
private structure IsWinningTrap {V : Type*} (G : ParityGame V) (σ : Player) (U : Set V) :
    Prop where
  opp_closed : ∀ v ∈ U, G.arena.owner v = σ.opp → ∀ w, G.arena.edge v w → w ∈ U
  has_strat : ∃ m : MemorylessStrategy V,
    (∀ v ∈ U, G.arena.owner v = σ → ¬ G.arena.IsDeadEnd v →
      ∃ w ∈ U, m v = some w ∧ G.arena.edge v w) ∧
    (∀ π : Play G.arena, π.start ∈ U → IsConformPlay G.arena σ m.toStrategy π →
      G.toGame.PlayerWinsPlay σ π)

private theorem wins_play_cast {V : Type*} {G : ParityGame V} {σ τ : Player}
    {π : Play G.arena} (h : σ = τ) (hw : G.toGame.PlayerWinsPlay σ π) :
    G.toGame.PlayerWinsPlay τ π :=
  h ▸ hw

/-- Any conforming prefix starting in a trap `U` stays inside `U`. -/
private theorem stay_in_trap_prefix {V : Type*} {A : Arena V} {σ : Player} {U : Set V}
    {m : MemorylessStrategy V}
    (hopp : ∀ v ∈ U, A.owner v = σ.opp → ∀ w, A.edge v w → w ∈ U)
    (hown : ∀ v ∈ U, A.owner v = σ → ¬ A.IsDeadEnd v →
      ∃ w ∈ U, m v = some w ∧ A.edge v w)
    {hist : List V} {v : V} (hp : IsConformPrefix A σ m.toStrategy U hist v) :
    ∀ i (hi : i < (hist ++ [v]).length), (hist ++ [v])[i]'hi ∈ U := by
  intro i hi
  induction i with
  | zero => exact hp.1
  | succ k ih =>
    have hk : k < (hist ++ [v]).length := by omega
    have hprev : (hist ++ [v])[k]'hk ∈ U := ih hk
    have hedge : A.edge ((hist ++ [v])[k]'hk) ((hist ++ [v])[k + 1]'hi) := hp.2.1 k hi
    by_cases ho : A.owner ((hist ++ [v])[k]'hk) = σ
    · have hnd : ¬ A.IsDeadEnd ((hist ++ [v])[k]'hk) := fun hd => hd _ hedge
      obtain ⟨w, hwU, hmw, _⟩ := hown _ hprev ho hnd
      have hcm := hp.2.2 k hi ho
      simp only [MemorylessStrategy.toStrategy_apply] at hcm
      rw [hmw, Option.some.injEq] at hcm
      exact hcm ▸ hwU
    · exact hopp _ hprev (Player.ne_iff_eq_opp.mp ho) _ hedge

/-- Any conforming finite play starting in a trap `U` ends inside `U`. -/
private theorem stay_in_trap_finite {V : Type*} {A : Arena V} {σ : Player} {U : Set V}
    {m : MemorylessStrategy V}
    (hopp : ∀ v ∈ U, A.owner v = σ.opp → ∀ w, A.edge v w → w ∈ U)
    (hown : ∀ v ∈ U, A.owner v = σ → ¬ A.IsDeadEnd v →
      ∃ w ∈ U, m v = some w ∧ A.edge v w)
    {verts : List V} (hne : verts ≠ [])
    (hstep : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
    (hdead : A.IsDeadEnd (verts.getLast hne))
    (hst : (Play.finite verts hne hstep hdead).start ∈ U)
    (hc : IsConformPlay A σ m.toStrategy (Play.finite verts hne hstep hdead)) :
    ∀ i (hi : i < verts.length), verts[i]'hi ∈ U := by
  intro i hi
  induction i with
  | zero =>
    have h0 : verts[0]'hi = verts.head hne := (List.head_eq_getElem_zero hne).symm
    rw [h0]; exact hst
  | succ k ih =>
    have hk := ih (by omega)
    have he := hstep k hi
    by_cases ho : A.owner (verts[k]'(by omega)) = σ
    · obtain ⟨w, hwU, hmw, _⟩ := hown _ hk ho (fun hd => hd _ he)
      have hck := hc k hi ho
      simp only [MemorylessStrategy.toStrategy_apply] at hck
      rw [hmw, Option.some.injEq] at hck
      exact hck ▸ hwU
    · exact hopp _ hk (Player.ne_iff_eq_opp.mp ho) _ he

/-- An arbitrary union of winning traps for `σ` is a winning trap for `σ`. -/
private theorem isWinningTrap_sUnion {V : Type*} {G : ParityGame V} {σ : Player}
    {ℱ : Set (Set V)} (hℱ : ∀ U ∈ ℱ, IsWinningTrap G σ U) :
    IsWinningTrap G σ (⋃₀ ℱ) := by
  classical
  have hopp : ∀ v ∈ ⋃₀ ℱ, G.arena.owner v = σ.opp → ∀ w, G.arena.edge v w → w ∈ ⋃₀ ℱ := by
    rintro v ⟨U, hU, hvU⟩ ho w he
    exact ⟨U, hU, (hℱ U hU).opp_closed v hvU ho w he⟩
  let r : ℱ → ℱ → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellOrder.wf
  let strat : ℱ → MemorylessStrategy V := fun U => (hℱ U.1 U.2).has_strat.choose
  have hstrat_spec : ∀ U : ℱ,
      (∀ v ∈ U.1, G.arena.owner v = σ → ¬ G.arena.IsDeadEnd v →
        ∃ w ∈ U.1, strat U v = some w ∧ G.arena.edge v w) ∧
      (∀ π : Play G.arena, π.start ∈ U.1 → IsConformPlay G.arena σ (strat U).toStrategy π →
        G.toGame.PlayerWinsPlay σ π) :=
    fun U => (hℱ U.1 U.2).has_strat.choose_spec
  let idx : ∀ v, v ∈ ⋃₀ ℱ → ℱ := fun v hv =>
    hwf.min { U : ℱ | v ∈ U.1 } (by
      obtain ⟨U, hU, hvU⟩ := hv
      exact ⟨⟨U, hU⟩, hvU⟩)
  have hidx_mem : ∀ v (hv : v ∈ ⋃₀ ℱ), v ∈ (idx v hv).1 := fun v hv =>
    hwf.min_mem { U : ℱ | v ∈ U.1 } _
  have hidx_min : ∀ v (hv : v ∈ ⋃₀ ℱ) (U : ℱ), v ∈ U.1 → ¬ r U (idx v hv) := fun v hv U hU =>
    hwf.not_lt_min { U : ℱ | v ∈ U.1 } hU
  let m : MemorylessStrategy V := fun v =>
    if hv : v ∈ ⋃₀ ℱ then strat (idx v hv) v else none
  have hm_step : ∀ v (hv : v ∈ ⋃₀ ℱ), G.arena.owner v = σ → ¬ G.arena.IsDeadEnd v →
      ∃ w ∈ (idx v hv).1, m v = some w ∧ G.arena.edge v w := by
    intro v hv ho hnd
    obtain ⟨w, hw, hmw, he⟩ := (hstrat_spec (idx v hv)).1 v (hidx_mem v hv) ho hnd
    exact ⟨w, hw, by simp only [m, hv, ↓reduceDIte, hmw], he⟩
  refine ⟨hopp, m, fun v hv ho hnd => ?_, ?_⟩
  · obtain ⟨w, hw, hmw, he⟩ := hm_step v hv ho hnd
    exact ⟨w, ⟨(idx v hv).1, (idx v hv).2, hw⟩, hmw, he⟩
  · intro π hstart hconf
    cases π with
    | finite verts hne hstep hdead =>
      have hall := stay_in_trap_finite hopp
        (fun v hv ho hnd => by
          obtain ⟨w, hw, hmw, he⟩ := hm_step v hv ho hnd
          exact ⟨w, ⟨(idx v hv).1, (idx v hv).2, hw⟩, hmw, he⟩)
        hne hstep hdead hstart hconf
      have hlastU : verts.getLast hne ∈ ⋃₀ ℱ := by
        rw [List.getLast_eq_getElem]
        exact hall _ (by have := List.length_pos_of_ne_nil hne; omega)
      set U := idx (verts.getLast hne) hlastU
      have hlast_in : verts.getLast hne ∈ U.1 := hidx_mem _ hlastU
      let π₁ : Play G.arena := Play.finite [verts.getLast hne] (by simp)
        (fun i hi => by simp at hi) (by simpa using hdead)
      have hwin₁ := (hstrat_spec U).2 π₁ (by simpa [π₁] using hlast_in)
        (fun i hi => by simp at hi)
      cases σ <;> exact hwin₁
    | infinite seq hstep =>
      have hall : ∀ i, seq i ∈ ⋃₀ ℱ := by
        intro i
        induction i with
        | zero => exact hstart
        | succ k ih =>
          have he := hstep k
          by_cases ho : G.arena.owner (seq k) = σ
          · obtain ⟨w, hw, hmw, _⟩ := hm_step _ ih ho (fun hd => hd _ he)
            have hc := hconf k ho
            simp only [MemorylessStrategy.toStrategy_apply] at hc
            rw [hmw, Option.some.injEq] at hc
            exact hc ▸ ⟨(idx _ ih).1, (idx _ ih).2, hw⟩
          · exact hopp _ ih (Player.ne_iff_eq_opp.mp ho) _ he
      have hmono : ∀ i, seq (i + 1) ∈ (idx (seq i) (hall i)).1 := by
        intro i
        have he := hstep i
        by_cases ho : G.arena.owner (seq i) = σ
        · obtain ⟨w, hw, hmw, _⟩ := hm_step _ (hall i) ho (fun hd => hd _ he)
          have hc := hconf i ho
          simp only [MemorylessStrategy.toStrategy_apply] at hc
          rw [hmw, Option.some.injEq] at hc
          exact hc ▸ hw
        · exact (hℱ _ (idx (seq i) (hall i)).2).opp_closed _ (hidx_mem _ (hall i))
            (Player.ne_iff_eq_opp.mp ho) _ he
      have hnoninc : ∀ i, idx (seq (i + 1)) (hall (i + 1)) = idx (seq i) (hall i) ∨
          r (idx (seq (i + 1)) (hall (i + 1))) (idx (seq i) (hall i)) := by
        intro i
        have hnotgt : ¬ r (idx (seq i) (hall i)) (idx (seq (i + 1)) (hall (i + 1))) :=
          hidx_min _ (hall (i + 1)) _ (hmono i)
        rcases trichotomous (r := r) (idx (seq (i + 1)) (hall (i + 1))) (idx (seq i) (hall i))
          with hlt | heq | hgt
        · exact Or.inr hlt
        · exact Or.inl heq
        · exact absurd hgt hnotgt
      let Sidx : Set ℱ := Set.range fun i => idx (seq i) (hall i)
      let uMin : ℱ := hwf.min Sidx ⟨_, ⟨0, rfl⟩⟩
      obtain ⟨K, hK⟩ : ∃ K, idx (seq K) (hall K) = uMin := hwf.min_mem Sidx ⟨_, ⟨0, rfl⟩⟩
      have hconst : ∀ j, idx (seq (j + K)) (hall (j + K)) = uMin := by
        intro j
        induction j with
        | zero => simpa using hK
        | succ k ih =>
          have hstep' := hnoninc (k + K)
          have heqidx : k + 1 + K = k + K + 1 := by omega
          rcases hstep' with heq | hlt
          · simp only [heqidx]
            exact heq.trans ih
          · rw [ih] at hlt
            exact absurd hlt (hwf.not_lt_min Sidx ⟨k + K + 1, rfl⟩)
      let πtail : Play G.arena := Play.infinite (seq.drop K) (fun j => by
        rw [drop_get_eq, drop_get_eq]
        have : j + 1 + K = j + K + 1 := by omega
        rw [this]; exact hstep (j + K))
      have hst_tail : πtail.start ∈ uMin.1 := by
        have h0 : πtail.start = seq K := by simp [πtail, drop_get_eq]
        rw [h0, ← hK]
        exact hidx_mem (seq K) (hall K)
      have hconf_tail : IsConformPlay G.arena σ (strat uMin).toStrategy πtail := by
        intro j hown
        have hc := hconf (j + K) hown
        have h1 : j + 1 + K = j + K + 1 := by omega
        change strat uMin (seq (j + K)) = some (seq (j + 1 + K))
        rw [h1, ← hconst j]
        simpa only [MemorylessStrategy.toStrategy_apply, m, hall (j + K), ↓reduceDIte] using hc
      have hwin_tail := (hstrat_spec uMin).2 πtail hst_tail hconf_tail
      cases σ with
      | zero =>
        have hwin' : seq.drop K ∈ MaxParityWin G.priority := hwin_tail
        exact (maxParityWin_drop_iff G.priority seq K).mp hwin'
      | one =>
        have hwin' : seq.drop K ∉ MaxParityWin G.priority := hwin_tail
        exact mt (maxParityWin_drop_iff G.priority seq K).mpr hwin'

/-- One-step controllable predecessor preserves winning traps. -/
private theorem isWinningTrap_cpre {V : Type*} {G : ParityGame V} {σ : Player} {U : Set V}
    (hU : IsWinningTrap G σ U) :
    IsWinningTrap G σ (U ∪ { v | (G.arena.owner v = σ ∧ ∃ w ∈ U, G.arena.edge v w) ∨
      (G.arena.owner v = σ.opp ∧ ∀ w, G.arena.edge v w → w ∈ U) }) := by
  classical
  set C := U ∪ { v | (G.arena.owner v = σ ∧ ∃ w ∈ U, G.arena.edge v w) ∨
      (G.arena.owner v = σ.opp ∧ ∀ w, G.arena.edge v w → w ∈ U) }
  obtain ⟨mU, hmU_step, hmU_win⟩ := hU.has_strat
  let m : MemorylessStrategy V := fun v =>
    if v ∈ U then mU v
    else if h : ∃ w ∈ U, G.arena.edge v w then some h.choose else none
  have hopp : ∀ v ∈ C, G.arena.owner v = σ.opp → ∀ w, G.arena.edge v w → w ∈ C := by
    intro v hv ho w he
    rcases hv with hvU | (⟨h0, _⟩ | ⟨_, hall⟩)
    · exact Or.inl (hU.opp_closed v hvU ho w he)
    · exact absurd (ho.symm.trans h0) (Player.opp_ne σ)
    · exact Or.inl (hall w he)
  have hm_step : ∀ v ∈ C, G.arena.owner v = σ → ¬ G.arena.IsDeadEnd v →
      ∃ w ∈ U, m v = some w ∧ G.arena.edge v w := by
    intro v hv ho hnd
    by_cases hvU : v ∈ U
    · obtain ⟨w, hwU, hmw, he⟩ := hmU_step v hvU ho hnd
      exact ⟨w, hwU, by simp [m, hvU, hmw], he⟩
    · rcases hv with hvU' | (⟨_, hex⟩ | ⟨h1, _⟩)
      · exact absurd hvU' hvU
      · exact ⟨hex.choose, hex.choose_spec.1, by simp [m, hvU, hex], hex.choose_spec.2⟩
      · exact absurd (h1.symm.trans ho) (Player.opp_ne σ)
  refine ⟨hopp, m, fun v hv ho hnd => ?_, ?_⟩
  · obtain ⟨w, hwU, hmw, he⟩ := hm_step v hv ho hnd
    exact ⟨w, Or.inl hwU, hmw, he⟩
  · intro π hstart hconf
    have hconf_from_U : ∀ π' : Play G.arena, π'.start ∈ U →
        IsConformPlay G.arena σ m.toStrategy π' → IsConformPlay G.arena σ mU.toStrategy π' := by
      intro π' hst' hc'
      cases π' with
      | finite verts hne hstep hdead =>
        have hinU : ∀ i (hi : i < verts.length), verts[i]'hi ∈ U := by
          intro i hi
          induction i with
          | zero =>
            have h0 : verts[0]'hi = verts.head hne := (List.head_eq_getElem_zero hne).symm
            rw [h0]; exact hst'
          | succ k ih =>
            have hk := ih (by omega)
            have he := hstep k hi
            by_cases ho : G.arena.owner (verts[k]'(by omega)) = σ
            · obtain ⟨w, hwU, hmw, _⟩ := hmU_step _ hk ho (fun hd => hd _ he)
              have hck : m (verts[k]'(by omega)) = some (verts[k + 1]'hi) := hc' k hi ho
              simp only [m, hk, ↓reduceIte] at hck
              rw [hmw, Option.some.injEq] at hck
              exact hck ▸ hwU
            · exact hU.opp_closed _ hk (Player.ne_iff_eq_opp.mp ho) _ he
        intro i hi ho
        have hck : m (verts[i]'(by omega)) = some (verts[i + 1]'hi) := hc' i hi ho
        have hiU := hinU i (by omega)
        simpa only [MemorylessStrategy.toStrategy_apply, m, hiU, ↓reduceIte] using hck
      | infinite seq hstep =>
        have hinU : ∀ i, seq i ∈ U := by
          intro i
          induction i with
          | zero => exact hst'
          | succ k ih =>
            have he := hstep k
            by_cases ho : G.arena.owner (seq k) = σ
            · obtain ⟨w, hwU, hmw, _⟩ := hmU_step _ ih ho (fun hd => hd _ he)
              have hck : m (seq k) = some (seq (k + 1)) := hc' k ho
              simp only [m, ih, ↓reduceIte] at hck
              rw [hmw, Option.some.injEq] at hck
              exact hck ▸ hwU
            · exact hU.opp_closed _ ih (Player.ne_iff_eq_opp.mp ho) _ he
        intro i ho
        have hck : m (seq i) = some (seq (i + 1)) := hc' i ho
        simpa only [MemorylessStrategy.toStrategy_apply, m, hinU i, ↓reduceIte] using hck
    by_cases hstU : π.start ∈ U
    · exact hmU_win π hstU (hconf_from_U π hstU hconf)
    · cases π with
      | finite verts hne hstep hdead =>
        cases verts with
        | nil => exact absurd rfl hne
        | cons v₀ vs =>
          cases vs with
          | nil =>
            have hd0 : G.arena.IsDeadEnd v₀ := by simpa using hdead
            rcases hstart with hvU | (⟨_, w, _, he⟩ | ⟨ho, _⟩)
            · exact absurd hvU hstU
            · exact absurd he (hd0 w)
            · cases σ <;> exact ho
          | cons v₁ rest =>
            have hv1U : v₁ ∈ U := by
              have he0 : G.arena.edge v₀ v₁ := hstep 0 (by simp)
              by_cases ho : G.arena.owner v₀ = σ
              · obtain ⟨w, hwU, hmw, _⟩ := hm_step v₀ hstart ho (fun hd => hd v₁ he0)
                have hc0 : m v₀ = some v₁ := hconf 0 (by simp) ho
                rw [hmw, Option.some.injEq] at hc0
                exact hc0 ▸ hwU
              · rcases hstart with hvU | (⟨h0, _⟩ | ⟨_, hall⟩)
                · exact absurd hvU hstU
                · exact absurd h0 ho
                · exact hall v₁ he0
            let π₁ : Play G.arena := Play.finite (v₁ :: rest) (by simp)
              (fun i hi => hstep (i + 1) (by simpa using hi))
              (by simpa using hdead)
            have hc₁ : IsConformPlay G.arena σ m.toStrategy π₁ :=
              fun i hi ho => hconf (i + 1) (by simpa using hi) ho
            have hwin₁ := hmU_win π₁ hv1U (hconf_from_U π₁ hv1U hc₁)
            cases σ <;> exact hwin₁
      | infinite seq hstep =>
        have hv1U : seq 1 ∈ U := by
          have he0 : G.arena.edge (seq 0) (seq 1) := hstep 0
          by_cases ho : G.arena.owner (seq 0) = σ
          · obtain ⟨w, hwU, hmw, _⟩ := hm_step (seq 0) hstart ho (fun hd => hd _ he0)
            have hc0 : m (seq 0) = some (seq 1) := hconf 0 ho
            rw [hmw, Option.some.injEq] at hc0
            exact hc0 ▸ hwU
          · rcases hstart with hvU | (⟨h0, _⟩ | ⟨_, hall⟩)
            · exact absurd hvU hstU
            · exact absurd h0 ho
            · exact hall _ he0
        let π₁ : Play G.arena := Play.infinite (seq.drop 1) (fun i => by
          rw [drop_get_eq, drop_get_eq]
          exact hstep (i + 1))
        have hc₁ : IsConformPlay G.arena σ m.toStrategy π₁ :=
          fun i ho => hconf (i + 1) ho
        have hwin₁ := hmU_win π₁ hv1U (hconf_from_U π₁ hv1U hc₁)
        cases σ with
        | zero =>
          have hwin' : seq.drop 1 ∈ MaxParityWin G.priority := hwin₁
          exact (maxParityWin_drop_iff G.priority seq 1).mp hwin'
        | one =>
          have hwin' : seq.drop 1 ∉ MaxParityWin G.priority := hwin₁
          exact mt (maxParityWin_drop_iff G.priority seq 1).mpr hwin'

/-- A set `U` from which player `σ` has a memoryless strategy in arena `A` forcing every play to
reach target set `X` (or win at an opponent dead-end) in finitely many steps while staying in `U`.
-/
private structure IsAttractorRegion {V : Type*} (A : Arena V) (σ : Player)
    (X U : Set V) : Prop where
  subset : X ⊆ U
  opp_closed : ∀ v ∈ U, v ∉ X → A.owner v = σ.opp → ∀ w, A.edge v w → w ∈ U
  has_strat : ∃ m : MemorylessStrategy V,
    (∀ v ∈ U, v ∉ X → A.owner v = σ → ¬ A.IsDeadEnd v →
      ∃ w ∈ U, m v = some w ∧ A.edge v w) ∧
    (∀ (verts : List V) (hne : verts ≠ [])
      (_ : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
      (_ : A.IsDeadEnd (verts.getLast hne)),
      verts.head hne ∈ U →
      (∀ i (hi : i + 1 < verts.length), (∀ j (hj : j ≤ i), verts[j]'(by omega) ∉ X) →
        A.owner verts[i] = σ → m verts[i] = some verts[i + 1]) →
      (∃ i, ∃ hi : i < verts.length, verts[i]'hi ∈ X) ∨
        A.owner (verts.getLast hne) = σ.opp) ∧
    (∀ (seq : ωSequence V) (_ : ∀ i, A.edge (seq i) (seq (i + 1))),
      seq 0 ∈ U →
      (∀ i, (∀ j ≤ i, seq j ∉ X) → A.owner (seq i) = σ → m (seq i) = some (seq (i + 1))) →
      ∃ i, seq i ∈ X)

/-- `X` itself is an attractor region into `X`. -/
private theorem isAttractorRegion_self {V : Type*} (A : Arena V) (σ : Player) (X : Set V) :
    IsAttractorRegion A σ X X := by
  refine ⟨Set.Subset.rfl, fun _ hv hnv => absurd hv hnv, fun _ => none,
    fun _ hv hnv => absurd hv hnv, ?_, ?_⟩
  · intro verts hne _ _ hst _
    refine Or.inl ⟨0, List.length_pos_of_ne_nil hne, ?_⟩
    rw [← List.head_eq_getElem_zero hne]; exact hst
  · intro seq _ hst _
    exact ⟨0, hst⟩

/-- Arbitrary union of attractor regions into `X` is an attractor region into `X`. -/
private theorem isAttractorRegion_sUnion {V : Type*} {A : Arena V} {σ : Player} {X : Set V}
    {ℱ : Set (Set V)} (hX : X ∈ ℱ) (hℱ : ∀ U ∈ ℱ, IsAttractorRegion A σ X U) :
    IsAttractorRegion A σ X (⋃₀ ℱ) := by
  classical
  have hsub : X ⊆ ⋃₀ ℱ := fun x hx => ⟨X, hX, hx⟩
  have hopp : ∀ v ∈ ⋃₀ ℱ, v ∉ X → A.owner v = σ.opp → ∀ w, A.edge v w → w ∈ ⋃₀ ℱ := by
    rintro v ⟨U, hU, hvU⟩ hnv ho w he
    exact ⟨U, hU, (hℱ U hU).opp_closed v hvU hnv ho w he⟩
  let r : ℱ → ℱ → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellOrder.wf
  let strat : ℱ → MemorylessStrategy V := fun U => (hℱ U.1 U.2).has_strat.choose
  have hspec : ∀ U : ℱ,
      (∀ v ∈ U.1, v ∉ X → A.owner v = σ → ¬ A.IsDeadEnd v →
        ∃ w ∈ U.1, strat U v = some w ∧ A.edge v w) ∧
      (∀ (verts : List V) (hne : verts ≠ [])
        (_ : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
        (_ : A.IsDeadEnd (verts.getLast hne)),
        verts.head hne ∈ U.1 →
        (∀ i (hi : i + 1 < verts.length), (∀ j (hj : j ≤ i), verts[j]'(by omega) ∉ X) →
          A.owner verts[i] = σ → strat U verts[i] = some verts[i + 1]) →
        (∃ i, ∃ hi : i < verts.length, verts[i]'hi ∈ X) ∨
          A.owner (verts.getLast hne) = σ.opp) ∧
      (∀ (seq : ωSequence V) (_ : ∀ i, A.edge (seq i) (seq (i + 1))),
        seq 0 ∈ U.1 →
        (∀ i, (∀ j ≤ i, seq j ∉ X) → A.owner (seq i) = σ → strat U (seq i) = some (seq (i + 1))) →
        ∃ i, seq i ∈ X) :=
    fun U => (hℱ U.1 U.2).has_strat.choose_spec
  let idx : ∀ v, v ∈ ⋃₀ ℱ → ℱ := fun v hv =>
    hwf.min { U : ℱ | v ∈ U.1 } (by obtain ⟨U, hU, hvU⟩ := hv; exact ⟨⟨U, hU⟩, hvU⟩)
  have hidx_mem : ∀ v (hv : v ∈ ⋃₀ ℱ), v ∈ (idx v hv).1 := fun v hv =>
    hwf.min_mem { U : ℱ | v ∈ U.1 } _
  have hidx_min : ∀ v (hv : v ∈ ⋃₀ ℱ) (U : ℱ), v ∈ U.1 → ¬ r U (idx v hv) := fun v hv U hU =>
    hwf.not_lt_min { U : ℱ | v ∈ U.1 } hU
  let m : MemorylessStrategy V := fun v =>
    if hv : v ∈ ⋃₀ ℱ then strat (idx v hv) v else none
  have hm_step : ∀ v (hv : v ∈ ⋃₀ ℱ), v ∉ X → A.owner v = σ → ¬ A.IsDeadEnd v →
      ∃ w ∈ (idx v hv).1, m v = some w ∧ A.edge v w := by
    intro v hv hnv ho hnd
    obtain ⟨w, hw, hmw, he⟩ := (hspec (idx v hv)).1 v (hidx_mem v hv) hnv ho hnd
    exact ⟨w, hw, by simp only [m, hv, ↓reduceDIte, hmw], he⟩
  refine ⟨hsub, hopp, m, fun v hv hnv ho hnd => ?_, ?_, ?_⟩
  · obtain ⟨w, hw, hmw, he⟩ := hm_step v hv hnv ho hnd
    exact ⟨w, ⟨(idx v hv).1, (idx v hv).2, hw⟩, hmw, he⟩
  · intro verts hne hstep hdead hstart hconf
    by_cases hhit : ∃ i, ∃ hi : i < verts.length, verts[i]'hi ∈ X
    · exact Or.inl hhit
    · right
      push Not at hhit
      have hall : ∀ i (hi : i < verts.length), verts[i]'hi ∈ ⋃₀ ℱ := by
        intro i hi
        induction i with
        | zero =>
          rw [← List.head_eq_getElem_zero hne]; exact hstart
        | succ k ih =>
          have hk := ih (by omega)
          have he := hstep k hi
          by_cases ho : A.owner (verts[k]'(by omega)) = σ
          · obtain ⟨w, hw, hmw, _⟩ := hm_step _ hk (hhit k (by omega)) ho (fun hd => hd _ he)
            have hc := hconf k hi (fun j hj => hhit j (by omega)) ho
            rw [hmw, Option.some.injEq] at hc
            exact hc ▸ ⟨(idx _ hk).1, (idx _ hk).2, hw⟩
          · exact hopp _ hk (hhit k (by omega)) (Player.ne_iff_eq_opp.mp ho) _ he
      have hlastU : verts.getLast hne ∈ ⋃₀ ℱ := by
        rw [List.getLast_eq_getElem]
        exact hall _ (by have := List.length_pos_of_ne_nil hne; omega)
      set U := idx (verts.getLast hne) hlastU
      have hres := (hspec U).2.1 [verts.getLast hne] (by simp)
        (fun i hi => by simp at hi) (by simpa using hdead)
        (by simpa using hidx_mem _ hlastU) (fun i hi => by simp at hi)
      rcases hres with ⟨j, hj, hjX⟩ | ho
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp only [List.getElem_cons_zero] at hjX
        rw [List.getLast_eq_getElem] at hjX
        exact absurd hjX (hhit _ (by have := List.length_pos_of_ne_nil hne; omega))
      · simpa using ho
  · intro seq hstep hstart hconf
    by_contra hno
    push Not at hno
    have hall : ∀ i, seq i ∈ ⋃₀ ℱ := by
      intro i
      induction i with
      | zero => exact hstart
      | succ k ih =>
        have he := hstep k
        by_cases ho : A.owner (seq k) = σ
        · obtain ⟨w, hw, hmw, _⟩ := hm_step _ ih (hno k) ho (fun hd => hd _ he)
          have hc := hconf k (fun j _ => hno j) ho
          rw [hmw, Option.some.injEq] at hc
          exact hc ▸ ⟨(idx _ ih).1, (idx _ ih).2, hw⟩
        · exact hopp _ ih (hno k) (Player.ne_iff_eq_opp.mp ho) _ he
    have hmono : ∀ i, seq (i + 1) ∈ (idx (seq i) (hall i)).1 := by
      intro i
      have he := hstep i
      by_cases ho : A.owner (seq i) = σ
      · obtain ⟨w, hw, hmw, _⟩ := hm_step _ (hall i) (hno i) ho (fun hd => hd _ he)
        have hc := hconf i (fun j _ => hno j) ho
        rw [hmw, Option.some.injEq] at hc
        exact hc ▸ hw
      · exact (hℱ _ (idx (seq i) (hall i)).2).opp_closed _ (hidx_mem _ (hall i))
          (hno i) (Player.ne_iff_eq_opp.mp ho) _ he
    have hnoninc : ∀ i, idx (seq (i + 1)) (hall (i + 1)) = idx (seq i) (hall i) ∨
        r (idx (seq (i + 1)) (hall (i + 1))) (idx (seq i) (hall i)) := by
      intro i
      have hnotgt := hidx_min _ (hall (i + 1)) _ (hmono i)
      rcases trichotomous (r := r) (idx (seq (i + 1)) (hall (i + 1))) (idx (seq i) (hall i))
        with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl heq
      · exact absurd hgt hnotgt
    let Sidx : Set ℱ := Set.range fun i => idx (seq i) (hall i)
    let uMin : ℱ := hwf.min Sidx ⟨_, ⟨0, rfl⟩⟩
    obtain ⟨K, hK⟩ : ∃ K, idx (seq K) (hall K) = uMin := hwf.min_mem Sidx ⟨_, ⟨0, rfl⟩⟩
    have hconst : ∀ j, idx (seq (j + K)) (hall (j + K)) = uMin := by
      intro j
      induction j with
      | zero => simpa using hK
      | succ k ih =>
        have heqidx : k + 1 + K = k + K + 1 := by omega
        rcases hnoninc (k + K) with heq | hlt
        · simp only [heqidx]
          exact heq.trans ih
        · rw [ih] at hlt
          exact absurd hlt (hwf.not_lt_min Sidx ⟨k + K + 1, rfl⟩)
    obtain ⟨j, hjX⟩ := (hspec uMin).2.2 (seq.drop K)
      (fun j => by
        rw [drop_get_eq, drop_get_eq]
        have : j + 1 + K = j + K + 1 := by omega
        rw [this]; exact hstep (j + K))
      (by
        have h0 : (seq.drop K) 0 = seq K := by simp [drop_get_eq]
        rw [h0, ← hK]; exact hidx_mem (seq K) (hall K))
      (fun j _ ho => by
        have hc := hconf (j + K) (fun l _ => hno l) ho
        have h1 : j + 1 + K = j + K + 1 := by omega
        change strat uMin (seq (j + K)) = some (seq (j + 1 + K))
        rw [h1, ← hconst j]
        simpa only [m, hall (j + K), ↓reduceDIte] using hc)
    exact hno (j + K) hjX

/-- One-step controllable predecessor preserves `IsAttractorRegion`. -/
private theorem isAttractorRegion_cpre {V : Type*} {A : Arena V} {σ : Player} {X U : Set V}
    (hU : IsAttractorRegion A σ X U) :
    IsAttractorRegion A σ X (U ∪ { v | (A.owner v = σ ∧ ∃ w ∈ U, A.edge v w) ∨
      (A.owner v = σ.opp ∧ ∀ w, A.edge v w → w ∈ U) }) := by
  classical
  set C := U ∪ { v | (A.owner v = σ ∧ ∃ w ∈ U, A.edge v w) ∨
      (A.owner v = σ.opp ∧ ∀ w, A.edge v w → w ∈ U) }
  obtain ⟨mU, hmU_step, hmU_fin, hmU_inf⟩ := hU.has_strat
  let m : MemorylessStrategy V := fun v =>
    if v ∈ U then mU v
    else if h : ∃ w ∈ U, A.edge v w then some h.choose else none
  have hsub : X ⊆ C := fun x hx => Or.inl (hU.subset hx)
  have hopp : ∀ v ∈ C, v ∉ X → A.owner v = σ.opp → ∀ w, A.edge v w → w ∈ C := by
    intro v hv hnv ho w he
    rcases hv with hvU | (⟨h0, _⟩ | ⟨_, hall⟩)
    · exact Or.inl (hU.opp_closed v hvU hnv ho w he)
    · exact absurd (ho.symm.trans h0) (Player.opp_ne σ)
    · exact Or.inl (hall w he)
  have hm_step : ∀ v ∈ C, v ∉ X → A.owner v = σ → ¬ A.IsDeadEnd v →
      ∃ w ∈ U, m v = some w ∧ A.edge v w := by
    intro v hv hnv ho hnd
    by_cases hvU : v ∈ U
    · obtain ⟨w, hwU, hmw, he⟩ := hmU_step v hvU hnv ho hnd
      exact ⟨w, hwU, by simp [m, hvU, hmw], he⟩
    · rcases hv with hvU' | (⟨_, hex⟩ | ⟨h1, _⟩)
      · exact absurd hvU' hvU
      · exact ⟨hex.choose, hex.choose_spec.1, by simp [m, hvU, hex], hex.choose_spec.2⟩
      · exact absurd (h1.symm.trans ho) (Player.opp_ne σ)
  have hconf_U_fin : ∀ (verts : List V) (hne : verts ≠ [])
      (hstep : ∀ i (hi : i + 1 < verts.length), A.edge verts[i] verts[i + 1])
      (hdead : A.IsDeadEnd (verts.getLast hne)),
      verts.head hne ∈ U →
      (∀ i (hi : i + 1 < verts.length), (∀ j (hj : j ≤ i), verts[j]'(by omega) ∉ X) →
        A.owner verts[i] = σ → m verts[i] = some verts[i + 1]) →
      (∃ i, ∃ hi : i < verts.length, verts[i]'hi ∈ X) ∨
        A.owner (verts.getLast hne) = σ.opp := by
    intro verts hne hstep hdead hstU hc
    refine hmU_fin verts hne hstep hdead hstU ?_
    intro i hi hnoX ho
    have hinU : ∀ k (hk : k ≤ i), verts[k]'(by omega) ∈ U := by
      intro k hk
      induction k with
      | zero => rw [← List.head_eq_getElem_zero hne]; exact hstU
      | succ r ih =>
        have hrU := ih (by omega)
        have he := hstep r (by omega)
        have hrnX : verts[r]'(by omega) ∉ X := hnoX r (by omega)
        by_cases hor : A.owner (verts[r]'(by omega)) = σ
        · obtain ⟨w, hwU, hmw, _⟩ := hmU_step _ hrU hrnX hor (fun hd => hd _ he)
          have hcr := hc r (by omega) (fun j hj => hnoX j (by omega)) hor
          simp only [m, hrU, ↓reduceIte] at hcr
          rw [hmw, Option.some.injEq] at hcr
          exact hcr ▸ hwU
        · exact hU.opp_closed _ hrU hrnX (Player.ne_iff_eq_opp.mp hor) _ he
    have hci := hc i hi hnoX ho
    have hiU := hinU i le_rfl
    simpa only [m, hiU, ↓reduceIte] using hci
  have hconf_U_inf : ∀ (seq : ωSequence V) (hstep : ∀ i, A.edge (seq i) (seq (i + 1))),
      seq 0 ∈ U →
      (∀ i, (∀ j ≤ i, seq j ∉ X) → A.owner (seq i) = σ → m (seq i) = some (seq (i + 1))) →
      ∃ i, seq i ∈ X := by
    intro seq hstep hstU hc
    refine hmU_inf seq hstep hstU ?_
    intro i hnoX ho
    have hinU : ∀ k, k ≤ i → seq k ∈ U := by
      intro k hk
      induction k with
      | zero => exact hstU
      | succ r ih =>
        have hrU := ih (by omega)
        have he := hstep r
        have hrnX := hnoX r (by omega)
        by_cases hor : A.owner (seq r) = σ
        · obtain ⟨w, hwU, hmw, _⟩ := hmU_step _ hrU hrnX hor (fun hd => hd _ he)
          have hcr := hc r (fun j hj => hnoX j (by omega)) hor
          simp only [m, hrU, ↓reduceIte] at hcr
          rw [hmw, Option.some.injEq] at hcr
          exact hcr ▸ hwU
        · exact hU.opp_closed _ hrU hrnX (Player.ne_iff_eq_opp.mp hor) _ he
    have hci := hc i hnoX ho
    simpa only [m, hinU i le_rfl, ↓reduceIte] using hci
  refine ⟨hsub, hopp, m, fun v hv hnv ho hnd => ?_, ?_, ?_⟩
  · obtain ⟨w, hwU, hmw, he⟩ := hm_step v hv hnv ho hnd
    exact ⟨w, Or.inl hwU, hmw, he⟩
  · intro verts hne hstep hdead hstart hc
    by_cases hstX : verts.head hne ∈ X
    · refine Or.inl ⟨0, List.length_pos_of_ne_nil hne, ?_⟩
      rw [← List.head_eq_getElem_zero hne]; exact hstX
    · by_cases hstU : verts.head hne ∈ U
      · exact hconf_U_fin verts hne hstep hdead hstU hc
      · cases verts with
        | nil => exact absurd rfl hne
        | cons v₀ vs =>
          cases vs with
          | nil =>
            have hd0 : A.IsDeadEnd v₀ := by simpa using hdead
            rcases hstart with hvU | (⟨_, w, _, he⟩ | ⟨ho, _⟩)
            · exact absurd hvU hstU
            · exact absurd he (hd0 w)
            · exact Or.inr (by simpa using ho)
          | cons v₁ rest =>
            have hv1U : v₁ ∈ U := by
              have he0 : A.edge v₀ v₁ := hstep 0 (by simp)
              by_cases ho : A.owner v₀ = σ
              · obtain ⟨w, hwU, hmw, _⟩ := hm_step v₀ hstart hstX ho (fun hd => hd v₁ he0)
                have hc0 := hc 0 (by simp) (fun j hj => by
                  have : j = 0 := by omega
                  subst this; exact hstX) ho
                simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ] at hc0
                rw [hmw, Option.some.injEq] at hc0
                exact hc0 ▸ hwU
              · rcases hstart with hvU | (⟨h0, _⟩ | ⟨_, hall⟩)
                · exact absurd hvU hstU
                · exact absurd h0 ho
                · exact hall v₁ he0
            have hres := hconf_U_fin (v₁ :: rest) (by simp)
              (fun i hi => hstep (i + 1) (by simpa using hi)) (by simpa using hdead) hv1U
              (fun i hi hnoX ho => hc (i + 1) (by simpa using hi) (fun j hj => by
                cases j with
                | zero => exact hstX
                | succ r => exact hnoX r (by omega)) ho)
            rcases hres with ⟨i, hi, hiX⟩ | ho
            · exact Or.inl ⟨i + 1, by simpa using hi, hiX⟩
            · exact Or.inr (by simpa using ho)
  · intro seq hstep hstart hc
    by_cases hstX : seq 0 ∈ X
    · exact ⟨0, hstX⟩
    · by_cases hstU : seq 0 ∈ U
      · exact hconf_U_inf seq hstep hstU hc
      · have hv1U : seq 1 ∈ U := by
          have he0 : A.edge (seq 0) (seq 1) := hstep 0
          by_cases ho : A.owner (seq 0) = σ
          · obtain ⟨w, hwU, hmw, _⟩ := hm_step (seq 0) hstart hstX ho (fun hd => hd _ he0)
            have hc0 := hc 0 (fun j hj => by
              have : j = 0 := by omega
              subst this; exact hstX) ho
            rw [hmw, Option.some.injEq] at hc0
            exact hc0 ▸ hwU
          · rcases hstart with hvU | (⟨h0, _⟩ | ⟨_, hall⟩)
            · exact absurd hvU hstU
            · exact absurd h0 ho
            · exact hall _ he0
        obtain ⟨i, hiX⟩ := hconf_U_inf (seq.drop 1)
          (fun j => by rw [drop_get_eq, drop_get_eq]; exact hstep (j + 1)) hv1U
          (fun i hnoX ho => hc (i + 1) (fun j hj => by
            cases j with
            | zero => exact hstX
            | succ r =>
              have hr : r ≤ i := by omega
              exact hnoX r hr) ho)
        exact ⟨i + 1, hiX⟩

/-- Induced subgame on an arbitrary subset `S ⊆ V`. -/
private def restrictGame {V : Type*} (G : ParityGame V) (S : Set V) : ParityGame S where
  arena :=
    { owner := fun u => G.arena.owner u.1
      edge := fun u w => G.arena.edge u.1 w.1 }
  priority := fun u => G.priority u.1

/-- **Positional Determinacy of Parity Games** (Zielonka 1998): Every parity game `G` with bounded
priorities (`∀ v, G.priority v ≤ d`) on an arbitrary (possibly infinite) arena partitions `V` into
disjoint regions `W₀, W₁` with memoryless winning strategies for Player 0 on `W₀` and Player 1 on
`W₁`. -/
theorem parityGame_positional_determinacy.{u} {V : Type u} (G : ParityGame V) {d : ℕ}
    (hbdd : ∀ v, G.priority v ≤ d) :
    ∃ (W₀ W₁ : Set V), W₀ ∪ W₁ = Set.univ ∧ Disjoint W₀ W₁ ∧
      PlayerWinsMemorylessOn G.toGame .zero W₀ ∧
      PlayerWinsMemorylessOn G.toGame .one W₁ := by
  classical
  suffices hmain : ∀ (d : ℕ) {V' : Type u} (G' : ParityGame V'), (∀ v, G'.priority v ≤ d) →
      ∃ (W₀ W₁ : Set V'), W₀ ∪ W₁ = Set.univ ∧ Disjoint W₀ W₁ ∧
        IsWinningTrap G' .zero W₀ ∧ IsWinningTrap G' .one W₁ by
    obtain ⟨W₀, W₁, hunion, hdisj, ht₀, ht₁⟩ := hmain d G hbdd
    refine ⟨W₀, W₁, hunion, hdisj, ?_, ?_⟩
    · obtain ⟨m₀, hm₀_step, hm₀_win⟩ := ht₀.has_strat
      refine ⟨m₀, fun hist v hp ho hnd => ?_, hm₀_win⟩
      have hv : v ∈ W₀ := by
        have h := stay_in_trap_prefix ht₀.opp_closed hm₀_step hp hist.length (by simp)
        simpa using h
      obtain ⟨w, _, hmw, he⟩ := hm₀_step v hv ho hnd
      exact ⟨w, hmw, he⟩
    · obtain ⟨m₁, hm₁_step, hm₁_win⟩ := ht₁.has_strat
      refine ⟨m₁, fun hist v hp ho hnd => ?_, hm₁_win⟩
      have hv : v ∈ W₁ := by
        have h := stay_in_trap_prefix ht₁.opp_closed hm₁_step hp hist.length (by simp)
        simpa using h
      obtain ⟨w, _, hmw, he⟩ := hm₁_step v hv ho hnd
      exact ⟨w, hmw, he⟩
  intro d
  induction d with
  | zero =>
    intro V G hbdd0
    let W₁ : Set V := ⋃₀ { U : Set V | IsWinningTrap G .one U }
    have hW₁ : IsWinningTrap G .one W₁ := isWinningTrap_sUnion fun U hU => hU
    have hW₁_cpre : ∀ v, (G.arena.owner v = .one ∧ ∃ w ∈ W₁, G.arena.edge v w) ∨
        (G.arena.owner v = .zero ∧ ∀ w, G.arena.edge v w → w ∈ W₁) → v ∈ W₁ := by
      intro v hv
      have hc := isWinningTrap_cpre hW₁
      exact Set.subset_sUnion_of_mem hc (Or.inr hv)
    let W₀ : Set V := W₁ᶜ
    have hopp₀ : ∀ v ∈ W₀, G.arena.owner v = .one → ∀ w, G.arena.edge v w → w ∈ W₀ := by
      intro v hv ho w he hw1
      exact hv (hW₁_cpre v (Or.inl ⟨ho, w, hw1, he⟩))
    have hstep₀ : ∀ v ∈ W₀, G.arena.owner v = .zero → ∃ w ∈ W₀, G.arena.edge v w := by
      intro v hv ho
      by_contra h
      push Not at h
      exact hv (hW₁_cpre v (Or.inr ⟨ho, fun w he => by_contra fun hw0 => h w hw0 he⟩))
    let m₀ : MemorylessStrategy V := fun v =>
      if h : ∃ w ∈ W₀, G.arena.edge v w then some h.choose else none
    have hm₀_step : ∀ v ∈ W₀, G.arena.owner v = .zero → ¬ G.arena.IsDeadEnd v →
        ∃ w ∈ W₀, m₀ v = some w ∧ G.arena.edge v w := by
      intro v hv ho _
      have hex := hstep₀ v hv ho
      exact ⟨hex.choose, hex.choose_spec.1, by simp [m₀, hex], hex.choose_spec.2⟩
    have hW₀ : IsWinningTrap G .zero W₀ := by
      refine ⟨hopp₀, m₀, hm₀_step, fun π hst hc => ?_⟩
      cases π with
      | finite verts hne hstep hdead =>
        have hlast0 : verts.getLast hne ∈ W₀ := by
          rw [List.getLast_eq_getElem]
          exact stay_in_trap_finite hopp₀ hm₀_step hne hstep hdead hst hc _
            (by have := List.length_pos_of_ne_nil hne; omega)
        cases ho : G.arena.owner (verts.getLast hne) with
        | one => exact ho
        | zero =>
          obtain ⟨w, _, he⟩ := hstep₀ _ hlast0 ho
          exact absurd he (hdead w)
      | infinite seq _ =>
        refine (mem_maxParityWin_iff_of_bdd hbdd0 seq).mpr ⟨0, ⟨0, rfl⟩, ?_, ?_⟩
        · exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun i =>
            Nat.eq_zero_of_le_zero (hbdd0 (seq i)))
        · exact Filter.Eventually.of_forall fun i => hbdd0 (seq i)
    exact ⟨W₀, W₁, Set.compl_union_self W₁, disjoint_compl_left, hW₀, hW₁⟩
  | succ d ih =>
    intro V G hbddS
    let σ : Player := if Even (d + 1) then .zero else .one
    have hσ_even : σ = .zero ↔ Even (d + 1) := by simp [σ]
    have hσ_odd : σ = .one ↔ Odd (d + 1) := by
      simp [σ, ← Nat.not_even_iff_odd]
    let Wopp : Set V := ⋃₀ { U : Set V | IsWinningTrap G σ.opp U }
    have hWopp : IsWinningTrap G σ.opp Wopp := isWinningTrap_sUnion fun U hU => hU
    have hWopp_cpre : ∀ v, (G.arena.owner v = σ.opp ∧ ∃ w ∈ Wopp, G.arena.edge v w) ∨
        (G.arena.owner v = σ ∧ ∀ w, G.arena.edge v w → w ∈ Wopp) → v ∈ Wopp := by
      intro v hv
      have hc := isWinningTrap_cpre hWopp
      refine Set.subset_sUnion_of_mem hc (Or.inr ?_)
      change (G.arena.owner v = σ.opp ∧ ∃ w ∈ Wopp, G.arena.edge v w) ∨
        (G.arena.owner v = σ.opp.opp ∧ ∀ w, G.arena.edge v w → w ∈ Wopp)
      simpa only [Player.opp_opp] using hv
    let G'Set : Set V := Woppᶜ
    let G' : ParityGame G'Set := restrictGame G G'Set
    have hG'_opp_closed : ∀ v ∈ G'Set, G.arena.owner v = σ.opp →
        ∀ w, G.arena.edge v w → w ∈ G'Set := by
      intro v hv ho w he hw
      exact hv (hWopp_cpre v (Or.inl ⟨ho, w, hw, he⟩))
    have hG'_own_step : ∀ v ∈ G'Set, G.arena.owner v = σ → ∃ w ∈ G'Set, G.arena.edge v w := by
      intro v hv ho
      by_contra h
      push Not at h
      exact hv (hWopp_cpre v (Or.inr ⟨ho, fun w he => by_contra fun hw0 => h w hw0 he⟩))
    let X : Set G'Set := { u | G'.priority u = d + 1 }
    let B : Set G'Set := ⋃₀ { U : Set G'Set | IsAttractorRegion G'.arena σ X U }
    have hB : IsAttractorRegion G'.arena σ X B :=
      isAttractorRegion_sUnion (isAttractorRegion_self G'.arena σ X) fun U hU => hU
    have hB_cpre : ∀ u : G'Set,
        (G'.arena.owner u = σ ∧ ∃ w ∈ B, G'.arena.edge u w) ∨
        (G'.arena.owner u = σ.opp ∧ ∀ w, G'.arena.edge u w → w ∈ B) → u ∈ B := by
      intro u hu
      exact Set.subset_sUnion_of_mem (isAttractorRegion_cpre hB) (Or.inr hu)
    let HSet : Set G'Set := Bᶜ
    let H : ParityGame HSet := restrictGame G' HSet
    have hH_bdd : ∀ u : HSet, H.priority u ≤ d := by
      intro u
      change G.priority u.1.1 ≤ d
      have hle := hbddS u.1.1
      have hne : G.priority u.1.1 ≠ d + 1 := fun heq => u.2 (hB.subset heq)
      omega
    obtain ⟨H₀, H₁, hHunion, hHdisj, hH₀, hH₁⟩ := ih H hH_bdd
    have hH_split : ∃ (Hσ Hopp : Set HSet), Hσ ∪ Hopp = Set.univ ∧ Disjoint Hσ Hopp ∧
        IsWinningTrap H σ Hσ ∧ IsWinningTrap H σ.opp Hopp := by
      cases hσ : σ with
      | zero => exact ⟨H₀, H₁, hHunion, hHdisj, hH₀, hH₁⟩
      | one => exact ⟨H₁, H₀, Set.union_comm H₀ H₁ ▸ hHunion, hHdisj.symm, hH₁, hH₀⟩
    obtain ⟨Hσ, Hopp, hHunion', _, hHσ, hHopp⟩ := hH_split
    -- Show `Hopp = ∅` by lifting `Wopp ∪ Hopp` to a `σ.opp`-winning trap in `G`.
    have hHopp_empty : Hopp = ∅ := by
      let HoppV : Set V :=
        { v | ∃ (h1 : v ∈ G'Set) (h2 : ⟨v, h1⟩ ∈ HSet), ⟨⟨v, h1⟩, h2⟩ ∈ Hopp }
      have hlift : IsWinningTrap G σ.opp (Wopp ∪ HoppV) := by
        obtain ⟨mW, hmW_step, hmW_win⟩ := hWopp.has_strat
        obtain ⟨mH, hmH_step, hmH_win⟩ := hHopp.has_strat
        have hopp_cl : ∀ v ∈ Wopp ∪ HoppV, G.arena.owner v = σ →
            ∀ w, G.arena.edge v w → w ∈ Wopp ∪ HoppV := by
          intro v hv ho w he
          rcases hv with hvW | ⟨h1, h2, hvH⟩
          · exact Or.inl (hWopp.opp_closed v hvW (by simpa using ho) w he)
          · by_cases hwW : w ∈ Wopp
            · exact Or.inl hwW
            · have hwB : ⟨w, hwW⟩ ∉ B := fun hwB' =>
                h2 (hB_cpre ⟨v, h1⟩ (Or.inl ⟨ho, ⟨w, hwW⟩, hwB', he⟩))
              have hoH : H.arena.owner ⟨⟨v, h1⟩, h2⟩ = σ.opp.opp := by
                change G.arena.owner v = σ.opp.opp
                simpa only [Player.opp_opp] using ho
              have hwH : ⟨⟨w, hwW⟩, hwB⟩ ∈ Hopp :=
                hHopp.opp_closed ⟨⟨v, h1⟩, h2⟩ hvH hoH ⟨⟨w, hwW⟩, hwB⟩ he
              exact Or.inr ⟨hwW, hwB, hwH⟩
        let m : MemorylessStrategy V := fun v =>
          if v ∈ Wopp then mW v
          else if h : ∃ (h1 : v ∈ G'Set) (h2 : ⟨v, h1⟩ ∈ HSet), ⟨⟨v, h1⟩, h2⟩ ∈ Hopp then
            (mH ⟨⟨v, h.1⟩, h.2.1⟩).map (fun u => u.1.1)
          else none
        have hm_step : ∀ v ∈ Wopp ∪ HoppV, G.arena.owner v = σ.opp → ¬ G.arena.IsDeadEnd v →
            ∃ w ∈ Wopp ∪ HoppV, m v = some w ∧ G.arena.edge v w := by
          intro v hv ho hnd
          by_cases hvW : v ∈ Wopp
          · obtain ⟨w, hwW, hmw, he⟩ := hmW_step v hvW ho hnd
            exact ⟨w, Or.inl hwW, by simp [m, hvW, hmw], he⟩
          · rcases hv with hvW' | hvH
            · exact absurd hvW' hvW
            · obtain ⟨h1, h2, hmem⟩ := hvH
              have hvH' : ∃ (h1 : v ∈ G'Set) (h2 : ⟨v, h1⟩ ∈ HSet), ⟨⟨v, h1⟩, h2⟩ ∈ Hopp :=
                ⟨h1, h2, hmem⟩
              have hndH : ¬ H.arena.IsDeadEnd ⟨⟨v, h1⟩, h2⟩ := by
                intro hdH
                have hex : ∃ u : G'Set, G'.arena.edge ⟨v, h1⟩ u ∧ u ∉ B := by
                  by_contra hall
                  push Not at hall
                  exact h2 (hB_cpre ⟨v, h1⟩ (Or.inr ⟨ho, fun u hu => hall u hu⟩))
                obtain ⟨u, heu, huB⟩ := hex
                exact hdH ⟨u, huB⟩ heu
              obtain ⟨u, huH, hmu, heu⟩ := hmH_step ⟨⟨v, h1⟩, h2⟩ hmem ho hndH
              refine ⟨u.1.1, Or.inr ⟨u.1.2, u.2, huH⟩, ?_, heu⟩
              simp [m, hvW, hvH', hmu]
        refine ⟨fun v hv ho w he => hopp_cl v hv (by simpa using ho) w he, m, hm_step, ?_⟩
        intro π hstart hconf
        have hconf_W : ∀ π' : Play G.arena, π'.start ∈ Wopp →
            IsConformPlay G.arena σ.opp m.toStrategy π' → G.toGame.PlayerWinsPlay σ.opp π' := by
          intro π' hst' hc'
          refine hmW_win π' hst' ?_
          cases π' with
          | finite verts hne hstep hdead =>
            have hin : ∀ i (hi : i < verts.length), verts[i]'hi ∈ Wopp := by
              intro i hi
              induction i with
              | zero => rw [← List.head_eq_getElem_zero hne]; exact hst'
              | succ k ih =>
                have hk := ih (by omega)
                have he := hstep k hi
                by_cases ho : G.arena.owner (verts[k]'(by omega)) = σ.opp
                · obtain ⟨w, hwW, hmw, _⟩ := hmW_step _ hk ho (fun hd => hd _ he)
                  have hck : m (verts[k]'(by omega)) = some (verts[k + 1]'hi) := hc' k hi ho
                  simp only [m, hk, ↓reduceIte] at hck
                  rw [hmw, Option.some.injEq] at hck
                  exact hck ▸ hwW
                · exact hWopp.opp_closed _ hk (Player.ne_iff_eq_opp.mp ho) _ he
            intro i hi ho
            have hck : m (verts[i]'(by omega)) = some (verts[i + 1]'hi) := hc' i hi ho
            simpa only [MemorylessStrategy.toStrategy_apply, m, hin i (by omega), ↓reduceIte] using
              hck
          | infinite seq hstep =>
            have hin : ∀ i, seq i ∈ Wopp := by
              intro i
              induction i with
              | zero => exact hst'
              | succ k ih =>
                have he := hstep k
                by_cases ho : G.arena.owner (seq k) = σ.opp
                · obtain ⟨w, hwW, hmw, _⟩ := hmW_step _ ih ho (fun hd => hd _ he)
                  have hck : m (seq k) = some (seq (k + 1)) := hc' k ho
                  simp only [m, ih, ↓reduceIte] at hck
                  rw [hmw, Option.some.injEq] at hck
                  exact hck ▸ hwW
                · exact hWopp.opp_closed _ ih (Player.ne_iff_eq_opp.mp ho) _ he
            intro i ho
            have hck : m (seq i) = some (seq (i + 1)) := hc' i ho
            simpa only [MemorylessStrategy.toStrategy_apply, m, hin i, ↓reduceIte] using hck
        cases π with
        | finite verts hne hstep hdead =>
          by_cases hhitW : ∃ i, ∃ hi : i < verts.length, verts[i]'hi ∈ Wopp
          · obtain ⟨i, hi, hiW⟩ := hhitW
            let vs := verts.drop i
            have hvs_ne : vs ≠ [] := by simp [vs]; omega
            let π' : Play G.arena := Play.finite vs hvs_ne
              (fun j hj => by
                simp only [vs, List.length_drop] at hj
                simp only [vs, List.getElem_drop]
                exact hstep (i + j) (by omega))
              (by simpa [vs, List.getLast_drop hvs_ne] using hdead)
            have hst' : π'.start ∈ Wopp := by
              have h0 : vs.head hvs_ne = verts[i]'hi := by
                rw [List.head_eq_getElem_zero]; simp [vs]
              rw [Play.start_finite, h0]; exact hiW
            have hc' : IsConformPlay G.arena σ.opp m.toStrategy π' := fun j hj ho => by
              simp only [vs, List.length_drop] at hj
              simp only [vs, List.getElem_drop] at ho ⊢
              exact hconf (i + j) (by omega) ho
            have hwin := hconf_W π' hst' hc'
            have hgl' : vs.getLast hvs_ne = verts.getLast hne := List.getLast_drop hvs_ne
            have hwin' : G.arena.owner (vs.getLast hvs_ne) = σ := by
              cases hσeq : σ with
              | zero =>
                have h1 : G.toGame.PlayerWinsPlay Player.one π' :=
                  wins_play_cast (by rw [hσeq]; rfl) hwin
                exact h1
              | one =>
                have h1 : G.toGame.PlayerWinsPlay Player.zero π' :=
                  wins_play_cast (by rw [hσeq]; rfl) hwin
                exact h1
            rw [hgl'] at hwin'
            cases hσeq : σ with
            | zero => rw [hσeq] at hwin'; exact hwin'
            | one => rw [hσeq] at hwin'; exact hwin'
          · push Not at hhitW
            have hinH : ∀ i (hi : i < verts.length), verts[i]'hi ∈ HoppV := by
              intro i hi
              induction i with
              | zero =>
                have h0 : verts[0]'hi ∈ Wopp ∪ HoppV := by
                  rw [← List.head_eq_getElem_zero hne]; exact hstart
                exact h0.resolve_left (hhitW 0 hi)
              | succ k ih =>
                have hk := ih (by omega)
                have he := hstep k hi
                have hnext : verts[k + 1]'hi ∈ Wopp ∪ HoppV := by
                  by_cases ho : G.arena.owner (verts[k]'(by omega)) = σ.opp
                  · obtain ⟨w, hw, hmw, _⟩ := hm_step _ (Or.inr hk) ho (fun hd => hd _ he)
                    have hck : m (verts[k]'(by omega)) = some (verts[k + 1]'hi) := hconf k hi ho
                    rw [hmw, Option.some.injEq] at hck
                    exact hck ▸ hw
                  · exact hopp_cl _ (Or.inr hk) (by
                      have := Player.ne_iff_eq_opp.mp ho; simpa using this) _ he
                exact hnext.resolve_left (hhitW (k + 1) hi)
            let vertsH : List HSet := verts.attach.map fun ⟨x, hx⟩ =>
              have hxH : x ∈ HoppV := by
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
                exact hinH i hi
              ⟨⟨x, hxH.1⟩, hxH.2.1⟩
            have hneH : vertsH ≠ [] := by simp [vertsH, hne]
            have hlenH : vertsH.length = verts.length := by simp [vertsH]
            have hvalH : ∀ i (hi : i < vertsH.length),
                (vertsH[i]'hi).1.1 = verts[i]'(hlenH ▸ hi) := by
              intro i hi; simp [vertsH]
            have hgl : (vertsH.getLast hneH).1.1 = verts.getLast hne := by
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hvalH]
              simp only [hlenH]
            let πH : Play H.arena := Play.finite vertsH hneH
              (fun i hi => by
                change G.arena.edge (vertsH[i]'(by omega)).1.1 (vertsH[i + 1]'hi).1.1
                rw [hvalH i (by omega), hvalH (i + 1) hi]
                exact hstep i (hlenH ▸ hi))
              (fun w hw => hdead w.1.1 (hgl ▸ hw))
            have hstH : πH.start ∈ Hopp := by
              have h0 := hinH 0 (List.length_pos_of_ne_nil hne)
              have hhd : (vertsH.head hneH).1.1 = verts[0]'(List.length_pos_of_ne_nil hne) := by
                rw [List.head_eq_getElem_zero, hvalH]
              have heq : vertsH.head hneH =
                  ⟨⟨verts[0]'(List.length_pos_of_ne_nil hne), h0.1⟩, h0.2.1⟩ :=
                Subtype.ext (Subtype.ext hhd)
              change vertsH.head hneH ∈ Hopp
              rw [heq]; exact h0.2.2
            have hcH : IsConformPlay H.arena σ.opp mH.toStrategy πH := by
              intro i hi ho
              have hi' : i + 1 < verts.length := hlenH ▸ hi
              have hvH : ∃ (h1 : verts[i] ∈ G'Set) (h2 : ⟨verts[i], h1⟩ ∈ HSet),
                  ⟨⟨verts[i], h1⟩, h2⟩ ∈ Hopp := hinH i (by omega)
              have hvW := hhitW i (by omega)
              have ho' : G.arena.owner verts[i] = σ.opp := by
                change G.arena.owner (vertsH[i]'(by omega)).1.1 = σ.opp at ho
                rwa [hvalH i (by omega)] at ho
              have hci : m verts[i] = some verts[i + 1] := hconf i hi' ho'
              simp only [m, hvW, ↓reduceIte, hvH, ↓reduceDIte] at hci
              cases hmHi : mH ⟨⟨verts[i], hvH.1⟩, hvH.2.1⟩ with
              | none => simp [hmHi] at hci
              | some u =>
                simp only [hmHi, Option.map_some, Option.some.injEq] at hci
                have hvi_eq : vertsH[i]'(by omega) = ⟨⟨verts[i], hvH.1⟩, hvH.2.1⟩ :=
                  Subtype.ext (Subtype.ext (hvalH i (by omega)))
                have hvi1_eq : vertsH[i + 1]'hi = u :=
                  Subtype.ext (Subtype.ext ((hvalH (i + 1) hi).trans hci.symm))
                change mH (vertsH[i]'(by omega)) = some (vertsH[i + 1]'hi)
                rw [hvi_eq, hvi1_eq, hmHi]
            have hwinH := hmH_win πH hstH hcH
            have hwin' : G.arena.owner (vertsH.getLast hneH).1.1 = σ := by
              cases hσeq : σ with
              | zero =>
                have h1 : H.toGame.PlayerWinsPlay Player.one πH :=
                  wins_play_cast (by rw [hσeq]; rfl) hwinH
                exact h1
              | one =>
                have h1 : H.toGame.PlayerWinsPlay Player.zero πH :=
                  wins_play_cast (by rw [hσeq]; rfl) hwinH
                exact h1
            rw [hgl] at hwin'
            cases hσeq : σ with
            | zero => rw [hσeq] at hwin'; exact hwin'
            | one => rw [hσeq] at hwin'; exact hwin'
        | infinite seq hstep =>
          by_cases hhitW : ∃ i, seq i ∈ Wopp
          · obtain ⟨i, hiW⟩ := hhitW
            let π' : Play G.arena := Play.infinite (seq.drop i) (fun j => by
              rw [drop_get_eq, drop_get_eq]
              have : j + 1 + i = j + i + 1 := by omega
              rw [this]; exact hstep (j + i))
            have hst' : π'.start ∈ Wopp := by
              have : π'.start = seq i := by simp [π', drop_get_eq]
              rw [this]; exact hiW
            have hc' : IsConformPlay G.arena σ.opp m.toStrategy π' := fun j ho => by
              have hc := hconf (j + i) ho
              have : j + 1 + i = j + i + 1 := by omega
              change m (seq (j + i)) = some (seq (j + 1 + i))
              rw [this]; exact hc
            have hwin := hconf_W π' hst' hc'
            cases hσeq : σ with
            | zero =>
              have h1 : G.toGame.PlayerWinsPlay Player.one π' :=
                wins_play_cast (by rw [hσeq]; rfl) hwin
              have hwin' : seq.drop i ∉ MaxParityWin G.priority := h1
              exact mt (maxParityWin_drop_iff G.priority seq i).mpr hwin'
            | one =>
              have h1 : G.toGame.PlayerWinsPlay Player.zero π' :=
                wins_play_cast (by rw [hσeq]; rfl) hwin
              have hwin' : seq.drop i ∈ MaxParityWin G.priority := h1
              exact (maxParityWin_drop_iff G.priority seq i).mp hwin'
          · push Not at hhitW
            have hinH : ∀ i, seq i ∈ HoppV := by
              intro i
              induction i with
              | zero => exact hstart.resolve_left (hhitW 0)
              | succ k ih =>
                have he := hstep k
                have hnext : seq (k + 1) ∈ Wopp ∪ HoppV := by
                  by_cases ho : G.arena.owner (seq k) = σ.opp
                  · obtain ⟨w, hw, hmw, _⟩ := hm_step _ (Or.inr ih) ho (fun hd => hd _ he)
                    have hck : m (seq k) = some (seq (k + 1)) := hconf k ho
                    rw [hmw, Option.some.injEq] at hck
                    exact hck ▸ hw
                  · exact hopp_cl _ (Or.inr ih) (by
                      have := Player.ne_iff_eq_opp.mp ho; simpa using this) _ he
                exact hnext.resolve_left (hhitW (k + 1))
            let seqH : ωSequence HSet := ⟨fun i => ⟨⟨seq i, (hinH i).1⟩, (hinH i).2.1⟩⟩
            let πH : Play H.arena := Play.infinite seqH (fun i => hstep i)
            have hstH : πH.start ∈ Hopp := (hinH 0).2.2
            have hcH : IsConformPlay H.arena σ.opp mH.toStrategy πH := by
              intro i ho
              have hvH : ∃ (h1 : seq i ∈ G'Set) (h2 : ⟨seq i, h1⟩ ∈ HSet),
                  ⟨⟨seq i, h1⟩, h2⟩ ∈ Hopp := hinH i
              have hci : m (seq i) = some (seq (i + 1)) := hconf i ho
              simp only [m, hhitW i, ↓reduceIte, hvH, ↓reduceDIte] at hci
              cases hmHi : mH (seqH i) with
              | none =>
                change (mH (seqH i)).map (fun u => u.1.1) = some (seq (i + 1)) at hci
                simp [hmHi] at hci
              | some u =>
                change (mH (seqH i)).map (fun u => u.1.1) = some (seq (i + 1)) at hci
                simp only [hmHi, Option.map_some, Option.some.injEq] at hci
                have hu : seqH (i + 1) = u := Subtype.ext (Subtype.ext hci.symm)
                change mH (seqH i) = some (seqH (i + 1))
                rw [hu, hmHi]
            have hwinH := hmH_win πH hstH hcH
            have hmap : seqH.map H.priority = seq.map G.priority := DFunLike.ext _ _ fun _ => rfl
            cases hσeq : σ with
            | zero =>
              have h1 : H.toGame.PlayerWinsPlay Player.one πH :=
                wins_play_cast (by rw [hσeq]; rfl) hwinH
              have hwinH' : seqH ∉ MaxParityWin H.priority := h1
              change seq ∉ MaxParityWin G.priority
              simpa only [mem_maxParityWin_iff, hmap] using hwinH'
            | one =>
              have h1 : H.toGame.PlayerWinsPlay Player.zero πH :=
                wins_play_cast (by rw [hσeq]; rfl) hwinH
              have hwinH' : seqH ∈ MaxParityWin H.priority := h1
              change seq ∈ MaxParityWin G.priority
              simpa only [mem_maxParityWin_iff, hmap] using hwinH'
      have hsubW : Wopp ∪ HoppV ⊆ Wopp := Set.subset_sUnion_of_mem hlift
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      exact u.1.2 (hsubW (Or.inr ⟨u.1.2, u.2, hu⟩))
    have hHσ_univ : Hσ = Set.univ := by
      simpa [hHopp_empty] using hHunion'
    obtain ⟨mH, hmH_step, hmH_win⟩ := hHσ.has_strat
    obtain ⟨mB, hmB_step, _, hmB_inf⟩ := hB.has_strat
    let m : MemorylessStrategy V := fun v =>
      if h1 : v ∈ G'Set then
        if h2 : ⟨v, h1⟩ ∈ B then
          if G.priority v = d + 1 then
            if hex : ∃ w ∈ G'Set, G.arena.edge v w then some hex.choose else none
          else
            (mB ⟨v, h1⟩).map Subtype.val
        else
          (mH ⟨⟨v, h1⟩, h2⟩).map (fun u => u.1.1)
      else none
    have hm_step : ∀ v ∈ G'Set, G.arena.owner v = σ → ¬ G.arena.IsDeadEnd v →
        ∃ w ∈ G'Set, m v = some w ∧ G.arena.edge v w := by
      intro v h1 ho _
      by_cases h2 : ⟨v, h1⟩ ∈ B
      · by_cases hX : G.priority v = d + 1
        · have hex := hG'_own_step v h1 ho
          exact ⟨hex.choose, hex.choose_spec.1,
            by simp [m, h1, h2, hX, hex], hex.choose_spec.2⟩
        · have hndG' : ¬ G'.arena.IsDeadEnd ⟨v, h1⟩ := by
            intro hd
            obtain ⟨w, hw1, he⟩ := hG'_own_step v h1 ho
            exact hd ⟨w, hw1⟩ he
          obtain ⟨u, _, hmu, heu⟩ := hmB_step ⟨v, h1⟩ h2 hX ho hndG'
          exact ⟨u.1, u.2, by simp [m, h1, h2, hX, hmu], heu⟩
      · have hndH : ¬ H.arena.IsDeadEnd ⟨⟨v, h1⟩, h2⟩ := by
          intro hdH
          obtain ⟨w, hw1, he⟩ := hG'_own_step v h1 ho
          have hw2 : ⟨w, hw1⟩ ∉ B := fun hwB =>
            h2 (hB_cpre ⟨v, h1⟩ (Or.inl ⟨ho, ⟨w, hw1⟩, hwB, he⟩))
          exact hdH ⟨⟨w, hw1⟩, hw2⟩ he
        obtain ⟨u, _, hmu, heu⟩ := hmH_step ⟨⟨v, h1⟩, h2⟩ (by rw [hHσ_univ]; trivial) ho hndH
        exact ⟨u.1.1, u.1.2, by simp [m, h1, h2, hmu], heu⟩
    have hWσ : IsWinningTrap G σ G'Set := by
      refine ⟨hG'_opp_closed, m, hm_step, ?_⟩
      intro π hstart hconf
      cases π with
      | finite verts hne hstep hdead =>
        have hlastG' : verts.getLast hne ∈ G'Set := by
          rw [List.getLast_eq_getElem]
          exact stay_in_trap_finite hG'_opp_closed hm_step hne hstep hdead hstart hconf _
            (by have := List.length_pos_of_ne_nil hne; omega)
        by_cases ho : G.arena.owner (verts.getLast hne) = σ.opp
        · cases hσeq : σ <;> (rw [hσeq] at ho; exact ho)
        · have ho' : G.arena.owner (verts.getLast hne) = σ := by
            have := Player.ne_iff_eq_opp.mp ho
            simpa only [Player.opp_opp] using this
          obtain ⟨w, _, he⟩ := hG'_own_step _ hlastG' ho'
          exact absurd he (hdead w)
      | infinite seq hstep =>
        have hinG' : ∀ i, seq i ∈ G'Set := by
          intro i
          induction i with
          | zero => exact hstart
          | succ k ih =>
            have he := hstep k
            by_cases ho : G.arena.owner (seq k) = σ
            · obtain ⟨w, hw1, hmw, _⟩ := hm_step _ ih ho (fun hd => hd _ he)
              have hck : m (seq k) = some (seq (k + 1)) := hconf k ho
              rw [hmw, Option.some.injEq] at hck
              exact hck ▸ hw1
            · exact hG'_opp_closed _ ih (Player.ne_iff_eq_opp.mp ho) _ he
        by_cases hfreqX : ∃ᶠ i in atTop, G.priority (seq i) = d + 1
        · have hev : ∀ᶠ i in atTop, G.priority (seq i) ≤ d + 1 :=
            Filter.Eventually.of_forall fun i => hbddS (seq i)
          cases hσeq : σ with
          | zero =>
            exact (mem_maxParityWin_iff_of_bdd hbddS seq).mpr
              ⟨d + 1, hσ_even.mp hσeq, hfreqX, hev⟩
          | one =>
            exact (not_mem_maxParityWin_iff_of_bdd hbddS seq).mpr
              ⟨d + 1, hσ_odd.mp hσeq, hfreqX, hev⟩
        · rw [Filter.not_frequently, Filter.eventually_atTop] at hfreqX
          obtain ⟨K, hK⟩ := hfreqX
          have hnoB : ∀ i ≥ K, ⟨seq i, hinG' i⟩ ∉ B := by
            intro i hi hiB
            let seqG' : ωSequence G'Set := ⟨fun j => ⟨seq (j + i), hinG' (j + i)⟩⟩
            obtain ⟨j, hjX⟩ := hmB_inf seqG'
              (fun j => by
                change G.arena.edge (seq (j + i)) (seq (j + 1 + i))
                have : j + 1 + i = j + i + 1 := by omega
                rw [this]; exact hstep (j + i))
              (by
                have h0 : seqG' 0 = ⟨seq i, hinG' i⟩ :=
                  Subtype.ext (show seq (0 + i) = seq i by rw [Nat.zero_add])
                rw [h0]; exact hiB)
              (fun j _ ho => by
                have hjB : ∀ r ≤ j, seqG' r ∈ B := by
                  intro r hr
                  induction r with
                  | zero =>
                    have h0 : seqG' 0 = ⟨seq i, hinG' i⟩ :=
                      Subtype.ext (show seq (0 + i) = seq i by rw [Nat.zero_add])
                    rw [h0]; exact hiB
                  | succ t iht =>
                    have htB : ⟨seq (t + i), hinG' (t + i)⟩ ∈ B := iht (by omega)
                    have htnX : G.priority (seq (t + i)) ≠ d + 1 := hK (t + i) (by omega)
                    have he : G.arena.edge (seq (t + i)) (seq (t + 1 + i)) := by
                      have : t + 1 + i = t + i + 1 := by omega
                      rw [this]; exact hstep (t + i)
                    by_cases hot : G.arena.owner (seq (t + i)) = σ
                    · obtain ⟨u, huB, hmu, _⟩ := hmB_step (seqG' t) htB htnX hot (fun hd =>
                        hd (seqG' (t + 1)) he)
                      have hct : m (seq (t + i)) = some (seq (t + 1 + i)) := by
                        have h1 : t + 1 + i = t + i + 1 := by omega
                        rw [h1]; exact hconf (t + i) hot
                      simp only [m, hinG' (t + i), htB, htnX, ↓reduceDIte, ↓reduceIte] at hct
                      change (mB (seqG' t)).map Subtype.val = some (seq (t + 1 + i)) at hct
                      simp only [hmu, Option.map_some, Option.some.injEq] at hct
                      have heq : seqG' (t + 1) = u := Subtype.ext hct.symm
                      exact heq ▸ huB
                    · exact hB.opp_closed (seqG' t) htB htnX (Player.ne_iff_eq_opp.mp hot)
                        (seqG' (t + 1)) he
                have hjnX : G.priority (seq (j + i)) ≠ d + 1 := hK (j + i) (by omega)
                have hcj : m (seq (j + i)) = some (seq (j + 1 + i)) := by
                  have h1 : j + 1 + i = j + i + 1 := by omega
                  rw [h1]; exact hconf (j + i) ho
                have hjBj : ⟨seq (j + i), hinG' (j + i)⟩ ∈ B := hjB j le_rfl
                simp only [m, hinG' (j + i), hjBj, hjnX, ↓reduceDIte, ↓reduceIte] at hcj
                change (mB (seqG' j)).map Subtype.val = some (seq (j + 1 + i)) at hcj
                cases hmBj : mB (seqG' j) with
                | none => simp [hmBj] at hcj
                | some u =>
                  simp only [hmBj, Option.map_some, Option.some.injEq] at hcj
                  have hu : u = seqG' (j + 1) := Subtype.ext hcj
                  exact congrArg some hu)
            exact hK (j + i) (by omega) hjX
          let seqH : ωSequence HSet :=
            ⟨fun j => ⟨⟨seq (j + K), hinG' (j + K)⟩, hnoB (j + K) (by omega)⟩⟩
          let πH : Play H.arena := Play.infinite seqH (fun j => by
            change G.arena.edge (seq (j + K)) (seq (j + 1 + K))
            have : j + 1 + K = j + K + 1 := by omega
            rw [this]; exact hstep (j + K))
          have hcH : IsConformPlay H.arena σ mH.toStrategy πH := by
            intro j ho
            have hcj : m (seq (j + K)) = some (seq (j + 1 + K)) := by
              have h1 : j + 1 + K = j + K + 1 := by omega
              rw [h1]; exact hconf (j + K) ho
            simp only [m, hinG' (j + K), hnoB (j + K) (by omega), ↓reduceDIte] at hcj
            change (mH (seqH j)).map (fun u => u.1.1) = some (seq (j + 1 + K)) at hcj
            cases hmHj : mH (seqH j) with
            | none => simp [hmHj] at hcj
            | some u =>
              simp only [hmHj, Option.map_some, Option.some.injEq] at hcj
              have hu : u = seqH (j + 1) := Subtype.ext (Subtype.ext hcj)
              change mH (seqH j) = some (seqH (j + 1))
              rw [hmHj, hu]
          have hwinH := hmH_win πH (by rw [hHσ_univ]; trivial) hcH
          have hmap : seqH.map H.priority = (seq.drop K).map G.priority :=
            DFunLike.ext _ _ fun _ => rfl
          cases hσeq : σ with
          | zero =>
            have h1 : H.toGame.PlayerWinsPlay Player.zero πH :=
              wins_play_cast hσeq hwinH
            have hwinH' : seqH ∈ MaxParityWin H.priority := h1
            change seq ∈ MaxParityWin G.priority
            rw [← maxParityWin_drop_iff G.priority seq K]
            simpa only [mem_maxParityWin_iff, hmap] using hwinH'
          | one =>
            have h1 : H.toGame.PlayerWinsPlay Player.one πH :=
              wins_play_cast hσeq hwinH
            have hwinH' : seqH ∉ MaxParityWin H.priority := h1
            change seq ∉ MaxParityWin G.priority
            rw [← maxParityWin_drop_iff G.priority seq K]
            simpa only [mem_maxParityWin_iff, hmap] using hwinH'
    cases hσ : σ with
    | zero =>
      rw [hσ] at hWσ hWopp
      exact ⟨G'Set, Wopp, Set.compl_union_self Wopp, disjoint_compl_left, hWσ, hWopp⟩
    | one =>
      rw [hσ] at hWσ hWopp
      exact ⟨Wopp, G'Set, Set.union_compl_self Wopp, disjoint_compl_right, hWopp, hWσ⟩

/-- In a bounded-priority parity game, having any winning strategy on `{v}` is equivalent to having
a memoryless winning strategy on `{v}`. -/
theorem playerWinsOn_iff_memoryless_of_bdd {V : Type*} (G : ParityGame V) {d : ℕ}
    (hbdd : ∀ v, G.priority v ≤ d) (σ : Player) (v : V) :
    PlayerWinsOn G.toGame σ {v} ↔ PlayerWinsMemorylessOn G.toGame σ {v} := by
  constructor
  · intro hwin
    obtain ⟨W₀, W₁, hunion, _, hm₀, hm₁⟩ := parityGame_positional_determinacy G hbdd
    have hv : v ∈ W₀ ∪ W₁ := by rw [hunion]; trivial
    have hsub : ∀ {τ U}, v ∈ U → PlayerWinsMemorylessOn G.toGame τ U →
        PlayerWinsMemorylessOn G.toGame τ {v} := by
      rintro τ U hvU ⟨m, hmS, hmW⟩
      refine ⟨m, fun hist w hp ho hnd => hmS hist w ?_ ho hnd,
        fun π hst hc => hmW π (by
          have hst' : π.start = v := hst
          rw [hst']; exact hvU) hc⟩
      have h0 : (hist ++ [w])[0]'(by simp) = v := hp.1
      exact ⟨by rw [h0]; exact hvU, hp.2.1, hp.2.2⟩
    rcases hv with hv0 | hv1
    · cases σ with
      | zero => exact hsub hv0 hm₀
      | one =>
        exact absurd (playerWinsOn_of_memoryless (hsub hv0 hm₀))
          (fun h0 => not_both_playerWinsOn h0 hwin)
    · cases σ with
      | one => exact hsub hv1 hm₁
      | zero =>
        exact absurd (playerWinsOn_of_memoryless (hsub hv1 hm₁))
          (fun h1 => not_both_playerWinsOn hwin h1)
  · exact playerWinsOn_of_memoryless

/-- Every vertex in a bounded-priority parity game is won by either Player 0 or Player 1. -/
theorem parityGame_determined_vertex {V : Type*} (G : ParityGame V) {d : ℕ}
    (hbdd : ∀ v, G.priority v ≤ d) (v : V) :
    PlayerWinsOn G.toGame .zero {v} ∨ PlayerWinsOn G.toGame .one {v} := by
  obtain ⟨W₀, W₁, hunion, _, hm₀, hm₁⟩ := parityGame_positional_determinacy G hbdd
  have hv : v ∈ W₀ ∪ W₁ := by rw [hunion]; trivial
  have hsub : ∀ {τ U}, v ∈ U → PlayerWinsMemorylessOn G.toGame τ U →
      PlayerWinsOn G.toGame τ {v} := by
    rintro τ U hvU ⟨m, hmS, hmW⟩
    refine ⟨m.toStrategy, fun hist w hp ho hnd => hmS hist w ?_ ho hnd,
      fun π hst hc => hmW π (by
        have hst' : π.start = v := hst
        rw [hst']; exact hvU) hc⟩
    have h0 : (hist ++ [w])[0]'(by simp) = v := hp.1
    exact ⟨by rw [h0]; exact hvU, hp.2.1, hp.2.2⟩
  rcases hv with hv0 | hv1
  · exact Or.inl (hsub hv0 hm₀)
  · exact Or.inr (hsub hv1 hm₁)

end Papers.arxiv_1602_00912
