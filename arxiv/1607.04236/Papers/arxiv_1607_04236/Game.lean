module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1607_04236.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Picaria Plays, Strategies, Determinacy, and Bounded-Horizon Forcing

Infinite/continuing play trajectories, general history-dependent and positional strategies,
determinacy of open winning conditions on well-formed Picaria positions, safety-invariant and
bounded-horizon forcing combinators, and phase-two color-swap duality for game outcomes, formalized
for Urban Larsson and Israel Rocha, *Eternal Picaria* (`arXiv:1607.04236v1`).

## Main declarations
- **Plays and strategies**: `Papers.arxiv_1607_04236.IsValidPlayFrom`,
  `Papers.arxiv_1607_04236.WinsPlay`, `Papers.arxiv_1607_04236.IsDrawnPlay`,
  `Papers.arxiv_1607_04236.exists_repeat_of_isDrawnPlay`,
  `Papers.arxiv_1607_04236.PicariaStrategy`,
  `Papers.arxiv_1607_04236.PicariaPositionalStrategy`, `Papers.arxiv_1607_04236.jointPlay`,
  `Papers.arxiv_1607_04236.exists_periodic_of_positional_drawnPlay`.
- **Outcomes, determinacy, and combinators**: `Papers.arxiv_1607_04236.CanForceWin`,
  `Papers.arxiv_1607_04236.CanPreventWin`, `Papers.arxiv_1607_04236.IsDraw`,
  `Papers.arxiv_1607_04236.InductiveWin`,
  `Papers.arxiv_1607_04236.inductiveWin_iff_canForceWin`,
  `Papers.arxiv_1607_04236.canPreventWin_iff_not_canForceWin`,
  `Papers.arxiv_1607_04236.isDraw_iff_not_canForceWin`,
  `Papers.arxiv_1607_04236.CanPreventWin.of_invariant`,
  `Papers.arxiv_1607_04236.PicariaPosition.ForcesWithin`,
  `Papers.arxiv_1607_04236.CanPreventWin.of_forcesWithin`,
  `Papers.arxiv_1607_04236.CanForceWin.of_forcesWithin_false`,
  `Papers.arxiv_1607_04236.canForceWin_swapColors_iff`,
  `Papers.arxiv_1607_04236.canPreventWin_swapColors_iff`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 1 and Section 2: infinite/periodic drawn plays, general and
  positional optimal strategies, winning/drawing outcomes, and phase-two color-swap duality.
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Plays, Strategies, and Game-Theoretic Outcomes -/
/-- A play `π : ℕ → PicariaPosition` is valid from `s₀` if it starts at `s₀`, stutters once
terminal, and otherwise follows legal Picaria moves. -/
def IsValidPlayFrom (s₀ : PicariaPosition) (π : ℕ → PicariaPosition) : Prop :=
  π 0 = s₀ ∧ (∀ n, (π n).IsTerminal → π (n + 1) = π n) ∧
    (∀ n, ¬ (π n).IsTerminal → (π n).IsLegalMove (π (n + 1)))
/-- Player `p` wins the play `π` if some position along `π` is a winning position for `p`. -/
def WinsPlay (p : PicariaPlayer) (π : ℕ → PicariaPosition) : Prop := ∃ n, (π n).WinsPosition p
/-- A play `π` is drawn if neither player wins it. -/
def IsDrawnPlay (π : ℕ → PicariaPosition) : Prop := ¬ WinsPlay .X π ∧ ¬ WinsPlay .O π
/-- Every position along a valid play from a well-formed position is well-formed. -/
theorem IsValidPlayFrom.isWellFormed {s₀ : PicariaPosition} {π : ℕ → PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hπ : IsValidPlayFrom s₀ π) (n : ℕ) : (π n).IsWellFormed := by
  induction n with | zero => exact hπ.1 ▸ hs₀ | succ n ih =>
    by_cases ht : (π n).IsTerminal; · rw [hπ.2.1 n ht]; exact ih
    · exact ih.of_isLegalMove (hπ.2.2 n ht)
/-- Every position along a valid play from a sliding-phase position stays in the sliding phase. -/
theorem IsValidPlayFrom.isSlidingPhase {s₀ : PicariaPosition} {π : ℕ → PicariaPosition}
    (hs₀ : s₀.IsSlidingPhase) (hπ : IsValidPlayFrom s₀ π) (n : ℕ) : (π n).IsSlidingPhase := by
  induction n with | zero => exact hπ.1 ▸ hs₀ | succ n ih =>
    by_cases ht : (π n).IsTerminal; · rw [hπ.2.1 n ht]; exact ih
    · exact ih.of_isLegalMove (hπ.2.2 n ht)
/-- Once a valid play reaches a terminal position, it remains constant forever. -/
theorem IsValidPlayFrom.eq_of_isTerminal_le {s₀ : PicariaPosition} {π : ℕ → PicariaPosition}
    (hπ : IsValidPlayFrom s₀ π) {m n : ℕ} (hm : (π m).IsTerminal) (hmn : m ≤ n) :
    π n = π m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih (Nat.le_add_right m k)
    rw [← Nat.add_assoc, hπ.2.1 _ (hk ▸ hm), hk]
/-- On any valid play, at most one player can win. -/
theorem IsValidPlayFrom.not_winsPlay_X_and_O {s₀ : PicariaPosition} {π : ℕ → PicariaPosition}
    (hπ : IsValidPlayFrom s₀ π) : ¬ (WinsPlay .X π ∧ WinsPlay .O π) := by
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  rcases le_total m n with hmn | hnm
  · exact hm.not_winsPosition_opp ((hπ.eq_of_isTerminal_le hm.isTerminal hmn) ▸ hn)
  · exact hn.not_winsPosition_opp ((hπ.eq_of_isTerminal_le hn.isTerminal hnm) ▸ hm)
/-- A valid play from a well-formed position is drawn iff it never reaches a terminal position. -/
theorem isDrawnPlay_iff_forall_not_isTerminal {s₀ : PicariaPosition} {π : ℕ → PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hπ : IsValidPlayFrom s₀ π) :
    IsDrawnPlay π ↔ ∀ n, ¬ (π n).IsTerminal := by
  constructor
  · intro ⟨hX, hO⟩ n ht
    have hwin := (hπ.isWellFormed hs₀ n).winsPosition_of_isTerminal ht
    cases hturn : (π n).turn.opp <;> [exact hX ⟨n, hturn ▸ hwin⟩; exact hO ⟨n, hturn ▸ hwin⟩]
  · exact fun h ↦ ⟨fun ⟨n, hn⟩ ↦ h n hn.isTerminal, fun ⟨n, hn⟩ ↦ h n hn.isTerminal⟩
/-- Every drawn valid play from a well-formed position repeats a non-terminal position. -/
theorem exists_repeat_of_isDrawnPlay {s₀ : PicariaPosition} {π : ℕ → PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hπ : IsValidPlayFrom s₀ π) (hdraw : IsDrawnPlay π) :
    ∃ i j : ℕ, i < j ∧ ¬ (π i).IsTerminal ∧ π i = π j := by
  have hnt := (isDrawnPlay_iff_forall_not_isTerminal hs₀ hπ).mp hdraw
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite π
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hnt i, heq⟩
  · exact ⟨j, i, h, hnt j, heq.symm⟩
/-- General history-dependent strategy choosing a move from current position and past prefix. -/
abbrev PicariaStrategy : Type := PicariaPosition → List PicariaPosition → PicariaPosition
/-- Strategy `σ` is legal for player `p` on well-formed non-terminal `p`-turn positions. -/
def IsLegalStrategy (p : PicariaPlayer) (σ : PicariaStrategy) : Prop :=
  ∀ cur : PicariaPosition, ∀ past : List PicariaPosition,
    cur.IsWellFormed → ¬ cur.IsTerminal → cur.turn = p → cur.IsLegalMove (σ cur past)
/-- Play `π` follows strategy `σ` for player `p` at every non-terminal `p`-turn step. -/
def FollowsStrategy (p : PicariaPlayer) (σ : PicariaStrategy) (π : ℕ → PicariaPosition) : Prop :=
  ∀ n, ¬ (π n).IsTerminal → (π n).turn = p → π (n + 1) = σ (π n) ((List.range n).map π)
/-- History-independent (positional) strategy mapping each position to a successor position. -/
abbrev PicariaPositionalStrategy : Type := PicariaPosition → PicariaPosition
/-- Lift a positional strategy to a general history-dependent strategy. -/
def PicariaPositionalStrategy.toStrategy (σ : PicariaPositionalStrategy) : PicariaStrategy :=
  fun cur _ ↦ σ cur
/-- Positional strategy `σ` is legal for player `p` on well-formed non-terminal `p`-turns. -/
def IsLegalPositionalStrategy (p : PicariaPlayer) (σ : PicariaPositionalStrategy) : Prop :=
  ∀ cur : PicariaPosition, cur.IsWellFormed → ¬ cur.IsTerminal → cur.turn = p →
    cur.IsLegalMove (σ cur)
/-- Play `π` follows positional strategy `σ` for player `p`. -/
def FollowsPositionalStrategy (p : PicariaPlayer) (σ : PicariaPositionalStrategy)
    (π : ℕ → PicariaPosition) : Prop :=
  ∀ n, ¬ (π n).IsTerminal → (π n).turn = p → π (n + 1) = σ (π n)
@[simp]
theorem isLegalStrategy_toStrategy_iff {p : PicariaPlayer} {σ : PicariaPositionalStrategy} :
    IsLegalStrategy p σ.toStrategy ↔ IsLegalPositionalStrategy p σ := by
  rw [IsLegalStrategy, IsLegalPositionalStrategy]
  exact ⟨fun h cur hwf ht hturn ↦ h cur [] hwf ht hturn,
    fun h cur _ hwf ht hturn ↦ h cur hwf ht hturn⟩
@[simp]
theorem followsStrategy_toStrategy_iff {p : PicariaPlayer} {σ : PicariaPositionalStrategy}
    {π : ℕ → PicariaPosition} :
    FollowsStrategy p σ.toStrategy π ↔ FollowsPositionalStrategy p σ π := Iff.rfl
/-- State pair `(currentPosition, chronologicalPast)` used to step a joint play. -/
def jointState (s₀ : PicariaPosition) (σX σO : PicariaStrategy) :
    ℕ → PicariaPosition × List PicariaPosition
  | 0 => (s₀, [])
  | n + 1 =>
    let st := jointState s₀ σX σO n
    let next := if st.1.IsTerminal then st.1 else
      match st.1.turn with | .X => σX st.1 st.2 | .O => σO st.1 st.2
    (next, st.2 ++ [st.1])
/-- Chronological past history `[π 0, ..., π (n - 1)]` before step `n` of the joint play. -/
def jointHistory (s₀ : PicariaPosition) (σX σO : PicariaStrategy) (n : ℕ) :
    List PicariaPosition :=
  (jointState s₀ σX σO n).2
/-- Joint play generated by strategies `σX` (for `X`) and `σO` (for `O`) starting from `s₀`. -/
def jointPlay (s₀ : PicariaPosition) (σX σO : PicariaStrategy) (n : ℕ) : PicariaPosition :=
  (jointState s₀ σX σO n).1
/-- Joint play oriented from `p`'s perspective (`σ` plays for `p`, `τ` plays for `p.opp`). -/
def jointPlayFor (p : PicariaPlayer) (s₀ : PicariaPosition) (σ τ : PicariaStrategy) :
    ℕ → PicariaPosition :=
  if p = .X then jointPlay s₀ σ τ else jointPlay s₀ τ σ
@[simp] theorem jointPlay_zero (s₀ : PicariaPosition) (σX σO : PicariaStrategy) :
    jointPlay s₀ σX σO 0 = s₀ := rfl
/-- One-step recurrence for `jointPlay`. -/
theorem jointPlay_succ (s₀ : PicariaPosition) (σX σO : PicariaStrategy) (n : ℕ) :
    jointPlay s₀ σX σO (n + 1) =
      if (jointPlay s₀ σX σO n).IsTerminal then jointPlay s₀ σX σO n else
      match (jointPlay s₀ σX σO n).turn with
      | .X => σX (jointPlay s₀ σX σO n) (jointHistory s₀ σX σO n)
      | .O => σO (jointPlay s₀ σX σO n) (jointHistory s₀ σX σO n) := rfl
/-- `jointHistory` equals the mapped range prefix of `jointPlay`. -/
theorem jointHistory_eq_map_range (s₀ : PicariaPosition) (σX σO : PicariaStrategy) (n : ℕ) :
    jointHistory s₀ σX σO n = (List.range n).map (jointPlay s₀ σX σO) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jointHistory, jointState, List.range_succ, List.map_append, List.map_singleton]
    rw [← ih]; rfl
@[simp] theorem jointPlayFor_X (s₀ : PicariaPosition) (σ τ : PicariaStrategy) :
    jointPlayFor .X s₀ σ τ = jointPlay s₀ σ τ := rfl
@[simp] theorem jointPlayFor_O (s₀ : PicariaPosition) (σ τ : PicariaStrategy) :
    jointPlayFor .O s₀ σ τ = jointPlay s₀ τ σ := rfl
@[simp] theorem jointPlayFor_zero (p : PicariaPlayer) (s₀ : PicariaPosition)
    (σ τ : PicariaStrategy) : jointPlayFor p s₀ σ τ 0 = s₀ := by cases p <;> rfl
@[simp] theorem jointPlayFor_opp (p : PicariaPlayer) (s₀ : PicariaPosition)
    (σ τ : PicariaStrategy) : jointPlayFor p.opp s₀ τ σ = jointPlayFor p s₀ σ τ := by
  cases p <;> rfl
private lemma jointPlay_succ_of_isTerminal {s₀ : PicariaPosition} {σX σO : PicariaStrategy}
    {n : ℕ} (ht : (jointPlay s₀ σX σO n).IsTerminal) :
    jointPlay s₀ σX σO (n + 1) = jointPlay s₀ σX σO n := by
  rw [jointPlay_succ]; simp only [ht, ↓reduceIte]
private lemma jointPlay_succ_of_not_isTerminal {s₀ : PicariaPosition} {σX σO : PicariaStrategy}
    {n : ℕ} (ht : ¬ (jointPlay s₀ σX σO n).IsTerminal) :
    jointPlay s₀ σX σO (n + 1) = match (jointPlay s₀ σX σO n).turn with
      | .X => σX (jointPlay s₀ σX σO n) (jointHistory s₀ σX σO n)
      | .O => σO (jointPlay s₀ σX σO n) (jointHistory s₀ σX σO n) := by
  rw [jointPlay_succ]; simp only [ht, ↓reduceIte]
private lemma jointPlayFor_succ_of_isTerminal {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ τ : PicariaStrategy} {n : ℕ} (ht : (jointPlayFor p s₀ σ τ n).IsTerminal) :
    jointPlayFor p s₀ σ τ (n + 1) = jointPlayFor p s₀ σ τ n := by
  cases p <;> exact jointPlay_succ_of_isTerminal ht
private lemma jointPlayFor_eq_of_isTerminal {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ τ : PicariaStrategy} (ht : s₀.IsTerminal) (n : ℕ) : jointPlayFor p s₀ σ τ n = s₀ := by
  induction n with
  | zero => simp
  | succ n ih => exact (jointPlayFor_succ_of_isTerminal (by rw [ih]; exact ht)).trans ih
private lemma jointPlayFor_succ_self {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ τ : PicariaStrategy} {n : ℕ} (ht : ¬ (jointPlayFor p s₀ σ τ n).IsTerminal)
    (hturn : (jointPlayFor p s₀ σ τ n).turn = p) : jointPlayFor p s₀ σ τ (n + 1) =
      σ (jointPlayFor p s₀ σ τ n) ((List.range n).map (jointPlayFor p s₀ σ τ)) := by
  cases p <;> exact (jointPlay_succ_of_not_isTerminal ht).trans (by
    simp only [jointPlayFor_X, jointPlayFor_O] at hturn ⊢; rw [hturn, jointHistory_eq_map_range])
private lemma jointPlayFor_succ_opp {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ τ : PicariaStrategy} {n : ℕ} (ht : ¬ (jointPlayFor p s₀ σ τ n).IsTerminal)
    (hturn : (jointPlayFor p s₀ σ τ n).turn = p.opp) : jointPlayFor p s₀ σ τ (n + 1) =
      τ (jointPlayFor p s₀ σ τ n) ((List.range n).map (jointPlayFor p s₀ σ τ)) := by
  cases p <;> exact (jointPlay_succ_of_not_isTerminal ht).trans (by
    simp only [jointPlayFor_X, jointPlayFor_O] at hturn ⊢; rw [hturn, jointHistory_eq_map_range]
    rfl)
/-- When both strategies are legal and `s₀` is well-formed, `jointPlay` is a valid play. -/
theorem isValidPlayFrom_jointPlay {s₀ : PicariaPosition} {σX σO : PicariaStrategy}
    (hs₀ : s₀.IsWellFormed) (hX : IsLegalStrategy .X σX) (hO : IsLegalStrategy .O σO) :
    IsValidPlayFrom s₀ (jointPlay s₀ σX σO) := by
  have hwf : ∀ n, (jointPlay s₀ σX σO n).IsWellFormed := fun n ↦ by
    induction n with | zero => exact hs₀ | succ n ih =>
      by_cases ht : (jointPlay s₀ σX σO n).IsTerminal
      · rw [jointPlay_succ_of_isTerminal ht]; exact ih
      · rw [jointPlay_succ_of_not_isTerminal ht]
        cases hturn : (jointPlay s₀ σX σO n).turn <;>
          exact ih.of_isLegalMove (by first | exact hX _ _ ih ht hturn | exact hO _ _ ih ht hturn)
  refine ⟨rfl, fun n ht ↦ jointPlay_succ_of_isTerminal ht, fun n ht ↦ ?_⟩
  rw [jointPlay_succ_of_not_isTerminal ht]
  cases hturn : (jointPlay s₀ σX σO n).turn <;>
    [exact hX _ _ (hwf n) ht hturn; exact hO _ _ (hwf n) ht hturn]
/-- `jointPlay` follows `σX` on `X`'s non-terminal turns. -/
theorem followsStrategy_X_jointPlay (s₀ : PicariaPosition) (σX σO : PicariaStrategy) :
    FollowsStrategy .X σX (jointPlay s₀ σX σO) := fun n ht hturn ↦ by
  rw [jointPlay_succ_of_not_isTerminal ht, hturn, jointHistory_eq_map_range]
/-- `jointPlay` follows `σO` on `O`'s non-terminal turns. -/
theorem followsStrategy_O_jointPlay (s₀ : PicariaPosition) (σX σO : PicariaStrategy) :
    FollowsStrategy .O σO (jointPlay s₀ σX σO) := fun n ht hturn ↦ by
  rw [jointPlay_succ_of_not_isTerminal ht, hturn, jointHistory_eq_map_range]
/-- Any drawn play generated by positional strategies is eventually periodic. -/
theorem exists_periodic_of_positional_drawnPlay {s₀ : PicariaPosition}
    {σX σO : PicariaPositionalStrategy} (hs₀ : s₀.IsWellFormed)
    (hX : IsLegalPositionalStrategy .X σX) (hO : IsLegalPositionalStrategy .O σO)
    (hdraw : IsDrawnPlay (jointPlay s₀ σX.toStrategy σO.toStrategy)) :
    ∃ n₀ period : ℕ, 0 < period ∧ ∀ n ≥ n₀,
      jointPlay s₀ σX.toStrategy σO.toStrategy (n + period) =
        jointPlay s₀ σX.toStrategy σO.toStrategy n := by
  have hvalid := isValidPlayFrom_jointPlay hs₀
    (isLegalStrategy_toStrategy_iff.mpr hX) (isLegalStrategy_toStrategy_iff.mpr hO)
  obtain ⟨i, j, hij, _, heq⟩ := exists_repeat_of_isDrawnPlay hs₀ hvalid hdraw
  have hshift : ∀ k : ℕ, jointPlay s₀ σX.toStrategy σO.toStrategy (i + k) =
      jointPlay s₀ σX.toStrategy σO.toStrategy (j + k) := fun k ↦ by
    induction k with
    | zero => simpa using heq
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, jointPlay_succ, jointPlay_succ, ih]; rfl
  refine ⟨i, j - i, Nat.sub_pos_of_lt hij, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show i + k + (j - i) = j + k by omega]; exact (hshift k).symm
/-- Player `p` can force a win from `s₀` if `p` has a legal strategy winning against every
legal opponent strategy. -/
def CanForceWin (p : PicariaPlayer) (s₀ : PicariaPosition) : Prop :=
  ∃ σ : PicariaStrategy, IsLegalStrategy p σ ∧
    ∀ τ : PicariaStrategy, IsLegalStrategy p.opp τ → WinsPlay p (jointPlayFor p s₀ σ τ)
/-- Player `q` can prevent `q.opp` from winning from `s₀` if `q` has a legal strategy against
which no legal opponent strategy wins. -/
def CanPreventWin (q : PicariaPlayer) (s₀ : PicariaPosition) : Prop :=
  ∃ σ : PicariaStrategy, IsLegalStrategy q σ ∧
    ∀ τ : PicariaStrategy, IsLegalStrategy q.opp τ → ¬ WinsPlay q.opp (jointPlayFor q s₀ σ τ)
/-- Position `s₀` is a draw if both players can prevent the opponent from winning. -/
def IsDraw (s₀ : PicariaPosition) : Prop := CanPreventWin .X s₀ ∧ CanPreventWin .O s₀
private noncomputable def fallbackMove (cur : PicariaPosition) : PicariaPosition := by
  classical
  exact if h : cur.IsWellFormed ∧ ¬ cur.IsTerminal then
    Classical.choose (h.1.exists_isLegalMove h.2) else cur
private lemma fallbackMove_isLegal {cur : PicariaPosition} (hwf : cur.IsWellFormed)
    (ht : ¬ cur.IsTerminal) : cur.IsLegalMove (fallbackMove cur) := by
  classical
  dsimp only [fallbackMove]; split_ifs with h
  · exact Classical.choose_spec (h.1.exists_isLegalMove h.2)
  · exact (h ⟨hwf, ht⟩).elim
/-- Every player has a legal strategy (obtained from `IsWellFormed.exists_isLegalMove`). -/
theorem exists_isLegalStrategy (p : PicariaPlayer) :
    ∃ σ : PicariaStrategy, IsLegalStrategy p σ := by
  refine ⟨fun cur _ ↦ fallbackMove cur, ?_⟩
  rw [IsLegalStrategy]; exact fun _ _ hwf ht _ ↦ fallbackMove_isLegal hwf ht
/-- If `q` can prevent `q.opp` from winning, then `q.opp` cannot force a win. -/
theorem CanPreventWin.not_canForceWin {q : PicariaPlayer} {s₀ : PicariaPosition}
    (hprev : CanPreventWin q s₀) : ¬ CanForceWin q.opp s₀ := by
  rintro ⟨τ, hτ, hwin⟩
  rcases hprev with ⟨σ, hσ, hnot⟩
  have hw := hwin σ (by simpa using hσ)
  rw [jointPlayFor_opp] at hw; exact hnot τ hτ hw
/-- Closed safety-invariant principle for `CanPreventWin` via a positional strategy. -/
theorem CanPreventWin.of_invariant {q : PicariaPlayer} {s₀ : PicariaPosition}
    (I : PicariaPosition → Prop) (hI₀ : I s₀)
    (hI_wf : ∀ pos, I pos → pos.IsWellFormed ∧ ¬ pos.board.HasWin q.opp)
    (hI_self : ∀ pos, I pos → ¬ pos.IsTerminal → pos.turn = q →
      ∃ pos' ∈ pos.legalMoves, pos'.WinsPosition q ∨ I pos')
    (hI_opp : ∀ pos, I pos → ¬ pos.IsTerminal → pos.turn = q.opp →
      ∀ pos' ∈ pos.legalMoves, I pos') : CanPreventWin q s₀ := by
  classical
  let σ : PicariaPositionalStrategy := fun cur ↦
    if h : I cur ∧ ¬ cur.IsTerminal ∧ cur.turn = q then
      Classical.choose (hI_self cur h.1 h.2.1 h.2.2) else fallbackMove cur
  have hσ : IsLegalStrategy q σ.toStrategy := by
    rw [isLegalStrategy_toStrategy_iff, IsLegalPositionalStrategy]
    intro cur hwf ht hturn; dsimp only [σ]; split_ifs with h
    · exact PicariaPosition.mem_legalMoves_iff.mp
        (Classical.choose_spec (hI_self _ h.1 h.2.1 h.2.2)).1
    · exact fallbackMove_isLegal hwf ht
  refine ⟨σ.toStrategy, hσ, fun τ hτ ⟨n, hwin⟩ ↦ ?_⟩
  have hinv : ∀ m, (jointPlayFor q s₀ σ.toStrategy τ m).WinsPosition q ∨
      I (jointPlayFor q s₀ σ.toStrategy τ m) := fun m ↦ by
    induction m with
    | zero => exact Or.inr (by simp [hI₀])
    | succ m ih =>
      rcases ih with hwon | hI
      · rw [jointPlayFor_succ_of_isTerminal hwon.isTerminal]; exact Or.inl hwon
      · by_cases ht : (jointPlayFor q s₀ σ.toStrategy τ m).IsTerminal
        · rw [jointPlayFor_succ_of_isTerminal ht]; exact Or.inr hI
        · have hwf := (hI_wf _ hI).1
          by_cases hturn : (jointPlayFor q s₀ σ.toStrategy τ m).turn = q
          · rw [jointPlayFor_succ_self ht hturn]
            dsimp only [PicariaPositionalStrategy.toStrategy, σ]; split_ifs with h
            · exact (Classical.choose_spec (hI_self _ h.1 h.2.1 h.2.2)).2
            · exact (h ⟨hI, ht, hturn⟩).elim
          · have hturn' : (jointPlayFor q s₀ σ.toStrategy τ m).turn = q.opp := by
              cases q <;> cases h : (jointPlayFor _ s₀ σ.toStrategy τ m).turn <;> simp_all
            rw [jointPlayFor_succ_opp ht hturn']
            exact Or.inr (hI_opp _ hI ht hturn' _
              (PicariaPosition.mem_legalMoves_iff.mpr (hτ _ _ hwf ht hturn')))
  rcases hinv n with hwon | hI
  · exact hwon.not_winsPosition_opp (by simpa using hwin)
  · exact (hI_wf _ hI).2 hwin.1

/-! ### Inductive Determinacy, Combinators, Bounded Search, and Phase-2 Duality -/
/-- Inductive characterization of positions from which player `p` can force a win. -/
inductive InductiveWin (p : PicariaPlayer) : PicariaPosition → Prop
  | won {pos : PicariaPosition} : pos.WinsPosition p → InductiveWin p pos
  | self {pos pos' : PicariaPosition} :
      ¬ pos.IsTerminal → pos.turn = p → pos.IsLegalMove pos' →
      InductiveWin p pos' → InductiveWin p pos
  | opp {pos : PicariaPosition} :
      ¬ pos.IsTerminal → pos.turn = p.opp →
      (∀ pos', pos.IsLegalMove pos' → InductiveWin p pos') → InductiveWin p pos
private def WinIn (p : PicariaPlayer) : ℕ → PicariaPosition → Prop
  | 0, pos => pos.WinsPosition p
  | k + 1, pos => pos.WinsPosition p ∨ (¬ pos.IsTerminal ∧
      ((pos.turn = p ∧ ∃ pos', pos.IsLegalMove pos' ∧ WinIn p k pos') ∨
       (pos.turn = p.opp ∧ ∀ pos', pos.IsLegalMove pos' → WinIn p k pos')))
private lemma winIn_le {p : PicariaPlayer} {a b : ℕ} (hab : a ≤ b) {pos : PicariaPosition}
    (h : WinIn p a pos) : WinIn p b pos := by
  have hmono : ∀ {k : ℕ} {x : PicariaPosition}, WinIn p k x → WinIn p (k + 1) x := fun {k} ↦ by
    induction k with
    | zero => exact fun hw ↦ Or.inl hw
    | succ k ih =>
      intro x hx; rcases hx with hw | ⟨ht, (⟨hturn, pos', hm, hk⟩ | ⟨hturn, hall⟩)⟩
      · exact Or.inl hw
      · exact Or.inr ⟨ht, Or.inl ⟨hturn, pos', hm, ih hk⟩⟩
      · exact Or.inr ⟨ht, Or.inr ⟨hturn, fun pos' hm ↦ ih (hall pos' hm)⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with | zero => exact h | succ d ih => exact hmono (ih (Nat.le_add_right a d))
private noncomputable def winRank (p : PicariaPlayer) (pos : PicariaPosition) : ℕ := by
  classical exact if h : ∃ k, WinIn p k pos then Nat.find h else 0
private lemma winRank_spec {p : PicariaPlayer} {pos : PicariaPosition}
    (h : ∃ k, WinIn p k pos) : WinIn p (winRank p pos) pos := by
  classical dsimp only [winRank]; simp only [h, ↓reduceDIte]; exact Nat.find_spec h
private lemma winRank_le {p : PicariaPlayer} {pos : PicariaPosition} {k : ℕ}
    (hk : WinIn p k pos) : winRank p pos ≤ k := by
  classical
  have hex : ∃ n, WinIn p n pos := ⟨k, hk⟩
  dsimp only [winRank]; simp only [hex, ↓reduceDIte]; exact Nat.find_min' hex hk
private lemma inductiveWin_iff_exists_winIn (p : PicariaPlayer) (pos : PicariaPosition) :
    InductiveWin p pos ↔ ∃ k, WinIn p k pos := by
  constructor
  · intro h; induction h with
    | won hw => exact ⟨0, hw⟩
    | self ht hturn hm _ ih =>
      rcases ih with ⟨k, hk⟩; exact ⟨k + 1, Or.inr ⟨ht, Or.inl ⟨hturn, _, hm, hk⟩⟩⟩
    | @opp x ht hturn _ ih =>
      refine ⟨x.legalMoves.sup (winRank p) + 1, Or.inr ⟨ht, Or.inr ⟨hturn, fun pos' hm ↦ ?_⟩⟩⟩
      exact winIn_le (Finset.le_sup (PicariaPosition.mem_legalMoves_iff.mpr hm))
        (winRank_spec (ih pos' hm))
  · rintro ⟨k, hk⟩; induction k generalizing pos with
    | zero => exact .won hk
    | succ k ih =>
      rcases hk with hw | ⟨ht, (⟨hturn, pos', hm, h'⟩ | ⟨hturn, hall⟩)⟩ <;>
        [exact .won hw; exact .self ht hturn hm (ih _ h');
         exact .opp ht hturn fun p' h ↦ ih _ (hall p' h)]
private lemma inductiveWin_imp_canForceWin {p : PicariaPlayer} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hind : InductiveWin p s₀) : CanForceWin p s₀ := by
  classical
  have hstep : ∀ {pos}, InductiveWin p pos → ¬ pos.IsTerminal → pos.turn = p →
      ∃ pos', pos.IsLegalMove pos' ∧ InductiveWin p pos' ∧ winRank p pos' < winRank p pos := by
    intro pos h ht hturn
    have hwin := winRank_spec ((inductiveWin_iff_exists_winIn p pos).mp h)
    cases hr : winRank p pos with
    | zero => rw [hr] at hwin; exact (ht hwin.isTerminal).elim
    | succ k =>
      rw [hr] at hwin; rcases hwin with hw | ⟨_, (⟨_, pos', hm, hk⟩ | ⟨hturn', _⟩)⟩
      · exact (ht hw.isTerminal).elim
      · exact ⟨pos', hm, (inductiveWin_iff_exists_winIn p pos').mpr ⟨k, hk⟩,
          Nat.lt_succ_of_le (winRank_le hk)⟩
      · rw [hturn] at hturn'; exact ((PicariaPlayer.opp_ne_self p).symm hturn').elim
  let σ : PicariaPositionalStrategy := fun cur ↦
    if h : InductiveWin p cur ∧ ¬ cur.IsTerminal ∧ cur.turn = p then
      Classical.choose (hstep h.1 h.2.1 h.2.2) else fallbackMove cur
  have hσ : IsLegalStrategy p σ.toStrategy := by
    rw [isLegalStrategy_toStrategy_iff, IsLegalPositionalStrategy]
    intro cur hwf ht hturn; dsimp only [σ]; split_ifs with h
    · exact (Classical.choose_spec (hstep h.1 h.2.1 h.2.2)).1
    · exact fallbackMove_isLegal hwf ht
  refine ⟨σ.toStrategy, hσ, fun τ hτ ↦ ?_⟩
  have hvalid : IsValidPlayFrom s₀ (jointPlayFor p s₀ σ.toStrategy τ) := by
    cases p <;>
      [exact isValidPlayFrom_jointPlay hs₀ hσ hτ; exact isValidPlayFrom_jointPlay hs₀ hτ hσ]
  have hreach : ∀ k pos, WinIn p k pos → ∀ n, jointPlayFor p s₀ σ.toStrategy τ n = pos →
      ∃ m, (jointPlayFor p s₀ σ.toStrategy τ m).WinsPosition p := fun k ↦ by
    induction k with
    | zero => intro pos hw n hn; exact ⟨n, hn ▸ hw⟩
    | succ k ih =>
      intro pos hwin n hn; have hwin_cp : WinIn p (k + 1) pos := hwin
      rcases hwin with hw | ⟨ht, (⟨hturn, _, _, _⟩ | ⟨hturn, hall⟩)⟩
      · exact ⟨n, hn ▸ hw⟩
      · have hind_pos := (inductiveWin_iff_exists_winIn p pos).mpr ⟨k + 1, hwin_cp⟩
        have hstep_n := jointPlayFor_succ_self (σ := σ.toStrategy) (τ := τ) (hn ▸ ht) (hn ▸ hturn)
        rw [hn] at hstep_n
        have hσ_eq : σ pos = Classical.choose (hstep hind_pos ht hturn) := by
          dsimp only [σ]; split_ifs with h
          · rfl
          · exact (h ⟨hind_pos, ht, hturn⟩).elim
        have hspec := Classical.choose_spec (hstep hind_pos ht hturn)
        have hlt_k : winRank p (σ pos) ≤ k := by
          rw [hσ_eq]; exact Nat.le_of_lt_succ (lt_of_lt_of_le hspec.2.2 (winRank_le hwin_cp))
        exact ih _ (winIn_le hlt_k (winRank_spec
          ((inductiveWin_iff_exists_winIn p _).mp (hσ_eq ▸ hspec.2.1)))) (n + 1) hstep_n
      · exact ih _ (hall _ (hn ▸ hvalid.2.2 n (hn ▸ ht))) (n + 1) rfl
  exact hreach (winRank p s₀) s₀ (winRank_spec ((inductiveWin_iff_exists_winIn p s₀).mp hind))
    0 (by simp)
private theorem not_inductiveWin_imp_canPreventWin {p : PicariaPlayer} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hnot : ¬ InductiveWin p s₀) : CanPreventWin p.opp s₀ := by
  refine CanPreventWin.of_invariant (fun pos ↦ pos.IsWellFormed ∧ ¬ InductiveWin p pos)
    ⟨hs₀, hnot⟩ ?_ ?_ ?_
  · intro pos ⟨hwf, hni⟩; refine ⟨hwf, fun hwin ↦ ?_⟩
    rw [PicariaPlayer.opp_opp] at hwin
    have hnot_turn : ¬ pos.board.HasWin pos.turn := hwf.1
    cases hturn : pos.turn <;> cases hp : p
    · exact hnot_turn (by simpa [hturn, hp] using hwin)
    · exact hni (.won ⟨by simpa [hp] using hwin, by simpa [hp, hturn] using hnot_turn⟩)
    · exact hni (.won ⟨by simpa [hp] using hwin, by simpa [hp, hturn] using hnot_turn⟩)
    · exact hnot_turn (by simpa [hturn, hp] using hwin)
  · intro pos ⟨hwf, hni⟩ ht hturn
    by_contra hnone; apply hni; refine .opp ht hturn fun pos' hm ↦ by_contra fun hni' ↦ ?_
    exact hnone ⟨pos', PicariaPosition.mem_legalMoves_iff.mpr hm,
      Or.inr ⟨hwf.of_isLegalMove hm, hni'⟩⟩
  · intro pos ⟨hwf, hni⟩ ht hturn pos' hmem
    have hm := PicariaPosition.mem_legalMoves_iff.mp hmem
    exact ⟨hwf.of_isLegalMove hm, fun hind' ↦ hni (.self ht (by simpa using hturn) hm hind')⟩
/-- On well-formed positions, `InductiveWin p s₀` is equivalent to `CanForceWin p s₀`. -/
theorem inductiveWin_iff_canForceWin {p : PicariaPlayer} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) : InductiveWin p s₀ ↔ CanForceWin p s₀ := by
  refine ⟨inductiveWin_imp_canForceWin hs₀, fun hcfw ↦ ?_⟩
  by_contra hnot; exact (not_inductiveWin_imp_canPreventWin hs₀ hnot).not_canForceWin
    (by simpa using hcfw)
/-- Determinacy on well-formed positions: `p.opp` can prevent `p` from winning iff `p` cannot
force a win. -/
theorem canPreventWin_iff_not_canForceWin {p : PicariaPlayer} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) : CanPreventWin p.opp s₀ ↔ ¬ CanForceWin p s₀ :=
  ⟨fun hp hc ↦ hp.not_canForceWin (by simpa using hc), fun hnot ↦
    not_inductiveWin_imp_canPreventWin hs₀ (fun h ↦ hnot ((inductiveWin_iff_canForceWin hs₀).mp h))⟩
/-- A well-formed position is a draw iff neither player can force a win. -/
theorem isDraw_iff_not_canForceWin {s₀ : PicariaPosition} (hs₀ : s₀.IsWellFormed) :
    IsDraw s₀ ↔ ¬ CanForceWin .X s₀ ∧ ¬ CanForceWin .O s₀ := by
  rw [IsDraw, ← canPreventWin_iff_not_canForceWin (p := .O) hs₀,
    ← canPreventWin_iff_not_canForceWin (p := .X) hs₀]; exact and_comm
/-- Immediate win for `p` implies `CanForceWin p`. -/
theorem CanForceWin.of_winsPosition {p : PicariaPlayer} {pos : PicariaPosition}
    (hw : pos.WinsPosition p) : CanForceWin p pos := by
  obtain ⟨σ, hσ⟩ := exists_isLegalStrategy p; exact ⟨σ, hσ, fun τ _ ↦ ⟨0, by simpa using hw⟩⟩
/-- Existential step combinator for `CanForceWin` on `p`'s turn. -/
theorem CanForceWin.step_self {p : PicariaPlayer} {pos pos' : PicariaPosition}
    (hwf : pos.IsWellFormed) (ht : ¬ pos.IsTerminal) (hturn : pos.turn = p)
    (hm : pos.IsLegalMove pos') (hcfw : CanForceWin p pos') : CanForceWin p pos := by
  rw [← inductiveWin_iff_canForceWin hwf]
  exact .self ht hturn hm ((inductiveWin_iff_canForceWin (hwf.of_isLegalMove hm)).mpr hcfw)
/-- Universal step combinator for `CanForceWin` on `p.opp`'s turn. -/
theorem CanForceWin.step_opp {p : PicariaPlayer} {pos : PicariaPosition}
    (hwf : pos.IsWellFormed) (ht : ¬ pos.IsTerminal) (hturn : pos.turn = p.opp)
    (hall : ∀ pos', pos.IsLegalMove pos' → CanForceWin p pos') : CanForceWin p pos := by
  rw [← inductiveWin_iff_canForceWin hwf]
  exact .opp ht hturn fun pos' hm ↦
    (inductiveWin_iff_canForceWin (hwf.of_isLegalMove hm)).mpr (hall pos' hm)
/-- Immediate win for `q` implies `CanPreventWin q`. -/
theorem CanPreventWin.of_winsPosition {q : PicariaPlayer} {pos : PicariaPosition}
    (hw : pos.WinsPosition q) : CanPreventWin q pos := by
  obtain ⟨σ, hσ⟩ := exists_isLegalStrategy q; refine ⟨σ, hσ, fun τ _ ⟨n, hwin⟩ ↦ ?_⟩
  rw [jointPlayFor_eq_of_isTerminal hw.isTerminal n] at hwin; exact hw.not_winsPosition_opp hwin
/-- Existential step combinator for `CanPreventWin` on `q`'s turn. -/
theorem CanPreventWin.step_self {q : PicariaPlayer} {pos pos' : PicariaPosition}
    (hwf : pos.IsWellFormed) (ht : ¬ pos.IsTerminal) (hturn : pos.turn = q)
    (hm : pos.IsLegalMove pos') (hcpw : CanPreventWin q pos') : CanPreventWin q pos := by
  have hq : CanPreventWin q.opp.opp pos ↔ ¬ CanForceWin q.opp pos :=
    canPreventWin_iff_not_canForceWin hwf
  rw [PicariaPlayer.opp_opp] at hq; rw [hq]; intro hcfw
  cases (inductiveWin_iff_canForceWin hwf).mpr hcfw with
  | won hw => exact ht hw.isTerminal
  | self _ hturn' _ _ => rw [hturn] at hturn'; exact (PicariaPlayer.opp_ne_self q).symm hturn'
  | opp _ _ hall =>
    exact hcpw.not_canForceWin ((inductiveWin_iff_canForceWin (hwf.of_isLegalMove hm)).mp
      (hall pos' hm))
/-- Universal step combinator for `CanPreventWin` on `q.opp`'s turn. -/
theorem CanPreventWin.step_opp {q : PicariaPlayer} {pos : PicariaPosition}
    (hwf : pos.IsWellFormed) (ht : ¬ pos.IsTerminal) (hturn : pos.turn = q.opp)
    (hall : ∀ pos', pos.IsLegalMove pos' → CanPreventWin q pos') : CanPreventWin q pos := by
  have hq : CanPreventWin q.opp.opp pos ↔ ¬ CanForceWin q.opp pos :=
    canPreventWin_iff_not_canForceWin hwf
  rw [PicariaPlayer.opp_opp] at hq; rw [hq]; intro hcfw
  cases (inductiveWin_iff_canForceWin hwf).mpr hcfw with
  | won hw => exact ht hw.isTerminal
  | self _ _ hm hind' =>
    exact (hall _ hm).not_canForceWin
      ((inductiveWin_iff_canForceWin (hwf.of_isLegalMove hm)).mp hind')
  | opp _ hturn' _ => rw [hturn] at hturn'; exact (PicariaPlayer.opp_ne_self q.opp).symm hturn'

namespace PicariaPosition
/-- Bounded-horizon computable minimax predicate: `q` forces either a win before ply `k` or a
non-terminal position satisfying `P` at ply `k`. -/
def ForcesWithin (q : PicariaPlayer) (P : PicariaPosition → Prop) [DecidablePred P] :
    ℕ → PicariaPosition → Bool
  | 0, pos => if fastHasWin pos.board .X || fastHasWin pos.board .O then
      fastHasWin pos.board q && !fastHasWin pos.board q.opp else decide (P pos)
  | k + 1, pos => if fastHasWin pos.board .X || fastHasWin pos.board .O then
      fastHasWin pos.board q && !fastHasWin pos.board q.opp
    else if pos.turn == q then (fastMoves pos).any (fun pos' ↦ ForcesWithin q P k pos')
    else (fastMoves pos).all (fun pos' ↦ ForcesWithin q P k pos')
end PicariaPosition

/-- If `ForcesWithin q P k s₀ = true` and `P` implies `CanPreventWin q` on well-formed
non-terminal positions, then `CanPreventWin q s₀`. -/
theorem CanPreventWin.of_forcesWithin {q : PicariaPlayer} {P : PicariaPosition → Prop}
    [DecidablePred P] {k : ℕ} {s₀ : PicariaPosition} (hs₀ : s₀.IsWellFormed)
    (hfw : s₀.ForcesWithin q P k = true)
    (hP : ∀ pos, pos.IsWellFormed → ¬ pos.IsTerminal → P pos → CanPreventWin q pos) :
    CanPreventWin q s₀ := by
  induction k generalizing s₀ with
  | zero =>
    unfold PicariaPosition.ForcesWithin at hfw; split_ifs at hfw with ht
    · exact CanPreventWin.of_winsPosition ((fastWinsPosition_iff s₀ q).mp hfw)
    · exact hP s₀ hs₀ ((fastIsTerminal_iff s₀).not.mp ht) (decide_eq_true_eq.mp hfw)
  | succ k ih =>
    unfold PicariaPosition.ForcesWithin at hfw
    by_cases ht : (fastHasWin s₀.board .X || fastHasWin s₀.board .O) = true
    · simp only [ht, ↓reduceIte] at hfw
      exact CanPreventWin.of_winsPosition ((fastWinsPosition_iff s₀ q).mp hfw)
    · by_cases hturn : s₀.turn = q
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hturn] at hfw
        rcases List.any_eq_true.mp hfw with ⟨pos', hmem, hfw'⟩
        have hm := mem_fastMoves_iff.mp hmem
        exact CanPreventWin.step_self hs₀ ((fastIsTerminal_iff s₀).not.mp ht) hturn hm
          (ih (hs₀.of_isLegalMove hm) hfw')
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hturn] at hfw
        have hturn' : s₀.turn = q.opp := by cases q <;> cases h : s₀.turn <;> simp_all
        exact CanPreventWin.step_opp hs₀ ((fastIsTerminal_iff s₀).not.mp ht) hturn' fun pos' hm ↦
          ih (hs₀.of_isLegalMove hm) (List.all_eq_true.mp hfw pos' (mem_fastMoves_iff.mpr hm))

/-- If `ForcesWithin q P k s₀ = false` and `P` holds on all well-formed non-terminal positions,
then `q.opp` can force a win from `s₀`. -/
theorem CanForceWin.of_forcesWithin_false {q : PicariaPlayer} {P : PicariaPosition → Prop}
    [DecidablePred P] {k : ℕ} {s₀ : PicariaPosition} (hs₀ : s₀.IsWellFormed)
    (hfw : s₀.ForcesWithin q P k = false)
    (hP : ∀ pos, pos.IsWellFormed → ¬ pos.IsTerminal → P pos) : CanForceWin q.opp s₀ := by
  have hterm_win : ∀ {x : PicariaPosition}, x.IsWellFormed →
      (fastHasWin x.board .X || fastHasWin x.board .O) = true →
      (fastHasWin x.board q && !fastHasWin x.board q.opp) = false → CanForceWin q.opp x := by
    intro x hwf ht hdec
    have hw := hwf.winsPosition_of_isTerminal ((fastIsTerminal_iff x).mp ht)
    have hnw : ¬ x.WinsPosition q := fun h ↦
      Bool.false_ne_true (hdec ▸ (fastWinsPosition_iff x q).mpr h)
    have heq : x.turn.opp = q.opp := by
      have : x.turn.opp ≠ q := fun h ↦ hnw (h ▸ hw); cases q <;> cases h : x.turn <;> simp_all
    exact CanForceWin.of_winsPosition (heq ▸ hw)
  induction k generalizing s₀ with
  | zero =>
    unfold PicariaPosition.ForcesWithin at hfw; split_ifs at hfw with ht
    · exact hterm_win hs₀ ht hfw
    · exact ((decide_eq_false_iff_not.mp hfw) (hP s₀ hs₀ ((fastIsTerminal_iff s₀).not.mp ht))).elim
  | succ k ih =>
    unfold PicariaPosition.ForcesWithin at hfw
    by_cases ht : (fastHasWin s₀.board .X || fastHasWin s₀.board .O) = true
    · simp only [ht, ↓reduceIte] at hfw; exact hterm_win hs₀ ht hfw
    · by_cases hturn : s₀.turn = q
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hturn] at hfw
        have hall : ∀ pos' ∈ fastMoves s₀, pos'.ForcesWithin q P k = false := fun pos' hm ↦ by
          by_contra h
          rw [List.any_eq_true.mpr ⟨pos', hm, Bool.eq_true_of_not_eq_false h⟩] at hfw; cases hfw
        exact CanForceWin.step_opp hs₀ ((fastIsTerminal_iff s₀).not.mp ht)
          (by simpa using hturn) fun pos' hm ↦
            ih (hs₀.of_isLegalMove hm) (hall pos' (mem_fastMoves_iff.mpr hm))
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hturn] at hfw
        have hfalse : ∃ pos' ∈ fastMoves s₀, pos'.ForcesWithin q P k = false := by
          by_contra hnone
          rw [List.all_eq_true.mpr fun p hm ↦
            Bool.eq_true_of_not_eq_false fun hf ↦ hnone ⟨p, hm, hf⟩] at hfw; cases hfw
        rcases hfalse with ⟨pos', hmem, hfw'⟩; have hm := mem_fastMoves_iff.mp hmem
        have hturn' : s₀.turn = q.opp := by cases q <;> cases h : s₀.turn <;> simp_all
        exact CanForceWin.step_self hs₀ ((fastIsTerminal_iff s₀).not.mp ht) hturn' hm
          (ih (hs₀.of_isLegalMove hm) hfw')

private lemma inductiveWin_swapColors_mp {pos : PicariaPosition} (hs : pos.IsSlidingPhase)
    {p : PicariaPlayer} (h : InductiveWin p pos) : InductiveWin p.opp pos.swapColors := by
  induction h with
  | won hw => exact .won ((PicariaPosition.winsPosition_swapColors _ _).mpr hw)
  | self ht hturn hm _ ih =>
    refine .self ((PicariaPosition.isTerminal_swapColors _).not.mpr ht)
      (by simp [hturn])
      ((PicariaPosition.isLegalMove_swapColors_iff hs).mpr hm) (ih (hs.of_isLegalMove hm))
  | @opp x ht hturn _ ih =>
    refine .opp ((PicariaPosition.isTerminal_swapColors _).not.mpr ht)
      (by simp [hturn]) fun pos'' hm'' ↦ ?_
    have hm : x.IsLegalMove pos''.swapColors := by
      rw [← PicariaPosition.isLegalMove_swapColors_iff hs, PicariaPosition.swapColors_swapColors]
      exact hm''
    simpa using ih pos''.swapColors hm (hs.of_isLegalMove hm)
/-- On sliding-phase positions, color swapping flips `CanForceWin`. -/
theorem canForceWin_swapColors_iff {pos : PicariaPosition} (hs : pos.IsSlidingPhase)
    {p : PicariaPlayer} : CanForceWin p.opp pos.swapColors ↔ CanForceWin p pos := by
  by_cases ht : pos.IsTerminal
  · have ht' : pos.swapColors.IsTerminal := (PicariaPosition.isTerminal_swapColors pos).mpr ht
    constructor <;> rintro ⟨_, _, hwin⟩
    · obtain ⟨τ₀, hτ₀⟩ := exists_isLegalStrategy p.opp.opp; rcases hwin τ₀ hτ₀ with ⟨n, hn⟩
      rw [jointPlayFor_eq_of_isTerminal ht' n, PicariaPosition.winsPosition_swapColors] at hn
      exact CanForceWin.of_winsPosition hn
    · obtain ⟨τ₀, hτ₀⟩ := exists_isLegalStrategy p.opp; rcases hwin τ₀ hτ₀ with ⟨n, hn⟩
      rw [jointPlayFor_eq_of_isTerminal ht n, ← PicariaPosition.winsPosition_swapColors] at hn
      exact CanForceWin.of_winsPosition hn
  · have hwf := isWellFormed_of_isSlidingPhase hs ht
    rw [← inductiveWin_iff_canForceWin hwf,
      ← inductiveWin_iff_canForceWin ((PicariaPosition.isWellFormed_swapColors_iff hs).mpr hwf)]
    refine ⟨fun h ↦ ?_, inductiveWin_swapColors_mp hs⟩
    simpa using inductiveWin_swapColors_mp
      ((PicariaPosition.isSlidingPhase_swapColors pos).mpr hs) h
/-- On sliding-phase positions, color swapping flips `CanPreventWin`. -/
theorem canPreventWin_swapColors_iff {pos : PicariaPosition} (hs : pos.IsSlidingPhase)
    {q : PicariaPlayer} : CanPreventWin q.opp pos.swapColors ↔ CanPreventWin q pos := by
  by_cases ht : pos.IsTerminal
  · have ht' : pos.swapColors.IsTerminal := (PicariaPosition.isTerminal_swapColors pos).mpr ht
    have hw_iff : pos.swapColors.WinsPosition q ↔ pos.WinsPosition q.opp := by
      have h := PicariaPosition.winsPosition_swapColors pos q.opp; rwa [PicariaPlayer.opp_opp] at h
    constructor <;> rintro ⟨_, _, hprev⟩
    · obtain ⟨σ₀, hσ₀⟩ := exists_isLegalStrategy q
      obtain ⟨τ₀, hτ₀⟩ := exists_isLegalStrategy q.opp.opp
      refine ⟨σ₀, hσ₀, fun τ _ ⟨n, hn⟩ ↦ hprev τ₀ hτ₀ ⟨n, ?_⟩⟩
      rw [jointPlayFor_eq_of_isTerminal ht' n, PicariaPlayer.opp_opp, hw_iff]
      rwa [jointPlayFor_eq_of_isTerminal ht n] at hn
    · obtain ⟨σ₀, hσ₀⟩ := exists_isLegalStrategy q.opp
      obtain ⟨τ₀, hτ₀⟩ := exists_isLegalStrategy q.opp
      refine ⟨σ₀, hσ₀, fun τ _ ⟨n, hn⟩ ↦ hprev τ₀ hτ₀ ⟨n, ?_⟩⟩
      rw [jointPlayFor_eq_of_isTerminal ht n]
      rw [jointPlayFor_eq_of_isTerminal ht' n, PicariaPlayer.opp_opp, hw_iff] at hn; exact hn
  · have hwf := isWellFormed_of_isSlidingPhase hs ht
    have h1 : CanPreventWin q.opp pos.swapColors ↔ ¬ CanForceWin q pos.swapColors := by
      simpa using canPreventWin_iff_not_canForceWin
        ((PicariaPosition.isWellFormed_swapColors_iff hs).mpr hwf)
    have h2 : CanPreventWin q pos ↔ ¬ CanForceWin q.opp pos := by
      simpa using canPreventWin_iff_not_canForceWin (p := q.opp) hwf
    rw [h1, h2]; simpa using (canForceWin_swapColors_iff hs (p := q.opp)).not
end Papers.arxiv_1607_04236
