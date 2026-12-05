module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1607_04236.Counting
import Mathlib.Data.Finset.Powerset

/-!
# Reachability of Second-Phase Picaria Positions

Exact characterization of second-phase (`3` `X`-stones, `3` `O`-stones) Picaria positions reachable
from `initialPosition` and sharp `DihedralGroup 4`-orbit counts for reachable (`408`) and
non-terminal (`366`) second-phase positions, formalized for Urban Larsson and Israel Rocha,
*Eternal Picaria* (`arXiv:1607.04236v1`).

## Main declarations
- **Reachability from `initialPosition`**: `Papers.arxiv_1607_04236.IsReachablePosition`,
  `Papers.arxiv_1607_04236.isReachablePosition_def`,
  `Papers.arxiv_1607_04236.isReachablePosition_iff`,
  `Papers.arxiv_1607_04236.isReachablePosition_smul_iff`,
  `Papers.arxiv_1607_04236.IsReachablePosition.isWellFormed`.
- **Unreachable no-double-win counterexample**:
  `Papers.arxiv_1607_04236.unreachableNoDoubleWinPosition`,
  `Papers.arxiv_1607_04236.isSlidingPhase_unreachableNoDoubleWinPosition`,
  `Papers.arxiv_1607_04236.not_doubleWin_unreachableNoDoubleWinPosition`,
  `Papers.arxiv_1607_04236.not_isReachablePosition_unreachableNoDoubleWinPosition`.
- **Second-phase reachability characterization**:
  `Papers.arxiv_1607_04236.isReachablePosition_iff_isWellFormed_of_isSlidingPhase`,
  `Papers.arxiv_1607_04236.isReachablePosition_iff_not_hasWin_of_isSlidingPhase`,
  `Papers.arxiv_1607_04236.exists_reachable_slidingPosition_iff_not_doubleWin`.
- **Sharp phase-two board and position counts**:
  `Papers.arxiv_1607_04236.ReachableSlidingBoard`,
  `Papers.arxiv_1607_04236.card_reachableSlidingBoardOrbits`,
  `Papers.arxiv_1607_04236.ReachableSlidingPosition`,
  `Papers.arxiv_1607_04236.card_reachableSlidingPosition`,
  `Papers.arxiv_1607_04236.card_reachableSlidingPositionOrbits`,
  `Papers.arxiv_1607_04236.NonTerminalSlidingPosition`,
  `Papers.arxiv_1607_04236.card_nonTerminalSlidingPosition`,
  `Papers.arxiv_1607_04236.card_nonTerminalSlidingPositionOrbits`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 1 (lines 87–158, Figure 1.1) and Section 3 (lines 2115–2148): play
  from `initialPosition` into the sliding phase and exclusion of unreachable second-phase positions
  modulo square symmetries.

## Formalization notes
- Section 3 (line 2147 of `arXiv:1607.04236v1`) counts `450` `(board, turn)` orbits after excluding
  the `3` simultaneous three-in-a-row board orbits (`card_noDoubleWinSlidingPositionOrbits` in
  `Papers/arxiv_1607_04236/Counting.lean`). Among those `450` orbits, `42` have `board.HasWin turn`
  (witnessed concretely by `unreachableNoDoubleWinPosition` in
  `not_isReachablePosition_unreachableNoDoubleWinPosition`): because play halts immediately when a
  move creates three-in-a-row, the player to move never already holds three-in-a-row in any
  position reachable from `initialPosition`. Excluding those `42` unreachable `(board, turn)`
  orbits leaves `408` reachable second-phase `(board, turn)` orbits
  (`card_reachableSlidingPositionOrbits`), of which `366` are non-terminal
  (`card_nonTerminalSlidingPositionOrbits`), while all `225` no-double-win board orbits occur among
  reachable second-phase positions (`card_reachableSlidingBoardOrbits`).
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Reachability from `initialPosition` and Concrete Unreachable Witness -/
private lemma stoneCount_eq_card_stoneSet (b : PicariaBoard) (p : PicariaPlayer) :
    b.stoneCount p = (b.stoneSet p).card := rfl

private lemma eq_of_stoneSet_eq {b₁ b₂ : PicariaBoard}
    (hX : b₁.stoneSet .X = b₂.stoneSet .X) (hO : b₁.stoneSet .O = b₂.stoneSet .O) : b₁ = b₂ := by
  rw [← PicariaBoard.ofSets_stoneSet b₁, ← PicariaBoard.ofSets_stoneSet b₂, hX, hO]

private lemma isValidPlayFrom_iff {s₀ : PicariaPosition} {π : ℕ → PicariaPosition} :
    IsValidPlayFrom s₀ π ↔ π 0 = s₀ ∧ (∀ n, (π n).IsTerminal → π (n + 1) = π n) ∧
      (∀ n, ¬ (π n).IsTerminal → (π n).IsLegalMove (π (n + 1))) := Iff.rfl

private lemma isLegalMove_iff_local {pos pos' : PicariaPosition} :
    pos.IsLegalMove pos' ↔ ¬ pos.IsTerminal ∧ pos'.turn = pos.turn.opp ∧
      ((pos.IsPlacementPhase ∧
          ∃ v : PicariaCell, pos.board.cell v = none ∧ pos'.board = pos.board.place v pos.turn) ∨
       (pos.IsSlidingPhase ∧
          ∃ u v : PicariaCell, pos.board.cell u = some pos.turn ∧ pos.board.cell v = none ∧
            picariaGraph.Adj u v ∧ pos'.board = pos.board.slide u v pos.turn)) := Iff.rfl

private lemma isWellFormed_iff_local {pos : PicariaPosition} :
    pos.IsWellFormed ↔ ¬ pos.board.HasWin pos.turn ∧
      (((pos.turn = .X ∧ pos.board.stoneCount .X = pos.board.stoneCount .O ∧
          pos.board.stoneCount .X < 3) ∨
        (pos.turn = .O ∧ pos.board.stoneCount .X = pos.board.stoneCount .O + 1 ∧
          pos.board.stoneCount .O < 3)) ∨
       (pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3)) := Iff.rfl

/-- Position `pos` is reachable from `initialPosition` if it appears at some finite ply along a
valid Picaria play starting at `initialPosition`. -/
def IsReachablePosition (pos : PicariaPosition) : Prop :=
  ∃ π : ℕ → PicariaPosition, IsValidPlayFrom initialPosition π ∧ ∃ n : ℕ, π n = pos

/-- Definitional unfolding of `IsReachablePosition`. -/
theorem isReachablePosition_def (pos : PicariaPosition) :
    IsReachablePosition pos =
      (∃ π : ℕ → PicariaPosition, IsValidPlayFrom initialPosition π ∧ ∃ n : ℕ, π n = pos) := rfl

@[simp, grind =] theorem isReachablePosition_iff {pos : PicariaPosition} :
    IsReachablePosition pos ↔
      ∃ π : ℕ → PicariaPosition, IsValidPlayFrom initialPosition π ∧ ∃ n : ℕ, π n = pos := Iff.rfl

private lemma isReachablePosition_smul {pos : PicariaPosition} (h : IsReachablePosition pos)
    (g : DihedralGroup 4) : IsReachablePosition (g • pos) := by
  rcases h with ⟨π, hπ, n, rfl⟩; rw [isValidPlayFrom_iff] at hπ
  refine ⟨fun k ↦ g • π k, isValidPlayFrom_iff.mpr
    ⟨by rw [hπ.1, PicariaPosition.smul_initialPosition],
     fun m ht ↦ by rw [hπ.2.1 m ((PicariaPosition.isTerminal_smul_iff g (π m)).mp ht)],
     fun m hnt ↦ (PicariaPosition.isLegalMove_smul_iff g (π m) (π (m + 1))).mpr
       (hπ.2.2 m ((PicariaPosition.isTerminal_smul_iff g (π m)).not.mp hnt))⟩, n, rfl⟩

/-- Reachability from `initialPosition` is invariant under `DihedralGroup 4` symmetries. -/
theorem isReachablePosition_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    IsReachablePosition (g • pos) ↔ IsReachablePosition pos :=
  ⟨fun h ↦ by simpa using isReachablePosition_smul h g⁻¹, fun h ↦ isReachablePosition_smul h g⟩

/-- Every position reachable from `initialPosition` is well-formed. -/
theorem IsReachablePosition.isWellFormed {pos : PicariaPosition} (h : IsReachablePosition pos) :
    pos.IsWellFormed := by
  rcases h with ⟨π, hπ, n, rfl⟩
  exact hπ.isWellFormed PicariaPosition.isWellFormed_initialPosition n

/-- Concrete second-phase position without simultaneous three-in-a-row (`X` occupies `rowLine 0`,
`O` occupies `{(1, 0), (1, 1), (2, 2)}`, and `X` is to move) that is unreachable from
`initialPosition`. -/
def unreachableNoDoubleWinPosition : PicariaPosition :=
  ⟨PicariaBoard.ofSets (rowLine 0) {(1, 0), (1, 1), (2, 2)}, .X⟩

/-- `unreachableNoDoubleWinPosition` lies in the second (sliding) phase. -/
theorem isSlidingPhase_unreachableNoDoubleWinPosition :
    unreachableNoDoubleWinPosition.IsSlidingPhase := by
  rw [PicariaPosition.isSlidingPhase_iff]
  have hd : Disjoint (rowLine 0) ({(1, 0), (1, 1), (2, 2)} : Finset PicariaCell) := by decide
  refine ⟨?_, ?_⟩ <;> rw [stoneCount_eq_card_stoneSet]
  · change ((PicariaBoard.ofSets (rowLine 0) {(1, 0), (1, 1), (2, 2)}).stoneSet .X).card = 3
    rw [PicariaBoard.stoneSet_ofSets_X]; decide
  · change ((PicariaBoard.ofSets (rowLine 0) {(1, 0), (1, 1), (2, 2)}).stoneSet .O).card = 3
    rw [PicariaBoard.stoneSet_ofSets_O hd]; decide

/-- `unreachableNoDoubleWinPosition` does not have simultaneous three-in-a-row. -/
theorem not_doubleWin_unreachableNoDoubleWinPosition :
    ¬ (unreachableNoDoubleWinPosition.board.HasWin .X ∧
        unreachableNoDoubleWinPosition.board.HasWin .O) := by
  rw [← fastHasWin_iff, ← fastHasWin_iff]; decide

/-- `unreachableNoDoubleWinPosition` is not reachable from `initialPosition` because `X` already
holds three-in-a-row on `X`'s own turn. -/
theorem not_isReachablePosition_unreachableNoDoubleWinPosition :
    ¬ IsReachablePosition unreachableNoDoubleWinPosition := fun h ↦
  (isWellFormed_iff_local.mp h.isWellFormed).1
    ((fastHasWin_iff unreachableNoDoubleWinPosition.board .X).mp (by decide))

/-! ### Exact Characterization of Reachable Second-Phase Positions -/
private lemma isReachablePosition_initialPosition : IsReachablePosition initialPosition := by
  obtain ⟨σX, hX⟩ := exists_isLegalStrategy .X; obtain ⟨σO, hO⟩ := exists_isLegalStrategy .O
  exact ⟨jointPlay initialPosition σX σO,
    isValidPlayFrom_jointPlay PicariaPosition.isWellFormed_initialPosition hX hO, 0, rfl⟩

private lemma IsReachablePosition.step {pos pos' : PicariaPosition}
    (h : IsReachablePosition pos) (hm : pos.IsLegalMove pos') : IsReachablePosition pos' := by
  have hwf' : pos'.IsWellFormed := h.isWellFormed.of_isLegalMove hm
  rcases h with ⟨π, hπ, n, rfl⟩
  obtain ⟨σX, hX⟩ := exists_isLegalStrategy .X; obtain ⟨σO, hO⟩ := exists_isLegalStrategy .O
  let τ := jointPlay pos' σX σO
  have hτ := isValidPlayFrom_iff.mp (isValidPlayFrom_jointPlay hwf' hX hO)
  have hπ' := isValidPlayFrom_iff.mp hπ
  have hnt_n : ¬ (π n).IsTerminal := (isLegalMove_iff_local.mp hm).1
  let π' : ℕ → PicariaPosition := fun m ↦ if m ≤ n then π m else τ (m - (n + 1))
  refine ⟨π', isValidPlayFrom_iff.mpr ⟨by simp [π', hπ'.1], ?_, ?_⟩, n + 1, by simp [π', τ, hτ.1]⟩
  · intro m ht; by_cases hmn : m < n
    · exact (hnt_n (hπ.eq_of_isTerminal_le (by simpa [π', Nat.le_of_lt hmn] using ht)
        (Nat.le_of_lt hmn) ▸ (by simpa [π', Nat.le_of_lt hmn] using ht))).elim
    · rcases Nat.eq_or_lt_of_not_lt hmn with rfl | hgt
      · exact (hnt_n (by simpa [π'] using ht)).elim
      · have hm1 : ¬ m ≤ n := by omega
        have hm2 : ¬ m + 1 ≤ n := by omega
        simp only [π', hm1, hm2, ↓reduceIte] at ht ⊢
        rw [show m + 1 - (n + 1) = m - (n + 1) + 1 by omega]; exact hτ.2.1 _ ht
  · intro m hnt; by_cases hmn : m < n
    · have hm1 : m ≤ n := by omega
      have hm2 : m + 1 ≤ n := by omega
      simp only [π', hm1, hm2, ↓reduceIte] at hnt ⊢; exact hπ'.2.2 m hnt
    · rcases Nat.eq_or_lt_of_not_lt hmn with rfl | hgt
      · simp [π', τ, hτ.1, hm]
      · have hm1 : ¬ m ≤ n := by omega
        have hm2 : ¬ m + 1 ≤ n := by omega
        simp only [π', hm1, hm2, ↓reduceIte] at hnt ⊢
        rw [show m + 1 - (n + 1) = m - (n + 1) + 1 by omega]; exact hτ.2.2 _ hnt

private lemma stoneSet_place_pair_X (b : PicariaBoard) {x o : PicariaCell}
    (ho : b.cell o = none) (hxo : x ≠ o) :
    ((b.place x .X).place o .O).stoneSet .X = insert x (b.stoneSet .X) := by
  ext c; simp only [PicariaBoard.mem_stoneSet_iff, PicariaBoard.cell_place, Finset.mem_insert]
  rcases eq_or_ne c o with rfl | hco
  · simp [hxo.symm, ho]
  · simp only [hco, ↓reduceIte]; rcases eq_or_ne c x with rfl | hcx <;> simp [*]

private lemma stoneSet_place_pair_O (b : PicariaBoard) {x o : PicariaCell}
    (hx : b.cell x = none) :
    ((b.place x .X).place o .O).stoneSet .O = insert o (b.stoneSet .O) := by
  ext c; simp only [PicariaBoard.mem_stoneSet_iff, PicariaBoard.cell_place, Finset.mem_insert]
  rcases eq_or_ne c o with rfl | hco
  · simp
  · simp only [hco, ↓reduceIte]
    rcases eq_or_ne c x with rfl | hcx
    · simp [hx]
    · simp [hcx]

private lemma reachable_place_pair {b : PicariaBoard} {x o : PicariaCell}
    (hr : IsReachablePosition ⟨b, .X⟩) (hx : b.cell x = none) (ho : b.cell o = none)
    (hxo : x ≠ o) (hcX : b.stoneCount .X < 3) (hcO : b.stoneCount .O < 3)
    (hnX : ¬ HasThreeInARow (insert x (b.stoneSet .X))) :
    IsReachablePosition ⟨(b.place x .X).place o .O, .X⟩ := by
  have hnt0 : ¬ (⟨b, .X⟩ : PicariaPosition).IsTerminal :=
    PicariaPosition.isTerminal_iff.not.mpr (not_or.mpr
      ⟨card_lt_three_not_hasThreeInARow hcX, card_lt_three_not_hasThreeInARow hcO⟩)
  have hr1 : IsReachablePosition ⟨b.place x .X, .O⟩ :=
    hr.step (isLegalMove_iff_local.mpr ⟨hnt0, rfl, Or.inl ⟨hcX, x, hx, rfl⟩⟩)
  have ho1 : (b.place x .X).cell o = none := by simp [hxo.symm, ho]
  have hcO1 : (b.place x .X).stoneCount .O < 3 := by
    change (b.place x .X).stoneCount PicariaPlayer.X.opp < 3
    rwa [b.stoneCount_place_opp hx]
  have hnt1 : ¬ (⟨b.place x .X, .O⟩ : PicariaPosition).IsTerminal :=
    PicariaPosition.isTerminal_iff.not.mpr (not_or.mpr
      ⟨by rwa [PicariaBoard.hasWin_iff, b.stoneSet_place_self x .X],
       card_lt_three_not_hasThreeInARow hcO1⟩)
  exact hr1.step (isLegalMove_iff_local.mpr ⟨hnt1, rfl, Or.inl ⟨hcO1, o, ho1, rfl⟩⟩)

private lemma reachable_of_sliding_turn_X {pos : PicariaPosition}
    (hs : pos.IsSlidingPhase) (hturn : pos.turn = .X) (hnX : ¬ pos.board.HasWin .X) :
    IsReachablePosition pos := by
  rw [PicariaPosition.isSlidingPhase_iff] at hs
  rcases Finset.card_eq_three.mp hs.1 with ⟨x₁, x₂, x₃, hx12, hx13, hx23, hXset⟩
  rcases Finset.card_eq_three.mp hs.2 with ⟨o₁, o₂, o₃, ho12, ho13, ho23, hOset⟩
  have hd : ∀ x ∈ ({x₁, x₂, x₃} : Finset PicariaCell),
      ∀ o ∈ ({o₁, o₂, o₃} : Finset PicariaCell), x ≠ o := fun x hx o ho hxo ↦
    Finset.disjoint_left.mp pos.board.disjoint_stoneSet (hXset ▸ hx) (hOset ▸ hxo ▸ ho)
  let b₂ := (emptyBoard.place x₁ .X).place o₁ .O
  let b₄ := (b₂.place x₂ .X).place o₂ .O
  let b₆ := (b₄.place x₃ .X).place o₃ .O
  have hx2_none : b₂.cell x₂ = none := by simp [b₂, hx12.symm, hd x₂ (by simp) o₁ (by simp)]
  have ho2_none : b₂.cell o₂ = none := by simp [b₂, ho12.symm, (hd x₁ (by simp) o₂ (by simp)).symm]
  have hX2 : b₂.stoneSet .X = {x₁} := by
    rw [stoneSet_place_pair_X emptyBoard rfl (hd x₁ (by simp) o₁ (by simp))]; simp
  have hO2 : b₂.stoneSet .O = {o₁} := by
    rw [stoneSet_place_pair_O emptyBoard rfl]; simp
  have hX4 : b₄.stoneSet .X = {x₂, x₁} := by
    rw [stoneSet_place_pair_X _ ho2_none (hd x₂ (by simp) o₂ (by simp)), hX2]
  have hO4 : b₄.stoneSet .O = {o₂, o₁} := by rw [stoneSet_place_pair_O _ hx2_none, hO2]
  have hr2 := reachable_place_pair isReachablePosition_initialPosition rfl rfl
    (hd x₁ (by simp) o₁ (by simp)) (by simp) (by simp) (card_lt_three_not_hasThreeInARow (by simp))
  have hr4 := reachable_place_pair hr2 hx2_none ho2_none (hd x₂ (by simp) o₂ (by simp))
    (by rw [stoneCount_eq_card_stoneSet, hX2, Finset.card_singleton]; omega)
    (by rw [stoneCount_eq_card_stoneSet, hO2, Finset.card_singleton]; omega)
    (card_lt_three_not_hasThreeInARow (by rw [hX2, Finset.card_pair hx12.symm]; omega))
  have hins3 : insert x₃ (b₄.stoneSet .X) = pos.board.stoneSet .X := by
    rw [hX4, hXset]; ext c; simp [or_comm, or_left_comm]
  have hx3_none : b₄.cell x₃ = none := by
    simp [b₄, b₂, hx13.symm, hx23.symm, hd x₃ (by simp) o₁ (by simp), hd x₃ (by simp) o₂ (by simp)]
  have ho3_none : b₄.cell o₃ = none := by
    simp [b₄, b₂, ho13.symm, ho23.symm, (hd x₁ (by simp) o₃ (by simp)).symm,
      (hd x₂ (by simp) o₃ (by simp)).symm]
  have hr6 := reachable_place_pair hr4 hx3_none ho3_none (hd x₃ (by simp) o₃ (by simp))
    (by rw [stoneCount_eq_card_stoneSet, hX4, Finset.card_pair hx12.symm]; omega)
    (by rw [stoneCount_eq_card_stoneSet, hO4, Finset.card_pair ho12.symm]; omega)
    (by rw [hins3]; exact hnX)
  have hb_eq : b₆ = pos.board := eq_of_stoneSet_eq
    (by rw [stoneSet_place_pair_X _ ho3_none (hd x₃ (by simp) o₃ (by simp)), hins3])
    (by rw [stoneSet_place_pair_O _ hx3_none, hO4, hOset]; ext c; simp [or_comm, or_left_comm])
  cases pos; dsimp only at hb_eq hturn; subst hb_eq hturn; exact hr6

private def fin8Line : Fin 8 → Finset PicariaCell
  | 0 => rowLine 0 | 1 => rowLine 1 | 2 => rowLine 2
  | 3 => colLine 0 | 4 => colLine 1 | 5 => colLine 2
  | 6 => mainDiagLine | 7 => antiDiagLine

private lemma winningLines_eq_eight :
    winningLines = {rowLine 0, rowLine 1, rowLine 2, colLine 0, colLine 1, colLine 2,
      mainDiagLine, antiDiagLine} := rfl

private noncomputable def fin8EquivWinningLines : Fin 8 ≃ winningLines := by
  have hmem : ∀ i : Fin 8, fin8Line i ∈ winningLines := by decide
  have hinj : ∀ p : Fin 8 × Fin 8, fin8Line p.1 = fin8Line p.2 → p.1 = p.2 := by decide
  refine Equiv.ofBijective (fun i ↦ ⟨fin8Line i, hmem i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hinj (a, b) (congrArg Subtype.val h), by
        rw [Fintype.card_coe, card_winningLines, Fintype.card_fin]⟩)

private lemma not_hasThreeInARow_both_insert {a b y₁ y₂ : PicariaCell}
    (hab : a ≠ b) (hy : y₁ ≠ y₂) (hy₁a : y₁ ≠ a) (hy₁b : y₁ ≠ b)
    (hy₂a : y₂ ≠ a) (hy₂b : y₂ ≠ b) :
    ¬ (HasThreeInARow {y₁, a, b} ∧ HasThreeInARow {y₂, a, b}) := by
  have hinter : ∀ p : Fin 8 × Fin 8, p.1 ≠ p.2 → (fin8Line p.1 ∩ fin8Line p.2).card ≤ 1 := by
    decide
  rintro ⟨h1, h2⟩
  have hc1 : ({y₁, a, b} : Finset PicariaCell).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hy₁a, hy₁b]), Finset.card_pair hab]
  have hc2 : ({y₂, a, b} : Finset PicariaCell).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hy₂a, hy₂b]), Finset.card_pair hab]
  let i₁ := fin8EquivWinningLines.symm ⟨_, (hasThreeInARow_iff_mem_winningLines hc1).mp h1⟩
  let i₂ := fin8EquivWinningLines.symm ⟨_, (hasThreeInARow_iff_mem_winningLines hc2).mp h2⟩
  have hi₁ : fin8Line i₁ = {y₁, a, b} :=
    congrArg Subtype.val (fin8EquivWinningLines.apply_symm_apply _)
  have hi₂ : fin8Line i₂ = {y₂, a, b} :=
    congrArg Subtype.val (fin8EquivWinningLines.apply_symm_apply _)
  rcases eq_or_ne i₁ i₂ with heq | hne
  · have hmem : y₁ ∈ ({y₂, a, b} : Finset PicariaCell) := by rw [← hi₂, ← heq, hi₁]; simp
    simp [hy, hy₁a, hy₁b] at hmem
  · have hsub : ({a, b} : Finset PicariaCell) ⊆ fin8Line i₁ ∩ fin8Line i₂ := by
      rw [hi₁, hi₂]; intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp
      · rw [Finset.mem_singleton.mp hz']; simp
    have hle := (Finset.card_le_card hsub).trans (hinter (i₁, i₂) hne)
    rw [Finset.card_pair hab] at hle; omega

private def outerRing : Fin 8 → PicariaCell
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 2)
  | 4 => (2, 2) | 5 => (2, 1) | 6 => (2, 0) | 7 => (1, 0)

private lemma outerRing_injective : Function.Injective outerRing := by
  have h : ∀ p : Fin 8 × Fin 8, outerRing p.1 = outerRing p.2 → p.1 = p.2 := by decide
  exact fun a b hab ↦ h (a, b) hab
private lemma outerRing_surj {c : PicariaCell} (hc : c ≠ centerCell) :
    ∃ i : Fin 8, outerRing i = c := by revert c hc; decide
private lemma outerRing_ne_center (j : Fin 8) : outerRing j ≠ centerCell := by revert j; decide

private def outerRingAdj (i j : Fin 8) : Bool :=
  (i + 1 == j) || (j + 1 == i) ||
    (i.val % 2 == 1 && j.val % 2 == 1 && ((i + 2 == j) || (j + 2 == i)))

private lemma outerRingAdj_sound (i j : Fin 8) (h : outerRingAdj i j = true) :
    picariaGraph.Adj (outerRing i) (outerRing j) := by
  have hall : ∀ p : Fin 8 × Fin 8, outerRingAdj p.1 p.2 = true →
      picariaGraph.Adj (outerRing p.1) (outerRing p.2) := by decide
  exact hall (i, j) h

private def outerListWin (L : List (Fin 8)) : Bool :=
  ([0, 1, 2].all fun t ↦ decide (t ∈ L)) || ([2, 3, 4].all fun t ↦ decide (t ∈ L)) ||
  ([4, 5, 6].all fun t ↦ decide (t ∈ L)) || ([0, 6, 7].all fun t ↦ decide (t ∈ L))

private lemma outerListWin_complete {L : List (Fin 8)}
    (h : HasThreeInARow (L.toFinset.image outerRing)) : outerListWin L = true := by
  rcases h with ⟨W, hW, hsub⟩
  have hnc : centerCell ∉ L.toFinset.image outerRing := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩; exact outerRing_ne_center i hi
  have hidx : ∀ i : Fin 8, outerRing i ∈ W → decide (i ∈ L) = true := fun i hi ↦ by
    rcases Finset.mem_image.mp (hsub hi) with ⟨j, hj, hji⟩
    exact decide_eq_true (outerRing_injective hji ▸ List.mem_toFinset.mp hj)
  rw [winningLines_eq_eight] at hW; simp only [Finset.mem_insert, Finset.mem_singleton] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [outerListWin, hidx 0 (by decide), hidx 1 (by decide), hidx 2 (by decide)]
  · exact (hnc (hsub (by decide : centerCell ∈ rowLine 1))).elim
  · simp [outerListWin, hidx 4 (by decide), hidx 5 (by decide), hidx 6 (by decide)]
  · simp [outerListWin, hidx 0 (by decide), hidx 6 (by decide), hidx 7 (by decide)]
  · exact (hnc (hsub (by decide : centerCell ∈ colLine 1))).elim
  · simp [outerListWin, hidx 2 (by decide), hidx 3 (by decide), hidx 4 (by decide)]
  · exact (hnc (hsub (by decide : centerCell ∈ mainDiagLine))).elim
  · exact (hnc (hsub (by decide : centerCell ∈ antiDiagLine))).elim

private def outerListGood (T : List (Fin 8)) : List (Fin 8) :=
  (List.finRange 8).filter fun j ↦ !decide (j ∈ T) &&
    T.any fun u ↦ outerRingAdj j u && !outerListWin (j :: T.erase u)

private def allOuterTriples : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a ↦ (List.finRange 8).flatMap fun b ↦
    (List.finRange 8).filterMap fun c ↦ if a < b && b < c then some (a, b, c) else none

private lemma allOuterTriples_backward_check :
    allOuterTriples.all (fun ⟨a, b, c⟩ ↦
      let g := outerListGood [a, b, c]
      3 ≤ g.length || (decide ((1 : Fin 8) ∈ g) && decide ((5 : Fin 8) ∈ g)) ||
        (decide ((3 : Fin 8) ∈ g) && decide ((7 : Fin 8) ∈ g))) = true := by decide

private lemma sort_fin8_triple {S : Finset (Fin 8)} (hcard : S.card = 3) :
    ∃ a b c : Fin 8, a < b ∧ b < c ∧ S = {a, b, c} := by
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3 <;> first
    | exact (lt_asymm (lt_trans h2 h1) h3).elim
    | exact (lt_asymm (lt_trans h1 h2) h3).elim
    | exact ⟨x, y, z, h1, h3, rfl⟩
    | exact ⟨x, z, y, h2, h3, by ext t; simp [or_comm]⟩
    | exact ⟨z, x, y, h2, h1, by ext t; simp [or_comm, or_left_comm]⟩
    | exact ⟨y, x, z, h1, h2, by ext t; simp [or_left_comm]⟩
    | exact ⟨y, z, x, h3, h2, by ext t; simp [or_comm, or_left_comm]⟩
    | exact ⟨z, y, x, h3, h1, by ext t; simp [or_comm, or_left_comm]⟩

private lemma mem_emptySet_of_notMem_stoneSets (b : PicariaBoard) (c : PicariaCell)
    (hX : c ∉ b.stoneSet .X) (hO : c ∉ b.stoneSet .O) : c ∈ b.emptySet := by
  rw [PicariaBoard.mem_emptySet_iff]
  cases hcc : b.cell c with
  | none => rfl
  | some p =>
    cases p
    · exact (hX ((PicariaBoard.mem_stoneSet_iff b .X c).mpr hcc)).elim
    · exact (hO ((PicariaBoard.mem_stoneSet_iff b .O c).mpr hcc)).elim

private lemma exists_backward_slide_of_not_hasWin_O {b : PicariaBoard}
    (hX : b.stoneCount .X = 3) (hO : b.stoneCount .O = 3) (hnO : ¬ b.HasWin .O) :
    ∃ u ∈ b.stoneSet .X, ∃ e ∈ b.emptySet, picariaGraph.Adj e u ∧
      ¬ HasThreeInARow (insert e ((b.stoneSet .X).erase u)) := by
  have hsum := b.stoneCount_X_add_stoneCount_O_add_empty
  have hemp_card : b.emptySet.card = 3 := by omega
  cases hc : b.cell centerCell with
  | none =>
    rcases Finset.card_eq_three.mp hX with ⟨u₁, u₂, u₃, hu12, hu13, hu23, hXset⟩
    have hnc : ∀ u ∈ b.stoneSet .X, u ≠ centerCell := fun u hu huc ↦ by
      rw [PicariaBoard.mem_stoneSet_iff, huc, hc] at hu; cases hu
    have hc1 := hnc u₁ (hXset ▸ by simp); have hc2 := hnc u₂ (hXset ▸ by simp)
    have her1 : (b.stoneSet .X).erase u₁ = {u₂, u₃} := by
      rw [hXset, Finset.erase_insert (by simp [hu12, hu13])]
    have her2 : (b.stoneSet .X).erase u₂ = {u₁, u₃} := by
      rw [hXset, show ({u₁, u₂, u₃} : Finset PicariaCell) = {u₂, u₁, u₃} by
          ext z; simp [or_left_comm],
        Finset.erase_insert (by simp [hu12.symm, hu23])]
    have hnot_both := not_hasThreeInARow_both_insert (hnc u₃ (hXset ▸ by simp)).symm hu12.symm
      hc2 hu23 hc1 hu13
    by_cases hw1 : HasThreeInARow (insert centerCell ((b.stoneSet .X).erase u₁))
    · refine ⟨u₂, hXset ▸ by simp, centerCell, by simp [hc],
        (picariaGraph_adj_centerCell_iff u₂).mpr hc2, fun hw2 ↦ hnot_both ⟨?_, ?_⟩⟩
      · rw [her1] at hw1; convert hw1 using 1; ext z; simp [or_left_comm]
      · rw [her2] at hw2; convert hw2 using 1; ext z; simp [or_left_comm]
    · exact ⟨u₁, hXset ▸ by simp, centerCell, by simp [hc],
        (picariaGraph_adj_centerCell_iff u₁).mpr hc1, hw1⟩
  | some q =>
    cases q with
    | X =>
      have hcX : centerCell ∈ b.stoneSet .X := by simpa using hc
      have her_card : ((b.stoneSet .X).erase centerCell).card = 2 := by
        rw [Finset.card_erase_of_mem hcX]; exact Nat.pred_eq_of_eq_succ hX
      rcases Finset.card_eq_two.mp her_card with ⟨x₁, x₂, hx12, hX_er⟩
      rcases Finset.card_eq_three.mp hemp_card with ⟨e₁, e₂, _, he12, _, _, hEset⟩
      have hne_e_c : ∀ e ∈ b.emptySet, e ≠ centerCell := fun e he hec ↦ by
        rw [PicariaBoard.mem_emptySet_iff, hec, hc] at he; cases he
      have hne_e_x : ∀ e ∈ b.emptySet, ∀ x ∈ (b.stoneSet .X).erase centerCell, e ≠ x :=
        fun e he x hx hex ↦ by
          have hx' := (PicariaBoard.mem_stoneSet_iff b .X x).mp (Finset.mem_of_mem_erase hx)
          have he' := (PicariaBoard.mem_emptySet_iff b e).mp he
          rw [hex, hx'] at he'; cases he'
      have he1E : e₁ ∈ b.emptySet := hEset ▸ by simp
      have he2E : e₂ ∈ b.emptySet := hEset ▸ by simp
      have hnot_both := not_hasThreeInARow_both_insert hx12 he12
        (hne_e_x e₁ he1E x₁ (hX_er ▸ by simp)) (hne_e_x e₁ he1E x₂ (hX_er ▸ by simp))
        (hne_e_x e₂ he2E x₁ (hX_er ▸ by simp)) (hne_e_x e₂ he2E x₂ (hX_er ▸ by simp))
      by_cases hw1 : HasThreeInARow (insert e₁ ((b.stoneSet .X).erase centerCell))
      · refine ⟨centerCell, hcX, e₂, he2E, (picariaGraph.adj_comm centerCell e₂).mp
          ((picariaGraph_adj_centerCell_iff e₂).mpr (hne_e_c e₂ he2E)),
          fun hw2 ↦ hnot_both ⟨hX_er ▸ hw1, hX_er ▸ hw2⟩⟩
      · exact ⟨centerCell, hcX, e₁, he1E, (picariaGraph.adj_comm centerCell e₁).mp
          ((picariaGraph_adj_centerCell_iff e₁).mpr (hne_e_c e₁ he1E)), hw1⟩
    | O =>
      let S : Finset (Fin 8) := Finset.univ.filter fun i ↦ outerRing i ∈ b.stoneSet .X
      have hX_sub : ∀ x ∈ b.stoneSet .X, x ≠ centerCell := fun x hx hxc ↦ by
        rw [PicariaBoard.mem_stoneSet_iff, hxc, hc] at hx; cases hx
      have hX_eq : b.stoneSet .X = S.image outerRing := by
        ext c; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hcX ↦ let ⟨i, hi⟩ := outerRing_surj (hX_sub c hcX); ⟨i, hi ▸ hcX, hi⟩,
          fun ⟨_, hi, h⟩ ↦ h ▸ hi⟩
      have hS_card : S.card = 3 := by
        have hc' : (S.image outerRing).card = 3 := hX_eq ▸ hX
        rwa [Finset.card_image_of_injective _ outerRing_injective] at hc'
      rcases sort_fin8_triple hS_card with ⟨a, d, f, had, hdf, hS_adf⟩
      have hT_fin : ([a, d, f] : List (Fin 8)).toFinset = S := by rw [hS_adf]; ext t; simp
      have hgood : ∀ j ∈ outerListGood [a, d, f], outerRing j ∉ b.stoneSet .O →
          ∃ u ∈ b.stoneSet .X, outerRing j ∈ b.emptySet ∧ picariaGraph.Adj (outerRing j) u ∧
            ¬ HasThreeInARow (insert (outerRing j) ((b.stoneSet .X).erase u)) := by
        intro j hj hjO
        have hp := (List.mem_filter.mp hj).2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.any_eq_true] at hp
        rcases hp with ⟨hjT, u, huT, hadj, hnw⟩
        have hjX : outerRing j ∉ b.stoneSet .X := fun hm ↦ by
          rw [hX_eq] at hm; rcases Finset.mem_image.mp hm with ⟨k, hk, hkj⟩
          have hk' : k ∈ ([a, d, f] : List (Fin 8)).toFinset := hT_fin.symm ▸ hk
          exact hjT (outerRing_injective hkj ▸ List.mem_toFinset.mp hk')
        have hjE : outerRing j ∈ b.emptySet := mem_emptySet_of_notMem_stoneSets b _ hjX hjO
        have her_u : (([a, d, f] : List (Fin 8)).erase u).toFinset = S.erase u := by
          have had_ne := ne_of_lt had; have hdf_ne := ne_of_lt hdf
          have haf_ne := ne_of_lt (lt_trans had hdf)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huT
          rcases huT with rfl | rfl | rfl
          · rw [hS_adf]; ext t
            simp only [List.erase_cons_head, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨fun | Or.inl rfl => ⟨had_ne.symm, Or.inr (Or.inl rfl)⟩
                       | Or.inr rfl => ⟨haf_ne.symm, Or.inr (Or.inr rfl)⟩,
                   fun | ⟨hne, Or.inl rfl⟩ => (hne rfl).elim
                       | ⟨_, Or.inr h⟩ => h⟩
          · rw [hS_adf]; ext t
            have her : ([a, u, f] : List (Fin 8)).erase u = [a, f] := by simp [had_ne]
            rw [her]; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨fun | Or.inl rfl => ⟨had_ne, Or.inl rfl⟩
                       | Or.inr rfl => ⟨hdf_ne.symm, Or.inr (Or.inr rfl)⟩,
                   fun | ⟨_, Or.inl rfl⟩ => Or.inl rfl
                       | ⟨hne, Or.inr (Or.inl rfl)⟩ => (hne rfl).elim
                       | ⟨_, Or.inr (Or.inr rfl)⟩ => Or.inr rfl⟩
          · rw [hS_adf]; ext t
            have her : ([a, d, u] : List (Fin 8)).erase u = [a, d] := by simp [haf_ne, hdf_ne]
            rw [her]; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨fun | Or.inl rfl => ⟨haf_ne, Or.inl rfl⟩
                       | Or.inr rfl => ⟨hdf_ne, Or.inr (Or.inl rfl)⟩,
                   fun | ⟨_, Or.inl rfl⟩ => Or.inl rfl
                       | ⟨_, Or.inr (Or.inl rfl)⟩ => Or.inr rfl
                       | ⟨hne, Or.inr (Or.inr rfl)⟩ => (hne rfl).elim⟩
        refine ⟨outerRing u, hX_eq ▸ hT_fin ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr huT),
          hjE, outerRingAdj_sound j u hadj, fun hw ↦ ?_⟩
        have himg : insert (outerRing j) ((b.stoneSet .X).erase (outerRing u)) =
            (j :: ([a, d, f] : List (Fin 8)).erase u).toFinset.image outerRing := by
          rw [List.toFinset_cons, her_u, hX_eq]; ext z
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro (hz | ⟨hz, k, hk, hkz⟩)
            · exact ⟨j, Or.inl rfl, hz.symm⟩
            · exact ⟨k, Or.inr ⟨fun hku ↦ hz (hkz ▸ congrArg outerRing hku), hk⟩, hkz⟩
          · rintro ⟨k, hk | ⟨hku, hk⟩, hkz⟩
            · exact Or.inl (hkz ▸ congrArg outerRing hk)
            · exact Or.inr ⟨fun hz ↦ hku (outerRing_injective (hkz.trans hz)), k, hk, hkz⟩
        exact Bool.false_ne_true (hnw ▸ outerListWin_complete (himg ▸ hw))
      have hcO : centerCell ∈ b.stoneSet .O :=
        (PicariaBoard.mem_stoneSet_iff b .O centerCell).mpr hc
      have hchk := List.all_eq_true.mp allOuterTriples_backward_check (a, d, f)
        (by simp [allOuterTriples, List.mem_flatMap, List.mem_filterMap, had, hdf])
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with (h3 | ⟨hg1, hg5⟩) | ⟨hg3, hg7⟩
      · let G := (outerListGood [a, d, f]).toFinset.image outerRing
        have hG : G.card = (outerListGood [a, d, f]).length := by
          rw [Finset.card_image_of_injective _ outerRing_injective, outerListGood,
            List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
        have hO2 : ((b.stoneSet .O).erase centerCell).card = 2 := by
          rw [Finset.card_erase_of_mem hcO]; exact Nat.pred_eq_of_eq_succ hO
        obtain ⟨e, heG, heO⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by omega : ((b.stoneSet .O).erase centerCell).card < G.card)
        rcases Finset.mem_image.mp heG with ⟨j, hjG, rfl⟩
        obtain ⟨u, huX, hjE, hadj, hnw⟩ := hgood j (List.mem_toFinset.mp hjG)
          (fun hm ↦ heO (Finset.mem_erase.mpr ⟨outerRing_ne_center j, hm⟩))
        exact ⟨u, huX, outerRing j, hjE, hadj, hnw⟩
      · by_cases h1O : outerRing 1 ∈ b.stoneSet .O
        · have h5O : outerRing 5 ∉ b.stoneSet .O := fun h5 ↦
            hnO ⟨colLine 1, by simp, fun c hc1 ↦ by
              have hcol : c = outerRing 1 ∨ c = centerCell ∨ c = outerRing 5 := by
                revert c hc1; decide
              rcases hcol with rfl | rfl | rfl; exacts [h1O, hcO, h5]⟩
          obtain ⟨u, huX, hjE, hadj, hnw⟩ := hgood 5 hg5 h5O
          exact ⟨u, huX, outerRing 5, hjE, hadj, hnw⟩
        · obtain ⟨u, huX, hjE, hadj, hnw⟩ := hgood 1 hg1 h1O
          exact ⟨u, huX, outerRing 1, hjE, hadj, hnw⟩
      · by_cases h3O : outerRing 3 ∈ b.stoneSet .O
        · have h7O : outerRing 7 ∉ b.stoneSet .O := fun h7 ↦
            hnO ⟨rowLine 1, by simp, fun c hr1 ↦ by
              have hrow : c = outerRing 7 ∨ c = centerCell ∨ c = outerRing 3 := by
                revert c hr1; decide
              rcases hrow with rfl | rfl | rfl; exacts [h7, hcO, h3O]⟩
          obtain ⟨u, huX, hjE, hadj, hnw⟩ := hgood 7 hg7 h7O
          exact ⟨u, huX, outerRing 7, hjE, hadj, hnw⟩
        · obtain ⟨u, huX, hjE, hadj, hnw⟩ := hgood 3 hg3 h3O
          exact ⟨u, huX, outerRing 3, hjE, hadj, hnw⟩

/-- On second-phase Picaria positions, reachability from `initialPosition` is equivalent to
`IsWellFormed` (i.e., `¬ pos.board.HasWin pos.turn`). -/
theorem isReachablePosition_iff_isWellFormed_of_isSlidingPhase {pos : PicariaPosition}
    (hs : pos.IsSlidingPhase) : IsReachablePosition pos ↔ pos.IsWellFormed := by
  refine ⟨IsReachablePosition.isWellFormed, fun hwf ↦ ?_⟩
  have hnw : ¬ pos.board.HasWin pos.turn := (isWellFormed_iff_local.mp hwf).1
  cases hturn : pos.turn with
  | X => exact reachable_of_sliding_turn_X hs hturn (hturn ▸ hnw)
  | O =>
    rw [PicariaPosition.isSlidingPhase_iff] at hs
    obtain ⟨u, huX, e, heE, hadj, hnw_prev⟩ :=
      exists_backward_slide_of_not_hasWin_O hs.1 hs.2 (hturn ▸ hnw)
    have hu_cell : pos.board.cell u = some .X := (PicariaBoard.mem_stoneSet_iff _ .X u).mp huX
    have he_cell : pos.board.cell e = none := (PicariaBoard.mem_emptySet_iff _ e).mp heE
    have hue : u ≠ e := fun h ↦ by rw [h, he_cell] at hu_cell; cases hu_cell
    let b' := pos.board.slide u e .X
    have hs' : (⟨b', .X⟩ : PicariaPosition).IsSlidingPhase :=
      PicariaPosition.isSlidingPhase_iff.mpr
        ⟨(pos.board.stoneCount_slide hu_cell he_cell .X).trans hs.1,
         (pos.board.stoneCount_slide hu_cell he_cell .O).trans hs.2⟩
    have hnX' : ¬ b'.HasWin .X := by
      rw [PicariaBoard.hasWin_iff, pos.board.stoneSet_slide_self hue]; exact hnw_prev
    have hnO' : ¬ b'.HasWin .O := by
      rw [PicariaBoard.hasWin_iff]
      change ¬ HasThreeInARow ((pos.board.slide u e .X).stoneSet PicariaPlayer.X.opp)
      rw [pos.board.stoneSet_slide_opp hu_cell he_cell]
      rw [hturn, PicariaBoard.hasWin_iff] at hnw; exact hnw
    have hreach' := reachable_of_sliding_turn_X hs' rfl hnX'
    have hback : b'.slide e u .X = pos.board := by
      apply PicariaBoard.ext; funext c; simp only [b', PicariaBoard.cell_slide]
      rcases eq_or_ne c u with rfl | hcu
      · simp [hu_cell]
      · rcases eq_or_ne c e with rfl | hce
        · simp [hue.symm, he_cell]
        · simp [hcu, hce]
    refine hreach'.step (isLegalMove_iff_local.mpr ⟨?_, hturn, Or.inr ⟨hs', e, u,
      by simp [b'], by simp [b', hue], hadj, hback.symm⟩⟩)
    rw [PicariaPosition.isTerminal_iff]; exact not_or.mpr ⟨hnX', hnO'⟩

/-- On second-phase positions, reachability from `initialPosition` holds iff `¬ board.HasWin turn`.
-/
theorem isReachablePosition_iff_not_hasWin_of_isSlidingPhase {pos : PicariaPosition}
    (hs : pos.IsSlidingPhase) : IsReachablePosition pos ↔ ¬ pos.board.HasWin pos.turn := by
  rw [isReachablePosition_iff_isWellFormed_of_isSlidingPhase hs, isWellFormed_iff_local]
  rw [PicariaPosition.isSlidingPhase_iff] at hs
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr hs⟩⟩

/-! ### Sharp Orbit Counts for Reachable (`408`) and Non-Terminal (`366`) Positions -/
/-- Second-phase boards that occur as `pos.board` for some reachable second-phase position. -/
def ReachableSlidingBoard : Type :=
  {b : SlidingBoard // ∃ pos : PicariaPosition,
    pos.IsSlidingPhase ∧ IsReachablePosition pos ∧ pos.board = b.1}

/-- A second-phase board occurs in a reachable position if and only if `X` and `O` do not
simultaneously hold three-in-a-row. -/
theorem exists_reachable_slidingPosition_iff_not_doubleWin (b : SlidingBoard) :
    (∃ pos : PicariaPosition, pos.IsSlidingPhase ∧ IsReachablePosition pos ∧ pos.board = b.1) ↔
      ¬ (b.1.HasWin .X ∧ b.1.HasWin .O) := by
  constructor
  · rintro ⟨pos, hs, hr, hb⟩ ⟨hX, hO⟩
    have hnw := (isReachablePosition_iff_not_hasWin_of_isSlidingPhase hs).mp hr
    rw [hb] at hnw; cases hturn : pos.turn <;> rw [hturn] at hnw
    exacts [hnw hX, hnw hO]
  · intro hnd; by_cases hX : b.1.HasWin .X
    · have hs : (⟨b.1, .O⟩ : PicariaPosition).IsSlidingPhase := b.2
      exact ⟨⟨b.1, .O⟩, hs, (isReachablePosition_iff_not_hasWin_of_isSlidingPhase hs).mpr
        (fun hO ↦ hnd ⟨hX, hO⟩), rfl⟩
    · have hs : (⟨b.1, .X⟩ : PicariaPosition).IsSlidingPhase := b.2
      exact ⟨⟨b.1, .X⟩, hs, (isReachablePosition_iff_not_hasWin_of_isSlidingPhase hs).mpr hX, rfl⟩

namespace ReachableSlidingBoard
/-- Equivalence between `ReachableSlidingBoard` and `NoDoubleWinSlidingBoard`. -/
def equivNoDoubleWin : ReachableSlidingBoard ≃ NoDoubleWinSlidingBoard :=
  Equiv.subtypeEquivRight exists_reachable_slidingPosition_iff_not_doubleWin
/-- Decidable equality on `ReachableSlidingBoard`. -/
@[instance_reducible] def instDecidableEq : DecidableEq ReachableSlidingBoard :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `ReachableSlidingBoard`. -/
@[instance_reducible] noncomputable def instFintype : Fintype ReachableSlidingBoard := by
  classical exact Fintype.ofEquiv _ equivNoDoubleWin.symm
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `ReachableSlidingBoard`. -/
instance instMulAction : MulAction (DihedralGroup 4) ReachableSlidingBoard where
  smul g b := ⟨g • b.1, by
    rcases b.2 with ⟨pos, hs, hr, hb⟩
    exact ⟨g • pos, (PicariaPosition.isSlidingPhase_smul_iff g pos).mpr hs,
      (isReachablePosition_smul_iff g pos).mpr hr, by simp [hb]⟩⟩
  one_smul b := Subtype.ext (one_smul _ b.1)
  mul_smul g₁ g₂ b := Subtype.ext (mul_smul g₁ g₂ b.1)
end ReachableSlidingBoard

private lemma card_orbits_eq_of_equiv {A B : Type*} [Fintype A] [DecidableEq A]
    [MulAction (DihedralGroup 4) A] [Fintype B] [DecidableEq B] [MulAction (DihedralGroup 4) B]
    (e : A ≃ B) (he : ∀ (g : DihedralGroup 4) (a : A), e (g • a) = g • e a) :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) A) =
      Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) B) := by
  have hfix : ∀ g : DihedralGroup 4,
      Fintype.card (MulAction.fixedBy A g) = Fintype.card (MulAction.fixedBy B g) := fun g ↦
    Fintype.card_congr
      { toFun := fun x ↦ ⟨e x.1, by
          change g • e x.1 = e x.1; rw [← he, show g • x.1 = x.1 from x.2]⟩
        invFun := fun y ↦ ⟨e.symm y.1, e.injective (by rw [he, e.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have h1 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup 4) A
  have h2 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup 4) B
  rw [DihedralGroup.card, show 2 * 4 = 8 by rfl] at h1 h2
  have hsum : (∑ g : DihedralGroup 4, Fintype.card (MulAction.fixedBy A g)) =
      ∑ g : DihedralGroup 4, Fintype.card (MulAction.fixedBy B g) :=
    Finset.sum_congr rfl fun g _ ↦ hfix g
  have hcA : Fintype.card (Quotient (MulAction.orbitRel (DihedralGroup 4) A)) =
      Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) A) :=
    Fintype.card_congr (Equiv.refl _)
  have hcB : Fintype.card (Quotient (MulAction.orbitRel (DihedralGroup 4) B)) =
      Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) B) :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- Every board in `NoDoubleWinSlidingBoard` occurs in a reachable second-phase position, yielding
`225` reachable second-phase board orbits. -/
theorem card_reachableSlidingBoardOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) ReachableSlidingBoard) = 225 := by
  rw [card_orbits_eq_of_equiv ReachableSlidingBoard.equivNoDoubleWin (fun _ _ ↦ rfl),
    card_noDoubleWinSlidingBoardOrbits]

private lemma card_hasWin_slidingBoard (p : PicariaPlayer) :
    Fintype.card {b : SlidingBoard // b.1.HasWin p} = 160 := by
  have hX : Fintype.card {b : SlidingBoard // b.1.HasWin .X} = 160 := by
    have hev : {b : SlidingBoard // b.1.HasWin .X} ≃
        Σ L : winningLines, ((Finset.univ : Finset PicariaCell) \ L.1).powersetCard 3 :=
      { toFun := fun b ↦
          ⟨⟨b.1.1.stoneSet .X, (hasWin_slidingBoard_iff b.1 .X).mp b.2⟩,
            (SlidingBoard.equivPowersetPair b.1).2⟩
        invFun := fun q ↦
          have hdisj := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp q.2.2).1).2.symm
          let sb : SlidingBoard := ⟨PicariaBoard.ofSets q.1.1 q.2.1,
            by rw [stoneCount_eq_card_stoneSet, PicariaBoard.stoneSet_ofSets_X]
               exact card_mem_winningLines q.1.2,
            by rw [stoneCount_eq_card_stoneSet, PicariaBoard.stoneSet_ofSets_O hdisj]
               exact (Finset.mem_powersetCard.mp q.2.2).2⟩
          ⟨sb, (hasWin_slidingBoard_iff sb .X).mpr (by
            change (PicariaBoard.ofSets q.1.1 q.2.1).stoneSet .X ∈ winningLines
            rw [PicariaBoard.stoneSet_ofSets_X]; exact q.1.2)⟩
        left_inv := fun b ↦ Subtype.ext (Subtype.ext (PicariaBoard.ofSets_stoneSet b.1.1))
        right_inv := fun ⟨⟨L, _⟩, ⟨os, hos⟩⟩ ↦ by
          have hdisj := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp hos).1).2.symm
          have h1 := PicariaBoard.stoneSet_ofSets_X L os
          have h2 := PicariaBoard.stoneSet_ofSets_O hdisj
          exact Sigma.ext (Subtype.ext h1)
            ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [h1])).mpr h2) }
    rw [Fintype.card_congr hev, Fintype.card_sigma]
    have hinner : ∀ L : winningLines,
        Fintype.card (((Finset.univ : Finset PicariaCell) \ L.1).powersetCard 3) = 20 := fun L ↦ by
      have hsdiff : ((Finset.univ : Finset PicariaCell) \ L.1).card = 6 := by
        rw [Finset.card_sdiff, Finset.inter_univ, card_mem_winningLines L.2]; decide
      rw [Fintype.card_coe, Finset.card_powersetCard, hsdiff]; decide
    simp_rw [hinner, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_coe, card_winningLines]
  cases p
  · exact hX
  · refine (Fintype.card_congr ?_).trans hX
    exact
      { toFun := fun b ↦ ⟨⟨b.1.1.swapColors, by simp [b.1.2.2], by simp [b.1.2.1]⟩,
          by change b.1.1.swapColors.HasWin .X; rw [PicariaBoard.hasWin_swapColors]; exact b.2⟩
        invFun := fun b ↦ ⟨⟨b.1.1.swapColors, by simp [b.1.2.2], by simp [b.1.2.1]⟩,
          by change b.1.1.swapColors.HasWin .O; rw [PicariaBoard.hasWin_swapColors]; exact b.2⟩
        left_inv := fun b ↦ Subtype.ext (Subtype.ext (PicariaBoard.swapColors_swapColors b.1.1))
        right_inv := fun b ↦ Subtype.ext (Subtype.ext (PicariaBoard.swapColors_swapColors b.1.1)) }

/-- Second-phase Picaria positions reachable from `initialPosition`. -/
def ReachableSlidingPosition : Type :=
  {pos : PicariaPosition // pos.IsSlidingPhase ∧ IsReachablePosition pos}

namespace ReachableSlidingPosition
/-- Equivalence between `ReachableSlidingPosition` and sliding positions with
`¬ board.HasWin turn`. -/
def equivBoardTurn :
    ReachableSlidingPosition ≃ {bp : SlidingBoard × PicariaPlayer // ¬ bp.1.1.HasWin bp.2} where
  toFun pos := ⟨(⟨pos.1.board, pos.2.1⟩, pos.1.turn),
    (isReachablePosition_iff_not_hasWin_of_isSlidingPhase pos.2.1).mp pos.2.2⟩
  invFun bp := ⟨⟨bp.1.1.1, bp.1.2⟩, bp.1.1.2,
    (isReachablePosition_iff_not_hasWin_of_isSlidingPhase
      (pos := ⟨bp.1.1.1, bp.1.2⟩) bp.1.1.2).mpr bp.2⟩
  left_inv _ := Subtype.ext (PicariaPosition.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
/-- Decidable equality on `ReachableSlidingPosition`. -/
@[instance_reducible] def instDecidableEq : DecidableEq ReachableSlidingPosition :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `ReachableSlidingPosition`. -/
@[instance_reducible] noncomputable def instFintype : Fintype ReachableSlidingPosition := by
  classical exact Fintype.ofEquiv _ equivBoardTurn.symm
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `ReachableSlidingPosition`. -/
instance instMulAction : MulAction (DihedralGroup 4) ReachableSlidingPosition where
  smul g pos := ⟨g • pos.1, (PicariaPosition.isSlidingPhase_smul_iff g pos.1).mpr pos.2.1,
    (isReachablePosition_smul_iff g pos.1).mpr pos.2.2⟩
  one_smul pos := Subtype.ext (one_smul _ pos.1)
  mul_smul g₁ g₂ pos := Subtype.ext (mul_smul g₁ g₂ pos.1)
end ReachableSlidingPosition

/-- There are `3040` second-phase Picaria positions reachable from `initialPosition`. -/
theorem card_reachableSlidingPosition : Fintype.card ReachableSlidingPosition = 3040 := by
  have hc : ∀ p : PicariaPlayer, Fintype.card {b : SlidingBoard // ¬ b.1.HasWin p} = 1520 :=
    fun p ↦ by
      have h := Fintype.card_congr (Equiv.sumCompl (fun b : SlidingBoard ↦ b.1.HasWin p))
      have hw : Fintype.card {b : SlidingBoard // b.1.HasWin p} = 160 :=
        (Fintype.card_congr (Equiv.refl _)).trans (card_hasWin_slidingBoard p)
      rw [Fintype.card_sum, hw, card_slidingBoard] at h; omega
  have hev : {bp : SlidingBoard × PicariaPlayer // ¬ bp.1.1.HasWin bp.2} ≃
      {b : SlidingBoard // ¬ b.1.HasWin .X} ⊕ {b : SlidingBoard // ¬ b.1.HasWin .O} :=
    { toFun := fun ⟨⟨b, t⟩, h⟩ ↦ match t with | .X => .inl ⟨b, h⟩ | .O => .inr ⟨b, h⟩
      invFun := fun | .inl ⟨b, h⟩ => ⟨(b, .X), h⟩ | .inr ⟨b, h⟩ => ⟨(b, .O), h⟩
      left_inv := fun | ⟨⟨_, .X⟩, _⟩ => rfl | ⟨⟨_, .O⟩, _⟩ => rfl
      right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr (ReachableSlidingPosition.equivBoardTurn.trans hev), Fintype.card_sum,
    hc .X, hc .O]

/-- There are `408` `DihedralGroup 4`-orbits of reachable second-phase Picaria positions (`450`
no-double-win orbits minus `42` unreachable `board.HasWin turn` orbits). -/
theorem card_reachableSlidingPositionOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) ReachableSlidingPosition) =
      408 := by
  have hQ : ∀ (b : SlidingBoard) (p : PicariaPlayer),
      (!fastHasWin b.1 p) = true ↔ ¬ b.1.HasWin p :=
    fun b p ↦ by rw [Bool.not_eq_true', ← Bool.not_eq_true, fastHasWin_iff]
  have hburn := burnside_slidingBoardTurnSubtype card_reachableSlidingPosition
    ReachableSlidingPosition.equivBoardTurn (fun _ _ ↦ rfl) (fun b p ↦ !fastHasWin b p) hQ
  have hc0 : Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer //
      (!fastHasWin (srBoard₀ uvp.1) uvp.2) = true} = 48 := by decide
  have hc1 : Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer //
      (!fastHasWin (srBoard₁ uvp.1) uvp.2) = true} = 64 := by decide
  rw [hc0, hc1] at hburn; omega

/-- Non-terminal second-phase Picaria positions (`¬ HasWin .X ∧ ¬ HasWin .O`). -/
def NonTerminalSlidingPosition : Type :=
  {pos : PicariaPosition // pos.IsSlidingPhase ∧ ¬ pos.IsTerminal}

namespace NonTerminalSlidingPosition
/-- Equivalence between `NonTerminalSlidingPosition` and non-terminal `(board, turn)` pairs. -/
def equivBoardTurn :
    NonTerminalSlidingPosition ≃
      {bp : SlidingBoard × PicariaPlayer // ¬ bp.1.1.HasWin .X ∧ ¬ bp.1.1.HasWin .O} where
  toFun pos := ⟨(⟨pos.1.board, pos.2.1⟩, pos.1.turn),
    not_or.mp (PicariaPosition.isTerminal_iff.not.mp pos.2.2)⟩
  invFun bp := ⟨⟨bp.1.1.1, bp.1.2⟩, bp.1.1.2,
    PicariaPosition.isTerminal_iff.not.mpr (not_or.mpr bp.2)⟩
  left_inv _ := Subtype.ext (PicariaPosition.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
/-- Decidable equality on `NonTerminalSlidingPosition`. -/
@[instance_reducible] def instDecidableEq : DecidableEq NonTerminalSlidingPosition :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `NonTerminalSlidingPosition`. -/
@[instance_reducible] noncomputable def instFintype : Fintype NonTerminalSlidingPosition := by
  classical exact Fintype.ofEquiv _ equivBoardTurn.symm
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `NonTerminalSlidingPosition`. -/
instance instMulAction : MulAction (DihedralGroup 4) NonTerminalSlidingPosition where
  smul g pos := ⟨g • pos.1, (PicariaPosition.isSlidingPhase_smul_iff g pos.1).mpr pos.2.1,
    (PicariaPosition.isTerminal_smul_iff g pos.1).not.mpr pos.2.2⟩
  one_smul pos := Subtype.ext (one_smul _ pos.1)
  mul_smul g₁ g₂ pos := Subtype.ext (mul_smul g₁ g₂ pos.1)
end NonTerminalSlidingPosition

/-- There are `2744` non-terminal second-phase Picaria positions. -/
theorem card_nonTerminalSlidingPosition : Fintype.card NonTerminalSlidingPosition = 2744 := by
  have hor : Fintype.card {b : SlidingBoard // b.1.HasWin .X ∨ b.1.HasWin .O} = 308 := by
    have hev : {b : SlidingBoard // b.1.HasWin .X ∨ b.1.HasWin .O} ≃
        {b : SlidingBoard // b.1.HasWin .X} ⊕
          {b : SlidingBoard // ¬ b.1.HasWin .X ∧ b.1.HasWin .O} :=
      { toFun := fun ⟨b, h⟩ ↦ if hX : b.1.HasWin .X then .inl ⟨b, hX⟩ else
          .inr ⟨b, hX, h.resolve_left hX⟩
        invFun := fun | .inl ⟨b, hX⟩ => ⟨b, Or.inl hX⟩ | .inr ⟨b, _, hO⟩ => ⟨b, Or.inr hO⟩
        left_inv := fun ⟨b, _⟩ ↦ by
          dsimp only; split_ifs <;> rfl
        right_inv := fun
          | .inl ⟨_, hX⟩ => dite_eq_left_of_eq_true (eq_true hX)
          | .inr ⟨_, hX, _⟩ => dite_eq_right_of_eq_false (eq_false hX) }
    have hevO : {b : SlidingBoard // b.1.HasWin .O} ≃
        {b : SlidingBoard // b.1.HasWin .X ∧ b.1.HasWin .O} ⊕
          {b : SlidingBoard // ¬ b.1.HasWin .X ∧ b.1.HasWin .O} :=
      { toFun := fun ⟨b, hO⟩ ↦ if hX : b.1.HasWin .X then .inl ⟨b, hX, hO⟩ else .inr ⟨b, hX, hO⟩
        invFun := fun | .inl ⟨b, _, hO⟩ => ⟨b, hO⟩ | .inr ⟨b, _, hO⟩ => ⟨b, hO⟩
        left_inv := fun ⟨b, _⟩ ↦ by
          dsimp only; split_ifs <;> rfl
        right_inv := fun
          | .inl ⟨_, hX, _⟩ => dite_eq_left_of_eq_true (eq_true hX)
          | .inr ⟨_, hX, _⟩ => dite_eq_right_of_eq_false (eq_false hX) }
    have h1 := Fintype.card_congr hev; rw [Fintype.card_sum, card_hasWin_slidingBoard .X] at h1
    have h2 := Fintype.card_congr hevO; rw [Fintype.card_sum, card_hasWin_slidingBoard .O] at h2
    have hdw : Fintype.card {b : SlidingBoard // b.1.HasWin .X ∧ b.1.HasWin .O} = 12 :=
      (Fintype.card_congr (Equiv.refl _)).trans card_doubleWinSlidingBoard
    omega
  have hsc := Fintype.card_congr
    (Equiv.sumCompl fun b : SlidingBoard ↦ b.1.HasWin .X ∨ b.1.HasWin .O)
  rw [Fintype.card_sum, hor, card_slidingBoard] at hsc
  have hev : {bp : SlidingBoard × PicariaPlayer // ¬ bp.1.1.HasWin .X ∧ ¬ bp.1.1.HasWin .O} ≃
      {b : SlidingBoard // ¬ (b.1.HasWin .X ∨ b.1.HasWin .O)} × PicariaPlayer :=
    { toFun := fun bp ↦ (⟨bp.1.1, not_or.mpr bp.2⟩, bp.1.2)
      invFun := fun p ↦ ⟨(p.1.1, p.2), not_or.mp p.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (NonTerminalSlidingPosition.equivBoardTurn.trans hev),
    Fintype.card_prod, PicariaPlayer.card_picariaPlayer]; omega

/-- There are `366` `DihedralGroup 4`-orbits of non-terminal second-phase Picaria positions. -/
theorem card_nonTerminalSlidingPositionOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) NonTerminalSlidingPosition) =
      366 := by
  have hQ : ∀ (b : SlidingBoard) (_ : PicariaPlayer),
      (!fastHasWin b.1 .X && !fastHasWin b.1 .O) = true ↔ ¬ b.1.HasWin .X ∧ ¬ b.1.HasWin .O :=
    fun b _ ↦ by rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      ← Bool.not_eq_true, ← Bool.not_eq_true, fastHasWin_iff, fastHasWin_iff]
  have hburn := burnside_slidingBoardTurnSubtype
    (P := fun b _ ↦ ¬ b.1.HasWin .X ∧ ¬ b.1.HasWin .O) card_nonTerminalSlidingPosition
    NonTerminalSlidingPosition.equivBoardTurn (fun _ _ ↦ rfl)
    (fun b _ ↦ !fastHasWin b .X && !fastHasWin b .O) hQ
  have hc0 : Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer //
      (!fastHasWin (srBoard₀ uvp.1) .X && !fastHasWin (srBoard₀ uvp.1) .O) = true} = 36 := by
    decide
  have hc1 : Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer //
      (!fastHasWin (srBoard₁ uvp.1) .X && !fastHasWin (srBoard₁ uvp.1) .O) = true} = 56 := by
    decide
  rw [hc0, hc1] at hburn; omega

end Papers.arxiv_1607_04236
