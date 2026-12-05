module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1607_04236.Symmetry
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Second-Player Non-Win and Loop-Position Analysis

Constructive game-theoretic analysis showing that player `O` cannot force a win from the initial
Picaria position and that player `X` cannot force a win from any Loop position, formalized for
Urban Larsson and Israel Rocha, *Eternal Picaria* (`arXiv:1607.04236v1`).

## Main declarations
- **Fast orbit evaluators and bounded search**: `fastIsLoopPosition`, `fastIsLoopPosition_iff`,
  `fastIsDualLoopPosition`, `fastIsDualLoopPosition_iff`, `PicariaPosition.ReachesWithin`,
  `CanPreventWin.of_reachesWithin`.
- **Unified Loop/Dual-Loop defense and Dual-Loop cycle**: `loopDefenseStrategy`,
  `isLegalPositionalStrategy_loopDefenseStrategy`, `IsDualLoopPosition.exists_strategy_force_cycle`,
  `exists_strategy_force_cycle_dualLoopPosition`, `IsDualLoopPosition.canPreventWin_O`,
  `canPreventWin_O_dualLoopPosition`, `IsDualLoopPosition.not_canForceWin_X`,
  `IsLoopPosition.canPreventWin_X`, `IsLoopPosition.not_canForceWin_O`.
- **Second-player non-win from the initial position**: `posCenterXCornerO`, `posCenterXSideO`,
  `canForceWin_X_posCenterXSideO`, `canPreventWin_X_posCenterXCornerO`,
  `canPreventWin_X_initialPosition`, `not_canForceWin_O_initialPosition`.
- **Center-holding, center-leaving, and Loop draw**: `IsLoopPosition.holds_center_step`,
  `IsLoopPosition.holds_center_return`, `IsLoopPosition.canPreventWin_O_of_leave_center`,
  `IsLoopPosition.not_canForceWin_X_of_leave_center`,
  `IsLoopPosition.not_winsPlay_X_of_leaves_center`, `IsLoopPosition.canPreventWin_O`,
  `canPreventWin_O_loopPosition`, `IsLoopPosition.not_canForceWin_X`, `IsLoopPosition.isDraw`,
  `IsDualLoopPosition.isDraw`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 2.1 (Theorem 1): `posCenterXCornerO`, `posCenterXSideO`,
  `canForceWin_X_posCenterXSideO`, `canPreventWin_X_posCenterXCornerO`,
  `canPreventWin_X_initialPosition`, `not_canForceWin_O_initialPosition`.
- `arXiv:1607.04236v1`, Section 2.2 (Lemma 2): `loopDefenseStrategy`,
  `isLegalPositionalStrategy_loopDefenseStrategy`, `IsLoopPosition.holds_center_step`,
  `IsLoopPosition.holds_center_return`.
- `arXiv:1607.04236v1`, Section 2.2 (Lemma 3):
  `IsDualLoopPosition.exists_strategy_force_cycle`, `exists_strategy_force_cycle_dualLoopPosition`,
  `IsDualLoopPosition.canPreventWin_O`, `canPreventWin_O_dualLoopPosition`,
  `IsDualLoopPosition.not_canForceWin_X`, `IsLoopPosition.canPreventWin_X`,
  `IsLoopPosition.not_canForceWin_O`.
- `arXiv:1607.04236v1`, Section 2.2 (Lemma 4):
  `IsLoopPosition.canPreventWin_O_of_leave_center`,
  `IsLoopPosition.not_canForceWin_X_of_leave_center`,
  `IsLoopPosition.not_winsPlay_X_of_leaves_center`.
- `arXiv:1607.04236v1`, Section 2.2 (Theorem 5):
  `IsLoopPosition.canPreventWin_O`, `canPreventWin_O_loopPosition`,
  `IsLoopPosition.not_canForceWin_X`, `IsLoopPosition.isDraw`, `IsDualLoopPosition.isDraw`.
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Fast Orbit Evaluators and Early-Stopping Bounded Search -/
private def dihedral4List : List (DihedralGroup 4) :=
  [.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3]
private lemma mem_dihedral4List (g : DihedralGroup 4) : g ∈ dihedral4List := by revert g; decide
private def fastEqBoard (b₁ b₂ : PicariaBoard) : Bool :=
  b₁.cell (0, 0) == b₂.cell (0, 0) && b₁.cell (0, 1) == b₂.cell (0, 1) &&
  b₁.cell (0, 2) == b₂.cell (0, 2) && b₁.cell (1, 0) == b₂.cell (1, 0) &&
  b₁.cell (1, 1) == b₂.cell (1, 1) && b₁.cell (1, 2) == b₂.cell (1, 2) &&
  b₁.cell (2, 0) == b₂.cell (2, 0) && b₁.cell (2, 1) == b₂.cell (2, 1) &&
  b₁.cell (2, 2) == b₂.cell (2, 2)
private lemma fastEqBoard_iff (b₁ b₂ : PicariaBoard) : fastEqBoard b₁ b₂ = true ↔ b₁ = b₂ := by
  refine ⟨fun h ↦ PicariaBoard.ext (funext fun ⟨r, c⟩ ↦ ?_),
    fun h ↦ by subst h; simp [fastEqBoard]⟩
  simp only [fastEqBoard, Bool.and_eq_true, beq_iff_eq] at h; fin_cases r <;> fin_cases c <;> tauto
private def fastEqPos (p₁ p₂ : PicariaPosition) : Bool :=
  p₁.turn == p₂.turn && fastEqBoard p₁.board p₂.board
private lemma fastEqPos_iff (p₁ p₂ : PicariaPosition) : fastEqPos p₁ p₂ = true ↔ p₁ = p₂ := by
  rw [fastEqPos, Bool.and_eq_true, beq_iff_eq, fastEqBoard_iff, PicariaPosition.ext_iff, and_comm]
private def mkBoard3 (x₁ x₂ x₃ o₁ o₂ o₃ : PicariaCell) : PicariaBoard :=
  ⟨fun c ↦ if c == x₁ || c == x₂ || c == x₃ then some .X
    else if c == o₁ || c == o₂ || c == o₃ then some .O else none⟩
private def loopBoardFast : PicariaBoard := mkBoard3 (1, 1) (1, 2) (2, 0) (0, 2) (1, 0) (2, 2)
private def dualLoopBoardFast : PicariaBoard := mkBoard3 (0, 2) (1, 0) (2, 2) (1, 1) (1, 2) (2, 0)
private lemma loopBoardFast_eq : loopBoardFast = loopBoard := by
  apply PicariaBoard.ext; funext c; revert c; decide
private lemma dualLoopBoardFast_eq : dualLoopBoardFast = dualLoopBoard := by
  apply PicariaBoard.ext; funext c; revert c; decide

/-- Fast computable Boolean check for `IsLoopPosition pos` avoiding `Finset` overhead. -/
def fastIsLoopPosition (pos : PicariaPosition) : Bool := pos.turn == .X &&
  ([.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3] : List (DihedralGroup 4)).any fun g ↦
    pos.board.cell (g • (1, 1)) == some .X && pos.board.cell (g • (1, 2)) == some .X &&
    pos.board.cell (g • (2, 0)) == some .X && pos.board.cell (g • (0, 2)) == some .O &&
    pos.board.cell (g • (1, 0)) == some .O && pos.board.cell (g • (2, 2)) == some .O &&
    pos.board.cell (g • (0, 0)) == none && pos.board.cell (g • (0, 1)) == none &&
    pos.board.cell (g • (2, 1)) == none
private lemma loopBoard_cells : loopBoard.cell (0, 0) = none ∧ loopBoard.cell (0, 1) = none ∧
    loopBoard.cell (0, 2) = some .O ∧ loopBoard.cell (1, 0) = some .O ∧
    loopBoard.cell (1, 1) = some .X ∧ loopBoard.cell (1, 2) = some .X ∧
    loopBoard.cell (2, 0) = some .X ∧ loopBoard.cell (2, 1) = none ∧
    loopBoard.cell (2, 2) = some .O := by decide

/-- Equivalence between `fastIsLoopPosition` and `IsLoopPosition`. -/
theorem fastIsLoopPosition_iff (pos : PicariaPosition) :
    fastIsLoopPosition pos = true ↔ IsLoopPosition pos := by
  rcases loopBoard_cells with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  rw [fastIsLoopPosition, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, isLoopPosition_iff]
  constructor
  · rintro ⟨ht, g, _, hcells⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hcells
    refine ⟨g, PicariaPosition.ext (PicariaBoard.ext (funext fun c ↦ ?_)) ht.symm⟩
    rw [PicariaPosition.board_smul, board_loopPosition, PicariaBoard.cell_smul,
      ← smul_inv_smul g c]; set c' := g⁻¹ • c; rw [inv_smul_smul]
    rcases c' with ⟨r, col⟩; fin_cases r <;> fin_cases col <;> simp_all
  · rintro ⟨g, rfl⟩; exact ⟨rfl, g, mem_dihedral4List g, by
      simp [PicariaBoard.cell_smul, inv_smul_smul, h00, h01, h02, h10, h11, h12, h20, h21, h22]⟩

/-- Fast computable Boolean check for `IsDualLoopPosition pos` avoiding `Finset` overhead. -/
def fastIsDualLoopPosition (pos : PicariaPosition) : Bool := pos.turn == .O &&
  ([.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3] : List (DihedralGroup 4)).any fun g ↦
    pos.board.cell (g • (1, 1)) == some .O && pos.board.cell (g • (1, 2)) == some .O &&
    pos.board.cell (g • (2, 0)) == some .O && pos.board.cell (g • (0, 2)) == some .X &&
    pos.board.cell (g • (1, 0)) == some .X && pos.board.cell (g • (2, 2)) == some .X &&
    pos.board.cell (g • (0, 0)) == none && pos.board.cell (g • (0, 1)) == none &&
    pos.board.cell (g • (2, 1)) == none
private lemma dualLoopBoard_cells :
    dualLoopBoard.cell (0, 0) = none ∧ dualLoopBoard.cell (0, 1) = none ∧
    dualLoopBoard.cell (0, 2) = some .X ∧ dualLoopBoard.cell (1, 0) = some .X ∧
    dualLoopBoard.cell (1, 1) = some .O ∧ dualLoopBoard.cell (1, 2) = some .O ∧
    dualLoopBoard.cell (2, 0) = some .O ∧ dualLoopBoard.cell (2, 1) = none ∧
    dualLoopBoard.cell (2, 2) = some .X := by decide

/-- Equivalence between `fastIsDualLoopPosition` and `IsDualLoopPosition`. -/
theorem fastIsDualLoopPosition_iff (pos : PicariaPosition) :
    fastIsDualLoopPosition pos = true ↔ IsDualLoopPosition pos := by
  rcases dualLoopBoard_cells with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  rw [fastIsDualLoopPosition, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    isDualLoopPosition_iff]; constructor
  · rintro ⟨ht, g, _, hcells⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hcells
    refine ⟨g, PicariaPosition.ext (PicariaBoard.ext (funext fun c ↦ ?_)) ht.symm⟩
    rw [PicariaPosition.board_smul, board_dualLoopPosition, PicariaBoard.cell_smul,
      ← smul_inv_smul g c]; set c' := g⁻¹ • c; rw [inv_smul_smul]
    rcases c' with ⟨r, col⟩; fin_cases r <;> fin_cases col <;> simp_all
  · rintro ⟨g, rfl⟩; exact ⟨rfl, g, mem_dihedral4List g, by
      simp [PicariaBoard.cell_smul, inv_smul_smul, h00, h01, h02, h10, h11, h12, h20, h21, h22]⟩

namespace PicariaPosition
/-- Bounded-horizon computable minimax predicate with early stopping at `P`: player `q` forces
either a win or a non-terminal position satisfying `P` within at most `k` plies. -/
def ReachesWithin (q : PicariaPlayer) (P : PicariaPosition → Prop)
    [DecidablePred P] : ℕ → PicariaPosition → Bool
  | 0, pos => if fastHasWin pos.board .X || fastHasWin pos.board .O then
      fastHasWin pos.board q && !fastHasWin pos.board q.opp else decide (P pos)
  | k + 1, pos => if fastHasWin pos.board .X || fastHasWin pos.board .O then
      fastHasWin pos.board q && !fastHasWin pos.board q.opp else if decide (P pos) then true
    else if pos.turn == q then (fastMoves pos).any (fun pos' ↦ pos'.ReachesWithin q P k)
    else (fastMoves pos).all (fun pos' ↦ pos'.ReachesWithin q P k)
end PicariaPosition

/-- If `ReachesWithin q P k s₀ = true` and `P` implies `CanPreventWin q` on well-formed
non-terminal positions, then `CanPreventWin q s₀`. -/
theorem CanPreventWin.of_reachesWithin {q : PicariaPlayer} {P : PicariaPosition → Prop}
    [DecidablePred P] {k : ℕ} {s₀ : PicariaPosition} (hs₀ : s₀.IsWellFormed)
    (hr : s₀.ReachesWithin q P k = true)
    (hP : ∀ pos, pos.IsWellFormed → ¬ pos.IsTerminal → P pos → CanPreventWin q pos) :
    CanPreventWin q s₀ := by induction k generalizing s₀ with
  | zero =>
    unfold PicariaPosition.ReachesWithin at hr; split_ifs at hr with ht
    · exact CanPreventWin.of_winsPosition ((fastWinsPosition_iff s₀ q).mp hr)
    · exact hP s₀ hs₀ ((fastIsTerminal_iff s₀).not.mp ht) (decide_eq_true_eq.mp hr)
  | succ k ih =>
    unfold PicariaPosition.ReachesWithin at hr
    by_cases ht : (fastHasWin s₀.board .X || fastHasWin s₀.board .O) = true
    · simp only [ht, ↓reduceIte] at hr
      exact CanPreventWin.of_winsPosition ((fastWinsPosition_iff s₀ q).mp hr)
    · have hnt : ¬ s₀.IsTerminal := (fastIsTerminal_iff s₀).not.mp ht
      by_cases hPs₀ : decide (P s₀) = true
      · exact hP s₀ hs₀ hnt (decide_eq_true_eq.mp hPs₀)
      · by_cases hturn : s₀.turn = q
        · simp only [ht, hPs₀, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hturn] at hr
          rcases List.any_eq_true.mp hr with ⟨pos', hmem, hr'⟩
          have hm := mem_fastMoves_iff.mp hmem
          exact CanPreventWin.step_self hs₀ hnt hturn hm (ih (hs₀.of_isLegalMove hm) hr')
        · simp only [ht, hPs₀, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hturn] at hr
          have hturn' : s₀.turn = q.opp := by cases q <;> cases h : s₀.turn <;> simp_all
          exact CanPreventWin.step_opp hs₀ hnt hturn' fun pos' hm ↦
            ih (hs₀.of_isLegalMove hm) (List.all_eq_true.mp hr pos' (mem_fastMoves_iff.mpr hm))

/-! ### Unified Positional Defense Strategy for Loop and Dual-Loop Orbits -/
private def slidePos (pos : PicariaPosition) (u v : PicariaCell) : PicariaPosition :=
  ⟨pos.board.slide u v pos.turn, pos.turn.opp⟩
private def loopPosFast : PicariaPosition := ⟨loopBoardFast, .X⟩
private def dualLoopPosFast : PicariaPosition := ⟨dualLoopBoardFast, .O⟩
private lemma loopPosFast_eq : loopPosFast = loopPosition :=
  PicariaPosition.ext loopBoardFast_eq rfl
private lemma dualLoopPosFast_eq : dualLoopPosFast = dualLoopPosition :=
  PicariaPosition.ext dualLoopBoardFast_eq rfl
private def loopDefenseCanonPairs : List (PicariaPosition × PicariaPosition) :=
  let dl1X := slidePos dualLoopPosFast (1, 2) (0, 1)
  let dl2AO := slidePos dl1X (1, 0) (2, 1); let dl2BO := slidePos dl1X (2, 2) (2, 1)
  let lpAO := slidePos loopPosFast (1, 2) (2, 1); let lpBO := slidePos loopPosFast (1, 2) (0, 1)
  let lpBX := slidePos lpBO (1, 0) (2, 1); let lpCO := slidePos loopPosFast (2, 0) (2, 1)
  let lpCX := slidePos lpCO (0, 2) (0, 1); let lpApO := slidePos loopPosFast (1, 1) (0, 1)
  let lpBpO := slidePos loopPosFast (1, 1) (2, 1); let lpCpO := slidePos loopPosFast (1, 1) (0, 0)
  let lpCpX := slidePos lpCpO (1, 0) (1, 1)
  [ (dualLoopPosFast, dl1X), (dl2AO, slidePos dl2AO (0, 1) (1, 2)),
    (dl2BO, slidePos dl2BO (0, 1) (1, 2)), (lpAO, slidePos lpAO (0, 2) (1, 2)), (lpBO, lpBX),
    (slidePos lpBX (0, 1) (1, 2), slidePos (slidePos lpBX (0, 1) (1, 2)) (2, 1) (1, 0)),
    (slidePos lpBX (1, 1) (1, 2), slidePos (slidePos lpBX (1, 1) (1, 2)) (2, 2) (1, 1)),
    (lpCO, lpCX),
    (slidePos lpCX (2, 1) (2, 0), slidePos (slidePos lpCX (2, 1) (2, 0)) (0, 1) (0, 2)),
    (slidePos lpCX (1, 1) (0, 0), slidePos (slidePos lpCX (1, 1) (0, 0)) (2, 2) (1, 1)),
    (slidePos lpCX (1, 1) (0, 2), slidePos (slidePos lpCX (1, 1) (0, 2)) (1, 0) (1, 1)),
    (lpApO, slidePos lpApO (0, 2) (1, 1)), (lpBpO, slidePos lpBpO (0, 2) (1, 1)), (lpCpO, lpCpX),
    (slidePos lpCpX (0, 0) (0, 1), slidePos (slidePos lpCpX (0, 0) (0, 1)) (2, 2) (2, 1)),
    (slidePos lpCpX (0, 0) (1, 0), slidePos (slidePos lpCpX (0, 0) (1, 0)) (0, 2) (0, 1)) ]

/-- Unified computable positional strategy for player `O` defending all Loop and Dual-Loop
positions by taking immediate winning moves when available and otherwise conjugating the explicit
canonical response table across `DihedralGroup 4`. -/
def loopDefenseStrategy : PicariaPositionalStrategy := fun pos ↦ if pos.turn == .O then
  match (fastMoves pos).find? (fun p ↦ fastHasWin p.board .O) with
  | some pWin => pWin
  | none =>
    let mkB (x₁ x₂ x₃ o₁ o₂ o₃ : PicariaCell) : PicariaBoard :=
      ⟨fun c ↦ if c == x₁ || c == x₂ || c == x₃ then some .X
        else if c == o₁ || c == o₂ || c == o₃ then some .O else none⟩
    let sl (p : PicariaPosition) (u v : PicariaCell) : PicariaPosition :=
      ⟨p.board.slide u v p.turn, p.turn.opp⟩
    let lp : PicariaPosition := ⟨mkB (1, 1) (1, 2) (2, 0) (0, 2) (1, 0) (2, 2), .X⟩
    let dl : PicariaPosition := ⟨mkB (0, 2) (1, 0) (2, 2) (1, 1) (1, 2) (2, 0), .O⟩
    let dl1X := sl dl (1, 2) (0, 1); let dl2AO := sl dl1X (1, 0) (2, 1)
    let dl2BO := sl dl1X (2, 2) (2, 1); let lpAO := sl lp (1, 2) (2, 1)
    let lpBO := sl lp (1, 2) (0, 1); let lpBX := sl lpBO (1, 0) (2, 1)
    let lpCO := sl lp (2, 0) (2, 1); let lpCX := sl lpCO (0, 2) (0, 1)
    let lpApO := sl lp (1, 1) (0, 1); let lpBpO := sl lp (1, 1) (2, 1)
    let lpCpO := sl lp (1, 1) (0, 0); let lpCpX := sl lpCpO (1, 0) (1, 1)
    let tbl : List (PicariaPosition × PicariaPosition) :=
      [ (dl, dl1X), (dl2AO, sl dl2AO (0, 1) (1, 2)), (dl2BO, sl dl2BO (0, 1) (1, 2)),
        (lpAO, sl lpAO (0, 2) (1, 2)), (lpBO, lpBX),
        (sl lpBX (0, 1) (1, 2), sl (sl lpBX (0, 1) (1, 2)) (2, 1) (1, 0)),
        (sl lpBX (1, 1) (1, 2), sl (sl lpBX (1, 1) (1, 2)) (2, 2) (1, 1)), (lpCO, lpCX),
        (sl lpCX (2, 1) (2, 0), sl (sl lpCX (2, 1) (2, 0)) (0, 1) (0, 2)),
        (sl lpCX (1, 1) (0, 0), sl (sl lpCX (1, 1) (0, 0)) (2, 2) (1, 1)),
        (sl lpCX (1, 1) (0, 2), sl (sl lpCX (1, 1) (0, 2)) (1, 0) (1, 1)),
        (lpApO, sl lpApO (0, 2) (1, 1)), (lpBpO, sl lpBpO (0, 2) (1, 1)), (lpCpO, lpCpX),
        (sl lpCpX (0, 0) (0, 1), sl (sl lpCpX (0, 0) (0, 1)) (2, 2) (2, 1)),
        (sl lpCpX (0, 0) (1, 0), sl (sl lpCpX (0, 0) (1, 0)) (0, 2) (0, 1)) ]
    let eqP (p₁ p₂ : PicariaPosition) : Bool :=
      let c₁ := p₁.board.cell; let c₂ := p₂.board.cell
      p₁.turn == p₂.turn && (c₁ (0, 0) == c₂ (0, 0) && c₁ (0, 1) == c₂ (0, 1) &&
        c₁ (0, 2) == c₂ (0, 2) && c₁ (1, 0) == c₂ (1, 0) && c₁ (1, 1) == c₂ (1, 1) &&
        c₁ (1, 2) == c₂ (1, 2) && c₁ (2, 0) == c₂ (2, 0) && c₁ (2, 1) == c₂ (2, 1) &&
        c₁ (2, 2) == c₂ (2, 2))
    let gs : List (DihedralGroup 4) := [.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3]
    match tbl.findSome? (fun p ↦
        (gs.find? (fun g ↦ eqP (g • p.1) pos)).map (fun g ↦ g • p.2)) with
    | some pNext => pNext | none => (fastMoves pos).headD pos
  else (fastMoves pos).headD pos

private lemma canonPairs_all_legal :
    loopDefenseCanonPairs.all (fun p ↦ decide (p.2 ∈ fastMoves p.1)) = true := by decide
private lemma findSome_table_isLegalMove {tbl : List (PicariaPosition × PicariaPosition)}
    (htbl : ∀ p ∈ tbl, p.1.IsLegalMove p.2) {pos dst : PicariaPosition}
    (h : tbl.findSome? (fun p ↦
      (dihedral4List.find? (fun g ↦ fastEqPos (g • p.1) pos)).map (fun g ↦ g • p.2)) = some dst) :
    pos.IsLegalMove dst := by induction tbl with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.findSome?_cons] at h
    cases hf : dihedral4List.find? (fun g ↦ fastEqPos (g • hd.1) pos) with
    | some g =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hfg := List.find?_some (p := fun g ↦ fastEqPos (g • hd.1) pos) hf
      rw [← (fastEqPos_iff _ _).mp hfg, ← h, PicariaPosition.isLegalMove_smul_iff]
      exact htbl hd List.mem_cons_self
    | none => simp only [hf, Option.map_none] at h
              exact ih (fun p hp ↦ htbl p (List.mem_cons_of_mem _ hp)) h
private lemma headD_fastMoves_isLegal {pos : PicariaPosition}
    (hwf : pos.IsWellFormed) (ht : ¬ pos.IsTerminal) :
    pos.IsLegalMove ((fastMoves pos).headD pos) := by
  obtain ⟨pos', hm⟩ := hwf.exists_isLegalMove ht
  have hmem : pos' ∈ fastMoves pos := mem_fastMoves_iff.mpr hm; cases hfm : fastMoves pos with
  | nil => rw [hfm] at hmem; cases hmem
  | cons hd tl => exact mem_fastMoves_iff.mp (by rw [hfm]; exact List.mem_cons_self)

/-- The positional defense strategy `loopDefenseStrategy` is legal for player `O` on all
well-formed non-terminal `O`-turn positions. -/
theorem isLegalPositionalStrategy_loopDefenseStrategy :
    IsLegalPositionalStrategy .O loopDefenseStrategy := by
  intro cur hwf ht hturn; unfold loopDefenseStrategy; simp only [beq_iff_eq.mpr hturn, ↓reduceIte]
  cases hwin : (fastMoves cur).find? (fun p ↦ fastHasWin p.board .O) with
  | some pWin => exact mem_fastMoves_iff.mp (List.mem_of_find?_eq_some hwin)
  | none =>
    dsimp only; change cur.IsLegalMove (match loopDefenseCanonPairs.findSome? (fun p ↦
        (dihedral4List.find? (fun g ↦ fastEqPos (g • p.1) cur)).map (fun g ↦ g • p.2)) with
      | some pNext => pNext | none => (fastMoves cur).headD cur)
    cases hlk : loopDefenseCanonPairs.findSome? (fun p ↦
        (dihedral4List.find? (fun g ↦ fastEqPos (g • p.1) cur)).map (fun g ↦ g • p.2)) with
    | some pNext =>
      refine findSome_table_isLegalMove (fun p hp ↦ mem_fastMoves_iff.mp ?_) hlk
      exact decide_eq_true_eq.mp (List.all_eq_true.mp canonPairs_all_legal p hp)
    | none => exact headD_fastMoves_isLegal hwf ht

private lemma valid_and_follows_loopDefense {s₀ : PicariaPosition} (hs₀ : s₀.IsWellFormed)
    {τX : PicariaStrategy} (hτ : IsLegalStrategy .X τX) :
    IsValidPlayFrom s₀ (jointPlay s₀ τX loopDefenseStrategy.toStrategy) ∧
      FollowsPositionalStrategy .O loopDefenseStrategy
        (jointPlay s₀ τX loopDefenseStrategy.toStrategy) := ⟨isValidPlayFrom_jointPlay hs₀ hτ
  (isLegalStrategy_toStrategy_iff.mpr isLegalPositionalStrategy_loopDefenseStrategy),
  followsStrategy_toStrategy_iff.mp
    (followsStrategy_O_jointPlay s₀ τX loopDefenseStrategy.toStrategy)⟩
private def inCanonOrbit (pos : PicariaPosition) : Bool :=
  loopDefenseCanonPairs.any (fun p ↦ dihedral4List.any (fun g ↦ fastEqPos (g • p.1) pos))
private lemma canon16_equivariant_check :
    loopDefenseCanonPairs.all (fun p ↦ dihedral4List.all (fun g ↦
      fastEqPos (loopDefenseStrategy (g • p.1)) (g • loopDefenseStrategy p.1))) = true := by decide
private lemma loopDefenseStrategy_smul_of_inCanonOrbit {pos : PicariaPosition}
    (h : inCanonOrbit pos = true) (g : DihedralGroup 4) :
    loopDefenseStrategy (g • pos) = g • loopDefenseStrategy pos := by
  simp only [inCanonOrbit, List.any_eq_true, fastEqPos_iff] at h; rcases h with ⟨p, hp, g₀, _, rfl⟩
  have h1 := List.all_eq_true.mp canon16_equivariant_check p hp
  have hg₀ := (fastEqPos_iff _ _).mp (List.all_eq_true.mp h1 g₀ (mem_dihedral4List g₀))
  have hgg₀ := (fastEqPos_iff _ _).mp (List.all_eq_true.mp h1 (g * g₀) (mem_dihedral4List _))
  rw [← mul_smul, hgg₀, mul_smul, ← hg₀]
private lemma winsPosition_loopDefenseStrategy_smul {pos : PicariaPosition}
    (hwf : pos.IsWellFormed) (ht : ¬ pos.IsTerminal) (hturn : pos.turn = .O)
    (hw : (loopDefenseStrategy pos).WinsPosition .O) (g : DihedralGroup 4) :
    (loopDefenseStrategy (g • pos)).WinsPosition .O := by
  have hm₀ := isLegalPositionalStrategy_loopDefenseStrategy pos hwf ht hturn
  have hmemg : g • loopDefenseStrategy pos ∈ fastMoves (g • pos) :=
    mem_fastMoves_iff.mpr ((PicariaPosition.isLegalMove_smul_iff g _ _).mpr hm₀)
  have hwing : fastHasWin (g • loopDefenseStrategy pos).board .O = true :=
    (fastHasWin_iff _ .O).mpr ((PicariaBoard.hasWin_smul_iff g _ .O).mpr hw.1)
  cases hfind : (fastMoves (g • pos)).find? (fun p ↦ fastHasWin p.board .O) with
  | none => exact (List.find?_eq_none.mp hfind _ hmemg hwing).elim
  | some pWin =>
    have hdef : loopDefenseStrategy (g • pos) = pWin := by
      unfold loopDefenseStrategy
      have hgt : ((g • pos).turn == .O) = true := beq_iff_eq.mpr (by simpa using hturn)
      simp only [hgt, ↓reduceIte, hfind]
    rw [hdef]; have hmWin := mem_fastMoves_iff.mp (List.mem_of_find?_eq_some hfind)
    have hwfWin := ((PicariaPosition.isWellFormed_smul_iff g pos).mpr hwf).of_isLegalMove hmWin
    have htX : pWin.turn = .X := by rw [hmWin.2.1, PicariaPosition.turn_smul, hturn]; rfl
    have hfw := List.find?_some (p := fun (p : PicariaPosition) ↦ fastHasWin p.board .O) hfind
    refine ⟨(fastHasWin_iff _ .O).mp hfw, ?_⟩; rw [PicariaPlayer.opp_O, ← htX]; exact hwfWin.1
private lemma not_isTerminal_of_fast_false {pos : PicariaPosition}
    (hnX : fastHasWin pos.board .X = false) (hnO : fastHasWin pos.board .O = false) :
    ¬ pos.IsTerminal := by
  rw [PicariaPosition.isTerminal_iff]; push Not
  exact ⟨(fastHasWin_iff _ .X).not.mp (Bool.eq_false_iff.mp hnX),
    (fastHasWin_iff _ .O).not.mp (Bool.eq_false_iff.mp hnO)⟩
private def SimO (P : ℕ → PicariaPosition → Bool) : ℕ → PicariaPosition → Bool
  | 0, pos => (fastHasWin pos.board .O && !fastHasWin pos.board .X) || P 0 pos
  | k + 1, pos => !fastHasWin pos.board .X &&
    if fastHasWin pos.board .O then true else if P (k + 1) pos then true
    else if pos.turn == .X then (fastMoves pos).all (fun pos' ↦ SimO P k pos')
    else let pos' := loopDefenseStrategy pos
      (fastHasWin pos'.board .O && !fastHasWin pos'.board .X) ||
        (inCanonOrbit pos && SimO P k pos')
private lemma simO_sound {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π)
    {P : ℕ → PicariaPosition → Bool} {k : ℕ} {pos : PicariaPosition} {t : ℕ}
    {g : DihedralGroup 4} (ht_eq : π t = g • pos) (hsim : SimO P k pos = true) :
    WinsPlay .O π ∨ ∃ d ≤ k, ∃ q, P (k - d) q = true ∧ π (t + d) = g • q := by
  induction k generalizing t pos with
  | zero =>
    unfold SimO at hsim; rw [Bool.or_eq_true] at hsim; rcases hsim with hw | hp
    · exact Or.inl ⟨t, ht_eq ▸ (PicariaPosition.winsPosition_smul_iff g pos .O).mpr
        ((fastWinsPosition_iff pos .O).mp hw)⟩
    · exact Or.inr ⟨0, Nat.le_refl 0, pos, hp, by simpa using ht_eq⟩
  | succ k ih =>
    unfold SimO at hsim; rw [Bool.and_eq_true, Bool.not_eq_true'] at hsim
    rcases hsim with ⟨hnX_b, hrest⟩
    have hnX : ¬ pos.board.HasWin .X := (fastHasWin_iff _ .X).not.mp (Bool.eq_false_iff.mp hnX_b)
    by_cases hwO_b : fastHasWin pos.board .O = true
    · exact Or.inl ⟨t, ht_eq ▸ (PicariaPosition.winsPosition_smul_iff g pos .O).mpr
        ⟨(fastHasWin_iff pos.board .O).mp hwO_b, hnX⟩⟩
    · have hnt_pos := not_isTerminal_of_fast_false hnX_b (Bool.eq_false_iff.mpr hwO_b)
      have hnt_π := ht_eq ▸ (PicariaPosition.isTerminal_smul_iff g pos).not.mpr hnt_pos
      by_cases hP_now : P (k + 1) pos = true
      · exact Or.inr ⟨0, Nat.zero_le _, pos, hP_now, by simpa using ht_eq⟩
      · by_cases hturn : pos.turn = .X
        · simp only [hwO_b, hP_now, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hturn] at hrest
          have hm : pos.IsLegalMove (g⁻¹ • π (t + 1)) :=
            (PicariaPosition.isLegalMove_smul_iff g pos (g⁻¹ • π (t + 1))).mp
              (by simpa [smul_inv_smul] using (ht_eq ▸ hπ.2.2 t hnt_π))
          have hsim' := List.all_eq_true.mp hrest (g⁻¹ • π (t + 1)) (mem_fastMoves_iff.mpr hm)
          rcases ih (t := t + 1) (pos := g⁻¹ • π (t + 1)) (by simp [smul_inv_smul]) hsim' with
            hw | ⟨d, hd, q, hPq, hπd⟩
          · exact Or.inl hw
          · exact Or.inr ⟨d + 1, Nat.succ_le_succ hd, q,
              by simpa [Nat.succ_sub_succ_eq_sub] using hPq,
              by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hπd⟩
        · have hturnO : pos.turn = .O := by cases h : pos.turn <;> simp_all
          simp only [hwO_b, hP_now, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne hturn] at hrest
          have hstepO : π (t + 1) = loopDefenseStrategy (g • pos) :=
            (hfO t hnt_π (by rw [ht_eq, PicariaPosition.turn_smul, hturnO])).trans
              (congrArg loopDefenseStrategy ht_eq)
          have hwf_pos :=
            (PicariaPosition.isWellFormed_smul_iff g pos).mp (ht_eq ▸ hπ.isWellFormed hstart t)
          rw [Bool.or_eq_true] at hrest; rcases hrest with hw_next | hcanon
          · exact Or.inl ⟨t + 1, hstepO ▸ winsPosition_loopDefenseStrategy_smul hwf_pos
              hnt_pos hturnO ((fastWinsPosition_iff _ .O).mp hw_next) g⟩
          · rw [Bool.and_eq_true] at hcanon; rcases hcanon with ⟨hc_orb, hsim'⟩
            have hstep' := hstepO.trans (loopDefenseStrategy_smul_of_inCanonOrbit hc_orb g)
            rcases ih (t := t + 1) hstep' hsim' with hw | ⟨d, hd, q, hPq, hπd⟩
            · exact Or.inl hw
            · exact Or.inr ⟨d + 1, Nat.succ_le_succ hd, q,
                by simpa [Nat.succ_sub_succ_eq_sub] using hPq,
                by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hπd⟩

/-! ### Dual-Loop 4-Ply Cycle and Color-Swap Consequence on Loop -/
private lemma simO_dualLoop_check :
    SimO (fun r q ↦ (r == 1) && fastEqPos q dualLoopPosFast) 5 dualLoopPosFast = true := by decide
private lemma dualLoop_step_at {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π) {t : ℕ} {s : PicariaPosition}
    (hs : IsDualLoopPosition s) (ht_eq : π t = s) : WinsPlay .O π ∨ π (t + 4) = s := by
  rcases hs with ⟨g, rfl⟩
  have ht_fast : π t = g • dualLoopPosFast := by rw [dualLoopPosFast_eq, ht_eq]
  rcases simO_sound hstart hπ hfO ht_fast simO_dualLoop_check with hw | ⟨d, hd, q, hPq, hπd⟩
  · exact Or.inl hw
  · simp only [Bool.and_eq_true, beq_iff_eq, fastEqPos_iff] at hPq; rcases hPq with ⟨hdr, rfl⟩
    obtain rfl : d = 4 := by omega
    exact Or.inr (by simpa [dualLoopPosFast_eq] using hπd)
private lemma dualLoop_cycle_from {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π)
    {m : ℕ} {s : PicariaPosition} (hs : IsDualLoopPosition s) (hm_eq : π m = s) :
    WinsPlay .O π ∨ ∀ k : ℕ, π (m + 4 * k) = s := by
  have hall : ∀ k : ℕ, WinsPlay .O π ∨ π (m + 4 * k) = s := fun k ↦ by induction k with
    | zero => exact Or.inr (by simpa using hm_eq)
    | succ k ih => exact ih.elim Or.inl fun hk ↦
        (dualLoop_step_at hstart hπ hfO hs hk).imp_right (by simp [Nat.mul_succ, Nat.add_assoc])
  classical
  exact if hw : WinsPlay .O π then Or.inl hw else Or.inr fun k ↦ (hall k).resolve_left hw
private lemma not_winsPlay_X_of_dualLoop_at {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π)
    {m : ℕ} (hs : IsDualLoopPosition (π m)) : ¬ WinsPlay .X π := by
  rcases dualLoop_cycle_from hstart hπ hfO hs rfl with hwO | hcyc
  · exact fun hwX ↦ hπ.not_winsPlay_X_and_O ⟨hwX, hwO⟩
  · rintro ⟨n, hwinX⟩
    have hstut := hπ.eq_of_isTerminal_le hwinX.isTerminal (by omega : n ≤ m + 4 * n)
    exact hs.not_isTerminal ((hcyc n).symm.trans hstut ▸ hwinX.isTerminal)

/-- From any Dual-Loop position `s₀`, player `O` has a legal positional strategy forcing either
an `O` win or an exact return to `s₀` every `4` plies against every legal `X` strategy. -/
theorem IsDualLoopPosition.exists_strategy_force_cycle {s₀ : PicariaPosition}
    (hs₀ : IsDualLoopPosition s₀) :
    ∃ σO : PicariaPositionalStrategy, IsLegalPositionalStrategy .O σO ∧
      ∀ τX : PicariaStrategy, IsLegalStrategy .X τX →
        WinsPlay .O (jointPlay s₀ τX σO.toStrategy) ∨
          ∀ k : ℕ, jointPlay s₀ τX σO.toStrategy (4 * k) = s₀ := by
  refine ⟨loopDefenseStrategy, isLegalPositionalStrategy_loopDefenseStrategy, fun τX hτ ↦ ?_⟩
  rcases valid_and_follows_loopDefense hs₀.isWellFormed hτ with ⟨hvalid, hfO⟩
  simpa using dualLoop_cycle_from hs₀.isWellFormed hvalid hfO hs₀ (jointPlay_zero _ _ _)

/-- From the canonical `dualLoopPosition`, player `O` has a legal positional strategy forcing
either an `O` win or an exact `4`-ply cycle returning to `dualLoopPosition`. -/
theorem exists_strategy_force_cycle_dualLoopPosition :
    ∃ σO : PicariaPositionalStrategy, IsLegalPositionalStrategy .O σO ∧
      ∀ τX : PicariaStrategy, IsLegalStrategy .X τX →
        WinsPlay .O (jointPlay dualLoopPosition τX σO.toStrategy) ∨
          ∀ k : ℕ, jointPlay dualLoopPosition τX σO.toStrategy (4 * k) = dualLoopPosition :=
  isDualLoopPosition_dualLoopPosition.exists_strategy_force_cycle

/-- From any Dual-Loop position, player `O` can prevent player `X` from winning. -/
theorem IsDualLoopPosition.canPreventWin_O {s₀ : PicariaPosition}
    (hs₀ : IsDualLoopPosition s₀) : CanPreventWin .O s₀ := by
  refine ⟨loopDefenseStrategy.toStrategy,
    isLegalStrategy_toStrategy_iff.mpr isLegalPositionalStrategy_loopDefenseStrategy,
    fun τX hτ ↦ ?_⟩
  rw [jointPlayFor_O]; rcases valid_and_follows_loopDefense hs₀.isWellFormed hτ with ⟨hvalid, hfO⟩
  exact not_winsPlay_X_of_dualLoop_at hs₀.isWellFormed hvalid hfO (m := 0)
    ((jointPlay_zero s₀ τX loopDefenseStrategy.toStrategy).symm ▸ hs₀)

/-- Player `O` can prevent player `X` from winning from the canonical `dualLoopPosition`. -/
theorem canPreventWin_O_dualLoopPosition : CanPreventWin .O dualLoopPosition :=
  isDualLoopPosition_dualLoopPosition.canPreventWin_O

/-- Player `X` cannot force a win from any Dual-Loop position. -/
theorem IsDualLoopPosition.not_canForceWin_X {s₀ : PicariaPosition}
    (hs₀ : IsDualLoopPosition s₀) : ¬ CanForceWin .X s₀ := hs₀.canPreventWin_O.not_canForceWin

/-- By phase-two color-swap duality, player `X` can prevent player `O` from winning from any
Loop position. -/
theorem IsLoopPosition.canPreventWin_X {s₀ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) : CanPreventWin .X s₀ :=
  (canPreventWin_swapColors_iff hs₀.isSlidingPhase (q := .X)).mp
    (isDualLoopPosition_swapColors_iff.mpr hs₀).canPreventWin_O

/-- Player `O` cannot force a win from any Loop position. -/
theorem IsLoopPosition.not_canForceWin_O {s₀ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) : ¬ CanForceWin .O s₀ := hs₀.canPreventWin_X.not_canForceWin

/-! ### Second-Player Non-Win from the Initial Position -/
/-- Post-opening position with `X` at the center `(1, 1)`, `O` at the corner `(0, 2)`, and `X`
to move. -/
def posCenterXCornerO : PicariaPosition := ⟨PicariaBoard.ofSets {(1, 1)} {(0, 2)}, .X⟩

/-- Post-opening position with `X` at the center `(1, 1)`, `O` at the side midpoint `(1, 2)`,
and `X` to move. -/
def posCenterXSideO : PicariaPosition := ⟨PicariaBoard.ofSets {(1, 1)} {(1, 2)}, .X⟩

private def posCenterX : PicariaPosition := ⟨emptyBoard.place centerCell .X, .O⟩
private lemma posCenterX_mem : posCenterX ∈ fastMoves initialPosition := by decide
private lemma posCenterXCornerO_mem : posCenterXCornerO ∈ fastMoves posCenterX := by decide
private lemma posCenterXSideO_mem : posCenterXSideO ∈ fastMoves posCenterX := by decide
private lemma isWellFormed_posCenterX : posCenterX.IsWellFormed :=
  PicariaPosition.isWellFormed_initialPosition.of_isLegalMove (mem_fastMoves_iff.mp posCenterX_mem)
private lemma isWellFormed_posCenterXCornerO : posCenterXCornerO.IsWellFormed :=
  isWellFormed_posCenterX.of_isLegalMove (mem_fastMoves_iff.mp posCenterXCornerO_mem)
private lemma isWellFormed_posCenterXSideO : posCenterXSideO.IsWellFormed :=
  isWellFormed_posCenterX.of_isLegalMove (mem_fastMoves_iff.mp posCenterXSideO_mem)
private def posSideStep1 : PicariaPosition := ⟨posCenterXSideO.board.place (2, 0) .X, .O⟩
private def posSideStep2Block : PicariaPosition := ⟨posSideStep1.board.place (0, 2) .O, .X⟩
private def posSideStep3 : PicariaPosition := ⟨posSideStep2Block.board.place (2, 2) .X, .O⟩
private lemma posSideStep1_mem : posSideStep1 ∈ fastMoves posCenterXSideO := by decide
private lemma posSideStep3_mem : posSideStep3 ∈ fastMoves posSideStep2Block := by decide
private lemma posSideStep1_nonblock_lose :
    ((fastMoves posSideStep1).filter (fun p ↦ !fastEqPos p posSideStep2Block)).all
      (fun p ↦ !(p.ForcesWithin .O (fun _ ↦ True) 1)) = true := by decide
private lemma posSideStep3_forces_false :
    posSideStep3.ForcesWithin .O (fun _ ↦ True) 4 = false := by decide

/-- Player `X` can force a win from `posCenterXSideO` (when `O` replies to the center opening on
a side midpoint). -/
theorem canForceWin_X_posCenterXSideO : CanForceWin .X posCenterXSideO := by
  have hm1 : posCenterXSideO.IsLegalMove posSideStep1 := mem_fastMoves_iff.mp posSideStep1_mem
  have hwf1 : posSideStep1.IsWellFormed := isWellFormed_posCenterXSideO.of_isLegalMove hm1
  refine CanForceWin.step_self isWellFormed_posCenterXSideO hm1.1 rfl hm1 ?_
  refine CanForceWin.step_opp hwf1 (by rw [← fastIsTerminal_iff]; decide) rfl fun pos₂ hm₂ ↦ ?_
  have hwf2 : pos₂.IsWellFormed := hwf1.of_isLegalMove hm₂
  by_cases hblk : fastEqPos pos₂ posSideStep2Block = true
  · rw [(fastEqPos_iff _ _).mp hblk] at hwf2 ⊢
    have hm3 : posSideStep2Block.IsLegalMove posSideStep3 := mem_fastMoves_iff.mp posSideStep3_mem
    refine CanForceWin.step_self hwf2 hm3.1 rfl hm3 ?_
    exact CanForceWin.of_forcesWithin_false (q := .O) (hwf2.of_isLegalMove hm3)
      posSideStep3_forces_false (fun _ _ _ ↦ trivial)
  · have hmemf : pos₂ ∈ (fastMoves posSideStep1).filter
        (fun p ↦ !fastEqPos p posSideStep2Block) :=
      List.mem_filter.mpr ⟨mem_fastMoves_iff.mpr hm₂, by simp [hblk]⟩
    have hfw : pos₂.ForcesWithin .O (fun _ ↦ True) 1 = false := by
      simpa using List.all_eq_true.mp posSideStep1_nonblock_lose pos₂ hmemf
    exact CanForceWin.of_forcesWithin_false (q := .O) hwf2 hfw (fun _ _ _ ↦ trivial)

private def posCornerStep1 : PicariaPosition := ⟨posCenterXCornerO.board.place (2, 2) .X, .O⟩
private lemma posCornerStep1_mem : posCornerStep1 ∈ fastMoves posCenterXCornerO := by decide
private lemma posCornerStep1_reaches_loop :
    posCornerStep1.ReachesWithin .X (fun p ↦ fastIsLoopPosition p = true) 4 = true := by decide

/-- Player `X` can prevent player `O` from winning from `posCenterXCornerO` by forcing a win or
reaching a Loop position within `5` plies. -/
theorem canPreventWin_X_posCenterXCornerO : CanPreventWin .X posCenterXCornerO := by
  have hm1 : posCenterXCornerO.IsLegalMove posCornerStep1 :=
    mem_fastMoves_iff.mp posCornerStep1_mem
  refine CanPreventWin.step_self isWellFormed_posCenterXCornerO hm1.1 rfl hm1 ?_
  exact CanPreventWin.of_reachesWithin (isWellFormed_posCenterXCornerO.of_isLegalMove hm1)
    posCornerStep1_reaches_loop fun pos _ _ hloop ↦
      ((fastIsLoopPosition_iff pos).mp hloop).canPreventWin_X

private lemma canPreventWin_of_canForceWin {p : PicariaPlayer} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (h : CanForceWin p s₀) : CanPreventWin p s₀ := by
  rcases h with ⟨σ, hσ, hwin⟩; refine ⟨σ, hσ, fun τ hτ hw_opp ↦ ?_⟩
  have hvalid : IsValidPlayFrom s₀ (jointPlayFor p s₀ σ τ) := by
    cases p <;> [exact isValidPlayFrom_jointPlay hs₀ hσ hτ;
      exact isValidPlayFrom_jointPlay hs₀ hτ hσ]
  cases p <;> [exact hvalid.not_winsPlay_X_and_O ⟨hwin τ hτ, hw_opp⟩;
    exact hvalid.not_winsPlay_X_and_O ⟨hw_opp, hwin τ hτ⟩]
private lemma place_corner_eq :
    (emptyBoard.place centerCell .X).place (0, 2) .O = posCenterXCornerO.board := by
  apply PicariaBoard.ext; funext c; revert c; decide
private lemma place_side_eq :
    (emptyBoard.place centerCell .X).place (1, 2) .O = posCenterXSideO.board := by
  apply PicariaBoard.ext; funext c; revert c; decide

/-- Player `X` can prevent player `O` from winning Picaria starting from `initialPosition`. -/
theorem canPreventWin_X_initialPosition : CanPreventWin .X initialPosition := by
  have hm1 : initialPosition.IsLegalMove posCenterX := mem_fastMoves_iff.mp posCenterX_mem
  refine CanPreventWin.step_self PicariaPosition.isWellFormed_initialPosition hm1.1 rfl hm1 ?_
  refine CanPreventWin.step_opp isWellFormed_posCenterX
    (by rw [← fastIsTerminal_iff]; decide) rfl fun pos₂ hm₂ ↦ ?_
  have hns : ¬ posCenterX.IsSlidingPhase := by decide
  rcases hm₂ with ⟨_, hturn₂, ⟨_, v, hv, hb₂⟩ | ⟨hs, _⟩⟩
  · have hne : v ≠ centerCell := by
      rintro rfl; change (emptyBoard.place centerCell .X).cell centerCell = none at hv; simp at hv
    rcases cell_trichotomy v with rfl | hcorner | hside
    · exact (hne rfl).elim
    · rcases hcorner.exists_smul_eq with ⟨g, rfl⟩
      have heq : pos₂ = g • posCenterXCornerO := by
        apply PicariaPosition.ext _ hturn₂; rw [hb₂, PicariaPosition.board_smul, ← place_corner_eq]
        change (emptyBoard.place centerCell .X).place (g • (0, 2)) .O =
          g • ((emptyBoard.place centerCell .X).place (0, 2) .O); simp
      exact heq ▸ (canPreventWin_smul_iff isWellFormed_posCenterXCornerO).mpr
        canPreventWin_X_posCenterXCornerO
    · rcases hside.exists_smul_eq with ⟨g, rfl⟩
      have heq : pos₂ = g • posCenterXSideO := by
        apply PicariaPosition.ext _ hturn₂; rw [hb₂, PicariaPosition.board_smul, ← place_side_eq]
        change (emptyBoard.place centerCell .X).place (g • (1, 2)) .O =
          g • ((emptyBoard.place centerCell .X).place (1, 2) .O); simp
      exact heq ▸ (canPreventWin_smul_iff isWellFormed_posCenterXSideO).mpr
        (canPreventWin_of_canForceWin isWellFormed_posCenterXSideO canForceWin_X_posCenterXSideO)
  · exact (hns hs).elim

/-- The second player `O` cannot force a win from the initial Picaria position. -/
theorem not_canForceWin_O_initialPosition : ¬ CanForceWin .O initialPosition :=
  canPreventWin_X_initialPosition.not_canForceWin

/-! ### Center-Holding, Center-Leaving, and Draw from Loop Positions -/
private lemma step1_from_loop_at {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hπ : IsValidPlayFrom start π) {t : ℕ} {g : DihedralGroup 4} (hg : g • loopPosition = π t) :
    ∃ p₁ ∈ fastMoves loopPosFast, π (t + 1) = g • p₁ ∧ p₁.turn = .O ∧
      p₁.board.cell centerCell = (π (t + 1)).board.cell centerCell := by
  have ht0 : π t = g • loopPosFast := by rw [loopPosFast_eq, hg]
  have hnt0 : ¬ (π t).IsTerminal := hg ▸ (isLoopPosition_loopPosition.smul g).not_isTerminal
  set p₁ := g⁻¹ • π (t + 1); have hp1_eq : π (t + 1) = g • p₁ := (smul_inv_smul g _).symm
  have hm1 : loopPosFast.IsLegalMove p₁ :=
    (PicariaPosition.isLegalMove_smul_iff g loopPosFast p₁).mp (hp1_eq ▸ ht0 ▸ hπ.2.2 t hnt0)
  refine ⟨p₁, mem_fastMoves_iff.mpr hm1, hp1_eq, by rw [hm1.2.1]; rfl, ?_⟩
  simp [p₁, PicariaPosition.board_smul, PicariaBoard.cell_smul]
private lemma center_move1_safe_check :
    ((fastMoves loopPosFast).filter (fun p₁ ↦ p₁.board.cell centerCell == some .X)).all (fun p₁ ↦
      !fastHasWin p₁.board .X && !fastHasWin p₁.board .O && inCanonOrbit p₁ &&
      !fastHasWin (loopDefenseStrategy p₁).board .X &&
      !fastHasWin (loopDefenseStrategy p₁).board .O) = true := by decide
private lemma step3_from_loop_at {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π) {t : ℕ} {g : DihedralGroup 4}
    (hg : g • loopPosition = π t) (hc₁ : (π (t + 1)).board.cell centerCell = some .X) :
    ∃ p₁ ∈ (fastMoves loopPosFast).filter (fun q ↦ q.board.cell centerCell == some .X),
      ∃ p₃ ∈ fastMoves (loopDefenseStrategy p₁), π (t + 3) = g • p₃ ∧ p₃.turn = .O ∧
        p₃.board.cell centerCell = (π (t + 3)).board.cell centerCell := by
  obtain ⟨p₁, hp1_fm, hp1_eq, hp1_turn, hp1_c⟩ := step1_from_loop_at hπ hg
  have hp1_mem : p₁ ∈ (fastMoves loopPosFast).filter
      (fun q ↦ q.board.cell centerCell == some .X) :=
    List.mem_filter.mpr ⟨hp1_fm, beq_iff_eq.mpr (hp1_c.trans hc₁)⟩
  have hchk := List.all_eq_true.mp center_move1_safe_check p₁ hp1_mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨hnX1, hnO1⟩, hc_orb1⟩, hnX2⟩, hnO2⟩
  have hnt1_p := not_isTerminal_of_fast_false hnX1 hnO1
  have hnt1 := hp1_eq ▸ (PicariaPosition.isTerminal_smul_iff g p₁).not.mpr hnt1_p
  set p₂ := loopDefenseStrategy p₁
  have hp2_eq : π (t + 2) = g • p₂ :=
    (hfO (t + 1) hnt1 (by rw [hp1_eq, PicariaPosition.turn_smul, hp1_turn])).trans
      ((congrArg loopDefenseStrategy hp1_eq).trans
        (loopDefenseStrategy_smul_of_inCanonOrbit hc_orb1 g))
  have hnt2 := hp2_eq ▸ (PicariaPosition.isTerminal_smul_iff g p₂).not.mpr
    (not_isTerminal_of_fast_false hnX2 hnO2)
  set p₃ := g⁻¹ • π (t + 3); have hp3_eq : π (t + 3) = g • p₃ := (smul_inv_smul g _).symm
  have hm3 : p₂.IsLegalMove p₃ :=
    (PicariaPosition.isLegalMove_smul_iff g p₂ p₃).mp (hp3_eq ▸ hp2_eq ▸ hπ.2.2 (t + 2) hnt2)
  have hm2 : p₁.IsLegalMove p₂ := isLegalPositionalStrategy_loopDefenseStrategy p₁
    ((PicariaPosition.isWellFormed_smul_iff g p₁).mp (hp1_eq ▸ hπ.isWellFormed hstart (t + 1)))
    hnt1_p hp1_turn
  refine ⟨p₁, hp1_mem, p₃, mem_fastMoves_iff.mpr hm3, hp3_eq,
    by rw [hm3.2.1, hm2.2.1, hp1_turn]; rfl, ?_⟩
  simp [p₃, PicariaPosition.board_smul, PicariaBoard.cell_smul]
private lemma holds_center_canon_check :
    ((fastMoves loopPosFast).filter (fun p₁ ↦ p₁.board.cell centerCell == some .X)).all (fun p₁ ↦
      ((fastMoves (loopDefenseStrategy p₁)).filter
        (fun p₃ ↦ p₃.board.cell centerCell == some .X)).all fun p₃ ↦
        !fastHasWin p₃.board .X && !fastHasWin p₃.board .O &&
        ((fastHasWin (loopDefenseStrategy p₃).board .O &&
            !fastHasWin (loopDefenseStrategy p₃).board .X) ||
          (inCanonOrbit p₃ && fastIsLoopPosition (loopDefenseStrategy p₃)))) = true := by decide
private lemma holds_center_step_at {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π) {t : ℕ} (hs : IsLoopPosition (π t))
    (hc₁ : (π (t + 1)).board.cell centerCell = some .X)
    (hc₃ : (π (t + 3)).board.cell centerCell = some .X) :
    (π (t + 4)).WinsPosition .O ∨ IsLoopPosition (π (t + 4)) := by
  rcases hs with ⟨g, hg⟩
  obtain ⟨p₁, hp1_mem, p₃, hp3_fm, hp3_eq, hp3_turn, hp3_c⟩ :=
    step3_from_loop_at hstart hπ hfO hg hc₁
  have hp3_mem : p₃ ∈ (fastMoves (loopDefenseStrategy p₁)).filter
      (fun q ↦ q.board.cell centerCell == some .X) :=
    List.mem_filter.mpr ⟨hp3_fm, beq_iff_eq.mpr (hp3_c.trans hc₃)⟩
  have hchk3 := List.all_eq_true.mp
    (List.all_eq_true.mp holds_center_canon_check p₁ hp1_mem) p₃ hp3_mem
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hchk3
  rcases hchk3 with ⟨⟨hnX3, hnO3⟩, hdisj4⟩; have hnt3_p := not_isTerminal_of_fast_false hnX3 hnO3
  have hnt3 := hp3_eq ▸ (PicariaPosition.isTerminal_smul_iff g p₃).not.mpr hnt3_p
  have hstep4 : π (t + 4) = loopDefenseStrategy (g • p₃) :=
    (hfO (t + 3) hnt3 (by rw [hp3_eq, PicariaPosition.turn_smul, hp3_turn])).trans
      (congrArg loopDefenseStrategy hp3_eq)
  have hwf3 :=
    (PicariaPosition.isWellFormed_smul_iff g p₃).mp (hp3_eq ▸ hπ.isWellFormed hstart (t + 3))
  rw [Bool.or_eq_true] at hdisj4; rcases hdisj4 with hw4 | hloop4
  · exact Or.inl (hstep4 ▸ winsPosition_loopDefenseStrategy_smul hwf3 hnt3_p hp3_turn
      ((fastWinsPosition_iff _ .O).mp hw4) g)
  · rw [Bool.and_eq_true] at hloop4; rcases hloop4 with ⟨hc_orb3, hl4⟩
    exact Or.inr ((hstep4.trans (loopDefenseStrategy_smul_of_inCanonOrbit hc_orb3 g)) ▸
      ((fastIsLoopPosition_iff _).mp hl4).smul g)

/-- Starting from a Loop position `s₀`, if player `X` keeps a stone at `centerCell` on its first
two moves against `loopDefenseStrategy`, then after `4` plies either `O` has won or play returns
to the Loop orbit. -/
theorem IsLoopPosition.holds_center_step {s₀ : PicariaPosition} (hs₀ : IsLoopPosition s₀)
    {τX : PicariaStrategy} (hτ : IsLegalStrategy .X τX)
    (hc₁ : (jointPlay s₀ τX loopDefenseStrategy.toStrategy 1).board.cell centerCell = some .X)
    (hc₃ : (jointPlay s₀ τX loopDefenseStrategy.toStrategy 3).board.cell centerCell = some .X) :
    (jointPlay s₀ τX loopDefenseStrategy.toStrategy 4).WinsPosition .O ∨
      IsLoopPosition (jointPlay s₀ τX loopDefenseStrategy.toStrategy 4) := by
  rcases valid_and_follows_loopDefense hs₀.isWellFormed hτ with ⟨hvalid, hfO⟩
  exact holds_center_step_at hs₀.isWellFormed hvalid hfO
    ((jointPlay_zero s₀ τX loopDefenseStrategy.toStrategy).symm ▸ hs₀) hc₁ hc₃

/-- Starting from a Loop position `s₀`, if player `X` never vacates `centerCell` against
`loopDefenseStrategy`, then `X` never wins and either `O` wins or play visits Loop positions at
every multiple of `4` plies and repeats an identical Loop position. -/
theorem IsLoopPosition.holds_center_return {s₀ : PicariaPosition} (hs₀ : IsLoopPosition s₀)
    {τX : PicariaStrategy} (hτ : IsLegalStrategy .X τX)
    (hcenter : ∀ n,
      (jointPlay s₀ τX loopDefenseStrategy.toStrategy n).board.cell centerCell = some .X) :
    ¬ WinsPlay .X (jointPlay s₀ τX loopDefenseStrategy.toStrategy) ∧
      (WinsPlay .O (jointPlay s₀ τX loopDefenseStrategy.toStrategy) ∨
        ((∀ k, IsLoopPosition (jointPlay s₀ τX loopDefenseStrategy.toStrategy (4 * k))) ∧
          ∃ i j, i < j ∧
            IsLoopPosition (jointPlay s₀ τX loopDefenseStrategy.toStrategy i) ∧
            jointPlay s₀ τX loopDefenseStrategy.toStrategy i =
              jointPlay s₀ τX loopDefenseStrategy.toStrategy j)) := by
  rcases valid_and_follows_loopDefense hs₀.isWellFormed hτ with ⟨hvalid, hfO⟩
  set π := jointPlay s₀ τX loopDefenseStrategy.toStrategy
  have h4k : ∀ k : ℕ, WinsPlay .O π ∨ IsLoopPosition (π (4 * k)) := fun k ↦ by induction k with
    | zero => exact Or.inr hs₀
    | succ k ih => exact ih.elim Or.inl fun hlk ↦
        (holds_center_step_at hs₀.isWellFormed hvalid hfO hlk
          (hcenter (4 * k + 1)) (hcenter (4 * k + 3))).imp_left fun hw4 ↦ ⟨4 * (k + 1), hw4⟩
  classical
  by_cases hwO : WinsPlay .O π
  · exact ⟨fun hwX ↦ hvalid.not_winsPlay_X_and_O ⟨hwX, hwO⟩, Or.inl hwO⟩
  · have hloop : ∀ k : ℕ, IsLoopPosition (π (4 * k)) := fun k ↦ (h4k k).resolve_left hwO
    have hnX : ¬ WinsPlay .X π := fun ⟨n, hwinX⟩ ↦ (hloop n).not_isTerminal
      ((hvalid.eq_of_isTerminal_le hwinX.isTerminal (by omega : n ≤ 4 * n)).symm ▸ hwinX.isTerminal)
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k ↦ π (4 * k))
    refine ⟨hnX, Or.inr ⟨hloop, ?_⟩⟩; rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨4 * a, 4 * b, by omega, hloop a, heq⟩
    · exact ⟨4 * b, 4 * a, by omega, hloop b, heq.symm⟩

private lemma leave_first_reaches_dual :
    ((fastMoves loopPosFast).filter (fun p₁ ↦ p₁.board.cell centerCell != some .X)).all
      (fun p₁ ↦ p₁.ReachesWithin .O (fun q ↦ fastIsDualLoopPosition q = true) 5) = true := by decide

/-- If player `X` moves from a Loop position `s₀` to `s₁` by vacating `centerCell`, then player
`O` can prevent player `X` from winning from `s₁`. -/
theorem IsLoopPosition.canPreventWin_O_of_leave_center {s₀ s₁ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) (hm : s₀.IsLegalMove s₁)
    (hleave : s₁.board.cell centerCell ≠ some .X) : CanPreventWin .O s₁ := by
  rcases hs₀ with ⟨g, rfl⟩; set p₁ := g⁻¹ • s₁
  have hs1 : s₁ = g • p₁ := (smul_inv_smul g s₁).symm
  have hm1 : loopPosFast.IsLegalMove p₁ :=
    loopPosFast_eq ▸ (PicariaPosition.isLegalMove_smul_iff g loopPosition p₁).mp (hs1 ▸ hm)
  have hp1_leave : p₁.board.cell centerCell ≠ some .X := by
    simpa [p₁, PicariaPosition.board_smul, PicariaBoard.cell_smul] using hleave
  have hmem : p₁ ∈ (fastMoves loopPosFast).filter (fun q ↦ q.board.cell centerCell != some .X) :=
    List.mem_filter.mpr ⟨mem_fastMoves_iff.mpr hm1, bne_iff_ne.mpr hp1_leave⟩
  have hwf1 := isLoopPosition_loopPosition.isWellFormed.of_isLegalMove (loopPosFast_eq ▸ hm1)
  exact hs1 ▸ (canPreventWin_smul_iff hwf1).mpr (CanPreventWin.of_reachesWithin hwf1
    (List.all_eq_true.mp leave_first_reaches_dual p₁ hmem) fun q _ _ hd ↦
      ((fastIsDualLoopPosition_iff q).mp hd).canPreventWin_O)

/-- If player `X` moves from a Loop position `s₀` to `s₁` by vacating `centerCell`, then player
`X` cannot force a win from `s₁`. -/
theorem IsLoopPosition.not_canForceWin_X_of_leave_center {s₀ s₁ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) (hm : s₀.IsLegalMove s₁)
    (hleave : s₁.board.cell centerCell ≠ some .X) : ¬ CanForceWin .X s₁ :=
  (hs₀.canPreventWin_O_of_leave_center hm hleave).not_canForceWin

private lemma leave_move1_simO_check :
    ((fastMoves loopPosFast).filter (fun p₁ ↦ p₁.board.cell centerCell != some .X)).all
      (fun p₁ ↦ SimO (fun _ q ↦ fastIsDualLoopPosition q) 5 p₁) = true := by decide
private lemma leave_move2_simO_check :
    ((fastMoves loopPosFast).filter (fun p₁ ↦ p₁.board.cell centerCell == some .X)).all (fun p₁ ↦
      ((fastMoves (loopDefenseStrategy p₁)).filter
        (fun p₃ ↦ p₃.board.cell centerCell != some .X)).all
        (fun p₃ ↦ SimO (fun _ q ↦ fastIsDualLoopPosition q) 3 p₃)) = true := by decide
private lemma cell_eq_of_isLegalMove_opp {pos pos' : PicariaPosition} {c : PicariaCell}
    (hs : pos.IsSlidingPhase) (hm : pos.IsLegalMove pos')
    (hc : pos.board.cell c = some pos.turn.opp) : pos'.board.cell c = some pos.turn.opp := by
  rcases hm with ⟨_, _, ⟨hp, _⟩ | ⟨_, u, v, hu, hv, _, hb⟩⟩
  · exact (hs.not_isPlacementPhase hp).elim
  · rw [hb, PicariaBoard.cell_slide]; have hcv : c ≠ v := by rintro rfl; rw [hc] at hv; cases hv
    have hcu : c ≠ u := by
      rintro rfl; rw [hc] at hu; injection hu with h; exact pos.turn.opp_ne_self h
    simp [hcv, hcu, hc]
private lemma leave_center_step_at {start : PicariaPosition} {π : ℕ → PicariaPosition}
    (hstart : start.IsWellFormed) (hπ : IsValidPlayFrom start π)
    (hfO : FollowsPositionalStrategy .O loopDefenseStrategy π) {t : ℕ} (hs : IsLoopPosition (π t))
    (hnot : ¬ ((π (t + 1)).board.cell centerCell = some .X ∧
      (π (t + 3)).board.cell centerCell = some .X)) :
    WinsPlay .O π ∨ ∃ m, IsDualLoopPosition (π m) := by
  rcases hs with ⟨g, hg⟩
  by_cases hc₁ : (π (t + 1)).board.cell centerCell = some .X
  · have hc₃ : (π (t + 3)).board.cell centerCell ≠ some .X := fun h ↦ hnot ⟨hc₁, h⟩
    obtain ⟨p₁, hp1_mem, p₃, hp3_fm, hp3_eq, _, hp3_c⟩ := step3_from_loop_at hstart hπ hfO hg hc₁
    have hp3_mem : p₃ ∈ (fastMoves (loopDefenseStrategy p₁)).filter
        (fun q ↦ q.board.cell centerCell != some .X) :=
      List.mem_filter.mpr ⟨hp3_fm, bne_iff_ne.mpr (fun h ↦ hc₃ (hp3_c.symm.trans h))⟩
    have hsim3 := List.all_eq_true.mp
      (List.all_eq_true.mp leave_move2_simO_check p₁ hp1_mem) p₃ hp3_mem
    exact (simO_sound hstart hπ hfO hp3_eq hsim3).imp_right fun ⟨d, _, q, hPq, hπd⟩ ↦
      ⟨t + 3 + d, hπd ▸ ((fastIsDualLoopPosition_iff q).mp hPq).smul g⟩
  · obtain ⟨p₁, hp1_fm, hp1_eq, _, hp1_c⟩ := step1_from_loop_at hπ hg
    have hp1_mem : p₁ ∈ (fastMoves loopPosFast).filter
        (fun q ↦ q.board.cell centerCell != some .X) :=
      List.mem_filter.mpr ⟨hp1_fm, bne_iff_ne.mpr (fun h ↦ hc₁ (hp1_c.symm.trans h))⟩
    have hsim1 := List.all_eq_true.mp leave_move1_simO_check p₁ hp1_mem
    exact (simO_sound hstart hπ hfO hp1_eq hsim1).imp_right fun ⟨d, _, q, hPq, hπd⟩ ↦
      ⟨t + 1 + d, hπd ▸ ((fastIsDualLoopPosition_iff q).mp hPq).smul g⟩

/-- Along any play from a Loop position `s₀` against `loopDefenseStrategy` in which `centerCell`
is eventually not occupied by `X`, player `X` does not win the play. -/
theorem IsLoopPosition.not_winsPlay_X_of_leaves_center {s₀ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) {τX : PicariaStrategy} (hτ : IsLegalStrategy .X τX)
    (hleave : ∃ n,
      (jointPlay s₀ τX loopDefenseStrategy.toStrategy n).board.cell centerCell ≠ some .X) :
    ¬ WinsPlay .X (jointPlay s₀ τX loopDefenseStrategy.toStrategy) := by
  classical
  rcases valid_and_follows_loopDefense hs₀.isWellFormed hτ with ⟨hvalid, hfO⟩
  set π := jointPlay s₀ τX loopDefenseStrategy.toStrategy; set N := Nat.find hleave
  have hN_spec : (π N).board.cell centerCell ≠ some .X := Nat.find_spec hleave
  have hN_min : ∀ m < N, (π m).board.cell centerCell = some .X := fun m hm ↦
    Decidable.byContradiction (Nat.find_min hleave hm)
  set q := N / 4
  have hpre : ∀ k, k ≤ q → WinsPlay .O π ∨ IsLoopPosition (π (4 * k)) := by
    intro k hk; induction k with
    | zero => exact Or.inr hs₀
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hw | hlk
      · exact Or.inl hw
      · rcases holds_center_step_at hs₀.isWellFormed hvalid hfO hlk
            (hN_min (4 * k + 1) (by omega)) (hN_min (4 * k + 3) (by omega)) with hw4 | hl4
        · exact Or.inl ⟨4 * (k + 1), hw4⟩
        · exact Or.inr hl4
  rcases hpre q (Nat.le_refl q) with hwO | hlq
  · exact fun hwX ↦ hvalid.not_winsPlay_X_and_O ⟨hwX, hwO⟩
  · have hnot13 : ¬ ((π (4 * q + 1)).board.cell centerCell = some .X ∧
        (π (4 * q + 3)).board.cell centerCell = some .X) := by
      rintro ⟨hc1, hc3⟩; have hN_eq : N = 4 * q + N % 4 := (Nat.div_add_mod N 4).symm
      rcases (show N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 by omega) with
        hr0 | hr1 | hr2 | hr3
      · rw [hr0, Nat.add_zero] at hN_eq; exact hN_spec (hN_eq ▸ hlq.cell_centerCell)
      · rw [hr1] at hN_eq; exact hN_spec (hN_eq ▸ hc1)
      · rw [hr2] at hN_eq; have hm01 := hvalid.2.2 (4 * q) hlq.not_isTerminal
        have ht1O : (π (4 * q + 1)).turn = .O := by rw [hm01.2.1, hlq.turn_eq_X]; rfl
        have hc2 : (π (4 * q + 2)).board.cell centerCell = some .X := by
          by_cases ht1 : (π (4 * q + 1)).IsTerminal
          · change (π ((4 * q + 1) + 1)).board.cell centerCell = some .X
            rw [hvalid.2.1 (4 * q + 1) ht1]; exact hc1
          · have hstep := cell_eq_of_isLegalMove_opp (c := centerCell)
              (hvalid.isSlidingPhase hs₀.isSlidingPhase (4 * q + 1))
              (hvalid.2.2 (4 * q + 1) ht1) (by rw [ht1O]; exact hc1)
            simpa [ht1O] using hstep
        exact hN_spec (hN_eq ▸ hc2)
      · rw [hr3] at hN_eq; exact hN_spec (hN_eq ▸ hc3)
    rcases leave_center_step_at hs₀.isWellFormed hvalid hfO hlq hnot13 with hwO | ⟨m, hdm⟩
    · exact fun hwX ↦ hvalid.not_winsPlay_X_and_O ⟨hwX, hwO⟩
    · exact not_winsPlay_X_of_dualLoop_at hs₀.isWellFormed hvalid hfO hdm

/-- From any Loop position `s₀`, player `O` can prevent player `X` from winning. -/
theorem IsLoopPosition.canPreventWin_O {s₀ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) : CanPreventWin .O s₀ := by
  refine ⟨loopDefenseStrategy.toStrategy,
    isLegalStrategy_toStrategy_iff.mpr isLegalPositionalStrategy_loopDefenseStrategy,
    fun τX hτ ↦ ?_⟩
  rw [jointPlayFor_O]; classical
  by_cases hleave :
      ∃ n, (jointPlay s₀ τX loopDefenseStrategy.toStrategy n).board.cell centerCell ≠ some .X
  · exact hs₀.not_winsPlay_X_of_leaves_center hτ hleave
  · push Not at hleave; exact (hs₀.holds_center_return hτ hleave).1

/-- Player `O` can prevent player `X` from winning from the canonical `loopPosition`. -/
theorem canPreventWin_O_loopPosition : CanPreventWin .O loopPosition :=
  isLoopPosition_loopPosition.canPreventWin_O

/-- Player `X` cannot force a win moving from any Loop position. -/
theorem IsLoopPosition.not_canForceWin_X {s₀ : PicariaPosition}
    (hs₀ : IsLoopPosition s₀) : ¬ CanForceWin .X s₀ := hs₀.canPreventWin_O.not_canForceWin

/-- Every Loop position is a game-theoretic draw. -/
theorem IsLoopPosition.isDraw {s₀ : PicariaPosition} (hs₀ : IsLoopPosition s₀) : IsDraw s₀ :=
  ⟨hs₀.canPreventWin_X, hs₀.canPreventWin_O⟩

/-- Every Dual-Loop position is a game-theoretic draw. -/
theorem IsDualLoopPosition.isDraw {s₀ : PicariaPosition} (hs₀ : IsDualLoopPosition s₀) :
    IsDraw s₀ := ⟨(canPreventWin_swapColors_iff hs₀.isSlidingPhase (q := .X)).mp
  (isLoopPosition_swapColors_iff.mpr hs₀).canPreventWin_O, hs₀.canPreventWin_O⟩

end Papers.arxiv_1607_04236
