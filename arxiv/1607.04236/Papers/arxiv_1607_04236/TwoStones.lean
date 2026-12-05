module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1607_04236.LoopAnalysis

/-!
# Two-Stone Analysis and Optimal Draw of Picaria

Complete second-player defense from all post-opening two-stone configurations (`X` to move with one
stone of each color on the board) by forcing reductions to Loop or Dual-Loop positions, yielding
that player `X` cannot force a win from `initialPosition`, that Picaria is a game-theoretic draw,
and that optimal positional strategies exist for both players generating an eventually periodic
infinite drawn play, formalized for Urban Larsson and Israel Rocha, *Eternal Picaria*
(`arXiv:1607.04236v1`).

## Main declarations
- **Safe Loop / Dual-Loop target predicate**: `IsSafeLoopTarget`, `fastIsSafeLoopTarget`,
  `fastIsSafeLoopTarget_iff`, `instDecidablePredIsSafeLoopTarget`,
  `IsSafeLoopTarget.canPreventWin_O`.
- **Two-stone configurations (`X` to move)**: `posCornerXCenterO`,
  `canPreventWin_O_posCornerXCenterO`, `not_canForceWin_X_posCornerXCenterO`, `posSideXCenterO`,
  `canPreventWin_O_posSideXCenterO`, `not_canForceWin_X_posSideXCenterO`,
  `canPreventWin_O_posCenterXCornerO`, `not_canForceWin_X_posCenterXCornerO`,
  `isDraw_posCenterXCornerO`.
- **First-player non-win, Picaria draw, and periodic positional play**:
  `canPreventWin_O_initialPosition`, `not_canForceWin_X_initialPosition`,
  `isDraw_initialPosition`, `CanPreventWin.exists_positionalStrategy`,
  `exists_positional_drawnPlay_and_periodic_initialPosition`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 2.3 (Lemma 6): `posCornerXCenterO`,
  `canPreventWin_O_posCornerXCenterO`, `not_canForceWin_X_posCornerXCenterO`.
- `arXiv:1607.04236v1`, Section 2.3 (Lemma 7): `posSideXCenterO`,
  `canPreventWin_O_posSideXCenterO`, `not_canForceWin_X_posSideXCenterO`.
- `arXiv:1607.04236v1`, Section 2.3 (Lemma 8):
  `canPreventWin_O_posCenterXCornerO`, `not_canForceWin_X_posCenterXCornerO`,
  `isDraw_posCenterXCornerO`.
- `arXiv:1607.04236v1`, Section 2.4 (Theorem 9 and Corollary 10), together with Section 1 and
  Section 2 (positional optimal strategies and periodic drawn play):
  `canPreventWin_O_initialPosition`, `not_canForceWin_X_initialPosition`,
  `isDraw_initialPosition`, `CanPreventWin.exists_positionalStrategy`,
  `exists_positional_drawnPlay_and_periodic_initialPosition`.
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Safe Loop / Dual-Loop Target Predicate and Reduction Helpers -/

/-- A Picaria position is a safe target for player `O`'s phase-one reduction if it lies in either
the Loop orbit or the Dual-Loop orbit. -/
def IsSafeLoopTarget (pos : PicariaPosition) : Prop :=
  IsLoopPosition pos ∨ IsDualLoopPosition pos

/-- Definitional unfolding of `IsSafeLoopTarget`. -/
theorem isSafeLoopTarget_def (pos : PicariaPosition) :
    IsSafeLoopTarget pos = (IsLoopPosition pos ∨ IsDualLoopPosition pos) := rfl

@[simp, grind =] theorem isSafeLoopTarget_iff {pos : PicariaPosition} :
    IsSafeLoopTarget pos ↔ IsLoopPosition pos ∨ IsDualLoopPosition pos := Iff.rfl

/-- Fast computable Boolean check for `IsSafeLoopTarget` via `fastIsLoopPosition` and
`fastIsDualLoopPosition`. -/
def fastIsSafeLoopTarget (pos : PicariaPosition) : Bool :=
  fastIsLoopPosition pos || fastIsDualLoopPosition pos

/-- Equivalence between `fastIsSafeLoopTarget` and `IsSafeLoopTarget`. -/
theorem fastIsSafeLoopTarget_iff (pos : PicariaPosition) :
    fastIsSafeLoopTarget pos = true ↔ IsSafeLoopTarget pos := by
  rw [fastIsSafeLoopTarget, Bool.or_eq_true, fastIsLoopPosition_iff, fastIsDualLoopPosition_iff,
    isSafeLoopTarget_iff]

/-- Fast decidability instance for `IsSafeLoopTarget` backed by `fastIsSafeLoopTarget`. -/
@[instance_reducible] def instDecidablePredIsSafeLoopTarget : DecidablePred IsSafeLoopTarget :=
  fun pos ↦ decidable_of_iff (fastIsSafeLoopTarget pos = true) (fastIsSafeLoopTarget_iff pos)
attribute [instance] instDecidablePredIsSafeLoopTarget

/-- Player `O` can prevent player `X` from winning from any `IsSafeLoopTarget` position. -/
theorem IsSafeLoopTarget.canPreventWin_O {pos : PicariaPosition}
    (h : IsSafeLoopTarget pos) : CanPreventWin .O pos :=
  h.elim IsLoopPosition.canPreventWin_O IsDualLoopPosition.canPreventWin_O

private lemma canPreventWin_O_of_reachesSafe {k : ℕ} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hr : s₀.ReachesWithin .O IsSafeLoopTarget k = true) :
    CanPreventWin .O s₀ :=
  CanPreventWin.of_reachesWithin hs₀ hr fun _ _ _ h ↦ h.canPreventWin_O

private def placePos (pos : PicariaPosition) (v : PicariaCell) : PicariaPosition :=
  ⟨pos.board.place v pos.turn, pos.turn.opp⟩

private lemma isWellFormed_placePos {pos : PicariaPosition} (hwf : pos.IsWellFormed)
    (v : PicariaCell) (hm : decide (placePos pos v ∈ fastMoves pos) = true) :
    (placePos pos v).IsWellFormed :=
  hwf.of_isLegalMove (mem_fastMoves_iff.mp (decide_eq_true_eq.mp hm))

private lemma canPreventWin_O_step_self {pos : PicariaPosition} {v : PicariaCell} {k : ℕ}
    (hwf : pos.IsWellFormed) (hturn : pos.turn = .O)
    (hm : decide (placePos pos v ∈ fastMoves pos) = true)
    (hr : (placePos pos v).ReachesWithin .O IsSafeLoopTarget k = true) :
    CanPreventWin .O pos := by
  have hleg : pos.IsLegalMove (placePos pos v) := mem_fastMoves_iff.mp (decide_eq_true_eq.mp hm)
  exact CanPreventWin.step_self hwf hleg.1 hturn hleg
    (canPreventWin_O_of_reachesSafe (hwf.of_isLegalMove hleg) hr)

private lemma canPreventWin_O_step_self_to {pos : PicariaPosition} {v : PicariaCell}
    (hwf : pos.IsWellFormed) (hturn : pos.turn = .O)
    (hm : decide (placePos pos v ∈ fastMoves pos) = true)
    (hnext : CanPreventWin .O (placePos pos v)) : CanPreventWin .O pos := by
  have hleg : pos.IsLegalMove (placePos pos v) := mem_fastMoves_iff.mp (decide_eq_true_eq.mp hm)
  exact CanPreventWin.step_self hwf hleg.1 hturn hleg hnext

private lemma step_opp_placement_X {pos : PicariaPosition} (hwf : pos.IsWellFormed)
    (hturn : pos.turn = .X)
    (hnt : (fastHasWin pos.board .X || fastHasWin pos.board .O) = false)
    (hns : decide pos.IsSlidingPhase = false)
    (hcell : ∀ v : PicariaCell, pos.board.cell v = none → CanPreventWin .O (placePos pos v)) :
    CanPreventWin .O pos := by
  refine CanPreventWin.step_opp hwf
    ((fastIsTerminal_iff pos).not.mp (Bool.eq_false_iff.mp hnt)) hturn fun pos' hm ↦ ?_
  rcases hm with ⟨_, hturn', ⟨_, v, hv, hb'⟩ | ⟨hs, _⟩⟩
  · have heq : pos' = placePos pos v := PicariaPosition.ext hb' hturn'
    exact heq ▸ hcell v hv
  · exact (decide_eq_false_iff_not.mp hns hs).elim

private lemma cell_cases_nine (v : PicariaCell) :
    v = (0, 0) ∨ v = (0, 1) ∨ v = (0, 2) ∨ v = (1, 0) ∨ v = (1, 1) ∨
    v = (1, 2) ∨ v = (2, 0) ∨ v = (2, 1) ∨ v = (2, 2) := by
  revert v; decide

private lemma empty_contradiction {pos : PicariaPosition} {v : PicariaCell}
    (hocc : decide (pos.board.cell v ≠ none) = true) (hv : pos.board.cell v = none) : False :=
  (decide_eq_true_eq.mp hocc) hv

private lemma eq_pos_of_cells {p₁ p₂ : PicariaPosition}
    (hb : ∀ c : PicariaCell, p₁.board.cell c = p₂.board.cell c) (ht : p₁.turn = p₂.turn) :
    p₁ = p₂ :=
  PicariaPosition.ext (PicariaBoard.ext (funext hb)) ht

private lemma placePos_smul (g : DihedralGroup 4) (pos : PicariaPosition) (v : PicariaCell) :
    g • placePos pos v = placePos (g • pos) (g • v) :=
  PicariaPosition.ext (PicariaBoard.place_smul g pos.board v pos.turn) rfl

/-! ### Section 2.3, Lemma 6: `X` on Corner, `O` on Center -/

/-- Post-opening two-stone position with `X` at corner `(0, 2)`, `O` at center `(1, 1)`, and `X`
to move (`..x / .o. / ...`). -/
def posCornerXCenterO : PicariaPosition :=
  ⟨PicariaBoard.ofSets {(0, 2)} {(1, 1)}, .X⟩

private def posOpenCornerX : PicariaPosition := placePos initialPosition (0, 2)

private lemma isWellFormed_posCornerXCenterO : posCornerXCenterO.IsWellFormed := by
  have hm1 : initialPosition.IsLegalMove posOpenCornerX := mem_fastMoves_iff.mp (by decide)
  have hm2 : posOpenCornerX.IsLegalMove posCornerXCenterO := mem_fastMoves_iff.mp (by decide)
  exact (PicariaPosition.isWellFormed_initialPosition.of_isLegalMove hm1).of_isLegalMove hm2

private lemma sr3_smul_posCornerXCenterO :
    (DihedralGroup.sr 3 : DihedralGroup 4) • posCornerXCenterO = posCornerXCenterO :=
  eq_pos_of_cells (by decide) (by decide)

private lemma lem6_caseA : CanPreventWin .O (placePos posCornerXCenterO (1, 2)) :=
  canPreventWin_O_step_self (v := (2, 2)) (k := 4)
    (isWellFormed_placePos isWellFormed_posCornerXCenterO (1, 2) (by decide)) rfl
    (by decide) (by decide)

private lemma lem6_caseB : CanPreventWin .O (placePos posCornerXCenterO (2, 2)) := by
  have hwf1 := isWellFormed_placePos isWellFormed_posCornerXCenterO (2, 2) (by decide)
  set p2 := placePos (placePos posCornerXCenterO (2, 2)) (1, 2)
  have hm2 : (placePos posCornerXCenterO (2, 2)).IsLegalMove p2 :=
    mem_fastMoves_iff.mp (by decide)
  have hwf2 := hwf1.of_isLegalMove hm2
  refine CanPreventWin.step_self hwf1 hm2.1 rfl hm2 ?_
  refine step_opp_placement_X hwf2 rfl (by decide) (by decide) fun v hv ↦ ?_
  rcases eq_or_ne v (1, 0) with rfl | hne
  · exact canPreventWin_O_step_self (v := (2, 1)) (k := 4)
      (isWellFormed_placePos hwf2 (1, 0) (by decide)) rfl (by decide) (by decide)
  · have hnonblock : ∀ w : PicariaCell, p2.board.cell w = none → w ≠ (1, 0) →
        (placePos p2 w).ReachesWithin .O IsSafeLoopTarget 1 = true := by decide
    have hleg : p2.IsLegalMove (placePos p2 v) :=
      ⟨by rw [← fastIsTerminal_iff]; decide, rfl, Or.inl ⟨by decide, v, hv, rfl⟩⟩
    exact canPreventWin_O_of_reachesSafe (hwf2.of_isLegalMove hleg) (hnonblock v hv hne)

private lemma lem6_caseC : CanPreventWin .O (placePos posCornerXCenterO (2, 1)) :=
  canPreventWin_O_step_self (v := (1, 2)) (k := 4)
    (isWellFormed_placePos isWellFormed_posCornerXCenterO (2, 1) (by decide)) rfl
    (by decide) (by decide)

private lemma lem6_caseD : CanPreventWin .O (placePos posCornerXCenterO (2, 0)) :=
  canPreventWin_O_step_self (v := (2, 2)) (k := 4)
    (isWellFormed_placePos isWellFormed_posCornerXCenterO (2, 0) (by decide)) rfl
    (by decide) (by decide)

/-- Player `O` can prevent player `X` from winning from `posCornerXCenterO`. -/
theorem canPreventWin_O_posCornerXCenterO : CanPreventWin .O posCornerXCenterO := by
  refine step_opp_placement_X isWellFormed_posCornerXCenterO rfl (by decide) (by decide)
    fun v hv ↦ ?_
  have hsym : ∀ u : PicariaCell,
      decide (placePos posCornerXCenterO u ∈ fastMoves posCornerXCenterO) = true →
      CanPreventWin .O (placePos posCornerXCenterO u) →
      CanPreventWin .O
        (placePos posCornerXCenterO ((DihedralGroup.sr 3 : DihedralGroup 4) • u)) := by
    intro u hmu hcpw
    have heq : (DihedralGroup.sr 3 : DihedralGroup 4) • placePos posCornerXCenterO u =
        placePos posCornerXCenterO ((DihedralGroup.sr 3 : DihedralGroup 4) • u) := by
      rw [placePos_smul, sr3_smul_posCornerXCenterO]
    exact heq ▸ (canPreventWin_smul_iff
      (isWellFormed_placePos isWellFormed_posCornerXCenterO u hmu)).mpr hcpw
  rcases cell_cases_nine v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsym (2, 2) (by decide) lem6_caseB
  · exact hsym (1, 2) (by decide) lem6_caseA
  · exact (empty_contradiction (pos := posCornerXCenterO) (by decide) hv).elim
  · exact hsym (2, 1) (by decide) lem6_caseC
  · exact (empty_contradiction (pos := posCornerXCenterO) (by decide) hv).elim
  · exact lem6_caseA
  · exact lem6_caseD
  · exact lem6_caseC
  · exact lem6_caseB

/-- Player `X` cannot force a win from `posCornerXCenterO`. -/
theorem not_canForceWin_X_posCornerXCenterO : ¬ CanForceWin .X posCornerXCenterO :=
  canPreventWin_O_posCornerXCenterO.not_canForceWin

/-! ### Section 2.3, Lemma 7: `X` on Side Midpoint, `O` on Center -/

/-- Post-opening two-stone position with `X` at side midpoint `(1, 2)`, `O` at center `(1, 1)`,
and `X` to move (`... / .ox / ...`). -/
def posSideXCenterO : PicariaPosition :=
  ⟨PicariaBoard.ofSets {(1, 2)} {(1, 1)}, .X⟩

private def posOpenSideX : PicariaPosition := placePos initialPosition (1, 2)

private lemma isWellFormed_posSideXCenterO : posSideXCenterO.IsWellFormed := by
  have hm1 : initialPosition.IsLegalMove posOpenSideX := mem_fastMoves_iff.mp (by decide)
  have hm2 : posOpenSideX.IsLegalMove posSideXCenterO := mem_fastMoves_iff.mp (by decide)
  exact (PicariaPosition.isWellFormed_initialPosition.of_isLegalMove hm1).of_isLegalMove hm2

private lemma sr2_smul_posSideXCenterO :
    (DihedralGroup.sr 2 : DihedralGroup 4) • posSideXCenterO = posSideXCenterO :=
  eq_pos_of_cells (by decide) (by decide)

private lemma lem7_caseA_eq :
    placePos posSideXCenterO (0, 2) = placePos posCornerXCenterO (1, 2) :=
  eq_pos_of_cells (by decide) (by decide)

private lemma lem7_caseC_eq :
    placePos posSideXCenterO (0, 0) =
      (DihedralGroup.r 3 : DihedralGroup 4) • placePos posCornerXCenterO (2, 1) :=
  eq_pos_of_cells (by decide) (by decide)

private lemma lem7_caseB : CanPreventWin .O (placePos posSideXCenterO (0, 1)) :=
  canPreventWin_O_step_self (v := (0, 2)) (k := 4)
    (isWellFormed_placePos isWellFormed_posSideXCenterO (0, 1) (by decide)) rfl
    (by decide) (by decide)

private lemma lem7_caseD : CanPreventWin .O (placePos posSideXCenterO (1, 0)) := by
  have hwf1 := isWellFormed_placePos isWellFormed_posSideXCenterO (1, 0) (by decide)
  set p2 := placePos (placePos posSideXCenterO (1, 0)) (2, 1)
  have hm2 : (placePos posSideXCenterO (1, 0)).IsLegalMove p2 :=
    mem_fastMoves_iff.mp (by decide)
  have hwf2 := hwf1.of_isLegalMove hm2
  refine CanPreventWin.step_self hwf1 hm2.1 rfl hm2 ?_
  refine step_opp_placement_X hwf2 rfl (by decide) (by decide) fun v hv ↦ ?_
  rcases eq_or_ne v (0, 1) with rfl | hne
  · exact canPreventWin_O_step_self (v := (0, 2)) (k := 4)
      (isWellFormed_placePos hwf2 (0, 1) (by decide)) rfl (by decide) (by decide)
  · have hwin1 : ∀ w : PicariaCell, p2.board.cell w = none → w ≠ (0, 1) →
        (placePos p2 w).ReachesWithin .O IsSafeLoopTarget 1 = true := by decide
    have hleg : p2.IsLegalMove (placePos p2 v) :=
      ⟨by rw [← fastIsTerminal_iff]; decide, rfl, Or.inl ⟨by decide, v, hv, rfl⟩⟩
    exact canPreventWin_O_of_reachesSafe (hwf2.of_isLegalMove hleg) (hwin1 v hv hne)

/-- Player `O` can prevent player `X` from winning from `posSideXCenterO`. -/
theorem canPreventWin_O_posSideXCenterO : CanPreventWin .O posSideXCenterO := by
  refine step_opp_placement_X isWellFormed_posSideXCenterO rfl (by decide) (by decide)
    fun v hv ↦ ?_
  have hsym : ∀ u : PicariaCell,
      decide (placePos posSideXCenterO u ∈ fastMoves posSideXCenterO) = true →
      CanPreventWin .O (placePos posSideXCenterO u) →
      CanPreventWin .O
        (placePos posSideXCenterO ((DihedralGroup.sr 2 : DihedralGroup 4) • u)) := by
    intro u hmu hcpw
    have heq : (DihedralGroup.sr 2 : DihedralGroup 4) • placePos posSideXCenterO u =
        placePos posSideXCenterO ((DihedralGroup.sr 2 : DihedralGroup 4) • u) := by
      rw [placePos_smul, sr2_smul_posSideXCenterO]
    exact heq ▸ (canPreventWin_smul_iff
      (isWellFormed_placePos isWellFormed_posSideXCenterO u hmu)).mpr hcpw
  have hcaseC : CanPreventWin .O (placePos posSideXCenterO (0, 0)) := by
    rw [lem7_caseC_eq]
    exact (canPreventWin_smul_iff
      (isWellFormed_placePos isWellFormed_posCornerXCenterO (2, 1) (by decide))).mpr lem6_caseC
  rcases cell_cases_nine v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcaseC
  · exact lem7_caseB
  · exact lem7_caseA_eq ▸ lem6_caseA
  · exact lem7_caseD
  · exact (empty_contradiction (pos := posSideXCenterO) (by decide) hv).elim
  · exact (empty_contradiction (pos := posSideXCenterO) (by decide) hv).elim
  · exact hsym (0, 0) (by decide) hcaseC
  · exact hsym (0, 1) (by decide) lem7_caseB
  · exact hsym (0, 2) (by decide) (lem7_caseA_eq ▸ lem6_caseA)

/-- Player `X` cannot force a win from `posSideXCenterO`. -/
theorem not_canForceWin_X_posSideXCenterO : ¬ CanForceWin .X posSideXCenterO :=
  canPreventWin_O_posSideXCenterO.not_canForceWin

/-! ### Section 2.3, Lemma 8: `X` on Center, `O` on Corner -/

private def posOpenCenterX : PicariaPosition := placePos initialPosition centerCell

private lemma isWellFormed_posCenterXCornerO' : posCenterXCornerO.IsWellFormed := by
  have hm1 : initialPosition.IsLegalMove posOpenCenterX := mem_fastMoves_iff.mp (by decide)
  have hm2 : posOpenCenterX.IsLegalMove posCenterXCornerO := mem_fastMoves_iff.mp (by decide)
  exact (PicariaPosition.isWellFormed_initialPosition.of_isLegalMove hm1).of_isLegalMove hm2

private lemma sr3_smul_posCenterXCornerO :
    (DihedralGroup.sr 3 : DihedralGroup 4) • posCenterXCornerO = posCenterXCornerO :=
  eq_pos_of_cells (by decide) (by decide)

private lemma lem8_caseA : CanPreventWin .O (placePos posCenterXCornerO (1, 2)) := by
  have hwf1 := isWellFormed_placePos isWellFormed_posCenterXCornerO' (1, 2) (by decide)
  set p2 := placePos (placePos posCenterXCornerO (1, 2)) (1, 0)
  have hm2 : (placePos posCenterXCornerO (1, 2)).IsLegalMove p2 :=
    mem_fastMoves_iff.mp (by decide)
  have hwf2 := hwf1.of_isLegalMove hm2
  refine CanPreventWin.step_self hwf1 hm2.1 rfl hm2 ?_
  refine step_opp_placement_X hwf2 rfl (by decide) (by decide) fun v hv ↦ ?_
  rcases cell_cases_nine v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canPreventWin_O_step_self (v := (2, 2)) (k := 1)
      (isWellFormed_placePos hwf2 (0, 0) (by decide)) rfl (by decide) (by decide)
  · exact canPreventWin_O_step_self (v := (2, 1)) (k := 4)
      (isWellFormed_placePos hwf2 (0, 1) (by decide)) rfl (by decide) (by decide)
  · exact (empty_contradiction (pos := p2) (by decide) hv).elim
  · exact (empty_contradiction (pos := p2) (by decide) hv).elim
  · exact (empty_contradiction (pos := p2) (by decide) hv).elim
  · exact (empty_contradiction (pos := p2) (by decide) hv).elim
  · exact canPreventWin_O_step_self (v := (2, 2)) (k := 1)
      (isWellFormed_placePos hwf2 (2, 0) (by decide)) rfl (by decide) (by decide)
  · exact canPreventWin_O_step_self (v := (0, 1)) (k := 4)
      (isWellFormed_placePos hwf2 (2, 1) (by decide)) rfl (by decide) (by decide)
  · exact canPreventWin_O_step_self (v := (0, 0)) (k := 4)
      (isWellFormed_placePos hwf2 (2, 2) (by decide)) rfl (by decide) (by decide)

private lemma lem8_caseB : CanPreventWin .O (placePos posCenterXCornerO (2, 2)) :=
  canPreventWin_O_step_self (v := (0, 0)) (k := 2)
    (isWellFormed_placePos isWellFormed_posCenterXCornerO' (2, 2) (by decide)) rfl
    (by decide) (by decide)

private lemma lem8_caseC : CanPreventWin .O (placePos posCenterXCornerO (2, 1)) := by
  have hwf1 := isWellFormed_placePos isWellFormed_posCenterXCornerO' (2, 1) (by decide)
  set p2 := placePos (placePos posCenterXCornerO (2, 1)) (0, 1)
  have hm2 : (placePos posCenterXCornerO (2, 1)).IsLegalMove p2 :=
    mem_fastMoves_iff.mp (by decide)
  have hwf2 := hwf1.of_isLegalMove hm2
  refine CanPreventWin.step_self hwf1 hm2.1 rfl hm2 ?_
  refine step_opp_placement_X hwf2 rfl (by decide) (by decide) fun v hv ↦ ?_
  rcases eq_or_ne v (0, 0) with rfl | hne
  · exact canPreventWin_O_step_self (v := (2, 2)) (k := 4)
      (isWellFormed_placePos hwf2 (0, 0) (by decide)) rfl (by decide) (by decide)
  · have hwin1 : ∀ w : PicariaCell, p2.board.cell w = none → w ≠ (0, 0) →
        (placePos p2 w).ReachesWithin .O IsSafeLoopTarget 1 = true := by decide
    have hleg : p2.IsLegalMove (placePos p2 v) :=
      ⟨by rw [← fastIsTerminal_iff]; decide, rfl, Or.inl ⟨by decide, v, hv, rfl⟩⟩
    exact canPreventWin_O_of_reachesSafe (hwf2.of_isLegalMove hleg) (hwin1 v hv hne)

private lemma lem8_caseD : CanPreventWin .O (placePos posCenterXCornerO (2, 0)) :=
  canPreventWin_O_step_self (v := (2, 2)) (k := 2)
    (isWellFormed_placePos isWellFormed_posCenterXCornerO' (2, 0) (by decide)) rfl
    (by decide) (by decide)

/-- Player `O` can prevent player `X` from winning from `posCenterXCornerO`. -/
theorem canPreventWin_O_posCenterXCornerO : CanPreventWin .O posCenterXCornerO := by
  refine step_opp_placement_X isWellFormed_posCenterXCornerO' rfl (by decide) (by decide)
    fun v hv ↦ ?_
  have hsym : ∀ u : PicariaCell,
      decide (placePos posCenterXCornerO u ∈ fastMoves posCenterXCornerO) = true →
      CanPreventWin .O (placePos posCenterXCornerO u) →
      CanPreventWin .O
        (placePos posCenterXCornerO ((DihedralGroup.sr 3 : DihedralGroup 4) • u)) := by
    intro u hmu hcpw
    have heq : (DihedralGroup.sr 3 : DihedralGroup 4) • placePos posCenterXCornerO u =
        placePos posCenterXCornerO ((DihedralGroup.sr 3 : DihedralGroup 4) • u) := by
      rw [placePos_smul, sr3_smul_posCenterXCornerO]
    exact heq ▸ (canPreventWin_smul_iff
      (isWellFormed_placePos isWellFormed_posCenterXCornerO' u hmu)).mpr hcpw
  rcases cell_cases_nine v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsym (2, 2) (by decide) lem8_caseB
  · exact hsym (1, 2) (by decide) lem8_caseA
  · exact (empty_contradiction (pos := posCenterXCornerO) (by decide) hv).elim
  · exact hsym (2, 1) (by decide) lem8_caseC
  · exact (empty_contradiction (pos := posCenterXCornerO) (by decide) hv).elim
  · exact lem8_caseA
  · exact lem8_caseD
  · exact lem8_caseC
  · exact lem8_caseB

/-- Player `X` cannot force a win from `posCenterXCornerO`. -/
theorem not_canForceWin_X_posCenterXCornerO : ¬ CanForceWin .X posCenterXCornerO :=
  canPreventWin_O_posCenterXCornerO.not_canForceWin

/-- The post-opening position `posCenterXCornerO` is a game-theoretic draw. -/
theorem isDraw_posCenterXCornerO : IsDraw posCenterXCornerO :=
  ⟨canPreventWin_X_posCenterXCornerO, canPreventWin_O_posCenterXCornerO⟩

/-! ### Section 2.4: First-Player Non-Win, Picaria Draw, and Periodic Positional Play -/

private lemma place_open_corner_eq :
    placePos posOpenCornerX centerCell = posCornerXCenterO :=
  eq_pos_of_cells (by decide) (by decide)

private lemma place_open_side_eq :
    placePos posOpenSideX centerCell = posSideXCenterO :=
  eq_pos_of_cells (by decide) (by decide)

private lemma place_open_center_eq :
    placePos posOpenCenterX (0, 2) = posCenterXCornerO :=
  eq_pos_of_cells (by decide) (by decide)

/-- Player `O` can prevent player `X` from winning Picaria starting from `initialPosition`. -/
theorem canPreventWin_O_initialPosition : CanPreventWin .O initialPosition := by
  refine step_opp_placement_X PicariaPosition.isWellFormed_initialPosition rfl
    (by decide) (by decide) fun v _ ↦ ?_
  rcases cell_trichotomy v with rfl | hcorner | hside
  · have hwf1 := isWellFormed_placePos PicariaPosition.isWellFormed_initialPosition
      centerCell (by decide)
    exact canPreventWin_O_step_self_to (v := (0, 2)) hwf1 rfl (by decide)
      (place_open_center_eq.symm ▸ canPreventWin_O_posCenterXCornerO)
  · rcases hcorner.exists_smul_eq with ⟨g, rfl⟩
    have heq : placePos initialPosition (g • (0, 2)) = g • posOpenCornerX := by
      change placePos initialPosition (g • (0, 2)) = g • placePos initialPosition (0, 2)
      rw [placePos_smul, PicariaPosition.smul_initialPosition]
    have hwf1 := isWellFormed_placePos PicariaPosition.isWellFormed_initialPosition
      (0, 2) (by decide)
    have hcpw1 : CanPreventWin .O posOpenCornerX :=
      canPreventWin_O_step_self_to (v := centerCell) hwf1 rfl (by decide)
        (place_open_corner_eq.symm ▸ canPreventWin_O_posCornerXCenterO)
    exact heq ▸ (canPreventWin_smul_iff hwf1).mpr hcpw1
  · rcases hside.exists_smul_eq with ⟨g, rfl⟩
    have heq : placePos initialPosition (g • (1, 2)) = g • posOpenSideX := by
      change placePos initialPosition (g • (1, 2)) = g • placePos initialPosition (1, 2)
      rw [placePos_smul, PicariaPosition.smul_initialPosition]
    have hwf1 := isWellFormed_placePos PicariaPosition.isWellFormed_initialPosition
      (1, 2) (by decide)
    have hcpw1 : CanPreventWin .O posOpenSideX :=
      canPreventWin_O_step_self_to (v := centerCell) hwf1 rfl (by decide)
        (place_open_side_eq.symm ▸ canPreventWin_O_posSideXCenterO)
    exact heq ▸ (canPreventWin_smul_iff hwf1).mpr hcpw1

/-- The first player `X` cannot force a win from `initialPosition`. -/
theorem not_canForceWin_X_initialPosition : ¬ CanForceWin .X initialPosition :=
  canPreventWin_O_initialPosition.not_canForceWin

/-- Picaria is a game-theoretic draw from `initialPosition`. -/
theorem isDraw_initialPosition : IsDraw initialPosition :=
  ⟨canPreventWin_X_initialPosition, canPreventWin_O_initialPosition⟩

private lemma jointPlayFor_succ_of_isTerminal' {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ τ : PicariaStrategy} {n : ℕ} (ht : (jointPlayFor p s₀ σ τ n).IsTerminal) :
    jointPlayFor p s₀ σ τ (n + 1) = jointPlayFor p s₀ σ τ n := by
  cases p <;> simp only [jointPlayFor_X, jointPlayFor_O] at ht ⊢ <;>
    rw [jointPlay_succ] <;> simp only [ht, ↓reduceIte]

private lemma jointPlayFor_succ_self_positional {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ : PicariaPositionalStrategy} {τ : PicariaStrategy} {n : ℕ}
    (ht : ¬ (jointPlayFor p s₀ σ.toStrategy τ n).IsTerminal)
    (hturn : (jointPlayFor p s₀ σ.toStrategy τ n).turn = p) :
    jointPlayFor p s₀ σ.toStrategy τ (n + 1) = σ (jointPlayFor p s₀ σ.toStrategy τ n) := by
  cases p
  · exact followsStrategy_toStrategy_iff.mp (followsStrategy_X_jointPlay s₀ σ.toStrategy τ)
      n ht hturn
  · exact followsStrategy_toStrategy_iff.mp (followsStrategy_O_jointPlay s₀ τ σ.toStrategy)
      n ht hturn

private lemma jointPlayFor_succ_opp' {p : PicariaPlayer} {s₀ : PicariaPosition}
    {σ τ : PicariaStrategy} {n : ℕ} (ht : ¬ (jointPlayFor p s₀ σ τ n).IsTerminal)
    (hturn : (jointPlayFor p s₀ σ τ n).turn = p.opp) :
    jointPlayFor p s₀ σ τ (n + 1) =
      τ (jointPlayFor p s₀ σ τ n) ((List.range n).map (jointPlayFor p s₀ σ τ)) := by
  cases p <;> simp only [jointPlayFor_X, jointPlayFor_O] at ht hturn ⊢ <;>
    rw [jointPlay_succ, ← jointHistory_eq_map_range] <;> simp only [ht, ↓reduceIte] <;>
    [exact (by rw [hturn]; rfl); exact (by rw [hturn]; rfl)]

/-- On any well-formed position, if player `q` can prevent `q.opp` from winning via a general
history-dependent strategy, then `q` also has a legal positional (memoryless) strategy preventing
`q.opp` from winning against every legal opponent strategy. -/
theorem CanPreventWin.exists_positionalStrategy {q : PicariaPlayer} {s₀ : PicariaPosition}
    (hs₀ : s₀.IsWellFormed) (hprev : CanPreventWin q s₀) :
    ∃ σ : PicariaPositionalStrategy, IsLegalPositionalStrategy q σ ∧
      ∀ τ : PicariaStrategy, IsLegalStrategy q.opp τ →
        ¬ WinsPlay q.opp (jointPlayFor q s₀ σ.toStrategy τ) := by
  classical
  have hsafe : ∀ {pos : PicariaPosition}, pos.IsWellFormed → ¬ InductiveWin q.opp pos →
      ¬ pos.IsTerminal → pos.turn = q →
      ∃ pos', pos.IsLegalMove pos' ∧ ¬ InductiveWin q.opp pos' := by
    intro pos hwf hni ht hturn
    by_contra hnone
    have hturn_opp : pos.turn = q.opp.opp := by rwa [PicariaPlayer.opp_opp]
    exact hni (.opp ht hturn_opp fun pos' hm ↦ by_contra fun hni' ↦ hnone ⟨pos', hm, hni'⟩)
  let σ : PicariaPositionalStrategy := fun cur ↦
    if h : cur.IsWellFormed ∧ ¬ InductiveWin q.opp cur ∧ ¬ cur.IsTerminal ∧ cur.turn = q then
      Classical.choose (hsafe h.1 h.2.1 h.2.2.1 h.2.2.2)
    else
      (fastMoves cur).headD cur
  have hσ : IsLegalPositionalStrategy q σ := by
    intro cur hwf ht hturn
    dsimp only [σ]; split_ifs with h
    · exact (Classical.choose_spec (hsafe h.1 h.2.1 h.2.2.1 h.2.2.2)).1
    · obtain ⟨pos', hm⟩ := hwf.exists_isLegalMove ht
      have hmem : pos' ∈ fastMoves cur := mem_fastMoves_iff.mpr hm
      cases hfm : fastMoves cur with
      | nil => rw [hfm] at hmem; cases hmem
      | cons hd tl => exact mem_fastMoves_iff.mp (by rw [hfm]; exact List.mem_cons_self)
  refine ⟨σ, hσ, fun τ hτ ⟨n, hwin⟩ ↦ ?_⟩
  have hni₀ : ¬ InductiveWin q.opp s₀ := fun hind ↦
    hprev.not_canForceWin ((inductiveWin_iff_canForceWin hs₀).mp hind)
  have hinv : ∀ m, (jointPlayFor q s₀ σ.toStrategy τ m).IsWellFormed ∧
      ¬ InductiveWin q.opp (jointPlayFor q s₀ σ.toStrategy τ m) := fun m ↦ by
    induction m with
    | zero => simpa using ⟨hs₀, hni₀⟩
    | succ m ih =>
      rcases ih with ⟨hwf, hni⟩
      by_cases ht : (jointPlayFor q s₀ σ.toStrategy τ m).IsTerminal
      · rw [jointPlayFor_succ_of_isTerminal' ht]; exact ⟨hwf, hni⟩
      · by_cases hturn : (jointPlayFor q s₀ σ.toStrategy τ m).turn = q
        · rw [jointPlayFor_succ_self_positional ht hturn]
          have hchoose : σ (jointPlayFor q s₀ σ.toStrategy τ m) =
              Classical.choose (hsafe hwf hni ht hturn) := by
            dsimp only [σ]; split_ifs with h
            · rfl
            · exact (h ⟨hwf, hni, ht, hturn⟩).elim
          rw [hchoose]
          have hspec := Classical.choose_spec (hsafe hwf hni ht hturn)
          exact ⟨hwf.of_isLegalMove hspec.1, hspec.2⟩
        · have hturn' : (jointPlayFor q s₀ σ.toStrategy τ m).turn = q.opp := by
            cases q <;> cases h : (jointPlayFor _ s₀ σ.toStrategy τ m).turn <;> simp_all
          rw [jointPlayFor_succ_opp' ht hturn']
          have hm := hτ _ ((List.range m).map (jointPlayFor q s₀ σ.toStrategy τ)) hwf ht hturn'
          exact ⟨hwf.of_isLegalMove hm, fun hind' ↦ hni (.self ht hturn' hm hind')⟩
  exact (hinv n).2 (.won hwin)

/-- Both players possess legal positional strategies from `initialPosition` that prevent the
opponent from winning against arbitrary legal strategies, and their joint play is a drawn infinite
play that is eventually periodic. -/
theorem exists_positional_drawnPlay_and_periodic_initialPosition :
    ∃ σX σO : PicariaPositionalStrategy,
      IsLegalPositionalStrategy .X σX ∧ IsLegalPositionalStrategy .O σO ∧
      (∀ τO : PicariaStrategy, IsLegalStrategy .O τO →
        ¬ WinsPlay .O (jointPlay initialPosition σX.toStrategy τO)) ∧
      (∀ τX : PicariaStrategy, IsLegalStrategy .X τX →
        ¬ WinsPlay .X (jointPlay initialPosition τX σO.toStrategy)) ∧
      IsDrawnPlay (jointPlay initialPosition σX.toStrategy σO.toStrategy) ∧
      ∃ n₀ period : ℕ, 0 < period ∧ ∀ n ≥ n₀,
        jointPlay initialPosition σX.toStrategy σO.toStrategy (n + period) =
          jointPlay initialPosition σX.toStrategy σO.toStrategy n := by
  obtain ⟨σX, hσX, hprevX⟩ := canPreventWin_X_initialPosition.exists_positionalStrategy
    PicariaPosition.isWellFormed_initialPosition
  obtain ⟨σO, hσO, hprevO⟩ := canPreventWin_O_initialPosition.exists_positionalStrategy
    PicariaPosition.isWellFormed_initialPosition
  have hnoO : ∀ τO : PicariaStrategy, IsLegalStrategy .O τO →
      ¬ WinsPlay .O (jointPlay initialPosition σX.toStrategy τO) := fun τO hτO ↦ by
    simpa using hprevX τO hτO
  have hnoX : ∀ τX : PicariaStrategy, IsLegalStrategy .X τX →
      ¬ WinsPlay .X (jointPlay initialPosition τX σO.toStrategy) := fun τX hτX ↦ by
    simpa using hprevO τX hτX
  have hdraw : IsDrawnPlay (jointPlay initialPosition σX.toStrategy σO.toStrategy) :=
    ⟨hnoX σX.toStrategy (isLegalStrategy_toStrategy_iff.mpr hσX),
     hnoO σO.toStrategy (isLegalStrategy_toStrategy_iff.mpr hσO)⟩
  exact ⟨σX, σO, hσX, hσO, hnoO, hnoX, hdraw,
    exists_periodic_of_positional_drawnPlay PicariaPosition.isWellFormed_initialPosition
      hσX hσO hdraw⟩

end Papers.arxiv_1607_04236
