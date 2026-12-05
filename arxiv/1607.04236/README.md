# Eternal Picaria

Lean 4 formalization of Urban Larsson and Israel Rocha, *Eternal Picaria* (`arXiv:1607.04236v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

All ten numbered theorems, lemmas, and corollaries in Section 2 of Urban Larsson and Israel Rocha,
*Eternal Picaria* (`arXiv:1607.04236v1`, 14 July 2016) hold unconditionally as stated and are
proved without extra hypotheses in `Papers/arxiv_1607_04236/LoopAnalysis.lean` and
`Papers/arxiv_1607_04236/TwoStones.lean`.

One enumerative discrepancy in the auxiliary second-phase position count (Section 1 and Section 3)
is recorded below along with its exact reconciliation in `Papers/arxiv_1607_04236/Counting.lean` and
`Papers/arxiv_1607_04236/Reachability.lean`:

### 1. Second-Phase Position Orbit Count (`456` vs `450` vs `408`)

- **Source location (`arXiv:1607.04236v1`)**: `main.tex`, Section 1, lines 156–158 (*"Subsequently
  there are 456 positions modulo symmetries (see Section 3 for details)"*) and Section 3, lines
  2111–2148 (*"Thus we get $225$ orbits. Now, the position graph for the second phase of the game
  contains positions where player X or O is to move. Thus, the position graph for this game contains
  $450$ positions."*).
- **Note**:
  1. Section 1 (line 157) quotes `456 = 2 × 228` second-phase `(board, turn)` orbits modulo
     `DihedralGroup 4` (prior to removing simultaneous three-in-a-row boards), whereas Section 3
     (line 2147) arrives at `450 = 2 × 225` after excluding the `3` board orbits in which `X` and
     `O` simultaneously hold three-in-a-row.
  2. Section 3 (line 2115) excludes those `3` simultaneous-win board orbits because they *"do not
     occur"* during play, leaving `225` board orbits (all `225` of which do occur on plays from the
     empty board), and then multiplies `225` by `2` for `X` or `O` to move to obtain `450`.
     However, because Picaria terminates immediately when a move creates three-in-a-row, any
     `(board, turn)` pair in which the player `turn` *to move* already holds three-in-a-row on
     `board` (`board.HasWin turn`) also cannot occur along any valid play from `initialPosition`.
     There are `21` single-winner board orbits for `X` and `21` for `O`, so `42` of the `450`
     `(board, turn)` orbits are unreachable from `initialPosition`.
- **Lean witness on canonical Picaria carriers**:
  `Papers.arxiv_1607_04236.unreachableNoDoubleWinPosition`
  (`Papers/arxiv_1607_04236/Reachability.lean`) exhibits the concrete second-phase position with `X`
  on `rowLine 0 = {(0, 0), (0, 1), (0, 2)}`, `O` on `{(1, 0), (1, 1), (2, 2)}`, and `turn = .X`,
  together with proofs that it lies in the `450`-orbit `NoDoubleWinSlidingPosition` carrier
  (`Papers.arxiv_1607_04236.isSlidingPhase_unreachableNoDoubleWinPosition`,
  `Papers.arxiv_1607_04236.not_doubleWin_unreachableNoDoubleWinPosition`) yet cannot be reached
  along any valid Picaria play from `initialPosition`
  (`Papers.arxiv_1607_04236.not_isReachablePosition_unreachableNoDoubleWinPosition`).
- **Formalized counts**:
  Both `Counting.lean` and `Reachability.lean` prove every orbit count in the hierarchy via
  `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`:
  - `Papers.arxiv_1607_04236.card_slidingBoardOrbits`: `228` unrestricted `(3, 3, 3)` board
    orbits;
  - `Papers.arxiv_1607_04236.card_slidingPositionOrbits`: `456` unrestricted `(board, turn)`
    orbits;
  - `Papers.arxiv_1607_04236.card_doubleWinSlidingBoardOrbits`: `3` simultaneous-win board
    orbits;
  - `Papers.arxiv_1607_04236.card_noDoubleWinSlidingBoardOrbits` and
    `Papers.arxiv_1607_04236.card_reachableSlidingBoardOrbits`: `225`
    single-winner-or-nonterminal (and reachable) `(3, 3, 3)` board orbits;
  - `Papers.arxiv_1607_04236.card_noDoubleWinSlidingPositionOrbits`: `450` `(board, turn)` orbits
    on non-simultaneous-win boards;
  - `Papers.arxiv_1607_04236.card_reachableSlidingPositionOrbits`: `408` second-phase
    `(board, turn)` orbits reachable from `initialPosition` (`366` non-terminal orbits in
    `Papers.arxiv_1607_04236.card_nonTerminalSlidingPositionOrbits` plus `42` terminal won
    orbits).

## Source & Attribution

- **Title**: *Eternal Picaria*
- **Authors**: Urban Larsson, Israel Rocha
- **Copyright**: Copyright © 2016 Urban Larsson, Israel Rocha (retained under the Creative Commons
  Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/1607.04236](https://arxiv.org/abs/1607.04236), formalized from
  version `arXiv:1607.04236v1` (14 July 2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1607_04236/*.lean`) and
  companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from
  `arXiv:1607.04236v1`, translating the paper's board-game definitions, strategy constructions, and
  enumerative arguments into machine-checked Lean 4 definitions and proofs. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Picaria is a two-player, two-phase three-in-a-row game on a $3 \times 3$ grid (`X` moves first,
three stones per player): in phase 1 players alternate placing stones on empty vertices, and in
phase 2 players alternate sliding one of their stones along an edge of the `20`-edge king-move
graph to an adjacent empty vertex, terminating immediately when a player forms a horizontal,
vertical, or diagonal three-in-a-row line and resulting in an infinite drawn play when neither
player wins.

This formalization is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no open-conjecture
hypotheses (all declarations live in `namespace Papers.arxiv_1607_04236`):
- **Sections 1–2 (Rules, Determinacy, and Play-Analysis)**: Every definition and all ten numbered
  theorems, lemmas, and corollaries in Section 2 are formalized on full history-dependent and
  positional game strategies over `PicariaPosition`, establishing that neither player can force a
  win from `initialPosition` (`isDraw_initialPosition`) and constructing legal positional drawing
  strategies whose joint play is eventually periodic
  (`exists_positional_drawnPlay_and_periodic_initialPosition`).
- **Section 3 (Second-Phase Burnside Enumeration)**: Formalizes the `DihedralGroup 4` Burnside
  computation for second-phase `(3, 3, 3)` boards (`1680` boards, `228` unrestricted board orbits,
  `3` simultaneous three-in-a-row board orbits, `225` reachable board orbits) together with all
  associated `(board, turn)` orbit counts (`456`, `450`, `408` reachable from `initialPosition`,
  and `366` non-terminal; see `## Formalization Notes`).
- **Section 4 (Final Remarks and Open Problems)**: Contains informal remarks illustrating
  $s$-sided polygonal board relatives (without formal winning-line definitions) and open questions
  on multi-stone and handicap variants, with no formal theorems.

## Module Structure & Source Correspondence

| Module | Source Section (`arXiv:1607.04236v1`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1607_04236/Defs.lean` | Section 1 (Figure 1.1) | `PicariaPlayer`, `PicariaCell`, `picariaGraph` (`20` edges), `winningLines` (`8` lines), `PicariaBoard`, `PicariaPosition`, `IsLegalMove`, `IsWellFormed`, non-deadlock `exists_isLegalMove`, fast move evaluators, and phase-two `swapColors` duality |
| `Papers/arxiv_1607_04236/Game.lean` | Sections 1–2 | `IsValidPlayFrom`, `WinsPlay`, `IsDrawnPlay`, `PicariaStrategy`, `PicariaPositionalStrategy`, `jointPlay`, `exists_periodic_of_positional_drawnPlay`, `CanForceWin`, `CanPreventWin`, `IsDraw`, `InductiveWin` determinacy, and `ForcesWithin` |
| `Papers/arxiv_1607_04236/Symmetry.lean` | Sections 2.1–2.2 | `DihedralGroup 4` action on cells, `picariaGraph`, `winningLines`, boards, positions, and game outcomes; `loopPosition`, `IsLoopPosition`, `dualLoopPosition`, `IsDualLoopPosition` (`8`-element orbits) |
| `Papers/arxiv_1607_04236/LoopAnalysis.lean` | Sections 2.1–2.2 (Theorem 1, Lemmas 2–4, Theorem 5) | Theorem 1 (`canPreventWin_X_initialPosition`, `canForceWin_X_posCenterXSideO`), Lemma 2 (`IsLoopPosition.holds_center_step`, `IsLoopPosition.holds_center_return`), Lemma 3 (`IsDualLoopPosition.exists_strategy_force_cycle`, `IsDualLoopPosition.canPreventWin_O`), Lemma 4 (`IsLoopPosition.canPreventWin_O_of_leave_center`, `IsLoopPosition.not_winsPlay_X_of_leaves_center`), and Theorem 5 (`IsLoopPosition.canPreventWin_O`, `IsLoopPosition.isDraw`) |
| `Papers/arxiv_1607_04236/TwoStones.lean` | Sections 2.3–2.4 (Lemmas 6–8, Theorem 9, Corollary 10) | Lemma 6 (`canPreventWin_O_posCornerXCenterO`), Lemma 7 (`canPreventWin_O_posSideXCenterO`), Lemma 8 (`canPreventWin_O_posCenterXCornerO`), Theorem 9 (`canPreventWin_O_initialPosition`), Corollary 10 (`isDraw_initialPosition`), and periodic positional draw (`exists_positional_drawnPlay_and_periodic_initialPosition`) |
| `Papers/arxiv_1607_04236/Counting.lean` | Section 1 (line 157) & Section 3 | Burnside enumeration of `SlidingBoard` (`1680` boards, `228` orbits), `SlidingPosition` (`456` orbits), `DoubleWinSlidingBoard` (`3` orbits), `NoDoubleWinSlidingBoard` (`225` orbits), and `NoDoubleWinSlidingPosition` (`450` orbits) |
| `Papers/arxiv_1607_04236/Reachability.lean` | Sections 1 & 3 | `IsReachablePosition` from `initialPosition`, equivalence with `IsWellFormed` on phase-two positions, `unreachableNoDoubleWinPosition` witness, and sharp orbit counts (`225` reachable board orbits, `408` reachable position orbits, `366` non-terminal position orbits) |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1607_04236
```
