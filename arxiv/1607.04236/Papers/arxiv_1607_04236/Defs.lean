module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Picaria Board, Move Graph, Two-Phase Rules, and Color-Swap Duality

Foundational board, graph, winning-line, two-phase legality, non-deadlock, fast move-enumeration,
and phase-two color-swap definitions for Picaria on the $3 \times 3$ grid, formalized for Urban
Larsson and Israel Rocha, *Eternal Picaria* (`arXiv:1607.04236v1`).

## Main declarations
- **Players, cells, move graph, winning lines**: `Papers.arxiv_1607_04236.PicariaPlayer`,
  `Papers.arxiv_1607_04236.PicariaCell`, `Papers.arxiv_1607_04236.picariaGraph`,
  `Papers.arxiv_1607_04236.winningLines`, `Papers.arxiv_1607_04236.HasThreeInARow`.
- **Boards, positions, rules, non-deadlock**: `Papers.arxiv_1607_04236.PicariaBoard`,
  `Papers.arxiv_1607_04236.PicariaPosition`, `Papers.arxiv_1607_04236.emptyBoard`,
  `Papers.arxiv_1607_04236.initialPosition`,
  `Papers.arxiv_1607_04236.PicariaPosition.IsLegalMove`,
  `Papers.arxiv_1607_04236.PicariaPosition.legalMoves`,
  `Papers.arxiv_1607_04236.PicariaPosition.IsWellFormed`,
  `Papers.arxiv_1607_04236.PicariaPosition.IsWellFormed.exists_isLegalMove`.
- **Fast evaluators and phase-two color swap**: `Papers.arxiv_1607_04236.fastHasWin`,
  `Papers.arxiv_1607_04236.fastMoves`, `Papers.arxiv_1607_04236.PicariaBoard.swapColors`,
  `Papers.arxiv_1607_04236.PicariaPosition.swapColors`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 1 (Introduction and Figure 1.1): `PicariaPlayer`, `PicariaCell`,
  `picariaGraph`, `winningLines`, `PicariaBoard`, `PicariaPosition`, `IsLegalMove`, and phase-2
  color-swap symmetry.
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Players -/
/-- The two players of Picaria: `X` (first player) and `O` (second player). -/
inductive PicariaPlayer : Type
  | X
  | O

namespace PicariaPlayer
/-- Decidable equality on `PicariaPlayer`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq PicariaPlayer
  | .X, .X => isTrue rfl
  | .X, .O => isFalse (fun h ↦ PicariaPlayer.noConfusion h)
  | .O, .X => isFalse (fun h ↦ PicariaPlayer.noConfusion h)
  | .O, .O => isTrue rfl
attribute [instance] instDecidableEq
/-- Finite type instance on `PicariaPlayer` with the two elements `.X` and `.O`. -/
instance instFintype : Fintype PicariaPlayer where
  elems := {.X, .O}
  complete := fun | .X => by simp | .O => by simp
@[simp] theorem card_picariaPlayer : Fintype.card PicariaPlayer = 2 := by decide
/-- `PicariaPlayer` has two distinct players. -/
instance instNontrivial : Nontrivial PicariaPlayer :=
  ⟨⟨.X, .O, fun h ↦ PicariaPlayer.noConfusion h⟩⟩
/-- The opposing player (`X` maps to `O` and `O` maps to `X`). -/
def opp : PicariaPlayer → PicariaPlayer | .X => .O | .O => .X
/-- Definitional characterization of `PicariaPlayer.opp`. -/
theorem opp_def (p : PicariaPlayer) :
    p.opp = match p with | .X => .O | .O => .X := by cases p <;> rfl
@[simp, grind =] theorem opp_X : PicariaPlayer.X.opp = .O := rfl
@[simp, grind =] theorem opp_O : PicariaPlayer.O.opp = .X := rfl
@[simp, grind =] theorem opp_opp (p : PicariaPlayer) : p.opp.opp = p := by cases p <;> rfl
@[simp] theorem opp_ne_self (p : PicariaPlayer) : p.opp ≠ p := by cases p <;> simp
/-- `PicariaPlayer.opp` is injective. -/
theorem opp_injective : Function.Injective opp := by
  intro a b h; cases a <;> cases b <;> simp_all
@[simp] theorem opp_eq_iff_eq_opp {p q : PicariaPlayer} : p.opp = q ↔ p = q.opp := by
  cases p <;> cases q <;> simp

end PicariaPlayer

/-! ### Cells, Move Graph, and Winning Lines -/
/-- A cell on the $3 \times 3$ Picaria board. -/
abbrev PicariaCell : Type := Fin 3 × Fin 3
/-- The center cell `(1, 1)` of the $3 \times 3$ Picaria board. -/
def centerCell : PicariaCell := (1, 1)
/-- Predicate asserting that a cell `c` is one of the four corner cells. -/
def IsCornerCell (c : PicariaCell) : Prop := (c.1 = 0 ∨ c.1 = 2) ∧ (c.2 = 0 ∨ c.2 = 2)
/-- Predicate asserting that a cell `c` is one of the four side-midpoint cells. -/
def IsSideCell (c : PicariaCell) : Prop :=
  (c.1 = 1 ∧ (c.2 = 0 ∨ c.2 = 2)) ∨ (c.2 = 1 ∧ (c.1 = 0 ∨ c.1 = 2))
/-- Definitional unfolding of `IsCornerCell`. -/
theorem isCornerCell_def (c : PicariaCell) :
    IsCornerCell c = ((c.1 = 0 ∨ c.1 = 2) ∧ (c.2 = 0 ∨ c.2 = 2)) := rfl
@[simp, grind =] theorem isCornerCell_iff (c : PicariaCell) :
    IsCornerCell c ↔ (c.1 = 0 ∨ c.1 = 2) ∧ (c.2 = 0 ∨ c.2 = 2) := Iff.rfl
/-- Definitional unfolding of `IsSideCell`. -/
theorem isSideCell_def (c : PicariaCell) :
    IsSideCell c = ((c.1 = 1 ∧ (c.2 = 0 ∨ c.2 = 2)) ∨ (c.2 = 1 ∧ (c.1 = 0 ∨ c.1 = 2))) := rfl
@[simp, grind =] theorem isSideCell_iff (c : PicariaCell) :
    IsSideCell c ↔ (c.1 = 1 ∧ (c.2 = 0 ∨ c.2 = 2)) ∨ (c.2 = 1 ∧ (c.1 = 0 ∨ c.1 = 2)) := Iff.rfl
/-- Decidability of `IsCornerCell`. -/
@[instance_reducible] def instDecidablePredIsCornerCell : DecidablePred IsCornerCell :=
  fun c ↦ decidable_of_iff _ (isCornerCell_iff c).symm
attribute [instance] instDecidablePredIsCornerCell
/-- Decidability of `IsSideCell`. -/
@[instance_reducible] def instDecidablePredIsSideCell : DecidablePred IsSideCell :=
  fun c ↦ decidable_of_iff _ (isSideCell_iff c).symm
attribute [instance] instDecidablePredIsSideCell
/-- Every cell of the $3 \times 3$ board is either the center, a corner, or a side midpoint. -/
theorem cell_trichotomy (c : PicariaCell) :
    c = centerCell ∨ IsCornerCell c ∨ IsSideCell c := by revert c; decide
/-- The center cell is not a corner cell. -/
theorem not_isCornerCell_centerCell : ¬ IsCornerCell centerCell := by decide
/-- The center cell is not a side-midpoint cell. -/
theorem not_isSideCell_centerCell : ¬ IsSideCell centerCell := by decide
/-- No cell is simultaneously a corner cell and a side-midpoint cell. -/
theorem not_isCornerCell_and_isSideCell (c : PicariaCell) :
    ¬ (IsCornerCell c ∧ IsSideCell c) := by revert c; decide
/-- A corner cell is distinct from the center cell. -/
theorem IsCornerCell.ne_centerCell {c : PicariaCell} (hc : IsCornerCell c) : c ≠ centerCell :=
  fun h ↦ not_isCornerCell_centerCell (h ▸ hc)
/-- A side-midpoint cell is distinct from the center cell. -/
theorem IsSideCell.ne_centerCell {c : PicariaCell} (hc : IsSideCell c) : c ≠ centerCell :=
  fun h ↦ not_isSideCell_centerCell (h ▸ hc)
/-- A corner cell is not a side-midpoint cell. -/
theorem IsCornerCell.not_isSideCell {c : PicariaCell} (hc : IsCornerCell c) : ¬ IsSideCell c :=
  fun hs ↦ not_isCornerCell_and_isSideCell c ⟨hc, hs⟩
/-- A side-midpoint cell is not a corner cell. -/
theorem IsSideCell.not_isCornerCell {c : PicariaCell} (hc : IsSideCell c) : ¬ IsCornerCell c :=
  fun hk ↦ not_isCornerCell_and_isSideCell c ⟨hk, hc⟩
/-- The Picaria move graph on the $3 \times 3$ grid: king adjacency (Chebyshev distance `1`). -/
def picariaGraph : SimpleGraph PicariaCell where
  Adj u v := u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp] theorem picariaGraph_adj_iff (u v : PicariaCell) : picariaGraph.Adj u v ↔
    u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1 := Iff.rfl
/-- Decidable adjacency for `picariaGraph`. -/
@[instance_reducible] def instDecidableRelPicariaGraphAdj : DecidableRel picariaGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (picariaGraph_adj_iff u v).symm
attribute [instance] instDecidableRelPicariaGraphAdj
/-- The center cell is adjacent in `picariaGraph` to every other cell. -/
theorem picariaGraph_adj_centerCell_iff (c : PicariaCell) :
    picariaGraph.Adj centerCell c ↔ c ≠ centerCell := by revert c; decide
/-- The center cell has degree `8` in `picariaGraph`. -/
theorem degree_picariaGraph_centerCell : picariaGraph.degree centerCell = 8 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide
/-- The Picaria move graph has `20` edges. -/
theorem card_edgeFinset_picariaGraph : picariaGraph.edgeFinset.card = 20 := by
  have hsum : ∑ v : PicariaCell, picariaGraph.degree v = 40 := by
    simp_rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide
  have hhs := picariaGraph.sum_degrees_eq_twice_card_edges; omega
/-- The horizontal three-in-a-row line in row `r`. -/
def rowLine (r : Fin 3) : Finset PicariaCell := {(r, 0), (r, 1), (r, 2)}
@[simp] theorem mem_rowLine_iff (r : Fin 3) (c : PicariaCell) :
    c ∈ rowLine r ↔ c.1 = r := by revert r c; decide
/-- The vertical three-in-a-row line in column `c`. -/
def colLine (c : Fin 3) : Finset PicariaCell := {(0, c), (1, c), (2, c)}
@[simp] theorem mem_colLine_iff (c : Fin 3) (p : PicariaCell) :
    p ∈ colLine c ↔ p.2 = c := by revert c p; decide
/-- The main diagonal winning line `{(0, 0), (1, 1), (2, 2)}`. -/
def mainDiagLine : Finset PicariaCell := {(0, 0), (1, 1), (2, 2)}
/-- The anti-diagonal winning line `{(0, 2), (1, 1), (2, 0)}`. -/
def antiDiagLine : Finset PicariaCell := {(0, 2), (1, 1), (2, 0)}
/-- The finite set of all `8` winning three-in-a-row lines on the $3 \times 3$ Picaria board. -/
def winningLines : Finset (Finset PicariaCell) :=
  {rowLine 0, rowLine 1, rowLine 2, colLine 0, colLine 1, colLine 2, mainDiagLine, antiDiagLine}
@[simp] theorem rowLine_mem_winningLines (r : Fin 3) : rowLine r ∈ winningLines := by
  fin_cases r <;> simp [winningLines]
@[simp] theorem colLine_mem_winningLines (c : Fin 3) : colLine c ∈ winningLines := by
  fin_cases c <;> simp [winningLines]
private lemma line_ne {L₁ L₂ : Finset PicariaCell} {c : PicariaCell}
    (h1 : c ∈ L₁) (h2 : c ∉ L₂) : L₁ ≠ L₂ := fun h ↦ h2 (h ▸ h1)
/-- There are exactly `8` winning three-in-a-row lines. -/
@[simp] theorem card_winningLines : winningLines.card = 8 := by
  have hrr : ∀ a b : Fin 3, a ≠ b → rowLine a ≠ rowLine b :=
    fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide
  have hcc : ∀ a b : Fin 3, a ≠ b → colLine a ≠ colLine b :=
    fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide
  have hr : ∀ r c, rowLine r ≠ colLine c :=
    fun r c ↦ line_ne (c := (r, c + 1)) (by simp) (by simp)
  have hmd_r : ∀ r, rowLine r ≠ mainDiagLine := fun r ↦ by fin_cases r <;> decide
  have had_r : ∀ r, rowLine r ≠ antiDiagLine := fun r ↦ by fin_cases r <;> decide
  have hmd_c : ∀ c, colLine c ≠ mainDiagLine := fun c ↦ by fin_cases c <;> decide
  have had_c : ∀ c, colLine c ≠ antiDiagLine := fun c ↦ by fin_cases c <;> decide
  rw [winningLines,
    Finset.card_insert_of_notMem (by
      simp [hrr 0 1 (by decide), hrr 0 2 (by decide), hr, hmd_r, had_r]),
    Finset.card_insert_of_notMem (by simp [hrr 1 2 (by decide), hr, hmd_r, had_r]),
    Finset.card_insert_of_notMem (by simp [hr, hmd_r, had_r]),
    Finset.card_insert_of_notMem (by
      simp [hcc 0 1 (by decide), hcc 0 2 (by decide), hmd_c, had_c]),
    Finset.card_insert_of_notMem (by simp [hcc 1 2 (by decide), hmd_c, had_c]),
    Finset.card_insert_of_notMem (by simp [hmd_c, had_c]), Finset.card_pair (by decide)]
/-- Every winning line contains exactly `3` cells. -/
theorem card_mem_winningLines {L : Finset PicariaCell} (hL : L ∈ winningLines) : L.card = 3 := by
  simp only [winningLines, Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
/-- Predicate asserting that `S` contains a winning three-in-a-row line. -/
def HasThreeInARow (S : Finset PicariaCell) : Prop := ∃ L ∈ winningLines, L ⊆ S
/-- Definitional unfolding of `HasThreeInARow`. -/
theorem hasThreeInARow_def (S : Finset PicariaCell) :
    HasThreeInARow S = ∃ L ∈ winningLines, L ⊆ S := rfl
@[simp, grind =] theorem hasThreeInARow_iff {S : Finset PicariaCell} :
    HasThreeInARow S ↔ ∃ L ∈ winningLines, L ⊆ S := Iff.rfl
/-- Decidability of `HasThreeInARow`. -/
@[instance_reducible] def instDecidablePredHasThreeInARow : DecidablePred HasThreeInARow :=
  fun S ↦ decidable_of_iff (∃ L ∈ winningLines, L ⊆ S) hasThreeInARow_iff.symm
attribute [instance] instDecidablePredHasThreeInARow
/-- Containing a three-in-a-row line is monotone under subset inclusion. -/
theorem HasThreeInARow.mono {S T : Finset PicariaCell} (hST : S ⊆ T) (hS : HasThreeInARow S) :
    HasThreeInARow T := by rcases hS with ⟨L, hL, hLS⟩; exact ⟨L, hL, hLS.trans hST⟩
/-- Any set of strictly fewer than `3` cells cannot contain a three-in-a-row line. -/
theorem card_lt_three_not_hasThreeInARow {S : Finset PicariaCell} (hcard : S.card < 3) :
    ¬ HasThreeInARow S := by
  rintro ⟨L, hL, hLS⟩; have := card_mem_winningLines hL; have := Finset.card_le_card hLS; omega

/-! ### Boards and Positions -/
/-- A Picaria board configuration assigning to each of the `9` cells either a stone or `none`. -/
@[ext]
structure PicariaBoard where
  /-- Occupancy of each cell on the board. -/
  cell : PicariaCell → Option PicariaPlayer

/-- The empty board with no stones placed. -/
def emptyBoard : PicariaBoard := ⟨fun _ ↦ none⟩

namespace PicariaBoard
/-- Equivalence between `PicariaBoard` and functions `PicariaCell → Option PicariaPlayer`. -/
def equivFun : PicariaBoard ≃ (PicariaCell → Option PicariaPlayer) where
  toFun b := b.cell
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivFun_apply (b : PicariaBoard) : equivFun b = b.cell := rfl
@[simp] theorem equivFun_symm_apply_cell (f : PicariaCell → Option PicariaPlayer)
    (c : PicariaCell) : (equivFun.symm f).cell c = f c := rfl
/-- Decidable equality on `PicariaBoard` via cellwise comparison. -/
@[instance_reducible]
def instDecidableEq : DecidableEq PicariaBoard :=
  fun b₁ b₂ ↦ decidable_of_iff (∀ c : PicariaCell, b₁.cell c = b₂.cell c)
    ⟨fun h ↦ PicariaBoard.ext (funext h), fun h c ↦ congrArg (fun b ↦ b.cell c) h⟩
attribute [instance] instDecidableEq
/-- Finite type instance on `PicariaBoard`. -/
instance instFintype : Fintype PicariaBoard :=
  Fintype.ofEquiv (PicariaCell → Option PicariaPlayer) equivFun.symm
/-- There are `3 ^ 9` Picaria boards. -/
@[simp]
theorem card_picariaBoard : Fintype.card PicariaBoard = 3 ^ 9 := by
  rw [Fintype.card_congr equivFun, Fintype.card_fun]; simp
/-- Construct a board from `xs` and `os` cell sets (`xs` takes precedence if they overlap). -/
def ofSets (xs os : Finset PicariaCell) : PicariaBoard :=
  ⟨fun c ↦ if c ∈ xs then some .X else if c ∈ os then some .O else none⟩
/-- The set of cells occupied by player `p` on board `b`. -/
def stoneSet (b : PicariaBoard) (p : PicariaPlayer) : Finset PicariaCell :=
  Finset.univ.filter (fun c ↦ b.cell c = some p)
/-- The number of stones of player `p` on board `b`. -/
def stoneCount (b : PicariaBoard) (p : PicariaPlayer) : ℕ := (b.stoneSet p).card
/-- The set of empty cells on board `b`. -/
def emptySet (b : PicariaBoard) : Finset PicariaCell :=
  Finset.univ.filter (fun c ↦ b.cell c = none)
@[simp] theorem mem_stoneSet_iff (b : PicariaBoard) (p : PicariaPlayer) (c : PicariaCell) :
    c ∈ b.stoneSet p ↔ b.cell c = some p := by simp [stoneSet]
@[simp] theorem mem_emptySet_iff (b : PicariaBoard) (c : PicariaCell) :
    c ∈ b.emptySet ↔ b.cell c = none := by simp [emptySet]
@[simp] theorem cell_emptyBoard (c : PicariaCell) : emptyBoard.cell c = none := rfl
@[simp] theorem stoneSet_emptyBoard (p : PicariaPlayer) :
    emptyBoard.stoneSet p = ∅ := by ext c; simp
@[simp] theorem stoneCount_emptyBoard (p : PicariaPlayer) :
    emptyBoard.stoneCount p = 0 := by simp [stoneCount]
@[simp] theorem stoneSet_ofSets_X (xs os : Finset PicariaCell) :
    (ofSets xs os).stoneSet .X = xs := by
  ext c; simp only [mem_stoneSet_iff, ofSets]; split_ifs <;> simp_all
@[simp] theorem stoneSet_ofSets_O {xs os : Finset PicariaCell} (hdisj : Disjoint xs os) :
    (ofSets xs os).stoneSet .O = os := by
  ext c; simp only [mem_stoneSet_iff, ofSets]
  split_ifs with h1 h2 <;> simp [*, Finset.disjoint_left.mp hdisj]
/-- The stone sets of `X` and `O` on any board are disjoint. -/
theorem disjoint_stoneSet (b : PicariaBoard) : Disjoint (b.stoneSet .X) (b.stoneSet .O) := by
  rw [Finset.disjoint_left]; intro c hcX hcO
  simp only [mem_stoneSet_iff] at hcX hcO; rw [hcX] at hcO; cases hcO
/-- The stone sets of `p` and `p.opp` on any board are disjoint. -/
theorem disjoint_stoneSet_opp (b : PicariaBoard) (p : PicariaPlayer) :
    Disjoint (b.stoneSet p) (b.stoneSet p.opp) := by
  cases p <;> [exact b.disjoint_stoneSet; exact b.disjoint_stoneSet.symm]
/-- On every board, the `X`-stones, `O`-stones, and empty cells partition the `9` board cells. -/
theorem stoneCount_X_add_stoneCount_O_add_empty (b : PicariaBoard) :
    b.stoneCount .X + b.stoneCount .O + b.emptySet.card = 9 := by
  have hunion : b.stoneSet .X ∪ b.stoneSet .O ∪ b.emptySet = Finset.univ := by
    ext c; simp only [Finset.mem_union, mem_stoneSet_iff, mem_emptySet_iff, Finset.mem_univ,
      iff_true]
    cases h : b.cell c with
    | none => right; rfl
    | some p => cases p <;> [left; left] <;> [left; right] <;> rfl
  have hd2 : Disjoint (b.stoneSet .X ∪ b.stoneSet .O) b.emptySet := by
    rw [Finset.disjoint_left]; intro c hc he
    simp only [Finset.mem_union, mem_stoneSet_iff, mem_emptySet_iff] at hc he
    rcases hc with hc | hc <;> rw [hc] at he <;> cases he
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint b.disjoint_stoneSet,
    Finset.card_univ] at hcard
  simpa [stoneCount] using hcard
/-- Predicate asserting that player `p` has three-in-a-row on board `b`. -/
def HasWin (b : PicariaBoard) (p : PicariaPlayer) : Prop := HasThreeInARow (b.stoneSet p)
/-- Definitional unfolding of `PicariaBoard.HasWin`. -/
theorem hasWin_def (b : PicariaBoard) (p : PicariaPlayer) :
    b.HasWin p = HasThreeInARow (b.stoneSet p) := rfl
@[simp, grind =] theorem hasWin_iff {b : PicariaBoard} {p : PicariaPlayer} :
    b.HasWin p ↔ HasThreeInARow (b.stoneSet p) := Iff.rfl
/-- Decidability of `PicariaBoard.HasWin`. -/
@[instance_reducible] def instDecidableHasWin (b : PicariaBoard) (p : PicariaPlayer) :
    Decidable (b.HasWin p) := decidable_of_iff (HasThreeInARow (b.stoneSet p)) hasWin_iff.symm
attribute [instance] instDecidableHasWin
/-- Place a stone of player `p` at cell `v`. -/
def place (b : PicariaBoard) (v : PicariaCell) (p : PicariaPlayer) : PicariaBoard :=
  ⟨Function.update b.cell v (some p)⟩
/-- Slide a stone of player `p` from `u` to `v`. -/
def slide (b : PicariaBoard) (u v : PicariaCell) (p : PicariaPlayer) : PicariaBoard :=
  ⟨Function.update (Function.update b.cell u none) v (some p)⟩
@[simp] theorem cell_place (b : PicariaBoard) (v c : PicariaCell) (p : PicariaPlayer) :
    (b.place v p).cell c = if c = v then some p else b.cell c := by simp [place, Function.update]
@[simp] theorem cell_slide (b : PicariaBoard) (u v c : PicariaCell) (p : PicariaPlayer) :
    (b.slide u v p).cell c = if c = v then some p else if c = u then none else b.cell c := by
  simp [slide, Function.update]
@[simp] theorem stoneSet_place_self (b : PicariaBoard) (v : PicariaCell) (p : PicariaPlayer) :
    (b.place v p).stoneSet p = insert v (b.stoneSet p) := by
  ext c; simp only [mem_stoneSet_iff, cell_place, Finset.mem_insert]
  split_ifs with h <;> simp [*]
@[simp] theorem stoneSet_place_opp (b : PicariaBoard) {v : PicariaCell} {p : PicariaPlayer}
    (hv : b.cell v ≠ some p.opp) : (b.place v p).stoneSet p.opp = b.stoneSet p.opp := by
  ext c; simp only [mem_stoneSet_iff, cell_place]
  split_ifs with h
  · subst h; simp [hv, (PicariaPlayer.opp_ne_self p).symm]
  · rfl
/-- Placing a stone on an empty cell increments `stoneCount p` by `1`. -/
theorem stoneCount_place_self (b : PicariaBoard) {v : PicariaCell} {p : PicariaPlayer}
    (hv : b.cell v = none) : (b.place v p).stoneCount p = b.stoneCount p + 1 := by
  have hnot : v ∉ b.stoneSet p := by simp [hv]
  simp [stoneCount, Finset.card_insert_of_notMem hnot]
/-- Placing a stone on an empty cell preserves `stoneCount p.opp`. -/
theorem stoneCount_place_opp (b : PicariaBoard) {v : PicariaCell} {p : PicariaPlayer}
    (hv : b.cell v = none) : (b.place v p).stoneCount p.opp = b.stoneCount p.opp := by
  have hne : b.cell v ≠ some p.opp := by simp [hv]
  simp [stoneCount, stoneSet_place_opp b hne]
@[simp] theorem stoneSet_slide_self (b : PicariaBoard) {u v : PicariaCell} {p : PicariaPlayer}
    (huv : u ≠ v) : (b.slide u v p).stoneSet p = insert v ((b.stoneSet p).erase u) := by
  ext c; simp only [mem_stoneSet_iff, cell_slide, Finset.mem_insert, Finset.mem_erase]
  by_cases hcv : c = v <;> by_cases hcu : c = u <;> simp [hcv, hcu, huv.symm]
@[simp] theorem stoneSet_slide_opp (b : PicariaBoard) {u v : PicariaCell} {p : PicariaPlayer}
    (hu : b.cell u = some p) (hv : b.cell v = none) :
    (b.slide u v p).stoneSet p.opp = b.stoneSet p.opp := by
  ext c; simp only [mem_stoneSet_iff, cell_slide]
  by_cases hcv : c = v <;> by_cases hcu : c = u <;>
    simp [hcv, hcu, hu, hv, (PicariaPlayer.opp_ne_self p).symm]
/-- Sliding a stone from an occupied cell to an empty cell preserves both players' stone counts. -/
theorem stoneCount_slide (b : PicariaBoard) {u v : PicariaCell} {p : PicariaPlayer}
    (hu : b.cell u = some p) (hv : b.cell v = none) (q : PicariaPlayer) :
    (b.slide u v p).stoneCount q = b.stoneCount q := by
  have huv : u ≠ v := by rintro rfl; rw [hu] at hv; cases hv
  rcases eq_or_ne q p with rfl | hqp
  · have hu_mem : u ∈ b.stoneSet q := by simpa using hu
    rw [stoneCount, stoneSet_slide_self b huv, Finset.card_insert_of_notMem (by simp [hv]),
      Finset.card_erase_of_mem hu_mem, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u, hu_mem⟩)]; rfl
  · have hq : q = p.opp := by cases q <;> cases p <;> simp_all
    subst hq; simp [stoneCount, stoneSet_slide_opp b hu hv]
end PicariaBoard

/-- A Picaria game position consisting of a board configuration and the player to move. -/
@[ext] structure PicariaPosition where
  /-- Current board state. -/
  board : PicariaBoard
  /-- Player whose turn it is to move. -/
  turn : PicariaPlayer

/-- The initial Picaria position: empty board with `X` to move. -/
def initialPosition : PicariaPosition := ⟨emptyBoard, .X⟩

namespace PicariaPosition
/-- Equivalence between `PicariaPosition` and `PicariaBoard × PicariaPlayer`. -/
def equivProd : PicariaPosition ≃ PicariaBoard × PicariaPlayer where
  toFun pos := (pos.board, pos.turn); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem equivProd_apply (pos : PicariaPosition) :
    equivProd pos = (pos.board, pos.turn) := rfl
@[simp] theorem equivProd_symm_apply (p : PicariaBoard × PicariaPlayer) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl
/-- Decidable equality on `PicariaPosition`. -/
@[instance_reducible] def instDecidableEq : DecidableEq PicariaPosition :=
  fun a b ↦ decidable_of_iff (a.board = b.board ∧ a.turn = b.turn)
    ⟨fun ⟨hb, ht⟩ ↦ PicariaPosition.ext hb ht, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
attribute [instance] instDecidableEq
/-- Finite type instance on `PicariaPosition`. -/
instance instFintype : Fintype PicariaPosition :=
  Fintype.ofEquiv (PicariaBoard × PicariaPlayer) equivProd.symm

/-! ### Two-Phase Rules, Legal Moves, and Well-Formedness -/
/-- A position is terminal if either player already has three-in-a-row. -/
def IsTerminal (pos : PicariaPosition) : Prop := pos.board.HasWin .X ∨ pos.board.HasWin .O
/-- Definitional unfolding of `PicariaPosition.IsTerminal`. -/
theorem isTerminal_def (pos : PicariaPosition) :
    pos.IsTerminal = (pos.board.HasWin .X ∨ pos.board.HasWin .O) := rfl
@[simp, grind =] theorem isTerminal_iff {pos : PicariaPosition} :
    pos.IsTerminal ↔ pos.board.HasWin .X ∨ pos.board.HasWin .O := Iff.rfl
/-- Decidability of `PicariaPosition.IsTerminal`. -/
@[instance_reducible] def instDecidablePredIsTerminal : DecidablePred IsTerminal :=
  fun pos ↦ decidable_of_iff (pos.board.HasWin .X ∨ pos.board.HasWin .O) isTerminal_iff.symm
attribute [instance] instDecidablePredIsTerminal
/-- Player `p` wins at position `pos` when `p` has three-in-a-row and `p.opp` does not. -/
def WinsPosition (pos : PicariaPosition) (p : PicariaPlayer) : Prop :=
  pos.board.HasWin p ∧ ¬ pos.board.HasWin p.opp
/-- Definitional unfolding of `PicariaPosition.WinsPosition`. -/
theorem winsPosition_def (pos : PicariaPosition) (p : PicariaPlayer) :
    pos.WinsPosition p = (pos.board.HasWin p ∧ ¬ pos.board.HasWin p.opp) := rfl
@[simp, grind =] theorem winsPosition_iff {pos : PicariaPosition} {p : PicariaPlayer} :
    pos.WinsPosition p ↔ pos.board.HasWin p ∧ ¬ pos.board.HasWin p.opp := Iff.rfl
/-- Decidability of `PicariaPosition.WinsPosition`. -/
@[instance_reducible] def instDecidableWinsPosition (pos : PicariaPosition) (p : PicariaPlayer) :
    Decidable (pos.WinsPosition p) :=
  decidable_of_iff (pos.board.HasWin p ∧ ¬ pos.board.HasWin p.opp) winsPosition_iff.symm
attribute [instance] instDecidableWinsPosition
/-- Any winning position is terminal. -/
theorem WinsPosition.isTerminal {pos : PicariaPosition} {p : PicariaPlayer}
    (h : pos.WinsPosition p) : pos.IsTerminal := by cases p <;> simp_all
/-- At most one player can win at a single position. -/
theorem WinsPosition.not_winsPosition_opp {pos : PicariaPosition} {p : PicariaPlayer}
    (h : pos.WinsPosition p) : ¬ pos.WinsPosition p.opp :=
  fun h' ↦ h.2 (by simpa using h'.1)
/-- Position `pos` is in the placement phase if the player to move has fewer than `3` stones. -/
def IsPlacementPhase (pos : PicariaPosition) : Prop := pos.board.stoneCount pos.turn < 3
/-- Definitional unfolding of `PicariaPosition.IsPlacementPhase`. -/
theorem isPlacementPhase_def (pos : PicariaPosition) :
    pos.IsPlacementPhase = (pos.board.stoneCount pos.turn < 3) := rfl
@[simp, grind =] theorem isPlacementPhase_iff {pos : PicariaPosition} :
    pos.IsPlacementPhase ↔ pos.board.stoneCount pos.turn < 3 := Iff.rfl
/-- Decidability of `PicariaPosition.IsPlacementPhase`. -/
@[instance_reducible] def instDecidablePredIsPlacementPhase : DecidablePred IsPlacementPhase :=
  fun pos ↦ decidable_of_iff (pos.board.stoneCount pos.turn < 3) isPlacementPhase_iff.symm
attribute [instance] instDecidablePredIsPlacementPhase
/-- Position `pos` is in the sliding phase if both players have `3` stones on the board. -/
def IsSlidingPhase (pos : PicariaPosition) : Prop :=
  pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3
/-- Definitional unfolding of `PicariaPosition.IsSlidingPhase`. -/
theorem isSlidingPhase_def (pos : PicariaPosition) :
    pos.IsSlidingPhase = (pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3) := rfl
@[simp, grind =] theorem isSlidingPhase_iff {pos : PicariaPosition} :
    pos.IsSlidingPhase ↔ pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3 := Iff.rfl
/-- Decidability of `PicariaPosition.IsSlidingPhase`. -/
@[instance_reducible] def instDecidablePredIsSlidingPhase : DecidablePred IsSlidingPhase :=
  fun pos ↦ decidable_of_iff
    (pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3) isSlidingPhase_iff.symm
attribute [instance] instDecidablePredIsSlidingPhase
/-- No position is simultaneously in the placement phase and the sliding phase. -/
theorem IsSlidingPhase.not_isPlacementPhase {pos : PicariaPosition} (h : pos.IsSlidingPhase) :
    ¬ pos.IsPlacementPhase := by
  cases ht : pos.turn <;> simp [IsPlacementPhase, ht, h.1, h.2]
/-- Legal one-ply transition relation `pos → pos'` in two-phase Picaria. -/
def IsLegalMove (pos pos' : PicariaPosition) : Prop :=
  ¬ pos.IsTerminal ∧ pos'.turn = pos.turn.opp ∧
    ((pos.IsPlacementPhase ∧
        ∃ v : PicariaCell, pos.board.cell v = none ∧ pos'.board = pos.board.place v pos.turn) ∨
     (pos.IsSlidingPhase ∧
        ∃ u v : PicariaCell, pos.board.cell u = some pos.turn ∧ pos.board.cell v = none ∧
          picariaGraph.Adj u v ∧ pos'.board = pos.board.slide u v pos.turn))
/-- Computable finite set of all legal successor positions from `pos`. -/
def legalMoves (pos : PicariaPosition) : Finset PicariaPosition :=
  if pos.IsTerminal then ∅
  else if pos.IsPlacementPhase then
    pos.board.emptySet.image (fun v ↦ ⟨pos.board.place v pos.turn, pos.turn.opp⟩)
  else if pos.IsSlidingPhase then
    (((pos.board.stoneSet pos.turn) ×ˢ pos.board.emptySet).filter
      (fun uv ↦ picariaGraph.Adj uv.1 uv.2)).image
      (fun uv ↦ ⟨pos.board.slide uv.1 uv.2 pos.turn, pos.turn.opp⟩)
  else ∅
@[simp]
theorem mem_legalMoves_iff {pos pos' : PicariaPosition} :
    pos' ∈ pos.legalMoves ↔ pos.IsLegalMove pos' := by
  by_cases ht : pos.IsTerminal
  · simp only [legalMoves, IsLegalMove, ht, ↓reduceIte, Finset.notMem_empty,
      not_true_eq_false, false_and]
  · by_cases hp : pos.IsPlacementPhase
    · have hns : ¬ pos.IsSlidingPhase := fun hs ↦ hs.not_isPlacementPhase hp
      simp only [legalMoves, IsLegalMove, ht, hp, hns, ↓reduceIte, Finset.mem_image,
        PicariaBoard.mem_emptySet_iff, not_false_eq_true, false_and, or_false, true_and]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨congrArg turn h.symm, v, hv, congrArg board h.symm⟩,
        fun ⟨hturn, v, hv, hb⟩ ↦ ⟨v, hv, PicariaPosition.ext hb.symm hturn.symm⟩⟩
    · by_cases hs : pos.IsSlidingPhase
      · simp only [legalMoves, IsLegalMove, ht, hp, hs, ↓reduceIte, Finset.mem_image,
          Finset.mem_filter, Finset.mem_product, PicariaBoard.mem_stoneSet_iff,
          PicariaBoard.mem_emptySet_iff, not_false_eq_true, false_and, false_or, true_and]
        exact ⟨fun ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hadj⟩, h⟩ ↦
          ⟨congrArg turn h.symm, u, v, hu, hv, hadj, congrArg board h.symm⟩,
          fun ⟨hturn, u, v, hu, hv, hadj, hb⟩ ↦
          ⟨(u, v), ⟨⟨hu, hv⟩, hadj⟩, PicariaPosition.ext hb.symm hturn.symm⟩⟩
      · simp only [legalMoves, IsLegalMove, ht, hp, hs, ↓reduceIte, Finset.notMem_empty,
          false_and, or_self, and_false]
/-- Decidability of `PicariaPosition.IsLegalMove` via membership in `legalMoves`. -/
@[instance_reducible]
def instDecidableRelIsLegalMove : DecidableRel IsLegalMove :=
  fun pos pos' ↦ decidable_of_iff (pos' ∈ pos.legalMoves) mem_legalMoves_iff
attribute [instance] instDecidableRelIsLegalMove
/-- Legal moves preserve the sliding phase invariant. -/
theorem IsSlidingPhase.of_isLegalMove {pos pos' : PicariaPosition}
    (hs : pos.IsSlidingPhase) (hm : pos.IsLegalMove pos') : pos'.IsSlidingPhase := by
  rcases hm with ⟨_, _, ⟨hp, _⟩ | ⟨_, u, v, hu, hv, _, hb⟩⟩
  · exact (hs.not_isPlacementPhase hp).elim
  · simp [IsSlidingPhase, hb, pos.board.stoneCount_slide hu hv, hs.1, hs.2]
/-- Well-formedness invariant satisfied by all positions reachable from `initialPosition`. -/
def IsWellFormed (pos : PicariaPosition) : Prop :=
  ¬ pos.board.HasWin pos.turn ∧
    (((pos.turn = .X ∧ pos.board.stoneCount .X = pos.board.stoneCount .O ∧
        pos.board.stoneCount .X < 3) ∨
      (pos.turn = .O ∧ pos.board.stoneCount .X = pos.board.stoneCount .O + 1 ∧
        pos.board.stoneCount .O < 3)) ∨
     (pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3))
/-- The initial Picaria position is well-formed. -/
theorem isWellFormed_initialPosition : initialPosition.IsWellFormed := by
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, rfl, by decide⟩)⟩
  simp only [initialPosition, PicariaBoard.hasWin_iff, PicariaBoard.stoneSet_emptyBoard]
  exact card_lt_three_not_hasThreeInARow (by simp)
/-- Well-formedness is preserved along every legal move. -/
theorem IsWellFormed.of_isLegalMove {pos pos' : PicariaPosition}
    (hwf : pos.IsWellFormed) (hm : pos.IsLegalMove pos') : pos'.IsWellFormed := by
  rcases hwf with ⟨_, hcounts⟩
  rcases hm with ⟨hterm, hturn, ⟨hp, v, hv, hb⟩ | ⟨hs, u, v, hu, hv, _, hb⟩⟩
  · have hopp : ¬ pos.board.HasWin pos.turn.opp := fun h ↦ hterm (by
      cases ht : pos.turn <;> [exact Or.inr (by simpa [ht] using h);
        exact Or.inl (by simpa [ht] using h)])
    refine ⟨by rw [PicariaBoard.hasWin_iff, hb, hturn,
      pos.board.stoneSet_place_opp (by simp [hv])]; exact hopp, ?_⟩
    rcases hcounts with (⟨htX, heq, hlt⟩ | ⟨htO, heq, hlt⟩) | ⟨hX, hO⟩
    · have hX' : pos'.board.stoneCount .X = pos.board.stoneCount .X + 1 := by
        rw [hb, htX]; exact pos.board.stoneCount_place_self hv
      have hO' : pos'.board.stoneCount .O = pos.board.stoneCount .O := by
        rw [hb, htX]; exact pos.board.stoneCount_place_opp hv
      exact Or.inl (Or.inr ⟨by rw [hturn, htX, PicariaPlayer.opp_X], by omega, by omega⟩)
    · have hX' : pos'.board.stoneCount .X = pos.board.stoneCount .X := by
        rw [hb, htO]; exact pos.board.stoneCount_place_opp hv
      have hO' : pos'.board.stoneCount .O = pos.board.stoneCount .O + 1 := by
        rw [hb, htO]; exact pos.board.stoneCount_place_self hv
      by_cases hlt2 : pos.board.stoneCount .O < 2
      · exact Or.inl (Or.inl ⟨by rw [hturn, htO, PicariaPlayer.opp_O], by omega, by omega⟩)
      · exact Or.inr ⟨by omega, by omega⟩
    · exfalso; cases ht : pos.turn <;> simp [IsPlacementPhase, ht, hX, hO] at hp
  · have hopp : ¬ pos.board.HasWin pos.turn.opp := fun h ↦ hterm (by
      cases ht : pos.turn <;> [exact Or.inr (by simpa [ht] using h);
        exact Or.inl (by simpa [ht] using h)])
    refine ⟨by rw [PicariaBoard.hasWin_iff, hb, hturn,
      pos.board.stoneSet_slide_opp hu hv]; exact hopp,
      Or.inr (by simp [hb, pos.board.stoneCount_slide hu hv, hs.1, hs.2])⟩
/-- In a well-formed terminal position, the previous player (`pos.turn.opp`) is the unique
winner. -/
theorem IsWellFormed.winsPosition_of_isTerminal {pos : PicariaPosition}
    (hwf : pos.IsWellFormed) (hterm : pos.IsTerminal) : pos.WinsPosition pos.turn.opp := by
  have hnot : ¬ pos.board.HasWin pos.turn := hwf.1
  rcases hterm with hX | hO <;> cases ht : pos.turn
  · rw [ht] at hnot; exact (hnot hX).elim
  · rw [ht] at hnot; exact ⟨by simpa [ht] using hX, by simpa [ht] using hnot⟩
  · rw [ht] at hnot; exact ⟨by simpa [ht] using hO, by simpa [ht] using hnot⟩
  · rw [ht] at hnot; exact (hnot hO).elim
private def outerCycle : Fin 8 → PicariaCell
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 2)
  | 4 => (2, 2) | 5 => (2, 1) | 6 => (2, 0) | 7 => (1, 0)
private lemma outerCycle_injective : Function.Injective outerCycle := by
  have h : ∀ p : Fin 8 × Fin 8, outerCycle p.1 = outerCycle p.2 → p.1 = p.2 := by decide
  exact fun a b hab ↦ h (a, b) hab
private lemma outerCycle_surj {c : PicariaCell} (hc : c ≠ centerCell) :
    ∃ i : Fin 8, outerCycle i = c := by revert c hc; decide
private lemma outerCycle_ne_center (j : Fin 8) : outerCycle j ≠ centerCell := by revert j; decide
private def outerAdj (i j : Fin 8) : Bool :=
  (i + 1 == j) || (j + 1 == i) ||
    (i.val % 2 == 1 && j.val % 2 == 1 && ((i + 2 == j) || (j + 2 == i)))
private lemma outerAdj_sound (i j : Fin 8) (h : outerAdj i j = true) :
    picariaGraph.Adj (outerCycle i) (outerCycle j) := by
  have hall : ∀ p : Fin 8 × Fin 8, outerAdj p.1 p.2 = true →
      picariaGraph.Adj (outerCycle p.1) (outerCycle p.2) := by decide
  exact hall (i, j) h
private def outerWin (a b c : Fin 8) : Bool :=
  (a == 0 && b == 1 && c == 2) || (a == 2 && b == 3 && c == 4) ||
    (a == 4 && b == 5 && c == 6) || (a == 0 && b == 6 && c == 7)
private lemma outerWin_sound {a b c : Fin 8} (h : outerWin a b c = true) :
    HasThreeInARow {outerCycle a, outerCycle b, outerCycle c} := by
  simp only [outerWin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
      ⟨⟨rfl, rfl⟩, rfl⟩
  · exact ⟨rowLine 0, rowLine_mem_winningLines 0, by simp [rowLine, outerCycle]⟩
  · exact ⟨colLine 2, colLine_mem_winningLines 2, by simp [colLine, outerCycle]⟩
  · exact ⟨rowLine 2, rowLine_mem_winningLines 2, by
      intro x hx; simp only [rowLine, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp [outerCycle]⟩
  · refine ⟨colLine 0, colLine_mem_winningLines 0, ?_⟩
    intro x hx; simp only [colLine, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp [outerCycle]
private def outerTriples : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a ↦ (List.finRange 8).flatMap fun b ↦
    (List.finRange 8).filterMap fun c ↦ if a < b && b < c then some (a, b, c) else none
private lemma outerTriples_check :
    outerTriples.all (fun ⟨a, b, c⟩ ↦ outerWin a b c || 3 ≤ ((List.finRange 8).filter
      (fun j ↦ j != a && j != b && j != c &&
        (outerAdj a j || outerAdj b j || outerAdj c j))).length) = true := by
  decide
private lemma sort_three_fin8 {S_idx : Finset (Fin 8)} (hcard : S_idx.card = 3) :
    ∃ a b c : Fin 8, a < b ∧ b < c ∧ S_idx = {a, b, c} := by
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_or_gt_of_ne hxy with hxy' | hxy' <;> rcases lt_or_gt_of_ne hxz with hxz' | hxz' <;>
    rcases lt_or_gt_of_ne hyz with hyz' | hyz' <;> first
    | exact (lt_asymm (lt_trans hxz' hxy') hyz').elim
    | exact (lt_asymm (lt_trans hxy' hxz') hyz').elim
    | exact ⟨x, y, z, hxy', hyz', rfl⟩
    | exact ⟨x, z, y, hxz', hyz', by ext t; simp [or_comm]⟩
    | exact ⟨z, x, y, hxz', hxy', by ext t; simp [or_comm, or_left_comm]⟩
    | exact ⟨y, x, z, hxy', hxz', by ext t; simp [or_left_comm]⟩
    | exact ⟨y, z, x, hyz', hxz', by ext t; simp [or_comm, or_left_comm]⟩
    | exact ⟨z, y, x, hyz', hxy', by ext t; simp [or_comm, or_left_comm]⟩
private lemma outer_subset_three_neighbors_ge_three {S : Finset PicariaCell}
    (hSsub : S ⊆ (Finset.univ : Finset PicariaCell).erase centerCell)
    (hScard : S.card = 3) (hnot : ¬ HasThreeInARow S) :
    3 ≤ (((Finset.univ : Finset PicariaCell).erase centerCell \ S).filter
      (fun v ↦ ∃ u ∈ S, picariaGraph.Adj u v)).card := by
  let S_idx : Finset (Fin 8) := Finset.univ.filter (fun i ↦ outerCycle i ∈ S)
  have hS_eq : S = S_idx.image outerCycle := by
    ext c; simp only [S_idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hc ↦ let ⟨i, hi⟩ := outerCycle_surj (Finset.mem_erase.mp (hSsub hc)).1
      ⟨i, hi ▸ hc, hi⟩, fun ⟨_, hi, h⟩ ↦ h ▸ hi⟩
  have hSidx_card : S_idx.card = 3 := by
    rw [hS_eq, Finset.card_image_of_injective _ outerCycle_injective] at hScard; exact hScard
  rcases sort_three_fin8 hSidx_card with ⟨a, b, c, hab, hbc, hS_abc⟩
  have hS_cells : S = {outerCycle a, outerCycle b, outerCycle c} := by
    rw [hS_eq, hS_abc]; simp [Finset.image_insert, Finset.image_singleton]
  have hcheck := List.all_eq_true.mp outerTriples_check (a, b, c) (by
    simp [outerTriples, List.mem_flatMap, List.mem_filterMap, hab, hbc])
  have hnotWin : outerWin a b c = false := by
    by_contra h; exact hnot (hS_cells ▸ outerWin_sound (Bool.eq_true_of_not_eq_false h))
  simp only [hnotWin, Bool.false_or, decide_eq_true_eq] at hcheck
  let L := (List.finRange 8).filter (fun j ↦
    j != a && j != b && j != c && (outerAdj a j || outerAdj b j || outerAdj c j))
  have hsubN : (L.toFinset).image outerCycle ⊆
      ((Finset.univ : Finset PicariaCell).erase centerCell \ S).filter
        (fun v ↦ ∃ u ∈ S, picariaGraph.Adj u v) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, hjL, rfl⟩
    have hpred := (List.mem_filter.mp (List.mem_toFinset.mp hjL)).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hpred
    rcases hpred with ⟨⟨⟨hja, hjb⟩, hjc⟩, hadj⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨outerCycle_ne_center j, Finset.mem_univ _⟩, ?_⟩, ?_⟩
    · rw [hS_cells]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> [exact hja (outerCycle_injective h);
        exact hjb (outerCycle_injective h); exact hjc (outerCycle_injective h)]
    · rw [hS_cells]; rcases hadj with (h | h) | h <;>
        [exact ⟨outerCycle a, by simp, outerAdj_sound a j h⟩;
         exact ⟨outerCycle b, by simp, outerAdj_sound b j h⟩;
         exact ⟨outerCycle c, by simp, outerAdj_sound c j h⟩]
  have hcardL : (L.toFinset.image outerCycle).card = L.length := by
    rw [Finset.card_image_of_injective _ outerCycle_injective,
      List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
  exact hcheck.trans (hcardL ▸ Finset.card_le_card hsubN)
/-- Every well-formed non-terminal Picaria position admits at least one legal move (no deadlock). -/
theorem IsWellFormed.exists_isLegalMove {pos : PicariaPosition}
    (hwf : pos.IsWellFormed) (hterm : ¬ pos.IsTerminal) : ∃ pos', pos.IsLegalMove pos' := by
  rcases hwf with ⟨_, hcounts⟩
  have hsum := pos.board.stoneCount_X_add_stoneCount_O_add_empty
  have hplace : pos.board.stoneCount pos.turn < 3 → ∃ pos', pos.IsLegalMove pos' := fun hlt ↦ by
    have hpos : 0 < pos.board.emptySet.card := by
      cases ht : pos.turn <;> simp only [ht] at hlt <;> omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    exact ⟨⟨pos.board.place v pos.turn, pos.turn.opp⟩, hterm, rfl,
      Or.inl ⟨hlt, v, (pos.board.mem_emptySet_iff v).mp hv, rfl⟩⟩
  rcases hcounts with (⟨htX, _, hlt⟩ | ⟨htO, _, hlt⟩) | ⟨hX, hO⟩
  · exact hplace (by simpa [htX] using hlt)
  · exact hplace (by simpa [htO] using hlt)
  · have hs : pos.IsSlidingPhase := ⟨hX, hO⟩
    have hemp : pos.board.emptySet.card = 3 := by omega
    have htc : pos.board.stoneCount pos.turn = 3 := by cases ht : pos.turn <;> simp [hX, hO]
    have hoc : pos.board.stoneCount pos.turn.opp = 3 := by cases ht : pos.turn <;> simp [hX, hO]
    cases hc : pos.board.cell centerCell with
    | none =>
      rcases Finset.card_pos.mp (by rw [← PicariaBoard.stoneCount]; omega :
          0 < (pos.board.stoneSet pos.turn).card) with ⟨u, hu⟩
      have hu' : pos.board.cell u = some pos.turn := (pos.board.mem_stoneSet_iff _ u).mp hu
      have hne : u ≠ centerCell := by rintro rfl; rw [hc] at hu'; cases hu'
      exact ⟨⟨pos.board.slide u centerCell pos.turn, pos.turn.opp⟩, hterm, rfl,
        Or.inr ⟨hs, u, centerCell, hu', hc, (picariaGraph.adj_comm centerCell u).mp
          ((picariaGraph_adj_centerCell_iff u).mpr hne), rfl⟩⟩
    | some q =>
      rcases eq_or_ne q pos.turn with rfl | hq
      · rcases Finset.card_pos.mp (by omega : 0 < pos.board.emptySet.card) with ⟨v, hv⟩
        have hv' : pos.board.cell v = none := (pos.board.mem_emptySet_iff v).mp hv
        have hne : v ≠ centerCell := by rintro rfl; rw [hc] at hv'; cases hv'
        exact ⟨⟨pos.board.slide centerCell v pos.turn, pos.turn.opp⟩, hterm, rfl,
          Or.inr ⟨hs, centerCell, v, hc, hv', (picariaGraph_adj_centerCell_iff v).mpr hne, rfl⟩⟩
      · have hqopp : q = pos.turn.opp := by cases q <;> cases ht : pos.turn <;> simp_all
        subst hqopp
        let S := pos.board.stoneSet pos.turn
        have hSsub : S ⊆ (Finset.univ : Finset PicariaCell).erase centerCell := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxc ↦ by simp [S, hxc, hc, hq] at hx, Finset.mem_univ x⟩
        have hnotWin : ¬ HasThreeInARow S := by
          cases ht : pos.turn <;> simp_all [S, IsTerminal, PicariaBoard.HasWin]
        let N := ((Finset.univ : Finset PicariaCell).erase centerCell \ S).filter
          (fun v ↦ ∃ u ∈ S, picariaGraph.Adj u v)
        have hN3 : 3 ≤ N.card := outer_subset_three_neighbors_ge_three hSsub htc hnotWin
        have hO2 : ((pos.board.stoneSet pos.turn.opp).erase centerCell).card = 2 := by
          rw [Finset.card_erase_of_mem (by simp [hc])]; simpa [PicariaBoard.stoneCount] using hoc
        rcases Finset.exists_mem_notMem_of_card_lt_card (by omega :
            ((pos.board.stoneSet pos.turn.opp).erase centerCell).card < N.card) with ⟨v, hvN, hvO⟩
        have hv_mem := Finset.mem_filter.mp hvN
        have hv_sdiff := Finset.mem_sdiff.mp hv_mem.1
        have hv_empty : pos.board.cell v = none := by
          cases hcv : pos.board.cell v with
          | none => rfl
          | some r =>
            exfalso; rcases eq_or_ne r pos.turn with rfl | hr
            · exact hv_sdiff.2 ((pos.board.mem_stoneSet_iff _ v).mpr hcv)
            · have hropp : r = pos.turn.opp := by cases r <;> cases ht : pos.turn <;> simp_all
              exact hvO (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv_sdiff.1).1,
                (pos.board.mem_stoneSet_iff _ v).mpr (hropp ▸ hcv)⟩)
        rcases hv_mem.2 with ⟨u, huS, hadj⟩
        exact ⟨⟨pos.board.slide u v pos.turn, pos.turn.opp⟩, hterm, rfl,
          Or.inr ⟨hs, u, v, (pos.board.mem_stoneSet_iff _ u).mp huS, hv_empty, hadj, rfl⟩⟩

end PicariaPosition


/-! ### Fast Move Evaluators -/
/-- List of all `9` cells of the $3 \times 3$ Picaria board. -/
def allCellsList : List PicariaCell :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
/-- Fast Boolean check for three stones of player `p` on cells `c₁`, `c₂`, `c₃`. -/
def fastLine (b : PicariaBoard) (p : PicariaPlayer) (c₁ c₂ c₃ : PicariaCell) : Bool :=
  b.cell c₁ == some p && b.cell c₂ == some p && b.cell c₃ == some p
/-- Fast computable Boolean check for `b.HasWin p` without constructing `Finset`s. -/
def fastHasWin (b : PicariaBoard) (p : PicariaPlayer) : Bool :=
  fastLine b p (0, 0) (0, 1) (0, 2) || fastLine b p (1, 0) (1, 1) (1, 2) ||
  fastLine b p (2, 0) (2, 1) (2, 2) || fastLine b p (0, 0) (1, 0) (2, 0) ||
  fastLine b p (0, 1) (1, 1) (2, 1) || fastLine b p (0, 2) (1, 2) (2, 2) ||
  fastLine b p (0, 0) (1, 1) (2, 2) || fastLine b p (0, 2) (1, 1) (2, 0)
/-- Equivalence between `fastHasWin` and `PicariaBoard.HasWin`. -/
theorem fastHasWin_iff (b : PicariaBoard) (p : PicariaPlayer) :
    fastHasWin b p = true ↔ b.HasWin p := by
  simp only [fastHasWin, fastLine, PicariaBoard.hasWin_iff, hasThreeInARow_iff, winningLines,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  simp only [rowLine, colLine, mainDiagLine, antiDiagLine, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, PicariaBoard.mem_stoneSet_iff, and_assoc, or_assoc]

/-- Equivalence between the Boolean win disjunction and `PicariaPosition.IsTerminal`. -/
theorem fastIsTerminal_iff (pos : PicariaPosition) :
    (fastHasWin pos.board .X || fastHasWin pos.board .O) = true ↔ pos.IsTerminal := by
  simp [PicariaPosition.IsTerminal, Bool.or_eq_true, fastHasWin_iff]
/-- Equivalence between the Boolean win check and `PicariaPosition.WinsPosition`. -/
theorem fastWinsPosition_iff (pos : PicariaPosition) (q : PicariaPlayer) :
    (fastHasWin pos.board q && !fastHasWin pos.board q.opp) = true ↔ pos.WinsPosition q := by
  have hopp : (!fastHasWin pos.board q.opp) = true ↔ ¬ pos.board.HasWin q.opp := by
    rw [← fastHasWin_iff]; simp
  simp only [PicariaPosition.WinsPosition, Bool.and_eq_true, fastHasWin_iff, hopp]
/-- Fast computable Boolean adjacency check for `picariaGraph.Adj u v`. -/
def fastAdj (u v : PicariaCell) : Bool :=
  u != v && (u.1.val ≤ v.1.val + 1 && v.1.val ≤ u.1.val + 1) &&
    (u.2.val ≤ v.2.val + 1 && v.2.val ≤ u.2.val + 1)
private lemma fastAdj_iff (u v : PicariaCell) : fastAdj u v = true ↔ picariaGraph.Adj u v := by
  have hall : ∀ p : PicariaCell × PicariaCell,
      fastAdj p.1 p.2 = true ↔ picariaGraph.Adj p.1 p.2 := by decide
  exact hall (u, v)
/-- Fast computable stone count for player `p` on board `b`. -/
def fastStoneCount (b : PicariaBoard) (p : PicariaPlayer) : ℕ :=
  allCellsList.countP (fun c ↦ b.cell c == some p)
private lemma fastStoneCount_eq (b : PicariaBoard) (p : PicariaPlayer) :
    fastStoneCount b p = b.stoneCount p := by
  have hmem : ∀ c : PicariaCell, c ∈ allCellsList := by decide
  have hnodup : allCellsList.Nodup := by decide
  have hset : (allCellsList.filter (fun c ↦ b.cell c == some p)).toFinset = b.stoneSet p := by
    ext c; simp [List.mem_toFinset, hmem c]
  rw [fastStoneCount, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnodup.filter _), hset, PicariaBoard.stoneCount]
/-- Fast computable list of legal successor positions from `pos`. -/
def fastMoves (pos : PicariaPosition) : List PicariaPosition :=
  if fastHasWin pos.board .X || fastHasWin pos.board .O then []
  else if fastStoneCount pos.board pos.turn < 3 then
    allCellsList.filterMap fun v ↦
      if pos.board.cell v == none then some ⟨pos.board.place v pos.turn, pos.turn.opp⟩ else none
  else if fastStoneCount pos.board .X == 3 && fastStoneCount pos.board .O == 3 then
    (allCellsList.filter (fun u ↦ pos.board.cell u == some pos.turn)).flatMap fun u ↦
      (allCellsList.filter (fun v ↦ pos.board.cell v == none && fastAdj u v)).map fun v ↦
        ⟨pos.board.slide u v pos.turn, pos.turn.opp⟩
  else []
/-- Membership in `fastMoves pos` is equivalent to `pos.IsLegalMove`. -/
theorem mem_fastMoves_iff {pos pos' : PicariaPosition} :
    pos' ∈ fastMoves pos ↔ pos.IsLegalMove pos' := by
  have hmem : ∀ c : PicariaCell, c ∈ allCellsList := by decide
  rw [fastMoves, PicariaPosition.IsLegalMove]
  simp only [fastIsTerminal_iff, fastStoneCount_eq, beq_iff_eq, Bool.and_eq_true]
  by_cases ht : pos.IsTerminal
  · simp only [ht, ↓reduceIte, List.not_mem_nil, not_true_eq_false, false_and]
  · by_cases hp : pos.IsPlacementPhase
    · have hp' : pos.board.stoneCount pos.turn < 3 := hp
      have hns : ¬ pos.IsSlidingPhase := fun h ↦ h.not_isPlacementPhase hp
      have hns' : ¬ (pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3) := hns
      simp only [ht, hp', ↓reduceIte, List.mem_filterMap, not_false_eq_true, hp, hns,
        false_and, or_false, true_and]
      refine ⟨fun ⟨v, _, hv⟩ ↦ ?_, fun ⟨hturn, v, hv, hb⟩ ↦
        ⟨v, hmem v, by simp [hv, PicariaPosition.ext_iff, hb, hturn]⟩⟩
      by_cases hnone : pos.board.cell v = none
      · simp only [hnone, ↓reduceIte, Option.some.injEq] at hv
        exact ⟨congrArg PicariaPosition.turn hv.symm, v, hnone,
          congrArg PicariaPosition.board hv.symm⟩
      · simp [hnone] at hv
    · have hp' : ¬ (pos.board.stoneCount pos.turn < 3) := hp
      by_cases hs : pos.IsSlidingPhase
      · have hs' : pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3 := hs
        simp only [ht, hp', hs', ↓reduceIte, List.mem_flatMap, List.mem_filter, List.mem_map,
          beq_iff_eq, Bool.and_eq_true, fastAdj_iff, not_false_eq_true, hp, hs, false_and,
          false_or, true_and]
        exact ⟨fun ⟨u, ⟨_, hu⟩, v, ⟨_, hv, hadj⟩, h⟩ ↦ ⟨congrArg PicariaPosition.turn h.symm,
            u, v, hu, hv, hadj, congrArg PicariaPosition.board h.symm⟩,
          fun ⟨hturn, u, v, hu, hv, hadj, hb⟩ ↦
            ⟨u, ⟨hmem u, hu⟩, v, ⟨hmem v, hv, hadj⟩, PicariaPosition.ext hb.symm hturn.symm⟩⟩
      · have hs' : ¬ (pos.board.stoneCount .X = 3 ∧ pos.board.stoneCount .O = 3) := hs
        simp only [ht, hp', hs', ↓reduceIte, List.not_mem_nil, hp, hs, false_and, or_self,
          and_false]


/-! ### Phase-2 Color-Swap Duality -/
namespace PicariaBoard
/-- Swap `X` and `O` stones on board `b`. -/
def swapColors (b : PicariaBoard) : PicariaBoard := ⟨fun c ↦ (b.cell c).map PicariaPlayer.opp⟩
@[simp] theorem cell_swapColors (b : PicariaBoard) (c : PicariaCell) :
    b.swapColors.cell c = (b.cell c).map PicariaPlayer.opp := rfl
@[simp] theorem swapColors_swapColors (b : PicariaBoard) : b.swapColors.swapColors = b := by
  ext c; simp only [cell_swapColors]; cases b.cell c <;> simp
@[simp] theorem stoneSet_swapColors (b : PicariaBoard) (p : PicariaPlayer) :
    b.swapColors.stoneSet p = b.stoneSet p.opp := by
  ext c; simp only [mem_stoneSet_iff, cell_swapColors]
  cases b.cell c <;> simp [PicariaPlayer.opp_eq_iff_eq_opp]
@[simp] theorem stoneCount_swapColors (b : PicariaBoard) (p : PicariaPlayer) :
    b.swapColors.stoneCount p = b.stoneCount p.opp := by simp [stoneCount]
@[simp] theorem emptySet_swapColors (b : PicariaBoard) :
    b.swapColors.emptySet = b.emptySet := by ext c; simp
/-- Color swapping interchanges three-in-a-row wins between `p` and `p.opp`. -/
theorem hasWin_swapColors (b : PicariaBoard) (p : PicariaPlayer) :
    b.swapColors.HasWin p ↔ b.HasWin p.opp := by simp [HasWin]
@[simp] theorem slide_swapColors (b : PicariaBoard) (u v : PicariaCell) (p : PicariaPlayer) :
    b.swapColors.slide u v p.opp = (b.slide u v p).swapColors := by
  ext c; simp only [cell_slide, cell_swapColors]
  by_cases hcv : c = v <;> by_cases hcu : c = u <;> simp [hcv, hcu]
end PicariaBoard
namespace PicariaPosition
/-- Swap both stone colors and turn on position `pos`. -/
def swapColors (pos : PicariaPosition) : PicariaPosition := ⟨pos.board.swapColors, pos.turn.opp⟩
@[simp] theorem board_swapColors (pos : PicariaPosition) :
    pos.swapColors.board = pos.board.swapColors := rfl
@[simp] theorem turn_swapColors (pos : PicariaPosition) :
    pos.swapColors.turn = pos.turn.opp := rfl
@[simp] theorem swapColors_swapColors (pos : PicariaPosition) :
    pos.swapColors.swapColors = pos := by ext c <;> simp [swapColors]
/-- Color swapping preserves terminal positions. -/
theorem isTerminal_swapColors (pos : PicariaPosition) :
    pos.swapColors.IsTerminal ↔ pos.IsTerminal := by simp [IsTerminal, swapColors, or_comm]
/-- Color swapping interchanges `WinsPosition` between `p` and `p.opp`. -/
theorem winsPosition_swapColors (pos : PicariaPosition) (p : PicariaPlayer) :
    pos.swapColors.WinsPosition p.opp ↔ pos.WinsPosition p := by simp [WinsPosition, swapColors]
/-- Color swapping preserves sliding-phase positions. -/
theorem isSlidingPhase_swapColors (pos : PicariaPosition) :
    pos.swapColors.IsSlidingPhase ↔ pos.IsSlidingPhase := by
  simp [IsSlidingPhase, swapColors, and_comm]
/-- On sliding-phase positions, color swapping preserves well-formedness. -/
theorem isWellFormed_swapColors_iff {pos : PicariaPosition} (hs : pos.IsSlidingPhase) :
    pos.swapColors.IsWellFormed ↔ pos.IsWellFormed := by
  have hs' : pos.swapColors.IsSlidingPhase := (isSlidingPhase_swapColors pos).mpr hs
  simp [IsWellFormed, swapColors, hs.1, hs.2]
/-- On sliding-phase positions, color swapping preserves legal moves. -/
theorem isLegalMove_swapColors_iff {pos pos' : PicariaPosition} (hs : pos.IsSlidingPhase) :
    pos.swapColors.IsLegalMove pos'.swapColors ↔ pos.IsLegalMove pos' := by
  have hs' : pos.swapColors.IsSlidingPhase := (isSlidingPhase_swapColors pos).mpr hs
  have hnp : ¬ pos.IsPlacementPhase := hs.not_isPlacementPhase
  have hnp' : ¬ pos.swapColors.IsPlacementPhase := hs'.not_isPlacementPhase
  rw [IsLegalMove, IsLegalMove, isTerminal_swapColors]; constructor
  · rintro ⟨ht, hturn, ⟨hp', _⟩ | ⟨_, u, v, hu, hv, hadj, hb⟩⟩
    · exact (hnp' hp').elim
    · refine ⟨ht, PicariaPlayer.opp_injective hturn, Or.inr ⟨hs, u, v, ?_, ?_, hadj, ?_⟩⟩
      · cases hcu : pos.board.cell u with | none => simp [swapColors, hcu] at hu | some q =>
          simp only [swapColors, PicariaBoard.cell_swapColors, hcu, Option.map_some,
            Option.some.injEq] at hu; simp [PicariaPlayer.opp_injective hu]
      · cases hcv : pos.board.cell v with | none => rfl | some q => simp [swapColors, hcv] at hv
      · have hb' := congrArg PicariaBoard.swapColors hb
        simp only [swapColors, PicariaBoard.swapColors_swapColors] at hb'
        rwa [← PicariaBoard.slide_swapColors, PicariaPlayer.opp_opp,
          PicariaBoard.swapColors_swapColors] at hb'
  · rintro ⟨ht, hturn, ⟨hp, _⟩ | ⟨_, u, v, hu, hv, hadj, hb⟩⟩
    · exact (hnp hp).elim
    · refine ⟨ht, congrArg PicariaPlayer.opp hturn, Or.inr ⟨hs', u, v, by simp [swapColors, hu],
        by simp [swapColors, hv], hadj, by simp [swapColors, hb, PicariaBoard.slide_swapColors]⟩⟩
end PicariaPosition
/-- Every non-terminal sliding-phase position is well-formed. -/
theorem isWellFormed_of_isSlidingPhase {pos : PicariaPosition}
    (hs : pos.IsSlidingPhase) (ht : ¬ pos.IsTerminal) : pos.IsWellFormed := by
  refine ⟨fun h ↦ ht ?_, Or.inr ⟨hs.1, hs.2⟩⟩
  cases hturn : pos.turn <;> [exact Or.inl (hturn ▸ h); exact Or.inr (hturn ▸ h)]
end Papers.arxiv_1607_04236
