module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_1607_04236.Game

/-!
# Dihedral Symmetries of Picaria and Loop / Dual-Loop Orbits

Action of the dihedral group `DihedralGroup 4` of the square on Picaria cells, the move graph,
winning lines, boards, positions, and game-theoretic outcomes, together with the `8`-element Loop
and Dual-Loop position orbits and their phase-two color-swap duality, formalized for Urban Larsson
and Israel Rocha, *Eternal Picaria* (`arXiv:1607.04236v1`).

## Main declarations
- **Cell, graph, and winning-line symmetries**: `Papers.arxiv_1607_04236.rotCell`,
  `Papers.arxiv_1607_04236.reflCell`,
  `Papers.arxiv_1607_04236.instMulActionDihedralGroupPicariaCell`,
  `Papers.arxiv_1607_04236.cellSymmetryEquiv`,
  `Papers.arxiv_1607_04236.IsCornerCell.exists_smul_eq`,
  `Papers.arxiv_1607_04236.IsSideCell.exists_smul_eq`,
  `Papers.arxiv_1607_04236.picariaGraphSymmetry`,
  `Papers.arxiv_1607_04236.image_smul_mem_winningLines_iff`,
  `Papers.arxiv_1607_04236.hasThreeInARow_image_smul_iff`.
- **Board, position, and outcome equivariance**:
  `Papers.arxiv_1607_04236.PicariaBoard.instMulAction`,
  `Papers.arxiv_1607_04236.PicariaPosition.instMulAction`,
  `Papers.arxiv_1607_04236.inductiveWin_smul_iff`,
  `Papers.arxiv_1607_04236.canForceWin_smul_iff`,
  `Papers.arxiv_1607_04236.canPreventWin_smul_iff`,
  `Papers.arxiv_1607_04236.isDraw_smul_iff`.
- **Loop and Dual-Loop orbits**: `Papers.arxiv_1607_04236.loopBoard`,
  `Papers.arxiv_1607_04236.loopPosition`, `Papers.arxiv_1607_04236.IsLoopPosition`,
  `Papers.arxiv_1607_04236.loopPositions`, `Papers.arxiv_1607_04236.card_loopPositions`,
  `Papers.arxiv_1607_04236.dualLoopBoard`, `Papers.arxiv_1607_04236.dualLoopPosition`,
  `Papers.arxiv_1607_04236.IsDualLoopPosition`, `Papers.arxiv_1607_04236.dualLoopPositions`,
  `Papers.arxiv_1607_04236.card_dualLoopPositions`,
  `Papers.arxiv_1607_04236.swapColors_loopPosition`,
  `Papers.arxiv_1607_04236.isDualLoopPosition_swapColors_iff`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 2.1 (corner and side-midpoint symmetry reductions in Theorem 1):
  `IsCornerCell.exists_smul_eq`, `IsSideCell.exists_smul_eq`, `canForceWin_smul_iff`,
  `canPreventWin_smul_iff`, `isDraw_smul_iff`.
- `arXiv:1607.04236v1`, Section 2.2 (Loop and dual Loop configurations, Lemmas 2 and 3):
  `loopPosition`, `IsLoopPosition`, `loopPositions`, `dualLoopPosition`, `IsDualLoopPosition`,
  `dualLoopPositions`, `swapColors_loopPosition`.
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Dihedral Action on Cells -/
/-- Clockwise quarter-turn powers on the $3 \times 3$ Picaria grid indexed by `ZMod 4`. -/
def rotCell : ZMod 4 → PicariaCell → PicariaCell
  | ⟨0, _⟩ => id
  | ⟨1, _⟩ => fun (r, c) ↦ (c, Fin.rev r)
  | ⟨2, _⟩ => fun (r, c) ↦ (Fin.rev r, Fin.rev c)
  | ⟨3, _⟩ => fun (r, c) ↦ (Fin.rev c, r)
/-- Definitional characterization of `rotCell`. -/
theorem rotCell_def (i : ZMod 4) (c : PicariaCell) :
    rotCell i c = match i with
      | ⟨0, _⟩ => c
      | ⟨1, _⟩ => (c.2, Fin.rev c.1)
      | ⟨2, _⟩ => (Fin.rev c.1, Fin.rev c.2)
      | ⟨3, _⟩ => (Fin.rev c.2, c.1) := by fin_cases i <;> rfl
@[simp, grind =] theorem rotCell_zero (c : PicariaCell) : rotCell 0 c = c := rfl
@[simp, grind =] theorem rotCell_one (c : PicariaCell) : rotCell 1 c = (c.2, Fin.rev c.1) := rfl
@[simp, grind =] theorem rotCell_two (c : PicariaCell) :
    rotCell 2 c = (Fin.rev c.1, Fin.rev c.2) := rfl
@[simp, grind =] theorem rotCell_three (c : PicariaCell) : rotCell 3 c = (Fin.rev c.2, c.1) := rfl
/-- Horizontal reflection across the middle column of the $3 \times 3$ Picaria grid. -/
def reflCell (c : PicariaCell) : PicariaCell := (c.1, Fin.rev c.2)
/-- Definitional characterization of `reflCell`. -/
theorem reflCell_def (c : PicariaCell) : reflCell c = (c.1, Fin.rev c.2) := rfl
@[simp, grind =] theorem reflCell_apply (c : PicariaCell) : reflCell c = (c.1, Fin.rev c.2) := rfl

private lemma zmod4_eq (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
private lemma rotCell_add (i j : ZMod 4) (c : PicariaCell) :
    rotCell (i + j) c = rotCell i (rotCell j c) := by
  rcases c with ⟨r, col⟩; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases col <;> rfl
private lemma rotCell_reflCell (i : ZMod 4) (c : PicariaCell) :
    rotCell i (reflCell c) = reflCell (rotCell (-i) c) := by
  rcases c with ⟨r, col⟩; fin_cases i <;> fin_cases r <;> fin_cases col <;> rfl
private lemma reflCell_reflCell (c : PicariaCell) : reflCell (reflCell c) = c := by
  rcases c with ⟨r, col⟩; simp

/-- Action of the dihedral group `DihedralGroup 4` on `PicariaCell` by rotations and reflections. -/
scoped instance instMulActionDihedralGroupPicariaCell :
    MulAction (DihedralGroup 4) PicariaCell where
  smul g c := match g with | .r i => rotCell i c | .sr i => reflCell (rotCell i c)
  one_smul _ := rfl
  mul_smul g₁ g₂ c := by
    rcases g₁ with i | i <;> rcases g₂ with j | j
    · exact rotCell_add i j c
    · change reflCell (rotCell (j - i) c) = rotCell i (reflCell (rotCell j c))
      rw [rotCell_reflCell, sub_eq_neg_add, rotCell_add]
    · exact congrArg reflCell (rotCell_add i j c)
    · change rotCell (j - i) c = reflCell (rotCell i (reflCell (rotCell j c)))
      rw [rotCell_reflCell, reflCell_reflCell, sub_eq_neg_add, rotCell_add]
@[scoped simp, scoped grind =] theorem r_smul_cell (i : ZMod 4) (c : PicariaCell) :
    (DihedralGroup.r i : DihedralGroup 4) • c = rotCell i c := rfl
@[scoped simp, scoped grind =] theorem sr_smul_cell (i : ZMod 4) (c : PicariaCell) :
    (DihedralGroup.sr i : DihedralGroup 4) • c = reflCell (rotCell i c) := rfl
/-- Permutation of `PicariaCell` induced by `g : DihedralGroup 4`. -/
def cellSymmetryEquiv (g : DihedralGroup 4) : PicariaCell ≃ PicariaCell := MulAction.toPerm g
@[simp] theorem cellSymmetryEquiv_apply (g : DihedralGroup 4) (c : PicariaCell) :
    cellSymmetryEquiv g c = g • c := rfl
@[simp] theorem cellSymmetryEquiv_symm_apply (g : DihedralGroup 4) (c : PicariaCell) :
    (cellSymmetryEquiv g).symm c = g⁻¹ • c := rfl

/-! ### Cell, Move-Graph, and Winning-Line Equivariance -/
private lemma fin3_rev_eq_zero_or_two_iff (x : Fin 3) :
    Fin.rev x = 0 ∨ Fin.rev x = 2 ↔ x = 0 ∨ x = 2 := by fin_cases x <;> decide
private lemma fin3_rev_eq_one_iff (x : Fin 3) : Fin.rev x = 1 ↔ x = 1 := by fin_cases x <;> decide
/-- Corner cells are preserved by `DihedralGroup 4` symmetries. -/
theorem isCornerCell_smul_iff (g : DihedralGroup 4) (c : PicariaCell) :
    IsCornerCell (g • c) ↔ IsCornerCell c := by
  rcases c with ⟨r, col⟩; rcases g with i | i <;> rcases zmod4_eq i with rfl | rfl | rfl | rfl <;>
    simp [isCornerCell_iff, fin3_rev_eq_zero_or_two_iff, and_comm]
/-- Side-midpoint cells are preserved by `DihedralGroup 4` symmetries. -/
theorem isSideCell_smul_iff (g : DihedralGroup 4) (c : PicariaCell) :
    IsSideCell (g • c) ↔ IsSideCell c := by
  rcases c with ⟨r, col⟩; rcases g with i | i <;> rcases zmod4_eq i with rfl | rfl | rfl | rfl <;>
    simp [isSideCell_iff, fin3_rev_eq_zero_or_two_iff, fin3_rev_eq_one_iff, or_comm]
/-- Every element of `DihedralGroup 4` fixes `centerCell`. -/
@[simp] theorem smul_centerCell (g : DihedralGroup 4) : g • centerCell = centerCell := by
  rcases cell_trichotomy (g • centerCell) with h | hc | hs
  · exact h
  · exact (not_isCornerCell_centerCell ((isCornerCell_smul_iff g centerCell).mp hc)).elim
  · exact (not_isSideCell_centerCell ((isSideCell_smul_iff g centerCell).mp hs)).elim
/-- Every corner cell lies in the `DihedralGroup 4`-orbit of `(0, 2)`. -/
theorem IsCornerCell.exists_smul_eq {c : PicariaCell} (hc : IsCornerCell c) :
    ∃ g : DihedralGroup 4, g • ((0, 2) : PicariaCell) = c := by
  rcases c with ⟨r, col⟩; rw [isCornerCell_iff] at hc; rcases hc with ⟨rfl | rfl, rfl | rfl⟩
  exacts [⟨.r 3, rfl⟩, ⟨.r 0, rfl⟩, ⟨.r 2, rfl⟩, ⟨.r 1, rfl⟩]
/-- Every side-midpoint cell lies in the `DihedralGroup 4`-orbit of `(1, 2)`. -/
theorem IsSideCell.exists_smul_eq {c : PicariaCell} (hc : IsSideCell c) :
    ∃ g : DihedralGroup 4, g • ((1, 2) : PicariaCell) = c := by
  rcases c with ⟨r, col⟩; rw [isSideCell_iff] at hc
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  exacts [⟨.r 2, rfl⟩, ⟨.r 0, rfl⟩, ⟨.r 3, rfl⟩, ⟨.r 1, rfl⟩]

private lemma fin3_abs_sub_rev (a b : Fin 3) :
    |((Fin.rev a : Fin 3) : ℤ) - ((Fin.rev b : Fin 3) : ℤ)| = |(a : ℤ) - (b : ℤ)| := by
  fin_cases a <;> fin_cases b <;> decide
private lemma picariaGraph_adj_smul {u v : PicariaCell} (g : DihedralGroup 4)
    (h : picariaGraph.Adj u v) : picariaGraph.Adj (g • u) (g • v) := by
  rw [picariaGraph_adj_iff] at h ⊢
  refine ⟨fun heq ↦ h.1 (MulAction.injective g heq), ?_⟩
  rcases u with ⟨r₁, c₁⟩; rcases v with ⟨r₂, c₂⟩
  rcases g with i | i <;> rcases zmod4_eq i with rfl | rfl | rfl | rfl <;>
    dsimp only [r_smul_cell, sr_smul_cell, rotCell_zero, rotCell_one, rotCell_two, rotCell_three,
      reflCell_apply] <;>
    try simp only [Fin.rev_rev, fin3_abs_sub_rev]
  exacts [h.2, ⟨h.2.2, h.2.1⟩, h.2, ⟨h.2.2, h.2.1⟩, h.2, ⟨h.2.2, h.2.1⟩, h.2, ⟨h.2.2, h.2.1⟩]
/-- Adjacency in `picariaGraph` is invariant under `DihedralGroup 4` symmetries. -/
theorem picariaGraph_adj_smul_iff (g : DihedralGroup 4) (u v : PicariaCell) :
    picariaGraph.Adj (g • u) (g • v) ↔ picariaGraph.Adj u v :=
  ⟨fun h ↦ by simpa using picariaGraph_adj_smul g⁻¹ h, picariaGraph_adj_smul g⟩
/-- Graph automorphism of `picariaGraph` induced by `g : DihedralGroup 4`. -/
def picariaGraphSymmetry (g : DihedralGroup 4) : picariaGraph ≃g picariaGraph where
  toEquiv := cellSymmetryEquiv g
  map_rel_iff' := picariaGraph_adj_smul_iff g _ _
@[simp] theorem picariaGraphSymmetry_apply (g : DihedralGroup 4) (c : PicariaCell) :
    picariaGraphSymmetry g c = g • c := rfl
@[simp] theorem picariaGraphSymmetry_symm_apply (g : DihedralGroup 4) (c : PicariaCell) :
    (picariaGraphSymmetry g).symm c = g⁻¹ • c := rfl

private lemma winningLines_eq_eight :
    winningLines = {rowLine 0, rowLine 1, rowLine 2, colLine 0, colLine 1, colLine 2,
      mainDiagLine, antiDiagLine} := rfl
private lemma finset_cell_eq {A B : Finset PicariaCell} (h : ∀ c : PicariaCell, c ∈ A ↔ c ∈ B) :
    A = B := Finset.ext h
private lemma image_rotCell_one_mem_winningLines {L : Finset PicariaCell}
    (hL : L ∈ winningLines) : L.image (rotCell 1) ∈ winningLines := by
  rw [winningLines_eq_eight] at hL ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hL ⊢
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide)))))
  · exact Or.inl (finset_cell_eq (by decide))
  · exact Or.inr (Or.inl (finset_cell_eq (by decide)))
  · exact Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finset_cell_eq (by decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide))))))))
private lemma image_reflCell_mem_winningLines {L : Finset PicariaCell}
    (hL : L ∈ winningLines) : L.image reflCell ∈ winningLines := by
  rw [winningLines_eq_eight] at hL ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hL ⊢
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (finset_cell_eq (by decide))
  · exact Or.inr (Or.inl (finset_cell_eq (by decide)))
  · exact Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finset_cell_eq (by decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finset_cell_eq (by decide))))))))
private lemma image_smul_mem_winningLines {L : Finset PicariaCell} (g : DihedralGroup 4)
    (hL : L ∈ winningLines) : L.image (g • ·) ∈ winningLines := by
  have hrot : ∀ (i : ZMod 4) {M : Finset PicariaCell},
      M ∈ winningLines → M.image (rotCell i) ∈ winningLines := fun i {M} hM ↦ by
    rcases zmod4_eq i with rfl | rfl | rfl | rfl
    · simpa [show rotCell 0 = id from funext rotCell_zero] using hM
    · exact image_rotCell_one_mem_winningLines hM
    · rw [show M.image (rotCell 2) = (M.image (rotCell 1)).image (rotCell 1) by
        rw [Finset.image_image]; exact congrArg (M.image ·) (funext (rotCell_add 1 1))]
      exact image_rotCell_one_mem_winningLines (image_rotCell_one_mem_winningLines hM)
    · rw [show M.image (rotCell 3) = ((M.image (rotCell 1)).image (rotCell 1)).image (rotCell 1) by
        rw [Finset.image_image, Finset.image_image]
        exact congrArg (M.image ·) (funext fun x ↦
          (rotCell_add 1 2 x).trans (congrArg (rotCell 1) (rotCell_add 1 1 x)))]
      exact image_rotCell_one_mem_winningLines
        (image_rotCell_one_mem_winningLines (image_rotCell_one_mem_winningLines hM))
  rcases g with i | i
  · exact hrot i hL
  · rw [show L.image ((DihedralGroup.sr i : DihedralGroup 4) • ·) =
      (L.image (rotCell i)).image reflCell by rw [Finset.image_image]; rfl]
    exact image_reflCell_mem_winningLines (hrot i hL)
/-- Imaging a set of cells by `g : DihedralGroup 4` preserves membership in `winningLines`. -/
@[simp] theorem image_smul_mem_winningLines_iff (g : DihedralGroup 4) (L : Finset PicariaCell) :
    L.image (g • ·) ∈ winningLines ↔ L ∈ winningLines := by
  refine ⟨fun h ↦ ?_, image_smul_mem_winningLines g⟩
  have hinv := image_smul_mem_winningLines g⁻¹ h
  rwa [Finset.image_image, show ((g⁻¹ • ·) ∘ (g • ·) : PicariaCell → PicariaCell) = id from
    funext (inv_smul_smul g), Finset.image_id] at hinv
/-- Containing a three-in-a-row line is invariant under `DihedralGroup 4` symmetries. -/
theorem hasThreeInARow_image_smul_iff (g : DihedralGroup 4) (S : Finset PicariaCell) :
    HasThreeInARow (S.image (g • ·)) ↔ HasThreeInARow S := by
  have hfwd : ∀ (k : DihedralGroup 4) {T : Finset PicariaCell},
      HasThreeInARow T → HasThreeInARow (T.image (k • ·)) := by
    intro k T hT; rw [hasThreeInARow_iff] at hT ⊢; rcases hT with ⟨L, hL, hLT⟩
    exact ⟨L.image (k • ·), (image_smul_mem_winningLines_iff k L).mpr hL,
      Finset.image_subset_image hLT⟩
  refine ⟨fun h ↦ ?_, hfwd g⟩
  have hinv := hfwd g⁻¹ h
  rwa [Finset.image_image, show ((g⁻¹ • ·) ∘ (g • ·) : PicariaCell → PicariaCell) = id from
    funext (inv_smul_smul g), Finset.image_id] at hinv

/-! ### Dihedral Action on Boards -/
namespace PicariaBoard
/-- Action of `DihedralGroup 4` on `PicariaBoard` via `(g • b).cell c = b.cell (g⁻¹ • c)`. -/
instance instMulAction : MulAction (DihedralGroup 4) PicariaBoard where
  smul g b := ⟨fun c ↦ b.cell (g⁻¹ • c)⟩
  one_smul b := by
    apply PicariaBoard.ext; funext c
    change b.cell ((1 : DihedralGroup 4)⁻¹ • c) = b.cell c; simp
  mul_smul g₁ g₂ b := by
    apply PicariaBoard.ext; funext c
    change b.cell ((g₁ * g₂)⁻¹ • c) = b.cell (g₂⁻¹ • (g₁⁻¹ • c))
    rw [mul_inv_rev, mul_smul]
@[simp] theorem cell_smul (g : DihedralGroup 4) (b : PicariaBoard) (c : PicariaCell) :
    (g • b).cell c = b.cell (g⁻¹ • c) := rfl
@[simp] theorem smul_emptyBoard (g : DihedralGroup 4) :
    g • emptyBoard = emptyBoard := by
  apply PicariaBoard.ext; funext c; simp
private lemma inv_smul_mem_image_iff (g : DihedralGroup 4) (s : Finset PicariaCell)
    (c : PicariaCell) : g⁻¹ • c ∈ s ↔ c ∈ s.image (g • ·) := by
  simp only [Finset.mem_image]
  exact ⟨fun h ↦ ⟨g⁻¹ • c, h, smul_inv_smul g c⟩,
    fun ⟨x, hx, hxc⟩ ↦ by rw [← hxc, inv_smul_smul]; exact hx⟩
private lemma inv_smul_eq_iff (g : DihedralGroup 4) (c v : PicariaCell) :
    g⁻¹ • c = v ↔ c = g • v :=
  ⟨fun h ↦ by rw [← h, smul_inv_smul], fun h ↦ by rw [h, inv_smul_smul]⟩
@[simp] theorem stoneSet_smul (g : DihedralGroup 4) (b : PicariaBoard) (p : PicariaPlayer) :
    (g • b).stoneSet p = (b.stoneSet p).image (g • ·) := by
  ext c; rw [← inv_smul_mem_image_iff, mem_stoneSet_iff, mem_stoneSet_iff, cell_smul]
@[simp] theorem stoneCount_smul (g : DihedralGroup 4) (b : PicariaBoard) (p : PicariaPlayer) :
    (g • b).stoneCount p = b.stoneCount p :=
  (congrArg Finset.card (stoneSet_smul g b p)).trans
    (Finset.card_image_of_injective _ (MulAction.injective g))
@[simp] theorem emptySet_smul (g : DihedralGroup 4) (b : PicariaBoard) :
    (g • b).emptySet = b.emptySet.image (g • ·) := by
  ext c; rw [← inv_smul_mem_image_iff, mem_emptySet_iff, mem_emptySet_iff, cell_smul]
/-- Having a three-in-a-row win for player `p` is invariant under `DihedralGroup 4` symmetries. -/
theorem hasWin_smul_iff (g : DihedralGroup 4) (b : PicariaBoard) (p : PicariaPlayer) :
    (g • b).HasWin p ↔ b.HasWin p := by
  rw [hasWin_iff, hasWin_iff, stoneSet_smul, hasThreeInARow_image_smul_iff]
@[simp] theorem place_smul (g : DihedralGroup 4) (b : PicariaBoard) (v : PicariaCell)
    (p : PicariaPlayer) : g • b.place v p = (g • b).place (g • v) p := by
  apply PicariaBoard.ext; funext c; simp [inv_smul_eq_iff]
@[simp] theorem slide_smul (g : DihedralGroup 4) (b : PicariaBoard) (u v : PicariaCell)
    (p : PicariaPlayer) : g • b.slide u v p = (g • b).slide (g • u) (g • v) p := by
  apply PicariaBoard.ext; funext c; simp [inv_smul_eq_iff]
@[simp] theorem swapColors_smul (g : DihedralGroup 4) (b : PicariaBoard) :
    (g • b).swapColors = g • b.swapColors := by apply PicariaBoard.ext; funext c; simp
private lemma cell_ofSets_aux (xs os : Finset PicariaCell) (c : PicariaCell) :
    (ofSets xs os).cell c = if c ∈ xs then some .X else if c ∈ os then some .O else none := rfl
@[simp] theorem ofSets_smul (g : DihedralGroup 4) (xs os : Finset PicariaCell) :
    g • ofSets xs os = ofSets (xs.image (g • ·)) (os.image (g • ·)) := by
  apply PicariaBoard.ext; funext c
  rw [cell_smul, cell_ofSets_aux, cell_ofSets_aux]; simp [inv_smul_mem_image_iff]
end PicariaBoard

/-! ### Dihedral Action on Positions and Outcome Equivariance -/
namespace PicariaPosition
/-- Action of `DihedralGroup 4` on `PicariaPosition` acting on the board and preserving `turn`. -/
instance instMulAction : MulAction (DihedralGroup 4) PicariaPosition where
  smul g pos := ⟨g • pos.board, pos.turn⟩
  one_smul pos := PicariaPosition.ext (one_smul _ pos.board) rfl
  mul_smul g₁ g₂ pos := PicariaPosition.ext (mul_smul g₁ g₂ pos.board) rfl
@[simp] theorem board_smul (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).board = g • pos.board := rfl
@[simp] theorem turn_smul (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).turn = pos.turn := rfl
private lemma board_initialPosition_aux :
    initialPosition.board = emptyBoard := rfl
@[simp] theorem smul_initialPosition (g : DihedralGroup 4) :
    g • initialPosition = initialPosition :=
  PicariaPosition.ext (by rw [board_smul, board_initialPosition_aux, PicariaBoard.smul_emptyBoard])
    rfl
/-- Terminal status is invariant under `DihedralGroup 4` symmetries. -/
theorem isTerminal_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).IsTerminal ↔ pos.IsTerminal := by
  rw [isTerminal_iff, isTerminal_iff, board_smul, PicariaBoard.hasWin_smul_iff,
    PicariaBoard.hasWin_smul_iff]
/-- Winning status for player `p` is invariant under `DihedralGroup 4` symmetries. -/
theorem winsPosition_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) (p : PicariaPlayer) :
    (g • pos).WinsPosition p ↔ pos.WinsPosition p := by
  rw [winsPosition_iff, winsPosition_iff, board_smul, PicariaBoard.hasWin_smul_iff,
    PicariaBoard.hasWin_smul_iff]
/-- Placement-phase status is invariant under `DihedralGroup 4` symmetries. -/
theorem isPlacementPhase_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).IsPlacementPhase ↔ pos.IsPlacementPhase := by simp
/-- Sliding-phase status is invariant under `DihedralGroup 4` symmetries. -/
theorem isSlidingPhase_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).IsSlidingPhase ↔ pos.IsSlidingPhase := by simp
private lemma isLegalMove_smul {pos pos' : PicariaPosition} (g : DihedralGroup 4)
    (hm : pos.IsLegalMove pos') : (g • pos).IsLegalMove (g • pos') := by
  rcases hm with ⟨ht, hturn, ⟨hp, v, hv, hb⟩ | ⟨hs, u, v, hu, hv, hadj, hb⟩⟩
  · exact ⟨(isTerminal_smul_iff g pos).not.mpr ht, by simpa using hturn,
      Or.inl ⟨(isPlacementPhase_smul_iff g pos).mpr hp, g • v, by simp [hv], by simp [hb]⟩⟩
  · exact ⟨(isTerminal_smul_iff g pos).not.mpr ht, by simpa using hturn,
      Or.inr ⟨(isSlidingPhase_smul_iff g pos).mpr hs, g • u, g • v, by simp [hu], by simp [hv],
        (picariaGraph_adj_smul_iff g u v).mpr hadj, by simp [hb]⟩⟩
/-- Legal moves are equivariant under simultaneous `DihedralGroup 4` action on source and target. -/
@[simp] theorem isLegalMove_smul_iff (g : DihedralGroup 4) (pos pos' : PicariaPosition) :
    (g • pos).IsLegalMove (g • pos') ↔ pos.IsLegalMove pos' :=
  ⟨fun h ↦ by simpa using isLegalMove_smul g⁻¹ h, isLegalMove_smul g⟩
private lemma isWellFormed_smul {pos : PicariaPosition} (g : DihedralGroup 4)
    (hwf : pos.IsWellFormed) : (g • pos).IsWellFormed := by
  rcases hwf with ⟨hnw, hcounts⟩
  exact ⟨by rw [board_smul, turn_smul, PicariaBoard.hasWin_smul_iff]; exact hnw,
    by simpa using hcounts⟩
/-- Well-formedness is invariant under `DihedralGroup 4` symmetries. -/
@[simp] theorem isWellFormed_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).IsWellFormed ↔ pos.IsWellFormed :=
  ⟨fun h ↦ by simpa using isWellFormed_smul g⁻¹ h, isWellFormed_smul g⟩
@[simp] theorem swapColors_smul (g : DihedralGroup 4) (pos : PicariaPosition) :
    (g • pos).swapColors = g • pos.swapColors := by ext : 1 <;> simp
end PicariaPosition

private lemma inductiveWin_smul {p : PicariaPlayer} {pos : PicariaPosition} (g : DihedralGroup 4)
    (h : InductiveWin p pos) : InductiveWin p (g • pos) := by
  induction h with
  | won hw => exact .won ((PicariaPosition.winsPosition_smul_iff g _ p).mpr hw)
  | self ht hturn hm _ ih =>
    exact .self ((PicariaPosition.isTerminal_smul_iff g _).not.mpr ht) (by simpa using hturn)
      ((PicariaPosition.isLegalMove_smul_iff g _ _).mpr hm) ih
  | @opp x ht hturn _ ih =>
    refine .opp ((PicariaPosition.isTerminal_smul_iff g x).not.mpr ht) (by simpa using hturn)
      fun pos'' hm'' ↦ ?_
    have hm : x.IsLegalMove (g⁻¹ • pos'') :=
      (PicariaPosition.isLegalMove_smul_iff g x (g⁻¹ • pos'')).mp (by simpa using hm'')
    simpa using ih (g⁻¹ • pos'') hm
/-- `InductiveWin` is invariant under `DihedralGroup 4` symmetries. -/
@[simp] theorem inductiveWin_smul_iff (g : DihedralGroup 4) (p : PicariaPlayer)
    (pos : PicariaPosition) : InductiveWin p (g • pos) ↔ InductiveWin p pos :=
  ⟨fun h ↦ by simpa using inductiveWin_smul g⁻¹ h, inductiveWin_smul g⟩
/-- On well-formed positions, `CanForceWin` is invariant under `DihedralGroup 4` symmetries. -/
theorem canForceWin_smul_iff {g : DihedralGroup 4} {p : PicariaPlayer} {pos : PicariaPosition}
    (hpos : pos.IsWellFormed) : CanForceWin p (g • pos) ↔ CanForceWin p pos := by
  have hg : (g • pos).IsWellFormed := (PicariaPosition.isWellFormed_smul_iff g pos).mpr hpos
  rw [← inductiveWin_iff_canForceWin hg, ← inductiveWin_iff_canForceWin hpos,
    inductiveWin_smul_iff]
/-- On well-formed positions, `CanPreventWin` is invariant under `DihedralGroup 4` symmetries. -/
theorem canPreventWin_smul_iff {g : DihedralGroup 4} {q : PicariaPlayer} {pos : PicariaPosition}
    (hpos : pos.IsWellFormed) : CanPreventWin q (g • pos) ↔ CanPreventWin q pos := by
  have hg : (g • pos).IsWellFormed := (PicariaPosition.isWellFormed_smul_iff g pos).mpr hpos
  have h1 : CanPreventWin q.opp.opp (g • pos) ↔ ¬ CanForceWin q.opp (g • pos) :=
    canPreventWin_iff_not_canForceWin hg
  have h2 : CanPreventWin q.opp.opp pos ↔ ¬ CanForceWin q.opp pos :=
    canPreventWin_iff_not_canForceWin hpos
  rw [PicariaPlayer.opp_opp] at h1 h2; rw [h1, h2, canForceWin_smul_iff hpos]
/-- On well-formed positions, `IsDraw` is invariant under `DihedralGroup 4` symmetries. -/
theorem isDraw_smul_iff {g : DihedralGroup 4} {pos : PicariaPosition}
    (hpos : pos.IsWellFormed) : IsDraw (g • pos) ↔ IsDraw pos := by
  have hg : (g • pos).IsWellFormed := (PicariaPosition.isWellFormed_smul_iff g pos).mpr hpos
  rw [isDraw_iff_not_canForceWin hg, isDraw_iff_not_canForceWin hpos,
    canForceWin_smul_iff hpos, canForceWin_smul_iff hpos]

/-! ### Loop and Dual-Loop Position Orbits -/
/-- The canonical Loop board configuration: `X` at `(1, 1)`, `(1, 2)`, `(2, 0)` and `O` at
`(0, 2)`, `(1, 0)`, `(2, 2)`. -/
def loopBoard : PicariaBoard :=
  PicariaBoard.ofSets {(1, 1), (1, 2), (2, 0)} {(0, 2), (1, 0), (2, 2)}
/-- The canonical Loop position (`loopBoard` with `X` to move). -/
def loopPosition : PicariaPosition := ⟨loopBoard, .X⟩
@[simp] theorem board_loopPosition : loopPosition.board = loopBoard := rfl
@[simp] theorem turn_loopPosition : loopPosition.turn = .X := rfl
/-- Predicate asserting that `pos` lies in the `DihedralGroup 4`-orbit of `loopPosition`. -/
def IsLoopPosition (pos : PicariaPosition) : Prop :=
  ∃ g : DihedralGroup 4, g • loopPosition = pos
/-- Definitional unfolding of `IsLoopPosition`. -/
theorem isLoopPosition_def (pos : PicariaPosition) :
    IsLoopPosition pos = (∃ g : DihedralGroup 4, g • loopPosition = pos) := rfl
@[simp, grind =] theorem isLoopPosition_iff {pos : PicariaPosition} :
    IsLoopPosition pos ↔ ∃ g : DihedralGroup 4, g • loopPosition = pos := Iff.rfl
/-- Decidability of `IsLoopPosition`. -/
@[instance_reducible] def instDecidablePredIsLoopPosition : DecidablePred IsLoopPosition :=
  fun pos ↦ decidable_of_iff (∃ g : DihedralGroup 4, g • loopPosition = pos)
    isLoopPosition_iff.symm
attribute [instance] instDecidablePredIsLoopPosition
/-- The canonical `loopPosition` is a Loop position. -/
theorem isLoopPosition_loopPosition : IsLoopPosition loopPosition := ⟨1, one_smul _ _⟩
/-- Loop positions are closed under the `DihedralGroup 4` symmetry action. -/
theorem IsLoopPosition.smul {pos : PicariaPosition} (h : IsLoopPosition pos)
    (g : DihedralGroup 4) : IsLoopPosition (g • pos) := by
  rcases h with ⟨g', rfl⟩; exact ⟨g * g', mul_smul g g' loopPosition⟩
/-- Acting by `DihedralGroup 4` preserves `IsLoopPosition`. -/
theorem isLoopPosition_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    IsLoopPosition (g • pos) ↔ IsLoopPosition pos :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩
private lemma isSlidingPhase_loopPosition : loopPosition.IsSlidingPhase := by
  rw [PicariaPosition.isSlidingPhase_iff, board_loopPosition]
  exact ⟨(congrArg Finset.card (PicariaBoard.stoneSet_ofSets_X
      {(1, 1), (1, 2), (2, 0)} {(0, 2), (1, 0), (2, 2)})).trans (by decide),
    (congrArg Finset.card (PicariaBoard.stoneSet_ofSets_O
      (xs := {(1, 1), (1, 2), (2, 0)}) (os := {(0, 2), (1, 0), (2, 2)})
      (by decide))).trans (by decide)⟩
/-- Every Loop position is in the sliding phase. -/
theorem IsLoopPosition.isSlidingPhase {pos : PicariaPosition} (h : IsLoopPosition pos) :
    pos.IsSlidingPhase := by
  rcases h with ⟨g, rfl⟩
  exact (PicariaPosition.isSlidingPhase_smul_iff g loopPosition).mpr isSlidingPhase_loopPosition
private lemma not_isTerminal_loopPosition : ¬ loopPosition.IsTerminal := by
  rw [← fastIsTerminal_iff]; decide
/-- No Loop position is terminal. -/
theorem IsLoopPosition.not_isTerminal {pos : PicariaPosition} (h : IsLoopPosition pos) :
    ¬ pos.IsTerminal := by
  rcases h with ⟨g, rfl⟩
  exact (PicariaPosition.isTerminal_smul_iff g loopPosition).not.mpr not_isTerminal_loopPosition
/-- Every Loop position is well-formed. -/
theorem IsLoopPosition.isWellFormed {pos : PicariaPosition} (h : IsLoopPosition pos) :
    pos.IsWellFormed := isWellFormed_of_isSlidingPhase h.isSlidingPhase h.not_isTerminal
/-- At every Loop position, it is player `X`'s turn to move. -/
theorem IsLoopPosition.turn_eq_X {pos : PicariaPosition} (h : IsLoopPosition pos) :
    pos.turn = .X := by rcases h with ⟨_, rfl⟩; rfl
/-- Every Loop position has an `X`-stone at `centerCell`. -/
theorem IsLoopPosition.cell_centerCell {pos : PicariaPosition} (h : IsLoopPosition pos) :
    pos.board.cell centerCell = some .X := by
  rcases h with ⟨g, rfl⟩
  rw [PicariaPosition.board_smul, PicariaBoard.cell_smul, smul_centerCell]; rfl
/-- Finite set of all `8` Loop positions (the `DihedralGroup 4`-orbit of `loopPosition`). -/
def loopPositions : Finset PicariaPosition :=
  (Finset.univ : Finset (DihedralGroup 4)).image (· • loopPosition)
@[simp] theorem mem_loopPositions_iff {pos : PicariaPosition} :
    pos ∈ loopPositions ↔ IsLoopPosition pos := by simp [loopPositions]
private lemma smul_loopPosition_injective :
    Function.Injective (fun g : DihedralGroup 4 ↦ g • loopPosition) := by
  have htriv : ∀ g : DihedralGroup 4,
      (g • loopBoard).cell (1, 2) = loopBoard.cell (1, 2) →
      (g • loopBoard).cell (2, 0) = loopBoard.cell (2, 0) → g = 1 := by decide
  intro g₁ g₂ heq
  have hb : g₁ • loopBoard = g₂ • loopBoard := congrArg PicariaPosition.board heq
  have hfix : (g₂⁻¹ * g₁) • loopBoard = loopBoard := by rw [mul_smul, hb, inv_smul_smul]
  exact (inv_mul_eq_one.mp (htriv (g₂⁻¹ * g₁)
    (congrArg (fun b ↦ b.cell (1, 2)) hfix) (congrArg (fun b ↦ b.cell (2, 0)) hfix))).symm
/-- There are `8` distinct Loop positions. -/
@[simp] theorem card_loopPositions : loopPositions.card = 8 := by
  rw [loopPositions, Finset.card_image_of_injective _ smul_loopPosition_injective,
    Finset.card_univ, DihedralGroup.card]

/-- The canonical Dual-Loop board configuration: `X` at `(0, 2)`, `(1, 0)`, `(2, 2)` and `O` at
`(1, 1)`, `(1, 2)`, `(2, 0)`. -/
def dualLoopBoard : PicariaBoard :=
  PicariaBoard.ofSets {(0, 2), (1, 0), (2, 2)} {(1, 1), (1, 2), (2, 0)}
/-- The canonical Dual-Loop position (`dualLoopBoard` with `O` to move). -/
def dualLoopPosition : PicariaPosition := ⟨dualLoopBoard, .O⟩
@[simp] theorem board_dualLoopPosition : dualLoopPosition.board = dualLoopBoard := rfl
@[simp] theorem turn_dualLoopPosition : dualLoopPosition.turn = .O := rfl
/-- Predicate asserting that `pos` lies in the `DihedralGroup 4`-orbit of `dualLoopPosition`. -/
def IsDualLoopPosition (pos : PicariaPosition) : Prop :=
  ∃ g : DihedralGroup 4, g • dualLoopPosition = pos
/-- Definitional unfolding of `IsDualLoopPosition`. -/
theorem isDualLoopPosition_def (pos : PicariaPosition) :
    IsDualLoopPosition pos = (∃ g : DihedralGroup 4, g • dualLoopPosition = pos) := rfl
@[simp, grind =] theorem isDualLoopPosition_iff {pos : PicariaPosition} :
    IsDualLoopPosition pos ↔ ∃ g : DihedralGroup 4, g • dualLoopPosition = pos := Iff.rfl
/-- Decidability of `IsDualLoopPosition`. -/
@[instance_reducible] def instDecidablePredIsDualLoopPosition : DecidablePred IsDualLoopPosition :=
  fun pos ↦ decidable_of_iff (∃ g : DihedralGroup 4, g • dualLoopPosition = pos)
    isDualLoopPosition_iff.symm
attribute [instance] instDecidablePredIsDualLoopPosition
/-- The canonical `dualLoopPosition` is a Dual-Loop position. -/
theorem isDualLoopPosition_dualLoopPosition : IsDualLoopPosition dualLoopPosition :=
  ⟨1, one_smul _ _⟩
/-- Dual-Loop positions are closed under the `DihedralGroup 4` symmetry action. -/
theorem IsDualLoopPosition.smul {pos : PicariaPosition} (h : IsDualLoopPosition pos)
    (g : DihedralGroup 4) : IsDualLoopPosition (g • pos) := by
  rcases h with ⟨g', rfl⟩; exact ⟨g * g', mul_smul g g' dualLoopPosition⟩
/-- Acting by `DihedralGroup 4` preserves `IsDualLoopPosition`. -/
theorem isDualLoopPosition_smul_iff (g : DihedralGroup 4) (pos : PicariaPosition) :
    IsDualLoopPosition (g • pos) ↔ IsDualLoopPosition pos :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩
private lemma swapColors_loopBoard : loopBoard.swapColors = dualLoopBoard := by
  apply PicariaBoard.ext; funext c; rw [PicariaBoard.cell_swapColors]; revert c; decide
/-- Color swapping maps `loopPosition` to `dualLoopPosition`. -/
@[simp] theorem swapColors_loopPosition : loopPosition.swapColors = dualLoopPosition :=
  PicariaPosition.ext swapColors_loopBoard rfl
/-- Color swapping maps `dualLoopPosition` back to `loopPosition`. -/
@[simp] theorem swapColors_dualLoopPosition : dualLoopPosition.swapColors = loopPosition := by
  rw [← swapColors_loopPosition, PicariaPosition.swapColors_swapColors]
/-- Color swapping exchanges `IsDualLoopPosition` and `IsLoopPosition`. -/
theorem isDualLoopPosition_swapColors_iff {pos : PicariaPosition} :
    IsDualLoopPosition pos.swapColors ↔ IsLoopPosition pos := by
  rw [isDualLoopPosition_iff, isLoopPosition_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
  · simpa [PicariaPosition.swapColors_smul] using congrArg PicariaPosition.swapColors hg
  · rw [← hg, PicariaPosition.swapColors_smul, swapColors_loopPosition]
/-- Color swapping exchanges `IsLoopPosition` and `IsDualLoopPosition`. -/
theorem isLoopPosition_swapColors_iff {pos : PicariaPosition} :
    IsLoopPosition pos.swapColors ↔ IsDualLoopPosition pos := by
  rw [← isDualLoopPosition_swapColors_iff, PicariaPosition.swapColors_swapColors]
/-- Every Dual-Loop position is in the sliding phase. -/
theorem IsDualLoopPosition.isSlidingPhase {pos : PicariaPosition} (h : IsDualLoopPosition pos) :
    pos.IsSlidingPhase :=
  (PicariaPosition.isSlidingPhase_swapColors pos).mp
    (isLoopPosition_swapColors_iff.mpr h).isSlidingPhase
/-- No Dual-Loop position is terminal. -/
theorem IsDualLoopPosition.not_isTerminal {pos : PicariaPosition} (h : IsDualLoopPosition pos) :
    ¬ pos.IsTerminal :=
  (PicariaPosition.isTerminal_swapColors pos).not.mp
    (isLoopPosition_swapColors_iff.mpr h).not_isTerminal
/-- Every Dual-Loop position is well-formed. -/
theorem IsDualLoopPosition.isWellFormed {pos : PicariaPosition} (h : IsDualLoopPosition pos) :
    pos.IsWellFormed := isWellFormed_of_isSlidingPhase h.isSlidingPhase h.not_isTerminal
/-- At every Dual-Loop position, it is player `O`'s turn to move. -/
theorem IsDualLoopPosition.turn_eq_O {pos : PicariaPosition} (h : IsDualLoopPosition pos) :
    pos.turn = .O := by rcases h with ⟨_, rfl⟩; rfl
/-- Every Dual-Loop position has an `O`-stone at `centerCell`. -/
theorem IsDualLoopPosition.cell_centerCell {pos : PicariaPosition} (h : IsDualLoopPosition pos) :
    pos.board.cell centerCell = some .O := by
  rcases h with ⟨g, rfl⟩
  rw [PicariaPosition.board_smul, PicariaBoard.cell_smul, smul_centerCell]; rfl
/-- Finite set of all `8` Dual-Loop positions (the `DihedralGroup 4`-orbit of `dualLoopPosition`).
-/
def dualLoopPositions : Finset PicariaPosition :=
  (Finset.univ : Finset (DihedralGroup 4)).image (· • dualLoopPosition)
@[simp] theorem mem_dualLoopPositions_iff {pos : PicariaPosition} :
    pos ∈ dualLoopPositions ↔ IsDualLoopPosition pos := by simp [dualLoopPositions]
/-- There are `8` distinct Dual-Loop positions. -/
@[simp] theorem card_dualLoopPositions : dualLoopPositions.card = 8 := by
  have heq : dualLoopPositions = loopPositions.image PicariaPosition.swapColors := by
    ext pos; simp only [mem_dualLoopPositions_iff, Finset.mem_image, mem_loopPositions_iff]
    exact ⟨fun h ↦ ⟨pos.swapColors, isLoopPosition_swapColors_iff.mpr h,
        PicariaPosition.swapColors_swapColors pos⟩,
      fun ⟨q, hq, hqp⟩ ↦ hqp ▸ isDualLoopPosition_swapColors_iff.mpr hq⟩
  rw [heq, Finset.card_image_of_injective _
    (Function.Involutive.injective PicariaPosition.swapColors_swapColors), card_loopPositions]

end Papers.arxiv_1607_04236
