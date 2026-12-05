module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Israel Rocha,
"Eternal Picaria", arXiv:1607.04236 (v1), https://arxiv.org/abs/1607.04236.
Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_1607_04236.Symmetry
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

/-!
# Burnside Enumeration of Second-Phase Picaria Positions

Burnside-lemma enumeration of second-phase (`3` `X`-stones, `3` `O`-stones) Picaria boards and
positions modulo the square symmetry group `DihedralGroup 4` and exclusion of simultaneous
three-in-a-row board orbits, formalized for Urban Larsson and Israel Rocha, *Eternal Picaria*
(`arXiv:1607.04236v1`). Reachability from `initialPosition` and the sharp `408` / `366` orbit
counts are formalized in `Papers/arxiv_1607_04236/Reachability.lean`.

## Main declarations
- **Unrestricted second-phase boards and positions**: `Papers.arxiv_1607_04236.SlidingBoard`,
  `Papers.arxiv_1607_04236.card_slidingBoard`,
  `Papers.arxiv_1607_04236.card_slidingBoard_eq_multinomial`,
  `Papers.arxiv_1607_04236.card_fixedBy_slidingBoard_one`,
  `Papers.arxiv_1607_04236.card_fixedBy_slidingBoard_r_one`,
  `Papers.arxiv_1607_04236.card_fixedBy_slidingBoard_r_two`,
  `Papers.arxiv_1607_04236.card_fixedBy_slidingBoard_r_three`,
  `Papers.arxiv_1607_04236.card_fixedBy_slidingBoard_sr`,
  `Papers.arxiv_1607_04236.card_fixedBy_slidingBoard_sr_eq_mul_factorial`,
  `Papers.arxiv_1607_04236.card_slidingBoardOrbits`,
  `Papers.arxiv_1607_04236.SlidingPosition`, `Papers.arxiv_1607_04236.card_slidingPosition`,
  `Papers.arxiv_1607_04236.card_slidingPositionOrbits`.
- **Simultaneous three-in-a-row exclusion**: `Papers.arxiv_1607_04236.DoubleWinSlidingBoard`,
  `Papers.arxiv_1607_04236.NoDoubleWinSlidingBoard`, `Papers.arxiv_1607_04236.doubleWinBoard₁`,
  `Papers.arxiv_1607_04236.doubleWinBoard₂`, `Papers.arxiv_1607_04236.doubleWinBoard₃`,
  `Papers.arxiv_1607_04236.exists_smul_doubleWinBoard`,
  `Papers.arxiv_1607_04236.card_doubleWinSlidingBoard`,
  `Papers.arxiv_1607_04236.card_doubleWinSlidingBoardOrbits`,
  `Papers.arxiv_1607_04236.card_noDoubleWinSlidingBoard`,
  `Papers.arxiv_1607_04236.card_noDoubleWinSlidingBoardOrbits`,
  `Papers.arxiv_1607_04236.NoDoubleWinSlidingPosition`,
  `Papers.arxiv_1607_04236.card_noDoubleWinSlidingPosition`,
  `Papers.arxiv_1607_04236.card_noDoubleWinSlidingPositionOrbits`.
- **Dihedral reflection coordinate infrastructure**:
  `Papers.arxiv_1607_04236.PicariaBoard.ofSets_stoneSet`,
  `Papers.arxiv_1607_04236.hasThreeInARow_iff_mem_winningLines`,
  `Papers.arxiv_1607_04236.hasWin_slidingBoard_iff`, `Papers.arxiv_1607_04236.permFin3Cell`,
  `Papers.arxiv_1607_04236.srBoard₀`, `Papers.arxiv_1607_04236.srBoard₁`,
  `Papers.arxiv_1607_04236.burnside_slidingBoardTurnSubtype`.

## Source correspondence
- `arXiv:1607.04236v1`, Section 1 (line 157) and Section 3 (lines 2026–2112): Burnside enumeration
  of `228` unrestricted second-phase board orbits (`card_slidingBoardOrbits`) and `456`
  unrestricted `(board, turn)` orbits (`card_slidingPositionOrbits`).
- `arXiv:1607.04236v1`, Section 3 (lines 2115–2148): exclusion of the `3` simultaneous
  three-in-a-row board orbits (`doubleWinBoard₁`, `doubleWinBoard₂`, `doubleWinBoard₃`,
  `card_doubleWinSlidingBoardOrbits`), leaving `225` board orbits
  (`card_noDoubleWinSlidingBoardOrbits`) and `450` `(board, turn)` orbits
  (`card_noDoubleWinSlidingPositionOrbits`).

## Formalization notes
- Section 1 (line 157 of `arXiv:1607.04236v1`) states that there are `456` second-phase positions
  modulo symmetries, whereas Section 3 (line 2147 of `arXiv:1607.04236v1`) gives `450` after
  excluding the `3` simultaneous three-in-a-row board orbits (`228 - 3 = 225` board orbits across
  both players' turns). See `Papers/arxiv_1607_04236/Reachability.lean` for the further refinement
  excluding the `42` unreachable `board.HasWin turn` orbits (`408` reachable second-phase
  `(board, turn)` orbits, `366` non-terminal).
-/

@[expose] public section

namespace Papers.arxiv_1607_04236

/-! ### Dihedral Burnside Infrastructure and Board Reconstruction Helpers -/
private lemma stoneCount_eq_card_stoneSet (b : PicariaBoard) (p : PicariaPlayer) :
    b.stoneCount p = (b.stoneSet p).card := rfl
private lemma cell_ofSets_eq (xs os : Finset PicariaCell) (c : PicariaCell) :
    (PicariaBoard.ofSets xs os).cell c =
      if c ∈ xs then some .X else if c ∈ os then some .O else none := rfl

/-- Every board is uniquely reconstructed from its `X`-stone set and `O`-stone set. -/
@[simp] theorem PicariaBoard.ofSets_stoneSet (b : PicariaBoard) :
    PicariaBoard.ofSets (b.stoneSet .X) (b.stoneSet .O) = b := by
  ext c; rw [cell_ofSets_eq]
  cases hc : b.cell c with | none => simp [hc] | some p => cases p <;> simp [hc]

/-- Decidable membership in `MulAction.fixedBy X g` when `X` has decidable equality. -/
@[instance_reducible]
def instDecidablePredMemFixedBy {G X : Type*} [Monoid G] [MulAction G X] [DecidableEq X]
    (g : G) : DecidablePred (· ∈ MulAction.fixedBy X g) :=
  fun x ↦ decidable_of_iff (g • x = x) MulAction.mem_fixedBy.symm
attribute [scoped instance] instDecidablePredMemFixedBy

/-- Decidability of the orbit equivalence relation for a finite group action on a type with
decidable equality. -/
@[instance_reducible]
def instDecidableRelOrbitRel {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    [DecidableEq X] :
    DecidableRel (@HasEquiv.Equiv X (@instHasEquivOfSetoid X (MulAction.orbitRel G X))) :=
  fun a b ↦ decidable_of_iff (∃ g : G, g • b = a) MulAction.mem_orbit_iff.symm
attribute [scoped instance] instDecidableRelOrbitRel

private lemma burnside_dihedralGroup4 (X : Type*) [Fintype X] [DecidableEq X]
    [MulAction (DihedralGroup 4) X] :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) X) * 8 =
      Fintype.card (MulAction.fixedBy X (1 : DihedralGroup 4)) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.r (1 : ZMod 4))) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.r (2 : ZMod 4))) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.r (3 : ZMod 4))) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (0 : ZMod 4))) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (1 : ZMod 4))) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (2 : ZMod 4))) +
        Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (3 : ZMod 4))) := by
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup 4) X
  rw [DihedralGroup.card, show 2 * 4 = 8 by rfl] at hburn
  have huniv : (Finset.univ : Finset (DihedralGroup 4)) =
      {1, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3} := by decide
  rw [← hburn, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega

private lemma card_fixedBy_one_eq_card (X : Type*) [Fintype X] [DecidableEq X]
    [MulAction (DihedralGroup 4) X] :
    Fintype.card (MulAction.fixedBy X (1 : DihedralGroup 4)) = Fintype.card X :=
  Fintype.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, one_smul _ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

private def fixedByConjEquiv {X : Type*} [MulAction (DihedralGroup 4) X]
    {g₁ g₂ k : DihedralGroup 4} (hk : k * g₁ = g₂ * k) :
    MulAction.fixedBy X g₁ ≃ MulAction.fixedBy X g₂ where
  toFun x := ⟨k • x.1, by
    change g₂ • (k • x.1) = k • x.1; rw [← mul_smul, ← hk, mul_smul, show g₁ • x.1 = x.1 from x.2]⟩
  invFun y := ⟨k⁻¹ • y.1, by
    change g₁ • (k⁻¹ • y.1) = k⁻¹ • y.1
    have hk' : k⁻¹ * g₂ = g₁ * k⁻¹ := by
      calc k⁻¹ * g₂ = k⁻¹ * (g₂ * k) * k⁻¹ := by group
        _ = k⁻¹ * (k * g₁) * k⁻¹ := by rw [← hk]
        _ = g₁ * k⁻¹ := by group
    rw [← mul_smul, ← hk', mul_smul, show g₂ • y.1 = y.1 from y.2]⟩
  left_inv x := Subtype.ext (inv_smul_smul k x.1)
  right_inv y := Subtype.ext (smul_inv_smul k y.1)

private lemma card_fixedBy_sr_two_eq_sr_zero (X : Type*) [Fintype X] [DecidableEq X]
    [MulAction (DihedralGroup 4) X] :
    Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (2 : ZMod 4))) =
      Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (0 : ZMod 4))) :=
  (Fintype.card_congr (fixedByConjEquiv (k := DihedralGroup.r 1) (by decide))).symm

private lemma card_fixedBy_sr_three_eq_sr_one (X : Type*) [Fintype X] [DecidableEq X]
    [MulAction (DihedralGroup 4) X] :
    Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (3 : ZMod 4))) =
      Fintype.card (MulAction.fixedBy X (DihedralGroup.sr (1 : ZMod 4))) :=
  (Fintype.card_congr (fixedByConjEquiv (k := DihedralGroup.r 1) (by decide))).symm

private lemma card_orbits_congr_equiv {A B : Type*} [Fintype A] [DecidableEq A]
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
  have hA := burnside_dihedralGroup4 A; have hB := burnside_dihedralGroup4 B
  simp only [hfix] at hA; omega

private lemma card_orbits_equiv_board_prod_turn {P B : Type*} [Fintype P] [DecidableEq P]
    [MulAction (DihedralGroup 4) P] [Fintype B] [DecidableEq B] [MulAction (DihedralGroup 4) B]
    (e : P ≃ B × PicariaPlayer)
    (he : ∀ (g : DihedralGroup 4) (x : P), e (g • x) = (g • (e x).1, (e x).2)) :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) P) =
      2 * Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) B) := by
  have hfix : ∀ g : DihedralGroup 4,
      Fintype.card (MulAction.fixedBy P g) = 2 * Fintype.card (MulAction.fixedBy B g) := fun g ↦ by
    have hev : MulAction.fixedBy P g ≃ MulAction.fixedBy B g × PicariaPlayer :=
      { toFun := fun x ↦ (⟨(e x.1).1, by
          have hx := congrArg e (show g • x.1 = x.1 from x.2)
          rw [he] at hx; exact (Prod.mk.inj hx).1⟩, (e x.1).2)
        invFun := fun y ↦ ⟨e.symm (y.1.1, y.2),
          e.injective (by rw [he, e.apply_symm_apply]; exact Prod.ext y.1.2 rfl)⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
    rw [Fintype.card_congr hev, Fintype.card_prod, PicariaPlayer.card_picariaPlayer, mul_comm]
  have hP := burnside_dihedralGroup4 P; have hB := burnside_dihedralGroup4 B
  simp only [hfix] at hP; omega

/-! ### Unrestricted Second-Phase Boards and Positions (`228` and `456`) -/
/-- Second-phase Picaria board configurations containing `3` `X`-stones and `3` `O`-stones. -/
def SlidingBoard : Type := {b : PicariaBoard // b.stoneCount .X = 3 ∧ b.stoneCount .O = 3}

namespace SlidingBoard
/-- Decidable equality on `SlidingBoard`. -/
@[instance_reducible] def instDecidableEq : DecidableEq SlidingBoard :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Equivalence between `SlidingBoard` and disjoint `3`-cell subsets `(xs, os)`. -/
def equivPowersetPair : SlidingBoard ≃
    Σ xs : (Finset.univ : Finset PicariaCell).powersetCard 3,
      ((Finset.univ : Finset PicariaCell) \ xs.1).powersetCard 3 where
  toFun b :=
    ⟨⟨b.1.stoneSet .X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, b.2.1⟩⟩,
      ⟨b.1.stoneSet .O, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, b.1.disjoint_stoneSet.symm⟩, b.2.2⟩⟩⟩
  invFun p :=
    have hdisj := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp p.2.2).1).2.symm
    ⟨PicariaBoard.ofSets p.1.1 p.2.1,
      by rw [stoneCount_eq_card_stoneSet, PicariaBoard.stoneSet_ofSets_X]
         exact (Finset.mem_powersetCard.mp p.1.2).2,
      by rw [stoneCount_eq_card_stoneSet, PicariaBoard.stoneSet_ofSets_O hdisj]
         exact (Finset.mem_powersetCard.mp p.2.2).2⟩
  left_inv b := Subtype.ext (PicariaBoard.ofSets_stoneSet b.1)
  right_inv := fun ⟨⟨xs, _⟩, ⟨os, hos⟩⟩ ↦ by
    have hdisj := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp hos).1).2.symm
    have hX := PicariaBoard.stoneSet_ofSets_X xs os
    have hO := PicariaBoard.stoneSet_ofSets_O hdisj
    exact Sigma.ext (Subtype.ext hX) ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hX])).mpr hO)
/-- Finite type instance on `SlidingBoard` via `equivPowersetPair`. -/
@[instance_reducible] noncomputable def instFintype : Fintype SlidingBoard :=
  Fintype.ofEquiv _ equivPowersetPair.symm
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `SlidingBoard` induced by the board action. -/
instance instMulAction : MulAction (DihedralGroup 4) SlidingBoard where
  smul g b := ⟨g • b.1, by simp [b.2.1], by simp [b.2.2]⟩
  one_smul b := Subtype.ext (one_smul _ b.1)
  mul_smul g₁ g₂ b := Subtype.ext (mul_smul g₁ g₂ b.1)
@[simp] theorem val_smul (g : DihedralGroup 4) (b : SlidingBoard) : (g • b).1 = g • b.1 := rfl
end SlidingBoard

/-- There are `1680` unrestricted second-phase Picaria board configurations. -/
theorem card_slidingBoard : Fintype.card SlidingBoard = 1680 := by
  rw [Fintype.card_congr SlidingBoard.equivPowersetPair, Fintype.card_sigma]
  have hinner : ∀ xs : (Finset.univ : Finset PicariaCell).powersetCard 3,
      Fintype.card (((Finset.univ : Finset PicariaCell) \ xs.1).powersetCard 3) = 20 := fun xs ↦ by
    have hsdiff : ((Finset.univ : Finset PicariaCell) \ xs.1).card = 6 := by
      rw [Finset.card_sdiff, Finset.inter_univ, (Finset.mem_powersetCard.mp xs.2).2]; decide
    rw [Fintype.card_coe, Finset.card_powersetCard, hsdiff]; decide
  simp_rw [hinner, Finset.sum_const, smul_eq_mul]
  rw [Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    show (Finset.univ : Finset PicariaCell).card = 9 by decide]; decide

/-- The count of second-phase boards equals the multinomial coefficient `9! / (3! * 3! * 3!)`. -/
theorem card_slidingBoard_eq_multinomial :
    Fintype.card SlidingBoard =
      Nat.factorial 9 / (Nat.factorial 3 * Nat.factorial 3 * Nat.factorial 3) := by
  rw [card_slidingBoard]; decide

/-- The identity element of `DihedralGroup 4` fixes all `1680` second-phase boards. -/
theorem card_fixedBy_slidingBoard_one :
    Fintype.card (MulAction.fixedBy SlidingBoard (1 : DihedralGroup 4)) = 1680 := by
  rw [card_fixedBy_one_eq_card, card_slidingBoard]

private def rot2PairEquiv : Unit ⊕ (Fin 4 × Bool) ≃ PicariaCell where
  toFun
    | .inl () => (1, 1)
    | .inr (0, false) => (0, 0) | .inr (0, true) => (2, 2)
    | .inr (1, false) => (0, 1) | .inr (1, true) => (2, 1)
    | .inr (2, false) => (0, 2) | .inr (2, true) => (2, 0)
    | .inr (3, false) => (1, 0) | .inr (3, true) => (1, 2)
  invFun
    | (1, 1) => .inl ()
    | (0, 0) => .inr (0, false) | (2, 2) => .inr (0, true)
    | (0, 1) => .inr (1, false) | (2, 1) => .inr (1, true)
    | (0, 2) => .inr (2, false) | (2, 0) => .inr (2, true)
    | (1, 0) => .inr (3, false) | (1, 2) => .inr (3, true)
  left_inv w := by revert w; decide
  right_inv c := by revert c; decide

private lemma centerCell_mem_of_rot2_inv {S : Finset PicariaCell}
    (hinv : ∀ c : PicariaCell, rotCell 2 c ∈ S ↔ c ∈ S) (hcard : S.card = 3) :
    centerCell ∈ S := by
  have hflip : ∀ k : Fin 4, rotCell 2 (rot2PairEquiv (.inr (k, false))) =
      rot2PairEquiv (.inr (k, true)) := by decide
  have heq : S.card = Fintype.card {w : Unit ⊕ (Fin 4 × Bool) // rot2PairEquiv w ∈ S} := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (rot2PairEquiv.symm.subtypeEquiv (by simp))
  have hev : {w : Unit ⊕ (Fin 4 × Bool) // rot2PairEquiv w ∈ S} ≃
      {u : Unit // rot2PairEquiv (.inl u) ∈ S} ⊕
        ({k : Fin 4 // rot2PairEquiv (.inr (k, false)) ∈ S} × Bool) :=
    { toFun := fun
        | ⟨.inl u, hu⟩ => .inl ⟨u, hu⟩
        | ⟨.inr (k, false), hk⟩ => .inr (⟨k, hk⟩, false)
        | ⟨.inr (k, true), hk⟩ => .inr (⟨k, (hinv _).mp (by rwa [hflip k])⟩, true)
      invFun := fun
        | .inl ⟨u, hu⟩ => ⟨.inl u, hu⟩
        | .inr (⟨k, hk⟩, false) => ⟨.inr (k, false), hk⟩
        | .inr (⟨k, hk⟩, true) => ⟨.inr (k, true), by rw [← hflip k]; exact (hinv _).mpr hk⟩
      left_inv := fun
        | ⟨.inl _, _⟩ => rfl | ⟨.inr (_, false), _⟩ => rfl | ⟨.inr (_, true), _⟩ => rfl
      right_inv := fun
        | .inl ⟨_, _⟩ => rfl | .inr (⟨_, _⟩, false) => rfl | .inr (⟨_, _⟩, true) => rfl }
  have hsum := Fintype.card_congr hev
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hsum
  obtain ⟨⟨⟨⟩, hu⟩⟩ := Fintype.card_pos_iff.mp
    (by omega : 0 < Fintype.card {u : Unit // rot2PairEquiv (.inl u) ∈ S})
  exact hu

private lemma isEmpty_fixedBy_slidingBoard_r_two :
    IsEmpty (MulAction.fixedBy SlidingBoard (DihedralGroup.r (2 : ZMod 4))) := by
  have hrev : ∀ x : PicariaCell, rotCell 2 (rotCell 2 x) = x := by decide
  refine ⟨fun ⟨b, hb⟩ ↦ ?_⟩
  have hfix : (DihedralGroup.r (2 : ZMod 4)) • b = b := hb
  rcases b with ⟨board, hX, hO⟩
  have hb' : (DihedralGroup.r (2 : ZMod 4)) • board = board := congrArg Subtype.val hfix
  have hinv : ∀ p : PicariaPlayer, ∀ c : PicariaCell,
      rotCell 2 c ∈ board.stoneSet p ↔ c ∈ board.stoneSet p := fun p c ↦ by
    have hset : ((DihedralGroup.r (2 : ZMod 4)) • board).stoneSet p = board.stoneSet p := by
      rw [hb']
    rw [PicariaBoard.stoneSet_smul] at hset
    exact ⟨fun hm ↦ by have h := Finset.mem_image_of_mem ((DihedralGroup.r (2 : ZMod 4)) • ·) hm
                       rwa [r_smul_cell, hrev c, hset] at h,
           fun hm ↦ by have h := Finset.mem_image_of_mem ((DihedralGroup.r (2 : ZMod 4)) • ·) hm
                       rwa [r_smul_cell, hset] at h⟩
  exact Finset.disjoint_left.mp board.disjoint_stoneSet
    (centerCell_mem_of_rot2_inv (hinv .X) hX) (centerCell_mem_of_rot2_inv (hinv .O) hO)

/-- Half-turn rotation `DihedralGroup.r 2` fixes `0` second-phase boards. -/
theorem card_fixedBy_slidingBoard_r_two :
    Fintype.card (MulAction.fixedBy SlidingBoard (DihedralGroup.r (2 : ZMod 4))) = 0 :=
  @Fintype.card_eq_zero _ _ isEmpty_fixedBy_slidingBoard_r_two

/-- Quarter-turn rotation `DihedralGroup.r 1` fixes `0` second-phase boards. -/
theorem card_fixedBy_slidingBoard_r_one :
    Fintype.card (MulAction.fixedBy SlidingBoard (DihedralGroup.r (1 : ZMod 4))) = 0 := by
  refine @Fintype.card_eq_zero _ _ ⟨fun ⟨b, hb⟩ ↦ isEmpty_fixedBy_slidingBoard_r_two.false ⟨b, ?_⟩⟩
  have hb1 : (DihedralGroup.r (1 : ZMod 4)) • b = b := hb
  change (DihedralGroup.r (2 : ZMod 4)) • b = b
  rw [show (DihedralGroup.r (2 : ZMod 4)) = .r 1 * .r 1 by decide, mul_smul, hb1, hb1]

/-- Three-quarter-turn rotation `DihedralGroup.r 3` fixes `0` second-phase boards. -/
theorem card_fixedBy_slidingBoard_r_three :
    Fintype.card (MulAction.fixedBy SlidingBoard (DihedralGroup.r (3 : ZMod 4))) = 0 := by
  refine @Fintype.card_eq_zero _ _ ⟨fun ⟨b, hb⟩ ↦ isEmpty_fixedBy_slidingBoard_r_two.false ⟨b, ?_⟩⟩
  have hb3 : (DihedralGroup.r (3 : ZMod 4)) • b = b := hb
  change (DihedralGroup.r (2 : ZMod 4)) • b = b
  rw [show (DihedralGroup.r (2 : ZMod 4)) = .r 3 * .r 3 by decide, mul_smul, hb3, hb3]

private lemma card_fixedBy_slidingSubtype_r
    {X : Type*} [Fintype X] [DecidableEq X] [MulAction (DihedralGroup 4) X]
    (proj : X → SlidingBoard) (hproj : ∀ (g : DihedralGroup 4) x, proj (g • x) = g • proj x)
    (i : ZMod 4) (hi : i ≠ 0) :
    Fintype.card (MulAction.fixedBy X (DihedralGroup.r i)) = 0 := by
  have hz : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  refine @Fintype.card_eq_zero _ _ ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  have hb' : DihedralGroup.r i • proj x = proj x := by
    rw [← hproj, show DihedralGroup.r i • x = x from hx]
  rcases hz i with rfl | rfl | rfl | rfl
  exacts [hi rfl,
    @Fintype.card_ne_zero (MulAction.fixedBy SlidingBoard (DihedralGroup.r 1)) _
      ⟨⟨proj x, hb'⟩⟩ card_fixedBy_slidingBoard_r_one,
    isEmpty_fixedBy_slidingBoard_r_two.false ⟨proj x, hb'⟩,
    @Fintype.card_ne_zero (MulAction.fixedBy SlidingBoard (DihedralGroup.r 3)) _
      ⟨⟨proj x, hb'⟩⟩ card_fixedBy_slidingBoard_r_three]

private def optionPlayerEquivFin3 : Option PicariaPlayer ≃ Fin 3 where
  toFun | none => 0 | some .X => 1 | some .O => 2
  invFun | 0 => none | 1 => some .X | 2 => some .O
  left_inv | none => rfl | some .X => rfl | some .O => rfl
  right_inv x := by fin_cases x <;> rfl

private def srCoordAct : Fin 3 ⊕ (Fin 3 × Bool) → Fin 3 ⊕ (Fin 3 × Bool)
  | .inl k => .inl k | .inr (k, b) => .inr (k, !b)

private def srCellEquiv₀ : Fin 3 ⊕ (Fin 3 × Bool) ≃ PicariaCell where
  toFun | .inl k => (k, 1) | .inr (k, false) => (k, 0) | .inr (k, true) => (k, 2)
  invFun c := match c.2 with | 0 => .inr (c.1, false) | 1 => .inl c.1 | 2 => .inr (c.1, true)
  left_inv w := by revert w; decide
  right_inv c := by revert c; decide

private def srCellEquiv₁ : Fin 3 ⊕ (Fin 3 × Bool) ≃ PicariaCell where
  toFun
    | .inl k => (k, k)
    | .inr (0, false) => (0, 1) | .inr (0, true) => (1, 0)
    | .inr (1, false) => (0, 2) | .inr (1, true) => (2, 0)
    | .inr (2, false) => (1, 2) | .inr (2, true) => (2, 1)
  invFun
    | (0, 0) => .inl 0 | (1, 1) => .inl 1 | (2, 2) => .inl 2
    | (0, 1) => .inr (0, false) | (1, 0) => .inr (0, true)
    | (0, 2) => .inr (1, false) | (2, 0) => .inr (1, true)
    | (1, 2) => .inr (2, false) | (2, 1) => .inr (2, true)
  left_inv w := by revert w; decide
  right_inv c := by revert c; decide

private def srEvalCoord (f g : Fin 3 → Option PicariaPlayer) :
    Fin 3 ⊕ (Fin 3 × Bool) → Option PicariaPlayer
  | .inl k => f k | .inr (k, _) => g k

private lemma card_filter_srEvalCoord (e : Fin 3 ⊕ (Fin 3 × Bool) ≃ PicariaCell)
    (f g : Fin 3 → Option PicariaPlayer) (v : Option PicariaPlayer) :
    (Finset.univ.filter (fun c : PicariaCell ↦ srEvalCoord f g (e.symm c) = v)).card =
      (Finset.univ.filter (fun k : Fin 3 ↦ f k = v)).card +
        2 * (Finset.univ.filter (fun k : Fin 3 ↦ g k = v)).card := by
  simp only [← Fintype.card_subtype]
  have hev₁ := e.symm.subtypeEquiv (p := fun c ↦ srEvalCoord f g (e.symm c) = v)
    (q := fun w ↦ srEvalCoord f g w = v) (fun _ ↦ Iff.rfl)
  have hev₂ : {w : Fin 3 ⊕ (Fin 3 × Bool) // srEvalCoord f g w = v} ≃
      {k : Fin 3 // f k = v} ⊕ ({k : Fin 3 // g k = v} × Bool) :=
    { toFun := fun | ⟨.inl k, hk⟩ => .inl ⟨k, hk⟩ | ⟨.inr (k, b0), hk⟩ => .inr (⟨k, hk⟩, b0)
      invFun := fun | .inl ⟨k, hk⟩ => ⟨.inl k, hk⟩ | .inr (⟨k, hk⟩, b0) => ⟨.inr (k, b0), hk⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (_, _), _⟩ => rfl
      right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr (⟨_, _⟩, _) => rfl }
  rw [Fintype.card_congr (hev₁.trans hev₂), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, mul_comm]

private lemma bijective_of_card_filter_ge_one {f : Fin 3 → Option PicariaPlayer}
    (hone : ∀ v : Option PicariaPlayer, (Finset.univ.filter (fun k : Fin 3 ↦ f k = v)).card ≥ 1) :
    Function.Bijective f :=
  (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨fun v ↦ let ⟨k, hk⟩ := Finset.card_pos.mp (hone v); ⟨k, (Finset.mem_filter.mp hk).2⟩,
     by rw [Fintype.card_congr optionPlayerEquivFin3, Fintype.card_fin]⟩

private lemma card_filter_eq_one_of_bijective {f : Fin 3 → Option PicariaPlayer}
    (hbij : Function.Bijective f) (v : Option PicariaPlayer) :
    (Finset.univ.filter (fun k : Fin 3 ↦ f k = v)).card = 1 := by
  obtain ⟨k₀, rfl⟩ := hbij.2 v
  have hset : Finset.univ.filter (fun k : Fin 3 ↦ f k = f k₀) = {k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ hbij.1 h, fun h ↦ congrArg f h⟩
  rw [hset, Finset.card_singleton]

private lemma sr_cell_eq_srEvalCoord {g : DihedralGroup 4} (hg_inv : g⁻¹ = g)
    (e : Fin 3 ⊕ (Fin 3 × Bool) ≃ PicariaCell) (he : ∀ w, g • e w = e (srCoordAct w))
    {b : PicariaBoard} (hfix : g • b = b) (c : PicariaCell) :
    b.cell c = srEvalCoord (fun k ↦ b.cell (e (.inl k)))
      (fun k ↦ b.cell (e (.inr (k, false)))) (e.symm c) := by
  conv_lhs => rw [← e.apply_symm_apply c]
  rcases e.symm c with k | ⟨k, b0⟩
  · rfl
  · cases b0
    · rfl
    · dsimp only [srEvalCoord]
      have h1 : b.cell (e (.inr (k, true))) = b.cell (g • e (.inr (k, false))) := by rw [he]; rfl
      rw [h1, show b.cell (g • e (.inr (k, false))) = (g⁻¹ • b).cell (e (.inr (k, false))) by simp,
        hg_inv, hfix]

private def srFixedBoard (g : DihedralGroup 4) (hg_inv : g⁻¹ = g)
    (e : Fin 3 ⊕ (Fin 3 × Bool) ≃ PicariaCell) (he : ∀ w, g • e w = e (srCoordAct w))
    (σ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) : MulAction.fixedBy SlidingBoard g :=
  let f : Fin 3 → Option PicariaPlayer := optionPlayerEquivFin3.symm ∘ σ.1
  let h : Fin 3 → Option PicariaPlayer := optionPlayerEquivFin3.symm ∘ σ.2
  let b : PicariaBoard := ⟨fun c ↦ srEvalCoord f h (e.symm c)⟩
  have hbf := optionPlayerEquivFin3.symm.bijective.comp σ.1.bijective
  have hbh := optionPlayerEquivFin3.symm.bijective.comp σ.2.bijective
  have hcnt : ∀ p : PicariaPlayer, b.stoneCount p = 3 := fun p ↦ by
    rw [stoneCount_eq_card_stoneSet]
    change (Finset.univ.filter (fun c : PicariaCell ↦ srEvalCoord f h (e.symm c) = some p)).card
      = 3
    rw [card_filter_srEvalCoord e f h (some p),
      card_filter_eq_one_of_bijective hbf (some p), card_filter_eq_one_of_bijective hbh (some p)]
  let sb : SlidingBoard := ⟨b, hcnt .X, hcnt .O⟩
  ⟨sb, Subtype.ext (PicariaBoard.ext (funext fun c ↦ by
    rw [SlidingBoard.val_smul, PicariaBoard.cell_smul, hg_inv]
    change srEvalCoord f h (e.symm (g • c)) = srEvalCoord f h (e.symm c)
    rw [show e.symm (g • c) = srCoordAct (e.symm c) from
      e.injective (by rw [e.apply_symm_apply, ← he, e.apply_symm_apply])]
    rcases e.symm c with k | ⟨k, _⟩ <;> rfl))⟩

private noncomputable def srFixedByCoordEquiv (g : DihedralGroup 4) (hg_inv : g⁻¹ = g)
    (e : Fin 3 ⊕ (Fin 3 × Bool) ≃ PicariaCell) (he : ∀ w, g • e w = e (srCoordAct w)) :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ≃ MulAction.fixedBy SlidingBoard g where
  toFun := srFixedBoard g hg_inv e he
  invFun x :=
    let f : Fin 3 → Option PicariaPlayer := fun k ↦ x.1.1.cell (e (.inl k))
    let h : Fin 3 → Option PicariaPlayer := fun k ↦ x.1.1.cell (e (.inr (k, false)))
    have hcell := sr_cell_eq_srEvalCoord hg_inv e he (congrArg Subtype.val x.2)
    have hcard_v : ∀ v : Option PicariaPlayer,
        (Finset.univ.filter (fun k : Fin 3 ↦ f k = v)).card +
          2 * (Finset.univ.filter (fun k : Fin 3 ↦ h k = v)).card = 3 := fun v ↦ by
      rw [← card_filter_srEvalCoord e f h v]
      have hflt : (Finset.univ.filter (fun c : PicariaCell ↦ srEvalCoord f h (e.symm c) = v)) =
          Finset.univ.filter (fun c : PicariaCell ↦ x.1.1.cell c = v) := by
        ext c; rw [Finset.mem_filter, Finset.mem_filter, hcell c]
      rw [hflt]; cases v with
      | none =>
        change x.1.1.emptySet.card = 3
        have := x.1.1.stoneCount_X_add_stoneCount_O_add_empty
        have := x.1.2.1; have := x.1.2.2; omega
      | some p => cases p <;> [exact x.1.2.1; exact x.1.2.2]
    have hbf := bijective_of_card_filter_ge_one (f := f) fun v ↦ by have := hcard_v v; omega
    have hbh := bijective_of_card_filter_ge_one (f := h) fun v ↦ by
      have := hcard_v v; have := card_filter_eq_one_of_bijective hbf v; omega
    (Equiv.ofBijective (optionPlayerEquivFin3 ∘ f) (optionPlayerEquivFin3.bijective.comp hbf),
     Equiv.ofBijective (optionPlayerEquivFin3 ∘ h) (optionPlayerEquivFin3.bijective.comp hbh))
  left_inv σ := by
    ext k : 2 <;>
    · change optionPlayerEquivFin3 (srEvalCoord _ _ _) = _
      simp [srEvalCoord]
  right_inv x := Subtype.ext (Subtype.ext (PicariaBoard.ext (funext fun c ↦ by
    change srEvalCoord _ _ (e.symm c) = x.1.1.cell c
    rw [sr_cell_eq_srEvalCoord hg_inv e he (congrArg Subtype.val x.2) c]
    rcases e.symm c with k | ⟨k, _⟩ <;> simp [srEvalCoord])))

private noncomputable def srFixedByEquiv₀ :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ≃
      MulAction.fixedBy SlidingBoard (DihedralGroup.sr (0 : ZMod 4)) :=
  srFixedByCoordEquiv (.sr 0) (by decide) srCellEquiv₀ (fun w ↦ by revert w; decide)

private noncomputable def srFixedByEquiv₁ :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ≃
      MulAction.fixedBy SlidingBoard (DihedralGroup.sr (1 : ZMod 4)) :=
  srFixedByCoordEquiv (.sr 1) (by decide) srCellEquiv₁ (fun w ↦ by revert w; decide)

/-- Every reflection `DihedralGroup.sr i` in `DihedralGroup 4` fixes `3! * 3!` second-phase
boards. -/
theorem card_fixedBy_slidingBoard_sr_eq_mul_factorial (i : ZMod 4) :
    Fintype.card (MulAction.fixedBy SlidingBoard (DihedralGroup.sr i)) =
      Nat.factorial 3 * Nat.factorial 3 := by
  have hperm : Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) =
      Nat.factorial 3 * Nat.factorial 3 := by rw [Fintype.card_prod, Fintype.card_perm]; rfl
  have h0 := (Fintype.card_congr srFixedByEquiv₀.symm).trans hperm
  have h1 := (Fintype.card_congr srFixedByEquiv₁.symm).trans hperm
  have hz : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hz with rfl | rfl | rfl | rfl
  exacts [h0, h1, (card_fixedBy_sr_two_eq_sr_zero SlidingBoard).trans h0,
    (card_fixedBy_sr_three_eq_sr_one SlidingBoard).trans h1]

/-- Every reflection `DihedralGroup.sr i` in `DihedralGroup 4` fixes `36` second-phase boards. -/
theorem card_fixedBy_slidingBoard_sr (i : ZMod 4) :
    Fintype.card (MulAction.fixedBy SlidingBoard (DihedralGroup.sr i)) = 36 :=
  (card_fixedBy_slidingBoard_sr_eq_mul_factorial i).trans (by decide)

/-- By Burnside's lemma, there are `228` `DihedralGroup 4`-orbits of unrestricted second-phase
Picaria boards. -/
theorem card_slidingBoardOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) SlidingBoard) = 228 := by
  have hburn := burnside_dihedralGroup4 SlidingBoard
  rw [card_fixedBy_slidingBoard_one, card_fixedBy_slidingBoard_r_one,
    card_fixedBy_slidingBoard_r_two, card_fixedBy_slidingBoard_r_three,
    card_fixedBy_slidingBoard_sr 0, card_fixedBy_slidingBoard_sr 1,
    card_fixedBy_slidingBoard_sr 2, card_fixedBy_slidingBoard_sr 3] at hburn; omega

/-- Unrestricted second-phase Picaria game positions (`3` `X`-stones, `3` `O`-stones, and player
to move). -/
def SlidingPosition : Type := {pos : PicariaPosition // pos.IsSlidingPhase}

namespace SlidingPosition
/-- Equivalence between `SlidingPosition` and `SlidingBoard × PicariaPlayer`. -/
def equivBoardProdTurn : SlidingPosition ≃ SlidingBoard × PicariaPlayer where
  toFun pos := (⟨pos.1.board, pos.2⟩, pos.1.turn)
  invFun p := ⟨⟨p.1.1, p.2⟩, p.1.2⟩
  left_inv _ := Subtype.ext (PicariaPosition.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) rfl
/-- Decidable equality on `SlidingPosition`. -/
@[instance_reducible] def instDecidableEq : DecidableEq SlidingPosition :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `SlidingPosition`. -/
@[instance_reducible] noncomputable def instFintype : Fintype SlidingPosition :=
  Fintype.ofEquiv _ equivBoardProdTurn.symm
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `SlidingPosition` acting on the board and preserving `turn`. -/
instance instMulAction : MulAction (DihedralGroup 4) SlidingPosition where
  smul g pos := ⟨g • pos.1, (PicariaPosition.isSlidingPhase_smul_iff g pos.1).mpr pos.2⟩
  one_smul pos := Subtype.ext (one_smul _ pos.1)
  mul_smul g₁ g₂ pos := Subtype.ext (mul_smul g₁ g₂ pos.1)
@[simp] theorem val_smul (g : DihedralGroup 4) (pos : SlidingPosition) :
    (g • pos).1 = g • pos.1 := rfl
end SlidingPosition

/-- There are `3360` unrestricted second-phase Picaria positions. -/
theorem card_slidingPosition : Fintype.card SlidingPosition = 3360 := by
  rw [Fintype.card_congr SlidingPosition.equivBoardProdTurn, Fintype.card_prod,
    card_slidingBoard, PicariaPlayer.card_picariaPlayer]

/-- There are `456` `DihedralGroup 4`-orbits of unrestricted second-phase Picaria positions. -/
theorem card_slidingPositionOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) SlidingPosition) = 456 := by
  rw [card_orbits_equiv_board_prod_turn SlidingPosition.equivBoardProdTurn (fun _ _ ↦ rfl),
    card_slidingBoardOrbits]

/-! ### Simultaneous Three-in-a-Row Exclusion (`3`, `225`, and `450`) -/
private def permFin3Enum : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 0 2
  | 3 => Equiv.swap 1 2 | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2 * Equiv.swap 1 2

private noncomputable def fin6EquivPermFin3 : Fin 6 ≃ Equiv.Perm (Fin 3) := by
  have hinj_pair : ∀ p : Fin 6 × Fin 6,
      (∀ x : Fin 3, permFin3Enum p.1 x = permFin3Enum p.2 x) → p.1 = p.2 := by decide
  exact Equiv.ofBijective permFin3Enum ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b hab ↦ hinj_pair (a, b) (fun x ↦ congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ x) hab),
     by rw [Fintype.card_perm, Fintype.card_fin]; decide⟩)

/-- Explicit `6`-element table of bijections `Fin 3 → Option PicariaPlayer`. -/
def permFin3Cell : Fin 6 → Fin 3 → Option PicariaPlayer
  | 0, 0 => none | 0, 1 => some .X | 0, 2 => some .O
  | 1, 0 => some .X | 1, 1 => none | 1, 2 => some .O
  | 2, 0 => some .O | 2, 1 => some .X | 2, 2 => none
  | 3, 0 => none | 3, 1 => some .O | 3, 2 => some .X
  | 4, 0 => some .X | 4, 1 => some .O | 4, 2 => none
  | 5, 0 => some .O | 5, 1 => none | 5, 2 => some .X

private lemma permFin3Cell_eq (i : Fin 6) (k : Fin 3) :
    permFin3Cell i k = optionPlayerEquivFin3.symm (permFin3Enum i k) := by
  revert i k; decide

/-- Explicit `36`-board enumeration of `SlidingBoard` fixed points under `DihedralGroup.sr 0`. -/
def srBoard₀ (uv : Fin 6 × Fin 6) : PicariaBoard where
  cell c := match c.2 with
    | 1 => permFin3Cell uv.1 c.1
    | _ => permFin3Cell uv.2 c.1

/-- Explicit `36`-board enumeration of `SlidingBoard` fixed points under `DihedralGroup.sr 1`. -/
def srBoard₁ (uv : Fin 6 × Fin 6) : PicariaBoard where
  cell
    | (0, 0) => permFin3Cell uv.1 0 | (1, 1) => permFin3Cell uv.1 1 | (2, 2) => permFin3Cell uv.1 2
    | (0, 1) => permFin3Cell uv.2 0 | (1, 0) => permFin3Cell uv.2 0
    | (0, 2) => permFin3Cell uv.2 1 | (2, 0) => permFin3Cell uv.2 1
    | (1, 2) => permFin3Cell uv.2 2 | (2, 1) => permFin3Cell uv.2 2

private noncomputable def srEquiv6₀ :
    Fin 6 × Fin 6 ≃ MulAction.fixedBy SlidingBoard (DihedralGroup.sr (0 : ZMod 4)) :=
  (fin6EquivPermFin3.prodCongr fin6EquivPermFin3).trans srFixedByEquiv₀

private noncomputable def srEquiv6₁ :
    Fin 6 × Fin 6 ≃ MulAction.fixedBy SlidingBoard (DihedralGroup.sr (1 : ZMod 4)) :=
  (fin6EquivPermFin3.prodCongr fin6EquivPermFin3).trans srFixedByEquiv₁

private lemma val_srEquiv6₀ (uv : Fin 6 × Fin 6) : (srEquiv6₀ uv).1.1 = srBoard₀ uv := by
  apply PicariaBoard.ext; funext c
  change srEvalCoord _ _ (srCellEquiv₀.symm c) = (srBoard₀ uv).cell c
  rcases c with ⟨r, col⟩; fin_cases r <;> fin_cases col <;>
    simp [srCellEquiv₀, srEvalCoord, srBoard₀, permFin3Cell_eq, fin6EquivPermFin3]

private lemma val_srEquiv6₁ (uv : Fin 6 × Fin 6) : (srEquiv6₁ uv).1.1 = srBoard₁ uv := by
  apply PicariaBoard.ext; funext c
  change srEvalCoord _ _ (srCellEquiv₁.symm c) = (srBoard₁ uv).cell c
  rcases c with ⟨r, col⟩; fin_cases r <;> fin_cases col <;>
    simp [srCellEquiv₁, srEvalCoord, srBoard₁, permFin3Cell_eq, fin6EquivPermFin3]

private lemma card_fixedBy_board_sr {g : DihedralGroup 4}
    (e6 : Fin 6 × Fin 6 ≃ MulAction.fixedBy SlidingBoard g)
    (sb : Fin 6 × Fin 6 → PicariaBoard) (hsb : ∀ uv, (e6 uv).1.1 = sb uv)
    {X : Type*} [Fintype X] [DecidableEq X] [MulAction (DihedralGroup 4) X]
    {P : SlidingBoard → Prop} (eX : X ≃ {b : SlidingBoard // P b})
    (heX : ∀ (h : DihedralGroup 4) x, (eX (h • x)).1 = h • (eX x).1)
    (Q : PicariaBoard → Bool) (hQ : ∀ b : SlidingBoard, Q b.1 = true ↔ P b) :
    Fintype.card (MulAction.fixedBy X g) =
      Fintype.card {uv : Fin 6 × Fin 6 // Q (sb uv) = true} := by
  have h1 : MulAction.fixedBy X g ≃ {s : MulAction.fixedBy SlidingBoard g // P s.1} :=
    { toFun := fun x ↦ ⟨⟨(eX x.1).1, by
        change g • (eX x.1).1 = (eX x.1).1
        rw [← heX, show g • x.1 = x.1 from x.2]⟩, (eX x.1).2⟩
      invFun := fun s ↦ ⟨eX.symm ⟨s.1.1, s.2⟩, eX.injective (Subtype.ext (by
        rw [heX, eX.apply_symm_apply]; exact s.1.2))⟩
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun s ↦ by
        apply Subtype.ext; apply Subtype.ext
        change (eX (eX.symm ⟨s.1.1, s.2⟩)).1 = s.1.1
        rw [eX.apply_symm_apply] }
  exact Fintype.card_congr (h1.trans (e6.subtypeEquiv
    (fun uv ↦ by rw [← hsb uv]; exact hQ (e6 uv).1)).symm)

private lemma card_fixedBy_pos_sr {g : DihedralGroup 4}
    (e6 : Fin 6 × Fin 6 ≃ MulAction.fixedBy SlidingBoard g)
    (sb : Fin 6 × Fin 6 → PicariaBoard) (hsb : ∀ uv, (e6 uv).1.1 = sb uv)
    {X : Type*} [Fintype X] [DecidableEq X] [MulAction (DihedralGroup 4) X]
    {P : SlidingBoard → PicariaPlayer → Prop}
    (eX : X ≃ {bp : SlidingBoard × PicariaPlayer // P bp.1 bp.2})
    (heX : ∀ (h : DihedralGroup 4) x, (eX (h • x)).1 = (h • (eX x).1.1, (eX x).1.2))
    (Q : PicariaBoard → PicariaPlayer → Bool)
    (hQ : ∀ (b : SlidingBoard) (p : PicariaPlayer), Q b.1 p = true ↔ P b p) :
    Fintype.card (MulAction.fixedBy X g) =
      Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer // Q (sb uvp.1) uvp.2 = true} := by
  have h1 : MulAction.fixedBy X g ≃
      {sp : MulAction.fixedBy SlidingBoard g × PicariaPlayer // P sp.1.1 sp.2} :=
    { toFun := fun x ↦ ⟨(⟨(eX x.1).1.1, by
          have hx := heX g x.1
          rw [show g • x.1 = x.1 from x.2] at hx
          exact (Prod.mk.inj hx).1.symm⟩, (eX x.1).1.2), (eX x.1).2⟩
      invFun := fun sp ↦ ⟨eX.symm ⟨(sp.1.1.1, sp.1.2), sp.2⟩, eX.injective (Subtype.ext (by
        rw [heX, eX.apply_symm_apply]; exact Prod.ext sp.1.1.2 rfl))⟩
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun sp ↦ Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1)
        (eX.apply_symm_apply ⟨(sp.1.1.1, sp.1.2), sp.2⟩)))
        (congrArg (fun z ↦ z.1.2) (eX.apply_symm_apply ⟨(sp.1.1.1, sp.1.2), sp.2⟩))) }
  let e6p := e6.prodCongr (Equiv.refl PicariaPlayer)
  exact Fintype.card_congr (h1.trans (e6p.subtypeEquiv
    (fun uvp ↦ by rw [← hsb uvp.1]; exact hQ (e6 uvp.1).1 uvp.2)).symm)

/-- Burnside orbit-counting identity for any `DihedralGroup 4`-action equivalent to a predicate
subtype of `SlidingBoard × PicariaPlayer`. -/
theorem burnside_slidingBoardTurnSubtype {X : Type*} [Fintype X] [DecidableEq X]
    [MulAction (DihedralGroup 4) X] {P : SlidingBoard → PicariaPlayer → Prop}
    {c : ℕ} (hcard : Fintype.card X = c)
    (eX : X ≃ {bp : SlidingBoard × PicariaPlayer // P bp.1 bp.2})
    (heX : ∀ (h : DihedralGroup 4) x, (eX (h • x)).1 = (h • (eX x).1.1, (eX x).1.2))
    (Q : PicariaBoard → PicariaPlayer → Bool)
    (hQ : ∀ (b : SlidingBoard) (p : PicariaPlayer), Q b.1 p = true ↔ P b p) :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) X) * 8 =
      c +
        2 * Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer //
          Q (srBoard₀ uvp.1) uvp.2 = true} +
        2 * Fintype.card {uvp : (Fin 6 × Fin 6) × PicariaPlayer //
          Q (srBoard₁ uvp.1) uvp.2 = true} := by
  have hr := fun i (hi : i ≠ 0) ↦
    card_fixedBy_slidingSubtype_r (X := X) (fun x ↦ (eX x).1.1)
      (fun g x ↦ congrArg Prod.fst (heX g x)) i hi
  have hsr0 := card_fixedBy_pos_sr srEquiv6₀ srBoard₀ val_srEquiv6₀ eX heX Q hQ
  have hsr1 := card_fixedBy_pos_sr srEquiv6₁ srBoard₁ val_srEquiv6₁ eX heX Q hQ
  have hburn := burnside_dihedralGroup4 X
  rw [card_fixedBy_one_eq_card, hcard, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
    card_fixedBy_sr_two_eq_sr_zero, card_fixedBy_sr_three_eq_sr_one, hsr0, hsr1] at hburn
  omega

/-- A `3`-cell set contains three-in-a-row iff it belongs to `winningLines`. -/
theorem hasThreeInARow_iff_mem_winningLines {S : Finset PicariaCell} (hcard : S.card = 3) :
    HasThreeInARow S ↔ S ∈ winningLines := by
  rw [hasThreeInARow_iff]
  refine ⟨fun ⟨L, hL, hLS⟩ ↦ ?_, fun hS ↦ ⟨S, hS, Finset.Subset.refl S⟩⟩
  exact Finset.eq_of_subset_of_card_le hLS (by rw [hcard, card_mem_winningLines hL]) ▸ hL

/-- On a `SlidingBoard`, player `p` has three-in-a-row iff `stoneSet p ∈ winningLines`. -/
theorem hasWin_slidingBoard_iff (b : SlidingBoard) (p : PicariaPlayer) :
    b.1.HasWin p ↔ b.1.stoneSet p ∈ winningLines := by
  rw [PicariaBoard.hasWin_iff, hasThreeInARow_iff_mem_winningLines]
  cases p <;> [exact b.2.1; exact b.2.2]

private def fin8Line : Fin 8 → Finset PicariaCell
  | 0 => rowLine 0 | 1 => rowLine 1 | 2 => rowLine 2
  | 3 => colLine 0 | 4 => colLine 1 | 5 => colLine 2
  | 6 => mainDiagLine | 7 => antiDiagLine

private lemma fin8Line_mem_winningLines (i : Fin 8) : fin8Line i ∈ winningLines := by
  revert i; decide

private noncomputable def fin8EquivWinningLines : Fin 8 ≃ winningLines := by
  have hinj : ∀ p : Fin 8 × Fin 8, fin8Line p.1 = fin8Line p.2 → p.1 = p.2 := by decide
  refine Equiv.ofBijective (fun i ↦ ⟨fin8Line i, fin8Line_mem_winningLines i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hinj (a, b) (congrArg Subtype.val h), by
        rw [Fintype.card_coe, card_winningLines, Fintype.card_fin]⟩)

/-- Second-phase boards in which `X` and `O` simultaneously hold three-in-a-row. -/
def DoubleWinSlidingBoard : Type := {b : SlidingBoard // b.1.HasWin .X ∧ b.1.HasWin .O}
/-- Second-phase boards in which `X` and `O` do not simultaneously hold three-in-a-row. -/
def NoDoubleWinSlidingBoard : Type := {b : SlidingBoard // ¬ (b.1.HasWin .X ∧ b.1.HasWin .O)}

/-- Canonical simultaneous three-in-a-row board with `X` in column `2` and `O` in column `1`. -/
def doubleWinBoard₁ : PicariaBoard := PicariaBoard.ofSets (colLine 2) (colLine 1)
/-- Canonical simultaneous three-in-a-row board with `X` in column `2` and `O` in column `0`. -/
def doubleWinBoard₂ : PicariaBoard := PicariaBoard.ofSets (colLine 2) (colLine 0)
/-- Canonical simultaneous three-in-a-row board with `X` in column `1` and `O` in column `2`. -/
def doubleWinBoard₃ : PicariaBoard := PicariaBoard.ofSets (colLine 1) (colLine 2)

namespace DoubleWinSlidingBoard
/-- Decidable equality on `DoubleWinSlidingBoard`. -/
@[instance_reducible] def instDecidableEq : DecidableEq DoubleWinSlidingBoard :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `DoubleWinSlidingBoard`. -/
@[instance_reducible] noncomputable def instFintype : Fintype DoubleWinSlidingBoard :=
  Subtype.fintype (fun b : SlidingBoard ↦ b.1.HasWin .X ∧ b.1.HasWin .O)
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `DoubleWinSlidingBoard`. -/
instance instMulAction : MulAction (DihedralGroup 4) DoubleWinSlidingBoard where
  smul g b := ⟨g • b.1, (PicariaBoard.hasWin_smul_iff g b.1.1 .X).mpr b.2.1,
    (PicariaBoard.hasWin_smul_iff g b.1.1 .O).mpr b.2.2⟩
  one_smul b := Subtype.ext (one_smul _ b.1)
  mul_smul g₁ g₂ b := Subtype.ext (mul_smul g₁ g₂ b.1)
end DoubleWinSlidingBoard

namespace NoDoubleWinSlidingBoard
/-- Decidable equality on `NoDoubleWinSlidingBoard`. -/
@[instance_reducible] def instDecidableEq : DecidableEq NoDoubleWinSlidingBoard :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `NoDoubleWinSlidingBoard`. -/
@[instance_reducible] noncomputable def instFintype : Fintype NoDoubleWinSlidingBoard :=
  Subtype.fintype (fun b : SlidingBoard ↦ ¬ (b.1.HasWin .X ∧ b.1.HasWin .O))
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `NoDoubleWinSlidingBoard`. -/
instance instMulAction : MulAction (DihedralGroup 4) NoDoubleWinSlidingBoard where
  smul g b := ⟨g • b.1, fun ⟨hX, hO⟩ ↦ b.2
    ⟨(PicariaBoard.hasWin_smul_iff g b.1.1 .X).mp hX,
     (PicariaBoard.hasWin_smul_iff g b.1.1 .O).mp hO⟩⟩
  one_smul b := Subtype.ext (one_smul _ b.1)
  mul_smul g₁ g₂ b := Subtype.ext (mul_smul g₁ g₂ b.1)
end NoDoubleWinSlidingBoard

private noncomputable def doubleWinEquivFin8Pair :
    {ij : Fin 8 × Fin 8 // Disjoint (fin8Line ij.1) (fin8Line ij.2)} ≃ DoubleWinSlidingBoard where
  toFun ij :=
    let sb : SlidingBoard := ⟨PicariaBoard.ofSets (fin8Line ij.1.1) (fin8Line ij.1.2),
      by rw [stoneCount_eq_card_stoneSet, PicariaBoard.stoneSet_ofSets_X]
         exact card_mem_winningLines (fin8Line_mem_winningLines ij.1.1),
      by rw [stoneCount_eq_card_stoneSet, PicariaBoard.stoneSet_ofSets_O ij.2]
         exact card_mem_winningLines (fin8Line_mem_winningLines ij.1.2)⟩
    ⟨sb, (hasWin_slidingBoard_iff sb .X).mpr (by
        change (PicariaBoard.ofSets _ _).stoneSet .X ∈ winningLines
        rw [PicariaBoard.stoneSet_ofSets_X]; exact fin8Line_mem_winningLines ij.1.1),
      (hasWin_slidingBoard_iff sb .O).mpr (by
        change (PicariaBoard.ofSets _ _).stoneSet .O ∈ winningLines
        rw [PicariaBoard.stoneSet_ofSets_O ij.2]; exact fin8Line_mem_winningLines ij.1.2)⟩
  invFun b :=
    let i := fin8EquivWinningLines.symm
      ⟨b.1.1.stoneSet .X, (hasWin_slidingBoard_iff b.1 .X).mp b.2.1⟩
    let j := fin8EquivWinningLines.symm
      ⟨b.1.1.stoneSet .O, (hasWin_slidingBoard_iff b.1 .O).mp b.2.2⟩
    have hi : fin8Line i = b.1.1.stoneSet .X :=
      congrArg Subtype.val (fin8EquivWinningLines.apply_symm_apply
        ⟨b.1.1.stoneSet .X, (hasWin_slidingBoard_iff b.1 .X).mp b.2.1⟩)
    have hj : fin8Line j = b.1.1.stoneSet .O :=
      congrArg Subtype.val (fin8EquivWinningLines.apply_symm_apply
        ⟨b.1.1.stoneSet .O, (hasWin_slidingBoard_iff b.1 .O).mp b.2.2⟩)
    ⟨(i, j), by rw [hi, hj]; exact b.1.1.disjoint_stoneSet⟩
  left_inv ij := by
    apply Subtype.ext; apply Prod.ext
    · exact fin8EquivWinningLines.symm_apply_eq.mpr
        (Subtype.ext (PicariaBoard.stoneSet_ofSets_X _ _))
    · exact fin8EquivWinningLines.symm_apply_eq.mpr
        (Subtype.ext (PicariaBoard.stoneSet_ofSets_O ij.2))
  right_inv b := Subtype.ext (Subtype.ext (by
    have hi : fin8Line (fin8EquivWinningLines.symm
        ⟨b.1.1.stoneSet .X, (hasWin_slidingBoard_iff b.1 .X).mp b.2.1⟩) = b.1.1.stoneSet .X :=
      congrArg Subtype.val (fin8EquivWinningLines.apply_symm_apply _)
    have hj : fin8Line (fin8EquivWinningLines.symm
        ⟨b.1.1.stoneSet .O, (hasWin_slidingBoard_iff b.1 .O).mp b.2.2⟩) = b.1.1.stoneSet .O :=
      congrArg Subtype.val (fin8EquivWinningLines.apply_symm_apply _)
    change PicariaBoard.ofSets _ _ = b.1.1
    rw [hi, hj, PicariaBoard.ofSets_stoneSet]))

/-- Every simultaneous three-in-a-row second-phase board lies in the `DihedralGroup 4`-orbit of
`doubleWinBoard₁`, `doubleWinBoard₂`, or `doubleWinBoard₃`. -/
theorem exists_smul_doubleWinBoard (b : DoubleWinSlidingBoard) :
    (∃ g : DihedralGroup 4, g • doubleWinBoard₁ = b.1.1) ∨
      (∃ g : DihedralGroup 4, g • doubleWinBoard₂ = b.1.1) ∨
      (∃ g : DihedralGroup 4, g • doubleWinBoard₃ = b.1.1) := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := doubleWinEquivFin8Pair.surjective b
  have hcls : ∀ p : Fin 8 × Fin 8, Disjoint (fin8Line p.1) (fin8Line p.2) →
      (∃ g : DihedralGroup 4, (colLine 2).image (g • ·) = fin8Line p.1 ∧
          (colLine 1).image (g • ·) = fin8Line p.2) ∨
        (∃ g : DihedralGroup 4, (colLine 2).image (g • ·) = fin8Line p.1 ∧
          (colLine 0).image (g • ·) = fin8Line p.2) ∨
        (∃ g : DihedralGroup 4, (colLine 1).image (g • ·) = fin8Line p.1 ∧
          (colLine 2).image (g • ·) = fin8Line p.2) := by decide
  rcases hcls (i, j) hij with ⟨g, h1, h2⟩ | ⟨g, h1, h2⟩ | ⟨g, h1, h2⟩
  · exact Or.inl ⟨g, by change g • PicariaBoard.ofSets _ _ = PicariaBoard.ofSets _ _
                        rw [PicariaBoard.ofSets_smul, h1, h2]⟩
  · exact Or.inr (Or.inl ⟨g, by change g • PicariaBoard.ofSets _ _ = PicariaBoard.ofSets _ _
                                rw [PicariaBoard.ofSets_smul, h1, h2]⟩)
  · exact Or.inr (Or.inr ⟨g, by change g • PicariaBoard.ofSets _ _ = PicariaBoard.ofSets _ _
                                rw [PicariaBoard.ofSets_smul, h1, h2]⟩)

/-- There are `12` simultaneous three-in-a-row second-phase boards (`6` horizontal + `6`
vertical). -/
theorem card_doubleWinSlidingBoard : Fintype.card DoubleWinSlidingBoard = 12 := by
  rw [← Fintype.card_congr doubleWinEquivFin8Pair]; decide

/-- There are `3` `DihedralGroup 4`-orbits of simultaneous three-in-a-row second-phase boards. -/
theorem card_doubleWinSlidingBoardOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) DoubleWinSlidingBoard) = 3 := by
  have hr := fun i (hi : i ≠ 0) ↦
    card_fixedBy_slidingSubtype_r (X := DoubleWinSlidingBoard) Subtype.val (fun _ _ ↦ rfl) i hi
  have hQ : ∀ b : SlidingBoard,
      (fastHasWin b.1 .X && fastHasWin b.1 .O) = true ↔ b.1.HasWin .X ∧ b.1.HasWin .O :=
    fun b ↦ by rw [Bool.and_eq_true, fastHasWin_iff, fastHasWin_iff]
  have hsr0 := card_fixedBy_board_sr srEquiv6₀ srBoard₀ val_srEquiv6₀ (X := DoubleWinSlidingBoard)
    (Equiv.refl _) (fun _ _ ↦ rfl) (fun b ↦ fastHasWin b .X && fastHasWin b .O) hQ
  have hsr1 := card_fixedBy_board_sr srEquiv6₁ srBoard₁ val_srEquiv6₁ (X := DoubleWinSlidingBoard)
    (Equiv.refl _) (fun _ _ ↦ rfl) (fun b ↦ fastHasWin b .X && fastHasWin b .O) hQ
  have hc0 : Fintype.card {uv : Fin 6 × Fin 6 //
      (fastHasWin (srBoard₀ uv) .X && fastHasWin (srBoard₀ uv) .O) = true} = 6 := by decide
  have hc1 : Fintype.card {uv : Fin 6 × Fin 6 //
      (fastHasWin (srBoard₁ uv) .X && fastHasWin (srBoard₁ uv) .O) = true} = 0 := by decide
  have hburn := burnside_dihedralGroup4 DoubleWinSlidingBoard
  rw [card_fixedBy_one_eq_card, card_doubleWinSlidingBoard, hr 1 (by decide), hr 2 (by decide),
    hr 3 (by decide), card_fixedBy_sr_two_eq_sr_zero, card_fixedBy_sr_three_eq_sr_one,
    hsr0, hsr1, hc0, hc1] at hburn; omega

/-- There are `1668` second-phase boards without simultaneous three-in-a-row. -/
theorem card_noDoubleWinSlidingBoard : Fintype.card NoDoubleWinSlidingBoard = 1668 := by
  have h := Fintype.card_congr
    (Equiv.sumCompl (fun b : SlidingBoard ↦ b.1.HasWin .X ∧ b.1.HasWin .O))
  rw [Fintype.card_sum, card_slidingBoard] at h
  have h1 : Fintype.card {b : SlidingBoard // b.1.HasWin .X ∧ b.1.HasWin .O} = 12 :=
    (Fintype.card_congr (Equiv.refl _)).trans card_doubleWinSlidingBoard
  have h2 : Fintype.card {b : SlidingBoard // ¬ (b.1.HasWin .X ∧ b.1.HasWin .O)} =
      Fintype.card NoDoubleWinSlidingBoard := Fintype.card_congr (Equiv.refl _)
  omega

/-- Excluding the `3` simultaneous three-in-a-row board orbits leaves `225` second-phase board
orbits. -/
theorem card_noDoubleWinSlidingBoardOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) NoDoubleWinSlidingBoard) = 225 := by
  have hr := fun i (hi : i ≠ 0) ↦
    card_fixedBy_slidingSubtype_r (X := NoDoubleWinSlidingBoard) Subtype.val (fun _ _ ↦ rfl) i hi
  have hQ : ∀ b : SlidingBoard,
      (!(fastHasWin b.1 .X && fastHasWin b.1 .O)) = true ↔ ¬ (b.1.HasWin .X ∧ b.1.HasWin .O) :=
    fun b ↦ by rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, fastHasWin_iff,
      fastHasWin_iff]
  have hsr0 := card_fixedBy_board_sr srEquiv6₀ srBoard₀ val_srEquiv6₀
    (X := NoDoubleWinSlidingBoard) (Equiv.refl _) (fun _ _ ↦ rfl)
    (fun b ↦ !(fastHasWin b .X && fastHasWin b .O)) hQ
  have hsr1 := card_fixedBy_board_sr srEquiv6₁ srBoard₁ val_srEquiv6₁
    (X := NoDoubleWinSlidingBoard) (Equiv.refl _) (fun _ _ ↦ rfl)
    (fun b ↦ !(fastHasWin b .X && fastHasWin b .O)) hQ
  have hc0 : Fintype.card {uv : Fin 6 × Fin 6 //
      (!(fastHasWin (srBoard₀ uv) .X && fastHasWin (srBoard₀ uv) .O)) = true} = 30 := by decide
  have hc1 : Fintype.card {uv : Fin 6 × Fin 6 //
      (!(fastHasWin (srBoard₁ uv) .X && fastHasWin (srBoard₁ uv) .O)) = true} = 36 := by decide
  have hburn := burnside_dihedralGroup4 NoDoubleWinSlidingBoard
  rw [card_fixedBy_one_eq_card, card_noDoubleWinSlidingBoard, hr 1 (by decide), hr 2 (by decide),
    hr 3 (by decide), card_fixedBy_sr_two_eq_sr_zero, card_fixedBy_sr_three_eq_sr_one,
    hsr0, hsr1, hc0, hc1] at hburn; omega

/-- Second-phase Picaria positions in which `X` and `O` do not simultaneously hold
three-in-a-row. -/
def NoDoubleWinSlidingPosition : Type :=
  {pos : PicariaPosition // pos.IsSlidingPhase ∧ ¬ (pos.board.HasWin .X ∧ pos.board.HasWin .O)}

namespace NoDoubleWinSlidingPosition
/-- Equivalence between `NoDoubleWinSlidingPosition` and
`NoDoubleWinSlidingBoard × PicariaPlayer`. -/
def equivBoardProdTurn : NoDoubleWinSlidingPosition ≃ NoDoubleWinSlidingBoard × PicariaPlayer where
  toFun pos := (⟨⟨pos.1.board, pos.2.1⟩, pos.2.2⟩, pos.1.turn)
  invFun p := ⟨⟨p.1.1.1, p.2⟩, p.1.1.2, p.1.2⟩
  left_inv _ := Subtype.ext (PicariaPosition.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext (Subtype.ext rfl)) rfl
/-- Decidable equality on `NoDoubleWinSlidingPosition`. -/
@[instance_reducible] def instDecidableEq : DecidableEq NoDoubleWinSlidingPosition :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
attribute [instance] instDecidableEq
/-- Finite type instance on `NoDoubleWinSlidingPosition`. -/
@[instance_reducible] noncomputable def instFintype : Fintype NoDoubleWinSlidingPosition :=
  Fintype.ofEquiv _ equivBoardProdTurn.symm
attribute [instance] instFintype
/-- Action of `DihedralGroup 4` on `NoDoubleWinSlidingPosition`. -/
instance instMulAction : MulAction (DihedralGroup 4) NoDoubleWinSlidingPosition where
  smul g pos := ⟨g • pos.1, (PicariaPosition.isSlidingPhase_smul_iff g pos.1).mpr pos.2.1,
    fun ⟨hX, hO⟩ ↦ pos.2.2 ⟨(PicariaBoard.hasWin_smul_iff g pos.1.board .X).mp hX,
      (PicariaBoard.hasWin_smul_iff g pos.1.board .O).mp hO⟩⟩
  one_smul pos := Subtype.ext (one_smul _ pos.1)
  mul_smul g₁ g₂ pos := Subtype.ext (mul_smul g₁ g₂ pos.1)
end NoDoubleWinSlidingPosition

/-- There are `3336` second-phase positions without simultaneous three-in-a-row. -/
theorem card_noDoubleWinSlidingPosition : Fintype.card NoDoubleWinSlidingPosition = 3336 := by
  rw [Fintype.card_congr NoDoubleWinSlidingPosition.equivBoardProdTurn, Fintype.card_prod,
    card_noDoubleWinSlidingBoard, PicariaPlayer.card_picariaPlayer]

/-- Excluding the `3` simultaneous three-in-a-row board orbits across both players' turns gives
`450` `(board, turn)` orbits. -/
theorem card_noDoubleWinSlidingPositionOrbits :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 4) NoDoubleWinSlidingPosition) =
      450 := by
  rw [card_orbits_equiv_board_prod_turn NoDoubleWinSlidingPosition.equivBoardProdTurn
    (fun _ _ ↦ rfl), card_noDoubleWinSlidingBoardOrbits]

end Papers.arxiv_1607_04236
