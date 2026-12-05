module

public import Papers.arxiv_1603_03138.Defs
public import TauCeti.GroupTheory.Perm.Coxeter
import Mathlib.Logic.Equiv.Fintype

/-!
# Motivating Examples in the Symmetric Group

This module formalizes Section 1 (motivating examples in the symmetric group $S_n$ realized as
the type-$A_{n-1}$ Coxeter system `TauCeti.permCoxeterSystem n`) of Alexander Postnikov and
Darij Grinberg, *Proof of a conjecture of Bergeron, Ceballos and Labbé* (`arXiv:1603.03138v6`,
`bcl.tex`, dated October 25, 2017 with corrections June 13, 2026; published in *New York Journal of
Mathematics*, Vol. 23 (2017), pp. 1581–1610):

1. The $S_4$ example $\pi = (3, 1, 4, 2)$, its reduced expressions `(s_2, s_1, s_3)` and
   `(s_2, s_3, s_1)` (0-indexed as `[1, 0, 2]` and `[1, 2, 0]`), and the mutual commutation braid
   moves between them.
2. The $S_5$ 8-cycle example $w = (3, 2, 1, 5, 4)$, its 8 distinct reduced expressions arranged in
   a directed 8-cycle of elementary braid moves, the exact clockwise arc multiplicities stated in
   Section 1 of `bcl.tex` (`s5ExampleClockwiseMove_counts`) as well as the reverse counterclockwise
   orientation (`s5ExampleCycleMove_counts`), and the evenness of both adjacent (`m = 3`, count
   `2`) and distant (`m = 2`, count `6`) move classes.
3. The classification of simultaneous conjugacy classes of ordered pairs of distinct simple
   reflections in $S_n$: two distinct pairs `(s_i, s_j)` and `(s_{i'}, s_{j'})` are simultaneously
   conjugate in $S_n$ if and only if they have the same Coxeter matrix entry
   `CoxeterMatrix.A (n - 1) i j = CoxeterMatrix.A (n - 1) i' j'`. In particular, every pair is
   simultaneously conjugate to its reversal, and for $n \ge 4$ there are exactly two simultaneous
   conjugacy classes.

## Main results

* `Papers.arxiv_1603_03138.permS4Example`, `Papers.arxiv_1603_03138.length_permS4Example`,
  `Papers.arxiv_1603_03138.isReduced_s4Example_left`,
  `Papers.arxiv_1603_03138.isReduced_s4Example_right`,
  `Papers.arxiv_1603_03138.isBraidMoveAt_s4Example_right_to_left`,
  `Papers.arxiv_1603_03138.isBraidMoveAt_s4Example_left_to_right`.
* `Papers.arxiv_1603_03138.permS5Example`, `Papers.arxiv_1603_03138.s5ExampleCycleWord`,
  `Papers.arxiv_1603_03138.s5ExampleCycleWord_injective`,
  `Papers.arxiv_1603_03138.isBraidMoveAt_s5ExampleClockwise`,
  `Papers.arxiv_1603_03138.s5ExampleClockwiseMove_counts`,
  `Papers.arxiv_1603_03138.s5ExampleClockwiseMove_card_adjacent`,
  `Papers.arxiv_1603_03138.s5ExampleClockwiseMove_card_distant`,
  `Papers.arxiv_1603_03138.isBraidMoveAt_s5ExampleCycle`,
  `Papers.arxiv_1603_03138.s5ExampleCycleMove_counts`.
* `Papers.arxiv_1603_03138.permCoxeterSystem_simConj_iff`,
  `Papers.arxiv_1603_03138.permCoxeterSystem_simConj_swap`,
  `Papers.arxiv_1603_03138.permCoxeterSystem_two_classes`,
  `Papers.arxiv_1603_03138.permSimConjSetoid`,
  `Papers.arxiv_1603_03138.card_quotient_permSimConjSetoid`.
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem

/-! ### The $S_4$ motivating example -/

/-- The permutation `(3, 1, 4, 2)` in $S_4$ (0-indexed: `0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`). -/
def permS4Example : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | 3 => 1
  invFun
    | 0 => 1
    | 1 => 3
    | 2 => 0
    | 3 => 2
  left_inv := by decide
  right_inv := by decide

@[simp]
theorem permS4Example_zero : permS4Example 0 = 2 := by decide

@[simp]
theorem permS4Example_one : permS4Example 1 = 0 := by decide

@[simp]
theorem permS4Example_two : permS4Example 2 = 3 := by decide

@[simp]
theorem permS4Example_three : permS4Example 3 = 1 := by decide

/-- The permutation `permS4Example` has Coxeter length `3` in $S_4$. -/
theorem length_permS4Example : (TauCeti.permCoxeterSystem 4).length permS4Example = 3 := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  decide

/-- The word `[1, 0, 2]` (representing `(s_2, s_1, s_3)`) spells `permS4Example` in $S_4$. -/
theorem wordProd_s4Example_left :
    (TauCeti.permCoxeterSystem 4).wordProd [1, 0, 2] = permS4Example := by
  rw [TauCeti.permCoxeterSystem_wordProd]
  ext x
  fin_cases x <;>
    simp [TauCeti.BraidGroup.val_transposition_apply]

/-- The word `[1, 2, 0]` (representing `(s_2, s_3, s_1)`) spells `permS4Example` in $S_4$. -/
theorem wordProd_s4Example_right :
    (TauCeti.permCoxeterSystem 4).wordProd [1, 2, 0] = permS4Example := by
  rw [TauCeti.permCoxeterSystem_wordProd]
  ext x
  fin_cases x <;>
    simp [TauCeti.BraidGroup.val_transposition_apply]

/-- The word `[1, 0, 2]` is reduced in `TauCeti.permCoxeterSystem 4`. -/
theorem isReduced_s4Example_left :
    (TauCeti.permCoxeterSystem 4).IsReduced [1, 0, 2] := by
  rw [CoxeterSystem.IsReduced, wordProd_s4Example_left, length_permS4Example]
  rfl

/-- The word `[1, 2, 0]` is reduced in `TauCeti.permCoxeterSystem 4`. -/
theorem isReduced_s4Example_right :
    (TauCeti.permCoxeterSystem 4).IsReduced [1, 2, 0] := by
  rw [CoxeterSystem.IsReduced, wordProd_s4Example_right, length_permS4Example]
  rfl

/-- Helper constructing a commutation braid move of length `2` in `CoxeterMatrix.A m`. -/
private lemma isBraidMoveAt_of_A_eq_two {m : ℕ} {i j : Fin m} {pre suf u v : List (Fin m)}
    (hij : i ≠ j) (hM : CoxeterMatrix.A m i j = 2)
    (hu : u = pre ++ [i, j] ++ suf) (hv : v = pre ++ [j, i] ++ suf) :
    IsBraidMoveAt (CoxeterMatrix.A m) i j u v := by
  have hM' : CoxeterMatrix.A m j i = 2 := ((CoxeterMatrix.A m).symmetric j i).trans hM
  rw [isBraidMoveAt_iff]
  refine ⟨pre, suf, hij, by omega, ?_, ?_⟩
  · simpa [leftBraidWord_def, hM] using hu
  · simpa [leftBraidWord_def, hM'] using hv

/-- Helper constructing an elementary adjacent braid move of length `3` in `CoxeterMatrix.A m`. -/
private lemma isBraidMoveAt_of_A_eq_three {m : ℕ} {i j : Fin m} {pre suf u v : List (Fin m)}
    (hij : i ≠ j) (hM : CoxeterMatrix.A m i j = 3)
    (hu : u = pre ++ [i, j, i] ++ suf) (hv : v = pre ++ [j, i, j] ++ suf) :
    IsBraidMoveAt (CoxeterMatrix.A m) i j u v := by
  have hM' : CoxeterMatrix.A m j i = 3 := ((CoxeterMatrix.A m).symmetric j i).trans hM
  rw [isBraidMoveAt_iff]
  refine ⟨pre, suf, hij, by omega, ?_, ?_⟩
  · simpa [leftBraidWord_def, hM] using hu
  · simpa [leftBraidWord_def, hM'] using hv

/-- The reduced expression `[1, 0, 2]` is obtained from `[1, 2, 0]` by a `(2, 0)`-braid move
(an `(s_3, s_1)`-braid move in 1-indexed notation). -/
theorem isBraidMoveAt_s4Example_right_to_left :
    IsBraidMoveAt (CoxeterMatrix.A 3) 2 0 [1, 2, 0] [1, 0, 2] :=
  isBraidMoveAt_of_A_eq_two (pre := [1]) (suf := []) (by decide)
    (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl

/-- The reduced expression `[1, 2, 0]` is obtained from `[1, 0, 2]` by a `(0, 2)`-braid move
(an `(s_1, s_3)`-braid move in 1-indexed notation). -/
theorem isBraidMoveAt_s4Example_left_to_right :
    IsBraidMoveAt (CoxeterMatrix.A 3) 0 2 [1, 0, 2] [1, 2, 0] :=
  isBraidMoveAt_s4Example_right_to_left.symm

/-! ### The $S_5$ 8-cycle motivating example -/

/-- The permutation `(3, 2, 1, 5, 4)` in $S_5$ (0-indexed: `0 ↦ 2, 1 ↦ 1, 2 ↦ 0, 3 ↦ 4, 4 ↦ 3`). -/
def permS5Example : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 4
    | 4 => 3
  invFun
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 4
    | 4 => 3
  left_inv := by decide
  right_inv := by decide

@[simp]
theorem permS5Example_zero : permS5Example 0 = 2 := by decide

@[simp]
theorem permS5Example_one : permS5Example 1 = 1 := by decide

@[simp]
theorem permS5Example_two : permS5Example 2 = 0 := by decide

@[simp]
theorem permS5Example_three : permS5Example 3 = 4 := by decide

@[simp]
theorem permS5Example_four : permS5Example 4 = 3 := by decide

/-- The permutation `permS5Example` has Coxeter length `4` in $S_5$. -/
theorem length_permS5Example : (TauCeti.permCoxeterSystem 5).length permS5Example = 4 := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  decide

/-- The 8 reduced expressions for `permS5Example` in $S_5$, ordered counterclockwise around the
8-cycle starting from `[1, 3, 0, 1]` (representing `(s_2, s_4, s_1, s_2)`). -/
def s5ExampleCycleWord : Fin 8 → List (Fin 4)
  | 0 => [1, 3, 0, 1]
  | 1 => [3, 1, 0, 1]
  | 2 => [3, 0, 1, 0]
  | 3 => [0, 3, 1, 0]
  | 4 => [0, 1, 3, 0]
  | 5 => [0, 1, 0, 3]
  | 6 => [1, 0, 1, 3]
  | 7 => [1, 0, 3, 1]

@[simp] theorem s5ExampleCycleWord_zero : s5ExampleCycleWord 0 = [1, 3, 0, 1] := by decide
@[simp] theorem s5ExampleCycleWord_one : s5ExampleCycleWord 1 = [3, 1, 0, 1] := by decide
@[simp] theorem s5ExampleCycleWord_two : s5ExampleCycleWord 2 = [3, 0, 1, 0] := by decide
@[simp] theorem s5ExampleCycleWord_three : s5ExampleCycleWord 3 = [0, 3, 1, 0] := by decide
@[simp] theorem s5ExampleCycleWord_four : s5ExampleCycleWord 4 = [0, 1, 3, 0] := by decide
@[simp] theorem s5ExampleCycleWord_five : s5ExampleCycleWord 5 = [0, 1, 0, 3] := by decide
@[simp] theorem s5ExampleCycleWord_six : s5ExampleCycleWord 6 = [1, 0, 1, 3] := by decide
@[simp] theorem s5ExampleCycleWord_seven : s5ExampleCycleWord 7 = [1, 0, 3, 1] := by decide

/-- The 8 braid-move labels `(i, j)` along the counterclockwise 8-cycle
`s5ExampleCycleWord k → s5ExampleCycleWord (k + 1)`. -/
def s5ExampleCycleMove : Fin 8 → Fin 4 × Fin 4
  | 0 => (1, 3)
  | 1 => (1, 0)
  | 2 => (3, 0)
  | 3 => (3, 1)
  | 4 => (3, 0)
  | 5 => (0, 1)
  | 6 => (1, 3)
  | 7 => (0, 3)

@[simp] theorem s5ExampleCycleMove_zero : s5ExampleCycleMove 0 = (1, 3) := by decide
@[simp] theorem s5ExampleCycleMove_one : s5ExampleCycleMove 1 = (1, 0) := by decide
@[simp] theorem s5ExampleCycleMove_two : s5ExampleCycleMove 2 = (3, 0) := by decide
@[simp] theorem s5ExampleCycleMove_three : s5ExampleCycleMove 3 = (3, 1) := by decide
@[simp] theorem s5ExampleCycleMove_four : s5ExampleCycleMove 4 = (3, 0) := by decide
@[simp] theorem s5ExampleCycleMove_five : s5ExampleCycleMove 5 = (0, 1) := by decide
@[simp] theorem s5ExampleCycleMove_six : s5ExampleCycleMove 6 = (1, 3) := by decide
@[simp] theorem s5ExampleCycleMove_seven : s5ExampleCycleMove 7 = (0, 3) := by decide

/-- The 8 braid-move labels `(j, i)` along the reversed (clockwise) 8-cycle
`s5ExampleCycleWord (k + 1) → s5ExampleCycleWord k`. -/
@[expose] def s5ExampleClockwiseMove (k : Fin 8) : Fin 4 × Fin 4 :=
  (s5ExampleCycleMove k).swap

theorem s5ExampleClockwiseMove_def (k : Fin 8) :
    s5ExampleClockwiseMove k = (s5ExampleCycleMove k).swap :=
  rfl

@[simp]
theorem s5ExampleClockwiseMove_fst (k : Fin 8) :
    (s5ExampleClockwiseMove k).1 = (s5ExampleCycleMove k).2 :=
  rfl

@[simp]
theorem s5ExampleClockwiseMove_snd (k : Fin 8) :
    (s5ExampleClockwiseMove k).2 = (s5ExampleCycleMove k).1 :=
  rfl

/-- The 8 reduced expressions in the $S_5$ cycle are pairwise distinct. -/
theorem s5ExampleCycleWord_injective : Function.Injective s5ExampleCycleWord := by
  decide

/-- Every step `k → k + 1` along the counterclockwise $S_5$ 8-cycle is an elementary braid move
labelled by `s5ExampleCycleMove k`. -/
theorem isBraidMoveAt_s5ExampleCycle (k : Fin 8) :
    IsBraidMoveAt (CoxeterMatrix.A 4) (s5ExampleCycleMove k).1 (s5ExampleCycleMove k).2
      (s5ExampleCycleWord k) (s5ExampleCycleWord (k + 1)) := by
  fin_cases k
  · exact isBraidMoveAt_of_A_eq_two (pre := []) (suf := [0, 1]) (by decide)
      (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_three (pre := [3]) (suf := []) (by decide)
      (TauCeti.coxeterMatrixA_eq_three (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_two (pre := []) (suf := [1, 0]) (by decide)
      (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_two (pre := [0]) (suf := [0]) (by decide)
      (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_two (pre := [0, 1]) (suf := []) (by decide)
      (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_three (pre := []) (suf := [3]) (by decide)
      (TauCeti.coxeterMatrixA_eq_three (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_two (pre := [1, 0]) (suf := []) (by decide)
      (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl
  · exact isBraidMoveAt_of_A_eq_two (pre := [1]) (suf := [1]) (by decide)
      (TauCeti.coxeterMatrixA_eq_two (by decide)) rfl rfl

/-- Every reversed step `k + 1 → k` along the clockwise $S_5$ 8-cycle is an elementary braid move
labelled by `s5ExampleClockwiseMove k`. -/
theorem isBraidMoveAt_s5ExampleClockwise (k : Fin 8) :
    IsBraidMoveAt (CoxeterMatrix.A 4) (s5ExampleClockwiseMove k).1 (s5ExampleClockwiseMove k).2
      (s5ExampleCycleWord (k + 1)) (s5ExampleCycleWord k) :=
  (isBraidMoveAt_s5ExampleCycle k).symm

/-- Each of the 8 words in the $S_5$ cycle spells `permS5Example`. -/
theorem wordProd_s5ExampleCycleWord (k : Fin 8) :
    (TauCeti.permCoxeterSystem 5).wordProd (s5ExampleCycleWord k) = permS5Example := by
  have h0 : (TauCeti.permCoxeterSystem 5).wordProd (s5ExampleCycleWord 0) = permS5Example := by
    rw [s5ExampleCycleWord_zero, TauCeti.permCoxeterSystem_wordProd]
    ext x
    fin_cases x <;>
      simp [TauCeti.BraidGroup.val_transposition_apply]
  have hstep : ∀ j : Fin 8,
      (TauCeti.permCoxeterSystem 5).wordProd (s5ExampleCycleWord (j + 1)) =
        (TauCeti.permCoxeterSystem 5).wordProd (s5ExampleCycleWord j) := fun j ↦
    ((isBraidMoveAt_s5ExampleCycle j).isBraidMove.wordProd_eq
      (TauCeti.permCoxeterSystem 5)).symm
  fin_cases k
  · exact h0
  · exact (hstep 0).trans h0
  · exact (hstep 1).trans ((hstep 0).trans h0)
  · exact (hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0))
  · exact (hstep 3).trans ((hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0)))
  · exact (hstep 4).trans ((hstep 3).trans ((hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0))))
  · exact (hstep 5).trans ((hstep 4).trans
      ((hstep 3).trans ((hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0)))))
  · exact (hstep 6).trans ((hstep 5).trans ((hstep 4).trans
      ((hstep 3).trans ((hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0))))))

/-- Each of the 8 words in the $S_5$ cycle is reduced in `TauCeti.permCoxeterSystem 5`. -/
theorem isReduced_s5ExampleCycleWord (k : Fin 8) :
    (TauCeti.permCoxeterSystem 5).IsReduced (s5ExampleCycleWord k) := by
  rw [CoxeterSystem.IsReduced, wordProd_s5ExampleCycleWord, length_permS5Example]
  fin_cases k <;> rfl

/-- Exact arc multiplicities along the counterclockwise $S_5$ 8-cycle:
`(0, 1)` once, `(1, 0)` once, `(0, 3)` once, `(3, 0)` twice, `(1, 3)` twice, `(3, 1)` once. -/
theorem s5ExampleCycleMove_counts :
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleCycleMove k = (0, 1)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleCycleMove k = (1, 0)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleCycleMove k = (0, 3)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleCycleMove k = (3, 0)).card = 2 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleCycleMove k = (1, 3)).card = 2 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleCycleMove k = (3, 1)).card = 1 := by
  decide

/-- Exact arc multiplicities along the clockwise $S_5$ 8-cycle (Section 1):
`(0, 1)` once, `(1, 0)` once, `(0, 3)` twice, `(3, 0)` once, `(1, 3)` once, `(3, 1)` twice. -/
theorem s5ExampleClockwiseMove_counts :
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleClockwiseMove k = (0, 1)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleClockwiseMove k = (1, 0)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleClockwiseMove k = (0, 3)).card = 2 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleClockwiseMove k = (3, 0)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleClockwiseMove k = (1, 3)).card = 1 ∧
    (Finset.univ.filter fun k : Fin 8 ↦ s5ExampleClockwiseMove k = (3, 1)).card = 2 := by
  decide

/-- The counterclockwise $S_5$ 8-cycle uses `2` adjacent braid moves (`m = 3`). -/
theorem s5ExampleCycleMove_card_adjacent :
    (Finset.univ.filter fun k : Fin 8 ↦
      CoxeterMatrix.A 4 (s5ExampleCycleMove k).1 (s5ExampleCycleMove k).2 = 3).card = 2 := by
  decide

/-- The counterclockwise $S_5$ 8-cycle uses `6` distant commutation moves (`m = 2`). -/
theorem s5ExampleCycleMove_card_distant :
    (Finset.univ.filter fun k : Fin 8 ↦
      CoxeterMatrix.A 4 (s5ExampleCycleMove k).1 (s5ExampleCycleMove k).2 = 2).card = 6 := by
  decide

/-- The number of adjacent braid moves in the $S_5$ 8-cycle is even. -/
theorem even_s5ExampleCycleMove_card_adjacent :
    Even (Finset.univ.filter fun k : Fin 8 ↦
      CoxeterMatrix.A 4 (s5ExampleCycleMove k).1 (s5ExampleCycleMove k).2 = 3).card := by
  rw [s5ExampleCycleMove_card_adjacent]
  exact ⟨1, rfl⟩

/-- The number of distant commutation moves in the $S_5$ 8-cycle is even. -/
theorem even_s5ExampleCycleMove_card_distant :
    Even (Finset.univ.filter fun k : Fin 8 ↦
      CoxeterMatrix.A 4 (s5ExampleCycleMove k).1 (s5ExampleCycleMove k).2 = 2).card := by
  rw [s5ExampleCycleMove_card_distant]
  exact ⟨3, rfl⟩

/-- The clockwise $S_5$ 8-cycle also uses `2` adjacent braid moves (`m = 3`). -/
theorem s5ExampleClockwiseMove_card_adjacent :
    (Finset.univ.filter fun k : Fin 8 ↦
      CoxeterMatrix.A 4 (s5ExampleClockwiseMove k).1 (s5ExampleClockwiseMove k).2 = 3).card =
        2 := by
  simpa only [s5ExampleClockwiseMove_fst, s5ExampleClockwiseMove_snd,
    (CoxeterMatrix.A 4).symmetric] using s5ExampleCycleMove_card_adjacent

/-- The clockwise $S_5$ 8-cycle also uses `6` distant commutation moves (`m = 2`). -/
theorem s5ExampleClockwiseMove_card_distant :
    (Finset.univ.filter fun k : Fin 8 ↦
      CoxeterMatrix.A 4 (s5ExampleClockwiseMove k).1 (s5ExampleClockwiseMove k).2 = 2).card =
        6 := by
  simpa only [s5ExampleClockwiseMove_fst, s5ExampleClockwiseMove_snd,
    (CoxeterMatrix.A 4).symmetric] using s5ExampleCycleMove_card_distant

/-! ### Simultaneous conjugacy of simple-reflection pairs in $S_n$ -/

/-- Every off-diagonal entry of `CoxeterMatrix.A m` is either `2` or `3`. -/
private lemma coxeterMatrixA_eq_two_or_three {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    CoxeterMatrix.A m i j = 2 ∨ CoxeterMatrix.A m i j = 3 := by
  rw [TauCeti.coxeterMatrixA_apply]
  split_ifs <;> simp_all

/-- Two adjacent simple reflections with Coxeter matrix entry `3` share a single strand, giving
an injective triple `f : Fin 3 → Fin n` whose consecutive pairs are swapped by `s i` and `s j`. -/
private lemma exists_triple_of_coxeterMatrixA_eq_three {n : ℕ} {i j : Fin (n - 1)}
    (h : CoxeterMatrix.A (n - 1) i j = 3) :
    ∃ f : Fin 3 → Fin n, Function.Injective f ∧
      TauCeti.BraidGroup.transposition i = Equiv.swap (f 0) (f 1) ∧
      TauCeti.BraidGroup.transposition j = Equiv.swap (f 1) (f 2) := by
  have hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
    rw [TauCeti.coxeterMatrixA_apply] at h
    split_ifs at h with h1 h2
    · omega
    · exact h2
    · omega
  rcases hadj with hji | hij
  · refine ⟨![TauCeti.BraidGroup.strandSucc i, TauCeti.BraidGroup.strand i,
        TauCeti.BraidGroup.strand j], ?_, ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff] <;> omega
    · rw [TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_comm]
      rfl
    · rw [TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_comm,
        ← TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hji]
      rfl
  · refine ⟨![TauCeti.BraidGroup.strand i, TauCeti.BraidGroup.strandSucc i,
        TauCeti.BraidGroup.strandSucc j], ?_, ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff] <;> omega
    · rw [TauCeti.BraidGroup.transposition_eq_swap]
      rfl
    · rw [TauCeti.BraidGroup.transposition_eq_swap,
        TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hij]
      rfl

/-- Two commuting simple reflections with Coxeter matrix entry `2` act on four pairwise distinct
strands, giving an injective quadruple `f : Fin 4 → Fin n`. -/
private lemma exists_quadruple_of_coxeterMatrixA_eq_two {n : ℕ} {i j : Fin (n - 1)}
    (h : CoxeterMatrix.A (n - 1) i j = 2) :
    ∃ f : Fin 4 → Fin n, Function.Injective f ∧
      TauCeti.BraidGroup.transposition i = Equiv.swap (f 0) (f 1) ∧
      TauCeti.BraidGroup.transposition j = Equiv.swap (f 2) (f 3) := by
  have hdisj : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
    rw [TauCeti.coxeterMatrixA_apply] at h
    split_ifs at h with h1 h2
    · omega
    · omega
    · have hv : (i : ℕ) ≠ j := fun hv ↦ h1 (Fin.ext hv)
      omega
  refine ⟨![TauCeti.BraidGroup.strand i, TauCeti.BraidGroup.strandSucc i,
      TauCeti.BraidGroup.strand j, TauCeti.BraidGroup.strandSucc j], ?_, ?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff] <;> omega
  · rw [TauCeti.BraidGroup.transposition_eq_swap]
    rfl
  · rw [TauCeti.BraidGroup.transposition_eq_swap]
    rfl

/-- Two ordered pairs of distinct simple reflections in $S_n$ are simultaneously conjugate if and
only if they have the same entry in the type-$A_{n-1}$ Coxeter matrix (either both `3` for adjacent
pairs or both `2` for commuting pairs). -/
theorem permCoxeterSystem_simConj_iff (n : ℕ) {i j i' j' : Fin (n - 1)}
    (hij : i ≠ j) (hij' : i' ≠ j') :
    (∃ q : Equiv.Perm (Fin n),
      q * (TauCeti.permCoxeterSystem n).simple i * q⁻¹ =
        (TauCeti.permCoxeterSystem n).simple i' ∧
      q * (TauCeti.permCoxeterSystem n).simple j * q⁻¹ =
        (TauCeti.permCoxeterSystem n).simple j') ↔
      CoxeterMatrix.A (n - 1) i j = CoxeterMatrix.A (n - 1) i' j' := by
  constructor
  · rintro ⟨q, hi, hj⟩
    have hmul : q * ((TauCeti.permCoxeterSystem n).simple i *
        (TauCeti.permCoxeterSystem n).simple j) * q⁻¹ =
        (TauCeti.permCoxeterSystem n).simple i' * (TauCeti.permCoxeterSystem n).simple j' := by
      rw [← hi, ← hj]
      group
    have hord : orderOf ((TauCeti.permCoxeterSystem n).simple i *
        (TauCeti.permCoxeterSystem n).simple j) =
        orderOf ((TauCeti.permCoxeterSystem n).simple i' *
          (TauCeti.permCoxeterSystem n).simple j') := by
      rw [← hmul]
      exact ((MulAut.conj q).orderOf_eq _).symm
    rwa [(TauCeti.permCoxeterSystem n).orderOf_simple_mul_simple,
      (TauCeti.permCoxeterSystem n).orderOf_simple_mul_simple] at hord
  · intro hM
    simp only [TauCeti.permCoxeterSystem_simple]
    rcases coxeterMatrixA_eq_two_or_three hij with h2 | h3
    · have h2' : CoxeterMatrix.A (n - 1) i' j' = 2 := by
        rcases coxeterMatrixA_eq_two_or_three hij' with h | h
        · exact h
        · omega
      obtain ⟨f, hf, hfi, hfj⟩ := exists_quadruple_of_coxeterMatrixA_eq_two h2
      obtain ⟨g, hg, hgi, hgj⟩ := exists_quadruple_of_coxeterMatrixA_eq_two h2'
      obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair f g hf hg
      refine ⟨q, ?_, ?_⟩
      · rw [hfi, hgi, Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, hq 0, hq 1]
      · rw [hfj, hgj, Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, hq 2, hq 3]
    · have h3' : CoxeterMatrix.A (n - 1) i' j' = 3 := by
        rcases coxeterMatrixA_eq_two_or_three hij' with h | h
        · omega
        · exact h
      obtain ⟨f, hf, hfi, hfj⟩ := exists_triple_of_coxeterMatrixA_eq_three h3
      obtain ⟨g, hg, hgi, hgj⟩ := exists_triple_of_coxeterMatrixA_eq_three h3'
      obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair f g hf hg
      refine ⟨q, ?_, ?_⟩
      · rw [hfi, hgi, Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, hq 0, hq 1]
      · rw [hfj, hgj, Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, hq 1, hq 2]

/-- In the symmetric group $S_n$, every pair of distinct simple reflections `(s_i, s_j)` is
simultaneously conjugate to its reversal `(s_j, s_i)`. -/
theorem permCoxeterSystem_simConj_swap (n : ℕ) {i j : Fin (n - 1)} (hij : i ≠ j) :
    ∃ q : Equiv.Perm (Fin n),
      q * (TauCeti.permCoxeterSystem n).simple i * q⁻¹ =
        (TauCeti.permCoxeterSystem n).simple j ∧
      q * (TauCeti.permCoxeterSystem n).simple j * q⁻¹ =
        (TauCeti.permCoxeterSystem n).simple i :=
  (permCoxeterSystem_simConj_iff n hij hij.symm).mpr ((CoxeterMatrix.A (n - 1)).symmetric i j)

/-- For $n \ge 4$, the distinct pairs of simple reflections in $S_n$ partition into exactly two
simultaneous conjugacy classes: the adjacent pairs (`m = 3`, represented by `(0, 1)`) and the
commuting pairs (`m = 2`, represented by `(0, 2)`). -/
theorem permCoxeterSystem_two_classes (n : ℕ) (hn : 4 ≤ n) :
    ∃ i₁ j₁ i₂ j₂ : Fin (n - 1),
      i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
      CoxeterMatrix.A (n - 1) i₁ j₁ = 3 ∧
      CoxeterMatrix.A (n - 1) i₂ j₂ = 2 ∧
      (¬ ∃ q : Equiv.Perm (Fin n),
        q * (TauCeti.permCoxeterSystem n).simple i₁ * q⁻¹ =
          (TauCeti.permCoxeterSystem n).simple i₂ ∧
        q * (TauCeti.permCoxeterSystem n).simple j₁ * q⁻¹ =
          (TauCeti.permCoxeterSystem n).simple j₂) ∧
      ∀ i j : Fin (n - 1), i ≠ j →
        Xor
          (∃ q : Equiv.Perm (Fin n),
            q * (TauCeti.permCoxeterSystem n).simple i * q⁻¹ =
              (TauCeti.permCoxeterSystem n).simple i₁ ∧
            q * (TauCeti.permCoxeterSystem n).simple j * q⁻¹ =
              (TauCeti.permCoxeterSystem n).simple j₁)
          (∃ q : Equiv.Perm (Fin n),
            q * (TauCeti.permCoxeterSystem n).simple i * q⁻¹ =
              (TauCeti.permCoxeterSystem n).simple i₂ ∧
            q * (TauCeti.permCoxeterSystem n).simple j * q⁻¹ =
              (TauCeti.permCoxeterSystem n).simple j₂) := by
  let z : Fin (n - 1) := ⟨0, by omega⟩
  let o : Fin (n - 1) := ⟨1, by omega⟩
  let t : Fin (n - 1) := ⟨2, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  have hzt : z ≠ t := by simp [z, t, Fin.ext_iff]
  have hM1 : CoxeterMatrix.A (n - 1) z o = 3 :=
    TauCeti.coxeterMatrixA_eq_three (Or.inl (by simp [z, o]))
  have hM2 : CoxeterMatrix.A (n - 1) z t = 2 :=
    TauCeti.coxeterMatrixA_eq_two (Or.inl (by simp [z, t]))
  refine ⟨z, o, z, t, hzo, hzt, hM1, hM2, ?_, ?_⟩
  · rw [permCoxeterSystem_simConj_iff n hzo hzt, hM1, hM2]
    decide
  · intro i j hij
    rw [permCoxeterSystem_simConj_iff n hij hzo, permCoxeterSystem_simConj_iff n hij hzt, hM1, hM2]
    rcases coxeterMatrixA_eq_two_or_three hij with h2 | h3
    · exact Or.inr ⟨h2, by omega⟩
    · exact Or.inl ⟨h3, by omega⟩

/-- Simultaneous conjugacy equivalence relation on ordered pairs of distinct simple reflections in
$S_n$. -/
def permSimConjSetoid (n : ℕ) :
    Setoid {p : Fin (n - 1) × Fin (n - 1) // p.1 ≠ p.2} where
  r p q := ∃ g : Equiv.Perm (Fin n),
    g * (TauCeti.permCoxeterSystem n).simple p.1.1 * g⁻¹ =
      (TauCeti.permCoxeterSystem n).simple q.1.1 ∧
    g * (TauCeti.permCoxeterSystem n).simple p.1.2 * g⁻¹ =
      (TauCeti.permCoxeterSystem n).simple q.1.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨g, h1, h2⟩ ↦ ⟨g⁻¹, by rw [← h1]; group, by rw [← h2]; group⟩
      trans := fun ⟨g₁, h11, h12⟩ ⟨g₂, h21, h22⟩ ↦
        ⟨g₂ * g₁, by rw [← h21, ← h11]; group, by rw [← h22, ← h12]; group⟩ }

theorem permSimConjSetoid_iff (n : ℕ) (p q : {p : Fin (n - 1) × Fin (n - 1) // p.1 ≠ p.2}) :
    (permSimConjSetoid n).r p q ↔
      CoxeterMatrix.A (n - 1) p.1.1 p.1.2 = CoxeterMatrix.A (n - 1) q.1.1 q.1.2 :=
  permCoxeterSystem_simConj_iff n p.2 q.2

/-- For $n \ge 4$, the quotient of distinct pairs of simple reflections in $S_n$ by simultaneous
conjugacy has cardinality `2`. -/
theorem card_quotient_permSimConjSetoid (n : ℕ) (hn : 4 ≤ n) :
    Nat.card (Quotient (permSimConjSetoid n)) = 2 := by
  let pAdj : {p : Fin (n - 1) × Fin (n - 1) // p.1 ≠ p.2} :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  let pDist : {p : Fin (n - 1) × Fin (n - 1) // p.1 ≠ p.2} :=
    ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩
  have hAdj : CoxeterMatrix.A (n - 1) pAdj.1.1 pAdj.1.2 = 3 :=
    TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)
  have hDist : CoxeterMatrix.A (n - 1) pDist.1.1 pDist.1.2 = 2 :=
    TauCeti.coxeterMatrixA_eq_two (Or.inl (le_refl 2))
  let e : Quotient (permSimConjSetoid n) ≃ Bool :=
    { toFun := Quotient.lift (fun p ↦ decide (CoxeterMatrix.A (n - 1) p.1.1 p.1.2 = 3))
        (fun p q hpq ↦ by rw [(permSimConjSetoid_iff n p q).mp hpq])
      invFun := fun b ↦ if b then Quotient.mk _ pAdj else Quotient.mk _ pDist
      left_inv := fun q ↦ Quotient.inductionOn q fun p ↦ by
        rcases coxeterMatrixA_eq_two_or_three p.2 with h2 | h3
        · change (if decide (CoxeterMatrix.A (n - 1) p.1.1 p.1.2 = 3) then
              Quotient.mk _ pAdj else Quotient.mk _ pDist) = Quotient.mk _ p
          rw [h2]
          simp only [show ¬ (2 = 3) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Quotient.sound ((permSimConjSetoid_iff n pDist p).mpr (hDist.trans h2.symm))
        · change (if decide (CoxeterMatrix.A (n - 1) p.1.1 p.1.2 = 3) then
              Quotient.mk _ pAdj else Quotient.mk _ pDist) = Quotient.mk _ p
          rw [h3]
          simp only [decide_true, ↓reduceIte]
          exact Quotient.sound ((permSimConjSetoid_iff n pAdj p).mpr (hAdj.trans h3.symm))
      right_inv := fun b ↦ by
        cases b <;> simp [hAdj, hDist] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end Papers.arxiv_1603_03138
