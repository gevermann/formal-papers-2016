module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_01936.MatrixBlockFamilies

/-!
# Odd-Codimension Matrix Reduction Steps (`arXiv:1604.01936`, §2 Lemmas 2–3)

This module formalizes the odd-codimension auxiliary block matrices $H_{s,r}$ (`blockMatrixH`)
and $H'_{s,r}$ (`blockMatrixH'`) together with their unipotent reduction steps (`blockTransTH`,
`blockTransTH'`) from §2 (`Thesis.tex:169-240`) of Thanh Hoai Hoang, *"Degeneration of Fermat
hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.blockMatrixH`, `Papers.arxiv_1604_01936.blockTransTH`,
  `Papers.arxiv_1604_01936.blockTransTHGL`,
  `Papers.arxiv_1604_01936.hermitianEquiv_blockMatrixH_add_two`:
  the block matrices $H_{s,r}$, unipotent step $T_H$, and Lemma 2.4
  (`H_{s,r} ~ H_{s,r+2}`).
- `Papers.arxiv_1604_01936.blockMatrixH'`, `Papers.arxiv_1604_01936.blockTransTH'`,
  `Papers.arxiv_1604_01936.blockTransTH'GL`,
  `Papers.arxiv_1604_01936.hermitianEquiv_blockMatrixH'_add_two_aux`,
  `Papers.arxiv_1604_01936.hermitianEquiv_blockMatrixH'_add_two`:
  the secondary block matrices $H'_{s,r}$, unipotent step $T_{H'}`, and Lemma 2.5
  (`H'_{s,r} ~ H'_{s,r+2}`).
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix

section BlockMatrixH

/-- The odd-codimension `(n + 1) × (n + 1)` block matrix `H_{s,r}` (`Thesis.tex:172-184`)
for `1 ≤ s`, `2 ≤ r`, `s + r + 1 ≤ n + 1`. -/
def blockMatrixH (R : Type*) [Ring R] (n s r : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) R) (a' a'' : Fin (s - 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < s - 1 then
      if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩
      else if (j : ℕ) = s - 1 then -a'' ⟨i, hi⟩ else 0
    else if (i : ℕ) = s - 1 then if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0
    else if (i : ℕ) < s + r - 1 then
      if s - 1 ≤ (j : ℕ) ∧ (j : ℕ) < s + r - 1 ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    else if (i : ℕ) = s + r - 1 then
      if (j : ℕ) = s + r - 2 ∨ (j : ℕ) = s + r - 1 then 1 else 0
    else if s + r - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `blockMatrixH`. -/
theorem blockMatrixH_def (R : Type*) [Ring R] (n s r : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) R) (a' a'' : Fin (s - 1) → R) :
    blockMatrixH R n s r D a' a'' = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < s - 1 then
        if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩
        else if (j : ℕ) = s - 1 then -a'' ⟨i, hi⟩ else 0
      else if (i : ℕ) = s - 1 then if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0
      else if (i : ℕ) < s + r - 1 then
        if s - 1 ≤ (j : ℕ) ∧ (j : ℕ) < s + r - 1 ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = s + r - 1 then
        if (j : ℕ) = s + r - 2 ∨ (j : ℕ) = s + r - 1 then 1 else 0
      else if s + r - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `blockMatrixH`. -/
@[simp]
theorem blockMatrixH_apply (R : Type*) [Ring R] (n s r : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) R) (a' a'' : Fin (s - 1) → R)
    (i j : Fin (n + 1)) :
    blockMatrixH R n s r D a' a'' i j =
      if hi : (i : ℕ) < s - 1 then
        if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩
        else if (j : ℕ) = s - 1 then -a'' ⟨i, hi⟩ else 0
      else if (i : ℕ) = s - 1 then if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0
      else if (i : ℕ) < s + r - 1 then
        if s - 1 ≤ (j : ℕ) ∧ (j : ℕ) < s + r - 1 ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = s + r - 1 then
        if (j : ℕ) = s + r - 2 ∨ (j : ℕ) = s + r - 1 then 1 else 0
      else if s + r - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Row formula for `blockMatrixH` when `i < s - 1`. -/
theorem blockMatrixH_row_lt {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' a'' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) < s - 1) :
    blockMatrixH R n s r D a' a'' i j =
      if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩
      else if (j : ℕ) = s - 1 then -a'' ⟨i, hi⟩ else 0 := by
  rw [blockMatrixH_apply]; simp only [hi, ↓reduceDIte]

/-- Row formula for `blockMatrixH` at row `i = s - 1`. -/
theorem blockMatrixH_row_sub {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' a'' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s - 1) :
    blockMatrixH R n s r D a' a'' i j =
      if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0 := by
  rw [blockMatrixH_apply]; simp only [hi, show ¬ s - 1 < s - 1 by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixH` when `s - 1 < i < s + r - 1`. -/
theorem blockMatrixH_row_mid {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' a'' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi1 : s - 1 < (i : ℕ)) (hi2 : (i : ℕ) < s + r - 1) :
    blockMatrixH R n s r D a' a'' i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixH_apply]; simp only [show ¬ (i : ℕ) < s - 1 by omega,
    show (i : ℕ) ≠ s - 1 by omega, hi2, ↓reduceDIte, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s - 1 ≤ (j : ℕ) by omega, show (j : ℕ) < s + r - 1 by omega,
      and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

/-- Row formula for `blockMatrixH` at row `i = s + r - 1`. -/
theorem blockMatrixH_row_eq {R : Type*} [Ring R] {n s r : ℕ} (hs : 1 ≤ s) (hr : 2 ≤ r)
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' a'' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s + r - 1) :
    blockMatrixH R n s r D a' a'' i j =
      if (j : ℕ) = s + r - 2 ∨ (j : ℕ) = s + r - 1 then 1 else 0 := by
  rw [blockMatrixH_apply]; simp only [hi, show ¬ s + r - 1 < s - 1 by omega,
    show s + r - 1 ≠ s - 1 by omega, show ¬ s + r - 1 < s + r - 1 by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixH` when `s + r - 1 < i`. -/
theorem blockMatrixH_row_gt {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' a'' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : s + r - 1 < (i : ℕ)) :
    blockMatrixH R n s r D a' a'' i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixH_apply]; simp only [show ¬ (i : ℕ) < s - 1 by omega,
    show (i : ℕ) ≠ s - 1 by omega, show ¬ (i : ℕ) < s + r - 1 by omega,
    show (i : ℕ) ≠ s + r - 1 by omega, ↓reduceDIte, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s + r - 1 ≤ (j : ℕ) by omega, and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

/-- Column formula for `blockMatrixH` when `s + r ≤ j`. -/
theorem blockMatrixH_col_ge {R : Type*} [Ring R] {n s r : ℕ} (hs : 1 ≤ s) (hr : 2 ≤ r)
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' a'' : Fin (s - 1) → R}
    {x j : Fin (n + 1)} (hj : s + r ≤ (j : ℕ)) :
    blockMatrixH R n s r D a' a'' x j = if (x : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rcases lt_or_ge (x : ℕ) (s + r - 1) with hx | hx
  · by_cases hx1 : (x : ℕ) < s - 1
    · rw [blockMatrixH_row_lt hx1]
      simp only [show ¬ (j : ℕ) < s - 1 by omega, show (j : ℕ) ≠ s - 1 by omega,
        show (x : ℕ) ≠ (j : ℕ) + 1 by omega, ↓reduceDIte, ↓reduceIte]
    · by_cases hx2 : (x : ℕ) = s - 1
      · rw [blockMatrixH_row_sub hx2]
        simp only [show ¬ (j : ℕ) < s - 1 by omega, show (x : ℕ) ≠ (j : ℕ) + 1 by omega,
          ↓reduceDIte, ↓reduceIte]
      · rw [blockMatrixH_row_mid (by omega) hx]
  · by_cases hx1 : (x : ℕ) = s + r - 1
    · rw [blockMatrixH_row_eq hs hr hx1]
      simp only [show ¬ ((j : ℕ) = s + r - 2 ∨ (j : ℕ) = s + r - 1) by omega,
        show (x : ℕ) ≠ (j : ℕ) + 1 by omega, ↓reduceIte]
    · exact blockMatrixH_row_gt (by omega)

/-- The unipotent transformation matrix `T_H` (`Thesis.tex:191-197`) sending `H_{s,r}` to
`H_{s,r+2}`. -/
def blockTransTH (R : Type*) [Ring R] (n s r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if i = j then 1
    else if (i : ℕ) = s + r ∧ (j : ℕ) = s + r - 1 then -1
    else if (i : ℕ) = s + r ∧ (j : ℕ) = s + r + 1 then 1 else 0

/-- Definitional unfolding of `blockTransTH`. -/
theorem blockTransTH_def (R : Type*) [Ring R] (n s r : ℕ) :
    blockTransTH R n s r = Matrix.of fun (i j : Fin (n + 1)) ↦
      if i = j then 1
      else if (i : ℕ) = s + r ∧ (j : ℕ) = s + r - 1 then -1
      else if (i : ℕ) = s + r ∧ (j : ℕ) = s + r + 1 then 1 else 0 := by rfl

/-- Entry formula for `blockTransTH`. -/
@[simp]
theorem blockTransTH_apply (R : Type*) [Ring R] (n s r : ℕ) (i j : Fin (n + 1)) :
    blockTransTH R n s r i j =
      if i = j then 1
      else if (i : ℕ) = s + r ∧ (j : ℕ) = s + r - 1 then -1
      else if (i : ℕ) = s + r ∧ (j : ℕ) = s + r + 1 then 1 else 0 := by rfl

private lemma blockTransTH_eq_rowElemMat {R : Type*} [CommRing R] (n s r : ℕ)
    (hsr1 : 1 ≤ s + r) (hsr2 : s + r ≤ n) :
    blockTransTH R n s r = rowElemMat ⟨s + r, Nat.lt_succ_of_le hsr2⟩
      (fun j ↦ if (j : ℕ) = s + r - 1 then -1 else if (j : ℕ) = s + r + 1 then 1 else 0) := by
  ext i j; rw [blockTransTH_apply, rowElemMat_apply]
  by_cases hij : i = j
  · subst hij; by_cases hia : i = ⟨s + r, Nat.lt_succ_of_le hsr2⟩
    · subst hia; simp [show (s + r : ℕ) ≠ s + r - 1 by omega]
    · simp [hia]
  · simp only [hij, ↓reduceIte]
    by_cases hia : i = ⟨s + r, Nat.lt_succ_of_le hsr2⟩
    · subst hia; by_cases hj1 : (j : ℕ) = s + r - 1
      · simp [hj1]
      · by_cases hj2 : (j : ℕ) = s + r + 1 <;> simp [hj1, hj2]
    · simp [hia, show (i : ℕ) ≠ s + r from fun h ↦ hia (Fin.ext h)]

/-- `det (blockTransTH R n s r) = 1`. -/
theorem det_blockTransTH (R : Type*) [CommRing R] (n s r : ℕ) :
    (blockTransTH R n s r).det = 1 := by
  by_cases hsr : 1 ≤ s + r ∧ s + r ≤ n
  · rw [blockTransTH_eq_rowElemMat n s r hsr.1 hsr.2]
    exact det_rowElemMat _ _ (by simp [show (s + r : ℕ) ≠ s + r - 1 by omega])
  · rw [Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hji; rw [blockTransTH_apply]
      have hne : i ≠ j := hji.ne'
      have hlt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hji
      have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
      have h1 : ¬ ((i : ℕ) = s + r ∧ (j : ℕ) = s + r - 1) := by
        rintro ⟨h1, h2⟩; omega
      simp [hne, h1, show ¬ ((i : ℕ) = s + r ∧ (j : ℕ) = s + r + 1) by omega]

/-- `blockTransTH` as an element of `GL (Fin (n + 1)) k`. -/
noncomputable def blockTransTHGL (k : Type*) [Field k] (n s r : ℕ) : GL (Fin (n + 1)) k :=
  glOfDetEqOne (blockTransTH k n s r) (det_blockTransTH k n s r)

/-- Underlying matrix of `blockTransTHGL`. -/
@[simp]
theorem coe_blockTransTHGL (k : Type*) [Field k] (n s r : ℕ) :
    (blockTransTHGL k n s r : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      blockTransTH k n s r := by
  exact coe_glOfDetEqOne _ _

/-- **Lemma 2.4** ( `Thesis.tex:169-201`): for `1 ≤ s`, `2 ≤ r`, `s + r + 1 ≤ n`,
`H_{s,r} ~ H_{s,r+2}`. -/
theorem hermitianEquiv_blockMatrixH_add_two {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e n s r : ℕ) (hs : 1 ≤ s) (hr : 2 ≤ r) (hsr : s + r + 1 ≤ n)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' a'' : Fin (s - 1) → k) :
    HermitianEquiv (p ^ e) (blockMatrixH k n s r D a' a'')
      (blockMatrixH k n s (r + 2) D a' a'') := by
  rw [hermitianEquiv_iff]; refine ⟨blockTransTHGL k n s r, ?_⟩
  let a : Fin (n + 1) := ⟨s + r, by omega⟩
  let c : Fin (n + 1) → k := fun x ↦
    if (x : ℕ) = s + r - 1 then -1 else if (x : ℕ) = s + r + 1 then 1 else 0
  have hca : c a = 0 := by simp [c, a, show (s + r : ℕ) ≠ s + r - 1 by omega]
  have hpow : ∀ x, c x ^ (p ^ e) = c x := fun x ↦ by
    dsimp only [c]; split_ifs <;> [exact neg_one_pow_pe p e; exact one_pow _; exact zero_pow_pe p e]
  let H₁ := blockMatrixH k n s r D a' a''
  let H₂ := blockMatrixH k n s (r + 2) D a' a''
  have haa : H₁ a a = 0 := by
    dsimp only [H₁]; rw [blockMatrixH_row_gt (show s + r - 1 < (a : ℕ) by dsimp [a]; omega)]
    simp only [show (a : ℕ) ≠ (a : ℕ) + 1 by omega, ↓reduceIte]
  have haj (y : Fin (n + 1)) : H₁ a y = if (y : ℕ) = s + r - 1 then 1 else 0 := by
    dsimp only [H₁]; rw [blockMatrixH_row_gt (show s + r - 1 < (a : ℕ) by dsimp [a]; omega)]
    simp only [show (a : ℕ) = (y : ℕ) + 1 ↔ (y : ℕ) = s + r - 1 by dsimp [a]; omega]
  have hia (x : Fin (n + 1)) : H₁ x a = if (x : ℕ) = s + r + 1 then 1 else 0 :=
    blockMatrixH_col_ge hs hr (show s + r ≤ (a : ℕ) by dsimp [a]; omega)
  ext i j; rw [coe_blockTransTHGL, blockTransTH_eq_rowElemMat n s r (by omega) (by omega)]
  change ((rowElemMat a c)ᵀ * H₁ * frobMatrix (p ^ e) (rowElemMat a c)) i j = H₂ i j
  rw [rowElemMat_hermitianConj (pow_pos (Fact.out : p.Prime).pos e) a c hca H₁ i j,
    hpow j, haa, mul_zero, add_zero, haj j, hia i]
  rcases lt_or_ge (i : ℕ) (s + r - 1) with hi_lt | hi_ge
  · have hci : c i = 0 := by simp only [c, show (i : ℕ) ≠ s + r - 1 by omega,
      show (i : ℕ) ≠ s + r + 1 by omega, ↓reduceIte]
    simp only [hci, zero_mul, add_zero, show ¬ (i : ℕ) = s + r + 1 by omega, ↓reduceIte, mul_zero]
    dsimp only [H₁, H₂]
    by_cases hi1 : (i : ℕ) < s - 1
    · rw [blockMatrixH_row_lt hi1, blockMatrixH_row_lt hi1]
    · by_cases hi2 : (i : ℕ) = s - 1
      · rw [blockMatrixH_row_sub hi2, blockMatrixH_row_sub hi2]
      · rw [blockMatrixH_row_mid (by omega) hi_lt,
          blockMatrixH_row_mid (by omega) (show (i : ℕ) < s + (r + 2) - 1 by omega)]
  · rcases eq_or_ne (i : ℕ) (s + r - 1) with hi4 | hi4
    · have hci : c i = -1 := by simp only [c, hi4, ↓reduceIte]
      simp only [hci, show ¬ (i : ℕ) = s + r + 1 by omega, ↓reduceIte, mul_zero, add_zero]
      dsimp only [H₁, H₂]
      rw [blockMatrixH_row_eq hs hr hi4, blockMatrixH_row_mid (show s - 1 < (i : ℕ) by omega)
          (show (i : ℕ) < s + (r + 2) - 1 by omega), hi4]
      by_cases hj1 : (j : ℕ) = s + r - 2
      · simp [hj1, show s + r - 1 = (s + r - 2) + 1 by omega]
      · by_cases hj2 : (j : ℕ) = s + r - 1
        · simp [hj2, show s + r - 1 ≠ s + r - 2 by omega]
        · by_cases hj3 : (j : ℕ) = s + r + 1
          · simp [hj3, show s + r + 1 ≠ s + r - 2 by omega, show s + r + 1 ≠ s + r - 1 by omega,
              show s + r - 1 ≠ (s + r + 1) + 1 by omega]
          · simp [hj1, hj2, show s + r - 1 ≠ (j : ℕ) + 1 by omega]
    · rcases eq_or_ne (i : ℕ) (s + r) with hi5 | hi5
      · have hci : c i = 0 := by simp only [c, show (i : ℕ) ≠ s + r - 1 by omega,
          show (i : ℕ) ≠ s + r + 1 by omega, ↓reduceIte]
        simp only [hci, show ¬ (i : ℕ) = s + r + 1 by omega, zero_mul, add_zero, ↓reduceIte,
          mul_zero]
        dsimp only [H₁, H₂]
        rw [blockMatrixH_row_gt (by omega),
          blockMatrixH_row_mid (show s - 1 < (i : ℕ) by omega)
            (show (i : ℕ) < s + (r + 2) - 1 by omega)]
      · rcases eq_or_ne (i : ℕ) (s + r + 1) with hi6 | hi6
        · have hci : c i = 1 := by
            simp only [c, hi6, show s + r + 1 ≠ s + r - 1 by omega, ↓reduceIte]
          simp only [hci, hi6, ↓reduceIte, one_mul]
          dsimp only [H₁, H₂]
          rw [blockMatrixH_row_gt (by omega),
            blockMatrixH_row_eq hs (by omega) (show (i : ℕ) = s + (r + 2) - 1 by omega)]
          simp only [show s + (r + 2) - 2 = s + r by omega,
            show s + (r + 2) - 1 = s + r + 1 by omega]
          by_cases hj1 : (j : ℕ) = s + r - 1
          · simp [c, hi6, hj1, show s + r - 1 ≠ s + r by omega,
              show s + r - 1 ≠ s + r + 1 by omega, show s + r ≠ s + r - 1 by omega]
          · by_cases hj2 : (j : ℕ) = s + r
            · simp [c, hi6, hj2, show s + r ≠ s + r - 1 by omega]
            · by_cases hj3 : (j : ℕ) = s + r + 1
              · simp [c, hi6, hj3, show s + r + 1 ≠ s + r - 1 by omega]
              · simp [c, hi6, hj1, hj2, hj3, Ne.symm hj2]
        · have hci : c i = 0 := by simp only [c, show (i : ℕ) ≠ s + r - 1 by omega,
            hi6, ↓reduceIte]
          simp only [hci, hi6, zero_mul, add_zero, ↓reduceIte, mul_zero]
          dsimp only [H₁, H₂]
          rw [blockMatrixH_row_gt (by omega),
            blockMatrixH_row_gt (show s + (r + 2) - 1 < (i : ℕ) by omega)]

end BlockMatrixH

section BlockMatrixHPrime

/-- The secondary odd-codimension `(n + 1) × (n + 1)` block matrix `H'_{s,r}`
(`Thesis.tex:206-219`, and at `r = 0` matching `R'_s` from `Thesis.tex:391-401`). -/
def blockMatrixH' (R : Type*) [Ring R] (n s r : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) R) (a' : Fin (s - 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < s - 1 then
      if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if (i : ℕ) = s - 1 then if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0
    else if (i : ℕ) = s + r then
      if (j : ℕ) = s + r - 1 ∨ (j : ℕ) = s + r + 1 then 1 else 0
    else if (i : ℕ) = s then if (j : ℕ) = s - 1 then 1 else 0
    else if (i : ℕ) < s + r then
      if s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    else if (i : ℕ) = s + r + 1 then if (j : ℕ) = s + r then 1 else 0
    else if s + r + 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `blockMatrixH'`. -/
theorem blockMatrixH'_def (R : Type*) [Ring R] (n s r : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) R) (a' : Fin (s - 1) → R) :
    blockMatrixH' R n s r D a' = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < s - 1 then
        if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = s - 1 then if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0
      else if (i : ℕ) = s + r then
        if (j : ℕ) = s + r - 1 ∨ (j : ℕ) = s + r + 1 then 1 else 0
      else if (i : ℕ) = s then if (j : ℕ) = s - 1 then 1 else 0
      else if (i : ℕ) < s + r then
        if s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = s + r + 1 then if (j : ℕ) = s + r then 1 else 0
      else if s + r + 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `blockMatrixH'`. -/
@[simp]
theorem blockMatrixH'_apply (R : Type*) [Ring R] (n s r : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) R) (a' : Fin (s - 1) → R)
    (i j : Fin (n + 1)) :
    blockMatrixH' R n s r D a' i j =
      if hi : (i : ℕ) < s - 1 then
        if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = s - 1 then if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0
      else if (i : ℕ) = s + r then
        if (j : ℕ) = s + r - 1 ∨ (j : ℕ) = s + r + 1 then 1 else 0
      else if (i : ℕ) = s then if (j : ℕ) = s - 1 then 1 else 0
      else if (i : ℕ) < s + r then
        if s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = s + r + 1 then if (j : ℕ) = s + r then 1 else 0
      else if s + r + 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Row formula for `blockMatrixH'` when `i < s - 1`. -/
theorem blockMatrixH'_row_lt {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) < s - 1) :
    blockMatrixH' R n s r D a' i j =
      if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩ else 0 := by
  rw [blockMatrixH'_apply]; simp only [hi, ↓reduceDIte]

/-- Row formula for `blockMatrixH'` at row `i = s - 1`. -/
theorem blockMatrixH'_row_sub {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s - 1) :
    blockMatrixH' R n s r D a' i j =
      if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else 0 := by
  rw [blockMatrixH'_apply]; simp only [hi, show ¬ s - 1 < s - 1 by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixH'` at row `i = s + r`. -/
theorem blockMatrixH'_row_sr {R : Type*} [Ring R] {n s r : ℕ} (hs : 1 ≤ s)
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s + r) :
    blockMatrixH' R n s r D a' i j =
      if (j : ℕ) = s + r - 1 ∨ (j : ℕ) = s + r + 1 then 1 else 0 := by
  rw [blockMatrixH'_apply]; simp only [hi, show ¬ s + r < s - 1 by omega,
    show s + r ≠ s - 1 by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixH'` at row `i = s` when `0 < r`. -/
theorem blockMatrixH'_row_s {R : Type*} [Ring R] {n s r : ℕ} (hs : 1 ≤ s) (hr : 0 < r)
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s) :
    blockMatrixH' R n s r D a' i j = if (j : ℕ) = s - 1 then 1 else 0 := by
  rw [blockMatrixH'_apply]; simp only [hi, show ¬ s < s - 1 by omega, show s ≠ s - 1 by omega,
    show s ≠ s + r by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixH'` when `s < i < s + r`. -/
theorem blockMatrixH'_row_mid {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi1 : s < (i : ℕ)) (hi2 : (i : ℕ) < s + r) :
    blockMatrixH' R n s r D a' i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixH'_apply]; simp only [show ¬ (i : ℕ) < s - 1 by omega,
    show (i : ℕ) ≠ s - 1 by omega, show (i : ℕ) ≠ s + r by omega,
    show (i : ℕ) ≠ s by omega, hi2, ↓reduceDIte, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s ≤ (j : ℕ) by omega, show (j : ℕ) < s + r by omega, and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

/-- Row formula for `blockMatrixH'` at row `i = s + r + 1`. -/
theorem blockMatrixH'_row_sr1 {R : Type*} [Ring R] {n s r : ℕ} (hs : 1 ≤ s)
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s + r + 1) :
    blockMatrixH' R n s r D a' i j = if (j : ℕ) = s + r then 1 else 0 := by
  rw [blockMatrixH'_apply]; simp only [hi, show ¬ s + r + 1 < s - 1 by omega,
    show s + r + 1 ≠ s - 1 by omega, show s + r + 1 ≠ s + r by omega,
    show s + r + 1 ≠ s by omega, show ¬ s + r + 1 < s + r by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixH'` when `s + r + 1 < i`. -/
theorem blockMatrixH'_row_gt {R : Type*} [Ring R] {n s r : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {i j : Fin (n + 1)} (hi : s + r + 1 < (i : ℕ)) :
    blockMatrixH' R n s r D a' i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixH'_apply]; simp only [show ¬ (i : ℕ) < s - 1 by omega,
    show (i : ℕ) ≠ s - 1 by omega, show (i : ℕ) ≠ s + r by omega,
    show (i : ℕ) ≠ s by omega, show ¬ (i : ℕ) < s + r by omega,
    show (i : ℕ) ≠ s + r + 1 by omega, ↓reduceDIte, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s + r + 1 ≤ (j : ℕ) by omega, and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

/-- Column formula for `blockMatrixH'` when `s + r ≤ j` (with `r = 0 ∨ 2 ≤ r`). -/
theorem blockMatrixH'_col_ge {R : Type*} [Ring R] {n s r : ℕ} (hs : 1 ≤ s)
    (hr : r = 0 ∨ 2 ≤ r) {D : Matrix (Fin (s - 1)) (Fin (s - 1)) R} {a' : Fin (s - 1) → R}
    {x j : Fin (n + 1)} (hj : s + r ≤ (j : ℕ)) :
    blockMatrixH' R n s r D a' x j =
      if (x : ℕ) = s + r then if (j : ℕ) = s + r + 1 then 1 else 0
      else if (x : ℕ) = s + r + 1 then if (j : ℕ) = s + r then 1 else 0
      else if s + r + 1 < (x : ℕ) ∧ (x : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rcases lt_or_ge (x : ℕ) (s + r) with hx | hx
  · simp only [show (x : ℕ) ≠ s + r by omega, show (x : ℕ) ≠ s + r + 1 by omega,
      show ¬ (s + r + 1 < (x : ℕ) ∧ (x : ℕ) = (j : ℕ) + 1) by omega, ↓reduceIte]
    by_cases hx1 : (x : ℕ) < s - 1
    · rw [blockMatrixH'_row_lt hx1, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    · by_cases hx2 : (x : ℕ) = s - 1
      · rw [blockMatrixH'_row_sub hx2, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      · rcases hr with rfl | hr2
        · exfalso; omega
        · by_cases hx3 : (x : ℕ) = s
          · rw [blockMatrixH'_row_s hs (by omega) hx3, ite_eq_right_iff.mpr fun h ↦ by omega]
          · rw [blockMatrixH'_row_mid (by omega) hx, ite_eq_right_iff.mpr fun h ↦ by omega]
  · by_cases hx1 : (x : ℕ) = s + r
    · simp only [hx1, ↓reduceIte, blockMatrixH'_row_sr hs hx1]
      simp only [show (j : ℕ) ≠ s + r - 1 by omega, false_or]
    · by_cases hx2 : (x : ℕ) = s + r + 1
      · simp only [hx2, show s + r + 1 ≠ s + r by omega, ↓reduceIte,
          blockMatrixH'_row_sr1 hs hx2]
      · rw [blockMatrixH'_row_gt (by omega)]
        simp only [hx1, hx2, show s + r + 1 < (x : ℕ) by omega, true_and, ↓reduceIte]

/-- The unipotent transformation matrix `T_{H'}` (`Thesis.tex:228-236`) sending `H'_{s,r}` to
`H'_{s,r+2}` (and at `r = 0` serving as `T_7` sending `R'_s` to `H'_{s,2}`). -/
def blockTransTH' (R : Type*) [Ring R] (n s r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if i = j then 1
    else if (i : ℕ) = s + r + 1 ∧ (j : ℕ) = s + r + 3 then 1
    else if (i : ℕ) = s + r + 2 ∧ (j : ℕ) = s + r then -1 else 0

/-- Definitional unfolding of `blockTransTH'`. -/
theorem blockTransTH'_def (R : Type*) [Ring R] (n s r : ℕ) :
    blockTransTH' R n s r = Matrix.of fun (i j : Fin (n + 1)) ↦
      if i = j then 1
      else if (i : ℕ) = s + r + 1 ∧ (j : ℕ) = s + r + 3 then 1
      else if (i : ℕ) = s + r + 2 ∧ (j : ℕ) = s + r then -1 else 0 := by rfl

/-- Entry formula for `blockTransTH'`. -/
@[simp]
theorem blockTransTH'_apply (R : Type*) [Ring R] (n s r : ℕ) (i j : Fin (n + 1)) :
    blockTransTH' R n s r i j =
      if i = j then 1
      else if (i : ℕ) = s + r + 1 ∧ (j : ℕ) = s + r + 3 then 1
      else if (i : ℕ) = s + r + 2 ∧ (j : ℕ) = s + r then -1 else 0 := by rfl

private lemma blockTransTH'_eq_mul {k : Type*} [Field k] (n s r : ℕ) (hsr : s + r + 3 ≤ n) :
    let a₁ : Fin (n + 1) := ⟨s + r + 1, by omega⟩
    let b₁ : Fin (n + 1) := ⟨s + r + 3, by omega⟩
    let a₂ : Fin (n + 1) := ⟨s + r + 2, by omega⟩
    let b₂ : Fin (n + 1) := ⟨s + r, by omega⟩
    blockTransTH' k n s r =
      (singleShearGL (k := k) a₁ b₁
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a₁, b₁] at this; omega) (1 : k) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
      (singleShearGL (k := k) a₂ b₂
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a₂, b₂] at this; omega) (-1 : k) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
  intro a₁ b₁ a₂ b₂
  rw [coe_singleShearGL, coe_singleShearGL]
  rw [rowElemMat_mul_rowElemMat a₁ a₂ _ _ (by simp [a₂, b₁])]
  ext i j
  simp only [blockTransTH'_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Fin.ext_iff, a₁, b₁, a₂, b₂]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hi1 : (i : ℕ) = s + r + 1
    · simp [hi1]
    · by_cases hi2 : (i : ℕ) = s + r + 2
      · simp [hi2]
      · simp [hi1, hi2]
  · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp only [hij', ↓reduceIte, zero_add]
    by_cases hi1 : (i : ℕ) = s + r + 1
    · by_cases hj1 : (j : ℕ) = s + r + 3 <;> simp [hi1, hj1]
    · by_cases hi2 : (i : ℕ) = s + r + 2
      · by_cases hj2 : (j : ℕ) = s + r <;> simp [hi2, hj2]
      · simp [hi1, hi2]

/-- `det (blockTransTH' R n s r) = 1`. -/
theorem det_blockTransTH' (R : Type*) [CommRing R] (n s r : ℕ) :
    (blockTransTH' R n s r).det = 1 := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) = s + r + 1 ∧ (j : ℕ) = s + r + 3 then 1 else 0
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) = s + r + 2 ∧ (j : ℕ) = s + r then -1 else 0
  have heq : 1 + U + L = blockTransTH' R n s r := by
    ext i j; simp only [Matrix.add_apply, Matrix.one_apply, U, L, Matrix.of_apply,
      blockTransTH'_apply]
    by_cases hij : i = j
    · subst hij; simp [show ¬ ((i : ℕ) = s + r + 1 ∧ (i : ℕ) = s + r + 3) by omega,
        show ¬ ((i : ℕ) = s + r + 2 ∧ (i : ℕ) = s + r) by omega]
    · by_cases h1 : (i : ℕ) = s + r + 1 ∧ (j : ℕ) = s + r + 3
      · simp [hij, h1]
      · simp [hij, h1]
  rw [← heq]
  refine det_one_add_eq_one_of_strict_ul U L (fun i j hji ↦ ?_) (fun i j hij ↦ ?_) ?_
  · simp only [U, Matrix.of_apply]; split_ifs with h
    · exact absurd (Fin.lt_def.mpr (by omega) : i < j) hji.not_gt
    · rfl
  · simp only [L, Matrix.of_apply]; split_ifs with h
    · exact absurd (Fin.lt_def.mpr (by omega) : j < i) hij.not_gt
    · rfl
  · ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_; simp only [U, L, Matrix.of_apply]
    by_cases h1 : (i : ℕ) = s + r + 1 ∧ (x : ℕ) = s + r + 3
    · simp [h1]
    · simp [h1]

/-- `blockTransTH'` as an element of `GL (Fin (n + 1)) k`. -/
noncomputable def blockTransTH'GL (k : Type*) [Field k] (n s r : ℕ) : GL (Fin (n + 1)) k :=
  glOfDetEqOne (blockTransTH' k n s r) (det_blockTransTH' k n s r)

/-- Underlying matrix of `blockTransTH'GL`. -/
@[simp]
theorem coe_blockTransTH'GL (k : Type*) [Field k] (n s r : ℕ) :
    (blockTransTH'GL k n s r : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      blockTransTH' k n s r := by
  exact coe_glOfDetEqOne _ _

/-- Auxiliary form of **Lemma 2.5** ( `Thesis.tex:203-240, 403-411`) covering both
`r = 0` (`R'_s ~ H'_{s,2}`) and `2 ≤ r` (`H'_{s,r} ~ H'_{s,r+2}`). -/
theorem hermitianEquiv_blockMatrixH'_add_two_aux {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (e n s r : ℕ) (hs : 1 ≤ s) (hr : r = 0 ∨ 2 ≤ r)
    (hsr : s + r + 3 ≤ n) (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' : Fin (s - 1) → k) :
    HermitianEquiv (p ^ e) (blockMatrixH' k n s r D a')
      (blockMatrixH' k n s (r + 2) D a') := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  rw [hermitianEquiv_iff]; refine ⟨blockTransTH'GL k n s r, ?_⟩
  let a₁ : Fin (n + 1) := ⟨s + r + 1, by omega⟩
  let b₁ : Fin (n + 1) := ⟨s + r + 3, by omega⟩
  let a₂ : Fin (n + 1) := ⟨s + r + 2, by omega⟩
  let b₂ : Fin (n + 1) := ⟨s + r, by omega⟩
  have h1 : a₁ ≠ b₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [a₁, b₁] at this; omega
  have h2 : a₂ ≠ b₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [a₂, b₂] at this; omega
  let E₁ := singleShearGL a₁ b₁ h1 (1 : k)
  let E₂ := singleShearGL a₂ b₂ h2 (-1 : k)
  let H'₁ := blockMatrixH' k n s r D a'
  let H'₂ := blockMatrixH' k n s (r + 2) D a'
  let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    (E₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * H'₁ *
      frobMatrix (p ^ e) (E₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
  have hassoc : (blockTransTH'GL k n s r : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * H'₁ *
      frobMatrix (p ^ e) (blockTransTH'GL k n s r : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      (E₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * M₁ *
        frobMatrix (p ^ e) (E₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
    rw [coe_blockTransTH'GL, blockTransTH'_eq_mul n s r hsr, Matrix.transpose_mul,
      frobMatrix_mul p e]
    dsimp only [M₁, E₁, E₂, a₁, b₁, a₂, b₂]; simp only [Matrix.mul_assoc]
  rw [hassoc]
  have ha1_a1 : H'₁ a₁ a₁ = 0 := by
    dsimp only [H'₁]; rw [blockMatrixH'_row_sr1 hs (rfl : (a₁ : ℕ) = s + r + 1)]
    simp only [show (a₁ : ℕ) ≠ s + r by dsimp [a₁]; omega, ↓reduceIte]
  have ha1_y (y : Fin (n + 1)) : H'₁ a₁ y = if (y : ℕ) = s + r then 1 else 0 :=
    blockMatrixH'_row_sr1 hs (rfl : (a₁ : ℕ) = s + r + 1)
  have hx_a1 (x : Fin (n + 1)) :
      H'₁ x a₁ = if (x : ℕ) = s + r ∨ (x : ℕ) = s + r + 2 then 1 else 0 := by
    dsimp only [H'₁]
    rw [blockMatrixH'_col_ge hs hr (show s + r ≤ (a₁ : ℕ) by dsimp [a₁]; omega)]
    by_cases hxr : (x : ℕ) = s + r
    · simp only [hxr, true_or, show (a₁ : ℕ) = s + r + 1 from rfl, ↓reduceIte]
    · by_cases hxr2 : (x : ℕ) = s + r + 2
      · simp only [hxr2, show s + r + 2 ≠ s + r by omega,
          show s + r + 2 ≠ s + r + 1 by omega, show (a₁ : ℕ) + 1 = s + r + 2 from rfl,
          show s + r + 1 < s + r + 2 by omega, and_self, or_true, ↓reduceIte]
      · simp only [hxr, hxr2, or_self,
          show ¬ (s + r + 1 < (x : ℕ) ∧ (x : ℕ) = (a₁ : ℕ) + 1) by dsimp [a₁]; omega, ↓reduceIte]
        by_cases hx1 : (x : ℕ) = s + r + 1 <;>
          simp only [hx1, show (a₁ : ℕ) ≠ s + r by dsimp [a₁]; omega, ↓reduceIte]
  have hM1 (x y : Fin (n + 1)) : M₁ x y =
      H'₁ x y + (if (x : ℕ) = s + r + 3 then if (y : ℕ) = s + r then 1 else 0 else 0) +
        (if (y : ℕ) = s + r + 3 then
          if (x : ℕ) = s + r ∨ (x : ℕ) = s + r + 2 then 1 else 0 else 0) := by
    dsimp only [M₁, E₁]
    rw [singleShearGL_hermitianConj hq a₁ b₁ h1 1 H'₁ x y, one_pow, one_mul, mul_one, ha1_a1,
      mul_zero, ite_self, add_zero, ha1_y y, hx_a1 x]
    simp only [one_mul, show x = b₁ ↔ (x : ℕ) = s + r + 3 from Fin.ext_iff,
      show y = b₁ ↔ (y : ℕ) = s + r + 3 from Fin.ext_iff]
  have ha2_a2_H : H'₁ a₂ a₂ = 0 := by
    dsimp only [H'₁]; rw [blockMatrixH'_row_gt (show s + r + 1 < (a₂ : ℕ) by dsimp [a₂]; omega)]
    simp only [show (a₂ : ℕ) ≠ (a₂ : ℕ) + 1 by omega, ↓reduceIte]
  have ha2_y_H (y : Fin (n + 1)) : H'₁ a₂ y = if (y : ℕ) = s + r + 1 then 1 else 0 := by
    dsimp only [H'₁]; rw [blockMatrixH'_row_gt (show s + r + 1 < (a₂ : ℕ) by dsimp [a₂]; omega)]
    simp only [show (a₂ : ℕ) = (y : ℕ) + 1 ↔ (y : ℕ) = s + r + 1 by dsimp [a₂]; omega]
  have hx_a2_H (x : Fin (n + 1)) : H'₁ x a₂ = if (x : ℕ) = s + r + 3 then 1 else 0 := by
    dsimp only [H'₁]
    rw [blockMatrixH'_col_ge hs hr (show s + r ≤ (a₂ : ℕ) by dsimp [a₂]; omega)]
    simp only [show (a₂ : ℕ) ≠ s + r + 1 by dsimp [a₂]; omega,
      show (a₂ : ℕ) ≠ s + r by dsimp [a₂]; omega,
      show s + r + 1 < (x : ℕ) ∧ (x : ℕ) = (a₂ : ℕ) + 1 ↔ (x : ℕ) = s + r + 3 by
        dsimp [a₂]; omega, ↓reduceIte]
    by_cases hx1 : (x : ℕ) = s + r <;> by_cases hx2 : (x : ℕ) = s + r + 1 <;>
      simp [hx1, hx2]
  have ha2_a2 : M₁ a₂ a₂ = 0 := by rw [hM1, ha2_a2_H]; simp [a₂]
  have ha2_y (y : Fin (n + 1)) : M₁ a₂ y =
      (if (y : ℕ) = s + r + 1 then 1 else 0) + (if (y : ℕ) = s + r + 3 then 1 else 0) := by
    rw [hM1, ha2_y_H]; simp [a₂]
  have hx_a2 (x : Fin (n + 1)) : M₁ x a₂ = if (x : ℕ) = s + r + 3 then 1 else 0 := by
    rw [hM1, hx_a2_H]; simp [a₂]
  ext i j
  change ((E₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * M₁ *
    frobMatrix (p ^ e) (E₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) i j = H'₂ i j
  rw [singleShearGL_hermitianConj hq a₂ b₂ h2 (-1 : k) M₁ i j, neg_one_pow_pe p e,
    ha2_a2, mul_zero, ite_self, add_zero, ha2_y j, hx_a2 i, hM1 i j]
  have hnb2 : i ≠ b₂ ↔ (i : ℕ) ≠ s + r := by simp [b₂, Fin.ext_iff]
  have hjb2 : j = b₂ ↔ (j : ℕ) = s + r := by simp [b₂, Fin.ext_iff]
  rcases lt_or_ge (i : ℕ) (s + r) with hi_lt | hi_ge
  · simp only [hnb2.mpr (by omega), show (i : ℕ) ≠ s + r + 3 by omega, ↓reduceIte,
      show ¬ ((i : ℕ) = s + r ∨ (i : ℕ) = s + r + 2) by omega, add_zero, mul_zero, ite_self]
    dsimp only [H'₁, H'₂]
    by_cases hi1 : (i : ℕ) < s - 1
    · rw [blockMatrixH'_row_lt hi1, blockMatrixH'_row_lt hi1]
    · by_cases hi2 : (i : ℕ) = s - 1
      · rw [blockMatrixH'_row_sub hi2, blockMatrixH'_row_sub hi2]
      · rcases hr with rfl | hr2
        · exfalso; omega
        · by_cases hi3 : (i : ℕ) = s
          · rw [blockMatrixH'_row_s hs (by omega) hi3, blockMatrixH'_row_s hs (by omega) hi3]
          · rw [blockMatrixH'_row_mid (by omega) hi_lt,
              blockMatrixH'_row_mid (by omega) (show (i : ℕ) < s + (r + 2) by omega)]
  · rcases eq_or_ne (i : ℕ) (s + r) with hi5 | hi5
    · dsimp only [H'₁, H'₂]; rw [blockMatrixH'_row_sr hs hi5]
      rcases hr with rfl | hr2
      · rw [blockMatrixH'_row_s hs (by omega) hi5,
          ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hi5) h]
        simp only [hi5, ↓reduceIte, true_or, add_zero]
        by_cases hj1 : (j : ℕ) = s - 1
        · simp [hj1, show s - 1 ≠ s + 1 by omega, show s - 1 ≠ s + 3 by omega]
        · by_cases hj2 : (j : ℕ) = s + 1
          · simp [hj2, show s + 1 ≠ s - 1 by omega]
          · by_cases hj3 : (j : ℕ) = s + 3
            · simp [hj3, show s + 3 ≠ s - 1 by omega]
            · simp [hj1, hj2, hj3]
      · rw [blockMatrixH'_row_mid (show s < (i : ℕ) by omega)
          (show (i : ℕ) < s + (r + 2) by omega), hi5,
          ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hi5) h]
        simp only [show s + r ≠ s + r + 3 by omega, ↓reduceIte, true_or, mul_zero,
          add_zero, ite_self]
        by_cases hj1 : (j : ℕ) = s + r - 1
        · simp [hj1, show s + r - 1 ≠ s + r + 1 by omega, show s + r - 1 ≠ s + r + 3 by omega,
            show (s + r - 1) + 1 = s + r by omega]
        · by_cases hj2 : (j : ℕ) = s + r + 1
          · simp [hj2, show s + r + 1 ≠ s + r - 1 by omega,
              show s + r ≠ (s + r + 1) + 1 by omega]
          · by_cases hj3 : (j : ℕ) = s + r + 3
            · simp [hj3, show s + r + 3 ≠ s + r - 1 by omega,
                show s + r ≠ (s + r + 3) + 1 by omega]
            · simp [hj1, hj2, hj3, show s + r ≠ (j : ℕ) + 1 by omega]
    · rcases eq_or_ne (i : ℕ) (s + r + 1) with hi6 | hi6
      · simp only [hnb2.mpr hi5, hi6, ↓reduceIte, show s + r + 1 ≠ s + r + 3 by omega,
          show ¬ (s + r + 1 = s + r ∨ s + r + 1 = s + r + 2) by omega, mul_zero, add_zero,
          ite_self]
        dsimp only [H'₁, H'₂]
        rw [blockMatrixH'_row_sr1 hs hi6, blockMatrixH'_row_mid (show s < (i : ℕ) by omega)
          (show (i : ℕ) < s + (r + 2) by omega), hi6]
        simp [eq_comm]
      · rcases eq_or_ne (i : ℕ) (s + r + 2) with hi7 | hi7
        · simp only [hnb2.mpr hi5, hi7, ↓reduceIte, show s + r + 2 ≠ s + r + 3 by omega,
            mul_zero, add_zero, ite_self]
          dsimp only [H'₁, H'₂]
          rw [blockMatrixH'_row_gt (by omega),
            blockMatrixH'_row_sr hs (show (i : ℕ) = s + (r + 2) by omega), hi7]
          by_cases hj1 : (j : ℕ) = s + r + 1
          · simp [hj1, show s + (r + 2) - 1 = s + r + 1 by omega]
          · by_cases hj3 : (j : ℕ) = s + r + 3
            · simp [hj3, show s + (r + 2) + 1 = s + r + 3 by omega]
            · simp [hj1, hj3, show s + r + 2 ≠ (j : ℕ) + 1 by omega,
                show s + (r + 2) - 1 = s + r + 1 by omega,
                show s + (r + 2) + 1 = s + r + 3 by omega]
        · rcases eq_or_ne (i : ℕ) (s + r + 3) with hi8 | hi8
          · simp only [hnb2.mpr hi5, hi8, ↓reduceIte,
              show ¬ (s + r + 3 = s + r ∨ s + r + 3 = s + r + 2) by omega, add_zero]
            dsimp only [H'₁, H'₂]
            rw [blockMatrixH'_row_gt (by omega),
              blockMatrixH'_row_sr1 hs (show (i : ℕ) = s + (r + 2) + 1 by omega), hi8]
            by_cases hj1 : (j : ℕ) = s + r
            · simp [hj1, hjb2]
            · by_cases hj2 : (j : ℕ) = s + r + 2
              · simp [hj2, hjb2, show s + (r + 2) = s + r + 2 by omega]
              · simp [hj1, hj2, hjb2, show s + r + 3 ≠ (j : ℕ) + 1 by omega,
                  show s + (r + 2) = s + r + 2 by omega]
          · simp only [hnb2.mpr hi5, hi8, ↓reduceIte,
              show ¬ ((i : ℕ) = s + r ∨ (i : ℕ) = s + r + 2) by omega, add_zero,
              mul_zero, ite_self]
            dsimp only [H'₁, H'₂]
            rw [blockMatrixH'_row_gt (by omega),
              blockMatrixH'_row_gt (show s + (r + 2) + 1 < (i : ℕ) by omega)]

/-- **Lemma 2.5** ( `Thesis.tex:203-240`): for `1 ≤ s`, `2 ≤ r`, `s + r + 3 ≤ n`,
`H'_{s,r} ~ H'_{s,r+2}`. -/
theorem hermitianEquiv_blockMatrixH'_add_two {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e n s r : ℕ) (hs : 1 ≤ s) (hr : 2 ≤ r) (hsr : s + r + 3 ≤ n)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' : Fin (s - 1) → k) :
    HermitianEquiv (p ^ e) (blockMatrixH' k n s r D a')
      (blockMatrixH' k n s (r + 2) D a') :=
  hermitianEquiv_blockMatrixH'_add_two_aux p e n s r hs (Or.inr hr) hsr D a'

end BlockMatrixHPrime

end Papers.arxiv_1604_01936
