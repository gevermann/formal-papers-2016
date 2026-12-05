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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1604_01936.FermatEquiv

/-!
# Matrix Block Families and Congruence Helpers (`arXiv:1604.01936`, §2 Lemma 2.2 & Remark 2.3)

This module formalizes elementary matrix congruence helpers (`rowElemMat`, `rowElemGL`,
`singleShearGL`, `swapGL`, `diagGL`) and the intermediate block matrices $G_{s,r}$ (`blockMatrixG`)
with unipotent transformation $T_G$ (`blockTransTG`) from §2 (`Thesis.tex:125-168`) of Thanh Hoai
Hoang, *"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.zero_pow_pe`, `Papers.arxiv_1604_01936.neg_one_pow_pe`,
  `Papers.arxiv_1604_01936.neg_pow_pe`, `Papers.arxiv_1604_01936.glOfDetEqOne`,
  `Papers.arxiv_1604_01936.rowElemMat`, `Papers.arxiv_1604_01936.rowElemGL`,
  `Papers.arxiv_1604_01936.singleShearGL`, `Papers.arxiv_1604_01936.swapGL`,
  `Papers.arxiv_1604_01936.diagGL`:
  Frobenius power identities, elementary `GL` constructions, and Hermitian-congruence formulas.
- `Papers.arxiv_1604_01936.blockMatrixG`, `Papers.arxiv_1604_01936.blockTransTG`,
  `Papers.arxiv_1604_01936.blockTransTGGL`,
  `Papers.arxiv_1604_01936.hermitianEquiv_blockMatrixG_add_two`:
  the intermediate block matrices $G_{s,r}$, unipotent step $T_G$, and Lemma 2.2
  (`G_{s,r} ~ G_{s,r+2}`).
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix

section Helpers

/-- Raising `0` to `p ^ e` gives `0` when `p` is prime. -/
theorem zero_pow_pe {k : Type*} [Ring k] (p : ℕ) [Fact p.Prime] (e : ℕ) :
    (0 : k) ^ (p ^ e) = 0 :=
  zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)

/-- Raising `-1` to `p ^ e` in characteristic `p` gives `-1`. -/
theorem neg_one_pow_pe {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) : (-1 : k) ^ (p ^ e) = -1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hneg : (-1 : k) = 1 := by
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two]
      simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 2
    rw [hneg, one_pow]
  · exact ((Fact.out : p.Prime).odd_of_ne_two hp2).pow.neg_one_pow

/-- Negation commutes with `(· ^ (p ^ e))` in characteristic `p`. -/
theorem neg_pow_pe {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) (x : k) : (-x) ^ (p ^ e) = -(x ^ (p ^ e)) := by
  rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_pe p e, neg_one_mul]

/-- Determinant of `1 + U + L` is `1` when `U` is strictly upper triangular, `L` is strictly
lower triangular, and `U * L = 0`. -/
theorem det_one_add_eq_one_of_strict_ul {R : Type*} [CommRing R] {m : ℕ}
    (U L : Matrix (Fin m) (Fin m) R)
    (hU : ∀ i j : Fin m, j ≤ i → U i j = 0)
    (hL : ∀ i j : Fin m, i ≤ j → L i j = 0) (hUL : U * L = 0) : (1 + U + L).det = 1 := by
  have h1U : (1 + U).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j (hji : j < i) ↦ by simp [hji.ne', hU i j hji.le]]
    simp [fun i ↦ hU i i le_rfl]
  have h1L : (1 + L).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (1 + L) fun i j (hij : i < j) ↦ by
      simp [hij.ne, hL i j hij.le]]
    simp [fun i ↦ hL i i le_rfl]
  have hmul : (1 + U) * (1 + L) = 1 + U + L := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hUL, add_zero]
  rw [← hmul, Matrix.det_mul, h1U, h1L, mul_one]

/-- Construct an element of `GL (Fin m) k` from a matrix of determinant `1`. -/
noncomputable def glOfDetEqOne {k : Type*} [Field k] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) k) (hM : M.det = 1) : GL (Fin m) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hM]; exact one_ne_zero)

/-- Definitional unfolding of `glOfDetEqOne`. -/
theorem glOfDetEqOne_def {k : Type*} [Field k] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) k) (hM : M.det = 1) :
    glOfDetEqOne M hM =
      Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hM]; exact one_ne_zero) := by rfl

/-- Underlying matrix of `glOfDetEqOne`. -/
@[simp]
theorem coe_glOfDetEqOne {k : Type*} [Field k] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) k) (hM : M.det = 1) :
    (glOfDetEqOne M hM : Matrix (Fin m) (Fin m) k) = M := by rfl

/-- Entrywise expansion of Hermitian congruence `Tᵀ * A * T^(q)`. -/
theorem hermitianConj_apply {R : Type*} [CommRing R] {m : ℕ} (q : ℕ)
    (T A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (Tᵀ * A * frobMatrix q T) i j =
      ∑ x : Fin m, T x i * ∑ y : Fin m, A x y * T y j ^ q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Sum over `Fin m` of a function supported on `{i, a}` with `i ≠ a`. -/
theorem sum_add_single {R : Type*} [AddCommMonoid R] {m : ℕ} {i a : Fin m} (hia : i ≠ a)
    (f : Fin m → R) (hf : ∀ x : Fin m, x ≠ i → x ≠ a → f x = 0) :
    ∑ x : Fin m, f x = f i + f a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hia.symm, Finset.mem_univ a⟩),
    Finset.sum_eq_zero fun x hx ↦ ?_, add_zero]
  rw [Finset.mem_erase, Finset.mem_erase] at hx; exact hf x hx.2.1 hx.1

/-- Sum over `Fin (n + 1)` restricted to indices `< s` equals the sum over `Fin s`. -/
theorem sum_fin_lt_eq {R : Type*} [AddCommMonoid R] {n s : ℕ} (hs : s ≤ n + 1)
    (f : Fin s → R) :
    (∑ x : Fin (n + 1), if hx : (x : ℕ) < s then f ⟨x, hx⟩ else 0) = ∑ m : Fin s, f m := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun x : Fin (n + 1) ↦ (x : ℕ) < s) Finset.univ)]
  · refine (Finset.sum_bij (i := fun m _ ↦ Fin.castLE hs m)
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun m _ ↦ by simp [m.isLt])).symm
  · intro x _ hx; rw [Finset.mem_filter, not_and] at hx; simp [hx (Finset.mem_univ x)]

/-- Elementary row-shear matrix `1 + e_a c` modifying row `a` by `c`. -/
noncomputable def rowElemMat {R : Type*} [Ring R] {m : ℕ} (a : Fin m) (c : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  1 + Matrix.of fun i j ↦ if i = a then c j else 0

/-- Definitional unfolding of `rowElemMat`. -/
theorem rowElemMat_def {R : Type*} [Ring R] {m : ℕ} (a : Fin m) (c : Fin m → R) :
    rowElemMat a c = 1 + Matrix.of fun i j ↦ if i = a then c j else 0 := by rfl

/-- Entry formula for `rowElemMat`. -/
@[simp]
theorem rowElemMat_apply {R : Type*} [Ring R] {m : ℕ} (a : Fin m) (c : Fin m → R)
    (i j : Fin m) :
    rowElemMat a c i j = (if i = j then 1 else 0) + (if i = a then c j else 0) := by
  simp [rowElemMat, Matrix.one_apply]

/-- Product of two disjoint elementary row-shear matrices (`c₁ a₂ = 0`). -/
theorem rowElemMat_mul_rowElemMat {R : Type*} [CommRing R] {m : ℕ}
    (a₁ a₂ : Fin m) (c₁ c₂ : Fin m → R) (h12 : c₁ a₂ = 0) :
    rowElemMat a₁ c₁ * rowElemMat a₂ c₂ =
      1 + Matrix.of fun i j ↦ (if i = a₁ then c₁ j else 0) + (if i = a₂ then c₂ j else 0) := by
  let M₁ : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ if i = a₁ then c₁ j else 0
  let M₂ : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ if i = a₂ then c₂ j else 0
  have hM : M₁ * M₂ = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxa : x = a₂ <;> simp [M₁, M₂, hxa, h12]
  rw [rowElemMat_def, rowElemMat_def]
  change (1 + M₁) * (1 + M₂) = 1 + (M₁ + M₂)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hM, add_zero, add_assoc]

/-- Determinant of `rowElemMat a c` is `1` when `c a = 0`. -/
theorem det_rowElemMat {R : Type*} [CommRing R] {m : ℕ} (a : Fin m) (c : Fin m → R)
    (hca : c a = 0) : (rowElemMat a c).det = 1 := by
  let U : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ if i = a ∧ i < j then c j else 0
  let L : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ if i = a ∧ j < i then c j else 0
  have heq : 1 + U + L = rowElemMat a c := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, U, L, Matrix.of_apply, rowElemMat_apply]
    by_cases hia : i = a
    · subst hia; rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp [hca]
      · simp [h, h.ne', h.not_gt]
    · simp [hia]
  rw [← heq]
  refine det_one_add_eq_one_of_strict_ul U L (fun i j hji ↦ ?_) (fun i j hij ↦ ?_) ?_
  · simp only [U, Matrix.of_apply]; split_ifs with h
    · exact absurd h.2 hji.not_gt
    · rfl
  · simp only [L, Matrix.of_apply]; split_ifs with h
    · exact absurd h.2 hij.not_gt
    · rfl
  · ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [U, L, Matrix.of_apply]
    by_cases hix : i = a ∧ i < x
    · simp [hix, show ¬ (x = a ∧ j < x) from fun h ↦ hix.2.ne' (h.1.trans hix.1.symm)]
    · simp [hix]

/-- `rowElemMat a c` as an element of `GL (Fin m) k` when `c a = 0`. -/
noncomputable def rowElemGL {k : Type*} [Field k] {m : ℕ} (a : Fin m) (c : Fin m → k)
    (hca : c a = 0) : GL (Fin m) k :=
  glOfDetEqOne (rowElemMat a c) (det_rowElemMat a c hca)

/-- Definitional unfolding of `rowElemGL`. -/
theorem rowElemGL_def {k : Type*} [Field k] {m : ℕ} (a : Fin m) (c : Fin m → k)
    (hca : c a = 0) :
    rowElemGL a c hca = glOfDetEqOne (rowElemMat a c) (det_rowElemMat a c hca) := by rfl

/-- Underlying matrix of `rowElemGL`. -/
@[simp]
theorem coe_rowElemGL {k : Type*} [Field k] {m : ℕ} (a : Fin m) (c : Fin m → k)
    (hca : c a = 0) : (rowElemGL a c hca : Matrix (Fin m) (Fin m) k) = rowElemMat a c := by
  rfl

private lemma sum_mul_rowElemMat_pow {R : Type*} [CommRing R] {q m : ℕ} (hq : 0 < q)
    (a : Fin m) (c : Fin m → R) (hca : c a = 0) (j : Fin m) (f : Fin m → R) :
    ∑ y : Fin m, f y * rowElemMat a c y j ^ q = f j + c j ^ q * f a := by
  by_cases hja : j = a
  · subst hja; rw [Finset.sum_eq_single j]
    · simp [rowElemMat_apply, hca, one_pow, zero_pow hq.ne']
    · intro y _ hya; simp [rowElemMat_apply, hya, zero_pow hq.ne']
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  · rw [sum_add_single hja]
    · simp [rowElemMat_apply, hja, Ne.symm hja, one_pow, mul_comm]
    · intro y hyj hya; simp [rowElemMat_apply, hyj, hya, zero_pow hq.ne']

/-- Entrywise effect of Hermitian congruence by `rowElemMat a c`. -/
theorem rowElemMat_hermitianConj {R : Type*} [CommRing R] {q m : ℕ} (hq : 0 < q)
    (a : Fin m) (c : Fin m → R) (hca : c a = 0) (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    ((rowElemMat a c)ᵀ * A * frobMatrix q (rowElemMat a c)) i j =
      A i j + c i * A a j + c j ^ q * A i a + c i * c j ^ q * A a a := by
  rw [hermitianConj_apply]
  have hy (x : Fin m) : ∑ y : Fin m, A x y * rowElemMat a c y j ^ q = A x j + c j ^ q * A x a :=
    sum_mul_rowElemMat_pow hq a c hca j (A x)
  simp_rw [hy, mul_comm (rowElemMat a c _ i)]
  have hx := sum_mul_rowElemMat_pow (q := 1) Nat.one_pos a c hca i
    fun x ↦ A x j + c j ^ q * A x a
  simp only [pow_one] at hx; rw [hx]; ring

/-- Elementary single-entry shear matrix `1 + v E_{a, b}` in `GL (Fin m) k` for `a ≠ b`. -/
noncomputable def singleShearGL {k : Type*} [Field k] {m : ℕ} (a b : Fin m)
    (hab : a ≠ b) (v : k) : GL (Fin m) k :=
  rowElemGL a (fun j ↦ if j = b then v else 0) (ite_eq_right_iff.mpr fun h ↦ (hab h).elim)

/-- Definitional unfolding of `singleShearGL`. -/
theorem singleShearGL_def {k : Type*} [Field k] {m : ℕ} (a b : Fin m)
    (hab : a ≠ b) (v : k) :
    singleShearGL a b hab v =
      rowElemGL a (fun j ↦ if j = b then v else 0)
        (ite_eq_right_iff.mpr fun h ↦ (hab h).elim) := by rfl

/-- Underlying matrix of `singleShearGL`. -/
@[simp]
theorem coe_singleShearGL {k : Type*} [Field k] {m : ℕ} (a b : Fin m)
    (hab : a ≠ b) (v : k) :
    (singleShearGL a b hab v : Matrix (Fin m) (Fin m) k) =
      rowElemMat a (fun j ↦ if j = b then v else 0) := by rfl

/-- Entrywise effect of Hermitian congruence by `singleShearGL a b hab v`. -/
theorem singleShearGL_hermitianConj {k : Type*} [Field k] {q m : ℕ} (hq : 0 < q)
    (a b : Fin m) (hab : a ≠ b) (v : k) (A : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    (((singleShearGL a b hab v : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)ᵀ * A *
        frobMatrix q ((singleShearGL a b hab v : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)) i j =
      A i j + (if i = b then v * A a j else 0) + (if j = b then v ^ q * A i a else 0) +
        (if i = b ∧ j = b then v * v ^ q * A a a else 0) := by
  rw [coe_singleShearGL,
    rowElemMat_hermitianConj hq a _ (ite_eq_right_iff.mpr fun h ↦ (hab h).elim)]
  by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj, zero_pow hq.ne']

/-- Permutation matrix in `GL (Fin m) k` swapping indices `a` and `b`. -/
noncomputable def swapGL {k : Type*} [Field k] {m : ℕ} (a b : Fin m) :
    GL (Fin m) k := by
  let τ : Equiv.Perm (Fin m) := Equiv.swap a b
  let M : Matrix (Fin m) (Fin m) k := Matrix.of fun i j ↦ if i = τ j then 1 else 0
  have hMM : M * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : ∑ x : Fin m, (if i = τ x then (1 : k) else 0) * (if x = τ j then 1 else 0) =
        if i = τ (τ j) then 1 else 0 := by
      rw [Finset.sum_eq_single (τ j)]
      · simp
      · intro x _ hx; simp [hx]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    simp only [M, Matrix.of_apply, hmul, Equiv.swap_apply_self, τ]
  exact ⟨M, M, hMM, hMM⟩

/-- Matrix underlying `swapGL`. -/
theorem coe_swapGL_def {k : Type*} [Field k] {m : ℕ} (a b : Fin m) :
    (swapGL (k := k) a b : Matrix (Fin m) (Fin m) k) =
      Matrix.of fun i j ↦ if i = Equiv.swap a b j then 1 else 0 := by rfl

/-- Entry formula for the matrix underlying `swapGL`. -/
@[simp]
theorem coe_swapGL {k : Type*} [Field k] {m : ℕ} (a b i j : Fin m) :
    (swapGL (k := k) a b : Matrix (Fin m) (Fin m) k) i j =
      if i = Equiv.swap a b j then 1 else 0 := by rfl

/-- Hermitian congruence by `swapGL a b` swaps both row and column indices via `Equiv.swap a b`. -/
theorem swapGL_hermitianConj {k : Type*} [Field k] {m : ℕ} (q : ℕ) (hq : 0 < q)
    (a b : Fin m) (A : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    (((swapGL (k := k) a b : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)ᵀ * A *
        frobMatrix q ((swapGL (k := k) a b : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)) i j =
      A (Equiv.swap a b i) (Equiv.swap a b j) := by
  let τ := Equiv.swap a b
  rw [hermitianConj_apply]
  have hy (x : Fin m) : ∑ y : Fin m,
      A x y * ((swapGL (k := k) a b : Matrix (Fin m) (Fin m) k) y j) ^ q = A x (τ j) := by
    rw [Finset.sum_eq_single (τ j)]
    · simp [coe_swapGL, τ, one_pow]
    · intro y _ hyj; simp [coe_swapGL, τ, hyj, zero_pow hq.ne']
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  simp_rw [hy]; rw [Finset.sum_eq_single (τ i)]
  · simp [coe_swapGL, τ]
  · intro x _ hxi; simp [coe_swapGL, τ, hxi]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

/-- Invertible diagonal matrix `Matrix.diagonal d` in `GL (Fin m) k` when every `d i ≠ 0`. -/
noncomputable def diagGL {k : Type*} [Field k] {m : ℕ} (d : Fin m → k)
    (hd : ∀ i, d i ≠ 0) : GL (Fin m) k :=
  ⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹),
    by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hd],
    by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hd]⟩

/-- Matrix underlying `diagGL`. -/
@[simp]
theorem coe_diagGL {k : Type*} [Field k] {m : ℕ} (d : Fin m → k)
    (hd : ∀ i, d i ≠ 0) :
    (diagGL d hd : Matrix (Fin m) (Fin m) k) = Matrix.diagonal d := by rfl

/-- Entry formula for the matrix underlying `diagGL`. -/
theorem coe_diagGL_apply {k : Type*} [Field k] {m : ℕ} (d : Fin m → k)
    (hd : ∀ i, d i ≠ 0) (i j : Fin m) :
    (diagGL d hd : Matrix (Fin m) (Fin m) k) i j = if i = j then d i else 0 := by
  rw [coe_diagGL, Matrix.diagonal_apply]

/-- Hermitian congruence by `diagGL d hd` scales `(i, j)` by `d i * d j ^ q`. -/
theorem diagGL_hermitianConj {k : Type*} [Field k] {m : ℕ} (q : ℕ) (hq : 0 < q)
    (d : Fin m → k) (hd : ∀ i, d i ≠ 0) (A : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    (((diagGL d hd : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)ᵀ * A *
        frobMatrix q ((diagGL d hd : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)) i j =
      d i * A i j * d j ^ q := by
  rw [coe_diagGL, Matrix.diagonal_transpose, frobMatrix_diagonal hq]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  simp [mul_assoc]

end Helpers

section BlockMatrixG

/-- The intermediate `(n + 1) × (n + 1)` block matrix `G_{s,r}` (`Thesis.tex:127-147`) used in
Lemma 2.2 and Lemma 2.7. -/
def blockMatrixG (R : Type*) [Zero R] [One R] (n s r : ℕ) (a : Fin s → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) < s then (if i = j then 1 else 0)
    else if (i : ℕ) < s + r then
      if s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    else if (i : ℕ) = s + r then
      if hj : (j : ℕ) < s then a ⟨j, hj⟩ else if 0 < r ∧ (j : ℕ) + 1 = s + r then 1 else 0
    else if s + r ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `blockMatrixG`. -/
theorem blockMatrixG_def (R : Type*) [Zero R] [One R] (n s r : ℕ) (a : Fin s → R) :
    blockMatrixG R n s r a = Matrix.of fun (i j : Fin (n + 1)) ↦
      if (i : ℕ) < s then (if i = j then 1 else 0)
      else if (i : ℕ) < s + r then
        if s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = s + r then
        if hj : (j : ℕ) < s then a ⟨j, hj⟩ else if 0 < r ∧ (j : ℕ) + 1 = s + r then 1 else 0
      else if s + r ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `blockMatrixG`. -/
@[simp]
theorem blockMatrixG_apply (R : Type*) [Zero R] [One R] (n s r : ℕ) (a : Fin s → R)
    (i j : Fin (n + 1)) :
    blockMatrixG R n s r a i j =
      if (i : ℕ) < s then (if i = j then 1 else 0)
      else if (i : ℕ) < s + r then
        if s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = s + r then
        if hj : (j : ℕ) < s then a ⟨j, hj⟩ else if 0 < r ∧ (j : ℕ) + 1 = s + r then 1 else 0
      else if s + r ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Row formula for `blockMatrixG` when `i < s`. -/
theorem blockMatrixG_row_lt {R : Type*} [Zero R] [One R] {n s r : ℕ} {a : Fin s → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) < s) :
    blockMatrixG R n s r a i j = if i = j then 1 else 0 := by
  rw [blockMatrixG_apply]; simp only [hi, ↓reduceIte]

/-- Row formula for `blockMatrixG` when `s ≤ i < s + r`. -/
theorem blockMatrixG_row_mid {R : Type*} [Zero R] [One R] {n s r : ℕ} {a : Fin s → R}
    {i j : Fin (n + 1)} (hi1 : s ≤ (i : ℕ)) (hi2 : (i : ℕ) < s + r) :
    blockMatrixG R n s r a i j = if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixG_apply]; simp only [show ¬ (i : ℕ) < s by omega, hi2, ↓reduceIte]
  by_cases h : s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
  · simp only [h.1, h.2, show (j : ℕ) < s + r by omega, and_self, ↓reduceIte]
  · simp only [show ¬ (s ≤ (j : ℕ) ∧ (j : ℕ) < s + r ∧ (i : ℕ) = (j : ℕ) + 1) from
      fun h' ↦ h ⟨h'.1, h'.2.2⟩, h, ↓reduceIte]

/-- Row formula for `blockMatrixG` at row `i = s + r`. -/
theorem blockMatrixG_row_eq {R : Type*} [Zero R] [One R] {n s r : ℕ} {a : Fin s → R}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s + r) :
    blockMatrixG R n s r a i j =
      if hj : (j : ℕ) < s then a ⟨j, hj⟩ else if 0 < r ∧ (j : ℕ) + 1 = s + r then 1 else 0 := by
  rw [blockMatrixG_apply]
  simp only [hi, show ¬ s + r < s by omega, show ¬ s + r < s + r by omega, ↓reduceIte]

/-- Row formula for `blockMatrixG` when `s + r < i`. -/
theorem blockMatrixG_row_gt {R : Type*} [Zero R] [One R] {n s r : ℕ} {a : Fin s → R}
    {i j : Fin (n + 1)} (hi : s + r < (i : ℕ)) :
    blockMatrixG R n s r a i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixG_apply]
  simp only [show ¬ (i : ℕ) < s by omega, show ¬ (i : ℕ) < s + r by omega,
    show (i : ℕ) ≠ s + r by omega, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s + r ≤ (j : ℕ) by omega, and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

/-- Column formula for `blockMatrixG` when `j < s`. -/
theorem blockMatrixG_col_lt {R : Type*} [Zero R] [One R] {n s r : ℕ} {a : Fin s → R}
    {x j : Fin (n + 1)} (hj : (j : ℕ) < s) :
    blockMatrixG R n s r a x j =
      if (x : ℕ) = j then 1 else if (x : ℕ) = s + r then a ⟨j, hj⟩ else 0 := by
  rcases lt_or_ge (x : ℕ) s with hx | hx
  · rw [blockMatrixG_row_lt hx]
    by_cases hxj : (x : ℕ) = j
    · simp only [show x = j from Fin.ext hxj, ↓reduceIte]
    · simp only [show x ≠ j from fun h ↦ hxj (congrArg Fin.val h), hxj,
        show (x : ℕ) ≠ s + r by omega, ↓reduceIte]
  · by_cases hx1 : (x : ℕ) < s + r
    · rw [blockMatrixG_row_mid hx hx1]
      simp only [show ¬ s ≤ (j : ℕ) by omega, false_and, show (x : ℕ) ≠ j by omega,
        show (x : ℕ) ≠ s + r by omega, ↓reduceIte]
    · by_cases hx2 : (x : ℕ) = s + r
      · rw [blockMatrixG_row_eq hx2]
        simp only [hj, hx2, show s + r ≠ (j : ℕ) by omega, ↓reduceDIte, ↓reduceIte]
      · rw [blockMatrixG_row_gt (by omega)]
        simp only [show (x : ℕ) ≠ (j : ℕ) + 1 by omega, show (x : ℕ) ≠ j by omega,
          show (x : ℕ) ≠ s + r by omega, ↓reduceIte]

/-- Column formula for `blockMatrixG` when `s + r ≤ j`. -/
theorem blockMatrixG_col_ge {R : Type*} [Zero R] [One R] {n s r : ℕ} {a : Fin s → R}
    {x j : Fin (n + 1)} (hj : s + r ≤ (j : ℕ)) :
    blockMatrixG R n s r a x j = if (x : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rcases lt_or_ge (x : ℕ) s with hx | hx
  · rw [blockMatrixG_row_lt hx]
    simp only [show x ≠ j from fun h ↦ by subst h; omega, show (x : ℕ) ≠ (j : ℕ) + 1 by omega,
      ↓reduceIte]
  · by_cases hx1 : (x : ℕ) < s + r
    · rw [blockMatrixG_row_mid hx hx1]
      simp only [show (x : ℕ) ≠ (j : ℕ) + 1 by omega, and_false, ↓reduceIte]
    · by_cases hx2 : (x : ℕ) = s + r
      · rw [blockMatrixG_row_eq hx2]
        simp only [show ¬ (j : ℕ) < s by omega, show (j : ℕ) + 1 ≠ s + r by omega,
          show (x : ℕ) ≠ (j : ℕ) + 1 by omega, and_false, ↓reduceDIte, ↓reduceIte]
      · exact blockMatrixG_row_gt (by omega)

/-- When `r = n - s + 1` (with `s ≤ n`), `blockMatrixG` equals `normalFormMatrix` (`W_s`,
Remark 2.3, `Thesis.tex:167`). -/
theorem blockMatrixG_self (R : Type*) [Zero R] [One R] {n s : ℕ} (hs : s ≤ n) (a : Fin s → R) :
    blockMatrixG R n s (n - s + 1) a = normalFormMatrix R n s := by
  ext i j; rw [blockMatrixG_apply, normalFormMatrix_apply]
  by_cases his : (i : ℕ) < s
  · simp only [his, ↓reduceIte]
  · simp only [his, show (i : ℕ) < s + (n - s + 1) by omega,
      show (j : ℕ) < s + (n - s + 1) by omega, ↓reduceIte, true_and]

/-- The unipotent transformation matrix `T_G` (`Thesis.tex:155-161`) sending `G_{s,r}` to
`G_{s,r+2}`. -/
def blockTransTG (R : Type*) [Ring R] (q n s r : ℕ) (a : Fin s → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if i = j then 1
    else if hi : (i : ℕ) < s ∧ (j : ℕ) = s + r then -a ⟨i, hi.1⟩
    else if hj : (i : ℕ) = s + r + 1 ∧ (j : ℕ) < s then a ⟨j, hj.2⟩ ^ q else 0

/-- Definitional unfolding of `blockTransTG`. -/
theorem blockTransTG_def (R : Type*) [Ring R] (q n s r : ℕ) (a : Fin s → R) :
    blockTransTG R q n s r a = Matrix.of fun (i j : Fin (n + 1)) ↦
      if i = j then 1
      else if hi : (i : ℕ) < s ∧ (j : ℕ) = s + r then -a ⟨i, hi.1⟩
      else if hj : (i : ℕ) = s + r + 1 ∧ (j : ℕ) < s then a ⟨j, hj.2⟩ ^ q else 0 := by rfl

/-- Entry formula for `blockTransTG`. -/
@[simp]
theorem blockTransTG_apply (R : Type*) [Ring R] (q n s r : ℕ) (a : Fin s → R)
    (i j : Fin (n + 1)) :
    blockTransTG R q n s r a i j =
      if i = j then 1
      else if hi : (i : ℕ) < s ∧ (j : ℕ) = s + r then -a ⟨i, hi.1⟩
      else if hj : (i : ℕ) = s + r + 1 ∧ (j : ℕ) < s then a ⟨j, hj.2⟩ ^ q else 0 := by rfl

/-- `det (blockTransTG R q n s r a) = 1`. -/
theorem det_blockTransTG (R : Type*) [CommRing R] (q n s r : ℕ) (a : Fin s → R) :
    (blockTransTG R q n s r a).det = 1 := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < s ∧ (j : ℕ) = s + r then -a ⟨i, hi.1⟩ else 0
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun (i j : Fin (n + 1)) ↦
    if hj : (i : ℕ) = s + r + 1 ∧ (j : ℕ) < s then a ⟨j, hj.2⟩ ^ q else 0
  have heq : 1 + U + L = blockTransTG R q n s r a := by
    ext i j; simp only [Matrix.add_apply, Matrix.one_apply, U, L, Matrix.of_apply,
      blockTransTG_apply]
    by_cases hij : i = j
    · subst hij; simp [show ¬ ((i : ℕ) < s ∧ (i : ℕ) = s + r) by omega,
        show ¬ ((i : ℕ) = s + r + 1 ∧ (i : ℕ) < s) by omega]
    · by_cases h1 : (i : ℕ) < s ∧ (j : ℕ) = s + r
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
    by_cases h1 : (i : ℕ) < s ∧ (x : ℕ) = s + r
    · simp [h1]
    · simp [h1]

/-- `blockTransTG` as an element of `GL (Fin (n + 1)) k`. -/
noncomputable def blockTransTGGL (k : Type*) [Field k] (q n s r : ℕ) (a : Fin s → k) :
    GL (Fin (n + 1)) k :=
  glOfDetEqOne (blockTransTG k q n s r a) (det_blockTransTG k q n s r a)

/-- Underlying matrix of `blockTransTGGL`. -/
@[simp]
theorem coe_blockTransTGGL (k : Type*) [Field k] (q n s r : ℕ) (a : Fin s → k) :
    (blockTransTGGL k q n s r a : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      blockTransTG k q n s r a := by
  exact coe_glOfDetEqOne _ _

private lemma sum_blockTransTG_mul {k : Type*} [CommRing k] (q n s r : ℕ) (hsr : s + r + 1 ≤ n)
    (a : Fin s → k) (i : Fin (n + 1)) (g : Fin (n + 1) → k) :
    ∑ x : Fin (n + 1), blockTransTG k q n s r a x i * g x =
      if hi : (i : ℕ) < s then g i + a ⟨i, hi⟩ ^ q * g ⟨s + r + 1, by omega⟩
      else if (i : ℕ) = s + r then g i - ∑ m : Fin s, a m * g ⟨m, by omega⟩ else g i := by
  by_cases his : (i : ℕ) < s
  · simp only [his, ↓reduceDIte]
    have hne : i ≠ ⟨s + r + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    refine (sum_add_single hne _ fun x hxi hxs ↦ ?_).trans ?_
    · rw [blockTransTG_apply]
      simp only [hxi, show ¬ ((x : ℕ) < s ∧ (i : ℕ) = s + r) by omega,
        show ¬ ((x : ℕ) = s + r + 1 ∧ (i : ℕ) < s) from fun h ↦ hxs (Fin.ext h.1),
        ↓reduceIte, ↓reduceDIte, zero_mul]
    · rw [blockTransTG_apply, blockTransTG_apply]
      simp only [↓reduceIte, one_mul, hne.symm, his, and_self, ↓reduceDIte,
        show ¬ (s + r + 1 < s ∧ (i : ℕ) = s + r) by omega]
  · simp only [his, ↓reduceDIte]
    by_cases hir : (i : ℕ) = s + r
    · simp only [hir, ↓reduceIte]
      have hsplit : ∀ x : Fin (n + 1), blockTransTG k q n s r a x i * g x =
          (if x = i then g i else 0) - (if hx : (x : ℕ) < s then a ⟨x, hx⟩ * g x else 0) :=
        fun x ↦ by
          rw [blockTransTG_apply]; by_cases hxi : x = i
          · subst hxi; simp only [his, ↓reduceIte, ↓reduceDIte, one_mul, sub_zero]
          · by_cases hxs : (x : ℕ) < s <;> simp [hxi, hxs, hir]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, sub_right_inj]
      have hs_le : s ≤ n + 1 := by omega
      exact sum_fin_lt_eq hs_le fun m ↦ a m * g ⟨m, Nat.lt_of_lt_of_le m.isLt hs_le⟩
    · simp only [hir, ↓reduceIte]; rw [Finset.sum_eq_single i]
      · simp [blockTransTG_apply]
      · intro x _ hxi
        simp [blockTransTG_apply, hxi, show ¬ ((x : ℕ) < s ∧ (i : ℕ) = s + r) from fun h ↦ hir h.2,
          show ¬ ((x : ℕ) = s + r + 1 ∧ (i : ℕ) < s) from fun h ↦ his h.2]
      · intro hi; exact (hi (Finset.mem_univ _)).elim

private lemma sum_mul_frob_blockTransTG {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e n s r : ℕ) (hsr : s + r + 1 ≤ n) (a : Fin s → k) (j : Fin (n + 1))
    (f : Fin (n + 1) → k) :
    ∑ y : Fin (n + 1), f y * blockTransTG k (p ^ e) n s r a y j ^ (p ^ e) =
      if hj : (j : ℕ) < s then f j + a ⟨j, hj⟩ ^ (p ^ (2 * e)) * f ⟨s + r + 1, by omega⟩
      else if (j : ℕ) = s + r then f j - ∑ m : Fin s, a m ^ (p ^ e) * f ⟨m, by omega⟩
      else f j := by
  by_cases hj1 : (j : ℕ) < s
  · simp only [hj1, ↓reduceDIte]
    have hne : j ≠ ⟨s + r + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    refine (sum_add_single hne _ fun y hyj hys ↦ ?_).trans ?_
    · simp [blockTransTG_apply, hyj, show ¬ ((y : ℕ) < s ∧ (j : ℕ) = s + r) by omega,
        show ¬ ((y : ℕ) = s + r + 1 ∧ (j : ℕ) < s) from fun h ↦ hys (Fin.ext h.1),
        zero_pow_pe p e]
    · simp only [blockTransTG_apply, ↓reduceIte, one_pow, mul_one, hne.symm, hj1, and_self,
        ↓reduceDIte, show ¬ ((s + r + 1 : ℕ) < s ∧ (j : ℕ) = s + r) from by omega]
      rw [← pow_mul, ← pow_add, ← two_mul]; ring
  · simp only [hj1, ↓reduceDIte]
    by_cases hj2 : (j : ℕ) = s + r
    · simp only [hj2, ↓reduceIte]
      have hsplit : ∀ y : Fin (n + 1), f y * blockTransTG k (p ^ e) n s r a y j ^ (p ^ e) =
          (if y = j then f j else 0) -
            (if hy : (y : ℕ) < s then a ⟨y, hy⟩ ^ (p ^ e) * f y else 0) := fun y ↦ by
        rw [blockTransTG_apply]; by_cases hyj : y = j
        · subst hyj; simp [hj1, one_pow]
        · by_cases hys : (y : ℕ) < s
          · simp [hyj, hys, hj2, neg_pow_pe p e, mul_comm]
          · simp [hyj, hys, hj2, zero_pow_pe p e]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, sub_right_inj]
      have hs_le : s ≤ n + 1 := by omega
      exact sum_fin_lt_eq hs_le fun m ↦ a m ^ (p ^ e) * f ⟨m, Nat.lt_of_lt_of_le m.isLt hs_le⟩
    · simp only [hj2, ↓reduceIte]; rw [Finset.sum_eq_single j]
      · simp [blockTransTG_apply, one_pow]
      · intro y _ hyj
        simp [blockTransTG_apply, hyj,
          show ¬ ((y : ℕ) < s ∧ (j : ℕ) = s + r) from fun h ↦ hj2 h.2,
          show ¬ ((y : ℕ) = s + r + 1 ∧ (j : ℕ) < s) from fun h ↦ hj1 h.2, zero_pow_pe p e]
      · intro hj; exact (hj (Finset.mem_univ _)).elim

/-- **Lemma 2.2** ( `Thesis.tex:125-168`): for `s + r + 1 ≤ n`,
`G_{s,r} ~ G_{s,r+2}` with parameter `fun i ↦ a i ^ (p ^ (2 * e))`. -/
theorem hermitianEquiv_blockMatrixG_add_two {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e n s r : ℕ) (hsr : s + r + 1 ≤ n) (a : Fin s → k) :
    HermitianEquiv (p ^ e) (blockMatrixG k n s r a)
      (blockMatrixG k n s (r + 2) (fun i ↦ a i ^ (p ^ (2 * e)))) := by
  rw [hermitianEquiv_iff]; refine ⟨blockTransTGGL k (p ^ e) n s r a, ?_⟩
  let G₁ := blockMatrixG k n s r a
  let G₂ := blockMatrixG k n s (r + 2) (fun i ↦ a i ^ (p ^ (2 * e)))
  ext i j; rw [coe_blockTransTGGL, hermitianConj_apply]
  let colF (x : Fin (n + 1)) : k :=
    ∑ y : Fin (n + 1), G₁ x y * blockTransTG k (p ^ e) n s r a y j ^ (p ^ e)
  have hcolF_eq (x : Fin (n + 1)) : colF x =
      if hj : (j : ℕ) < s then
        G₁ x j + a ⟨j, hj⟩ ^ (p ^ (2 * e)) * (if (x : ℕ) = s + r + 2 then 1 else 0)
      else if (j : ℕ) = s + r then
        if hx : (x : ℕ) < s then -(a ⟨x, hx⟩ ^ (p ^ e))
        else if (x : ℕ) = s + r then -(∑ m : Fin s, a m ^ (p ^ e) * a m)
        else if (x : ℕ) = s + r + 1 then 1 else 0
      else G₁ x j := by
    dsimp only [colF]; rw [sum_mul_frob_blockTransTG p e n s r hsr a j (G₁ x)]
    by_cases hj1 : (j : ℕ) < s
    · dsimp only [G₁]
      rw [blockMatrixG_col_ge (show s + r ≤ (⟨s + r + 1, by omega⟩ : Fin (n + 1)).val by simp)]
      simp only [hj1, ↓reduceDIte]
    · by_cases hj2 : (j : ℕ) = s + r
      · have hj_eq : j = ⟨s + r, by omega⟩ := Fin.ext hj2
        dsimp only [G₁]; simp only [hj1, ↓reduceDIte]; rw [hj_eq]
        simp only [↓reduceIte]
        rw [blockMatrixG_col_ge (show s + r ≤ (⟨s + r, by omega⟩ : Fin (n + 1)).val by simp)]
        have hsum_eq : (∑ m : Fin s, a m ^ (p ^ e) *
              blockMatrixG k n s r a x ⟨m, Nat.lt_trans m.isLt (by omega)⟩) =
            if hx : (x : ℕ) < s then a ⟨x, hx⟩ ^ (p ^ e)
            else if (x : ℕ) = s + r then ∑ m : Fin s, a m ^ (p ^ e) * a m else 0 := by
          have hcol : ∀ m : Fin s,
              blockMatrixG k n s r a x ⟨m, Nat.lt_trans m.isLt (by omega)⟩ =
                if (x : ℕ) = m then 1 else if (x : ℕ) = s + r then a m else 0 := fun m ↦ by
            simpa using blockMatrixG_col_lt (R := k) (n := n) (s := s) (r := r) (a := a)
              (x := x) (j := ⟨m, Nat.lt_trans m.isLt (by omega)⟩) m.isLt
          simp_rw [hcol]
          by_cases hx : (x : ℕ) < s
          · simp only [hx, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨x, hx⟩]
            · simp only [↓reduceIte, mul_one]
            · intro m _ hm
              simp only [show (x : ℕ) ≠ m from fun h ↦ hm (Fin.ext h.symm),
                show (x : ℕ) ≠ s + r by omega, ↓reduceIte, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · by_cases hxr : (x : ℕ) = s + r
            · simp only [hxr, show ¬ s + r < s by omega, ↓reduceDIte, ↓reduceIte]
              exact Finset.sum_congr rfl fun (m : Fin s) _ ↦ by
                have hm : (m : ℕ) < s := m.isLt
                simp only [show s + r ≠ (m : ℕ) by omega, ↓reduceIte]
            · simp only [hx, hxr, ↓reduceDIte, ↓reduceIte]
              exact Finset.sum_eq_zero fun m _ ↦ by
                simp only [show (x : ℕ) ≠ m by omega, ↓reduceIte, mul_zero]
        rw [hsum_eq]
        by_cases hx : (x : ℕ) < s
        · simp [hx, show (x : ℕ) ≠ s + r + 1 by omega]
        · by_cases hxr : (x : ℕ) = s + r
          · simp [hxr, show ¬ s + r < s by omega]
          · by_cases hxr1 : (x : ℕ) = s + r + 1
            · simp [hxr1, show ¬ s + r + 1 < s by omega]
            · simp [hx, hxr, hxr1]
      · simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte]
  change ∑ x : Fin (n + 1), blockTransTG k (p ^ e) n s r a x i * colF x = G₂ i j
  rw [sum_blockTransTG_mul (p ^ e) n s r hsr a i colF]
  have hcolF_reg : ∀ {x : Fin (n + 1)}, ¬ (x : ℕ) < s → (x : ℕ) ≠ s + r →
      (x : ℕ) ≠ s + r + 1 → (x : ℕ) ≠ s + r + 2 → colF x = G₁ x j := by
    intro x h1 h2 h3 h4; rw [hcolF_eq x]
    by_cases hj1 : (j : ℕ) < s
    · simp only [hj1, h4, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]
    · by_cases hj2 : (j : ℕ) = s + r
      · dsimp only [G₁]; rw [blockMatrixG_col_ge (by omega)]
        simp only [hj2, show ¬ s + r < s by omega, ↓reduceDIte, h1, h2, h3, ↓reduceIte]
      · simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte]
  by_cases hi1 : (i : ℕ) < s
  · simp only [hi1, ↓reduceDIte, hcolF_eq i, hcolF_eq ⟨s + r + 1, by omega⟩]
    dsimp only [G₁, G₂]; rw [blockMatrixG_row_lt hi1, blockMatrixG_row_lt hi1,
      blockMatrixG_row_gt (by simp)]
    by_cases hj1 : (j : ℕ) < s
    · simp [hj1, show (i : ℕ) ≠ s + r + 2 by omega, show s + r ≠ (j : ℕ) by omega]
    · by_cases hj2 : (j : ℕ) = s + r
      · simp only [hj2, show ¬ s + r < s by omega, show ¬ s + r + 1 < s by omega,
          show s + r + 1 ≠ s + r by omega, ↓reduceDIte, ↓reduceIte,
          show i ≠ j from Fin.ne_of_lt (Fin.lt_def.mpr (by omega))]
        ring
      · simp [hj1, hj2, Ne.symm hj2]
  · by_cases hi2 : (i : ℕ) < s + r
    · simp only [hi1, ↓reduceDIte, show (i : ℕ) ≠ s + r by omega, ↓reduceIte]
      rw [hcolF_reg hi1 (by omega) (by omega) (by omega)]
      dsimp only [G₁, G₂]
      rw [blockMatrixG_row_mid (not_lt.mp hi1) hi2,
        blockMatrixG_row_mid (not_lt.mp hi1) (show (i : ℕ) < s + (r + 2) by omega)]
    · by_cases hi3 : (i : ℕ) = s + r
      · simp only [hi1, ↓reduceDIte]; simp only [hi3, ↓reduceIte, hcolF_eq i]
        dsimp only [G₂]
        rw [blockMatrixG_row_mid (show s ≤ (i : ℕ) by omega) (show (i : ℕ) < s + (r + 2) by omega)]
        by_cases hj1 : (j : ℕ) < s
        · have hsum : (∑ m : Fin s, a m * colF ⟨m, by omega⟩) = a ⟨j, hj1⟩ := by
            have heq : ∀ m : Fin s, colF ⟨m, by omega⟩ = G₁ ⟨m, by omega⟩ j := fun m ↦ by
              rw [hcolF_eq]
              simp [hj1, show (m : ℕ) ≠ s + r + 2 by omega]
            simp_rw [heq]; rw [Finset.sum_eq_single ⟨j, hj1⟩]
            · dsimp only [G₁]; rw [blockMatrixG_row_lt hj1]; simp
            · intro m _ hm; dsimp only [G₁]; rw [blockMatrixG_row_lt m.isLt]
              simp [show (⟨(m : ℕ), by omega⟩ : Fin (n + 1)) ≠ j from
                fun h ↦ hm (Fin.ext (by simp [← h]))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          dsimp only [G₁]; rw [blockMatrixG_row_eq hi3]
          simp [hj1, hi3, hsum, show ¬ s ≤ (j : ℕ) by omega]
        · by_cases hj2 : (j : ℕ) = s + r
          · have hsum : (∑ m : Fin s, a m * colF ⟨m, by omega⟩) =
                -(∑ m : Fin s, a m ^ (p ^ e) * a m) := by
              have heq : ∀ m : Fin s, colF ⟨m, by omega⟩ = -(a m ^ (p ^ e)) := fun m ↦ by
                rw [hcolF_eq]
                simp only [hj2, show ¬ s + r < s by omega, ↓reduceDIte, ↓reduceIte, m.isLt]
              simp_rw [heq, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
            simp [hj2, hi3, show ¬ s + r < s by omega, hsum]
          · have hsum : (∑ m : Fin s, a m * colF ⟨m, by omega⟩) = 0 :=
              Finset.sum_eq_zero fun m _ ↦ by
                rw [hcolF_eq]; simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte]
                dsimp only [G₁]; rw [blockMatrixG_row_lt m.isLt]
                simp [show (⟨(m : ℕ), by omega⟩ : Fin (n + 1)) ≠ j from
                  fun h ↦ hj1 (h ▸ m.isLt)]
            dsimp only [G₁]; rw [blockMatrixG_row_eq hi3]
            simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte, hsum, sub_zero]
            by_cases hcond : 0 < r ∧ (j : ℕ) + 1 = s + r
            · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, hi3, show s ≤ (j : ℕ) by omega]
            · simp only [hcond, ↓reduceIte, hi3]
              exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, h.2.symm⟩ hcond).symm
      · simp only [hi1, hi3, ↓reduceDIte, ↓reduceIte]
        by_cases hi4 : (i : ℕ) = s + r + 1
        · rw [hcolF_eq i]; dsimp only [G₁, G₂]
          rw [blockMatrixG_row_gt (by omega),
            blockMatrixG_row_mid (show s ≤ (i : ℕ) by omega) (show (i : ℕ) < s + (r + 2) by omega)]
          by_cases hj1 : (j : ℕ) < s
          · simp [hj1, show (i : ℕ) ≠ s + r + 2 by omega,
              show (i : ℕ) ≠ (j : ℕ) + 1 by omega, show ¬ s ≤ (j : ℕ) by omega]
          · by_cases hj2 : (j : ℕ) = s + r
            · simp [hj2, hi4, show ¬ s + r + 1 < s by omega]
            · simp [hj1, hj2, hi4, Ne.symm hj2]
        · by_cases hi5 : (i : ℕ) = s + r + 2
          · rw [hcolF_eq i]; dsimp only [G₁, G₂]
            rw [blockMatrixG_row_gt (by omega),
              blockMatrixG_row_eq (show (i : ℕ) = s + (r + 2) by omega)]
            by_cases hj1 : (j : ℕ) < s
            · simp [hj1, hi5, show s + r + 2 ≠ (j : ℕ) + 1 by omega]
            · by_cases hj2 : (j : ℕ) = s + r
              · simp [hj2, hi5, show ¬ s + r + 2 < s by omega,
                  show s + r + 1 ≠ s + (r + 2) by omega]
              · simp [hj1, hj2, hi5, show 0 < r + 2 by omega,
                  show s + r + 2 = (j : ℕ) + 1 ↔ (j : ℕ) + 1 = s + (r + 2) by omega]
          · rw [hcolF_reg hi1 hi3 hi4 hi5]; dsimp only [G₁, G₂]
            rw [blockMatrixG_row_gt (by omega),
              blockMatrixG_row_gt (show s + (r + 2) < (i : ℕ) by omega)]

end BlockMatrixG

end Papers.arxiv_1604_01936
