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

public import Papers.arxiv_1604_01936.MatrixOddSteps

/-!
# Matrix Reduction Steps for $P_s$ and $B_s$ (`arXiv:1604.01936`, §2 Lemma 2.7 & Remark 2.9)

This module formalizes the block matrices $P_s$ (`blockMatrixP`) and $B_s$ (`blockMatrixB`) and
Lemma 2.7 from §2 (`Thesis.tex:246-452`) of Thanh Hoai Hoang, *"Degeneration of Fermat
hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.blockMatrixP`,
  `Papers.arxiv_1604_01936.blockMatrixP_eq_blockMatrixG`,
  `Papers.arxiv_1604_01936.blockMatrixP_zero_eq_normalFormMatrix`:
  the matrix $P_s$ and its specializations to $G_{s,0}$ and $W_s$.
- `Papers.arxiv_1604_01936.blockMatrixB`, `Papers.arxiv_1604_01936.blockMatrixB_one`,
  `Papers.arxiv_1604_01936.blockMatrixB_zero`:
  the matrix $B_s$ and its specializations $B_s(1, a) = P_s(a)$ and $B_0 = W_0$.
- `Papers.arxiv_1604_01936.hermitianEquiv_normalFormMatrix_of_even`,
  `Papers.arxiv_1604_01936.exists_hermitianEquiv_blockMatrixB_of_odd`,
  `Papers.arxiv_1604_01936.hermitianEquiv_normalFormMatrix_zero_of_odd`:
  Lemma 2.7 reducing $P_s$ to $W_s$ (when $n - s + 1$ is even) or to $B_{s-1}$
  (when $n - s + 1$ is odd).
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix

section BlockMatrixPBAndLemma4

/-- The `(n + 1) × (n + 1)` block matrix `P_s` (`Thesis.tex:249-256`). -/
def blockMatrixP (R : Type*) [Zero R] [One R] (n s : ℕ) (a : Fin s → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun (i j : Fin (n + 1)) ↦
  if (i : ℕ) < s then (if i = j then 1 else 0)
  else if (i : ℕ) = s then (if hj : (j : ℕ) < s then a ⟨j, hj⟩ else 0)
  else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `blockMatrixP`. -/
theorem blockMatrixP_def (R : Type*) [Zero R] [One R] (n s : ℕ) (a : Fin s → R) :
    blockMatrixP R n s a = Matrix.of fun (i j : Fin (n + 1)) ↦
      if (i : ℕ) < s then (if i = j then 1 else 0)
      else if (i : ℕ) = s then (if hj : (j : ℕ) < s then a ⟨j, hj⟩ else 0)
      else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `blockMatrixP`. -/
@[simp] theorem blockMatrixP_apply (R : Type*) [Zero R] [One R] (n s : ℕ) (a : Fin s → R)
    (i j : Fin (n + 1)) :
    blockMatrixP R n s a i j =
      if (i : ℕ) < s then (if i = j then 1 else 0)
      else if (i : ℕ) = s then (if hj : (j : ℕ) < s then a ⟨j, hj⟩ else 0)
      else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- `P_s = G_{s, 0}` (`Thesis.tex:278`). -/
theorem blockMatrixP_eq_blockMatrixG (R : Type*) [Zero R] [One R] (n s : ℕ) (a : Fin s → R) :
    blockMatrixP R n s a = blockMatrixG R n s 0 a := by
  ext i j; rw [blockMatrixP_apply, blockMatrixG_apply]
  by_cases his : (i : ℕ) < s <;> simp [his]

/-- When `a = 0` and `s ≤ n`, `P_s = W_s`. -/
theorem blockMatrixP_zero_eq_normalFormMatrix (R : Type*) [Zero R] [One R] {n s : ℕ}
    (_hs : s ≤ n) : blockMatrixP R n s 0 = normalFormMatrix R n s := by
  ext i j; rw [blockMatrixP_apply, normalFormMatrix_apply]
  by_cases hi : (i : ℕ) < s
  · simp [hi]
  · by_cases hi2 : (i : ℕ) = s
    · simp [hi2]; omega
    · simp [hi, hi2]

/-- The `(n + 1) × (n + 1)` block matrix `B_s` (`Thesis.tex:263-270, 456-463`). -/
def blockMatrixB (R : Type*) [Zero R] [One R] (n s : ℕ)
    (D : Matrix (Fin s) (Fin s) R) (b : Fin s → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun (i j : Fin (n + 1)) ↦
  if hi : (i : ℕ) < s then if hj : (j : ℕ) < s then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else if (i : ℕ) = s then if hj : (j : ℕ) < s then b ⟨j, hj⟩ else 0
  else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `blockMatrixB`. -/
theorem blockMatrixB_def (R : Type*) [Zero R] [One R] (n s : ℕ)
    (D : Matrix (Fin s) (Fin s) R) (b : Fin s → R) :
    blockMatrixB R n s D b = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < s then if hj : (j : ℕ) < s then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = s then if hj : (j : ℕ) < s then b ⟨j, hj⟩ else 0
      else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `blockMatrixB`. -/
@[simp] theorem blockMatrixB_apply (R : Type*) [Zero R] [One R] (n s : ℕ)
    (D : Matrix (Fin s) (Fin s) R) (b : Fin s → R) (i j : Fin (n + 1)) :
    blockMatrixB R n s D b i j =
      if hi : (i : ℕ) < s then if hj : (j : ℕ) < s then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = s then if hj : (j : ℕ) < s then b ⟨j, hj⟩ else 0
      else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Row formula for `blockMatrixB` when `i < s`. -/
theorem blockMatrixB_row_lt {R : Type*} [Zero R] [One R] {n s : ℕ}
    {D : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {i j : Fin (n + 1)} (hi : (i : ℕ) < s) :
    blockMatrixB R n s D b i j = if hj : (j : ℕ) < s then D ⟨i, hi⟩ ⟨j, hj⟩ else 0 := by
  rw [blockMatrixB_apply]; simp only [hi, ↓reduceDIte]

/-- Row formula for `blockMatrixB` at row `i = s`. -/
theorem blockMatrixB_row_eq {R : Type*} [Zero R] [One R] {n s : ℕ}
    {D : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {i j : Fin (n + 1)} (hi : (i : ℕ) = s) :
    blockMatrixB R n s D b i j = if hj : (j : ℕ) < s then b ⟨j, hj⟩ else 0 := by
  rw [blockMatrixB_apply]; simp only [hi, show ¬ s < s by omega, ↓reduceDIte, ↓reduceIte]

/-- Row formula for `blockMatrixB` when `s < i`. -/
theorem blockMatrixB_row_gt {R : Type*} [Zero R] [One R] {n s : ℕ}
    {D : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {i j : Fin (n + 1)} (hi : s < (i : ℕ)) :
    blockMatrixB R n s D b i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [blockMatrixB_apply]; simp only [show ¬ (i : ℕ) < s by omega, show (i : ℕ) ≠ s by omega,
    ↓reduceDIte, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s ≤ (j : ℕ) by omega, and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

/-- `B_s(1, a) = P_s(a)`. -/
theorem blockMatrixB_one (R : Type*) [Zero R] [One R] (n s : ℕ) (a : Fin s → R) :
    blockMatrixB R n s 1 a = blockMatrixP R n s a := by
  ext i j; rw [blockMatrixB_apply, blockMatrixP_apply]
  by_cases hi : (i : ℕ) < s
  · by_cases hj : (j : ℕ) < s
    · simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
    · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [hi]

/-- Remark 2.9 (`Thesis.tex:566`): when `s = 0`, `B_0 = E_{n + 1} = W_0`. -/
theorem blockMatrixB_zero (R : Type*) [Zero R] [One R] (n : ℕ)
    (D : Matrix (Fin 0) (Fin 0) R) (b : Fin 0 → R) :
    blockMatrixB R n 0 D b = normalFormMatrix R n 0 := by
  ext i j; rw [blockMatrixB_apply, normalFormMatrix_apply]
  simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.zero_le, true_and]
  by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0]

/-- **Lemma 2.7(1)** ( `Thesis.tex:260, 278`): if `1 ≤ s ≤ n` and `n - s + 1` is
even, then `P_s ~ W_s`. -/
theorem hermitianEquiv_normalFormMatrix_of_even {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) {n s : ℕ} (_hs1 : 1 ≤ s) (hs : s ≤ n) (heven : Even (n - s + 1))
    (a : Fin s → k) :
    HermitianEquiv (p ^ e) (blockMatrixP k n s a) (normalFormMatrix k n s) := by
  obtain ⟨m, hm⟩ := heven
  have hstep : ∀ t : ℕ, 2 * t ≤ n - s + 1 → ∃ a' : Fin s → k,
      HermitianEquiv (p ^ e) (blockMatrixG k n s 0 a) (blockMatrixG k n s (2 * t) a') := by
    intro t ht; induction t with
    | zero => exact ⟨a, hermitianEquiv_refl (pow_pos (Fact.out : p.Prime).pos e) _⟩
    | succ t ih =>
      obtain ⟨a', ha'⟩ := ih (by omega)
      refine ⟨fun i ↦ a' i ^ (p ^ (2 * e)), hermitianEquiv_trans p e ha' ?_⟩
      simpa [Nat.mul_add] using hermitianEquiv_blockMatrixG_add_two p e n s (2 * t) (by omega) a'
  obtain ⟨a', ha'⟩ := hstep m (by omega)
  rw [show 2 * m = n - s + 1 by omega, blockMatrixG_self k hs a'] at ha'
  rwa [blockMatrixP_eq_blockMatrixG]

private noncomputable def scaleSeq {k : Type*} [Field k] (q : ℕ) (c : k) : ℕ → k
  | 0 => c⁻¹
  | m + 1 => (scaleSeq q c m ^ q)⁻¹

private lemma scaleSeq_ne_zero {k : Type*} [Field k] (q : ℕ) {c : k} (hc : c ≠ 0) :
    ∀ m : ℕ, scaleSeq q c m ≠ 0
  | 0 => inv_ne_zero hc
  | m + 1 => inv_ne_zero (pow_ne_zero q (scaleSeq_ne_zero q hc m))

private lemma exists_hermitianEquiv_P_last_one {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) {a : Fin s → k} (ha : a ≠ 0) :
    ∃ a' : Fin (s - 1) → k, HermitianEquiv (p ^ e) (blockMatrixP k n s a)
        (blockMatrixP k n s fun j ↦ if hj : (j : ℕ) < s - 1 then a' ⟨j, hj⟩ else 1) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨(i₀ : ℕ), by omega⟩ ⟨s - 1, by omega⟩
  have hτ_lt : ∀ x : Fin (n + 1), ((τ x : Fin (n + 1)) : ℕ) < s ↔ (x : ℕ) < s := fun x ↦ by
    dsimp only [τ]; rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · subst h1; simp [i₀.isLt, show s - 1 < s by omega]
    · subst h2; simp [i₀.isLt, show s - 1 < s by omega]
    · rfl
  let a₁ : Fin s → k :=
    fun j ↦ a ⟨(τ ⟨(j : ℕ), by omega⟩ : ℕ), (hτ_lt ⟨(j : ℕ), by omega⟩).mpr j.isLt⟩
  have hP1 : HermitianEquiv (p ^ e) (blockMatrixP k n s a) (blockMatrixP k n s a₁) := by
    rw [hermitianEquiv_iff]; refine ⟨swapGL ⟨(i₀ : ℕ), by omega⟩ ⟨s - 1, by omega⟩, ?_⟩
    ext i j; rw [swapGL_hermitianConj (p ^ e) hq _ _ _ i j]
    change blockMatrixP k n s a (τ i) (τ j) = blockMatrixP k n s a₁ i j
    have hτ_ge : ∀ x : Fin (n + 1), s ≤ (x : ℕ) → τ x = x := fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    rw [blockMatrixP_apply, blockMatrixP_apply]
    by_cases hi1 : (i : ℕ) < s
    · simp only [hi1, (hτ_lt i).mpr hi1, ↓reduceIte, τ.injective.eq_iff]
    · have hτi_not : ¬ ((τ i : Fin (n + 1)) : ℕ) < s := fun h ↦ hi1 ((hτ_lt i).mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hτi_not h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hi1 h).elim, hτ_ge i (by omega)]
      by_cases hi2 : (i : ℕ) = s
      · simp only [hi2, ↓reduceIte]
        by_cases hj1 : (j : ℕ) < s
        · simp [hj1, (hτ_lt j).mpr hj1, a₁]
        · simp [hj1, show ¬ ((τ j : Fin (n + 1)) : ℕ) < s from fun h ↦ hj1 ((hτ_lt j).mp h)]
      · simp only [hi2, ↓reduceIte]
        by_cases hj1 : (j : ℕ) < s
        · have hτj := (hτ_lt j).mpr hj1
          simp [show ¬ (s ≤ ((τ j : Fin (n + 1)) : ℕ) ∧ _) from fun h ↦ hτj.not_ge h.1,
            show ¬ (s ≤ (j : ℕ) ∧ _) from fun h ↦ hj1.not_ge h.1]
        · rw [hτ_ge j (by omega)]
  let c : k := a₁ ⟨s - 1, by omega⟩
  have hc : c ≠ 0 := by
    have heq : τ ⟨s - 1, by omega⟩ = ⟨(i₀ : ℕ), by omega⟩ := Equiv.swap_apply_right _ _
    have hc_eq : c = a i₀ := by dsimp only [c, a₁]; congr 1; ext; simp [heq]
    rwa [hc_eq]
  let d : Fin (n + 1) → k := fun i ↦ if (i : ℕ) < s then 1 else scaleSeq (p ^ e) c ((i : ℕ) - s)
  have hd : ∀ i, d i ≠ 0 := fun i ↦ by
    dsimp only [d]; split_ifs <;> [exact one_ne_zero; exact scaleSeq_ne_zero (p ^ e) hc _]
  let a' : Fin (s - 1) → k := fun j ↦ c⁻¹ * a₁ ⟨(j : ℕ), by omega⟩
  refine ⟨a', hermitianEquiv_trans p e hP1 ((hermitianEquiv_iff _ _ _).mpr ⟨diagGL d hd, ?_⟩)⟩
  ext i j; rw [diagGL_hermitianConj (p ^ e) hq d hd _ i j, blockMatrixP_apply, blockMatrixP_apply]
  by_cases hi1 : (i : ℕ) < s
  · have hdi : d i = 1 := by simp [d, hi1]
    by_cases hij : i = j
    · subst hij; simp [hi1, hdi, one_pow]
    · simp [hi1, hij]
  · by_cases hi2 : (i : ℕ) = s
    · have hdi : d i = c⁻¹ := by simp [d, hi2, scaleSeq]
      by_cases hj1 : (j : ℕ) < s
      · have hdj : d j = 1 := by simp [d, hj1]
        by_cases hj2 : (j : ℕ) < s - 1
        · simp [hi2, hj1, hj2, hdi, hdj, a', one_pow]
        · have hjs : (⟨(j : ℕ), hj1⟩ : Fin s) = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hi2, show ¬ s < s by omega, hj1, hj2, ↓reduceIte, ↓reduceDIte, hdi, hdj,
            one_pow, mul_one, hjs]; exact inv_mul_cancel₀ hc
      · simp [hi2, hj1]
    · by_cases hcond : s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
      · have hne0 := pow_ne_zero (p ^ e) (scaleSeq_ne_zero (p ^ e) hc ((j : ℕ) - s))
        have hdi : d i = (scaleSeq (p ^ e) c ((j : ℕ) - s) ^ (p ^ e))⁻¹ := by
          simp [d, hi1, show (i : ℕ) - s = ((j : ℕ) - s) + 1 by omega, scaleSeq]
        have hdj : d j = scaleSeq (p ^ e) c ((j : ℕ) - s) := by
          simp [d, show ¬ (j : ℕ) < s by omega]
        simp only [hcond, show ¬ (j : ℕ) + 1 < s by omega, show (j : ℕ) + 1 ≠ s by omega,
          and_self, ↓reduceIte, hdi, hdj]; rw [mul_one]; exact inv_mul_cancel₀ hne0
      · simp [hi1, hi2, hcond]

private noncomputable def matrixQ {k : Type*} [Ring k] (n s : ℕ)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' a'' : Fin (s - 1) → k) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) k := Matrix.of fun (i j : Fin (n + 1)) ↦
  if hi : (i : ℕ) < s - 1 then
    if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩ else if (j : ℕ) = s - 1 then -a'' ⟨i, hi⟩ else 0
  else if (i : ℕ) = s - 1 then
    if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else if (j : ℕ) = s - 1 then 1 else 0
  else if (i : ℕ) = s then if (j : ℕ) = s - 1 then 1 else 0
  else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

private lemma matrixQ_row_lt {k : Type*} [Ring k] {n s : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) k} {a' a'' : Fin (s - 1) → k}
    {i j : Fin (n + 1)} (hi : (i : ℕ) < s - 1) :
    matrixQ n s D a' a'' i j =
      if hj : (j : ℕ) < s - 1 then D ⟨i, hi⟩ ⟨j, hj⟩
      else if (j : ℕ) = s - 1 then -a'' ⟨i, hi⟩ else 0 := by
  rw [matrixQ]; simp only [Matrix.of_apply, hi, ↓reduceDIte]

private lemma matrixQ_row_sub {k : Type*} [Ring k] {n s : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) k} {a' a'' : Fin (s - 1) → k}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s - 1) :
    matrixQ n s D a' a'' i j =
      if hj : (j : ℕ) < s - 1 then -a' ⟨j, hj⟩ else if (j : ℕ) = s - 1 then 1 else 0 := by
  rw [matrixQ]
  simp only [Matrix.of_apply, hi, show ¬ s - 1 < s - 1 by omega, ↓reduceDIte, ↓reduceIte]

private lemma matrixQ_row_s {k : Type*} [Ring k] {n s : ℕ} (hs : 1 ≤ s)
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) k} {a' a'' : Fin (s - 1) → k}
    {i j : Fin (n + 1)} (hi : (i : ℕ) = s) :
    matrixQ n s D a' a'' i j = if (j : ℕ) = s - 1 then 1 else 0 := by
  rw [matrixQ]; simp only [Matrix.of_apply, hi, show ¬ s < s - 1 by omega,
    show s ≠ s - 1 by omega, ↓reduceDIte, ↓reduceIte]

private lemma matrixQ_row_gt {k : Type*} [Ring k] {n s : ℕ}
    {D : Matrix (Fin (s - 1)) (Fin (s - 1)) k} {a' a'' : Fin (s - 1) → k}
    {i j : Fin (n + 1)} (hi : s < (i : ℕ)) :
    matrixQ n s D a' a'' i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [matrixQ]; simp only [Matrix.of_apply, show ¬ (i : ℕ) < s - 1 by omega,
    show (i : ℕ) ≠ s - 1 by omega, show (i : ℕ) ≠ s by omega, ↓reduceDIte, ↓reduceIte]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp only [hij, show s ≤ (j : ℕ) by omega, and_self, ↓reduceIte]
  · simp only [hij, and_false, ↓reduceIte]

private lemma hermitianEquiv_P_to_Q {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (a' a'' : Fin (s - 1) → k)
    (ha'' : ∀ m : Fin (s - 1), a'' m ^ (p ^ e) = a' m) :
    HermitianEquiv (p ^ e)
      (blockMatrixP k n s fun j ↦ if hj : (j : ℕ) < s - 1 then a' ⟨j, hj⟩ else 1)
      (matrixQ n s (1 + Matrix.of fun i j ↦ a'' i * a' j) a' a'') := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let a : Fin (n + 1) := ⟨s - 1, by omega⟩
  let c : Fin (n + 1) → k := fun j ↦ if hj : (j : ℕ) < s - 1 then -a'' ⟨j, hj⟩ else 0
  have hca : c a = 0 := by simp [c, a]
  rw [hermitianEquiv_iff]; refine ⟨rowElemGL a c hca, ?_⟩
  let P := blockMatrixP k n s fun j ↦ if hj : (j : ℕ) < s - 1 then a' ⟨j, hj⟩ else 1
  have hpow (y : Fin (n + 1)) :
      c y ^ (p ^ e) = if hy : (y : ℕ) < s - 1 then -a' ⟨y, hy⟩ else 0 := by
    dsimp only [c]; split_ifs with hy
    · rw [neg_pow_pe p e, ha'' ⟨y, hy⟩]
    · exact zero_pow_pe p e
  have haa : P a a = 1 := by simp [P, blockMatrixP_apply, a, show s - 1 < s by omega]
  have haj (y : Fin (n + 1)) : P a y = if (y : ℕ) = s - 1 then 1 else 0 := by
    simp only [P, blockMatrixP_apply, a, show s - 1 < s by omega, ↓reduceIte, Fin.ext_iff]
    by_cases hy : (y : ℕ) = s - 1 <;> simp [hy, eq_comm]
  have hia (x : Fin (n + 1)) : P x a = if (x : ℕ) = s - 1 ∨ (x : ℕ) = s then 1 else 0 := by
    simp only [P, blockMatrixP_apply, a, Fin.ext_iff]
    by_cases hx1 : (x : ℕ) < s
    · by_cases hx2 : (x : ℕ) = s - 1
      · simp [hx2, show s - 1 < s by omega]
      · simp [hx1, hx2, show (x : ℕ) ≠ s by omega]
    · by_cases hx3 : (x : ℕ) = s
      · simp [hx3, show s - 1 < s by omega]
      · simp [hx1, hx3, show (x : ℕ) ≠ s - 1 by omega, show (x : ℕ) ≠ (s - 1) + 1 by omega]
  ext i j; rw [coe_rowElemGL, rowElemMat_hermitianConj hq a c hca P i j, hpow j, haa, mul_one,
    haj j, hia i]
  by_cases hi1 : (i : ℕ) < s - 1
  · have hci : c i = -a'' ⟨i, hi1⟩ := by simp [c, hi1]
    have hPij : P i j = if i = j then 1 else 0 := by
      dsimp only [P]; rw [blockMatrixP_apply]; simp only [show (i : ℕ) < s by omega, ↓reduceIte]
    rw [matrixQ_row_lt hi1, hci, hPij]
    simp only [show ¬ ((i : ℕ) = s - 1 ∨ (i : ℕ) = s) by omega, ↓reduceIte]
    by_cases hj1 : (j : ℕ) < s - 1
    · simp [hj1, Matrix.one_apply, Fin.ext_iff, show (j : ℕ) ≠ s - 1 by omega]
    · by_cases hj2 : (j : ℕ) = s - 1 <;> simp [hj1, hj2, show i ≠ j from
        fun h ↦ by subst h; omega]
  · by_cases hi2 : (i : ℕ) = s - 1
    · have hci : c i = 0 := by simp [c, hi2]
      have hPij : P i j = if (j : ℕ) = s - 1 then 1 else 0 := by
        rw [show i = a from Fin.ext hi2, haj j]
      rw [matrixQ_row_sub hi2, hci, hPij, hi2]
      by_cases hj1 : (j : ℕ) < s - 1
      · simp [hj1, show (j : ℕ) ≠ s - 1 by omega]
      · by_cases hj2 : (j : ℕ) = s - 1 <;> simp [hj1, hj2]
    · by_cases hi3 : (i : ℕ) = s
      · have hci : c i = 0 := by simp [c, hi3]
        have hPij : P i j = if hj : (j : ℕ) < s - 1 then a' ⟨j, hj⟩
            else if (j : ℕ) = s - 1 then 1 else 0 := by
          dsimp only [P]; rw [blockMatrixP_apply]
          simp only [hi3, show ¬ s < s by omega, ↓reduceIte]
          by_cases hj1 : (j : ℕ) < s - 1
          · simp [hj1, show (j : ℕ) < s by omega]
          · by_cases hj2 : (j : ℕ) = s - 1
            · simp [hj2, show s - 1 < s by omega]
            · simp [hj1, hj2, show ¬ (j : ℕ) < s by omega]
        rw [matrixQ_row_s hs1 hi3, hci, hPij, hi3]
        by_cases hj1 : (j : ℕ) < s - 1
        · simp [hj1, show (j : ℕ) ≠ s - 1 by omega]
        · by_cases hj2 : (j : ℕ) = s - 1 <;> simp [hj1, hj2]
      · have hci : c i = 0 := by simp [c, hi1]
        have hPij : P i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
          dsimp only [P]; rw [blockMatrixP_apply]
          simp only [show ¬ (i : ℕ) < s by omega, hi3, ↓reduceIte]
          by_cases hij : (i : ℕ) = (j : ℕ) + 1
          · simp only [hij, show s ≤ (j : ℕ) by omega, and_self, ↓reduceIte]
          · simp only [hij, and_false, ↓reduceIte]
        rw [matrixQ_row_gt (by omega), hci, hPij]
        simp only [show ¬ ((i : ℕ) = s - 1 ∨ (i : ℕ) = s) by omega, ↓reduceIte]
        by_cases hj1 : (j : ℕ) < s - 1
        · simp [hj1, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
        · simp [hj1]

private lemma hermitianEquiv_Q_n_to_B {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    (e : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (D : Matrix (Fin (n - 1)) (Fin (n - 1)) k)
    (a' a'' : Fin (n - 1) → k) :
    HermitianEquiv (p ^ e) (matrixQ n n D a' a'') (blockMatrixB k n (n - 1) D (-a')) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let c : Fin (n + 1) → k := fun j ↦
    if hj : (j : ℕ) < n - 1 then a'' ⟨j, hj⟩ else if (j : ℕ) = n - 1 then -1 else 0
  have hca : c (Fin.last n) = 0 := by simp [c, show n ≠ n - 1 by omega]
  rw [hermitianEquiv_iff]; refine ⟨rowElemGL (Fin.last n) c hca, ?_⟩
  let Q := matrixQ n n D a' a''
  have hQ_col (x : Fin (n + 1)) : Q x (Fin.last n) = 0 := by
    dsimp only [Q]; rcases lt_or_ge (x : ℕ) (n - 1) with hx | hx
    · rw [matrixQ_row_lt hx]; simp [show n ≠ n - 1 by omega]
    · by_cases hx1 : (x : ℕ) = n - 1
      · rw [matrixQ_row_sub hx1]; simp [show n ≠ n - 1 by omega]
      · rw [matrixQ_row_s hn1 (show (x : ℕ) = n by omega)]; simp [show n ≠ n - 1 by omega]
  have hQ_row (y : Fin (n + 1)) : Q (Fin.last n) y = if (y : ℕ) = n - 1 then 1 else 0 :=
    matrixQ_row_s hn1 (Fin.val_last n)
  ext i j; rw [coe_rowElemGL, rowElemMat_hermitianConj hq (Fin.last n) c hca Q i j,
    hQ_col i, hQ_col (Fin.last n), mul_zero, mul_zero, add_zero, add_zero, hQ_row j]
  dsimp only [Q]
  by_cases hi1 : (i : ℕ) < n - 1
  · have hci : c i = a'' ⟨i, hi1⟩ := by simp [c, hi1]
    rw [matrixQ_row_lt hi1, blockMatrixB_row_lt hi1, hci]
    by_cases hj1 : (j : ℕ) < n - 1
    · simp [hj1, show (j : ℕ) ≠ n - 1 by omega]
    · by_cases hj2 : (j : ℕ) = n - 1 <;> simp [hj1, hj2]
  · by_cases hi2 : (i : ℕ) = n - 1
    · have hci : c i = -1 := by simp [c, hi2]
      rw [matrixQ_row_sub hi2, blockMatrixB_row_eq hi2, hci]
      by_cases hj1 : (j : ℕ) < n - 1
      · simp [hj1, show (j : ℕ) ≠ n - 1 by omega]
      · by_cases hj2 : (j : ℕ) = n - 1 <;> simp [hj1, hj2]
    · have hi3 : (i : ℕ) = n := by omega
      have hci : c i = 0 := by simp [c, hi3, show ¬ n < n - 1 by omega, show n ≠ n - 1 by omega]
      rw [matrixQ_row_s hn1 hi3, blockMatrixB_row_gt (by omega), hci]
      by_cases hj2 : (j : ℕ) = n - 1
      · simp [hj2, hi3, show n - 1 + 1 = n by omega]
      · simp [hj2, hi3, show n ≠ (j : ℕ) + 1 by omega]

private lemma hermitianEquiv_Q_to_H2 {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s + 2 ≤ n)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' a'' : Fin (s - 1) → k) :
    HermitianEquiv (p ^ e) (matrixQ n s D a' a'') (blockMatrixH k n s 2 D a' a'') := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let a : Fin (n + 1) := ⟨s, by omega⟩
  let c : Fin (n + 1) → k := fun x ↦
    if (x : ℕ) = s - 1 then -1 else if (x : ℕ) = s + 1 then 1 else 0
  have hca : c a = 0 := by simp [c, a, show s ≠ s - 1 by omega]
  have hpow : ∀ x, c x ^ (p ^ e) = c x := fun x ↦ by
    dsimp only [c]; split_ifs <;> [exact neg_one_pow_pe p e; exact one_pow _; exact zero_pow_pe p e]
  rw [hermitianEquiv_iff]; refine ⟨rowElemGL a c hca, ?_⟩
  let Q := matrixQ n s D a' a''
  have haa : Q a a = 0 := by
    dsimp only [Q]; rw [matrixQ_row_s hs1 (rfl : (a : ℕ) = s)]
    simp only [show (a : ℕ) ≠ s - 1 by dsimp [a]; omega, ↓reduceIte]
  have haj (y : Fin (n + 1)) : Q a y = if (y : ℕ) = s - 1 then 1 else 0 :=
    matrixQ_row_s hs1 (rfl : (a : ℕ) = s)
  have hia (x : Fin (n + 1)) : Q x a = if (x : ℕ) = s + 1 then 1 else 0 := by
    dsimp only [Q]; rcases lt_or_ge (x : ℕ) (s - 1) with hx | hx
    · rw [matrixQ_row_lt hx]; simp [show (a : ℕ) ≠ s - 1 by dsimp [a]; omega,
        show ¬ (a : ℕ) < s - 1 by dsimp [a]; omega, show (x : ℕ) ≠ s + 1 by omega]
    · by_cases hx1 : (x : ℕ) = s - 1
      · rw [matrixQ_row_sub hx1]; simp [show ¬ (a : ℕ) < s - 1 by dsimp [a]; omega,
          show (a : ℕ) ≠ s - 1 by dsimp [a]; omega, show (x : ℕ) ≠ s + 1 by omega]
      · by_cases hx2 : (x : ℕ) = s
        · rw [matrixQ_row_s hs1 hx2]; simp [show (a : ℕ) ≠ s - 1 by dsimp [a]; omega,
            show (x : ℕ) ≠ s + 1 by omega]
        · rw [matrixQ_row_gt (by omega)]
  ext i j; rw [coe_rowElemGL, rowElemMat_hermitianConj hq a c hca Q i j, hpow j, haa, mul_zero,
    add_zero, haj j, hia i]
  dsimp only [Q]
  by_cases hi1 : (i : ℕ) < s - 1
  · have hci : c i = 0 := by
      simp [c, show (i : ℕ) ≠ s - 1 by omega, show (i : ℕ) ≠ s + 1 by omega]
    rw [matrixQ_row_lt hi1, blockMatrixH_row_lt hi1, hci]
    simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte]; ring
  · by_cases hi2 : (i : ℕ) = s - 1
    · have hci : c i = -1 := by simp [c, hi2]
      rw [matrixQ_row_sub hi2, blockMatrixH_row_sub hi2, hci]
      simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte]; dsimp only [c]
      by_cases hj1 : (j : ℕ) < s - 1
      · simp [hj1, show (j : ℕ) ≠ s - 1 by omega, show (j : ℕ) ≠ s + 1 by omega]
      · by_cases hj2 : (j : ℕ) = s - 1
        · simp [hj2]
        · by_cases hj3 : (j : ℕ) = s + 1
          · simp [hj3, show ¬ s + 1 < s - 1 by omega, show s + 1 ≠ s - 1 by omega]
          · simp [hj1, hj2, hj3]
    · by_cases hi3 : (i : ℕ) = s
      · have hci : c i = 0 := by
          simp [c, show (i : ℕ) ≠ s - 1 by omega, show (i : ℕ) ≠ s + 1 by omega]
        rw [matrixQ_row_s hs1 hi3,
          blockMatrixH_row_mid (by omega) (show (i : ℕ) < s + 2 - 1 by omega), hci]
        simp only [hi3]; simp [show s = (j : ℕ) + 1 ↔ (j : ℕ) = s - 1 by omega]
      · by_cases hi4 : (i : ℕ) = s + 1
        · have hci : c i = 1 := by simp [c, hi4, show s + 1 ≠ s - 1 by omega]
          rw [matrixQ_row_gt (by omega),
            blockMatrixH_row_eq hs1 (le_refl 2) (show (i : ℕ) = s + 2 - 1 by omega), hci, hi4,
            show s + 2 - 2 = s by omega, show s + 2 - 1 = s + 1 by omega]
          simp only [↓reduceIte, one_mul]; dsimp only [c]
          by_cases hj1 : (j : ℕ) = s - 1
          · simp [hj1, show s - 1 ≠ s + 1 by omega, show s - 1 ≠ s by omega,
              show s ≠ s - 1 by omega]
          · by_cases hj2 : (j : ℕ) = s
            · simp [hj2, show s ≠ s - 1 by omega]
            · by_cases hj3 : (j : ℕ) = s + 1
              · simp [hj3, show s + 1 ≠ s - 1 by omega]
              · simp [hj1, hj2, hj3, Ne.symm hj2]
        · have hci : c i = 0 := by
            simp [c, show (i : ℕ) ≠ s - 1 by omega, show (i : ℕ) ≠ s + 1 by omega]
          rw [matrixQ_row_gt (by omega), blockMatrixH_row_gt (by omega), hci]
          simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte]; ring

private lemma hermitianEquiv_H_to_R {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    (e : ℕ) {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s + 2 ≤ n)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' a'' : Fin (s - 1) → k) :
    HermitianEquiv (p ^ e) (blockMatrixH k n s (n - s) D a' a'')
      (blockMatrixH k n s (n - s + 2) D a' a'') := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hs1' : s + (n - s) - 1 = n - 1 := by omega
  let b : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hab : Fin.last n ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
  rw [hermitianEquiv_iff]; refine ⟨singleShearGL (Fin.last n) b hab (-1 : k), ?_⟩
  let H := blockMatrixH k n s (n - s) D a' a''
  have hHa (x : Fin (n + 1)) : H x (Fin.last n) = 0 := by
    dsimp only [H]
    rw [blockMatrixH_col_ge hs1 (by omega) (show s + (n - s) ≤ (Fin.last n : ℕ) by simp; omega)]
    simp only [Fin.val_last]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hHarow (y : Fin (n + 1)) : H (Fin.last n) y = if (y : ℕ) = n - 1 then 1 else 0 := by
    dsimp only [H]; rw [blockMatrixH_row_gt (by simp; omega)]
    simp only [Fin.val_last, show n = (y : ℕ) + 1 ↔ (y : ℕ) = n - 1 by omega]
  ext i j; rw [singleShearGL_hermitianConj hq (Fin.last n) b hab (-1 : k) H i j,
    hHa i, hHa (Fin.last n), mul_zero, ite_self, mul_zero, ite_self, add_zero, add_zero, hHarow j]
  have hbi : i = b ↔ (i : ℕ) = n - 1 := by simp [b, Fin.ext_iff]
  dsimp only [H]
  rcases lt_or_ge (i : ℕ) (n - 1) with hi | hi
  · simp only [show i ≠ b from fun h ↦ by rw [hbi] at h; omega, ↓reduceIte, add_zero]
    by_cases hi1 : (i : ℕ) < s - 1
    · rw [blockMatrixH_row_lt hi1, blockMatrixH_row_lt hi1]
    · by_cases hi2 : (i : ℕ) = s - 1
      · rw [blockMatrixH_row_sub hi2, blockMatrixH_row_sub hi2]
      · rw [blockMatrixH_row_mid (by omega) (by omega),
          blockMatrixH_row_mid (by omega) (by omega)]
  · by_cases hi1 : (i : ℕ) = n - 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hbi.mpr hi1)).elim,
        blockMatrixH_row_eq hs1 (by omega) (by omega : (i : ℕ) = s + (n - s) - 1),
        blockMatrixH_row_mid (by omega) (by omega : (i : ℕ) < s + (n - s + 2) - 1), hi1]
      have hs2' : s + (n - s) - 2 = n - 2 := by omega
      by_cases hj : (j : ℕ) = n - 1
      · simp [hj, hs1']
      · by_cases hj2 : (j : ℕ) = n - 2
        · simp [hj2, hs1', hs2', show n - 1 = n - 2 + 1 by omega]
        · simp [hj, hj2, hs1', hs2', show n - 1 ≠ (j : ℕ) + 1 by omega]
    · simp only [show i ≠ b from fun h ↦ hi1 (hbi.mp h), ↓reduceIte, add_zero]
      rw [blockMatrixH_row_gt (by omega),
        blockMatrixH_row_mid (by omega) (by omega : (i : ℕ) < s + (n - s + 2) - 1)]

private lemma R_one_eq_normalFormMatrix {k : Type*} [Field k] (n : ℕ) (hn : 2 ≤ n)
    (D : Matrix (Fin 0) (Fin 0) k) (a' a'' : Fin 0 → k) :
    blockMatrixH k n 1 (n - 1 + 2) D a' a'' = normalFormMatrix k n 0 := by
  ext i j; rw [blockMatrixH_apply, normalFormMatrix_apply]
  have hn_eq : 1 + (n - 1 + 2) - 1 = n + 1 := by omega
  simp only [tsub_self, Nat.not_lt_zero, ↓reduceDIte, Nat.zero_le, true_and, hn_eq, i.isLt,
    j.isLt, ↓reduceIte]
  by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0]

private lemma hermitianEquiv_R_to_R' {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n)
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' a'' : Fin (s - 1) → k)
    (ha'' : ∀ m : Fin (s - 1), a'' m ^ (p ^ e) = a' m) :
    HermitianEquiv (p ^ e) (blockMatrixH k n s (n - s + 2) D a' a'')
      (blockMatrixH' k n s 0 D a') := by
  have hs1 : 1 ≤ s := by omega
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hs2' : s + (n - s + 2) - 1 = n + 1 := by omega
  let a₁ : Fin (n + 1) := ⟨s - 1, by omega⟩
  let b₁ : Fin (n + 1) := ⟨s + 1, by omega⟩
  have h1 : a₁ ≠ b₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [a₁, b₁] at this; omega
  let a₂ : Fin (n + 1) := ⟨s, by omega⟩
  let c₂ : Fin (n + 1) → k := fun j ↦ if hj : (j : ℕ) < s - 1 then a'' ⟨j, hj⟩ else 0
  have hc2 : c₂ a₂ = 0 := by simp [c₂, a₂]
  let E₁ := singleShearGL a₁ b₁ h1 (1 : k)
  let E₂ := rowElemGL a₂ c₂ hc2
  let R := blockMatrixH k n s (n - s + 2) D a' a''
  let R₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    (E₁ : Matrix _ _ k)ᵀ * R * frobMatrix (p ^ e) (E₁ : Matrix _ _ k)
  refine hermitianEquiv_trans p e ((hermitianEquiv_iff _ _ _).mpr ⟨E₁, rfl⟩)
    ((hermitianEquiv_iff _ _ _).mpr ⟨E₂, ?_⟩)
  have hRa1a1 : R a₁ a₁ = 0 := by
    dsimp only [R]; rw [blockMatrixH_row_sub (rfl : (a₁ : ℕ) = s - 1)]
    simp only [show ¬ (a₁ : ℕ) < s - 1 by dsimp [a₁]; omega, ↓reduceDIte]
  have hRa1y (y : Fin (n + 1)) : R a₁ y = if hy : (y : ℕ) < s - 1 then -a' ⟨y, hy⟩ else 0 :=
    blockMatrixH_row_sub (rfl : (a₁ : ℕ) = s - 1)
  have hRxa1 (x : Fin (n + 1)) :
      R x a₁ = if hx : (x : ℕ) < s - 1 then -a'' ⟨x, hx⟩ else if (x : ℕ) = s then 1 else 0 := by
    dsimp only [R]; by_cases hx1 : (x : ℕ) < s - 1
    · rw [blockMatrixH_row_lt hx1]; simp [hx1, show (a₁ : ℕ) = s - 1 from rfl]
    · by_cases hx2 : (x : ℕ) = s - 1
      · rw [blockMatrixH_row_sub hx2]; simp [hx1, show (x : ℕ) ≠ s by omega,
          show ¬ (a₁ : ℕ) < s - 1 by dsimp [a₁]; omega]
      · rw [blockMatrixH_row_mid (by omega) (by omega)]
        simp [hx1, show (a₁ : ℕ) + 1 = s by dsimp [a₁]; omega, eq_comm]
  have hRa2y (y : Fin (n + 1)) : R a₂ y = if (y : ℕ) = s - 1 then 1 else 0 := by
    dsimp only [R]
    rw [blockMatrixH_row_mid (show s - 1 < (a₂ : ℕ) by dsimp [a₂]; omega) (by dsimp [a₂]; omega)]
    simp only [show (a₂ : ℕ) = (y : ℕ) + 1 ↔ (y : ℕ) = s - 1 by dsimp [a₂]; omega]
  have hRxa2 (x : Fin (n + 1)) : R x a₂ = if (x : ℕ) = s + 1 then 1 else 0 := by
    dsimp only [R]; by_cases hx1 : (x : ℕ) < s - 1
    · rw [blockMatrixH_row_lt hx1]; simp [show ¬ (a₂ : ℕ) < s - 1 by dsimp [a₂]; omega,
        show (a₂ : ℕ) ≠ s - 1 by dsimp [a₂]; omega, show (x : ℕ) ≠ s + 1 by omega]
    · by_cases hx2 : (x : ℕ) = s - 1
      · rw [blockMatrixH_row_sub hx2]; simp [show ¬ (a₂ : ℕ) < s - 1 by dsimp [a₂]; omega,
          show (x : ℕ) ≠ s + 1 by omega]
      · rw [blockMatrixH_row_mid (by omega) (by omega)]
  have hR1 (x y : Fin (n + 1)) : R₁ x y =
      R x y + (if (x : ℕ) = s + 1 then R a₁ y else 0) +
        (if (y : ℕ) = s + 1 then R x a₁ else 0) := by
    dsimp only [R₁, E₁]
    rw [singleShearGL_hermitianConj hq a₁ b₁ h1 1 R x y, one_pow, one_mul, mul_one, hRa1a1,
      mul_zero, ite_self, add_zero]
    simp only [one_mul, show x = b₁ ↔ (x : ℕ) = s + 1 from Fin.ext_iff,
      show y = b₁ ↔ (y : ℕ) = s + 1 from Fin.ext_iff]
  have hR1a2a2 : R₁ a₂ a₂ = 0 := by rw [hR1, hRa2y a₂]; simp [a₂, show s ≠ s - 1 by omega]
  have hR1a2y (y : Fin (n + 1)) :
      R₁ a₂ y = (if (y : ℕ) = s - 1 then 1 else 0) + (if (y : ℕ) = s + 1 then 1 else 0) := by
    rw [hR1, hRa2y y, hRxa1 a₂]; simp [a₂, show ¬ s < s - 1 by omega]
  have hR1xa2 (x : Fin (n + 1)) : R₁ x a₂ = if (x : ℕ) = s + 1 then 1 else 0 := by
    rw [hR1, hRxa2 x, hRa1y a₂]; simp [a₂]
  have hc2pow (y : Fin (n + 1)) :
      c₂ y ^ (p ^ e) = if hy : (y : ℕ) < s - 1 then a' ⟨y, hy⟩ else 0 := by
    dsimp only [c₂]; split_ifs with hy <;> [exact ha'' ⟨y, hy⟩; exact zero_pow_pe p e]
  ext i j; rw [coe_rowElemGL, rowElemMat_hermitianConj hq a₂ c₂ hc2 R₁ i j, hc2pow j, hR1a2a2,
    mul_zero, add_zero, hR1a2y j, hR1xa2 i, hR1 i j]
  by_cases hi1 : (i : ℕ) < s - 1
  · have hc2i : c₂ i = a'' ⟨i, hi1⟩ := by simp [c₂, hi1]
    simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte, add_zero, hc2i]
    by_cases hj1 : (j : ℕ) < s - 1
    · dsimp only [R]; rw [blockMatrixH_row_lt hi1, blockMatrixH'_row_lt hi1]
      simp [hj1, show (j : ℕ) ≠ s + 1 by omega, show (j : ℕ) ≠ s - 1 by omega]
    · by_cases hj3 : (j : ℕ) = s + 1
      · simp only [hj3, ↓reduceIte, hRxa1 i, hi1, ↓reduceDIte]
        dsimp only [R]; rw [blockMatrixH_row_lt hi1, blockMatrixH'_row_lt hi1]
        simp [hj3, show ¬ s + 1 < s - 1 by omega, show s + 1 ≠ s - 1 by omega]
      · dsimp only [R]; rw [blockMatrixH_row_lt hi1, blockMatrixH'_row_lt hi1]
        by_cases hj2 : (j : ℕ) = s - 1
        · simp [hj2]
        · simp [hj1, hj2, hj3]
  · by_cases hi2 : (i : ℕ) = s - 1
    · have hc2i : c₂ i = 0 := by simp [c₂, hi2]
      simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte, add_zero, zero_mul, hc2i]
      by_cases hj1 : (j : ℕ) < s - 1
      · dsimp only [R]; rw [blockMatrixH_row_sub hi2, blockMatrixH'_row_sub hi2]
        simp [hj1, show (j : ℕ) ≠ s + 1 by omega]
      · by_cases hj3 : (j : ℕ) = s + 1
        · rw [hRxa1 i, dite_eq_right_iff.mpr fun h ↦ absurd h hi1]
          dsimp only [R]; rw [blockMatrixH_row_sub hi2, blockMatrixH'_row_sub hi2]
          simp [hj3, hi2, show ¬ s + 1 < s - 1 by omega, show (s - 1 : ℕ) ≠ s by omega]
        · dsimp only [R]; rw [blockMatrixH_row_sub hi2, blockMatrixH'_row_sub hi2]; simp [hj1, hj3]
    · by_cases hi3 : (i : ℕ) = s
      · have hc2i : c₂ i = 0 := by simp [c₂, hi3]
        simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte, add_zero, zero_mul, hc2i]
        have hRij : R i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
          dsimp only [R]; exact blockMatrixH_row_mid (by omega) (by omega)
        have hH'ij : blockMatrixH' k n s 0 D a' i j =
            if (j : ℕ) = s + 0 - 1 ∨ (j : ℕ) = s + 0 + 1 then 1 else 0 :=
          blockMatrixH'_row_sr hs1 (show (i : ℕ) = s + 0 by simp [hi3])
        by_cases hj1 : (j : ℕ) = s - 1
        · rw [hRij, hH'ij, hi3]
          simp [hj1, show s - 1 ≠ s + 1 by omega, show s - 1 + 1 = s by omega]
        · by_cases hj2 : (j : ℕ) = s + 1
          · rw [hRxa1 i, dite_eq_right_iff.mpr fun h ↦ absurd h hi1, hRij, hH'ij]
            simp [hi3, hj2, show s ≠ s + 1 + 1 by omega]
          · rw [hRij, hH'ij, hi3]; simp [hj1, hj2, show s ≠ (j : ℕ) + 1 by omega]
      · by_cases hi4 : (i : ℕ) = s + 1
        · have hc2i : c₂ i = 0 := by simp [c₂, show ¬ (i : ℕ) < s - 1 by omega]
          simp only [hi4, ↓reduceIte, hc2i, zero_mul, add_zero, hRa1y j]
          have hRij : R i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
            dsimp only [R]; exact blockMatrixH_row_mid (by omega) (by omega)
          have hH'ij : blockMatrixH' k n s 0 D a' i j = if (j : ℕ) = s + 0 then 1 else 0 :=
            blockMatrixH'_row_sr1 hs1 (show (i : ℕ) = s + 0 + 1 by simp [hi4])
          by_cases hj1 : (j : ℕ) < s - 1
          · rw [hRij, hH'ij, hi4]; simp [hj1, show (j : ℕ) ≠ s + 1 by omega,
              show (j : ℕ) ≠ s by omega, show s ≠ (j : ℕ) by omega]
          · by_cases hj2 : (j : ℕ) = s
            · rw [hRij, hH'ij, hi4]; simp [hj2, show ¬ (s : ℕ) < s - 1 by omega]
            · by_cases hj3 : (j : ℕ) = s + 1
              · simp only [hj3, ↓reduceIte, hRxa1 i, hi1, ↓reduceDIte, hi3, add_zero]
                rw [hRij, hH'ij, hi4]; simp [hj3, show ¬ s + 1 < s - 1 by omega]
              · rw [hRij, hH'ij, hi4]; simp [hj1, hj2, hj3, Ne.symm hj2]
        · have hc2i : c₂ i = 0 := by simp [c₂, hi1]
          simp only [show (i : ℕ) ≠ s + 1 by omega, ↓reduceIte, add_zero, zero_mul, hc2i]
          by_cases hj : (j : ℕ) = s + 1
          · simp only [hj, ↓reduceIte, hRxa1 i, hi1, ↓reduceDIte, hi3, mul_zero, add_zero]
            dsimp only [R]
            rw [blockMatrixH_row_mid (by omega) (by omega), blockMatrixH'_row_gt (by omega)]
          · dsimp only [R]; rw [blockMatrixH_row_mid (by omega) (by omega),
              blockMatrixH'_row_gt (by omega)]; simp [hj]

private lemma hermitianEquiv_H'_last_to_B {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    (e : ℕ) {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n) (heven : Even (n - s))
    (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (a' : Fin (s - 1) → k) :
    HermitianEquiv (p ^ e) (blockMatrixH' k n s (n - s - 2) D a')
      (blockMatrixB k n (s - 1) D (-a')) := by
  have hs1 : 1 ≤ s := by omega
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hns_sum : s + (n - s - 2) = n - 2 := by omega
  let b : Fin (n + 1) := ⟨n - 2, by omega⟩
  have hab : Fin.last n ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
  rw [hermitianEquiv_iff]; refine ⟨singleShearGL (Fin.last n) b hab (-1 : k), ?_⟩
  let H' := blockMatrixH' k n s (n - s - 2) D a'
  have hH'a (x : Fin (n + 1)) : H' x (Fin.last n) = 0 := by
    dsimp only [H']
    rw [blockMatrixH'_col_ge hs1 (by rcases heven with ⟨m, hm⟩; omega)
      (show s + (n - s - 2) ≤ (Fin.last n : ℕ) by simp; omega)]
    simp [x.isLt.ne, Fin.val_last, show n ≠ s + (n - s - 2) + 1 by omega,
      show n ≠ s + (n - s - 2) by omega]
  have hH'arow (y : Fin (n + 1)) : H' (Fin.last n) y = if (y : ℕ) = n - 1 then 1 else 0 := by
    dsimp only [H']; rw [blockMatrixH'_row_gt (by simp; omega)]
    simp only [Fin.val_last, show n = (y : ℕ) + 1 ↔ (y : ℕ) = n - 1 by omega]
  ext i j; rw [singleShearGL_hermitianConj hq (Fin.last n) b hab (-1 : k) H' i j,
    hH'a i, hH'a (Fin.last n), mul_zero, ite_self, mul_zero, ite_self, add_zero, add_zero,
    hH'arow j]
  have hbi : i = b ↔ (i : ℕ) = n - 2 := by simp [b, Fin.ext_iff]
  dsimp only [H']
  rcases lt_or_ge (i : ℕ) (n - 2) with hi | hi
  · simp only [show i ≠ b from fun h ↦ by rw [hbi] at h; omega, ↓reduceIte, add_zero]
    by_cases hi1 : (i : ℕ) < s - 1
    · rw [blockMatrixH'_row_lt hi1, blockMatrixB_row_lt hi1]
    · by_cases hi2 : (i : ℕ) = s - 1
      · rw [blockMatrixH'_row_sub hi2, blockMatrixB_row_eq hi2]; simp
      · by_cases hi3 : (i : ℕ) = s
        · rw [blockMatrixH'_row_s hs1 (by omega) hi3, blockMatrixB_row_gt (by omega), hi3]
          simp only [show s = (j : ℕ) + 1 ↔ (j : ℕ) = s - 1 by omega]
        · rw [blockMatrixH'_row_mid (by omega) (by omega), blockMatrixB_row_gt (by omega)]
  · by_cases hi1 : (i : ℕ) = n - 2
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hbi.mpr hi1)).elim,
        blockMatrixH'_row_sr hs1 (by omega : (i : ℕ) = s + (n - s - 2)),
        blockMatrixB_row_gt (by omega), hns_sum, hi1]
      by_cases hj1 : (j : ℕ) = n - 3
      · simp [hj1, show n - 3 ≠ n - 1 by omega, show n - 2 = n - 3 + 1 by omega]
      · by_cases hj2 : (j : ℕ) = n - 1
        · simp [hj2, show n - 2 ≠ n - 1 + 1 by omega, show n - 1 ≠ n - 2 - 1 by omega,
            show n - 2 + 2 = n by omega]
        · simp [hj2, show n - 2 ≠ (j : ℕ) + 1 by omega, show (j : ℕ) ≠ n - 2 - 1 by omega,
            show (j : ℕ) ≠ n - 2 + 1 by omega]
    · by_cases hi2 : (i : ℕ) = n - 1
      · simp only [show i ≠ b from fun h ↦ hi1 (hbi.mp h), ↓reduceIte, add_zero]
        rw [blockMatrixH'_row_sr1 hs1 (by omega : (i : ℕ) = s + (n - s - 2) + 1),
          blockMatrixB_row_gt (by omega), hns_sum, hi2]
        simp only [show n - 1 = (j : ℕ) + 1 ↔ (j : ℕ) = n - 2 by omega]
      · simp only [show i ≠ b from fun h ↦ hi1 (hbi.mp h), ↓reduceIte, add_zero]
        rw [blockMatrixH'_row_gt (by omega), blockMatrixB_row_gt (by omega)]

/-- **Lemma 2.7(2)** ( `Thesis.tex:261-274, 280-452`): if `1 ≤ s ≤ n`,
`n - s + 1` is odd, and `a ≠ 0`, then `P_s ~ B_{s - 1}` for some `(s - 1) × (s - 1)` matrix `D`
and `(s - 1)`-vector `b`. -/
theorem exists_hermitianEquiv_blockMatrixB_of_odd {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (hodd : Odd (n - s + 1)) {a : Fin s → k} (ha : a ≠ 0) :
    ∃ (D : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (b : Fin (s - 1) → k),
      HermitianEquiv (p ^ e) (blockMatrixP k n s a) (blockMatrixB k n (s - 1) D b) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨a', hP'⟩ := exists_hermitianEquiv_P_last_one p e hs1 hs ha
  obtain ⟨a'', ha''_vec⟩ := exists_vec_pow_eq hq a'
  have ha'' : ∀ m : Fin (s - 1), a'' m ^ (p ^ e) = a' m := fun m ↦ congrFun ha''_vec m
  let D : Matrix (Fin (s - 1)) (Fin (s - 1)) k := 1 + Matrix.of fun i j ↦ a'' i * a' j
  have hQ : HermitianEquiv (p ^ e) (blockMatrixP k n s a) (matrixQ n s D a' a'') :=
    hermitianEquiv_trans p e hP' (hermitianEquiv_P_to_Q p e hs1 hs a' a'' ha'')
  by_cases hsn : s = n
  · subst hsn
    exact ⟨D, -a', hermitianEquiv_trans p e hQ (hermitianEquiv_Q_n_to_B p e hs1 D a' a'')⟩
  · have hns_ge2 : 2 ≤ n - s := by rcases hodd with ⟨m, hm⟩; omega
    obtain ⟨m, hm⟩ : Even (n - s) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hm_pos : 1 ≤ m := by omega
    have hQH2 : HermitianEquiv (p ^ e) (matrixQ n s D a' a'') (blockMatrixH k n s 2 D a' a'') :=
      hermitianEquiv_Q_to_H2 p e hs1 (by omega) D a' a''
    have hH_iter : ∀ (t : ℕ), 2 * t + 2 ≤ n - s →
        HermitianEquiv (p ^ e) (blockMatrixH k n s 2 D a' a'')
          (blockMatrixH k n s (2 * t + 2) D a' a'') := by
      intro t ht; induction t with
      | zero => exact hermitianEquiv_refl hq _
      | succ t ih =>
        refine hermitianEquiv_trans p e (ih (by omega)) ?_
        simpa [Nat.mul_add] using
          hermitianEquiv_blockMatrixH_add_two p e n s (2 * t + 2) hs1 (by omega) (by omega) D a' a''
    have hH_end : HermitianEquiv (p ^ e) (blockMatrixH k n s 2 D a' a'')
        (blockMatrixH k n s (n - s) D a' a'') := by
      simpa [show 2 * (m - 1) + 2 = n - s by omega] using hH_iter (m - 1) (by omega)
    have hPR : HermitianEquiv (p ^ e) (blockMatrixP k n s a)
        (blockMatrixH k n s (n - s + 2) D a' a'') :=
      hermitianEquiv_trans p e hQ (hermitianEquiv_trans p e hQH2 (hermitianEquiv_trans p e hH_end
        (hermitianEquiv_H_to_R p e hs1 (by omega) D a' a'')))
    by_cases hs1' : s = 1
    · subst hs1'; refine ⟨D, -a', hermitianEquiv_trans p e hPR ?_⟩
      rw [R_one_eq_normalFormMatrix n (by omega), blockMatrixB_zero]
      exact hermitianEquiv_refl hq _
    · have hs2 : 2 ≤ s := by omega
      have hRR' : HermitianEquiv (p ^ e) (blockMatrixH k n s (n - s + 2) D a' a'')
          (blockMatrixH' k n s 0 D a') := hermitianEquiv_R_to_R' p e hs2 (by omega) D a' a'' ha''
      have hH'_iter : ∀ (t : ℕ), 2 * t ≤ n - s - 2 →
          HermitianEquiv (p ^ e) (blockMatrixH' k n s 0 D a')
            (blockMatrixH' k n s (2 * t) D a') := by
        intro t ht; induction t with
        | zero => exact hermitianEquiv_refl hq _
        | succ t ih =>
          refine hermitianEquiv_trans p e (ih (by omega)) ?_
          simpa [Nat.mul_add] using hermitianEquiv_blockMatrixH'_add_two_aux p e n s (2 * t) hs1
            (by omega) (by omega) D a'
      have hH'_end : HermitianEquiv (p ^ e) (blockMatrixH' k n s 0 D a')
          (blockMatrixH' k n s (n - s - 2) D a') := by
        simpa [show 2 * (m - 1) = n - s - 2 by omega] using hH'_iter (m - 1) (by omega)
      exact ⟨D, -a', hermitianEquiv_trans p e hPR (hermitianEquiv_trans p e hRR'
        (hermitianEquiv_trans p e hH'_end (hermitianEquiv_H'_last_to_B p e hs2 (by omega) ⟨m, hm⟩
          D a')))⟩

/-- Special case of **Lemma 2.7(2)** (`Thesis.tex:274`): if `n ≥ 1` is odd and `a ≠ 0`, then
`P_1 ~ W_0`. -/
theorem hermitianEquiv_normalFormMatrix_zero_of_odd {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {a : Fin 1 → k} (ha : a ≠ 0) :
    HermitianEquiv (p ^ e) (blockMatrixP k n 1 a) (normalFormMatrix k n 0) := by
  have hodd' : Odd (n - 1 + 1) := by rwa [Nat.sub_add_cancel hn]
  obtain ⟨D, b, h⟩ := exists_hermitianEquiv_blockMatrixB_of_odd p e (le_refl 1) hn hodd' ha
  change HermitianEquiv (p ^ e) (blockMatrixP k n 1 a) (blockMatrixB k n 0 D b) at h
  rwa [blockMatrixB_zero] at h

end BlockMatrixPBAndLemma4

end Papers.arxiv_1604_01936
