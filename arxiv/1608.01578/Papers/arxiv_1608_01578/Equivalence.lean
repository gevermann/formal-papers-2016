module

public import Papers.arxiv_1608_01578.Operations

/-!
# Identity Equivalence Relations and Congruence Theorems

This module formalizes left and right identity equivalence (`~_ℓ` and `~_r`), reducible and
irreducible matrices, unique irreducible representatives of equivalence classes, and the
congruence theorems for semi-tensor addition and semi-tensor product from Section 1.3 of
Kuize Zhang, "Basis for the linear space of matrices under equivalence" (`arXiv:1608.01578v1`).

## Main declarations

* `Papers.arxiv_1608_01578.LeftIdEquiv`, `Papers.arxiv_1608_01578.RightIdEquiv`: left and right
  identity equivalence relations (Definition 5) and their equivalence proofs (Remark 6).
* `Papers.arxiv_1608_01578.IsReducible`, `Papers.arxiv_1608_01578.IsIrreducible`: reducible and
  irreducible matrices (Definition 7).
* `Papers.arxiv_1608_01578.existsUnique_irreducible`: existence and uniqueness of the irreducible
  representative in each left identity equivalence class (Theorem 8).
* `Papers.arxiv_1608_01578.eq_kronOne_of_leftIdEquiv_irreducible`: characterization of the
  equivalence class of an irreducible matrix `A₀` as `{A₀ ⊗ I_s | s ≥ 1}` (Corollary 9).
* `Papers.arxiv_1608_01578.leftSta_congruence`: `~_ℓ` is a congruence for `∔` on `𝓜_μ`
  (Theorem 10).
* `Papers.arxiv_1608_01578.leftStp_congruence`: `~_ℓ` is a congruence for `⋉` on `𝓜`
  (Proposition 12).

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 1.3
(Definition 5, Remark 6, Definition 7, Theorem 8, Corollary 9, Equation (8),
Theorem 10, Equations (10)–(11), Proposition 12).

## Formalization Notes

In Corollary 9 (Equation (8)) and the proof of Proposition 12, the
source writes `s = 0, 1, 2, …`; since matrix dimensions in `𝓜` are positive integers
(`s ∈ ℤ_+`), the index starts at `s = 1` (`0 < s`).
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

section PosMatrixKronOne

private theorem PosMatrix.val_eq_of_eq {A B : PosMatrix} (h : A = B) (hrow : A.rows = B.rows)
    (hcol : A.cols = B.cols) :
    A.val.submatrix (Fin.cast hrow.symm) (Fin.cast hcol.symm) = B.val := by
  subst h; rfl

private theorem PosMatrix.ext_of_submatrix {A B : PosMatrix} (hrow : A.rows = B.rows)
    (hcol : A.cols = B.cols)
    (hval : A.val.submatrix (Fin.cast hrow.symm) (Fin.cast hcol.symm) = B.val) :
    A = B := by
  rcases A with ⟨m, n, hm, hn, v⟩
  rcases B with ⟨m', n', hm', hn', w⟩
  dsimp at hrow hcol hval
  subst hrow; subst hcol
  have hv : v = w := by simpa using hval
  subst hv; rfl

/-- Characterization of `A.kronOne hs = B.kronOne ht` via explicit row/column dimension casts. -/
theorem PosMatrix.kronOne_eq_iff (A B : PosMatrix) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    A.kronOne hs = B.kronOne ht ↔
      ∃ (hrow : A.rows * s = B.rows * t) (hcol : A.cols * s = B.cols * t),
        (kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)).submatrix
            (Fin.cast hrow.symm) (Fin.cast hcol.symm) =
          kroneckerReindex B.val (1 : Matrix (Fin t) (Fin t) ℝ) := by
  constructor
  · intro h
    have hrow : A.rows * s = B.rows * t := congr_arg PosMatrix.rows h
    have hcol : A.cols * s = B.cols * t := congr_arg PosMatrix.cols h
    exact ⟨hrow, hcol, PosMatrix.val_eq_of_eq h hrow hcol⟩
  · rintro ⟨hrow, hcol, hval⟩
    exact PosMatrix.ext_of_submatrix hrow hcol hval

/-- Right-tensoring with `I_1` leaves `A : PosMatrix` unchanged. -/
@[simp]
theorem PosMatrix.kronOne_one (A : PosMatrix) : A.kronOne zero_lt_one = A := by
  refine PosMatrix.ext_of_submatrix (mul_one A.rows) (mul_one A.cols) ?_
  ext i j
  change kroneckerReindex A.val (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Fin.cast (mul_one A.rows).symm i) (Fin.cast (mul_one A.cols).symm j) = A.val i j
  rw [kroneckerReindex_apply, Subsingleton.elim (Fin.modNat _) (Fin.modNat _),
    Matrix.one_apply_eq, mul_one]
  congr 1 <;> exact Fin.ext (Nat.div_one _)

/-- Nested right identity Kronecker products collapse: `(A ⊗ I_s) ⊗ I_t = A ⊗ I_{s * t}`. -/
theorem PosMatrix.kronOne_kronOne (A : PosMatrix) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    (A.kronOne hs).kronOne ht = A.kronOne (Nat.mul_pos hs ht) := by
  rw [PosMatrix.kronOne_eq_iff]
  refine ⟨Nat.mul_assoc A.rows s t, Nat.mul_assoc A.cols s t, ?_⟩
  exact kroneckerReindex_one_kroneckerReindex_one A.val

/-- Right-tensoring with `I_s` (`0 < s`) is injective on `PosMatrix`. -/
theorem PosMatrix.kronOne_inj {A B : PosMatrix} {s : ℕ} (hs : 0 < s)
    (h : A.kronOne hs = B.kronOne hs) : A = B := by
  have hrow : A.rows = B.rows := Nat.eq_of_mul_eq_mul_right hs (congr_arg PosMatrix.rows h)
  have hcol : A.cols = B.cols := Nat.eq_of_mul_eq_mul_right hs (congr_arg PosMatrix.cols h)
  obtain ⟨hrow', hcol', hval⟩ := (PosMatrix.kronOne_eq_iff A B hs hs).mp h
  rcases A with ⟨m, n, hm, hn, v⟩
  rcases B with ⟨m', n', hm', hn', w⟩
  dsimp at hrow hcol hrow' hcol' hval
  subst hrow; subst hcol
  have hval' : kroneckerReindex v (1 : Matrix (Fin s) (Fin s) ℝ) =
      kroneckerReindex w (1 : Matrix (Fin s) (Fin s) ℝ) := by
    simpa using hval
  have hvw := kroneckerReindex_one_injective hs hval'
  subst hvw
  rfl

end PosMatrixKronOne

section EquivalenceRelations

/-- Left identity equivalence `A ~_ℓ B`: there exist `s, t ≥ 1` such that `A ⊗ I_s = B ⊗ I_t`
(Definition 5(1)). -/
def LeftIdEquiv (A B : PosMatrix) : Prop :=
  ∃ (s t : ℕ) (hs : 0 < s) (ht : 0 < t), A.kronOne hs = B.kronOne ht

/-- Left-tensoring `A : PosMatrix` with the `s × s` identity matrix (`0 < s`). -/
def PosMatrix.oneKron (A : PosMatrix) {s : ℕ} (hs : 0 < s) : PosMatrix where
  rows := s * A.rows
  cols := s * A.cols
  rows_pos := Nat.mul_pos hs A.rows_pos
  cols_pos := Nat.mul_pos hs A.cols_pos
  val := kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) A.val

/-- Right identity equivalence `A ~_r B`: there exist `s, t ≥ 1` such that `I_s ⊗ A = I_t ⊗ B`
(Definition 5(2)). -/
def RightIdEquiv (A B : PosMatrix) : Prop :=
  ∃ (s t : ℕ) (hs : 0 < s) (ht : 0 < t), A.oneKron hs = B.oneKron ht

/-- Reflexivity of left identity equivalence (Remark 6(i)). -/
theorem leftIdEquiv_refl (A : PosMatrix) : LeftIdEquiv A A :=
  ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩

/-- Symmetry of left identity equivalence (Remark 6(ii)). -/
theorem leftIdEquiv_symm {A B : PosMatrix} (h : LeftIdEquiv A B) : LeftIdEquiv B A := by
  rcases h with ⟨s, t, hs, ht, hst⟩
  exact ⟨t, s, ht, hs, hst.symm⟩

/-- Transitivity of left identity equivalence (Remark 6(iii)). -/
theorem leftIdEquiv_trans {A B C : PosMatrix} (hAB : LeftIdEquiv A B) (hBC : LeftIdEquiv B C) :
    LeftIdEquiv A C := by
  rcases hAB with ⟨s₁, t₁, hs₁, ht₁, h₁⟩
  rcases hBC with ⟨s₂, t₂, hs₂, ht₂, h₂⟩
  refine ⟨s₁ * s₂, t₂ * t₁, Nat.mul_pos hs₁ hs₂, Nat.mul_pos ht₂ ht₁, ?_⟩
  calc
    A.kronOne (Nat.mul_pos hs₁ hs₂) = (A.kronOne hs₁).kronOne hs₂ :=
      (A.kronOne_kronOne hs₁ hs₂).symm
    _ = (B.kronOne ht₁).kronOne hs₂ := by rw [h₁]
    _ = B.kronOne (Nat.mul_pos ht₁ hs₂) := B.kronOne_kronOne ht₁ hs₂
    _ = B.kronOne (Nat.mul_pos hs₂ ht₁) := by congr 1; exact Nat.mul_comm t₁ s₂
    _ = (B.kronOne hs₂).kronOne ht₁ := (B.kronOne_kronOne hs₂ ht₁).symm
    _ = (C.kronOne ht₂).kronOne ht₁ := by rw [h₂]
    _ = C.kronOne (Nat.mul_pos ht₂ ht₁) := C.kronOne_kronOne ht₂ ht₁

/-- Left identity equivalence is an equivalence relation (Remark 6). -/
theorem leftIdEquiv_equivalence : Equivalence LeftIdEquiv where
  refl := leftIdEquiv_refl
  symm := leftIdEquiv_symm
  trans := leftIdEquiv_trans

/-- `A` and `A.kronOne hs` are left identity equivalent for any `0 < s`. -/
theorem leftIdEquiv_kronOne (A : PosMatrix) {s : ℕ} (hs : 0 < s) :
    LeftIdEquiv A (A.kronOne hs) :=
  ⟨s, 1, hs, zero_lt_one, by simp⟩

/-- Reflexivity of right identity equivalence (Remark 6(i)). -/
theorem rightIdEquiv_refl (A : PosMatrix) : RightIdEquiv A A :=
  ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩

/-- Symmetry of right identity equivalence (Remark 6(ii)). -/
theorem rightIdEquiv_symm {A B : PosMatrix} (h : RightIdEquiv A B) : RightIdEquiv B A := by
  rcases h with ⟨s, t, hs, ht, hst⟩
  exact ⟨t, s, ht, hs, hst.symm⟩

private theorem PosMatrix.oneKron_oneKron (A : PosMatrix) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    (A.oneKron hs).oneKron ht = A.oneKron (Nat.mul_pos ht hs) := by
  refine PosMatrix.ext_of_submatrix
    (Nat.mul_assoc t s A.rows).symm (Nat.mul_assoc t s A.cols).symm ?_
  ext i j
  dsimp [PosMatrix.oneKron] at i j ⊢
  have hassoc := congr_fun (congr_fun
    (kroneckerReindex_assoc (1 : Matrix (Fin t) (Fin t) ℝ) (1 : Matrix (Fin s) (Fin s) ℝ) A.val)
    (Fin.cast (Nat.mul_assoc t s A.rows) i))
    (Fin.cast (Nat.mul_assoc t s A.cols) j)
  rw [kroneckerReindex_one_one] at hassoc
  exact hassoc.symm

/-- Transitivity of right identity equivalence (Remark 6(iii)). -/
theorem rightIdEquiv_trans {A B C : PosMatrix} (hAB : RightIdEquiv A B) (hBC : RightIdEquiv B C) :
    RightIdEquiv A C := by
  rcases hAB with ⟨s₁, t₁, hs₁, ht₁, h₁⟩
  rcases hBC with ⟨s₂, t₂, hs₂, ht₂, h₂⟩
  refine ⟨s₂ * s₁, t₁ * t₂, Nat.mul_pos hs₂ hs₁, Nat.mul_pos ht₁ ht₂, ?_⟩
  calc
    A.oneKron (Nat.mul_pos hs₂ hs₁) = (A.oneKron hs₁).oneKron hs₂ :=
      (A.oneKron_oneKron hs₁ hs₂).symm
    _ = (B.oneKron ht₁).oneKron hs₂ := by rw [h₁]
    _ = B.oneKron (Nat.mul_pos hs₂ ht₁) := B.oneKron_oneKron ht₁ hs₂
    _ = B.oneKron (Nat.mul_pos ht₁ hs₂) := by congr 1; exact Nat.mul_comm s₂ t₁
    _ = (B.oneKron hs₂).oneKron ht₁ := (B.oneKron_oneKron hs₂ ht₁).symm
    _ = (C.oneKron ht₂).oneKron ht₁ := by rw [h₂]
    _ = C.oneKron (Nat.mul_pos ht₁ ht₂) := C.oneKron_oneKron ht₂ ht₁

/-- Right identity equivalence is an equivalence relation (Remark 6). -/
theorem rightIdEquiv_equivalence : Equivalence RightIdEquiv where
  refl := rightIdEquiv_refl
  symm := rightIdEquiv_symm
  trans := rightIdEquiv_trans

end EquivalenceRelations

section Irreducibility

/-- A matrix `A ∈ 𝓜` is reducible if `A = B ⊗ I_s` for some `B ∈ 𝓜` and `s ≥ 2`
(Definition 7(2)). -/
def IsReducible (A : PosMatrix) : Prop :=
  ∃ (B : PosMatrix) (s : ℕ) (hs : 2 ≤ s), A = B.kronOne (Nat.lt_of_lt_of_le zero_lt_two hs)

/-- A matrix `A ∈ 𝓜` is irreducible if it is not reducible (Definition 7(2)). -/
def IsIrreducible (A : PosMatrix) : Prop :=
  ¬ IsReducible A

/-- Every equivalence class `⟨A⟩` contains at least one irreducible matrix (Theorem 8). -/
theorem exists_irreducible (A : PosMatrix) :
    ∃ A₀ : PosMatrix, LeftIdEquiv A A₀ ∧ IsIrreducible A₀ := by
  induction hn : A.rows using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    subst hn
    by_cases hirr : IsIrreducible A
    · exact ⟨A, leftIdEquiv_refl A, hirr⟩
    · simp only [IsIrreducible, not_not, IsReducible] at hirr
      rcases hirr with ⟨B, s, hs, rfl⟩
      have hs_pos : 0 < s := Nat.lt_of_lt_of_le zero_lt_two hs
      have hlt : B.rows < (B.kronOne hs_pos).rows := by
        rw [PosMatrix.kronOne_rows]
        calc
          B.rows = B.rows * 1 := (mul_one B.rows).symm
          _ < B.rows * s := Nat.mul_lt_mul_of_pos_left (by omega) B.rows_pos
      obtain ⟨A₀, hBA₀, hA₀⟩ := ih B.rows hlt B rfl
      exact ⟨A₀, leftIdEquiv_trans (leftIdEquiv_symm (leftIdEquiv_kronOne B hs_pos)) hBA₀, hA₀⟩

/-- Characterization of the equivalence class of an irreducible matrix `A₀`: every `B ~ A₀` has
the form `B = A₀ ⊗ I_s` for some `s ≥ 1` (Corollary 9, Equation (8)). -/
theorem eq_kronOne_of_leftIdEquiv_irreducible {A₀ B : PosMatrix}
    (hA₀ : IsIrreducible A₀) (heq : LeftIdEquiv A₀ B) :
    ∃ (s : ℕ) (hs : 0 < s), B = A₀.kronOne hs := by
  rcases heq with ⟨s, t, hs, ht, hst⟩
  set g := Nat.gcd s t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hs
  set s' := s / g
  set t' := t / g
  have hs_eq : s' * g = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have ht_eq : t' * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have hs' : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left s t)) hg
  have ht' : 0 < t' := Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right s t)) hg
  have hcop : Nat.Coprime s' t' := Nat.coprime_div_gcd_div_gcd hg
  have hst' : A₀.kronOne hs' = B.kronOne ht' := by
    apply PosMatrix.kronOne_inj hg
    rw [A₀.kronOne_kronOne hs' hg, B.kronOne_kronOne ht' hg]
    have h1 : A₀.kronOne (Nat.mul_pos hs' hg) = A₀.kronOne hs := by
      congr 1
    have h2 : B.kronOne (Nat.mul_pos ht' hg) = B.kronOne ht := by
      congr 1
    rw [h1, h2, hst]
  obtain ⟨hrow, hcol, hval⟩ := (PosMatrix.kronOne_eq_iff B A₀ ht' hs').mp hst'.symm
  obtain ⟨m₀, n₀, hm₀, hn₀, C, hC⟩ :=
    exists_eq_kroneckerReindex_one_of_coprime ht' hs' hcop.symm hrow hcol B.val A₀.val hval
  have hm₀_pos : 0 < m₀ := by
    have : 0 < m₀ * t' := hm₀ ▸ A₀.rows_pos
    exact Nat.pos_of_mul_pos_right this
  have hn₀_pos : 0 < n₀ := by
    have : 0 < n₀ * t' := hn₀ ▸ A₀.cols_pos
    exact Nat.pos_of_mul_pos_right this
  let C' : PosMatrix := ⟨m₀, n₀, hm₀_pos, hn₀_pos, C⟩
  have hA₀_eq : A₀ = C'.kronOne ht' := by
    refine PosMatrix.ext_of_submatrix hm₀ hn₀ ?_
    ext i j
    have hij := congr_fun (congr_fun hC ⟨i.1, hm₀ ▸ i.2⟩) ⟨j.1, hn₀ ▸ j.2⟩
    simp only [Matrix.submatrix_apply, Fin.cast_mk] at hij
    exact hij
  have ht'_eq_one : t' = 1 := by
    by_contra hne
    have hge2 : 2 ≤ t' := by omega
    exact hA₀ ⟨C', t', hge2, hA₀_eq⟩
  refine ⟨s', hs', ?_⟩
  calc
    B = B.kronOne zero_lt_one := B.kronOne_one.symm
    _ = B.kronOne ht' := by congr 1; exact ht'_eq_one.symm
    _ = A₀.kronOne hs' := hst'.symm

/-- Uniqueness of the irreducible representative in `⟨A⟩` (Theorem 8). -/
theorem unique_irreducible {A₀ A₁ : PosMatrix}
    (hA₀ : IsIrreducible A₀) (hA₁ : IsIrreducible A₁) (heq : LeftIdEquiv A₀ A₁) :
    A₀ = A₁ := by
  obtain ⟨s, hs, rfl⟩ := eq_kronOne_of_leftIdEquiv_irreducible hA₀ heq
  have hs1 : s = 1 := by
    by_contra hne
    exact hA₁ ⟨A₀, s, by omega, rfl⟩
  subst hs1
  exact A₀.kronOne_one.symm

/-- Existence and uniqueness of the irreducible representative in `⟨A⟩` (Theorem 8). -/
theorem existsUnique_irreducible (A : PosMatrix) :
    ∃! A₀ : PosMatrix, LeftIdEquiv A A₀ ∧ IsIrreducible A₀ := by
  obtain ⟨A₀, heq, hirr⟩ := exists_irreducible A
  exact ⟨A₀, ⟨heq, hirr⟩, fun A₁ ⟨heq₁, hirr₁⟩ ↦
    unique_irreducible hirr₁ hirr (leftIdEquiv_trans (leftIdEquiv_symm heq₁) heq)⟩

/-- Minimal-row characterization: the unique irreducible element `A₀ ∈ ⟨B⟩` has minimal row
count among all elements of `⟨B⟩` (Theorem 8, lines 284–285). -/
theorem irreducible_rows_le {A₀ B : PosMatrix}
    (hA₀ : IsIrreducible A₀) (heq : LeftIdEquiv A₀ B) :
    A₀.rows ≤ B.rows := by
  obtain ⟨s, hs, rfl⟩ := eq_kronOne_of_leftIdEquiv_irreducible hA₀ heq
  rw [PosMatrix.kronOne_rows]
  exact Nat.le_mul_of_pos_right A₀.rows hs

end Irreducibility

section Congruence

/-- Left identity equivalence preserves row-to-column ratio. -/
theorem PosMatrix.ratio_eq_of_leftIdEquiv {A B : PosMatrix} (heq : LeftIdEquiv A B) :
    A.ratio = B.ratio := by
  rcases heq with ⟨s, t, hs, ht, hst⟩
  have hrow : (A.rows : ℚ) * s = (B.rows : ℚ) * t := by exact_mod_cast congr_arg PosMatrix.rows hst
  have hcol : (A.cols : ℚ) * s = (B.cols : ℚ) * t := by exact_mod_cast congr_arg PosMatrix.cols hst
  have hAc : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
  have hBc : (B.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt B.cols_pos)
  have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have ht' : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [PosMatrix.ratio_def, PosMatrix.ratio_def, div_eq_div_iff hAc hBc]
  have h1 : (A.rows : ℚ) * (B.cols : ℚ) * (s * t) =
      ((A.rows : ℚ) * s) * ((B.cols : ℚ) * t) := by ring
  have h2 : (B.rows : ℚ) * (A.cols : ℚ) * (s * t) =
      ((B.rows : ℚ) * t) * ((A.cols : ℚ) * s) := by ring
  have hst0 : (s : ℚ) * t ≠ 0 := mul_ne_zero hs' ht'
  apply mul_right_cancel₀ hst0
  rw [h1, h2, hrow, hcol, mul_comm]

private theorem kron_one_kron_one_eq {r c s₁ t₁ s₂ t₂ : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (h : s₁ * t₁ = s₂ * t₂) :
    (kroneckerReindex (kroneckerReindex M (1 : Matrix (Fin s₁) (Fin s₁) ℝ))
      (1 : Matrix (Fin t₁) (Fin t₁) ℝ)).submatrix
      (Fin.cast (by rw [Nat.mul_assoc, ← h, ← Nat.mul_assoc]))
      (Fin.cast (by rw [Nat.mul_assoc, ← h, ← Nat.mul_assoc])) =
    kroneckerReindex (kroneckerReindex M (1 : Matrix (Fin s₂) (Fin s₂) ℝ))
      (1 : Matrix (Fin t₂) (Fin t₂) ℝ) := by
  ext i j
  have hi1 : i.1 < r * (s₁ * t₁) := calc
    i.1 < r * s₂ * t₂ := i.2
    _ = r * (s₂ * t₂) := Nat.mul_assoc r s₂ t₂
    _ = r * (s₁ * t₁) := by rw [h]
  have hj1 : j.1 < c * (s₁ * t₁) := calc
    j.1 < c * s₂ * t₂ := j.2
    _ = c * (s₂ * t₂) := Nat.mul_assoc c s₂ t₂
    _ = c * (s₁ * t₁) := by rw [h]
  have hi2 : i.1 < r * (s₂ * t₂) := Nat.mul_assoc r s₂ t₂ ▸ i.2
  have hj2 : j.1 < c * (s₂ * t₂) := Nat.mul_assoc c s₂ t₂ ▸ j.2
  have h1 := congr_fun (congr_fun
    (kroneckerReindex_one_kroneckerReindex_one (s := s₁) (t := t₁) M) ⟨i.1, hi1⟩) ⟨j.1, hj1⟩
  have h2 := congr_fun (congr_fun
    (kroneckerReindex_one_kroneckerReindex_one (s := s₂) (t := t₂) M) ⟨i.1, hi2⟩) ⟨j.1, hj2⟩
  simp only [Matrix.submatrix_apply] at h1 h2
  have h3 :
      kroneckerReindex M (1 : Matrix (Fin (s₁ * t₁)) (Fin (s₁ * t₁)) ℝ) ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ =
      kroneckerReindex M (1 : Matrix (Fin (s₂ * t₂)) (Fin (s₂ * t₂)) ℝ) ⟨i.1, hi2⟩ ⟨j.1, hj2⟩ := by
    simp only [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat, h]
  exact Eq.trans h1 (Eq.trans h3 h2.symm)

private theorem posMatrix_eq_of_entry {A B : PosMatrix}
    (hrow : A.rows = B.rows) (hcol : A.cols = B.cols)
    (hval : ∀ (i : Fin B.rows) (j : Fin B.cols),
      A.val ⟨i.1, hrow.symm ▸ i.2⟩ ⟨j.1, hcol.symm ▸ j.2⟩ = B.val i j) : A = B := by
  refine PosMatrix.ext_of_submatrix hrow hcol ?_
  ext i j
  exact hval i j

/-- Key identity in Zhang's proof of Theorem 10 (Equation (10)):
`(A₀ ⊗ I_s) ∔ (B₀ ⊗ I_p)` is left identity equivalent to `A₀ ∔ B₀`. -/
theorem leftSta_kronOne_leftIdEquiv {μ : ℚ} (A₀ B₀ : RatioMatrix μ) {s p : ℕ}
    (hs : 0 < s) (hp : 0 < p) :
    LeftIdEquiv ((A₀.kronOne hs).leftSta (B₀.kronOne hp)).toPosMatrix
      (A₀.leftSta B₀).toPosMatrix := by
  set n := A₀.rows
  set m := B₀.rows
  set R := Nat.lcm n m
  set T := Nat.lcm (n * s) (m * p)
  have hn : 0 < n := A₀.rows_pos
  have hm : 0 < m := B₀.rows_pos
  have hR : 0 < R := Nat.lcm_pos hn hm
  have hT : 0 < T := Nat.lcm_pos (Nat.mul_pos hn hs) (Nat.mul_pos hm hp)
  have hR_dvd_T : R ∣ T := Nat.lcm_dvd
    (dvd_trans (dvd_mul_right n s) (Nat.dvd_lcm_left (n * s) (m * p)))
    (dvd_trans (dvd_mul_right m p) (Nat.dvd_lcm_right (n * s) (m * p)))
  set k := T / R
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hT hR_dvd_T) hR
  have hrow : T = R * k := (Nat.mul_div_cancel' hR_dvd_T).symm
  have hcol : (A₀.cols * s) * (T / (n * s)) = (A₀.cols * (R / n)) * k := by
    apply Nat.eq_of_mul_eq_mul_left hn
    have h1 : n * ((A₀.cols * s) * (T / (n * s))) = A₀.cols * ((n * s) * (T / (n * s))) := by ring
    have h2 : n * ((A₀.cols * (R / n)) * k) = A₀.cols * ((n * (R / n)) * k) := by ring
    rw [h1, h2, Nat.mul_div_cancel' (Nat.dvd_lcm_left (n * s) (m * p)),
      Nat.mul_div_cancel' (Nat.dvd_lcm_left n m), ← hrow]
  have hs_fac : s * (T / (n * s)) = (R / n) * k := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * (s * (T / (n * s))) = (n * s) * (T / (n * s)) := by ring
      _ = T := Nat.mul_div_cancel' (Nat.dvd_lcm_left (n * s) (m * p))
      _ = R * k := hrow
      _ = (n * (R / n)) * k := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n m)]
      _ = n * ((R / n) * k) := by ring
  have hp_fac : p * (T / (m * p)) = (R / m) * k := by
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      m * (p * (T / (m * p))) = (m * p) * (T / (m * p)) := by ring
      _ = T := Nat.mul_div_cancel' (Nat.dvd_lcm_right (n * s) (m * p))
      _ = R * k := hrow
      _ = (m * (R / m)) * k := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right n m)]
      _ = m * ((R / m) * k) := by ring
  refine ⟨1, k, zero_lt_one, hk, posMatrix_eq_of_entry ?_ ?_ fun i j ↦ ?_⟩
  · simp only [PosMatrix.kronOne_rows, RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSta_rows,
      RatioMatrix.kronOne_rows, mul_one]
    exact hrow
  · simp only [PosMatrix.kronOne_cols, RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSta_cols,
      RatioMatrix.kronOne_cols, mul_one]
    exact hcol
  · have hrat_kron : (A₀.rows * s) * (B₀.cols * p) = (B₀.rows * p) * (A₀.cols * s) := calc
      (A₀.rows * s) * (B₀.cols * p) = (A₀.rows * B₀.cols) * (s * p) := by ring
      _ = (B₀.rows * A₀.cols) * (s * p) := by rw [RatioMatrix.mul_cols_eq_rows_mul A₀ B₀]
      _ = (B₀.rows * p) * (A₀.cols * s) := by ring
    have hi_Rk : i.1 < R * k := by
      simpa only [PosMatrix.kronOne_rows, RatioMatrix.toPosMatrix_rows,
        RatioMatrix.leftSta_rows] using i.2
    have hj_col : j.1 < A₀.cols * (R / n) * k := by
      simpa only [PosMatrix.kronOne_cols, RatioMatrix.toPosMatrix_cols,
        RatioMatrix.leftSta_cols] using j.2
    change kroneckerReindex
        (Papers.arxiv_1608_01578.leftSta (Nat.mul_pos A₀.rows_pos hs) hrat_kron
          (kroneckerReindex A₀.val 1) (kroneckerReindex B₀.val 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ⟨i.1, (show i.1 < T * 1 by rw [mul_one, hrow]; exact hi_Rk)⟩
        ⟨j.1, (show j.1 < (A₀.cols * s * (T / (n * s))) * 1 by rw [mul_one, hcol]; exact hj_col)⟩ =
      kroneckerReindex (Papers.arxiv_1608_01578.leftSta A₀.rows_pos
          (RatioMatrix.mul_cols_eq_rows_mul A₀ B₀) A₀.val B₀.val)
        (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_Rk⟩ ⟨j.1, hj_col⟩
    have hrhs_add :
        kroneckerReindex (Papers.arxiv_1608_01578.leftSta A₀.rows_pos
            (RatioMatrix.mul_cols_eq_rows_mul A₀ B₀) A₀.val B₀.val)
          (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_Rk⟩ ⟨j.1, hj_col⟩ =
        kroneckerReindex
          ((kroneckerReindex A₀.val (1 : Matrix (Fin (R / n)) (Fin (R / n)) ℝ)).submatrix
              (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left n m)).symm) id)
            (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_Rk⟩ ⟨j.1, hj_col⟩ +
          kroneckerReindex
            ((kroneckerReindex B₀.val (1 : Matrix (Fin (R / m)) (Fin (R / m)) ℝ)).submatrix
              (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right n m)).symm)
              (Fin.cast (sta_cols_eq hn (RatioMatrix.mul_cols_eq_rows_mul A₀ B₀))))
            (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_Rk⟩ ⟨j.1, hj_col⟩ := by
      rw [← Matrix.add_apply, ← kroneckerReindex_add_left]
      rfl
    rw [hrhs_add, kroneckerReindex_apply, leftSta_apply]
    have hrowA : (A₀.leftSta B₀).toPosMatrix.rows * k = A₀.rows * (R / n) * k := by
      simp only [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSta_rows]
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n m)]
    have hrowB : (A₀.leftSta B₀).toPosMatrix.rows * k = B₀.rows * (R / m) * k := by
      simp only [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSta_rows]
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right n m)]
    have hcolB : (A₀.leftSta B₀).toPosMatrix.cols * k = B₀.cols * (R / m) * k := by
      simp only [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSta_cols]
      rw [sta_cols_eq hn (RatioMatrix.mul_cols_eq_rows_mul A₀ B₀)]
    have htermA := congr_fun (congr_fun (kron_one_kron_one_eq A₀.val hs_fac)
      (Fin.cast hrowA ⟨i.1, hi_Rk⟩)) ⟨j.1, hj_col⟩
    have htermB := congr_fun (congr_fun (kron_one_kron_one_eq B₀.val hp_fac)
      (Fin.cast hrowB ⟨i.1, hi_Rk⟩)) (Fin.cast hcolB ⟨j.1, hj_col⟩)
    simp only [Matrix.submatrix_apply] at htermA htermB
    rw [Subsingleton.elim (Fin.modNat _) (Fin.modNat _), Matrix.one_apply_eq, mul_one]
    have hi_lt : i.1 < T := by rw [hrow]; exact hi_Rk
    have hj_lt : j.1 < (A₀.cols * s) * (T / (n * s)) := by rw [hcol]; exact hj_col
    have hi1 : (⟨i.1, (show i.1 < T * 1 by rw [mul_one]; exact hi_lt)⟩ : Fin (T * 1)).divNat =
        ⟨i.1, hi_lt⟩ := Fin.ext (Nat.div_one _)
    have hj1 : (⟨j.1, (show j.1 < (A₀.cols * s) * (T / (n * s)) * 1 by
        rw [mul_one]; exact hj_lt)⟩ : Fin ((A₀.cols * s) * (T / (n * s)) * 1)).divNat =
        ⟨j.1, hj_lt⟩ := Fin.ext (Nat.div_one _)
    rw [hi1, hj1]
    have hA_rhs :
        kroneckerReindex
          ((kroneckerReindex A₀.val (1 : Matrix (Fin (R / n)) (Fin (R / n)) ℝ)).submatrix
            (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left n m)).symm) id)
          (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_Rk⟩ ⟨j.1, hj_col⟩ =
        kroneckerReindex (kroneckerReindex A₀.val (1 : Matrix (Fin (R / n)) (Fin (R / n)) ℝ))
          (1 : Matrix (Fin k) (Fin k) ℝ) (Fin.cast hrowA ⟨i.1, hi_Rk⟩) ⟨j.1, hj_col⟩ := by
      simp only [kroneckerReindex_apply, Matrix.submatrix_apply, id_eq]
      rfl
    have hB_rhs :
        kroneckerReindex
          ((kroneckerReindex B₀.val (1 : Matrix (Fin (R / m)) (Fin (R / m)) ℝ)).submatrix
            (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right n m)).symm)
            (Fin.cast (sta_cols_eq hn (RatioMatrix.mul_cols_eq_rows_mul A₀ B₀))))
          (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_Rk⟩ ⟨j.1, hj_col⟩ =
        kroneckerReindex (kroneckerReindex B₀.val (1 : Matrix (Fin (R / m)) (Fin (R / m)) ℝ))
          (1 : Matrix (Fin k) (Fin k) ℝ)
          (Fin.cast hrowB ⟨i.1, hi_Rk⟩) (Fin.cast hcolB ⟨j.1, hj_col⟩) := by
      simp only [kroneckerReindex_apply, Matrix.submatrix_apply]
      rfl
    rw [hA_rhs, hB_rhs]
    exact congr_arg₂ (· + ·) htermA htermB

/-- **Theorem 10**: Left identity equivalence `~_ℓ` is a congruence with respect to
left semi-tensor addition `∔` on `𝓜_μ`. -/
theorem leftSta_congruence {μ : ℚ} {A₁ A₂ B₁ B₂ : RatioMatrix μ}
    (hA : LeftIdEquiv A₁.toPosMatrix A₂.toPosMatrix)
    (hB : LeftIdEquiv B₁.toPosMatrix B₂.toPosMatrix) :
    LeftIdEquiv (A₁.leftSta B₁).toPosMatrix (A₂.leftSta B₂).toPosMatrix := by
  obtain ⟨A₀', hA₁A₀', hA₀'_irr⟩ := exists_irreducible A₁.toPosMatrix
  obtain ⟨B₀', hB₁B₀', hB₀'_irr⟩ := exists_irreducible B₁.toPosMatrix
  have hA₀'_rat : A₀'.ratio = μ := by
    rw [← PosMatrix.ratio_eq_of_leftIdEquiv hA₁A₀']
    exact A₁.ratio_eq
  have hB₀'_rat : B₀'.ratio = μ := by
    rw [← PosMatrix.ratio_eq_of_leftIdEquiv hB₁B₀']
    exact B₁.ratio_eq
  let A₀ : RatioMatrix μ := ⟨A₀'.rows, A₀'.cols, A₀'.rows_pos, A₀'.cols_pos, hA₀'_rat, A₀'.val⟩
  let B₀ : RatioMatrix μ := ⟨B₀'.rows, B₀'.cols, B₀'.rows_pos, B₀'.cols_pos, hB₀'_rat, B₀'.val⟩
  obtain ⟨s₁, hs₁, hA₁_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hA₀'_irr (leftIdEquiv_symm hA₁A₀')
  obtain ⟨s₂, hs₂, hA₂_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hA₀'_irr
      (leftIdEquiv_trans (leftIdEquiv_symm hA₁A₀') hA)
  obtain ⟨p₁, hp₁, hB₁_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hB₀'_irr (leftIdEquiv_symm hB₁B₀')
  obtain ⟨p₂, hp₂, hB₂_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hB₀'_irr
      (leftIdEquiv_trans (leftIdEquiv_symm hB₁B₀') hB)
  have h1 : A₁ = A₀.kronOne hs₁ := RatioMatrix.toPosMatrix_injective hA₁_eq
  have h2 : A₂ = A₀.kronOne hs₂ := RatioMatrix.toPosMatrix_injective hA₂_eq
  have h3 : B₁ = B₀.kronOne hp₁ := RatioMatrix.toPosMatrix_injective hB₁_eq
  have h4 : B₂ = B₀.kronOne hp₂ := RatioMatrix.toPosMatrix_injective hB₂_eq
  rw [h1, h2, h3, h4]
  exact leftIdEquiv_trans
    (leftSta_kronOne_leftIdEquiv A₀ B₀ hs₁ hp₁)
    (leftIdEquiv_symm (leftSta_kronOne_leftIdEquiv A₀ B₀ hs₂ hp₂))

/-- Key identity in Zhang's proof of Proposition 12 (Equation (14)):
`(A₀ ⊗ I_{s₁}) ⋉ (B₀ ⊗ I_{t₁})` is left identity equivalent to `A₀ ⋉ B₀`. -/
theorem leftStp_kronOne_leftIdEquiv (A₀ B₀ : PosMatrix) {s₁ t₁ : ℕ}
    (hs₁ : 0 < s₁) (ht₁ : 0 < t₁) :
    LeftIdEquiv ((A₀.kronOne hs₁).leftStp (B₀.kronOne ht₁)) (A₀.leftStp B₀) := by
  set n := A₀.cols
  set p := B₀.rows
  set T₀ := Nat.lcm n p
  set T₁ := Nat.lcm (n * s₁) (p * t₁)
  have hn : 0 < n := A₀.cols_pos
  have hp : 0 < p := B₀.rows_pos
  have hT₀ : 0 < T₀ := Nat.lcm_pos hn hp
  have hT₁ : 0 < T₁ := Nat.lcm_pos (Nat.mul_pos hn hs₁) (Nat.mul_pos hp ht₁)
  have hT₀_dvd_T₁ : T₀ ∣ T₁ := Nat.lcm_dvd
    (dvd_trans (dvd_mul_right n s₁) (Nat.dvd_lcm_left (n * s₁) (p * t₁)))
    (dvd_trans (dvd_mul_right p t₁) (Nat.dvd_lcm_right (n * s₁) (p * t₁)))
  set k := T₁ / T₀
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hT₁ hT₀_dvd_T₁) hT₀
  have hT_eq : T₁ = T₀ * k := (Nat.mul_div_cancel' hT₀_dvd_T₁).symm
  have hs_fac : s₁ * (T₁ / (n * s₁)) = (T₀ / n) * k := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * (s₁ * (T₁ / (n * s₁))) = (n * s₁) * (T₁ / (n * s₁)) := by ring
      _ = T₁ := Nat.mul_div_cancel' (Nat.dvd_lcm_left (n * s₁) (p * t₁))
      _ = T₀ * k := hT_eq
      _ = (n * (T₀ / n)) * k := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)]
      _ = n * ((T₀ / n) * k) := by ring
  have ht_fac : t₁ * (T₁ / (p * t₁)) = (T₀ / p) * k := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      p * (t₁ * (T₁ / (p * t₁))) = (p * t₁) * (T₁ / (p * t₁)) := by ring
      _ = T₁ := Nat.mul_div_cancel' (Nat.dvd_lcm_right (n * s₁) (p * t₁))
      _ = T₀ * k := hT_eq
      _ = (p * (T₀ / p)) * k := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)]
      _ = p * ((T₀ / p) * k) := by ring
  have hrow : (A₀.rows * s₁) * (T₁ / (n * s₁)) = (A₀.rows * (T₀ / n)) * k := by
    rw [Nat.mul_assoc, hs_fac, ← Nat.mul_assoc]
  have hcol : (B₀.cols * t₁) * (T₁ / (p * t₁)) = (B₀.cols * (T₀ / p)) * k := by
    rw [Nat.mul_assoc, ht_fac, ← Nat.mul_assoc]
  refine ⟨1, k, zero_lt_one, hk, posMatrix_eq_of_entry ?_ ?_ fun i j ↦ ?_⟩
  · simp only [PosMatrix.leftStp_rows, PosMatrix.kronOne_rows, mul_one]
    exact hrow
  · simp only [PosMatrix.leftStp_cols, PosMatrix.kronOne_cols, mul_one]
    exact hcol
  · have hinner : A₀.cols * (T₀ / n) * k = B₀.rows * (T₀ / p) * k := by
      have h1 : A₀.cols * (T₀ / n) = T₀ := Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)
      have h2 : B₀.rows * (T₀ / p) = T₀ := Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)
      rw [h1, h2]
    have hprod :
        (kroneckerReindex (kroneckerReindex A₀.val (1 : Matrix (Fin (T₀ / n)) (Fin (T₀ / n)) ℝ))
          (1 : Matrix (Fin k) (Fin k) ℝ)).submatrix id (Fin.cast hinner.symm) *
        (kroneckerReindex (kroneckerReindex B₀.val (1 : Matrix (Fin (T₀ / p)) (Fin (T₀ / p)) ℝ))
          (1 : Matrix (Fin k) (Fin k) ℝ)) =
        kroneckerReindex (Matrix.semiTensor A₀.val B₀.val)
          (1 : Matrix (Fin k) (Fin k) ℝ) := by
      have hA_sub :
          (kroneckerReindex (kroneckerReindex A₀.val (1 : Matrix (Fin (T₀ / n)) (Fin (T₀ / n)) ℝ))
            (1 : Matrix (Fin k) (Fin k) ℝ)).submatrix id (Fin.cast hinner.symm) =
          kroneckerReindex
          ((kroneckerReindex A₀.val (1 : Matrix (Fin (T₀ / n)) (Fin (T₀ / n)) ℝ)).submatrix id
                (Fin.cast (by
                  have h1 : A₀.cols * (T₀ / n) = T₀ := Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)
                  have h2 : B₀.rows * (T₀ / p) = T₀ := Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)
                  exact h2.trans h1.symm)))
            (1 : Matrix (Fin k) (Fin k) ℝ) := by
        ext r c
        simp only [Matrix.submatrix_apply, id_eq, kroneckerReindex_apply]
        rfl
      rw [hA_sub, ← kroneckerReindex_mul, Matrix.mul_one, Matrix.semiTensor_def]
      congr 1
      ext a b
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      refine Fintype.sum_equiv (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p) |>.trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).symm))
        (fun x : Fin (B₀.rows * (T₀ / p)) ↦
          kroneckerReindex A₀.val (1 : Matrix (Fin (T₀ / n)) (Fin (T₀ / n)) ℝ) a
            (Fin.cast _ x) *
          kroneckerReindex B₀.val (1 : Matrix (Fin (T₀ / p)) (Fin (T₀ / p)) ℝ) x b)
        (fun y : Fin (A₀.cols * (T₀ / n)) ↦
          kroneckerReindex A₀.val (1 : Matrix (Fin (T₀ / n)) (Fin (T₀ / n)) ℝ) a y *
          kroneckerReindex B₀.val (1 : Matrix (Fin (T₀ / p)) (Fin (T₀ / p)) ℝ)
            (Fin.cast _ y) b)
        fun x ↦ ?_
      congr 2
    have hi_dim : i.1 < A₀.rows * (T₀ / n) * k := by
      simpa only [PosMatrix.kronOne_rows, PosMatrix.leftStp_rows] using i.2
    have hj_dim : j.1 < B₀.cols * (T₀ / p) * k := by
      simpa only [PosMatrix.kronOne_cols, PosMatrix.leftStp_cols] using j.2
    change kroneckerReindex
        (Matrix.semiTensor (kroneckerReindex A₀.val 1) (kroneckerReindex B₀.val 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ⟨i.1, (show i.1 < (A₀.rows * s₁ * (T₁ / (n * s₁))) * 1 by
          rw [mul_one, hrow]; exact hi_dim)⟩
        ⟨j.1, (show j.1 < (B₀.cols * t₁ * (T₁ / (p * t₁))) * 1 by
          rw [mul_one, hcol]; exact hj_dim)⟩ =
      kroneckerReindex (Matrix.semiTensor A₀.val B₀.val)
        (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi_dim⟩ ⟨j.1, hj_dim⟩
    refine Eq.trans ?_ (congr_fun (congr_fun hprod ⟨i.1, hi_dim⟩) ⟨j.1, hj_dim⟩)
    rw [kroneckerReindex_apply, Matrix.semiTensor_def,
      Subsingleton.elim (Fin.modNat _) (Fin.modNat _), Matrix.one_apply_eq, mul_one]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    have hi' : (⟨i.1, (show i.1 < (A₀.rows * s₁) * (T₁ / (n * s₁)) * 1 by
        rw [mul_one, hrow]; exact i.2)⟩ :
        Fin ((A₀.rows * s₁) * (T₁ / (n * s₁)) * 1)).divNat = Fin.cast hrow.symm i :=
      Fin.ext (Nat.div_one _)
    have hj' : (⟨j.1, (show j.1 < (B₀.cols * t₁) * (T₁ / (p * t₁)) * 1 by
        rw [mul_one, hcol]; exact j.2)⟩ :
        Fin ((B₀.cols * t₁) * (T₁ / (p * t₁)) * 1)).divNat = Fin.cast hcol.symm j :=
      Fin.ext (Nat.div_one _)
    rw [hi', hj']
    have hT₁_dim : (A₀.cols * s₁) * (T₁ / (n * s₁)) = (B₀.rows * (T₀ / p)) * k := calc
      (A₀.cols * s₁) * (T₁ / (n * s₁)) = T₁ :=
        Nat.mul_div_cancel' (Nat.dvd_lcm_left (n * s₁) (p * t₁))
      _ = T₀ * k := hT_eq
      _ = (B₀.rows * (T₀ / p)) * k := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)]
    refine Fintype.sum_equiv (M := ℝ) (finCongr hT₁_dim) _ _ fun c ↦ ?_
    have hA_entry := congr_fun (congr_fun (kron_one_kron_one_eq A₀.val hs_fac) ⟨i.1, hi_dim⟩)
      (Fin.cast hinner.symm (finCongr hT₁_dim c))
    have hB_entry := congr_fun (congr_fun (kron_one_kron_one_eq B₀.val ht_fac)
      (finCongr hT₁_dim c)) ⟨j.1, hj_dim⟩
    simp only [Matrix.submatrix_apply] at hA_entry hB_entry
    exact congr_arg₂ (· * ·) hA_entry hB_entry

/-- **Proposition 12**: Left identity equivalence `~_ℓ` is a congruence with respect to
left semi-tensor product `⋉` on `𝓜`. -/
theorem leftStp_congruence {A₁ A₂ B₁ B₂ : PosMatrix}
    (hA : LeftIdEquiv A₁ A₂) (hB : LeftIdEquiv B₁ B₂) :
    LeftIdEquiv (A₁.leftStp B₁) (A₂.leftStp B₂) := by
  obtain ⟨A₀, hA₁A₀, hA₀_irr⟩ := exists_irreducible A₁
  obtain ⟨B₀, hB₁B₀, hB₀_irr⟩ := exists_irreducible B₁
  obtain ⟨s₁, hs₁, hA₁_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hA₀_irr (leftIdEquiv_symm hA₁A₀)
  obtain ⟨s₂, hs₂, hA₂_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hA₀_irr
      (leftIdEquiv_trans (leftIdEquiv_symm hA₁A₀) hA)
  obtain ⟨t₁, ht₁, hB₁_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hB₀_irr (leftIdEquiv_symm hB₁B₀)
  obtain ⟨t₂, ht₂, hB₂_eq⟩ :=
    eq_kronOne_of_leftIdEquiv_irreducible hB₀_irr
      (leftIdEquiv_trans (leftIdEquiv_symm hB₁B₀) hB)
  rw [hA₁_eq, hA₂_eq, hB₁_eq, hB₂_eq]
  exact leftIdEquiv_trans
    (leftStp_kronOne_leftIdEquiv A₀ B₀ hs₁ ht₁)
    (leftIdEquiv_symm (leftStp_kronOne_leftIdEquiv A₀ B₀ hs₂ ht₂))

end Congruence

end Papers.arxiv_1608_01578
