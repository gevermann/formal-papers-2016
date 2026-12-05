module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_1608_01578.Equivalence

/-!
# Vector Space and Lie Algebra Structures on Identity Equivalence Quotients

This module formalizes the quotient spaces `Σ_μ = 𝓜_μ / ~` (Equation (12)), the induced
semi-tensor addition (Equation (13)), the real vector space structure on `(Σ_μ, ∔)`
(Theorem 11), the induced semi-tensor product `⋉ : Σ_{μ₁} → Σ_{μ₂} → Σ_{μ₁ μ₂}`, and the
associative algebra and Lie algebra structures on `(Σ_1, ∔, ⋉)` with commutator bracket
`[⟨A⟩, ⟨B⟩] = ⟨A⟩ ⋉ ⟨B⟩ vdash ⟨B⟩ ⋉ ⟨A⟩` (Theorem 13, Equation (15)) from Section 1.3 of
Kuize Zhang, "Basis for the linear space of matrices under equivalence" (`arXiv:1608.01578v1`).

## Main declarations

* `Papers.arxiv_1608_01578.lieSetoid`: setoid on `RatioMatrix μ` induced by `LeftIdEquiv`.
* `Papers.arxiv_1608_01578.QuotientSigma`: quotient space `Σ_μ = 𝓜_μ / ~` (Equation (12)).
* `Papers.arxiv_1608_01578.QuotientSigma.sta`, `Papers.arxiv_1608_01578.QuotientSigma.sts`,
  `Papers.arxiv_1608_01578.QuotientSigma.smul`, `Papers.arxiv_1608_01578.QuotientSigma.stp`:
  well-defined quotient operations (Equation (13), lines 400–405).
* `Papers.arxiv_1608_01578.QuotientSigma.addCommGroupOfPos`,
  `Papers.arxiv_1608_01578.QuotientSigma.moduleOfPos`: real vector space structure on
  `(Σ_μ, ∔)` for every `μ > 0` (Theorem 11).
* `Papers.arxiv_1608_01578.QuotientSigma.instRingQuotientSigmaOne`,
  `Papers.arxiv_1608_01578.QuotientSigma.instAlgebraRealQuotientSigmaOne`,
  `Papers.arxiv_1608_01578.QuotientSigma.instLieRingQuotientSigmaOne`,
  `Papers.arxiv_1608_01578.QuotientSigma.instLieAlgebraRealQuotientSigmaOne`: associative algebra
  and Lie algebra structures on `(Σ_1, ∔, ⋉)` (Theorem 13, Equation (15)).

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 1.3
(Equations (12)–(13), Theorem 11, lines 400–405, Theorem 13, Equation (15)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

/-- Setoid on `RatioMatrix μ` given by left identity equivalence `~_ℓ`. -/
def lieSetoid (μ : ℚ) : Setoid (RatioMatrix μ) where
  r A B := LeftIdEquiv A.toPosMatrix B.toPosMatrix
  iseqv := {
    refl := fun A ↦ leftIdEquiv_refl A.toPosMatrix
    symm := fun h ↦ leftIdEquiv_symm h
    trans := fun h₁ h₂ ↦ leftIdEquiv_trans h₁ h₂
  }

/-- The quotient space `Σ_μ = 𝓜_μ / ~` of identity equivalence classes with ratio `μ`
(Equation (12)). -/
abbrev QuotientSigma (μ : ℚ) : Type :=
  Quotient (lieSetoid μ)

namespace QuotientSigma

/-- Equivalence class `⟨A⟩ ∈ Σ_μ` of a matrix `A ∈ 𝓜_μ` (Definition 7(1)). -/
def mk {μ : ℚ} (A : RatioMatrix μ) : QuotientSigma μ :=
  Quotient.mk (lieSetoid μ) A

@[simp]
theorem mk_eq_mk_iff {μ : ℚ} {A B : RatioMatrix μ} :
    mk A = mk B ↔ LeftIdEquiv A.toPosMatrix B.toPosMatrix :=
  Quotient.eq

/-- Zero matrix of dimensions `(m, n)` with `m / n = μ`. -/
def zeroMatrixOfDim {μ : ℚ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrat : (m : ℚ) / (n : ℚ) = μ) : RatioMatrix μ where
  rows := m
  cols := n
  rows_pos := hm
  cols_pos := hn
  ratio_eq := hrat
  val := 0

private theorem posMatrix_ext {A B : PosMatrix} (hrow : A.rows = B.rows) (hcol : A.cols = B.cols)
    (hval : A.val.submatrix (Fin.cast hrow.symm) (Fin.cast hcol.symm) = B.val) : A = B := by
  rcases A with ⟨r₁, c₁, hr₁, hc₁, v₁⟩
  rcases B with ⟨r₂, c₂, hr₂, hc₂, v₂⟩
  dsimp at hrow hcol hval
  subst hrow; subst hcol
  have hv : v₁ = v₂ := by simpa using hval
  subst hv
  rfl

private theorem leftIdEquiv_of_kronOne {A B : PosMatrix} {s : ℕ} (hs : 0 < s)
    (hrow : A.rows * s = B.rows) (hcol : A.cols * s = B.cols)
    (hval : (kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)).submatrix
      (Fin.cast hrow.symm) (Fin.cast hcol.symm) = B.val) :
    LeftIdEquiv A B := by
  refine ⟨s, 1, hs, zero_lt_one, ?_⟩
  rw [PosMatrix.kronOne_one]
  exact posMatrix_ext hrow hcol hval

/-- Any two zero matrices in `𝓜_μ` are left identity equivalent. -/
theorem zeroMatrix_leftIdEquiv {μ : ℚ} (A B : RatioMatrix μ)
    (hA : A.val = 0) (hB : B.val = 0) :
    LeftIdEquiv A.toPosMatrix B.toPosMatrix := by
  refine ⟨B.rows, A.rows, B.rows_pos, A.rows_pos, posMatrix_ext ?_ ?_ ?_⟩
  · simp only [PosMatrix.kronOne_rows, RatioMatrix.toPosMatrix_rows]
    exact mul_comm A.rows B.rows
  · simp only [PosMatrix.kronOne_cols, RatioMatrix.toPosMatrix_cols]
    have h := RatioMatrix.mul_cols_eq_rows_mul A B
    linarith
  · ext i j
    change kroneckerReindex A.val (1 : Matrix (Fin B.rows) (Fin B.rows) ℝ)
        (Fin.cast _ i) (Fin.cast _ j) =
      kroneckerReindex B.val (1 : Matrix (Fin A.rows) (Fin A.rows) ℝ) i j
    rw [hA, hB]
    simp [kroneckerReindex_apply]
    rfl

/-- Canonical zero representative in `𝓜_μ` for `0 < μ` using `μ.num.toNat × μ.den`. -/
def canonicalZero {μ : ℚ} (hμ : 0 < μ) : RatioMatrix μ where
  rows := μ.num.toNat
  cols := μ.den
  rows_pos := Int.pos_iff_toNat_pos.mp (Rat.num_pos.mpr hμ)
  cols_pos := μ.pos
  ratio_eq := by
    have hnum : (μ.num.toNat : ℤ) = μ.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hμ))
    have hq : ((μ.num.toNat : ℕ) : ℚ) = (μ.num : ℚ) := by exact_mod_cast hnum
    rw [hq, Rat.num_div_den]
  val := 0

/-- Zero element `⟨0⟩ ∈ Σ_μ` for `0 < μ`. -/
def zeroOfPos {μ : ℚ} (hμ : 0 < μ) : QuotientSigma μ :=
  mk (canonicalZero hμ)

/-- Negation `-⟨A⟩ = ⟨-A⟩` on `Σ_μ`. -/
def neg {μ : ℚ} : QuotientSigma μ → QuotientSigma μ :=
  Quotient.lift (fun A ↦ mk A.neg) fun A B hAB ↦ by
    apply Quotient.sound
    rcases hAB with ⟨s, t, hs, ht, hst⟩
    obtain ⟨hrow, hcol, hval⟩ := (PosMatrix.kronOne_eq_iff A.toPosMatrix B.toPosMatrix hs ht).mp hst
    refine ⟨s, t, hs, ht, posMatrix_ext hrow hcol ?_⟩
    ext i j
    have hij := congr_fun (congr_fun hval i) j
    change kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)
      (Fin.cast hrow.symm i) (Fin.cast hcol.symm j) =
      kroneckerReindex B.val (1 : Matrix (Fin t) (Fin t) ℝ) i j at hij
    change kroneckerReindex (-A.val) (1 : Matrix (Fin s) (Fin s) ℝ)
      (Fin.cast hrow.symm i) (Fin.cast hcol.symm j) =
      kroneckerReindex (-B.val) (1 : Matrix (Fin t) (Fin t) ℝ) i j
    erw [kroneckerReindex_apply, kroneckerReindex_apply] at hij
    erw [kroneckerReindex_apply, kroneckerReindex_apply]
    simp only [Matrix.neg_apply, neg_mul]
    exact congr_arg Neg.neg hij

/-- Left semi-tensor addition `⟨A⟩ ∔ ⟨B⟩ = ⟨A ∔ B⟩` on `Σ_μ` (Equation (13)). -/
def sta {μ : ℚ} : QuotientSigma μ → QuotientSigma μ → QuotientSigma μ :=
  Quotient.lift₂ (fun A B ↦ mk (A.leftSta B)) fun _ _ _ _ hA hB ↦
    Quotient.sound (leftSta_congruence hA hB)

/-- Left semi-tensor subtraction `⟨A⟩ vdash ⟨B⟩ = ⟨A vdash B⟩` on `Σ_μ`. -/
def sts {μ : ℚ} (x y : QuotientSigma μ) : QuotientSigma μ :=
  sta x (neg y)

/-- Scalar multiplication `c • ⟨A⟩ = ⟨c • A⟩` on `Σ_μ`. -/
def smul {μ : ℚ} (c : ℝ) : QuotientSigma μ → QuotientSigma μ :=
  Quotient.lift (fun A ↦ mk (A.smul c)) fun A B hAB ↦ by
    apply Quotient.sound
    rcases hAB with ⟨s, t, hs, ht, hst⟩
    obtain ⟨hrow, hcol, hval⟩ := (PosMatrix.kronOne_eq_iff A.toPosMatrix B.toPosMatrix hs ht).mp hst
    refine ⟨s, t, hs, ht, posMatrix_ext hrow hcol ?_⟩
    ext i j
    have hij := congr_fun (congr_fun hval i) j
    change kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)
      (Fin.cast hrow.symm i) (Fin.cast hcol.symm j) =
      kroneckerReindex B.val (1 : Matrix (Fin t) (Fin t) ℝ) i j at hij
    change kroneckerReindex (c • A.val) (1 : Matrix (Fin s) (Fin s) ℝ)
      (Fin.cast hrow.symm i) (Fin.cast hcol.symm j) =
      kroneckerReindex (c • B.val) (1 : Matrix (Fin t) (Fin t) ℝ) i j
    erw [kroneckerReindex_apply, kroneckerReindex_apply] at hij
    erw [kroneckerReindex_apply, kroneckerReindex_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact congr_arg (c * ·) hij

/-- Left semi-tensor product `⟨A⟩ ⋉ ⟨B⟩ = ⟨A ⋉ B⟩ : Σ_{μ₁} → Σ_{μ₂} → Σ_{μ₁ μ₂}`
(lines 400–405). -/
def stp {μ₁ μ₂ : ℚ} : QuotientSigma μ₁ → QuotientSigma μ₂ → QuotientSigma (μ₁ * μ₂) :=
  Quotient.lift₂ (fun A B ↦ mk (A.leftStp B)) fun _ _ _ _ hA hB ↦
    Quotient.sound (leftStp_congruence hA hB)

@[simp]
theorem sta_mk {μ : ℚ} (A B : RatioMatrix μ) : sta (mk A) (mk B) = mk (A.leftSta B) := rfl

@[simp]
theorem neg_mk {μ : ℚ} (A : RatioMatrix μ) : neg (mk A) = mk A.neg := rfl

@[simp]
theorem sts_mk {μ : ℚ} (A B : RatioMatrix μ) : sts (mk A) (mk B) = mk (A.leftSts B) := rfl

@[simp]
theorem smul_mk {μ : ℚ} (c : ℝ) (A : RatioMatrix μ) : smul c (mk A) = mk (A.smul c) := rfl

@[simp]
theorem stp_mk {μ₁ μ₂ : ℚ} (A : RatioMatrix μ₁) (B : RatioMatrix μ₂) :
    stp (mk A) (mk B) = mk (A.leftStp B) := rfl

/-- When `A` and `B` have the same dimensions `m × n`, `⟨A⟩ ∔ ⟨B⟩ = ⟨A + B⟩`. -/
theorem sta_mk_same_dim {μ : ℚ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrat : (m : ℚ) / (n : ℚ) = μ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    sta (mk ⟨m, n, hm, hn, hrat, A⟩) (mk ⟨m, n, hm, hn, hrat, B⟩) =
      mk ⟨m, n, hm, hn, hrat, A + B⟩ := by
  apply Quotient.sound
  have hlcm : Nat.lcm m m = m := Nat.lcm_self m
  have hdiv : Nat.lcm m m / m = 1 := by rw [hlcm, Nat.div_self hm]
  have hrow' :
      (({ rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := A } :
        RatioMatrix μ).leftSta
          { rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := B }
      ).toPosMatrix.rows * 1 =
      ({ rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := A + B } :
        RatioMatrix μ).toPosMatrix.rows := by
    simp only [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSta_rows, mul_one]
    exact hlcm
  have hcol' :
      (({ rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := A } :
        RatioMatrix μ).leftSta
          { rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := B }
      ).toPosMatrix.cols * 1 =
      ({ rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := A + B } :
        RatioMatrix μ).toPosMatrix.cols := by
    simp only [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSta_cols, mul_one, hdiv]
  refine leftIdEquiv_of_kronOne zero_lt_one hrow' hcol' ?_
  ext i j
  change (kroneckerReindex (Papers.arxiv_1608_01578.leftSta hm
        (RatioMatrix.mul_cols_eq_rows_mul
          { rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := A }
          { rows := m, cols := n, rows_pos := hm, cols_pos := hn, ratio_eq := hrat, val := B })
        A B) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Fin.cast hrow'.symm i) (Fin.cast hcol'.symm j) =
    (A + B) i j
  rw [kroneckerReindex_apply, leftSta_apply,
    Subsingleton.elim (Fin.modNat _) (Fin.modNat _), Matrix.one_apply_eq, mul_one]
  simp [kroneckerReindex_apply, Matrix.one_apply, Nat.div_self hm,
    Fin.divNat, Fin.modNat, Nat.mod_one]
  rfl

/-- Any two elements of `Σ_μ` admit representatives of common dimensions `(m, n)`. -/
theorem exists_common_dim₂ {μ : ℚ} (x y : QuotientSigma μ) :
    ∃ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hrat : (m : ℚ) / (n : ℚ) = μ)
      (A B : Matrix (Fin m) (Fin n) ℝ),
      x = mk ⟨m, n, hm, hn, hrat, A⟩ ∧ y = mk ⟨m, n, hm, hn, hrat, B⟩ := by
  refine Quotient.inductionOn₂ x y fun A B ↦ ?_
  set t := Nat.lcm A.rows B.rows
  have ht : 0 < t := Nat.lcm_pos A.rows_pos B.rows_pos
  have hs : 0 < t / A.rows :=
    Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_lcm_left _ _)) A.rows_pos
  have hp : 0 < t / B.rows :=
    Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_lcm_right _ _)) B.rows_pos
  have hrowA : A.rows * (t / A.rows) = t := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have hrowB : B.rows * (t / B.rows) = t := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
  have hcol : A.cols * (t / A.rows) = B.cols * (t / B.rows) :=
    sta_cols_eq A.rows_pos (A.mul_cols_eq_rows_mul B)
  have hrat : (t : ℚ) / ((A.cols * (t / A.rows) : ℕ) : ℚ) = μ := by
    have h := (A.kronOne hs).ratio_eq
    rw [RatioMatrix.kronOne_rows, RatioMatrix.kronOne_cols, hrowA] at h
    exact h
  let A' : Matrix (Fin t) (Fin (A.cols * (t / A.rows))) ℝ :=
    (kroneckerReindex A.val (1 : Matrix (Fin (t / A.rows)) (Fin (t / A.rows)) ℝ)).submatrix
      (Fin.cast hrowA.symm) id
  let B' : Matrix (Fin t) (Fin (A.cols * (t / A.rows))) ℝ :=
    (kroneckerReindex B.val (1 : Matrix (Fin (t / B.rows)) (Fin (t / B.rows)) ℝ)).submatrix
      (Fin.cast hrowB.symm) (Fin.cast hcol)
  refine ⟨t, A.cols * (t / A.rows), ht, Nat.mul_pos A.cols_pos hs, hrat, A', B', ?_, ?_⟩
  · exact Quotient.sound (leftIdEquiv_of_kronOne hs hrowA rfl rfl)
  · exact Quotient.sound (leftIdEquiv_of_kronOne hp hrowB hcol.symm rfl)

/-- Any three elements of `Σ_μ` admit representatives of common dimensions `(m, n)`. -/
theorem exists_common_dim₃ {μ : ℚ} (x y z : QuotientSigma μ) :
    ∃ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hrat : (m : ℚ) / (n : ℚ) = μ)
      (A B C : Matrix (Fin m) (Fin n) ℝ),
      x = mk ⟨m, n, hm, hn, hrat, A⟩ ∧
      y = mk ⟨m, n, hm, hn, hrat, B⟩ ∧
      z = mk ⟨m, n, hm, hn, hrat, C⟩ := by
  obtain ⟨m₁, n₁, hm₁, hn₁, hrat₁, A₁, B₁, rfl, rfl⟩ := exists_common_dim₂ x y
  refine Quotient.inductionOn z fun C₀ ↦ ?_
  set t := Nat.lcm m₁ C₀.rows
  have ht : 0 < t := Nat.lcm_pos hm₁ C₀.rows_pos
  have hs : 0 < t / m₁ := Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_lcm_left _ _)) hm₁
  have hp : 0 < t / C₀.rows := Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_lcm_right _ _)) C₀.rows_pos
  have hrow₁ : m₁ * (t / m₁) = t := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have hrow₂ : C₀.rows * (t / C₀.rows) = t := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
  let M₁ : RatioMatrix μ := ⟨m₁, n₁, hm₁, hn₁, hrat₁, A₁⟩
  have hcol : n₁ * (t / m₁) = C₀.cols * (t / C₀.rows) :=
    sta_cols_eq hm₁ (M₁.mul_cols_eq_rows_mul C₀)
  have hrat : (t : ℚ) / ((n₁ * (t / m₁) : ℕ) : ℚ) = μ := by
    have h := (M₁.kronOne hs).ratio_eq
    rw [RatioMatrix.kronOne_rows, RatioMatrix.kronOne_cols] at h
    dsimp [M₁] at h
    rwa [hrow₁] at h
  let A' : Matrix (Fin t) (Fin (n₁ * (t / m₁))) ℝ :=
    (kroneckerReindex A₁ (1 : Matrix (Fin (t / m₁)) (Fin (t / m₁)) ℝ)).submatrix
      (Fin.cast hrow₁.symm) id
  let B' : Matrix (Fin t) (Fin (n₁ * (t / m₁))) ℝ :=
    (kroneckerReindex B₁ (1 : Matrix (Fin (t / m₁)) (Fin (t / m₁)) ℝ)).submatrix
      (Fin.cast hrow₁.symm) id
  let C' : Matrix (Fin t) (Fin (n₁ * (t / m₁))) ℝ :=
    (kroneckerReindex C₀.val (1 : Matrix (Fin (t / C₀.rows)) (Fin (t / C₀.rows)) ℝ)).submatrix
      (Fin.cast hrow₂.symm) (Fin.cast hcol)
  refine ⟨t, n₁ * (t / m₁), ht, Nat.mul_pos hn₁ hs, hrat, A', B', C', ?_, ?_, ?_⟩
  · exact Quotient.sound (leftIdEquiv_of_kronOne hs hrow₁ rfl rfl)
  · exact Quotient.sound (leftIdEquiv_of_kronOne hs hrow₁ rfl rfl)
  · exact Quotient.sound (leftIdEquiv_of_kronOne hp hrow₂ hcol.symm rfl)

theorem sta_assoc {μ : ℚ} (x y z : QuotientSigma μ) :
    sta (sta x y) z = sta x (sta y z) := by
  obtain ⟨m, n, hm, hn, hrat, A, B, C, rfl, rfl, rfl⟩ := exists_common_dim₃ x y z
  simp only [sta_mk_same_dim, add_assoc]

theorem sta_comm {μ : ℚ} (x y : QuotientSigma μ) :
    sta x y = sta y x := by
  obtain ⟨m, n, hm, hn, hrat, A, B, rfl, rfl⟩ := exists_common_dim₂ x y
  simp only [sta_mk_same_dim, add_comm]

theorem zero_sta {μ : ℚ} (hμ : 0 < μ) (x : QuotientSigma μ) :
    sta (zeroOfPos hμ) x = x := by
  refine Quotient.inductionOn x fun A ↦ ?_
  have hz : zeroOfPos hμ = mk (zeroMatrixOfDim A.rows_pos A.cols_pos A.ratio_eq) :=
    Quotient.sound (zeroMatrix_leftIdEquiv _ _ rfl rfl)
  rw [hz]
  change sta (mk ⟨A.rows, A.cols, A.rows_pos, A.cols_pos, A.ratio_eq, 0⟩)
    (mk ⟨A.rows, A.cols, A.rows_pos, A.cols_pos, A.ratio_eq, A.val⟩) = _
  rw [sta_mk_same_dim, zero_add]
  rfl

theorem sta_zero {μ : ℚ} (hμ : 0 < μ) (x : QuotientSigma μ) :
    sta x (zeroOfPos hμ) = x := by
  rw [sta_comm, zero_sta hμ]

theorem neg_sta_cancel {μ : ℚ} (hμ : 0 < μ) (x : QuotientSigma μ) :
    sta (neg x) x = zeroOfPos hμ := by
  refine Quotient.inductionOn x fun A ↦ ?_
  have hz : zeroOfPos hμ = mk (zeroMatrixOfDim A.rows_pos A.cols_pos A.ratio_eq) :=
    Quotient.sound (zeroMatrix_leftIdEquiv _ _ rfl rfl)
  rw [hz]
  change sta (mk ⟨A.rows, A.cols, A.rows_pos, A.cols_pos, A.ratio_eq, -A.val⟩)
    (mk ⟨A.rows, A.cols, A.rows_pos, A.cols_pos, A.ratio_eq, A.val⟩) = _
  rw [sta_mk_same_dim, neg_add_cancel]
  rfl

/-- Addition `∔` instance on `Σ_μ`. -/
noncomputable instance instAddQuotientSigma {μ : ℚ} : Add (QuotientSigma μ) :=
  ⟨sta⟩

/-- Negation instance on `Σ_μ`. -/
noncomputable instance instNegQuotientSigma {μ : ℚ} : Neg (QuotientSigma μ) :=
  ⟨neg⟩

/-- Subtraction `vdash` instance on `Σ_μ`. -/
noncomputable instance instSubQuotientSigma {μ : ℚ} : Sub (QuotientSigma μ) :=
  ⟨sts⟩

/-- Real scalar multiplication instance on `Σ_μ`. -/
noncomputable instance instSMulRealQuotientSigma {μ : ℚ} : SMul ℝ (QuotientSigma μ) :=
  ⟨smul⟩

/-- Zero instance on `Σ_μ` for `μ > 0`. -/
@[instance_reducible]
noncomputable def zeroOfPosInst {μ : ℚ} (hμ : 0 < μ) : Zero (QuotientSigma μ) :=
  ⟨zeroOfPos hμ⟩

private theorem add_eq_sta {μ : ℚ} (x y : QuotientSigma μ) : x + y = sta x y := rfl
private theorem smul_eq_smul {μ : ℚ} (c : ℝ) (x : QuotientSigma μ) : c • x = smul c x := rfl

/-- **Theorem 11 (additive group structure)**: `(Σ_μ, ∔)` is an abelian group for
every `μ > 0`. -/
@[instance_reducible]
noncomputable def addCommGroupOfPos {μ : ℚ} (hμ : 0 < μ) : AddCommGroup (QuotientSigma μ) :=
  { zero := zeroOfPos hμ
    add_assoc := sta_assoc
    zero_add := zero_sta hμ
    add_zero := sta_zero hμ
    nsmul := @nsmulRec _ (zeroOfPosInst hμ) instAddQuotientSigma
    zsmul := @zsmulRec _ (zeroOfPosInst hμ) instAddQuotientSigma instNegQuotientSigma
      (@nsmulRec _ (zeroOfPosInst hμ) instAddQuotientSigma)
    neg_add_cancel := neg_sta_cancel hμ
    sub_eq_add_neg _ _ := rfl
    add_comm := sta_comm }

private theorem mk_eq_mk_of_same_dim {μ : ℚ} (A B : RatioMatrix μ)
    (hrow : A.rows = B.rows) (hcol : A.cols = B.cols)
    (hval : ∀ (i : Fin A.rows) (j : Fin A.cols),
      A.val i j = B.val (Fin.cast hrow i) (Fin.cast hcol j)) :
    mk A = mk B := by
  apply Quotient.sound
  refine leftIdEquiv_of_kronOne zero_lt_one
    (by rw [RatioMatrix.toPosMatrix_rows, mul_one]; exact hrow)
    (by rw [RatioMatrix.toPosMatrix_cols, mul_one]; exact hcol) ?_
  ext i j
  rw [Matrix.submatrix_apply]
  change kroneckerReindex A.val (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Fin.cast _ i) (Fin.cast _ j) = B.val i j
  rw [kroneckerReindex_apply,
    Subsingleton.elim (Fin.modNat _) (Fin.modNat _), Matrix.one_apply_eq, mul_one, hval]
  congr 1 <;> ext <;> exact Nat.div_one _

/-- **Theorem 11 (vector space structure)**: `(Σ_μ, ∔)` is a real vector space for
every `μ > 0`. -/
@[instance_reducible]
noncomputable def moduleOfPos {μ : ℚ} (hμ : 0 < μ) :
    @Module ℝ (QuotientSigma μ) _ (addCommGroupOfPos hμ).toAddCommMonoid :=
  @Module.mk ℝ (QuotientSigma μ) _ (addCommGroupOfPos hμ).toAddCommMonoid
    (@DistribMulAction.mk ℝ (QuotientSigma μ) _ (addCommGroupOfPos hμ).toAddMonoid
      { one_smul := fun x ↦ Quotient.inductionOn x fun A ↦ by
          change smul (1 : ℝ) (mk A) = mk A
          rw [smul_mk]
          exact mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ by simp [RatioMatrix.smul_val]; rfl
        mul_smul := fun a b x ↦ Quotient.inductionOn x fun A ↦ by
          change smul (a * b) (mk A) = smul a (smul b (mk A))
          rw [smul_mk, smul_mk, smul_mk]
          exact mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ by
            simp [RatioMatrix.smul_val, mul_smul]; rfl }
      (fun a ↦ by
        change smul a (zeroOfPos hμ) = zeroOfPos hμ
        rw [zeroOfPos, smul_mk]
        exact mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ by
          simp [RatioMatrix.smul_val, canonicalZero]; rfl)
      (fun a x y ↦ by
        obtain ⟨m, n, hm, hn, hrat, A, B, rfl, rfl⟩ := exists_common_dim₂ x y
        have hsmul : ∀ (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
            mk (RatioMatrix.smul c ⟨m, n, hm, hn, hrat, M⟩) = mk ⟨m, n, hm, hn, hrat, c • M⟩ :=
          fun c M ↦ mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ rfl
        dsimp only [add_eq_sta, smul_eq_smul]
        simp only [sta_mk_same_dim, smul_mk, hsmul]
        exact mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ by
          simp; ring))
    (fun a b x ↦ Quotient.inductionOn x fun A ↦ by
      have hsmul : ∀ c : ℝ, mk (RatioMatrix.smul c A) =
          mk ⟨A.rows, A.cols, A.rows_pos, A.cols_pos, A.ratio_eq, c • A.val⟩ :=
        fun c ↦ mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ rfl
      change smul (a + b) (mk A) = sta (smul a (mk A)) (smul b (mk A))
      simp only [smul_mk, hsmul, sta_mk_same_dim]
      exact mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ by
        simp; ring)
    (fun x ↦ Quotient.inductionOn x fun A ↦ by
      change smul (0 : ℝ) (mk A) = zeroOfPos hμ
      have hz : zeroOfPos hμ = mk (zeroMatrixOfDim A.rows_pos A.cols_pos A.ratio_eq) :=
        Quotient.sound (zeroMatrix_leftIdEquiv _ _ rfl rfl)
      rw [hz, smul_mk]
      exact mk_eq_mk_of_same_dim _ _ rfl rfl fun i j ↦ by
        simp [RatioMatrix.smul_val, zeroMatrixOfDim]; rfl)

section SquareQuotient

/-- Global `Zero` instance on `Σ_1`. -/
noncomputable instance instZeroQuotientSigmaOne : Zero (QuotientSigma 1) :=
  zeroOfPosInst zero_lt_one

/-- Global `AddCommGroup` instance on `Σ_1`. -/
noncomputable instance instAddCommGroupQuotientSigmaOne : AddCommGroup (QuotientSigma 1) :=
  addCommGroupOfPos zero_lt_one

/-- Global `Module ℝ` instance on `Σ_1`. -/
noncomputable instance instModuleRealQuotientSigmaOne : Module ℝ (QuotientSigma 1) :=
  moduleOfPos zero_lt_one

/-- The `1 × 1` identity matrix `I_1 ∈ 𝓜_1`. -/
def oneOne : RatioMatrix 1 where
  rows := 1
  cols := 1
  rows_pos := zero_lt_one
  cols_pos := zero_lt_one
  ratio_eq := by norm_num
  val := 1

/-- Any element of `Σ_1` can be represented by a square `n × n` matrix (`n ≥ 1`). -/
theorem exists_square_rep (x : QuotientSigma 1) :
    ∃ (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ),
      x = mk ⟨n, n, hn, hn, by
        have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        exact div_self hn', A⟩ := by
  refine Quotient.inductionOn x fun A ↦ ?_
  have hrow_col : A.rows = A.cols := by
    have h := A.ratio_eq
    have hc : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
    rw [div_eq_one_iff_eq hc] at h
    exact_mod_cast h
  rcases A with ⟨m, n, hm, hn, hrat, val⟩
  dsimp at hrow_col
  subst hrow_col
  exact ⟨m, hm, val, rfl⟩

/-- Multiplication on `Σ_1` induced by `⋉`. -/
def mulOne (x y : QuotientSigma 1) : QuotientSigma 1 :=
  Quotient.lift
    (fun M : RatioMatrix (1 * 1) ↦
      mk ⟨M.rows, M.cols, M.rows_pos, M.cols_pos, by simpa using M.ratio_eq, M.val⟩)
    (fun _ _ hM ↦ Quotient.sound hM)
    (stp x y)

/-- Global `One` instance on `Σ_1`. -/
noncomputable instance instOneQuotientSigmaOne : One (QuotientSigma 1) :=
  ⟨mk oneOne⟩

/-- Global `Mul` instance on `Σ_1`. -/
noncomputable instance instMulQuotientSigmaOne : Mul (QuotientSigma 1) :=
  ⟨mulOne⟩

/-- When `A, B : Matrix (Fin n) (Fin n) ℝ`, `⟨A⟩ ⋉ ⟨B⟩ = ⟨A * B⟩` in `Σ_1`. -/
theorem mulOne_mk_square {n : ℕ} (hn : 0 < n) (hrat : (n : ℚ) / (n : ℚ) = 1)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    mulOne (mk ⟨n, n, hn, hn, hrat, A⟩) (mk ⟨n, n, hn, hn, hrat, B⟩) =
      mk ⟨n, n, hn, hn, hrat, A * B⟩ := by
  change mk _ = mk _
  apply Quotient.sound
  have hlcm : Nat.lcm n n = n := Nat.lcm_self n
  have hdiv : Nat.lcm n n / n = 1 := by rw [hlcm, Nat.div_self hn]
  have hrow' :
      (({ rows := n, cols := n, rows_pos := hn, cols_pos := hn, ratio_eq := hrat, val := A } :
        RatioMatrix 1).leftStp ⟨n, n, hn, hn, hrat, B⟩).toPosMatrix.rows * 1 =
      ({ rows := n, cols := n, rows_pos := hn, cols_pos := hn, ratio_eq := hrat, val := A * B } :
        RatioMatrix 1).toPosMatrix.rows := by
    simp only [RatioMatrix.toPosMatrix_rows, RatioMatrix.toPosMatrix_cols,
      RatioMatrix.leftStp_rows, PosMatrix.leftStp_rows, hlcm, Nat.div_self hn, mul_one]
  have hcol' :
      (({ rows := n, cols := n, rows_pos := hn, cols_pos := hn, ratio_eq := hrat, val := A } :
        RatioMatrix 1).leftStp ⟨n, n, hn, hn, hrat, B⟩).toPosMatrix.cols * 1 =
      ({ rows := n, cols := n, rows_pos := hn, cols_pos := hn, ratio_eq := hrat, val := A * B } :
        RatioMatrix 1).toPosMatrix.cols := by
    simp only [RatioMatrix.toPosMatrix_rows, RatioMatrix.toPosMatrix_cols,
      RatioMatrix.leftStp_cols, PosMatrix.leftStp_cols, hlcm, Nat.div_self hn, mul_one]
  refine leftIdEquiv_of_kronOne zero_lt_one hrow' hcol' ?_
  ext i j
  have hent := congr_fun (congr_fun (Matrix.semiTensor_eq_mul (Nat.ne_of_gt hn) A B) i) j
  rw [Matrix.submatrix_apply, kroneckerReindex_apply,
    Subsingleton.elim (Fin.modNat _) (Fin.modNat _), Matrix.one_apply_eq, mul_one]
  exact (congr_arg₂ _ (Fin.ext (Nat.div_one _)) (Fin.ext (Nat.div_one _))).trans hent

private theorem mul_one_eq_mulOne (a b : QuotientSigma 1) : a * b = mulOne a b := rfl
private theorem zero_one_eq_zeroOfPos : (0 : QuotientSigma 1) = zeroOfPos zero_lt_one := rfl

/-- Global associative `Ring` structure on `(Σ_1, ∔, ⋉)`. -/
noncomputable instance instRingQuotientSigmaOne : Ring (QuotientSigma 1) where
  mul_assoc x y z := by
    obtain ⟨m, n, hm, hn, hrat, A, B, C, rfl, rfl, rfl⟩ := exists_common_dim₃ x y z
    have hmn : m = n := by
      have hc : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [div_eq_one_iff_eq hc] at hrat
      exact_mod_cast hrat
    subst hmn
    simp only [mul_one_eq_mulOne, mulOne_mk_square, Matrix.mul_assoc]
  one_mul x := by
    obtain ⟨n, hn, A, rfl⟩ := exists_square_rep x
    have hone : mk oneOne = mk ⟨n, n, hn, hn, by
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      exact div_self hn', (1 : Matrix (Fin n) (Fin n) ℝ)⟩ := by
      apply Quotient.sound
      refine leftIdEquiv_of_kronOne hn (one_mul n) (one_mul n) ?_
      ext i j
      have hi_lt : i.1 < n := i.2
      have hj_lt : j.1 < n := j.2
      change (kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))
        (Fin.cast (one_mul n).symm ⟨i.1, hi_lt⟩) (Fin.cast (one_mul n).symm ⟨j.1, hj_lt⟩) =
        (1 : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
      simp [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff,
        Fin.divNat, Fin.modNat, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt,
        Nat.div_eq_of_lt hi_lt, Nat.div_eq_of_lt hj_lt]
    change mulOne (mk oneOne) _ = _
    rw [hone, mulOne_mk_square, Matrix.one_mul]
  mul_one x := by
    obtain ⟨n, hn, A, rfl⟩ := exists_square_rep x
    have hone : mk oneOne = mk ⟨n, n, hn, hn, by
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      exact div_self hn', (1 : Matrix (Fin n) (Fin n) ℝ)⟩ := by
      apply Quotient.sound
      refine leftIdEquiv_of_kronOne hn (one_mul n) (one_mul n) ?_
      ext i j
      have hi_lt : i.1 < n := i.2
      have hj_lt : j.1 < n := j.2
      change (kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))
        (Fin.cast (one_mul n).symm ⟨i.1, hi_lt⟩) (Fin.cast (one_mul n).symm ⟨j.1, hj_lt⟩) =
        (1 : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
      simp [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff,
        Fin.divNat, Fin.modNat, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt,
        Nat.div_eq_of_lt hi_lt, Nat.div_eq_of_lt hj_lt]
    change mulOne _ (mk oneOne) = _
    rw [hone, mulOne_mk_square, Matrix.mul_one]
  left_distrib x y z := by
    obtain ⟨m, n, hm, hn, hrat, A, B, C, rfl, rfl, rfl⟩ := exists_common_dim₃ x y z
    have hmn : m = n := by
      have hc : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [div_eq_one_iff_eq hc] at hrat
      exact_mod_cast hrat
    subst hmn
    simp only [add_eq_sta, mul_one_eq_mulOne, sta_mk_same_dim, mulOne_mk_square, Matrix.mul_add]
  right_distrib x y z := by
    obtain ⟨m, n, hm, hn, hrat, A, B, C, rfl, rfl, rfl⟩ := exists_common_dim₃ x y z
    have hmn : m = n := by
      have hc : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [div_eq_one_iff_eq hc] at hrat
      exact_mod_cast hrat
    subst hmn
    simp only [add_eq_sta, mul_one_eq_mulOne, sta_mk_same_dim, mulOne_mk_square, Matrix.add_mul]
  zero_mul x := by
    obtain ⟨n, hn, A, rfl⟩ := exists_square_rep x
    have hz : zeroOfPos zero_lt_one = mk ⟨n, n, hn, hn, by
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      exact div_self hn', (0 : Matrix (Fin n) (Fin n) ℝ)⟩ :=
      Quotient.sound (zeroMatrix_leftIdEquiv _ _ rfl rfl)
    rw [zero_one_eq_zeroOfPos, hz, mul_one_eq_mulOne, mulOne_mk_square, Matrix.zero_mul]
  mul_zero x := by
    obtain ⟨n, hn, A, rfl⟩ := exists_square_rep x
    have hz : zeroOfPos zero_lt_one = mk ⟨n, n, hn, hn, by
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      exact div_self hn', (0 : Matrix (Fin n) (Fin n) ℝ)⟩ :=
      Quotient.sound (zeroMatrix_leftIdEquiv _ _ rfl rfl)
    rw [zero_one_eq_zeroOfPos, hz, mul_one_eq_mulOne, mulOne_mk_square, Matrix.mul_zero]

/-- Associative `ℝ`-algebra structure on `(Σ_1, ∔, ⋉)`. -/
noncomputable instance instAlgebraRealQuotientSigmaOne : Algebra ℝ (QuotientSigma 1) :=
  Algebra.ofModule
    (fun r x y ↦ by
      obtain ⟨m, n, hm, hn, hrat, A, B, rfl, rfl⟩ := exists_common_dim₂ x y
      have hmn : m = n := by
        have hc : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        rw [div_eq_one_iff_eq hc] at hrat
        exact_mod_cast hrat
      subst hmn
      have hsmul : ∀ (c : ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
          mk (RatioMatrix.smul c ⟨m, m, hm, hn, hrat, M⟩) = mk ⟨m, m, hm, hn, hrat, c • M⟩ :=
        fun _ _ ↦ rfl
      simp only [smul_eq_smul, mul_one_eq_mulOne, smul_mk, hsmul, mulOne_mk_square,
        Matrix.smul_mul])
    (fun r x y ↦ by
      obtain ⟨m, n, hm, hn, hrat, A, B, rfl, rfl⟩ := exists_common_dim₂ x y
      have hmn : m = n := by
        have hc : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        rw [div_eq_one_iff_eq hc] at hrat
        exact_mod_cast hrat
      subst hmn
      have hsmul : ∀ (c : ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
          mk (RatioMatrix.smul c ⟨m, m, hm, hn, hrat, M⟩) = mk ⟨m, m, hm, hn, hrat, c • M⟩ :=
        fun _ _ ↦ rfl
      simp only [smul_eq_smul, mul_one_eq_mulOne, smul_mk, hsmul, mulOne_mk_square,
        Matrix.mul_smul])

/-- **Theorem 13 (Lie ring)**: `(Σ_1, ∔, ⋉)` with commutator bracket
`[⟨A⟩, ⟨B⟩] = ⟨A⟩ ⋉ ⟨B⟩ vdash ⟨B⟩ ⋉ ⟨A⟩` (Equation (15)) is a Lie ring. -/
noncomputable instance instLieRingQuotientSigmaOne : LieRing (QuotientSigma 1) :=
  LieRing.ofAssociativeRing

/-- **Theorem 13 (Lie algebra)**: `(Σ_1, ∔, ⋉)` with commutator bracket
`[⟨A⟩, ⟨B⟩] = ⟨A⟩ ⋉ ⟨B⟩ vdash ⟨B⟩ ⋉ ⟨A⟩` (Equation (15)) is a real Lie algebra. -/
noncomputable instance instLieAlgebraRealQuotientSigmaOne : LieAlgebra ℝ (QuotientSigma 1) :=
  LieAlgebra.ofAssociativeAlgebra

/-- Explicit formula (Equation (15)) for the Lie bracket on `Σ_1`. -/
theorem lie_bracket_eq (x y : QuotientSigma 1) :
    ⁅x, y⁆ = sts (mulOne x y) (mulOne y x) :=
  rfl

end SquareQuotient

end QuotientSigma

end Papers.arxiv_1608_01578
