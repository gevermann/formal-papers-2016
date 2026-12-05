/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1608_01578.InnerProduct
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-Completeness of `Σ_μ` and Cauchy Sequence Construction

This module formalizes the second half of Section 3 (Equations (35)–(36) and
Proposition 16) of Kuize Zhang,
*"Basis for the linear space of matrices under equivalence"* (`arXiv:1608.01578v1`):

- The sequence of entry-replacement operators `δ_n : 𝓜 → 𝓜` replacing zero entries by
  `1 / 2^{2^{n-1} / ln 2} = exp(-2^{n-1})` (`deltaStepVal`, `deltaMap`).
- The recursive sequence `⟨A_1⟩, ⟨A_2⟩, … ∈ Σ_μ` (`cauchySeqMat`, `cauchySeqElem`) starting
  from any `A_1 ∈ 𝓜_μ` with all entries nonzero and setting `A_n = δ_n(A_{n-1} ⊗ I_2)` for
  `n > 1`, together with the proof that every `A_n` is irreducible (`cauchySeqMat_isIrreducible`).
- **Proposition 16 (Part 1, Cauchy property)**: `⟨A_1⟩, ⟨A_2⟩, …` is a Cauchy
  sequence in the repaired row-normalized inner product space `(Σ_μ, normInner)`
  (`paperDist_cauchySeqElem_succ`, `paperDist_cauchySeqElem_succ_le`,
  `cauchySeqElem_cauchySeq_norm`).

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 3
(Equations (35)–(36), Proposition 16, lines 762–837).

## Formalization Notes

In `basis.tex` lines 814–832, the step-distance estimate is stated for the unnormalized distance
(Equation (34), `paperDist`), which violates the triangle inequality; under the repaired
row-normalized distance (`normInner`), `‖x - y‖ ≤ paperDist x y` (`norm_sub_le_paperDist`) makes
the sequence genuinely Cauchy (`cauchySeqElem_cauchySeq_norm`).
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open scoped BigOperators
open PaperLib.Matrix

section DeltaOperators

/-- Step entry value `1 / 2^{2^{n-1} / ln 2}` used in the definition of `δ_n` (`n ≥ 1`). -/
noncomputable def deltaStepVal (n : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (((2 : ℝ) ^ (n - 1)) / Real.log 2))

/-- For `1 ≤ n`, `1 / 2^{2^{n-1} / ln 2} = exp(-2^{n-1})`. -/
theorem deltaStepVal_eq_exp (n : ℕ) (_hn : 1 ≤ n) :
    deltaStepVal n = Real.exp (-((2 : ℝ) ^ (n - 1))) := by
  dsimp [deltaStepVal]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2, one_div, ← Real.exp_neg]

/-- Positivity of `deltaStepVal n` for `1 ≤ n`. -/
theorem deltaStepVal_pos (n : ℕ) (hn : 1 ≤ n) : 0 < deltaStepVal n := by
  rw [deltaStepVal_eq_exp n hn]
  exact Real.exp_pos _

/-- Entrywise operator `δ_n : ℝ^{m × p} → ℝ^{m × p}` replacing zero entries with
`deltaStepVal n` and leaving nonzero entries unchanged. -/
noncomputable def deltaMap {m p : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if A i j ≠ 0 then A i j else deltaStepVal n

@[simp]
theorem deltaMap_apply {m p : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    deltaMap n A i j = if A i j ≠ 0 then A i j else deltaStepVal n := rfl

/-- `δ_n` restricted to `𝓜_μ`. -/
noncomputable def RatioMatrix.deltaMap {μ : ℚ} (n : ℕ) (A : RatioMatrix μ) : RatioMatrix μ where
  rows := A.rows
  cols := A.cols
  rows_pos := A.rows_pos
  cols_pos := A.cols_pos
  ratio_eq := A.ratio_eq
  val := Papers.arxiv_1608_01578.deltaMap n A.val

@[simp]
theorem RatioMatrix.deltaMap_rows {μ : ℚ} (n : ℕ) (A : RatioMatrix μ) :
    (A.deltaMap n).rows = A.rows := rfl

@[simp]
theorem RatioMatrix.deltaMap_cols {μ : ℚ} (n : ℕ) (A : RatioMatrix μ) :
    (A.deltaMap n).cols = A.cols := rfl

@[simp]
theorem RatioMatrix.deltaMap_val {μ : ℚ} (n : ℕ) (A : RatioMatrix μ) :
    (A.deltaMap n).val = Papers.arxiv_1608_01578.deltaMap n A.val := rfl

end DeltaOperators

section SequenceDefinition

/-- Matrix sequence `A_1, A_2, …` in `𝓜_μ` (Equation (36)), indexed from `k = 0`:
`cauchySeqMat A₁ 0 = A₁` and `cauchySeqMat A₁ (k + 1) = δ_{k+2}(cauchySeqMat A₁ k ⊗ I_2)`. -/
noncomputable def cauchySeqMat {μ : ℚ} (A₁ : RatioMatrix μ) : ℕ → RatioMatrix μ
  | 0 => A₁
  | k + 1 => ((cauchySeqMat A₁ k).kronOne zero_lt_two).deltaMap (k + 2)

/-- Quotient sequence `⟨A_1⟩, ⟨A_2⟩, …` in `Σ_μ` (Equation (36)). -/
noncomputable def cauchySeqElem {μ : ℚ} (A₁ : RatioMatrix μ) (k : ℕ) : QuotientSigma μ :=
  QuotientSigma.mk (cauchySeqMat A₁ k)

@[simp]
theorem cauchySeqMat_rows {μ : ℚ} (A₁ : RatioMatrix μ) (k : ℕ) :
    (cauchySeqMat A₁ k).rows = 2 ^ k * A₁.rows := by
  induction k with
  | zero => simp [cauchySeqMat]
  | succ k ih =>
    simp only [cauchySeqMat, RatioMatrix.deltaMap_rows, RatioMatrix.kronOne_rows, ih, pow_succ]
    ring

@[simp]
theorem cauchySeqMat_cols {μ : ℚ} (A₁ : RatioMatrix μ) (k : ℕ) :
    (cauchySeqMat A₁ k).cols = 2 ^ k * A₁.cols := by
  induction k with
  | zero => simp [cauchySeqMat]
  | succ k ih =>
    simp only [cauchySeqMat, RatioMatrix.deltaMap_cols, RatioMatrix.kronOne_cols, ih, pow_succ]
    ring

/-- Every entry of `A_{k+1}` is nonzero whenever every entry of `A_1` is nonzero. -/
theorem cauchySeqMat_entry_ne_zero {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (k : ℕ)
    (i : Fin (cauchySeqMat A₁ k).rows) (j : Fin (cauchySeqMat A₁ k).cols) :
    (cauchySeqMat A₁ k).val i j ≠ 0 := by
  induction k with
  | zero => exact hA₁ i j
  | succ k _ =>
    change (if ((cauchySeqMat A₁ k).kronOne zero_lt_two).val i j ≠ 0 then
      ((cauchySeqMat A₁ k).kronOne zero_lt_two).val i j else deltaStepVal (k + 2)) ≠ 0
    split_ifs with h
    · exact h
    · exact ne_of_gt (deltaStepVal_pos (k + 2) (by omega))

/-- Any matrix in `𝓜` all of whose entries are nonzero is irreducible, since `B ⊗ I_s` for
`s ≥ 2` has zero entries outside the block diagonal (`i % s ≠ j % s`). -/
theorem isIrreducible_of_all_ne_zero (M : PosMatrix) (hM : ∀ i j, M.val i j ≠ 0) :
    IsIrreducible M := by
  rintro ⟨B, s, hs, heq⟩
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le zero_lt_two hs
  have hrows : M.rows = B.rows * s := congr_arg PosMatrix.rows heq
  have hcols : M.cols = B.cols * s := congr_arg PosMatrix.cols heq
  have h1_lt_cols : 1 < B.cols * s := by
    have h1 : 1 * s ≤ B.cols * s := Nat.mul_le_mul_right s B.cols_pos
    omega
  have h0_lt_rows : 0 < B.rows * s := Nat.mul_pos B.rows_pos hs_pos
  have hentry : M.val (Fin.cast hrows.symm ⟨0, h0_lt_rows⟩)
      (Fin.cast hcols.symm ⟨1, h1_lt_cols⟩) =
      (B.kronOne hs_pos).val ⟨0, h0_lt_rows⟩ ⟨1, h1_lt_cols⟩ := by
    have hsub : ∀ {X Y : PosMatrix} (h : X = Y)
        (hr : B.rows * s = X.rows) (hc : B.cols * s = X.cols)
        (hr' : X.rows = Y.rows) (hc' : X.cols = Y.cols),
        X.val (Fin.cast hr ⟨0, h0_lt_rows⟩) (Fin.cast hc ⟨1, h1_lt_cols⟩) =
          Y.val (Fin.cast (hr.trans hr') ⟨0, h0_lt_rows⟩)
            (Fin.cast (hc.trans hc') ⟨1, h1_lt_cols⟩) := by
      intro X Y h _ _ _ _; subst h; rfl
    exact hsub heq hrows.symm hcols.symm hrows hcols
  have hkron0 : (B.kronOne hs_pos).val ⟨0, h0_lt_rows⟩ ⟨1, h1_lt_cols⟩ = 0 := by
    change kroneckerReindex B.val (1 : Matrix (Fin s) (Fin s) ℝ)
      ⟨0, h0_lt_rows⟩ ⟨1, h1_lt_cols⟩ = 0
    simp only [kroneckerReindex_apply, Fin.divNat, Fin.modNat,
      Matrix.one_apply, Fin.ext_iff, Nat.zero_mod, Nat.mod_eq_of_lt hs]
    norm_num
  exact hM _ _ (hentry.trans hkron0)

/-- Every `A_{k+1}` in Equation (36) is irreducible (`basis.tex` line 782). -/
theorem cauchySeqMat_isIrreducible {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (k : ℕ) :
    IsIrreducible (cauchySeqMat A₁ k).toPosMatrix :=
  isIrreducible_of_all_ne_zero _ (cauchySeqMat_entry_ne_zero A₁ hA₁ k)

end SequenceDefinition

section BlockCopyStructure

/-- One-step entry evaluation of `cauchySeqMat A₁ (k + 1)` at `(i₀ * 2 + b₁, j₀ * 2 + b₂)`. -/
theorem cauchySeqMat_succ_entry {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (k : ℕ)
    (i₀ : Fin (cauchySeqMat A₁ k).rows) (j₀ : Fin (cauchySeqMat A₁ k).cols)
    (b₁ b₂ : Fin 2)
    (hi : i₀.1 * 2 + b₁.1 < (cauchySeqMat A₁ (k + 1)).rows)
    (hj : j₀.1 * 2 + b₂.1 < (cauchySeqMat A₁ (k + 1)).cols) :
    (cauchySeqMat A₁ (k + 1)).val ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩ =
      if b₁ = b₂ then (cauchySeqMat A₁ k).val i₀ j₀ else deltaStepVal (k + 2) := by
  have hkron : ((cauchySeqMat A₁ k).kronOne zero_lt_two).val
      ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩ =
      (cauchySeqMat A₁ k).val i₀ j₀ *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) b₁ b₂ := by
    have h0 : ((cauchySeqMat A₁ k).kronOne zero_lt_two).val
        ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩ =
        (cauchySeqMat A₁ k).val
          ⟨(i₀.1 * 2 + b₁.1) / 2, (finProdFinEquiv.symm ⟨i₀.1 * 2 + b₁.1, hi⟩).1.2⟩
          ⟨(j₀.1 * 2 + b₂.1) / 2, (finProdFinEquiv.symm ⟨j₀.1 * 2 + b₂.1, hj⟩).1.2⟩ *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ⟨(i₀.1 * 2 + b₁.1) % 2, Nat.mod_lt _ zero_lt_two⟩
          ⟨(j₀.1 * 2 + b₂.1) % 2, Nat.mod_lt _ zero_lt_two⟩ := by
      erw [RatioMatrix.kronOne_val, kroneckerReindex_apply]
      rfl
    rw [h0]
    have hdiv1 : (⟨(i₀.1 * 2 + b₁.1) / 2,
        (finProdFinEquiv.symm ⟨i₀.1 * 2 + b₁.1, hi⟩).1.2⟩ : Fin (cauchySeqMat A₁ k).rows) = i₀ := by
      ext; dsimp only
      rw [mul_comm i₀.1 2, Nat.mul_add_div zero_lt_two, Nat.div_eq_of_lt b₁.2, add_zero]
    have hdiv2 : (⟨(j₀.1 * 2 + b₂.1) / 2,
        (finProdFinEquiv.symm ⟨j₀.1 * 2 + b₂.1, hj⟩).1.2⟩ : Fin (cauchySeqMat A₁ k).cols) = j₀ := by
      ext; dsimp only
      rw [mul_comm j₀.1 2, Nat.mul_add_div zero_lt_two, Nat.div_eq_of_lt b₂.2, add_zero]
    have hmod1 : (⟨(i₀.1 * 2 + b₁.1) % 2, Nat.mod_lt _ zero_lt_two⟩ : Fin 2) = b₁ := by
      ext; dsimp only
      rw [mul_comm i₀.1 2, Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.2]
    have hmod2 : (⟨(j₀.1 * 2 + b₂.1) % 2, Nat.mod_lt _ zero_lt_two⟩ : Fin 2) = b₂ := by
      ext; dsimp only
      rw [mul_comm j₀.1 2, Nat.mul_add_mod, Nat.mod_eq_of_lt b₂.2]
    rw [hdiv1, hdiv2, hmod1, hmod2]
  have hstep : (cauchySeqMat A₁ (k + 1)).val
      ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩ =
      if ((cauchySeqMat A₁ k).kronOne zero_lt_two).val
        ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩ ≠ 0 then
        ((cauchySeqMat A₁ k).kronOne zero_lt_two).val
          ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩
      else deltaStepVal (k + 2) := rfl
  rw [hstep, hkron]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [Matrix.one_apply_eq, mul_one, cauchySeqMat_entry_ne_zero A₁ hA₁ k i₀ j₀,
      ne_eq, not_false_eq_true, ↓reduceIte]
  · simp only [Matrix.one_apply_ne hb, mul_zero, ne_eq, not_true_eq_false, hb, ↓reduceIte]

/-- For every `d : ℕ`, `A_{m + d + 1}` preserves all `2^d` diagonal-block copies of `A_{m + 1}`:
at `(i₀ * 2^d + w, j₀ * 2^d + w)` (`0 ≤ w < 2^d`), the entry equals `A_{m + 1}(i₀, j₀)`. -/
theorem cauchySeqMat_diag_copy {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (m d : ℕ)
    (i₀ : Fin (cauchySeqMat A₁ m).rows) (j₀ : Fin (cauchySeqMat A₁ m).cols)
    (w : Fin (2 ^ d))
    (hi : i₀.1 * 2 ^ d + w.1 < (cauchySeqMat A₁ (m + d)).rows)
    (hj : j₀.1 * 2 ^ d + w.1 < (cauchySeqMat A₁ (m + d)).cols) :
    (cauchySeqMat A₁ (m + d)).val ⟨i₀.1 * 2 ^ d + w.1, hi⟩ ⟨j₀.1 * 2 ^ d + w.1, hj⟩ =
      (cauchySeqMat A₁ m).val i₀ j₀ := by
  induction d with
  | zero =>
    exact congr_arg₂ (cauchySeqMat A₁ (m + 0)).val
      (Fin.ext (by simp)) (Fin.ext (by simp))
  | succ d ih =>
    have hw_div_lt : w.1 / 2 < 2 ^ d :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact w.2)
    let w' : Fin (2 ^ d) := ⟨w.1 / 2, hw_div_lt⟩
    let b : Fin 2 := ⟨w.1 % 2, Nat.mod_lt w.1 zero_lt_two⟩
    have hi_r : i₀.1 * 2 ^ (d + 1) + w.1 < 2 ^ (m + (d + 1)) * A₁.rows :=
      (cauchySeqMat_rows A₁ (m + (d + 1))) ▸ hi
    have hj_c : j₀.1 * 2 ^ (d + 1) + w.1 < 2 ^ (m + (d + 1)) * A₁.cols :=
      (cauchySeqMat_cols A₁ (m + (d + 1))) ▸ hj
    have hi_prev : i₀.1 * 2 ^ d + w'.1 < (cauchySeqMat A₁ (m + d)).rows := by
      suffices h_lt : i₀.1 * 2 ^ d + w'.1 < 2 ^ (m + d) * A₁.rows from
        (cauchySeqMat_rows A₁ (m + d)).symm ▸ h_lt
      have hw_id := Nat.div_add_mod w.1 2
      have hpow_d : i₀.1 * 2 ^ (d + 1) = (i₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
      have h1 : i₀.1 * 2 ^ (d + 1) + w.1 = (i₀.1 * 2 ^ d + w'.1) * 2 + b.1 := by
        dsimp [w', b]; rw [hpow_d]; nlinarith
      have h2 : 2 ^ (m + (d + 1)) * A₁.rows = (2 ^ (m + d) * A₁.rows) * 2 := by
        rw [← Nat.add_assoc, pow_succ]; ring
      omega
    have hj_prev : j₀.1 * 2 ^ d + w'.1 < (cauchySeqMat A₁ (m + d)).cols := by
      suffices h_lt : j₀.1 * 2 ^ d + w'.1 < 2 ^ (m + d) * A₁.cols from
        (cauchySeqMat_cols A₁ (m + d)).symm ▸ h_lt
      have hw_id := Nat.div_add_mod w.1 2
      have hpow_d : j₀.1 * 2 ^ (d + 1) = (j₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
      have h1 : j₀.1 * 2 ^ (d + 1) + w.1 = (j₀.1 * 2 ^ d + w'.1) * 2 + b.1 := by
        dsimp [w', b]; rw [hpow_d]; nlinarith
      have h2 : 2 ^ (m + (d + 1)) * A₁.cols = (2 ^ (m + d) * A₁.cols) * 2 := by
        rw [← Nat.add_assoc, pow_succ]; ring
      omega
    have hi_eq : (⟨i₀.1 * 2 ^ (d + 1) + w.1, hi⟩ : Fin (cauchySeqMat A₁ (m + (d + 1))).rows) =
        ⟨(i₀.1 * 2 ^ d + w'.1) * 2 + b.1, by
          have hw_id := Nat.div_add_mod w.1 2
          have hpow_d : i₀.1 * 2 ^ (d + 1) = (i₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
          have h1 : (i₀.1 * 2 ^ d + w'.1) * 2 + b.1 = i₀.1 * 2 ^ (d + 1) + w.1 := by
            dsimp [w', b]; rw [hpow_d]; nlinarith
          rw [h1]; exact hi⟩ := by
      ext; have hw_id := Nat.div_add_mod w.1 2
      have hpow_d : i₀.1 * 2 ^ (d + 1) = (i₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
      dsimp [w', b]; rw [hpow_d]; nlinarith
    have hj_eq : (⟨j₀.1 * 2 ^ (d + 1) + w.1, hj⟩ : Fin (cauchySeqMat A₁ (m + (d + 1))).cols) =
        ⟨(j₀.1 * 2 ^ d + w'.1) * 2 + b.1, by
          have hw_id := Nat.div_add_mod w.1 2
          have hpow_d : j₀.1 * 2 ^ (d + 1) = (j₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
          have h1 : (j₀.1 * 2 ^ d + w'.1) * 2 + b.1 = j₀.1 * 2 ^ (d + 1) + w.1 := by
            dsimp [w', b]; rw [hpow_d]; nlinarith
          rw [h1]; exact hj⟩ := by
      ext; have hw_id := Nat.div_add_mod w.1 2
      have hpow_d : j₀.1 * 2 ^ (d + 1) = (j₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
      dsimp [w', b]; rw [hpow_d]; nlinarith
    rw [hi_eq, hj_eq]
    have hi_succ :
        (⟨i₀.1 * 2 ^ d + w'.1, hi_prev⟩ : Fin (cauchySeqMat A₁ (m + d)).rows).1 * 2 + b.1 <
          (cauchySeqMat A₁ (m + d + 1)).rows := by
      have hw_id := Nat.div_add_mod w.1 2
      have hpow_d : i₀.1 * 2 ^ (d + 1) = (i₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
      have h1 : (i₀.1 * 2 ^ d + w'.1) * 2 + b.1 = i₀.1 * 2 ^ (d + 1) + w.1 := by
        dsimp [w', b]; rw [hpow_d]; nlinarith
      rw [h1]; exact hi
    have hj_succ :
        (⟨j₀.1 * 2 ^ d + w'.1, hj_prev⟩ : Fin (cauchySeqMat A₁ (m + d)).cols).1 * 2 + b.1 <
          (cauchySeqMat A₁ (m + d + 1)).cols := by
      have hw_id := Nat.div_add_mod w.1 2
      have hpow_d : j₀.1 * 2 ^ (d + 1) = (j₀.1 * 2 ^ d) * 2 := by rw [pow_succ]; ring
      have h1 : (j₀.1 * 2 ^ d + w'.1) * 2 + b.1 = j₀.1 * 2 ^ (d + 1) + w.1 := by
        dsimp [w', b]; rw [hpow_d]; nlinarith
      rw [h1]; exact hj
    have hsucc := cauchySeqMat_succ_entry A₁ hA₁ (m + d)
      ⟨i₀.1 * 2 ^ d + w'.1, hi_prev⟩ ⟨j₀.1 * 2 ^ d + w'.1, hj_prev⟩ b b hi_succ hj_succ
    simp only [↓reduceIte] at hsucc
    exact hsucc.trans (ih w' hi_prev hj_prev)

end BlockCopyStructure

section ConvergenceAndNonConvergence

/-- Entrywise evaluation of `RatioMatrix.leftSts`. -/
theorem leftSts_entry {μ : ℚ} (A B : RatioMatrix μ)
    (i : Fin (A.leftSts B).rows) (j : Fin (A.leftSts B).cols)
    (hiA : i.1 / (Nat.lcm A.rows B.rows / A.rows) < A.rows)
    (hjA : j.1 / (Nat.lcm A.rows B.rows / A.rows) < A.cols)
    (hiB : i.1 / (Nat.lcm A.rows B.rows / B.rows) < B.rows)
    (hjB : j.1 / (Nat.lcm A.rows B.rows / B.rows) < B.cols) :
    (A.leftSts B).val i j =
      A.val ⟨i.1 / (Nat.lcm A.rows B.rows / A.rows), hiA⟩
            ⟨j.1 / (Nat.lcm A.rows B.rows / A.rows), hjA⟩ *
        (if i.1 % (Nat.lcm A.rows B.rows / A.rows) =
            j.1 % (Nat.lcm A.rows B.rows / A.rows) then 1 else 0) -
      B.val ⟨i.1 / (Nat.lcm A.rows B.rows / B.rows), hiB⟩
            ⟨j.1 / (Nat.lcm A.rows B.rows / B.rows), hjB⟩ *
        (if i.1 % (Nat.lcm A.rows B.rows / B.rows) =
            j.1 % (Nat.lcm A.rows B.rows / B.rows) then 1 else 0) := by
  have h0 : (A.leftSts B).val i j =
      A.val ⟨i.1 / (Nat.lcm A.rows B.rows / A.rows), hiA⟩
            ⟨j.1 / (Nat.lcm A.rows B.rows / A.rows), hjA⟩ *
        (1 : Matrix (Fin (Nat.lcm A.rows B.rows / A.rows))
          (Fin (Nat.lcm A.rows B.rows / A.rows)) ℝ)
          ⟨i.1 % (Nat.lcm A.rows B.rows / A.rows), Nat.mod_lt _
            (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.rows_pos B.rows_pos)
              (Nat.dvd_lcm_left _ _)) A.rows_pos)⟩
          ⟨j.1 % (Nat.lcm A.rows B.rows / A.rows), Nat.mod_lt _
            (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.rows_pos B.rows_pos)
              (Nat.dvd_lcm_left _ _)) A.rows_pos)⟩ +
      (-B.val ⟨i.1 / (Nat.lcm A.rows B.rows / B.rows), hiB⟩
            ⟨j.1 / (Nat.lcm A.rows B.rows / B.rows), hjB⟩) *
        (1 : Matrix (Fin (Nat.lcm A.rows B.rows / B.rows))
          (Fin (Nat.lcm A.rows B.rows / B.rows)) ℝ)
          ⟨i.1 % (Nat.lcm A.rows B.rows / B.rows), Nat.mod_lt _
            (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.rows_pos B.rows_pos)
              (Nat.dvd_lcm_right _ _)) B.rows_pos)⟩
          ⟨j.1 % (Nat.lcm A.rows B.rows / B.rows), Nat.mod_lt _
            (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.rows_pos B.rows_pos)
              (Nat.dvd_lcm_right _ _)) B.rows_pos)⟩ := by
    erw [RatioMatrix.leftSts_val, leftSta_apply,
      kroneckerReindex_apply, kroneckerReindex_apply]
    rfl
  rw [h0]
  simp only [Matrix.one_apply, Fin.ext_iff, neg_mul, ← sub_eq_add_neg]

private theorem isIrreducible_of_entry_zero_one_ne_zero (M : PosMatrix)
    (h0r : 0 < M.rows) (h1c : 1 < M.cols)
    (hne : M.val ⟨0, h0r⟩ ⟨1, h1c⟩ ≠ 0) :
    IsIrreducible M := by
  rintro ⟨B, s, hs, heq⟩
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le zero_lt_two hs
  have hrows : M.rows = B.rows * s := congr_arg PosMatrix.rows heq
  have hcols : M.cols = B.cols * s := congr_arg PosMatrix.cols heq
  have h0_lt : 0 < B.rows * s := Nat.mul_pos B.rows_pos hs_pos
  have h1_lt : 1 < B.cols * s := hcols ▸ h1c
  have hentry : M.val ⟨0, h0r⟩ ⟨1, h1c⟩ =
      (B.kronOne hs_pos).val ⟨0, h0_lt⟩ ⟨1, h1_lt⟩ := by
    have hsub : ∀ {X Y : PosMatrix} (h : X = Y)
        (hr : X.rows = Y.rows) (hc : X.cols = Y.cols)
        (h0X : 0 < X.rows) (h1X : 1 < X.cols),
        X.val ⟨0, h0X⟩ ⟨1, h1X⟩ =
          Y.val ⟨0, hr ▸ h0X⟩ ⟨1, hc ▸ h1X⟩ := by
      intro X Y h _ _ _ _; subst h; rfl
    exact hsub heq hrows hcols h0r h1c
  have hkron0 : (B.kronOne hs_pos).val ⟨0, h0_lt⟩ ⟨1, h1_lt⟩ = 0 := by
    change kroneckerReindex B.val (1 : Matrix (Fin s) (Fin s) ℝ)
      ⟨0, h0_lt⟩ ⟨1, h1_lt⟩ = 0
    simp only [kroneckerReindex_apply, Fin.divNat, Fin.modNat,
      Matrix.one_apply, Fin.ext_iff, Nat.zero_mod, Nat.mod_eq_of_lt hs]
    norm_num
  exact hne (hentry.trans hkron0)

/-- Entry evaluation of `(cauchySeqMat A₁ k).leftSts (cauchySeqMat A₁ (k + 1))`. -/
private theorem cauchySeqMat_succ_leftSts_entry {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (k : ℕ)
    (i₀ : Fin (cauchySeqMat A₁ k).rows) (j₀ : Fin (cauchySeqMat A₁ k).cols)
    (b₁ b₂ : Fin 2)
    (hi : i₀.1 * 2 + b₁.1 < ((cauchySeqMat A₁ k).leftSts (cauchySeqMat A₁ (k + 1))).rows)
    (hj : j₀.1 * 2 + b₂.1 < ((cauchySeqMat A₁ k).leftSts (cauchySeqMat A₁ (k + 1))).cols) :
    ((cauchySeqMat A₁ k).leftSts (cauchySeqMat A₁ (k + 1))).val
        ⟨i₀.1 * 2 + b₁.1, hi⟩ ⟨j₀.1 * 2 + b₂.1, hj⟩ =
      if b₁ = b₂ then 0 else -deltaStepVal (k + 2) := by
  let Ak := cauchySeqMat A₁ k
  let Ak1 := cauchySeqMat A₁ (k + 1)
  have hAk1_rows : Ak1.rows = Ak.rows * 2 := by
    dsimp [Ak1, Ak]; rw [cauchySeqMat_rows, cauchySeqMat_rows, pow_succ]; ring
  have hAk1_cols : Ak1.cols = Ak.cols * 2 := by
    dsimp [Ak1, Ak]; rw [cauchySeqMat_cols, cauchySeqMat_cols, pow_succ]; ring
  have hdvd : Ak.rows ∣ Ak1.rows := ⟨2, hAk1_rows⟩
  have hlcm : Nat.lcm Ak.rows Ak1.rows = Ak1.rows := Nat.lcm_eq_right hdvd
  have hsA : Nat.lcm Ak.rows Ak1.rows / Ak.rows = 2 := by
    rw [hlcm, hAk1_rows, Nat.mul_div_cancel_left _ Ak.rows_pos]
  have hsB : Nat.lcm Ak.rows Ak1.rows / Ak1.rows = 1 := by
    rw [hlcm, Nat.div_self Ak1.rows_pos]
  have hi_Ak1 : i₀.1 * 2 + b₁.1 < Ak1.rows := by
    have hr : (Ak.leftSts Ak1).rows = Ak1.rows := hlcm
    exact hr ▸ hi
  have hj_Ak1 : j₀.1 * 2 + b₂.1 < Ak1.cols := by
    have hc : (Ak.leftSts Ak1).cols = Ak1.cols := by
      rw [RatioMatrix.leftSts_cols, hsA, hAk1_cols]
    exact hc ▸ hj
  rw [leftSts_entry]
  · have hdivA_i : (⟨(i₀.1 * 2 + b₁.1) / (Nat.lcm Ak.rows Ak1.rows / Ak.rows),
        by simp only [hsA]; omega⟩ : Fin Ak.rows) = i₀ := by
      ext; simp only [hsA]; rw [mul_comm i₀.1 2, Nat.mul_add_div zero_lt_two,
        Nat.div_eq_of_lt b₁.2, add_zero]
    have hdivA_j : (⟨(j₀.1 * 2 + b₂.1) / (Nat.lcm Ak.rows Ak1.rows / Ak.rows),
        by simp only [hsA]; omega⟩ : Fin Ak.cols) = j₀ := by
      ext; simp only [hsA]; rw [mul_comm j₀.1 2, Nat.mul_add_div zero_lt_two,
        Nat.div_eq_of_lt b₂.2, add_zero]
    have hmodA_i : (i₀.1 * 2 + b₁.1) % (Nat.lcm Ak.rows Ak1.rows / Ak.rows) = b₁.1 := by
      simp only [hsA]; rw [mul_comm i₀.1 2, Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.2]
    have hmodA_j : (j₀.1 * 2 + b₂.1) % (Nat.lcm Ak.rows Ak1.rows / Ak.rows) = b₂.1 := by
      simp only [hsA]; rw [mul_comm j₀.1 2, Nat.mul_add_mod, Nat.mod_eq_of_lt b₂.2]
    have hdivB_i : (⟨(i₀.1 * 2 + b₁.1) / (Nat.lcm Ak.rows Ak1.rows / Ak1.rows),
        by simp only [hsB, Nat.div_one]; exact hi_Ak1⟩ : Fin Ak1.rows) =
        ⟨i₀.1 * 2 + b₁.1, hi_Ak1⟩ := by
      ext; simp only [hsB, Nat.div_one]
    have hdivB_j : (⟨(j₀.1 * 2 + b₂.1) / (Nat.lcm Ak.rows Ak1.rows / Ak1.rows),
        by simp only [hsB, Nat.div_one]; exact hj_Ak1⟩ : Fin Ak1.cols) =
        ⟨j₀.1 * 2 + b₂.1, hj_Ak1⟩ := by
      ext; simp only [hsB, Nat.div_one]
    have hmodB_eq : (i₀.1 * 2 + b₁.1) % (Nat.lcm Ak.rows Ak1.rows / Ak1.rows) =
        (j₀.1 * 2 + b₂.1) % (Nat.lcm Ak.rows Ak1.rows / Ak1.rows) := by
      simp only [hsB, Nat.mod_one]
    rw [hdivA_i, hdivA_j, hmodA_i, hmodA_j, hdivB_i, hdivB_j]
    have hmodB_eq' : (i₀.1 * 2 + b₁.1) %
          (Nat.lcm (cauchySeqMat A₁ k).rows (cauchySeqMat A₁ (k + 1)).rows /
            (cauchySeqMat A₁ (k + 1)).rows) =
        (j₀.1 * 2 + b₂.1) %
          (Nat.lcm (cauchySeqMat A₁ k).rows (cauchySeqMat A₁ (k + 1)).rows /
            (cauchySeqMat A₁ (k + 1)).rows) := hmodB_eq
    simp only [hmodB_eq', ↓reduceIte, mul_one]
    have hsucc := cauchySeqMat_succ_entry A₁ hA₁ k i₀ j₀ b₁ b₂ hi_Ak1 hj_Ak1
    dsimp [Ak, Ak1]
    rw [hsucc]
    by_cases hb : b₁ = b₂
    · subst hb; simp
    · have hne_val : b₁.1 ≠ b₂.1 := Fin.val_ne_of_ne hb
      simp [hb, hne_val]
  · change (i₀.1 * 2 + b₁.1) / (Nat.lcm Ak.rows Ak1.rows / Ak.rows) < Ak.rows
    simp only [hsA]; omega
  · change (j₀.1 * 2 + b₂.1) / (Nat.lcm Ak.rows Ak1.rows / Ak.rows) < Ak.cols
    simp only [hsA]; omega
  · change (i₀.1 * 2 + b₁.1) / (Nat.lcm Ak.rows Ak1.rows / Ak1.rows) < Ak1.rows
    simp only [hsB, Nat.div_one]; exact hi_Ak1
  · change (j₀.1 * 2 + b₂.1) / (Nat.lcm Ak.rows Ak1.rows / Ak1.rows) < Ak1.cols
    simp only [hsB, Nat.div_one]; exact hj_Ak1

/-- One-step distance identity (`basis.tex` line 815):
`d(⟨A_{k+1}⟩, ⟨A_{k+2}⟩) = √(2 · p · q) · 2^k · δ_{k+2}` where `A_1` has size `p × q`. -/
theorem paperDist_cauchySeqElem_succ {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (k : ℕ) :
    paperDist (cauchySeqElem A₁ k) (cauchySeqElem A₁ (k + 1)) =
      Real.sqrt (2 * (A₁.rows : ℝ) * (A₁.cols : ℝ)) * (2 : ℝ) ^ k * deltaStepVal (k + 2) := by
  let Ak := cauchySeqMat A₁ k
  let Ak1 := cauchySeqMat A₁ (k + 1)
  let D := Ak.leftSts Ak1
  have hAk1_rows : Ak1.rows = Ak.rows * 2 := by
    dsimp [Ak1, Ak]; rw [cauchySeqMat_rows, cauchySeqMat_rows, pow_succ]; ring
  have hAk1_cols : Ak1.cols = Ak.cols * 2 := by
    dsimp [Ak1, Ak]; rw [cauchySeqMat_cols, cauchySeqMat_cols, pow_succ]; ring
  have hD_rows : D.rows = Ak.rows * 2 :=
    (Nat.lcm_eq_right ⟨2, hAk1_rows⟩).trans hAk1_rows
  have hD_cols : D.cols = Ak.cols * 2 := by
    have hdvd : Ak.rows ∣ Ak1.rows := ⟨2, hAk1_rows⟩
    rw [RatioMatrix.leftSts_cols, Nat.lcm_eq_right hdvd, hAk1_rows,
      Nat.mul_div_cancel_left _ Ak.rows_pos]
  have h0r : 0 < D.rows := by rw [hD_rows]; exact Nat.mul_pos Ak.rows_pos zero_lt_two
  have h1c : 1 < D.cols := by
    rw [hD_cols]
    have h1 : 1 * 2 ≤ Ak.cols * 2 := Nat.mul_le_mul_right 2 Ak.cols_pos
    omega
  have hirr : IsIrreducible D.toPosMatrix := by
    refine isIrreducible_of_entry_zero_one_ne_zero D.toPosMatrix h0r h1c ?_
    have hent := cauchySeqMat_succ_leftSts_entry A₁ hA₁ k
      ⟨0, Ak.rows_pos⟩ ⟨0, Ak.cols_pos⟩ ⟨0, zero_lt_two⟩ ⟨1, one_lt_two⟩
      (by change 0 * 2 + 0 < D.rows; omega)
      (by change 0 * 2 + 1 < D.cols; omega)
    have heq0 : (⟨0 * 2 + 0, by omega⟩ : Fin D.rows) = ⟨0, h0r⟩ := by
      ext; simp
    have heq1 : (⟨0 * 2 + 1, by omega⟩ : Fin D.cols) = ⟨1, h1c⟩ := by
      ext; simp
    rw [heq0, heq1] at hent
    change D.val ⟨0, h0r⟩ ⟨1, h1c⟩ ≠ 0
    rw [hent]
    simp only [Fin.ext_iff, zero_ne_one, ↓reduceIte]
    exact neg_ne_zero.mpr (ne_of_gt (deltaStepVal_pos (k + 2) (by omega)))
  change Real.sqrt (paperInner
    (QuotientSigma.sts (QuotientSigma.mk (cauchySeqMat A₁ k))
      (QuotientSigma.mk (cauchySeqMat A₁ (k + 1))))
    (QuotientSigma.sts (QuotientSigma.mk (cauchySeqMat A₁ k))
      (QuotientSigma.mk (cauchySeqMat A₁ (k + 1))))) = _
  rw [QuotientSigma.sts_mk]
  change Real.sqrt (paperInner (QuotientSigma.mk D) (QuotientSigma.mk D)) = _
  rw [paperInner_mk_of_isIrreducible D D hirr hirr]
  have hfrob : frobOnCommonMultiple D D (Nat.lcm D.rows D.rows)
      (Nat.lcm_pos D.rows_pos D.rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) =
      (Ak.rows : ℝ) * (Ak.cols : ℝ) * (2 * (deltaStepVal (k + 2)) ^ 2) := by
    have hcongr := frobOnCommonMultiple_congr rfl rfl (Nat.lcm_self D.rows)
      (Nat.lcm_pos D.rows_pos D.rows_pos) D.rows_pos
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) (dvd_refl D.rows) (dvd_refl D.rows)
    rw [hcongr]
    have hcols_self : D.cols * (D.rows / D.rows) = D.cols := by
      rw [Nat.div_self D.rows_pos, mul_one]
    have hsum_self :
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) =
        ∑ i : Fin D.rows, ∑ j : Fin D.cols, (D.val i j) ^ 2 := by
      have hfrob_def :
          frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) =
          ∑ i : Fin D.rows, ∑ j : Fin (D.cols * (D.rows / D.rows)),
            (D.toPosMatrix.kronOne
              (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
              (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) j *
            (D.toPosMatrix.kronOne
              (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
              (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i)
              (Fin.cast (common_multiple_cols_eq D D (dvd_refl _) (dvd_refl _)) j) := rfl
      rw [hfrob_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Fintype.sum_equiv (finCongr hcols_self) _ _ fun j ↦ ?_
      have hk : ∀ (c : Fin ((D.toPosMatrix.kronOne
          (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).cols)),
          c.1 = j.1 →
          (D.toPosMatrix.kronOne
            (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
            (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) c =
          D.val i (finCongr hcols_self j) := by
        intro c hc
        have h0 : (D.toPosMatrix.kronOne
            (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
            (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) c =
            D.val ⟨i.1 / (D.rows / D.rows),
              (finProdFinEquiv.symm (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i)).1.2⟩
              ⟨c.1 / (D.rows / D.rows), (finProdFinEquiv.symm c).1.2⟩ *
            (1 : Matrix (Fin (D.rows / D.rows)) (Fin (D.rows / D.rows)) ℝ)
              ⟨i.1 % (D.rows / D.rows), Nat.mod_lt _
                (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)⟩
              ⟨c.1 % (D.rows / D.rows), Nat.mod_lt _
                (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)⟩ := by
          erw [PosMatrix.kronOne_val, kroneckerReindex_apply]
          simp only [RatioMatrix.toPosMatrix_val]
          rfl
        rw [h0]
        simp only [Nat.div_self D.rows_pos, Nat.div_one, Nat.mod_one, Matrix.one_apply,
          ↓reduceIte, mul_one]
        congr 1; ext; exact hc
      rw [hk j rfl,
        hk (Fin.cast (common_multiple_cols_eq D D (dvd_refl _) (dvd_refl _)) j) rfl, sq]
    rw [hsum_self]
    let e_row : Fin Ak.rows × Fin 2 ≃ Fin D.rows :=
      finProdFinEquiv.trans (finCongr hD_rows.symm)
    let e_col : Fin Ak.cols × Fin 2 ≃ Fin D.cols :=
      finProdFinEquiv.trans (finCongr hD_cols.symm)
    have hsum_row :
        ∑ i : Fin D.rows, ∑ j : Fin D.cols, (D.val i j) ^ 2 =
        ∑ i₀ : Fin Ak.rows, ∑ b₁ : Fin 2, ∑ j : Fin D.cols, (D.val (e_row (i₀, b₁)) j) ^ 2 := by
      refine Eq.trans ?_ (Finset.sum_product
        (s := (Finset.univ : Finset (Fin Ak.rows)))
        (t := (Finset.univ : Finset (Fin 2)))
        (f := fun p : Fin Ak.rows × Fin 2 ↦ ∑ j : Fin D.cols, (D.val (e_row p) j) ^ 2))
      rw [Finset.univ_product_univ]
      refine Finset.sum_bij (fun i _ ↦ e_row.symm i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e_row.symm.injective h)
        (fun p _ ↦ ⟨e_row p, Finset.mem_univ _, e_row.symm_apply_apply p⟩) fun i _ ↦ ?_
      simp [e_row.apply_symm_apply]
    have hinner : ∀ (i₀ : Fin Ak.rows) (b₁ : Fin 2),
        ∑ j : Fin D.cols, (D.val (e_row (i₀, b₁)) j) ^ 2 =
          (Ak.cols : ℝ) * (deltaStepVal (k + 2)) ^ 2 := by
      intro i₀ b₁
      have hsum_col :
          ∑ j : Fin D.cols, (D.val (e_row (i₀, b₁)) j) ^ 2 =
          ∑ j₀ : Fin Ak.cols, ∑ b₂ : Fin 2, (D.val (e_row (i₀, b₁)) (e_col (j₀, b₂))) ^ 2 := by
        refine Eq.trans ?_ (Finset.sum_product
          (s := (Finset.univ : Finset (Fin Ak.cols)))
          (t := (Finset.univ : Finset (Fin 2)))
          (f := fun q : Fin Ak.cols × Fin 2 ↦ (D.val (e_row (i₀, b₁)) (e_col q)) ^ 2))
        rw [Finset.univ_product_univ]
        refine Finset.sum_bij (fun j _ ↦ e_col.symm j) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ e_col.symm.injective h)
          (fun q _ ↦ ⟨e_col q, Finset.mem_univ _, e_col.symm_apply_apply q⟩) fun j _ ↦ ?_
        simp [e_col.apply_symm_apply]
      have hcol_term : ∀ (j₀ : Fin Ak.cols),
          ∑ b₂ : Fin 2,
            (D.val (e_row (i₀, b₁)) (e_col (j₀, b₂))) ^ 2 =
            (deltaStepVal (k + 2)) ^ 2 := by
        intro j₀
        have hent : ∀ (b₂ : Fin 2),
            D.val (e_row (i₀, b₁)) (e_col (j₀, b₂)) =
              if b₁ = b₂ then 0 else -deltaStepVal (k + 2) := by
          intro b₂
          have hi_eq : e_row (i₀, b₁) =
              ⟨i₀.1 * 2 + b₁.1, by rw [hD_rows]; omega⟩ := by
            ext; simp [e_row]; ring
          have hj_eq : e_col (j₀, b₂) =
              ⟨j₀.1 * 2 + b₂.1, by rw [hD_cols]; omega⟩ := by
            ext; simp [e_col]; ring
          rw [hi_eq, hj_eq]
          exact cauchySeqMat_succ_leftSts_entry A₁ hA₁ k i₀ j₀ b₁ b₂ _ _
        simp_rw [hent]
        fin_cases b₁ <;> simp [Fin.sum_univ_two]
      calc
        ∑ j : Fin D.cols, (D.val (e_row (i₀, b₁)) j) ^ 2 =
            ∑ j₀ : Fin Ak.cols, ∑ b₂ : Fin 2, (D.val (e_row (i₀, b₁)) (e_col (j₀, b₂))) ^ 2 :=
          hsum_col
        _ = ∑ _j₀ : Fin Ak.cols, (deltaStepVal (k + 2)) ^ 2 :=
          Finset.sum_congr rfl fun j₀ _ ↦ hcol_term j₀
        _ = (Ak.cols : ℝ) * (deltaStepVal (k + 2)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      ∑ i : Fin D.rows, ∑ j : Fin D.cols, (D.val i j) ^ 2 =
          ∑ i₀ : Fin Ak.rows, ∑ b₁ : Fin 2, ∑ j : Fin D.cols, (D.val (e_row (i₀, b₁)) j) ^ 2 :=
        hsum_row
      _ = ∑ _i₀ : Fin Ak.rows, ∑ _b₁ : Fin 2, (Ak.cols : ℝ) * (deltaStepVal (k + 2)) ^ 2 :=
        Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ hinner i₀ b₁
      _ = (Ak.rows : ℝ) * (Ak.cols : ℝ) * (2 * (deltaStepVal (k + 2)) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  rw [hfrob]
  have hrows_cast : (Ak.rows : ℝ) = (2 : ℝ) ^ k * (A₁.rows : ℝ) := by
    dsimp [Ak]; rw [cauchySeqMat_rows]; push_cast; ring
  have hcols_cast : (Ak.cols : ℝ) = (2 : ℝ) ^ k * (A₁.cols : ℝ) := by
    dsimp [Ak]; rw [cauchySeqMat_cols]; push_cast; ring
  rw [hrows_cast, hcols_cast]
  have hrad : (2 : ℝ) ^ k * (A₁.rows : ℝ) * ((2 : ℝ) ^ k * (A₁.cols : ℝ)) *
      (2 * (deltaStepVal (k + 2)) ^ 2) =
      (2 * (A₁.rows : ℝ) * (A₁.cols : ℝ)) * ((2 : ℝ) ^ k * deltaStepVal (k + 2)) ^ 2 := by
    ring
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by
    exact mul_nonneg (pow_nonneg zero_le_two k) (le_of_lt (deltaStepVal_pos (k + 2) (by omega))))]
  ring

section NormComparisonAndCauchy

/-- Local additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instAddCommGroupQuotientSigmaCauchy {μ : ℚ} [Fact (0 < μ)] :
    AddCommGroup (QuotientSigma μ) :=
  QuotientSigma.addCommGroupOfPos Fact.out

/-- Local `ℝ`-module instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instModuleRealQuotientSigmaCauchy {μ : ℚ} [Fact (0 < μ)] :
    Module ℝ (QuotientSigma μ) :=
  QuotientSigma.moduleOfPos Fact.out

/-- Local normed additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instNormedAddCommGroupQuotientSigmaCauchy {μ : ℚ} [Fact (0 < μ)] :
    NormedAddCommGroup (QuotientSigma μ) :=
  QuotientSigma.normedAddCommGroupOfPos

/-- Local inner product space instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instInnerProductSpaceQuotientSigmaCauchy {μ : ℚ} [Fact (0 < μ)] :
    @InnerProductSpace ℝ (QuotientSigma μ) _
      QuotientSigma.normedAddCommGroupOfPos.toSeminormedAddCommGroup :=
  QuotientSigma.innerProductSpaceOfPos

/-- The row-normalized distance `‖x - y‖` is bounded above by the paper's unnormalized
distance `paperDist x y`, because dividing by `lcm(D.rows, D.rows) ≥ 1` only decreases the
Frobenius norm. -/
theorem norm_sub_le_paperDist {μ : ℚ} [Fact (0 < μ)] (x y : QuotientSigma μ) :
    ‖x - y‖ ≤ paperDist x y := by
  let z := QuotientSigma.sts x y
  let D := z.irreducibleRep
  have hz_eq : z = QuotientSigma.mk D := by
    dsimp [D]
    refine Quotient.inductionOn z fun B ↦ ?_
    change QuotientSigma.mk B = QuotientSigma.mk (QuotientSigma.mk B).irreducibleRep
    rw [QuotientSigma.irreducibleRep_mk]
    exact Quotient.sound B.irreducibleRep_toPosMatrix.1
  have hnorm_eq : ‖x - y‖ = Real.sqrt (normInner z z) := rfl
  rw [hnorm_eq, paperDist_eq_sqrt_paperInner]
  refine Real.sqrt_le_sqrt ?_
  change normInner z z ≤ paperInner z z
  have hinner_D : paperInner z z =
      frobOnCommonMultiple D D (Nat.lcm D.rows D.rows) (Nat.lcm_pos D.rows_pos D.rows_pos)
        (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) := rfl
  rw [hinner_D]
  have hnorm_D : normInner z z =
      frobOnCommonMultiple D D (Nat.lcm D.rows D.rows) (Nat.lcm_pos D.rows_pos D.rows_pos)
        (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) / (Nat.lcm D.rows D.rows : ℝ) := by
    conv_lhs => rw [hz_eq]
    exact ratioNormInner_eq_div D D (Nat.lcm_pos D.rows_pos D.rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  rw [hnorm_D]
  refine div_le_self ?_ ?_
  · exact frobOnCommonMultiple_self_nonneg D (Nat.lcm D.rows D.rows)
      (Nat.lcm_pos D.rows_pos D.rows_pos) (Nat.dvd_lcm_left _ _)
  · have hlcm_ge : 1 ≤ Nat.lcm D.rows D.rows := Nat.lcm_pos D.rows_pos D.rows_pos
    exact_mod_cast hlcm_ge

/-- Exponential-quadratic step bound via the three-term Taylor lower bound
`2^{k+1} ≥ 1 + (k + 1) ln 2 + ((k + 1) ln 2)^2 / 2` (`basis.tex` line 819):
`paperDist ⟨A_{k+1}⟩ ⟨A_{k+2}⟩ ≤ √(2 p q) · exp(-(ln 2)^2 / 2)^k`. -/
theorem paperDist_cauchySeqElem_succ_le {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (k : ℕ) :
    paperDist (cauchySeqElem A₁ k) (cauchySeqElem A₁ (k + 1)) ≤
      Real.sqrt (2 * (A₁.rows : ℝ) * (A₁.cols : ℝ)) *
        (Real.exp (-((Real.log 2) ^ 2 / 2))) ^ k := by
  rw [paperDist_cauchySeqElem_succ A₁ hA₁ k, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [deltaStepVal_eq_exp (k + 2) (by omega)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set x : ℝ := (k + 1 : ℝ) * Real.log 2
  have hx_nonneg : 0 ≤ x := by positivity
  have htaylor : ∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx_nonneg 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htaylor
  norm_num [Nat.factorial] at htaylor
  have hexp_x : Real.exp x = (2 : ℝ) ^ (k + 1) := by
    have hx_comm : x = Real.log 2 * ((k + 1 : ℕ) : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hx_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
  have hquad_ge : (Real.log 2) ^ 2 / 2 * (k : ℝ) ≤ x ^ 2 / 2 := by
    have hk_le : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
    have hsq : x ^ 2 / 2 = (Real.log 2) ^ 2 / 2 * (k + 1 : ℝ) ^ 2 := by dsimp [x]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hk_le (by positivity)
  have hpow_le : 1 + x + (Real.log 2) ^ 2 / 2 * (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    linarith [htaylor, hexp_x, hquad_ge]
  have hexp_neg : Real.exp (-((2 : ℝ) ^ (k + 1))) ≤
      Real.exp (-(1 + x + (Real.log 2) ^ 2 / 2 * (k : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg hpow_le)
  have hsplit : Real.exp (-(1 + x + (Real.log 2) ^ 2 / 2 * (k : ℝ))) =
      Real.exp (-1) * Real.exp (-x) * (Real.exp (-((Real.log 2) ^ 2 / 2))) ^ k := by
    rw [← Real.exp_nat_mul]
    have harg : -(1 + x + (Real.log 2) ^ 2 / 2 * (k : ℝ)) =
        -1 + -x + (k : ℝ) * -((Real.log 2) ^ 2 / 2) := by ring
    rw [harg, Real.exp_add, Real.exp_add]
  have h2k_exp : (2 : ℝ) ^ k * Real.exp (-x) = 1 / 2 := by
    have h2k : (2 : ℝ) ^ k = Real.exp (Real.log 2 * (k : ℝ)) := by
      rw [Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
    rw [h2k, ← Real.exp_add]
    have harg : Real.log 2 * (k : ℝ) + -x = -Real.log 2 := by dsimp [x]; ring
    rw [harg, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  calc
    (2 : ℝ) ^ k * Real.exp (-((2 : ℝ) ^ (k + 1))) ≤
        (2 : ℝ) ^ k * Real.exp (-(1 + x + (Real.log 2) ^ 2 / 2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp_neg (pow_nonneg zero_le_two k)
    _ = Real.exp (-1) * ((2 : ℝ) ^ k * Real.exp (-x)) *
          (Real.exp (-((Real.log 2) ^ 2 / 2))) ^ k := by
      rw [hsplit]; ring
    _ = Real.exp (-1) * (1 / 2) * (Real.exp (-((Real.log 2) ^ 2 / 2))) ^ k := by
      rw [h2k_exp]
    _ ≤ 1 * (Real.exp (-((Real.log 2) ^ 2 / 2))) ^ k := by
      have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_nonneg _) k)
      linarith
    _ = (Real.exp (-((Real.log 2) ^ 2 / 2))) ^ k := one_mul _

/-- **Proposition 16 (Part 1, Cauchy property in `(Σ_μ, normInner)`)**:
For any `A_1 ∈ 𝓜_μ` with all entries nonzero, the sequence `⟨A_1⟩, ⟨A_2⟩, …` defined in
Equation (36) is a Cauchy sequence in the row-normalized inner product space
`(Σ_μ, normInner)`. -/
theorem cauchySeqElem_cauchySeq_norm {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) :
    CauchySeq (cauchySeqElem A₁) := by
  set r : ℝ := Real.exp (-((Real.log 2) ^ 2 / 2))
  have hr_lt_one : r < 1 := by
    rw [Real.exp_lt_one_iff]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2
    linarith
  refine cauchySeq_of_le_geometric r (Real.sqrt (2 * (A₁.rows : ℝ) * (A₁.cols : ℝ))) hr_lt_one ?_
  intro k
  rw [dist_eq_norm]
  exact le_trans (norm_sub_le_paperDist _ _) (paperDist_cauchySeqElem_succ_le A₁ hA₁ k)

end NormComparisonAndCauchy

end ConvergenceAndNonConvergence

end Papers.arxiv_1608_01578
