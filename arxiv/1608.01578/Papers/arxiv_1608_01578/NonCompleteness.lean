/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1608_01578.CauchySequence

/-!
# Non-Convergence of the Cauchy Sequence in `Σ_μ`

This module completes the formalization of Proposition 16 of Kuize Zhang,
*"Basis for the linear space of matrices under equivalence"* (`arXiv:1608.01578v1`):

- **Counterexample (`errata_cauchySeqElem_not_paperDist_cauchy`)**: under Zhang's unnormalized
  distance (Equation (34), `paperDist`), Equation (36) is not a Cauchy sequence and in fact
  diverges to `+∞` (`paperDist ⟨A_1⟩ ⟨A_{d+2}⟩ ≥ √(p q) · 2^{d/2} · δ_2`), because `basis.tex`
  line 824 applies the invalid triangle inequality (`errata_paperDist_not_triangle`).
- **Non-convergence (`cauchySeqElem_not_tendsto_norm`, `cauchySeqElem_not_tendsto_paperDist`)**:
  for every target `⟨A_0⟩ ∈ Σ_μ` (covering all three cases i, ii, iii of `basis.tex`
  lines 841–871), the sequence `⟨A_1⟩, ⟨A_2⟩, …` stays uniformly separated from `⟨A_0⟩` in both
  the repaired row-normalized inner product space `(Σ_μ, normInner)` and `paperDist`.

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 3
(Proposition 16, lines 838–871).

## Formalization Notes

Under Zhang's unnormalized metric (Equation (34), `paperDist`), Equation (36)
diverges to `+∞` rather than being Cauchy (`errata_cauchySeqElem_not_paperDist_cauchy`), because
line 824 applies the invalid triangle inequality (`errata_paperDist_not_triangle`).
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open scoped BigOperators

section FrobeniusLowerBounds

private lemma sum_sq_ge_of_inj {M N : ℕ} {ι : Type*} [Fintype ι]
    (f : Fin M → Fin N → ℝ) (g : ι → Fin M × Fin N) (hg : Function.Injective g) :
    ∑ u : ι, (f (g u).1 (g u).2) ^ 2 ≤ ∑ i : Fin M, ∑ j : Fin N, (f i j) ^ 2 := by
  classical
  rw [← Fintype.sum_prod_type']
  have hle : ∑ p ∈ Finset.univ.image g, (f p.1 p.2) ^ 2 ≤
      ∑ p : Fin M × Fin N, (f p.1 p.2) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rwa [Finset.sum_image (fun a _ b _ h ↦ hg h)] at hle

/-- Generic lower bound on `frobOnCommonMultiple (A.leftSts B) (A.leftSts B) D.rows`:
if an injective family `g : ι → Fin (A.leftSts B).rows × Fin (A.leftSts B).cols` has every entry
of `A.leftSts B` bounded below in absolute value by `c`, then
`card ι * c^2 ≤ frobOnCommonMultiple (A.leftSts B) (A.leftSts B) (A.leftSts B).rows`. -/
private theorem frob_leftSts_ge_of_inj {μ : ℚ} (A B : RatioMatrix μ)
    {ι : Type*} [Fintype ι]
    (g : ι → Fin (A.leftSts B).rows × Fin (A.leftSts B).cols)
    (hg : Function.Injective g) (c : ℝ) (hc₀ : 0 ≤ c)
    (hc : ∀ u : ι, c ≤ |(A.leftSts B).val (g u).1 (g u).2|) :
    (Fintype.card ι : ℝ) * c ^ 2 ≤
      frobOnCommonMultiple (A.leftSts B) (A.leftSts B) (A.leftSts B).rows
        (A.leftSts B).rows_pos (dvd_refl _) (dvd_refl _) := by
  let D := A.leftSts B
  rw [frobOnCommonMultiple_self_rows D]
  calc
    (Fintype.card ι : ℝ) * c ^ 2 = ∑ _u : ι, c ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ u : ι, (D.val (g u).1 (g u).2) ^ 2 := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hsq : c ^ 2 ≤ |(D.val (g u).1 (g u).2)| ^ 2 := by
        nlinarith [hc₀, hc u, abs_nonneg (D.val (g u).1 (g u).2)]
      rwa [sq_abs] at hsq
    _ ≤ ∑ i : Fin D.rows, ∑ j : Fin D.cols, (D.val i j) ^ 2 :=
      sum_sq_ge_of_inj (fun i j ↦ D.val i j) g hg

end FrobeniusLowerBounds

section ErratumPaperDistDivergence

/-- Auxiliary entry value of `cauchySeqMat A₁ (d + 1)` at offset `(u, u + 2^d)` inside each
`(2^{d+1}) × (2^{d+1})` block: this entry was created at step `k = 0` (`A_2 = δ_2(A_1 ⊗ I_2)`)
and propagated diagonally through all subsequent steps, so it equals `deltaStepVal 2`. -/
private theorem cauchySeqMat_half_shift_entry {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (d : ℕ)
    (i₀ : Fin A₁.rows) (j₀ : Fin A₁.cols) (u : Fin (2 ^ d))
    (hi : i₀.1 * 2 ^ (d + 1) + u.1 < (cauchySeqMat A₁ (d + 1)).rows)
    (hj : j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d) < (cauchySeqMat A₁ (d + 1)).cols) :
    (cauchySeqMat A₁ (d + 1)).val
      ⟨i₀.1 * 2 ^ (d + 1) + u.1, hi⟩ ⟨j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d), hj⟩ =
      deltaStepVal 2 := by
  have hcast : (cauchySeqMat A₁ (d + 1)).val
      ⟨i₀.1 * 2 ^ (d + 1) + u.1, hi⟩ ⟨j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d), hj⟩ =
      (cauchySeqMat A₁ (1 + d)).val
        ⟨(i₀.1 * 2 + 0) * 2 ^ d + u.1, by
          rw [cauchySeqMat_rows] at hi ⊢; ring_nf at hi ⊢; exact hi⟩
        ⟨(j₀.1 * 2 + 1) * 2 ^ d + u.1, by
          rw [cauchySeqMat_cols] at hj ⊢; ring_nf at hj ⊢; exact hj⟩ := by
    have hsub : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
        (a₁ : Fin (cauchySeqMat A₁ k₁).rows) (b₁ : Fin (cauchySeqMat A₁ k₁).cols)
        (a₂ : Fin (cauchySeqMat A₁ k₂).rows) (b₂ : Fin (cauchySeqMat A₁ k₂).cols),
        a₁.1 = a₂.1 → b₁.1 = b₂.1 →
        (cauchySeqMat A₁ k₁).val a₁ b₁ = (cauchySeqMat A₁ k₂).val a₂ b₂ := by
      intro k₁ k₂ hk a₁ b₁ a₂ b₂ ha hb; subst hk
      exact congr_arg₂ (cauchySeqMat A₁ k₁).val (Fin.ext ha) (Fin.ext hb)
    refine hsub (Nat.add_comm d 1) _ _ _ _ ?_ ?_
    · simp [pow_succ]; ring
    · simp [pow_succ]; ring
  have hm1_r : i₀.1 * 2 + 0 < (cauchySeqMat A₁ 1).rows := by
    rw [cauchySeqMat_rows]; omega
  have hm1_c : j₀.1 * 2 + 1 < (cauchySeqMat A₁ 1).cols := by
    rw [cauchySeqMat_cols]; omega
  have hi1 : (⟨i₀.1 * 2 + 0, hm1_r⟩ : Fin (cauchySeqMat A₁ 1).rows).1 * 2 ^ d + u.1 <
      (cauchySeqMat A₁ (1 + d)).rows := by
    change (i₀.1 * 2 + 0) * 2 ^ d + u.1 < (cauchySeqMat A₁ (1 + d)).rows
    rw [cauchySeqMat_rows] at hi ⊢
    have h1 : (i₀.1 * 2 + 0) * 2 ^ d + u.1 = i₀.1 * 2 ^ (d + 1) + u.1 := by
      simp [pow_succ]; ring
    rw [h1, Nat.add_comm 1 d]
    exact hi
  have hj1 : (⟨j₀.1 * 2 + 1, hm1_c⟩ : Fin (cauchySeqMat A₁ 1).cols).1 * 2 ^ d + u.1 <
      (cauchySeqMat A₁ (1 + d)).cols := by
    change (j₀.1 * 2 + 1) * 2 ^ d + u.1 < (cauchySeqMat A₁ (1 + d)).cols
    rw [cauchySeqMat_cols] at hj ⊢
    have h1 : (j₀.1 * 2 + 1) * 2 ^ d + u.1 = j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d) := by
      simp [pow_succ]; ring
    rw [h1, Nat.add_comm 1 d]
    exact hj
  rw [hcast, cauchySeqMat_diag_copy A₁ hA₁ 1 d
    ⟨i₀.1 * 2 + 0, hm1_r⟩ ⟨j₀.1 * 2 + 1, hm1_c⟩ u hi1 hj1]
  have hsucc := cauchySeqMat_succ_entry A₁ hA₁ 0 i₀ j₀ ⟨0, zero_lt_two⟩ ⟨1, one_lt_two⟩ hm1_r hm1_c
  simp only [Fin.ext_iff, zero_ne_one, ↓reduceIte] at hsucc
  exact hsucc

/-- Explicit counterexample showing that under Zhang's unnormalized metric (Equation (34),
`paperDist`), the sequence in Equation (36) is **not** a Cauchy sequence and in fact
diverges to `+∞`: for every `d : ℕ`,
`paperDist ⟨A_1⟩ ⟨A_{d+2}⟩ ≥ √(p · q) · 2^{d/2} · δ_2`.
The proof in `basis.tex` (line 824) invokes the invalid triangle inequality
(`errata_paperDist_not_triangle`). -/
theorem errata_cauchySeqElem_not_paperDist_cauchy {μ : ℚ} (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) :
    ∀ M : ℝ, ∃ n : ℕ, M < paperDist (cauchySeqElem A₁ 0) (cauchySeqElem A₁ n) := by
  have hlower : ∀ d : ℕ,
      Real.sqrt ((A₁.rows : ℝ) * (A₁.cols : ℝ)) * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) *
        deltaStepVal 2 ≤
        paperDist (cauchySeqElem A₁ 0) (cauchySeqElem A₁ (d + 1)) := by
    intro d
    let Ad1 := cauchySeqMat A₁ (d + 1)
    let D := A₁.leftSts Ad1
    have hAd1_rows : Ad1.rows = A₁.rows * 2 ^ (d + 1) := by
      dsimp [Ad1]; rw [cauchySeqMat_rows, mul_comm]
    have hAd1_cols : Ad1.cols = A₁.cols * 2 ^ (d + 1) := by
      dsimp [Ad1]; rw [cauchySeqMat_cols, mul_comm]
    have hD_rows : D.rows = A₁.rows * 2 ^ (d + 1) :=
      (Nat.lcm_eq_right ⟨2 ^ (d + 1), hAd1_rows⟩).trans hAd1_rows
    have hD_cols : D.cols = A₁.cols * 2 ^ (d + 1) := by
      have hdvd : A₁.rows ∣ Ad1.rows := ⟨2 ^ (d + 1), hAd1_rows⟩
      rw [RatioMatrix.leftSts_cols, Nat.lcm_eq_right hdvd, hAd1_rows,
        Nat.mul_div_cancel_left _ A₁.rows_pos]
    let z := QuotientSigma.sts (cauchySeqElem A₁ 0) (cauchySeqElem A₁ (d + 1))
    let Dirr := z.irreducibleRep
    obtain ⟨s, hs_pos, hs_eq⟩ := eq_kronOne_of_leftIdEquiv_irreducible
      D.irreducibleRep_toPosMatrix.2 (leftIdEquiv_symm D.irreducibleRep_toPosMatrix.1)
    have hDirr_rows : D.rows = Dirr.rows * s := congr_arg PosMatrix.rows hs_eq
    have heq_kron : D = Dirr.kronOne hs_pos := RatioMatrix.toPosMatrix_injective hs_eq
    have h2d1_pos : 0 < 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
    have hs_eq_one : s = 1 := by
      by_contra hs_ne
      have hs_ge2 : 2 ≤ s := by omega
      have h1_lt_Dcols : 1 < D.cols := by
        rw [hD_cols]
        have h1 : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
        have h2 : 1 * 2 ≤ 1 * 2 ^ (d + 1) := by simpa using h1
        have h3 : 1 * 2 ^ (d + 1) ≤ A₁.cols * 2 ^ (d + 1) :=
          Nat.mul_le_mul_right _ A₁.cols_pos
        omega
      have h0_lt_Ad1 : 0 * 2 + 0 < (cauchySeqMat A₁ (d + 1)).rows := by
        rw [cauchySeqMat_rows]; exact Nat.mul_pos h2d1_pos A₁.rows_pos
      have h1_lt_Ad1 : 0 * 2 + 1 < (cauchySeqMat A₁ (d + 1)).cols := by
        rw [cauchySeqMat_cols]
        have h1 : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
        have h2 : 1 * 2 ≤ 2 ^ (d + 1) * 1 := by simpa [mul_comm] using h1
        have h3 : 2 ^ (d + 1) * 1 ≤ 2 ^ (d + 1) * A₁.cols :=
          Nat.mul_le_mul_left _ A₁.cols_pos
        omega
      have hD_ne : D.val ⟨0, D.rows_pos⟩ ⟨1, h1_lt_Dcols⟩ ≠ 0 := by
        have hlcm : Nat.lcm A₁.rows Ad1.rows = Ad1.rows :=
          Nat.lcm_eq_right ⟨2 ^ (d + 1), hAd1_rows⟩
        have hsA : Nat.lcm A₁.rows Ad1.rows / A₁.rows = 2 ^ (d + 1) := by
          rw [hlcm, hAd1_rows, Nat.mul_div_cancel_left _ A₁.rows_pos]
        have hsB : Nat.lcm A₁.rows Ad1.rows / Ad1.rows = 1 := by
          rw [hlcm, Nat.div_self Ad1.rows_pos]
        have h1_lt_2d1 : 1 < 2 ^ (d + 1) := by
          have : 2 ^ 0 < 2 ^ (d + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
          simp only [pow_zero] at this
          exact this
        have hiA : (0 : ℕ) / (Nat.lcm A₁.rows Ad1.rows / A₁.rows) < A₁.rows := by
          rw [hsA, Nat.zero_div]; exact A₁.rows_pos
        have hjA : (1 : ℕ) / (Nat.lcm A₁.rows Ad1.rows / A₁.rows) < A₁.cols := by
          rw [hsA, Nat.div_eq_of_lt h1_lt_2d1]; exact A₁.cols_pos
        have hiB : (0 : ℕ) / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) < Ad1.rows := by
          rw [hsB, Nat.div_one]; exact Ad1.rows_pos
        have hjB : (1 : ℕ) / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) < Ad1.cols := by
          rw [hsB, Nat.div_one]; exact h1_lt_Ad1
        rw [leftSts_entry A₁ Ad1 _ _ hiA hjA hiB hjB]
        have hmodA : ¬ ((0 : ℕ) % (Nat.lcm A₁.rows Ad1.rows / A₁.rows) =
            (1 : ℕ) % (Nat.lcm A₁.rows Ad1.rows / A₁.rows)) := by
          rw [hsA, Nat.zero_mod, Nat.mod_eq_of_lt h1_lt_2d1]; omega
        have hmodB : (0 : ℕ) % (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) =
            (1 : ℕ) % (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) := by
          simp only [hsB, Nat.mod_one]
        simp only [hmodA, hmodB, ↓reduceIte, mul_zero, zero_sub, mul_one, neg_ne_zero]
        have hdivB1 : (⟨(0 : ℕ) / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows), hiB⟩ : Fin Ad1.rows) =
            ⟨0 * 2 + 0, h0_lt_Ad1⟩ := by
          ext; simp [hsB]
        have hdivB2 : (⟨(1 : ℕ) / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows), hjB⟩ : Fin Ad1.cols) =
            ⟨0 * 2 + 1, h1_lt_Ad1⟩ := by
          ext; simp [hsB]
        have hsucc := cauchySeqMat_succ_entry A₁ hA₁ d
          ⟨0, (cauchySeqMat A₁ d).rows_pos⟩ ⟨0, (cauchySeqMat A₁ d).cols_pos⟩
          ⟨0, zero_lt_two⟩ ⟨1, one_lt_two⟩ h0_lt_Ad1 h1_lt_Ad1
        simp only [Fin.ext_iff, zero_ne_one, ↓reduceIte] at hsucc
        rw [hdivB1, hdivB2, hsucc]
        exact ne_of_gt (deltaStepVal_pos (d + 2) (by omega))
      have hD_zero : D.val ⟨0, D.rows_pos⟩ ⟨1, h1_lt_Dcols⟩ = 0 := by
        have hkron_val : (Dirr.kronOne hs_pos).val
            (Fin.cast hDirr_rows ⟨0, D.rows_pos⟩)
            (Fin.cast (by
              have hmul : D.rows * Dirr.cols = Dirr.rows * D.cols := D.mul_cols_eq_rows_mul Dirr
              rw [hDirr_rows] at hmul
              exact Nat.eq_of_mul_eq_mul_left Dirr.rows_pos (by
                calc Dirr.rows * D.cols = Dirr.rows * s * Dirr.cols := hmul.symm
                  _ = Dirr.rows * (Dirr.cols * s) := by ring)) ⟨1, h1_lt_Dcols⟩) =
            Dirr.val ⟨0, Dirr.rows_pos⟩ ⟨0, Dirr.cols_pos⟩ * (1 : Matrix (Fin s) (Fin s) ℝ)
              ⟨0 % s, Nat.mod_lt 0 hs_pos⟩ ⟨1 % s, Nat.mod_lt 1 hs_pos⟩ := by
          erw [RatioMatrix.kronOne_val, PaperLib.Matrix.kroneckerReindex_apply]
          dsimp only [Fin.divNat, Fin.modNat, Fin.cast]
          simp only [Nat.zero_div, Nat.div_eq_of_lt hs_ge2]
          rfl
        have h01 : (⟨0 % s, Nat.mod_lt 0 hs_pos⟩ : Fin s) ≠ ⟨1 % s, Nat.mod_lt 1 hs_pos⟩ := by
          intro h
          have h1 := congr_arg Fin.val h
          simp only [Nat.zero_mod, Nat.mod_eq_of_lt hs_ge2] at h1
          omega
        rw [Matrix.one_apply_ne h01, mul_zero] at hkron_val
        have hval_congr : ∀ (X Y : RatioMatrix μ) (h : X = Y)
            (i : Fin X.rows) (j : Fin X.cols),
            X.val i j = Y.val (Fin.cast (congr_arg RatioMatrix.rows h) i)
              (Fin.cast (congr_arg RatioMatrix.cols h) j) := by
          rintro X Y rfl i j; rfl
        exact (hval_congr D (Dirr.kronOne hs_pos) heq_kron _ _).trans hkron_val
      exact hD_ne hD_zero
    have hD_eq_Dirr : D = Dirr := by
      refine RatioMatrix.toPosMatrix_injective (hs_eq.trans ?_)
      subst hs_eq_one
      exact PosMatrix.kronOne_one _
    have hpaper_eq :
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) =
          paperInner z z := by
      have hinner_D : paperInner z z =
          frobOnCommonMultiple Dirr Dirr (Nat.lcm Dirr.rows Dirr.rows)
            (Nat.lcm_pos Dirr.rows_pos Dirr.rows_pos)
            (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) := rfl
      rw [hinner_D]
      have hcongr_Dirr := frobOnCommonMultiple_congr rfl rfl (Nat.lcm_self Dirr.rows)
        (Nat.lcm_pos Dirr.rows_pos Dirr.rows_pos) Dirr.rows_pos
        (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) (dvd_refl Dirr.rows) (dvd_refl Dirr.rows)
      rw [hcongr_Dirr]
      exact frobOnCommonMultiple_congr hD_eq_Dirr hD_eq_Dirr
        (congr_arg RatioMatrix.rows hD_eq_Dirr)
        D.rows_pos Dirr.rows_pos (dvd_refl _) (dvd_refl _) (dvd_refl _) (dvd_refl _)
    let g : Fin A₁.rows × Fin A₁.cols × Fin (2 ^ d) → Fin D.rows × Fin D.cols :=
      fun ⟨i₀, j₀, u⟩ ↦
        (⟨i₀.1 * 2 ^ (d + 1) + u.1, by
            rw [hD_rows]
            have h1 : (i₀.1 + 1) * 2 ^ (d + 1) ≤ A₁.rows * 2 ^ (d + 1) :=
              Nat.mul_le_mul_right _ i₀.2
            have hu : u.1 < 2 ^ (d + 1) := lt_trans u.2 (Nat.pow_lt_pow_right one_lt_two (by omega))
            rw [Nat.add_mul, one_mul] at h1; omega⟩,
         ⟨j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d), by
            rw [hD_cols]
            have h1 : (j₀.1 + 1) * 2 ^ (d + 1) ≤ A₁.cols * 2 ^ (d + 1) :=
              Nat.mul_le_mul_right _ j₀.2
            have hu : u.1 + 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ]; omega
            rw [Nat.add_mul, one_mul] at h1; omega⟩)
    have hg_inj : Function.Injective g := by
      rintro ⟨i₁, j₁, u₁⟩ ⟨i₂, j₂, u₂⟩ h
      simp only [g, Prod.mk.injEq, Fin.ext_iff] at h
      rcases h with ⟨hr, hc⟩
      have hu1 : u₁.1 < 2 ^ (d + 1) := lt_trans u₁.2 (Nat.pow_lt_pow_right one_lt_two (by omega))
      have hu2 : u₂.1 < 2 ^ (d + 1) := lt_trans u₂.2 (Nat.pow_lt_pow_right one_lt_two (by omega))
      have hi_eq : i₁.1 = i₂.1 := by
        have hdiv := congr_arg (· / 2 ^ (d + 1)) hr
        simp only [mul_comm _ (2 ^ (d + 1)), Nat.mul_add_div h2d1_pos,
          Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, add_zero] at hdiv
        exact hdiv
      have hu_eq : u₁.1 = u₂.1 := by nlinarith
      have hj_eq : j₁.1 = j₂.1 := by nlinarith
      ext <;> assumption
    have hcard : Fintype.card (Fin A₁.rows × Fin A₁.cols × Fin (2 ^ d)) =
        A₁.rows * A₁.cols * 2 ^ d := by
      simp [mul_assoc]
    have hfrob_ge : (A₁.rows : ℝ) * (A₁.cols : ℝ) * (2 : ℝ) ^ d * (deltaStepVal 2) ^ 2 ≤
        paperInner z z := by
      rw [← hpaper_eq]
      have h1 := frob_leftSts_ge_of_inj A₁ Ad1 g hg_inj (deltaStepVal 2)
        (le_of_lt (deltaStepVal_pos 2 one_le_two)) ?_
      · rw [hcard] at h1; push_cast at h1; linarith
      · rintro ⟨i₀, j₀, u⟩
        have hlcm : Nat.lcm A₁.rows Ad1.rows = Ad1.rows :=
          Nat.lcm_eq_right ⟨2 ^ (d + 1), hAd1_rows⟩
        have hsA : Nat.lcm A₁.rows Ad1.rows / A₁.rows = 2 ^ (d + 1) := by
          rw [hlcm, hAd1_rows, Nat.mul_div_cancel_left _ A₁.rows_pos]
        have hsB : Nat.lcm A₁.rows Ad1.rows / Ad1.rows = 1 := by
          rw [hlcm, Nat.div_self Ad1.rows_pos]
        have hu1 : u.1 < 2 ^ (d + 1) :=
          lt_trans u.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self d))
        have hu2 : u.1 + 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hiA : (g ⟨i₀, j₀, u⟩).1.1 / (Nat.lcm A₁.rows Ad1.rows / A₁.rows) < A₁.rows := by
          change (i₀.1 * 2 ^ (d + 1) + u.1) / (Nat.lcm A₁.rows Ad1.rows / A₁.rows) < A₁.rows
          rw [hsA, mul_comm i₀.1 _, Nat.mul_add_div h2d1_pos, Nat.div_eq_of_lt hu1, add_zero]
          exact i₀.2
        have hjA : (g ⟨i₀, j₀, u⟩).2.1 / (Nat.lcm A₁.rows Ad1.rows / A₁.rows) < A₁.cols := by
          change (j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d)) /
            (Nat.lcm A₁.rows Ad1.rows / A₁.rows) < A₁.cols
          rw [hsA, mul_comm j₀.1 _, Nat.mul_add_div h2d1_pos, Nat.div_eq_of_lt hu2, add_zero]
          exact j₀.2
        have hiB : (g ⟨i₀, j₀, u⟩).1.1 / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) < Ad1.rows := by
          rw [hsB, Nat.div_one, ← hlcm]; exact (g ⟨i₀, j₀, u⟩).1.2
        have hjB : (g ⟨i₀, j₀, u⟩).2.1 / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) < Ad1.cols := by
          rw [hsB, Nat.div_one, hAd1_cols, ← hD_cols]; exact (g ⟨i₀, j₀, u⟩).2.2
        rw [leftSts_entry A₁ Ad1 _ _ hiA hjA hiB hjB]
        have hmodA : ¬ ((g ⟨i₀, j₀, u⟩).1.1 % (Nat.lcm A₁.rows Ad1.rows / A₁.rows) =
            (g ⟨i₀, j₀, u⟩).2.1 % (Nat.lcm A₁.rows Ad1.rows / A₁.rows)) := by
          change ¬ ((i₀.1 * 2 ^ (d + 1) + u.1) % (Nat.lcm A₁.rows Ad1.rows / A₁.rows) =
            (j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d)) % (Nat.lcm A₁.rows Ad1.rows / A₁.rows))
          rw [hsA, mul_comm i₀.1 _, mul_comm j₀.1 _, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2]
          have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
          omega
        have hmodB : (g ⟨i₀, j₀, u⟩).1.1 % (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) =
            (g ⟨i₀, j₀, u⟩).2.1 % (Nat.lcm A₁.rows Ad1.rows / Ad1.rows) := by
          simp only [hsB, Nat.mod_one]
        simp only [hmodA, hmodB, eq_self, ↓reduceIte, mul_zero, zero_sub, mul_one, abs_neg]
        have hiB_diag : i₀.1 * 2 ^ (d + 1) + u.1 < (cauchySeqMat A₁ (d + 1)).rows := by
          have hr : (cauchySeqMat A₁ (d + 1)).rows = D.rows := by
            rw [cauchySeqMat_rows, mul_comm, ← hD_rows]
          rw [hr]; exact (g ⟨i₀, j₀, u⟩).1.2
        have hjB_diag : j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d) < (cauchySeqMat A₁ (d + 1)).cols := by
          have hc : (cauchySeqMat A₁ (d + 1)).cols = D.cols := by
            rw [cauchySeqMat_cols, mul_comm, ← hD_cols]
          rw [hc]; exact (g ⟨i₀, j₀, u⟩).2.2
        have hdivB1 : (⟨(g ⟨i₀, j₀, u⟩).1.1 / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows),
            hiB⟩ : Fin Ad1.rows) = ⟨i₀.1 * 2 ^ (d + 1) + u.1, hiB_diag⟩ := by
          ext; change (i₀.1 * 2 ^ (d + 1) + u.1) / _ = _; rw [hsB, Nat.div_one]
        have hdivB2 : (⟨(g ⟨i₀, j₀, u⟩).2.1 / (Nat.lcm A₁.rows Ad1.rows / Ad1.rows),
            hjB⟩ : Fin Ad1.cols) = ⟨j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d), hjB_diag⟩ := by
          ext; change (j₀.1 * 2 ^ (d + 1) + (u.1 + 2 ^ d)) / _ = _; rw [hsB, Nat.div_one]
        rw [hdivB1, hdivB2, cauchySeqMat_half_shift_entry A₁ hA₁ d i₀ j₀ u hiB_diag hjB_diag,
          abs_of_pos (deltaStepVal_pos 2 (by omega))]
    rw [paperDist_eq_sqrt_paperInner]
    have hsqrt_le : Real.sqrt ((A₁.rows : ℝ) * (A₁.cols : ℝ) * (2 : ℝ) ^ d * (deltaStepVal 2) ^ 2) ≤
        Real.sqrt (paperInner z z) := Real.sqrt_le_sqrt hfrob_ge
    have hrad : (A₁.rows : ℝ) * (A₁.cols : ℝ) * (2 : ℝ) ^ d * (deltaStepVal 2) ^ 2 =
        ((A₁.rows : ℝ) * (A₁.cols : ℝ)) * (((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) * deltaStepVal 2) ^ 2 := by
      have hhalf : (((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      calc
        (A₁.rows : ℝ) * (A₁.cols : ℝ) * (2 : ℝ) ^ d * (deltaStepVal 2) ^ 2 =
            ((A₁.rows : ℝ) * (A₁.cols : ℝ)) * (((2 : ℝ) ^ d) * (deltaStepVal 2) ^ 2) := by ring
        _ = ((A₁.rows : ℝ) * (A₁.cols : ℝ)) *
              ((((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2)) ^ 2 * (deltaStepVal 2) ^ 2) := by
          rw [hhalf]
        _ = ((A₁.rows : ℝ) * (A₁.cols : ℝ)) *
              (((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) * deltaStepVal 2) ^ 2 := by ring
    rw [hrad, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (le_of_lt (deltaStepVal_pos 2 (by omega))))] at hsqrt_le
    linarith
  intro M
  have hc_pos : 0 < Real.sqrt ((A₁.rows : ℝ) * (A₁.cols : ℝ)) * deltaStepVal 2 :=
    mul_pos (Real.sqrt_pos.mpr (by have := A₁.rows_pos; have := A₁.cols_pos; positivity))
      (deltaStepVal_pos 2 (by omega))
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max M 0 / (Real.sqrt ((A₁.rows : ℝ) * (A₁.cols : ℝ)) * deltaStepVal 2))
  refine ⟨2 * k + 1, ?_⟩
  have h1 := hlower (2 * k)
  have hpow : ((2 : ℝ) ^ (2 * k)) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hmul : ((2 * k : ℕ) : ℝ) * ((1 : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  rw [hpow] at h1
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hM_lt : M < Real.sqrt ((A₁.rows : ℝ) * (A₁.cols : ℝ)) * (2 : ℝ) ^ k * deltaStepVal 2 := by
    have hdiv := (div_lt_iff₀ hc_pos).mp hk
    have hmax : M ≤ max M 0 := le_max_left M 0
    nlinarith [deltaStepVal_pos 2 (by omega),
      Real.sqrt_pos.mpr (show 0 < (A₁.rows : ℝ) * (A₁.cols : ℝ) by
        have := A₁.rows_pos; have := A₁.cols_pos; positivity)]
  linarith

end ErratumPaperDistDivergence

section NonConvergence

/-- Local additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instAddCommGroupQuotientSigmaNonConv {μ : ℚ} [Fact (0 < μ)] :
    AddCommGroup (QuotientSigma μ) :=
  QuotientSigma.addCommGroupOfPos Fact.out

/-- Local `ℝ`-module instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instModuleRealQuotientSigmaNonConv {μ : ℚ} [Fact (0 < μ)] :
    Module ℝ (QuotientSigma μ) :=
  QuotientSigma.moduleOfPos Fact.out

/-- Local normed additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instNormedAddCommGroupQuotientSigmaNonConv {μ : ℚ} [Fact (0 < μ)] :
    NormedAddCommGroup (QuotientSigma μ) :=
  QuotientSigma.normedAddCommGroupOfPos

/-- Local inner product space instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instInnerProductSpaceQuotientSigmaNonConv {μ : ℚ} [Fact (0 < μ)] :
    @InnerProductSpace ℝ (QuotientSigma μ) _
      QuotientSigma.normedAddCommGroupOfPos.toSeminormedAddCommGroup :=
  QuotientSigma.innerProductSpaceOfPos

/-- **Proposition 16 (Case i)**: if `x = ⟨A_{m+1}⟩` for some `m : ℕ`, then
for all `n ≥ m + 1`, `‖x - cauchySeqElem A₁ n‖ ≥ δ_{m+2} / √(2 · (cauchySeqMat A₁ m).rows) > 0`. -/
private theorem cauchySeqElem_norm_ge_case_one {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (m : ℕ) :
    ∃ ε > 0, ∀ n, m + 1 ≤ n → ε ≤ ‖cauchySeqElem A₁ m - cauchySeqElem A₁ n‖ := by
  let Am := cauchySeqMat A₁ m
  refine ⟨deltaStepVal (m + 2) / Real.sqrt (2 * (Am.rows : ℝ)),
    div_pos (deltaStepVal_pos (m + 2) (by omega))
      (Real.sqrt_pos.mpr (by have := Am.rows_pos; positivity)), ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let An := cauchySeqMat A₁ (m + 1 + d)
  let D := Am.leftSts An
  have hAn_rows : An.rows = Am.rows * 2 ^ (d + 1) := by
    dsimp [An, Am]; rw [cauchySeqMat_rows, cauchySeqMat_rows]
    have hpow : m + 1 + d = (d + 1) + m := by omega
    rw [hpow, pow_add]; ring
  have hAn_cols : An.cols = Am.cols * 2 ^ (d + 1) := by
    dsimp [An, Am]; rw [cauchySeqMat_cols, cauchySeqMat_cols]
    have hpow : m + 1 + d = (d + 1) + m := by omega
    rw [hpow, pow_add]; ring
  have hD_rows : D.rows = Am.rows * 2 ^ (d + 1) :=
    (Nat.lcm_eq_right ⟨2 ^ (d + 1), hAn_rows⟩).trans hAn_rows
  have hD_cols : D.cols = Am.cols * 2 ^ (d + 1) := by
    have hdvd : Am.rows ∣ An.rows := ⟨2 ^ (d + 1), hAn_rows⟩
    rw [RatioMatrix.leftSts_cols, Nat.lcm_eq_right hdvd, hAn_rows,
      Nat.mul_div_cancel_left _ Am.rows_pos]
  let g : Fin (2 ^ d) → Fin D.rows × Fin D.cols := fun w ↦
    (⟨w.1, by
        rw [hD_rows]
        have hw1 : w.1 < 2 ^ (d + 1) :=
          lt_trans w.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self d))
        exact lt_of_lt_of_le hw1 (Nat.le_mul_of_pos_left _ Am.rows_pos)⟩,
     ⟨2 ^ d + w.1, by
        rw [hD_cols]
        have hw2 : 2 ^ d + w.1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
        exact lt_of_lt_of_le hw2 (Nat.le_mul_of_pos_left _ Am.cols_pos)⟩)
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ h
    simp only [g, Prod.mk.injEq, Fin.ext_iff] at h
    ext; exact h.1
  have hfrob_ge : (2 : ℝ) ^ d * (deltaStepVal (m + 2)) ^ 2 ≤
      frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) := by
    have h1 := frob_leftSts_ge_of_inj Am An g hg_inj (deltaStepVal (m + 2))
      (le_of_lt (deltaStepVal_pos (m + 2) (by omega))) ?_
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1
    · intro w
      have hlcm : Nat.lcm Am.rows An.rows = An.rows :=
        Nat.lcm_eq_right ⟨2 ^ (d + 1), hAn_rows⟩
      have hsA : Nat.lcm Am.rows An.rows / Am.rows = 2 ^ (d + 1) := by
        rw [hlcm, hAn_rows, Nat.mul_div_cancel_left _ Am.rows_pos]
      have hsB : Nat.lcm Am.rows An.rows / An.rows = 1 := by
        rw [hlcm, Nat.div_self An.rows_pos]
      have hw1 : w.1 < 2 ^ (d + 1) :=
        lt_trans w.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self d))
      have hw2 : 2 ^ d + w.1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
      have hiA : (g w).1.1 / (Nat.lcm Am.rows An.rows / Am.rows) < Am.rows := by
        change w.1 / (Nat.lcm Am.rows An.rows / Am.rows) < Am.rows
        rw [hsA, Nat.div_eq_of_lt hw1]; exact Am.rows_pos
      have hjA : (g w).2.1 / (Nat.lcm Am.rows An.rows / Am.rows) < Am.cols := by
        change (2 ^ d + w.1) / (Nat.lcm Am.rows An.rows / Am.rows) < Am.cols
        rw [hsA, Nat.div_eq_of_lt hw2]; exact Am.cols_pos
      have hiB : (g w).1.1 / (Nat.lcm Am.rows An.rows / An.rows) < An.rows := by
        rw [hsB, Nat.div_one, ← hlcm]; exact (g w).1.2
      have hjB : (g w).2.1 / (Nat.lcm Am.rows An.rows / An.rows) < An.cols := by
        rw [hsB, Nat.div_one, hAn_cols, ← hD_cols]; exact (g w).2.2
      rw [leftSts_entry Am An _ _ hiA hjA hiB hjB]
      have hmodA : ¬ ((g w).1.1 % (Nat.lcm Am.rows An.rows / Am.rows) =
          (g w).2.1 % (Nat.lcm Am.rows An.rows / Am.rows)) := by
        change ¬ (w.1 % (Nat.lcm Am.rows An.rows / Am.rows) =
          (2 ^ d + w.1) % (Nat.lcm Am.rows An.rows / Am.rows))
        rw [hsA, Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2]
        have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
        omega
      have hmodB : (g w).1.1 % (Nat.lcm Am.rows An.rows / An.rows) =
          (g w).2.1 % (Nat.lcm Am.rows An.rows / An.rows) := by
        simp only [hsB, Nat.mod_one]
      simp only [hmodA, hmodB, eq_self, ↓reduceIte, mul_zero, zero_sub, mul_one, abs_neg]
      have hiB_diag : (0 * 2 + 0) * 2 ^ d + w.1 < An.rows := by
        rw [hAn_rows]; simp only [zero_mul, zero_add]
        exact lt_of_lt_of_le hw1 (Nat.le_mul_of_pos_left _ Am.rows_pos)
      have hjB_diag : (0 * 2 + 1) * 2 ^ d + w.1 < An.cols := by
        rw [hAn_cols]
        have h01 : (0 * 2 + 1) * 2 ^ d + w.1 = 2 ^ d + w.1 := by ring
        rw [h01]; exact lt_of_lt_of_le hw2 (Nat.le_mul_of_pos_left _ Am.cols_pos)
      have hdivB1 : (⟨(g w).1.1 / (Nat.lcm Am.rows An.rows / An.rows),
          hiB⟩ : Fin An.rows) = ⟨(0 * 2 + 0) * 2 ^ d + w.1, hiB_diag⟩ := by
        ext; dsimp [g]; rw [hsB, Nat.div_one]; ring
      have hdivB2 : (⟨(g w).2.1 / (Nat.lcm Am.rows An.rows / An.rows),
          hjB⟩ : Fin An.cols) = ⟨(0 * 2 + 1) * 2 ^ d + w.1, hjB_diag⟩ := by
        ext; dsimp [g]; rw [hsB, Nat.div_one]; ring
      have hm1_r : 0 * 2 + 0 < (cauchySeqMat A₁ (m + 1)).rows := by
        rw [cauchySeqMat_rows]; exact Nat.mul_pos (Nat.two_pow_pos _) A₁.rows_pos
      have hm1_c : 0 * 2 + 1 < (cauchySeqMat A₁ (m + 1)).cols := by
        rw [cauchySeqMat_cols, pow_succ]
        have h1 : 1 * 2 ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 (Nat.two_pow_pos m)
        have h2 : 1 * 2 ≤ 1 * 2 * A₁.cols := Nat.le_mul_of_pos_right _ A₁.cols_pos
        have h3 : 1 * 2 * A₁.cols ≤ 2 ^ m * 2 * A₁.cols := Nat.mul_le_mul_right _ h1
        omega
      rw [hdivB1, hdivB2, cauchySeqMat_diag_copy A₁ hA₁ (m + 1) d
        ⟨0 * 2 + 0, hm1_r⟩ ⟨0 * 2 + 1, hm1_c⟩ w hiB_diag hjB_diag]
      have hsucc := cauchySeqMat_succ_entry A₁ hA₁ m ⟨0, Am.rows_pos⟩ ⟨0, Am.cols_pos⟩
        ⟨0, zero_lt_two⟩ ⟨1, one_lt_two⟩ hm1_r hm1_c
      simp only [Fin.ext_iff, zero_ne_one, ↓reduceIte] at hsucc
      rw [hsucc, abs_of_pos (deltaStepVal_pos (m + 2) (by omega))]
  have hnorm_sq : (deltaStepVal (m + 2) / Real.sqrt (2 * (Am.rows : ℝ))) ^ 2 ≤
      normInner (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d))
        (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d)) := by
    have hnorm_D : normInner (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d))
        (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d)) =
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) / (D.rows : ℝ) := by
      change ratioNormInner D D = _
      exact ratioNormInner_eq_div D D D.rows_pos (dvd_refl _) (dvd_refl _)
    rw [hnorm_D]
    have hD_rows_r : (D.rows : ℝ) = (Am.rows : ℝ) * 2 * (2 : ℝ) ^ d := by
      rw [hD_rows, pow_succ]; push_cast; ring
    rw [hD_rows_r, div_pow, Real.sq_sqrt (by positivity)]
    have h1 : (2 : ℝ) ^ d * (deltaStepVal (m + 2)) ^ 2 / ((Am.rows : ℝ) * 2 * (2 : ℝ) ^ d) ≤
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) /
          ((Am.rows : ℝ) * 2 * (2 : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hfrob_ge (by positivity)
    have h2 : (deltaStepVal (m + 2)) ^ 2 / (2 * (Am.rows : ℝ)) =
        (2 : ℝ) ^ d * (deltaStepVal (m + 2)) ^ 2 / ((Am.rows : ℝ) * 2 * (2 : ℝ) ^ d) := by
      have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
      have hAm_ne : (Am.rows : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Am.rows_pos)
      field_simp [h2d_ne, hAm_ne]
    linarith
  have hnorm_eq : ‖cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d)‖ =
      Real.sqrt (normInner (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d))
        (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d))) := rfl
  rw [hnorm_eq]
  calc
    deltaStepVal (m + 2) / Real.sqrt (2 * (Am.rows : ℝ)) =
        Real.sqrt ((deltaStepVal (m + 2) / Real.sqrt (2 * (Am.rows : ℝ))) ^ 2) :=
      (Real.sqrt_sq (div_nonneg (le_of_lt (deltaStepVal_pos (m + 2) (by omega)))
        (Real.sqrt_nonneg _))).symm
    _ ≤ Real.sqrt (normInner (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d))
          (cauchySeqElem A₁ m - cauchySeqElem A₁ (m + 1 + d))) :=
      Real.sqrt_le_sqrt hnorm_sq

/-- **Proposition 16 (Case ii)**: if `x ≠ ⟨A_{m+1}⟩` and `x.irreducibleRep`
has the same row count as `A_{m+1}` for some `m : ℕ`, then for all `n ≥ m`,
`‖x - cauchySeqElem A₁ n‖ ≥ |a^0_{i'j'} - a^{m+1}_{i'j'}| / √(A_0.rows) > 0`. -/
private theorem cauchySeqElem_norm_ge_case_two {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (A₀ : RatioMatrix μ) (m : ℕ)
    (hne : QuotientSigma.mk A₀ ≠ cauchySeqElem A₁ m)
    (hrows_eq : A₀.rows = (cauchySeqMat A₁ m).rows) :
    ∃ ε > 0, ∀ n, m ≤ n → ε ≤ ‖QuotientSigma.mk A₀ - cauchySeqElem A₁ n‖ := by
  let Am := cauchySeqMat A₁ m
  have hcols_eq : A₀.cols = Am.cols := by
    have hmul : A₀.rows * Am.cols = Am.rows * A₀.cols := A₀.mul_cols_eq_rows_mul Am
    rw [hrows_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_left Am.rows_pos hmul.symm
  have hval_ne : ∃ (i₀ : Fin A₀.rows) (j₀ : Fin A₀.cols),
      A₀.val i₀ j₀ ≠ Am.val (Fin.cast hrows_eq i₀) (Fin.cast hcols_eq j₀) := by
    by_contra hall
    push Not at hall
    apply hne
    apply Quotient.sound
    have h_ext : ∀ (X Y : RatioMatrix μ) (hr : X.rows = Y.rows) (hc : X.cols = Y.cols),
        (∀ i j, X.val i j = Y.val (Fin.cast hr i) (Fin.cast hc j)) → X = Y := by
      intro X Y
      cases X with
      | mk r₁ c₁ hr₁ hc₁ hrat₁ v₁ =>
        cases Y with
        | mk r₂ c₂ hr₂ hc₂ hrat₂ v₂ =>
          intro hr hc hv
          dsimp at hr hc
          subst hr hc
          congr
          ext i j
          exact hv i j
    rw [h_ext A₀ Am hrows_eq hcols_eq hall]
  obtain ⟨i₀, j₀, hij_ne⟩ := hval_ne
  let δ₀ : ℝ := |A₀.val i₀ j₀ - Am.val (Fin.cast hrows_eq i₀) (Fin.cast hcols_eq j₀)|
  have hδ₀_pos : 0 < δ₀ := abs_pos.mpr (sub_ne_zero.mpr hij_ne)
  refine ⟨δ₀ / Real.sqrt (A₀.rows : ℝ),
    div_pos hδ₀_pos (Real.sqrt_pos.mpr (by exact_mod_cast A₀.rows_pos)), ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let An := cauchySeqMat A₁ (m + d)
  let D := A₀.leftSts An
  have hAn_rows : An.rows = A₀.rows * 2 ^ d := by
    dsimp [An, Am]; rw [cauchySeqMat_rows, hrows_eq, cauchySeqMat_rows, pow_add]; ring
  have hAn_cols : An.cols = A₀.cols * 2 ^ d := by
    dsimp [An, Am]; rw [cauchySeqMat_cols, hcols_eq, cauchySeqMat_cols, pow_add]; ring
  have hD_rows : D.rows = A₀.rows * 2 ^ d :=
    (Nat.lcm_eq_right ⟨2 ^ d, hAn_rows⟩).trans hAn_rows
  have hD_cols : D.cols = A₀.cols * 2 ^ d := by
    have hdvd : A₀.rows ∣ An.rows := ⟨2 ^ d, hAn_rows⟩
    rw [RatioMatrix.leftSts_cols, Nat.lcm_eq_right hdvd, hAn_rows,
      Nat.mul_div_cancel_left _ A₀.rows_pos]
  have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  let g : Fin (2 ^ d) → Fin D.rows × Fin D.cols := fun w ↦
    (⟨i₀.1 * 2 ^ d + w.1, by
        rw [hD_rows]
        have h1 : (i₀.1 + 1) * 2 ^ d ≤ A₀.rows * 2 ^ d := Nat.mul_le_mul_right _ i₀.2
        rw [Nat.add_mul, one_mul] at h1; omega⟩,
     ⟨j₀.1 * 2 ^ d + w.1, by
        rw [hD_cols]
        have h1 : (j₀.1 + 1) * 2 ^ d ≤ A₀.cols * 2 ^ d := Nat.mul_le_mul_right _ j₀.2
        rw [Nat.add_mul, one_mul] at h1; omega⟩)
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ h
    simp only [g, Prod.mk.injEq, Fin.ext_iff] at h
    ext; nlinarith
  have hfrob_ge : (2 : ℝ) ^ d * δ₀ ^ 2 ≤
      frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) := by
    have h1 := frob_leftSts_ge_of_inj A₀ An g hg_inj δ₀ (le_of_lt hδ₀_pos) ?_
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1
    · intro w
      have hlcm : Nat.lcm A₀.rows An.rows = An.rows :=
        Nat.lcm_eq_right ⟨2 ^ d, hAn_rows⟩
      have hsA : Nat.lcm A₀.rows An.rows / A₀.rows = 2 ^ d := by
        rw [hlcm, hAn_rows, Nat.mul_div_cancel_left _ A₀.rows_pos]
      have hsB : Nat.lcm A₀.rows An.rows / An.rows = 1 := by
        rw [hlcm, Nat.div_self An.rows_pos]
      have hiA : (g w).1.1 / (Nat.lcm A₀.rows An.rows / A₀.rows) < A₀.rows := by
        change (i₀.1 * 2 ^ d + w.1) / (Nat.lcm A₀.rows An.rows / A₀.rows) < A₀.rows
        rw [hsA, mul_comm i₀.1 _, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt w.2, add_zero]
        exact i₀.2
      have hjA : (g w).2.1 / (Nat.lcm A₀.rows An.rows / A₀.rows) < A₀.cols := by
        change (j₀.1 * 2 ^ d + w.1) / (Nat.lcm A₀.rows An.rows / A₀.rows) < A₀.cols
        rw [hsA, mul_comm j₀.1 _, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt w.2, add_zero]
        exact j₀.2
      have hiB : (g w).1.1 / (Nat.lcm A₀.rows An.rows / An.rows) < An.rows := by
        rw [hsB, Nat.div_one, ← hlcm]; exact (g w).1.2
      have hjB : (g w).2.1 / (Nat.lcm A₀.rows An.rows / An.rows) < An.cols := by
        rw [hsB, Nat.div_one, hAn_cols, ← hD_cols]; exact (g w).2.2
      rw [leftSts_entry A₀ An _ _ hiA hjA hiB hjB]
      have hmodA : (g w).1.1 % (Nat.lcm A₀.rows An.rows / A₀.rows) =
          (g w).2.1 % (Nat.lcm A₀.rows An.rows / A₀.rows) := by
        change (i₀.1 * 2 ^ d + w.1) % (Nat.lcm A₀.rows An.rows / A₀.rows) =
          (j₀.1 * 2 ^ d + w.1) % (Nat.lcm A₀.rows An.rows / A₀.rows)
        rw [hsA, mul_comm i₀.1 _, mul_comm j₀.1 _, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt w.2]
      have hmodB : (g w).1.1 % (Nat.lcm A₀.rows An.rows / An.rows) =
          (g w).2.1 % (Nat.lcm A₀.rows An.rows / An.rows) := by
        simp only [hsB, Nat.mod_one]
      simp only [hmodA, hmodB, ↓reduceIte, mul_one]
      have hiB_diag : (Fin.cast hrows_eq i₀).1 * 2 ^ d + w.1 < An.rows := by
        rw [hAn_rows, ← hD_rows]; exact (g w).1.2
      have hjB_diag : (Fin.cast hcols_eq j₀).1 * 2 ^ d + w.1 < An.cols := by
        rw [hAn_cols, ← hD_cols]; exact (g w).2.2
      have hdivA1 :
          (⟨(g w).1.1 / (Nat.lcm A₀.rows An.rows / A₀.rows), hiA⟩ : Fin A₀.rows) = i₀ := by
        ext; change (i₀.1 * 2 ^ d + w.1) / _ = _
        rw [hsA, mul_comm i₀.1 _, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt w.2, add_zero]
      have hdivA2 :
          (⟨(g w).2.1 / (Nat.lcm A₀.rows An.rows / A₀.rows), hjA⟩ : Fin A₀.cols) = j₀ := by
        ext; change (j₀.1 * 2 ^ d + w.1) / _ = _
        rw [hsA, mul_comm j₀.1 _, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt w.2, add_zero]
      have hdivB1 : (⟨(g w).1.1 / (Nat.lcm A₀.rows An.rows / An.rows),
          hiB⟩ : Fin An.rows) = ⟨(Fin.cast hrows_eq i₀).1 * 2 ^ d + w.1, hiB_diag⟩ := by
        ext; change (i₀.1 * 2 ^ d + w.1) / _ = (Fin.cast hrows_eq i₀).1 * 2 ^ d + w.1
        rw [hsB, Nat.div_one, Fin.val_cast]
      have hdivB2 : (⟨(g w).2.1 / (Nat.lcm A₀.rows An.rows / An.rows),
          hjB⟩ : Fin An.cols) = ⟨(Fin.cast hcols_eq j₀).1 * 2 ^ d + w.1, hjB_diag⟩ := by
        ext; change (j₀.1 * 2 ^ d + w.1) / _ = (Fin.cast hcols_eq j₀).1 * 2 ^ d + w.1
        rw [hsB, Nat.div_one, Fin.val_cast]
      rw [hdivA1, hdivA2, hdivB1, hdivB2,
        cauchySeqMat_diag_copy A₁ hA₁ m d (Fin.cast hrows_eq i₀) (Fin.cast hcols_eq j₀) w
          hiB_diag hjB_diag]
  have hnorm_sq : (δ₀ / Real.sqrt (A₀.rows : ℝ)) ^ 2 ≤
      normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d))
        (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d)) := by
    have hnorm_D : normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d))
        (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d)) =
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) / (D.rows : ℝ) := by
      change ratioNormInner D D = _
      exact ratioNormInner_eq_div D D D.rows_pos (dvd_refl _) (dvd_refl _)
    rw [hnorm_D]
    have hD_rows_r : (D.rows : ℝ) = (A₀.rows : ℝ) * (2 : ℝ) ^ d := by
      rw [hD_rows]; push_cast; ring
    rw [hD_rows_r, div_pow, Real.sq_sqrt (by positivity)]
    have h1 : (2 : ℝ) ^ d * δ₀ ^ 2 / ((A₀.rows : ℝ) * (2 : ℝ) ^ d) ≤
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) /
          ((A₀.rows : ℝ) * (2 : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hfrob_ge (by positivity)
    have h2 : δ₀ ^ 2 / (A₀.rows : ℝ) = (2 : ℝ) ^ d * δ₀ ^ 2 / ((A₀.rows : ℝ) * (2 : ℝ) ^ d) := by
      have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
      have hA0_ne : (A₀.rows : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A₀.rows_pos)
      field_simp [h2d_ne, hA0_ne]
    linarith
  have hnorm_eq : ‖QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d)‖ =
      Real.sqrt (normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d))
        (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d))) := rfl
  rw [hnorm_eq]
  calc
    δ₀ / Real.sqrt (A₀.rows : ℝ) = Real.sqrt ((δ₀ / Real.sqrt (A₀.rows : ℝ)) ^ 2) :=
      (Real.sqrt_sq (div_nonneg (le_of_lt hδ₀_pos) (Real.sqrt_nonneg _))).symm
    _ ≤ Real.sqrt (normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d))
          (QuotientSigma.mk A₀ - cauchySeqElem A₁ (m + d))) :=
      Real.sqrt_le_sqrt hnorm_sq

/-- **Proposition 16 (Case iii)**: if `A₀.rows ≠ (cauchySeqMat A₁ n).rows`
for all `n : ℕ`, then for sufficiently large `N` (`2^N * q > A₀.cols`), `A_{N+1} ⊗ I_α` has a
nonzero entry where `A₀ ⊗ I_β` is zero, and this support mismatch persists across all
`n = N + d` (`d ≥ 0`) with a uniform lower bound on `‖⟨A₀⟩ - cauchySeqElem A₁ n‖`. -/
private theorem cauchySeqElem_norm_ge_case_three {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (A₀ : RatioMatrix μ) :
    ∃ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n → ε ≤ ‖QuotientSigma.mk A₀ - cauchySeqElem A₁ n‖ := by
  let N := A₀.cols + 1
  let AN := cauchySeqMat A₁ N
  have hN_cols_gt : A₀.cols < AN.cols := by
    dsimp [AN, N]; rw [cauchySeqMat_cols]
    have hlt : A₀.cols < 2 ^ (A₀.cols + 1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ A₁.cols_pos)
  have hmul_cols : AN.rows * A₀.cols = A₀.rows * AN.cols := AN.mul_cols_eq_rows_mul A₀
  have hquot_lt : ∀ k : Fin AN.cols, k.1 * A₀.rows / AN.rows < A₀.cols := by
    intro k
    refine Nat.div_lt_of_lt_mul ?_
    rw [mul_comm k.1 A₀.rows, hmul_cols]
    exact Nat.mul_lt_mul_of_pos_left k.2 A₀.rows_pos
  let f : Fin AN.cols → Fin A₀.cols := fun k ↦ ⟨k.1 * A₀.rows / AN.rows, hquot_lt k⟩
  obtain ⟨k₁, k₂, hne_k, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp [hN_cols_gt])
  have hdiv_eq : k₁.1 * A₀.rows / AN.rows = k₂.1 * A₀.rows / AN.rows :=
    congr_arg Fin.val hfeq
  obtain ⟨k_star, hk_ndvd⟩ : ∃ k_star : Fin AN.cols, ¬ (AN.rows ∣ k_star.1 * A₀.rows) := by
    by_cases h1 : AN.rows ∣ k₁.1 * A₀.rows
    · refine ⟨k₂, fun h2 ↦ hne_k (Fin.ext ?_)⟩
      have hmul_eq : k₁.1 * A₀.rows = k₂.1 * A₀.rows := by
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv_eq]
      exact Nat.eq_of_mul_eq_mul_right A₀.rows_pos hmul_eq
    · exact ⟨k₁, h1⟩
  let TN := Nat.lcm A₀.rows AN.rows
  let α := TN / AN.rows
  let β := TN / A₀.rows
  have hTN_pos : 0 < TN := Nat.lcm_pos A₀.rows_pos AN.rows_pos
  have hα_pos : 0 < α := Nat.div_pos (Nat.le_of_dvd hTN_pos (Nat.dvd_lcm_right _ _)) AN.rows_pos
  have hβ_pos : 0 < β := Nat.div_pos (Nat.le_of_dvd hTN_pos (Nat.dvd_lcm_left _ _)) A₀.rows_pos
  have hAN_α : AN.rows * α = TN := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
  have hA0_β : A₀.rows * β = TN := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have hβ_ndvd : ¬ (β ∣ k_star.1 * α) := by
    intro hdvd
    apply hk_ndvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have h1 : k_star.1 * A₀.rows * α = (AN.rows * q) * α := by
      calc
        k_star.1 * A₀.rows * α = A₀.rows * (k_star.1 * α) := by ring
        _ = A₀.rows * (β * q) := by rw [hq]
        _ = (A₀.rows * β) * q := by ring
        _ = (AN.rows * α) * q := by rw [hA0_β, hAN_α]
        _ = (AN.rows * q) * α := by ring
    exact Nat.eq_of_mul_eq_mul_right hα_pos h1
  let v₀ : ℝ := |AN.val ⟨0, AN.rows_pos⟩ k_star|
  have hv₀_pos : 0 < v₀ := abs_pos.mpr (cauchySeqMat_entry_ne_zero A₁ hA₁ N ⟨0, AN.rows_pos⟩ k_star)
  refine ⟨Real.sqrt ((α : ℝ) / (TN : ℝ)) * v₀,
    mul_pos (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hα_pos) (by exact_mod_cast hTN_pos)))
      hv₀_pos, N, ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let And := cauchySeqMat A₁ (N + d)
  let D := A₀.leftSts And
  have hAnd_rows : And.rows = AN.rows * 2 ^ d := by
    dsimp [And, AN]; rw [cauchySeqMat_rows, cauchySeqMat_rows, pow_add]; ring
  have hAnd_cols : And.cols = AN.cols * 2 ^ d := by
    dsimp [And, AN]; rw [cauchySeqMat_cols, cauchySeqMat_cols, pow_add]; ring
  have hTN_dvd_D : TN ∣ D.rows := Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
    (dvd_trans ⟨2 ^ d, hAnd_rows⟩ (Nat.dvd_lcm_right _ _))
  let γ := D.rows / TN
  have hγ_pos : 0 < γ := Nat.div_pos (Nat.le_of_dvd D.rows_pos hTN_dvd_D) hTN_pos
  have hTN_γ : TN * γ = D.rows := Nat.mul_div_cancel' hTN_dvd_D
  have h2d_dvd_αγ : 2 ^ d ∣ α * γ := by
    have hdvd_And : And.rows ∣ D.rows := Nat.dvd_lcm_right A₀.rows And.rows
    rw [hAnd_rows, ← hTN_γ, ← hAN_α, mul_assoc] at hdvd_And
    exact Nat.dvd_of_mul_dvd_mul_left AN.rows_pos hdvd_And
  let η := (α * γ) / 2 ^ d
  have h2d_η : 2 ^ d * η = α * γ := Nat.mul_div_cancel' h2d_dvd_αγ
  have hη_pos : 0 < η := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hα_pos hγ_pos) h2d_dvd_αγ)
    (Nat.two_pow_pos d)
  have hD_div_A0 : D.rows / A₀.rows = β * γ := by
    rw [← hTN_γ, ← hA0_β, mul_assoc, Nat.mul_div_cancel_left _ A₀.rows_pos]
  have hD_div_And : D.rows / And.rows = η := by
    have h1 : And.rows * η = D.rows := by
      calc
        And.rows * η = AN.rows * (2 ^ d * η) := by rw [hAnd_rows, mul_assoc]
        _ = (AN.rows * α) * γ := by rw [h2d_η, mul_assoc]
        _ = D.rows := by rw [hAN_α, hTN_γ]
    rw [← h1, Nat.mul_div_cancel_left _ And.rows_pos]
  have hD_cols_eq : D.cols = And.cols * η := by
    have hmul : A₀.rows * And.cols = And.rows * A₀.cols := A₀.mul_cols_eq_rows_mul And
    rw [RatioMatrix.leftSts_cols]
    have hA0_dvd_D : A₀.rows ∣ D.rows := Nat.dvd_lcm_left A₀.rows And.rows
    have h1 : A₀.rows * (A₀.cols * (D.rows / A₀.rows)) = A₀.rows * (And.cols * η) := by
      calc
        A₀.rows * (A₀.cols * (D.rows / A₀.rows)) =
            A₀.cols * (A₀.rows * (D.rows / A₀.rows)) := by ring
        _ = A₀.cols * D.rows := by rw [Nat.mul_div_cancel' hA0_dvd_D]
        _ = A₀.cols * (And.rows * η) := by
          have h1' : And.rows * η = D.rows := by
            calc
              And.rows * η = AN.rows * (2 ^ d * η) := by rw [hAnd_rows, mul_assoc]
              _ = (AN.rows * α) * γ := by rw [h2d_η, mul_assoc]
              _ = D.rows := by rw [hAN_α, hTN_γ]
          rw [h1']
        _ = (And.rows * A₀.cols) * η := by ring
        _ = (A₀.rows * And.cols) * η := by rw [hmul]
        _ = A₀.rows * (And.cols * η) := by ring
    exact Nat.eq_of_mul_eq_mul_left A₀.rows_pos h1
  let g : Fin (2 ^ d) × Fin η → Fin D.rows × Fin D.cols := fun ⟨w, u⟩ ↦
    (⟨w.1 * η + u.1, by
        have hlt1 : w.1 * η + u.1 < 2 ^ d * η := by
          have h1 : (w.1 + 1) * η ≤ 2 ^ d * η := Nat.mul_le_mul_right _ w.2
          rw [Nat.add_mul, one_mul] at h1; omega
        have hle2 : 2 ^ d * η ≤ D.rows := by
          rw [h2d_η, ← hTN_γ, ← hAN_α, mul_assoc]
          exact Nat.le_mul_of_pos_left _ AN.rows_pos
        exact lt_of_lt_of_le hlt1 hle2⟩,
     ⟨(k_star.1 * 2 ^ d + w.1) * η + u.1, by
        rw [hD_cols_eq, hAnd_cols]
        have hlt1 : w.1 * η + u.1 < 2 ^ d * η := by
          have h1 : (w.1 + 1) * η ≤ 2 ^ d * η := Nat.mul_le_mul_right _ w.2
          rw [Nat.add_mul, one_mul] at h1; omega
        have h1 : (k_star.1 + 1) * (2 ^ d * η) ≤ AN.cols * (2 ^ d * η) :=
          Nat.mul_le_mul_right _ k_star.2
        rw [Nat.add_mul, one_mul] at h1
        have hrearr : (k_star.1 * 2 ^ d + w.1) * η + u.1 =
            k_star.1 * (2 ^ d * η) + (w.1 * η + u.1) := by ring
        have hrearr2 : AN.cols * 2 ^ d * η = AN.cols * (2 ^ d * η) := by ring
        omega⟩)
  have hg_inj : Function.Injective g := by
    rintro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ h
    simp only [g, Prod.mk.injEq, Fin.ext_iff] at h
    have hw : w₁.1 = w₂.1 := by
      have hdiv := congr_arg (· / η) h.1
      simp only [mul_comm _ η, Nat.mul_add_div hη_pos,
        Nat.div_eq_of_lt u₁.2, Nat.div_eq_of_lt u₂.2, add_zero] at hdiv
      exact hdiv
    have hu : u₁.1 = u₂.1 := by nlinarith
    ext <;> assumption
  have hfrob_ge : ((α * γ : ℕ) : ℝ) * v₀ ^ 2 ≤
      frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) := by
    have h1 := frob_leftSts_ge_of_inj A₀ And g hg_inj v₀ (le_of_lt hv₀_pos) ?_
    · have hcard : Fintype.card (Fin (2 ^ d) × Fin η) = α * γ := by
        simp [h2d_η]
      rw [hcard] at h1; exact h1
    · rintro ⟨w, u⟩
      have hiA : (g (w, u)).1.1 / (Nat.lcm A₀.rows And.rows / A₀.rows) < A₀.rows := by
        change (w.1 * η + u.1) / (D.rows / A₀.rows) < A₀.rows
        refine Nat.div_lt_of_lt_mul ?_
        rw [hD_div_A0, mul_comm (β * γ) A₀.rows, ← mul_assoc, hA0_β, hTN_γ]
        exact (g (w, u)).1.2
      have hjA : (g (w, u)).2.1 / (Nat.lcm A₀.rows And.rows / A₀.rows) < A₀.cols := by
        change ((k_star.1 * 2 ^ d + w.1) * η + u.1) / (D.rows / A₀.rows) < A₀.cols
        refine Nat.div_lt_of_lt_mul ?_
        have hmul_c : A₀.cols * (D.rows / A₀.rows) = D.cols := rfl
        rw [mul_comm (D.rows / A₀.rows) A₀.cols, hmul_c]
        exact (g (w, u)).2.2
      have hiB : (g (w, u)).1.1 / (Nat.lcm A₀.rows And.rows / And.rows) < And.rows := by
        change (w.1 * η + u.1) / (D.rows / And.rows) < And.rows
        rw [hD_div_And, mul_comm w.1 η, Nat.mul_add_div hη_pos,
          Nat.div_eq_of_lt u.2, add_zero, hAnd_rows]
        exact lt_of_lt_of_le w.2 (Nat.le_mul_of_pos_left _ AN.rows_pos)
      have hjB : (g (w, u)).2.1 / (Nat.lcm A₀.rows And.rows / And.rows) < And.cols := by
        change ((k_star.1 * 2 ^ d + w.1) * η + u.1) / (D.rows / And.rows) < And.cols
        rw [hD_div_And, mul_comm _ η, Nat.mul_add_div hη_pos,
          Nat.div_eq_of_lt u.2, add_zero, hAnd_cols]
        have h1 : (k_star.1 + 1) * 2 ^ d ≤ AN.cols * 2 ^ d :=
          Nat.mul_le_mul_right _ k_star.2
        rw [Nat.add_mul, one_mul] at h1; omega
      rw [leftSts_entry A₀ And _ _ hiA hjA hiB hjB]
      have hmodA : ¬ ((g (w, u)).1.1 % (Nat.lcm A₀.rows And.rows / A₀.rows) =
          (g (w, u)).2.1 % (Nat.lcm A₀.rows And.rows / A₀.rows)) := by
        change ¬ ((w.1 * η + u.1) % (D.rows / A₀.rows) =
          ((k_star.1 * 2 ^ d + w.1) * η + u.1) % (D.rows / A₀.rows))
        rw [hD_div_A0]
        intro hmod
        have hrearr : (k_star.1 * 2 ^ d + w.1) * η + u.1 =
            (w.1 * η + u.1) + k_star.1 * (2 ^ d * η) := by ring
        rw [hrearr, h2d_η] at hmod
        have hdvd_βγ : β * γ ∣ k_star.1 * (α * γ) := by
          have hdiv1 := Nat.div_add_mod ((w.1 * η + u.1) + k_star.1 * (α * γ)) (β * γ)
          have hdiv2 := Nat.div_add_mod (w.1 * η + u.1) (β * γ)
          rw [← hmod] at hdiv1
          refine ⟨((w.1 * η + u.1) + k_star.1 * (α * γ)) / (β * γ) -
            (w.1 * η + u.1) / (β * γ), ?_⟩
          rw [Nat.mul_sub]; omega
        apply hβ_ndvd
        have hdvd_mul : β * γ ∣ (k_star.1 * α) * γ := by rwa [mul_assoc]
        exact Nat.dvd_of_mul_dvd_mul_right hγ_pos hdvd_mul
      have hmodB : (g (w, u)).1.1 % (Nat.lcm A₀.rows And.rows / And.rows) =
          (g (w, u)).2.1 % (Nat.lcm A₀.rows And.rows / And.rows) := by
        change (w.1 * η + u.1) % (D.rows / And.rows) =
          ((k_star.1 * 2 ^ d + w.1) * η + u.1) % (D.rows / And.rows)
        rw [hD_div_And]
        simp only [mul_comm _ η, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
      simp only [hmodA, hmodB, ↓reduceIte, mul_zero, zero_sub, mul_one, abs_neg]
      have hiB_diag : (⟨0, AN.rows_pos⟩ : Fin AN.rows).1 * 2 ^ d + w.1 < And.rows := by
        rw [hAnd_rows]
        simp only [zero_mul, zero_add]
        exact lt_of_lt_of_le w.2 (Nat.le_mul_of_pos_left _ AN.rows_pos)
      have hjB_diag : k_star.1 * 2 ^ d + w.1 < And.cols := by
        rw [hAnd_cols]
        have h1 : (k_star.1 + 1) * 2 ^ d ≤ AN.cols * 2 ^ d :=
          Nat.mul_le_mul_right _ k_star.2
        rw [Nat.add_mul, one_mul] at h1; omega
      have hdivB1 : (⟨(g (w, u)).1.1 / (Nat.lcm A₀.rows And.rows / And.rows),
          hiB⟩ : Fin And.rows) =
          ⟨(⟨0, AN.rows_pos⟩ : Fin AN.rows).1 * 2 ^ d + w.1, hiB_diag⟩ := by
        ext
        change (w.1 * η + u.1) / (D.rows / And.rows) = 0 * 2 ^ d + w.1
        rw [hD_div_And, mul_comm w.1 η, Nat.mul_add_div hη_pos,
          Nat.div_eq_of_lt u.2, add_zero, zero_mul, zero_add]
      have hdivB2 : (⟨(g (w, u)).2.1 / (Nat.lcm A₀.rows And.rows / And.rows),
          hjB⟩ : Fin And.cols) = ⟨k_star.1 * 2 ^ d + w.1, hjB_diag⟩ := by
        ext
        change ((k_star.1 * 2 ^ d + w.1) * η + u.1) / (D.rows / And.rows) =
          k_star.1 * 2 ^ d + w.1
        rw [hD_div_And, mul_comm _ η, Nat.mul_add_div hη_pos,
          Nat.div_eq_of_lt u.2, add_zero]
      rw [hdivB1, hdivB2,
        cauchySeqMat_diag_copy A₁ hA₁ N d ⟨0, AN.rows_pos⟩ k_star w hiB_diag hjB_diag]
  have hnorm_sq : (Real.sqrt ((α : ℝ) / (TN : ℝ)) * v₀) ^ 2 ≤
      normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d))
        (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d)) := by
    have hnorm_D : normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d))
        (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d)) =
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) / (D.rows : ℝ) := by
      change ratioNormInner D D = _
      exact ratioNormInner_eq_div D D D.rows_pos (dvd_refl _) (dvd_refl _)
    rw [hnorm_D]
    conv_rhs => arg 2; rw [← hTN_γ]
    push_cast at hfrob_ge ⊢
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (α : ℝ) * (γ : ℝ) * v₀ ^ 2 / ((TN : ℝ) * (γ : ℝ)) ≤
        frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) /
          ((TN : ℝ) * (γ : ℝ)) :=
      div_le_div_of_nonneg_right hfrob_ge (by positivity)
    have h2 : (α : ℝ) / (TN : ℝ) * v₀ ^ 2 =
        (α : ℝ) * (γ : ℝ) * v₀ ^ 2 / ((TN : ℝ) * (γ : ℝ)) := by
      have hγ_ne : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hγ_pos)
      have hTN_ne : (TN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hTN_pos)
      field_simp [hγ_ne, hTN_ne]
    linarith
  have hnorm_eq : ‖QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d)‖ =
      Real.sqrt (normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d))
        (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d))) := rfl
  rw [hnorm_eq]
  calc
    Real.sqrt ((α : ℝ) / (TN : ℝ)) * v₀ =
        Real.sqrt ((Real.sqrt ((α : ℝ) / (TN : ℝ)) * v₀) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hv₀_pos))).symm
    _ ≤ Real.sqrt (normInner (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d))
          (QuotientSigma.mk A₀ - cauchySeqElem A₁ (N + d))) :=
      Real.sqrt_le_sqrt hnorm_sq

/-- Uniform separation from any target `x ∈ Σ_μ`: there exist `ε > 0` and `N : ℕ` such that
`ε ≤ ‖x - cauchySeqElem A₁ n‖` for all `n ≥ N`. -/
theorem cauchySeqElem_eventually_bounded_away_norm {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (x : QuotientSigma μ) :
    ∃ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n → ε ≤ ‖x - cauchySeqElem A₁ n‖ := by
  let A₀ := x.irreducibleRep
  have hx_eq : x = QuotientSigma.mk A₀ := by
    dsimp [A₀]
    refine Quotient.inductionOn x fun B ↦ ?_
    change QuotientSigma.mk B = QuotientSigma.mk (QuotientSigma.mk B).irreducibleRep
    rw [QuotientSigma.irreducibleRep_mk]
    exact Quotient.sound B.irreducibleRep_toPosMatrix.1
  rw [hx_eq]
  by_cases hrows : ∃ m : ℕ, A₀.rows = (cauchySeqMat A₁ m).rows
  · obtain ⟨m, hm⟩ := hrows
    by_cases heq : QuotientSigma.mk A₀ = cauchySeqElem A₁ m
    · obtain ⟨ε, hε, hbound⟩ := cauchySeqElem_norm_ge_case_one A₁ hA₁ m
      exact ⟨ε, hε, m + 1, fun n hn ↦ by rw [heq]; exact hbound n hn⟩
    · obtain ⟨ε, hε, hbound⟩ := cauchySeqElem_norm_ge_case_two A₁ hA₁ A₀ m heq hm
      exact ⟨ε, hε, m, hbound⟩
  · push Not at hrows
    exact cauchySeqElem_norm_ge_case_three A₁ hA₁ A₀

/-- **Proposition 16 (Part 2, non-convergence in `(Σ_μ, normInner)`)**:
For any `A_1 ∈ 𝓜_μ` with all entries nonzero, the Cauchy sequence in Equation (36)
does not converge to any element `x ∈ Σ_μ` in `(Σ_μ, normInner)`. -/
theorem cauchySeqElem_not_tendsto_norm {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (x : QuotientSigma μ) :
    ¬ Filter.Tendsto (cauchySeqElem A₁) Filter.atTop (nhds x) := by
  intro ht
  obtain ⟨ε, hε, N₁, haway⟩ := cauchySeqElem_eventually_bounded_away_norm A₁ hA₁ x
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N₂, hclose⟩ := ht ε hε
  let n := max N₁ N₂
  have h1 : ε ≤ ‖x - cauchySeqElem A₁ n‖ := haway n (le_max_left _ _)
  have h2 : dist (cauchySeqElem A₁ n) x < ε := hclose n (le_max_right _ _)
  rw [dist_comm, dist_eq_norm] at h2
  linarith

/-- **Proposition 16 (Part 2, non-convergence under Equation (34))**:
For any `A_1 ∈ 𝓜_μ` with all entries nonzero and any `x ∈ Σ_μ`, `paperDist x (cauchySeqElem A₁ n)`
stays bounded away from `0` for all sufficiently large `n`. -/
theorem cauchySeqElem_not_tendsto_paperDist {μ : ℚ} [Fact (0 < μ)] (A₁ : RatioMatrix μ)
    (hA₁ : ∀ i j, A₁.val i j ≠ 0) (x : QuotientSigma μ) :
    ∃ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n → ε ≤ paperDist x (cauchySeqElem A₁ n) := by
  obtain ⟨ε, hε, N, hbound⟩ := cauchySeqElem_eventually_bounded_away_norm A₁ hA₁ x
  exact ⟨ε, hε, N, fun n hn ↦ le_trans (hbound n hn) (norm_sub_le_paperDist x _)⟩

end NonConvergence

end Papers.arxiv_1608_01578
