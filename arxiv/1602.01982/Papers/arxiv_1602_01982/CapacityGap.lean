module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony V. Mampilly, Srikrishna Bhashyam,
   "On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel", arXiv:1602.01982 (v1),
   https://arxiv.org/abs/1602.01982. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1602_01982.Waterfilling
import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.SymmetricAdjoint
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Capacity Gap of the MDF-MAC Protocol

Formalization of Sections III.C, III.D, and III.E of Mampilly and Bhashyam (`arXiv:1602.01982v1`):
Lemmas 1 and 2, the main constant-gap capacity theorem
(`cutSetCapacity - mdfMacRate ≤ n log₂(√8 n)`), a non-degenerate `n = 2` non-commuting MIMO
witness, and counterexamples for typographical discrepancies in the source preprint.

## Main declarations
- `C123_sub_Csum_lt`, `C123_sub_Cmac1'_lt`, `C123_sub_Cmac2'_lt`: Lemma 1 (`C₁₂₃ - C'_MAC <
  (n / 2) log₂(4n)` for `n ≥ 1`).
- `deltaExcess_le`, `deltaExcess_eq_zero_of_zero`: Lemma 2 (`δ ≤ (n / 2) log₂(2n)` for `n ≥ 1`).
- `mdfMac_capacity_gap_lt`, `mdfMac_capacity_gap`, `mdfMac_capacity_gap_zero`: Theorem 1
  (`cutSetCapacity ch - mdfMacRate ch ≤ n log₂(√8 n)` for `n ≥ 1` and `Δ > 0`).
- `nonvacuous_diamond_fin_two`: concrete `n = 2` non-commuting MIMO channel witness.
- `R_macMdf1Literal`, `errata_gammaPrimeLiteral_counterexample`,
  `errata_R_macMdf1_literal_counterexample`: compiling counterexamples to the printed `Γ'` typo
  (Section III.A, line 281) and `R_MAC-MDF¹` sign typo (Section III.B, Eq. (11), line 322).

## Source correspondence
- Section III.C (`antony-isit16.tex`, lines 414–458, Lemma 1, Eqs. (15)–(17)).
- Section III.D (`antony-isit16.tex`, lines 461–497, Lemma 2, Eqs. (18)–(19)).
- Section III.E (`antony-isit16.tex`, lines 499–512, Theorem 1).

## Formalization notes
- `antony-isit16.tex`, Section III.A, line 281: `errata_gammaPrimeLiteral_counterexample` constructs
  an explicit `n = 1` channel satisfying `0 < Δ` where the literal printed switching condition
  `Γ'_lit < 0` selects `R_up¹` even though `R_up¹ < cutSetCapacity`.
- `antony-isit16.tex`, Section III.B, Eq. (11) (line 322): `errata_R_macMdf1_literal_counterexample`
  constructs an explicit `n = 1` channel satisfying `0 < Δ` where the literal numerator sign
  `C₀₂ - C₁₃` gives a strictly negative rate differing from the LP schedule rate `t₁ C₀₁ + t₂ C₀₂`.
-/

namespace Papers.arxiv_1602_01982

open Matrix
open scoped MatrixOrder

public section

noncomputable section

/-! ### Eigenvalue Product Helpers for Lemmas 1 and 2 -/

private lemma posSemidef_add_one_here {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (1 + A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · exact Matrix.IsHermitian.add Matrix.isHermitian_one hA.isHermitian
  · have hxpos : 0 < star x ⬝ᵥ x := by
      simpa [star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
    have hAx : 0 ≤ star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
    simpa [add_mulVec, dotProduct_add] using add_pos_of_pos_of_nonneg hxpos hAx

private lemma det_eq_prod_one_add_eigenvalues_here {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (t : ℝ) :
    (1 + t • Z).det = ∏ i : Fin n, (1 + t * hZ.eigenvalues i) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hZ.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hZ.eigenvectorUnitary
  have hspec : Z = U * diagonal hZ.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hZ.spectral_theorem
  have h1 : U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U = 1 := by
    rw [Matrix.mul_one, hU]
  have h2 : U * (t • diagonal hZ.eigenvalues) * star U = t • Z := by
    calc U * (t • diagonal hZ.eigenvalues) * star U
        = t • (U * diagonal hZ.eigenvalues * star U) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = t • Z := by rw [← hspec]
  have hcomb : 1 + t • Z = U * diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) * star U := by
    have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) + t • diagonal hZ.eigenvalues =
        diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc 1 + t • Z = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U +
            U * (t • diagonal hZ.eigenvalues) * star U := by rw [h1, h2]
      _ = U * (1 + t • diagonal hZ.eigenvalues) * star U := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) * star U := by rw [hdiag]
  rw [hcomb, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc U.det * (∏ i, (1 + t * hZ.eigenvalues i)) * (star U).det
      = (U.det * (star U).det) * (∏ i, (1 + t * hZ.eigenvalues i)) := by ring
    _ = (U * star U).det * (∏ i, (1 + t * hZ.eigenvalues i)) := by rw [Matrix.det_mul]
    _ = ∏ i, (1 + t * hZ.eigenvalues i) := by rw [hU, Matrix.det_one, one_mul]

private lemma det_one_add_smul_eq_prod_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    (1 + c • A).det = ∏ i : Fin n,
      (1 + c * hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) := by
  rw [det_eq_prod_one_add_eigenvalues_here hA c]
  let eFin : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let eBack : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hbij : ∏ i : Fin n, (1 + c * hA.eigenvalues i) =
      ∏ k : Fin (Fintype.card (Fin n)), (1 + c * hA.eigenvalues₀ k) := by
    rw [← eFin.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hA.eigenvalues_apply_equivOfCardEq k]
  rw [hbij, ← eBack.prod_comp]
  rfl

private lemma eigenvalues₀_congr_here {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma eigenvalues₀_one_real {n : ℕ} (k : Fin (Fintype.card (Fin n))) :
    (Matrix.isHermitian_one (n := Fin n) (α := ℝ)).eigenvalues₀ k = 1 := by
  have hdiag_eq : (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply_eq]
    · simp [hab]
  have hD : (diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℝ)).IsHermitian := by
    rw [← hdiag_eq]; exact Matrix.isHermitian_one
  rw [congrFun (eigenvalues₀_congr_here hdiag_eq Matrix.isHermitian_one hD) k]
  rw [← hD.eigenvaluesInc_rev_eq_eigenvalues₀ k]
  exact IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (fun _ _ _ ↦ le_rfl) hD k.rev

private lemma eigenvalues₀_smul_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    (hA.smul (IsSelfAdjoint.all (2 : ℝ))).eigenvalues₀ k = 2 * hA.eigenvalues₀ k :=
  Matrix.eigenvalues₀_smul_of_nonneg hA (by norm_num) k

private lemma eigenvalues₀_one_add_smul_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    ((Matrix.isHermitian_one).add (hA.smul (IsSelfAdjoint.all (2 : ℝ)))).eigenvalues₀ k =
      1 + 2 * hA.eigenvalues₀ k := by
  have hpos : 0 < Fintype.card (Fin n) := Fin.pos k
  let h2A := hA.smul (IsSelfAdjoint.all (2 : ℝ))
  have hle := (Matrix.isHermitian_one (n := Fin n) (α := ℝ)).eigenvalues₀_add_le h2A
    (i := ⟨0, hpos⟩) (j := k) (k := k) (by simp)
  have hge := (Matrix.isHermitian_one (n := Fin n) (α := ℝ)).le_eigenvalues₀_add h2A
    (i := ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hpos zero_lt_one⟩) (j := k) (k := k)
    (by simp only [Fintype.card_fin] at *; have := k.isLt; omega)
  rw [eigenvalues₀_one_real, eigenvalues₀_smul_two hA k] at hle hge
  linarith

private lemma det_one_add_smul_add_smul_le_fiedler {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (1 + (2 : ℝ) • A + (2 : ℝ) • B).det ≤
      ∏ i : Fin n,
        (1 + 2 * hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) +
          2 * hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev) := by
  let M1 : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • A
  let M2 : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • B
  have hM1 : M1.PosSemidef := (posSemidef_add_one_here (hA.smul (by norm_num))).posSemidef
  have hM2 : M2.PosSemidef := hB.smul (by norm_num)
  have hF := fiedler_det_add_le_posSemidef hM1 hM2
  refine hF.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 := eigenvalues₀_one_add_smul_two hA.isHermitian (Fin.cast (Fintype.card_fin n).symm i)
  have h2 := eigenvalues₀_smul_two hB.isHermitian (Fin.cast (Fintype.card_fin n).symm i).rev
  rw [h1, h2]

/-! ### Section III.C: Lemma 1 (`lemmadiff`) -/

/-- Lemma 1 intermediate bound: `C₁₂₃ - C_sum < (n / 2) log₂(2n)` for `n ≥ 1`. -/
theorem C123_sub_Csum_lt {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n) :
    C123 ch - Csum ch < (n : ℝ) / 2 * Real.logb 2 (2 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let A : Matrix (Fin n) (Fin n) ℝ := ch.H13 * ch.H13ᵀ + ch.H23 * ch.H23ᵀ
  have hA1 : (ch.H13 * ch.H13ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose ch.H13
  have hA2 : (ch.H23 * ch.H23ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose ch.H23
  have hA : A.PosSemidef := hA1.add hA2
  have hC123_le : C123 ch ≤ (1 / 2) * Real.logb 2 (1 + (2 : ℝ) • A).det := by
    rw [C123_def]
    have h := mimoCapacity_le_logb_det_one_add_smul (H123 ch) zero_le_two
    rwa [H123_mul_transpose ch] at h
  have hCsum_ge : (1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • A).det ≤ Csum ch := by
    let Qn : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hmem : Qn ∈ spectraplex n 1 := by
      rw [mem_spectraplex_iff]
      refine ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
      simp [Qn, Matrix.trace, hn_pos.ne']
    have hrate := macSumRate_le_Csum ch hmem hmem
    have heq : macSumRate ch Qn Qn = (1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • A).det := by
      rw [macSumRate_def]
      congr 2
      simp [Qn, A, smul_add, add_assoc]
    linarith
  have hpos1 : 0 < (1 + (2 : ℝ) • A).det :=
    (posSemidef_add_one_here (hA.smul (by norm_num))).det_pos
  have hpos2 : 0 < (1 + ((1 : ℝ) / n) • A).det :=
    (posSemidef_add_one_here (hA.smul (by positivity))).det_pos
  have hsub_eq :
      (1 / 2) * Real.logb 2 (1 + (2 : ℝ) • A).det -
          (1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • A).det =
        (1 / 2) * Real.logb 2 ((1 + (2 : ℝ) • A).det / (1 + ((1 : ℝ) / n) • A).det) := by
    rw [Real.logb_div hpos1.ne' hpos2.ne']
    ring
  have hratio : (1 + (2 : ℝ) • A).det / (1 + ((1 : ℝ) / n) • A).det < (2 * (n : ℝ)) ^ n := by
    have hdet2 : (1 + (2 : ℝ) • A).det = ∏ i : Fin n, (1 + 2 * hA.isHermitian.eigenvalues i) := by
      simpa using det_eq_prod_one_add_eigenvalues_here hA.isHermitian 2
    have hdetn : (1 + ((1 : ℝ) / n) • A).det =
        ∏ i : Fin n, (1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues i) := by
      simpa using det_eq_prod_one_add_eigenvalues_here hA.isHermitian ((1 : ℝ) / n)
    rw [hdet2, hdetn, ← Finset.prod_div_distrib]
    have hprod_lt :
        ∏ i : Fin n, (1 + 2 * hA.isHermitian.eigenvalues i) /
            (1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues i) <
          ∏ _i : Fin n, (2 * (n : ℝ)) := by
      refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      · have ha : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
        positivity
      · have ha : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
        have hlt := prop1_lt_of_zero_right hn ha
        rw [prop1Fun_def] at hlt
        simp only [mul_zero, add_zero, zero_div, mul_one] at hlt
        calc (1 + 2 * hA.isHermitian.eigenvalues i) /
              (1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues i)
            = (1 + 2 * hA.isHermitian.eigenvalues i) /
                (1 + hA.isHermitian.eigenvalues i / n) := by ring_nf
          _ < 2 * (n : ℝ) := hlt
    simpa [Finset.prod_const, Finset.card_fin] using hprod_lt
  have hlog_lt :
      Real.logb 2 ((1 + (2 : ℝ) • A).det / (1 + ((1 : ℝ) / n) • A).det) <
        n * Real.logb 2 (2 * n) := by
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (div_pos hpos1 hpos2) hratio
    rwa [Real.logb_pow] at h1
  linarith

/-- Lemma 1 (`lemmadiff`) for `C'_MAC1`: `C₁₂₃ - C'_MAC1 < (n / 2) log₂(4n)` when `n ≥ 1`. -/
theorem C123_sub_Cmac1'_lt {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n) :
    C123 ch - Cmac1' ch < (n : ℝ) / 2 * Real.logb 2 (4 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := C123_sub_Csum_lt hn ch
  have h2 := Csum_sub_Cmac1'_lt hn ch
  have hlog : (n : ℝ) / 2 * Real.logb 2 (2 * n) + (n : ℝ) / 2 =
      (n : ℝ) / 2 * Real.logb 2 (4 * n) := by
    have h4n : (4 : ℝ) * n = 2 * (2 * n) := by ring
    conv_rhs =>
      rw [h4n, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

/-- Lemma 1 (`lemmadiff`) for `C'_MAC2`: `C₁₂₃ - C'_MAC2 < (n / 2) log₂(4n)` when `n ≥ 1`. -/
theorem C123_sub_Cmac2'_lt {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n) :
    C123 ch - Cmac2' ch < (n : ℝ) / 2 * Real.logb 2 (4 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := C123_sub_Csum_lt hn ch
  have h2 := Csum_sub_Cmac2'_lt hn ch
  have hlog : (n : ℝ) / 2 * Real.logb 2 (2 * n) + (n : ℝ) / 2 =
      (n : ℝ) / 2 * Real.logb 2 (4 * n) := by
    have h4n : (4 : ℝ) * n = 2 * (2 * n) := by ring
    conv_rhs =>
      rw [h4n, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

/-! ### Section III.D: Lemma 2 (`lemmadelta`) -/

/-- Lemma 2 at `n = 0`: `δ = 0`. -/
theorem deltaExcess_eq_zero_of_zero (ch : DiamondChannel 0) :
    deltaExcess ch = 0 := by
  have h123 : C123 ch = 0 := by
    rw [C123_def, ← optimalCov_rate_eq (H123 ch) zero_le_two, mimoRateBits_def,
      Matrix.det_isEmpty, Real.logb_one, mul_zero]
  have h13 : C13 ch = 0 := by
    rw [← K13_rate_eq ch, mimoRateBits_def, Matrix.det_isEmpty, Real.logb_one, mul_zero]
  have h23 : C23 ch = 0 := by
    rw [← K23_rate_eq ch, mimoRateBits_def, Matrix.det_isEmpty, Real.logb_one, mul_zero]
  simp [deltaExcess_def, h123, h13, h23]

/-- Lemma 2 (`lemmadelta`): `δ ≤ (n / 2) log₂(2n)` for `n ≥ 1`. -/
theorem deltaExcess_le {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n) :
    deltaExcess ch ≤ (n : ℝ) / 2 * Real.logb 2 (2 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hpos : C13 ch + C23 ch < C123 ch
  · have hδ : deltaExcess ch = C123 ch - (C13 ch + C23 ch) := by
      rw [deltaExcess_def]
      exact max_eq_left (by linarith)
    let A : Matrix (Fin n) (Fin n) ℝ := ch.H13 * ch.H13ᵀ
    let B : Matrix (Fin n) (Fin n) ℝ := ch.H23 * ch.H23ᵀ
    have hA : A.PosSemidef := by
      simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose ch.H13
    have hB : B.PosSemidef := by
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose ch.H23
    have hC123_le : C123 ch ≤ (1 / 2) * Real.logb 2 (1 + (2 : ℝ) • A + (2 : ℝ) • B).det := by
      rw [C123_def]
      have h := mimoCapacity_le_logb_det_one_add_smul (H123 ch) zero_le_two
      rw [H123_mul_transpose ch] at h
      simpa [A, B, smul_add, add_assoc] using h
    have hC13_ge : (1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • A).det ≤ C13 ch := by
      rw [C13_def]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have h := logb_det_one_add_div_card_smul_le_mimoCapacity ch.H13 zero_le_one
      simpa [A, Fintype.card_fin] using h
    have hC23_ge : (1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • B).det ≤ C23 ch := by
      rw [C23_def]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have h := logb_det_one_add_div_card_smul_le_mimoCapacity ch.H23 zero_le_one
      simpa [B, Fintype.card_fin] using h
    have hpos_num : 0 < (1 + (2 : ℝ) • A + (2 : ℝ) • B).det := by
      simpa [add_assoc] using (posSemidef_add_one_here ((hA.smul (by norm_num)).add
        (hB.smul (by norm_num)))).det_pos
    have hpos_A : 0 < (1 + ((1 : ℝ) / n) • A).det :=
      (posSemidef_add_one_here (hA.smul (by positivity))).det_pos
    have hpos_B : 0 < (1 + ((1 : ℝ) / n) • B).det :=
      (posSemidef_add_one_here (hB.smul (by positivity))).det_pos
    have hsub_eq :
        (1 / 2) * Real.logb 2 (1 + (2 : ℝ) • A + (2 : ℝ) • B).det -
            ((1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • A).det +
              (1 / 2) * Real.logb 2 (1 + ((1 : ℝ) / n) • B).det) =
          (1 / 2) * Real.logb 2 ((1 + (2 : ℝ) • A + (2 : ℝ) • B).det /
            ((1 + ((1 : ℝ) / n) • A).det * (1 + ((1 : ℝ) / n) • B).det)) := by
      rw [Real.logb_div hpos_num.ne' (mul_pos hpos_A hpos_B).ne',
        Real.logb_mul hpos_A.ne' hpos_B.ne']
      ring
    have hratio :
        (1 + (2 : ℝ) • A + (2 : ℝ) • B).det /
            ((1 + ((1 : ℝ) / n) • A).det * (1 + ((1 : ℝ) / n) • B).det) ≤
          (2 * (n : ℝ)) ^ n := by
      have hF := det_one_add_smul_add_smul_le_fiedler hA hB
      have hdetA : (1 + ((1 : ℝ) / n) • A).det = ∏ i : Fin n,
          (1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm i)) :=
        det_one_add_smul_eq_prod_eigenvalues₀ hA.isHermitian ((1 : ℝ) / n)
      have hdetB : (1 + ((1 : ℝ) / n) • B).det = ∏ i : Fin n,
          (1 + ((1 : ℝ) / n) * hB.isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm i).rev) := by
        rw [det_one_add_smul_eq_prod_eigenvalues₀ hB.isHermitian ((1 : ℝ) / n)]
        let eRev : Fin n ≃ Fin n :=
          (finCongr (Fintype.card_fin n).symm).trans
            (Fin.revPerm.trans (finCongr (Fintype.card_fin n)))
        rw [← eRev.prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hidx : Fin.cast (Fintype.card_fin n).symm (eRev i) =
            (Fin.cast (Fintype.card_fin n).symm i).rev := by
          ext; simp [eRev]
        rw [hidx]
      have hden_pos : 0 < (1 + ((1 : ℝ) / n) • A).det * (1 + ((1 : ℝ) / n) • B).det :=
        mul_pos hpos_A hpos_B
      rw [div_le_iff₀ hden_pos]
      refine hF.trans ?_
      rw [hdetA, hdetB, ← Finset.prod_mul_distrib]
      have hprod_le :
          ∏ i : Fin n,
              (1 + 2 * hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) +
                2 * hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev) ≤
            ∏ i : Fin n,
              ((2 * (n : ℝ)) *
                ((1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues₀
                    (Fin.cast (Fintype.card_fin n).symm i)) *
                  (1 + ((1 : ℝ) / n) * hB.isHermitian.eigenvalues₀
                    (Fin.cast (Fintype.card_fin n).symm i).rev))) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have ha := hA.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i)
          have hb := hB.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i).rev
          positivity
        · have ha := hA.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i)
          have hb := hB.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i).rev
          have hprop := prop1_le hn ha hb
          rw [prop1Fun_def] at hprop
          have hpos_i :
              0 < (1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues₀
                  (Fin.cast (Fintype.card_fin n).symm i)) *
                (1 + ((1 : ℝ) / n) * hB.isHermitian.eigenvalues₀
                  (Fin.cast (Fintype.card_fin n).symm i).rev) := by
            positivity
          have heq_den :
              (1 + hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) / n) *
                  (1 + hB.isHermitian.eigenvalues₀
                    (Fin.cast (Fintype.card_fin n).symm i).rev / n) =
                (1 + ((1 : ℝ) / n) * hA.isHermitian.eigenvalues₀
                    (Fin.cast (Fintype.card_fin n).symm i)) *
                  (1 + ((1 : ℝ) / n) * hB.isHermitian.eigenvalues₀
                    (Fin.cast (Fintype.card_fin n).symm i).rev) := by
            ring
          rw [heq_den, div_le_iff₀ hpos_i] at hprop
          exact hprop
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm ((2 * (n : ℝ)) ^ n)]
    have hlog_le :
        Real.logb 2 ((1 + (2 : ℝ) • A + (2 : ℝ) • B).det /
            ((1 + ((1 : ℝ) / n) • A).det * (1 + ((1 : ℝ) / n) • B).det)) ≤
          n * Real.logb 2 (2 * n) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (div_pos hpos_num (mul_pos hpos_A hpos_B)) hratio
      rwa [Real.logb_pow] at h1
    linarith
  · have hδ0 : deltaExcess ch = 0 := by
      rw [deltaExcess_def]
      exact max_eq_right (by linarith)
    have hn1 : (1 : ℝ) ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlog_nn : 0 ≤ Real.logb 2 (2 * n) := Real.logb_nonneg (by norm_num) hn1
    rw [hδ0]
    positivity

/-! ### Section III.E: Main Result (Theorem 1) -/

/-- Strict form of Theorem 1: for `n ≥ 1` and `Δ > 0`, the MDF-MAC protocol achieves rates
strictly within `n log₂(√8 n)` bits of the half-duplex cut-set capacity. -/
theorem mdfMac_capacity_gap_lt {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n)
    (hΔ : 0 < deltaParam ch) :
    cutSetCapacity ch - mdfMacRate ch < (n : ℝ) * Real.logb 2 (Real.sqrt 8 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcs := cutSetCapacity_le_cutSetUpperBound ch hΔ
  have hδ := deltaExcess_le hn ch
  have hsqrt : (n : ℝ) / 2 * Real.logb 2 (4 * n) + (n : ℝ) / 2 * Real.logb 2 (2 * n) =
      (n : ℝ) * Real.logb 2 (Real.sqrt 8 * n) := by
    have hsum_log : Real.logb 2 (4 * (n : ℝ)) + Real.logb 2 (2 * n) =
        Real.logb 2 ((Real.sqrt 8 * n) ^ 2) := by
      rw [← Real.logb_mul (by positivity) (by positivity)]
      congr 1
      have h8 : Real.sqrt 8 ^ 2 = (8 : ℝ) := Real.sq_sqrt (by norm_num)
      calc (4 * (n : ℝ)) * (2 * n) = 8 * (n : ℝ) ^ 2 := by ring
        _ = (Real.sqrt 8) ^ 2 * (n : ℝ) ^ 2 := by rw [h8]
        _ = (Real.sqrt 8 * n) ^ 2 := by ring
    calc (n : ℝ) / 2 * Real.logb 2 (4 * n) + (n : ℝ) / 2 * Real.logb 2 (2 * n)
        = ((n : ℝ) / 2) * (Real.logb 2 (4 * n) + Real.logb 2 (2 * n)) := by ring
      _ = ((n : ℝ) / 2) * Real.logb 2 ((Real.sqrt 8 * n) ^ 2) := by rw [hsum_log]
      _ = ((n : ℝ) / 2) * (2 * Real.logb 2 (Real.sqrt 8 * n)) := by rw [Real.logb_pow]; simp
      _ = (n : ℝ) * Real.logb 2 (Real.sqrt 8 * n) := by ring
  rw [cutSetUpperBound_def] at hcs
  split_ifs at hcs with hΓ
  · have hmach := R_macMdf1_le_mdfMacRate hΔ
    have hκ := kappaMac1_le hΔ
    rw [kappaMac1_def] at hκ
    have hdiff := C123_sub_Cmac1'_lt hn ch
    linarith
  · have hmach := R_macMdf2_le_mdfMacRate hΔ
    have hκ := kappaMac2_le hΔ
    rw [kappaMac2_def] at hκ
    have hdiff := C123_sub_Cmac2'_lt hn ch
    linarith

/-- **Main Theorem** (Theorem 1): For the 2-relay MIMO Gaussian diamond channel with `n ≥ 1`
antennas per node and `Δ > 0`, the MDF-MAC protocol achieves rates within `n log₂(√8 n)` bits of
the half-duplex cut-set capacity upper bound. -/
theorem mdfMac_capacity_gap {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n)
    (hΔ : 0 < deltaParam ch) :
    cutSetCapacity ch - mdfMacRate ch ≤ (n : ℝ) * Real.logb 2 (Real.sqrt 8 * n) :=
  (mdfMac_capacity_gap_lt hn ch hΔ).le

/-- Degenerate `n = 0` case: `cutSetCapacity ch - mdfMacRate ch ≤ 0`. -/
theorem mdfMac_capacity_gap_zero (ch : DiamondChannel 0) :
    cutSetCapacity ch - mdfMacRate ch ≤ 0 := by
  have hC01 : C01 ch = 0 := by
    rw [C01_def, ← optimalCov_rate_eq ch.H01 zero_le_one, mimoRateBits_def,
      Matrix.det_isEmpty, Real.logb_one, mul_zero]
  have hC02 : C02 ch = 0 := by
    rw [C02_def, ← optimalCov_rate_eq ch.H02 zero_le_one, mimoRateBits_def,
      Matrix.det_isEmpty, Real.logb_one, mul_zero]
  have hC012 : C012 ch = 0 := by
    rw [C012_def, ← optimalCov_rate_eq (H012 ch) zero_le_one, mimoRateBits_def,
      Matrix.det_isEmpty, Real.logb_one, mul_zero]
  have hcs : cutSetCapacity ch ≤ 0 := by
    rw [cutSetCapacity_def]
    refine csSup_le ⟨cutSetVal ch 1 0 0 0, 1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl,
      by norm_num, rfl⟩ ?_
    rintro _ ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, hsum, rfl⟩
    calc cutSetVal ch t1 t2 t3 t4
        ≤ t1 * C01 ch + t2 * C02 ch + t4 * C012 ch := by rw [cutSetVal_def]; exact min_le_left _ _
      _ = 0 := by simp [hC01, hC02, hC012]
  have h00 : (0 : Matrix (Fin 0) (Fin 0) ℝ) ∈ spectraplex 0 1 := zero_mem_spectraplex zero_le_one
  have hm : 0 ≤ mdfMacRate ch := by
    have h1 := mdfMacRateAtCov_le_mdfMacRate ch h00 h00
    have h2 : (0 : ℝ) ≤ mdfMacRateAtCov ch 0 0 := by
      have hrate := mdfMacRateForSchedule_le_mdfMacRateAtCov ch (Q1 := 0) (Q2 := 0)
        (t1 := 1) (t2 := 0) (t3 := 0) (R1 := 0) (R2 := 0)
        zero_le_one le_rfl le_rfl (by norm_num) (by simp) (by simp) (by simp [macSumRate_def])
      have hsched : mdfMacRateForSchedule ch 1 0 0 0 = 0 := by
        simp [mdfMacRateForSchedule_def, hC01, hC02, min_eq_left (C23_nonneg ch)]
      linarith
    linarith
  linarith

/-! ### Non-Vacuity Witness and Errata Counterexamples -/

private lemma logb_two_gt_of_pow_lt {x : ℝ} {k : ℕ} (hlt : (2 : ℝ) ^ k < x) :
    (k : ℝ) < Real.logb 2 x := by
  have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1

private lemma logb_two_lt_of_lt_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (hlt : x < (2 : ℝ) ^ k) :
    Real.logb 2 x < (k : ℝ) := by
  have h1 := Real.logb_lt_logb (b := 2) (by norm_num) hx hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1

private lemma mul_transpose_of_fin_one (a : ℝ) :
    (Matrix.of ![![a]]) * (Matrix.of ![![a]])ᵀ = Matrix.of ![![a ^ 2]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, sq]

private lemma mul_transpose_of_fin_two (a b c d : ℝ) :
    (Matrix.of ![![a, b], ![c, d]]) * (Matrix.of ![![a, b], ![c, d]])ᵀ =
      Matrix.of ![![a * a + b * b, a * c + b * d], ![c * a + d * b, c * c + d * d]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mimoCapacity_fin_one (a : ℝ) :
    mimoCapacity (Matrix.of ![![a]]) 1 = (1 / 2) * Real.logb 2 (1 + a ^ 2) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![a]]
  have hle : mimoCapacity H 1 ≤ (1 / 2) * Real.logb 2 (1 + a ^ 2) := by
    have h := mimoCapacity_le_logb_det_one_add_smul H zero_le_one
    have hdet : (1 + (1 : ℝ) • (H * Hᵀ)).det = 1 + a ^ 2 := by
      rw [show H * Hᵀ = Matrix.of ![![a ^ 2]] from mul_transpose_of_fin_one a, Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, one_mul]
      rfl
    rwa [hdet] at h
  have hge : (1 / 2) * Real.logb 2 (1 + a ^ 2) ≤ mimoCapacity H 1 := by
    have h := logb_det_one_add_div_card_smul_le_mimoCapacity H zero_le_one
    have hdet : (1 + ((1 : ℝ) / Fintype.card (Fin 1)) • (H * Hᵀ)).det = 1 + a ^ 2 := by
      rw [show H * Hᵀ = Matrix.of ![![a ^ 2]] from mul_transpose_of_fin_one a, Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Fintype.card_fin, Nat.cast_one, div_one, one_mul]
      rfl
    rwa [hdet] at h
  exact le_antisymm hle hge

/-- Intended-domain non-vacuity witness: an explicit `n = 2` non-commuting MIMO diamond channel
(`H₁₃ H₁₃ᵀ` and `H₂₃ H₂₃ᵀ` do not commute) satisfying `0 < Δ`, `0 < mdfMacRate`, and the
Theorem 1 constant-gap bound. -/
theorem nonvacuous_diamond_fin_two :
    let ch : DiamondChannel 2 :=
      { H01 := Matrix.of ![![4, 1], ![0, 4]]
        H02 := Matrix.of ![![4, 0], ![1, 4]]
        H13 := Matrix.of ![![1, 1], ![0, 1]]
        H23 := Matrix.of ![![1, 0], ![1, 1]] }
    (ch.H13 * ch.H13ᵀ) * (ch.H23 * ch.H23ᵀ) ≠ (ch.H23 * ch.H23ᵀ) * (ch.H13 * ch.H13ᵀ) ∧
      0 < deltaParam ch ∧
      0 < mdfMacRate ch ∧
      cutSetCapacity ch - mdfMacRate ch < 2 * Real.logb 2 (Real.sqrt 8 * 2) := by
  dsimp only
  let ch : DiamondChannel 2 :=
    { H01 := Matrix.of ![![4, 1], ![0, 4]]
      H02 := Matrix.of ![![4, 0], ![1, 4]]
      H13 := Matrix.of ![![1, 1], ![0, 1]]
      H23 := Matrix.of ![![1, 0], ![1, 1]] }
  have hH01T : ch.H01 * ch.H01ᵀ = Matrix.of ![![17, 4], ![4, 16]] := by
    change Matrix.of ![![4, 1], ![0, 4]] * (Matrix.of ![![4, 1], ![0, 4]])ᵀ = _
    rw [mul_transpose_of_fin_two]; norm_num
  have hH02T : ch.H02 * ch.H02ᵀ = Matrix.of ![![16, 4], ![4, 17]] := by
    change Matrix.of ![![4, 0], ![1, 4]] * (Matrix.of ![![4, 0], ![1, 4]])ᵀ = _
    rw [mul_transpose_of_fin_two]; norm_num
  have hH13T : ch.H13 * ch.H13ᵀ = Matrix.of ![![2, 1], ![1, 1]] := by
    change Matrix.of ![![1, 1], ![0, 1]] * (Matrix.of ![![1, 1], ![0, 1]])ᵀ = _
    rw [mul_transpose_of_fin_two]; norm_num
  have hH23T : ch.H23 * ch.H23ᵀ = Matrix.of ![![1, 1], ![1, 2]] := by
    change Matrix.of ![![1, 0], ![1, 1]] * (Matrix.of ![![1, 0], ![1, 1]])ᵀ = _
    rw [mul_transpose_of_fin_two]; norm_num
  have hnc : (ch.H13 * ch.H13ᵀ) * (ch.H23 * ch.H23ᵀ) ≠
      (ch.H23 * ch.H23ᵀ) * (ch.H13 * ch.H13ᵀ) := by
    intro h
    rw [hH13T, hH23T] at h
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    change 2 * 1 + 1 * 2 = 1 * 1 + 1 * 1 at h01
    norm_num at h01
  have hC01 : (3 : ℝ) < C01 ch := by
    have h := logb_det_one_add_div_card_smul_le_mimoCapacity ch.H01 zero_le_one
    have hdet : (1 + ((1 : ℝ) / Fintype.card (Fin 2)) • (ch.H01 * ch.H01ᵀ)).det = 163 / 2 := by
      rw [hH01T, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
      change (1 + (1 : ℝ) / 2 * 17) * (1 + (1 : ℝ) / 2 * 16) -
        (0 + (1 : ℝ) / 2 * 4) * (0 + (1 : ℝ) / 2 * 4) = 163 / 2
      norm_num
    rw [hdet, ← C01_def ch] at h
    have hlog := logb_two_gt_of_pow_lt (k := 6) (by norm_num : (2 : ℝ) ^ 6 < 163 / 2)
    norm_num at hlog
    linarith
  have hC02 : (3 : ℝ) < C02 ch := by
    have h := logb_det_one_add_div_card_smul_le_mimoCapacity ch.H02 zero_le_one
    have hdet : (1 + ((1 : ℝ) / Fintype.card (Fin 2)) • (ch.H02 * ch.H02ᵀ)).det = 163 / 2 := by
      rw [hH02T, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
      change (1 + (1 : ℝ) / 2 * 16) * (1 + (1 : ℝ) / 2 * 17) -
        (0 + (1 : ℝ) / 2 * 4) * (0 + (1 : ℝ) / 2 * 4) = 163 / 2
      norm_num
    rw [hdet, ← C02_def ch] at h
    have hlog := logb_two_gt_of_pow_lt (k := 6) (by norm_num : (2 : ℝ) ^ 6 < 163 / 2)
    norm_num at hlog
    linarith
  have hC13_pos : 0 < C13 ch := by
    have h := logb_det_one_add_div_card_smul_le_mimoCapacity ch.H13 zero_le_one
    have hdet : (1 + ((1 : ℝ) / Fintype.card (Fin 2)) • (ch.H13 * ch.H13ᵀ)).det = 11 / 4 := by
      rw [hH13T, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
      change (1 + (1 : ℝ) / 2 * 2) * (1 + (1 : ℝ) / 2 * 1) -
        (0 + (1 : ℝ) / 2 * 1) * (0 + (1 : ℝ) / 2 * 1) = 11 / 4
      norm_num
    rw [hdet, ← C13_def ch] at h
    have hlog := logb_two_gt_of_pow_lt (k := 0) (by norm_num : (2 : ℝ) ^ 0 < 11 / 4)
    norm_num at hlog
    linarith
  have hC13 : C13 ch < 3 / 2 := by
    have h := mimoCapacity_le_logb_det_one_add_smul ch.H13 zero_le_one
    have hdet : (1 + (1 : ℝ) • (ch.H13 * ch.H13ᵀ)).det = 5 := by
      rw [hH13T, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, smul_eq_mul, one_mul]
      change (1 + 2) * (1 + 1) - (0 + 1) * (0 + 1) = 5
      norm_num
    rw [hdet, ← C13_def ch] at h
    have hlog := logb_two_lt_of_lt_pow (k := 3) (by norm_num) (by norm_num : (5 : ℝ) < 2 ^ 3)
    norm_num at hlog
    linarith
  have hC23 : C23 ch < 3 / 2 := by
    have h := mimoCapacity_le_logb_det_one_add_smul ch.H23 zero_le_one
    have hdet : (1 + (1 : ℝ) • (ch.H23 * ch.H23ᵀ)).det = 5 := by
      rw [hH23T, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, smul_eq_mul, one_mul]
      change (1 + 1) * (1 + 2) - (0 + 1) * (0 + 1) = 5
      norm_num
    rw [hdet, ← C23_def ch] at h
    have hlog := logb_two_lt_of_lt_pow (k := 3) (by norm_num) (by norm_num : (5 : ℝ) < 2 ^ 3)
    norm_num at hlog
    linarith
  have hΔ : 0 < deltaParam ch := by
    rw [deltaParam_def]
    have h13 : 0 ≤ C13 ch := C13_nonneg ch
    have h23 : 0 ≤ C23 ch := C23_nonneg ch
    nlinarith
  have hrate : 0 < mdfMacRate ch := by
    have h1 := R_macMdf1_le_mdfMacRate hΔ
    have hpos : 0 < R_macMdf1 ch := by
      rw [R_macMdf1_eq_op1 hΔ]
      have ht1_pos : 0 < t1_sol1 ch := by
        rw [t1_sol1_def]
        refine div_pos ?_ (Cden1_pos hΔ)
        have hmac : 0 ≤ Cmac1' ch - C13 ch := sub_nonneg.mpr (C13_le_Cmac1' ch)
        have h02_pos : 0 < C02 ch := by linarith
        nlinarith
      have ht2 := t2_sol1_nonneg hΔ
      have h01_pos : 0 < C01 ch := by linarith
      have h02_pos : 0 < C02 ch := by linarith
      nlinarith
    linarith
  have hgap := mdfMac_capacity_gap_lt (by norm_num : 1 ≤ 2) ch hΔ
  exact ⟨hnc, hΔ, hrate, by simpa using hgap⟩

/-- Counterexample to the literal `Γ'` typo on line 281 of `antony-isit16.tex`: for the `1 × 1`
channel `H₀₁ = 5, H₀₂ = 4, H₁₃ = 4, H₂₃ = 2`, we have `0 < Δ`, `Γ'_lit < 0` (selecting `R_up¹`),
yet `0 < Γ'` and `R_up¹ < cutSetCapacity`. -/
theorem errata_gammaPrimeLiteral_counterexample :
    let ch : DiamondChannel 1 :=
      { H01 := Matrix.of ![![5]]
        H02 := Matrix.of ![![4]]
        H13 := Matrix.of ![![4]]
        H23 := Matrix.of ![![2]] }
    0 < deltaParam ch ∧
      gammaPrimeLiteral ch < 0 ∧
      0 < gammaPrime ch ∧
      R_up1 ch < cutSetCapacity ch := by
  dsimp only
  let ch : DiamondChannel 1 :=
    { H01 := Matrix.of ![![5]]
      H02 := Matrix.of ![![4]]
      H13 := Matrix.of ![![4]]
      H23 := Matrix.of ![![2]] }
  have hC01_eq : C01 ch = (1 / 2) * Real.logb 2 26 := by
    rw [C01_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have hC02_eq : C02 ch = (1 / 2) * Real.logb 2 17 := by
    rw [C02_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have hC13_eq : C13 ch = (1 / 2) * Real.logb 2 17 := by
    rw [C13_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have hC23_eq : C23 ch = (1 / 2) * Real.logb 2 5 := by
    rw [C23_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have hC123_eq : C123 ch = (1 / 2) * Real.logb 2 41 := by
    have hle : C123 ch ≤ (1 / 2) * Real.logb 2 41 := by
      rw [C123_def]
      have h := mimoCapacity_le_logb_det_one_add_smul (H123 ch) zero_le_two
      have hdet : (1 + (2 : ℝ) • (H123 ch * (H123 ch)ᵀ)).det = 41 := by
        rw [H123_mul_transpose ch]
        have h13 : ch.H13 * ch.H13ᵀ = Matrix.of ![![(4 : ℝ) ^ 2]] := mul_transpose_of_fin_one 4
        have h23 : ch.H23 * ch.H23ᵀ = Matrix.of ![![(2 : ℝ) ^ 2]] := mul_transpose_of_fin_one 2
        rw [h13, h23, Matrix.det_fin_one]
        simp
        norm_num
      rwa [hdet] at h
    have hge : (1 / 2) * Real.logb 2 41 ≤ C123 ch := by
      let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
        Matrix.fromBlocks (Matrix.of ![![8 / 5]]) (Matrix.of ![![4 / 5]])
          (Matrix.of ![![4 / 5]]) (Matrix.of ![![2 / 5]])
      have hQ : Q ∈ spectraplexOf (Fin 1 ⊕ Fin 1) 2 := by
        rw [mem_spectraplexOf_iff]
        refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, ?_⟩
        · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Q]
        · intro x
          have hcalc : star x ⬝ᵥ (Q *ᵥ x) =
              (2 / 5 : ℝ) * (2 * x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 := by
            simp [Q, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
            ring
          rw [hcalc]
          positivity
        · simp [Q, Matrix.trace, Fintype.sum_sum_type]
          norm_num
      have hrate := mimoRateBits_le_mimoCapacity (H123 ch) hQ
      rw [mimoRateBits_def, ← C123_def ch] at hrate
      have hdet : (1 + H123 ch * Q * (H123 ch)ᵀ).det = 41 := by
        rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq,
          H123_def, Matrix.transpose_fromCols]
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.transpose_apply]
        change (1 : ℝ) + ((4 * (8 / 5) + 2 * (4 / 5)) * 4 + (4 * (4 / 5) + 2 * (2 / 5)) * 2) = 41
        norm_num
      rwa [hdet] at hrate
    exact le_antisymm hle hge
  have h02_lt_01 : C02 ch < C01 ch := by
    rw [hC02_eq, hC01_eq]
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 17)
      (by norm_num : (17 : ℝ) < 26)
    linarith
  have h23_lt_13 : C23 ch < C13 ch := by
    rw [hC23_eq, hC13_eq]
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (5 : ℝ) < 17)
    linarith
  have h23_lt_123 : C23 ch < C123 ch := by
    rw [hC23_eq, hC123_eq]
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (5 : ℝ) < 41)
    linarith
  have h123_lt_sum : C123 ch < C13 ch + C23 ch := by
    rw [hC123_eq, hC13_eq, hC23_eq]
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 41)
      (by norm_num : (41 : ℝ) < 17 * 5)
    rw [Real.logb_mul (by norm_num) (by norm_num)] at h
    linarith
  have hC02_gt : 2 < C02 ch := by
    rw [hC02_eq]
    have h := logb_two_gt_of_pow_lt (k := 4) (by norm_num : (2 : ℝ) ^ 4 < 17)
    norm_num at h
    linarith
  have hC01_lt : C01 ch < 5 / 2 := by
    rw [hC01_eq]
    have h := logb_two_lt_of_lt_pow (k := 5) (by norm_num) (by norm_num : (26 : ℝ) < 2 ^ 5)
    norm_num at h
    linarith
  have hC23_gt : 1 < C23 ch := by
    rw [hC23_eq]
    have h := logb_two_gt_of_pow_lt (k := 2) (by norm_num : (2 : ℝ) ^ 2 < 5)
    norm_num at h
    linarith
  have hC23_lt : C23 ch < 5 / 4 := by
    rw [hC23_eq]
    have hpow : Real.logb 2 5 = (1 / 2 : ℝ) * Real.logb 2 (5 ^ 2) := by
      rw [Real.logb_pow]; norm_num; ring
    have h := logb_two_lt_of_lt_pow (k := 5) (by norm_num) (by norm_num : (5 : ℝ) ^ 2 < 2 ^ 5)
    norm_num at h
    linarith
  have hC123_gt : 5 / 2 < C123 ch := by
    rw [hC123_eq]
    have h := logb_two_gt_of_pow_lt (k := 5) (by norm_num : (2 : ℝ) ^ 5 < 41)
    norm_num at h
    linarith
  have hC123_lt : C123 ch < 11 / 4 := by
    rw [hC123_eq]
    have hpow : Real.logb 2 41 = (1 / 2 : ℝ) * Real.logb 2 (41 ^ 2) := by
      rw [Real.logb_pow]; norm_num; ring
    have h := logb_two_lt_of_lt_pow (k := 11) (by norm_num) (by norm_num : (41 : ℝ) ^ 2 < 2 ^ 11)
    norm_num at h
    linarith
  have h01_pos : 0 < C01 ch := by linarith
  have h02_pos : 0 < C02 ch := by linarith
  have h13_pos : 0 < C13 ch := by rw [hC13_eq, ← hC02_eq]; linarith
  have h23_pos : 0 < C23 ch := by linarith
  have hΔ : 0 < deltaParam ch := by
    rw [deltaParam_def]
    nlinarith
  have hgpl : gammaPrimeLiteral ch < 0 := by
    rw [gammaPrimeLiteral_def]
    have h1 : C02 ch - C01 ch < 0 := sub_neg.mpr h02_lt_01
    have h2 : 0 < C123 ch - C23 ch := sub_pos.mpr h23_lt_123
    nlinarith
  have hgp : 0 < gammaPrime ch := by
    rw [gammaPrime_def, hC13_eq, ← hC02_eq]
    nlinarith
  have hδ0 : deltaExcess ch = 0 := by
    rw [deltaExcess_def]
    exact max_eq_right (by linarith)
  have hrup_lt : R_up1 ch < R_up2 ch := by
    have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
    have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
    have hden1 : 0 < (C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch) := by positivity
    have hden2 : 0 < (C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch) := by positivity
    have heq : R_up2 ch - R_up1 ch =
        (deltaParam ch * (C13 ch + C23 ch - C123 ch) * gammaPrime ch) /
          (((C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch)) *
            ((C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch))) := by
      rw [R_up1_def, R_up2_def, hδ0, gammaPrime_def, deltaParam_def]
      field_simp
      ring
    have hnum : 0 < deltaParam ch * (C13 ch + C23 ch - C123 ch) * gammaPrime ch :=
      mul_pos (mul_pos hΔ (sub_pos.mpr h123_lt_sum)) hgp
    have hpos_diff : 0 < R_up2 ch - R_up1 ch := by
      rw [heq]
      exact div_pos hnum (mul_pos hden1 hden2)
    linarith
  have hcs_ge : R_up2 ch ≤ cutSetCapacity ch := by
    have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
    have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
    have h13_nn : 0 ≤ C13 ch := h13_pos.le
    have h23_nn : 0 ≤ C23 ch := h23_pos.le
    let D2 := (C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch)
    have hD2 : 0 < D2 := by positivity
    let t1 := (C02 ch * (C123 ch - C23 ch) + C23 ch * C13 ch) / D2
    let t2 := (C23 ch * (C123 ch - C23 ch) + C23 ch * C01 ch) / D2
    let t3 := deltaParam ch / D2
    have ht1 : 0 ≤ t1 := by
      dsimp only [t1]
      exact div_nonneg (add_nonneg (mul_nonneg h02_pos.le (sub_nonneg.mpr h23_123))
        (mul_nonneg h23_nn h13_nn)) hD2.le
    have ht2 : 0 ≤ t2 := by
      dsimp only [t2]
      exact div_nonneg (add_nonneg (mul_nonneg h23_nn (sub_nonneg.mpr h23_123))
        (mul_nonneg h23_nn h01_pos.le)) hD2.le
    have ht3 : 0 ≤ t3 := div_nonneg hΔ.le hD2.le
    have hsum : t1 + t2 + t3 + 0 = 1 := by
      dsimp only [t1, t2, t3, D2]
      rw [deltaParam_def]
      field_simp
      ring
    have hv1 : t1 * C01 ch + t2 * C02 ch + 0 * C012 ch = R_up2 ch := by
      dsimp only [t1, t2, D2]
      rw [R_up2_def, hδ0, deltaParam_def]
      field_simp
      ring
    have hv3 : t1 * (C01 ch + C23 ch) + t3 * C23 ch + 0 * C01 ch = R_up2 ch := by
      dsimp only [t1, t3, D2]
      rw [R_up2_def, hδ0, deltaParam_def]
      field_simp
      ring
    have hv4 : t1 * C23 ch + t2 * C13 ch + t3 * C123 ch = R_up2 ch := by
      dsimp only [t1, t2, t3, D2]
      rw [R_up2_def, hδ0, deltaParam_def]
      field_simp
      ring
    have hv2 : R_up2 ch ≤ t2 * (C02 ch + C13 ch) + t3 * C13 ch + 0 * C02 ch := by
      have heq : (t2 * (C02 ch + C13 ch) + t3 * C13 ch + 0 * C02 ch) - R_up2 ch =
          (deltaParam ch * (C13 ch + C23 ch - C123 ch)) / D2 := by
        dsimp only [t2, t3, D2]
        rw [R_up2_def, hδ0, deltaParam_def]
        field_simp
        ring
      have hpos_diff : 0 ≤ (t2 * (C02 ch + C13 ch) + t3 * C13 ch + 0 * C02 ch) - R_up2 ch := by
        rw [heq]
        exact div_nonneg (mul_nonneg hΔ.le (sub_nonneg.mpr h123_lt_sum.le)) hD2.le
      linarith
    have hval : cutSetVal ch t1 t2 t3 0 = R_up2 ch := by
      rw [cutSetVal_def, hv1, hv3, hv4, min_self]
      exact min_eq_left (le_min hv2 le_rfl)
    exact hval ▸ cutSetVal_le_cutSetCapacity ch ht1 ht2 ht3 le_rfl hsum
  exact ⟨hΔ, hgpl, hgp, lt_of_lt_of_le hrup_lt hcs_ge⟩

/-- Literal printed numerator formula for `R_MAC-MDF¹` in Section III.B, Eq. (11) (line 322) of
`antony-isit16.tex` (with `C₀₂ - C₁₃` instead of `C₀₂ + C₁₃`). -/
def R_macMdf1Literal {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C01 ch * (C02 ch - C13 ch) * Cmac1' ch - C01 ch * C13 ch * C13 ch +
    C02 ch * C13 ch * C23 ch) / Cden1 ch

/-- Counterexample to the literal `R_MAC-MDF¹` sign typo in Section III.B, Eq. (11) (line 322) of
`antony-isit16.tex`: for the `1 × 1` channel `H₀₁ = 4, H₀₂ = 1, H₁₃ = 8, H₂₃ = 0`, we have `0 < Δ`
and positive LP schedule rate `t₁ C₀₁ + t₂ C₀₂ > 0`, whereas the literal printed expression
`R_macMdf1Literal` is strictly negative. -/
theorem errata_R_macMdf1_literal_counterexample :
    let ch : DiamondChannel 1 :=
      { H01 := Matrix.of ![![4]]
        H02 := Matrix.of ![![1]]
        H13 := Matrix.of ![![8]]
        H23 := Matrix.of ![![0]] }
    0 < deltaParam ch ∧
      R_macMdf1Literal ch < 0 ∧
      0 < t1_sol1 ch * C01 ch + t2_sol1 ch * C02 ch := by
  dsimp only
  let ch : DiamondChannel 1 :=
    { H01 := Matrix.of ![![4]]
      H02 := Matrix.of ![![1]]
      H13 := Matrix.of ![![8]]
      H23 := Matrix.of ![![0]] }
  have hC01_eq : C01 ch = (1 / 2) * Real.logb 2 17 := by
    rw [C01_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have hC02_eq : C02 ch = 1 / 2 := by
    rw [C02_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]
    norm_num [Real.logb_self_eq_one]
  have hC13_eq : C13 ch = (1 / 2) * Real.logb 2 65 := by
    rw [C13_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have hC23_eq : C23 ch = 0 := by
    rw [C23_def]; dsimp only [ch]; rw [mimoCapacity_fin_one]; norm_num
  have h01_pos : 0 < C01 ch := by
    rw [hC01_eq]
    have h := logb_two_gt_of_pow_lt (k := 0) (by norm_num : (2 : ℝ) ^ 0 < 17)
    norm_num at h
    linarith
  have hΔ : 0 < deltaParam ch := by
    rw [deltaParam_def, hC23_eq, mul_zero, sub_zero, hC02_eq]
    linarith
  have h13_gt_1 : 1 < C13 ch := by
    rw [hC13_eq]
    have h := logb_two_gt_of_pow_lt (k := 2) (by norm_num : (2 : ℝ) ^ 2 < 65)
    norm_num at h
    linarith
  have hmac_pos : 0 < Cmac1' ch := lt_of_lt_of_le (by linarith) (C13_le_Cmac1' ch)
  have hlit_neg : R_macMdf1Literal ch < 0 := by
    rw [R_macMdf1Literal]
    refine div_neg_of_neg_of_pos ?_ (Cden1_pos hΔ)
    rw [hC23_eq, hC02_eq]
    have hneg1 : C01 ch * (1 / 2 - C13 ch) * Cmac1' ch < 0 := by
      have : 1 / 2 - C13 ch < 0 := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h01_pos this) hmac_pos
    have hpos_sq : 0 < C01 ch * C13 ch * C13 ch := by positivity
    linarith
  have hpos_lp : 0 < t1_sol1 ch * C01 ch + t2_sol1 ch * C02 ch := by
    rw [← R_macMdf1_eq_op1 hΔ, R_macMdf1_def]
    refine div_pos ?_ (Cden1_pos hΔ)
    have h23 : 0 ≤ C23 ch := C23_nonneg ch
    have h02 : 0 < C02 ch := by rw [hC02_eq]; norm_num
    have hmac13 : 0 ≤ Cmac1' ch - C13 ch := sub_nonneg.mpr (C13_le_Cmac1' ch)
    have h13_pos : 0 < C13 ch := by linarith
    have ht1 : 0 < C01 ch * C02 ch * Cmac1' ch := by positivity
    have ht2 : 0 ≤ C01 ch * C13 ch * (Cmac1' ch - C13 ch) := by positivity
    have ht3 : 0 ≤ C02 ch * C13 ch * C23 ch := by positivity
    have hterm : C01 ch * (C02 ch + C13 ch) * Cmac1' ch - C01 ch * C13 ch * C13 ch +
        C02 ch * C13 ch * C23 ch =
        C01 ch * C02 ch * Cmac1' ch + C01 ch * C13 ch * (Cmac1' ch - C13 ch) +
          C02 ch * C13 ch * C23 ch := by ring
    linarith
  exact ⟨hΔ, hlit_neg, hpos_lp⟩

end

end

end Papers.arxiv_1602_01982
