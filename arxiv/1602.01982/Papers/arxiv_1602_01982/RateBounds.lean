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

public import Papers.arxiv_1602_01982.Defs

/-!
# Cut-Set Upper Bounds and MDF-MAC Linear Program Solutions

Formalization of Sections III.A and III.B of Mampilly and Bhashyam (`arXiv:1602.01982v1`):
dual upper bounds on the half-duplex cut-set capacity, Fourier–Motzkin elimination for the
MDF-MAC linear program, explicit one-step iterative waterfilling schedules and achievable rates,
and exact gap identities $\kappa_{\mathrm{MAC}}^1$ and $\kappa_{\mathrm{MAC}}^2$.

## Main declarations
- `deltaExcess`, `R_up1`, `R_up2`, `gammaPrime`, `gammaPrimeLiteral`, `cutSetUpperBound`:
  excess MAC cut parameter $\delta$, upper bounds $R_{up}^1$ and $R_{up}^2$, switching
  threshold $\Gamma'$, and piecewise upper bound `cutSetUpperBound`.
- `cutSetCapacity_le_R_up1`, `cutSetCapacity_le_R_up2`, `cutSetCapacity_le_cutSetUpperBound`:
  dual proofs that `cutSetCapacity ch ≤ cutSetUpperBound ch` whenever `0 < deltaParam ch`.
- `fmElim_iff`: equivalence between the 7-constraint MDF-MAC linear program in `(R1, R2)` and
  the 4-constraint Fourier–Motzkin reduced linear program.
- `Cden1`, `t1_sol1`, `t2_sol1`, `t3_sol1`, `R_macMdf1`, `R_macMdf1_le_mdfMacRate`:
  feasible MDF-MAC LP schedule and achievable rate for `(K₁₃, K'₂₃)`.
- `Cden2`, `t1_sol2`, `t2_sol2`, `t3_sol2`, `R_macMdf2`, `R_macMdf2_le_mdfMacRate`:
  feasible MDF-MAC LP schedule and achievable rate for `(K'₁₃, K₂₃)`.
- `kappaMac1`, `kappaMac2`, `kappaMac1_eq`, `kappaMac2_eq`, `kappaMac1_le`, `kappaMac2_le`:
  exact algebraic expressions and upper bounds for the gaps $R_{up}^i - R_{\mathrm{MAC-MDF}}^i$.

## Source correspondence
- Section III.A (`antony-isit16.tex`, lines 274–281, Eqs. (4)–(5)): upper bounds
  $R_{up}^1, R_{up}^2$, threshold $\Gamma'$, and $\delta = \max(C_{123} - (C_{13} + C_{23}), 0)$.
- Section III.B (`antony-isit16.tex`, lines 283–368, 400–412, Eqs. (6)–(13)): Fourier–Motzkin
  elimination, explicit LP solutions for `(K₁₃, K'₂₃)` and `(K'₁₃, K₂₃)`, and gap formulas
  Eqs. (12)–(13).

## Formalization notes
- `antony-isit16.tex`, Section III.A, line 281: the switching threshold is printed as
  `C₀₂[C₁₂₃ - C₂₃] - C₀₁[C₁₂₃ - C₂₃]`, repeating `C₂₃` in the second bracket instead of `C₁₃`.
  We use the mathematically valid threshold `gammaPrime` with `C₁₂₃ - C₁₃` in the second bracket
  (matching [BagMotKha14, Eq. (37)]) and record the literal printed formula as `gammaPrimeLiteral`.
- `antony-isit16.tex`, Section III.B, Eq. (11) (line 322) and unnumbered display at line 351: the
  first term in the numerator of `R_MAC-MDF¹` is printed as `C₀₁(C₀₂ - C₁₃)C'_MAC` instead of
  `C₀₁(C₀₂ + C₁₃)C'_MAC`, and symmetrically in `R_MAC-MDF²` as `C₀₂(C₀₁ - C₂₃)C'_MAC` instead of
  `C₀₂(C₀₁ + C₂₃)C'_MAC`.
- `antony-isit16.tex`, Section III.B, Eq. (11) (line 319) and line 325: minor print typos in the
  general-`C'₁₃` formulas (fixed here at `C'₁₃ = C₁₃`, where the general and specialized formulas
  agree).
-/

namespace Papers.arxiv_1602_01982

public section

noncomputable section

private lemma C01_C02_pos_of_deltaParam_pos {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) :
    0 < C01 ch ∧ 0 < C02 ch := by
  rw [deltaParam_def] at hΔ
  have h13_23 : 0 ≤ C13 ch * C23 ch := mul_nonneg (C13_nonneg ch) (C23_nonneg ch)
  have hprod : 0 < C01 ch * C02 ch := by linarith
  exact ⟨lt_of_le_of_ne (C01_nonneg ch) (fun h ↦ by simp [← h] at hprod),
    lt_of_le_of_ne (C02_nonneg ch) (fun h ↦ by simp [← h] at hprod)⟩

/-! ### Section III.A: Cut-Set Capacity Upper Bounds -/

/-- Excess MAC sum-cut parameter `δ = max (C₁₂₃ - (C₁₃ + C₂₃)) 0`. -/
def deltaExcess {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  max (C123 ch - (C13 ch + C23 ch)) 0

theorem deltaExcess_def {n : ℕ} (ch : DiamondChannel n) :
    deltaExcess ch = max (C123 ch - (C13 ch + C23 ch)) 0 := by
  unfold deltaExcess; rfl

theorem deltaExcess_nonneg {n : ℕ} (ch : DiamondChannel n) : 0 ≤ deltaExcess ch := by
  rw [deltaExcess_def]
  exact le_max_right _ _

theorem C123_le_C13_add_C23_add_deltaExcess {n : ℕ} (ch : DiamondChannel n) :
    C123 ch ≤ C13 ch + C23 ch + deltaExcess ch := by
  rw [deltaExcess_def]
  linarith [le_max_left (C123 ch - (C13 ch + C23 ch)) 0]

/-- First cut-set upper bound `R_up¹` (Eq. (4), active when `Γ' ≤ 0`). -/
def R_up1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C01 ch * (C02 ch + C13 ch)) / (C01 ch + C13 ch) +
    (-C02 ch * deltaParam ch) / ((C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch)) +
    deltaExcess ch

theorem R_up1_def {n : ℕ} (ch : DiamondChannel n) :
    R_up1 ch =
      (C01 ch * (C02 ch + C13 ch)) / (C01 ch + C13 ch) +
        (-C02 ch * deltaParam ch) / ((C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch)) +
        deltaExcess ch := by
  unfold R_up1; rfl

/-- Second cut-set upper bound `R_up²` (Eq. (5), active when `Γ' > 0`). -/
def R_up2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C02 ch * (C01 ch + C23 ch)) / (C02 ch + C23 ch) +
    (-C01 ch * deltaParam ch) / ((C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch)) +
    deltaExcess ch

theorem R_up2_def {n : ℕ} (ch : DiamondChannel n) :
    R_up2 ch =
      (C02 ch * (C01 ch + C23 ch)) / (C02 ch + C23 ch) +
        (-C01 ch * deltaParam ch) / ((C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch)) +
        deltaExcess ch := by
  unfold R_up2; rfl

/-- Corrected switching threshold `Γ' = C₀₂(C₁₂₃ - C₂₃) - C₀₁(C₁₂₃ - C₁₃)`. -/
def gammaPrime {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  C02 ch * (C123 ch - C23 ch) - C01 ch * (C123 ch - C13 ch)

theorem gammaPrime_def {n : ℕ} (ch : DiamondChannel n) :
    gammaPrime ch = C02 ch * (C123 ch - C23 ch) - C01 ch * (C123 ch - C13 ch) := by
  unfold gammaPrime; rfl

/-- Literal switching threshold printed on line 281 of `antony-isit16.tex` (with `C₂₃` repeated
in the second bracket). -/
def gammaPrimeLiteral {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  C02 ch * (C123 ch - C23 ch) - C01 ch * (C123 ch - C23 ch)

theorem gammaPrimeLiteral_def {n : ℕ} (ch : DiamondChannel n) :
    gammaPrimeLiteral ch = C02 ch * (C123 ch - C23 ch) - C01 ch * (C123 ch - C23 ch) := by
  unfold gammaPrimeLiteral; rfl

/-- Piecewise cut-set capacity upper bound `if Γ' ≤ 0 then R_up¹ else R_up²`. -/
def cutSetUpperBound {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  if gammaPrime ch ≤ 0 then R_up1 ch else R_up2 ch

theorem cutSetUpperBound_def {n : ℕ} (ch : DiamondChannel n) :
    cutSetUpperBound ch = if gammaPrime ch ≤ 0 then R_up1 ch else R_up2 ch := by
  unfold cutSetUpperBound; rfl

private lemma cutSetVal_le_common_add_deltaExcess {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hgt : C13 ch + C23 ch < C123 ch)
    {t1 t2 t3 t4 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hsum : t1 + t2 + t3 + t4 = 1) :
    cutSetVal ch t1 t2 t3 t4 ≤
      (C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
        deltaExcess ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have h01_13 : 0 < C01 ch + C13 ch := by linarith
  have h02_23 : 0 < C02 ch + C23 ch := by linarith
  have hD : 0 < (C01 ch + C13 ch) * (C02 ch + C23 ch) := mul_pos h01_13 h02_23
  let D := (C01 ch + C13 ch) * (C02 ch + C23 ch)
  let μ2 := C23 ch / (C02 ch + C23 ch)
  let μ3 := C13 ch / (C01 ch + C13 ch)
  let μ4 := deltaParam ch / D
  have hμ2 : 0 ≤ μ2 := div_nonneg h23 h02_23.le
  have hμ3 : 0 ≤ μ3 := div_nonneg h13 h01_13.le
  have hμ4 : 0 ≤ μ4 := div_nonneg hΔ.le hD.le
  have hμ_sum : μ2 + μ3 + μ4 = 1 := by
    dsimp only [D, μ2, μ3, μ4]
    rw [deltaParam_def]
    field_simp
    ring
  have hμ4_le : μ4 ≤ 1 := by linarith
  have hδ : deltaExcess ch = C123 ch - (C13 ch + C23 ch) := by
    rw [deltaExcess_def]
    exact max_eq_left (by linarith)
  let R := cutSetVal ch t1 t2 t3 t4
  have hR2 : R ≤ t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch := by
    dsimp only [R]
    rw [cutSetVal_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R ≤ t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch := by
    dsimp only [R]
    rw [cutSetVal_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR4 : R ≤ t1 * C23 ch + t2 * C13 ch + t3 * C123 ch := by
    dsimp only [R]
    rw [cutSetVal_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let V := (C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch)
  have hc1 : μ3 * (C01 ch + C23 ch) + μ4 * C23 ch = V := by
    dsimp only [D, μ3, μ4, V]
    rw [deltaParam_def]
    field_simp
    ring
  have hc2 : μ2 * (C02 ch + C13 ch) + μ4 * C13 ch = V := by
    dsimp only [D, μ2, μ4, V]
    rw [deltaParam_def]
    field_simp
    ring
  have hc3 : μ2 * C13 ch + μ3 * C23 ch + μ4 * C123 ch = V + μ4 * deltaExcess ch := by
    dsimp only [D, μ2, μ3, μ4, V]
    rw [hδ, deltaParam_def]
    field_simp
    ring
  have hc4 : μ2 * C02 ch + μ3 * C01 ch = V := by
    dsimp only [μ2, μ3, V]
    field_simp
    ring
  have ht3_le : t3 ≤ 1 := by linarith
  have hcomb : R ≤
      μ2 * (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch) +
        μ3 * (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch) +
        μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) := by
    calc R = (μ2 + μ3 + μ4) * R := by rw [hμ_sum, one_mul]
      _ = μ2 * R + μ3 * R + μ4 * R := by ring
      _ ≤ _ := by gcongr
  have hlin :
      μ2 * (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch) +
          μ3 * (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch) +
          μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) =
        t1 * (μ3 * (C01 ch + C23 ch) + μ4 * C23 ch) +
          t2 * (μ2 * (C02 ch + C13 ch) + μ4 * C13 ch) +
          t3 * (μ2 * C13 ch + μ3 * C23 ch + μ4 * C123 ch) +
          t4 * (μ2 * C02 ch + μ3 * C01 ch) := by
    ring
  have hmul_le : t3 * μ4 * deltaExcess ch ≤ deltaExcess ch := by
    have h1 : t3 * μ4 ≤ 1 := by nlinarith
    have hδ_nonneg : 0 ≤ deltaExcess ch := deltaExcess_nonneg ch
    nlinarith
  calc R ≤ μ2 * (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch) +
          μ3 * (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch) +
          μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) := hcomb
    _ = t1 * (μ3 * (C01 ch + C23 ch) + μ4 * C23 ch) +
          t2 * (μ2 * (C02 ch + C13 ch) + μ4 * C13 ch) +
          t3 * (μ2 * C13 ch + μ3 * C23 ch + μ4 * C123 ch) +
          t4 * (μ2 * C02 ch + μ3 * C01 ch) := hlin
    _ = t1 * V + t2 * V + t3 * (V + μ4 * deltaExcess ch) + t4 * V := by
        rw [hc1, hc2, hc3, hc4]
    _ = (t1 + t2 + t3 + t4) * V + t3 * μ4 * deltaExcess ch := by ring
    _ = V + t3 * μ4 * deltaExcess ch := by rw [hsum, one_mul]
    _ ≤ V + deltaExcess ch := by linarith

private lemma common_add_deltaExcess_le_R_up1 {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hgt : C13 ch + C23 ch < C123 ch) :
    (C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
        deltaExcess ch ≤ R_up1 ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
  have h01_13 : 0 < C01 ch + C13 ch := by linarith
  have h02_23 : 0 < C02 ch + C23 ch := by linarith
  have hM02 : 0 < C123 ch - C13 ch + C02 ch := by linarith
  have hnum : 0 ≤ C02 ch * deltaParam ch * (C123 ch - (C13 ch + C23 ch)) := by
    have hdiff : 0 ≤ C123 ch - (C13 ch + C23 ch) := by linarith
    positivity
  have hden : 0 < (C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch) * (C02 ch + C23 ch) := by
    positivity
  have heq :
      R_up1 ch -
          ((C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
            deltaExcess ch) =
        (C02 ch * deltaParam ch * (C123 ch - (C13 ch + C23 ch))) /
          ((C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch) * (C02 ch + C23 ch)) := by
    rw [R_up1_def, deltaParam_def]
    field_simp
    ring
  have hnonneg : 0 ≤
      R_up1 ch -
        ((C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
          deltaExcess ch) := by
    rw [heq]
    exact div_nonneg hnum hden.le
  linarith

private lemma common_add_deltaExcess_le_R_up2 {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hgt : C13 ch + C23 ch < C123 ch) :
    (C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
        deltaExcess ch ≤ R_up2 ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
  have h01_13 : 0 < C01 ch + C13 ch := by linarith
  have h02_23 : 0 < C02 ch + C23 ch := by linarith
  have hM01 : 0 < C123 ch - C23 ch + C01 ch := by linarith
  have hnum : 0 ≤ C01 ch * deltaParam ch * (C123 ch - (C13 ch + C23 ch)) := by
    have hdiff : 0 ≤ C123 ch - (C13 ch + C23 ch) := by linarith
    positivity
  have hden : 0 < (C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch) * (C01 ch + C13 ch) := by
    positivity
  have heq :
      R_up2 ch -
          ((C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
            deltaExcess ch) =
        (C01 ch * deltaParam ch * (C123 ch - (C13 ch + C23 ch))) /
          ((C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch) * (C01 ch + C13 ch)) := by
    rw [R_up2_def, deltaParam_def]
    field_simp
    ring
  have hnonneg : 0 ≤
      R_up2 ch -
        ((C01 ch * C13 ch) / (C01 ch + C13 ch) + (C02 ch * C23 ch) / (C02 ch + C23 ch) +
          deltaExcess ch) := by
    rw [heq]
    exact div_nonneg hnum hden.le
  linarith

private lemma cutSetVal_le_R_up1 {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hΓ : gammaPrime ch ≤ 0)
    {t1 t2 t3 t4 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hsum : t1 + t2 + t3 + t4 = 1) :
    cutSetVal ch t1 t2 t3 t4 ≤ R_up1 ch := by
  by_cases hcase : C123 ch ≤ C13 ch + C23 ch
  · obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
    have h13 : 0 ≤ C13 ch := C13_nonneg ch
    have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
    have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
    have h01_13 : 0 < C01 ch + C13 ch := by linarith
    have hM02 : 0 < C123 ch - C13 ch + C02 ch := by linarith
    let D := (C123 ch - C13 ch + C02 ch) * (C01 ch + C13 ch)
    have hD : 0 < D := mul_pos hM02 h01_13
    let μ1 := (C13 ch * (C123 ch - C13 ch) + C02 ch * (C123 ch - C23 ch)) / D
    let μ2 := (-gammaPrime ch) / D
    let μ4 := (C02 ch * (C01 ch + C13 ch)) / D
    have hμ1 : 0 ≤ μ1 := by
      refine div_nonneg (add_nonneg ?_ ?_) hD.le
      · exact mul_nonneg h13 (sub_nonneg.mpr h13_123)
      · exact mul_nonneg hC02.le (sub_nonneg.mpr h23_123)
    have hμ2 : 0 ≤ μ2 := div_nonneg (neg_nonneg.mpr hΓ) hD.le
    have hμ4 : 0 ≤ μ4 := div_nonneg (mul_nonneg hC02.le h01_13.le) hD.le
    have hμ_sum : μ1 + μ2 + μ4 = 1 := by
      dsimp only [D, μ1, μ2, μ4]
      rw [gammaPrime_def]
      field_simp
      ring
    have hδ : deltaExcess ch = 0 := by
      rw [deltaExcess_def]
      exact max_eq_right (by linarith)
    let R := cutSetVal ch t1 t2 t3 t4
    have hR1 : R ≤ t1 * C01 ch + t2 * C02 ch + t4 * (C01 ch + C02 ch) := by
      have hmin : R ≤ t1 * C01 ch + t2 * C02 ch + t4 * C012 ch := by
        dsimp only [R]
        rw [cutSetVal_def]
        exact min_le_left _ _
      have h012 : t4 * C012 ch ≤ t4 * (C01 ch + C02 ch) :=
        mul_le_mul_of_nonneg_left (C012_le_C01_add_C02 ch) ht4
      linarith
    have hR2 : R ≤ t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch := by
      dsimp only [R]
      rw [cutSetVal_def]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hR4 : R ≤ t1 * C23 ch + t2 * C13 ch + t3 * C123 ch := by
      dsimp only [R]
      rw [cutSetVal_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc1 : μ1 * C01 ch + μ4 * C23 ch = R_up1 ch := by
      dsimp only [D, μ1, μ4]
      rw [R_up1_def, hδ, deltaParam_def]
      field_simp
      ring
    have hc2 : μ1 * C02 ch + μ2 * (C02 ch + C13 ch) + μ4 * C13 ch = R_up1 ch := by
      dsimp only [D, μ1, μ2, μ4]
      rw [R_up1_def, hδ, gammaPrime_def, deltaParam_def]
      field_simp
      ring
    have hc3 : μ2 * C13 ch + μ4 * C123 ch = R_up1 ch := by
      dsimp only [D, μ2, μ4]
      rw [R_up1_def, hδ, gammaPrime_def, deltaParam_def]
      field_simp
      ring
    have hc4 : μ1 * (C01 ch + C02 ch) + μ2 * C02 ch ≤ R_up1 ch := by
      have heq : R_up1 ch - (μ1 * (C01 ch + C02 ch) + μ2 * C02 ch) =
          (C02 ch * (C01 ch + C13 ch) * (C13 ch + C23 ch - C123 ch)) / D := by
        dsimp only [D, μ1, μ2]
        rw [R_up1_def, hδ, gammaPrime_def, deltaParam_def]
        field_simp
        ring
      have hdiff : 0 ≤ C13 ch + C23 ch - C123 ch := by linarith
      have hnonneg : 0 ≤ R_up1 ch - (μ1 * (C01 ch + C02 ch) + μ2 * C02 ch) := by
        rw [heq]
        positivity
      linarith
    have hcomb : R ≤
        μ1 * (t1 * C01 ch + t2 * C02 ch + t4 * (C01 ch + C02 ch)) +
          μ2 * (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch) +
          μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) := by
      calc R = (μ1 + μ2 + μ4) * R := by rw [hμ_sum, one_mul]
        _ = μ1 * R + μ2 * R + μ4 * R := by ring
        _ ≤ _ := by gcongr
    have hlin :
        μ1 * (t1 * C01 ch + t2 * C02 ch + t4 * (C01 ch + C02 ch)) +
            μ2 * (t2 * (C02 ch + C13 ch) + t3 * C13 ch + t4 * C02 ch) +
            μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) =
          t1 * (μ1 * C01 ch + μ4 * C23 ch) +
            t2 * (μ1 * C02 ch + μ2 * (C02 ch + C13 ch) + μ4 * C13 ch) +
            t3 * (μ2 * C13 ch + μ4 * C123 ch) +
            t4 * (μ1 * (C01 ch + C02 ch) + μ2 * C02 ch) := by
      ring
    calc R ≤ t1 * R_up1 ch + t2 * R_up1 ch + t3 * R_up1 ch + t4 * R_up1 ch := by
          have h4 : t4 * (μ1 * (C01 ch + C02 ch) + μ2 * C02 ch) ≤ t4 * R_up1 ch :=
            mul_le_mul_of_nonneg_left hc4 ht4
          rw [hlin, hc1, hc2, hc3] at hcomb
          linarith
      _ = (t1 + t2 + t3 + t4) * R_up1 ch := by ring
      _ = R_up1 ch := by rw [hsum, one_mul]
  · have hgt : C13 ch + C23 ch < C123 ch := lt_of_not_ge hcase
    exact (cutSetVal_le_common_add_deltaExcess hΔ hgt ht1 ht2 ht3 ht4 hsum).trans
      (common_add_deltaExcess_le_R_up1 hΔ hgt)

private lemma cutSetVal_le_R_up2 {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hΓ : 0 ≤ gammaPrime ch)
    {t1 t2 t3 t4 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hsum : t1 + t2 + t3 + t4 = 1) :
    cutSetVal ch t1 t2 t3 t4 ≤ R_up2 ch := by
  by_cases hcase : C123 ch ≤ C13 ch + C23 ch
  · obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
    have h23 : 0 ≤ C23 ch := C23_nonneg ch
    have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
    have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
    have h02_23 : 0 < C02 ch + C23 ch := by linarith
    have hM01 : 0 < C123 ch - C23 ch + C01 ch := by linarith
    let D := (C123 ch - C23 ch + C01 ch) * (C02 ch + C23 ch)
    have hD : 0 < D := mul_pos hM01 h02_23
    let μ1 := (C23 ch * (C123 ch - C23 ch) + C01 ch * (C123 ch - C13 ch)) / D
    let μ3 := gammaPrime ch / D
    let μ4 := (C01 ch * (C02 ch + C23 ch)) / D
    have hμ1 : 0 ≤ μ1 := by
      refine div_nonneg (add_nonneg ?_ ?_) hD.le
      · exact mul_nonneg h23 (sub_nonneg.mpr h23_123)
      · exact mul_nonneg hC01.le (sub_nonneg.mpr h13_123)
    have hμ3 : 0 ≤ μ3 := div_nonneg hΓ hD.le
    have hμ4 : 0 ≤ μ4 := div_nonneg (mul_nonneg hC01.le h02_23.le) hD.le
    have hμ_sum : μ1 + μ3 + μ4 = 1 := by
      dsimp only [D, μ1, μ3, μ4]
      rw [gammaPrime_def]
      field_simp
      ring
    have hδ : deltaExcess ch = 0 := by
      rw [deltaExcess_def]
      exact max_eq_right (by linarith)
    let R := cutSetVal ch t1 t2 t3 t4
    have hR1 : R ≤ t1 * C01 ch + t2 * C02 ch + t4 * (C01 ch + C02 ch) := by
      have hmin : R ≤ t1 * C01 ch + t2 * C02 ch + t4 * C012 ch := by
        dsimp only [R]
        rw [cutSetVal_def]
        exact min_le_left _ _
      have h012 : t4 * C012 ch ≤ t4 * (C01 ch + C02 ch) :=
        mul_le_mul_of_nonneg_left (C012_le_C01_add_C02 ch) ht4
      linarith
    have hR3 : R ≤ t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch := by
      dsimp only [R]
      rw [cutSetVal_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hR4 : R ≤ t1 * C23 ch + t2 * C13 ch + t3 * C123 ch := by
      dsimp only [R]
      rw [cutSetVal_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc1 : μ1 * C01 ch + μ3 * (C01 ch + C23 ch) + μ4 * C23 ch = R_up2 ch := by
      dsimp only [D, μ1, μ3, μ4]
      rw [R_up2_def, hδ, gammaPrime_def, deltaParam_def]
      field_simp
      ring
    have hc2 : μ1 * C02 ch + μ4 * C13 ch = R_up2 ch := by
      dsimp only [D, μ1, μ4]
      rw [R_up2_def, hδ, deltaParam_def]
      field_simp
      ring
    have hc3 : μ3 * C23 ch + μ4 * C123 ch = R_up2 ch := by
      dsimp only [D, μ3, μ4]
      rw [R_up2_def, hδ, gammaPrime_def, deltaParam_def]
      field_simp
      ring
    have hc4 : μ1 * (C01 ch + C02 ch) + μ3 * C01 ch ≤ R_up2 ch := by
      have heq : R_up2 ch - (μ1 * (C01 ch + C02 ch) + μ3 * C01 ch) =
          (C01 ch * (C02 ch + C23 ch) * (C13 ch + C23 ch - C123 ch)) / D := by
        dsimp only [D, μ1, μ3]
        rw [R_up2_def, hδ, gammaPrime_def, deltaParam_def]
        field_simp
        ring
      have hdiff : 0 ≤ C13 ch + C23 ch - C123 ch := by linarith
      have hnonneg : 0 ≤ R_up2 ch - (μ1 * (C01 ch + C02 ch) + μ3 * C01 ch) := by
        rw [heq]
        positivity
      linarith
    have hcomb : R ≤
        μ1 * (t1 * C01 ch + t2 * C02 ch + t4 * (C01 ch + C02 ch)) +
          μ3 * (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch) +
          μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) := by
      calc R = (μ1 + μ3 + μ4) * R := by rw [hμ_sum, one_mul]
        _ = μ1 * R + μ3 * R + μ4 * R := by ring
        _ ≤ _ := by gcongr
    have hlin :
        μ1 * (t1 * C01 ch + t2 * C02 ch + t4 * (C01 ch + C02 ch)) +
            μ3 * (t1 * (C01 ch + C23 ch) + t3 * C23 ch + t4 * C01 ch) +
            μ4 * (t1 * C23 ch + t2 * C13 ch + t3 * C123 ch) =
          t1 * (μ1 * C01 ch + μ3 * (C01 ch + C23 ch) + μ4 * C23 ch) +
            t2 * (μ1 * C02 ch + μ4 * C13 ch) +
            t3 * (μ3 * C23 ch + μ4 * C123 ch) +
            t4 * (μ1 * (C01 ch + C02 ch) + μ3 * C01 ch) := by
      ring
    calc R ≤ t1 * R_up2 ch + t2 * R_up2 ch + t3 * R_up2 ch + t4 * R_up2 ch := by
          have h4 : t4 * (μ1 * (C01 ch + C02 ch) + μ3 * C01 ch) ≤ t4 * R_up2 ch :=
            mul_le_mul_of_nonneg_left hc4 ht4
          rw [hlin, hc1, hc2, hc3] at hcomb
          linarith
      _ = (t1 + t2 + t3 + t4) * R_up2 ch := by ring
      _ = R_up2 ch := by rw [hsum, one_mul]
  · have hgt : C13 ch + C23 ch < C123 ch := lt_of_not_ge hcase
    exact (cutSetVal_le_common_add_deltaExcess hΔ hgt ht1 ht2 ht3 ht4 hsum).trans
      (common_add_deltaExcess_le_R_up2 hΔ hgt)

/-- When `0 < Δ` and `Γ' ≤ 0`, the half-duplex cut-set capacity satisfies `C_CS ≤ R_up¹`. -/
theorem cutSetCapacity_le_R_up1 {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hΓ : gammaPrime ch ≤ 0) :
    cutSetCapacity ch ≤ R_up1 ch := by
  rw [cutSetCapacity_def]
  refine csSup_le ⟨cutSetVal ch 1 0 0 0, 1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl,
    by norm_num, rfl⟩ ?_
  rintro _ ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, hsum, rfl⟩
  exact cutSetVal_le_R_up1 hΔ hΓ ht1 ht2 ht3 ht4 hsum

/-- When `0 < Δ` and `0 ≤ Γ'`, the half-duplex cut-set capacity satisfies `C_CS ≤ R_up²`. -/
theorem cutSetCapacity_le_R_up2 {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) (hΓ : 0 ≤ gammaPrime ch) :
    cutSetCapacity ch ≤ R_up2 ch := by
  rw [cutSetCapacity_def]
  refine csSup_le ⟨cutSetVal ch 1 0 0 0, 1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl,
    by norm_num, rfl⟩ ?_
  rintro _ ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, hsum, rfl⟩
  exact cutSetVal_le_R_up2 hΔ hΓ ht1 ht2 ht3 ht4 hsum

/-- When `0 < Δ`, the half-duplex cut-set capacity satisfies `C_CS ≤ cutSetUpperBound`. -/
theorem cutSetCapacity_le_cutSetUpperBound {n : ℕ} (ch : DiamondChannel n)
    (hΔ : 0 < deltaParam ch) :
    cutSetCapacity ch ≤ cutSetUpperBound ch := by
  rw [cutSetUpperBound_def]
  split_ifs with hΓ
  · exact cutSetCapacity_le_R_up1 hΔ hΓ
  · exact cutSetCapacity_le_R_up2 hΔ (not_le.mp hΓ).le

/-! ### Section III.B: Fourier–Motzkin Elimination and MDF-MAC LP Solutions -/

/-- Equivalence between the 7-constraint MDF-MAC linear program (Section III.B, lines 289–302) with
MAC rate pair `(R₁, R₂)` and the 4-constraint Fourier–Motzkin eliminated linear program
(Eqs. (6)–(9)) when `0 ≤ t₃` and `C'_MAC ≤ C'₁₃ + C'₂₃`. -/
theorem fmElim_iff {C01 C02 C13 C23 C13' C23' Cmac' t1 t2 t3 R : ℝ}
    (ht3 : 0 ≤ t3) (hmac : Cmac' ≤ C13' + C23') :
    (∃ R1 R2 : ℝ,
      R ≤ t1 * C01 + t2 * C02 ∧
      R ≤ t2 * (C02 + C13) + R1 ∧
      R ≤ t1 * (C01 + C23) + R2 ∧
      R ≤ t1 * C23 + t2 * C13 + R1 + R2 ∧
      R1 ≤ t3 * C13' ∧
      R2 ≤ t3 * C23' ∧
      R1 + R2 ≤ t3 * Cmac') ↔
    (R ≤ t1 * C01 + t2 * C02 ∧
      R ≤ t2 * (C02 + C13) + t3 * C13' ∧
      R ≤ t1 * (C01 + C23) + t3 * C23' ∧
      R ≤ t1 * C23 + t2 * C13 + t3 * Cmac') := by
  constructor
  · rintro ⟨R1, R2, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    let L1 := R - t2 * (C02 + C13)
    let L2 := R - t1 * (C01 + C23)
    let L12 := R - (t1 * C23 + t2 * C13)
    let U1 := t3 * C13'
    let U2 := t3 * C23'
    let U12 := t3 * Cmac'
    let R1 := min U1 (U12 - L2)
    let R2 := min U2 (U12 - R1)
    have hU : U12 ≤ U1 + U2 := by
      dsimp only [U1, U2, U12]
      nlinarith
    have hL12 : L1 + L2 ≤ U12 := by
      dsimp only [L1, L2, U12]
      linarith
    refine ⟨R1, R2, h1, ?_, ?_, ?_, min_le_left _ _, min_le_left _ _, ?_⟩
    · have hL1 : L1 ≤ R1 := le_min (by dsimp only [L1, U1]; linarith) (by linarith)
      dsimp only [L1] at hL1
      linarith
    · have hL2 : L2 ≤ R2 := le_min (by dsimp only [L2, U2]; linarith) (by
        have hR1 : R1 ≤ U12 - L2 := min_le_right _ _
        linarith)
      dsimp only [L2] at hL2
      linarith
    · have hL12_le : L12 ≤ R1 + R2 := by
        have hL12_U12 : L12 ≤ U12 := by dsimp only [L12, U12]; linarith
        have hL2_U2 : L2 ≤ U2 := by dsimp only [L2, U2]; linarith
        have hL12_U : L12 ≤ R1 + U2 := by
          dsimp only [R1]
          rcases le_total U1 (U12 - L2) with hmin1 | hmin1
          · rw [min_eq_left hmin1]; linarith
          · rw [min_eq_right hmin1]; linarith
        dsimp only [R2]
        rcases le_total U2 (U12 - R1) with hmin2 | hmin2
        · rw [min_eq_left hmin2]; exact hL12_U
        · rw [min_eq_right hmin2]; linarith
      dsimp only [L12] at hL12_le
      linarith
    · have hR2 : R2 ≤ U12 - R1 := min_le_right _ _
      linarith

/-- Denominator `C_den` (line 325) for the `(K₁₃, K'₂₃)` LP solution. -/
def Cden1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (Cmac1' ch - C13 ch + C02 ch) * (C01 ch + C13 ch)

theorem Cden1_def {n : ℕ} (ch : DiamondChannel n) :
    Cden1 ch = (Cmac1' ch - C13 ch + C02 ch) * (C01 ch + C13 ch) := by
  unfold Cden1; rfl

theorem Cden1_pos {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 < Cden1 ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have hmac : C13 ch ≤ Cmac1' ch := C13_le_Cmac1' ch
  rw [Cden1_def]
  exact mul_pos (by linarith) (by linarith)

/-- Time-sharing fraction `t₁` (Eq. (11), line 319) for `(K₁₃, K'₂₃)`. -/
def t1_sol1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C13 ch * (Cmac1' ch - C13 ch) + C13 ch * C02 ch) / Cden1 ch

theorem t1_sol1_def {n : ℕ} (ch : DiamondChannel n) :
    t1_sol1 ch = (C13 ch * (Cmac1' ch - C13 ch) + C13 ch * C02 ch) / Cden1 ch := by
  unfold t1_sol1; rfl

/-- Time-sharing fraction `t₂` (Eq. (11), line 320) for `(K₁₃, K'₂₃)`. -/
def t2_sol1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C01 ch * (Cmac1' ch - C13 ch) + C13 ch * C23 ch) / Cden1 ch

theorem t2_sol1_def {n : ℕ} (ch : DiamondChannel n) :
    t2_sol1 ch = (C01 ch * (Cmac1' ch - C13 ch) + C13 ch * C23 ch) / Cden1 ch := by
  unfold t2_sol1; rfl

/-- Time-sharing fraction `t₃` (Eq. (11), line 321) for `(K₁₃, K'₂₃)`. -/
def t3_sol1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  deltaParam ch / Cden1 ch

theorem t3_sol1_def {n : ℕ} (ch : DiamondChannel n) :
    t3_sol1 ch = deltaParam ch / Cden1 ch := by
  unfold t3_sol1; rfl

/-- Achievable MDF-MAC LP rate `R_MAC-MDF¹` (corrected Eq. (11), line 322) for `(K₁₃, K'₂₃)`. -/
def R_macMdf1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C01 ch * (C02 ch + C13 ch) * Cmac1' ch - C01 ch * C13 ch * C13 ch +
    C02 ch * C13 ch * C23 ch) / Cden1 ch

theorem R_macMdf1_def {n : ℕ} (ch : DiamondChannel n) :
    R_macMdf1 ch =
      (C01 ch * (C02 ch + C13 ch) * Cmac1' ch - C01 ch * C13 ch * C13 ch +
        C02 ch * C13 ch * C23 ch) / Cden1 ch := by
  unfold R_macMdf1; rfl

theorem t1_sol1_nonneg {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 ≤ t1_sol1 ch := by
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h02 : 0 ≤ C02 ch := C02_nonneg ch
  have hmac : 0 ≤ Cmac1' ch - C13 ch := sub_nonneg.mpr (C13_le_Cmac1' ch)
  rw [t1_sol1_def]
  exact div_nonneg (add_nonneg (mul_nonneg h13 hmac) (mul_nonneg h13 h02)) (Cden1_pos hΔ).le

theorem t2_sol1_nonneg {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 ≤ t2_sol1 ch := by
  have h01 : 0 ≤ C01 ch := C01_nonneg ch
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have hmac : 0 ≤ Cmac1' ch - C13 ch := sub_nonneg.mpr (C13_le_Cmac1' ch)
  rw [t2_sol1_def]
  exact div_nonneg (add_nonneg (mul_nonneg h01 hmac) (mul_nonneg h13 h23)) (Cden1_pos hΔ).le

theorem t3_sol1_nonneg {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 ≤ t3_sol1 ch := by
  rw [t3_sol1_def]
  exact div_nonneg hΔ.le (Cden1_pos hΔ).le

theorem t_sol1_sum {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    t1_sol1 ch + t2_sol1 ch + t3_sol1 ch = 1 := by
  have hden : Cden1 ch ≠ 0 := (Cden1_pos hΔ).ne'
  rw [t1_sol1_def, t2_sol1_def, t3_sol1_def, ← add_div, ← add_div, div_eq_one_iff_eq hden,
    Cden1_def, deltaParam_def]
  ring

theorem R_macMdf1_eq_op1 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf1 ch = t1_sol1 ch * C01 ch + t2_sol1 ch * C02 ch := by
  have hden : Cden1 ch ≠ 0 := (Cden1_pos hΔ).ne'
  rw [R_macMdf1_def, t1_sol1_def, t2_sol1_def, Cden1_def]
  rw [Cden1_def] at hden
  field_simp
  ring

theorem R_macMdf1_eq_op2 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf1 ch = t2_sol1 ch * (C02 ch + C13 ch) + t3_sol1 ch * C13 ch := by
  have hden : Cden1 ch ≠ 0 := (Cden1_pos hΔ).ne'
  rw [R_macMdf1_def, t2_sol1_def, t3_sol1_def, Cden1_def, deltaParam_def]
  rw [Cden1_def] at hden
  field_simp
  ring

theorem R_macMdf1_le_op3 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf1 ch ≤ t1_sol1 ch * (C01 ch + C23 ch) + t3_sol1 ch * C23' ch := by
  have hden : 0 < Cden1 ch := Cden1_pos hΔ
  have hsum_mac : 0 ≤ C13 ch + C23' ch - Cmac1' ch :=
    sub_nonneg.mpr (Cmac1'_le_C13_add_C23' ch)
  have heq :
      t1_sol1 ch * (C01 ch + C23 ch) + t3_sol1 ch * C23' ch - R_macMdf1 ch =
        (deltaParam ch * (C13 ch + C23' ch - Cmac1' ch)) / Cden1 ch := by
    have hne : Cden1 ch ≠ 0 := hden.ne'
    rw [R_macMdf1_def, t1_sol1_def, t3_sol1_def, Cden1_def, deltaParam_def]
    rw [Cden1_def] at hne
    field_simp
    ring
  have hnonneg : 0 ≤ t1_sol1 ch * (C01 ch + C23 ch) + t3_sol1 ch * C23' ch - R_macMdf1 ch := by
    rw [heq]
    exact div_nonneg (mul_nonneg hΔ.le hsum_mac) hden.le
  linarith

theorem R_macMdf1_eq_op4 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf1 ch = t1_sol1 ch * C23 ch + t2_sol1 ch * C13 ch + t3_sol1 ch * Cmac1' ch := by
  have hden : Cden1 ch ≠ 0 := (Cden1_pos hΔ).ne'
  rw [R_macMdf1_def, t1_sol1_def, t2_sol1_def, t3_sol1_def, Cden1_def, deltaParam_def]
  rw [Cden1_def] at hden
  field_simp
  ring

/-- `R_MAC-MDF¹` is achieved at covariance pair `(K₁₃, K'₂₃)`. -/
theorem R_macMdf1_le_mdfMacRateAtCov {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) :
    R_macMdf1 ch ≤ mdfMacRateAtCov ch (K13 ch) (K23' ch) := by
  let R1 := t3_sol1 ch * C13 ch
  let R2 := t3_sol1 ch * (Cmac1' ch - C13 ch)
  have hR1_le : R1 ≤ t3_sol1 ch * mimoRateBits ch.H13 (K13 ch) := by
    rw [K13_rate_eq ch]
  have hR2_le : R2 ≤ t3_sol1 ch * mimoRateBits ch.H23 (K23' ch) := by
    rw [← C23'_def ch]
    exact mul_le_mul_of_nonneg_left (by linarith [Cmac1'_le_C13_add_C23' ch])
      (t3_sol1_nonneg hΔ)
  have hR12_le : R1 + R2 ≤ t3_sol1 ch * macSumRate ch (K13 ch) (K23' ch) := by
    rw [← Cmac1'_def ch]
    dsimp only [R1, R2]
    linarith
  have heq1 : t1_sol1 ch * C01 ch = t2_sol1 ch * C13 ch + R1 := by
    dsimp only [R1]
    linarith [R_macMdf1_eq_op1 hΔ, R_macMdf1_eq_op2 hΔ]
  have heq2 : t2_sol1 ch * C02 ch = t1_sol1 ch * C23 ch + R2 := by
    dsimp only [R1, R2]
    linarith [R_macMdf1_eq_op1 hΔ, R_macMdf1_eq_op2 hΔ, R_macMdf1_eq_op4 hΔ]
  have hle1 : R_macMdf1 ch ≤
      min (t1_sol1 ch * C01 ch) (t2_sol1 ch * C13 ch + R1) +
        min (t2_sol1 ch * C02 ch) (t1_sol1 ch * C23 ch + R2) := by
    rw [← heq1, ← heq2, min_self, min_self, ← R_macMdf1_eq_op1 hΔ]
  have hsched : mdfMacRateForSchedule ch (t1_sol1 ch) (t2_sol1 ch) R1 R2 ≤
      mdfMacRateAtCov ch (K13 ch) (K23' ch) :=
    mdfMacRateForSchedule_le_mdfMacRateAtCov ch (t1_sol1_nonneg hΔ) (t2_sol1_nonneg hΔ)
      (t3_sol1_nonneg hΔ) (t_sol1_sum hΔ) hR1_le hR2_le hR12_le
  rw [mdfMacRateForSchedule_def] at hsched
  exact hle1.trans hsched

/-- `R_MAC-MDF¹ ≤ R_MAC` whenever `0 < Δ`. -/
theorem R_macMdf1_le_mdfMacRate {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf1 ch ≤ mdfMacRate ch :=
  (R_macMdf1_le_mdfMacRateAtCov hΔ).trans
    (mdfMacRateAtCov_le_mdfMacRate ch (K13_mem_spectraplex ch) (K23'_mem_spectraplex ch))

/-- Denominator `C_den2` (line 353) for the `(K'₁₃, K₂₃)` LP solution. -/
def Cden2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (Cmac2' ch - C23 ch + C01 ch) * (C02 ch + C23 ch)

theorem Cden2_def {n : ℕ} (ch : DiamondChannel n) :
    Cden2 ch = (Cmac2' ch - C23 ch + C01 ch) * (C02 ch + C23 ch) := by
  unfold Cden2; rfl

theorem Cden2_pos {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 < Cden2 ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have hmac : C23 ch ≤ Cmac2' ch := C23_le_Cmac2' ch
  rw [Cden2_def]
  exact mul_pos (by linarith) (by linarith)

/-- Time-sharing fraction `t₁` for `(K'₁₃, K₂₃)`. -/
def t1_sol2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C02 ch * (Cmac2' ch - C23 ch) + C23 ch * C13 ch) / Cden2 ch

theorem t1_sol2_def {n : ℕ} (ch : DiamondChannel n) :
    t1_sol2 ch = (C02 ch * (Cmac2' ch - C23 ch) + C23 ch * C13 ch) / Cden2 ch := by
  unfold t1_sol2; rfl

/-- Time-sharing fraction `t₂` for `(K'₁₃, K₂₃)`. -/
def t2_sol2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C23 ch * (Cmac2' ch - C23 ch) + C23 ch * C01 ch) / Cden2 ch

theorem t2_sol2_def {n : ℕ} (ch : DiamondChannel n) :
    t2_sol2 ch = (C23 ch * (Cmac2' ch - C23 ch) + C23 ch * C01 ch) / Cden2 ch := by
  unfold t2_sol2; rfl

/-- Time-sharing fraction `t₃` for `(K'₁₃, K₂₃)`. -/
def t3_sol2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  deltaParam ch / Cden2 ch

theorem t3_sol2_def {n : ℕ} (ch : DiamondChannel n) :
    t3_sol2 ch = deltaParam ch / Cden2 ch := by
  unfold t3_sol2; rfl

/-- Achievable MDF-MAC LP rate `R_MAC-MDF²` (corrected unnumbered display in Section III.B,
line 351) for `(K'₁₃, K₂₃)`. -/
def R_macMdf2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  (C02 ch * (C01 ch + C23 ch) * Cmac2' ch - C02 ch * C23 ch * C23 ch +
    C01 ch * C13 ch * C23 ch) / Cden2 ch

theorem R_macMdf2_def {n : ℕ} (ch : DiamondChannel n) :
    R_macMdf2 ch =
      (C02 ch * (C01 ch + C23 ch) * Cmac2' ch - C02 ch * C23 ch * C23 ch +
        C01 ch * C13 ch * C23 ch) / Cden2 ch := by
  unfold R_macMdf2; rfl

theorem t1_sol2_nonneg {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 ≤ t1_sol2 ch := by
  have h02 : 0 ≤ C02 ch := C02_nonneg ch
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have hmac : 0 ≤ Cmac2' ch - C23 ch := sub_nonneg.mpr (C23_le_Cmac2' ch)
  rw [t1_sol2_def]
  exact div_nonneg (add_nonneg (mul_nonneg h02 hmac) (mul_nonneg h23 h13)) (Cden2_pos hΔ).le

theorem t2_sol2_nonneg {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 ≤ t2_sol2 ch := by
  have h01 : 0 ≤ C01 ch := C01_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have hmac : 0 ≤ Cmac2' ch - C23 ch := sub_nonneg.mpr (C23_le_Cmac2' ch)
  rw [t2_sol2_def]
  exact div_nonneg (add_nonneg (mul_nonneg h23 hmac) (mul_nonneg h23 h01)) (Cden2_pos hΔ).le

theorem t3_sol2_nonneg {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    0 ≤ t3_sol2 ch := by
  rw [t3_sol2_def]
  exact div_nonneg hΔ.le (Cden2_pos hΔ).le

theorem t_sol2_sum {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    t1_sol2 ch + t2_sol2 ch + t3_sol2 ch = 1 := by
  have hden : Cden2 ch ≠ 0 := (Cden2_pos hΔ).ne'
  rw [t1_sol2_def, t2_sol2_def, t3_sol2_def, ← add_div, ← add_div, div_eq_one_iff_eq hden,
    Cden2_def, deltaParam_def]
  ring

theorem R_macMdf2_eq_op1 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf2 ch = t1_sol2 ch * C01 ch + t2_sol2 ch * C02 ch := by
  have hden : Cden2 ch ≠ 0 := (Cden2_pos hΔ).ne'
  rw [R_macMdf2_def, t1_sol2_def, t2_sol2_def, Cden2_def]
  rw [Cden2_def] at hden
  field_simp
  ring

theorem R_macMdf2_le_op2 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf2 ch ≤ t2_sol2 ch * (C02 ch + C13 ch) + t3_sol2 ch * C13' ch := by
  have hden : 0 < Cden2 ch := Cden2_pos hΔ
  have hsum_mac : 0 ≤ C13' ch + C23 ch - Cmac2' ch :=
    sub_nonneg.mpr (Cmac2'_le_C13'_add_C23 ch)
  have heq :
      t2_sol2 ch * (C02 ch + C13 ch) + t3_sol2 ch * C13' ch - R_macMdf2 ch =
        (deltaParam ch * (C13' ch + C23 ch - Cmac2' ch)) / Cden2 ch := by
    have hne : Cden2 ch ≠ 0 := hden.ne'
    rw [R_macMdf2_def, t2_sol2_def, t3_sol2_def, Cden2_def, deltaParam_def]
    rw [Cden2_def] at hne
    field_simp
    ring
  have hnonneg : 0 ≤ t2_sol2 ch * (C02 ch + C13 ch) + t3_sol2 ch * C13' ch - R_macMdf2 ch := by
    rw [heq]
    exact div_nonneg (mul_nonneg hΔ.le hsum_mac) hden.le
  linarith

theorem R_macMdf2_eq_op3 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf2 ch = t1_sol2 ch * (C01 ch + C23 ch) + t3_sol2 ch * C23 ch := by
  have hden : Cden2 ch ≠ 0 := (Cden2_pos hΔ).ne'
  rw [R_macMdf2_def, t1_sol2_def, t3_sol2_def, Cden2_def, deltaParam_def]
  rw [Cden2_def] at hden
  field_simp
  ring

theorem R_macMdf2_eq_op4 {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf2 ch = t1_sol2 ch * C23 ch + t2_sol2 ch * C13 ch + t3_sol2 ch * Cmac2' ch := by
  have hden : Cden2 ch ≠ 0 := (Cden2_pos hΔ).ne'
  rw [R_macMdf2_def, t1_sol2_def, t2_sol2_def, t3_sol2_def, Cden2_def, deltaParam_def]
  rw [Cden2_def] at hden
  field_simp
  ring

/-- `R_MAC-MDF²` is achieved at covariance pair `(K'₁₃, K₂₃)`. -/
theorem R_macMdf2_le_mdfMacRateAtCov {n : ℕ} {ch : DiamondChannel n}
    (hΔ : 0 < deltaParam ch) :
    R_macMdf2 ch ≤ mdfMacRateAtCov ch (K13' ch) (K23 ch) := by
  let R1 := t3_sol2 ch * (Cmac2' ch - C23 ch)
  let R2 := t3_sol2 ch * C23 ch
  have hR1_le : R1 ≤ t3_sol2 ch * mimoRateBits ch.H13 (K13' ch) := by
    rw [← C13'_def ch]
    exact mul_le_mul_of_nonneg_left (by linarith [Cmac2'_le_C13'_add_C23 ch])
      (t3_sol2_nonneg hΔ)
  have hR2_le : R2 ≤ t3_sol2 ch * mimoRateBits ch.H23 (K23 ch) := by
    rw [K23_rate_eq ch]
  have hR12_le : R1 + R2 ≤ t3_sol2 ch * macSumRate ch (K13' ch) (K23 ch) := by
    rw [← Cmac2'_def ch]
    dsimp only [R1, R2]
    linarith
  have heq1 : t2_sol2 ch * C02 ch = t1_sol2 ch * C23 ch + R2 := by
    dsimp only [R2]
    linarith [R_macMdf2_eq_op1 hΔ, R_macMdf2_eq_op3 hΔ]
  have heq2 : t1_sol2 ch * C01 ch = t2_sol2 ch * C13 ch + R1 := by
    dsimp only [R1, R2]
    linarith [R_macMdf2_eq_op1 hΔ, R_macMdf2_eq_op3 hΔ, R_macMdf2_eq_op4 hΔ]
  have hle1 : R_macMdf2 ch ≤
      min (t1_sol2 ch * C01 ch) (t2_sol2 ch * C13 ch + R1) +
        min (t2_sol2 ch * C02 ch) (t1_sol2 ch * C23 ch + R2) := by
    rw [← heq1, ← heq2, min_self, min_self, ← R_macMdf2_eq_op1 hΔ]
  have hsched : mdfMacRateForSchedule ch (t1_sol2 ch) (t2_sol2 ch) R1 R2 ≤
      mdfMacRateAtCov ch (K13' ch) (K23 ch) :=
    mdfMacRateForSchedule_le_mdfMacRateAtCov ch (t1_sol2_nonneg hΔ) (t2_sol2_nonneg hΔ)
      (t3_sol2_nonneg hΔ) (t_sol2_sum hΔ) hR1_le hR2_le hR12_le
  rw [mdfMacRateForSchedule_def] at hsched
  exact hle1.trans hsched

/-- `R_MAC-MDF² ≤ R_MAC` whenever `0 < Δ`. -/
theorem R_macMdf2_le_mdfMacRate {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    R_macMdf2 ch ≤ mdfMacRate ch :=
  (R_macMdf2_le_mdfMacRateAtCov hΔ).trans
    (mdfMacRateAtCov_le_mdfMacRate ch (K13'_mem_spectraplex ch) (K23_mem_spectraplex ch))

/-! ### Equations (12) and (13): Gap Identities and Bounds -/

/-- Gap `κ_MAC¹ = R_up¹ - R_MAC-MDF¹`. -/
def kappaMac1 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  R_up1 ch - R_macMdf1 ch

theorem kappaMac1_def {n : ℕ} (ch : DiamondChannel n) :
    kappaMac1 ch = R_up1 ch - R_macMdf1 ch := by
  unfold kappaMac1; rfl

/-- Gap `κ_MAC² = R_up² - R_MAC-MDF²`. -/
def kappaMac2 {n : ℕ} (ch : DiamondChannel n) : ℝ :=
  R_up2 ch - R_macMdf2 ch

theorem kappaMac2_def {n : ℕ} (ch : DiamondChannel n) :
    kappaMac2 ch = R_up2 ch - R_macMdf2 ch := by
  unfold kappaMac2; rfl

/-- Exact gap identity (Eq. (12)) for `κ_MAC¹` when `0 < Δ`. -/
theorem kappaMac1_eq {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    kappaMac1 ch =
      (C02 ch * (C123 ch - Cmac1' ch) * deltaParam ch) /
          ((C01 ch + C13 ch) * (Cmac1' ch - C13 ch + C02 ch) * (C123 ch - C13 ch + C02 ch)) +
        deltaExcess ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
  have hmac : C13 ch ≤ Cmac1' ch := C13_le_Cmac1' ch
  have h01_13 : C01 ch + C13 ch ≠ 0 := by linarith
  have hmac02 : Cmac1' ch - C13 ch + C02 ch ≠ 0 := by linarith
  have hM02 : C123 ch - C13 ch + C02 ch ≠ 0 := by linarith
  rw [kappaMac1_def, R_up1_def, R_macMdf1_def, Cden1_def, deltaParam_def]
  field_simp
  ring

/-- Exact gap identity (Eq. (13)) for `κ_MAC²` when `0 < Δ`. -/
theorem kappaMac2_eq {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    kappaMac2 ch =
      (C01 ch * (C123 ch - Cmac2' ch) * deltaParam ch) /
          ((C02 ch + C23 ch) * (Cmac2' ch - C23 ch + C01 ch) * (C123 ch - C23 ch + C01 ch)) +
        deltaExcess ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
  have hmac : C23 ch ≤ Cmac2' ch := C23_le_Cmac2' ch
  have h02_23 : C02 ch + C23 ch ≠ 0 := by linarith
  have hmac01 : Cmac2' ch - C23 ch + C01 ch ≠ 0 := by linarith
  have hM01 : C123 ch - C23 ch + C01 ch ≠ 0 := by linarith
  rw [kappaMac2_def, R_up2_def, R_macMdf2_def, Cden2_def, deltaParam_def]
  field_simp
  ring

/-- Upper bound `κ_MAC¹ ≤ (C₁₂₃ - C'_MAC1) + δ` when `0 < Δ`. -/
theorem kappaMac1_le {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    kappaMac1 ch ≤ (C123 ch - Cmac1' ch) + deltaExcess ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have h13_123 : C13 ch ≤ C123 ch := C13_le_C123 ch
  have hmac13 : C13 ch ≤ Cmac1' ch := C13_le_Cmac1' ch
  have hmac123 : Cmac1' ch ≤ C123 ch := (Cmac1'_le_Csum ch).trans (Csum_le_C123 ch)
  have hden : 0 < (C01 ch + C13 ch) * (Cmac1' ch - C13 ch + C02 ch) *
      (C123 ch - C13 ch + C02 ch) := by
    have h1 : 0 < C01 ch + C13 ch := by linarith
    have h2 : 0 < Cmac1' ch - C13 ch + C02 ch := by linarith
    have h3 : 0 < C123 ch - C13 ch + C02 ch := by linarith
    positivity
  have hΔ_le : deltaParam ch ≤ C01 ch * C02 ch := by
    rw [deltaParam_def]
    linarith [mul_nonneg h13 h23]
  have hfrac_le :
      (C02 ch * deltaParam ch) /
          ((C01 ch + C13 ch) * (Cmac1' ch - C13 ch + C02 ch) * (C123 ch - C13 ch + C02 ch)) ≤
        1 := by
    rw [div_le_one hden]
    have ha : deltaParam ch ≤ (C01 ch + C13 ch) * (Cmac1' ch - C13 ch + C02 ch) := by
      have h1 : C01 ch ≤ C01 ch + C13 ch := by linarith
      have h2 : C02 ch ≤ Cmac1' ch - C13 ch + C02 ch := by linarith
      exact hΔ_le.trans (mul_le_mul h1 h2 hC02.le (by linarith))
    have hb : C02 ch ≤ C123 ch - C13 ch + C02 ch := by linarith
    nlinarith [mul_le_mul ha hb hC02.le (by positivity)]
  rw [kappaMac1_eq hΔ]
  have hdiff : 0 ≤ C123 ch - Cmac1' ch := sub_nonneg.mpr hmac123
  have hterm :
      (C02 ch * (C123 ch - Cmac1' ch) * deltaParam ch) /
          ((C01 ch + C13 ch) * (Cmac1' ch - C13 ch + C02 ch) * (C123 ch - C13 ch + C02 ch)) =
        (C123 ch - Cmac1' ch) *
          ((C02 ch * deltaParam ch) /
            ((C01 ch + C13 ch) * (Cmac1' ch - C13 ch + C02 ch) *
              (C123 ch - C13 ch + C02 ch))) := by
    ring
  rw [hterm]
  nlinarith

/-- Upper bound `κ_MAC² ≤ (C₁₂₃ - C'_MAC2) + δ` when `0 < Δ`. -/
theorem kappaMac2_le {n : ℕ} {ch : DiamondChannel n} (hΔ : 0 < deltaParam ch) :
    kappaMac2 ch ≤ (C123 ch - Cmac2' ch) + deltaExcess ch := by
  obtain ⟨hC01, hC02⟩ := C01_C02_pos_of_deltaParam_pos hΔ
  have h13 : 0 ≤ C13 ch := C13_nonneg ch
  have h23 : 0 ≤ C23 ch := C23_nonneg ch
  have h23_123 : C23 ch ≤ C123 ch := C23_le_C123 ch
  have hmac23 : C23 ch ≤ Cmac2' ch := C23_le_Cmac2' ch
  have hmac123 : Cmac2' ch ≤ C123 ch := (Cmac2'_le_Csum ch).trans (Csum_le_C123 ch)
  have hden : 0 < (C02 ch + C23 ch) * (Cmac2' ch - C23 ch + C01 ch) *
      (C123 ch - C23 ch + C01 ch) := by
    have h1 : 0 < C02 ch + C23 ch := by linarith
    have h2 : 0 < Cmac2' ch - C23 ch + C01 ch := by linarith
    have h3 : 0 < C123 ch - C23 ch + C01 ch := by linarith
    positivity
  have hΔ_le : deltaParam ch ≤ C01 ch * C02 ch := by
    rw [deltaParam_def]
    linarith [mul_nonneg h13 h23]
  have hfrac_le :
      (C01 ch * deltaParam ch) /
          ((C02 ch + C23 ch) * (Cmac2' ch - C23 ch + C01 ch) * (C123 ch - C23 ch + C01 ch)) ≤
        1 := by
    rw [div_le_one hden]
    have ha : deltaParam ch ≤ (C02 ch + C23 ch) * (Cmac2' ch - C23 ch + C01 ch) := by
      have h1 : C02 ch ≤ C02 ch + C23 ch := by linarith
      have h2 : C01 ch ≤ Cmac2' ch - C23 ch + C01 ch := by linarith
      exact hΔ_le.trans (by rw [mul_comm]; exact mul_le_mul h1 h2 hC01.le (by linarith))
    have hb : C01 ch ≤ C123 ch - C23 ch + C01 ch := by linarith
    nlinarith [mul_le_mul ha hb hC01.le (by positivity)]
  rw [kappaMac2_eq hΔ]
  have hdiff : 0 ≤ C123 ch - Cmac2' ch := sub_nonneg.mpr hmac123
  have hterm :
      (C01 ch * (C123 ch - Cmac2' ch) * deltaParam ch) /
          ((C02 ch + C23 ch) * (Cmac2' ch - C23 ch + C01 ch) * (C123 ch - C23 ch + C01 ch)) =
        (C123 ch - Cmac2' ch) *
          ((C01 ch * deltaParam ch) /
            ((C02 ch + C23 ch) * (Cmac2' ch - C23 ch + C01 ch) *
              (C123 ch - C23 ch + C01 ch))) := by
    ring
  rw [hterm]
  nlinarith

end

end

end Papers.arxiv_1602_01982
