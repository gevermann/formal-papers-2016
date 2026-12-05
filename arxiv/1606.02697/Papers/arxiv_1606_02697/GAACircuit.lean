module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Bela Kish, Claes Goran Granqvist,
   "Comments On "A New Transient Attack On The Kish Key Distribution System"", arXiv:1606.02697,
   https://arxiv.org/abs/1606.02697, DOI: https://doi.org/10.1515/mms-2016-0039. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GAA's Noiseless Circuit, Matrix Singularity, and Current Measurement

This module formalizes Section 3C, Figures 3–4, and Section 4 (Question (i)) of Laszlo B. Kish
and Claes G. Granqvist, *Comments On "A New Transient Attack On The Kish Key Distribution System"*
(`arXiv:1606.02697`, `paper.md`, lines 72–102).

## Main definitions

- `Papers.arxiv_1606_02697.gaaCurrent`, `gaaVoltageAE`, `gaaVoltageBE`: Kirchhoff loop current
  and measured node voltages in GAA's three-resistor DC circuit (Figures 3–4, `paper.md:78`).
- `Papers.arxiv_1606_02697.gaaVoltageMatrix`: the `2 × 2` linear map `(U_A, U_B) ↦ (U_AE, U_BE)`.
- `Papers.arxiv_1606_02697.gaaVoltageCurrentMatrix`: the `2 × 2` linear map
  `(U_A, U_B) ↦ (U_AE, I)`.
- `Papers.arxiv_1606_02697.noiselessGuessProb`, `gaaNoiselessOptProb`, and `gaaFullOptProb`:
  exact supremum of Eve's guessing success probability over all deterministic decision rules
  under voltage-only vs. voltage-and-current observation.

## Main results

- `det_gaaVoltageMatrix` and `gaaVoltageMatrix_isUnit_iff`: `det M(R_E) = R_E / (R_A + R_E + R_B)`,
  so `M(R_E)` is invertible iff `R_E > 0` (`paper.md:78`).
- `gaaNoiselessOptProb_pos`, `gaaNoiselessOptProb_zero`, and
  `not_continuousWithinAt_gaaNoiselessOptProb_zero`: a voltage-only noiseless Eve jumps from
  `p = 1` (`R_E > 0`) to `p = 1/2` (`R_E = 0`), causing GAA's apparent discontinuity
  (`paper.md:78`).
- `gaa_recover_from_voltage_current`, `gaa_unit_zero_recovery`, `det_gaaVoltageCurrentMatrix`,
  `gaaFullOptProb_eq_one`, and `continuousOn_gaaFullOptProb`: measuring both voltage and current
  recovers `U_A = U_E - I * 1` and `U_B = U_E + I * 1` at `R_E = 0` and yields constant `p = 1`
  (continuous, zero security) for all `R_E ≥ 0` (`paper.md:101`).
-/

public section

namespace Papers.arxiv_1606_02697

open Filter Topology
open scoped Matrix

/-! ### Section 3C: Kirchhoff Equations and Matrix Singularity (Figures 3–4, `paper.md:78`) -/

/-- Loop current `I = (U_B - U_A) / (R_A + R_E + R_B)` flowing from Bob's source `U_B` to Alice's
source `U_A` across resistors `R_A`, `R_E`, `R_B` (Figures 3–4, `paper.md:78,101`). -/
noncomputable def gaaCurrent (rA rB rE uA uB : ℝ) : ℝ := (uB - uA) / (rA + rE + rB)

/-- Voltage `U_AE = U_A + R_A I` measured on Alice's side of `R_E` (`paper.md:78`). -/
noncomputable def gaaVoltageAE (rA rB rE uA uB : ℝ) : ℝ := uA + rA * gaaCurrent rA rB rE uA uB

/-- Voltage `U_BE = U_B - R_B I` measured on Bob's side of `R_E` (`paper.md:78`). -/
noncomputable def gaaVoltageBE (rA rB rE uA uB : ℝ) : ℝ := uB - rB * gaaCurrent rA rB rE uA uB

/-- Kirchhoff's voltage law around GAA's loop: `U_BE - U_AE = R_E I`. -/
theorem gaa_kvl (rA rB rE uA uB : ℝ) (hsum : rA + rE + rB ≠ 0) :
    gaaVoltageBE rA rB rE uA uB - gaaVoltageAE rA rB rE uA uB =
      rE * gaaCurrent rA rB rE uA uB := by
  unfold gaaVoltageBE gaaVoltageAE gaaCurrent
  field_simp [hsum]
  ring

/-- The `2 × 2` voltage-measurement matrix `M(R_E)` mapping `(U_A, U_B) ↦ (U_AE, U_BE)`. -/
noncomputable def gaaVoltageMatrix (rA rB rE : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (rE + rB) / (rA + rE + rB)
    | ⟨0, _⟩, ⟨1, _⟩ => rA / (rA + rE + rB)
    | ⟨1, _⟩, ⟨0, _⟩ => rB / (rA + rE + rB)
    | ⟨1, _⟩, ⟨1, _⟩ => (rA + rE) / (rA + rE + rB)

/-- `gaaVoltageMatrix rA rB rE` acts on `![uA, uB]` to produce `![uAE, uBE]`. -/
theorem gaaVoltageMatrix_mulVec (rA rB rE uA uB : ℝ) (hsum : rA + rE + rB ≠ 0) :
    gaaVoltageMatrix rA rB rE *ᵥ ![uA, uB] =
      ![gaaVoltageAE rA rB rE uA uB, gaaVoltageBE rA rB rE uA uB] := by
  ext i
  fin_cases i
  · change (gaaVoltageMatrix rA rB rE *ᵥ ![uA, uB]) 0 = gaaVoltageAE rA rB rE uA uB
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaaVoltageMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, gaaVoltageAE, gaaCurrent]
    field_simp [hsum]
    ring
  · change (gaaVoltageMatrix rA rB rE *ᵥ ![uA, uB]) 1 = gaaVoltageBE rA rB rE uA uB
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaaVoltageMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, gaaVoltageBE, gaaCurrent]
    field_simp [hsum]
    ring

/-- Determinant of GAA's voltage-measurement matrix: `det M(R_E) = R_E / (R_A + R_E + R_B)`. -/
theorem det_gaaVoltageMatrix (rA rB rE : ℝ) (hsum : rA + rE + rB ≠ 0) :
    (gaaVoltageMatrix rA rB rE).det = rE / (rA + rE + rB) := by
  rw [Matrix.det_fin_two]
  simp only [gaaVoltageMatrix, Matrix.of_apply]
  field_simp [hsum]
  ring

/-- For GAA's `1 Ω` resistors (`R_A = R_B = 1`), `det M(R_E) = R_E / (2 + R_E)`. -/
theorem det_gaaVoltageMatrix_unit (rE : ℝ) (hsum : 2 + rE ≠ 0) :
    (gaaVoltageMatrix 1 1 rE).det = rE / (2 + rE) := by
  have h : (1 : ℝ) + rE + 1 = 2 + rE := by ring
  rw [det_gaaVoltageMatrix 1 1 rE (h.symm ▸ hsum), h]

/-- GAA's voltage-measurement matrix is invertible if and only if `R_E > 0` (`paper.md:78`). -/
theorem gaaVoltageMatrix_isUnit_iff {rA rB rE : ℝ}
    (hrA : 0 < rA) (hrB : 0 < rB) (hrE : 0 ≤ rE) :
    IsUnit (gaaVoltageMatrix rA rB rE) ↔ 0 < rE := by
  have hsum : 0 < rA + rE + rB := by linarith
  rw [Matrix.isUnit_iff_isUnit_det, det_gaaVoltageMatrix rA rB rE hsum.ne', isUnit_iff_ne_zero]
  constructor
  · intro hne
    have hrE_ne : rE ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hne
      exact hne rfl
    exact lt_of_le_of_ne hrE hrE_ne.symm
  · intro hpos
    exact ne_of_gt (div_pos hpos hsum)

/-- Exact recovery of `(U_A, U_B)` from `(U_AE, U_BE)` whenever `R_E ≠ 0` (Figure 3, `paper.md:78`).
-/
theorem gaa_recover_from_voltages {rA rB rE uA uB : ℝ}
    (hsum : rA + rE + rB ≠ 0) (hrE : rE ≠ 0) :
    gaaVoltageAE rA rB rE uA uB -
        rA * ((gaaVoltageBE rA rB rE uA uB - gaaVoltageAE rA rB rE uA uB) / rE) = uA ∧
      gaaVoltageBE rA rB rE uA uB +
        rB * ((gaaVoltageBE rA rB rE uA uB - gaaVoltageAE rA rB rE uA uB) / rE) = uB := by
  rw [gaa_kvl rA rB rE uA uB hsum, mul_div_cancel_left₀ _ hrE]
  unfold gaaVoltageAE gaaVoltageBE
  constructor <;> ring

/-- At `R_E = 0` with `R_A = R_B = 1`, both voltage measurements collapse to the midpoint
`(U_A + U_B) / 2` (Figure 4, `paper.md:78`). -/
theorem gaaVoltage_unit_zero (uA uB : ℝ) :
    gaaVoltageAE 1 1 0 uA uB = (uA + uB) / 2 ∧ gaaVoltageBE 1 1 0 uA uB = (uA + uB) / 2 := by
  unfold gaaVoltageAE gaaVoltageBE gaaCurrent
  constructor <;> ring

/-- Swapping `(U_L, U_H)` and `(U_H, U_L)` produces identical `(U_AE, U_BE)` at `R_E = 0`
(`paper.md:78`). -/
theorem gaaVoltage_unit_zero_swap (uL uH : ℝ) :
    (gaaVoltageAE 1 1 0 uL uH, gaaVoltageBE 1 1 0 uL uH) =
      (gaaVoltageAE 1 1 0 uH uL, gaaVoltageBE 1 1 0 uH uL) := by
  rcases gaaVoltage_unit_zero uL uH with ⟨h1, h2⟩
  rcases gaaVoltage_unit_zero uH uL with ⟨h3, h4⟩
  rw [h1, h2, h3, h4, add_comm]

/-! ### Guessing Probability and Discontinuity of Voltage-Only Eve (`paper.md:78`) -/

/-- Eve's guessing success probability on a uniform bit `b : Bool` given noiseless observation map
`obs : Bool → α` and deterministic decision rule `d : α → Bool`. -/
noncomputable def noiselessGuessProb {α : Type*} (obs : Bool → α) (d : α → Bool) : ℝ :=
  ((if d (obs false) = false then (1 : ℝ) else 0) +
    (if d (obs true) = true then (1 : ℝ) else 0)) / 2

/-- Every deterministic decision rule achieves guessing probability at most `1`. -/
theorem noiselessGuessProb_le_one {α : Type*} (obs : Bool → α) (d : α → Bool) :
    noiselessGuessProb obs d ≤ 1 := by
  unfold noiselessGuessProb
  split_ifs <;> norm_num

/-- If two bit values produce identical observations (`obs false = obs true`), then EVERY
deterministic decision rule achieves guessing probability exactly `1 / 2`. -/
theorem noiselessGuessProb_eq_half_of_eq {α : Type*} {obs : Bool → α}
    (heq : obs false = obs true) (d : α → Bool) :
    noiselessGuessProb obs d = 1 / 2 := by
  unfold noiselessGuessProb
  rw [heq]
  cases d (obs true) <;> norm_num

/-- If two bit values produce distinct observations (`obs false ≠ obs true`), then there exists a
decision rule achieving guessing probability `1`. -/
theorem exists_noiselessGuessProb_eq_one_of_ne {α : Type*} {obs : Bool → α}
    (hne : obs false ≠ obs true) :
    ∃ d : α → Bool, noiselessGuessProb obs d = 1 := by
  classical
  refine ⟨fun x ↦ decide (x = obs true), ?_⟩
  unfold noiselessGuessProb
  simp [hne]

/-- Voltage-only observation `(U_AE, U_BE)` of GAA's `1 Ω` circuit encoding bit `false ↦ (uL, uH)`
and `true ↦ (uH, uL)`. -/
noncomputable def gaaVoltageObs (uL uH rE : ℝ) (b : Bool) : ℝ × ℝ :=
  if b then (gaaVoltageAE 1 1 rE uH uL, gaaVoltageBE 1 1 rE uH uL)
  else (gaaVoltageAE 1 1 rE uL uH, gaaVoltageBE 1 1 rE uL uH)

/-- Optimal guessing probability of GAA's noiseless voltage-only Eve, defined genuinely as the
supremum over all deterministic decision rules `d : ℝ × ℝ → Bool`. -/
noncomputable def gaaNoiselessOptProb (uL uH rE : ℝ) : ℝ :=
  sSup (Set.range (noiselessGuessProb (gaaVoltageObs uL uH rE)))

/-- For `R_E > 0` and `U_L ≠ U_H`, GAA's voltage-only Eve achieves perfect eavesdropping `p = 1`
(`paper.md:78`). -/
theorem gaaNoiselessOptProb_pos {uL uH rE : ℝ} (hu : uL ≠ uH) (hrE : 0 < rE) :
    gaaNoiselessOptProb uL uH rE = 1 := by
  unfold gaaNoiselessOptProb
  have hobs_ne : gaaVoltageObs uL uH rE false ≠ gaaVoltageObs uL uH rE true := by
    intro heq
    simp only [gaaVoltageObs, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    have hsum : (1 : ℝ) + rE + 1 ≠ 0 := by linarith
    have hrec1 := (gaa_recover_from_voltages (rA := 1) (rB := 1) (rE := rE) (uA := uL)
      (uB := uH) hsum hrE.ne').1
    have hrec2 := (gaa_recover_from_voltages (rA := 1) (rB := 1) (rE := rE) (uA := uH)
      (uB := uL) hsum hrE.ne').1
    rw [heq.1, heq.2] at hrec1
    exact hu (hrec1.symm.trans hrec2)
  obtain ⟨d, hd⟩ := exists_noiselessGuessProb_eq_one_of_ne hobs_ne
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨d', rfl⟩; exact noiselessGuessProb_le_one _ _)
  · exact le_csSup ⟨1, by rintro _ ⟨d', rfl⟩; exact noiselessGuessProb_le_one _ _⟩ ⟨d, hd⟩

/-- At `R_E = 0`, GAA's voltage-only Eve achieves guessing probability exactly `p = 1 / 2`
(`paper.md:78`). -/
theorem gaaNoiselessOptProb_zero (uL uH : ℝ) :
    gaaNoiselessOptProb uL uH 0 = 1 / 2 := by
  unfold gaaNoiselessOptProb
  have hobs_eq : gaaVoltageObs uL uH 0 false = gaaVoltageObs uL uH 0 true := by
    simp only [gaaVoltageObs, Bool.false_eq_true, ↓reduceIte]
    exact gaaVoltage_unit_zero_swap uL uH
  have hrange : Set.range (noiselessGuessProb (gaaVoltageObs uL uH 0)) = {1 / 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩
      exact noiselessGuessProb_eq_half_of_eq hobs_eq d
    · rintro rfl
      exact ⟨fun _ ↦ false, noiselessGuessProb_eq_half_of_eq hobs_eq _⟩
  rw [hrange, csSup_singleton]

/-- GAA's noiseless voltage-only guessing probability `p(R_E)` is discontinuous on `[0, ∞)` at
`R_E = 0` (`paper.md:78`). -/
theorem not_continuousWithinAt_gaaNoiselessOptProb_zero {uL uH : ℝ} (hu : uL ≠ uH) :
    ¬ ContinuousWithinAt (gaaNoiselessOptProb uL uH) (Set.Ici 0) 0 := by
  intro hcont
  rw [ContinuousWithinAt, gaaNoiselessOptProb_zero] at hcont
  have hlim_one : Tendsto (gaaNoiselessOptProb uL uH) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with rE (hrE : 0 < rE)
    exact (gaaNoiselessOptProb_pos hu hrE).symm
  have hlim_half : Tendsto (gaaNoiselessOptProb uL uH) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have heq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique hlim_one hlim_half
  norm_num at heq

/-! ### Section 4, Question (i): Voltage + Current Measurement (`paper.md:101`, Fig. 4) -/

/-- Exact recovery of `(U_A, U_B)` from measured node voltages and current `I` for ALL `R_E`,
including `R_E = 0` (`paper.md:101`). -/
theorem gaa_recover_from_voltage_current (rA rB rE uA uB : ℝ) :
    gaaVoltageAE rA rB rE uA uB - gaaCurrent rA rB rE uA uB * rA = uA ∧
      gaaVoltageBE rA rB rE uA uB + gaaCurrent rA rB rE uA uB * rB = uB := by
  unfold gaaVoltageAE gaaVoltageBE
  constructor <;> ring

/-- Verbatim Section 4(i) recovery equations at `R_E = 0` and `R_A = R_B = 1 Ω` (`paper.md:101`):
`U_A = U_E - I * 1` and `U_B = U_E + I * 1` where `U_E = U_AE = U_BE`. -/
theorem gaa_unit_zero_recovery (uA uB : ℝ) :
    gaaVoltageAE 1 1 0 uA uB - gaaCurrent 1 1 0 uA uB * 1 = uA ∧
      gaaVoltageAE 1 1 0 uA uB + gaaCurrent 1 1 0 uA uB * 1 = uB := by
  have hBE : gaaVoltageAE 1 1 0 uA uB = gaaVoltageBE 1 1 0 uA uB := by
    rcases gaaVoltage_unit_zero uA uB with ⟨h1, h2⟩
    rw [h1, h2]
  refine ⟨(gaa_recover_from_voltage_current 1 1 0 uA uB).1, ?_⟩
  rw [hBE]
  exact (gaa_recover_from_voltage_current 1 1 0 uA uB).2

/-- The `2 × 2` voltage-and-current measurement matrix mapping `(U_A, U_B) ↦ (U_AE, I)`. -/
noncomputable def gaaVoltageCurrentMatrix (rA rB rE : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (rE + rB) / (rA + rE + rB)
    | ⟨0, _⟩, ⟨1, _⟩ => rA / (rA + rE + rB)
    | ⟨1, _⟩, ⟨0, _⟩ => -1 / (rA + rE + rB)
    | ⟨1, _⟩, ⟨1, _⟩ => 1 / (rA + rE + rB)

/-- `gaaVoltageCurrentMatrix rA rB rE` acts on `![uA, uB]` to produce `![uAE, I]`. -/
theorem gaaVoltageCurrentMatrix_mulVec (rA rB rE uA uB : ℝ) (hsum : rA + rE + rB ≠ 0) :
    gaaVoltageCurrentMatrix rA rB rE *ᵥ ![uA, uB] =
      ![gaaVoltageAE rA rB rE uA uB, gaaCurrent rA rB rE uA uB] := by
  ext i
  fin_cases i
  · change (gaaVoltageCurrentMatrix rA rB rE *ᵥ ![uA, uB]) 0 = gaaVoltageAE rA rB rE uA uB
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaaVoltageCurrentMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, gaaVoltageAE, gaaCurrent]
    field_simp [hsum]
    ring
  · change (gaaVoltageCurrentMatrix rA rB rE *ᵥ ![uA, uB]) 1 = gaaCurrent rA rB rE uA uB
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaaVoltageCurrentMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, gaaCurrent]
    field_simp [hsum]
    ring

/-- Determinant of the voltage-and-current measurement matrix is `1 / (R_A + R_E + R_B)`, which
is strictly positive for ALL `R_E ≥ 0` (no singularity at `R_E = 0`; `paper.md:101`). -/
theorem det_gaaVoltageCurrentMatrix (rA rB rE : ℝ) (hsum : rA + rE + rB ≠ 0) :
    (gaaVoltageCurrentMatrix rA rB rE).det = 1 / (rA + rE + rB) := by
  rw [Matrix.det_fin_two]
  simp only [gaaVoltageCurrentMatrix, Matrix.of_apply]
  field_simp [hsum]
  ring

/-- The voltage-and-current measurement matrix is invertible for ALL `R_E ≥ 0` (`paper.md:101`). -/
theorem gaaVoltageCurrentMatrix_isUnit {rA rB rE : ℝ}
    (hrA : 0 < rA) (hrB : 0 < rB) (hrE : 0 ≤ rE) :
    IsUnit (gaaVoltageCurrentMatrix rA rB rE) := by
  have hsum : 0 < rA + rE + rB := by linarith
  rw [Matrix.isUnit_iff_isUnit_det, det_gaaVoltageCurrentMatrix rA rB rE hsum.ne',
    isUnit_iff_ne_zero]
  exact ne_of_gt (div_pos one_pos hsum)

/-- Full observation `(U_AE, U_BE, I)` of an unrestricted Eve measuring both voltages and current
(`paper.md:101`). -/
noncomputable def gaaFullObs (uL uH rE : ℝ) (b : Bool) : ℝ × ℝ × ℝ :=
  if b then (gaaVoltageAE 1 1 rE uH uL, gaaVoltageBE 1 1 rE uH uL, gaaCurrent 1 1 rE uH uL)
  else (gaaVoltageAE 1 1 rE uL uH, gaaVoltageBE 1 1 rE uL uH, gaaCurrent 1 1 rE uL uH)

/-- Optimal guessing probability of an unrestricted Eve measuring both voltage and current, defined
as the supremum over all deterministic decision rules. -/
noncomputable def gaaFullOptProb (uL uH rE : ℝ) : ℝ :=
  sSup (Set.range (noiselessGuessProb (gaaFullObs uL uH rE)))

/-- When Eve measures both voltage and current, her optimal guessing probability is constantly
`p = 1` for ALL `R_E ≥ 0` (`paper.md:101`). -/
theorem gaaFullOptProb_eq_one {uL uH rE : ℝ} (hu : uL ≠ uH) :
    gaaFullOptProb uL uH rE = 1 := by
  unfold gaaFullOptProb
  have hobs_ne : gaaFullObs uL uH rE false ≠ gaaFullObs uL uH rE true := by
    intro heq
    simp only [gaaFullObs, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    have h1 := (gaa_recover_from_voltage_current 1 1 rE uL uH).1
    have h2 := (gaa_recover_from_voltage_current 1 1 rE uH uL).1
    rw [heq.1, heq.2.2] at h1
    exact hu (h1.symm.trans h2)
  obtain ⟨d, hd⟩ := exists_noiselessGuessProb_eq_one_of_ne hobs_ne
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨d', rfl⟩; exact noiselessGuessProb_le_one _ _)
  · exact le_csSup ⟨1, by rintro _ ⟨d', rfl⟩; exact noiselessGuessProb_le_one _ _⟩ ⟨d, hd⟩

/-- Question (i) conclusion (`paper.md:101`): an unrestricted Eve measuring both voltage and
current has a constant, continuous guessing probability `p(R_E) ≡ 1` on `[0, ∞)` (no
discontinuity and no security). -/
theorem continuousOn_gaaFullOptProb {uL uH : ℝ} (hu : uL ≠ uH) :
    ContinuousOn (gaaFullOptProb uL uH) (Set.Ici 0) := by
  have hfun : gaaFullOptProb uL uH = fun _ ↦ (1 : ℝ) := funext fun _ ↦ gaaFullOptProb_eq_one hu
  rw [hfun]
  exact continuousOn_const

end Papers.arxiv_1606_02697
