module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Nazarenko, Yu. A. Kulinich,
   "Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two", arXiv:1608.05340,
   https://arxiv.org/abs/1608.05340. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1608_05340.BoostTrajectory
public import Papers.arxiv_1608_05340.CanonicalSymplectic
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.IsoperimetricOrbits
public import Papers.arxiv_1608_05340.PolylogAsymptotics
public import Papers.arxiv_1608_05340.RelativisticKinematics
public import Papers.arxiv_1608_05340.WeilPetersson

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Formalization Notes: Counterexamples and Intended-Domain Witnesses

Concrete intended-domain parameter witnesses and formal disproofs for the discrepancies in
Nazarenko & Kulinich (`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* Concrete intended-domain witnesses: `negSheetParam` (`a = 4/5`, `α = π/6`, `sheetSign = -1`),
  `posSheetParam` (`a = 4/5`, `α = π/3`, `sheetSign = 1`), and their lifts `negSheetOffAxis`,
  `posSheetOffAxis : admissibleOffAxisOpens`.
* Erratum 2 (`RieSurfKin.tex:345-347`): `orbitTildeAlphaRaw`, `orbitAlphaRaw`,
  `tan_sq_orbitTildeAlphaRaw`, `orbitAlphaRaw_mem_admissibleSet_witness` (`T = 19/20`, `φ = π/2`),
  `perimVal_orbitAlphaRaw_gt_of_sin_ne_zero`, and `perimVal_orbitAlphaRaw_ne_witness`.
* Erratum 1 (`RieSurfKin.tex:268`): `erratum1_negSheet_wedge_raw` at `negSheetParam`.
* Erratum 3 (`RieSurfKin.tex:438-439`): `erratum3_posSheet_poissonBracket` and
  `erratum3_negSheet_poissonBracket`.
* Erratum 4 (`RieSurfKin.tex:540`): `PhiForm_negSheetOffAxis_mem_Ioo_neg_pi_zero`,
  `sin_PhiForm_negSheetOffAxis_neg`, `erratum4_negSheet_boostPhiRaw_pos`,
  `erratum4_negSheet_initial_and_bounce`, `erratum4_negSheet_hamiltonian_sign`, and
  `erratum4_negSheet_deriv_reversal`.
* Erratum 5 (`RieSurfKin.tex:681-682`): `erratum5_arcoshApprox4SourceRaw_two_err` at `z = 2`.
* Erratum 6 (`RieSurfKin.tex:713`): `erratum6_not_summable_dilogSeries_witness` at
  `T = 19/20`, `ξ = 1/2`.

## Source correspondence

* `RieSurfKin.tex:268`: Erratum 1 (`fnTwist12Raw` sign reversal on `α̃ < 0`).
* `RieSurfKin.tex:345-347`: Erratum 2 (omitted factor `T` in `orbitTildeAlphaRaw`).
* `RieSurfKin.tex:438-439`: Erratum 3 (Weil--Petersson Poisson bracket `|{J, Φ}_{ω_WP}| = 1/2`).
* `RieSurfKin.tex:540`: Erratum 4 (missing sheet sign `ε` before `arccos` in `boostPhiRaw`).
* `RieSurfKin.tex:681-682`: Erratum 5 (`z⁴` vs. `z⁶` in the fourth `arcosh` asymptotic term).
* `RieSurfKin.tex:713`: Erratum 6 (divergence of the uncontinued dilogarithm series).
-/

public section

noncomputable section

open Complex Real Set

namespace Papers.arxiv_1608_05340

/-! ### 1. Concrete Intended-Domain Witnesses (`AdmissibleParam` and `admissibleOffAxisOpens`) -/

section IntendedDomainWitnesses

private lemma cos_pi_div_twelve_sq :
    Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
  have h2 := Real.cos_two_mul (Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h2
  linarith

private lemma two_mul_four_fifths_sq_cos_pi_div_twelve_sq :
    1 < 2 * (4 / 5 : ℝ) ^ 2 * Real.cos (Real.pi / 12) ^ 2 := by
  rw [cos_pi_div_twelve_sq]
  have h9 : (9 : ℝ) ^ 2 < (8 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : 9 < 8 * Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  linarith

private lemma mem_admissibleSet_of_two_mul_cos_sq {a α : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hα1 : -(Real.pi / 4) < tildeAlpha α) (hα2 : tildeAlpha α < Real.pi / 4)
    (h2ac : 1 < 2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2) : (a, α) ∈ admissibleSet := by
  have hcos : 0 < Real.cos (tildeAlpha α) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hden : 0 < Real.sqrt 2 * Real.cos (tildeAlpha α) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) hcos
  have hsq : 1 < (Real.sqrt 2 * Real.cos (tildeAlpha α) * a) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have h1 : 1 < Real.sqrt 2 * Real.cos (tildeAlpha α) * a := by
    nlinarith [mul_pos hden ha0]
  have ha_low : (Real.sqrt 2 * Real.cos (tildeAlpha α))⁻¹ < a := by
    have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hden)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at hmul
  exact mem_admissibleSet_iff.mpr ⟨hα1, hα2, ha_low, ha1⟩

private lemma nineteen_div_twenty_mem_Ioo : (19 / 20 : ℝ) ∈ Set.Ioo TReg 1 := by
  have h29 : (2 * Real.sqrt 2) ^ 2 < (29 / 10 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2s : 2 * Real.sqrt 2 < 29 / 10 := by nlinarith [Real.sqrt_nonneg 2]
  have hsq : TReg ^ 2 < (19 / 20 : ℝ) ^ 2 := by rw [TReg_sq]; linarith
  exact ⟨by nlinarith [TReg_pos], by norm_num⟩

/-- Membership of the negative-sheet witness `(4 / 5, π / 6)` in `admissibleSet`. -/
theorem negSheet_mem_admissibleSet : ((4 / 5 : ℝ), Real.pi / 6) ∈ admissibleSet := by
  have ht : tildeAlpha (Real.pi / 6) = -(Real.pi / 12) := by
    rw [tildeAlpha_def]; ring
  refine mem_admissibleSet_of_two_mul_cos_sq (by norm_num) (by norm_num)
    (by rw [ht]; linarith [Real.pi_pos]) (by rw [ht]; linarith [Real.pi_pos]) ?_
  rw [ht, Real.cos_neg]
  exact two_mul_four_fifths_sq_cos_pi_div_twelve_sq

/-- Concrete negative-sheet parameter witness `(a = 4 / 5, α = π / 6) ∈ 𝒜`. -/
def negSheetParam : AdmissibleParam :=
  ⟨4 / 5, Real.pi / 6, negSheet_mem_admissibleSet⟩

@[simp] theorem negSheetParam_a : negSheetParam.a = 4 / 5 := by rfl
@[simp] theorem negSheetParam_α : negSheetParam.α = Real.pi / 6 := by rfl

theorem tildeAlpha_negSheetParam : tildeAlpha negSheetParam.α = -(Real.pi / 12) := by
  rw [negSheetParam_α, tildeAlpha_def]; ring

theorem negSheetParam_αt_neg : negSheetParam.αt < 0 := by
  rw [AdmissibleParam.αt_def, tildeAlpha_negSheetParam]; linarith [Real.pi_pos]

theorem sheetSign_negSheetParam : sheetSign negSheetParam.α = -1 :=
  sheetSign_of_neg (by simpa [AdmissibleParam.αt_def] using negSheetParam_αt_neg)

/-- Membership of the positive-sheet witness `(4 / 5, π / 3)` in `admissibleSet`. -/
theorem posSheet_mem_admissibleSet : ((4 / 5 : ℝ), Real.pi / 3) ∈ admissibleSet := by
  have ht : tildeAlpha (Real.pi / 3) = Real.pi / 12 := by
    rw [tildeAlpha_def]; ring
  refine mem_admissibleSet_of_two_mul_cos_sq (by norm_num) (by norm_num)
    (by rw [ht]; linarith [Real.pi_pos]) (by rw [ht]; linarith [Real.pi_pos]) ?_
  rw [ht]
  exact two_mul_four_fifths_sq_cos_pi_div_twelve_sq

/-- Concrete positive-sheet parameter witness `(a = 4 / 5, α = π / 3) ∈ 𝒜`. -/
def posSheetParam : AdmissibleParam :=
  ⟨4 / 5, Real.pi / 3, posSheet_mem_admissibleSet⟩

@[simp] theorem posSheetParam_a : posSheetParam.a = 4 / 5 := by rfl
@[simp] theorem posSheetParam_α : posSheetParam.α = Real.pi / 3 := by rfl

theorem tildeAlpha_posSheetParam : tildeAlpha posSheetParam.α = Real.pi / 12 := by
  rw [posSheetParam_α, tildeAlpha_def]; ring

theorem posSheetParam_αt_pos : 0 < posSheetParam.αt := by
  rw [AdmissibleParam.αt_def, tildeAlpha_posSheetParam]; linarith [Real.pi_pos]

theorem sheetSign_posSheetParam : sheetSign posSheetParam.α = 1 :=
  sheetSign_of_pos (by simpa [AdmissibleParam.αt_def] using posSheetParam_αt_pos)

/-- Lift of `negSheetParam` to the off-axis smooth submanifold `admissibleOffAxisOpens`. -/
def negSheetOffAxis : admissibleOffAxisOpens :=
  ⟨(negSheetParam.a, negSheetParam.α), mem_admissibleOffAxisOpens_iff.mpr
    ⟨negSheetParam.mem, by simpa [AdmissibleParam.αt_def] using negSheetParam_αt_neg.ne⟩⟩

@[simp] theorem negSheetOffAxis_coe :
    (negSheetOffAxis : ℝ × ℝ) = (4 / 5, Real.pi / 6) := by rfl

/-- Lift of `posSheetParam` to the off-axis smooth submanifold `admissibleOffAxisOpens`. -/
def posSheetOffAxis : admissibleOffAxisOpens :=
  ⟨(posSheetParam.a, posSheetParam.α), mem_admissibleOffAxisOpens_iff.mpr
    ⟨posSheetParam.mem, by simpa [AdmissibleParam.αt_def] using posSheetParam_αt_pos.ne'⟩⟩

@[simp] theorem posSheetOffAxis_coe :
    (posSheetOffAxis : ℝ × ℝ) = (4 / 5, Real.pi / 3) := by rfl

end IntendedDomainWitnesses

/-! ### 2. Erratum 2: Missing Factor `T` in Raw Isoperimetric Orbit `α̃` -/

section Erratum2IsoperimetricOrbit

/-- Un-corrected source formula for the shifted angular coordinate `α̃` along an isoperimetric
orbit, omitting the factor `T` in the numerator. -/
def orbitTildeAlphaRaw (T φ : ℝ) : ℝ :=
  Real.arctan ((Real.sqrt 2 * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) * Real.sin φ) /
    (2 * Real.sqrt (3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8))))

theorem orbitTildeAlphaRaw_def (T φ : ℝ) :
    orbitTildeAlphaRaw T φ =
      Real.arctan ((Real.sqrt 2 * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) * Real.sin φ) /
        (2 * Real.sqrt (3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8)))) := by
  rfl

/-- Un-corrected source orbital angle `α_raw(T, φ) = π / 4 + α̃_raw(T, φ)`. -/
def orbitAlphaRaw (T φ : ℝ) : ℝ := Real.pi / 4 + orbitTildeAlphaRaw T φ

theorem orbitAlphaRaw_def (T φ : ℝ) :
    orbitAlphaRaw T φ = Real.pi / 4 + orbitTildeAlphaRaw T φ := by rfl

@[simp]
theorem tildeAlpha_orbitAlphaRaw (T φ : ℝ) :
    tildeAlpha (orbitAlphaRaw T φ) = orbitTildeAlphaRaw T φ := by
  rw [tildeAlpha_def, orbitAlphaRaw_def]; ring

theorem tan_orbitTildeAlphaCorr_eq_mul_tan_orbitTildeAlphaRaw (T φ : ℝ) :
    Real.tan (orbitTildeAlphaCorr T φ) = T * Real.tan (orbitTildeAlphaRaw T φ) := by
  rw [orbitTildeAlphaCorr_def, orbitTildeAlphaRaw_def, Real.tan_arctan, Real.tan_arctan]
  ring

/-- Exact squared tangent identity for the un-corrected source formula `orbitTildeAlphaRaw`,
missing the factor `T²` present in `tan_sq_orbitTildeAlphaCorr`. -/
theorem tan_sq_orbitTildeAlphaRaw {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    Real.tan (orbitTildeAlphaRaw T φ) ^ 2 =
      ((2 + T ^ 2) * orbitA T φ ^ 2 - 2 * (orbitA T φ ^ 2) ^ 2 - 1) /
        (T ^ 2 - orbitA T φ ^ 2) := by
  have hT_pos : 0 < T := lt_of_lt_of_le TReg_pos hT0
  have hcorr := tan_sq_orbitTildeAlphaCorr hT0 hT1 φ
  rw [tan_orbitTildeAlphaCorr_eq_mul_tan_orbitTildeAlphaRaw, mul_pow, mul_div_assoc] at hcorr
  exact mul_left_cancel₀ (pow_ne_zero 2 hT_pos.ne') hcorr

/-- At the witness `T = 19 / 20`, `φ = π / 2`, we have `T ∈ (T_reg, 1)` and the raw orbit
point `(orbitA (19 / 20) (π / 2), orbitAlphaRaw (19 / 20) (π / 2))` lies in `admissibleSet`. -/
theorem orbitAlphaRaw_mem_admissibleSet_witness :
    (19 / 20 : ℝ) ∈ Set.Ioo TReg 1 ∧
      (orbitA (19 / 20) (Real.pi / 2), orbitAlphaRaw (19 / 20) (Real.pi / 2)) ∈ admissibleSet := by
  have hT := nineteen_div_twenty_mem_Ioo
  refine ⟨hT, ?_⟩
  have ha_pos := orbitA_pos hT.1.le hT.2 (Real.pi / 2)
  have hx : orbitA (19 / 20) (Real.pi / 2) ^ 2 = 1161 / 1600 := by
    rw [orbitA_sq hT.1.le hT.2 (Real.pi / 2), Real.cos_pi_div_two]
    norm_num
  have ha_lt_one : orbitA (19 / 20) (Real.pi / 2) < 1 := by nlinarith
  have htan2 : Real.tan (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ^ 2 = 67921 / 226400 := by
    rw [tan_sq_orbitTildeAlphaRaw hT.1.le hT.2 (Real.pi / 2), hx]; norm_num
  have htan_bd : -1 < Real.tan (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ∧
      Real.tan (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) < 1 := by
    have : Real.tan (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ^ 2 < 1 := by
      rw [htan2]; norm_num
    exact ⟨by nlinarith, by nlinarith⟩
  have harctan_tan :
      Real.arctan (Real.tan (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2))) =
        orbitTildeAlphaRaw (19 / 20) (Real.pi / 2) := by
    rw [orbitTildeAlphaRaw_def, Real.tan_arctan]
  have hα1 : -(Real.pi / 4) < tildeAlpha (orbitAlphaRaw (19 / 20) (Real.pi / 2)) := by
    rw [tildeAlpha_orbitAlphaRaw, ← harctan_tan, ← Real.arctan_one, ← Real.arctan_neg,
      Real.arctan_lt_arctan_iff]
    exact htan_bd.1
  have hα2 : tildeAlpha (orbitAlphaRaw (19 / 20) (Real.pi / 2)) < Real.pi / 4 := by
    rw [tildeAlpha_orbitAlphaRaw, ← harctan_tan, ← Real.arctan_one, Real.arctan_lt_arctan_iff]
    exact htan_bd.2
  have hα1' : -(Real.pi / 4) < orbitTildeAlphaRaw (19 / 20) (Real.pi / 2) := by
    rwa [← tildeAlpha_orbitAlphaRaw]
  have hα2' : orbitTildeAlphaRaw (19 / 20) (Real.pi / 2) < Real.pi / 4 := by
    rwa [← tildeAlpha_orbitAlphaRaw]
  have hcos_pos : 0 < Real.cos (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα1', Real.pi_pos], by linarith [hα2', Real.pi_pos]⟩
  have hcos2 : 1 + Real.tan (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ^ 2 =
      (Real.cos (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    have htrig := Real.sin_sq_add_cos_sq (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2))
    field_simp [hcos_pos.ne']; linarith
  have h2ac : 1 < 2 * orbitA (19 / 20) (Real.pi / 2) ^ 2 *
      Real.cos (tildeAlpha (orbitAlphaRaw (19 / 20) (Real.pi / 2))) ^ 2 := by
    have hc2 : 0 < Real.cos (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ^ 2 :=
      sq_pos_of_pos hcos_pos
    have hlt : (Real.cos (orbitTildeAlphaRaw (19 / 20) (Real.pi / 2)) ^ 2)⁻¹ <
        2 * orbitA (19 / 20) (Real.pi / 2) ^ 2 := by
      rw [← hcos2, htan2, hx]; norm_num
    have hmul := mul_lt_mul_of_pos_right hlt hc2
    rw [inv_mul_cancel₀ hc2.ne'] at hmul
    simpa [tildeAlpha_orbitAlphaRaw] using hmul
  exact mem_admissibleSet_of_two_mul_cos_sq ha_pos ha_lt_one hα1 hα2 h2ac

/-- General disproof of Erratum 2: for every `T ∈ (T_reg, 1)` and `φ` with `sin φ ≠ 0` such that
the raw orbit point lies in `admissibleSet`, the true octagon perimeter strictly exceeds
`16 * artanh T`. -/
theorem perimVal_orbitAlphaRaw_gt_of_sin_ne_zero {T φ : ℝ}
    (hT : T ∈ Set.Ioo TReg 1) (hsin : Real.sin φ ≠ 0)
    (hmem : (orbitA T φ, orbitAlphaRaw T φ) ∈ admissibleSet) :
    16 * Real.artanh T < perimVal (orbitA T φ) (orbitAlphaRaw T φ) := by
  let p : AdmissibleParam := ⟨orbitA T φ, orbitAlphaRaw T φ, hmem⟩
  set S : ℝ := tanhPerim (perimVal (orbitA T φ) (orbitAlphaRaw T φ)) ^ 2
  set S₀ : ℝ := T ^ 2
  set x : ℝ := orbitA T φ ^ 2
  have hp_a : p.a = orbitA T φ := rfl
  have hp_αt : p.αt = orbitTildeAlphaRaw T φ := by
    rw [AdmissibleParam.αt_def, tildeAlpha_orbitAlphaRaw]
  have hT_pos : 0 < T := lt_trans TReg_pos hT.1
  have hS0_lt : S₀ < 1 := by dsimp [S₀]; nlinarith [hT.2]
  have hx_pos : 0 < x := sq_pos_of_pos (orbitA_pos hT.1.le hT.2 φ)
  have hu_pos : 0 < S - x := by
    simpa [S, x, hp_a] using sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
  have hu0_pos : 0 < S₀ - x := sub_pos.mpr (orbitA_sq_lt_sq hT.1.le hT.2 φ)
  have htan_ne : Real.tan (orbitTildeAlphaRaw T φ) ≠ 0 := by
    rw [orbitTildeAlphaRaw_def, Real.tan_arctan]
    have hD : 0 < Real.sqrt ((2 + T ^ 2) ^ 2 - 8) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (eight_lt_two_add_sq_sq hT.1))
    have hrad : 0 < 3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) := by
      rw [show 3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) =
          4 * (S₀ - x) by dsimp [S₀, x]; rw [orbitA_sq hT.1.le hT.2 φ]; ring]
      positivity
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' hD.ne') hsin)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hrad).ne')
  have ht2_pos : 0 < Real.tan (orbitTildeAlphaRaw T φ) ^ 2 := sq_pos_iff.mpr htan_ne
  have hEq1 : (S - x) * Real.tan (orbitTildeAlphaRaw T φ) ^ 2 =
      S * ((2 + S) * x - 2 * x ^ 2 - 1) := by
    simpa [S, x, hp_a, hp_αt] using tan_sq_αt_eq p
  have hEq2 : (S₀ - x) * Real.tan (orbitTildeAlphaRaw T φ) ^ 2 =
      (2 + S₀) * x - 2 * x ^ 2 - 1 := by
    have hraw := tan_sq_orbitTildeAlphaRaw hT.1.le hT.2 φ
    rw [hraw, mul_div_cancel₀ _ hu0_pos.ne']
  have hpoly_id (s : ℝ) :
      s * ((2 + s) * x - 2 * x ^ 2 - 1) = (s - x) * (x * s - (1 - x) ^ 2) - x * (1 - x) ^ 2 := by
    ring
  have hS0_lt_S : S₀ < S := by
    by_contra hle; push Not at hle
    have hid :
        (S - x) * (S₀ * ((2 + S₀) * x - 2 * x ^ 2 - 1)) -
          (S₀ - x) * (S * ((2 + S) * x - 2 * x ^ 2 - 1)) =
        (S₀ - S) * (x * (S - x) * (S₀ - x) + x * (1 - x) ^ 2) := by
      rw [hpoly_id S₀, hpoly_id S]; ring
    rw [← hEq1, ← hEq2] at hid
    have hlhs :
        (S - x) * (S₀ * ((S₀ - x) * Real.tan (orbitTildeAlphaRaw T φ) ^ 2)) -
          (S₀ - x) * ((S - x) * Real.tan (orbitTildeAlphaRaw T φ) ^ 2) =
        (S - x) * (S₀ - x) * (S₀ - 1) * Real.tan (orbitTildeAlphaRaw T φ) ^ 2 := by ring
    have hneg : (S - x) * (S₀ - x) * (S₀ - 1) * Real.tan (orbitTildeAlphaRaw T φ) ^ 2 < 0 := by
      have h1S0 : S₀ - 1 < 0 := by linarith
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos hu_pos hu0_pos) h1S0) ht2_pos
    have hnonneg : 0 ≤ (S₀ - S) * (x * (S - x) * (S₀ - x) + x * (1 - x) ^ 2) := by
      have hdiff : 0 ≤ S₀ - S := sub_nonneg.mpr hle
      positivity
    linarith
  have hT_lt_tanh : T < tanhPerim (perimVal (orbitA T φ) (orbitAlphaRaw T φ)) := by
    have hp_pos : 0 < tanhPerim (perimVal (orbitA T φ) (orbitAlphaRaw T φ)) := tanhPerim_pos p
    dsimp [S, S₀] at hS0_lt_S
    nlinarith
  have hT_eq : T = Real.tanh (Real.artanh T) :=
    (Real.tanh_artanh ⟨by linarith [TReg_pos], hT.2⟩).symm
  have hT_lt_tanh' :
      Real.tanh (Real.artanh T) < Real.tanh (perimVal (orbitA T φ) (orbitAlphaRaw T φ) / 16) := by
    rwa [← hT_eq, ← tanhPerim_def]
  rw [Real.tanh_lt_tanh_iff] at hT_lt_tanh'
  linarith

/-- Concrete witness disproof of Erratum 2 at `T = 19 / 20`, `φ = π / 2`. -/
theorem perimVal_orbitAlphaRaw_ne_witness :
    perimVal (orbitA (19 / 20) (Real.pi / 2)) (orbitAlphaRaw (19 / 20) (Real.pi / 2)) ≠
      16 * Real.artanh (19 / 20) :=
  (perimVal_orbitAlphaRaw_gt_of_sin_ne_zero orbitAlphaRaw_mem_admissibleSet_witness.1
    (by simp) orbitAlphaRaw_mem_admissibleSet_witness.2).ne'

end Erratum2IsoperimetricOrbit

/-! ### 3. Concrete Counterexamples for Notes 1, 3, 5, and 6 -/

section ConcreteErrataWitnesses

/-- Concrete witness disproof of Erratum 1 at `negSheetParam = (4 / 5, π / 6)` with
`v = (1, 0)` and `w = (0, 1)`: the raw Fenchel--Nielsen wedge equals `-wpDensity (4 / 5) (π / 6) ≠
wpDensity (4 / 5) (π / 6)`. -/
theorem erratum1_negSheet_wedge_raw :
    fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (4 / 5, Real.pi / 6) (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (4 / 5, Real.pi / 6) (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (4 / 5, Real.pi / 6) (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (4 / 5, Real.pi / 6) (1, 0) =
      -wpDensity (4 / 5) (Real.pi / 6) ∧
    fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (4 / 5, Real.pi / 6) (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (4 / 5, Real.pi / 6) (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ fnLength12 q.1) (4 / 5, Real.pi / 6) (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ fnTwist12Raw q.1 q.2) (4 / 5, Real.pi / 6) (1, 0) ≠
      wpDensity (4 / 5) (Real.pi / 6) := by
  have hwedge := fnLength12_wedge_fnTwist12Raw_of_neg negSheetParam negSheetParam_αt_neg
    (1, 0) (0, 1)
  simp only [negSheetParam_a, negSheetParam_α, mul_one, mul_zero, sub_zero] at hwedge
  have hpos : 0 < wpDensity (4 / 5) (Real.pi / 6) := by
    simpa [negSheetParam_a, negSheetParam_α] using wpDensity_pos negSheetParam
  refine ⟨hwedge, ?_⟩
  rw [hwedge]
  linarith

/-- Concrete positive-sheet witness disproof of Erratum 3 at `(4 / 5, π / 3)`:
`{J, Φ}_{ω_WP} = -1 / 2 ≠ 1`. -/
theorem erratum3_posSheet_poissonBracket :
    wpTwoFormOffAxis.poissonBracket JForm PhiForm posSheetOffAxis = -(1 / 2) ∧
      wpTwoFormOffAxis.poissonBracket JForm PhiForm posSheetOffAxis ≠ 1 ∧
      |wpTwoFormOffAxis.poissonBracket JForm PhiForm posSheetOffAxis| ≠ 1 := by
  obtain ⟨_, hJ, _⟩ := wpTwoFormOffAxis_poissonBracket_Phi_J posSheetOffAxis
  obtain ⟨hne, _, hne_abs⟩ := wpTwoFormOffAxis_poissonBracket_J_Phi_ne_one posSheetOffAxis
  exact ⟨hJ, hne, hne_abs⟩

/-- Concrete negative-sheet witness disproof of Erratum 3 at `(4 / 5, π / 6)`:
`{J, Φ}_{ω_WP} = -1 / 2 ≠ 1`. -/
theorem erratum3_negSheet_poissonBracket :
    wpTwoFormOffAxis.poissonBracket JForm PhiForm negSheetOffAxis = -(1 / 2) ∧
      wpTwoFormOffAxis.poissonBracket JForm PhiForm negSheetOffAxis ≠ 1 ∧
      |wpTwoFormOffAxis.poissonBracket JForm PhiForm negSheetOffAxis| ≠ 1 := by
  obtain ⟨_, hJ, _⟩ := wpTwoFormOffAxis_poissonBracket_Phi_J negSheetOffAxis
  obtain ⟨hne, _, hne_abs⟩ := wpTwoFormOffAxis_poissonBracket_J_Phi_ne_one negSheetOffAxis
  exact ⟨hJ, hne, hne_abs⟩

/-- Concrete witness disproof of Erratum 5 at `z = 2`: the raw four-term expansion differs
from `Real.arcosh 2` by at least `1 / 512`. -/
theorem erratum5_arcoshApprox4SourceRaw_two_err :
    (1 / 512 : ℝ) ≤ |Real.arcosh 2 - arcoshApprox4SourceRaw 2| ∧
      arcoshApprox4SourceRaw 2 ≠ Real.arcosh 2 := by
  have hlo : (1 / 512 : ℝ) ≤ |Real.arcosh 2 - arcoshApprox4SourceRaw 2| := by
    simpa [show (1 / (32 * (2 : ℝ) ^ 4) : ℝ) = 1 / 512 by norm_num] using
      arcoshApprox4SourceRaw_err_lower (z := 2) le_rfl
  refine ⟨hlo, fun h ↦ ?_⟩
  rw [h, sub_self, abs_zero] at hlo
  norm_num at hlo

/-- Concrete witness disproof of Erratum 6 at `T = 19 / 20`, `ξ = 1 / 2` (inside the domain
`T_reg < T < 1`, `0 < ξ < √(2T² - 1)`): the uncontinued dilogarithm power series diverges. -/
theorem erratum6_not_summable_dilogSeries_witness :
    (19 / 20 : ℝ) ∈ Set.Ioo TReg 1 ∧
      (1 / 2 : ℝ) < Real.sqrt (2 * (19 / 20 : ℝ) ^ 2 - 1) ∧
      (FAsympC (19 / 20) (1 / 2)).im = 0 ∧
      ¬ Summable (fun p : ℕ ↦
        (1 - ((((19 / 20 : ℝ) + (1 / 2 : ℝ)) / ((19 / 20 : ℝ) - 1) : ℝ) : ℂ)) ^ (p + 1) /
          (p + 1 : ℂ) ^ 2) := by
  have hT := nineteen_div_twenty_mem_Ioo
  have hξ_lt : (1 / 2 : ℝ) < Real.sqrt (2 * (19 / 20 : ℝ) ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨hT, hξ_lt, im_FAsympC_eq_zero hT.1 hT.2 (by norm_num) hξ_lt,
    not_summable_dilogSeries_T_term hT.1 hT.2 (by norm_num)⟩

end ConcreteErrataWitnesses

/-! ### 4. Erratum 4: Missing Sheet Sign `ε` in `boostPhiRaw` on `negSheetOffAxis` -/

section Erratum4NegativeSheet

private lemma sheetSign_negSheetOffAxis : sheetSign negSheetOffAxis.1.2 = -1 := by
  have hα : negSheetOffAxis.1.2 = negSheetParam.α :=
    (congrArg Prod.snd negSheetOffAxis_coe).trans negSheetParam_α.symm
  rw [hα, sheetSign_negSheetParam]

private lemma boostPhiRaw_negSheet_eq_neg (τ : ℝ) :
    boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ =
      -boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ := by
  rw [boostPhiRaw_def, boostPhiCorr_def, neg_one_mul, neg_neg]

/-- On the negative-sheet witness `negSheetOffAxis`, `sin (PhiForm negSheetOffAxis) < 0`. -/
theorem sin_PhiForm_negSheetOffAxis_neg : Real.sin (PhiForm negSheetOffAxis) < 0 := by
  have hpos := sin_PhiForm_mul_sheetSign_pos negSheetOffAxis
  rw [sheetSign_negSheetOffAxis, mul_neg_one] at hpos
  linarith

/-- On the negative-sheet witness `negSheetOffAxis`, `PhiForm negSheetOffAxis ∈ (-π, 0)`. -/
theorem PhiForm_negSheetOffAxis_mem_Ioo_neg_pi_zero :
    PhiForm negSheetOffAxis ∈ Set.Ioo (-Real.pi) 0 := by
  have hmem := PhiForm_mem_Ioo_neg_pi_pi negSheetOffAxis
  have hsin := sin_PhiForm_negSheetOffAxis_neg
  refine ⟨hmem.1, ?_⟩
  by_contra hge; push Not at hge
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi hge hmem.2.le]

/-- Concrete Erratum 4 disproof at `negSheetOffAxis`: for every boost time `τ`, the un-signed
source formula `boostPhiRaw` remains strictly positive and disagrees with `boostPhiCorr (-1)`. -/
theorem erratum4_negSheet_boostPhiRaw_pos (τ : ℝ) :
    0 < boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ ∧
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ ≠
        boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ := by
  have hr := boostX_div_sqrt_mem_Ioo (C := 0) le_rfl
    (sq_pos_of_pos (JForm_pos_offAxis negSheetOffAxis)) sin_PhiForm_negSheetOffAxis_neg.ne τ
  have hpos : 0 < boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ := by
    rw [boostPhiRaw_def]; exact Real.arccos_pos.mpr hr.2
  refine ⟨hpos, ?_⟩
  rw [boostPhiRaw_negSheet_eq_neg] at hpos ⊢
  linarith

/-- Concrete Erratum 4 disproof at `negSheetOffAxis`: `boostPhiCorr (-1)` recovers the initial
angle `Φ₀` at `τ = 0` and `-π / 2` at the bounce `τ_b`, whereas `boostPhiRaw` produces `-Φ₀ ≠ Φ₀`
and `π / 2 ≠ -(π / 2)`. -/
theorem erratum4_negSheet_initial_and_bounce :
    boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) 0 =
        PhiForm negSheetOffAxis ∧
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) 0 =
        -PhiForm negSheetOffAxis ∧
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) 0 ≠
        PhiForm negSheetOffAxis ∧
      boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)
          (bounceTau 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) = -(Real.pi / 2) ∧
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)
          (bounceTau 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) = Real.pi / 2 ∧
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)
          (bounceTau 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) ≠
        -(Real.pi / 2) := by
  have hJ0 : 0 < JForm negSheetOffAxis := JForm_pos_offAxis negSheetOffAxis
  have hC_lt : (0 : ℝ) < JForm negSheetOffAxis ^ 2 := sq_pos_of_pos hJ0
  have hPhi_neg : PhiForm negSheetOffAxis < 0 := PhiForm_negSheetOffAxis_mem_Ioo_neg_pi_zero.2
  have hsin_neg := sin_PhiForm_negSheetOffAxis_neg
  have hcorr0 :
      boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) 0 =
        PhiForm negSheetOffAxis :=
    boostPhiCorr_zero (Or.inr rfl) hC_lt (PhiForm_mem_Ioo_neg_pi_pi negSheetOffAxis) (by linarith)
  have hraw0 :
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) 0 =
        -PhiForm negSheetOffAxis := by
    rw [boostPhiRaw_negSheet_eq_neg, hcorr0]
  have hcorrb :
      boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)
          (bounceTau 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) = -(Real.pi / 2) := by
    rw [boostPhiCorr_bounceTau le_rfl hC_lt hJ0 hsin_neg.ne, bouncePhi_def]; ring
  have hrawb :
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)
          (bounceTau 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) = Real.pi / 2 := by
    rw [boostPhiRaw_negSheet_eq_neg, hcorrb]; ring
  exact ⟨hcorr0, hraw0, by rw [hraw0]; linarith, hcorrb, hrawb,
    by rw [hrawb]; linarith [Real.pi_pos]⟩

/-- Concrete Erratum 4 disproof at `negSheetOffAxis`: evaluating the boost Hamiltonian along
`boostPhiRaw` reverses the conserved value `boostHamiltonian 0 negSheetOffAxis < 0`. -/
theorem erratum4_negSheet_hamiltonian_sign (τ : ℝ) :
    Real.sqrt (boostJ 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ ^ 2 - 0) *
        Real.sin (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ) =
      -(boostHamiltonian 0 negSheetOffAxis) ∧
    Real.sqrt (boostJ 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ ^ 2 - 0) *
        Real.sin (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ) ≠
      boostHamiltonian 0 negSheetOffAxis := by
  have hC_lt : (0 : ℝ) < JForm negSheetOffAxis ^ 2 :=
    sq_pos_of_pos (JForm_pos_offAxis negSheetOffAxis)
  have hsin_neg := sin_PhiForm_negSheetOffAxis_neg
  have hcons := boostHamiltonian_conserved (Or.inr rfl) le_rfl hC_lt (by linarith) τ
  have heq :
      Real.sqrt (boostJ 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ ^ 2 - 0) *
          Real.sin (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ) =
        -(boostHamiltonian 0 negSheetOffAxis) := by
    rw [boostPhiRaw_negSheet_eq_neg, Real.sin_neg, mul_neg, hcons, boostHamiltonian_def]
  have hH_neg : boostHamiltonian 0 negSheetOffAxis < 0 := by
    rw [boostHamiltonian_def]
    exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by simpa using hC_lt)) hsin_neg
  exact ⟨heq, by rw [heq]; linarith⟩

/-- Concrete Erratum 4 disproof at `negSheetOffAxis`: `boostPhiCorr (-1)` is strictly increasing
and solves Hamilton's equation `{Φ, H}_{darboux}`, whereas `boostPhiRaw` is strictly decreasing
and negates `∂_τ Φ` everywhere, failing Hamilton's equation at `τ = 0`. -/
theorem erratum4_negSheet_deriv_reversal :
    StrictAnti (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) ∧
      StrictMono (boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) ∧
      (∀ τ : ℝ,
        deriv (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) τ =
          -deriv (boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) τ) ∧
      deriv (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) 0 ≠
        darbouxTwoFormOffAxis.poissonBracket PhiForm (boostHamiltonian 0) negSheetOffAxis := by
  have hJ0 : 0 < JForm negSheetOffAxis := JForm_pos_offAxis negSheetOffAxis
  have hC_lt : (0 : ℝ) < JForm negSheetOffAxis ^ 2 := sq_pos_of_pos hJ0
  have hsin_neg := sin_PhiForm_negSheetOffAxis_neg
  have hεsin : 0 < (-1 : ℝ) * Real.sin (PhiForm negSheetOffAxis) := by linarith
  have hmono :
      StrictMono (boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) :=
    strictMono_boostPhiCorr_of_neg le_rfl hC_lt hJ0 hsin_neg
  have hraw_eq :
      boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) =
        fun τ ↦ -boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis) τ :=
    funext boostPhiRaw_negSheet_eq_neg
  have hderiv : ∀ τ : ℝ,
      deriv (boostPhiRaw 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) τ =
        -deriv (boostPhiCorr (-1) 0 (JForm negSheetOffAxis) (PhiForm negSheetOffAxis)) τ := by
    intro τ
    have hd := hasDerivAt_boostPhiCorr (Or.inr rfl) le_rfl hC_lt hεsin τ
    rw [hraw_eq, hd.fun_neg.deriv, hd.deriv]
  let x₀ : offAxisCasimirOpen 0 := ⟨negSheetOffAxis.1, mem_offAxisCasimirOpen_zero negSheetOffAxis⟩
  have hmatch := (hasDerivAt_boost_at_zero_eq_poissonBracket le_rfl x₀).2
  rw [Subtype.ext (offAxisCasimirIncl_coe 0 x₀) |>.trans rfl, sheetSign_negSheetOffAxis] at hmatch
  have hpb_pos :
      0 < darbouxTwoFormOffAxis.poissonBracket PhiForm (boostHamiltonian 0) negSheetOffAxis := by
    rw [darbouxTwoFormOffAxis_poissonBracket_Phi_boostHamiltonian hC_lt]
    exact mul_pos_of_neg_of_neg
      (neg_lt_zero.mpr (div_pos hJ0 (Real.sqrt_pos.mpr (sub_pos.mpr hC_lt)))) hsin_neg
  refine ⟨by rw [hraw_eq]; exact hmono.neg, hmono, hderiv, ?_⟩
  rw [hderiv 0, hmatch.deriv]; linarith

end Erratum4NegativeSheet

end Papers.arxiv_1608_05340

end
