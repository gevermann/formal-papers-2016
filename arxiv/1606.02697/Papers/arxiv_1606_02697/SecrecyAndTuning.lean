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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Secrecy Rate vs. Unconditional Security and Parameter Tuning

This module formalizes Sections 3A and 3B of Laszlo B. Kish and Claes G. Granqvist,
*Comments On "A New Transient Attack On The Kish Key Distribution System"* (`arXiv:1606.02697`,
`paper.md`, lines 49–70).

## Main definitions

- `Papers.arxiv_1606_02697.binEntropyBits`: base-2 Shannon binary entropy
  `H₂(p) = Real.binEntropy p / Real.log 2`.
- `Papers.arxiv_1606_02697.secrecyRate`: binary symmetric wiretap secrecy rate
  `R_s(q, p) = max 0 (H₂(p) - H₂(q))`, where `q` is the Alice–Bob bit-error probability and `p` is
  Eve's guessing probability (`paper.md:53–57`).
- `Papers.arxiv_1606_02697.tuningGuessProb`: the paper's two-parameter security scaling example
  `p(x, y) = 1/2 + x y`, where `x` represents cable length and `y` reduced bandwidth
  (`paper.md:68`).

## Main results

- `secrecyRate_fails_to_measure_security`: for every `ε ∈ (0, 1/4)`, there exist two systems
  `(q₁, p₁)` and `(q₂, p₂)` with identical strictly positive secrecy rate where `p₁ ∈ (1/2, 1/2+ε)`
  (arbitrarily strong security) and `p₂ ∈ (1 - ε, 1)` (arbitrarily poor security) (`paper.md:55`).
- `secrecyRate_zero_strictAnti` and `secrecyRate_tendsto_zero_error`: in the negligible bit-error
  regime `q → 0⁺`, `R_s(q, p) → H₂(p)` is strictly decreasing in `p ∈ [1/2, 1]` (`paper.md:57`).
- `tuningGuessProb_tendsto_bandwidth`, `tuningGuessProb_tendsto_length`, and
  `tuningGuessProb_arbitrary_security_fixed_length`: perfect security `p → 1/2` is approached
  even when cable length `x > 0` remains finite and fixed (`paper.md:68`).
- `hasFDerivAt_tuningGuessProb_zero` and `mixed_second_deriv_tuningGuessProb_zero`: the
  first-order Taylor approximation of `p(x, y) = 1/2 + x y` at `(0, 0)` vanishes identically, so
  at least a second-order expansion is required (`paper.md:70`).
-/

public section

namespace Papers.arxiv_1606_02697

open Filter Topology

/-! ### Section 3A: Secrecy Rate as a Measure of Unconditional Security (`paper.md:49–57`) -/

/-- Base-2 Shannon binary entropy `H₂(p) = Real.binEntropy p / Real.log 2` in bits. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Binary symmetric channel secrecy rate `R_s(q, p) = max 0 (H₂(p) - H₂(q))`, where `q` is the
Alice–Bob bit-error probability and `p` is Eve's guessing probability (`paper.md:53`). -/
noncomputable def secrecyRate (q p : ℝ) : ℝ := max 0 (binEntropyBits p - binEntropyBits q)

/-- Base-2 binary entropy at `p = 0` is `0`. -/
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

/-- Base-2 binary entropy at `p = 1` is `0`. -/
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

/-- Base-2 binary entropy at `p = 1/2` is `1` bit. -/
theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  unfold binEntropyBits
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [one_div, Real.binEntropy_two_inv, div_self hlog]

/-- Continuity of base-2 binary entropy. -/
theorem continuous_binEntropyBits : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- The difference `H₂(p) - H₂(q)` equals the wiretap mutual-information difference
`I(A; B) - I(A; E) = (1 - H₂(q)) - (1 - H₂(p))`. -/
theorem secrecyRate_eq_mutualInfo_diff (q p : ℝ) :
    binEntropyBits p - binEntropyBits q = (1 - binEntropyBits q) - (1 - binEntropyBits p) := by
  ring

/-- Inadequacy of secrecy rate as a measure of unconditional security (`paper.md:55`): for every
`ε ∈ (0, 1/4)`, there exist two systems `(q₁, p₁)` and `(q₂, p₂)` with identical strictly positive
secrecy rate `R_s(q₁, p₁) = R_s(q₂, p₂) > 0`, where the first has arbitrarily strong security
(`1/2 < p₁ < 1/2 + ε`) while the second has arbitrarily poor security (`1 - ε < p₂ < 1`). -/
theorem secrecyRate_fails_to_measure_security {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ q₁ p₁ q₂ p₂ : ℝ,
      q₁ ∈ Set.Ioo 0 (1 / 2) ∧ q₂ ∈ Set.Ico 0 (1 / 2) ∧
      p₁ ∈ Set.Ioo (1 / 2) (1 / 2 + ε) ∧ p₂ ∈ Set.Ioo (1 - ε) 1 ∧
      0 < secrecyRate q₁ p₁ ∧ secrecyRate q₁ p₁ = secrecyRate q₂ p₂ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p₁ : ℝ := 1 / 2 + ε / 2
  let p₂ : ℝ := 1 - ε / 2
  have hp₁_def : p₁ = 1 / 2 + ε / 2 := rfl
  have hp₂_def : p₂ = 1 - ε / 2 := rfl
  have hp₁_mem : p₁ ∈ Set.Ioo (1 / 2) (1 / 2 + ε) := ⟨by linarith, by linarith⟩
  have hp₂_mem : p₂ ∈ Set.Ioo (1 - ε) 1 := ⟨by linarith, by linarith⟩
  have hp₁_lt_p₂ : p₁ < p₂ := by linarith
  have hp₁_Icc : p₁ ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by norm_num; linarith, by linarith⟩
  have hp₂_Icc : p₂ ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by norm_num; linarith, by linarith⟩
  have hH₂_pos : 0 < binEntropyBits p₂ :=
    div_pos (Real.binEntropy_pos (by linarith) (by linarith)) hlog
  have hH₂_lt_H₁ : binEntropyBits p₂ < binEntropyBits p₁ :=
    div_lt_div_of_pos_right (Real.binEntropy_strictAntiOn hp₁_Icc hp₂_Icc hp₁_lt_p₂) hlog
  have hH₁_lt_one : binEntropyBits p₁ < 1 := by
    rw [← binEntropyBits_half]
    have hhalf_Icc : (2⁻¹ : ℝ) ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨le_refl _, by norm_num⟩
    have hlt : (2⁻¹ : ℝ) < p₁ := by norm_num; linarith
    have hanti := Real.binEntropy_strictAntiOn hhalf_Icc hp₁_Icc hlt
    rw [binEntropyBits, binEntropyBits, one_div]
    exact div_lt_div_of_pos_right hanti hlog
  set target : ℝ := binEntropyBits p₁ - binEntropyBits p₂
  have htarget_pos : 0 < target := sub_pos.mpr hH₂_lt_H₁
  have htarget_lt_one : target < 1 := by linarith
  have hivt : target ∈ Set.Icc (binEntropyBits 0) (binEntropyBits (1 / 2)) := by
    rw [binEntropyBits_zero, binEntropyBits_half]
    exact ⟨htarget_pos.le, htarget_lt_one.le⟩
  obtain ⟨q₁, hq₁_Icc, hq₁_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    continuous_binEntropyBits.continuousOn hivt
  have hq₁_pos : 0 < q₁ := by
    rcases eq_or_lt_of_le hq₁_Icc.1 with h0 | hpos
    · exfalso
      rw [← h0, binEntropyBits_zero] at hq₁_eq
      linarith
    · exact hpos
  have hq₁_lt_half : q₁ < 1 / 2 := by
    rcases eq_or_lt_of_le hq₁_Icc.2 with hhalf | hlt
    · exfalso
      rw [hhalf, binEntropyBits_half] at hq₁_eq
      linarith
    · exact hlt
  refine ⟨q₁, p₁, 0, p₂, ⟨hq₁_pos, hq₁_lt_half⟩, ⟨le_refl 0, by norm_num⟩,
    hp₁_mem, hp₂_mem, ?_, ?_⟩
  · unfold secrecyRate
    rw [hq₁_eq]
    have hsub : binEntropyBits p₁ - target = binEntropyBits p₂ := by dsimp only [target]; ring
    rw [hsub, max_eq_right hH₂_pos.le]
    exact hH₂_pos
  · unfold secrecyRate
    rw [hq₁_eq, binEntropyBits_zero]
    have hsub : binEntropyBits p₁ - target = binEntropyBits p₂ := by dsimp only [target]; ring
    rw [hsub, sub_zero]

/-- When Alice and Bob's bit-error probability is zero (`q = 0`), secrecy rate `R_s(0, p) = H₂(p)`
is strictly decreasing in Eve's guessing probability `p ∈ [1/2, 1]` (`paper.md:57`). -/
theorem secrecyRate_zero_strictAnti :
    StrictAntiOn (secrecyRate 0) (Set.Icc (1 / 2) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ binEntropyBits p₁ :=
    div_nonneg (Real.binEntropy_nonneg (by linarith [hp₁.1]) hp₁.2) hlog.le
  have h2 : 0 ≤ binEntropyBits p₂ :=
    div_nonneg (Real.binEntropy_nonneg (by linarith [hp₂.1]) hp₂.2) hlog.le
  unfold secrecyRate
  rw [binEntropyBits_zero, sub_zero, sub_zero, max_eq_right h1, max_eq_right h2]
  have hp₁' : p₁ ∈ Set.Icc (2⁻¹ : ℝ) 1 := by simpa [one_div] using hp₁
  have hp₂' : p₂ ∈ Set.Icc (2⁻¹ : ℝ) 1 := by simpa [one_div] using hp₂
  exact div_lt_div_of_pos_right (Real.binEntropy_strictAntiOn hp₁' hp₂' hlt) hlog

/-- As Alice and Bob's bit-error probability `q → 0⁺`, the secrecy rate converges to `H₂(p)`,
explaining why secrecy rate and guessing probability agree qualitatively in the ultra-low-error
regime (`paper.md:57`). -/
theorem secrecyRate_tendsto_zero_error {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun q ↦ secrecyRate q p) (𝓝[≥] 0) (𝓝 (binEntropyBits p)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHp : 0 ≤ binEntropyBits p := div_nonneg (Real.binEntropy_nonneg hp0 hp1) hlog.le
  have hcont : Continuous (fun q ↦ secrecyRate q p) :=
    continuous_const.max (continuous_const.sub continuous_binEntropyBits)
  have hval : secrecyRate 0 p = binEntropyBits p := by
    unfold secrecyRate
    rw [binEntropyBits_zero, sub_zero, max_eq_right hHp]
  rw [← hval]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Section 3B: Parameter Tuning and Second-Order Taylor Expansion (`paper.md:59–70`) -/

/-- Illustrative two-parameter guessing probability `p(x, y) = 1/2 + x y`, where `x` represents
cable length and `y` represents reduced bandwidth (reciprocal bit-exchange time) (`paper.md:68`).
-/
noncomputable def tuningGuessProb (x y : ℝ) : ℝ := 1 / 2 + x * y

/-- For any fixed finite cable length `x`, perfect security `p = 1/2` is approached as the reduced
bandwidth `y → 0` (`paper.md:68`). -/
theorem tuningGuessProb_tendsto_bandwidth (x : ℝ) :
    Tendsto (fun y ↦ tuningGuessProb x y) (𝓝 0) (𝓝 (1 / 2)) := by
  have h : Continuous (fun y ↦ tuningGuessProb x y) := by
    unfold tuningGuessProb
    fun_prop
  simpa [tuningGuessProb] using h.tendsto 0

/-- For any fixed reduced bandwidth `y`, perfect security `p = 1/2` is approached as the cable
length `x → 0` (`paper.md:68`). -/
theorem tuningGuessProb_tendsto_length (y : ℝ) :
    Tendsto (fun x ↦ tuningGuessProb x y) (𝓝 0) (𝓝 (1 / 2)) := by
  have h : Continuous (fun x ↦ tuningGuessProb x y) := by
    unfold tuningGuessProb
    fun_prop
  simpa [tuningGuessProb] using h.tendsto 0

/-- For any fixed positive cable length `x > 0` and any desired security tolerance `ε > 0`, there
exists a positive reduced bandwidth `y > 0` achieving `p(x, y) < 1/2 + ε` without sending `x → 0`
(`paper.md:68`). -/
theorem tuningGuessProb_arbitrary_security_fixed_length {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ y : ℝ, 0 < y ∧ tuningGuessProb x y < 1 / 2 + ε := by
  refine ⟨ε / (2 * x), div_pos hε (by positivity), ?_⟩
  unfold tuningGuessProb
  have hxne : x ≠ 0 := hx.ne'
  have hmul : x * (ε / (2 * x)) = ε / 2 := by field_simp [hxne]
  linarith

/-- The Fréchet derivative of `(x, y) ↦ 1/2 + x y` at `(0, 0)` vanishes identically, so the
first-order Taylor polynomial at `(0, 0)` is constant `1/2` and fails to capture the bilinear
dependence (`paper.md:70`). -/
theorem hasFDerivAt_tuningGuessProb_zero :
    HasFDerivAt (fun p : ℝ × ℝ ↦ tuningGuessProb p.1 p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
  have hmul : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (0, 0) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ))))
  have hadd := hmul.const_add (1 / 2 : ℝ)
  simpa [tuningGuessProb] using hadd

/-- The mixed second partial derivative of `p(x, y) = 1/2 + x y` at `(0, 0)` is `1 ≠ 0`, confirming
that at least a second-order Taylor expansion is required (`paper.md:70`). -/
theorem mixed_second_deriv_tuningGuessProb_zero :
    deriv (fun x ↦ deriv (fun y ↦ tuningGuessProb x y) 0) 0 = 1 := by
  have hinner : ∀ x : ℝ, deriv (fun y ↦ tuningGuessProb x y) 0 = x := by
    intro x
    have hd : HasDerivAt (fun y ↦ tuningGuessProb x y) x 0 := by
      unfold tuningGuessProb
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x).const_add (1 / 2 : ℝ)
    exact hd.deriv
  simp [hinner]

end Papers.arxiv_1606_02697
