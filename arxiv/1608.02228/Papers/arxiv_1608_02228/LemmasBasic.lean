module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02228.Defs
public import Papers.arxiv_1608_02228.RationalDichotomy
public import Papers.arxiv_1608_02228.RationalSmallError
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Basic Counting and Deficiency Lemmas for Banerjee--Chakraborty (arXiv:1608.02228v2)

Establishes fundamental Nevanlinna deficiency inequalities, `limsup` boundedness and counting
conversions, the comparison `2 * Θ(a, f) ≤ 1 + δ_2(a, f)`, the implication between the hypotheses
of Theorem D (`n = 1`) and Theorem F, product truncation inequalities for `N_p`, and the
`p`-truncated counting bound for higher derivatives `N_p(r, 0; f^{(k)})`.

## Main declarations

* `Papers.arxiv_1608_02228.logCounting_le_characteristic_top_add`,
  `Papers.arxiv_1608_02228.logCounting_div_characteristic_bounded`,
  `Papers.arxiv_1608_02228.pTruncatedLogCounting_div_characteristic_bounded`,
  `Papers.arxiv_1608_02228.deficiency_nonneg`, `Papers.arxiv_1608_02228.deficiency_le_one`,
  `Papers.arxiv_1608_02228.deficiencyP_nonneg`, `Papers.arxiv_1608_02228.deficiencyP_le_one`,
  `Papers.arxiv_1608_02228.deficiency_le_deficiencyP`,
  `Papers.arxiv_1608_02228.deficiencyP_anti_mono_p`,
  `Papers.arxiv_1608_02228.ramificationIndex_eq_deficiencyP_one`,
  `Papers.arxiv_1608_02228.ramificationIndex_nonneg`,
  `Papers.arxiv_1608_02228.ramificationIndex_le_one`,
  `Papers.arxiv_1608_02228.deficiency_le_ramificationIndex`,
  `Papers.arxiv_1608_02228.eventually_pTruncatedLogCounting_le_of_deficiencyP`,
  `Papers.arxiv_1608_02228.eventually_truncatedLogCounting_le_of_ramificationIndex`,
  `Papers.arxiv_1608_02228.eventually_logCounting_le_of_deficiency`.
* `Papers.arxiv_1608_02228.pTruncatedLogCounting_two_le_two_mul_truncatedLogCounting`,
  `Papers.arxiv_1608_02228.one_add_deficiencyP_two_ge_two_mul_ramificationIndex`,
  `Papers.arxiv_1608_02228.theoremF_hyp_of_theoremD_one_hyp`.
* `Papers.arxiv_1608_02228.pTruncatedLogCounting_inv_top`,
  `Papers.arxiv_1608_02228.pTruncatedLogCounting_mul_top_le`,
  `Papers.arxiv_1608_02228.pTruncatedLogCounting_mul_zero_le`,
  `Papers.arxiv_1608_02228.pTruncatedLogCounting_iteratedDeriv_zero_le`.

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Section 1, Definition 1.3 inequalities: `deficiency_nonneg`, `deficiency_le_deficiencyP`,
    `deficiencyP_anti_mono_p`, `ramificationIndex_eq_deficiencyP_one`, `ramificationIndex_le_one`.
  - Section 1, Remark comparing Theorem F and Theorem D (`n = 1`):
    `theoremF_hyp_of_theoremD_one_hyp`.
  - Section 2, Lemma 2.1 (`main.tex:202`):
    `one_add_deficiencyP_two_ge_two_mul_ramificationIndex`.
  - Section 2, Lemma 2.7 (`main.tex:223-224`): `pTruncatedLogCounting_mul_top_le`,
    `pTruncatedLogCounting_mul_zero_le`.
  - Section 2, Lemma 2.8 (`main.tex:234`): `pTruncatedLogCounting_iteratedDeriv_zero_le`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02228

/-! ### Section 1: Elementary Counting Bounds and Deficiency Inequalities -/

/-- For any meromorphic `f : ℂ → ℂ` and `a : WithTop ℂ`, the counting function `logCounting f a`
is bounded above by `characteristic f ⊤` plus a nonnegative constant. -/
theorem logCounting_le_characteristic_top_add {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : WithTop ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, logCounting f a r ≤ characteristic f ⊤ r + C := by
  cases a with
  | top =>
    refine ⟨0, le_rfl, fun r ↦ ?_⟩
    have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg r
    change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r + 0
    linarith
  | coe a₀ =>
    let h : ℂ → ℂ := fun z ↦ f z - a₀
    have hh : Meromorphic h := hf.fun_sub (Meromorphic.const a₀)
    let C₁ : ℝ := log⁺ ‖a₀‖ + Real.log 2
    let C₂ : ℝ := max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
    have hC₁ : 0 ≤ C₁ := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
    have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (le_max_left _ _)
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r ↦ ?_⟩
    have hlog_eq : logCounting f (a₀ : WithTop ℂ) r = logCounting h⁻¹ ⊤ r := by
      rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]; rfl
    have hm : 0 ≤ proximity h⁻¹ ⊤ r := proximity_nonneg r
    have hchar_inv : logCounting h⁻¹ ⊤ r ≤ characteristic h⁻¹ ⊤ r := by
      change logCounting h⁻¹ ⊤ r ≤ proximity h⁻¹ ⊤ r + logCounting h⁻¹ ⊤ r
      linarith
    have hinv_le := (abs_le.mp (characteristic_sub_characteristic_inv_le hh (R := r))).1
    have hshift_le :=
      (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf (a₀ := a₀) (r := r))).1
    have hshift : characteristic h ⊤ r ≤ characteristic f ⊤ r + C₁ := by
      change -(log⁺ ‖a₀‖ + Real.log 2) ≤ characteristic f ⊤ r - characteristic h ⊤ r at hshift_le
      linarith
    have hinv : characteristic h⁻¹ ⊤ r ≤ characteristic h ⊤ r + C₂ := by linarith
    linarith [hlog_eq, hchar_inv]

/-- `logCounting f a r / characteristic f ⊤ r` is eventually bounded below by `0`. -/
theorem isBoundedUnder_ge_logCounting_div_characteristic {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (fun r ↦ logCounting f a r / characteristic f ⊤ r) := by
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
    with r hr1 hT_pos
  exact div_nonneg (logCounting_nonneg hr1) hT_pos.le

/-- `logCounting f a r / characteristic f ⊤ r` is eventually bounded above. -/
theorem isBoundedUnder_le_logCounting_div_characteristic {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    IsBoundedUnder (· ≤ ·) atTop (fun r ↦ logCounting f a r / characteristic f ⊤ r) := by
  obtain ⟨C, _, hC⟩ := logCounting_le_characteristic_top_add hf.meromorphic a
  refine ⟨2, eventually_map.mpr ?_⟩
  filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (max C 1)] with r hr
  have hT_pos : 0 < characteristic f ⊤ r := lt_of_lt_of_le zero_lt_one ((le_max_right C 1).trans hr)
  have hCT : C ≤ characteristic f ⊤ r := (le_max_left C 1).trans hr
  rw [div_le_iff₀ hT_pos]
  linarith [hC r]

/-- `0 ≤ limsup_{r → ∞} logCounting f a r / characteristic f ⊤ r`. -/
theorem limsup_logCounting_div_characteristic_nonneg {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    0 ≤ limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop := by
  have hev : ∀ᶠ r in atTop, (0 : ℝ) ≤ logCounting f a r / characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
      with r hr1 hT_pos
    exact div_nonneg (logCounting_nonneg hr1) hT_pos.le
  calc (0 : ℝ) = limsup (fun _ ↦ (0 : ℝ)) atTop := (Filter.limsup_const 0).symm
    _ ≤ limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_le_of_le atTop fun _ ↦ le_rfl)
          (isBoundedUnder_le_logCounting_div_characteristic hf a)

/-- `limsup_{r → ∞} logCounting f a r / characteristic f ⊤ r ≤ 1`. -/
theorem limsup_logCounting_div_characteristic_le_one {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop ≤ 1 := by
  obtain ⟨C, _, hC⟩ := logCounting_le_characteristic_top_add hf.meromorphic a
  rw [limsup_le_iff' (isBoundedUnder_ge_logCounting_div_characteristic hf a).isCoboundedUnder_le
    (isBoundedUnder_le_logCounting_div_characteristic hf a)]
  intro y hy
  have hε : 0 < y - 1 := sub_pos.mpr hy
  filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (C / (y - 1)),
    hf.eventually_characteristic_top_pos] with r hr hT_pos
  have hCT : C ≤ (y - 1) * characteristic f ⊤ r := (div_le_iff₀' hε).mp hr
  rw [div_le_iff₀ hT_pos]
  linarith [hC r]

/-- Combined boundedness and `[0, 1]` `limsup` bounds for
`logCounting f a r / characteristic f ⊤ r`. -/
theorem logCounting_div_characteristic_bounded {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    IsBoundedUnder (· ≤ ·) atTop (fun r ↦ logCounting f a r / characteristic f ⊤ r) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun r ↦ logCounting f a r / characteristic f ⊤ r) ∧
      0 ≤ limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop ∧
      limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop ≤ 1 :=
  ⟨isBoundedUnder_le_logCounting_div_characteristic hf a,
    isBoundedUnder_ge_logCounting_div_characteristic hf a,
    limsup_logCounting_div_characteristic_nonneg hf a,
    limsup_logCounting_div_characteristic_le_one hf a⟩

/-- `pTruncatedLogCounting f a p r / characteristic f ⊤ r` is eventually bounded below by `0`. -/
theorem isBoundedUnder_ge_pTruncatedLogCounting_div_characteristic {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) (p : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) := by
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
    with r hr1 hT_pos
  exact div_nonneg (pTruncatedLogCounting_nonneg f a p hr1) hT_pos.le

/-- `pTruncatedLogCounting f a p r / characteristic f ⊤ r` is eventually bounded above. -/
theorem isBoundedUnder_le_pTruncatedLogCounting_div_characteristic {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) (p : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) := by
  obtain ⟨B, hB⟩ := isBoundedUnder_le_logCounting_div_characteristic hf a
  rw [eventually_map] at hB
  refine ⟨B, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos, hB]
    with r hr1 hT_pos hrB
  exact (div_le_div_of_nonneg_right (pTruncatedLogCounting_le_logCounting f a p hr1)
    hT_pos.le).trans hrB

/-- `0 ≤ limsup_{r → ∞} pTruncatedLogCounting f a p r / characteristic f ⊤ r`. -/
theorem limsup_pTruncatedLogCounting_div_characteristic_nonneg {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) (p : ℕ) :
    0 ≤ limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop := by
  have hev : ∀ᶠ r in atTop, (0 : ℝ) ≤ pTruncatedLogCounting f a p r / characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
      with r hr1 hT_pos
    exact div_nonneg (pTruncatedLogCounting_nonneg f a p hr1) hT_pos.le
  calc (0 : ℝ) = limsup (fun _ ↦ (0 : ℝ)) atTop := (Filter.limsup_const 0).symm
    _ ≤ limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_le_of_le atTop fun _ ↦ le_rfl)
          (isBoundedUnder_le_pTruncatedLogCounting_div_characteristic hf a p)

/-- `limsup_{r → ∞} pTruncatedLogCounting f a p r / characteristic f ⊤ r ≤ 1`. -/
theorem limsup_pTruncatedLogCounting_div_characteristic_le_one {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) (p : ℕ) :
    limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop ≤ 1 := by
  have hle : ∀ᶠ r in atTop,
      pTruncatedLogCounting f a p r / characteristic f ⊤ r ≤
        logCounting f a r / characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
      with r hr1 hT_pos
    exact div_le_div_of_nonneg_right (pTruncatedLogCounting_le_logCounting f a p hr1) hT_pos.le
  refine (limsup_le_limsup hle
    (isBoundedUnder_ge_pTruncatedLogCounting_div_characteristic hf a p).isCoboundedUnder_le
    (isBoundedUnder_le_logCounting_div_characteristic hf a)).trans ?_
  exact limsup_logCounting_div_characteristic_le_one hf a

/-- Combined boundedness and `[0, 1]` `limsup` bounds for
`pTruncatedLogCounting f a p r / characteristic f ⊤ r`. -/
theorem pTruncatedLogCounting_div_characteristic_bounded {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) (p : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
        (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) ∧
      IsBoundedUnder (· ≥ ·) atTop
        (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) ∧
      0 ≤ limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop ∧
      limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop ≤ 1 :=
  ⟨isBoundedUnder_le_pTruncatedLogCounting_div_characteristic hf a p,
    isBoundedUnder_ge_pTruncatedLogCounting_div_characteristic hf a p,
    limsup_pTruncatedLogCounting_div_characteristic_nonneg hf a p,
    limsup_pTruncatedLogCounting_div_characteristic_le_one hf a p⟩

/-- `0 ≤ δ(a, f)` for any non-constant meromorphic `f`. -/
theorem deficiency_nonneg {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    0 ≤ deficiency a f := by
  rw [deficiency_def]
  linarith [limsup_logCounting_div_characteristic_le_one hf a]

/-- `δ(a, f) ≤ 1` for any non-constant meromorphic `f`. -/
theorem deficiency_le_one {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    deficiency a f ≤ 1 := by
  rw [deficiency_def]
  linarith [limsup_logCounting_div_characteristic_nonneg hf a]

/-- `0 ≤ δ_p(a, f)` for any non-constant meromorphic `f`. -/
theorem deficiencyP_nonneg {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ)
    (p : ℕ) : 0 ≤ deficiencyP p a f := by
  rw [deficiencyP_def]
  linarith [limsup_pTruncatedLogCounting_div_characteristic_le_one hf a p]

/-- `δ_p(a, f) ≤ 1` for any non-constant meromorphic `f`. -/
theorem deficiencyP_le_one {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ)
    (p : ℕ) : deficiencyP p a f ≤ 1 := by
  rw [deficiencyP_def]
  linarith [limsup_pTruncatedLogCounting_div_characteristic_nonneg hf a p]

/-- `δ(a, f) ≤ δ_p(a, f)` for any non-constant meromorphic `f` and `p : ℕ`. -/
theorem deficiency_le_deficiencyP {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ)
    (p : ℕ) : deficiency a f ≤ deficiencyP p a f := by
  rw [deficiency_def, deficiencyP_def]
  have hev : ∀ᶠ r in atTop,
      pTruncatedLogCounting f a p r / characteristic f ⊤ r ≤
        logCounting f a r / characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
      with r hr1 hT_pos
    exact div_le_div_of_nonneg_right (pTruncatedLogCounting_le_logCounting f a p hr1) hT_pos.le
  linarith [limsup_le_limsup hev
    (isBoundedUnder_ge_pTruncatedLogCounting_div_characteristic hf a p).isCoboundedUnder_le
    (isBoundedUnder_le_logCounting_div_characteristic hf a)]

/-- `δ_q(a, f) ≤ δ_p(a, f)` whenever `p ≤ q` for non-constant meromorphic `f`. -/
theorem deficiencyP_anti_mono_p {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ)
    {p q : ℕ} (hpq : p ≤ q) : deficiencyP q a f ≤ deficiencyP p a f := by
  rw [deficiencyP_def, deficiencyP_def]
  have hev : ∀ᶠ r in atTop,
      pTruncatedLogCounting f a p r / characteristic f ⊤ r ≤
        pTruncatedLogCounting f a q r / characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
      with r hr1 hT_pos
    exact div_le_div_of_nonneg_right (pTruncatedLogCounting_mono_p f a hpq hr1) hT_pos.le
  linarith [limsup_le_limsup hev
    (isBoundedUnder_ge_pTruncatedLogCounting_div_characteristic hf a p).isCoboundedUnder_le
    (isBoundedUnder_le_pTruncatedLogCounting_div_characteristic hf a q)]

/-- `Θ(a, f) = δ_1(a, f)`. -/
theorem ramificationIndex_eq_deficiencyP_one (a : WithTop ℂ) (f : ℂ → ℂ) :
    ramificationIndex a f = deficiencyP 1 a f :=
  ramificationIndex_def a f

/-- `0 ≤ Θ(a, f)` for any non-constant meromorphic `f`. -/
theorem ramificationIndex_nonneg {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    0 ≤ ramificationIndex a f := by
  rw [ramificationIndex_eq_deficiencyP_one]
  exact deficiencyP_nonneg hf a 1

/-- `Θ(a, f) ≤ 1` for any non-constant meromorphic `f`. -/
theorem ramificationIndex_le_one {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    ramificationIndex a f ≤ 1 := by
  rw [ramificationIndex_eq_deficiencyP_one]
  exact deficiencyP_le_one hf a 1

/-- `δ(a, f) ≤ Θ(a, f)` for any non-constant meromorphic `f`. -/
theorem deficiency_le_ramificationIndex {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    (a : WithTop ℂ) : deficiency a f ≤ ramificationIndex a f := by
  rw [ramificationIndex_eq_deficiencyP_one]
  exact deficiency_le_deficiencyP hf a 1

/-- Eventually as `r → +∞`, `N_p(r, a; f) ≤ (1 - δ_p(a, f) + ε) * T(r, f)`. -/
theorem eventually_pTruncatedLogCounting_le_of_deficiencyP {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop,
      pTruncatedLogCounting f a p r ≤ (1 - deficiencyP p a f + ε) * characteristic f ⊤ r := by
  have hlt : limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop <
      1 - deficiencyP p a f + ε := by
    rw [deficiencyP_def]; linarith
  have hev := eventually_lt_of_limsup_lt hlt
    (isBoundedUnder_le_pTruncatedLogCounting_div_characteristic hf a p)
  filter_upwards [hev, hf.eventually_characteristic_top_pos] with r hr hT_pos
  exact ((div_lt_iff₀ hT_pos).mp hr).le

/-- Eventually as `r → +∞`, `N̄(r, a; f) ≤ (1 - Θ(a, f) + ε) * T(r, f)`. -/
theorem eventually_truncatedLogCounting_le_of_ramificationIndex {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop,
      truncatedLogCounting f a r ≤ (1 - ramificationIndex a f + ε) * characteristic f ⊤ r := by
  simpa [pTruncatedLogCounting_one, ramificationIndex_def] using
    eventually_pTruncatedLogCounting_le_of_deficiencyP hf a 1 hε

/-- Eventually as `r → +∞`, `N(r, a; f) ≤ (1 - δ(a, f) + ε) * T(r, f)`. -/
theorem eventually_logCounting_le_of_deficiency {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    (a : WithTop ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, logCounting f a r ≤ (1 - deficiency a f + ε) * characteristic f ⊤ r := by
  have hlt : limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop <
      1 - deficiency a f + ε := by
    rw [deficiency_def]; linarith
  have hev := eventually_lt_of_limsup_lt hlt
    (isBoundedUnder_le_logCounting_div_characteristic hf a)
  filter_upwards [hev, hf.eventually_characteristic_top_pos] with r hr hT_pos
  exact ((div_lt_iff₀ hT_pos).mp hr).le

/-! ### Section 2: Two-Truncated Inequality and Hypothesis Comparison -/

/-- For `1 ≤ r`, `N_2(r, a; f) ≤ 2 * N̄(r, a; f)`. -/
theorem pTruncatedLogCounting_two_le_two_mul_truncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    pTruncatedLogCounting f a 2 r ≤ 2 * truncatedLogCounting f a r := by
  rw [pTruncatedLogCounting_eq_truncate_logCounting, ← truncatedLogCounting_valDivisor]
  have hnsmul : (2 : ℝ) * ((valDivisor f a).truncate₁).logCounting r =
      ((2 : ℕ) • (valDivisor f a).truncate₁).logCounting r := by
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]; norm_num
  rw [hnsmul]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.coe_nsmul,
    Pi.smul_apply, nsmul_eq_mul]
  have hnn := valDivisor_apply_nonneg f a z
  omega

/-- For any non-constant meromorphic `f` and `a : WithTop ℂ`,
`2 * Θ(a, f) ≤ 1 + δ_2(a, f)`. -/
theorem one_add_deficiencyP_two_ge_two_mul_ramificationIndex {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : WithTop ℂ) :
    2 * ramificationIndex a f ≤ 1 + deficiencyP 2 a f := by
  rw [ramificationIndex_def, deficiencyP_def, deficiencyP_def]
  have hsup :
      limsup (fun r ↦ pTruncatedLogCounting f a 2 r / characteristic f ⊤ r) atTop ≤
        2 * limsup (fun r ↦ pTruncatedLogCounting f a 1 r / characteristic f ⊤ r) atTop := by
    rw [limsup_le_iff'
      (isBoundedUnder_ge_pTruncatedLogCounting_div_characteristic hf a 2).isCoboundedUnder_le
      (isBoundedUnder_le_pTruncatedLogCounting_div_characteristic hf a 2)]
    intro y hy
    have hy2 : limsup (fun r ↦ pTruncatedLogCounting f a 1 r / characteristic f ⊤ r) atTop <
        y / 2 := by linarith
    have hev := eventually_lt_of_limsup_lt hy2
      (isBoundedUnder_le_pTruncatedLogCounting_div_characteristic hf a 1)
    filter_upwards [hev, eventually_ge_atTop (1 : ℝ), hf.eventually_characteristic_top_pos]
      with r hr hr1 hT_pos
    have h2 : pTruncatedLogCounting f a 2 r ≤ 2 * pTruncatedLogCounting f a 1 r := by
      simpa [pTruncatedLogCounting_one] using
        pTruncatedLogCounting_two_le_two_mul_truncatedLogCounting f a hr1
    have hdiv : pTruncatedLogCounting f a 2 r / characteristic f ⊤ r ≤
        2 * (pTruncatedLogCounting f a 1 r / characteristic f ⊤ r) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 hT_pos.le
    linarith
  linarith

/-- Each of the three weighted-sharing deficiency inequalities involving `2 * Θ(0, f)` implies
the corresponding weakened inequality replacing `2 * Θ(0, f)` by `1 + δ_2(0, f)`. -/
theorem theoremF_hyp_of_theoremD_one_hyp {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) (k : ℕ) :
    ((3 + (k : ℝ)) * ramificationIndex ⊤ f + 2 * ramificationIndex 0 f +
        deficiencyP (2 + k) 0 f > 5 + (k : ℝ) →
      (3 + (k : ℝ)) * ramificationIndex ⊤ f + deficiencyP 2 0 f +
        deficiencyP (2 + k) 0 f > (k : ℝ) + 4) ∧
    ((7 / 2 + (k : ℝ)) * ramificationIndex ⊤ f + (5 / 2 : ℝ) * ramificationIndex 0 f +
        deficiencyP (2 + k) 0 f > 6 + (k : ℝ) →
      (7 / 2 + (k : ℝ)) * ramificationIndex ⊤ f + (1 / 2 : ℝ) * ramificationIndex 0 f +
        deficiencyP 2 0 f + deficiencyP (2 + k) 0 f > (k : ℝ) + 5) ∧
    ((6 + 2 * (k : ℝ)) * ramificationIndex ⊤ f + 4 * ramificationIndex 0 f +
        deficiencyP (2 + k) 0 f + deficiencyP (1 + k) 0 f > 11 + 2 * (k : ℝ) →
      (6 + 2 * (k : ℝ)) * ramificationIndex ⊤ f + 2 * ramificationIndex 0 f +
        deficiencyP 2 0 f + deficiencyP (1 + k) 0 f + deficiencyP (2 + k) 0 f >
          2 * (k : ℝ) + 10) := by
  have h2 := one_add_deficiencyP_two_ge_two_mul_ramificationIndex hf 0
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Section 3: Product and Higher-Derivative Truncated Counting Inequalities -/

private lemma pTruncatedLogCounting_zero_fn (a : WithTop ℂ) (p : ℕ) (r : ℝ)
    (ha : a = ⊤ ∨ a = 0) : pTruncatedLogCounting (0 : ℂ → ℂ) a p r = 0 := by
  have hdiv : valDivisor (0 : ℂ → ℂ) a = 0 := by
    have hdz : divisor (0 : ℂ → ℂ) univ = 0 := by
      change divisor (fun _ : ℂ ↦ (0 : ℂ)) univ = 0
      exact divisor_const (0 : ℂ)
    rcases ha with rfl | rfl
    · rw [valDivisor_top, hdz]; simp
    · rw [valDivisor_zero, hdz]; simp
  rw [pTruncatedLogCounting_eq_truncate_logCounting, hdiv]
  simp

/-- Inversion swaps pole and zero `p`-truncated counting functions:
`N_p(r, ∞; f⁻¹) = N_p(r, 0; f)`. -/
theorem pTruncatedLogCounting_inv_top (f : ℂ → ℂ) (p : ℕ) (r : ℝ) :
    pTruncatedLogCounting f⁻¹ ⊤ p r = pTruncatedLogCounting f 0 p r := by
  have hdiv : valDivisor f⁻¹ ⊤ = valDivisor f 0 := by
    ext z
    rw [valDivisor_top, valDivisor_zero, Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.posPart_apply, divisor_inv,
      Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, negPart_def, posPart_def]
    simp
  simp only [pTruncatedLogCounting_eq_truncate_logCounting, hdiv]

/-- For meromorphic `f₁, f₂ : ℂ → ℂ` and `1 ≤ r`,
`N_p(r, ∞; f₁ * f₂) ≤ N_p(r, ∞; f₁) + N_p(r, ∞; f₂)`. -/
theorem pTruncatedLogCounting_mul_top_le {f₁ f₂ : ℂ → ℂ} (hf₁ : Meromorphic f₁)
    (hf₂ : Meromorphic f₂) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    pTruncatedLogCounting (f₁ * f₂) ⊤ p r ≤
      pTruncatedLogCounting f₁ ⊤ p r + pTruncatedLogCounting f₂ ⊤ p r := by
  by_cases h0 : (f₁ =ᶠ[codiscrete ℂ] 0) ∨ (f₂ =ᶠ[codiscrete ℂ] 0)
  · have hprod0 : f₁ * f₂ =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
      rcases h0 with h1 | h2
      · filter_upwards [h1] with z hz; simp [hz]
      · filter_upwards [h2] with z hz; simp [hz]
    rw [pTruncatedLogCounting_congr_codiscrete hprod0,
      pTruncatedLogCounting_zero_fn ⊤ p r (Or.inl rfl)]
    exact add_nonneg (pTruncatedLogCounting_nonneg _ _ _ hr)
      (pTruncatedLogCounting_nonneg _ _ _ hr)
  · push Not at h0
    have hne₁ : ∀ z ∈ univ, meromorphicOrderAt f₁ z ≠ ⊤ := fun z _ htop ↦
      h0.1 ((hf₁.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    have hne₂ : ∀ z ∈ univ, meromorphicOrderAt f₂ z ≠ ⊤ := fun z _ htop ↦
      h0.2 ((hf₂.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    simp only [pTruncatedLogCounting_eq_truncate_logCounting]
    have hadd : ((valDivisor f₁ ⊤).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r +
        ((valDivisor f₂ ⊤).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r =
        ((valDivisor f₁ ⊤).truncate (p : ℤ) (Int.natCast_nonneg p) +
          (valDivisor f₂ ⊤).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r := by
      rw [map_add, Pi.add_apply]
    rw [hadd]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
    simp only [valDivisor_top, divisor_mul hf₁.meromorphicOn hf₂.meromorphicOn hne₁ hne₂,
      Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.negPart_apply, Pi.add_apply]
    simp only [negPart_def]
    omega

/-- For meromorphic `f₁, f₂ : ℂ → ℂ` and `1 ≤ r`,
`N_p(r, 0; f₁ * f₂) ≤ N_p(r, 0; f₁) + N_p(r, 0; f₂)`. -/
theorem pTruncatedLogCounting_mul_zero_le {f₁ f₂ : ℂ → ℂ} (hf₁ : Meromorphic f₁)
    (hf₂ : Meromorphic f₂) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    pTruncatedLogCounting (f₁ * f₂) 0 p r ≤
      pTruncatedLogCounting f₁ 0 p r + pTruncatedLogCounting f₂ 0 p r := by
  rw [← pTruncatedLogCounting_inv_top, ← pTruncatedLogCounting_inv_top f₁,
    ← pTruncatedLogCounting_inv_top f₂]
  have hinv_mul : (f₁ * f₂)⁻¹ = f₁⁻¹ * f₂⁻¹ := by ext z; simp [mul_comm]
  rw [hinv_mul]
  exact pTruncatedLogCounting_mul_top_le hf₁.inv hf₂.inv p hr

private lemma meromorphic_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    Meromorphic (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv

private lemma not_iteratedDeriv_eventuallyEq_zero_le {f : ℂ → ℂ} {k : ℕ}
    (hk : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) {j : ℕ} (hj : j ≤ k) :
    ¬ (iteratedDeriv j f =ᶠ[codiscrete ℂ] 0) := by
  intro hj0
  have hstep : ∀ t : ℕ, iteratedDeriv (j + t) f =ᶠ[codiscrete ℂ] 0 := by
    intro t
    induction t with
    | zero => simpa using hj0
    | succ t ih =>
      rw [← add_assoc, iteratedDeriv_succ]
      have hd : deriv (iteratedDeriv (j + t) f) =ᶠ[codiscrete ℂ] deriv (0 : ℂ → ℂ) :=
        ih.codiscrete_deriv
      simpa using hd
  have hkj := hstep (k - j)
  rw [Nat.add_sub_of_le hj] at hkj
  exact hk hkj

private lemma meromorphicOrderAt_iteratedDeriv_neg_eq {f : ℂ → ℂ} {z : ℂ}
    (hneg : meromorphicOrderAt f z < 0) (k : ℕ) :
    ∃ n : ℤ, n < 0 ∧ meromorphicOrderAt f z = (n : WithTop ℤ) ∧
      meromorphicOrderAt (iteratedDeriv k f) z = ((n - (k : ℤ) : ℤ) : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
  have hn_neg : n < 0 := by simpa [← hn] using hneg
  refine ⟨n, hn_neg, hn.symm, ?_⟩
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hn.symm
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne0 : ((n - (k : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    simpa [sub_sub, Nat.cast_add, Nat.cast_one, add_assoc] using
      meromorphicOrderAt_deriv_eq_sub_one hne0 ih

private lemma meromorphicOrderAt_iteratedDeriv_nonneg_le {f : ℂ → ℂ} (hf : Meromorphic f)
    {k : ℕ} (hk : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) {z : ℂ}
    (hnn : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (iteratedDeriv k f) z ∧
      (meromorphicOrderAt f z).untop₀ ≤
        (meromorphicOrderAt (iteratedDeriv k f) z).untop₀ + (k : ℤ) := by
  have hne : ∀ j ≤ k, meromorphicOrderAt (iteratedDeriv j f) z ≠ ⊤ := fun j hj htop ↦
    not_iteratedDeriv_eventuallyEq_zero_le hk hj
      (((meromorphic_iteratedDeriv hf j).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
        ⟨z, htop⟩)
  have hclaim : ∀ j ≤ k,
      0 ≤ meromorphicOrderAt (iteratedDeriv j f) z ∧
        (meromorphicOrderAt f z).untop₀ ≤
          (meromorphicOrderAt (iteratedDeriv j f) z).untop₀ + (j : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa [iteratedDeriv_zero] using hnn
    | succ j ih =>
      intro hj
      obtain ⟨ih_nn, ih_le⟩ := ih (by omega)
      have hj_nn : 0 ≤ meromorphicOrderAt (iteratedDeriv (j + 1) f) z := by
        rw [iteratedDeriv_succ]
        obtain ⟨G, hG_an, hG_eq⟩ :=
          ((meromorphic_iteratedDeriv hf j z).meromorphicOrderAt_nonneg_iff).mp ih_nn
        rw [meromorphicOrderAt_congr hG_eq.nhdsNE_deriv]
        exact hG_an.deriv.meromorphicOrderAt_nonneg
      refine ⟨hj_nn, ?_⟩
      obtain ⟨dj, hdj⟩ := WithTop.ne_top_iff_exists.mp (hne j (by omega))
      obtain ⟨dj', hdj'⟩ := WithTop.ne_top_iff_exists.mp (hne (j + 1) hj)
      have hdj_nn : 0 ≤ dj := by simpa [← hdj] using ih_nn
      have hdj'_nn : 0 ≤ dj' := by simpa [← hdj'] using hj_nn
      rw [← hdj, WithTop.untop₀_coe] at ih_le
      rw [← hdj', WithTop.untop₀_coe]
      by_cases hdj0 : dj = 0
      · subst hdj0; push_cast; omega
      · have hord_sub := meromorphicOrderAt_deriv_eq_sub_one
          (𝕜 := ℂ) (Int.cast_ne_zero.mpr hdj0) hdj.symm
        rw [← iteratedDeriv_succ, ← hdj'] at hord_sub
        have hdj'_eq : dj' = dj - 1 := by exact_mod_cast hord_sub
        push_cast; omega
  exact hclaim k le_rfl

/-- For any non-constant meromorphic `f : ℂ → ℂ` and `p, k : ℕ`, there is a finite-measure
small error `R = S(r, f)` such that eventually as `r → +∞`,
`N_p(r, 0; f^{(k)}) ≤ N_{p+k}(r, 0; f) + k * N̄(r, ∞; f) + R(r)`. -/
theorem pTruncatedLogCounting_iteratedDeriv_zero_le {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (p k : ℕ) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError f R ∧
      ∀ᶠ r in atTop,
        pTruncatedLogCounting (iteratedDeriv k f) 0 p r ≤
          pTruncatedLogCounting f 0 (p + k) r + (k : ℝ) * truncatedLogCounting f ⊤ r + R r := by
  by_cases hkd0 : iteratedDeriv k f =ᶠ[codiscrete ℂ] 0
  · refine ⟨fun _ ↦ 0, IsFiniteMeasureSmallError.zero f, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [pTruncatedLogCounting_congr_codiscrete hkd0,
      pTruncatedLogCounting_zero_fn 0 p r (Or.inr rfl)]
    have h1 := pTruncatedLogCounting_nonneg f 0 (p + k) hr1
    have h2 : 0 ≤ (k : ℝ) * truncatedLogCounting f ⊤ r :=
      mul_nonneg (Nat.cast_nonneg k) (truncatedLogCounting_nonneg hr1)
    linarith
  · let g : ℂ → ℂ := fun z ↦ iteratedDeriv k f z / f z
    have hfk_m : Meromorphic (iteratedDeriv k f) := meromorphic_iteratedDeriv hf.meromorphic k
    have hg_m : Meromorphic g := hfk_m.fun_div hf.meromorphic
    let Cg : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
    have hCg_nn : 0 ≤ Cg := (abs_nonneg _).trans (le_max_left _ _)
    let R : ℝ → ℝ := fun r ↦ proximity g ⊤ r + Cg
    have hR_small : IsFiniteMeasureSmallError f R :=
      (isFiniteMeasureSmallError_proximity_iteratedDeriv_div hf k).add
        (IsFiniteMeasureSmallError.of_const hf Cg)
    refine ⟨R, hR_small, ?_⟩
    have hfk_ne : ∀ z : ℂ, meromorphicOrderAt (iteratedDeriv k f) z ≠ ⊤ := fun z htop ↦
      hkd0 ((hfk_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    have hdiv_le :
        (valDivisor (iteratedDeriv k f) 0).truncate (p : ℤ) (Int.natCast_nonneg p) ≤
          (valDivisor f 0).truncate ((p + k : ℕ) : ℤ) (Int.natCast_nonneg (p + k)) +
            k • (valDivisor f ⊤).truncate₁ + (valDivisor g 0 - valDivisor g ⊤) := by
      intro z
      simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sub,
        Function.locallyFinsuppWithin.coe_nsmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Function.locallyFinsuppWithin.truncate_apply, valDivisor_zero, valDivisor_top,
        Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.negPart_apply]
      simp only [nsmul_eq_mul, posPart_def, negPart_def]
      obtain ⟨n0, hn0⟩ := WithTop.ne_top_iff_exists.mp (hf.meromorphicOrderAt_ne_top z)
      obtain ⟨nk, hnk⟩ := WithTop.ne_top_iff_exists.mp (hfk_ne z)
      have hdiv_f : divisor f univ z = n0 := by
        rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hn0, WithTop.untop₀_coe]
      have hdiv_fk : divisor (iteratedDeriv k f) univ z = nk := by
        rw [divisor_apply hfk_m.meromorphicOn (mem_univ z), ← hnk, WithTop.untop₀_coe]
      have hord_g : meromorphicOrderAt g z = ((nk - n0 : ℤ) : WithTop ℤ) := by
        change meromorphicOrderAt (iteratedDeriv k f / f) z = _
        rw [meromorphicOrderAt_div (hfk_m z) (hf.meromorphic z), ← hnk, ← hn0]
        rfl
      have hdiv_g : divisor g univ z = nk - n0 := by
        rw [divisor_apply hg_m.meromorphicOn (mem_univ z), hord_g, WithTop.untop₀_coe]
      rw [hdiv_f, hdiv_fk, hdiv_g]
      rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
      · obtain ⟨m, _, hm, hmk⟩ := meromorphicOrderAt_iteratedDeriv_neg_eq hneg k
        have hm_eq : n0 = m := by exact_mod_cast hn0.trans hm
        have hmk_eq : nk = m - (k : ℤ) := by exact_mod_cast hnk.trans hmk
        have hm_neg : m < 0 := by simpa [hm] using hneg
        have hmin1 : min (max (-n0) 0) 1 = 1 := by omega
        rw [hmin1, mul_one]
        omega
      · obtain ⟨hnk_nn, hle⟩ := meromorphicOrderAt_iteratedDeriv_nonneg_le hf.meromorphic hkd0 hnn
        have hn0_nn : 0 ≤ n0 := by simpa [← hn0] using hnn
        have hnk_nn' : 0 ≤ nk := by simpa [← hnk] using hnk_nn
        have hle' : n0 ≤ nk + (k : ℤ) := by
          simpa [← hn0, ← hnk, WithTop.untop₀_coe] using hle
        have hmin0 : min (max (-n0) 0) 1 = 0 := by omega
        rw [hmin0, mul_zero]
        omega
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    simp only [map_add, map_sub, map_nsmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hcnt
    rw [nsmul_eq_mul, logCounting_valDivisor, logCounting_valDivisor,
      ← pTruncatedLogCounting_eq_truncate_logCounting,
      ← pTruncatedLogCounting_eq_truncate_logCounting,
      truncatedLogCounting_valDivisor] at hcnt
    have hg_inv_le := (abs_le.mp (characteristic_sub_characteristic_inv_le hg_m (R := r))).1
    have hm_inv : 0 ≤ proximity g⁻¹ ⊤ r := proximity_nonneg r
    have hg_diff : logCounting g 0 r - logCounting g ⊤ r ≤ R r := by
      have h1 : logCounting g 0 r = logCounting g⁻¹ ⊤ r := (congrFun logCounting_inv r).symm
      change logCounting g 0 r - logCounting g ⊤ r ≤ proximity g ⊤ r + Cg
      have hc1 : characteristic g ⊤ r = proximity g ⊤ r + logCounting g ⊤ r := rfl
      have hc2 : characteristic g⁻¹ ⊤ r = proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r := rfl
      linarith
    linarith

end Papers.arxiv_1608_02228
