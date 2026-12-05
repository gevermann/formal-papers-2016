module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_03793.EvolvingMoments
public import Papers.arxiv_1607_03793.RiccatiProcess
public import Papers.arxiv_1607_03793.WeakThreshold

/-!
# Evolving Weak-Component Threshold and Critical Transition Times

Complete formalization under standard Lean axioms of the quadratic moment criterion (`eq:quad`),
evolving branching spectral radius, critical spot-conversion fractions (`eq:weakgiantx`,
`eq:weakgianty`), and exact transition-time inversion (`GWC.tex`, lines 480-505) of Ivan Kryven,
*Emergence of the giant weak-component in directed random graphs with arbitrary degree
distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.weakCriterionParam_evolvingDegreePMF`,
  `weakCriterionParam_evolvingDegreePMF_pos_iff`, `quadPoly_factorization`,
  `quadPoly_pos_iff_of_quadCoeffA_nonneg`, `quadPoly_pos_iff_of_quadCoeffA_neg`:
  exact quadratic reduction (`eq:quad`), factorization, and root-interval analysis.
- `Papers.arxiv_1607_03793.branchingSpectralRadius_evolvingDegreePMF`,
  `branchingSpectralRadius_evolvingDegreePMF_eq_div_in`,
  `branchingSpectralRadius_evolvingDegreePMF_eq_div_out`,
  `branchingSpectralRadius_evolvingDegreePMF_eq_zero`,
  `branchingSpectralRadius_evolving_gt_one_iff_in`,
  `branchingSpectralRadius_evolving_lt_one_iff_in`,
  `branchingSpectralRadius_evolving_gt_one_iff_out`,
  `branchingSpectralRadius_evolving_lt_one_iff_out`,
  `giantWeakFraction_evolving_eq_zero_of_lt_in`,
  `giantWeakFraction_evolving_pos_of_gt_in`,
  `giantWeakFraction_evolving_eq_zero_of_lt_out`,
  `giantWeakFraction_evolving_pos_of_gt_out`: linear spectral-radius scaling and sharp
  `c_n(t)` / `c_k(t)` giant weak-component thresholds (`eq:weakgiantx`, `eq:weakgianty`).
- `Papers.arxiv_1607_03793.inSpotFraction_transitionTimeFromIn`,
  `outSpotFraction_transitionTimeFromOut`, `spotFractions_eq_bounds_time`,
  `criticalInFraction_eq_criticalOutFraction_of_eq_bounds`: exact conversion-fraction-to-time
  inversions and equal-bounds percolation specialization (`GWC.tex:502-504`).

## Source correspondence

- `GWC.tex` lines 480-505 (`eq:quad`, `eq:weakgiantx`, `eq:weakgianty`): quadratic criterion,
  critical spot-conversion fractions, transition time formulas, and equal-bounds case.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

/-! ### Quadratic Moment Criterion and Exact Factorization (`eq:quad`) -/

/-- Exact quadratic reduction of `weakCriterionParam` on `evolvingDegreePMF` (`eq:quad`):
`weakCriterionParam (evolvingDegreePMF P) = (ν₁₀ / ν₀₁)^2 c_n(t)^2 (a c_n(t)^2 + b c_n(t) + c)`. -/
theorem weakCriterionParam_evolvingDegreePMF {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    weakCriterionParam (evolvingDegreePMF P h₁₀ h₀₁ ht) =
      (moment P 1 0 / moment P 0 1) ^ 2 * inSpotFraction P t ^ 2 *
        (quadCoeffA P * inSpotFraction P t ^ 2 +
          quadCoeffB P * inSpotFraction P t + quadCoeffC P) := by
  have hμ := meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht
  have hmean_in : meanEdges (moment P 0 1) (moment P 1 0) t =
      inSpotFraction P t * moment P 1 0 := by
    rw [inSpotFraction_def, div_mul_cancel₀ _ h₁₀.ne']
  have hck := outSpotFraction_eq_mul_inSpotFraction h₁₀ t
  rw [weakCriterionParam_eq, moment_evolvingDegreePMF_zero_two hP h₁₀ h₀₁ ht,
    moment_evolvingDegreePMF_two_zero hP h₁₀ h₀₁ ht,
    moment_evolvingDegreePMF_one_one hP h₁₀ h₀₁ ht,
    hμ, hck, hmean_in, quadCoeffA_def, quadCoeffB_def, quadCoeffC_def]
  have h01 : moment P 0 1 ≠ 0 := h₀₁.ne'
  field_simp
  ring

/-- For `t > 0`, `0 < weakCriterionParam (evolvingDegreePMF P)` iff
`0 < quadCoeffA P * c_n(t)^2 + quadCoeffB P * c_n(t) + quadCoeffC P`. -/
theorem weakCriterionParam_evolvingDegreePMF_pos_iff {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 < t) :
    0 < weakCriterionParam (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔
      0 < quadCoeffA P * inSpotFraction P t ^ 2 +
        quadCoeffB P * inSpotFraction P t + quadCoeffC P := by
  rw [weakCriterionParam_evolvingDegreePMF hP h₁₀ h₀₁ ht.le]
  have hcn : 0 < inSpotFraction P t := inSpotFraction_pos h₁₀ h₀₁ ht
  have hfac : 0 < (moment P 1 0 / moment P 0 1) ^ 2 * inSpotFraction P t ^ 2 := by positivity
  exact mul_pos_iff_of_pos_left hfac

/-- Nonnegativity of `(ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0})` when `HasSecondMoments P`. -/
theorem moment_diff_prod_nonneg {P : PMF (ℕ × ℕ)} (hP : HasSecondMoments P) :
    0 ≤ (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) :=
  mul_nonneg (sub_nonneg.mpr (moment_zero_one_le_zero_two hP.zero_two))
    (sub_nonneg.mpr (moment_one_zero_le_two_zero hP.two_zero))

/-- Exact real factorization of `a x^2 + b x + c` using
`S = √((ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0}))`. -/
theorem quadPoly_factorization {P : PMF (ℕ × ℕ)} (hP : HasSecondMoments P) (x : ℝ) :
    let S := Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))
    quadCoeffA P * x ^ 2 + quadCoeffB P * x + quadCoeffC P =
      ((moment P 1 1 + S) * x - moment P 0 1) *
        ((S - moment P 1 1) * x + moment P 0 1) := by
  intro S
  have hS : S ^ 2 = (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) :=
    Real.sq_sqrt (moment_diff_prod_nonneg hP)
  rw [quadCoeffA_def, quadCoeffB_def, quadCoeffC_def]
  calc
    (moment P 0 1 * moment P 1 0 - moment P 0 2 * moment P 1 0 - moment P 1 1 ^ 2 -
          moment P 0 1 * moment P 2 0 + moment P 0 2 * moment P 2 0) * x ^ 2 +
        2 * moment P 0 1 * moment P 1 1 * x + -(moment P 0 1 ^ 2)
        = (S ^ 2 - moment P 1 1 ^ 2) * x ^ 2 +
            2 * moment P 0 1 * moment P 1 1 * x - moment P 0 1 ^ 2 := by
          rw [hS]; ring
    _ = ((moment P 1 1 + S) * x - moment P 0 1) *
          ((S - moment P 1 1) * x + moment P 0 1) := by ring

/-- When `quadCoeffA P ≥ 0` and `0 < ν_{1,1} + S`, positivity of `a x^2 + b x + c` on `(0, ∞)`
is equivalent to `criticalInFraction P < x`. -/
theorem quadPoly_pos_iff_of_quadCoeffA_nonneg {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₀₁ : 0 < moment P 0 1)
    (ha : 0 ≤ quadCoeffA P)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {x : ℝ} (hx : 0 < x) :
    0 < quadCoeffA P * x ^ 2 + quadCoeffB P * x + quadCoeffC P ↔
      criticalInFraction P < x := by
  set S := Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))
  have hS2 : S ^ 2 = (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) :=
    Real.sq_sqrt (moment_diff_prod_nonneg hP)
  have hfac2 : (S - moment P 1 1) * (S + moment P 1 1) = quadCoeffA P := by
    rw [quadCoeffA_def]
    calc
      (S - moment P 1 1) * (S + moment P 1 1) = S ^ 2 - moment P 1 1 ^ 2 := by ring
      _ = moment P 0 1 * moment P 1 0 - moment P 0 2 * moment P 1 0 - moment P 1 1 ^ 2 -
            moment P 0 1 * moment P 2 0 + moment P 0 2 * moment P 2 0 := by rw [hS2]; ring
  have hS_ge : 0 ≤ S - moment P 1 1 := by
    have hp : 0 ≤ (S - moment P 1 1) * (moment P 1 1 + S) := by linarith
    exact nonneg_of_mul_nonneg_left hp hrad
  have hpos2 : 0 < (S - moment P 1 1) * x + moment P 0 1 := by
    have h1 : 0 ≤ (S - moment P 1 1) * x := mul_nonneg hS_ge hx.le
    linarith
  rw [quadPoly_factorization hP x, mul_pos_iff_of_pos_right hpos2, sub_pos,
    criticalInFraction_def, div_lt_iff₀ hrad, mul_comm]

/-- When `quadCoeffA P < 0` (`S < ν_{1,1}`), `a x^2 + b x + c > 0` holds strictly on the bounded
open interval `(criticalInFraction P, ν_{0,1} / (ν_{1,1} - S))` between two positive roots. -/
theorem quadPoly_pos_iff_of_quadCoeffA_neg {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₀₁ : 0 < moment P 0 1) (ha : quadCoeffA P < 0) :
    let S := Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))
    S < moment P 1 1 ∧ 0 < moment P 1 1 + S ∧ 0 < moment P 1 1 - S ∧
      ∀ x : ℝ, (0 < quadCoeffA P * x ^ 2 + quadCoeffB P * x + quadCoeffC P ↔
        criticalInFraction P < x ∧ x < moment P 0 1 / (moment P 1 1 - S)) := by
  intro S
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) :=
    Real.sq_sqrt (moment_diff_prod_nonneg hP)
  have hdiff : S ^ 2 < moment P 1 1 ^ 2 := by
    rw [quadCoeffA_def] at ha
    nlinarith
  have h11_nn : 0 ≤ moment P 1 1 := moment_nonneg P 1 1
  have hlt : S < moment P 1 1 := by nlinarith
  have hadd : 0 < moment P 1 1 + S := by linarith
  have hsub : 0 < moment P 1 1 - S := sub_pos.mpr hlt
  refine ⟨hlt, hadd, hsub, fun x ↦ ?_⟩
  rw [quadPoly_factorization hP x, criticalInFraction_def]
  have hf1 : (0 < (moment P 1 1 + S) * x - moment P 0 1) ↔
      moment P 0 1 / (moment P 1 1 + S) < x := by
    rw [sub_pos, div_lt_iff₀ hadd, mul_comm]
  have hf2 : (0 < (S - moment P 1 1) * x + moment P 0 1) ↔
      x < moment P 0 1 / (moment P 1 1 - S) := by
    have hrew : (S - moment P 1 1) * x + moment P 0 1 =
        moment P 0 1 - (moment P 1 1 - S) * x := by ring
    rw [hrew, sub_pos, lt_div_iff₀ hsub, mul_comm]
  constructor
  · intro hmul
    rcases mul_pos_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hf1.mp h1, hf2.mp h2⟩
    · have hx1 : x < moment P 0 1 / (moment P 1 1 + S) := by
        rw [lt_div_iff₀ hadd, mul_comm]; linarith
      have hx2 : moment P 0 1 / (moment P 1 1 - S) < x := by
        have hrew : (S - moment P 1 1) * x + moment P 0 1 =
            moment P 0 1 - (moment P 1 1 - S) * x := by ring
        rw [hrew] at h2
        rw [div_lt_iff₀ hsub, mul_comm]
        linarith
      have hroot_le : moment P 0 1 / (moment P 1 1 + S) ≤ moment P 0 1 / (moment P 1 1 - S) :=
        div_le_div_of_nonneg_left h₀₁.le hsub (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    exact mul_pos (hf1.mpr h1) (hf2.mpr h2)

/-! ### Spectral Radius, Critical Fractions, and Evolving Threshold -/

/-- Exact linear spectral-radius formula at every `t > 0`:
`branchingSpectralRadius (evolvingDegreePMF P) = c_n(t) (ν_{1,1} + √(...)) / ν_{0,1}`. -/
theorem branchingSpectralRadius_evolvingDegreePMF {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 < t) :
    branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) =
      inSpotFraction P t *
        (moment P 1 1 +
          Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) /
        moment P 0 1 := by
  have hμ := meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le
  have hmean_in : meanEdges (moment P 0 1) (moment P 1 0) t =
      inSpotFraction P t * moment P 1 0 := by
    rw [inSpotFraction_def, div_mul_cancel₀ _ h₁₀.ne']
  have hmean_out : meanEdges (moment P 0 1) (moment P 1 0) t =
      outSpotFraction P t * moment P 0 1 := by
    rw [outSpotFraction_def, div_mul_cancel₀ _ h₀₁.ne']
  have hck := outSpotFraction_eq_mul_inSpotFraction h₁₀ t
  have hcn_nn : 0 ≤ inSpotFraction P t := inSpotFraction_nonneg h₁₀ h₀₁ ht.le
  have hck_nn : 0 ≤ outSpotFraction P t := outSpotFraction_nonneg h₁₀ h₀₁ ht.le
  have hcn_pos : 0 < inSpotFraction P t := inSpotFraction_pos h₁₀ h₀₁ ht
  have hrad_eq : Real.sqrt
      ((moment (evolvingDegreePMF P h₁₀ h₀₁ ht.le) 0 2 -
          meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) *
        (moment (evolvingDegreePMF P h₁₀ h₀₁ ht.le) 2 0 -
          meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht.le))) =
      outSpotFraction P t * inSpotFraction P t *
        Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) := by
    rw [moment_evolvingDegreePMF_zero_two hP h₁₀ h₀₁ ht.le,
      moment_evolvingDegreePMF_two_zero hP h₁₀ h₀₁ ht.le, hμ]
    have hL : outSpotFraction P t * moment P 0 1 -
        outSpotFraction P t ^ 2 * moment P 0 1 + outSpotFraction P t ^ 2 * moment P 0 2 -
        meanEdges (moment P 0 1) (moment P 1 0) t =
        outSpotFraction P t ^ 2 * (moment P 0 2 - moment P 0 1) := by
      rw [hmean_out]; ring
    have hR : inSpotFraction P t * moment P 1 0 -
        inSpotFraction P t ^ 2 * moment P 1 0 + inSpotFraction P t ^ 2 * moment P 2 0 -
        meanEdges (moment P 0 1) (moment P 1 0) t =
        inSpotFraction P t ^ 2 * (moment P 2 0 - moment P 1 0) := by
      rw [hmean_in]; ring
    rw [hL, hR, show outSpotFraction P t ^ 2 * (moment P 0 2 - moment P 0 1) *
        (inSpotFraction P t ^ 2 * (moment P 2 0 - moment P 1 0)) =
      (outSpotFraction P t * inSpotFraction P t) ^ 2 *
        ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hck_nn hcn_nn)]
  rw [branchingSpectralRadius_def, hrad_eq,
    moment_evolvingDegreePMF_one_one hP h₁₀ h₀₁ ht.le, hμ, hmean_in, hck]
  have h10_ne : moment P 1 0 ≠ 0 := h₁₀.ne'
  have h01_ne : moment P 0 1 ≠ 0 := h₀₁.ne'
  have hcn_ne : inSpotFraction P t ≠ 0 := hcn_pos.ne'
  field_simp

/-- Guarded ratio `branchingSpectralRadius (evolvingDegreePMF P) = c_n(t) / c_{n,critical}`
when `0 < ν_{1,1} + S`. -/
theorem branchingSpectralRadius_evolvingDegreePMF_eq_div_in {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) :
    branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) =
      inSpotFraction P t / criticalInFraction P := by
  rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht, criticalInFraction_def]
  have h01_ne : moment P 0 1 ≠ 0 := h₀₁.ne'
  have hrad_ne : moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) ≠ 0 := hrad.ne'
  field_simp

/-- Guarded ratio `branchingSpectralRadius (evolvingDegreePMF P) = c_k(t) / c_{k,critical}`
when `0 < ν_{1,1} + S`. -/
theorem branchingSpectralRadius_evolvingDegreePMF_eq_div_out {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) :
    branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) =
      outSpotFraction P t / criticalOutFraction P := by
  rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht, criticalOutFraction_def,
    outSpotFraction_eq_mul_inSpotFraction h₁₀ t]
  have h10_ne : moment P 1 0 ≠ 0 := h₁₀.ne'
  have h01_ne : moment P 0 1 ≠ 0 := h₀₁.ne'
  have hrad_ne : moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) ≠ 0 := hrad.ne'
  field_simp

/-- Totalization guard: when `ν_{1,1} + S = 0`, the evolving branching spectral radius vanishes
and `giantWeakFraction` stays `0` at every `t > 0`. -/
theorem branchingSpectralRadius_evolvingDegreePMF_eq_zero {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) = 0)
    {t : ℝ} (ht : 0 < t) :
    branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0 ∧
      giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0 := by
  have hrho : branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0 := by
    rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht, hrad, mul_zero, zero_div]
  have hmean_pos : 0 < meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
    rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]
    exact meanEdges_pos h₀₁ h₁₀ ht
  refine ⟨hrho, giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one
    (hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le)
    (isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le)
    hmean_pos (by rw [hrho]; exact zero_lt_one)⟩

/-- Strict positivity of `criticalInFraction P` when `0 < ν_{0,1}` and `0 < ν_{1,1} + S`. -/
theorem criticalInFraction_pos {P : PMF (ℕ × ℕ)} (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) :
    0 < criticalInFraction P := by
  rw [criticalInFraction_def]
  exact div_pos h₀₁ hrad

/-- Strict positivity of `criticalOutFraction P` when `0 < ν_{1,0}` and `0 < ν_{1,1} + S`. -/
theorem criticalOutFraction_pos {P : PMF (ℕ × ℕ)} (h₁₀ : 0 < moment P 1 0)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) :
    0 < criticalOutFraction P := by
  rw [criticalOutFraction_def]
  exact div_pos h₁₀ hrad

/-- Supercritical threshold on `c_n(t)` (`eq:weakgiantx`): when `0 < ν_{1,1} + S` and `0 < t`,
`1 < branchingSpectralRadius (evolvingDegreePMF P)` iff `criticalInFraction P < c_n(t)`. -/
theorem branchingSpectralRadius_evolving_gt_one_iff_in {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) :
    1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔
      criticalInFraction P < inSpotFraction P t := by
  rw [branchingSpectralRadius_evolvingDegreePMF_eq_div_in hP h₁₀ h₀₁ hrad ht,
    one_lt_div (criticalInFraction_pos h₀₁ hrad)]

/-- Subcritical threshold on `c_n(t)` (`eq:weakgiantx`): when `0 < ν_{1,1} + S` and `0 < t`,
`branchingSpectralRadius (evolvingDegreePMF P) < 1` iff `c_n(t) < criticalInFraction P`. -/
theorem branchingSpectralRadius_evolving_lt_one_iff_in {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) :
    branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) < 1 ↔
      inSpotFraction P t < criticalInFraction P := by
  rw [branchingSpectralRadius_evolvingDegreePMF_eq_div_in hP h₁₀ h₀₁ hrad ht,
    div_lt_one (criticalInFraction_pos h₀₁ hrad)]

/-- Supercritical threshold on `c_k(t)` (`eq:weakgianty`): when `0 < ν_{1,1} + S` and `0 < t`,
`1 < branchingSpectralRadius (evolvingDegreePMF P)` iff `criticalOutFraction P < c_k(t)`. -/
theorem branchingSpectralRadius_evolving_gt_one_iff_out {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) :
    1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔
      criticalOutFraction P < outSpotFraction P t := by
  rw [branchingSpectralRadius_evolvingDegreePMF_eq_div_out hP h₁₀ h₀₁ hrad ht,
    one_lt_div (criticalOutFraction_pos h₁₀ hrad)]

/-- Subcritical threshold on `c_k(t)` (`eq:weakgianty`): when `0 < ν_{1,1} + S` and `0 < t`,
`branchingSpectralRadius (evolvingDegreePMF P) < 1` iff `c_k(t) < criticalOutFraction P`. -/
theorem branchingSpectralRadius_evolving_lt_one_iff_out {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) :
    branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) < 1 ↔
      outSpotFraction P t < criticalOutFraction P := by
  rw [branchingSpectralRadius_evolvingDegreePMF_eq_div_out hP h₁₀ h₀₁ hrad ht,
    div_lt_one (criticalOutFraction_pos h₁₀ hrad)]

/-- Subcritical extinction `giantWeakFraction (evolvingDegreePMF P) = 0` when
`c_n(t) < criticalInFraction P` (`eq:weakgiantx`). -/
theorem giantWeakFraction_evolving_eq_zero_of_lt_in {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) (hlt : inSpotFraction P t < criticalInFraction P) :
    giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0 :=
  giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one
    (hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le)
    (isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le)
    (by rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]; exact meanEdges_pos h₀₁ h₁₀ ht)
    ((branchingSpectralRadius_evolving_lt_one_iff_in hP h₁₀ h₀₁ hrad ht).mpr hlt)

/-- Supercritical emergence `0 < giantWeakFraction (evolvingDegreePMF P)` when
`criticalInFraction P < c_n(t)` (`eq:weakgiantx`). -/
theorem giantWeakFraction_evolving_pos_of_gt_in {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) (hgt : criticalInFraction P < inSpotFraction P t) :
    0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) :=
  giantWeakFraction_pos_of_one_lt_branchingSpectralRadius
    (hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le)
    (isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le)
    (by rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]; exact meanEdges_pos h₀₁ h₁₀ ht)
    ((branchingSpectralRadius_evolving_gt_one_iff_in hP h₁₀ h₀₁ hrad ht).mpr hgt)

/-- Subcritical extinction `giantWeakFraction (evolvingDegreePMF P) = 0` when
`c_k(t) < criticalOutFraction P` (`eq:weakgianty`). -/
theorem giantWeakFraction_evolving_eq_zero_of_lt_out {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) (hlt : outSpotFraction P t < criticalOutFraction P) :
    giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0 :=
  giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one
    (hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le)
    (isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le)
    (by rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]; exact meanEdges_pos h₀₁ h₁₀ ht)
    ((branchingSpectralRadius_evolving_lt_one_iff_out hP h₁₀ h₀₁ hrad ht).mpr hlt)

/-- Supercritical emergence `0 < giantWeakFraction (evolvingDegreePMF P)` when
`criticalOutFraction P < c_k(t)` (`eq:weakgianty`). -/
theorem giantWeakFraction_evolving_pos_of_gt_out {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))
    {t : ℝ} (ht : 0 < t) (hgt : criticalOutFraction P < outSpotFraction P t) :
    0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) :=
  giantWeakFraction_pos_of_one_lt_branchingSpectralRadius
    (hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le)
    (isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le)
    (by rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]; exact meanEdges_pos h₀₁ h₁₀ ht)
    ((branchingSpectralRadius_evolving_gt_one_iff_out hP h₁₀ h₀₁ hrad ht).mpr hgt)

/-! ### Transition Time Inversion and Equal-Bounds Percolation (`GWC.tex:502-504`) -/

/-- Exact inversion of `c_n(t) = c` via `transitionTimeFromIn` when `ν₀₁ ≠ ν₁₀` and
`0 ≤ c < min 1 (ν₀₁ / ν₁₀)` (`GWC.tex:503`). -/
theorem inSpotFraction_transitionTimeFromIn {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hne : moment P 0 1 ≠ moment P 1 0)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc_lt : c < min 1 (moment P 0 1 / moment P 1 0)) :
    0 ≤ transitionTimeFromIn (moment P 0 1) (moment P 1 0) c ∧
      (0 < c → 0 < transitionTimeFromIn (moment P 0 1) (moment P 1 0) c) ∧
      inSpotFraction P (transitionTimeFromIn (moment P 0 1) (moment P 1 0) c) = c := by
  set ν₀₁ := moment P 0 1
  set ν₁₀ := moment P 1 0
  have hc1 : c < 1 := hc_lt.trans_le (min_le_left _ _)
  have hc_ratio : c < ν₀₁ / ν₁₀ := hc_lt.trans_le (min_le_right _ _)
  have hden_pos : 0 < ν₀₁ - c * ν₁₀ := sub_pos.mpr ((lt_div_iff₀ h₁₀).mp hc_ratio)
  have hnum_pos : 0 < (1 - c) * ν₀₁ := mul_pos (sub_pos.mpr hc1) h₀₁
  have hdiff_ne : ν₁₀ - ν₀₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hratio_pos : 0 < ((1 - c) * ν₀₁) / (ν₀₁ - c * ν₁₀) := div_pos hnum_pos hden_pos
  have ht_nonneg : 0 ≤ transitionTimeFromIn ν₀₁ ν₁₀ c := by
    rw [transitionTimeFromIn_def]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge1 : 1 ≤ ((1 - c) * ν₀₁) / (ν₀₁ - c * ν₁₀) := by
        rw [one_le_div hden_pos]; linarith [mul_nonneg hc₀ (sub_pos.mpr hlt).le]
      exact div_nonneg (Real.log_nonneg hge1) (sub_pos.mpr hlt).le
    · have hle1 : ((1 - c) * ν₀₁) / (ν₀₁ - c * ν₁₀) ≤ 1 := by
        rw [div_le_one hden_pos]; linarith [mul_nonneg hc₀ (sub_pos.mpr hgt).le]
      exact div_nonneg_of_nonpos (Real.log_nonpos hratio_pos.le hle1) (sub_neg.mpr hgt).le
  have ht_pos : 0 < c → 0 < transitionTimeFromIn ν₀₁ ν₁₀ c := by
    intro hc_pos
    rw [transitionTimeFromIn_def]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt1 : 1 < ((1 - c) * ν₀₁) / (ν₀₁ - c * ν₁₀) := by
        rw [one_lt_div hden_pos]; linarith [mul_pos hc_pos (sub_pos.mpr hlt)]
      exact div_pos (Real.log_pos hgt1) (sub_pos.mpr hlt)
    · have hlt1 : ((1 - c) * ν₀₁) / (ν₀₁ - c * ν₁₀) < 1 := by
        rw [div_lt_one hden_pos]; linarith [mul_pos hc_pos (sub_pos.mpr hgt)]
      exact div_pos_of_neg_of_neg (Real.log_neg hratio_pos hlt1) (sub_neg.mpr hgt)
  refine ⟨ht_nonneg, ht_pos, ?_⟩
  have hexp : Real.exp (transitionTimeFromIn ν₀₁ ν₁₀ c * (ν₁₀ - ν₀₁)) =
      ((1 - c) * ν₀₁) / (ν₀₁ - c * ν₁₀) := by
    rw [transitionTimeFromIn_def, div_mul_cancel₀ _ hdiff_ne, Real.exp_log hratio_pos]
  rw [inSpotFraction_def, meanEdges_def]
  dsimp only [ν₀₁, ν₁₀] at hexp hden_pos ⊢
  split_ifs with heq
  · exact absurd heq hne
  rw [hexp]
  have h10_ne : moment P 1 0 ≠ 0 := h₁₀.ne'
  have h01_ne : moment P 0 1 ≠ 0 := h₀₁.ne'
  have hden1 : moment P 0 1 - c * moment P 1 0 ≠ 0 := hden_pos.ne'
  have hid :
      moment P 0 1 -
        moment P 1 0 * ((1 - c) * moment P 0 1 / (moment P 0 1 - c * moment P 1 0)) =
        moment P 0 1 * (moment P 0 1 - moment P 1 0) /
          (moment P 0 1 - c * moment P 1 0) := by
    rw [eq_div_iff hden1, sub_mul, mul_assoc, div_mul_cancel₀ _ hden1]
    ring
  rw [hid, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (mul_ne_zero h01_ne (sub_ne_zero.mpr (by simpa [ν₀₁, ν₁₀] using hne)))]
  have hnum : moment P 0 1 - (moment P 0 1 - c * moment P 1 0) = c * moment P 1 0 := by ring
  rw [hnum, mul_div_cancel_right₀ _ h10_ne]

/-- Exact inversion of `c_k(t) = c` via `transitionTimeFromOut` when `ν₀₁ ≠ ν₁₀` and
`0 ≤ c < min 1 (ν₁₀ / ν₀₁)` (`GWC.tex:503`). -/
theorem outSpotFraction_transitionTimeFromOut {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hne : moment P 0 1 ≠ moment P 1 0)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc_lt : c < min 1 (moment P 1 0 / moment P 0 1)) :
    0 ≤ transitionTimeFromOut (moment P 0 1) (moment P 1 0) c ∧
      (0 < c → 0 < transitionTimeFromOut (moment P 0 1) (moment P 1 0) c) ∧
      outSpotFraction P (transitionTimeFromOut (moment P 0 1) (moment P 1 0) c) = c := by
  set ν₀₁ := moment P 0 1
  set ν₁₀ := moment P 1 0
  have hc1 : c < 1 := hc_lt.trans_le (min_le_left _ _)
  have hc_ratio : c < ν₁₀ / ν₀₁ := hc_lt.trans_le (min_le_right _ _)
  have hc'_lt : c * (ν₀₁ / ν₁₀) < min 1 (ν₀₁ / ν₁₀) := by
    rw [lt_min_iff]
    refine ⟨?_, ?_⟩
    · calc
        c * (ν₀₁ / ν₁₀) < (ν₁₀ / ν₀₁) * (ν₀₁ / ν₁₀) :=
          mul_lt_mul_of_pos_right hc_ratio (div_pos h₀₁ h₁₀)
        _ = 1 := by field_simp [h₀₁.ne', h₁₀.ne']
    · exact mul_lt_of_lt_one_left (div_pos h₀₁ h₁₀) hc1
  have hc'₀ : 0 ≤ c * (ν₀₁ / ν₁₀) := mul_nonneg hc₀ (div_pos h₀₁ h₁₀).le
  have htm_eq : transitionTimeFromOut ν₀₁ ν₁₀ c =
      transitionTimeFromIn ν₀₁ ν₁₀ (c * (ν₀₁ / ν₁₀)) := by
    rw [transitionTimeFromOut_def, transitionTimeFromIn_def]
    congr 2
    have h10_ne : ν₁₀ ≠ 0 := h₁₀.ne'
    have h01_ne : ν₀₁ ≠ 0 := h₀₁.ne'
    field_simp
  have hin := inSpotFraction_transitionTimeFromIn h₁₀ h₀₁ hne hc'₀ hc'_lt
  rw [← htm_eq] at hin
  refine ⟨hin.1, fun hc_pos ↦ hin.2.1 (mul_pos hc_pos (div_pos h₀₁ h₁₀)), ?_⟩
  rw [outSpotFraction_eq_mul_inSpotFraction h₁₀, hin.2.2]
  dsimp only [ν₀₁, ν₁₀]
  have h10_ne : moment P 1 0 ≠ 0 := h₁₀.ne'
  have h01_ne : moment P 0 1 ≠ 0 := h₀₁.ne'
  field_simp

/-- Equal-bounds conversion time (`GWC.tex:504`, `ν₀₁ = ν₁₀`): at
`t = p / (ν₁₀ * (1 - p))` for `0 ≤ p < 1`, both `c_n(t) = p` and `c_k(t) = p`. -/
theorem spotFractions_eq_bounds_time {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (heq : moment P 0 1 = moment P 1 0)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    let t := p / (moment P 1 0 * (1 - p))
    0 ≤ t ∧ (0 < p → 0 < t) ∧ inSpotFraction P t = p ∧ outSpotFraction P t = p := by
  intro t
  have hden : 0 < moment P 1 0 * (1 - p) := mul_pos h₁₀ (sub_pos.mpr hp₁)
  have ht0 : 0 ≤ t := div_nonneg hp₀ hden.le
  have ht_pos : 0 < p → 0 < t := fun hp ↦ div_pos hp hden
  have hin : inSpotFraction P t = p := by
    rw [inSpotFraction_def, meanEdges_def]
    simp only [heq, ↓reduceIte, t]
    have h10_ne : moment P 1 0 ≠ 0 := h₁₀.ne'
    have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
    have hd : 1 + moment P 1 0 * (p / (moment P 1 0 * (1 - p))) ≠ 0 := by
      have hval : 1 + moment P 1 0 * (p / (moment P 1 0 * (1 - p))) = 1 / (1 - p) := by
        field_simp; ring
      rw [hval]
      exact one_div_ne_zero h1mp
    field_simp
    ring
  have hout : outSpotFraction P t = p := by
    rw [outSpotFraction_eq_mul_inSpotFraction h₁₀, heq, div_self h₁₀.ne', one_mul, hin]
  exact ⟨ht0, ht_pos, hin, hout⟩

/-- When `ν_{0,1} = ν_{1,0}`, both critical spot-conversion fractions coincide (`GWC.tex:504`). -/
theorem criticalInFraction_eq_criticalOutFraction_of_eq_bounds {P : PMF (ℕ × ℕ)}
    (heq : moment P 0 1 = moment P 1 0) :
    criticalInFraction P = criticalOutFraction P := by
  rw [criticalInFraction_def, criticalOutFraction_def, heq]

end Papers.arxiv_1607_03793
