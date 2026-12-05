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

public import Papers.arxiv_1607_03793.PhaseTransition

/-!
# Finite-Time and Asymptotic Phase-Transition Criteria and Section III.B Errata

Complete formalization under standard Lean axioms of the finite-time and asymptotic
phase-transition criteria (`eq:criterion2`, `GWC.tex`, lines 506-525) together with repaired
hypotheses and concrete counterexamples for the Section III.B root-sign and transition-criterion
errata (`GWC.tex`, lines 492-496 and 508-519) in Ivan Kryven, *Emergence of the giant
weak-component in directed random graphs with arbitrary degree distributions* (`arXiv:1607.03793v1`,
Physical Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.tendsto_branchingSpectralRadius_evolvingDegreePMF_atTop`: exact
  `t → ∞` limit of the evolving branching spectral radius.
- `Papers.arxiv_1607_03793.finiteTimeTransition_iff`, `finiteTimeTransition_iff_of_le_max`,
  `asymptoticTransition_iff`: sharp necessary and sufficient conditions for finite-time emergence
  and `ρ(t) → 1` asymptotics, repairing `eq:criterion2` when `ν_{1,1} > max ν_{0,1} ν_{1,0}`.
- `Papers.arxiv_1607_03793.eq_bounds_phase_transition`: equal-bounds specialization
  `ν_{0,1} = ν_{1,0}` showing `A₁ = A₂ = weakCriterionParam P` and moment convergence
  (`μ(t), μ_{0,2}(t), μ_{2,0}(t), μ_{1,1}(t)`).
- `Papers.arxiv_1607_03793.erratum_III_B_1_pure32`, `erratum_III_B_2_pure22`,
  `erratum_III_B_2_refutes_finiteTime_iff`, `erratum_III_B_2_refutes_asymptotic_iff`:
  verified counterexamples on `PMF.pure (3, 2)` and `PMF.pure (2, 2)`.

## Source correspondence

- `GWC.tex` lines 492-496 (`eq:quad`), 506-525 (`eq:criterion2`): finite-time and asymptotic
  phase-transition criteria, equal-bounds limit, and compiled-source discrepancy disproofs.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

/-! ### Repaired Finite-Time and Asymptotic Criteria (`eq:criterion2`) -/

private noncomputable def maxSpotFraction (P : PMF (ℕ × ℕ)) : ℝ :=
  if moment P 0 1 ≥ moment P 1 0 then 1 else moment P 0 1 / moment P 1 0

private lemma tendsto_branchingSpectralRadius_aux {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
        branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
      atTop
      (𝓝 (maxSpotFraction P *
        (moment P 1 1 +
          Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) /
        moment P 0 1)) := by
  have hlim := ((tendsto_inSpotFraction_atTop h₁₀ h₀₁).mul_const
    (moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))).div_const
    (moment P 0 1)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [ht.le, ↓reduceDIte]
  exact (branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht).symm

/-- Asymptotic limit of the evolving branching spectral radius as `t → ∞` (`GWC.tex:507, 519`). -/
theorem tendsto_branchingSpectralRadius_evolvingDegreePMF_atTop {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
        branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
      atTop
      (𝓝 ((if moment P 0 1 ≥ moment P 1 0 then 1 else moment P 0 1 / moment P 1 0) *
        (moment P 1 1 +
          Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) /
        moment P 0 1)) :=
  tendsto_branchingSpectralRadius_aux hP h₁₀ h₀₁

/-- Sharp necessary and sufficient criterion for finite-time weak-component emergence, repairing
`eq:criterion2` (`GWC.tex:508-518`) when `ν_{1,1} > max ν_{0,1} ν_{1,0}`. -/
theorem finiteTimeTransition_iff {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    ((∃ t : ℝ, ∃ ht : 0 < t,
        1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
      (∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le))) ∧
    ((∃ t : ℝ, ∃ ht : 0 < t,
        1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
      (moment P 0 1 ≥ moment P 1 0 ∧
          (0 < finiteTimeParamA1 P ∨ moment P 0 1 < moment P 1 1)) ∨
        (moment P 0 1 ≤ moment P 1 0 ∧
          (0 < finiteTimeParamA2 P ∨ moment P 1 0 < moment P 1 1))) := by
  set S := Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) :=
    Real.sq_sqrt (moment_diff_prod_nonneg hP)
  have hr_g : (∃ t : ℝ, ∃ ht : 0 < t,
        1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
      (∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) := by
    constructor
    · rintro ⟨t, ht, hgt⟩
      have h2t := hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le
      have hbal := isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le
      have hμ : 0 < meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
        rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]
        exact meanEdges_pos h₀₁ h₁₀ ht
      exact ⟨t, ht, giantWeakFraction_pos_of_one_lt_branchingSpectralRadius h2t hbal hμ hgt⟩
    · rintro ⟨t, ht, hG⟩
      have h2t := hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le
      have hbal := isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le
      have hμ : 0 < meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
        rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]
        exact meanEdges_pos h₀₁ h₁₀ ht
      have hge : 1 ≤ branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
        by_contra hlt
        have h0 := giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one
          h2t hbal hμ (lt_of_not_ge hlt)
        linarith
      rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht] at hge
      have hrad_pos : 0 < moment P 1 1 + S := by
        by_contra hle
        have h0 : moment P 1 1 + S = 0 :=
          le_antisymm (le_of_not_gt hle) (add_nonneg (moment_nonneg P 1 1) hS_nn)
        rw [h0, mul_zero, zero_div] at hge
        linarith
      have ht1 : 0 < t + 1 := by linarith
      refine ⟨t + 1, ht1, ?_⟩
      rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht1]
      have hmono := strictMonoOn_inSpotFraction h₁₀ h₀₁ ht.le ht1.le (by linarith)
      have hlt' : inSpotFraction P t * (moment P 1 1 + S) / moment P 0 1 <
          inSpotFraction P (t + 1) * (moment P 1 1 + S) / moment P 0 1 :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hmono hrad_pos) h₀₁
      linarith
  have hmax : (∃ t : ℝ, ∃ ht : 0 < t,
        1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
      moment P 0 1 < maxSpotFraction P * (moment P 1 1 + S) := by
    constructor
    · rintro ⟨t, ht, hgt⟩
      rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht, one_lt_div h₀₁] at hgt
      have hlt_max : inSpotFraction P t < maxSpotFraction P := by
        have hlt := inSpotFraction_lt_min h₁₀ h₀₁ ht.le
        dsimp [maxSpotFraction]
        split_ifs
        · exact hlt.trans_le (min_le_left _ _)
        · exact hlt.trans_le (min_le_right _ _)
      have hle : inSpotFraction P t * (moment P 1 1 + S) ≤
          maxSpotFraction P * (moment P 1 1 + S) :=
        mul_le_mul_of_nonneg_right hlt_max.le (add_nonneg (moment_nonneg P 1 1) hS_nn)
      linarith
    · intro hlt
      have hrad_pos : 0 < moment P 1 1 + S := by
        by_contra hle
        have h0 : moment P 1 1 + S = 0 :=
          le_antisymm (le_of_not_gt hle) (add_nonneg (moment_nonneg P 1 1) hS_nn)
        rw [h0, mul_zero] at hlt
        linarith
      have hlim : Tendsto (fun t : ℝ ↦ inSpotFraction P t * (moment P 1 1 + S)) atTop
          (𝓝 (maxSpotFraction P * (moment P 1 1 + S))) :=
        (tendsto_inSpotFraction_atTop h₁₀ h₀₁).mul_const (moment P 1 1 + S)
      rcases ((hlim.eventually (Ioi_mem_nhds hlt)).and
          (eventually_gt_atTop (0 : ℝ))).exists with ⟨t, hgt, ht⟩
      refine ⟨t, ht, ?_⟩
      rw [branchingSpectralRadius_evolvingDegreePMF hP h₁₀ h₀₁ ht, one_lt_div h₀₁]
      exact hgt
  have hcases : moment P 0 1 < maxSpotFraction P * (moment P 1 1 + S) ↔
      (moment P 0 1 ≥ moment P 1 0 ∧
          (0 < finiteTimeParamA1 P ∨ moment P 0 1 < moment P 1 1)) ∨
        (moment P 0 1 ≤ moment P 1 0 ∧
          (0 < finiteTimeParamA2 P ∨ moment P 1 0 < moment P 1 1)) := by
    have hsqrt_gt : ∀ a : ℝ, (a < S ↔ a ^ 2 < S ^ 2 ∨ a < 0) := fun a ↦ by
      by_cases ha : a < 0
      · simp [ha, ha.trans_le hS_nn]
      · push Not at ha
        simp only [not_lt.mpr ha, or_false]
        nth_rw 1 [← Real.sqrt_sq hS_nn]
        exact Real.lt_sqrt ha
    by_cases hge : moment P 0 1 ≥ moment P 1 0
    · have hmax_eq : maxSpotFraction P = 1 := by simp [maxSpotFraction, hge]
      rw [hmax_eq, one_mul]
      have heq1 : (moment P 0 1 < moment P 1 1 + S) ↔
          (0 < finiteTimeParamA1 P ∨ moment P 0 1 < moment P 1 1) := by
        have hs := hsqrt_gt (moment P 0 1 - moment P 1 1)
        rw [finiteTimeParamA1_def, ← hS2]
        constructor
        · intro h
          rcases hs.mp (by linarith) with hsq | hneg
          · left; nlinarith
          · right; linarith
        · intro h
          have : moment P 0 1 - moment P 1 1 < S := hs.mpr (by
            rcases h with hA | h11
            · left; nlinarith
            · right; linarith)
          linarith
      constructor
      · intro h; exact Or.inl ⟨hge, heq1.mp h⟩
      · rintro (⟨_, h⟩ | ⟨hle, h⟩)
        · exact heq1.mpr h
        · have heq : moment P 0 1 = moment P 1 0 := le_antisymm hle hge
          have heqA : finiteTimeParamA1 P = finiteTimeParamA2 P := by
            rw [finiteTimeParamA1_def, finiteTimeParamA2_def, heq]
          rw [← heqA] at h
          rw [← heq] at h
          exact heq1.mpr h
    · have hlt : moment P 0 1 < moment P 1 0 := lt_of_not_ge hge
      have hmax_eq : maxSpotFraction P = moment P 0 1 / moment P 1 0 := by
        simp [maxSpotFraction, hge]
      rw [hmax_eq]
      have hmul_iff : moment P 0 1 < (moment P 0 1 / moment P 1 0) * (moment P 1 1 + S) ↔
          moment P 1 0 < moment P 1 1 + S := by
        have hpos : 0 < moment P 0 1 / moment P 1 0 := div_pos h₀₁ h₁₀
        have heq_lhs : moment P 0 1 = (moment P 0 1 / moment P 1 0) * moment P 1 0 := by
          field_simp [h₁₀.ne']
        nth_rw 1 [heq_lhs]
        exact mul_lt_mul_iff_right₀ hpos
      have heq2 : (moment P 1 0 < moment P 1 1 + S) ↔
          (0 < finiteTimeParamA2 P ∨ moment P 1 0 < moment P 1 1) := by
        have hs := hsqrt_gt (moment P 1 0 - moment P 1 1)
        rw [finiteTimeParamA2_def, ← hS2]
        constructor
        · intro h
          rcases hs.mp (by linarith) with hsq | hneg
          · left; nlinarith
          · right; linarith
        · intro h
          have : moment P 1 0 - moment P 1 1 < S := hs.mpr (by
            rcases h with hA | h11
            · left; nlinarith
            · right; linarith)
          linarith
      constructor
      · intro h; exact Or.inr ⟨hlt.le, heq2.mp (hmul_iff.mp h)⟩
      · rintro (⟨hge', _⟩ | ⟨_, h⟩)
        · exact absurd hge' hge
        · exact hmul_iff.mpr (heq2.mpr h)
  exact ⟨hr_g, hmax.trans hcases⟩

/-- Repaired `eq:criterion2` biconditional under `ν_{1,1} ≤ max ν_{0,1} ν_{1,0}`
(`GWC.tex:508-518`). -/
theorem finiteTimeTransition_iff_of_le_max {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (h11 : moment P 1 1 ≤ max (moment P 0 1) (moment P 1 0)) :
    (∃ t : ℝ, ∃ ht : 0 < t,
        1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
      (0 < finiteTimeParamA1 P ∧ moment P 0 1 ≥ moment P 1 0) ∨
        (0 < finiteTimeParamA2 P ∧ moment P 0 1 ≤ moment P 1 0) := by
  rw [(finiteTimeTransition_iff hP h₁₀ h₀₁).2]
  constructor
  · rintro (⟨hge, hA | hlt⟩ | ⟨hle, hA | hlt⟩)
    · exact Or.inl ⟨hA, hge⟩
    · exfalso; rw [max_eq_left hge] at h11; linarith
    · exact Or.inr ⟨hA, hle⟩
    · exfalso; rw [max_eq_right hle] at h11; linarith
  · rintro (⟨hA, hge⟩ | ⟨hA, hle⟩)
    · exact Or.inl ⟨hge, Or.inl hA⟩
    · exact Or.inr ⟨hle, Or.inl hA⟩

/-- Sharp necessary and sufficient criterion for an asymptotic phase transition `ρ(t) → 1`
as `t → ∞` (`GWC.tex:519`). -/
theorem asymptoticTransition_iff {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
        branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
      atTop (𝓝 1) ↔
      (moment P 0 1 ≥ moment P 1 0 ∧ finiteTimeParamA1 P = 0 ∧
          moment P 1 1 ≤ moment P 0 1) ∨
        (moment P 0 1 ≤ moment P 1 0 ∧ finiteTimeParamA2 P = 0 ∧
          moment P 1 1 ≤ moment P 1 0) := by
  set S := Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) :=
    Real.sq_sqrt (moment_diff_prod_nonneg hP)
  have htend := tendsto_branchingSpectralRadius_aux hP h₁₀ h₀₁
  have hlhs : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
        branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
      atTop (𝓝 1) ↔
      maxSpotFraction P * (moment P 1 1 + S) / moment P 0 1 = 1 :=
    ⟨fun h ↦ tendsto_nhds_unique htend h, fun h ↦ by rwa [h] at htend⟩
  rw [hlhs, div_eq_one_iff_eq h₀₁.ne']
  by_cases hge : moment P 0 1 ≥ moment P 1 0
  · have hmax_eq : maxSpotFraction P = 1 := by simp [maxSpotFraction, hge]
    rw [hmax_eq, one_mul]
    have heq1 : moment P 1 1 + S = moment P 0 1 ↔
        finiteTimeParamA1 P = 0 ∧ moment P 1 1 ≤ moment P 0 1 := by
      rw [finiteTimeParamA1_def, ← hS2]
      constructor
      · intro h
        have hS_eq : S = moment P 0 1 - moment P 1 1 := by linarith
        refine ⟨?_, by linarith⟩
        rw [hS_eq]
        ring
      · rintro ⟨hA, hle⟩
        have hsq : S ^ 2 = (moment P 0 1 - moment P 1 1) ^ 2 := by linarith
        have heq_sq := (Real.sqrt_eq_iff_eq_sq (moment_diff_prod_nonneg hP)
          (sub_nonneg.mpr hle)).mpr (hS2.symm.trans hsq)
        change S = moment P 0 1 - moment P 1 1 at heq_sq
        linarith
    constructor
    · intro h; exact Or.inl ⟨hge, heq1.mp h⟩
    · rintro (⟨_, h⟩ | ⟨hle, hA, hle2⟩)
      · exact heq1.mpr h
      · have heq : moment P 0 1 = moment P 1 0 := le_antisymm hle hge
        have heqA : finiteTimeParamA1 P = finiteTimeParamA2 P := by
          rw [finiteTimeParamA1_def, finiteTimeParamA2_def, heq]
        exact heq1.mpr ⟨heqA.trans hA, by rwa [heq]⟩
  · have hlt : moment P 0 1 < moment P 1 0 := lt_of_not_ge hge
    have hmax_eq : maxSpotFraction P = moment P 0 1 / moment P 1 0 := by
      simp [maxSpotFraction, hge]
    rw [hmax_eq]
    have hmul_iff : (moment P 0 1 / moment P 1 0) * (moment P 1 1 + S) = moment P 0 1 ↔
        moment P 1 1 + S = moment P 1 0 := by
      have hpos : 0 < moment P 0 1 / moment P 1 0 := div_pos h₀₁ h₁₀
      have hrew : moment P 0 1 = (moment P 0 1 / moment P 1 0) * moment P 1 0 := by
        field_simp [h₁₀.ne']
      nth_rw 2 [hrew]
      exact ⟨fun h ↦ mul_left_cancel₀ hpos.ne' h, fun h ↦ by rw [h]⟩
    have heq2 : moment P 1 1 + S = moment P 1 0 ↔
        finiteTimeParamA2 P = 0 ∧ moment P 1 1 ≤ moment P 1 0 := by
      rw [finiteTimeParamA2_def, ← hS2]
      constructor
      · intro h
        have hS_eq : S = moment P 1 0 - moment P 1 1 := by linarith
        refine ⟨?_, by linarith⟩
        rw [hS_eq]
        ring
      · rintro ⟨hA, hle⟩
        have hsq : S ^ 2 = (moment P 1 0 - moment P 1 1) ^ 2 := by linarith
        have heq_sq := (Real.sqrt_eq_iff_eq_sq (moment_diff_prod_nonneg hP)
          (sub_nonneg.mpr hle)).mpr (hS2.symm.trans hsq)
        change S = moment P 1 0 - moment P 1 1 at heq_sq
        linarith
    rw [hmul_iff, heq2]
    constructor
    · intro h; exact Or.inr ⟨hlt.le, h⟩
    · rintro (⟨hge', _⟩ | ⟨_, h⟩)
      · exact absurd hge' hge
      · exact h

/-- Equal-bounds specialization (`GWC.tex:521-525`): when `ν_{0,1} = ν_{1,0}`, both `A_1` and
`A_2` equal `weakCriterionParam P`, and the mean and second moments of `evolvingDegreePMF P`
converge to those of `P` as `t → ∞`. -/
theorem eq_bounds_phase_transition {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (heq : moment P 0 1 = moment P 1 0) :
    finiteTimeParamA1 P = weakCriterionParam P ∧
      finiteTimeParamA2 P = weakCriterionParam P ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0) atTop (𝓝 (moment P 1 0)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 2 else 0) atTop (𝓝 (moment P 0 2)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 2 0 else 0) atTop (𝓝 (moment P 2 0)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 1 else 0) atTop (𝓝 (moment P 1 1)) := by
  have hA1 : finiteTimeParamA1 P = weakCriterionParam P := by
    rw [finiteTimeParamA1_def, weakCriterionParam_def, meanDegree_def, heq]; ring
  have hA2 : finiteTimeParamA2 P = weakCriterionParam P := by
    rw [finiteTimeParamA2_def, weakCriterionParam_def, meanDegree_def, heq]; ring
  have hcn : Tendsto (inSpotFraction P) atTop (𝓝 1) := by
    simpa [heq] using tendsto_inSpotFraction_atTop h₁₀ h₀₁
  have hck : Tendsto (outSpotFraction P) atTop (𝓝 1) := by
    simpa [heq, div_self h₁₀.ne'] using tendsto_outSpotFraction_atTop h₁₀ h₀₁
  have hμ : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
      meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0) atTop (𝓝 (moment P 1 0)) := by
    have hlim : Tendsto (fun t ↦ meanEdges (moment P 0 1) (moment P 1 0) t) atTop
        (𝓝 (moment P 1 0)) := by
      simpa [heq] using tendsto_meanEdges_atTop h₀₁ h₁₀
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [ht, ↓reduceDIte]
    exact (meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht).symm
  have h02 : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 2 else 0) atTop (𝓝 (moment P 0 2)) := by
    have hlim : Tendsto (fun t ↦ outSpotFraction P t * moment P 0 1 -
        outSpotFraction P t ^ 2 * moment P 0 1 + outSpotFraction P t ^ 2 * moment P 0 2)
        atTop (𝓝 (1 * moment P 0 1 - 1 ^ 2 * moment P 0 1 + 1 ^ 2 * moment P 0 2)) :=
      ((hck.mul_const _).sub ((hck.pow 2).mul_const _)).add ((hck.pow 2).mul_const _)
    have heq02 : 1 * moment P 0 1 - (1 : ℝ) ^ 2 * moment P 0 1 + (1 : ℝ) ^ 2 * moment P 0 2 =
        moment P 0 2 := by ring
    rw [heq02] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [ht, ↓reduceDIte]
    exact (moment_evolvingDegreePMF_zero_two hP h₁₀ h₀₁ ht).symm
  have h20 : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 2 0 else 0) atTop (𝓝 (moment P 2 0)) := by
    have hlim : Tendsto (fun t ↦ inSpotFraction P t * moment P 1 0 -
        inSpotFraction P t ^ 2 * moment P 1 0 + inSpotFraction P t ^ 2 * moment P 2 0)
        atTop (𝓝 (1 * moment P 1 0 - 1 ^ 2 * moment P 1 0 + 1 ^ 2 * moment P 2 0)) :=
      ((hcn.mul_const _).sub ((hcn.pow 2).mul_const _)).add ((hcn.pow 2).mul_const _)
    have heq20 : 1 * moment P 1 0 - (1 : ℝ) ^ 2 * moment P 1 0 + (1 : ℝ) ^ 2 * moment P 2 0 =
        moment P 2 0 := by ring
    rw [heq20] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [ht, ↓reduceDIte]
    exact (moment_evolvingDegreePMF_two_zero hP h₁₀ h₀₁ ht).symm
  have h11 : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 1 else 0) atTop (𝓝 (moment P 1 1)) := by
    have hlim : Tendsto (fun t ↦ inSpotFraction P t * outSpotFraction P t * moment P 1 1)
        atTop (𝓝 (1 * 1 * moment P 1 1)) := (hcn.mul hck).mul_const _
    rw [one_mul, one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [ht, ↓reduceDIte]
    exact (moment_evolvingDegreePMF_one_one hP h₁₀ h₀₁ ht).symm
  exact ⟨hA1, hA2, hμ, h02, h20, h11⟩

/-! ### Section III.B Errata Counterexamples (`GWC.tex:492-496`, `508-519`) -/

private lemma moment_pure_pair (n k i j : ℕ) :
    moment (PMF.pure (n, k)) i j = (n : ℝ) ^ i * (k : ℝ) ^ j := by
  rw [moment_apply, tsum_eq_single (n, k) fun p hp ↦ by simp [PMF.pure_apply, hp]]
  simp [PMF.pure_apply]

private lemma hasSecondMoments_pure_pair (n k : ℕ) :
    HasSecondMoments (PMF.pure (n, k)) :=
  hasSecondMoments_of_finite_support (by simp [PMF.support_pure])

/-- Erratum III.B.1 (`GWC.tex:492-496`, `eq:quad`): on `P = PMF.pure (3, 2)`,
`quadCoeffA = -24 < 0`, BOTH real roots `(3 ± √3) / 6` of `a x^2 + b x + c = 0` are strictly
positive (refuting that the smallest root is always negative), and `x = 1 > c_{n,critical}` gives
`a x^2 + b x + c = -4 < 0`. -/
theorem erratum_III_B_1_pure32 :
    let P : PMF (ℕ × ℕ) := PMF.pure (3, 2)
    HasSecondMoments P ∧ 0 < moment P 1 0 ∧ 0 < moment P 0 1 ∧
      quadCoeffA P = -24 ∧ quadCoeffB P = 24 ∧ quadCoeffC P = -4 ∧
      criticalInFraction P = (3 - Real.sqrt 3) / 6 ∧
      (∀ r : ℝ, quadCoeffA P * r ^ 2 + quadCoeffB P * r + quadCoeffC P = 0 →
        (r = (3 - Real.sqrt 3) / 6 ∨ r = (3 + Real.sqrt 3) / 6) ∧ 0 < r) ∧
      criticalInFraction P < 1 ∧
      quadCoeffA P * (1 : ℝ) ^ 2 + quadCoeffB P * 1 + quadCoeffC P = -4 := by
  intro P
  have hP := hasSecondMoments_pure_pair 3 2
  have hm10 : moment P 1 0 = 3 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm01 : moment P 0 1 = 2 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm20 : moment P 2 0 = 9 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm02 : moment P 0 2 = 4 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm11 : moment P 1 1 = 6 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have ha : quadCoeffA P = -24 := by
    rw [quadCoeffA_def, hm10, hm01, hm20, hm02, hm11]; norm_num
  have hb : quadCoeffB P = 24 := by rw [quadCoeffB_def, hm01, hm11]; norm_num
  have hc : quadCoeffC P = -4 := by rw [quadCoeffC_def, hm01]; norm_num
  have hs12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcrit : criticalInFraction P = (3 - Real.sqrt 3) / 6 := by
    rw [criticalInFraction_def, hm01, hm11, hm02, hm20, hm10]
    have h12 : (4 - 2 : ℝ) * (9 - 3) = 12 := by norm_num
    rw [h12, hs12, div_eq_div_iff (by positivity) (by norm_num)]
    linarith [hsq3]
  have hsqrt_lt3 : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hroot1_pos : 0 < (3 - Real.sqrt 3) / 6 := by linarith
  have hroot2_pos : 0 < (3 + Real.sqrt 3) / 6 := by positivity
  refine ⟨hP, by linarith, by linarith, ha, hb, hc, hcrit, fun r hr ↦ ?_, ?_, ?_⟩
  · have hpoly : -24 * r ^ 2 + 24 * r - 4 =
        -24 * (r - (3 - Real.sqrt 3) / 6) * (r - (3 + Real.sqrt 3) / 6) := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        -24 * r ^ 2 + 24 * r - 4
            = -24 * r ^ 2 + 24 * r - (6 - 2 / 3 * Real.sqrt 3 ^ 2) := by rw [hsq]; norm_num
        _ = -24 * (r - (3 - Real.sqrt 3) / 6) * (r - (3 + Real.sqrt 3) / 6) := by ring
    rw [ha, hb, hc] at hr
    have hfac : -24 * (r - (3 - Real.sqrt 3) / 6) * (r - (3 + Real.sqrt 3) / 6) = 0 := by
      linarith [hr, hpoly]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1'
      · norm_num at h0
      · have hr1 : r = (3 - Real.sqrt 3) / 6 := sub_eq_zero.mp h1'
        exact ⟨Or.inl hr1, by rw [hr1]; exact hroot1_pos⟩
    · have hr2 : r = (3 + Real.sqrt 3) / 6 := sub_eq_zero.mp h2
      exact ⟨Or.inr hr2, by rw [hr2]; exact hroot2_pos⟩
  · rw [hcrit]; have := Real.sqrt_nonneg 3; linarith
  · rw [ha, hb, hc]; norm_num

private lemma pure22_data :
    let P : PMF (ℕ × ℕ) := PMF.pure (2, 2)
    HasSecondMoments P ∧ 0 < moment P 1 0 ∧ 0 < moment P 0 1 ∧
      finiteTimeParamA1 P = 0 ∧ finiteTimeParamA2 P = 0 ∧
      criticalInFraction P = 1 / 3 ∧
      (1 : ℝ) < branchingSpectralRadius (evolvingDegreePMF P
        (by rw [moment_pure_pair]; norm_num : 0 < moment P 1 0)
        (by rw [moment_pure_pair]; norm_num : 0 < moment P 0 1)
        (by norm_num : (0 : ℝ) ≤ 1)) ∧
      0 < giantWeakFraction (evolvingDegreePMF P
        (by rw [moment_pure_pair]; norm_num : 0 < moment P 1 0)
        (by rw [moment_pure_pair]; norm_num : 0 < moment P 0 1)
        (by norm_num : (0 : ℝ) ≤ 1)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          branchingSpectralRadius (evolvingDegreePMF P
            (by rw [moment_pure_pair]; norm_num : 0 < moment P 1 0)
            (by rw [moment_pure_pair]; norm_num : 0 < moment P 0 1) ht) else 0)
        atTop (𝓝 3) := by
  intro P
  have hP := hasSecondMoments_pure_pair 2 2
  have hm10 : moment P 1 0 = 2 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm01 : moment P 0 1 = 2 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm20 : moment P 2 0 = 4 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm02 : moment P 0 2 = 4 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have hm11 : moment P 1 1 = 4 := by dsimp [P]; rw [moment_pure_pair]; norm_num
  have h10 : 0 < moment P 1 0 := by linarith
  have h01 : 0 < moment P 0 1 := by linarith
  have hA1 : finiteTimeParamA1 P = 0 := by
    rw [finiteTimeParamA1_def, hm02, hm01, hm20, hm10, hm11]; norm_num
  have hA2 : finiteTimeParamA2 P = 0 := by
    rw [finiteTimeParamA2_def, hm02, hm01, hm20, hm10, hm11]; norm_num
  have hsqrt4 : Real.sqrt ((4 - 2 : ℝ) * (4 - 2)) = 2 := by
    rw [show (4 - 2 : ℝ) * (4 - 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcrit : criticalInFraction P = 1 / 3 := by
    rw [criticalInFraction_def, hm01, hm11, hm02, hm20, hm10, hsqrt4]
    norm_num
  have hrad_val : moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) = 6 := by
    rw [hm11, hm02, hm01, hm20, hm10, hsqrt4]
    norm_num
  have ht1 : (0 : ℝ) < 1 := zero_lt_one
  have hcn1 : inSpotFraction P 1 = 2 / 3 := by
    rw [inSpotFraction_def, meanEdges_def, hm01, hm10]
    norm_num
  have hrho1 : branchingSpectralRadius (evolvingDegreePMF P h10 h01 ht1.le) = 2 := by
    rw [branchingSpectralRadius_evolvingDegreePMF hP h10 h01 ht1, hcn1, hrad_val, hm01]
    norm_num
  have hG1 : 0 < giantWeakFraction (evolvingDegreePMF P h10 h01 ht1.le) :=
    giantWeakFraction_pos_of_one_lt_branchingSpectralRadius
      (hasSecondMoments_evolvingDegreePMF hP h10 h01 ht1.le)
      (isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h10 h01 ht1.le)
      (by
        rw [meanDegree_evolvingDegreePMF hP.one_zero h10 h01 ht1.le]
        exact meanEdges_pos h01 h10 ht1)
      (by rw [hrho1]; exact one_lt_two)
  have htend : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
      branchingSpectralRadius (evolvingDegreePMF P h10 h01 ht) else 0) atTop (𝓝 3) := by
    have h0 := tendsto_branchingSpectralRadius_evolvingDegreePMF_atTop hP h10 h01
    have hlim : (if moment P 0 1 ≥ moment P 1 0 then (1 : ℝ) else moment P 0 1 / moment P 1 0) *
        (moment P 1 1 +
          Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) /
        moment P 0 1 = 3 := by
      rw [hrad_val, hm01, hm10]
      norm_num
    rwa [hlim] at h0
  exact ⟨hP, h10, h01, hA1, hA2, hcrit, by rw [hrho1]; exact one_lt_two, hG1, htend⟩

/-- Erratum III.B.2 concrete witness (`GWC.tex:508-519`, `eq:criterion2`): on `P = PMF.pure (2, 2)`,
`A_1 = 0` and `A_2 = 0`, yet `c_{n,critical} = 1 / 3`, at `t = 1` the evolving spectral radius
is `2 > 1` with `0 < giantWeakFraction`, and as `t → ∞` the spectral radius converges to `3 ≠ 1`. -/
theorem erratum_III_B_2_pure22 :
    let P : PMF (ℕ × ℕ) := PMF.pure (2, 2)
    HasSecondMoments P ∧ 0 < moment P 1 0 ∧ 0 < moment P 0 1 ∧
      finiteTimeParamA1 P = 0 ∧ finiteTimeParamA2 P = 0 ∧
      criticalInFraction P = 1 / 3 ∧
      (∃ t : ℝ, ∃ ht : 0 < t,
        1 < branchingSpectralRadius (evolvingDegreePMF P
          (by rw [moment_pure_pair]; norm_num : 0 < moment P 1 0)
          (by rw [moment_pure_pair]; norm_num : 0 < moment P 0 1) ht.le) ∧
        0 < giantWeakFraction (evolvingDegreePMF P
          (by rw [moment_pure_pair]; norm_num : 0 < moment P 1 0)
          (by rw [moment_pure_pair]; norm_num : 0 < moment P 0 1) ht.le)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          branchingSpectralRadius (evolvingDegreePMF P
            (by rw [moment_pure_pair]; norm_num : 0 < moment P 1 0)
            (by rw [moment_pure_pair]; norm_num : 0 < moment P 0 1) ht) else 0)
        atTop (𝓝 3) := by
  have d := pure22_data
  exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1,
    ⟨1, zero_lt_one, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1⟩, d.2.2.2.2.2.2.2.2⟩

/-- Erratum III.B.2 disproof (`GWC.tex:508-518`, `eq:criterion2`): the printed finite-time
biconditional `(∃ t > 0, 0 < giantWeakFraction ...) ↔ (A₁ > 0 ∧ ν₀₁ ≥ ν₁₀) ∨ (A₂ > 0 ∧ ν₀₁ ≤ ν₁₀)`
is false in general, as witnessed by `PMF.pure (2, 2)`. -/
theorem erratum_III_B_2_refutes_finiteTime_iff :
    ¬ (∀ (P : PMF (ℕ × ℕ)), HasSecondMoments P →
        ∀ (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1),
        (∃ t : ℝ, ∃ ht : 0 < t,
            0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
          (0 < finiteTimeParamA1 P ∧ moment P 0 1 ≥ moment P 1 0) ∨
            (0 < finiteTimeParamA2 P ∧ moment P 0 1 ≤ moment P 1 0)) := by
  intro h
  have d := erratum_III_B_2_pure22
  rcases d.2.2.2.2.2.2.1 with ⟨t, ht, _, hG⟩
  have heq := (h (PMF.pure (2, 2)) d.1 d.2.1 d.2.2.1).mp ⟨t, ht, hG⟩
  rcases heq with ⟨hA1, _⟩ | ⟨hA2, _⟩ <;> linarith [d.2.2.2.1, d.2.2.2.2.1]

/-- Erratum III.B.2 disproof (`GWC.tex:519`): neither `A₁ = 0 ∧ A₂ = 0` nor the equality-replaced
`eq:criterion2` condition `(A₁ = 0 ∧ ν₀₁ ≥ ν₁₀) ∨ (A₂ = 0 ∧ ν₀₁ ≤ ν₁₀)` implies an asymptotic
critical point `ρ(t) → 1` as `t → ∞`, as witnessed by `PMF.pure (2, 2)`. -/
theorem erratum_III_B_2_refutes_asymptotic_iff :
    (¬ ∀ (P : PMF (ℕ × ℕ)), HasSecondMoments P →
        ∀ (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1),
        (finiteTimeParamA1 P = 0 ∧ finiteTimeParamA2 P = 0) →
          Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
              branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
            atTop (𝓝 1)) ∧
    (¬ ∀ (P : PMF (ℕ × ℕ)), HasSecondMoments P →
        ∀ (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1),
        ((finiteTimeParamA1 P = 0 ∧ moment P 0 1 ≥ moment P 1 0) ∨
            (finiteTimeParamA2 P = 0 ∧ moment P 0 1 ≤ moment P 1 0)) →
          Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
              branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
            atTop (𝓝 1)) := by
  have d := erratum_III_B_2_pure22
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlim1 := h (PMF.pure (2, 2)) d.1 d.2.1 d.2.2.1 ⟨d.2.2.2.1, d.2.2.2.2.1⟩
    have huniq := tendsto_nhds_unique hlim1 d.2.2.2.2.2.2.2
    norm_num at huniq
  · have hlim1 := h (PMF.pure (2, 2)) d.1 d.2.1 d.2.2.1
      (Or.inl ⟨d.2.2.2.1, by rw [moment_pure_pair, moment_pure_pair]; norm_num⟩)
    have huniq := tendsto_nhds_unique hlim1 d.2.2.2.2.2.2.2
    norm_num at huniq

end Papers.arxiv_1607_03793
