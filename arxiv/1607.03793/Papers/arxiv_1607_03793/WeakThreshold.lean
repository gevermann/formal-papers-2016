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

public import Papers.arxiv_1607_03793.TopologicalSeparation
public import Papers.arxiv_1607_03793.WeakFixedPoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Giant Weak-Component Threshold, Table I Criteria, and Section II Errata

Formalization under standard Lean axioms of the giant weak-component phase-transition
threshold, comparisons with undirected and giant in/out-component criteria, and Section II
compiled-source discrepancy disproofs (`GWC.tex`, lines 79 and 180-245) of Ivan Kryven,
*Emergence of the giant weak-component in directed random graphs with arbitrary degree
distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main declarations

- `Papers.arxiv_1607_03793.giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one`,
  `giantWeakFraction_pos_of_one_lt_branchingSpectralRadius`: sharp subcritical/supercritical
  threshold on `branchingSpectralRadius u`.
- `Papers.arxiv_1607_03793.branchingSpectralRadius_lt_one_iff_weakCriterionParam_neg`,
  `branchingSpectralRadius_gt_one_iff_weakCriterionParam_pos`,
  `giantWeakFraction_eq_zero_of_weakCriterionParam_neg`,
  `giantWeakFraction_pos_of_weakCriterionParam_pos`: equivalence with `weakCriterionParam u`
  under the hypothesis `moment u 1 1 ≤ meanDegree u`.
- `Papers.arxiv_1607_03793.branchingSpectralRadius_gt_one_of_inOutCriterionParam_pos`,
  `giantWeakFraction_pos_of_inOutCriterionParam_pos`: repaired sufficiency of
  `0 < inOutCriterionParam u` for giant weak-component emergence.
- `Papers.arxiv_1607_03793.molloyReedParam_undirectedDegreePMF`,
  `molloyReedParam_undirectedDegreePMF_balanced`, `molloyReedParam_pure_pos_iff`,
  `molloyReedParam_undirectedDegreePMF_fig1DirectedPMF`: Table I undirected and Bethe-lattice
  comparisons.
- `Papers.arxiv_1607_03793.printedUFormula_eq_weakCriterionParam_add_sq`,
  `erratum_II_1a_fig1DirectedPMF`, `erratum_II_1b_weakOutPGF`, `erratum_II_1b_weakInPGF`,
  `erratum_II_1b_weakPGF`, `erratum2PMF`, `erratum_II_2_refutes_iff_weakCriterionParam`,
  `erratum_II_2_refutes_inOut_implies_weakCriterionParam`, `erratum_II_3_fig1DirectedPMF`:
  formalized Section II errata disproofs on genuine finite-moment edge-balanced distributions.
-/

public section

namespace Papers.arxiv_1607_03793

open Filter Topology
open scoped ENNReal NNReal

/-! ### Giant Weak-Component Criticality via the Branching Spectral Radius -/

/-- Subcritical extinction: when `branchingSpectralRadius u < 1`, the giant weak-component
fraction vanishes (`giantWeakFraction u = 0`). -/
theorem giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hrho : branchingSpectralRadius u < 1) : giantWeakFraction u = 0 := by
  rw [giantWeakFraction_def, (weakPGF_one_eq_one_iff hbal hpos).mpr
    ⟨weakOutPGF_one_eq_one_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho,
      weakInPGF_one_eq_one_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho⟩, sub_self]

private lemma branchingSpectralRadius_eq_add_sqrt {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u) :
    let μ := meanDegree u
    let b := (moment u 0 2 - μ) / μ
    let c := (moment u 2 0 - μ) / μ
    0 ≤ b ∧ 0 ≤ c ∧
      branchingSpectralRadius u = moment u 1 1 / μ + Real.sqrt (b * c) := by
  have hb_nn : 0 ≤ (moment u 0 2 - meanDegree u) / meanDegree u := by
    have h02 : meanDegree u ≤ moment u 0 2 := by
      rw [← hbal.moment_zero_one_eq]; exact moment_zero_one_le_zero_two h2.zero_two
    exact div_nonneg (sub_nonneg.mpr h02) hpos.le
  have hc_nn : 0 ≤ (moment u 2 0 - meanDegree u) / meanDegree u := by
    have h20 : meanDegree u ≤ moment u 2 0 := by
      rw [meanDegree_def]; exact moment_one_zero_le_two_zero h2.two_zero
    exact div_nonneg (sub_nonneg.mpr h20) hpos.le
  refine ⟨hb_nn, hc_nn, ?_⟩
  have hsq : Real.sqrt (((moment u 0 2 - meanDegree u) / meanDegree u) *
      ((moment u 2 0 - meanDegree u) / meanDegree u)) =
      Real.sqrt ((moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u)) /
        meanDegree u := by
    rw [div_mul_div_comm, ← sq, Real.sqrt_div (mul_nonneg (mul_nonneg hb_nn hpos.le |> fun h ↦ by
        exact (div_nonneg_iff.mp hb_nn).elim (fun h1 ↦ h1.1) fun h1 ↦ by linarith)
      (sub_nonneg.mpr (by rw [meanDegree_def]; exact moment_one_zero_le_two_zero h2.two_zero))),
      Real.sqrt_sq hpos.le]
  rw [branchingSpectralRadius_def, add_div, hsq]

private lemma exists_pos_perron_eigenvector {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hrho : 1 < a + Real.sqrt (b * c)) :
    ∃ v₁ v₂ : ℝ, 0 < v₁ ∧ 0 < v₂ ∧ v₁ < a * v₁ + b * v₂ ∧ v₂ < c * v₁ + a * v₂ := by
  by_cases hbc : b = 0 ∨ c = 0
  · have hzero : b * c = 0 := by rcases hbc with h | h <;> simp [h]
    rw [hzero, Real.sqrt_zero, add_zero] at hrho
    exact ⟨1, 1, zero_lt_one, zero_lt_one, by nlinarith, by nlinarith⟩
  · push Not at hbc
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbc.1)
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hbc.2)
    have hvb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
    have hvc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
    refine ⟨Real.sqrt b, Real.sqrt c, hvb, hvc, ?_, ?_⟩
    · have h1 : a * Real.sqrt b + b * Real.sqrt c =
          Real.sqrt b * (a + Real.sqrt (b * c)) := by
        rw [Real.sqrt_mul hb]
        calc a * Real.sqrt b + b * Real.sqrt c
            = Real.sqrt b * a + (Real.sqrt b * Real.sqrt b) * Real.sqrt c := by
              rw [Real.mul_self_sqrt hb]; ring
          _ = Real.sqrt b * (a + Real.sqrt b * Real.sqrt c) := by ring
      rw [h1]
      exact lt_mul_of_one_lt_right hvb hrho
    · have h2 : c * Real.sqrt b + a * Real.sqrt c =
          Real.sqrt c * (a + Real.sqrt (b * c)) := by
        rw [Real.sqrt_mul hb]
        calc c * Real.sqrt b + a * Real.sqrt c
            = (Real.sqrt c * Real.sqrt c) * Real.sqrt b + Real.sqrt c * a := by
              rw [Real.mul_self_sqrt hc]; ring
          _ = Real.sqrt c * (a + Real.sqrt b * Real.sqrt c) := by ring
      rw [h2]
      exact lt_mul_of_one_lt_right hvc hrho

/-- Supercritical emergence: when `1 < branchingSpectralRadius u`, a giant weak component
emerges (`0 < giantWeakFraction u`). -/
theorem giantWeakFraction_pos_of_one_lt_branchingSpectralRadius {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hrho : 1 < branchingSpectralRadius u) : 0 < giantWeakFraction u := by
  have ⟨hb_nn, hc_nn, hspec⟩ := branchingSpectralRadius_eq_add_sqrt h2 hbal hpos
  rw [hspec] at hrho
  rcases exists_pos_perron_eigenvector hb_nn hc_nn hrho with ⟨v₁, v₂, hv₁, hv₂, hge₁, hge₂⟩
  have ⟨h₁₀, h₀₁, _⟩ := isEdgeBalanced_iff.mp hbal
  have hpos_in : 0 < moment u 1 0 := by simpa [meanDegree_def] using hpos
  have hpos_out : 0 < moment u 0 1 := by simpa [hbal.moment_zero_one_eq] using hpos
  have ho_m10 := excessOutDegreePMF_moment_one_zero h2 h₀₁ hpos_out
  have ho_m01 := excessOutDegreePMF_moment_zero_one h2 h₀₁ hpos_out
  have hi_m10 := excessInDegreePMF_moment_one_zero h2 h₁₀ hpos_in
  have hi_m01 := excessInDegreePMF_moment_zero_one h2 h₁₀ hpos_in
  let T : ℝ := min (1 / v₁) (1 / v₂)
  have hT_pos : 0 < T := lt_min (div_pos one_pos hv₁) (div_pos one_pos hv₂)
  let x : ℝ → ℝ := fun t ↦ 1 - t * v₁
  let y : ℝ → ℝ := fun t ↦ 1 - t * v₂
  have hx_tend : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))).mul_const v₁)
    simpa [x] using h
  have hy_tend : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))).mul_const v₂)
    simpa [y] using h
  have hx_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with t ht
    have htv : t * v₁ < 1 := (lt_div_iff₀ hv₁).mp (ht.2.trans_le (min_le_left _ _))
    exact ⟨by linarith, by linarith [mul_pos ht.1 hv₁]⟩
  have hy_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with t ht
    have htv : t * v₂ < 1 := (lt_div_iff₀ hv₂).mp (ht.2.trans_le (min_le_right _ _))
    exact ⟨by linarith, by linarith [mul_pos ht.1 hv₂]⟩
  have hlim_out : Tendsto (fun t ↦ v₁ * bivariatePGFSlopeFst (excessOutDegreePMF u h₀₁ hpos_out)
      (x t) + v₂ * bivariatePGFSlopeSnd (excessOutDegreePMF u h₀₁ hpos_out) (x t) (y t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (moment u 1 1 / meanDegree u * v₁ +
        (moment u 0 2 - meanDegree u) / meanDegree u * v₂)) := by
    have hs1 := tendsto_bivariatePGFSlopeFst ho_m10.1 hx_tend hx_mem
    have hs2 := tendsto_bivariatePGFSlopeSnd ho_m01.1 hx_tend hy_tend hx_mem hy_mem
    rw [ho_m10.2, hbal.moment_zero_one_eq] at hs1
    rw [ho_m01.2, hbal.moment_zero_one_eq] at hs2
    simpa [mul_comm] using (tendsto_const_nhds.mul hs1).add (tendsto_const_nhds.mul hs2)
  have hlim_in : Tendsto (fun t ↦ v₁ * bivariatePGFSlopeFst (excessInDegreePMF u h₁₀ hpos_in)
      (x t) + v₂ * bivariatePGFSlopeSnd (excessInDegreePMF u h₁₀ hpos_in) (x t) (y t))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((moment u 2 0 - meanDegree u) / meanDegree u * v₁ +
        moment u 1 1 / meanDegree u * v₂)) := by
    have hs1 := tendsto_bivariatePGFSlopeFst hi_m10.1 hx_tend hx_mem
    have hs2 := tendsto_bivariatePGFSlopeSnd hi_m01.1 hx_tend hy_tend hx_mem hy_mem
    rw [hi_m10.2, ← meanDegree_def] at hs1
    rw [hi_m01.2, ← meanDegree_def] at hs2
    simpa [mul_comm] using (tendsto_const_nhds.mul hs1).add (tendsto_const_nhds.mul hs2)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 T ∧ x t ∈ Set.Icc (0 : ℝ) 1 ∧
      y t ∈ Set.Icc (0 : ℝ) 1 ∧
      v₁ < v₁ * bivariatePGFSlopeFst (excessOutDegreePMF u h₀₁ hpos_out) (x t) +
        v₂ * bivariatePGFSlopeSnd (excessOutDegreePMF u h₀₁ hpos_out) (x t) (y t) ∧
      v₂ < v₁ * bivariatePGFSlopeFst (excessInDegreePMF u h₁₀ hpos_in) (x t) +
        v₂ * bivariatePGFSlopeSnd (excessInDegreePMF u h₁₀ hpos_in) (x t) (y t) := by
    filter_upwards [Ioo_mem_nhdsGT hT_pos, hx_mem, hy_mem,
      hlim_out.eventually (lt_mem_nhds hge₁), hlim_in.eventually (lt_mem_nhds hge₂)]
      with t ht hxt hyt h1 h2
    exact ⟨ht, hxt, hyt, h1, h2⟩
  rcases hev.exists with ⟨t, ht, hxt, hyt, hgt₁, hgt₂⟩
  have hpre_out : 1 * outBiasedPGF u (x t) (y t) ≤ x t := by
    rw [one_mul, outBiasedPGF_eq_bivariatePGF_excess h₀₁ hpos_out]
    have h1 := one_sub_bivariatePGF_eq ho_m10.1 ho_m01.1 hxt hyt
    have hmul := mul_le_mul_of_nonneg_left hgt₁.le ht.1.le
    dsimp only [x, y] at h1 ⊢
    nlinarith
  have hpre_in : 1 * inBiasedPGF u (x t) (y t) ≤ y t := by
    rw [one_mul, inBiasedPGF_eq_bivariatePGF_excess h₁₀ hpos_in]
    have h1 := one_sub_bivariatePGF_eq hi_m10.1 hi_m01.1 hxt hyt
    have hmul := mul_le_mul_of_nonneg_left hgt₂.le ht.1.le
    dsimp only [x, y] at h1 ⊢
    nlinarith
  have hle := weakOutPGF_le_of_preFixedPoint hbal hpos ⟨zero_le_one, le_rfl⟩ hxt hyt
    hpre_out hpre_in
  have hxlt : x t < 1 := by dsimp only [x]; linarith [mul_pos ht.1 hv₁]
  exact (giantWeakFraction_pos_iff_lt_one hbal hpos).mpr (Or.inl (hle.trans_lt hxlt))

/-! ### Comparison with `weakCriterionParam` and `inOutCriterionParam` -/

/-- Exact quadratic factorization of `weakCriterionParam u`. -/
theorem weakCriterionParam_eq (u : PMF (ℕ × ℕ)) :
    weakCriterionParam u = (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) -
      (moment u 1 1 - meanDegree u) ^ 2 := by
  rw [weakCriterionParam_def]
  ring

/-- When `μ_{1,1} ≤ μ`, the subcritical condition `branchingSpectralRadius u < 1` is equivalent
to `weakCriterionParam u < 0`. -/
theorem branchingSpectralRadius_lt_one_iff_weakCriterionParam_neg {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (h11 : moment u 1 1 ≤ meanDegree u) :
    branchingSpectralRadius u < 1 ↔ weakCriterionParam u < 0 := by
  refine ⟨fun hrho ↦ (weakCriterionParam_neg_of_branchingSpectralRadius_lt_one h2 hbal hpos hrho).2,
    ?_⟩
  intro hA
  have h02 : 0 ≤ moment u 0 2 - meanDegree u := by
    rw [← hbal.moment_zero_one_eq]; exact sub_nonneg.mpr (moment_zero_one_le_zero_two h2.zero_two)
  have h20 : 0 ≤ moment u 2 0 - meanDegree u := by
    rw [meanDegree_def]; exact sub_nonneg.mpr (moment_one_zero_le_two_zero h2.two_zero)
  have hprod_nn : 0 ≤ (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) :=
    mul_nonneg h02 h20
  rw [weakCriterionParam_eq, sub_lt_zero] at hA
  have hlt11 : moment u 1 1 < meanDegree u := lt_of_le_of_ne h11 fun heq ↦ by
    rw [heq, sub_self, sq] at hA; linarith
  have hsq : (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) <
      (meanDegree u - moment u 1 1) ^ 2 := by linarith
  have hsqrt := (Real.sqrt_lt' (sub_pos.mpr hlt11)).mpr hsq
  rw [branchingSpectralRadius_def, div_lt_one hpos]
  linarith

/-- When `μ_{1,1} ≤ μ`, the supercritical condition `1 < branchingSpectralRadius u` is
equivalent to `0 < weakCriterionParam u` (`eq:criterion` under `μ_{1,1} ≤ μ`). -/
theorem branchingSpectralRadius_gt_one_iff_weakCriterionParam_pos {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (h11 : moment u 1 1 ≤ meanDegree u) :
    1 < branchingSpectralRadius u ↔ 0 < weakCriterionParam u := by
  have h02 : 0 ≤ moment u 0 2 - meanDegree u := by
    rw [← hbal.moment_zero_one_eq]; exact sub_nonneg.mpr (moment_zero_one_le_zero_two h2.zero_two)
  have h20 : 0 ≤ moment u 2 0 - meanDegree u := by
    rw [meanDegree_def]; exact sub_nonneg.mpr (moment_one_zero_le_two_zero h2.two_zero)
  have hprod : 0 ≤ (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) :=
    mul_nonneg h02 h20
  have hsq_rad :
      Real.sqrt ((moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u)) ^ 2 =
        (moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u) :=
    Real.sq_sqrt hprod
  rw [branchingSpectralRadius_def, one_lt_div hpos, ← sub_lt_iff_lt_add',
    weakCriterionParam_eq, sub_pos]
  conv_rhs =>
    rw [← hsq_rad,
      show (moment u 1 1 - meanDegree u) ^ 2 = (meanDegree u - moment u 1 1) ^ 2 by ring,
      sq_lt_sq, abs_of_nonneg (sub_nonneg.mpr h11), abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Under `μ_{1,1} ≤ μ`, `weakCriterionParam u < 0` implies `giantWeakFraction u = 0`. -/
theorem giantWeakFraction_eq_zero_of_weakCriterionParam_neg {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (h11 : moment u 1 1 ≤ meanDegree u) (hA : weakCriterionParam u < 0) :
    giantWeakFraction u = 0 :=
  giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one h2 hbal hpos
    ((branchingSpectralRadius_lt_one_iff_weakCriterionParam_neg h2 hbal hpos h11).mpr hA)

/-- Under `μ_{1,1} ≤ μ`, `0 < weakCriterionParam u` implies `0 < giantWeakFraction u`. -/
theorem giantWeakFraction_pos_of_weakCriterionParam_pos {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (h11 : moment u 1 1 ≤ meanDegree u) (hA : 0 < weakCriterionParam u) :
    0 < giantWeakFraction u :=
  giantWeakFraction_pos_of_one_lt_branchingSpectralRadius h2 hbal hpos
    ((branchingSpectralRadius_gt_one_iff_weakCriterionParam_pos h2 hbal hpos h11).mpr hA)

/-- Existence of a giant in/out-component (`0 < inOutCriterionParam u`) implies
`1 < branchingSpectralRadius u` unconditionally (repairing `GWC.tex:224`). -/
theorem branchingSpectralRadius_gt_one_of_inOutCriterionParam_pos {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hin : 0 < inOutCriterionParam u) :
    1 < branchingSpectralRadius u := by
  have h02 : 0 ≤ moment u 0 2 - meanDegree u := by
    rw [← hbal.moment_zero_one_eq]; exact sub_nonneg.mpr (moment_zero_one_le_zero_two h2.zero_two)
  have h20 : 0 ≤ moment u 2 0 - meanDegree u := by
    rw [meanDegree_def]; exact sub_nonneg.mpr (moment_one_zero_le_two_zero h2.two_zero)
  have hsqrt_nn :
      0 ≤ Real.sqrt ((moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u)) := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_le_sqrt (mul_nonneg h02 h20)
  rw [inOutCriterionParam_def, sub_pos] at hin
  rw [branchingSpectralRadius_def, one_lt_div hpos]
  linarith

/-- Existence of a giant in/out-component (`0 < inOutCriterionParam u`) is sufficient for a
giant weak component to exist (`0 < giantWeakFraction u`, repairing `GWC.tex:224`). -/
theorem giantWeakFraction_pos_of_inOutCriterionParam_pos {u : PMF (ℕ × ℕ)}
    (h2 : HasSecondMoments u) (hbal : IsEdgeBalanced u) (hpos : 0 < meanDegree u)
    (hin : 0 < inOutCriterionParam u) : 0 < giantWeakFraction u :=
  giantWeakFraction_pos_of_one_lt_branchingSpectralRadius h2 hbal hpos
    (branchingSpectralRadius_gt_one_of_inOutCriterionParam_pos h2 hbal hpos hin)

/-! ### Induced Undirected Distribution and Table I Comparisons -/

private def sigmaFinEquivProd : ((l : ℕ) × Fin (l + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv s := by
    rcases s with ⟨l, ⟨j, hj⟩⟩
    have h1 : j + (l - j) = l := by omega
    have h2 : j + (l - j) + 1 = l + 1 := by omega
    exact Sigma.ext h1 ((Fin.heq_ext_iff h2).mpr rfl)
  right_inv p := Prod.ext rfl (Nat.add_sub_cancel_left _ _)

private lemma tsum_undirectedDegreePMF_moment {u : PMF (ℕ × ℕ)} {i : ℕ}
    (hf : Summable fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ i * (u p).toReal) :
    UnivariateHasMoment (undirectedDegreePMF u) i ∧
      univariateMoment (undirectedDegreePMF u) i =
        ∑' p : ℕ × ℕ, ((p.1 + p.2 : ℕ) : ℝ) ^ i * (u p).toReal := by
  let f : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ i * (u p).toReal
  have hfσ : Summable (f ∘ sigmaFinEquivProd) := sigmaFinEquivProd.summable_iff.mpr hf
  have hdeg : ∀ l : ℕ, (undirectedDegreePMF u l).toReal =
      ∑ j : Fin (l + 1), (u (j.1, l - j.1)).toReal := by
    intro l
    have h1 : undirectedDegreePMF u l = ∑ j : Fin (l + 1), u (j.1, l - j.1) := by
      rw [undirectedDegreePMF_def, PMF.map_apply]
      rw [tsum_eq_sum (s := Finset.antidiagonal l) fun p hp ↦ by
        rw [Finset.mem_antidiagonal] at hp
        have hne : ¬ l = p.1 + p.2 := Ne.symm hp
        simp [hne]]
      trans ∑ p ∈ Finset.antidiagonal l, u p
      · exact Finset.sum_congr rfl fun p hp ↦ by
          rw [Finset.mem_antidiagonal] at hp
          simp [hp.symm]
      · refine (Finset.sum_bij (fun (j : Fin (l + 1)) _ ↦ (j.1, l - j.1))
          (fun j _ ↦ Finset.mem_antidiagonal.mpr (by have := j.2; omega))
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg Prod.fst h))
          (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
        rw [Finset.mem_antidiagonal] at hp
        exact ⟨⟨p.1, by omega⟩, Finset.mem_univ _, Prod.ext rfl (by dsimp; omega)⟩
    rw [h1, ENNReal.toReal_sum fun j _ ↦ u.apply_ne_top _]
  have hfiber_eq : ∀ l : ℕ, (∑' j : Fin (l + 1), (f ∘ sigmaFinEquivProd) ⟨l, j⟩) =
      (l : ℝ) ^ i * (undirectedDegreePMF u l).toReal := by
    intro l
    rw [tsum_fintype]
    have hcongr : (∑ j : Fin (l + 1), (f ∘ sigmaFinEquivProd) ⟨l, j⟩) =
        ∑ j : Fin (l + 1), (l : ℝ) ^ i * (u (j.1, l - j.1)).toReal := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 + (l - j.1) = l := by have := j.2; omega
      have hval : sigmaFinEquivProd ⟨l, j⟩ = (j.1, l - j.1) := rfl
      dsimp only [Function.comp_apply, f]
      rw [hval, hj]
    rw [hcongr, ← Finset.mul_sum, hdeg l]
  have hsum_deg : Summable fun l : ℕ ↦ (l : ℝ) ^ i * (undirectedDegreePMF u l).toReal :=
    hfσ.sigma.congr hfiber_eq
  refine ⟨univariateHasMoment_iff.mpr hsum_deg, ?_⟩
  rw [univariateMoment_apply]
  calc (∑' l : ℕ, (l : ℝ) ^ i * (undirectedDegreePMF u l).toReal)
      = ∑' l : ℕ, ∑' j : Fin (l + 1), (f ∘ sigmaFinEquivProd) ⟨l, j⟩ :=
        tsum_congr fun l ↦ (hfiber_eq l).symm
    _ = ∑' s : (l : ℕ) × Fin (l + 1), (f ∘ sigmaFinEquivProd) s := hfσ.tsum_sigma.symm
    _ = ∑' p : ℕ × ℕ, f p := sigmaFinEquivProd.tsum_eq f

/-- First two moments and Molloy-Reed parameter of `undirectedDegreePMF u` expressed in terms
of the bivariate moments of `u` (generalizing `GWC.tex:228`). -/
theorem molloyReedParam_undirectedDegreePMF {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u) :
    UnivariateHasMoment (undirectedDegreePMF u) 1 ∧
      UnivariateHasMoment (undirectedDegreePMF u) 2 ∧
      molloyReedParam (undirectedDegreePMF u) =
        2 * moment u 1 1 + moment u 0 2 + moment u 2 0 -
          2 * (moment u 1 0 + moment u 0 1) := by
  have h10 : Summable fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (u p).toReal := by
    simpa only [hasMoment_iff, pow_one, pow_zero, mul_one] using h2.one_zero
  have h01 : Summable fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (u p).toReal := by
    simpa only [hasMoment_iff, pow_zero, pow_one, one_mul] using h2.zero_one
  have h20 : Summable fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (u p).toReal := by
    simpa only [hasMoment_iff, pow_zero, mul_one] using h2.two_zero
  have h02 : Summable fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ 2 * (u p).toReal := by
    simpa only [hasMoment_iff, pow_zero, one_mul] using h2.zero_two
  have h11 : Summable fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) * (u p).toReal := by
    simpa only [hasMoment_iff, pow_one] using h2.one_one
  have hs1 : Summable fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ 1 * (u p).toReal :=
    (h10.add h01).congr fun p ↦ by push_cast; ring
  have hs2 : Summable fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ 2 * (u p).toReal :=
    ((h20.add (h11.const_smul (2 : ℝ))).add h02).congr fun p ↦ by
      simp only [smul_eq_mul]; push_cast; ring
  have hm1 := tsum_undirectedDegreePMF_moment hs1
  have hm2 := tsum_undirectedDegreePMF_moment hs2
  have heq1 : univariateMoment (undirectedDegreePMF u) 1 = moment u 1 0 + moment u 0 1 := by
    rw [hm1.2, moment_apply, moment_apply]
    have h10' : (∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (u p).toReal) =
        ∑' p : ℕ × ℕ, (p.1 : ℝ) * (u p).toReal := tsum_congr fun p ↦ by simp
    have h01' : (∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (u p).toReal) =
        ∑' p : ℕ × ℕ, (p.2 : ℝ) * (u p).toReal := tsum_congr fun p ↦ by simp
    rw [h10', h01', ← h10.tsum_add h01]
    exact tsum_congr fun p ↦ by push_cast; ring
  have heq2 : univariateMoment (undirectedDegreePMF u) 2 =
      moment u 2 0 + 2 * moment u 1 1 + moment u 0 2 := by
    rw [hm2.2, moment_apply, moment_apply, moment_apply]
    have h20' : (∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 0 * (u p).toReal) =
        ∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 2 * (u p).toReal := tsum_congr fun p ↦ by simp
    have h11' : (∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 1 * (u p).toReal) =
        ∑' p : ℕ × ℕ, (p.1 : ℝ) * (p.2 : ℝ) * (u p).toReal := tsum_congr fun p ↦ by simp
    have h02' : (∑' p : ℕ × ℕ, (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 2 * (u p).toReal) =
        ∑' p : ℕ × ℕ, (p.2 : ℝ) ^ 2 * (u p).toReal := tsum_congr fun p ↦ by simp
    rw [h20', h11', h02', ← tsum_mul_left, ← h20.tsum_add (h11.mul_left 2),
      ← (h20.add (h11.mul_left 2)).tsum_add h02]
    exact tsum_congr fun p ↦ by push_cast; ring
  refine ⟨hm1.1, hm2.1, ?_⟩
  rw [molloyReedParam_def, heq1, heq2]
  ring

/-- Induced undirected Molloy-Reed parameter for an edge-balanced distribution (`GWC.tex:228`). -/
theorem molloyReedParam_undirectedDegreePMF_balanced {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (hbal : IsEdgeBalanced u) :
    molloyReedParam (undirectedDegreePMF u) =
      2 * moment u 1 1 + moment u 0 2 + moment u 2 0 - 4 * meanDegree u := by
  rw [(molloyReedParam_undirectedDegreePMF h2).2.2, hbal.moment_zero_one_eq, ← meanDegree_def]
  ring

/-- Regular Bethe-lattice threshold (`GWC.tex:216`): `d = PMF.pure k` has positive Molloy-Reed
parameter iff `3 ≤ k`. -/
theorem molloyReedParam_pure_pos_iff (k : ℕ) :
    0 < molloyReedParam (PMF.pure k) ↔ 3 ≤ k := by
  have hmom : ∀ i : ℕ, univariateMoment (PMF.pure k) i = (k : ℝ) ^ i := fun i ↦ by
    rw [univariateMoment_apply, tsum_eq_single k fun l hl ↦ by simp [PMF.pure_apply, hl]]
    simp [PMF.pure_apply]
  rw [molloyReedParam_def, hmom 2, hmom 1]
  constructor
  · intro hk
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      (push_cast at hk; norm_num at hk)
  · intro hk
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [pow_one]
    nlinarith

/-- On `fig1DirectedPMF`, the induced undirected Molloy-Reed parameter is `-2 / 3`
(`μ₁ = 4 / 3, μ₂ = 2`), while `weakCriterionParam fig1DirectedPMF = -4 / 9 < 0` and
`branchingSpectralRadius = 0 < 1`. -/
theorem molloyReedParam_undirectedDegreePMF_fig1DirectedPMF :
    molloyReedParam (undirectedDegreePMF fig1DirectedPMF) = -2 / 3 := by
  rw [molloyReedParam_undirectedDegreePMF_balanced hasSecondMoments_fig1DirectedPMF
      isEdgeBalanced_fig1DirectedPMF,
    meanDegree_fig1DirectedPMF, moment_fig1DirectedPMF_one_one,
    moment_fig1DirectedPMF_zero_two, moment_fig1DirectedPMF_two_zero]
  norm_num

/-! ### Section II Compiled-Source Discrepancy Disproofs -/

/-- Erratum II.1a (`GWC.tex:189-191`): the printed `U`-partial expression for `A` equals
`weakCriterionParam u + (meanDegree u) ^ 2` rather than `weakCriterionParam u`. -/
theorem printedUFormula_eq_weakCriterionParam_add_sq {u : PMF (ℕ × ℕ)}
    (hbal : IsEdgeBalanced u) :
    2 * meanDegree u * moment u 1 1 - (moment u 1 1) ^ 2 +
        (moment u 2 0 - moment u 1 0) * (moment u 0 2 - moment u 0 1) =
      weakCriterionParam u + (meanDegree u) ^ 2 := by
  rw [weakCriterionParam_def, hbal.moment_zero_one_eq, ← meanDegree_def]
  ring

/-- Concrete Erratum II.1a disproof on `fig1DirectedPMF`: actual partial derivatives of `U(z, w)`
at `(1, 1)` give `0` for the printed `U`-partial formula, whereas `weakCriterionParam = -4 / 9`. -/
theorem erratum_II_1a_fig1DirectedPMF :
    HasDerivAt (fun w ↦ deriv (fun z ↦ bivariatePGF fig1DirectedPMF z w) 1) 0 1 ∧
      HasDerivAt (fun z ↦ deriv (fun z' ↦ bivariatePGF fig1DirectedPMF z' 1) z) 0 1 ∧
      HasDerivAt (fun w ↦ deriv (fun w' ↦ bivariatePGF fig1DirectedPMF 1 w') w) (2 / 3) 1 ∧
      (2 * meanDegree fig1DirectedPMF * (0 : ℝ) - (0 : ℝ) ^ 2 + (0 : ℝ) * (2 / 3 : ℝ) ≠
        weakCriterionParam fig1DirectedPMF) := by
  have hz_deriv : ∀ w : ℝ, deriv (fun z ↦ bivariatePGF fig1DirectedPMF z w) 1 = 2 / 3 := by
    intro w
    have hfun : (fun z ↦ bivariatePGF fig1DirectedPMF z w) = fun z ↦ 2 / 3 * z + 1 / 3 * w ^ 2 :=
      funext fun z ↦ bivariatePGF_fig1DirectedPMF z w
    rw [hfun]
    exact (((hasDerivAt_id (1 : ℝ)).const_mul (2 / 3)).add_const (1 / 3 * w ^ 2)).congr_deriv
      (by ring) |>.deriv
  have hzz : HasDerivAt (fun z ↦ deriv (fun z' ↦ bivariatePGF fig1DirectedPMF z' 1) z) 0 1 := by
    have hfun : (fun z ↦ deriv (fun z' ↦ bivariatePGF fig1DirectedPMF z' 1) z) =
        fun _ ↦ 2 / 3 := funext fun z ↦ by
      have h : (fun z' ↦ bivariatePGF fig1DirectedPMF z' 1) = fun z' ↦ 2 / 3 * z' + 1 / 3 :=
        funext fun z' ↦ by rw [bivariatePGF_fig1DirectedPMF]; ring
      rw [h]
      exact (((hasDerivAt_id z).const_mul (2 / 3)).add_const (1 / 3)).congr_deriv
        (by ring) |>.deriv
    rw [hfun]
    exact hasDerivAt_const 1 (2 / 3)
  have hww :
      HasDerivAt (fun w ↦ deriv (fun w' ↦ bivariatePGF fig1DirectedPMF 1 w') w) (2 / 3) 1 := by
    have hfun : (fun w ↦ deriv (fun w' ↦ bivariatePGF fig1DirectedPMF 1 w') w) =
        fun w ↦ 2 / 3 * w := funext fun w ↦ by
      have h : (fun w' ↦ bivariatePGF fig1DirectedPMF 1 w') = fun w' ↦ 2 / 3 + 1 / 3 * w' ^ 2 :=
        funext fun w' ↦ by rw [bivariatePGF_fig1DirectedPMF]; ring
      rw [h]
      exact (((hasDerivAt_pow 2 w).const_mul (1 / 3)).const_add (2 / 3)).congr_deriv
        (by ring) |>.deriv
    rw [hfun]
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 / 3 : ℝ)
  refine ⟨by simpa only [hz_deriv] using hasDerivAt_const (1 : ℝ) (2 / 3 : ℝ), hzz, hww, ?_⟩
  rw [meanDegree_fig1DirectedPMF, weakCriterionParam_fig1DirectedPMF]
  norm_num

/-- Erratum II.1b (`GWC.tex:180-186`, `eq:new`): on `fig1DirectedPMF`, `W'_out(1^-) = 2` while the
printed `+A` formula gives `N₁ / A = -2 ≠ 2`. -/
theorem erratum_II_1b_weakOutPGF :
    HasDerivWithinAt (weakOutPGF fig1DirectedPMF)
        (weakNumeratorOut fig1DirectedPMF / (-weakCriterionParam fig1DirectedPMF))
        (Set.Iic 1) 1 ∧
      ¬ HasDerivWithinAt (weakOutPGF fig1DirectedPMF)
        (weakNumeratorOut fig1DirectedPMF / weakCriterionParam fig1DirectedPMF)
        (Set.Iic 1) 1 := by
  have h := hasDerivWithinAt_weakOutPGF_one hasSecondMoments_fig1DirectedPMF
    isEdgeBalanced_fig1DirectedPMF (by rw [meanDegree_fig1DirectedPMF]; norm_num)
    (by rw [branchingSpectralRadius_fig1DirectedPMF]; norm_num)
  refine ⟨h, fun hbad ↦ ?_⟩
  have heq := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq h hbad
  rw [weakNumeratorOut_fig1DirectedPMF, weakCriterionParam_fig1DirectedPMF] at heq
  norm_num at heq

/-- Erratum II.1b (`GWC.tex:180-186`, `eq:new`): on `fig1DirectedPMF`, `W'_in(1^-) = 1` while the
printed `+A` formula gives `N₂ / A = -1 ≠ 1`. -/
theorem erratum_II_1b_weakInPGF :
    HasDerivWithinAt (weakInPGF fig1DirectedPMF)
        (weakNumeratorIn fig1DirectedPMF / (-weakCriterionParam fig1DirectedPMF))
        (Set.Iic 1) 1 ∧
      ¬ HasDerivWithinAt (weakInPGF fig1DirectedPMF)
        (weakNumeratorIn fig1DirectedPMF / weakCriterionParam fig1DirectedPMF)
        (Set.Iic 1) 1 := by
  have h := hasDerivWithinAt_weakInPGF_one hasSecondMoments_fig1DirectedPMF
    isEdgeBalanced_fig1DirectedPMF (by rw [meanDegree_fig1DirectedPMF]; norm_num)
    (by rw [branchingSpectralRadius_fig1DirectedPMF]; norm_num)
  refine ⟨h, fun hbad ↦ ?_⟩
  have heq := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq h hbad
  rw [weakNumeratorIn_fig1DirectedPMF, weakCriterionParam_fig1DirectedPMF] at heq
  norm_num at heq

/-- Erratum II.1b (`GWC.tex:180-186`, `eq:new`): on `fig1DirectedPMF`, `W'(1^-) = 3` while the
printed `+A` formula gives `1 + μ (N₁ + N₂) / A = -1 ≠ 3`. -/
theorem erratum_II_1b_weakPGF :
    HasDerivWithinAt (weakPGF fig1DirectedPMF)
        (1 + meanDegree fig1DirectedPMF *
          (weakNumeratorOut fig1DirectedPMF + weakNumeratorIn fig1DirectedPMF) /
          (-weakCriterionParam fig1DirectedPMF)) (Set.Iic 1) 1 ∧
      ¬ HasDerivWithinAt (weakPGF fig1DirectedPMF)
        (1 + meanDegree fig1DirectedPMF *
          (weakNumeratorOut fig1DirectedPMF + weakNumeratorIn fig1DirectedPMF) /
          weakCriterionParam fig1DirectedPMF) (Set.Iic 1) 1 := by
  have h := hasDerivWithinAt_weakPGF_one hasSecondMoments_fig1DirectedPMF
    isEdgeBalanced_fig1DirectedPMF (by rw [meanDegree_fig1DirectedPMF]; norm_num)
    (by rw [branchingSpectralRadius_fig1DirectedPMF]; norm_num)
  refine ⟨h, fun hbad ↦ ?_⟩
  have heq := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq h hbad
  rw [meanDegree_fig1DirectedPMF, weakNumeratorOut_fig1DirectedPMF,
    weakNumeratorIn_fig1DirectedPMF, weakCriterionParam_fig1DirectedPMF] at heq
  norm_num at heq

/-- Non-degenerate edge-balanced distribution `u(2, 2) = 1 / 2`, `u(0, 0) = 1 / 2` for
Erratum II.2 (`GWC.tex:205-209, 224`). -/
noncomputable def erratum2PMF : PMF (ℕ × ℕ) :=
  twoPointPMF (2, 2) (0, 0) (by decide) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

theorem erratum2PMF_properties :
    HasSecondMoments erratum2PMF ∧ IsEdgeBalanced erratum2PMF ∧ meanDegree erratum2PMF = 1 ∧
      inOutCriterionParam erratum2PMF = 1 ∧ branchingSpectralRadius erratum2PMF = 3 ∧
      weakCriterionParam erratum2PMF = 0 ∧ giantWeakFraction erratum2PMF = 1 / 2 := by
  have h2 : HasSecondMoments erratum2PMF :=
    hasSecondMoments_of_finite_support (twoPointPMF_support_finite _ _ _ _ _ _ _ _)
  have hm : ∀ i j, moment erratum2PMF i j =
      ((2 : ℝ) ^ i * (2 : ℝ) ^ j * (1 / 2) + (0 : ℝ) ^ i * (0 : ℝ) ^ j * (1 / 2)) :=
    fun i j ↦ by rw [erratum2PMF, moment_twoPointPMF]; norm_num
  have h10 : moment erratum2PMF 1 0 = 1 := by rw [hm]; norm_num
  have h01 : moment erratum2PMF 0 1 = 1 := by rw [hm]; norm_num
  have h20 : moment erratum2PMF 2 0 = 2 := by rw [hm]; norm_num
  have h02 : moment erratum2PMF 0 2 = 2 := by rw [hm]; norm_num
  have h11 : moment erratum2PMF 1 1 = 2 := by rw [hm]; norm_num
  have hbal : IsEdgeBalanced erratum2PMF :=
    isEdgeBalanced_iff.mpr ⟨h2.one_zero, h2.zero_one, h10.trans h01.symm⟩
  have hμ : meanDegree erratum2PMF = 1 := by rw [meanDegree_def, h10]
  have hout0 : outBiasedPGF erratum2PMF 0 0 = 0 := by
    rw [outBiasedPGF_apply]
    have ht0 : ∀ p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ) *
        probMass erratum2PMF p.1 (p.2 + 1) * (0 : ℝ) ^ p.1 * (0 : ℝ) ^ p.2 = 0 := fun p ↦ by
      by_cases hp : (p.1, p.2 + 1) = (2, 2)
      · have hp1 : p.1 = 2 := by simpa using congrArg Prod.fst hp
        have hp2 : p.2 = 1 := by
          have := congrArg Prod.snd hp; dsimp only at this; omega
        rw [hp1, hp2]; norm_num
      · have hp0 : (p.1, p.2 + 1) ≠ (0, 0) := by simp
        rw [erratum2PMF, probMass_twoPointPMF]
        simp only [hp, hp0, ↓reduceIte, mul_zero, zero_mul]
    rw [tsum_congr ht0, tsum_zero, mul_zero]
  have hin0 : inBiasedPGF erratum2PMF 0 0 = 0 := by
    rw [inBiasedPGF_apply]
    have ht0 : ∀ p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) *
        probMass erratum2PMF (p.1 + 1) p.2 * (0 : ℝ) ^ p.1 * (0 : ℝ) ^ p.2 = 0 := fun p ↦ by
      by_cases hp : (p.1 + 1, p.2) = (2, 2)
      · have hp1 : p.1 = 1 := by
          have := congrArg Prod.fst hp; dsimp only at this; omega
        have hp2 : p.2 = 2 := by simpa using congrArg Prod.snd hp
        rw [hp1, hp2]; norm_num
      · have hp0 : (p.1 + 1, p.2) ≠ (0, 0) := by simp
        rw [erratum2PMF, probMass_twoPointPMF]
        simp only [hp, hp0, ↓reduceIte, mul_zero, zero_mul]
    rw [tsum_congr ht0, tsum_zero, mul_zero]
  have hdepth : ∀ d : ℕ,
      weakOutPGFDepth erratum2PMF d 1 = 0 ∧ weakInPGFDepth erratum2PMF d 1 = 0 := fun d ↦ by
    induction d with
    | zero => simp [weakOutPGFDepth_zero, weakInPGFDepth_zero]
    | succ d ih =>
      rw [weakOutPGFDepth_succ, weakInPGFDepth_succ, ih.1, ih.2, hout0, hin0, mul_zero]
      exact ⟨rfl, rfl⟩
  have hwout : weakOutPGF erratum2PMF 1 = 0 := by
    have h0 : (fun d : ℕ ↦ weakOutPGFDepth erratum2PMF d 1) = fun _ ↦ 0 :=
      funext fun d ↦ (hdepth d).1
    rw [weakOutPGF_apply, h0, ciSup_const]
  have hwin : weakInPGF erratum2PMF 1 = 0 := by
    have h0 : (fun d : ℕ ↦ weakInPGFDepth erratum2PMF d 1) = fun _ ↦ 0 :=
      funext fun d ↦ (hdepth d).2
    rw [weakInPGF_apply, h0, ciSup_const]
  refine ⟨h2, hbal, hμ, ?_, ?_, ?_, ?_⟩
  · rw [inOutCriterionParam_def, h11, hμ]; norm_num
  · rw [branchingSpectralRadius_def, hμ, h11, h02, h20]; norm_num
  · rw [weakCriterionParam_def, hμ, h11, h02, h20]; norm_num
  · rw [giantWeakFraction_def, weakPGF_apply, one_mul, hwout, hwin, erratum2PMF,
      bivariatePGF_twoPointPMF]
    norm_num

/-- Erratum II.2 (`GWC.tex:205-209`, `eq:criterion`):
`0 < giantWeakFraction u ↔ 0 < weakCriterionParam u` fails without an extra hypothesis such as
`μ_{1,1} ≤ μ`, as witnessed by `erratum2PMF`. -/
theorem erratum_II_2_refutes_iff_weakCriterionParam :
    ¬ (∀ u : PMF (ℕ × ℕ), HasSecondMoments u → IsEdgeBalanced u → 0 < meanDegree u →
      (0 < giantWeakFraction u ↔ 0 < weakCriterionParam u)) := by
  intro h
  have ⟨h2, hbal, hμ, _, _, hA, hG⟩ := erratum2PMF_properties
  have heq := (h erratum2PMF h2 hbal (by rw [hμ]; exact zero_lt_one)).mp (by rw [hG]; norm_num)
  linarith

/-- Erratum II.2 (`GWC.tex:224`): `0 < inOutCriterionParam u` does not imply
`0 < weakCriterionParam u`, as witnessed by `erratum2PMF`. -/
theorem erratum_II_2_refutes_inOut_implies_weakCriterionParam :
    ¬ (∀ u : PMF (ℕ × ℕ), HasSecondMoments u → IsEdgeBalanced u → 0 < meanDegree u →
      0 < inOutCriterionParam u → 0 < weakCriterionParam u) := by
  intro h
  have ⟨h2, hbal, hμ, hin, _, hA, _⟩ := erratum2PMF_properties
  have hposA :=
    h erratum2PMF h2 hbal (by rw [hμ]; exact zero_lt_one) (by rw [hin]; exact zero_lt_one)
  linarith

/-- Erratum II.3 (`GWC.tex:79`): restricting the normalization sum to `n, k ≥ 1` misses boundary
degree pairs `(1, 0)` and `(0, 2)` and evaluates to `0 ≠ 1` on `fig1DirectedPMF`. -/
theorem erratum_II_3_fig1DirectedPMF :
    (∑' p : ℕ × ℕ, probMass fig1DirectedPMF (p.1 + 1) (p.2 + 1)) = 0 := by
  have ht0 : ∀ p : ℕ × ℕ, probMass fig1DirectedPMF (p.1 + 1) (p.2 + 1) = 0 := fun p ↦
    probMass_fig1DirectedPMF_of_ne (by simp) (by simp)
  rw [tsum_congr ht0, tsum_zero]

end Papers.arxiv_1607_03793
