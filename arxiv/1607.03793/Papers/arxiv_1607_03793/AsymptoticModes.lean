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

import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1607_03793.MasterPDE

/-!
# Asymptotic Modes (`t → ∞`) and Three-Peak Figure 4 Example

Complete formalization under standard Lean axioms of the three asymptotic `t → ∞` modes of
`evolvingClassPGF` and `evolvingJointMass`, together with the concrete three-peak bound-degree
distribution of Figure 4 in Section III.A of Ivan Kryven, *Emergence of the giant weak-component
in directed random graphs with arbitrary degree distributions* (`arXiv:1607.03793v1`, Physical
Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.tendsto_evolvingClassPGF_atTop`: asymptotic `t → ∞` generating
  function limit across all three regimes (`ν_{0,1} = ν_{1,0}`, `ν_{0,1} < ν_{1,0}`, and
  `ν_{1,0} < ν_{0,1}`).
- `Papers.arxiv_1607_03793.tendsto_evolvingJointMass_atTop_eq_bounds`,
  `tendsto_evolvingJointMass_atTop_lt`, `tendsto_evolvingJointMass_atTop_gt`: Mode 1 discrete
  delta limit, Mode 2 out-spot saturation with binomial in-degree limit, and Mode 3 in-spot
  saturation with binomial out-degree limit.
- `Papers.arxiv_1607_03793.fig4BoundPMF`, `probMass_fig4BoundPMF`, `moments_fig4BoundPMF`,
  `probMass_evolvingDegreePMF_fig4_pos`, `tendsto_probMass_evolvingDegreePMF_fig4_atTop`:
  three-peak Figure 4 initial bound distribution with `ν_{1,0} = 25 / 3`, `ν_{0,1} = 8`,
  strict interior positivity for `t > 0`, and Mode-2 asymptotic marginal degree distribution.

## Source correspondence

- `GWC.tex` lines 397-417 (`eq:delta`, `eq:assymptotical_x`): asymptotic generating functions
  and three degree-distribution modes as `t → ∞`.
- `GWC.tex` lines 428-438 (`fig:cubes`): Figure 4 three-peak bound distribution, strict
  interior positivity for `t > 0`, and asymptotic binomial mixture.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

/-! ### Asymptotic `t → ∞` Generating-Function and Joint-Mass Modes -/

private lemma binomTerm_one (m j : ℕ) :
    (m.choose j : ℝ) * (1 : ℝ) ^ j * (1 - (1 : ℝ)) ^ (m - j) = if j = m then 1 else 0 := by
  by_cases hjm : j = m
  · subst hjm
    simp
  · simp only [hjm, ↓reduceIte]
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · have hne : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
      rw [sub_self, zero_pow hne, mul_zero]
    · simp [Nat.choose_eq_zero_of_lt hgt]

private lemma tendsto_inSpotFraction_atTop_min {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (inSpotFraction P) atTop
      (𝓝 (min (moment P 0 1) (moment P 1 0) / moment P 1 0)) := by
  have hfn : inSpotFraction P =
      fun t ↦ meanEdges (moment P 0 1) (moment P 1 0) t / moment P 1 0 := by
    ext t
    exact inSpotFraction_def P t
  rw [hfn]
  exact (tendsto_meanEdges_atTop h₀₁ h₁₀).div_const (moment P 1 0)

private lemma tendsto_outSpotFraction_atTop_min {P : PMF (ℕ × ℕ)}
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    Tendsto (outSpotFraction P) atTop
      (𝓝 (min (moment P 0 1) (moment P 1 0) / moment P 0 1)) := by
  have hfn : outSpotFraction P =
      fun t ↦ meanEdges (moment P 0 1) (moment P 1 0) t / moment P 0 1 := by
    ext t
    exact outSpotFraction_def P t
  rw [hfn]
  exact (tendsto_meanEdges_atTop h₀₁ h₁₀).div_const (moment P 0 1)

/-- Asymptotic generating-function limits across all three regimes:
`lim_{t → ∞} U(z, w, t)` equals `z ^ nMax * w ^ kMax * P(nMax, kMax)` when `ν_{0,1} = ν_{1,0}`,
`(1 + (ν_{0,1} / ν_{1,0})(z - 1)) ^ nMax * w ^ kMax * P(nMax, kMax)` when `ν_{0,1} < ν_{1,0}`,
and `z ^ nMax * (1 + (ν_{1,0} / ν_{0,1})(w - 1)) ^ kMax * P(nMax, kMax)` when
`ν_{1,0} < ν_{0,1}`. -/
theorem tendsto_evolvingClassPGF_atTop (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) (nMax kMax : ℕ) (z w : ℝ) :
    Tendsto (evolvingClassPGF P nMax kMax z w) atTop
      (𝓝 ((1 + (z - 1) * (min (moment P 0 1) (moment P 1 0) / moment P 1 0)) ^ nMax *
        (1 + (w - 1) * (min (moment P 0 1) (moment P 1 0) / moment P 0 1)) ^ kMax *
        probMass P nMax kMax)) := by
  have hfn : evolvingClassPGF P nMax kMax z w = fun t ↦
      (1 + (z - 1) * inSpotFraction P t) ^ nMax *
        (1 + (w - 1) * outSpotFraction P t) ^ kMax * probMass P nMax kMax := by
    ext t
    exact evolvingClassPGF_apply P nMax kMax z w t
  rw [hfn]
  have hz := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := z - 1)).mul (tendsto_inSpotFraction_atTop_min h₁₀ h₀₁))).pow nMax
  have hw := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := w - 1)).mul
      (tendsto_outSpotFraction_atTop_min h₁₀ h₀₁))).pow kMax
  exact (hz.mul hw).mul (tendsto_const_nhds (x := probMass P nMax kMax))

/-- Mode 1 (`moment P 0 1 = moment P 1 0`, `eq:delta`): `evolvingJointMass` converges as
`t → ∞` to the translated discrete delta `δ(n - nMax) δ(k - kMax) P(nMax, kMax)`. -/
theorem tendsto_evolvingJointMass_atTop_eq_bounds (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (heq : moment P 0 1 = moment P 1 0) (n k nMax kMax : ℕ) :
    Tendsto (evolvingJointMass P n k nMax kMax) atTop
      (𝓝 (if n = nMax ∧ k = kMax then probMass P nMax kMax else 0)) := by
  have hcn : Tendsto (inSpotFraction P) atTop (𝓝 1) := by
    simpa [heq, div_self h₁₀.ne'] using tendsto_inSpotFraction_atTop_min h₁₀ h₀₁
  have hck : Tendsto (outSpotFraction P) atTop (𝓝 1) := by
    simpa [heq, div_self h₁₀.ne'] using tendsto_outSpotFraction_atTop_min h₁₀ h₀₁
  have hfn : evolvingJointMass P n k nMax kMax = fun t ↦
      ((nMax.choose n : ℝ) * inSpotFraction P t ^ n *
          (1 - inSpotFraction P t) ^ (nMax - n)) *
        ((kMax.choose k : ℝ) * outSpotFraction P t ^ k *
          (1 - outSpotFraction P t) ^ (kMax - k)) *
        probMass P nMax kMax := by
    ext t
    rw [evolvingJointMass_def]
    ring
  rw [hfn]
  have h1 := ((tendsto_const_nhds (x := (nMax.choose n : ℝ))).mul (hcn.pow n)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hcn).pow (nMax - n))
  have h2 := ((tendsto_const_nhds (x := (kMax.choose k : ℝ))).mul (hck.pow k)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hck).pow (kMax - k))
  have hlim := (h1.mul h2).mul (tendsto_const_nhds (x := probMass P nMax kMax))
  rw [binomTerm_one nMax n, binomTerm_one kMax k] at hlim
  have hlim_eq : ((if n = nMax then (1 : ℝ) else 0) * (if k = kMax then (1 : ℝ) else 0) *
      probMass P nMax kMax) =
      if n = nMax ∧ k = kMax then probMass P nMax kMax else 0 := by
    by_cases hn : n = nMax <;> by_cases hk : k = kMax <;> simp [hn, hk]
  rw [hlim_eq] at hlim
  exact hlim

/-- Mode 2 (`moment P 0 1 < moment P 1 0`, `eq:assymptotical_x`): out-spots saturate
(`k = kMax`) while in-degrees converge to `Binomial(nMax, ν_{0,1} / ν_{1,0})`. -/
theorem tendsto_evolvingJointMass_atTop_lt (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hlt : moment P 0 1 < moment P 1 0) (n k nMax kMax : ℕ) :
    Tendsto (evolvingJointMass P n k nMax kMax) atTop
      (𝓝 ((nMax.choose n : ℝ) * (moment P 0 1 / moment P 1 0) ^ n *
        (1 - moment P 0 1 / moment P 1 0) ^ (nMax - n) *
        (if k = kMax then 1 else 0) * probMass P nMax kMax)) := by
  have hcn : Tendsto (inSpotFraction P) atTop (𝓝 (moment P 0 1 / moment P 1 0)) := by
    simpa [min_eq_left hlt.le] using tendsto_inSpotFraction_atTop_min h₁₀ h₀₁
  have hck : Tendsto (outSpotFraction P) atTop (𝓝 1) := by
    simpa [min_eq_left hlt.le, div_self h₀₁.ne'] using
      tendsto_outSpotFraction_atTop_min h₁₀ h₀₁
  have hfn : evolvingJointMass P n k nMax kMax = fun t ↦
      ((nMax.choose n : ℝ) * inSpotFraction P t ^ n *
          (1 - inSpotFraction P t) ^ (nMax - n)) *
        ((kMax.choose k : ℝ) * outSpotFraction P t ^ k *
          (1 - outSpotFraction P t) ^ (kMax - k)) *
        probMass P nMax kMax := by
    ext t
    rw [evolvingJointMass_def]
    ring
  rw [hfn]
  have h1 := ((tendsto_const_nhds (x := (nMax.choose n : ℝ))).mul (hcn.pow n)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hcn).pow (nMax - n))
  have h2 := ((tendsto_const_nhds (x := (kMax.choose k : ℝ))).mul (hck.pow k)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hck).pow (kMax - k))
  have hlim := (h1.mul h2).mul (tendsto_const_nhds (x := probMass P nMax kMax))
  rw [binomTerm_one kMax k] at hlim
  exact hlim

/-- Mode 3 (`moment P 1 0 < moment P 0 1`): in-spots saturate (`n = nMax`) while out-degrees
converge to `Binomial(kMax, ν_{1,0} / ν_{0,1})`. -/
theorem tendsto_evolvingJointMass_atTop_gt (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (hgt : moment P 1 0 < moment P 0 1) (n k nMax kMax : ℕ) :
    Tendsto (evolvingJointMass P n k nMax kMax) atTop
      (𝓝 ((kMax.choose k : ℝ) * (moment P 1 0 / moment P 0 1) ^ k *
        (1 - moment P 1 0 / moment P 0 1) ^ (kMax - k) *
        (if n = nMax then 1 else 0) * probMass P nMax kMax)) := by
  have hcn : Tendsto (inSpotFraction P) atTop (𝓝 1) := by
    simpa [min_eq_right hgt.le, div_self h₁₀.ne'] using
      tendsto_inSpotFraction_atTop_min h₁₀ h₀₁
  have hck : Tendsto (outSpotFraction P) atTop (𝓝 (moment P 1 0 / moment P 0 1)) := by
    simpa [min_eq_right hgt.le] using tendsto_outSpotFraction_atTop_min h₁₀ h₀₁
  have hfn : evolvingJointMass P n k nMax kMax = fun t ↦
      ((kMax.choose k : ℝ) * outSpotFraction P t ^ k *
          (1 - outSpotFraction P t) ^ (kMax - k)) *
        ((nMax.choose n : ℝ) * inSpotFraction P t ^ n *
          (1 - inSpotFraction P t) ^ (nMax - n)) *
        probMass P nMax kMax := by
    ext t
    rw [evolvingJointMass_def]
    ring
  rw [hfn]
  have h1 := ((tendsto_const_nhds (x := (kMax.choose k : ℝ))).mul (hck.pow k)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hck).pow (kMax - k))
  have h2 := ((tendsto_const_nhds (x := (nMax.choose n : ℝ))).mul (hcn.pow n)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hcn).pow (nMax - n))
  have hlim := (h1.mul h2).mul (tendsto_const_nhds (x := probMass P nMax kMax))
  rw [binomTerm_one nMax n] at hlim
  exact hlim

/-! ### Three-Peak Figure 4 Example (`fig:cubes`) -/

private def fig4Point : Fin 3 → ℕ × ℕ
  | 0 => (10, 10)
  | 1 => (5, 10)
  | 2 => (10, 4)

private lemma sum_fig4_uniform : (∑ _ : Fin 3, ENNReal.ofReal (1 / 3 : ℝ)) = 1 := by
  rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-- Three-peak initial degree-bound distribution of Figure 4 (`fig:cubes`), assigning probability
`1 / 3` each to `(10, 10)`, `(5, 10)`, and `(10, 4)`. -/
noncomputable def fig4BoundPMF : PMF (ℕ × ℕ) :=
  (PMF.ofFintype (fun _ : Fin 3 ↦ ENNReal.ofReal (1 / 3 : ℝ)) sum_fig4_uniform).map fig4Point

private lemma ite_ofReal_third_ne_top (Q : Prop) [Decidable Q] :
    (if Q then ENNReal.ofReal (1 / 3 : ℝ) else 0) ≠ ⊤ := by
  split_ifs <;> simp

/-- Point mass of `fig4BoundPMF` at every `(a, b) : ℕ × ℕ`. -/
theorem probMass_fig4BoundPMF (a b : ℕ) :
    probMass fig4BoundPMF a b =
      (if (a, b) = (10, 10) then (1 / 3 : ℝ) else 0) +
      (if (a, b) = (5, 10) then (1 / 3 : ℝ) else 0) +
      (if (a, b) = (10, 4) then (1 / 3 : ℝ) else 0) := by
  have hp0 : fig4Point 0 = (10, 10) := rfl
  have hp1 : fig4Point 1 = (5, 10) := rfl
  have hp2 : fig4Point 2 = (10, 4) := rfl
  simp only [probMass_apply, fig4BoundPMF, PMF.map_apply, tsum_fintype,
    Fin.sum_univ_three, PMF.ofFintype_apply, hp0, hp1, hp2]
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ite_ofReal_third_ne_top _, ite_ofReal_third_ne_top _⟩)
      (ite_ofReal_third_ne_top _),
    ENNReal.toReal_add (ite_ofReal_third_ne_top _) (ite_ofReal_third_ne_top _)]
  congr 1
  · congr 1
    · by_cases h : (a, b) = (10, 10) <;> simp [h]
    · by_cases h : (a, b) = (5, 10) <;> simp [h]
  · by_cases h : (a, b) = (10, 4) <;> simp [h]

private lemma tsum_fig4BoundPMF_mul (g : ℕ × ℕ → ℝ) :
    (∑' m : ℕ × ℕ, g m * probMass fig4BoundPMF m.1 m.2) =
      (g (10, 10) + g (5, 10) + g (10, 4)) / 3 := by
  let S : Finset (ℕ × ℕ) := {(10, 10), (5, 10), (10, 4)}
  rw [tsum_eq_sum (s := S)]
  · have hsum : (∑ m ∈ S, g m * probMass fig4BoundPMF m.1 m.2) =
        g (10, 10) * probMass fig4BoundPMF 10 10 +
          g (5, 10) * probMass fig4BoundPMF 5 10 +
          g (10, 4) * probMass fig4BoundPMF 10 4 := by
      simp [S, add_assoc]
    rw [hsum, probMass_fig4BoundPMF 10 10, probMass_fig4BoundPMF 5 10,
      probMass_fig4BoundPMF 10 4]
    norm_num
    ring
  · intro m hm
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases m with ⟨a, b⟩
    simp [probMass_fig4BoundPMF, hm.1, hm.2.1, hm.2.2]

private lemma tsum_evolvingJointMass_fig4 (n k : ℕ) (t : ℝ) :
    (∑' m : ℕ × ℕ, evolvingJointMass fig4BoundPMF n k m.1 m.2 t) =
      evolvingJointMass fig4BoundPMF n k 10 10 t +
        evolvingJointMass fig4BoundPMF n k 5 10 t +
        evolvingJointMass fig4BoundPMF n k 10 4 t := by
  let g : ℕ × ℕ → ℝ := fun m ↦
    (m.1.choose n : ℝ) * (m.2.choose k : ℝ) *
      inSpotFraction fig4BoundPMF t ^ n *
      (1 - inSpotFraction fig4BoundPMF t) ^ (m.1 - n) *
      outSpotFraction fig4BoundPMF t ^ k *
      (1 - outSpotFraction fig4BoundPMF t) ^ (m.2 - k)
  have hcongr : (∑' m : ℕ × ℕ, evolvingJointMass fig4BoundPMF n k m.1 m.2 t) =
      ∑' m : ℕ × ℕ, g m * probMass fig4BoundPMF m.1 m.2 :=
    tsum_congr fun m ↦ evolvingJointMass_def fig4BoundPMF n k m.1 m.2 t
  rw [hcongr, tsum_fig4BoundPMF_mul]
  simp only [evolvingJointMass_def, probMass_fig4BoundPMF]
  norm_num
  ring

/-- Exact first moments of `fig4BoundPMF`: `ν_{1,0} = 25 / 3` and `ν_{0,1} = 8`, placing
Figure 4 strictly in Mode 2 (`ν_{0,1} < ν_{1,0}`). -/
theorem moments_fig4BoundPMF :
    moment fig4BoundPMF 1 0 = 25 / 3 ∧
      moment fig4BoundPMF 0 1 = 8 ∧
      moment fig4BoundPMF 0 1 < moment fig4BoundPMF 1 0 := by
  have h10 : moment fig4BoundPMF 1 0 = 25 / 3 := by
    rw [moment_apply]
    have h := tsum_fig4BoundPMF_mul (fun m ↦ (m.1 : ℝ) ^ 1 * (m.2 : ℝ) ^ 0)
    simp only [probMass_apply] at h
    rw [h]
    norm_num
  have h01 : moment fig4BoundPMF 0 1 = 8 := by
    rw [moment_apply]
    have h := tsum_fig4BoundPMF_mul (fun m ↦ (m.1 : ℝ) ^ 0 * (m.2 : ℝ) ^ 1)
    simp only [probMass_apply] at h
    rw [h]
    norm_num
  exact ⟨h10, h01, by linarith⟩

/-- Initial delta law at `t = 0` and strict interior positivity `0 < d(n, k, t)` for all
`n ≤ 10, k ≤ 10` at every `t > 0` for Figure 4. -/
theorem probMass_evolvingDegreePMF_fig4_pos
    (h₁₀ : 0 < moment fig4BoundPMF 1 0) (h₀₁ : 0 < moment fig4BoundPMF 0 1) :
    probMass (evolvingDegreePMF fig4BoundPMF h₁₀ h₀₁ (le_refl (0 : ℝ))) 0 0 = 1 ∧
      ∀ {t : ℝ} (ht : 0 < t) {n k : ℕ}, n ≤ 10 → k ≤ 10 →
        0 < probMass (evolvingDegreePMF fig4BoundPMF h₁₀ h₀₁ ht.le) n k := by
  refine ⟨by simp [probMass_evolvingDegreePMF_zero], fun {t} ht {n k} hn hk ↦ ?_⟩
  rw [probMass_evolvingDegreePMF, tsum_evolvingJointMass_fig4]
  have hnn2 := evolvingJointMass_nonneg fig4BoundPMF h₁₀ h₀₁ ht.le n k 5 10
  have hnn3 := evolvingJointMass_nonneg fig4BoundPMF h₁₀ h₀₁ ht.le n k 10 4
  have hμ_pos : 0 < meanEdges (moment fig4BoundPMF 0 1) (moment fig4BoundPMF 1 0) t :=
    meanEdges_pos h₀₁ h₁₀ ht
  have hμ_lt : meanEdges (moment fig4BoundPMF 0 1) (moment fig4BoundPMF 1 0) t <
      min (moment fig4BoundPMF 0 1) (moment fig4BoundPMF 1 0) :=
    meanEdges_lt_min h₀₁ h₁₀ ht.le
  have hcn_pos : 0 < inSpotFraction fig4BoundPMF t := by
    rw [inSpotFraction_def]
    exact div_pos hμ_pos h₁₀
  have hcn_lt : inSpotFraction fig4BoundPMF t < 1 := by
    rw [inSpotFraction_def]
    exact (div_lt_one h₁₀).mpr (hμ_lt.trans_le (min_le_right _ _))
  have hck_pos : 0 < outSpotFraction fig4BoundPMF t := by
    rw [outSpotFraction_def]
    exact div_pos hμ_pos h₀₁
  have hck_lt : outSpotFraction fig4BoundPMF t < 1 := by
    rw [outSpotFraction_def]
    exact (div_lt_one h₀₁).mpr (hμ_lt.trans_le (min_le_left _ _))
  have hch_n : 0 < ((10 : ℕ).choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hch_k : 0 < ((10 : ℕ).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hp10 : 0 < probMass fig4BoundPMF 10 10 := by
    rw [probMass_fig4BoundPMF]
    norm_num
  have hpos1 : 0 < evolvingJointMass fig4BoundPMF n k 10 10 t := by
    rw [evolvingJointMass_def]
    have h1 : 0 < 1 - inSpotFraction fig4BoundPMF t := sub_pos.mpr hcn_lt
    have h2 : 0 < 1 - outSpotFraction fig4BoundPMF t := sub_pos.mpr hck_lt
    positivity
  linarith

/-- Mode-2 `t → ∞` convergence of the marginal evolving degree law `d(n, k, t)` for
`fig4BoundPMF` with saturation ratio `ν_{0,1} / ν_{1,0} = 24 / 25`. -/
theorem tendsto_probMass_evolvingDegreePMF_fig4_atTop
    (h₁₀ : 0 < moment fig4BoundPMF 1 0) (h₀₁ : 0 < moment fig4BoundPMF 0 1) (n k : ℕ) :
    Tendsto (fun t : ℝ≥0 ↦ probMass (evolvingDegreePMF fig4BoundPMF h₁₀ h₀₁ t.coe_nonneg) n k)
      atTop
      (𝓝 ((((10 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (10 - n) *
            (if k = 10 then 1 else 0) +
          ((5 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (5 - n) *
            (if k = 10 then 1 else 0) +
          ((10 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (10 - n) *
            (if k = 4 then 1 else 0)) / 3)) := by
  obtain ⟨hm10, hm01, hlt⟩ := moments_fig4BoundPMF
  have hrat : moment fig4BoundPMF 0 1 / moment fig4BoundPMF 1 0 = 24 / 25 := by
    rw [hm01, hm10]
    norm_num
  have h1m : (1 : ℝ) - 24 / 25 = 1 / 25 := by norm_num
  have hp10 : probMass fig4BoundPMF 10 10 = 1 / 3 := by
    rw [probMass_fig4BoundPMF]
    norm_num
  have hp5 : probMass fig4BoundPMF 5 10 = 1 / 3 := by
    rw [probMass_fig4BoundPMF]
    norm_num
  have hp4 : probMass fig4BoundPMF 10 4 = 1 / 3 := by
    rw [probMass_fig4BoundPMF]
    norm_num
  have ht1 := tendsto_evolvingJointMass_atTop_lt fig4BoundPMF h₁₀ h₀₁ hlt n k 10 10
  have ht2 := tendsto_evolvingJointMass_atTop_lt fig4BoundPMF h₁₀ h₀₁ hlt n k 5 10
  have ht3 := tendsto_evolvingJointMass_atTop_lt fig4BoundPMF h₁₀ h₀₁ hlt n k 10 4
  rw [hrat, h1m, hp10] at ht1
  rw [hrat, h1m, hp5] at ht2
  rw [hrat, h1m, hp4] at ht3
  have hsum_real := ((ht1.add ht2).add ht3).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hlim_eq :
      ((10 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (10 - n) *
          (if k = 10 then 1 else 0) * (1 / 3 : ℝ) +
        ((5 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (5 - n) *
          (if k = 10 then 1 else 0) * (1 / 3 : ℝ) +
        ((10 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (10 - n) *
          (if k = 4 then 1 else 0) * (1 / 3 : ℝ) =
      (((10 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (10 - n) *
          (if k = 10 then 1 else 0) +
        ((5 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (5 - n) *
          (if k = 10 then 1 else 0) +
        ((10 : ℕ).choose n : ℝ) * (24 / 25 : ℝ) ^ n * (1 / 25 : ℝ) ^ (10 - n) *
          (if k = 4 then 1 else 0)) / 3 := by
    ring
  rw [hlim_eq] at hsum_real
  exact hsum_real.congr fun t ↦ by
    dsimp
    rw [probMass_evolvingDegreePMF, tsum_evolvingJointMass_fig4]

end Papers.arxiv_1607_03793
