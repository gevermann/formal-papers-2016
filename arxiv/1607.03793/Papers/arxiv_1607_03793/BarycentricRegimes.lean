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

import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1607_03793.TransitionCriteria

/-!
# Qualitative Barycentric Regimes of Figure 5

Complete formalization under standard Lean axioms of the qualitative phase-transition regimes on
three-species degree-bound distributions visualized in Figure 5 (`fig:bar`, `GWC.tex`, lines
534-543) of Ivan Kryven, *Emergence of the giant weak-component in directed random graphs with
arbitrary degree distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.no_finiteTimeTransition_sink_source_of_out_small`,
  `no_finiteTimeTransition_sink_source_of_in_small`: sink-source vertex regimes near triangle
  corners (`GWC.tex:539`, Figure 5 panels a-c, g-i) admit no finite-time giant weak component.
- `Papers.arxiv_1607_03793.pure_mixed_vertex_regimes`: self-gelation for `(m, k)` with
  `m, k ≥ 2` and asymptotic boundary `A₁ = 0` / `A₂ = 0` for `(m, 1)` and `(1, k)` (`m, k ≥ 2`,
  `GWC.tex:541`, Figure 5 panels d-f).
- `Papers.arxiv_1607_03793.panelEPMF`, `molloyReedParam_undirectedDegreePMF_panelEPMF`,
  `panelEPMF_symmetric_postponement`, `panelEPMF_sink_source_suppression`: sink/source
  postponement and finite-time elimination in mixed-vertex panel e (`(2, 0), (0, 2), (2, 2)`)
  despite strictly positive undirected Molloy-Reed parameter (`GWC.tex:541`).
- `Papers.arxiv_1607_03793.panelHPMF`, `panelH_sink_source_discrepancy`: verification of
  pure sink/source structure (`ν_{1,1} = 0`) and black top corner in `Bars.pdf` panel h
  contradicting its mixed-vertex citation (`GWC.tex:541`).
- `Papers.arxiv_1607_03793.floryStockmayer_large_n_dichotomy`: `n → ∞` dichotomy separating
  immediate transition (`2 f₂ > f₃`) from non-gelation (`2 f₂ < f₃`, `GWC.tex:540`, panel c).
- `Papers.arxiv_1607_03793.panelGPMF`, `degree_one_suppression_panelG`: elimination of the
  giant weak component by `(1, 0)`-dilution (`GWC.tex:542`, Figure 5 panel g vs panel e).

## Source correspondence

- `GWC.tex` lines 534-543 (`fig:bar`, `Bars.pdf`): barycentric three-species qualitative regimes,
  sink-source boundaries, large-`n` dichotomy, mixed-vertex postponement, panel h mismatch, and
  max-degree-1 dilution.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

private lemma moment_pure_pair (n k i j : ℕ) :
    moment (PMF.pure (n, k)) i j = (n : ℝ) ^ i * (k : ℝ) ^ j := by
  rw [moment_apply, tsum_eq_single (n, k) fun p hp ↦ by simp [PMF.pure_apply, hp]]
  simp [PMF.pure_apply]

private lemma hasSecondMoments_pure_pair (n k : ℕ) :
    HasSecondMoments (PMF.pure (n, k)) :=
  hasSecondMoments_of_finite_support (by simp [PMF.support_pure])

private lemma hasSecondMoments_of_three_pts {P : PMF (ℕ × ℕ)} {p₁ p₂ p₃ : ℕ × ℕ}
    {w₁ w₂ w₃ : ℝ} (hsupp : ∀ a b : ℕ, probMass P a b =
      (if (a, b) = p₁ then w₁ else 0) +
      (if (a, b) = p₂ then w₂ else 0) +
      (if (a, b) = p₃ then w₃ else 0)) :
    P.support.Finite ∧ HasSecondMoments P ∧
      ∀ i j : ℕ, moment P i j =
        (p₁.1 : ℝ) ^ i * (p₁.2 : ℝ) ^ j * w₁ +
        (p₂.1 : ℝ) ^ i * (p₂.2 : ℝ) ^ j * w₂ +
        (p₃.1 : ℝ) ^ i * (p₃.2 : ℝ) ^ j * w₃ := by
  have hfin : P.support.Finite := by
    refine ({p₁, p₂, p₃} : Set (ℕ × ℕ)).toFinite.subset fun p hp ↦ ?_
    rw [PMF.mem_support_iff] at hp
    by_contra hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
    have hz : (P p).toReal = 0 := by
      rw [← probMass_apply, hsupp p.1 p.2]
      simp [hmem.1, hmem.2.1, hmem.2.2]
    exact hp ((ENNReal.toReal_eq_zero_iff (P p)).mp hz |>.resolve_right (P.apply_ne_top p))
  refine ⟨hfin, hasSecondMoments_of_finite_support hfin, fun i j ↦ ?_⟩
  let S : Finset (ℕ × ℕ) := {p₁, p₂, p₃}
  have hzero : ∀ p : ℕ × ℕ, p ∉ S →
      (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (P p).toReal = 0 := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hz : (P p).toReal = 0 := by
      rw [← probMass_apply, hsupp p.1 p.2]
      simp [hp.1, hp.2.1, hp.2.2]
    rw [hz, mul_zero]
  have hsingle : ∀ (q : ℕ × ℕ) (c : ℝ), q ∈ S →
      (∑ p ∈ S, ((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = q then c else 0)) =
        (q.1 : ℝ) ^ i * (q.2 : ℝ) ^ j * c := fun q c hq ↦ by
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp; simp [hp]
    · intro hq'; exact False.elim (hq' hq)
  rw [moment_apply, tsum_eq_sum hzero]
  calc
    (∑ p ∈ S, (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (P p).toReal)
        = ∑ p ∈ S,
            (((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = p₁ then w₁ else 0) +
             ((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = p₂ then w₂ else 0) +
             ((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = p₃ then w₃ else 0)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← probMass_apply, hsupp p.1 p.2]
          ring
    _ = (∑ p ∈ S, ((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = p₁ then w₁ else 0)) +
        (∑ p ∈ S, ((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = p₂ then w₂ else 0)) +
        (∑ p ∈ S, ((p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j) * (if p = p₃ then w₃ else 0)) := by
          simp only [Finset.sum_add_distrib]
    _ = (p₁.1 : ℝ) ^ i * (p₁.2 : ℝ) ^ j * w₁ +
        (p₂.1 : ℝ) ^ i * (p₂.2 : ℝ) ^ j * w₂ +
        (p₃.1 : ℝ) ^ i * (p₃.2 : ℝ) ^ j * w₃ := by
          rw [hsingle p₁ w₁ (by simp [S]),
            hsingle p₂ w₂ (by simp [S]),
            hsingle p₃ w₃ (by simp [S])]

/-! ### Sink-Source Triangle Corners and Mixed-Vertex Regimes (`fig:bar`) -/

/-- Pure sink/source vertices (`ν_{1,1} = 0`) yield `A_2 < 0` whenever out-spot density is
sufficiently small relative to `ν_{1,0}` (near a pure-sink corner of `fig:bar`, panels a-c, g-i),
precluding any finite-time giant weak component. -/
theorem no_finiteTimeTransition_sink_source_of_out_small {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (h11 : moment P 1 1 = 0)
    (hlt : moment P 0 1 < moment P 1 0)
    (hsmall : (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) < moment P 1 0 ^ 2) :
    ¬ ∃ t : ℝ, ∃ ht : 0 < t,
      0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
  rw [← (finiteTimeTransition_iff hP h₁₀ h₀₁).1, (finiteTimeTransition_iff hP h₁₀ h₀₁).2]
  rintro (⟨hge, _⟩ | ⟨_, hA2 | h11_gt⟩)
  · linarith
  · rw [finiteTimeParamA2_def, h11, zero_sub, neg_sq] at hA2
    linarith
  · linarith

/-- Symmetric sink/source vertex regime (`ν_{1,1} = 0`): whenever in-spot density is sufficiently
small relative to `ν_{0,1}` (near a pure-source corner of `fig:bar`), `A_1 < 0` and no giant weak
component forms in finite time. -/
theorem no_finiteTimeTransition_sink_source_of_in_small {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    (h11 : moment P 1 1 = 0)
    (hlt : moment P 1 0 < moment P 0 1)
    (hsmall : (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) < moment P 0 1 ^ 2) :
    ¬ ∃ t : ℝ, ∃ ht : 0 < t,
      0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
  rw [← (finiteTimeTransition_iff hP h₁₀ h₀₁).1, (finiteTimeTransition_iff hP h₁₀ h₀₁).2]
  rintro (⟨_, hA1 | h11_gt⟩ | ⟨hle, _⟩)
  · rw [finiteTimeParamA1_def, h11, zero_sub, neg_sq] at hA1
    linarith
  · linarith
  · linarith

/-- Pure-degree mixed-vertex dichotomy (`GWC.tex:541`, `fig:bar` panels d-f; note panel h mismatch
formalized in `panelH_sink_source_discrepancy`):
(1) when `m ≥ 2` and `k ≥ 2`, `PMF.pure (m, k)` admits a finite-time phase transition alone;
(2) when `m ≥ 2` and `k = 1`, `PMF.pure (m, 1)` admits no finite-time transition (`A_2 = 0`,
`c_{n,critical} = 1 / m = sup c_n`) and transitions only asymptotically as `t → ∞`;
(3) symmetrically, when `k ≥ 2` and `m = 1`, `PMF.pure (1, k)` admits no finite-time transition
(`A_1 = 0`, `c_{k,critical} = 1 / k = sup c_k`) and transitions only asymptotically as `t → ∞`. -/
theorem pure_mixed_vertex_regimes :
    (∀ m k : ℕ, ∀ (hm : 2 ≤ m) (hk : 2 ≤ k),
      let P := PMF.pure (m, k)
      have h₁₀ : 0 < moment P 1 0 := by
        rw [moment_pure_pair]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        positivity
      have h₀₁ : 0 < moment P 0 1 := by
        rw [moment_pure_pair]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        positivity
      ∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ∧
    (∀ m : ℕ, ∀ (hm : 2 ≤ m),
      let P := PMF.pure (m, 1)
      have h₁₀ : 0 < moment P 1 0 := by
        rw [moment_pure_pair]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        positivity
      have h₀₁ : 0 < moment P 0 1 := by rw [moment_pure_pair]; norm_num
      finiteTimeParamA2 P = 0 ∧
      criticalInFraction P = 1 / (m : ℝ) ∧
      (¬ ∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
        atTop (𝓝 1)) ∧
    (∀ k : ℕ, ∀ (hk : 2 ≤ k),
      let P := PMF.pure (1, k)
      have h₁₀ : 0 < moment P 1 0 := by rw [moment_pure_pair]; norm_num
      have h₀₁ : 0 < moment P 0 1 := by
        rw [moment_pure_pair]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        positivity
      finiteTimeParamA1 P = 0 ∧
      criticalOutFraction P = 1 / (k : ℝ) ∧
      (¬ ∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
          branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht) else 0)
        atTop (𝓝 1)) := by
  refine ⟨fun m k hm hk ↦ ?_, fun m hm ↦ ?_, fun k hk ↦ ?_⟩
  · intro P h10 h01
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hP := hasSecondMoments_pure_pair m k
    rw [← (finiteTimeTransition_iff hP h10 h01).1, (finiteTimeTransition_iff hP h10 h01).2]
    have hm10 : moment P 1 0 = (m : ℝ) := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm01 : moment P 0 1 = (k : ℝ) := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm11 : moment P 1 1 = (m : ℝ) * (k : ℝ) := by
      dsimp [P]; rw [moment_pure_pair]; simp
    by_cases hge : moment P 0 1 ≥ moment P 1 0
    · exact Or.inl ⟨hge, Or.inr (by rw [hm01, hm11]; nlinarith)⟩
    · exact Or.inr ⟨(lt_of_not_ge hge).le, Or.inr (by rw [hm10, hm11]; nlinarith)⟩
  · intro P h10 h01
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hP := hasSecondMoments_pure_pair m 1
    have hm10 : moment P 1 0 = (m : ℝ) := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm01 : moment P 0 1 = 1 := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm20 : moment P 2 0 = (m : ℝ) ^ 2 := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm02 : moment P 0 2 = 1 := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm11 : moment P 1 1 = (m : ℝ) := by dsimp [P]; rw [moment_pure_pair]; simp
    have hA2 : finiteTimeParamA2 P = 0 := by
      rw [finiteTimeParamA2_def, hm02, hm01, hm20, hm10, hm11]; ring
    have hcrit : criticalInFraction P = 1 / (m : ℝ) := by
      rw [criticalInFraction_def, hm01, hm11, hm02, hm20, hm10]; simp
    have hno : ¬ ∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h10 h01 ht.le) := by
      rw [← (finiteTimeTransition_iff hP h10 h01).1, (finiteTimeTransition_iff hP h10 h01).2]
      rintro (⟨hge, _⟩ | ⟨_, hA | h11⟩)
      · rw [hm01, hm10] at hge; linarith
      · linarith
      · rw [hm10, hm11] at h11; linarith
    have hasym : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
        branchingSpectralRadius (evolvingDegreePMF P h10 h01 ht) else 0) atTop (𝓝 1) :=
      (asymptoticTransition_iff hP h10 h01).mpr
        (Or.inr ⟨by rw [hm01, hm10]; linarith, hA2, by rw [hm11, hm10]⟩)
    exact ⟨hA2, hcrit, hno, hasym⟩
  · intro P h10 h01
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hP := hasSecondMoments_pure_pair 1 k
    have hm10 : moment P 1 0 = 1 := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm01 : moment P 0 1 = (k : ℝ) := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm20 : moment P 2 0 = 1 := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm02 : moment P 0 2 = (k : ℝ) ^ 2 := by dsimp [P]; rw [moment_pure_pair]; simp
    have hm11 : moment P 1 1 = (k : ℝ) := by dsimp [P]; rw [moment_pure_pair]; simp
    have hA1 : finiteTimeParamA1 P = 0 := by
      rw [finiteTimeParamA1_def, hm02, hm01, hm20, hm10, hm11]; ring
    have hcrit : criticalOutFraction P = 1 / (k : ℝ) := by
      rw [criticalOutFraction_def, hm01, hm11, hm02, hm20, hm10]; simp
    have hno : ¬ ∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h10 h01 ht.le) := by
      rw [← (finiteTimeTransition_iff hP h10 h01).1, (finiteTimeTransition_iff hP h10 h01).2]
      rintro (⟨_, hA | h11⟩ | ⟨hle, _⟩)
      · linarith
      · rw [hm01, hm11] at h11; linarith
      · rw [hm01, hm10] at hle; linarith
    have hasym : Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then
        branchingSpectralRadius (evolvingDegreePMF P h10 h01 ht) else 0) atTop (𝓝 1) :=
      (asymptoticTransition_iff hP h10 h01).mpr
        (Or.inl ⟨by rw [hm01, hm10]; linarith, hA1, by rw [hm11, hm01]⟩)
    exact ⟨hA1, hcrit, hno, hasym⟩

/-! ### Large-Degree Dichotomy (Panel c) and Degree-1 Dilution (Panel g) -/

/-- Large-degree dichotomy (`GWC.tex:540`, `fig:bar` panel c) for `floryStockmayerPMF`:
when `0 < f₂` and `0 < f₃`, as `n → ∞`:
(1) if `2 f₂ > f₃`, finite-time transition holds for all sufficiently large `n` and
`c_{n,critical} → 0` (immediate phase transition);
(2) if `2 f₂ < f₃`, no finite-time transition occurs for all sufficiently large `n`. -/
theorem floryStockmayer_large_n_dichotomy {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1)
    (hf₂_pos : 0 < f₂) (hf₃_pos : 0 < f₃) :
    (2 * f₂ > f₃ →
      (∃ N : ℕ, ∀ n ≥ N,
        let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
        ∃ h₁₀ : 0 < moment P 1 0, ∃ h₀₁ : 0 < moment P 0 1,
          ∃ t : ℝ, ∃ ht : 0 < t,
            0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ∧
      Tendsto (fun n : ℕ ↦ criticalInFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n))
        atTop (𝓝 0)) ∧
    (2 * f₂ < f₃ →
      ∃ N : ℕ, ∀ n ≥ N,
        let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
        ∃ h₁₀ : 0 < moment P 1 0, ∃ h₀₁ : 0 < moment P 0 1,
          ¬ ∃ t : ℝ, ∃ ht : 0 < t,
            0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) := by
  have hmom : ∀ n i j : ℕ, moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) i j =
      (2 : ℝ) ^ i * (0 : ℝ) ^ j * f₁ + (0 : ℝ) ^ i * (2 : ℝ) ^ j * f₂ +
      (n : ℝ) ^ i * (0 : ℝ) ^ j * f₃ := fun n i j ↦ by
    simpa using
      (hasSecondMoments_of_three_pts (probMass_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n)).2.2 i j
  have hfin : ∀ n : ℕ, HasSecondMoments (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) := fun n ↦
    (hasSecondMoments_of_three_pts (probMass_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n)).2.1
  have hm10 : ∀ n : ℕ, moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 1 0 =
      2 * f₁ + (n : ℝ) * f₃ := fun n ↦ by rw [hmom]; simp
  have hm01 : ∀ n : ℕ, moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 0 1 = 2 * f₂ := fun n ↦ by
    rw [hmom]; simp
  have hm20 : ∀ n : ℕ, moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 2 0 =
      4 * f₁ + (n : ℝ) ^ 2 * f₃ := fun n ↦ by rw [hmom]; norm_num
  have hm02 : ∀ n : ℕ, moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 0 2 = 4 * f₂ := fun n ↦ by
    rw [hmom]; norm_num
  have hm11 : ∀ n : ℕ, moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 1 1 = 0 := fun n ↦ by
    rw [hmom]; simp
  have hA2_poly : ∀ n : ℕ, finiteTimeParamA2 (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      f₃ * (2 * f₂ - f₃) * (n : ℝ) ^ 2 -
        (2 * f₂ * f₃ + 4 * f₁ * f₃) * (n : ℝ) + (4 * f₁ * f₂ - 4 * f₁ ^ 2) := fun n ↦ by
    rw [finiteTimeParamA2_def, hm02, hm01, hm20, hm10, hm11]
    ring
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have hc_pos : 0 < f₃ * (2 * f₂ - f₃) := mul_pos hf₃_pos (sub_pos.mpr hgt)
    let C := 2 * f₂ * f₃ + 4 * f₁ * f₃
    let D := |4 * f₁ * f₂ - 4 * f₁ ^ 2|
    let M := max ((2 * f₂ - 2 * f₁) / f₃) ((C + D + 1) / (f₃ * (2 * f₂ - f₃)))
    obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
    refine ⟨⟨N, fun n hn ↦ ?_⟩, ?_⟩
    · intro P
      have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmaxL : (2 * f₂ - 2 * f₁) / f₃ ≤ M := le_max_left _ _
      have hmaxR : (C + D + 1) / (f₃ * (2 * f₂ - f₃)) ≤ M := le_max_right _ _
      have hn1 : (2 : ℝ) * f₂ ≤ 2 * f₁ + (n : ℝ) * f₃ := by
        have hlt_n : (2 * f₂ - 2 * f₁) / f₃ < (n : ℝ) := by linarith
        have hmul := (div_lt_iff₀ hf₃_pos).mp hlt_n
        linarith
      have hn2 : (C + D + 1) / (f₃ * (2 * f₂ - f₃)) < (n : ℝ) := by linarith
      have hn_ge2 : (1 : ℝ) ≤ (n : ℝ) := by
        have hM_nn : (0 : ℝ) ≤ M := le_max_of_le_right (by positivity)
        linarith
      have h10 : 0 < moment P 1 0 := by
        rw [hm10]; linarith [mul_nonneg hf₁ (by norm_num : (0 : ℝ) ≤ 2)]
      have h01 : 0 < moment P 0 1 := by rw [hm01]; positivity
      have hA2_pos : 0 < finiteTimeParamA2 P := by
        dsimp [P]
        rw [hA2_poly]
        have h1 : C + D + 1 < f₃ * (2 * f₂ - f₃) * (n : ℝ) := by
          linarith [(div_lt_iff₀ hc_pos).mp hn2]
        have h2 : (C + D + 1) * (n : ℝ) ≤ f₃ * (2 * f₂ - f₃) * (n : ℝ) ^ 2 := by
          have : (C + D + 1) * (n : ℝ) < (f₃ * (2 * f₂ - f₃) * (n : ℝ)) * (n : ℝ) :=
            mul_lt_mul_of_pos_right h1 (by linarith)
          nlinarith
        have h3 : 4 * f₁ * f₂ - 4 * f₁ ^ 2 ≥ -D := neg_abs_le _
        have h4 : D ≤ D * (n : ℝ) := by nlinarith [abs_nonneg (4 * f₁ * f₂ - 4 * f₁ ^ 2)]
        linarith
      refine ⟨h10, h01, ?_⟩
      rw [← (finiteTimeTransition_iff (hfin n) h10 h01).1,
        (finiteTimeTransition_iff (hfin n) h10 h01).2]
      exact Or.inr ⟨by rw [hm01, hm10]; exact hn1, Or.inl hA2_pos⟩
    · have hfn : ∀ᶠ n : ℕ in atTop,
          criticalInFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
            2 * f₂ / Real.sqrt (2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃)) := by
        filter_upwards [eventually_ge_atTop 2] with n _
        rw [criticalInFraction_def, hm01, hm11, hm02, hm20, hm10, zero_add]
        congr 2
        ring
      have hquad : Tendsto (fun n : ℕ ↦ 2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃))
          atTop atTop := by
        have hn_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1)) atTop atTop :=
          hn_atTop.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) hn_atTop)
        have h2 : Tendsto (fun n : ℕ ↦ 2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) atTop atTop := by
          refine (tendsto_atTop_add_const_left _ (2 * f₁)
            (hsub.atTop_mul_const hf₃_pos)).congr fun n ↦ by ring
        exact h2.const_mul_atTop (by positivity)
      have hinv : Tendsto (fun n : ℕ ↦
          2 * f₂ / Real.sqrt (2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hquad)
      exact hinv.congr' (hfn.mono fun _ h ↦ h.symm)
  · have hc_pos : 0 < f₃ * (f₃ - 2 * f₂) := mul_pos hf₃_pos (sub_pos.mpr hlt)
    let D := |4 * f₁ * f₂ - 4 * f₁ ^ 2|
    let M := max ((2 * f₂ - 2 * f₁) / f₃) ((D + 1) / (f₃ * (f₃ - 2 * f₂)))
    obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    intro P
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmaxL : (2 * f₂ - 2 * f₁) / f₃ ≤ M := le_max_left _ _
    have hmaxR : (D + 1) / (f₃ * (f₃ - 2 * f₂)) ≤ M := le_max_right _ _
    have hn1 : 2 * f₂ < 2 * f₁ + (n : ℝ) * f₃ := by
      have hlt_n : (2 * f₂ - 2 * f₁) / f₃ < (n : ℝ) := by linarith
      have hmul := (div_lt_iff₀ hf₃_pos).mp hlt_n
      linarith
    have hn2 : (D + 1) / (f₃ * (f₃ - 2 * f₂)) < (n : ℝ) := by linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have hM_nn : (0 : ℝ) ≤ M := le_max_of_le_right (by positivity)
      linarith
    have h10 : 0 < moment P 1 0 := by rw [hm10]; positivity
    have h01 : 0 < moment P 0 1 := by rw [hm01]; positivity
    have hA2_neg : finiteTimeParamA2 P < 0 := by
      dsimp [P]
      rw [hA2_poly]
      have h1 : D + 1 < f₃ * (f₃ - 2 * f₂) * (n : ℝ) := by
        linarith [(div_lt_iff₀ hc_pos).mp hn2]
      have h3 : 4 * f₁ * f₂ - 4 * f₁ ^ 2 ≤ D := le_abs_self _
      have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h4 : D + 1 ≤ (D + 1) * (n : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (4 * f₁ * f₂ - 4 * f₁ ^ 2)]
      have h5 : 0 ≤ (2 * f₂ * f₃ + 4 * f₁ * f₃) * (n : ℝ) := by positivity
      have h6 : f₃ * (2 * f₂ - f₃) * (n : ℝ) ^ 2 = -(f₃ * (f₃ - 2 * f₂) * (n : ℝ) ^ 2) := by ring
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h7 : D + 1 < f₃ * (f₃ - 2 * f₂) * (n : ℝ) ^ 2 := by
        have : f₃ * (f₃ - 2 * f₂) * (n : ℝ) ≤ f₃ * (f₃ - 2 * f₂) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hn_le_sq hc_pos.le
        linarith
      linarith
    refine ⟨h10, h01, ?_⟩
    rw [← (finiteTimeTransition_iff (hfin n) h10 h01).1,
      (finiteTimeTransition_iff (hfin n) h10 h01).2]
    rintro (⟨hge, _⟩ | ⟨_, hA | h11_gt⟩)
    · rw [hm01, hm10] at hge; linarith
    · linarith
    · rw [hm10, hm11] at h11_gt; linarith

private def panelGPoint : Fin 3 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩ => (4, 0)
  | ⟨_ + 2, _⟩ => (1, 0)

private noncomputable def panelGWeight (f₁ f₂ f₃ : ℝ) : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => ENNReal.ofReal f₁
  | ⟨1, _⟩ => ENNReal.ofReal f₂
  | ⟨_ + 2, _⟩ => ENNReal.ofReal f₃

private theorem sum_panelGWeight {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    (∑ i : Fin 3, panelGWeight f₁ f₂ f₃ i) = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [panelGWeight]
  rw [← ENNReal.ofReal_add hf₁ hf₂, ← ENNReal.ofReal_add (add_nonneg hf₁ hf₂) hf₃,
    hsum, ENNReal.ofReal_one]

private lemma probMass_three_pts_map (pt : Fin 3 → ℕ × ℕ) {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (a b : ℕ) :
    probMass ((PMF.ofFintype (panelGWeight f₁ f₂ f₃)
      (sum_panelGWeight hf₁ hf₂ hf₃ hsum)).map pt) a b =
      (if (a, b) = pt 0 then f₁ else 0) +
      (if (a, b) = pt 1 then f₂ else 0) +
      (if (a, b) = pt 2 then f₃ else 0) := by
  simp only [probMass_apply, PMF.map_apply, tsum_fintype, Fin.sum_univ_three,
    PMF.ofFintype_apply]
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨by dsimp [panelGWeight]; split_ifs <;> simp,
        by dsimp [panelGWeight]; split_ifs <;> simp⟩)
      (by dsimp [panelGWeight]; split_ifs <;> simp),
    ENNReal.toReal_add
      (by dsimp [panelGWeight]; split_ifs <;> simp)
      (by dsimp [panelGWeight]; split_ifs <;> simp)]
  congr 1
  · congr 1
    · dsimp [panelGWeight]
      by_cases h : (a, b) = pt 0 <;> simp [h, ENNReal.toReal_ofReal hf₁]
    · dsimp [panelGWeight]
      by_cases h : (a, b) = pt 1 <;> simp [h, ENNReal.toReal_ofReal hf₂]
  · dsimp [panelGWeight]
    by_cases h : (a, b) = pt 2 <;> simp [h, ENNReal.toReal_ofReal hf₃]

/-- Three-species distribution of Figure 5g (`fig:bar` panel g) on `(0, 2)`, `(4, 0)`, and
`(1, 0)` illustrating how vertices of total degree `≤ 1` postpone or prevent gelation
(`GWC.tex:542`). -/
noncomputable def panelGPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    PMF (ℕ × ℕ) :=
  (PMF.ofFintype (panelGWeight f₁ f₂ f₃) (sum_panelGWeight hf₁ hf₂ hf₃ hsum)).map panelGPoint

private lemma probMass_panelGPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (a b : ℕ) :
    probMass (panelGPMF hf₁ hf₂ hf₃ hsum) a b =
      (if (a, b) = (0, 2) then f₁ else 0) +
      (if (a, b) = (4, 0) then f₂ else 0) +
      (if (a, b) = (1, 0) then f₃ else 0) :=
  probMass_three_pts_map panelGPoint hf₁ hf₂ hf₃ hsum a b

/-- Suppression of the giant weak component by max-degree-`1` vertices (`GWC.tex:542`, `fig:bar`
panel g): diluting `(0, 2)` and `(4, 0)` from `(1/2, 1/2, 0)` (finite-time transition) to
`(1/4, 1/4, 1/2)` with `(1, 0)` eliminates the phase transition completely (`A_2 = -3 / 4 < 0`). -/
theorem degree_one_suppression_panelG :
    let P_base := panelGPMF (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
    let P_dil := panelGPMF (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hb₁₀ : 0 < moment P_base 1 0 := by
      rw [(hasSecondMoments_of_three_pts (probMass_panelGPMF _ _ _ _)).2.2]; norm_num
    have hb₀₁ : 0 < moment P_base 0 1 := by
      rw [(hasSecondMoments_of_three_pts (probMass_panelGPMF _ _ _ _)).2.2]; norm_num
    have hd₁₀ : 0 < moment P_dil 1 0 := by
      rw [(hasSecondMoments_of_three_pts (probMass_panelGPMF _ _ _ _)).2.2]; norm_num
    have hd₀₁ : 0 < moment P_dil 0 1 := by
      rw [(hasSecondMoments_of_three_pts (probMass_panelGPMF _ _ _ _)).2.2]; norm_num
    (∃ t : ℝ, ∃ ht : 0 < t, 0 < giantWeakFraction (evolvingDegreePMF P_base hb₁₀ hb₀₁ ht.le)) ∧
      finiteTimeParamA2 P_dil = -3 / 4 ∧
      ¬ ∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P_dil hd₁₀ hd₀₁ ht.le) := by
  intro P_base P_dil hb10 hb01 hd10 hd01
  have hb_all := hasSecondMoments_of_three_pts (probMass_panelGPMF
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num))
  have hd_all := hasSecondMoments_of_three_pts (probMass_panelGPMF
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hbA2 : finiteTimeParamA2 P_base = 2 := by
    rw [finiteTimeParamA2_def, hb_all.2.2, hb_all.2.2, hb_all.2.2, hb_all.2.2, hb_all.2.2]
    norm_num
  have hble : moment P_base 0 1 ≤ moment P_base 1 0 := by
    rw [hb_all.2.2, hb_all.2.2]; norm_num
  have hdA2 : finiteTimeParamA2 P_dil = -3 / 4 := by
    rw [finiteTimeParamA2_def, hd_all.2.2, hd_all.2.2, hd_all.2.2, hd_all.2.2, hd_all.2.2]
    norm_num
  refine ⟨?_, hdA2, ?_⟩
  · rw [← (finiteTimeTransition_iff hb_all.2.1 hb10 hb01).1,
      (finiteTimeTransition_iff hb_all.2.1 hb10 hb01).2]
    exact Or.inr ⟨hble, Or.inl (by rw [hbA2]; norm_num)⟩
  · refine no_finiteTimeTransition_sink_source_of_out_small hd_all.2.1 hd10 hd01
      (by rw [hd_all.2.2]; norm_num) (by rw [hd_all.2.2, hd_all.2.2]; norm_num) ?_
    rw [hd_all.2.2, hd_all.2.2, hd_all.2.2, hd_all.2.2]
    norm_num

/-! ### Mixed-Vertex Sink/Source Postponement (Panel e) and Panel h Discrepancy -/

private def panelEPoint : Fin 3 → ℕ × ℕ
  | ⟨0, _⟩ => (2, 0)
  | ⟨1, _⟩ => (0, 2)
  | ⟨_ + 2, _⟩ => (2, 2)

/-- Three-species distribution of Figure 5e (`fig:bar` panel e) mixing pure sinks `(2, 0)` (weight
`f₁`), pure sources `(0, 2)` (weight `f₂`), and mixed vertices `(2, 2)` (weight `f₃`), illustrating
sink/source postponement of the mixed-vertex phase transition (`GWC.tex:541`). -/
noncomputable def panelEPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    PMF (ℕ × ℕ) :=
  (PMF.ofFintype (panelGWeight f₁ f₂ f₃) (sum_panelGWeight hf₁ hf₂ hf₃ hsum)).map panelEPoint

private lemma probMass_panelEPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (a b : ℕ) :
    probMass (panelEPMF hf₁ hf₂ hf₃ hsum) a b =
      (if (a, b) = (2, 0) then f₁ else 0) +
      (if (a, b) = (0, 2) then f₂ else 0) +
      (if (a, b) = (2, 2) then f₃ else 0) :=
  probMass_three_pts_map panelEPoint hf₁ hf₂ hf₃ hsum a b

private lemma panelEPMF_moments {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    let P := panelEPMF hf₁ hf₂ hf₃ hsum
    HasSecondMoments P ∧
      moment P 1 0 = 2 * (1 - f₂) ∧ moment P 0 1 = 2 * (1 - f₁) ∧
      moment P 2 0 = 4 * (1 - f₂) ∧ moment P 0 2 = 4 * (1 - f₁) ∧
      moment P 1 1 = 4 * f₃ := by
  have h := hasSecondMoments_of_three_pts (probMass_panelEPMF hf₁ hf₂ hf₃ hsum)
  refine ⟨h.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.2]; dsimp; norm_num; linarith
  · rw [h.2.2]; dsimp; norm_num; linarith
  · rw [h.2.2]; dsimp; norm_num; linarith
  · rw [h.2.2]; dsimp; norm_num; linarith
  · rw [h.2.2]; dsimp; norm_num

/-- On the induced undirected degree distribution of `panelEPMF` (`(2, 0), (0, 2), (2, 2)`),
the Molloy-Reed parameter equals `8 * f₃`, hence is strictly positive for every `f₃ > 0`
regardless of sink/source asymmetry (`GWC.tex:541`). -/
theorem molloyReedParam_undirectedDegreePMF_panelEPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    molloyReedParam (undirectedDegreePMF (panelEPMF hf₁ hf₂ hf₃ hsum)) = 8 * f₃ := by
  obtain ⟨h2, hm10, hm01, hm20, hm02, hm11⟩ := panelEPMF_moments hf₁ hf₂ hf₃ hsum
  rw [(molloyReedParam_undirectedDegreePMF h2).2.2, hm11, hm02, hm20, hm10, hm01]
  linarith

/-- Quantitative postponement of the mixed-vertex phase transition by equal sink/source dilution
in `panelEPMF` (`f₁ = f₂ = (1 - f₃) / 2`, `0 < f₃ < 1`, `GWC.tex:541` panel e):
both `criticalInFraction` and the exact transition time `t_crit = 1 / (4 * f₃)` strictly exceed the
pure `(2, 2)` values `(1 / 3, 1 / 4)`, with zero giant weak component for `0 < t < t_crit` and a
giant weak component for `t_crit < t`. -/
theorem panelEPMF_symmetric_postponement {f₃ : ℝ} (hf₃₀ : 0 < f₃) (hf₃₁ : f₃ < 1) :
    let P := panelEPMF (by linarith : 0 ≤ (1 - f₃) / 2) (by linarith : 0 ≤ (1 - f₃) / 2)
      hf₃₀.le (by ring)
    have h₁₀ : 0 < moment P 1 0 := by
      rw [(panelEPMF_moments _ _ _ _).2.1]; linarith
    have h₀₁ : 0 < moment P 0 1 := by
      rw [(panelEPMF_moments _ _ _ _).2.2.1]; linarith
    let t_crit : ℝ := 1 / (4 * f₃)
    criticalInFraction P = (1 + f₃) / (5 * f₃ + 1) ∧
      1 / 3 < criticalInFraction P ∧
      1 / 4 < t_crit ∧
      inSpotFraction P t_crit = criticalInFraction P ∧
      (∀ (t : ℝ) (ht : 0 < t), t < t_crit →
        giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0) ∧
      (∀ (t : ℝ), t_crit < t →
        ∃ ht : 0 < t, 0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) := by
  intro P h₁₀ h₀₁ t_crit
  obtain ⟨hP, hm10, hm01, hm20, hm02, hm11⟩ :=
    panelEPMF_moments (by linarith : 0 ≤ (1 - f₃) / 2) (by linarith : 0 ≤ (1 - f₃) / 2)
      hf₃₀.le (by ring)
  have heq : moment P 0 1 = moment P 1 0 := by rw [hm01, hm10]
  have hm10' : moment P 1 0 = 1 + f₃ := by rw [hm10]; ring
  have hm01' : moment P 0 1 = 1 + f₃ := by rw [hm01]; ring
  have hm20' : moment P 2 0 = 2 * (1 + f₃) := by rw [hm20]; ring
  have hm02' : moment P 0 2 = 2 * (1 + f₃) := by rw [hm02]; ring
  have hsqrt : Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) =
      1 + f₃ := by
    rw [hm02', hm01', hm20', hm10']
    have hid : (2 * (1 + f₃) - (1 + f₃)) * (2 * (1 + f₃) - (1 + f₃)) = (1 + f₃) ^ 2 := by ring
    rw [hid, Real.sqrt_sq (by linarith)]
  have hcrit : criticalInFraction P = (1 + f₃) / (5 * f₃ + 1) := by
    rw [criticalInFraction_def, hsqrt, hm01', hm11]
    congr 1; ring
  have hcrit_gt : 1 / 3 < criticalInFraction P := by
    rw [hcrit, lt_div_iff₀ (by linarith)]
    linarith
  have ht_gt : 1 / 4 < t_crit := by
    dsimp [t_crit]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hp₀ : 0 ≤ criticalInFraction P := by rw [hcrit]; positivity
  have hp₁ : criticalInFraction P < 1 := by
    rw [hcrit, div_lt_one (by linarith)]
    linarith
  have ht_eq : criticalInFraction P / (moment P 1 0 * (1 - criticalInFraction P)) = t_crit := by
    rw [hcrit, hm10']
    dsimp [t_crit]
    have h1 : 5 * f₃ + 1 ≠ 0 := by linarith
    have hsub : 1 - (1 + f₃) / (5 * f₃ + 1) = 4 * f₃ / (5 * f₃ + 1) := by
      field_simp [h1]
      ring
    have hden : (1 + f₃) * (1 - (1 + f₃) / (5 * f₃ + 1)) ≠ 0 := by
      rw [hsub]
      positivity
    rw [div_eq_div_iff hden (by positivity), hsub]
    field_simp [h1]
  have hspot := spotFractions_eq_bounds_time h₁₀ heq hp₀ hp₁
  rw [ht_eq] at hspot
  have hrad :
      0 < moment P 1 1 +
        Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) := by
    rw [hm11, hsqrt]
    linarith
  refine ⟨hcrit, hcrit_gt, ht_gt, hspot.2.2.1, fun t ht hlt ↦ ?_, fun t hgt ↦ ?_⟩
  · have ht_crit_pos : 0 ≤ t_crit := hspot.1
    have hc_lt : inSpotFraction P t < criticalInFraction P := by
      rw [← hspot.2.2.1]
      exact strictMonoOn_inSpotFraction h₁₀ h₀₁ ht.le ht_crit_pos hlt
    exact giantWeakFraction_evolving_eq_zero_of_lt_in hP h₁₀ h₀₁ hrad ht hc_lt
  · have ht_pos : 0 < t := lt_trans (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) ht_gt) hgt
    have hc_gt : criticalInFraction P < inSpotFraction P t := by
      rw [← hspot.2.2.1]
      exact strictMonoOn_inSpotFraction h₁₀ h₀₁ hspot.1 ht_pos.le hgt
    exact ⟨ht_pos, giantWeakFraction_evolving_pos_of_gt_in hP h₁₀ h₀₁ hrad ht_pos hc_gt⟩

/-- Extreme postponement and total finite-time suppression of the mixed-vertex phase transition by
sinks or sources in `panelEPMF` (`(2, 0), (0, 2), (2, 2)`, `GWC.tex:541` panel e):
(1) along the sink-mixed boundary `f₂ = 0` (`f₃ > 0`), a finite-time giant weak component exists iff
`f₁ < 3 / 4` (for `3 / 4 ≤ f₁ < 1`, finite-time transition is eliminated completely even though
`molloyReedParam = 8 * f₃ > 0`);
(2) throughout the sink-dominated corner `4 / 5 ≤ f₁ < 1` (allowing strictly positive `f₁, f₂, f₃`)
and symmetrically throughout the source-dominated corner `4 / 5 ≤ f₂ < 1`, no finite-time giant
weak component occurs despite strictly positive undirected `molloyReedParam = 8 * f₃`. -/
theorem panelEPMF_sink_source_suppression :
    (∀ {f₁ f₃ : ℝ} (hf₁ : 0 ≤ f₁) (hf₃ : 0 < f₃) (hsum : f₁ + 0 + f₃ = 1),
      let P := panelEPMF hf₁ le_rfl hf₃.le hsum
      have h₁₀ : 0 < moment P 1 0 := by
        rw [(panelEPMF_moments hf₁ le_rfl hf₃.le hsum).2.1]; norm_num
      have h₀₁ : 0 < moment P 0 1 := by
        rw [(panelEPMF_moments hf₁ le_rfl hf₃.le hsum).2.2.1]; linarith
      (∃ t : ℝ, ∃ ht : 0 < t, 0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
        f₁ < 3 / 4) ∧
    (∀ {f₁ f₂ f₃ : ℝ} (hf₁ : 4 / 5 ≤ f₁) (hf₁_lt : f₁ < 1) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃)
      (hsum : f₁ + f₂ + f₃ = 1),
      let P := panelEPMF (by linarith) hf₂ hf₃ hsum
      have h₁₀ : 0 < moment P 1 0 := by
        rw [(panelEPMF_moments (by linarith) hf₂ hf₃ hsum).2.1]; linarith
      have h₀₁ : 0 < moment P 0 1 := by
        rw [(panelEPMF_moments (by linarith) hf₂ hf₃ hsum).2.2.1]; linarith
      (¬ ∃ t : ℝ, ∃ ht : 0 < t, 0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ∧
        (0 < f₃ → 0 < molloyReedParam (undirectedDegreePMF P))) ∧
    (∀ {f₁ f₂ f₃ : ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 4 / 5 ≤ f₂) (hf₂_lt : f₂ < 1) (hf₃ : 0 ≤ f₃)
      (hsum : f₁ + f₂ + f₃ = 1),
      let P := panelEPMF hf₁ (by linarith) hf₃ hsum
      have h₁₀ : 0 < moment P 1 0 := by
        rw [(panelEPMF_moments hf₁ (by linarith) hf₃ hsum).2.1]; linarith
      have h₀₁ : 0 < moment P 0 1 := by
        rw [(panelEPMF_moments hf₁ (by linarith) hf₃ hsum).2.2.1]; linarith
      (¬ ∃ t : ℝ, ∃ ht : 0 < t, 0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ∧
        (0 < f₃ → 0 < molloyReedParam (undirectedDegreePMF P))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f₁ f₃ hf₁ hf₃ hsum P h₁₀ h₀₁
    obtain ⟨hP, hm10, hm01, hm20, hm02, hm11⟩ := panelEPMF_moments hf₁ le_rfl hf₃.le hsum
    have hA2 : finiteTimeParamA2 P = 4 * f₁ * (3 - 4 * f₁) := by
      rw [finiteTimeParamA2_def, hm02, hm01, hm20, hm10, hm11]
      have hf3_eq : f₃ = 1 - f₁ := by linarith
      rw [hf3_eq]
      ring
    rw [← (finiteTimeTransition_iff hP h₁₀ h₀₁).1, (finiteTimeTransition_iff hP h₁₀ h₀₁).2]
    constructor
    · rintro (⟨hge, _⟩ | ⟨_, hA | h11_gt⟩)
      · rw [hm01, hm10] at hge
        by_contra! hnot
        linarith
      · rw [hA2] at hA
        by_contra! hnot
        have hnonpos : 4 * f₁ * (3 - 4 * f₁) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      · rw [hm11, hm10] at h11_gt
        have : 1 / 2 < f₃ := by linarith
        linarith
    · intro hlt
      refine Or.inr ⟨by rw [hm01, hm10]; linarith, ?_⟩
      rcases eq_or_lt_of_le hf₁ with rfl | hf₁_pos
      · right; rw [hm11, hm10]; linarith
      · left; rw [hA2]; exact mul_pos (by linarith) (by linarith)
  · intro f₁ f₂ f₃ hf₁ hf₁_lt hf₂ hf₃ hsum P h₁₀ h₀₁
    obtain ⟨hP, hm10, hm01, hm20, hm02, hm11⟩ := panelEPMF_moments (by linarith) hf₂ hf₃ hsum
    refine ⟨?_, fun hf₃_pos ↦ ?_⟩
    · rw [← (finiteTimeTransition_iff hP h₁₀ h₀₁).1, (finiteTimeTransition_iff hP h₁₀ h₀₁).2]
      have hA2_neg : finiteTimeParamA2 P < 0 := by
        rw [finiteTimeParamA2_def, hm02, hm01, hm20, hm10, hm11]
        have h1f2 : 2 * (1 - f₂) - 4 * f₃ = 2 * (f₁ - f₃) := by linarith
        have hf3_le : f₃ ≤ 1 / 5 := by linarith
        have hf1_sub : 3 / 5 ≤ f₁ - f₃ := by linarith
        have hsq : (6 / 5 : ℝ) ^ 2 ≤ (2 * (1 - f₂) - 4 * f₃) ^ 2 := by
          rw [h1f2]; nlinarith
        have hprod : (4 * (1 - f₁) - 2 * (1 - f₁)) * (4 * (1 - f₂) - 2 * (1 - f₂)) ≤
            4 / 5 := by
          have h1 : 4 * (1 - f₁) - 2 * (1 - f₁) ≤ 2 / 5 := by linarith
          have h2 : 4 * (1 - f₂) - 2 * (1 - f₂) ≤ 2 := by linarith
          nlinarith
        linarith
      rintro (⟨hge, _⟩ | ⟨_, hA | h11_gt⟩)
      · rw [hm01, hm10] at hge; linarith
      · linarith
      · rw [hm11, hm10] at h11_gt; linarith
    · rw [molloyReedParam_undirectedDegreePMF_panelEPMF]; linarith
  · intro f₁ f₂ f₃ hf₁ hf₂ hf₂_lt hf₃ hsum P h₁₀ h₀₁
    obtain ⟨hP, hm10, hm01, hm20, hm02, hm11⟩ := panelEPMF_moments hf₁ (by linarith) hf₃ hsum
    refine ⟨?_, fun hf₃_pos ↦ ?_⟩
    · rw [← (finiteTimeTransition_iff hP h₁₀ h₀₁).1, (finiteTimeTransition_iff hP h₁₀ h₀₁).2]
      have hA1_neg : finiteTimeParamA1 P < 0 := by
        rw [finiteTimeParamA1_def, hm02, hm01, hm20, hm10, hm11]
        have h1f1 : 2 * (1 - f₁) - 4 * f₃ = 2 * (f₂ - f₃) := by linarith
        have hf3_le : f₃ ≤ 1 / 5 := by linarith
        have hf2_sub : 3 / 5 ≤ f₂ - f₃ := by linarith
        have hsq : (6 / 5 : ℝ) ^ 2 ≤ (2 * (1 - f₁) - 4 * f₃) ^ 2 := by
          rw [h1f1]; nlinarith
        have hprod : (4 * (1 - f₁) - 2 * (1 - f₁)) * (4 * (1 - f₂) - 2 * (1 - f₂)) ≤
            4 / 5 := by
          have h1 : 4 * (1 - f₁) - 2 * (1 - f₁) ≤ 2 := by linarith
          have h2 : 4 * (1 - f₂) - 2 * (1 - f₂) ≤ 2 / 5 := by linarith
          nlinarith
        linarith
      rintro (⟨_, hA | h11_gt⟩ | ⟨hle, _⟩)
      · linarith
      · rw [hm11, hm01] at h11_gt; linarith
      · rw [hm01, hm10] at hle; linarith
    · rw [molloyReedParam_undirectedDegreePMF_panelEPMF]; linarith

private def panelHPoint (m : ℕ) : Fin 3 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩ => (4, 0)
  | ⟨_ + 2, _⟩ => (m, 0)

/-- Three-species distribution of `Bars.pdf` panel h on `(0, 2)`, `(4, 0)`, and `(m, 0)`
(`m = 4` printed top label; `m = 3` 3-in-arrow top glyph). -/
noncomputable def panelHPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (m : ℕ) :
    PMF (ℕ × ℕ) :=
  (PMF.ofFintype (panelGWeight f₁ f₂ f₃) (sum_panelGWeight hf₁ hf₂ hf₃ hsum)).map (panelHPoint m)

private lemma probMass_panelHPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (m a b : ℕ) :
    probMass (panelHPMF hf₁ hf₂ hf₃ hsum m) a b =
      (if (a, b) = (0, 2) then f₁ else 0) +
      (if (a, b) = (4, 0) then f₂ else 0) +
      (if (a, b) = (m, 0) then f₃ else 0) :=
  probMass_three_pts_map (panelHPoint m) hf₁ hf₂ hf₃ hsum a b

/-- Figure/text discrepancy in `GWC.tex:541` vs `Bars.pdf` panel h (`fig:bar`):
while `GWC.tex:541` cites panel h alongside mixed-vertex panels d-f, the drawn panel h plots
asymmetric `m = 3` left-edge intercepts (`(0, 2)` + `(3, 0)`) matching its 3-in-arrow top glyph
while printing top label `n_{max,3} = 4, k_{max,3} = 0` (`(4, 0)`), and both `m = 3` and
`m = 4` describe pure sink/source mixtures with `(0, 2)` and `(4, 0)`:
(1) `moment P 1 1 = 0` identically (no mixed vertices);
(2) pure top vertices `(4, 0)` and `(3, 0)` satisfy `moment 0 1 = 0` (cannot form a giant weak
component alone);
(3) throughout `0 < f₁ < 3 / 11` (near the top and bottom-right sink corners, `m = 3` or
`m = 4`), no finite-time giant weak component occurs, matching the black top corner of
`Bars.pdf` panel h and confirming `GWC.tex:539`. -/
theorem panelH_sink_source_discrepancy :
    (∀ (m : ℕ) {f₁ f₂ f₃ : ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃)
      (hsum : f₁ + f₂ + f₃ = 1),
      moment (panelHPMF hf₁ hf₂ hf₃ hsum m) 1 1 = 0) ∧
    (∀ m : ℕ, m = 3 ∨ m = 4 → moment (PMF.pure (m, 0)) 0 1 = 0) ∧
    (∀ (m : ℕ), m = 3 ∨ m = 4 →
      ∀ {f₁ f₂ f₃ : ℝ} (hf₁₀ : 0 < f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃)
        (hsum : f₁ + f₂ + f₃ = 1), f₁ < 3 / 11 →
        let P := panelHPMF hf₁₀.le hf₂ hf₃ hsum m
        ∃ h₁₀ : 0 < moment P 1 0, ∃ h₀₁ : 0 < moment P 0 1,
          ¬ ∃ t : ℝ, ∃ ht : 0 < t,
            0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m f₁ f₂ f₃ hf₁ hf₂ hf₃ hsum
    have h := (hasSecondMoments_of_three_pts (probMass_panelHPMF hf₁ hf₂ hf₃ hsum m)).2.2 1 1
    simpa using h
  · intro m _
    rw [moment_pure_pair]
    simp
  · intro m hm f₁ f₂ f₃ hf₁₀ hf₂ hf₃ hsum hf₁_lt P
    have h := hasSecondMoments_of_three_pts (probMass_panelHPMF hf₁₀.le hf₂ hf₃ hsum m)
    have hm10 : moment P 1 0 = 4 * f₂ + (m : ℝ) * f₃ := by
      have := h.2.2 1 0; dsimp [P]; rw [this]; simp
    have hm01 : moment P 0 1 = 2 * f₁ := by
      have := h.2.2 0 1; dsimp [P]; rw [this]; simp
    have hm20 : moment P 2 0 = 16 * f₂ + (m : ℝ) ^ 2 * f₃ := by
      have := h.2.2 2 0; dsimp [P]; rw [this]; norm_num
    have hm02 : moment P 0 2 = 4 * f₁ := by
      have := h.2.2 0 2; dsimp [P]; rw [this]; norm_num
    have hm11 : moment P 1 1 = 0 := by
      have := h.2.2 1 1; dsimp [P]; rw [this]; simp
    have hm_bounds : (3 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 - (m : ℝ) ≤ 12 := by
      rcases hm with rfl | rfl <;> norm_num
    have hm10_ge : 3 * (1 - f₁) ≤ moment P 1 0 := by
      rw [hm10]
      have : f₂ + f₃ = 1 - f₁ := by linarith
      nlinarith [hm_bounds.1]
    have hm20_le : moment P 2 0 - moment P 1 0 ≤ 12 * (1 - f₁) := by
      rw [hm20, hm10]
      have : f₂ + f₃ = 1 - f₁ := by linarith
      nlinarith [hm_bounds.2]
    have h10 : 0 < moment P 1 0 := by linarith
    have h01 : 0 < moment P 0 1 := by rw [hm01]; linarith
    refine ⟨h10, h01, no_finiteTimeTransition_sink_source_of_out_small h.2.1 h10 h01 hm11
      (by rw [hm01]; linarith) ?_⟩
    have h02_diff : moment P 0 2 - moment P 0 1 = 2 * f₁ := by rw [hm02, hm01]; ring
    have h20_nonneg : 0 ≤ moment P 2 0 - moment P 1 0 := by
      rw [hm20, hm10]
      have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by rcases hm with rfl | rfl <;> norm_num
      nlinarith
    have hprod_le : (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) ≤
        24 * f₁ * (1 - f₁) := by
      rw [h02_diff]
      nlinarith
    have hsq_ge : 9 * (1 - f₁) ^ 2 ≤ moment P 1 0 ^ 2 := by nlinarith
    have hstrict : 24 * f₁ * (1 - f₁) < 9 * (1 - f₁) ^ 2 := by
      have h1mf : 0 < 1 - f₁ := by linarith [hf₁_lt]
      have hlin : 24 * f₁ < 9 * (1 - f₁) := by linarith [hf₁_lt]
      nlinarith
    linarith

end Papers.arxiv_1607_03793
