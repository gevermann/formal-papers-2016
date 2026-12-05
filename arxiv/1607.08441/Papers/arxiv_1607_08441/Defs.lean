/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Jan Heiland, "Exponential
   Stability and Stabilization of Extended Linearizations via Continuous Updates of Riccati
   Based Feedback", arXiv:1607.08441 (v1), https://arxiv.org/abs/1607.08441, DOI:
   https://doi.org/10.1002/rnc.3949. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Core Definitions and Global Well-Posedness for Extended Linearizations

This module formalizes the foundational definitions, standing assumptions, and preliminary
well-posedness and Lipschitz lemmas for State-Dependent Coefficient (SDC) systems
$$\dot{\xi}(t) = A(\xi(t))\xi(t)$$
on finite-dimensional Euclidean spaces $\mathbb{R}^n$, together with the matrix exponential
stability class $\mathcal{S}_{K,\omega}$.

## Main declarations

- `Papers.arxiv_1607_08441.IsSDCSolOn`, `Papers.arxiv_1607_08441.IsSDCSolIcc`: global and
  finite-horizon solution predicates for autonomous SDC systems on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_1607_08441.IsUniformlyExpStableOn`,
  `Papers.arxiv_1607_08441.IsUniformlyExpStable`: uniform exponential stability on a subset
  `X` and globally on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_1607_08441.IsLipInvariantOn`,
  `Papers.arxiv_1607_08441.existsUnique_sdcSol_of_isLipInvariantOn`: global Lipschitz and
  forward-invariance assumption and global existence and uniqueness of SDC trajectories.
- `Papers.arxiv_1607_08441.IsUnifLipStableOn`,
  `Papers.arxiv_1607_08441.bddAbove_norm_sdcField`,
  `Papers.arxiv_1607_08441.lipschitzOnWith_sdcSol`: uniform Lipschitz and matrix-exponential
  decay on `X` and Lipschitz continuity of solution trajectories.
- `Papers.arxiv_1607_08441.IsInClassSKLMOX`, `Papers.arxiv_1607_08441.IsInClassSKLMOT`,
  `Papers.arxiv_1607_08441.IsInClassSKO`: matrix-valued function classes
  $\mathcal{S}_{(K,L,M,\omega;X)}$ and $\mathcal{S}_{(K,L,M_T,\omega;X_{[0,T]})}$ and matrix
  stability class $\mathcal{S}_{K,\omega}$.

## Source correspondence

- Compiled source: `arXiv:1607.08441v1` (`chapters/stabexlin.tex`, `chapters/stabsdrefb.tex`):
  - Definition 2.1 (Eq. (6)): `IsUniformlyExpStableOn`, `IsUniformlyExpStable`.
  - Assumption 2.2 and Lemma 2.3: `IsLipInvariantOn`, `existsUnique_sdcSol_of_isLipInvariantOn`.
  - Assumption 2.4 (Eqs. (7)–(8)) and Lemma 2.5 (Eq. (9)): `IsUnifLipStableOn`,
    `bddAbove_norm_sdcField`, `lipschitzOnWith_sdcSol`.
  - Definition 2.6 and its Section 3 finite-horizon extension: `IsInClassSKLMOX`,
    `IsInClassSKLMOT`.
  - Definition 4.1: `IsInClassSKO`.

## Formalization notes

- In Definition 2.1, the global statement writes `x_0 \in \mathbb R` as a minor notational slip
  for `x_0 \in \mathbb R^n` (as confirmed by `X \subset \mathbb R^n` in the second sentence);
  formalized on `EuclideanSpace ℝ (Fin n)`.
- In the Section 3 finite-horizon extension of Definition 2.6, the class notation prints subscript
  `X_T` while the prose defines `M_T` over the trajectory tube `X_{[0,T]}`; `IsInClassSKLMOT` is
  parameterized by the tube set `X_{[0,T]}`.
-/

public section

namespace Papers.arxiv_1607_08441

open Filter Metric Set
open scoped Matrix.Norms.L2Operator Topology

section SDCSystem

variable {n : ℕ}

/-- An `ℝ`-indexed curve `ξ : ℝ → EuclideanSpace ℝ (Fin n)` is a global forward solution of the
autonomous state-dependent coefficient (SDC) system `ξ'(t) = A (ξ t) ξ t` on `[0, ∞)` if it is
continuous on `[0, ∞)` and has derivative `Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t)`
within `[0, ∞)` at every `t ≥ 0`. -/
def IsSDCSolOn (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn ξ (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t)) (Ici 0) t

/-- Unfolding lemma for `IsSDCSolOn`. -/
theorem isSDCSolOn_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSDCSolOn A ξ ↔ ContinuousOn ξ (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t)) (Ici 0) t :=
  Iff.rfl

/-- An `ℝ`-indexed curve `ξ : ℝ → EuclideanSpace ℝ (Fin n)` is a finite-horizon solution of the
SDC system `ξ'(t) = A (ξ t) ξ t` on `[0, T]` if it is continuous on `[0, T]` and has derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t)` within `[0, T]` at every `t ∈ [0, T]`. -/
def IsSDCSolIcc (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn ξ (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t)) (Icc 0 T) t

/-- Unfolding lemma for `IsSDCSolIcc`. -/
theorem isSDCSolIcc_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSDCSolIcc A T ξ ↔ ContinuousOn ξ (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t)) (Icc 0 T) t :=
  Iff.rfl

/-- Restriction of a global forward SDC solution on `[0, ∞)` to `[0, T]` is a finite-horizon SDC
solution on `[0, T]`. -/
theorem IsSDCSolOn.toIcc {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) {T : ℝ} :
    IsSDCSolIcc A T ξ :=
  ⟨hξ.1.mono Icc_subset_Ici_self, fun t ht ↦ (hξ.2 t ht.1).mono Icc_subset_Ici_self⟩

/-- The SDC system `ξ'(t) = A (ξ t) ξ t` is uniformly exponentially stable on `X` if there exist
`K > 0` and `ω > 0` such that every global forward solution `ξ` starting at `ξ 0 ∈ X` satisfies
`‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖` for all `t ≥ 0`. -/
def IsUniformlyExpStableOn (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ K > (0 : ℝ), ∃ ω > (0 : ℝ),
    ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X →
      ∀ t ≥ (0 : ℝ), ‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖

/-- Unfolding lemma for `IsUniformlyExpStableOn`. -/
theorem isUniformlyExpStableOn_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyExpStableOn A X ↔ ∃ K > (0 : ℝ), ∃ ω > (0 : ℝ),
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X →
        ∀ t ≥ (0 : ℝ), ‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ :=
  Iff.rfl

/-- The SDC system `ξ'(t) = A (ξ t) ξ t` is globally uniformly exponentially stable if it is
uniformly exponentially stable on `Set.univ`. -/
def IsUniformlyExpStable (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUniformlyExpStableOn A Set.univ

/-- Unfolding lemma for `IsUniformlyExpStable`. -/
theorem isUniformlyExpStable_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyExpStable A ↔ ∃ K > (0 : ℝ), ∃ ω > (0 : ℝ),
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ →
        ∀ t ≥ (0 : ℝ), ‖ξ t‖ ≤ K * Real.exp (-ω * t) * ‖ξ 0‖ := by
  simp [IsUniformlyExpStable, isUniformlyExpStableOn_def]

/-- Standing global Lipschitz and bounded forward-invariance assumption on `(A, X)`:
(1) `A` is globally Lipschitz continuous with respect to the Euclidean `ℓ²` operator norm, and
(2) `X` is bounded and positively invariant under all finite-horizon SDC trajectories starting in
`X`. -/
structure IsLipInvariantOn (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  lipschitz : ∃ L : NNReal, LipschitzWith L A
  isBounded : Bornology.IsBounded X
  invariant : ∀ T > (0 : ℝ), ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
    IsSDCSolIcc A T ξ → ξ 0 ∈ X → ∀ t ∈ Icc (0 : ℝ) T, ξ t ∈ X

/-- Any global forward SDC solution under `IsLipInvariantOn` remains in `X` for all `t ≥ 0`. -/
theorem IsLipInvariantOn.mem_of_isSDCSolOn
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (h : IsLipInvariantOn A X)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) (hx₀ : ξ 0 ∈ X)
    {t : ℝ} (ht : 0 ≤ t) : ξ t ∈ X := by
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  exact h.invariant T hT ξ hξ.toIcc hx₀ t ⟨ht, le_max_left t 1⟩

private lemma lipschitzOnWith_sdcField
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {LA : NNReal} (hA : LipschitzWith LA A) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x)
      (closedBall 0 R) := by
  let C : ℝ := ‖A 0‖ + (LA : ℝ) * R + 1
  have hC : 0 ≤ C := by positivity
  let L : NNReal := ⟨(LA : ℝ) * R + C, by positivity⟩
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  have hAy : ‖A y‖ ≤ C := by
    have h1 : ‖A y‖ - ‖A 0‖ ≤ dist (A y) (A 0) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    have h2 : dist (A y) (A 0) ≤ (LA : ℝ) * ‖y‖ := by
      simpa [dist_zero_right] using hA.dist_le_mul y 0
    have h3 : (LA : ℝ) * ‖y‖ ≤ (LA : ℝ) * R := mul_le_mul_of_nonneg_left hy LA.coe_nonneg
    linarith
  have hsplit :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x - Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y) := by
    ext i
    simp
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x‖ ≤ (LA : ℝ) * R * ‖x - y‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y)‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x - A y‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ ((LA : ℝ) * ‖x - y‖) * R := by
        gcongr
        simpa [dist_eq_norm] using hA.dist_le_mul x y
      _ = (LA : ℝ) * R * ‖x - y‖ := by ring
  have hterm2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖ ≤ C * ‖x - y‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)‖ * ‖x - y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A y‖ * ‖x - y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ C * ‖x - y‖ := by gcongr
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖ := norm_add_le _ _
    _ ≤ (LA : ℝ) * R * ‖x - y‖ + C * ‖x - y‖ := add_le_add hterm1 hterm2
    _ = ((L : NNReal) : ℝ) * dist x y := by
      simp only [L, dist_eq_norm]
      rw [← add_mul]
      rfl

/-- Under `IsLipInvariantOn A X`, for every initial state `x₀ ∈ X` there exists a unique global
forward SDC solution `ξ` on `[0, ∞)` (uniqueness understood on `[0, ∞)` via `Set.EqOn`). -/
theorem existsUnique_sdcSol_of_isLipInvariantOn
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (h : IsLipInvariantOn A X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    (∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ ∧ ξ 0 = x₀) ∧
      (∀ ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ (Fin n),
        IsSDCSolOn A ξ₁ → ξ₁ 0 = x₀ → IsSDCSolOn A ξ₂ → ξ₂ 0 = x₀ → EqOn ξ₁ ξ₂ (Ici 0)) := by
  obtain ⟨LA, hLA⟩ := h.lipschitz
  obtain ⟨R₀, hR₀⟩ := h.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hXR : X ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x
  obtain ⟨Lv, hLv⟩ := lipschitzOnWith_sdcField hLA (by positivity : 0 ≤ R + 1)
  have hv_lip : LipschitzWith (Lv * 2) (v ∘ TauCeti.radialRetraction (R + 1)) :=
    hLv.comp_radialRetraction (by positivity)
  let ξ : ℝ → EuclideanSpace ℝ (Fin n) :=
    ODE.globalSolution (v ∘ TauCeti.radialRetraction (R + 1)) hv_lip x₀
  have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ (v (TauCeti.radialRetraction (R + 1) (ξ t))) t :=
    ODE.hasDerivAt_globalSolution (v ∘ TauCeti.radialRetraction (R + 1)) hv_lip x₀
  have hξ_cont : Continuous ξ := continuous_iff_continuousAt.2 fun t ↦ (hξ_deriv t).continuousAt
  have hξ_zero : ξ 0 = x₀ :=
    ODE.globalSolution_zero (v ∘ TauCeti.radialRetraction (R + 1)) hv_lip x₀
  have hξ_ball : ∀ t ≥ (0 : ℝ), ξ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad_nn, ht_bad_out⟩ := hnot
    rw [mem_closedBall_zero_iff, not_le] at ht_bad_out
    let S : Set ℝ := { s : ℝ | 0 ≤ s ∧ R < ‖ξ s‖ }
    have hS_ne : S.Nonempty := ⟨t_bad, ht_bad_nn, ht_bad_out⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_nn : 0 ≤ t₁ := le_csInf hS_ne fun s hs ↦ hs.1
    have ht₁_norm : ‖ξ t₁‖ ≤ R := by
      by_contra hgt
      rw [not_le] at hgt
      have hpos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁_nn with h0 | hpos
        · have hx0_norm : ‖ξ 0‖ ≤ R := by
            rw [hξ_zero]
            exact mem_closedBall_zero_iff.1 (hXR hx₀)
          linarith [h0 ▸ hgt]
        · exact hpos
      have hev : ∀ᶠ s in 𝓝 t₁, 0 ≤ s ∧ R < ‖ξ s‖ :=
        Filter.Eventually.and (Ici_mem_nhds hpos)
          (hξ_cont.norm.continuousAt.eventually (Ioi_mem_nhds hgt))
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1 hev
      have hmem : t₁ - ε / 2 ∈ S := hε (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hε_pos]
        norm_num
        linarith)
      linarith [csInf_le hS_bdd hmem]
    have hlt_R1 : ‖ξ t₁‖ < R + 1 := lt_of_le_of_lt ht₁_norm (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hξ_cont.norm.continuousAt
      ((R + 1 - ‖ξ t₁‖) / 2) (by linarith)
    let T : ℝ := t₁ + δ / 2
    have hT_pos : 0 < T := by
      simp only [T]
      positivity
    have hle_R1 : ∀ s ∈ Icc (0 : ℝ) T, ‖ξ s‖ ≤ R + 1 := by
      intro s hs
      rcases le_or_gt s t₁ with hst₁ | ht₁s
      · by_cases hs_mem : s ∈ S
        · have : t₁ ≤ s := csInf_le hS_bdd hs_mem
          have : s = t₁ := le_antisymm hst₁ this
          rw [this]
          linarith
        · simp only [S, mem_ofPred_eq, not_and, not_lt] at hs_mem
          linarith [hs_mem hs.1]
      · have hs2 : s ≤ t₁ + δ / 2 := hs.2
        have hdist_s : dist s t₁ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht₁s)]
          linarith [half_lt_self hδ_pos]
        have hnorm_diff := hδ hdist_s
        rw [Real.dist_eq] at hnorm_diff
        linarith [le_abs_self (‖ξ s‖ - ‖ξ t₁‖)]
    have hξ_icc : IsSDCSolIcc A T ξ := by
      refine ⟨hξ_cont.continuousOn, fun s hs ↦ ?_⟩
      have hret : TauCeti.radialRetraction (R + 1) (ξ s) = ξ s :=
        TauCeti.radialRetraction_of_norm_le (hle_R1 s hs)
      have hd := (hξ_deriv s).hasDerivWithinAt (s := Icc 0 T)
      rwa [hret] at hd
    have hξ_in_X : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X :=
      h.invariant T hT_pos ξ hξ_icc (hξ_zero ▸ hx₀)
    have hnot_in_S : ∀ s ∈ Icc (0 : ℝ) T, s ∉ S := by
      intro s hs hsS
      have hs_norm : ‖ξ s‖ ≤ R := mem_closedBall_zero_iff.1 (hXR (hξ_in_X s hs))
      linarith [hsS.2]
    obtain ⟨w, hwS, hw_lt⟩ := exists_lt_of_csInf_lt hS_ne (by
      simp only [T]
      linarith : t₁ < T)
    exact hnot_in_S w ⟨hwS.1, le_of_lt hw_lt⟩ hwS
  have hξ_sol : IsSDCSolOn A ξ := by
    refine ⟨hξ_cont.continuousOn, fun t ht ↦ ?_⟩
    have hnorm : ‖ξ t‖ ≤ R + 1 :=
      le_trans (mem_closedBall_zero_iff.1 (hξ_ball t ht)) (by linarith)
    have hret : TauCeti.radialRetraction (R + 1) (ξ t) = ξ t :=
      TauCeti.radialRetraction_of_norm_le hnorm
    have hd := (hξ_deriv t).hasDerivWithinAt (s := Ici 0)
    rwa [hret] at hd
  refine ⟨⟨ξ, hξ_sol, hξ_zero⟩, fun ξ₁ ξ₂ hξ₁ h1₀ hξ₂ h2₀ t ht ↦ ?_⟩
  let T : ℝ := max t 1
  have h1_ball : ∀ s ∈ Icc (0 : ℝ) T, ξ₁ s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro s hs
    have hsX := h.invariant T (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
      ξ₁ hξ₁.toIcc (h1₀ ▸ hx₀) s hs
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 (hXR hsX)]
  have h2_ball : ∀ s ∈ Icc (0 : ℝ) T, ξ₂ s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro s hs
    have hsX := h.invariant T (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
      ξ₂ hξ₂.toIcc (h2₀ ▸ hx₀) s hs
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 (hXR hsX)]
  have hLv_ball : LipschitzOnWith Lv v (ball 0 (R + 1)) := hLv.mono ball_subset_closedBall
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ y ↦ v y) (s := fun _ ↦ ball 0 (R + 1)) (a := (0 : ℝ)) (b := T)
    (fun _ _ ↦ hLv_ball) hξ₁.toIcc.1
    (fun s hs ↦ (hξ₁.2 s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs ↦ h1_ball s (Ico_subset_Icc_self hs)) hξ₂.toIcc.1
    (fun s hs ↦ (hξ₂.2 s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs ↦ h2_ball s (Ico_subset_Icc_self hs)) (h1₀.trans h2₀.symm)
    ⟨ht, le_max_left t 1⟩

/-- Uniform Lipschitz continuity and uniform matrix-exponential stability of `A` on `X`:
there exist `K > 0`, `L ≥ 0`, and `ω > 0` such that `‖A x - A y‖ ≤ L * ‖x - y‖` for all
`x, y ∈ X` and `‖NormedSpace.exp (s • A x)‖ ≤ K * Real.exp (-ω * s)` for all `x ∈ X` and
`s > 0`. -/
structure IsUnifLipStableOn (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K L ω : ℝ) : Prop where
  K_pos : 0 < K
  L_nonneg : 0 ≤ L
  ω_pos : 0 < ω
  lipOn : ∀ x ∈ X, ∀ y ∈ X, ‖A x - A y‖ ≤ L * ‖x - y‖
  expBound : ∀ x ∈ X, ∀ s > (0 : ℝ),
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    ‖NormedSpace.exp (s • A x)‖ ≤ K * Real.exp (-ω * s)

/-- Under `IsUnifLipStableOn` and boundedness of `X`, the vector field norm
`x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖` is bounded above on `X`. -/
theorem bddAbove_norm_sdcField
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L ω : ℝ}
    (hX : Bornology.IsBounded X) (hA : IsUnifLipStableOn A X K L ω) :
    BddAbove
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X) := by
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨R, hR⟩ := hX.subset_closedBall 0
    let R₀ : ℝ := max R 0
    have hXR₀ : X ⊆ closedBall 0 R₀ := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
    refine ⟨(‖A x₀‖ + L * (R₀ + ‖x₀‖)) * R₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hXR₀ hx)
    have hAx_norm : ‖A x‖ ≤ ‖A x₀‖ + L * (R₀ + ‖x₀‖) := by
      have h1 : ‖A x‖ - ‖A x₀‖ ≤ ‖A x - A x₀‖ := norm_sub_norm_le _ _
      have h2 : ‖A x - A x₀‖ ≤ L * ‖x - x₀‖ := hA.lipOn x hx x₀ hx₀
      have h3 : ‖x - x₀‖ ≤ R₀ + ‖x₀‖ := (norm_sub_le x x₀).trans (add_le_add hx_norm le_rfl)
      have h4 : L * ‖x - x₀‖ ≤ L * (R₀ + ‖x₀‖) := mul_le_mul_of_nonneg_left h3 hA.L_nonneg
      linarith
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (‖A x₀‖ + L * (R₀ + ‖x₀‖)) * R₀ := by
        exact mul_le_mul hAx_norm hx_norm (norm_nonneg x)
          (add_nonneg (norm_nonneg _) (mul_nonneg hA.L_nonneg (add_nonneg (le_max_right R 0)
            (norm_nonneg _))))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty]
    exact bddAbove_empty

/-- Any trajectory staying in `X` where `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M` is
`M`-Lipschitz on `[0, T]`. -/
theorem lipschitzOnWith_sdcSol_Icc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {T M : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ)
    (hmem : ∀ t ∈ Icc (0 : ℝ) T, ξ t ∈ X)
    (hbound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M) :
    ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, ‖ξ t₂ - ξ t₁‖ ≤ M * |t₂ - t₁| := by
  intro t₁ ht₁ t₂ ht₂
  have hmv := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hξ.2 (fun t ht ↦ hbound (ξ t) (hmem t ht)) ht₁ ht₂
  simpa [Real.norm_eq_abs, mul_comm] using hmv

/-- Any global forward SDC solution under `IsLipInvariantOn` and `IsUnifLipStableOn` is globally
Lipschitz on `[0, ∞)` with constant
`M = sSup ((fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)`. -/
theorem lipschitzOnWith_sdcSol
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L ω : ℝ}
    (hinv : IsLipInvariantOn A X) (hA : IsUnifLipStableOn A X K L ω)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) (hx₀ : ξ 0 ∈ X) :
    let M : ℝ := sSup
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X)
    0 ≤ M ∧ ∀ t₁ ∈ Ici (0 : ℝ), ∀ t₂ ∈ Ici (0 : ℝ), ‖ξ t₂ - ξ t₁‖ ≤ M * |t₂ - t₁| := by
  intro M
  have hbdd : BddAbove
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' X) :=
    bddAbove_norm_sdcField hinv.isBounded hA
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg _) (le_csSup hbdd ⟨ξ 0, hx₀, rfl⟩)
  refine ⟨hM_nn, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  let T : ℝ := max (max t₁ t₂) 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  exact lipschitzOnWith_sdcSol_Icc hξ.toIcc
    (fun t ht ↦ hinv.invariant T hT ξ hξ.toIcc hx₀ t ht)
    (fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩)
    t₁ ⟨ht₁, le_trans (le_max_left t₁ t₂) (le_max_left _ 1)⟩
    t₂ ⟨ht₂, le_trans (le_max_right t₁ t₂) (le_max_left _ 1)⟩

/-- Class $\mathcal{S}_{(K, L, M, \omega; X)}$ of SDC matrices `A` satisfying
`IsLipInvariantOn A X`, `IsUnifLipStableOn A X K L ω`, and
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M` for all `x ∈ X`. -/
structure IsInClassSKLMOX (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (K L M ω : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  lipInv : IsLipInvariantOn A X
  unifStab : IsUnifLipStableOn A X K L ω
  fieldBound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M

/-- Finite-horizon class $\mathcal{S}_{(K, L, M_T, \omega; X_{[0,T]})}$ of state-dependent
coefficient matrices `A` that are globally Lipschitz on Euclidean space and satisfy
`IsUnifLipStableOn A X K L ω` and `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M_T` on a bounded
domain `X` (taken to be the trajectory tube `X_{[0,T]}`). -/
structure IsInClassSKLMOT (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (K L M_T ω : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  lipschitz : ∃ L₀ : NNReal, LipschitzWith L₀ A
  isBounded : Bornology.IsBounded X
  unifStab : IsUnifLipStableOn A X K L ω
  fieldBound : ∀ x ∈ X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M_T

/-- Every element of the global class `IsInClassSKLMOX A K L M ω X` belongs to the finite-horizon
class `IsInClassSKLMOT A K L M ω X`. -/
theorem IsInClassSKLMOX.toSKLMOT
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {K L M ω : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsInClassSKLMOX A K L M ω X) :
    IsInClassSKLMOT A K L M ω X where
  lipschitz := h.lipInv.lipschitz
  isBounded := h.lipInv.isBounded
  unifStab := h.unifStab
  fieldBound := h.fieldBound

/-- Matrix exponential stability class $\mathcal{S}_{K,\omega}$: a square matrix `A` belongs to
$\mathcal{S}_{K,\omega}$ if `‖NormedSpace.exp (τ • A)‖ ≤ K * Real.exp (-ω * τ)` for all `τ > 0`
with respect to the Euclidean `ℓ²` operator norm. -/
def IsInClassSKO (A : Matrix (Fin n) (Fin n) ℝ) (K ω : ℝ) : Prop :=
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  ∀ τ > (0 : ℝ), ‖NormedSpace.exp (τ • A)‖ ≤ K * Real.exp (-ω * τ)

/-- Unfolding lemma for `IsInClassSKO`. -/
theorem isInClassSKO_def (A : Matrix (Fin n) (Fin n) ℝ) (K ω : ℝ) :
    IsInClassSKO A K ω ↔
      let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
      ∀ τ > (0 : ℝ), ‖NormedSpace.exp (τ • A)‖ ≤ K * Real.exp (-ω * τ) :=
  Iff.rfl

/-- By right-continuity at `τ = 0`, any matrix in `IsInClassSKO A K ω` also satisfies the
exponential bound at `τ = 0`, i.e., for all `τ ≥ 0`. -/
theorem IsInClassSKO.exp_norm_le_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hA : IsInClassSKO A K ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    ‖NormedSpace.exp (τ • A)‖ ≤ K * Real.exp (-ω * τ) := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp only [zero_smul, NormedSpace.exp_zero]
    rw [mul_zero, Real.exp_zero, mul_one]
    have hexp_cont : Continuous (NormedSpace.exp :
        Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
      continuous_iff_continuousAt.2 fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    have hcont : Continuous fun t : ℝ ↦ ‖NormedSpace.exp (t • A)‖ :=
      (hexp_cont.comp (continuous_id.smul continuous_const)).norm
    have ht1 : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp (t • A)‖) (𝓝[>] 0)
        (𝓝 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖) := by
      have h0 := (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      simpa using h0
    have hkr : Continuous fun t : ℝ ↦ K * Real.exp (-ω * t) := by fun_prop
    have ht2 : Tendsto (fun t : ℝ ↦ K * Real.exp (-ω * t)) (𝓝[>] 0) (𝓝 K) := by
      have h0 := (hkr.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      simpa using h0
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-ω * t) :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ hA t ht
    exact le_of_tendsto_of_tendsto ht1 ht2 hev
  · exact hA τ hpos

end SDCSystem

end Papers.arxiv_1607_08441
