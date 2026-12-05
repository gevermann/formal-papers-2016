module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouassim Bara, Seddik Djouadi, Judy Day,
   Suzanne Lenhart, "Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$
   Type Objectives", arXiv:1610.06655, https://arxiv.org/abs/1610.06655. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_06655.L1Objective
public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Regularity and Smooth Cutoff Embedding for `L¹` Optimal Control

Smooth compactly supported extension of the four-state immune response ODE system and running
cost on `EuclideanSpace ℝ (Fin 5)` satisfying `Dynamics.IsRegularControlField`, together with
explicit forward-time state upper bounds and the negative safety margin on `IsSafeImmuneState`.

## Main declarations

- `Papers.«arxiv-1610.06655».controlOfPair`: embeds bounded therapeutic doses
  `[0, N_max] × [0, C_a_max]` into `Fin 2 → ℝ`.
- `Papers.«arxiv-1610.06655».stateUpperBounds`, `Papers.«arxiv-1610.06655».safeMargin`: explicit
  a priori forward-time state upper bounds and negative safety margin on `IsSafeImmuneState`.
- `Papers.«arxiv-1610.06655».boxCutoff`, `Papers.«arxiv-1610.06655».safeBox`: smooth bump cutoff
  equal to `1` on `[0, M_vec 0] × ⋯ × [0, M_vec 3]` and supported inside `safeBox`.
- `Papers.«arxiv-1610.06655».augImmuneField`,
  `Papers.«arxiv-1610.06655».isRegularControlField_augImmuneField`: smooth cutoff-modified
  augmented vector field on `EuclideanSpace ℝ (Fin 5)` meeting `Dynamics.IsRegularControlField`.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 4.1 (`Theorem 1`, lines 389–460): smooth state-space cutoff embedding on
  `EuclideanSpace ℝ (Fin 5)` for applying `Dynamics.pontryagin_maximum_principle_fixedHorizon`.
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-! ### Bounded control embedding, state bounds, and smooth cutoff -/

/-- Embed a bounded therapeutic dose pair `(u_p, u_a) ∈ [0, N_max] × [0, C_a_max]` into
`Fin 2 → ℝ`. -/
def controlOfPair {N_max C_a_max : ℝ}
    (v : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) : Fin 2 → ℝ
  | 0 => v.1.1
  | 1 => v.2.1

@[simp, grind =]
lemma controlOfPair_zero {N_max C_a_max : ℝ}
    (v : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) :
    controlOfPair v 0 = v.1.1 := by rfl

@[simp, grind =]
lemma controlOfPair_one {N_max C_a_max : ℝ}
    (v : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) :
    controlOfPair v 1 = v.2.1 := by rfl

lemma continuous_controlOfPair {N_max C_a_max : ℝ} :
    Continuous (@controlOfPair N_max C_a_max) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

/-- Explicit a priori upper bounds on `(P, N, D, C_a)` over `[0, t_f]` under bounded controls
`(u_p, u_a) ∈ [0, N_max] × [0, C_a_max]`. -/
def stateUpperBounds (θ : ImmuneParams) (x₀ : Fin 4 → ℝ)
    (t_f N_max C_a_max : ℝ) : Fin 4 → ℝ
  | 0 => (x₀ 0 + 1) * Real.exp (θ.k_pg * t_f)
  | 1 => x₀ 1 + (θ.s_nr + N_max) * t_f + 1
  | 2 => x₀ 2 + θ.k_dn * t_f + 1
  | 3 => x₀ 3 + (θ.s_c + θ.k_cn + C_a_max) * t_f + 1

lemma stateUpperBounds_zero (θ : ImmuneParams) (x₀ : Fin 4 → ℝ) (t_f N_max C_a_max : ℝ) :
    stateUpperBounds θ x₀ t_f N_max C_a_max 0 = (x₀ 0 + 1) * Real.exp (θ.k_pg * t_f) := by rfl

lemma stateUpperBounds_one (θ : ImmuneParams) (x₀ : Fin 4 → ℝ) (t_f N_max C_a_max : ℝ) :
    stateUpperBounds θ x₀ t_f N_max C_a_max 1 = x₀ 1 + (θ.s_nr + N_max) * t_f + 1 := by rfl

lemma stateUpperBounds_two (θ : ImmuneParams) (x₀ : Fin 4 → ℝ) (t_f N_max C_a_max : ℝ) :
    stateUpperBounds θ x₀ t_f N_max C_a_max 2 = x₀ 2 + θ.k_dn * t_f + 1 := by rfl

lemma stateUpperBounds_three (θ : ImmuneParams) (x₀ : Fin 4 → ℝ) (t_f N_max C_a_max : ℝ) :
    stateUpperBounds θ x₀ t_f N_max C_a_max 3 =
      x₀ 3 + (θ.s_c + θ.k_cn + C_a_max) * t_f + 1 := by rfl

lemma stateUpperBounds_pos (θ : ImmuneParams) {x₀ : Fin 4 → ℝ}
    (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i) {t_f N_max C_a_max : ℝ}
    (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max) (i : Fin 4) :
    0 < stateUpperBounds θ x₀ t_f N_max C_a_max i := by
  have hx0 := hx₀ 0; have hx1 := hx₀ 1; have hx2 := hx₀ 2; have hx3 := hx₀ 3
  have hkpg := θ.k_pg_pos.le; have hsnr := θ.s_nr_pos.le
  have hkdn := θ.k_dn_pos.le; have hsc := θ.s_c_pos.le; have hkcn := θ.k_cn_pos.le
  match i with
  | 0 => rw [stateUpperBounds_zero]; positivity
  | 1 => rw [stateUpperBounds_one]; positivity
  | 2 => rw [stateUpperBounds_two]; positivity
  | 3 => rw [stateUpperBounds_three]; positivity

lemma stateUpperBounds_mono (θ : ImmuneParams) {x₀ : Fin 4 → ℝ}
    (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i) {t₁ t₂ N_max C_a_max : ℝ}
    (ht : t₁ ≤ t₂) (hN : 0 ≤ N_max) (hCa : 0 ≤ C_a_max) (i : Fin 4) :
    stateUpperBounds θ x₀ t₁ N_max C_a_max i ≤ stateUpperBounds θ x₀ t₂ N_max C_a_max i := by
  have hx00 : 0 ≤ x₀ 0 + 1 := by linarith [hx₀ 0]
  have hkpg := θ.k_pg_pos.le; have hsnr := θ.s_nr_pos.le; have hkdn := θ.k_dn_pos.le
  have hsc := θ.s_c_pos.le; have hkcn := θ.k_cn_pos.le
  match i with
  | 0 =>
    rw [stateUpperBounds_zero, stateUpperBounds_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hkpg)) hx00
  | 1 => rw [stateUpperBounds_one, stateUpperBounds_one]; gcongr
  | 2 => rw [stateUpperBounds_two, stateUpperBounds_two]; gcongr
  | 3 => rw [stateUpperBounds_three, stateUpperBounds_three]; gcongr

/-- Positive safety margin `δ > 0` below zero on which every state `y ≥ -δ` remains inside
`IsSafeImmuneState θ`. -/
def safeMargin (θ : ImmuneParams) : ℝ :=
  let ρ := θ.toReducedParams
  min (θ.mu_m / (2 * θ.k_mp))
    (min (ρ.o / (2 * (ρ.k + ρ.l + ρ.m + 1))) (ρ.g / (2 * (ρ.g + ρ.w + 1))))

lemma safeMargin_pos (θ : ImmuneParams) : 0 < safeMargin θ := by
  rw [safeMargin]
  have hmum := θ.mu_m_pos; have hkmp := θ.k_mp_pos
  have hc := θ.c_inf_pos; have hnr := θ.mu_nr_pos; have hnp := θ.k_np_pos.le
  have hnn := θ.k_nn_pos.le; have hnd := θ.k_nd_pos.le; have hcnd := θ.k_cnd_pos.le
  rw [θ.toReducedParams_o, θ.toReducedParams_k, θ.toReducedParams_l, θ.toReducedParams_m,
    θ.toReducedParams_g, θ.toReducedParams_w]
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma isSafeImmuneState_of_neg_margin_le (θ : ImmuneParams) {y : Fin 4 → ℝ}
    (hy : ∀ i : Fin 4, -safeMargin θ ≤ y i) : IsSafeImmuneState θ y := by
  rw [isSafeImmuneState_iff]
  set δ := safeMargin θ
  have hδ1 : δ ≤ θ.mu_m / (2 * θ.k_mp) := min_le_left _ _
  have hδ2 : δ ≤ θ.toReducedParams.o / (2 * (θ.toReducedParams.k +
      θ.toReducedParams.l + θ.toReducedParams.m + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ θ.toReducedParams.g / (2 * (θ.toReducedParams.g + θ.toReducedParams.w + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmum := θ.mu_m_pos; have hkmp := θ.k_mp_pos
  have hc := θ.c_inf_pos; have hnr := θ.mu_nr_pos; have hnp := θ.k_np_pos.le
  have hnn := θ.k_nn_pos.le; have hnd := θ.k_nd_pos.le; have hcnd := θ.k_cnd_pos.le
  have hg : 0 < θ.toReducedParams.g := by rw [θ.toReducedParams_g]; positivity
  have ho : 0 < θ.toReducedParams.o := by rw [θ.toReducedParams_o]; positivity
  have hk : 0 ≤ θ.toReducedParams.k := by rw [θ.toReducedParams_k]; positivity
  have hl : 0 ≤ θ.toReducedParams.l := by rw [θ.toReducedParams_l]; positivity
  have hm : 0 ≤ θ.toReducedParams.m := by rw [θ.toReducedParams_m]; positivity
  have hn : 0 ≤ θ.toReducedParams.n := by rw [θ.toReducedParams_n]; exact hnr.le
  have hw : 0 ≤ θ.toReducedParams.w := by rw [θ.toReducedParams_w]; positivity
  have hδ_pos := safeMargin_pos θ
  refine ⟨?_, ?_, ?_⟩
  · have hmul : 2 * θ.k_mp * δ ≤ θ.mu_m := (le_div_iff₀' (by positivity)).mp hδ1
    nlinarith [hy 0]
  · have hmul : 2 * (θ.toReducedParams.k + θ.toReducedParams.l + θ.toReducedParams.m + 1) * δ ≤
        θ.toReducedParams.o := (le_div_iff₀' (by positivity)).mp hδ2
    have hsq : 0 ≤ θ.toReducedParams.n * y 3 ^ 2 := by positivity
    nlinarith [hy 0, hy 1, hy 2]
  · have hmul : 2 * (θ.toReducedParams.g + θ.toReducedParams.w + 1) * δ ≤
        θ.toReducedParams.g := (le_div_iff₀' (by positivity)).mp hδ3
    have hsq : 0 ≤ y 3 ^ 2 := sq_nonneg _
    nlinarith [hy 1, hy 2]

private noncomputable def coordBump (M δ₀ : ℝ) (hM : 0 < M) (hδ : 0 < δ₀) :
    ContDiffBump (M / 2) where
  rIn := M / 2 + δ₀ / 2
  rOut := M / 2 + δ₀
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Smooth bump cutoff equal to `1` on `[0, M_vec 0] × ⋯ × [0, M_vec 3]` and supported inside
`safeBox M_vec δ₀`. -/
def boxCutoff (M_vec : Fin 4 → ℝ) (δ₀ : ℝ)
    (hM : ∀ i, 0 < M_vec i) (hδ : 0 < δ₀) (y : Fin 4 → ℝ) : ℝ :=
  ∏ i : Fin 4, coordBump (M_vec i) δ₀ (hM i) hδ (y i)

/-- Compact padded box `[-δ₀, M_vec i + δ₀]^4` strictly inside the denominator-safe locus. -/
def safeBox (M_vec : Fin 4 → ℝ) (δ₀ : ℝ) : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun i : Fin 4 ↦ Icc (-δ₀) (M_vec i + δ₀)

@[simp]
lemma mem_safeBox_iff (M_vec : Fin 4 → ℝ) (δ₀ : ℝ) (z : Fin 4 → ℝ) :
    z ∈ safeBox M_vec δ₀ ↔ ∀ i : Fin 4, z i ∈ Icc (-δ₀) (M_vec i + δ₀) :=
  ⟨fun hz i ↦ hz i trivial, fun h i _ ↦ h i⟩

lemma isCompact_safeBox (M_vec : Fin 4 → ℝ) (δ₀ : ℝ) :
    IsCompact (safeBox M_vec δ₀) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma boxCutoff_nonneg (M_vec : Fin 4 → ℝ) (δ₀ : ℝ)
    (hM : ∀ i, 0 < M_vec i) (hδ : 0 < δ₀) (y : Fin 4 → ℝ) :
    0 ≤ boxCutoff M_vec δ₀ hM hδ y :=
  Finset.prod_nonneg fun i _ ↦ (coordBump (M_vec i) δ₀ (hM i) hδ).nonneg' (y i)

lemma boxCutoff_le_one (M_vec : Fin 4 → ℝ) (δ₀ : ℝ)
    (hM : ∀ i, 0 < M_vec i) (hδ : 0 < δ₀) (y : Fin 4 → ℝ) :
    boxCutoff M_vec δ₀ hM hδ y ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ (coordBump (M_vec i) δ₀ (hM i) hδ).nonneg' (y i))
    fun i _ ↦ (coordBump (M_vec i) δ₀ (hM i) hδ).le_one (x := y i)

lemma contDiff_boxCutoff (M_vec : Fin 4 → ℝ) (δ₀ : ℝ)
    (hM : ∀ i, 0 < M_vec i) (hδ : 0 < δ₀) :
    ContDiff ℝ 1 (boxCutoff M_vec δ₀ hM hδ) := by
  have hfac : ∀ i : Fin 4,
      ContDiff ℝ 1 fun y : Fin 4 → ℝ ↦ coordBump (M_vec i) δ₀ (hM i) hδ (y i) := fun i ↦
    ((coordBump (M_vec i) δ₀ (hM i) hδ).contDiff.of_le (mod_cast le_top)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff
  have heq : boxCutoff M_vec δ₀ hM hδ =
      fun y : Fin 4 → ℝ ↦ ∏ i : Fin 4, coordBump (M_vec i) δ₀ (hM i) hδ (y i) := by rfl
  rw [heq]
  simp only [Fin.prod_univ_four]; fun_prop

lemma boxCutoff_eventuallyEq_one (M_vec : Fin 4 → ℝ) (δ₀ : ℝ)
    (hM : ∀ i, 0 < M_vec i) (hδ : 0 < δ₀) {y : Fin 4 → ℝ}
    (hy : ∀ i : Fin 4, y i ∈ Icc 0 (M_vec i)) :
    boxCutoff M_vec δ₀ hM hδ =ᶠ[𝓝 y] 1 := by
  have hfac : ∀ i : Fin 4,
      (fun z : Fin 4 → ℝ ↦ coordBump (M_vec i) δ₀ (hM i) hδ (z i)) =ᶠ[𝓝 y] 1 := by
    intro i
    have hmem : y i ∈ Metric.ball (M_vec i / 2) (coordBump (M_vec i) δ₀ (hM i) hδ).rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [coordBump]
      constructor <;> linarith [(hy i).1, (hy i).2]
    exact ((coordBump (M_vec i) δ₀ (hM i) hδ).eventuallyEq_one_of_mem_ball hmem).comp_tendsto
      ((continuous_apply i).tendsto y)
  filter_upwards [hfac 0, hfac 1, hfac 2, hfac 3] with z h0 h1 h2 h3
  have heq : boxCutoff M_vec δ₀ hM hδ z =
      ∏ i : Fin 4, coordBump (M_vec i) δ₀ (hM i) hδ (z i) := by rfl
  rw [heq, Fin.prod_univ_four, Pi.one_apply]
  simp only [Pi.one_apply] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]; ring

lemma boxCutoff_eventuallyEq_zero (M_vec : Fin 4 → ℝ) (δ₀ : ℝ)
    (hM : ∀ i, 0 < M_vec i) (hδ : 0 < δ₀) {y : Fin 4 → ℝ}
    (hy : y ∉ safeBox M_vec δ₀) :
    boxCutoff M_vec δ₀ hM hδ =ᶠ[𝓝 y] 0 := by
  have hy' : ∃ i : Fin 4, y i ∉ Icc (-δ₀) (M_vec i + δ₀) := by
    by_contra h; push Not at h; exact hy fun i _ ↦ h i
  obtain ⟨i, hi⟩ := hy'
  have hnhds : (fun z : Fin 4 → ℝ ↦ z i) ⁻¹' (Icc (-δ₀) (M_vec i + δ₀))ᶜ ∈ 𝓝 y :=
    ((isOpen_compl_iff.mpr isCompact_Icc.isClosed).preimage (continuous_apply i)).mem_nhds hi
  filter_upwards [hnhds] with z hz
  have hdist : (coordBump (M_vec i) δ₀ (hM i) hδ).rOut ≤ dist (z i) (M_vec i / 2) := by
    rw [Real.dist_eq]; dsimp only [coordBump]
    simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hz
    rcases hz with hlt | hgt
    · rw [abs_of_neg (by linarith [hM i])]; linarith
    · rw [abs_of_pos (by linarith [hM i])]; linarith
  have heq : boxCutoff M_vec δ₀ hM hδ z =
      ∏ j : Fin 4, coordBump (M_vec j) δ₀ (hM j) hδ (z j) := by rfl
  rw [heq, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    ((coordBump (M_vec i) δ₀ (hM i) hδ).zero_of_le_dist hdist)

/-! ### Augmented five-state control field and `IsRegularControlField` -/

/-- Projection from the augmented five-dimensional Bolza state `(x, x_cost)` to `x : Fin 4 → ℝ`. -/
def state4OfAugCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 4 ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i.castSucc).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).toContinuousLinearMap

@[simp]
lemma state4OfAugCLM_apply (Y : EuclideanSpace ℝ (Fin 5)) (i : Fin 4) :
    state4OfAugCLM Y i = Y i.castSucc := by rfl

/-- Cutoff-augmented Bolza vector field on `EuclideanSpace ℝ (Fin 5)`. -/
def augImmuneField (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i)
    {N_max C_a_max : ℝ}
    (p : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max)) :
    EuclideanSpace ℝ (Fin 5) :=
  let y : Fin 4 → ℝ := state4OfAugCLM p.1
  let u : Fin 2 → ℝ := controlOfPair p.2
  let χ : ℝ := boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) y
  WithLp.toLp 2 fun k : Fin 5 ↦
    Fin.lastCases (χ * l1RunningCost w y u) (fun i ↦ χ * immuneVectorField θ y u i) k

lemma augImmuneField_last (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i) {N_max C_a_max : ℝ}
    (p : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max)) :
    augImmuneField θ w M_vec hM p (Fin.last 4) =
      boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) (state4OfAugCLM p.1) *
        l1RunningCost w (state4OfAugCLM p.1) (controlOfPair p.2) := by
  dsimp only [augImmuneField]
  simp only [Fin.lastCases_last]

lemma augImmuneField_castSucc (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i) {N_max C_a_max : ℝ}
    (p : EuclideanSpace ℝ (Fin 5) × (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
    (i : Fin 4) :
    augImmuneField θ w M_vec hM p i.castSucc =
      boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) (state4OfAugCLM p.1) *
        immuneVectorField θ (state4OfAugCLM p.1) (controlOfPair p.2) i := by
  dsimp only [augImmuneField]
  simp only [Fin.lastCases_castSucc]

/-- Exact Fréchet derivative of `augImmuneField θ w M_vec hM (·, u)` on `IsSafeImmuneState θ`. -/
def augImmuneFieldFDeriv (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i)
    {N_max C_a_max : ℝ}
    (Y : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  let y : Fin 4 → ℝ := state4OfAugCLM Y
  let uv : Fin 2 → ℝ := controlOfPair u
  let χ : ℝ := boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) y
  let dχ : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    fderiv ℝ (fun Z ↦ boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) (state4OfAugCLM Z)) Y
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 5 ↦
      Fin.lastCases
        ((l1RunningCost w y uv) • dχ + χ • ((l1RunningCostStateFDeriv w).comp state4OfAugCLM))
        (fun i ↦ (immuneVectorField θ y uv i) • dχ +
          χ • ((reducedDriftFDeriv θ y i).comp state4OfAugCLM)) k)

lemma augImmuneFieldFDeriv_apply_last (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i) {N_max C_a_max : ℝ}
    (Y V : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) :
    augImmuneFieldFDeriv θ w M_vec hM Y u V (Fin.last 4) =
      l1RunningCost w (state4OfAugCLM Y) (controlOfPair u) *
        fderiv ℝ (fun Z ↦ boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ)
          (state4OfAugCLM Z)) Y V +
      boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) (state4OfAugCLM Y) *
        l1RunningCostStateFDeriv w (state4OfAugCLM V) := by
  dsimp only [augImmuneFieldFDeriv]
  change (ContinuousLinearMap.pi _ V) (Fin.last 4) = _
  simp only [ContinuousLinearMap.pi_apply, Fin.lastCases_last,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]

lemma augImmuneFieldFDeriv_apply_castSucc (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i) {N_max C_a_max : ℝ}
    (Y V : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max)
    (i : Fin 4) :
    augImmuneFieldFDeriv θ w M_vec hM Y u V i.castSucc =
      immuneVectorField θ (state4OfAugCLM Y) (controlOfPair u) i *
        fderiv ℝ (fun Z ↦ boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ)
          (state4OfAugCLM Z)) Y V +
      boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) (state4OfAugCLM Y) *
        reducedDriftFDeriv θ (state4OfAugCLM Y) i (state4OfAugCLM V) := by
  dsimp only [augImmuneFieldFDeriv]
  change (ContinuousLinearMap.pi _ V) i.castSucc = _
  simp only [ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]

lemma hasFDerivAt_augImmuneField_safe (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i)
    {N_max C_a_max : ℝ}
    {Y : EuclideanSpace ℝ (Fin 5)} (hsafe : IsSafeImmuneState θ (state4OfAugCLM Y))
    (u : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) :
    HasFDerivAt (fun Z ↦ augImmuneField θ w M_vec hM (Z, u))
      (augImmuneFieldFDeriv θ w M_vec hM Y u) Y := by
  let χfn : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun Z ↦ boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ) (state4OfAugCLM Z)
  have hχ_fd : HasFDerivAt χfn (fderiv ℝ χfn Y) Y :=
    (((contDiff_boxCutoff M_vec (safeMargin θ) hM (safeMargin_pos θ)).comp
      state4OfAugCLM.contDiff).differentiable one_ne_zero Y).hasFDerivAt
  have hrun_fd : HasFDerivAt (fun Z ↦ l1RunningCost w (state4OfAugCLM Z) (controlOfPair u))
      ((l1RunningCostStateFDeriv w).comp state4OfAugCLM) Y :=
    (hasFDerivAt_l1RunningCost w (state4OfAugCLM Y) (controlOfPair u)).comp Y
      state4OfAugCLM.hasFDerivAt
  have hlast_fd : HasFDerivAt
      (fun Z ↦ χfn Z * l1RunningCost w (state4OfAugCLM Z) (controlOfPair u))
      ((l1RunningCost w (state4OfAugCLM Y) (controlOfPair u)) • fderiv ℝ χfn Y +
        χfn Y • ((l1RunningCostStateFDeriv w).comp state4OfAugCLM)) Y := by
    convert hχ_fd.mul hrun_fd using 1; ext V; simp [smul_eq_mul]; ring
  have hcoord_fd : ∀ i : Fin 4, HasFDerivAt
      (fun Z ↦ χfn Z * immuneVectorField θ (state4OfAugCLM Z) (controlOfPair u) i)
      ((immuneVectorField θ (state4OfAugCLM Y) (controlOfPair u) i) • fderiv ℝ χfn Y +
        χfn Y • ((reducedDriftFDeriv θ (state4OfAugCLM Y) i).comp state4OfAugCLM)) Y := by
    intro i
    have hdrift_fd : HasFDerivAt
        (fun Z ↦ reducedImmuneDrift θ.toReducedParams (state4OfAugCLM Z) i +
          immuneControlMatrix (controlOfPair u) i)
        ((reducedDriftFDeriv θ (state4OfAugCLM Y) i).comp state4OfAugCLM) Y :=
      ((hasFDerivAt_reducedDrift θ hsafe i).add_const
        (immuneControlMatrix (controlOfPair u) i)).comp Y state4OfAugCLM.hasFDerivAt
    have hmul_fd : HasFDerivAt
        (fun Z ↦ χfn Z * (reducedImmuneDrift θ.toReducedParams (state4OfAugCLM Z) i +
          immuneControlMatrix (controlOfPair u) i))
        ((reducedImmuneDrift θ.toReducedParams (state4OfAugCLM Y) i +
          immuneControlMatrix (controlOfPair u) i) • fderiv ℝ χfn Y +
          χfn Y • ((reducedDriftFDeriv θ (state4OfAugCLM Y) i).comp state4OfAugCLM)) Y := by
      convert hχ_fd.mul hdrift_fd using 1; ext V; simp [smul_eq_mul]; ring
    rw [← immuneVectorField_eq_reduced_of_safe θ hsafe (controlOfPair u) i] at hmul_fd
    refine hmul_fd.congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_isSafeImmuneState θ).preimage state4OfAugCLM.continuous).mem_nhds
      hsafe] with Z hZ
    simp only [immuneVectorField_eq_reduced_of_safe θ hZ (controlOfPair u) i]
  let lastCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    (l1RunningCost w (state4OfAugCLM Y) (controlOfPair u)) • fderiv ℝ χfn Y +
      χfn Y • ((l1RunningCostStateFDeriv w).comp state4OfAugCLM)
  let coordCLM : Fin 4 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := fun i ↦
    (immuneVectorField θ (state4OfAugCLM Y) (controlOfPair u) i) • fderiv ℝ χfn Y +
      χfn Y • ((reducedDriftFDeriv θ (state4OfAugCLM Y) i).comp state4OfAugCLM)
  have hpi_fd : HasFDerivAt
      (fun Z : EuclideanSpace ℝ (Fin 5) ↦ fun k : Fin 5 ↦
        Fin.lastCases (motive := fun _ : Fin 5 ↦ ℝ)
          (χfn Z * l1RunningCost w (state4OfAugCLM Z) (controlOfPair u))
          (fun i ↦ χfn Z * immuneVectorField θ (state4OfAugCLM Z) (controlOfPair u) i) k)
      (ContinuousLinearMap.pi (Fin.lastCases (motive := fun _ : Fin 5 ↦
        EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) lastCLM coordCLM)) Y := by
    rw [hasFDerivAt_pi]
    intro k
    refine Fin.lastCases (motive := fun j : Fin 5 ↦ HasFDerivAt
      (fun Z ↦ Fin.lastCases (motive := fun _ : Fin 5 ↦ ℝ)
        (χfn Z * l1RunningCost w (state4OfAugCLM Z) (controlOfPair u))
        (fun i ↦ χfn Z * immuneVectorField θ (state4OfAugCLM Z) (controlOfPair u) i) j)
      (Fin.lastCases (motive := fun _ : Fin 5 ↦ EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        lastCLM coordCLM j) Y) ?_ ?_ k
    · have hf : (fun Z ↦ Fin.lastCases (motive := fun _ : Fin 5 ↦ ℝ)
          (χfn Z * l1RunningCost w (state4OfAugCLM Z) (controlOfPair u))
          (fun i ↦ χfn Z * immuneVectorField θ (state4OfAugCLM Z) (controlOfPair u) i)
          (Fin.last 4)) =
          fun Z ↦ χfn Z * l1RunningCost w (state4OfAugCLM Z) (controlOfPair u) :=
        funext fun Z ↦ Fin.lastCases_last
      rw [hf, Fin.lastCases_last]; exact hlast_fd
    · intro i
      have hf : (fun Z ↦ Fin.lastCases (motive := fun _ : Fin 5 ↦ ℝ)
          (χfn Z * l1RunningCost w (state4OfAugCLM Z) (controlOfPair u))
          (fun i ↦ χfn Z * immuneVectorField θ (state4OfAugCLM Z) (controlOfPair u) i)
          i.castSucc) =
          fun Z ↦ χfn Z * immuneVectorField θ (state4OfAugCLM Z) (controlOfPair u) i :=
        funext fun Z ↦ by simp only [Fin.lastCases_castSucc]
      rw [hf, Fin.lastCases_castSucc]; exact hcoord_fd i
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp Y hpi_fd
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  ext k
  refine Fin.lastCases ?_ ?_ k
  · change (ContinuousLinearMap.pi _ V) (Fin.last 4) = _
    simp only [ContinuousLinearMap.pi_apply, Fin.lastCases_last,
      augImmuneFieldFDeriv_apply_last, lastCLM, χfn,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
  · intro i
    change (ContinuousLinearMap.pi _ V) i.castSucc = _
    simp only [ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
      augImmuneFieldFDeriv_apply_castSucc, coordCLM, χfn,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]

private lemma augImmuneField_eventuallyEq_zero_of_notMem (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i)
    {N_max C_a_max : ℝ}
    {Y : EuclideanSpace ℝ (Fin 5)} (hnot : state4OfAugCLM Y ∉ safeBox M_vec (safeMargin θ))
    (u : Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max) :
    (fun Z ↦ augImmuneField θ w M_vec hM (Z, u)) =ᶠ[𝓝 Y] 0 := by
  have hev := (boxCutoff_eventuallyEq_zero M_vec (safeMargin θ) hM (safeMargin_pos θ)
    hnot).comp_tendsto (state4OfAugCLM.continuous.tendsto Y)
  filter_upwards [hev] with Z hZ
  simp only [Function.comp_apply, Pi.zero_apply] at hZ
  ext k
  refine Fin.lastCases ?_ ?_ k
  · change (augImmuneField θ w M_vec hM (Z, u)) (Fin.last 4) = 0
    rw [augImmuneField_last, hZ, zero_mul]
  · intro i
    change (augImmuneField θ w M_vec hM (Z, u)) i.castSucc = 0
    rw [augImmuneField_castSucc, hZ, zero_mul]

theorem isRegularControlField_augImmuneField (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (M_vec : Fin 4 → ℝ) (hM : ∀ i, 0 < M_vec i)
    {N_max C_a_max : ℝ} :
    ∃ M L : ℝ, Dynamics.IsRegularControlField
      (@augImmuneField θ w M_vec hM N_max C_a_max) M L := by
  classical
  let U := Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max
  let E := EuclideanSpace ℝ (Fin 5)
  let δ := safeMargin θ
  have hδ := safeMargin_pos θ
  let χfn : E → ℝ := fun Z ↦ boxCutoff M_vec δ hM hδ (state4OfAugCLM Z)
  have hχ_cd : ContDiff ℝ 1 χfn := (contDiff_boxCutoff M_vec δ hM hδ).comp state4OfAugCLM.contDiff
  have hdχ_cont : Continuous (fderiv ℝ χfn) := hχ_cd.continuous_fderiv one_ne_zero
  have hbox_sub_safe : safeBox M_vec δ ⊆ {y | IsSafeImmuneState θ y} := fun _ hy ↦
    isSafeImmuneState_of_neg_margin_le θ fun i ↦ (hy i trivial).1
  let V_safe : Set (E × U) := {p | IsSafeImmuneState θ (state4OfAugCLM p.1)}
  let V_out : Set (E × U) := {p | state4OfAugCLM p.1 ∉ safeBox M_vec δ}
  have hV_safe_open : IsOpen V_safe :=
    (isOpen_isSafeImmuneState θ).preimage (state4OfAugCLM.continuous.comp continuous_fst)
  have hV_out_open : IsOpen V_out :=
    (isOpen_compl_iff.mpr (isCompact_safeBox M_vec δ).isClosed).preimage
      (state4OfAugCLM.continuous.comp continuous_fst)
  have hV_cover : ∀ p : E × U, p ∈ V_safe ∨ p ∈ V_out := fun p ↦
    if h : state4OfAugCLM p.1 ∈ safeBox M_vec δ then Or.inl (hbox_sub_safe h) else Or.inr h
  have hs4 : Continuous (fun p : E × U ↦ state4OfAugCLM p.1) :=
    state4OfAugCLM.continuous.comp continuous_fst
  have hc2 : Continuous (fun p : E × U ↦ controlOfPair p.2) :=
    continuous_controlOfPair.comp continuous_snd
  have hrun_cont : Continuous
      (fun p : E × U ↦ l1RunningCost w (state4OfAugCLM p.1) (controlOfPair p.2)) := by
    simp only [l1RunningCost_apply]
    fun_prop
  have hvf_safe_cont : ∀ i : Fin 4, ContinuousOn
      (fun p : E × U ↦ immuneVectorField θ (state4OfAugCLM p.1) (controlOfPair p.2) i)
      V_safe := fun i ↦ by
    have h1 : ContinuousOn (fun p : E × U ↦
        reducedImmuneDrift θ.toReducedParams (state4OfAugCLM p.1) i +
          immuneControlMatrix (controlOfPair p.2) i) V_safe := by
      refine ((continuousOn_reducedDrift_safe θ i).comp hs4.continuousOn fun _ hp ↦ hp).add ?_
      match i with
      | 0 => simp only [immuneControlMatrix_zero]; exact continuousOn_const
      | 1 => simp only [immuneControlMatrix_one]; exact ((continuous_apply 0).comp hc2).continuousOn
      | 2 => simp only [immuneControlMatrix_two]; exact continuousOn_const
      | 3 =>
        simp only [immuneControlMatrix_three]
        exact ((continuous_apply 1).comp hc2).continuousOn
    exact h1.congr fun p hp ↦ immuneVectorField_eq_reduced_of_safe θ hp (controlOfPair p.2) i
  have hcont : Continuous (@augImmuneField θ w M_vec hM N_max C_a_max) := by
    rw [continuous_iff_continuousAt]; intro p
    rcases hV_cover p with hp | hp
    · refine ContinuousOn.continuousAt ?_ (hV_safe_open.mem_nhds hp)
      refine (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]; refine Fin.lastCases ?_ ?_
      · simp only [Fin.lastCases_last]
        exact ((hχ_cd.continuous.comp continuous_fst).continuousOn.mul
          hrun_cont.continuousOn).congr fun _ _ ↦ rfl
      · intro i; simp only [Fin.lastCases_castSucc]
        exact ((hχ_cd.continuous.comp continuous_fst).continuousOn.mul
          (hvf_safe_cont i)).congr fun _ _ ↦ rfl
    · have hev : (@augImmuneField θ w M_vec hM N_max C_a_max) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hV_out_open.mem_nhds hp] with q hq
        exact (augImmuneField_eventuallyEq_zero_of_notMem θ w M_vec hM hq q.2).eq_of_nhds
      exact continuousAt_const.congr hev.symm
  have hfderiv_eq_safe : ∀ p ∈ V_safe,
      fderiv ℝ (fun Z ↦ augImmuneField θ w M_vec hM (Z, p.2)) p.1 =
        augImmuneFieldFDeriv θ w M_vec hM p.1 p.2 := fun _ hp ↦
    (hasFDerivAt_augImmuneField_safe θ w M_vec hM hp _).fderiv
  have hfderiv_eq_out : ∀ p ∈ V_out,
      fderiv ℝ (fun Z ↦ augImmuneField θ w M_vec hM (Z, p.2)) p.1 = 0 := fun p hp ↦
    ((hasFDerivAt_const (0 : E) p.1).congr_of_eventuallyEq
      (augImmuneField_eventuallyEq_zero_of_notMem θ w M_vec hM hp p.2)).fderiv
  have hpost_cont : Continuous (fun T : E →L[ℝ] (Fin 5 → ℝ) ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp T) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun T ↦
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp T
         map_add' := fun _ _ ↦ ContinuousLinearMap.comp_add _ _ _
         map_smul' := fun _ _ ↦ by ext x; simp [ContinuousLinearMap.comp_apply] } :
        (E →L[ℝ] (Fin 5 → ℝ)) →ₗ[ℝ] (E →L[ℝ] E))
  have hpi_cont : Continuous
      (ContinuousLinearMap.pi (R := ℝ) (M := E) (φ := fun _ : Fin 5 ↦ ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := ContinuousLinearMap.pi
         map_add' := fun _ _ ↦ by ext; simp
         map_smul' := fun _ _ ↦ by ext; simp } :
        ((i : Fin 5) → E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] (Fin 5 → ℝ)))
  have hcomp_lin : Continuous (fun A : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ A.comp state4OfAugCLM) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A ↦ A.comp state4OfAugCLM
         map_add' := fun _ _ ↦ ContinuousLinearMap.add_comp _ _ _
         map_smul' := fun _ _ ↦ ContinuousLinearMap.smul_comp _ _ _ } :
        ((Fin 4 → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ))
  have haugFD_safe_cont : ContinuousOn
      (fun p : E × U ↦ augImmuneFieldFDeriv θ w M_vec hM p.1 p.2) V_safe := by
    have heq : (fun p : E × U ↦ augImmuneFieldFDeriv θ w M_vec hM p.1 p.2) = fun p : E × U ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin 5 ↦
            Fin.lastCases
              ((l1RunningCost w (state4OfAugCLM p.1) (controlOfPair p.2)) • fderiv ℝ χfn p.1 +
                χfn p.1 • ((l1RunningCostStateFDeriv w).comp state4OfAugCLM))
              (fun i ↦ (immuneVectorField θ (state4OfAugCLM p.1) (controlOfPair p.2) i) •
                fderiv ℝ χfn p.1 +
                χfn p.1 • ((reducedDriftFDeriv θ (state4OfAugCLM p.1) i).comp state4OfAugCLM))
              k) := by rfl
    rw [heq]
    refine hpost_cont.comp_continuousOn (hpi_cont.comp_continuousOn ?_)
    rw [continuousOn_pi]; refine Fin.lastCases ?_ ?_
    · simp only [Fin.lastCases_last]
      exact (hrun_cont.continuousOn.smul (hdχ_cont.comp continuous_fst).continuousOn).add
        ((hχ_cd.continuous.comp continuous_fst).continuousOn.smul continuousOn_const)
    · intro i; simp only [Fin.lastCases_castSucc]
      exact ((hvf_safe_cont i).smul (hdχ_cont.comp continuous_fst).continuousOn).add
        ((hχ_cd.continuous.comp continuous_fst).continuousOn.smul
          (hcomp_lin.comp_continuousOn ((continuousOn_reducedDriftFDeriv_safe θ i).comp
            hs4.continuousOn fun _ hp ↦ hp)))
  have hfderiv_cont : Continuous
      (fun p : E × U ↦ fderiv ℝ (fun Z ↦ augImmuneField θ w M_vec hM (Z, p.2)) p.1) := by
    rw [continuous_iff_continuousAt]; intro p
    rcases hV_cover p with hp | hp
    · refine (haugFD_safe_cont.continuousAt (hV_safe_open.mem_nhds hp)).congr ?_
      filter_upwards [hV_safe_open.mem_nhds hp] with q hq; exact (hfderiv_eq_safe q hq).symm
    · have hev : (fun q : E × U ↦
          fderiv ℝ (fun Z ↦ augImmuneField θ w M_vec hM (Z, q.2)) q.1) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hV_out_open.mem_nhds hp] with q hq; exact hfderiv_eq_out q hq
      exact continuousAt_const.congr hev.symm
  have hcontDiff_state : ∀ u : U,
      ContDiff ℝ 1 (fun Z : E ↦ augImmuneField θ w M_vec hM (Z, u)) := fun u ↦ by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun Z ↦ ?_, hfderiv_cont.comp (continuous_id.prodMk continuous_const)⟩
    rcases hV_cover (Z, u) with hZ | hZ
    · exact (hasFDerivAt_augImmuneField_safe θ w M_vec hM hZ u).differentiableAt
    · exact ((hasFDerivAt_const (0 : E) Z).congr_of_eventuallyEq
        (augImmuneField_eventuallyEq_zero_of_notMem θ w M_vec hM hZ u)).differentiableAt
  let embed : (Fin 4 → ℝ) × U → E × U := fun q ↦ (WithLp.toLp 2 (Fin.lastCases 0 q.1), q.2)
  have hembed_cont : Continuous embed := by
    refine Continuous.prodMk ?_ continuous_snd
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun k ↦ ?_
    revert k
    refine Fin.lastCases ?_ ?_
    · simpa only [Fin.lastCases_last] using
        (continuous_const : Continuous fun _ : (Fin 4 → ℝ) × U ↦ (0 : ℝ))
    · intro i
      have hfn : (fun a : (Fin 4 → ℝ) × U ↦ Fin.lastCases (0 : ℝ) a.1 i.castSucc) =
          (fun p : Fin 4 → ℝ ↦ p i) ∘ Prod.fst :=
        funext fun _ ↦ by simp only [Fin.lastCases_castSucc, Function.comp_apply]
      rw [hfn]
      exact (continuous_apply i).comp continuous_fst
  let K_prod : Set (E × U) := embed '' (safeBox M_vec δ ×ˢ (univ : Set U))
  have hK_comp : IsCompact K_prod :=
    ((isCompact_safeBox M_vec δ).prod isCompact_univ).image hembed_cont
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  have hshift_eq : ∀ (Z : E) (u : U),
      augImmuneField θ w M_vec hM (Z, u) =
        augImmuneField θ w M_vec hM (WithLp.toLp 2 (Fin.lastCases 0 (state4OfAugCLM Z)), u) := by
    intro Z u
    have h4 : state4OfAugCLM (WithLp.toLp 2 (Fin.lastCases 0 (state4OfAugCLM Z))) =
        state4OfAugCLM Z := by
      ext i; simp only [state4OfAugCLM_apply, Fin.lastCases_castSucc]
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp only [augImmuneField_last, h4]
    · intro i; simp only [augImmuneField_castSucc, h4]
  have hfderiv_shift_eq : ∀ (Z : E) (u : U),
      fderiv ℝ (fun W ↦ augImmuneField θ w M_vec hM (W, u)) Z =
        fderiv ℝ (fun W ↦ augImmuneField θ w M_vec hM (W, u))
          (WithLp.toLp 2 (Fin.lastCases 0 (state4OfAugCLM Z))) := by
    intro Z u
    let Y₀ : E := WithLp.toLp 2 (Fin.lastCases 0 (state4OfAugCLM Z))
    have hdiff : (fun W : E ↦ augImmuneField θ w M_vec hM (W, u)) =
        fun W : E ↦ augImmuneField θ w M_vec hM (W + (Y₀ - Z), u) := funext fun W ↦ by
      rw [hshift_eq W u, hshift_eq (W + (Y₀ - Z)) u]
      have h4 : state4OfAugCLM (W + (Y₀ - Z)) = state4OfAugCLM W := by
        have hY₀ : state4OfAugCLM Y₀ = state4OfAugCLM Z := by
          ext i; simp only [state4OfAugCLM_apply, Y₀, Fin.lastCases_castSucc]
        rw [map_add, map_sub, hY₀, sub_self, add_zero]
      rw [h4]
    have hfd := ((hcontDiff_state u).differentiable one_ne_zero Y₀).hasFDerivAt
    have hadd_fd : HasFDerivAt (fun W : E ↦ W + (Y₀ - Z)) (ContinuousLinearMap.id ℝ E) Z :=
      (hasFDerivAt_id Z).add_const (Y₀ - Z)
    have h1 : HasFDerivAt (fun W : E ↦ augImmuneField θ w M_vec hM (W, u))
        (fderiv ℝ (fun W ↦ augImmuneField θ w M_vec hM (W, u)) Y₀) (Z + (Y₀ - Z)) := by
      simpa only [add_sub_cancel] using hfd
    have hcomp := (h1.comp Z hadd_fd).congr_fderiv
      (ContinuousLinearMap.comp_id _)
    calc fderiv ℝ (fun W ↦ augImmuneField θ w M_vec hM (W, u)) Z
        = fderiv ℝ (fun W ↦ augImmuneField θ w M_vec hM (W + (Y₀ - Z), u)) Z :=
          congrArg (fun fn ↦ fderiv ℝ fn Z) hdiff
      _ = fderiv ℝ (fun W ↦ augImmuneField θ w M_vec hM (W, u)) Y₀ := hcomp.fderiv
  refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _,
    hcont, hcontDiff_state, hfderiv_cont, ?_, ?_⟩
  · intro Z u
    by_cases hmem : state4OfAugCLM Z ∈ safeBox M_vec δ
    · rw [hshift_eq Z u]
      exact (hM₀ _ ⟨(state4OfAugCLM Z, u), ⟨hmem, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
    · have h0 : augImmuneField θ w M_vec hM (Z, u) = 0 :=
        (augImmuneField_eventuallyEq_zero_of_notMem θ w M_vec hM hmem u).eq_of_nhds
      rw [h0, norm_zero]; exact le_max_right _ _
  · intro Z u
    by_cases hmem : state4OfAugCLM Z ∈ safeBox M_vec δ
    · rw [hfderiv_shift_eq Z u]
      exact (hL₀ _ ⟨(state4OfAugCLM Z, u), ⟨hmem, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hfderiv_eq_out (Z, u) hmem, norm_zero]; exact le_max_right _ _


end Papers.arxiv_1610_06655
