module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.GreenKernel
public import Papers.arxiv_1610_09062.GreenPotential
import Mathlib.Analysis.Convolution
import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.ScaleInvariantBound
import Papers.arxiv_1610_09062.SchauderUpgrade
import Papers.arxiv_1610_09062.SingularityClassification
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Parameter Selection, Rescaled `L^p` / HLS Helpers, and Exterior Green Estimates

This module provides parameter-selection, `L^p`/HLS rescaling, and annular Green-potential splitting
lemmas needed to prove the uniform scale-invariant singularity bound
`exists_scaleInvariant_bound_of_choquard` in `PoleAsymptotics.lean` for Huyuan Chen and Feng Zhou,
*"Isolated singularities of positive solutions for Choquard equations in sublinear case"*,
`arXiv:1610.09062`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `choose_t_subcritical`, `bootEps`, `bootInvRf`, `bootInvM`, `exists_boot_stop`,
  `bootInvM_range_of_le`: subcritical Young/HLS exponent recursion.
* `eLpNorm_rpow_indicator_le`, `eLpNorm_add_const_indicator_le`, `eLpNorm_ball4_norm_rpow_lt_top`,
  `exists_hls_const`, `eLpNorm_riesz_mul_rpow_le`: indicator `L^p` and HLS estimates.
* `eLpNorm_v_rescale_le`, `exists_memLp_f_ball4`, `v_rescale_piece123_le`: initial rescaling bounds
  and exterior/core Green splits on annuli.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eqs. (1.5), (1.8), Proof of Theorem 1.2): helpers for
  `exists_scaleInvariant_bound_of_choquard`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise

section ParameterAndLpHelpers

private lemma dim_propsPLP {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (0 : ℝ) < (N : ℝ) - 2 ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroPLP {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

/-- Choice of Young exponent `1 < t < N / (N - 2)` strictly above `p` satisfying all
subcritical bootstrap inequalities. -/
lemma choose_t_subcritical {N : ℕ} {α p q : ℝ} (hN : 3 ≤ N)
    (hα₀ : 0 < α) (hp₀ : 0 < p) (hq₁ : q < 1) (hreg : IsSubcriticalDiracRegime N α p q) :
    ∃ t : ℝ, 1 < t ∧ t < (N : ℝ) / ((N : ℝ) - 2) ∧ p < t ∧
      0 < (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q ∧
      (p + q) / t - α / (N : ℝ) < 1 ∧ 1 - p / t ≠ ((N : ℝ) - α) / (N : ℝ) ∧
      0 < (1 - 1 / t) + α / (N : ℝ) - max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ)) := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPLP hN
  obtain ⟨hpq_crit, hp_crit⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
  let t_crit : ℝ := (N : ℝ) / ((N : ℝ) - 2)
  have ht_crit1 : 1 < t_crit := (one_lt_div hN2).mpr (by linarith)
  have hden1 : 0 < (N : ℝ) + α - ((N : ℝ) - 2) * q := by nlinarith
  have hmul_crit : ((N : ℝ) - 2) * (p + q) < (N : ℝ) + α := (lt_div_iff₀' hN2).mp hpq_crit
  let a₁ : ℝ := (N : ℝ) * p / ((N : ℝ) + α - ((N : ℝ) - 2) * q)
  have ha₁ : a₁ < t_crit := by rw [div_lt_div_iff₀ hden1 hN2]; nlinarith
  let a₂ : ℝ := (N : ℝ) * (p + q) / ((N : ℝ) + α)
  have ha₂ : a₂ < t_crit := by rw [div_lt_div_iff₀ (by positivity) hN2]; nlinarith
  let M₀ : ℝ := max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ))
  let b₃ : ℝ := 1 + α / (N : ℝ) - M₀
  have hb₃_gt : ((N : ℝ) - 2) / (N : ℝ) < b₃ := by
    dsimp [b₃, M₀]
    rcases le_total ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ)) 0 with h | h
    · rw [max_eq_left h,
        show ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) by field_simp [hN0.ne']]
      linarith [div_pos hα₀ hN0, div_pos zero_lt_two hN0]
    · rw [max_eq_right h]
      have hlt : (p + q) * ((N : ℝ) - 2) / (N : ℝ) < 1 + α / (N : ℝ) := by
        rw [show 1 + α / (N : ℝ) = ((N : ℝ) + α) / (N : ℝ) by field_simp [hN0.ne'],
          div_lt_div_iff₀ hN0 hN0]
        nlinarith
      linarith [show ((N : ℝ) - 2) / (N : ℝ) + (p + q - 1) * ((N : ℝ) - 2) / (N : ℝ) =
        (p + q) * ((N : ℝ) - 2) / (N : ℝ) by ring]
  have hb₃_pos : 0 < b₃ := lt_trans (div_pos hN2 hN0) hb₃_gt
  have ha₃ : b₃⁻¹ < t_crit :=
    (inv_strictAnti₀ (div_pos hN2 hN0) hb₃_gt).trans_eq (inv_div _ _)
  let L : ℝ := max (max 1 p) (max a₁ (max a₂ b₃⁻¹))
  have hL_lt : L < t_crit := max_lt (max_lt ht_crit1 hp_crit) (max_lt ha₁ (max_lt ha₂ ha₃))
  have h_good : ∀ t : ℝ, L < t → t < t_crit →
      1 < t ∧ t < t_crit ∧ p < t ∧
      0 < (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q ∧
      (p + q) / t - α / (N : ℝ) < 1 ∧ 0 < (1 - 1 / t) + α / (N : ℝ) - M₀ := fun t hLt htt ↦ by
    have ht1 : 1 < t := ((le_max_left 1 p).trans (le_max_left _ _)).trans_lt hLt
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have h4 : 0 < (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q := by
      have h1 : (N : ℝ) * p < t * ((N : ℝ) + α - ((N : ℝ) - 2) * q) :=
        (div_lt_iff₀ hden1).mp (((le_max_left a₁ _).trans (le_max_right _ _)).trans_lt hLt)
      have h2 : (N : ℝ) * p / t < (N : ℝ) + α - ((N : ℝ) - 2) * q :=
        (div_lt_iff₀ ht0).mpr (by linarith)
      linarith
    have h5 : (p + q) / t - α / (N : ℝ) < 1 := by
      have ha2t : a₂ < t :=
        ((le_max_left a₂ _).trans ((le_max_right a₁ _).trans (le_max_right _ _))).trans_lt hLt
      have h1 : (N : ℝ) * (p + q) < t * ((N : ℝ) + α) := (div_lt_iff₀ (by positivity)).mp ha2t
      have h2 : (p + q) / t < ((N : ℝ) + α) / (N : ℝ) := by
        rw [div_lt_div_iff₀ ht0 hN0]; linarith
      linarith [show ((N : ℝ) + α) / (N : ℝ) = 1 + α / (N : ℝ) by field_simp [hN0.ne']]
    have h7 : 0 < (1 - 1 / t) + α / (N : ℝ) - M₀ := by
      have h1 : t⁻¹ < b₃ := (inv_lt_comm₀ hb₃_pos ht0).mp
        (((le_max_right a₂ _).trans ((le_max_right a₁ _).trans (le_max_right _ _))).trans_lt hLt)
      rw [one_div]; dsimp [b₃] at h1; linarith
    exact ⟨ht1, htt, ((le_max_right 1 p).trans (le_max_left _ _)).trans_lt hLt, h4, h5, h7⟩
  let t₁ : ℝ := (L + t_crit) / 2
  let t₂ : ℝ := (t₁ + t_crit) / 2
  have ht₁_L : L < t₁ := by dsimp [t₁]; linarith
  have ht₁_c : t₁ < t_crit := by dsimp [t₁]; linarith
  have ht₂_1 : t₁ < t₂ := by dsimp [t₂]; linarith
  by_cases hne : 1 - p / t₁ = ((N : ℝ) - α) / (N : ℝ)
  · obtain ⟨g1, g2, g3, g4, g5, g7⟩ :=
      h_good t₂ (ht₁_L.trans ht₂_1) (by dsimp [t₂]; linarith)
    refine ⟨t₂, g1, g2, g3, g4, g5, fun heq ↦ ?_, g7⟩
    have hlt :=
      div_lt_div_of_pos_left hp₀ (zero_lt_one.trans (h_good t₁ ht₁_L ht₁_c).1) ht₂_1
    linarith
  · obtain ⟨g1, g2, g3, g4, g5, g7⟩ := h_good t₁ ht₁_L ht₁_c
    exact ⟨t₁, g1, g2, g3, g4, g5, hne, g7⟩

/-- Safe HLS exponent slack `ε_s` ensuring `α / N + ε_s < 1`, `ε_s ≤ (1 - 1 / t) / 2`, and
`ε_s ≤ (1 - q) / 2`. -/
def bootEps (N : ℕ) (α q t : ℝ) : ℝ :=
  min ((1 - α / (N : ℝ)) / 2) (min ((1 - 1 / t) / 2) ((1 - q) / 2))

/-- Reciprocal `1 / r_f` produced by HLS + Hölder from `1 / m` in the subcritical bootstrap. -/
def bootInvRf (N : ℕ) (α p q ε_s x : ℝ) : ℝ :=
  max ((p + q) * x - α / (N : ℝ)) (ε_s + q * x)

/-- Iterated reciprocal exponents `1 / m_j` for the annular HLS–Young bootstrap. -/
def bootInvM (N : ℕ) (α p q t ε_s m₁ : ℝ) : ℕ → ℝ
  | 0 => 1 / m₁
  | j + 1 => bootInvRf N α p q ε_s (bootInvM N α p q t ε_s m₁ j) + 1 / t - 1

/-- Unfolding lemma for `bootEps`. -/
lemma bootEps_def (N : ℕ) (α q t : ℝ) :
    bootEps N α q t = min ((1 - α / (N : ℝ)) / 2) (min ((1 - 1 / t) / 2) ((1 - q) / 2)) := by
  rw [bootEps]

/-- Unfolding lemma for `bootInvRf`. -/
lemma bootInvRf_def (N : ℕ) (α p q ε_s x : ℝ) :
    bootInvRf N α p q ε_s x = max ((p + q) * x - α / (N : ℝ)) (ε_s + q * x) := by
  rw [bootInvRf]

/-- Base-case unfolding lemma for `bootInvM`. -/
lemma bootInvM_zero (N : ℕ) (α p q t ε_s m₁ : ℝ) :
    bootInvM N α p q t ε_s m₁ 0 = 1 / m₁ := by
  rw [bootInvM]

/-- Step unfolding lemma for `bootInvM`. -/
lemma bootInvM_succ (N : ℕ) (α p q t ε_s m₁ : ℝ) (j : ℕ) :
    bootInvM N α p q t ε_s m₁ (j + 1) =
      bootInvRf N α p q ε_s (bootInvM N α p q t ε_s m₁ j) + 1 / t - 1 := by
  rw [bootInvM]

/-- One-step strict decrease in `bootInvM` before stopping at `1 - 1 / t`. -/
lemma boot_step_of_invM {N : ℕ} {α p q t x : ℝ} (hq₁ : q < 1) (ht₁ : 1 < t)
    (hδ_I : 0 < (1 - 1 / t) + α / (N : ℝ) - max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ)))
    (hstep : 1 - 1 / t < bootInvRf N α p q (bootEps N α q t) x)
    (hx₀ : 0 < x) (hx_crit : x < ((N : ℝ) - 2) / (N : ℝ)) :
    let ε_s := bootEps N α q t
    let δ₀ := min ((1 - 1 / t) + α / (N : ℝ) -
      max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ))) ((1 - 1 / t) / 2)
    0 < bootInvRf N α p q ε_s x + 1 / t - 1 ∧
      bootInvRf N α p q ε_s x + 1 / t - 1 ≤ x - δ₀ ∧
      bootInvRf N α p q ε_s x + 1 / t - 1 < ((N : ℝ) - 2) / (N : ℝ) := by
  let ε_s : ℝ := bootEps N α q t
  let M₀ : ℝ := max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ))
  let δ₀ : ℝ := min ((1 - 1 / t) + α / (N : ℝ) - M₀) ((1 - 1 / t) / 2)
  have h1t : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht₁)).mpr ht₁)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_I (half_pos h1t)
  have hε_t : ε_s ≤ (1 - 1 / t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdec : bootInvRf N α p q ε_s x + 1 / t - 1 ≤ x - δ₀ := by
    dsimp [bootInvRf]
    rcases le_total ((p + q) * x - α / (N : ℝ)) (ε_s + q * x) with h | h
    · rw [max_eq_right h]
      nlinarith [min_le_right ((1 - 1 / t) + α / (N : ℝ) - M₀) ((1 - 1 / t) / 2)]
    · rw [max_eq_left h]
      have hpqx : (p + q - 1) * x ≤ M₀ := by
        rcases le_total (p + q - 1) 0 with hpq | hpq
        · exact (mul_nonpos_of_nonpos_of_nonneg hpq hx₀.le).trans (le_max_left _ _)
        · exact ((mul_le_mul_of_nonneg_left hx_crit.le hpq).trans_eq (by ring)).trans
            (le_max_right _ _)
      linarith [min_le_left ((1 - 1 / t) + α / (N : ℝ) - M₀) ((1 - 1 / t) / 2)]
  exact ⟨by linarith, hdec, by linarith⟩

/-- Termination of `bootInvM`: after finitely many steps, `bootInvRf` drops below `1 - 1 / t`. -/
lemma exists_boot_stop {N : ℕ} {α p q t m₁ : ℝ} (hN : 3 ≤ N) (hq₁ : q < 1)
    (ht₁ : 1 < t) (hm₁ : (N : ℝ) / ((N : ℝ) - 2) < m₁)
    (hδ_I : 0 < (1 - 1 / t) + α / (N : ℝ) - max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ))) :
    ∃ j : ℕ, bootInvRf N α p q (bootEps N α q t)
      (bootInvM N α p q t (bootEps N α q t) m₁ j) ≤ 1 - 1 / t := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPLP hN
  let ε_s : ℝ := bootEps N α q t
  let δ₀ : ℝ := min ((1 - 1 / t) + α / (N : ℝ) -
    max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ))) ((1 - 1 / t) / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ_I (half_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans
    ht₁)).mpr ht₁)))
  have hm₁_crit : 1 / m₁ < ((N : ℝ) - 2) / (N : ℝ) := by
    rw [one_div]; exact (inv_strictAnti₀ (div_pos hN0 hN2) hm₁).trans_eq (inv_div _ _)
  by_contra hno; push Not at hno
  have hinv : ∀ j : ℕ, 0 < bootInvM N α p q t ε_s m₁ j ∧
      bootInvM N α p q t ε_s m₁ j ≤ 1 / m₁ - (j : ℝ) * δ₀ ∧
      bootInvM N α p q t ε_s m₁ j < ((N : ℝ) - 2) / (N : ℝ) := fun j ↦ by
    induction j with
    | zero =>
        exact ⟨div_pos one_pos (lt_trans (div_pos hN0 hN2) hm₁), by simp [bootInvM], hm₁_crit⟩
    | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := boot_step_of_invM hq₁ ht₁ hδ_I (hno k) ih.1 ih.2.2
        refine ⟨h1, ?_, h3⟩; rw [bootInvM]; push_cast; linarith [ih.2.1]
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / m₁) / δ₀)
  linarith [(hinv k).1, (hinv k).2.1, (div_lt_iff₀ hδ₀).mp hk]

/-- All iterates up to the stopping index `j₀` remain in `(0, (N - 2) / N)`. -/
lemma bootInvM_range_of_le {N : ℕ} {α p q t m₁ : ℝ} (hN : 3 ≤ N) (hq₁ : q < 1)
    (ht₁ : 1 < t) (hm₁ : (N : ℝ) / ((N : ℝ) - 2) < m₁)
    (hδ_I : 0 < (1 - 1 / t) + α / (N : ℝ) - max 0 ((p + q - 1) * ((N : ℝ) - 2) / (N : ℝ)))
    {j₀ : ℕ}
    (hj₀ : ∀ j < j₀, 1 - 1 / t <
      bootInvRf N α p q (bootEps N α q t) (bootInvM N α p q t (bootEps N α q t) m₁ j)) :
    ∀ j ≤ j₀,
      0 < bootInvM N α p q t (bootEps N α q t) m₁ j ∧
      bootInvM N α p q t (bootEps N α q t) m₁ j < ((N : ℝ) - 2) / (N : ℝ) := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPLP hN
  have hm₁_crit : 1 / m₁ < ((N : ℝ) - 2) / (N : ℝ) := by
    rw [one_div]; exact (inv_strictAnti₀ (div_pos hN0 hN2) hm₁).trans_eq (inv_div _ _)
  intro j hj
  induction j with
  | zero => exact ⟨div_pos one_pos (lt_trans (div_pos hN0 hN2) hm₁), hm₁_crit⟩
  | succ k ih =>
      obtain ⟨h1, _, h3⟩ := boot_step_of_invM hq₁ ht₁ hδ_I (hj₀ k (Nat.lt_of_succ_le hj))
        (ih (Nat.le_of_succ_le hj)).1 (ih (Nat.le_of_succ_le hj)).2
      exact ⟨h1, h3⟩

/-- Dilation image of an open annulus `ball 0 b \ ball 0 a`. -/
lemma smul_annulus {N : ℕ} {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    r • (ball (0 : EuclideanSpace ℝ (Fin N)) b \ ball 0 a) =
      ball (0 : EuclideanSpace ℝ (Fin N)) (r * b) \ ball 0 (r * a) := by
  ext y; simp only [mem_smul_set, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hzb, hza⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact ⟨mul_lt_mul_of_pos_left hzb hr, mul_le_mul_of_nonneg_left hza hr.le⟩
  · rintro ⟨hyb, hya⟩
    refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr.ne' y⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]; exact (inv_mul_lt_iff₀ hr).mpr hyb
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]; exact (le_inv_mul_iff₀ hr).mpr hya

/-- Monotonicity of `eLpNorm` under subset inclusion of indicator supports. -/
lemma eLpNorm_indicator_mono_subset {N : ℕ} {S T : Set (EuclideanSpace ℝ (Fin N))}
    (hST : S ⊆ T) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g)
    (hS_meas : MeasurableSet S) (p : ℝ≥0∞) :
    eLpNorm (S.indicator g) p volume ≤ eLpNorm (T.indicator g) p volume :=
  eLpNorm_mono_eNorm (hg_meas.aestronglyMeasurable.indicator hS_meas) fun x ↦ by
    by_cases hxS : x ∈ S
    · simp [hxS, hST hxS]
    · simp [hxS]

/-- Quantitative `L^s` bound on `S.indicator (g ^ r)` from an `L^m` bound on `S.indicator g`. -/
lemma eLpNorm_rpow_indicator_le {N : ℕ} {R_bound : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS_sub : S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y ∈ S, 0 ≤ g y)
    {m r s B : ℝ} (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hrs : r * s ≤ m) (hB : 0 ≤ B)
    (hg_bd : eLpNorm (S.indicator g) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal B) :
    eLpNorm (S.indicator (fun y ↦ g y ^ r)) (ENNReal.ofReal s) volume ≤
      ENNReal.ofReal ((B * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) ^
        (1 / (r * s) - 1 / m)) ^ r) := by
  have hrs_pos : 0 < r * s := mul_pos hr hs
  have hs_inv : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal r * (ENNReal.ofReal (r * s))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos hrs_pos,
      ← ENNReal.ofReal_mul hr.le]
    congr 1; field_simp [hr.ne', hs.ne']
  have h_rpow := TauCeti.eLpNorm_le_eLpNorm_rpow (μ := volume) (f := S.indicator g)
    (u := S.indicator (fun y ↦ g y ^ r)) (p := ENNReal.ofReal (r * s)) (s := ENNReal.ofReal s)
    hr.le ((hg_meas.pow_const r).aestronglyMeasurable.indicator hS_meas) hs_inv
    (ae_of_all _ fun y ↦ by
      by_cases hy : y ∈ S
      · simp [hy, Real.norm_eq_abs, abs_of_nonneg (hg_nn y hy),
          abs_of_nonneg (Real.rpow_nonneg (hg_nn y hy) r)]
      · simp [hy, Real.zero_rpow hr.ne'])
  have hexp_nn : 0 ≤ 1 / (r * s) - 1 / m := sub_nonneg.mpr (one_div_le_one_div_of_le hrs_pos hrs)
  have hvol_nn : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) :=
    ENNReal.toReal_nonneg
  have h_mon : eLpNorm (S.indicator g) (ENNReal.ofReal (r * s)) volume ≤
      ENNReal.ofReal (B * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) ^
        (1 / (r * s) - 1 / m)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.nullMeasurableSet] at hg_bd ⊢
    have h1 := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S)
      (f := g) (p := ENNReal.ofReal (r * s)) (q := ENNReal.ofReal m) (ENNReal.ofReal_le_ofReal hrs)
      hg_meas.aestronglyMeasurable.restrict
    rw [ENNReal.toReal_ofReal hrs_pos.le, ENNReal.toReal_ofReal hm.le, Measure.restrict_apply_univ]
      at h1
    have hvol_le : volume S ≤
        ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound)) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]; exact measure_mono hS_sub
    calc eLpNorm g (ENNReal.ofReal (r * s)) (volume.restrict S)
        ≤ eLpNorm g (ENNReal.ofReal m) (volume.restrict S) *
            volume S ^ (1 / (r * s) - 1 / m) := h1
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N))
            R_bound)) ^ (1 / (r * s) - 1 / m) := by gcongr
      _ = ENNReal.ofReal (B * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) ^
            (1 / (r * s) - 1 / m)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hvol_nn hexp_nn, ENNReal.ofReal_mul hB]
  exact h_rpow.trans ((ENNReal.rpow_le_rpow h_mon hr.le).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hB (Real.rpow_nonneg hvol_nn _)) hr.le))

/-- Adding a constant `c` on a bounded set `S ⊆ ball 0 R_bound` shifts `eLpNorm` quantitatively. -/
lemma eLpNorm_add_const_indicator_le {N : ℕ} {R_bound : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS_sub : S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {m B c : ℝ} (hm1 : 1 ≤ m) (hB : 0 ≤ B)
    (hg_bd : eLpNorm (S.indicator g) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal B) :
    eLpNorm (S.indicator (fun y ↦ g y + c)) (ENNReal.ofReal m) volume ≤
      ENNReal.ofReal (B + |c| * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) ^
        (1 / m)) := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hvol_nn : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) :=
    ENNReal.toReal_nonneg
  have heq : S.indicator (fun y ↦ g y + c) = S.indicator g + S.indicator (fun _ ↦ c) := by
    ext y; by_cases hy : y ∈ S <;> simp [hy]
  have hc_bd : eLpNorm (S.indicator (fun _ ↦ c)) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal
      (|c| * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) ^ (1 / m)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.nullMeasurableSet]
    have h_const := MeasureTheory.eLpNorm_le_of_ae_bound (μ := volume.restrict S)
      (p := ENNReal.ofReal m) (f := fun _ : EuclideanSpace ℝ (Fin N) ↦ c) (C := |c|)
      aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hm0.le] at h_const
    have h1 : volume S ≤
        ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound)) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]; exact measure_mono hS_sub
    calc eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) (ENNReal.ofReal m) (volume.restrict S)
        ≤ volume S ^ (m⁻¹ : ℝ) * ENNReal.ofReal |c| := h_const
      _ ≤ ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound)) ^ (m⁻¹ : ℝ) *
            ENNReal.ofReal |c| := by gcongr
      _ = ENNReal.ofReal (|c| * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R_bound) ^
            (1 / m)) := by
          rw [one_div, ENNReal.ofReal_rpow_of_nonneg hvol_nn (inv_nonneg.mpr hm0.le),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hvol_nn _), mul_comm]
  rw [heq]
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hm1)).trans
    ((add_le_add hg_bd hc_bd).trans_eq
      (ENNReal.ofReal_add hB (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hvol_nn _))).symm)

/-- Extracting integrability and an explicit set integral bound for `g ^ r` from an `eLpNorm`
bound on `S.indicator g`. -/
lemma integrable_rpow_and_integral_le_of_eLpNorm {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y ∈ S, 0 ≤ g y)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hg_bd : eLpNorm (S.indicator g) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal C) :
    Integrable (fun y ↦ g y ^ r) (volume.restrict S) ∧ ∫ y in S, g y ^ r ≤ C ^ r := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.nullMeasurableSet] at hg_bd
  have hmem : MemLp g (ENNReal.ofReal r) (volume.restrict S) := hg_bd.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun y ↦ g y ^ r) (volume.restrict S) := by
    have h1 := hmem.integrable_norm_rpow hr0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at h1
    exact h1.congr ((ae_restrict_mem hS_meas).mono fun y hy ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hg_nn y hy)])
  refine ⟨hint, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top
    hg_meas.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal hr.le] at hg_bd
  have hlin_le : (∫⁻ y in S, ‖g y‖ₑ ^ r) ≤ ENNReal.ofReal (C ^ r) := by
    have hpow := ENNReal.rpow_le_rpow hg_bd hr.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC hr.le] at hpow
    exact hpow
  have h_eq_lin : (∫⁻ y in S, ‖g y‖ₑ ^ r) = ENNReal.ofReal (∫ y in S, g y ^ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem hS_meas fun y hy ↦ Real.rpow_nonneg (hg_nn y hy) r)]
    exact lintegral_congr_ae ((ae_restrict_mem hS_meas).mono fun y hy ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn y hy),
        ENNReal.ofReal_rpow_of_nonneg (hg_nn y hy) hr.le])
  rwa [h_eq_lin, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC r)] at hlin_le

/-- Finiteness of `eLpNorm ((ball 0 4).indicator (‖·‖ ^ (2 - N)))` in `L^t` for
`0 < t < N / (N - 2)`. -/
lemma eLpNorm_ball4_norm_rpow_lt_top {N : ℕ} (hN : 3 ≤ N) {t : ℝ}
    (ht0 : 0 < t) (ht_crit : t < (N : ℝ) / ((N : ℝ) - 2)) :
    eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (2 - (N : ℝ)))) (ENNReal.ofReal t) volume < ⊤ := by
  obtain ⟨_, _, _, hN2, hfin, _⟩ := dim_propsPLP hN
  have hs : -((N : ℝ)) < (2 - (N : ℝ)) * t := by
    linarith [(mul_lt_mul_of_pos_left ht_crit hN2).trans_eq (mul_div_cancel₀ _ hN2.ne')]
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖‖y‖ ^ (2 - (N : ℝ))‖ ^ t)
      (volume.restrict (ball 0 4)) :=
    (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (E := EuclideanSpace ℝ (Fin N))
      (s := (2 - (N : ℝ)) * t) (R := 4) (by rw [hfin]; exact hs)).congr_fun
      (fun y _ ↦ by
        dsimp only
        rw [Real.rpow_mul (norm_nonneg y),
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)])
      measurableSet_ball
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  rw [← ENNReal.toReal_ofReal ht0.le] at hint
  exact ((MeasureTheory.integrable_norm_rpow_iff
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable.restrict
    (by simpa using ht0) ENNReal.ofReal_ne_top).mp hint).eLpNorm_lt_top

/-- Local integrability of `z ↦ ‖w - z‖ ^ s * g z` on bounded `S ⊆ ball 0 4` for bounded
measurable `g` and `s > -N`. -/
lemma integrableOn_norm_sub_rpow_mul_bdd {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS_sub : S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4) (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ z ∈ S, |g z| ≤ M)
    {s : ℝ} (hs : -((N : ℝ)) < s) (w : EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun z ↦ ‖w - z‖ ^ s * g z) S volume := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := s)
    (by rw [hfin]; exact hs) w (R := ‖w‖ + 4)
  have hsub : S ⊆ ball w (‖w‖ + 4) := fun z hz ↦ by
    have hz4 : ‖z‖ < 4 := mem_ball_zero_iff.mp (hS_sub hz)
    rw [mem_ball, dist_eq_norm]; calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ < ‖w‖ + 4 := by linarith
  have hk_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖w - z‖ ^ s)
      (volume.restrict S) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const s).aestronglyMeasurable.restrict
  refine ((hint_k.mono_set hsub).mul_const M).mono'
    (hk_meas.mul hg_meas.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem hS_meas] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left (hg_bd z hz) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Hardy–Littlewood–Sobolev `eLpNorm` inequality specialized to `EuclideanSpace ℝ (Fin N)`. -/
lemma exists_hls_const {N : ℕ} {α s r_I : ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α)
    (hs_gt1 : 1 < s) (hrI_pos : 0 < r_I) (hrI_eq : r_I⁻¹ = s⁻¹ - α / (N : ℝ)) :
    ∃ C_hls : ℝ≥0, ∀ h : EuclideanSpace ℝ (Fin N) → ℝ,
      eLpNorm (TauCeti.rieszPotential volume α h) (ENNReal.ofReal r_I) volume ≤
        (C_hls : ℝ≥0∞) * eLpNorm h (ENNReal.ofReal s) volume := by
  obtain ⟨_, _, _, _, hfin, _⟩ := dim_propsPLP hN
  let s_nn : ℝ≥0 := ⟨s, (zero_lt_one.trans hs_gt1).le⟩
  let rI_nn : ℝ≥0 := ⟨r_I, hrI_pos.le⟩
  obtain ⟨C_hls, hC_hls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin N)) (F := ℝ) volume hα₀ (p := s_nn) (q := rI_nn)
    (Subtype.mk_lt_mk.mpr hs_gt1) (by rw [hfin]; exact hrI_eq)
  refine ⟨C_hls, fun h ↦ ?_⟩
  have h1 := hC_hls h
  rwa [show (s_nn : ℝ≥0∞) = ENNReal.ofReal s from ENNReal.ofReal_coe_nnreal.symm,
    show (rI_nn : ℝ≥0∞) = ENNReal.ofReal r_I from ENNReal.ofReal_coe_nnreal.symm] at h1

/-- Quantitative HLS + Hölder bound for `(I_α[1_{S_src} g^p] + c_add) * g^q` on `S_tgt`. -/
lemma eLpNorm_riesz_mul_rpow_le {N : ℕ} {α p q m s r_I r_f c_add B_src B_tgt : ℝ}
    (hN : 3 ≤ N) (hp₀ : 0 < p) (hq₀ : 0 < q) (hm_gt1 : 1 < m) (hs_gt1 : 1 < s) (hrI_gt1 : 1 < r_I)
    (hps_le_m : p * s ≤ m) (hrf_eq : r_f⁻¹ = r_I⁻¹ + q / m)
    (hc_add : 0 ≤ c_add) (hB_src : 0 ≤ B_src) (hB_tgt : 0 ≤ B_tgt) {C_hls : ℝ≥0}
    (hC_hls : ∀ h : EuclideanSpace ℝ (Fin N) → ℝ,
      eLpNorm (TauCeti.rieszPotential volume α h) (ENNReal.ofReal r_I) volume ≤
        (C_hls : ℝ≥0∞) * eLpNorm h (ENNReal.ofReal s) volume)
    {S_src S_tgt : Set (EuclideanSpace ℝ (Fin N))}
    (hS_src_sub : S_src ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 8) (hS_src_m : MeasurableSet S_src)
    (hS_tgt_sub : S_tgt ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4) (hS_tgt_m : MeasurableSet S_tgt)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_src : eLpNorm (S_src.indicator g) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal B_src)
    (hg_tgt : eLpNorm (S_tgt.indicator g) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal B_tgt) :
    let h_src : EuclideanSpace ℝ (Fin N) → ℝ := S_src.indicator (fun y ↦ g y ^ p)
    (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α h_src x) ∧
      eLpNorm (S_tgt.indicator (fun x ↦
        ((TauCeti.rieszPotential volume α h_src x).toReal + c_add) * g x ^ q))
        (ENNReal.ofReal r_f) volume ≤
        ENNReal.ofReal (((C_hls : ℝ) *
          (B_src * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 8) ^
            (1 / (p * s) - 1 / m)) ^ p +
          c_add * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / r_I)) *
          (B_tgt * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^
            (1 / (q * (m / q)) - 1 / m)) ^ q) := by
  obtain ⟨hNpos, _, _, _, _, _⟩ := dim_propsPLP hN
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt1
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hrI_pos : 0 < r_I := zero_lt_one.trans hrI_gt1
  have hmq_pos : 0 < m / q := div_pos hm_pos hq₀
  let h_src : EuclideanSpace ℝ (Fin N) → ℝ := S_src.indicator (fun y ↦ g y ^ p)
  have hh_meas : Measurable h_src := (hg_meas.pow_const p).indicator hS_src_m
  let C_gp : ℝ := (B_src * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 8) ^
    (1 / (p * s) - 1 / m)) ^ p
  have hC_gp_nn : 0 ≤ C_gp := Real.rpow_nonneg (mul_nonneg hB_src (Real.rpow_nonneg
    ENNReal.toReal_nonneg _)) p
  have hI_eLp : eLpNorm (TauCeti.rieszPotential volume α h_src) (ENNReal.ofReal r_I) volume ≤
      ENNReal.ofReal ((C_hls : ℝ) * C_gp) := by
    calc eLpNorm (TauCeti.rieszPotential volume α h_src) (ENNReal.ofReal r_I) volume
        ≤ (C_hls : ℝ≥0∞) * eLpNorm h_src (ENNReal.ofReal s) volume := hC_hls h_src
      _ ≤ ENNReal.ofReal (C_hls : ℝ) * ENNReal.ofReal C_gp := by
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr
          exact eLpNorm_rpow_indicator_le hS_src_sub hS_src_m hg_meas (fun y _ ↦ hg_nn y) hm_pos
            hp₀ hs_pos hps_le_m hB_src hg_src
      _ = ENNReal.ofReal ((C_hls : ℝ) * C_gp) := (ENNReal.ofReal_mul (NNReal.coe_nonneg C_hls)).symm
  have hI_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α h_src x :=
    (TauCeti.ae_lt_top_of_eLpNorm_ne_top (by simpa using hrI_pos)
      (hI_eLp.trans_lt ENNReal.ofReal_lt_top).ne).mono fun x hx ↦
      (isRieszIntegrableAt_iff_rieszPotential_lt_top hNpos hh_meas.aestronglyMeasurable
        (ae_of_all _ fun y ↦
          Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (hg_nn _) p) y)).mpr hx
  refine ⟨hI_ae, ?_⟩
  let φ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (TauCeti.rieszPotential volume α h_src x).toReal
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ₀ x + c_add
  have hφ₀_meas : AEStronglyMeasurable φ₀ volume :=
    (TauCeti.aemeasurable_rieszPotential hh_meas.aestronglyMeasurable.eNorm).ennreal_toReal
      |>.aestronglyMeasurable
  have hφ₀_eLp : eLpNorm (S_tgt.indicator φ₀) (ENNReal.ofReal r_I) volume ≤
      ENNReal.ofReal ((C_hls : ℝ) * C_gp) :=
    (eLpNorm_mono_eNorm (hφ₀_meas.indicator hS_tgt_m) fun x ↦ by
      by_cases hx : x ∈ S_tgt <;> simp [hx]).trans ((eLpNorm_mono_eNorm hφ₀_meas fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le).trans hI_eLp)
  have hφ_eLp : eLpNorm (S_tgt.indicator φ) (ENNReal.ofReal r_I) volume ≤
      ENNReal.ofReal ((C_hls : ℝ) * C_gp + c_add *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / r_I)) := by
    have h1 := eLpNorm_add_const_indicator_le (c := c_add) hS_tgt_sub hS_tgt_m hrI_gt1.le
      (mul_nonneg (NNReal.coe_nonneg C_hls) hC_gp_nn) hφ₀_eLp
    rwa [abs_of_nonneg hc_add] at h1
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ g x ^ q
  let C_gq : ℝ := (B_tgt * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^
    (1 / (q * (m / q)) - 1 / m)) ^ q
  have hψ_eLp : eLpNorm (S_tgt.indicator ψ) (ENNReal.ofReal (m / q)) volume ≤ ENNReal.ofReal C_gq :=
    eLpNorm_rpow_indicator_le hS_tgt_sub hS_tgt_m hg_meas (fun y _ ↦ hg_nn y) hm_pos hq₀ hmq_pos
      (by field_simp [hq₀.ne']; rfl) hB_tgt hg_tgt
  have h_ht : ENNReal.HolderTriple (ENNReal.ofReal r_I) (ENNReal.ofReal (m / q))
      (ENNReal.ofReal r_f) := by
    have heq : ((ENNReal.ofReal r_I)⁻¹ + (ENNReal.ofReal (m / q))⁻¹)⁻¹ = ENNReal.ofReal r_f := by
      have hsum_pos : 0 < r_I⁻¹ + (m / q)⁻¹ := add_pos (inv_pos.mpr hrI_pos) (inv_pos.mpr hmq_pos)
      rw [← ENNReal.ofReal_inv_of_pos hrI_pos, ← ENNReal.ofReal_inv_of_pos hmq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hrI_pos.le) (inv_nonneg.mpr hmq_pos.le),
        ← ENNReal.ofReal_inv_of_pos hsum_pos]
      congr 1; rw [show (m / q)⁻¹ = q / m by field_simp [hm_pos.ne', hq₀.ne'], ← hrf_eq, inv_inv]
    exact heq ▸ ENNReal.HolderTriple.of (ENNReal.ofReal r_I) (ENNReal.ofReal (m / q))
  have h_prod := MeasureTheory.eLpNorm_smul_le_mul_eLpNorm
    (hφ₀_meas.add_const c_add |>.indicator hS_tgt_m)
    ((hg_meas.pow_const q).aestronglyMeasurable.indicator hS_tgt_m) (hpqr := h_ht)
  rw [show S_tgt.indicator φ • S_tgt.indicator ψ = S_tgt.indicator (fun x ↦ φ x * ψ x) from
    funext fun x ↦ by by_cases hx : x ∈ S_tgt <;> simp [hx]] at h_prod
  have hC_lhs_nn : 0 ≤ (C_hls : ℝ) * C_gp + c_add *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / r_I) := by positivity
  exact h_prod.trans ((mul_le_mul' hφ_eLp hψ_eLp).trans_eq (ENNReal.ofReal_mul hC_lhs_nn).symm)

end ParameterAndLpHelpers

section RescaledHelpers

/-- Uniform `L^{m₁}(ball 0 4)` bound for the rescaled Green potential
`w ↦ r^{N - 2} v(r • w)` for `0 < r ≤ 1 / 8`. -/
lemma eLpNorm_v_rescale_le {N : ℕ} (hN : 3 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_meas : Measurable v)
    {m₁ : ℝ} (hm₁ : (N : ℝ) / ((N : ℝ) - 2) < m₁) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 8) :
    eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator
      (fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w))) (ENNReal.ofReal m₁) volume ≤
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator v) (ENNReal.ofReal m₁) volume := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPLP hN
  have hm₁_pos : 0 < m₁ := lt_trans (div_pos hN0 hN2) hm₁
  have hsmul_ball : r⁻¹ • ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r) = ball 0 4 := by
    ext w; simp only [mem_smul_set, mem_ball_zero_iff]
    refine ⟨?_, fun hw ↦ ⟨r • w, ?_, inv_smul_smul₀ hr₀.ne' w⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact (inv_mul_lt_iff₀ hr₀).mpr (by linarith)
    · rw [norm_smul, Real.norm_of_nonneg hr₀.le]
      exact (mul_lt_mul_of_pos_left hw hr₀).trans_eq (mul_comm r 4)
  have hind : (ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator
      (fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w)) =
      (r ^ ((N : ℝ) - 2)) • (r⁻¹ • ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r)).indicator
        (fun w ↦ v ((r⁻¹)⁻¹ • w)) := by
    ext w; rw [hsmul_ball, inv_inv]
    by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 <;> simp [hw, smul_eq_mul]
  rw [hind, eLpNorm_const_smul, eLpNorm_smul_set_indicator_comp (inv_pos.mpr hr₀) hm₁_pos
    (ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r)) v, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg hr₀.le _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le _)]
  have hexp_pos : 0 ≤ (N : ℝ) - 2 - (N : ℝ) / m₁ := by
    have hmul : (N : ℝ) < m₁ * ((N : ℝ) - 2) := by
      calc (N : ℝ) = ((N : ℝ) / ((N : ℝ) - 2)) * ((N : ℝ) - 2) := (div_mul_cancel₀ _ hN2.ne').symm
        _ < m₁ * ((N : ℝ) - 2) := mul_lt_mul_of_pos_right hm₁ hN2
    have h1 : (N : ℝ) / m₁ < (N : ℝ) - 2 := (div_lt_iff₀ hm₁_pos).mpr (by linarith)
    linarith
  have hprod_le1 : r ^ ((N : ℝ) - 2) * (r⁻¹) ^ ((N : ℝ) / m₁) ≤ 1 := by
    rw [Real.inv_rpow hr₀.le, ← Real.rpow_neg hr₀.le, ← Real.rpow_add hr₀, ← sub_eq_add_neg]
    exact Real.rpow_le_one hr₀.le (by linarith) hexp_pos
  calc ENNReal.ofReal (r ^ ((N : ℝ) - 2) * (r⁻¹) ^ ((N : ℝ) / m₁)) *
        eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r)).indicator v)
          (ENNReal.ofReal m₁) volume
      ≤ ENNReal.ofReal 1 * eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator v)
          (ENNReal.ofReal m₁) volume := by
        gcongr; exact eLpNorm_indicator_mono_subset (ball_subset_ball (by linarith)) hv_meas
          measurableSet_ball _
    _ = _ := by simp

/-- Initial `L^t(ball 0 8)` membership of `u₊` and `L^{r₀}(ball 0 4)` (`1 < r₀ < N / 2`)
membership of `f` from `v ∈ L^{m₁}(ball 0 4)` (`t ≤ m₁`). -/
lemma exists_memLp_f_ball4 {N : ℕ} {α p q k M_out C_far8 m₁ t : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ht₁ : 1 < t) (ht_crit : t < (N : ℝ) / ((N : ℝ) - 2)) (hp_lt_t : p < t)
    (hpq_t : (p + q) / t - α / (N : ℝ) < 1) (hm₁_gt : t ≤ m₁)
    (hu_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) (hu_meas : Measurable u)
    (hu_out : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out)
    (hf_loc : LocallyIntegrable
      (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume)
    (heq_gp : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      u x = greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x +
        k * greenKernel x)
    (hv_mem : MemLp
      (greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q))
      (ENNReal.ofReal m₁) (volume.restrict (ball 0 4)))
    (hC_far8_nn : 0 ≤ C_far8)
    (hC_far8 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4,
      let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
        (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator (fun y ↦ max (u y) 0 ^ p)
      IsRieszIntegrableAt α g_far x ∧ rieszPotentialReal α g_far x ≤ C_far8) :
    let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
    let f : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
    MemLp uPos (ENNReal.ofReal t) (volume.restrict (ball 0 8)) ∧
      ∃ r₀ : ℝ, 1 < r₀ ∧ r₀ < (N : ℝ) / 2 ∧
        MemLp f (ENNReal.ofReal r₀) (volume.restrict (ball 0 4)) := by
  obtain ⟨hNpos, _, hN0, _, _, _⟩ := dim_propsPLP hN
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  let v : EuclideanSpace ℝ (Fin N) → ℝ := greenPotential f
  have huPos_meas : Measurable uPos := hu_meas.max measurable_const
  have huPos_nn : ∀ y, 0 ≤ uPos y := fun y ↦ le_max_right _ _
  have huPos_eq : ∀ x ≠ 0, uPos x = u x := fun x hx ↦ max_eq_left (hu_nn x hx)
  have ht_pos : 0 < t := zero_lt_one.trans ht₁
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le ht_pos hm₁_gt
  have hv_t : MemLp v (ENNReal.ofReal t) (volume.restrict (ball 0 4)) := by
    have h1 := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) (f := v)
      (p := ENNReal.ofReal t) (q := ENNReal.ofReal m₁)
      (ENNReal.ofReal_le_ofReal hm₁_gt) hv_mem.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal ht_pos.le, ENNReal.toReal_ofReal hm₁_pos.le,
      Measure.restrict_apply_univ] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top hv_mem.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le ht_pos hm₁_gt)) measure_ball_lt_top.ne))
  have huPos_b4 : MemLp uPos (ENNReal.ofReal t) (volume.restrict (ball 0 4)) := by
    have hae : uPos =ᵐ[volume.restrict (ball 0 4)] fun x ↦ v x + k * greenKernel x := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zeroPLP hNpos)] with x hx
      rw [huPos_eq x hx, heq_gp x hx]
    exact (hv_t.add (((memLp_greenKernel_of_lt hN ht₁.le ht_crit).const_mul k).mono_measure
      Measure.restrict_le_self)).ae_eq hae.symm
  have huPos_ann : MemLp uPos (ENNReal.ofReal t) (volume.restrict (ball 0 8 \ ball 0 4)) := by
    have hbd : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 4),
        ‖uPos x‖ ≤ M_out := by
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx
      have hx4 : 4 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
      rw [Real.norm_eq_abs, huPos_eq x (norm_ne_zero_iff.mp (by linarith))]
      exact hu_out x (by linarith)
    refine (MeasureTheory.eLpNorm_le_of_ae_bound (p := ENNReal.ofReal t)
      huPos_meas.aestronglyMeasurable.restrict hbd).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_) ENNReal.ofReal_lt_top)
    rw [Measure.restrict_apply_univ]
    exact (measure_ball_lt_top.trans_le' (measure_mono Set.sdiff_subset)).ne
  have huPos_b8 : MemLp uPos (ENNReal.ofReal t) (volume.restrict (ball 0 8)) := by
    rw [MemLp, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    have hsplit : (ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos =
        (ball 0 4).indicator uPos + (ball 0 8 \ ball 0 4).indicator uPos := by
      ext x
      by_cases hx4 : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4
      · have hx8 : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 := ball_subset_ball (by norm_num) hx4
        simp [hx4, hx8]
      · by_cases hx8 : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 <;> simp [hx4, hx8]
    rw [hsplit]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr ht₁.le)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · rwa [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    · rwa [eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet]
  refine ⟨huPos_b8, ?_⟩
  let ε_s : ℝ := min ((1 - q) / 4) ((1 - α / (N : ℝ)) / 2)
  have hε_s_pos : 0 < ε_s := lt_min (div_pos (sub_pos.mpr hq₁) (by norm_num))
    (half_pos (sub_pos.mpr ((div_lt_one hN0).mpr hαN)))
  let inv_s : ℝ := max (p / t) (α / (N : ℝ) + ε_s)
  let s : ℝ := inv_s⁻¹
  have hαN_lt1 : α / (N : ℝ) + ε_s < 1 := by
    linarith [min_le_right ((1 - q) / 4) ((1 - α / (N : ℝ)) / 2), (div_lt_one hN0).mpr hαN]
  have hinv_s_gt : α / (N : ℝ) < inv_s :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hε_s_pos) (le_max_right _ _)
  have hinv_s_lt1 : inv_s < 1 := max_lt ((div_lt_one ht_pos).mpr hp_lt_t) hαN_lt1
  have hs_gt1 : 1 < s := (one_lt_inv₀ (lt_trans (div_pos hα₀ hN0) hinv_s_gt)).mpr hinv_s_lt1
  have hps_le_t : p * s ≤ t := by
    calc p * s = p / inv_s := (div_eq_mul_inv p inv_s).symm
      _ ≤ p / (p / t) := div_le_div_of_nonneg_left hp₀.le (div_pos hp₀ ht_pos) (le_max_left _ _)
      _ = t := by field_simp [hp₀.ne', ht_pos.ne']
  let inv_rI : ℝ := inv_s - α / (N : ℝ)
  let r_I : ℝ := inv_rI⁻¹
  have hinv_rI_pos : 0 < inv_rI := sub_pos.mpr hinv_s_gt
  have hinv_rI_lt1 : inv_rI < 1 := by dsimp [inv_rI]; linarith [div_pos hα₀ hN0]
  have hrI_gt1 : 1 < r_I := (one_lt_inv₀ hinv_rI_pos).mpr hinv_rI_lt1
  let inv_rf : ℝ := inv_rI + q / t
  let r_f : ℝ := inv_rf⁻¹
  have hinv_rf_pos : 0 < inv_rf := add_pos hinv_rI_pos (div_pos hq₀ ht_pos)
  have hinv_rf_lt1 : inv_rf < 1 := by
    have hqt : q / t < q := (div_lt_iff₀ ht_pos).mpr (by nlinarith)
    dsimp [inv_rf, inv_rI, inv_s]
    rcases le_total (p / t) (α / (N : ℝ) + ε_s) with h | h
    · rw [max_eq_right h]; linarith [min_le_left ((1 - q) / 4) ((1 - α / (N : ℝ)) / 2)]
    · rw [max_eq_left h]
      linarith [show p / t - α / (N : ℝ) + q / t = (p + q) / t - α / (N : ℝ) by ring]
  have hrf_gt1 : 1 < r_f := (one_lt_inv₀ hinv_rf_pos).mpr hinv_rf_lt1
  have hrf_pos : 0 < r_f := zero_lt_one.trans hrf_gt1
  obtain ⟨C_hls, hC_hls⟩ := exists_hls_const hN hα₀ hs_gt1 (zero_lt_one.trans hrI_gt1)
    (by simp [r_I, s, inv_rI])
  let B8 : ℝ := (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
    (ENNReal.ofReal t) volume).toReal
  have hB8_lt : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
      (ENNReal.ofReal t) volume < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact huPos_b8.eLpNorm_lt_top
  have hB8_bd : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
      (ENNReal.ofReal t) volume ≤ ENNReal.ofReal B8 := (ENNReal.ofReal_toReal hB8_lt.ne).ge
  have hB4_bd : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator uPos)
      (ENNReal.ofReal t) volume ≤ ENNReal.ofReal B8 :=
    (eLpNorm_indicator_mono_subset (ball_subset_ball (by norm_num) :
      ball (0 : EuclideanSpace ℝ (Fin N)) 4 ⊆ ball 0 8)
      huPos_meas measurableSet_ball _).trans hB8_bd
  obtain ⟨hg_near_ae, h_prod_bd⟩ := eLpNorm_riesz_mul_rpow_le (r_f := r_f) hN hp₀ hq₀ ht₁ hs_gt1
    hrI_gt1 hps_le_t (by simp only [r_f, r_I, inv_rf, inv_inv]) hC_far8_nn ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hC_hls Subset.rfl measurableSet_ball Subset.rfl measurableSet_ball
    huPos_meas huPos_nn hB8_bd hB4_bd
  have hf_b4_mem : MemLp f (ENNReal.ofReal r_f)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) := by
    rw [MemLp, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    have hf_le_ae : ∀ᵐ x ∂volume,
        ‖(ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator f x‖ ≤
        ‖(ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator (fun x ↦
          ((TauCeti.rieszPotential volume α
            ((ball 0 8).indicator (fun y ↦ uPos y ^ p)) x).toReal +
            C_far8) * uPos x ^ q) x‖ := by
      filter_upwards [ae_ne_zeroPLP hNpos, hg_near_ae] with x hx0 hx_near
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4
      · simp only [Set.indicator_of_mem hx]
        obtain ⟨hx_far, hx_far_le⟩ := hC_far8 x hx
        have huPosp_ae : (fun z ↦ uPos z ^ p) =ᵐ[volume] (fun z ↦ u z ^ p) :=
          (ae_ne_zeroPLP hNpos).mono fun z hz ↦ by dsimp only; rw [huPos_eq z hz]
        have hI_eq : rieszPotentialReal α (fun z ↦ u z ^ p) x =
            (TauCeti.rieszPotential volume α
              ((ball 0 8).indicator (fun y ↦ uPos y ^ p)) x).toReal +
              rieszPotentialReal α ((ball 0 8)ᶜ.indicator (fun y ↦ uPos y ^ p)) x := by
          calc rieszPotentialReal α (fun z ↦ u z ^ p) x
              = rieszPotentialReal α (fun z ↦ uPos z ^ p) x :=
                (rieszPotentialReal_congr_ae huPosp_ae).symm
            _ = rieszPotentialReal α ((ball 0 8).indicator (fun y ↦ uPos y ^ p) +
                  (ball 0 8)ᶜ.indicator (fun y ↦ uPos y ^ p)) x := by
                congr 1; ext y; by_cases hy : y ∈ ball 0 8 <;> simp [hy]
            _ = rieszPotentialReal α ((ball 0 8).indicator (fun y ↦ uPos y ^ p)) x +
                  rieszPotentialReal α ((ball 0 8)ᶜ.indicator (fun y ↦ uPos y ^ p)) x :=
                rieszPotentialReal_add hx_near hx_far
            _ = _ := by
                rw [rieszPotentialReal_eq_toReal_rieszPotential hNpos
                  (ae_of_all _ fun y ↦
                    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) y)
                  hx_near]
        have hf_x_nn : 0 ≤ f x := mul_nonneg (rieszPotentialReal_nonneg_of_ae (huPosp_ae.symm.mono
          fun z hz ↦ by dsimp only at hz; rw [hz]; exact Real.rpow_nonneg (huPos_nn z) p))
          (Real.rpow_nonneg (hu_nn x hx0) q)
        have hI_le : rieszPotentialReal α (fun z ↦ u z ^ p) x ≤
            (TauCeti.rieszPotential volume α
              ((ball 0 8).indicator (fun y ↦ uPos y ^ p)) x).toReal +
              C_far8 := by rw [hI_eq]; exact add_le_add_right hx_far_le _
        have hφ_nn : 0 ≤ (TauCeti.rieszPotential volume α
            ((ball 0 8).indicator (fun y ↦ uPos y ^ p)) x).toReal + C_far8 :=
          add_nonneg ENNReal.toReal_nonneg hC_far8_nn
        rw [Real.norm_of_nonneg hf_x_nn, Real.norm_of_nonneg (mul_nonneg hφ_nn
          (Real.rpow_nonneg (huPos_nn x) q))]
        dsimp [f]; rw [← huPos_eq x hx0]
        exact mul_le_mul_of_nonneg_right hI_le (Real.rpow_nonneg (huPos_nn x) q)
      · simp [hx]
    exact ((MeasureTheory.eLpNorm_mono_ae (hf_loc.aestronglyMeasurable.indicator measurableSet_ball)
      hf_le_ae).trans h_prod_bd).trans_lt ENNReal.ofReal_lt_top
  let r₀ : ℝ := min r_f ((1 + (N : ℝ) / 2) / 2)
  have hmid1 : 1 < (1 + (N : ℝ) / 2) / 2 := by linarith
  have hmid2 : (1 + (N : ℝ) / 2) / 2 < (N : ℝ) / 2 := by linarith
  have hr₀_gt1 : 1 < r₀ := lt_min hrf_gt1 hmid1
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr₀_le : r₀ ≤ r_f := min_le_left _ _
  refine ⟨r₀, hr₀_gt1, lt_of_le_of_lt (min_le_right _ _) hmid2, ?_⟩
  rw [MemLp]
  have h_le := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) (f := f)
    (p := ENNReal.ofReal r₀) (q := ENNReal.ofReal r_f)
    (ENNReal.ofReal_le_ofReal hr₀_le) hf_loc.aestronglyMeasurable.restrict
  rw [ENNReal.toReal_ofReal hr₀_pos.le, ENNReal.toReal_ofReal hrf_pos.le,
    Measure.restrict_apply_univ] at h_le
  exact h_le.trans_lt (ENNReal.mul_lt_top hf_b4_mem.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hr₀_pos hr₀_le)) measure_ball_lt_top.ne))

/-- Pointwise off-diagonal bound on `∫_{T \ S} ‖z - w‖^s g(w)` when `δ ≤ ‖z - w‖` on `T \ S`. -/
lemma setIntegral_norm_sub_rpow_mul_compl_le {N : ℕ}
    {T S : Set (EuclideanSpace ℝ (Fin N))} (hT_m : MeasurableSet T) (hS_m : MeasurableSet S)
    {z : EuclideanSpace ℝ (Fin N)} {δ s : ℝ}
    (hs : s ≤ 0) (hδ : 0 < δ) (hdist : ∀ w ∈ T \ S, δ ≤ ‖z - w‖)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_nn : ∀ w ∈ T, 0 ≤ g w) (hg_int : IntegrableOn g T volume)
    (hint : IntegrableOn (fun w ↦ ‖z - w‖ ^ s * g w) (T \ S) volume) :
    ∫ w in T \ S, ‖z - w‖ ^ s * g w ≤ δ ^ s * ∫ w in T, g w := by
  have h1 : ∫ w in T \ S, ‖z - w‖ ^ s * g w ≤ δ ^ s * ∫ w in T \ S, g w := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint ((hg_int.mono_set Set.sdiff_subset).const_mul _) (hT_m.diff hS_m)
      fun w hw ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ (hdist w hw) hs)
        (hg_nn w hw.1)
  have h2 : ∫ w in T \ S, g w ≤ ∫ w in T, g w :=
    setIntegral_mono_set hg_int (ae_restrict_of_forall_mem hT_m hg_nn)
      (Eventually.of_forall Set.sdiff_subset)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hδ.le _))

/-- Hölder bound for `∫_S g(y) ‖y‖^s` on `S ⊆ ball 0 4`. -/
lemma setIntegral_mul_rpow_holder_of_bound {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_m : MeasurableSet S)
    (hS_sub4 : S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4) {s r_g r' C_g M : ℝ}
    (hconj : Real.HolderConjugate r_g r') {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hC_g : 0 ≤ C_g)
    (hg_int : Integrable (fun y ↦ g y ^ r_g) (volume.restrict (ball 0 4)))
    (hg_le : ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4, g y ^ r_g ≤ C_g ^ r_g)
    (hB_int_base : IntegrableOn (fun y ↦ ‖y‖ ^ (s * r')) S volume)
    (hB_le : ∫ y in S, ‖y‖ ^ (s * r') ≤ M) :
    Integrable (fun y ↦ g y * ‖y‖ ^ s) (volume.restrict S) ∧
      ∫ y in S, g y * ‖y‖ ^ s ≤ C_g * M ^ (1 / r') := by
  have hB_int :
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ (‖y‖ ^ s) ^ r') (volume.restrict S) :=
    hB_int_base.congr_fun (fun y _ ↦ by dsimp only; rw [← Real.rpow_mul (norm_nonneg y)]) hS_m
  have hr_g_pos : 0 < r_g := hconj.pos
  have hr'_pos : 0 < r' := hconj.symm.pos
  have h_hol := setIntegral_mul_le_holder hg_meas.aestronglyMeasurable.restrict
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable.restrict
    (ae_of_all _ hg_nn) (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) s)
    hconj (hg_int.mono_measure (Measure.restrict_mono hS_sub4 le_rfl)) hB_int
  have hA_le : (∫ y in S, g y ^ r_g) ^ (1 / r_g) ≤ C_g := by
    have h1 : ∫ y in S, g y ^ r_g ≤ C_g ^ r_g := (setIntegral_mono_set hg_int
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (hg_nn y) _) (Eventually.of_forall hS_sub4)).trans hg_le
    calc (∫ y in S, g y ^ r_g) ^ (1 / r_g) ≤ (C_g ^ r_g) ^ (1 / r_g) := Real.rpow_le_rpow
          (setIntegral_nonneg hS_m fun y _ ↦ Real.rpow_nonneg (hg_nn y) _) h1 (by positivity)
      _ = C_g := by rw [← Real.rpow_mul hC_g, mul_one_div_cancel hconj.pos.ne', Real.rpow_one]
  have hB_nn : 0 ≤ ∫ y in S, (‖y‖ ^ s) ^ r' := setIntegral_nonneg hS_m fun _ _ ↦
    Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _
  have hB_pow : (∫ y in S, (‖y‖ ^ s) ^ r') ^ (1 / r') ≤ M ^ (1 / r') := by
    refine Real.rpow_le_rpow hB_nn ?_ (by positivity)
    calc ∫ y in S, (‖y‖ ^ s) ^ r' = ∫ y in S, ‖y‖ ^ (s * r') :=
          setIntegral_congr_fun hS_m fun y _ ↦ (Real.rpow_mul (norm_nonneg y) _ _).symm
      _ ≤ M := hB_le
  exact ⟨h_hol.1, h_hol.2.trans (mul_le_mul hA_le hB_pow (Real.rpow_nonneg hB_nn _) hC_g)⟩

/-- Exterior Hölder scaling estimate for `∫_S g(y) ‖y‖^s` when `S ⊆ ball 0 4 \ closedBall 0 R`
and `s * r' < -N`. -/
lemma setIntegral_norm_rpow_mul_compl_closedBall_le {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_m : MeasurableSet S)
    (hS_sub4 : S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4) {R s r_g r' C_g : ℝ}
    (hR : 0 < R) (hS_subc : S ⊆ (closedBall 0 R)ᶜ) (hN : 3 ≤ N)
    (hconj : Real.HolderConjugate r_g r')
    (hsr' : s * r' < -(N : ℝ)) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y) (hC_g : 0 ≤ C_g)
    (hg_int : Integrable (fun y ↦ g y ^ r_g) (volume.restrict (ball 0 4)))
    (hg_le : ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4, g y ^ r_g ≤ C_g ^ r_g) :
    Integrable (fun y ↦ g y * ‖y‖ ^ s) (volume.restrict S) ∧
      ∫ y in S, g y * ‖y‖ ^ s ≤ C_g * (R ^ (((N : ℝ) + s * r') / r') *
        (∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖z‖ ^ (s * r')) ^ (1 / r')) := by
  obtain ⟨_, _, _, _, hfin, _⟩ := dim_propsPLP hN
  have hr'_pos : 0 < r' := hconj.symm.pos
  have hint_ext : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (s * r'))
      (closedBall 0 R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).mpr
      (by rw [hfin]; exact hsr')
  let I_ext : ℝ := ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖z‖ ^ (s * r')
  have hI_ext_nn : 0 ≤ I_ext := setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have h_res := setIntegral_mul_rpow_holder_of_bound hS_m hS_sub4 hconj hg_meas hg_nn hC_g hg_int
    hg_le (hint_ext.mono_set hS_subc) ((setIntegral_mono_set hint_ext
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) _)
      (Eventually.of_forall hS_subc)).trans_eq (setIntegral_compl_closedBall_norm_rpow hR))
  refine ⟨h_res.1, h_res.2.trans_eq ?_⟩
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hI_ext_nn, ← Real.rpow_mul hR.le, mul_one_div]

/-- Local Hölder estimate for `∫_S g(y) ‖y‖^s` when `S ⊆ ball 0 4` and `-N < s * r'`. -/
lemma setIntegral_norm_rpow_mul_ball4_le {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_m : MeasurableSet S)
    (hS_sub4 : S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4) {s r_g r' C_g : ℝ}
    (hN : 3 ≤ N) (hconj : Real.HolderConjugate r_g r') (hsr' : -(N : ℝ) < s * r')
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hC_g : 0 ≤ C_g) (hg_int : Integrable (fun y ↦ g y ^ r_g) (volume.restrict (ball 0 4)))
    (hg_le : ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4, g y ^ r_g ≤ C_g ^ r_g) :
    Integrable (fun y ↦ g y * ‖y‖ ^ s) (volume.restrict S) ∧
      ∫ y in S, g y * ‖y‖ ^ s ≤ C_g *
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 4, ‖z‖ ^ (s * r')) ^ (1 / r') := by
  obtain ⟨_, _, _, _, hfin, _⟩ := dim_propsPLP hN
  have hint_b4 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (s * r'))
      (ball 0 4) volume :=
    TauCeti.integrableOn_norm_rpow_ball (mu := volume) (by rw [hfin]; exact hsr')
  exact setIntegral_mul_rpow_holder_of_bound hS_m hS_sub4 hconj hg_meas hg_nn hC_g hg_int hg_le
    (hint_b4.mono_set hS_sub4) (setIntegral_mono_set hint_b4 (ae_of_all _ fun y ↦
      Real.rpow_nonneg (norm_nonneg y) _) (Eventually.of_forall hS_sub4))

/-- Rescaled Green-potential split over `ball 0 2 \ ball 0 (1 / 8)` valid uniformly for
`3 / 16 ≤ ‖w‖ ≤ 31 / 16` and `0 < r ≤ 1 / 8`. -/
lemma v_rescale_piece123_le {N : ℕ} {M_f r₀ : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hM_f : 0 ≤ M_f) (hr₀_gt1 : 1 < r₀) (hr₀_lt : r₀ < (N : ℝ) / 2)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f ({0}ᶜ)) (hf_loc : LocallyIntegrable f volume)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_far : ∀ y, 4 ≤ ‖y‖ → f y ≤ M_f)
    (hf_green_int : ∀ x ≠ 0, IsGreenIntegrableAt f x)
    (hf_b4_mem : MemLp f (ENNReal.ofReal r₀) (volume.restrict (ball 0 4))) :
    ∃ C_123 ≥ 0, ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin N)),
      0 < r → r ≤ 1 / 8 → 3 / 16 ≤ ‖w‖ → ‖w‖ ≤ 31 / 16 →
      0 ≤ r ^ ((N : ℝ) - 2) * greenPotential f (r • w) ∧
      r ^ ((N : ℝ) - 2) * greenPotential f (r • w) ≤ C_123 + newtonianConst N *
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
          ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPLP hN
  let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  let r₀' : ℝ := (1 - r₀⁻¹)⁻¹
  have hr₀_conj : Real.HolderConjugate r₀ r₀' :=
    Real.holderConjugate_iff.mpr ⟨hr₀_gt1, by simp [r₀']⟩
  have hr₀'_pos : 0 < r₀' := hr₀_conj.symm.pos
  have hexp_ext : (2 - (N : ℝ)) * r₀' < -(N : ℝ) := by
    have h1 : 2 / (N : ℝ) < r₀⁻¹ := by rw [← one_div r₀, div_lt_div_iff₀ hN0 hr₀_pos]; linarith
    have h2 : r₀'⁻¹ < ((N : ℝ) - 2) / (N : ℝ) := by
      rw [show ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) by field_simp [hN0.ne'],
        show r₀'⁻¹ = 1 - r₀⁻¹ by simp [r₀']]
      linarith
    have h3 : (N : ℝ) / ((N : ℝ) - 2) < r₀' :=
      (inv_div _ _).symm.trans_lt ((inv_strictAnti₀ (by positivity) h2).trans_eq (inv_inv _))
    linarith [(div_mul_cancel₀ (N : ℝ) hN2.ne').symm.trans_lt (mul_lt_mul_of_pos_right h3 hN2)]
  have h_eLp4_lt : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator f)
      (ENNReal.ofReal r₀) volume < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact hf_b4_mem.eLpNorm_lt_top
  let C_fr0 : ℝ := (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator f)
    (ENNReal.ofReal r₀) volume).toReal
  obtain ⟨hf_rpow_int, hf_rpow_le⟩ := integrable_rpow_and_integral_le_of_eLpNorm
    (S := ball (0 : EuclideanSpace ℝ (Fin N)) 4) measurableSet_ball hf_meas (fun y _ ↦ hf_nn y)
    hr₀_pos ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h_eLp4_lt.ne).ge
  let I_ext : ℝ :=
    ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖z‖ ^ ((2 - (N : ℝ)) * r₀')
  let I_f4 : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4, f y
  have hf_b4_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin N)) 4) volume :=
    (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 4)).mono_set ball_subset_closedBall
  have hC_k : 0 ≤ newtonianConst N := (newtonianConst_pos hN).le
  have hI_ext_nn : 0 ≤ I_ext := setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hI_f4_nn : 0 ≤ I_f4 := setIntegral_nonneg measurableSet_ball fun y _ ↦ hf_nn y
  let C_2 : ℝ := newtonianConst N * (32 : ℝ) ^ ((N : ℝ) - 2) * C_fr0 * I_ext ^ (1 / r₀')
  let C_3 : ℝ := newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2) * I_f4
  refine ⟨M_f + C_2 + C_3, by dsimp [C_2, C_3]; positivity, fun r w hr₀ hr₁ hw_low hw_up ↦ ?_⟩
  have hrw_ne : r • w ≠ 0 := smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))
  refine ⟨mul_nonneg (Real.rpow_nonneg hr₀.le _) (greenPotential_nonneg hf_nn), ?_⟩
  have hint_gp : Integrable (fun y ↦ greenKernel (r • w - y) * f y) volume :=
    (isGreenIntegrableAt_iff _ _).mp (hf_green_int (r • w) hrw_ne)
  let P₁ : Set (EuclideanSpace ℝ (Fin N)) := (ball 0 4)ᶜ
  let P₂ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (2 * r)
  let P₃ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (r / 8)
  let P₄ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (2 * r) \ ball 0 (r / 8)
  have hP₃_m : MeasurableSet P₃ := measurableSet_ball
  have hP₄_m : MeasurableSet P₄ := measurableSet_ball.diff measurableSet_ball
  have hP₂_m : MeasurableSet P₂ := measurableSet_ball.diff measurableSet_ball
  have hP₁_m : MeasurableSet P₁ := measurableSet_ball.compl
  have h34_u : P₃ ∪ P₄ = ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r) :=
    Set.union_sdiff_cancel (ball_subset_ball (by linarith))
  have h234_u : (P₃ ∪ P₄) ∪ P₂ = ball (0 : EuclideanSpace ℝ (Fin N)) 4 := by
    rw [h34_u]; exact Set.union_sdiff_cancel (ball_subset_ball (by linarith))
  have h_split : greenPotential f (r • w) =
      (∫ y in P₁, greenKernel (r • w - y) * f y) + (∫ y in P₂, greenKernel (r • w - y) * f y) +
      (∫ y in P₃, greenKernel (r • w - y) * f y) + (∫ y in P₄, greenKernel (r • w - y) * f y) := by
    rw [greenPotential_def, ← setIntegral_univ,
      ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 4),
      setIntegral_union disjoint_compl_right hP₁_m hint_gp.integrableOn hint_gp.integrableOn]
    conv_lhs =>
      arg 1; rw [← h234_u, setIntegral_union (by rw [h34_u]; exact disjoint_sdiff_self_right) hP₂_m
        hint_gp.integrableOn hint_gp.integrableOn, setIntegral_union disjoint_sdiff_self_right hP₄_m
        hint_gp.integrableOn hint_gp.integrableOn]
    dsimp [P₁]; ring
  have hrN2_le1 : r ^ ((N : ℝ) - 2) ≤ 1 := Real.rpow_le_one hr₀.le (by linarith) hN2.le
  have hrN2_nn : 0 ≤ r ^ ((N : ℝ) - 2) := Real.rpow_nonneg hr₀.le _
  have hI₁ : r ^ ((N : ℝ) - 2) * ∫ y in P₁, greenKernel (r • w - y) * f y ≤ M_f := by
    have h1 :
        ∫ y in P₁, greenKernel (r • w - y) * f y ≤ M_f * ∫ y in P₁, greenKernel (r • w - y) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_gp.integrableOn
        ((integrable_greenKernel.comp_sub_left _).const_mul M_f).integrableOn hP₁_m fun y hy ↦ by
        rw [mul_comm M_f]
        exact mul_le_mul_of_nonneg_left
          (hf_far y (by simpa [P₁, mem_ball_zero_iff, not_lt] using hy)) (greenKernel_nonneg _)
    have h2 : ∫ y in P₁, greenKernel (r • w - y) ≤ 1 :=
      (setIntegral_le_integral (integrable_greenKernel.comp_sub_left _)
        (ae_of_all _ fun _ ↦ greenKernel_nonneg _)).trans_eq
        (by rw [integral_sub_left_eq_self (greenKernel (N := N)), integral_greenKernel])
    exact (mul_le_mul hrN2_le1 (h1.trans (mul_le_mul_of_nonneg_left h2 hM_f))
      (setIntegral_nonneg hP₁_m fun y _ ↦ mul_nonneg (greenKernel_nonneg _) (hf_nn y))
      zero_le_one).trans_eq (by ring)
  have hI₂ : r ^ ((N : ℝ) - 2) * ∫ y in P₂, greenKernel (r • w - y) * f y ≤ C_2 := by
    obtain ⟨h_hol_int, h_hol_le⟩ := setIntegral_norm_rpow_mul_compl_closedBall_le hP₂_m
      Set.sdiff_subset hr₀ (fun y hy ↦ by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        have : 2 * r ≤ ‖y‖ := by simpa [P₂, mem_ball_zero_iff, not_lt] using hy.2
        linarith) hN hr₀_conj hexp_ext hf_meas hf_nn ENNReal.toReal_nonneg hf_rpow_int hf_rpow_le
    have hpt2 : ∀ y ∈ P₂, greenKernel (r • w - y) * f y ≤
        (newtonianConst N * (32 : ℝ) ^ ((N : ℝ) - 2)) * (f y * ‖y‖ ^ (2 - (N : ℝ))) := fun y hy ↦ by
      have hy2r : 2 * r ≤ ‖y‖ := by simpa [P₂, mem_ball_zero_iff, not_lt] using hy.2
      have hy_pos : 0 < ‖y‖ := by linarith
      have hrwn : ‖r • w‖ ≤ (31 / 16) * r := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le]; nlinarith [hw_up]
      have hdist : ‖y‖ / 32 ≤ ‖r • w - y‖ := by
        have := norm_add_le (y - r • w) (r • w); rw [sub_add_cancel, norm_sub_rev] at this; linarith
      have hker : greenKernel (r • w - y) ≤
          newtonianConst N * (32 : ℝ) ^ ((N : ℝ) - 2) * ‖y‖ ^ (2 - (N : ℝ)) := by
        refine (greenKernel_le_newtonianKernel hN _).trans ?_
        rw [newtonianKernel_eq_newtonianConst_mul]
        calc newtonianConst N * ‖r • w - y‖ ^ (2 - (N : ℝ))
            ≤ newtonianConst N * (‖y‖ / 32) ^ (2 - (N : ℝ)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (div_pos hy_pos (by norm_num)) hdist (by linarith)) hC_k
          _ = newtonianConst N * (32 : ℝ) ^ ((N : ℝ) - 2) * ‖y‖ ^ (2 - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le,
                ← Real.rpow_neg_one (32 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32),
                show (-1 : ℝ) * (2 - (N : ℝ)) = (N : ℝ) - 2 by ring, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hker (hf_nn y)).trans_eq (by ring)
    have h_mono : ∫ y in P₂, greenKernel (r • w - y) * f y ≤
        (newtonianConst N * (32 : ℝ) ^ ((N : ℝ) - 2)) * ∫ y in P₂, f y * ‖y‖ ^ (2 - (N : ℝ)) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_gp.integrableOn (h_hol_int.const_mul _) hP₂_m hpt2
    have hrpow_le1 : r ^ ((N : ℝ) - 2) * r ^ (((N : ℝ) + (2 - (N : ℝ)) * r₀') / r₀') ≤ 1 := by
      rw [← Real.rpow_add hr₀, show (N : ℝ) - 2 + ((N : ℝ) + (2 - (N : ℝ)) * r₀') / r₀' =
        (N : ℝ) / r₀' by field_simp [hr₀'_pos.ne']; ring]
      exact Real.rpow_le_one hr₀.le (by linarith) (div_nonneg hN0.le hr₀'_pos.le)
    calc r ^ ((N : ℝ) - 2) * ∫ y in P₂, greenKernel (r • w - y) * f y
        ≤ (r ^ ((N : ℝ) - 2) * r ^ (((N : ℝ) + (2 - (N : ℝ)) * r₀') / r₀')) * C_2 :=
          (mul_le_mul_of_nonneg_left
            (h_mono.trans (mul_le_mul_of_nonneg_left h_hol_le (by positivity)))
            hrN2_nn).trans_eq (by dsimp [C_2]; ring)
      _ ≤ 1 * C_2 := mul_le_mul_of_nonneg_right hrpow_le1 (by dsimp [C_2]; positivity)
      _ = C_2 := one_mul _
  have hI₃ : r ^ ((N : ℝ) - 2) * ∫ y in P₃, greenKernel (r • w - y) * f y ≤ C_3 := by
    have hpt3 : ∀ y ∈ P₃, greenKernel (r • w - y) * f y ≤
        newtonianConst N * (r / 16) ^ (2 - (N : ℝ)) * f y := fun y hy ↦ by
      have hy_lt : ‖y‖ < r / 8 := mem_ball_zero_iff.mp hy
      have hrw_ge : (3 / 16) * r ≤ ‖r • w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le]; nlinarith [hw_low]
      have hdist : r / 16 ≤ ‖r • w - y‖ := by
        have := norm_add_le (r • w - y) y; rw [sub_add_cancel] at this; linarith
      refine mul_le_mul_of_nonneg_right ((greenKernel_le_newtonianKernel hN _).trans ?_) (hf_nn y)
      rw [newtonianKernel_eq_newtonianConst_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by linarith)) hC_k
    have hP₃_sub4 : P₃ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := ball_subset_ball (by linarith)
    have h1 : ∫ y in P₃, greenKernel (r • w - y) * f y ≤
        newtonianConst N * (r / 16) ^ (2 - (N : ℝ)) * I_f4 := by
      have h_le := setIntegral_mono_on hint_gp.integrableOn
        ((hf_b4_int.mono_set hP₃_sub4).const_mul (newtonianConst N * (r / 16) ^ (2 - (N : ℝ))))
        hP₃_m hpt3
      rw [integral_const_mul] at h_le
      calc ∫ y in P₃, greenKernel (r • w - y) * f y
          ≤ newtonianConst N * (r / 16) ^ (2 - (N : ℝ)) * ∫ y in P₃, f y := h_le
        _ ≤ newtonianConst N * (r / 16) ^ (2 - (N : ℝ)) * I_f4 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hf_b4_int (ae_of_all _ hf_nn) (Eventually.of_forall hP₃_sub4))
              (mul_nonneg hC_k (Real.rpow_nonneg (div_nonneg hr₀.le (by norm_num)) _))
    have hpow : r ^ ((N : ℝ) - 2) * (r / 16) ^ (2 - (N : ℝ)) = (16 : ℝ) ^ ((N : ℝ) - 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr₀.le (by norm_num), ← Real.rpow_neg_one (16 : ℝ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), ← mul_assoc, ← Real.rpow_add hr₀,
        show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
      congr 1; ring
    calc r ^ ((N : ℝ) - 2) * ∫ y in P₃, greenKernel (r • w - y) * f y
        ≤ newtonianConst N * (r ^ ((N : ℝ) - 2) * (r / 16) ^ (2 - (N : ℝ))) * I_f4 :=
          (mul_le_mul_of_nonneg_left h1 hrN2_nn).trans_eq (by ring)
      _ = C_3 := by rw [hpow]
  have hI₄ : r ^ ((N : ℝ) - 2) * ∫ y in P₄, greenKernel (r • w - y) * f y ≤ newtonianConst N *
      ∫ z in Z_ann, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
    have hP₄_eq : r • Z_ann = P₄ := by
      dsimp [Z_ann, P₄]; rw [smul_annulus hr₀, show r * (1 / 8) = r / 8 by ring, mul_comm r 2]
    obtain ⟨M_rz, hM_rz⟩ : ∃ M_rz : ℝ, ∀ y ∈ P₄, |f y| ≤ M_rz := by
      let K_rz : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 (2 * r) \ ball 0 (r / 8)
      have hK_sub : K_rz ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
        mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
          have : r / 8 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy.2
          linarith))
      obtain ⟨M_rz, hM_rz⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * r)).diff
        (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := r / 8)))
        |>.exists_bound_of_continuousOn (hf_cont.mono hK_sub)
      exact ⟨M_rz, fun y hy ↦ by
        simpa [Real.norm_eq_abs] using hM_rz y ⟨ball_subset_closedBall hy.1, hy.2⟩⟩
    have hint_rw := integrableOn_norm_sub_rpow_mul_bdd (Set.sdiff_subset.trans (ball_subset_ball
      (by linarith))) hP₄_m hf_meas hM_rz (s := 2 - (N : ℝ)) (by linarith) (r • w)
    have h_ker_le : ∫ y in P₄, greenKernel (r • w - y) * f y ≤
        newtonianConst N * ∫ y in P₄, ‖r • w - y‖ ^ (2 - (N : ℝ)) * f y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_gp.integrableOn (hint_rw.const_mul _) hP₄_m fun y _ ↦
        (mul_le_mul_of_nonneg_right ((greenKernel_le_newtonianKernel hN (r • w - y)).trans_eq
          (newtonianKernel_eq_newtonianConst_mul _)) (hf_nn y)).trans_eq (by ring)
    have hchg := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖r • w - y‖ ^ (2 - (N : ℝ)) * f y) Z_ann hr₀
    rw [hP₄_eq, finrank_euclideanSpace_fin, smul_eq_mul] at hchg
    have h_eq_smul : ∫ y in P₄, ‖r • w - y‖ ^ (2 - (N : ℝ)) * f y =
        r ^ (2 - (N : ℝ)) * ∫ z in Z_ann, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
      rw [← (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero N hr₀.ne')).mp hchg, ← integral_const_mul,
        ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z _ ↦ ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr₀.le, Real.mul_rpow hr₀.le (norm_nonneg _),
        Real.rpow_natCast]
      ring
    calc r ^ ((N : ℝ) - 2) * ∫ y in P₄, greenKernel (r • w - y) * f y
        ≤ newtonianConst N * (r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) *
            ∫ z in Z_ann, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
          refine (mul_le_mul_of_nonneg_left
            (h_ker_le.trans_eq (by rw [h_eq_smul])) hrN2_nn).trans_eq (by ring)
      _ = _ := by rw [← Real.rpow_add hr₀, show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring,
          Real.rpow_zero, mul_one]
  rw [h_split, mul_add, mul_add, mul_add]; linarith

/-- Uniform `L¹(W_ann)` bound on `U_r^p` and `L¹(Z_ann)` bound on `r^N f(r • ·)` for `0 < r ≤ 1/8`
from initial `L^{m₁}(B_4)` regularity of `v` (`m₁ > N / (N - 2)`, `p < m₁`). -/
lemma uniform_U1_and_f_intZ {N : ℕ} {α p q k m₁ C_R0 : ℝ}
    {f v : EuclideanSpace ℝ (Fin N) → ℝ} {U_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hreg : IsSubcriticalDiracRegime N α p q)
    (hm₁_crit : (N : ℝ) / ((N : ℝ) - 2) < m₁) (hC_R0_nn : 0 ≤ C_R0)
    (hf_meas : Measurable f) (hf_nn : ∀ y ≠ 0, 0 ≤ f y) (hv_meas : Measurable v)
    (hv_mem : MemLp v (ENNReal.ofReal m₁) (volume.restrict (ball 0 4)))
    (hU_def : ∀ r w, U_r r w =
      r ^ ((N : ℝ) - 2) * v (r • w) + |k| * newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2))
    (hU_meas : ∀ r, 0 < r → r ≤ 1 / 8 → Measurable (U_r r))
    (hU_nn : ∀ r, 0 < r → r ≤ 1 / 8 → ∀ w, 0 ≤ U_r r w)
    (hres : ∀ r, 0 < r → r ≤ 1 / 8 →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
      IsRieszIntegrableAt α ((ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)).indicator
        (fun w ↦ U_r r w ^ p)) z ∧
      r ^ (N : ℝ) * f (r • z) ≤ (C_R0 + (TauCeti.rieszPotential volume α
        ((ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)).indicator
          (fun w ↦ U_r r w ^ p)) z).toReal) * U_r r z ^ q) :
    let W_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (1 / 16)
    let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
    ∃ B_v0 ≥ 0, ∃ C_U1 ≥ 0, ∃ C_fZ ≥ 0, ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator
        (fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w))) (ENNReal.ofReal m₁) volume ≤ ENNReal.ofReal B_v0 ∧
      (IntegrableOn (fun w ↦ U_r r w ^ p) W_ann volume ∧
        ∫ w in W_ann, U_r r w ^ p ≤ C_U1) ∧
      (IntegrableOn (fun z ↦ r ^ (N : ℝ) * f (r • z)) Z_ann volume ∧
        ∫ z in Z_ann, r ^ (N : ℝ) * f (r • z) ≤ C_fZ) := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPLP hN
  obtain ⟨hpq_crit, hp_crit⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
  have hm₁_gt1 : 1 < m₁ := lt_trans ((one_lt_div hN2).mpr (by linarith)) hm₁_crit
  have hm₁_pos : 0 < m₁ := zero_lt_one.trans hm₁_gt1
  let W_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (1 / 16)
  let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
  have hW_m : MeasurableSet W_ann := measurableSet_ball.diff measurableSet_ball
  have hZ_m : MeasurableSet Z_ann := measurableSet_ball.diff measurableSet_ball
  have hZ_W : Z_ann ⊆ W_ann := fun w hw ↦
    ⟨ball_subset_ball (by norm_num) hw.1, fun h ↦ hw.2 (ball_subset_ball (by norm_num) h)⟩
  have hW_4 : W_ann ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := Set.sdiff_subset
  have hW_8 : W_ann ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 8 :=
    hW_4.trans (ball_subset_ball (by norm_num))
  have hZ_4 : Z_ann ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := hZ_W.trans hW_4
  let B_v0 : ℝ := (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator v)
    (ENNReal.ofReal m₁) volume).toReal
  have hBv0_lt : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator v)
      (ENNReal.ofReal m₁) volume < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact hv_mem.eLpNorm_lt_top
  have hBv0_bd : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator v)
      (ENNReal.ofReal m₁) volume ≤ ENNReal.ofReal B_v0 := (ENNReal.ofReal_toReal hBv0_lt.ne).ge
  let C_k16 : ℝ := |k| * newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2)
  let B_U0 : ℝ := B_v0 + |C_k16| * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / m₁)
  have hB_U0_nn : 0 ≤ B_U0 := add_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  let C_U1 : ℝ := (B_U0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^
    (1 / (p * 1) - 1 / m₁)) ^ p
  have hC_U1_nn : 0 ≤ C_U1 := Real.rpow_nonneg (mul_nonneg hB_U0_nn
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) p
  let t : ℝ := 2
  have ht₁ : 1 < t := one_lt_two
  let ε_s : ℝ := bootEps N α q t
  have hε_pos : 0 < ε_s := by
    dsimp [ε_s]; rw [bootEps_def]
    have h1 : 0 < (1 - α / (N : ℝ)) / 2 := half_pos (sub_pos.mpr ((div_lt_one hN0).mpr hαN))
    have h2 : 0 < (1 - 1 / t) / 2 :=
      half_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht₁)).mpr ht₁))
    exact lt_min h1 (lt_min h2 (half_pos (sub_pos.mpr hq₁)))
  let inv_m : ℝ := m₁⁻¹
  have hinv_pos : 0 < inv_m := inv_pos.mpr hm₁_pos
  have hinv_lt : inv_m < ((N : ℝ) - 2) / (N : ℝ) :=
    (inv_strictAnti₀ (div_pos hN0 hN2) hm₁_crit).trans_eq (inv_div _ _)
  let inv_s : ℝ := max (p * inv_m) (α / (N : ℝ) + ε_s)
  let s : ℝ := inv_s⁻¹
  have hαN_lt1 : α / (N : ℝ) + ε_s < 1 := by
    have hε_α : ε_s ≤ (1 - α / (N : ℝ)) / 2 := by
      dsimp [ε_s]; rw [bootEps_def]; exact min_le_left _ _
    linarith [(div_lt_one hN0).mpr hαN]
  have hpm_lt1 : p * inv_m < 1 := by
    have h1 : p * inv_m < ((N : ℝ) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) :=
      mul_lt_mul' hp_crit.le hinv_lt hinv_pos.le (div_pos hN0 hN2)
    rwa [show ((N : ℝ) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) = 1 by
      field_simp [hN0.ne', hN2.ne']] at h1
  have hinv_s_gt : α / (N : ℝ) < inv_s :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hε_pos) (le_max_right _ _)
  have hs_gt1 : 1 < s :=
    (one_lt_inv₀ (lt_trans (div_pos hα₀ hN0) hinv_s_gt)).mpr (max_lt hpm_lt1 hαN_lt1)
  have hps_le_m1 : p * s ≤ m₁ := by
    calc p * s = p / inv_s := (div_eq_mul_inv p inv_s).symm
      _ ≤ p / (p * inv_m) := div_le_div_of_nonneg_left hp₀.le (mul_pos hp₀ hinv_pos)
          (le_max_left _ _)
      _ = m₁ := by dsimp [inv_m]; field_simp [hp₀.ne', hm₁_pos.ne']
  let inv_rI : ℝ := inv_s - α / (N : ℝ)
  let r_I : ℝ := inv_rI⁻¹
  have hinv_rI_pos : 0 < inv_rI := sub_pos.mpr hinv_s_gt
  have hrI_gt1 : 1 < r_I := (one_lt_inv₀ hinv_rI_pos).mpr
    (by dsimp [inv_rI]; linarith [max_lt hpm_lt1 hαN_lt1, div_pos hα₀ hN0])
  let inv_rf : ℝ := inv_rI + q / m₁
  let r_f : ℝ := inv_rf⁻¹
  have hinv_rf_pos : 0 < inv_rf := add_pos hinv_rI_pos (div_pos hq₀ hm₁_pos)
  have hinv_rf_lt1 : inv_rf < 1 := by
    have hε_q : ε_s ≤ (1 - q) / 2 := by
      dsimp [ε_s]; rw [bootEps_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h1 : inv_rf = max ((p + q) * inv_m - α / (N : ℝ)) (ε_s + q * inv_m) := by
      dsimp [inv_rf, inv_rI, inv_s, inv_m]
      rw [div_eq_mul_inv q m₁]
      rcases le_total (p * m₁⁻¹) (α / (N : ℝ) + ε_s) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [h1]
    refine max_lt ?_ ?_
    · have ha : (p + q) * inv_m < (((N : ℝ) + α) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) :=
        mul_lt_mul' hpq_crit.le hinv_lt hinv_pos.le (div_pos (by positivity) hN2)
      have hb : (((N : ℝ) + α) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) =
          1 + α / (N : ℝ) := by field_simp [hN0.ne', hN2.ne']
      linarith
    · have : q * inv_m ≤ q * 1 := mul_le_mul_of_nonneg_left
        (hinv_lt.le.trans ((div_le_one hN0).mpr (by linarith))) hq₀.le
      linarith
  have hrf_gt1 : 1 < r_f := (one_lt_inv₀ hinv_rf_pos).mpr hinv_rf_lt1
  have hrf_pos : 0 < r_f := zero_lt_one.trans hrf_gt1
  obtain ⟨C_hls, hC_hls⟩ := exists_hls_const hN hα₀ hs_gt1 (zero_lt_one.trans hrI_gt1)
    (by simp [r_I, s, inv_rI])
  let B_f0 : ℝ := ((C_hls : ℝ) *
    (B_U0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 8) ^
      (1 / (p * s) - 1 / m₁)) ^ p +
    C_R0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / r_I)) *
    (B_U0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^
      (1 / (q * (m₁ / q)) - 1 / m₁)) ^ q
  have hB_f0_nn : 0 ≤ B_f0 := by positivity
  let C_fZ : ℝ := B_f0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 - 1 / r_f)
  refine ⟨B_v0, ENNReal.toReal_nonneg, C_U1, hC_U1_nn, C_fZ, by positivity, fun r hr₀ hr₁ ↦ ?_⟩
  have hvr_meas : Measurable (fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w)) :=
    (hv_meas.comp (measurable_id.const_smul r)).const_mul _
  have hvr_bd : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator
      (fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w))) (ENNReal.ofReal m₁) volume ≤
      ENNReal.ofReal B_v0 := (eLpNorm_v_rescale_le hN hv_meas hm₁_crit hr₀ hr₁).trans hBv0_bd
  have hU_W :
      eLpNorm (W_ann.indicator (U_r r)) (ENNReal.ofReal m₁) volume ≤ ENNReal.ofReal B_U0 := by
    rw [show U_r r = fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w) + C_k16 from funext (hU_def r)]
    exact eLpNorm_add_const_indicator_le hW_4 hW_m hm₁_gt1.le ENNReal.toReal_nonneg
      ((eLpNorm_indicator_mono_subset hW_4 hvr_meas hW_m _).trans hvr_bd)
  have hU_p_eLp := eLpNorm_rpow_indicator_le (R_bound := 4) hW_4 hW_m (hU_meas r hr₀ hr₁)
    (fun w _ ↦ hU_nn r hr₀ hr₁ w) hm₁_pos hp₀ one_pos (by linarith) hB_U0_nn hU_W
  obtain ⟨hU1_int, hU1_le⟩ := integrable_rpow_and_integral_le_of_eLpNorm hW_m
    ((hU_meas r hr₀ hr₁).pow_const p) (fun w _ ↦ Real.rpow_nonneg (hU_nn r hr₀ hr₁ w) p)
    one_pos hC_U1_nn hU_p_eLp
  have hU_Z : eLpNorm (Z_ann.indicator (U_r r)) (ENNReal.ofReal m₁) volume ≤ ENNReal.ofReal B_U0 :=
    (eLpNorm_indicator_mono_subset hZ_W (hU_meas r hr₀ hr₁) hZ_m _).trans hU_W
  have h_prod := (eLpNorm_riesz_mul_rpow_le (r_f := r_f) hN hp₀ hq₀ hm₁_gt1 hs_gt1 hrI_gt1
    hps_le_m1 (by simp [r_f, r_I, inv_rf]) hC_R0_nn hB_U0_nn hB_U0_nn hC_hls hW_8 hW_m hZ_4 hZ_m
    (hU_meas r hr₀ hr₁) (hU_nn r hr₀ hr₁) hU_W hU_Z).2
  have hf_meas_r : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ r ^ (N : ℝ) * f (r • z)) :=
    (hf_meas.comp (measurable_id.const_smul r)).const_mul _
  have hf_rf_bd : eLpNorm (Z_ann.indicator (fun z ↦ r ^ (N : ℝ) * f (r • z)))
      (ENNReal.ofReal r_f) volume ≤ ENNReal.ofReal B_f0 := by
    refine (eLpNorm_mono_eNorm (hf_meas_r.aestronglyMeasurable.indicator hZ_m) fun z ↦ ?_).trans
      h_prod
    by_cases hz : z ∈ Z_ann
    · have hzn : 1 / 8 ≤ ‖z‖ := by simpa [Z_ann, mem_ball_zero_iff, not_lt] using hz.2
      have hrz_ne : r • z ≠ 0 := smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))
      have hnn_z : 0 ≤ r ^ (N : ℝ) * f (r • z) :=
        mul_nonneg (Real.rpow_nonneg hr₀.le _) (hf_nn _ hrz_ne)
      have hle_z := (hres r hr₀ hr₁ z hz).2
      have hrhs_nn : 0 ≤ ((TauCeti.rieszPotential volume α
          (W_ann.indicator (fun w ↦ U_r r w ^ p)) z).toReal + C_R0) * U_r r z ^ q :=
        mul_nonneg (add_nonneg ENNReal.toReal_nonneg hC_R0_nn)
          (Real.rpow_nonneg (hU_nn r hr₀ hr₁ z) q)
      simp only [Set.indicator_of_mem hz]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn_z,
        abs_of_nonneg hrhs_nn]
      exact ENNReal.ofReal_le_ofReal (hle_z.trans_eq (by ring))
    · simp [hz]
  have hf_1_bd : eLpNorm (Z_ann.indicator (fun z ↦ r ^ (N : ℝ) * f (r • z)))
      (ENNReal.ofReal 1) volume ≤ ENNReal.ofReal C_fZ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hZ_m.nullMeasurableSet] at hf_rf_bd ⊢
    have h1 := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict Z_ann) (f := fun z ↦ r ^ (N : ℝ) * f (r • z))
      (p := ENNReal.ofReal 1) (q := ENNReal.ofReal r_f) (ENNReal.ofReal_le_ofReal hrf_gt1.le)
      hf_meas_r.aestronglyMeasurable.restrict
    rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal hrf_pos.le,
      Measure.restrict_apply_univ] at h1
    have hvol : volume Z_ann ≤
        ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]; exact measure_mono hZ_4
    calc eLpNorm (fun z ↦ r ^ (N : ℝ) * f (r • z)) (ENNReal.ofReal 1) (volume.restrict Z_ann)
        ≤ eLpNorm (fun z ↦ r ^ (N : ℝ) * f (r • z)) (ENNReal.ofReal r_f) (volume.restrict Z_ann) *
            volume Z_ann ^ (1 / (1 : ℝ) - 1 / r_f) := h1
      _ ≤ ENNReal.ofReal B_f0 *
            ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) ^
              (1 - 1 / r_f) := by
          rw [one_div_one]
          exact mul_le_mul' hf_rf_bd (ENNReal.rpow_le_rpow hvol
            (sub_nonneg.mpr ((div_le_one hrf_pos).mpr hrf_gt1.le)))
      _ = ENNReal.ofReal C_fZ := by
          have hvr4 : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) :=
            ENNReal.toReal_nonneg
          rw [ENNReal.ofReal_rpow_of_nonneg hvr4
            (sub_nonneg.mpr ((div_le_one hrf_pos).mpr hrf_gt1.le)),
            ← ENNReal.ofReal_mul hB_f0_nn]
  obtain ⟨hf_Z_int, hf_Z_le⟩ := integrable_rpow_and_integral_le_of_eLpNorm hZ_m hf_meas_r
    (fun z hz ↦ mul_nonneg (Real.rpow_nonneg hr₀.le _) (hf_nn _ (smul_ne_zero hr₀.ne'
      (norm_ne_zero_iff.mp (ne_of_gt (by
        have : 1 / 8 ≤ ‖z‖ := by simpa [Z_ann, mem_ball_zero_iff, not_lt] using hz.2
        linarith))))))
    one_pos (by dsimp [C_fZ]; positivity) hf_1_bd
  refine ⟨hvr_bd, ⟨hU1_int.congr (ae_of_all _ fun w ↦ Real.rpow_one _),
      (setIntegral_congr_fun hW_m fun w _ ↦ (Real.rpow_one _).symm).trans_le
        (hU1_le.trans_eq (Real.rpow_one C_U1))⟩,
    ⟨hf_Z_int.congr (ae_of_all _ fun z ↦ Real.rpow_one _),
      (setIntegral_congr_fun hZ_m fun z _ ↦ (Real.rpow_one _).symm).trans_le
        (hf_Z_le.trans_eq (Real.rpow_one C_fZ))⟩⟩

end RescaledHelpers

end Papers.arxiv_1610_09062
