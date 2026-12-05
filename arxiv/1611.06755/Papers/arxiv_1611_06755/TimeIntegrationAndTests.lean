module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, G Naga Raju, "An Improved
   Non-linear Weights for Seventh-Order WENO Scheme", arXiv:1611.06755v1,
   https://arxiv.org/abs/1611.06755v1. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1611_06755.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module

/-!
# Time Integration, Benchmark Profiles, and Comparison Schemes (`WENO-BS`, `WENO-Z`)

Formalization of Section 4 (time integration schemes `lSSPRK(8,7)` and `SSPRK(5,4)`, scalar
advection and compressible Euler benchmark properties) and the Appendix (`WENO-BS` and `WENO-Z`
comparison schemes) of Rathan and Naga Raju (`arXiv:1611.06755v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1611_06755.lSSPRK87Alpha_nonneg`, `lSSPRK87Alpha_sum_eq_one`,
  `lSSPRK87Beta_nonneg`, `lSSPRK87_cfl_two`, `lSSPRK87_strong_stability`,
  `lSSPRK87Step_linear_eq_taylor7`: convex Shu–Osher properties, SSP bound with CFL factor `2`,
  and exact seventh-order exponential Taylor reproduction of `lSSPRK(8,7)`.
- `Papers.arxiv_1611_06755.ssprk54_convex_weights_nonneg`, `ssprk54_stage_sums`:
  non-negativity and exact rational stage sums of the printed `SSPRK(5,4)` coefficients.
- `Papers.arxiv_1611_06755.advectionSmoothInit_periodic`, `advectionCrit1Init_periodic`,
  `advectionCrit2Init_periodic`, `advectionCrit1Init_derivs_at_zero`,
  `advectionCrit1Init_crit_point`, `advectionCrit2Init_crit_at_zero`,
  `advectionJumpInit_at_zero`, `advectionJumpInit_neg_tendsto`,
  `advectionCompositeInit_bounds`, `advectionCompositeInit_square_wave`,
  `advectionCompositeInit_triangle_peak`: analytical properties of the Section 4 scalar profiles.
- `Papers.arxiv_1611_06755.euler1DPressure_totalEnergy`, `euler1DTotalEnergy_pressure`,
  `euler2DPressure_totalEnergy`, `euler2DTotalEnergy_pressure`: 1D and 2D ideal-gas equation-of-
  state roundtrip identities.
- `Papers.arxiv_1611_06755.wenoBSBeta_eq_integral`, `wenoBSBeta_printed_k0_ne_integral`,
  `wenoBSBeta_nonneg`, `wenoBSBeta_const`, `wenoBSBeta_add_const`, `wenoBSWeight_pos`,
  `sum_wenoBSWeight_eq_one`, `wenoZWeight_pos`, `sum_wenoZWeight_eq_one`,
  `wenoZTau7Castro_nonneg`, `wenoZTau7DonBorges_nonneg`: `L_2` integral characterization,
  invariance, and partition-of-unity properties of `WENO-BS` and `WENO-Z`.

## Source correspondence

- `arxiv.tex` (`arXiv:1611.06755v1`): Section 4 (`arxiv.tex:556-1030`, Eqs. (21)–(35)) and
  Appendix (`arxiv.tex:1051-1129`, Eqs. (36)–(40)).
-/

public section

noncomputable section

namespace Papers.arxiv_1611_06755

open Polynomial Real

/-! ### Time Integration: `lSSPRK(8,7)` and `SSPRK(5,4)` -/

/-- Every Shu–Osher `α_{i,k}` entry of `lSSPRK(8,7)` is non-negative (`arxiv.tex:573-582`). -/
theorem lSSPRK87Alpha_nonneg (i k : ℕ) : 0 ≤ lSSPRK87Alpha i k := by
  rw [lSSPRK87Alpha_def]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    dsimp only <;> norm_num

/-- Each stage `1 ≤ i ≤ 8` of `lSSPRK(8,7)` has convex weights `∑_{k=0}^{i-1} α_{i,k} = 1`. -/
theorem lSSPRK87Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi8 : i ≤ 8) :
    (∑ k : Fin i, lSSPRK87Alpha i k) = 1 := by
  rw [lSSPRK87Alpha_def]
  interval_cases i <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ] <;>
    norm_num

/-- Every Shu–Osher `β_{i,k}` entry of `lSSPRK(8,7)` is non-negative (`arxiv.tex:575-582`). -/
theorem lSSPRK87Beta_nonneg (i k : ℕ) : 0 ≤ lSSPRK87Beta i k := by
  rw [lSSPRK87Beta_def]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    dsimp only <;> norm_num

/-- Pairwise CFL bound `β_{i,k} ≤ (1 / 2) α_{i,k}` of `lSSPRK(8,7)`, giving SSP CFL factor `2`. -/
theorem lSSPRK87_cfl_two (i k : ℕ) :
    lSSPRK87Beta i k ≤ (1 / 2 : ℝ) * lSSPRK87Alpha i k := by
  rw [lSSPRK87Alpha_def, lSSPRK87Beta_def]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    dsimp only <;> norm_num

/-- **Strong Stability of `lSSPRK(8,7)`**: if forward Euler `u + τ L(u)` does not increase a
convex functional `J` for `τ ∈ [0, τ_FE]`, then `lSSPRK(8,7)` preserves `J (u^{(i)}) ≤ J u₀` for
all stages `0 ≤ i ≤ 8` under `0 ≤ Δt ≤ 2 τ_FE`. -/
theorem lSSPRK87_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ 2 * τ_FE) :
    (∀ i ≤ 8, J (shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ i) ≤ J u₀) ∧
      J (lSSPRK87Step L Δt u₀) ≤ J u₀ := by
  have hτ : 0 ≤ τ_FE := by linarith
  have hall : ∀ i ≤ 8, J (shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ i) ≤ J u₀ := by
    refine gottlieb_shu_osher_ssp u₀ hJ hFE
      (fun i _ _ k ↦ lSSPRK87Alpha_nonneg i k)
      (fun _ hi1 hi8 ↦ lSSPRK87Alpha_sum_eq_one hi1 hi8)
      (fun i _ _ k ↦ lSSPRK87Beta_nonneg i k) hΔt_nonneg ?_
    intro i _ _ k
    calc Δt * lSSPRK87Beta i k
        ≤ (2 * τ_FE) * lSSPRK87Beta i k :=
          mul_le_mul_of_nonneg_right hΔt_le (lSSPRK87Beta_nonneg i k)
      _ = τ_FE * (2 * lSSPRK87Beta i k) := by ring
      _ ≤ τ_FE * lSSPRK87Alpha i k := by
          refine mul_le_mul_of_nonneg_left ?_ hτ
          have h := lSSPRK87_cfl_two i k
          linarith
  refine ⟨hall, ?_⟩
  rw [lSSPRK87Step_def]
  exact hall 8 le_rfl

private lemma lSSPRK87Alpha_diag {m : ℕ} (hm : m < 7) :
    lSSPRK87Alpha (m + 1) m = 1 := by
  rw [lSSPRK87Alpha_def]; interval_cases m <;> rfl

private lemma lSSPRK87Alpha_off {m k : ℕ} (hm : m < 7) (hk : k < m) :
    lSSPRK87Alpha (m + 1) k = 0 := by
  rw [lSSPRK87Alpha_def]; interval_cases m <;> interval_cases k <;> rfl

private lemma lSSPRK87Beta_diag {m : ℕ} (hm : m < 7) :
    lSSPRK87Beta (m + 1) m = 1 / 2 := by
  rw [lSSPRK87Beta_def]; interval_cases m <;> rfl

private lemma lSSPRK87Beta_off {m k : ℕ} (hm : m < 7) (hk : k < m) :
    lSSPRK87Beta (m + 1) k = 0 := by
  rw [lSSPRK87Beta_def]; interval_cases m <;> interval_cases k <;> rfl

private lemma lSSPRK87_stage_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) {m : ℕ} (hm : m < 7) :
    shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ (m + 1) =
      shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ m +
        (Δt / 2) • L (shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ m) := by
  rw [shuOsherStages_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc]
  have hzero : ∑ k : Fin m,
      (lSSPRK87Alpha (m + 1) k • shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ k +
        (Δt * lSSPRK87Beta (m + 1) k) •
          L (shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [lSSPRK87Alpha_off hm k.2, lSSPRK87Beta_off hm k.2]
    simp
  rw [hzero, zero_add]
  simp only [Fin.val_last, lSSPRK87Alpha_diag hm, lSSPRK87Beta_diag hm, one_smul]
  ring_nf

private lemma linearMap_pow_succ_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (k : ℕ) (u : V) :
    (L ^ (k + 1)) u = L ((L ^ k) u) := by
  rw [pow_succ']
  rfl

private lemma lSSPRK87_stage_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (Δt : ℝ) (u₀ : V) {m : ℕ} (hm : m ≤ 7) :
    shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ m =
      ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * (Δt / 2) ^ k) • (L ^ k) u₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm7 : m < 7 := Nat.lt_of_succ_le hm
    rw [lSSPRK87_stage_step L Δt u₀ hm7, ih hm7.le]
    have hL :
        L (∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (Δt / 2) ^ k) • (L ^ k) u₀) =
          ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : ℝ) * (Δt / 2) ^ k) • (L ^ (k + 1)) u₀ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, linearMap_pow_succ_apply]
    rw [hL, Finset.smul_sum]
    simp_rw [smul_smul]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ]
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h1u : (1 : V →ₗ[ℝ] V) u₀ = u₀ := rfl
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, h1u, mul_one, one_mul,
      one_smul, Nat.choose_self]
    rw [← add_assoc, add_assoc (∑ x ∈ Finset.range m, _), add_comm u₀,
      ← add_assoc, ← Finset.sum_add_distrib, ← pow_succ']
    refine congrArg
      (fun s : V ↦ s + u₀ + (Δt / 2) ^ (m + 1) • (L ^ (m + 1)) u₀) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, ← add_smul]
    congr 1
    ring

/-- **Seventh-Order Linear Exactness of `lSSPRK(8,7)`**: for any linear operator `L : V →ₗ[ℝ] V`,
one `lSSPRK(8,7)` step reproduces the degree-7 Taylor polynomial of `exp(Δt L)` applied to `u₀`
plus the `O(Δt^8)` remainder `(Δt ^ 8 / 80640) • (L ^ 8) u₀` (`80640 = 2 * 8!`). -/
theorem lSSPRK87Step_linear_eq_taylor7 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (Δt : ℝ) (u₀ : V) :
    lSSPRK87Step L Δt u₀ =
      (∑ k ∈ Finset.range 8, (Δt ^ k / (k.factorial : ℝ)) • (L ^ k) u₀) +
        (Δt ^ 8 / 80640) • (L ^ 8) u₀ := by
  have hα0 : lSSPRK87Alpha (7 + 1) 0 = 2 / 15 := by rw [lSSPRK87Alpha_def]; rfl
  have hα1 : lSSPRK87Alpha (7 + 1) 1 = 2 / 7 := by rw [lSSPRK87Alpha_def]; rfl
  have hα2 : lSSPRK87Alpha (7 + 1) 2 = 2 / 9 := by rw [lSSPRK87Alpha_def]; rfl
  have hα3 : lSSPRK87Alpha (7 + 1) 3 = 4 / 15 := by rw [lSSPRK87Alpha_def]; rfl
  have hα4 : lSSPRK87Alpha (7 + 1) 4 = 0 := by rw [lSSPRK87Alpha_def]; rfl
  have hα5 : lSSPRK87Alpha (7 + 1) 5 = 4 / 45 := by rw [lSSPRK87Alpha_def]; rfl
  have hα6 : lSSPRK87Alpha (7 + 1) 6 = 0 := by rw [lSSPRK87Alpha_def]; rfl
  have hα7 : lSSPRK87Alpha (7 + 1) 7 = 1 / 315 := by rw [lSSPRK87Alpha_def]; rfl
  have hβ0 : lSSPRK87Beta (7 + 1) 0 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ1 : lSSPRK87Beta (7 + 1) 1 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ2 : lSSPRK87Beta (7 + 1) 2 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ3 : lSSPRK87Beta (7 + 1) 3 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ4 : lSSPRK87Beta (7 + 1) 4 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ5 : lSSPRK87Beta (7 + 1) 5 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ6 : lSSPRK87Beta (7 + 1) 6 = 0 := by rw [lSSPRK87Beta_def]; rfl
  have hβ7 : lSSPRK87Beta (7 + 1) 7 = 1 / 630 := by rw [lSSPRK87Beta_def]; rfl
  rw [lSSPRK87Step_def, shuOsherStages_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  rw [hα0, hα1, hα2, hα3, hα4, hα5, hα6, hα7, hβ0, hβ1, hβ2, hβ3, hβ4, hβ5, hβ6, hβ7]
  have hs0 : shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ 0 = u₀ := by simp
  have hs1 := lSSPRK87_stage_linear L Δt u₀ (m := 1) (by omega)
  have hs2 := lSSPRK87_stage_linear L Δt u₀ (m := 2) (by omega)
  have hs3 := lSSPRK87_stage_linear L Δt u₀ (m := 3) (by omega)
  have hs5 := lSSPRK87_stage_linear L Δt u₀ (m := 5) (by omega)
  have hs7 := lSSPRK87_stage_linear L Δt u₀ (m := 7) (by omega)
  have hL7 : L (shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ 7) =
      ∑ k ∈ Finset.range 8, (((7 : ℕ).choose k : ℝ) * (Δt / 2) ^ k) • (L ^ (k + 1)) u₀ := by
    rw [hs7, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, linearMap_pow_succ_apply]
  rw [hL7, hs0, hs1, hs2, hs3, hs5, hs7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  norm_num [Nat.choose, Nat.factorial]
  module

/-- Every printed state combination weight and forward-Euler step coefficient of `SSPRK(5,4)` is
non-negative (`arxiv.tex:590-596`). -/
theorem ssprk54_convex_weights_nonneg :
    (0 : ℝ) ≤ 0.39175222 ∧
    (0 : ℝ) ≤ 0.444370494 ∧ (0 : ℝ) ≤ 0.5556295 ∧ (0 : ℝ) ≤ 0.36841059 ∧
    (0 : ℝ) ≤ 0.62010185 ∧ (0 : ℝ) ≤ 0.379898 ∧ (0 : ℝ) ≤ 0.25189177 ∧
    (0 : ℝ) ≤ 0.17807995 ∧ (0 : ℝ) ≤ 0.82192004 ∧ (0 : ℝ) ≤ 0.5449747 ∧
    (0 : ℝ) ≤ 0.517231 ∧ (0 : ℝ) ≤ 0.0960597 ∧ (0 : ℝ) ≤ 0.3867086 ∧
    (0 : ℝ) ≤ 0.063692 ∧ (0 : ℝ) ≤ 0.22600748 := by
  norm_num

/-- Exact rational sums of the state combination coefficients printed in stages 2–5 of `SSPRK(5,4)`
(`arxiv.tex:592-595`). -/
theorem ssprk54_stage_sums :
    (0.444370494 : ℝ) + 0.5556295 = 0.999999994 ∧
    (0.62010185 : ℝ) + 0.379898 = 0.99999985 ∧
    (0.17807995 : ℝ) + 0.82192004 = 0.99999999 ∧
    (0.517231 : ℝ) + 0.0960597 + 0.3867086 = 0.9999993 := by
  norm_num

/-! ### Scalar Advection and Compressible Euler Benchmark Properties (Section 4) -/

/-- Periodicity `u_0(x + 2) = u_0(x)` of the smooth sine initial profile (Eq. (23)). -/
theorem advectionSmoothInit_periodic (x : ℝ) :
    advectionSmoothInit (x + 2) = advectionSmoothInit x := by
  rw [advectionSmoothInit_def, advectionSmoothInit_def]
  have h : Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

/-- Periodicity `u_0(x + 2) = u_0(x)` of the critical-point profile (Eq. (24)). -/
theorem advectionCrit1Init_periodic (x : ℝ) :
    advectionCrit1Init (x + 2) = advectionCrit1Init x := by
  rw [advectionCrit1Init_def, advectionCrit1Init_def]
  have h1 : Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi := by ring
  rw [h1, Real.sin_add_two_pi]
  have h2 : Real.pi * x + 2 * Real.pi - Real.sin (Real.pi * x) / Real.pi =
      (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) + 2 * Real.pi := by ring
  rw [h2, Real.sin_add_two_pi]

/-- Periodicity `u_0(x + 2) = u_0(x)` of the cubic sine critical-point profile (Eq. (25)). -/
theorem advectionCrit2Init_periodic (x : ℝ) :
    advectionCrit2Init (x + 2) = advectionCrit2Init x := by
  rw [advectionCrit2Init_def, advectionCrit2Init_def]
  have h : Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

private lemma hasDerivAt_pi_sub_sin_div_pi (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.pi * y - Real.sin (Real.pi * y) / Real.pi)
      (Real.pi - Real.cos (Real.pi * x)) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y) / Real.pi)
      ((Real.cos (Real.pi * x) * (Real.pi * 1)) / Real.pi) x :=
    (HasDerivAt.sin hx).div_const Real.pi
  convert hx.sub hs using 1
  field_simp [Real.pi_ne_zero]

private lemma advectionCrit1Init_hasDeriv1 (x : ℝ) :
    HasDerivAt advectionCrit1Init
      (Real.cos (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) *
        (Real.pi - Real.cos (Real.pi * x))) x := by
  have hfun : advectionCrit1Init =
      fun y ↦ Real.sin (Real.pi * y - Real.sin (Real.pi * y) / Real.pi) := by
    ext y; rw [advectionCrit1Init_def]
  rw [hfun]
  exact HasDerivAt.sin (hasDerivAt_pi_sub_sin_div_pi x)

private lemma advectionCrit1Init_hasDeriv2 (x : ℝ) :
    HasDerivAt (iteratedDeriv 1 advectionCrit1Init)
      (-Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) *
          (Real.pi - Real.cos (Real.pi * x)) ^ 2 +
        Real.cos (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) *
          (Real.pi * Real.sin (Real.pi * x))) x := by
  have h1 : iteratedDeriv 1 advectionCrit1Init =
      fun y ↦ Real.cos (Real.pi * y - Real.sin (Real.pi * y) / Real.pi) *
        (Real.pi - Real.cos (Real.pi * y)) := by
    ext y
    rw [iteratedDeriv_one]
    exact (advectionCrit1Init_hasDeriv1 y).deriv
  rw [h1]
  have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  have hg1 : HasDerivAt (fun y : ℝ ↦ Real.pi - Real.cos (Real.pi * y))
      (Real.pi * Real.sin (Real.pi * x)) x := by
    convert (hasDerivAt_const x Real.pi).sub (HasDerivAt.cos hx) using 1
    ring
  convert (HasDerivAt.cos (hasDerivAt_pi_sub_sin_div_pi x)).mul hg1 using 1
  ring

private lemma advectionCrit1Init_hasDeriv3 (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 advectionCrit1Init)
      (-Real.cos (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) *
          (Real.pi - Real.cos (Real.pi * x)) ^ 3 -
        3 * Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) *
          (Real.pi - Real.cos (Real.pi * x)) * (Real.pi * Real.sin (Real.pi * x)) +
        Real.cos (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) *
          (Real.pi ^ 2 * Real.cos (Real.pi * x))) x := by
  have h2 : iteratedDeriv 2 advectionCrit1Init =
      fun y ↦ -Real.sin (Real.pi * y - Real.sin (Real.pi * y) / Real.pi) *
          (Real.pi - Real.cos (Real.pi * y)) ^ 2 +
        Real.cos (Real.pi * y - Real.sin (Real.pi * y) / Real.pi) *
          (Real.pi * Real.sin (Real.pi * y)) := by
    ext y
    rw [iteratedDeriv_succ]
    exact (advectionCrit1Init_hasDeriv2 y).deriv
  rw [h2]
  have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  have hg := hasDerivAt_pi_sub_sin_div_pi x
  have hg1 : HasDerivAt (fun y : ℝ ↦ Real.pi - Real.cos (Real.pi * y))
      (Real.pi * Real.sin (Real.pi * x)) x := by
    convert (hasDerivAt_const x Real.pi).sub (HasDerivAt.cos hx) using 1
    ring
  have hg2 : HasDerivAt (fun y : ℝ ↦ Real.pi * Real.sin (Real.pi * y))
      (Real.pi ^ 2 * Real.cos (Real.pi * x)) x := by
    convert (HasDerivAt.sin hx).const_mul Real.pi using 1
    ring
  have termA := ((HasDerivAt.sin hg).neg).mul (hg1.pow 2)
  have termB := (HasDerivAt.cos hg).mul hg2
  convert termA.add termB using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  ring

/-- Exact first, second, and third derivatives of `advectionCrit1Init` at `x = 0` (Eq. (24)). -/
theorem advectionCrit1Init_derivs_at_zero :
    deriv advectionCrit1Init 0 = Real.pi - 1 ∧
    iteratedDeriv 2 advectionCrit1Init 0 = 0 ∧
    iteratedDeriv 3 advectionCrit1Init 0 = Real.pi ^ 2 - (Real.pi - 1) ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (advectionCrit1Init_hasDeriv1 0).deriv
  · rw [iteratedDeriv_succ]
    simpa using (advectionCrit1Init_hasDeriv2 0).deriv
  · rw [iteratedDeriv_succ]
    simpa [sub_eq_add_neg, add_comm] using (advectionCrit1Init_hasDeriv3 0).deriv

/-- First-order critical-point characterization for `advectionCrit1Init` (Eq. (24)): wherever
`cos(π x - sin(π x) / π) = 0`, the first derivative vanishes while the second derivative is
strictly nonzero. -/
theorem advectionCrit1Init_crit_point {x : ℝ}
    (hx : Real.cos (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) = 0) :
    deriv advectionCrit1Init x = 0 ∧ iteratedDeriv 2 advectionCrit1Init x ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [(advectionCrit1Init_hasDeriv1 x).deriv, hx, zero_mul]
  · rw [iteratedDeriv_succ, (advectionCrit1Init_hasDeriv2 x).deriv, hx, zero_mul, add_zero]
    have hsin_ne : Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) ≠ 0 := by
      intro hs0
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * x - Real.sin (Real.pi * x) / Real.pi)
      rw [hs0, hx] at h1
      norm_num at h1
    have hg1_ne : Real.pi - Real.cos (Real.pi * x) ≠ 0 := by
      have hcos : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      linarith
    exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) (pow_ne_zero 2 hg1_ne)

private lemma advectionCrit2Init_hasDeriv1 (x : ℝ) :
    HasDerivAt advectionCrit2Init
      (3 * Real.pi * Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x)) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  have hfun : advectionCrit2Init = fun y ↦ (Real.sin (Real.pi * y)) ^ 3 := by
    ext y; rw [advectionCrit2Init_def]
  rw [hfun]
  convert (HasDerivAt.sin hx).pow 3 using 1
  ring

private lemma advectionCrit2Init_hasDeriv2 (x : ℝ) :
    HasDerivAt (iteratedDeriv 1 advectionCrit2Init)
      (3 * Real.pi ^ 2 *
        (2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) ^ 2 -
          Real.sin (Real.pi * x) ^ 3)) x := by
  have h1 : iteratedDeriv 1 advectionCrit2Init =
      fun y ↦ 3 * Real.pi * Real.sin (Real.pi * y) ^ 2 * Real.cos (Real.pi * y) := by
    ext y
    rw [iteratedDeriv_one]
    exact (advectionCrit2Init_hasDeriv1 y).deriv
  rw [h1]
  have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  have hs := HasDerivAt.sin hx
  have hc := HasDerivAt.cos hx
  convert ((hs.pow 2).const_mul (3 * Real.pi)).mul hc using 1
  simp only [Pi.pow_apply]
  ring

private lemma advectionCrit2Init_hasDeriv3 (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 advectionCrit2Init)
      (3 * Real.pi ^ 3 *
        (2 * Real.cos (Real.pi * x) ^ 3 -
          7 * Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x))) x := by
  have h2 : iteratedDeriv 2 advectionCrit2Init =
      fun y ↦ 3 * Real.pi ^ 2 *
        (2 * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) ^ 2 -
          Real.sin (Real.pi * y) ^ 3) := by
    ext y
    rw [iteratedDeriv_succ]
    exact (advectionCrit2Init_hasDeriv2 y).deriv
  rw [h2]
  have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * y) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  have hs := HasDerivAt.sin hx
  have hc := HasDerivAt.cos hx
  have termA := (hs.const_mul 2).mul (hc.pow 2)
  have termB := hs.pow 3
  convert (termA.sub termB).const_mul (3 * Real.pi ^ 2) using 1
  simp only [Pi.pow_apply]
  ring

/-- Second-order critical point of `u_0(x) = sin(π x)^3` at `x = 0` (Eq. (25)):
`u_x(0) = 0`, `u_{xx}(0) = 0`, and `u_{xxx}(0) = 6 π^3 ≠ 0`. -/
theorem advectionCrit2Init_crit_at_zero :
    deriv advectionCrit2Init 0 = 0 ∧
    iteratedDeriv 2 advectionCrit2Init 0 = 0 ∧
    iteratedDeriv 3 advectionCrit2Init 0 = 6 * Real.pi ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (advectionCrit2Init_hasDeriv1 0).deriv
  · rw [iteratedDeriv_succ]
    simpa using (advectionCrit2Init_hasDeriv2 0).deriv
  · rw [iteratedDeriv_succ, (advectionCrit2Init_hasDeriv3 0).deriv]
    simp; ring

/-- Right-hand value `u_0(0) = 1` of the jump-discontinuity profile (Eq. (21)). -/
theorem advectionJumpInit_at_zero : advectionJumpInit 0 = 1 := by
  rw [advectionJumpInit_def]; simp

/-- Left-hand limit `lim_{x → 0^-} u_0(x) = 0` at the jump discontinuity (Eq. (21)). -/
theorem advectionJumpInit_neg_tendsto :
    Filter.Tendsto advectionJumpInit (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  have heq : advectionJumpInit =ᶠ[nhdsWithin 0 (Set.Iio 0)]
      fun x : ℝ ↦ -Real.sin (Real.pi * x) - x ^ 3 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    rw [advectionJumpInit_def, ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
  refine Filter.Tendsto.congr' heq.symm ?_
  have hcont : Continuous (fun x : ℝ ↦ -Real.sin (Real.pi * x) - x ^ 3 / 2) := by
    fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Uniform bounds `0 ≤ u_0(x) ≤ 1` for the composite initial profile (Eq. (26)). -/
theorem advectionCompositeInit_bounds (x : ℝ) :
    0 ≤ advectionCompositeInit x ∧ advectionCompositeInit x ≤ 1 := by
  rw [advectionCompositeInit_def]
  dsimp only
  split_ifs with h1 h2 h3 h4
  · have hβ : 0 ≤ Real.log 2 / (36 * (0.005 : ℝ) ^ 2) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have hG : ∀ y c : ℝ,
        0 ≤ Real.exp (-(Real.log 2 / (36 * (0.005 : ℝ) ^ 2)) * (y - c) ^ 2) ∧
        Real.exp (-(Real.log 2 / (36 * (0.005 : ℝ) ^ 2)) * (y - c) ^ 2) ≤ 1 := by
      intro y c
      refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
      nlinarith [sq_nonneg (y - c)]
    obtain ⟨hG1_0, hG1_1⟩ := hG x (-0.7 - 0.005)
    obtain ⟨hG2_0, hG2_1⟩ := hG x (-0.7 + 0.005)
    obtain ⟨hG3_0, hG3_1⟩ := hG x (-0.7)
    constructor <;> linarith
  · norm_num
  · have habs : |10 * (x - 0.1)| ≤ 1 := abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    constructor <;> linarith [abs_nonneg (10 * (x - 0.1))]
  · have hF : ∀ y c : ℝ,
        0 ≤ Real.sqrt (max (1 - (10 : ℝ) ^ 2 * (y - c) ^ 2) 0) ∧
        Real.sqrt (max (1 - (10 : ℝ) ^ 2 * (y - c) ^ 2) 0) ≤ 1 := by
      intro y c
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      calc Real.sqrt (max (1 - (10 : ℝ) ^ 2 * (y - c) ^ 2) 0)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (max_le (by nlinarith [sq_nonneg (y - c)]) zero_le_one)
        _ = 1 := Real.sqrt_one
    obtain ⟨hF1_0, hF1_1⟩ := hF x (0.5 - 0.005)
    obtain ⟨hF2_0, hF2_1⟩ := hF x (0.5 + 0.005)
    obtain ⟨hF3_0, hF3_1⟩ := hF x 0.5
    constructor <;> linarith
  · norm_num

/-- Square-wave plateau `u_0(x) = 1` on `[-0.4, -0.2]` in the composite profile (Eq. (26)). -/
theorem advectionCompositeInit_square_wave {x : ℝ} (hx1 : -0.4 ≤ x) (hx2 : x ≤ -0.2) :
    advectionCompositeInit x = 1 := by
  rw [advectionCompositeInit_def]
  dsimp only
  have hnot1 : ¬(-0.8 ≤ x ∧ x ≤ -0.6) := fun h ↦ by linarith [h.2]
  rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot1),
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hx1, hx2⟩ hn)]

/-- Triangle-wave apex `u_0(0.1) = 1` in the composite profile (Eq. (26)). -/
theorem advectionCompositeInit_triangle_peak : advectionCompositeInit 0.1 = 1 := by
  rw [advectionCompositeInit_def]
  dsimp only
  norm_num

/-- 1D ideal-gas pressure recovery from total energy (`arxiv.tex:879`). -/
theorem euler1DPressure_totalEnergy {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DPressure γ ρ (ρ * u) (euler1DTotalEnergy γ ρ u p) = p := by
  rw [euler1DPressure_def, euler1DTotalEnergy_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hkin : (ρ * u) ^ 2 / ρ = ρ * u ^ 2 := by field_simp [hρ]
  rw [hkin]
  field_simp [hγ1]
  ring

/-- 1D ideal-gas total energy recovery from pressure (`arxiv.tex:879`). -/
theorem euler1DTotalEnergy_pressure {γ ρ m E : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DTotalEnergy γ ρ (m / ρ) (euler1DPressure γ ρ m E) = E := by
  rw [euler1DTotalEnergy_def, euler1DPressure_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1, hρ]
  ring

/-- 2D ideal-gas pressure recovery from total energy (`arxiv.tex:1002`). -/
theorem euler2DPressure_totalEnergy {γ ρ u v p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler2DPressure γ ρ (ρ * u) (ρ * v) (euler2DTotalEnergy γ ρ u v p) = p := by
  rw [euler2DPressure_def, euler2DTotalEnergy_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hkin : ((ρ * u) ^ 2 + (ρ * v) ^ 2) / ρ = ρ * (u ^ 2 + v ^ 2) := by
    field_simp [hρ]
  rw [hkin]
  field_simp [hγ1]
  ring

/-- 2D ideal-gas total energy recovery from pressure (`arxiv.tex:1002`). -/
theorem euler2DTotalEnergy_pressure {γ ρ mx my E : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler2DTotalEnergy γ ρ (mx / ρ) (my / ρ) (euler2DPressure γ ρ mx my E) = E := by
  rw [euler2DTotalEnergy_def, euler2DPressure_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1, hρ]
  ring

/-! ### Comparison Schemes: `WENO-BS` and `WENO-Z` (Appendix) -/

private lemma integral_quartic_half (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (∫ η in (-1 / 2 : ℝ)..(1 / 2),
      c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3 + c₄ * η ^ 4) =
    c₀ + c₂ / 12 + c₄ / 80 := by
  have hint : ∀ k : ℕ,
      IntervalIntegrable (fun η : ℝ ↦ η ^ k) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    fun k ↦ (continuous_pow k).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    intervalIntegrable_const
  have h2 := (hint 1).const_mul c₁
  have h3 := (hint 2).const_mul c₂
  have h4 := (hint 3).const_mul c₃
  have h5 := (hint 4).const_mul c₄
  simp_rw [pow_one] at h2
  rw [intervalIntegral.integral_add (((h1.add h2).add h3).add h4) h5,
    intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow, integral_pow]
  norm_num
  ring

private lemma cubic_bs_integral (s b₀ b₁ b₂ b₃ : ℝ) :
    (∑ q ∈ ({1, 2, 3} : Finset ℕ),
      ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        ((Polynomial.derivative^[q])
          (C s * (C b₀ + C b₁ * X + C b₂ * X ^ 2 + C b₃ * X ^ 3))).eval η ^ 2) =
    (s * b₁) ^ 2 + (1 / 2) * (s * b₁) * (s * b₃) +
      (13 / 3) * (s * b₂) ^ 2 + (3129 / 80) * (s * b₃) ^ 2 := by
  have hpoly : C s * (C b₀ + C b₁ * X + C b₂ * X ^ 2 + C b₃ * X ^ 3) =
      C (s * b₀) + C (s * b₁) * X + C (s * b₂) * X ^ 2 + C (s * b₃) * X ^ 3 := by
    simp only [mul_add, ← mul_assoc, ← C_mul]
  rw [hpoly]
  have hsum : ∀ f : ℕ → ℝ, (∑ q ∈ ({1, 2, 3} : Finset ℕ), f q) = f 1 + (f 2 + f 3) := by
    intro f; simp [Finset.sum_insert, Finset.sum_singleton]
  rw [hsum]
  set a₁ : ℝ := s * b₁
  set a₂ : ℝ := s * b₂
  set a₃ : ℝ := s * b₃
  set p : Polynomial ℝ := C (s * b₀) + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3
  have hd1 : (Polynomial.derivative^[1]) p =
      C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 := by
    simp only [Function.iterate_one, p, derivative_add, derivative_C, zero_add,
      derivative_C_mul_X, derivative_C_mul_X_pow]
    norm_num
    ring
  have hd2 : (Polynomial.derivative^[2]) p = C (2 * a₂) + C (6 * a₃) * X := by
    rw [Function.iterate_succ_apply', hd1]
    simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X, derivative_C_mul_X_sq]
    ring
  have hd3 : (Polynomial.derivative^[3]) p = C (6 * a₃) := by
    rw [Function.iterate_succ_apply', hd2]
    simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X]
  rw [hd1, hd2, hd3]
  have he1 : (fun η : ℝ ↦
      (C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2).eval η ^ 2) =
      fun η ↦ a₁ ^ 2 + (4 * a₁ * a₂) * η + (4 * a₂ ^ 2 + 6 * a₁ * a₃) * η ^ 2 +
        (12 * a₂ * a₃) * η ^ 3 + (9 * a₃ ^ 2) * η ^ 4 := by
    ext η; simp [eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
  have he2 : (fun η : ℝ ↦ (C (2 * a₂) + C (6 * a₃) * X).eval η ^ 2) =
      fun η ↦ 4 * a₂ ^ 2 + (24 * a₂ * a₃) * η + (36 * a₃ ^ 2) * η ^ 2 + 0 * η ^ 3 + 0 * η ^ 4 := by
    ext η; simp [eval_add, eval_mul, eval_C, eval_X]; ring
  have he3 : (fun η : ℝ ↦ (C (6 * a₃)).eval η ^ 2) =
      fun η ↦ 36 * a₃ ^ 2 + 0 * η + 0 * η ^ 2 + 0 * η ^ 3 + 0 * η ^ 4 := by
    ext η; simp [eval_C]; ring
  rw [he1, he2, he3, integral_quartic_half, integral_quartic_half, integral_quartic_half]
  ring

/-- **Balsara–Shu `L_2` Integral Identity (Eq. (37))**: for every sub-stencil `k ∈ {0, 1, 2, 3}`,
`wenoBSBeta k v` equals `∑_{q=1}^3 ∫_{-1/2}^{1/2} (d^q p_k / dη^q)^2 dη` for the degree-3
cell-average reconstruction polynomial `weno7SubPoly k v`. -/
theorem wenoBSBeta_eq_integral (k : Fin 4) (v : Fin 7 → ℝ) :
    wenoBSBeta k v =
      ∑ q ∈ ({1, 2, 3} : Finset ℕ),
        ∫ η in (-1 / 2 : ℝ)..(1 / 2),
          ((Polynomial.derivative^[q]) (weno7SubPoly k v)).eval η ^ 2 := by
  fin_cases k
  · have hk : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hk, wenoBSBeta_def]; dsimp only
    rw [weno7SubPoly_zero_def, cubic_bs_integral]; ring
  · have hk : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
    rw [hk, wenoBSBeta_def]; dsimp only
    rw [weno7SubPoly_one_def, cubic_bs_integral]; ring
  · have hk : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
    rw [hk, wenoBSBeta_def]; dsimp only
    rw [weno7SubPoly_two_def, cubic_bs_integral]; ring
  · have hk : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
    rw [hk, wenoBSBeta_def]; dsimp only
    rw [weno7SubPoly_three_def, cubic_bs_integral]; ring

/-- Source discrepancy in `arxiv.tex:1078`: the printed expression for `β_0^{BS}` omits the
overall `1 / 240` factor and prints `547 f_{j-2}` instead of `547 f_{j-3}`, so on the unit
impulse `v = (1, 0, 0, 0, 0, 0, 0)` it evaluates to `0` rather than `547 / 240`. -/
theorem wenoBSBeta_printed_k0_ne_integral :
    let v : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 0]
    let printedBeta0 : ℝ :=
      v 0 * (547 * v 1 - 3882 * v 1 + 4642 * v 2 - 1854 * v 3) +
        v 1 * (7043 * v 1 - 17246 * v 2 + 7042 * v 3) +
        v 2 * (11003 * v 2 - 9402 * v 3) + 2107 * v 3 ^ 2
    printedBeta0 ≠ wenoBSBeta 0 v := by
  dsimp only
  rw [wenoBSBeta_def]
  norm_num

/-- Non-negativity `0 ≤ β_k^{BS}` of the Balsara–Shu smoothness indicators. -/
theorem wenoBSBeta_nonneg (k : Fin 4) (v : Fin 7 → ℝ) : 0 ≤ wenoBSBeta k v := by
  rw [wenoBSBeta_eq_integral]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun η _ ↦ sq_nonneg _

/-- Vanishing `β_k^{BS}(c, ..., c) = 0` on constant stencils. -/
theorem wenoBSBeta_const (k : Fin 4) (c : ℝ) : wenoBSBeta k (fun _ ↦ c) = 0 := by
  fin_cases k <;> rw [wenoBSBeta_def] <;> ring

/-- Shift invariance `β_k^{BS}(v + c) = β_k^{BS}(v)` under adding a constant `c`. -/
theorem wenoBSBeta_add_const (k : Fin 4) (v : Fin 7 → ℝ) (c : ℝ) :
    wenoBSBeta k (fun i ↦ v i + c) = wenoBSBeta k v := by
  fin_cases k <;> rw [wenoBSBeta_def, wenoBSBeta_def] <;> ring

private lemma sum_wenoBSAlpha_pos {ε : ℝ} {p : ℕ} {β : Fin 4 → ℝ}
    (hε : 0 < ε) (hβ : ∀ q : Fin 4, 0 ≤ β q) :
    0 < ∑ q : Fin 4, wenoBSAlpha ε p β q := by
  refine Finset.sum_pos (fun q _ ↦ ?_) Finset.univ_nonempty
  rw [wenoBSAlpha_def]
  exact div_pos (weno7IdealWeight_pos q) (pow_pos (add_pos_of_pos_of_nonneg hε (hβ q)) p)

/-- Positivity `0 < ω_k^{BS}` of the `WENO-BS` nonlinear weights for `ε > 0` and `β_q ≥ 0`. -/
theorem wenoBSWeight_pos {ε : ℝ} {p : ℕ} {β : Fin 4 → ℝ}
    (hε : 0 < ε) (hβ : ∀ q : Fin 4, 0 ≤ β q) (k : Fin 4) :
    0 < wenoBSWeight ε p β k := by
  rw [wenoBSWeight_def]
  refine div_pos ?_ (sum_wenoBSAlpha_pos hε hβ)
  rw [wenoBSAlpha_def]
  exact div_pos (weno7IdealWeight_pos k) (pow_pos (add_pos_of_pos_of_nonneg hε (hβ k)) p)

/-- Partition of unity `∑_{k=0}^3 ω_k^{BS} = 1` for `ε > 0` and `β_q ≥ 0` (`arxiv.tex:1063`). -/
theorem sum_wenoBSWeight_eq_one {ε : ℝ} {p : ℕ} {β : Fin 4 → ℝ}
    (hε : 0 < ε) (hβ : ∀ q : Fin 4, 0 ≤ β q) :
    ∑ k : Fin 4, wenoBSWeight ε p β k = 1 := by
  simp_rw [wenoBSWeight_def]
  rw [← Finset.sum_div]
  exact div_self (sum_wenoBSAlpha_pos hε hβ).ne'

/-- Non-negativity of the Castro et al. global smoothness indicator `τ_7` (Eq. (39)). -/
theorem wenoZTau7Castro_nonneg (β : Fin 4 → ℝ) : 0 ≤ wenoZTau7Castro β := by
  rw [wenoZTau7Castro_def]; exact abs_nonneg _

/-- Non-negativity of the Don–Borges global smoothness indicator `τ_7` (Eq. (40)). -/
theorem wenoZTau7DonBorges_nonneg (β : Fin 4 → ℝ) : 0 ≤ wenoZTau7DonBorges β := by
  rw [wenoZTau7DonBorges_def]; exact abs_nonneg _

private lemma sum_wenoZAlpha_pos {ε τ : ℝ} {p : ℕ} {β : Fin 4 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ q : Fin 4, 0 ≤ β q) :
    0 < ∑ q : Fin 4, wenoZAlpha ε τ p β q := by
  refine Finset.sum_pos (fun q _ ↦ ?_) Finset.univ_nonempty
  rw [wenoZAlpha_def]
  have hden : 0 < β q + ε := add_pos_of_nonneg_of_pos (hβ q) hε
  have hterm : 0 < 1 + (τ / (β q + ε)) ^ p :=
    add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (div_nonneg hτ hden.le) p)
  exact mul_pos (weno7IdealWeight_pos q) hterm

/-- Positivity `0 < ω_k^z` of the `WENO-Z` nonlinear weights for `ε > 0`, `τ ≥ 0`, `β_q ≥ 0`. -/
theorem wenoZWeight_pos {ε τ : ℝ} {p : ℕ} {β : Fin 4 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ q : Fin 4, 0 ≤ β q) (k : Fin 4) :
    0 < wenoZWeight ε τ p β k := by
  rw [wenoZWeight_def]
  refine div_pos ?_ (sum_wenoZAlpha_pos hε hτ hβ)
  rw [wenoZAlpha_def]
  have hden : 0 < β k + ε := add_pos_of_nonneg_of_pos (hβ k) hε
  have hterm : 0 < 1 + (τ / (β k + ε)) ^ p :=
    add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (div_nonneg hτ hden.le) p)
  exact mul_pos (weno7IdealWeight_pos k) hterm

/-- Partition of unity `∑_{k=0}^3 ω_k^z = 1` for `ε > 0`, `τ ≥ 0`, `β_q ≥ 0` (Eq. (38)). -/
theorem sum_wenoZWeight_eq_one {ε τ : ℝ} {p : ℕ} {β : Fin 4 → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hβ : ∀ q : Fin 4, 0 ≤ β q) :
    ∑ k : Fin 4, wenoZWeight ε τ p β k = 1 := by
  simp_rw [wenoZWeight_def]
  rw [← Finset.sum_div]
  exact div_self (sum_wenoZAlpha_pos hε hτ hβ).ne'

end Papers.arxiv_1611_06755
