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

public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.GreenKernel
public import Papers.arxiv_1610_09062.GreenPotential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Radial Supersolutions for Sublinear Choquard Equations

Constructs radial barriers `auxPhi`, `auxVarphi`, `supersolProfile`, and proves threshold
existence of classical punctured supersolutions (Lemma 3.2) for
`-Δ u + u = I_α[u^p] u^q` on `ℝ^N \ {0}` (`N ≥ 3`) in Huyuan Chen and Feng Zhou, *"Isolated
singularities of positive solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `auxPhi`, `auxVarphi`, `supersolProfile`: radial barriers `ϕ(r)`, `φ(x)`, and `w_t(x)`.
* `exists_supersol_linear_combo`: `W(x) = ϕ(‖x‖) + a₀ φ(x)` satisfying
  `-Δ W + W ≥ (2 / N) W + (c(τ) / 2) ‖x‖ ^ (τ - 2) exp(-‖x‖ ^ 2 / (2 N))` on `ℝ^N \ {0}`
  (Eq. (3.4)).
* `exists_supersol_threshold_of_strictSubcritical`: Lemma 3.2 threshold existence
  for `t ∈ (0, t₀]` in the strict subcritical existence regime.
* `exists_supersolProfile_le_const_mul_norm_rpow_tauZero`: exterior decay `O(‖x‖ ^ τ₀)` (`1 ≤ ‖x‖`).

## Source correspondence (`sublinear_1_20161029_2_.tex`)

* Section 3.2 (Eq. (3.4), Eq. (3.5)): `auxPhi`, `auxVarphi`, `supersolProfile`,
  `exists_supersol_linear_combo`.
* Lemma 3.2: `exists_supersol_threshold_of_strictSubcritical`.

## Formalization notes

* **Small-radius coercivity constant in Eq. (3.4) for `N ≥ 9`**: Literal `1 / 2` fails near
  `r = 0` when `N ≥ 9`, `τ ∈ [4 - N, 0)` since `-Δ (r^{2 - N} e^{-r² / (2 N)})` gives `((N - 4) / N)
  r^{2 - N} e^{-r² / (2 N)}`. Replacing `1 / 2` by `2 / N` gives `1 - 2 / N - (N - 4) / N = 2 / N
  > 1 / N²` in `exists_supersol_linear_combo` across `N ≥ 3` and full
  `τ ∈ (2 - N, min {0, 2 + α - (N - 2)(p + q)})`.
* **Supercritical exponent inequality Eq. (3.9) in Lemma 3.2**: `τ₀ ≤ -α / (p + q - 1)`
  is unnecessary; `(1 - α / N) * p + q > 1` gives `τ₀ * p < -N` and `α - N + τ₀ q ≤ τ₀` directly.
-/

public section
noncomputable section
namespace Papers.arxiv_1610_09062
open InnerProductSpace Laplacian MeasureTheory Metric Filter Set Topology
open scoped ContDiff

section RadialBarriers

/-- First radial barrier profile `ϕ(r) = (r ^ (2 - N) + r ^ τ) * exp (-r ^ 2 / (2 * N))`. -/
def auxPhi (N : ℕ) (τ r : ℝ) : ℝ :=
  (r ^ (2 - (N : ℝ)) + r ^ τ) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))

/-- Unfolding lemma for `auxPhi`. -/
theorem auxPhi_def (N : ℕ) (τ r : ℝ) :
    auxPhi N τ r = (r ^ (2 - (N : ℝ)) + r ^ τ) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) := by
  rw [auxPhi]

/-- `auxPhi N τ r` is strictly positive for `r > 0`. -/
theorem auxPhi_pos (N : ℕ) (τ : ℝ) {r : ℝ} (hr : 0 < r) : 0 < auxPhi N τ r := by
  rw [auxPhi_def]; exact mul_pos (add_pos (Real.rpow_pos_of_pos hr _)
    (Real.rpow_pos_of_pos hr _)) (Real.exp_pos _)

/-- `auxPhi N τ r` is nonnegative for `r ≥ 0`. -/
theorem auxPhi_nonneg (N : ℕ) (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ auxPhi N τ r := by
  rw [auxPhi_def]; exact mul_nonneg (add_nonneg (Real.rpow_nonneg hr _)
    (Real.rpow_nonneg hr _)) (Real.exp_pos _).le

/-- Second radial barrier profile `φ(x) = (r₀ + ‖x‖) ^ τ₀`. -/
def auxVarphi (r₀ τ₀ : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ := (r₀ + ‖x‖) ^ τ₀

/-- Unfolding lemma for `auxVarphi`. -/
theorem auxVarphi_def (r₀ τ₀ : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    auxVarphi r₀ τ₀ x = (r₀ + ‖x‖) ^ τ₀ := by rw [auxVarphi]

/-- `auxVarphi r₀ τ₀ x` is strictly positive whenever `0 < r₀`. -/
theorem auxVarphi_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (τ₀ : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    0 < auxVarphi r₀ τ₀ x := by
  rw [auxVarphi_def]; exact Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) _

/-- `auxVarphi r₀ τ₀ x` is nonnegative whenever `0 ≤ r₀`. -/
theorem auxVarphi_nonneg {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (τ₀ : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ auxVarphi r₀ τ₀ x := by
  rw [auxVarphi_def]; exact Real.rpow_nonneg (by linarith [norm_nonneg x]) _

/-- Scaled barrier `w_t(x) = t * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x)`. -/
def supersolProfile (N : ℕ) (τ a₀ r₀ τ₀ t : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  t * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x)

/-- Unfolding lemma for `supersolProfile`. -/
theorem supersolProfile_def (N : ℕ) (τ a₀ r₀ τ₀ t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    supersolProfile N τ a₀ r₀ τ₀ t x = t * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) := by
  rw [supersolProfile]

/-- `supersolProfile` is strictly positive away from the origin when `a₀, r₀, t > 0`. -/
theorem supersolProfile_pos {N : ℕ} {τ a₀ r₀ τ₀ t : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) : 0 < supersolProfile N τ a₀ r₀ τ₀ t x := by
  rw [supersolProfile_def]; exact mul_pos ht (add_pos (auxPhi_pos N τ (norm_pos_iff.mpr hx))
    (mul_pos ha₀ (auxVarphi_pos hr₀ τ₀ x)))

/-- `supersolProfile` is nonnegative everywhere when `0 ≤ a₀`, `0 ≤ r₀`, `0 ≤ t`. -/
theorem supersolProfile_nonneg {N : ℕ} {τ a₀ r₀ τ₀ t : ℝ} (ha₀ : 0 ≤ a₀) (hr₀ : 0 ≤ r₀)
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ supersolProfile N τ a₀ r₀ τ₀ t x := by
  rw [supersolProfile_def]; exact mul_nonneg ht (add_nonneg (auxPhi_nonneg N τ (norm_nonneg x))
    (mul_nonneg ha₀ (auxVarphi_nonneg hr₀ τ₀ x)))

private lemma dim_props {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  ⟨by omega, by exact_mod_cast hN, by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hN,
    by simp, Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)⟩

private lemma tauZero_rad_props {N : ℕ} (hN : 3 ≤ N) (α q : ℝ) :
    let τ₀ := tauZero N α q; let r₀ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
    τ₀ ≤ 2 - (N : ℝ) ∧ τ₀ < 0 ∧ 0 < τ₀ * (τ₀ - 1) ∧ 0 < r₀ :=
  have hτ₀_neg := tauZero_neg hN α q
  have hprod : 0 < tauZero N α q * (tauZero N α q - 1) := by nlinarith
  ⟨tauZero_le_two_sub_dim N α q, hτ₀_neg, hprod, mul_pos two_pos (Real.sqrt_pos.mpr hprod)⟩

private lemma laplacian_norm_rpow_mul_exp {N : ℕ} (hN : 3 ≤ N) (s : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖y‖ ^ s * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) x ∧
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) x =
      (s * (s + (N : ℝ) - 2) * ‖x‖ ^ (s - 2) - (((N : ℝ) + 2 * s) / (N : ℝ)) * ‖x‖ ^ s +
        (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (s + 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_props hN; have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let F : ℝ → ℝ := fun ρ ↦ ρ ^ s * Real.exp (-ρ ^ 2 / (2 * (N : ℝ)))
  have hFcd : ContDiffAt ℝ 2 F ‖x‖ := (Real.contDiffAt_rpow_const_of_ne hxpos.ne').mul
    (Real.contDiff_exp.contDiffAt.comp ‖x‖ (((contDiff_id.pow 2).neg.div_const _).contDiffAt))
  refine ⟨hFcd.comp x (contDiffAt_norm ℝ hx), ?_⟩
  change Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ F ‖y‖) x = _
  rw [hFcd.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  have hd_exp : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * (N : ℝ))))
      (Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) * (-ρ / (N : ℝ))) ρ := fun ρ ↦
    (Real.hasDerivAt_exp _).comp ρ ((((hasDerivAt_pow 2 ρ).neg).div_const
      (2 * (N : ℝ))).congr_deriv (by field_simp [hN0.ne']; ring))
  have hF1_ev : deriv F =ᶠ[𝓝 ‖x‖] fun ρ : ℝ ↦
      (s * ρ ^ (s - 1) - (1 / (N : ℝ)) * ρ ^ (s + 1)) * Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hxpos] with ρ (hρ : 0 < ρ)
    have hd : HasDerivAt F ((s * ρ ^ (s - 1)) * Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) +
        ρ ^ s * (Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) * (-ρ / (N : ℝ)))) ρ :=
      (Real.hasDerivAt_rpow_const (p := s) (Or.inl hρ.ne')).mul (hd_exp ρ)
    have hρ1 : ρ ^ s * ρ = ρ ^ (s + 1) := by
      simpa [Real.rpow_one] using (Real.rpow_add hρ s 1).symm
    rw [hd.deriv, ← hρ1]; ring
  have hF2 : deriv (deriv F) ‖x‖ =
      (s * (s - 1) * ‖x‖ ^ (s - 2) - ((2 * s + 1) / (N : ℝ)) * ‖x‖ ^ s +
        (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (s + 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
    rw [hF1_ev.deriv_eq]
    have hdP : HasDerivAt (fun ρ : ℝ ↦ s * ρ ^ (s - 1) - (1 / (N : ℝ)) * ρ ^ (s + 1))
        (s * (s - 1) * ‖x‖ ^ (s - 2) - ((s + 1) / (N : ℝ)) * ‖x‖ ^ s) ‖x‖ := by
      refine (((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hxpos.ne')).const_mul s).sub
        ((Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl hxpos.ne')).const_mul _)).congr_deriv ?_
      rw [show s - 1 - 1 = s - 2 by ring, show s + 1 - 1 = s by ring]; ring
    have hp1 : ‖x‖ ^ (s - 1) * ‖x‖ = ‖x‖ ^ s := by
      simpa [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hxpos (s - 1) 1).symm
    have hp2 : ‖x‖ ^ (s + 1) * ‖x‖ = ‖x‖ ^ (s + 2) := by
      simpa [Real.rpow_one, show s + 1 + 1 = s + 2 by ring] using
        (Real.rpow_add hxpos (s + 1) 1).symm
    have hd : HasDerivAt (fun ρ ↦ (s * ρ ^ (s - 1) - (1 / (N : ℝ)) * ρ ^ (s + 1)) *
        Real.exp (-ρ ^ 2 / (2 * (N : ℝ))))
        ((s * (s - 1) * ‖x‖ ^ (s - 2) - ((s + 1) / (N : ℝ)) * ‖x‖ ^ s) *
          Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) +
          (s * ‖x‖ ^ (s - 1) - (1 / (N : ℝ)) * ‖x‖ ^ (s + 1)) *
            (Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) * (-‖x‖ / (N : ℝ)))) ‖x‖ :=
      hdP.mul (hd_exp ‖x‖)
    rw [hd.deriv]
    linear_combination (-s / (N : ℝ) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) * hp1 +
      (1 / (N : ℝ) ^ 2 * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) * hp2
  have hd_div : ∀ a : ℝ, ‖x‖ ^ a / ‖x‖ = ‖x‖ ^ (a - 1) := fun a ↦ by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hxpos, sub_eq_add_neg]
  rw [hF2, hF1_ev.self_of_nhds,
    show ((N : ℝ) - 1) * ((s * ‖x‖ ^ (s - 1) - (1 / (N : ℝ)) * ‖x‖ ^ (s + 1)) *
      Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) / ‖x‖ =
      ((N : ℝ) - 1) * (s * (‖x‖ ^ (s - 1) / ‖x‖) - (1 / (N : ℝ)) * (‖x‖ ^ (s + 1) / ‖x‖)) *
        Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) by ring, hd_div, hd_div,
    show s - 1 - 1 = s - 2 by ring, show s + 1 - 1 = s by ring]
  field_simp [hN0.ne']; ring

private lemma laplacian_auxPhi {N : ℕ} (hN : 3 ≤ N) (τ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x ∧
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x =
      ((τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) - (((N : ℝ) + 2 * τ) / (N : ℝ)) * ‖x‖ ^ τ +
          (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2)) +
        ((((N : ℝ) - 4) / (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ)) +
          (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ)))) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_props hN
  have h1 := laplacian_norm_rpow_mul_exp hN (2 - (N : ℝ)) hx
  have h2 := laplacian_norm_rpow_mul_exp hN τ hx
  have heq_fn : (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) =
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (2 -
        (N : ℝ)) * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) +
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ τ * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) :=
    funext fun y ↦ by simp only [Pi.add_apply, auxPhi_def]; ring
  rw [heq_fn]; refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.1.laplacian_add h2.1, h1.2, h2.2,
    show (2 - (N : ℝ)) * (2 - (N : ℝ) + (N : ℝ) - 2) = 0 by ring,
    show ((N : ℝ) + 2 * (2 - (N : ℝ))) / (N : ℝ) = -(((N : ℝ) - 4) / (N : ℝ)) by
      field_simp [hN0.ne']; ring,
    show 2 - (N : ℝ) + 2 = 4 - (N : ℝ) by ring]; ring

private lemma rpow_mul_exp_bdd_ge_one {N : ℕ} (hN : 3 ≤ N) (s : ℝ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → r ^ s * Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ C := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_props hN
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / (2 * (N : ℝ))) (by positivity)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_id.rpow_const fun r (hr : r ∈ Icc 1 (max R₁ 1)) ↦
      Or.inl (zero_lt_one.trans_le hr.1).ne')).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const _)).continuousOn)
  refine ⟨max M 1 + 1, by positivity, fun r hr1 ↦ ?_⟩
  by_cases hle : r ≤ max R₁ 1
  · exact ((le_abs_self _).trans (hM r ⟨hr1, hle⟩)).trans ((le_max_left M 1).trans (by linarith))
  · push Not at hle
    have hexp : Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ Real.exp (-(1 / (2 * (N : ℝ))) * r) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right (by nlinarith : r ≤ r ^ 2)
        (by positivity : 0 ≤ 2 * (N : ℝ))
      linarith [show -(1 / (2 * (N : ℝ))) * r = -(r / (2 * (N : ℝ))) by ring,
        show -r ^ 2 / (2 * (N : ℝ)) = -(r ^ 2 / (2 * (N : ℝ))) by ring]
    exact ((mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (zero_lt_one.trans_le hr1).le _)).trans
      (hR₁ r ((le_max_left R₁ 1).trans hle.le))).trans ((le_max_right M 1).trans (by linarith))

private lemma laplacian_auxVarphi_eq {N : ℕ} (_hN : 3 ≤ N) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (τ₀ : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (auxVarphi r₀ τ₀) x ∧ Δ (auxVarphi r₀ τ₀) x =
      τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) + ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hsum_pos : 0 < r₀ + ‖x‖ := by linarith
  let G : ℝ → ℝ := fun ρ ↦ (r₀ + ρ) ^ τ₀
  have hGcd : ContDiffAt ℝ 2 G ‖x‖ :=
    (Real.contDiffAt_rpow_const_of_ne hsum_pos.ne').comp ‖x‖ (contDiffAt_const.add contDiffAt_id)
  refine ⟨hGcd.comp x (contDiffAt_norm ℝ hx), ?_⟩
  change Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ G ‖y‖) x = _
  rw [hGcd.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  have hG1_ev : deriv G =ᶠ[𝓝 ‖x‖] fun ρ : ℝ ↦ τ₀ * (r₀ + ρ) ^ (τ₀ - 1) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -r₀ < ‖x‖)] with ρ (hρ : -r₀ < ρ)
    have h1 : HasDerivAt (fun t : ℝ ↦ r₀ + t) 1 ρ := by simpa using (hasDerivAt_id ρ).const_add r₀
    have hd : HasDerivAt G (τ₀ * (r₀ + ρ) ^ (τ₀ - 1) * 1) ρ :=
      (Real.hasDerivAt_rpow_const (p := τ₀) (Or.inl (by linarith : r₀ + ρ ≠ 0))).comp ρ h1
    rw [hd.deriv, mul_one]
  have hG2 : deriv (deriv G) ‖x‖ = τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) := by
    rw [hG1_ev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ r₀ + t) 1 ‖x‖ := by
      simpa using (hasDerivAt_id ‖x‖).const_add r₀
    simpa [show τ₀ - 1 - 1 = τ₀ - 2 by ring, mul_assoc] using (((Real.hasDerivAt_rpow_const
      (p := τ₀ - 1) (Or.inl hsum_pos.ne')).comp ‖x‖ h1).const_mul τ₀).deriv
  rw [hG2, hG1_ev.self_of_nhds]; ring

private lemma laplacian_auxVarphi_le {N : ℕ} (hN : 3 ≤ N) {τ₀ : ℝ}
    (hτ₀ : τ₀ ≤ 2 - (N : ℝ)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (auxVarphi (2 * Real.sqrt (τ₀ * (τ₀ - 1))) τ₀) x ∧
    Δ (auxVarphi (2 * Real.sqrt (τ₀ * (τ₀ - 1))) τ₀) x ≤
      (1 / 4 : ℝ) * auxVarphi (2 * Real.sqrt (τ₀ * (τ₀ - 1))) τ₀ x := by
  obtain ⟨_, hN3, _, _, _⟩ := dim_props hN
  have hτ₀_neg : τ₀ < 0 := by linarith
  have hprod_pos : 0 < τ₀ * (τ₀ - 1) := by nlinarith
  set r₀ : ℝ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  have hr₀_pos : 0 < r₀ := mul_pos two_pos (Real.sqrt_pos.mpr hprod_pos)
  have hr₀_sq : r₀ ^ 2 = 4 * (τ₀ * (τ₀ - 1)) := by
    dsimp [r₀]; rw [mul_pow, Real.sq_sqrt hprod_pos.le]; norm_num
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hsum_pos : 0 < r₀ + ‖x‖ := by linarith
  obtain ⟨hcd, heq⟩ := laplacian_auxVarphi_eq hN hr₀_pos τ₀ hx
  refine ⟨hcd, ?_⟩; rw [heq]
  have hterm2_nonpos : ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by linarith) hτ₀_neg.le) (Real.rpow_nonneg hsum_pos.le _)) hxpos.le
  have hrpow_le : (r₀ + ‖x‖) ^ (τ₀ - 2) ≤ (1 / r₀ ^ 2) * auxVarphi r₀ τ₀ x := by
    rw [auxVarphi_def, show τ₀ - 2 = -2 + τ₀ by ring, Real.rpow_add hsum_pos]
    have hneg2 : (r₀ + ‖x‖) ^ (-2 : ℝ) ≤ 1 / r₀ ^ 2 := by
      have h := Real.rpow_le_rpow_of_nonpos hr₀_pos (by linarith : r₀ ≤ r₀ + ‖x‖)
        (by norm_num : (-2 : ℝ) ≤ 0)
      rwa [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀_pos.le,
        Real.rpow_natCast, ← one_div] at h
    exact mul_le_mul_of_nonneg_right hneg2 (Real.rpow_nonneg hsum_pos.le _)
  have hterm1 : τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) ≤ (1 / 4 : ℝ) * auxVarphi r₀ τ₀ x :=
    (mul_le_mul_of_nonneg_left hrpow_le hprod_pos.le).trans_eq
      (by rw [hr₀_sq]; field_simp [(by linarith : τ₀ ≠ 0), (by linarith : τ₀ - 1 ≠ 0)])
  linarith

/-- Linear combination `W(x) = auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x` is `C²` away from `0` and
satisfies `(2 / (N : ℝ)) * W x + ((-τ * (N - 2 + τ)) / 2) * ‖x‖ ^ (τ - 2) *
exp (-‖x‖ ^ 2 / (2 * N)) ≤ -Δ W x + W x` for all `x ≠ 0` whenever `3 ≤ N` and `τ ∈ (2 - N, 0)`. -/
theorem exists_supersol_linear_combo {N : ℕ} (hN : 3 ≤ N) (α q : ℝ) {τ : ℝ}
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0) :
    let τ₀ := tauZero N α q
    let r₀ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
    ∃ a₀ > 0,
      ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦
        auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        (2 / (N : ℝ)) * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) +
          ((-τ * ((N : ℝ) - 2 + τ)) / 2) * ‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) ≤
          -Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ + a₀ * auxVarphi r₀ τ₀ y) x +
            (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) := by
  obtain ⟨_, hN3, hN0, _, _⟩ := dim_props hN
  obtain ⟨hτ₀_le, hτ₀_neg, _, hr₀_pos⟩ := tauZero_rad_props hN α q
  let τ₀ : ℝ := tauZero N α q; let r₀ : ℝ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  set cτ : ℝ := -τ * ((N : ℝ) - 2 + τ)
  have hcτ_pos : 0 < cτ := mul_pos (neg_pos.mpr hτ_neg) (by linarith)
  let c₁ : ℝ := 1 - 2 / (N : ℝ) - ((N : ℝ) - 4) / (N : ℝ); let c₂ : ℝ := 1 / (N : ℝ) ^ 2
  let c₃ : ℝ := 1 - 2 / (N : ℝ) + ((N : ℝ) + 2 * τ) / (N : ℝ)
  have hc₁_eq : c₁ = 2 / (N : ℝ) := by dsimp [c₁]; field_simp [hN0.ne']; ring
  have hc₃_eq : c₃ = 2 * ((N : ℝ) - 1 + τ) / (N : ℝ) := by dsimp [c₃]; field_simp [hN0.ne']; ring
  have hc₃_ge : 2 / (N : ℝ) < c₃ := by rw [hc₃_eq]; exact div_lt_div_of_pos_right (by linarith) hN0
  let H : ℝ → ℝ := fun r ↦ (c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ)) + c₃ * r ^ τ -
    c₂ * r ^ (τ + 2) + (cτ / 2) * r ^ (τ - 2)) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))
  let δ : ℝ := 1; have hδ_pos : (0 : ℝ) < δ := one_pos
  have hH_near : ∀ r : ℝ, 0 < r → r < δ → 0 ≤ H r := fun r hr0 hrδ ↦ by
    have hpow2 : r ^ (4 - (N : ℝ)) = r ^ 2 * r ^ (2 - (N : ℝ)) := by
      rw [show (4 : ℝ) - (N : ℝ) = 2 + (2 - (N : ℝ)) by ring, Real.rpow_add hr0, Real.rpow_two]
    have hpowτ : r ^ (τ + 2) = r ^ 2 * r ^ τ := by
      rw [show τ + 2 = 2 + τ by ring, Real.rpow_add hr0, Real.rpow_two]
    have hN_sq : (1 : ℝ) / (N : ℝ) ^ 2 ≤ 2 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
    have h1 : (1 / (N : ℝ) ^ 2) * r ^ 2 ≤ 2 / (N : ℝ) :=
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hrδ.le) (by positivity)).trans_eq
        (mul_one _)).trans hN_sq
    have ht1 : 0 ≤ c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ)) := by
      rw [hpow2, hc₁_eq]; dsimp [c₂]
      linarith [mul_nonneg (sub_nonneg.mpr h1) (Real.rpow_nonneg hr0.le (2 - (N : ℝ))),
        show (2 / (N : ℝ) - 1 / (N : ℝ) ^ 2 * r ^ 2) * r ^ (2 - (N : ℝ)) =
          2 / (N : ℝ) * r ^ (2 - (N : ℝ)) - 1 / (N : ℝ) ^ 2 * (r ^ 2 * r ^ (2 - (N : ℝ))) by ring]
    have ht2 : 0 ≤ c₃ * r ^ τ - c₂ * r ^ (τ + 2) := by
      rw [hpowτ]; dsimp [c₂]
      linarith [mul_nonneg (sub_nonneg.mpr (h1.trans hc₃_ge.le)) (Real.rpow_nonneg hr0.le τ),
        show (c₃ - 1 / (N : ℝ) ^ 2 * r ^ 2) * r ^ τ =
          c₃ * r ^ τ - 1 / (N : ℝ) ^ 2 * (r ^ 2 * r ^ τ) by ring]
    have hct : 0 ≤ (cτ / 2) * r ^ (τ - 2) := by positivity
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  let G_tail : ℝ → ℝ := fun r ↦ |H r| * (r₀ + r) ^ (-τ₀)
  obtain ⟨B₁, _, hB₁⟩ := rpow_mul_exp_bdd_ge_one hN (2 - (N : ℝ) + (-τ₀))
  obtain ⟨B₂, _, hB₂⟩ := rpow_mul_exp_bdd_ge_one hN (4 - (N : ℝ) + (-τ₀))
  obtain ⟨B₃, _, hB₃⟩ := rpow_mul_exp_bdd_ge_one hN (τ + (-τ₀))
  obtain ⟨B₄, _, hB₄⟩ := rpow_mul_exp_bdd_ge_one hN (τ + 2 + (-τ₀))
  obtain ⟨B₅, _, hB₅⟩ := rpow_mul_exp_bdd_ge_one hN (τ - 2 + (-τ₀))
  let B : ℝ := max (max (max B₁ B₂) (max B₃ B₄)) (max B₅ 0)
  let M_far : ℝ := (2 : ℝ) ^ (-τ₀) * (|c₁| + c₂ + |c₃| + c₂ + |cτ / 2|) * B + 1
  let R₁ : ℝ := max (max 1 r₀) δ
  have hG_cont : ContinuousOn G_tail (Icc δ R₁) := by
    have hp : ∀ s : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ s) (Ioi 0) :=
      fun s ↦ continuousOn_id.rpow_const fun _ hr ↦ Or.inl (mem_Ioi.mp hr).ne'
    have hH_cont : ContinuousOn H (Ioi 0) :=
      ((((((hp (2 - (N : ℝ))).const_mul c₁).sub ((hp (4 - (N : ℝ))).const_mul c₂)).add
        ((hp τ).const_mul c₃)).sub ((hp (τ + 2)).const_mul c₂)).add
        ((hp (τ - 2)).const_mul (cτ / 2))).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const _)).continuousOn
    exact (hH_cont.mono (fun r (hr : r ∈ Icc δ R₁) ↦ lt_of_lt_of_le hδ_pos hr.1)).abs.mul
      (((continuousOn_const (c := r₀)).add continuousOn_id).rpow_const
        (fun r (hr : r ∈ Icc δ R₁) ↦ Or.inl (by dsimp; linarith [hr.1])))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  set M : ℝ := max (max M₁ M_far) 0
  have hG_bound : ∀ r : ℝ, δ ≤ r → G_tail r ≤ M := fun r hr ↦ by
    by_cases hle : r ≤ R₁
    · exact ((le_abs_self _).trans (hM₁ r ⟨hr, hle⟩)).trans
        ((le_max_left M₁ M_far).trans (le_max_left _ 0))
    · push Not at hle
      have hr1 : 1 ≤ r := (le_max_left 1 r₀).trans ((le_max_left _ δ).trans hle.le)
      have hrr0 : r₀ ≤ r := (le_max_right 1 r₀).trans ((le_max_left _ δ).trans hle.le)
      have hrpos : 0 < r := zero_lt_one.trans_le hr1; have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
      have hsum_le : (r₀ + r) ^ (-τ₀) ≤ 2 ^ (-τ₀) * r ^ (-τ₀) := by
        rw [← Real.mul_rpow zero_le_two hrpos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith [hrr0]) (neg_nonneg.mpr hτ₀_neg.le)
      have hterm : ∀ {s Bi : ℝ}, (∀ u : ℝ, 1 ≤ u → u ^ (s + (-τ₀)) *
          Real.exp (-u ^ 2 / (2 * (N : ℝ))) ≤ Bi) → Bi ≤ B →
          r ^ s * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀) ≤ 2 ^ (-τ₀) * B :=
        fun {s _} hB hBi ↦ by
          calc r ^ s * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)
              ≤ r ^ s * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (2 ^ (-τ₀) * r ^ (-τ₀)) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 2 ^ (-τ₀) * (r ^ (s + (-τ₀)) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) := by
                rw [Real.rpow_add hrpos]; ring
            _ ≤ 2 ^ (-τ₀) * B := mul_le_mul_of_nonneg_left ((hB r hr1).trans hBi) (by positivity)
      have htri : |c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ)) +
            c₃ * r ^ τ - c₂ * r ^ (τ + 2) + (cτ / 2) * r ^ (τ - 2)| ≤
          |c₁| * r ^ (2 - (N : ℝ)) + c₂ * r ^ (4 - (N : ℝ)) +
            |c₃| * r ^ τ + c₂ * r ^ (τ + 2) + |cτ / 2| * r ^ (τ - 2) := by
        have t1 := abs_add_le (c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ)) +
          c₃ * r ^ τ - c₂ * r ^ (τ + 2)) ((cτ / 2) * r ^ (τ - 2))
        have t2 := abs_sub (c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ)) +
          c₃ * r ^ τ) (c₂ * r ^ (τ + 2))
        have t3 := abs_add_le (c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ))) (c₃ * r ^ τ)
        have t4 := abs_sub (c₁ * r ^ (2 - (N : ℝ))) (c₂ * r ^ (4 - (N : ℝ)))
        simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrpos _),
          abs_of_nonneg hc₂] at t1 t2 t3 t4; linarith
      have ht1 := hterm hB₁ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      have ht2 := hterm hB₂ (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      have ht3 := hterm hB₃ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have ht4 := hterm hB₄ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have ht5 := hterm hB₅ ((le_max_left _ _).trans (le_max_right _ _))
      have hfar : G_tail r ≤ M_far := by
        let E := Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)
        have h_est : (|c₁| * r ^ (2 - (N : ℝ)) + c₂ * r ^ (4 - (N : ℝ)) + |c₃| * r ^ τ +
              c₂ * r ^ (τ + 2) + |cτ / 2| * r ^ (τ - 2)) * E ≤ M_far := by
          have hl : (|c₁| * r ^ (2 - (N : ℝ)) + c₂ * r ^ (4 - (N : ℝ)) + |c₃| * r ^ τ +
              c₂ * r ^ (τ + 2) + |cτ / 2| * r ^ (τ - 2)) * E =
            |c₁| * (r ^ (2 - (N : ℝ)) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)) +
            c₂ * (r ^ (4 - (N : ℝ)) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)) +
            |c₃| * (r ^ τ * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)) +
            c₂ * (r ^ (τ + 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)) +
            |cτ / 2| * (r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) * (r₀ + r) ^ (-τ₀)) := by
            dsimp [E]; ring
          have hm : ∀ {a x b : ℝ}, 0 ≤ a → x ≤ b → a * x ≤ a * b := fun h0 hxb ↦
            mul_le_mul_of_nonneg_left hxb h0
          rw [hl]; linarith [hm (abs_nonneg c₁) ht1, hm hc₂ ht2, hm (abs_nonneg c₃) ht3,
            hm hc₂ ht4, hm (abs_nonneg (cτ / 2)) ht5,
            show M_far = |c₁| * (2 ^ (-τ₀) * B) + c₂ * (2 ^ (-τ₀) * B) + |c₃| * (2 ^ (-τ₀) * B) +
              c₂ * (2 ^ (-τ₀) * B) + |cτ / 2| * (2 ^ (-τ₀) * B) + 1 by dsimp [M_far]; ring]
        calc G_tail r = |c₁ * r ^ (2 - (N : ℝ)) - c₂ * r ^ (4 - (N : ℝ)) + c₃ * r ^ τ -
              c₂ * r ^ (τ + 2) + (cτ / 2) * r ^ (τ - 2)| * E := by
              dsimp [G_tail, H, E]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right htri (by dsimp [E]; positivity)).trans h_est
      exact hfar.trans ((le_max_right M₁ M_far).trans (le_max_left _ 0))
  refine ⟨12 * M + 1, by positivity, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    exact ((laplacian_auxPhi hN τ hx0).1.add
      (contDiffAt_const.mul (laplacian_auxVarphi_le hN hτ₀_le hx0).1)).contDiffWithinAt
  · set r : ℝ := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx
    have hL1 := laplacian_auxPhi hN τ hx
    have hL2 : ContDiffAt ℝ 2 (auxVarphi r₀ τ₀) x ∧ Δ (auxVarphi r₀ τ₀) x ≤
        (1 / 4 : ℝ) * auxVarphi r₀ τ₀ x := laplacian_auxVarphi_le hN hτ₀_le hx
    have hΔsum : Δ (fun y : EuclideanSpace ℝ (Fin N) ↦
          auxPhi N τ ‖y‖ + (12 * M + 1) * auxVarphi r₀ τ₀ y) x =
        Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x +
          (12 * M + 1) * Δ (auxVarphi r₀ τ₀) x := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦
            auxPhi N τ ‖y‖ + (12 * M + 1) * auxVarphi r₀ τ₀ y) =
          (fun y ↦ auxPhi N τ ‖y‖) + ((12 * M + 1) • auxVarphi r₀ τ₀ (N := N)) := by
        ext y; simp [smul_eq_mul]
      have hadd := hL1.1.laplacian_add (hL2.1.const_smul (12 * M + 1))
      rw [hfn]; erw [hadd, laplacian_smul (12 * M + 1) hL2.1]; simp [smul_eq_mul]
    have hH_id : -Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x +
        (1 - 2 / (N : ℝ)) * auxPhi N τ r -
        (cτ / 2) * r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) = H r := by
      rw [hL1.2, auxPhi_def]; dsimp [H, cτ, c₁, c₂, c₃]; ring
    have hcoeff_phi : (3 / 4 : ℝ) - 2 / (N : ℝ) ≥ (1 / 12 : ℝ) := by
      linarith [div_le_div_of_nonneg_left zero_le_two (by norm_num) hN3]
    have hH_add : 0 ≤ H r + (12 * M + 1) * ((3 / 4 : ℝ) - 2 / (N : ℝ)) * auxVarphi r₀ τ₀ x := by
      by_cases hrδ : r < δ
      · have h_nn : 0 ≤ (12 * M + 1) * ((3 / 4 : ℝ) - 2 / (N : ℝ)) * auxVarphi r₀ τ₀ x :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (auxVarphi_nonneg hr₀_pos.le τ₀ x)
        linarith [hH_near r hr0 hrδ]
      · push Not at hrδ; have hG := hG_bound r hrδ; dsimp [G_tail] at hG
        have habs_H : |H r| ≤ M * auxVarphi r₀ τ₀ x := by
          rw [auxVarphi_def]
          calc |H r| = (|H r| * (r₀ + r) ^ (-τ₀)) * (r₀ + r) ^ τ₀ := by
                rw [mul_assoc, ← Real.rpow_add (by linarith), neg_add_cancel,
                  Real.rpow_zero, mul_one]
            _ ≤ M * (r₀ + r) ^ τ₀ :=
              mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg (by linarith) _)
        have hM_le : M * auxVarphi r₀ τ₀ x ≤
            (12 * M + 1) * ((3 / 4 : ℝ) - 2 / (N : ℝ)) * auxVarphi r₀ τ₀ x :=
          mul_le_mul_of_nonneg_right (by nlinarith [hcoeff_phi, (by positivity : 0 ≤ M)])
            (auxVarphi_nonneg hr₀_pos.le τ₀ x)
        linarith [neg_abs_le (H r)]
    rw [hΔsum]; have hL2_mul := mul_le_mul_of_nonneg_left hL2.2 (by positivity : 0 ≤ 12 * M + 1)
    dsimp [cτ] at hH_id hH_add; linarith

end RadialBarriers

section SupersolThreshold

private lemma ae_ne_zero {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma rpow_add_le_two_rpow_mul {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have h1 := Real.rpow_le_rpow (by positivity) (by linarith [le_max_left a b, le_max_right a b] :
    a + b ≤ 2 * max a b) hs.le
  have h2 : (max a b) ^ s ≤ a ^ s + b ^ s := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha s]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb s]
  calc (a + b) ^ s ≤ (2 * max a b) ^ s := h1
    _ = 2 ^ s * (max a b) ^ s := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ s * (a ^ s + b ^ s) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma rieszPotentialReal_le_of_ball_split {N : ℕ}
    {α r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (_hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_int : Integrable g volume)
    (hg_nn : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ g y)
    (x : EuclideanSpace ℝ (Fin N)) (hg_near : ∀ᵐ y ∂volume.restrict (ball x r), g y ≤ M) :
    IsRieszIntegrableAt α g x ∧ rieszPotentialReal α g x ≤
      M * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (r ^ α / α)) +
        r ^ (α - (N : ℝ)) * ∫ y, g y := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have hk_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
  have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
    (s := α - (N : ℝ)) (by rw [hfin]; linarith) x (R := r)
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) (ball x r) volume := by
    refine (hint_k.mul_const M).mono' (hk_meas.restrict.mul hg_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [hg_near, ae_restrict_of_ae hg_nn] with y hy hy0
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy0)]
    exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (norm_nonneg _) _)
  have h2_pt : ∀ᵐ y ∂volume.restrict (ball x r)ᶜ,
      ‖x - y‖ ^ (α - (N : ℝ)) * g y ≤ r ^ (α - (N : ℝ)) * g y := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl, ae_restrict_of_ae hg_nn] with y hy hy0
    have hxy_ge : r ≤ ‖x - y‖ := by
      have h := hy; rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at h; exact h
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hxy_ge (by linarith)) hy0
  have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) (ball x r)ᶜ volume := by
    refine (hg_int.integrableOn.const_mul (r ^ (α - (N : ℝ)))).mono'
      (hk_meas.restrict.mul hg_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [h2_pt, ae_restrict_of_ae hg_nn] with y hy hy0
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy0)]
  refine ⟨?_, ?_⟩
  · rw [isRieszIntegrableAt_iff, ← integrableOn_univ, ← union_compl_self (ball x r)]
    exact h1.union h2
  rw [rieszPotentialReal_def, ← setIntegral_univ, ← union_compl_self (ball x r),
    setIntegral_union disjoint_compl_right measurableSet_ball.compl h1 h2]
  have hI1 : ∫ y in ball x r, ‖x - y‖ ^ (α - (N : ℝ)) * g y ≤
      M * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (r ^ α / α)) := by
    calc ∫ y in ball x r, ‖x - y‖ ^ (α - (N : ℝ)) * g y
        ≤ M * ∫ y in ball x r, ‖x - y‖ ^ (α - (N : ℝ)) := by
          rw [← integral_const_mul]; refine setIntegral_mono_ae_restrict h1 (hint_k.const_mul M) ?_
          filter_upwards [hg_near] with y hy
          rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
            (by rw [hfin]; linarith) hr.le x, hfin, show (N : ℝ) + (α - (N : ℝ)) = α by ring]
  have hI2 : ∫ y in (ball x r)ᶜ, ‖x - y‖ ^ (α - (N : ℝ)) * g y ≤ r ^ (α - (N : ℝ)) * ∫ y, g y :=
    ((setIntegral_mono_ae_restrict h2 (hg_int.integrableOn.const_mul _) h2_pt).trans_eq
      (integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hg_int hg_nn) (by positivity))
  linarith

private lemma rieszPotentialReal_auxVarphi_rpow_le {N : ℕ} (hN : 3 ≤ N)
    {α p r₀ τ₀ : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (_hp : 0 < p) (hr₀ : 0 < r₀)
    (hτ₀p : τ₀ * p < -(N : ℝ)) :
    ∃ c₇ > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      IsRieszIntegrableAt α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x ∧
      rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x ≤
        c₇ * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := by
  obtain ⟨_, hN3, _, hfin, _⟩ := dim_props hN
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (r₀ + ‖y‖) ^ (τ₀ * p)
  rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ auxVarphi r₀ τ₀ y ^ p) = g from
    funext fun y ↦ by rw [auxVarphi_def, ← Real.rpow_mul (by linarith [norm_nonneg y])]]
  have hg_cont : Continuous g := (continuous_const.add continuous_norm).rpow_const
    fun y : EuclideanSpace ℝ (Fin N) ↦ Or.inl (by dsimp; linarith [norm_nonneg y])
  have hg_pos : ∀ y, 0 < g y := fun y ↦ Real.rpow_pos_of_pos (by linarith [norm_nonneg y]) _
  have hg_int : Integrable g volume := by
    have h2 : IntegrableOn g (closedBall 0 1)ᶜ volume := by
      refine (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one |>.mpr
        (by rw [hfin]; exact hτ₀p)).mono' hg_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy
      rw [Real.norm_of_nonneg (hg_pos y).le]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)]
    exact (hg_cont.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 1)).union h2
  let M₁ : ℝ := ∫ y, g y; have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun y ↦ (hg_pos y).le
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
  let C_case1 : ℝ :=
    (r₀ ^ (τ₀ * p) * ((N : ℝ) * V₁ * ((1 : ℝ) ^ α / α)) + M₁) * (3 * r₀) ^ ((N : ℝ) - α)
  let C_case2 : ℝ := ((N : ℝ) * V₁ / α) * r₀ ^ (τ₀ * p + (N : ℝ)) *
    (3 : ℝ) ^ ((N : ℝ) - α) + (1 / 3 : ℝ) ^ (α - (N : ℝ)) * M₁
  refine ⟨max C_case1 C_case2 + 1, by positivity, fun x _ ↦ ?_⟩
  by_cases hx_le : ‖x‖ ≤ 2 * r₀
  · obtain ⟨hint_x, hpot_x⟩ := rieszPotentialReal_le_of_ball_split hα₀ hαN zero_lt_one
      (by positivity) hg_int (ae_of_all _ fun y ↦ (hg_pos y).le) x (ae_of_all _ fun y ↦
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [norm_nonneg y]) (by linarith))
    have hpow_le : (3 * r₀) ^ (α - (N : ℝ)) ≤ (r₀ + ‖x‖) ^ (α - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg x]) (by linarith) (by linarith)
    have hpow_id : (3 * r₀) ^ ((N : ℝ) - α) * (3 * r₀) ^ (α - (N : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), sub_add_sub_cancel, sub_self, Real.rpow_zero]
    refine ⟨hint_x, ?_⟩
    calc rieszPotentialReal α g x ≤ r₀ ^ (τ₀ * p) * ((N : ℝ) * V₁ * ((1 : ℝ) ^ α / α)) + M₁ := by
          simpa [M₁, V₁] using hpot_x
      _ = C_case1 * (3 * r₀) ^ (α - (N : ℝ)) := by
          dsimp [C_case1]; conv_rhs => rw [mul_assoc, hpow_id, mul_one]
      _ ≤ C_case1 * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (max C_case1 C_case2 + 1) * (r₀ + ‖x‖) ^ (α - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith))
            (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
  · push Not at hx_le; set r : ℝ := ‖x‖ / 2; have hr_pos : 0 < r := by positivity
    have hnear : ∀ᵐ y ∂volume.restrict (ball x r), g y ≤ r ^ (τ₀ * p) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hxy : ‖x - y‖ < r := by rw [norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hy
      have hy_ge : r ≤ r₀ + ‖y‖ := by
        have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; dsimp [r] at *; linarith
      exact Real.rpow_le_rpow_of_nonpos hr_pos hy_ge (by linarith)
    obtain ⟨hint_x, hpot_x⟩ := rieszPotentialReal_le_of_ball_split hα₀ hαN hr_pos
      (by positivity) hg_int (ae_of_all _ fun y ↦ (hg_pos y).le) x hnear
    have h3_id : (3 : ℝ) ^ ((N : ℝ) - α) * (3 : ℝ) ^ (α - (N : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num), sub_add_sub_cancel, sub_self, Real.rpow_zero]
    have hr_pow_3 : r ^ (α - (N : ℝ)) ≤ (3 : ℝ) ^ ((N : ℝ) - α) * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := by
      have h3_le := Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg x] : 0 < r₀ + ‖x‖)
        (by dsimp [r]; linarith : r₀ + ‖x‖ ≤ 3 * r) (by linarith : α - (N : ℝ) ≤ 0)
      calc r ^ (α - (N : ℝ)) = (3 : ℝ) ^ ((N : ℝ) - α) * ((3 * r) ^ (α - (N : ℝ))) := by
            rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc, h3_id, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3_le (by positivity)
    have hterm1 : r ^ (τ₀ * p) * ((N : ℝ) * V₁ * (r ^ α / α)) ≤ ((N : ℝ) * V₁ / α) *
        r₀ ^ (τ₀ * p + (N : ℝ)) * (3 : ℝ) ^ ((N : ℝ) - α) * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := by
      have hNVα : 0 ≤ (N : ℝ) * V₁ / α := div_nonneg (mul_nonneg (by linarith) hV₁_pos.le) hα₀.le
      have heq : r ^ (τ₀ * p) * ((N : ℝ) * V₁ * (r ^ α / α)) =
          ((N : ℝ) * V₁ / α) * (r ^ (τ₀ * p + (N : ℝ)) * r ^ (α - (N : ℝ))) := by
        rw [show r ^ (τ₀ * p + (N : ℝ)) * r ^ (α - (N : ℝ)) = r ^ (τ₀ * p) * r ^ α by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring]; ring
      have h_mul : r ^ (τ₀ * p + (N : ℝ)) * r ^ (α - (N : ℝ)) ≤
          r₀ ^ (τ₀ * p + (N : ℝ)) * ((3 : ℝ) ^ ((N : ℝ) - α) * (r₀ + ‖x‖) ^ (α - (N : ℝ))) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₀ (by dsimp [r]; linarith)
          (by linarith [hτ₀p])) hr_pow_3 (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hr₀.le _)
      rw [heq]; exact (mul_le_mul_of_nonneg_left h_mul hNVα).trans_eq (by ring)
    have hterm2 : r ^ (α - (N : ℝ)) * M₁ ≤
        ((1 / 3 : ℝ) ^ (α - (N : ℝ)) * M₁) * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := by
      have hr_pow : r ^ (α - (N : ℝ)) ≤
          (1 / 3 : ℝ) ^ (α - (N : ℝ)) * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith [norm_nonneg x])]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [r]; linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hr_pow hM₁_nn]
    refine ⟨hint_x, ?_⟩
    calc rieszPotentialReal α g x
        ≤ r ^ (τ₀ * p) * ((N : ℝ) * V₁ * (r ^ α / α)) + r ^ (α - (N : ℝ)) * M₁ := by
          simpa [M₁, V₁] using hpot_x
      _ ≤ C_case2 * (r₀ + ‖x‖) ^ (α - (N : ℝ)) := by dsimp [C_case2]; linarith
      _ ≤ (max C_case1 C_case2 + 1) * (r₀ + ‖x‖) ^ (α - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith))
            (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)

private lemma auxPhi_le_two_rpow_of_le_two {N : ℕ} (hN : 3 ≤ N) {τ r : ℝ}
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0) (hr0 : 0 < r) (hr2 : r ≤ 2) :
    auxPhi N τ r ≤ (1 + 2 ^ ((N : ℝ) - 2)) * r ^ (2 - (N : ℝ)) := by
  obtain ⟨_, hN3, _, _, _⟩ := dim_props hN; rw [auxPhi_def]
  have hexp : Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity))
  have hτ_le : r ^ τ ≤ 2 ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) := by
    by_cases hr1 : r ≤ 1
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hτ_low.le
      have h2 : (1 : ℝ) ≤ 2 ^ ((N : ℝ) - 2) := Real.one_le_rpow one_le_two (by linarith)
      nlinarith [Real.rpow_nonneg hr0.le (2 - (N : ℝ))]
    · push Not at hr1; have h1 : r ^ τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1.le hτ_neg.le
      have h2 := Real.rpow_le_rpow_of_nonpos hr0 hr2 (by linarith : 2 - (N : ℝ) ≤ 0)
      have h3 : (2 : ℝ) ^ ((N : ℝ) - 2) * (2 : ℝ) ^ (2 - (N : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos, show ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 by ring, Real.rpow_zero]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) - 2))]
  calc (r ^ (2 - (N : ℝ)) + r ^ τ) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))
      ≤ (r ^ (2 - (N : ℝ)) + r ^ τ) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (1 + 2 ^ ((N : ℝ) - 2)) * r ^ (2 - (N : ℝ)) := by linarith

private lemma auxPhi_rpow_le_rpow_of_ge {N : ℕ} (hN : 3 ≤ N) {τ p δ : ℝ}
    (_hτ_neg : τ < 0) (hp : 0 < p) (hδ : 0 < δ) (m : ℝ) :
    ∃ C > 0, ∀ r : ℝ, δ ≤ r → auxPhi N τ r ^ p ≤ C * r ^ m := by
  obtain ⟨_, _, _, _, _⟩ := dim_props hN; let d : ℝ := min 1 δ; have hd_pos : 0 < d := by positivity
  let F : ℝ → ℝ := fun r ↦ auxPhi N τ r ^ p * r ^ (-m)
  have ht1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (p * (2 - (N : ℝ)) + (-m)) (p / (2 * (N : ℝ))) (by positivity)
  have ht2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (p * τ + (-m)) (p / (2 * (N : ℝ))) (by positivity)
  have ht_sum : Tendsto (fun r : ℝ ↦ 2 ^ p *
      (r ^ (p * (2 - (N : ℝ)) + (-m)) * Real.exp (-(p / (2 * (N : ℝ))) * r) +
       r ^ (p * τ + (-m)) * Real.exp (-(p / (2 * (N : ℝ))) * r))) atTop (𝓝 0) := by
    simpa using (ht1.add ht2).const_mul (2 ^ p)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (ht_sum.eventually (ge_mem_nhds zero_lt_one))
  let R₂ : ℝ := max (max R₁ 1) d
  have hF_cont : ContinuousOn F (Icc d R₂) := by
    have hp_cont : ∀ s : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ s) (Ioi 0) :=
      fun s ↦ continuousOn_id.rpow_const fun _ hr ↦ Or.inl (mem_Ioi.mp hr).ne'
    have hphi_cont : ContinuousOn (auxPhi N τ) (Ioi 0) := by
      rw [show auxPhi N τ = fun r ↦ (r ^ (2 - (N : ℝ)) + r ^ τ) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))
        from funext (auxPhi_def N τ)]
      exact ((hp_cont _).add (hp_cont _)).mul
        (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).continuousOn
    exact ((hphi_cont.mono (fun r (hr : r ∈ Icc d R₂) ↦ lt_of_lt_of_le hd_pos hr.1)).rpow_const
      fun r (hr : r ∈ Icc d R₂) ↦ Or.inl (auxPhi_pos N τ (lt_of_lt_of_le hd_pos hr.1)).ne').mul
      ((hp_cont (-m)).mono (fun r (hr : r ∈ Icc d R₂) ↦ lt_of_lt_of_le hd_pos hr.1))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  refine ⟨max (max M₁ 1) 0 + 1, by positivity, fun r hr ↦ ?_⟩
  have hrd : d ≤ r := (min_le_right 1 δ).trans hr; have hrpos : 0 < r := lt_of_lt_of_le hd_pos hrd
  have hF_le : F r ≤ max (max M₁ 1) 0 + 1 := by
    by_cases hle : r ≤ R₂
    · exact ((le_abs_self _).trans (hM₁ r ⟨hrd, hle⟩)).trans
        ((le_max_left M₁ 1).trans ((le_max_left _ 0).trans (by linarith)))
    · push Not at hle
      have hrR₁ : R₁ ≤ r := (le_max_left R₁ 1).trans ((le_max_left _ d).trans hle.le)
      have hr1 : 1 ≤ r := (le_max_right R₁ 1).trans ((le_max_left _ d).trans hle.le)
      have hsum := rpow_add_le_two_rpow_mul (Real.rpow_nonneg hrpos.le (2 - (N : ℝ)))
        (Real.rpow_nonneg hrpos.le τ) hp
      rw [← Real.rpow_mul hrpos.le, ← Real.rpow_mul hrpos.le, mul_comm (2 - (N : ℝ)) p,
        mul_comm τ p] at hsum
      have hexp : Real.exp (-r ^ 2 / (2 * (N : ℝ)) * p) ≤ Real.exp (-(p / (2 * (N : ℝ))) * r) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv := div_le_div_of_nonneg_right (by nlinarith : r ≤ r ^ 2)
          (by positivity : 0 ≤ 2 * (N : ℝ))
        linarith [mul_le_mul_of_nonneg_left hdiv hp.le,
          show -(p / (2 * (N : ℝ))) * r = -(p * (r / (2 * (N : ℝ)))) by ring,
          show -r ^ 2 / (2 * (N : ℝ)) * p = -(p * (r ^ 2 / (2 * (N : ℝ)))) by ring]
      have hphi_le : auxPhi N τ r ^ p ≤ 2 ^ p *
          (r ^ (p * (2 - (N : ℝ))) + r ^ (p * τ)) * Real.exp (-(p / (2 * (N : ℝ))) * r) := by
        rw [auxPhi_def, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        exact mul_le_mul hsum hexp (Real.exp_pos _).le (by positivity)
      have hFr : F r ≤ 2 ^ p *
          (r ^ (p * (2 - (N : ℝ)) + (-m)) * Real.exp (-(p / (2 * (N : ℝ))) * r) +
           r ^ (p * τ + (-m)) * Real.exp (-(p / (2 * (N : ℝ))) * r)) := by
        calc F r ≤ (2 ^ p * (r ^ (p * (2 - (N : ℝ))) + r ^ (p * τ)) *
                Real.exp (-(p / (2 * (N : ℝ))) * r)) * r ^ (-m) :=
              mul_le_mul_of_nonneg_right hphi_le (Real.rpow_nonneg hrpos.le _)
          _ = 2 ^ p * ((r ^ (p * (2 - (N : ℝ))) * r ^ (-m)) * Real.exp (-(p / (2 * (N : ℝ))) * r) +
              (r ^ (p * τ) * r ^ (-m)) * Real.exp (-(p / (2 * (N : ℝ))) * r)) := by ring
          _ = _ := by rw [← Real.rpow_add hrpos, ← Real.rpow_add hrpos]
      exact (hFr.trans (hR₁ r hrR₁)).trans
        ((le_max_right M₁ 1).trans ((le_max_left _ 0).trans (by linarith)))
  calc auxPhi N τ r ^ p = F r * r ^ m := by
        dsimp [F]; rw [mul_assoc, ← Real.rpow_add hrpos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (max (max M₁ 1) 0 + 1) * r ^ m :=
      mul_le_mul_of_nonneg_right hF_le (Real.rpow_nonneg hrpos.le _)

private lemma subcritical_p_exp {N : ℕ} (hN : 3 ≤ N)
    {p : ℝ} (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) : -(N : ℝ) < (2 - (N : ℝ)) * p := by
  obtain ⟨_, hN3, _, _, _⟩ := dim_props hN; have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  linarith [(mul_lt_mul_of_pos_left hp_crit hN2).trans_eq (mul_div_cancel₀ _ hN2.ne')]

private lemma integrable_auxPhi_rpow {N : ℕ} (hN : 3 ≤ N) {p τ : ℝ}
    (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ ^ p) volume := by
  obtain ⟨hNpos, _, _, hfin, _⟩ := dim_props hN
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ ^ p) volume := by
    rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ ^ p) = fun y ↦
        ((‖y‖ ^ (2 - (N : ℝ)) + ‖y‖ ^ τ) * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) ^ p from
      funext fun y ↦ congrArg (· ^ p) (auxPhi_def N τ ‖y‖)]
    exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦
      ((‖y‖ ^ (2 - (N : ℝ)) + ‖y‖ ^ τ) * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) ^ p)
      |>.aestronglyMeasurable
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ ^ p)
      (ball 0 2) volume := by
    refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := (2 - (N : ℝ)) * p)
      (by rw [hfin]; exact subcritical_p_exp hN hp_crit) (R := 2)).const_mul
      ((1 + 2 ^ ((N : ℝ) - 2)) ^ p)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_ne_zero hNpos)] with y hy hy0
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy2 : ‖y‖ ≤ 2 := by simpa [mem_ball_iff_norm] using (mem_ball_iff_norm.mp hy).le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (auxPhi_nonneg N τ hypos.le) p)]
    calc auxPhi N τ ‖y‖ ^ p ≤ ((1 + 2 ^ ((N : ℝ) - 2)) * ‖y‖ ^ (2 - (N : ℝ))) ^ p :=
          Real.rpow_le_rpow (auxPhi_nonneg N τ hypos.le)
            (auxPhi_le_two_rpow_of_le_two hN hτ_low hτ_neg hypos hy2) hp₀.le
      _ = (1 + 2 ^ ((N : ℝ) - 2)) ^ p * ‖y‖ ^ ((2 - (N : ℝ)) * p) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hypos.le _), ← Real.rpow_mul hypos.le]
  obtain ⟨C_far, _, hfar⟩ := auxPhi_rpow_le_rpow_of_ge hN hτ_neg hp₀ zero_lt_two (-(N : ℝ) - 1)
  have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ ^ p)
      (ball 0 2)ᶜ volume := by
    have hsub : (ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ ⊆ (closedBall 0 1)ᶜ := fun y hy ↦ by
      simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hy ⊢
      linarith
    refine (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (s := -(N : ℝ) - 1)
      (R := 1) zero_lt_one |>.mpr (by rw [hfin]; linarith)).mono_set hsub).const_mul C_far).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p)]
    exact hfar ‖y‖ (by simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy)
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 2)]
  exact h1.union h2

private lemma rieszPotentialReal_auxPhi_rpow_ge_one {N : ℕ} (hN : 3 ≤ N)
    {α p τ : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0) :
    ∃ c₇ > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      IsRieszIntegrableAt α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ∧
      rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ≤ c₇ * ‖x‖ ^ (α - (N : ℝ)) := by
  obtain ⟨_, hN3, _, _, _⟩ := dim_props hN
  have hint := integrable_auxPhi_rpow hN hp₀ hp_crit hτ_low hτ_neg
  let M_phi : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), auxPhi N τ ‖y‖ ^ p
  have hM_nn : 0 ≤ M_phi :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p
  obtain ⟨C_dec, hC_dec, hdec⟩ :=
    auxPhi_rpow_le_rpow_of_ge hN hτ_neg hp₀ (by norm_num : (0 : ℝ) < 1 / 2) (-(N : ℝ))
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
  let C_total : ℝ := C_dec * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ((N : ℝ) * V₁ / α) +
    (1 / 2 : ℝ) ^ (α - (N : ℝ)) * M_phi + 1
  refine ⟨C_total, by positivity, fun x hx1 ↦ ?_⟩
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  set r : ℝ := ‖x‖ / 2; have hr_ge : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by positivity
  have hnear : ∀ᵐ y ∂volume.restrict (ball x r), auxPhi N τ ‖y‖ ^ p ≤ C_dec * r ^ (-(N : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hxy : ‖x - y‖ < r := by rw [norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hy
    have hy_ge : r ≤ ‖y‖ := by
      have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; dsimp [r] at *; linarith
    exact (hdec ‖y‖ (hr_ge.trans hy_ge)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr_pos hy_ge (by linarith)) hC_dec.le)
  obtain ⟨hint_x, hpot_x⟩ := rieszPotentialReal_le_of_ball_split hα₀ hαN hr_pos
    (mul_nonneg hC_dec.le (Real.rpow_nonneg hr_pos.le _))
    hint (ae_of_all _ fun y ↦ Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p) x hnear
  have hterm1 : (C_dec * r ^ (-(N : ℝ))) * ((N : ℝ) * V₁ * (r ^ α / α)) =
      (C_dec * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ((N : ℝ) * V₁ / α)) * ‖x‖ ^ (α - (N : ℝ)) := by
    rw [show C_dec * r ^ (-(N : ℝ)) * ((N : ℝ) * V₁ * (r ^ α / α)) =
        C_dec * ((N : ℝ) * V₁ / α) * (r ^ (-(N : ℝ)) * r ^ α) by ring,
      ← Real.rpow_add hr_pos, show -(N : ℝ) + α = α - (N : ℝ) by ring, show r = (1 / 2 : ℝ) *
        ‖x‖ by dsimp [r]; ring, Real.mul_rpow (by norm_num) hxpos.le]; ring
  have hterm2 : r ^ (α - (N : ℝ)) * M_phi =
      ((1 / 2 : ℝ) ^ (α - (N : ℝ)) * M_phi) * ‖x‖ ^ (α - (N : ℝ)) := by
    rw [show r = (1 / 2 : ℝ) * ‖x‖ by dsimp [r]; ring, Real.mul_rpow (by norm_num) hxpos.le]; ring
  refine ⟨hint_x, ?_⟩
  have hnonneg : 0 ≤ ‖x‖ ^ (α - (N : ℝ)) := Real.rpow_nonneg hxpos.le _
  calc rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x
      ≤ (C_dec * r ^ (-(N : ℝ))) * ((N : ℝ) * V₁ * (r ^ α / α)) +
          r ^ (α - (N : ℝ)) * M_phi := by simpa [M_phi, V₁] using hpot_x
    _ ≤ C_total * ‖x‖ ^ (α - (N : ℝ)) := by rw [hterm1, hterm2]; dsimp [C_total]; nlinarith

private lemma rieszPotentialReal_auxPhi_rpow_lt_one {N : ℕ} (hN : 3 ≤ N)
    {α p τ ε : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0) (hε₀ : 0 < ε) (_hεα : ε < α) :
    ∃ c₁₂ > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ < 1 →
      IsRieszIntegrableAt α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ∧
      rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ≤
        c₁₂ * (1 + ‖x‖ ^ (α + (2 - (N : ℝ)) * p - ε)) := by
  obtain ⟨hNpos, _, _, hfin, _⟩ := dim_props hN
  have hint := integrable_auxPhi_rpow hN hp₀ hp_crit hτ_low hτ_neg
  let M_phi : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), auxPhi N τ ‖y‖ ^ p
  have hM_nn : 0 ≤ M_phi :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p
  let s : ℝ := (2 - (N : ℝ)) * p; have hs_gt : -(N : ℝ) < s := subcritical_p_exp hN hp_crit
  have hs_neg : s < 0 := mul_neg_of_neg_of_pos (by linarith) hp₀
  let C_p : ℝ := (1 + 2 ^ ((N : ℝ) - 2)) ^ p; have hCp_pos : 0 < C_p := by positivity
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
  let C_mid : ℝ := C_p * (1 / 2 : ℝ) ^ (α - (N : ℝ))
  let K₃ : ℝ := (N : ℝ) * V₁ * max (1 / ε) (1 / |α + s|) *
    max ((2 : ℝ) ^ (α + s - ε + ε)) ((2 : ℝ) ^ (α + s))
  let C₁ : ℝ := C_p * ((N : ℝ) * V₁ / α) * (1 / 2 : ℝ) ^ (α + s)
  let C₂ : ℝ := C_p * ((N : ℝ) * V₁ / ((N : ℝ) + s)) * (1 / 2 : ℝ) ^ (α - (N : ℝ)) *
    (2 : ℝ) ^ ((N : ℝ) + s)
  let C₃ : ℝ := C_mid * K₃
  have hC1 : 0 ≤ C₁ := by positivity
  have hC3 : 0 ≤ C₃ := by positivity
  have hNs : 0 < (N : ℝ) + s := by linarith
  have hC2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂ + C₃ + M_phi + 1, by linarith [hM_nn], fun x hx0 hx1 ↦ ?_⟩
  set r : ℝ := ‖x‖; have hr_pos : 0 < r := norm_pos_iff.mpr hx0
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖x - y‖ ^ (α - (N : ℝ)) * auxPhi N τ ‖y‖ ^ p
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).aestronglyMeasurable.mul
      hint.aestronglyMeasurable
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := ball x (r / 2)
  let S₂ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (2 * r) \ ball x (r / 2)
  let S₃ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (2 * r)
  let S₄ : Set (EuclideanSpace ℝ (Fin N)) := (ball 0 2)ᶜ
  have hsub12 : S₁ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy; rw [mem_ball_zero_iff]
    have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this; dsimp [r] at *; linarith
  have hsub23 : ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r) ⊆
      ball (0 : EuclideanSpace ℝ (Fin N)) 2 := ball_subset_ball (by dsimp [r]; linarith)
  have huniv : ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ = univ := by
    rw [Set.union_sdiff_cancel hsub12, Set.union_sdiff_cancel hsub23, Set.union_compl_self]
  have hphi_ball2 : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → ‖y‖ ≤ 2 →
      auxPhi N τ ‖y‖ ^ p ≤ C_p * ‖y‖ ^ s := fun y hy0 hy2 ↦ by
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    exact (Real.rpow_le_rpow (auxPhi_nonneg N τ hypos.le)
      (auxPhi_le_two_rpow_of_le_two hN hτ_low hτ_neg hypos hy2) hp₀.le).trans_eq (by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hypos.le _), ← Real.rpow_mul hypos.le])
  have hpt1 : ∀ᵐ y ∂volume.restrict S₁, f y ≤ (C_p * (r / 2) ^ s) * ‖x - y‖ ^ (α - (N : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_ne_zero hNpos)] with y hy hy0
    have hxy : ‖x - y‖ < r / 2 := by rw [norm_sub_rev]; simpa [S₁, mem_ball, dist_eq_norm] using hy
    have hy_ge : r / 2 ≤ ‖y‖ := by
      have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
    have hy_le : ‖y‖ ≤ 2 := by
      have hy2r : ‖y‖ < 2 * r := mem_ball_zero_iff.mp (hsub12 hy); dsimp [r] at *; linarith
    dsimp [f]; rw [mul_comm (C_p * _)]
    exact mul_le_mul_of_nonneg_left ((hphi_ball2 y hy0 hy_le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge hs_neg.le) hCp_pos.le))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hpt2 : ∀ᵐ y ∂volume.restrict S₂, f y ≤ ((r / 2) ^ (α - (N : ℝ)) * C_p) * ‖y‖ ^ s := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
      ae_restrict_of_ae (ae_ne_zero hNpos)] with y hy hy0
    have hxy_ge : r / 2 ≤ ‖x - y‖ := by
      have h := hy.2; rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at h; exact h
    have hy_le : ‖y‖ ≤ 2 := by
      have hy2r : ‖y‖ < 2 * r := mem_ball_zero_iff.mp hy.1; dsimp [r] at *; linarith
    dsimp [f]; rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
      (hphi_ball2 y hy0 hy_le)
      (Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p) (by positivity)
  have hpt3 : ∀ᵐ y ∂volume.restrict S₃, f y ≤ C_mid * ‖y‖ ^ (α - (N : ℝ) + s) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    have hy_ge : 2 * r ≤ ‖y‖ := by have h := hy.2; rw [mem_ball_zero_iff, not_lt] at h; exact h
    have hy_le : ‖y‖ ≤ 2 := (mem_ball_zero_iff.mp hy.1).le; have hypos : 0 < ‖y‖ := by linarith
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp hypos.ne'
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at this; linarith
    calc f y ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) * (C_p * ‖y‖ ^ s) := mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
          (hphi_ball2 y hy0 hy_le) (Real.rpow_nonneg (auxPhi_nonneg N τ hypos.le) p) (by positivity)
      _ = C_mid * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ s) := by
          rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hypos.le, ← one_div]
          dsimp [C_mid]; ring
      _ = C_mid * ‖y‖ ^ (α - (N : ℝ) + s) := by rw [← Real.rpow_add hypos]
  have hpt4 : ∀ᵐ y ∂volume.restrict S₄, f y ≤ auxPhi N τ ‖y‖ ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy_ge : 2 ≤ ‖y‖ := by simpa [S₄, mem_compl_iff, mem_ball_zero_iff, not_lt] using hy
    have hxy_ge : 1 ≤ ‖x - y‖ := by
      have := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at this
      dsimp [r] at *; linarith
    have hkle : ‖x - y‖ ^ (α - (N : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hxy_ge (by linarith)
    dsimp [f]; nlinarith [Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p]
  have hnn_int : ∀ y, 0 ≤ f y := fun y ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p)
  have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
    (by rw [hfin]; linarith) x (R := r / 2)
  have hint_b := TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := s)
    (by rw [hfin]; exact hs_gt) (R := 2 * r)
  have hint_e : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (α - (N : ℝ) + s)) S₃
      volume := by
    refine Measure.integrableOn_of_bounded
      (M := max ((2 * r) ^ (α - (N : ℝ) + s)) ((2 : ℝ) ^ (α - (N : ℝ) + s)))
      (measure_mono Set.sdiff_subset |>.trans_lt measure_ball_lt_top).ne
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    have hy_ge : 2 * r ≤ ‖y‖ := by have h := hy.2; rw [mem_ball_zero_iff, not_lt] at h; exact h
    have hy_lt : ‖y‖ < 2 := mem_ball_zero_iff.mp hy.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases le_or_gt 0 (α - (N : ℝ) + s) with he | he
    · exact (Real.rpow_le_rpow (norm_nonneg _) hy_lt.le he).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge he.le).trans (le_max_left _ _)
  have hnorm_nn : ∀ y, ‖f y‖ = f y := fun y ↦ Real.norm_of_nonneg (hnn_int y)
  have hint_S₁ : IntegrableOn f S₁ volume :=
    (hint_k.const_mul _).mono' hf_meas.restrict (hpt1.mono fun y hy ↦ by rwa [hnorm_nn])
  have hint_S₂ : IntegrableOn f S₂ volume := ((hint_b.mono_set Set.sdiff_subset).const_mul _).mono'
    hf_meas.restrict (hpt2.mono fun y hy ↦ by rwa [hnorm_nn])
  have hint_S₃ : IntegrableOn f S₃ volume :=
    (hint_e.const_mul C_mid).mono' hf_meas.restrict (hpt3.mono fun y hy ↦ by rwa [hnorm_nn])
  have hint_S₄ : IntegrableOn f S₄ volume := (hint.integrableOn.mono_set (Set.subset_univ _)).mono'
    hf_meas.restrict (hpt4.mono fun y hy ↦ by rwa [hnorm_nn])
  refine ⟨?_, ?_⟩
  · rw [isRieszIntegrableAt_iff, ← integrableOn_univ, ← huniv]
    exact ((hint_S₁.union hint_S₂).union hint_S₃).union hint_S₄
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Set.union_sdiff_cancel hsub12]; exact disjoint_sdiff_self_right
  have hdisj1234 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ := by
    rw [Set.union_sdiff_cancel hsub12, Set.union_sdiff_cancel hsub23]; exact disjoint_compl_right
  rw [rieszPotentialReal_def, ← setIntegral_univ, ← huniv,
    setIntegral_union hdisj1234 measurableSet_ball.compl
      ((hint_S₁.union hint_S₂).union hint_S₃) hint_S₄,
    setIntegral_union hdisj123 (measurableSet_ball.diff measurableSet_ball)
      (hint_S₁.union hint_S₂) hint_S₃,
    setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball) hint_S₁ hint_S₂]
  have hI1 : ∫ y in S₁, f y ≤ C₁ * r ^ (α + s) := by
    calc ∫ y in S₁, f y ≤ (C_p * (r / 2) ^ s) *
          ∫ y in ball x (r / 2), ‖x - y‖ ^ (α - (N : ℝ)) := by
          rw [← integral_const_mul]
          exact setIntegral_mono_ae_restrict hint_S₁ (hint_k.const_mul _) hpt1
      _ = C₁ * r ^ (α + s) := by
          rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
            (by rw [hfin]; linarith) (by positivity) x, hfin,
            show (N : ℝ) + (α - (N : ℝ)) = α by ring, div_eq_mul_inv, mul_comm r (2⁻¹),
            Real.mul_rpow (by norm_num) hr_pos.le, Real.mul_rpow (by norm_num) hr_pos.le, ← one_div]
          have h12 : (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ α = (1 / 2 : ℝ) ^ (α + s) := by
            rw [← Real.rpow_add (by norm_num), add_comm]
          have hrs : r ^ s * r ^ α = r ^ (α + s) := by rw [← Real.rpow_add hr_pos, add_comm]
          dsimp [C₁, V₁]; rw [← h12, ← hrs]; ring
  have hI2 : ∫ y in S₂, f y ≤ C₂ * r ^ (α + s) := by
    calc ∫ y in S₂, f y ≤ ((r / 2) ^ (α - (N : ℝ)) * C_p) *
          ∫ y : EuclideanSpace ℝ (Fin N) in ball 0 (2 * r), ‖y‖ ^ s :=
          ((setIntegral_mono_ae_restrict hint_S₂ ((hint_b.mono_set Set.sdiff_subset).const_mul _)
            hpt2).trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_b (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              Set.sdiff_subset.eventuallySubset) (by positivity))
      _ = C₂ * r ^ (α + s) := by
          rw [TauCeti.integral_norm_rpow_ball (mu := volume) (s := s) (by rw [hfin]; exact hs_gt)
            (by positivity), hfin, div_eq_mul_inv, mul_comm r (2⁻¹), Real.mul_rpow (by norm_num)
            hr_pos.le, Real.mul_rpow zero_le_two hr_pos.le, ← one_div]
          have hr_pow : r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) + s) = r ^ (α + s) := by
            rw [← Real.rpow_add hr_pos]; congr 1; ring
          dsimp [C₂]; rw [show ((1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) * C_p) *
              ((N : ℝ) * V₁ * ((2 : ℝ) ^ ((N : ℝ) + s) * r ^ ((N : ℝ) + s) / ((N : ℝ) + s))) =
            (C_p * ((N : ℝ) * V₁ / ((N : ℝ) + s)) * (1 / 2 : ℝ) ^ (α - (N : ℝ)) *
              (2 : ℝ) ^ ((N : ℝ) + s)) * (r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) + s)) by ring, hr_pow]
  have hI3 : ∫ y in S₃, f y ≤ C₃ * (1 + r ^ (α + s - ε)) := by
    have hstep : ∫ y in S₃, ‖y‖ ^ (α - (N : ℝ) + s) ≤ K₃ * (1 + r ^ (α + s - ε)) := by
      by_cases hgt : -(N : ℝ) < α - (N : ℝ) + s
      · have hint_b0 := TauCeti.integrableOn_norm_rpow_ball (mu := volume)
          (s := α - (N : ℝ) + s) (by rw [hfin]; exact hgt) (R := 2)
        have hpos : 0 < α + s := by linarith
        calc ∫ y in S₃, ‖y‖ ^ (α - (N : ℝ) + s)
            ≤ ∫ y : EuclideanSpace ℝ (Fin N) in ball 0 2, ‖y‖ ^ (α - (N : ℝ) + s) :=
              setIntegral_mono_set hint_b0 (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                Set.sdiff_subset.eventuallySubset
          _ = (N : ℝ) * V₁ * (1 / (α + s)) * (2 : ℝ) ^ (α + s) := by
              rw [TauCeti.integral_norm_rpow_ball (mu := volume) (s := α - (N : ℝ) + s)
                (by rw [hfin]; exact hgt) zero_le_two, hfin,
                show (N : ℝ) + (α - (N : ℝ) + s) = α + s by ring]; ring
          _ ≤ K₃ * (1 + r ^ (α + s - ε)) := by
              have h1 : 1 / (α + s) ≤ max (1 / ε) (1 / |α + s|) := by
                rw [abs_of_pos hpos]; exact le_max_right _ _
              have h2 := le_max_right ((2 : ℝ) ^ (α + s - ε + ε)) ((2 : ℝ) ^ (α + s))
              have h3 : (1 : ℝ) ≤ 1 + r ^ (α + s - ε) :=
                le_add_of_nonneg_right (Real.rpow_nonneg hr_pos.le _)
              dsimp [K₃]; calc (N : ℝ) * V₁ * (1 / (α + s)) * (2 : ℝ) ^ (α + s)
                  = ((N : ℝ) * V₁ * (1 / (α + s)) * (2 : ℝ) ^ (α + s)) * 1 := by ring
                _ ≤ _ := by gcongr
      · push Not at hgt
        have hint_b0 := TauCeti.integrableOn_norm_rpow_ball (mu := volume)
          (s := -(N : ℝ) + ε) (by rw [hfin]; linarith) (R := 2)
        have hmono : ∫ y in S₃, ‖y‖ ^ (α - (N : ℝ) + s) ≤
            ∫ y in S₃, (2 * r) ^ (α + s - ε) * ‖y‖ ^ (-(N : ℝ) + ε) := by
          refine setIntegral_mono_ae_restrict hint_e
            ((hint_b0.mono_set Set.sdiff_subset).const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
          have hy_ge : 2 * r ≤ ‖y‖ := by
            have h := hy.2; rw [mem_ball_zero_iff, not_lt] at h; exact h
          have hypos : 0 < ‖y‖ := by linarith
          rw [show ‖y‖ ^ (α - (N : ℝ) + s) = ‖y‖ ^ (α + s - ε) * ‖y‖ ^ (-(N : ℝ) + ε) by
            rw [← Real.rpow_add hypos]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge
            (by linarith : α + s - ε ≤ 0)) (Real.rpow_nonneg hypos.le _)
        calc ∫ y in S₃, ‖y‖ ^ (α - (N : ℝ) + s)
            ≤ (2 * r) ^ (α + s - ε) *
                ∫ y : EuclideanSpace ℝ (Fin N) in ball 0 2, ‖y‖ ^ (-(N : ℝ) + ε) :=
              (hmono.trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hint_b0
                  (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  Set.sdiff_subset.eventuallySubset) (by positivity))
          _ = (N : ℝ) * V₁ * (1 / ε) * (2 : ℝ) ^ (α + s - ε + ε) * r ^ (α + s - ε) := by
              rw [TauCeti.integral_norm_rpow_ball (mu := volume) (s := -(N : ℝ) + ε)
                (by rw [hfin]; linarith) zero_le_two, hfin, Real.mul_rpow zero_le_two hr_pos.le,
                show (N : ℝ) + (-(N : ℝ) + ε) = ε by ring, Real.rpow_add two_pos]; ring
          _ ≤ K₃ * (1 + r ^ (α + s - ε)) := by
              have h1 := le_max_left (1 / ε) (1 / |α + s|)
              have h2 := le_max_left ((2 : ℝ) ^ (α + s - ε + ε)) ((2 : ℝ) ^ (α + s))
              have h3 : r ^ (α + s - ε) ≤ 1 + r ^ (α + s - ε) := by linarith
              dsimp [K₃]; gcongr
    exact ((setIntegral_mono_ae_restrict hint_S₃ (hint_e.const_mul C_mid) hpt3).trans_eq
      (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq
      (by dsimp [C₃]; ring))
  have hI4 : ∫ y in S₄, f y ≤ M_phi := (setIntegral_mono_ae_restrict hint_S₄
    (hint.integrableOn.mono_set (Set.subset_univ _)) hpt4).trans (setIntegral_le_integral hint
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p))
  have hr_as_le : r ^ (α + s) ≤ 1 + r ^ (α + s - ε) := by
    linarith [Real.rpow_nonneg hr_pos.le (α + s - ε),
      Real.rpow_le_rpow_of_exponent_ge hr_pos hx1.le (by linarith : α + s - ε ≤ α + s)]
  have h1_le : (1 : ℝ) ≤ 1 + r ^ (α + s - ε) := by linarith [Real.rpow_nonneg hr_pos.le (α + s - ε)]
  dsimp [s] at hI1 hI2 hI3 hr_as_le h1_le
  have hsum : (((∫ y in S₁, f y) + ∫ y in S₂, f y) + ∫ y in S₃, f y) + ∫ y in S₄, f y ≤
      (C₁ + C₂ + C₃ + M_phi) * (1 + r ^ (α + (2 - (N : ℝ)) * p - ε)) := by
    linarith [hI1.trans (mul_le_mul_of_nonneg_left hr_as_le hC1),
      hI2.trans (mul_le_mul_of_nonneg_left hr_as_le hC2),
      (hI4.trans_eq (mul_one M_phi).symm).trans (mul_le_mul_of_nonneg_left h1_le hM_nn)]
  exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma tauZero_regime_exps {N : ℕ} (hN : 3 ≤ N) {α p q : ℝ}
    (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hq₁ : q < 1) (hreg : IsStrictSubcriticalExistRegime N α p q) :
    tauZero N α q * p < -(N : ℝ) ∧ α - (N : ℝ) + tauZero N α q * q ≤ tauZero N α q := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_props hN; have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hτ₀_bound : ((N : ℝ) - α) / (1 - q) ≤ -tauZero N α q := by
    rw [tauZero_def, neg_neg]; exact le_max_left _ _
  have hqreg : 1 < (1 - α / (N : ℝ)) * p + q :=
    ((isStrictSubcriticalExistRegime_iff N α p q).mp hreg).1
  have h1 : ((N : ℝ) - α) / (N : ℝ) * p = (1 - α / (N : ℝ)) * p := by field_simp [hN0.ne']
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  refine ⟨?_, ?_⟩
  · have h2 : (N : ℝ) * (1 - q) < ((N : ℝ) - α) * p :=
      (mul_lt_mul_of_pos_left (by linarith : 1 - q < ((N : ℝ) - α) / (N : ℝ) * p) hN0).trans_eq
        (by field_simp [hN0.ne'])
    have h3 : (N : ℝ) < (((N : ℝ) - α) / (1 - q)) * p := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ h1q]; linarith
    linarith [mul_le_mul_of_nonneg_right hτ₀_bound hp₀.le]
  · have h2 : ((N : ℝ) - α) / (N : ℝ) * p < ((N : ℝ) - α) / ((N : ℝ) - 2) :=
      (mul_lt_mul_of_pos_left hp_crit (div_pos (by linarith) hN0)).trans_eq
        (by field_simp [hN0.ne', hN2.ne'])
    have h3 : (N : ℝ) - 2 ≤ ((N : ℝ) - α) / (1 - q) := by
      rw [le_div_iff₀ h1q]
      linarith [(lt_div_iff₀ hN2).mp (by linarith : 1 - q < ((N : ℝ) - α) / ((N : ℝ) - 2))]
    have hτ₀_eq : -tauZero N α q = ((N : ℝ) - α) / (1 - q) := by
      rw [tauZero_def, neg_neg, max_eq_left h3]
    have h4 : (-tauZero N α q) * (1 - q) = (N : ℝ) - α := by rw [hτ₀_eq, div_mul_cancel₀ _ h1q.ne']
    linarith [show (-tauZero N α q) * (1 - q) = -tauZero N α q + tauZero N α q * q by ring]

private lemma supersol_nonlinear_small {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ c_v c_phi0 ε : ℝ} (_hα₀ : 0 < α) (hαN : α < (N : ℝ)) (_hp₀ : 0 < p) (hq₀ : 0 < q)
    (hq₁ : q < 1) (ha₀ : 0 < a₀) (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0)
    (_hτ_exp : τ < 2 + α - ((N : ℝ) - 2) * (p + q))
    (hε_gap : ε ≤ 2 + α - ((N : ℝ) - 2) * (p + q) - τ) (hc_v : 0 < c_v) (hc_phi0 : 0 < c_phi0)
    (hpot_v : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      rieszPotentialReal α (fun y ↦ auxVarphi (2 * Real.sqrt (tauZero N α q *
        (tauZero N α q - 1))) (tauZero N α q) y ^ p) x ≤
        c_v * (2 * Real.sqrt (tauZero N α q * (tauZero N α q - 1)) + ‖x‖) ^ (α - (N : ℝ)))
    (hpot_phi0 : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ < 1 →
      rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ≤
        c_phi0 * (1 + ‖x‖ ^ (α + (2 - (N : ℝ)) * p - ε))) :
    ∃ C_small > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ < 1 →
      2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
        a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi (2 * Real.sqrt (tauZero N α q *
          (tauZero N α q - 1))) (tauZero N α q) y ^ p) x) *
          (auxPhi N τ ‖x‖ + a₀ * auxVarphi (2 * Real.sqrt (tauZero N α q *
            (tauZero N α q - 1))) (tauZero N α q) x) ^ q ≤
        C_small * ((2 / (N : ℝ)) * (auxPhi N τ ‖x‖ + a₀ * auxVarphi (2 * Real.sqrt (tauZero N α q *
          (tauZero N α q - 1))) (tauZero N α q) x) + ((-τ * ((N : ℝ) - 2 + τ)) / 2) *
          ‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) := by
  obtain ⟨_, hN3, hN0, _, _⟩ := dim_props hN
  obtain ⟨_, hτ₀_neg, _, hr₀_pos⟩ := tauZero_rad_props hN α q
  let τ₀ := tauZero N α q; let r₀ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  let cτ := -τ * ((N : ℝ) - 2 + τ)
  have hcτ_pos : 0 < cτ := mul_pos (neg_pos.mpr hτ_neg) (by linarith)
  let C_s1 := c_phi0 + a₀ ^ p * c_v * r₀ ^ (α - (N : ℝ)); let C_s2 := (2 + a₀ * r₀ ^ τ₀) ^ q
  let C_s_lin := 2 ^ p * ((N : ℝ) * C_s1 * C_s2 * Real.exp (1 / (2 * (N : ℝ))) / 2)
  let C_s_sing := 2 ^ p * (C_s1 * C_s2 * Real.exp (1 / (2 * (N : ℝ))) / (cτ / 2))
  refine ⟨C_s_lin + C_s_sing, by positivity, fun x hx hr1 ↦ ?_⟩
  set r : ℝ := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx
  let Wx := auxPhi N τ r + a₀ * auxVarphi r₀ τ₀ x
  have hWx_pos : 0 < Wx := add_pos (auxPhi_pos N τ hr0) (mul_pos ha₀ (auxVarphi_pos hr₀_pos τ₀ x))
  have hpot_sum : rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
      a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x ≤
      C_s1 * (1 + r ^ (α + (2 - (N : ℝ)) * p - ε)) := by
    have hpot2 : rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x ≤
        c_v * r₀ ^ (α - (N : ℝ)) :=
      (hpot_v x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr₀_pos (by linarith [norm_nonneg x]) (by linarith)) hc_v.le)
    have h1 : (1 : ℝ) ≤ 1 + r ^ (α + (2 - (N : ℝ)) * p - ε) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hr0.le _)
    have h2 : a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x ≤
        (a₀ ^ p * c_v * r₀ ^ (α - (N : ℝ))) * (1 + r ^ (α + (2 - (N : ℝ)) * p - ε)) :=
      (((mul_le_mul_of_nonneg_left hpot2 (by positivity)).trans_eq (by ring)).trans_eq
        (mul_one _).symm).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hpot1 := hpot_phi0 x hx hr1; dsimp [C_s1]; linarith
  have hW_le : Wx ≤ (2 + a₀ * r₀ ^ τ₀) * r ^ (2 - (N : ℝ)) := by
    have hphi_le : auxPhi N τ r ≤ 2 * r ^ (2 - (N : ℝ)) := by
      rw [auxPhi_def]
      have hexp : Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity))
      have hrτ := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hτ_low.le
      exact ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)).trans
        (by linarith)
    have hv_le : auxVarphi r₀ τ₀ x ≤ r₀ ^ τ₀ * r ^ (2 - (N : ℝ)) := by
      rw [auxVarphi_def]
      exact ((Real.rpow_le_rpow_of_nonpos hr₀_pos (by linarith : r₀ ≤ r₀ + r)
        hτ₀_neg.le).trans_eq (mul_one _).symm).trans (mul_le_mul_of_nonneg_left
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith)) (by positivity))
    dsimp [Wx]; linarith [add_le_add hphi_le (mul_le_mul_of_nonneg_left hv_le ha₀.le),
      show 2 * r ^ (2 - (N : ℝ)) + a₀ * (r₀ ^ τ₀ * r ^ (2 - (N : ℝ))) =
        (2 + a₀ * r₀ ^ τ₀) * r ^ (2 - (N : ℝ)) by ring]
  have hWq_le : Wx ^ q ≤ C_s2 * r ^ ((2 - (N : ℝ)) * q) := by
    dsimp [C_s2]; exact (Real.rpow_le_rpow hWx_pos.le hW_le hq₀.le).trans_eq (by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le])
  have hexp_gauss : (1 : ℝ) ≤
      Real.exp (1 / (2 * (N : ℝ))) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have hdiv := div_le_div_of_nonneg_right (pow_le_one₀ (n := 2) hr0.le hr1.le)
      (by positivity : 0 ≤ 2 * (N : ℝ))
    linarith [show -r ^ 2 / (2 * (N : ℝ)) = -(r ^ 2 / (2 * (N : ℝ))) by ring]
  have hr_q_le_W : r ^ ((2 - (N : ℝ)) * q) ≤ Real.exp (1 / (2 * (N : ℝ))) * Wx := by
    have hexp_q : 2 - (N : ℝ) ≤ (2 - (N : ℝ)) * q := by
      have := mul_le_of_le_one_right (by linarith [hN3] : 0 ≤ (N : ℝ) - 2) hq₁.le; linarith
    have h1 := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hexp_q
    have h2 : r ^ (2 - (N : ℝ)) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ auxPhi N τ r := by
      rw [auxPhi_def]; nlinarith [Real.rpow_nonneg hr0.le τ, Real.exp_pos (-r ^ 2 / (2 * (N : ℝ)))]
    have h3 : auxPhi N τ r ≤ Wx := by
      dsimp [Wx]; linarith [mul_nonneg ha₀.le (auxVarphi_nonneg hr₀_pos.le τ₀ x)]
    have h4 : r ^ (2 - (N : ℝ)) ≤ Real.exp (1 / (2 * (N : ℝ))) *
        (r ^ (2 - (N : ℝ)) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) := by
      linarith [mul_le_mul_of_nonneg_left hexp_gauss (Real.rpow_nonneg hr0.le (2 - (N : ℝ)))]
    exact h1.trans (h4.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le))
  have hexp2 : r ^ (α + (2 - (N : ℝ)) * p - ε + (2 - (N : ℝ)) * q) ≤ r ^ (τ - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
  have h_lin : 2 ^ p * (C_s1 * C_s2 * r ^ ((2 - (N : ℝ)) * q)) ≤ C_s_lin * ((2 / (N : ℝ)) * Wx) :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_q_le_W (by positivity))
      (by positivity)).trans_eq (by dsimp [C_s_lin]; field_simp [hN0.ne']))
  have h_sing : 2 ^ p * (C_s1 * C_s2 * r ^ (α + (2 - (N : ℝ)) * p - ε + (2 - (N : ℝ)) * q)) ≤
      C_s_sing * ((cτ / 2) * r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) := by
    have h_inner : r ^ (α + (2 - (N : ℝ)) * p - ε + (2 - (N : ℝ)) * q) ≤
        r ^ (τ - 2) * (Real.exp (1 / (2 * (N : ℝ))) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) :=
      hexp2.trans (by
        linarith [mul_le_mul_of_nonneg_left hexp_gauss (Real.rpow_nonneg hr0.le (τ - 2))])
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_inner (by positivity))
      (by positivity)).trans_eq (by dsimp [C_s_sing]; field_simp [hcτ_pos.ne']))
  have ht1 : 0 ≤ (2 / (N : ℝ)) * Wx := mul_nonneg (by positivity) hWx_pos.le
  have ht2 : 0 ≤ (cτ / 2) * r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ))) :=
    mul_nonneg (mul_nonneg (div_nonneg hcτ_pos.le zero_le_two) (Real.rpow_nonneg hr0.le _))
      (Real.exp_pos _).le
  calc 2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
        a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x) * Wx ^ q
      ≤ 2 ^ p * ((C_s1 * (1 + r ^ (α + (2 - (N : ℝ)) * p - ε))) *
          (C_s2 * r ^ ((2 - (N : ℝ)) * q))) := by
        rw [mul_assoc (2 ^ p)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpot_sum hWq_le
          (Real.rpow_nonneg hWx_pos.le q) (by positivity)) (by positivity)
    _ = 2 ^ p * (C_s1 * C_s2 * r ^ ((2 - (N : ℝ)) * q)) +
          2 ^ p * (C_s1 * C_s2 * r ^ (α + (2 - (N : ℝ)) * p - ε + (2 - (N : ℝ)) * q)) := by
        rw [Real.rpow_add hr0]; ring
    _ ≤ C_s_lin * ((2 / (N : ℝ)) * Wx) +
          C_s_sing * ((cτ / 2) * r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) :=
        add_le_add h_lin h_sing
    _ ≤ (C_s_lin + C_s_sing) * ((2 / (N : ℝ)) * Wx +
          (cτ / 2) * r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) := by
        have hcross := add_nonneg (mul_nonneg (by positivity : 0 ≤ C_s_lin) ht2)
          (mul_nonneg (by positivity : 0 ≤ C_s_sing) ht1)
        linarith [show (C_s_lin + C_s_sing) * ((2 / (N : ℝ)) * Wx +
            (cτ / 2) * r ^ (τ - 2) * Real.exp (-r ^ 2 / (2 * (N : ℝ)))) =
          C_s_lin * ((2 / (N : ℝ)) * Wx) + C_s_sing * ((cτ / 2) * r ^ (τ - 2) *
            Real.exp (-r ^ 2 / (2 * (N : ℝ)))) + (C_s_lin * ((cτ / 2) * r ^ (τ - 2) *
            Real.exp (-r ^ 2 / (2 * (N : ℝ)))) + C_s_sing * ((2 / (N : ℝ)) * Wx)) by ring]

private lemma supersol_nonlinear_large {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ c_v c_phi1 C_phi_far : ℝ} (hαN : α < (N : ℝ)) (_hp₀ : 0 < p) (hq₀ : 0 < q)
    (ha₀ : 0 < a₀) (hc_v : 0 < c_v) (hc_phi1 : 0 < c_phi1) (hC_phi_far : 0 < C_phi_far)
    (hτ₀q : α - (N : ℝ) + tauZero N α q * q ≤ tauZero N α q)
    (hpot_v : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      rieszPotentialReal α (fun y ↦ auxVarphi (2 * Real.sqrt (tauZero N α q *
        (tauZero N α q - 1))) (tauZero N α q) y ^ p) x ≤
        c_v * (2 * Real.sqrt (tauZero N α q * (tauZero N α q - 1)) + ‖x‖) ^ (α - (N : ℝ)))
    (hpot_phi1 : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ≤ c_phi1 * ‖x‖ ^ (α - (N : ℝ)))
    (hphi_far : ∀ r : ℝ, 1 ≤ r → auxPhi N τ r ≤ C_phi_far * r ^ tauZero N α q) :
    ∃ C_large > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 1 ≤ ‖x‖ →
      2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
        a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi (2 * Real.sqrt (tauZero N α q *
          (tauZero N α q - 1))) (tauZero N α q) y ^ p) x) *
          (auxPhi N τ ‖x‖ + a₀ * auxVarphi (2 * Real.sqrt (tauZero N α q *
            (tauZero N α q - 1))) (tauZero N α q) x) ^ q ≤
        C_large * ((2 / (N : ℝ)) * (auxPhi N τ ‖x‖ + a₀ * auxVarphi (2 * Real.sqrt (tauZero N α q *
          (tauZero N α q - 1))) (tauZero N α q) x)) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_props hN
  obtain ⟨_, hτ₀_neg, _, hr₀_pos⟩ := tauZero_rad_props hN α q
  let τ₀ := tauZero N α q; let r₀ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  let C_l1 := c_phi1 * (r₀ + 1) ^ ((N : ℝ) - α) + a₀ ^ p * c_v
  let C_l2 := (C_phi_far * (r₀ + 1) ^ (-τ₀) + a₀) ^ q
  let C_large := 2 ^ p * ((N : ℝ) * C_l1 * C_l2 / (2 * a₀))
  refine ⟨C_large, by positivity, fun x hx hr1 ↦ ?_⟩
  set r : ℝ := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx
  let Wx := auxPhi N τ r + a₀ * auxVarphi r₀ τ₀ x
  have hWx_pos : 0 < Wx := add_pos (auxPhi_pos N τ hr0) (mul_pos ha₀ (auxVarphi_pos hr₀_pos τ₀ x))
  have hr_shift : ∀ {e : ℝ}, e ≤ 0 → r ^ e ≤ (r₀ + 1) ^ (-e) * (r₀ + r) ^ e := fun {e} he ↦ by
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith [hr₀_pos] :
      r₀ + r ≤ (r₀ + 1) * r) he
    have h2 : (r₀ + 1) ^ (-e) * (r₀ + 1) ^ e = 1 := by
      rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    calc r ^ e = (r₀ + 1) ^ (-e) * ((r₀ + 1) * r) ^ e := by
          rw [Real.mul_rpow (by linarith) hr0.le, ← mul_assoc, h2, one_mul]
      _ ≤ (r₀ + 1) ^ (-e) * (r₀ + r) ^ e := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpot_sum : rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
      a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x ≤
      C_l1 * (r₀ + r) ^ (α - (N : ℝ)) := by
    have hr_pow_sum : r ^ (α - (N : ℝ)) ≤
        (r₀ + 1) ^ ((N : ℝ) - α) * (r₀ + r) ^ (α - (N : ℝ)) :=
      (show (N : ℝ) - α = -(α - (N : ℝ)) by ring) ▸ hr_shift (by linarith)
    have h1 := (hpot_phi1 x hr1).trans (mul_le_mul_of_nonneg_left hr_pow_sum hc_phi1.le)
    have h2 := mul_le_mul_of_nonneg_left (hpot_v x hx) (by positivity : 0 ≤ a₀ ^ p)
    dsimp [C_l1]; linarith
  have hW_le : Wx ≤ (C_phi_far * (r₀ + 1) ^ (-τ₀) + a₀) * (r₀ + r) ^ τ₀ := by
    have hphi_le : auxPhi N τ r ≤ (C_phi_far * (r₀ + 1) ^ (-τ₀)) * (r₀ + r) ^ τ₀ :=
      ((hphi_far r hr1).trans (mul_le_mul_of_nonneg_left
        (hr_shift hτ₀_neg.le) hC_phi_far.le)).trans_eq (by ring)
    dsimp [Wx]; rw [auxVarphi_def]; linarith
  have hWq_le : Wx ^ q ≤ C_l2 * (r₀ + r) ^ (τ₀ * q) := by
    dsimp [C_l2]; exact (Real.rpow_le_rpow hWx_pos.le hW_le hq₀.le).trans_eq (by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith)])
  have hv_le_W : (r₀ + r) ^ τ₀ ≤ (1 / a₀) * Wx := by
    have ha_le : a₀ * (r₀ + r) ^ τ₀ ≤ Wx := by
      dsimp [Wx]; rw [auxVarphi_def]; linarith [auxPhi_nonneg N τ hr0.le]
    exact (show (r₀ + r) ^ τ₀ = (1 / a₀) * (a₀ * (r₀ + r) ^ τ₀) by field_simp [ha₀.ne']).symm ▸
      mul_le_mul_of_nonneg_left ha_le (by positivity)
  calc 2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
        a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x) * Wx ^ q
      ≤ 2 ^ p * ((C_l1 * (r₀ + r) ^ (α - (N : ℝ))) * (C_l2 * (r₀ + r) ^ (τ₀ * q))) := by
        rw [mul_assoc (2 ^ p)]; exact mul_le_mul_of_nonneg_left (mul_le_mul hpot_sum hWq_le
          (Real.rpow_nonneg hWx_pos.le q) (by positivity)) (by positivity)
    _ = 2 ^ p * (C_l1 * C_l2 * (r₀ + r) ^ (α - (N : ℝ) + τ₀ * q)) := by
        rw [Real.rpow_add (by linarith)]; ring
    _ ≤ 2 ^ p * (C_l1 * C_l2 * ((1 / a₀) * Wx)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ r₀ + r)
          hτ₀q).trans hv_le_W) (by positivity)) (by positivity)
    _ = C_large * ((2 / (N : ℝ)) * Wx) := by dsimp [C_large]; field_simp [ha₀.ne', hN0.ne']

private lemma supersol_nonlinear_le_barrier {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hq₀ : 0 < q) (hq₁ : q < 1) (ha₀ : 0 < a₀)
    (hreg : IsStrictSubcriticalExistRegime N α p q) (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0)
    (hτ_exp : τ < 2 + α - ((N : ℝ) - 2) * (p + q)) :
    let τ₀ := tauZero N α q; let r₀ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
    let cτ := -τ * ((N : ℝ) - 2 + τ)
    ∃ C_tot > 0, (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        IsRieszIntegrableAt α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x ∧
        IsRieszIntegrableAt α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 2 ^ p *
          (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
           a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x) *
          (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) ^ q ≤
        C_tot * ((2 / (N : ℝ)) * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) +
          (cτ / 2) * ‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))))) := by
  obtain ⟨_, _, _, hr₀_pos⟩ := tauZero_rad_props hN α q
  obtain ⟨hτ₀p, hτ₀q⟩ := tauZero_regime_exps hN hαN hp₀ hp_crit hq₁ hreg
  let τ₀ : ℝ := tauZero N α q; let r₀ : ℝ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  obtain ⟨c_v, hc_v, hpot_v⟩ := rieszPotentialReal_auxVarphi_rpow_le hN hα₀ hαN hp₀ hr₀_pos hτ₀p
  obtain ⟨c_phi1, hc_phi1, hpot_phi1⟩ :=
    rieszPotentialReal_auxPhi_rpow_ge_one hN hα₀ hαN hp₀ hp_crit hτ_low hτ_neg
  let ε : ℝ := min (α / 2) ((2 + α - ((N : ℝ) - 2) * (p + q) - τ) / 2)
  have hε₀ : 0 < ε := lt_min (by linarith) (by linarith)
  have hεα : ε < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_gap : ε ≤ 2 + α - ((N : ℝ) - 2) * (p + q) - τ := (min_le_right _ _).trans (by linarith)
  obtain ⟨c_phi0, hc_phi0, hpot_phi0⟩ :=
    rieszPotentialReal_auxPhi_rpow_lt_one hN hα₀ hαN hp₀ hp_crit hτ_low hτ_neg hε₀ hεα
  obtain ⟨C_phi_far, hC_phi_far, hphi_far⟩ :=
    auxPhi_rpow_le_rpow_of_ge hN hτ_neg one_pos zero_lt_one τ₀
  obtain ⟨C_small, _, hsmall⟩ := supersol_nonlinear_small hN hα₀ hαN hp₀ hq₀ hq₁ ha₀ hτ_low
    hτ_neg hτ_exp hε_gap hc_v hc_phi0 (fun y hy ↦ (hpot_v y hy).2)
    (fun y hy h1 ↦ (hpot_phi0 y hy h1).2)
  obtain ⟨C_large, _, hlarge⟩ := supersol_nonlinear_large hN hαN hp₀ hq₀ ha₀ hc_v hc_phi1
    hC_phi_far hτ₀q (fun y hy ↦ (hpot_v y hy).2) (fun y h1 ↦ (hpot_phi1 y h1).2)
    (fun r hr1 ↦ by simpa only [Real.rpow_one] using hphi_far r hr1)
  let cτ : ℝ := -τ * ((N : ℝ) - 2 + τ)
  have hcτ_pos : 0 < cτ := mul_pos (neg_pos.mpr hτ_neg) (by linarith)
  refine ⟨max C_small C_large + 1, by positivity, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_or_ge ‖x‖ 1 with h | h
    exacts [⟨(hpot_phi0 x hx h).1, (hpot_v x hx).1⟩, ⟨(hpot_phi1 x h).1, (hpot_v x hx).1⟩]
  · have ht1 : 0 ≤ (2 / (N : ℝ)) * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) :=
      mul_nonneg (by positivity) (add_pos (auxPhi_pos N τ (norm_pos_iff.mpr hx))
        (mul_pos ha₀ (auxVarphi_pos hr₀_pos τ₀ x))).le
    have ht2 : 0 ≤ (cτ / 2) * ‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) :=
      mul_nonneg (mul_nonneg (div_nonneg hcτ_pos.le zero_le_two)
        (Real.rpow_nonneg (norm_nonneg x) _)) (Real.exp_pos _).le
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact (hsmall x hx h).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (add_nonneg ht1 ht2))
    · exact ((hlarge x hx h).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_add_of_nonneg_right zero_le_one)) ht1)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht2) (by positivity))

/-- Threshold existence of classical punctured supersolutions (Lemma 3.2):
for `IsStrictSubcriticalExistRegime N α p q` with `p < N/(N-2)`, `q ∈ (0,1)`, and
`τ ∈ (2-N, min{0, 2+α-(N-2)(p+q)})`, there exist `a₀ > 0` and `t₀ > 0` such that
`supersolProfile N τ a₀ r₀ (tauZero N α q) t` is a classical punctured supersolution of
`-Δ u + u = I_α[u^p] u^q` on `ℝ^N \ {0}` for all `t ∈ (0, t₀]`. -/
theorem exists_supersol_threshold_of_strictSubcritical {N : ℕ} (hN : 3 ≤ N)
    {α p q τ : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hq₀ : 0 < q) (hq₁ : q < 1) (hreg : IsStrictSubcriticalExistRegime N α p q)
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_high : τ < min 0 (2 + α - ((N : ℝ) - 2) * (p + q))) :
    let τ₀ := tauZero N α q; let r₀ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
    ∃ a₀ > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      IsClassicalPuncturedChoquardSupersol α p q (supersolProfile N τ a₀ r₀ τ₀ t) := by
  obtain ⟨hNpos, _, hN0, _, _⟩ := dim_props hN
  have hτ_neg : τ < 0 := lt_of_lt_of_le hτ_high (min_le_left _ _)
  have hτ_exp : τ < 2 + α - ((N : ℝ) - 2) * (p + q) := lt_of_lt_of_le hτ_high (min_le_right _ _)
  obtain ⟨_, _, _, hr₀_pos⟩ := tauZero_rad_props hN α q
  let τ₀ : ℝ := tauZero N α q; let r₀ : ℝ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  have hqreg : 1 < (1 - α / (N : ℝ)) * p + q :=
    ((isStrictSubcriticalExistRegime_iff N α p q).mp hreg).1
  have hpq_gt_one : 1 < p + q := by nlinarith [hqreg, mul_pos (div_pos hα₀ hN0) hp₀]
  obtain ⟨a₀, ha₀, hW_cd, hW_ineq⟩ := exists_supersol_linear_combo hN α q hτ_low hτ_neg
  obtain ⟨C_tot, hC_tot_pos, hint_pair, hmain_bound⟩ := supersol_nonlinear_le_barrier
    hN hα₀ hαN hp₀ hp_crit hq₀ hq₁ ha₀ hreg hτ_low hτ_neg hτ_exp
  let t₀ : ℝ := C_tot ^ (-(1 / (p + q - 1)))
  let W : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x
  refine ⟨a₀, ha₀, t₀, Real.rpow_pos_of_pos hC_tot_pos _, fun t ht htle ↦ ?_⟩
  rw [isClassicalPuncturedChoquardSupersol_iff]
  have hprof_eq : supersolProfile N τ a₀ r₀ τ₀ t = fun x ↦ t * W x :=
    funext fun x ↦ supersolProfile_def N τ a₀ r₀ τ₀ t x
  have hW_pos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < W x := fun x hx ↦
    add_pos (auxPhi_pos N τ (norm_pos_iff.mpr hx)) (mul_pos ha₀ (auxVarphi_pos hr₀_pos τ₀ x))
  have hmeas_w : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ supersolProfile N τ a₀ r₀ τ₀ t y ^ p) volume := by
    rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ supersolProfile N τ a₀ r₀ τ₀ t y ^ p) = fun y ↦
        (t * (((‖y‖ ^ (2 - (N : ℝ)) + ‖y‖ ^ τ) * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) +
          a₀ * (r₀ + ‖y‖) ^ τ₀)) ^ p from
      funext fun y ↦ by rw [supersolProfile_def, auxPhi_def, auxVarphi_def]]
    exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦
      (t * (((‖y‖ ^ (2 - (N : ℝ)) + ‖y‖ ^ τ) * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) +
        a₀ * (r₀ + ‖y‖) ^ τ₀)) ^ p).aestronglyMeasurable
  have hpt_w : ∀ᵐ y ∂volume, supersolProfile N τ a₀ r₀ τ₀ t y ^ p ≤
      (t ^ p * 2 ^ p) * auxPhi N τ ‖y‖ ^ p + (t ^ p * 2 ^ p * a₀ ^ p) * auxVarphi r₀ τ₀ y ^ p := by
    refine (ae_ne_zero hNpos).mono fun y hy ↦ ?_
    rw [supersolProfile_def, Real.mul_rpow ht.le (hW_pos y hy).le]
    have hsum := rpow_add_le_two_rpow_mul (auxPhi_nonneg N τ (norm_nonneg y))
      (mul_nonneg ha₀.le (auxVarphi_nonneg hr₀_pos.le τ₀ y)) hp₀
    rw [Real.mul_rpow ha₀.le (auxVarphi_nonneg hr₀_pos.le τ₀ y)] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  refine ⟨contDiffOn_const.mul hW_cd, fun x hx ↦ (supersolProfile_pos ha₀ hr₀_pos ht hx).le,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hphi_int, hv_int⟩ := hint_pair x hx
    exact isRieszIntegrableAt_of_nonneg_le_ae hmeas_w ((ae_ne_zero hNpos).mono fun y hy ↦
        Real.rpow_nonneg (supersolProfile_pos ha₀ hr₀_pos ht hy).le p) hpt_w
      (isRieszIntegrableAt_add (isRieszIntegrableAt_const_mul _ hphi_int)
        (isRieszIntegrableAt_const_mul _ hv_int))
  · obtain ⟨hphi_int, hv_int⟩ := hint_pair x hx
    have hpot_le : rieszPotentialReal α
        (fun y : EuclideanSpace ℝ (Fin N) ↦ supersolProfile N τ a₀ r₀ τ₀ t y ^ p) x ≤
        t ^ p * 2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
          a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x) := by
      have hmono := rieszPotentialReal_mono hmeas_w ((ae_ne_zero hNpos).mono fun y hy ↦
          Real.rpow_nonneg (supersolProfile_pos ha₀ hr₀_pos ht hy).le p) hpt_w
        (isRieszIntegrableAt_add (isRieszIntegrableAt_const_mul _ hphi_int)
          (isRieszIntegrableAt_const_mul _ hv_int))
      have hlin : rieszPotentialReal α ((fun y ↦ (t ^ p * 2 ^ p) * auxPhi N τ ‖y‖ ^ p) +
            (fun y ↦ (t ^ p * 2 ^ p * a₀ ^ p) * auxVarphi r₀ τ₀ y ^ p)) x =
          (t ^ p * 2 ^ p) * rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
            (t ^ p * 2 ^ p * a₀ ^ p) * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x := by
        rw [rieszPotentialReal_add (isRieszIntegrableAt_const_mul _ hphi_int)
          (isRieszIntegrableAt_const_mul _ hv_int), rieszPotentialReal_const_mul,
          rieszPotentialReal_const_mul]
      exact (hmono.trans_eq hlin).trans_eq (by ring)
    have ht_scale : t ^ (p + q) * C_tot ≤ t := by
      have hpq1 : 0 < p + q - 1 := sub_pos.mpr hpq_gt_one
      have h2 : t₀ ^ (p + q - 1) = C_tot ^ (-1 : ℝ) := by
        dsimp [t₀]; rw [← Real.rpow_mul hC_tot_pos.le, neg_mul, one_div_mul_cancel hpq1.ne']
      calc t ^ (p + q) * C_tot = t * (t ^ (p + q - 1) * C_tot) := by
            conv_lhs => rw [show p + q = 1 + (p + q - 1) by ring, Real.rpow_add ht, Real.rpow_one]
            ring
        _ ≤ t * (t₀ ^ (p + q - 1) * C_tot) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le htle hpq1.le) hC_tot_pos.le) ht.le
        _ = t := by rw [h2, Real.rpow_neg_one, inv_mul_cancel₀ hC_tot_pos.ne', mul_one]
    have hΔw : -Δ (supersolProfile N τ a₀ r₀ τ₀ t) x + supersolProfile N τ a₀ r₀ τ₀ t x =
        t * (-Δ W x + W x) := by
      have hW_at : ContDiffAt ℝ 2 W x := (hW_cd x (mem_compl_singleton_iff.mpr hx)).contDiffAt
        (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hx))
      rw [show supersolProfile N τ a₀ r₀ τ₀ t = t • W from
        funext fun y ↦ by rw [hprof_eq]; simp [smul_eq_mul]]
      change -Δ (t • W) x + (t • W) x = _
      rw [laplacian_smul t hW_at, Pi.smul_apply, smul_eq_mul]; ring
    have hcτ : 0 < -τ * ((N : ℝ) - 2 + τ) := mul_pos (neg_pos.mpr hτ_neg) (by linarith)
    have hbarrier_pos : 0 ≤ (2 / (N : ℝ)) * W x + ((-τ * ((N : ℝ) - 2 + τ)) / 2) *
        ‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) :=
      add_nonneg (mul_nonneg (by positivity) (hW_pos x hx).le) (mul_nonneg (mul_nonneg
        (div_nonneg hcτ.le zero_le_two) (Real.rpow_nonneg (norm_nonneg x) _)) (Real.exp_pos _).le)
    have hpot_nn₁ : 0 ≤ rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x :=
      rieszPotentialReal_nonneg fun y ↦ Real.rpow_nonneg (auxPhi_nonneg N τ (norm_nonneg y)) p
    have hpot_nn₂ : 0 ≤ rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x :=
      rieszPotentialReal_nonneg fun y ↦ Real.rpow_nonneg (auxVarphi_nonneg hr₀_pos.le τ₀ y) p
    calc rieszPotentialReal α (fun y ↦ supersolProfile N τ a₀ r₀ τ₀ t y ^ p) x *
          supersolProfile N τ a₀ r₀ τ₀ t x ^ q
        ≤ (t ^ p * 2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
            a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x)) *
            (t ^ q * (W x) ^ q) := by
          rw [hprof_eq, Real.mul_rpow ht.le (hW_pos x hx).le]
          exact mul_le_mul hpot_le le_rfl (mul_nonneg (Real.rpow_nonneg ht.le q)
            (Real.rpow_nonneg (hW_pos x hx).le q)) (mul_nonneg (by positivity)
            (add_nonneg hpot_nn₁ (mul_nonneg (by positivity) hpot_nn₂)))
      _ = t ^ (p + q) * (2 ^ p * (rieszPotentialReal α (fun y ↦ auxPhi N τ ‖y‖ ^ p) x +
            a₀ ^ p * rieszPotentialReal α (fun y ↦ auxVarphi r₀ τ₀ y ^ p) x) * (W x) ^ q) := by
          rw [Real.rpow_add ht]; ring
      _ ≤ (t ^ (p + q) * C_tot) * ((2 / (N : ℝ)) * W x + ((-τ * ((N : ℝ) - 2 + τ)) / 2) *
            ‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) :=
          (mul_le_mul_of_nonneg_left (hmain_bound x hx)
            (Real.rpow_nonneg ht.le _)).trans_eq (by ring)
      _ ≤ t * ((2 / (N : ℝ)) * W x + ((-τ * ((N : ℝ) - 2 + τ)) / 2) * ‖x‖ ^ (τ - 2) *
            Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) := mul_le_mul_of_nonneg_right ht_scale hbarrier_pos
      _ ≤ t * (-Δ W x + W x) := mul_le_mul_of_nonneg_left (hW_ineq x hx) ht.le
      _ = -Δ (supersolProfile N τ a₀ r₀ τ₀ t) x + supersolProfile N τ a₀ r₀ τ₀ t x := hΔw.symm
end SupersolThreshold

section SupersolAsymptotics
/-- Exterior polynomial decay `supersolProfile N τ a₀ r₀ τ₀ t x ≤ C * ‖x‖ ^ τ₀` for `1 ≤ ‖x‖`. -/
theorem exists_supersolProfile_le_const_mul_norm_rpow_tauZero {N : ℕ} (hN : 3 ≤ N)
    {τ a₀ r₀ τ₀ t : ℝ} (hτ_neg : τ < 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hτ₀_neg : τ₀ < 0) (ht : 0 < t) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      supersolProfile N τ a₀ r₀ τ₀ t x ≤ C * ‖x‖ ^ τ₀ := by
  obtain ⟨C_phi, _, hphi⟩ := auxPhi_rpow_le_rpow_of_ge hN hτ_neg one_pos zero_lt_one τ₀
  refine ⟨t * (C_phi + a₀), by positivity, fun x hx1 ↦ ?_⟩
  rw [supersolProfile_def, auxVarphi_def]
  have h1 : auxPhi N τ ‖x‖ ≤ C_phi * ‖x‖ ^ τ₀ := by simpa using hphi ‖x‖ hx1
  have h2 := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx1)
    (by linarith : ‖x‖ ≤ r₀ + ‖x‖) hτ₀_neg.le
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha₀.le)) ht.le,
    show t * (C_phi * ‖x‖ ^ τ₀ + a₀ * ‖x‖ ^ τ₀) = t * (C_phi + a₀) * ‖x‖ ^ τ₀ by ring]
end SupersolAsymptotics
end Papers.arxiv_1610_09062
