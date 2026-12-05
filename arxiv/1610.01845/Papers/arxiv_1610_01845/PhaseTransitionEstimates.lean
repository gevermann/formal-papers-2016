module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.FreeEnergyBasic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_1610_01845.FreeEnergyBochner

/-!
# Analytical Estimates, Asymptotics, and Phase-Transition Bounds (`arXiv:1610.01845v4`)

Formalization of the small-`p` Poisson limits, auxiliary function `psiAux`, left-tail and uniform
small-`p` variance bounds on `phi₂`, global asymptotics of `phi₁` and `x - p * phi₁`, the
supercritical lower bound at `x = a * p / 2`, and a counterexample to the intermediate right-tail
variance bound from Yu. V. Kozitsky, M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a
Curie-Weiss system with binary interactions* (`arXiv:1610.01845v4`).

## Main declarations

- **Small-`p` limits and auxiliary function `ψ(p)`**:
  `tendsto_cellMomentSum_zero_p`, `tendsto_cellMomentSum_zero_zero_p`,
  `tendsto_cellMomentSum_one_zero_p`, `tendsto_cellMomentSum_two_zero_p`,
  `tendsto_phi_zero_p`, `tendsto_phi₁_zero_p`, `tendsto_phi₂_zero_p`, `pos_phi₁`,
  `psiAux`, `psiAux_def`, `continuousOn_psiAux`, `tendsto_psiAux_zero_p`.
- **Left-tail upper bound on `φ₂`**:
  `phi₂_le_mul_exp`, `mul_phi₂_le_inv_of_le`.
- **Uniform small-`p` contraction bound**:
  `mul_phi₂_le_of_le_sub`, `mul_phi₂_lt_one_of_le_sub`, `le_one_sub_mul_phi₂_of_le_sub`,
  `strictMono_sub_mul_phi₁_of_le_sub`, `bijective_sub_mul_phi₁_of_le_sub`.
- **Global asymptotics as `x → ±∞`**:
  `tendsto_phi₁_atBot`, `tendsto_phi₁_atTop`, `phi₁_le_linear`,
  `tendsto_sub_mul_phi₁_atTop`, `tendsto_sub_mul_phi₁_atBot`.
- **Supercritical lower bound at `x = a * p / 2`**:
  `cellMomentSum_zero_half_le_exp`, `cellMomentSum_zero_half_lt_exp`,
  `mul_phi₂_half_ge`, `mul_phi₂_half_gt`, `one_lt_mul_phi₂_half_of_ge`.
- **Counterexample to the intermediate right-tail variance bound**:
  `exists_arbitrarily_large_x_mul_phi₂_gt_one`.

## Source correspondence

- `Dobush_cor.tex` (§2.4, lines 742–1000):
  - Eq. `(2.31)`: `tendsto_phi_zero_p`, `tendsto_phi₁_zero_p`, `tendsto_phi₂_zero_p`.
  - Eqs. `(2.36)`–`(2.38)`: `phi₂_le_mul_exp`, `mul_phi₂_le_inv_of_le`.
  - Eq. `(2.39)`: `psiAux`, `continuousOn_psiAux`, `tendsto_psiAux_zero_p`.
  - Eqs. `(2.46)`–`(2.48)`: `cellMomentSum_zero_half_lt_exp`, `mul_phi₂_half_gt`,
    `one_lt_mul_phi₂_half_of_ge` (which strengthens `p₁ * φ₂(a * p₁ / 2, p₁) ≥ 1` in Eq. `(2.46)`
    to the strict inequality `1 < p * phi₂ a v (a * p / 2) p` for all `p ≥ v⁻¹ * exp (2 * v)`).
  - Intermediate right-tail bound Eqs. `(2.41)` and `(2.45)` (lines 865–869, 907–915):
    `exists_arbitrarily_large_x_mul_phi₂_gt_one` shows `1 < 10 * phi₂ 2 1 x 10` for arbitrarily
    large `x` at `a = 2, v = 1, p = 10`; for `p ≤ (a - 1) / a`, `mul_phi₂_le_of_le_sub` supplies
    the uniform bound via `FreeEnergyBochner`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Small-`p` limits and auxiliary function `ψ(p)` -/

private lemma summable_poissonMoment (k : ℕ) (u : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * u ^ n / (n.factorial : ℝ) := by
  refine (summable_cellMomentSum k (a := 0) (v := u) (p := 0) (by norm_num) 0).congr fun n ↦ ?_
  simp

private lemma tsum_pow_zero_div_factorial (u : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 0 * u ^ n / (n.factorial : ℝ) = Real.exp u := by
  have h : (fun n : ℕ ↦ (n : ℝ) ^ 0 * u ^ n / (n.factorial : ℝ)) =
      fun n : ℕ ↦ u ^ n / (n.factorial : ℝ) := by
    ext n; simp
  rw [h, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma tsum_pow_one_div_factorial (u : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 1 * u ^ n / (n.factorial : ℝ) = u * Real.exp u := by
  rw [(summable_poissonMoment 1 u).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ 1 * u ^ 0 / ((0 : ℕ).factorial : ℝ) = 0 := by simp
  have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 1 * u ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      fun n : ℕ ↦ u * ((n : ℝ) ^ 0 * u ^ n / (n.factorial : ℝ)) := by
    ext n
    rw [Nat.factorial_succ, pow_one, pow_zero, one_mul, pow_succ]
    push_cast
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hn1]
  rw [h0, zero_add, hshift, tsum_mul_left, tsum_pow_zero_div_factorial]

private lemma tsum_pow_two_div_factorial (u : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * u ^ n / (n.factorial : ℝ) = (u ^ 2 + u) * Real.exp u := by
  rw [(summable_poissonMoment 2 u).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ 2 * u ^ 0 / ((0 : ℕ).factorial : ℝ) = 0 := by simp
  have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * u ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      fun n : ℕ ↦ u * ((n : ℝ) ^ 1 * u ^ n / (n.factorial : ℝ)) +
        u * ((n : ℝ) ^ 0 * u ^ n / (n.factorial : ℝ)) := by
    ext n
    rw [Nat.factorial_succ, pow_one, pow_zero, one_mul, pow_succ]
    push_cast
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hn1]
    ring
  rw [h0, zero_add, hshift,
    Summable.tsum_add ((summable_poissonMoment 1 u).mul_left u)
      ((summable_poissonMoment 0 u).mul_left u),
    tsum_mul_left, tsum_mul_left, tsum_pow_one_div_factorial, tsum_pow_zero_div_factorial]
  ring

/-- Small-`p` limit of `cellMomentSum k a v x p` as `p → 0⁺` via dominated convergence. -/
theorem tendsto_cellMomentSum_zero_p (k : ℕ) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ cellMomentSum k a v x p) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, (n : ℝ) ^ k * (v * Real.exp x) ^ n / (n.factorial : ℝ))) := by
  let f : ℝ → ℕ → ℝ := fun p n ↦ (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
    Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ k * (v * Real.exp x) ^ n / (n.factorial : ℝ)
  have hg_eq : ∀ n : ℕ, g n = (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) * Real.exp (x * n) := by
    intro n
    simp only [g, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have h_sum : Summable g := summable_poissonMoment k (v * Real.exp x)
  have hab : ∀ n : ℕ, Tendsto (fun p ↦ f p n) (𝓝[>] 0) (𝓝 (g n)) := by
    intro n
    rw [hg_eq n]
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : Continuous fun p : ℝ ↦ (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
        Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) := by fun_prop
    simpa [f] using hcont.tendsto 0
  have h_bound : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ n : ℕ, ‖f p n‖ ≤ g n := by
    filter_upwards [self_mem_nhdsWithin] with p hp n
    have hp0 : 0 < p := hp
    have hf_nn : 0 ≤ f p n := by dsimp [f]; positivity
    rw [Real.norm_of_nonneg hf_nn, hg_eq n]
    have hexp : Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ Real.exp (x * n) :=
      Real.exp_le_exp.mpr (by linarith [show 0 ≤ (a * p / 2) * (n : ℝ) ^ 2 by positivity])
    dsimp [f]
    gcongr
  have hlim := tendsto_tsum_of_dominated_convergence h_sum hab h_bound
  exact hlim.congr fun p ↦ (cellMomentSum_def k a v x p).symm

/-- Small-`p` limit `cellMomentSum 0 a v x p → exp (v * exp x)` as `p → 0⁺`. -/
theorem tendsto_cellMomentSum_zero_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ cellMomentSum 0 a v x p) (𝓝[>] 0) (𝓝 (Real.exp (v * Real.exp x))) := by
  rw [← tsum_pow_zero_div_factorial (v * Real.exp x)]
  exact tendsto_cellMomentSum_zero_p 0 ha hv x

/-- Small-`p` limit `cellMomentSum 1 a v x p → v * exp x * exp (v * exp x)` as `p → 0⁺`. -/
theorem tendsto_cellMomentSum_one_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ cellMomentSum 1 a v x p) (𝓝[>] 0)
      (𝓝 (v * Real.exp x * Real.exp (v * Real.exp x))) := by
  rw [← tsum_pow_one_div_factorial (v * Real.exp x)]
  exact tendsto_cellMomentSum_zero_p 1 ha hv x

/-- Small-`p` limit `cellMomentSum 2 a v x p → ((v * exp x)^2 + v * exp x) * exp (v * exp x)`. -/
theorem tendsto_cellMomentSum_two_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ cellMomentSum 2 a v x p) (𝓝[>] 0)
      (𝓝 (((v * Real.exp x) ^ 2 + v * Real.exp x) * Real.exp (v * Real.exp x))) := by
  rw [← tsum_pow_two_div_factorial (v * Real.exp x)]
  exact tendsto_cellMomentSum_zero_p 2 ha hv x

/-- Small-`p` limit `phi a v x p → v * exp x` as `p → 0⁺`. -/
theorem tendsto_phi_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ phi a v x p) (𝓝[>] 0) (𝓝 (v * Real.exp x)) := by
  have h0 := tendsto_cellMomentSum_zero_zero_p ha hv x
  have hlog : Tendsto (fun p ↦ Real.log (cellMomentSum 0 a v x p)) (𝓝[>] 0)
      (𝓝 (Real.log (Real.exp (v * Real.exp x)))) :=
    (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp h0
  simpa [phi_def, Real.log_exp] using hlog

/-- Small-`p` limit `phi₁ a v x p → v * exp x` as `p → 0⁺`. -/
theorem tendsto_phi₁_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ phi₁ a v x p) (𝓝[>] 0) (𝓝 (v * Real.exp x)) := by
  have h0 := tendsto_cellMomentSum_zero_zero_p ha hv x
  have h1 := tendsto_cellMomentSum_one_zero_p ha hv x
  have hdiv : Tendsto (fun p ↦ cellMomentSum 1 a v x p / cellMomentSum 0 a v x p)
      (𝓝[>] 0) (𝓝 (v * Real.exp x * Real.exp (v * Real.exp x) / Real.exp (v * Real.exp x))) :=
    h1.div h0 (Real.exp_ne_zero _)
  have hlim : v * Real.exp x * Real.exp (v * Real.exp x) / Real.exp (v * Real.exp x) =
      v * Real.exp x := by
    field_simp [Real.exp_ne_zero _]
  simpa [phi₁_def, hlim] using hdiv

/-- Small-`p` limit `phi₂ a v x p → v * exp x` as `p → 0⁺`. -/
theorem tendsto_phi₂_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (x : ℝ) :
    Tendsto (fun p ↦ phi₂ a v x p) (𝓝[>] 0) (𝓝 (v * Real.exp x)) := by
  have h0 := tendsto_cellMomentSum_zero_zero_p ha hv x
  have h1 := tendsto_cellMomentSum_one_zero_p ha hv x
  have h2 := tendsto_cellMomentSum_two_zero_p ha hv x
  have hdiv2 : Tendsto (fun p ↦ cellMomentSum 2 a v x p / cellMomentSum 0 a v x p)
      (𝓝[>] 0)
      (𝓝 (((v * Real.exp x) ^ 2 + v * Real.exp x) * Real.exp (v * Real.exp x) /
        Real.exp (v * Real.exp x))) :=
    h2.div h0 (Real.exp_ne_zero _)
  have hdiv1 : Tendsto (fun p ↦ (cellMomentSum 1 a v x p / cellMomentSum 0 a v x p) ^ 2)
      (𝓝[>] 0)
      (𝓝 ((v * Real.exp x * Real.exp (v * Real.exp x) / Real.exp (v * Real.exp x)) ^ 2)) :=
    (h1.div h0 (Real.exp_ne_zero _)).pow 2
  have hsub := hdiv2.sub hdiv1
  have hlim : ((v * Real.exp x) ^ 2 + v * Real.exp x) * Real.exp (v * Real.exp x) /
        Real.exp (v * Real.exp x) -
      (v * Real.exp x * Real.exp (v * Real.exp x) / Real.exp (v * Real.exp x)) ^ 2 =
      v * Real.exp x := by
    field_simp [Real.exp_ne_zero _]
    ring
  simpa [phi₂_def, hlim] using hsub

/-- Strict positivity of `phi₁ a v x p` when `0 < v` and `0 ≤ a * p`. -/
theorem pos_phi₁ {a v p : ℝ} (hv : 0 < v) (hap : 0 ≤ a * p) (x : ℝ) :
    0 < phi₁ a v x p := by
  rw [phi₁_def]
  exact div_pos (pos_cellMomentSum 1 hv hap x)
    (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv.le hap x))

/-- Auxiliary function `ψ(p) = (v - phi a v 0 p) / phi₁ a v 0 p`. -/
@[expose]
def psiAux (a v p : ℝ) : ℝ := (v - phi a v 0 p) / phi₁ a v 0 p

/-- Unfolding formula for `psiAux`. -/
theorem psiAux_def (a v p : ℝ) : psiAux a v p = (v - phi a v 0 p) / phi₁ a v 0 p := rfl

/-- Continuity of `psiAux a v` on `(0, ∞)` when `0 ≤ a` and `0 < v`. -/
theorem continuousOn_psiAux {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    ContinuousOn (psiAux a v) (Set.Ioi 0) := by
  have hmaps : Set.MapsTo (fun p : ℝ ↦ ((0 : ℝ), p)) (Set.Ioi 0) (Set.univ ×ˢ Set.Ioi 0) :=
    fun _ hp ↦ ⟨trivial, hp⟩
  have hpair : ContinuousOn (fun p : ℝ ↦ ((0 : ℝ), p)) (Set.Ioi 0) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hphi : ContinuousOn (fun p ↦ phi a v 0 p) (Set.Ioi 0) :=
    (analyticOnNhd_phi ha hv.le).continuousOn.comp hpair hmaps
  have hphi₁ : ContinuousOn (fun p ↦ phi₁ a v 0 p) (Set.Ioi 0) :=
    (analyticOnNhd_phi₁ ha hv.le).continuousOn.comp hpair hmaps
  have hne : ∀ p ∈ Set.Ioi (0 : ℝ), phi₁ a v 0 p ≠ 0 := fun p hp ↦
    (pos_phi₁ hv (mul_nonneg ha (le_of_lt hp)) 0).ne'
  rw [show psiAux a v = fun p ↦ (v - phi a v 0 p) / phi₁ a v 0 p from funext (psiAux_def a v)]
  exact (continuousOn_const.sub hphi).div hphi₁ hne

/-- Small-`p` limit `psiAux a v p → 0` as `p → 0⁺` for `0 ≤ a` and `0 < v`. -/
theorem tendsto_psiAux_zero_p {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    Tendsto (psiAux a v) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun p ↦ phi a v 0 p) (𝓝[>] 0) (𝓝 v) := by
    simpa using tendsto_phi_zero_p ha hv.le 0
  have h1 : Tendsto (fun p ↦ phi₁ a v 0 p) (𝓝[>] 0) (𝓝 v) := by
    simpa using tendsto_phi₁_zero_p ha hv.le 0
  have hdiv : Tendsto (fun p ↦ (v - phi a v 0 p) / phi₁ a v 0 p) (𝓝[>] 0) (𝓝 ((v - v) / v)) :=
    ((tendsto_const_nhds (x := v)).sub h0).div h1 hv.ne'
  rw [show psiAux a v = fun p ↦ (v - phi a v 0 p) / phi₁ a v 0 p from funext (psiAux_def a v)]
  simpa [sub_self, zero_div] using hdiv

/-! ### 2. Left-tail upper bound on `φ₂` -/

private lemma summable_doubleTermAux {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    Summable fun q : ℕ × ℕ ↦
      v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
        Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) := by
  let c : ℕ → ℝ := fun n ↦
    v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)
  have hw : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖(n : ℝ) ^ k * c n‖ := fun k ↦
    (summable_cellMomentSum k (v := v) hap x).abs.congr fun n ↦ by
      simp only [c, Real.norm_eq_abs]; ring_nf
  have h1 := summable_mul_of_summable_norm (hw 2) (hw 0)
  have h2 := summable_mul_of_summable_norm (hw 0) (hw 2)
  have h3 := (summable_mul_of_summable_norm (hw 1) (hw 1)).mul_left 2
  refine ((h1.add h2).sub h3).congr fun q ↦ ?_
  have harg : x * ((q.1 : ℝ) + q.2) - a * p / 2 * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) =
      (x * q.1 - a * p / 2 * (q.1 : ℝ) ^ 2) + (x * q.2 - a * p / 2 * (q.2 : ℝ) ^ 2) := by ring
  simp only [c, pow_add, pow_zero, one_mul, pow_one]
  rw [harg, Real.exp_add]
  ring

/-- Left-tail upper bound `phi₂ a v x p ≤ v * exp (x + 2 * v * exp x)` for `0 ≤ v`, `0 ≤ a * p`. -/
theorem phi₂_le_mul_exp {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (x : ℝ) :
    phi₂ a v x p ≤ v * Real.exp (x + 2 * v * Real.exp x) := by
  let f : ℕ × ℕ → ℝ := fun q ↦
    v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
      Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))
  let g : ℕ × ℕ → ℝ := fun q ↦
    v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
      Real.exp (x * (q.1 + q.2) - ((0 : ℝ) * 0 / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))
  have hf_sum : Summable f := summable_doubleTermAux hap x
  have hg_sum : Summable g := summable_doubleTermAux (a := 0) (p := 0) (by norm_num) x
  have hfg : ∀ q : ℕ × ℕ, f q ≤ g q := fun q ↦ by
    have hcoeff : 0 ≤ v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) *
        ((q.1 : ℝ) - q.2) ^ 2 := by positivity
    have hexp : x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) ≤
        x * (q.1 + q.2) - ((0 : ℝ) * 0 / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) := by
      linarith [show 0 ≤ (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) by positivity]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hcoeff
  have hsum_le : (∑' q, f q) ≤ ∑' q, g q := hf_sum.tsum_le_tsum hfg hg_sum
  have hK : 1 ≤ cellMomentSum 0 a v x p := one_le_cellMomentSum_zero hv hap x
  have hKsq : 1 ≤ cellMomentSum 0 a v x p ^ 2 := by nlinarith
  have hden : 1 / (2 * cellMomentSum 0 a v x p ^ 2) ≤ 1 / 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hf_nn : 0 ≤ ∑' q, f q := tsum_nonneg fun q ↦ by dsimp [f]; positivity
  have hphi_le : phi₂ a v x p ≤ 1 / 2 * ∑' q, g q := by
    rw [phi₂_eq_doubleSum hv hap x]
    calc 1 / (2 * cellMomentSum 0 a v x p ^ 2) * ∑' q, f q
        ≤ (1 / 2) * ∑' q, f q := mul_le_mul_of_nonneg_right hden hf_nn
      _ ≤ (1 / 2) * ∑' q, g q := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have h0_eq : ∀ k : ℕ, cellMomentSum k 0 v x 0 =
      ∑' n : ℕ, (n : ℝ) ^ k * (v * Real.exp x) ^ n / (n.factorial : ℝ) := by
    intro k
    rw [cellMomentSum_def]
    refine tsum_congr fun n ↦ ?_
    simp only [mul_zero, zero_div, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hK0 : cellMomentSum 0 0 v x 0 = Real.exp (v * Real.exp x) := by
    rw [h0_eq 0, tsum_pow_zero_div_factorial]
  have hK1 : cellMomentSum 1 0 v x 0 = v * Real.exp x * Real.exp (v * Real.exp x) := by
    rw [h0_eq 1, tsum_pow_one_div_factorial]
  have hK2 : cellMomentSum 2 0 v x 0 =
      ((v * Real.exp x) ^ 2 + v * Real.exp x) * Real.exp (v * Real.exp x) := by
    rw [h0_eq 2, tsum_pow_two_div_factorial]
  have h_id : 1 / 2 * ∑' q, g q = v * Real.exp (x + 2 * v * Real.exp x) := by
    have hphi0 := phi₂_eq_doubleSum (a := 0) (v := v) (p := 0) hv (by norm_num) x
    have hK0_ne : cellMomentSum 0 0 v x 0 ≠ 0 := by rw [hK0]; exact Real.exp_ne_zero _
    have hmul : 1 / 2 * ∑' q, g q = cellMomentSum 0 0 v x 0 ^ 2 * phi₂ 0 v x 0 := by
      have hg_eq : ∑' q, g q = ∑' q : ℕ × ℕ,
          v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
            Real.exp (x * (q.1 + q.2) - (0 * 0 / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) := rfl
      rw [hg_eq, hphi0, ← mul_assoc]
      congr 1
      field_simp [hK0_ne]
    rw [hmul, phi₂_def]
    have hnum : cellMomentSum 0 0 v x 0 ^ 2 *
        (cellMomentSum 2 0 v x 0 / cellMomentSum 0 0 v x 0 -
          (cellMomentSum 1 0 v x 0 / cellMomentSum 0 0 v x 0) ^ 2) =
        cellMomentSum 2 0 v x 0 * cellMomentSum 0 0 v x 0 - cellMomentSum 1 0 v x 0 ^ 2 := by
      field_simp [hK0_ne]
    rw [hnum, hK2, hK0, hK1]
    have hexp_mul : Real.exp (v * Real.exp x) * Real.exp (v * Real.exp x) =
        Real.exp (2 * v * Real.exp x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((v * Real.exp x) ^ 2 + v * Real.exp x) * Real.exp (v * Real.exp x) *
            Real.exp (v * Real.exp x) -
          (v * Real.exp x * Real.exp (v * Real.exp x)) ^ 2
        = (v * Real.exp x) * (Real.exp (v * Real.exp x) * Real.exp (v * Real.exp x)) := by ring
      _ = v * (Real.exp x * Real.exp (2 * v * Real.exp x)) := by rw [hexp_mul]; ring
      _ = v * Real.exp (x + 2 * v * Real.exp x) := by rw [← Real.exp_add]
  exact hphi_le.trans_eq h_id

/-- Left-tail product bound `p * phi₂ a v x p ≤ 1 / a` for `x ≤ x₀` and
`p ≤ (1 / (a * v)) * exp (-x₀ - 2 * v * exp x₀)`. -/
theorem mul_phi₂_le_inv_of_le {a v p x₀ x : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 ≤ p)
    (hpx₀ : p ≤ (1 / (a * v)) * Real.exp (-x₀ - 2 * v * Real.exp x₀)) (hx : x ≤ x₀) :
    p * phi₂ a v x p ≤ 1 / a := by
  have h1 : phi₂ a v x p ≤ v * Real.exp (x₀ + 2 * v * Real.exp x₀) := by
    refine (phi₂_le_mul_exp hv.le (mul_nonneg ha.le hp) x).trans ?_
    gcongr
  have h2 : p * phi₂ a v x p ≤ p * (v * Real.exp (x₀ + 2 * v * Real.exp x₀)) :=
    mul_le_mul_of_nonneg_left h1 hp
  have h3 : p * (v * Real.exp (x₀ + 2 * v * Real.exp x₀)) ≤
      ((1 / (a * v)) * Real.exp (-x₀ - 2 * v * Real.exp x₀)) *
        (v * Real.exp (x₀ + 2 * v * Real.exp x₀)) :=
    mul_le_mul_of_nonneg_right hpx₀ (by positivity)
  have h4 : ((1 / (a * v)) * Real.exp (-x₀ - 2 * v * Real.exp x₀)) *
      (v * Real.exp (x₀ + 2 * v * Real.exp x₀)) = 1 / a := by
    have hexp : Real.exp (-x₀ - 2 * v * Real.exp x₀) * Real.exp (x₀ + 2 * v * Real.exp x₀) = 1 := by
      rw [← Real.exp_add]
      norm_num
    calc ((1 / (a * v)) * Real.exp (-x₀ - 2 * v * Real.exp x₀)) *
          (v * Real.exp (x₀ + 2 * v * Real.exp x₀))
        = (1 / (a * v) * v) *
            (Real.exp (-x₀ - 2 * v * Real.exp x₀) * Real.exp (x₀ + 2 * v * Real.exp x₀)) := by
          ring
      _ = (1 / (a * v) * v) * 1 := by rw [hexp]
      _ = 1 / a := by field_simp [ha.ne', hv.ne']
  exact (h2.trans h3).trans_eq h4

/-! ### 3. Uniform small-`p` contraction bound on `p * φ₂(x, p)` -/

/-- Uniform small-`p` contraction bound `p * phi₂ a v x p ≤ (a + 1) / (2 * a)` for
`p ≤ (a - 1) / a`. -/
theorem mul_phi₂_le_of_le_sub {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (hpa : p ≤ (a - 1) / a) (x : ℝ) :
    p * phi₂ a v x p ≤ (a + 1) / (2 * a) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hphi := phi₂_le_inv_add_half ha0 hv hp x
  have hmul : p * phi₂ a v x p ≤ p * (1 / (a * p) + 1 / 2) :=
    mul_le_mul_of_nonneg_left hphi hp.le
  have hsimp : p * (1 / (a * p) + 1 / 2) = 1 / a + p / 2 := by
    field_simp [ha0.ne', hp.ne']
  have hbound : 1 / a + p / 2 ≤ (a + 1) / (2 * a) := by
    calc 1 / a + p / 2 ≤ 1 / a + ((a - 1) / a) / 2 := by linarith
      _ = (a + 1) / (2 * a) := by field_simp [ha0.ne']; ring
  linarith

/-- Strict uniform contraction `p * phi₂ a v x p < 1` for `p ≤ (a - 1) / a` and `1 < a`. -/
theorem mul_phi₂_lt_one_of_le_sub {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (hpa : p ≤ (a - 1) / a) (x : ℝ) :
    p * phi₂ a v x p < 1 := by
  have h1 := mul_phi₂_le_of_le_sub ha hv hp hpa x
  have h2 : (a + 1) / (2 * a) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact lt_of_le_of_lt h1 h2

/-- Positive uniform margin `(a - 1) / (2 * a) ≤ 1 - p * phi₂ a v x p` for `p ≤ (a - 1) / a`. -/
theorem le_one_sub_mul_phi₂_of_le_sub {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (hpa : p ≤ (a - 1) / a) (x : ℝ) :
    (a - 1) / (2 * a) ≤ 1 - p * phi₂ a v x p := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have h1 := mul_phi₂_le_of_le_sub ha hv hp hpa x
  have heq : 1 - (a + 1) / (2 * a) = (a - 1) / (2 * a) := by
    field_simp [ha0.ne']; ring
  linarith

/-! ### 4. Global asymptotics of `φ₁(x, p)` and `x - p * φ₁(x, p)` as `x → ±∞` -/

/-- Left-tail limit `phi₁ a v x p → 0` as `x → -∞`. -/
theorem tendsto_phi₁_atBot {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) :
    Tendsto (fun x ↦ phi₁ a v x p) atBot (𝓝 0) := by
  have h0_le : ∀ x : ℝ, 0 ≤ phi₁ a v x p := fun x ↦ by
    rw [phi₁_def]
    have hnum : 0 ≤ cellMomentSum 1 a v x p := by
      rw [cellMomentSum_def]
      exact tsum_nonneg fun n ↦ by positivity
    have hden : 0 < cellMomentSum 0 a v x p :=
      lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap x)
    exact div_nonneg hnum hden.le
  have h_le : ∀ x ≤ (0 : ℝ), phi₁ a v x p ≤ Real.exp x * cellMomentSum 1 a v 0 p := by
    intro x hx
    have hnum_le : cellMomentSum 1 a v x p ≤ Real.exp x * cellMomentSum 1 a v 0 p := by
      rw [cellMomentSum_def, cellMomentSum_def, ← tsum_mul_left]
      refine (summable_cellMomentSum 1 hap x).tsum_le_tsum (fun n ↦ ?_)
        ((summable_cellMomentSum 1 hap 0).mul_left (Real.exp x))
      rcases n with _ | n
      · simp
      · have hxn : x * ((n + 1 : ℕ) : ℝ) ≤ x := by
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        have hexp : Real.exp (x * ((n + 1 : ℕ) : ℝ) - (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
            Real.exp x *
              Real.exp (0 * ((n + 1 : ℕ) : ℝ) - (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hc : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 1 * v ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          positivity
        calc ((n + 1 : ℕ) : ℝ) ^ 1 * v ^ (n + 1) / ((n + 1).factorial : ℝ) *
              Real.exp (x * ((n + 1 : ℕ) : ℝ) - (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2)
            ≤ ((n + 1 : ℕ) : ℝ) ^ 1 * v ^ (n + 1) / ((n + 1).factorial : ℝ) *
                (Real.exp x * Real.exp (0 * ((n + 1 : ℕ) : ℝ) -
                  (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hexp hc
          _ = Real.exp x * (((n + 1 : ℕ) : ℝ) ^ 1 * v ^ (n + 1) / ((n + 1).factorial : ℝ) *
                Real.exp (0 * ((n + 1 : ℕ) : ℝ) -
                  (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by ring
    have hden_ge : 1 ≤ cellMomentSum 0 a v x p := one_le_cellMomentSum_zero hv hap x
    have hnum_nn : 0 ≤ cellMomentSum 1 a v x p := by
      rw [cellMomentSum_def]
      exact tsum_nonneg fun n ↦ by positivity
    rw [phi₁_def]
    exact (div_le_self hnum_nn hden_ge).trans hnum_le
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp x * cellMomentSum 1 a v 0 p) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const (cellMomentSum 1 a v 0 p)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall h0_le) ((eventually_le_atBot 0).mono h_le)

/-- Right-tail divergence `phi₁ a v x p → +∞` as `x → +∞` for `0 < a`, `0 < v`, `0 < p`. -/
theorem tendsto_phi₁_atTop {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (fun x ↦ phi₁ a v x p) atTop atTop := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hBM⟩ := exists_nat_ge B
  let w : ℝ → ℕ → ℝ := fun x n ↦
    v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)
  have hw_pos : ∀ x n, 0 < w x n := fun x n ↦ by dsimp [w]; positivity
  have hratio : ∀ n ∈ Finset.range M,
      Tendsto (fun x : ℝ ↦ ((M : ℝ) - n) * (w x n / w x (M + 1))) atTop (𝓝 0) := by
    intro n hn
    have hnM : n < M := Finset.mem_range.mp hn
    let C : ℝ := ((M : ℝ) - n) * (v ^ n / (n.factorial : ℝ)) /
        (v ^ (M + 1) / ((M + 1).factorial : ℝ)) *
      Real.exp ((a * p / 2) * (((M + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
    have h_eq : ∀ x : ℝ, ((M : ℝ) - n) * (w x n / w x (M + 1)) =
        C * Real.exp (-((((M + 1 - n : ℕ) : ℝ)) * x)) := by
      intro x
      have hexp : Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) /
            Real.exp (x * ((M + 1 : ℕ) : ℝ) - (a * p / 2) * ((M + 1 : ℕ) : ℝ) ^ 2) =
          Real.exp ((a * p / 2) * (((M + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)) *
            Real.exp (-((((M + 1 - n : ℕ) : ℝ)) * x)) := by
        rw [← Real.exp_sub, ← Real.exp_add]
        congr 1
        rw [Nat.cast_sub (by omega : n ≤ M + 1)]
        push_cast
        ring
      dsimp [w, C]
      have hsub : v ^ n / (n.factorial : ℝ) *
            Real.exp (x * (n : ℝ) - a * p / 2 * (n : ℝ) ^ 2) /
          (v ^ (M + 1) / ((M + 1).factorial : ℝ) *
            Real.exp (x * ((M + 1 : ℕ) : ℝ) - a * p / 2 * ((M + 1 : ℕ) : ℝ) ^ 2)) =
          ((v ^ n / (n.factorial : ℝ)) / (v ^ (M + 1) / ((M + 1).factorial : ℝ))) *
            (Real.exp (x * (n : ℝ) - a * p / 2 * (n : ℝ) ^ 2) /
              Real.exp (x * ((M + 1 : ℕ) : ℝ) - a * p / 2 * ((M + 1 : ℕ) : ℝ) ^ 2)) := by
        ring
      rw [hsub, hexp]
      ring
    have hneg : Tendsto (fun x : ℝ ↦ -((((M + 1 - n : ℕ) : ℝ)) * x)) atTop atBot := by
      have hpos : (0 : ℝ) < ((M + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1 - n)
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
    simpa [h_eq] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  have hsum_tend : Tendsto
      (fun x : ℝ ↦ ∑ n ∈ Finset.range M, ((M : ℝ) - n) * (w x n / w x (M + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range M) hratio
  obtain ⟨X, hX⟩ := (hsum_tend.eventually (Iic_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine ⟨X, fun x hx ↦ ?_⟩
  have hratio_le : ∑ n ∈ Finset.range M, ((M : ℝ) - n) * (w x n / w x (M + 1)) ≤ 1 := hX x hx
  have hfin_le : ∑ n ∈ Finset.range M, ((M : ℝ) - n) * w x n ≤ w x (M + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hratio_le (hw_pos x (M + 1)).le
    rw [one_mul, Finset.sum_mul] at hmul
    refine hmul.trans_eq' (Finset.sum_congr rfl fun n _ ↦ ?_)
    have hwne := (hw_pos x (M + 1)).ne'
    field_simp [hwne]
  have hs0 : Summable fun n : ℕ ↦ (M : ℝ) * w x n :=
    ((summable_cellMomentSum 0 hap x (v := v)).congr fun n ↦ by simp [w]).mul_left (M : ℝ)
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * w x n :=
    (summable_cellMomentSum 1 hap x (v := v)).congr fun n ↦ by simp [w]; ring
  have hdiff_eq : cellMomentSum 1 a v x p - (M : ℝ) * cellMomentSum 0 a v x p =
      ∑' n : ℕ, ((n : ℝ) - M) * w x n := by
    have h1 : cellMomentSum 1 a v x p = ∑' n : ℕ, (n : ℝ) * w x n :=
      tsum_congr fun n ↦ by simp [w]; ring
    have h0 : (M : ℝ) * cellMomentSum 0 a v x p = ∑' n : ℕ, (M : ℝ) * w x n := by
      rw [cellMomentSum_def, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp [w]
    rw [h1, h0, ← hs1.tsum_sub hs0]
    exact tsum_congr fun n ↦ by ring
  have hsplit := (hs1.sub hs0).congr (fun n : ℕ ↦ by ring :
    ∀ n : ℕ, (n : ℝ) * w x n - (M : ℝ) * w x n = ((n : ℝ) - M) * w x n)
  rw [← hsplit.sum_add_tsum_nat_add (M + 2)] at hdiff_eq
  have htail_nn : 0 ≤ ∑' k : ℕ, (((k + (M + 2) : ℕ) : ℝ) - M) * w x (k + (M + 2)) :=
    tsum_nonneg fun k ↦ by
      have hk : (M : ℝ) ≤ ((k + (M + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ k + (M + 2))
      exact mul_nonneg (sub_nonneg.mpr hk) (hw_pos x _).le
  have hhead_eq : ∑ n ∈ Finset.range (M + 2), ((n : ℝ) - M) * w x n =
      w x (M + 1) - ∑ n ∈ Finset.range M, ((M : ℝ) - n) * w x n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul, sub_self, zero_mul,
      add_zero]
    have hneg : ∑ n ∈ Finset.range M, -(((n : ℝ) - M) * w x n) =
        ∑ n ∈ Finset.range M, ((M : ℝ) - n) * w x n :=
      Finset.sum_congr rfl fun n _ ↦ by ring
    rw [← hneg, Finset.sum_neg_distrib]
    ring
  have hdiff_nn : 0 ≤ cellMomentSum 1 a v x p - (M : ℝ) * cellMomentSum 0 a v x p := by
    rw [hdiff_eq, hhead_eq]
    linarith
  have hKpos : 0 < cellMomentSum 0 a v x p :=
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv.le hap x)
  have hMle : (M : ℝ) ≤ phi₁ a v x p := by
    rw [phi₁_def, le_div_iff₀ hKpos]
    linarith
  exact hBM.trans hMle

private lemma tsum_nat_mul_half_pow : ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs0 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs1 : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm |>.congr fun k ↦ by simp
  have hS0 : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hshift := hs1.tsum_eq_zero_add
  have h0 : ((0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 0 = 0 := by simp
  have hrew : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [pow_succ']
    push_cast
    ring
  rw [h0, zero_add, hrew,
    Summable.tsum_add (hs1.mul_left _) (hs0.mul_left _),
    tsum_mul_left, tsum_mul_left, hS0] at hshift
  linarith

/-- Linear upper bound `phi₁ a v x p ≤ x / (a * p) + 2 * v + 3` for `0 < a`, `0 < v`, `0 < p`,
`0 ≤ x`. -/
theorem phi₁_le_linear {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    phi₁ a v x p ≤ x / (a * p) + 2 * v + 3 := by
  have hap : 0 < a * p := mul_pos ha hp
  let M : ℝ := max (x / (a * p)) (2 * v)
  have hM_nn : 0 ≤ M := le_max_of_le_right (by positivity)
  let N : ℕ := Nat.floor M + 1
  have hM_lt_N : M < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one M
  have hN_le : (N : ℝ) ≤ x / (a * p) + 2 * v + 1 := by
    have hfl : (Nat.floor M : ℝ) ≤ M := Nat.floor_le hM_nn
    have hM_le : M ≤ x / (a * p) + 2 * v := max_le
      (by linarith [show 0 ≤ 2 * v by positivity])
      (by linarith [div_nonneg hx hap.le])
    push_cast [N]
    linarith
  have hxN : x / (a * p) < (N : ℝ) := (le_max_left _ _).trans_lt hM_lt_N
  have hvN : 2 * v < (N : ℝ) := (le_max_right _ _).trans_lt hM_lt_N
  let w : ℕ → ℝ := fun n ↦
    v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by dsimp [w]; positivity
  have hstep : ∀ m : ℕ, N ≤ m → w (m + 1) ≤ (1 / 2 : ℝ) * w m := by
    intro m hm
    have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrat : w (m + 1) / w m =
        (v / (m + 1 : ℝ)) * Real.exp (x - a * p * ((m : ℝ) + 1 / 2)) := by
      have hn_pos : (m.factorial : ℝ) ≠ 0 := by positivity
      have hexp : Real.exp (x * ((m + 1 : ℕ) : ℝ) - (a * p / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) /
          Real.exp (x * m - (a * p / 2) * (m : ℝ) ^ 2) =
          Real.exp (x - a * p * ((m : ℝ) + 1 / 2)) := by
        rw [← Real.exp_sub]; congr 1; push_cast; ring
      dsimp [w]
      rw [← div_mul_div_comm, ← Nat.cast_succ, hexp, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hn_pos, hv.ne']
    have hv_le : v / (m + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hexp_le : Real.exp (x - a * p * ((m : ℝ) + 1 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hxap : x < a * p * (N : ℝ) := (div_lt_iff₀' hap).mp hxN
      nlinarith
    have hdiv_le : w (m + 1) / w m ≤ 1 / 2 := by
      rw [hrat]
      calc (v / (m + 1 : ℝ)) * Real.exp (x - a * p * ((m : ℝ) + 1 / 2))
          ≤ (1 / 2) * 1 := mul_le_mul hv_le hexp_le (Real.exp_pos _).le (by norm_num)
        _ = 1 / 2 := mul_one _
    exact (div_le_iff₀ (hw_pos m)).mp hdiv_le
  have hgeom : ∀ k : ℕ, w (N + k) ≤ (1 / 2 : ℝ) ^ k * w N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc w (N + (k + 1)) = w ((N + k) + 1) := by ring_nf
        _ ≤ (1 / 2 : ℝ) * w (N + k) := hstep (N + k) (Nat.le_add_right N k)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * w N) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * w N := by rw [pow_succ']; ring
  have hs0 : Summable w :=
    (summable_cellMomentSum 0 hap.le x (v := v)).congr fun n ↦ by simp [w]
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * w n :=
    (summable_cellMomentSum 1 hap.le x (v := v)).congr fun n ↦ by simp [w]; ring
  have hs_tail0 : Summable fun k : ℕ ↦ w (N + k) :=
    (summable_nat_add_iff N).mpr hs0 |>.congr fun k ↦ by ring_nf
  have hs_tail1 : Summable fun k : ℕ ↦ ((N + k : ℕ) : ℝ) * w (N + k) :=
    (summable_nat_add_iff N).mpr hs1 |>.congr fun k ↦ by ring_nf
  have hs_geom : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k * w N :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).congr
      fun k ↦ by simp).mul_right (w N)
  have hhead_le : ∑ n ∈ Finset.range N, (n : ℝ) * w n ≤ (N : ℝ) * ∑ n ∈ Finset.range N, w n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).le
    exact mul_le_mul_of_nonneg_right hnN (hw_pos n).le
  have htail_le : ∑' k : ℕ, ((N + k : ℕ) : ℝ) * w (N + k) ≤
      (N : ℝ) * (∑' k : ℕ, w (N + k)) + 2 * w N := by
    have hpt : ∀ k : ℕ, ((N + k : ℕ) : ℝ) * w (N + k) ≤
        (N : ℝ) * w (N + k) + (k : ℝ) * (1 / 2 : ℝ) ^ k * w N := fun k ↦ by
      push_cast
      rw [add_mul]
      linarith [mul_le_mul_of_nonneg_left (hgeom k) (Nat.cast_nonneg k)]
    calc ∑' k : ℕ, ((N + k : ℕ) : ℝ) * w (N + k)
        ≤ ∑' k : ℕ, ((N : ℝ) * w (N + k) + (k : ℝ) * (1 / 2 : ℝ) ^ k * w N) :=
          hs_tail1.tsum_le_tsum hpt ((hs_tail0.mul_left (N : ℝ)).add hs_geom)
      _ = (N : ℝ) * (∑' k : ℕ, w (N + k)) +
            (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) * w N := by
          rw [Summable.tsum_add (hs_tail0.mul_left _) hs_geom, tsum_mul_left, tsum_mul_right]
      _ = (N : ℝ) * (∑' k : ℕ, w (N + k)) + 2 * w N := by rw [tsum_nat_mul_half_pow]
  have hsum1_eq : cellMomentSum 1 a v x p =
      (∑ n ∈ Finset.range N, (n : ℝ) * w n) + ∑' k : ℕ, ((N + k : ℕ) : ℝ) * w (N + k) := by
    have h1_tsum : cellMomentSum 1 a v x p = ∑' n : ℕ, (n : ℝ) * w n := by
      rw [cellMomentSum_def]
      exact tsum_congr fun n ↦ by simp [w]; ring
    rw [h1_tsum, ← hs1.sum_add_tsum_nat_add N]
    exact congr_arg₂ (· + ·) rfl (tsum_congr fun k ↦ by ring_nf)
  have hsum0_eq : cellMomentSum 0 a v x p =
      (∑ n ∈ Finset.range N, w n) + ∑' k : ℕ, w (N + k) := by
    have h0_tsum : cellMomentSum 0 a v x p = ∑' n : ℕ, w n := by
      rw [cellMomentSum_def]
      exact tsum_congr fun n ↦ by simp [w]
    rw [h0_tsum, ← hs0.sum_add_tsum_nat_add N]
    exact congr_arg₂ (· + ·) rfl (tsum_congr fun k ↦ by ring_nf)
  have hwN_le : w N ≤ cellMomentSum 0 a v x p := by
    simpa [cellMomentSum_def, w] using hs0.le_tsum N fun n _ ↦ (hw_pos n).le
  have hnum_le : cellMomentSum 1 a v x p ≤ ((N : ℝ) + 2) * cellMomentSum 0 a v x p := by
    rw [hsum1_eq, hsum0_eq]
    linarith
  have hKpos : 0 < cellMomentSum 0 a v x p :=
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv.le hap.le x)
  have hphi_le : phi₁ a v x p ≤ (N : ℝ) + 2 := by
    rw [phi₁_def, div_le_iff₀ hKpos]
    exact hnum_le
  linarith

/-- Right-tail divergence `x - p * phi₁ a v x p → +∞` as `x → +∞` for `1 < a`, `0 < v`,
`0 < p`. -/
theorem tendsto_sub_mul_phi₁_atTop {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p) :
    Tendsto (fun x ↦ x - p * phi₁ a v x p) atTop atTop := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hle : ∀ x ≥ (0 : ℝ), ((a - 1) / a) * x - p * (2 * v + 3) ≤ x - p * phi₁ a v x p := by
    intro x hx
    have hphi := phi₁_le_linear ha0 hv hp hx
    have h1 : p * phi₁ a v x p ≤ p * (x / (a * p) + 2 * v + 3) :=
      mul_le_mul_of_nonneg_left hphi hp.le
    have h2 : p * (x / (a * p) + 2 * v + 3) = x / a + p * (2 * v + 3) := by
      field_simp [ha0.ne', hp.ne']; ring
    have h3 : x - (x / a + p * (2 * v + 3)) = ((a - 1) / a) * x - p * (2 * v + 3) := by
      field_simp [ha0.ne']; ring
    linarith
  have hc : 0 < (a - 1) / a := div_pos (sub_pos.mpr ha) ha0
  have hlin : Tendsto (fun x : ℝ ↦ ((a - 1) / a) * x - p * (2 * v + 3)) atTop atTop :=
    (tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hle) hlin

/-- Left-tail divergence `x - p * phi₁ a v x p → -∞` as `x → -∞` for `0 ≤ v`,
`0 ≤ a * p`, and any `p : ℝ`. -/
theorem tendsto_sub_mul_phi₁_atBot {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) :
    Tendsto (fun x ↦ x - p * phi₁ a v x p) atBot atBot := by
  have hlim : Tendsto (fun x : ℝ ↦ -(p * phi₁ a v x p)) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_phi₁_atBot hv hap)).neg
  simpa [sub_eq_add_neg] using tendsto_id.atBot_add hlim

/-- Strict monotonicity of `x ↦ x - p * phi₁ a v x p` when `1 < a`, `0 < v`, `0 < p`,
and `p ≤ (a - 1) / a`. -/
theorem strictMono_sub_mul_phi₁_of_le_sub {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (hpa : p ≤ (a - 1) / a) : StrictMono (fun x ↦ x - p * phi₁ a v x p) := by
  have hap : 0 ≤ a * p := (mul_pos (lt_trans zero_lt_one ha) hp).le
  refine strictMono_of_hasDerivAt_pos (f' := fun x ↦ 1 - p * phi₂ a v x p) (fun x ↦ ?_)
    (fun x ↦ ?_)
  · exact (hasDerivAt_id x).sub ((hasDerivAt_phi₁ hv.le hap x).const_mul p)
  · exact sub_pos.mpr (mul_phi₂_lt_one_of_le_sub ha hv hp hpa x)

/-- Bijectivity of `x ↦ x - p * phi₁ a v x p` on `ℝ` when `1 < a`, `0 < v`, `0 < p`,
and `p ≤ (a - 1) / a`. -/
theorem bijective_sub_mul_phi₁_of_le_sub {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (hpa : p ≤ (a - 1) / a) : Function.Bijective (fun x ↦ x - p * phi₁ a v x p) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hap : 0 ≤ a * p := (mul_pos ha0 hp).le
  have hcont : Continuous fun x : ℝ ↦ x - p * phi₁ a v x p :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hasDerivAt_id x).sub ((hasDerivAt_phi₁ hv.le hap x).const_mul p)).continuousAt
  refine ⟨(strictMono_sub_mul_phi₁_of_le_sub ha hv hp hpa).injective, ?_⟩
  exact hcont.surjective (tendsto_sub_mul_phi₁_atTop ha hv hp)
    (tendsto_sub_mul_phi₁_atBot hv.le hap)

/-! ### 5. Supercritical lower bound at `x = a * p / 2` -/

/-- Upper bound `(cellMomentSum 0 a v (a * p / 2) p) ^ 2 ≤ exp (2 * v)` for `0 ≤ v`,
`0 ≤ a * p`. -/
theorem cellMomentSum_zero_half_le_exp {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) :
    cellMomentSum 0 a v (a * p / 2) p ^ 2 ≤ Real.exp (2 * v) := by
  have hsum_le : cellMomentSum 0 a v (a * p / 2) p ≤ Real.exp v := by
    rw [cellMomentSum_def, ← tsum_pow_zero_div_factorial v]
    refine (summable_cellMomentSum 0 hap (a * p / 2)).tsum_le_tsum (fun n ↦ ?_)
      (summable_poissonMoment 0 v)
    have hexp_le : Real.exp ((a * p / 2) * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | n
        · simp
        · exact mul_nonneg (Nat.cast_nonneg _) (by simp)
      nlinarith
    have hc : 0 ≤ (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) := by positivity
    calc (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) *
          Real.exp ((a * p / 2) * n - (a * p / 2) * (n : ℝ) ^ 2)
        ≤ (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le hc
      _ = (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) := mul_one _
  have hnn : 0 ≤ cellMomentSum 0 a v (a * p / 2) p :=
    (zero_le_one.trans (one_le_cellMomentSum_zero hv hap (a * p / 2)))
  have hsq : cellMomentSum 0 a v (a * p / 2) p ^ 2 ≤ Real.exp v ^ 2 := by nlinarith
  simpa [← Real.exp_nat_mul] using hsq

/-- Strict upper bound `(cellMomentSum 0 a v (a * p / 2) p) ^ 2 < exp (2 * v)` for `0 < a`,
`0 < v`, `0 < p`. -/
theorem cellMomentSum_zero_half_lt_exp {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    cellMomentSum 0 a v (a * p / 2) p ^ 2 < Real.exp (2 * v) := by
  have hap : 0 < a * p := mul_pos ha hp
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) *
    Real.exp ((a * p / 2) * n - (a * p / 2) * (n : ℝ) ^ 2)
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ)
  have hf_sum : Summable f := summable_cellMomentSum 0 hap.le (a * p / 2)
  have hg_sum : Summable g := summable_poissonMoment 0 v
  have hle : ∀ n : ℕ, f n ≤ g n := fun n ↦ by
    have hexp_le : Real.exp ((a * p / 2) * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | n
        · simp
        · exact mul_nonneg (Nat.cast_nonneg _) (by simp)
      nlinarith
    have hc : 0 ≤ (n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) := by positivity
    simpa [f, g] using mul_le_mul_of_nonneg_left hexp_le hc
  have hlt2 : f 2 < g 2 := by
    have hexp2 : Real.exp ((a * p / 2) * ((2 : ℕ) : ℝ) - (a * p / 2) * ((2 : ℕ) : ℝ) ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      push_cast
      linarith
    have hc2 : 0 < ((2 : ℕ) : ℝ) ^ 0 * v ^ 2 / ((2 : ℕ).factorial : ℝ) := by positivity
    simpa [f, g] using mul_lt_mul_of_pos_left hexp2 hc2
  have hf_split := hf_sum.sum_add_tsum_nat_add 3
  have hg_split := hg_sum.sum_add_tsum_nat_add 3
  have htail : ∑' k : ℕ, f (k + 3) ≤ ∑' k : ℕ, g (k + 3) :=
    ((summable_nat_add_iff 3).mpr hf_sum).tsum_le_tsum (fun k ↦ hle (k + 3))
      ((summable_nat_add_iff 3).mpr hg_sum)
  have hhead : ∑ n ∈ Finset.range 3, f n < ∑ n ∈ Finset.range 3, g n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith [hle 0, hle 1, hlt2]
  have hsum_lt : cellMomentSum 0 a v (a * p / 2) p < Real.exp v := by
    rw [cellMomentSum_def, ← tsum_pow_zero_div_factorial v]
    change (∑' n, f n) < ∑' n, g n
    rw [← hf_split, ← hg_split]
    linarith
  have hnn : 0 ≤ cellMomentSum 0 a v (a * p / 2) p :=
    zero_le_one.trans (one_le_cellMomentSum_zero hv.le hap.le (a * p / 2))
  have hsq : cellMomentSum 0 a v (a * p / 2) p ^ 2 < Real.exp v ^ 2 := by nlinarith
  simpa [← Real.exp_nat_mul] using hsq

/-- Lower bound `p * v * exp (-2 * v) ≤ p * phi₂ a v (a * p / 2) p` for `0 ≤ v`, `0 ≤ p`,
`0 ≤ a * p`. -/
theorem mul_phi₂_half_ge {a v p : ℝ} (hv : 0 ≤ v) (hp : 0 ≤ p) (hap : 0 ≤ a * p) :
    p * v * Real.exp (-2 * v) ≤ p * phi₂ a v (a * p / 2) p := by
  let d : ℕ × ℕ → ℝ := fun q ↦
    v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
      Real.exp ((a * p / 2) * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))
  have hd_sum : Summable d := summable_doubleTermAux hap (a * p / 2)
  have hd_pair : 2 * v ≤ ∑' q, d q := by
    have hsub := hd_sum.sum_le_tsum {(1, 0), (0, 1)} fun q _ ↦ by dsimp [d]; positivity
    have hne : ((1, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
    have hval : ∑ q ∈ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)), d q = 2 * v := by
      rw [Finset.sum_pair hne]
      simp [d]
      ring
    linarith
  have hKpos : 0 < cellMomentSum 0 a v (a * p / 2) p :=
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap (a * p / 2))
  have hKsq_le : cellMomentSum 0 a v (a * p / 2) p ^ 2 ≤ Real.exp (2 * v) :=
    cellMomentSum_zero_half_le_exp hv hap
  have hphi_ge : v * Real.exp (-2 * v) ≤ phi₂ a v (a * p / 2) p := by
    rw [phi₂_eq_doubleSum hv hap (a * p / 2)]
    have h1 : v * Real.exp (-2 * v) ≤ v / cellMomentSum 0 a v (a * p / 2) p ^ 2 := by
      rw [show (-2 : ℝ) * v = -(2 * v) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hv (sq_pos_of_pos hKpos) hKsq_le
    have h2 : v / cellMomentSum 0 a v (a * p / 2) p ^ 2 ≤
        1 / (2 * cellMomentSum 0 a v (a * p / 2) p ^ 2) * ∑' q, d q := by
      calc v / cellMomentSum 0 a v (a * p / 2) p ^ 2
          = 1 / (2 * cellMomentSum 0 a v (a * p / 2) p ^ 2) * (2 * v) := by
            field_simp [hKpos.ne']
        _ ≤ 1 / (2 * cellMomentSum 0 a v (a * p / 2) p ^ 2) * ∑' q, d q :=
            mul_le_mul_of_nonneg_left hd_pair (by positivity)
    exact h1.trans h2
  calc p * v * Real.exp (-2 * v) = p * (v * Real.exp (-2 * v)) := by ring
    _ ≤ p * phi₂ a v (a * p / 2) p := mul_le_mul_of_nonneg_left hphi_ge hp

/-- Strict lower bound `p * v * exp (-2 * v) < p * phi₂ a v (a * p / 2) p` for `0 < a`, `0 < v`,
`0 < p`. -/
theorem mul_phi₂_half_gt {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    p * v * Real.exp (-2 * v) < p * phi₂ a v (a * p / 2) p := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  let d : ℕ × ℕ → ℝ := fun q ↦
    v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
      Real.exp ((a * p / 2) * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))
  have hd_sum : Summable d := summable_doubleTermAux hap (a * p / 2)
  have hd_pair : 2 * v ≤ ∑' q, d q := by
    have hsub := hd_sum.sum_le_tsum {(1, 0), (0, 1)} fun q _ ↦ by dsimp [d]; positivity
    have hne : ((1, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
    have hval : ∑ q ∈ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)), d q = 2 * v := by
      rw [Finset.sum_pair hne]
      simp [d]
      ring
    linarith
  have hKpos : 0 < cellMomentSum 0 a v (a * p / 2) p :=
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv.le hap (a * p / 2))
  have hKsq_lt : cellMomentSum 0 a v (a * p / 2) p ^ 2 < Real.exp (2 * v) :=
    cellMomentSum_zero_half_lt_exp ha hv hp
  have hphi_gt : v * Real.exp (-2 * v) < phi₂ a v (a * p / 2) p := by
    rw [phi₂_eq_doubleSum hv.le hap (a * p / 2)]
    have h1 : v * Real.exp (-2 * v) < v / cellMomentSum 0 a v (a * p / 2) p ^ 2 := by
      rw [show (-2 : ℝ) * v = -(2 * v) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_lt_div_of_pos_left hv (sq_pos_of_pos hKpos) hKsq_lt
    have h2 : v / cellMomentSum 0 a v (a * p / 2) p ^ 2 ≤
        1 / (2 * cellMomentSum 0 a v (a * p / 2) p ^ 2) * ∑' q, d q := by
      calc v / cellMomentSum 0 a v (a * p / 2) p ^ 2
          = 1 / (2 * cellMomentSum 0 a v (a * p / 2) p ^ 2) * (2 * v) := by
            field_simp [hKpos.ne']
        _ ≤ 1 / (2 * cellMomentSum 0 a v (a * p / 2) p ^ 2) * ∑' q, d q :=
            mul_le_mul_of_nonneg_left hd_pair (by positivity)
    exact lt_of_lt_of_le h1 h2
  calc p * v * Real.exp (-2 * v) = p * (v * Real.exp (-2 * v)) := by ring
    _ < p * phi₂ a v (a * p / 2) p := mul_lt_mul_of_pos_left hphi_gt hp

/-- Supercritical threshold: `1 < p * phi₂ a v (a * p / 2) p` whenever `0 < a`, `0 < v`, and
`v⁻¹ * exp (2 * v) ≤ p`. -/
theorem one_lt_mul_phi₂_half_of_ge {a v p : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hpv : v⁻¹ * Real.exp (2 * v) ≤ p) : 1 < p * phi₂ a v (a * p / 2) p := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hpv
  have h1 : 1 ≤ p * v * Real.exp (-2 * v) := by
    have hpos : 0 < v * Real.exp (-2 * v) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpv hpos.le
    have hid : (v⁻¹ * Real.exp (2 * v)) * (v * Real.exp (-2 * v)) = 1 := by
      rw [mul_assoc, mul_left_comm (Real.exp (2 * v)) v, ← Real.exp_add]
      simp [hv.ne']
    linarith
  exact lt_of_le_of_lt h1 (mul_phi₂_half_gt ha hv hp)

/-! ### 6. Counterexample to the unrepaired right-tail bound -/

/-- Counterexample showing that `p * phi₂ a v x p` exceeds `1` (and hence fails `≤ 1 / a`) at
arbitrarily large `x` when `a = 2`, `v = 1`, `p = 10`. -/
theorem exists_arbitrarily_large_x_mul_phi₂_gt_one :
    ∀ R : ℝ, ∃ x ≥ R,
      1 < (10 : ℝ) * phi₂ 2 1 x 10 ∧ ¬ ((10 : ℝ) * phi₂ 2 1 x 10 ≤ 1 / (2 : ℝ)) := by
  intro R
  let N : ℕ := max (Nat.ceil R) 1
  have hN_ge1 : 1 ≤ N := le_max_right _ _
  have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_left (Nat.ceil R) 1)
  let x : ℝ := 20 * (N : ℝ) + 10 + Real.log ((N : ℝ) + 1)
  have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    linarith
  have hxR : R ≤ x := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    dsimp [x]
    linarith
  let w : ℕ → ℝ := fun n ↦
    (1 : ℝ) ^ n / (n.factorial : ℝ) * Real.exp (x * n - (2 * 10 / 2 : ℝ) * (n : ℝ) ^ 2)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by dsimp [w]; positivity
  have hratio : ∀ n : ℕ, w (n + 1) / w n =
      (((N : ℝ) + 1) / ((n : ℝ) + 1)) * Real.exp (20 * ((N : ℝ) - (n : ℝ))) := by
    intro n
    have hn_pos : (n.factorial : ℝ) ≠ 0 := by positivity
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hexp : Real.exp (x * ((n + 1 : ℕ) : ℝ) - (2 * 10 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) /
          Real.exp (x * n - (2 * 10 / 2 : ℝ) * (n : ℝ) ^ 2) =
        ((N : ℝ) + 1) * Real.exp (20 * ((N : ℝ) - (n : ℝ))) := by
      rw [← Real.exp_sub]
      have harg : x * ((n + 1 : ℕ) : ℝ) - (2 * 10 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 -
            (x * n - (2 * 10 / 2 : ℝ) * (n : ℝ) ^ 2) =
          Real.log ((N : ℝ) + 1) + 20 * ((N : ℝ) - (n : ℝ)) := by
        dsimp [x]; push_cast; ring
      rw [harg, Real.exp_add, Real.exp_log hN1_pos]
    dsimp [w]
    rw [← div_mul_div_comm, ← Nat.cast_succ, hexp, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [hn_pos]
  have hw_succ : w (N + 1) = w N := by
    have h1 := hratio N
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one,
      div_self (by positivity : (N : ℝ) + 1 ≠ 0)] at h1
    exact (div_eq_one_iff_eq (hw_pos N).ne').mp h1
  have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 4 := by
    have h21 : (4 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    rw [Real.exp_neg]
    exact ((inv_le_inv₀ (Real.exp_pos 20) (by norm_num)).mpr h21).trans (by norm_num)
  have hright_step : ∀ m : ℕ, N + 1 ≤ m → w (m + 1) ≤ (1 / 4 : ℝ) * w m := by
    intro m hm
    have hm_real : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : ((N : ℝ) + 1) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : Real.exp (20 * ((N : ℝ) - (m : ℝ))) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (by linarith)).trans hexp20
    have hdiv : w (m + 1) / w m ≤ 1 / 4 := by
      rw [hratio m]
      calc (((N : ℝ) + 1) / ((m : ℝ) + 1)) * Real.exp (20 * ((N : ℝ) - (m : ℝ)))
          ≤ 1 * (1 / 4) := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 / 4 := one_mul _
    exact (div_le_iff₀ (hw_pos m)).mp hdiv
  have hright : ∀ k : ℕ, w (N + 1 + k) ≤ (1 / 4 : ℝ) ^ k * w N := by
    intro k
    induction k with
    | zero => simpa using hw_succ.le
    | succ k ih =>
      calc w (N + 1 + (k + 1)) = w ((N + 1 + k) + 1) := by ring_nf
        _ ≤ (1 / 4 : ℝ) * w (N + 1 + k) := hright_step (N + 1 + k) (by omega)
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * w N) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (k + 1) * w N := by rw [pow_succ']; ring
  have hleft_step : ∀ m : ℕ, m + 1 ≤ N → w m ≤ (1 / 4 : ℝ) * w (m + 1) := by
    intro m hm
    have hm_real : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
    have hdiv_eq : w m / w (m + 1) =
        (((m : ℝ) + 1) / ((N : ℝ) + 1)) * Real.exp (-20 * ((N : ℝ) - (m : ℝ))) := by
      rw [← inv_div (w (m + 1)), hratio m, mul_inv, inv_div, ← Real.exp_neg]
      congr 2; ring
    have h1 : ((m : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : Real.exp (-20 * ((N : ℝ) - (m : ℝ))) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (by linarith)).trans hexp20
    have hdiv : w m / w (m + 1) ≤ 1 / 4 := by
      rw [hdiv_eq]
      calc (((m : ℝ) + 1) / ((N : ℝ) + 1)) * Real.exp (-20 * ((N : ℝ) - (m : ℝ)))
          ≤ 1 * (1 / 4) := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 / 4 := one_mul _
    exact (div_le_iff₀ (hw_pos (m + 1))).mp hdiv
  have hleft : ∀ k : ℕ, k ≤ N → w (N - k) ≤ (1 / 4 : ℝ) ^ k * w N := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : N - (k + 1) + 1 = N - k := by omega
      calc w (N - (k + 1)) ≤ (1 / 4 : ℝ) * w (N - (k + 1) + 1) :=
            hleft_step (N - (k + 1)) (by omega)
        _ = (1 / 4 : ℝ) * w (N - k) := by rw [hk1]
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * w N) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (k + 1) * w N := by rw [pow_succ']; ring
  have hs0 : Summable w :=
    (summable_cellMomentSum 0 (a := 2) (v := 1) (p := 10) (by norm_num) x).congr fun n ↦ by
      simp only [w]; norm_num
  have hs_geom : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_sum : ∑' k : ℕ, (1 / 4 : ℝ) ^ k = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hleft_sum : ∑ n ∈ Finset.range (N + 1), w n ≤ (4 / 3 : ℝ) * w N := by
    rw [← Finset.sum_range_reflect w (N + 1)]
    have hle1 : ∑ k ∈ Finset.range (N + 1), w (N + 1 - 1 - k) ≤
        ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k * w N := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simpa only [Nat.add_sub_cancel] using hleft k hk'
    have hle2 : ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k * w N ≤ (4 / 3 : ℝ) * w N := by
      rw [← Finset.sum_mul]
      have hts := hs_geom.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity
      rw [hgeom_sum] at hts
      exact mul_le_mul_of_nonneg_right hts (hw_pos N).le
    exact hle1.trans hle2
  have hright_sum : ∑' k : ℕ, w (N + 1 + k) ≤ (4 / 3 : ℝ) * w N := by
    have hs_r : Summable fun k : ℕ ↦ w (N + 1 + k) :=
      ((summable_nat_add_iff (N + 1)).mpr hs0).congr fun k ↦ by ring_nf
    calc ∑' k : ℕ, w (N + 1 + k)
        ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k * w N :=
          hs_r.tsum_le_tsum hright (hs_geom.mul_right (w N))
      _ = (∑' k : ℕ, (1 / 4 : ℝ) ^ k) * w N := tsum_mul_right
      _ = (4 / 3 : ℝ) * w N := by rw [hgeom_sum]
  have hZ_lt : cellMomentSum 0 2 1 x 10 < 3 * w N := by
    have hZ_tsum : cellMomentSum 0 2 1 x 10 = ∑' n : ℕ, w n := by
      rw [cellMomentSum_def]
      exact tsum_congr fun n ↦ by simp only [w]; norm_num
    have hsplit : cellMomentSum 0 2 1 x 10 =
        (∑ n ∈ Finset.range (N + 1), w n) + ∑' k : ℕ, w (N + 1 + k) := by
      rw [hZ_tsum, ← hs0.sum_add_tsum_nat_add (N + 1)]
      exact congr_arg₂ (· + ·) rfl (tsum_congr fun k ↦ by ring_nf)
    rw [hsplit]
    linarith [hw_pos N]
  have hZ_pos : 0 < cellMomentSum 0 2 1 x 10 :=
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero (by norm_num) (by norm_num) x)
  let d : ℕ × ℕ → ℝ := fun q ↦
    (1 : ℝ) ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
      Real.exp (x * (q.1 + q.2) - ((2 : ℝ) * 10 / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))
  have hd_sum : Summable d := summable_doubleTermAux (by norm_num) x
  have hd_eq : ∀ q : ℕ × ℕ, d q = w q.1 * w q.2 * ((q.1 : ℝ) - q.2) ^ 2 := fun q ↦ by
    have harg : x * ((q.1 : ℝ) + q.2) - (2 : ℝ) * 10 / 2 * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) =
        (x * q.1 - (2 * 10 / 2 : ℝ) * (q.1 : ℝ) ^ 2) +
          (x * q.2 - (2 * 10 / 2 : ℝ) * (q.2 : ℝ) ^ 2) := by ring
    dsimp [d, w]
    rw [harg, Real.exp_add, one_pow]
    simp only [one_pow, one_div]
    ring
  have hd_pair : 2 * w N ^ 2 ≤ ∑' q, d q := by
    have hsub := hd_sum.sum_le_tsum {(N, N + 1), (N + 1, N)} fun q _ ↦ by dsimp [d]; positivity
    have hne : (N, N + 1) ≠ (N + 1, N) := by simp
    have hval : ∑ q ∈ ({(N, N + 1), (N + 1, N)} : Finset (ℕ × ℕ)), d q = 2 * w N ^ 2 := by
      rw [Finset.sum_pair hne, hd_eq, hd_eq, hw_succ]
      push_cast
      ring
    linarith
  have hphi_gt : (1 / 9 : ℝ) < phi₂ 2 1 x 10 := by
    rw [phi₂_eq_doubleSum (by norm_num) (by norm_num) x]
    have h1 : (1 / 9 : ℝ) < (w N / cellMomentSum 0 2 1 x 10) ^ 2 := by
      have hdiv : (1 / 3 : ℝ) < w N / cellMomentSum 0 2 1 x 10 := by
        rw [lt_div_iff₀ hZ_pos]
        linarith
      nlinarith
    have h2 : (w N / cellMomentSum 0 2 1 x 10) ^ 2 ≤
        1 / (2 * cellMomentSum 0 2 1 x 10 ^ 2) * ∑' q, d q := by
      calc (w N / cellMomentSum 0 2 1 x 10) ^ 2
          = 1 / (2 * cellMomentSum 0 2 1 x 10 ^ 2) * (2 * w N ^ 2) := by
            field_simp [hZ_pos.ne']
        _ ≤ 1 / (2 * cellMomentSum 0 2 1 x 10 ^ 2) * ∑' q, d q :=
            mul_le_mul_of_nonneg_left hd_pair (by positivity)
    exact lt_of_lt_of_le h1 h2
  refine ⟨x, hxR, by linarith, by linarith⟩

end Papers.arxiv_1610_01845
