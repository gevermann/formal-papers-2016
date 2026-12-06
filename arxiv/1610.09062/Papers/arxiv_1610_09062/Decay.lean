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
public import Papers.arxiv_1610_09062.MinimalSolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_1610_09062.DecayHelpers
import Papers.arxiv_1610_09062.Nonexistence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fine Infinity Decay Asymptotics, Theorem 1.3, Non-Vacuity, and Counterexample

This module completes the proof of Theorem 1.3 for Huyuan Chen and Feng Zhou,
*"Isolated singularities of positive solutions for Choquard equations in sublinear case"*,
`arXiv:1610.09062`, in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendsto_norm_rpow_mul_of_strictSubcritical`: fine infinity asymptotic Eq. (1.12) (with the
  repaired right-hand side `(∫ y, u y ^ p) ^ (1 / (1 - q))`) for any positive classical punctured
  solution with `u^p ∈ L¹(ℝ^N)` and `tauZero` exterior decay in `IsStrictSubcriticalExistRegime`.
* `theorem_1_3_minimal_singular_sol`: complete Theorem 1.3 combining existence,
  positivity, `L^p` integrability, pole asymptotic Eq. (1.10), repaired fine decay
  Eq. (1.12), exterior `tauZero` bounds, minimality, and emptiness of Eq. (1.13).
* `nonvacuous_strictSubcritical_and_theorem_1_3`: joint non-vacuity witness at
  `N = 3, α = 2, p = 2, q = 1 / 2`.
* `theorem_1_3_erratum_1_8_counterexample`: disproof of literal Eq. (1.12)
  (`‖u_k‖_{L¹}^{p/(1-q)}`) and of the proof-conclusion exponent typo `‖x‖^{N - α}` at
  `N = 3, α = 2, p = 2, q = 1 / 2`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.3 (Proof of Eqs. (1.12) and (1.14) in Theorem 1.3):
  `tendsto_norm_rpow_mul_of_strictSubcritical`.
* Theorem 1.3 (Eqs. (1.11), (1.12), (1.13), (1.14)):
  `theorem_1_3_minimal_singular_sol`.

## Formalization notes

* **Right-hand side `‖u_k‖_{L¹}^{p / (1 - q)}` in Eq. (1.12) and exponent `|x|^{N - α}` at
  lines 1060–1063**: Theorem 1.3 states
  `lim_{|x|→∞} u_k(x) |x|^{(N-α)/(1-q)} = ‖u_k‖_{L¹}^{p/(1-q)}`,
  whereas the proof actually targets `‖u_k^p‖_{L¹}^{1/(1-q)} = (∫ u_k^p)^{1/(1-q)}`. At
  `N = 3, α = 2, p = 2, q = 1 / 2`, we have `(N - α) / (1 - q) = 2 ≤ 3` so `u_k ∉ L¹(ℝ³)`, making
  the totalized Bochner integral `(∫ |u_k|)^4 = 0` while `(∫ u_k^2)^2 > 0`. Moreover, lines
  1060 and 1063 write `|x|^{N - α}` instead of `|x|^{(N - α) / (1 - q)}`; since `N - α = 1 < 2`,
  `u_k(x) ‖x‖^{N - α} → 0 ≠ (∫ u_k^2)^2` (`theorem_1_3_erratum_1_8_counterexample`).
-/

public section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set Topology

section FineDecayAsymptotics

private lemma ae_ne_zeroD {N : ℕ} (hN : 0 < N) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, y ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma unitVecD {N : ℕ} (hN : 0 < N) :
    ∃ e : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 ∧ e ≠ 0 := by
  refine ⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), by simp, ?_⟩
  intro h
  have h1 : ‖(EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

private lemma integral_rpow_pos_of_pos {N : ℕ} (hN : 0 < N) {p : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x)
    (hu_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume) :
    0 < ∫ y : EuclideanSpace ℝ (Fin N), u y ^ p := by
  have hf_nn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p :=
    (ae_ne_zeroD hN).mono fun y hy ↦ Real.rpow_nonneg (hpos y hy).le p
  rw [integral_pos_iff_support_of_nonneg_ae hf_nn hu_int]
  obtain ⟨e, he_norm, _⟩ := unitVecD hN
  have hball_pos : 0 < volume (ball ((2 : ℝ) • e) 1) :=
    Metric.measure_ball_pos volume ((2 : ℝ) • e) zero_lt_one
  refine lt_of_lt_of_le hball_pos (measure_mono fun y hy ↦ ?_)
  have hy_dist : ‖y - (2 : ℝ) • e‖ < 1 := mem_ball_iff_norm.mp hy
  have h2e : ‖(2 : ℝ) • e‖ = 2 := by
    rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hy_pos : 0 < ‖y‖ := by
    have htri := norm_sub_norm_le ((2 : ℝ) • e) y
    rw [norm_sub_rev] at htri
    linarith
  exact Function.mem_support.mpr (Real.rpow_pos_of_pos (hpos y (norm_pos_iff.mp hy_pos)) p).ne'

private lemma tauZero_mul_lt_neg_dimD {N : ℕ} (hN : 3 ≤ N) {α p q : ℝ}
    (hp₀ : 0 < p) (hq₁ : q < 1) (hreg : IsStrictSubcriticalExistRegime N α p q) :
    tauZero N α q * p < -(N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hτ₀ : ((N : ℝ) - α) / (1 - q) ≤ -tauZero N α q := by
    rw [tauZero_def, neg_neg]
    exact le_max_left _ _
  have hqreg : 1 < (1 - α / (N : ℝ)) * p + q :=
    ((isStrictSubcriticalExistRegime_iff N α p q).mp hreg).1
  have h1 : ((N : ℝ) - α) / (N : ℝ) * p = (1 - α / (N : ℝ)) * p := by
    field_simp [hN0.ne']
  have h1' : 1 - q < ((N : ℝ) - α) / (N : ℝ) * p := by linarith
  have h2 : (N : ℝ) * (1 - q) < ((N : ℝ) - α) * p :=
    (mul_lt_mul_of_pos_left h1' hN0).trans_eq (by field_simp [hN0.ne'])
  have h3 : (N : ℝ) < (((N : ℝ) - α) / (1 - q)) * p := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h1q]
    linarith
  linarith [mul_le_mul_of_nonneg_right hτ₀ hp₀.le]

private lemma young_mul_rpow_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) :
    a * b ^ q ≤ (1 - q) * a ^ (1 / (1 - q)) + q * b := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have h := Real.geom_mean_le_arith_mean2_weighted h1q.le hq₀
    (Real.rpow_nonneg ha (1 / (1 - q))) hb (by ring)
  have ha_eq : (a ^ (1 / (1 - q))) ^ (1 - q) = a := by
    rw [← Real.rpow_mul ha, one_div_mul_cancel h1q.ne', Real.rpow_one]
  rwa [ha_eq] at h

private lemma rpow_add_le_mvt {M c r t : ℝ} (hM : 0 < M) (hc : 0 ≤ c) (hr : 1 < r)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ c) :
    (M + t) ^ r ≤ M ^ r + (r * (M + c) ^ (r - 1)) * t := by
  let g : ℝ → ℝ := fun u ↦ (M + u) ^ r
  have hderiv : ∀ u ∈ Icc (0 : ℝ) c, HasDerivAt g (r * (M + u) ^ (r - 1)) u := fun u hu ↦ by
    have hu_pos : 0 < M + u := by linarith [hu.1]
    have hd := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hu_pos.ne')).comp u
      ((hasDerivAt_id u).const_add M)
    simpa only [g, Function.comp_def, id, mul_one] using hd
  have hnorm : ∀ u ∈ Icc (0 : ℝ) c, ‖deriv g u‖ ≤ r * (M + c) ^ (r - 1) := fun u hu ↦ by
    have hu_pos : 0 < M + u := by linarith [hu.1]
    rw [(hderiv u hu).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hu_pos.le _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu_pos.le (by linarith [hu.2]) (by linarith)) (by linarith)
  have hmv := (convex_Icc (0 : ℝ) c).norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (hderiv u hu).differentiableAt) hnorm ⟨le_rfl, hc⟩ ⟨ht₀, ht₁⟩
  simp only [g, add_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₀] at hmv
  linarith [(abs_le.mp hmv).2]

/-- Fine infinity asymptotic in the strict subcritical existence regime: if `3 ≤ N`, `0 < α < N`,
`0 < p`, `0 < q < 1`, `(p, q)` lies in `IsStrictSubcriticalExistRegime N α p q`, and `u` is a
positive classical punctured Choquard solution with `u^p ∈ L¹(ℝ^N)` and exterior decay
`u(x) ≤ C_ext * ‖x‖ ^ tauZero N α q` (`1 ≤ ‖x‖`), then
`u(x) * ‖x‖ ^ ((N - α) / (1 - q)) → (∫ y, u y ^ p) ^ (1 / (1 - q))` along `cocompact`. -/
theorem tendsto_norm_rpow_mul_of_strictSubcritical {N : ℕ} (hN : 3 ≤ N)
    {α p q : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hreg : IsStrictSubcriticalExistRegime N α p q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x)
    (hu_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume)
    {C_ext : ℝ}
    (h_ext : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → u x ≤ C_ext * ‖x‖ ^ tauZero N α q) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u x * ‖x‖ ^ (((N : ℝ) - α) / (1 - q)))
      (cocompact (EuclideanSpace ℝ (Fin N)))
      (𝓝 ((∫ y : EuclideanSpace ℝ (Fin N), u y ^ p) ^ (1 / (1 - q)))) := by
  have hNpos : 0 < N := by omega
  have h1N : 1 ≤ N := by omega
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  set s : ℝ := (N : ℝ) - α
  have hs : 0 < s := sub_pos.mpr hαN
  set σ : ℝ := s / (1 - q)
  have hσ : 0 < σ := div_pos hs h1q
  set r_exp : ℝ := 1 / (1 - q)
  have hr_exp_pos : 0 < r_exp := div_pos zero_lt_one h1q
  have hr_exp_gt1 : 1 < r_exp := (one_lt_div h1q).mpr (by linarith)
  obtain ⟨e₀, he₀_norm, he₀_ne⟩ := unitVecD hNpos
  have hC_ext_pos : 0 < C_ext := by
    have h1 := h_ext e₀ (by rw [he₀_norm])
    have h2 : 0 < u e₀ := hpos e₀ he₀_ne
    rw [he₀_norm, Real.one_rpow, mul_one] at h1
    linarith
  set β : ℝ := -tauZero N α q * p
  have hβ : (N : ℝ) < β := by
    have := tauZero_mul_lt_neg_dimD hN hp₀ hq₁ hreg
    dsimp only [β]
    linarith
  have hf_nn : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u y ^ p :=
    (ae_ne_zeroD hNpos).mono fun y hy ↦ Real.rpow_nonneg (hpos y hy).le p
  set M_p : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), u y ^ p
  have hM_p_pos : 0 < M_p := integral_rpow_pos_of_pos hNpos hpos hu_int
  have hf_far : ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
      u x ^ p ≤ C_ext ^ p * ‖x‖ ^ (-β) := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have h1 : u x ^ p ≤ (C_ext * ‖x‖ ^ tauZero N α q) ^ p :=
      Real.rpow_le_rpow (hpos x hx_ne).le (h_ext x hx.le) hp₀.le
    rwa [Real.mul_rpow hC_ext_pos.le (Real.rpow_nonneg hx_pos.le _),
      ← Real.rpow_mul hx_pos.le,
      show tauZero N α q * p = -β by dsimp only [β]; ring] at h1
  obtain ⟨R, hR_ge1, c₁₀, hc₁₀, hriesz_exp⟩ := rieszPotentialReal_sub_integral_norm_rpow_le
    hN hα₀ hαN hβ zero_lt_one (Real.rpow_nonneg hC_ext_pos.le p) hf_nn hu_int hf_far
  have hR_ge : 1 ≤ R := by simpa only [max_self] using hR_ge1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  set γ : ℝ := (β - (N : ℝ)) / (1 + β - (N : ℝ))
  have hγ : 0 < γ := div_pos (sub_pos.mpr hβ) (by linarith)
  have hu_cd_ge : ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → ContDiffAt ℝ 2 u x := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR_pos hx)
    exact (hu.contDiffOn x (mem_compl_singleton_iff.mpr hx0)).contDiffAt
      (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hx0))
  have hu_cont : ContinuousOn u {x | R ≤ ‖x‖} := fun x hx ↦
    (hu_cd_ge x hx).continuousAt.continuousWithinAt
  have hu_cd : ∀ x : EuclideanSpace ℝ (Fin N), R < ‖x‖ → ContDiffAt ℝ 2 u x := fun x hx ↦
    hu_cd_ge x hx.le
  -- Step 1: Lower bound via `w = u ^ (1 - q)` and exterior Helmholtz comparison.
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ (1 - q)
  have hw_cd : ∀ x : EuclideanSpace ℝ (Fin N), R < ‖x‖ → ContDiffAt ℝ 2 w x := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_trans hR_pos hx)
    exact (laplacian_rpow_one_sub_le hq₀.le hq₁ (hu_cd x hx) (hpos x hx0)).1
  have hw_cont : ContinuousOn w {x | R ≤ ‖x‖} := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR_pos hx)
    exact ((laplacian_rpow_one_sub_le hq₀.le hq₁ (hu_cd_ge x hx)
      (hpos x hx0)).1).continuousAt.continuousWithinAt
  have hw_tend : Tendsto w (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ t ^ (1 - q)) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow h1q.ne'] using
        (Real.continuous_rpow_const h1q.le).continuousAt (x := (0 : ℝ)) |>.tendsto
    exact hc.comp hu.tendsto_zero
  have hw_ineq : ∀ x : EuclideanSpace ℝ (Fin N), R < ‖x‖ →
      ((1 - q) * M_p) * ‖x‖ ^ (-s) - ((1 - q) * c₁₀) * ‖x‖ ^ (-(s + γ)) ≤
        -Δ w x + (1 - q) * w x := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_trans hR_pos hx)
    have hexp := (abs_le.mp (hriesz_exp x hx.le).2).1
    have hlow_I : M_p * ‖x‖ ^ (-s) - c₁₀ * ‖x‖ ^ (-(s + γ)) ≤
        rieszPotentialReal α (fun y ↦ u y ^ p) x := by
      rw [show -s = α - (N : ℝ) by simp only [s]; ring,
        show -(s + γ) = -((N : ℝ) - α + γ) by simp only [s, γ]]
      linarith
    have hlin := rieszPotential_le_helmholtz_rpow_one_sub hq₀.le hq₁ hu hpos hx0
    have hmul := mul_le_mul_of_nonneg_left hlow_I h1q.le
    dsimp only [w] at hlin ⊢
    linarith
  have hliminf_w := liminf_norm_rpow_mul_of_exterior_helmholtz_ge h1N h1q hs
    (lt_add_of_pos_right s hγ) hR_pos (mul_nonneg h1q.le hc₁₀.le) hw_cont hw_cd hw_ineq hw_tend
  have hstep1 : ∀ δ > 0, ∃ R₁ ≥ R, ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ →
      M_p ^ r_exp - δ < u x * ‖x‖ ^ σ := by
    intro δ hδ
    let g_inv : ℝ → ℝ := fun t ↦ (max t 0) ^ r_exp
    have hg_cont : ContinuousAt g_inv M_p :=
      ((Real.continuous_rpow_const hr_exp_pos.le).comp
        (continuous_id.max continuous_const)).continuousAt
    obtain ⟨ε, hε, hε_ball⟩ := Metric.continuousAt_iff.mp hg_cont δ hδ
    obtain ⟨R₁, hR₁, hR₁_bd⟩ := hliminf_w (ε / 2) (half_pos hε)
    refine ⟨R₁, hR₁, fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos (hR₁.trans hx)
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hlow_w : M_p - ε / 2 ≤ w x * ‖x‖ ^ s := by
      have h := hR₁_bd x hx
      rwa [mul_div_cancel_left₀ M_p h1q.ne'] at h
    have hus_nn : 0 ≤ u x * ‖x‖ ^ σ :=
      mul_nonneg (hpos x hx0).le (Real.rpow_nonneg hx_pos.le _)
    have hw_mul_eq : w x * ‖x‖ ^ s = (u x * ‖x‖ ^ σ) ^ (1 - q) := by
      rw [Real.mul_rpow (hpos x hx0).le (Real.rpow_nonneg hx_pos.le _),
        ← Real.rpow_mul hx_pos.le, show σ * (1 - q) = s by simp only [σ]; field_simp [h1q.ne']]
    rw [hw_mul_eq] at hlow_w
    have hmax_le : max (M_p - ε / 2) 0 ≤ (u x * ‖x‖ ^ σ) ^ (1 - q) :=
      max_le hlow_w (Real.rpow_nonneg hus_nn _)
    have hrpow_mono := Real.rpow_le_rpow (le_max_right _ _) hmax_le hr_exp_pos.le
    have hpow_back : ((u x * ‖x‖ ^ σ) ^ (1 - q)) ^ r_exp = u x * ‖x‖ ^ σ := by
      rw [← Real.rpow_mul hus_nn,
        show (1 - q) * r_exp = 1 by simp only [r_exp]; field_simp [h1q.ne'], Real.rpow_one]
    rw [hpow_back] at hrpow_mono
    have hclose : |g_inv (M_p - ε / 2) - g_inv M_p| < δ := by
      simpa only [Real.dist_eq] using hε_ball (by
        rw [Real.dist_eq, show M_p - ε / 2 - M_p = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]
        linarith)
    have hg_Mp : g_inv M_p = M_p ^ r_exp := by simp [g_inv, max_eq_left hM_p_pos.le]
    rw [hg_Mp] at hclose
    have hlt := (abs_lt.mp hclose).1
    dsimp only [g_inv] at hlt
    linarith
  -- Step 2: Upper bound via Young's inequality, MVT, and exterior Helmholtz comparison.
  set K_mvt : ℝ := r_exp * (M_p + c₁₀) ^ (r_exp - 1)
  have hK_mvt_nn : 0 ≤ K_mvt := by positivity
  have hu_ineq : ∀ x : EuclideanSpace ℝ (Fin N), R < ‖x‖ →
      -Δ u x + (1 - q) * u x ≤
        ((1 - q) * M_p ^ r_exp) * ‖x‖ ^ (-σ) +
          ((1 - q) * (K_mvt * c₁₀)) * ‖x‖ ^ (-(σ + γ)) := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := lt_trans hR_pos hx
    have hx_ge1 : 1 ≤ ‖x‖ := hR_ge.trans hx.le
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
    set I_val : ℝ := rieszPotentialReal α (fun y ↦ u y ^ p) x
    have hI_nn : 0 ≤ I_val := rieszPotentialReal_nonneg_of_ae hf_nn
    have hyoung : -Δ u x + (1 - q) * u x ≤ (1 - q) * I_val ^ r_exp := by
      have hy := young_mul_rpow_le hI_nn (hpos x hx0).le hq₀.le hq₁
      have heq := hu.eq hx0
      dsimp only [I_val] at hy ⊢
      linarith
    have hI_upper : I_val ≤ ‖x‖ ^ (-s) * (M_p + c₁₀ * ‖x‖ ^ (-γ)) := by
      have hexp := (abs_le.mp (hriesz_exp x hx.le).2).2
      have hpow_split : ‖x‖ ^ (-((N : ℝ) - α + γ)) = ‖x‖ ^ (-s) * ‖x‖ ^ (-γ) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        simp only [s]
        ring
      have hs_eq : α - (N : ℝ) = -s := by simp only [s]; ring
      rw [hpow_split, hs_eq] at hexp
      have h1 : I_val ≤ M_p * ‖x‖ ^ (-s) + c₁₀ * (‖x‖ ^ (-s) * ‖x‖ ^ (-γ)) := by
        dsimp only [I_val]; linarith
      linarith
    set t : ℝ := c₁₀ * ‖x‖ ^ (-γ)
    have ht₀ : 0 ≤ t := mul_nonneg hc₁₀.le (Real.rpow_nonneg hx_pos.le _)
    have ht₁ : t ≤ c₁₀ := by
      have hpow1 : ‖x‖ ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by linarith)
      calc t = c₁₀ * ‖x‖ ^ (-γ) := rfl
        _ ≤ c₁₀ * 1 := mul_le_mul_of_nonneg_left hpow1 hc₁₀.le
        _ = c₁₀ := mul_one _
    have hI_rpow : I_val ^ r_exp ≤ ‖x‖ ^ (-σ) * (M_p + t) ^ r_exp := by
      have h1 := Real.rpow_le_rpow hI_nn hI_upper hr_exp_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) (by linarith),
        ← Real.rpow_mul hx_pos.le,
        show -s * r_exp = -σ by simp only [σ, r_exp]; ring] at h1
      exact h1
    have hmvt := rpow_add_le_mvt hM_p_pos hc₁₀.le hr_exp_gt1 ht₀ ht₁
    have hpow_σγ : ‖x‖ ^ (-σ) * ‖x‖ ^ (-γ) = ‖x‖ ^ (-(σ + γ)) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      ring
    have hI_bd : I_val ^ r_exp ≤
        M_p ^ r_exp * ‖x‖ ^ (-σ) + (K_mvt * c₁₀) * ‖x‖ ^ (-(σ + γ)) := by
      calc I_val ^ r_exp ≤ ‖x‖ ^ (-σ) * (M_p + t) ^ r_exp := hI_rpow
        _ ≤ ‖x‖ ^ (-σ) * (M_p ^ r_exp + K_mvt * t) :=
            mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg hx_pos.le _)
        _ = M_p ^ r_exp * ‖x‖ ^ (-σ) + (K_mvt * c₁₀) * (‖x‖ ^ (-σ) * ‖x‖ ^ (-γ)) := by
            simp only [t]; ring
        _ = M_p ^ r_exp * ‖x‖ ^ (-σ) + (K_mvt * c₁₀) * ‖x‖ ^ (-(σ + γ)) := by rw [hpow_σγ]
    have hmul := mul_le_mul_of_nonneg_left hI_bd h1q.le
    linarith
  have hlimsup_u := limsup_norm_rpow_mul_of_exterior_helmholtz_le h1N h1q hσ
    (lt_add_of_pos_right σ hγ) hR_pos (mul_nonneg h1q.le (mul_nonneg hK_mvt_nn hc₁₀.le))
    hu_cont hu_cd hu_ineq hu.tendsto_zero
  rw [tendsto_cocompact_iff_forall_norm_le]
  intro ε hε
  obtain ⟨R₁, hR₁, hlow⟩ := hstep1 ε hε
  obtain ⟨R₂, hR₂, hhigh⟩ := hlimsup_u (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR_pos (hR₁.trans (le_max_left _ _)), fun x hx ↦ ?_⟩
  have h1 := hlow x ((le_max_left _ _).trans hx)
  have h2 := hhigh x ((le_max_right _ _).trans hx)
  rw [mul_div_cancel_left₀ (M_p ^ r_exp) h1q.ne'] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end FineDecayAsymptotics

section TheoremOneThree

/-- Complete Theorem 1.3: under `3 ≤ N`, `0 < α < N`, `0 < p < N / (N - 2)`, `0 < q < 1`, and
`IsStrictSubcriticalExistRegime N α p q`, the inconsistent decay regime
`IsInconsistentDecayRegime N α p q` is empty, and there exist `kStar > 0` and `C_w > 0` such that
for every `0 < k < kStar`, `minimalSingularSol N α p q k` is a positive distributional Dirac and
classical punctured solution satisfying `u_k^p ∈ L¹(ℝ^N)`, the pole asymptotic, exact fine
infinity decay `u_k(x) ‖x‖ ^ ((N - α) / (1 - q)) → (∫ y, u_k y ^ p) ^ (1 / (1 - q))`, exterior
`tauZero` bounds, and minimality among all nonnegative distributional Dirac solutions. -/
theorem theorem_1_3_minimal_singular_sol {N : ℕ} (hN : 3 ≤ N)
    {α p q : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hq₀ : 0 < q) (hq₁ : q < 1)
    (hreg : IsStrictSubcriticalExistRegime N α p q) :
    ¬ IsInconsistentDecayRegime N α p q ∧
    ∃ kStar > 0, ∃ C_w > 0, ∀ k : ℝ, 0 < k → k < kStar →
      let u_k := minimalSingularSol N α p q k
      IsDistributionalDiracChoquardSol α p q k u_k ∧
      IsClassicalPuncturedChoquardSol α p q u_k ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u_k x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_k y ^ p) volume ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u_k x * ‖x‖ ^ ((N : ℝ) - 2))
        (𝓝[≠] 0) (𝓝 (newtonianConst N * k)) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u_k x * ‖x‖ ^ (((N : ℝ) - α) / (1 - q)))
        (cocompact (EuclideanSpace ℝ (Fin N)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin N), u_k y ^ p) ^ (1 / (1 - q)))) ∧
      (∃ b₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        b₀ * ‖x‖ ^ tauZero N α q ≤ u_k x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        u_k x ≤ C_w * k * ‖x‖ ^ tauZero N α q) ∧
      (∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDistributionalDiracChoquardSol α p q k u →
        (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u x) →
        ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, u_k x ≤ u x) ∧
      (∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDistributionalDiracChoquardSol α p q k u →
        ContinuousOn u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) →
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) →
        ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u_k x ≤ u x) := by
  refine ⟨not_regime19_of_lt_critical hN hα₀ hp_crit, ?_⟩
  obtain ⟨kStar, hkStar, C_w, hC_w, hsol⟩ :=
    exists_minimal_singular_sol_of_strictSubcritical hN hα₀ hαN hp₀ hp_crit hq₀ hq₁ hreg
  refine ⟨kStar, hkStar, C_w, hC_w, fun k hk₀ hk_lt ↦ ?_⟩
  obtain ⟨hu_dist, hu_class, hu_pos, hu_int, hu_pole, hlow, _, hup_kw, hmin_ae, hmin_pt⟩ :=
    hsol k hk₀ hk_lt
  have hfine := tendsto_norm_rpow_mul_of_strictSubcritical hN hα₀ hαN hp₀ hq₀ hq₁ hreg
    hu_class hu_pos hu_int hup_kw
  exact ⟨hu_dist, hu_class, hu_pos, hu_int, hu_pole, hfine, hlow, hup_kw, hmin_ae, hmin_pt⟩

end TheoremOneThree

section NonvacuityAndErratum

private lemma cocompact_neBot_euclidean {N : ℕ} (hN : 0 < N) :
    (cocompact (EuclideanSpace ℝ (Fin N))).NeBot := by
  obtain ⟨e, he_norm, _⟩ := unitVecD hN
  have ht : Tendsto (fun t : ℝ ↦ t • e) atTop (cocompact (EuclideanSpace ℝ (Fin N))) := by
    rw [show cocompact (EuclideanSpace ℝ (Fin N)) =
        comap (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) atTop from by
      have hdist : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) = dist 0 :=
        funext fun x ↦ (dist_zero_left x).symm
      rw [hdist]
      exact (comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin N))).symm]
    rw [tendsto_comap_iff]
    refine tendsto_id.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    dsimp only [Function.comp_def, id]
    rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg ht]
  exact ht.neBot

private lemma not_integrable_of_isClassicalPuncturedChoquardSol_of_le_dim {N : ℕ} (hN : 3 ≤ N)
    {α p q : ℝ} (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hle_dim : ((N : ℝ) - α) / (1 - q) ≤ (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u x) :
    ¬ Integrable u volume := by
  have hNpos : 0 < N := by omega
  obtain ⟨e₀, _, he₀_ne⟩ := unitVecD hNpos
  obtain ⟨b₀, hb₀, hlow⟩ := exists_lower_bound_riesz_sublinear hN hαN hp₀ hq₀ hq₁ hu
    (fun x hx ↦ (hpos x hx).le) ⟨e₀, he₀_ne, (hpos e₀ he₀_ne).ne'⟩
  intro hint
  have hint_dom : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (-(((N : ℝ) - α) / (1 - q))))
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ volume := by
    refine ((hint.integrableOn.const_mul b₀⁻¹).mono'
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.restrict) ?_)
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx_gt : 1 < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_lt] using hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx_gt
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    exact (le_inv_mul_iff₀ hb₀).mpr (hlow x hx_gt.le)
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hNpos)
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (R := 1) zero_lt_one).mp hint_dom
  simp only [finrank_euclideanSpace_fin] at hlt
  linarith

/-- Joint non-vacuity witness for the strict subcritical existence regime and Theorem 1.3:
at `N = 3`, `α = 2`, `p = 2`, `q = 1 / 2`, all standing assumptions, `IsSubcriticalDiracRegime`,
and `IsStrictSubcriticalExistRegime` hold simultaneously, and there exists `k ∈ (0, kStar)` such
that `u_k := minimalSingularSol 3 2 2 (1 / 2) k` is a positive distributional and classical
punctured solution with `u_k^2 ∈ L¹(ℝ³)`, strictly positive limit constant
`(∫ y, u_k y ^ 2) ^ (1 / (1 - 1 / 2)) > 0`, and exact infinity limit. -/
theorem nonvacuous_strictSubcritical_and_theorem_1_3 :
    (3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧
      0 < (2 : ℝ) ∧ (2 : ℝ) < (3 : ℝ) / ((3 : ℝ) - 2) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    IsSubcriticalDiracRegime 3 2 2 (1 / 2) ∧
    IsStrictSubcriticalExistRegime 3 2 2 (1 / 2) ∧
    ¬ IsInconsistentDecayRegime 3 2 2 (1 / 2) ∧
    ∃ kStar > 0, ∃ k : ℝ, 0 < k ∧ k < kStar ∧
      let u_k := minimalSingularSol 3 2 2 (1 / 2) k
      IsDistributionalDiracChoquardSol 2 2 (1 / 2) k u_k ∧
      IsClassicalPuncturedChoquardSol 2 2 (1 / 2) u_k ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < u_k x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ u_k y ^ (2 : ℝ)) volume ∧
      0 < (∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) ∧
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))))) := by
  have hstand : 3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧
      0 < (2 : ℝ) ∧ (2 : ℝ) < (3 : ℝ) / ((3 : ℝ) - 2) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hsub : IsSubcriticalDiracRegime 3 2 2 (1 / 2) := by
    rw [isSubcriticalDiracRegime_iff]
    norm_num
  have hreg : IsStrictSubcriticalExistRegime 3 2 2 (1 / 2) := by
    rw [isStrictSubcriticalExistRegime_iff]
    norm_num
  obtain ⟨hnot19, kStar, hkStar, _, _, hsol⟩ := theorem_1_3_minimal_singular_sol (N := 3)
    (α := 2) (p := 2) (q := 1 / 2) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hreg
  refine ⟨hstand, hsub, hreg, hnot19, kStar, hkStar, kStar / 2, half_pos hkStar,
    half_lt_self hkStar, ?_⟩
  obtain ⟨hu_dist, hu_class, hu_pos, hu_int, _, hfine, _, _, _, _⟩ :=
    hsol (kStar / 2) (half_pos hkStar) (half_lt_self hkStar)
  have hlim_pos : 0 < (∫ y : EuclideanSpace ℝ (Fin 3),
      minimalSingularSol 3 2 2 (1 / 2) (kStar / 2) y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) :=
    Real.rpow_pos_of_pos (integral_rpow_pos_of_pos (by omega) hu_pos hu_int) _
  exact ⟨hu_dist, hu_class, hu_pos, hu_int, hlim_pos, hfine⟩

/-- Counterexample refuting both the literal `‖u_k‖_{L¹}^{p / (1 - q)}` right-hand side and the
`‖x‖^{N - α}` proof-conclusion exponent typo at `N = 3, α = 2, p = 2, q = 1 / 2`: for every
`k ∈ (0, kStar)` the minimal singular solution `u_k` satisfies `¬ Integrable u_k volume`
(hence the totalized Bochner integral `(∫ y, |u_k y|) ^ (2 / (1 - 1 / 2))` equals `0` whereas
the true limit `(∫ y, u_k y ^ 2) ^ (1 / (1 - 1 / 2))` is strictly positive), and
`u_k(x) * ‖x‖ ^ (3 - 2)` tends to `0` rather than the positive limit; furthermore, no `kStar > 0`
makes either literal statement hold. -/
theorem theorem_1_3_erratum_1_8_counterexample :
    (3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧
      0 < (2 : ℝ) ∧ (2 : ℝ) < (3 : ℝ) / ((3 : ℝ) - 2) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    IsSubcriticalDiracRegime 3 2 2 (1 / 2) ∧
    IsStrictSubcriticalExistRegime 3 2 2 (1 / 2) ∧
    (∃ kStar > 0, ∀ k : ℝ, 0 < k → k < kStar →
      let u_k := minimalSingularSol 3 2 2 (1 / 2) k
      IsDistributionalDiracChoquardSol 2 2 (1 / 2) k u_k ∧
      IsClassicalPuncturedChoquardSol 2 2 (1 / 2) u_k ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < u_k x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ u_k y ^ (2 : ℝ)) volume ∧
      ¬ Integrable u_k volume ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ))) = 0 ∧
      0 < (∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) ∧
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))))) ∧
      ¬ Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ))))) ∧
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) ∧
      ¬ Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ)))))) ∧
    (¬ ∃ kStar > 0, ∀ k : ℝ, 0 < k → k < kStar →
      let u_k := minimalSingularSol 3 2 2 (1 / 2) k
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ)))))) ∧
    (¬ ∃ kStar > 0, ∀ k : ℝ, 0 < k → k < kStar →
      let u_k := minimalSingularSol 3 2 2 (1 / 2) k
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ)))))) := by
  have hstand : 3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧
      0 < (2 : ℝ) ∧ (2 : ℝ) < (3 : ℝ) / ((3 : ℝ) - 2) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hsub : IsSubcriticalDiracRegime 3 2 2 (1 / 2) := by
    rw [isSubcriticalDiracRegime_iff]
    norm_num
  have hreg : IsStrictSubcriticalExistRegime 3 2 2 (1 / 2) := by
    rw [isStrictSubcriticalExistRegime_iff]
    norm_num
  obtain ⟨_, kStar, hkStar, _, _, hsol⟩ := theorem_1_3_minimal_singular_sol (N := 3)
    (α := 2) (p := 2) (q := 1 / 2) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hreg
  have : (cocompact (EuclideanSpace ℝ (Fin 3))).NeBot := cocompact_neBot_euclidean (by omega)
  have h_all : ∀ k : ℝ, 0 < k → k < kStar →
      let u_k := minimalSingularSol 3 2 2 (1 / 2) k
      IsDistributionalDiracChoquardSol 2 2 (1 / 2) k u_k ∧
      IsClassicalPuncturedChoquardSol 2 2 (1 / 2) u_k ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < u_k x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ u_k y ^ (2 : ℝ)) volume ∧
      ¬ Integrable u_k volume ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ))) = 0 ∧
      0 < (∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) ∧
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))))) ∧
      ¬ Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ))))) ∧
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) ∧
      ¬ Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))))) := by
    intro k hk₀ hk_lt
    dsimp only
    set u_k := minimalSingularSol 3 2 2 (1 / 2) k
    obtain ⟨hu_dist, hu_class, hu_pos, hu_int, _, hfine, _, _, _, _⟩ := hsol k hk₀ hk_lt
    have hnot_int : ¬ Integrable u_k volume :=
      not_integrable_of_isClassicalPuncturedChoquardSol_of_le_dim (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu_class hu_pos
    have hnot_abs : ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ |u_k y|) volume := by
      have hm := (hu_dist.locallyIntegrable.aestronglyMeasurable)
      intro habs
      exact hnot_int ((integrable_norm_iff hm).mp (by simpa only [Real.norm_eq_abs] using habs))
    have hL1_zero :
        (∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ))) = 0 := by
      rw [integral_undef hnot_abs, Real.zero_rpow (by norm_num)]
    have hlim_pos :
        0 < (∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) :=
      Real.rpow_pos_of_pos (integral_rpow_pos_of_pos (by omega) hu_pos hu_int) _
    have hnot_fine : ¬ Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          u_k x * ‖x‖ ^ (((3 : ℝ) - 2) / (1 - (1 / 2 : ℝ))))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), |u_k y|) ^ ((2 : ℝ) / (1 - (1 / 2 : ℝ))))) := by
      intro ht
      have heq := tendsto_nhds_unique hfine ht
      rw [hL1_zero] at heq
      linarith
    have hnorm_inv : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-1 : ℝ))
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
      have hdist : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) = dist 0 :=
        funext fun x ↦ (dist_zero_left x).symm
      have hc : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
          (cocompact (EuclideanSpace ℝ (Fin 3))) atTop := by
        rw [hdist, ← comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin 3))]
        exact tendsto_comap
      exact (tendsto_rpow_neg_atTop one_pos).comp hc
    have ht_one : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
      have hmul := hfine.mul hnorm_inv
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      have hne_zero : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in cocompact (EuclideanSpace ℝ (Fin 3)),
          1 ≤ ‖x‖ := by
        have hdist : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) = dist 0 :=
          funext fun x ↦ (dist_zero_left x).symm
        rw [← comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin 3)), ← hdist]
        exact eventually_comap.mpr (eventually_ge_atTop 1 |>.mono fun b hb x hx ↦ hx ▸ hb)
      filter_upwards [hne_zero] with x hx
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
      rw [mul_assoc, ← Real.rpow_add hx_pos]
      congr 2
      norm_num
    have hnot_one : ¬ Tendsto
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ u_k x * ‖x‖ ^ ((3 : ℝ) - 2))
        (cocompact (EuclideanSpace ℝ (Fin 3)))
        (𝓝 ((∫ y : EuclideanSpace ℝ (Fin 3), u_k y ^ (2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))))) := by
      intro ht
      have heq := tendsto_nhds_unique ht_one ht
      linarith
    exact ⟨hu_dist, hu_class, hu_pos, hu_int, hnot_int, hL1_zero, hlim_pos, hfine, hnot_fine,
      ht_one, hnot_one⟩
  refine ⟨hstand, hsub, hreg, ⟨kStar, hkStar, h_all⟩, ?_, ?_⟩
  · rintro ⟨k', hk', hk'_all⟩
    let k : ℝ := min k' kStar / 2
    have hk0 : 0 < k := half_pos (lt_min hk' hkStar)
    have hkk' : k < k' := (half_lt_self (lt_min hk' hkStar)).trans_le (min_le_left _ _)
    have hkkS : k < kStar := (half_lt_self (lt_min hk' hkStar)).trans_le (min_le_right _ _)
    exact (h_all k hk0 hkkS).2.2.2.2.2.2.2.2.1 (hk'_all k hk0 hkk')
  · rintro ⟨k', hk', hk'_all⟩
    let k : ℝ := min k' kStar / 2
    have hk0 : 0 < k := half_pos (lt_min hk' hkStar)
    have hkk' : k < k' := (half_lt_self (lt_min hk' hkStar)).trans_le (min_le_left _ _)
    have hkkS : k < kStar := (half_lt_self (lt_min hk' hkStar)).trans_le (min_le_right _ _)
    exact (h_all k hk0 hkkS).2.2.2.2.2.2.2.2.2.2 (hk'_all k hk0 hkk')

end NonvacuityAndErratum

end Papers.arxiv_1610_09062
