module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kyrion, "Reconstruction of
   Refractive Indices from Spectral Measurements of Monodisperse Aerosols", arXiv:1612.05834,
   https://arxiv.org/abs/1612.05834. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_05834.Defs
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Moments.Variance

/-!
# Minimizer Convergence, Error Bounds, and Expected-Error Convergence

Formalizes Section 4 (Part 2) of Tobias Kyrion, *"Reconstruction of Refractive Indices from
Spectral Measurements of Monodisperse Aerosols"* (`arXiv:1612.05834v1`), under standard Lean
axioms: perturbation expansion and minimizer convergence (`prop_minimizer_convergence`, plus a 2D
pointwise-decay counterexample), residual convergence (`cor_minima_behavior`, plus a 1D
counterexample), zero-residual sets and isolation (`zeroResidualMinSet`, `zeroResidualLimitSet`,
`prop_minima_isolated`), linear approximation error estimate (`pertObj_gradient_ineq`,
`norm_sub_le_norm_gradient_pertObj`, `gradient_pertObj_eq`, `prop_approx_estimate`,
`prop_approx_estimate_zeroResidual`, plus degenerate-Hessian counterexample), Gaussian noise
expectations (`gaussian_noise_covariance_and_expectation`), measurable expected-error convergence
(`cor_bound_on_expected_value`), and a concrete joint intended-domain witness
(`exists_intended_domain_model_jointly_satisfying_section4`).

## Source correspondence

* `ReconRefrac.tex:359-364, 485-662`: Assumption 4.1, Proposition 4.5, Corollary 4.6,
  Proposition 4.7, Proposition 4.8 (Eqs. (4.7)–(4.8)), and Corollary 4.9.

## Formalization notes

* See `README.md` (`## Formalization Notes`) for uniform remainder-decay repairs
  (Proposition 4.5, Corollary 4.6, Proposition 4.7), positive-definite Hessian and
  remainder-Jacobian hypotheses (Proposition 4.8), measurable selection (Corollary 4.9), and
  compiling counterexamples.
-/

public section
noncomputable section
namespace Papers.arxiv_1612_05834

open Filter MeasureTheory Matrix Set ProbabilityTheory ContinuousLinearMap Metric Finset WithLp
open scoped BigOperators Real Topology InnerProductSpace Gradient ContDiff NNReal ENNReal

/-! ### 0. Internal Calculus and Series Helpers -/
private abbrev ES (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev lp2 {D : ℕ} (f : Fin D → ℝ) : ES D := toLp 2 f
private lemma ev_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
private lemma contDiff_ofLp {D : ℕ} {n : WithTop ℕ∞} (i : Fin D) :
    ContDiff ℝ n (fun v : ES D ↦ v.ofLp i) :=
  (funext (fun _ ↦ by simp [EuclideanSpace.inner_single_right]) : (fun v : ES D ↦ v.ofLp i) =
    fun v ↦ ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) ▸ contDiff_id.inner ℝ contDiff_const
private lemma contDiff_toLp {D E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype D]
    {n : WithTop ℕ∞} {g : E → D → ℝ} (hg : ∀ i, ContDiff ℝ n (fun x ↦ g x i)) :
    ContDiff ℝ n (fun x ↦ toLp 2 (g x)) := by
  classical
  exact (funext (fun _ ↦ by ext _; simp [Pi.single_apply]) : (fun x ↦ toLp 2 (g x)) = fun x ↦
    ∑ i : D, (g x i) • EuclideanSpace.single i (1 : ℝ)) ▸ ContDiff.sum fun i _ ↦
      (hg i).smul contDiff_const
private lemma tendsto_toLp {α : Type*} {D : ℕ} {l : Filter α} {g : α → Fin D → ℝ} {v : ES D}
    (hg : ∀ i, Tendsto (fun s ↦ g s i) l (𝓝 (v.ofLp i))) :
    Tendsto (fun s ↦ toLp 2 (g s)) l (𝓝 v) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hg)
private def telTerm {E : Type*} [AddCommGroup E] (g : ℕ → E) : ℕ → E
  | 0 => 0 | 1 => g 1 | k + 2 => g (k + 2) - g (k + 1)
private lemma sum_Icc_telTerm {E : Type*} [AddCommGroup E] (g : ℕ → E) :
    ∀ {M : ℕ}, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, telTerm g n = g M
  | 0, hM => absurd hM (by omega) | 1, _ => by simp [telTerm]
  | k + 2, _ => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_telTerm g (by omega)]; simp [telTerm]
private lemma hasSum_telTerm_eventually_const {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {g : ℕ → E} {v : E} (hg : ∀ᶠ n : ℕ in atTop, g n = v) :
    HasSum (fun k : ℕ ↦ telTerm g (k + 1)) v := by
  have hS (M : ℕ) : ∑ k ∈ Finset.range (M + 1), telTerm g (k + 1) = g (M + 1) := by
    induction M with | zero => simp [telTerm] | succ M ih =>
      rw [Finset.sum_range_succ, ih]; exact add_sub_cancel (g (M + 1)) (g (M + 2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hg; rw [← hN₀ (N₀ + 1) (by omega), ← hS N₀]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; rcases k with _ | m; · omega
    exact sub_eq_zero.mpr ((hN₀ _ (by omega)).trans (hN₀ _ (by omega)).symm)
private lemma tel_truncModel_natCast {D : ℕ} (gSeq : ℕ → ES D → ES D) {M : ℕ} (hM : 1 ≤ M)
    (p : ES D) : truncModel (fun n q ↦ telTerm (fun k ↦ gSeq k q) n) (M : ℝ) p = gSeq M p := by
  rw [truncModel_apply, Nat.floor_natCast, sub_self, zero_smul, add_zero]
  exact sum_Icc_telTerm (fun k ↦ gSeq k p) hM
private lemma contDiff_telTerm {D N : ℕ} {g : ℕ → ES D → ES N} (hg : ∀ n, ContDiff ℝ ∞ (g n)) :
    ∀ n, ContDiff ℝ ∞ (fun p ↦ telTerm (fun k ↦ g k p) n)
  | 0 => contDiff_const | 1 => hg 1 | k + 2 => (hg (k + 2)).sub (hg (k + 1))
private lemma le_ceil_div_of_lt {c δ : ℝ} {M : ℕ} (hδ : 0 < δ) (h : δ < c / (M + 1)) :
    M ≤ ⌈c / δ⌉₊ := Nat.cast_le.mp (((le_div_iff₀ hδ).mpr
  (by nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp h])).trans (Nat.le_ceil _))
private lemma ceil_two_div_ge_three {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 3 ≤ ⌈2 / δ⌉₊ :=
  Nat.cast_lt.mp <| ((lt_div_iff₀ hδ0).mpr (by linarith) : (2 : ℝ) < 2 / δ).trans_le
    (Nat.le_ceil _)
private lemma tendsto_ceil_two_div : Tendsto (fun δ : ℝ ↦ ⌈2 / δ⌉₊) (𝓝[>] 0) atTop :=
  tendsto_atTop.mpr fun m ↦ (ev_pos.and (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : (0 : ℝ) < 2 / (m + 1 : ℝ))))).mono fun _ ⟨hδ, h⟩ ↦
      le_ceil_div_of_lt hδ h
private lemma bump_eventually_zero_nat_mul (χ : ContDiffBump (1 : ℝ)) (hOut : χ.rOut = 1 / 2)
    (y : ℝ) : ∀ᶠ n : ℕ in atTop, χ ((n : ℝ) * y) = 0 := by
  rcases le_or_gt y 0 with hy | hy
  · exact .of_forall fun n ↦ χ.zero_of_le_dist <| by
      have := mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hy
      rw [hOut, Real.dist_eq, abs_of_neg (by linarith)]; linarith
  · refine (eventually_ge_atTop (⌈2 / y⌉₊ + 1)).mono fun n hn ↦ χ.zero_of_le_dist <| by
      have : 2 ≤ (n : ℝ) * y := (div_le_iff₀ hy).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / y⌉₊ ≤ n)))
      rw [hOut, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
private lemma tendsto_norm_of_tendsto_sq_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hnn : ∀ a, 0 ≤ f a) (h : Tendsto (fun a ↦ (f a) ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  simpa using ((Real.continuous_sqrt.tendsto 0).comp h).congr fun a ↦ Real.sqrt_sq (hnn a)
private lemma covInvSqrt_ones {N : ℕ} (v : ES N) : covInvSqrt (fun _ ↦ 1) v = v := by ext i; simp
private lemma norm_fin1_eq_abs (v : ES 1) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma contOn_normSq_covInvSqrt {D N : ℕ} {σ : Fin N → ℝ} {Ω : Set (ES D)}
    {g : ES D → ES N} (hg : ContinuousOn g Ω) :
    ContinuousOn (fun x ↦ ‖covInvSqrt σ (g x)‖ ^ 2) Ω :=
  (continuous_norm.pow 2).comp_continuousOn ((covInvSqrt σ).continuous.comp_continuousOn hg)
private lemma contOn_norm_covInvSqrt_sub {D N : ℕ} {σ : Fin N → ℝ} {a : ℕ → ES D → ES N}
    {xTrue : ES D} {Ω : Set (ES D)} (hFull : ContinuousOn (fullModel a) Ω) :
    ContinuousOn (fun x ↦ ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖) Ω :=
  continuous_norm.comp_continuousOn ((covInvSqrt σ).continuous.comp_continuousOn
    (hFull.sub continuousOn_const))
private lemma tendsto_rem_along {D N : ℕ} {σ : Fin N → ℝ} {a : ℕ → ES D → ES N} {Ω : Set (ES D)}
    {tSub : ℝ → ℝ} {xSub : ℝ → ES D}
    (hRem : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Ω, ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2 < ε)
    (hxSub : ∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω) :
    Tendsto (fun δ ↦ ‖covInvSqrt σ (remModel a (tSub δ) (xSub δ))‖) (𝓝[>] 0) (𝓝 0) :=
  tendsto_norm_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _) (Metric.tendsto_nhds.mpr fun ε hε ↦
    (hxSub.and (hRem ε hε)).mono fun _ ⟨hxΩ, hδ⟩ ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; exact hδ _ hxΩ)
private lemma exists_Ioc_of_eventually_nhdsWithin {P : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, P δ) :
    ∃ ρ > 0, ∀ δ ∈ Set.Ioc 0 ρ, P δ :=
  let ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  ⟨ε / 2, half_pos hε, fun _ hδ ↦ hb (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; linarith [hδ.2]) hδ.1⟩
private lemma tel_pointwise_rem_tendsto_zero {D : ℕ} {gSeq a : ℕ → ES D → ES D}
    (hFull : ∀ p, fullModel a p = p)
    (hTrunc : ∀ {M : ℕ}, 1 ≤ M → ∀ p, truncModel a (M : ℝ) p = gSeq M p)
    (hLim : ∀ p, Tendsto (fun M : ℕ ↦ gSeq M p) atTop (𝓝 p)) (p : ES D) :
    Tendsto (fun δ : ℝ ↦ ‖covInvSqrt (fun _ : Fin D ↦ (1 : ℝ))
      (remModel a (⌈2 / δ⌉₊ : ℝ) p)‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
  ((by simpa [sub_self] using ((tendsto_const_nhds (x := p)).sub (hLim p)).norm.pow 2 :
      Tendsto (fun M : ℕ ↦ ‖p - gSeq M p‖ ^ 2) atTop (𝓝 0)).comp tendsto_ceil_two_div).congr'
    (ev_pos.mono fun δ _ ↦ by dsimp only [Function.comp_def]; rw [remModel_apply, hFull,
      hTrunc (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))), covInvSqrt_ones])
private lemma isCompact_box2 {a₀ b₀ a₁ b₁ : ℝ} :
    IsCompact {p : ES 2 | p.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ p.ofLp 1 ∈ Set.Icc a₁ b₁} := by
  rw [show {p : ES 2 | p.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ p.ofLp 1 ∈ Set.Icc a₁ b₁} =
      (fun q : ℝ × ℝ ↦ lp2 ![q.1, q.2]) '' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) from Set.ext fun p ↦
    ⟨fun h ↦ ⟨(p.ofLp 0, p.ofLp 1), h, by ext i; fin_cases i <;> rfl⟩, fun ⟨_, hq, h⟩ ↦ h ▸ hq⟩]
  exact (isCompact_Icc.prod isCompact_Icc).image ((contDiff_toLp (D := Fin 2) (n := 0) fun i ↦ by
    fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]).continuous)
private lemma mem_interior_box2 {a₀ b₀ a₁ b₁ : ℝ} {p : ES 2} (hp0 : p.ofLp 0 ∈ Set.Ioo a₀ b₀)
    (hp1 : p.ofLp 1 ∈ Set.Ioo a₁ b₁) :
    p ∈ interior {q : ES 2 | q.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ q.ofLp 1 ∈ Set.Icc a₁ b₁} :=
  let hc (i : Fin 2) := (contDiff_ofLp (D := 2) (n := 0) i).continuous.continuousAt
  mem_interior_iff_mem_nhds.mpr <| Filter.inter_mem ((hc 0).preimage_mem_nhds
    (Icc_mem_nhds hp0.1 hp0.2)) ((hc 1).preimage_mem_nhds (Icc_mem_nhds hp1.1 hp1.2))
private lemma strictMin_id_covInvSqrt {D : ℕ} {a : ℕ → ES D → ES D} {Ω : Set (ES D)}
    (h0 : (0 : ES D) ∈ Ω) (hFull : ∀ p, fullModel a p = p) :
    Optimization.IsStrictLocalMinOn (untruncObj (fun _ ↦ 1) a 0) Ω 0 :=
  ⟨h0, .of_forall fun y _ hy_ne ↦ by
    rw [untruncObj_apply, untruncObj_apply, hFull, hFull, sub_self, map_zero, norm_zero,
      zero_pow two_ne_zero, sub_zero, covInvSqrt_ones]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy_ne)⟩
private lemma tel_norm_bump_bound (χ : ContDiffBump (1 : ℝ)) {M : ℕ} (hM : 1 ≤ M)
    {p y : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) : |(1 - χ y) * p| ≤ 1 ∧ |p - 1 / (M : ℝ)| ≤ 2 :=
  ⟨by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (χ.le_one (x := y)))]
      nlinarith [abs_le.mpr hp, χ.nonneg (x := y), χ.le_one (x := y)],
    abs_le.mpr ⟨by
        linarith [hp.1, show (1 : ℝ) / M ≤ 1 from div_le_one_of_le₀
          (by exact_mod_cast hM) (by positivity)],
      by linarith [hp.2, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]⟩⟩

/-! ### 1. Objective Perturbation Expansion, Proposition 4.5, and Pointwise Counterexample -/
/-- Additive decomposition of the truncated regression objective into the untruncated objective
plus the perturbation term. -/
theorem regObj_eq_untruncObj_add_pertObj {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    regObj σ a xTrue t δVec x = untruncObj σ a xTrue x + pertObj σ a xTrue t δVec x := by
  rw [pertObj_apply]; ring
/-- Inner-product expansion of the objective perturbation in terms of the noise vector and the
series truncation remainder. -/
theorem pertObj_eq_inner_expansion {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    pertObj σ a xTrue t δVec x =
      -2 * ⟪covInvSqrt σ δVec, covInvSqrt σ (fullModel a x - fullModel a xTrue)⟫_ℝ +
        ‖covInvSqrt σ δVec‖ ^ 2 -
      2 * ⟪covInvSqrt σ (remModel a t x),
            covInvSqrt σ (fullModel a x - fullModel a xTrue - δVec)⟫_ℝ +
        ‖covInvSqrt σ (remModel a t x)‖ ^ 2 := by
  rw [pertObj_apply, regObj_apply, untruncObj_apply,
    show truncModel a t x - fullModel a xTrue - δVec =
      (fullModel a x - fullModel a xTrue - δVec) - remModel a t x by rw [remModel_apply]; abel,
    map_sub, map_sub (covInvSqrt σ) (fullModel a x - fullModel a xTrue) δVec, norm_sub_sq_real,
    norm_sub_sq_real, real_inner_comm (covInvSqrt σ (fullModel a x - fullModel a xTrue)),
    real_inner_comm (covInvSqrt σ (fullModel a x - fullModel a xTrue) - covInvSqrt σ δVec)]; ring
private lemma abs_pertObj_lt_of_small {D N : ℕ} {σ : Fin N → ℝ} {a : ℕ → ES D → ES N}
    {xTrue x : ES D} {t : ℝ} {δVec : ES N} {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hu : ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ ≤ B)
    (hd : ‖covInvSqrt σ δVec‖ ^ 2 < (min 1 (η / (8 * B + 8))) ^ 2)
    (hg : ‖covInvSqrt σ (remModel a t x)‖ ^ 2 < (min 1 (η / (8 * B + 8))) ^ 2) :
    |pertObj σ a xTrue t δVec x| < η := by
  rw [pertObj_eq_inner_expansion, map_sub (covInvSqrt σ) (fullModel a x - fullModel a xTrue) δVec]
  set u := covInvSqrt σ (fullModel a x - fullModel a xTrue); set d := covInvSqrt σ δVec
  set g := covInvSqrt σ (remModel a t x); set r : ℝ := min 1 (η / (8 * B + 8))
  have hr1 : r ≤ 1 := min_le_left _ _; have hr0 : 0 < r := lt_min zero_lt_one (by positivity)
  have hrη : (8 * B + 8) * r ≤ η := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have hdn : ‖d‖ < r := by nlinarith [norm_nonneg d]
  have hgn : ‖g‖ < r := by nlinarith [norm_nonneg g]
  have h1 := abs_le.mp (abs_real_inner_le_norm d u)
  have h2 := abs_le.mp ((abs_real_inner_le_norm g (u - d)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le u d) (norm_nonneg g)))
  rw [abs_lt]; constructor <;>
    nlinarith [h1.1, h1.2, h2.1, h2.2, norm_nonneg u, norm_nonneg d, norm_nonneg g]
private lemma exists_ball_localMinOn_of_strict {D N : ℕ} {σ : Fin N → ℝ} {a : ℕ → ES D → ES N}
    {xTrue xInf : ES D} {Ω : Set (ES D)} (hΩ : IsCompact Ω) (hFull : ContinuousOn (fullModel a) Ω)
    (hxInf_min : Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xInf) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioc 0 r₀, ∃ η > 0, ∀ (t : ℝ) (δVec : ES N),
      (∀ x ∈ Ω, |pertObj σ a xTrue t δVec x| < η) → ∀ xMin ∈ Ω ∩ Metric.closedBall xInf r,
        IsMinOn (regObj σ a xTrue t δVec) (Ω ∩ Metric.closedBall xInf r) xMin →
        xMin ∈ Ω ∩ Metric.ball xInf r ∧ IsLocalMinOn (regObj σ a xTrue t δVec) Ω xMin := by
  obtain ⟨hxInf_mem, hStrict⟩ := (Optimization.isStrictLocalMinOn_iff _ _ _).mp hxInf_min
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hStrict
  refine ⟨r₀ / 2, half_pos hr₀_pos, fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
  have mkLoc {t δVec xMin} (hmΩ : xMin ∈ Ω) (hmB : xMin ∈ Metric.ball xInf r)
      (hmin : IsMinOn (regObj σ a xTrue t δVec) (Ω ∩ Metric.closedBall xInf r) xMin) :
      xMin ∈ Ω ∩ Metric.ball xInf r ∧ IsLocalMinOn (regObj σ a xTrue t δVec) Ω xMin :=
    ⟨⟨hmΩ, hmB⟩, eventually_nhdsWithin_iff.mpr <| eventually_of_mem (Metric.isOpen_ball.mem_nhds
      hmB) fun _ hy hyΩ ↦ hmin ⟨hyΩ, Metric.ball_subset_closedBall hy⟩⟩
  by_cases hSr : (Ω ∩ Metric.sphere xInf r).Nonempty
  · obtain ⟨yMin, hyM, hyMin⟩ := (hΩ.inter_right Metric.isClosed_sphere).exists_isMinOn hSr
      ((untruncObj_def σ a xTrue ▸ contOn_normSq_covInvSqrt (hFull.sub continuousOn_const)).mono
        inter_subset_left)
    have hy_lt := hr₀ ((Metric.mem_sphere.mp hyM.2).trans_lt (hr_le.trans_lt
      (half_lt_self hr₀_pos))) hyM.1 fun h ↦ hr_pos.ne (by simpa [h] using hyM.2)
    refine ⟨(untruncObj σ a xTrue yMin - untruncObj σ a xTrue xInf) / 2, by linarith,
      fun t δVec hP xMin hm hmin ↦ mkLoc hm.1 (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp
        hm.2).lt_of_ne fun heq ↦ by
          have hle : regObj σ a xTrue t δVec xMin ≤ regObj σ a xTrue t δVec xInf :=
            hmin ⟨hxInf_mem, Metric.mem_closedBall_self hr_pos.le⟩
          have h0 : untruncObj σ a xTrue yMin ≤ untruncObj σ a xTrue xMin :=
            hyMin ⟨hm.1, Metric.mem_sphere.mpr heq⟩
          rw [regObj_eq_untruncObj_add_pertObj, regObj_eq_untruncObj_add_pertObj] at hle
          linarith [(abs_lt.mp (hP xMin hm.1)).1, (abs_lt.mp (hP xInf hxInf_mem)).2])) hmin⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ xMin hm hmin ↦ mkLoc hm.1 (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hm.2).lt_of_ne fun h ↦
        hSr ⟨xMin, hm.1, Metric.mem_sphere.mpr h⟩)) hmin⟩
private lemma exists_constrained_localMin_tendsto {D N : ℕ} {σ : Fin N → ℝ} {a : ℕ → ES D → ES N}
    {xTrue xInf : ES D} {Ω : Set (ES D)} {tSub : ℝ → ℝ} {noiseVec : ℝ → ES N}
    (hΩ : IsCompact Ω) (hFull : ContinuousOn (fullModel a) Ω)
    (hTrunc : ∀ δ > 0, ContinuousOn (truncModel a (tSub δ)) Ω)
    (hNoise : Tendsto (fun δ ↦ ‖covInvSqrt σ (noiseVec δ)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hRem : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Ω, ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2 < ε)
    (hxInf_min : Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xInf) :
    ∃ xSub : ℝ → ES D, (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω ∧
      IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ)) ∧
      Tendsto xSub (𝓝[>] 0) (𝓝 xInf) := by
  classical
  obtain ⟨r₀, hr₀_pos, hBall⟩ := exists_ball_localMinOn_of_strict hΩ hFull hxInf_min
  obtain ⟨M, hM⟩ := (hΩ.image_of_continuousOn (contOn_norm_covInvSqrt_sub hFull)).bddAbove
  let S : ℝ → Set (ES D) :=
    fun δ ↦ {x ∈ Ω | IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω x}
  have hForallR r (hr : r ∈ Set.Ioc 0 r₀) : ∀ᶠ δ in 𝓝[>] 0, ∃ x ∈ S δ, dist x xInf < r := by
    obtain ⟨η, hη, hη_ball⟩ := hBall r hr; set rad : ℝ := min 1 (η / (8 * (max M 0 + 1) + 8))
    have hrad : 0 < rad := lt_min zero_lt_one (div_pos hη (by positivity))
    filter_upwards [ev_pos, hNoise.eventually (gt_mem_nhds (sq_pos_of_pos hrad)),
      hRem (rad ^ 2) (sq_pos_of_pos hrad)] with δ hδ_pos hδ_n hδ_rem
    obtain ⟨xMin, hxMin_mem, hxMin_min⟩ :=
      (hΩ.inter_right (isCompact_closedBall xInf r).isClosed).exists_isMinOn
        ⟨xInf, hxInf_min.mem, Metric.mem_closedBall_self hr.1.le⟩ ((regObj_def σ a xTrue (tSub δ)
          (noiseVec δ) ▸ contOn_normSq_covInvSqrt (((hTrunc δ hδ_pos).sub continuousOn_const).sub
            continuousOn_const)).mono inter_subset_left)
    obtain ⟨⟨hxΩ, hxBall⟩, hxLoc⟩ := hη_ball (tSub δ) (noiseVec δ) (fun x hx ↦
      abs_pertObj_lt_of_small (by positivity) hη ((hM ⟨x, hx, rfl⟩).trans ((le_max_left M 0).trans
        (by linarith))) hδ_n (hδ_rem x hx)) xMin hxMin_mem hxMin_min
    exact ⟨xMin, ⟨hxΩ, hxLoc⟩, Metric.mem_ball.mp hxBall⟩
  let nearP : ℝ → Prop := fun δ ↦ ∃ x ∈ S δ, dist x xInf < sInf ((fun y ↦ dist y xInf) '' S δ) + δ
  have hNear {δ : ℝ} (hδ : 0 < δ) (hne : (S δ).Nonempty) : nearP δ :=
    let ⟨_, ⟨x, hxS, rfl⟩, hd⟩ := exists_lt_of_csInf_lt
      (hne.image fun y ↦ dist y xInf) (lt_add_of_pos_right _ hδ); ⟨x, hxS, hd⟩
  let xSub : ℝ → ES D := fun δ ↦ if h : nearP δ then h.choose else xInf
  refine ⟨xSub, ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [ev_pos, hForallR r₀ ⟨hr₀_pos, le_rfl⟩] with δ hδ ⟨x, hxS, _⟩
    have hp := hNear hδ ⟨x, hxS⟩; simp only [xSub, hp, ↓reduceDIte]; exact hp.choose_spec.1
  · filter_upwards [ev_pos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hε)),
      hForallR (min r₀ (ε / 2)) ⟨lt_min hr₀_pos (half_pos hε), min_le_left _ _⟩] with
      δ hδ _ ⟨x, hxS, _⟩
    have hp := hNear hδ ⟨x, hxS⟩; simp only [xSub, hp, ↓reduceDIte]
    have : sInf ((fun y ↦ dist y xInf) '' S δ) ≤ dist x xInf :=
      csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact dist_nonneg⟩ ⟨x, hxS, rfl⟩
    linarith [min_le_right r₀ (ε / 2), hp.choose_spec.2]
/-- For any strict interior local minimizer of the noise-free untruncated regression objective on
a compact feasible set, uniform remainder decay and vanishing weighted noise guarantee a family
of interior local minimizers of the truncated noisy objective converging to it. -/
theorem prop_minimizer_convergence {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf : EuclideanSpace ℝ (Fin D)} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {tSub : ℝ → ℝ} {noiseVec : ℝ → EuclideanSpace ℝ (Fin N)}
    (hΩ : IsCompact Ω) (hFull : ContinuousOn (fullModel a) Ω)
    (hTrunc : ∀ δ > 0, ContinuousOn (truncModel a (tSub δ)) Ω)
    (hNoise : Tendsto (fun δ ↦ ‖covInvSqrt σ (noiseVec δ)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hRem : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Ω, ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2 < ε)
    (hxInf_int : xInf ∈ interior Ω)
    (hxInf_min : Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xInf) :
    ∃ xSub : ℝ → EuclideanSpace ℝ (Fin D),
      (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ interior Ω ∧
        IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ) ∧
        IsLocalMin (regObj σ a xTrue (tSub δ) (noiseVec δ)) (xSub δ)) ∧
      Tendsto xSub (𝓝[>] 0) (𝓝 xInf) := by
  obtain ⟨xSub, hxSub_loc, hxSub_tend⟩ :=
    exists_constrained_localMin_tendsto hΩ hFull hTrunc hNoise hRem hxInf_min
  exact ⟨xSub, (hxSub_loc.and (hxSub_tend.eventually (isOpen_interior.mem_nhds hxInf_int))).mono
    fun _ ⟨⟨_, hLocOn⟩, hInt⟩ ↦
      ⟨hInt, hLocOn, hLocOn.isLocalMin (mem_interior_iff_mem_nhds.mp hInt)⟩, hxSub_tend⟩
private lemma eq_of_convex_quad_min {a b t0 c : ℝ} (ht0 : t0 ∈ Set.Icc a b) (hc : c ∈ Set.Icc a b)
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ t ∈ Set.Icc a b, |t - t0| < δ → (t0 - c) ^ 2 ≤ (t - c) ^ 2) :
    t0 = c := by
  by_contra hne; have hpos : 0 < |c - t0| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let s := min (1 / 2 : ℝ) (δ / (2 * |c - t0|)); let t' := (1 - s) * t0 + s * c
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 : s * |c - t0| ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    hpos.le).trans_eq (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hpos.ne'])
  have hle := hmin t'
    ⟨by dsimp [t']; nlinarith [ht0.1, hc.1], by dsimp [t']; nlinarith [ht0.2, hc.2]⟩
    (by rw [show t' - t0 = s * (c - t0) by dsimp [t']; ring, abs_mul, abs_of_pos hs0]; linarith)
  rw [show (t' - c) ^ 2 = (1 - s) ^ 2 * (t0 - c) ^ 2 by dsimp [t']; ring] at hle
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), show (1 - s) ^ 2 < 1 by nlinarith]
/-- Pointwise convergence of the series truncation remainder on a compact feasible domain does
not imply convergence of truncated local minimizers to the strict interior untruncated minimizer,
even when all series terms are smooth and all partial sums are uniformly bounded. -/
theorem exists_counterexample_minimizerConvergence_pointwise :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p.ofLp 0 ∈ Set.Icc (-1) 1 ∧ p.ofLp 1 ∈ Set.Icc (-1) 1}
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let noiseVec : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let xTrue : EuclideanSpace ℝ (Fin 2) := 0
    ∃ (a : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (tSub : ℝ → ℝ),
      IsCompact Ω ∧ (∀ n, ContDiff ℝ ∞ (a n)) ∧ (∀ p, Summable (fun k ↦ a (k + 1) p)) ∧
      (∀ p, fullModel a p = p) ∧ ContDiff ℝ ∞ (fullModel a) ∧
      (∃ C, ∀ δ > 0, ∀ p ∈ Ω, ‖truncModel a (tSub δ) p‖ ≤ C) ∧
      (∀ p ∈ Ω, Tendsto (fun δ ↦ ‖covInvSqrt σ (remModel a (tSub δ) p)‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω ∧
        Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω 0) ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃! p, p ∈ Ω ∧
        IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω p) ∧
      ¬ ∃ xSub : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω ∧
          IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ)) ∧
        Tendsto xSub (𝓝[>] 0) (𝓝 0) := by
  intro Ω σ noiseVec xTrue
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let fSeq : ℕ → ES 2 → ES 2 := fun n p ↦
    lp2 ![p.ofLp 0 - (3 / 4 : ℝ) * χ ((n : ℝ) * p.ofLp 1), p.ofLp 1 - 1 / (n : ℝ)]
  let a : ℕ → ES 2 → ES 2 := fun n p ↦ telTerm (fun k ↦ fSeq k p) n
  let tSub : ℝ → ℝ := fun δ ↦ (⌈2 / δ⌉₊ : ℝ)
  have hfSeq_smooth n : ContDiff ℝ ∞ (fSeq n) := contDiff_toLp fun i ↦ by
    fin_cases i <;> [exact (contDiff_ofLp 0).sub (contDiff_const.mul
      (χ.contDiff.comp (contDiff_const.mul (contDiff_ofLp 1))));
      exact (contDiff_ofLp 1).sub contDiff_const]
  have hHasSum p : HasSum (fun k ↦ a (k + 1) p) p := by
    have hS0 : HasSum (fun k ↦ (a (k + 1) p).ofLp 0) (p.ofLp 0) :=
      (hasSum_telTerm_eventually_const
        (g := fun n ↦ p.ofLp 0 - (3 / 4 : ℝ) * χ ((n : ℝ) * p.ofLp 1))
        ((bump_eventually_zero_nat_mul χ rfl (p.ofLp 1)).mono fun _ h ↦ by simp [h])).congr_fun
        fun k ↦ by rcases k with _ | _ <;> simp [a, telTerm, fSeq]
    have hS1 : HasSum (fun k ↦ (a (k + 1) p).ofLp 1) (p.ofLp 1) := by
      rw [← hasSum_nat_add_iff' 1, show p.ofLp 1 - ∑ i ∈ Finset.range 1, (a (i + 1) p).ofLp 1 = 1
        by simp [a, telTerm, fSeq], hasSum_iff_tendsto_nat_of_nonneg]
      · have hS (M : ℕ) :
            ∑ m ∈ Finset.range M, (a (m + 2) p).ofLp 1 = 1 - 1 / ((M : ℝ) + 1) := by
          induction M with | zero => simp | succ M ih =>
            rw [Finset.sum_range_succ, ih]; simp [a, telTerm, fSeq]; ring
        simp_rw [hS]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      · intro m; simp [a, telTerm, fSeq]
        have hle : ((m : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le
            (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by linarith : (m : ℝ) + 1 ≤ (m : ℝ) + 2)
        linarith
    convert (hS0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hS1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) using 1 <;>
        [ext k i; ext i] <;> fin_cases i <;> simp
  have hFull_eq p : fullModel a p = p := fullModel_apply a p ▸ (hHasSum p).tsum_eq
  have hTrunc_eq {M : ℕ} (hM : 1 ≤ M) p : truncModel a (M : ℝ) p = fSeq M p :=
    tel_truncModel_natCast fSeq hM p
  have hχ1 : χ 1 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hUnique δ (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
      let pStar : ES 2 := lp2 ![3 / 4, 1 / (⌈2 / δ⌉₊ : ℝ)]
      (pStar ∈ Ω ∧ IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω pStar) ∧
      ∀ q, q ∈ Ω ∧ IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω q → q = pStar := by
    set M : ℕ := ⌈2 / δ⌉₊; have hM_ge3 : 3 ≤ M := ceil_two_div_ge_three hδ.1 hδ.2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let pStar : ES 2 := lp2 ![3 / 4, 1 / (M : ℝ)]
    have hObj q : regObj σ a xTrue (tSub δ) (noiseVec δ) q =
        (q.ofLp 0 - 3 / 4 * χ ((M : ℝ) * q.ofLp 1)) ^ 2 + (q.ofLp 1 - 1 / (M : ℝ)) ^ 2 := by
      rw [regObj_apply, hFull_eq]; change ‖covInvSqrt σ (truncModel a (M : ℝ) q - 0 - 0)‖ ^ 2 = _
      rw [hTrunc_eq (by omega), sub_zero, sub_zero, covInvSqrt_ones, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp [fSeq, sq_abs]
    have h1M_le : 1 / (M : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) hM_pos.le
    have hMm : (M : ℝ) * (M : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hM_pos.ne'
    refine ⟨⟨⟨⟨by simp; norm_num, by simp; norm_num⟩,
      ⟨by simpa [pStar] using (inv_nonneg.mpr hM_pos.le).trans' (by norm_num : (-1 : ℝ) ≤ 0),
        by simpa [pStar, one_div] using h1M_le⟩⟩, .of_forall fun q ↦ by
        rw [show regObj σ a xTrue (tSub δ) (noiseVec δ) pStar = 0 by
          rw [hObj]; simp [pStar, hMm, hχ1], hObj]; positivity⟩, fun q ⟨hq_mem, hq_loc⟩ ↦ ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hq_loc)
    have hq0 : q.ofLp 0 = 3 / 4 * χ ((M : ℝ) * q.ofLp 1) := eq_of_convex_quad_min hq_mem.1
      ⟨by nlinarith [χ.nonneg (x := (M : ℝ) * q.ofLp 1)],
        by nlinarith [χ.le_one (x := (M : ℝ) * q.ofLp 1)]⟩ hr_pos fun t ht hdist ↦ by
          have hle := hr (y := lp2 ![t, q.ofLp 1]) (by
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
            simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hdist) ⟨by simpa using ht,
              by simpa using hq_mem.2⟩
          rw [hObj, hObj] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
          linarith
    have hq1 : q.ofLp 1 = 1 / (M : ℝ) := by
      let γ : ℝ → ES 2 := fun y ↦ lp2 ![3 / 4 * χ ((M : ℝ) * y), y]
      have hγ : Continuous γ := (contDiff_toLp (D := Fin 2) (n := 0)
        (g := fun y ↦ ![3 / 4 * χ ((M : ℝ) * y), y]) fun i ↦ by
          fin_cases i
          · exact contDiff_const.mul (χ.contDiff.comp (contDiff_const.mul contDiff_id))
          · exact contDiff_id).continuous
      obtain ⟨δy, hδy_pos, hδy⟩ :=
        Metric.continuousAt_iff.mp (hγ.continuousAt (x := q.ofLp 1)) r hr_pos
      have hq_eq : q = γ (q.ofLp 1) := by ext i; fin_cases i <;> simp [γ, hq0]
      exact eq_of_convex_quad_min hq_mem.2
        ⟨(by positivity : (0 : ℝ) ≤ 1 / M).trans' (by norm_num), h1M_le⟩ hδy_pos
        fun y hy hdist ↦ by
          have hle := hr (y := γ y) (hq_eq ▸ hδy (by simpa [Real.dist_eq] using hdist))
            ⟨⟨by simp [γ]; nlinarith [χ.nonneg (x := (M : ℝ) * y)],
              by simp [γ]; nlinarith [χ.le_one (x := (M : ℝ) * y)]⟩, by simpa [γ] using hy⟩
          rw [hObj, hObj] at hle; simpa [γ, hq0] using hle
    ext i; fin_cases i <;> simp [hq0, hq1, hMm, hχ1]
  refine ⟨a, tSub, isCompact_box2, contDiff_telTerm hfSeq_smooth, fun p ↦ (hHasSum p).summable,
    hFull_eq, (funext hFull_eq : fullModel a = id) ▸ contDiff_id, ⟨4, fun δ hδ p hp ↦ ?_⟩,
    fun p _ ↦ tel_pointwise_rem_tendsto_zero (gSeq := fSeq) hFull_eq (fun hM ↦ hTrunc_eq hM)
      (fun q ↦ tendsto_toLp fun i ↦ by
        fin_cases i
        · exact (tendsto_const_nhds (x := q.ofLp 0)).congr'
            ((bump_eventually_zero_nat_mul χ rfl (q.ofLp 1)).mono fun n hn ↦ by simp [hn])
        · simpa [one_div] using
            (tendsto_const_nhds (x := q.ofLp 1)).sub tendsto_one_div_atTop_nhds_zero_nat) p,
    ⟨mem_interior_box2 (by norm_num) (by norm_num),
      strictMin_id_covInvSqrt ⟨by simp, by simp⟩ hFull_eq⟩,
    fun δ hδ ↦ ⟨_, (hUnique δ hδ).1, (hUnique δ hδ).2⟩, ?_⟩
  · have hM1 : 1 ≤ ⌈2 / δ⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    rw [hTrunc_eq hM1 p, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [fSeq, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have h1 := abs_le.mp (tel_norm_bump_bound χ hM1 (y := 0) hp.2).2
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
      nlinarith [hp.1.1, hp.1.2, h1.1, h1.2,
        χ.nonneg (x := (⌈2 / δ⌉₊ : ℝ) * p.ofLp 1), χ.le_one (x := (⌈2 / δ⌉₊ : ℝ) * p.ofLp 1)]⟩
  · rintro ⟨xSub, hxSub_loc, hxSub_tend⟩
    have h0 : Tendsto (fun δ ↦ (xSub δ).ofLp 0) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa [Function.comp_def] using
        ((contDiff_ofLp (n := 0) (D := 2) 0).continuous.tendsto 0).comp hxSub_tend
    exact absurd (tendsto_nhds_unique (tendsto_const_nhds (x := (3 / 4 : ℝ)))
      (h0.congr' ((hxSub_loc.and (ev_pos.and (mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)))).mono fun δ ⟨hloc, hδ0, hδ1⟩ ↦ by
          rw [(hUnique δ ⟨hδ0, hδ1⟩).2 (xSub δ) hloc]; simp))) (by norm_num)

/-! ### 2. Corollary 4.6 and Pointwise Counterexample -/
/-- Three-term triangle inequality bounding the weighted truncated residual by the untruncated
residual, truncation remainder, and noise norm. -/
theorem norm_covInvSqrt_trunc_sub_le {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)‖ ≤
      ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ +
        ‖covInvSqrt σ (remModel a t x)‖ + ‖covInvSqrt σ δVec‖ := by
  rw [show truncModel a t x - fullModel a xTrue - δVec = (fullModel a x - fullModel a xTrue) -
      remModel a t x - δVec by rw [remModel_apply]; abel, map_sub, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
/-- Reverse three-term triangle inequality bounding the weighted untruncated residual by the
truncated residual, truncation remainder, and noise norm. -/
theorem norm_covInvSqrt_full_sub_le {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ ≤
      ‖covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)‖ +
        ‖covInvSqrt σ (remModel a t x)‖ + ‖covInvSqrt σ δVec‖ := by
  rw [show fullModel a x - fullModel a xTrue = (truncModel a t x - fullModel a xTrue - δVec) +
      remModel a t x + δVec by rw [remModel_apply]; abel, map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
/-- Along any feasible curve converging to a zero-residual point of the untruncated model, the
weighted truncated noisy residual converges to zero under uniform remainder decay and vanishing
noise. -/
theorem cor_minima_behavior {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf : EuclideanSpace ℝ (Fin D)} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {tSub : ℝ → ℝ} {noiseVec : ℝ → EuclideanSpace ℝ (Fin N)} {xSub : ℝ → EuclideanSpace ℝ (Fin D)}
    (hxInf : xInf ∈ Ω) (hFull : ContinuousOn (fullModel a) Ω)
    (hNoise : Tendsto (fun δ ↦ ‖covInvSqrt σ (noiseVec δ)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hRem : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Ω, ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2 < ε)
    (hxSub_mem : ∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω) (hxSub_tend : Tendsto xSub (𝓝[>] 0) (𝓝 xInf))
    (hZeroRes : ‖covInvSqrt σ (fullModel a xInf - fullModel a xTrue)‖ = 0) :
    Tendsto (fun δ ↦
      ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := (hZeroRes ▸ (contOn_norm_covInvSqrt_sub (σ := σ) (xTrue := xTrue)
    hFull xInf hxInf).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxSub_tend hxSub_mem)
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun δ ↦ norm_covInvSqrt_trunc_sub_le σ a xTrue (tSub δ) (noiseVec δ) (xSub δ)) ?_
  simpa using (h1.add (tendsto_rem_along hRem hxSub_mem)).add
    (tendsto_norm_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _) hNoise)
/-- Under pointwise (non-uniform) convergence of the truncation remainder on a compact domain, a
curve of strict interior local minimizers can converge to a zero-residual untruncated minimizer
while maintaining constant nonzero residual `1`. -/
theorem exists_counterexample_minimaBehavior_pointwise :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {p | p.ofLp 0 ∈ Set.Icc (-1) 1}
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let noiseVec : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let xTrue : EuclideanSpace ℝ (Fin 1) := 0
    ∃ (a : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (tSub : ℝ → ℝ) (xSub : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsCompact Ω ∧ (∀ n, ContDiff ℝ ∞ (a n)) ∧ (∀ p, Summable (fun k ↦ a (k + 1) p)) ∧
      (∀ p, fullModel a p = p) ∧ (∃ C, ∀ δ > 0, ∀ p ∈ Ω, ‖truncModel a (tSub δ) p‖ ≤ C) ∧
      (∀ p ∈ Ω, Tendsto (fun δ ↦ ‖covInvSqrt σ (remModel a (tSub δ) p)‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
      ((0 : EuclideanSpace ℝ (Fin 1)) ∈ interior Ω ∧
        Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω 0 ∧
        ‖covInvSqrt σ (fullModel a 0 - fullModel a xTrue)‖ = 0) ∧
      (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ interior Ω ∧
        Optimization.IsStrictLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ)) ∧
      Tendsto xSub (𝓝[>] 0) (𝓝 0) ∧
      (∀ δ > 0,
        ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ = 1) ∧
      ¬ Tendsto (fun δ ↦
        ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖)
        (𝓝[>] 0) (𝓝 0) := by
  intro Ω σ noiseVec xTrue
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let gS : ℕ → ES 1 → ES 1 := fun n p ↦ lp2 fun _ ↦ (1 - χ ((n : ℝ) * p.ofLp 0)) * p.ofLp 0 +
    χ ((n : ℝ) * p.ofLp 0) * (1 + (p.ofLp 0 - 1 / (n : ℝ)) ^ 2)
  let a : ℕ → ES 1 → ES 1 := fun n p ↦ telTerm (fun k ↦ gS k p) n
  let tSub : ℝ → ℝ := fun δ ↦ (⌈2 / δ⌉₊ : ℝ)
  let xSub : ℝ → ES 1 := fun δ ↦ lp2 fun _ ↦ if 0 < δ then 1 / (⌈2 / δ⌉₊ : ℝ) else 0
  have hΩ_c : IsCompact Ω := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_Icc.preimage (contDiff_ofLp (n := 0) 0).continuous) fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]; exact abs_le.mpr ⟨hp.1, hp.2⟩
  have hg_sm n : ContDiff ℝ ∞ (gS n) :=
    have hϕ := χ.contDiff.comp (contDiff_const.mul (contDiff_ofLp (D := 1) 0))
    contDiff_toLp fun _ ↦ ((contDiff_const.sub hϕ).mul (contDiff_ofLp 0)).add
      (hϕ.mul (contDiff_const.add (((contDiff_ofLp 0).sub contDiff_const).pow 2)))
  have hg_ev p : ∀ᶠ n : ℕ in atTop, gS n p = p := (bump_eventually_zero_nat_mul χ rfl
    (p.ofLp 0)).mono fun n hn ↦ by ext i; fin_cases i; simp [gS, hn]
  have hHasSum p : HasSum (fun k ↦ a (k + 1) p) p := hasSum_telTerm_eventually_const (hg_ev p)
  have hFull_eq p : fullModel a p = p := fullModel_apply a p ▸ (hHasSum p).tsum_eq
  have hTrunc_eq {M : ℕ} (hM : 1 ≤ M) p : truncModel a (M : ℝ) p = gS M p :=
    tel_truncModel_natCast gS hM p
  have hχ1 : χ 1 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hRes1 δ (hδ : 0 < δ) :
      ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ = 1 := by
    rw [hFull_eq]; change ‖covInvSqrt σ (truncModel a (⌈2 / δ⌉₊ : ℝ) (xSub δ) - 0 - 0)‖ = 1
    rw [hTrunc_eq (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))), sub_zero, sub_zero,
      covInvSqrt_ones, norm_fin1_eq_abs]; simp [gS, xSub, hδ, hχ1]
  refine ⟨a, tSub, xSub, hΩ_c, contDiff_telTerm hg_sm, fun p ↦ (hHasSum p).summable, hFull_eq,
    ⟨6, fun δ hδ p hp ↦ ?_⟩, fun p _ ↦ tel_pointwise_rem_tendsto_zero (gSeq := gS) hFull_eq
      (fun hM ↦ hTrunc_eq hM) (fun p ↦ tendsto_const_nhds.congr'
        ((hg_ev p).mono fun _ h ↦ h.symm)) p,
    ⟨mem_interior_iff_mem_nhds.mpr ((contDiff_ofLp (n := 0) 0).continuous.continuousAt
      |>.preimage_mem_nhds (Icc_mem_nhds (by simp) (by simp))),
      strictMin_id_covInvSqrt ⟨by simp, by simp⟩ hFull_eq, by simp [xTrue]⟩, ?_, ?_, hRes1, ?_⟩
  · have hM1 : 1 ≤ ⌈2 / δ⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    rw [show truncModel a (tSub δ) p = gS ⌈2 / δ⌉₊ p from hTrunc_eq hM1 p, norm_fin1_eq_abs]
    simp only [gS]
    obtain ⟨h01, hsq⟩ := tel_norm_bump_bound χ hM1 (y := (⌈2 / δ⌉₊ : ℝ) * p.ofLp 0) hp
    have h2 : (p.ofLp 0 - 1 / (⌈2 / δ⌉₊ : ℝ)) ^ 2 ≤ 4 :=
      (sq_abs _).symm.trans_le (by nlinarith [abs_nonneg (p.ofLp 0 - 1 / (⌈2 / δ⌉₊ : ℝ)), hsq])
    have h02 : |χ ((⌈2 / δ⌉₊ : ℝ) * p.ofLp 0) * (1 + (p.ofLp 0 - 1 / (⌈2 / δ⌉₊ : ℝ)) ^ 2)| ≤ 5 :=
      (abs_mul _ _).trans_le <| by
        rw [abs_of_nonneg χ.nonneg, abs_of_nonneg (by positivity)]
        nlinarith [χ.le_one (x := (⌈2 / δ⌉₊ : ℝ) * p.ofLp 0)]
    exact (abs_add_le _ _).trans (by linarith)
  · filter_upwards [ev_pos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with δ hδ0 hδ1
    set M : ℕ := ⌈2 / δ⌉₊ with hM_def; have hM_ge3 : 3 ≤ M := ceil_two_div_ge_three hδ0 hδ1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hx_val : (xSub δ).ofLp 0 = 1 / (M : ℝ) := by simp [xSub, hδ0, ← hM_def]
    have hx_int : xSub δ ∈ interior Ω := mem_interior_iff_mem_nhds.mpr
      ((contDiff_ofLp (n := 0) 0).continuous.continuousAt.preimage_mem_nhds (Icc_mem_nhds
        (by rw [hx_val]; linarith [div_pos zero_lt_one hM_pos])
        (by rw [hx_val]; exact (div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : 1 < M)))))
    refine ⟨hx_int, interior_subset hx_int, Metric.eventually_nhds_iff.mpr
      ⟨1 / (4 * (M : ℝ)), by positivity, fun y hy _ hy_ne ↦ ?_⟩⟩
    have hy_dist : |y.ofLp 0 - 1 / (M : ℝ)| < 1 / (4 * (M : ℝ)) := by
      rw [dist_eq_norm, norm_fin1_eq_abs] at hy; simpa [hx_val] using hy
    have hχ_y : χ ((M : ℝ) * y.ofLp 0) = 1 := χ.one_of_mem_closedBall <| by
      rw [Metric.mem_closedBall, Real.dist_eq, show (M : ℝ) * y.ofLp 0 - 1 =
          (M : ℝ) * (y.ofLp 0 - 1 / (M : ℝ)) by field_simp [hM_pos.ne'], abs_mul,
        abs_of_pos hM_pos]
      nlinarith [mul_lt_mul_of_pos_left hy_dist hM_pos,
        show (M : ℝ) * (1 / (4 * (M : ℝ))) = 1 / 4 by field_simp [hM_pos.ne']]
    rw [regObj_apply, hRes1 δ hδ0, one_pow, show regObj σ a xTrue (tSub δ) (noiseVec δ) y =
        (1 + (y.ofLp 0 - 1 / (M : ℝ)) ^ 2) ^ 2 by
      rw [regObj_apply, hFull_eq]; change ‖covInvSqrt σ (truncModel a (M : ℝ) y - 0 - 0)‖ ^ 2 = _
      rw [hTrunc_eq (by omega : 1 ≤ M), sub_zero, sub_zero, covInvSqrt_ones, norm_fin1_eq_abs,
        sq_abs]; simp only [gS, hχ_y, sub_self, zero_mul, zero_add, one_mul]]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr fun h0 : y.ofLp 0 = 1 / (M : ℝ) ↦
      hy_ne (by ext i; fin_cases i; simpa [hx_val] using h0))]
  · exact tendsto_toLp fun i ↦ by
      fin_cases i; exact (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_ceil_two_div).congr'
        (ev_pos.mono fun δ hδ ↦ by simp [hδ])
  · exact fun hT ↦ absurd (tendsto_nhds_unique tendsto_const_nhds
      (hT.congr' (ev_pos.mono fun δ hδ ↦ hRes1 δ hδ))) one_ne_zero

/-! ### 3. Zero-Residual Minimizer Set, Limit Set, and Proposition 4.7 -/
/-- Set of constrained local minimizers of the noise-free untruncated objective on `Ω` whose
weighted forward-model residual vanishes. -/
def zeroResidualMinSet {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (Ω : Set (EuclideanSpace ℝ (Fin D))) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {x ∈ Ω | IsLocalMinOn (untruncObj σ a xTrue) Ω x ∧
    ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ = 0}
theorem zeroResidualMinSet_def {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (Ω : Set (EuclideanSpace ℝ (Fin D))) :
    zeroResidualMinSet σ a xTrue Ω = {x ∈ Ω | IsLocalMinOn (untruncObj σ a xTrue) Ω x ∧
      ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ = 0} := by rfl
@[simp, grind =]
theorem mem_zeroResidualMinSet_iff {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ zeroResidualMinSet σ a xTrue Ω ↔ x ∈ Ω ∧ IsLocalMinOn (untruncObj σ a xTrue) Ω x ∧
      ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ = 0 := by rfl

/-- Set of limit points as `δ → 0⁺` of feasible local minimizer curves of the truncated noisy
regression objective along which the weighted truncated residual tends to zero. -/
def zeroResidualLimitSet {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (tSub : ℝ → ℝ) (noiseVec : ℝ → EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin D)) :=
  {xLim | ∃ xSub : ℝ → EuclideanSpace ℝ (Fin D),
    (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω ∧
      IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ)) ∧
    Tendsto (fun δ ↦ ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue -
      noiseVec δ)‖) (𝓝[>] 0) (𝓝 0) ∧ Tendsto xSub (𝓝[>] 0) (𝓝 xLim)}
theorem zeroResidualLimitSet_def {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (tSub : ℝ → ℝ) (noiseVec : ℝ → EuclideanSpace ℝ (Fin N)) :
    zeroResidualLimitSet σ a xTrue Ω tSub noiseVec =
      {xLim | ∃ xSub : ℝ → EuclideanSpace ℝ (Fin D),
        (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω ∧
          IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ)) ∧
        Tendsto (fun δ ↦ ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue -
          noiseVec δ)‖) (𝓝[>] 0) (𝓝 0) ∧ Tendsto xSub (𝓝[>] 0) (𝓝 xLim)} := by rfl
@[simp, grind =]
theorem mem_zeroResidualLimitSet_iff {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (tSub : ℝ → ℝ) (noiseVec : ℝ → EuclideanSpace ℝ (Fin N))
    (xLim : EuclideanSpace ℝ (Fin D)) :
    xLim ∈ zeroResidualLimitSet σ a xTrue Ω tSub noiseVec ↔
      ∃ xSub : ℝ → EuclideanSpace ℝ (Fin D),
        (∀ᶠ δ in 𝓝[>] 0, xSub δ ∈ Ω ∧
          IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ)) ∧
        Tendsto (fun δ ↦ ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue -
          noiseVec δ)‖) (𝓝[>] 0) (𝓝 0) ∧ Tendsto xSub (𝓝[>] 0) (𝓝 xLim) := by rfl
private lemma mem_zeroResidualMinSet_of_norm_eq_zero {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → ES D → ES N} {xTrue x : ES D} {Ω : Set (ES D)}
    (hx : x ∈ Ω) (h0 : ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ = 0) :
    x ∈ zeroResidualMinSet σ a xTrue Ω :=
  ⟨hx, .of_forall fun _ ↦ by
    rw [untruncObj_apply, untruncObj_apply, h0, zero_pow two_ne_zero]; exact sq_nonneg _, h0⟩
/-- When the zero-residual local minimizers of the untruncated objective form a discrete subset
of a compact domain `Ω`, they are finite in number, coincide with the zero-residual limit set of
truncated noisy local minimizers, and any family of approximating branches has positive pairwise
separation for all sufficiently small positive noise levels. -/
theorem prop_minima_isolated {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue : EuclideanSpace ℝ (Fin D)} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {tSub : ℝ → ℝ} {noiseVec : ℝ → EuclideanSpace ℝ (Fin N)}
    (hΩ : IsCompact Ω) (hFull : ContinuousOn (fullModel a) Ω)
    (hTrunc : ∀ δ > 0, ContinuousOn (truncModel a (tSub δ)) Ω)
    (hNoise : Tendsto (fun δ ↦ ‖covInvSqrt σ (noiseVec δ)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hRem : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Ω, ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2 < ε)
    (hDisc : DiscreteTopology (zeroResidualMinSet σ a xTrue Ω)) :
    Set.Finite (zeroResidualMinSet σ a xTrue Ω) ∧
    zeroResidualLimitSet σ a xTrue Ω tSub noiseVec = zeroResidualMinSet σ a xTrue Ω ∧
    ∀ xBranch : zeroResidualMinSet σ a xTrue Ω → ℝ → EuclideanSpace ℝ (Fin D),
      (∀ k, Tendsto (xBranch k) (𝓝[>] 0) (𝓝 k.1)) →
      ∃ δMax > 0, ∀ δ ∈ Set.Ioc 0 δMax,
        ∀ i j : zeroResidualMinSet σ a xTrue Ω, i ≠ j → 0 < ‖xBranch i δ - xBranch j δ‖ := by
  let S := zeroResidualMinSet σ a xTrue Ω
  have hS_comp : IsCompact S := hΩ.of_isClosed_subset ((show S = Ω ∩
      (fun y ↦ ‖covInvSqrt σ (fullModel a y - fullModel a xTrue)‖) ⁻¹' {0} from Set.ext fun _ ↦
        ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ mem_zeroResidualMinSet_of_norm_eq_zero h.1 h.2⟩) ▸
      (contOn_norm_covInvSqrt_sub hFull).preimage_isClosed_of_isClosed hΩ.isClosed
        isClosed_singleton) fun _ h ↦ h.1
  have : Finite S := Set.finite_univ_iff.mp
    (isCompact_iff_compactSpace.mp hS_comp).isCompact_univ.finite_of_discrete
  refine ⟨Set.toFinite S, Set.Subset.antisymm (fun xLim ⟨xSub, hxL, hxR, hxT⟩ ↦ ?_)
    (fun xInf hxInf ↦ ?_), fun xBranch hBranch ↦ exists_Ioc_of_eventually_nhdsWithin
      (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_)⟩
  · have hxMem := hxL.mono fun _ h ↦ h.1; have hxLim_Ω := hΩ.isClosed.mem_of_tendsto hxT hxMem
    refine mem_zeroResidualMinSet_of_norm_eq_zero hxLim_Ω (tendsto_nhds_unique
      ((contOn_norm_covInvSqrt_sub (σ := σ) (xTrue := xTrue) hFull xLim hxLim_Ω).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxT hxMem)) (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun δ ↦ norm_covInvSqrt_full_sub_le σ a xTrue (tSub δ)
        (noiseVec δ) (xSub δ)) (by
          simpa using (hxR.add (tendsto_rem_along hRem hxMem)).add
            (tendsto_norm_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _) hNoise))))
  · obtain ⟨U, hU_open, hU_eq⟩ :=
      isOpen_induced_iff.mp (isOpen_discrete ({⟨xInf, hxInf⟩} : Set S))
    have hStrict : Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xInf :=
      ⟨hxInf.1, eventually_of_mem (hU_open.mem_nhds (show (⟨xInf, hxInf⟩ : S) ∈
        (Subtype.val ⁻¹' U : Set S) from hU_eq ▸ rfl)) fun y hyU hyΩ hyne ↦ by
          rw [untruncObj_apply, untruncObj_apply, hxInf.2.2, zero_pow two_ne_zero]
          exact sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ hyne (congr_arg Subtype.val
            (show (⟨y, mem_zeroResidualMinSet_of_norm_eq_zero hyΩ h0.symm⟩ : S) ∈
              ({⟨xInf, hxInf⟩} : Set S) from hU_eq ▸ hyU)))⟩
    obtain ⟨xSub, hxL, hxT⟩ :=
      exists_constrained_localMin_tendsto hΩ hFull hTrunc hNoise hRem hStrict
    exact ⟨xSub, hxL, cor_minima_behavior hxInf.1 hFull hNoise hRem (hxL.mono fun _ h ↦ h.1)
      hxT hxInf.2.2, hxT⟩
  · by_cases hij : i = j
    · exact .of_forall fun _ h ↦ False.elim (h hij)
    · exact (((hBranch i).sub (hBranch j)).norm.eventually (lt_mem_nhds (norm_pos_iff.mpr
        (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hij))))).mono fun _ h _ ↦ h

/-! ### 4. Proposition 4.8 (Approximation Error Estimate) and Degenerate-Hessian Counterexample -/
private lemma grad_eq_zero_of_locMinOn {D : ℕ} {f : ES D → ℝ} {Ω : Set (ES D)} {x : ES D}
    (hx : x ∈ interior Ω) (hm : IsLocalMinOn f Ω x) : ∇ f x = 0 := by
  rw [gradient, (hm.isLocalMin (mem_interior_iff_mem_nhds.mp hx)).fderiv_eq_zero, map_zero]
/-- First-order variational gradient inequality comparing the gradient of the perturbation
objective at a truncated minimizer against the gradient increment of the untruncated objective. -/
theorem pertObj_gradient_ineq {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf xSub : EuclideanSpace ℝ (Fin D)} {t : ℝ} {δVec : EuclideanSpace ℝ (Fin N)}
    (hDiffF : DifferentiableAt ℝ (untruncObj σ a xTrue) xSub)
    (hDiffH : DifferentiableAt ℝ (pertObj σ a xTrue t δVec) xSub)
    (hFirstInf : 0 ≤ ⟪∇ (untruncObj σ a xTrue) xInf, xSub - xInf⟫_ℝ)
    (hFirstSub : 0 ≤ ⟪∇ (regObj σ a xTrue t δVec) xSub, xInf - xSub⟫_ℝ) :
    ⟪∇ (untruncObj σ a xTrue) xInf - ∇ (untruncObj σ a xTrue) xSub, xInf - xSub⟫_ℝ ≤
      ⟪∇ (pertObj σ a xTrue t δVec) xSub, xInf - xSub⟫_ℝ := by
  have hGradAdd : ∇ (regObj σ a xTrue t δVec) xSub =
      ∇ (untruncObj σ a xTrue) xSub + ∇ (pertObj σ a xTrue t δVec) xSub := by
    rw [funext (regObj_eq_untruncObj_add_pertObj σ a xTrue t δVec),
      gradient, fderiv_fun_add hDiffF hDiffH, map_add]; rfl
  rw [hGradAdd, inner_add_left] at hFirstSub; rw [inner_sub_left]
  linarith [show 0 ≤ -⟪∇ (untruncObj σ a xTrue) xInf, xInf - xSub⟫_ℝ by
    simpa [← inner_neg_right, neg_sub] using hFirstInf]

/-- Positive-definite Hessian distance estimate bounding `‖xInf - xSub‖` by a constant multiple of
`‖∇ (pertObj ...) xSub‖` near a strict nondegenerate local minimizer `xInf`. -/
theorem norm_sub_le_norm_gradient_pertObj {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf : EuclideanSpace ℝ (Fin D)} (hC2 : ContDiffAt ℝ 2 (untruncObj σ a xTrue) xInf)
    (hHess : (Optimization.hessianMatrix (untruncObj σ a xTrue) xInf).PosDef) :
    ∃ K > 0, ∀ᶠ xSub in 𝓝 xInf, ∀ (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N)),
      DifferentiableAt ℝ (untruncObj σ a xTrue) xSub →
      DifferentiableAt ℝ (pertObj σ a xTrue t δVec) xSub →
      0 ≤ ⟪∇ (untruncObj σ a xTrue) xInf, xSub - xInf⟫_ℝ →
      0 ≤ ⟪∇ (regObj σ a xTrue t δVec) xSub, xInf - xSub⟫_ℝ →
      ‖xInf - xSub‖ ≤ K * ‖∇ (pertObj σ a xTrue t δVec) xSub‖ := by
  set F := untruncObj σ a xTrue
  obtain ⟨c, hc_pos, hCoerc⟩ :
      ∃ c > 0, ∀ v : ES D, c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator F xInf v, v⟫_ℝ := by
    by_cases hD : D = 0
    · subst hD; exact ⟨1, zero_lt_one, fun v ↦ by simp [Subsingleton.elim v 0]⟩
    obtain ⟨u, _, huMin⟩ := (isCompact_sphere (0 : ES D) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hD⟩ (1 : ℝ), by simp⟩
      (Continuous.inner (E := ES D) (𝕜 := ℝ) (TauCeti.hessianOperator F xInf).continuous
        continuous_id).continuousOn
    have hq_pos : 0 < ⟪TauCeti.hessianOperator F xInf u, u⟫_ℝ := by
      rw [TauCeti.inner_hessianOperator_left, Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
      exact hHess.dotProduct_mulVec_pos fun h0 ↦ by
        have : u = 0 := by ext i; exact congr_fun h0 i
        simp_all
    refine ⟨_, hq_pos, fun v ↦ ?_⟩; rcases eq_or_ne v 0 with rfl | hv; · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hqw : ⟪TauCeti.hessianOperator F xInf u, u⟫_ℝ ≤
        ⟪TauCeti.hessianOperator F xInf (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ := huMin (Metric.mem_sphere.mpr
      (by rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvn,
        inv_mul_cancel₀ hvn.ne']))
    rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial] at hqw
    exact (mul_le_mul_of_nonneg_right hqw (sq_nonneg ‖v‖)).trans_eq (by field_simp [hvn.ne'])
  refine ⟨2 / c, by positivity, (Asymptotics.isLittleO_iff.mp hC2.hasFDerivAt_gradient.isLittleO
    (half_pos hc_pos)).mono fun xSub hxSub t δVec hDF hDH hFI hFS ↦ ?_⟩
  set w := ∇ F xSub - ∇ F xInf - TauCeti.hessianOperator F xInf (xSub - xInf)
  have hLower : (c / 2) * ‖xInf - xSub‖ ^ 2 ≤ ⟪∇ F xInf - ∇ F xSub, xInf - xSub⟫_ℝ := by
    have h2 : ⟪w, xInf - xSub⟫_ℝ ≤ (c / 2) * ‖xInf - xSub‖ ^ 2 :=
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans ((mul_le_mul_of_nonneg_right
        (by simpa only [w, norm_sub_rev] using hxSub) (norm_nonneg _)).trans_eq (by ring))
    rw [show ∇ F xInf - ∇ F xSub = TauCeti.hessianOperator F xInf (xInf - xSub) - w from by
      rw [← neg_sub xSub xInf, map_neg]; dsimp [w]; abel, inner_sub_left]
    linarith [hCoerc (xInf - xSub)]
  have hUpper := (pertObj_gradient_ineq hDF hDH hFI hFS).trans
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  by_cases h0 : ‖xInf - xSub‖ = 0; · rw [h0]; positivity
  exact (mul_le_mul_of_nonneg_left (by
    nlinarith [lt_of_le_of_ne (norm_nonneg (xInf - xSub)) (Ne.symm h0)] :
      (c / 2) * ‖xInf - xSub‖ ≤ ‖∇ (pertObj σ a xTrue t δVec) xSub‖)
    (by positivity : (0 : ℝ) ≤ 2 / c)).trans_eq' (by field_simp [hc_pos.ne'])
private lemma gradient_norm_sq_covInvSqrt_sub {D N : ℕ} (σ : Fin N → ℝ)
    {h : ES D → ES N} {c : ES N} {x : ES D} (hh : DifferentiableAt ℝ h x) :
    ∇ (fun y ↦ ‖covInvSqrt σ (h y - c)‖ ^ 2) x =
      (2 : ℝ) • adjoint (covInvSqrt σ ∘L fderiv ℝ h x) (covInvSqrt σ (h x - c)) := by
  have hsq : HasFDerivAt (fun y ↦ ‖covInvSqrt σ (h y - c)‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (covInvSqrt σ (h x - c)) ∘L (covInvSqrt σ ∘L fderiv ℝ h x)) x :=
    ((covInvSqrt σ).hasFDerivAt.comp x (hh.hasFDerivAt.sub_const c)).norm_sq
  apply ext_inner_right ℝ; intro v
  change InnerProductSpace.toDual ℝ (ES D) (∇ (fun y ↦ ‖covInvSqrt σ (h y - c)‖ ^ 2) x) v = _
  rw [toDual_gradient, hsq.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_comp, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, inner_smul_left,
    starRingEnd_apply, star_trivial]
/-- Explicit adjoint-Jacobian formula for the gradient of the objective perturbation `pertObj`. -/
theorem gradient_pertObj_eq {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin D)} (hDiffFull : DifferentiableAt ℝ (fullModel a) x)
    (hDiffTrunc : DifferentiableAt ℝ (truncModel a t) x) :
    ∇ (pertObj σ a xTrue t δVec) x = (2 : ℝ) •
      (ContinuousLinearMap.adjoint (covInvSqrt σ ∘L fderiv ℝ (remModel a t) x)
          (covInvSqrt σ (remModel a t x)) -
        ContinuousLinearMap.adjoint (covInvSqrt σ ∘L fderiv ℝ (remModel a t) x)
          (covInvSqrt σ (fullModel a x - fullModel a xTrue - δVec)) -
        ContinuousLinearMap.adjoint (covInvSqrt σ ∘L fderiv ℝ (fullModel a) x)
          (covInvSqrt σ (remModel a t x)) -
        ContinuousLinearMap.adjoint (covInvSqrt σ ∘L fderiv ℝ (fullModel a) x)
          (covInvSqrt σ δVec)) := by
  have hGradReg : ∇ (regObj σ a xTrue t δVec) x = (2 : ℝ) •
      adjoint (covInvSqrt σ ∘L fderiv ℝ (truncModel a t) x)
        (covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)) := by
    rw [show regObj σ a xTrue t δVec = fun y ↦ ‖covInvSqrt σ (truncModel a t y -
        (fullModel a xTrue + δVec))‖ ^ 2 from funext fun y ↦ by rw [regObj_apply, sub_sub],
      gradient_norm_sq_covInvSqrt_sub σ hDiffTrunc, sub_sub]
  have hGradUn : ∇ (untruncObj σ a xTrue) x = (2 : ℝ) • adjoint (covInvSqrt σ ∘L
      fderiv ℝ (fullModel a) x) (covInvSqrt σ (fullModel a x - fullModel a xTrue)) :=
    (funext fun y ↦ untruncObj_apply σ a xTrue y : untruncObj σ a xTrue = _) ▸
      gradient_norm_sq_covInvSqrt_sub σ hDiffFull
  have hAdjT : adjoint (covInvSqrt σ ∘L fderiv ℝ (truncModel a t) x) = adjoint (covInvSqrt σ ∘L
      fderiv ℝ (fullModel a) x) - adjoint (covInvSqrt σ ∘L fderiv ℝ (remModel a t) x) := by
    rw [show truncModel a t = fun y ↦ fullModel a y - remModel a t y from funext fun y ↦ by
      rw [remModel_apply, sub_sub_cancel], fderiv_fun_sub hDiffFull
      (remModel_def a t ▸ hDiffFull.sub hDiffTrunc), comp_sub, map_sub]
  rw [show ∇ (pertObj σ a xTrue t δVec) x = ∇ (regObj σ a xTrue t δVec) x -
      ∇ (untruncObj σ a xTrue) x from by
        rw [pertObj_def]; simp only [gradient, fderiv_fun_sub (regObj_def σ a xTrue t δVec ▸
          ((covInvSqrt σ).differentiableAt.comp x
            ((hDiffTrunc.sub_const _).sub_const _)).norm_sq ℝ) (untruncObj_def σ a xTrue ▸
          ((covInvSqrt σ).differentiableAt.comp x (hDiffFull.sub_const _)).norm_sq ℝ),
          map_sub],
    hGradReg, hGradUn, hAdjT, ← smul_sub, show truncModel a t x - fullModel a xTrue - δVec =
      (fullModel a x - fullModel a xTrue - δVec) - remModel a t x by rw [remModel_apply]; abel]
  congr 1; simp only [sub_apply, map_sub]; abel

/-- Quantitative linear approximation error estimate: near a strict interior local minimizer
with positive-definite Hessian, when the remainder Jacobians stay uniformly bounded along the
converging local minimizer curve `xSub`, the error `‖xInf - xSub δ‖` is bounded by a positive
linear combination of the weighted residual, truncation remainder, and noise norm. -/
theorem prop_approx_estimate {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf : EuclideanSpace ℝ (Fin D)} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {tSub : ℝ → ℝ} {noiseVec : ℝ → EuclideanSpace ℝ (Fin N)}
    {xSub : ℝ → EuclideanSpace ℝ (Fin D)} (hFull : ContDiff ℝ 2 (fullModel a))
    (hTruncDiff : ∀ᶠ δ in 𝓝[>] 0, DifferentiableAt ℝ (truncModel a (tSub δ)) (xSub δ))
    (hRemJac : ∃ M : ℝ, ∀ᶠ δ in 𝓝[>] 0, ‖fderiv ℝ (remModel a (tSub δ)) (xSub δ)‖ ≤ M)
    (hxInf_int : xInf ∈ interior Ω) (hxInf_min : IsLocalMinOn (untruncObj σ a xTrue) Ω xInf)
    (hHess : (Optimization.hessianMatrix (untruncObj σ a xTrue) xInf).PosDef)
    (hxSub_min : ∀ᶠ δ in 𝓝[>] 0, IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ))
    (hxSub_tend : Tendsto xSub (𝓝[>] 0) (𝓝 xInf)) :
    ∃ w₁ > 0, ∃ w₂ > 0, ∃ w₃ > 0, ∃ ρMax > 0, ∀ δ ∈ Set.Ioc 0 ρMax,
      ‖xInf - xSub δ‖ ≤
        w₁ * ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ +
        w₂ * ‖covInvSqrt σ (remModel a (tSub δ) (xSub δ))‖ +
        w₃ * ‖covInvSqrt σ (noiseVec δ)‖ := by
  have hUntruncC2 : ContDiff ℝ 2 (untruncObj σ a xTrue) := untruncObj_def σ a xTrue ▸
    ((covInvSqrt σ).contDiff.comp (hFull.sub contDiff_const)).norm_sq ℝ
  obtain ⟨K, hK_pos, hDist_ev⟩ := norm_sub_le_norm_gradient_pertObj hUntruncC2.contDiffAt hHess
  obtain ⟨M, hM_ev⟩ := hRemJac
  set S₁ : ℝ := ‖covInvSqrt σ‖ * max M 0 + 1; have hS1_pos : 0 < S₁ := by positivity
  set S₂ : ℝ := ‖covInvSqrt σ ∘L fderiv ℝ (fullModel a) xInf‖ + 1
  have hS2_ev := ((((continuous_norm.comp ((compL ℝ _ _ _ (covInvSqrt σ)).continuous.comp
    (hFull.continuous_fderiv (by norm_num)))).continuousAt (x := xInf)).eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le)
  have hEv : ∀ᶠ δ in 𝓝[>] 0, ‖xInf - xSub δ‖ ≤ (2 * K * S₁) *
        ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ +
      (2 * K * (2 * S₁ + S₂)) * ‖covInvSqrt σ (remModel a (tSub δ) (xSub δ))‖ +
      (2 * K * S₂) * ‖covInvSqrt σ (noiseVec δ)‖ := by
    filter_upwards [hxSub_tend.eventually hDist_ev,
      hxSub_tend.eventually (isOpen_interior.mem_nhds hxInf_int), hxSub_tend.eventually hS2_ev,
      hTruncDiff, hM_ev, hxSub_min] with δ hDist hInt _ hTDiff hJg_le hMinSub
    set Ag := adjoint (covInvSqrt σ ∘L fderiv ℝ (remModel a (tSub δ)) (xSub δ))
    set Af := adjoint (covInvSqrt σ ∘L fderiv ℝ (fullModel a) (xSub δ))
    have hAg_norm : ‖Ag‖ ≤ S₁ := (LinearIsometryEquiv.norm_map _ _).trans_le ((opNorm_comp_le _
      _).trans ((mul_le_mul_of_nonneg_left (hJg_le.trans (le_max_left M 0)) (norm_nonneg _)).trans
        (by linarith)))
    have hAf_norm : ‖Af‖ ≤ S₂ := by rwa [LinearIsometryEquiv.norm_map]
    set gVec := covInvSqrt σ (remModel a (tSub δ) (xSub δ))
    set rVec := covInvSqrt σ (fullModel a (xSub δ) - fullModel a xTrue - noiseVec δ)
    set tVec := covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)
    set dVec := covInvSqrt σ (noiseVec δ)
    have hSplit : ‖rVec‖ ≤ ‖tVec‖ + ‖gVec‖ := (congr_arg norm (show rVec = tVec + gVec by
      dsimp [rVec, tVec, gVec]; rw [← map_add, remModel_apply]; congr 1; abel)).trans_le
        (norm_add_le _ _)
    have hGrad_le : ‖∇ (pertObj σ a xTrue (tSub δ) (noiseVec δ)) (xSub δ)‖ ≤
        2 * (S₁ * ‖gVec‖ + S₁ * (‖tVec‖ + ‖gVec‖) + S₂ * ‖gVec‖ + S₂ * ‖dVec‖) := by
      have hBd (T : ES N →L[ℝ] ES D) {B : ℝ} (hT : ‖T‖ ≤ B) v : ‖T v‖ ≤ B * ‖v‖ :=
        (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      rw [gradient_pertObj_eq σ a xTrue (tSub δ) (noiseVec δ)
        (hFull.differentiable (by norm_num) (xSub δ)) hTDiff, norm_smul, Real.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [norm_sub_le (Ag gVec - Ag rVec - Af gVec) (Af dVec),
        norm_sub_le (Ag gVec - Ag rVec) (Af gVec), norm_sub_le (Ag gVec) (Ag rVec),
        hBd Ag hAg_norm gVec, (hBd Ag hAg_norm rVec).trans (mul_le_mul_of_nonneg_left hSplit
          hS1_pos.le), hBd Af hAf_norm gVec, hBd Af hAf_norm dVec]
    have hDiffPert : DifferentiableAt ℝ (pertObj σ a xTrue (tSub δ) (noiseVec δ)) (xSub δ) :=
      pertObj_def σ a xTrue (tSub δ) (noiseVec δ) ▸ (regObj_def σ a xTrue (tSub δ) (noiseVec δ) ▸
        ((covInvSqrt σ).differentiableAt.comp (xSub δ) ((hTDiff.sub_const _).sub_const _)).norm_sq
          ℝ).sub (hUntruncC2.differentiable (by norm_num) (xSub δ))
    exact (hDist (tSub δ) (noiseVec δ) (hUntruncC2.differentiable (by norm_num) (xSub δ))
      hDiffPert (by simp [grad_eq_zero_of_locMinOn hxInf_int hxInf_min])
      (by simp [grad_eq_zero_of_locMinOn hInt hMinSub])).trans
      ((mul_le_mul_of_nonneg_left hGrad_le hK_pos.le).trans_eq (by ring))
  exact ⟨2 * K * S₁, by positivity, 2 * K * (2 * S₁ + S₂), by positivity,
    2 * K * S₂, by positivity, exists_Ioc_of_eventually_nhdsWithin hEv⟩

/-- Specialization of the quantitative linear approximation error estimate to an interior
zero-residual minimizer `xInf ∈ zeroResidualMinSet σ a xTrue Ω`. -/
theorem prop_approx_estimate_zeroResidual {D N : ℕ} {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf : EuclideanSpace ℝ (Fin D)} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {tSub : ℝ → ℝ} {noiseVec : ℝ → EuclideanSpace ℝ (Fin N)}
    {xSub : ℝ → EuclideanSpace ℝ (Fin D)} (hFull : ContDiff ℝ 2 (fullModel a))
    (hTruncDiff : ∀ᶠ δ in 𝓝[>] 0, DifferentiableAt ℝ (truncModel a (tSub δ)) (xSub δ))
    (hRemJac : ∃ M : ℝ, ∀ᶠ δ in 𝓝[>] 0, ‖fderiv ℝ (remModel a (tSub δ)) (xSub δ)‖ ≤ M)
    (hxInf_int : xInf ∈ interior Ω) (hxInf_zero : xInf ∈ zeroResidualMinSet σ a xTrue Ω)
    (hHess : (Optimization.hessianMatrix (untruncObj σ a xTrue) xInf).PosDef)
    (hxSub_min : ∀ᶠ δ in 𝓝[>] 0, IsLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ))
    (hxSub_tend : Tendsto xSub (𝓝[>] 0) (𝓝 xInf)) :
    ∃ w₁ > 0, ∃ w₂ > 0, ∃ w₃ > 0, ∃ ρMax > 0, ∀ δ ∈ Set.Ioc 0 ρMax,
      ‖xInf - xSub δ‖ ≤
        w₁ * ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ +
        w₂ * ‖covInvSqrt σ (remModel a (tSub δ) (xSub δ))‖ +
        w₃ * ‖covInvSqrt σ (noiseVec δ)‖ :=
  prop_approx_estimate hFull hTruncDiff hRemJac hxInf_int hxInf_zero.2.1
    hHess hxSub_min hxSub_tend

/-- Without positive definiteness of the Hessian of `untruncObj`, the linear approximation error
bound fails even for a single-term quadratic forward model `x ↦ x^2` with zero truncation error
and a strict unique zero-residual minimizer at `0`. -/
theorem exists_counterexample_approxEstimate_degenerate_hessian :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let a : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun n x ↦
      if n = 1 then WithLp.toLp 2 fun _ ↦ (x.ofLp 0) ^ 2 else 0
    let xTrue : EuclideanSpace ℝ (Fin 1) := 0
    let xInf : EuclideanSpace ℝ (Fin 1) := 0
    let tSub : ℝ → ℝ := fun _ ↦ 1
    let noiseVec : ℝ → EuclideanSpace ℝ (Fin 1) := fun δ ↦ WithLp.toLp 2 fun _ ↦ δ
    let xSub : ℝ → EuclideanSpace ℝ (Fin 1) := fun δ ↦ WithLp.toLp 2 fun _ ↦ Real.sqrt δ
    IsCompact Ω ∧ ContDiff ℝ ∞ (fullModel a) ∧ (∀ t ≥ 1, ∀ x, remModel a t x = 0) ∧
    xInf ∈ interior Ω ∧ Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xInf ∧
    zeroResidualMinSet σ a xTrue Ω = {xInf} ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, xSub δ ∈ interior Ω ∧
      Optimization.IsStrictLocalMinOn (regObj σ a xTrue (tSub δ) (noiseVec δ)) Ω (xSub δ) ∧
      ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ = 0) ∧
    Tendsto xSub (𝓝[>] 0) (𝓝 xInf) ∧
    ¬ ∃ w₁ > 0, ∃ w₂ > 0, ∃ w₃ > 0, ∃ ρMax > 0, ∀ δ ∈ Set.Ioc 0 ρMax,
      ‖xInf - xSub δ‖ ≤
        w₁ * ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ +
        w₂ * ‖covInvSqrt σ (remModel a (tSub δ) (xSub δ))‖ +
        w₃ * ‖covInvSqrt σ (noiseVec δ)‖ := by
  intro Ω σ a xTrue xInf tSub noiseVec xSub
  have hFull_eq x : fullModel a x = lp2 fun _ ↦ (x.ofLp 0) ^ 2 := by
    rw [fullModel_apply, tsum_eq_single 0 (fun k hk ↦ by simp [a, hk])]; simp [a]
  have hFull0 : fullModel a xTrue = 0 := by rw [hFull_eq]; ext i; fin_cases i; simp [xTrue]
  have hRem0 t (ht : 1 ≤ t) x : remModel a t x = 0 := by
    have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    rw [remModel_apply, truncModel_apply, hFull_eq, Finset.sum_eq_single 1
      (fun n _ hn ↦ by simp [a, hn]) (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hfl⟩) h)]
    simp only [a, show ⌊t⌋₊ + 1 ≠ 1 by omega, ↓reduceIte, smul_zero, add_zero, sub_self]
  have hTrunc1 x : truncModel a 1 x = fullModel a x :=
    (sub_eq_zero.mp (remModel_apply a 1 x ▸ hRem0 1 le_rfl x)).symm
  have hRes0 δ (hδ : 0 < δ) :
      ‖covInvSqrt σ (truncModel a (tSub δ) (xSub δ) - fullModel a xTrue - noiseVec δ)‖ = 0 := by
    rw [hTrunc1, hFull0, sub_zero, hFull_eq, covInvSqrt_ones, norm_eq_zero]
    ext i; fin_cases i; simp [xSub, noiseVec, Real.sq_sqrt hδ.le]
  refine ⟨isCompact_closedBall 0 1,
    (funext hFull_eq : fullModel a = _) ▸ contDiff_toLp fun _ ↦ (contDiff_ofLp 0).pow 2, hRem0,
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (by simp [xInf]),
    ⟨Metric.mem_closedBall_self zero_le_one, .of_forall fun y _ hy_ne ↦ by
      have hy0 : y.ofLp 0 ≠ 0 := fun h0 ↦ hy_ne (by ext i; fin_cases i; simp [xInf, h0])
      rw [untruncObj_apply, untruncObj_apply, hFull0, sub_zero, sub_zero, map_zero, norm_zero,
        zero_pow two_ne_zero, covInvSqrt_ones, norm_fin1_eq_abs, sq_abs,
        show (fullModel a y).ofLp 0 = y.ofLp 0 ^ 2 by rw [hFull_eq]]; positivity⟩,
    Set.ext fun y ↦ ⟨fun ⟨_, _, h0⟩ ↦ by
      rw [hFull0, sub_zero, covInvSqrt_ones, norm_eq_zero, hFull_eq] at h0; ext i; fin_cases i
      exact sq_eq_zero_iff.mp (by simpa using congr_arg (fun v : ES 1 ↦ v.ofLp 0) h0),
      fun hy ↦ hy ▸ mem_zeroResidualMinSet_of_norm_eq_zero
        (Metric.mem_closedBall_self zero_le_one) (by simp [xInf, xTrue])⟩,
    fun δ ⟨hδ0, hδ1⟩ ↦ by
      have hxInt : xSub δ ∈ interior Ω := interior_maximal Metric.ball_subset_closedBall
        Metric.isOpen_ball <| by
          rw [Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs]
          simpa [xSub, abs_of_nonneg (Real.sqrt_nonneg δ)] using
            (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
      refine ⟨hxInt, ⟨interior_subset hxInt, Metric.eventually_nhds_iff.mpr
        ⟨Real.sqrt δ, Real.sqrt_pos.mpr hδ0, fun y hy _ hy_ne ↦ ?_⟩⟩, hRes0 δ hδ0⟩
      have hy_pos : 0 < y.ofLp 0 := by
        rw [dist_eq_norm, norm_fin1_eq_abs] at hy
        linarith [(abs_lt.mp (by simpa [xSub] using hy)).1]
      have hy_ne_sq : y.ofLp 0 ^ 2 ≠ δ := fun heq ↦ hy_ne (by
        ext i; fin_cases i; change y.ofLp 0 = (xSub δ).ofLp 0; rw [← Real.sqrt_sq hy_pos.le, heq])
      rw [regObj_apply, regObj_apply, hRes0 δ hδ0, zero_pow two_ne_zero, hTrunc1, hFull0,
        sub_zero, hFull_eq, covInvSqrt_ones, norm_fin1_eq_abs, sq_abs]
      simpa [noiseVec] using sq_pos_of_ne_zero (sub_ne_zero.mpr hy_ne_sq),
    tendsto_toLp fun i ↦ by fin_cases i; simpa [xInf, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  rintro ⟨_, _, _, _, w₃, hw₃, ρMax, hρ, hBound⟩
  let δ : ℝ := min (min ρMax (1 / 2)) (1 / (4 * w₃ ^ 2))
  have hδp : 0 < δ := lt_min (lt_min hρ (by norm_num)) (by positivity)
  have hEst := hBound δ ⟨hδp, (min_le_left _ _).trans (min_le_left _ _)⟩
  rw [show ‖xInf - xSub δ‖ = Real.sqrt δ by rw [norm_fin1_eq_abs]; simp [xInf, xSub,
        abs_of_nonneg (Real.sqrt_nonneg δ)], hRes0 δ hδp, hRem0 1 le_rfl (xSub δ), map_zero,
      norm_zero, show ‖covInvSqrt σ (noiseVec δ)‖ = δ by
        rw [covInvSqrt_ones, norm_fin1_eq_abs]; simp [noiseVec, abs_of_nonneg hδp.le],
      mul_zero, mul_zero, zero_add, zero_add] at hEst
  have hSq : δ ≤ w₃ ^ 2 * δ ^ 2 := (Real.mul_self_sqrt hδp.le).symm.trans_le
    ((mul_le_mul hEst hEst (Real.sqrt_nonneg δ) (by positivity)).trans_eq (by ring))
  have hUB : w₃ ^ 2 * δ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (sq_nonneg w₃)).trans_eq (by field_simp [hw₃.ne'])
  nlinarith

/-! ### 5. Gaussian Noise Expectation, Corollary 4.9, and Joint Intended-Domain Witness -/
private lemma norm_sq_covInvSqrt {N : ℕ} (σ : Fin N → ℝ) (v : ES N) :
    ‖covInvSqrt σ v‖ ^ 2 = ∑ i : Fin N, ((σ i)⁻¹ * v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖(covInvSqrt σ v).ofLp i‖ ^ 2 = _; rw [covInvSqrt_apply_ofLp, Real.norm_eq_abs, sq_abs]

/-- Under the diagonal scaled Gaussian noise model with positive standard deviations `σ i > 0` and
noise level `δ ≥ 0`, independent coordinates `ξ i ~ N(0, (δ σ_i)^2)` have covariance matrix
`scaledCovMatrix δ σ`, exact expected weighted squared norm `N * δ^2`, and expected weighted
Euclidean norm at most `√N * δ`. -/
theorem gaussian_noise_covariance_and_expectation {N : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {σ : Fin N → ℝ} (hσ : ∀ i, 0 < σ i)
    {δ : ℝ} (hδ : 0 ≤ δ) {ξ : Fin N → Θ → ℝ} (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 (NNReal.mk ((δ * σ i) ^ 2) (sq_nonneg _))) μ) :
    let δRand : Θ → EuclideanSpace ℝ (Fin N) := fun s ↦ WithLp.toLp 2 fun i ↦ ξ i s
    (∀ i j, cov[ξ i, ξ j; μ] = scaledCovMatrix δ σ i j) ∧
    (∫ s, ‖covInvSqrt σ (δRand s)‖ ^ 2 ∂μ = (N : ℝ) * δ ^ 2) ∧
    (∫ s, ‖covInvSqrt σ (δRand s)‖ ∂μ ≤ Real.sqrt N * δ) := by
  intro δRand
  have hMem i : MemLp (ξ i) 2 μ := (hLaw i).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hVar i : Var[ξ i; μ] = (δ * σ i) ^ 2 := by
    rw [(hLaw i).variance_eq, variance_id_gaussianReal]; rfl
  have hSqInt i : ∫ s, (ξ i s) ^ 2 ∂μ = (δ * σ i) ^ 2 := by
    have hv : Var[ξ i; μ] = (∫ s, (ξ i s) ^ 2 ∂μ) - (∫ s, ξ i s ∂μ) ^ 2 :=
      variance_eq_sub (hMem i)
    rw [hVar i, (hLaw i).integral_eq, integral_id_gaussianReal] at hv; linarith
  let g : Fin N → Θ → ℝ := fun i s ↦ ((σ i)⁻¹ * ξ i s) ^ 2
  have hg_int i : Integrable (g i) μ :=
    (((hMem i).const_mul (σ i)⁻¹).integrable_sq).congr (.of_forall fun _ ↦ rfl)
  have hIntSq : ∫ s, ‖covInvSqrt σ (δRand s)‖ ^ 2 ∂μ = (N : ℝ) * δ ^ 2 := by
    simp_rw [norm_sq_covInvSqrt]; rw [integral_finsetSum _ fun i _ ↦ hg_int i]
    simp [show ∀ i : Fin N, ∫ s, g i s ∂μ = δ ^ 2 from fun i ↦ by
      rw [show g i = fun s ↦ ((σ i)⁻¹) ^ 2 * (ξ i s) ^ 2 by ext s; dsimp [g]; ring,
        integral_const_mul, hSqInt i]; field_simp [(hσ i).ne']]
  have hRand_m : AEStronglyMeasurable δRand μ := (show δRand = ∑ i : Fin N, fun s ↦ (ξ i s) •
      EuclideanSpace.single i (1 : ℝ) by ext s i; simp [δRand, Pi.single_apply]) ▸
    aestronglyMeasurable_sum Finset.univ fun i _ ↦ (hMem i).aestronglyMeasurable.smul_const _
  have hcs := integral_le_sqrt_integral_sq ((memLp_two_iff_integrable_sq
    (continuous_norm.comp_aestronglyMeasurable
      ((covInvSqrt σ).continuous.comp_aestronglyMeasurable hRand_m))).mpr
    ((integrable_finsetSum Finset.univ fun i _ ↦ hg_int i).congr
      (.of_forall fun s ↦ (norm_sq_covInvSqrt σ (δRand s)).symm)))
  rw [hIntSq, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hδ] at hcs
  refine ⟨fun i j ↦ ?_, hIntSq, hcs⟩
  by_cases hij : i = j
  · subst hij; rw [covariance_self (hMem i).aestronglyMeasurable.aemeasurable, hVar i,
      scaledCovMatrix_apply_same]; ring
  · rw [(hIndep.indepFun hij).covariance_eq_zero (hMem i) (hMem j), scaledCovMatrix_def,
      covMatrix_def, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]
private lemma sInf_image_eq_of_isMinOn {α : Type*} {K : Set α} {f : α → ℝ} {x : α}
    (hx : x ∈ K) (hmin : IsMinOn f K x) : sInf (f '' K) = f x :=
  le_antisymm (csInf_le ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x, hx, rfl⟩)
    (le_csInf (Set.Nonempty.image f ⟨x, hx⟩) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
private lemma measurable_sInf_compact {Θ E : Type*} [MeasurableSpace Θ] [MetricSpace E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) {F : Θ → E → ℝ}
    (hCont : ∀ s, ContinuousOn (F s) K) (hMeas : ∀ x ∈ K, Measurable fun s ↦ F s x) :
    Measurable fun s ↦ sInf ((F s) '' K) := by
  obtain ⟨D, hDK, hD_cnt, hD_dense⟩ := hK.exists_countable_dense_subset
  have hDne : D.Nonempty := by_contra fun hE ↦
    hKne.ne_empty (by simpa [Set.not_nonempty_iff_eq_empty.mp hE] using hD_dense)
  rw [show (fun s ↦ sInf ((F s) '' K)) = fun s ↦ sInf ((fun x ↦ F s x) '' D) from
    funext fun s ↦ by
      obtain ⟨xMin, hxK, hxMin⟩ := hK.exists_isMinOn hKne (hCont s)
      have hBddK : BddBelow ((F s) '' K) := ⟨F s xMin, by rintro _ ⟨y, hy, rfl⟩; exact hxMin hy⟩
      refine le_antisymm (csInf_le_csInf hBddK (hDne.image _) (image_mono hDK))
        (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      obtain ⟨δ, hδ_pos, hδ⟩ := continuousWithinAt_iff.mp (hCont s xMin hxK) ε hε
      obtain ⟨d, hdD, hd_dist⟩ := Metric.mem_closure_iff.mp (hD_dense hxK) δ hδ_pos
      rw [sInf_image_eq_of_isMinOn hxK hxMin]
      exact (csInf_le (hBddK.mono (image_mono hDK)) ⟨d, hdD, rfl⟩).trans_lt (by
        linarith [abs_lt.mp (by simpa [Real.dist_eq] using hδ (hDK hdD) (by rwa [dist_comm]))])]
  exact Measurable.sInf hD_cnt fun x hx ↦ hMeas x (hDK hx)
private lemma exists_measurable_argmin_compact {Θ : Type*} [MeasurableSpace Θ] {D : ℕ}
    {K : Set (ES D)} (hK : IsCompact K) (hKne : K.Nonempty) {F : Θ → ES D → ℝ}
    (hCont : ∀ s, ContinuousOn (F s) K) (hMeas : ∀ x ∈ K, Measurable fun s ↦ F s x) :
    ∃ φ : Θ → ES D, Measurable φ ∧ ∀ s, φ s ∈ K ∧ IsMinOn (F s) K (φ s) := by
  let Φ : Θ → Set (ES D) := fun s ↦ {x ∈ K | IsMinOn (F s) K x}
  have h_ne s : (Φ s).Nonempty := hK.exists_isMinOn hKne (hCont s)
  have h_closed s : IsClosed (Φ s) := let ⟨x₀, _, hm₀⟩ := h_ne s
    (show Φ s = K ∩ (F s) ⁻¹' Set.Iic (F s x₀) from Set.ext fun _ ↦ ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, hm ‹_›⟩,
      fun ⟨hx, hl⟩ ↦ ⟨hx, fun _ hy ↦ hl.trans (hm₀ hy)⟩⟩) ▸
      (hCont s).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have h_eff : IsEffrosMeasurable Φ := by
    obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis (α := ES D)
    have hHit (C : Set (ES D)) (hC : IsCompact C) (hCK : C ⊆ K) :
        MeasurableSet (SetValuedMap.preimage Φ C) := by
      by_cases hCne : C.Nonempty
      · rw [show SetValuedMap.preimage Φ C = {s | sInf ((F s) '' C) = sInf ((F s) '' K)} from by
          ext s; obtain ⟨xK, hxK, hminK⟩ := hK.exists_isMinOn hKne (hCont s)
          obtain ⟨xC, hxC, hminC⟩ := hC.exists_isMinOn hCne ((hCont s).mono hCK)
          simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq,
            sInf_image_eq_of_isMinOn hxC hminC, sInf_image_eq_of_isMinOn hxK hminK]
          exact ⟨fun ⟨_, ⟨_, hm⟩, hzC⟩ ↦ le_antisymm ((hminC hzC).trans (hm hxK))
            (hminK (hCK hxC)), fun heq ↦ ⟨xC, ⟨hCK hxC, fun _ hy ↦ heq.le.trans (hminK hy)⟩,
              hxC⟩⟩]
        exact measurableSet_eq_fun (measurable_sInf_compact hC hCne (fun s ↦ (hCont s).mono hCK)
          fun x hx ↦ hMeas x (hCK hx)) (measurable_sInf_compact hK hKne hCont hMeas)
      · rw [Set.not_nonempty_iff_eq_empty.mp hCne, SetValuedMap.preimage_empty]; exact .empty
    intro U hU; by_cases hU_univ : U = Set.univ
    · rw [show SetValuedMap.preimage Φ U = Set.univ from
        Set.ext fun s ↦ by simpa [hU_univ] using h_ne s]; exact .univ
    have hUc : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (mt compl_empty_iff.mp hU_univ)
    have hU_eq : K ∩ U = ⋃ b : {b ∈ B | b ⊆ U}, ⋃ m : ℕ,
        K ∩ {x | (1 / ((m : ℝ) + 1)) ≤ Metric.infDist x b.1ᶜ} := by
      ext x; simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨hxK, hxU⟩ ↦ ?_, fun ⟨⟨b, ⟨_, hbU⟩⟩, m, hxK, hdist⟩ ↦ ⟨hxK, hbU ?_⟩⟩
      · obtain ⟨b, hbB, hxb, hbU⟩ := hB_basis.exists_subset_of_mem_open hxU hU
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt ((Metric.infDist_pos_iff_notMem_closure
          (hUc.mono (compl_subset_compl.mpr hbU))).mp
          (by rw [(hB_basis.isOpen hbB).isClosed_compl.closure_eq]; exact fun h ↦ h hxb))
        exact ⟨⟨b, hbB, hbU⟩, m, hxK, hm.le⟩
      · by_contra hxb; rw [Metric.infDist_zero_of_mem hxb] at hdist
        linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    rw [show SetValuedMap.preimage Φ U = SetValuedMap.preimage Φ (K ∩ U) from Set.ext fun _ ↦
        ⟨fun ⟨x, h, hu⟩ ↦ ⟨x, h, h.1, hu⟩, fun ⟨x, h, _, hu⟩ ↦ ⟨x, h, hu⟩⟩, hU_eq]
    have : Countable {b // b ∈ B ∧ b ⊆ U} :=
      (hB_cnt.mono (fun _ h ↦ h.1 : {b | b ∈ B ∧ b ⊆ U} ⊆ B)).to_subtype
    simp_rw [SetValuedMap.preimage_iUnion]
    exact .iUnion fun _ ↦ .iUnion fun _ ↦ hHit _ (hK.inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))) inter_subset_left
  exact ⟨measurableSelection h_ne h_closed h_eff, measurable_measurableSelection h_ne h_closed
    h_eff, fun s ↦ measurableSelection_mem h_ne h_closed h_eff s⟩

/-- When the noise vectors `δRand δ` and random truncation indices `tRand δ` satisfy vanishing
expected squared weighted noise norm and vanishing expected uniform squared remainder norm on a
compact domain `Ω`, every strict local minimizer `xInf ∈ zeroResidualMinSet σ a xTrue Ω` admits
measurable random local minimizers `xRand δ` of `regObj` with vanishing expected reconstruction
error as `δ → 0⁺`. -/
theorem cor_bound_on_expected_value {D N : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {σ : Fin N → ℝ}
    {a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)}
    {xTrue xInf : EuclideanSpace ℝ (Fin D)} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {tRand : ℝ → Θ → ℝ} {δRand : ℝ → Θ → EuclideanSpace ℝ (Fin N)}
    (hΩ : IsCompact Ω) (hFull : ContinuousOn (fullModel a) Ω)
    (hTruncCont : ∀ δ > 0, ∀ s, ContinuousOn (truncModel a (tRand δ s)) Ω)
    (hTruncMeas : ∀ δ > 0, ∀ x ∈ Ω, Measurable fun s ↦ truncModel a (tRand δ s) x)
    (hδMeas : ∀ δ > 0, Measurable (δRand δ))
    (hNoiseInt : ∀ᶠ δ in 𝓝[>] 0, Integrable (fun s ↦ ‖covInvSqrt σ (δRand δ s)‖ ^ 2) μ)
    (hNoiseExp : Tendsto (fun δ ↦ ∫ s, ‖covInvSqrt σ (δRand δ s)‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
    (hRemInt : ∀ᶠ δ in 𝓝[>] 0,
      Integrable (fun s ↦ sSup ((fun x ↦ ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω)) μ)
    (hRemExp : Tendsto
      (fun δ ↦ ∫ s, sSup ((fun x ↦ ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω) ∂μ)
      (𝓝[>] 0) (𝓝 0))
    (hxInf_zero : xInf ∈ zeroResidualMinSet σ a xTrue Ω)
    (hxInf_strict : Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xInf) :
    ∃ xRand : ℝ → Θ → EuclideanSpace ℝ (Fin D),
      (∀ δ > 0, Measurable (xRand δ)) ∧
      (∀ δ > 0, Integrable (fun s ↦ ‖xInf - xRand δ s‖) μ) ∧
      (∀ δ > 0, ∀ s, xRand δ s ∈ Ω ∧
        IsLocalMinOn (regObj σ a xTrue (tRand δ s) (δRand δ s)) Ω (xRand δ s)) ∧
      Tendsto (fun δ ↦ ∫ s, ‖xInf - xRand δ s‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨r₀, hr₀_pos, hBall⟩ := exists_ball_localMinOn_of_strict hΩ hFull hxInf_strict
  obtain ⟨M, hM⟩ := (hΩ.image_of_continuousOn (contOn_norm_covInvSqrt_sub hFull)).bddAbove
  set B : ℝ := max M 0 + 1; let radSeq : ℕ → ℝ := fun k ↦ min r₀ (1 / ((k : ℝ) + 1))
  have hrad_mem k : radSeq k ∈ Set.Ioc 0 r₀ := ⟨lt_min hr₀_pos (by positivity), min_le_left _ _⟩
  let ηSeq : ℕ → ℝ := fun k ↦ (hBall (radSeq k) (hrad_mem k)).choose
  let regF : ℝ → Θ → ES D → ℝ := fun δ s x ↦ regObj σ a xTrue (tRand δ s) (δRand δ s) x
  have hRegCont {δ : ℝ} (hδ : 0 < δ) s : ContinuousOn (regF δ s) Ω :=
    (funext fun x ↦ regObj_apply _ _ _ _ _ x : regF _ s = _) ▸ contOn_normSq_covInvSqrt
      (((hTruncCont _ hδ s).sub continuousOn_const).sub continuousOn_const)
  have hRegMeas {δ : ℝ} (hδ : 0 < δ) x (hx : x ∈ Ω) : Measurable fun s ↦ regF δ s x :=
    (funext fun s ↦ regObj_apply _ _ _ _ _ _ : (fun s ↦ regF _ s x) = _) ▸
      (continuous_norm.pow 2).measurable.comp ((covInvSqrt σ).continuous.measurable.comp
        (((hTruncMeas _ hδ x hx).sub measurable_const).sub (hδMeas _ hδ)))
  have hRemCont {δ : ℝ} (hδ : 0 < δ) s : ContinuousOn (remModel a (tRand δ s)) Ω :=
    remModel_def a (tRand _ s) ▸ hFull.sub (hTruncCont _ hδ s)
  let remSup δ s := sSup ((fun x ↦ ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω)
  have hRemSup_meas {δ : ℝ} (hδ : 0 < δ) : Measurable (remSup δ) :=
    (show remSup δ = fun s ↦ -sInf ((fun x ↦ -‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2)
        '' Ω) from funext fun s ↦ by
      have h := Real.sInf_neg ((fun x ↦ ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω)
      rw [← Set.image_neg_eq_neg, Set.image_image] at h; exact neg_eq_iff_eq_neg.mp h.symm) ▸
    (measurable_sInf_compact hΩ ⟨xInf, hxInf_zero.1⟩ (fun s ↦ (contOn_normSq_covInvSqrt
      (hRemCont hδ s)).neg) fun x hx ↦ by simp_rw [remModel_apply]; exact ((continuous_norm.pow
        2).measurable.comp ((covInvSqrt σ).continuous.measurable.comp (measurable_const.sub
          (hTruncMeas _ hδ x hx)))).neg).neg
  let thrSq : ℕ → ℝ := fun k ↦ (min 1 (ηSeq k / (8 * B + 8))) ^ 2
  let goodSet (k : ℕ) (δ : ℝ) : Set Θ :=
    {s | ‖covInvSqrt σ (δRand δ s)‖ ^ 2 < thrSq k ∧ remSup δ s < thrSq k}
  have hGood_meas k {δ : ℝ} (hδ : 0 < δ) : MeasurableSet (goodSet k δ) :=
    (measurableSet_lt ((continuous_norm.pow 2).measurable.comp
      ((covInvSqrt σ).continuous.measurable.comp (hδMeas _ hδ))) measurable_const).inter
      (measurableSet_lt (hRemSup_meas hδ) measurable_const)
  have hRemBdd {δ : ℝ} (hδ : 0 < δ) s :
      BddAbove ((fun x ↦ ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω) :=
    (hΩ.image_of_continuousOn (contOn_normSq_covInvSqrt (hRemCont hδ s))).bddAbove
  have hBad_tend k : Tendsto (fun δ ↦ μ.real (goodSet k δ)ᶜ) (𝓝[>] 0) (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      have hthr : 0 < thrSq k := sq_pos_of_pos (lt_min zero_lt_one
        (div_pos (hBall (radSeq k) (hrad_mem k)).choose_spec.1 (by positivity)))
      filter_upwards [ev_pos, hNoiseInt, hRemInt,
        hNoiseExp.eventually (gt_mem_nhds (mul_pos (half_pos hε) hthr)),
        hRemExp.eventually (gt_mem_nhds (mul_pos (half_pos hε) hthr))] with δ hδ hNI hRI hNE hRE
      have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hNI (thrSq k)
      have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun s ↦
        (sq_nonneg _).trans (le_csSup (hRemBdd hδ s) ⟨xInf, hxInf_zero.1, rfl⟩)) hRI (thrSq k)
      have hSub : (goodSet k δ)ᶜ ⊆ {s | thrSq k ≤ ‖covInvSqrt σ (δRand δ s)‖ ^ 2} ∪
          {s | thrSq k ≤ remSup δ s} := fun _ hs ↦ (not_and_or.mp hs).imp not_lt.mp not_lt.mp
      have hMul : μ.real (goodSet k δ)ᶜ * thrSq k ≤ thrSq k * μ.real {s | thrSq k ≤
          ‖covInvSqrt σ (δRand δ s)‖ ^ 2} + thrSq k * μ.real {s | thrSq k ≤ remSup δ s} :=
        (mul_le_mul_of_nonneg_right ((measureReal_mono hSub (measure_ne_top μ _)).trans
          (measureReal_union_le _ _)) hthr.le).trans_eq (by ring)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact lt_of_mul_lt_mul_right (by linarith) hthr.le
  have hSelBall k {δ : ℝ} (hδ : 0 < δ) : ∃ φ : Θ → ES D, Measurable φ ∧ ∀ s, φ s ∈
      Ω ∩ Metric.closedBall xInf (radSeq k) ∧ IsMinOn (regF δ s) (Ω ∩ Metric.closedBall xInf
        (radSeq k)) (φ s) :=
    exists_measurable_argmin_compact (hΩ.inter_right Metric.isClosed_closedBall)
      ⟨xInf, hxInf_zero.1, Metric.mem_closedBall_self (hrad_mem k).1.le⟩
      (fun s ↦ (hRegCont hδ s).mono inter_subset_left) (fun x hx ↦ hRegMeas hδ x hx.1)
  have hSelGlob {δ : ℝ} (hδ : 0 < δ) : ∃ ψ : Θ → ES D, Measurable ψ ∧
      ∀ s, ψ s ∈ Ω ∧ IsMinOn (regF δ s) Ω (ψ s) :=
    exists_measurable_argmin_compact hΩ ⟨xInf, hxInf_zero.1⟩ (hRegCont hδ) (hRegMeas hδ)
  set D_Ω : ℝ := Metric.diam Ω + 1
  have hDist_le_D y (hy : y ∈ Ω) : ‖xInf - y‖ ≤ D_Ω := by
    rw [← dist_eq_norm]; linarith [Metric.dist_le_diam_of_mem hΩ.isBounded hxInf_zero.1 hy]
  let idxValid : ℝ → ℕ → Prop := fun δ k ↦ 0 < δ ∧ μ.real (goodSet k δ)ᶜ < 1 / ((k : ℝ) + 1)
  let kChoice : ℝ → ℕ := fun δ ↦ sSup {k : ℕ | k ≤ ⌈1 / δ⌉₊ ∧ idxValid δ k}
  let xPiece : ℕ → ℝ → Θ → ES D := fun k δ ↦ if hδ : 0 < δ then
    fun s ↦ if s ∈ goodSet k δ then (hSelBall k hδ).choose s else (hSelGlob hδ).choose s
    else fun _ ↦ xInf
  have hxPiece_meas k {δ : ℝ} (hδ : 0 < δ) : Measurable (xPiece k δ) := by
    simp only [xPiece, hδ, ↓reduceDIte]
    exact .ite (hGood_meas k hδ) (hSelBall k hδ).choose_spec.1 (hSelGlob hδ).choose_spec.1
  have hxPiece_loc k {δ : ℝ} (hδ : 0 < δ) s : xPiece k δ s ∈ Ω ∧
      IsLocalMinOn (regObj σ a xTrue (tRand δ s) (δRand δ s)) Ω (xPiece k δ s) := by
    simp only [xPiece, hδ, ↓reduceDIte]; split_ifs with hs
    · obtain ⟨hxK, hxmin⟩ := (hSelBall k hδ).choose_spec.2 s
      have hloc := (hBall (radSeq k) (hrad_mem k)).choose_spec.2 (tRand δ s) (δRand δ s)
        (fun x hx ↦ abs_pertObj_lt_of_small (by positivity)
          (hBall (radSeq k) (hrad_mem k)).choose_spec.1 ((hM ⟨x, hx, rfl⟩).trans
            ((le_max_left M 0).trans (by linarith))) hs.1
          ((le_csSup (hRemBdd hδ s) ⟨x, hx, rfl⟩).trans_lt hs.2)) _ hxK hxmin
      exact ⟨hloc.1.1, hloc.2⟩
    · have ⟨h1, h2⟩ := (hSelGlob hδ).choose_spec.2 s; exact ⟨h1, h2.isLocalMinOn⟩
  have hxPiece_int k {δ : ℝ} (hδ : 0 < δ) : Integrable (fun s ↦ ‖xInf - xPiece k δ s‖) μ :=
    Integrable.of_bound ((continuous_norm.measurable.comp (measurable_const.sub
      (hxPiece_meas k hδ))).aestronglyMeasurable) D_Ω (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hDist_le_D _ (hxPiece_loc k hδ s).1)
  have hxPiece_exp k {δ : ℝ} (hδ : 0 < δ) :
      ∫ s, ‖xInf - xPiece k δ s‖ ∂μ ≤ radSeq k + D_Ω * μ.real (goodSet k δ)ᶜ :=
    have hSB {S : Set Θ} {C : ℝ} (hS : MeasurableSet S)
        (hC : ∀ s ∈ S, ‖xInf - xPiece k δ s‖ ≤ C) :
        ∫ s in S, ‖xInf - xPiece k δ s‖ ∂μ ≤ C * μ.real S :=
      (setIntegral_mono_on (hxPiece_int k hδ).integrableOn
        (integrableOn_const (hs := measure_ne_top μ _)) hS hC).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    (integral_add_compl (hGood_meas k hδ) (hxPiece_int k hδ)).symm.trans_le <| add_le_add
      ((hSB (hGood_meas k hδ) fun s hs ↦ by
        simpa only [xPiece, hδ, ↓reduceDIte, hs, ↓reduceIte, ← dist_eq_norm, dist_comm] using
          Metric.mem_closedBall.mp ((hSelBall k hδ).choose_spec.2 s).1.2).trans
        (mul_le_of_le_one_right (hrad_mem k).1.le measureReal_le_one))
      (hSB (hGood_meas k hδ).compl fun s _ ↦ hDist_le_D _ (hxPiece_loc k hδ s).1)
  refine ⟨fun δ ↦ xPiece (kChoice δ) δ, fun δ hδ ↦ hxPiece_meas _ hδ, fun δ hδ ↦ hxPiece_int _ hδ,
    fun δ hδ s ↦ hxPiece_loc _ hδ s, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ :=
    exists_nat_one_div_lt (div_pos (half_pos hε) (by positivity : (0 : ℝ) < 1 + D_Ω))
  have ht₀ : (0 : ℝ) < 1 / ((K₀ : ℝ) + 1) := by positivity
  filter_upwards [ev_pos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht₀),
    (hBad_tend K₀).eventually (gt_mem_nhds ht₀)] with δ hδ hδ_small hBadK
  have hBddSet : BddAbove {k : ℕ | k ≤ ⌈1 / δ⌉₊ ∧ idxValid δ k} := ⟨⌈1 / δ⌉₊, fun _ hk ↦ hk.1⟩
  have hMemK₀ : K₀ ∈ {k : ℕ | k ≤ ⌈1 / δ⌉₊ ∧ idxValid δ k} := ⟨le_ceil_div_of_lt hδ hδ_small, hδ,
    by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hBadK⟩
  have hInvLe : 1 / ((kChoice δ : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) := one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_csSup hBddSet hMemK₀) 1)
  simp only [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg_of_ae (.of_forall fun _ ↦ norm_nonneg _))]
  nlinarith [hxPiece_exp (kChoice δ) hδ, (min_le_right r₀ (1 / ((kChoice δ : ℝ) + 1))).trans
    hInvLe, (Nat.sSup_mem ⟨K₀, hMemK₀⟩ hBddSet).2.2.trans_le hInvLe, Metric.diam_nonneg (s := Ω),
    (lt_div_iff₀' (by positivity : (0 : ℝ) < 1 + D_Ω)).mp hK₀]

/-- Concrete intended-domain witness in physical dimensions `D = 2, N = 3` on the search box
`Ω = searchRect 20 40` with standard deviations `σ = ![1, 2, 3]`, interior ground truth
`xTrue = WithLp.toLp 2 ![1.5, 0.5]`, smooth non-degenerate decaying series `a n`, deterministic
and random truncation schedules, and product Gaussian laws `Measure.pi`, jointly satisfying all
hypotheses and conclusions of the convergence, isolation, error-bound, and expected-error
theorems. -/
theorem exists_intended_domain_model_jointly_satisfying_section4 :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := searchRect 20 40
    let σ : Fin 3 → ℝ := ![1, 2, 3]
    let xTrue : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 1 / 2]
    let Θ : Type := Fin 3 → ℝ
    let μ : Measure Θ := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
    ∃ (a : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (tSub : ℝ → ℝ) (tRand : ℝ → Θ → ℝ) (δRand : ℝ → Θ → EuclideanSpace ℝ (Fin 3))
      (xRand : ℝ → Θ → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsCompact Ω ∧ xTrue ∈ interior Ω ∧ (∀ i, 0 < σ i) ∧
      (∀ n, ContDiff ℝ ∞ (a n)) ∧ (∀ x, Summable (fun k ↦ a (k + 1) x)) ∧
      ContDiff ℝ ∞ (fullModel a) ∧ zeroResidualMinSet σ a xTrue Ω = {xTrue} ∧
      DiscreteTopology (zeroResidualMinSet σ a xTrue Ω) ∧
      Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xTrue ∧
      (Optimization.hessianMatrix (untruncObj σ a xTrue) xTrue).PosDef ∧
      (∀ δ ≥ 0, iIndepFun (fun i (s : Θ) ↦ (δRand δ s).ofLp i) μ ∧
        (∀ i, HasLaw (fun s : Θ ↦ (δRand δ s).ofLp i)
          (gaussianReal 0 (NNReal.mk ((δ * σ i) ^ 2) (sq_nonneg _))) μ) ∧
        (∫ s, ‖covInvSqrt σ (δRand δ s)‖ ^ 2 ∂μ = 3 * δ ^ 2) ∧
        (∫ s, ‖covInvSqrt σ (δRand δ s)‖ ∂μ ≤ Real.sqrt 3 * δ)) ∧
      zeroResidualLimitSet σ a xTrue Ω tSub (fun _ ↦ 0) = {xTrue} ∧
      (∀ δ > 0, Measurable (xRand δ) ∧ Integrable (fun s ↦ ‖xTrue - xRand δ s‖) μ ∧
        ∀ s, xRand δ s ∈ Ω ∧
          IsLocalMinOn (regObj σ a xTrue (tRand δ s) (δRand δ s)) Ω (xRand δ s)) ∧
      Tendsto (fun δ ↦ ∫ s, ‖xTrue - xRand δ s‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro Ω σ xTrue Θ μ; let L : ES 2 →L[ℝ] ES 3 :=
    (Matrix.toEuclideanLin !![(1 : ℝ), 0; 0, 1; 1, 1]).toContinuousLinearMap
  let a : ℕ → ES 2 → ES 3 := fun n x ↦ if n = 0 then 0 else ((1 / 2 : ℝ) ^ n) • L x
  let tSub : ℝ → ℝ := fun δ ↦ (⌈2 / δ⌉₊ : ℝ); let tRand : ℝ → Θ → ℝ := fun δ _ ↦ tSub δ
  let δRand : ℝ → Θ → ES 3 := fun δ s ↦ lp2 fun i ↦ (δ * σ i) * s i
  have hσ_pos i : 0 < σ i := by fin_cases i <;> simp [σ]
  have hΩ_comp : IsCompact Ω :=
    (searchRect_def 20 40 ▸ isCompact_box2 : IsCompact (searchRect 20 40))
  have hxTrue_int : xTrue ∈ interior Ω := (searchRect_def 20 40 ▸ mem_interior_box2
    (by norm_num [xTrue]) (by norm_num [xTrue]) : xTrue ∈ interior (searchRect 20 40))
  have ha_smooth n : ContDiff ℝ ∞ (a n) := by
    by_cases hn : n = 0 <;> [simpa [a, hn] using contDiff_const (c := (0 : ES 3));
      simpa [a, hn] using L.contDiff.const_smul ((1 / 2 : ℝ) ^ n)]
  have hHasSum x : HasSum (fun k ↦ a (k + 1) x) (L x) := by
    simpa [a] using (by
      convert hasSum_geometric_two.mul_left (1 / 2 : ℝ) using 1 <;>
        [ext k; norm_num]; ring : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1).smul_const (L x)
  have hFull_eq : fullModel a = L := funext fun x ↦ fullModel_apply a x ▸ (hHasSum x).tsum_eq
  let CL : ES 2 →L[ℝ] ES 3 := (covInvSqrt σ).comp L
  have hCL_coerc (v : ES 2) : (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ‖CL v‖ ^ 2 := by
    have hL : (L v).ofLp 0 = v.ofLp 0 ∧ (L v).ofLp 1 = v.ofLp 1 := by
      simp [L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show ‖CL v‖ ^ 2 = ‖covInvSqrt σ (L v)‖ ^ 2 from rfl, norm_sq_covInvSqrt,
      Fin.sum_univ_three, hL.1, hL.2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [σ]; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg ((L v).ofLp 2)]
  have hStrict : Optimization.IsStrictLocalMinOn (untruncObj σ a xTrue) Ω xTrue :=
    ⟨interior_subset hxTrue_int, .of_forall fun y _ hy_ne ↦ by
      rw [untruncObj_apply, untruncObj_apply, hFull_eq, sub_self, map_zero, norm_zero,
        zero_pow two_ne_zero, ← map_sub L y xTrue]
      exact (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr hy_ne)))).trans_le (hCL_coerc (y - xTrue))⟩
  have hZeroSet : zeroResidualMinSet σ a xTrue Ω = {xTrue} := Set.ext fun y ↦ by
    simp only [mem_zeroResidualMinSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, _, h0⟩ ↦ sub_eq_zero.mp (norm_eq_zero.mp ?_),
      by rintro rfl; exact ⟨interior_subset hxTrue_int, hStrict.isLocalMinOn, by simp⟩⟩
    rw [hFull_eq, ← map_sub L] at h0; change ‖CL (y - xTrue)‖ = 0 at h0
    nlinarith [hCL_coerc (y - xTrue), norm_nonneg (y - xTrue)]
  have hDisc : DiscreteTopology (zeroResidualMinSet σ a xTrue Ω) := hZeroSet ▸ inferInstance
  have hHess : (Optimization.hessianMatrix (untruncObj σ a xTrue) xTrue).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Optimization.hessianMatrix_isSymm (untruncObj_def σ a xTrue ▸ hFull_eq ▸
        ((covInvSqrt σ).contDiff.comp (L.contDiff.sub contDiff_const)).norm_sq ℝ).contDiffAt,
      fun v hv ↦ by
        let u : ES 2 := lp2 v; let Hlin : ES 2 →L[ℝ] ES 2 := (2 : ℝ) • (adjoint CL).comp CL
        have hu_ne : u ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_arg (fun w ↦ w.ofLp i) h0)
        have hGradDeriv : HasFDerivAt (∇ (untruncObj σ a xTrue)) Hlin xTrue :=
          (show ∇ (untruncObj σ a xTrue) = fun y ↦ Hlin (y - xTrue) from funext fun y ↦ by
            rw [show untruncObj σ a xTrue = fun z ↦ ‖covInvSqrt σ (L z - L xTrue)‖ ^ 2 by
                ext z; rw [untruncObj_apply, hFull_eq],
              gradient_norm_sq_covInvSqrt_sub σ L.differentiableAt, L.fderiv, ← map_sub L]; rfl) ▸
            (Hlin.hasFDerivAt.comp xTrue ((hasFDerivAt_id xTrue).sub_const xTrue)).congr_fderiv
              (by ext w; simp)
        rw [show star v = u.ofLp by simp [u], ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec
            _ _ u u, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient,
          hGradDeriv.fderiv, show ⟪Hlin u, u⟫_ℝ = 2 * ‖CL u‖ ^ 2 by
            rw [show Hlin u = (2 : ℝ) • adjoint CL (CL u) from rfl, inner_smul_left,
              adjoint_inner_left, real_inner_self_eq_norm_sq]; simp]
        linarith [hCL_coerc u, sq_pos_of_pos (norm_pos_iff.mpr hu_ne)]⟩
  have hSumRange (M : ℕ) : ∑ n ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ n = 1 - (1 / 2) ^ M := by
    induction M with | zero => simp | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  have hTrunc_eq {M : ℕ} (hM : 1 ≤ M) x :
      truncModel a (M : ℝ) x = (1 - (1 / 2 : ℝ) ^ M) • L x := by
    rw [truncModel_apply, Nat.floor_natCast, sub_self, zero_smul, add_zero, show
        (∑ n ∈ Finset.Icc 1 M, a n x) = ∑ n ∈ Finset.Icc 1 M, ((1 / 2 : ℝ) ^ n) • L x from
        Finset.sum_congr rfl fun n hn ↦ by simp [a, Nat.ne_of_gt (Finset.mem_Icc.mp hn).1],
      ← Finset.sum_smul, hSumRange M]
  have hRem_eq {M : ℕ} (hM : 1 ≤ M) x : remModel a (M : ℝ) x = ((1 / 2 : ℝ) ^ M) • L x := by
    rw [remModel_apply, hFull_eq, hTrunc_eq hM]; ext i; simp; ring
  have hRem_unif :
      ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Ω, ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2 < ε := by
    obtain ⟨C, hC⟩ := (hΩ_comp.image CL.continuous.norm).bddAbove
    intro ε hε; obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos (Real.sqrt_pos.mpr hε)
      (by positivity : (0 : ℝ) < max C 0 + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [ev_pos, tendsto_ceil_two_div.eventually (eventually_ge_atTop (max m₀ 1))]
      with δ _ hM x hx
    have hp : (1 / 2 : ℝ) ^ ⌈2 / δ⌉₊ * ‖CL x‖ < Real.sqrt ε := (mul_le_mul (pow_le_pow_of_le_one
      (by positivity) (by norm_num) (le_trans (le_max_left _ _) hM)) ((hC ⟨x, hx, rfl⟩).trans
      ((le_max_left C 0).trans (by linarith))) (norm_nonneg _) (by positivity)).trans_lt
      ((lt_div_iff₀ (by positivity)).mp hm₀)
    rw [hRem_eq (le_trans (le_max_right _ _) hM) x, map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    simpa [← sq, CL, Real.sq_sqrt hε.le] using mul_lt_mul'' hp hp (by positivity) (by positivity)
  have hTrunc_cont δ (_ : 0 < δ) : ContinuousOn (truncModel a (tSub δ)) Ω :=
    (funext (hTrunc_eq (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity)))) :
      truncModel a (tSub δ) = _) ▸
      ((continuousOn_const (c := 1 - (1 / 2 : ℝ) ^ ⌈2 / δ⌉₊)).smul L.continuous.continuousOn)
  have hIso := prop_minima_isolated hΩ_comp (hFull_eq ▸ L.continuous.continuousOn) hTrunc_cont
    (by simp : Tendsto (fun _ : ℝ ↦ ‖covInvSqrt σ (0 : ES 3)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    hRem_unif hDisc
  have hI δ : iIndepFun (fun i (s : Θ) ↦ (δRand δ s).ofLp i) μ :=
    iIndepFun_pi fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  have hL δ i : HasLaw (fun s : Θ ↦ (δRand δ s).ofLp i)
      (gaussianReal 0 (NNReal.mk ((δ * σ i) ^ 2) (sq_nonneg _))) μ := by
    simpa [δRand, mul_zero, mul_one] using gaussianReal_const_mul ((measurePreserving_eval
      (μ := fun _ : Fin 3 ↦ gaussianReal 0 1) i).hasLaw) (δ * σ i)
  have hGauss δ (hδ : 0 ≤ δ) :=
    gaussian_noise_covariance_and_expectation μ hσ_pos hδ (hI δ) (hL δ)
  have hNoiseInt : ∀ᶠ δ in 𝓝[>] 0, Integrable (fun s ↦ ‖covInvSqrt σ (δRand δ s)‖ ^ 2) μ :=
    ev_pos.mono fun δ hδ ↦ (integrable_finsetSum Finset.univ fun i _ ↦
      ((((hL δ i).memLp (memLp_id_gaussianReal' 2 (by simp))).const_mul (σ i)⁻¹).integrable_sq
        ).congr (.of_forall fun _ ↦ rfl)).congr
      (.of_forall fun s ↦ (norm_sq_covInvSqrt σ (δRand δ s)).symm)
  have hNoiseExp : Tendsto (fun δ ↦ ∫ s, ‖covInvSqrt σ (δRand δ s)‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) :=
    have h3 : Tendsto (fun δ : ℝ ↦ (3 : ℝ) * δ ^ 2) (𝓝[>] 0) (𝓝 0) := ((continuous_const.mul
      (continuous_id.pow 2)).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
    h3.congr' (ev_pos.mono fun δ hδ ↦ by simpa using (hGauss δ hδ.le).2.1.symm)
  have hRemConstExp : Tendsto (fun δ ↦ ∫ s : Θ, sSup ((fun x ↦
      ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω) ∂μ) (𝓝[>] 0) (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (ev_pos.and (hRem_unif (ε / 2) (half_pos hε))).mono
      fun δ ⟨hδ, hRemδ⟩ ↦ by
        let S := (fun x ↦ ‖covInvSqrt σ (remModel a (tSub δ) x)‖ ^ 2) '' Ω
        have hm : ‖covInvSqrt σ (remModel a (tSub δ) xTrue)‖ ^ 2 ∈ S :=
          ⟨xTrue, interior_subset hxTrue_int, rfl⟩
        rw [show ∫ s : Θ, sSup ((fun x ↦ ‖covInvSqrt σ (remModel a (tRand δ s) x)‖ ^ 2) '' Ω)
            ∂μ = sSup S by simp only [tRand, S, integral_const, probReal_univ, one_smul],
          Real.dist_eq, sub_zero, abs_of_nonneg ((sq_nonneg _).trans (le_csSup
            (hΩ_comp.image_of_continuousOn (contOn_normSq_covInvSqrt (remModel_def a (tSub δ) ▸
              (hFull_eq ▸ L.continuous.continuousOn).sub (hTrunc_cont δ hδ)))).bddAbove hm))]
        exact (csSup_le ⟨_, hm⟩ fun _ ⟨x, hx, hy⟩ ↦ hy ▸ (hRemδ x hx).le).trans_lt
          (half_lt_self hε)
  have hδMeas δ (_ : 0 < δ) : Measurable (δRand δ) := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i))
  obtain ⟨xRand, hxM, hxI, hxL, hxT⟩ := cor_bound_on_expected_value μ hΩ_comp
    (hFull_eq ▸ L.continuous.continuousOn) (fun δ hδ _ ↦ hTrunc_cont δ hδ) (fun _ _ _ _ ↦
      measurable_const) hδMeas hNoiseInt hNoiseExp (.of_forall fun _ ↦ integrable_const _)
    hRemConstExp (hZeroSet ▸ Set.mem_singleton xTrue) hStrict
  exact ⟨a, tSub, tRand, δRand, xRand, inferInstance, hΩ_comp, hxTrue_int, hσ_pos, ha_smooth,
    fun x ↦ (hHasSum x).summable, hFull_eq ▸ L.contDiff, hZeroSet, hDisc, hStrict, hHess,
    fun δ hδ ↦ ⟨hI δ, hL δ, by simpa using (hGauss δ hδ).2.1, by simpa using (hGauss δ hδ).2.2⟩,
    hIso.2.1.trans hZeroSet, fun δ hδ ↦ ⟨hxM δ hδ, hxI δ hδ, hxL δ hδ⟩, hxT⟩

end Papers.arxiv_1612_05834
