module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_1605_08290.BregmanFrame
public import Papers.arxiv_1605_08290.MultiBlockFrame
public import Papers.arxiv_1605_08290.PreliminaryTools

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convergence Analysis of the Multi-Block Bregman Frame (Section 4)

Formalizes the asymptotic, relative-error, and Kurdyka–Łojasiewicz convergence results for the
multi-block Gauss–Seidel Bregman Alternating Minimization frame (`IsMultiBlockBregmanAMSeq`)
from Section 4 of `arXiv:1605.08290v1` (Eqs. (32)–(33)):

- **Vanishing step differences (`multiBlock_step_tendsto_zero`)**:
  $\lim_k \|x^{k+1} - x^k\|_2 = 0$ under bounded iterates and uniform strong convexity of the block
  kernels.
- **Cluster-point criticality (`multiBlock_cluster_is_critical`)**:
  every `ω`-limit point of `{x^k}` is a limiting critical point of `multiBlockCompositeObj f H`
  under uniform strong convexity and uniform kernel smoothness.
- **Relative subgradient error (`multiBlock_relative_error_pointwise`,
  `multiBlock_relative_error_uniform`)**: pointwise and uniform bounds
  `∃ w ∈ ∂Φ(x^{k+1}), ‖w‖ ≤ L ‖x^{k+1} - x^k‖`.
- **Subdifferential residual convergence (`multiBlock_subdiff_dist_tendsto_zero`)**:
  $\lim_k \mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 0$ under bounded iterates and uniform
  kernel bounds (via compactness and uniform continuity of `g i` on closed balls).
- **KL global finite-length convergence (`multiBlock_kl_tendsto`)**:
  `Summable (fun k ↦ ‖x^{k+1} - x^k‖)` and convergence to a limiting critical point when
  `multiBlockCompositeObj f H` is a KL function (`VariationalAnalysis.IsSubdiffKLFun`).

## Main declarations

- `Papers.arxiv_1605_08290.multiBlock_step_tendsto_zero`
- `Papers.arxiv_1605_08290.multiBlock_cluster_is_critical`
- `Papers.arxiv_1605_08290.multiBlock_relative_error_pointwise`
- `Papers.arxiv_1605_08290.multiBlock_relative_error_uniform`
- `Papers.arxiv_1605_08290.multiBlock_subdiff_dist_tendsto_zero`
- `Papers.arxiv_1605_08290.multiBlock_kl_tendsto`

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Section 4):
  - Multi-block extension of Lemma 2, Lemma 3, Theorem 2, and Proposition 5 (line 336):
    `multiBlock_step_tendsto_zero`, `multiBlock_cluster_is_critical`,
    `multiBlock_relative_error_pointwise`, `multiBlock_relative_error_uniform`,
    `multiBlock_subdiff_dist_tendsto_zero`, `multiBlock_kl_tendsto`.

## Formalization notes

Same repaired uniform-kernel, iterate-boundedness, and bounded-set local partial-gradient
Lipschitz conditions as in Section 3.2 (applied to the multi-block extension in Section 4). See
`README.md` (`## Formalization Notes`) and `ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Set Optimization
open scoped InnerProductSpace Topology

section MultiBlockAsymptoticsAndKL

variable {n : ℕ} {E : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

omit [∀ i, FiniteDimensional ℝ (E i)] in
private lemma sum_innerSL_proj_comp_single (v : ∀ i, E i) (i : Fin n) :
    (∑ j : Fin n, (innerSL ℝ (v j)).comp (.proj (R := ℝ) (φ := E) j)).comp
        (ContinuousLinearMap.single ℝ E i) =
      innerSL ℝ (v i) := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, inner_zero_right])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same]

private lemma multiBlock_step_subdiff_mem {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal} {φ : ∀ i, ℕ → E i → ℝ}
    {x : ℕ → ∀ i, E i} (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u) (k : ℕ) (i : Fin n) :
    innerSL ℝ (-g i (afterBlock (x (k + 1)) (x k) (i.val + 1)) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))) ∈
      VariationalAnalysis.frechetSubdiff (f i) (x (k + 1) i) := by
  have hft := multiBlock_step_ne_top hseq hf_dom k i
  let base := afterBlock (x (k + 1)) (x k) i.val
  let q : E i → ℝ := fun u ↦
    H (Function.update base i u) + bregmanDivergence (φ i k) u (x k i)
  have hq_obj : (fun u ↦ f i u + (q u : EReal)) =
      fun u ↦ (H (Function.update base i u) : EReal) + f i u +
        (bregmanDivergence (φ i k) u (x k i) : EReal) := by
    ext u; rw [EReal.coe_add]; ac_rfl
  have hmin_q : IsMinOn (fun u ↦ f i u + (q u : EReal)) Set.univ (x (k + 1) i) := by
    simpa only [hq_obj, base] using (isMultiBlockBregmanAMSeq_iff.1 hseq k i)
  have h0_q : (0 : E i →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun u ↦ f i u + (q u : EReal)) (x (k + 1) i) :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hf_bot i _, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hft (EReal.coe_ne_top _))
      (hmin_q.isLocalMin Filter.univ_mem)
  have hupd_eq : (fun u : E i ↦ Function.update base i u) =
      fun u : E i ↦ Function.update base i 0 + ContinuousLinearMap.single ℝ E i u := by
    funext u j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hupd_deriv : HasFDerivAt (fun u : E i ↦ Function.update base i u)
      (ContinuousLinearMap.single ℝ E i) (x (k + 1) i) := by
    rw [hupd_eq]
    exact (ContinuousLinearMap.single ℝ E i).hasFDerivAt.const_add _
  have hH_deriv : HasFDerivAt (fun u : E i ↦ H (Function.update base i u))
      (innerSL ℝ (g i (afterBlock (x (k + 1)) (x k) (i.val + 1)))) (x (k + 1) i) := by
    have hcomp := (hH_grad (Function.update base i (x (k + 1) i))).comp (x (k + 1) i) hupd_deriv
    rw [show Function.update base i (x (k + 1) i) =
      afterBlock (x (k + 1)) (x k) (i.val + 1) from afterBlock_update_next _ _ i] at hcomp
    rwa [sum_innerSL_proj_comp_single] at hcomp
  have hB_deriv : HasFDerivAt (fun u ↦ bregmanDivergence (φ i k) u (x k i))
      (innerSL ℝ (gradient (φ i k) (x (k + 1) i) - gradient (φ i k) (x k i))) (x (k + 1) i) := by
    have hB_eq : (fun u ↦ bregmanDivergence (φ i k) u (x k i)) =
        fun u ↦ φ i k u + (-(φ i k (x k i)) - (fderiv ℝ (φ i k) (x k i)) (u - x k i)) := by
      ext u; rw [bregmanDivergence_def]; ring
    have hlin : HasFDerivAt (fun u ↦ -(φ i k (x k i)) - (fderiv ℝ (φ i k) (x k i)) (u - x k i))
        (-fderiv ℝ (φ i k) (x k i)) (x (k + 1) i) := by
      have h1 : HasFDerivAt (fun u ↦ (fderiv ℝ (φ i k) (x k i)) u +
          -(fderiv ℝ (φ i k) (x k i)) (x k i)) (fderiv ℝ (φ i k) (x k i)) (x (k + 1) i) :=
        (fderiv ℝ (φ i k) (x k i)).hasFDerivAt.add_const _
      have h2 : (fun u ↦ -(φ i k (x k i)) - (fderiv ℝ (φ i k) (x k i)) (u - x k i)) =
          fun u ↦ -((fderiv ℝ (φ i k) (x k i)) u + -(fderiv ℝ (φ i k) (x k i)) (x k i)) +
            -(φ i k (x k i)) := by
        ext u; rw [map_sub]; ring
      rw [h2]
      exact h1.neg.add_const _
    have hadd := ((hφ_diff i k (x (k + 1) i)).hasFDerivAt).add hlin
    have hclm : fderiv ℝ (φ i k) (x (k + 1) i) + (-fderiv ℝ (φ i k) (x k i)) =
        innerSL ℝ (gradient (φ i k) (x (k + 1) i) - gradient (φ i k) (x k i)) := by
      ext v
      have hg1 := (hφ_diff i k (x (k + 1) i)).hasGradientAt.hasFDerivAt.fderiv
      have hg2 := (hφ_diff i k (x k i)).hasGradientAt.hasFDerivAt.fderiv
      rw [add_apply, neg_apply, hg1, hg2, innerSL_apply_apply, inner_sub_left,
        InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
      ring
    rw [hB_eq, ← hclm]
    exact hadd
  have hq_deriv : HasFDerivAt q
      (innerSL ℝ (g i (afterBlock (x (k + 1)) (x k) (i.val + 1)) +
        (gradient (φ i k) (x (k + 1) i) - gradient (φ i k) (x k i)))) (x (k + 1) i) := by
    have hsum := hH_deriv.add hB_deriv
    have hclm : innerSL ℝ (g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        innerSL ℝ (gradient (φ i k) (x (k + 1) i) - gradient (φ i k) (x k i)) =
        innerSL ℝ (g i (afterBlock (x (k + 1)) (x k) (i.val + 1)) +
          (gradient (φ i k) (x (k + 1) i) - gradient (φ i k) (x k i))) := by
      ext v; simp
    rwa [hclm] at hsum
  have hsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq_deriv).1 h0_q
  have heq : (0 : E i →L[ℝ] ℝ) -
      innerSL ℝ (g i (afterBlock (x (k + 1)) (x k) (i.val + 1)) +
        (gradient (φ i k) (x (k + 1) i) - gradient (φ i k) (x k i))) =
      innerSL ℝ (-g i (afterBlock (x (k + 1)) (x k) (i.val + 1)) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))) := by
    ext v
    simp only [zero_sub, neg_apply, innerSL_apply_apply, inner_neg_left, inner_add_left,
      inner_sub_left]
    ring
  rwa [heq] at hsub

/-- Multi-block step difference vanishing: under bounded iterates, uniform strong convexity of the
block kernels, properness and lower semicontinuity of `f i`, and continuity of `H`,
$\lim_k \|x^{k+1} - x^k\|_2 = 0$. -/
theorem multiBlock_step_tendsto_zero {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {ν : Fin n → ℕ → ℝ} {ν_min : ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i u, f i u ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i)) (hH_cont : Continuous H)
    (hφ_sc : ∀ i k, StrongConvexOn Set.univ (ν i k) (φ i k))
    (hφ_diff : ∀ i k, DifferentiableAt ℝ (φ i k) (x k i))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ i k, ν_min ≤ ν i k)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k))) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖) atTop (𝓝 0) := by
  let xLp : ℕ → PiLp 2 E := fun k ↦ WithLp.toLp 2 (x k)
  let Φ := multiBlockCompositeObj f H
  obtain ⟨ρ, hρ_pos, hdesc⟩ := multiBlock_sufficient_decrease_toReal hseq hf_bot hf_dom hφ_sc
    hφ_diff hν_pos hν_bd
  have hΦ_lsc := lowerSemicontinuous_multiBlockCompositeObj hf_bot hf_lsc hH_cont
  let K : Set (PiLp 2 E) := closure (Set.range xLp)
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hK_ne : K.Nonempty := ⟨xLp 0, subset_closure (Set.mem_range_self 0)⟩
  obtain ⟨x_lb, _, hx_lb_min⟩ := (hΦ_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_comp
  have he_bdd : ∃ m : ℝ, ∀ k ≥ 1, m ≤ (Φ (xLp k)).toReal := by
    have hΦ_x1_top : Φ (xLp 1) ≠ ⊤ :=
      (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦ multiBlock_step_ne_top hseq hf_dom 0 i
    rcases eq_or_ne (Φ x_lb) ⊤ with htop | htop
    · exact False.elim (hΦ_x1_top (top_le_iff.1
        (htop ▸ hx_lb_min (subset_closure (Set.mem_range_self 1)))))
    · have hbot_lb := multiBlockCompositeObj_ne_bot (H := H) hf_bot x_lb
      refine ⟨(Φ x_lb).toReal, fun k hk ↦ ?_⟩
      have hle := hx_lb_min (subset_closure (Set.mem_range_self k))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      change Φ x_lb ≤ Φ (xLp (m + 1)) at hle
      have hkt : Φ (xLp (m + 1)) ≠ ⊤ :=
        (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦
          multiBlock_step_ne_top hseq hf_dom m i
      rw [← EReal.coe_toReal htop hbot_lb,
        ← EReal.coe_toReal hkt (multiBlockCompositeObj_ne_bot (H := H) hf_bot _),
        EReal.coe_le_coe_iff] at hle
      exact hle
  obtain ⟨m_lb, hm_lb⟩ := he_bdd
  let e : ℕ → ℝ := fun k ↦ (Φ (xLp (k + 1))).toReal
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    have hk := hdesc (k + 1) (Nat.le_add_left 1 k)
    linarith [mul_nonneg hρ_pos.le (sq_nonneg ‖xLp (k + 1) - xLp (k + 1 + 1)‖)]
  have he_bdd_below : BddBelow (Set.range e) := ⟨m_lb, by
    rintro _ ⟨k, rfl⟩; exact hm_lb (k + 1) (Nat.le_add_left 1 k)⟩
  have hL_lim := tendsto_atTop_ciInf he_anti he_bdd_below
  have hdiff_lim : Tendsto (fun k ↦ e k - e (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hL_lim.sub (hL_lim.comp (tendsto_add_atTop_nat 1))
  have hsq_lim : Tendsto (fun k ↦ ‖xLp (k + 1 + 1) - xLp (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_div] using hdiff_lim.div_const ρ)
    rw [le_div_iff₀ hρ_pos, norm_sub_rev (xLp (k + 1 + 1)) (xLp (k + 1)), mul_comm]
    exact hdesc (k + 1) (Nat.le_add_left 1 k)
  have hnorm_shift : Tendsto (fun k ↦ ‖xLp (k + 1 + 1) - xLp (k + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_add_atTop_iff_nat 1).1 hnorm_shift

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
private lemma multiBlock_pi_tendsto_helpers
    {x : ℕ → ∀ i, E i} {x_star : ∀ i, E i} {σ : ℕ → ℕ}
    (hstep_zero : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖)
      atTop (𝓝 0))
    (hσ : StrictMono σ)
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (x (σ j + 1))) atTop (𝓝 (WithLp.toLp 2 x_star))) :
    Tendsto (fun j ↦ x (σ j + 1)) atTop (𝓝 x_star) ∧
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ x (σ j)) atTop (𝓝 x_star) ∧
      ∀ m : ℕ, Tendsto (fun j ↦ afterBlock (x (σ j + 1)) (x (σ j)) m) atTop (𝓝 x_star) := by
  have hlim_pi : Tendsto (fun j ↦ x (σ j + 1)) atTop (𝓝 x_star) :=
    ((PiLp.continuous_ofLp 2 E).tendsto (WithLp.toLp 2 x_star)).comp hlim
  have hstep_pi : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hstep_zero
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)) i
  have hprev_pi : Tendsto (fun j ↦ x (σ j)) atTop (𝓝 x_star) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hlim_pi.sub (hstep_pi.comp hσ.tendsto_atTop)
  have hafter_lim : ∀ m : ℕ, Tendsto (fun j ↦ afterBlock (x (σ j + 1)) (x (σ j)) m)
      atTop (𝓝 x_star) := fun m ↦ by
    rw [tendsto_pi_nhds]
    intro i
    by_cases him : (i : ℕ) < m
    · simpa [afterBlock_apply_lt _ _ him] using (tendsto_pi_nhds.1 hlim_pi) i
    · simpa [afterBlock_apply_ge _ _ (not_lt.1 him)] using (tendsto_pi_nhds.1 hprev_pi) i
  exact ⟨hlim_pi, hstep_pi, hprev_pi, hafter_lim⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma multiBlock_subseq_value_tendsto {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i} {L_ker : Fin n → ℕ → ℝ} {L_max : ℝ}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i)) (hH_cont : Continuous H)
    (hφ_conv : ∀ i k, ConvexOn ℝ Set.univ (φ i k))
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u)
    (hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ L_ker i k * ‖u₁ - u₂‖)
    (hL_bd : ∀ i k, L_ker i k ≤ L_max)
    (hstep_zero : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖)
      atTop (𝓝 0))
    {x_star : ∀ i, E i} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (x (σ j + 1))) atTop (𝓝 (WithLp.toLp 2 x_star))) :
    (∀ i, f i (x_star i) ≠ ⊤) ∧
      ∀ i, Tendsto (fun j ↦ (f i (x (σ j + 1) i)).toReal) atTop (𝓝 (f i (x_star i)).toReal) := by
  obtain ⟨hlim_pi, _, hprev_pi, hafter_lim⟩ := multiBlock_pi_tendsto_helpers hstep_zero hσ hlim
  have hB_upper : ∀ i k u, bregmanDivergence (φ i k) u (x k i) ≤ L_max / 2 * ‖u - x k i‖ ^ 2 :=
    fun i k u ↦ by
      have hfd : ∀ a b : E i, ‖fderiv ℝ (φ i k) a - fderiv ℝ (φ i k) b‖ ≤
          L_ker i k * ‖a - b‖ := fun a b ↦ by
        rw [(hφ_diff i k a).hasGradientAt.hasFDerivAt.fderiv,
          (hφ_diff i k b).hasGradientAt.hasFDerivAt.fderiv]
        change ‖InnerProductSpace.toDual ℝ (E i) (gradient (φ i k) a) -
          InnerProductSpace.toDual ℝ (E i) (gradient (φ i k) b)‖ ≤ L_ker i k * ‖a - b‖
        rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact hL_φ i k a b
      have h1 := (abs_le.1 (abs_bregmanDivergence_le (fun a ↦ hφ_diff i k a) hfd u (x k i))).2
      have h2 : L_ker i k / 2 * ‖u - x k i‖ ^ 2 ≤ L_max / 2 * ‖u - x k i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hL_bd i k) zero_le_two)
          (sq_nonneg _)
      exact h1.trans h2
  have hB_star0 : ∀ i, Tendsto (fun j ↦ bregmanDivergence (φ i (σ j)) (x_star i) (x (σ j) i))
      atTop (𝓝 0) := fun i ↦ by
    refine squeeze_zero (fun j ↦ bregmanDivergence_nonneg_of_convexOn (hφ_conv i _)
        (Set.mem_univ _) (Set.mem_univ _) (hφ_diff i _ _)) (fun j ↦ hB_upper i _ _) ?_
    have hnorm0 : Tendsto (fun j ↦ ‖x_star i - x (σ j) i‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ x_star i - x (σ j) i) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := x_star i)).sub ((tendsto_pi_nhds.1 hprev_pi) i)
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 h0).pow 2)
    simpa using hnorm0.const_mul (L_max / 2)
  have hf_le_star : ∀ i j,
      (H (afterBlock (x (σ j + 1)) (x (σ j)) (i.val + 1)) : EReal) + f i (x (σ j + 1) i) ≤
        (H (Function.update (afterBlock (x (σ j + 1)) (x (σ j)) i.val) i (x_star i)) : EReal) +
          f i (x_star i) + (bregmanDivergence (φ i (σ j)) (x_star i) (x (σ j) i) : EReal) :=
    fun i j ↦ by
      have hmin := (isMultiBlockBregmanAMSeq_iff.1 hseq (σ j) i) (Set.mem_univ (x_star i))
      dsimp only at hmin
      have hB_nn : (0 : EReal) ≤
          (bregmanDivergence (φ i (σ j)) (x (σ j + 1) i) (x (σ j) i) : EReal) :=
        EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hφ_conv i _) (Set.mem_univ _)
          (Set.mem_univ _) (hφ_diff i _ _))
      rw [afterBlock_update_next] at hmin
      exact (le_add_of_nonneg_right hB_nn).trans hmin
  have hstep_finite : ∀ k i, f i (x (k + 1) i) ≠ ⊤ := fun k i ↦
    multiBlock_step_ne_top hseq hf_dom k i
  have hdesc_mono : Antitone (fun k ↦ multiBlockCompositeObj f H (WithLp.toLp 2 (x (k + 1)))) :=
    antitone_nat_of_succ_le fun k ↦
      (multiBlock_monotone_descent hseq hφ_conv (fun i m ↦ hφ_diff i m (x m i)) (k + 1)).2
  have hbound_obj : ∀ j, (multiBlockCompositeObj f H (WithLp.toLp 2 (x (σ j + 1)))).toReal ≤
      (multiBlockCompositeObj f H (WithLp.toLp 2 (x 1))).toReal := fun j ↦ by
    have hle := hdesc_mono (Nat.zero_le (σ j))
    change multiBlockCompositeObj f H (WithLp.toLp 2 (x (σ j + 1))) ≤
      multiBlockCompositeObj f H (WithLp.toLp 2 (x 1)) at hle
    have ht1 : multiBlockCompositeObj f H (WithLp.toLp 2 (x 1)) ≠ ⊤ :=
      (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦ hstep_finite 0 i
    have htj : multiBlockCompositeObj f H (WithLp.toLp 2 (x (σ j + 1))) ≠ ⊤ :=
      (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦ hstep_finite (σ j) i
    rw [← EReal.coe_toReal htj (multiBlockCompositeObj_ne_bot (H := H) hf_bot _),
      ← EReal.coe_toReal ht1 (multiBlockCompositeObj_ne_bot (H := H) hf_bot _),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hf_lb_all : ∀ l : Fin n, ∃ ml : ℝ, ∀ᶠ j in atTop, ml < (f l (x (σ j + 1) l)).toReal :=
    fun l ↦ by
      obtain ⟨ml, hml⟩ : ∃ ml : ℝ, (ml : EReal) < f l (x_star l) := by
        rcases eq_or_ne (f l (x_star l)) ⊤ with hlt | hlt
        · exact ⟨0, by rw [hlt]; exact EReal.coe_lt_top 0⟩
        · exact ⟨(f l (x_star l)).toReal - 1, by
            conv_rhs => rw [← EReal.coe_toReal hlt (hf_bot l _)]
            exact EReal.coe_lt_coe_iff.2 (by linarith)⟩
      refine ⟨ml, (((tendsto_pi_nhds.1 hlim_pi) l).eventually
        (hf_lsc l (x_star l) _ hml)).mono fun j hj ↦ ?_⟩
      exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hstep_finite (σ j) l) (hf_bot l _)])
  have hH_x : Tendsto (fun j ↦ H (x (σ j + 1))) atTop (𝓝 (H x_star)) :=
    (hH_cont.tendsto x_star).comp hlim_pi
  have hH_lb : ∀ᶠ j in atTop, H x_star - 1 < H (x (σ j + 1)) :=
    hH_x.eventually (Ioi_mem_nhds (by linarith))
  have hfx_top : ∀ i : Fin n, f i (x_star i) ≠ ⊤ := by
    intro i htop
    have hlim_seq : Tendsto (fun j ↦ (f i (x (σ j + 1) i)).toReal) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      have hlt : (B : EReal) < f i (x_star i) := by rw [htop]; exact EReal.coe_lt_top B
      obtain ⟨J, hJ⟩ := eventually_atTop.1
        (((tendsto_pi_nhds.1 hlim_pi) i).eventually (hf_lsc i (x_star i) _ hlt))
      refine ⟨J, fun j hj ↦ ?_⟩
      have hn : (B : EReal) < f i (x (σ j + 1) i) := hJ j hj
      rw [← EReal.coe_toReal (hstep_finite (σ j) i) (hf_bot i _), EReal.coe_lt_coe_iff] at hn
      exact hn.le
    choose ml hml using hf_lb_all
    have hrest_lb : ∀ᶠ j in atTop,
        ∑ l ∈ Finset.univ.erase i, ml l ≤
          ∑ l ∈ Finset.univ.erase i, (f l (x (σ j + 1) l)).toReal := by
      have hall := (Filter.eventually_all_finset (Finset.univ.erase i)).2 fun l _ ↦ hml l
      filter_upwards [hall] with j hj
      exact Finset.sum_le_sum fun l hl ↦ (hj l hl).le
    let M : ℝ := (multiBlockCompositeObj f H (WithLp.toLp 2 (x 1))).toReal -
      (H x_star - 1) - ∑ l ∈ Finset.univ.erase i, ml l
    have htop_rhs : ∀ᶠ j in atTop, (f i (x (σ j + 1) i)).toReal ≤ M := by
      filter_upwards [hrest_lb, hH_lb] with j hj_rest hj_H
      have hobj_eq : (multiBlockCompositeObj f H (WithLp.toLp 2 (x (σ j + 1)))).toReal =
          H (x (σ j + 1)) + ∑ l : Fin n, (f l (x (σ j + 1) l)).toReal :=
        multiBlockCompositeObj_toReal hf_bot fun l ↦ hstep_finite (σ j) l
      have hsplit : ∑ l : Fin n, (f l (x (σ j + 1) l)).toReal =
          (f i (x (σ j + 1) i)).toReal +
            ∑ l ∈ Finset.univ.erase i, (f l (x (σ j + 1) l)).toReal :=
        (Finset.add_sum_erase Finset.univ (fun l ↦ (f l (x (σ j + 1) l)).toReal)
          (Finset.mem_univ i)).symm
      have hb := hbound_obj j
      rw [hobj_eq, hsplit] at hb
      dsimp only [M]
      linarith
    obtain ⟨j, hj1, hj2⟩ := (htop_rhs.and (hlim_seq.eventually (eventually_gt_atTop M))).exists
    linarith
  refine ⟨hfx_top, fun i ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlsc_ev : ∀ᶠ j in atTop,
      (f i (x_star i)).toReal - ε < (f i (x (σ j + 1) i)).toReal := by
    have hlt : (((f i (x_star i)).toReal - ε : ℝ) : EReal) < f i (x_star i) := by
      conv_rhs => rw [← EReal.coe_toReal (hfx_top i) (hf_bot i _)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [((tendsto_pi_nhds.1 hlim_pi) i).eventually
      (hf_lsc i (x_star i) _ hlt)] with j hj
    exact EReal.coe_lt_coe_iff.1
      (by rwa [EReal.coe_toReal (hstep_finite (σ j) i) (hf_bot i _)])
  have hH_f1 : Tendsto (fun j ↦ H (afterBlock (x (σ j + 1)) (x (σ j)) (i.val + 1)))
      atTop (𝓝 (H x_star)) :=
    (hH_cont.tendsto x_star).comp (hafter_lim (i.val + 1))
  have hupd_star : Tendsto (fun j ↦
      Function.update (afterBlock (x (σ j + 1)) (x (σ j)) i.val) i (x_star i))
      atTop (𝓝 x_star) := by
    rw [tendsto_pi_nhds]
    intro l
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self]; exact tendsto_const_nhds
    · simp only [Function.update_of_ne hl]
      exact (tendsto_pi_nhds.1 (hafter_lim i.val)) l
  have hH_f2 : Tendsto (fun j ↦
      H (Function.update (afterBlock (x (σ j + 1)) (x (σ j)) i.val) i (x_star i)))
      atTop (𝓝 (H x_star)) :=
    (hH_cont.tendsto x_star).comp hupd_star
  have hH1_ev : ∀ᶠ j in atTop,
      |H (afterBlock (x (σ j + 1)) (x (σ j)) (i.val + 1)) - H x_star| < ε / 3 :=
    eventually_atTop.2 ((Metric.tendsto_atTop.1 hH_f1) (ε / 3) (by positivity))
  have hH2_ev : ∀ᶠ j in atTop,
      |H (Function.update (afterBlock (x (σ j + 1)) (x (σ j)) i.val) i (x_star i)) - H x_star| <
        ε / 3 :=
    eventually_atTop.2 ((Metric.tendsto_atTop.1 hH_f2) (ε / 3) (by positivity))
  have hB_ev : ∀ᶠ j in atTop,
      bregmanDivergence (φ i (σ j)) (x_star i) (x (σ j) i) < ε / 3 :=
    (hB_star0 i).eventually (Iio_mem_nhds (by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlsc_ev.and (hH1_ev.and (hH2_ev.and hB_ev)))
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hlow, h1, h2, hB⟩ := hJ j hj
  have hle_j := hf_le_star i j
  rw [← EReal.coe_toReal (hstep_finite (σ j) i) (hf_bot i _),
    ← EReal.coe_toReal (hfx_top i) (hf_bot i _),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_j
  rw [abs_lt] at h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_multiBlock_partial_grad {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i}
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (i : Fin n) :
    Continuous (g i) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hcont_fd : ContinuousAt (fderiv ℝ H) p := (hH_c1 p).continuousAt_fderiv one_ne_zero
  have hfd_eq : ∀ q, g i q = (InnerProductSpace.toDual ℝ (E i)).symm
      ((fderiv ℝ H q).comp (ContinuousLinearMap.single ℝ E i)) := fun q ↦ by
    rw [(hH_grad q).fderiv, sum_innerSL_proj_comp_single]
    exact (LinearIsometryEquiv.symm_apply_apply (InnerProductSpace.toDual ℝ (E i)) _).symm
  rw [funext hfd_eq]
  have hc_comp : Continuous (fun ω : (∀ j, E j) →L[ℝ] ℝ ↦
      ω.comp (ContinuousLinearMap.single ℝ E i)) :=
    ((ContinuousLinearMap.compL ℝ (E i) (∀ j, E j) ℝ).flip
      (ContinuousLinearMap.single ℝ E i)).continuous
  exact ((InnerProductSpace.toDual ℝ (E i)).symm.continuous.continuousAt).comp
    ((hc_comp.continuousAt).comp hcont_fd)

/-- Multi-block cluster-point criticality: under bounded iterates, uniform strong convexity, and
uniform kernel gradient Lipschitz bounds `L_max`, every cluster point of `{x_k}` is a limiting
critical point of `multiBlockCompositeObj f H`. -/
theorem multiBlock_cluster_is_critical {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {ν L_ker : Fin n → ℕ → ℝ} {ν_min L_max : ℝ}
    {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_sc : ∀ i k, StrongConvexOn Set.univ (ν i k) (φ i k))
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ i k, ν_min ≤ ν i k)
    (hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ L_ker i k * ‖u₁ - u₂‖)
    (hL_bd : ∀ i k, L_ker i k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k)))
    {x_star_lp : PiLp 2 E}
    (hx_star : x_star_lp ∈ TauCeti.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x k))) :
    (0 : PiLp 2 E →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H) x_star_lp := by
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun p ↦ (hH_c1 p).continuousAt
  have hstep_zero := multiBlock_step_tendsto_zero hseq hf_bot hf_dom hf_lsc hH_cont hφ_sc
    (fun i k ↦ hφ_diff i k (x k i)) hν_pos hν_bd hbdd
  obtain ⟨σ, hσ, hσ_lim⟩ := TauCeti.mem_omegaLimitSet_iff_exists_subseq.1 hx_star
  let x_star : ∀ i, E i := x_star_lp.ofLp
  have hx_eq : x_star_lp = WithLp.toLp 2 x_star := rfl
  have hlim_succ : Tendsto (fun j ↦ WithLp.toLp 2 (x (σ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 x_star)) := by
    have hstep_sub : Tendsto (fun j ↦
        WithLp.toLp 2 (x (σ j + 1)) - WithLp.toLp 2 (x (σ j))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hstep_zero.comp hσ.tendsto_atTop)
    rw [← hx_eq]
    simpa [Function.comp_apply] using hσ_lim.add hstep_sub
  have ⟨hfx_top, hval_i⟩ := multiBlock_subseq_value_tendsto hseq hf_bot hf_dom hf_lsc hH_cont
    (fun i k ↦ strongConvexOn_zero.mp ((hφ_sc i k).mono (hν_pos.le.trans (hν_bd i k))))
    hφ_diff hL_φ hL_bd hstep_zero hσ hlim_succ
  obtain ⟨hlim_pi, hstep_pi, _, hafter_lim⟩ := multiBlock_pi_tendsto_helpers hstep_zero hσ hlim_succ
  have hg_cont : ∀ i : Fin n, Continuous (g i) :=
    continuous_multiBlock_partial_grad hH_c1 hH_grad
  have hsub_mem := fun j i ↦ multiBlock_step_subdiff_mem hseq hf_bot hf_dom hH_grad hφ_diff (σ j) i
  have hcrit_all : ∀ i : Fin n, innerSL ℝ (-g i x_star) ∈
      VariationalAnalysis.limitingSubdiff (f i) (x_star i) := fun i ↦ by
    have hgrad_zero : Tendsto (fun j ↦
        gradient (φ i (σ j)) (x (σ j) i) - gradient (φ i (σ j)) (x (σ j + 1) i))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ (hL_φ i (σ j) (x (σ j) i) (x (σ j + 1) i)).trans
          (mul_le_mul_of_nonneg_right (hL_bd i (σ j)) (norm_nonneg _))) ?_
      have hni0 : Tendsto (fun j ↦ ‖x (σ j) i - x (σ j + 1) i‖) atTop (𝓝 0) := by
        have hi_step : Tendsto (fun k ↦ x (k + 1) i - x k i) atTop (𝓝 0) :=
          ((continuous_apply i).tendsto 0).comp hstep_pi
        have := (tendsto_zero_iff_norm_tendsto_zero.1 (hi_step.comp hσ.tendsto_atTop))
        simpa only [Function.comp_apply, norm_sub_rev] using this
      simpa using hni0.const_mul L_max
    have hv_lim : Tendsto (fun j ↦
        -g i (afterBlock (x (σ j + 1)) (x (σ j)) (i.val + 1)) +
          (gradient (φ i (σ j)) (x (σ j) i) - gradient (φ i (σ j)) (x (σ j + 1) i)))
        atTop (𝓝 (-g i x_star)) := by
      have h1 := (((hg_cont i).tendsto x_star).comp (hafter_lim (i.val + 1))).neg
      simpa only [Function.comp_apply, add_zero] using h1.add hgrad_zero
    exact limitingSubdiff_closed_of_tendsto_val (hf_bot i (x_star i)) (hfx_top i)
      (fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ (hsub_mem j i))
      ((tendsto_pi_nhds.1 hlim_pi) i) (hval_i i) hv_lim
  rw [hx_eq]
  exact (zero_mem_limitingSubdiff_multiBlock_iff hf_bot hf_lsc (hH_c1 x_star)
    (hH_grad x_star)).2 hcrit_all

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
private lemma sum_norm_le_sqrt_mul_piLp_norm (v : ∀ i, E i) :
    (∑ i : Fin n, ‖v i‖) ≤ Real.sqrt n * ‖WithLp.toLp 2 v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hnorm_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hsq : (∑ i : Fin n, ‖v i‖) ^ 2 ≤ (Real.sqrt n * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hnorm_sq]
    exact hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq

omit [∀ i, FiniteDimensional ℝ (E i)] in
private lemma piLp_clm_opNorm_le_sum (v : ∀ i, E i) :
    ‖(∑ i : Fin n, (innerSL ℝ (v i)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp
        (PiLp.continuousLinearEquiv 2 ℝ E : PiLp 2 E →L[ℝ] ∀ i, E i)‖ ≤
      ∑ i : Fin n, ‖v i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun q ↦ ?_
  have hval : ((∑ i : Fin n, (innerSL ℝ (v i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp
      (PiLp.continuousLinearEquiv 2 ℝ E : PiLp 2 E →L[ℝ] ∀ i, E i)) q =
      ∑ i : Fin n, ⟪v i, q i⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply,
      ContinuousLinearMap.proj_apply]
    rfl
  rw [hval, Real.norm_eq_abs, Finset.sum_mul]
  calc |∑ i : Fin n, ⟪v i, q i⟫_ℝ|
      ≤ ∑ i : Fin n, |⟪v i, q i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖v i‖ * ‖q i‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
    _ ≤ ∑ i : Fin n, ‖v i‖ * ‖q‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le q i) (norm_nonneg _)

private lemma multiBlock_step_rel_subdiff_mem {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u) (k : ℕ) :
    let v : ∀ i, E i := fun i ↦
      (g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))
    (∑ i : Fin n, (innerSL ℝ (v i)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp
        (PiLp.continuousLinearEquiv 2 ℝ E : PiLp 2 E →L[ℝ] ∀ i, E i) ∈
      VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H)
        (WithLp.toLp 2 (x (k + 1))) := by
  intro v
  have hsub := fun i ↦ multiBlock_step_subdiff_mem hseq hf_bot hf_dom hH_grad hφ_diff k i
  rw [mem_limitingSubdiff_multiBlock_iff hf_bot hf_lsc (hH_c1 (x (k + 1))) (hH_grad (x (k + 1)))]
  intro i
  have hv_eq : v i - g i (x (k + 1)) =
      -g i (afterBlock (x (k + 1)) (x k) (i.val + 1)) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i)) := by
    dsimp [v]; abel
  rw [hv_eq]
  exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ (hsub i)

private lemma multiBlock_exists_rel_subdiff_le_sum {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u) (k : ℕ) :
    ∃ w ∈ VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H)
        (WithLp.toLp 2 (x (k + 1))),
      ‖w‖ ≤ ∑ i : Fin n,
        ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
          (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖ := by
  let v : ∀ i, E i := fun i ↦
    (g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
      (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))
  exact ⟨(∑ i : Fin n, (innerSL ℝ (v i)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp
      (PiLp.continuousLinearEquiv 2 ℝ E : PiLp 2 E →L[ℝ] ∀ i, E i),
    multiBlock_step_rel_subdiff_mem hseq hf_bot hf_dom hf_lsc hH_c1 hH_grad hφ_diff k,
    piLp_clm_opNorm_le_sum v⟩

/-- Pointwise multi-block relative error: for every `k : ℕ`, there exists `L > 0` and a limiting
subgradient `w ∈ ∂Φ(x^{k+1})` with `‖w‖ ≤ L ‖x^{k+1} - x^k‖`. -/
theorem multiBlock_relative_error_pointwise {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {L_ker : Fin n → ℕ → ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u)
    (hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ L_ker i k * ‖u₁ - u₂‖)
    (k : ℕ) :
    ∃ L > (0 : ℝ), ∃ w ∈ VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H)
      (WithLp.toLp 2 (x (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖ := by
  obtain ⟨w, hw_mem, hw_le⟩ :=
    multiBlock_exists_rel_subdiff_le_sum hseq hf_bot hf_dom hf_lsc hH_c1 hH_grad hφ_diff k
  let d := WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)
  by_cases hd0 : ‖d‖ = 0
  · have hxeqs : x (k + 1) = x k := by
      have hdeq : d = 0 := norm_eq_zero.1 hd0
      exact congrArg WithLp.ofLp (sub_eq_zero.1 hdeq)
    have hafter_eq : ∀ m : ℕ, afterBlock (x k) (x k) m = x k := fun m ↦ by
      funext j; simp [afterBlock_def]
    have hw_zero : ‖w‖ ≤ 0 := by
      refine hw_le.trans_eq ?_
      simp [hxeqs, hafter_eq]
    exact ⟨1, zero_lt_one, w, hw_mem, hw_zero.trans (by rw [hd0, mul_zero])⟩
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    let M_k : ℝ :=
      (∑ i : Fin n, ‖g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))‖) / ‖d‖
    let L_sum : ℝ := ∑ i : Fin n, max (L_ker i k) 0
    have hMk_nn : 0 ≤ M_k := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hd_pos.le
    have hLsum_nn : 0 ≤ L_sum := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    let L : ℝ := M_k + L_sum + 1
    refine ⟨L, by positivity, w, hw_mem, ?_⟩
    have hv_le : ∀ i : Fin n,
        ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
          (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖ ≤
          ‖g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))‖ +
            max (L_ker i k) 0 * ‖d‖ := fun i ↦ by
      have hφ_i : ‖gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i)‖ ≤
          max (L_ker i k) 0 * ‖d‖ := by
        have hstep_i : ‖x k i - x (k + 1) i‖ ≤ ‖d‖ := by
          rw [norm_sub_rev]
          exact PiLp.norm_apply_le d i
        exact (hL_φ i k _ _).trans
          (mul_le_mul (le_max_left _ _) hstep_i (norm_nonneg _) (le_max_right _ _))
      exact (norm_add_le _ _).trans (add_le_add le_rfl hφ_i)
    have hsum_v : ∑ i : Fin n,
        ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
          (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖ ≤ (M_k + L_sum) * ‖d‖ := by
      calc ∑ i : Fin n,
            ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
              (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖
          ≤ ∑ i : Fin n,
              (‖g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))‖ +
                max (L_ker i k) 0 * ‖d‖) := Finset.sum_le_sum fun i _ ↦ hv_le i
        _ = (∑ i : Fin n, ‖g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))‖) +
              (∑ i : Fin n, max (L_ker i k) 0 * ‖d‖) := Finset.sum_add_distrib
        _ = M_k * ‖d‖ + L_sum * ‖d‖ := by
            rw [div_mul_cancel₀ _ hd_pos.ne', ← Finset.sum_mul]
        _ = (M_k + L_sum) * ‖d‖ := by ring
    calc ‖w‖ ≤ _ := hw_le
      _ ≤ (M_k + L_sum) * ‖d‖ := hsum_v
      _ ≤ L * ‖d‖ := by dsimp [L]; nlinarith [norm_nonneg d]

/-- Uniform multi-block relative error: under uniform kernel gradient Lipschitzness
`L_ker i k ≤ L_max` and local Lipschitzness of the partial gradients `g i` on bounded sets, there
exists a uniform constant `L > 0` independent of `k` such that
`∃ w ∈ ∂Φ(x^{k+1}), ‖w‖ ≤ L ‖x^{k+1} - x^k‖`. -/
theorem multiBlock_relative_error_uniform {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {L_ker : Fin n → ℕ → ℝ} {L_max : ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u)
    (hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ L_ker i k * ‖u₁ - u₂‖)
    (hL_bd : ∀ i k, L_ker i k ≤ L_max)
    (hg_lip_bdd : ∀ s : Set (∀ i, E i), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ∀ i : Fin n, ‖g i u - g i v‖ ≤ M * ‖u - v‖)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k))) :
    ∃ L > (0 : ℝ), ∀ k : ℕ, ∃ w ∈ VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H)
      (WithLp.toLp 2 (x (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ E
  have hbdd_pi : Bornology.IsBounded (Set.range x) := by
    have hr : Set.range x = e '' Set.range (fun k ↦ WithLp.toLp 2 (x k)) := by
      ext p
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨WithLp.toLp 2 (x k), ⟨k, rfl⟩, hk⟩,
        fun ⟨q, ⟨k, hq⟩, hp⟩ ↦ ⟨k, by rw [← hq] at hp; exact hp⟩⟩
    rw [hr]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨R, hR⟩ := hbdd_pi.subset_closedBall (0 : ∀ i, E i)
  have hR_norm : ∀ k, ‖x k‖ ≤ max R 0 := fun k ↦ by
    have hk := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
    rw [dist_zero_right] at hk
    exact hk.trans (le_max_left R 0)
  let s : Set (∀ i, E i) := Metric.closedBall 0 (max R 0)
  have hx_mem : ∀ k, x k ∈ s := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR_norm k
  have hafter_mem : ∀ k m, afterBlock (x (k + 1)) (x k) m ∈ s := fun k m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    rw [afterBlock_def]
    split_ifs
    · exact (norm_le_pi_norm (x (k + 1)) i).trans (hR_norm (k + 1))
    · exact (norm_le_pi_norm (x k) i).trans (hR_norm k)
  obtain ⟨M_g, hMg_nn, hMg⟩ := hg_lip_bdd s Metric.isBounded_closedBall
  let L_max_nn := max L_max 0
  let L : ℝ := Real.sqrt n * ((n : ℝ) * M_g + L_max_nn) + 1
  refine ⟨L, by positivity, fun k ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_le⟩ :=
    multiBlock_exists_rel_subdiff_le_sum hseq hf_bot hf_dom hf_lsc hH_c1 hH_grad hφ_diff k
  let d := WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)
  have hafter_dist : ∀ i : Fin n, ‖x (k + 1) - afterBlock (x (k + 1)) (x k) (i.val + 1)‖ ≤
      ‖d‖ := fun i ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg d)]
    intro j
    change ‖x (k + 1) j - afterBlock (x (k + 1)) (x k) (i.val + 1) j‖ ≤ ‖d‖
    rw [afterBlock_def]
    split_ifs
    · simp
    · exact PiLp.norm_apply_le d j
  have hv_le : ∀ i : Fin n,
      ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖ ≤
        M_g * ‖d‖ + L_max_nn * ‖x (k + 1) i - x k i‖ := fun i ↦ by
    have hg_term : ‖g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))‖ ≤
        M_g * ‖d‖ :=
      (hMg _ (hx_mem (k + 1)) _ (hafter_mem k (i.val + 1)) i).trans
        (mul_le_mul_of_nonneg_left (hafter_dist i) hMg_nn)
    have hφ_term : ‖gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i)‖ ≤
        L_max_nn * ‖x (k + 1) i - x k i‖ := by
      rw [norm_sub_rev (x (k + 1) i) (x k i)]
      exact (hL_φ i k _ _).trans
        (mul_le_mul_of_nonneg_right ((hL_bd i k).trans (le_max_left _ _)) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add hg_term hφ_term)
  have hsum_v : ∑ i : Fin n,
      ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖ ≤ (n : ℝ) * M_g * ‖d‖ +
      L_max_nn * ∑ i : Fin n, ‖x (k + 1) i - x k i‖ := by
    calc ∑ i : Fin n,
          ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
            (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖
        ≤ ∑ i : Fin n, (M_g * ‖d‖ + L_max_nn * ‖x (k + 1) i - x k i‖) :=
          Finset.sum_le_sum fun i _ ↦ hv_le i
      _ = (∑ _i : Fin n, M_g * ‖d‖) + ∑ i : Fin n, L_max_nn * ‖x (k + 1) i - x k i‖ :=
          Finset.sum_add_distrib
      _ = (n : ℝ) * M_g * ‖d‖ + L_max_nn * ∑ i : Fin n, ‖x (k + 1) i - x k i‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
  have hsum_dx : ∑ i : Fin n, ‖x (k + 1) i - x k i‖ ≤ Real.sqrt n * ‖d‖ :=
    sum_norm_le_sqrt_mul_piLp_norm (fun i ↦ x (k + 1) i - x k i)
  have hsqrt_ge1 : ∀ m : ℕ, 0 < m → (1 : ℝ) ≤ Real.sqrt m := fun m hm ↦ by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  refine ⟨w, hw_mem, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hw0 : ‖w‖ ≤ 0 := by
      refine hw_le.trans_eq ?_
      simp
    exact hw0.trans (by positivity)
  · have h1le : (n : ℝ) * M_g * ‖d‖ ≤ Real.sqrt n * ((n : ℝ) * M_g * ‖d‖) :=
      le_mul_of_one_le_left (by positivity) (hsqrt_ge1 n hn_pos)
    calc ‖w‖ ≤ _ := hw_le
      _ ≤ (n : ℝ) * M_g * ‖d‖ + L_max_nn * (Real.sqrt n * ‖d‖) :=
          hsum_v.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left hsum_dx (le_max_right _ _)) _)
      _ ≤ Real.sqrt n * ((n : ℝ) * M_g * ‖d‖) + L_max_nn * (Real.sqrt n * ‖d‖) :=
          add_le_add h1le le_rfl
      _ = Real.sqrt n * ((n : ℝ) * M_g + L_max_nn) * ‖d‖ := by ring
      _ ≤ L * ‖d‖ := by dsimp [L]; nlinarith [norm_nonneg d]

/-- Multi-block subdifferential distance vanishing: under bounded iterates, `C¹` smoothness of `H`,
uniform strong convexity, and uniform kernel smoothness,
$\lim_k \mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 0$. -/
theorem multiBlock_subdiff_dist_tendsto_zero {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {ν L_ker : Fin n → ℕ → ℝ} {ν_min L_max : ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_sc : ∀ i k, StrongConvexOn Set.univ (ν i k) (φ i k))
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ i k, ν_min ≤ ν i k)
    (hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ L_ker i k * ‖u₁ - u₂‖)
    (hL_bd : ∀ i k, L_ker i k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k))) :
    Tendsto (fun k ↦ Metric.infDist (0 : PiLp 2 E →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H)
        (WithLp.toLp 2 (x k)))) atTop (𝓝 0) := by
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun p ↦ (hH_c1 p).continuousAt
  have hstep_zero := multiBlock_step_tendsto_zero hseq hf_bot hf_dom hf_lsc hH_cont hφ_sc
    (fun i k ↦ hφ_diff i k (x k i)) hν_pos hν_bd hbdd
  have hg_cont := continuous_multiBlock_partial_grad hH_c1 hH_grad
  let e := PiLp.continuousLinearEquiv 2 ℝ E
  have hbdd_pi : Bornology.IsBounded (Set.range x) := by
    have hr : Set.range x = e '' Set.range (fun k ↦ WithLp.toLp 2 (x k)) := by
      ext p
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨WithLp.toLp 2 (x k), ⟨k, rfl⟩, hk⟩,
        fun ⟨q, ⟨k, hq⟩, hp⟩ ↦ ⟨k, by rw [← hq] at hp; exact hp⟩⟩
    rw [hr]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨R, hR⟩ := hbdd_pi.subset_closedBall (0 : ∀ i, E i)
  have hR_norm : ∀ k, ‖x k‖ ≤ max R 0 := fun k ↦ by
    have hk := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
    rw [dist_zero_right] at hk
    exact hk.trans (le_max_left R 0)
  let s : Set (∀ i, E i) := Metric.closedBall 0 (max R 0)
  have hx_mem : ∀ k, x k ∈ s := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR_norm k
  have hafter_mem : ∀ k m, afterBlock (x (k + 1)) (x k) m ∈ s := fun k m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    rw [afterBlock_def]
    split_ifs
    · exact (norm_le_pi_norm (x (k + 1)) i).trans (hR_norm (k + 1))
    · exact (norm_le_pi_norm (x k) i).trans (hR_norm k)
  let L_max_nn := max L_max 0
  have hv_zero : ∀ i : Fin n, Tendsto (fun k ↦
      ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖) atTop (𝓝 0) := fun i ↦ by
    have hucont : UniformContinuousOn (g i) s :=
      (isCompact_closedBall (0 : ∀ j, E j) (max R 0)).uniformContinuousOn_of_continuous
        (hg_cont i).continuousOn
    have hg_i0 : Tendsto (fun k ↦
        ‖g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hucont ε hε
      filter_upwards [hstep_zero.eventually (Iio_mem_nhds hδ_pos)] with k hk
      rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm]
      refine hδ _ (hx_mem (k + 1)) _ (hafter_mem k (i.val + 1)) ?_
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ?_ hk
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      change ‖x (k + 1) j - afterBlock (x (k + 1)) (x k) (i.val + 1) j‖ ≤ _
      rw [afterBlock_def]
      split_ifs
      · simp
      · exact PiLp.norm_apply_le (WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)) j
    have hdx_i0 : Tendsto (fun k ↦ ‖x k i - x (k + 1) i‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          rw [norm_sub_rev]
          exact PiLp.norm_apply_le (WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)) i)
        hstep_zero
    have hφ_i0 : Tendsto (fun k ↦ ‖gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i)‖)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hL_φ i k _ _).trans
          (mul_le_mul_of_nonneg_right ((hL_bd i k).trans (le_max_left _ _)) (norm_nonneg _)))
        (by simpa using hdx_i0.const_mul L_max_nn)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)
      (by simpa using hg_i0.add hφ_i0)
  have hsum_zero : Tendsto (fun k ↦ ∑ i : Fin n,
      ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖) atTop (𝓝 0) := by
    have hfin : ∀ s : Finset (Fin n), Tendsto (fun k ↦ ∑ i ∈ s,
        ‖(g i (x (k + 1)) - g i (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
          (gradient (φ i k) (x k i) - gradient (φ i k) (x (k + 1) i))‖) atTop (𝓝 0) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        simpa using (hv_zero a).add ih
    exact hfin Finset.univ
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hsum_zero
  obtain ⟨w, hw_mem, hw_le⟩ :=
    multiBlock_exists_rel_subdiff_le_sum hseq hf_bot hf_dom hf_lsc hH_c1 hH_grad hφ_diff k
  calc Metric.infDist (0 : PiLp 2 E →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H)
          (WithLp.toLp 2 (x (k + 1))))
      ≤ dist (0 : PiLp 2 E →L[ℝ] ℝ) w := Metric.infDist_le_dist_of_mem hw_mem
    _ = ‖w‖ := dist_zero_left w
    _ ≤ _ := hw_le

/-- Multi-block finite-length global convergence under the Kurdyka–Łojasiewicz property: if
`multiBlockCompositeObj f H` satisfies `VariationalAnalysis.IsSubdiffKLFun`, then under bounded
iterates, uniform kernel strong convexity and smoothness, and local Lipschitzness of `g i` on
bounded sets, the multi-block Bregman AM sequence has finite length (`Summable`) and converges to a
limiting critical point of `multiBlockCompositeObj f H`. -/
theorem multiBlock_kl_tendsto {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {ν L_ker : Fin n → ℕ → ℝ} {ν_min L_max : ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p)
    (hφ_sc : ∀ i k, StrongConvexOn Set.univ (ν i k) (φ i k))
    (hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ i k, ν_min ≤ ν i k)
    (hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ L_ker i k * ‖u₁ - u₂‖)
    (hL_bd : ∀ i k, L_ker i k ≤ L_max)
    (hg_lip_bdd : ∀ s : Set (∀ i, E i), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ∀ i : Fin n, ‖g i u - g i v‖ ≤ M * ‖u - v‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (multiBlockCompositeObj f H))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k))) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖) ∧
      ∃ x_star : PiLp 2 E,
        Tendsto (fun k ↦ WithLp.toLp 2 (x k)) atTop (𝓝 x_star) ∧
        (0 : PiLp 2 E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H) x_star := by
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun p ↦ (hH_c1 p).continuousAt
  have hstep_zero := multiBlock_step_tendsto_zero hseq hf_bot hf_dom hf_lsc hH_cont hφ_sc
    (fun i k ↦ hφ_diff i k (x k i)) hν_pos hν_bd hbdd
  obtain ⟨ρ, hρ_pos, hdesc⟩ := multiBlock_sufficient_decrease hseq hφ_sc
    (fun i k ↦ hφ_diff i k (x k i)) hν_pos hν_bd
  obtain ⟨L, hL_pos, hrel⟩ := multiBlock_relative_error_uniform hseq hf_bot hf_dom hf_lsc hH_c1
    hH_grad hφ_diff hL_φ hL_bd hg_lip_bdd hbdd
  let xLp : ℕ → PiLp 2 E := fun k ↦ WithLp.toLp 2 (x k)
  let x' : ℕ → PiLp 2 E := fun k ↦ xLp (k + 1)
  have hbdd' : Bornology.IsBounded (Set.range x') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k + 1))
  have htop' : ∀ k, multiBlockCompositeObj f H (x' k) ≠ ⊤ := fun k ↦
    (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦ multiBlock_step_ne_top hseq hf_dom k i
  have hH1' : ∃ a > (0 : ℝ), ∀ k,
      multiBlockCompositeObj f H (x' (k + 1)) + ((a * ‖x' (k + 1) - x' k‖ ^ 2 : ℝ) : EReal) ≤
        multiBlockCompositeObj f H (x' k) :=
    ⟨ρ, hρ_pos, fun k ↦ by dsimp only [x', xLp]; rw [norm_sub_rev]; exact hdesc (k + 1)⟩
  have hH2' : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H) (x' (k + 1)),
        ‖w‖ ≤ b * ‖x' (k + 1) - x' k‖ :=
    ⟨L, hL_pos, fun k ↦ hrel (k + 1)⟩
  have hH3' : ∀ (p : PiLp 2 E) (σ : ℕ → ℕ),
      StrictMono σ → Tendsto (x' ∘ σ) atTop (𝓝 p) →
      multiBlockCompositeObj f H p ≠ ⊤ ∧
        Tendsto (fun j ↦ (multiBlockCompositeObj f H (x' (σ j))).toReal) atTop
          (𝓝 (multiBlockCompositeObj f H p).toReal) := by
    intro p σ hσ hp_lim
    have hp_eq : p = WithLp.toLp 2 p.ofLp := rfl
    have hlim_sub : Tendsto (fun j ↦ WithLp.toLp 2 (x (σ j + 1))) atTop
        (𝓝 (WithLp.toLp 2 p.ofLp)) := hp_eq ▸ hp_lim
    have ⟨hfp, hval_i⟩ := multiBlock_subseq_value_tendsto hseq hf_bot hf_dom hf_lsc hH_cont
      (fun i k ↦ strongConvexOn_zero.mp ((hφ_sc i k).mono (hν_pos.le.trans (hν_bd i k))))
      hφ_diff hL_φ hL_bd hstep_zero hσ hlim_sub
    have hptop : multiBlockCompositeObj f H p ≠ ⊤ :=
      (multiBlockCompositeObj_ne_top_iff hf_bot p).2 hfp
    refine ⟨hptop, ?_⟩
    have hH_sub : Tendsto (fun j ↦ H (x (σ j + 1))) atTop (𝓝 (H p.ofLp)) :=
      (hH_cont.tendsto p.ofLp).comp (((PiLp.continuous_ofLp 2 E).tendsto p).comp hp_lim)
    have hsum_sub : Tendsto (fun j ↦ ∑ i : Fin n, (f i (x (σ j + 1) i)).toReal) atTop
        (𝓝 (∑ i : Fin n, (f i (p i)).toReal)) :=
      tendsto_finset_sum_real Finset.univ fun i _ ↦ hval_i i
    have hsum_lim : Tendsto (fun j ↦
        H (x (σ j + 1)) + ∑ i : Fin n, (f i (x (σ j + 1) i)).toReal) atTop
        (𝓝 (H p.ofLp + ∑ i : Fin n, (f i (p i)).toReal)) :=
      hH_sub.add hsum_sub
    have heq_p : (multiBlockCompositeObj f H p).toReal =
        H p.ofLp + ∑ i : Fin n, (f i (p i)).toReal :=
      multiBlockCompositeObj_toReal hf_bot hfp
    have heq_j : ∀ j, (multiBlockCompositeObj f H (x' (σ j))).toReal =
        H (x (σ j + 1)) + ∑ i : Fin n, (f i (x (σ j + 1) i)).toReal := fun j ↦
      multiBlockCompositeObj_toReal hf_bot fun i ↦ multiBlock_step_ne_top hseq hf_dom (σ j) i
    rw [heq_p]
    exact hsum_lim.congr fun j ↦ (heq_j j).symm
  obtain ⟨_, _, hsumm', x_star, hx'_lim, hcrit⟩ :=
    TauCeti.summable_norm_sub_and_tendsto_of_kl_descent
      (multiBlockCompositeObj_ne_bot hf_bot) hkl hbdd' htop' hH1' hH2' hH3'
  exact ⟨(summable_nat_add_iff 1).1 hsumm', x_star,
    (tendsto_add_atTop_iff_nat 1).1 hx'_lim, hcrit⟩

end MultiBlockAsymptoticsAndKL

end Papers.arxiv_1605_08290
