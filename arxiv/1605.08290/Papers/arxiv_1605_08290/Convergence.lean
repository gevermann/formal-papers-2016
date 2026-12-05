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
public import Papers.arxiv_1605_08290.PreliminaryTools

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convergence Analysis of the Bregman Alternating Minimization Frame (Section 3.2)

Formalizes the convergence theory in Section 3.2 of `arXiv:1605.08290v1` for two-block Bregman
Alternating Minimization (`IsBregmanAMSeq`):

- **Theorem 1**: global monotone decrease
  `Φ(y_{k+1}, z_{k+1}) ≤ Φ(y_{k+1}, z_k) ≤ Φ(y_k, z_k)`.
- **Lemma 1**: fixed-iteration quadratic decrease under `min (ν₁ k) (ν₂ k) > 0`, and repaired
  uniform quadratic decrease `Φ(x_{k+1}) + ρ ‖x_k - x_{k+1}‖² ≤ Φ(x_k)` under
  `0 < ν_min ≤ min (ν₁ k) (ν₂ k)`.
- **Lemma 2 (repaired)**: vanishing step differences `‖x_{k+1} - x_k‖ → 0` and limiting
  criticality of every cluster point under bounded iterates, uniform strong convexity, and uniform
  Lipschitz gradient bounds on the Bregman kernels.
- **Lemma 3**: pointwise and uniform subgradient relative-error bounds
  `dist(0, ∂Φ(x_{k+1})) ≤ L ‖x_{k+1} - x_k‖`.
- **Theorem 2 (repaired)**: subdifferential residual convergence `dist(0, ∂Φ(x_k)) → 0` under
  bounded iterates and uniform kernel bounds (using compactness and uniform continuity of `∇_y H` on
  closed balls without requiring extra Lipschitzness of `∇_y H`).
- **Proposition 5 (repaired)**: finite-length global convergence `∑ ‖x_{k+1} - x_k‖ < ∞` and
  convergence to a critical point `x_*` under the Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`).

## Main declarations

- `Papers.arxiv_1605_08290.bregmanAM_monotone_descent`: Theorem 1.
- `Papers.arxiv_1605_08290.bregmanAM_sufficient_decrease_pointwise`,
  `Papers.arxiv_1605_08290.bregmanAM_sufficient_decrease`,
  `Papers.arxiv_1605_08290.bregmanAM_sufficient_decrease_toReal`:
  pointwise and repaired uniform Lemma 1.
- `Papers.arxiv_1605_08290.bregmanAM_step_tendsto_zero`,
  `Papers.arxiv_1605_08290.bregmanAM_cluster_is_critical`:
  repaired Lemma 2.
- `Papers.arxiv_1605_08290.bregmanAM_relative_error_pointwise`,
  `Papers.arxiv_1605_08290.bregmanAM_relative_error_uniform`:
  Lemma 3.
- `Papers.arxiv_1605_08290.bregmanAM_subdiff_dist_tendsto_zero`: repaired Theorem 2.
- `Papers.arxiv_1605_08290.bregmanAM_kl_tendsto`: repaired Proposition 5.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Section 3.2):
  - Theorem 1 (lines 199–219): `bregmanAM_monotone_descent`.
  - Lemma 1 (lines 221–246): `bregmanAM_sufficient_decrease_pointwise`,
    `bregmanAM_sufficient_decrease`, `bregmanAM_sufficient_decrease_toReal`.
  - Lemma 2 (lines 249–277):
    `bregmanAM_step_tendsto_zero`, `bregmanAM_cluster_is_critical`.
  - Lemma 3 (lines 279–308):
    `bregmanAM_relative_error_pointwise`, `bregmanAM_relative_error_uniform`.
  - Theorem 2 (lines 309–314): `bregmanAM_subdiff_dist_tendsto_zero`.
  - Proposition 5 (lines 319–324): `bregmanAM_kl_tendsto`.

## Formalization notes

- Eq. (18), Eq. (23), Lemma 1, Lemma 2, Lemma 3, Theorem 2, and Proposition 5 require uniform-in-$k$
  kernel bounds (`inf_k min (ν₁ k) (ν₂ k) > 0` and `sup_k max (L₁_ker k) (L₂_ker k) < ∞`), a
  boundedness assumption on `{x_k}` in Theorem 2 and Proposition 5, and cross-block Lipschitzness of
  $\nabla_y H(y, \cdot)$ on bounded sets for uniform relative error in Lemma 3 and Proposition 5.
  See `README.md` (`## Formalization Notes`) and `ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Set Optimization
open scoped InnerProductSpace Topology

section Auxiliary

private lemma norm_sq_withLp_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (a : E₁) (b : E₂) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma step_ne_top_of_proper {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤) (k : ℕ) :
    f (y (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hf_dom
  obtain ⟨v₀, hv₀⟩ := hg_dom
  have hy_min := (hseq k).1 (Set.mem_univ u₀)
  have hz_min := (hseq k).2 (Set.mem_univ v₀)
  have hfy : f (y (k + 1)) ≠ ⊤ := by
    intro htop
    have hrhs : (H (u₀, z k) : EReal) + f u₀ +
        (bregmanDivergence (φ k) u₀ (y k) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hu₀) (EReal.coe_ne_top _)
    change (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
        (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤ _ at hy_min
    rw [htop, EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hy_min
    exact hrhs hy_min
  have hgz : g (z (k + 1)) ≠ ⊤ := by
    intro htop
    have hrhs : (H (y (k + 1), v₀) : EReal) + g v₀ +
        (bregmanDivergence (ψ k) v₀ (z k) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hv₀) (EReal.coe_ne_top _)
    change (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
        (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤ _ at hz_min
    rw [htop, EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hz_min
    exact hrhs hz_min
  exact ⟨hfy, hgz⟩

private lemma norm_fst_snd_le_withLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (a : E₁) (b : E₂) :
    ‖a‖ ≤ ‖WithLp.toLp 2 (a, b)‖ ∧ ‖b‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  have h1 : ‖a‖ ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [norm_sq_withLp_prod]; linarith [sq_nonneg ‖b‖]
  have h2 : ‖b‖ ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [norm_sq_withLp_prod]; linarith [sq_nonneg ‖a‖]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2⟩

private lemma single_block_step_subdiff_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} {grad_h : E} {r : E → EReal} {φ : E → ℝ} {u_next u_cur : E}
    (hr_bot : ∀ u, r u ≠ ⊥) (hr_top : r u_next ≠ ⊤)
    (hmin : IsMinOn (fun u ↦ (h u : EReal) + r u + (bregmanDivergence φ u u_cur : EReal))
      Set.univ u_next)
    (hh_at : HasFDerivAt h (innerSL ℝ grad_h) u_next)
    (hφ_diff : ∀ u, DifferentiableAt ℝ φ u) :
    innerSL ℝ (-grad_h + (gradient φ u_cur - gradient φ u_next)) ∈
      VariationalAnalysis.frechetSubdiff r u_next := by
  let q : E → ℝ := fun u ↦ h u + bregmanDivergence φ u u_cur
  have hq_obj : (fun u ↦ r u + (q u : EReal)) =
      fun u ↦ (h u : EReal) + r u + (bregmanDivergence φ u u_cur : EReal) := by
    ext u; rw [EReal.coe_add]; ac_rfl
  have hmin_q : IsMinOn (fun u ↦ r u + (q u : EReal)) Set.univ u_next := by
    simpa only [hq_obj] using hmin
  have h0_q : (0 : E →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun u ↦ r u + (q u : EReal)) u_next :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hr_bot _, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hr_top (EReal.coe_ne_top _))
      (hmin_q.isLocalMin Filter.univ_mem)
  have hB_deriv : HasFDerivAt (fun u ↦ bregmanDivergence φ u u_cur)
      (innerSL ℝ (gradient φ u_next - gradient φ u_cur)) u_next := by
    have hB_eq : (fun u ↦ bregmanDivergence φ u u_cur) =
        fun u ↦ φ u + (-(φ u_cur) - (fderiv ℝ φ u_cur) (u - u_cur)) := by
      ext u; rw [bregmanDivergence_def]; ring
    have hlin : HasFDerivAt (fun u ↦ -(φ u_cur) - (fderiv ℝ φ u_cur) (u - u_cur))
        (-fderiv ℝ φ u_cur) u_next := by
      have h1 : HasFDerivAt (fun u ↦ (fderiv ℝ φ u_cur) u +
          -(fderiv ℝ φ u_cur) u_cur) (fderiv ℝ φ u_cur) u_next :=
        (fderiv ℝ φ u_cur).hasFDerivAt.add_const _
      have h2 : (fun u ↦ -(φ u_cur) - (fderiv ℝ φ u_cur) (u - u_cur)) =
          fun u ↦ -((fderiv ℝ φ u_cur) u + -(fderiv ℝ φ u_cur) u_cur) + -(φ u_cur) := by
        ext u; rw [map_sub]; ring
      rw [h2]
      exact h1.neg.add_const _
    have hadd := ((hφ_diff u_next).hasFDerivAt).add hlin
    have hclm : fderiv ℝ φ u_next + (-fderiv ℝ φ u_cur) =
        innerSL ℝ (gradient φ u_next - gradient φ u_cur) := by
      ext v
      have hgrad1 := (hφ_diff u_next).hasGradientAt.hasFDerivAt.fderiv
      have hgrad2 := (hφ_diff u_cur).hasGradientAt.hasFDerivAt.fderiv
      rw [add_apply, neg_apply, hgrad1, hgrad2, innerSL_apply_apply, inner_sub_left,
        InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
      ring
    rw [hB_eq, ← hclm]
    exact hadd
  have hq_deriv : HasFDerivAt q
      (innerSL ℝ (grad_h + (gradient φ u_next - gradient φ u_cur))) u_next := by
    have hsum := hh_at.add hB_deriv
    have hclm : innerSL ℝ grad_h + innerSL ℝ (gradient φ u_next - gradient φ u_cur) =
        innerSL ℝ (grad_h + (gradient φ u_next - gradient φ u_cur)) := by
      ext v; simp
    rwa [hclm] at hsum
  have hsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq_deriv).1 h0_q
  have heq : (0 : E →L[ℝ] ℝ) - innerSL ℝ (grad_h + (gradient φ u_next - gradient φ u_cur)) =
      innerSL ℝ (-grad_h + (gradient φ u_cur - gradient φ u_next)) := by
    ext v
    simp only [zero_sub, neg_apply, innerSL_apply_apply, inner_neg_left, inner_add_left,
      inner_sub_left]
    ring
  rwa [heq] at hsub

private lemma bregman_step_subdiff_mem {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂}
    {f : E₁ → EReal} {g : E₂ → EReal} {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v) (k : ℕ) :
    innerSL ℝ (-g₁ (y (k + 1), z k) + (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))) ∈
        VariationalAnalysis.frechetSubdiff f (y (k + 1)) ∧
      innerSL ℝ (-g₂ (y (k + 1), z (k + 1)) + (gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1)))) ∈
        VariationalAnalysis.frechetSubdiff g (z (k + 1)) := by
  have ⟨hfy_top, hgz_top⟩ := step_ne_top_of_proper hseq hf_dom hg_dom k
  have hH₁_at : HasFDerivAt (fun x ↦ H (x, z k)) (innerSL ℝ (g₁ (y (k + 1), z k))) (y (k + 1)) := by
    have hcomp := (hH_grad (y (k + 1), z k)).comp (y (k + 1))
      ((hasFDerivAt_id (𝕜 := ℝ) (y (k + 1))).prodMk (hasFDerivAt_const (𝕜 := ℝ) (z k) (y (k + 1))))
    have heq : (((innerSL ℝ (g₁ (y (k + 1), z k))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z k))).comp (.snd ℝ E₁ E₂)).comp
        ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂))) =
        innerSL ℝ (g₁ (y (k + 1), z k)) := by ext v; simp
    rwa [heq] at hcomp
  have hH₂_at : HasFDerivAt (fun x ↦ H (y (k + 1), x))
      (innerSL ℝ (g₂ (y (k + 1), z (k + 1)))) (z (k + 1)) := by
    have hcomp := (hH_grad (y (k + 1), z (k + 1))).comp (z (k + 1))
      ((hasFDerivAt_const (𝕜 := ℝ) (y (k + 1)) (z (k + 1))).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (z (k + 1))))
    have heq : (((innerSL ℝ (g₁ (y (k + 1), z (k + 1)))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z (k + 1)))).comp (.snd ℝ E₁ E₂)).comp
        ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) =
        innerSL ℝ (g₂ (y (k + 1), z (k + 1))) := by ext v; simp
    rwa [heq] at hcomp
  exact ⟨single_block_step_subdiff_mem hf_bot hfy_top (hseq k).1 hH₁_at (hφ_diff k),
    single_block_step_subdiff_mem hg_bot hgz_top (hseq k).2 hH₂_at (hψ_diff k)⟩

end Auxiliary

/-! ### Global Monotone Descent and Sufficient Decrease (Theorem 1 & Lemma 1) -/

section DescentAndSufficientDecrease

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Every sequence generated by the two-block Bregman alternating minimization scheme satisfies
monotone objective decrease across each block update:
$\Phi(y^{k+1}, z^{k+1}) \le \Phi(y^{k+1}, z^k) \le \Phi(y^k, z^k)$. -/
theorem bregmanAM_monotone_descent {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hφ_conv : ∀ k, ConvexOn ℝ Set.univ (φ k)) (hψ_conv : ∀ k, ConvexOn ℝ Set.univ (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k) (z k)) (k : ℕ) :
    twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) ∧
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
  have hy_min := (hseq k).1 (Set.mem_univ (y k))
  have hz_min := (hseq k).2 (Set.mem_univ (z k))
  change (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
      (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
      (H (y k, z k) : EReal) + f (y k) + (bregmanDivergence (φ k) (y k) (y k) : EReal) at hy_min
  change (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
      (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) +
        (bregmanDivergence (ψ k) (z k) (z k) : EReal) at hz_min
  rw [bregmanDivergence_self, EReal.coe_zero, add_zero] at hy_min hz_min
  have hBφ_nn : (0 : EReal) ≤ (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) :=
    EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hφ_conv k) (Set.mem_univ _)
      (Set.mem_univ _) (hφ_diff k))
  have hBψ_nn : (0 : EReal) ≤ (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) :=
    EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hψ_conv k) (Set.mem_univ _)
      (Set.mem_univ _) (hψ_diff k))
  have hy_half : (H (y (k + 1), z k) : EReal) + f (y (k + 1)) ≤
      (H (y k, z k) : EReal) + f (y k) :=
    (le_add_of_nonneg_right hBφ_nn).trans hy_min
  have hz_half : (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) :=
    (le_add_of_nonneg_right hBψ_nn).trans hz_min
  refine ⟨?_, ?_⟩
  · simp only [twoBlockCompositeObj_apply]
    have hadd := add_le_add (le_refl (f (y (k + 1)))) hz_half
    have hlhs : f (y (k + 1)) + ((H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1))) =
        f (y (k + 1)) + (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) := by ac_rfl
    have hrhs : f (y (k + 1)) + ((H (y (k + 1), z k) : EReal) + g (z k)) =
        f (y (k + 1)) + (H (y (k + 1), z k) : EReal) + g (z k) := by ac_rfl
    rwa [hlhs, hrhs] at hadd
  · simp only [twoBlockCompositeObj_apply]
    have hadd := add_le_add hy_half (le_refl (g (z k)))
    have hlhs : ((H (y (k + 1), z k) : EReal) + f (y (k + 1))) + g (z k) =
        f (y (k + 1)) + (H (y (k + 1), z k) : EReal) + g (z k) := by ac_rfl
    have hrhs : ((H (y k, z k) : EReal) + f (y k)) + g (z k) =
        f (y k) + (H (y k, z k) : EReal) + g (z k) := by ac_rfl
    rwa [hlhs, hrhs] at hadd

private lemma bregmanAM_sufficient_decrease_step {H : E₁ × E₂ → ℝ}
    {f : E₁ → EReal} {g : E₂ → EReal} {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {ν₁ ν₂ : ℕ → ℝ} {μ : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z) (k : ℕ)
    (hφ_sc : StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : DifferentiableAt ℝ (ψ k) (z k))
    (hμ : μ ≤ min (ν₁ k) (ν₂ k)) :
    twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
      ((μ / 2 * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) :
        EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
  have hy_min := (hseq k).1 (Set.mem_univ (y k))
  have hz_min := (hseq k).2 (Set.mem_univ (z k))
  change (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
      (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
      (H (y k, z k) : EReal) + f (y k) + (bregmanDivergence (φ k) (y k) (y k) : EReal) at hy_min
  change (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
      (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) +
        (bregmanDivergence (ψ k) (z k) (z k) : EReal) at hz_min
  rw [bregmanDivergence_self, EReal.coe_zero, add_zero] at hy_min hz_min
  have hBφ := bregmanDivergence_ge_half_mul_norm_sq hφ_sc (Set.mem_univ (y (k + 1)))
    (Set.mem_univ (y k)) hφ_diff
  have hBψ := bregmanDivergence_ge_half_mul_norm_sq hψ_sc (Set.mem_univ (z (k + 1)))
    (Set.mem_univ (z k)) hψ_diff
  have hν₁ : μ ≤ ν₁ k := hμ.trans (min_le_left _ _)
  have hν₂ : μ ≤ ν₂ k := hμ.trans (min_le_right _ _)
  have hBφ' : ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) := by
    rw [EReal.coe_le_coe_iff, norm_sub_rev (y k) (y (k + 1))]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν₁ zero_le_two)
      (sq_nonneg _)).trans hBφ
  have hBψ' : ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) := by
    rw [EReal.coe_le_coe_iff, norm_sub_rev (z k) (z (k + 1))]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν₂ zero_le_two)
      (sq_nonneg _)).trans hBψ
  have hy_step : (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
      ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      (H (y k, z k) : EReal) + f (y k) :=
    (add_le_add (le_refl _) hBφ').trans hy_min
  have hz_step : (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
      ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) :=
    (add_le_add (le_refl _) hBψ').trans hz_min
  have hy_full : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) +
      ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
    simp only [twoBlockCompositeObj_apply]
    have hadd := add_le_add hy_step (le_refl (g (z k)))
    have hlhs : ((H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
        ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal)) + g (z k) =
        (f (y (k + 1)) + (H (y (k + 1), z k) : EReal) + g (z k)) +
          ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) := by ac_rfl
    have hrhs : ((H (y k, z k) : EReal) + f (y k)) + g (z k) =
        f (y k) + (H (y k, z k) : EReal) + g (z k) := by ac_rfl
    rwa [hlhs, hrhs] at hadd
  have hz_full : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
      ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) := by
    simp only [twoBlockCompositeObj_apply]
    have hadd := add_le_add (le_refl (f (y (k + 1)))) hz_step
    have hlhs : f (y (k + 1)) + ((H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
        ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal)) =
        (f (y (k + 1)) + (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1))) +
          ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) := by ac_rfl
    have hrhs : f (y (k + 1)) + ((H (y (k + 1), z k) : EReal) + g (z k)) =
        f (y (k + 1)) + (H (y (k + 1), z k) : EReal) + g (z k) := by ac_rfl
    rwa [hlhs, hrhs] at hadd
  have hnorm : ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 =
      ‖y k - y (k + 1)‖ ^ 2 + ‖z k - z (k + 1)‖ ^ 2 := by
    have hsub : WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1)) =
        WithLp.toLp 2 (y k - y (k + 1), z k - z (k + 1)) := rfl
    rw [hsub, norm_sq_withLp_prod]
  rw [hnorm, mul_add, EReal.coe_add, ← add_assoc]
  have h1 := add_le_add hz_full (le_refl ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal))
  have hlhs : (twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
      ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal)) +
      ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) =
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) +
        ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) := by ac_rfl
  rw [hlhs] at h1
  exact h1.trans hy_full

/-- Pointwise quadratic sufficient decrease at step `k`: if `0 < min (ν₁ k) (ν₂ k)` for strongly
convex differentiable kernels `φ k, ψ k`, there exists `ρ > 0` (namely `min (ν₁ k) (ν₂ k) / 2`)
such that $\Phi(x^{k+1}) + \rho \|x^k - x^{k+1}\|_2^2 \le \Phi(x^k)$. -/
theorem bregmanAM_sufficient_decrease_pointwise {H : E₁ × E₂ → ℝ}
    {f : E₁ → EReal} {g : E₂ → EReal} {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {ν₁ ν₂ : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z) (k : ℕ)
    (hφ_sc : StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : DifferentiableAt ℝ (ψ k) (z k))
    (hν_pos : 0 < min (ν₁ k) (ν₂ k)) :
    ∃ ρ > (0 : ℝ),
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) :
          EReal) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) :=
  ⟨min (ν₁ k) (ν₂ k) / 2, half_pos hν_pos,
    bregmanAM_sufficient_decrease_step hseq k hφ_sc hψ_sc hφ_diff hψ_diff le_rfl⟩

/-- Uniform quadratic sufficient decrease: under a uniform positive strong-convexity bound
`0 < ν_min ≤ min (ν₁ k) (ν₂ k)` on the Bregman kernels `{φ k, ψ k}`, there exists `ρ > 0`
(specifically `ρ = ν_min / 2`) such that for all `k : ℕ`,
$\Phi(x^{k+1}) + \rho \|x^k - x^{k+1}\|_2^2 \le \Phi(x^k)$. -/
theorem bregmanAM_sufficient_decrease {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hφ_sc : ∀ k, StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k) (z k))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k)) :
    ∃ ρ > (0 : ℝ), ∀ k,
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) : EReal) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) :=
  ⟨ν_min / 2, half_pos hν_pos, fun k ↦
    bregmanAM_sufficient_decrease_step hseq k (hφ_sc k) (hψ_sc k) (hφ_diff k) (hψ_diff k)
      (hν_bd k)⟩

/-- Difference form of `bregmanAM_sufficient_decrease` in `ℝ` along finite iterates:
$\Phi(x^k) - \Phi(x^{k+1}) \ge \rho \|x^k - x^{k+1}\|_2^2$. -/
theorem bregmanAM_sufficient_decrease_toReal {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hφ_sc : ∀ k, StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k) (z k))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k)) :
    ∃ ρ > (0 : ℝ), ∀ k ≥ 1,
      ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 ≤
        (twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k))).toReal -
          (twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1)))).toReal := by
  obtain ⟨ρ, hρ_pos, hdesc⟩ := bregmanAM_sufficient_decrease hseq hφ_sc hψ_sc hφ_diff hψ_diff
    hν_pos hν_bd
  refine ⟨ρ, hρ_pos, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := step_ne_top_of_proper hseq hf_dom hg_dom m
  have h2 := step_ne_top_of_proper hseq hf_dom hg_dom (m + 1)
  have ht1 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (m + 1), z (m + 1))) ≠ ⊤ :=
    (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 h1
  have ht2 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (m + 1 + 1), z (m + 1 + 1))) ≠ ⊤ :=
    (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 h2
  have hbot1 := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot
    (WithLp.toLp 2 (y (m + 1), z (m + 1)))
  have hbot2 := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot
    (WithLp.toLp 2 (y (m + 1 + 1), z (m + 1 + 1)))
  have hdk := hdesc (m + 1)
  rw [← EReal.coe_toReal ht2 hbot2, ← EReal.coe_toReal ht1 hbot1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hdk
  linarith

end DescentAndSufficientDecrease

/-! ### Step Vanishing, Cluster Criticality, Relative Error, and KL Convergence -/

section AsymptoticsAndKL

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private lemma bregmanAM_subseq_value_tendsto {H : E₁ × E₂ → ℝ}
    {f : E₁ → EReal} {g : E₂ → EReal} {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂} {L₁_ker L₂_ker : ℕ → ℝ} {L_max : ℝ}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_cont : Continuous H)
    (hφ_conv : ∀ k, ConvexOn ℝ Set.univ (φ k)) (hψ_conv : ∀ k, ConvexOn ℝ Set.univ (ψ k))
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hstep_zero : Tendsto (fun k ↦
      ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) atTop (𝓝 0))
    {y_star : E₁} {z_star : E₂} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 (y_star, z_star)))) :
    f y_star ≠ ⊤ ∧ g z_star ≠ ⊤ ∧
      Tendsto (fun j ↦ (f (y (σ j + 1))).toReal) atTop (𝓝 (f y_star).toReal) ∧
      Tendsto (fun j ↦ (g (z (σ j + 1))).toReal) atTop (𝓝 (g z_star).toReal) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hlim_prod : Tendsto (fun j ↦ (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (y_star, z_star)) := by
    simpa [e, Function.comp_def] using
      (e.continuous.tendsto (WithLp.toLp 2 (y_star, z_star))).comp hlim
  have hy_lim : Tendsto (fun j ↦ y (σ j + 1)) atTop (𝓝 y_star) :=
    (continuous_fst.tendsto (y_star, z_star)).comp hlim_prod
  have hz_lim : Tendsto (fun j ↦ z (σ j + 1)) atTop (𝓝 z_star) :=
    (continuous_snd.tendsto (y_star, z_star)).comp hlim_prod
  have hy_step0 : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).1) hstep_zero)
  have hz_step0 : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).2) hstep_zero)
  have hy_prev : Tendsto (fun j ↦ y (σ j)) atTop (𝓝 y_star) := by
    have hsub := hy_lim.sub (hy_step0.comp hσ.tendsto_atTop)
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hsub
  have hz_prev : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 z_star) := by
    have hsub := hz_lim.sub (hz_step0.comp hσ.tendsto_atTop)
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hsub
  have hBφ_upper : ∀ k u, bregmanDivergence (φ k) u (y k) ≤ L_max / 2 * ‖u - y k‖ ^ 2 := by
    intro k u
    have hfd : ∀ a b : E₁, ‖fderiv ℝ (φ k) a - fderiv ℝ (φ k) b‖ ≤ L₁_ker k * ‖a - b‖ := by
      intro a b
      rw [(hφ_diff k a).hasGradientAt.hasFDerivAt.fderiv,
        (hφ_diff k b).hasGradientAt.hasFDerivAt.fderiv]
      change ‖InnerProductSpace.toDual ℝ E₁ (gradient (φ k) a) -
        InnerProductSpace.toDual ℝ E₁ (gradient (φ k) b)‖ ≤ L₁_ker k * ‖a - b‖
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact hL_φ k a b
    have h1 := (abs_le.1 (abs_bregmanDivergence_le (fun a ↦ hφ_diff k a) hfd u (y k))).2
    have h2 : L₁_ker k / 2 * ‖u - y k‖ ^ 2 ≤ L_max / 2 * ‖u - y k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hL_bd k).1 zero_le_two) (sq_nonneg _)
    exact h1.trans h2
  have hBψ_upper : ∀ k v, bregmanDivergence (ψ k) v (z k) ≤ L_max / 2 * ‖v - z k‖ ^ 2 := by
    intro k v
    have hfd : ∀ a b : E₂, ‖fderiv ℝ (ψ k) a - fderiv ℝ (ψ k) b‖ ≤ L₂_ker k * ‖a - b‖ := by
      intro a b
      rw [(hψ_diff k a).hasGradientAt.hasFDerivAt.fderiv,
        (hψ_diff k b).hasGradientAt.hasFDerivAt.fderiv]
      change ‖InnerProductSpace.toDual ℝ E₂ (gradient (ψ k) a) -
        InnerProductSpace.toDual ℝ E₂ (gradient (ψ k) b)‖ ≤ L₂_ker k * ‖a - b‖
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact hL_ψ k a b
    have h1 := (abs_le.1 (abs_bregmanDivergence_le (fun a ↦ hψ_diff k a) hfd v (z k))).2
    have h2 : L₂_ker k / 2 * ‖v - z k‖ ^ 2 ≤ L_max / 2 * ‖v - z k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hL_bd k).2 zero_le_two) (sq_nonneg _)
    exact h1.trans h2
  have hBφ_star0 : Tendsto (fun j ↦ bregmanDivergence (φ (σ j)) y_star (y (σ j))) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ bregmanDivergence_nonneg_of_convexOn (hφ_conv _)
        (Set.mem_univ _) (Set.mem_univ _) (hφ_diff _ _)) (fun j ↦ hBφ_upper _ _) ?_
    have hnorm0 : Tendsto (fun j ↦ ‖y_star - y (σ j)‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ y_star - y (σ j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := y_star)).sub hy_prev
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 h0).pow 2)
    simpa using hnorm0.const_mul (L_max / 2)
  have hBψ_star0 : Tendsto (fun j ↦ bregmanDivergence (ψ (σ j)) z_star (z (σ j))) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ bregmanDivergence_nonneg_of_convexOn (hψ_conv _)
        (Set.mem_univ _) (Set.mem_univ _) (hψ_diff _ _)) (fun j ↦ hBψ_upper _ _) ?_
    have hnorm0 : Tendsto (fun j ↦ ‖z_star - z (σ j)‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ z_star - z (σ j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := z_star)).sub hz_prev
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 h0).pow 2)
    simpa using hnorm0.const_mul (L_max / 2)
  have hf_le_star : ∀ j, (H (y (σ j + 1), z (σ j)) : EReal) + f (y (σ j + 1)) ≤
      (H (y_star, z (σ j)) : EReal) + f y_star +
        (bregmanDivergence (φ (σ j)) y_star (y (σ j)) : EReal) := fun j ↦ by
    have hmin := (hseq (σ j)).1 (Set.mem_univ y_star)
    have hB_nn : (0 : EReal) ≤ (bregmanDivergence (φ (σ j)) (y (σ j + 1)) (y (σ j)) : EReal) :=
      EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hφ_conv _) (Set.mem_univ _)
        (Set.mem_univ _) (hφ_diff _ _))
    exact (le_add_of_nonneg_right hB_nn).trans hmin
  have hg_le_star : ∀ j, (H (y (σ j + 1), z (σ j + 1)) : EReal) + g (z (σ j + 1)) ≤
      (H (y (σ j + 1), z_star) : EReal) + g z_star +
        (bregmanDivergence (ψ (σ j)) z_star (z (σ j)) : EReal) := fun j ↦ by
    have hmin := (hseq (σ j)).2 (Set.mem_univ z_star)
    have hB_nn : (0 : EReal) ≤ (bregmanDivergence (ψ (σ j)) (z (σ j + 1)) (z (σ j)) : EReal) :=
      EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hψ_conv _) (Set.mem_univ _)
        (Set.mem_univ _) (hψ_diff _ _))
    exact (le_add_of_nonneg_right hB_nn).trans hmin
  have hH_f1 : Tendsto (fun j ↦ H (y (σ j + 1), z (σ j))) atTop (𝓝 (H (y_star, z_star))) :=
    (hH_cont.tendsto (y_star, z_star)).comp (hy_lim.prodMk_nhds hz_prev)
  have hH_f2 : Tendsto (fun j ↦ H (y_star, z (σ j))) atTop (𝓝 (H (y_star, z_star))) :=
    (hH_cont.tendsto (y_star, z_star)).comp (tendsto_const_nhds.prodMk_nhds hz_prev)
  have hH_g1 : Tendsto (fun j ↦ H (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (H (y_star, z_star))) :=
    (hH_cont.tendsto (y_star, z_star)).comp (hy_lim.prodMk_nhds hz_lim)
  have hH_g2 : Tendsto (fun j ↦ H (y (σ j + 1), z_star)) atTop (𝓝 (H (y_star, z_star))) :=
    (hH_cont.tendsto (y_star, z_star)).comp (hy_lim.prodMk_nhds tendsto_const_nhds)
  have hstep_finite : ∀ k, f (y (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊤ :=
    step_ne_top_of_proper hseq hf_dom hg_dom
  have hfy_top : f y_star ≠ ⊤ := by
    intro htop
    have hlim_seq : Tendsto (fun j ↦ (f (y (σ j + 1))).toReal) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      have hlt : (B : EReal) < f y_star := by rw [htop]; exact EReal.coe_lt_top B
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hy_lim.eventually (hf_lsc y_star _ hlt))
      refine ⟨J, fun j hj ↦ ?_⟩
      have hn : (B : EReal) < f (y (σ j + 1)) := hJ j hj
      rw [← EReal.coe_toReal (hstep_finite (σ j)).1 (hf_bot _), EReal.coe_lt_coe_iff] at hn
      exact hn.le
    have htop_rhs : ∃ M : ℝ, ∀ᶠ j in atTop,
        (f (y (σ j + 1))).toReal ≤ M := by
      have hdesc_mono : Antitone (fun k ↦ twoBlockCompositeObj f H g
          (WithLp.toLp 2 (y (k + 1), z (k + 1)))) :=
        antitone_nat_of_succ_le fun k ↦
          (bregmanAM_monotone_descent hseq hφ_conv hψ_conv
            (fun m ↦ hφ_diff m (y m)) (fun m ↦ hψ_diff m (z m)) (k + 1)).1.trans
            (bregmanAM_monotone_descent hseq hφ_conv hψ_conv
              (fun m ↦ hφ_diff m (y m)) (fun m ↦ hψ_diff m (z m)) (k + 1)).2
      have hbound_obj : ∀ j, (twoBlockCompositeObj f H g
          (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal ≤
          (twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1))).toReal := fun j ↦ by
        have hle := hdesc_mono (Nat.zero_le (σ j))
        change twoBlockCompositeObj f H g (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) ≤
          twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1)) at hle
        have ht_1 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1)) ≠ ⊤ :=
          (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite 0)
        have ht_j : twoBlockCompositeObj f H g
            (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) ≠ ⊤ :=
          (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite _)
        have hb_1 := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot (WithLp.toLp 2 (y 1, z 1))
        have hb_j := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot
          (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))
        rw [← EReal.coe_toReal ht_j hb_j, ← EReal.coe_toReal ht_1 hb_1,
          EReal.coe_le_coe_iff] at hle
        exact hle
      have hg_lb : ∃ mg : ℝ, ∀ᶠ j in atTop, mg < (g (z (σ j + 1))).toReal := by
        obtain ⟨mg, hmg⟩ : ∃ mg : ℝ, (mg : EReal) < g z_star := by
          rcases eq_or_ne (g z_star) ⊤ with hgt | hgt
          · exact ⟨0, by rw [hgt]; exact EReal.coe_lt_top 0⟩
          · exact ⟨(g z_star).toReal - 1, by
              conv_rhs => rw [← EReal.coe_toReal hgt (hg_bot z_star)]
              exact EReal.coe_lt_coe_iff.2 (by linarith)⟩
        refine ⟨mg, (hz_lim.eventually (hg_lsc z_star _ hmg)).mono fun j hj ↦ ?_⟩
        exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hstep_finite _).2 (hg_bot _)])
      obtain ⟨mg, hmg⟩ := hg_lb
      have hH_lb : ∀ᶠ j in atTop, H (y_star, z_star) - 1 < H (y (σ j + 1), z (σ j + 1)) :=
        hH_g1.eventually (Ioi_mem_nhds (by linarith))
      refine ⟨(twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1))).toReal -
          (H (y_star, z_star) - 1) - mg, ?_⟩
      filter_upwards [hmg, hH_lb] with j hgj hHj
      have hobj_eq : (twoBlockCompositeObj f H g
          (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal =
          (f (y (σ j + 1))).toReal + H (y (σ j + 1), z (σ j + 1)) +
            (g (z (σ j + 1))).toReal := by
        conv_lhs =>
          rw [twoBlockCompositeObj_apply, ← EReal.coe_toReal (hstep_finite _).1 (hf_bot _),
            ← EReal.coe_toReal (hstep_finite _).2 (hg_bot _),
            ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
      linarith [hbound_obj j]
    obtain ⟨M, hM⟩ := htop_rhs
    obtain ⟨j, hj1, hj2⟩ := (hM.and (hlim_seq.eventually (eventually_gt_atTop M))).exists
    linarith
  have hgz_top : g z_star ≠ ⊤ := by
    intro htop
    have hlim_seq : Tendsto (fun j ↦ (g (z (σ j + 1))).toReal) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      have hlt : (B : EReal) < g z_star := by rw [htop]; exact EReal.coe_lt_top B
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hz_lim.eventually (hg_lsc z_star _ hlt))
      refine ⟨J, fun j hj ↦ ?_⟩
      have hn : (B : EReal) < g (z (σ j + 1)) := hJ j hj
      rw [← EReal.coe_toReal (hstep_finite (σ j)).2 (hg_bot _), EReal.coe_lt_coe_iff] at hn
      exact hn.le
    have htop_rhs : ∃ M : ℝ, ∀ᶠ j in atTop, (g (z (σ j + 1))).toReal ≤ M := by
      have hdesc_mono : Antitone (fun k ↦ twoBlockCompositeObj f H g
          (WithLp.toLp 2 (y (k + 1), z (k + 1)))) :=
        antitone_nat_of_succ_le fun k ↦
          (bregmanAM_monotone_descent hseq hφ_conv hψ_conv
            (fun m ↦ hφ_diff m (y m)) (fun m ↦ hψ_diff m (z m)) (k + 1)).1.trans
            (bregmanAM_monotone_descent hseq hφ_conv hψ_conv
              (fun m ↦ hφ_diff m (y m)) (fun m ↦ hψ_diff m (z m)) (k + 1)).2
      have hbound_obj : ∀ j, (twoBlockCompositeObj f H g
          (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal ≤
          (twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1))).toReal := fun j ↦ by
        have hle := hdesc_mono (Nat.zero_le (σ j))
        change twoBlockCompositeObj f H g (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) ≤
          twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1)) at hle
        have ht_1 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1)) ≠ ⊤ :=
          (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite 0)
        have ht_j : twoBlockCompositeObj f H g
            (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) ≠ ⊤ :=
          (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite _)
        have hb_1 := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot (WithLp.toLp 2 (y 1, z 1))
        have hb_j := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot
          (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))
        rw [← EReal.coe_toReal ht_j hb_j, ← EReal.coe_toReal ht_1 hb_1,
          EReal.coe_le_coe_iff] at hle
        exact hle
      obtain ⟨mf, hmf⟩ : ∃ mf : ℝ, ∀ᶠ j in atTop, mf < (f (y (σ j + 1))).toReal := by
        refine ⟨(f y_star).toReal - 1, ?_⟩
        have hlt : (((f y_star).toReal - 1 : ℝ) : EReal) < f y_star := by
          conv_rhs => rw [← EReal.coe_toReal hfy_top (hf_bot y_star)]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        filter_upwards [hy_lim.eventually (hf_lsc y_star _ hlt)] with j hj
        exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hstep_finite _).1 (hf_bot _)])
      have hH_lb : ∀ᶠ j in atTop, H (y_star, z_star) - 1 < H (y (σ j + 1), z (σ j + 1)) :=
        hH_g1.eventually (Ioi_mem_nhds (by linarith))
      refine ⟨(twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1))).toReal -
          (H (y_star, z_star) - 1) - mf, ?_⟩
      filter_upwards [hmf, hH_lb] with j hfj hHj
      have hobj_eq : (twoBlockCompositeObj f H g
          (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal =
          (f (y (σ j + 1))).toReal + H (y (σ j + 1), z (σ j + 1)) +
            (g (z (σ j + 1))).toReal := by
        conv_lhs =>
          rw [twoBlockCompositeObj_apply, ← EReal.coe_toReal (hstep_finite _).1 (hf_bot _),
            ← EReal.coe_toReal (hstep_finite _).2 (hg_bot _),
            ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
      linarith [hbound_obj j]
    obtain ⟨M, hM⟩ := htop_rhs
    obtain ⟨j, hj1, hj2⟩ := (hM.and (hlim_seq.eventually (eventually_gt_atTop M))).exists
    linarith
  have hfy_lim : Tendsto (fun j ↦ (f (y (σ j + 1))).toReal) atTop (𝓝 (f y_star).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlsc_ev : ∀ᶠ j in atTop, (f y_star).toReal - ε < (f (y (σ j + 1))).toReal := by
      have hlt : (((f y_star).toReal - ε : ℝ) : EReal) < f y_star := by
        conv_rhs => rw [← EReal.coe_toReal hfy_top (hf_bot y_star)]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hy_lim.eventually (hf_lsc y_star _ hlt)] with j hj
      exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hstep_finite _).1 (hf_bot _)])
    have hH1_ev : ∀ᶠ j in atTop,
        |H (y (σ j + 1), z (σ j)) - H (y_star, z_star)| < ε / 3 :=
      eventually_atTop.2 ((Metric.tendsto_atTop.1 hH_f1) (ε / 3) (by positivity))
    have hH2_ev : ∀ᶠ j in atTop,
        |H (y_star, z (σ j)) - H (y_star, z_star)| < ε / 3 :=
      eventually_atTop.2 ((Metric.tendsto_atTop.1 hH_f2) (ε / 3) (by positivity))
    have hB_ev : ∀ᶠ j in atTop,
        bregmanDivergence (φ (σ j)) y_star (y (σ j)) < ε / 3 :=
      hBφ_star0.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlsc_ev.and (hH1_ev.and (hH2_ev.and hB_ev)))
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨hlow, h1, h2, hB⟩ := hJ j hj
    have hle_j := hf_le_star j
    rw [← EReal.coe_toReal (hstep_finite _).1 (hf_bot _),
      ← EReal.coe_toReal hfy_top (hf_bot y_star),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_j
    rw [abs_lt] at h1 h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hgz_lim : Tendsto (fun j ↦ (g (z (σ j + 1))).toReal) atTop (𝓝 (g z_star).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlsc_ev : ∀ᶠ j in atTop, (g z_star).toReal - ε < (g (z (σ j + 1))).toReal := by
      have hlt : (((g z_star).toReal - ε : ℝ) : EReal) < g z_star := by
        conv_rhs => rw [← EReal.coe_toReal hgz_top (hg_bot z_star)]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hz_lim.eventually (hg_lsc z_star _ hlt)] with j hj
      exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hstep_finite _).2 (hg_bot _)])
    have hH1_ev : ∀ᶠ j in atTop,
        |H (y (σ j + 1), z (σ j + 1)) - H (y_star, z_star)| < ε / 3 :=
      eventually_atTop.2 ((Metric.tendsto_atTop.1 hH_g1) (ε / 3) (by positivity))
    have hH2_ev : ∀ᶠ j in atTop,
        |H (y (σ j + 1), z_star) - H (y_star, z_star)| < ε / 3 :=
      eventually_atTop.2 ((Metric.tendsto_atTop.1 hH_g2) (ε / 3) (by positivity))
    have hB_ev : ∀ᶠ j in atTop,
        bregmanDivergence (ψ (σ j)) z_star (z (σ j)) < ε / 3 :=
      hBψ_star0.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlsc_ev.and (hH1_ev.and (hH2_ev.and hB_ev)))
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨hlow, h1, h2, hB⟩ := hJ j hj
    have hle_j := hg_le_star j
    rw [← EReal.coe_toReal (hstep_finite _).2 (hg_bot _),
      ← EReal.coe_toReal hgz_top (hg_bot z_star),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_j
    rw [abs_lt] at h1 h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨hfy_top, hgz_top, hfy_lim, hgz_lim⟩

/-- Vanishing step differences: if `{x_k = (y_k, z_k)}` is bounded and the uniform strong-convexity
bound `0 < ν_min ≤ min (ν₁ k) (ν₂ k)` holds along with properness and lower semicontinuity of
`f, g` and continuity of `H`, then $\lim_k \|x^{k+1} - x^k\|_2 = 0$. -/
theorem bregmanAM_step_tendsto_zero {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_cont : Continuous H)
    (hφ_sc : ∀ k, StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k) (z k))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖)
      atTop (𝓝 0) := by
  let x : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (y k, z k)
  let Φ := twoBlockCompositeObj f H g
  obtain ⟨ρ, hρ_pos, hdesc⟩ := bregmanAM_sufficient_decrease_toReal hseq hf_bot hg_bot
    hf_dom hg_dom hφ_sc hψ_sc hφ_diff hψ_diff hν_pos hν_bd
  have hΦ_lsc : LowerSemicontinuous Φ := by
    have hH_lsc : LowerSemicontinuous (fun p : WithLp 2 (E₁ × E₂) ↦ (H (p.fst, p.snd) : EReal)) :=
      (continuous_coe_real_ereal.comp (hH_cont.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous))).lowerSemicontinuous
    have hf_lsc' : LowerSemicontinuous (fun p : WithLp 2 (E₁ × E₂) ↦ f p.fst) :=
      hf_lsc.comp (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous)
    have hg_lsc' : LowerSemicontinuous (fun p : WithLp 2 (E₁ × E₂) ↦ g p.snd) :=
      hg_lsc.comp (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous)
    have h1 : LowerSemicontinuous
        (fun p : WithLp 2 (E₁ × E₂) ↦ f p.fst + (H (p.fst, p.snd) : EReal)) :=
      hf_lsc'.add' hH_lsc fun _ ↦
        EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hf_bot _))
    exact h1.add' hg_lsc' fun _ ↦ EReal.continuousAt_add (.inr (hg_bot _))
      (.inl (EReal.add_ne_bot_iff.2 ⟨hf_bot _, EReal.coe_ne_bot _⟩))
  let K : Set (WithLp 2 (E₁ × E₂)) := closure (Set.range x)
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hK_ne : K.Nonempty := ⟨x 0, subset_closure (Set.mem_range_self 0)⟩
  obtain ⟨x_lb, _, hx_lb_min⟩ := (hΦ_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_comp
  have he_bdd : ∃ m : ℝ, ∀ k ≥ 1, m ≤ (Φ (x k)).toReal := by
    have hΦ_x1_top : Φ (x 1) ≠ ⊤ :=
      (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2
        (step_ne_top_of_proper hseq hf_dom hg_dom 0)
    rcases eq_or_ne (Φ x_lb) ⊤ with htop | htop
    · exact False.elim (hΦ_x1_top (top_le_iff.1
        (htop ▸ hx_lb_min (subset_closure (Set.mem_range_self 1)))))
    · have hbot_lb := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot x_lb
      refine ⟨(Φ x_lb).toReal, fun k hk ↦ ?_⟩
      have hle := hx_lb_min (subset_closure (Set.mem_range_self k))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      change Φ x_lb ≤ Φ (x (m + 1)) at hle
      have hkt : Φ (x (m + 1)) ≠ ⊤ :=
        (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2
          (step_ne_top_of_proper hseq hf_dom hg_dom m)
      rw [← EReal.coe_toReal htop hbot_lb,
        ← EReal.coe_toReal hkt (twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot _),
        EReal.coe_le_coe_iff] at hle
      exact hle
  obtain ⟨m_lb, hm_lb⟩ := he_bdd
  let e : ℕ → ℝ := fun k ↦ (Φ (x (k + 1))).toReal
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    have hk := hdesc (k + 1) (Nat.le_add_left 1 k)
    linarith [mul_nonneg hρ_pos.le (sq_nonneg ‖x (k + 1) - x (k + 1 + 1)‖)]
  have he_bdd_below : BddBelow (Set.range e) := ⟨m_lb, by
    rintro _ ⟨k, rfl⟩; exact hm_lb (k + 1) (Nat.le_add_left 1 k)⟩
  have hL_lim := tendsto_atTop_ciInf he_anti he_bdd_below
  have hdiff_lim : Tendsto (fun k ↦ e k - e (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hL_lim.sub (hL_lim.comp (tendsto_add_atTop_nat 1))
  have hsq_lim : Tendsto (fun k ↦ ‖x (k + 1 + 1) - x (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_div] using hdiff_lim.div_const ρ)
    rw [le_div_iff₀ hρ_pos, norm_sub_rev (x (k + 1 + 1)) (x (k + 1)), mul_comm]
    exact hdesc (k + 1) (Nat.le_add_left 1 k)
  have hnorm_shift : Tendsto (fun k ↦ ‖x (k + 1 + 1) - x (k + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_add_atTop_iff_nat 1).1 hnorm_shift

private lemma continuous_partial_grad_of_hasFDerivAt {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂}
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p) :
    Continuous g₁ ∧ Continuous g₂ := by
  refine ⟨?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    have hcont_fd : ContinuousAt (fderiv ℝ H) p := (hH_c1 p).continuousAt_fderiv one_ne_zero
    have hfd_eq : ∀ q, g₁ q = (InnerProductSpace.toDual ℝ E₁).symm
        ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) := fun q ↦ by
      rw [(hH_grad q).fderiv]
      have hclm : ((innerSL ℝ (g₁ q)).comp (.fst ℝ E₁ E₂) +
          (innerSL ℝ (g₂ q)).comp (.snd ℝ E₁ E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) =
          InnerProductSpace.toDual ℝ E₁ (g₁ q) := by
        ext v
        change ⟪g₁ q, v⟫_ℝ + ⟪g₂ q, (0 : E₂)⟫_ℝ = ⟪g₁ q, v⟫_ℝ
        simp
      rw [hclm, LinearIsometryEquiv.symm_apply_apply]
    rw [funext hfd_eq]
    have hc_comp : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
        (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous
    exact ((InnerProductSpace.toDual ℝ E₁).symm.continuous.continuousAt).comp
      ((hc_comp.continuousAt).comp hcont_fd)
  · rw [continuous_iff_continuousAt]
    intro p
    have hcont_fd : ContinuousAt (fderiv ℝ H) p := (hH_c1 p).continuousAt_fderiv one_ne_zero
    have hfd_eq : ∀ q, g₂ q = (InnerProductSpace.toDual ℝ E₂).symm
        ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := fun q ↦ by
      rw [(hH_grad q).fderiv]
      have hclm : ((innerSL ℝ (g₁ q)).comp (.fst ℝ E₁ E₂) +
          (innerSL ℝ (g₂ q)).comp (.snd ℝ E₁ E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) =
          InnerProductSpace.toDual ℝ E₂ (g₂ q) := by
        ext v
        change ⟪g₁ q, (0 : E₁)⟫_ℝ + ⟪g₂ q, v⟫_ℝ = ⟪g₂ q, v⟫_ℝ
        simp
      rw [hclm, LinearIsometryEquiv.symm_apply_apply]
    rw [funext hfd_eq]
    have hc_comp : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
        (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous
    exact ((InnerProductSpace.toDual ℝ E₂).symm.continuous.continuousAt).comp
      ((hc_comp.continuousAt).comp hcont_fd)

/-- Cluster-point criticality: under boundedness, uniform strong convexity, and uniform gradient
Lipschitz bounds `L_max` on `{φ k, ψ k}`, every cluster point of `{x_k}` is a limiting critical
point of $\Phi$. -/
theorem bregmanAM_cluster_is_critical {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ L₁_ker L₂_ker : ℕ → ℝ} {ν_min L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_sc : ∀ k, StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k)))
    {x_star : WithLp 2 (E₁ × E₂)}
    (hx_star : x_star ∈ TauCeti.omegaLimitSet (fun k ↦ WithLp.toLp 2 (y k, z k))) :
    (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) x_star := by
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun p ↦ (hH_c1 p).continuousAt
  have hstep_zero := bregmanAM_step_tendsto_zero hseq hf_bot hg_bot hf_dom hg_dom hf_lsc hg_lsc
    hH_cont hφ_sc hψ_sc (fun k ↦ hφ_diff k (y k)) (fun k ↦ hψ_diff k (z k)) hν_pos hν_bd hbdd
  obtain ⟨σ, hσ, hσ_lim⟩ := TauCeti.mem_omegaLimitSet_iff_exists_subseq.1 hx_star
  let y_star := x_star.fst
  let z_star := x_star.snd
  have hx_eq : x_star = WithLp.toLp 2 (y_star, z_star) := rfl
  have hlim_succ : Tendsto (fun j ↦ WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 (y_star, z_star))) := by
    have hstep_sub : Tendsto (fun j ↦
        WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)) - WithLp.toLp 2 (y (σ j), z (σ j)))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hstep_zero.comp hσ.tendsto_atTop)
    rw [← hx_eq]
    simpa [Function.comp_apply] using hσ_lim.add hstep_sub
  have ⟨hfy_top, hgz_top, hval_f, hval_g⟩ := bregmanAM_subseq_value_tendsto hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hH_cont
    (fun k ↦ strongConvexOn_zero.mp ((hφ_sc k).mono
      (hν_pos.le.trans ((hν_bd k).trans (min_le_left _ _)))))
    (fun k ↦ strongConvexOn_zero.mp ((hψ_sc k).mono
      (hν_pos.le.trans ((hν_bd k).trans (min_le_right _ _)))))
    hφ_diff hψ_diff hL_φ hL_ψ hL_bd hstep_zero hσ hlim_succ
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hlim_prod : Tendsto (fun j ↦ (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (y_star, z_star)) := by
    simpa [e, Function.comp_def] using
      (e.continuous.tendsto (WithLp.toLp 2 (y_star, z_star))).comp hlim_succ
  have hy_lim : Tendsto (fun j ↦ y (σ j + 1)) atTop (𝓝 y_star) :=
    (continuous_fst.tendsto (y_star, z_star)).comp hlim_prod
  have hz_lim : Tendsto (fun j ↦ z (σ j + 1)) atTop (𝓝 z_star) :=
    (continuous_snd.tendsto (y_star, z_star)).comp hlim_prod
  have hy_step0 : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).1) hstep_zero)
  have hz_step0 : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).2) hstep_zero)
  have hz_prev : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 z_star) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hz_lim.sub (hz_step0.comp hσ.tendsto_atTop)
  obtain ⟨hg₁_cont, hg₂_cont⟩ := continuous_partial_grad_of_hasFDerivAt hH_c1 hH_grad
  have hsub_mem := fun j ↦ bregman_step_subdiff_mem hseq hf_bot hg_bot hf_dom hg_dom hH_grad
    hφ_diff hψ_diff (σ j)
  have hgradφ_zero : Tendsto (fun j ↦
      gradient (φ (σ j)) (y (σ j)) - gradient (φ (σ j)) (y (σ j + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hL_φ (σ j) (y (σ j)) (y (σ j + 1))).trans
        (mul_le_mul_of_nonneg_right (hL_bd (σ j)).1 (norm_nonneg _))) ?_
    have hny0 : Tendsto (fun j ↦ ‖y (σ j) - y (σ j + 1)‖) atTop (𝓝 0) := by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 (hy_step0.comp hσ.tendsto_atTop))
      simpa only [Function.comp_apply, norm_sub_rev] using this
    simpa using hny0.const_mul L_max
  have hgradψ_zero : Tendsto (fun j ↦
      gradient (ψ (σ j)) (z (σ j)) - gradient (ψ (σ j)) (z (σ j + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hL_ψ (σ j) (z (σ j)) (z (σ j + 1))).trans
        (mul_le_mul_of_nonneg_right (hL_bd (σ j)).2 (norm_nonneg _))) ?_
    have hnz0 : Tendsto (fun j ↦ ‖z (σ j) - z (σ j + 1)‖) atTop (𝓝 0) := by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 (hz_step0.comp hσ.tendsto_atTop))
      simpa only [Function.comp_apply, norm_sub_rev] using this
    simpa only [zero_mul, mul_zero] using hnz0.const_mul L_max
  have hv₁_lim : Tendsto (fun j ↦
      -g₁ (y (σ j + 1), z (σ j)) +
        (gradient (φ (σ j)) (y (σ j)) - gradient (φ (σ j)) (y (σ j + 1))))
      atTop (𝓝 (-g₁ (y_star, z_star))) := by
    have h1 := ((hg₁_cont.tendsto (y_star, z_star)).comp (hy_lim.prodMk_nhds hz_prev)).neg
    simpa only [Function.comp_apply, add_zero] using h1.add hgradφ_zero
  have hv₂_lim : Tendsto (fun j ↦
      -g₂ (y (σ j + 1), z (σ j + 1)) +
        (gradient (ψ (σ j)) (z (σ j)) - gradient (ψ (σ j)) (z (σ j + 1))))
      atTop (𝓝 (-g₂ (y_star, z_star))) := by
    have h1 := ((hg₂_cont.tendsto (y_star, z_star)).comp (hy_lim.prodMk_nhds hz_lim)).neg
    simpa only [Function.comp_apply, add_zero] using h1.add hgradψ_zero
  have hf_crit : innerSL ℝ (-g₁ (y_star, z_star)) ∈ VariationalAnalysis.limitingSubdiff f y_star :=
    limitingSubdiff_closed_of_tendsto_val (hf_bot y_star) hfy_top
      (fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ (hsub_mem j).1)
      hy_lim hval_f hv₁_lim
  have hg_crit : innerSL ℝ (-g₂ (y_star, z_star)) ∈ VariationalAnalysis.limitingSubdiff g z_star :=
    limitingSubdiff_closed_of_tendsto_val (hg_bot z_star) hgz_top
      (fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ (hsub_mem j).2)
      hz_lim hval_g hv₂_lim
  rw [hx_eq]
  exact (zero_mem_limitingSubdiff_twoBlock_iff hf_bot hg_bot hf_lsc hg_lsc
    (hH_c1 (y_star, z_star)) (hH_grad (y_star, z_star))).2 ⟨hf_crit, hg_crit⟩

private lemma twoBlock_step_rel_subdiff_mem_and_norm {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v) (k : ℕ) :
    ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
          (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))‖ +
        ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ := by
  have hsub := bregman_step_subdiff_mem hseq hf_bot hg_bot hf_dom hg_dom hH_grad hφ_diff hψ_diff k
  let v₁ : E₁ := g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
    (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))
  let v₂ : E₂ := gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))
  let w : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ :=
    ((innerSL ℝ v₁).comp (.fst ℝ E₁ E₂) + (innerSL ℝ v₂).comp (.snd ℝ E₁ E₂)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)
  have hw_mem : w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))) := by
    rw [mem_limitingSubdiff_twoBlock_iff hf_bot hg_bot hf_lsc hg_lsc
      (hH_c1 (y (k + 1), z (k + 1))) (hH_grad (y (k + 1), z (k + 1)))]
    refine ⟨?_, ?_⟩
    · have hv₁_eq : v₁ - g₁ (y (k + 1), z (k + 1)) =
          -g₁ (y (k + 1), z k) + (gradient (φ k) (y k) - gradient (φ k) (y (k + 1))) := by
        dsimp [v₁]; abel
      rw [hv₁_eq]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hsub.1
    · have hv₂_eq : v₂ - g₂ (y (k + 1), z (k + 1)) =
          -g₂ (y (k + 1), z (k + 1)) + (gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))) := by
        dsimp [v₂]; abel
      rw [hv₂_eq]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hsub.2
  refine ⟨w, hw_mem, ContinuousLinearMap.opNorm_le_bound w
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun q ↦ ?_⟩
  have hq_val : w q = ⟪v₁, q.fst⟫_ℝ + ⟪v₂, q.snd⟫_ℝ := rfl
  rw [hq_val, Real.norm_eq_abs]
  have hfst : ‖q.fst‖ ≤ ‖q‖ := by
    have hsq : ‖q.fst‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      have hq' : q = WithLp.toLp 2 (q.fst, q.snd) := rfl
      conv_rhs => rw [hq', norm_sq_withLp_prod]
      linarith [sq_nonneg ‖q.snd‖]
    nlinarith [norm_nonneg q.fst, norm_nonneg q]
  have hsnd : ‖q.snd‖ ≤ ‖q‖ := by
    have hsq : ‖q.snd‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      have hq' : q = WithLp.toLp 2 (q.fst, q.snd) := rfl
      conv_rhs => rw [hq', norm_sq_withLp_prod]
      linarith [sq_nonneg ‖q.fst‖]
    nlinarith [norm_nonneg q.snd, norm_nonneg q]
  calc |⟪v₁, q.fst⟫_ℝ + ⟪v₂, q.snd⟫_ℝ|
      ≤ |⟪v₁, q.fst⟫_ℝ| + |⟪v₂, q.snd⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖v₁‖ * ‖q.fst‖ + ‖v₂‖ * ‖q.snd‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖v₁‖ * ‖q‖ + ‖v₂‖ * ‖q‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))
    _ = (‖v₁‖ + ‖v₂‖) * ‖q‖ := by ring

/-- Pointwise subgradient relative error: for every `k : ℕ`, there exists `L > 0` and a limiting
subgradient `w ∈ ∂Φ(x^{k+1})` with `‖w‖ ≤ L ‖x^{k+1} - x^k‖`. -/
theorem bregmanAM_relative_error_pointwise {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {L₁_ker L₂_ker : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (k : ℕ) :
    ∃ L > (0 : ℝ), ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ := by
  obtain ⟨w, hw_mem, hw_norm⟩ := twoBlock_step_rel_subdiff_mem_and_norm hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hH_c1 hH_grad hφ_diff hψ_diff k
  let v₁ : E₁ := g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
    (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))
  let v₂ : E₂ := gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))
  let d := WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)
  by_cases hdz : ‖z (k + 1) - z k‖ = 0
  · have hzeq : z (k + 1) = z k := sub_eq_zero.1 (norm_eq_zero.1 hdz)
    have hv₂_zero : ‖v₂‖ = 0 := by simp [v₂, hzeq]
    have hv₁_le : ‖v₁‖ ≤ max (L₁_ker k) 0 * ‖d‖ := by
      have hdy : ‖y k - y (k + 1)‖ ≤ ‖d‖ := by
        have hsq : ‖y k - y (k + 1)‖ ^ 2 ≤ ‖d‖ ^ 2 := by
          have hd_eq : d = WithLp.toLp 2 (y (k + 1) - y k, z (k + 1) - z k) := rfl
          rw [hd_eq, norm_sq_withLp_prod, norm_sub_rev (y k) (y (k + 1))]
          linarith [sq_nonneg ‖z (k + 1) - z k‖]
        nlinarith [norm_nonneg (y k - y (k + 1)), norm_nonneg d]
      calc ‖v₁‖ = ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖ := by simp [v₁, hzeq]
        _ ≤ L₁_ker k * ‖y k - y (k + 1)‖ := hL_φ k (y k) (y (k + 1))
        _ ≤ max (L₁_ker k) 0 * ‖d‖ :=
            mul_le_mul (le_max_left _ _) hdy (norm_nonneg _) (le_max_right _ _)
    refine ⟨max (L₁_ker k) 0 + 1, by positivity, w, hw_mem, ?_⟩
    calc ‖w‖ ≤ ‖v₁‖ + ‖v₂‖ := hw_norm
      _ = ‖v₁‖ := by rw [hv₂_zero, add_zero]
      _ ≤ max (L₁_ker k) 0 * ‖d‖ := hv₁_le
      _ ≤ (max (L₁_ker k) 0 + 1) * ‖d‖ := by nlinarith [norm_nonneg d]
  · have hdz_pos : 0 < ‖z (k + 1) - z k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdz)
    let Ly_k : ℝ := ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ / ‖z (k + 1) - z k‖
    have hLy_eq : ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ =
        Ly_k * ‖z (k + 1) - z k‖ := (div_mul_cancel₀ _ hdz_pos.ne').symm
    have hdy_le : ‖y k - y (k + 1)‖ ≤ ‖d‖ := by
      have hsq : ‖y k - y (k + 1)‖ ^ 2 ≤ ‖d‖ ^ 2 := by
        have hd_eq : d = WithLp.toLp 2 (y (k + 1) - y k, z (k + 1) - z k) := rfl
        rw [hd_eq, norm_sq_withLp_prod, norm_sub_rev (y k) (y (k + 1))]
        linarith [sq_nonneg ‖z (k + 1) - z k‖]
      nlinarith [norm_nonneg (y k - y (k + 1)), norm_nonneg d]
    have hdz_le : ‖z k - z (k + 1)‖ ≤ ‖d‖ := by
      have hsq : ‖z k - z (k + 1)‖ ^ 2 ≤ ‖d‖ ^ 2 := by
        have hd_eq : d = WithLp.toLp 2 (y (k + 1) - y k, z (k + 1) - z k) := rfl
        rw [hd_eq, norm_sq_withLp_prod, norm_sub_rev (z k) (z (k + 1))]
        linarith [sq_nonneg ‖y (k + 1) - y k‖]
      nlinarith [norm_nonneg (z k - z (k + 1)), norm_nonneg d]
    let L : ℝ := Ly_k + max (L₁_ker k) 0 + max (L₂_ker k) 0 + 1
    refine ⟨L, by positivity, w, hw_mem, ?_⟩
    calc ‖w‖ ≤ ‖v₁‖ + ‖v₂‖ := hw_norm
      _ ≤ (‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ +
            ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖) +
            ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (Ly_k * ‖z (k + 1) - z k‖ + max (L₁_ker k) 0 * ‖y k - y (k + 1)‖) +
            max (L₂_ker k) 0 * ‖z k - z (k + 1)‖ := by
          rw [hLy_eq]
          refine add_le_add (add_le_add le_rfl ((hL_φ k _ _).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
            ((hL_ψ k _ _).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      _ ≤ (Ly_k * ‖d‖ + max (L₁_ker k) 0 * ‖d‖) + max (L₂_ker k) 0 * ‖d‖ := by
          have hdz_rev : ‖z (k + 1) - z k‖ ≤ ‖d‖ := by rwa [norm_sub_rev]
          have hLy_nn : 0 ≤ Ly_k := by dsimp [Ly_k]; positivity
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hdz_rev hLy_nn)
              (mul_le_mul_of_nonneg_left hdy_le (le_max_right _ _)))
            (mul_le_mul_of_nonneg_left hdz_le (le_max_right _ _))
      _ ≤ L * ‖d‖ := by dsimp [L]; nlinarith [norm_nonneg d]

/-- Uniform subgradient relative error: when `L₁_ker k, L₂_ker k ≤ L_max` and `g₁` is locally
Lipschitz on bounded sets, there exists a single constant `L > 0` independent of `k` such that
`∃ w ∈ ∂Φ(x^{k+1}), ‖w‖ ≤ L ‖x^{k+1} - x^k‖` for all `k`. -/
theorem bregmanAM_relative_error_uniform {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {L₁_ker L₂_ker : ℕ → ℝ} {L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hg₁_lip_bdd : ∀ s : Set (E₁ × E₂), Bornology.IsBounded s →
      ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    ∃ L > (0 : ℝ), ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hbdd_prod : Bornology.IsBounded (Set.range fun k ↦ (y k, z k)) := by
    have hr : (Set.range fun k ↦ (y k, z k)) =
        e '' Set.range (fun k ↦ WithLp.toLp 2 (y k, z k)) := by
      ext p; simp [e]
    rw [hr]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨R, hR⟩ := hbdd_prod.subset_closedBall (0 : E₁ × E₂)
  have hR_norm : ∀ k, ‖(y k, z k)‖ ≤ max R 0 := fun k ↦ by
    have hk := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
    rw [dist_zero_right] at hk
    exact hk.trans (le_max_left R 0)
  let s : Set (E₁ × E₂) := Metric.closedBall 0 (max R 0)
  have hyz_mem : ∀ k, (y k, z k) ∈ s := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR_norm k
  have hmix_mem : ∀ k, (y (k + 1), z k) ∈ s := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((norm_fst_le (y (k + 1), z (k + 1))).trans (hR_norm (k + 1)))
      ((norm_snd_le (y k, z k)).trans (hR_norm k))
  obtain ⟨L_y, hLy_nn, hLy⟩ := hg₁_lip_bdd s Metric.isBounded_closedBall
  let L_max_nn := max L_max 0
  let L : ℝ := Real.sqrt 2 * (L_y + L_max_nn) + 1
  refine ⟨L, by positivity, fun k ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_norm⟩ := twoBlock_step_rel_subdiff_mem_and_norm hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hH_c1 hH_grad hφ_diff hψ_diff k
  let v₁ : E₁ := g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
    (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))
  let v₂ : E₂ := gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))
  have hdiff_y_eq : (y (k + 1), z (k + 1)) - (y (k + 1), z k) = (0, z (k + 1) - z k) := by
    ext <;> simp
  have hnorm_yz : ‖(y (k + 1), z (k + 1)) - (y (k + 1), z k)‖ = ‖z (k + 1) - z k‖ := by
    rw [hdiff_y_eq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hg₁_step : ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ ≤
      L_y * ‖z (k + 1) - z k‖ := by
    simpa only [hnorm_yz] using hLy _ (hyz_mem (k + 1)) _ (hmix_mem k)
  let dy := ‖y (k + 1) - y k‖
  let dz := ‖z (k + 1) - z k‖
  let d := WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)
  have hsum_le_sqrt2 : dy + dz ≤ Real.sqrt 2 * ‖d‖ := by
    have hsq : (dy + dz) ^ 2 ≤ (Real.sqrt 2 * ‖d‖) ^ 2 := by
      have hd_eq : d = WithLp.toLp 2 (y (k + 1) - y k, z (k + 1) - z k) := rfl
      rw [mul_pow, Real.sq_sqrt zero_le_two, hd_eq, norm_sq_withLp_prod]
      change (dy + dz) ^ 2 ≤ 2 * (dy ^ 2 + dz ^ 2)
      nlinarith [sq_nonneg (dy - dz)]
    have hdy_nn : 0 ≤ dy := norm_nonneg _
    have hdz_nn : 0 ≤ dz := norm_nonneg _
    exact (sq_le_sq₀ (add_nonneg hdy_nn hdz_nn)
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).1 hsq
  have hsum_norms : ‖v₁‖ + ‖v₂‖ ≤ (L_y + L_max_nn) * (dy + dz) := by
    have hφ_b : ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖ ≤
        L_max_nn * ‖y k - y (k + 1)‖ :=
      (hL_φ k (y k) (y (k + 1))).trans
        (mul_le_mul_of_nonneg_right ((hL_bd k).1.trans (le_max_left L_max 0)) (norm_nonneg _))
    have hψ_b : ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ ≤
        L_max_nn * ‖z k - z (k + 1)‖ :=
      (hL_ψ k (z k) (z (k + 1))).trans
        (mul_le_mul_of_nonneg_right ((hL_bd k).2.trans (le_max_left L_max 0)) (norm_nonneg _))
    rw [norm_sub_rev (y k) (y (k + 1))] at hφ_b
    rw [norm_sub_rev (z k) (z (k + 1))] at hψ_b
    calc ‖v₁‖ + ‖v₂‖
        ≤ (‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ +
            ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖) +
            ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (L_y * dz + L_max_nn * dy) + L_max_nn * dz :=
          add_le_add (add_le_add hg₁_step hφ_b) hψ_b
      _ ≤ (L_y + L_max_nn) * (dy + dz) := by
          have hLy_dy : 0 ≤ L_y * dy := mul_nonneg hLy_nn (norm_nonneg _)
          linarith
  refine ⟨w, hw_mem, ?_⟩
  calc ‖w‖ ≤ ‖v₁‖ + ‖v₂‖ := hw_norm
    _ ≤ (L_y + L_max_nn) * (dy + dz) := hsum_norms
    _ ≤ (L_y + L_max_nn) * (Real.sqrt 2 * ‖d‖) :=
        mul_le_mul_of_nonneg_left hsum_le_sqrt2 (add_nonneg hLy_nn (le_max_right _ _))
    _ = Real.sqrt 2 * (L_y + L_max_nn) * ‖d‖ := by ring
    _ ≤ L * ‖d‖ := by dsimp [L]; nlinarith [norm_nonneg d]

/-- Subdifferential distance vanishing: under bounded iterates, `C¹` smoothness of `H`, uniform
strong convexity, and uniform kernel smoothness,
$\lim_k \mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 0$. -/
theorem bregmanAM_subdiff_dist_tendsto_zero {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ L₁_ker L₂_ker : ℕ → ℝ} {ν_min L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_sc : ∀ k, StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    Tendsto (fun k ↦ Metric.infDist (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
        (WithLp.toLp 2 (y k, z k)))) atTop (𝓝 0) := by
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun p ↦ (hH_c1 p).continuousAt
  have hstep_zero := bregmanAM_step_tendsto_zero hseq hf_bot hg_bot hf_dom hg_dom hf_lsc hg_lsc
    hH_cont hφ_sc hψ_sc (fun k ↦ hφ_diff k (y k)) (fun k ↦ hψ_diff k (z k)) hν_pos hν_bd hbdd
  obtain ⟨hg₁_cont, _⟩ := continuous_partial_grad_of_hasFDerivAt hH_c1 hH_grad
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hbdd_prod : Bornology.IsBounded (Set.range fun k ↦ (y k, z k)) := by
    have hr : (Set.range fun k ↦ (y k, z k)) =
        e '' Set.range (fun k ↦ WithLp.toLp 2 (y k, z k)) := by
      ext p; simp [e]
    rw [hr]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨R, hR⟩ := hbdd_prod.subset_closedBall (0 : E₁ × E₂)
  have hR_norm : ∀ k, ‖(y k, z k)‖ ≤ max R 0 := fun k ↦ by
    have hk := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
    rw [dist_zero_right] at hk
    exact hk.trans (le_max_left R 0)
  let s : Set (E₁ × E₂) := Metric.closedBall 0 (max R 0)
  have hyz_mem : ∀ k, (y k, z k) ∈ s := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR_norm k
  have hmix_mem : ∀ k, (y (k + 1), z k) ∈ s := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((norm_fst_le (y (k + 1), z (k + 1))).trans (hR_norm (k + 1)))
      ((norm_snd_le (y k, z k)).trans (hR_norm k))
  have hucont : UniformContinuousOn g₁ s :=
    (isCompact_closedBall (0 : E₁ × E₂) (max R 0)).uniformContinuousOn_of_continuous
      hg₁_cont.continuousOn
  have hdy0 : Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_rev (y k) (y (k + 1))).trans_le
        (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).1) hstep_zero
  have hdz0 : Tendsto (fun k ↦ ‖z k - z (k + 1)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_rev (z k) (z (k + 1))).trans_le
        (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).2) hstep_zero
  have hg₁_zero : Tendsto (fun k ↦ ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hucont ε hε
    filter_upwards [hdz0.eventually (Iio_mem_nhds hδ_pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_norm]
    have hdist_yz : dist (y (k + 1), z (k + 1)) (y (k + 1), z k) = ‖z k - z (k + 1)‖ := by
      have hdiff : (y (k + 1), z (k + 1)) - (y (k + 1), z k) = (0, z (k + 1) - z k) := by
        ext <;> simp
      rw [dist_eq_norm, hdiff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
        norm_sub_rev]
    rw [← dist_eq_norm]
    exact hδ _ (hyz_mem (k + 1)) _ (hmix_mem k) (hdist_yz ▸ hk)
  let L_max_nn := max L_max 0
  have hφ_zero : Tendsto (fun k ↦ ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hL_φ k _ _).trans
        (mul_le_mul_of_nonneg_right ((hL_bd k).1.trans (le_max_left _ _)) (norm_nonneg _)))
      (by simpa using hdy0.const_mul L_max_nn)
  have hψ_zero : Tendsto (fun k ↦ ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hL_ψ k _ _).trans
        (mul_le_mul_of_nonneg_right ((hL_bd k).2.trans (le_max_left _ _)) (norm_nonneg _)))
      (by simpa using hdz0.const_mul L_max_nn)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
    (by simpa using (hg₁_zero.add hφ_zero).add hψ_zero)
  obtain ⟨w, hw_mem, hw_norm⟩ := twoBlock_step_rel_subdiff_mem_and_norm hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hH_c1 hH_grad hφ_diff hψ_diff k
  calc Metric.infDist (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
          (WithLp.toLp 2 (y (k + 1), z (k + 1))))
      ≤ dist (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) w := Metric.infDist_le_dist_of_mem hw_mem
    _ = ‖w‖ := dist_zero_left w
    _ ≤ ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
          (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))‖ +
        ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ := hw_norm
    _ ≤ (‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ +
          ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖) +
        ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ :=
        add_le_add (norm_add_le _ _) le_rfl

/-- Finite-length global convergence under the Kurdyka–Łojasiewicz property: if $\Phi$ satisfies
`VariationalAnalysis.IsSubdiffKLFun`, then under bounded iterates, uniform strong convexity and
smoothness of the Bregman kernels, and local Lipschitzness of `g₁` on bounded sets, the sequence
generated by the two-block Bregman frame has finite length (`Summable`) and converges to a limiting
critical point `x_star` of $\Phi$. -/
theorem bregmanAM_kl_tendsto {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ L₁_ker L₂_ker : ℕ → ℝ} {ν_min L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ∀ p, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_sc : ∀ k, StrongConvexOn Set.univ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn Set.univ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hg₁_lip_bdd : ∀ s : Set (E₁ × E₂), Bornology.IsBounded s →
      ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (twoBlockCompositeObj f H g))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) ∧
      ∃ x_star : WithLp 2 (E₁ × E₂),
        Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop (𝓝 x_star) ∧
        (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) x_star := by
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun p ↦ (hH_c1 p).continuousAt
  have hstep_zero := bregmanAM_step_tendsto_zero hseq hf_bot hg_bot hf_dom hg_dom hf_lsc hg_lsc
    hH_cont hφ_sc hψ_sc (fun k ↦ hφ_diff k (y k)) (fun k ↦ hψ_diff k (z k)) hν_pos hν_bd hbdd
  obtain ⟨ρ, hρ_pos, hdesc⟩ := bregmanAM_sufficient_decrease hseq hφ_sc hψ_sc
    (fun k ↦ hφ_diff k (y k)) (fun k ↦ hψ_diff k (z k)) hν_pos hν_bd
  obtain ⟨L, hL_pos, hrel⟩ := bregmanAM_relative_error_uniform hseq hf_bot hg_bot hf_dom hg_dom
    hf_lsc hg_lsc hH_c1 hH_grad hφ_diff hψ_diff hL_φ hL_ψ hL_bd hg₁_lip_bdd hbdd
  let x : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (y k, z k)
  let x' : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ x (k + 1)
  have hbdd' : Bornology.IsBounded (Set.range x') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k + 1))
  have htop' : ∀ k, twoBlockCompositeObj f H g (x' k) ≠ ⊤ := fun k ↦
    (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2
      (step_ne_top_of_proper hseq hf_dom hg_dom k)
  have hH1' : ∃ a > (0 : ℝ), ∀ k,
      twoBlockCompositeObj f H g (x' (k + 1)) +
        ((a * ‖x' (k + 1) - x' k‖ ^ 2 : ℝ) : EReal) ≤
        twoBlockCompositeObj f H g (x' k) :=
    ⟨ρ, hρ_pos, fun k ↦ by
      dsimp only [x', x]
      rw [norm_sub_rev]
      exact hdesc (k + 1)⟩
  have hH2' : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) (x' (k + 1)),
        ‖w‖ ≤ b * ‖x' (k + 1) - x' k‖ :=
    ⟨L, hL_pos, fun k ↦ hrel (k + 1)⟩
  have hH3' : ∀ (p : WithLp 2 (E₁ × E₂)) (σ : ℕ → ℕ),
      StrictMono σ → Tendsto (x' ∘ σ) atTop (𝓝 p) →
      twoBlockCompositeObj f H g p ≠ ⊤ ∧
        Tendsto (fun j ↦ (twoBlockCompositeObj f H g (x' (σ j))).toReal) atTop
          (𝓝 (twoBlockCompositeObj f H g p).toReal) := by
    intro p σ hσ hp_lim
    have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
    have hlim_sub : Tendsto (fun j ↦ WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) atTop
        (𝓝 (WithLp.toLp 2 (p.fst, p.snd))) := hp_eq ▸ hp_lim
    have ⟨hfp, hgp, hval_f, hval_g⟩ := bregmanAM_subseq_value_tendsto hseq hf_bot hg_bot
      hf_dom hg_dom hf_lsc hg_lsc hH_cont
      (fun k ↦ strongConvexOn_zero.mp ((hφ_sc k).mono
        (hν_pos.le.trans ((hν_bd k).trans (min_le_left _ _)))))
      (fun k ↦ strongConvexOn_zero.mp ((hψ_sc k).mono
        (hν_pos.le.trans ((hν_bd k).trans (min_le_right _ _)))))
      hφ_diff hψ_diff hL_φ hL_ψ hL_bd hstep_zero hσ hlim_sub
    have hptop : twoBlockCompositeObj f H g p ≠ ⊤ :=
      (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot p).2 ⟨hfp, hgp⟩
    refine ⟨hptop, ?_⟩
    have hH_sub : Tendsto (fun j ↦ H (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (H (p.fst, p.snd))) :=
      (hH_cont.tendsto (p.fst, p.snd)).comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous.tendsto p).comp hp_lim)
    have hsum_lim : Tendsto (fun j ↦ (f (y (σ j + 1))).toReal + H (y (σ j + 1), z (σ j + 1)) +
        (g (z (σ j + 1))).toReal) atTop
        (𝓝 ((f p.fst).toReal + H (p.fst, p.snd) + (g p.snd).toReal)) :=
      (hval_f.add hH_sub).add hval_g
    have heq_p : (twoBlockCompositeObj f H g p).toReal =
        (f p.fst).toReal + H (p.fst, p.snd) + (g p.snd).toReal := by
      conv_lhs =>
        rw [twoBlockCompositeObj_def, ← EReal.coe_toReal hfp (hf_bot _),
          ← EReal.coe_toReal hgp (hg_bot _), ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
    have heq_j : ∀ j, (twoBlockCompositeObj f H g (x' (σ j))).toReal =
        (f (y (σ j + 1))).toReal + H (y (σ j + 1), z (σ j + 1)) +
          (g (z (σ j + 1))).toReal := fun j ↦ by
      have hst := step_ne_top_of_proper hseq hf_dom hg_dom (σ j)
      change (twoBlockCompositeObj f H g (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal = _
      conv_lhs =>
        rw [twoBlockCompositeObj_apply, ← EReal.coe_toReal hst.1 (hf_bot _),
          ← EReal.coe_toReal hst.2 (hg_bot _), ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
    rw [heq_p]
    exact hsum_lim.congr fun j ↦ (heq_j j).symm
  obtain ⟨_, _, hsumm', x_star, hx'_lim, hcrit⟩ :=
    TauCeti.summable_norm_sub_and_tendsto_of_kl_descent
      (twoBlockCompositeObj_ne_bot hf_bot hg_bot) hkl hbdd' htop' hH1' hH2' hH3'
  exact ⟨(summable_nat_add_iff 1).1 hsumm', x_star,
    (tendsto_add_atTop_iff_nat 1).1 hx'_lim, hcrit⟩

end AsymptoticsAndKL

end Papers.arxiv_1605_08290
