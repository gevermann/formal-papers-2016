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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Statement Discrepancies in `arXiv:1605.08290v1`

Constructs explicit, compiling counterexamples on genuine canonical carriers (`ℝ`,
`WithLp 2 (ℝ × ℝ)`) satisfying every standing and explicit hypothesis of the unamended
statements in `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`):

1. **Proposition 2 (lines 154–159)**: without value convergence $J(x^k) \to J(x)$, closedness of
   `limitingSubdiff` fails for the proper lower semicontinuous functional `prop2CounterexFn`.
2. **Lemma 1 and Eq. (18) (lines 221–246)**: pointwise positivity
   $\min\{\nu_{\phi^k}, \nu_{\psi^k}\} > 0$ (even with uniformly Lipschitz-gradient kernels) does
   not yield a global constant $\rho > 0$ satisfying $\Phi(x^k) - \Phi(x^{k+1}) \ge \rho \|x^k -
   x^{k+1}\|_2^2$.
3. **Lemma 2 and Eq. (23) (lines 249–277)**: bounded iterates with uniform strong convexity and
   pointwise finite $\max\{L_{\phi^k}, L_{\psi^k}\} < \infty$ do not force cluster points to be
   critical points of $\Phi$.
4. **Theorem 2 (lines 309–314)**: without boundedness of `{x^k}`, even with constant kernels and
   smooth KL objective, $\mathrm{dist}(\mathbf{0}, \partial\Phi(x^k))$ need not tend to `0`.
5. **Proposition 5 (lines 319–324)**: without boundedness of `{x^k}`, even with constant kernels,
   nonnegative `C^∞` KL objective `Φ(y, z) = (1 + y²)⁻¹ + z²/2` with globally Lipschitz
   gradient, and $\mathrm{dist}(\mathbf{0}, \partial\Phi(x^k)) \to 0$, the iterates diverge.

## Main declarations

- `Papers.arxiv_1605_08290.prop2CounterexFn`,
  `Papers.arxiv_1605_08290.prop2_counterexample_without_value_conv`.
- `Papers.arxiv_1605_08290.lemma1_counterexample_nonuniform_strong_convexity`.
- `Papers.arxiv_1605_08290.lemma2_counterexample_nonuniform_lipschitz`.
- `Papers.arxiv_1605_08290.thm2_counterexample_unbounded_iterates`.
- `Papers.arxiv_1605_08290.prop5CounterexH`,
  `Papers.arxiv_1605_08290.prop5StepObj`,
  `Papers.arxiv_1605_08290.prop5Next`,
  `Papers.arxiv_1605_08290.prop5CounterexIterY`,
  `Papers.arxiv_1605_08290.prop5_counterexample_unbounded_kl_nonneg`.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`):
  - Proposition 2 (lines 154–159):
    `prop2_counterexample_without_value_conv`.
  - Lemma 1 and Eq. (18) (lines 221–246):
    `lemma1_counterexample_nonuniform_strong_convexity`.
  - Lemma 2 and Eq. (23) (lines 249–277):
    `lemma2_counterexample_nonuniform_lipschitz`.
  - Theorem 2 (lines 309–314): `thm2_counterexample_unbounded_iterates`.
  - Proposition 5 (lines 319–324): `prop5_counterexample_unbounded_kl_nonneg`.

## Formalization notes

Each theorem here witnesses the exact boundary necessity of the repairs formalized in
`PreliminaryTools.lean` and `Convergence.lean`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Set Optimization
open scoped InnerProductSpace Topology

section Helpers

private lemma gradient_real_eq_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) : gradient f x = f' := by
  rw [gradient, hf.hasFDerivAt.fderiv]
  apply (InnerProductSpace.toDual ℝ ℝ).injective
  ext
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

private lemma gradient_half_mul_sq (c u : ℝ) :
    gradient (fun t : ℝ ↦ (c / 2) * t ^ 2) u = c * u := by
  refine gradient_real_eq_of_hasDerivAt ?_
  have hd : HasDerivAt (fun t : ℝ ↦ (c / 2) * t ^ 2) ((c / 2) * ((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul (c / 2)
  convert hd using 1
  push_cast; ring

private lemma strongConvexOn_half_mul_sq {c δ : ℝ} (hδ : δ ≤ c) :
    StrongConvexOn Set.univ δ (fun t : ℝ ↦ (c / 2) * t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have h1 : a ^ 2 = a * (1 - b) := by nlinarith
  have h2 : b ^ 2 = b * (1 - a) := by nlinarith
  have hsq : a * (c / 2 * x ^ 2) + b * (c / 2 * y ^ 2) -
      (c / 2 * (a * x + b * y) ^ 2 + a * b * (δ / 2 * (x - y) ^ 2)) =
      a * b * ((c - δ) / 2) * (x - y) ^ 2 := by
    calc a * (c / 2 * x ^ 2) + b * (c / 2 * y ^ 2) -
          (c / 2 * (a * x + b * y) ^ 2 + a * b * (δ / 2 * (x - y) ^ 2))
        = c / 2 * ((a - a ^ 2) * x ^ 2 + (b - b ^ 2) * y ^ 2 - 2 * a * b * x * y) -
            a * b * (δ / 2 * (x - y) ^ 2) := by ring
      _ = c / 2 * (a * b * (x - y) ^ 2) - a * b * (δ / 2 * (x - y) ^ 2) := by
            rw [h1, h2]; ring
      _ = a * b * ((c - δ) / 2) * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ a * b * ((c - δ) / 2) * (x - y) ^ 2 := by
    have hcd : 0 ≤ (c - δ) / 2 := by linarith
    positivity
  linarith

end Helpers

/-! ### 1. Proposition 2: Value-Convergence Omission -/

section Prop2Counterexample

/-- Lower semicontinuous proper functional `J(x) = x` (`x ≤ 0`), `J(x) = 1` (`x > 0`) witnessing
that closedness of `limitingSubdiff` requires value convergence $J(x^k) \to J(x)$. -/
noncomputable def prop2CounterexFn (x : ℝ) : EReal :=
  if x ≤ 0 then (x : EReal) else 1

@[simp, grind =]
theorem prop2CounterexFn_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    prop2CounterexFn x = (x : EReal) := by
  simp [prop2CounterexFn, hx]

@[simp, grind =]
theorem prop2CounterexFn_of_pos {x : ℝ} (hx : 0 < x) :
    prop2CounterexFn x = 1 := by
  simp [prop2CounterexFn, not_le.mpr hx]

theorem prop2CounterexFn_ne_bot (x : ℝ) : prop2CounterexFn x ≠ ⊥ := by
  by_cases hx : x ≤ 0
  · simp [hx, EReal.coe_ne_bot]
  · rw [prop2CounterexFn_of_pos (not_le.mp hx), show (1 : EReal) = ((1 : ℝ) : EReal) from rfl]
    exact EReal.coe_ne_bot 1

theorem prop2CounterexFn_ne_top (x : ℝ) : prop2CounterexFn x ≠ ⊤ := by
  by_cases hx : x ≤ 0
  · simp [hx, EReal.coe_ne_top]
  · rw [prop2CounterexFn_of_pos (not_le.mp hx), show (1 : EReal) = ((1 : ℝ) : EReal) from rfl]
    exact EReal.coe_ne_top 1

/-- `prop2CounterexFn` is lower semicontinuous everywhere on `ℝ`. -/
theorem lowerSemicontinuous_prop2CounterexFn : LowerSemicontinuous prop2CounterexFn := by
  intro x a ha
  induction a with
  | bot =>
    exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.2 (prop2CounterexFn_ne_bot y)
  | top =>
    exact False.elim (not_top_lt ha)
  | coe r =>
    by_cases hx : x ≤ 0
    · rw [prop2CounterexFn_of_nonpos hx] at ha
      have har : r < x := EReal.coe_lt_coe_iff.1 ha
      filter_upwards [Ioi_mem_nhds har] with y hy
      rw [mem_Ioi] at hy
      by_cases hy0 : y ≤ 0
      · rw [prop2CounterexFn_of_nonpos hy0]
        exact EReal.coe_lt_coe_iff.2 hy
      · rw [prop2CounterexFn_of_pos (not_le.mp hy0), ← EReal.coe_one]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
    · have hx_pos : 0 < x := not_le.mp hx
      rw [prop2CounterexFn_of_pos hx_pos, ← EReal.coe_one] at ha
      have har : r < 1 := EReal.coe_lt_coe_iff.1 ha
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      rw [prop2CounterexFn_of_pos hy, ← EReal.coe_one]
      exact EReal.coe_lt_coe_iff.2 har

/-- Counterexample to closedness of `limitingSubdiff` without value convergence:
`J = prop2CounterexFn` is proper and lower semicontinuous, `x k = (k + 1)⁻¹ → 0`,
`0 ∈ ∂J(x k)` for all `k`, yet `0 ∉ ∂J(0)`. -/
theorem prop2_counterexample_without_value_conv :
    (∀ x, prop2CounterexFn x ≠ ⊥) ∧ (∃ x, prop2CounterexFn x ≠ ⊤) ∧
      LowerSemicontinuous prop2CounterexFn ∧
      ∃ x : ℕ → ℝ,
        Tendsto x atTop (𝓝 0) ∧
        (∀ k, innerSL ℝ (0 : ℝ) ∈ VariationalAnalysis.limitingSubdiff prop2CounterexFn (x k)) ∧
        innerSL ℝ (0 : ℝ) ∉ VariationalAnalysis.limitingSubdiff prop2CounterexFn 0 := by
  refine ⟨prop2CounterexFn_ne_bot, ⟨0, prop2CounterexFn_ne_top 0⟩,
    lowerSemicontinuous_prop2CounterexFn, fun k ↦ ((k : ℝ) + 1)⁻¹, ?_, ?_, ?_⟩
  · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · intro k
    have hxk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
    refine ⟨prop2CounterexFn_ne_bot _, prop2CounterexFn_ne_top _, fun ε hε ↦ ?_⟩
    filter_upwards [Ioi_mem_nhds hxk] with y hy
    rw [prop2CounterexFn_of_pos hxk, prop2CounterexFn_of_pos hy,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.toReal_coe, innerSL_apply_apply,
      inner_zero_left, add_zero, EReal.coe_le_coe_iff]
    linarith [mul_nonneg hε.le (norm_nonneg (y - ((k : ℝ) + 1)⁻¹))]
  · rintro ⟨_, _, u, η, hmem, _, hval, hη⟩
    have hval0 : Tendsto (fun n ↦ (prop2CounterexFn (u n)).toReal) atTop (𝓝 0) := by
      simpa [prop2CounterexFn_of_nonpos le_rfl] using hval
    have hη1 : Tendsto (fun n ↦ η n 1) atTop (𝓝 0) := by
      have hc : Continuous (fun ω : ℝ →L[ℝ] ℝ ↦ ω 1) :=
        ContinuousLinearMap.apply ℝ ℝ 1 |>.continuous
      simpa [Function.comp_def] using (hc.tendsto (innerSL ℝ (0 : ℝ))).comp hη
    have hev_val : ∀ᶠ n in atTop, (prop2CounterexFn (u n)).toReal < 1 / 2 :=
      hval0.eventually (Iio_mem_nhds (by norm_num))
    have hev_η : ∀ᶠ n in atTop, |η n 1| < 1 / 4 := by
      filter_upwards [hη1.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))] with
        n hn
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hn
    obtain ⟨n, hn_val, hn_η⟩ := (hev_val.and hev_η).exists
    have hun_nonpos : u n ≤ 0 := by
      by_contra! hpos
      rw [prop2CounterexFn_of_pos hpos, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
        EReal.toReal_coe] at hn_val
      linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1 ((hmem n).2.2 (1 / 4) (by norm_num))
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) one_pos
    have hdist : dist (u n - t) (u n) < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hineq := hδ_ball hdist
    have hyn_nonpos : u n - t ≤ 0 := by linarith
    rw [prop2CounterexFn_of_nonpos hun_nonpos, prop2CounterexFn_of_nonpos hyn_nonpos,
      EReal.toReal_coe, EReal.coe_le_coe_iff] at hineq
    have hη_mul : η n (u n - t - u n) = -t * η n 1 := by
      have hsub : u n - t - u n = (-t) • (1 : ℝ) := by simp [sub_eq_add_neg]
      rw [hsub, (η n).map_smul, smul_eq_mul]
    have hnorm_t : ‖u n - t - u n‖ = t := by
      rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht_pos.le]
    rw [hη_mul, hnorm_t] at hineq
    have h34 : (3 / 4 : ℝ) * t ≤ t * η n 1 := by linarith
    have hle_η : 3 / 4 ≤ η n 1 := (mul_le_mul_iff_right₀ ht_pos).1 (by linarith)
    linarith [(abs_lt.1 hn_η).2]

end Prop2Counterexample

/-! ### 2. Lemma 1 and Eq. (18): Pointwise vs Uniform Strong Convexity -/

section Lemma1Counterexample

/-- Counterexample to uniform quadratic sufficient decrease without a uniform strong-convexity
lower bound: with $H(y, z) = -y$, $f = g = 0$, $\phi^k(y) = \frac{1}{2(k+1)} y^2$, and
$\psi^k(z) = \frac{1}{2} z^2$, we have $\min\{\nu_{\phi^k}, \nu_{\psi^k}\} = (k+1)^{-1} > 0$
pointwise and uniformly $1$-Lipschitz kernel gradients, yet no constant $\rho > 0$ satisfies
$\Phi(x^k) - \Phi(x^{k+1}) \ge \rho \|x^k - x^{k+1}\|_2^2$ for all $k$. -/
theorem lemma1_counterexample_nonuniform_strong_convexity :
    let H : ℝ × ℝ → ℝ := fun p ↦ -p.1
    let f : ℝ → EReal := fun _ ↦ 0
    let g : ℝ → EReal := fun _ ↦ 0
    let φ : ℕ → ℝ → ℝ := fun k u ↦ (1 / (2 * ((k : ℝ) + 1))) * u ^ 2
    let ψ : ℕ → ℝ → ℝ := fun _ v ↦ (1 / 2 : ℝ) * v ^ 2
    let y : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) + 1) / 2
    let z : ℕ → ℝ := fun _ ↦ 0
    IsBregmanAMSeq H f g φ ψ y z ∧
      (∀ k : ℕ, StrongConvexOn Set.univ (((k : ℝ) + 1)⁻¹) (φ k) ∧ 0 < ((k : ℝ) + 1)⁻¹) ∧
      (∀ k : ℕ, StrongConvexOn Set.univ 1 (ψ k)) ∧
      (∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ 1 * ‖u₁ - u₂‖) ∧
      (∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 1 * ‖v₁ - v₂‖) ∧
      ¬ ∃ ρ > (0 : ℝ), ∀ k,
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
          ((ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) :
            EReal) ≤
          twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
  intro H f g φ ψ y z
  have hφ_eq : ∀ k : ℕ, φ k = fun t : ℝ ↦ (((k : ℝ) + 1)⁻¹ / 2) * t ^ 2 := fun k ↦ by
    ext t; simp only [φ]; field_simp
  have hBφ : ∀ k u w, bregmanDivergence (φ k) u w = (((k : ℝ) + 1)⁻¹ / 2) * (u - w) ^ 2 :=
    fun k u w ↦ by
      have heq : φ k = fun t : ℝ ↦ ((k : ℝ) + 1)⁻¹ * ((1 / 2 : ℝ) * ‖t‖ ^ 2) := by
        ext t; simp only [φ, Real.norm_eq_abs, sq_abs]; field_simp
      rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq, Real.norm_eq_abs,
        sq_abs]
      ring
  have hBψ : ∀ k u w, bregmanDivergence (ψ k) u w = (1 / 2 : ℝ) * (u - w) ^ 2 :=
    fun _ u w ↦ by
      simpa only [ψ, Real.norm_eq_abs, sq_abs] using bregmanDivergence_half_norm_sq u w
  have hy_step : ∀ k : ℕ, y (k + 1) - y k = (k : ℝ) + 1 := fun k ↦ by
    simp only [y, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨fun k ↦ ⟨fun u _ ↦ ?_, fun v _ ↦ ?_⟩, fun k ↦ ⟨?_, by positivity⟩,
    fun k ↦ ?_, fun k u₁ u₂ ↦ ?_, fun k v₁ v₂ ↦ ?_, ?_⟩
  · change (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
        (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
        (H (u, z k) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal)
    dsimp only [H, f]
    rw [hBφ, hBφ]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiff : (-u + ((k : ℝ) + 1)⁻¹ / 2 * (u - y k) ^ 2) -
        (-y (k + 1) + ((k : ℝ) + 1)⁻¹ / 2 * (y (k + 1) - y k) ^ 2) =
        ((k : ℝ) + 1)⁻¹ / 2 * (u - y (k + 1)) ^ 2 := by
      have h1 : y (k + 1) = y k + ((k : ℝ) + 1) := by linarith [hy_step k]
      rw [h1]
      field_simp [hk_pos.ne']
      ring
    have hnn : 0 ≤ ((k : ℝ) + 1)⁻¹ / 2 * (u - y (k + 1)) ^ 2 := by positivity
    linarith
  · change (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
        (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
        (H (y (k + 1), v) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal)
    dsimp only [H, g]
    rw [hBψ k, hBψ k]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [z]
    nlinarith [sq_nonneg v]
  · rw [hφ_eq k]; exact strongConvexOn_half_mul_sq le_rfl
  · exact strongConvexOn_half_mul_sq le_rfl
  · rw [hφ_eq k, gradient_half_mul_sq, gradient_half_mul_sq, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (by positivity)]
    have hk_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith [norm_nonneg (u₁ - u₂)]
  · change ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₁ -
        gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₂‖ ≤ 1 * ‖v₁ - v₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, one_mul, one_mul, one_mul]
  · rintro ⟨ρ, hρ_pos, hdesc⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ρ)
    have h1 := hdesc k
    simp only [twoBlockCompositeObj_apply, f, g, H, zero_add, add_zero] at h1
    have hnorm : ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 =
        ((k : ℝ) + 1) ^ 2 := by
      have hsub : WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1)) =
          WithLp.toLp 2 (y k - y (k + 1), z k - z (k + 1)) := rfl
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
      change ‖y k - y (k + 1)‖ ^ 2 + ‖z k - z (k + 1)‖ ^ 2 = ((k : ℝ) + 1) ^ 2
      have hdiff : y k - y (k + 1) = -((k : ℝ) + 1) := by linarith [hy_step k]
      simp [z, hdiff, Real.norm_eq_abs, sq_abs]
      ring
    rw [hnorm, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have hquad : ρ * ((k : ℝ) + 1) ^ 2 ≤ (k : ℝ) + 1 := by linarith [hy_step k]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle1 : ρ * ((k : ℝ) + 1) ≤ 1 := by nlinarith
    have hgt1 : 1 < ρ * ((k : ℝ) + 1) := by
      have hlt : 1 / ρ < (k : ℝ) + 1 := lt_trans hk (by linarith)
      calc 1 = ρ * (1 / ρ) := (mul_div_cancel₀ 1 hρ_pos.ne').symm
        _ < ρ * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hlt hρ_pos
    linarith

end Lemma1Counterexample

/-! ### 3. Lemma 2 and Eq. (23): Pointwise vs Uniform Kernel Smoothness -/

section Lemma2Counterexample

/-- Counterexample to cluster-point criticality without a uniform upper bound on kernel gradient
Lipschitz constants: for $H(y, z) = \frac{1}{2}(y - 1)^2 + \frac{1}{2} z^2$, $f = g = 0$,
$\phi^k(y) = \frac{(k+2)^2 - 1}{2} y^2$, and $\psi^k(z) = \frac{1}{2} z^2$, the iterates
$(y^k, z^k) = (\frac{k}{2(k+1)}, 0)$ satisfy uniform strong convexity ($\nu_{\min} = 1$), pointwise
Lipschitz kernel gradients ($L_{\phi^k} = (k+2)^2 - 1 < \infty$), and boundedness, and converge to
$(1/2, 0)$, yet $(1/2, 0)$ is not a limiting critical point of $\Phi$. -/
theorem lemma2_counterexample_nonuniform_lipschitz :
    let H : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.1 - 1) ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2
    let f : ℝ → EReal := fun _ ↦ 0
    let g : ℝ → EReal := fun _ ↦ 0
    let φ : ℕ → ℝ → ℝ := fun k u ↦ ((((k : ℝ) + 2) ^ 2 - 1) / 2) * u ^ 2
    let ψ : ℕ → ℝ → ℝ := fun _ v ↦ (1 / 2 : ℝ) * v ^ 2
    let y : ℕ → ℝ := fun k ↦ (k : ℝ) / (2 * ((k : ℝ) + 1))
    let z : ℕ → ℝ := fun _ ↦ 0
    IsBregmanAMSeq H f g φ ψ y z ∧
      (∀ k : ℕ, StrongConvexOn Set.univ 1 (φ k) ∧ StrongConvexOn Set.univ 1 (ψ k)) ∧
      (∀ k : ℕ, ∃ L_k > (0 : ℝ),
        ∀ u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L_k * ‖u₁ - u₂‖) ∧
      (∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 1 * ‖v₁ - v₂‖) ∧
      Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k)) ∧
      WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ)) ∈
        TauCeti.omegaLimitSet (fun k ↦ WithLp.toLp 2 (y k, z k)) ∧
      (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
          (WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ))) := by
  intro H f g φ ψ y z
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) ^ 2 - 1
  have ha_ge : ∀ k : ℕ, 3 ≤ a k := fun k ↦ by
    dsimp [a]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hBφ : ∀ k u w, bregmanDivergence (φ k) u w = (a k / 2) * (u - w) ^ 2 := fun k u w ↦ by
    have heq : φ k = fun t : ℝ ↦ a k * ((1 / 2 : ℝ) * ‖t‖ ^ 2) := by
      ext t; simp only [φ, a, Real.norm_eq_abs, sq_abs]; ring
    rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hBψ : ∀ k u w, bregmanDivergence (ψ k) u w = (1 / 2 : ℝ) * (u - w) ^ 2 := fun _ u w ↦ by
    simpa only [ψ, Real.norm_eq_abs, sq_abs] using bregmanDivergence_half_norm_sq u w
  have hy_stat : ∀ k : ℕ, (y (k + 1) - 1) + a k * (y (k + 1) - y k) = 0 := fun k ↦ by
    dsimp [y, a]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hconv_bdd : Tendsto y atTop (𝓝 (1 / 2 : ℝ)) := by
    have heq : y = fun k : ℕ ↦ 1 / 2 - 1 / (2 * ((k : ℝ) + 1)) := by
      ext k
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp [y]; field_simp; ring
    rw [heq]
    have hinv : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ)) atTop (𝓝 (0 * 2⁻¹)) :=
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          ).mul_const (2⁻¹ : ℝ)
      simpa [one_div, mul_comm] using h0
    simpa using tendsto_const_nhds.sub hinv
  have hlim_lp : Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop
      (𝓝 (WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ)))) := by
    have hprod : Tendsto (fun k ↦ (y k, z k)) atTop (𝓝 ((1 / 2 : ℝ), (0 : ℝ))) :=
      hconv_bdd.prodMk_nhds tendsto_const_nhds
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.continuousAt.tendsto.comp hprod
  refine ⟨fun k ↦ ⟨fun u _ ↦ ?_, fun v _ ↦ ?_⟩, fun k ↦ ⟨?_, ?_⟩, fun k ↦ ?_,
    fun k v₁ v₂ ↦ ?_, ?_, TauCeti.mem_omegaLimitSet_of_tendsto hlim_lp, ?_⟩
  · change (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
        (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
        (H (u, z k) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal)
    dsimp only [H, f]
    rw [hBφ, hBφ]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [z]
    have hdiff : ((1 / 2 : ℝ) * (u - 1) ^ 2 + 1 / 2 * 0 ^ 2 + a k / 2 * (u - y k) ^ 2) -
        ((1 / 2 : ℝ) * (y (k + 1) - 1) ^ 2 + 1 / 2 * 0 ^ 2 + a k / 2 * (y (k + 1) - y k) ^ 2) =
        ((1 + a k) / 2) * (u - y (k + 1)) ^ 2 := by
      have hst := hy_stat k
      have hsplit1 : u - 1 = (u - y (k + 1)) + (y (k + 1) - 1) := by ring
      have hsplit2 : u - y k = (u - y (k + 1)) + (y (k + 1) - y k) := by ring
      rw [hsplit1, hsplit2]
      linear_combination (u - y (k + 1)) * hst
    have hnn : 0 ≤ (1 + a k) / 2 * (u - y (k + 1)) ^ 2 := by
      have ha_nn := ha_ge k
      positivity
    linarith
  · change (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
        (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
        (H (y (k + 1), v) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal)
    dsimp only [H, g]
    rw [hBψ k, hBψ k]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [z]
    nlinarith [sq_nonneg v]
  · change StrongConvexOn Set.univ 1 (fun t : ℝ ↦ (a k / 2) * t ^ 2)
    exact strongConvexOn_half_mul_sq (by linarith [ha_ge k])
  · exact strongConvexOn_half_mul_sq le_rfl
  · refine ⟨a k, by linarith [ha_ge k], fun u₁ u₂ ↦ ?_⟩
    change ‖gradient (fun t : ℝ ↦ (a k / 2) * t ^ 2) u₁ -
        gradient (fun t : ℝ ↦ (a k / 2) * t ^ 2) u₂‖ ≤ a k * ‖u₁ - u₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (by linarith [ha_ge k])]
  · change ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₁ -
        gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₂‖ ≤ 1 * ‖v₁ - v₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, one_mul, one_mul, one_mul]
  · rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × ℝ))]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (y k, z k)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖y k‖ ^ 2 + ‖z k‖ ^ 2 ≤ 1 ^ 2
      have hy_nn : 0 ≤ y k := div_nonneg (Nat.cast_nonneg k) (by positivity)
      have hy_le : y k ≤ 1 := by
        dsimp [y]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnorm_y : ‖y k‖ ≤ 1 := by rw [Real.norm_of_nonneg hy_nn]; exact hy_le
      simp only [z, norm_zero, zero_pow two_ne_zero, add_zero]
      nlinarith [norm_nonneg (y k)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (y k, z k))]
  · intro h0
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
    have hΦ_eq : twoBlockCompositeObj f H g =
        fun p : WithLp 2 (ℝ × ℝ) ↦ ((H (p.fst, p.snd) : ℝ) : EReal) := by
      ext p; simp [twoBlockCompositeObj_def, f, g]
    have hH_cd : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × ℝ) ↦ H (p.fst, p.snd)) := by
      have hc : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q) := by
        dsimp [H]; fun_prop
      exact hc.comp e.contDiff
    rw [hΦ_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (hH_cd.contDiffAt), Set.mem_singleton_iff] at h0
    have heval := congrArg (fun ω : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      ω (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) h0.symm
    have hderiv : HasFDerivAt (fun p : WithLp 2 (ℝ × ℝ) ↦ H (p.fst, p.snd))
        ((1 / 2 - 1 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (e : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ))
        (WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ))) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) (1 / 2 - 1) (1 / 2) := by
        have hd := (((hasDerivAt_id (1 / 2 : ℝ)).sub_const 1).fun_pow 2).const_mul (1 / 2 : ℝ)
        refine hd.congr_deriv ?_
        simp only [id_eq]; push_cast; ring
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 0 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
      have hprod := (h1.comp_hasFDerivAt ((1 / 2 : ℝ), (0 : ℝ))
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fun_add
        (h2.comp_hasFDerivAt ((1 / 2 : ℝ), (0 : ℝ))
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      have hH_at : HasFDerivAt H ((1 / 2 - 1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((1 / 2 : ℝ), (0 : ℝ)) := by
        refine hprod.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        rintro ⟨a, b⟩
        simp [smul_eq_mul]
      exact hH_at.comp (WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ))) e.hasFDerivAt
    rw [hderiv.fderiv] at heval
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      zero_apply, e, smul_eq_mul] at heval
    norm_num at heval

end Lemma2Counterexample

/-! ### 4. Theorem 2: Unbounded Iterates with Constant Kernels -/

section Theorem2Counterexample

/-- Counterexample to subdifferential distance vanishing without iterate boundedness: with
$H(y, z) = -y$, $f = g = 0$, constant $1$-strongly convex and $1$-smooth kernels
$\phi^k(y) = y^2 / 2$ and $\psi^k(z) = z^2 / 2$, and $(y^k, z^k) = (k, 0)$, we have
$\mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 1$ for every $k$. -/
theorem thm2_counterexample_unbounded_iterates :
    let H : ℝ × ℝ → ℝ := fun p ↦ -p.1
    let f : ℝ → EReal := fun _ ↦ 0
    let g : ℝ → EReal := fun _ ↦ 0
    let φ : ℕ → ℝ → ℝ := fun _ u ↦ (1 / 2 : ℝ) * u ^ 2
    let ψ : ℕ → ℝ → ℝ := fun _ v ↦ (1 / 2 : ℝ) * v ^ 2
    let y : ℕ → ℝ := fun k ↦ (k : ℝ)
    let z : ℕ → ℝ := fun _ ↦ 0
    IsBregmanAMSeq H f g φ ψ y z ∧
      (∀ k : ℕ, StrongConvexOn Set.univ 1 (φ k) ∧ StrongConvexOn Set.univ 1 (ψ k)) ∧
      (∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ 1 * ‖u₁ - u₂‖) ∧
      (∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 1 * ‖v₁ - v₂‖) ∧
      (∀ k, Metric.infDist (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
          (WithLp.toLp 2 (y k, z k))) = 1) := by
  intro H f g φ ψ y z
  have hB : ∀ w₁ w₂ : ℝ, bregmanDivergence (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) w₁ w₂ =
      (1 / 2 : ℝ) * (w₁ - w₂) ^ 2 := fun w₁ w₂ ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using bregmanDivergence_half_norm_sq w₁ w₂
  refine ⟨fun k ↦ ⟨fun u _ ↦ ?_, fun v _ ↦ ?_⟩, fun _ ↦ ⟨?_, ?_⟩,
    fun _ u₁ u₂ ↦ ?_, fun _ v₁ v₂ ↦ ?_, fun k ↦ ?_⟩
  · change ((-y (k + 1) : ℝ) : EReal) + f (y (k + 1)) +
        (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
        ((-u : ℝ) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal)
    dsimp only [f]
    rw [hB, hB]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hy1 : y (k + 1) = y k + 1 := by simp [y]
    rw [hy1]
    nlinarith [sq_nonneg (u - (y k + 1))]
  · change ((-y (k + 1) : ℝ) : EReal) + g (z (k + 1)) +
        (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
        ((-y (k + 1) : ℝ) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal)
    dsimp only [g]
    rw [hB, hB]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [z]
    nlinarith [sq_nonneg v]
  · exact strongConvexOn_half_mul_sq le_rfl
  · exact strongConvexOn_half_mul_sq le_rfl
  · change ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) u₁ -
        gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) u₂‖ ≤ 1 * ‖u₁ - u₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, one_mul, one_mul, one_mul]
  · change ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₁ -
        gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₂‖ ≤ 1 * ‖v₁ - v₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, one_mul, one_mul, one_mul]
  · let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
    have hΦ_eq : twoBlockCompositeObj f H g =
        fun p : WithLp 2 (ℝ × ℝ) ↦ ((H (p.fst, p.snd) : ℝ) : EReal) := by
      ext p; simp [twoBlockCompositeObj_def, f, g]
    let L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).comp (e : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
    have hL_deriv : HasFDerivAt (fun p : WithLp 2 (ℝ × ℝ) ↦ H (p.fst, p.snd)) L
        (WithLp.toLp 2 (y k, z k)) := by
      have hH_at : HasFDerivAt H (-ContinuousLinearMap.fst ℝ ℝ ℝ) (y k, z k) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
      exact hH_at.comp (WithLp.toLp 2 (y k, z k)) e.hasFDerivAt
    have hcd : ContDiffAt ℝ 1 (fun p : WithLp 2 (ℝ × ℝ) ↦ H (p.fst, p.snd))
        (WithLp.toLp 2 (y k, z k)) := by
      have hc : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × ℝ) ↦ H (p.fst, p.snd)) :=
        ((contDiff_fst (E := ℝ) (F := ℝ)).neg).comp e.contDiff
      exact hc.contDiffAt
    rw [hΦ_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd,
      hL_deriv.fderiv, Metric.infDist_singleton, dist_zero_left]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun q ↦ ?_
      have hq_val : L q = -q.fst := rfl
      rw [hq_val, Real.norm_eq_abs, abs_neg, one_mul]
      have hsq : ‖q.fst‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        have hq' : q = WithLp.toLp 2 (q.fst, q.snd) := rfl
        conv_rhs => rw [hq', WithLp.prod_norm_sq_eq_of_L2]
        change ‖q.fst‖ ^ 2 ≤ ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2
        exact le_add_of_nonneg_right (sq_nonneg _)
      simpa [Real.norm_eq_abs] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    · have h1 : |L (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)))| ≤
          ‖L‖ * ‖WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using L.le_opNorm (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)))
      have hval : L (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))) = 1 := by
        change -((-1 : ℝ)) = 1; ring
      have hn1 : ‖WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))‖ ^ 2 = 1 ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)))]
      rw [hval, hn1, abs_one, mul_one] at h1
      exact h1

end Theorem2Counterexample

/-! ### 5. Proposition 5: Divergence of KL + Nonnegative + Globally Lipschitz-Gradient Case -/

section Prop5Counterexample

/-- Smooth coupling $H(y, z) = (1 + y^2)^{-1} + \frac{1}{2} z^2$ used in the counterexample for
Proposition 5 without boundedness of iterates. -/
noncomputable def prop5CounterexH (p : ℝ × ℝ) : ℝ :=
  (1 + p.1 ^ 2)⁻¹ + (1 / 2 : ℝ) * p.2 ^ 2

/-- One-dimensional Bregman proximal subproblem objective for the Proposition 5 counterexample.
-/
noncomputable def prop5StepObj (y_cur u : ℝ) : ℝ :=
  (1 + u ^ 2)⁻¹ + (1 / 2 : ℝ) * (u - y_cur) ^ 2

/-- Existence of a global minimizer for `prop5StepObj y_cur`. -/
theorem prop5StepObj_exists_min (y_cur : ℝ) :
    ∃ u : ℝ, IsMinOn (prop5StepObj y_cur) Set.univ u := by
  have hcont : Continuous (prop5StepObj y_cur) := by
    refine Continuous.add ?_ (by fun_prop)
    exact Continuous.inv₀ (by fun_prop) fun u ↦ by positivity
  have hne : (Metric.closedBall y_cur 2).Nonempty :=
    ⟨y_cur, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨u, _, hu_min⟩ :=
    (isCompact_closedBall y_cur 2).exists_isMinOn hne hcont.continuousOn
  refine ⟨u, fun v _ ↦ ?_⟩
  change prop5StepObj y_cur u ≤ prop5StepObj y_cur v
  by_cases hv : v ∈ Metric.closedBall y_cur 2
  · exact hu_min hv
  · have hdist : 2 < |v - y_cur| := by
      simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using hv
    have h1 : prop5StepObj y_cur u ≤ prop5StepObj y_cur y_cur :=
      hu_min (Metric.mem_closedBall_self (by norm_num))
    have hcur : prop5StepObj y_cur y_cur ≤ 1 := by
      dsimp [prop5StepObj]
      rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg y_cur])
    have hv_gt : 2 < prop5StepObj y_cur v := by
      have hsq : 4 < (v - y_cur) ^ 2 := by
        rw [← sq_abs (v - y_cur)]
        nlinarith [abs_nonneg (v - y_cur)]
      have hinv : 0 < (1 + v ^ 2)⁻¹ := by positivity
      dsimp [prop5StepObj]
      linarith
    exact h1.trans (hcur.trans (le_trans (by norm_num) hv_gt.le))

/-- Exact Bregman proximal update map for the Proposition 5 counterexample. -/
noncomputable def prop5Next (y_cur : ℝ) : ℝ :=
  Classical.choose (prop5StepObj_exists_min y_cur)

private lemma prop5Next_isMinOn (y_cur : ℝ) :
    IsMinOn (prop5StepObj y_cur) Set.univ (prop5Next y_cur) :=
  Classical.choose_spec (prop5StepObj_exists_min y_cur)

private lemma hasDerivAt_prop5StepObj (y_cur u : ℝ) :
    HasDerivAt (prop5StepObj y_cur) (-2 * u / (1 + u ^ 2) ^ 2 + (u - y_cur)) u := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (-2 * u / (1 + u ^ 2) ^ 2) u := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)).congr_deriv (by simp)
    refine (hpoly.inv hden).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y_cur) ^ 2) (u - y_cur) u := by
    have hd := (((hasDerivAt_id u).sub_const y_cur).fun_pow 2).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    simp only [id_eq]; push_cast; ring
  exact h1.fun_add h2

private lemma prop5Next_spec_of_one_le {y_cur : ℝ} (hy : 1 ≤ y_cur) :
    y_cur < prop5Next y_cur ∧
      prop5Next y_cur - y_cur = 2 * prop5Next y_cur / (1 + prop5Next y_cur ^ 2) ^ 2 := by
  let u := prop5Next y_cur
  have hmin := prop5Next_isMinOn y_cur
  have hge : y_cur ≤ u := by
    by_contra! hlt
    have hle_min : prop5StepObj y_cur u ≤ prop5StepObj y_cur y_cur := hmin (Set.mem_univ y_cur)
    by_cases hu0 : 0 ≤ u
    · have hsq : u ^ 2 < y_cur ^ 2 := by nlinarith
      have hinv : (1 + y_cur ^ 2)⁻¹ < (1 + u ^ 2)⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      have hgt : prop5StepObj y_cur y_cur < prop5StepObj y_cur u := by
        dsimp [prop5StepObj]
        rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (u - y_cur))]
      linarith
    · have hu_neg : u < 0 := not_le.mp hu0
      have hsq : 1 < (u - y_cur) ^ 2 := by nlinarith
      have hcur : prop5StepObj y_cur y_cur ≤ 1 / 2 := by
        dsimp [prop5StepObj]
        rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero,
          inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      have hinv : 0 < (1 + u ^ 2)⁻¹ := by positivity
      have hgt : prop5StepObj y_cur y_cur < prop5StepObj y_cur u := by
        have hstep : 1 / 2 < prop5StepObj y_cur u := by
          dsimp [prop5StepObj]; linarith
        exact hcur.trans_lt hstep
      linarith
  have hlocal : IsLocalMin (prop5StepObj y_cur) u := hmin.isLocalMin Filter.univ_mem
  have hderiv0 := hlocal.hasDerivAt_eq_zero (hasDerivAt_prop5StepObj y_cur u)
  have hneg_div : -2 * u / (1 + u ^ 2) ^ 2 = -(2 * u / (1 + u ^ 2) ^ 2) := by ring
  have heq : u - y_cur = 2 * u / (1 + u ^ 2) ^ 2 := by linarith
  have hu1 : 1 ≤ u := hy.trans hge
  have hu_pos : 0 < 2 * u / (1 + u ^ 2) ^ 2 := by positivity
  have hu_gt : y_cur < u := by linarith
  exact ⟨hu_gt, heq⟩

/-- Sequence of `y`-iterates for Proposition 5 counterexample starting at `y 0 = 1`. -/
noncomputable def prop5CounterexIterY : ℕ → ℝ
  | 0 => 1
  | k + 1 => prop5Next (prop5CounterexIterY k)

@[simp, grind =]
theorem prop5CounterexIterY_zero : prop5CounterexIterY 0 = 1 := rfl

@[simp, grind =]
theorem prop5CounterexIterY_succ (k : ℕ) :
    prop5CounterexIterY (k + 1) = prop5Next (prop5CounterexIterY k) := rfl

private lemma prop5CounterexIterY_ge_one (k : ℕ) : 1 ≤ prop5CounterexIterY k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prop5CounterexIterY_succ]
    exact (ih.trans (prop5Next_spec_of_one_le ih).1.le)

private lemma prop5_grad_lipschitz :
    ∀ p₁ p₂ : ℝ × ℝ,
      ‖((-2 * p₁.1 / (1 + p₁.1 ^ 2) ^ 2, p₁.2) : ℝ × ℝ) -
        (-2 * p₂.1 / (1 + p₂.1 ^ 2) ^ 2, p₂.2)‖ ≤ 6 * ‖p₁ - p₂‖ := by
  let g : ℝ → ℝ := fun t ↦ -2 * t / (1 + t ^ 2) ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) t := fun t ↦ by
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)).congr_deriv (by simp)
      refine (hinner.fun_pow 2).congr_deriv ?_
      push_cast; ring
    refine (hnum.div hden_deriv (pow_ne_zero 2 hden)).congr_deriv ?_
    field_simp [hden]
    ring
  have hg_lip : ∀ a b : ℝ, |g a - g b| ≤ 6 * |a - b| := by
    have hbound : ∀ t : ℝ, ‖(6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3‖ ≤ 6 := fun t ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3),
        div_le_iff₀ (by positivity)]
      have h1 : |6 * t ^ 2 - 2| ≤ 6 * t ^ 2 + 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg t]
      have h2 : 6 * t ^ 2 + 2 ≤ 6 * (1 + t ^ 2) ^ 3 := by
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
      linarith
    intro a b
    simpa [Real.dist_eq, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (fun t _ ↦ hbound t) convex_univ
        (Set.mem_univ b) (Set.mem_univ a)
  intro p₁ p₂
  rw [Prod.norm_def]
  change max ‖g p₁.1 - g p₂.1‖ ‖p₁.2 - p₂.2‖ ≤ 6 * ‖p₁ - p₂‖
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    exact (hg_lip p₁.1 p₂.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_fst_le (p₁ - p₂))
        (by norm_num))
  · exact (norm_snd_le (p₁ - p₂)).trans (by linarith [norm_nonneg (p₁ - p₂)])

private lemma prop5_isSubdiffKLFun :
    VariationalAnalysis.IsSubdiffKLFun
      (twoBlockCompositeObj
        (fun _ : ℝ ↦ (0 : EReal)) prop5CounterexH (fun _ : ℝ ↦ (0 : EReal))) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let Φ : WithLp 2 (ℝ × ℝ) → EReal :=
    twoBlockCompositeObj (fun _ : ℝ ↦ (0 : EReal)) prop5CounterexH (fun _ : ℝ ↦ (0 : EReal))
  have hΦ_eq : Φ = fun p : WithLp 2 (ℝ × ℝ) ↦ (prop5CounterexH (p.fst, p.snd) : EReal) := by
    ext p; simp [Φ, twoBlockCompositeObj_def]
  have hH_deriv : ∀ q : ℝ × ℝ, HasFDerivAt prop5CounterexH
      (((-2 * q.1 / (1 + q.1 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q ↦ by
    have hden : 1 + q.1 ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (-2 * q.1 / (1 + q.1 ^ 2) ^ 2) q.1 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * q.1) q.1 :=
        ((hasDerivAt_const q.1 (1 : ℝ)).fun_add (hasDerivAt_pow 2 q.1)).congr_deriv
          (by simp)
      refine (hpoly.inv hden).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) q.2 q.2 :=
      ((hasDerivAt_pow 2 q.2).const_mul (1 / 2 : ℝ)).congr_deriv (by push_cast; ring)
    exact (h1.comp_hasFDerivAt q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fun_add
      (h2.comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hH_cd : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × ℝ) ↦ prop5CounterexH (p.fst, p.snd)) := by
    have hc : ContDiff ℝ 1 prop5CounterexH :=
      ContDiff.add (ContDiff.inv (by fun_prop) fun q ↦ by positivity) (by fun_prop)
    exact hc.comp e.contDiff
  intro x _
  change VariationalAnalysis.HasLocalSubdiffKLAt Φ x
  by_cases hx : x = 0
  · subst hx
    refine VariationalAnalysis.HasSubdiffLojasiewiczAt.hasLocalSubdiffKLAt (θ := 1 / 2) ?_
    rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, Set.univ, Filter.univ_mem, 1, zero_lt_one,
      Real.sqrt 2, by positivity, fun q _ _ _ hval ξ hξ ↦ ?_⟩
    · rw [hΦ_eq]; exact EReal.coe_ne_bot _
    · rw [hΦ_eq]; exact EReal.coe_ne_top _
    · rw [hΦ_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        hH_cd.contDiffAt, Set.mem_singleton_iff] at hξ
      have hq_eq : fderiv ℝ (fun p : WithLp 2 (ℝ × ℝ) ↦ prop5CounterexH (p.fst, p.snd)) q =
          (((-2 * q.fst / (1 + q.fst ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            (q.snd • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (e : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := by
        have hcomp : HasFDerivAt (prop5CounterexH ∘ e)
            ((((-2 * q.fst / (1 + q.fst ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
              (q.snd • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
              (e : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) q :=
          (hH_deriv (q.fst, q.snd)).comp q e.hasFDerivAt
        exact hcomp.fderiv
      have hξ_snd : |q.snd| ≤ ‖ξ‖ := by
        have hv : ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ = 1 := by
          have hsq : ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ ^ 2 = 1 ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num
          nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))]
        have hop : ‖ξ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))‖ ≤ ‖ξ‖ := by
          simpa only [hv, mul_one] using ξ.le_opNorm (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
        have heval : ξ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) = q.snd := by
          rw [hξ, hq_eq]
          simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
          change (-2 * q.fst / (1 + q.fst ^ 2) ^ 2) * 0 + q.snd * 1 = q.snd
          ring
        rwa [heval, Real.norm_eq_abs] at hop
      have hval0 : (Φ 0).toReal = 1 := by simp [Φ, prop5CounterexH, twoBlockCompositeObj_def]
      have hvalq : (Φ q).toReal = (1 + q.fst ^ 2)⁻¹ + (1 / 2 : ℝ) * q.snd ^ 2 := by
        simp only [hΦ_eq, prop5CounterexH, EReal.toReal_coe]
      rw [hval0, hvalq] at hval ⊢
      let t : ℝ := ((1 + q.fst ^ 2)⁻¹ + (1 / 2 : ℝ) * q.snd ^ 2) - 1
      have ht_pos : 0 < t := sub_pos.2 hval.1
      have ht_le : t ≤ (1 / 2 : ℝ) * q.snd ^ 2 := by
        have hinv : (1 + q.fst ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg q.fst])
        dsimp [t]; linarith
      have hrpow : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
      change Real.sqrt 2 * t ^ (1 / 2 : ℝ) ≤ ‖ξ‖
      rw [hrpow]
      have hsqrt_le : Real.sqrt 2 * Real.sqrt t ≤ |q.snd| := by
        rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq_eq_abs q.snd]
        exact Real.sqrt_le_sqrt (by linarith)
      exact hsqrt_le.trans hξ_snd
  · refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
      (by rw [hΦ_eq]; exact EReal.coe_ne_bot _) (by rw [hΦ_eq]; exact EReal.coe_ne_top _) ?_
    rw [hΦ_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hH_cd.contDiffAt,
      Set.mem_singleton_iff]
    intro h0
    have hq_eq : fderiv ℝ (fun p : WithLp 2 (ℝ × ℝ) ↦ prop5CounterexH (p.fst, p.snd)) x =
        (((-2 * x.fst / (1 + x.fst ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (x.snd • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
          (e : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := by
      have hcomp : HasFDerivAt (prop5CounterexH ∘ e)
          ((((-2 * x.fst / (1 + x.fst ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            (x.snd • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (e : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) x :=
        (hH_deriv (x.fst, x.snd)).comp x e.hasFDerivAt
      exact hcomp.fderiv
    have h1 := congrArg (fun ω : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      ω (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) h0
    have h2 := congrArg (fun ω : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦
      ω (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))) h0
    rw [hq_eq] at h1 h2
    simp only [zero_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    change 0 = -2 * x.fst / (1 + x.fst ^ 2) ^ 2 * 1 + x.snd * 0 at h1
    change 0 = -2 * x.fst / (1 + x.fst ^ 2) ^ 2 * 0 + x.snd * 1 at h2
    simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have hx1 : x.fst = 0 := by
      have hden : (1 + x.fst ^ 2) ^ 2 ≠ 0 := by positivity
      have hnum : -2 * x.fst = 0 := (div_eq_zero_iff.1 h1.symm).resolve_right hden
      linarith
    have hx2 : x.snd = 0 := h2.symm
    exact hx (WithLp.ofLp_injective 2 (Prod.ext hx1 hx2))

/-- Counterexample to full-sequence KL convergence without iterate boundedness: with
$H(y, z) = (1 + y^2)^{-1} + z^2 / 2$, $f = g = 0$, and constant kernels $\phi^k(y) = y^2 / 2$,
$\psi^k(z) = z^2 / 2$, the objective $\Phi$ is nonnegative, `C^∞`, globally Lipschitz-gradient,
and satisfies `IsSubdiffKLFun`, the uniform kernel conditions hold with
$\nu_{\min} = L_{\max} = 1$, yet the `IsBregmanAMSeq` sequence `(prop5CounterexIterY, 0)` starting
at `(1, 0)` diverges (`¬ ∃ x_star, Tendsto ...`). -/
theorem prop5_counterexample_unbounded_kl_nonneg :
    let f : ℝ → EReal := fun _ ↦ 0
    let g : ℝ → EReal := fun _ ↦ 0
    let φ : ℕ → ℝ → ℝ := fun _ u ↦ (1 / 2 : ℝ) * u ^ 2
    let ψ : ℕ → ℝ → ℝ := fun _ v ↦ (1 / 2 : ℝ) * v ^ 2
    let y : ℕ → ℝ := prop5CounterexIterY
    let z : ℕ → ℝ := fun _ ↦ 0
    let g₁ : ℝ × ℝ → ℝ := fun p ↦ -2 * p.1 / (1 + p.1 ^ 2) ^ 2
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ p.2
    IsBregmanAMSeq prop5CounterexH f g φ ψ y z ∧
      (∀ p, (0 : EReal) ≤ twoBlockCompositeObj f prop5CounterexH g p) ∧
      (∀ p, ContDiffAt ℝ 1 prop5CounterexH p) ∧
      (∀ p, HasFDerivAt prop5CounterexH
        ((innerSL ℝ (g₁ p)).comp (.fst ℝ ℝ ℝ) + (innerSL ℝ (g₂ p)).comp (.snd ℝ ℝ ℝ)) p) ∧
      (∀ p₁ p₂, ‖g₁ p₁ - g₁ p₂‖ ≤ 6 * ‖p₁ - p₂‖) ∧
      (∀ k : ℕ, StrongConvexOn Set.univ 1 (φ k) ∧ StrongConvexOn Set.univ 1 (ψ k)) ∧
      (∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ 1 * ‖u₁ - u₂‖) ∧
      (∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 1 * ‖v₁ - v₂‖) ∧
      VariationalAnalysis.IsSubdiffKLFun (twoBlockCompositeObj f prop5CounterexH g) ∧
      ¬ ∃ x_star : WithLp 2 (ℝ × ℝ),
        Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop (𝓝 x_star) := by
  intro f g φ ψ y z g₁ g₂
  have hB : ∀ w₁ w₂ : ℝ, bregmanDivergence (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) w₁ w₂ =
      (1 / 2 : ℝ) * (w₁ - w₂) ^ 2 := fun w₁ w₂ ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using bregmanDivergence_half_norm_sq w₁ w₂
  have hH_cd : ContDiff ℝ 1 prop5CounterexH :=
    ContDiff.add (ContDiff.inv (by fun_prop) fun q ↦ by positivity) (by fun_prop)
  refine ⟨fun k ↦ ⟨fun u _ ↦ ?_, fun v _ ↦ ?_⟩, fun p ↦ ?_, fun _ ↦ hH_cd.contDiffAt,
    fun p ↦ ?_, fun p₁ p₂ ↦ ?_, fun _ ↦ ⟨?_, ?_⟩, fun _ u₁ u₂ ↦ ?_, fun _ v₁ v₂ ↦ ?_,
    prop5_isSubdiffKLFun, ?_⟩
  · change (prop5CounterexH (y (k + 1), z k) : EReal) + f (y (k + 1)) +
        (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
        (prop5CounterexH (u, z k) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal)
    dsimp only [f]
    rw [hB, hB]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hmin_u := prop5Next_isMinOn (prop5CounterexIterY k) (Set.mem_univ u)
    change prop5StepObj (prop5CounterexIterY k) (prop5Next (prop5CounterexIterY k)) ≤
      prop5StepObj (prop5CounterexIterY k) u at hmin_u
    simpa only [prop5CounterexH, prop5StepObj, z, zero_pow two_ne_zero, mul_zero, add_zero, y,
      prop5CounterexIterY_succ] using hmin_u
  · change (prop5CounterexH (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
        (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
        (prop5CounterexH (y (k + 1), v) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal)
    dsimp only [g]
    rw [hB, hB]
    simp only [add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [prop5CounterexH, z]
    nlinarith [sq_nonneg v]
  · simp only [twoBlockCompositeObj_def, f, g, zero_add, add_zero]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    dsimp only [prop5CounterexH]
    positivity
  · have hden : 1 + p.1 ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (g₁ p) p.1 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * p.1) p.1 :=
        ((hasDerivAt_const p.1 (1 : ℝ)).fun_add (hasDerivAt_pow 2 p.1)).congr_deriv
          (by simp)
      refine (hpoly.inv hden).congr_deriv ?_
      dsimp [g₁]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (g₂ p) p.2 := by
      refine ((hasDerivAt_pow 2 p.2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      dsimp [g₂]; ring
    have hsum := ((h1.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fun_add
      (h2.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt))
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp [mul_comm]
  · exact (norm_fst_le _).trans (prop5_grad_lipschitz p₁ p₂)
  · exact strongConvexOn_half_mul_sq le_rfl
  · exact strongConvexOn_half_mul_sq le_rfl
  · change ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) u₁ -
        gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) u₂‖ ≤ 1 * ‖u₁ - u₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, one_mul, one_mul, one_mul]
  · change ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₁ -
        gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) v₂‖ ≤ 1 * ‖v₁ - v₂‖
    rw [gradient_half_mul_sq, gradient_half_mul_sq, one_mul, one_mul, one_mul]
  · rintro ⟨x_star, hx_lim⟩
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
    have hy_lim : Tendsto prop5CounterexIterY atTop (𝓝 x_star.fst) := by
      have h1 := (continuous_fst.comp e.continuous).continuousAt.tendsto.comp hx_lim
      simpa [e, Function.comp_def, y] using h1
    have hx_ge1 : 1 ≤ x_star.fst :=
      ge_of_tendsto hy_lim (Eventually.of_forall prop5CounterexIterY_ge_one)
    have hdiff0 : Tendsto (fun k ↦ prop5CounterexIterY (k + 1) - prop5CounterexIterY k)
        atTop (𝓝 0) := by
      simpa [sub_self] using (hy_lim.comp (tendsto_add_atTop_nat 1)).sub hy_lim
    have hstep_eq : ∀ k : ℕ, prop5CounterexIterY (k + 1) - prop5CounterexIterY k =
        2 * prop5CounterexIterY (k + 1) / (1 + prop5CounterexIterY (k + 1) ^ 2) ^ 2 := fun k ↦ by
      rw [prop5CounterexIterY_succ]
      exact (prop5Next_spec_of_one_le (prop5CounterexIterY_ge_one k)).2
    have hden_ne : (1 + x_star.fst ^ 2) ^ 2 ≠ 0 := by positivity
    have hrhs_lim : Tendsto (fun k ↦ 2 * prop5CounterexIterY (k + 1) /
        (1 + prop5CounterexIterY (k + 1) ^ 2) ^ 2) atTop
        (𝓝 (2 * x_star.fst / (1 + x_star.fst ^ 2) ^ 2)) := by
      have hy1 : Tendsto (fun k ↦ prop5CounterexIterY (k + 1)) atTop (𝓝 x_star.fst) :=
        hy_lim.comp (tendsto_add_atTop_nat 1)
      exact (hy1.const_mul 2).div ((tendsto_const_nhds.add (hy1.pow 2)).pow 2) hden_ne
    have heq_lim := tendsto_nhds_unique (hdiff0.congr fun k ↦ hstep_eq k) hrhs_lim
    have hpos : 0 < 2 * x_star.fst / (1 + x_star.fst ^ 2) ^ 2 := by positivity
    linarith

end Prop5Counterexample

end Papers.arxiv_1605_08290
