module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ebadian, Saeed Hashemi Sababe,
   "Relative reproducing kernels in vector-valued Hilbert and Banach spaces", arXiv:1601.01292,
   https://arxiv.org/abs/1601.01292. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import PaperLib.Analysis.NormedSpace.UniformModulus
public import Papers.arxiv_1601_01292.RRKBS

/-!
# Concrete Non-Hilbert RRKBS and Refutation of Theorem 2.4

This module constructs a concrete non-Hilbert complex relative reproducing kernel Banach space
(RRKBS) satisfying all standing and local hypotheses of Definition 2.2 (`main.tex:171-177`) —
namely `PiLp 4 (fun _ : Fin 2 ↦ ℂ)` embedded into functions `Fin 3 → ℂ` via
`u ↦ ![0, u 0, u 0 + u 1]` with codomain `Λ = ℂ` (which is also locally compact Hausdorff) —
and formally refutes Theorem 2.4 (`main.tex:190-195`) under standard Lean axioms:

1. **Standing-hypothesis non-vacuity** (`nonvacuity_rrkbs_nonHilbert`): `PiLp 4 (Fin 2 → ℂ)`
   is a complete, uniformly convex, uniformly smooth Banach space of `ℂ`-valued functions on
   `Fin 3` carrying both an `RKBS` and an `RRKBS` structure, and fails the parallelogram law
   (hence is genuinely non-Hilbert).
2. **Refutation of Theorem 2.4 (non-uniqueness claim)**: under both the eq. (2.3) difference
   evaluation reading and the semi-inner-product relative reproducing kernel reading, uniqueness
   holds in *every* RRKBS (`refutation_theorem_2_4_uniqueness`).
3. **Refutation of Theorem 2.4 (additivity claim)**: for the unique semi-inner-product relative
   reproducing kernel `M` on the `ℓ⁴` RRKBS, we explicitly compute `M 0 1 1 = (1, 0)`,
   `M 1 2 1 = (0, 1)`, and `M 0 2 1 = (√2, √2)`, proving `M 0 1 1 + M 1 2 1 ≠ M 0 2 1`
   (`refutation_theorem_2_4_nonadditivity`).

## Main declarations

- `Papers.arxiv_1601_01292.nonvacuity_rrkbs_nonHilbert`
- `Papers.arxiv_1601_01292.refutation_theorem_2_4_uniqueness`
- `Papers.arxiv_1601_01292.refutation_theorem_2_4_nonadditivity`
-/

public section

namespace Papers.arxiv_1601_01292

open ContinuousLinearMap NormedSpace

private abbrev Ell4Space : Type := PiLp 4 (fun _ : Fin 2 ↦ ℂ)

private local instance instFactOneLeFour : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

private lemma norm_pow_four_ell4 (x : Ell4Space) :
    ‖x‖ ^ 4 = ‖x 0‖ ^ 4 + ‖x 1‖ ^ 4 := by
  have h4pos : (0 : ℝ) < ((4 : ENNReal)).toReal := by norm_num
  have hnorm :
      ‖x‖ = (∑ i : Fin 2, ‖x i‖ ^ ((4 : ENNReal)).toReal) ^ (1 / ((4 : ENNReal)).toReal) :=
    PiLp.norm_eq_sum h4pos x
  have hsum_nonneg : (0 : ℝ) ≤ ‖x 0‖ ^ 4 + ‖x 1‖ ^ 4 := by positivity
  have hnorm' : ‖x‖ = (‖x 0‖ ^ 4 + ‖x 1‖ ^ 4) ^ (1 / (4 : ℝ)) := by
    rw [hnorm]
    simp [Fin.sum_univ_two]
  rw [hnorm']
  have h4 : ((‖x 0‖ ^ 4 + ‖x 1‖ ^ 4) ^ (1 / (4 : ℝ))) ^ (4 : ℕ) =
      ((‖x 0‖ ^ 4 + ‖x 1‖ ^ 4) ^ (1 / (4 : ℝ))) ^ (4 : ℝ) := by
    norm_cast
  rw [h4, ← Real.rpow_mul hsum_nonneg]
  norm_num

private lemma complex_clarkson_four (a b : ℂ) :
    ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4 ≤ 8 * (‖a‖ ^ 4 + ‖b‖ ^ 4) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := fun z ↦ by
    calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [hsq]
  rw [h4 (a + b), h4 (a - b), h4 a, h4 b]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2),
    sq_nonneg (a.re * b.im - a.im * b.re)]

private lemma ell4_clarkson_four (x y : Ell4Space) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  rw [norm_pow_four_ell4 (x + y), norm_pow_four_ell4 (x - y),
    norm_pow_four_ell4 x, norm_pow_four_ell4 y]
  have h0 := complex_clarkson_four (x 0) (y 0)
  have h1 := complex_clarkson_four (x 1) (y 1)
  simp only [PiLp.add_apply, PiLp.sub_apply]
  linarith

private lemma uniformConvexSpace_ell4Space : UniformConvexSpace Ell4Space := by
  refine ⟨fun ε hε ↦ ?_⟩
  by_cases hε2 : ε ≤ 2
  · have hpos : (0 : ℝ) < (ε / 2) ^ 4 := by positivity
    have hlt1 : (ε / 2) ^ 4 ≤ 1 := by
      have h1 : ε / 2 ≤ 1 := by linarith
      have h0 : 0 ≤ ε / 2 := by positivity
      calc (ε / 2) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ h0 h1 4
        _ = 1 := one_pow 4
    let r : ℝ := (1 - (ε / 2) ^ 4 / 2) ^ (1 / (4 : ℝ))
    have hr_lt : r < 1 := by
      dsimp only [r]
      have hsub_lt : 1 - (ε / 2) ^ 4 / 2 < 1 := by linarith
      have hsub_nonneg : 0 ≤ 1 - (ε / 2) ^ 4 / 2 := by linarith
      calc (1 - (ε / 2) ^ 4 / 2) ^ (1 / (4 : ℝ))
          < 1 ^ (1 / (4 : ℝ)) :=
            Real.rpow_lt_rpow hsub_nonneg hsub_lt (by norm_num)
        _ = 1 := Real.one_rpow _
    refine ⟨2 - 2 * r, by linarith, fun x hx y hy hxy ↦ ?_⟩
    have hcl := ell4_clarkson_four x y
    have hx4 : ‖x‖ ^ 4 = 1 := by rw [hx]; norm_num
    have hy4 : ‖y‖ ^ 4 = 1 := by rw [hy]; norm_num
    have hxy4 : ε ^ 4 ≤ ‖x - y‖ ^ 4 := pow_le_pow_left₀ hε.le hxy 4
    have hsum4 : ‖x + y‖ ^ 4 ≤ 16 - ε ^ 4 := by linarith
    have hhalf4 : ‖x + y‖ ^ 4 / 16 ≤ 1 - (ε / 2) ^ 4 / 2 := by
      have : (ε / 2) ^ 4 = ε ^ 4 / 16 := by ring
      linarith
    have hnorm_half : ‖x + y‖ / 2 ≤ r := by
      have hnonneg : 0 ≤ ‖x + y‖ / 2 := by positivity
      have hpow : (‖x + y‖ / 2) ^ 4 ≤ 1 - (ε / 2) ^ 4 / 2 := by
        calc (‖x + y‖ / 2) ^ 4 = ‖x + y‖ ^ 4 / 16 := by ring
          _ ≤ 1 - (ε / 2) ^ 4 / 2 := hhalf4
      have hpow_rpow : ((‖x + y‖ / 2) ^ 4) ^ (1 / (4 : ℝ)) ≤ r :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hsimp : ((‖x + y‖ / 2) ^ 4) ^ (1 / (4 : ℝ)) = ‖x + y‖ / 2 := by
        have h4c : ((‖x + y‖ / 2) ^ (4 : ℕ)) ^ (1 / (4 : ℝ)) =
            ((‖x + y‖ / 2) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by norm_cast
        rw [h4c, ← Real.rpow_mul hnonneg]
        norm_num
      linarith
    linarith
  · refine ⟨1 / 2, by norm_num, fun x hx y hy hxy ↦ ?_⟩
    have hle : ‖x - y‖ ≤ 2 := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ = 1 + 1 := by rw [hx, hy]
        _ = 2 := by norm_num
    linarith

private lemma complex_smooth_four (a b : ℂ) (τ : ℝ) :
    ‖a + τ • b‖ ^ 4 + ‖a - τ • b‖ ^ 4 ≤
      2 * ‖a‖ ^ 4 + 12 * τ ^ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * τ ^ 4 * ‖b‖ ^ 4 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := fun z ↦ by
    calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [hsq]
  rw [h4 (a + τ • b), h4 (a - τ • b), h4 a, h4 b, hsq a, hsq b]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  nlinarith [sq_nonneg (τ * (a.re * b.im - a.im * b.re))]

private lemma isPUniformlySmoothWith_ell4Space :
    IsPUniformlySmoothWith Ell4Space 2 3 := by
  rw [isPUniformlySmoothWith_iff]
  refine ⟨by norm_num, fun τ hτ ↦ ?_⟩
  rw [modulusOfSmoothness_le_iff]
  refine ⟨by positivity, fun x y hx hy ↦ ?_⟩
  have hx4 : ‖x‖ ^ 4 ≤ 1 := by
    calc ‖x‖ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg x) hx 4
      _ = 1 := one_pow 4
  have hy4 : ‖y‖ ^ 4 ≤ 1 := by
    calc ‖y‖ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg y) hy 4
      _ = 1 := one_pow 4
  have h0 := complex_smooth_four (x 0) (y 0) τ
  have h1 := complex_smooth_four (x 1) (y 1) τ
  have hcs : ‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2 ≤ 1 := by
    have hsq_le :
        (‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2) ^ 2 ≤
          (‖x 0‖ ^ 4 + ‖x 1‖ ^ 4) * (‖y 0‖ ^ 4 + ‖y 1‖ ^ 4) := by
      nlinarith [sq_nonneg (‖x 0‖ ^ 2 * ‖y 1‖ ^ 2 - ‖x 1‖ ^ 2 * ‖y 0‖ ^ 2)]
    rw [← norm_pow_four_ell4 x, ← norm_pow_four_ell4 y] at hsq_le
    have hprod : ‖x‖ ^ 4 * ‖y‖ ^ 4 ≤ 1 := by nlinarith [pow_nonneg (norm_nonneg x) 4]
    nlinarith [sq_nonneg (‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2)]
  have hcs_mul :
      12 * τ ^ 2 * ‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + 12 * τ ^ 2 * ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2 ≤ 12 * τ ^ 2 := by
    have hmul : 12 * τ ^ 2 * (‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2) ≤ 12 * τ ^ 2 := by
      nlinarith [sq_nonneg τ]
    linarith
  have hy4_mul : 2 * τ ^ 4 * ‖y 0‖ ^ 4 + 2 * τ ^ 4 * ‖y 1‖ ^ 4 ≤ 2 * τ ^ 4 := by
    have hmul : 2 * τ ^ 4 * ‖y‖ ^ 4 ≤ 2 * τ ^ 4 := by nlinarith [pow_nonneg hτ.le 4]
    rw [norm_pow_four_ell4 y] at hmul
    linarith
  have hsum : ‖x + τ • y‖ ^ 4 + ‖x - τ • y‖ ^ 4 ≤ 2 * (1 + 6 * τ ^ 2 + τ ^ 4) := by
    rw [norm_pow_four_ell4 (x + τ • y), norm_pow_four_ell4 (x - τ • y)]
    have hx_eq := norm_pow_four_ell4 x
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    linarith
  have havg4 : ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ 4 ≤ (1 + 3 * τ ^ 2) ^ 4 := by
    have hconv : ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ 4 ≤
        (‖x + τ • y‖ ^ 4 + ‖x - τ • y‖ ^ 4) / 2 := by
      set u := ‖x + τ • y‖
      set v := ‖x - τ • y‖
      have hu : 0 ≤ u := norm_nonneg _
      have hv : 0 ≤ v := norm_nonneg _
      nlinarith [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v)]
    have hpoly : 1 + 6 * τ ^ 2 + τ ^ 4 ≤ (1 + 3 * τ ^ 2) ^ 4 := by
      nlinarith [sq_nonneg τ, sq_nonneg (τ ^ 2)]
    linarith
  have havg : (‖x + τ • y‖ + ‖x - τ • y‖) / 2 ≤ 1 + 3 * τ ^ 2 := by
    by_contra hlt
    push Not at hlt
    have h1pos : 0 ≤ 1 + 3 * τ ^ 2 := by positivity
    have hpow_lt : (1 + 3 * τ ^ 2) ^ 4 < ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ 4 :=
      pow_lt_pow_left₀ hlt h1pos (by norm_num)
    linarith
  have hτsq : τ ^ (2 : ℝ) = τ ^ 2 := by norm_cast
  rw [hτsq]
  linarith

private lemma isUniformlySmooth_ell4Space : IsUniformlySmooth Ell4Space :=
  isPUniformlySmoothWith_ell4Space.isUniformlySmooth (by norm_num)

private noncomputable def e0 : Ell4Space := (WithLp.equiv 4 (Fin 2 → ℂ)).symm ![1, 0]
private noncomputable def e1 : Ell4Space := (WithLp.equiv 4 (Fin 2 → ℂ)).symm ![0, 1]
private noncomputable def wDiag : Ell4Space :=
  (WithLp.equiv 4 (Fin 2 → ℂ)).symm ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)]

private lemma e0_apply_zero : e0 0 = 1 := rfl
private lemma e0_apply_one : e0 1 = 0 := rfl
private lemma e1_apply_zero : e1 0 = 0 := rfl
private lemma e1_apply_one : e1 1 = 1 := rfl
private lemma wDiag_apply_zero : wDiag 0 = (Real.sqrt 2 : ℂ) := rfl
private lemma wDiag_apply_one : wDiag 1 = (Real.sqrt 2 : ℂ) := rfl

private lemma norm_e0 : ‖e0‖ = 1 := by
  have h4 : ‖e0‖ ^ 4 = 1 := by
    rw [norm_pow_four_ell4, e0_apply_zero, e0_apply_one]
    norm_num
  nlinarith [norm_nonneg e0, sq_nonneg (‖e0‖ - 1), sq_nonneg (‖e0‖ ^ 2 - 1)]

private lemma norm_e1 : ‖e1‖ = 1 := by
  have h4 : ‖e1‖ ^ 4 = 1 := by
    rw [norm_pow_four_ell4, e1_apply_zero, e1_apply_one]
    norm_num
  nlinarith [norm_nonneg e1, sq_nonneg (‖e1‖ - 1), sq_nonneg (‖e1‖ ^ 2 - 1)]

private lemma norm_wDiag_pow_four : ‖wDiag‖ ^ 4 = 8 := by
  have hrt : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hrt4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 4 := by norm_num
  rw [norm_pow_four_ell4, wDiag_apply_zero, wDiag_apply_one, hrt, hrt4]
  norm_num

private lemma norm_wDiag_sq : ‖wDiag‖ ^ 2 = 2 * Real.sqrt 2 := by
  have hsq : (‖wDiag‖ ^ 2) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    have h4 := norm_wDiag_pow_four
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 8 := by norm_num
    linarith
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith [sq_nonneg (‖wDiag‖ ^ 2 - 2 * Real.sqrt 2), sq_nonneg ‖wDiag‖]

private lemma ell4Space_not_parallelogram :
    ∃ x y : Ell4Space, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine ⟨e0, e1, ?_⟩
  have hadd4 : ‖e0 + e1‖ ^ 4 = 2 := by
    rw [norm_pow_four_ell4, PiLp.add_apply, PiLp.add_apply,
      e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one]
    norm_num
  have hsub4 : ‖e0 - e1‖ ^ 4 = 2 := by
    rw [norm_pow_four_ell4, PiLp.sub_apply, PiLp.sub_apply,
      e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one]
    norm_num
  have hadd2 : ‖e0 + e1‖ ^ 2 = Real.sqrt 2 := by
    have hsq : (‖e0 + e1‖ ^ 2) ^ 2 = 2 := by linarith
    have h := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (sq_nonneg _)] using h
  have hsub2 : ‖e0 - e1‖ ^ 2 = Real.sqrt 2 := by
    have hsq : (‖e0 - e1‖ ^ 2) ^ 2 = 2 := by linarith
    have h := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (sq_nonneg _)] using h
  intro heq
  rw [norm_e0, norm_e1, hadd2, hsub2] at heq
  have hrt : Real.sqrt 2 = 2 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 4 := by rw [hrt]; norm_num
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

private local instance instUniformConvexEll4 : UniformConvexSpace Ell4Space :=
  uniformConvexSpace_ell4Space

private local instance instUniformSmoothEll4 : IsUniformlySmooth Ell4Space :=
  isUniformlySmooth_ell4Space

private local instance instUniformSmoothComplex : IsUniformlySmooth ℂ :=
  InnerProductSpace.isUniformlySmooth_of_rclike ℂ

private def ell4Embed : Ell4Space →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun u := ![0, u 0, u 0 + u 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_add_add_comm]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [mul_add]

private lemma ell4Embed_injective : Function.Injective ell4Embed := by
  intro u v huv
  have h1 : u 0 = v 0 := by
    have := congrFun huv 1
    simpa [ell4Embed] using this
  have h2 : u 0 + u 1 = v 0 + v 1 := by
    have := congrFun huv 2
    simpa [ell4Embed] using this
  ext i
  fin_cases i
  · exact h1
  · exact add_left_cancel (h1 ▸ h2)

private def ell4FunctionBanach : FunctionBanachSpace ℂ Ell4Space (Fin 3) ℂ where
  coeLM := ell4Embed
  coeLM_injective := ell4Embed_injective

private def ell4RKBS : RKBS ℂ Ell4Space (Fin 3) ℂ where
  toFunctionBanachSpace := ell4FunctionBanach
  continuous_eval z := by
    have hc0 : Continuous (fun u : Ell4Space ↦ u 0) :=
      PiLp.continuous_apply 4 (fun _ : Fin 2 ↦ ℂ) 0
    have hc1 : Continuous (fun u : Ell4Space ↦ u 1) :=
      PiLp.continuous_apply 4 (fun _ : Fin 2 ↦ ℂ) 1
    simp_rw [FunctionBanachSpace.evalAt_def]
    fin_cases z
    · change Continuous (fun _ : Ell4Space ↦ (0 : ℂ))
      exact continuous_const
    · change Continuous (fun u : Ell4Space ↦ u 0)
      exact hc0
    · change Continuous (fun u : Ell4Space ↦ u 0 + u 1)
      exact Continuous.add hc0 hc1

private noncomputable def ell4RRKBS : RRKBS ℂ Ell4Space (Fin 3) ℂ :=
  ell4RKBS.toRRKBS

/-- Standing-hypothesis non-vacuity for Definition 2.2 (`main.tex:171-177`) and Theorem 2.5
(`main.tex:196-201`): there exists a concrete non-Hilbert complex RKBS/RRKBS
(`PiLp 4 (Fin 2 → ℂ)` embedded into `Fin 3 → ℂ`) over the locally compact Hausdorff uniform
Banach space `ℂ`. -/
theorem nonvacuity_rrkbs_nonHilbert :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : NormedSpace ℝ B)
      (_ : IsScalarTower ℝ ℂ B) (_ : CompleteSpace B) (_ : UniformConvexSpace B)
      (_ : IsUniformlySmooth B),
      Nonempty (RKBS ℂ B (Fin 3) ℂ) ∧
        Nonempty (RRKBS ℂ B (Fin 3) ℂ) ∧
        LocallyCompactSpace ℂ ∧
        ∃ x y : B, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  ⟨Ell4Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    instUniformConvexEll4, instUniformSmoothEll4, ⟨ell4RKBS⟩, ⟨ell4RRKBS⟩, inferInstance,
    ell4Space_not_parallelogram⟩

private noncomputable def coord0CLM : StrongDual ℂ Ell4Space where
  toFun u := u 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 4 (fun _ : Fin 2 ↦ ℂ) 0

private noncomputable def coord1CLM : StrongDual ℂ Ell4Space where
  toFun u := u 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 4 (fun _ : Fin 2 ↦ ℂ) 1

private lemma coord0CLM_apply (u : Ell4Space) : coord0CLM u = u 0 := rfl

private lemma coord1CLM_apply (u : Ell4Space) : coord1CLM u = u 1 := rfl

private lemma norm_coord0_le (u : Ell4Space) : ‖u 0‖ ≤ ‖u‖ := by
  have h4 : ‖u 0‖ ^ 4 ≤ ‖u‖ ^ 4 := by
    rw [norm_pow_four_ell4]
    linarith [pow_nonneg (norm_nonneg (u 1)) 4]
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (norm_nonneg u) (by norm_num : 4 ≠ 0)
  linarith

private lemma norm_coord1_le (u : Ell4Space) : ‖u 1‖ ≤ ‖u‖ := by
  have h4 : ‖u 1‖ ^ 4 ≤ ‖u‖ ^ 4 := by
    rw [norm_pow_four_ell4]
    linarith [pow_nonneg (norm_nonneg (u 0)) 4]
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (norm_nonneg u) (by norm_num : 4 ≠ 0)
  linarith

private lemma dualityMap_e0 : dualityMap ℂ e0 = coord0CLM := by
  symm
  apply eq_dualityMap_of_mem_dualitySet
  rw [TauCeti.mem_dualitySet_iff]
  refine ⟨?_, ?_⟩
  · rw [coord0CLM_apply, e0_apply_zero, norm_e0]
    norm_num
  · apply le_antisymm
    · rw [norm_e0]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
        simpa [coord0CLM_apply] using norm_coord0_le u
    · have h := ContinuousLinearMap.le_opNorm coord0CLM e0
      rw [coord0CLM_apply, e0_apply_zero, norm_e0] at h
      simpa [norm_e0] using h

private lemma dualityMap_e1 : dualityMap ℂ e1 = coord1CLM := by
  symm
  apply eq_dualityMap_of_mem_dualitySet
  rw [TauCeti.mem_dualitySet_iff]
  refine ⟨?_, ?_⟩
  · rw [coord1CLM_apply, e1_apply_one, norm_e1]
    norm_num
  · apply le_antisymm
    · rw [norm_e1]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
        simpa [coord1CLM_apply] using norm_coord1_le u
    · have h := ContinuousLinearMap.le_opNorm coord1CLM e1
      rw [coord1CLM_apply, e1_apply_one, norm_e1] at h
      simpa [norm_e1] using h

private lemma dualityMap_wDiag : dualityMap ℂ wDiag = coord0CLM + coord1CLM := by
  symm
  apply eq_dualityMap_of_mem_dualitySet
  rw [TauCeti.mem_dualitySet_iff]
  refine ⟨?_, ?_⟩
  · have hval : (coord0CLM + coord1CLM) wDiag = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [add_apply, coord0CLM_apply, coord1CLM_apply, wDiag_apply_zero, wDiag_apply_one]
      push_cast
      ring
    rw [hval, ← norm_wDiag_sq]
    push_cast
    rfl
  · apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg wDiag) fun u ↦ ?_
      have h4 : ‖(coord0CLM + coord1CLM) u‖ ^ 4 ≤ (‖wDiag‖ * ‖u‖) ^ 4 := by
        have htri : ‖(coord0CLM + coord1CLM) u‖ ≤ ‖u 0‖ + ‖u 1‖ := by
          simpa [coord0CLM_apply, coord1CLM_apply] using norm_add_le (u 0) (u 1)
        have hpow1 : ‖(coord0CLM + coord1CLM) u‖ ^ 4 ≤ (‖u 0‖ + ‖u 1‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 4
        have hpow2 : (‖u 0‖ + ‖u 1‖) ^ 4 ≤ 8 * (‖u 0‖ ^ 4 + ‖u 1‖ ^ 4) := by
          set a := ‖u 0‖
          set b := ‖u 1‖
          have ha : 0 ≤ a := norm_nonneg _
          have hb : 0 ≤ b := norm_nonneg _
          have hfac : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
              (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by ring
          have hnn : 0 ≤ (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by positivity
          linarith
        rw [mul_pow, norm_wDiag_pow_four, norm_pow_four_ell4 u]
        linarith
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    · have h := ContinuousLinearMap.le_opNorm (coord0CLM + coord1CLM) wDiag
      have hval : ‖(coord0CLM + coord1CLM) wDiag‖ = ‖wDiag‖ ^ 2 := by
        have hv : (coord0CLM + coord1CLM) wDiag = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
          simp only [add_apply, coord0CLM_apply, coord1CLM_apply, wDiag_apply_zero, wDiag_apply_one]
          push_cast
          ring
        rw [hv, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_wDiag_sq]
      rw [hval] at h
      have hwpos : 0 < ‖wDiag‖ := by
        by_contra hle
        push Not at hle
        have h0 : ‖wDiag‖ = 0 := le_antisymm hle (norm_nonneg _)
        have h8 := norm_wDiag_pow_four
        rw [h0] at h8
        norm_num at h8
      nlinarith

private lemma dualityMap_one_complex : dualityMap ℂ (1 : ℂ) = ContinuousLinearMap.id ℂ ℂ := by
  symm
  apply eq_dualityMap_of_mem_dualitySet
  rw [TauCeti.mem_dualitySet_iff]
  simp

/-- Refutation of Theorem 2.4 (`main.tex:190-195`), uniqueness part: in *every* RRKBS `h`,
both the eq. (2.3) difference-evaluation family `ζ_{x,y}` and the semi-inner-product relative
reproducing kernel `M_{x,y}` are unique (refuting "the function is not necessarily unique in
these spaces"). -/
theorem refutation_theorem_2_4_uniqueness
    {𝕜 X Λ B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedSpace ℝ Λ] [IsScalarTower ℝ 𝕜 Λ]
    [CompleteSpace Λ] [UniformConvexSpace Λ] [IsUniformlySmooth Λ]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [UniformConvexSpace B] [IsUniformlySmooth B]
    (h : RRKBS 𝕜 B X Λ) :
    (∃! ζ : X → X → (B →L[𝕜] Λ),
      ∀ (x y : X) (f : B), ζ x y f = h.evalAt f y - h.evalAt f x) ∧
    (∃! M : X → X → Λ → B, h.IsSemiInnerRelativeKernel M) :=
  ⟨⟨h.diffEval, fun x y f ↦ h.diffEval_apply x y f, fun _ζ hζ ↦
      rrkbs_diffEval_unique h hζ (fun x y f ↦ h.diffEval_apply x y f)⟩,
    rrkbs_existsUnique_semiInnerRelativeKernel h⟩

/-- Refutation of Theorem 2.4 (`main.tex:190-195`), additivity part: there exists a concrete
non-Hilbert complex RRKBS `B` of functions `Fin 3 → ℂ` over the locally compact Hausdorff
uniform Banach space `Λ = ℂ` (namely `PiLp 4 (Fin 2 → ℂ)` embedded via
`u ↦ ![0, u 0, u 0 + u 1]`) whose unique semi-inner-product relative reproducing kernel `M`
violates cocycle additivity: `M 0 1 1 + M 1 2 1 ≠ M 0 2 1`. -/
theorem refutation_theorem_2_4_nonadditivity :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : NormedSpace ℝ B)
      (_ : IsScalarTower ℝ ℂ B) (_ : CompleteSpace B) (_ : UniformConvexSpace B)
      (_ : IsUniformlySmooth B) (h : RRKBS ℂ B (Fin 3) ℂ),
      (∃ x y : B, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ∧
      ∀ M : Fin 3 → Fin 3 → ℂ → B,
        h.IsSemiInnerRelativeKernel M →
        M 0 1 1 + M 1 2 1 ≠ M 0 2 1 := by
  refine ⟨Ell4Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    instUniformConvexEll4, instUniformSmoothEll4, ell4RRKBS, ell4Space_not_parallelogram, ?_⟩
  intro M hM
  rw [ell4RRKBS.isSemiInnerRelativeKernel_iff_dualityMap] at hM
  have hd01 : (dualityMap ℂ (1 : ℂ)).comp (ell4RRKBS.diffEval 0 1) = coord0CLM := by
    ext u
    rw [comp_apply, dualityMap_one_complex, id_apply, RRKBS.diffEval_apply, coord0CLM_apply]
    simp only [ell4RRKBS, RKBS.toRRKBS_evalAt]
    simp only [FunctionBanachSpace.evalAt_def]
    change ell4Embed u 1 - ell4Embed u 0 = u 0
    simp [ell4Embed]
  have hd12 : (dualityMap ℂ (1 : ℂ)).comp (ell4RRKBS.diffEval 1 2) = coord1CLM := by
    ext u
    rw [comp_apply, dualityMap_one_complex, id_apply, RRKBS.diffEval_apply, coord1CLM_apply]
    simp only [ell4RRKBS, RKBS.toRRKBS_evalAt]
    simp only [FunctionBanachSpace.evalAt_def]
    change ell4Embed u 2 - ell4Embed u 1 = u 1
    simp [ell4Embed]
  have hd02 : (dualityMap ℂ (1 : ℂ)).comp (ell4RRKBS.diffEval 0 2) =
      coord0CLM + coord1CLM := by
    ext u
    rw [comp_apply, dualityMap_one_complex, id_apply, RRKBS.diffEval_apply,
      add_apply, coord0CLM_apply, coord1CLM_apply]
    simp only [ell4RRKBS, RKBS.toRRKBS_evalAt]
    simp only [FunctionBanachSpace.evalAt_def]
    change ell4Embed u 2 - ell4Embed u 0 = u 0 + u 1
    simp [ell4Embed]
  have hM01 : M 0 1 1 = e0 := by
    apply dualityMap_injective (𝕜 := ℂ)
    rw [hM 0 1 1, hd01, dualityMap_e0]
  have hM12 : M 1 2 1 = e1 := by
    apply dualityMap_injective (𝕜 := ℂ)
    rw [hM 1 2 1, hd12, dualityMap_e1]
  have hM02 : M 0 2 1 = wDiag := by
    apply dualityMap_injective (𝕜 := ℂ)
    rw [hM 0 2 1, hd02, dualityMap_wDiag]
  rw [hM01, hM12, hM02]
  intro heq
  have h0 := congrArg (fun u : Ell4Space ↦ (u 0).re) heq
  rw [PiLp.add_apply, e0_apply_zero, e1_apply_zero, wDiag_apply_zero, add_zero,
    Complex.one_re, Complex.ofReal_re] at h0
  have hsq : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := by rw [h0]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_1601_01292
