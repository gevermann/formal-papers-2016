module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1608_00208.ScalingFunction

import PaperLib.Analysis.Fourier.PaleyWienerEntire
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Entire Exponential-Type Bounds and Compact Support of the Scaling Function

Formalization of Section 8 (and the corresponding Appendix proofs) of Xingde Dai,
*Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`), together with the Example 1 witness clarifying the Section 8 spectral
contraction rate.

## Main declarations

* `Papers.arxiv_1608_00208.coeFn_fourierL2_scalingPhi`,
  `Papers.arxiv_1608_00208.scalingGComplex_zero`,
  `Papers.arxiv_1608_00208.scalingG_zero`,
  `Papers.arxiv_1608_00208.exists_β_gt_one_norm_inv_pow_le`
* `Papers.arxiv_1608_00208.example1MatA`, `Papers.arxiv_1608_00208.example1MatA_apply`,
  `Papers.arxiv_1608_00208.det_example1MatA`,
  `Papers.arxiv_1608_00208.isExpansive_example1MatA`,
  `Papers.arxiv_1608_00208.inv_transpose_opNorm_gt_one_example1MatA`
* `Papers.arxiv_1608_00208.norm_filterM0_inv_pow_sub_one_le_of_isBounded`,
  `Papers.arxiv_1608_00208.norm_filterM0_inv_pow_succ_sub_one_le_of_isBounded`,
  `Papers.arxiv_1608_00208.tendstoUniformlyOn_partialProd_scalingGComplex`,
  `Papers.arxiv_1608_00208.differentiable_scalingGComplex_of_isExpansive`
* `Papers.arxiv_1608_00208.norm_exp_neg_I_sub_one_le`, `Papers.arxiv_1608_00208.imVec`,
  `Papers.arxiv_1608_00208.norm_filterM0_inv_pow_le`,
  `Papers.arxiv_1608_00208.norm_scalingGComplex_le_paleyWiener`
* `Papers.arxiv_1608_00208.exists_radius_ae_eq_zero_scalingPhi`,
  `Papers.arxiv_1608_00208.scalingSupportRadius`,
  `Papers.arxiv_1608_00208.ae_eq_zero_of_lt_norm_scalingPhi`,
  `Papers.arxiv_1608_00208.compactScalingPhi`,
  `Papers.arxiv_1608_00208.hasCompactSupport_compactScalingPhi`,
  `Papers.arxiv_1608_00208.measurable_compactScalingPhi`,
  `Papers.arxiv_1608_00208.compactScalingPhi_ae_eq_scalingPhi`,
  `Papers.arxiv_1608_00208.tsupport_compactScalingPhi_subset_closedBall`,
  `Papers.arxiv_1608_00208.exists_compactSupport_ae_eq_scalingPhi`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 8 (`\label{lem:gconverge}`, `\label{prop:entire}`, `\label{eq:E}`, `\label{lem:ineq}`,
  `\label{eq:ineqcpt}`, `\label{prop:compactsupport}`) and the corresponding Appendix proofs
  (lines 1259–1356 and 2364–2530).
* Section 11, Example 1 (line 1837): `example1MatA` witness for the Section 8 operator-norm note.

## Formalization notes

* Section 8 (line 1284 of `main.tex`) writes `\beta = \|(A^\tau)^{-1}\|^{-1}` and states that
  `\beta > 1` holds because `A` is expansive, where `\|\cdot\|` is the Euclidean operator norm on
  `\mathbb{C}^d`. This fails in general (`example1MatA` from Section 11, Example 1 is expansive
  with determinant `2`, yet `\|(A^\tau)^{-1}\| > 1` so `\|(A^\tau)^{-1}\|^{-1} < 1`). Replacing
  this single-step operator norm by the spectral-radius contraction bound
  `\|(A^\tau)^{-j}\| \le C / \beta^j` (`\beta > 1`, `exists_β_gt_one_norm_inv_pow_le`) restores
  every subsequent estimate in Section 8.
* Section 8 (line 1334 of `main.tex`) omits the square on `|z|` in the final term of the
  quadratic estimate (`b^2 + a^2 = |z|` in place of `|z|^2`), and line 1312 starts the infinite
  product index at `j = 0` rather than `j = 1`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate FourierTransform InnerProductSpace Matrix

namespace Papers.arxiv_1608_00208

/-! ### 1. Bridges and Spectral Contraction -/

section BridgesAndContraction

variable {d : ℕ}

/-- Almost-everywhere Fourier identity `𝓕 φ = g` for the `L²` scaling function `scalingPhi`. -/
theorem coeFn_fourierL2_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    (⇑(fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      scalingG A h := by
  rw [fourierL2_scalingPhi]
  exact (memLp_scalingG hAexp hAdet hpart hlaw).coeFn_toLp

/-- Value of `scalingGComplex` at the origin when `∑' n, h n = √2`. -/
theorem scalingGComplex_zero {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hsum : (∑' n : Fin d → ℤ, h n) = (Real.sqrt 2 : ℂ)) :
    scalingGComplex A h 0 = ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ := by
  change ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
      ∏' j : ℕ, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ 0) = _
  simp only [Matrix.mulVec_zero, filterM0_zero hsum, tprod_one, mul_one]

/-- Value of `scalingG` at the origin for a finite Lawton solution. -/
theorem scalingG_zero {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hlaw : IsFiniteLawtonSolution A h) :
    scalingG A h 0 = ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ := by
  change scalingGComplex A h (realToComplexVec 0) = _
  rw [realToComplexVec_zero]
  exact scalingGComplex_zero hlaw.sum_eq_sqrt_two

/-- Spectral contraction bound in `1 / β ^ j` form for `(Aᵀ)⁻¹ ^ j` when `A` is expansive. -/
theorem exists_β_gt_one_norm_inv_pow_le {A : Matrix (Fin d) (Fin d) ℤ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) :
    ∃ (C β : ℝ), 0 < C ∧ 1 < β ∧
      ∀ j : ℕ, ‖matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹ ^ j)‖ ≤ C / β ^ j := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]
    exact (isExpansive_transpose_iff _).mpr hAexp
  obtain ⟨C, r, hC, hr0, hr1, hbound⟩ := exists_norm_inv_pow_le_of_isExpansive hATexp
  let r' : ℝ := max r (1 / 2)
  have hr'_pos : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 2))
  have hr'_lt : r' < 1 := max_lt hr1 (by norm_num)
  let β : ℝ := r'⁻¹
  refine ⟨C, β, hC, one_lt_inv₀ hr'_pos |>.mpr hr'_lt, fun j ↦ ?_⟩
  have hpow : r ^ j ≤ r' ^ j := pow_le_pow_left₀ hr0 (le_max_left r (1 / 2)) j
  have hinv : r' ^ j = (β ^ j)⁻¹ := by simp only [β, inv_pow, inv_inv]
  calc ‖matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹ ^ j)‖
      ≤ C * r ^ j := hbound j
    _ ≤ C * r' ^ j := mul_le_mul_of_nonneg_left hpow hC.le
    _ = C / β ^ j := by rw [hinv, div_eq_mul_inv]

end BridgesAndContraction

/-! ### 2. Section 8 Operator-Norm Erratum Witness (`example1MatA`) -/

section ErratumWitness

/-- The `3 × 3` expansive integer matrix `A` used to contrast operator norm and spectral radius. -/
def example1MatA : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 2
    | 0, 2 => -1
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Entry evaluation for `example1MatA`. -/
@[simp, grind =]
theorem example1MatA_apply (i j : Fin 3) :
    example1MatA i j = match i, j with
      | 0, 1 => 2
      | 0, 2 => -1
      | 1, 2 => 1
      | 2, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- `example1MatA` has determinant `2`. -/
theorem det_example1MatA : example1MatA.det = 2 := by
  rw [Matrix.det_fin_three]
  decide

/-- `example1MatA` is expansive: every complex eigenvalue satisfies `μ ^ 3 = 2`, so `‖μ‖ > 1`. -/
theorem isExpansive_example1MatA : (example1MatA.map (Int.castRingHom ℝ)).IsExpansive := by
  rw [Matrix.isExpansive_iff]
  intro μ hμ
  rw [Polynomial.IsRoot, Matrix.eval_charpoly,
    show Matrix.scalar (Fin 3) μ = μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]] at hμ
  have hdet : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      ((example1MatA.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ))).det = μ ^ 3 - 2 := by
    rw [Matrix.det_fin_three]
    simp [example1MatA_apply]
    ring
  rw [hdet] at hμ
  have hnorm3 : ‖μ‖ ^ 3 = 2 := by
    simpa [norm_pow] using congrArg (‖·‖) (sub_eq_zero.mp hμ)
  by_contra hle
  have hpow_le : ‖μ‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg μ) (le_of_not_gt hle)
  linarith

/-- Witness showing that `‖(example1MatAᵀ)⁻¹‖ > 1` (so `‖(example1MatAᵀ)⁻¹‖⁻¹ < 1`) in both
the real Euclidean operator norm and the complex Euclidean operator norm, even though `example1MatA`
is expansive with determinant `2`. -/
theorem inv_transpose_opNorm_gt_one_example1MatA :
    1 < ‖matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹)‖ ∧
      (‖matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹)‖)⁻¹ < 1 ∧
      1 < ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        ((example1MatAᵀ.map (Int.castRingHom ℂ))⁻¹)‖ := by
  have hdetZ : example1MatAᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, det_example1MatA]
    norm_num
  have hdetR : (example1MatAᵀ.map (Int.castRingHom ℝ)).det ≠ 0 :=
    det_map_intCast_ne_zero.mpr hdetZ
  have hdetC : (example1MatAᵀ.map (Int.castRingHom ℂ)).det ≠ 0 := by
    have h := RingHom.map_det (Int.castRingHom ℂ) example1MatAᵀ
    rw [RingHom.mapMatrix_apply] at h
    rw [← h]
    exact Int.cast_ne_zero.mpr hdetZ
  let e₀R : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0)
  let v₀R : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ match i with | 0 => (-1 / 2 : ℝ) | 1 => -1 / 2 | 2 => 1)
  have he₀R_norm : ‖e₀R‖ = 1 := by
    have hsq : ‖e₀R‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀R]
    nlinarith [norm_nonneg e₀R]
  have hv₀R_norm_gt : 1 < ‖v₀R‖ := by
    have hsq : ‖v₀R‖ ^ 2 = 3 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v₀R, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg v₀R]
  have hmulR : matLin (example1MatAᵀ.map (Int.castRingHom ℝ)) v₀R = e₀R := by
    ext i
    fin_cases i <;>
      simp [matLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v₀R, e₀R,
        example1MatA_apply]; norm_num
  have hinvR : matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹) e₀R = v₀R := by
    rw [← hmulR, ← matLin_mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetR),
      matLin_one, ContinuousLinearMap.id_apply]
  have hopR : 1 < ‖matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹)‖ := by
    have hle := (matLin ((example1MatAᵀ.map (Int.castRingHom ℝ))⁻¹)).le_opNorm e₀R
    rw [hinvR, he₀R_norm, mul_one] at hle
    exact lt_of_lt_of_le hv₀R_norm_gt hle
  let e₀C : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ (e₀R i : ℂ))
  let v₀C : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ (v₀R i : ℂ))
  have he₀C_norm : ‖e₀C‖ = 1 := by
    have hsq : ‖e₀C‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀C, e₀R]
    nlinarith [norm_nonneg e₀C]
  have hv₀C_norm_gt : 1 < ‖v₀C‖ := by
    have hsq : ‖v₀C‖ ^ 2 = 3 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v₀C, v₀R, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg v₀C]
  have hmulC : (example1MatAᵀ.map (Int.castRingHom ℂ)) *ᵥ v₀C.ofLp = e₀C.ofLp := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v₀C, v₀R, e₀C, e₀R,
        example1MatA_apply]; norm_num
  have hinvC : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      ((example1MatAᵀ.map (Int.castRingHom ℂ))⁻¹) e₀C = v₀C := by
    have hvec : ((example1MatAᵀ.map (Int.castRingHom ℂ))⁻¹) *ᵥ e₀C.ofLp = v₀C.ofLp := by
      rw [← hmulC, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetC), Matrix.one_mulVec]
    ext i
    simpa [Matrix.ofLp_toEuclideanCLM] using congrArg (fun u : Fin 3 → ℂ ↦ u i) hvec
  have hopC : 1 < ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      ((example1MatAᵀ.map (Int.castRingHom ℂ))⁻¹)‖ := by
    have hle := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      ((example1MatAᵀ.map (Int.castRingHom ℂ))⁻¹)).le_opNorm e₀C
    rw [hinvC, he₀C_norm, mul_one] at hle
    exact lt_of_lt_of_le hv₀C_norm_gt hle
  exact ⟨hopR, inv_lt_one_of_one_lt₀ hopR, hopC⟩

end ErratumWitness

/-! ### 3. Uniform Convergence and Entireness of `scalingGComplex` (Section 8) -/

section ConvergenceAndEntire

variable {d : ℕ}

private lemma matrix_map_pow_ofReal (B : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, (B ^ k).map (algebraMap ℝ ℂ) = (B.map (algebraMap ℝ ℂ)) ^ k :=
  Nat.rec (by simp [Matrix.map_one]) fun _ ih ↦ by
    rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul

private lemma map_intCast_transpose_inv_eq {A : Matrix (Fin d) (Fin d) ℤ}
    (hdet : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0) :
    (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = ((Aᵀ.map (Int.castRingHom ℝ))⁻¹).map (algebraMap ℝ ℂ) := by
  have hmap : Aᵀ.map (Int.castRingHom ℂ) =
      (Aᵀ.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by ext i j; simp
  exact Matrix.inv_eq_right_inv (by
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.map_one _ (map_zero _) (map_one _)])

private lemma norm_inv_pow_mulVec_le {M : Matrix (Fin d) (Fin d) ℝ}
    {C β : ℝ} (hC : 0 ≤ C) (_hβ : 1 < β)
    (hbound : ∀ j : ℕ, ‖matLin (M ^ j)‖ ≤ C / β ^ j)
    (j : ℕ) (z : Fin d → ℂ) :
    ‖((M ^ j).map (algebraMap ℝ ℂ)) *ᵥ z‖ ≤ (d : ℝ) * C * ‖z‖ / β ^ j := by
  have hβj : 0 ≤ β ^ j := pow_nonneg (by positivity : 0 ≤ β) j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  calc ‖∑ k : Fin d, (((M ^ j) i k : ℝ) : ℂ) * z k‖
      ≤ ∑ k : Fin d, ‖(((M ^ j) i k : ℝ) : ℂ) * z k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, (C / β ^ j) * ‖z‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Complex.norm_real]
        let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
        have hek : ‖ek‖ ≤ 1 := by
          have hsq : ‖ek‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [ek, Real.norm_eq_abs, sq_abs, Pi.single_apply]
            calc ∑ m : Fin d, (if m = k then (1 : ℝ) else 0) ^ 2
                = ∑ m : Fin d, (if m = k then (1 : ℝ) else 0) :=
                  Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> norm_num
              _ = 1 := by simp
          by_contra hlt
          exact absurd hsq (ne_of_gt (by nlinarith [norm_nonneg ek, not_le.mp hlt]))
        have hlin : ‖matLin (M ^ j) ek‖ ≤ C / β ^ j :=
          ((matLin (M ^ j)).le_opNorm ek).trans
            ((mul_le_of_le_one_right (norm_nonneg _) hek).trans (hbound j))
        have hent : |(M ^ j) i k| ≤ C / β ^ j :=
          (show |(M ^ j) i k| = |(matLin (M ^ j) ek) i| by
            simp [ek, matLin_apply, Matrix.mulVec, dotProduct]) ▸
          (PiLp.norm_apply_le _ i).trans hlin
        exact mul_le_mul hent (norm_le_pi_norm z k) (norm_nonneg _) (div_nonneg hC hβj)
    _ = (d : ℝ) * C * ‖z‖ / β ^ j := by simp; ring

private lemma norm_cexp_sub_one_le_of_norm_le {x : ℂ} {M : ℝ} (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) :
    ‖Complex.exp x - 1‖ ≤ (Real.exp M + 1) * ‖x‖ := by
  by_cases hx1 : ‖x‖ ≤ 1
  · have h2 : (2 : ℝ) ≤ Real.exp M + 1 := by linarith [Real.one_le_exp hM]
    exact (Complex.norm_exp_sub_one_le hx1).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  · have hexp : ‖Complex.exp x - 1‖ ≤ Real.exp M + 1 := by
      calc ‖Complex.exp x - 1‖ ≤ ‖Complex.exp x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp x.re + 1 := by rw [Complex.norm_exp, norm_one]
        _ ≤ Real.exp ‖x‖ + 1 := by gcongr; exact Complex.re_le_norm x
        _ ≤ Real.exp M + 1 := by gcongr
    exact hexp.trans (le_mul_of_one_le_right (by positivity) (lt_of_not_ge hx1).le)

/-- **Uniform exponential decay on bounded sets**: there exists `β > 1` depending only on `A`
such that on every bounded `Ω : Set (Fin d → ℂ)`, `‖m₀(((Aᵀ)⁻¹)^j z) - 1‖ ≤ CΩ / β ^ j`. -/
theorem norm_filterM0_inv_pow_sub_one_le_of_isBounded {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ β > 1, ∀ (Ω : Set (Fin d → ℂ)), Bornology.IsBounded Ω →
      ∃ CΩ > 0, ∀ j : ℕ, ∀ z ∈ Ω,
        ‖filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ j) *ᵥ z) - 1‖ ≤ CΩ / β ^ j := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]
    exact (isExpansive_transpose_iff _).mpr hAexp
  obtain ⟨CA, β, hCA, hβ, hbound⟩ := exists_β_gt_one_norm_inv_pow_le hAexp
  refine ⟨β, hβ, fun Ω hΩ ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hzR : ∀ z ∈ Ω, ‖z‖ ≤ R := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left R₀ 0)
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  let M_bd : ℝ := (d : ℝ) * (N₀ : ℝ) * ((d : ℝ) * CA * R)
  have hM_nn : 0 ≤ M_bd := by positivity
  let CΩ : ℝ :=
    (Real.sqrt 2)⁻¹ * (cubeLattice d N₀).card * (Real.exp M_bd + 1) * M_bd + 1
  refine ⟨CΩ, by positivity, fun j z hz ↦ ?_⟩
  let B : Matrix (Fin d) (Fin d) ℝ := (Aᵀ.map (Int.castRingHom ℝ))⁻¹
  have hBC : (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = B.map (algebraMap ℝ ℂ) :=
    map_intCast_transpose_inv_eq hATexp.det_ne_zero
  let w : Fin d → ℂ := ((B ^ j).map (algebraMap ℝ ℂ)) *ᵥ z
  rw [show ((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ j) *ᵥ z = w by rw [hBC, ← matrix_map_pow_ofReal]]
  have hw_le : ‖w‖ ≤ (d : ℝ) * CA * R / β ^ j :=
    (norm_inv_pow_mulVec_le hCA.le hβ hbound j z).trans (by
      have hβj : 0 < β ^ j := pow_pos (by positivity) j
      gcongr; exact hzR z hz)
  have hsum1 : ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀, h n = 1 := by
    rw [← hcube.tsum_eq_sum, hlaw.sum_eq_sqrt_two]
    exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne')
  rw [filterM0_eq_sum_cubeLattice hcube, ← hsum1, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hterm : ∀ n ∈ cubeLattice d N₀,
      ‖h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i) - h n‖ ≤
        (Real.exp M_bd + 1) * (M_bd / β ^ j) := fun n hn ↦ by
    rw [← mul_sub_one, norm_mul]
    have hζ_le : ‖-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i‖ ≤ M_bd / β ^ j := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      calc ‖∑ i : Fin d, (n i : ℂ) * w i‖
          ≤ ∑ i : Fin d, ‖(n i : ℂ) * w i‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin d, (N₀ : ℝ) * ‖w‖ := Finset.sum_le_sum fun i _ ↦ by
            obtain ⟨h1, h2⟩ := mem_cubeLattice_iff.mp hn i
            rw [norm_mul, Complex.norm_intCast]
            exact mul_le_mul (by exact_mod_cast abs_le.mpr ⟨h1, h2⟩) (norm_le_pi_norm w i)
              (norm_nonneg _) (Nat.cast_nonneg N₀)
        _ = (d : ℝ) * (N₀ : ℝ) * ‖w‖ := by simp; ring
        _ ≤ (d : ℝ) * (N₀ : ℝ) * ((d : ℝ) * CA * R / β ^ j) := by gcongr
        _ = M_bd / β ^ j := by dsimp only [M_bd]; ring
    have hζ_M : ‖-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i‖ ≤ M_bd :=
      hζ_le.trans (div_le_self hM_nn (one_le_pow₀ hβ.le))
    calc ‖h n‖ * ‖Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i) - 1‖
        ≤ 1 * ((Real.exp M_bd + 1) * ‖-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i‖) :=
          mul_le_mul (hlaw.norm_le_one n) (norm_cexp_sub_one_le_of_norm_le hM_nn hζ_M)
            (norm_nonneg _) zero_le_one
      _ ≤ (Real.exp M_bd + 1) * (M_bd / β ^ j) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hζ_le (by positivity)
  calc (Real.sqrt 2)⁻¹ *
        ‖∑ n ∈ cubeLattice d N₀,
          (h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i) - h n)‖
      ≤ (Real.sqrt 2)⁻¹ *
          ∑ n ∈ cubeLattice d N₀,
            ‖h n * Complex.exp (-Complex.I * ∑ i : Fin d, (n i : ℂ) * w i) - h n‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Real.sqrt 2)⁻¹ *
          ∑ _ ∈ cubeLattice d N₀, (Real.exp M_bd + 1) * (M_bd / β ^ j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = ((Real.sqrt 2)⁻¹ * (cubeLattice d N₀).card * (Real.exp M_bd + 1) * M_bd) / β ^ j := by
        simp; ring
    _ ≤ CΩ / β ^ j := by
        have hβj : 0 < β ^ j := pow_pos (by positivity) j
        gcongr; dsimp only [CΩ]; linarith

/-- Shifted-index `(j + 1)` variant of `norm_filterM0_inv_pow_sub_one_le_of_isBounded`. -/
theorem norm_filterM0_inv_pow_succ_sub_one_le_of_isBounded {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ β > 1, ∀ (Ω : Set (Fin d → ℂ)), Bornology.IsBounded Ω →
      ∃ CΩ > 0, ∀ j : ℕ, ∀ z ∈ Ω,
        ‖filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z) - 1‖ ≤
          CΩ / β ^ (j + 1) := by
  obtain ⟨β, hβ, hmain⟩ := norm_filterM0_inv_pow_sub_one_le_of_isBounded hAexp hlaw
  refine ⟨β, hβ, fun Ω hΩ ↦ ?_⟩
  obtain ⟨CΩ, hCΩ, hbd⟩ := hmain Ω hΩ
  exact ⟨CΩ, hCΩ, fun j z hz ↦ hbd (j + 1) z hz⟩

/-- Uniform convergence on every bounded set `Ω ⊆ ℂ^d` of the finite partial products defining
`scalingGComplex`. -/
theorem tendstoUniformlyOn_partialProd_scalingGComplex {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) {Ω : Set (Fin d → ℂ)} (hΩ : Bornology.IsBounded Ω) :
    TendstoUniformlyOn
      (fun J z ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∏ j ∈ Finset.range J, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z))
      (scalingGComplex A h) atTop Ω := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  let K : Set (Fin d → ℂ) := Metric.closedBall 0 R
  obtain ⟨β, hβ, hmain⟩ := norm_filterM0_inv_pow_succ_sub_one_le_of_isBounded hAexp hlaw
  obtain ⟨CK, _, hbd⟩ := hmain K isBounded_closedBall
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  let f : ℕ → (Fin d → ℂ) → ℂ :=
    fun j z ↦ filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z) - 1
  have hu : Summable fun j : ℕ ↦ (CK / β) * (β⁻¹) ^ j :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hβ)).mul_left (CK / β)
  have hev : ∀ᶠ j in atTop, ∀ z ∈ K, ‖f j z‖ ≤ (CK / β) * (β⁻¹) ^ j :=
    Eventually.of_forall fun j z hz ↦ by
      have h1 := hbd j z hz
      have heq : CK / β ^ (j + 1) = (CK / β) * (β⁻¹) ^ j := by
        rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_inv]
      rwa [heq] at h1
  have hprod := hu.hasProdUniformlyOn_nat_one_add (isCompact_closedBall 0 R) hev fun j ↦
    ((continuous_filterM0 hcube).comp (Matrix.mulVecLin
      ((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1))).toContinuousLinearMap.continuous
      |>.sub continuous_const).continuousOn
  let c : ℂ := ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
  have hunif_prod : TendstoUniformlyOn
      (fun J z ↦ ∏ j ∈ Finset.range J,
        filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z))
      (fun z ↦ ∏' j : ℕ, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z))
      atTop Ω := by
    have h1 := hprod.tendstoUniformlyOn_finsetRange.mono hR
    refine (h1.congr (Eventually.of_forall fun J z _ ↦ ?_)).congr_right fun z _ ↦ ?_
    · exact Finset.prod_congr rfl fun j _ ↦ by simp only [f, add_sub_cancel]
    · exact tprod_congr fun j ↦ by simp only [f, add_sub_cancel]
  exact (((c • ContinuousLinearMap.id ℂ ℂ).uniformContinuous.comp_tendstoUniformlyOn
    hunif_prod).congr (Eventually.of_forall fun _ _ _ ↦ rfl)).congr_right fun _ _ ↦ rfl

/-- `scalingGComplex A h` is an entire function on `ℂ^d`. -/
theorem differentiable_scalingGComplex_of_isExpansive {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) : Differentiable ℂ (scalingGComplex A h) :=
  differentiable_scalingGComplex hAexp hlaw

end ConvergenceAndEntire

/-! ### 4. Exponential-Type Growth Bounds (Section 8) -/

section ExponentialTypeBounds

variable {d : ℕ}

/-- Lower-half-plane exponential bound `‖exp(-i z) - 1‖ ≤ min 2 ‖z‖` for `z.im ≤ 0`. -/
theorem norm_exp_neg_I_sub_one_le (z : ℂ) (hz : z.im ≤ 0) :
    ‖Complex.exp (-Complex.I * z) - 1‖ ≤ min 2 ‖z‖ := by
  refine le_min ?_ ?_
  · have hexp_le : ‖Complex.exp (-Complex.I * z)‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-Complex.I * z).re = z.im by simp [Complex.mul_re]]
      exact Real.exp_le_one_iff.mpr hz
    calc ‖Complex.exp (-Complex.I * z) - 1‖ ≤ ‖Complex.exp (-Complex.I * z)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hre : (Complex.exp (-Complex.I * z) - 1).re = Real.exp z.im * Real.cos z.re - 1 := by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_re]; simp [Complex.mul_re, Complex.mul_im]
    have him : (Complex.exp (-Complex.I * z) - 1).im = -Real.exp z.im * Real.sin z.re := by
      rw [Complex.sub_im, Complex.one_im, Complex.exp_im]; simp [Complex.mul_re, Complex.mul_im]
    have hcos : Real.cos z.re = 1 - 2 * Real.sin (z.re / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (z.re / 2)
      rw [show 2 * (z.re / 2) = z.re by ring, Real.cos_sq' (z.re / 2)] at h2
      linarith
    have hsq_exp : ‖Complex.exp (-Complex.I * z) - 1‖ ^ 2 =
        (Real.exp z.im - 1) ^ 2 + 4 * Real.exp z.im * (Real.sin (z.re / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      calc (Real.exp z.im * Real.cos z.re - 1) * (Real.exp z.im * Real.cos z.re - 1) +
            (-Real.exp z.im * Real.sin z.re) * (-Real.exp z.im * Real.sin z.re)
          = Real.exp z.im ^ 2 * (Real.sin z.re ^ 2 + Real.cos z.re ^ 2) -
              2 * Real.exp z.im * Real.cos z.re + 1 := by ring
        _ = Real.exp z.im ^ 2 * 1 -
              2 * Real.exp z.im * (1 - 2 * Real.sin (z.re / 2) ^ 2) + 1 := by
            rw [Real.sin_sq_add_cos_sq z.re, hcos]
        _ = (Real.exp z.im - 1) ^ 2 + 4 * Real.exp z.im * (Real.sin (z.re / 2)) ^ 2 := by ring
    have hb1 : (Real.exp z.im - 1) ^ 2 ≤ z.im ^ 2 := by
      have h1 : 1 + z.im ≤ Real.exp z.im := by linarith [Real.add_one_le_exp z.im]
      have h2 : Real.exp z.im ≤ 1 := Real.exp_le_one_iff.mpr hz
      nlinarith
    have ha1 : 4 * Real.exp z.im * (Real.sin (z.re / 2)) ^ 2 ≤ z.re ^ 2 := by
      have hexp1 : Real.exp z.im ≤ 1 := Real.exp_le_one_iff.mpr hz
      have hsin : (Real.sin (z.re / 2)) ^ 2 ≤ (z.re / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := z.re / 2)) 2
      have hsin_nn : 0 ≤ (Real.sin (z.re / 2)) ^ 2 := sq_nonneg _
      have hexp_nn : 0 ≤ Real.exp z.im := (Real.exp_pos _).le
      calc 4 * Real.exp z.im * (Real.sin (z.re / 2)) ^ 2
          ≤ 4 * 1 * (Real.sin (z.re / 2)) ^ 2 := by gcongr
        _ ≤ 4 * 1 * (z.re / 2) ^ 2 := by gcongr
        _ = z.re ^ 2 := by ring
    have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith

/-- Coordinatewise imaginary part of `z : Fin d → ℂ` in `EuclideanSpace ℝ (Fin d)`. -/
def imVec (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (z i).im
/-- Definitional equation for `imVec`. -/
theorem imVec_def (z : Fin d → ℂ) : imVec z = WithLp.toLp 2 fun i ↦ (z i).im := rfl

/-- Coordinate evaluation of `imVec`. -/
@[simp, grind =]
theorem imVec_apply (z : Fin d → ℂ) (i : Fin d) : imVec z i = (z i).im := rfl
/-- `imVec` vanishes on embedded real vectors. -/
@[simp]
theorem imVec_realToComplexVec (t : EuclideanSpace ℝ (Fin d)) :
    imVec (realToComplexVec t) = 0 := by
  ext i; simp [imVec_apply, realToComplexVec_apply]
/-- `imVec 0 = 0`. -/
@[simp]
theorem imVec_zero : imVec (0 : Fin d → ℂ) = 0 := by ext i; simp
/-- `imVec` preserves addition. -/
@[simp]
theorem imVec_add (z w : Fin d → ℂ) : imVec (z + w) = imVec z + imVec w := by ext i; simp
/-- `imVec` preserves negation. -/
@[simp]
theorem imVec_neg (z : Fin d → ℂ) : imVec (-z) = -imVec z := by ext i; simp
/-- `imVec` preserves subtraction. -/
@[simp]
theorem imVec_sub (z w : Fin d → ℂ) : imVec (z - w) = imVec z - imVec w := by ext i; simp
/-- `imVec` commutes with real scalar multiplication. -/
theorem imVec_smul (r : ℝ) (z : Fin d → ℂ) : imVec ((r : ℂ) • z) = r • imVec z := by
  ext i; simp [imVec_apply]

private lemma imVec_map_mulVec (M : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℂ) :
    imVec ((M.map (algebraMap ℝ ℂ)) *ᵥ z) = matLin M (imVec z) := by
  ext i
  rw [imVec_apply, matLin_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_im]

/-- Per-factor exponential-type bound on `m₀(((Aᵀ)⁻¹)^(j+1) z)`. -/
theorem norm_filterM0_inv_pow_le {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hlaw : IsFiniteLawtonSolution A h) :
    ∃ (B₀ C₀ β : ℝ), 0 ≤ B₀ ∧ 0 < C₀ ∧ 1 < β ∧
      ∀ (j : ℕ) (z : Fin d → ℂ),
        ‖filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)‖ ≤
          (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1))) * Real.exp (B₀ * ‖imVec z‖ / β ^ (j + 1)) := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]
    exact (isExpansive_transpose_iff _).mpr hAexp
  obtain ⟨CA, β, hCA, hβ, hbound⟩ := exists_β_gt_one_norm_inv_pow_le hAexp
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  let M : Matrix (Fin d) (Fin d) ℝ := (Aᵀ.map (Int.castRingHom ℝ))⁻¹
  let B₀ : ℝ := Real.sqrt d * (N₀ : ℝ) * CA
  let K₀ : ℝ := (Real.sqrt 2)⁻¹ * (cubeLattice d N₀).card
  let K₁ : ℝ := 2 * (d : ℝ) ^ 2 * (N₀ : ℝ) * CA
  let C₀ : ℝ := K₀ * max 2 K₁
  have hB₀ : 0 ≤ B₀ := by positivity
  have hcard_pos : (0 : ℝ) < (cubeLattice d N₀).card := by rw [card_cubeLattice]; positivity
  have hC₀ : 0 < C₀ :=
    mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) (le_max_left 2 K₁))
  refine ⟨B₀, C₀, β, hB₀, hC₀, hβ, fun j z ↦ ?_⟩
  have hBC : (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = M.map (algebraMap ℝ ℂ) :=
    map_intCast_transpose_inv_eq hATexp.det_ne_zero
  let ξ : Fin d → ℂ := ((M ^ (j + 1)).map (algebraMap ℝ ℂ)) *ᵥ z
  rw [show ((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z = ξ by
    rw [hBC, ← matrix_map_pow_ofReal]]
  let ℓ : Fin d → ℤ := fun m ↦ if (ξ m).im ≤ 0 then -(N₀ : ℤ) else (N₀ : ℤ)
  let phase : ℂ := Complex.exp (-Complex.I * ∑ m : Fin d, (ℓ m : ℂ) * ξ m)
  have hsum1 : ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀, h n = 1 := by
    rw [← hcube.tsum_eq_sum, hlaw.sum_eq_sqrt_two]
    exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne')
  have hfac : filterM0 h ξ = phase * (1 + ((Real.sqrt 2 : ℂ))⁻¹ *
      ∑ n ∈ cubeLattice d N₀,
        h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)) := by
    calc filterM0 h ξ
        = ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀,
            (phase * h n + phase * h n *
              (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)) := by
          rw [filterM0_eq_sum_cubeLattice hcube]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hexp_mul : Complex.exp (-Complex.I * ∑ m : Fin d, (n m : ℂ) * ξ m) =
              phase * Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) := by
            dsimp only [phase]; rw [← Complex.exp_add]; congr 1
            rw [← mul_add, ← Finset.sum_add_distrib]
            exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by push_cast; ring)
          rw [hexp_mul]; ring
      _ = phase * (1 + ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀,
            h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [mul_add, ← mul_assoc ((Real.sqrt 2 : ℂ))⁻¹ phase,
            mul_comm ((Real.sqrt 2 : ℂ))⁻¹ phase, mul_assoc phase ((Real.sqrt 2 : ℂ))⁻¹,
            hsum1, mul_add, mul_one]
          congr 1
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hphase_norm : ‖phase‖ ≤ Real.exp (B₀ * ‖imVec z‖ / β ^ (j + 1)) := by
    dsimp only [phase]; rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre : (-Complex.I * ∑ m : Fin d, (ℓ m : ℂ) * ξ m).re =
        ⟪intVec ℓ, matLin (M ^ (j + 1)) (imVec z)⟫_ℝ := by
      have h_re_neg_I : ∀ w : ℂ, (-Complex.I * w).re = w.im := fun w ↦ by simp
      rw [h_re_neg_I, ← imVec_map_mulVec, inner_intVec, Complex.im_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [ξ]; simp [imVec_apply]
    rw [hre]
    have hℓ_norm : ‖intVec ℓ‖ = Real.sqrt d * (N₀ : ℝ) := by
      have hsq : ‖intVec ℓ‖ ^ 2 = (Real.sqrt d * (N₀ : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc ∑ m : Fin d, ‖intVec ℓ m‖ ^ 2
            = ∑ _ : Fin d, (N₀ : ℝ) ^ 2 := Finset.sum_congr rfl fun m _ ↦ by
              simp only [intVec_apply, Real.norm_eq_abs, sq_abs, ℓ]; split_ifs <;> simp
          _ = (d : ℝ) * (N₀ : ℝ) ^ 2 := by simp
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ⟪intVec ℓ, matLin (M ^ (j + 1)) (imVec z)⟫_ℝ
        ≤ ‖intVec ℓ‖ * ‖matLin (M ^ (j + 1)) (imVec z)‖ := real_inner_le_norm _ _
      _ ≤ (Real.sqrt d * (N₀ : ℝ)) * (‖matLin (M ^ (j + 1))‖ * ‖imVec z‖) := by
          rw [hℓ_norm]
          exact mul_le_mul_of_nonneg_left ((matLin (M ^ (j + 1))).le_opNorm _) (by positivity)
      _ ≤ (Real.sqrt d * (N₀ : ℝ)) * ((CA / β ^ (j + 1)) * ‖imVec z‖) := by
          gcongr; exact hbound (j + 1)
      _ = B₀ * ‖imVec z‖ / β ^ (j + 1) := by dsimp only [B₀]; ring
  have hξ_le : ‖ξ‖ ≤ (d : ℝ) * CA * ‖z‖ / β ^ (j + 1) :=
    norm_inv_pow_mulVec_le hCA.le hβ hbound (j + 1) z
  have hbracket : ‖1 + ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀,
      h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)‖ ≤
      1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)) := by
    have hterm_le : ∀ n ∈ cubeLattice d N₀,
        ‖h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)‖ ≤
          min 2 (K₁ * (‖z‖ / β ^ (j + 1))) := fun n hn ↦ by
      rw [norm_mul]
      let ζ : ℂ := ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m
      have hζ_im : ζ.im ≤ 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_nonpos fun m _ ↦ ?_
        obtain ⟨h1, h2⟩ := mem_cubeLattice_iff.mp hn m
        simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
        dsimp only [ℓ]
        split_ifs with hm
        · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (by omega : 0 ≤ n m - -↑N₀)) hm
        · exact mul_nonpos_of_nonpos_of_nonneg
            (by exact_mod_cast (by omega : n m - ↑N₀ ≤ 0)) (not_le.mp hm).le
      have hζ_norm : ‖ζ‖ ≤ K₁ * (‖z‖ / β ^ (j + 1)) := by
        calc ‖ζ‖
            ≤ ∑ m : Fin d, ‖((n m - ℓ m : ℤ) : ℂ) * ξ m‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Fin d, (2 * (N₀ : ℝ)) * ‖ξ‖ := Finset.sum_le_sum fun m _ ↦ by
              obtain ⟨h1, h2⟩ := mem_cubeLattice_iff.mp hn m
              rw [norm_mul, Complex.norm_intCast]
              have habs : |(n m - ℓ m : ℤ)| ≤ 2 * (N₀ : ℤ) := by
                dsimp only [ℓ]; split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
              exact mul_le_mul (by exact_mod_cast habs) (norm_le_pi_norm ξ m)
                (norm_nonneg _) (by positivity)
          _ = 2 * (d : ℝ) * (N₀ : ℝ) * ‖ξ‖ := by simp; ring
          _ ≤ 2 * (d : ℝ) * (N₀ : ℝ) * ((d : ℝ) * CA * ‖z‖ / β ^ (j + 1)) := by gcongr
          _ = K₁ * (‖z‖ / β ^ (j + 1)) := by dsimp only [K₁]; ring
      calc ‖h n‖ * ‖Complex.exp (-Complex.I * ζ) - 1‖
          ≤ 1 * min 2 ‖ζ‖ :=
            mul_le_mul (hlaw.norm_le_one n) (norm_exp_neg_I_sub_one_le ζ hζ_im)
              (norm_nonneg _) zero_le_one
        _ ≤ min 2 (K₁ * (‖z‖ / β ^ (j + 1))) := by
            rw [one_mul]; exact min_le_min_left 2 hζ_norm
    have hmin_scale : min 2 (K₁ * (‖z‖ / β ^ (j + 1))) ≤
        max 2 K₁ * min 1 (‖z‖ / β ^ (j + 1)) := by
      have ht_nn : 0 ≤ ‖z‖ / β ^ (j + 1) := by positivity
      by_cases ht : ‖z‖ / β ^ (j + 1) ≤ 1
      · rw [min_eq_right ht]
        exact (min_le_right 2 _).trans (mul_le_mul_of_nonneg_right (le_max_right 2 K₁) ht_nn)
      · rw [min_eq_left (not_le.mp ht).le, mul_one]
        exact (min_le_left 2 _).trans (le_max_left 2 K₁)
    calc ‖1 + ((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀,
            h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)‖
        ≤ 1 + ‖((Real.sqrt 2 : ℂ))⁻¹ * ∑ n ∈ cubeLattice d N₀,
            h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_one])
      _ ≤ 1 + (Real.sqrt 2)⁻¹ * ∑ n ∈ cubeLattice d N₀,
            ‖h n * (Complex.exp (-Complex.I * ∑ m : Fin d, ((n m - ℓ m : ℤ) : ℂ) * ξ m) - 1)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          gcongr; exact norm_sum_le _ _
      _ ≤ 1 + (Real.sqrt 2)⁻¹ * ∑ _ ∈ cubeLattice d N₀, min 2 (K₁ * (‖z‖ / β ^ (j + 1))) := by
          gcongr with n hn; exact hterm_le n hn
      _ = 1 + K₀ * min 2 (K₁ * (‖z‖ / β ^ (j + 1))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, K₀]; ring
      _ ≤ 1 + K₀ * (max 2 K₁ * min 1 (‖z‖ / β ^ (j + 1))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hmin_scale (by positivity)) 1
      _ = 1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)) := by dsimp only [C₀]; ring
  rw [hfac, norm_mul, mul_comm ‖phase‖]
  exact mul_le_mul hbracket hphase_norm (norm_nonneg _) (by positivity)

/-- Paley–Wiener exponential-type growth bound:
`‖scalingGComplex A h z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (B * ‖imVec z‖)`. -/
theorem norm_scalingGComplex_le_paleyWiener {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hlaw : IsFiniteLawtonSolution A h) :
    ∃ (C : ℝ) (N : ℕ) (B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ z : Fin d → ℂ,
        ‖scalingGComplex A h z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (B * ‖imVec z‖) := by
  obtain ⟨B₀, C₀, β, hB₀, hC₀, hβ, hstep⟩ := norm_filterM0_inv_pow_le hAexp hlaw
  have hβ_inv_nn : 0 ≤ β⁻¹ := by positivity
  have hsum_inv : Summable fun k : ℕ ↦ (β⁻¹) ^ k :=
    summable_geometric_of_lt_one hβ_inv_nn (inv_lt_one_of_one_lt₀ hβ)
  let Sβ : ℝ := ∑' k : ℕ, (β⁻¹) ^ k
  have hSβ_nn : 0 ≤ Sβ := tsum_nonneg fun k ↦ pow_nonneg hβ_inv_nn k
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hβ).eventually
    (Filter.eventually_ge_atTop (1 + C₀)) |>.exists
  let B : ℝ := B₀ * Sβ
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi) ^ d)⁻¹
  let C : ℝ := c₀ * Real.exp (C₀ * Sβ)
  refine ⟨C, N, B, by positivity, mul_nonneg hB₀ hSβ_nn, fun z ↦ ?_⟩
  have hp := (multipliable_scalingGComplex hAexp hlaw z).hasProd.tendsto_prod_nat
  have hlim : Tendsto (fun J : ℕ ↦
      c₀ * ∏ j ∈ Finset.range J,
        ‖filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)‖)
      atTop (𝓝 ‖scalingGComplex A h z‖) := by
    refine ((hp.const_mul ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹).norm).congr fun J ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), norm_prod]
  refine le_of_tendsto hlim (Eventually.of_forall fun J ↦ ?_)
  have hprod_le :
      ∏ j ∈ Finset.range J, ‖filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)‖ ≤
        (∏ j ∈ Finset.range J, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))) *
          (∏ j ∈ Finset.range J, Real.exp (B₀ * ‖imVec z‖ / β ^ (j + 1))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hstep j z
  have hexp_le :
      (∏ j ∈ Finset.range J, Real.exp (B₀ * ‖imVec z‖ / β ^ (j + 1))) ≤
        Real.exp (B * ‖imVec z‖) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ j ∈ Finset.range J, (β⁻¹) ^ (j + 1) ≤ Sβ := by
      have hsub : ∑ j ∈ Finset.range J, (β⁻¹) ^ (j + 1) ≤
          ∑ j ∈ Finset.range (J + 1), (β⁻¹) ^ j := by
        rw [Finset.sum_range_succ']
        linarith [show (0 : ℝ) ≤ (β⁻¹) ^ 0 by norm_num]
      exact hsub.trans (hsum_inv.sum_le_tsum (Finset.range (J + 1)) fun _ _ ↦
        pow_nonneg hβ_inv_nn _)
    calc ∑ j ∈ Finset.range J, B₀ * ‖imVec z‖ / β ^ (j + 1)
        = (B₀ * ‖imVec z‖) * ∑ j ∈ Finset.range J, (β⁻¹) ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (B₀ * ‖imVec z‖) * Sβ := by gcongr
      _ = B * ‖imVec z‖ := by dsimp only [B]; ring
  have hpoly_le :
      (∏ j ∈ Finset.range J, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))) ≤
        (1 + ‖z‖) ^ N * Real.exp (C₀ * Sβ) := by
    have hsum_tail : ∑ j ∈ Finset.range J, (β⁻¹) ^ (j + 1) ≤ Sβ := by
      have hsub : ∑ j ∈ Finset.range J, (β⁻¹) ^ (j + 1) ≤
          ∑ j ∈ Finset.range (J + 1), (β⁻¹) ^ j := by
        rw [Finset.sum_range_succ']; linarith [show (0 : ℝ) ≤ (β⁻¹) ^ 0 by norm_num]
      exact hsub.trans (hsum_inv.sum_le_tsum _ fun _ _ ↦ pow_nonneg hβ_inv_nn _)
    by_cases hz1 : ‖z‖ < 1
    · have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
      have h2 : ∏ j ∈ Finset.range J, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1))) ≤
          Real.exp (C₀ * Sβ) := by
        calc ∏ j ∈ Finset.range J, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))
            ≤ ∏ j ∈ Finset.range J, Real.exp (C₀ * (β⁻¹) ^ (j + 1)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
                have hmin : min 1 (‖z‖ / β ^ (j + 1)) ≤ (β⁻¹) ^ (j + 1) := by
                  refine (min_le_right 1 _).trans ?_
                  rw [div_eq_mul_inv, ← inv_pow]
                  exact mul_le_of_le_one_left (pow_nonneg hβ_inv_nn _) hz1.le
                linarith [Real.add_one_le_exp (C₀ * (β⁻¹) ^ (j + 1)),
                  mul_le_mul_of_nonneg_left hmin hC₀.le]
          _ = Real.exp (C₀ * ∑ j ∈ Finset.range J, (β⁻¹) ^ (j + 1)) := by
              rw [← Real.exp_sum, Finset.mul_sum]
          _ ≤ Real.exp (C₀ * Sβ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_tail hC₀.le)
      calc ∏ j ∈ Finset.range J, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))
          ≤ 1 * Real.exp (C₀ * Sβ) := by linarith
        _ ≤ (1 + ‖z‖) ^ N * Real.exp (C₀ * Sβ) := by gcongr
    · have h1z : 1 ≤ ‖z‖ := not_lt.mp hz1
      have hex_gt : ∃ k : ℕ, ‖z‖ < β ^ k :=
        (tendsto_pow_atTop_atTop_of_one_lt hβ).eventually (Filter.eventually_gt_atTop ‖z‖) |>.exists
      classical
      let m := Nat.find hex_gt
      have hm_spec : ‖z‖ < β ^ m := Nat.find_spec hex_gt
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq, pow_zero] at hm_spec; linarith
      let j₀ := m - 1
      have hj₀_le : β ^ j₀ ≤ ‖z‖ := by
        by_contra hgt; exact Nat.find_min hex_gt (Nat.sub_lt hm_pos zero_lt_one) (not_le.mp hgt)
      have hj₀_lt : ‖z‖ < β ^ (j₀ + 1) := (Nat.sub_add_cancel hm_pos) ▸ hm_spec
      let s₁ := (Finset.range J).filter (· < j₀)
      let s₂ := (Finset.range J).filter (fun j ↦ ¬ j < j₀)
      have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.range J) (· < j₀)
        (fun j ↦ 1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))).symm
      have hs₁_le : (∏ j ∈ s₁, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))) ≤ (1 + ‖z‖) ^ N := by
        have h1C : ∀ j ∈ s₁, 1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)) ≤ 1 + C₀ := fun _ _ ↦
          add_le_add_right (mul_le_of_le_one_right hC₀.le (min_le_left 1 _)) 1
        have hcard : s₁.card ≤ j₀ := by
          have hsub : s₁ ⊆ Finset.range j₀ := fun _ hj ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          simpa [Finset.card_range] using Finset.card_le_card hsub
        calc ∏ j ∈ s₁, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))
            ≤ ∏ _ ∈ s₁, (1 + C₀) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) h1C
          _ = (1 + C₀) ^ s₁.card := Finset.prod_const _
          _ ≤ (1 + C₀) ^ j₀ := pow_le_pow_right₀ (by linarith) hcard
          _ ≤ (β ^ N) ^ j₀ := pow_le_pow_left₀ (by positivity) hN j₀
          _ = (β ^ j₀) ^ N := by rw [← pow_mul, mul_comm N j₀, pow_mul]
          _ ≤ ‖z‖ ^ N := pow_le_pow_left₀ (by positivity) hj₀_le N
          _ ≤ (1 + ‖z‖) ^ N := pow_le_pow_left₀ (norm_nonneg z) (by linarith) N
      have hs₂_le : (∏ j ∈ s₂, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))) ≤ Real.exp (C₀ * Sβ) := by
        have hterm : ∀ j ∈ s₂,
            1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)) ≤ Real.exp (C₀ * (β⁻¹) ^ (j - j₀)) := fun j hj ↦ by
          have hj_ge : j₀ ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
          have hdiv_le : ‖z‖ / β ^ (j + 1) ≤ (β⁻¹) ^ (j - j₀) := by
            have hpow : β ^ (j + 1) = β ^ (j₀ + 1) * β ^ (j - j₀) := by
              rw [← pow_add, show j₀ + 1 + (j - j₀) = j + 1 by omega]
            rw [hpow, ← div_div]
            have hlt1 : ‖z‖ / β ^ (j₀ + 1) ≤ 1 :=
              (div_le_one (pow_pos (by positivity) _)).mpr hj₀_lt.le
            calc (‖z‖ / β ^ (j₀ + 1)) / β ^ (j - j₀) ≤ 1 / β ^ (j - j₀) := by gcongr
              _ = (β⁻¹) ^ (j - j₀) := by rw [one_div, inv_pow]
          calc 1 + C₀ * min 1 (‖z‖ / β ^ (j + 1))
              ≤ 1 + C₀ * (β⁻¹) ^ (j - j₀) := by gcongr; exact (min_le_right 1 _).trans hdiv_le
            _ ≤ Real.exp (C₀ * (β⁻¹) ^ (j - j₀)) := by
                linarith [Real.add_one_le_exp (C₀ * (β⁻¹) ^ (j - j₀))]
        calc ∏ j ∈ s₂, (1 + C₀ * min 1 (‖z‖ / β ^ (j + 1)))
            ≤ ∏ j ∈ s₂, Real.exp (C₀ * (β⁻¹) ^ (j - j₀)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
          _ = Real.exp (C₀ * ∑ j ∈ s₂, (β⁻¹) ^ (j - j₀)) := by rw [← Real.exp_sum, Finset.mul_sum]
          _ ≤ Real.exp (C₀ * Sβ) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC₀.le)
              have hinj : Set.InjOn (fun j : ℕ ↦ j - j₀) s₂ := fun a ha b hb hab ↦ by
                have ha' : j₀ ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
                have hb' : j₀ ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
                dsimp only at hab; omega
              rw [← Finset.sum_image hinj]
              exact hsum_inv.sum_le_tsum _ fun _ _ ↦ pow_nonneg hβ_inv_nn _
      rw [hsplit]
      exact mul_le_mul hs₁_le hs₂_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  calc c₀ * ∏ j ∈ Finset.range J,
        ‖filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)‖
      ≤ c₀ * (((1 + ‖z‖) ^ N * Real.exp (C₀ * Sβ)) * Real.exp (B * ‖imVec z‖)) := by
        gcongr; exact hprod_le.trans (mul_le_mul hpoly_le hexp_le (by positivity) (by positivity))
    _ = C * (1 + ‖z‖) ^ N * Real.exp (B * ‖imVec z‖) := by dsimp only [C]; ring

end ExponentialTypeBounds

/-! ### 5. Compact Support of the Scaling Function `φ` (Section 8) -/

section CompactSupportProof

variable {d : ℕ}

private lemma continuous_eq_zero_on_open_of_ae {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hae : ∀ᵐ k ∂volume, k ∈ U → f k = 0) :
    ∀ k ∈ U, f k = 0 := by
  intro k hk
  by_contra hne
  let V : Set ℝ := U ∩ f ⁻¹' ({0}ᶜ)
  have hV_open : IsOpen V := hU.inter (isOpen_compl_singleton.preimage hf_cont)
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨k, hk, hne⟩
  have hV_null : volume V = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    simp only [V, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff] at hx
    exact not_imp.mpr hx
  exact hV_pos.ne' hV_null

private lemma integrable_inv_sq_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun r : ℝ ↦ (1 + δ * |r|) ^ (-2 : ℝ)) volume := by
  have h1 : Integrable (fun r : ℝ ↦ (1 + ‖r‖) ^ (-2 : ℝ)) volume :=
    integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hδ] using h1.comp_mul_left' hδ.ne'

private lemma rpow_neg_two_le_one {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ (-2 : ℝ) ≤ 1 := by
  have hnn : (0 : ℝ) ≤ 1 + t := by linarith
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnn, Real.rpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

private lemma norm_sinc_ofReal_le_one (r : ℝ) : ‖PaperLib.Complex.sinc (r : ℂ)‖ ≤ 1 := by
  simpa [Complex.ofReal_im] using Complex.norm_sinc_le_exp_im (r : ℂ)

private lemma norm_sinc_pow_le_rpow_neg_two {δ Cs : ℝ} (hδ : 0 < δ)
    (hCs : ∀ z : ℂ, ‖PaperLib.Complex.sinc z‖ ≤ Cs * (1 + ‖z‖)⁻¹ * Real.exp |z.im|)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) :
    ‖PaperLib.Complex.sinc ((δ : ℂ) * (r : ℂ))‖ ^ m ≤ Cs ^ m * (1 + δ * |r|) ^ (-2 : ℝ) := by
  have h1 : ‖PaperLib.Complex.sinc ((δ : ℂ) * (r : ℂ))‖ ≤ Cs * (1 + δ * |r|)⁻¹ := by
    have him : ((δ : ℂ) * (r : ℂ)).im = 0 := by rw [← Complex.ofReal_mul, Complex.ofReal_im]
    have hnorm : ‖(δ : ℂ) * (r : ℂ)‖ = δ * |r| := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    simpa [him, hnorm, abs_of_pos hδ] using hCs ((δ : ℂ) * (r : ℂ))
  have hCs_nn : 0 ≤ Cs := by
    have h0 := hCs 0; simp at h0; linarith
  have hpow1 : ‖PaperLib.Complex.sinc ((δ : ℂ) * (r : ℂ))‖ ^ m ≤
      Cs ^ m * ((1 + δ * |r|)⁻¹) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have hinv_le1 : (1 + δ * |r|)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [mul_nonneg hδ.le (abs_nonneg r)])
  have hpow2 : ((1 + δ * |r|)⁻¹) ^ m ≤ ((1 + δ * |r|)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) hinv_le1 hm
  have hpow2_eq : ((1 + δ * |r|)⁻¹) ^ 2 = (1 + δ * |r|) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), inv_pow,
      Real.rpow_natCast]
  calc ‖PaperLib.Complex.sinc ((δ : ℂ) * (r : ℂ))‖ ^ m
      ≤ Cs ^ m * ((1 + δ * |r|)⁻¹) ^ m := hpow1
    _ ≤ Cs ^ m * (1 + δ * |r|) ^ (-2 : ℝ) := by
        rw [← hpow2_eq]; exact mul_le_mul_of_nonneg_left hpow2 (pow_nonneg hCs_nn m)

private lemma realToComplexVec_cons_eq {n : ℕ} (y₀ : ℝ) (y' : Fin n → ℝ) :
    realToComplexVec (WithLp.toLp 2 (Fin.cons y₀ y')) =
      realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
        (y₀ : ℂ) • realToComplexVec (WithLp.toLp 2 (Pi.single 0 (1 : ℝ))) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [realToComplexVec_apply]

private lemma slice_fourierInv_eq_zero {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    {lA qA : Fin (n + 1) → ℤ} {h : (Fin (n + 1) → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    {B C Cs δ : ℝ} {N : ℕ} (hB : 0 ≤ B) (hC : 0 < C) (hCs : 0 < Cs) (hδ : 0 < δ)
    (hCs_bd : ∀ z : ℂ, ‖PaperLib.Complex.sinc z‖ ≤ Cs * (1 + ‖z‖)⁻¹ * Real.exp |z.im|)
    (hPW : ∀ z : Fin (n + 1) → ℂ,
      ‖scalingGComplex A h z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (B * ‖imVec z‖))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (QC : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))
    (hQC_real : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      QC (realToComplexVec y) = realToComplexVec (Q y))
    (hQC_im : ∀ (y' : Fin n → ℝ) (ζ : ℂ),
      ‖imVec (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
        ζ • realToComplexVec (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))))‖ = |ζ.im|)
    {ξ₀ : ℝ} (hξ₀ : B + (N + 2 : ℝ) * δ < |ξ₀|) (y' : Fin n → ℝ) :
    ∫ y₀ : ℝ, Complex.exp ((y₀ * ξ₀ : ℂ) * Complex.I) *
      (scalingGComplex A h (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
        (y₀ : ℂ) • realToComplexVec (WithLp.toLp 2 (Pi.single 0 (1 : ℝ))))) *
        (PaperLib.Complex.sinc ((δ : ℂ) * (y₀ : ℂ))) ^ (N + 2)) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  let v₀ : Fin (n + 1) → ℂ := realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y'))
  let F₀ : ℂ → ℂ := fun ζ ↦
    scalingGComplex A h (QC (v₀ + ζ • realToComplexVec e₀)) *
      (PaperLib.Complex.sinc ((δ : ℂ) * ζ)) ^ (N + 2)
  let σ : ℝ := B + (N + 2 : ℝ) * δ
  have hσ_nn : 0 ≤ σ := by positivity
  have hF₀_diff : Differentiable ℂ F₀ := by
    have haff : Differentiable ℂ (fun ζ : ℂ ↦ QC (v₀ + ζ • realToComplexVec e₀)) :=
      QC.differentiable.comp
        ((differentiable_const v₀).add (differentiable_id.smul_const (realToComplexVec e₀)))
    exact ((differentiable_scalingGComplex hAexp hlaw).comp haff).mul
      ((PaperLib.Complex.differentiable_sinc.comp
        (differentiable_id.const_mul (δ : ℂ))).pow (N + 2))
  let D₁ : ℝ := (Real.sqrt (2 * Real.pi) ^ (n + 1))⁻¹ * Cs ^ (N + 2)
  have hF₀_real_bd : ∀ y₀ : ℝ, ‖F₀ (y₀ : ℂ)‖ ≤ D₁ * (1 + δ * |y₀|) ^ (-2 : ℝ) := fun y₀ ↦ by
    have harg_real : QC (v₀ + (y₀ : ℂ) • realToComplexVec e₀) =
        realToComplexVec (Q (WithLp.toLp 2 (Fin.cons y₀ y'))) := by
      rw [← hQC_real, realToComplexVec_cons_eq]
    have hsc : ‖scalingGComplex A h (QC (v₀ + (y₀ : ℂ) • realToComplexVec e₀))‖ ≤
        (Real.sqrt (2 * Real.pi) ^ (n + 1))⁻¹ := by
      rw [harg_real]
      exact norm_scalingG_le hAexp hpart hlaw (Q (WithLp.toLp 2 (Fin.cons y₀ y')))
    have hsinc : ‖PaperLib.Complex.sinc ((δ : ℂ) * (y₀ : ℂ)) ^ (N + 2)‖ ≤
        Cs ^ (N + 2) * (1 + δ * |y₀|) ^ (-2 : ℝ) := by
      rw [norm_pow]; exact norm_sinc_pow_le_rpow_neg_two hδ hCs_bd (N + 2) (by omega) y₀
    dsimp only [F₀, D₁]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hsc hsinc (norm_nonneg _) (by positivity)
  have hF₀_int : Integrable (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) volume :=
    ((integrable_inv_sq_mul_abs hδ).const_mul D₁).mono'
      (hF₀_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (.of_forall hF₀_real_bd)
  have hF₀_mem : MemLp (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (hF₀_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable).mpr ?_
    refine (hF₀_int.norm.const_mul D₁).mono'
      ((hF₀_diff.continuous.comp Complex.continuous_ofReal).norm.pow 2).aestronglyMeasurable
      (.of_forall fun y₀ ↦ ?_)
    have hle_D1 : ‖F₀ (y₀ : ℂ)‖ ≤ D₁ := by
      have h1 := rpow_neg_two_le_one (mul_nonneg hδ.le (abs_nonneg y₀))
      calc ‖F₀ (y₀ : ℂ)‖ ≤ D₁ * (1 + δ * |y₀|) ^ (-2 : ℝ) := hF₀_real_bd y₀
        _ ≤ D₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = D₁ := mul_one D₁
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hle_D1 (norm_nonneg _)
  let m : ℝ := min δ 1
  have hm_pos : 0 < m := lt_min hδ zero_lt_one
  let K_y' : ℝ := ‖QC‖ * (‖v₀‖ + ‖realToComplexVec e₀‖) + 1
  let C_slice : ℝ := C * K_y' ^ N * (Cs * m⁻¹) ^ (N + 2)
  have hF₀_exp : ∀ ζ : ℂ, ‖F₀ ζ‖ ≤ C_slice * Real.exp (σ * |ζ.im|) := fun ζ ↦ by
    have hpoly_arg : 1 + ‖QC (v₀ + ζ • realToComplexVec e₀)‖ ≤ K_y' * (1 + ‖ζ‖) := by
      have hq : ‖QC (v₀ + ζ • realToComplexVec e₀)‖ ≤
          ‖QC‖ * (‖v₀‖ + ‖ζ‖ * ‖realToComplexVec e₀‖) :=
        (QC.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by rw [norm_smul])) (norm_nonneg _))
      have h1ζ : 1 ≤ 1 + ‖ζ‖ := le_add_of_nonneg_right (norm_nonneg ζ)
      have hζ1 : ‖ζ‖ ≤ 1 + ‖ζ‖ := le_add_of_nonneg_left zero_le_one
      calc 1 + ‖QC (v₀ + ζ • realToComplexVec e₀)‖
          ≤ 1 + ‖QC‖ * ‖v₀‖ + (‖QC‖ * ‖realToComplexVec e₀‖) * ‖ζ‖ := by linarith
        _ ≤ (1 * (1 + ‖ζ‖) + (‖QC‖ * ‖v₀‖) * (1 + ‖ζ‖)) +
              (‖QC‖ * ‖realToComplexVec e₀‖) * (1 + ‖ζ‖) :=
            add_le_add (add_le_add (by linarith [norm_nonneg ζ])
              (le_mul_of_one_le_right (by positivity) h1ζ))
              (mul_le_mul_of_nonneg_left hζ1 (by positivity))
        _ = K_y' * (1 + ‖ζ‖) := by dsimp only [K_y']; ring
    have hsc_bd : ‖scalingGComplex A h (QC (v₀ + ζ • realToComplexVec e₀))‖ ≤
        C * K_y' ^ N * (1 + ‖ζ‖) ^ N * Real.exp (B * |ζ.im|) := by
      have hpw := hPW (QC (v₀ + ζ • realToComplexVec e₀))
      rw [hQC_im y' ζ] at hpw
      have hpow : (1 + ‖QC (v₀ + ζ • realToComplexVec e₀)‖) ^ N ≤
          K_y' ^ N * (1 + ‖ζ‖) ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpoly_arg N
      calc ‖scalingGComplex A h (QC (v₀ + ζ • realToComplexVec e₀))‖
          ≤ C * (1 + ‖QC (v₀ + ζ • realToComplexVec e₀)‖) ^ N * Real.exp (B * |ζ.im|) := hpw
        _ ≤ C * (K_y' ^ N * (1 + ‖ζ‖) ^ N) * Real.exp (B * |ζ.im|) := by gcongr
        _ = C * K_y' ^ N * (1 + ‖ζ‖) ^ N * Real.exp (B * |ζ.im|) := by ring
    have hm_le : m * (1 + ‖ζ‖) ≤ 1 + ‖(δ : ℂ) * ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      nlinarith [min_le_right δ 1, min_le_left δ 1, norm_nonneg ζ]
    have hinv_le : (1 + ‖(δ : ℂ) * ζ‖)⁻¹ ≤ m⁻¹ * (1 + ‖ζ‖)⁻¹ := by
      rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + ‖(δ : ℂ) * ζ‖)]
      calc (1 : ℝ) = m⁻¹ * (1 + ‖ζ‖)⁻¹ * (m * (1 + ‖ζ‖)) := by
            field_simp [hm_pos.ne', (by positivity : 1 + ‖ζ‖ ≠ 0)]
        _ ≤ m⁻¹ * (1 + ‖ζ‖)⁻¹ * (1 + ‖(δ : ℂ) * ζ‖) := by gcongr
    have hsinc1 : ‖PaperLib.Complex.sinc ((δ : ℂ) * ζ)‖ ≤
        Cs * m⁻¹ * (1 + ‖ζ‖)⁻¹ * Real.exp (δ * |ζ.im|) := by
      have him_δζ : |((δ : ℂ) * ζ).im| = δ * |ζ.im| := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
          abs_of_pos hδ]
      calc ‖PaperLib.Complex.sinc ((δ : ℂ) * ζ)‖
          ≤ Cs * (1 + ‖(δ : ℂ) * ζ‖)⁻¹ * Real.exp |((δ : ℂ) * ζ).im| := hCs_bd _
        _ ≤ Cs * (m⁻¹ * (1 + ‖ζ‖)⁻¹) * Real.exp (δ * |ζ.im|) := by rw [him_δζ]; gcongr
        _ = Cs * m⁻¹ * (1 + ‖ζ‖)⁻¹ * Real.exp (δ * |ζ.im|) := by ring
    have hsinc_pow : ‖PaperLib.Complex.sinc ((δ : ℂ) * ζ) ^ (N + 2)‖ ≤
        (Cs * m⁻¹) ^ (N + 2) * ((1 + ‖ζ‖) ^ (N + 2))⁻¹ *
          Real.exp ((N + 2 : ℝ) * δ * |ζ.im|) := by
      rw [norm_pow]
      calc ‖PaperLib.Complex.sinc ((δ : ℂ) * ζ)‖ ^ (N + 2)
          ≤ (Cs * m⁻¹ * (1 + ‖ζ‖)⁻¹ * Real.exp (δ * |ζ.im|)) ^ (N + 2) :=
            pow_le_pow_left₀ (norm_nonneg _) hsinc1 (N + 2)
        _ = (Cs * m⁻¹) ^ (N + 2) * ((1 + ‖ζ‖)⁻¹ ^ (N + 2)) *
              (Real.exp (δ * |ζ.im|) ^ (N + 2)) := by ring
        _ = (Cs * m⁻¹) ^ (N + 2) * ((1 + ‖ζ‖) ^ (N + 2))⁻¹ *
              Real.exp ((N + 2 : ℝ) * δ * |ζ.im|) := by
            rw [← inv_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hcancel : (1 + ‖ζ‖) ^ N * ((1 + ‖ζ‖) ^ (N + 2))⁻¹ ≤ 1 := by
      rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_le_one_iff₀]
      right; exact one_le_pow₀ (by linarith [norm_nonneg ζ])
    dsimp only [F₀]
    rw [norm_mul]
    calc ‖scalingGComplex A h (QC (v₀ + ζ • realToComplexVec e₀))‖ *
          ‖PaperLib.Complex.sinc ((δ : ℂ) * ζ) ^ (N + 2)‖
        ≤ (C * K_y' ^ N * (1 + ‖ζ‖) ^ N * Real.exp (B * |ζ.im|)) *
            ((Cs * m⁻¹) ^ (N + 2) * ((1 + ‖ζ‖) ^ (N + 2))⁻¹ *
              Real.exp ((N + 2 : ℝ) * δ * |ζ.im|)) :=
          mul_le_mul hsc_bd hsinc_pow (norm_nonneg _) (by positivity)
      _ = C_slice * ((1 + ‖ζ‖) ^ N * ((1 + ‖ζ‖) ^ (N + 2))⁻¹) *
            (Real.exp (B * |ζ.im|) * Real.exp ((N + 2 : ℝ) * δ * |ζ.im|)) := by
          dsimp only [C_slice]; ring
      _ ≤ C_slice * 1 * Real.exp (σ * |ζ.im|) := by
          rw [← Real.exp_add, show B * |ζ.im| + (N + 2 : ℝ) * δ * |ζ.im| = σ * |ζ.im| by
            dsimp only [σ]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcancel (by positivity)) (Real.exp_pos _).le
      _ = C_slice * Real.exp (σ * |ζ.im|) := by ring
  have hbl := isBandLimited_of_differentiable_exp_bound hσ_nn hF₀_diff hF₀_mem hF₀_exp
  have hbf_ae : ∀ᵐ k ∂volume, σ < |k| → bochnerFourier (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) k = 0 :=
    (isBandLimited_iff_bochnerFourier hF₀_int hF₀_mem).mp hbl
  have hbf_cont : Continuous fun k : ℝ ↦ bochnerFourier (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) k := by
    rw [show (fun k : ℝ ↦ bochnerFourier (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) k) =
        fun k : ℝ ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          (𝓕 (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) ((2 * Real.pi)⁻¹ • k)) from
      funext (bochnerFourier_eq_smul_fourier _)]
    exact (hF₀_int.continuous_fourier.comp (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))).const_smul
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)
  have hbf_zero : bochnerFourier (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) (-ξ₀) = 0 :=
    continuous_eq_zero_on_open_of_ae (isOpen_lt continuous_const continuous_abs) hbf_cont hbf_ae
      (-ξ₀) (by simpa [abs_neg] using hξ₀)
  have hbinv_zero : bochnerFourierInv (fun y₀ : ℝ ↦ F₀ (y₀ : ℂ)) ξ₀ = 0 := by
    rwa [bochnerFourierInv_eq_bochnerFourier_neg]
  rw [bochnerFourierInv_apply, smul_eq_zero] at hbinv_zero
  have hint0 := hbinv_zero.resolve_left (by positivity :
    ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) ≠ 0)
  rw [← hint0]
  refine integral_congr_ae (.of_forall fun y₀ ↦ ?_)
  simp only [F₀, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm ξ₀ y₀]
  push_cast; rfl

private lemma ae_eq_zero_unit_dir_of_succ {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    {lA qA : Fin (n + 1) → ℤ} {h : (Fin (n + 1) → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    {B C : ℝ} {N : ℕ} (hB : 0 ≤ B) (hC : 0 < C)
    (hPW : ∀ z : Fin (n + 1) → ℂ,
      ‖scalingGComplex A h z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (B * ‖imVec z‖))
    (u : EuclideanSpace ℝ (Fin (n + 1))) (hu : ‖u‖ = 1) :
    ∀ᵐ x ∂volume, B < |⟪u, x⟫_ℝ| →
      (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0 := by
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_norm : ∀ i : Fin (n + 1), ‖e i‖ = 1 := fun i ↦ by
    have hsq : ‖e i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [e, Real.norm_eq_abs, sq_abs, Pi.single_apply]
      calc ∑ m : Fin (n + 1), (if m = i then (1 : ℝ) else 0) ^ 2
          = ∑ m : Fin (n + 1), (if m = i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> norm_num
        _ = 1 := by simp
    nlinarith [norm_nonneg (e i)]
  have he_inner : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)),
      ⟪y, e i⟫_ℝ = y i := fun y i ↦ by
    rw [PiLp.inner_apply]; simp [e, RCLike.inner_apply, Pi.single_apply]
  let Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ℝ ∙ (e 0 - u))ᗮ.reflection
  have hQe0 : Q (e 0) = u := Submodule.reflection_sub (by rw [he_norm 0, hu])
  have hQ_inner_e : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)),
      ⟪Q y, Q (e i)⟫_ℝ = y i := fun y i ↦ by rw [Q.inner_map_map, he_inner]
  let QC_lm : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun w k ↦ ∑ i : Fin (n + 1), (Q (e i) k : ℂ) * w i
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let QC : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) := QC_lm.toContinuousLinearMap
  have hQC_apply : ∀ (w : Fin (n + 1) → ℂ) (k : Fin (n + 1)),
      QC w k = ∑ i : Fin (n + 1), (Q (e i) k : ℂ) * w i := fun _ _ ↦ rfl
  have hQC_real : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      QC (realToComplexVec y) = realToComplexVec (Q y) := fun y ↦ by
    have hy_sum : y = ∑ i : Fin (n + 1), y i • e i := by
      ext k; simp [e, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.single_apply]
    have hQy_sum : Q y = ∑ i : Fin (n + 1), y i • Q (e i) := by
      conv_lhs => rw [hy_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul Q (y i) (e i)
    ext k
    rw [hQC_apply, realToComplexVec_apply, hQy_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      realToComplexVec_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hQC_im : ∀ (y' : Fin n → ℝ) (ζ : ℂ),
      ‖imVec (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
        ζ • realToComplexVec (e 0)))‖ = |ζ.im| := fun y' ζ ↦ by
    have him_eq : imVec (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
        ζ • realToComplexVec (e 0))) = ζ.im • u := by
      ext k
      rw [imVec_apply, PiLp.smul_apply, smul_eq_mul, ← hQe0]
      have hsum : (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
          ζ • realToComplexVec (e 0)) k).im =
          ∑ i : Fin (n + 1), Q (e i) k *
            ((realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) i +
              ζ * realToComplexVec (e 0) i).im) := by
        rw [hQC_apply, Complex.im_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_im]
      rw [hsum, Fintype.sum_eq_single (0 : Fin (n + 1)) fun i hi ↦ ?_]
      · simp [e, realToComplexVec_apply, mul_comm]
      · simp [e, realToComplexVec_apply, hi]
    rw [him_eq, norm_smul, Real.norm_eq_abs, hu, mul_one]
  let gδ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun δ ξ ↦
    scalingG A h ξ *
      ∏ i : Fin (n + 1), (PaperLib.Complex.sinc ((δ : ℂ) * (⟪ξ, Q (e i)⟫_ℝ : ℂ))) ^ (N + 2)
  have hgδ_cont : ∀ δ : ℝ, Continuous (gδ δ) := fun δ ↦
    (continuous_scalingG hAexp hlaw).mul
      (continuous_finsetProd _ fun i _ ↦
        (PaperLib.Complex.continuous_sinc.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).pow (N + 2))
  have hgδ_norm_le : ∀ (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      ‖gδ δ ξ‖ ≤ ‖scalingG A h ξ‖ := fun δ ξ ↦ by
    dsimp only [gδ]
    rw [norm_mul, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
    rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
    rw [← Complex.ofReal_mul]; exact norm_sinc_ofReal_le_one _
  have hgδ_memLp : ∀ δ : ℝ, MemLp (gδ δ) 2 volume := fun δ ↦
    (memLp_scalingG hAexp hAdet hpart hlaw).mono (hgδ_cont δ).aestronglyMeasurable
      (.of_forall (hgδ_norm_le δ))
  obtain ⟨Cs, hCs, hCs_bd⟩ := Complex.exists_norm_sinc_le_inv_add_one_mul_exp_im
  have hgδ_int : ∀ {δ : ℝ}, 0 < δ → Integrable (gδ δ) volume := fun {δ} hδ ↦ by
    let Mg : ℝ := (Real.sqrt (2 * Real.pi) ^ (n + 1))⁻¹
    let φ₁ : ℝ → ℝ := fun r ↦ Cs ^ (N + 2) * (1 + δ * |r|) ^ (-2 : ℝ)
    have hpi_int : Integrable (fun z : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), φ₁ (z i)) volume :=
      Integrable.fintype_prod (fun _ ↦ (integrable_inv_sq_mul_abs hδ).const_mul (Cs ^ (N + 2)))
    have hψ_euc_int : Integrable
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ i : Fin (n + 1), φ₁ (y i)) volume :=
      ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding).mp
        (by simpa [Function.comp_def] using hpi_int)
    have hψ_int : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ i : Fin (n + 1), φ₁ (⟪ξ, Q (e i)⟫_ℝ))
        volume :=
      (MeasureTheory.integrable_comp Q
        (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ i : Fin (n + 1), φ₁ (⟪ξ, Q (e i)⟫_ℝ))).mp
        (by simpa only [Function.comp_def, hQ_inner_e] using hψ_euc_int)
    refine (hψ_int.const_mul Mg).mono' (hgδ_cont δ).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    dsimp only [gδ]; rw [norm_mul, norm_prod]
    exact mul_le_mul (norm_scalingG_le hAexp hpart hlaw ξ)
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_pow]; exact norm_sinc_pow_le_rpow_neg_two hδ hCs_bd (N + 2) (by omega) _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  have hvan_delta : ∀ {δ : ℝ}, 0 < δ → ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      B + (N + 2 : ℝ) * δ < |⟪u, x⟫_ℝ| → bochnerFourierInv (gδ δ) x = 0 := by
    intro δ hδ x hx_gt
    let x' : EuclideanSpace ℝ (Fin (n + 1)) := Q.symm x
    have hx'_eq : Q x' = x := Q.apply_symm_apply x
    have hx'0 : x' 0 = ⟪u, x⟫_ℝ := by
      rw [← hQe0, ← hx'_eq, Q.inner_map_map, real_inner_comm, he_inner]
    let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
      fun ξ ↦ Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • gδ δ ξ
    have hΦ_int : Integrable Φ volume := by
      refine (hgδ_int hδ).norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
      · exact ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)).mul (hgδ_cont δ)).aestronglyMeasurable
      · dsimp only [Φ]
        rw [smul_eq_mul, norm_mul,
          show (⟪ξ, x⟫_ℝ : ℂ) * Complex.I = ((⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by rfl,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 : ∫ ξ, Φ ξ = ∫ y : EuclideanSpace ℝ (Fin (n + 1)), Φ (Q y) :=
      (MeasureTheory.integral_comp Q Φ).symm
    have h2 : ∫ y : EuclideanSpace ℝ (Fin (n + 1)), Φ (Q y) =
        ∫ z : Fin (n + 1) → ℝ, Φ (Q (WithLp.toLp 2 z)) :=
      ((PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding (fun y ↦ Φ (Q y))).symm
    let e_fin := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have h3 : ∫ z : Fin (n + 1) → ℝ, Φ (Q (WithLp.toLp 2 z)) =
        ∫ p : ℝ × (Fin n → ℝ), Φ (Q (WithLp.toLp 2 (e_fin p))) :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.integral_comp'
        (fun z ↦ Φ (Q (WithLp.toLp 2 z)))).symm
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ Φ (Q (WithLp.toLp 2 (e_fin p))))
        (volume.prod volume) := by
      have hQ_int := (MeasureTheory.integrable_comp Q Φ).mpr hΦ_int
      have hz_int := ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding).mpr hQ_int
      exact ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        |>.integrable_comp_emb e_fin.measurableEmbedding).mpr hz_int
    have h_int_eq : (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • gδ δ ξ) = 0 := by
      change ∫ ξ, Φ ξ = 0
      rw [h1, h2, h3, Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
      refine integral_eq_zero_of_ae (.of_forall fun y' ↦ ?_)
      have hinner_eq : ∀ y₀ : ℝ,
          Φ (Q (WithLp.toLp 2 (e_fin (y₀, y')))) =
            (Complex.exp (((∑ j : Fin n, y' j * x' (Fin.succ j)) : ℂ) * Complex.I) *
              ∏ j : Fin n, (PaperLib.Complex.sinc ((δ : ℂ) * (y' j : ℂ))) ^ (N + 2)) *
              (Complex.exp ((y₀ * x' 0 : ℂ) * Complex.I) *
                (scalingGComplex A h (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
                  (y₀ : ℂ) • realToComplexVec (WithLp.toLp 2 (Pi.single 0 (1 : ℝ))))) *
                  (PaperLib.Complex.sinc ((δ : ℂ) * (y₀ : ℂ))) ^ (N + 2))) := fun y₀ ↦ by
        have he_cons : e_fin (y₀, y') = Fin.cons y₀ y' := by
          simp [e_fin, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hQ_inner_x : ⟪Q (WithLp.toLp 2 (Fin.cons y₀ y')), x⟫_ℝ =
            y₀ * x' 0 + ∑ j : Fin n, y' j * x' (Fin.succ j) := by
          rw [← hx'_eq, Q.inner_map_map, PiLp.inner_apply, Fin.sum_univ_succ]
          simp [RCLike.inner_apply, mul_comm]
        have h_sinc_prod :
            (∏ i : Fin (n + 1),
              (PaperLib.Complex.sinc
                ((δ : ℂ) * (⟪Q (WithLp.toLp 2 (Fin.cons y₀ y')), Q (e i)⟫_ℝ : ℂ))) ^
                (N + 2)) =
              (PaperLib.Complex.sinc ((δ : ℂ) * (y₀ : ℂ))) ^ (N + 2) *
                ∏ j : Fin n, (PaperLib.Complex.sinc ((δ : ℂ) * (y' j : ℂ))) ^ (N + 2) := by
          simp_rw [hQ_inner_e]
          simp [Fin.prod_univ_succ]
        have hsc_eq : scalingG A h (Q (WithLp.toLp 2 (Fin.cons y₀ y'))) =
            scalingGComplex A h (QC (realToComplexVec (WithLp.toLp 2 (Fin.cons (0 : ℝ) y')) +
              (y₀ : ℂ) • realToComplexVec (WithLp.toLp 2 (Pi.single 0 (1 : ℝ))))) := by
          change scalingGComplex A h (realToComplexVec (Q (WithLp.toLp 2 (Fin.cons y₀ y')))) = _
          rw [← hQC_real, realToComplexVec_cons_eq]
        dsimp only [Φ, gδ]
        rw [he_cons, smul_eq_mul, hQ_inner_x, h_sinc_prod, hsc_eq]
        push_cast; rw [add_mul, Complex.exp_add]; ring
      have hslice := slice_fourierInv_eq_zero hAexp hpart hlaw hB hC hCs hδ hCs_bd hPW Q QC
        hQC_real hQC_im (ξ₀ := x' 0) (by rwa [hx'0]) y'
      calc ∫ y₀ : ℝ, Φ (Q (WithLp.toLp 2 (e_fin (y₀, y'))))
          = _ := integral_congr_ae (.of_forall hinner_eq)
        _ = 0 := by rw [integral_const_mul, hslice, mul_zero]
    rw [bochnerFourierInv_apply, h_int_eq, smul_zero]
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
  let gkLp : ℕ → L2Space (n + 1) := fun k ↦ (hgδ_memLp (δ k)).toLp (gδ (δ k))
  let gLp : L2Space (n + 1) := scalingGL2 hAexp hAdet hpart hlaw
  have hg_tendsto : Tendsto gkLp atTop (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖gkLp k - gLp‖ ^ 2) atTop (𝓝 0) := by
      have heq_int : ∀ k : ℕ, ‖gkLp k - gLp‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), ‖gδ (δ k) ξ - scalingG A h ξ‖ ^ 2 := fun k ↦ by
        have hre : ‖gkLp k - gLp‖ ^ 2 = RCLike.re ⟪gkLp k - gLp, gkLp k - gLp⟫_ℂ :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        have hg_coe : (⇑gLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] scalingG A h :=
          (memLp_scalingG hAexp hAdet hpart hlaw).coeFn_toLp
        filter_upwards [Lp.coeFn_sub (gkLp k) gLp, (hgδ_memLp (δ k)).coeFn_toLp, hg_coe] with
          ξ hsub hgk hg
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), hsub, Pi.sub_apply, hgk, hg]
      simp_rw [heq_int]
      have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ‖gδ (δ k) ξ - scalingG A h ξ‖ ^ 2) volume := fun k ↦
        (((hgδ_cont (δ k)).sub (continuous_scalingG hAexp hlaw)).norm.pow 2).aestronglyMeasurable
      have hdom_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          4 * ‖scalingG A h ξ‖ ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm
          (continuous_scalingG hAexp hlaw).aestronglyMeasurable).mp
          (memLp_scalingG hAexp hAdet hpart hlaw)).const_mul 4
      have hbd : ∀ k : ℕ, ∀ᵐ ξ ∂volume,
          ‖‖gδ (δ k) ξ - scalingG A h ξ‖ ^ 2‖ ≤ 4 * ‖scalingG A h ξ‖ ^ 2 := fun k ↦
        .of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsub : ‖gδ (δ k) ξ - scalingG A h ξ‖ ≤ 2 * ‖scalingG A h ξ‖ := by
            linarith [norm_sub_le (gδ (δ k) ξ) (scalingG A h ξ), hgδ_norm_le (δ k) ξ]
          calc ‖gδ (δ k) ξ - scalingG A h ξ‖ ^ 2
              ≤ (2 * ‖scalingG A h ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
            _ = 4 * ‖scalingG A h ξ‖ ^ 2 := by ring
      have hpt : ∀ᵐ ξ ∂volume,
          Tendsto (fun k : ℕ ↦ ‖gδ (δ k) ξ - scalingG A h ξ‖ ^ 2) atTop (𝓝 0) :=
        .of_forall fun ξ ↦ by
          have hδ0 : Tendsto δ atTop (𝓝 0) := by
            simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hprod : Tendsto (fun k : ℕ ↦
              ∏ i : Fin (n + 1),
                (PaperLib.Complex.sinc ((δ k : ℂ) * (⟪ξ, Q (e i)⟫_ℝ : ℂ))) ^ (N + 2))
              atTop (𝓝 1) := by
            have hp := tendsto_finsetProd Finset.univ fun i _ ↦ by
              have harg0 : Tendsto (fun k : ℕ ↦ (δ k : ℂ) * (⟪ξ, Q (e i)⟫_ℝ : ℂ)) atTop (𝓝 0) := by
                simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hδ0).mul_const
                  (⟪ξ, Q (e i)⟫_ℝ : ℂ)
              have hs := (PaperLib.Complex.continuous_sinc.tendsto 0).comp harg0
              rw [PaperLib.Complex.sinc_zero] at hs
              simpa using hs.pow (N + 2)
            simpa only [Finset.prod_const, one_pow] using hp
          have hgk_lim : Tendsto (fun k : ℕ ↦ gδ (δ k) ξ) atTop (𝓝 (scalingG A h ξ)) := by
            simpa [gδ] using hprod.const_mul (scalingG A h ξ)
          simpa [sub_self] using ((hgk_lim.sub_const (scalingG A h ξ)).norm).pow 2
      simpa using tendsto_integral_of_dominated_convergence
        (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ 4 * ‖scalingG A h ξ‖ ^ 2)
        hmeas hdom_int hbd hpt
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hφ_tend : Tendsto (fun k : ℕ ↦ (fourierL2 (n + 1)).symm (gkLp k)) atTop
      (𝓝 (scalingPhi hAexp hAdet hpart hlaw)) := by
    change Tendsto _ atTop (𝓝 ((fourierL2 (n + 1)).symm gLp))
    exact ((fourierL2 (n + 1)).symm.continuous.tendsto gLp).comp hg_tendsto
  obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hφ_tend).exists_seq_tendsto_ae
  have hae_van : ∀ k : ℕ, ∀ᵐ x ∂volume, B + (N + 2 : ℝ) * δ k < |⟪u, x⟫_ℝ| →
      ((fourierL2 (n + 1)).symm (gkLp k) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0 := fun k ↦ by
    have hcoe := (hgδ_int (hδ_pos k)).coeFn_bochnerPlancherelEquiv_symm_toLp (hgδ_memLp (δ k))
    rw [← fourierL2_def (n + 1)] at hcoe
    filter_upwards [hcoe] with x hx hlt; rw [hx]; exact hvan_delta (hδ_pos k) x hlt
  filter_upwards [hae_lim, ae_all_iff.mpr hae_van] with x hlim hvan hlt
  have hδ_tend : Tendsto (fun i : ℕ ↦ B + (N + 2 : ℝ) * δ (ns i)) atTop (𝓝 B) := by
    have h0' : Tendsto δ atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.add ((h0'.comp hns.tendsto_atTop).const_mul (N + 2 : ℝ))
  have hev_zero : ∀ᶠ i in atTop,
      ((fourierL2 (n + 1)).symm (gkLp (ns i)) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0 := by
    filter_upwards [hδ_tend.eventually (gt_mem_nhds hlt)] with i hi; exact hvan (ns i) hi
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev_zero.mono fun _ hi ↦ hi.symm))

/-- Compact-support radius existence: there exists `B ≥ 0` such that `scalingPhi` vanishes almost
everywhere outside the closed ball of radius `B`. -/
theorem exists_radius_ae_eq_zero_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ t ∂volume,
      B < ‖t‖ → (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 := by
  cases d with
  | zero =>
    refine ⟨0, le_rfl, .of_forall fun t ht ↦ ?_⟩
    rw [Subsingleton.elim t 0, norm_zero] at ht; exact False.elim (lt_irrefl 0 ht)
  | succ n =>
    obtain ⟨C, N, B, hC, hB, hPW⟩ := norm_scalingGComplex_le_paleyWiener hAexp hlaw
    let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.sphere 0 1
    obtain ⟨T, hTc, hTsub, hSsub⟩ := TopologicalSpace.exists_countable_dense_subset S
    have hae_T : ∀ᵐ x ∂volume, ∀ u ∈ T, B < |⟪u, x⟫_ℝ| →
        (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x = 0 := by
      rw [ae_ball_iff hTc]
      intro u hu
      exact ae_eq_zero_unit_dir_of_succ hAexp hAdet hpart hlaw hB hC hPW u
        (mem_sphere_zero_iff_norm.mp (hTsub hu))
    refine ⟨B, hB, ?_⟩
    filter_upwards [hae_T] with x hx hBx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hB hBx
    let v : EuclideanSpace ℝ (Fin (n + 1)) := ‖x‖⁻¹ • x
    have hv_mem : v ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hv_val : B < |⟪v, x⟫_ℝ| := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hx_pos.ne', one_mul, abs_of_pos hx_pos]
      exact hBx
    let f_dir : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ |⟪u, x⟫_ℝ|
    have hU_nhds : f_dir ⁻¹' Set.Ioi B ∈ 𝓝 v :=
      (isOpen_Ioi.preimage (continuous_id.inner continuous_const).abs).mem_nhds hv_val
    obtain ⟨u, huU, huT⟩ :=
      (mem_closure_iff_nhds.mp (hSsub hv_mem)) (f_dir ⁻¹' Set.Ioi B) hU_nhds
    exact hx u huT huU

/-- A chosen nonnegative support radius `B` outside which `scalingPhi` vanishes almost
everywhere. -/
def scalingSupportRadius {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : ℝ :=
  (exists_radius_ae_eq_zero_scalingPhi hAexp hAdet hpart hlaw).choose

/-- Nonnegativity of `scalingSupportRadius`. -/
theorem scalingSupportRadius_nonneg {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    0 ≤ scalingSupportRadius hAexp hAdet hpart hlaw :=
  (exists_radius_ae_eq_zero_scalingPhi hAexp hAdet hpart hlaw).choose_spec.1

/-- `scalingPhi` vanishes almost everywhere outside the closed ball of radius
`scalingSupportRadius`. -/
theorem ae_eq_zero_of_lt_norm_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∀ᵐ t ∂volume, scalingSupportRadius hAexp hAdet hpart hlaw < ‖t‖ →
      (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 :=
  (exists_radius_ae_eq_zero_scalingPhi hAexp hAdet hpart hlaw).choose_spec.2

/-- A canonical compactly supported measurable representative of `scalingPhi` obtained by
restricting `scalingPhi` to `closedBall 0 (scalingSupportRadius ...)`. -/
def compactScalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : EuclideanSpace ℝ (Fin d) → ℂ :=
  (Metric.closedBall 0 (scalingSupportRadius hAexp hAdet hpart hlaw)).indicator
    (scalingPhi hAexp hAdet hpart hlaw)
/-- Definitional unfolding of `compactScalingPhi`. -/
theorem compactScalingPhi_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    compactScalingPhi hAexp hAdet hpart hlaw =
      (Metric.closedBall 0 (scalingSupportRadius hAexp hAdet hpart hlaw)).indicator
        (scalingPhi hAexp hAdet hpart hlaw) := rfl

/-- `compactScalingPhi` has compact support. -/
theorem hasCompactSupport_compactScalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    HasCompactSupport (compactScalingPhi hAexp hAdet hpart hlaw) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    Set.support_indicator_subset

/-- `compactScalingPhi` is measurable. -/
theorem measurable_compactScalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    Measurable (compactScalingPhi hAexp hAdet hpart hlaw) :=
  (Lp.stronglyMeasurable _).measurable.indicator measurableSet_closedBall

/-- `compactScalingPhi` agrees almost everywhere with `scalingPhi`. -/
theorem compactScalingPhi_ae_eq_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    compactScalingPhi hAexp hAdet hpart hlaw =ᵐ[volume]
      (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) := by
  filter_upwards [ae_eq_zero_of_lt_norm_scalingPhi hAexp hAdet hpart hlaw] with t ht
  rw [compactScalingPhi_def]
  by_cases hmem : t ∈ Metric.closedBall 0 (scalingSupportRadius hAexp hAdet hpart hlaw)
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem; exact (ht hmem).symm

/-- Topological support inclusion for `compactScalingPhi`. -/
theorem tsupport_compactScalingPhi_subset_closedBall {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    tsupport (compactScalingPhi hAexp hAdet hpart hlaw) ⊆
      Metric.closedBall 0 (scalingSupportRadius hAexp hAdet hpart hlaw) :=
  Metric.isClosed_closedBall.closure_subset_iff.mpr Set.support_indicator_subset

/-- The scaling function `scalingPhi` admits a compactly supported measurable representative in
`L²(ℝ^d)`. -/
theorem exists_compactSupport_ae_eq_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ φc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport φc ∧ Measurable φc ∧
      φc =ᵐ[volume] (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨compactScalingPhi hAexp hAdet hpart hlaw,
    hasCompactSupport_compactScalingPhi hAexp hAdet hpart hlaw,
    measurable_compactScalingPhi hAexp hAdet hpart hlaw,
    compactScalingPhi_ae_eq_scalingPhi hAexp hAdet hpart hlaw⟩

end CompactSupportProof

end Papers.arxiv_1608_00208
