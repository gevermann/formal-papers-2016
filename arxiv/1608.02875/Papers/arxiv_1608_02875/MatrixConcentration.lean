module

/- Source paper attribution (adapted work):
   Adapted from: Haishan Ye, Luo Luo, Zhihua Zhang, "Revisiting Sub-sampled Newton Methods",
   arXiv:1608.02875v2, https://arxiv.org/abs/1608.02875. Copyright (c) 2016 Haishan Ye, Luo Luo,
   Zhihua Zhang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02875.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Matrix Concentration for Subsampled Hessians, Uniform Coherence, and Iterative Refinement

Sampling and linear-algebraic building blocks for *Revisiting Sub-sampled Newton Methods*
(`arXiv:1608.02875v2`, submitted 2016-09-05), over `EuclideanSpace ℝ (Fin p)` and
`Matrix (Fin m) (Fin n) ℝ` with `Matrix.Norms.L2Operator` and `MatrixOrder`:

1. **Uniform index sampling space & subsampled Hessian**: `uniformIndexPMF`,
   `uniformIndexProductMeasure`, `subsampledHessian`, and their
   expectation, independence, symmetry, positive-semidefiniteness, and norm-bound APIs.
2. **Subsampled Hessian concentration (Lemma 12)**:
   `probReal_norm_subsampledHessian_sub_le` (Matrix Bernstein),
   `probReal_lambdaMin_subsampledHessian_ge` (repaired Matrix Chernoff lower tail),
   `probReal_subsampledHessian_bounds_union` (general `c > 0` union bound), and
   `probReal_subsampledHessian_bounds_of_le_sigma` (joint `1 - δ` bound for `c ≤ σ`).
3. **Uniform-coherence subspace embedding & Gram Loewner bounds (Corollary 6)**:
   `probReal_uniform_subspaceEmbedding`,
   `injective_toEuclideanLin_of_hessianMatrix_eq_smul_transpose_mul`, and
   `probReal_uniform_subsampledGram_loewner`.
4. **Loewner sandwich positivity & iterative refinement (Lemma 13)**:
   `posDef_of_loewner_sandwich`, `refineSeq`,
   `refineSeq_contract`, `refineSeq_contract_zero`, and
   `refineSeq_contract_rev`.

## Main declarations

- **Sampling & subsampled Hessian**: `uniformIndexPMF`,
  `uniformIndexPMF_def`, `uniformIndexPMF_apply`,
  `uniformIndexPMF_toReal`, `uniformIndexProductMeasure`,
  `uniformIndexProductMeasure_def`,
  `instIsProbabilityMeasureUniformIndexProductMeasure`,
  `uniformIndexProductMeasure_eval_integral`,
  `uniformIndexProductMeasure_eval_iIndepFun`, `subsampledHessian`,
  `subsampledHessian_def`, `isSymm_subsampledHessian`,
  `posSemidef_subsampledHessian`, `norm_subsampledHessian_le`.
- **Lemma 12 (subsampled Hessian bounds)**:
  `probReal_norm_subsampledHessian_sub_le`,
  `probReal_lambdaMin_subsampledHessian_ge`,
  `probReal_subsampledHessian_bounds_union`,
  `probReal_subsampledHessian_bounds_of_le_sigma`.
- **Uniform-coherence subspace embedding**: `probReal_uniform_subspaceEmbedding`,
  `injective_toEuclideanLin_of_hessianMatrix_eq_smul_transpose_mul`,
  `probReal_uniform_subsampledGram_loewner`.
- **Lemma 13 (iterative refinement)**: `posDef_of_loewner_sandwich`,
  `refineSeq`, `refineSeq_zero`, `refineSeq_succ`,
  `refineSeq_one_zero`, `refineSeq_contract`,
  `refineSeq_contract_zero`, `refineSeq_contract_rev`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`):
- Sec. 2.2 & Sec. 4 (Corollary 6): `probReal_uniform_subspaceEmbedding`,
  `probReal_uniform_subsampledGram_loewner`.
- Appendix A, Lemma 12: `uniformIndexPMF`, `uniformIndexProductMeasure`, `subsampledHessian`,
  `probReal_norm_subsampledHessian_sub_le`, `probReal_lambdaMin_subsampledHessian_ge`,
  `probReal_subsampledHessian_bounds_union`, `probReal_subsampledHessian_bounds_of_le_sigma`.
- Appendix A, Lemma 13: `posDef_of_loewner_sandwich`, `refineSeq`,
  `refineSeq_contract`, `refineSeq_contract_zero`, `refineSeq_contract_rev`.

## Formalization Notes

Three statement discrepancies in `inexct_newton.tex` are repaired in this module (see `README.md`,
Notes 1–3):
1. Appendix A (Lemma 12): the Matrix Chernoff sample-size threshold omits the denominator factor of
   `2` (`2 * K * log (p / δ) / (σ * ε ^ 2)` rather than `K * log (2 * p / δ) / (σ * ε ^ 2)`), and
   the statement omits explicit probability thresholds (`1 - δ` individually / `1 - 2 * δ` by union
   bound for general `c > 0`, or `1 - δ` jointly via Weyl perturbation when `c ≤ σ`).
2. Appendix A (Lemma 13): the residual-correction update writes
   `x^{(t+1)} = x^{(t)} + B^{-1}(A x^{(t)} - b)` with a `+` sign instead of `-`; the
   contracting update is `x^{(t+1)} = x^{(t)} - B^{-1}(A x^{(t)} - b)`.
3. Section 4 (Theorems 4–5, Corollary 6, Appendix D): inverting the reversed Loewner relation
   `(1 - ε) • A ≤ B ≤ (1 + ε) • A` gives `(1 - ε / (1 - ε)) • B ≤ A ≤ (1 + ε / (1 - ε)) • B`,
   requiring `0 < ε < 1 / 2` and yielding the sharp contraction ratio `ε / (1 - ε)` rather than `ε`.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Uniform Index Sampling Space and Subsampled Hessian -/

section UniformSamplingAndSubsampledHessian

/-- Uniform probability mass function on `Fin n` when `NeZero n`. -/
def uniformIndexPMF (n : ℕ) [NeZero n] : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n))

/-- Definitional unfolding of `uniformIndexPMF`. -/
theorem uniformIndexPMF_def (n : ℕ) [NeZero n] :
    uniformIndexPMF n = PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
        (ENNReal.natCast_ne_top n)) := by rfl

/-- Pointwise mass evaluation of `uniformIndexPMF`. -/
@[simp, grind =]
theorem uniformIndexPMF_apply (n : ℕ) [NeZero n] (i : Fin n) :
    uniformIndexPMF n i = (n : ℝ≥0∞)⁻¹ := by
  simp [uniformIndexPMF_def]

/-- Real-valued mass evaluation of `uniformIndexPMF`. -/
theorem uniformIndexPMF_toReal (n : ℕ) [NeZero n] (i : Fin n) :
    (uniformIndexPMF n i).toReal = (n : ℝ)⁻¹ := by
  rw [uniformIndexPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- I.i.d. uniform sampling product measure on `Fin sCard → Fin n`. -/
def uniformIndexProductMeasure (n sCard : ℕ) [NeZero n] : Measure (Fin sCard → Fin n) :=
  Measure.pi fun _ : Fin sCard ↦ (uniformIndexPMF n).toMeasure

/-- Definitional unfolding of `uniformIndexProductMeasure`. -/
theorem uniformIndexProductMeasure_def (n sCard : ℕ) [NeZero n] :
    uniformIndexProductMeasure n sCard =
      Measure.pi fun _ : Fin sCard ↦ (uniformIndexPMF n).toMeasure := by rfl

/-- `uniformIndexProductMeasure n sCard` is a probability measure. -/
instance instIsProbabilityMeasureUniformIndexProductMeasure (n sCard : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformIndexProductMeasure n sCard) := by
  rw [uniformIndexProductMeasure_def]; infer_instance

/-- Coordinate evaluation expectation under `uniformIndexProductMeasure n sCard`. -/
theorem uniformIndexProductMeasure_eval_integral {n sCard : ℕ} [NeZero n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Fin n → E) (j : Fin sCard) :
    ∫ ω, g (ω j) ∂(uniformIndexProductMeasure n sCard) = (n : ℝ)⁻¹ • ∑ i : Fin n, g i := by
  have hmp := measurePreserving_eval (fun _ : Fin sCard ↦ (uniformIndexPMF n).toMeasure) j
  have hg_meas : AEStronglyMeasurable g (uniformIndexPMF n).toMeasure := by
    rw [show g = fun a ↦ ∑ i : Fin n, ({i} : Set (Fin n)).indicator (fun _ ↦ g i) a from by
      ext a; simp [Set.indicator_apply]]
    exact Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦
      aestronglyMeasurable_const.indicator (measurableSet_singleton i)
  have heq : ∫ ω, g (ω j) ∂(uniformIndexProductMeasure n sCard) =
      ∫ i, g i ∂(uniformIndexPMF n).toMeasure := by
    rw [uniformIndexProductMeasure_def]
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map (measurable_pi_apply j).aemeasurable
      (hmp.map_eq.symm ▸ hg_meas)).symm
  rw [heq, PMF.integral_eq_sum]
  simp_rw [uniformIndexPMF_toReal, ← Finset.smul_sum]

/-- Mutual independence of coordinate projections under `uniformIndexProductMeasure n sCard`. -/
theorem uniformIndexProductMeasure_eval_iIndepFun (n sCard : ℕ) [NeZero n] :
    iIndepFun (fun (j : Fin sCard) (ω : Fin sCard → Fin n) ↦ ω j)
      (uniformIndexProductMeasure n sCard) := by
  rw [uniformIndexProductMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin sCard) ↦ (id : Fin n → Fin n))
    (fun _ ↦ aemeasurable_id)

/-- Subsampled Hessian `(sCard : ℝ)⁻¹ • ∑ j : Fin sCard, hessianMatrix (f (ω j)) x` at `x`. -/
def subsampledHessian {n p sCard : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (ω : Fin sCard → Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, hessianMatrix (f (ω j)) x

/-- Definitional unfolding of `subsampledHessian`. -/
theorem subsampledHessian_def {n p sCard : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (ω : Fin sCard → Fin n) :
    subsampledHessian f x ω = (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, hessianMatrix (f (ω j)) x := by rfl

/-- Symmetry of `subsampledHessian` when every component Hessian is symmetric. -/
theorem isSymm_subsampledHessian {n p sCard : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hsym : ∀ i : Fin n, (hessianMatrix (f i) x).IsSymm) (ω : Fin sCard → Fin n) :
    (subsampledHessian f x ω).IsSymm := by
  rw [subsampledHessian_def]
  exact (Finset.sum_induction (fun j ↦ hessianMatrix (f (ω j)) x) Matrix.IsSymm
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero (fun j _ ↦ hsym (ω j))).smul _

/-- Positive semidefiniteness of `subsampledHessian` when every component Hessian is PSD. -/
theorem posSemidef_subsampledHessian {n p sCard : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) x).PosSemidef) (ω : Fin sCard → Fin n) :
    (subsampledHessian f x ω).PosSemidef := by
  rw [subsampledHessian_def]
  exact (Finset.sum_induction (fun j ↦ hessianMatrix (f (ω j)) x) Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero (fun j _ ↦ hpsd (ω j))).smul
    (inv_nonneg.mpr (Nat.cast_nonneg sCard))

/-- Operator-norm bound `‖subsampledHessian f x ω‖ ≤ K` under `HasComponentHessianBound f x K`
with `0 ≤ K`. -/
theorem norm_subsampledHessian_le {n p sCard : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K : ℝ}
    (hK : HasComponentHessianBound f x K) (hK0 : 0 ≤ K) (ω : Fin sCard → Fin n) :
    ‖subsampledHessian f x ω‖ ≤ K := by
  rw [subsampledHessian_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg sCard))]
  by_cases hs : sCard = 0
  · subst hs; simpa using hK0
  · have hs_pos : (0 : ℝ) < sCard := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    calc (sCard : ℝ)⁻¹ * ‖∑ j : Fin sCard, hessianMatrix (f (ω j)) x‖
        ≤ (sCard : ℝ)⁻¹ * ∑ j : Fin sCard, ‖hessianMatrix (f (ω j)) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hs_pos.le)
      _ ≤ (sCard : ℝ)⁻¹ * ∑ _j : Fin sCard, K :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ (hasComponentHessianBound_iff.mp hK) (ω j))
            (inv_nonneg.mpr hs_pos.le)
      _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]

end UniformSamplingAndSubsampledHessian

/-! ### 2. Loewner Order and Subsampled Hessian Helpers -/

section Helpers

private lemma loewner_smul_le_smul {d : Type*}
    {A B : Matrix d d ℝ} {c : ℝ} (hc : 0 ≤ c) (hAB : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hAB).smul hc

private lemma loewner_smul_mono_left {d : Type*}
    {A : Matrix d d ℝ} (hA : A.PosSemidef) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    c₁ • A ≤ c₂ • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact hA.smul (sub_nonneg.mpr hc)

private lemma loewner_conjTranspose_mul_mul {m n : Type*} [Fintype m]
    [Finite n] {A B : Matrix m m ℝ} (X : Matrix m n ℝ) (hAB : A ≤ B) :
    Xᴴ * A * X ≤ Xᴴ * B * X := by
  cases nonempty_fintype n
  rw [Matrix.le_iff, show Xᴴ * B * X - Xᴴ * A * X = Xᴴ * (B - A) * X by
    rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same X

private lemma l2_opNorm_one_fin {p : ℕ} [NeZero p] :
    ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = 1 := by
  rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one]

private lemma sum_centered_sq_le_sq_smul_one {n p : ℕ} [NeZero n] [NeZero p]
    {A : Fin n → Matrix (Fin p) (Fin p) ℝ} (hAs : ∀ i, (A i).IsSymm)
    {K : ℝ} (hK : ∀ i, ‖A i‖ ≤ K) :
    let μ := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    (n : ℝ)⁻¹ • ∑ i : Fin n, (A i - μ) ^ 2 ≤ K ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  intro μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsumA : ∑ i : Fin n, A i = (n : ℝ) • μ := by
    simp [μ, smul_smul, mul_inv_cancel₀ hn_pos.ne']
  have hμs : μ.IsSymm :=
    (Finset.sum_induction A Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.isSymm_zero (fun i _ ↦ hAs i)).smul _
  have hvar_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, (A i - μ) ^ 2 =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, A i ^ 2) - μ ^ 2 := by
    have hterm (i : Fin n) : (A i - μ) ^ 2 = A i ^ 2 - A i * μ - μ * A i + μ ^ 2 := by
      simp only [sq, sub_mul, mul_sub]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, hsumA]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← sq]
    abel
  have hμ2_psd : (0 : Matrix (Fin p) (Fin p) ℝ) ≤ μ ^ 2 := by
    rw [Matrix.nonneg_iff_posSemidef, sq,
      show μ * μ = μᴴ * μ from by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hμs.eq]]
    exact Matrix.posSemidef_conjTranspose_mul_self μ
  have hle_avg : (n : ℝ)⁻¹ • ∑ i : Fin n, (A i - μ) ^ 2 ≤ (n : ℝ)⁻¹ • ∑ i : Fin n, A i ^ 2 := by
    rw [hvar_eq, Matrix.le_iff]
    simpa [sub_sub_cancel_left] using Matrix.nonneg_iff_posSemidef.mp hμ2_psd
  have hterm_le (i : Fin n) : A i ^ 2 ≤ K ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hsq_symm : (A i ^ 2).IsSymm := by
      rw [sq, Matrix.IsSymm, Matrix.transpose_mul, (hAs i).eq]
    rw [← hsq_symm.lambdaMax_le_iff_le_smul_one]
    exact hsq_symm.lambdaMax_le_norm.trans
      ((norm_pow_le' (A i) (by decide : 0 < 2)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hK i) 2))
  refine hle_avg.trans ?_
  have hsum_le : ∑ i : Fin n, A i ^ 2 ≤
      ∑ _i : Fin n, K ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
    exact Finset.sum_induction (fun i ↦ K ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - A i ^ 2)
      Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
      fun i _ ↦ Matrix.le_iff.mp (hterm_le i)
  refine (loewner_smul_le_smul (inv_nonneg.mpr hn_pos.le) hsum_le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]

end Helpers

/-! ### 3. Subsampled Hessian Concentration (Lemma 12) -/

section MatrixConcentrationLemma1

private lemma bernstein_tail_le_delta {p : ℕ} [NeZero p] {K δ ε c sR vNorm b : ℝ}
    (hK0 : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hc0 : 0 < c)
    (hs_pos : 0 < sR) (hbig : ε * c < 2 * K) (hb_eq : b = 2 * K / sR)
    (hv_eq : vNorm = K ^ 2 / sR)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (c ^ 2 * ε ^ 2) ≤ sR) :
    4 * (p : ℝ) * Real.exp (-((ε * c) ^ 2 / 2) / (vNorm + b * (ε * c) / 3)) ≤ δ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) / δ) :=
    Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))
  have hdenom_pos : 0 < vNorm + b * (ε * c) / 3 := by
    rw [hv_eq, hb_eq]; positivity
  have hdenom_le : vNorm + b * (ε * c) / 3 ≤ (7 / 3 : ℝ) * (K ^ 2 / sR) := by
    rw [hv_eq, hb_eq]
    have hmul : (2 * K / sR) * (ε * c) / 3 ≤ (2 * K / sR) * (2 * K) / 3 := by gcongr
    linarith [show K ^ 2 / sR + (2 * K / sR) * (2 * K) / 3 = (7 / 3 : ℝ) * (K ^ 2 / sR) by ring]
  have hexp_le : -((ε * c) ^ 2 / 2) / (vNorm + b * (ε * c) / 3) ≤
      -3 * Real.log (2 * (p : ℝ) / δ) := by
    have h1 : (24 / 7 : ℝ) * Real.log (2 * (p : ℝ) / δ) ≤
        ((ε * c) ^ 2 / 2) / ((7 / 3 : ℝ) * (K ^ 2 / sR)) := by
      have hm := mul_le_mul_of_nonneg_right hs_card (by positivity :
        0 ≤ (3 / 14 : ℝ) * (c ^ 2 * ε ^ 2 / K ^ 2))
      refine le_of_eq_of_le ?_ (hm.trans_eq ?_)
      · field_simp [hK0.ne', hc0.ne', hε0.ne']; ring
      · field_simp [hK0.ne', hs_pos.ne']; ring
    have h2 : ((ε * c) ^ 2 / 2) / ((7 / 3 : ℝ) * (K ^ 2 / sR)) ≤
        ((ε * c) ^ 2 / 2) / (vNorm + b * (ε * c) / 3) :=
      div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
    have h3 : (3 : ℝ) * Real.log (2 * (p : ℝ) / δ) ≤
        (24 / 7 : ℝ) * Real.log (2 * (p : ℝ) / δ) := by nlinarith [hlog_pos]
    rw [neg_div]; linarith
  have hexp3 : Real.exp (-3 * Real.log (2 * (p : ℝ) / δ)) = (δ / (2 * (p : ℝ))) ^ 3 := by
    rw [show (-3 : ℝ) * Real.log (2 * (p : ℝ) / δ) =
        -((3 : ℕ) * Real.log (2 * (p : ℝ) / δ)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]
  have hmul4 : 4 * (p : ℝ) * (δ / (2 * (p : ℝ))) ^ 3 ≤ δ := by
    have hstep : 4 * (p : ℝ) * (δ / (2 * (p : ℝ))) ^ 3 =
        δ * (δ ^ 2 / (2 * (p : ℝ) ^ 2)) := by field_simp [hp_pos.ne']; ring
    rw [hstep]
    have hfrac : δ ^ 2 / (2 * (p : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [hδ0.le, hδ1.le, hp_ge]
    nlinarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)).trans
    (by rw [hexp3]; exact hmul4)

/-- Matrix Bernstein operator-norm concentration for the subsampled Hessian around
`hessianMatrix (finiteSumObj f) x` (Lemma 12, Bernstein part). -/
theorem probReal_norm_subsampledHessian_sub_le {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K δ ε c : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hc0 : 0 < c)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (c ^ 2 * ε ^ 2) ≤ (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | ‖subsampledHessian f x ω - hessianMatrix (finiteSumObj f) x‖ ≤ ε * c} := by
  let μ := uniformIndexProductMeasure n sCard
  let A : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ hessianMatrix (f i) x
  let Hbar : Matrix (Fin p) (Fin p) ℝ := hessianMatrix (finiteSumObj f) x
  have hAs (i : Fin n) : (A i).IsSymm := isSymm_hessianMatrix (hf_diff i) (hg_diff i)
  have hHbar_eq : Hbar = (n : ℝ)⁻¹ • ∑ i : Fin n, A i := hessianMatrix_avg_eq f hf_diff hg_diff
  have hHbar_norm : ‖Hbar‖ ≤ K :=
    hK.norm_hessianMatrix_finiteSumObj_le hK0.le hf_diff hg_diff
  by_cases hbig : 2 * K ≤ ε * c
  · have huniv : {ω : Fin sCard → Fin n |
        ‖subsampledHessian f x ω - Hbar‖ ≤ ε * c} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      calc ‖subsampledHessian f x ω - Hbar‖
          ≤ ‖subsampledHessian f x ω‖ + ‖Hbar‖ := norm_sub_le _ _
        _ ≤ K + K := add_le_add (norm_subsampledHessian_le hK hK0.le ω) hHbar_norm
        _ ≤ ε * c := by linarith
    rw [show (uniformIndexProductMeasure n sCard).real
        {ω | ‖subsampledHessian f x ω - Hbar‖ ≤ ε * c} = 1 from by
      rw [huniv, probReal_univ]]
    linarith
  · push Not at hbig
    have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
    have hlog_gt : 1 < 2 * (p : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by nlinarith)
    have hlog_pos : 0 < Real.log (2 * (p : ℝ) / δ) := Real.log_pos hlog_gt
    have hs_pos_r : (0 : ℝ) < sCard :=
      lt_of_lt_of_le (by positivity) hs_card
    have hs_ne : (sCard : ℝ) ≠ 0 := hs_pos_r.ne'
    have hHbar_symm : Hbar.IsSymm := by
      rw [hHbar_eq]
      exact (Finset.sum_induction A Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.isSymm_zero (fun i _ ↦ hAs i)).smul _
    let Z : Fin sCard → (Fin sCard → Fin n) → Matrix (Fin p) (Fin p) ℝ :=
      fun j ω ↦ (sCard : ℝ)⁻¹ • (A (ω j) - Hbar)
    have hZ_ind : iIndepFun Z μ :=
      (uniformIndexProductMeasure_eval_iIndepFun n sCard).comp
        (fun _ i ↦ (sCard : ℝ)⁻¹ • (A i - Hbar)) (fun _ ↦ measurable_of_finite _)
    have hZ_meas (j : Fin sCard) : AEMeasurable (Z j) μ :=
      (measurable_of_finite (Z j)).aemeasurable
    let b : ℝ := 2 * K / (sCard : ℝ)
    have hb0 : 0 ≤ b := by positivity
    have hZ_symm (j : Fin sCard) (_hj : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, (Z j ω).IsSymm :=
      Filter.Eventually.of_forall fun ω ↦ ((hAs (ω j)).sub hHbar_symm).smul _
    have hZ_mean (j : Fin sCard) (_hj : j ∈ Finset.univ) : ∫ ω, Z j ω ∂μ = 0 := by
      rw [uniformIndexProductMeasure_eval_integral (fun i ↦ (sCard : ℝ)⁻¹ • (A i - Hbar)) j,
        ← Finset.smul_sum, smul_comm]
      have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, (A i - Hbar) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul, ← hHbar_eq, sub_self]
      rw [havg, smul_zero]
    have hZ_bdd (j : Fin sCard) (_hj : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ b :=
      Filter.Eventually.of_forall fun ω ↦ by
        rw [show Z j ω = (sCard : ℝ)⁻¹ • (A (ω j) - Hbar) from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hs_pos_r.le)]
        have hdiff : ‖A (ω j) - Hbar‖ ≤ 2 * K := by
          calc ‖A (ω j) - Hbar‖ ≤ ‖A (ω j)‖ + ‖Hbar‖ := norm_sub_le _ _
            _ ≤ K + K := add_le_add (hasComponentHessianBound_iff.mp hK (ω j)) hHbar_norm
            _ = 2 * K := by ring
        calc (sCard : ℝ)⁻¹ * ‖A (ω j) - Hbar‖ ≤ (sCard : ℝ)⁻¹ * (2 * K) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs_pos_r.le)
          _ = b := by simp [b, div_eq_inv_mul, mul_comm]
    let V : Matrix (Fin p) (Fin p) ℝ := (K ^ 2 / (sCard : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)
    have hV_pos : 0 < K ^ 2 / (sCard : ℝ) := by positivity
    have hV_psd : V.PosSemidef := PosDef.one.posSemidef.smul hV_pos.le
    have hV_le : ∑ j ∈ (Finset.univ : Finset (Fin sCard)), ∫ ω, (Z j ω) ^ 2 ∂μ ≤ V := by
      have hsingle (j : Fin sCard) : ∫ ω, (Z j ω) ^ 2 ∂μ =
          ((sCard : ℝ)⁻¹) ^ 2 • ((n : ℝ)⁻¹ • ∑ i : Fin n, (A i - Hbar) ^ 2) := by
        have hsq (i : Fin n) : ((sCard : ℝ)⁻¹ • (A i - Hbar)) ^ 2 =
            ((sCard : ℝ)⁻¹) ^ 2 • (A i - Hbar) ^ 2 := by
          simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [uniformIndexProductMeasure_eval_integral
          (fun i ↦ ((sCard : ℝ)⁻¹ • (A i - Hbar)) ^ 2) j]
        simp_rw [hsq]; rw [← Finset.smul_sum, smul_comm]
      simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hcoef : (sCard : ℝ) * (sCard : ℝ)⁻¹ ^ 2 = (sCard : ℝ)⁻¹ := by
        field_simp [hs_ne]
      rw [hcoef]
      have hvar := sum_centered_sq_le_sq_smul_one hAs (fun i ↦ hasComponentHessianBound_iff.mp hK i)
      dsimp only at hvar; rw [← hHbar_eq] at hvar
      refine (loewner_smul_le_smul (inv_nonneg.mpr hs_pos_r.le) hvar).trans_eq ?_
      rw [smul_smul, mul_comm, ← div_eq_mul_inv]
    have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas hb0 hZ_symm hZ_mean hZ_bdd
      hV_psd hV_le (s := ε * c) (by positivity) (Or.inl (by positivity))
    have hV_dim : V.intrinsicDim = (p : ℝ) := by
      rw [Matrix.intrinsicDim_smul_of_pos _ hV_pos, Matrix.intrinsicDim_one, Fintype.card_fin]
    have hV_norm : ‖V‖ = K ^ 2 / (sCard : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hV_pos.le, l2_opNorm_one_fin, mul_one]
    have hprob_tail : 4 * V.intrinsicDim *
        Real.exp (-((ε * c) ^ 2 / 2) / (‖V‖ + b * (ε * c) / 3)) ≤ δ := by
      rw [hV_dim]
      exact bernstein_tail_le_delta hK0 hδ0 hδ1 hε0 hc0 hs_pos_r hbig rfl hV_norm hs_card
    have hsum_eq (ω : Fin sCard → Fin n) :
        ∑ j : Fin sCard, Z j ω = subsampledHessian f x ω - Hbar := by
      simp only [Z, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hs_ne, one_smul, subsampledHessian_def]
      rfl
    have hsub : {ω : Fin sCard → Fin n |
        ‖subsampledHessian f x ω - Hbar‖ ≤ ε * c}ᶜ ⊆
        {ω : Fin sCard → Fin n | ε * c ≤ ‖∑ j : Fin sCard, Z j ω‖} := fun ω hω ↦ by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      rw [Set.mem_ofPred_eq, hsum_eq ω]
      exact hω.le
    have hcompl := (measureReal_mono hsub).trans (hbern.trans hprob_tail)
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcompl
    linarith

/-- Repaired Matrix Chernoff lower-tail bound for the smallest eigenvalue of the subsampled
Hessian (Lemma 12, Chernoff part; Formalization Note 3). -/
theorem probReal_lambdaMin_subsampledHessian_ge {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K σ δ ε : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) x).PosSemidef)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs_card : 2 * K * Real.log ((p : ℝ) / δ) / (σ * ε ^ 2) ≤ (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | (1 - ε) * σ ≤ (subsampledHessian f x ω).lambdaMin} := by
  let μ := uniformIndexProductMeasure n sCard
  let A : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ hessianMatrix (f i) x
  let Hbar : Matrix (Fin p) (Fin p) ℝ := hessianMatrix (finiteSumObj f) x
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlog_gt : 1 < (p : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((p : ℝ) / δ) := Real.log_pos hlog_gt
  have hs_pos_r : (0 : ℝ) < sCard := lt_of_lt_of_le (by positivity) hs_card
  have hs_ne : (sCard : ℝ) ≠ 0 := hs_pos_r.ne'
  have hHbar_eq : Hbar = (n : ℝ)⁻¹ • ∑ i : Fin n, A i := hessianMatrix_avg_eq f hf_diff hg_diff
  have hF_fun : finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext (finiteSumObj_def f)
  have hHbar_symm : Hbar.IsSymm := isSymm_hessianMatrix
    ((Filter.eventually_all.mpr hf_diff).mono fun _ hy ↦ by
      rw [hF_fun]
      exact (DifferentiableAt.fun_sum fun i _ ↦ hy i).const_mul (n : ℝ)⁻¹)
    (by
      have hgr : gradient (finiteSumObj f) =ᶠ[𝓝 x]
          fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) y := by
        filter_upwards [Filter.eventually_all.mpr hf_diff] with y hy
        exact gradient_finiteSumObj hy
      exact ((DifferentiableAt.fun_sum fun i _ ↦ hg_diff i).const_smul
        (n : ℝ)⁻¹).congr_of_eventuallyEq hgr)
  let X : Fin sCard → (Fin sCard → Fin n) → Matrix (Fin p) (Fin p) ℝ :=
    fun j ω ↦ A (ω j)
  have hX_ind : iIndepFun X μ :=
    (uniformIndexProductMeasure_eval_iIndepFun n sCard).comp
      (fun _ ↦ A) (fun _ ↦ measurable_of_finite _)
  have hX_meas (j : Fin sCard) : AEMeasurable (X j) μ :=
    (measurable_of_finite (X j)).aemeasurable
  have hX_psd (j : Fin sCard) (_hj : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, (X j ω).PosSemidef :=
    Filter.Eventually.of_forall fun ω ↦ hpsd (ω j)
  have hX_bdd (j : Fin sCard) (_hj : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ K :=
    Filter.Eventually.of_forall fun ω ↦ hasComponentHessianBound_iff.mp hK (ω j)
  have hsum_mean : ∑ j ∈ (Finset.univ : Finset (Fin sCard)), ∫ ω, X j ω ∂μ =
      (sCard : ℝ) • Hbar := by
    have hsingle (j : Fin sCard) : ∫ ω, X j ω ∂μ = Hbar := by
      rw [uniformIndexProductMeasure_eval_integral A j, ← hHbar_eq]
    simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hμ_min : (sCard : ℝ) * σ ≤
      (∑ j ∈ (Finset.univ : Finset (Fin sCard)), ∫ ω, X j ω ∂μ).lambdaMin := by
    rw [hsum_mean, hHbar_symm.lambdaMin_smul hs_pos_r.le]
    exact mul_le_mul_of_nonneg_left (hasMinHessianEig_iff.mp hσ) hs_pos_r.le
  have hcher := Matrix.matrix_chernoff_lambdaMin_le hX_ind hX_meas (s := Finset.univ)
    hX_psd hK0 hX_bdd hμ_min hε0.le hε1
  rw [Fintype.card_fin] at hcher
  have hexp_le : -((sCard : ℝ) * σ / K) * Matrix.chernoffLowerRate ε ≤
      -Real.log ((p : ℝ) / δ) := by
    have hrate : ε ^ 2 / 2 ≤ Matrix.chernoffLowerRate ε := by
      rw [Matrix.chernoffLowerRate_eq_bennettRate_neg]
      exact ProbabilityTheory.sq_div_two_le_bennettRate_neg hε0.le hε1
    have hprod1 : Real.log ((p : ℝ) / δ) ≤ (sCard : ℝ) * σ * ε ^ 2 / (2 * K) := by
      have hm := mul_le_mul_of_nonneg_right hs_card (by positivity : 0 ≤ σ * ε ^ 2 / (2 * K))
      refine le_of_eq_of_le ?_ (hm.trans_eq ?_)
      · field_simp [hK0.ne', hσ0.ne', hε0.ne']
      · field_simp [hK0.ne']
    have hprod2 : (sCard : ℝ) * σ * ε ^ 2 / (2 * K) ≤
        ((sCard : ℝ) * σ / K) * Matrix.chernoffLowerRate ε := by
      calc (sCard : ℝ) * σ * ε ^ 2 / (2 * K)
          = ((sCard : ℝ) * σ / K) * (ε ^ 2 / 2) := by ring
        _ ≤ ((sCard : ℝ) * σ / K) * Matrix.chernoffLowerRate ε :=
          mul_le_mul_of_nonneg_left hrate (by positivity)
    linarith
  have htail_le : (p : ℝ) * Real.exp (-((sCard : ℝ) * σ / K) * Matrix.chernoffLowerRate ε) ≤
      δ := by
    calc (p : ℝ) * Real.exp (-((sCard : ℝ) * σ / K) * Matrix.chernoffLowerRate ε)
        ≤ (p : ℝ) * Real.exp (-Real.log ((p : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hp_pos.le
      _ = (p : ℝ) * (δ / (p : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ = δ := mul_div_cancel₀ _ hp_pos.ne'
  have hsub : {ω : Fin sCard → Fin n | (1 - ε) * σ ≤ (subsampledHessian f x ω).lambdaMin}ᶜ ⊆
      {ω : Fin sCard → Fin n | (∑ j ∈ Finset.univ, X j ω).lambdaMin ≤
        (1 - ε) * ((sCard : ℝ) * σ)} := fun ω hω ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    rw [Set.mem_ofPred_eq]
    have hSsymm : (∑ j : Fin sCard, X j ω).IsSymm :=
      Finset.sum_induction (fun j ↦ X j ω) Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.isSymm_zero (fun j _ ↦ Matrix.isHermitian_iff_isSymm.mp (hpsd (ω j)).isHermitian)
    have hlam : (subsampledHessian f x ω).lambdaMin =
        (sCard : ℝ)⁻¹ * (∑ j : Fin sCard, X j ω).lambdaMin := by
      rw [subsampledHessian_def, hSsymm.lambdaMin_smul (inv_nonneg.mpr hs_pos_r.le)]
    rw [hlam] at hω
    have hmul := (mul_lt_mul_of_pos_left hω hs_pos_r).le
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
    exact hmul.trans_eq (by ring)
  have hcompl := (measureReal_mono hsub).trans (hcher.trans htail_le)
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcompl
  linarith

/-- Union-bound combination of Matrix Bernstein and repaired Matrix Chernoff for general `c > 0`,
holding with probability at least `1 - 2 * δ` (Lemma 12, general case). -/
theorem probReal_subsampledHessian_bounds_union {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K σ δ ε c : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) x).PosSemidef)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hc0 : 0 < c)
    (hs_bern : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (c ^ 2 * ε ^ 2) ≤ (sCard : ℝ))
    (hs_cher : 2 * K * Real.log ((p : ℝ) / δ) / (σ * ε ^ 2) ≤ (sCard : ℝ)) :
    1 - 2 * δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | ‖subsampledHessian f x ω - hessianMatrix (finiteSumObj f) x‖ ≤ ε * c ∧
        (1 - ε) * σ ≤ (subsampledHessian f x ω).lambdaMin} := by
  let μ := uniformIndexProductMeasure n sCard
  let E₁ : Set (Fin sCard → Fin n) :=
    {ω | ‖subsampledHessian f x ω - hessianMatrix (finiteSumObj f) x‖ ≤ ε * c}
  let E₂ : Set (Fin sCard → Fin n) :=
    {ω | (1 - ε) * σ ≤ (subsampledHessian f x ω).lambdaMin}
  have h1 := probReal_norm_subsampledHessian_sub_le hf_diff hg_diff hK hK0 hδ0 hδ1 hε0 hc0 hs_bern
  have h2 := probReal_lambdaMin_subsampledHessian_ge hf_diff hg_diff hpsd hK hK0 hσ hσ0
    hδ0 hδ1 hε0 hε1 hs_cher
  have h1c : μ.real E₁ᶜ ≤ δ := by
    have hc := h1
    have hcp := measureReal_compl (μ := μ) (s := E₁) MeasurableSet.of_discrete
    have huniv : μ.real Set.univ = 1 := probReal_univ
    change 1 - δ ≤ μ.real E₁ at hc
    linarith
  have h2c : μ.real E₂ᶜ ≤ δ := by
    have hc := h2
    have hcp := measureReal_compl (μ := μ) (s := E₂) MeasurableSet.of_discrete
    have huniv : μ.real Set.univ = 1 := probReal_univ
    change 1 - δ ≤ μ.real E₂ at hc
    linarith
  have hcomp : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
  have hbad : μ.real (E₁ ∩ E₂)ᶜ ≤ 2 * δ := by
    rw [hcomp]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hbad
  change 1 - 2 * δ ≤ μ.real (E₁ ∩ E₂)
  linarith

/-- Single-event joint Matrix Bernstein + Weyl bound when `c ≤ σ`: both bounds hold
simultaneously with probability at least `1 - δ` (Lemma 12, `c ≤ σ` specialization). -/
theorem probReal_subsampledHessian_bounds_of_le_sigma {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K σ δ ε c : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hc0 : 0 < c) (hcσ : c ≤ σ)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (c ^ 2 * ε ^ 2) ≤ (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | ‖subsampledHessian f x ω - hessianMatrix (finiteSumObj f) x‖ ≤ ε * c ∧
        (1 - ε) * σ ≤ (subsampledHessian f x ω).lambdaMin} := by
  have hbern :=
    probReal_norm_subsampledHessian_sub_le hf_diff hg_diff hK hK0 hδ0 hδ1 hε0 hc0 hs_card
  refine hbern.trans (measureReal_mono fun ω hω ↦ ⟨hω, ?_⟩)
  have hAs (i : Fin n) : (hessianMatrix (f i) x).IsSymm :=
    isSymm_hessianMatrix (hf_diff i) (hg_diff i)
  have hH_symm : (hessianMatrix (finiteSumObj f) x).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_diff hg_diff]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) x) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero (fun i _ ↦ hAs i)).smul _
  have hS_symm : (subsampledHessian f x ω).IsSymm := isSymm_subsampledHessian hAs ω
  have hH_herm := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  have hS_herm := Matrix.isHermitian_iff_isSymm.mpr hS_symm
  have hweyl := hH_herm.abs_minEigenvalue_sub_le_l2_opNorm hS_herm
  rw [← lambdaMin_eq_minEigenvalue hH_herm, ← lambdaMin_eq_minEigenvalue hS_herm,
    norm_sub_rev] at hweyl
  have hdiff : |(hessianMatrix (finiteSumObj f) x).lambdaMin -
      (subsampledHessian f x ω).lambdaMin| ≤ ε * σ :=
    hweyl.trans (hω.trans (mul_le_mul_of_nonneg_left hcσ hε0.le))
  linarith [(abs_le.mp hdiff).2, hasMinHessianEig_iff.mp hσ]

end MatrixConcentrationLemma1

/-! ### 4. Uniform-Coherence Subspace Embedding and Gram Loewner Bounds -/

section UniformSubspaceEmbedding

private lemma l2_opNorm_vecMulVec_self_le {p : ℕ} (v : Fin p → ℝ) :
    ‖Matrix.vecMulVec v v‖ ≤ ∑ j : Fin p, v j ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp [Subsingleton.elim (Matrix.vecMulVec v v) 0]
  · have : NeZero p := ⟨hp⟩
    have hpsd : (Matrix.vecMulVec v v).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]) fun x ↦ ?_
      rw [star_trivial]
      have hid : x ⬝ᵥ Matrix.vecMulVec v v *ᵥ x = (v ⬝ᵥ x) ^ 2 := by
        simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hid]; exact sq_nonneg _
    rw [← hpsd.lambdaMax_eq_norm]
    obtain ⟨i₀, hi₀⟩ := hpsd.isHermitian.exists_eigenvalues_eq_lambdaMax
    rw [← hi₀]
    calc hpsd.isHermitian.eigenvalues i₀
        ≤ ∑ i : Fin p, hpsd.isHermitian.eigenvalues i :=
          Finset.single_le_sum (fun i _ ↦ by simpa using hpsd.eigenvalues_nonneg i)
            (Finset.mem_univ i₀)
      _ = (Matrix.vecMulVec v v).trace := by
          simpa using hpsd.isHermitian.trace_eq_sum_eigenvalues.symm
      _ = ∑ j : Fin p, v j ^ 2 := by
          simp [Matrix.trace, Matrix.vecMulVec_apply, sq]

private lemma one_le_matrixCoherence {n p : ℕ} [NeZero p]
    {A : Matrix (Fin n) (Fin p) ℝ} (hA : Function.Injective A.toEuclideanLin) :
    1 ≤ matrixCoherence A := by
  obtain ⟨Q, hQ, hrange⟩ := Matrix.exists_orthonormal_range_eq_of_injective hA
  have hQ_t : Qᵀ * Q = 1 := by simpa using hQ
  rw [matrixCoherence_eq_of_orthonormal hA hQ_t hrange]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsum : (p : ℝ) ≤ (n : ℝ) * sSup (Set.range (Matrix.leverageScore Q)) := by
    calc (p : ℝ) = ∑ i : Fin n, Matrix.leverageScore Q i := by
          simpa [Fintype.card_fin] using (Matrix.sum_leverageScore_eq_card hQ).symm
      _ ≤ ∑ _i : Fin n, sSup (Set.range (Matrix.leverageScore Q)) :=
          Finset.sum_le_sum fun i _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
      _ = (n : ℝ) * sSup (Set.range (Matrix.leverageScore Q)) := by
          simp [Finset.sum_const]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos, one_mul]
  exact hsum

/-- Uniform row-subsampling subspace embedding theorem in terms of `matrixCoherence A`
(used for Corollary 6). -/
theorem probReal_uniform_subspaceEmbedding {n p sCard : ℕ} [NeZero n] [NeZero p]
    {A : Matrix (Fin n) (Fin p) ℝ} (hA : Function.Injective A.toEuclideanLin)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_card : 3 * matrixCoherence A * (p : ℝ) * Real.log (2 * (p : ℝ) / δ) / ε ^ 2 ≤
      (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | IsSubspaceEmbedding (Matrix.rowSubsampleSketch (fun _ ↦ (n : ℝ)⁻¹) ω) A ε} := by
  obtain ⟨Q, hQ, hrange⟩ := Matrix.exists_orthonormal_range_eq_of_injective hA
  have hQ_t : Qᵀ * Q = 1 := by simpa using hQ
  have hcoh1 : 1 ≤ matrixCoherence A := one_le_matrixCoherence hA
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) / δ) :=
    Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))
  have hs_pos_nat : 0 < sCard := by
    have : (0 : ℝ) < sCard := lt_of_lt_of_le (by positivity) hs_card
    exact Nat.cast_pos.mp this
  let μ := uniformIndexProductMeasure n sCard
  let X : Fin sCard → (Fin sCard → Fin n) → Matrix (Fin p) (Fin p) ℝ :=
    fun j ω ↦ (n : ℝ) • Matrix.vecMulVec (Q (ω j)) (Q (ω j))
  have hX_ind : iIndepFun X μ :=
    (uniformIndexProductMeasure_eval_iIndepFun n sCard).comp
      (fun _ i ↦ (n : ℝ) • Matrix.vecMulVec (Q i) (Q i)) (fun _ ↦ measurable_of_finite _)
  have hX_meas (j : Fin sCard) : AEMeasurable (X j) μ :=
    (measurable_of_finite (X j)).aemeasurable
  have hX_psd (j : Fin sCard) : ∀ᵐ ω ∂μ, (X j ω).PosSemidef :=
    Filter.Eventually.of_forall fun ω ↦ by
      refine Matrix.PosSemidef.smul ?_ (Nat.cast_nonneg n)
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext a b; simp [Matrix.vecMulVec_apply, mul_comm]) fun y ↦ ?_
      rw [star_trivial]
      have hid : y ⬝ᵥ Matrix.vecMulVec (Q (ω j)) (Q (ω j)) *ᵥ y = (Q (ω j) ⬝ᵥ y) ^ 2 := by
        simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hid]; exact sq_nonneg _
  let K : ℝ := matrixCoherence A * (p : ℝ)
  have hK_pos : 0 < K := by positivity
  have hX_bdd (j : Fin sCard) : ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ K :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [show X j ω = (n : ℝ) • Matrix.vecMulVec (Q (ω j)) (Q (ω j)) from rfl, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
      have hlev : ∑ a : Fin p, Q (ω j) a ^ 2 = matrixLeverageScore A (ω j) := by
        rw [matrixLeverageScore_eq_leverageScore_of_orthonormal hA hQ_t hrange (ω j),
          Matrix.leverageScore_def]
        simp [Real.norm_eq_abs, sq_abs]
      have hbd : matrixLeverageScore A (ω j) ≤ K / (n : ℝ) :=
        matrixLeverageScore_le_matrixCoherence_div A (ω j)
      calc (n : ℝ) * ‖Matrix.vecMulVec (Q (ω j)) (Q (ω j))‖
          ≤ (n : ℝ) * (∑ a : Fin p, Q (ω j) a ^ 2) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le (Q (ω j))) (Nat.cast_nonneg n)
        _ ≤ (n : ℝ) * (K / (n : ℝ)) := by
            rw [hlev]; exact mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg n)
        _ = K := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hX_mean (j : Fin sCard) : ∫ ω, X j ω ∂μ = 1 := by
    rw [uniformIndexProductMeasure_eval_integral
      (fun i ↦ (n : ℝ) • Matrix.vecMulVec (Q i) (Q i)) j, ← Finset.smul_sum, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul, ← hQ_t]
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hcher := Matrix.matrix_chernoff_norm_avg_sub_one_gt hs_pos_nat hX_ind hX_meas hX_psd
    hK_pos hX_bdd hX_mean hε0 hε1
  rw [Fintype.card_fin] at hcher
  have hrate : ε ^ 2 / 3 ≤ Matrix.chernoffUpperRate ε := by
    rw [Matrix.chernoffUpperRate_eq_bennettRate]
    exact (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)).trans
      (ProbabilityTheory.bernstein_rate_le_bennettRate hε0.le)
  have hexp_le : -(sCard : ℝ) * Matrix.chernoffUpperRate ε / K ≤ -Real.log (2 * (p : ℝ) / δ) := by
    have h1 : Real.log (2 * (p : ℝ) / δ) ≤ (sCard : ℝ) * ε ^ 2 / (3 * K) := by
      have hm := mul_le_mul_of_nonneg_right hs_card (by positivity : 0 ≤ ε ^ 2 / (3 * K))
      refine le_of_eq_of_le ?_ (hm.trans_eq ?_)
      · field_simp [hK_pos.ne', hε0.ne']; ring
      · simp only [K]; field_simp [hK_pos.ne']
    have h2 : (sCard : ℝ) * ε ^ 2 / (3 * K) ≤ (sCard : ℝ) * Matrix.chernoffUpperRate ε / K := by
      calc (sCard : ℝ) * ε ^ 2 / (3 * K)
          = (sCard : ℝ) * (ε ^ 2 / 3) / K := by ring
        _ ≤ (sCard : ℝ) * Matrix.chernoffUpperRate ε / K :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg sCard)) hK_pos.le
    have hle := h1.trans h2
    have hneg : -(sCard : ℝ) * Matrix.chernoffUpperRate ε / K =
        -((sCard : ℝ) * Matrix.chernoffUpperRate ε / K) := by ring
    rw [hneg]
    linarith
  have htail_le : 2 * (p : ℝ) * Real.exp (-(sCard : ℝ) * Matrix.chernoffUpperRate ε / K) ≤ δ := by
    calc 2 * (p : ℝ) * Real.exp (-(sCard : ℝ) * Matrix.chernoffUpperRate ε / K)
        ≤ 2 * (p : ℝ) * Real.exp (-Real.log (2 * (p : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = 2 * (p : ℝ) * (δ / (2 * (p : ℝ))) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have hgram (ω : Fin sCard → Fin n) :
      (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * Q)ᵀ *
        (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * Q) =
      (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, X j ω := by
    have h1 := Matrix.conjTranspose_rowSubsampleSketch_mul_self (𝕜 := ℝ)
      (fun _ : Fin n ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) ω Q
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, X, mul_inv, inv_inv,
      Finset.smul_sum, smul_smul, mul_comm (sCard : ℝ)⁻¹ (n : ℝ)] using h1
  have hsub : {ω : Fin sCard → Fin n |
      IsSubspaceEmbedding (Matrix.rowSubsampleSketch (fun _ ↦ (n : ℝ)⁻¹) ω) A ε}ᶜ ⊆
      {ω : Fin sCard → Fin n | ε < ‖((sCard : ℝ)⁻¹ • ∑ j : Fin sCard, X j ω) - 1‖} := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    rw [Set.mem_ofPred_eq]
    by_contra hnot
    rw [not_lt] at hnot
    have hsym : ((sCard : ℝ)⁻¹ • ∑ j : Fin sCard, X j ω).IsSymm := by
      rw [← hgram ω]
      exact Matrix.isHermitian_iff_isSymm.mp (by
        simpa using Matrix.isHermitian_conjTranspose_mul_self
          (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * Q))
    have hloew := (hsym.norm_sub_one_le_iff_loewner ε).mp hnot
    rw [← hgram ω] at hloew
    have hSQ : IsSubspaceEmbedding (Matrix.rowSubsampleSketch (fun _ ↦ (n : ℝ)⁻¹) ω) Q ε := by
      rw [isSubspaceEmbedding_iff_loewner]
      simpa [hQ_t, Matrix.transpose_mul, Matrix.mul_assoc] using hloew
    refine hω (IsSubspaceEmbedding.of_orthonormal_range_eq hQ_t hrange fun z ↦ ?_)
    have hQz : ‖Q.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
      have h1 := Q.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) z
      simp only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hQ_t,
        show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (Q.toEuclideanLin z) =
          Q.toEuclideanLin z by simp [Matrix.toEuclideanLin],
        show (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z = z by
          simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq] at h1
      exact h1
    simpa [hQz] using (isSubspaceEmbedding_iff.mp hSQ) z
  have hcompl := (measureReal_mono hsub).trans (hcher.trans htail_le)
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcompl
  linarith

/-- Full-column-rank injectivity of `B.toEuclideanLin` when
`hessianMatrix F x = (n : ℝ)⁻¹ • (Bᵀ * B)` and `HasMinHessianEig F x σ` with `0 < σ`. -/
theorem injective_toEuclideanLin_of_hessianMatrix_eq_smul_transpose_mul {n p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ}
    (hhess : hessianMatrix F x = (n : ℝ)⁻¹ • (Bᵀ * B))
    (hσ : HasMinHessianEig F x σ) (hσ0 : 0 < σ) :
    Function.Injective B.toEuclideanLin := by
  by_cases hp : p = 0
  · subst hp; intro u v _; exact Subsingleton.elim u v
  · have : NeZero p := ⟨hp⟩
    have hsymm : (hessianMatrix F x).IsSymm := by
      rw [hhess]
      exact (Matrix.isHermitian_iff_isSymm.mp (by
        simpa using Matrix.isHermitian_conjTranspose_mul_self B)).smul _
    have hpd := hσ.posDef hσ0 hsymm
    refine (injective_iff_map_eq_zero B.toEuclideanLin).mpr fun v hv ↦ ?_
    have hv_sq : ‖B.toEuclideanLin v‖ ^ 2 = 0 := by simp [hv]
    have hdot : v.ofLp ⬝ᵥ (Bᵀ * B) *ᵥ v.ofLp = 0 := by
      have h1 := B.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v
      rw [show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (B.toEuclideanLin v) =
          B.toEuclideanLin v by simp [Matrix.toEuclideanLin],
        Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
        real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply,
        Matrix.inner_toEuclideanCLM] at h1
      exact h1.symm.trans hv_sq
    have hdotH : star v.ofLp ⬝ᵥ hessianMatrix F x *ᵥ v.ofLp = 0 := by
      rw [star_trivial, hhess, Matrix.smul_mulVec, dotProduct_smul, hdot, smul_zero]
    by_contra hv0
    have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv0 (WithLp.ofLp_injective 2 h0)
    exact (hpd.dotProduct_mulVec_pos hv_lp).ne' hdotH

/-- Two-sided Loewner sandwich for a uniformly subsampled Gram Hessian around
`hessianMatrix F x = (n : ℝ)⁻¹ • (Bᵀ * B)` (used for Corollary 6). -/
theorem probReal_uniform_subsampledGram_loewner {n p sCard : ℕ} [NeZero n] [NeZero p]
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ ε δ : ℝ}
    (hhess : hessianMatrix F x = (n : ℝ)⁻¹ • (Bᵀ * B))
    (hσ : HasMinHessianEig F x σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_card : 3 * matrixCoherence B * (p : ℝ) * Real.log (2 * (p : ℝ) / δ) / ε ^ 2 ≤
      (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | (1 - ε) • hessianMatrix F x ≤
          (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, Matrix.vecMulVec (B (ω j)) (B (ω j)) ∧
        (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, Matrix.vecMulVec (B (ω j)) (B (ω j)) ≤
          (1 + ε) • hessianMatrix F x} := by
  have hB := injective_toEuclideanLin_of_hessianMatrix_eq_smul_transpose_mul hhess hσ hσ0
  have hsub := probReal_uniform_subspaceEmbedding hB hε0 hε1 hδ0 hδ1 hs_card
  refine hsub.trans (measureReal_mono fun ω hω ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hloew := (isSubspaceEmbedding_iff_loewner _ B ε).mp hω
  have hgram : Bᵀ * (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω)ᵀ *
      Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B =
      (n : ℝ) • ((sCard : ℝ)⁻¹ • ∑ j : Fin sCard, Matrix.vecMulVec (B (ω j)) (B (ω j))) := by
    have hmul : Bᵀ * (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω)ᵀ *
        Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B =
        (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B)ᴴ *
          (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.conjTranspose_rowSubsampleSketch_mul_self (𝕜 := ℝ)
      (fun _ : Fin n ↦ inv_nonneg.mpr hn_pos.le) ω B]
    simp [inv_inv, Finset.smul_sum, smul_smul, mul_comm (n : ℝ) (sCard : ℝ)⁻¹]
  rw [hgram] at hloew
  have h1 := loewner_smul_le_smul (inv_nonneg.mpr hn_pos.le) hloew.1
  have h2 := loewner_smul_le_smul (inv_nonneg.mpr hn_pos.le) hloew.2
  rw [smul_smul, mul_comm (n : ℝ)⁻¹ (1 - ε), ← smul_smul, ← hhess] at h1
  rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at h1
  rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at h2
  rw [smul_smul, mul_comm (n : ℝ)⁻¹ (1 + ε), ← smul_smul, ← hhess] at h2
  exact ⟨h1, h2⟩

end UniformSubspaceEmbedding

/-! ### 5. Loewner Sandwich Positivity and Iterative Refinement (Lemma 13) -/

section IterativeRefinement

/-- A two-sided Loewner sandwich `(1 - ε) • B ≤ A ≤ (1 + ε) • B` (`0 < ε < 1`) with symmetric
`A, B` and invertible `B` forces both `A` and `B` to be positive definite. -/
theorem posDef_of_loewner_sandwich {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hB_unit : IsUnit B)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlo : (1 - ε) • B ≤ A) (hhi : A ≤ (1 + ε) • B) :
    A.PosDef ∧ B.PosDef := by
  have h2ε : 0 ≤ (2 * ε) • B := by
    rw [Matrix.nonneg_iff_posSemidef, show (2 * ε) • B = (1 + ε) • B - (1 - ε) • B by
      rw [← sub_smul]; congr 1; ring]
    exact Matrix.le_iff.mp (hlo.trans hhi)
  have hB_psd : B.PosSemidef := by
    have hsm := (Matrix.nonneg_iff_posSemidef.mp h2ε).smul
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * ε))
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hsm
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hB_pd : B.PosDef := by
    refine hB_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
    refine lt_of_le_of_ne (by simpa using hB_psd.eigenvalues_nonneg i) fun heq ↦ ?_
    have heig := hB_herm.mulVec_eigenvectorBasis i
    rw [← heq, zero_smul] at heig
    have hv0 : (hB_herm.eigenvectorBasis i).ofLp = 0 := by
      calc (hB_herm.eigenvectorBasis i).ofLp
          = (B⁻¹ * B) *ᵥ (hB_herm.eigenvectorBasis i).ofLp := by
            rw [Matrix.nonsing_inv_mul B hB_det, one_mulVec]
        _ = B⁻¹ *ᵥ (B *ᵥ (hB_herm.eigenvectorBasis i).ofLp) := by rw [mulVec_mulVec]
        _ = 0 := by rw [heig, mulVec_zero]
    have hnorm := hB_herm.eigenvectorBasis.norm_eq_one i
    rw [show hB_herm.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hA_pd : A.PosDef := by
    have hA_herm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_herm fun v hv ↦ ?_
    have hq1 := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
    have hq2 := hB_pd.dotProduct_mulVec_pos hv
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hq1
    simp only [star_trivial] at hq2 ⊢
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    nlinarith
  exact ⟨hA_pd, hB_pd⟩

/-- Residual-correction iterative refinement sequence
`x^{(t+1)} = x^{(t)} - B⁻¹ (A x^{(t)} - b)` starting from `x₀` (repaired sign, Note 1). -/
def refineSeq {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => x₀
  | t + 1 =>
    refineSeq A B b x₀ t - B⁻¹.toEuclideanLin (A.toEuclideanLin (refineSeq A B b x₀ t) - b)

/-- Base value `refineSeq A B b x₀ 0 = x₀`. -/
@[simp, grind =]
theorem refineSeq_zero {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin p)) : refineSeq A B b x₀ 0 = x₀ := by rfl

/-- Recursive step `refineSeq A B b x₀ (t + 1) = x^{(t)} - B⁻¹ (A x^{(t)} - b)`. -/
theorem refineSeq_succ {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    refineSeq A B b x₀ (t + 1) =
      refineSeq A B b x₀ t - B⁻¹.toEuclideanLin (A.toEuclideanLin (refineSeq A B b x₀ t) - b) := by
  rfl

/-- First iterate from `x₀ = 0` equals `B⁻¹ b`. -/
theorem refineSeq_one_zero {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    refineSeq A B b 0 1 = B⁻¹.toEuclideanLin b := by
  simp [refineSeq_succ]

private lemma inv_real_smul_mat {p : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · have : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

private lemma toEuclideanLin_mul_apply_mc {p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    P.toEuclideanLin (Q.toEuclideanLin v) = (P * Q).toEuclideanLin v := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Linear contraction of `refineSeq` in `matrixANorm A` under
`(1 - ε) • B ≤ A ≤ (1 + ε) • B` with `0 < ε < 1` (Lemma 13, Note 1). -/
theorem refineSeq_contract {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hB_unit : IsUnit B)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlo : (1 - ε) • B ≤ A) (hhi : A ≤ (1 + ε) • B)
    (b x₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    matrixANorm A (refineSeq A B b x₀ t - A⁻¹.toEuclideanLin b) ≤
      ε ^ t * matrixANorm A (x₀ - A⁻¹.toEuclideanLin b) := by
  obtain ⟨hA_pd, hB_pd⟩ := posDef_of_loewner_sandwich hA hB hB_unit hε0 hε1 hlo hhi
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pε : 0 < 1 + ε := by linarith
  have hlo_inv : (1 - ε) • A⁻¹ ≤ B⁻¹ := by
    have hinv := (hB_pd.smul h1ε).inv_le_inv hlo
    rw [inv_real_smul_mat] at hinv
    have hsm := loewner_smul_le_smul h1ε.le hinv
    rwa [smul_smul, mul_inv_cancel₀ h1ε.ne', one_smul] at hsm
  have hhi_inv : B⁻¹ ≤ (1 + ε) • A⁻¹ := by
    have hinv := hA_pd.inv_le_inv hhi
    rw [inv_real_smul_mat] at hinv
    have hsm := loewner_smul_le_smul h1pε.le hinv
    rwa [smul_smul, mul_inv_cancel₀ h1pε.ne', one_smul] at hsm
  let S : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA_pd.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hmul := hA_det
    rw [← hS_sq, Matrix.det_mul] at hmul
    exact isUnit_of_mul_isUnit_left hmul
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_inv' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hA_inv_eq : A⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by rw [hS_sq]
      _ = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv', Matrix.mul_one, hS_inv']
  have hSAS : Sᴴ * A⁻¹ * S = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq, hA_inv_eq]
    calc S * (S⁻¹ * S⁻¹) * S = (S * S⁻¹) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv', hS_inv, Matrix.mul_one]
  have hc_lo : (1 - ε) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ S * B⁻¹ * S := by
    have h := loewner_conjTranspose_mul_mul S hlo_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, hSAS, Matrix.conjTranspose_eq_transpose_of_trivial,
      hS_symm.eq] at h
    exact h
  have hc_hi : S * B⁻¹ * S ≤ (1 + ε) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have h := loewner_conjTranspose_mul_mul S hhi_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, hSAS, Matrix.conjTranspose_eq_transpose_of_trivial,
      hS_symm.eq] at h
    exact h
  have hSBS_symm : (S * B⁻¹ * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hB_pd.inv.isHermitian.eq, Matrix.mul_assoc]
  have hnorm_err : ‖1 - S * B⁻¹ * S‖ ≤ ε := by
    by_cases hp : p = 0
    · subst hp
      rw [Subsingleton.elim (1 - S * B⁻¹ * S) 0, norm_zero]
      exact hε0.le
    · have : NeZero p := ⟨hp⟩
      rw [norm_sub_rev]
      exact (hSBS_symm.norm_sub_one_le_iff_loewner ε).mpr ⟨hc_lo, hc_hi⟩
  have hstep (v : EuclideanSpace ℝ (Fin p)) :
      matrixANorm A (v - B⁻¹.toEuclideanLin (A.toEuclideanLin v)) ≤ ε * matrixANorm A v := by
    have hv_eq : v - B⁻¹.toEuclideanLin (A.toEuclideanLin v) =
        ((1 : Matrix (Fin p) (Fin p) ℝ) - B⁻¹ * A).toEuclideanLin v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec]
    have hmat_eq : S * ((1 : Matrix (Fin p) (Fin p) ℝ) - B⁻¹ * A) =
        ((1 : Matrix (Fin p) (Fin p) ℝ) - S * B⁻¹ * S) * S := by
      calc S * ((1 : Matrix (Fin p) (Fin p) ℝ) - B⁻¹ * A)
          = S - S * (B⁻¹ * (S * S)) := by rw [Matrix.mul_sub, Matrix.mul_one, hS_sq]
        _ = ((1 : Matrix (Fin p) (Fin p) ℝ) - S * B⁻¹ * S) * S := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hS_comm : S.toEuclideanLin (((1 : Matrix (Fin p) (Fin p) ℝ) - B⁻¹ * A).toEuclideanLin v) =
        ((1 : Matrix (Fin p) (Fin p) ℝ) - S * B⁻¹ * S).toEuclideanLin (S.toEuclideanLin v) := by
      rw [toEuclideanLin_mul_apply_mc, toEuclideanLin_mul_apply_mc, hmat_eq]
    rw [hv_eq, matrixANorm_def, hS_comm, matrixANorm_def]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - S * B⁻¹ * S)).le_opNorm (S.toEuclideanLin v)
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hnorm_err (norm_nonneg (S.toEuclideanLin v)))
  have hAb : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
    rw [toEuclideanLin_mul_apply_mc, Matrix.mul_nonsing_inv A hA_det]
    ext i; simp [Matrix.toEuclideanLin]
  induction t with
  | zero => simp
  | succ k ih =>
    have hres : A.toEuclideanLin (refineSeq A B b x₀ k) - b =
        A.toEuclideanLin (refineSeq A B b x₀ k - A⁻¹.toEuclideanLin b) := by
      rw [map_sub, hAb]
    have herr_eq : refineSeq A B b x₀ (k + 1) - A⁻¹.toEuclideanLin b =
        (refineSeq A B b x₀ k - A⁻¹.toEuclideanLin b) -
          B⁻¹.toEuclideanLin (A.toEuclideanLin (refineSeq A B b x₀ k - A⁻¹.toEuclideanLin b)) := by
      rw [refineSeq_succ, hres]; abel
    rw [herr_eq]
    calc matrixANorm A ((refineSeq A B b x₀ k - A⁻¹.toEuclideanLin b) -
            B⁻¹.toEuclideanLin (A.toEuclideanLin (refineSeq A B b x₀ k - A⁻¹.toEuclideanLin b)))
        ≤ ε * matrixANorm A (refineSeq A B b x₀ k - A⁻¹.toEuclideanLin b) := hstep _
      _ ≤ ε * (ε ^ k * matrixANorm A (x₀ - A⁻¹.toEuclideanLin b)) :=
          mul_le_mul_of_nonneg_left ih hε0.le
      _ = ε ^ (k + 1) * matrixANorm A (x₀ - A⁻¹.toEuclideanLin b) := by
          rw [pow_succ']; ring

/-- Contraction of `refineSeq` from `x₀ = 0` at iterate `t + 1` (Lemma 13). -/
theorem refineSeq_contract_zero {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hB_unit : IsUnit B)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlo : (1 - ε) • B ≤ A) (hhi : A ≤ (1 + ε) • B)
    (b : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    matrixANorm A (refineSeq A B b 0 (t + 1) - A⁻¹.toEuclideanLin b) ≤
      ε ^ (t + 1) * matrixANorm A (A⁻¹.toEuclideanLin b) := by
  have h := refineSeq_contract hA hB hB_unit hε0 hε1 hlo hhi b 0 (t + 1)
  rwa [zero_sub, show -(A⁻¹.toEuclideanLin b) = (-1 : ℝ) • (A⁻¹.toEuclideanLin b) by simp,
    matrixANorm_smul, abs_neg, abs_one, one_mul] at h

/-- Linear contraction of `refineSeq` under the reversed Loewner sandwich
`(1 - ε) • A ≤ B ≤ (1 + ε) • A` with `0 < ε < 1 / 2`, yielding `B.PosDef` and the exact
contraction ratio `ε / (1 - ε)` (Note 2). -/
theorem refineSeq_contract_rev {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hlo : (1 - ε) • A ≤ B) (hhi : B ≤ (1 + ε) • A)
    (b x₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    B.PosDef ∧ matrixANorm A (refineSeq A B b x₀ t - A⁻¹.toEuclideanLin b) ≤
      (ε / (1 - ε)) ^ t * matrixANorm A (x₀ - A⁻¹.toEuclideanLin b) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hB_pd : B.PosDef := by
    have hsm : ((1 - ε) • A).PosDef := hA.smul h1ε
    simpa only [add_sub_cancel] using hsm.add_posSemidef (Matrix.le_iff.mp hlo)
  set ε' : ℝ := ε / (1 - ε)
  have hε'0 : 0 < ε' := div_pos hε0 h1ε
  have hε'1 : ε' < 1 := (div_lt_one h1ε).mpr (by linarith)
  have hlo' : (1 - ε') • B ≤ A := by
    have h1ε' : 0 ≤ 1 - ε' := sub_nonneg.mpr hε'1.le
    have hmul : (1 - ε') • B ≤ (1 - ε') • ((1 + ε) • A) := loewner_smul_le_smul h1ε' hhi
    have hcoef : (1 - ε') * (1 + ε) ≤ 1 := by
      have hid : 1 - (1 - ε') * (1 + ε) = 2 * ε ^ 2 / (1 - ε) := by
        simp only [ε']; field_simp [h1ε.ne']; ring
      have hpos : 0 ≤ 2 * ε ^ 2 / (1 - ε) := by positivity
      linarith
    refine hmul.trans ?_
    rw [smul_smul]
    simpa only [one_smul] using loewner_smul_mono_left hA.posSemidef hcoef
  have hhi' : A ≤ (1 + ε') • B := by
    have hmul := loewner_smul_le_smul (inv_nonneg.mpr h1ε.le) hlo
    have heq : 1 + ε' = (1 - ε)⁻¹ := by
      simp only [ε']; field_simp [h1ε.ne']; ring
    rwa [smul_smul, inv_mul_cancel₀ h1ε.ne', one_smul, ← heq] at hmul
  exact ⟨hB_pd, refineSeq_contract (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hB
    hB_pd.isUnit hε'0 hε'1 hlo' hhi' b x₀ t⟩

end IterativeRefinement

end Papers.arxiv_1608_02875

end

end
