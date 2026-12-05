module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Alldredge, Tobias Kyrion, "Robust
   Inversion Methods for Aerosol Spectroscopy", arXiv:1606.01293v2,
   https://arxiv.org/abs/1606.01293. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bayesian Model Selection under Nonnegativity Constraints

Formalization of Section 4 and Section 5.2.1 of `RobustMethods.tex` (`arXiv:1606.01293v2`):

1. **Regularization matrices (Section 4.1)**: standard Tikhonov `I`, minimal first finite
   differences with zero boundary conditions (`Hᵀ H`), and Phillips–Twomey regularization
   (`Hᵀ H` where `H` is the tridiagonal second-difference matrix equal to the first-difference
   Gram matrix), with proofs that all three are symmetric positive definite for every dimension `N`.
2. **Multivariate Gaussian model likelihood and nonnegative prior normalizing constant
   (Equations (4.1)–(4.3))**: bridge to `TauCeti.Probability.multivariateGaussianPDFReal`,
   integrability and positivity of `C_kj` on `[0, ∞)^N` for positive definite `R`, and the exact
   closed-form identity `C_kj = (π / (2 γ)) ^ (N / 2)` for `R = I`.
3. **Marginal likelihood, affine Gaussian integral transformation, unconstrained analytical
   marginal, posterior model normalization, and BIC score (Equation (4.4), Section 4.2,
   Algorithm 2, and Section 5.2.1)**.

## Main declarations

- `tikhonovRegMatrix`, `minFirstDiffMatrix`, `minFirstDiffRegMatrix`,
  `minFirstDiffRegMatrix_posDef`, `twomeyDiffMatrix`, `twomeyDiffMatrix_eq_minFirstDiffRegMatrix`,
  `twomeyDiffMatrix_posDef`, `twomeyRegMatrix`, `twomeyRegMatrix_posDef`.
- `orthantSet`, `gaussianModelLikelihood`, `gaussianModelLikelihood_eq_multivariateGaussianPDFReal`,
  `priorNormalizingConst`, `integrable_priorIntegrand_of_posDef`, `priorNormalizingConst_pos`,
  `priorNormalizingConst_identity`.
- `gaussianQuadOrthantIntegral`, `gaussianQuadOrthantIntegral_eq_affine_transform`,
  `unconstrainedGaussianQuadIntegral`, `marginalLikelihood`,
  `marginalLikelihood_eq_integral_likelihood_mul_prior`,
  `marginalLikelihood_eq_gaussianQuadOrthantIntegral`, `marginalLikelihood_pos`,
  `posteriorModelProbs`, `posteriorModelProbs_sum_eq_one`,
  `posteriorModelProbs_marginalLikelihood_sum_eq_one`, `bicScore`,
  `bicScore_eq_neg_two_log_likelihood`.

## Source correspondence

- Section 4.1 (Equations (4.1)–(4.4), regularization matrices, prior normalizing constant, and
  marginal likelihood).
- Section 4.2 (affine orthant Gaussian transformation and Algorithm 2).
- Section 5.2.1 (unconstrained Gaussian integral and BIC score).

## Formalization notes

In Section 4.1, the text informally describes `R_k = H_kᵀ H_k` for Twomey regularization as
tridiagonal, whereas `H_k` is tridiagonal and `R_k` is symmetric positive definite (pentadiagonal).
See `README.md` (`## Formalization Notes`) for paper-level formalization notes.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_1606_01293

/-! ### 1. Regularization Matrices and Positive Definiteness (Section 4.1) -/

section RegularizationMatrices

/-- Standard Tikhonov regularization matrix `I_N` (Section 4.1). -/
def tikhonovRegMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := 1

/-- Standard Tikhonov regularization matrix `I_N` is symmetric positive definite. -/
lemma tikhonovRegMatrix_posDef (N : ℕ) : (tikhonovRegMatrix N).PosDef :=
  Matrix.PosDef.one

/-- Minimal first-difference matrix `H_N : Matrix (Fin (N + 1)) (Fin N) ℝ` with zero boundary
conditions (Section 4.1): `(H n)_0 = -n_0`, `(H n)_i = n_{i-1} - n_i` (`1 ≤ i < N`),
`(H n)_N = n_{N-1}`. -/
def minFirstDiffMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then -1 else if i.1 = j.1 + 1 then 1 else 0

lemma minFirstDiffMatrix_def (N : ℕ) :
    minFirstDiffMatrix N =
      Matrix.of fun i j ↦ if i.1 = j.1 then -1 else if i.1 = j.1 + 1 then 1 else 0 := rfl

/-- Minimal first-difference regularization matrix `R_N = H_Nᵀ H_N` (Section 4.1). -/
def minFirstDiffRegMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (minFirstDiffMatrix N)ᵀ * minFirstDiffMatrix N

lemma minFirstDiffRegMatrix_def (N : ℕ) :
    minFirstDiffRegMatrix N = (minFirstDiffMatrix N)ᵀ * minFirstDiffMatrix N := rfl

private lemma minFirstDiffMatrix_mulVec_apply (N : ℕ) (v : Fin N → ℝ) (i : Fin (N + 1)) :
    (minFirstDiffMatrix N *ᵥ v) i =
      (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) -
        (if h : i.1 < N then v ⟨i.1, h⟩ else 0) := by
  have hi_lt : i.1 < N + 1 := i.isLt
  simp only [mulVec, dotProduct, minFirstDiffMatrix_def, Matrix.of_apply]
  have h1 : ∑ j : Fin N, (if i.1 = j.1 then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) * v j =
      (∑ j : Fin N, if j.1 + 1 = i.1 then v j else 0) -
        ∑ j : Fin N, if j.1 = i.1 then v j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.1 < N := j.isLt
    by_cases hA : i.1 = j.1
    · have hB : ¬ j.1 + 1 = i.1 := by omega
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_left hA.symm]; ring
    · by_cases hB : i.1 = j.1 + 1
      · have hC : ¬ j.1 = i.1 := by omega
        rw [ite_eq_right hA, ite_eq_left hB, ite_eq_left hB.symm, ite_eq_right hC]; ring
      · have hC : ¬ j.1 + 1 = i.1 := fun h ↦ hB h.symm
        have hD : ¬ j.1 = i.1 := fun h ↦ hA h.symm
        rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hD]; ring
  rw [h1]
  congr 1
  · by_cases hi0 : 0 < i.1
    · rw [dite_eq_left hi0]
      let j₀ : Fin N := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left (by change i.1 - 1 + 1 = i.1; omega)]
      · intro j _ hne
        have hj_lt : j.1 < N := j.isLt
        have : j.1 + 1 ≠ i.1 := fun heq ↦ hne (Fin.ext (by change j.1 = i.1 - 1; omega))
        rw [ite_eq_right this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hi0]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have : j.1 + 1 ≠ i.1 := by omega
        rw [ite_eq_right this]
  · by_cases hiN : i.1 < N
    · rw [dite_eq_left hiN]
      let j₁ : Fin N := ⟨i.1, hiN⟩
      rw [Finset.sum_eq_single j₁]
      · rw [ite_eq_left (by change i.1 = i.1; rfl)]
      · intro j _ hne
        have : j.1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq)
        rw [ite_eq_right this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hiN]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have : j.1 ≠ i.1 := by omega
        rw [ite_eq_right this]

private lemma minFirstDiffMatrix_mulVec_eq_zero {N : ℕ} {v : Fin N → ℝ}
    (hv : minFirstDiffMatrix N *ᵥ v = 0) : v = 0 := by
  ext ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hrow := congrFun hv ⟨i, by omega⟩
    rw [minFirstDiffMatrix_mulVec_apply] at hrow
    simp only at hrow
    rw [dite_eq_left hi] at hrow
    by_cases hi0 : i = 0
    · subst hi0
      simp only [lt_self_iff_false, ↓reduceDIte, zero_sub] at hrow
      change -(v ⟨0, hi⟩) = 0 at hrow
      change v ⟨0, hi⟩ = 0
      linarith
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      rw [dite_eq_left hi_pos] at hrow
      have hprev : v ⟨i - 1, by omega⟩ = 0 := ih (i - 1) (by omega) (by omega)
      change v ⟨i - 1, by omega⟩ - v ⟨i, hi⟩ = 0 at hrow
      change v ⟨i, hi⟩ = 0
      linarith

/-- Injectivity of `minFirstDiffMatrix N`: `H u = H v → u = v`. -/
theorem minFirstDiffMatrix_injective (N : ℕ) :
    Function.Injective (minFirstDiffMatrix N).mulVec := fun u v huv ↦
  sub_eq_zero.mp (minFirstDiffMatrix_mulVec_eq_zero (by rw [mulVec_sub, huv, sub_self]))

/-- `minFirstDiffRegMatrix N = H_Nᵀ H_N` is symmetric positive definite for every `N`. -/
theorem minFirstDiffRegMatrix_posDef (N : ℕ) : (minFirstDiffRegMatrix N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; simp [minFirstDiffRegMatrix_def, Matrix.conjTranspose]
  · have hHv : minFirstDiffMatrix N *ᵥ v ≠ 0 := fun h0 ↦
      hv (minFirstDiffMatrix_mulVec_eq_zero h0)
    have heq : star v ⬝ᵥ (minFirstDiffRegMatrix N *ᵥ v) =
        (minFirstDiffMatrix N *ᵥ v) ⬝ᵥ (minFirstDiffMatrix N *ᵥ v) := by
      simp only [star_trivial, minFirstDiffRegMatrix_def, ← mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    rw [heq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hHv
    have hge : ((minFirstDiffMatrix N *ᵥ v) i) ^ 2 ≤
        (minFirstDiffMatrix N *ᵥ v) ⬝ᵥ (minFirstDiffMatrix N *ᵥ v) := by
      simpa [dotProduct, sq] using Finset.single_le_sum
        (f := fun j ↦ (minFirstDiffMatrix N *ᵥ v) j * (minFirstDiffMatrix N *ᵥ v) j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    linarith [sq_pos_of_ne_zero hi]

/-- Phillips–Twomey second-difference matrix `H_N : Matrix (Fin N) (Fin N) ℝ` with eliminated zero
boundary conditions (`2` on the diagonal, `-1` on the first off-diagonals, Section 4.1). -/
def twomeyDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

lemma twomeyDiffMatrix_def (N : ℕ) :
    twomeyDiffMatrix N =
      Matrix.of fun i j ↦
        if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

/-- Exact matrix identity `twomeyDiffMatrix N = minFirstDiffRegMatrix N`. -/
theorem twomeyDiffMatrix_eq_minFirstDiffRegMatrix (N : ℕ) :
    twomeyDiffMatrix N = minFirstDiffRegMatrix N := by
  ext i j
  have hi_lt : i.1 < N := i.isLt
  have hj_lt : j.1 < N := j.isLt
  rw [twomeyDiffMatrix_def, Matrix.of_apply, minFirstDiffRegMatrix_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, minFirstDiffMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    let k₀ : Fin (N + 1) := ⟨i.1, by omega⟩
    let k₁ : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
    have hne : k₀ ≠ k₁ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k = k₀ ∨ k = k₁)]
    have hother : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ (k = k₀ ∨ k = k₁)),
        (if k.1 = i.1 then (-1 : ℝ) else if k.1 = i.1 + 1 then 1 else 0) *
        (if k.1 = i.1 then (-1 : ℝ) else if k.1 = i.1 + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hn := (Finset.mem_filter.mp hk).2
        push Not at hn
        have h1 : k.1 ≠ i.1 := fun heq ↦ hn.1 (Fin.ext heq)
        have h2 : k.1 ≠ i.1 + 1 := fun heq ↦ hn.2 (Fin.ext heq)
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    have hpair : Finset.univ.filter (fun k ↦ k = k₀ ∨ k = k₁) = {k₀, k₁} := by
      ext k; simp
    rw [hother, add_zero, hpair, Finset.sum_pair hne]
    have hk0_eq : k₀.1 = i.1 := rfl
    have hk1_ne : k₁.1 ≠ i.1 := by change i.1 + 1 ≠ i.1; omega
    have hk1_eq : k₁.1 = i.1 + 1 := rfl
    rw [ite_eq_left hk0_eq, ite_eq_right hk1_ne, ite_eq_left hk1_eq]
    norm_num
  · rw [ite_eq_right hij]
    by_cases h1 : i.1 + 1 = j.1
    · rw [ite_eq_left (Or.inl h1)]
      let k₁ : Fin (N + 1) := ⟨j.1, by omega⟩
      rw [Finset.sum_eq_single k₁]
      · have hk1_ne : k₁.1 ≠ i.1 := by change j.1 ≠ i.1; omega
        have hk1_eq1 : k₁.1 = i.1 + 1 := h1.symm
        have hk1_eq2 : k₁.1 = j.1 := rfl
        rw [ite_eq_right hk1_ne, ite_eq_left hk1_eq1, ite_eq_left hk1_eq2]
        norm_num
      · intro k _ hne
        have hkj : k.1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq)
        by_cases hki : k.1 = i.1
        · have hne2 : k.1 ≠ j.1 + 1 := by omega
          rw [ite_eq_right hkj, ite_eq_right hne2, mul_zero]
        · have hki1 : k.1 ≠ i.1 + 1 := by omega
          rw [ite_eq_right hki, ite_eq_right hki1, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · by_cases h2 : j.1 + 1 = i.1
      · rw [ite_eq_left (Or.inr h2)]
        let k₀ : Fin (N + 1) := ⟨i.1, by omega⟩
        rw [Finset.sum_eq_single k₀]
        · have hk0_eq : k₀.1 = i.1 := rfl
          have hk0_ne : k₀.1 ≠ j.1 := by change i.1 ≠ j.1; omega
          have hk0_eq2 : k₀.1 = j.1 + 1 := h2.symm
          rw [ite_eq_left hk0_eq, ite_eq_right hk0_ne, ite_eq_left hk0_eq2]
          norm_num
        · intro k _ hne
          have hki : k.1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq)
          have hkj1 : k.1 ≠ j.1 + 1 := by omega
          rw [ite_eq_right hki, ite_eq_right hkj1]
          by_cases hkj : k.1 = j.1
          · have hki1 : k.1 ≠ i.1 + 1 := by omega
            rw [ite_eq_right hki1, zero_mul]
          · rw [ite_eq_right hkj, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right (by tauto)]
        symm
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : k.1 = i.1
          · have hkj : k.1 ≠ j.1 := fun heq ↦ hij (Fin.ext (by omega))
            have hkj1 : k.1 ≠ j.1 + 1 := fun heq ↦ h2 (by omega)
            rw [ite_eq_right hkj, ite_eq_right hkj1, mul_zero]
          · by_cases hki1 : k.1 = i.1 + 1
            · have hkj : k.1 ≠ j.1 := fun heq ↦ h1 (by omega)
              have hkj1 : k.1 ≠ j.1 + 1 := fun heq ↦ hij (Fin.ext (by omega))
              rw [ite_eq_right hkj, ite_eq_right hkj1, mul_zero]
            · rw [ite_eq_right hki, ite_eq_right hki1, zero_mul]

/-- `twomeyDiffMatrix N` is symmetric positive definite for every `N`. -/
theorem twomeyDiffMatrix_posDef (N : ℕ) : (twomeyDiffMatrix N).PosDef := by
  rw [twomeyDiffMatrix_eq_minFirstDiffRegMatrix]
  exact minFirstDiffRegMatrix_posDef N

/-- Phillips–Twomey regularization matrix `R_N = H_Nᵀ H_N` (Section 4.1). -/
def twomeyRegMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (twomeyDiffMatrix N)ᵀ * twomeyDiffMatrix N

lemma twomeyRegMatrix_def (N : ℕ) :
    twomeyRegMatrix N = (twomeyDiffMatrix N)ᵀ * twomeyDiffMatrix N := rfl

/-- `twomeyRegMatrix N = H_Nᵀ H_N` is symmetric positive definite for every `N`. -/
theorem twomeyRegMatrix_posDef (N : ℕ) : (twomeyRegMatrix N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; simp [twomeyRegMatrix_def, Matrix.conjTranspose]
  · have hH : (twomeyDiffMatrix N).PosDef := twomeyDiffMatrix_posDef N
    have hHv : twomeyDiffMatrix N *ᵥ v ≠ 0 := fun h0 ↦ by
      have hquad := hH.dotProduct_mulVec_pos hv
      rw [h0, dotProduct_zero] at hquad
      exact lt_irrefl 0 hquad
    have heq : star v ⬝ᵥ (twomeyRegMatrix N *ᵥ v) =
        (twomeyDiffMatrix N *ᵥ v) ⬝ᵥ (twomeyDiffMatrix N *ᵥ v) := by
      simp only [star_trivial, twomeyRegMatrix_def, ← mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    rw [heq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hHv
    have hge : ((twomeyDiffMatrix N *ᵥ v) i) ^ 2 ≤
        (twomeyDiffMatrix N *ᵥ v) ⬝ᵥ (twomeyDiffMatrix N *ᵥ v) := by
      simpa [dotProduct, sq] using Finset.single_le_sum
        (f := fun j ↦ (twomeyDiffMatrix N *ᵥ v) j * (twomeyDiffMatrix N *ᵥ v) j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    linarith [sq_pos_of_ne_zero hi]

end RegularizationMatrices

/-! ### 2. Gaussian Likelihood, Orthant Normalizing Constant, and Marginal Integrals -/

section GaussianModelIntegrals

/-- The nonnegative orthant `[0, ∞)^ι` in `ι → ℝ`. -/
def orthantSet (ι : Type*) : Set (ι → ℝ) := {n | ∀ i, 0 ≤ n i}

lemma orthantSet_def (ι : Type*) : orthantSet ι = {n | ∀ i, 0 ≤ n i} := rfl

@[simp, grind =] lemma mem_orthantSet_iff {ι : Type*} {n : ι → ℝ} :
    n ∈ orthantSet ι ↔ ∀ i, 0 ≤ n i := Iff.rfl

/-- The nonnegative orthant `orthantSet ι` is measurable when `ι` is countable. -/
theorem measurableSet_orthantSet {ι : Type*} [Countable ι] : MeasurableSet (orthantSet ι) := by
  have heq : orthantSet ι = ⋂ i : ι, {n : ι → ℝ | 0 ≤ n i} := by ext n; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le measurable_const (continuous_apply i).measurable

variable {ι ι_l : Type*} [Fintype ι] [Fintype ι_l]

/-- Gaussian model likelihood `p(e | n, N_k, K_k)` from Equation (4.1) (Section 4.1). -/
noncomputable def gaussianModelLikelihood [DecidableEq ι_l] (K : Matrix ι_l ι ℝ)
    (covMat : Matrix ι_l ι_l ℝ) (e : ι_l → ℝ) (n : ι → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι_l : ℝ) / 2) * |covMat.det| ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))))

lemma gaussianModelLikelihood_def [DecidableEq ι_l] (K : Matrix ι_l ι ℝ)
    (covMat : Matrix ι_l ι_l ℝ) (e : ι_l → ℝ) (n : ι → ℝ) :
    gaussianModelLikelihood K covMat e n =
      (2 * Real.pi) ^ (-(Fintype.card ι_l : ℝ) / 2) * |covMat.det| ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e)))) := rfl

/-- When `covMat` is positive definite, `gaussianModelLikelihood` coincides with
`TauCeti.Probability.multivariateGaussianPDFReal` centered at `K *ᵥ n`. -/
theorem gaussianModelLikelihood_eq_multivariateGaussianPDFReal [DecidableEq ι_l]
    (K : Matrix ι_l ι ℝ) {covMat : Matrix ι_l ι_l ℝ} (hcov : covMat.PosDef)
    (e : ι_l → ℝ) (n : ι → ℝ) :
    gaussianModelLikelihood K covMat e n =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (K *ᵥ n)) covMat
        (WithLp.toLp 2 e) := by
  rw [gaussianModelLikelihood_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [abs_of_pos hcov.det_pos]
  have hinner : ⟪WithLp.toLp 2 e - WithLp.toLp 2 (K *ᵥ n),
      covMat⁻¹.toEuclideanLin (WithLp.toLp 2 e - WithLp.toLp 2 (K *ᵥ n))⟫ =
      (K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e)) := by
    have h1 : (WithLp.toLp 2 e - WithLp.toLp 2 (K *ᵥ n)).ofLp = -(K *ᵥ n - e) := by
      ext i; simp
    have h2 : (covMat⁻¹.toEuclideanLin (WithLp.toLp 2 e - WithLp.toLp 2 (K *ᵥ n))).ofLp =
        covMat⁻¹ *ᵥ -(K *ᵥ n - e) := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, h1]
    have hinner' : ∀ u v : EuclideanSpace ℝ ι_l, ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := fun u v ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner', h1, h2, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hinner]
  congr 2
  ring

/-- Prior normalizing constant `C_kj = ∫_{[0, ∞)^N} exp (- (1/2) γ nᵀ R n) dn` from
Equation (4.3) (Section 4.1). -/
noncomputable def priorNormalizingConst (R : Matrix ι ι ℝ) (γ : ℝ) : ℝ :=
  ∫ n in orthantSet ι, Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)))

lemma priorNormalizingConst_def (R : Matrix ι ι ℝ) (γ : ℝ) :
    priorNormalizingConst R γ =
      ∫ n in orthantSet ι, Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n))) := rfl

private lemma integrable_exp_neg_const_mul_dotProduct (c : ℝ) (hc : 0 < c) :
    Integrable (fun n : ι → ℝ ↦ Real.exp (-c * (n ⬝ᵥ n))) volume := by
  have heq : (fun n : ι → ℝ ↦ Real.exp (-c * (n ⬝ᵥ n))) =
      fun n ↦ ∏ i : ι, Real.exp (-c * (n i) ^ 2) := by
    ext n
    simp_rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, MeasureTheory.volume_pi]
  have hf := Integrable.fintype_prod (f := fun (_ : ι) (x : ℝ) ↦ Real.exp (-c * x ^ 2))
    (μ := fun _ : ι ↦ (volume : Measure ℝ)) fun _ ↦ by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  simpa using hf

/-- Integrability on all of `ι → ℝ` (and hence on `orthantSet ι`) of the Gaussian quadratic
density `exp (- (1/2) γ nᵀ R n)` when `R` is positive definite and `γ > 0`. -/
theorem integrable_priorIntegrand_of_posDef {R : Matrix ι ι ℝ} (hR : R.PosDef) {γ : ℝ}
    (hγ : 0 < γ) :
    Integrable (fun n : ι → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)))) volume := by
  obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hR
  let c : ℝ := (1 / 2 : ℝ) * γ * μ
  have hc : 0 < c := by positivity
  refine (integrable_exp_neg_const_mul_dotProduct c hc).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hmul := mul_le_mul_of_nonneg_left (hray n) (by positivity : 0 ≤ (1 / 2 : ℝ) * γ)
  have hlhs : -(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)) = -((1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n))) := by ring
  have hrhs : -c * (n ⬝ᵥ n) = -((1 / 2 : ℝ) * γ * (μ * (n ⬝ᵥ n))) := by simp only [c]; ring
  linarith

/-- Positivity of `priorNormalizingConst R γ` when `R` is positive definite and `γ > 0`. -/
theorem priorNormalizingConst_pos {R : Matrix ι ι ℝ} (hR : R.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    0 < priorNormalizingConst R γ := by
  rw [priorNormalizingConst_def]
  have hint : IntegrableOn (fun n : ι → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n))))
      (orthantSet ι) volume :=
    (integrable_priorIntegrand_of_posDef hR hγ).integrableOn
  have hmeas_pos : 0 < volume (orthantSet ι) := by
    have hunit : (Set.univ.pi fun _ : ι ↦ Set.Ici (0 : ℝ)) = orthantSet ι := by
      ext n; simp [orthantSet, Pi.le_def]
    rw [← hunit, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ici, Finset.prod_const, Finset.card_univ]
    exact ENNReal.pow_pos (by simp) _
  exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint).mpr
    (by
      have hsupp : Function.support
          (fun n : ι → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)))) = Set.univ := by
        ext n; simp [ne_of_gt (Real.exp_pos _)]
      rw [hsupp, Set.univ_inter]
      exact hmeas_pos)

private lemma integral_Ici_exp_neg_half_mul_sq {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * γ * x ^ 2) =
      Real.sqrt (Real.pi / (2 * γ)) := by
  have hb : 0 < γ / 2 := by positivity
  have heq : (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * γ * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (-(γ / 2) * x ^ 2) := by
    ext x; congr 1; ring
  rw [heq]
  have heven : ∫ x in Set.Iio (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) =
      ∫ x in Set.Ici (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) := by
    have hneg := integral_comp_neg_Ioi (f := fun x : ℝ ↦ Real.exp (-(γ / 2) * x ^ 2)) 0
    rw [neg_zero] at hneg
    calc ∫ x in Set.Iio (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2)
        = ∫ x in Set.Iic (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) := setIntegral_congr_set Iio_ae_eq_Iic
      _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(γ / 2) * (-x) ^ 2) := hneg.symm
      _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) := by simp only [neg_sq]
      _ = ∫ x in Set.Ici (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) := setIntegral_congr_set Ioi_ae_eq_Ici
  have hsplit : (∫ x : ℝ, Real.exp (-(γ / 2) * x ^ 2)) =
      (∫ x in Set.Iic (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2)) +
        (∫ x in Set.Ici (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2)) := by
    have hi := integrable_exp_neg_mul_sq hb
    have hadd := integral_add_compl (measurableSet_Ici (a := (0 : ℝ))) hi
    have hcompl : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := Set.compl_Ici
    have hcongr : ∫ x in (Set.Ici (0 : ℝ))ᶜ, Real.exp (-(γ / 2) * x ^ 2) =
        ∫ x in Set.Iio (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) := by
      rw [hcompl]
    rw [hcongr, setIntegral_congr_set Iio_ae_eq_Iic] at hadd
    linarith [hadd]
  have hIic_Iio : ∫ x in Set.Iic (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) =
      ∫ x in Set.Iio (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [hIic_Iio, heven, ← two_mul, integral_gaussian (γ / 2)] at hsplit
  have h1 : ∫ x in Set.Ici (0 : ℝ), Real.exp (-(γ / 2) * x ^ 2) =
      Real.sqrt (Real.pi / (γ / 2)) / 2 := by linarith
  rw [h1]
  have hp1 : Real.pi / (γ / 2) = 4 * (Real.pi / (2 * γ)) := by field_simp [hγ.ne']; ring
  rw [hp1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Exact closed form `C_kj = (π / (2 γ)) ^ (N / 2)` for standard Tikhonov regularization
`R = I_N` (Section 4.1). -/
theorem priorNormalizingConst_identity {N : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    priorNormalizingConst (1 : Matrix (Fin N) (Fin N) ℝ) γ =
      (Real.pi / (2 * γ)) ^ ((N : ℝ) / 2) := by
  rw [priorNormalizingConst_def]
  have horth : orthantSet (Fin N) = Set.univ.pi fun _ : Fin N ↦ Set.Ici (0 : ℝ) := by
    ext n; simp [orthantSet, Pi.le_def]
  have hprod : (fun n : Fin N → ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ n)))) =
      fun n ↦ ∏ i : Fin N, Real.exp (-(1 / 2 : ℝ) * γ * n i ^ 2) := by
    ext n
    rw [one_mulVec, dotProduct, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
  rw [horth, hprod, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod
    (fun _ x ↦ Real.exp (-(1 / 2 : ℝ) * γ * x ^ 2))]
  simp_rw [integral_Ici_exp_neg_half_mul_sq hγ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Gaussian orthant integral `∫_{[0, ∞)^ι} exp (-(1/2)(nᵀ H n - 2 nᵀ v + q)) dn`
(Section 4.2). -/
noncomputable def gaussianQuadOrthantIntegral (H : Matrix ι ι ℝ) (v : ι → ℝ) (q : ℝ) : ℝ :=
  ∫ n in orthantSet ι, Real.exp (-(1 / 2 : ℝ) * (n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + q))

lemma gaussianQuadOrthantIntegral_def (H : Matrix ι ι ℝ) (v : ι → ℝ) (q : ℝ) :
    gaussianQuadOrthantIntegral H v q =
      ∫ n in orthantSet ι, Real.exp (-(1 / 2 : ℝ) * (n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + q)) := rfl

/-- Exact affine change-of-variables identity for multivariate Gaussian integrals over the
first quadrant (Section 4.2): transforming `n ↦ z = n - H⁻¹ v` for positive definite `H`. -/
theorem gaussianQuadOrthantIntegral_eq_affine_transform [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (v : ι → ℝ) (q : ℝ) :
    gaussianQuadOrthantIntegral H v q =
      Real.exp (-(1 / 2 : ℝ) * (q - v ⬝ᵥ (H⁻¹ *ᵥ v))) *
        Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) *
        ((Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι))⁻¹ *
          ∫ z in {z : ι → ℝ | ∀ i, -(H⁻¹ *ᵥ v) i ≤ z i},
            Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)))) := by
  have hdet_pos : 0 < H⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_pos]
    exact hH.det_pos
  have hsqrt_ne : Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hdet_pos (pow_pos (by positivity) _))).ne'
  rw [mul_assoc, mul_inv_cancel_left₀ hsqrt_ne]
  have hsymm : H.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hH.isHermitian.eq i) j
  have hdot_symm : ∀ x y : ι → ℝ, x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  let m := H⁻¹ *ᵥ v
  have hHm : H *ᵥ m = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit), one_mulVec]
  have hmm_dot : m ⬝ᵥ v = v ⬝ᵥ (H⁻¹ *ᵥ v) := dotProduct_comm m v
  have hcomp : ∀ n : ι → ℝ,
      -(1 / 2 : ℝ) * (n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + q) =
        -(1 / 2 : ℝ) * (q - v ⬝ᵥ (H⁻¹ *ᵥ v)) +
          -(1 / 2 : ℝ) * ((n - m) ⬝ᵥ (H *ᵥ (n - m))) := fun n ↦ by
    have hquad : (n - m) ⬝ᵥ (H *ᵥ (n - m)) =
        n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + v ⬝ᵥ (H⁻¹ *ᵥ v) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot_symm m n, hHm, hmm_dot]
      ring
    rw [hquad]; ring
  rw [gaussianQuadOrthantIntegral_def]
  simp_rw [hcomp, Real.exp_add]
  have hset : orthantSet ι = (fun n ↦ n - m) ⁻¹' {z : ι → ℝ | ∀ i, -m i ≤ z i} := by
    ext n; simp only [orthantSet, Set.mem_ofPred_eq, Set.mem_preimage, Pi.sub_apply]
    exact forall_congr' fun i ↦ by rw [neg_le_iff_add_nonneg]; constructor <;> intro h <;> linarith
  rw [← integral_indicator measurableSet_orthantSet, hset]
  have hind : (fun n : ι → ℝ ↦ Set.indicator ((fun n ↦ n - m) ⁻¹' {z : ι → ℝ | ∀ i, -m i ≤ z i})
      (fun n ↦ Real.exp (-(1 / 2 : ℝ) * (q - v ⬝ᵥ (H⁻¹ *ᵥ v))) *
        Real.exp (-(1 / 2 : ℝ) * ((n - m) ⬝ᵥ (H *ᵥ (n - m))))) n) =
      fun n ↦ Real.exp (-(1 / 2 : ℝ) * (q - v ⬝ᵥ (H⁻¹ *ᵥ v))) *
        (Set.indicator {z : ι → ℝ | ∀ i, -m i ≤ z i}
          (fun z : ι → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)))) (n - m)) := by
    classical
    ext n
    by_cases hn : n - m ∈ {z : ι → ℝ | ∀ i, -m i ≤ z i}
    · have hnp : n ∈ (fun n ↦ n - m) ⁻¹' {z : ι → ℝ | ∀ i, -m i ≤ z i} := hn
      rw [Set.indicator_apply, Set.indicator_apply, ite_eq_left hnp, ite_eq_left hn]
    · have hnp : n ∉ (fun n ↦ n - m) ⁻¹' {z : ι → ℝ | ∀ i, -m i ≤ z i} := hn
      rw [Set.indicator_apply, Set.indicator_apply, ite_eq_right hnp, ite_eq_right hn, mul_zero]
  rw [hind, integral_const_mul, integral_sub_right_eq_self]
  have hmeas_z : MeasurableSet {z : ι → ℝ | ∀ i, -m i ≤ z i} := by
    have : {z : ι → ℝ | ∀ i, -m i ≤ z i} = ⋂ i : ι, {z : ι → ℝ | -m i ≤ z i} := by ext z; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (continuous_apply i).measurable
  rw [integral_indicator hmeas_z]

/-- Analytical value of the unconstrained multivariate Gaussian quadratic integral over `ℝ^ι`
(Section 5.2.1): `∫ exp (-(1/2)(nᵀ H n - 2 nᵀ v + q)) dn`. -/
theorem unconstrainedGaussianQuadIntegral [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (v : ι → ℝ) (q : ℝ) :
    (∫ n : ι → ℝ, Real.exp (-(1 / 2 : ℝ) * (n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + q))) =
      Real.exp (-(1 / 2 : ℝ) * (q - v ⬝ᵥ (H⁻¹ *ᵥ v))) *
        Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) := by
  have hsymm : H.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hH.isHermitian.eq i) j
  have hdot_symm : ∀ x y : ι → ℝ, x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  let m := H⁻¹ *ᵥ v
  have hHm : H *ᵥ m = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit), one_mulVec]
  have hmm_dot : m ⬝ᵥ v = v ⬝ᵥ (H⁻¹ *ᵥ v) := dotProduct_comm m v
  have hcomp : ∀ n : ι → ℝ,
      -(1 / 2 : ℝ) * (n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + q) =
        -(1 / 2 : ℝ) * (q - v ⬝ᵥ (H⁻¹ *ᵥ v)) +
          -(1 / 2 : ℝ) * ((n - m) ⬝ᵥ (H *ᵥ (n - m))) := fun n ↦ by
    have hquad : (n - m) ⬝ᵥ (H *ᵥ (n - m)) =
        n ⬝ᵥ (H *ᵥ n) - 2 * (n ⬝ᵥ v) + v ⬝ᵥ (H⁻¹ *ᵥ v) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot_symm m n, hHm, hmm_dot]
      ring
    rw [hquad]; ring
  simp_rw [hcomp, Real.exp_add]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z : ι → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)))) m]
  have hHinv_pd : H⁻¹.PosDef := hH.inv
  have hpdf_prob : ∫ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹ x = 1 := by
    have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hHinv_pd 0
    let _ : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) H⁻¹) :=
      inferInstance
    have hl : ∫⁻ x : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDF 0 H⁻¹ x = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmeas, measure_univ]
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 H⁻¹))
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 H⁻¹).aestronglyMeasurable]
    simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
    rw [hl, ENNReal.toReal_one]
  have htoLp : (∫ z : ι → ℝ, Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)))) =
      ∫ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp))) := by
    rw [← (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  rw [htoLp]
  have hpdf_eq : ∀ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal 0 H⁻¹ x =
        (Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp))) := by
    intro x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, Matrix.nonsing_inv_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit)]
    have hinner : ⟪x, H.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner]
    have hconst : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * H⁻¹.det ^ (-(1 : ℝ) / 2) =
        (Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι))⁻¹ := by
      rw [Real.sqrt_mul hHinv_pd.det_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (2 * Real.pi) (Fintype.card ι),
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv,
        ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi),
        ← Real.rpow_neg hHinv_pd.det_pos.le, mul_comm]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hconst]
    congr 2; ring
  simp_rw [hpdf_eq, integral_const_mul] at hpdf_prob
  have hint_x : ∫ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp))) =
      Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) := by
    have hsqrt_pos : 0 < Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) :=
      Real.sqrt_pos.mpr (mul_pos hHinv_pd.det_pos (pow_pos (by positivity) _))
    calc ∫ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)))
        = Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) *
            ((Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι))⁻¹ *
              ∫ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
      _ = Real.sqrt (H⁻¹.det * (2 * Real.pi) ^ Fintype.card ι) := by rw [hpdf_prob, mul_one]
  rw [hint_x]

/-- Marginal likelihood `p(e | N_i, γ_{ij})` from Equation (4.4) (Section 4.1). -/
noncomputable def marginalLikelihood [DecidableEq ι_l] (K : Matrix ι_l ι ℝ)
    (covMat : Matrix ι_l ι_l ℝ) (R : Matrix ι ι ℝ) (γ : ℝ) (e : ι_l → ℝ) : ℝ :=
  let B := (2 * Real.pi) ^ ((Fintype.card ι_l : ℝ) / 2) * Real.sqrt |covMat.det|
  (B * priorNormalizingConst R γ)⁻¹ *
    ∫ n in orthantSet ι,
      Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) -
        (1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)))

/-- Normalized Bayesian posterior model probabilities `p(N_k, γ_{kt} | e)` under uniform model
hyperprior (Sections 4.1–4.2, Algorithm 2). -/
noncomputable def posteriorModelProbs {M : Type*} [Fintype M] (unnorm : M → ℝ) (k : M) : ℝ :=
  unnorm k / ∑ m : M, unnorm m

lemma posteriorModelProbs_def {M : Type*} [Fintype M] (unnorm : M → ℝ) (k : M) :
    posteriorModelProbs unnorm k = unnorm k / ∑ m : M, unnorm m := rfl

/-- When the sum of unnormalized marginal likelihoods is positive, `posteriorModelProbs` forms
a discrete probability distribution summing to `1`. -/
theorem posteriorModelProbs_sum_eq_one {M : Type*} [Fintype M] {unnorm : M → ℝ}
    (hsum : ∑ m : M, unnorm m ≠ 0) : ∑ k : M, posteriorModelProbs unnorm k = 1 := by
  simp_rw [posteriorModelProbs_def, ← Finset.sum_div]
  exact div_self hsum

/-- Bayesian Information Criterion (BIC) score from Section 5.2.1:
`-2 (- (N_l / 2) log (2π) - (1/2) log det(Σ_σ) - (1/2) ‖Σ_σ^(-1/2)(K_N n_ml - e)‖₂²) + N log N_l`.
-/
noncomputable def bicScore (N_l N : ℕ) (detSigma resNormSq : ℝ) : ℝ :=
  -2 * (-(1 / 2 : ℝ) * (N_l : ℝ) * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log detSigma - (1 / 2 : ℝ) * resNormSq) +
    (N : ℝ) * Real.log (N_l : ℝ)

lemma bicScore_def (N_l N : ℕ) (detSigma resNormSq : ℝ) :
    bicScore N_l N detSigma resNormSq =
      -2 * (-(1 / 2 : ℝ) * (N_l : ℝ) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log detSigma - (1 / 2 : ℝ) * resNormSq) +
        (N : ℝ) * Real.log (N_l : ℝ) := rfl

/-- Connection between `marginalLikelihood` (Equation (4.4)) and the integral of
`gaussianModelLikelihood` times the normalized nonnegative Tikhonov prior (Equation (4.2)). -/
theorem marginalLikelihood_eq_integral_likelihood_mul_prior [DecidableEq ι_l]
    (K : Matrix ι_l ι ℝ) {covMat : Matrix ι_l ι_l ℝ} (hcov : covMat.PosDef)
    (R : Matrix ι ι ℝ) (γ : ℝ) (e : ι_l → ℝ) :
    marginalLikelihood K covMat R γ e =
      ∫ n in orthantSet ι,
        gaussianModelLikelihood K covMat e n *
          ((priorNormalizingConst R γ)⁻¹ *
            Real.exp (-(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)))) := by
  have hdet_pos : 0 < |covMat.det| := abs_pos.mpr hcov.det_pos.ne'
  have hB : ((2 * Real.pi) ^ ((Fintype.card ι_l : ℝ) / 2) * Real.sqrt |covMat.det|)⁻¹ =
      (2 * Real.pi) ^ (-(Fintype.card ι_l : ℝ) / 2) * |covMat.det| ^ (-(1 : ℝ) / 2) := by
    rw [mul_inv]
    congr 1
    · rw [← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi)]
      congr 1; ring
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet_pos.le]
      congr 1; ring
  rw [marginalLikelihood, mul_inv]
  have hmul : ((2 * Real.pi) ^ ((Fintype.card ι_l : ℝ) / 2) * Real.sqrt |covMat.det|)⁻¹ *
      (priorNormalizingConst R γ)⁻¹ =
      ((2 * Real.pi) ^ (-(Fintype.card ι_l : ℝ) / 2) * |covMat.det| ^ (-(1 : ℝ) / 2)) *
        (priorNormalizingConst R γ)⁻¹ := by
    rw [hB]
  rw [hmul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orthantSet fun n _ ↦ ?_
  rw [gaussianModelLikelihood_def]
  have hexp : -(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) -
      (1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)) =
      -(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) +
        -(1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)) := by ring
  rw [hexp, Real.exp_add]
  ring

/-- Expression of `marginalLikelihood` via `gaussianQuadOrthantIntegral` (`H = Kᵀ covMat⁻¹ K + γ R`,
`v = Kᵀ covMat⁻¹ e`, `q = eᵀ covMat⁻¹ e`, Section 4.2). -/
theorem marginalLikelihood_eq_gaussianQuadOrthantIntegral [DecidableEq ι_l]
    (K : Matrix ι_l ι ℝ) {covMat : Matrix ι_l ι_l ℝ} (hcov : covMat.PosDef)
    (R : Matrix ι ι ℝ) (γ : ℝ) (e : ι_l → ℝ) :
    marginalLikelihood K covMat R γ e =
      (((2 * Real.pi) ^ ((Fintype.card ι_l : ℝ) / 2) * Real.sqrt |covMat.det|) *
          priorNormalizingConst R γ)⁻¹ *
        gaussianQuadOrthantIntegral (Kᵀ * covMat⁻¹ * K + γ • R)
          (Kᵀ *ᵥ (covMat⁻¹ *ᵥ e)) (e ⬝ᵥ (covMat⁻¹ *ᵥ e)) := by
  have hsymm : covMat⁻¹.IsSymm := by
    have hpd := hcov.inv
    ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hpd.isHermitian.eq i) j
  have hdot_symm : ∀ x y : ι_l → ℝ, x ⬝ᵥ (covMat⁻¹ *ᵥ y) = y ⬝ᵥ (covMat⁻¹ *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  rw [marginalLikelihood, gaussianQuadOrthantIntegral_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_orthantSet fun n _ ↦ ?_
  congr 1
  have h1 : (K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e)) =
      n ⬝ᵥ ((Kᵀ * covMat⁻¹ * K) *ᵥ n) - 2 * (n ⬝ᵥ (Kᵀ *ᵥ (covMat⁻¹ *ᵥ e))) +
        e ⬝ᵥ (covMat⁻¹ *ᵥ e) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot_symm e (K *ᵥ n)]
    have ha : (K *ᵥ n) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n)) = n ⬝ᵥ ((Kᵀ * covMat⁻¹ * K) *ᵥ n) := by
      calc (K *ᵥ n) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n))
          = n ⬝ᵥ (Kᵀ *ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n))) := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        _ = n ⬝ᵥ ((Kᵀ * covMat⁻¹ * K) *ᵥ n) := by
            rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hb : (K *ᵥ n) ⬝ᵥ (covMat⁻¹ *ᵥ e) = n ⬝ᵥ (Kᵀ *ᵥ (covMat⁻¹ *ᵥ e)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    rw [ha, hb]; ring
  rw [h1, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Positivity of `marginalLikelihood K covMat R γ e` when `covMat` and `R` are positive definite
and `γ > 0`. -/
theorem marginalLikelihood_pos [DecidableEq ι_l] (K : Matrix ι_l ι ℝ)
    {covMat : Matrix ι_l ι_l ℝ} (hcov : covMat.PosDef) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (e : ι_l → ℝ) :
    0 < marginalLikelihood K covMat R γ e := by
  have hdet_pos : 0 < |covMat.det| := abs_pos.mpr hcov.det_pos.ne'
  have hB_pos : 0 < (2 * Real.pi) ^ ((Fintype.card ι_l : ℝ) / 2) * Real.sqrt |covMat.det| :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hdet_pos)
  have hC_pos : 0 < priorNormalizingConst R γ := priorNormalizingConst_pos hR hγ
  have hquad_nn : ∀ n : ι → ℝ,
      0 ≤ (K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e)) := fun n ↦ by
    simpa using hcov.inv.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ n - e)
  have hint : IntegrableOn
      (fun n : ι → ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) -
          (1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n))))
      (orthantSet ι) volume := by
    refine ((integrable_priorIntegrand_of_posDef hR hγ).integrableOn).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun n ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [hquad_nn n]
  have hmeas_pos : 0 < volume (orthantSet ι) := by
    have hunit : (Set.univ.pi fun _ : ι ↦ Set.Ici (0 : ℝ)) = orthantSet ι := by
      ext n; simp [orthantSet, Pi.le_def]
    rw [← hunit, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ici, Finset.prod_const, Finset.card_univ]
    exact ENNReal.pow_pos (by simp) _
  have hint_pos : 0 < ∫ n in orthantSet ι,
      Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) -
        (1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n))) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint).mpr ?_
    have hsupp : Function.support
        (fun n : ι → ℝ ↦
          Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) -
            (1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)))) = Set.univ := by
      ext n; simp [ne_of_gt (Real.exp_pos _)]
    rw [hsupp, Set.univ_inter]
    exact hmeas_pos
  rw [marginalLikelihood]
  exact mul_pos (inv_pos.mpr (mul_pos hB_pos hC_pos)) hint_pos

/-- Under positive-definite noise covariance `covMat`, positive-definite prior matrices `R m`, and
positive regularization parameters `γ m`, the normalized Bayesian model posterior probabilities
`posteriorModelProbs` for `marginalLikelihood` are strictly positive and sum to `1`. -/
theorem posteriorModelProbs_marginalLikelihood_sum_eq_one [DecidableEq ι_l]
    {M : Type*} [Nonempty M] [Fintype M] {dim : M → ℕ}
    (K : ∀ m : M, Matrix ι_l (Fin (dim m)) ℝ) {covMat : Matrix ι_l ι_l ℝ} (hcov : covMat.PosDef)
    (R : ∀ m : M, Matrix (Fin (dim m)) (Fin (dim m)) ℝ) (hR : ∀ m, (R m).PosDef)
    (γ : M → ℝ) (hγ : ∀ m, 0 < γ m) (e : ι_l → ℝ) :
    (∀ k : M, 0 < posteriorModelProbs (fun m ↦ marginalLikelihood (K m) covMat (R m) (γ m) e) k) ∧
      ∑ k : M, posteriorModelProbs (fun m ↦ marginalLikelihood (K m) covMat (R m) (γ m) e) k =
        1 := by
  have hpos : ∀ m : M, 0 < marginalLikelihood (K m) covMat (R m) (γ m) e :=
    fun m ↦ marginalLikelihood_pos (K m) hcov (hR m) (hγ m) e
  have hsum_pos : 0 < ∑ m : M, marginalLikelihood (K m) covMat (R m) (γ m) e :=
    Finset.sum_pos (fun m _ ↦ hpos m) Finset.univ_nonempty
  exact ⟨fun k ↦ div_pos (hpos k) hsum_pos, posteriorModelProbs_sum_eq_one hsum_pos.ne'⟩

/-- Exact relation `-2 log p(e | n, N, K) + N log N_l =
bicScore N_l N covMat.det ‖Σ^{-1/2}(K n - e)‖₂²` for positive-definite covariance `covMat`
(Section 5.2.1). -/
theorem bicScore_eq_neg_two_log_likelihood [DecidableEq ι_l] (K : Matrix ι_l ι ℝ)
    {covMat : Matrix ι_l ι_l ℝ} (hcov : covMat.PosDef) (e : ι_l → ℝ) (n : ι → ℝ) (N : ℕ) :
    bicScore (Fintype.card ι_l) N covMat.det ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e))) =
      -2 * Real.log (gaussianModelLikelihood K covMat e n) +
        (N : ℝ) * Real.log (Fintype.card ι_l : ℝ) := by
  rw [bicScore_def, gaussianModelLikelihood_def, abs_of_pos hcov.det_pos]
  have hp1 : 0 < (2 * Real.pi) ^ (-(Fintype.card ι_l : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hp2 : 0 < covMat.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hcov.det_pos _
  have hp3 : 0 < Real.exp (-(1 / 2 : ℝ) * ((K *ᵥ n - e) ⬝ᵥ (covMat⁻¹ *ᵥ (K *ᵥ n - e)))) :=
    Real.exp_pos _
  rw [Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow (by positivity), Real.log_rpow hcov.det_pos, Real.log_exp]
  ring

end GaussianModelIntegrals

end Papers.arxiv_1606_01293
