module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Vasilievich Bobyl, Andrei Georgievich Zabrodskii, Mikhail Evgenievich Kompan,
Vladislav Gennadievich Malyshkin, Olga Valentinovna Novikova, Ekaterina Evgenievna Terukova, and
Dmitry Valentinovich Agafonov, "Generalized Radon--Nikodym Spectral Approach. Application to
Relaxation Dynamics Study", arXiv:1611.07386v5 (2018-07-18), https://arxiv.org/abs/1611.07386.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.GolubWelsch
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Quadrature
public import PaperLib.NumericalAnalysis.Approximation.RadonNikodymSpectral

/-!
# Spectral Construction of Gaussian Quadrature from the Coordinate-Multiplication Pencil

This module formalizes the Gaussian quadrature theorem in Sec. IV (fourth bullet) of
Bobyl--Zabrodskii--Kompan--Malyshkin--Novikova--Terukova--Agafonov (`arXiv:1611.07386v5`,
2018-07-18): for a finite Borel measure `μ` admitting a three-term orthonormal polynomial system
`{p_k}` on `[a, b]` and any basis `{Q_k}_{k=0}^{n-1}` spanning `Polynomial.degreeLT ℝ n` (given
by an invertible linear transformation `C` of `{p_k}`), the generalized eigenproblem
`M^L α^{[i]} = λ^{[i]} M^R α^{[i]}` (Eq. (16)) with
`M^L_{jk} = ∫ x Q_j(x) Q_k(x) dμ` and `M^R_{jk} = ∫ Q_j(x) Q_k(x) dμ` satisfies:

1. **Matrix identification**: in the orthonormal basis `{p_k}`, `M^R = I_n` and `M^L = J_n`
   (the symmetric tridiagonal Jacobi matrix), so for any invertible basis change `C`,
   `M^R = Cᵀ C` is symmetric positive definite and `M^L = Cᵀ J_n C` is symmetric.
2. **Nodes as generalized eigenvalues**: the generalized eigenvalues `λ^{[i]}` are precisely the
   `n` distinct interior Gaussian quadrature nodes `gaussNode hs hn j ∈ (a, b)` (bijectively).
3. **Lagrange vanishing and proportionality**: every `M^R`-normalized generalized eigenpolynomial
   `ψ^{[i]}(x) = ∑ k, α^{[i]}_k Q_k(x)` (Eq. (17)) vanishes at all other Gaussian nodes
   (`ψ^{[i]}(λ^{[j]}) = 0` for `i ≠ j`), is nonzero at its own node `λ^{[i]}`, and is proportional
   to the `i`-th Lagrange interpolating polynomial on the Gaussian nodes.
4. **Gaussian weights and Christoffel identity**: `1 / (ψ^{[i]}(λ^{[i]}))^2 = gaussWeight hs hn j`
   (matching the reciprocal diagonal Christoffel kernel `1 / ∑_i (ψ^{[i]}(λ^{[j]}))^2`), yielding
   degree-`(2n - 1)` exact Gaussian quadrature
   `∫ q(x) dμ = ∑ i, q(λ^{[i]}) / (ψ^{[i]}(λ^{[i]}))^2`.
5. **Intended-domain instantiation**: concrete witness on the first-kind Chebyshev measure
   `μ_T` (`Polynomial.exists_isThreeTermOrthonormalSystem_measureT`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1611_07386`:

* `measureGramMatrix`, `measureGramMatrix_def`, `measureGramMatrix_apply`, `measureCoordMatrix`,
  `measureCoordMatrix_def`, `measureCoordMatrix_apply`, `transformPolyBasis`,
  `transformPolyBasis_def`, `eval_transformPolyBasis`, `measureGramMatrix_orthonormal_eq_one`,
  `measureCoordMatrix_orthonormal_eq_jacobiMatrix`, `measureGramMatrix_congr`,
  `measureCoordMatrix_congr`, `posDef_measureGramMatrix_of_basisChange`,
  `isHermitian_measureCoordMatrix_of_basisChange`.
* `pencilEigenpoly`, `pencilEigenpoly_def`, `pencilEigenpoly_eval`,
  `pencilEigenvalues_coord_injective`, `exists_gaussNode_eq_pencilEigenvalue`,
  `pencilEigenpoly_eval_eq_zero_of_ne`, `pencilEigenpoly_eval_self_sq_inv_eq_gaussWeight`,
  `pencilEigenpoly_eq_smul_lagrange`, `christoffel_inv_at_node_eq_gaussWeight`,
  `integral_eval_eq_sum_div_sq_pencilEigenpoly`, `gaussQuadrature_chebyshev_witness`.

## Source correspondence

`arXiv:1611.07386v5` (2018-07-18):
* Sec. II (following Eq. (8)) & Sec. III (following Eq. (19)) (Christoffel function):
  `christoffel_inv_at_node_eq_gaussWeight`.
* Sec. IV, fourth bullet: `measureGramMatrix`, `measureCoordMatrix`,
  `exists_gaussNode_eq_pencilEigenvalue`, `pencilEigenpoly_eval_eq_zero_of_ne`,
  `pencilEigenpoly_eval_self_sq_inv_eq_gaussWeight`, `pencilEigenpoly_eq_smul_lagrange`,
  `integral_eval_eq_sum_div_sq_pencilEigenpoly`, `gaussQuadrature_chebyshev_witness`.
-/

public section

open MeasureTheory Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_1611_07386

section MeasurePencil

variable {a b : ℝ} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {α β : ℕ → ℝ} {n : ℕ}

private lemma isFiniteMeasure_of_isThreeTermOrthonormalSystem
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  have hne : μ (Set.Icc a b) ≠ ⊤ := by
    intro htop
    have hpos := hs.measureReal_Icc_pos
    rw [measureReal_def, htop, ENNReal.toReal_top] at hpos
    exact lt_irrefl 0 hpos
  have huniv : μ Set.univ = μ (Set.Icc a b) := by
    calc μ Set.univ
        = (μ.restrict (Set.Icc a b)) Set.univ :=
            (congrArg (· Set.univ) hs.restrict_Icc_eq_self).symm
      _ = μ (Set.Icc a b) := Measure.restrict_apply_univ _
  rw [huniv]
  exact hne.lt_top

/-- Measure Gram matrix `M^R_{jk} = ∫ Q_j(x) Q_k(x) dμ` for a polynomial basis `Q : Fin n →
ℝ[X]`. -/
@[expose] noncomputable def measureGramMatrix (μ : Measure ℝ) (Q : Fin n → ℝ[X]) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ x, (Q j).eval x * (Q k).eval x ∂μ

/-- Definitional unfolding of `measureGramMatrix`. -/
theorem measureGramMatrix_def (μ : Measure ℝ) (Q : Fin n → ℝ[X]) :
    measureGramMatrix μ Q = Matrix.of fun j k ↦ ∫ x, (Q j).eval x * (Q k).eval x ∂μ := rfl

/-- Entrywise formula for `measureGramMatrix`. -/
@[scoped simp]
theorem measureGramMatrix_apply (μ : Measure ℝ) (Q : Fin n → ℝ[X]) (j k : Fin n) :
    measureGramMatrix μ Q j k = ∫ x, (Q j).eval x * (Q k).eval x ∂μ := rfl

/-- Coordinate-multiplication moment matrix `M^L_{jk} = ∫ x Q_j(x) Q_k(x) dμ` for a polynomial
basis `Q : Fin n → ℝ[X]`. -/
@[expose] noncomputable def measureCoordMatrix (μ : Measure ℝ) (Q : Fin n → ℝ[X]) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ x, x * (Q j).eval x * (Q k).eval x ∂μ

/-- Definitional unfolding of `measureCoordMatrix`. -/
theorem measureCoordMatrix_def (μ : Measure ℝ) (Q : Fin n → ℝ[X]) :
    measureCoordMatrix μ Q = Matrix.of fun j k ↦ ∫ x, x * (Q j).eval x * (Q k).eval x ∂μ := rfl

/-- Entrywise formula for `measureCoordMatrix`. -/
@[scoped simp]
theorem measureCoordMatrix_apply (μ : Measure ℝ) (Q : Fin n → ℝ[X]) (j k : Fin n) :
    measureCoordMatrix μ Q j k = ∫ x, x * (Q j).eval x * (Q k).eval x ∂μ := rfl

/-- Basis transformation of a finite polynomial family `Q'_j = ∑ k, C k j • Q_k`. -/
@[expose] noncomputable def transformPolyBasis (C : Matrix (Fin n) (Fin n) ℝ) (Q : Fin n → ℝ[X])
    (j : Fin n) : ℝ[X] :=
  ∑ k : Fin n, Polynomial.C (C k j) * Q k

/-- Definitional unfolding of `transformPolyBasis`. -/
theorem transformPolyBasis_def (C : Matrix (Fin n) (Fin n) ℝ) (Q : Fin n → ℝ[X])
    (j : Fin n) :
    transformPolyBasis C Q j = ∑ k : Fin n, Polynomial.C (C k j) * Q k := rfl

/-- Evaluation of `transformPolyBasis C Q j` at `x : ℝ`. -/
@[scoped simp]
theorem eval_transformPolyBasis (C : Matrix (Fin n) (Fin n) ℝ) (Q : Fin n → ℝ[X])
    (j : Fin n) (x : ℝ) :
    (transformPolyBasis C Q j).eval x = ∑ k : Fin n, C k j * (Q k).eval x := by
  change Polynomial.evalRingHom x (∑ k : Fin n, Polynomial.C (C k j) * Q k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coe_evalRingHom]

/-- In the orthonormal polynomial basis `{p_k}_{k < n}`, `measureGramMatrix` is the identity
matrix `1`. -/
theorem measureGramMatrix_orthonormal_eq_one (hs : IsThreeTermOrthonormalSystem a b μ p α β) :
    measureGramMatrix μ (fun k : Fin n ↦ p k) = 1 := by
  ext j k
  simp only [measureGramMatrix_apply, Matrix.one_apply, hs.integral_eval_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
    simp [hjk, hval]

/-- In the orthonormal polynomial basis `{p_k}_{k < n}`, `measureCoordMatrix` is the symmetric
tridiagonal Jacobi matrix `jacobiMatrix α β n`. -/
theorem measureCoordMatrix_orthonormal_eq_jacobiMatrix
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) :
    measureCoordMatrix μ (fun k : Fin n ↦ p k) = jacobiMatrix α β n := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_isThreeTermOrthonormalSystem hs
  ext j k
  simp only [measureCoordMatrix_apply]
  have hmul : ∀ x : ℝ, x * (p j).eval x * (p k).eval x = (X * p j).eval x * (p k).eval x := by
    intro x; simp
  simp_rw [hmul]
  by_cases hj0 : (j : ℕ) = 0
  · have hrec : X * p j = C (α 0) * p 0 + C (β 1) * p 1 := by
      rw [hj0]; exact hs.mul_X_zero
    have h1 : Integrable (fun x ↦ α 0 * ((p 0).eval x * (p k).eval x)) μ :=
      hs.integrable_of_continuous (continuous_const.mul ((p 0).continuous.mul (p k).continuous))
    have h2 : Integrable (fun x ↦ β 1 * ((p 1).eval x * (p k).eval x)) μ :=
      hs.integrable_of_continuous (continuous_const.mul ((p 1).continuous.mul (p k).continuous))
    have hrew : (fun x ↦ (X * p j).eval x * (p k).eval x) =
        fun x ↦ α 0 * ((p 0).eval x * (p k).eval x) + β 1 * ((p 1).eval x * (p k).eval x) := by
      ext x; rw [hrec]; simp only [eval_add, eval_mul, eval_C]; ring
    rw [hrew, integral_add h1 h2, integral_const_mul, integral_const_mul,
      hs.integral_eval_mul, hs.integral_eval_mul]
    by_cases hk0 : (k : ℕ) = 0
    · have hjk : j = k := Fin.ext (hj0.trans hk0.symm)
      subst hjk
      rw [jacobiMatrix_apply_diag, hj0]
      simp
    · by_cases hk1 : (k : ℕ) = 1
      · have hsucc : (j : ℕ) + 1 = (k : ℕ) := by omega
        rw [jacobiMatrix_apply_succ_right α β hsucc, hk1]
        simp
      · have hne : (j : ℕ) ≠ (k : ℕ) := by omega
        have hs1 : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
        have hs2 : (k : ℕ) + 1 ≠ (j : ℕ) := by omega
        rw [jacobiMatrix_apply_eq_zero α β hne hs1 hs2]
        have h0k : (0 : ℕ) ≠ (k : ℕ) := Ne.symm hk0
        have h1k : (1 : ℕ) ≠ (k : ℕ) := Ne.symm hk1
        simp [h0k, h1k]
  · have hj1 : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.mpr hj0
    have hrec := hs.mul_X_of_one_le hj1
    have h1 : Integrable (fun x ↦ β j * ((p ((j : ℕ) - 1)).eval x * (p k).eval x)) μ :=
      hs.integrable_of_continuous (continuous_const.mul ((p _).continuous.mul (p k).continuous))
    have h2 : Integrable (fun x ↦ α j * ((p j).eval x * (p k).eval x)) μ :=
      hs.integrable_of_continuous (continuous_const.mul ((p _).continuous.mul (p k).continuous))
    have h3 : Integrable (fun x ↦ β ((j : ℕ) + 1) * ((p ((j : ℕ) + 1)).eval x * (p k).eval x)) μ :=
      hs.integrable_of_continuous (continuous_const.mul ((p _).continuous.mul (p k).continuous))
    have h12 : Integrable (fun x ↦ β j * ((p ((j : ℕ) - 1)).eval x * (p k).eval x) +
        α j * ((p j).eval x * (p k).eval x)) μ := h1.add h2
    have hrew : (fun x ↦ (X * p j).eval x * (p k).eval x) =
        fun x ↦ (β j * ((p ((j : ℕ) - 1)).eval x * (p k).eval x) +
          α j * ((p j).eval x * (p k).eval x)) +
          β ((j : ℕ) + 1) * ((p ((j : ℕ) + 1)).eval x * (p k).eval x) := by
      ext x; rw [hrec]; simp only [eval_add, eval_mul, eval_C]; ring
    rw [hrew, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hs.integral_eval_mul, hs.integral_eval_mul, hs.integral_eval_mul]
    by_cases hjk : (j : ℕ) = (k : ℕ)
    · have hfin : j = k := Fin.ext hjk
      subst hfin
      rw [jacobiMatrix_apply_diag]
      have hne1 : (j : ℕ) - 1 ≠ (j : ℕ) := by omega
      simp [hne1]
    · by_cases hsr : (j : ℕ) + 1 = (k : ℕ)
      · rw [jacobiMatrix_apply_succ_right α β hsr, hsr]
        have hne1 : (j : ℕ) - 1 ≠ (k : ℕ) := by omega
        simp [hne1, hjk]
      · by_cases hsl : (k : ℕ) + 1 = (j : ℕ)
        · rw [jacobiMatrix_apply_succ_left α β hsl]
          have heq1 : (j : ℕ) - 1 = (k : ℕ) := by omega
          have hne2 : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
          simp [heq1, hjk, hne2]
        · rw [jacobiMatrix_apply_eq_zero α β hjk hsr hsl]
          have hne1 : (j : ℕ) - 1 ≠ (k : ℕ) := by omega
          simp [hne1, hjk, hsr]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf k (Finset.mem_insert_self k s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Under a basis change `Q' = transformPolyBasis C Q`, the Gram matrix transforms by congruence
`M^R(Q') = Cᵀ * M^R(Q) * C`. -/
theorem measureGramMatrix_congr
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (C : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin n → ℝ[X]) :
    measureGramMatrix μ (transformPolyBasis C Q) = Cᵀ * measureGramMatrix μ Q * C := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_isThreeTermOrthonormalSystem hs
  ext j k
  simp only [measureGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    eval_transformPolyBasis]
  have hint : ∀ r s : Fin n,
      Integrable (fun x ↦ C r j * C s k * ((Q r).eval x * (Q s).eval x)) μ := fun r s ↦
    hs.integrable_of_continuous (continuous_const.mul ((Q r).continuous.mul (Q s).continuous))
  have hrew : (fun x ↦ (∑ r : Fin n, C r j * (Q r).eval x) * (∑ s : Fin n, C s k * (Q s).eval x)) =
      fun x ↦ ∑ r : Fin n, ∑ s : Fin n, C r j * C s k * ((Q r).eval x * (Q s).eval x) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hrew, integral_finset_sum' Finset.univ fun r _ ↦
    integrable_finset_sum' Finset.univ fun s _ ↦ hint r s]
  calc ∑ r : Fin n, ∫ x, ∑ s : Fin n, C r j * C s k * ((Q r).eval x * (Q s).eval x) ∂μ
      = ∑ r : Fin n, ∑ s : Fin n, C r j * C s k * ∫ x, (Q r).eval x * (Q s).eval x ∂μ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_finset_sum' Finset.univ fun s _ ↦ hint r s]
          refine Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
    _ = ∑ s : Fin n, ∑ r : Fin n, C r j * C s k * ∫ x, (Q r).eval x * (Q s).eval x ∂μ :=
          Finset.sum_comm
    _ = ∑ s : Fin n, (∑ r : Fin n, C r j * ∫ x, (Q r).eval x * (Q s).eval x ∂μ) * C s k := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Under a basis change `Q' = transformPolyBasis C Q`, the coordinate-multiplication matrix
transforms by congruence `M^L(Q') = Cᵀ * M^L(Q) * C`. -/
theorem measureCoordMatrix_congr
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (C : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin n → ℝ[X]) :
    measureCoordMatrix μ (transformPolyBasis C Q) = Cᵀ * measureCoordMatrix μ Q * C := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_isThreeTermOrthonormalSystem hs
  ext j k
  simp only [measureCoordMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    eval_transformPolyBasis]
  have hint : ∀ r s : Fin n,
      Integrable (fun x ↦ C r j * C s k * (x * (Q r).eval x * (Q s).eval x)) μ := fun r s ↦
    hs.integrable_of_continuous
      (continuous_const.mul ((continuous_id.mul (Q r).continuous).mul (Q s).continuous))
  have hrew : (fun x ↦ x * (∑ r : Fin n, C r j * (Q r).eval x) *
        (∑ s : Fin n, C s k * (Q s).eval x)) =
      fun x ↦ ∑ r : Fin n, ∑ s : Fin n, C r j * C s k * (x * (Q r).eval x * (Q s).eval x) := by
    ext x
    rw [Finset.mul_sum (s := Finset.univ) (f := fun r ↦ C r j * (Q r).eval x) x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hrew, integral_finset_sum' Finset.univ fun r _ ↦
    integrable_finset_sum' Finset.univ fun s _ ↦ hint r s]
  calc ∑ r : Fin n, ∫ x, ∑ s : Fin n, C r j * C s k * (x * (Q r).eval x * (Q s).eval x) ∂μ
      = ∑ r : Fin n, ∑ s : Fin n, C r j * C s k * ∫ x, x * (Q r).eval x * (Q s).eval x ∂μ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_finset_sum' Finset.univ fun s _ ↦ hint r s]
          refine Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
    _ = ∑ s : Fin n, ∑ r : Fin n, C r j * C s k * ∫ x, x * (Q r).eval x * (Q s).eval x ∂μ :=
          Finset.sum_comm
    _ = ∑ s : Fin n, (∑ r : Fin n, C r j * ∫ x, x * (Q r).eval x * (Q s).eval x ∂μ) * C s k := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- For any invertible basis transformation `C` of `{p_k}_{k < n}`, the Gram matrix
`measureGramMatrix μ (transformPolyBasis C p)` is symmetric positive definite. -/
theorem posDef_measureGramMatrix_of_basisChange
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUnit C.det) :
    (measureGramMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k))).PosDef := by
  rw [measureGramMatrix_congr hs C, measureGramMatrix_orthonormal_eq_one hs, Matrix.mul_one]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul C (Matrix.isHermitian_one (n := Fin n) (α := ℝ))
  · simp only [star_trivial]
    have hCv : C *ᵥ v ≠ 0 := by
      intro h0
      have := congrArg (C⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact hv this
    have hquad : dotProduct v ((Cᵀ * C) *ᵥ v) = dotProduct (C *ᵥ v) (C *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (C *ᵥ v) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hCv (by ext k; exact hall k)
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- For any basis transformation `C` of `{p_k}_{k < n}`, the coordinate-multiplication matrix
`measureCoordMatrix μ (transformPolyBasis C p)` is symmetric. -/
theorem isHermitian_measureCoordMatrix_of_basisChange
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (C : Matrix (Fin n) (Fin n) ℝ) :
    (measureCoordMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k))).IsHermitian := by
  rw [measureCoordMatrix_congr hs C, measureCoordMatrix_orthonormal_eq_jacobiMatrix hs]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul C (jacobiMatrix_isHermitian α β n)

/-- The `i`-th generalized eigenpolynomial `ψ^{[i]} = ∑ k, v_i(k) • Q_k` of the coordinate
multiplication pencil `(M^L, M^R)` in basis `Q`. -/
@[expose] noncomputable def pencilEigenpoly {ML MR : Matrix (Fin n) (Fin n) ℝ}
    (hL : ML.IsHermitian) (hR : MR.PosDef) (Q : Fin n → ℝ[X]) (i : Fin n) : ℝ[X] :=
  ∑ k : Fin n, Polynomial.C (Matrix.pencilEigenvector hL hR i k) * Q k

/-- Definitional unfolding of `pencilEigenpoly`. -/
theorem pencilEigenpoly_def {ML MR : Matrix (Fin n) (Fin n) ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : Fin n → ℝ[X]) (i : Fin n) :
    pencilEigenpoly hL hR Q i =
      ∑ k : Fin n, Polynomial.C (Matrix.pencilEigenvector hL hR i k) * Q k := rfl

/-- Evaluation of `pencilEigenpoly` coincides with `Matrix.pencilEigenfun`. -/
theorem pencilEigenpoly_eval {ML MR : Matrix (Fin n) (Fin n) ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : Fin n → ℝ[X]) (i : Fin n) (x : ℝ) :
    (pencilEigenpoly hL hR Q i).eval x =
      Matrix.pencilEigenfun hL hR (fun k t ↦ (Q k).eval t) i x := by
  change Polynomial.evalRingHom x
    (∑ k : Fin n, Polynomial.C (Matrix.pencilEigenvector hL hR i k) * Q k) = _
  rw [map_sum, Matrix.pencilEigenfun_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coe_evalRingHom]

/-- `C *ᵥ v_i` is a unit eigenvector of `jacobiMatrix α β n` with eigenvalue `λ_i` whenever `Q =
transformPolyBasis C p` and `C` is invertible. -/
private lemma coord_pencil_jacobi_eigenvector
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUnit C.det) (i : Fin n) :
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    let w := C *ᵥ Matrix.pencilEigenvector hL hR i
    jacobiMatrix α β n *ᵥ w = Matrix.pencilEigenvalues hL hR i • w ∧
      dotProduct w w = 1 := by
  intro hL hR w
  set v := Matrix.pencilEigenvector hL hR i
  set lam := Matrix.pencilEigenvalues hL hR i
  have hML : measureCoordMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) =
      Cᵀ * jacobiMatrix α β n * C := by
    rw [measureCoordMatrix_congr hs C, measureCoordMatrix_orthonormal_eq_jacobiMatrix hs]
  have hMR : measureGramMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) = Cᵀ * C := by
    rw [measureGramMatrix_congr hs C, measureGramMatrix_orthonormal_eq_one hs, Matrix.mul_one]
  have hCT : IsUnit (Cᵀ).det := by rw [Matrix.det_transpose]; exact hC
  have heig : (Cᵀ * jacobiMatrix α β n * C) *ᵥ v = lam • ((Cᵀ * C) *ᵥ v) := by
    have h := Matrix.pencilEigenvector_mulVec_eq hL hR i
    change measureCoordMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) *ᵥ v =
      lam • (measureGramMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) *ᵥ v) at h
    rwa [hML, hMR] at h
  have hnorm : dotProduct v ((Cᵀ * C) *ᵥ v) = 1 := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hR i i
    rw [ite_eq_left rfl] at h
    change dotProduct v (measureGramMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) *ᵥ v) = 1
      at h
    rwa [hMR] at h
  constructor
  · have hmul : Cᵀ *ᵥ (jacobiMatrix α β n *ᵥ w) = Cᵀ *ᵥ (lam • w) := by
      simpa only [w, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Matrix.mul_assoc] using heig
    have := congrArg ((Cᵀ)⁻¹ *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hCT,
      Matrix.one_mul, Matrix.one_mulVec] using this
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hnorm
    exact hnorm

/-- Orthogonality of `C *ᵥ v_i` and `C *ᵥ v_j` for `i ≠ j`. -/
private lemma coord_pencil_jacobi_orthog
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUnit C.det) {i j : Fin n} (hij : i ≠ j) :
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    dotProduct (C *ᵥ Matrix.pencilEigenvector hL hR i) (C *ᵥ Matrix.pencilEigenvector hL hR j) =
      0 := by
  intro hL hR
  set vi := Matrix.pencilEigenvector hL hR i
  set vj := Matrix.pencilEigenvector hL hR j
  have hMR : measureGramMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) = Cᵀ * C := by
    rw [measureGramMatrix_congr hs C, measureGramMatrix_orthonormal_eq_one hs, Matrix.mul_one]
  have h0 := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hR i j
  rw [ite_eq_right hij] at h0
  change dotProduct vi (measureGramMatrix μ (transformPolyBasis C (fun k : Fin n ↦ p k)) *ᵥ vj) = 0
    at h0
  rw [hMR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
  exact h0

/-- Evaluation of `pencilEigenpoly` for `Q = transformPolyBasis C p` equals the dot product of
`w = C *ᵥ v_i` with the orthonormal moment vector `orthonormalMomentVec p n x`. -/
private lemma pencilEigenpoly_eval_eq_dotProduct_orthonormal
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUnit C.det) (i : Fin n) (x : ℝ) :
    let Q := transformPolyBasis C (fun k : Fin n ↦ p k)
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    (pencilEigenpoly hL hR Q i).eval x =
      dotProduct (C *ᵥ Matrix.pencilEigenvector hL hR i) (orthonormalMomentVec p n x) := by
  intro Q hL hR
  rw [pencilEigenpoly_eval, Matrix.pencilEigenfun_def, dotProduct]
  simp only [Q, eval_transformPolyBasis, orthonormalMomentVec_apply]
  calc ∑ k : Fin n, Matrix.pencilEigenvector hL hR i k * ∑ r : Fin n, C r k * (p r).eval x
      = ∑ k : Fin n, ∑ r : Fin n, C r k * Matrix.pencilEigenvector hL hR i k * (p r).eval x := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r : Fin n, ∑ k : Fin n, C r k * Matrix.pencilEigenvector hL hR i k * (p r).eval x :=
          Finset.sum_comm
    _ = ∑ r : Fin n, (C *ᵥ Matrix.pencilEigenvector hL hR i) r * (p r).eval x := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_mul, Matrix.mulVec, dotProduct]

/-- **Gauss-node characterization of the generalized eigenvalues**: for `1 ≤ n` and any
invertible basis transformation `C` of `{p_k}_{k < n}`, every generalized eigenvalue `λ^{[i]}`
of `(M^L, M^R)` is one of the `n` Gaussian quadrature nodes `gaussNode hs hn j`. -/
theorem exists_gaussNode_eq_pencilEigenvalue [IsFiniteMeasure μ]
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) (i : Fin n) :
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    ∃ j : Fin n, gaussNode hs hn j = Matrix.pencilEigenvalues hL hR i := by
  intro hL hR
  obtain ⟨heig, hnorm⟩ := coord_pencil_jacobi_eigenvector hs hC i
  rw [← exists_ne_zero_mulVec_jacobiMatrix_iff hs hn]
  refine ⟨C *ᵥ Matrix.pencilEigenvector hL hR i, ?_, heig⟩
  intro h0
  rw [h0, zero_dotProduct] at hnorm
  norm_num at hnorm

/-- The `n` generalized eigenvalues of `(M^L, M^R)` are pairwise distinct (simple spectrum). -/
theorem pencilEigenvalues_coord_injective
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) :
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    Function.Injective (Matrix.pencilEigenvalues hL hR) := by
  intro hL hR i j hij
  by_contra hne
  obtain ⟨heigi, hnormi⟩ := coord_pencil_jacobi_eigenvector hs hC i
  obtain ⟨heigj, hnormj⟩ := coord_pencil_jacobi_eigenvector hs hC j
  set wi := C *ᵥ Matrix.pencilEigenvector hL hR i
  set wj := C *ᵥ Matrix.pencilEigenvector hL hR j
  have hwi_ne : wi ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hnormi; norm_num at hnormi
  have hwj_ne : wj ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hnormj; norm_num at hnormj
  rcases (mulVec_jacobiMatrix_eq_smul_iff hs hn _ wi).mp heigi with h0 | ⟨-, ci, hci⟩
  · exact hwi_ne h0
  rcases (mulVec_jacobiMatrix_eq_smul_iff hs hn _ wj).mp (hij ▸ heigj) with h0 | ⟨-, cj, hcj⟩
  · exact hwj_ne h0
  have hci_ne : ci ≠ 0 := by intro h0; apply hwi_ne; rw [hci, h0, zero_smul]
  have hcj_ne : cj ≠ 0 := by intro h0; apply hwj_ne; rw [hcj, h0, zero_smul]
  have horth : dotProduct wi wj = 0 := coord_pencil_jacobi_orthog hs hC hne
  rw [hci, hcj, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at horth
  have hphi_pos : 0 < dotProduct (orthonormalMomentVec p n (Matrix.pencilEigenvalues hL hR i))
      (orthonormalMomentVec p n (Matrix.pencilEigenvalues hL hR i)) := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun r _ ↦ mul_self_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    simp only [orthonormalMomentVec_apply, hs.eval_zero_poly]
    exact mul_self_pos.mpr (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _).ne'
  have hprod0 := ((mul_eq_zero.mp horth).resolve_left hci_ne |> mul_eq_zero.mp).resolve_left hcj_ne
  exact hphi_pos.ne' hprod0

/-- **Lagrange vanishing property of generalized eigenpolynomials**: `ψ^{[i]}(λ^{[j]}) = 0` for
all `i ≠ j`. -/
theorem pencilEigenpoly_eval_eq_zero_of_ne
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) {i j : Fin n} (hij : i ≠ j) :
    let Q := transformPolyBasis C (fun k : Fin n ↦ p k)
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    (pencilEigenpoly hL hR Q i).eval (Matrix.pencilEigenvalues hL hR j) = 0 := by
  intro Q hL hR
  rw [pencilEigenpoly_eval_eq_dotProduct_orthonormal hs hC i]
  obtain ⟨heigj, hnormj⟩ := coord_pencil_jacobi_eigenvector hs hC j
  set wi := C *ᵥ Matrix.pencilEigenvector hL hR i
  set wj := C *ᵥ Matrix.pencilEigenvector hL hR j
  have hwj_ne : wj ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hnormj; norm_num at hnormj
  rcases (mulVec_jacobiMatrix_eq_smul_iff hs hn _ wj).mp heigj with h0 | ⟨-, cj, hcj⟩
  · exact (hwj_ne h0).elim
  have hcj_ne : cj ≠ 0 := by intro h0; apply hwj_ne; rw [hcj, h0, zero_smul]
  have horth : dotProduct wi wj = 0 := coord_pencil_jacobi_orthog hs hC hij
  rw [hcj, dotProduct_smul, smul_eq_mul] at horth
  exact (mul_eq_zero.mp horth).resolve_left hcj_ne

/-- **Gaussian quadrature weight formula**: for `λ^{[i]} = gaussNode hs hn j`, `1 /
(ψ^{[i]}(λ^{[i]}))^2 = gaussWeight hs hn j`, and in particular `ψ^{[i]}(λ^{[i]}) ≠ 0`. -/
theorem pencilEigenpoly_eval_self_sq_inv_eq_gaussWeight [IsFiniteMeasure μ]
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) {i j : Fin n}
    (hnode : gaussNode hs hn j = Matrix.pencilEigenvalues
      (isHermitian_measureCoordMatrix_of_basisChange hs C)
      (posDef_measureGramMatrix_of_basisChange hs hC) i) :
    let Q := transformPolyBasis C (fun k : Fin n ↦ p k)
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    ((pencilEigenpoly hL hR Q i).eval (Matrix.pencilEigenvalues hL hR i) ^ 2)⁻¹ =
      gaussWeight hs hn j := by
  intro Q hL hR
  rw [pencilEigenpoly_eval_eq_dotProduct_orthonormal hs hC i]
  obtain ⟨heigi, hnormi⟩ := coord_pencil_jacobi_eigenvector hs hC i
  set wi := C *ᵥ Matrix.pencilEigenvector hL hR i
  have hwi_ne : wi ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hnormi; norm_num at hnormi
  rcases (mulVec_jacobiMatrix_eq_smul_iff hs hn _ wi).mp heigi with h0 | ⟨-, ci, hci⟩
  · exact (hwi_ne h0).elim
  set phi := orthonormalMomentVec p n (Matrix.pencilEigenvalues hL hR i)
  have hphi_sq : dotProduct phi phi = (gaussWeight hs hn j)⁻¹ := by
    rw [gaussWeight_def, inv_inv, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [phi, orthonormalMomentVec_apply, hnode, sq]
  have hci_sq : ci ^ 2 * dotProduct phi phi = 1 := by
    have h := hnormi
    rw [hci, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    linarith
  have hdot_sq : (dotProduct wi phi) ^ 2 = dotProduct phi phi := by
    rw [hci, smul_dotProduct, smul_eq_mul]
    calc (ci * dotProduct phi phi) ^ 2
        = (ci ^ 2 * dotProduct phi phi) * dotProduct phi phi := by ring
      _ = 1 * dotProduct phi phi := by rw [hci_sq]
      _ = dotProduct phi phi := one_mul _
  rw [hdot_sq, hphi_sq, inv_inv]

private lemma degree_C_mul_le' (c : ℝ) (r : ℝ[X]) :
    (Polynomial.C c * r).degree ≤ r.degree :=
  (Polynomial.degree_mul_le _ _).trans
    (by simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := c)) r.degree)

/-- **Lagrange interpolation proportionality**: `ψ^{[i]} = C (ψ^{[i]}(λ^{[i]})) * Lagrange.basis
Finset.univ λ i`. -/
theorem pencilEigenpoly_eq_smul_lagrange
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) (i : Fin n) :
    let Q := transformPolyBasis C (fun k : Fin n ↦ p k)
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    pencilEigenpoly hL hR Q i =
      Polynomial.C ((pencilEigenpoly hL hR Q i).eval (Matrix.pencilEigenvalues hL hR i)) *
        Lagrange.basis Finset.univ (Matrix.pencilEigenvalues hL hR) i := by
  intro Q hL hR
  set lam := Matrix.pencilEigenvalues hL hR
  have hinj : Set.InjOn lam (Finset.univ : Finset (Fin n)) :=
    (pencilEigenvalues_coord_injective hs hn hC).injOn
  have hdeg_Q : ∀ k : Fin n, (Q k).degree < n := by
    intro k
    refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun r _ ↦ ?_
    refine lt_of_le_of_lt (degree_C_mul_le' _ _) ?_
    rw [hs.degree_eq r]
    exact WithBot.coe_lt_coe.mpr r.isLt
  have hdeg_psi : (pencilEigenpoly hL hR Q i).degree < n := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦ ?_
    exact lt_of_le_of_lt (degree_C_mul_le' _ _) (hdeg_Q k)
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := lam)
    (f := pencilEigenpoly hL hR Q i) hinj
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hdeg_psi)
  refine hinterp.trans ?_
  rw [Lagrange.interpolate_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rw [pencilEigenpoly_eval_eq_zero_of_ne hs hn hC hji.symm, map_zero, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Christoffel-function reciprocal identity at every Gaussian node**: `(∑ i,
(ψ^{[i]}(λ^{[k]}))^2)⁻¹ = 1 / (ψ^{[k]}(λ^{[k]}))^2 = gaussWeight hs hn j`. -/
theorem christoffel_inv_at_node_eq_gaussWeight [IsFiniteMeasure μ]
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) {k j : Fin n}
    (hnode : gaussNode hs hn j = Matrix.pencilEigenvalues
      (isHermitian_measureCoordMatrix_of_basisChange hs C)
      (posDef_measureGramMatrix_of_basisChange hs hC) k) :
    let Q := transformPolyBasis C (fun r : Fin n ↦ p r)
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    (∑ i : Fin n, (pencilEigenpoly hL hR Q i).eval (Matrix.pencilEigenvalues hL hR k) ^ 2)⁻¹ =
      gaussWeight hs hn j := by
  intro Q hL hR
  rw [Finset.sum_eq_single k]
  · exact pencilEigenpoly_eval_self_sq_inv_eq_gaussWeight hs hn hC hnode
  · intro i _ hik
    rw [pencilEigenpoly_eval_eq_zero_of_ne hs hn hC hik, zero_pow two_ne_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- **Spectral Gaussian quadrature theorem**: for any invertible basis transformation `C` of
`{p_k}_{k < n}` and any polynomial `q` of degree at most `2n - 1`, `∫ q(x) dμ = ∑ i, q(λ^{[i]})
/ (ψ^{[i]}(λ^{[i]}))^2`. -/
theorem integral_eval_eq_sum_div_sq_pencilEigenpoly
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ (2 * n - 1 : ℕ)) :
    let Q := transformPolyBasis C (fun r : Fin n ↦ p r)
    let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
    let hR := posDef_measureGramMatrix_of_basisChange hs hC
    ∫ x, q.eval x ∂μ =
      ∑ i : Fin n,
        q.eval (Matrix.pencilEigenvalues hL hR i) /
          (pencilEigenpoly hL hR Q i).eval (Matrix.pencilEigenvalues hL hR i) ^ 2 := by
  intro Q hL hR
  have : IsFiniteMeasure μ := isFiniteMeasure_of_isThreeTermOrthonormalSystem hs
  classical
  have hrange : ∀ i : Fin n, ∃ j : Fin n, gaussNode hs hn j = Matrix.pencilEigenvalues hL hR i :=
    exists_gaussNode_eq_pencilEigenvalue hs hn hC
  have hinj : Function.Injective (Matrix.pencilEigenvalues hL hR) :=
    pencilEigenvalues_coord_injective hs hn hC
  let σ : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i ↦ Classical.choose (hrange i))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ by
        have h1 := Classical.choose_spec (hrange i₁)
        have h2 := Classical.choose_spec (hrange i₂)
        exact hinj (h1.symm.trans ((congrArg (gaussNode hs hn) h).trans h2)), rfl⟩)
  have hσ : ∀ i : Fin n, gaussNode hs hn (σ i) = Matrix.pencilEigenvalues hL hR i := fun i ↦
    Classical.choose_spec (hrange i)
  rw [integral_eval_eq_sum_gaussWeight_mul hs hn hq,
    ← σ.sum_comp (fun j ↦ gaussWeight hs hn j * q.eval (gaussNode hs hn j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hσ i, ← pencilEigenpoly_eval_self_sq_inv_eq_gaussWeight hs hn hC (hσ i), div_eq_mul_inv,
    mul_comm]

/-- Intended-domain witness on the first-kind Chebyshev measure `μ_T` on `[-1, 1]` with `n = 2`
and a non-orthogonal upper-triangular basis change `C = Matrix.of (1, 1; 0, 1)`. -/
theorem gaussQuadrature_chebyshev_witness :
    ∃ (p : ℕ → ℝ[X]) (α β : ℕ → ℝ) (hs : IsThreeTermOrthonormalSystem (-1) 1
      Polynomial.Chebyshev.measureT p α β),
      let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then 1 else 0
      ∃ (hC : IsUnit C.det),
        let Q := transformPolyBasis C (fun r : Fin 2 ↦ p r)
        let hL := isHermitian_measureCoordMatrix_of_basisChange hs C
        let hR := posDef_measureGramMatrix_of_basisChange hs hC
        ∀ q ∈ Polynomial.degreeLE ℝ 3,
          ∫ x, q.eval x ∂Polynomial.Chebyshev.measureT =
            ∑ i : Fin 2,
              q.eval (Matrix.pencilEigenvalues hL hR i) /
                (pencilEigenpoly hL hR Q i).eval (Matrix.pencilEigenvalues hL hR i) ^ 2 := by
  obtain ⟨p, α, β, hs⟩ := exists_isThreeTermOrthonormalSystem_measureT
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then 1 else 0
  have hC : IsUnit C.det := by
    have hdet : C.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [C]
    rw [hdet]
    exact isUnit_one
  refine ⟨p, α, β, hs, hC, fun q hq ↦ ?_⟩
  exact integral_eval_eq_sum_div_sq_pencilEigenpoly hs (by norm_num : 1 ≤ 2) hC hq

end MeasurePencil

end Papers.arxiv_1611_07386
