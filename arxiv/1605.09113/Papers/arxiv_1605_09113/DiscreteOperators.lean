module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Feng Pang and Yuping Duan,
   "Primal-dual method to the minimized surface regularization for image restoration",
   arXiv:1605.09113v1 (Image_restoration_by_Pang_.tex), https://arxiv.org/abs/1605.09113v1.
   Original paper copyright (c) 2016 Zhi-Feng Pang and Yuping Duan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Periodic Image Spaces, Gradient/Divergence Adjointness, Operator Norm, and 2D FFT

Section 2 (preliminaries, discrete difference operators, and FFT primal subproblem `(8)`) and
Remark 2.1 (operator-norm bound for $\nabla$) of Zhi-Feng Pang and Yuping Duan, *"Primal-dual
method to the minimized surface regularization for image restoration"* (`arXiv:1605.09113v1`,
`Image_restoration_by_Pang_.tex`, lines 260–334, 375–377):

1. **Discrete $N \times N$ periodic image space $X$ and dual vector-field space $Y$**:
   - `Papers.arxiv_1605_09113.Grid2D N := Fin N × Fin N` (the $N \times N$ periodic pixel grid).
   - `Papers.arxiv_1605_09113.ImageSpace N := EuclideanSpace ℝ (Grid2D N)`
     ($X = \mathbb{R}^{N \times N}$ with Euclidean inner product
     $\langle v, w \rangle_X = \sum_{i,j} v_{i,j} w_{i,j}$ and norm
     $\|v\|_X = \sqrt{\langle v, v \rangle_X}$).
   - `GradFieldSpace N := PiLp 2 (fun _ : Grid2D N ↦ EuclideanSpace ℝ (Fin 2))`
     ($Y \cong X \times X$ with inner product
     $\langle \mathbf{p}, \mathbf{q} \rangle_Y = \sum_{i,j} \sum_{\iota=1}^2 p^\iota_{i,j}
     q^\iota_{i,j}$, Euclidean norm $\|\mathbf{p}\|_Y$, and pixelwise $\ell_2$-infinity ball
     $\mathcal{K} = \{\mathbf{p} \in Y : \max_{i,j} |\mathbf{p}_{i,j}|_2 \le 1\}$).
2. **Periodic forward and backward finite-difference operators**:
   - `Papers.arxiv_1605_09113.fwdDiffX`, `Papers.arxiv_1605_09113.fwdDiffY`: periodic forward
     differences $D^+_x u$ and $D^+_y u$ matching the piecewise wrap-around definitions on lines
     268–280.
   - `Papers.arxiv_1605_09113.bwdDiffX`, `Papers.arxiv_1605_09113.bwdDiffY`: periodic backward
     differences $D^-_x p^1$ and $D^-_y p^2$ matching lines 283–295.
   - `Papers.arxiv_1605_09113.discreteGrad` ($\nabla : X \toL[\mathbb{R}] Y$) and
     `Papers.arxiv_1605_09113.discreteDiv` ($\mathrm{div} : Y \toL[\mathbb{R}] X$).
3. **Exact adjointness and sharp operator norm**:
   - Summation-by-parts identity $\langle u, \mathrm{div}\,\mathbf{p} \rangle_X =
     -\langle \nabla u, \mathbf{p} \rangle_Y$
     (`Papers.arxiv_1605_09113.inner_discreteDiv_eq_neg_inner_discreteGrad`)
     and Hilbert-adjoint identification $(\nabla)^* = -\mathrm{div}$
     (`Papers.arxiv_1605_09113.adjoint_discreteGrad`).
   - Sharp operator-norm upper bound $\|\nabla u\|_Y^2 \le 8 \|u\|_X^2$ and
     $\|\nabla\|_{X \to Y} \le 2\sqrt{2}$ (`Papers.arxiv_1605_09113.norm_sq_discreteGrad_le_eight`,
     `opNorm_discreteGrad_le`), exact attainment $\|\nabla\|_{X \to Y} = 2\sqrt{2}$
     on even grids $N = 2m \ge 2$ (`opNorm_discreteGrad_even_eq`), and a direct
     counterexample on $N = 2$ refuting the literal printed inequality $\|\nabla\| \le 1/8$ in
     Remark 2.1 (`remark21_literal_norm_bound_counterexample`), while confirming
     that $\tau \sigma < 1/8$ implies Chambolle–Pock's step-size condition
     $\tau \sigma \|\nabla\|^2 < 1$ (`Papers.arxiv_1605_09113.mul_opNorm_sq_discreteGrad_lt_one`).
4. **Periodic blurring operators and exact 2D FFT primal resolvent `(8)`**:
   - Continuous linear blurring operator `Papers.arxiv_1605_09113.bccbBlurCLM k` induced by a 2D
     periodic convolution kernel $k$ (`Matrix.bccb2D k`).
   - Closed-form 2D DFT primal resolvent `Papers.arxiv_1605_09113.fftPrimalStep` matching Equation
     `(8)` (line 331), proved equal to the exact solution of the implicit optimality system
     $(I + \lambda \tau K^\top K) u^{k+1} = u^k + \lambda \tau K^\top f +
     \tau\,\mathrm{div}\,\mathbf{p}$.

## Main declarations

* `Papers.arxiv_1605_09113.Grid2D`, `Papers.arxiv_1605_09113.ImageSpace`,
  `Papers.arxiv_1605_09113.GradFieldSpace`, `Papers.arxiv_1605_09113.dualUnitBall`
* `Papers.arxiv_1605_09113.periodicNext`, `Papers.arxiv_1605_09113.periodicPrev`,
  `Papers.arxiv_1605_09113.fwdDiffX`, `Papers.arxiv_1605_09113.fwdDiffY`,
  `Papers.arxiv_1605_09113.bwdDiffX`, `Papers.arxiv_1605_09113.bwdDiffY`,
  `Papers.arxiv_1605_09113.fwdDiffX_piecewise`, `Papers.arxiv_1605_09113.fwdDiffY_piecewise`,
  `Papers.arxiv_1605_09113.bwdDiffX_piecewise`, `Papers.arxiv_1605_09113.bwdDiffY_piecewise`
* `Papers.arxiv_1605_09113.discreteGrad`, `Papers.arxiv_1605_09113.discreteDiv`,
  `Papers.arxiv_1605_09113.inner_discreteDiv_eq_neg_inner_discreteGrad`,
  `Papers.arxiv_1605_09113.adjoint_discreteGrad`,
  `Papers.arxiv_1605_09113.norm_sq_discreteGrad_le_eight`,
  `Papers.arxiv_1605_09113.opNorm_sq_discreteGrad_le_eight`,
  `Papers.arxiv_1605_09113.opNorm_discreteGrad_le`,
  `Papers.arxiv_1605_09113.mul_opNorm_sq_discreteGrad_lt_one`,
  `Papers.arxiv_1605_09113.opNorm_discreteGrad_even_eq`,
  `Papers.arxiv_1605_09113.remark21_literal_norm_bound_counterexample`
* `Papers.arxiv_1605_09113.bccbBlurCLM`, `Papers.arxiv_1605_09113.adjoint_bccbBlurCLM`,
  `Papers.arxiv_1605_09113.fftSymbol`, `Papers.arxiv_1605_09113.fftPrimalDenom`,
  `Papers.arxiv_1605_09113.fftPrimalDenom_pos`, `Papers.arxiv_1605_09113.fftPrimalStep`,
  `Papers.arxiv_1605_09113.fftPrimalStep_solves_implicit_system`

## Source correspondence

* Discrete spaces $X$, $Y$, scalar products, and $D^\pm_{x,y}$ (`Image_restoration_by_Pang_.tex`,
  lines 265–300): `Papers.arxiv_1605_09113.ImageSpace`, `Papers.arxiv_1605_09113.GradFieldSpace`,
  `Papers.arxiv_1605_09113.fwdDiffX`, `Papers.arxiv_1605_09113.fwdDiffY`,
  `Papers.arxiv_1605_09113.bwdDiffX`, `Papers.arxiv_1605_09113.bwdDiffY`,
  `Papers.arxiv_1605_09113.discreteGrad`, `Papers.arxiv_1605_09113.discreteDiv`,
  `Papers.arxiv_1605_09113.inner_discreteDiv_eq_neg_inner_discreteGrad`,
  `Papers.arxiv_1605_09113.adjoint_discreteGrad`.
* Equation `(8)` (lines 316–333): `Papers.arxiv_1605_09113.bccbBlurCLM`,
  `Papers.arxiv_1605_09113.fftPrimalStep`,
  `Papers.arxiv_1605_09113.fftPrimalStep_solves_implicit_system`.
* Remark 2.1 (`Image_restoration_by_Pang_.tex`, lines 375–377):
  `Papers.arxiv_1605_09113.opNorm_sq_discreteGrad_le_eight`,
  `Papers.arxiv_1605_09113.mul_opNorm_sq_discreteGrad_lt_one`,
  `Papers.arxiv_1605_09113.opNorm_discreteGrad_even_eq`,
  `Papers.arxiv_1605_09113.remark21_literal_norm_bound_counterexample`.

## Formalization notes

* Remark 2.1 (line 376) writes `\|\nabla\|_Y ≤ 1/8` (typing $\nabla : Y \to Y$ and inverting the
  bound $8$ from $\tau\sigma < 1/8$). In fact $\nabla : X \to Y$ satisfies $\|\nabla\|^2 \le 8$
  (with equality $\|\nabla\| = 2\sqrt{2}$ for every even $N \ge 2$), so $1 / \|\nabla\|^2 \ge 1/8$,
  which is why $\tau\sigma < 1/8$ implies $\tau\sigma\|\nabla\|^2 < 1$. Disproved as written by
  `Papers.arxiv_1605_09113.remark21_literal_norm_bound_counterexample` and repaired by
  `Papers.arxiv_1605_09113.opNorm_sq_discreteGrad_le_eight` and
  `Papers.arxiv_1605_09113.mul_opNorm_sq_discreteGrad_lt_one`.
* Equation `(8)` (line 331) writes $\mathcal{F}(I) + \lambda\tau\mathcal{F}(K^\top K)$ in the
  Fourier-multiplier denominator, where $\mathcal{F}(M)$ denotes the eigenvalue symbol of a
  periodic (BCCB) matrix $M$ ($\sqrt{N^2}\,\mathcal{F}_{\mathrm{unitary}}(m_{\cdot,(0,0)})$, equal
  to the unnormalized 2D DFT of the first column, so the symbol of $I$ is identically $1$ and the
  symbol of $K^\top K$ is $|\widehat{k}(\xi)|^2$). Formalized explicitly via
  `Papers.arxiv_1605_09113.fftSymbol` and `Papers.arxiv_1605_09113.fftPrimalStep`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_1605_09113

/-! ### 1. Discrete Periodic Spaces $X = \mathbb{R}^{N \times N}$ and $Y \cong X \times X$ -/

/-- The discrete $N \times N$ pixel index grid `Fin N × Fin N`. -/
abbrev Grid2D (N : ℕ) : Type := Fin N × Fin N

/-- The discrete $N \times N$ image space $X = \mathbb{R}^{N \times N}$ equipped with the standard
Euclidean inner product $\langle v, w \rangle_X = \sum_{i,j} v_{i,j} w_{i,j}$ and norm
$\|v\|_X = \sqrt{\langle v, v \rangle_X}$. -/
abbrev ImageSpace (N : ℕ) : Type := EuclideanSpace ℝ (Grid2D N)

/-- The discrete dual vector-field space $Y = (\mathbb{R}^2)^{N \times N} \cong X \times X$
equipped with the $\ell_2$-sum of pixelwise 2D Euclidean inner products
$\langle \mathbf{p}, \mathbf{q} \rangle_Y = \sum_{i,j} (p^1_{i,j} q^1_{i,j} + p^2_{i,j} q^2_{i,j})$
and norm $\|\mathbf{p}\|_Y = \sqrt{\langle \mathbf{p}, \mathbf{p} \rangle_Y}$. -/
abbrev GradFieldSpace (N : ℕ) : Type :=
  PiLp 2 (fun _ : Grid2D N ↦ EuclideanSpace ℝ (Fin 2))

/-- Construct a discrete vector field $\mathbf{p} = (p^1, p^2) \in Y$ from two scalar fields
$p^1, p^2 \in X$. -/
noncomputable def mkGradField {N : ℕ} (p₁ p₂ : ImageSpace N) : GradFieldSpace N :=
  WithLp.toLp 2 fun q ↦ WithLp.toLp 2 ![p₁.ofLp q, p₂.ofLp q]

/-- Definitional formula for `Papers.arxiv_1605_09113.mkGradField`. -/
theorem mkGradField_def {N : ℕ} (p₁ p₂ : ImageSpace N) :
    mkGradField p₁ p₂ = WithLp.toLp 2 fun q ↦ WithLp.toLp 2 ![p₁.ofLp q, p₂.ofLp q] := by rfl

@[simp, grind =]
theorem mkGradField_coord0 {N : ℕ} (p₁ p₂ : ImageSpace N) (q : Grid2D N) :
    ((mkGradField p₁ p₂).ofLp q).ofLp 0 = p₁.ofLp q := by rfl

@[simp, grind =]
theorem mkGradField_coord1 {N : ℕ} (p₁ p₂ : ImageSpace N) (q : Grid2D N) :
    ((mkGradField p₁ p₂).ofLp q).ofLp 1 = p₂.ofLp q := by rfl

/-- First scalar component $p^1 \in X$ of $\mathbf{p} \in Y$. -/
noncomputable def gradComp1 {N : ℕ} (p : GradFieldSpace N) : ImageSpace N :=
  WithLp.toLp 2 fun q ↦ (p.ofLp q).ofLp 0

/-- Second scalar component $p^2 \in X$ of $\mathbf{p} \in Y$. -/
noncomputable def gradComp2 {N : ℕ} (p : GradFieldSpace N) : ImageSpace N :=
  WithLp.toLp 2 fun q ↦ (p.ofLp q).ofLp 1

/-- Definitional formula for `Papers.arxiv_1605_09113.gradComp1`. -/
theorem gradComp1_def {N : ℕ} (p : GradFieldSpace N) :
    gradComp1 p = WithLp.toLp 2 fun q ↦ (p.ofLp q).ofLp 0 := by rfl

/-- Definitional formula for `Papers.arxiv_1605_09113.gradComp2`. -/
theorem gradComp2_def {N : ℕ} (p : GradFieldSpace N) :
    gradComp2 p = WithLp.toLp 2 fun q ↦ (p.ofLp q).ofLp 1 := by rfl

@[simp, grind =]
theorem gradComp1_apply {N : ℕ} (p : GradFieldSpace N) (q : Grid2D N) :
    (gradComp1 p).ofLp q = (p.ofLp q).ofLp 0 := by rfl

@[simp, grind =]
theorem gradComp2_apply {N : ℕ} (p : GradFieldSpace N) (q : Grid2D N) :
    (gradComp2 p).ofLp q = (p.ofLp q).ofLp 1 := by rfl

/-- Inner product expansion on `ImageSpace N` matching $\langle v, w \rangle_X =
\sum_{i,j} v_{i,j} w_{i,j}$. -/
theorem inner_imageSpace_eq_sum {N : ℕ} (v w : ImageSpace N) :
    ⟪v, w⟫_ℝ = ∑ q : Grid2D N, v.ofLp q * w.ofLp q := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Squared norm expansion on `ImageSpace N`: $\|v\|_X^2 = \sum_{i,j} v_{i,j}^2$. -/
theorem norm_sq_imageSpace_eq_sum {N : ℕ} (v : ImageSpace N) :
    ‖v‖ ^ 2 = ∑ q : Grid2D N, (v.ofLp q) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Inner product expansion on `GradFieldSpace N` matching
$\langle \mathbf{p}, \mathbf{q} \rangle_Y =
\sum_{i,j} (p^1_{i,j} q^1_{i,j} + p^2_{i,j} q^2_{i,j})$. -/
theorem inner_gradFieldSpace_eq_sum {N : ℕ} (p r : GradFieldSpace N) :
    ⟪p, r⟫_ℝ =
      ∑ q : Grid2D N, (((p.ofLp q).ofLp 0) * ((r.ofLp q).ofLp 0) +
        ((p.ofLp q).ofLp 1) * ((r.ofLp q).ofLp 1)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Squared norm expansion on `GradFieldSpace N`:
$\|\mathbf{p}\|_Y^2 = \sum_{i,j} ((p^1_{i,j})^2 + (p^2_{i,j})^2) =
\sum_{i,j} \|\mathbf{p}_{i,j}\|_2^2$. -/
theorem norm_sq_gradFieldSpace_eq_sum {N : ℕ} (p : GradFieldSpace N) :
    ‖p‖ ^ 2 = ∑ q : Grid2D N, ‖p.ofLp q‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

/-- Pixelwise squared Euclidean norm
$\|\mathbf{p}_{i,j}\|_2^2 = (p^1_{i,j})^2 + (p^2_{i,j})^2$. -/
theorem norm_sq_pixelGrad {N : ℕ} (p : GradFieldSpace N) (q : Grid2D N) :
    ‖p.ofLp q‖ ^ 2 = ((p.ofLp q).ofLp 0) ^ 2 + ((p.ofLp q).ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The dual feasible set $\mathcal{K} = \{\mathbf{p} \in Y : \|\mathbf{p}\|_\infty \le 1\} =
\{\mathbf{p} \in Y : \forall q,\; \|\mathbf{p}_q\|_2 \le 1\}$ of pixelwise unit-ball gradient
fields. -/
def dualUnitBall (N : ℕ) : Set (GradFieldSpace N) :=
  {p : GradFieldSpace N | ∀ q : Grid2D N, ‖p.ofLp q‖ ≤ 1}

/-- Definitional formula for `Papers.arxiv_1605_09113.dualUnitBall`. -/
theorem dualUnitBall_def (N : ℕ) :
    dualUnitBall N = {p : GradFieldSpace N | ∀ q : Grid2D N, ‖p.ofLp q‖ ≤ 1} := by rfl

@[grind =]
theorem mem_dualUnitBall_iff {N : ℕ} {p : GradFieldSpace N} :
    p ∈ dualUnitBall N ↔ ∀ q : Grid2D N, ‖p.ofLp q‖ ≤ 1 := by rfl

/-! ### 2. Periodic Forward and Backward Difference Operators $D^\pm_x, D^\pm_y$, $\nabla$, and
  $\mathrm{div}$ -/

/-- Periodic successor index on `Fin N`: `(i + 1) mod N`, wrapping `N - 1` to `0`. -/
def periodicNext {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else ⟨0, i.pos⟩

/-- Definitional formula for `Papers.arxiv_1605_09113.periodicNext`. -/
theorem periodicNext_def {N : ℕ} (i : Fin N) :
    periodicNext i = if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else ⟨0, i.pos⟩ := by rfl

@[simp, grind =]
theorem periodicNext_val_of_lt {N : ℕ} {i : Fin N} (h : i.val + 1 < N) :
    (periodicNext i).val = i.val + 1 := by
  simp [periodicNext, h]

@[simp, grind =]
theorem periodicNext_val_of_not_lt {N : ℕ} {i : Fin N} (h : ¬ i.val + 1 < N) :
    (periodicNext i).val = 0 := by
  simp [periodicNext, h]

/-- Periodic predecessor index on `Fin N`: `(i - 1) mod N`, wrapping `0` to `N - 1`. -/
def periodicPrev {N : ℕ} (i : Fin N) : Fin N :=
  if 0 < i.val then ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩
  else ⟨N - 1, Nat.sub_lt i.pos zero_lt_one⟩

/-- Definitional formula for `Papers.arxiv_1605_09113.periodicPrev`. -/
theorem periodicPrev_def {N : ℕ} (i : Fin N) :
    periodicPrev i =
      if 0 < i.val then ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩
      else ⟨N - 1, Nat.sub_lt i.pos zero_lt_one⟩ := by rfl

@[simp, grind =]
theorem periodicPrev_val_of_pos {N : ℕ} {i : Fin N} (h : 0 < i.val) :
    (periodicPrev i).val = i.val - 1 := by
  simp [periodicPrev, h]

@[simp, grind =]
theorem periodicPrev_val_of_zero {N : ℕ} {i : Fin N} (h : ¬ 0 < i.val) :
    (periodicPrev i).val = N - 1 := by
  simp [periodicPrev, h]

/-- `periodicNext` and `periodicPrev` are mutual inverses on `Fin N`. -/
theorem periodicPrev_periodicNext {N : ℕ} (i : Fin N) :
    periodicPrev (periodicNext i) = i := by
  by_cases h : i.val + 1 < N
  · simp only [periodicNext, h, ↓reduceDIte, periodicPrev, Nat.add_pos_right _ zero_lt_one,
      ↓reduceIte]
    ext
    dsimp only
    omega
  · have hi : i.val = N - 1 := by have := i.isLt; omega
    simp only [periodicNext, h, ↓reduceDIte, periodicPrev, lt_irrefl, ↓reduceIte]
    ext
    dsimp only
    exact hi.symm

/-- `periodicNext` after `periodicPrev` is the identity on `Fin N`. -/
theorem periodicNext_periodicPrev {N : ℕ} (i : Fin N) :
    periodicNext (periodicPrev i) = i := by
  by_cases h : 0 < i.val
  · have hlt : i.val - 1 + 1 < N := by have := i.isLt; omega
    simp only [periodicPrev, h, ↓reduceIte, periodicNext, hlt, ↓reduceDIte]
    ext
    dsimp only
    omega
  · have hi0 : i.val = 0 := by omega
    have hnot : ¬ (N - 1 + 1 < N) := by have := i.pos; omega
    simp only [periodicPrev, h, ↓reduceIte, periodicNext, hnot, ↓reduceDIte]
    ext
    dsimp only
    exact hi0.symm

/-- Bijection `Equiv.Perm (Fin N)` induced by `periodicNext`. -/
def periodicNextEquiv (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := periodicNext
  invFun := periodicPrev
  left_inv := periodicPrev_periodicNext
  right_inv := periodicNext_periodicPrev

@[simp, grind =]
theorem periodicNextEquiv_apply {N : ℕ} (i : Fin N) :
    periodicNextEquiv N i = periodicNext i := by rfl

@[simp, grind =]
theorem periodicNextEquiv_symm_apply {N : ℕ} (i : Fin N) :
    (periodicNextEquiv N).symm i = periodicPrev i := by rfl

/-- Periodic forward difference $D^+_x$ in the first (`x`) coordinate:
$(D^+_x u)_{i,j} = u_{i+1, j} - u_{i,j}$ (wrapping $i = N - 1$ to $0$). -/
noncomputable def fwdDiffX (N : ℕ) : ImageSpace N →L[ℝ] ImageSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun q ↦ u.ofLp (periodicNext q.1, q.2) - u.ofLp q
      map_add' := fun u v ↦ by ext q; simp; ring
      map_smul' := fun c u ↦ by ext q; simp; ring }

/-- Periodic forward difference $D^+_y$ in the second (`y`) coordinate:
$(D^+_y u)_{i,j} = u_{i, j+1} - u_{i,j}$ (wrapping $j = N - 1$ to $0$). -/
noncomputable def fwdDiffY (N : ℕ) : ImageSpace N →L[ℝ] ImageSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun q ↦ u.ofLp (q.1, periodicNext q.2) - u.ofLp q
      map_add' := fun u v ↦ by ext q; simp; ring
      map_smul' := fun c u ↦ by ext q; simp; ring }

/-- Periodic backward difference $D^-_x$ in the first (`x`) coordinate:
$(D^-_x v)_{i,j} = v_{i,j} - v_{i-1, j}$ (wrapping $i = 0$ to $N - 1$). -/
noncomputable def bwdDiffX (N : ℕ) : ImageSpace N →L[ℝ] ImageSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun q ↦ v.ofLp q - v.ofLp (periodicPrev q.1, q.2)
      map_add' := fun u v ↦ by ext q; simp; ring
      map_smul' := fun c u ↦ by ext q; simp; ring }

/-- Periodic backward difference $D^-_y$ in the second (`y`) coordinate:
$(D^-_y v)_{i,j} = v_{i,j} - v_{i, j-1}$ (wrapping $j = 0$ to $N - 1$). -/
noncomputable def bwdDiffY (N : ℕ) : ImageSpace N →L[ℝ] ImageSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun q ↦ v.ofLp q - v.ofLp (q.1, periodicPrev q.2)
      map_add' := fun u v ↦ by ext q; simp; ring
      map_smul' := fun c u ↦ by ext q; simp; ring }

/-- Definitional formula for `Papers.arxiv_1605_09113.fwdDiffX`. -/
theorem fwdDiffX_def (N : ℕ) (u : ImageSpace N) :
    fwdDiffX N u = WithLp.toLp 2 fun q ↦ u.ofLp (periodicNext q.1, q.2) - u.ofLp q := by rfl

/-- Definitional formula for `Papers.arxiv_1605_09113.fwdDiffY`. -/
theorem fwdDiffY_def (N : ℕ) (u : ImageSpace N) :
    fwdDiffY N u = WithLp.toLp 2 fun q ↦ u.ofLp (q.1, periodicNext q.2) - u.ofLp q := by rfl

/-- Definitional formula for `Papers.arxiv_1605_09113.bwdDiffX`. -/
theorem bwdDiffX_def (N : ℕ) (v : ImageSpace N) :
    bwdDiffX N v = WithLp.toLp 2 fun q ↦ v.ofLp q - v.ofLp (periodicPrev q.1, q.2) := by rfl

/-- Definitional formula for `Papers.arxiv_1605_09113.bwdDiffY`. -/
theorem bwdDiffY_def (N : ℕ) (v : ImageSpace N) :
    bwdDiffY N v = WithLp.toLp 2 fun q ↦ v.ofLp q - v.ofLp (q.1, periodicPrev q.2) := by rfl

@[simp, grind =]
theorem fwdDiffX_apply {N : ℕ} (u : ImageSpace N) (q : Grid2D N) :
    (fwdDiffX N u).ofLp q = u.ofLp (periodicNext q.1, q.2) - u.ofLp q := by rfl

@[simp, grind =]
theorem fwdDiffY_apply {N : ℕ} (u : ImageSpace N) (q : Grid2D N) :
    (fwdDiffY N u).ofLp q = u.ofLp (q.1, periodicNext q.2) - u.ofLp q := by rfl

@[simp, grind =]
theorem bwdDiffX_apply {N : ℕ} (v : ImageSpace N) (q : Grid2D N) :
    (bwdDiffX N v).ofLp q = v.ofLp q - v.ofLp (periodicPrev q.1, q.2) := by rfl

@[simp, grind =]
theorem bwdDiffY_apply {N : ℕ} (v : ImageSpace N) (q : Grid2D N) :
    (bwdDiffY N v).ofLp q = v.ofLp q - v.ofLp (q.1, periodicPrev q.2) := by rfl

/-- Exact piecewise wrap-around formula for `fwdDiffX` on `Fin N`. -/
theorem fwdDiffX_piecewise {N : ℕ} (u : ImageSpace N) (i j : Fin N) :
    (fwdDiffX N u).ofLp (i, j) =
      if h : i.val + 1 < N then u.ofLp (⟨i.val + 1, h⟩, j) - u.ofLp (i, j)
      else u.ofLp (⟨0, i.pos⟩, j) - u.ofLp (i, j) := by
  rw [fwdDiffX_apply]
  by_cases h : i.val + 1 < N <;> simp [periodicNext, h]

/-- Exact piecewise wrap-around formula for `fwdDiffY` on `Fin N`. -/
theorem fwdDiffY_piecewise {N : ℕ} (u : ImageSpace N) (i j : Fin N) :
    (fwdDiffY N u).ofLp (i, j) =
      if h : j.val + 1 < N then u.ofLp (i, ⟨j.val + 1, h⟩) - u.ofLp (i, j)
      else u.ofLp (i, ⟨0, j.pos⟩) - u.ofLp (i, j) := by
  rw [fwdDiffY_apply]
  by_cases h : j.val + 1 < N <;> simp [periodicNext, h]

/-- Exact piecewise wrap-around formula for `bwdDiffX` on `Fin N`. -/
theorem bwdDiffX_piecewise {N : ℕ} (v : ImageSpace N) (i j : Fin N) :
    (bwdDiffX N v).ofLp (i, j) =
      if 0 < i.val then v.ofLp (i, j) - v.ofLp (⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩, j)
      else v.ofLp (i, j) - v.ofLp (⟨N - 1, Nat.sub_lt i.pos zero_lt_one⟩, j) := by
  rw [bwdDiffX_apply]
  by_cases h : 0 < i.val <;> simp [periodicPrev, h]

/-- Exact piecewise wrap-around formula for `bwdDiffY` on `Fin N`. -/
theorem bwdDiffY_piecewise {N : ℕ} (v : ImageSpace N) (i j : Fin N) :
    (bwdDiffY N v).ofLp (i, j) =
      if 0 < j.val then v.ofLp (i, j) - v.ofLp (i, ⟨j.val - 1, Nat.sub_lt_of_lt j.isLt⟩)
      else v.ofLp (i, j) - v.ofLp (i, ⟨N - 1, Nat.sub_lt j.pos zero_lt_one⟩) := by
  rw [bwdDiffY_apply]
  by_cases h : 0 < j.val <;> simp [periodicPrev, h]

/-- Discrete periodic gradient $\nabla : X \toL[\mathbb{R}] Y$ sending $u$ to
$(D^+_x u, D^+_y u)$. -/
noncomputable def discreteGrad (N : ℕ) : ImageSpace N →L[ℝ] GradFieldSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ mkGradField (fwdDiffX N u) (fwdDiffY N u)
      map_add' := fun u v ↦ by
        ext q k
        fin_cases k <;> simp [mkGradField]
      map_smul' := fun c u ↦ by
        ext q k
        fin_cases k <;> simp [mkGradField] }

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteGrad`. -/
theorem discreteGrad_def (N : ℕ) (u : ImageSpace N) :
    discreteGrad N u = mkGradField (fwdDiffX N u) (fwdDiffY N u) := by rfl

@[simp, grind =]
theorem discreteGrad_coord0 {N : ℕ} (u : ImageSpace N) (q : Grid2D N) :
    ((discreteGrad N u).ofLp q).ofLp 0 = (fwdDiffX N u).ofLp q := by rfl

@[simp, grind =]
theorem discreteGrad_coord1 {N : ℕ} (u : ImageSpace N) (q : Grid2D N) :
    ((discreteGrad N u).ofLp q).ofLp 1 = (fwdDiffY N u).ofLp q := by rfl

/-- Pixelwise squared gradient norm $|\nabla u|_{i,j}^2 = (D^+_x u)_{i,j}^2 + (D^+_y u)_{i,j}^2$. -/
theorem norm_sq_discreteGrad_pixel {N : ℕ} (u : ImageSpace N) (q : Grid2D N) :
    ‖(discreteGrad N u).ofLp q‖ ^ 2 =
      ((fwdDiffX N u).ofLp q) ^ 2 + ((fwdDiffY N u).ofLp q) ^ 2 := by
  rw [norm_sq_pixelGrad, discreteGrad_coord0, discreteGrad_coord1]

/-- Discrete periodic divergence $\mathrm{div} : Y \toL[\mathbb{R}] X$ sending $\mathbf{p} =
(p^1, p^2)$ to $D^-_x p^1 + D^-_y p^2$. -/
noncomputable def discreteDiv (N : ℕ) : GradFieldSpace N →L[ℝ] ImageSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ bwdDiffX N (gradComp1 p) + bwdDiffY N (gradComp2 p)
      map_add' := fun p r ↦ by
        ext q
        simp [gradComp1, gradComp2]
        ring
      map_smul' := fun c p ↦ by
        ext q
        simp [gradComp1, gradComp2]
        ring }

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteDiv`. -/
theorem discreteDiv_def (N : ℕ) (p : GradFieldSpace N) :
    discreteDiv N p = bwdDiffX N (gradComp1 p) + bwdDiffY N (gradComp2 p) := by rfl

@[simp, grind =]
theorem discreteDiv_apply {N : ℕ} (p : GradFieldSpace N) (q : Grid2D N) :
    (discreteDiv N p).ofLp q =
      ((p.ofLp q).ofLp 0 - (p.ofLp (periodicPrev q.1, q.2)).ofLp 0) +
        ((p.ofLp q).ofLp 1 - (p.ofLp (q.1, periodicPrev q.2)).ofLp 1) := by rfl

/-! ### 3. Discrete Integration by Parts and Hilbert Adjointness -/

private lemma sum_fwdDiffX_mul_eq_neg {N : ℕ} (u v : ImageSpace N) :
    ∑ q : Grid2D N, u.ofLp q * (bwdDiffX N v).ofLp q =
      -∑ q : Grid2D N, (fwdDiffX N u).ofLp q * v.ofLp q := by
  let eX : Equiv.Perm (Grid2D N) := Equiv.prodCongr (periodicNextEquiv N) (Equiv.refl _)
  have hshift : ∑ q : Grid2D N, u.ofLp q * v.ofLp (periodicPrev q.1, q.2) =
      ∑ r : Grid2D N, u.ofLp (periodicNext r.1, r.2) * v.ofLp r := by
    refine (Equiv.sum_comp eX (fun q ↦ u.ofLp q * v.ofLp (periodicPrev q.1, q.2))).symm.trans ?_
    refine Finset.sum_congr rfl fun ⟨r₁, r₂⟩ _ ↦ ?_
    simp [eX, periodicNextEquiv, periodicPrev_periodicNext]
  calc ∑ q : Grid2D N, u.ofLp q * (bwdDiffX N v).ofLp q
      = (∑ q : Grid2D N, u.ofLp q * v.ofLp q) -
          (∑ q : Grid2D N, u.ofLp q * v.ofLp (periodicPrev q.1, q.2)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [bwdDiffX_apply, mul_sub]
    _ = (∑ q : Grid2D N, u.ofLp q * v.ofLp q) -
          (∑ q : Grid2D N, u.ofLp (periodicNext q.1, q.2) * v.ofLp q) := by rw [hshift]
    _ = -∑ q : Grid2D N, (fwdDiffX N u).ofLp q * v.ofLp q := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [fwdDiffX_apply]; ring

private lemma sum_fwdDiffY_mul_eq_neg {N : ℕ} (u v : ImageSpace N) :
    ∑ q : Grid2D N, u.ofLp q * (bwdDiffY N v).ofLp q =
      -∑ q : Grid2D N, (fwdDiffY N u).ofLp q * v.ofLp q := by
  let eY : Equiv.Perm (Grid2D N) := Equiv.prodCongr (Equiv.refl _) (periodicNextEquiv N)
  have hshift : ∑ q : Grid2D N, u.ofLp q * v.ofLp (q.1, periodicPrev q.2) =
      ∑ r : Grid2D N, u.ofLp (r.1, periodicNext r.2) * v.ofLp r := by
    refine (Equiv.sum_comp eY (fun q ↦ u.ofLp q * v.ofLp (q.1, periodicPrev q.2))).symm.trans ?_
    refine Finset.sum_congr rfl fun ⟨r₁, r₂⟩ _ ↦ ?_
    simp [eY, periodicNextEquiv, periodicPrev_periodicNext]
  calc ∑ q : Grid2D N, u.ofLp q * (bwdDiffY N v).ofLp q
      = (∑ q : Grid2D N, u.ofLp q * v.ofLp q) -
          (∑ q : Grid2D N, u.ofLp q * v.ofLp (q.1, periodicPrev q.2)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [bwdDiffY_apply, mul_sub]
    _ = (∑ q : Grid2D N, u.ofLp q * v.ofLp q) -
          (∑ q : Grid2D N, u.ofLp (q.1, periodicNext q.2) * v.ofLp q) := by rw [hshift]
    _ = -∑ q : Grid2D N, (fwdDiffY N u).ofLp q * v.ofLp q := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [fwdDiffY_apply]; ring

/-- **Discrete Gauss–Green / summation-by-parts identity**: for every $u \in X$ and
$\mathbf{p} \in Y$,
$$\langle u, \mathrm{div}\,\mathbf{p} \rangle_X = -\langle \nabla u, \mathbf{p} \rangle_Y.$$ -/
theorem inner_discreteDiv_eq_neg_inner_discreteGrad {N : ℕ} (u : ImageSpace N)
    (p : GradFieldSpace N) :
    ⟪u, discreteDiv N p⟫_ℝ = -⟪discreteGrad N u, p⟫_ℝ := by
  rw [inner_imageSpace_eq_sum, inner_gradFieldSpace_eq_sum]
  have hsplit : ∑ q : Grid2D N, u.ofLp q * (discreteDiv N p).ofLp q =
      (∑ q : Grid2D N, u.ofLp q * (bwdDiffX N (gradComp1 p)).ofLp q) +
        (∑ q : Grid2D N, u.ofLp q * (bwdDiffY N (gradComp2 p)).ofLp q) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [discreteDiv_def, PiLp.add_apply, mul_add]
  rw [hsplit, sum_fwdDiffX_mul_eq_neg, sum_fwdDiffY_mul_eq_neg, ← neg_add,
    ← Finset.sum_add_distrib]
  congr 1

/-- **Hilbert adjoint of `discreteGrad`**: $(\nabla)^* = -\mathrm{div}$ on `ImageSpace N`. -/
@[simp]
theorem adjoint_discreteGrad (N : ℕ) :
    (discreteGrad N).adjoint = -discreteDiv N := by
  apply ContinuousLinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right,
    inner_discreteDiv_eq_neg_inner_discreteGrad, neg_neg]

/-! ### 4. Sharp Operator Norm of $\nabla$ and Remark 2.1 Analysis -/

/-- Energy bound for `fwdDiffX`: $\|D^+_x u\|_X^2 \le 4 \|u\|_X^2$. -/
theorem norm_sq_fwdDiffX_le_four {N : ℕ} (u : ImageSpace N) :
    ‖fwdDiffX N u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
  rw [norm_sq_imageSpace_eq_sum, norm_sq_imageSpace_eq_sum]
  let eX : Equiv.Perm (Grid2D N) := Equiv.prodCongr (periodicNextEquiv N) (Equiv.refl _)
  have hpt : ∀ q : Grid2D N,
      ((fwdDiffX N u).ofLp q) ^ 2 ≤ 2 * (u.ofLp (eX q)) ^ 2 + 2 * (u.ofLp q) ^ 2 := fun q ↦ by
    rw [fwdDiffX_apply]
    change (u.ofLp (eX q) - u.ofLp q) ^ 2 ≤ 2 * (u.ofLp (eX q)) ^ 2 + 2 * (u.ofLp q) ^ 2
    nlinarith [sq_nonneg (u.ofLp (eX q) + u.ofLp q)]
  calc ∑ q : Grid2D N, ((fwdDiffX N u).ofLp q) ^ 2
      ≤ ∑ q : Grid2D N, (2 * (u.ofLp (eX q)) ^ 2 + 2 * (u.ofLp q) ^ 2) :=
        Finset.sum_le_sum fun q _ ↦ hpt q
    _ = 2 * (∑ q : Grid2D N, (u.ofLp (eX q)) ^ 2) + 2 * (∑ q : Grid2D N, (u.ofLp q) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ q : Grid2D N, (u.ofLp q) ^ 2 := by
        rw [Equiv.sum_comp eX (fun q ↦ (u.ofLp q) ^ 2)]
        ring

/-- Energy bound for `fwdDiffY`: $\|D^+_y u\|_X^2 \le 4 \|u\|_X^2$. -/
theorem norm_sq_fwdDiffY_le_four {N : ℕ} (u : ImageSpace N) :
    ‖fwdDiffY N u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
  rw [norm_sq_imageSpace_eq_sum, norm_sq_imageSpace_eq_sum]
  let eY : Equiv.Perm (Grid2D N) := Equiv.prodCongr (Equiv.refl _) (periodicNextEquiv N)
  have hpt : ∀ q : Grid2D N,
      ((fwdDiffY N u).ofLp q) ^ 2 ≤ 2 * (u.ofLp (eY q)) ^ 2 + 2 * (u.ofLp q) ^ 2 := fun q ↦ by
    rw [fwdDiffY_apply]
    change (u.ofLp (eY q) - u.ofLp q) ^ 2 ≤ 2 * (u.ofLp (eY q)) ^ 2 + 2 * (u.ofLp q) ^ 2
    nlinarith [sq_nonneg (u.ofLp (eY q) + u.ofLp q)]
  calc ∑ q : Grid2D N, ((fwdDiffY N u).ofLp q) ^ 2
      ≤ ∑ q : Grid2D N, (2 * (u.ofLp (eY q)) ^ 2 + 2 * (u.ofLp q) ^ 2) :=
        Finset.sum_le_sum fun q _ ↦ hpt q
    _ = 2 * (∑ q : Grid2D N, (u.ofLp (eY q)) ^ 2) + 2 * (∑ q : Grid2D N, (u.ofLp q) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ q : Grid2D N, (u.ofLp q) ^ 2 := by
        rw [Equiv.sum_comp eY (fun q ↦ (u.ofLp q) ^ 2)]
        ring

/-- **Pointwise squared norm bound**: $\|\nabla u\|_Y^2 = \|D^+_x u\|_X^2 + \|D^+_y u\|_X^2
\le 8 \|u\|_X^2$ for every $u \in X$. -/
theorem norm_sq_discreteGrad_le_eight {N : ℕ} (u : ImageSpace N) :
    ‖discreteGrad N u‖ ^ 2 ≤ 8 * ‖u‖ ^ 2 := by
  have heq : ‖discreteGrad N u‖ ^ 2 = ‖fwdDiffX N u‖ ^ 2 + ‖fwdDiffY N u‖ ^ 2 := by
    rw [norm_sq_gradFieldSpace_eq_sum, norm_sq_imageSpace_eq_sum, norm_sq_imageSpace_eq_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ norm_sq_discreteGrad_pixel u q
  linarith [norm_sq_fwdDiffX_le_four u, norm_sq_fwdDiffY_le_four u]

/-- **Operator-norm bound for $\nabla$**: $\|\nabla\|_{X \to Y} \le \sqrt{8} = 2\sqrt{2}$. -/
theorem opNorm_discreteGrad_le (N : ℕ) :
    ‖discreteGrad N‖ ≤ Real.sqrt 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 8) fun u ↦ ?_
  have hsq := norm_sq_discreteGrad_le_eight u
  calc ‖discreteGrad N u‖ = Real.sqrt (‖discreteGrad N u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (8 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 8 * ‖u‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- **Squared operator-norm bound**: $\|\nabla\|_{X \to Y}^2 \le 8$ for every grid size $N$. -/
theorem opNorm_sq_discreteGrad_le_eight (N : ℕ) :
    ‖discreteGrad N‖ ^ 2 ≤ 8 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (opNorm_discreteGrad_le N) 2
  rwa [Real.sq_sqrt (by norm_num)] at h

/-- **Step-size sufficiency**: whenever $\tau > 0$, $\sigma > 0$, and $\tau \sigma < 1 / 8$, the
Chambolle–Pock step-size condition $\tau \sigma \|\nabla\|^2 < 1$ holds for every grid size
$N \in \mathbb{N}$. -/
theorem mul_opNorm_sq_discreteGrad_lt_one (N : ℕ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ < 1 / 8) :
    τ * σ * ‖discreteGrad N‖ ^ 2 < 1 := by
  have hts_pos : 0 < τ * σ := mul_pos hτ hσ
  have hbd : τ * σ * ‖discreteGrad N‖ ^ 2 ≤ τ * σ * 8 :=
    mul_le_mul_of_nonneg_left (opNorm_sq_discreteGrad_le_eight N) hts_pos.le
  linarith

/-- Checkerboard alternating mode $(-1)^{i+j}$ on `ImageSpace N`. -/
noncomputable def checkerboardImage (N : ℕ) : ImageSpace N :=
  WithLp.toLp 2 fun q ↦ (-1 : ℝ) ^ (q.1.val + q.2.val)

/-- Definitional formula for `Papers.arxiv_1605_09113.checkerboardImage`. -/
theorem checkerboardImage_def (N : ℕ) :
    checkerboardImage N = WithLp.toLp 2 fun q ↦ (-1 : ℝ) ^ (q.1.val + q.2.val) := by rfl

@[simp, grind =]
theorem checkerboardImage_apply {N : ℕ} (q : Grid2D N) :
    (checkerboardImage N).ofLp q = (-1 : ℝ) ^ (q.1.val + q.2.val) := by rfl

/-- On any nontrivial even grid $N = 2 m$ ($m \ge 1$), the checkerboard image attains
$\|\nabla u\|_Y^2 = 8 \|u\|_X^2 > 0$, proving that $\|\nabla\|_{X \to Y} = \sqrt{8} = 2\sqrt{2}$ is
exact. -/
theorem opNorm_discreteGrad_even_eq {m : ℕ} (hm : 0 < m) :
    ‖discreteGrad (2 * m)‖ = Real.sqrt 8 := by
  set N := 2 * m
  have hN_pos : 0 < N := by omega
  let u := checkerboardImage N
  have hu_sq : ∀ q : Grid2D N, (u.ofLp q) ^ 2 = 1 := fun q ↦ by
    change ((-1 : ℝ) ^ (q.1.val + q.2.val)) ^ 2 = 1
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  have hu_norm_sq : ‖u‖ ^ 2 = (N * N : ℝ) := by
    rw [norm_sq_imageSpace_eq_sum]
    simp_rw [hu_sq]
    simp [Fintype.card_prod, Fintype.card_fin]
  have hu_pos : 0 < ‖u‖ := by
    have hpos : (0 : ℝ) < (N : ℝ) * (N : ℝ) := by exact_mod_cast Nat.mul_pos hN_pos hN_pos
    nlinarith [norm_nonneg u]
  have hnext_neg : ∀ i : Fin N, (-1 : ℝ) ^ (periodicNext i).val = -((-1 : ℝ) ^ i.val) := fun i ↦ by
    by_cases h : i.val + 1 < N
    · simp only [periodicNext, h, ↓reduceDIte, pow_succ]
      ring
    · have hi : i.val = 2 * m - 1 := by have := i.isLt; omega
      have hodd : Odd i.val := ⟨m - 1, by omega⟩
      simp only [periodicNext, h, ↓reduceDIte, pow_zero, hodd.neg_one_pow]
      ring
  have hgrad_norm_sq : ‖discreteGrad N u‖ ^ 2 = 8 * ‖u‖ ^ 2 := by
    rw [norm_sq_gradFieldSpace_eq_sum, hu_norm_sq]
    have hpt : ∀ q : Grid2D N, ‖(discreteGrad N u).ofLp q‖ ^ 2 = 8 := fun ⟨i, j⟩ ↦ by
      rw [norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply]
      change ((-1 : ℝ) ^ ((periodicNext i).val + j.val) - (-1 : ℝ) ^ (i.val + j.val)) ^ 2 +
        ((-1 : ℝ) ^ (i.val + (periodicNext j).val) - (-1 : ℝ) ^ (i.val + j.val)) ^ 2 = 8
      rw [pow_add, pow_add, pow_add, hnext_neg i, hnext_neg j]
      have hij : ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val) ^ 2 = 1 := by
        rw [← pow_add]
        exact hu_sq (i, j)
      nlinarith
    simp_rw [hpt]
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  apply le_antisymm (opNorm_discreteGrad_le N)
  have hle := (discreteGrad N).le_opNorm u
  have hgrad_eq : ‖discreteGrad N u‖ = Real.sqrt 8 * ‖u‖ := by
    calc ‖discreteGrad N u‖ = Real.sqrt (‖discreteGrad N u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (8 * ‖u‖ ^ 2) := by rw [hgrad_norm_sq]
      _ = Real.sqrt 8 * ‖u‖ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  rw [hgrad_eq] at hle
  exact le_of_mul_le_mul_right hle hu_pos

/-- **Counterexample to the literal inequality $\|\nabla\| \le 1/8$**: on the non-degenerate
$2 \times 2$ periodic image grid ($N = 2$), $\|\nabla\|_{X \to Y} = \sqrt{8} > 1/8$, so
$\|\nabla\| \le 1/8$ does not hold. -/
theorem remark21_literal_norm_bound_counterexample :
    ¬ (‖discreteGrad 2‖ ≤ 1 / 8) := by
  have heq : ‖discreteGrad 2‖ = Real.sqrt 8 := opNorm_discreteGrad_even_eq (m := 1) zero_lt_one
  rw [heq]
  intro hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 8) hle 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### 5. Periodic Blurring Operators and Exact 2D FFT Primal Subproblem `(8)` -/

/-- Continuous linear blurring operator $K : X \toL[\mathbb{R}] X$ induced by 2D periodic
circular convolution with a real point-spread kernel $k : \mathrm{Grid2D}\,N \to \mathbb{R}$
(`Matrix.bccb2D k`). -/
noncomputable def bccbBlurCLM {N : ℕ} (k : Grid2D N → ℝ) : ImageSpace N →L[ℝ] ImageSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (Matrix.bccb2D k *ᵥ u.ofLp)
      map_add' := fun u v ↦ by
        ext q
        exact congrFun (Matrix.mulVec_add (Matrix.bccb2D k) u.ofLp v.ofLp) q
      map_smul' := fun c u ↦ by
        ext q
        exact congrFun (Matrix.mulVec_smul (Matrix.bccb2D k) c u.ofLp) q }

/-- Definitional formula for `Papers.arxiv_1605_09113.bccbBlurCLM`. -/
theorem bccbBlurCLM_def {N : ℕ} (k : Grid2D N → ℝ) (u : ImageSpace N) :
    bccbBlurCLM k u = WithLp.toLp 2 (Matrix.bccb2D k *ᵥ u.ofLp) := by rfl

@[simp, grind =]
theorem bccbBlurCLM_apply {N : ℕ} (k : Grid2D N → ℝ) (u : ImageSpace N) (q : Grid2D N) :
    (bccbBlurCLM k u).ofLp q = (Matrix.bccb2D k *ᵥ u.ofLp) q := by rfl

/-- Hilbert adjoint of `bccbBlurCLM k`: $(K_k)^* = K_{\mathrm{reflect2D}\,k}$ (convolution with the
reflected kernel $k(-i, -j)$, corresponding to the matrix transpose $K^\top$). -/
theorem adjoint_bccbBlurCLM {N : ℕ} [NeZero N] (k : Grid2D N → ℝ) :
    (bccbBlurCLM k).adjoint = bccbBlurCLM (Matrix.reflect2D k) := by
  have htr : (Matrix.bccb2D k)ᵀ = Matrix.bccb2D (Matrix.reflect2D k) := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.transpose_apply, Matrix.bccb2D_apply, Matrix.reflect2D_apply]
    congr 1
    ext <;> simp [neg_sub]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_imageSpace_eq_sum, inner_imageSpace_eq_sum]
  change dotProduct (Matrix.bccb2D k *ᵥ v.ofLp) u.ofLp =
    dotProduct v.ofLp (Matrix.bccb2D (Matrix.reflect2D k) *ᵥ u.ofLp)
  rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- 2D unitary DFT of a real discrete image $v \in X$:
$\widehat{v} = F_{N, N} v \in \mathbb{C}^{N \times N}$. -/
noncomputable def imageDFT {N : ℕ} (v : ImageSpace N) : Grid2D N → ℂ :=
  Matrix.unitaryDFT2D N N *ᵥ (fun q ↦ (v.ofLp q : ℂ))

/-- Definitional formula for `Papers.arxiv_1605_09113.imageDFT`. -/
theorem imageDFT_def {N : ℕ} (v : ImageSpace N) :
    imageDFT v = Matrix.unitaryDFT2D N N *ᵥ (fun q ↦ (v.ofLp q : ℂ)) := by rfl

@[simp, grind =]
theorem imageDFT_apply {N : ℕ} (v : ImageSpace N) (ξ : Grid2D N) :
    imageDFT v ξ = (Matrix.unitaryDFT2D N N *ᵥ (fun q ↦ (v.ofLp q : ℂ))) ξ := by rfl

/-- Inverse 2D unitary DFT back to a real discrete image (taking the real part
$\mathrm{Re}(F_{N, N}^{\mathrm{H}} \widehat{w})$). -/
noncomputable def imageIDFT {N : ℕ} (w : Grid2D N → ℂ) : ImageSpace N :=
  WithLp.toLp 2 fun q ↦ (((Matrix.unitaryDFT2D N N)ᴴ *ᵥ w) q).re

/-- Definitional formula for `Papers.arxiv_1605_09113.imageIDFT`. -/
theorem imageIDFT_def {N : ℕ} (w : Grid2D N → ℂ) :
    imageIDFT w = WithLp.toLp 2 fun q ↦ (((Matrix.unitaryDFT2D N N)ᴴ *ᵥ w) q).re := by rfl

@[simp, grind =]
theorem imageIDFT_apply {N : ℕ} (w : Grid2D N → ℂ) (q : Grid2D N) :
    (imageIDFT w).ofLp q = (((Matrix.unitaryDFT2D N N)ᴴ *ᵥ w) q).re := by rfl

/-- Exact inversion `imageIDFT (imageDFT v) = v` for every real image $v \in X$. -/
@[simp]
theorem imageIDFT_imageDFT {N : ℕ} [NeZero N] (v : ImageSpace N) :
    imageIDFT (imageDFT v) = v := by
  ext q
  simp only [imageIDFT, imageDFT, Matrix.unitaryDFT2D_conjTranspose_mulVec_self, Complex.ofReal_re]

/-- Eigenvalue symbol $\widehat{k}(\xi) = N\,(F_{N,N} k)_\xi \in \mathbb{C}$ of the periodic
convolution operator `bccbBlurCLM k`. -/
noncomputable def fftSymbol {N : ℕ} (k : Grid2D N → ℝ) (ξ : Grid2D N) : ℂ :=
  Real.sqrt ((N * N : ℕ) : ℝ) •
    (Matrix.unitaryDFT2D N N *ᵥ (fun q ↦ (k q : ℂ))) ξ

/-- Definitional formula for `Papers.arxiv_1605_09113.fftSymbol`. -/
theorem fftSymbol_def {N : ℕ} (k : Grid2D N → ℝ) (ξ : Grid2D N) :
    fftSymbol k ξ = Real.sqrt ((N * N : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D N N *ᵥ (fun q ↦ (k q : ℂ))) ξ := by rfl

/-- Fourier multiplier identity for `bccbBlurCLM k`:
$\mathcal{F}(K_k u)(\xi) = \widehat{k}(\xi)\,\mathcal{F}(u)(\xi)$. -/
theorem imageDFT_bccbBlurCLM {N : ℕ} [NeZero N] (k : Grid2D N → ℝ) (u : ImageSpace N)
    (ξ : Grid2D N) :
    imageDFT (bccbBlurCLM k u) ξ = fftSymbol k ξ * imageDFT u ξ := by
  have hcast : (fun q ↦ ((Matrix.bccb2D k *ᵥ u.ofLp) q : ℂ)) =
      Matrix.bccb2D (fun q ↦ (k q : ℂ)) *ᵥ (fun q ↦ (u.ofLp q : ℂ)) := by
    ext q
    simp [Matrix.mulVec, dotProduct]
  have hv := congrFun (congrArg (fun M ↦ M *ᵥ (fun q ↦ (u.ofLp q : ℂ)))
    (Matrix.unitaryDFT2D_mul_bccb2D (nr := N) (nc := N) (fun q ↦ (k q : ℂ)))) ξ
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hv
  simpa only [imageDFT, bccbBlurCLM_def, hcast, fftSymbol_def] using hv

/-- Fourier symbol of the transpose operator $K_k^\top = K_{\mathrm{reflect2D}\,k}$:
$\widehat{k^\top}(\xi) = \overline{\widehat{k}(\xi)}$. -/
theorem fftSymbol_reflect2D {N : ℕ} [NeZero N] (k : Grid2D N → ℝ) (ξ : Grid2D N) :
    fftSymbol (Matrix.reflect2D k) ξ = star (fftSymbol k ξ) := by
  rw [fftSymbol_def, fftSymbol_def, Complex.real_smul, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  congr 1
  have hrefl : (fun q : Grid2D N ↦ ((Matrix.reflect2D k q : ℝ) : ℂ)) =
      Matrix.reflect2D (fun q : Grid2D N ↦ (k q : ℂ)) := by
    ext q
    simp [Matrix.reflect2D_apply]
  rw [hrefl, Matrix.unitaryDFT2D_mulVec_reflect2D, Matrix.star_unitaryDFT2D_mulVec_real]

/-- Fourier multiplier identity for $K_k^\top K_k$:
$\mathcal{F}(K_k^\top K_k u)(\xi) = \|\widehat{k}(\xi)\|^2\,\mathcal{F}(u)(\xi)$. -/
theorem imageDFT_adjoint_comp_bccbBlurCLM {N : ℕ} [NeZero N] (k : Grid2D N → ℝ)
    (u : ImageSpace N) (ξ : Grid2D N) :
    imageDFT ((bccbBlurCLM k).adjoint (bccbBlurCLM k u)) ξ =
      ((‖fftSymbol k ξ‖ ^ 2 : ℝ) : ℂ) * imageDFT u ξ := by
  rw [adjoint_bccbBlurCLM, imageDFT_bccbBlurCLM, imageDFT_bccbBlurCLM, fftSymbol_reflect2D,
    ← mul_assoc]
  congr 1
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- Real Fourier denominator $1 + \lambda \tau |\widehat{k}(\xi)|^2$ of the implicit primal
update. -/
noncomputable def fftPrimalDenom {N : ℕ} (lam τ : ℝ) (k : Grid2D N → ℝ) (ξ : Grid2D N) : ℝ :=
  1 + lam * τ * ‖fftSymbol k ξ‖ ^ 2

/-- Definitional formula for `Papers.arxiv_1605_09113.fftPrimalDenom`. -/
theorem fftPrimalDenom_def {N : ℕ} (lam τ : ℝ) (k : Grid2D N → ℝ) (ξ : Grid2D N) :
    fftPrimalDenom lam τ k ξ = 1 + lam * τ * ‖fftSymbol k ξ‖ ^ 2 := by rfl

/-- For $\lambda \ge 0$ and $\tau \ge 0$, the Fourier denominator
$1 + \lambda \tau |\widehat{k}(\xi)|^2 \ge 1 > 0$ never vanishes at any frequency $\xi$. -/
theorem fftPrimalDenom_pos {N : ℕ} {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ)
    (k : Grid2D N → ℝ) (ξ : Grid2D N) :
    0 < fftPrimalDenom lam τ k ξ := by
  rw [fftPrimalDenom_def]
  have hnn : 0 ≤ lam * τ * ‖fftSymbol k ξ‖ ^ 2 :=
    mul_nonneg (mul_nonneg hlam hτ) (sq_nonneg _)
  linarith

/-- **Closed-form 2D FFT primal update**:
$$u^{k+1}_{\mathbf{p}} = \mathcal{F}^{-1}\!\left(
  \frac{\mathcal{F}(u^k) + \lambda\tau\,\mathcal{F}(K^\top f) +
        \tau\,\mathcal{F}(\mathrm{div}\,\mathbf{p})}
       {1 + \lambda\tau\,|\widehat{k}|^2}\right).$$ -/
noncomputable def fftPrimalStep {N : ℕ} (lam τ : ℝ) (k : Grid2D N → ℝ) (f u : ImageSpace N)
    (p : GradFieldSpace N) : ImageSpace N :=
  let rhs := u + (lam * τ) • (bccbBlurCLM k).adjoint f + τ • discreteDiv N p
  imageIDFT fun ξ ↦ imageDFT rhs ξ / (fftPrimalDenom lam τ k ξ : ℂ)

/-- Definitional formula for `Papers.arxiv_1605_09113.fftPrimalStep`. -/
theorem fftPrimalStep_def {N : ℕ} (lam τ : ℝ) (k : Grid2D N → ℝ) (f u : ImageSpace N)
    (p : GradFieldSpace N) :
    fftPrimalStep lam τ k f u p =
      imageIDFT fun ξ ↦
        imageDFT (u + (lam * τ) • (bccbBlurCLM k).adjoint f + τ • discreteDiv N p) ξ /
          (fftPrimalDenom lam τ k ξ : ℂ) := by rfl

private lemma imageDFT_add {N : ℕ} (u v : ImageSpace N) :
    imageDFT (u + v) = imageDFT u + imageDFT v := by
  ext ξ
  simp only [imageDFT, Pi.add_apply]
  have hcast : (fun q ↦ ((u + v).ofLp q : ℂ)) =
      (fun q ↦ (u.ofLp q : ℂ)) + (fun q ↦ (v.ofLp q : ℂ)) := by
    ext q; simp
  rw [hcast, Matrix.mulVec_add, Pi.add_apply]

private lemma imageDFT_smul {N : ℕ} (c : ℝ) (u : ImageSpace N) :
    imageDFT (c • u) = fun ξ ↦ (c : ℂ) * imageDFT u ξ := by
  ext ξ
  simp only [imageDFT]
  have hcast : (fun q ↦ ((c • u).ofLp q : ℂ)) =
      (c : ℂ) • (fun q ↦ (u.ofLp q : ℂ)) := by
    ext q; simp
  rw [hcast, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Frequency-space decomposition of the implicit primal numerator:
$\mathcal{F}(u + \lambda\tau K^\top f + \tau\,\mathrm{div}\,\mathbf{p}) =
\mathcal{F}(u) + \lambda\tau\,\mathcal{F}(K^\top f) +
\tau\,\mathcal{F}(\mathrm{div}\,\mathbf{p})$. -/
theorem imageDFT_primalRHS {N : ℕ} (lam τ : ℝ) (k : Grid2D N → ℝ) (f u : ImageSpace N)
    (p : GradFieldSpace N) (ξ : Grid2D N) :
    imageDFT (u + (lam * τ) • (bccbBlurCLM k).adjoint f + τ • discreteDiv N p) ξ =
      imageDFT u ξ + (lam * τ : ℂ) * imageDFT ((bccbBlurCLM k).adjoint f) ξ +
        (τ : ℂ) * imageDFT (discreteDiv N p) ξ := by
  rw [imageDFT_add, imageDFT_add, Pi.add_apply, Pi.add_apply, imageDFT_smul, imageDFT_smul,
    Complex.ofReal_mul]

private lemma conj_fftPrimalDenom {N : ℕ} [NeZero N] (lam τ : ℝ) (k : Grid2D N → ℝ)
    (ξ : Grid2D N) :
    fftPrimalDenom lam τ k (-ξ.1, -ξ.2) = fftPrimalDenom lam τ k ξ := by
  have hsym : ‖fftSymbol k (-ξ.1, -ξ.2)‖ = ‖fftSymbol k ξ‖ := by
    have hconj : star (fftSymbol k ξ) = fftSymbol k (-ξ.1, -ξ.2) := by
      rw [fftSymbol_def, fftSymbol_def, Complex.real_smul, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        Matrix.star_unitaryDFT2D_mulVec_real]
    simpa only [norm_star] using congrArg norm hconj.symm
  simp only [fftPrimalDenom_def, hsym]

/-- **Exactness of the 2D FFT primal solver**: for $\lambda \ge 0$ and $\tau \ge 0$,
`uNext := fftPrimalStep lam τ k f u p` is the unique solution of the implicit primal subproblem
equation
$$u - u^{k+1} = \tau\bigl(\lambda K^\top (K u^{k+1} - f) - \mathrm{div}\,\mathbf{p}\bigr).$$ -/
theorem fftPrimalStep_solves_implicit_system {N : ℕ} [NeZero N] {lam τ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (k : Grid2D N → ℝ) (f u : ImageSpace N)
    (p : GradFieldSpace N) :
    let K := bccbBlurCLM k
    let uNext := fftPrimalStep lam τ k f u p
    u - uNext = τ • (lam • K.adjoint (K uNext - f) - discreteDiv N p) ∧
      ∀ v : ImageSpace N,
        u - v = τ • (lam • K.adjoint (K v - f) - discreteDiv N p) → v = uNext := by
  intro K uNext
  set rhs : ImageSpace N := u + (lam * τ) • K.adjoint f + τ • discreteDiv N p
  set w : Grid2D N → ℂ := fun ξ ↦ imageDFT rhs ξ / (fftPrimalDenom lam τ k ξ : ℂ)
  have hden_ne : ∀ ξ : Grid2D N, (fftPrimalDenom lam τ k ξ : ℂ) ≠ 0 := fun ξ ↦
    Complex.ofReal_ne_zero.mpr (fftPrimalDenom_pos hlam hτ k ξ).ne'
  let z : Grid2D N → ℂ := (Matrix.unitaryDFT2D N N)ᴴ *ᵥ w
  have hw_herm : ∀ ξ : Grid2D N, star (w ξ) = w (-ξ.1, -ξ.2) := fun ξ ↦ by
    dsimp only [w, imageDFT]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      Matrix.star_unitaryDFT2D_mulVec_real, conj_fftPrimalDenom]
  have hz_real : ∀ q : Grid2D N, z q = ((z q).re : ℂ) := fun q ↦ by
    have hconj_q : star (z q) = z q := by
      simp only [z, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply,
        star_star]
      refine (Fintype.sum_equiv (Equiv.neg (Grid2D N)) _ _ fun ⟨ξ₁, ξ₂⟩ ↦ ?_).symm
      simp only [Equiv.neg_apply, Prod.neg_mk, ← hw_herm (ξ₁, ξ₂), star_star]
      have hphase : star (Matrix.unitaryDFT2D N N (ξ₁, ξ₂) q) =
          Matrix.unitaryDFT2D N N (-ξ₁, -ξ₂) q := by
        classical
        let δ : Grid2D N → ℝ := Pi.single q 1
        have h1 := Matrix.star_unitaryDFT2D_mulVec_real N N δ (ξ₁, ξ₂)
        have hsum1 : (Matrix.unitaryDFT2D N N *ᵥ fun x ↦ (δ x : ℂ)) (ξ₁, ξ₂) =
            Matrix.unitaryDFT2D N N (ξ₁, ξ₂) q := by
          simp only [Matrix.mulVec, dotProduct, δ]
          refine (Fintype.sum_eq_single q fun x hx ↦ ?_).trans ?_
          · simp [Pi.single_eq_of_ne hx]
          · simp
        have hsum2 : (Matrix.unitaryDFT2D N N *ᵥ fun x ↦ (δ x : ℂ)) (-ξ₁, -ξ₂) =
            Matrix.unitaryDFT2D N N (-ξ₁, -ξ₂) q := by
          simp only [Matrix.mulVec, dotProduct, δ]
          refine (Fintype.sum_eq_single q fun x hx ↦ ?_).trans ?_
          · simp [Pi.single_eq_of_ne hx]
          · simp
        rwa [hsum1, hsum2] at h1
      rw [hphase, mul_comm]
    have him := congrArg Complex.im hconj_q
    simp only [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp [show (z q).im = 0 by linarith])
  have huNext_dft : imageDFT uNext = w := by
    have hcast : (fun q ↦ (uNext.ofLp q : ℂ)) = z := by
      ext q
      exact (hz_real q).symm
    simp only [imageDFT, hcast, z, Matrix.unitaryDFT2D_mulVec_conjTranspose_self]
  have hlin_uNext : uNext + (lam * τ) • K.adjoint (K uNext) = rhs := by
    have hdft_eq : imageDFT (uNext + (lam * τ) • K.adjoint (K uNext)) = imageDFT rhs := by
      ext ξ
      rw [imageDFT_add, Pi.add_apply, imageDFT_smul]
      dsimp only [K]
      rw [imageDFT_adjoint_comp_bccbBlurCLM, huNext_dft]
      have hfactor : (1 + (lam * τ : ℝ) * ‖fftSymbol k ξ‖ ^ 2 : ℂ) =
          (fftPrimalDenom lam τ k ξ : ℂ) := by
        simp [fftPrimalDenom_def]
      calc w ξ + (lam * τ : ℝ) * (((‖fftSymbol k ξ‖ ^ 2 : ℝ) : ℂ) * w ξ)
          = (1 + (lam * τ : ℝ) * ‖fftSymbol k ξ‖ ^ 2 : ℂ) * w ξ := by push_cast; ring
        _ = (fftPrimalDenom lam τ k ξ : ℂ) * (imageDFT rhs ξ / (fftPrimalDenom lam τ k ξ : ℂ)) := by
            rw [hfactor]
        _ = imageDFT rhs ξ := mul_div_cancel₀ _ (hden_ne ξ)
    have hid := congrArg imageIDFT hdft_eq
    simpa only [imageIDFT_imageDFT] using hid
  have heq_main : u - uNext = τ • (lam • K.adjoint (K uNext - f) - discreteDiv N p) := by
    ext q
    have hq := congrArg (fun v : ImageSpace N ↦ v.ofLp q) hlin_uNext
    simp only [rhs, map_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hq ⊢
    linarith
  refine ⟨heq_main, fun v hv ↦ ?_⟩
  have hlin_v : v + (lam * τ) • K.adjoint (K v) = rhs := by
    ext q
    have hq := congrArg (fun x : ImageSpace N ↦ x.ofLp q) hv
    simp only [rhs, map_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hq ⊢
    linarith
  have hdft_v : imageDFT v = w := by
    ext ξ
    have hξ := congrFun (congrArg imageDFT hlin_v) ξ
    rw [imageDFT_add, Pi.add_apply, imageDFT_smul] at hξ
    dsimp only [K] at hξ
    rw [imageDFT_adjoint_comp_bccbBlurCLM] at hξ
    have hfactor : imageDFT v ξ * (fftPrimalDenom lam τ k ξ : ℂ) = imageDFT rhs ξ := by
      calc imageDFT v ξ * (fftPrimalDenom lam τ k ξ : ℂ)
          = imageDFT v ξ + (lam * τ : ℝ) * (((‖fftSymbol k ξ‖ ^ 2 : ℝ) : ℂ) * imageDFT v ξ) := by
            simp only [fftPrimalDenom_def]; push_cast; ring
        _ = imageDFT rhs ξ := hξ
    exact eq_div_of_mul_eq (hden_ne ξ) hfactor
  calc v = imageIDFT (imageDFT v) := (imageIDFT_imageDFT v).symm
    _ = imageIDFT w := by rw [hdft_v]
    _ = uNext := rfl

end Papers.arxiv_1605_09113
