module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge P. Mukam, Victor K. Kuetche, Thomas
   B. Bouetou, "Generalized Darboux transformation and higher-order rogue wave solutions to the
   Manakov system", arXiv:1605.06132 (v1), https://arxiv.org/abs/1605.06132. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ZeroCurvature
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Manakov System and 3×3 Zero-Curvature Lax Representation

Formalizes the focusing vector nonlinear Schrödinger equation (Manakov system) and its `3 × 3`
Ablowitz–Kaup–Newell–Segur (AKNS) Lax pair, together with the zero-curvature equivalence
`U_t - V_x + [U, V] = 0` and Schwarz mixed-partial compatibility.

## Main declarations

- `Papers.arxiv_1605_06132.partialX`, `Papers.arxiv_1605_06132.partialT`,
  `Papers.arxiv_1605_06132.partialXX`
- `Papers.arxiv_1605_06132.manakovResidualU`, `Papers.arxiv_1605_06132.manakovResidualV`,
  `Papers.arxiv_1605_06132.IsManakovRegularAt`,
  `Papers.arxiv_1605_06132.IsManakovSolutionAt`,
  `Papers.arxiv_1605_06132.IsManakovSolution`
- `Papers.arxiv_1605_06132.matrixE`, `Papers.arxiv_1605_06132.matrixSigma3`,
  `Papers.arxiv_1605_06132.potentialQ`,
  `Papers.arxiv_1605_06132.laxU`, `Papers.arxiv_1605_06132.laxV`,
  `Papers.arxiv_1605_06132.IsManakovLaxSolutionAt`,
  `Papers.arxiv_1605_06132.IsManakovLaxSolution`
- `Papers.arxiv_1605_06132.zeroCurvature_laxUV_eq_of_regular`,
  `Papers.arxiv_1605_06132.isZeroCurvatureAt_laxUV_iff_manakov`,
  `Papers.arxiv_1605_06132.manakov_lax_compatibility`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 1 (Equations (1)–(2)) and Section 2
  (Equations (3)–(4)).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

/-! ### Partial Derivatives and Focusing Manakov System -/

/-- First partial derivative `∂_x f(x, t)` with respect to the spatial coordinate `x`. -/
@[expose] noncomputable def partialX (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ f y t) x

/-- Definitional expansion of `partialX`. -/
theorem partialX_def (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    partialX f x t = deriv (fun y ↦ f y t) x := rfl

/-- First partial derivative `∂_t f(x, t)` with respect to the temporal coordinate `t`. -/
@[expose] noncomputable def partialT (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ f x s) t

/-- Definitional expansion of `partialT`. -/
theorem partialT_def (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    partialT f x t = deriv (fun s ↦ f x s) t := rfl

/-- Second spatial partial derivative `∂_{xx} f(x, t)`. -/
@[expose] noncomputable def partialXX (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ partialX f y t) x

/-- Definitional expansion of `partialXX`. -/
theorem partialXX_def (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    partialXX f x t = deriv (fun y ↦ partialX f y t) x := rfl

/-- Left-hand residual `i u_t + (1/2) u_{xx} + u (|u|^2 + |v|^2)` of the first focusing
Manakov equation. -/
@[expose] noncomputable def manakovResidualU (u v : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  I * partialT u x t + (1 / 2 : ℂ) * partialXX u x t +
    u x t * ((‖u x t‖ ^ 2 + ‖v x t‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `manakovResidualU`. -/
theorem manakovResidualU_def (u v : ℝ → ℝ → ℂ) (x t : ℝ) :
    manakovResidualU u v x t =
      I * partialT u x t + (1 / 2 : ℂ) * partialXX u x t +
        u x t * ((‖u x t‖ ^ 2 + ‖v x t‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Left-hand residual `i v_t + (1/2) v_{xx} + v (|u|^2 + |v|^2)` of the second focusing
Manakov equation. -/
@[expose] noncomputable def manakovResidualV (u v : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  I * partialT v x t + (1 / 2 : ℂ) * partialXX v x t +
    v x t * ((‖u x t‖ ^ 2 + ‖v x t‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `manakovResidualV`. -/
theorem manakovResidualV_def (u v : ℝ → ℝ → ℂ) (x t : ℝ) :
    manakovResidualV u v x t =
      I * partialT v x t + (1 / 2 : ℂ) * partialXX v x t +
        v x t * ((‖u x t‖ ^ 2 + ‖v x t‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Differentiability regularity at `(x, t)` needed for the Manakov PDE and its Lax pair:
existence of `∂_x`, `∂_{xx}`, and `∂_t` for both field components `(u, v)`. -/
def IsManakovRegularAt (u v : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (fun y ↦ partialX u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ partialX v y t) x ∧
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun s ↦ v x s) t

@[simp, grind =]
theorem isManakovRegularAt_iff {u v : ℝ → ℝ → ℂ} {x t : ℝ} :
    IsManakovRegularAt u v x t ↔
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ v y t) x ∧
        DifferentiableAt ℝ (fun y ↦ partialX u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ partialX v y t) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t := Iff.rfl

/-- Pointwise solution predicate for the focusing Manakov system at `(x, t)`. -/
def IsManakovSolutionAt (u v : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  IsManakovRegularAt u v x t ∧
    manakovResidualU u v x t = 0 ∧
    manakovResidualV u v x t = 0

@[simp, grind =]
theorem isManakovSolutionAt_iff {u v : ℝ → ℝ → ℂ} {x t : ℝ} :
    IsManakovSolutionAt u v x t ↔
      IsManakovRegularAt u v x t ∧
        manakovResidualU u v x t = 0 ∧
        manakovResidualV u v x t = 0 := Iff.rfl

/-- Global solution predicate for the focusing Manakov system on `ℝ × ℝ`. -/
def IsManakovSolution (u v : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, IsManakovSolutionAt u v x t

@[simp, grind =]
theorem isManakovSolution_iff {u v : ℝ → ℝ → ℂ} :
    IsManakovSolution u v ↔ ∀ x t : ℝ, IsManakovSolutionAt u v x t := Iff.rfl

/-! ### 3×3 AKNS / Manakov Lax Pair Matrices -/

/-- Diagonal spectral weight matrix `E = diag(-2i, i, i)`. -/
@[expose] noncomputable def matrixE : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = 0 then -2 * I else I
    else 0

/-- Entry evaluation of `matrixE`. -/
@[simp, grind =]
theorem matrixE_apply (i j : Fin 3) :
    matrixE i j =
      if i = j then
        if i = 0 then -2 * I else I
      else 0 := rfl

/-- Diagonal signature matrix `σ₃ = diag(1, -1, -1)`. -/
@[expose] def matrixSigma3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = 0 then 1 else -1
    else 0

/-- Entry evaluation of `matrixSigma3`. -/
@[simp, grind =]
theorem matrixSigma3_apply (i j : Fin 3) :
    matrixSigma3 i j =
      if i = j then
        if i = 0 then 1 else -1
      else 0 := rfl

/-- Skew-Hermitian `3 × 3` potential matrix `Q(u, v)` with first row `(0, -u, -v)` and
first column `(0, u*, v*)ᵀ`. -/
@[expose] def potentialQ (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 1 then -u else if j = 2 then -v else 0
    else if j = 0 then
      if i = 1 then star u else if i = 2 then star v else 0
    else 0

/-- Entry evaluation of `potentialQ`. -/
@[simp, grind =]
theorem potentialQ_apply (u v : ℂ) (i j : Fin 3) :
    potentialQ u v i j =
      if i = 0 then
        if j = 1 then -u else if j = 2 then -v else 0
      else if j = 0 then
        if i = 1 then star u else if i = 2 then star v else 0
      else 0 := rfl

/-- Spatial Lax operator `U(x, t; λ) = λ E + Q(u(x, t), v(x, t))`. -/
@[expose] noncomputable def laxU (u v : ℝ → ℝ → ℂ) (lam : ℂ) (x t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  lam • matrixE + potentialQ (u x t) (v x t)

/-- Definitional expansion of `laxU`. -/
theorem laxU_def (u v : ℝ → ℝ → ℂ) (lam : ℂ) (x t : ℝ) :
    laxU u v lam x t = lam • matrixE + potentialQ (u x t) (v x t) := rfl

/-- Temporal Lax operator
`V(x, t; λ) = (3/2) λ² E + (3/2) λ Q + (i/2) σ₃ (Q_x - Q²)`. -/
@[expose] noncomputable def laxV (u v : ℝ → ℝ → ℂ) (lam : ℂ) (x t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  ((3 / 2 : ℂ) * lam ^ 2) • matrixE +
    ((3 / 2 : ℂ) * lam) • potentialQ (u x t) (v x t) +
    (I / 2 : ℂ) • (matrixSigma3 *
      (potentialQ (partialX u x t) (partialX v x t) - potentialQ (u x t) (v x t) ^ 2))

/-- Definitional expansion of `laxV`. -/
theorem laxV_def (u v : ℝ → ℝ → ℂ) (lam : ℂ) (x t : ℝ) :
    laxV u v lam x t =
      ((3 / 2 : ℂ) * lam ^ 2) • matrixE +
        ((3 / 2 : ℂ) * lam) • potentialQ (u x t) (v x t) +
        (I / 2 : ℂ) • (matrixSigma3 *
          (potentialQ (partialX u x t) (partialX v x t) - potentialQ (u x t) (v x t) ^ 2)) := rfl

/-- Pointwise solution predicate for the `3 × 3` Manakov Lax pair
`R_x = U(λ) R`, `R_t = V(λ) R` at `(x, t)`. -/
def IsManakovLaxSolutionAt (u v : ℝ → ℝ → ℂ) (lam : ℂ)
    (R : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) : Prop :=
  (∀ i : Fin 3, HasDerivAt (fun y ↦ R y t i) ((laxU u v lam x t *ᵥ R x t) i) x) ∧
    (∀ i : Fin 3, HasDerivAt (fun s ↦ R x s i) ((laxV u v lam x t *ᵥ R x t) i) t)

@[simp, grind =]
theorem isManakovLaxSolutionAt_iff {u v : ℝ → ℝ → ℂ} {lam : ℂ}
    {R : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ} :
    IsManakovLaxSolutionAt u v lam R x t ↔
      (∀ i : Fin 3, HasDerivAt (fun y ↦ R y t i) ((laxU u v lam x t *ᵥ R x t) i) x) ∧
        (∀ i : Fin 3, HasDerivAt (fun s ↦ R x s i) ((laxV u v lam x t *ᵥ R x t) i) t) := Iff.rfl

/-- Global solution predicate for the `3 × 3` Manakov Lax pair on `ℝ × ℝ`. -/
def IsManakovLaxSolution (u v : ℝ → ℝ → ℂ) (lam : ℂ)
    (R : ℝ → ℝ → Fin 3 → ℂ) : Prop :=
  ∀ x t : ℝ, IsManakovLaxSolutionAt u v lam R x t

@[simp, grind =]
theorem isManakovLaxSolution_iff {u v : ℝ → ℝ → ℂ} {lam : ℂ}
    {R : ℝ → ℝ → Fin 3 → ℂ} :
    IsManakovLaxSolution u v lam R ↔ ∀ x t : ℝ, IsManakovLaxSolutionAt u v lam R x t := Iff.rfl

/-! ### Zero-Curvature Equivalence -/

private lemma cast_norm_sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm

private lemma hasEntryDerivAt_laxU_time {u v : ℝ → ℝ → ℂ} {lam : ℂ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    Matrix.HasEntryDerivAt (fun s ↦ laxU u v lam x s)
      (potentialQ (partialT u x t) (partialT v x t)) t := by
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [laxU_def, hasDerivAt_const]
  · simpa [laxU_def, partialT_def] using hu.hasDerivAt.fun_neg
  · simpa [laxU_def, partialT_def] using hv.hasDerivAt.fun_neg
  · simpa [laxU_def, partialT_def] using hu.hasDerivAt.star
  · simp [laxU_def, hasDerivAt_const]
  · simp [laxU_def, hasDerivAt_const]
  · simpa [laxU_def, partialT_def] using hv.hasDerivAt.star
  · simp [laxU_def, hasDerivAt_const]
  · simp [laxU_def, hasDerivAt_const]

private lemma hasEntryDerivAt_const_smul_complex {m n : Type*} {A : ℝ → Matrix m n ℂ}
    {A' : Matrix m n ℂ} {t : ℝ} (c : ℂ) (hA : Matrix.HasEntryDerivAt A A' t) :
    Matrix.HasEntryDerivAt (fun s ↦ c • A s) (c • A') t := by
  rw [Matrix.hasEntryDerivAt_iff] at hA ⊢
  intro i j
  simpa only [Matrix.smul_apply, smul_eq_mul] using (hA i j).const_mul c

private lemma hasEntryDerivAt_laxV_space {u v : ℝ → ℝ → ℂ} {lam : ℂ} {x t : ℝ}
    (hreg : IsManakovRegularAt u v x t) :
    Matrix.HasEntryDerivAt (fun y ↦ laxV u v lam y t)
      (((3 / 2 : ℂ) * lam) • potentialQ (partialX u x t) (partialX v x t) +
        (I / 2 : ℂ) • (matrixSigma3 *
          (potentialQ (partialXX u x t) (partialXX v x t) -
            (potentialQ (partialX u x t) (partialX v x t) * potentialQ (u x t) (v x t) +
              potentialQ (u x t) (v x t) * potentialQ (partialX u x t) (partialX v x t))))) x := by
  rcases hreg with ⟨hux, hvx, huxx, hvxx, -, -⟩
  have hQ : Matrix.HasEntryDerivAt (fun y ↦ potentialQ (u y t) (v y t))
      (potentialQ (partialX u x t) (partialX v x t)) x := by
    rw [Matrix.hasEntryDerivAt_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa [partialX_def] using hux.hasDerivAt.fun_neg
    · simpa [partialX_def] using hvx.hasDerivAt.fun_neg
    · simpa [partialX_def] using hux.hasDerivAt.star
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa [partialX_def] using hvx.hasDerivAt.star
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa using hasDerivAt_const x (0 : ℂ)
  have hQx : Matrix.HasEntryDerivAt (fun y ↦ potentialQ (partialX u y t) (partialX v y t))
      (potentialQ (partialXX u x t) (partialXX v x t)) x := by
    rw [Matrix.hasEntryDerivAt_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa [partialXX_def] using huxx.hasDerivAt.fun_neg
    · simpa [partialXX_def] using hvxx.hasDerivAt.fun_neg
    · simpa [partialXX_def] using huxx.hasDerivAt.star
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa [partialXX_def] using hvxx.hasDerivAt.star
    · simpa using hasDerivAt_const x (0 : ℂ)
    · simpa using hasDerivAt_const x (0 : ℂ)
  have hQ2 : Matrix.HasEntryDerivAt (fun y ↦ potentialQ (u y t) (v y t) ^ 2)
      (potentialQ (partialX u x t) (partialX v x t) * potentialQ (u x t) (v x t) +
        potentialQ (u x t) (v x t) * potentialQ (partialX u x t) (partialX v x t)) x := by
    simpa only [sq] using hQ.mul hQ
  have hdiff := hQx.sub hQ2
  have hsig : Matrix.HasEntryDerivAt
      (fun y ↦ matrixSigma3 *
        (potentialQ (partialX u y t) (partialX v y t) - potentialQ (u y t) (v y t) ^ 2))
      (matrixSigma3 *
        (potentialQ (partialXX u x t) (partialXX v x t) -
          (potentialQ (partialX u x t) (partialX v x t) * potentialQ (u x t) (v x t) +
            potentialQ (u x t) (v x t) * potentialQ (partialX u x t) (partialX v x t)))) x := by
    refine ((Matrix.HasEntryDerivAt.const matrixSigma3 x).mul hdiff).congr_deriv ?_
    simp
  have h0 : Matrix.HasEntryDerivAt (fun _ : ℝ ↦ ((3 / 2 : ℂ) * lam ^ 2) • matrixE) 0 x :=
    Matrix.HasEntryDerivAt.const _ x
  have h1 := h0.add (hasEntryDerivAt_const_smul_complex ((3 / 2 : ℂ) * lam) hQ)
  have h2 := h1.add (hasEntryDerivAt_const_smul_complex (I / 2 : ℂ) hsig)
  refine h2.congr_deriv ?_
  ext i j
  simp

private lemma potentialQ_mul_apply (u1 v1 u2 v2 : ℂ) (i j : Fin 3) :
    (potentialQ u1 v1 * potentialQ u2 v2) i j =
      if i = 0 then
        if j = 0 then -(u1 * star u2 + v1 * star v2) else 0
      else if i = 1 then
        if j = 1 then -(star u1 * u2) else if j = 2 then -(star u1 * v2) else 0
      else
        if j = 1 then -(star v1 * u2) else if j = 2 then -(star v1 * v2) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma potentialQ_sq_apply (u v : ℂ) (i j : Fin 3) :
    (potentialQ u v ^ 2) i j =
      if i = 0 then
        if j = 0 then -(u * star u + v * star v) else 0
      else if i = 1 then
        if j = 1 then -(star u * u) else if j = 2 then -(star u * v) else 0
      else
        if j = 1 then -(star v * u) else if j = 2 then -(star v * v) else 0 := by
  simpa only [sq] using potentialQ_mul_apply u v u v i j

private lemma zeroCurvature_algebraic_eq (u v ux vx uxx vxx ut vt lam : ℂ)
    (nu nv : ℝ) (hnu : (nu : ℂ) = u * star u)
    (hnv : (nv : ℂ) = v * star v) :
    potentialQ ut vt +
        Matrix.adCommutator (lam • matrixE + potentialQ u v)
          (((3 / 2 : ℂ) * lam ^ 2) • matrixE +
            ((3 / 2 : ℂ) * lam) • potentialQ u v +
            (I / 2 : ℂ) • (matrixSigma3 * (potentialQ ux vx - potentialQ u v ^ 2))) -
        (((3 / 2 : ℂ) * lam) • potentialQ ux vx +
          (I / 2 : ℂ) • (matrixSigma3 *
            (potentialQ uxx vxx -
              (potentialQ ux vx * potentialQ u v + potentialQ u v * potentialQ ux vx)))) =
      potentialQ (-(I * (I * ut + (1 / 2 : ℂ) * uxx + u * ((nu + nv : ℝ) : ℂ))))
        (-(I * (I * vt + (1 / 2 : ℂ) * vxx + v * ((nu + nv : ℝ) : ℂ)))) := by
  simp only [Complex.star_def] at hnu hnv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_three,
      potentialQ_sq_apply, Complex.ofReal_add, hnu, hnv] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- Closed-form matrix evaluation of the zero-curvature expression
`∂_t U - ∂_x V + [U, V]` at `(x, t)` for any regular pair `(u, v)`.
All spectral-parameter (`λ`) terms cancel identically, and the remaining nonzero entries are
`potentialQ (-i R_u) (-i R_v)` where `R_u`, `R_v` are `manakovResidualU`, `manakovResidualV`. -/
theorem zeroCurvature_laxUV_eq_of_regular {u v : ℝ → ℝ → ℂ} {lam : ℂ} {x t : ℝ}
    (hreg : IsManakovRegularAt u v x t) :
    Matrix.entrywiseDeriv (fun s ↦ laxU u v lam x s) t +
        Matrix.adCommutator (laxU u v lam x t) (laxV u v lam x t) -
        Matrix.entrywiseDeriv (fun y ↦ laxV u v lam y t) x =
      potentialQ (-(I * manakovResidualU u v x t)) (-(I * manakovResidualV u v x t)) := by
  have hUt :=
    (hasEntryDerivAt_laxU_time (lam := lam) hreg.2.2.2.2.1 hreg.2.2.2.2.2).entrywiseDeriv_eq
  have hVx := (hasEntryDerivAt_laxV_space (lam := lam) hreg).entrywiseDeriv_eq
  rw [hUt, hVx, laxU_def, laxV_def]
  exact zeroCurvature_algebraic_eq (u x t) (v x t) (partialX u x t) (partialX v x t)
    (partialXX u x t) (partialXX v x t) (partialT u x t) (partialT v x t) lam
    (‖u x t‖ ^ 2) (‖v x t‖ ^ 2) (cast_norm_sq_eq (u x t)) (cast_norm_sq_eq (v x t))

/-- Zero-curvature equivalence (Section 2, Equations (1)–(4)): for any regular pair `(u, v)` and
any spectral parameter `λ ∈ ℂ`, `(U(λ), V(λ))` satisfies the matrix zero-curvature equation
`U_t + [U, V] = V_x` at `(x, t)` if and only if `(u, v)` solves the focusing Manakov system
at `(x, t)`. -/
theorem isZeroCurvatureAt_laxUV_iff_manakov {u v : ℝ → ℝ → ℂ} {lam : ℂ} {x t : ℝ}
    (hreg : IsManakovRegularAt u v x t) :
    Matrix.IsZeroCurvatureAt (laxU u v lam) (laxV u v lam) x t ↔
      IsManakovSolutionAt u v x t := by
  constructor
  · intro hzc
    have heq := hzc.eq
    have hdiff := zeroCurvature_laxUV_eq_of_regular (lam := lam) hreg
    rw [heq, sub_self] at hdiff
    have h01 : I * manakovResidualU u v x t = 0 := by
      have h := congrFun (congrFun hdiff 0) 1
      simpa using h.symm
    have h02 : I * manakovResidualV u v x t = 0 := by
      have h := congrFun (congrFun hdiff 0) 2
      simpa using h.symm
    refine ⟨hreg, ?_, ?_⟩
    · exact (mul_eq_zero.mp h01).resolve_left Complex.I_ne_zero
    · exact (mul_eq_zero.mp h02).resolve_left Complex.I_ne_zero
  · rintro ⟨-, hresU, hresV⟩
    have hUt := hasEntryDerivAt_laxU_time (lam := lam) hreg.2.2.2.2.1 hreg.2.2.2.2.2
    have hVx := hasEntryDerivAt_laxV_space (lam := lam) hreg
    refine Matrix.isZeroCurvatureAt_of_hasEntryDerivAt hUt hVx ?_
    have hdiff := zeroCurvature_laxUV_eq_of_regular (lam := lam) hreg
    rw [hUt.entrywiseDeriv_eq, hVx.entrywiseDeriv_eq, hresU, hresV] at hdiff
    have hzero : potentialQ (-(I * (0 : ℂ))) (-(I * (0 : ℂ))) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hzero] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Schwarz mixed-partial compatibility of the `3 × 3` Manakov Lax pair: if `R` is `C²` at
`(x, t)` and solves `R_x = U(λ) R`, `R_t = V(λ) R` on a neighborhood of `(x, t)`, then
`(U_t - V_x + [U, V]) R(x, t) = 0`. -/
theorem manakov_lax_compatibility {u v : ℝ → ℝ → ℂ} {lam : ℂ}
    {R : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hreg : IsManakovRegularAt u v x t)
    (hR : ContDiffAt ℝ 2 (Function.uncurry R) (x, t))
    (hLax : ∀ᶠ p : ℝ × ℝ in nhds (x, t), IsManakovLaxSolutionAt u v lam R p.1 p.2) :
    (Matrix.entrywiseDeriv (fun s ↦ laxU u v lam x s) t -
        Matrix.entrywiseDeriv (fun y ↦ laxV u v lam y t) x +
        Matrix.adCommutator (laxU u v lam x t) (laxV u v lam x t)) *ᵥ R x t = 0 := by
  have hUt := hasEntryDerivAt_laxU_time (lam := lam) hreg.2.2.2.2.1 hreg.2.2.2.2.2
  have hVx := hasEntryDerivAt_laxV_space (lam := lam) hreg
  rw [hUt.entrywiseDeriv_eq, hVx.entrywiseDeriv_eq]
  exact Matrix.zeroCurvature_mulVec_eq_zero_of_commuting_mixed_derivs hR hLax hUt hVx

end Papers.arxiv_1605_06132
