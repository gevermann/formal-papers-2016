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

public import Papers.arxiv_1605_06132.Darboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# Analytic Darboux Covariance, PDE Preservation, and N-Step Iterated Darboux Transformation

Establishes the Riccati derivative law for the rank-1 projector `P(R₁)` along solutions of the
Manakov Lax pair, proves full spatial and temporal Darboux covariance
`T_x + T U = U[1] T` and `T_t + T V = V[1] T`, deduces preservation of both Lax solutions and
Manakov PDE solutions, and formalizes the `N`-fold iterated classical Darboux transformation.

## Main declarations

- `Papers.arxiv_1605_06132.darboux_covariance_space`
- `Papers.arxiv_1605_06132.hasDerivAt_darbouxField_space`
- `Papers.arxiv_1605_06132.darboux_covariance_time`
- `Papers.arxiv_1605_06132.darboux_lax_solution`
- `Papers.arxiv_1605_06132.darboux_preserves_manakov`
- `Papers.arxiv_1605_06132.iteratedClassicalDarboux`
- `Papers.arxiv_1605_06132.iteratedClassicalDarboux_lax_solution`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 2 (Equations (5)–(11)).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

/-! ### Riccati Derivative of `rankOneProj` Along Lax Solutions -/

private lemma star_laxU_transpose (u_fn v_fn : ℝ → ℝ → ℂ) (lam : ℂ) (x t : ℝ) :
    (laxU u_fn v_fn lam x t)ᴴ = -laxU u_fn v_fn (star lam) x t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laxU_def, Matrix.conjTranspose_apply]

private lemma star_laxV_transpose (u_fn v_fn : ℝ → ℝ → ℂ) (lam : ℂ) (x t : ℝ) :
    (laxV u_fn v_fn lam x t)ᴴ = -laxV u_fn v_fn (star lam) x t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laxV_def, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, sq] <;>
    ring

private lemma hasEntryDerivAt_rankOneProj_of_linear {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : Aᴴ = -B) (R : ℝ → Fin 3 → ℂ) {s0 : ℝ}
    (hR_ne : R s0 ≠ 0)
    (hR_deriv : ∀ i : Fin 3, HasDerivAt (fun s ↦ R s i) ((A *ᵥ R s0) i) s0) :
    Matrix.HasEntryDerivAt (fun s ↦ rankOneProj (R s))
      (A * rankOneProj (R s0) - rankOneProj (R s0) * B -
        rankOneProj (R s0) * (A - B) * rankOneProj (R s0)) s0 := by
  have hnorm_pos : 0 < vecNormSq (R s0) := vecNormSq_pos_iff.mpr hR_ne
  have hnorm_ne : (vecNormSq (R s0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hd_star (j : Fin 3) : HasDerivAt (fun s ↦ star (R s j)) (star ((A *ᵥ R s0) j)) s0 :=
    (hR_deriv j).star
  have hd_num (i j : Fin 3) :
      HasDerivAt (fun s ↦ R s i * star (R s j))
        ((A *ᵥ R s0) i * star (R s0 j) + R s0 i * star ((A *ᵥ R s0) j)) s0 :=
    (hR_deriv i).mul (hd_star j)
  have hd_den :
      HasDerivAt (fun s ↦ (vecNormSq (R s) : ℂ))
        (((A *ᵥ R s0) 0 * star (R s0 0) + R s0 0 * star ((A *ᵥ R s0) 0)) +
          ((A *ᵥ R s0) 1 * star (R s0 1) + R s0 1 * star ((A *ᵥ R s0) 1)) +
          ((A *ᵥ R s0) 2 * star (R s0 2) + R s0 2 * star ((A *ᵥ R s0) 2))) s0 := by
    have hsum := ((hd_num 0 0).fun_add (hd_num 1 1)).fun_add (hd_num 2 2)
    have heq : (fun s ↦ R s 0 * star (R s 0) + R s 1 * star (R s 1) + R s 2 * star (R s 2)) =
        fun s ↦ (vecNormSq (R s) : ℂ) :=
      funext fun s ↦ (vecNormSq_cast_eq (R s)).symm
    rwa [heq] at hsum
  have hB_entry (i j : Fin 3) : star (A j i) = -B i j := by
    have h := congrFun (congrFun hB i) j
    simpa [Matrix.conjTranspose_apply] using h
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  have hquot := (hd_num i j).div hd_den hnorm_ne
  refine hquot.congr_deriv ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, rankOneProj_apply,
    Matrix.mulVec, dotProduct, star_add, star_mul, hB_entry]
  field_simp [hnorm_ne]
  have hsum := vecNormSq_cast_eq (R s0)
  simp only [Complex.star_def] at hsum ⊢
  rw [hsum]
  ring

/-! ### Main Spatial and Temporal Darboux Covariance Theorems -/

/-- Spatial Darboux covariance `∂_x T(λ) + T(λ) U(λ) = U[1](λ) T(λ)` at `(x, t)` for any
nonzero Lax eigenfunction `R₁` solving `(R₁)_x = U(λ₁) R₁` at `(x, t)` (Section 2, Equation (8)). -/
theorem darboux_covariance_space {u v : ℝ → ℝ → ℂ} {lam1 lam : ℂ}
    {R1 : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hR1_ne : R1 x t ≠ 0)
    (hR1_x : ∀ i : Fin 3, HasDerivAt (fun y ↦ R1 y t i) ((laxU u v lam1 x t *ᵥ R1 x t) i) x) :
    let u1 := darbouxFieldU u lam1 R1
    let v1 := darbouxFieldV v lam1 R1
    let Px := laxU u v lam1 x t * rankOneProj (R1 x t) -
      rankOneProj (R1 x t) * laxU u v (star lam1) x t -
      rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
        rankOneProj (R1 x t)
    (Matrix.HasEntryDerivAt (fun y ↦ darbouxMatrix (R1 y t) lam1 lam)
        (-((lam1 - star lam1) • Px)) x ∧
      (-((lam1 - star lam1) • Px)) + darbouxMatrix (R1 x t) lam1 lam * laxU u v lam x t =
        laxU u1 v1 lam x t * darbouxMatrix (R1 x t) lam1 lam) := by
  dsimp only
  set u1 := darbouxFieldU u lam1 R1
  set v1 := darbouxFieldV v lam1 R1
  set Px := laxU u v lam1 x t * rankOneProj (R1 x t) -
    rankOneProj (R1 x t) * laxU u v (star lam1) x t -
    rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
      rankOneProj (R1 x t)
  have hB := star_laxU_transpose u v lam1 x t
  have hP_deriv := hasEntryDerivAt_rankOneProj_of_linear hB (fun y ↦ R1 y t) hR1_ne hR1_x
  have hT_deriv :
      Matrix.HasEntryDerivAt (fun y ↦ darbouxMatrix (R1 y t) lam1 lam)
        (-((lam1 - star lam1) • Px)) x := by
    rw [Matrix.hasEntryDerivAt_iff]
    intro i j
    have hd := (hP_deriv.apply i j).const_mul (lam1 - star lam1)
    have hconst := hasDerivAt_const x (((lam - star lam1) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j)
    refine (hconst.fun_sub hd).congr_deriv ?_
    simp [Px]
  refine ⟨hT_deriv, ?_⟩
  have halg := algebraic_darboux_x (E := matrixE) (Q := potentialQ (u x t) (v x t))
    (rankOneProj_mul_self (R1 x t)) lam lam1 (star lam1)
  have hU1 : laxU u1 v1 lam x t =
      lam • matrixE + (potentialQ (u x t) (v x t) +
        (lam1 - star lam1) •
          (matrixE * rankOneProj (R1 x t) - rankOneProj (R1 x t) * matrixE)) := by
    rw [laxU_def, ← potentialQ_darbouxStep]
    rfl
  rw [hU1, darbouxMatrix_def]
  exact sub_eq_zero.mp halg

/-- Differentiability and explicit spatial derivative formula for the dressed potentials
`(u[1], v[1])` along a Lax eigenfunction `R₁`. -/
theorem hasDerivAt_darbouxField_space {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R1 : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hR1_ne : R1 x t ≠ 0)
    (hR1_x : ∀ i : Fin 3, HasDerivAt (fun y ↦ R1 y t i) ((laxU u v lam1 x t *ᵥ R1 x t) i) x) :
    let Px := laxU u v lam1 x t * rankOneProj (R1 x t) -
      rankOneProj (R1 x t) * laxU u v (star lam1) x t -
      rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
        rankOneProj (R1 x t)
    let Q1x := potentialQ (partialX u x t) (partialX v x t) +
      (lam1 - star lam1) • (matrixE * Px - Px * matrixE)
    (HasDerivAt (fun y ↦ darbouxFieldU u lam1 R1 y t) (-Q1x 0 1) x ∧
      HasDerivAt (fun y ↦ darbouxFieldV v lam1 R1 y t) (-Q1x 0 2) x ∧
      potentialQ (partialX (darbouxFieldU u lam1 R1) x t)
          (partialX (darbouxFieldV v lam1 R1) x t) = Q1x) := by
  dsimp only
  set Px := laxU u v lam1 x t * rankOneProj (R1 x t) -
    rankOneProj (R1 x t) * laxU u v (star lam1) x t -
    rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
      rankOneProj (R1 x t)
  set Q1x := potentialQ (partialX u x t) (partialX v x t) +
    (lam1 - star lam1) • (matrixE * Px - Px * matrixE)
  have hB := star_laxU_transpose u v lam1 x t
  have hP_deriv := hasEntryDerivAt_rankOneProj_of_linear hB (fun y ↦ R1 y t) hR1_ne hR1_x
  have hQ_deriv :
      Matrix.HasEntryDerivAt (fun y ↦ potentialQ (darbouxFieldU u lam1 R1 y t)
        (darbouxFieldV v lam1 R1 y t)) Q1x x := by
    have hEq : ∀ y, potentialQ (darbouxFieldU u lam1 R1 y t) (darbouxFieldV v lam1 R1 y t) =
        potentialQ (u y t) (v y t) +
          (lam1 - star lam1) • (matrixE * rankOneProj (R1 y t) - rankOneProj (R1 y t) * matrixE) :=
      fun y ↦ potentialQ_darbouxStep (u y t) (v y t) lam1 (R1 y t)
    rw [Matrix.hasEntryDerivAt_iff]
    intro i j
    have hE_P := ((Matrix.HasEntryDerivAt.const matrixE x).mul hP_deriv).sub
      (hP_deriv.mul (Matrix.HasEntryDerivAt.const matrixE x))
    have hcomm : HasDerivAt
        (fun y ↦ ((lam1 - star lam1) •
          (matrixE * rankOneProj (R1 y t) - rankOneProj (R1 y t) * matrixE)) i j)
        (((lam1 - star lam1) • (matrixE * Px - Px * matrixE)) i j) x := by
      have hd := (hE_P.apply i j).const_mul (lam1 - star lam1)
      refine hd.congr_deriv ?_
      simp [Px]
    have hQ0 : HasDerivAt (fun y ↦ potentialQ (u y t) (v y t) i j)
        (potentialQ (partialX u x t) (partialX v x t) i j) x := by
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
    have hsum := hQ0.fun_add hcomm
    have hfn : (fun y ↦ potentialQ (u y t) (v y t) i j +
        ((lam1 - star lam1) •
          (matrixE * rankOneProj (R1 y t) - rankOneProj (R1 y t) * matrixE)) i j) =
        fun y ↦ potentialQ (darbouxFieldU u lam1 R1 y t) (darbouxFieldV v lam1 R1 y t) i j := by
      ext y
      exact (congrFun (congrFun (hEq y) i) j).symm
    rw [hfn] at hsum
    exact hsum
  have hu1 : HasDerivAt (fun y ↦ darbouxFieldU u lam1 R1 y t) (-Q1x 0 1) x := by
    have h01 := (hQ_deriv.apply 0 1).fun_neg
    simpa using h01
  have hv1 : HasDerivAt (fun y ↦ darbouxFieldV v lam1 R1 y t) (-Q1x 0 2) x := by
    have h02 := (hQ_deriv.apply 0 2).fun_neg
    simpa using h02
  refine ⟨hu1, hv1, ?_⟩
  have hpx_u : partialX (darbouxFieldU u lam1 R1) x t = -Q1x 0 1 := hu1.deriv
  have hpx_v : partialX (darbouxFieldV v lam1 R1) x t = -Q1x 0 2 := hv1.deriv
  have h10 : Q1x 1 0 = star (-Q1x 0 1) := by
    have h10_eq : (fun y ↦ potentialQ (darbouxFieldU u lam1 R1 y t)
        (darbouxFieldV v lam1 R1 y t) 1 0) = fun y ↦ star (darbouxFieldU u lam1 R1 y t) := by
      ext y; simp
    have hd1 : HasDerivAt (fun y ↦ star (darbouxFieldU u lam1 R1 y t)) (star (-Q1x 0 1)) x :=
      hu1.star
    have hd2 : HasDerivAt (fun y ↦ star (darbouxFieldU u lam1 R1 y t)) (Q1x 1 0) x := by
      rw [← h10_eq]; exact hQ_deriv.apply 1 0
    exact (hd1.unique hd2).symm
  have h20 : Q1x 2 0 = star (-Q1x 0 2) := by
    have h20_eq : (fun y ↦ potentialQ (darbouxFieldU u lam1 R1 y t)
        (darbouxFieldV v lam1 R1 y t) 2 0) = fun y ↦ star (darbouxFieldV v lam1 R1 y t) := by
      ext y; simp
    have hd1 : HasDerivAt (fun y ↦ star (darbouxFieldV v lam1 R1 y t)) (star (-Q1x 0 2)) x :=
      hv1.star
    have hd2 : HasDerivAt (fun y ↦ star (darbouxFieldV v lam1 R1 y t)) (Q1x 2 0) x := by
      rw [← h20_eq]; exact hQ_deriv.apply 2 0
    exact (hd1.unique hd2).symm
  have hzero_entry (i j : Fin 3)
      (hz : ∀ y, potentialQ (darbouxFieldU u lam1 R1 y t) (darbouxFieldV v lam1 R1 y t) i j = 0) :
      Q1x i j = 0 := by
    have hd0 : HasDerivAt (fun y ↦ potentialQ (darbouxFieldU u lam1 R1 y t)
        (darbouxFieldV v lam1 R1 y t) i j) 0 x := by
      simpa only [hz] using hasDerivAt_const x (0 : ℂ)
    exact ((hQ_deriv.apply i j).unique hd0)
  have h00 : Q1x 0 0 = 0 := hzero_entry 0 0 (fun _ ↦ by simp)
  have h11 : Q1x 1 1 = 0 := hzero_entry 1 1 (fun _ ↦ by simp)
  have h12 : Q1x 1 2 = 0 := hzero_entry 1 2 (fun _ ↦ by simp)
  have h21 : Q1x 2 1 = 0 := hzero_entry 2 1 (fun _ ↦ by simp)
  have h22 : Q1x 2 2 = 0 := hzero_entry 2 2 (fun _ ↦ by simp)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hpx_u, hpx_v, h10, h20, h00, h11, h12, h21, h22]

/-- Temporal Darboux covariance `∂_t T(λ) + T(λ) V(λ) = V[1](λ) T(λ)` at `(x, t)` for any
nonzero Lax eigenfunction `R₁` solving `IsManakovLaxSolutionAt u v λ₁ R₁ x t`
(Section 2, Equation (8)). -/
theorem darboux_covariance_time {u v : ℝ → ℝ → ℂ} {lam1 lam : ℂ}
    {R1 : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hR1_ne : R1 x t ≠ 0)
    (hLax1 : IsManakovLaxSolutionAt u v lam1 R1 x t) :
    let u1 := darbouxFieldU u lam1 R1
    let v1 := darbouxFieldV v lam1 R1
    let Pt := laxV u v lam1 x t * rankOneProj (R1 x t) -
      rankOneProj (R1 x t) * laxV u v (star lam1) x t -
      rankOneProj (R1 x t) * (laxV u v lam1 x t - laxV u v (star lam1) x t) *
        rankOneProj (R1 x t)
    (Matrix.HasEntryDerivAt (fun s ↦ darbouxMatrix (R1 x s) lam1 lam)
        (-((lam1 - star lam1) • Pt)) t ∧
      (-((lam1 - star lam1) • Pt)) + darbouxMatrix (R1 x t) lam1 lam * laxV u v lam x t =
        laxV u1 v1 lam x t * darbouxMatrix (R1 x t) lam1 lam) := by
  dsimp only
  rw [isManakovLaxSolutionAt_iff] at hLax1
  set u1 := darbouxFieldU u lam1 R1
  set v1 := darbouxFieldV v lam1 R1
  set Pt := laxV u v lam1 x t * rankOneProj (R1 x t) -
    rankOneProj (R1 x t) * laxV u v (star lam1) x t -
    rankOneProj (R1 x t) * (laxV u v lam1 x t - laxV u v (star lam1) x t) *
      rankOneProj (R1 x t)
  have hB := star_laxV_transpose u v lam1 x t
  have hP_deriv := hasEntryDerivAt_rankOneProj_of_linear hB (fun s ↦ R1 x s) hR1_ne hLax1.2
  have hT_deriv :
      Matrix.HasEntryDerivAt (fun s ↦ darbouxMatrix (R1 x s) lam1 lam)
        (-((lam1 - star lam1) • Pt)) t := by
    rw [Matrix.hasEntryDerivAt_iff]
    intro i j
    have hd := (hP_deriv.apply i j).const_mul (lam1 - star lam1)
    have hconst := hasDerivAt_const t (((lam - star lam1) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j)
    refine (hconst.fun_sub hd).congr_deriv ?_
    simp [Pt]
  refine ⟨hT_deriv, ?_⟩
  have hQx1 := (hasDerivAt_darbouxField_space hux hvx hR1_ne hLax1.1).2.2
  have halg := algebraic_darboux_t (rankOneProj_mul_self (R1 x t))
    (u x t) (v x t) (partialX u x t) (partialX v x t) lam lam1 (star lam1)
  dsimp only at halg
  have hV1 : laxV u1 v1 lam x t =
      ((3 / 2 : ℂ) * lam ^ 2) • matrixE +
        ((3 / 2 : ℂ) * lam) •
          (potentialQ (u x t) (v x t) +
            (lam1 - star lam1) •
              (matrixE * rankOneProj (R1 x t) - rankOneProj (R1 x t) * matrixE)) +
        (I / 2 : ℂ) • (matrixSigma3 *
          ((potentialQ (partialX u x t) (partialX v x t) +
            (lam1 - star lam1) •
              (matrixE *
                  (laxU u v lam1 x t * rankOneProj (R1 x t) -
                    rankOneProj (R1 x t) * laxU u v (star lam1) x t -
                    rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
                      rankOneProj (R1 x t)) -
                (laxU u v lam1 x t * rankOneProj (R1 x t) -
                    rankOneProj (R1 x t) * laxU u v (star lam1) x t -
                    rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
                      rankOneProj (R1 x t)) * matrixE)) -
            (potentialQ (u x t) (v x t) +
              (lam1 - star lam1) •
                (matrixE * rankOneProj (R1 x t) - rankOneProj (R1 x t) * matrixE)) ^ 2)) := by
    rw [laxV_def, hQx1]
    simp only [u1, v1, darbouxFieldU_def, darbouxFieldV_def, potentialQ_darbouxStep]
  rw [hV1, darbouxMatrix_def]
  exact sub_eq_zero.mp halg

/-- Classical one-step Darboux theorem on Lax eigenfunctions (Section 2, Equations (5)–(8)):
if `R₁` solves the Lax pair for `(u, v)` at `λ₁` with `R₁(x, t) ≠ 0`, and `R` solves the Lax pair
for `(u, v)` at `λ`, then `R[1] = T[1](λ) R` solves the Lax pair for `(u[1], v[1])` at `λ`. -/
theorem darboux_lax_solution {u v : ℝ → ℝ → ℂ} {lam1 lam : ℂ}
    {R1 R : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hR1_ne : R1 x t ≠ 0)
    (hLax1 : IsManakovLaxSolutionAt u v lam1 R1 x t)
    (hLax : IsManakovLaxSolutionAt u v lam R x t) :
    IsManakovLaxSolutionAt (darbouxFieldU u lam1 R1) (darbouxFieldV v lam1 R1) lam
      (fun y s ↦ darbouxMatrix (R1 y s) lam1 lam *ᵥ R y s) x t := by
  have hLax1' := isManakovLaxSolutionAt_iff.mp hLax1
  have hLax' := isManakovLaxSolutionAt_iff.mp hLax
  rcases darboux_covariance_space (lam := lam) hR1_ne hLax1'.1 with ⟨hTx, hcov_x⟩
  rcases darboux_covariance_time (lam := lam) hux hvx hR1_ne hLax1 with ⟨hTt, hcov_t⟩
  rw [isManakovLaxSolutionAt_iff]
  constructor
  · intro i
    have hd := hTx.mulVec hLax'.1 i
    refine hd.congr_deriv ?_
    have hmul := congrArg (fun M ↦ (M *ᵥ R x t) i) hcov_x
    simpa only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply] using hmul
  · intro i
    have hd := hTt.mulVec hLax'.2 i
    refine hd.congr_deriv ?_
    have hmul := congrArg (fun M ↦ (M *ᵥ R x t) i) hcov_t
    simpa only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply] using hmul

private lemma mixed_partial_comm_complex (f fx ft : ℝ → ℝ → ℂ) {x t : ℝ} {fxt ftx : ℂ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t))
    (hfx : ∀ᶠ p : ℝ × ℝ in nhds (x, t), HasDerivAt (fun y ↦ f y p.2) (fx p.1 p.2) p.1)
    (hft : ∀ᶠ p : ℝ × ℝ in nhds (x, t), HasDerivAt (fun s ↦ f p.1 s) (ft p.1 p.2) p.2)
    (hfxt : HasDerivAt (fun s ↦ fx x s) fxt t)
    (hftx : HasDerivAt (fun y ↦ ft y t) ftx x) : fxt = ftx := by
  let u : ℝ × ℝ → ℂ := Function.uncurry f
  have hsymm : fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hu_diff : ∀ᶠ p in nhds (x, t), DifferentiableAt ℝ u p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hdfx : ∀ᶠ p : ℝ × ℝ in nhds (x, t), fderiv ℝ u p (1, 0) = fx p.1 p.2 := by
    filter_upwards [hu_diff, hfx] with p hp hpx
    have hcurve : HasDerivAt (fun y ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.1 hcurve
    exact hcomp.unique hpx
  have hdft : ∀ᶠ p : ℝ × ℝ in nhds (x, t), fderiv ℝ u p (0, 1) = ft p.1 p.2 := by
    filter_upwards [hu_diff, hft] with p hp hpt
    have hcurve : HasDerivAt (fun s ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.2 hcurve
    exact hcomp.unique hpt
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_tend : Filter.Tendsto (fun s : ℝ ↦ (x, s)) (nhds t) (nhds (x, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx_tend : Filter.Tendsto (fun y : ℝ ↦ (y, t)) (nhds x) (nhds (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd_xt : HasDerivAt (fun s ↦ fderiv ℝ u (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)) t := by
    have hclm := (ContinuousLinearMap.apply ℝ ℂ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hclm.comp_hasDerivAt t hcurve
  have hd_tx : HasDerivAt (fun y ↦ fderiv ℝ u (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1)) x := by
    have hclm := (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun y ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hclm.comp_hasDerivAt x hcurve
  have hev_xt : (fun s ↦ fx x s) =ᶠ[nhds t] fun s ↦ fderiv ℝ u (x, s) (1, 0) :=
    (ht_tend.eventually hdfx).mono fun _ h ↦ h.symm
  have hev_tx : (fun y ↦ ft y t) =ᶠ[nhds x] fun y ↦ fderiv ℝ u (y, t) (0, 1) :=
    (hx_tend.eventually hdft).mono fun _ h ↦ h.symm
  have hfxt_eq := (hd_xt.congr_of_eventuallyEq hev_xt).unique hfxt
  have hftx_eq := (hd_tx.congr_of_eventuallyEq hev_tx).unique hftx
  exact hfxt_eq.symm.trans (hsymm.trans hftx_eq)

/-- Classical Darboux auto-Bäcklund theorem for the focusing Manakov system: if `(u, v)` solves the
Manakov system at `(x, t)`, `R₁` is a `C²` solution of the Lax pair at `λ₁` on a neighborhood of
`(x, t)` with `R₁(x, t) ≠ 0`, and `(u[1], v[1])` is regular at `(x, t)`, then `(u[1], v[1])` solves
the Manakov system at `(x, t)`. -/
theorem darboux_preserves_manakov {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R1 : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hsol : IsManakovSolutionAt u v x t)
    (hR1_c2 : ContDiffAt ℝ 2 (Function.uncurry R1) (x, t))
    (hR1_ne : R1 x t ≠ 0)
    (hLax1 : ∀ᶠ p : ℝ × ℝ in nhds (x, t),
      DifferentiableAt ℝ (fun y ↦ u y p.2) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ v y p.2) p.1 ∧
      R1 p.1 p.2 ≠ 0 ∧
      IsManakovLaxSolutionAt u v lam1 R1 p.1 p.2)
    (hreg1 : IsManakovRegularAt (darbouxFieldU u lam1 R1) (darbouxFieldV v lam1 R1) x t) :
    IsManakovSolutionAt (darbouxFieldU u lam1 R1) (darbouxFieldV v lam1 R1) x t := by
  let lam : ℂ := ((‖lam1‖ + 1 : ℝ) : ℂ)
  have hlam_norm : ‖lam‖ = ‖lam1‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlam1 : lam ≠ lam1 := by
    intro h
    rw [h] at hlam_norm
    linarith
  have hlam1b : lam ≠ star lam1 := by
    intro h
    rw [h, norm_star] at hlam_norm
    linarith
  rw [← isZeroCurvatureAt_laxUV_iff_manakov (lam := lam) hreg1]
  let u1 := darbouxFieldU u lam1 R1
  let v1 := darbouxFieldV v lam1 R1
  let T : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun y s ↦ darbouxMatrix (R1 y s) lam1 lam
  have hsol' := isManakovSolutionAt_iff.mp hsol
  have hzc0 : Matrix.IsZeroCurvatureAt (laxU u v lam) (laxV u v lam) x t :=
    (isZeroCurvatureAt_laxUV_iff_manakov (lam := lam) hsol'.1).mpr hsol
  have hT_c2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ T p.1 p.2 i j) (x, t) := by
    have hRi (k : Fin 3) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ R1 p.1 p.2 k) (x, t) :=
      (contDiffAt_pi.mp hR1_c2) k
    have hRstar (k : Fin 3) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ star (R1 p.1 p.2 k)) (x, t) :=
      Complex.conjCLE.contDiff.contDiffAt.comp (x, t) (hRi k)
    have hden : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (vecNormSq (R1 p.1 p.2) : ℂ)) (x, t) := by
      have heq : (fun p : ℝ × ℝ ↦ (vecNormSq (R1 p.1 p.2) : ℂ)) =
          fun p ↦ R1 p.1 p.2 0 * star (R1 p.1 p.2 0) +
            R1 p.1 p.2 1 * star (R1 p.1 p.2 1) + R1 p.1 p.2 2 * star (R1 p.1 p.2 2) :=
        funext fun p ↦ vecNormSq_cast_eq (R1 p.1 p.2)
      rw [heq]
      exact (((hRi 0).mul (hRstar 0)).add ((hRi 1).mul (hRstar 1))).add ((hRi 2).mul (hRstar 2))
    have hden_ne : (vecNormSq (R1 x t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (vecNormSq_pos_iff.mpr hR1_ne).ne'
    have hden_inv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (vecNormSq (R1 p.1 p.2) : ℂ)⁻¹) (x, t) :=
      hden.inv hden_ne
    intro i j
    have hPij : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ rankOneProj (R1 p.1 p.2) i j) (x, t) := by
      simpa only [rankOneProj_apply, div_eq_mul_inv] using
        ((hRi i).mul (hRstar j)).mul hden_inv
    exact contDiffAt_const.sub (contDiffAt_const.mul hPij)
  have hT_ux : ∀ᶠ p : ℝ × ℝ in nhds (x, t),
      Matrix.HasEntryDerivAt (fun y ↦ T y p.2)
        (laxU u1 v1 lam p.1 p.2 * T p.1 p.2 - T p.1 p.2 * laxU u v lam p.1 p.2) p.1 ∧
      Matrix.HasEntryDerivAt (fun s ↦ T p.1 s)
        (laxV u1 v1 lam p.1 p.2 * T p.1 p.2 - T p.1 p.2 * laxV u v lam p.1 p.2) p.2 := by
    refine hLax1.mono fun p ⟨huxp, hvxp, hnep, hLp⟩ ↦ ?_
    have hLp' := isManakovLaxSolutionAt_iff.mp hLp
    rcases darboux_covariance_space (lam := lam) hnep hLp'.1 with ⟨hTx, hcovx⟩
    rcases darboux_covariance_time (lam := lam) huxp hvxp hnep hLp with ⟨hTt, hcovt⟩
    exact ⟨hTx.congr_deriv (eq_sub_of_add_eq hcovx), hTt.congr_deriv (eq_sub_of_add_eq hcovt)⟩
  have hU0_t := hzc0.hasEntryDerivAt_time
  have hV0_x := hzc0.hasEntryDerivAt_space
  rcases isManakovRegularAt_iff.mp hreg1 with ⟨hu1x, hv1x, hu1xx, hv1xx, hu1t, hv1t⟩
  have hU1_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ laxU u1 v1 lam x s i j) t := by
    intro i j
    have hQ1t : DifferentiableAt ℝ (fun s ↦ potentialQ (u1 x s) (v1 x s) i j) t := by
      fin_cases i <;> fin_cases j <;> simp only [potentialQ_apply, Fin.isValue]
      · exact differentiableAt_const _
      · exact hu1t.fun_neg
      · exact hv1t.fun_neg
      · exact hu1t.star
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact hv1t.star
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    simp only [laxU_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiableAt_const _).add hQ1t
  have hV1_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ laxV u1 v1 lam y t i j) x := by
    intro i j
    have hQ1 : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ potentialQ (u1 y t) (v1 y t) a b) x := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp only [potentialQ_apply, Fin.isValue]
      · exact differentiableAt_const _
      · exact hu1x.fun_neg
      · exact hv1x.fun_neg
      · exact hu1x.star
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact hv1x.star
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have hQ1x : ∀ a b : Fin 3,
        DifferentiableAt ℝ (fun y ↦ potentialQ (partialX u1 y t) (partialX v1 y t) a b) x := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp only [potentialQ_apply, Fin.isValue]
      · exact differentiableAt_const _
      · exact hu1xx.fun_neg
      · exact hv1xx.fun_neg
      · exact hu1xx.star
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact hv1xx.star
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have hQ1_sq : ∀ a b : Fin 3,
        DifferentiableAt ℝ (fun y ↦ (potentialQ (u1 y t) (v1 y t) ^ 2) a b) x := by
      intro a b
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_three]
      exact (((hQ1 a 0).mul (hQ1 0 b)).add ((hQ1 a 1).mul (hQ1 1 b))).add ((hQ1 a 2).mul (hQ1 2 b))
    have hsub : ∀ a b : Fin 3,
        DifferentiableAt ℝ (fun y ↦ (potentialQ (partialX u1 y t) (partialX v1 y t) -
          potentialQ (u1 y t) (v1 y t) ^ 2) a b) x :=
      fun a b ↦ (hQ1x a b).sub (hQ1_sq a b)
    have hsig : ∀ a b : Fin 3,
        DifferentiableAt ℝ (fun y ↦ (matrixSigma3 *
          (potentialQ (partialX u1 y t) (partialX v1 y t) -
            potentialQ (u1 y t) (v1 y t) ^ 2)) a b) x := by
      intro a b
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      exact (((differentiableAt_const _).mul (hsub 0 b)).add
        ((differentiableAt_const _).mul (hsub 1 b))).add
        ((differentiableAt_const _).mul (hsub 2 b))
    simp only [laxV_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((differentiableAt_const _).add ((differentiableAt_const _).mul (hQ1 i j)))).add
      ((differentiableAt_const _).mul (hsig i j))
  have hU1_t := Matrix.hasEntryDerivAt_entrywiseDeriv hU1_diff
  have hV1_x := Matrix.hasEntryDerivAt_entrywiseDeriv hV1_diff
  have hT_pt := hT_ux.self_of_nhds
  let U1t := Matrix.entrywiseDeriv (fun s ↦ laxU u1 v1 lam x s) t
  let V1x := Matrix.entrywiseDeriv (fun y ↦ laxV u1 v1 lam y t) x
  let U0t := Matrix.entrywiseDeriv (fun s ↦ laxU u v lam x s) t
  let V0x := Matrix.entrywiseDeriv (fun y ↦ laxV u v lam y t) x
  let dTx := fun y s ↦ laxU u1 v1 lam y s * T y s - T y s * laxU u v lam y s
  let dTt := fun y s ↦ laxV u1 v1 lam y s * T y s - T y s * laxV u v lam y s
  have hd_Txt : Matrix.HasEntryDerivAt (fun s ↦ dTx x s)
      ((U1t * T x t + laxU u1 v1 lam x t * dTt x t) - (dTt x t * laxU u v lam x t + T x t * U0t))
      t :=
    (hU1_t.mul hT_pt.2).sub (hT_pt.2.mul hU0_t)
  have hd_Ttx : Matrix.HasEntryDerivAt (fun y ↦ dTt y t)
      ((V1x * T x t + laxV u1 v1 lam x t * dTx x t) - (dTx x t * laxV u v lam x t + T x t * V0x))
      x :=
    (hV1_x.mul hT_pt.1).sub (hT_pt.1.mul hV0_x)
  have hcomm_mat :
      ((U1t * T x t + laxU u1 v1 lam x t * dTt x t) -
        (dTt x t * laxU u v lam x t + T x t * U0t)) =
      ((V1x * T x t + laxV u1 v1 lam x t * dTx x t) -
        (dTx x t * laxV u v lam x t + T x t * V0x)) := by
    ext i j
    exact mixed_partial_comm_complex (fun y s ↦ T y s i j) (fun y s ↦ dTx y s i j)
      (fun y s ↦ dTt y s i j) (hT_c2 i j)
      (hT_ux.mono fun p hp ↦ hp.1.apply i j)
      (hT_ux.mono fun p hp ↦ hp.2.apply i j)
      (hd_Txt.apply i j) (hd_Ttx.apply i j)
  have hzc0_eq : U0t + Matrix.adCommutator (laxU u v lam x t) (laxV u v lam x t) - V0x = 0 :=
    sub_eq_zero.mpr hzc0.eq
  have halg_comm :
      (U1t + Matrix.adCommutator (laxU u1 v1 lam x t) (laxV u1 v1 lam x t) - V1x) * T x t -
        T x t * (U0t + Matrix.adCommutator (laxU u v lam x t) (laxV u v lam x t) - V0x) =
      ((U1t * T x t + laxU u1 v1 lam x t * dTt x t) -
        (dTt x t * laxU u v lam x t + T x t * U0t)) -
      ((V1x * T x t + laxV u1 v1 lam x t * dTx x t) -
        (dTx x t * laxV u v lam x t + T x t * V0x)) := by
    ext i j
    simp only [dTx, dTt, Matrix.sub_apply, Matrix.add_apply, Matrix.adCommutator_apply,
      Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [hcomm_mat, sub_self, hzc0_eq, Matrix.mul_zero, sub_zero] at halg_comm
  rcases isUnit_darbouxMatrix (R := R1 x t) hlam1 hlam1b with ⟨uT, huT⟩
  have hT_eq : T x t = ↑uT := huT.symm
  have hzero : U1t + Matrix.adCommutator (laxU u1 v1 lam x t) (laxV u1 v1 lam x t) - V1x = 0 := by
    calc
      U1t + Matrix.adCommutator (laxU u1 v1 lam x t) (laxV u1 v1 lam x t) - V1x =
          (U1t + Matrix.adCommutator (laxU u1 v1 lam x t) (laxV u1 v1 lam x t) - V1x) *
            (↑uT * ↑uT⁻¹) := by
        rw [Units.mul_inv, Matrix.mul_one]
      _ = ((U1t + Matrix.adCommutator (laxU u1 v1 lam x t) (laxV u1 v1 lam x t) - V1x) * T x t) *
            ↑uT⁻¹ := by
        rw [hT_eq, Matrix.mul_assoc]
      _ = 0 := by rw [halg_comm, Matrix.zero_mul]
  exact Matrix.isZeroCurvatureAt_of_hasEntryDerivAt hU1_t hV1_x (sub_eq_zero.mp hzero)

/-! ### N-Step Iterated Classical Darboux Transformation (Equations (9)–(11)) -/

/-- Recursive `N`-step classical Darboux state `(u[N], v[N], M[N](λ))` generated by `N` basic Lax
solutions `R_seq k` at spectral parameters `lam_seq k` (Section 2, Equations (9)–(11)):
at step `0`, `(u[0], v[0], I)`; at step `k + 1`, `R_{k+1}[k] = M[k](λ_{k+1}) R_{k+1}` dresses
`(u[k], v[k])` to `(u[k+1], v[k+1])` and multiplies `M[k](λ)` on the left by `T[k+1](λ)`. -/
@[expose] noncomputable def iteratedClassicalDarboux (u0 v0 : ℝ → ℝ → ℂ)
    (lam_seq : ℕ → ℂ) (R_seq : ℕ → ℝ → ℝ → Fin 3 → ℂ) :
    ℕ → (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) × (ℂ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ)
  | 0 => (u0, v0, fun _ _ _ ↦ 1)
  | k + 1 =>
    let prev := iteratedClassicalDarboux u0 v0 lam_seq R_seq k
    let uk := prev.1
    let vk := prev.2.1
    let Mk := prev.2.2
    let Rk_dressed : ℝ → ℝ → Fin 3 → ℂ := fun x t ↦ Mk (lam_seq k) x t *ᵥ R_seq k x t
    (darbouxFieldU uk (lam_seq k) Rk_dressed,
      darbouxFieldV vk (lam_seq k) Rk_dressed,
      fun lam x t ↦ darbouxMatrix (Rk_dressed x t) (lam_seq k) lam * Mk lam x t)

/-- Base step `N = 0` of `iteratedClassicalDarboux`. -/
@[simp]
theorem iteratedClassicalDarboux_zero (u0 v0 : ℝ → ℝ → ℂ)
    (lam_seq : ℕ → ℂ) (R_seq : ℕ → ℝ → ℝ → Fin 3 → ℂ) :
    iteratedClassicalDarboux u0 v0 lam_seq R_seq 0 = (u0, v0, fun _ _ _ ↦ 1) := rfl

/-- Inductive `N`-step Lax covariance theorem for `iteratedClassicalDarboux` (Equations (9)–(11)):
if `R_seq j` solves the seed Lax pair at `lam_seq j` for all `j < N`, `(u[j], v[j])` is spatially
differentiable at `(x, t)` and the dressed seed `R_j[j-1](x, t)` is nonzero at each step `j < N`,
then for every seed Lax solution `R` at `λ`, `R[N] = M[N](λ) R` solves the Lax pair for
`(u[N], v[N])` at `(x, t)`. -/
theorem iteratedClassicalDarboux_lax_solution {u0 v0 : ℝ → ℝ → ℂ}
    {lam_seq : ℕ → ℂ} {R_seq : ℕ → ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ} :
    ∀ N : ℕ,
      (∀ j < N, IsManakovLaxSolutionAt u0 v0 (lam_seq j) (R_seq j) x t) →
      (∀ j < N,
        let st := iteratedClassicalDarboux u0 v0 lam_seq R_seq j
        DifferentiableAt ℝ (fun y ↦ st.1 y t) x ∧
        DifferentiableAt ℝ (fun y ↦ st.2.1 y t) x ∧
        st.2.2 (lam_seq j) x t *ᵥ R_seq j x t ≠ 0) →
      ∀ {lam : ℂ} {R : ℝ → ℝ → Fin 3 → ℂ},
        IsManakovLaxSolutionAt u0 v0 lam R x t →
        let stN := iteratedClassicalDarboux u0 v0 lam_seq R_seq N
        IsManakovLaxSolutionAt stN.1 stN.2.1 lam (fun y s ↦ stN.2.2 lam y s *ᵥ R y s) x t
  | 0, _, _, _, R, hR => by
    simpa [iteratedClassicalDarboux] using hR
  | N + 1, hSeed, hStep, lam, R, hR => by
    have hSeedN : ∀ j < N, IsManakovLaxSolutionAt u0 v0 (lam_seq j) (R_seq j) x t :=
      fun j hj ↦ hSeed j (Nat.lt_succ_of_lt hj)
    have hStepN : ∀ j < N,
        let st := iteratedClassicalDarboux u0 v0 lam_seq R_seq j
        DifferentiableAt ℝ (fun y ↦ st.1 y t) x ∧
        DifferentiableAt ℝ (fun y ↦ st.2.1 y t) x ∧
        st.2.2 (lam_seq j) x t *ᵥ R_seq j x t ≠ 0 :=
      fun j hj ↦ hStep j (Nat.lt_succ_of_lt hj)
    have ih_R := iteratedClassicalDarboux_lax_solution N hSeedN hStepN hR
    have ih_RN := iteratedClassicalDarboux_lax_solution N hSeedN hStepN
      (hSeed N (Nat.lt_succ_self N))
    rcases hStep N (Nat.lt_succ_self N) with ⟨hux, hvx, hne⟩
    have hstep := darboux_lax_solution hux hvx hne ih_RN ih_R
    simpa only [iteratedClassicalDarboux, Matrix.mulVec_mulVec] using hstep

end Papers.arxiv_1605_06132
