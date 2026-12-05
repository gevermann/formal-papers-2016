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

public import Papers.arxiv_1605_06132.ManakovLax

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Darboux Matrix and Algebraic Covariance Identities

Formalizes the `3 × 3` Darboux matrix `T[1](λ) = λ I - H[0] Λ₁ H[0]⁻¹`, its rank-1 Hermitian
projector representation `T[1](λ) = (λ - λ₁*) I - (λ₁ - λ₁*) P`, invertibility away from
`{λ₁, λ₁*}`, the one-step potential update formulas for `(u[1], v[1])`, and the pure algebraic
covariance identities underlying spatial and temporal Darboux covariance.

## Main declarations

- `Papers.arxiv_1605_06132.vecNormSq`, `Papers.arxiv_1605_06132.rankOneProj`,
  `Papers.arxiv_1605_06132.rankOneProj_trace_eq_one`,
  `Papers.arxiv_1605_06132.rankOneProj_mul_self`
- `Papers.arxiv_1605_06132.darbouxH`, `Papers.arxiv_1605_06132.darbouxLambda`,
  `Papers.arxiv_1605_06132.darbouxMatrix`, `Papers.arxiv_1605_06132.darbouxMatrixAtBase`
- `Papers.arxiv_1605_06132.det_darbouxH`,
  `Papers.arxiv_1605_06132.darbouxH_conj_darbouxLambda`,
  `Papers.arxiv_1605_06132.darbouxMatrix_eq_H`,
  `Papers.arxiv_1605_06132.darbouxMatrix_add_eps`,
  `Papers.arxiv_1605_06132.darbouxMatrixAtBase_mulVec_self`,
  `Papers.arxiv_1605_06132.isUnit_darbouxMatrix`
- `Papers.arxiv_1605_06132.darbouxStepU`, `Papers.arxiv_1605_06132.darbouxStepV`,
  `Papers.arxiv_1605_06132.darbouxFieldU`, `Papers.arxiv_1605_06132.darbouxFieldV`,
  `Papers.arxiv_1605_06132.potentialQ_darbouxStep`
- `Papers.arxiv_1605_06132.algebraic_darboux_x`, `Papers.arxiv_1605_06132.algebraic_darboux_t`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 2 (Equations (5)–(11)).

## Formalization notes

1. In Equations (5), (14), (18), (22), and (26), the spectral parameter in `T[k](λ)` is printed as
   `λ₁ I - H Λ_k H⁻¹` (whereas Equation (9) prints `λ I - H Λ_k H⁻¹`): for a general Lax
   eigenfunction `R(λ)` at spectral parameter `λ`, the Darboux matrix is
   `T(λ) = λ I - H Λ₁ H⁻¹`, while `T₁ = T(λ₁) = λ₁ I - H Λ₁ H⁻¹` is its evaluation at `λ = λ₁`.
2. In Equations (6)–(7), (10)–(11), (15)–(16), (19)–(20), (23)–(24), and (27)–(28), the coupling
   prefactor is printed as `2 i (λ - λ*)`. Because `E = diag(-2i, i, i)` has eigenvalue gap
   `-2i - i = -3i` (unlike `diag(-i, i, i)` which has gap `-2i`), exact spatial and temporal
   Darboux covariance requires `3 i (λ₁ - λ₁*)`. See `README.md` (`## Formalization Notes`) and
   the counterexample in `Errata.lean`.
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

/-! ### Rank-1 Projector and Classical Darboux Matrix -/

/-- Squared Euclidean norm `|r|² + |s|² + |w|²` of a complex `3`-vector `R = (r, s, w)ᵀ`. -/
@[expose] noncomputable def vecNormSq (R : Fin 3 → ℂ) : ℝ :=
  ‖R 0‖ ^ 2 + ‖R 1‖ ^ 2 + ‖R 2‖ ^ 2

/-- Definitional expansion of `vecNormSq`. -/
theorem vecNormSq_def (R : Fin 3 → ℂ) :
    vecNormSq R = ‖R 0‖ ^ 2 + ‖R 1‖ ^ 2 + ‖R 2‖ ^ 2 := rfl

/-- `vecNormSq R` is nonnegative for every `R : Fin 3 → ℂ`. -/
theorem vecNormSq_nonneg (R : Fin 3 → ℂ) : 0 ≤ vecNormSq R := by
  rw [vecNormSq_def]
  positivity

/-- `vecNormSq R` is strictly positive if and only if `R ≠ 0`. -/
theorem vecNormSq_pos_iff {R : Fin 3 → ℂ} : 0 < vecNormSq R ↔ R ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    simp [vecNormSq_def] at h
  · intro hne
    by_contra hle
    push Not at hle
    have h0 : vecNormSq R = 0 := le_antisymm hle (vecNormSq_nonneg R)
    have hr0 : ‖R 0‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖R 0‖, sq_nonneg ‖R 1‖, sq_nonneg ‖R 2‖, vecNormSq_def R]
    have hr1 : ‖R 1‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖R 0‖, sq_nonneg ‖R 1‖, sq_nonneg ‖R 2‖, vecNormSq_def R]
    have hr2 : ‖R 2‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖R 0‖, sq_nonneg ‖R 1‖, sq_nonneg ‖R 2‖, vecNormSq_def R]
    apply hne
    ext i
    fin_cases i
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr2)

/-- Complex cast expansion `(vecNormSq R : ℂ) = R₀ R₀* + R₁ R₁* + R₂ R₂*`. -/
theorem vecNormSq_cast_eq (R : Fin 3 → ℂ) :
    (vecNormSq R : ℂ) = R 0 * star (R 0) + R 1 * star (R 1) + R 2 * star (R 2) := by
  have h (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm
  simp only [vecNormSq_def, Complex.ofReal_add, h]

/-- Rank-1 Hermitian orthogonal projector `P(R) = (R R†) / (|R₀|² + |R₁|² + |R₂|²)` onto `ℂ · R`. -/
@[expose] noncomputable def rankOneProj (R : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (R i * star (R j)) / (vecNormSq R : ℂ)

/-- Entry evaluation of `rankOneProj`. -/
@[simp, grind =]
theorem rankOneProj_apply (R : Fin 3 → ℂ) (i j : Fin 3) :
    rankOneProj R i j = (R i * star (R j)) / (vecNormSq R : ℂ) := rfl

/-- Trace `Tr(P(R)) = 1` of the rank-1 projector `rankOneProj R` whenever `R ≠ 0`. -/
theorem rankOneProj_trace_eq_one {R : Fin 3 → ℂ} (hR : R ≠ 0) :
    Matrix.trace (rankOneProj R) = 1 := by
  have hpos : 0 < vecNormSq R := vecNormSq_pos_iff.mpr hR
  have hne : (vecNormSq R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rankOneProj_apply]
  rw [← add_div, ← add_div, ← vecNormSq_cast_eq R, div_self hne]

/-- Idempotence `P(R)² = P(R)` of `rankOneProj R` for all `R : Fin 3 → ℂ`. -/
theorem rankOneProj_mul_self (R : Fin 3 → ℂ) :
    rankOneProj R * rankOneProj R = rankOneProj R := by
  by_cases hR : R = 0
  · subst hR
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · have hpos : 0 < vecNormSq R := vecNormSq_pos_iff.mpr hR
    have hne : (vecNormSq R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hsum := vecNormSq_cast_eq R
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rankOneProj_apply]
    have hnum :
        R i * star (R 0) / ↑(vecNormSq R) * (R 0 * star (R j) / ↑(vecNormSq R)) +
          R i * star (R 1) / ↑(vecNormSq R) * (R 1 * star (R j) / ↑(vecNormSq R)) +
          R i * star (R 2) / ↑(vecNormSq R) * (R 2 * star (R j) / ↑(vecNormSq R)) =
        (R i * star (R j) * (R 0 * star (R 0) + R 1 * star (R 1) + R 2 * star (R 2))) /
          (↑(vecNormSq R) * ↑(vecNormSq R)) := by
      ring
    rw [hnum, ← hsum, mul_div_mul_right _ _ hne]

/-- Auxiliary `3 × 3` matrix `H(R)` from Section 2 (Equations (5), (9), (14), (18), (22), (26)):
`[[r, s*, w*], [s, -r*, 0], [w, 0, -r*]]`. -/
@[expose] def darbouxH (R : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then R 0 else if j = 1 then star (R 1) else star (R 2)
    else if i = 1 then
      if j = 0 then R 1 else if j = 1 then -star (R 0) else 0
    else
      if j = 0 then R 2 else if j = 2 then -star (R 0) else 0

/-- Entry evaluation of `darbouxH`. -/
@[simp, grind =]
theorem darbouxH_apply (R : Fin 3 → ℂ) (i j : Fin 3) :
    darbouxH R i j =
      if i = 0 then
        if j = 0 then R 0 else if j = 1 then star (R 1) else star (R 2)
      else if i = 1 then
        if j = 0 then R 1 else if j = 1 then -star (R 0) else 0
      else
        if j = 0 then R 2 else if j = 2 then -star (R 0) else 0 := rfl

/-- Diagonal spectral eigenvalue matrix `Λ(λ₁) = diag(λ₁, λ₁*, λ₁*)` from Section 2. -/
@[expose] def darbouxLambda (lam1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = 0 then lam1 else star lam1
    else 0

/-- Entry evaluation of `darbouxLambda`. -/
@[simp, grind =]
theorem darbouxLambda_apply (lam1 : ℂ) (i j : Fin 3) :
    darbouxLambda lam1 i j =
      if i = j then
        if i = 0 then lam1 else star lam1
      else 0 := rfl

/-- Explicit determinant formula `det H(R) = r* (|r|² + |s|² + |w|²)`. -/
theorem det_darbouxH (R : Fin 3 → ℂ) :
    (darbouxH R).det = star (R 0) * (vecNormSq R : ℂ) := by
  rw [Matrix.det_fin_three, vecNormSq_cast_eq]
  simp
  ring

/-- Whenever `R 0 ≠ 0`, `H(R) Λ(λ₁) H(R)⁻¹` equals `λ₁* I + (λ₁ - λ₁*) P(R)` everywhere
(removing the apparent `r₁ = 0` coordinate singularity of `H(R)`). -/
theorem darbouxH_conj_darbouxLambda {R : Fin 3 → ℂ} (hr0 : R 0 ≠ 0) (lam1 : ℂ) :
    darbouxH R * darbouxLambda lam1 * (darbouxH R)⁻¹ =
      star lam1 • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (lam1 - star lam1) • rankOneProj R := by
  have hR : R ≠ 0 := fun h ↦ hr0 (by simp [h])
  have hnorm_ne : (vecNormSq R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (vecNormSq_pos_iff.mpr hR).ne'
  have hdet_ne : (darbouxH R).det ≠ 0 := by
    rw [det_darbouxH]
    exact mul_ne_zero (star_ne_zero.mpr hr0) hnorm_ne
  have hunit : IsUnit (darbouxH R).det := isUnit_iff_ne_zero.mpr hdet_ne
  suffices hmul :
      darbouxH R * darbouxLambda lam1 =
        (star lam1 • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (lam1 - star lam1) • rankOneProj R) *
          darbouxH R by
    calc
      darbouxH R * darbouxLambda lam1 * (darbouxH R)⁻¹ =
          (star lam1 • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (lam1 - star lam1) • rankOneProj R) *
            (darbouxH R * (darbouxH R)⁻¹) := by
        rw [← Matrix.mul_assoc, ← hmul]
      _ = star lam1 • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (lam1 - star lam1) • rankOneProj R := by
        rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  have hsum := vecNormSq_cast_eq R
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hnorm_ne] <;>
    simp only [Complex.star_def] at hsum ⊢ <;>
    rw [hsum] <;>
    ring

/-- Darboux dressing matrix `T(R, λ₁; λ) = (λ - λ₁*) I - (λ₁ - λ₁*) P(R)`.
By `darbouxMatrix_eq_H`, this coincides with `λ I - H(R) Λ(λ₁) H(R)⁻¹` whenever `R 0 ≠ 0`,
and extends smoothly across zeros of `R 0` wherever `R ≠ 0`. -/
@[expose] noncomputable def darbouxMatrix (R : Fin 3 → ℂ) (lam1 lam : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (lam - star lam1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
    (lam1 - star lam1) • rankOneProj R

/-- Definitional expansion of `darbouxMatrix`. -/
theorem darbouxMatrix_def (R : Fin 3 → ℂ) (lam1 lam : ℂ) :
    darbouxMatrix R lam1 lam =
      (lam - star lam1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (lam1 - star lam1) • rankOneProj R := rfl

/-- Equivalence of the projector form of `darbouxMatrix` and the paper's `H Λ₁ H⁻¹` formula
`λ I - H(R) Λ(λ₁) H(R)⁻¹` whenever `R 0 ≠ 0`. -/
theorem darbouxMatrix_eq_H {R : Fin 3 → ℂ} (hr0 : R 0 ≠ 0) (lam1 lam : ℂ) :
    lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - darbouxH R * darbouxLambda lam1 * (darbouxH R)⁻¹ =
      darbouxMatrix R lam1 lam := by
  rw [darbouxH_conj_darbouxLambda hr0 lam1, darbouxMatrix_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Base-point Darboux matrix `T₁ = T(R, λ₁; λ₁) = (λ₁ - λ₁*) (I - P(R))` used in the
generalized Darboux limit formulas `T(λ₁ + ε) = ε I + T₁`. -/
@[expose] noncomputable def darbouxMatrixAtBase (R : Fin 3 → ℂ) (lam1 : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  darbouxMatrix R lam1 lam1

/-- Definitional expansion of `darbouxMatrixAtBase`. -/
theorem darbouxMatrixAtBase_def (R : Fin 3 → ℂ) (lam1 : ℂ) :
    darbouxMatrixAtBase R lam1 = darbouxMatrix R lam1 lam1 := rfl

/-- Linear decomposition `T(R, λ₁; λ₁ + ε) = ε I + T₁` (Section 2, Equations (17) and (21)). -/
theorem darbouxMatrix_add_eps (R : Fin 3 → ℂ) (lam1 eps : ℂ) :
    darbouxMatrix R lam1 (lam1 + eps) =
      eps • (1 : Matrix (Fin 3) (Fin 3) ℂ) + darbouxMatrixAtBase R lam1 := by
  ext i j
  simp only [darbouxMatrixAtBase, darbouxMatrix_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Kernel property `T₁ R = 0` at the base spectral parameter `λ = λ₁` for any `R ≠ 0`. -/
theorem darbouxMatrixAtBase_mulVec_self {R : Fin 3 → ℂ} (hR : R ≠ 0) (lam1 : ℂ) :
    darbouxMatrixAtBase R lam1 *ᵥ R = 0 := by
  have hnorm_ne : (vecNormSq R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (vecNormSq_pos_iff.mpr hR).ne'
  have hsum := vecNormSq_cast_eq R
  ext i
  fin_cases i <;>
    simp [darbouxMatrixAtBase, darbouxMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    field_simp [hnorm_ne] <;>
    simp only [Complex.star_def] at hsum ⊢ <;>
    rw [hsum] <;>
    ring

/-- Invertibility of `darbouxMatrix R lam1 lam` whenever `lam ≠ lam1` and `lam ≠ star lam1`:
the inverse is explicitly `(λ - λ₁*)⁻¹ I + ((λ₁ - λ₁*) / ((λ - λ₁*)(λ - λ₁))) P(R)`. -/
theorem isUnit_darbouxMatrix {R : Fin 3 → ℂ} {lam1 lam : ℂ}
    (hlam1 : lam ≠ lam1) (hlam1b : lam ≠ star lam1) :
    IsUnit (darbouxMatrix R lam1 lam) := by
  have ha : lam - star lam1 ≠ 0 := sub_ne_zero.mpr hlam1b
  have hab : lam - lam1 ≠ 0 := sub_ne_zero.mpr hlam1
  set a : ℂ := lam - star lam1
  set mu : ℂ := lam1 - star lam1
  set c : ℂ := mu / (a * (lam - lam1))
  let Tinv : Matrix (Fin 3) (Fin 3) ℂ :=
    a⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ) + c • rankOneProj R
  have hP := rankOneProj_mul_self R
  have hzero1 : a * c - mu * a⁻¹ - mu * c = 0 := by
    simp only [c, a, mu]
    field_simp [ha, hab]
    ring
  have hzero2 : c * a - a⁻¹ * mu - c * mu = 0 := by
    simp only [c, a, mu]
    field_simp [ha, hab]
    ring
  have hmul1 : darbouxMatrix R lam1 lam * Tinv = 1 := by
    have hcalc :
        darbouxMatrix R lam1 lam * Tinv =
          (a * a⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            ((a * c - mu * a⁻¹) • rankOneProj R -
              (mu * c) • (rankOneProj R * rankOneProj R)) := by
      rw [darbouxMatrix_def]
      simp only [Tinv, a, mu, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcalc, hP, mul_inv_cancel₀ ha, one_smul, ← sub_smul, hzero1, zero_smul, add_zero]
  have hmul2 : Tinv * darbouxMatrix R lam1 lam = 1 := by
    have hcalc :
        Tinv * darbouxMatrix R lam1 lam =
          (a⁻¹ * a) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            ((c * a - a⁻¹ * mu) • rankOneProj R -
              (c * mu) • (rankOneProj R * rankOneProj R)) := by
      rw [darbouxMatrix_def]
      simp only [Tinv, a, mu, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcalc, hP, inv_mul_cancel₀ ha, one_smul, ← sub_smul, hzero2, zero_smul, add_zero]
  exact ⟨⟨darbouxMatrix R lam1 lam, Tinv, hmul1, hmul2⟩, rfl⟩

/-! ### Potential Update Formulas and Algebraic Covariance Identities -/

/-- One-step Darboux potential update for `u`:
`u[1] = u[0] + 3 i (λ₁ - λ₁*) r₁ s₁* / (|r₁|² + |s₁|² + |w₁|²)`. -/
@[expose] noncomputable def darbouxStepU (u : ℂ) (lam1 : ℂ) (R : Fin 3 → ℂ) : ℂ :=
  u + 3 * I * (lam1 - star lam1) * (R 0 * star (R 1) / (vecNormSq R : ℂ))

/-- Definitional expansion of `darbouxStepU`. -/
theorem darbouxStepU_def (u : ℂ) (lam1 : ℂ) (R : Fin 3 → ℂ) :
    darbouxStepU u lam1 R =
      u + 3 * I * (lam1 - star lam1) * (R 0 * star (R 1) / (vecNormSq R : ℂ)) := rfl

/-- One-step Darboux potential update for `v`:
`v[1] = v[0] + 3 i (λ₁ - λ₁*) r₁ w₁* / (|r₁|² + |s₁|² + |w₁|²)`. -/
@[expose] noncomputable def darbouxStepV (v : ℂ) (lam1 : ℂ) (R : Fin 3 → ℂ) : ℂ :=
  v + 3 * I * (lam1 - star lam1) * (R 0 * star (R 2) / (vecNormSq R : ℂ))

/-- Definitional expansion of `darbouxStepV`. -/
theorem darbouxStepV_def (v : ℂ) (lam1 : ℂ) (R : Fin 3 → ℂ) :
    darbouxStepV v lam1 R =
      v + 3 * I * (lam1 - star lam1) * (R 0 * star (R 2) / (vecNormSq R : ℂ)) := rfl

/-- Dressed field `u[1](x, t)` obtained from seed `u` and Lax eigenfunction `R₁` at `λ₁`. -/
@[expose] noncomputable def darbouxFieldU (u : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R1 : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) : ℂ :=
  darbouxStepU (u x t) lam1 (R1 x t)

/-- Definitional expansion of `darbouxFieldU`. -/
theorem darbouxFieldU_def (u : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R1 : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) :
    darbouxFieldU u lam1 R1 x t = darbouxStepU (u x t) lam1 (R1 x t) := rfl

/-- Dressed field `v[1](x, t)` obtained from seed `v` and Lax eigenfunction `R₁` at `λ₁`. -/
@[expose] noncomputable def darbouxFieldV (v : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R1 : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) : ℂ :=
  darbouxStepV (v x t) lam1 (R1 x t)

/-- Definitional expansion of `darbouxFieldV`. -/
theorem darbouxFieldV_def (v : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R1 : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) :
    darbouxFieldV v lam1 R1 x t = darbouxStepV (v x t) lam1 (R1 x t) := rfl

/-- Commutator identity expressing the dressed potential matrix `Q(u[1], v[1])` directly in terms
of the rank-1 projector `P(R)`:
`Q(u[1], v[1]) = Q(u, v) + (λ₁ - λ₁*) (E P(R) - P(R) E)`. -/
theorem potentialQ_darbouxStep (u v lam1 : ℂ) (R : Fin 3 → ℂ) :
    potentialQ (darbouxStepU u lam1 R) (darbouxStepV v lam1 R) =
      potentialQ u v +
        (lam1 - star lam1) • (matrixE * rankOneProj R - rankOneProj R * matrixE) := by
  have hEP : ∀ i j : Fin 3, (matrixE * rankOneProj R) i j = matrixE i i * rankOneProj R i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matrixE_apply]
  have hPE : ∀ i j : Fin 3, (rankOneProj R * matrixE) i j = rankOneProj R i j * matrixE j j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matrixE_apply]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hEP, hPE]
  fin_cases i <;> fin_cases j <;>
    simp only [darbouxStepU, darbouxStepV, rankOneProj_apply, potentialQ_apply, matrixE_apply,
      ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      one_ne_zero, star_add, star_mul, star_sub, star_ofNat,
      Complex.star_def, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply, div_eq_mul_inv] <;>
    ring

private lemma matrixSigma3_sq :
    matrixSigma3 * matrixSigma3 = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matrixE_comm_sub (A : Matrix (Fin 3) (Fin 3) ℂ) :
    matrixE * A - A * matrixE =
      (-3 / 2 * I : ℂ) • (matrixSigma3 * A - A * matrixSigma3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, matrixE_apply, matrixSigma3_apply,
      ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      one_ne_zero] <;>
    ring

/-- Algebraic Riccati covariance identity for the spatial AKNS operator `U(λ) = λ E + Q`
for any idempotent `3 × 3` matrix `P² = P`. -/
theorem algebraic_darboux_x {E Q P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P)
    (lam lam1 lam1b : ℂ) :
    -((lam1 - lam1b) •
        ((lam1 • E + Q) * P - P * (lam1b • E + Q) -
          P * ((lam1 • E + Q) - (lam1b • E + Q)) * P)) +
      ((lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (lam1 - lam1b) • P) *
        (lam • E + Q) -
      (lam • E + (Q + (lam1 - lam1b) • (E * P - P * E))) *
        ((lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (lam1 - lam1b) • P) = 0 := by
  have hcalc :
      -((lam1 - lam1b) •
          ((lam1 • E + Q) * P - P * (lam1b • E + Q) -
            P * ((lam1 • E + Q) - (lam1b • E + Q)) * P)) +
        ((lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (lam1 - lam1b) • P) *
          (lam • E + Q) -
        (lam • E + (Q + (lam1 - lam1b) • (E * P - P * E))) *
          ((lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (lam1 - lam1b) • P) =
      ((lam1 - lam1b) ^ 2) • (E * (P * P - P)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcalc, hP, sub_self, Matrix.mul_zero, smul_zero]

private lemma algebraic_darboux_v2 {E Q P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P)
    (lam lam1 lam1b : ℂ) :
    let mu := lam1 - lam1b
    let U := fun l : ℂ ↦ l • E + Q
    let V2 := fun l : ℂ ↦ ((3 / 2 : ℂ) * l ^ 2) • E + ((3 / 2 : ℂ) * l) • Q
    let Px := U lam1 * P - P * U lam1b - P * (U lam1 - U lam1b) * P
    let Pt2 := V2 lam1 * P - P * V2 lam1b - P * (V2 lam1 - V2 lam1b) * P
    let V2_1 := ((3 / 2 : ℂ) * lam ^ 2) • E +
      ((3 / 2 : ℂ) * lam) • (Q + mu • (E * P - P * E))
    let T := (lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - mu • P
    (-(mu • Pt2) + T * V2 lam - V2_1 * T - ((3 / 2 : ℂ) * mu) • (Px * T)) = 0 := by
  dsimp only
  set mu := lam1 - lam1b
  set U := fun l : ℂ ↦ l • E + Q
  set V2 := fun l : ℂ ↦ ((3 / 2 : ℂ) * l ^ 2) • E + ((3 / 2 : ℂ) * l) • Q
  set Px := U lam1 * P - P * U lam1b - P * (U lam1 - U lam1b) * P
  set Pt2 := V2 lam1 * P - P * V2 lam1b - P * (V2 lam1 - V2 lam1b) * P
  set V2_1 := ((3 / 2 : ℂ) * lam ^ 2) • E +
    ((3 / 2 : ℂ) * lam) • (Q + mu • (E * P - P * E))
  set T := (lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - mu • P
  have hcalc :
      -(mu • Pt2) + T * V2 lam - V2_1 * T - ((3 / 2 : ℂ) * mu) • (Px * T) =
        ((3 / 2 : ℂ) * (lam + lam1) * mu ^ 2) • (E * (P * P - P)) -
          ((3 / 2 : ℂ) * mu ^ 3) • (P * E * (P * P - P)) +
          ((3 / 2 : ℂ) * mu ^ 2) • (Q * (P * P - P)) := by
    simp only [T, V2_1, Pt2, Px, V2, U, mu, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcalc, hP, sub_self, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, smul_zero, smul_zero,
    smul_zero, sub_zero, add_zero]

private lemma matrixSigma3_comm_E : matrixSigma3 * matrixE = matrixE * matrixSigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma potentialQ_mul_sigma3 (u v : ℂ) :
    potentialQ u v * matrixSigma3 = -(matrixSigma3 * potentialQ u v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma algebraic_darboux_v0 {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P)
    (u v ux vx lam1 lam1b : ℂ) :
    let Q := potentialQ u v
    let Qx := potentialQ ux vx
    let mu := lam1 - lam1b
    let Px := (lam1 • matrixE + Q) * P - P * (lam1b • matrixE + Q) -
      P * ((lam1 • matrixE + Q) - (lam1b • matrixE + Q)) * P
    let Q1 := Q + mu • (matrixE * P - P * matrixE)
    let Q1x := Qx + mu • (matrixE * Px - Px * matrixE)
    ((I / 2 : ℂ) • (matrixSigma3 * (Q1x - Q1 ^ 2)) -
      (I / 2 : ℂ) • (matrixSigma3 * (Qx - Q ^ 2)) = ((3 / 2 : ℂ) * mu) • Px) := by
  dsimp only
  set Q := potentialQ u v
  set Qx := potentialQ ux vx
  set mu := lam1 - lam1b
  set Px := (lam1 • matrixE + Q) * P - P * (lam1b • matrixE + Q) -
    P * ((lam1 • matrixE + Q) - (lam1b • matrixE + Q)) * P
  set Q1 := Q + mu • (matrixE * P - P * matrixE)
  set Q1x := Qx + mu • (matrixE * Px - Px * matrixE)
  have hQ1x_sub : Q1x - Qx = (-3 / 2 * I * mu : ℂ) • (matrixSigma3 * Px - Px * matrixSigma3) := by
    rw [show Q1x - Qx = mu • (matrixE * Px - Px * matrixE) from add_sub_cancel_left _ _,
      matrixE_comm_sub, smul_smul]
    congr 1
    ring
  have hQ1_eq : Q1 = Q + (-3 / 2 * I * mu : ℂ) • (matrixSigma3 * P - P * matrixSigma3) := by
    simp only [Q1, matrixE_comm_sub, smul_smul]
    congr 2
    ring
  have hs_Q1x :
      (I / 2 : ℂ) • (matrixSigma3 * (Q1x - Qx)) - ((3 / 2 : ℂ) * mu) • Px =
        (-(3 / 4 : ℂ) * mu) • (Px + matrixSigma3 * Px * matrixSigma3) := by
    rw [hQ1x_sub, Matrix.mul_smul, smul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, matrixSigma3_sq,
      Matrix.one_mul]
    have hc : (I / 2 : ℂ) * (-3 / 2 * I * mu) = (3 / 4 : ℂ) * mu := by
      calc
        (I / 2 : ℂ) * (-3 / 2 * I * mu) = (-3 / 4 : ℂ) * (I ^ 2) * mu := by ring
        _ = (3 / 4 : ℂ) * mu := by rw [Complex.I_sq]; ring
    rw [hc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  set S := matrixSigma3
  have hSE : S * matrixE = matrixE * S := matrixSigma3_comm_E
  have hSQ : S * Q = -(Q * S) := by
    dsimp [S, Q]; rw [potentialQ_mul_sigma3, neg_neg]
  have hQS : Q * S = -(S * Q) := by
    dsimp [S, Q]; exact potentialQ_mul_sigma3 u v
  have hPx_simp : Px = lam1 • (matrixE * P) + Q * P - lam1b • (P * matrixE) - P * Q -
      mu • (P * matrixE * P) := by
    ext i j
    simp only [Px, mu, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hs_Px_s :
      S * Px * S =
        lam1 • (matrixE * (S * P * S)) - Q * (S * P * S) -
          lam1b • ((S * P * S) * matrixE) + (S * P * S) * Q -
          mu • ((S * P) * matrixE * (P * S)) := by
    rw [hPx_simp]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have t1 : S * (matrixE * P) * S = matrixE * (S * P * S) := by
      calc
        S * (matrixE * P) * S = (S * matrixE) * P * S := by simp only [Matrix.mul_assoc]
        _ = (matrixE * S) * P * S := by rw [hSE]
        _ = matrixE * (S * P * S) := by simp only [Matrix.mul_assoc]
    have t2 : S * (Q * P) * S = -(Q * (S * P * S)) := by
      calc
        S * (Q * P) * S = (S * Q) * P * S := by simp only [Matrix.mul_assoc]
        _ = (-(Q * S)) * P * S := by rw [hSQ]
        _ = -(Q * (S * P * S)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    have t3 : S * (P * matrixE) * S = (S * P * S) * matrixE := by
      calc
        S * (P * matrixE) * S = (S * P) * (matrixE * S) := by simp only [Matrix.mul_assoc]
        _ = (S * P) * (S * matrixE) := by rw [hSE]
        _ = (S * P * S) * matrixE := by simp only [Matrix.mul_assoc]
    have t4 : S * (P * Q) * S = -((S * P * S) * Q) := by
      calc
        S * (P * Q) * S = (S * P) * (Q * S) := by simp only [Matrix.mul_assoc]
        _ = (S * P) * (-(S * Q)) := by rw [hQS]
        _ = -((S * P * S) * Q) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    have t5 : S * (P * matrixE * P) * S = (S * P) * matrixE * (P * S) := by
      simp only [Matrix.mul_assoc]
    rw [t1, t2, t3, t4, t5]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply]
    ring
  have hQ1_sq :
      (I / 2 : ℂ) • (S * (Q1 ^ 2 - Q ^ 2)) =
        ((3 / 4 : ℂ) * mu) • (S * (Q * (S * P - P * S) + (S * P - P * S) * Q)) -
          ((9 / 8 : ℂ) * I * mu ^ 2) • (S * ((S * P - P * S) * (S * P - P * S))) := by
    rw [hQ1_eq]
    have hexp :
        (Q + (-3 / 2 * I * mu : ℂ) • (S * P - P * S)) ^ 2 - Q ^ 2 =
          (-3 / 2 * I * mu : ℂ) • (Q * (S * P - P * S) + (S * P - P * S) * Q) +
            ((-3 / 2 * I * mu : ℂ) ^ 2) • ((S * P - P * S) * (S * P - P * S)) := by
      ext i j
      simp only [sq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [hexp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_smul, smul_smul]
    have hc1 : (I / 2 : ℂ) * (-3 / 2 * I * mu) = (3 / 4 : ℂ) * mu := by
      calc
        (I / 2 : ℂ) * (-3 / 2 * I * mu) = (-3 / 4 : ℂ) * (I ^ 2) * mu := by ring
        _ = (3 / 4 : ℂ) * mu := by rw [Complex.I_sq]; ring
    have hc2 : (I / 2 : ℂ) * ((-3 / 2 * I * mu : ℂ) ^ 2) = -((9 / 8 : ℂ) * I * mu ^ 2) := by
      calc
        (I / 2 : ℂ) * ((-3 / 2 * I * mu : ℂ) ^ 2) =
            (9 / 8 : ℂ) * I * (I ^ 2) * mu ^ 2 := by ring
        _ = -((9 / 8 : ℂ) * I * mu ^ 2) := by rw [Complex.I_sq]; ring
    rw [hc1, hc2, neg_smul, ← sub_eq_add_neg]
  have hlin_Q :
      S * (Q * (S * P - P * S) + (S * P - P * S) * Q) =
        -(Q * P - P * Q - Q * (S * P * S) + (S * P * S) * Q) := by
    have hS2 : S * S = 1 := matrixSigma3_sq
    calc
      S * (Q * (S * P - P * S) + (S * P - P * S) * Q)
          = S * (Q * (S * P)) - S * (Q * (P * S)) + S * ((S * P) * Q) - S * ((P * S) * Q) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      _ = -(Q * P) + Q * (S * P * S) + P * Q - (S * P * S) * Q := by
        have a1 : S * (Q * (S * P)) = -(Q * P) := by
          calc
            S * (Q * (S * P)) = (S * Q) * (S * P) := by simp only [Matrix.mul_assoc]
            _ = (-(Q * S)) * (S * P) := by rw [hSQ]
            _ = -(Q * (S * S) * P) := by
              rw [Matrix.neg_mul]; simp only [Matrix.mul_assoc]
            _ = -(Q * P) := by rw [hS2, Matrix.mul_one]
        have a2 : S * (Q * (P * S)) = -(Q * (S * P * S)) := by
          calc
            S * (Q * (P * S)) = (S * Q) * (P * S) := by simp only [Matrix.mul_assoc]
            _ = (-(Q * S)) * (P * S) := by rw [hSQ]
            _ = -(Q * (S * P * S)) := by
              rw [Matrix.neg_mul]; simp only [Matrix.mul_assoc]
        have a3 : S * ((S * P) * Q) = P * Q := by
          calc
            S * ((S * P) * Q) = (S * S) * P * Q := by simp only [Matrix.mul_assoc]
            _ = P * Q := by rw [hS2, Matrix.one_mul]
        have a4 : S * ((P * S) * Q) = (S * P * S) * Q := by simp only [Matrix.mul_assoc]
        rw [a1, a2, a3, a4, sub_neg_eq_add]
      _ = -(Q * P - P * Q - Q * (S * P * S) + (S * P * S) * Q) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
  suffices hmain :
      (I / 2 : ℂ) • (S * (Q1x - Q1 ^ 2)) -
        (I / 2 : ℂ) • (S * (Qx - Q ^ 2)) - ((3 / 2 : ℂ) * mu) • Px = 0 from
    sub_eq_zero.mp hmain
  have hsplit :
      (I / 2 : ℂ) • (S * (Q1x - Q1 ^ 2)) -
        (I / 2 : ℂ) • (S * (Qx - Q ^ 2)) - ((3 / 2 : ℂ) * mu) • Px =
        ((I / 2 : ℂ) • (S * (Q1x - Qx)) - ((3 / 2 : ℂ) * mu) • Px) -
          (I / 2 : ℂ) • (S * (Q1 ^ 2 - Q ^ 2)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [hsplit, hs_Q1x, hs_Px_s, hQ1_sq, hlin_Q, hPx_simp]
  have hnoQ :
      (-(3 / 4 : ℂ) * mu) •
          ((lam1 • (matrixE * P) + Q * P - lam1b • (P * matrixE) - P * Q -
              mu • (P * matrixE * P)) +
            (lam1 • (matrixE * (S * P * S)) - Q * (S * P * S) -
              lam1b • ((S * P * S) * matrixE) + (S * P * S) * Q -
              mu • ((S * P) * matrixE * (P * S)))) -
        (((3 / 4 : ℂ) * mu) • (-(Q * P - P * Q - Q * (S * P * S) + (S * P * S) * Q)) -
          ((9 / 8 : ℂ) * I * mu ^ 2) • (S * ((S * P - P * S) * (S * P - P * S)))) =
      (-(3 / 4 : ℂ) * mu) •
          (lam1 • (matrixE * P + matrixE * (S * P * S)) -
            lam1b • (P * matrixE + (S * P * S) * matrixE) -
            mu • (P * matrixE * P + (S * P) * matrixE * (P * S))) +
        ((9 / 8 : ℂ) * I * mu ^ 2) • (S * ((S * P - P * S) * (S * P - P * S))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hnoQ]
  have hEP_comm : ∀ i j : Fin 3,
      (matrixE * P + matrixE * (S * P * S)) i j = (P * matrixE + (S * P * S) * matrixE) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
        matrixE_apply, matrixSigma3_apply] <;>
      ring
  have hEP_mat : matrixE * P + matrixE * (S * P * S) = P * matrixE + (S * P * S) * matrixE :=
    Matrix.ext hEP_comm
  rw [hEP_mat, ← sub_smul]
  have hPP_entry (a b : Fin 3) : P a 0 * P 0 b + P a 1 * P 1 b + P a 2 * P 2 b = P a b := by
    have h := congrFun (congrFun hP a) b
    simpa only [Matrix.mul_apply, Fin.sum_univ_three] using h
  ext i j
  have hdiag2 : ∀ a b : Fin 3, (P * matrixE) a b = P a b * matrixE b b := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, matrixE_apply]
  have hdiag3 : ∀ a b : Fin 3, ((S * P * S) * matrixE) a b =
      S a a * P a b * S b b * matrixE b b := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, matrixSigma3_apply, matrixE_apply]
  have hdiag4 : ∀ a b : Fin 3, (P * matrixE * P) a b =
      ∑ k : Fin 3, P a k * matrixE k k * P k b := by
    intro a b
    simp only [Matrix.mul_apply, Fin.sum_univ_three, matrixE_apply]
    fin_cases a <;> fin_cases b <;> simp
  have hdiag5 : ∀ a b : Fin 3, ((S * P) * matrixE * (P * S)) a b =
      ∑ k : Fin 3, S a a * P a k * matrixE k k * P k b * S b b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three, matrixSigma3_apply, matrixE_apply]
  have hdiag6 : ∀ a b : Fin 3, (S * ((S * P - P * S) * (S * P - P * S))) a b =
      ∑ k : Fin 3, S a a * (S a a - S k k) * (S k k - S b b) * P a k * P k b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three, matrixSigma3_apply] <;>
      ring
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    hdiag2, hdiag3, hdiag4, hdiag5, hdiag6, Fin.sum_univ_three, mu]
  fin_cases i <;> fin_cases j <;>
    simp only [S, matrixSigma3_apply, matrixE_apply, ↓reduceIte, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, one_ne_zero]
  · linear_combination (-(3 : ℂ) * (lam1 - lam1b) ^ 2 * I) * hPP_entry 0 0
  · ring
  · ring
  · ring
  · linear_combination ((3 / 2 : ℂ) * (lam1 - lam1b) ^ 2 * I) * hPP_entry 1 1
  · linear_combination ((3 / 2 : ℂ) * (lam1 - lam1b) ^ 2 * I) * hPP_entry 1 2
  · ring
  · linear_combination ((3 / 2 : ℂ) * (lam1 - lam1b) ^ 2 * I) * hPP_entry 2 1
  · linear_combination ((3 / 2 : ℂ) * (lam1 - lam1b) ^ 2 * I) * hPP_entry 2 2

/-- Algebraic Riccati covariance identity for the temporal AKNS operator `V(λ)`
for any idempotent `3 × 3` matrix `P² = P`. -/
theorem algebraic_darboux_t {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P)
    (u v ux vx lam lam1 lam1b : ℂ) :
    let Q := potentialQ u v
    let Qx := potentialQ ux vx
    let mu := lam1 - lam1b
    let Px := (lam1 • matrixE + Q) * P - P * (lam1b • matrixE + Q) -
      P * ((lam1 • matrixE + Q) - (lam1b • matrixE + Q)) * P
    let V0 := (I / 2 : ℂ) • (matrixSigma3 * (Qx - Q ^ 2))
    let V_lam1 := ((3 / 2 : ℂ) * lam1 ^ 2) • matrixE + ((3 / 2 : ℂ) * lam1) • Q + V0
    let V_lam1b := ((3 / 2 : ℂ) * lam1b ^ 2) • matrixE + ((3 / 2 : ℂ) * lam1b) • Q + V0
    let Pt := V_lam1 * P - P * V_lam1b - P * (V_lam1 - V_lam1b) * P
    let Q1 := Q + mu • (matrixE * P - P * matrixE)
    let Q1x := Qx + mu • (matrixE * Px - Px * matrixE)
    let V_lam := ((3 / 2 : ℂ) * lam ^ 2) • matrixE + ((3 / 2 : ℂ) * lam) • Q + V0
    let V1_lam := ((3 / 2 : ℂ) * lam ^ 2) • matrixE + ((3 / 2 : ℂ) * lam) • Q1 +
      (I / 2 : ℂ) • (matrixSigma3 * (Q1x - Q1 ^ 2))
    let T := (lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - mu • P
    (-(mu • Pt) + T * V_lam - V1_lam * T) = 0 := by
  dsimp only
  set Q := potentialQ u v
  set Qx := potentialQ ux vx
  set mu := lam1 - lam1b
  set Px := (lam1 • matrixE + Q) * P - P * (lam1b • matrixE + Q) -
    P * ((lam1 • matrixE + Q) - (lam1b • matrixE + Q)) * P
  set V0 := (I / 2 : ℂ) • (matrixSigma3 * (Qx - Q ^ 2))
  set V_lam1 := ((3 / 2 : ℂ) * lam1 ^ 2) • matrixE + ((3 / 2 : ℂ) * lam1) • Q + V0
  set V_lam1b := ((3 / 2 : ℂ) * lam1b ^ 2) • matrixE + ((3 / 2 : ℂ) * lam1b) • Q + V0
  set Pt := V_lam1 * P - P * V_lam1b - P * (V_lam1 - V_lam1b) * P
  set Q1 := Q + mu • (matrixE * P - P * matrixE)
  set Q1x := Qx + mu • (matrixE * Px - Px * matrixE)
  set V0_1 := (I / 2 : ℂ) • (matrixSigma3 * (Q1x - Q1 ^ 2))
  set V2_lam := ((3 / 2 : ℂ) * lam ^ 2) • matrixE + ((3 / 2 : ℂ) * lam) • Q
  set V2_1_lam := ((3 / 2 : ℂ) * lam ^ 2) • matrixE + ((3 / 2 : ℂ) * lam) • Q1
  set V_lam := V2_lam + V0
  set V1_lam := V2_1_lam + V0_1
  set T := (lam - lam1b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - mu • P
  have hv2 := algebraic_darboux_v2 (E := matrixE) (Q := Q) hP lam lam1 lam1b
  have hv0 := algebraic_darboux_v0 hP u v ux vx lam1 lam1b
  dsimp only at hv2 hv0
  let V2 := fun l : ℂ ↦ ((3 / 2 : ℂ) * l ^ 2) • matrixE + ((3 / 2 : ℂ) * l) • Q
  let Pt2 := V2 lam1 * P - P * V2 lam1b - P * (V2 lam1 - V2 lam1b) * P
  have hPt_split : Pt = Pt2 + (V0 * P - P * V0) := by
    ext i j
    simp only [Pt, Pt2, V_lam1, V_lam1b, V2, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hV0_part :
      -(mu • (V0 * P - P * V0)) + T * V0 - V0_1 * T = -((V0_1 - V0) * T) := by
    simp only [T, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htotal :
      -(mu • Pt) + T * V_lam - V1_lam * T =
        (-(mu • Pt2) + T * V2_lam - V2_1_lam * T - ((3 / 2 : ℂ) * mu) • (Px * T)) +
          (((3 / 2 : ℂ) * mu) • (Px * T) +
            (-(mu • (V0 * P - P * V0)) + T * V0 - V0_1 * T)) := by
    rw [hPt_split]
    ext i j
    simp only [V_lam, V1_lam, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [htotal, hv2, zero_add, hV0_part, hv0, Matrix.smul_mul, add_neg_cancel]

end Papers.arxiv_1605_06132
