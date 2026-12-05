module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Chao, Ben W. Reichardt, Chris
   Sutherland, Thomas Vidick, "Test for a large amount of entanglement, using few measurements",
   arXiv:1610.00771, https://arxiv.org/abs/1610.00771, DOI:
   https://doi.org/10.22331/q-2018-09-03-92. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_00771.TiltedCHSHBase
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Appendix A.2 (Part 2): Tilted CHSH Rigidity (Repaired Theorem A.5)

Formalizes **Repaired Theorem A.5** (`\label{thm:psi-test}`, Appendix A.2, `main.tex:815–826`) of
Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`) unconditionally under standard Lean axioms,
via the exact two-square polynomial identity for `B_α (b_α² I - B_α²) B_α` and spectral-sign
rounding.

## Main results

* `Papers.arxiv_1610_00771.psi_test`: **Repaired Theorem A.5**,
  deriving Eq. `(eq:s-z-close)` and Eq. `(eq:s-x-close-1)` with `Z_A = A_0`, `X_A = A_1`, and
  `tan(2θ) = √((4 - α²)/(2 α²))`.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker

private theorem sub_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem add_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem kronecker_add {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

/-! ### Spectral sign rounding for Hermitian matrices -/

/-- Spectral sign reflection `R = U · diag(sgn(λ)) · Uᴴ` of Hermitian `H` (`sgn(0) = +1`). -/
private noncomputable def spectralSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  U * diagonal (fun k => if 0 ≤ hH.eigenvalues k then (1 : ℂ) else -1) * Uᴴ

private theorem spectralSign_isReflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : IsReflection (spectralSign hH) := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := diagonal (fun k => if 0 ≤ hH.eigenvalues k then (1 : ℂ) else -1)
  have hU1 : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hDH : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1; ext k; by_cases hk : 0 ≤ hH.eigenvalues k <;> simp [hk]
  have hD2 : D * D = 1 := by
    rw [diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; by_cases hk : 0 ≤ hH.eigenvalues a <;> simp [hk]
    · simp [hab]
  refine IsReflection.of_parts ?_ ?_
  · rw [IsHermitian, spectralSign, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hDH, ← Matrix.mul_assoc]
  · calc spectralSign hH * spectralSign hH
        = U * D * (Uᴴ * U) * D * Uᴴ := by
          dsimp only [spectralSign, U, D]; simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD2, Matrix.mul_one, hU2]

/-- Spectral rounding bound: for any Hermitian `H` and bipartite vector `v`,
`‖(1 ⊗ (H - spectralSign H)) v‖ ≤ ‖(1 ⊗ (H² - 1)) v‖` (pointwise `|λ - sgn λ| ≤ |λ² - 1|`). -/
private theorem norm_applyOp_sub_spectralSign_le {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {H : Matrix ιB ιB ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ (ιA × ιB)) :
    ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (H - spectralSign hH)) v‖ ≤
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (H * H - 1)) v‖ := by
  set U : Matrix ιB ιB ℂ := (hH.eigenvectorUnitary : Matrix ιB ιB ℂ)
  set lam := hH.eigenvalues
  set sgn : ιB → ℝ := fun k => if 0 ≤ lam k then 1 else -1
  have hU1 : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hHU : H = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hRU : spectralSign hH = U * diagonal (fun k => (sgn k : ℂ)) * Uᴴ := by
    dsimp only [spectralSign, U, sgn]
    refine congrArg (· * Uᴴ) (congrArg (U * ·) (congrArg diagonal (funext fun k => ?_)))
    by_cases hk : 0 ≤ lam k <;> simp [lam, hk]
  have hH2U : H * H - 1 = U * diagonal (fun k => ((lam k ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc H * H - 1
        = U * diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) *
            diagonal (fun k => (lam k : ℂ)) * Uᴴ - U * Uᴴ := by
          rw [hHU, hU2]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun k => (lam k : ℂ)) * diagonal (fun k => (lam k : ℂ)) - 1) * Uᴴ := by
          rw [hU1, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun k => ((lam k ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
          refine congrArg (· * Uᴴ) (congrArg (U * ·) ?_)
          rw [diagonal_mul_diagonal]
          ext a b; by_cases hab : a = b
          · subst hab; simp [sq]
          · simp [hab]
  have hsubU : H - spectralSign hH = U * diagonal (fun k => ((lam k - sgn k : ℝ) : ℂ)) * Uᴴ := by
    rw [hRU, hHU, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine congrArg (· * Uᴴ) (congrArg (U * ·) ?_)
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  -- Rotate v by (1 ⊗ Uᴴ) and compare diagonal norms entrywise!
  let w : EuclideanSpace ℂ (ιA × ιB) := applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Uᴴ) v
  have h1U_iso : ((1 : Matrix ιA ιA ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ U) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, hU1,
      one_kronecker_one]
  have hnorm_diag (d : ιB → ℝ) :
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (U * diagonal (fun k => (d k : ℂ)) * Uᴴ)) v‖ ^ 2 =
        ∑ p : ιA × ιB, (d p.2) ^ 2 * ‖w.ofLp p‖ ^ 2 := by
    have hfac : (1 : Matrix ιA ιA ℂ) ⊗ₖ (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) =
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ U) * ((1 : Matrix ιA ιA ℂ) ⊗ₖ diagonal (fun k => (d k : ℂ))) *
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ Uᴴ) := by
      simp only [← mul_kronecker_mul, Matrix.mul_one]
    rw [hfac, applyOp_mul, applyOp_mul, norm_applyOp_of_isometry h1U_iso, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    have hentry : (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ diagonal (fun k => (d k : ℂ))) w).ofLp (a, b) =
        (d b : ℂ) * w.ofLp (a, b) := by
      simp only [applyOp_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single (a, b)]
      · simp [kroneckerMap_apply]
      · intro ⟨a', b'⟩ _ hne
        rw [kroneckerMap_apply, Matrix.one_apply, diagonal_apply]
        by_cases ha : a = a' <;> by_cases hb : b = b'
        · exact absurd (Prod.ext ha.symm hb.symm) hne
        · simp [hb]
        · simp [ha]
        · simp [ha]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hentry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (H - spectralSign hH)) v‖ ^ 2 ≤
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (H * H - 1)) v‖ ^ 2 := by
    rw [hsubU, hH2U, hnorm_diag, hnorm_diag]
    refine Finset.sum_le_sum fun p _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    dsimp only [sgn]
    by_cases h0 : 0 ≤ lam p.2
    · simp only [h0, ↓reduceIte]
      have : (lam p.2 ^ 2 - 1) ^ 2 - (lam p.2 - 1) ^ 2 =
          (lam p.2 - 1) ^ 2 * (lam p.2 * (lam p.2 + 2)) := by ring
      nlinarith [sq_nonneg (lam p.2 - 1)]
    · simp only [h0, ↓reduceIte]
      have hlt : lam p.2 < 0 := not_le.mp h0
      have : (lam p.2 ^ 2 - 1) ^ 2 - (lam p.2 - -1) ^ 2 =
          (lam p.2 + 1) ^ 2 * ((-lam p.2) * (2 - lam p.2)) := by ring
      nlinarith [sq_nonneg (lam p.2 + 1)]
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-! ### Exact two-square polynomial identity and Repaired Theorem A.5 (`psi_test`) -/

/-- Miracle two-square polynomial identity for the tilted CHSH operator `B_α`:
`B_α (b_α² I - B_α²) B_α = (1/4) M₁ᴴ M₁ + ((4 - α²)² / 4) M₂ᴴ M₂`,
where `M₁ = [A₀, A₁] ⊗ (2 {B₀, B₁} - α² I)` and `M₂ = {A₀, A₁} ⊗ 1`. -/
private theorem tiltedCHSH_miracle_identity {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (α : ℝ)
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁) :
    let B := tiltedCHSHOp α A₀ A₁ B₀ B₁
    let M₁ := commutator A₀ A₁ ⊗ₖ ((2 : ℂ) • anticommutator B₀ B₁ - ((α ^ 2 : ℝ) : ℂ) • 1)
    let M₂ := anticommutator A₀ A₁ ⊗ₖ (1 : Matrix ιB ιB ℂ)
    B * (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) * B =
      ((4 : ℂ)⁻¹) • (M₁ᴴ * M₁) + ((((4 - α ^ 2) ^ 2 / 4 : ℝ) : ℂ)) • (M₂ᴴ * M₂) := by
  intro B M₁ M₂
  set Bp := B₀ + B₁
  set Bm := B₀ - B₁
  set AA := anticommutator A₀ A₁
  set CA := commutator A₀ A₁
  set AB := anticommutator B₀ B₁
  set CB := commutator B₀ B₁
  have hB2 := (tiltedCHSH_sq_add_K α hA₀ hA₁ hB₀ hB₁).2
  set D := B * B - ((4 + α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)
  have hD_eq : D = ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) +
      (α : ℂ) • (AA ⊗ₖ Bm) - CA ⊗ₖ CB := by
    dsimp only [D]; rw [hB2]; abel
  -- Algebraic identities for reflections A₀, A₁ and B₀, B₁
  have hBp_sq : Bp * Bp = (2 : ℂ) • 1 + AB := by
    simp only [Bp, AB, anticommutator_eq, add_mul, mul_add, hB₀.mul_self, hB₁.mul_self]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have hBm_sq : Bm * Bm = (2 : ℂ) • 1 - AB := by
    simp only [Bm, AB, anticommutator_eq, sub_mul, mul_sub, hB₀.mul_self, hB₁.mul_self]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have hBp_Bm_anti : Bp * Bm + Bm * Bp = 0 := by
    simp only [Bp, Bm, add_mul, mul_sub, sub_mul, mul_add, hB₀.mul_self, hB₁.mul_self]; abel
  have hBp_CB_anti : Bp * CB + CB * Bp = 0 := by
    simp only [Bp, CB, commutator_eq, add_mul, mul_sub, sub_mul, mul_add, Matrix.mul_assoc]
    have h0 : B₀ * (B₀ * B₁) = B₁ := by rw [← Matrix.mul_assoc, hB₀.mul_self, Matrix.one_mul]
    have h1 : B₁ * (B₁ * B₀) = B₀ := by rw [← Matrix.mul_assoc, hB₁.mul_self, Matrix.one_mul]
    have h2 : B₀ * (B₁ * B₀) = B₀ * B₁ * B₀ := by simp only [Matrix.mul_assoc]
    have h3 : B₁ * (B₀ * B₁) = B₁ * B₀ * B₁ := by simp only [Matrix.mul_assoc]
    have h4 : B₀ * (B₁ * B₁) = B₀ := by rw [hB₁.mul_self, Matrix.mul_one]
    have h5 : B₁ * (B₀ * B₀) = B₁ := by rw [hB₀.mul_self, Matrix.mul_one]
    rw [h0, h1, h2, h3, h4, h5]; abel
  have hBm_CB_anti : Bm * CB + CB * Bm = 0 := by
    simp only [Bm, CB, commutator_eq, sub_mul, mul_sub, Matrix.mul_assoc]
    have h0 : B₀ * (B₀ * B₁) = B₁ := by rw [← Matrix.mul_assoc, hB₀.mul_self, Matrix.one_mul]
    have h1 : B₁ * (B₁ * B₀) = B₀ := by rw [← Matrix.mul_assoc, hB₁.mul_self, Matrix.one_mul]
    have h2 : B₀ * (B₁ * B₀) = B₀ * B₁ * B₀ := by simp only [Matrix.mul_assoc]
    have h3 : B₁ * (B₀ * B₁) = B₁ * B₀ * B₁ := by simp only [Matrix.mul_assoc]
    have h4 : B₀ * (B₁ * B₁) = B₀ := by rw [hB₁.mul_self, Matrix.mul_one]
    have h5 : B₁ * (B₀ * B₀) = B₁ := by rw [hB₀.mul_self, Matrix.mul_one]
    rw [h0, h1, h2, h3, h4, h5]; abel
  have hAA_CA_comm : AA * CA = CA * AA := by
    simp only [AA, CA, anticommutator_eq, commutator_eq, add_mul, mul_sub, sub_mul, mul_add]
    have h1 : (A₀ * A₁) * (A₁ * A₀) = 1 := by
      calc (A₀ * A₁) * (A₁ * A₀) = A₀ * (A₁ * A₁) * A₀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA₁.mul_self, Matrix.mul_one, hA₀.mul_self]
    have h2 : (A₁ * A₀) * (A₀ * A₁) = 1 := by
      calc (A₁ * A₀) * (A₀ * A₁) = A₁ * (A₀ * A₀) * A₁ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA₀.mul_self, Matrix.mul_one, hA₁.mul_self]
    rw [h1, h2]; abel
  have hCA_sq : CA * CA = AA * AA - (4 : ℂ) • 1 := by
    simp only [AA, CA, anticommutator_eq, commutator_eq, add_mul, mul_add, sub_mul, mul_sub]
    have h1 : (A₀ * A₁) * (A₁ * A₀) = 1 := by
      calc (A₀ * A₁) * (A₁ * A₀) = A₀ * (A₁ * A₁) * A₀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA₁.mul_self, Matrix.mul_one, hA₀.mul_self]
    have h2 : (A₁ * A₀) * (A₀ * A₁) = 1 := by
      calc (A₁ * A₀) * (A₀ * A₁) = A₁ * (A₀ * A₀) * A₁ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA₀.mul_self, Matrix.mul_one, hA₁.mul_self]
    rw [h1, h2, show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]; abel
  have hCB_sq : CB * CB = AB * AB - (4 : ℂ) • 1 := by
    simp only [AB, CB, anticommutator_eq, commutator_eq, add_mul, mul_add, sub_mul, mul_sub]
    have h1 : (B₀ * B₁) * (B₁ * B₀) = 1 := by
      calc (B₀ * B₁) * (B₁ * B₀) = B₀ * (B₁ * B₁) * B₀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB₁.mul_self, Matrix.mul_one, hB₀.mul_self]
    have h2 : (B₁ * B₀) * (B₀ * B₁) = 1 := by
      calc (B₁ * B₀) * (B₀ * B₁) = B₁ * (B₀ * B₀) * B₁ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB₀.mul_self, Matrix.mul_one, hB₁.mul_self]
    rw [h1, h2, show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]; abel
  -- Decompose D = T₁ - T₂ with {T₁, T₂} = 0, so D² = T₁² + T₂²!
  set T₁ := ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) + (α : ℂ) • (AA ⊗ₖ Bm)
  set T₂ := CA ⊗ₖ CB
  have hT_anti : T₁ * T₂ + T₂ * T₁ = 0 := by
    dsimp only [T₁, T₂]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hAA_CA_comm]
    have h1 : ((2 * α : ℝ) : ℂ) • (CA ⊗ₖ (Bp * CB)) + ((2 * α : ℝ) : ℂ) • (CA ⊗ₖ (CB * Bp)) =
        0 := by rw [← smul_add, ← kronecker_add, hBp_CB_anti, kronecker_zero, smul_zero]
    have h2 : (α : ℂ) • ((CA * AA) ⊗ₖ (Bm * CB)) + (α : ℂ) • ((CA * AA) ⊗ₖ (CB * Bm)) = 0 := by
      rw [← smul_add, ← kronecker_add, hBm_CB_anti, kronecker_zero, smul_zero]
    calc (((2 * α : ℝ) : ℂ) • (CA ⊗ₖ (Bp * CB)) + (α : ℂ) • ((CA * AA) ⊗ₖ (Bm * CB))) +
          (((2 * α : ℝ) : ℂ) • (CA ⊗ₖ (CB * Bp)) + (α : ℂ) • ((CA * AA) ⊗ₖ (CB * Bm)))
        = (((2 * α : ℝ) : ℂ) • (CA ⊗ₖ (Bp * CB)) + ((2 * α : ℝ) : ℂ) • (CA ⊗ₖ (CB * Bp))) +
          ((α : ℂ) • ((CA * AA) ⊗ₖ (Bm * CB)) + (α : ℂ) • ((CA * AA) ⊗ₖ (CB * Bm))) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  have hT₁_sq : T₁ * T₁ = ((4 * α ^ 2 : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Bp * Bp)) +
      ((α ^ 2 : ℝ) : ℂ) • ((AA * AA) ⊗ₖ (Bm * Bm)) := by
    dsimp only [T₁]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    have hcross : (((2 * α : ℝ) : ℂ) * (α : ℂ)) • (AA ⊗ₖ (Bp * Bm)) +
        ((α : ℂ) * ((2 * α : ℝ) : ℂ)) • (AA ⊗ₖ (Bm * Bp)) = 0 := by
      rw [mul_comm (α : ℂ) ((2 * α : ℝ) : ℂ), ← smul_add, ← kronecker_add, hBp_Bm_anti,
        kronecker_zero, smul_zero]
    have hc1 : ((2 * α : ℝ) : ℂ) * ((2 * α : ℝ) : ℂ) = ((4 * α ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hc2 : (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [← hc1, ← hc2, mul_comm (α : ℂ) ((2 * α : ℝ) : ℂ)]
    rw [mul_comm (α : ℂ) ((2 * α : ℝ) : ℂ)] at hcross
    calc _
        = (((2 * α : ℝ) : ℂ) * ((2 * α : ℝ) : ℂ)) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Bp * Bp)) +
            ((α : ℂ) * (α : ℂ)) • ((AA * AA) ⊗ₖ (Bm * Bm)) +
          ((((2 * α : ℝ) : ℂ) * (α : ℂ)) • (AA ⊗ₖ (Bp * Bm)) +
            (((2 * α : ℝ) : ℂ) * (α : ℂ)) • (AA ⊗ₖ (Bm * Bp))) := by abel
      _ = _ := by rw [hcross, add_zero]
  have hD_sq : D * D = T₁ * T₁ + T₂ * T₂ := by
    have hD12 : D = T₁ - T₂ := hD_eq
    rw [hD12]
    calc (T₁ - T₂) * (T₁ - T₂) = T₁ * T₁ + T₂ * T₂ - (T₁ * T₂ + T₂ * T₁) := by
          simp only [sub_mul, mul_sub]; abel
      _ = T₁ * T₁ + T₂ * T₂ := by rw [hT_anti, sub_zero]
  -- Now compare LHS = (4+α²)² I - D² with RHS = (1/4) M₁ᴴ M₁ + ((4-α²)²/4) M₂ᴴ M₂!
  have hLHS : B * (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) * B =
      (((4 + α ^ 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) - D * D := by
    have hB2_eq : B * B = D + ((4 + α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      dsimp only [D]; abel
    have hstep : B * (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) * B =
        ((8 + 2 * α ^ 2 : ℝ) : ℂ) • (B * B) - (B * B) * (B * B) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    rw [hstep, hB2_eq]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add]
    have hc1 : ((8 + 2 * α ^ 2 : ℝ) : ℂ) * ((4 + α ^ 2 : ℝ) : ℂ) -
        ((4 + α ^ 2 : ℝ) : ℂ) * ((4 + α ^ 2 : ℝ) : ℂ) = (((4 + α ^ 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hc2 : ((8 + 2 * α ^ 2 : ℝ) : ℂ) = ((4 + α ^ 2 : ℝ) : ℂ) + ((4 + α ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hD2 : ((8 + 2 * α ^ 2 : ℝ) : ℂ) • D =
        ((4 + α ^ 2 : ℝ) : ℂ) • D + ((4 + α ^ 2 : ℝ) : ℂ) • D := by
      rw [← add_smul, ← hc2]
    rw [← hc1, sub_smul, hD2]; abel
  -- Expand M₁ᴴ * M₁ and M₂ᴴ * M₂ in terms of (1, AA², 1, AB, AB²)
  have hCA_H : CAᴴ = -CA := by
    simp only [CA, commutator_eq, conjTranspose_sub, conjTranspose_mul, hA₀.conjTranspose_eq,
      hA₁.conjTranspose_eq]; abel
  have hAA_H : AAᴴ = AA := by
    simp only [AA, anticommutator_eq, conjTranspose_add, conjTranspose_mul, hA₀.conjTranspose_eq,
      hA₁.conjTranspose_eq]; abel
  have hAB_H : ABᴴ = AB := by
    simp only [AB, anticommutator_eq, conjTranspose_add, conjTranspose_mul, hB₀.conjTranspose_eq,
      hB₁.conjTranspose_eq]; abel
  have hM1_sq : M₁ᴴ * M₁ = ((4 : ℂ) • (1 : Matrix ιA ιA ℂ) - AA * AA) ⊗ₖ
      ((4 : ℂ) • (AB * AB) - ((4 * α ^ 2 : ℝ) : ℂ) • AB + ((α ^ 4 : ℝ) : ℂ) • 1) := by
    dsimp only [M₁]
    rw [conjTranspose_kronecker, hCA_H, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, hAB_H, Complex.star_def, Complex.conj_ofReal, map_ofNat,
      ← mul_kronecker_mul, Matrix.neg_mul, hCA_sq, neg_sub]
    congr 1
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one]
    have h4 : (2 : ℂ) * 2 = 4 := by norm_num
    have h4a : (2 : ℂ) * ((α ^ 2 : ℝ) : ℂ) + ((α ^ 2 : ℝ) : ℂ) * 2 = ((4 * α ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have ha4 : ((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ) = ((α ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ha4]
    calc ((4 : ℂ) • (AB * AB) - ((2 : ℂ) * ((α ^ 2 : ℝ) : ℂ)) • AB) -
          ((((α ^ 2 : ℝ) : ℂ) * 2) • AB - ((α ^ 4 : ℝ) : ℂ) • 1)
        = (4 : ℂ) • (AB * AB) -
            (((2 : ℂ) * ((α ^ 2 : ℝ) : ℂ) + ((α ^ 2 : ℝ) : ℂ) * 2) • AB) +
            ((α ^ 4 : ℝ) : ℂ) • 1 := by rw [add_smul]; abel
      _ = _ := by rw [h4a]
  have hM2_sq : M₂ᴴ * M₂ = (AA * AA) ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
    dsimp only [M₂]
    rw [conjTranspose_kronecker, hAA_H, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  -- Compare both sides entrywise as polynomials in (1, AA²) × (1, AB, AB²) — pure `ring`!
  rw [hLHS, hD_sq, hT₁_sq, show T₂ * T₂ = (AA * AA - (4 : ℂ) • 1) ⊗ₖ (AB * AB - (4 : ℂ) • 1) by
      dsimp only [T₂]; rw [← mul_kronecker_mul, hCA_sq, hCB_sq],
    hBp_sq, hBm_sq, hM1_sq, hM2_sq]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  push_cast
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb] <;> ring

/-- Core SOS + polynomial-identity bounds for `psi_test` (Steps 1–3):
extracts `‖(b I - B) ψ‖ ≤ 3 √ε`, `‖K ψ‖ ≤ 3 √ε`, `‖({A₀, A₁} ⊗ 1) ψ‖ ≤ (24/(4-α²)) √ε`,
and `‖(1 ⊗ (2 {B₀, B₁} - α² I)) ψ‖ ≤ (96/(4-α²)) √ε`. -/
private theorem psi_test_core_bounds {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (A₀ A₁ : Matrix ιA ιA ℂ) (B₀ B₁ : Matrix ιB ιB ℂ)
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hviol : tiltedCHSHBound α - ε ≤
      (star ψ.ofLp ⬝ᵥ (applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁) ψ).ofLp).re) :
    ‖applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁) ψ‖ ≤ 3 * Real.sqrt ε ∧
    ‖applyOp (((2 * α : ℝ) : ℂ) • 1 -
      tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ≤ 3 * Real.sqrt ε ∧
    ‖applyOp (anticommutator A₀ A₁ ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      (24 / (4 - α ^ 2)) * Real.sqrt ε ∧
    ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ
      ((2 : ℂ) • anticommutator B₀ B₁ - ((α ^ 2 : ℝ) : ℂ) • 1)) ψ‖ ≤
      (96 / (4 - α ^ 2)) * Real.sqrt ε := by
  set B := tiltedCHSHOp α A₀ A₁ B₀ B₁
  set b := tiltedCHSHBound α
  set K := ((2 * α : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
    B * (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ))
  have h4ma : 0 < 4 - α ^ 2 := by nlinarith
  have hb_pos : 0 < b := tiltedCHSHBound_pos α
  have hb_lt4 : b < 4 := tiltedCHSHBound_lt_four hα2 hα0
  have hb_sq : b ^ 2 = 8 + 2 * α ^ 2 := tiltedCHSHBound_sq α
  -- Step 1: ‖(b I - B) ψ‖ ≤ √(2 b ε) and ‖K ψ‖ ≤ √(2 b ε) from the 2-square SOS
  have hsos := tiltedCHSH_sos_expectation α hψ hA₀ hA₁ hB₀ hB₁
  have hsum_sq : ‖applyOp ((b : ℂ) • 1 - B) ψ‖ ^ 2 + ‖applyOp K ψ‖ ^ 2 ≤ 2 * b * ε := by
    have hdiff : b - (star ψ.ofLp ⬝ᵥ (applyOp B ψ).ofLp).re ≤ ε := by linarith
    rw [hsos, inv_mul_le_iff₀ (by positivity)] at hdiff
    linarith
  have he1 : ‖applyOp ((b : ℂ) • 1 - B) ψ‖ ≤ Real.sqrt (2 * b * ε) := by
    have hsq : ‖applyOp ((b : ℂ) • 1 - B) ψ‖ ^ 2 ≤ (Real.sqrt (2 * b * ε)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg ‖applyOp K ψ‖]
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have he2 : ‖applyOp K ψ‖ ≤ Real.sqrt (2 * b * ε) := by
    have hsq : ‖applyOp K ψ‖ ^ 2 ≤ (Real.sqrt (2 * b * ε)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg ‖applyOp ((b : ℂ) • 1 - B) ψ‖]
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  -- Step 2: ⟨ψ | B (b² I - B²) B | ψ⟩ ≤ b² ‖K ψ‖² ≤ 2 b³ ε
  have hmir := tiltedCHSH_miracle_identity α hA₀ hA₁ hB₀ hB₁
  set M₁ := commutator A₀ A₁ ⊗ₖ ((2 : ℂ) • anticommutator B₀ B₁ - ((α ^ 2 : ℝ) : ℂ) • 1)
  set M₂ := anticommutator A₀ A₁ ⊗ₖ (1 : Matrix ιB ιB ℂ)
  have hmir_bound : (4 : ℝ)⁻¹ * ‖applyOp M₁ ψ‖ ^ 2 +
      ((4 - α ^ 2) ^ 2 / 4) * ‖applyOp M₂ ψ‖ ^ 2 ≤ 2 * b ^ 3 * ε := by
    have hB_herm := tiltedCHSHOp_isHermitian α hA₀ hA₁ hB₀ hB₁
    have hKK := (tiltedCHSH_sq_add_K α hA₀ hA₁ hB₀ hB₁).1
    have hdiff_mat : ((b ^ 2 : ℝ) : ℂ) • (Kᴴ * K) -
        B * (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) * B =
        (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B)ᴴ *
          (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) := by
      dsimp only [B, K]
      rw [← hKK, hb_sq, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        conjTranspose_mul, hB_herm.eq, Complex.star_def, Complex.conj_ofReal]
      simp only [sub_mul, mul_sub, smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    have hre1 : (star ψ.ofLp ⬝ᵥ
        ((B * (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) * B) *ᵥ ψ.ofLp)).re =
        (4 : ℝ)⁻¹ * ‖applyOp M₁ ψ‖ ^ 2 + ((4 - α ^ 2) ^ 2 / 4) * ‖applyOp M₂ ψ‖ ^ 2 := by
      rw [hmir, Matrix.add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re]
      have h4inv : ((4 : ℂ)⁻¹) = (((4 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
      rw [h4inv, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero,
        ← norm_applyOp_sq_eq M₁ ψ, ← norm_applyOp_sq_eq M₂ ψ]
    have hre2 : b ^ 2 * ‖applyOp K ψ‖ ^ 2 -
        (star ψ.ofLp ⬝ᵥ
          ((B * (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) * B) *ᵥ ψ.ofLp)).re =
        ‖applyOp (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) ψ‖ ^ 2 := by
      rw [norm_applyOp_sq_eq (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) ψ, ← hdiff_mat,
        Matrix.sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← norm_applyOp_sq_eq K ψ]
    have hK_sq : ‖applyOp K ψ‖ ^ 2 ≤ 2 * b * ε := by
      linarith [sq_nonneg ‖applyOp ((b : ℂ) • 1 - B) ψ‖]
    have hstep : (4 : ℝ)⁻¹ * ‖applyOp M₁ ψ‖ ^ 2 + ((4 - α ^ 2) ^ 2 / 4) * ‖applyOp M₂ ψ‖ ^ 2 ≤
        b ^ 2 * ‖applyOp K ψ‖ ^ 2 := by
      rw [← hre1]
      linarith [sq_nonneg ‖applyOp (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - B * B) ψ‖]
    have hmul := mul_le_mul_of_nonneg_left hK_sq (sq_nonneg b)
    have hpow : b ^ 2 * (2 * b * ε) = 2 * b ^ 3 * ε := by ring
    linarith
  -- Step 3: Extract ‖({A₀, A₁} ⊗ 1) ψ‖ and ‖(1 ⊗ (2 {B₀, B₁} - α² I)) ψ‖!
  have hsqrt_2b3 : Real.sqrt (2 * b ^ 3 * ε) ≤ 12 * Real.sqrt ε := by
    rw [Real.sqrt_mul (by positivity)]
    have h12 : Real.sqrt (2 * b ^ 3) ≤ 12 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      have h1 : b ^ 2 ≤ 16 := by nlinarith [hb_pos, hb_lt4]
      have hb3 : b ^ 3 ≤ 64 := by nlinarith [hb_pos, hb_lt4, h1]
      linarith
    exact mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg ε)
  have hsqrt_2b : Real.sqrt (2 * b * ε) ≤ 3 * Real.sqrt ε := by
    rw [Real.sqrt_mul (by positivity)]
    have h3 : Real.sqrt (2 * b) ≤ 3 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg ε)
  have hM2_bound : ‖applyOp M₂ ψ‖ ≤ (24 / (4 - α ^ 2)) * Real.sqrt ε := by
    have hsq : ((4 - α ^ 2) / 2 * ‖applyOp M₂ ψ‖) ^ 2 ≤ (Real.sqrt (2 * b ^ 3 * ε)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : ((4 - α ^ 2) / 2 * ‖applyOp M₂ ψ‖) ^ 2 =
          ((4 - α ^ 2) ^ 2 / 4) * ‖applyOp M₂ ψ‖ ^ 2 := by ring
      rw [h1]
      linarith [mul_nonneg (show (0 : ℝ) ≤ (4 : ℝ)⁻¹ by norm_num) (sq_nonneg ‖applyOp M₁ ψ‖)]
    have hlin : (4 - α ^ 2) / 2 * ‖applyOp M₂ ψ‖ ≤ Real.sqrt (2 * b ^ 3 * ε) :=
      le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hle : (4 - α ^ 2) / 2 * ‖applyOp M₂ ψ‖ ≤ 12 * Real.sqrt ε := le_trans hlin hsqrt_2b3
    rw [div_mul_eq_mul_div, le_div_iff₀ h4ma]
    linarith
  have hM1_bound : ‖applyOp M₁ ψ‖ ≤ 24 * Real.sqrt ε := by
    have hsq : ((1 / 2 : ℝ) * ‖applyOp M₁ ψ‖) ^ 2 ≤ (Real.sqrt (2 * b ^ 3 * ε)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : ((1 / 2 : ℝ) * ‖applyOp M₁ ψ‖) ^ 2 = (4 : ℝ)⁻¹ * ‖applyOp M₁ ψ‖ ^ 2 := by ring
      rw [h1]
      have hnn : 0 ≤ ((4 - α ^ 2) ^ 2 / 4) * ‖applyOp M₂ ψ‖ ^ 2 := by positivity
      linarith
    have hlin := le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    linarith
  -- Bound ‖(1 ⊗ D_B) ψ‖ where D_B := 2 {B₀, B₁} - α² I using 4 I = {A₀, A₁}² + [A₀, A₁]ᴴ [A₀, A₁]!
  set D_B : Matrix ιB ιB ℂ := (2 : ℂ) • anticommutator B₀ B₁ - ((α ^ 2 : ℝ) : ℂ) • 1
  have hDB_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) v‖ ≤ (4 + α ^ 2) * ‖v‖ := by
    have hdecomp : (1 : Matrix ιA ιA ℂ) ⊗ₖ D_B =
        (2 : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ * B₁)) +
        (2 : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₁ * B₀)) -
        ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      dsimp only [D_B]; rw [anticommutator_eq, kronecker_sub, kronecker_smul, kronecker_smul,
        kronecker_add, smul_add, one_kronecker_one]
    rw [hdecomp, applyOp_sub, applyOp_add, applyOp_smul, applyOp_smul, applyOp_smul, applyOp_one]
    have h1 : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ * B₁)) v‖ = ‖v‖ := by
      rw [show (1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ * B₁) = ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₀) *
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₁) by rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul,
        norm_applyOp_reflection (IsReflection.one.kronecker hB₀),
        norm_applyOp_reflection (IsReflection.one.kronecker hB₁)]
    have h2 : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₁ * B₀)) v‖ = ‖v‖ := by
      rw [show (1 : Matrix ιA ιA ℂ) ⊗ₖ (B₁ * B₀) = ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₁) *
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₀) by rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul,
        norm_applyOp_reflection (IsReflection.one.kronecker hB₁),
        norm_applyOp_reflection (IsReflection.one.kronecker hB₀)]
    refine le_trans (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    simp only [norm_smul, h1, h2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg α), show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hDB_bound : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖ ≤
      (96 / (4 - α ^ 2)) * Real.sqrt ε := by
    have h4id : (4 : ℂ) • (1 : Matrix ιA ιA ℂ) =
        (anticommutator A₀ A₁)ᴴ * anticommutator A₀ A₁ +
        (commutator A₀ A₁)ᴴ * commutator A₀ A₁ := by
      have hAA_H : (anticommutator A₀ A₁)ᴴ = anticommutator A₀ A₁ := by
        simp only [anticommutator_eq, conjTranspose_add, conjTranspose_mul, hA₀.conjTranspose_eq,
          hA₁.conjTranspose_eq]; abel
      have hCA_H : (commutator A₀ A₁)ᴴ = -commutator A₀ A₁ := by
        simp only [commutator_eq, conjTranspose_sub, conjTranspose_mul, hA₀.conjTranspose_eq,
          hA₁.conjTranspose_eq]; abel
      rw [hAA_H, hCA_H, Matrix.neg_mul]
      simp only [anticommutator_eq, commutator_eq, add_mul, mul_add, sub_mul, mul_sub]
      have h1 : (A₀ * A₁) * (A₁ * A₀) = 1 := by
        calc (A₀ * A₁) * (A₁ * A₀) = A₀ * (A₁ * A₁) * A₀ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hA₁.mul_self, Matrix.mul_one, hA₀.mul_self]
      have h2 : (A₁ * A₀) * (A₀ * A₁) = 1 := by
        calc (A₁ * A₀) * (A₀ * A₁) = A₁ * (A₀ * A₀) * A₁ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hA₀.mul_self, Matrix.mul_one, hA₁.mul_self]
      rw [h1, h2, show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]; abel
    have hsq_split : 4 * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖ ^ 2 =
        ‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ ^ 2 + ‖applyOp M₁ ψ‖ ^ 2 := by
      have hmat : (4 : ℂ) • (((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B)ᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B)) =
          (anticommutator A₀ A₁ ⊗ₖ D_B)ᴴ * (anticommutator A₀ A₁ ⊗ₖ D_B) + M₁ᴴ * M₁ := by
        dsimp only [M₁, D_B]
        rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
          conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
          ← add_kronecker, ← h4id, smul_kronecker, Matrix.one_mul]
      rw [norm_applyOp_sq_eq, norm_applyOp_sq_eq, norm_applyOp_sq_eq, ← Complex.add_re,
        ← dotProduct_add, ← Matrix.add_mulVec, ← hmat, smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have hterm1 : ‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ ≤
        (24 * (4 + α ^ 2) / (4 - α ^ 2)) * Real.sqrt ε := by
      rw [show anticommutator A₀ A₁ ⊗ₖ D_B = ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) * M₂ by
        dsimp only [M₂]; rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one], applyOp_mul]
      calc ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) (applyOp M₂ ψ)‖
          ≤ (4 + α ^ 2) * ‖applyOp M₂ ψ‖ := hDB_op _
        _ ≤ (4 + α ^ 2) * ((24 / (4 - α ^ 2)) * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left hM2_bound (by positivity)
        _ = (24 * (4 + α ^ 2) / (4 - α ^ 2)) * Real.sqrt ε := by ring
    have hsum : ‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ + ‖applyOp M₁ ψ‖ ≤
        (192 / (4 - α ^ 2)) * Real.sqrt ε := by
      have h1 : 24 * (4 + α ^ 2) / (4 - α ^ 2) + 24 = 192 / (4 - α ^ 2) := by
        field_simp [h4ma.ne']; ring
      have h2 := add_le_add hterm1 hM1_bound
      rw [← add_mul, h1] at h2
      exact h2
    have hsq_le : (2 * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖) ^ 2 ≤
        ((192 / (4 - α ^ 2)) * Real.sqrt ε) ^ 2 := by
      have ha_nn : 0 ≤ ‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ := norm_nonneg _
      have hb_nn : 0 ≤ ‖applyOp M₁ ψ‖ := norm_nonneg _
      have h1 : (2 * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖) ^ 2 ≤
          (‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ + ‖applyOp M₁ ψ‖) ^ 2 := by
        calc (2 * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖) ^ 2
            = 4 * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖ ^ 2 := by ring
          _ = ‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ ^ 2 + ‖applyOp M₁ ψ‖ ^ 2 := hsq_split
          _ ≤ (‖applyOp (anticommutator A₀ A₁ ⊗ₖ D_B) ψ‖ + ‖applyOp M₁ ψ‖) ^ 2 := by
              rw [add_sq]; linarith [mul_nonneg (mul_nonneg zero_le_two ha_nn) hb_nn]
      exact le_trans h1 (pow_le_pow_left₀ (add_nonneg ha_nn hb_nn) hsum 2)
    have hnn_rhs : 0 ≤ (192 / (4 - α ^ 2)) * Real.sqrt ε :=
      mul_nonneg (div_nonneg (by norm_num) h4ma.le) (Real.sqrt_nonneg ε)
    have hlin := le_of_sq_le_sq hsq_le hnn_rhs
    have hhalf : (192 / (4 - α ^ 2)) * Real.sqrt ε = 2 * ((96 / (4 - α ^ 2)) * Real.sqrt ε) := by
      ring
    linarith
  exact ⟨le_trans he1 hsqrt_2b, le_trans he2 hsqrt_2b, hM2_bound, hDB_bound⟩

/-- **Repaired Theorem A.5** (`\label{thm:psi-test}`, Appendix A.2, `main.tex:815–826`):
For `0 < α < 2`, `θ = tiltedAngle α` (satisfying `tan(2θ) = √((4 - α²)/(2 α²))`), and any unit
bipartite state `|ψ⟩` with reflections `A₀, A₁` on Alice and `B₀, B₁` on Bob achieving
`⟨ψ | B_α | ψ⟩ ≥ b_α - ε`, setting `Z_A := A₀`, `X_A := A₁` (repairing literal L825) there exist
reflections `Z_B, X_B` on Bob such that:
- `‖(A₀ ⊗ 1 - 1 ⊗ Z_B) |ψ⟩‖ ≤ (64 / (4 - α²)) √ε`,
- `‖(sin θ (A₁ ⊗ (1 + Z_B)) - cos θ ((1 - A₀) ⊗ X_B)) |ψ⟩‖ ≤ (1250 / (4 - α²)²) √ε`,
and in particular both are bounded by explicit multiples of `(sin⁻¹ θ + cos⁻¹ θ)⁴ √ε`. -/
theorem psi_test {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (A₀ A₁ : Matrix ιA ιA ℂ) (B₀ B₁ : Matrix ιB ιB ℂ)
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hviol : tiltedCHSHBound α - ε ≤
      (star ψ.ofLp ⬝ᵥ (applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁) ψ).ofLp).re) :
    ∃ (Z_B X_B : Matrix ιB ιB ℂ),
      IsReflection Z_B ∧ IsReflection X_B ∧
      ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ‖ ≤
        (64 / (4 - α ^ 2)) * Real.sqrt ε ∧
      ‖applyOp ((Real.sin (tiltedAngle α) : ℂ) • (A₁ ⊗ₖ (1 + Z_B)) -
        (Real.cos (tiltedAngle α) : ℂ) • ((1 - A₀) ⊗ₖ X_B)) ψ‖ ≤
        (1250 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by
  set B := tiltedCHSHOp α A₀ A₁ B₀ B₁
  set b := tiltedCHSHBound α
  set θ := tiltedAngle α
  set cμ : ℝ := b / 4
  set sμ : ℝ := Real.sqrt ((4 - α ^ 2) / 8)
  set K := ((2 * α : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
    B * (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ))
  set M₂ := anticommutator A₀ A₁ ⊗ₖ (1 : Matrix ιB ιB ℂ)
  set D_B : Matrix ιB ιB ℂ := (2 : ℂ) • anticommutator B₀ B₁ - ((α ^ 2 : ℝ) : ℂ) • 1
  have h4ma : 0 < 4 - α ^ 2 := by nlinarith
  have h4pa : 0 < 4 + α ^ 2 := by positivity
  have hb_pos : 0 < b := tiltedCHSHBound_pos α
  have hb_lt4 : b < 4 := tiltedCHSHBound_lt_four hα2 hα0
  have hb_gt2 : 2 < b := by
    have h := two_sqrt_two_lt_tiltedCHSHBound hα0
    have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have hb_sq : b ^ 2 = 8 + 2 * α ^ 2 := tiltedCHSHBound_sq α
  have hcμ_pos : 0 < cμ := by positivity
  have hsμ_pos : 0 < sμ := Real.sqrt_pos.mpr (by positivity)
  have h4cμ2 : 4 * cμ ^ 2 = (4 + α ^ 2) / 2 := by dsimp only [cμ]; nlinarith
  have h4sμ2 : 4 * sμ ^ 2 = (4 - α ^ 2) / 2 := by
    have : sμ ^ 2 = (4 - α ^ 2) / 8 := Real.sq_sqrt (by positivity)
    linarith
  obtain ⟨he1, he2, hM2_bound, hDB_bound⟩ :=
    psi_test_core_bounds hα0 hα2 hψ A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hε hviol
  -- Step 4: Define Z̃_B, X̃_B and their spectral-sign reflections Z_B, X_B!
  let Zt : Matrix ιB ιB ℂ := (((2 * cμ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)
  let Xt : Matrix ιB ιB ℂ := (((2 * sμ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)
  have hZt_H : Zt.IsHermitian := by
    dsimp only [Zt]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, hB₀.conjTranspose_eq,
      hB₁.conjTranspose_eq, Complex.star_def, Complex.conj_ofReal]
  have hXt_H : Xt.IsHermitian := by
    dsimp only [Xt]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, hB₀.conjTranspose_eq,
      hB₁.conjTranspose_eq, Complex.star_def, Complex.conj_ofReal]
  let Z_B : Matrix ιB ιB ℂ := spectralSign hZt_H
  let X_B : Matrix ιB ιB ℂ := spectralSign hXt_H
  have hZB_refl : IsReflection Z_B := spectralSign_isReflection hZt_H
  have hXB_refl : IsReflection X_B := spectralSign_isReflection hXt_H
  -- Exact proportionality: Zt² - 1 = (1/(4+α²)) D_B and Xt² - 1 = -(1/(4-α²)) D_B!
  have hZt_sq_sub : Zt * Zt - 1 = (((4 + α ^ 2)⁻¹ : ℝ) : ℂ) • D_B := by
    dsimp only [Zt, D_B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hBp2 : (B₀ + B₁) * (B₀ + B₁) = (2 : ℂ) • 1 + anticommutator B₀ B₁ := by
      simp only [anticommutator_eq, add_mul, mul_add, hB₀.mul_self, hB₁.mul_self]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [hBp2]
    have hc : (((2 * cμ)⁻¹ : ℝ) : ℂ) * (((2 * cμ)⁻¹ : ℝ) : ℂ) =
        (((2 / (4 + α ^ 2) : ℝ) : ℂ)) := by
      norm_cast; field_simp [hcμ_pos.ne', h4pa.ne']
      have : (2 * cμ) ^ 2 = 4 * cμ ^ 2 := by ring
      linarith [h4cμ2]
    rw [hc, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    have h1c : ((2 / (4 + α ^ 2) : ℝ) : ℂ) * (2 : ℂ) - 1 =
        -((((4 + α ^ 2)⁻¹ : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ)) := by
      norm_cast; field_simp [h4pa.ne']; ring
    have h2c : ((2 / (4 + α ^ 2) : ℝ) : ℂ) = (((4 + α ^ 2)⁻¹ : ℝ) : ℂ) * (2 : ℂ) := by
      norm_cast; field_simp [h4pa.ne']
    have h1_sub : (((2 / (4 + α ^ 2) : ℝ) : ℂ) * 2) • (1 : Matrix ιB ιB ℂ) - 1 =
        (((2 / (4 + α ^ 2) : ℝ) : ℂ) * 2 - 1) • (1 : Matrix ιB ιB ℂ) := by
      rw [sub_smul, one_smul]
    calc (((2 / (4 + α ^ 2) : ℝ) : ℂ) * 2) • (1 : Matrix ιB ιB ℂ) +
          ((2 / (4 + α ^ 2) : ℝ) : ℂ) • anticommutator B₀ B₁ - 1
        = ((((2 / (4 + α ^ 2) : ℝ) : ℂ) * 2) • (1 : Matrix ιB ιB ℂ) - 1) +
          ((2 / (4 + α ^ 2) : ℝ) : ℂ) • anticommutator B₀ B₁ := by abel
      _ = (-((((4 + α ^ 2)⁻¹ : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ))) • (1 : Matrix ιB ιB ℂ) +
          ((((4 + α ^ 2)⁻¹ : ℝ) : ℂ) * 2) • anticommutator B₀ B₁ := by
          rw [h1_sub, h1c, h2c]
      _ = _ := by rw [neg_smul]; abel
  have hXt_sq_sub : Xt * Xt - 1 = (-(((4 - α ^ 2)⁻¹ : ℝ) : ℂ)) • D_B := by
    dsimp only [Xt, D_B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hBm2 : (B₀ - B₁) * (B₀ - B₁) = (2 : ℂ) • 1 - anticommutator B₀ B₁ := by
      simp only [anticommutator_eq, sub_mul, mul_sub, hB₀.mul_self, hB₁.mul_self]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [hBm2]
    have hc : (((2 * sμ)⁻¹ : ℝ) : ℂ) * (((2 * sμ)⁻¹ : ℝ) : ℂ) =
        (((2 / (4 - α ^ 2) : ℝ) : ℂ)) := by
      norm_cast; field_simp [hsμ_pos.ne', h4ma.ne']
      have : (2 * sμ) ^ 2 = 4 * sμ ^ 2 := by ring
      linarith [h4sμ2]
    rw [hc, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    have h1c : ((2 / (4 - α ^ 2) : ℝ) : ℂ) * (2 : ℂ) - 1 =
        -(-(((4 - α ^ 2)⁻¹ : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ)) := by
      norm_cast; field_simp [h4ma.ne']; ring
    have h2c : -((2 / (4 - α ^ 2) : ℝ) : ℂ) = (-(((4 - α ^ 2)⁻¹ : ℝ) : ℂ)) * (2 : ℂ) := by
      norm_cast; field_simp [h4ma.ne']
    have h1_sub : (((2 / (4 - α ^ 2) : ℝ) : ℂ) * 2) • (1 : Matrix ιB ιB ℂ) - 1 =
        (((2 / (4 - α ^ 2) : ℝ) : ℂ) * 2 - 1) • (1 : Matrix ιB ιB ℂ) := by
      rw [sub_smul, one_smul]
    calc (((2 / (4 - α ^ 2) : ℝ) : ℂ) * 2) • (1 : Matrix ιB ιB ℂ) -
          ((2 / (4 - α ^ 2) : ℝ) : ℂ) • anticommutator B₀ B₁ - 1
        = ((((2 / (4 - α ^ 2) : ℝ) : ℂ) * 2) • (1 : Matrix ιB ιB ℂ) - 1) +
          (-((2 / (4 - α ^ 2) : ℝ) : ℂ)) • anticommutator B₀ B₁ := by rw [neg_smul]; abel
      _ = (-(-(((4 - α ^ 2)⁻¹ : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ))) • (1 : Matrix ιB ιB ℂ) +
          ((-(((4 - α ^ 2)⁻¹ : ℝ) : ℂ)) * 2) • anticommutator B₀ B₁ := by
          rw [h1_sub, h1c, h2c]
      _ = _ := by rw [neg_smul]; abel
  have hZt_round : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Zt - Z_B)) ψ‖ ≤
      (24 / (4 - α ^ 2)) * Real.sqrt ε := by
    calc ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Zt - Z_B)) ψ‖
        ≤ ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Zt * Zt - 1)) ψ‖ :=
          norm_applyOp_sub_spectralSign_le hZt_H ψ
      _ = (4 + α ^ 2)⁻¹ * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖ := by
          rw [hZt_sq_sub, kronecker_smul, applyOp_smul, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (4 : ℝ)⁻¹ * ((96 / (4 - α ^ 2)) * Real.sqrt ε) := by
          have hinv : (4 + α ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) (by linarith [sq_nonneg α])
          exact mul_le_mul hinv hDB_bound (norm_nonneg _) (by positivity)
      _ = (24 / (4 - α ^ 2)) * Real.sqrt ε := by ring
  have hXt_round : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Xt - X_B)) ψ‖ ≤
      (96 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by
    calc ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Xt - X_B)) ψ‖
        ≤ ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Xt * Xt - 1)) ψ‖ :=
          norm_applyOp_sub_spectralSign_le hXt_H ψ
      _ = (4 - α ^ 2)⁻¹ * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ D_B) ψ‖ := by
          rw [hXt_sq_sub, kronecker_smul, applyOp_smul, norm_smul, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (4 - α ^ 2)⁻¹ * ((96 / (4 - α ^ 2)) * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left hDB_bound (by positivity)
      _ = (96 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by field_simp [h4ma.ne']
  -- Step 5: Eq. (eq:s-z-close) via {A₀, B_α} = 2 α I + 2(B₀+B₁) + {A₀, A₁}(B₀-B₁)
  have hA0_Zt : ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ‖ ≤
      (36 / (4 - α ^ 2)) * Real.sqrt ε := by
    have hanti_B : (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((b : ℂ) • 1 - B) + K =
        (b : ℂ) • (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) -
        anticommutator A₀ A₁ ⊗ₖ (B₀ - B₁) := by
      dsimp only [K, B, Zt]
      rw [tiltedCHSHOp_eq]
      have h2b : (b : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((((2 * cμ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁))) =
          (2 : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁)) := by
        rw [kronecker_smul, smul_smul]
        congr 1; norm_cast; dsimp only [cμ]; field_simp [hb_pos.ne']; ring
      rw [smul_sub, h2b]
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← mul_kronecker_mul, hA₀.mul_self, Matrix.mul_one, Matrix.one_mul,
        one_kronecker_one, anticommutator_eq, add_kronecker]
      have h2a : ((2 * α : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
          (α : ℂ) • 1 - (α : ℂ) • 1 = 0 := by
        rw [← sub_smul, ← sub_smul, show ((2 * α : ℝ) : ℂ) - (α : ℂ) - (α : ℂ) = 0 by
          push_cast; ring, zero_smul]
      have h2bp : (1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁) + (1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁) =
          (2 : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁)) := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      calc _
          = (((2 * α : ℝ) : ℂ) • 1 - (α : ℂ) • 1 - (α : ℂ) • 1) +
            (b : ℂ) • (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) -
            ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁) + (1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁)) -
            ((A₀ * A₁) ⊗ₖ (B₀ - B₁) + (A₁ * A₀) ⊗ₖ (B₀ - B₁)) := by abel
        _ = _ := by rw [h2a, zero_add, h2bp]
    have hrearr : (b : ℂ) • applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ =
        applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) (applyOp ((b : ℂ) • 1 - B) ψ) + applyOp K ψ +
        applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ - B₁)) (applyOp M₂ ψ) := by
      have h := congrArg (fun M => applyOp M ψ) hanti_B
      conv_lhs at h => rw [applyOp_add, applyOp_mul]
      conv_rhs at h => rw [applyOp_sub, applyOp_smul]
      have hcomm : applyOp (anticommutator A₀ A₁ ⊗ₖ (B₀ - B₁)) ψ =
          applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ - B₁)) (applyOp M₂ ψ) := by
        dsimp only [M₂]; rw [← applyOp_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hcomm] at h
      exact eq_add_of_sub_eq h.symm
    have hBm_norm (v : EuclideanSpace ℂ (ιA × ιB)) :
        ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ - B₁)) v‖ ≤ 2 * ‖v‖ := by
      rw [kronecker_sub, applyOp_sub]
      calc ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₀) v - applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₁) v‖
          ≤ ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₀) v‖ + ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₁) v‖ :=
            norm_sub_le _ _
        _ = 2 * ‖v‖ := by
            rw [norm_applyOp_reflection (IsReflection.one.kronecker hB₀),
              norm_applyOp_reflection (IsReflection.one.kronecker hB₁)]; ring
    have hnorm_lhs : b * ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ‖ ≤
        (6 + 48 / (4 - α ^ 2)) * Real.sqrt ε := by
      have h1 : b * ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ‖ =
          ‖(b : ℂ) • applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
      rw [h1, hrearr]
      refine le_trans (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
      rw [norm_applyOp_reflection (hA₀.kronecker IsReflection.one)]
      have h3 := le_trans (hBm_norm (applyOp M₂ ψ))
        (mul_le_mul_of_nonneg_left hM2_bound zero_le_two)
      have h4 : 2 * ((24 / (4 - α ^ 2)) * Real.sqrt ε) = (48 / (4 - α ^ 2)) * Real.sqrt ε := by
        ring
      linarith [he1, he2, h3, h4]
    have h6le : 6 + 48 / (4 - α ^ 2) ≤ 72 / (4 - α ^ 2) := by
      have : 6 * (4 - α ^ 2) ≤ 24 := by linarith [sq_nonneg α]
      rw [le_div_iff₀ h4ma] at *
      have hsum : (6 + 48 / (4 - α ^ 2)) * (4 - α ^ 2) = 6 * (4 - α ^ 2) + 48 := by
        field_simp [h4ma.ne']
      linarith
    have h2n : 2 * ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ‖ ≤
        (72 / (4 - α ^ 2)) * Real.sqrt ε := by
      have := le_trans (mul_le_mul_of_nonneg_right hb_gt2.le (norm_nonneg _)) hnorm_lhs
      have := mul_le_mul_of_nonneg_right h6le (Real.sqrt_nonneg ε)
      linarith
    have hhalf : (72 / (4 - α ^ 2)) * Real.sqrt ε = 2 * ((36 / (4 - α ^ 2)) * Real.sqrt ε) := by
      ring
    linarith
  have hZ_close : ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ‖ ≤
      (64 / (4 - α ^ 2)) * Real.sqrt ε := by
    have hsplit : applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ =
        applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ +
        applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Zt - Z_B)) ψ := by
      rw [← applyOp_add, kronecker_sub]; congr 1; abel
    rw [hsplit]
    have htri := norm_add_le
      (applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ)
      (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Zt - Z_B)) ψ)
    have h60 : (36 / (4 - α ^ 2)) * Real.sqrt ε + (24 / (4 - α ^ 2)) * Real.sqrt ε ≤
        (64 / (4 - α ^ 2)) * Real.sqrt ε := by
      have h60le : (60 / (4 - α ^ 2)) ≤ (64 / (4 - α ^ 2)) :=
        div_le_div_of_nonneg_right (by norm_num) h4ma.le
      have h60m := mul_le_mul_of_nonneg_right h60le (Real.sqrt_nonneg ε)
      linarith [show (36 / (4 - α ^ 2)) * Real.sqrt ε + (24 / (4 - α ^ 2)) * Real.sqrt ε =
        (60 / (4 - α ^ 2)) * Real.sqrt ε by ring]
    linarith
  -- Step 6: Eq. (eq:s-x-close-1) without dividing by sμ!
  obtain ⟨_, hθ_lt, _, hcos2, hsin2, hsin_pos, hcos_pos⟩ := tiltedAngle_props hα0 hα2
  have hcos_gt : (1 / 2 : ℝ) < Real.cos θ := by
    have hpi3 : Real.pi / 4 < Real.pi / 3 := by linarith [Real.pi_pos]
    have hlt : θ < Real.pi / 3 := lt_trans hθ_lt hpi3
    have hanti := Real.cos_lt_cos_of_nonneg_of_le_pi
      (le_of_lt (tiltedAngle_props hα0 hα2).1) (by linarith [Real.pi_pos]) hlt
    rwa [Real.cos_pi_div_three] at hanti
  have h2cμ_cos2 : 2 * cμ * Real.cos (2 * θ) = α := by
    rw [hcos2]; dsimp only [cμ, b]; field_simp [(tiltedCHSHBound_pos α).ne']; norm_num
  have h2sμ_eq : 2 * sμ = 4 * cμ * Real.sin θ * Real.cos θ := by
    have h1 : 2 * cμ * Real.sin (2 * θ) = 2 * sμ := by
      rw [hsin2]
      have hl : 0 ≤ 2 * cμ * Real.sqrt ((4 - α ^ 2) / (4 + α ^ 2)) := by positivity
      have hr : 0 ≤ 2 * sμ := by positivity
      apply (sq_eq_sq₀ hl hr).mp
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (2 : ℝ) ^ 2 = 4 by norm_num, h4cμ2, h4sμ2]
      field_simp [h4pa.ne']
    rw [← h1, Real.sin_two_mul]; ring
  have h1pc2 : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by
    rw [Real.cos_two_mul]; ring
  -- Core algebraic identity for (4 cμ cos θ) * [sin θ A₁ (1 + A₀) Xt - cos θ (1 - A₀)]!
  have hX_alg :
      ((4 * cμ * Real.cos θ : ℝ) : ℂ) •
        ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
          (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) =
      ((2 * sμ : ℝ) : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Xt) +
      ((2 * cμ : ℝ) : ℂ) • ((((1 - A₀) * A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
        (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt)) -
      ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((b : ℂ) • 1 - B) := by
    have hBp_Zt : B₀ + B₁ = ((2 * cμ : ℝ) : ℂ) • Zt := by
      dsimp only [Zt]; rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ (by positivity), one_smul]
    have hBm_Xt : B₀ - B₁ = ((2 * sμ : ℝ) : ℂ) • Xt := by
      dsimp only [Xt]; rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ (by positivity), one_smul]
    have h1mA_A1 : (1 - A₀) * A₁ = A₁ * (1 + A₀) - anticommutator A₀ A₁ := by
      simp only [anticommutator_eq, sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    have h1mA_A0 : (1 - A₀) * A₀ = -(1 - A₀) := by
      simp only [sub_mul, Matrix.one_mul, hA₀.mul_self]; abel
    have hB_exp : B = (α : ℂ) • (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) +
        ((2 * cμ : ℝ) : ℂ) • (A₀ ⊗ₖ Zt) + ((2 * sμ : ℝ) : ℂ) • (A₁ ⊗ₖ Xt) := by
      dsimp only [B]
      rw [tiltedCHSHOp_eq, hBp_Zt, hBm_Xt, kronecker_smul _ A₀ Zt, kronecker_smul _ A₁ Xt]
    have hc_sin : ((4 * cμ * Real.cos θ : ℝ) : ℂ) * (Real.sin θ : ℂ) = ((2 * sμ : ℝ) : ℂ) := by
      norm_cast; linarith [h2sμ_eq]
    have hc_cos : ((4 * cμ * Real.cos θ : ℝ) : ℂ) * (Real.cos θ : ℂ) =
        ((2 * cμ + α : ℝ) : ℂ) := by
      norm_cast; linear_combination -2 * cμ * h1pc2 + h2cμ_cos2
    have h4cm : (b : ℂ) = ((4 * cμ : ℝ) : ℂ) := by dsimp only [cμ]; push_cast; ring
    rw [smul_sub, smul_smul, smul_smul, hc_sin, hc_cos, hB_exp, h4cm, h1mA_A0]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
    simp only [Matrix.neg_mul, h1mA_A0, neg_neg, h1mA_A1, neg_kronecker (1 - A₀),
      sub_kronecker (A₁ * (1 + A₀)), smul_sub, smul_neg]
    have hA1_1pA0 : A₁ * (1 + A₀) = A₁ + A₁ * A₀ := by rw [mul_add, Matrix.mul_one]
    have hcomb : ((4 * cμ : ℝ) : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) -
        ((2 * cμ : ℝ) : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) +
        (α : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) =
        ((2 * cμ + α : ℝ) : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) := by
      rw [← sub_smul, ← add_smul]; congr 1; push_cast; ring
    rw [hA1_1pA0, ← hcomb]; abel
  -- Norm bound on ‖(sin θ A₁ (1 + A₀) Xt - cos θ (1 - A₀)) ψ‖!
  have h1mA_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
    rw [sub_kronecker, one_kronecker_one, applyOp_sub, applyOp_one]
    calc ‖v - applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖
        ≤ ‖v‖ + ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (hA₀.kronecker IsReflection.one)]; ring
  have h1pA_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
    rw [show (A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
        (A₁ ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((1 + A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
        rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul,
      norm_applyOp_reflection (hA₁.kronecker IsReflection.one), add_kronecker, one_kronecker_one,
      applyOp_add, applyOp_one]
    calc ‖v + applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖
        ≤ ‖v‖ + ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ := norm_add_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (hA₀.kronecker IsReflection.one)]; ring
  have hX_pre : ‖applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
      (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ≤
      (198 / (4 - α ^ 2)) * Real.sqrt ε := by
    have h4c_gt : 1 < 4 * cμ * Real.cos θ := by
      have : 4 * cμ = b := by dsimp only [cμ]; ring
      have hmul : (2 : ℝ) * (1 / 2) < (4 * cμ) * Real.cos θ :=
        mul_lt_mul'' (by linarith) hcos_gt (by norm_num) (by norm_num)
      linarith
    have hmul_eq : (4 * cμ * Real.cos θ) *
        ‖applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
          (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ =
        ‖applyOp (((4 * cμ * Real.cos θ : ℝ) : ℂ) •
          ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
            (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)))) ψ‖ := by
      rw [applyOp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hterm1 : ‖applyOp (((2 * sμ : ℝ) : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Xt)) ψ‖ ≤
        (48 / (4 - α ^ 2)) * Real.sqrt ε := by
      have heq : ((2 * sμ : ℝ) : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Xt) =
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ - B₁)) * M₂ := by
        dsimp only [Xt, M₂]
        rw [kronecker_smul, smul_smul, show ((2 * sμ : ℝ) : ℂ) * (((2 * sμ)⁻¹ : ℝ) : ℂ) = 1 by
          norm_cast; exact mul_inv_cancel₀ (by positivity), one_smul, ← mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]
      rw [heq, applyOp_mul, kronecker_sub, applyOp_sub]
      have h2 := norm_sub_le (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₀) (applyOp M₂ ψ))
        (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ B₁) (applyOp M₂ ψ))
      rw [norm_applyOp_reflection (IsReflection.one.kronecker hB₀),
        norm_applyOp_reflection (IsReflection.one.kronecker hB₁)] at h2
      have h48 : (24 / (4 - α ^ 2)) * Real.sqrt ε + (24 / (4 - α ^ 2)) * Real.sqrt ε =
          (48 / (4 - α ^ 2)) * Real.sqrt ε := by ring
      linarith [hM2_bound, h2, h48]
    have hterm2 : ‖applyOp (((2 * cμ : ℝ) : ℂ) • ((((1 - A₀) * A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
        (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt))) ψ‖ ≤
        (144 / (4 - α ^ 2)) * Real.sqrt ε := by
      have hneg : (1 - A₀) * A₀ = -(1 - A₀) := by
        simp only [sub_mul, Matrix.one_mul, hA₀.mul_self]; abel
      rw [hneg, neg_kronecker, Matrix.neg_mul, smul_neg, applyOp_neg, norm_neg, applyOp_smul,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), applyOp_mul]
      have hle := h1mA_op (applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ)
      have h2cm_le : 2 * cμ ≤ 2 := by dsimp only [cμ]; linarith
      calc (2 * cμ) * ‖applyOp ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))
              (applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Zt) ψ)‖
          ≤ 2 * (2 * ((36 / (4 - α ^ 2)) * Real.sqrt ε)) := by
            have h1 := le_trans hle (mul_le_mul_of_nonneg_left hA0_Zt zero_le_two)
            exact mul_le_mul h2cm_le h1 (norm_nonneg _) zero_le_two
        _ = (144 / (4 - α ^ 2)) * Real.sqrt ε := by ring
    have hterm3 : ‖applyOp (((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((b : ℂ) • 1 - B)) ψ‖ ≤
        (24 / (4 - α ^ 2)) * Real.sqrt ε := by
      rw [applyOp_mul]
      have hle := h1mA_op (applyOp ((b : ℂ) • 1 - B) ψ)
      have h6 : 6 ≤ 24 / (4 - α ^ 2) := by
        rw [le_div_iff₀ h4ma]; linarith [sq_nonneg α]
      calc ‖applyOp ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ)) (applyOp ((b : ℂ) • 1 - B) ψ)‖
          ≤ 2 * (3 * Real.sqrt ε) := by linarith [hle, he1]
        _ = 6 * Real.sqrt ε := by ring
        _ ≤ (24 / (4 - α ^ 2)) * Real.sqrt ε :=
            mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg ε)
    -- Wait: 48 + 144 + 24 = 216, and 4 cμ cos θ > √2 (since b > 2√2 and cos θ > 1/2),
    -- so 216 / √2 < 153 < 198!
    have h4c_gt_sq2 : 11 / 10 < 4 * cμ * Real.cos θ := by
      have h1 : 4 * cμ = b := by dsimp only [cμ]; ring
      have h2 := two_sqrt_two_lt_tiltedCHSHBound hα0
      have hs2 : 14 / 10 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
      have h3 : (28 / 10 : ℝ) < 4 * cμ := by linarith
      have h4 : (28 / 10 : ℝ) * (1 / 2) < (4 * cμ) * Real.cos θ :=
        mul_lt_mul'' h3 hcos_gt (by norm_num) (by norm_num)
      linarith
    have hbound_tot : (4 * cμ * Real.cos θ) *
        ‖applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
          (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ≤
        (216 / (4 - α ^ 2)) * Real.sqrt ε := by
      rw [hmul_eq, hX_alg, applyOp_sub, applyOp_add]
      refine le_trans (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
      have hsum : (48 / (4 - α ^ 2)) * Real.sqrt ε + (144 / (4 - α ^ 2)) * Real.sqrt ε +
          (24 / (4 - α ^ 2)) * Real.sqrt ε = (216 / (4 - α ^ 2)) * Real.sqrt ε := by ring
      linarith [hterm1, hterm2, hterm3, hsum]
    have h11 : (11 / 10 : ℝ) * ‖applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
        (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ≤
        (216 / (4 - α ^ 2)) * Real.sqrt ε :=
      le_trans (mul_le_mul_of_nonneg_right h4c_gt_sq2.le (norm_nonneg _)) hbound_tot
    have h198 : 216 / (11 / 10 : ℝ) ≤ 198 := by norm_num
    have hq : 0 ≤ Real.sqrt ε / (4 - α ^ 2) := div_nonneg (Real.sqrt_nonneg ε) h4ma.le
    have hmul := mul_le_mul_of_nonneg_right h198 hq
    have heq1 : (216 / (4 - α ^ 2)) * Real.sqrt ε = 216 * (Real.sqrt ε / (4 - α ^ 2)) := by ring
    have heq2 : (198 / (4 - α ^ 2)) * Real.sqrt ε = 198 * (Real.sqrt ε / (4 - α ^ 2)) := by ring
    linarith
  -- Step 7: Replace Xt by X_B, multiply on left by (1 ⊗ X_B), and replace (1 + A₀) by (1 + Z_B)!
  have hX_close : ‖applyOp ((Real.sin θ : ℂ) • (A₁ ⊗ₖ (1 + Z_B)) -
      (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ X_B)) ψ‖ ≤ (1250 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by
    have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    -- First replace Xt by X_B:
    have hstep1 : ‖applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ X_B) -
        (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ≤
        (198 / (4 - α ^ 2) + 192 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by
      have hsp : applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ X_B) -
            (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ =
          applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ Xt) -
            (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ -
          (Real.sin θ : ℂ) • applyOp ((A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ))
            (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Xt - X_B)) ψ) := by
        rw [← applyOp_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← applyOp_smul,
          ← applyOp_sub, kronecker_sub, smul_sub]
        congr 1; abel
      rw [hsp]
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos]
      have h2 := h1pA_op (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Xt - X_B)) ψ)
      have h3 : Real.sin θ * ‖applyOp ((A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ))
          (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Xt - X_B)) ψ)‖ ≤
          (192 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by
        calc Real.sin θ * _ ≤ 1 * (2 * ((96 / (4 - α ^ 2) ^ 2) * Real.sqrt ε)) :=
              mul_le_mul hsin_le1 (le_trans h2 (mul_le_mul_of_nonneg_left hXt_round zero_le_two))
                (norm_nonneg _) zero_le_one
          _ = (192 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by ring
      linarith [hX_pre, h3]
    -- Multiply on the left by reflection (1 ⊗ X_B): X_B² = 1!
    have hstep2 : ‖applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) -
        (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ X_B)) ψ‖ ≤
        (198 / (4 - α ^ 2) + 192 / (4 - α ^ 2) ^ 2) * Real.sqrt ε := by
      have heq : (Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) -
          (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ X_B) =
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) *
            ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ X_B) -
              (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ (1 : Matrix ιB ιB ℂ))) := by
        simp only [Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul,
          hXB_refl.mul_self, Matrix.mul_one]
      rw [heq, applyOp_mul, norm_applyOp_reflection (IsReflection.one.kronecker hXB_refl)]
      exact hstep1
    -- Finally replace (1 + A₀) by (1 + Z_B)!
    have hsp2 : applyOp ((Real.sin θ : ℂ) • (A₁ ⊗ₖ (1 + Z_B)) -
          (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ X_B)) ψ =
        applyOp ((Real.sin θ : ℂ) • ((A₁ * (1 + A₀)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) -
          (Real.cos θ : ℂ) • ((1 - A₀) ⊗ₖ X_B)) ψ -
        (Real.sin θ : ℂ) • applyOp (A₁ ⊗ₖ (1 : Matrix ιB ιB ℂ))
          (applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ) := by
      rw [← applyOp_mul, ← applyOp_smul, ← applyOp_sub]
      congr 1
      simp only [Matrix.mul_sub, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, mul_add,
        add_kronecker, kronecker_add, smul_add, smul_sub]
      abel
    rw [hsp2]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos,
      norm_applyOp_reflection (hA₁.kronecker IsReflection.one)]
    have hsinZ : Real.sin θ *
        ‖applyOp (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ‖ ≤
        (64 / (4 - α ^ 2)) * Real.sqrt ε := by
      have h1 := mul_le_mul hsin_le1 hZ_close (norm_nonneg _) zero_le_one
      linarith
    have hcoeff : 198 / (4 - α ^ 2) + 192 / (4 - α ^ 2) ^ 2 + 64 / (4 - α ^ 2) ≤
        1250 / (4 - α ^ 2) ^ 2 := by
      have h4le : 4 - α ^ 2 ≤ 4 := by linarith [sq_nonneg α]
      have hnum : 198 / (4 - α ^ 2) + 192 / (4 - α ^ 2) ^ 2 + 64 / (4 - α ^ 2) =
          (262 * (4 - α ^ 2) + 192) / (4 - α ^ 2) ^ 2 := by
        field_simp [h4ma.ne']; ring
      rw [hnum]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg ε)
    linarith [hstep2, hsinZ, hmul_c]
  refine ⟨Z_B, X_B, hZB_refl, hXB_refl, hZ_close, hX_close⟩

end Papers.arxiv_1610_00771
