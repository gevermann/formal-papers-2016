module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import PaperLib.LinearAlgebra.Permanent.Multidimensional

import PaperLib.Analysis.Complex.ConeAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Zero-Free Disks for Permanents, Hafnians, and Multidimensional Permanents

This module formalizes Barvinok's conical geometry lemma and zero-free $\ell^\infty$-disk theorems
for complex permanents, symmetric complex hafnians, and multidimensional permanents of tensors,
together with sharpness counterexamples and explicit dimension-dependent radius bounds, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1601_07518.norm_sum_cone_ge`,
  `Papers.arxiv_1601_07518.ne_zero_and_angle_cone_le`:
  conical lower bound on sums of complex numbers and multiplicative-perturbation angle bound.
* `Papers.arxiv_1601_07518.permanent_ne_zero_and_angle_le_of_dist_one_le_half`,
  `Papers.arxiv_1601_07518.permanent_ne_zero_of_dist_one_le_half`:
  single-row/column angle invariant and nonvanishing of $\mathrm{per}\, Z$ on the closed disk
  $|1 - z_{ij}| \le 1 / 2$.
* `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix`,
  `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix_def`,
  `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix_apply`,
  `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix_dist_one`,
  `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix_permanent_eq_zero`,
  `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix_kronecker_allOnes_permanent_eq_zero`,
  `Papers.arxiv_1601_07518.sharpTwoByTwoMatrix_kronecker_allOnes_dist_one`:
  sharpness counterexample at radius $\sqrt{2} / 2$ and Bukh's Kronecker extension $A \otimes J_m$
  for odd $m$.
* `Papers.arxiv_1601_07518.hafnian_succ_eq_sum`,
  `Papers.arxiv_1601_07518.hafnian_ne_zero_and_angle_le_of_dist_one_le_half`,
  `Papers.arxiv_1601_07518.hafnian_ne_zero_of_dist_one_le_half`:
  row-$0$ hafnian cofactor expansion, single-row-and-column angle invariant, and nonvanishing of
  $\mathrm{haf}\, Z$ for $2n \times 2n$ symmetric complex matrices with $|1 - z_{ij}| \le 1 / 2$.
* `Papers.arxiv_1601_07518.etaDisk`, `Papers.arxiv_1601_07518.etaDisk_def`,
  `Papers.arxiv_1601_07518.etaDisk_pos_lt_one`,
  `Papers.arxiv_1601_07518.multiperm_ne_zero_and_angle_le_of_dist_one_le`,
  `Papers.arxiv_1601_07518.multiperm_ne_zero_of_dist_one_le`:
  radius function $\eta_d(\theta) = \sin(\theta / 2) \cos((d - 1)\theta / 2)$, slice angle
  invariant, and nonvanishing of multidimensional permanents on the closed $\eta_d$-disk.
* `Papers.arxiv_1601_07518.etaDisk_two_witness`,
  `Papers.arxiv_1601_07518.etaDisk_three_witness`,
  `Papers.arxiv_1601_07518.etaDisk_four_witness`,
  `Papers.arxiv_1601_07518.etaDisk_omega_inv_dim`:
  explicit radius witnesses for $d = 2, 3, 4$ and asymptotic $\Omega(1 / d)$ bound.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
* Lemma 4.1: `norm_sum_cone_ge`, `ne_zero_and_angle_cone_le`.
* Theorem 1.3 and Section 4.1:
  `permanent_ne_zero_and_angle_le_of_dist_one_le_half`,
  `permanent_ne_zero_of_dist_one_le_half`, `sharpTwoByTwoMatrix`,
  `sharpTwoByTwoMatrix_dist_one`, `sharpTwoByTwoMatrix_permanent_eq_zero`,
  `sharpTwoByTwoMatrix_kronecker_allOnes_permanent_eq_zero`.
* Theorem 2.3 and Section 4.2:
  `hafnian_ne_zero_and_angle_le_of_dist_one_le_half`,
  `hafnian_ne_zero_of_dist_one_le_half`.
* Theorem 3.1 and Section 4.3:
  `etaDisk`, `etaDisk_pos_lt_one`, `multiperm_ne_zero_and_angle_le_of_dist_one_le`,
  `multiperm_ne_zero_of_dist_one_le`, `etaDisk_two_witness`, `etaDisk_three_witness`,
  `etaDisk_four_witness`, `etaDisk_omega_inv_dim`.
-/

public section

namespace Papers.arxiv_1601_07518

open InnerProductGeometry

/-! ### 1. Conical Geometry and Perturbation Angle Lemma -/

/-- For a finite family of nonzero complex numbers with pairwise angles at most `θ < 2 * π / 3`,
the norm of their sum is at least `Real.cos (θ / 2)` times the sum of their norms. -/
theorem norm_sum_cone_ge {n : ℕ} (u : Fin n → ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 2 * Real.pi / 3) (hu : ∀ i, u i ≠ 0) (hangle : ∀ i j, angle (u i) (u j) ≤ θ) :
    Real.cos (θ / 2) * ∑ i, ‖u i‖ ≤ ‖∑ i, u i‖ :=
  Complex.norm_sum_fin_ge_cos_half_mul_sum_norm u hθ0 hθ hu hangle

/-- For a nonempty finite family of nonzero complex numbers with pairwise angles at most
`θ < 2 * π / 3` and complex multipliers within `η < Real.cos (θ / 2)` of `1`, both weighted sums
are nonzero and their angle is at most `2 * Real.arcsin (η / Real.cos (θ / 2))`. -/
theorem ne_zero_and_angle_cone_le {n : ℕ} [NeZero n] (u α β : Fin n → ℂ) {θ η : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 2 * Real.pi / 3) (hη0 : 0 ≤ η) (hη : η < Real.cos (θ / 2))
    (hu : ∀ i, u i ≠ 0) (hangle : ∀ i j, angle (u i) (u j) ≤ θ)
    (hα : ∀ i, ‖1 - α i‖ ≤ η) (hβ : ∀ i, ‖1 - β i‖ ≤ η) :
    (∑ i, α i * u i) ≠ 0 ∧ (∑ i, β i * u i) ≠ 0 ∧
      angle (∑ i, α i * u i) (∑ i, β i * u i) ≤ 2 * Real.arcsin (η / Real.cos (θ / 2)) :=
  Complex.ne_zero_and_angle_fin_le_two_arcsin_of_cone u α β hθ0 hθ hη0 hη hu hangle hα hβ

/-! ### 2. Zero-Free Disk for Permanents and Sharpness Counterexamples -/

private theorem two_arcsin_half_le_pi_div_two :
    2 * Real.arcsin ((1 / 2 : ℝ) / Real.cos (0 / 2)) ≤ Real.pi / 2 := by
  have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [zero_div, Real.cos_zero, div_one, hhalf]
  linarith [Real.pi_pos]

private theorem two_arcsin_half_div_cos_pi_div_four :
    2 * Real.arcsin ((1 / 2 : ℝ) / Real.cos ((Real.pi / 2) / 2)) = Real.pi / 2 := by
  have hcos : Real.cos ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hdiv : (1 / 2 : ℝ) / (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  have harcsin : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_four
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hcos, hdiv, harcsin]
  ring

private theorem half_lt_cos_pi_div_four :
    (1 / 2 : ℝ) < Real.cos ((Real.pi / 2) / 2) := by
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private theorem permanent_succ_eq_sum {m : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    M.permanent =
      ∑ j : Fin (m + 2), M 0 j * (M.submatrix Fin.succ j.succAbove).permanent := by
  let T : Hypermatrix 2 (Fin (m + 2)) R := fun idx ↦ M (idx 0) (idx 1)
  rw [← Hypermatrix.permanent_fin_two M]
  change T.permanent = _
  rw [Hypermatrix.permanent_succ_eq_sum_cons_zero_tensorMinor T]
  refine Finset.sum_bij (fun tail _ ↦ tail 0) (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ _ t₂ _ h ↦ funext fun k ↦ by rw [Fin.eq_zero k]; exact h)
    (fun j _ ↦ ⟨fun _ ↦ j, Finset.mem_univ _, rfl⟩) (fun tail _ ↦ ?_)
  have hentry : T (Fin.cons 0 tail) = M 0 (tail 0) := rfl
  have hminor : Hypermatrix.tensorMinor T (Fin.cons 0 tail) =
      fun idx : Fin 2 → Fin (m + 1) ↦
        (M.submatrix Fin.succ (tail 0).succAbove) (idx 0) (idx 1) := by
    funext idx
    rw [Hypermatrix.tensorMinor_apply]
    have h0 : Fin.succAbove ((Fin.cons (0 : Fin (m + 2)) tail : Fin 2 → Fin (m + 2)) 0)
        (idx 0) = (idx 0).succ := by
      rw [Fin.cons_zero, Fin.succAbove_zero]
    have h1 : Fin.succAbove ((Fin.cons (0 : Fin (m + 2)) tail : Fin 2 → Fin (m + 2)) 1)
        (idx 1) = (tail 0).succAbove (idx 1) := by
      change Fin.succAbove
        ((Fin.cons (0 : Fin (m + 2)) tail : Fin 2 → Fin (m + 2)) (Fin.succ 0)) (idx 1) = _
      rw [Fin.cons_succ]
    simp only [T, Matrix.submatrix_apply, h0, h1]
  rw [hentry, hminor, Hypermatrix.permanent_fin_two]

private theorem permanent_ne_zero_and_angle_le_succ :
    ∀ m : ℕ, ∀ A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (∀ i j, ‖1 - A i j‖ ≤ (1 / 2 : ℝ)) →
      (∀ i j, ‖1 - B i j‖ ≤ (1 / 2 : ℝ)) →
      ((∃ i₀, ∀ i j, i ≠ i₀ → A i j = B i j) ∨ (∃ j₀, ∀ i j, j ≠ j₀ → A i j = B i j)) →
      A.permanent ≠ 0 ∧ B.permanent ≠ 0 ∧ angle A.permanent B.permanent ≤ Real.pi / 2 := by
  intro m
  induction m with
  | zero =>
    intro A B hA hB _
    have hcone := ne_zero_and_angle_cone_le (n := 1) (fun _ ↦ (1 : ℂ))
      (fun _ ↦ A 0 0) (fun _ ↦ B 0 0) (θ := 0) (η := 1 / 2)
      le_rfl (by linarith [Real.pi_pos]) (by norm_num)
      (by rw [zero_div, Real.cos_zero]; norm_num)
      (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ by rw [angle_self one_ne_zero])
      (fun _ ↦ hA 0 0) (fun _ ↦ hB 0 0)
    refine ⟨by simpa [Matrix.permanent_unique] using hcone.1,
      by simpa [Matrix.permanent_unique] using hcone.2.1, ?_⟩
    simpa [Matrix.permanent_unique] using hcone.2.2.trans two_arcsin_half_le_pi_div_two
  | succ m ih =>
    have hrow_step :
        ∀ A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
          (∀ i j, ‖1 - A i j‖ ≤ (1 / 2 : ℝ)) →
          (∀ i j, ‖1 - B i j‖ ≤ (1 / 2 : ℝ)) →
          (∀ i j, i ≠ 0 → A i j = B i j) →
          A.permanent ≠ 0 ∧ B.permanent ≠ 0 ∧ angle A.permanent B.permanent ≤ Real.pi / 2 := by
      intro A B hA hB hrow
      let T : Hypermatrix 2 (Fin (m + 2)) ℂ := fun idx ↦ A (idx 0) (idx 1)
      let M : Fin (m + 2) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        fun j ↦ A.submatrix Fin.succ j.succAbove
      let u : Fin (m + 2) → ℂ := fun j ↦ (M j).permanent
      have hM_bd : ∀ j r s, ‖1 - M j r s‖ ≤ (1 / 2 : ℝ) :=
        fun j r s ↦ hA r.succ (j.succAbove s)
      have hu_ne : ∀ j, u j ≠ 0 := fun j ↦
        (ih (M j) (M j) (hM_bd j) (hM_bd j) (Or.inl ⟨0, fun _ _ _ ↦ rfl⟩)).1
      have hu_ang : ∀ j₁ j₂, angle (u j₁) (u j₂) ≤ Real.pi / 2 := by
        intro j₁ j₂
        by_cases hj : j₁ = j₂
        · subst hj
          rw [angle_self (hu_ne j₁)]
          positivity
        · have hp : (![0, j₁] : Fin 2 → Fin (m + 2)) 1 ≠ j₂ := hj
          obtain ⟨e, c, hc⟩ :=
            Hypermatrix.exists_axisPerm_agreeOffSlice_tensorMinor T ![0, j₁] 1 hp
          let M₂' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (M j₂).submatrix id e
          have hM₂'_bd : ∀ r s, ‖1 - M₂' r s‖ ≤ (1 / 2 : ℝ) :=
            fun r s ↦ hM_bd j₂ r (e s)
          have hM_col : ∃ c₀, ∀ r s, s ≠ c₀ → M j₁ r s = M₂' r s := by
            refine ⟨c, fun r s hs ↦ ?_⟩
            have hT1 : Hypermatrix.tensorMinor T ![0, j₁] ![r, s] = M j₁ r s := by
              rw [Hypermatrix.tensorMinor_apply]
              have h0 : Fin.succAbove ((![0, j₁] : Fin 2 → Fin (m + 2)) 0)
                  ((![r, s] : Fin 2 → Fin (m + 1)) 0) = r.succ := by
                simp
              have h1' : Fin.succAbove ((![0, j₁] : Fin 2 → Fin (m + 2)) 1)
                  ((![r, s] : Fin 2 → Fin (m + 1)) 1) = j₁.succAbove s := rfl
              simp only [T, h0, h1', M, Matrix.submatrix_apply]
            have hT2 : Hypermatrix.tensorMinor T (Function.update ![0, j₁] 1 j₂)
                (Function.update (![r, s] : Fin 2 → Fin (m + 1)) 1
                  (e ((![r, s] : Fin 2 → Fin (m + 1)) 1))) = M₂' r s := by
              rw [Hypermatrix.tensorMinor_apply]
              have hupd0 : Function.update (![0, j₁] : Fin 2 → Fin (m + 2)) 1 j₂ 0 = 0 := rfl
              have hupd1 : Function.update (![0, j₁] : Fin 2 → Fin (m + 2)) 1 j₂ 1 = j₂ := rfl
              have hv0 : Function.update (![r, s] : Fin 2 → Fin (m + 1)) 1
                  (e ((![r, s] : Fin 2 → Fin (m + 1)) 1)) 0 = r := rfl
              have hv1 : Function.update (![r, s] : Fin 2 → Fin (m + 1)) 1
                  (e ((![r, s] : Fin 2 → Fin (m + 1)) 1)) 1 = e s := rfl
              simp only [T, hupd0, hupd1, hv0, hv1, Fin.succAbove_zero, M₂', M,
                Matrix.submatrix_apply, id_eq]
            have hidx1 : (![r, s] : Fin 2 → Fin (m + 1)) 1 ≠ c := hs
            have hagree := hc ![r, s] hidx1
            dsimp only at hagree
            rw [hT1, hT2] at hagree
            exact hagree
          have hih := ih (M j₁) M₂' (hM_bd j₁) hM₂'_bd (Or.inr hM_col)
          have hperm_eq : M₂'.permanent = (M j₂).permanent :=
            Matrix.permanent_permute_rows e (M j₂)
          simpa [u, hperm_eq] using hih.2.2
      have hB_minor : ∀ j, B.submatrix Fin.succ j.succAbove = M j := by
        intro j
        ext r s
        exact (hrow r.succ (j.succAbove s) (Fin.succ_ne_zero r)).symm
      have hcone := ne_zero_and_angle_cone_le u (A 0) (B 0)
        (by positivity) (by linarith [Real.pi_pos]) (by norm_num) half_lt_cos_pi_div_four
        hu_ne hu_ang (fun j ↦ hA 0 j) (fun j ↦ hB 0 j)
      rw [permanent_succ_eq_sum A, permanent_succ_eq_sum B]
      simp_rw [hB_minor]
      change (∑ j, A 0 j * u j) ≠ 0 ∧ (∑ j, B 0 j * u j) ≠ 0 ∧
        angle (∑ j, A 0 j * u j) (∑ j, B 0 j * u j) ≤ Real.pi / 2
      exact ⟨hcone.1, hcone.2.1, hcone.2.2.trans_eq two_arcsin_half_div_cos_pi_div_four⟩
    intro A B hA hB hdiff
    rcases hdiff with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
    · let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i₀
      have hres := hrow_step (A.submatrix σ id) (B.submatrix σ id)
        (fun i j ↦ hA (σ i) j) (fun i j ↦ hB (σ i) j)
        (fun i j hi ↦ hi₀ (σ i) j fun heq ↦
          hi (σ.injective (heq.trans (Equiv.swap_apply_left 0 i₀).symm)))
      rwa [Matrix.permanent_permute_cols σ A, Matrix.permanent_permute_cols σ B] at hres
    · let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 j₀
      have hres := hrow_step (A.transpose.submatrix σ id) (B.transpose.submatrix σ id)
        (fun i j ↦ hA j (σ i)) (fun i j ↦ hB j (σ i))
        (fun i j hi ↦ hj₀ j (σ i) fun heq ↦
          hi (σ.injective (heq.trans (Equiv.swap_apply_left 0 j₀).symm)))
      rwa [Matrix.permanent_permute_cols σ A.transpose,
        Matrix.permanent_permute_cols σ B.transpose,
        Matrix.permanent_transpose, Matrix.permanent_transpose] at hres

/-- If `A` and `B` are `n × n` complex matrices (`n ≥ 1`) whose entries lie within `1 / 2` of `1`
and which agree outside a single row or outside a single column, then `A.permanent ≠ 0`,
`B.permanent ≠ 0`, and `angle A.permanent B.permanent ≤ Real.pi / 2`. -/
theorem permanent_ne_zero_and_angle_le_of_dist_one_le_half {n : ℕ} [NeZero n]
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, ‖1 - A i j‖ ≤ (1 / 2 : ℝ))
    (hB : ∀ i j, ‖1 - B i j‖ ≤ (1 / 2 : ℝ))
    (hdiff : (∃ i₀, ∀ i j, i ≠ i₀ → A i j = B i j) ∨
      (∃ j₀, ∀ i j, j ≠ j₀ → A i j = B i j)) :
    A.permanent ≠ 0 ∧ B.permanent ≠ 0 ∧ angle A.permanent B.permanent ≤ Real.pi / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact permanent_ne_zero_and_angle_le_succ m A B hA hB hdiff

/-- Every `n × n` complex matrix `Z` satisfying `‖1 - Z i j‖ ≤ 1 / 2` for all `i, j` has
nonzero permanent. -/
theorem permanent_ne_zero_of_dist_one_le_half {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) :
    Z.permanent ≠ 0 := by
  cases n with
  | zero =>
    rw [Matrix.permanent_isEmpty]
    exact one_ne_zero
  | succ m =>
    exact (permanent_ne_zero_and_angle_le_of_dist_one_le_half Z Z hZ hZ
      (Or.inl ⟨0, fun _ _ _ ↦ rfl⟩)).1

/-- The `2 × 2` complex sharpness matrix with diagonal entries `(1 + I) / 2` and off-diagonal
entries `(1 - I) / 2`. -/
@[expose] noncomputable def sharpTwoByTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

/-- Definitional expansion of `sharpTwoByTwoMatrix`. -/
theorem sharpTwoByTwoMatrix_def :
    sharpTwoByTwoMatrix =
      Matrix.of fun i j ↦ if i = j then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 :=
  rfl

/-- Entrywise evaluation of `sharpTwoByTwoMatrix`. -/
@[simp, grind =]
theorem sharpTwoByTwoMatrix_apply (i j : Fin 2) :
    sharpTwoByTwoMatrix i j =
      if i = j then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 :=
  rfl

/-- Every entry of `sharpTwoByTwoMatrix` lies at distance `Real.sqrt 2 / 2` from `1`. -/
theorem sharpTwoByTwoMatrix_dist_one (i j : Fin 2) :
    ‖1 - sharpTwoByTwoMatrix i j‖ = Real.sqrt 2 / 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, div_pow, Real.sq_sqrt (by norm_num),
    sharpTwoByTwoMatrix_apply]
  split_ifs
  · have hsub : (1 : ℂ) - (1 + Complex.I) / 2 =
        ((1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.normSq_apply]
    simp
    norm_num
  · have hsub : (1 : ℂ) - (1 - Complex.I) / 2 =
        ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.normSq_apply]
    simp
    norm_num

/-- The `2 × 2` matrix `sharpTwoByTwoMatrix` has permanent `0`. -/
theorem sharpTwoByTwoMatrix_permanent_eq_zero :
    sharpTwoByTwoMatrix.permanent = 0 := by
  rw [Matrix.permanent,
    show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, sharpTwoByTwoMatrix_apply]
  apply Complex.ext <;> simp <;> norm_num

private theorem fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem fin_two_filter_card_sum {m : ℕ} (f : Fin m → Fin 2) :
    (Finset.univ.filter fun s ↦ f s = 0).card +
      (Finset.univ.filter fun s ↦ f s = 1).card = m := by
  have hdisj : Disjoint (Finset.univ.filter fun s ↦ f s = 0)
      (Finset.univ.filter fun s ↦ f s = 1) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    rw [Finset.mem_filter] at hs0 hs1
    exact Fin.zero_ne_one (hs0.2.symm.trans hs1.2)
  have hunion : (Finset.univ.filter fun s ↦ f s = 0) ∪
      (Finset.univ.filter fun s ↦ f s = 1) = Finset.univ := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin_two_eq_zero_or_one (f s)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private theorem fin_two_prod_ite {m : ℕ} (f : Fin m → Fin 2) (v : Fin 2) (a b : ℂ) :
    (∏ s : Fin m, if f s = v then a else b) =
      a ^ (Finset.univ.filter fun s ↦ f s = v).card *
        b ^ (Finset.univ.filter fun s ↦ f s ≠ v).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s ↦ f s = v)]
  congr 1
  · rw [Finset.prod_congr rfl fun s hs ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_filter.mp hs).2 h, Finset.prod_const]
  · rw [Finset.prod_congr rfl fun s hs ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_filter.mp hs).2, Finset.prod_const]

/-- For every odd natural number `m`, the Kronecker product of `sharpTwoByTwoMatrix` with the
`m × m` all-ones matrix has permanent `0`. -/
theorem sharpTwoByTwoMatrix_kronecker_allOnes_permanent_eq_zero {m : ℕ} (hm : Odd m) :
    (Matrix.kroneckerMap (· * ·) sharpTwoByTwoMatrix
      (Matrix.of fun _ _ : Fin m ↦ (1 : ℂ))).permanent = 0 := by
  classical
  let J : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
    Matrix.kroneckerMap (· * ·) sharpTwoByTwoMatrix J
  let a : ℂ := (1 + Complex.I) / 2
  let b : ℂ := (1 - Complex.I) / 2
  have ha_sq : a ^ 2 = Complex.I / 2 := by
    dsimp [a]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hb_sq : b ^ 2 = -(Complex.I / 2) := by
    dsimp [b]
    ring_nf
    rw [Complex.I_sq]
    ring
  let term : Equiv.Perm (Fin 2 × Fin m) → ℂ := fun σ ↦ ∏ p : Fin 2 × Fin m, M (σ p) p
  let c00 : Equiv.Perm (Fin 2 × Fin m) → ℕ :=
    fun σ ↦ (Finset.univ.filter fun s : Fin m ↦ (σ (0, s)).1 = 0).card
  let c01 : Equiv.Perm (Fin 2 × Fin m) → ℕ :=
    fun σ ↦ (Finset.univ.filter fun s : Fin m ↦ (σ (0, s)).1 = 1).card
  have hsum_0 : ∀ σ, c00 σ + c01 σ = m :=
    fun σ ↦ fin_two_filter_card_sum fun s ↦ (σ (0, s)).1
  have hterm_eq : ∀ σ, term σ = (-1 : ℂ) ^ c01 σ * (Complex.I / 2) ^ m := by
    intro σ
    let c10 : ℕ := (Finset.univ.filter fun s : Fin m ↦ (σ (1, s)).1 = 0).card
    let c11 : ℕ := (Finset.univ.filter fun s : Fin m ↦ (σ (1, s)).1 = 1).card
    have hsum_1 : c10 + c11 = m :=
      fin_two_filter_card_sum fun s ↦ (σ (1, s)).1
    have htotal_zero : c00 σ + c10 = m := by
      have hbij_perm : (Finset.univ.filter fun p : Fin 2 × Fin m ↦ (σ p).1 = 0).card = m := by
        have hcard1 : (Finset.univ.filter fun p : Fin 2 × Fin m ↦ (σ p).1 = 0).card =
            (Finset.univ.filter fun q : Fin 2 × Fin m ↦ q.1 = 0).card :=
          Finset.card_bij (fun p _ ↦ σ p)
            (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun _ _ _ _ h ↦ σ.injective h)
            (fun q hq ↦ ⟨σ.symm q, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩,
              σ.apply_symm_apply q⟩)
        have hcard2 : (Finset.univ.filter fun q : Fin 2 × Fin m ↦ q.1 = 0).card = m :=
          (Finset.card_bij (fun q _ ↦ q.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun q₁ hq₁ q₂ hq₂ h2 ↦ Prod.ext
              ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) h2)
            (fun s _ ↦ ⟨(0, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
            (by simp)
        exact hcard1.trans hcard2
      have hsplit : (Finset.univ.filter fun p : Fin 2 × Fin m ↦ (σ p).1 = 0).card =
          c00 σ + c10 := by
        let emb0 : Fin m ↪ Fin 2 × Fin m := ⟨fun s ↦ (0, s), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
        let emb1 : Fin m ↪ Fin 2 × Fin m := ⟨fun s ↦ (1, s), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
        have hdisj : Disjoint
            ((Finset.univ.filter fun s : Fin m ↦ (σ (0, s)).1 = 0).map emb0)
            ((Finset.univ.filter fun s : Fin m ↦ (σ (1, s)).1 = 0).map emb1) := by
          rw [Finset.disjoint_left]
          intro p hp0 hp1
          rw [Finset.mem_map] at hp0 hp1
          obtain ⟨s₀, _, rfl⟩ := hp0
          obtain ⟨s₁, _, h⟩ := hp1
          exact Fin.zero_ne_one (Prod.ext_iff.mp h).1.symm
        have hunion :
            (Finset.univ.filter fun s : Fin m ↦ (σ (0, s)).1 = 0).map emb0 ∪
              (Finset.univ.filter fun s : Fin m ↦ (σ (1, s)).1 = 0).map emb1 =
              Finset.univ.filter fun p : Fin 2 × Fin m ↦ (σ p).1 = 0 := by
          ext ⟨i, s⟩
          simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rcases fin_two_eq_zero_or_one i with rfl | rfl
          · constructor
            · rintro (⟨a, ha, ha'⟩ | ⟨a, _, ha'⟩)
              · obtain rfl : a = s := (Prod.ext_iff.mp ha').2
                exact ha
              · exact absurd (Prod.ext_iff.mp ha').1 Fin.zero_ne_one.symm
            · intro hs
              exact Or.inl ⟨s, hs, rfl⟩
          · constructor
            · rintro (⟨a, _, ha'⟩ | ⟨a, ha, ha'⟩)
              · exact absurd (Prod.ext_iff.mp ha').1 Fin.zero_ne_one
              · obtain rfl : a = s := (Prod.ext_iff.mp ha').2
                exact ha
            · intro hs
              exact Or.inr ⟨s, hs, rfl⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      exact hsplit.symm.trans hbij_perm
    have h0 := hsum_0 σ
    dsimp [c00, c01] at h0 htotal_zero
    have hc10 : c10 = c01 σ := by dsimp [c01]; omega
    have hc11 : c11 = c00 σ := by dsimp [c00]; omega
    have hprod_split : term σ =
        (∏ s : Fin m, if (σ (0, s)).1 = 0 then a else b) *
          (∏ s : Fin m, if (σ (1, s)).1 = 1 then a else b) := by
      dsimp [term]
      rw [Fintype.prod_prod_type, Fin.prod_univ_two]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        simp [M, J, sharpTwoByTwoMatrix_apply, a, b]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        simp [M, J, sharpTwoByTwoMatrix_apply, a, b]
    have hne0 : ∀ x : Fin 2, x ≠ 0 ↔ x = 1 := fun x ↦ by
      rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [Fin.zero_ne_one.symm]
    have hne1 : ∀ x : Fin 2, x ≠ 1 ↔ x = 0 := fun x ↦ by
      rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp
    have hprod0 : (∏ s : Fin m, if (σ (0, s)).1 = 0 then a else b) =
        a ^ c00 σ * b ^ c01 σ := by
      rw [fin_two_prod_ite _ 0 a b]
      simp_rw [hne0]
      rfl
    have hprod1 : (∏ s : Fin m, if (σ (1, s)).1 = 1 then a else b) =
        a ^ c11 * b ^ c10 := by
      rw [fin_two_prod_ite _ 1 a b]
      simp_rw [hne1]
      rfl
    rw [hprod_split, hprod0, hprod1, hc10, hc11]
    calc
      a ^ c00 σ * b ^ c01 σ * (a ^ c00 σ * b ^ c01 σ)
          = (a ^ c00 σ * a ^ c00 σ) * (b ^ c01 σ * b ^ c01 σ) := mul_mul_mul_comm _ _ _ _
      _ = (a ^ 2) ^ c00 σ * (b ^ 2) ^ c01 σ := by rw [← mul_pow, ← mul_pow, ← sq, ← sq]
      _ = (Complex.I / 2) ^ c00 σ * (-(Complex.I / 2)) ^ c01 σ := by rw [ha_sq, hb_sq]
      _ = (-1 : ℂ) ^ c01 σ * (Complex.I / 2) ^ (c00 σ + c01 σ) := by
          rw [neg_eq_neg_one_mul, mul_pow, pow_add]
          ring
      _ = (-1 : ℂ) ^ c01 σ * (Complex.I / 2) ^ m := by rw [hsum_0 σ]
  let g : Equiv.Perm (Fin 2 × Fin m) :=
    Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin m))
  have hc01_swap : ∀ σ, c01 (g * σ) = c00 σ := by
    intro σ
    dsimp [c01, c00]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g,
      Equiv.prodCongr_apply, Prod.map_fst]
    change Equiv.swap (0 : Fin 2) 1 (σ (0, s)).1 = 1 ↔ (σ (0, s)).1 = 0
    rcases fin_two_eq_zero_or_one (σ (0, s)).1 with h | h <;> simp [h]
  have hpair_zero : ∀ σ, term σ + term (g * σ) = 0 := by
    intro σ
    rw [hterm_eq σ, hterm_eq (g * σ), hc01_swap σ]
    have hadd : (-1 : ℂ) ^ c01 σ + (-1 : ℂ) ^ c00 σ = 0 := by
      have hpar : Odd (c00 σ + c01 σ) := (hsum_0 σ).symm ▸ hm
      rcases Nat.even_or_odd (c00 σ) with heven | hodd
      · have hodd1 : Odd (c01 σ) := by
          obtain ⟨k, hk⟩ := heven
          obtain ⟨t, ht⟩ := hpar
          exact ⟨t - k, by omega⟩
        rw [heven.neg_one_pow, hodd1.neg_one_pow]
        ring
      · have heven1 : Even (c01 σ) := by
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨t, ht⟩ := hpar
          exact ⟨t - k, by omega⟩
        rw [hodd.neg_one_pow, heven1.neg_one_pow]
        ring
    calc
      (-1 : ℂ) ^ c01 σ * (Complex.I / 2) ^ m + (-1 : ℂ) ^ c00 σ * (Complex.I / 2) ^ m
          = ((-1 : ℂ) ^ c01 σ + (-1 : ℂ) ^ c00 σ) * (Complex.I / 2) ^ m := by ring
      _ = 0 := by rw [hadd, zero_mul]
  have hperm_eq : M.permanent = ∑ σ : Equiv.Perm (Fin 2 × Fin m), term σ := rfl
  have hperm_g : M.permanent = ∑ σ : Equiv.Perm (Fin 2 × Fin m), term (g * σ) := by
    rw [hperm_eq]
    exact (Fintype.sum_bijective (fun σ ↦ g * σ) (Group.mulLeft_bijective g) _ _
      (fun _ ↦ rfl)).symm
  have htwo : (2 : ℂ) * M.permanent = 0 := by
    calc
      (2 : ℂ) * M.permanent = M.permanent + M.permanent := two_mul _
      _ = (∑ σ, term σ) + ∑ σ, term (g * σ) := by nth_rw 1 [hperm_eq]; rw [hperm_g]
      _ = ∑ σ, (term σ + term (g * σ)) := Finset.sum_add_distrib.symm
      _ = 0 := Finset.sum_eq_zero fun σ _ ↦ hpair_zero σ
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Every entry of `sharpTwoByTwoMatrix ⊗ J_m` lies at distance `Real.sqrt 2 / 2` from `1`. -/
theorem sharpTwoByTwoMatrix_kronecker_allOnes_dist_one {m : ℕ} (p q : Fin 2 × Fin m) :
    ‖1 - Matrix.kroneckerMap (· * ·) sharpTwoByTwoMatrix
      (Matrix.of fun _ _ : Fin m ↦ (1 : ℂ)) p q‖ = Real.sqrt 2 / 2 := by
  simpa [Matrix.kroneckerMap_apply] using sharpTwoByTwoMatrix_dist_one p.1 q.1

/-! ### 3. Zero-Free Disk for Hafnians -/

/-- Row-`0` cofactor expansion for the hafnian of a `2 * (n + 1)` symmetric matrix. -/
theorem hafnian_succ_eq_sum {n : ℕ} {R : Type*} [CommSemiring R]
    (W : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) (hW : W.IsSymm) :
    W.hafnian = ∑ j : Fin (2 * n + 1), W 0 j.succ *
      (W.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).hafnian := by
  let eB : Fin (2 * n + 1) ≃ {b : Fin (2 * (n + 1)) // b ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun b ↦ b.1.pred b.2
      left_inv := fun j ↦ Fin.pred_succ j
      right_inv := fun b ↦ Subtype.ext (Fin.succ_pred b.1 b.2) }
  rw [Matrix.hafnian_eq_sum_fiber hW 0]
  refine (Fintype.sum_equiv eB _ _ fun j ↦ ?_).symm
  dsimp only [eB]
  let f : Fin (2 * n) → {x : Fin (2 * (n + 1)) // x ≠ 0 ∧ x ≠ j.succ} := fun r ↦
    ⟨Fin.succ (j.succAbove r), Fin.succ_ne_zero _,
      fun h ↦ Fin.succAbove_ne j r (Fin.succ_inj.mp h)⟩
  have hf_inj : Function.Injective f := fun r s hrs ↦
    Fin.succAbove_right_injective (Fin.succ_inj.mp (congrArg Subtype.val hrs))
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx0, hxj⟩
    have hpred_ne : x.pred hx0 ≠ j := fun heq ↦
      hxj (by simpa [Fin.succ_pred] using congrArg Fin.succ heq)
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hpred_ne
    exact ⟨r, Subtype.ext (by simp [f, hr, Fin.succ_pred])⟩
  let eSub : Fin (2 * n) ≃ {x : Fin (2 * (n + 1)) // x ≠ 0 ∧ x ≠ j.succ} :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hsub :
      (W.submatrix (Subtype.val : {x : Fin (2 * (n + 1)) // x ≠ 0 ∧ x ≠ j.succ} → _)
        Subtype.val).submatrix eSub eSub =
      W.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) := by
    ext r s; rfl
  congr 1
  rw [← Matrix.hafnian_submatrix_equiv eSub (hW.submatrix _)]
  exact (congrArg Matrix.hafnian hsub).symm

private theorem hafnian_ne_zero_and_angle_le_succ :
    ∀ m : ℕ, ∀ A B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ,
      A.IsSymm → B.IsSymm →
      (∀ i j, ‖1 - A i j‖ ≤ (1 / 2 : ℝ)) →
      (∀ i j, ‖1 - B i j‖ ≤ (1 / 2 : ℝ)) →
      (∃ k₀, ∀ i j, i ≠ k₀ → j ≠ k₀ → A i j = B i j) →
      A.hafnian ≠ 0 ∧ B.hafnian ≠ 0 ∧ angle A.hafnian B.hafnian ≤ Real.pi / 2 := by
  intro m
  induction m with
  | zero =>
    intro A B hAsym hBsym hA hB _
    have hcone := ne_zero_and_angle_cone_le (n := 1) (fun _ ↦ (1 : ℂ))
      (fun _ ↦ A 0 1) (fun _ ↦ B 0 1) (θ := 0) (η := 1 / 2)
      le_rfl (by linarith [Real.pi_pos]) (by norm_num)
      (by rw [zero_div, Real.cos_zero]; norm_num)
      (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ by rw [angle_self one_ne_zero])
      (fun _ ↦ hA 0 1) (fun _ ↦ hB 0 1)
    refine ⟨by simpa [Matrix.hafnian_fin_two A hAsym] using hcone.1,
      by simpa [Matrix.hafnian_fin_two B hBsym] using hcone.2.1, ?_⟩
    simpa [Matrix.hafnian_fin_two A hAsym, Matrix.hafnian_fin_two B hBsym] using
      hcone.2.2.trans two_arcsin_half_le_pi_div_two
  | succ m ih =>
    have hzero_step :
        ∀ A B : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) ℂ,
          A.IsSymm → B.IsSymm →
          (∀ i j, ‖1 - A i j‖ ≤ (1 / 2 : ℝ)) →
          (∀ i j, ‖1 - B i j‖ ≤ (1 / 2 : ℝ)) →
          (∀ i j, i ≠ 0 → j ≠ 0 → A i j = B i j) →
          A.hafnian ≠ 0 ∧ B.hafnian ≠ 0 ∧ angle A.hafnian B.hafnian ≤ Real.pi / 2 := by
      intro A B hAsym hBsym hA hB hrest
      let M : Fin (2 * (m + 1) + 1) → Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ :=
        fun j ↦ A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)
      let u : Fin (2 * (m + 1) + 1) → ℂ := fun j ↦ (M j).hafnian
      have hM_symm : ∀ j, (M j).IsSymm := fun j ↦ hAsym.submatrix _
      have hM_bd : ∀ j r s, ‖1 - M j r s‖ ≤ (1 / 2 : ℝ) :=
        fun j r s ↦ hA (Fin.succ (j.succAbove r)) (Fin.succ (j.succAbove s))
      have hu_ne : ∀ j, u j ≠ 0 := fun j ↦
        (ih (M j) (M j) (hM_symm j) (hM_symm j) (hM_bd j) (hM_bd j)
          ⟨0, fun _ _ _ _ ↦ rfl⟩).1
      have hu_ang : ∀ j₁ j₂, angle (u j₁) (u j₂) ≤ Real.pi / 2 := by
        intro j₁ j₂
        by_cases hj : j₁ = j₂
        · subst hj
          rw [angle_self (hu_ne j₁)]
          positivity
        · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
          have hex : ∀ x : Fin (2 * (m + 1)), ∃ y : Fin (2 * (m + 1)),
              j₂.succAbove y = Equiv.swap j₁ j₂ (j₁.succAbove x) :=
            fun x ↦ Fin.exists_succAbove_eq fun heq ↦
              Fin.succAbove_ne j₁ x
                ((Equiv.swap j₁ j₂).injective (heq.trans (Equiv.swap_apply_left j₁ j₂).symm))
          let g : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) := fun x ↦ Classical.choose (hex x)
          have hg : ∀ x, j₂.succAbove (g x) = Equiv.swap j₁ j₂ (j₁.succAbove x) :=
            fun x ↦ Classical.choose_spec (hex x)
          have hginj : Function.Injective g := fun x y hxy ↦ Fin.succAbove_right_injective <|
            (Equiv.swap j₁ j₂).injective <| by rw [← hg x, ← hg y, hxy]
          let e : Equiv.Perm (Fin (2 * (m + 1))) :=
            Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
          have he : ∀ x, j₂.succAbove (e x) = Equiv.swap j₁ j₂ (j₁.succAbove x) := hg
          let M₂' : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ := (M j₂).submatrix e e
          have hM₂'_symm : M₂'.IsSymm := (hM_symm j₂).submatrix e
          have hM₂'_bd : ∀ r s, ‖1 - M₂' r s‖ ≤ (1 / 2 : ℝ) :=
            fun r s ↦ hM_bd j₂ (e r) (e s)
          have hdiff : ∀ r s, r ≠ c → s ≠ c → M j₁ r s = M₂' r s := by
            intro r s hr hs
            have hr' : j₂.succAbove (e r) = j₁.succAbove r := by
              have hnej2 : j₁.succAbove r ≠ j₂ :=
                fun heq ↦ hr (Fin.succAbove_right_injective (heq.trans hc.symm))
              rw [he r, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne j₁ r) hnej2]
            have hs' : j₂.succAbove (e s) = j₁.succAbove s := by
              have hnej2 : j₁.succAbove s ≠ j₂ :=
                fun heq ↦ hs (Fin.succAbove_right_injective (heq.trans hc.symm))
              rw [he s, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne j₁ s) hnej2]
            simp only [M₂', M, Matrix.submatrix_apply, Function.comp_apply, hr', hs']
          have hih := ih (M j₁) M₂' (hM_symm j₁) hM₂'_symm (hM_bd j₁) hM₂'_bd ⟨c, hdiff⟩
          have hhaf_eq : M₂'.hafnian = (M j₂).hafnian :=
            Matrix.hafnian_submatrix_equiv e (hM_symm j₂)
          simpa [u, hhaf_eq] using hih.2.2
      have hB_minor : ∀ j,
          B.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) = M j := by
        intro j
        ext r s
        exact (hrest (Fin.succ (j.succAbove r)) (Fin.succ (j.succAbove s))
          (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)).symm
      have hcone := ne_zero_and_angle_cone_le u (fun j ↦ A 0 j.succ) (fun j ↦ B 0 j.succ)
        (by positivity) (by linarith [Real.pi_pos]) (by norm_num) half_lt_cos_pi_div_four
        hu_ne hu_ang (fun j ↦ hA 0 j.succ) (fun j ↦ hB 0 j.succ)
      rw [hafnian_succ_eq_sum A hAsym, hafnian_succ_eq_sum B hBsym]
      simp_rw [hB_minor]
      change (∑ j, A 0 j.succ * u j) ≠ 0 ∧ (∑ j, B 0 j.succ * u j) ≠ 0 ∧
        angle (∑ j, A 0 j.succ * u j) (∑ j, B 0 j.succ * u j) ≤ Real.pi / 2
      exact ⟨hcone.1, hcone.2.1, hcone.2.2.trans_eq two_arcsin_half_div_cos_pi_div_four⟩
    intro A B hAsym hBsym hA hB ⟨k₀, hk₀⟩
    let σ : Equiv.Perm (Fin (2 * (m + 2))) := Equiv.swap 0 k₀
    have hres := hzero_step (A.submatrix σ σ) (B.submatrix σ σ)
      (hAsym.submatrix σ) (hBsym.submatrix σ)
      (fun i j ↦ hA (σ i) (σ j)) (fun i j ↦ hB (σ i) (σ j))
      (fun i j hi hj ↦ hk₀ (σ i) (σ j)
        (fun heq ↦ hi (σ.injective (heq.trans (Equiv.swap_apply_left 0 k₀).symm)))
        (fun heq ↦ hj (σ.injective (heq.trans (Equiv.swap_apply_left 0 k₀).symm))))
    rwa [Matrix.hafnian_submatrix_equiv σ hAsym, Matrix.hafnian_submatrix_equiv σ hBsym] at hres

/-- If `A` and `B` are `2n × 2n` symmetric complex matrices (`n ≥ 1`) whose entries lie within
`1 / 2` of `1` and which agree outside a single row-and-column index `k₀`, then `A.hafnian ≠ 0`,
`B.hafnian ≠ 0`, and `angle A.hafnian B.hafnian ≤ Real.pi / 2`. -/
theorem hafnian_ne_zero_and_angle_le_of_dist_one_le_half {n : ℕ} [NeZero n]
    (A B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (hAsym : A.IsSymm) (hBsym : B.IsSymm)
    (hA : ∀ i j, ‖1 - A i j‖ ≤ (1 / 2 : ℝ)) (hB : ∀ i j, ‖1 - B i j‖ ≤ (1 / 2 : ℝ))
    (hdiff : ∃ k₀, ∀ i j, i ≠ k₀ → j ≠ k₀ → A i j = B i j) :
    A.hafnian ≠ 0 ∧ B.hafnian ≠ 0 ∧ angle A.hafnian B.hafnian ≤ Real.pi / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact hafnian_ne_zero_and_angle_le_succ m A B hAsym hBsym hA hB hdiff

/-- Every `2n × 2n` symmetric complex matrix `Z` satisfying `‖1 - Z i j‖ ≤ 1 / 2` for all `i, j`
has nonzero hafnian. -/
theorem hafnian_ne_zero_of_dist_one_le_half {n : ℕ} (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hZsym : Z.IsSymm) (hZ : ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) :
    Z.hafnian ≠ 0 := by
  cases n with
  | zero =>
    rw [Matrix.hafnian_eq_one_of_card_eq_zero Z (by simp)]
    exact one_ne_zero
  | succ m =>
    exact (hafnian_ne_zero_and_angle_le_of_dist_one_le_half Z Z hZsym hZsym hZ hZ
      ⟨0, fun _ _ _ _ ↦ rfl⟩).1

/-! ### 4. Zero-Free Disk for Multidimensional Permanents and Explicit Witnesses -/

/-- Radius function `Real.sin (θ / 2) * Real.cos (((d : ℝ) - 1) * θ / 2)` controlling the
zero-free disk of `d`-dimensional permanents. -/
@[expose] noncomputable def etaDisk (d : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) * Real.cos (((d : ℝ) - 1) * θ / 2)

/-- Definitional expansion of `etaDisk`. -/
theorem etaDisk_def (d : ℕ) (θ : ℝ) :
    etaDisk d θ = Real.sin (θ / 2) * Real.cos (((d : ℝ) - 1) * θ / 2) :=
  rfl

/-- For `d ≥ 2`, `θ > 0`, and `(d - 1) * θ < 2 * π / 3`, `etaDisk d θ` lies strictly between `0`
and `1`. -/
theorem etaDisk_pos_lt_one {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) :
    0 < etaDisk d θ ∧ etaDisk d θ < 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hθ_le : θ ≤ ((d : ℝ) - 1) * θ := le_mul_of_one_le_left hθ0.le hd1
  have hhalf_pos : 0 < θ / 2 := by positivity
  have hhalf_lt : θ / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have harg_pos : 0 < ((d : ℝ) - 1) * θ / 2 := by positivity
  have harg_lt : ((d : ℝ) - 1) * θ / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (θ / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hhalf_lt.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩
      hhalf_lt
  have hcos_pos : 0 < Real.cos (((d : ℝ) - 1) * θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  have hcos_le : Real.cos (((d : ℝ) - 1) * θ / 2) ≤ 1 := Real.cos_le_one _
  rw [etaDisk_def]
  refine ⟨mul_pos hsin_pos hcos_pos, ?_⟩
  calc
    Real.sin (θ / 2) * Real.cos (((d : ℝ) - 1) * θ / 2)
        ≤ Real.sin (θ / 2) * 1 := mul_le_mul_of_nonneg_left hcos_le hsin_pos.le
    _ = Real.sin (θ / 2) := mul_one _
    _ < 1 := hsin_lt

private theorem multiperm_ne_zero_and_angle_le_succ :
    ∀ m : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {θ : ℝ}, 0 < θ → ((d : ℝ) - 1) * θ < 2 * Real.pi / 3 →
      ∀ A B : Hypermatrix d (Fin (m + 1)) ℂ,
        (∀ idx, ‖1 - A idx‖ ≤ etaDisk d θ) →
        (∀ idx, ‖1 - B idx‖ ≤ etaDisk d θ) →
        (∃ k₀ : Fin d, ∃ c : Fin (m + 1), Hypermatrix.AgreeOffSlice A B k₀ c) →
        A.permanent ≠ 0 ∧ B.permanent ≠ 0 ∧ angle A.permanent B.permanent ≤ θ := by
  intro m
  induction m with
  | zero =>
    intro d hd θ hθ0 hθ A B hA hB _
    obtain ⟨heta0, heta1⟩ := etaDisk_pos_lt_one hd hθ0 hθ
    have hcone := ne_zero_and_angle_cone_le (n := 1) (fun _ ↦ (1 : ℂ))
      (fun _ ↦ A (fun _ ↦ 0)) (fun _ ↦ B (fun _ ↦ 0)) (θ := 0) (η := etaDisk d θ)
      le_rfl (by linarith [Real.pi_pos]) heta0.le
      (by rw [zero_div, Real.cos_zero]; exact heta1)
      (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ by rw [angle_self one_ne_zero])
      (fun _ ↦ hA (fun _ ↦ 0)) (fun _ ↦ hB (fun _ ↦ 0))
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hhalf_lt : θ / 2 < Real.pi / 2 := by
      have : θ ≤ ((d : ℝ) - 1) * θ := le_mul_of_one_le_left hθ0.le hd1
      linarith [Real.pi_pos]
    have hsin_pos : 0 ≤ Real.sin (θ / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    have heta_le_sin : etaDisk d θ ≤ Real.sin (θ / 2) := by
      rw [etaDisk_def]
      exact mul_le_of_le_one_right hsin_pos (Real.cos_le_one _)
    have hang : 2 * Real.arcsin (etaDisk d θ / Real.cos (0 / 2)) ≤ θ := by
      rw [zero_div, Real.cos_zero, div_one]
      calc
        2 * Real.arcsin (etaDisk d θ) ≤ 2 * Real.arcsin (Real.sin (θ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin heta_le_sin) zero_le_two
        _ = 2 * (θ / 2) := by
          rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hhalf_lt.le]
        _ = θ := by ring
    refine ⟨by simpa [Hypermatrix.permanent_fin_one] using hcone.1,
      by simpa [Hypermatrix.permanent_fin_one] using hcone.2.1, ?_⟩
    simpa [Hypermatrix.permanent_fin_one] using hcone.2.2.trans hang
  | succ m ih =>
    intro d hd θ hθ0 hθ A B hA hB ⟨k₀, c, hagree⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hd_ge : 2 ≤ d' + 1 := hd
    have hcast_d : ((d' + 1 : ℕ) : ℝ) - 1 = (d' : ℝ) := by push_cast; ring
    have hθ_d' : (d' : ℝ) * θ < 2 * Real.pi / 3 := by rwa [← hcast_d]
    let e : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 c
    let A₁ : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ :=
      fun idx ↦ A (Function.update idx k₀ (e (idx k₀)))
    let B₁ : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ :=
      fun idx ↦ B (Function.update idx k₀ (e (idx k₀)))
    have hagree₁ : Hypermatrix.AgreeOffSlice A₁ B₁ k₀ 0 := by
      intro idx hidx
      refine hagree _ fun heq ↦ hidx ?_
      rw [Function.update_self] at heq
      exact e.injective (heq.trans (Equiv.swap_apply_left 0 c).symm)
    let π : Equiv.Perm (Fin (d' + 1)) := Equiv.swap 0 k₀
    let A' : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ := fun idx ↦ A₁ (idx ∘ π)
    let B' : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ := fun idx ↦ B₁ (idx ∘ π)
    have hagree' : Hypermatrix.AgreeOffSlice A' B' 0 0 := by
      have hcomp := hagree₁.comp_perm π
      simpa [A', B', π] using hcomp
    have hA' : ∀ idx, ‖1 - A' idx‖ ≤ etaDisk (d' + 1) θ := fun idx ↦ hA _
    have hB' : ∀ idx, ‖1 - B' idx‖ ≤ etaDisk (d' + 1) θ := fun idx ↦ hB _
    have hmA : A'.permanent = A.permanent := by
      dsimp only [A']
      rw [Hypermatrix.permanent_eq_of_perm_coords]
      dsimp only [A₁]
      rw [Hypermatrix.permanent_comp_update_perm]
    have hmB : B'.permanent = B.permanent := by
      dsimp only [B']
      rw [Hypermatrix.permanent_eq_of_perm_coords]
      dsimp only [B₁]
      rw [Hypermatrix.permanent_comp_update_perm]
    let u : (Fin d' → Fin (m + 2)) → ℂ :=
      fun tail ↦ (Hypermatrix.tensorMinor A' (Fin.cons 0 tail)).permanent
    have hu_ne : ∀ tail, u tail ≠ 0 := by
      intro tail
      exact (ih hd_ge hθ0 hθ _ _ (fun idx ↦ hA' _) (fun idx ↦ hA' _)
        ⟨0, 0, Hypermatrix.AgreeOffSlice.refl _ _ _⟩).1
    have hu_ang : ∀ tail₁ tail₂, angle (u tail₁) (u tail₂) ≤ (d' : ℝ) * θ := by
      intro tail₁ tail₂
      have h0eq : (Fin.cons (0 : Fin (m + 2)) tail₁ : Fin (d' + 1) → Fin (m + 2)) 0 =
          (Fin.cons (0 : Fin (m + 2)) tail₂ : Fin (d' + 1) → Fin (m + 2)) 0 := by
        simp only [Fin.cons_zero]
      obtain ⟨r, hr, ps, h0, hlast, _, hstep⟩ :=
        Hypermatrix.exists_chain_tensorMinor_of_eq A' h0eq
      have hchain : ∀ j : Fin (r + 1),
          angle (Hypermatrix.tensorMinor A' (ps 0)).permanent
            (Hypermatrix.tensorMinor A' (ps j)).permanent ≤ (j : ℝ) * θ := by
        intro j
        induction j using Fin.induction with
        | zero =>
          have hne0 : (Hypermatrix.tensorMinor A' (ps 0)).permanent ≠ 0 := by
            rw [h0]
            exact hu_ne tail₁
          rw [angle_self hne0]
          simp
        | succ j ihj =>
          obtain ⟨k, _, _, _, e', c', hc'⟩ := hstep j
          let M₁ := Hypermatrix.tensorMinor A' (ps j.castSucc)
          let M₂ : Hypermatrix (d' + 1) (Fin (m + 1)) ℂ :=
            fun idx ↦ Hypermatrix.tensorMinor A' (ps j.succ) (Function.update idx k (e' (idx k)))
          have hih_step := ih hd_ge hθ0 hθ M₁ M₂
            (fun idx ↦ hA' _) (fun idx ↦ hA' _) ⟨k, c', hc'⟩
          have hm2 : M₂.permanent =
              (Hypermatrix.tensorMinor A' (ps j.succ)).permanent :=
            Hypermatrix.permanent_comp_update_perm _ k e'
          have htri := angle_le_angle_add_angle
            (Hypermatrix.tensorMinor A' (ps 0)).permanent
            M₁.permanent
            (Hypermatrix.tensorMinor A' (ps j.succ)).permanent
          have hstep_ang : angle M₁.permanent
              (Hypermatrix.tensorMinor A' (ps j.succ)).permanent ≤ θ := by
            rw [← hm2]
            exact hih_step.2.2
          calc
            angle (Hypermatrix.tensorMinor A' (ps 0)).permanent
                (Hypermatrix.tensorMinor A' (ps j.succ)).permanent
                ≤ angle (Hypermatrix.tensorMinor A' (ps 0)).permanent M₁.permanent +
                    angle M₁.permanent
                      (Hypermatrix.tensorMinor A' (ps j.succ)).permanent := htri
            _ ≤ ((j.castSucc : ℕ) : ℝ) * θ + θ := add_le_add ihj hstep_ang
            _ = ((j.succ : ℕ) : ℝ) * θ := by
              rw [Fin.val_succ, Fin.val_castSucc]
              push_cast
              ring
      have hlast_le := hchain (Fin.last r)
      rw [h0, hlast] at hlast_le
      have hr_le : ((Fin.last r : ℕ) : ℝ) * θ ≤ (d' : ℝ) * θ := by
        rw [Fin.val_last]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hθ0.le
      exact hlast_le.trans hr_le
    obtain ⟨heta0, _⟩ := etaDisk_pos_lt_one hd_ge hθ0 hθ
    have hcos_pos : 0 < Real.cos ((d' : ℝ) * θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg d') hθ0.le],
        by linarith [Real.pi_pos]⟩
    have hd1 : (1 : ℝ) ≤ (d' : ℝ) := by
      have : (2 : ℝ) ≤ (d' + 1 : ℕ) := by exact_mod_cast hd_ge
      linarith
    have hhalf_lt : θ / 2 < Real.pi / 2 := by
      have : θ ≤ (d' : ℝ) * θ := le_mul_of_one_le_left hθ0.le hd1
      linarith [Real.pi_pos]
    have hsin_lt : Real.sin (θ / 2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], hhalf_lt.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩
        hhalf_lt
    have heta_lt_cos : etaDisk (d' + 1) θ < Real.cos ((d' : ℝ) * θ / 2) := by
      rw [etaDisk_def, hcast_d]
      exact mul_lt_of_lt_one_left hcos_pos hsin_lt
    have hcone := Complex.ne_zero_and_angle_le_two_arcsin_of_cone
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin d' → Fin (m + 2))).Nonempty)
      u (fun tail ↦ A' (Fin.cons 0 tail)) (fun tail ↦ B' (Fin.cons 0 tail))
      (mul_nonneg (Nat.cast_nonneg d') hθ0.le) hθ_d' heta0.le heta_lt_cos
      (fun tail _ ↦ hu_ne tail) (fun t₁ _ t₂ _ ↦ hu_ang t₁ t₂)
      (fun tail _ ↦ hA' _) (fun tail _ ↦ hB' _)
    have hB_minor : ∀ tail, Hypermatrix.tensorMinor B' (Fin.cons 0 tail) =
        Hypermatrix.tensorMinor A' (Fin.cons 0 tail) := by
      intro tail
      funext v
      rw [Hypermatrix.tensorMinor_apply, Hypermatrix.tensorMinor_apply]
      refine (hagree' _ ?_).symm
      rw [Fin.cons_zero, Fin.succAbove_zero]
      exact Fin.succ_ne_zero (v 0)
    have harcsin_eq :
        2 * Real.arcsin (etaDisk (d' + 1) θ / Real.cos ((d' : ℝ) * θ / 2)) = θ := by
      rw [etaDisk_def, hcast_d, mul_div_cancel_right₀ _ hcos_pos.ne',
        Real.arcsin_sin (by linarith [Real.pi_pos]) hhalf_lt.le]
      ring
    rw [← hmA, ← hmB, Hypermatrix.permanent_succ_eq_sum_cons_zero_tensorMinor A',
      Hypermatrix.permanent_succ_eq_sum_cons_zero_tensorMinor B']
    simp_rw [hB_minor]
    change (∑ tail, A' (Fin.cons 0 tail) * u tail) ≠ 0 ∧
      (∑ tail, B' (Fin.cons 0 tail) * u tail) ≠ 0 ∧
      angle (∑ tail, A' (Fin.cons 0 tail) * u tail) (∑ tail, B' (Fin.cons 0 tail) * u tail) ≤ θ
    exact ⟨hcone.1, hcone.2.1, hcone.2.2.trans_eq harcsin_eq⟩

/-- If `A` and `B` are `d`-dimensional complex hypermatrices of positive side `n ≥ 1` (`d ≥ 2`)
whose entries lie within `etaDisk d θ` of `1` (`0 < θ`, `(d - 1) * θ < 2 * π / 3`) and which agree
off a single slice, then `A.permanent ≠ 0`, `B.permanent ≠ 0`, and
`angle A.permanent B.permanent ≤ θ`. -/
theorem multiperm_ne_zero_and_angle_le_of_dist_one_le {d : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {n : ℕ} [NeZero n]
    (A B : Hypermatrix d (Fin n) ℂ) (hA : ∀ idx, ‖1 - A idx‖ ≤ etaDisk d θ)
    (hB : ∀ idx, ‖1 - B idx‖ ≤ etaDisk d θ)
    (hdiff : ∃ k₀ : Fin d, ∃ c : Fin n, Hypermatrix.AgreeOffSlice A B k₀ c) :
    A.permanent ≠ 0 ∧ B.permanent ≠ 0 ∧
      angle A.permanent B.permanent ≤ θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact multiperm_ne_zero_and_angle_le_succ m hd hθ0 hθ A B hA hB hdiff

/-- Every `d`-dimensional complex hypermatrix `Z` (`d ≥ 2`) satisfying `‖1 - Z idx‖ ≤ etaDisk d θ`
for some `θ > 0` with `(d - 1) * θ < 2 * π / 3` has nonzero multidimensional permanent. -/
theorem multiperm_ne_zero_of_dist_one_le {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {n : ℕ} (Z : Hypermatrix d (Fin n) ℂ)
    (hZ : ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ) :
    Z.permanent ≠ 0 := by
  cases n with
  | zero =>
    rw [Hypermatrix.permanent_fin_zero]
    exact one_ne_zero
  | succ m =>
    exact (multiperm_ne_zero_and_angle_le_of_dist_one_le hd hθ0 hθ Z Z hZ hZ
      ⟨⟨0, by omega⟩, 0, Hypermatrix.AgreeOffSlice.refl Z _ _⟩).1

private theorem arcsin_one_div_sqrt_lt_pi_div_six {n : ℝ} (hn : 4 < n) :
    Real.arcsin (1 / Real.sqrt n) < Real.pi / 6 := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hx_lt_half : 1 / Real.sqrt n < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    rw [div_lt_div_iff₀ hsqrt_pos zero_lt_two]
    linarith
  have hx_nonneg : 0 ≤ 1 / Real.sqrt n := by positivity
  have hsin : Real.arcsin (1 / Real.sqrt n) < Real.arcsin (1 / 2) :=
    Real.arcsin_lt_arcsin (by linarith) hx_lt_half (by norm_num)
  have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rwa [hhalf] at hsin

/-- For `d = 2`, taking `θ = π / 2` yields `etaDisk 2 θ = 1 / 2`. -/
theorem etaDisk_two_witness :
    ∃ θ > 0, ((2 : ℝ) - 1) * θ < 2 * Real.pi / 3 ∧ etaDisk 2 θ = 1 / 2 := by
  refine ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos], ?_⟩
  rw [etaDisk_def]
  have harg1 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have harg2 : (((2 : ℕ) : ℝ) - 1) * (Real.pi / 2) / 2 = Real.pi / 4 := by norm_num; ring
  rw [harg1, harg2, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- For `d = 3`, taking `θ = 2 * Real.arcsin (1 / Real.sqrt 6)` yields
`etaDisk 3 θ = Real.sqrt 6 / 9`. -/
theorem etaDisk_three_witness :
    ∃ θ > 0, ((3 : ℝ) - 1) * θ < 2 * Real.pi / 3 ∧ etaDisk 3 θ = Real.sqrt 6 / 9 := by
  let x : ℝ := 1 / Real.sqrt 6
  let α : ℝ := Real.arcsin x
  have hsqrt_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hx_pos : 0 < x := by positivity
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hx_pos
  have hα_lt : α < Real.pi / 6 := arcsin_one_div_sqrt_lt_pi_div_six (by norm_num)
  have hx_le : x ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [x]
    exact div_le_one_of_le₀ h1 hsqrt_pos.le
  refine ⟨2 * α, by positivity, by linarith, ?_⟩
  rw [etaDisk_def]
  have harg1 : (2 * α) / 2 = α := by ring
  have harg2 : (((3 : ℕ) : ℝ) - 1) * (2 * α) / 2 = 2 * α := by norm_num
  have hsin_α : Real.sin α = x := Real.sin_arcsin (by linarith) hx_le
  have hcos_2α : Real.cos (2 * α) = 2 / 3 := by
    rw [Real.cos_two_mul, show Real.cos α ^ 2 = 1 - Real.sin α ^ 2 by
      linarith [Real.sin_sq_add_cos_sq α], hsin_α]
    have hxsq : x ^ 2 = 1 / 6 := by
      dsimp [x]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  rw [harg1, harg2, hsin_α, hcos_2α]
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  dsimp [x]
  field_simp
  nlinarith

/-- For `d = 4`, taking `θ = 2 * Real.arcsin (1 / Real.sqrt 12)` yields
`0.184 < etaDisk 4 θ` and `etaDisk 4 θ < 0.185`. -/
theorem etaDisk_four_witness :
    ∃ θ > 0, ((4 : ℝ) - 1) * θ < 2 * Real.pi / 3 ∧
      0.184 < etaDisk 4 θ ∧ etaDisk 4 θ < 0.185 := by
  let x : ℝ := 1 / Real.sqrt 12
  let α : ℝ := Real.arcsin x
  have hsqrt12_pos : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  have hx_pos : 0 < x := by positivity
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hx_pos
  have hα_lt : α < Real.pi / 6 := arcsin_one_div_sqrt_lt_pi_div_six (by norm_num)
  have hx_le : x ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 12 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [x]
    exact div_le_one_of_le₀ h1 hsqrt12_pos.le
  have hsin_α : Real.sin α = x := Real.sin_arcsin (by linarith) hx_le
  have hxsq : x ^ 2 = 1 / 12 := by
    dsimp [x]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcsq : Real.cos α ^ 2 = 1 - x ^ 2 := by
    rw [← hsin_α]
    linarith [Real.sin_sq_add_cos_sq α]
  have hsin_3α : Real.sin (3 * α) = 3 * x - 4 * x ^ 3 := by
    rw [show 3 * α = 2 * α + α by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    calc
      2 * Real.sin α * Real.cos α * Real.cos α + (2 * Real.cos α ^ 2 - 1) * Real.sin α
          = 2 * Real.sin α * Real.cos α ^ 2 + (2 * Real.cos α ^ 2 - 1) * Real.sin α := by ring
      _ = 2 * x * (1 - x ^ 2) + (2 * (1 - x ^ 2) - 1) * x := by rw [hsin_α, hcsq]
      _ = 3 * x - 4 * x ^ 3 := by ring
  have h3α_lt : 3 * α < Real.pi / 3 := by
    have hsin_lt : Real.sin (3 * α) < Real.sin (Real.pi / 3) := by
      rw [hsin_3α, Real.sin_pi_div_three]
      have hval : 3 * x - 4 * x ^ 3 = 8 / (3 * Real.sqrt 12) := by
        calc
          3 * x - 4 * x ^ 3 = x * (3 - 4 * x ^ 2) := by ring
          _ = (1 / Real.sqrt 12) * (3 - 4 * (1 / 12)) := by rw [hxsq]
          _ = 8 / (3 * Real.sqrt 12) := by ring
      rw [hval]
      have hsq12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
        rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hsq12]
      have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    by_contra hnot
    push Not at hnot
    have hle := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hnot
    linarith
  have hcos_α : Real.cos α = Real.sqrt (11 / 12) := by
    rw [Real.cos_arcsin, hxsq]
    norm_num
  have hcos_3α : Real.cos (3 * α) = Real.sqrt (11 / 12) * (2 / 3) := by
    rw [show 3 * α = 2 * α + α by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    calc
      (2 * Real.cos α ^ 2 - 1) * Real.cos α - 2 * Real.sin α * Real.cos α * Real.sin α
          = ((2 * Real.cos α ^ 2 - 1) - 2 * Real.sin α ^ 2) * Real.cos α := by ring
      _ = ((2 * (1 - x ^ 2) - 1) - 2 * x ^ 2) * Real.cos α := by rw [hsin_α, hcsq]
      _ = Real.cos α * (1 - 4 * x ^ 2) := by ring
      _ = Real.sqrt (11 / 12) * (2 / 3) := by rw [hcos_α, hxsq]; norm_num
  have heta_eq : etaDisk 4 (2 * α) = Real.sqrt 11 / 18 := by
    rw [etaDisk_def, show (2 * α) / 2 = α by ring,
      show (((4 : ℕ) : ℝ) - 1) * (2 * α) / 2 = 3 * α by norm_num; ring, hsin_α, hcos_3α]
    have hdiv : Real.sqrt (11 / 12) = Real.sqrt 11 / Real.sqrt 12 := Real.sqrt_div (by norm_num) 12
    have hsq12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
    rw [hdiv]
    dsimp [x]
    field_simp
    nlinarith
  refine ⟨2 * α, by positivity, by linarith, ?_, ?_⟩
  · rw [heta_eq]
    have hlo : (0.184 * 18 : ℝ) < Real.sqrt 11 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.184 * 18)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [heta_eq]
    have hhi : Real.sqrt 11 < (0.185 * 18 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.185 * 18)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- For every `d ≥ 2`, one can choose `θ > 0` with `(d - 1) * θ < 2 * π / 3` such that
`etaDisk d θ ≥ c / d` for an absolute constant `c > 0`. -/
theorem etaDisk_omega_inv_dim :
    ∃ c > 0, ∀ d : ℕ, 2 ≤ d →
      ∃ θ > 0, ((d : ℝ) - 1) * θ < 2 * Real.pi / 3 ∧ c / (d : ℝ) ≤ etaDisk d θ := by
  refine ⟨Real.sqrt 2 / 4, by positivity, fun d hd ↦ ?_⟩
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let θ : ℝ := Real.pi / (2 * ((d : ℝ) - 1))
  have hθ_pos : 0 < θ := by positivity
  have hθ_mul : ((d : ℝ) - 1) * θ = Real.pi / 2 := by
    dsimp [θ]
    field_simp
  refine ⟨θ, hθ_pos, by rw [hθ_mul]; linarith [Real.pi_pos], ?_⟩
  rw [etaDisk_def, hθ_mul, show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hhalf_nonneg : 0 ≤ θ / 2 := by positivity
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by
    have : θ ≤ ((d : ℝ) - 1) * θ := le_mul_of_one_le_left hθ_pos.le hd1_ge
    rw [hθ_mul] at this
    linarith [Real.pi_pos]
  have hsin_lb : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin hhalf_nonneg hhalf_le
  have hsin_eq : (2 / Real.pi) * (θ / 2) = 1 / (2 * ((d : ℝ) - 1)) := by
    dsimp [θ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hsin_eq] at hsin_lb
  have hd_recip : 1 / (2 * (d : ℝ)) ≤ 1 / (2 * ((d : ℝ) - 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc
    (Real.sqrt 2 / 4) / (d : ℝ) = (1 / (2 * (d : ℝ))) * (Real.sqrt 2 / 2) := by ring
    _ ≤ (1 / (2 * ((d : ℝ) - 1))) * (Real.sqrt 2 / 2) :=
      mul_le_mul_of_nonneg_right hd_recip (by positivity)
    _ ≤ Real.sin (θ / 2) * (Real.sqrt 2 / 2) :=
      mul_le_mul_of_nonneg_right hsin_lb (by positivity)

end Papers.arxiv_1601_07518
