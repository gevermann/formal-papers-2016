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

public import Papers.arxiv_1610_00771.EPRSeparation

/-!
# Appendix A.1 (Part 1): `|ψ_θ⟩` Stabilizer Rigidity and Pull-Swap Lemma

Formalizes the single-pair and pull-swap ingredients of Appendix A.1
of Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`), proved unconditionally under standard
Lean axioms:

* **Claim A.2** (`\label{t:psistabilized}`, L739–749): proved verbatim (and in the Eq. `(A.3)`
  variant) with universal constant `c_θ = 1`.
* **Counterexample to literal Theorem A.1 L732**: proves that the literal EPR stabilizer
  conclusion at L732 fails for every `θ` with `cos θ ≠ sin θ` even at `ε = 0`.
* **Generalized pull-swap lemma (`pull_swap_psiTheta`)**: generalizes Lemma 2.5 to arbitrary
  `extendedPsiState n θ ψ` with the same sharp `2 ε` bound.

## Main results

* `Papers.arxiv_1610_00771.psi_stabilized`: **Claim A.2**.
* `Papers.arxiv_1610_00771.psi_stabilized_eq_a3`: Eq. `(A.3)` variant of Claim A.2.
* `Papers.arxiv_1610_00771.psi_from_math_literal_counterexample`: counterexample to literal
  Theorem A.1 L732.
* `Papers.arxiv_1610_00771.pull_swap_psiTheta`: `|ψ_θ⟩` pull-swap bound (`2 ε`).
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

private theorem reindexVec_smul {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    reindexVec e (c • v) = c • reindexVec e v := by
  ext p; simp [reindexVec_apply]

/-! ### Claim A.2 -/

private theorem psi_stabilized_of_zz_and_sin_cos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) {φ : EuclideanSpace ℂ ((Bool × Bool) × ι)} (hφ : ‖φ‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ≤ δ)
    (hSC : 4 * ∑ i : ι, ‖(Real.sin θ : ℂ) * φ.ofLp ((false, false), i) -
      (Real.cos θ : ℂ) * φ.ofLp ((true, true), i)‖ ^ 2 ≤ δ ^ 2) :
    ∃ φ' : EuclideanSpace ℂ ι, ‖φ'‖ = 1 ∧ ‖φ - tensorVec (psiTheta θ) φ'‖ ≤ δ := by
  have hZ_sq : 4 * (∑ i : ι, ‖φ.ofLp ((false, true), i)‖ ^ 2 +
      ∑ i : ι, ‖φ.ofLp ((true, false), i)‖ ^ 2) ≤ δ ^ 2 := by
    have hsq : ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hZ 2
    have heval (a b : Bool) (i : ι) :
        (applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ).ofLp ((a, b), i) =
          if a = b then 0 else -2 * φ.ofLp ((a, b), i) := by
      simp only [PiLp.sub_apply, applyOp_apply, mulVec, dotProduct]
      conv_lhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a, b)]
      · rw [Finset.sum_eq_single i]
        · cases a <;> cases b <;> simp [kroneckerMap_apply] <;> ring
        · intro i' _ hi'; simp [kroneckerMap_apply, Ne.symm hi']
        · intro hn; exact absurd (Finset.mem_univ i) hn
      · intro p _ hp
        rcases p with ⟨pa, pb⟩
        refine Finset.sum_eq_zero fun i' _ => ?_
        cases a <;> cases b <;> cases pa <;> cases pb <;> simp_all [kroneckerMap_apply]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [EuclideanSpace.norm_sq_eq] at hsq
    conv_lhs at hsq => rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, heval] at hsq
    have hnorm_m2 (z : ℂ) : ‖-2 * z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
      rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, mul_pow]; norm_num
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, norm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero, add_zero, zero_add, hnorm_m2, ← Finset.mul_sum] at hsq
    linarith
  refine exists_unit_tensorVec_psiTheta_close θ hφ hδ ?_
  simp only [Finset.sum_add_distrib]
  linarith

/-- **Claim A.2** (`\label{t:psistabilized}`, L739–749, citing YN13, BP15):
for any `θ : ℝ` (in particular any `0 < θ < 1` or `0 < θ < π/2`), if `|φ⟩ ∈ ℂ² ⊗ ℂ² ⊗ H` is a
unit state satisfying both `‖(σ^z_1 σ^z_2 - I)|φ⟩‖ ≤ δ` and
`‖(sin θ · σ^x_1 (I + σ^z_2) - cos θ · σ^x_2 (I - σ^z_2))|φ⟩‖ ≤ δ` (L742), then there exists a
unit vector `|φ'⟩ ∈ H` with `‖|φ⟩ - |ψ_θ⟩ ⊗ |φ'⟩‖ ≤ δ` (universal constant `c_θ = 1`). -/
theorem psi_stabilized {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) {φ : EuclideanSpace ℂ ((Bool × Bool) × ι)} (hφ : ‖φ‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ≤ δ)
    (hX : ‖applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
      (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) ⊗ₖ
        (1 : Matrix ι ι ℂ)) φ‖ ≤ δ) :
    ∃ φ' : EuclideanSpace ℂ ι, ‖φ'‖ = 1 ∧ ‖φ - tensorVec (psiTheta θ) φ'‖ ≤ δ := by
  refine psi_stabilized_of_zz_and_sin_cos θ hφ hδ hZ ?_
  have hsq : ‖applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
      (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) ⊗ₖ
        (1 : Matrix ι ι ℂ)) φ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  conv_lhs at hsq => rw [Fintype.sum_prod_type]
  have h10_le :
      ∑ i : ι, ‖(applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) ⊗ₖ
          (1 : Matrix ι ι ℂ)) φ).ofLp ((true, false), i)‖ ^ 2 ≤ δ ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun p : Bool × Bool =>
        ∑ i : ι, ‖(applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) ⊗ₖ
            (1 : Matrix ι ι ℂ)) φ).ofLp (p, i)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (true, false))) hsq
  have h10_eval (i : ι) :
      (applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) ⊗ₖ
          (1 : Matrix ι ι ℂ)) φ).ofLp ((true, false), i) =
      2 * ((Real.sin θ : ℂ) * φ.ofLp ((false, false), i) -
        (Real.cos θ : ℂ) * φ.ofLp ((true, true), i)) := by
    simp only [applyOp_apply, mulVec, dotProduct]
    conv_lhs => rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hkill (p : Bool × Bool) :
        ∑ i' : ι, ((((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) ⊗ₖ
            (1 : Matrix ι ι ℂ)) ((true, false), i) (p, i')) * φ.ofLp (p, i') =
        ((((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * (1 - pauliZ)))) :
            Matrix (Bool × Bool) (Bool × Bool) ℂ) (true, false) p) * φ.ofLp (p, i) := by
      rw [Finset.sum_eq_single i]
      · simp [kroneckerMap_apply]
      · intro i' _ hi'; simp [kroneckerMap_apply, Ne.symm hi']
      · intro hn; exact absurd (Finset.mem_univ i) hn
    simp_rw [hkill]
    simp [Matrix.mul_apply, kroneckerMap_apply, pauliX_apply, pauliZ_apply]
    ring
  simp_rw [h10_eval] at h10_le
  have hnorm2 (z : ℂ) : ‖2 * z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]; norm_num
  simp_rw [hnorm2, ← Finset.mul_sum] at h10_le
  exact h10_le

/-- Eq. `(\ref{eq:psi-assumptions3})` variant of Claim A.2 (L718–720):
`‖(σ^z_1 σ^z_2 - I)|φ⟩‖ ≤ δ` and
`‖(sin θ · σ^x_1 ⊗ (I + σ^z_2) - cos θ · (I - σ^z_1) ⊗ σ^x_2)|φ⟩‖ ≤ δ`
likewise imply `‖|φ⟩ - |ψ_θ⟩ ⊗ |φ'⟩‖ ≤ δ`. -/
theorem psi_stabilized_eq_a3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) {φ : EuclideanSpace ℂ ((Bool × Bool) × ι)} (hφ : ‖φ‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ≤ δ)
    (hX : ‖applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
      (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ (1 : Matrix ι ι ℂ)) φ‖ ≤ δ) :
    ∃ φ' : EuclideanSpace ℂ ι, ‖φ'‖ = 1 ∧ ‖φ - tensorVec (psiTheta θ) φ'‖ ≤ δ := by
  refine psi_stabilized_of_zz_and_sin_cos θ hφ hδ hZ ?_
  have hsq : ‖applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
      (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ (1 : Matrix ι ι ℂ)) φ‖ ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hX 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  conv_lhs at hsq => rw [Fintype.sum_prod_type]
  have h10_le :
      ∑ i : ι, ‖(applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ
          (1 : Matrix ι ι ℂ)) φ).ofLp ((true, false), i)‖ ^ 2 ≤ δ ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun p : Bool × Bool =>
        ∑ i : ι, ‖(applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ
            (1 : Matrix ι ι ℂ)) φ).ofLp (p, i)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (true, false))) hsq
  have h10_eval (i : ι) :
      (applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ
          (1 : Matrix ι ι ℂ)) φ).ofLp ((true, false), i) =
      2 * ((Real.sin θ : ℂ) * φ.ofLp ((false, false), i) -
        (Real.cos θ : ℂ) * φ.ofLp ((true, true), i)) := by
    simp only [applyOp_apply, mulVec, dotProduct]
    conv_lhs => rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hkill (p : Bool × Bool) :
        ∑ i' : ι, ((((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ
            (1 : Matrix ι ι ℂ)) ((true, false), i) (p, i')) * φ.ofLp (p, i') =
        ((((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) :
            Matrix (Bool × Bool) (Bool × Bool) ℂ) (true, false) p) * φ.ofLp (p, i) := by
      rw [Finset.sum_eq_single i]
      · simp [kroneckerMap_apply]
      · intro i' _ hi'; simp [kroneckerMap_apply, Ne.symm hi']
      · intro hn; exact absurd (Finset.mem_univ i) hn
    simp_rw [hkill]
    simp [kroneckerMap_apply, pauliX_apply, pauliZ_apply]
    ring
  simp_rw [h10_eval] at h10_le
  have hnorm2 (z : ℂ) : ‖2 * z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]; norm_num
  simp_rw [hnorm2, ← Finset.mul_sum] at h10_le
  exact h10_le

/-! ### Counterexample to literal Theorem A.1 L732 -/

/-- **Counterexample to literal Theorem A.1 L732** (`arXiv:1610.00771`, `main.tex:732`):
For `n = 1` and `θ ∈ (0, π/2)` with `cos θ ≠ sin θ` (e.g., `θ = π/6`), the exact state `|ψ_θ⟩`
with `X_A = X_B = σ^x` and `Z_A = Z_B = σ^z` satisfies all hypotheses (A.1)–(A.4) of Theorem A.1
with `ε = 0`, yet `‖(σ^x ⊗ σ^x)|ψ_θ⟩ - |ψ_θ⟩‖ = √2 |cos θ - sin θ| > 0`, refuting the literal
EPR-stabilizer claim `‖(X'_j)_A ⊗ (X'_j)_B |ψ'⟩ - |ψ'⟩‖ = O(n ε)` at L732. -/
theorem psi_from_math_literal_counterexample {θ : ℝ} (hneq : Real.cos θ ≠ Real.sin θ) :
    let ψ := psiTheta θ
    let X_A : Fin 1 → Matrix Bool Bool ℂ := fun _ => pauliX
    let Z_A : Fin 1 → Matrix Bool Bool ℂ := fun _ => pauliZ
    ‖ψ‖ = 1 ∧
    (∀ j, IsReflection (X_A j) ∧ IsReflection (Z_A j) ∧ anticommutator (X_A j) (Z_A j) = 0) ∧
    (∀ j, ‖applyOp (Z_A j ⊗ₖ Z_A j) ψ - ψ‖ = 0) ∧
    (∀ j, ‖applyOp ((Real.sin θ : ℂ) • (X_A j ⊗ₖ (1 + Z_A j)) -
      (Real.cos θ : ℂ) • ((1 - Z_A j) ⊗ₖ X_A j)) ψ‖ = 0) ∧
    (∀ (X'_A X'_B : Matrix (Bool × (Fin 1 → Bool × Bool)) (Bool × (Fin 1 → Bool × Bool)) ℂ),
      IsReflection X'_A → IsReflection X'_B →
      ‖applyOp ((X'_A - X_A 0 ⊗ₖ 1) ⊗ₖ (1 : Matrix (Bool × (Fin 1 → Bool × Bool)) _ ℂ))
        (extendedPsiState 1 θ ψ)‖ = 0 →
      ‖applyOp ((1 : Matrix (Bool × (Fin 1 → Bool × Bool)) _ ℂ) ⊗ₖ (X'_B - X_A 0 ⊗ₖ 1))
        (extendedPsiState 1 θ ψ)‖ = 0 →
      0 < ‖applyOp (X'_A ⊗ₖ X'_B) (extendedPsiState 1 θ ψ) - extendedPsiState 1 θ ψ‖) := by
  dsimp only
  refine ⟨norm_psiTheta θ, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨pauliX_isReflection, pauliZ_isReflection, ?_⟩
    rw [anticommutator_eq, pauliX_mul_pauliZ, neg_add_cancel]
  · intro j
    rw [applyOp_pauliZ_kronecker_psiTheta, sub_self, norm_zero]
  · intro j
    have h0 : applyOp ((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) (psiTheta θ) = 0 := by
      ext ⟨a, b⟩
      simp only [applyOp_apply, PiLp.zero_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_bool]
      cases a <;> cases b <;> simp [kroneckerMap_apply, psiTheta_apply]; ring
    rw [h0, norm_zero]
  · intro X'_A X'_B hXA' hXB' hclA hclB
    have heqA : applyOp (X'_A ⊗ₖ (1 : Matrix (Bool × (Fin 1 → Bool × Bool)) _ ℂ))
        (extendedPsiState 1 θ (psiTheta θ)) =
        applyOp ((pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)) ⊗ₖ 1)
          (extendedPsiState 1 θ (psiTheta θ)) := by
      rw [sub_kronecker, applyOp_sub, norm_eq_zero, sub_eq_zero] at hclA
      exact hclA
    have heqB : applyOp ((1 : Matrix (Bool × (Fin 1 → Bool × Bool)) _ ℂ) ⊗ₖ X'_B)
        (extendedPsiState 1 θ (psiTheta θ)) =
        applyOp (1 ⊗ₖ (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)))
          (extendedPsiState 1 θ (psiTheta θ)) := by
      rw [kronecker_sub, applyOp_sub, norm_eq_zero, sub_eq_zero] at hclB
      exact hclB
    have hact : applyOp (X'_A ⊗ₖ X'_B) (extendedPsiState 1 θ (psiTheta θ)) =
        applyOp ((pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)) ⊗ₖ
          (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)))
          (extendedPsiState 1 θ (psiTheta θ)) := by
      rw [show X'_A ⊗ₖ X'_B = (X'_A ⊗ₖ (1 : Matrix _ _ ℂ)) * (1 ⊗ₖ X'_B) by
            rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
        applyOp_mul, heqB, ← applyOp_mul,
        show (X'_A ⊗ₖ (1 : Matrix _ _ ℂ)) *
            (1 ⊗ₖ (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ))) =
            (1 ⊗ₖ (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ))) * (X'_A ⊗ₖ 1) by
            rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.mul_one, Matrix.one_mul],
        applyOp_mul, heqA, ← applyOp_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hact, show applyOp ((pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)) ⊗ₖ
          (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ))) (extendedPsiState 1 θ (psiTheta θ)) -
          extendedPsiState 1 θ (psiTheta θ) =
        applyOp (((pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)) ⊗ₖ
            (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ))) -
            ((1 ⊗ₖ 1) ⊗ₖ (1 ⊗ₖ 1))) (extendedPsiState 1 θ (psiTheta θ)) by
        rw [applyOp_sub, one_kronecker_one, one_kronecker_one, applyOp_one]]
    have hnorm_eq :
        ‖applyOp (((pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)) ⊗ₖ
            (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ))) -
            ((1 ⊗ₖ 1) ⊗ₖ (1 ⊗ₖ 1))) (extendedPsiState 1 θ (psiTheta θ))‖ =
          ‖applyOp (pauliX ⊗ₖ pauliX) (psiTheta θ) - psiTheta θ‖ := by
      have hsub :
          applyOp (((pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ)) ⊗ₖ
              (pauliX ⊗ₖ (1 : Matrix (Fin 1 → Bool × Bool) _ ℂ))) -
              ((1 ⊗ₖ 1) ⊗ₖ (1 ⊗ₖ 1))) (extendedPsiState 1 θ (psiTheta θ)) =
            extendedPsiState 1 θ (applyOp (pauliX ⊗ₖ pauliX) (psiTheta θ) - psiTheta θ) := by
        rw [applyOp_sub, applyOp_kronecker_extendedPsiState, applyOp_kronecker_extendedPsiState]
        ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
        simp only [PiLp.sub_apply, applyOp_one, one_kronecker_one, extendedPsiState_apply]; ring
      rw [hsub, norm_extendedPsiState]
    rw [hnorm_eq]
    have hsq_pos : 0 < ‖applyOp (pauliX ⊗ₖ pauliX) (psiTheta θ) - psiTheta θ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, PiLp.sub_apply, applyOp_apply, mulVec, dotProduct,
        Fintype.sum_prod_type, kroneckerMap_apply, psiTheta_apply, pauliX_apply,
        Bool.not_true, Bool.not_false]
      have hdiff_ne : Real.sin θ - Real.cos θ ≠ 0 := sub_ne_zero.mpr hneq.symm
      have hpos : 0 < (Real.sin θ - Real.cos θ) ^ 2 := sq_pos_of_ne_zero hdiff_ne
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, add_zero,
        zero_add, sub_zero, norm_zero, zero_pow two_ne_zero, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsym : (Real.cos θ - Real.sin θ) ^ 2 = (Real.sin θ - Real.cos θ) ^ 2 := by ring
      rw [hsym]; linarith
    exact lt_of_le_of_ne (norm_nonneg _)
      (fun h0 => by rw [← h0, zero_pow two_ne_zero] at hsq_pos; linarith)

/-! ### Generalized pull-swap lemma for `|ψ_θ⟩`, repaired Theorem A.1, and Corollary A.3 -/

/-- Analogue of Lemma 2.5 for `extendedPsiState n θ ψ`: under Eq. (A.1)–(A.3), the same swap
operator `aliceSwapOp` satisfies `‖(S_i - S'_i) |ψ'⟩‖ ≤ 2 ε` for EVERY `θ : ℝ`! -/
theorem pull_swap_psiTheta {n : ℕ} (θ : ℝ) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (X_A_fam Z_A_fam : Fin n → Matrix ιA ιA ℂ) (X_B_fam Z_B_fam : Fin n → Matrix ιB ιB ℂ)
    (i : Fin n)
    (hXA : IsReflection (X_A_fam i)) (hZA : IsReflection (Z_A_fam i))
    (hXB : IsReflection (X_B_fam i)) (hZB : IsReflection (Z_B_fam i))
    (hantiA : anticommutator (X_A_fam i) (Z_A_fam i) = 0)
    (hantiB : anticommutator (X_B_fam i) (Z_B_fam i) = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstabZ : ‖applyOp (Z_A_fam i ⊗ₖ Z_B_fam i) ψ - ψ‖ ≤ ε)
    (hstabX : ‖applyOp ((Real.sin θ : ℂ) • (X_A_fam i ⊗ₖ (1 + Z_B_fam i)) -
      (Real.cos θ : ℂ) • ((1 - Z_A_fam i) ⊗ₖ X_B_fam i)) ψ‖ ≤ ε) :
    ‖applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ) -
      applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i) (extendedPsiState n θ ψ)‖ ≤ 2 * ε := by
  classical
  let X_A := X_A_fam i; let Z_A := Z_A_fam i; let X_B := X_B_fam i; let Z_B := Z_B_fam i
  -- Use 1-qubit Stone–von Neumann on Alice and Bob to isolate qubit 1
  obtain ⟨L_A, U_A, hUA1, hUA2, hUAX, hUAZ⟩ := exists_unitary_of_pauli_reflections
    (n := 1) (fun _ => X_A) (fun _ => Z_A) (fun _ => hXA) (fun _ => hZA) (fun _ => hantiA)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
  obtain ⟨L_B, U_B, hUB1, hUB2, hUBX, hUBZ⟩ := exists_unitary_of_pauli_reflections
    (n := 1) (fun _ => X_B) (fun _ => Z_B) (fun _ => hXB) (fun _ => hZB) (fun _ => hantiB)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
  -- Convert (Fin 1 → Bool) ≃ Bool
  let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let V_A : Matrix (Bool × L_A) ιA ℂ := U_A.submatrix (Equiv.prodCongr e1.symm (Equiv.refl L_A)) id
  let V_B : Matrix (Bool × L_B) ιB ℂ := U_B.submatrix (Equiv.prodCongr e1.symm (Equiv.refl L_B)) id
  have hVA1 : V_Aᴴ * V_A = 1 := by
    ext a b
    have h := congrFun (congrFun hUA1 a) b
    rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodCongr e1.symm (Equiv.refl L_A))] at h
    simpa [V_A, conjTranspose_apply, Matrix.mul_apply] using h
  have hVA2 : V_A * V_Aᴴ = 1 := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    have h := congrFun (congrFun hUA2 (e1.symm a, l)) (e1.symm b, l')
    simpa [V_A, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      e1.symm.injective.eq_iff] using h
  have hVB1 : V_Bᴴ * V_B = 1 := by
    ext a b
    have h := congrFun (congrFun hUB1 a) b
    rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodCongr e1.symm (Equiv.refl L_B))] at h
    simpa [V_B, conjTranspose_apply, Matrix.mul_apply] using h
  have hVB2 : V_B * V_Bᴴ = 1 := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    have h := congrFun (congrFun hUB2 (e1.symm a, l)) (e1.symm b, l')
    simpa [V_B, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      e1.symm.injective.eq_iff] using h
  have hq1 (M : Matrix Bool Bool ℂ) (a b : Bool) :
      qubitOp 1 0 M (e1.symm a) (e1.symm b) = M a b := by
    simp [qubitOp_apply, e1]
  have hVAX : V_A * X_A * V_Aᴴ = pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ) := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    have h := congrFun (congrFun (hUAX 0) (e1.symm a, l)) (e1.symm b, l')
    simpa [V_A, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using h
  have hVAZ : V_A * Z_A * V_Aᴴ = pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ) := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    have h := congrFun (congrFun (hUAZ 0) (e1.symm a, l)) (e1.symm b, l')
    simpa [V_A, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using h
  have hVBX : V_B * X_B * V_Bᴴ = pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ) := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    have h := congrFun (congrFun (hUBX 0) (e1.symm a, l)) (e1.symm b, l')
    simpa [V_B, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using h
  have hVBZ : V_B * Z_B * V_Bᴴ = pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ) := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    have h := congrFun (congrFun (hUBZ 0) (e1.symm a, l)) (e1.symm b, l')
    simpa [V_B, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using h
  -- Rotate ψ to φ ∈ (Bool × Bool) × (L_A × L_B) and apply psi_stabilized_eq_a3
  let e := Equiv.prodProdProdComm Bool L_A Bool L_B
  let φ : EuclideanSpace ℂ ((Bool × Bool) × (L_A × L_B)) :=
    reindexVec e (applyOp (V_A ⊗ₖ V_B) ψ)
  have hVAB1 : (V_A ⊗ₖ V_B)ᴴ * (V_A ⊗ₖ V_B) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hVA1, hVB1, one_kronecker_one]
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_reindexVec, norm_applyOp_of_isometry hVAB1, hψ]
  have hcomm_e (M N : Matrix Bool Bool ℂ) (v : EuclideanSpace ℂ ((Bool × L_A) × (Bool × L_B))) :
      applyOp ((M ⊗ₖ N) ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) (reindexVec e v) =
        reindexVec e (applyOp ((M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
          (N ⊗ₖ (1 : Matrix L_B L_B ℂ))) v) := by
    ext ⟨⟨a, b⟩, ⟨lA, lB⟩⟩
    simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hL :
        ∑ p : Bool × Bool, ∑ q : L_A × L_B,
            (((M ⊗ₖ N) ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) ((a, b), (lA, lB)) (p, q)) *
              v.ofLp (e.symm (p, q)) =
          ∑ a' : Bool, ∑ b' : Bool, M a a' * N b b' * v.ofLp ((a', lA), (b', lB)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single (lA, lB)]
      · simp [kroneckerMap_apply, e]
      · intro q _ hq; rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq), mul_zero, zero_mul]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hR :
        ∑ p1 : Bool × L_A, ∑ p2 : Bool × L_B,
            (((M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ (N ⊗ₖ (1 : Matrix L_B L_B ℂ)))
              (e.symm ((a, b), (lA, lB))) (p1, p2)) * v.ofLp (p1, p2) =
          ∑ a' : Bool, ∑ b' : Bool, M a a' * N b b' * v.ofLp ((a', lA), (b', lB)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single lA]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single lB]
        · simp [kroneckerMap_apply, e]
        · intro lB' _ hlB'; simp [kroneckerMap_apply, e, Ne.symm hlB']
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro lA' _ hlA'
        refine Finset.sum_eq_zero fun p2 _ => by simp [kroneckerMap_apply, e, Ne.symm hlA']
      · intro hn; exact absurd (Finset.mem_univ _) hn
    exact hL.trans hR.symm
  have hZ_φ :
      ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) φ - φ‖ ≤ ε := by
    rw [show φ = reindexVec e (applyOp (V_A ⊗ₖ V_B) ψ) from rfl, hcomm_e, ← reindexVec_sub,
      norm_reindexVec, ← applyOp_mul,
      show ((pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ (pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ))) *
          (V_A ⊗ₖ V_B) = (V_A ⊗ₖ V_B) * (Z_A ⊗ₖ Z_B) by
        rw [← hVAZ, ← hVBZ, ← mul_kronecker_mul, ← mul_kronecker_mul]
        congr 1 <;> [rw [Matrix.mul_assoc, hVA1, Matrix.mul_one];
          rw [Matrix.mul_assoc, hVB1, Matrix.mul_one]],
      applyOp_mul, ← applyOp_map_sub, norm_applyOp_of_isometry hVAB1]
    exact hstabZ
  have hX_φ :
      ‖applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ
          (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) φ‖ ≤ ε := by
    rw [sub_kronecker, smul_kronecker, smul_kronecker, applyOp_sub, applyOp_smul, applyOp_smul,
      show φ = reindexVec e (applyOp (V_A ⊗ₖ V_B) ψ) from rfl, hcomm_e, hcomm_e, ← reindexVec_smul,
      ← reindexVec_smul, ← reindexVec_sub, norm_reindexVec, ← applyOp_mul, ← applyOp_mul]
    have h1 : ((pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ ((1 + pauliZ) ⊗ₖ (1 : Matrix L_B L_B ℂ))) *
        (V_A ⊗ₖ V_B) = (V_A ⊗ₖ V_B) * (X_A ⊗ₖ (1 + Z_B)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      congr 1
      · rw [← hVAX, Matrix.mul_assoc, hVA1, Matrix.mul_one]
      · rw [add_kronecker, one_kronecker_one, Matrix.add_mul, Matrix.one_mul, ← hVBZ,
          Matrix.mul_assoc, hVB1, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
    have h2 : (((1 - pauliZ) ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ (pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ))) *
        (V_A ⊗ₖ V_B) = (V_A ⊗ₖ V_B) * ((1 - Z_A) ⊗ₖ X_B) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      congr 1
      · rw [sub_kronecker, one_kronecker_one, Matrix.sub_mul, Matrix.one_mul, ← hVAZ,
          Matrix.mul_assoc, hVA1, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
      · rw [← hVBX, Matrix.mul_assoc, hVB1, Matrix.mul_one]
    rw [h1, h2, applyOp_mul, applyOp_mul, ← applyOp_map_smul (V_A ⊗ₖ V_B),
      ← applyOp_map_smul (V_A ⊗ₖ V_B), ← applyOp_map_sub (V_A ⊗ₖ V_B),
      norm_applyOp_of_isometry hVAB1, ← applyOp_smul, ← applyOp_smul, ← applyOp_sub]
    exact hstabX
  obtain ⟨φ', _, hclose⟩ := psi_stabilized_eq_a3 θ hφ_norm hε hZ_φ hX_φ
  -- Pull back the ideal state ψ_ideal := (V_Aᴴ ⊗ V_Bᴴ) (e⁻¹ (|ψ_θ⟩ ⊗ |φ'⟩))
  let ψ_ideal : EuclideanSpace ℂ (ιA × ιB) :=
    applyOp (V_Aᴴ ⊗ₖ V_Bᴴ) (reindexVec e.symm (tensorVec (psiTheta θ) φ'))
  have hψ_close : ‖ψ - ψ_ideal‖ ≤ ε := by
    rw [← norm_applyOp_of_isometry hVAB1, applyOp_map_sub, ← applyOp_mul,
      show (V_A ⊗ₖ V_B) * (V_Aᴴ ⊗ₖ V_Bᴴ) = 1 by
        rw [← mul_kronecker_mul, hVA2, hVB2, one_kronecker_one],
      applyOp_one, ← norm_reindexVec e, reindexVec_sub]
    have hcancel : reindexVec e (reindexVec e.symm (tensorVec (psiTheta θ) φ')) =
        tensorVec (psiTheta θ) φ' := by ext p; simp [reindexVec_apply]
    rw [hcancel]
    exact hclose
  -- On ψ_ideal, S_i and S'_i agree IDENTICALLY!
  have hideal_eq :
      applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ_ideal) =
        applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i) (extendedPsiState n θ ψ_ideal) := by
    -- Conjugated swap is exact qubit swap between system qubit and A'_{i,1} vs A'_{i,2}
    have hVA_swap : (V_A ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
        aliceSwapOp X_A_fam Z_A_fam i * (V_Aᴴ ⊗ₖ 1) =
        aliceSwapOp (fun _ => pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ))
          (fun _ => pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) i := by
      -- Since aliceSwapOp is a polynomial in (X_A, Z_A) on the ιA factor, conjugation by V_A ⊗ 1
      -- replaces X_A ↦ σ^x ⊗ 1 and Z_A ↦ σ^z ⊗ 1!
      have hY_conj : V_A * (X_A * Z_A) * V_Aᴴ =
          (pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ)) * (pauliZ ⊗ₖ 1) := by
        calc V_A * (X_A * Z_A) * V_Aᴴ = V_A * X_A * (V_Aᴴ * V_A) * Z_A * V_Aᴴ := by
              rw [hVA1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (V_A * X_A * V_Aᴴ) * (V_A * Z_A * V_Aᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVAX, hVAZ]
      dsimp only [X_A, Z_A] at hVAX hVAZ hY_conj
      simp only [aliceSwapOp_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hVA2, hVAX, hVAZ, hY_conj]
    let I_anc : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ := 1
    let V_ext := (V_A ⊗ₖ I_anc) ⊗ₖ (V_B ⊗ₖ I_anc)
    have hVAB_ext_iso : V_extᴴ * V_ext = 1 := by
      dsimp only [V_ext, I_anc]
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        hVA1, hVB1]
      simp only [Matrix.mul_one, one_kronecker_one]
    have hVAB_ext_unit :
        V_ext * V_extᴴ = ((1 : Matrix (Bool × L_A) (Bool × L_A) ℂ) ⊗ₖ I_anc) ⊗ₖ
          ((1 : Matrix (Bool × L_B) (Bool × L_B) ℂ) ⊗ₖ I_anc) := by
      dsimp only [V_ext, I_anc]
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        hVA2, hVB2]
      simp only [Matrix.mul_one]
    -- Apply unitary V_ext to both sides and compare entrywise!
    suffices hrot : applyOp V_ext (applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1)
          (extendedPsiState n θ ψ_ideal)) =
        applyOp V_ext (applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i)
          (extendedPsiState n θ ψ_ideal)) by
      have h := congrArg (applyOp V_extᴴ) hrot
      rw [← applyOp_mul V_extᴴ V_ext, ← applyOp_mul V_extᴴ V_ext, hVAB_ext_iso,
        applyOp_one, applyOp_one] at h
      exact h
    have hV_ext_psi : applyOp V_ext (extendedPsiState n θ ψ_ideal) =
        extendedPsiState n θ (reindexVec e.symm (tensorVec (psiTheta θ) φ')) := by
      have hprod_ext (u : EuclideanSpace ℂ (ιA × ιB)) :
          applyOp V_ext (extendedPsiState n θ u) =
            extendedPsiState n θ (applyOp (V_A ⊗ₖ V_B) u) := by
        ext ⟨⟨pA, xA⟩, ⟨pB, xB⟩⟩
        simp only [applyOp_apply, extendedPsiState_apply, mulVec, dotProduct]
        rw [Fintype.sum_prod_type]
        have hsum_inner (qA : ιA × (Fin n → Bool × Bool)) :
            ∑ qB : ιB × (Fin n → Bool × Bool),
              V_ext ((pA, xA), (pB, xB)) (qA, qB) * (extendedPsiState n θ u).ofLp (qA, qB) =
            ∑ b' : ιB,
              (V_A pA qA.1 * I_anc xA qA.2) * V_B pB b' *
                (u.ofLp (qA.1, b') * (ancillaState n θ).ofLp qA.2 *
                  (ancillaState n θ).ofLp xB) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single xB]
          · dsimp only [V_ext, I_anc]
            rw [kroneckerMap_apply, kroneckerMap_apply, kroneckerMap_apply, extendedPsiState_apply]
            simp
          · intro yB _ hyB
            dsimp only [V_ext, I_anc]
            rw [kroneckerMap_apply, kroneckerMap_apply, kroneckerMap_apply]
            simp [Ne.symm hyB]
          · intro hn; exact absurd (Finset.mem_univ xB) hn
        rw [Finset.sum_congr rfl fun qA _ => hsum_inner qA]
        rw [Fintype.sum_prod_type]
        have hsum_outer (a' : ιA) :
            ∑ yA : Fin n → Bool × Bool, ∑ b' : ιB,
              (V_A pA a' * I_anc xA yA) * V_B pB b' *
                (u.ofLp (a', b') * (ancillaState n θ).ofLp yA * (ancillaState n θ).ofLp xB) =
            ∑ b' : ιB, (V_A pA a' * V_B pB b' * u.ofLp (a', b')) *
              ((ancillaState n θ).ofLp xA * (ancillaState n θ).ofLp xB) := by
          rw [Finset.sum_eq_single xA]
          · refine Finset.sum_congr rfl fun b' _ => by simp [I_anc]; ring
          · intro yA _ hyA
            refine Finset.sum_eq_zero fun b' _ => by simp [I_anc, Ne.symm hyA]
          · intro hn; exact absurd (Finset.mem_univ xA) hn
        simp_rw [hsum_outer, ← Finset.sum_mul, Fintype.sum_prod_type]
        simp only [kroneckerMap_apply]; ring
      rw [hprod_ext, show ψ_ideal = applyOp (V_Aᴴ ⊗ₖ V_Bᴴ)
        (reindexVec e.symm (tensorVec (psiTheta θ) φ')) from rfl, ← applyOp_mul,
        show (V_A ⊗ₖ V_B) * (V_Aᴴ ⊗ₖ V_Bᴴ) = 1 by
          rw [← mul_kronecker_mul, hVA2, hVB2, one_kronecker_one], applyOp_one]
    have hL_act :
        applyOp V_ext
            (applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1) (extendedPsiState n θ ψ_ideal)) =
        applyOp (aliceSwapOp (fun _ => pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ))
            (fun _ => pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) i ⊗ₖ 1)
          (extendedPsiState n θ (reindexVec e.symm (tensorVec (psiTheta θ) φ'))) := by
      rw [← hV_ext_psi, ← applyOp_mul, ← applyOp_mul]
      congr 1
      have hconj : V_ext * (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) * V_extᴴ =
          aliceSwapOp (fun _ => pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ))
            (fun _ => pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) i ⊗ₖ 1 := by
        dsimp only [V_ext, I_anc]
        rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
          conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
          ← mul_kronecker_mul, hVB2, Matrix.mul_one, one_kronecker_one, hVA_swap]
      calc V_ext * (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1)
          = (V_ext * (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1) * V_extᴴ) * V_ext := by
            rw [Matrix.mul_assoc, hVAB_ext_iso, Matrix.mul_one]
        _ = _ := by rw [hconj]
    have hR_act :
        applyOp V_ext
            (applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i) (extendedPsiState n θ ψ_ideal)) =
        applyOp (bobSwapOnAliceAncilla (fun _ => pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ))
            (fun _ => pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ)) i)
          (extendedPsiState n θ (reindexVec e.symm (tensorVec (psiTheta θ) φ'))) := by
      rw [← hV_ext_psi, ← applyOp_mul, ← applyOp_mul]
      congr 1
      have hYB : V_B * (X_B * Z_B) * V_Bᴴ =
          (pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ)) * (pauliZ ⊗ₖ 1) := by
        calc V_B * (X_B * Z_B) * V_Bᴴ = V_B * X_B * (V_Bᴴ * V_B) * Z_B * V_Bᴴ := by
              rw [hVB1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (V_B * X_B * V_Bᴴ) * (V_B * Z_B * V_Bᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVBX, hVBZ]
      have hconj : V_ext * bobSwapOnAliceAncilla X_B_fam Z_B_fam i * V_extᴴ =
          bobSwapOnAliceAncilla (fun _ => pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ))
            (fun _ => pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ)) i := by
        dsimp only [X_B, Z_B] at hVBX hVBZ hYB
        rw [bobSwapOnAliceAncilla_eq, bobSwapOnAliceAncilla_eq]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one]
        congr 1
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
        · rw [hVAB_ext_unit]
          ext ⟨⟨a, x⟩, ⟨b, y⟩⟩ ⟨⟨a', x'⟩, ⟨b', y'⟩⟩
          simp only [I_anc, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> by_cases h3 : b = b' <;>
            by_cases h4 : y = y' <;> simp [h1, h2, h3, h4]
        · dsimp only [V_ext, I_anc]
          simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.mul_one, Matrix.one_mul, hVA2, hVBX]
        · dsimp only [V_ext, I_anc]
          simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.mul_one, Matrix.one_mul, hVA2, hVBZ]
        · dsimp only [V_ext, I_anc]
          simp only [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul,
            ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hVA2, hYB]
      calc V_ext * bobSwapOnAliceAncilla X_B_fam Z_B_fam i
          = (V_ext * bobSwapOnAliceAncilla X_B_fam Z_B_fam i * V_extᴴ) * V_ext := by
            rw [Matrix.mul_assoc, hVAB_ext_iso, Matrix.mul_one]
        _ = _ := by rw [hconj]
    rw [hL_act, hR_act]
    -- Compare entrywise via `applyOp_kronecker_extendedPsiState` and `pairQubit*_ancillaState`.
    let v_sys := reindexVec e.symm (tensorVec (psiTheta θ) φ')
    have hsys_act (M N : Matrix Bool Bool ℂ) (a : Bool) (lA : L_A) (b : Bool) (lB : L_B) :
        (applyOp ((M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ (N ⊗ₖ (1 : Matrix L_B L_B ℂ))) v_sys).ofLp
          ((a, lA), (b, lB)) =
        (applyOp (M ⊗ₖ N) (psiTheta θ)).ofLp (a, b) * φ'.ofLp (lA, lB) := by
      have h := congrArg (fun u => u.ofLp ((a, b), (lA, lB))) (hcomm_e M N v_sys)
      have hv_re : reindexVec e v_sys = tensorVec (psiTheta θ) φ' := by
        ext p; simp [v_sys, reindexVec_apply]
      rw [hv_re, applyOp_kronecker_tensorVec, applyOp_one, tensorVec_apply, reindexVec_apply] at h
      simpa [e] using h.symm
    have hXZ_A : Complex.I • ((pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ)) * (pauliZ ⊗ₖ 1)) =
        pauliY ⊗ₖ (1 : Matrix L_A L_A ℂ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, ← smul_kronecker,
        show Complex.I • (pauliX * pauliZ) = pauliY by
          ext u v; cases u <;> cases v <;> simp [Matrix.mul_apply]]
    have hXZ_B : Complex.I • ((pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ)) * (pauliZ ⊗ₖ 1)) =
        pauliY ⊗ₖ (1 : Matrix L_B L_B ℂ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, ← smul_kronecker,
        show Complex.I • (pauliX * pauliZ) = pauliY by
          ext u v; cases u <;> cases v <;> simp [Matrix.mul_apply]]
    have hL_exp :
        applyOp (aliceSwapOp (fun _ => pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ))
            (fun _ => pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) i ⊗ₖ 1) (extendedPsiState n θ v_sys) =
        ((2 : ℂ)⁻¹) • (extendedPsiState n θ v_sys +
          applyOp (((pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ pairQubitLeftOp n i pauliX) ⊗ₖ
              ((1 ⊗ₖ (1 : Matrix L_B L_B ℂ)) ⊗ₖ 1)) (extendedPsiState n θ v_sys) +
          applyOp (((pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ pairQubitLeftOp n i pauliZ) ⊗ₖ
              ((1 ⊗ₖ (1 : Matrix L_B L_B ℂ)) ⊗ₖ 1)) (extendedPsiState n θ v_sys) +
          applyOp (((pauliY ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ pairQubitLeftOp n i pauliY) ⊗ₖ
              ((1 ⊗ₖ (1 : Matrix L_B L_B ℂ)) ⊗ₖ 1)) (extendedPsiState n θ v_sys)) := by
      rw [aliceSwapOp_eq, hXZ_A]
      simp only [smul_kronecker, add_kronecker, applyOp_smul, applyOp_add, one_kronecker_one,
        applyOp_one]
    have hR_exp :
        applyOp (bobSwapOnAliceAncilla (fun _ => pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ))
            (fun _ => pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ)) i) (extendedPsiState n θ v_sys) =
        ((2 : ℂ)⁻¹) • (extendedPsiState n θ v_sys +
          applyOp ((((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
              pairQubitRightOp n i pauliX) ⊗ₖ
              ((pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ)) ⊗ₖ 1)) (extendedPsiState n θ v_sys) +
          applyOp ((((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
              pairQubitRightOp n i pauliZ) ⊗ₖ
              ((pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ)) ⊗ₖ 1)) (extendedPsiState n θ v_sys) +
          applyOp ((((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
              pairQubitRightOp n i pauliY) ⊗ₖ
              ((pauliY ⊗ₖ (1 : Matrix L_B L_B ℂ)) ⊗ₖ 1)) (extendedPsiState n θ v_sys)) := by
      rw [bobSwapOnAliceAncilla_eq, hXZ_B]
      simp only [applyOp_smul, applyOp_add, applyOp_one, one_kronecker_one]
    rw [hL_exp, hR_exp]
    ext ⟨⟨⟨a, lA⟩, xA⟩, ⟨⟨b, lB⟩, xB⟩⟩
    simp only [PiLp.smul_apply, PiLp.add_apply, applyOp_kronecker_extendedPsiState, applyOp_one,
      extendedPsiState_apply, applyOp_pairQubitLeft_ancillaState,
      applyOp_pairQubitRight_ancillaState, hsys_act, smul_eq_mul]
    have hsys1 : v_sys.ofLp ((a, lA), (b, lB)) = (psiTheta θ).ofLp (a, b) * φ'.ofLp (lA, lB) := by
      simp [v_sys, reindexVec_apply, e, tensorVec_apply]
    have hancA : (ancillaState n θ).ofLp xA =
        (psiTheta θ).ofLp (xA i) * ∏ k ∈ Finset.univ.erase i, (psiTheta θ).ofLp (xA k) := by
      rw [ancillaState_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hsys1, hancA]
    -- Factor out common scalar φ'(lA, lB) * ∏_{k ≠ i} ψ_θ(xA k) * ancilla(xB), leaving 4-bit eq!
    have h4bit (u v : Bool) :
        (psiTheta θ).ofLp (a, b) * (psiTheta θ).ofLp (u, v) +
          (applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (a, b) *
            (applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (u, v) +
          (applyOp (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (a, b) *
            (applyOp (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (u, v) +
          (applyOp (pauliY ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (a, b) *
            (applyOp (pauliY ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (u, v) =
        (psiTheta θ).ofLp (a, b) * (psiTheta θ).ofLp (u, v) +
          (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX) (psiTheta θ)).ofLp (a, b) *
            (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX) (psiTheta θ)).ofLp (u, v) +
          (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) (psiTheta θ)).ofLp (a, b) *
            (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) (psiTheta θ)).ofLp (u, v) +
          (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliY) (psiTheta θ)).ofLp (a, b) *
            (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliY) (psiTheta θ)).ofLp (u, v) := by
      cases a <;> cases b <;> cases u <;> cases v <;>
        simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
          psiTheta_apply] <;> ring_nf <;> simp [Complex.I_sq]
    have h4 := h4bit (xA i).1 (xA i).2
    linear_combination ((2 : ℂ)⁻¹) * φ'.ofLp (lA, lB) *
      (∏ k ∈ Finset.univ.erase i, (psiTheta θ).ofLp (xA k)) * (ancillaState n θ).ofLp xB * h4
  -- Triangle inequality from ψ to ψ_ideal using reflection norms
  have hS_refl : IsReflection (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ
      (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) := by
    rw [show aliceSwapOp X_A_fam Z_A_fam i = aliceSwapOp (fun _ => X_A) (fun _ => Z_A) i by
      rw [aliceSwapOp_eq, aliceSwapOp_eq]]
    exact (aliceSwapOp_isReflection (fun _ => hXA) (fun _ => hZA) (fun _ => hantiA) i).kronecker
      (IsReflection.one (ι := ιB × (Fin n → Bool × Bool)))
  have hS'_refl : IsReflection (bobSwapOnAliceAncilla (ιA := ιA) X_B_fam Z_B_fam i) := by
    rw [show bobSwapOnAliceAncilla (ιA := ιA) X_B_fam Z_B_fam i =
        bobSwapOnAliceAncilla (ιA := ιA) (fun _ => X_B) (fun _ => Z_B) i by
      rw [bobSwapOnAliceAncilla_eq, bobSwapOnAliceAncilla_eq]]
    exact bobSwapOnAliceAncilla_isReflection (ιA := ιA) (fun _ => hXB) (fun _ => hZB)
      (fun _ => hantiB) i
  have hext_sub : extendedPsiState n θ ψ - extendedPsiState n θ ψ_ideal =
      extendedPsiState n θ (ψ - ψ_ideal) := by
    ext ⟨⟨a, x⟩, ⟨b, y⟩⟩; simp only [PiLp.sub_apply, extendedPsiState_apply]; ring
  have hdiff_ext : ‖extendedPsiState n θ ψ - extendedPsiState n θ ψ_ideal‖ ≤ ε := by
    rw [hext_sub, norm_extendedPsiState]; exact hψ_close
  calc ‖applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1) (extendedPsiState n θ ψ) -
          applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i) (extendedPsiState n θ ψ)‖
      ≤ ‖applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1) (extendedPsiState n θ ψ) -
          applyOp (aliceSwapOp X_A_fam Z_A_fam i ⊗ₖ 1) (extendedPsiState n θ ψ_ideal)‖ +
        ‖applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i) (extendedPsiState n θ ψ_ideal) -
          applyOp (bobSwapOnAliceAncilla X_B_fam Z_B_fam i) (extendedPsiState n θ ψ)‖ := by
        rw [← hideal_eq]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + ε := by
        rw [← applyOp_map_sub, ← applyOp_map_sub,
          @norm_applyOp_reflection _ _ instDecidableEqProd _ hS_refl,
          @norm_applyOp_reflection _ _ instDecidableEqProd _ hS'_refl,
          norm_sub_rev (extendedPsiState n θ ψ_ideal)]
        exact add_le_add hdiff_ext hdiff_ext
    _ = 2 * ε := by ring


end Papers.arxiv_1610_00771
