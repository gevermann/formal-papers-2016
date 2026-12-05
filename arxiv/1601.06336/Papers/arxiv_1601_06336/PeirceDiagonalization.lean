module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyun Liu, Jinchuan Hou, "Strong
   $3$-Commutativity Preserving Maps on Standard Operator Algebras", arXiv:1601.06336,
   https://arxiv.org/abs/1601.06336v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1601_06336.PeirceCorner

import Mathlib.Tactic.Linarith

/-!
# Peirce Diagonalization of Idempotents (Claim 3.2, Claim 3.3, and Step 3)

This module proves Claim 3.2, Claim 3.3, and Step 3 of Meiyun Liu and Jinchuan Hou, *"Strong
$3$-Commutativity Preserving Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`):

1. **Off-diagonal vanishing (`claim_3_2`)**:
   For any nontrivial idempotent `P : 𝒜`, `Φ P` has vanishing off-diagonal Peirce corners
   `P * Φ P * (1 - P) = 0` and `(1 - P) * Φ P * P = 0` (covering both the generic branch
   `S₁₂ ≠ 0 ∧ S₂₁ ≠ 0` and the single-corner edge cases `S₁₂ = 0` or `S₂₁ = 0`).
2. **Diagonalization and complementary idempotent compatibility (`step_3_single`, `claim_3_3`,
   `step_3`)**:
   For any nontrivial idempotent `P : 𝒜`, there exist unique scalars `λ_P, μ_P : 𝕜` and a unique
   square-zero element `N_P ∈ squareZeroSet 𝒜` commuting with `P` such that
   `Φ P = λ_P • P + algebraMap 𝕜 𝒜 μ_P + N_P`, and moreover `λ_{1 - P} = λ_P` and
   `N_{1 - P} = -N_P`.
3. **Unique Peirce invariants (`idempScalar`, `idempShift`, `idempNil`)**:
   Provides canonical named functions together with uniqueness (`idemp_eq_unique`) and complement
   compatibility (`idempScalar_one_sub`, `idempNil_one_sub`).

## Main declarations

* `Papers.arxiv_1601_06336.claim_3_2`,
  `Papers.arxiv_1601_06336.step_3_single`,
  `Papers.arxiv_1601_06336.claim_3_3`,
  `Papers.arxiv_1601_06336.step_3`.
* `Papers.arxiv_1601_06336.idempScalar`,
  `Papers.arxiv_1601_06336.idempShift`,
  `Papers.arxiv_1601_06336.idempNil`,
  `Papers.arxiv_1601_06336.idempNil_comm`,
  `Papers.arxiv_1601_06336.idempNil_mem_squareZeroSet`,
  `Papers.arxiv_1601_06336.idemp_eq`,
  `Papers.arxiv_1601_06336.idemp_eq_unique`,
  `Papers.arxiv_1601_06336.idempScalar_one_sub`,
  `Papers.arxiv_1601_06336.idempNil_one_sub`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Claim 3.2 (`main.tex:319-445`) — `claim_3_2`.
  * Step 3 (`main.tex:287-299, 447-465`) — `step_3_single`, `step_3`, `idempScalar`,
    `idempShift`, `idempNil`.
  * Claim 3.3 (`main.tex:468-495`) — `claim_3_3`, `idempScalar_one_sub`, `idempNil_one_sub`.
-/

public section

namespace Papers.arxiv_1601_06336

section StepThree

private lemma three_comm_ring {R : Type*} [Ring R] (x : R) : x * (3 : R) = 3 * x := by
  have h3 : (3 : R) = 1 + 1 + 1 := by norm_num
  rw [h3]
  noncomm_ring

private lemma corner_kCommutator_three_of_mul_eq {R : Type*} [Ring R] {E S : R}
    (hE : IsIdempotentElem E) (hSE : S * E = E * S * E ∨ E * S = E * S * E) (A : R) :
    E * kCommutator (E * A * E) S 3 * E = kCommutator (E * A * E) (E * S * E) 3 := by
  let S₁ := E * S * E
  let B := E * A * E
  have hE_B : E * B = B := by simp only [B, ← mul_assoc, hE.eq]
  have hB_E : B * E = B := by simp only [B, mul_assoc, hE.eq]
  have hE_S₁ : E * S₁ = S₁ := by simp only [S₁, ← mul_assoc, hE.eq]
  have hS₁_E : S₁ * E = S₁ := by simp only [S₁, mul_assoc, hE.eq]
  have hE_S₁pow : ∀ m : ℕ, E * S₁ ^ (m + 1) = S₁ ^ (m + 1) := fun m ↦ by
    rw [pow_succ', ← mul_assoc, hE_S₁]
  have hS₁pow_E : ∀ m : ℕ, S₁ ^ (m + 1) * E = S₁ ^ (m + 1) := fun m ↦ by
    rw [pow_succ, mul_assoc, hS₁_E]
  have hpow : ∀ m : ℕ, E * S ^ (m + 1) * E = S₁ ^ (m + 1) := by
    rcases hSE with hSEr | hSEl
    · have hright : ∀ m : ℕ, S ^ (m + 1) * E = S₁ ^ (m + 1) := fun m ↦ by
        induction m with
        | zero => simp only [zero_add, pow_one]; exact hSEr
        | succ m ih =>
            calc S ^ (m + 2) * E
              _ = S * (S ^ (m + 1) * E) := by rw [pow_succ', mul_assoc]
              _ = S * S₁ ^ (m + 1) := by rw [ih]
              _ = S * (E * S₁ ^ (m + 1)) := by rw [hE_S₁pow m]
              _ = (S * E) * S₁ ^ (m + 1) := by rw [mul_assoc]
              _ = S₁ ^ (m + 2) := by rw [hSEr, ← pow_succ']
      intro m
      rw [mul_assoc, hright m, hE_S₁pow m]
    · have hleft : ∀ m : ℕ, E * S ^ (m + 1) = S₁ ^ (m + 1) := fun m ↦ by
        induction m with
        | zero => simp only [zero_add, pow_one]; exact hSEl
        | succ m ih =>
            calc E * S ^ (m + 2)
              _ = (E * S ^ (m + 1)) * S := by rw [pow_succ, ← mul_assoc]
              _ = S₁ ^ (m + 1) * S := by rw [ih]
              _ = (S₁ ^ (m + 1) * E) * S := by rw [hS₁pow_E m]
              _ = S₁ ^ (m + 1) * (E * S) := by rw [mul_assoc]
              _ = S₁ ^ (m + 2) := by rw [hSEl, ← pow_succ]
      intro m
      rw [hleft m, hS₁pow_E m]
  have h3E : E * (3 : R) = 3 * E := three_comm_ring E
  have hpow2 : E * S ^ 2 * E = S₁ ^ 2 := hpow 1
  have hpow3 : E * S ^ 3 * E = S₁ ^ 3 := hpow 2
  have ht1 : E * (B * S ^ 3) * E = B * S₁ ^ 3 := by
    calc E * (B * S ^ 3) * E
      _ = (E * B) * (E * S ^ 3 * E) := by
          nth_rw 1 [← hB_E]
          simp only [mul_assoc]
      _ = B * S₁ ^ 3 := by rw [hE_B, hpow3]
  have ht2 : E * (3 * S * B * S ^ 2) * E = 3 * S₁ * B * S₁ ^ 2 := by
    calc E * (3 * S * B * S ^ 2) * E
      _ = ((E * 3) * S * (E * A * E)) * (S ^ 2 * E) := by simp only [B, mul_assoc]
      _ = ((3 * E) * S * E) * A * (E * S ^ 2 * E) := by
          rw [h3E]
          simp only [mul_assoc]
      _ = 3 * S₁ * B * S₁ ^ 2 := by
          rw [hpow2]
          calc ((3 * E) * S * E) * A * S₁ ^ 2
            _ = 3 * S₁ * (A * S₁ ^ 2) := by simp only [S₁, mul_assoc]
            _ = 3 * (S₁ * E) * (A * (E * S₁ ^ 2)) := by rw [hS₁_E, hE_S₁pow 1]
            _ = 3 * S₁ * B * S₁ ^ 2 := by simp only [B, mul_assoc]
  have ht3 : E * (3 * S ^ 2 * B * S) * E = 3 * S₁ ^ 2 * B * S₁ := by
    calc E * (3 * S ^ 2 * B * S) * E
      _ = ((E * 3) * S ^ 2 * E) * A * (E * S * E) := by
          simp only [B, mul_assoc]
      _ = 3 * (E * S ^ 2 * E) * A * S₁ := by
          rw [h3E]
          simp only [S₁, mul_assoc]
      _ = 3 * S₁ ^ 2 * B * S₁ := by
          rw [hpow2]
          have h1 : S₁ ^ 2 * E = S₁ ^ 2 := hS₁pow_E 1
          have h2 : E * S₁ = S₁ := hE_S₁
          calc 3 * S₁ ^ 2 * A * S₁
            _ = 3 * (S₁ ^ 2 * E) * A * (E * S₁) := by rw [h1, h2]
            _ = 3 * S₁ ^ 2 * B * S₁ := by simp only [B, mul_assoc]
  have ht4 : E * (S ^ 3 * B) * E = S₁ ^ 3 * B := by
    calc E * (S ^ 3 * B) * E
      _ = (E * S ^ 3 * E) * (B * E) := by
          nth_rw 1 [← hE_B]
          simp only [mul_assoc]
      _ = S₁ ^ 3 * B := by rw [hpow3, hB_E]
  rw [kCommutator_three, kCommutator_three]
  calc E * (B * S ^ 3 - 3 * S * B * S ^ 2 + 3 * S ^ 2 * B * S - S ^ 3 * B) * E
    _ = E * (B * S ^ 3) * E - E * (3 * S * B * S ^ 2) * E +
          E * (3 * S ^ 2 * B * S) * E - E * (S ^ 3 * B) * E := by noncomm_ring
    _ = B * S₁ ^ 3 - 3 * S₁ * B * S₁ ^ 2 + 3 * S₁ ^ 2 * B * S₁ - S₁ ^ 3 * B := by
        rw [ht1, ht2, ht3, ht4]

private lemma claim_3_2_triangular_false
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {E₁ E₂ : 𝒜} (hE₁ : IsIdempotentElem E₁) (hE₂ : IsIdempotentElem E₂)
    (hE₁0 : E₁ ≠ 0) (hE₂0 : E₂ ≠ 0)
    (hsum : E₁ + E₂ = 1) (h12 : E₁ * E₂ = 0) (h21 : E₂ * E₁ = 0)
    {S : 𝒜}
    (hdiag : ∀ A : 𝒜, E₁ * kCommutator A S 3 * E₁ = 0 ∧ E₂ * kCommutator A S 3 * E₂ = 0)
    (hnot_nil : ∀ (lam : 𝕜) (N : 𝒜), N ∈ squareZeroSet 𝒜 → S = algebraMap 𝕜 𝒜 lam + N → False)
    (hS21 : E₂ * S * E₁ = 0) (hS12 : E₁ * S * E₂ ≠ 0) :
    False := by
  let S₁₁ := E₁ * S * E₁
  let S₁₂ := E₁ * S * E₂
  let S₂₂ := E₂ * S * E₂
  let T₁₂ := S₁₁ * S₁₂ + S₁₂ * S₂₂
  let U₁₂ := S₁₁ * T₁₂ + S₁₂ * S₂₂ ^ 2
  have hS_decomp : S = S₁₁ + S₁₂ + S₂₂ := by
    calc S = (E₁ + E₂) * S * (E₁ + E₂) := by rw [hsum, one_mul, mul_one]
      _ = S₁₁ + S₁₂ + (E₂ * S * E₁) + S₂₂ := by
          dsimp only [S₁₁, S₁₂, S₂₂]
          noncomm_ring
      _ = S₁₁ + S₁₂ + S₂₂ := by rw [hS21, add_zero]
  have hSE₁ : S * E₁ = S₁₁ := by
    rw [hS_decomp]
    simp only [S₁₁, S₁₂, S₂₂, add_mul, mul_assoc, hE₁.eq, h21, mul_zero, add_zero]
  have hE₂S : E₂ * S = S₂₂ := by
    rw [hS_decomp]
    simp only [S₁₁, S₁₂, S₂₂, mul_add, ← mul_assoc, hE₂.eq, h21, zero_mul, zero_add]
  have hE₁_S₁₁ : E₁ * S₁₁ = S₁₁ := by simp only [S₁₁, ← mul_assoc, hE₁.eq]
  have hS₁₁_E₁ : S₁₁ * E₁ = S₁₁ := by simp only [S₁₁, mul_assoc, hE₁.eq]
  have hE₂_S₂₂ : E₂ * S₂₂ = S₂₂ := by simp only [S₂₂, ← mul_assoc, hE₂.eq]
  have hS₂₂_E₂ : S₂₂ * E₂ = S₂₂ := by simp only [S₂₂, mul_assoc, hE₂.eq]
  have hE₁_S₁₂ : E₁ * S₁₂ = S₁₂ := by simp only [S₁₂, ← mul_assoc, hE₁.eq]
  have hS₁₂_E₂ : S₁₂ * E₂ = S₁₂ := by simp only [S₁₂, mul_assoc, hE₂.eq]
  have hE₁S : E₁ * S = S₁₁ + S₁₂ := by
    rw [← mul_one (E₁ * S), ← hsum, mul_add]
  have hSE₂ : S * E₂ = S₁₂ + S₂₂ := by
    rw [← one_mul (S * E₂), ← hsum, add_mul]; rfl
  have hE₁_S2_E₁ : E₁ * S ^ 2 * E₁ = S₁₁ ^ 2 := by
    calc E₁ * S ^ 2 * E₁ = (E₁ * S) * (S * E₁) := by rw [sq]; simp only [mul_assoc]
      _ = (E₁ * S) * S₁₁ := by rw [hSE₁]
      _ = (E₁ * S) * (E₁ * S₁₁) := by rw [hE₁_S₁₁]
      _ = (E₁ * S * E₁) * S₁₁ := by simp only [mul_assoc]
      _ = S₁₁ ^ 2 := (sq S₁₁).symm
  have hE₂_S2_E₂ : E₂ * S ^ 2 * E₂ = S₂₂ ^ 2 := by
    calc E₂ * S ^ 2 * E₂ = (E₂ * S) * (S * E₂) := by rw [sq]; simp only [mul_assoc]
      _ = S₂₂ * (S * E₂) := by rw [hE₂S]
      _ = S₂₂ * (E₂ * S * E₂) := by
          rw [← hS₂₂_E₂, mul_assoc S₂₂ E₂ (S * E₂), ← mul_assoc E₂ S E₂, hE₂S, hS₂₂_E₂]
      _ = S₂₂ ^ 2 := (sq S₂₂).symm
  have hE₁_S2_E₂ : E₁ * S ^ 2 * E₂ = T₁₂ := by
    have h1 : S₁₁ * S₂₂ = 0 := by
      simp only [S₁₁, S₂₂, mul_assoc, ← mul_assoc E₁ E₂, h12, zero_mul, mul_zero]
    have h2 : S₁₂ * S₁₂ = 0 := by
      simp only [S₁₂, mul_assoc, ← mul_assoc E₂ E₁, h21, zero_mul, mul_zero]
    calc E₁ * S ^ 2 * E₂ = (E₁ * S) * (S * E₂) := by rw [sq]; simp only [mul_assoc]
      _ = (S₁₁ + S₁₂) * (S₁₂ + S₂₂) := by rw [hE₁S, hSE₂]
      _ = S₁₁ * S₁₂ + S₁₁ * S₂₂ + (S₁₂ * S₁₂ + S₁₂ * S₂₂) := by
          rw [add_mul, mul_add, mul_add]
      _ = T₁₂ := by rw [h1, h2, add_zero, zero_add]
  have hS2_E₂ : S ^ 2 * E₂ = T₁₂ + S₂₂ ^ 2 := by
    calc S ^ 2 * E₂ = (E₁ + E₂) * (S ^ 2 * E₂) := by rw [hsum, one_mul]
      _ = E₁ * S ^ 2 * E₂ + E₂ * S ^ 2 * E₂ := by rw [add_mul, mul_assoc, mul_assoc]
      _ = T₁₂ + S₂₂ ^ 2 := by rw [hE₁_S2_E₂, hE₂_S2_E₂]
  have hE₁_S3_E₂ : E₁ * S ^ 3 * E₂ = U₁₂ := by
    have h1 : S₁₁ * S₂₂ ^ 2 = 0 := by
      rw [sq, ← mul_assoc S₁₁ S₂₂ S₂₂]
      simp only [S₁₁, S₂₂, mul_assoc, ← mul_assoc E₁ E₂, h12, zero_mul, mul_zero]
    have h2 : S₁₂ * T₁₂ = 0 := by
      have hT : E₁ * T₁₂ = T₁₂ := by simp only [T₁₂, mul_add, ← mul_assoc, hE₁_S₁₁, hE₁_S₁₂]
      rw [← hT, ← mul_assoc S₁₂ E₁ T₁₂, ← hS₁₂_E₂, mul_assoc S₁₂ E₂ E₁, h21, mul_zero, zero_mul]
    calc E₁ * S ^ 3 * E₂ = (E₁ * S) * (S ^ 2 * E₂) := by
          rw [pow_succ']; simp only [mul_assoc]
      _ = (S₁₁ + S₁₂) * (T₁₂ + S₂₂ ^ 2) := by rw [hE₁S, hS2_E₂]
      _ = (S₁₁ * T₁₂ + S₁₁ * S₂₂ ^ 2) + (S₁₂ * T₁₂ + S₁₂ * S₂₂ ^ 2) := by
          rw [add_mul, mul_add S₁₁, mul_add S₁₂]
      _ = S₁₁ * T₁₂ + S₁₂ * S₂₂ ^ 2 := by
          rw [h1, h2, add_zero, zero_add]
      _ = U₁₂ := rfl
  have hcomm1 : ∀ A : 𝒜, kCommutator (E₁ * A * E₁) S₁₁ 3 = 0 := fun A ↦ by
    rw [← corner_kCommutator_three_of_mul_eq hE₁ (Or.inl hSE₁) A]
    exact (hdiag (E₁ * A * E₁)).1
  have hcomm2 : ∀ A : 𝒜, kCommutator (E₂ * A * E₂) S₂₂ 3 = 0 := fun A ↦ by
    rw [← corner_kCommutator_three_of_mul_eq hE₂ (Or.inr hE₂S) A]
    exact (hdiag (E₂ * A * E₂)).2
  obtain ⟨lam₁, N₁, hPN₁, hN₁, hS₁₁_eq⟩ :=
    lemma_2_3_corner h𝒜 hE₁ (by rw [hE₁_S₁₁, hS₁₁_E₁]) hcomm1
  obtain ⟨lam₂, N₂, hQN₂, hN₂, hS₂₂_eq⟩ :=
    lemma_2_3_corner h𝒜 hE₂ (by rw [hE₂_S₂₂, hS₂₂_E₂]) hcomm2
  have hM₁l : E₁ * N₁ = N₁ := by
    nth_rw 1 [← hPN₁]
    rw [← mul_assoc E₁ (E₁ * N₁) E₁, ← mul_assoc E₁ E₁ N₁, hE₁.eq, hPN₁]
  have hM₁r : N₁ * E₁ = N₁ := by
    nth_rw 1 [← hPN₁]
    rw [mul_assoc (E₁ * N₁) E₁ E₁, hE₁.eq, hPN₁]
  have hM₂l : E₂ * N₂ = N₂ := by
    nth_rw 1 [← hQN₂]
    rw [← mul_assoc E₂ (E₂ * N₂) E₂, ← mul_assoc E₂ E₂ N₂, hE₂.eq, hQN₂]
  have hM₂r : N₂ * E₂ = N₂ := by
    nth_rw 1 [← hQN₂]
    rw [mul_assoc (E₂ * N₂) E₂ E₂, hE₂.eq, hQN₂]
  have h3E₁ : E₁ * (3 : 𝒜) = 3 * E₁ := three_comm_ring E₁
  have h3E₂ : E₂ * (3 : 𝒜) = 3 * E₂ := three_comm_ring E₂
  have heq1 : ∀ A : 𝒜,
      U₁₂ * A * E₁ - 3 * T₁₂ * A * S₁₁ + 3 * S₁₂ * A * S₁₁ ^ 2 = 0 := fun A ↦ by
    have h0 := (hdiag (E₂ * A * E₁)).1
    rw [kCommutator_three] at h0
    have ht1 : E₁ * ((E₂ * A * E₁) * S ^ 3) * E₁ = 0 := by
      simp only [← mul_assoc, h12, zero_mul]
    have ht2 : E₁ * (3 * S * (E₂ * A * E₁) * S ^ 2) * E₁ = 3 * S₁₂ * A * S₁₁ ^ 2 := by
      calc E₁ * (3 * S * (E₂ * A * E₁) * S ^ 2) * E₁
        _ = ((E₁ * 3) * S * E₂) * A * (E₁ * S ^ 2 * E₁) := by simp only [mul_assoc]
        _ = 3 * (E₁ * S * E₂) * A * S₁₁ ^ 2 := by
            rw [h3E₁, hE₁_S2_E₁, mul_assoc 3 E₁ S, mul_assoc 3 (E₁ * S) E₂]
    have ht3 : E₁ * (3 * S ^ 2 * (E₂ * A * E₁) * S) * E₁ = 3 * T₁₂ * A * S₁₁ := by
      calc E₁ * (3 * S ^ 2 * (E₂ * A * E₁) * S) * E₁
        _ = ((E₁ * 3) * S ^ 2 * E₂) * A * (E₁ * S * E₁) := by simp only [mul_assoc]
        _ = 3 * (E₁ * S ^ 2 * E₂) * A * S₁₁ := by
            rw [h3E₁, mul_assoc 3 E₁ (S ^ 2), mul_assoc 3 (E₁ * S ^ 2) E₂]
        _ = 3 * T₁₂ * A * S₁₁ := by rw [hE₁_S2_E₂]
    have ht4 : E₁ * (S ^ 3 * (E₂ * A * E₁)) * E₁ = U₁₂ * A * E₁ := by
      calc E₁ * (S ^ 3 * (E₂ * A * E₁)) * E₁
        _ = (E₁ * S ^ 3 * E₂) * A * (E₁ * E₁) := by simp only [mul_assoc]
        _ = U₁₂ * A * E₁ := by rw [hE₁_S3_E₂, hE₁.eq]
    have hneg : E₁ * ((E₂ * A * E₁) * S ^ 3 - 3 * S * (E₂ * A * E₁) * S ^ 2 +
        3 * S ^ 2 * (E₂ * A * E₁) * S - S ^ 3 * (E₂ * A * E₁)) * E₁ =
        -(U₁₂ * A * E₁ - 3 * T₁₂ * A * S₁₁ + 3 * S₁₂ * A * S₁₁ ^ 2) := by
      calc E₁ * ((E₂ * A * E₁) * S ^ 3 - 3 * S * (E₂ * A * E₁) * S ^ 2 +
            3 * S ^ 2 * (E₂ * A * E₁) * S - S ^ 3 * (E₂ * A * E₁)) * E₁
        _ = E₁ * ((E₂ * A * E₁) * S ^ 3) * E₁ - E₁ * (3 * S * (E₂ * A * E₁) * S ^ 2) * E₁ +
              E₁ * (3 * S ^ 2 * (E₂ * A * E₁) * S) * E₁ -
              E₁ * (S ^ 3 * (E₂ * A * E₁)) * E₁ := by noncomm_ring
        _ = -(U₁₂ * A * E₁ - 3 * T₁₂ * A * S₁₁ + 3 * S₁₂ * A * S₁₁ ^ 2) := by
            rw [ht1, ht2, ht3, ht4]; abel
    rw [hneg, neg_eq_zero] at h0
    exact h0
  have heq2 : ∀ A : 𝒜,
      E₂ * A * U₁₂ - 3 * S₂₂ * A * T₁₂ + 3 * S₂₂ ^ 2 * A * S₁₂ = 0 := fun A ↦ by
    have h0 := (hdiag (E₂ * A * E₁)).2
    rw [kCommutator_three] at h0
    have ht1 : E₂ * ((E₂ * A * E₁) * S ^ 3) * E₂ = E₂ * A * U₁₂ := by
      calc E₂ * ((E₂ * A * E₁) * S ^ 3) * E₂
        _ = (E₂ * E₂) * A * (E₁ * S ^ 3 * E₂) := by simp only [mul_assoc]
        _ = E₂ * A * U₁₂ := by rw [hE₂.eq, hE₁_S3_E₂]
    have ht2 : E₂ * (3 * S * (E₂ * A * E₁) * S ^ 2) * E₂ = 3 * S₂₂ * A * T₁₂ := by
      calc E₂ * (3 * S * (E₂ * A * E₁) * S ^ 2) * E₂
        _ = ((E₂ * 3) * S * E₂) * A * (E₁ * S ^ 2 * E₂) := by simp only [mul_assoc]
        _ = 3 * (E₂ * S * E₂) * A * T₁₂ := by
            rw [h3E₂, hE₁_S2_E₂, mul_assoc 3 E₂ S, mul_assoc 3 (E₂ * S) E₂]
    have ht3 : E₂ * (3 * S ^ 2 * (E₂ * A * E₁) * S) * E₂ = 3 * S₂₂ ^ 2 * A * S₁₂ := by
      calc E₂ * (3 * S ^ 2 * (E₂ * A * E₁) * S) * E₂
        _ = ((E₂ * 3) * S ^ 2 * E₂) * A * (E₁ * S * E₂) := by simp only [mul_assoc]
        _ = 3 * (E₂ * S ^ 2 * E₂) * A * S₁₂ := by
            rw [h3E₂, mul_assoc 3 E₂ (S ^ 2), mul_assoc 3 (E₂ * S ^ 2) E₂]
        _ = 3 * S₂₂ ^ 2 * A * S₁₂ := by rw [hE₂_S2_E₂]
    have ht4 : E₂ * (S ^ 3 * (E₂ * A * E₁)) * E₂ = 0 := by
      simp only [mul_assoc, h12, mul_zero]
    have hpos : E₂ * ((E₂ * A * E₁) * S ^ 3 - 3 * S * (E₂ * A * E₁) * S ^ 2 +
        3 * S ^ 2 * (E₂ * A * E₁) * S - S ^ 3 * (E₂ * A * E₁)) * E₂ =
        E₂ * A * U₁₂ - 3 * S₂₂ * A * T₁₂ + 3 * S₂₂ ^ 2 * A * S₁₂ := by
      calc E₂ * ((E₂ * A * E₁) * S ^ 3 - 3 * S * (E₂ * A * E₁) * S ^ 2 +
            3 * S ^ 2 * (E₂ * A * E₁) * S - S ^ 3 * (E₂ * A * E₁)) * E₂
        _ = E₂ * ((E₂ * A * E₁) * S ^ 3) * E₂ - E₂ * (3 * S * (E₂ * A * E₁) * S ^ 2) * E₂ +
              E₂ * (3 * S ^ 2 * (E₂ * A * E₁) * S) * E₂ -
              E₂ * (S ^ 3 * (E₂ * A * E₁)) * E₂ := by noncomm_ring
        _ = E₂ * A * U₁₂ - 3 * S₂₂ * A * T₁₂ + 3 * S₂₂ ^ 2 * A * S₁₂ := by
            rw [ht1, ht2, ht3, ht4, sub_zero]
    rw [hpos] at h0
    exact h0
  obtain ⟨hlam, hNX⟩ := peirce_triangular_eq h𝒜 hE₁ hE₂ hE₁0 hE₂0
    hE₁_S₁₂ hS₁₂_E₂ hS12 hM₁l hM₁r (mem_squareZeroSet_iff.mp hN₁)
    hM₂l hM₂r (mem_squareZeroSet_iff.mp hN₂) lam₁ lam₂
    (fun A ↦ by simpa only [U₁₂, T₁₂, ← hS₁₁_eq, ← hS₂₂_eq, ← mul_assoc] using heq1 A)
    (fun A ↦ by simpa only [U₁₂, T₁₂, ← hS₁₁_eq, ← hS₂₂_eq, ← mul_assoc] using heq2 A)
  refine hnot_nil lam₁ (N₁ + S₁₂ + N₂) ?_ ?_
  · rw [mem_squareZeroSet_iff]
    have hN12 : N₁ * N₂ = 0 := by
      rw [← hM₁r, ← hM₂l]; simp only [mul_assoc, ← mul_assoc E₁ E₂, h12, zero_mul, mul_zero]
    have hN21 : N₂ * N₁ = 0 := by
      rw [← hM₂r, ← hM₁l]; simp only [mul_assoc, ← mul_assoc E₂ E₁, h21, zero_mul, mul_zero]
    have hX1 : S₁₂ * N₁ = 0 := by
      rw [← hS₁₂_E₂, ← hM₁l]; simp only [mul_assoc, ← mul_assoc E₂ E₁, h21, zero_mul, mul_zero]
    have h2X : N₂ * S₁₂ = 0 := by
      rw [← hM₂r, ← hE₁_S₁₂]; simp only [mul_assoc, ← mul_assoc E₂ E₁, h21, zero_mul, mul_zero]
    have hX2 : S₁₂ ^ 2 = 0 := by
      rw [sq, ← hS₁₂_E₂, ← hE₁_S₁₂]
      simp only [mul_assoc, ← mul_assoc E₂ E₁, h21, zero_mul, mul_zero]
    have hsq : (N₁ + S₁₂ + N₂) ^ 2 =
        N₁ ^ 2 + (N₁ * S₁₂ + S₁₂ * N₂) + N₁ * N₂ + S₁₂ * N₁ + S₁₂ ^ 2 + N₂ * N₁ +
          N₂ * S₁₂ + N₂ ^ 2 := by
      noncomm_ring
    rw [hsq, mem_squareZeroSet_iff.mp hN₁, mem_squareZeroSet_iff.mp hN₂, hNX, hN12, hN21,
      hX1, h2X, hX2]
    abel
  · calc S = S₁₁ + S₁₂ + S₂₂ := hS_decomp
      _ = (lam₁ • E₁ + N₁) + S₁₂ + (lam₁ • E₂ + N₂) := by
          rw [hS₁₁_eq, hS₂₂_eq, hlam]
      _ = algebraMap 𝕜 𝒜 lam₁ + (N₁ + S₁₂ + N₂) := by
          rw [Algebra.algebraMap_eq_smul_one, ← hsum, smul_add]
          abel

private lemma claim_3_2_generic_false
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    (hS₁₂ : P * Φ P * (1 - P) ≠ 0) (hS₂₁ : (1 - P) * Φ P * P ≠ 0) :
    False := by
  let S := Φ P
  let S₁₁ := P * S * P
  let S₁₂ := P * S * (1 - P)
  let S₂₁ := (1 - P) * S * P
  let S₂₂ := (1 - P) * S * (1 - P)
  let T₁₁ := S₁₁ ^ 2 + S₁₂ * S₂₁
  let T₁₂ := S₁₁ * S₁₂ + S₁₂ * S₂₂
  let T₂₁ := S₂₁ * S₁₁ + S₂₂ * S₂₁
  let T₂₂ := S₂₂ ^ 2 + S₂₁ * S₁₂
  let U₂₁ := S₂₁ * T₁₁ + S₂₂ * T₂₁
  have hP2 : P * P = P := hP.eq
  have hQ2 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.eq
  have hPQ : P * (1 - P) = 0 := hP.mul_one_sub_self
  have hQP : (1 - P) * P = 0 := hP.one_sub_mul_self
  have hS_decomp : S = S₁₁ + S₁₂ + S₂₁ + S₂₂ := peirce_sum_four P S
  have hS2_decomp : S ^ 2 = T₁₁ + T₁₂ + T₂₁ + (S₂₂ ^ 2 + S₂₁ * S₁₂) :=
    peirce_sq_blocks hP S
  have hS3_decomp : S ^ 3 = (S₁₁ * T₁₁ + S₁₂ * T₂₁) + (S₁₁ * T₁₂ + S₁₂ * T₂₂) +
      U₂₁ + (S₂₁ * T₁₂ + S₂₂ * T₂₂) := peirce_cube_blocks hP S
  have hP_S11 : P * S₁₁ = S₁₁ := by simp [S₁₁, ← mul_assoc, hP2]
  have hS11_P : S₁₁ * P = S₁₁ := by simp [S₁₁, mul_assoc, hP2]
  have hQ_S11 : (1 - P) * S₁₁ = 0 := by simp [S₁₁, ← mul_assoc, hQP]
  have hS11_Q : S₁₁ * (1 - P) = 0 := by simp [S₁₁, mul_assoc, hPQ]
  have hP_S12 : P * S₁₂ = S₁₂ := by simp [S₁₂, ← mul_assoc, hP2]
  have hS12_Q : S₁₂ * (1 - P) = S₁₂ := by simp [S₁₂, mul_assoc, hQ2]
  have hQ_S12 : (1 - P) * S₁₂ = 0 := by simp [S₁₂, ← mul_assoc, hQP]
  have hS12_P : S₁₂ * P = 0 := by simp [S₁₂, mul_assoc, hQP]
  have hQ_S21 : (1 - P) * S₂₁ = S₂₁ := by simp [S₂₁, ← mul_assoc, hQ2]
  have hS21_P : S₂₁ * P = S₂₁ := by simp [S₂₁, mul_assoc, hP2]
  have hP_S21 : P * S₂₁ = 0 := by simp [S₂₁, ← mul_assoc, hPQ]
  have hS21_Q : S₂₁ * (1 - P) = 0 := by simp [S₂₁, mul_assoc, hPQ]
  have hQ_S22 : (1 - P) * S₂₂ = S₂₂ := by simp [S₂₂, ← mul_assoc, hQ2]
  have hS22_Q : S₂₂ * (1 - P) = S₂₂ := by simp [S₂₂, mul_assoc, hQ2]
  have hP_S22 : P * S₂₂ = 0 := by simp [S₂₂, ← mul_assoc, hPQ]
  have hS22_P : S₂₂ * P = 0 := by simp [S₂₂, mul_assoc, hQP]
  have hP_T11 : P * T₁₁ = T₁₁ := by simp [T₁₁, sq, mul_add, ← mul_assoc, hP_S11, hP_S12]
  have hT11_P : T₁₁ * P = T₁₁ := by simp [T₁₁, sq, add_mul, mul_assoc, hS11_P, hS21_P]
  have hT11_Q : T₁₁ * (1 - P) = 0 := by simp [T₁₁, sq, add_mul, mul_assoc, hS11_Q, hS21_Q]
  have hQ_T11 : (1 - P) * T₁₁ = 0 := by simp [T₁₁, sq, mul_add, ← mul_assoc, hQ_S11, hQ_S12]
  have hP_T12 : P * T₁₂ = T₁₂ := by simp [T₁₂, mul_add, ← mul_assoc, hP_S11, hP_S12]
  have hT12_Q : T₁₂ * (1 - P) = T₁₂ := by simp [T₁₂, add_mul, mul_assoc, hS12_Q, hS22_Q]
  have hQ_T12 : (1 - P) * T₁₂ = 0 := by simp [T₁₂, mul_add, ← mul_assoc, hQ_S11, hQ_S12]
  have hT12_P : T₁₂ * P = 0 := by simp [T₁₂, add_mul, mul_assoc, hS12_P, hS22_P]
  have hQ_T21 : (1 - P) * T₂₁ = T₂₁ := by simp [T₂₁, mul_add, ← mul_assoc, hQ_S21, hQ_S22]
  have hT21_P : T₂₁ * P = T₂₁ := by simp [T₂₁, add_mul, mul_assoc, hS11_P, hS21_P]
  have hP_T21 : P * T₂₁ = 0 := by simp [T₂₁, mul_add, ← mul_assoc, hP_S21, hP_S22]
  have hT21_Q : T₂₁ * (1 - P) = 0 := by simp [T₂₁, add_mul, mul_assoc, hS11_Q, hS21_Q]
  have hQ_T22_full : (1 - P) * (S₂₂ ^ 2 + S₂₁ * S₁₂) = S₂₂ ^ 2 + S₂₁ * S₁₂ := by
    simp [sq, mul_add, ← mul_assoc, hQ_S22, hQ_S21]
  have hT22_full_Q : (S₂₂ ^ 2 + S₂₁ * S₁₂) * (1 - P) = S₂₂ ^ 2 + S₂₁ * S₁₂ := by
    simp [sq, add_mul, mul_assoc, hS22_Q, hS12_Q]
  have hP_T22_full : P * (S₂₂ ^ 2 + S₂₁ * S₁₂) = 0 := by
    simp [sq, mul_add, ← mul_assoc, hP_S22, hP_S21]
  have hT22_full_P : (S₂₂ ^ 2 + S₂₁ * S₁₂) * P = 0 := by
    simp [sq, add_mul, mul_assoc, hS22_P, hS12_P]
  have hQ_U21 : (1 - P) * U₂₁ = U₂₁ := by simp [U₂₁, mul_add, ← mul_assoc, hQ_S21, hQ_S22]
  have hU21_P : U₂₁ * P = U₂₁ := by simp [U₂₁, add_mul, mul_assoc, hT11_P, hT21_P]
  have hQ_U11 : (1 - P) * (S₁₁ * T₁₁ + S₁₂ * T₂₁) = 0 := by
    simp [mul_add, ← mul_assoc, hQ_S11, hQ_S12]
  have hQ_U12 : (1 - P) * (S₁₁ * T₁₂ + S₁₂ * T₂₂) = 0 := by
    simp [mul_add, ← mul_assoc, hQ_S11, hQ_S12]
  have hT22_P : T₂₂ * P = 0 := hT22_full_P
  have hU22_P : (S₂₁ * T₁₂ + S₂₂ * T₂₂) * P = 0 := by
    simp [add_mul, mul_assoc, hT12_P, hT22_P]
  have hPS2_P : P * S ^ 2 * P = T₁₁ := by
    rw [hS2_decomp]
    simp only [mul_add, add_mul, hP_T11, hP_T12, hP_T21, hP_T22_full, hT11_P, hT12_P, add_zero]
  have hPS2_Q : P * S ^ 2 * (1 - P) = T₁₂ := by
    rw [hS2_decomp]
    simp only [mul_add, add_mul, hP_T11, hP_T12, hP_T21, hP_T22_full, hT11_Q, hT12_Q,
      zero_add, add_zero]
  have hQS2_P : (1 - P) * S ^ 2 * P = T₂₁ := by
    rw [hS2_decomp]
    simp only [mul_add, add_mul, hQ_T11, hQ_T12, hQ_T21, hQ_T22_full, hT21_P, hT22_full_P,
      zero_add, add_zero]
  have hQS2_Q : (1 - P) * S ^ 2 * (1 - P) = T₂₂ := by
    rw [hS2_decomp]
    simp only [mul_add, add_mul, hQ_T11, hQ_T12, hQ_T21, hQ_T22_full, hT21_Q, hT22_full_Q,
      zero_add]
    rfl
  have hQS3_P : (1 - P) * S ^ 3 * P = U₂₁ := by
    have h1 : (1 - P) * (S₂₁ * T₁₂ + S₂₂ * T₂₂) = S₂₁ * T₁₂ + S₂₂ * T₂₂ := by
      simp only [mul_add, ← mul_assoc, hQ_S21, hQ_S22]
    rw [hS3_decomp]
    simp only [mul_add, add_mul, hQ_U11, hQ_U12, hQ_U21, hU21_P, zero_add]
    have h2 : (1 - P) * (S₂₁ * T₁₂) * P + (1 - P) * (S₂₂ * T₂₂) * P = 0 := by
      rw [← add_mul, ← mul_add, h1, hU22_P]
    rw [h2, add_zero]
  have : Nontrivial X := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (show (P : X →L[𝕜] X) ≠ 0 from fun h ↦ hP0 (Subtype.ext h))
    exact ⟨⟨(P : X →L[𝕜] X) x, 0, hx⟩⟩
  have cancel_three : ∀ x : 𝒜, (3 : 𝒜) * x = 0 → x = 0 := fun x hx ↦ by
    have hx' : (3 : 𝕜) • x = 0 := by
      rwa [← map_ofNat (algebraMap 𝕜 𝒜) 3, ← Algebra.smul_def] at hx
    have h3_k : (3 : 𝕜) ≠ 0 := by norm_num
    have h := congrArg (fun y : 𝒜 ↦ (3 : 𝕜)⁻¹ • y) hx'
    rwa [inv_smul_smul₀ h3_k, smul_zero] at h
  have hcomP3 : P * (3 : 𝒜) = 3 * P := three_comm_ring P
  have hcomQ3 : (1 - P) * (3 : 𝒜) = 3 * (1 - P) := three_comm_ring (1 - P)
  have sandwich4 : ∀ L R a b c d : 𝒜,
      L * (a - b + c - d) * R = L * a * R - L * b * R + L * c * R - L * d * R :=
    fun L R a b c d ↦ by noncomm_ring
  have eq22 : ∀ A : 𝒜, T₂₁ * A * S₁₂ = S₂₁ * A * T₁₂ := fun A ↦ by
    have h0 : (1 - P) * kCommutator (P * A * P) S 3 * (1 - P) = 0 :=
      (claim_3_1 hsurj hΦ hP (P * A * P)).2.2
    rw [kCommutator_three] at h0
    have hA_l : (1 - P) * (P * A * P) = 0 := by simp only [← mul_assoc, hQP, zero_mul]
    have hA_r : (P * A * P) * (1 - P) = 0 := by simp only [mul_assoc, hPQ, mul_zero]
    have ht1 : (1 - P) * (P * A * P * S ^ 3) * (1 - P) = 0 := by
      rw [← mul_assoc (1 - P) (P * A * P), hA_l, zero_mul, zero_mul]
    have ht2 : (1 - P) * (3 * S * (P * A * P) * S ^ 2) * (1 - P) = 3 * (S₂₁ * A * T₁₂) := by
      calc (1 - P) * (3 * S * (P * A * P) * S ^ 2) * (1 - P)
        _ = ((1 - P) * 3) * S * P * A * (P * S ^ 2 * (1 - P)) := by simp only [mul_assoc]
        _ = 3 * (((1 - P) * S * P) * A * T₁₂) := by
            rw [hcomQ3, hPS2_Q]
            simp only [mul_assoc]
        _ = 3 * (S₂₁ * A * T₁₂) := rfl
    have ht3 : (1 - P) * (3 * S ^ 2 * (P * A * P) * S) * (1 - P) = 3 * (T₂₁ * A * S₁₂) := by
      calc (1 - P) * (3 * S ^ 2 * (P * A * P) * S) * (1 - P)
        _ = ((1 - P) * 3) * S ^ 2 * P * A * (P * S * (1 - P)) := by simp only [mul_assoc]
        _ = 3 * (((1 - P) * S ^ 2 * P) * A * S₁₂) := by
            rw [hcomQ3]
            simp only [S₁₂, mul_assoc]
        _ = 3 * (T₂₁ * A * S₁₂) := by rw [hQS2_P]
    have ht4 : (1 - P) * (S ^ 3 * (P * A * P)) * (1 - P) = 0 := by
      rw [mul_assoc (1 - P), mul_assoc (S ^ 3), hA_r, mul_zero, mul_zero]
    have h1 : (1 - P) * (P * A * P * S ^ 3 - 3 * S * (P * A * P) * S ^ 2 +
        3 * S ^ 2 * (P * A * P) * S - S ^ 3 * (P * A * P)) * (1 - P) =
        (3 : 𝒜) * (T₂₁ * A * S₁₂ - S₂₁ * A * T₁₂) := by
      rw [sandwich4, ht1, ht2, ht3, ht4, zero_sub, sub_zero, mul_sub]
      abel
    rw [h1] at h0
    exact sub_eq_zero.mp (cancel_three _ h0)
  have eq25 : ∀ A : 𝒜, P * A * U₂₁ - 3 * S₁₁ * A * T₂₁ + 3 * T₁₁ * A * S₂₁ = 0 := fun A ↦ by
    have h0 : P * kCommutator (P * A * (1 - P)) S 3 * P = 0 :=
      (claim_3_1 hsurj hΦ hP (P * A * (1 - P))).2.1
    rw [kCommutator_three] at h0
    have ht1 : P * (P * A * (1 - P) * S ^ 3) * P = P * A * U₂₁ := by
      calc P * (P * A * (1 - P) * S ^ 3) * P
        _ = (P * P) * A * ((1 - P) * S ^ 3 * P) := by simp only [mul_assoc]
        _ = P * A * U₂₁ := by rw [hP2, hQS3_P]
    have ht2 : P * (3 * S * (P * A * (1 - P)) * S ^ 2) * P = 3 * S₁₁ * A * T₂₁ := by
      calc P * (3 * S * (P * A * (1 - P)) * S ^ 2) * P
        _ = (P * 3) * S * P * A * ((1 - P) * S ^ 2 * P) := by simp only [mul_assoc]
        _ = 3 * S₁₁ * A * T₂₁ := by rw [hcomP3, hQS2_P]; simp only [S₁₁, mul_assoc]
    have ht3 : P * (3 * S ^ 2 * (P * A * (1 - P)) * S) * P = 3 * T₁₁ * A * S₂₁ := by
      calc P * (3 * S ^ 2 * (P * A * (1 - P)) * S) * P
        _ = (P * 3) * S ^ 2 * P * A * ((1 - P) * S * P) := by simp only [mul_assoc]
        _ = 3 * (P * S ^ 2 * P) * A * S₂₁ := by rw [hcomP3]; simp only [S₂₁, mul_assoc]
        _ = 3 * T₁₁ * A * S₂₁ := by rw [hPS2_P]
    have ht4 : P * (S ^ 3 * (P * A * (1 - P))) * P = 0 := by
      have hA_r : (P * A * (1 - P)) * P = 0 := by simp only [mul_assoc, hQP, mul_zero]
      rw [mul_assoc P, mul_assoc (S ^ 3), hA_r, mul_zero, mul_zero]
    rw [sandwich4, ht1, ht2, ht3, ht4, sub_zero] at h0
    exact h0
  have eq26 : ∀ A : 𝒜, U₂₁ * A * (1 - P) - 3 * T₂₁ * A * S₂₂ + 3 * S₂₁ * A * T₂₂ = 0 := fun A ↦ by
    have h0 : (1 - P) * kCommutator (P * A * (1 - P)) S 3 * (1 - P) = 0 :=
      (claim_3_1 hsurj hΦ hP (P * A * (1 - P))).2.2
    rw [kCommutator_three] at h0
    have ht1 : (1 - P) * (P * A * (1 - P) * S ^ 3) * (1 - P) = 0 := by
      have hA_l : (1 - P) * (P * A * (1 - P)) = 0 := by simp only [← mul_assoc, hQP, zero_mul]
      rw [← mul_assoc (1 - P) (P * A * (1 - P)), hA_l, zero_mul, zero_mul]
    have ht2 : (1 - P) * (3 * S * (P * A * (1 - P)) * S ^ 2) * (1 - P) = 3 * S₂₁ * A * T₂₂ := by
      calc (1 - P) * (3 * S * (P * A * (1 - P)) * S ^ 2) * (1 - P)
        _ = ((1 - P) * 3) * S * P * A * ((1 - P) * S ^ 2 * (1 - P)) := by simp only [mul_assoc]
        _ = 3 * S₂₁ * A * T₂₂ := by rw [hcomQ3, hQS2_Q]; simp only [S₂₁, mul_assoc]
    have ht3 : (1 - P) * (3 * S ^ 2 * (P * A * (1 - P)) * S) * (1 - P) = 3 * T₂₁ * A * S₂₂ := by
      calc (1 - P) * (3 * S ^ 2 * (P * A * (1 - P)) * S) * (1 - P)
        _ = ((1 - P) * 3) * S ^ 2 * P * A * ((1 - P) * S * (1 - P)) := by simp only [mul_assoc]
        _ = 3 * ((1 - P) * S ^ 2 * P) * A * S₂₂ := by rw [hcomQ3]; simp only [S₂₂, mul_assoc]
        _ = 3 * T₂₁ * A * S₂₂ := by rw [hQS2_P]
    have ht4 : (1 - P) * (S ^ 3 * (P * A * (1 - P))) * (1 - P) = U₂₁ * A * (1 - P) := by
      calc (1 - P) * (S ^ 3 * (P * A * (1 - P))) * (1 - P)
        _ = ((1 - P) * S ^ 3 * P) * A * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
        _ = U₂₁ * A * (1 - P) := by rw [hQS3_P, hQ2]
    have h1 : (1 - P) * (P * A * (1 - P) * S ^ 3 - 3 * S * (P * A * (1 - P)) * S ^ 2 +
        3 * S ^ 2 * (P * A * (1 - P)) * S - S ^ 3 * (P * A * (1 - P))) * (1 - P) =
        -(U₂₁ * A * (1 - P) - 3 * T₂₁ * A * S₂₂ + 3 * S₂₁ * A * T₂₂) := by
      rw [sandwich4, ht1, ht2, ht3, ht4]
      abel
    rw [h1, neg_eq_zero] at h0
    exact h0
  have hS12_li : LinearIndependent 𝕜 (fun _ : Fin 1 ↦ S₁₂) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    by_contra hc0
    have hc0' : c 0 ≠ 0 := hc0
    have hz := congrArg (fun x : 𝒜 ↦ (c 0)⁻¹ • x) hc
    rw [smul_smul, inv_mul_cancel₀ hc0', one_smul, smul_zero] at hz
    exact hS₁₂ hz
  have hT21_span := lemma_2_1_left h𝒜 (fun _ : Fin 1 ↦ T₂₁) (fun _ : Fin 1 ↦ S₁₂)
    (fun _ : Fin 1 ↦ S₂₁) (fun _ : Fin 1 ↦ T₁₂) hS12_li
    (fun A ↦ by simpa using eq22 A) 0
  rw [Set.range_const, Submodule.mem_span_singleton] at hT21_span
  obtain ⟨lam₁, hT21_eq⟩ := hT21_span
  replace hT21_eq : T₂₁ = lam₁ • S₂₁ := hT21_eq.symm
  have hT12_eq : T₁₂ = lam₁ • S₁₂ := by
    have h0 : ∀ A : 𝒜, S₂₁ * A * (lam₁ • S₁₂ - T₁₂) = 0 := fun A ↦ by
      have h := eq22 A
      rw [hT21_eq, smul_mul_assoc, smul_mul_assoc] at h
      rw [mul_sub, mul_smul_comm, sub_eq_zero]
      exact h
    exact (sub_eq_zero.mp (((isPrimeRing_iff_forall_mul_mul_eq_zero.mp h𝒜.isPrimeRing).2
      S₂₁ (lam₁ • S₁₂ - T₁₂) h0).resolve_left hS₂₁)).symm
  have hS21_li : LinearIndependent 𝕜 (fun _ : Fin 1 ↦ S₂₁) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    by_contra hc0
    have hc0' : c 0 ≠ 0 := hc0
    have hz := congrArg (fun x : 𝒜 ↦ (c 0)⁻¹ • x) hc
    rw [smul_smul, inv_mul_cancel₀ hc0', one_smul, smul_zero] at hz
    exact hS₂₁ hz
  have h3_eq : ∀ x : 𝒜, (3 : 𝒜) * x = (3 : 𝕜) • x := fun x ↦ by
    rw [← map_ofNat (algebraMap 𝕜 𝒜) 3, ← Algebra.smul_def]
  have h3T11_span := lemma_2_1_left h𝒜 (fun _ : Fin 1 ↦ (3 * lam₁) • S₁₁ - 3 * T₁₁)
    (fun _ : Fin 1 ↦ S₂₁) (fun _ : Fin 1 ↦ P) (fun _ : Fin 1 ↦ U₂₁) hS21_li
    (fun A ↦ by
      have h := eq25 A
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hterm1 : 3 * S₁₁ * A * T₂₁ = (3 * lam₁) • (S₁₁ * A * S₂₁) := by
        rw [hT21_eq, mul_smul_comm, mul_assoc (3 * S₁₁) A S₂₁, mul_assoc 3 S₁₁ (A * S₂₁),
          h3_eq (S₁₁ * (A * S₂₁)), smul_smul, mul_comm lam₁ 3, mul_assoc S₁₁ A S₂₁]
      rw [hterm1] at h
      have hPU : ((3 * lam₁) • S₁₁ - 3 * T₁₁) * A * S₂₁ = P * A * U₂₁ := by
        rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
        apply sub_eq_zero.mp
        calc (3 * lam₁) • (S₁₁ * A * S₂₁) - 3 * T₁₁ * A * S₂₁ - P * A * U₂₁
          _ = -(P * A * U₂₁ - (3 * lam₁) • (S₁₁ * A * S₂₁) + 3 * T₁₁ * A * S₂₁) := by abel
          _ = 0 := by rw [h, neg_zero]
      exact hPU)
    0
  rw [Set.range_const, Submodule.mem_span_singleton] at h3T11_span
  obtain ⟨lam₂, h29⟩ := h3T11_span
  replace h29 : (3 * lam₁) • S₁₁ - 3 * T₁₁ = lam₂ • P := h29.symm
  have hU21_eq : U₂₁ = lam₂ • S₂₁ := by
    have h0 : ∀ A : 𝒜, P * A * (U₂₁ - lam₂ • S₂₁) = 0 := fun A ↦ by
      have h := eq25 A
      have hterm1 : 3 * S₁₁ * A * T₂₁ = (3 * lam₁) • (S₁₁ * A * S₂₁) := by
        rw [hT21_eq, mul_smul_comm, mul_assoc (3 * S₁₁) A S₂₁, mul_assoc 3 S₁₁ (A * S₂₁),
          h3_eq (S₁₁ * (A * S₂₁)), smul_smul, mul_comm lam₁ 3, mul_assoc S₁₁ A S₂₁]
      rw [hterm1] at h
      have hPU : P * A * U₂₁ = ((3 * lam₁) • S₁₁ - 3 * T₁₁) * A * S₂₁ := by
        rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
        apply sub_eq_zero.mp
        calc P * A * U₂₁ - ((3 * lam₁) • (S₁₁ * A * S₂₁) - 3 * T₁₁ * A * S₂₁)
          _ = P * A * U₂₁ - (3 * lam₁) • (S₁₁ * A * S₂₁) + 3 * T₁₁ * A * S₂₁ := by abel
          _ = 0 := h
      rw [mul_sub, mul_smul_comm, hPU, h29, smul_mul_assoc, smul_mul_assoc, sub_self]
    exact sub_eq_zero.mp (((isPrimeRing_iff_forall_mul_mul_eq_zero.mp h𝒜.isPrimeRing).2
      P (U₂₁ - lam₂ • S₂₁) h0).resolve_left hP0)
  have h212 : (3 * lam₁) • S₂₂ - 3 * T₂₂ = lam₂ • (1 - P) := by
    have h0 : ∀ A : 𝒜, S₂₁ * A * (lam₂ • (1 - P) - ((3 * lam₁) • S₂₂ - 3 * T₂₂)) = 0 := by
      intro A
      have h := eq26 A
      have hterm1 : U₂₁ * A * (1 - P) = lam₂ • (S₂₁ * A * (1 - P)) := by
        rw [hU21_eq, smul_mul_assoc, smul_mul_assoc]
      have hterm2 : 3 * T₂₁ * A * S₂₂ = (3 * lam₁) • (S₂₁ * A * S₂₂) := by
        rw [hT21_eq, mul_assoc 3 (lam₁ • S₂₁) A, smul_mul_assoc, mul_smul_comm lam₁ (3 : 𝒜),
          smul_mul_assoc, mul_assoc 3 (S₂₁ * A) S₂₂, h3_eq ((S₂₁ * A) * S₂₂), smul_smul,
          mul_comm lam₁ 3]
      have hterm3 : 3 * S₂₁ * A * T₂₂ = (3 : 𝕜) • (S₂₁ * A * T₂₂) := by
        rw [mul_assoc 3 S₂₁ A, mul_assoc 3 (S₂₁ * A) T₂₂, h3_eq ((S₂₁ * A) * T₂₂)]
      have hterm3' : S₂₁ * A * (3 * T₂₂) = (3 : 𝕜) • (S₂₁ * A * T₂₂) := by
        rw [mul_assoc S₂₁ A (3 * T₂₂), ← mul_assoc A 3 T₂₂, three_comm_ring A,
          mul_assoc 3 A T₂₂, ← mul_assoc S₂₁ 3 (A * T₂₂), three_comm_ring S₂₁,
          mul_assoc 3 S₂₁ (A * T₂₂), h3_eq (S₂₁ * (A * T₂₂)), mul_assoc S₂₁ A T₂₂]
      rw [hterm1, hterm2, hterm3] at h
      rw [mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, hterm3']
      calc lam₂ • (S₂₁ * A * (1 - P)) -
            ((3 * lam₁) • (S₂₁ * A * S₂₂) - (3 : 𝕜) • (S₂₁ * A * T₂₂))
        _ = lam₂ • (S₂₁ * A * (1 - P)) - (3 * lam₁) • (S₂₁ * A * S₂₂) +
              (3 : 𝕜) • (S₂₁ * A * T₂₂) := by abel
        _ = 0 := h
    exact (sub_eq_zero.mp (((isPrimeRing_iff_forall_mul_mul_eq_zero.mp h𝒜.isPrimeRing).2
      S₂₁ _ h0).resolve_left hS₂₁)).symm
  have h3T11_eq : (3 : 𝕜) • T₁₁ = (3 * lam₁) • S₁₁ - lam₂ • P := by
    rw [← h3_eq T₁₁, ← h29]
    abel
  have h3T22_eq : (3 : 𝕜) • T₂₂ = (3 * lam₁) • S₂₂ - lam₂ • (1 - P) := by
    rw [← h3_eq T₂₂, ← h212]
    abel
  have h3U21_lhs : (3 : 𝕜) • U₂₁ = (3 * lam₂) • S₂₁ := by
    rw [hU21_eq, smul_smul]
  have h3U21_rhs : (3 : 𝕜) • U₂₁ = (3 * lam₁ ^ 2 - lam₂) • S₂₁ := by
    calc (3 : 𝕜) • U₂₁
      _ = S₂₁ * ((3 : 𝕜) • T₁₁) + (3 : 𝕜) • (S₂₂ * T₂₁) := by
          dsimp only [U₂₁]
          rw [smul_add, mul_smul_comm]
      _ = S₂₁ * ((3 * lam₁) • S₁₁ - lam₂ • P) + (3 * lam₁) • (S₂₂ * S₂₁) := by
          rw [h3T11_eq, hT21_eq, mul_smul_comm, smul_smul]
      _ = (3 * lam₁) • (S₂₁ * S₁₁ + S₂₂ * S₂₁) - lam₂ • S₂₁ := by
          rw [mul_sub, mul_smul_comm, mul_smul_comm, hS21_P, smul_add]
          abel
      _ = (3 * lam₁) • (lam₁ • S₂₁) - lam₂ • S₂₁ := by
          change (3 * lam₁) • T₂₁ - lam₂ • S₂₁ = _
          rw [hT21_eq]
      _ = (3 * lam₁ ^ 2 - lam₂) • S₂₁ := by
          rw [smul_smul, sub_smul, sq]; ring_nf
  have hdisc_smul : (3 * lam₁ ^ 2 - 4 * lam₂) • S₂₁ = 0 := by
    calc (3 * lam₁ ^ 2 - 4 * lam₂) • S₂₁
      _ = (3 * lam₁ ^ 2 - lam₂) • S₂₁ - (3 * lam₂) • S₂₁ := by module
      _ = (3 : 𝕜) • U₂₁ - (3 : 𝕜) • U₂₁ := by rw [← h3U21_rhs, ← h3U21_lhs]
      _ = 0 := sub_self _
  have hdisc : 3 * lam₁ ^ 2 - 4 * lam₂ = 0 := by
    by_contra hne
    have h := congrArg (fun x : 𝒜 ↦ (3 * lam₁ ^ 2 - 4 * lam₂)⁻¹ • x) hdisc_smul
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h
    exact hS₂₁ h
  have h3ne : (3 : 𝕜) ≠ 0 := by norm_num
  have hT11_eq : T₁₁ = lam₁ • S₁₁ - (lam₂ / 3) • P := by
    have h := congrArg (fun x : 𝒜 ↦ (3 : 𝕜)⁻¹ • x) h3T11_eq
    simp only [smul_smul, inv_mul_cancel₀ h3ne, one_smul, smul_sub] at h
    rwa [show (3 : 𝕜)⁻¹ * (3 * lam₁) = lam₁ by field_simp,
      show (3 : 𝕜)⁻¹ * lam₂ = lam₂ / 3 by ring] at h
  have hT22_eq : T₂₂ = lam₁ • S₂₂ - (lam₂ / 3) • (1 - P) := by
    have h := congrArg (fun x : 𝒜 ↦ (3 : 𝕜)⁻¹ • x) h3T22_eq
    have h1 : (3 : 𝕜)⁻¹ * (3 : 𝕜) = 1 := inv_mul_cancel₀ h3ne
    have h2 : (3 : 𝕜)⁻¹ * (3 * lam₁) = lam₁ := by field_simp
    have h3 : (3 : 𝕜)⁻¹ * lam₂ = lam₂ / 3 := by ring
    rwa [smul_sub, smul_smul, smul_smul, smul_smul, h1, one_smul, h2, h3] at h
  have hS_sq : S ^ 2 = lam₁ • S - (lam₂ / 3) • (1 : 𝒜) := by
    calc S ^ 2
      _ = T₁₁ + T₁₂ + T₂₁ + T₂₂ := hS2_decomp
      _ = (lam₁ • S₁₁ - (lam₂ / 3) • P) + lam₁ • S₁₂ + lam₁ • S₂₁ +
            (lam₁ • S₂₂ - (lam₂ / 3) • (1 - P)) := by
          rw [hT11_eq, hT12_eq, hT21_eq, hT22_eq]
      _ = lam₁ • (S₁₁ + S₁₂ + S₂₁ + S₂₂) - (lam₂ / 3) • (P + (1 - P)) := by
          simp only [smul_add]; abel
      _ = lam₁ • S - (lam₂ / 3) • (1 : 𝒜) := by
          rw [← hS_decomp, add_sub_cancel]
  have hN_sq : (S - algebraMap 𝕜 𝒜 (lam₁ / 2)) ^ 2 = 0 := by
    have hcoef : lam₁ ^ 2 / 4 - lam₂ / 3 = 0 := by
      have h12 : (12 : 𝕜) * (lam₁ ^ 2 / 4 - lam₂ / 3) = 3 * lam₁ ^ 2 - 4 * lam₂ := by ring
      rw [hdisc] at h12
      exact (mul_eq_zero.mp h12).resolve_left (by norm_num)
    have h2_half : (2 : 𝕜) * (lam₁ / 2) = lam₁ := by ring
    have hpow_half : (lam₁ / 2) ^ 2 = lam₁ ^ 2 / 4 := by ring
    calc (S - algebraMap 𝕜 𝒜 (lam₁ / 2)) ^ 2
      _ = S ^ 2 - (2 * (lam₁ / 2)) • S + ((lam₁ / 2) ^ 2) • (1 : 𝒜) := by
          rw [sq, sub_mul, mul_sub, mul_sub, ← Algebra.smul_def,
            (Algebra.commutes (lam₁ / 2) S).symm, ← Algebra.smul_def,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, mul_one,
            smul_smul, ← sq S, ← sq (lam₁ / 2), two_mul, add_smul]
          abel
      _ = (lam₁ • S - (lam₂ / 3) • (1 : 𝒜)) - lam₁ • S + (lam₁ ^ 2 / 4) • (1 : 𝒜) := by
          rw [hS_sq, h2_half, hpow_half]
      _ = (lam₁ ^ 2 / 4 - lam₂ / 3) • (1 : 𝒜) := by
          rw [sub_smul]; abel
      _ = 0 := by rw [hcoef, zero_smul]
  obtain ⟨lam', N', hN', hP_eq⟩ :=
    (step_2_squareZero h𝒜 hsurj hΦ P).mp
      ⟨lam₁ / 2, S - algebraMap 𝕜 𝒜 (lam₁ / 2), mem_squareZeroSet_iff.mpr hN_sq, by simp [S]⟩
  exact isIdempotentElem_not_add_squareZero hP hP0 hP1 lam' hN' hP_eq

/-- **Claim 3.2**: For any nontrivial idempotent `P : 𝒜`, `P * Φ P * (1 - P) = 0` and
`(1 - P) * Φ P * P = 0`. -/
theorem claim_3_2
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    P * Φ P * (1 - P) = 0 ∧ (1 - P) * Φ P * P = 0 := by
  have hQ0 : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hdiag : ∀ A : 𝒜,
      P * kCommutator A (Φ P) 3 * P = 0 ∧
        (1 - P) * kCommutator A (Φ P) 3 * (1 - P) = 0 := fun A ↦
    ⟨(claim_3_1 hsurj hΦ hP A).2.1, (claim_3_1 hsurj hΦ hP A).2.2⟩
  have hnot_nil : ∀ (lam : 𝕜) (N : 𝒜),
      N ∈ squareZeroSet 𝒜 → Φ P = algebraMap 𝕜 𝒜 lam + N → False := fun lam N hN hS_eq ↦ by
    obtain ⟨lam', N', hN', hP_eq⟩ := (step_2_squareZero h𝒜 hsurj hΦ P).mp ⟨lam, N, hN, hS_eq⟩
    exact isIdempotentElem_not_add_squareZero hP hP0 hP1 lam' hN' hP_eq
  by_cases hS21 : (1 - P) * Φ P * P = 0
  · by_cases hS12 : P * Φ P * (1 - P) = 0
    · exact ⟨hS12, hS21⟩
    · exact False.elim (claim_3_2_triangular_false h𝒜 hP hP.one_sub hP0 hQ0
        (add_sub_cancel P 1) hP.mul_one_sub_self hP.one_sub_mul_self hdiag hnot_nil hS21 hS12)
  · by_cases hS12 : P * Φ P * (1 - P) = 0
    · exact False.elim (claim_3_2_triangular_false h𝒜 hP.one_sub hP hQ0 hP0
        (sub_add_cancel 1 P) hP.one_sub_mul_self hP.mul_one_sub_self
        (fun A ↦ ⟨(hdiag A).2, (hdiag A).1⟩) hnot_nil hS12 hS21)
    · exact False.elim (claim_3_2_generic_false h𝒜 hsurj hΦ hP hP0 hP1 hS12 hS21)

/-- **Step 3 (single idempotent)**: For any nontrivial idempotent `P : 𝒜`, there exist scalars
`lam, mu : 𝕜` and a square-zero element `N ∈ squareZeroSet 𝒜` commuting with `P` such that
`Φ P = lam • P + algebraMap 𝕜 𝒜 mu + N`. -/
theorem step_3_single
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ∃ (lam mu : 𝕜) (N : 𝒜), P * N = N * P ∧ N ∈ squareZeroSet 𝒜 ∧
      Φ P = lam • P + algebraMap 𝕜 𝒜 mu + N := by
  obtain ⟨h12, h21⟩ := claim_3_2 h𝒜 hsurj hΦ hP hP0 hP1
  let S := Φ P
  let S₁₁ := P * S * P
  let S₂₂ := (1 - P) * S * (1 - P)
  have hP2 : P * P = P := hP.eq
  have hQ2 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.eq
  have hPQ : P * (1 - P) = 0 := hP.mul_one_sub_self
  have hQP : (1 - P) * P = 0 := hP.one_sub_mul_self
  have hP_S11 : P * S₁₁ = S₁₁ := by simp [S₁₁, ← mul_assoc, hP2]
  have hS11_P : S₁₁ * P = S₁₁ := by simp [S₁₁, mul_assoc, hP2]
  have hQ_S22 : (1 - P) * S₂₂ = S₂₂ := by simp [S₂₂, ← mul_assoc, hQ2]
  have hS22_Q : S₂₂ * (1 - P) = S₂₂ := by simp [S₂₂, mul_assoc, hQ2]
  have hPS : P * S = S₁₁ := by
    calc P * S = P * (S₁₁ + P * S * (1 - P) + (1 - P) * S * P + S₂₂) := by
          rw [← peirce_sum_four P S]
      _ = S₁₁ := by
          rw [h12, h21]
          simp [S₁₁, S₂₂, mul_add, ← mul_assoc, hP2, hPQ]
  have hSP : S * P = S₁₁ := by
    calc S * P = (S₁₁ + P * S * (1 - P) + (1 - P) * S * P + S₂₂) * P := by
          rw [← peirce_sum_four P S]
      _ = S₁₁ := by
          rw [h12, h21]
          simp [S₁₁, S₂₂, add_mul, mul_assoc, hP2, hQP]
  have hQS : (1 - P) * S = S₂₂ := by
    calc (1 - P) * S = (1 - P) * (S₁₁ + P * S * (1 - P) + (1 - P) * S * P + S₂₂) := by
          rw [← peirce_sum_four P S]
      _ = S₂₂ := by
          rw [h12, h21]
          simp [S₁₁, S₂₂, mul_add, ← mul_assoc, hQ2, hQP]
  have hSQ : S * (1 - P) = S₂₂ := by
    calc S * (1 - P) = (S₁₁ + P * S * (1 - P) + (1 - P) * S * P + S₂₂) * (1 - P) := by
          rw [← peirce_sum_four P S]
      _ = S₂₂ := by
          rw [h12, h21]
          simp [S₁₁, S₂₂, add_mul, mul_assoc, hQ2, hPQ]
  have hk_comm_1 : ∀ (A : 𝒜) (k : ℕ),
      kCommutator (P * A * P) S k = kCommutator (P * A * P) S₁₁ k ∧
      P * kCommutator (P * A * P) S k * P = kCommutator (P * A * P) S k := by
    intro A k
    induction k with
    | zero =>
        refine ⟨rfl, ?_⟩
        simp only [kCommutator_zero, ← mul_assoc, hP2]
        simp only [mul_assoc, hP2]
    | succ k ih =>
        obtain ⟨ih_eq, ih_fix⟩ := ih
        let K := kCommutator (P * A * P) S k
        have ih_fix' : P * K * P = K := ih_fix
        have hPl : P * K = K := by
          calc P * K = P * (P * K * P) := by rw [ih_fix']
            _ = (P * P) * K * P := by simp only [mul_assoc]
            _ = K := by rw [hP2, ih_fix']
        have hPr : K * P = K := by
          calc K * P = (P * K * P) * P := by rw [ih_fix']
            _ = P * K * (P * P) := by simp only [mul_assoc]
            _ = K := by rw [hP2, ih_fix']
        have hstep : kCommutator (P * A * P) S (k + 1) =
            kCommutator (P * A * P) S₁₁ (k + 1) := by
          rw [kCommutator_succ, kCommutator_succ, ← ih_eq]
          calc K * S - S * K
            _ = (K * P) * S - S * (P * K) := by rw [hPr, hPl]
            _ = K * (P * S) - (S * P) * K := by simp only [mul_assoc]
            _ = K * S₁₁ - S₁₁ * K := by rw [hPS, hSP]
        refine ⟨hstep, ?_⟩
        rw [hstep, kCommutator_succ, ← ih_eq]
        change P * (K * S₁₁ - S₁₁ * K) * P = K * S₁₁ - S₁₁ * K
        rw [mul_sub, sub_mul, ← mul_assoc P K S₁₁, hPl, mul_assoc K S₁₁ P, hS11_P,
          ← mul_assoc P S₁₁ K, hP_S11, mul_assoc S₁₁ K P, hPr]
  have hk_comm_2 : ∀ (A : 𝒜) (k : ℕ),
      kCommutator ((1 - P) * A * (1 - P)) S k =
        kCommutator ((1 - P) * A * (1 - P)) S₂₂ k ∧
      (1 - P) * kCommutator ((1 - P) * A * (1 - P)) S k * (1 - P) =
        kCommutator ((1 - P) * A * (1 - P)) S k := by
    intro A k
    induction k with
    | zero =>
        refine ⟨rfl, ?_⟩
        simp only [kCommutator_zero, ← mul_assoc, hQ2]
        simp only [mul_assoc, hQ2]
    | succ k ih =>
        obtain ⟨ih_eq, ih_fix⟩ := ih
        let K := kCommutator ((1 - P) * A * (1 - P)) S k
        have ih_fix' : (1 - P) * K * (1 - P) = K := ih_fix
        have hQl : (1 - P) * K = K := by
          calc (1 - P) * K = (1 - P) * ((1 - P) * K * (1 - P)) := by rw [ih_fix']
            _ = ((1 - P) * (1 - P)) * K * (1 - P) := by simp only [mul_assoc]
            _ = K := by rw [hQ2, ih_fix']
        have hQr : K * (1 - P) = K := by
          calc K * (1 - P) = ((1 - P) * K * (1 - P)) * (1 - P) := by rw [ih_fix']
            _ = (1 - P) * K * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
            _ = K := by rw [hQ2, ih_fix']
        have hstep : kCommutator ((1 - P) * A * (1 - P)) S (k + 1) =
            kCommutator ((1 - P) * A * (1 - P)) S₂₂ (k + 1) := by
          rw [kCommutator_succ, kCommutator_succ, ← ih_eq]
          calc K * S - S * K
            _ = (K * (1 - P)) * S - S * ((1 - P) * K) := by rw [hQr, hQl]
            _ = K * ((1 - P) * S) - (S * (1 - P)) * K := by simp only [mul_assoc]
            _ = K * S₂₂ - S₂₂ * K := by rw [hQS, hSQ]
        refine ⟨hstep, ?_⟩
        rw [hstep, kCommutator_succ, ← ih_eq]
        change (1 - P) * (K * S₂₂ - S₂₂ * K) * (1 - P) = K * S₂₂ - S₂₂ * K
        have hsw : (1 - P) * (K * S₂₂ - S₂₂ * K) * (1 - P) =
            (1 - P) * (K * S₂₂) * (1 - P) - (1 - P) * (S₂₂ * K) * (1 - P) := by noncomm_ring
        rw [hsw, ← mul_assoc (1 - P) K S₂₂, hQl, mul_assoc K S₂₂ (1 - P), hS22_Q,
          ← mul_assoc (1 - P) S₂₂ K, hQ_S22, mul_assoc S₂₂ K (1 - P), hQr]
  have hcomm1 : ∀ A : 𝒜, kCommutator (P * A * P) S₁₁ 3 = 0 := fun A ↦ by
    have h0 := (claim_3_1 hsurj hΦ hP (P * A * P)).2.1
    rw [(hk_comm_1 A 3).2] at h0
    exact (hk_comm_1 A 3).1.symm.trans h0
  have hcomm2 : ∀ A : 𝒜, kCommutator ((1 - P) * A * (1 - P)) S₂₂ 3 = 0 := fun A ↦ by
    have h0 := (claim_3_1 hsurj hΦ hP ((1 - P) * A * (1 - P))).2.2
    rw [(hk_comm_2 A 3).2] at h0
    exact (hk_comm_2 A 3).1.symm.trans h0
  obtain ⟨lam₁, N₁, hPN₁, hN₁, hS11_eq⟩ :=
    lemma_2_3_corner h𝒜 hP (by rw [mul_assoc P S₁₁ P, hS11_P, hP_S11]) hcomm1
  obtain ⟨mu_P, N₂, hQN₂, hN₂, hS22_eq⟩ :=
    lemma_2_3_corner h𝒜 hP.one_sub (by rw [hQ_S22, hS22_Q]) hcomm2
  have hPN₁l : P * N₁ = N₁ := by
    calc P * N₁ = P * (P * N₁ * P) := by rw [hPN₁]
      _ = (P * P) * N₁ * P := by simp only [mul_assoc]
      _ = N₁ := by rw [hP2, hPN₁]
  have hPN₁r : N₁ * P = N₁ := by rw [← hPN₁, mul_assoc, hP2]
  have hQN₂l : (1 - P) * N₂ = N₂ := by
    calc (1 - P) * N₂ = (1 - P) * ((1 - P) * N₂ * (1 - P)) := by rw [hQN₂]
      _ = ((1 - P) * (1 - P)) * N₂ * (1 - P) := by simp only [mul_assoc]
      _ = N₂ := by rw [hQ2, hQN₂]
  have hQN₂r : N₂ * (1 - P) = N₂ := by rw [← hQN₂, mul_assoc, hQ2]
  have hPN₂l : P * N₂ = 0 := by rw [← hQN₂l, ← mul_assoc, hPQ, zero_mul]
  have hPN₂r : N₂ * P = 0 := by rw [← hQN₂r, mul_assoc, hQP, mul_zero]
  refine ⟨lam₁ - mu_P, mu_P, N₁ + N₂, ?_, ?_, ?_⟩
  · rw [mul_add, add_mul, hPN₁l, hPN₁r, hPN₂l, hPN₂r]
  · rw [mem_squareZeroSet_iff, sq, add_mul, mul_add, mul_add, ← sq, ← sq]
    have h12' : N₁ * N₂ = 0 := by rw [← hPN₁r, mul_assoc, hPN₂l, mul_zero]
    have h21' : N₂ * N₁ = 0 := by rw [← hPN₁l, ← mul_assoc, hPN₂r, zero_mul]
    rw [mem_squareZeroSet_iff.mp hN₁, mem_squareZeroSet_iff.mp hN₂, h12', h21']
    abel
  · calc Φ P = S₁₁ + P * S * (1 - P) + (1 - P) * S * P + S₂₂ := peirce_sum_four P S
      _ = (lam₁ • P + N₁) + 0 + 0 + (mu_P • (1 - P) + N₂) := by
          rw [h12, h21, hS11_eq, hS22_eq]
      _ = (lam₁ - mu_P) • P + algebraMap 𝕜 𝒜 mu_P + (N₁ + N₂) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_sub, sub_smul]
          abel

/-- **Claim 3.3**: If `P : 𝒜` is a nontrivial idempotent and
`Φ P = lamP • P + algebraMap 𝕜 𝒜 muP + NP` and
`Φ (1 - P) = lamQ • (1 - P) + algebraMap 𝕜 𝒜 muQ + NQ`
with `NP, NQ ∈ squareZeroSet 𝒜` and `P * NP = NP * P`, then
`lamP = lamQ` and `NQ = -NP`. -/
theorem claim_3_3
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    {lamP muP lamQ muQ : 𝕜} {NP NQ : 𝒜}
    (hPNP : P * NP = NP * P) (hNP : NP ∈ squareZeroSet 𝒜)
    (hNQ : NQ ∈ squareZeroSet 𝒜)
    (hPhiP : Φ P = lamP • P + algebraMap 𝕜 𝒜 muP + NP)
    (hPhiQ : Φ (1 - P) = lamQ • (1 - P) + algebraMap 𝕜 𝒜 muQ + NQ) :
    lamP = lamQ ∧ NQ = -NP := by
  obtain ⟨c, hc⟩ := step_1 h𝒜 hsurj hΦ P (1 - P)
  rw [add_sub_cancel] at hc
  obtain ⟨α₀, hα₀⟩ := (step_2_center h𝒜 hsurj hΦ).1 1
  rw [map_one] at hα₀
  let t : 𝕜 := lamP - lamQ
  let α : 𝕜 := α₀ - muP - muQ - lamQ - c
  have hlin : t • P + NP + NQ = algebraMap 𝕜 𝒜 α := by
    have hsum : Φ P + Φ (1 - P) + algebraMap 𝕜 𝒜 c = algebraMap 𝕜 𝒜 α₀ := hc.symm.trans hα₀
    rw [hPhiP, hPhiQ] at hsum
    simp only [Algebra.algebraMap_eq_smul_one, smul_sub] at hsum ⊢
    calc t • P + NP + NQ
      _ = (lamP • P - lamQ • P) + NP + NQ := by simp only [t, sub_smul]
      _ = (lamP • P + muP • (1 : 𝒜) + NP + (lamQ • (1 : 𝒜) - lamQ • P + muQ • (1 : 𝒜) + NQ) +
            c • (1 : 𝒜)) - ((muP + muQ + lamQ + c) • (1 : 𝒜)) := by
          simp only [add_smul]; abel
      _ = α₀ • (1 : 𝒜) - (muP + muQ + lamQ + c) • (1 : 𝒜) := by rw [hsum]
      _ = (α₀ - muP - muQ - lamQ - c) • (1 : 𝒜) := by
          simp only [sub_smul, add_smul]; abel
  have hcomm_N : NP * NQ = NQ * NP := by
    have h0 := Algebra.commutes α NP
    rw [← hlin] at h0
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hPNP,
      ← sq, mem_squareZeroSet_iff.mp hNP, add_zero] at h0
    have h1 := congrArg (fun x : 𝒜 ↦ x - (t • (NP * P) + NQ * NP)) h0
    have h2 : t • (NP * P) + NP * NQ - (t • (NP * P) + NQ * NP) = NP * NQ - NQ * NP := by abel
    have h3 : t • (NP * P) + NQ * NP - (t • (NP * P) + NQ * NP) = 0 := by abel
    rw [h2, h3] at h1
    exact sub_eq_zero.mp h1.symm
  have hM4 : ((t • P - algebraMap 𝕜 𝒜 α) ^ 2) ^ 2 = 0 := by
    have hM : t • P - algebraMap 𝕜 𝒜 α = -(NP + NQ) := by
      calc t • P - algebraMap 𝕜 𝒜 α
        _ = t • P - (t • P + NP + NQ) := by rw [← hlin]
        _ = -(NP + NQ) := by abel
    have hM2 : (t • P - algebraMap 𝕜 𝒜 α) ^ 2 = (2 : 𝕜) • (NP * NQ) := by
      rw [hM, sq, neg_mul_neg, add_mul, mul_add, mul_add, ← sq, ← sq,
        mem_squareZeroSet_iff.mp hNP, mem_squareZeroSet_iff.mp hNQ, ← hcomm_N, zero_add, add_zero,
        ← two_smul 𝕜 (NP * NQ)]
    rw [hM2, sq, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsq0 : (NP * NQ) * (NP * NQ) = 0 := by
      calc (NP * NQ) * (NP * NQ) = NP * (NQ * NP) * NQ := by simp only [mul_assoc]
        _ = NP * (NP * NQ) * NQ := by rw [hcomm_N]
        _ = (NP * NP) * (NQ * NQ) := by simp only [mul_assoc]
        _ = NP ^ 2 * NQ ^ 2 := by rw [← sq, ← sq]
        _ = 0 := by rw [mem_squareZeroSet_iff.mp hNP, zero_mul]
    rw [hsq0, smul_zero]
  have hM2_exp : (t • P - algebraMap 𝕜 𝒜 α) ^ 2 =
      (t ^ 2 - 2 * t * α) • P + algebraMap 𝕜 𝒜 (α ^ 2) := by
    calc (t • P - algebraMap 𝕜 𝒜 α) ^ 2
      _ = (t • P) * (t • P) - (t • P) * (α • (1 : 𝒜)) - (α • (1 : 𝒜)) * (t • P) +
            algebraMap 𝕜 𝒜 α * algebraMap 𝕜 𝒜 α := by
          rw [sq, sub_mul, mul_sub, mul_sub]
          simp only [Algebra.algebraMap_eq_smul_one]
          abel
      _ = (t ^ 2) • P - (t * α) • P - (α * t) • P + algebraMap 𝕜 𝒜 (α ^ 2) := by
          rw [smul_mul_assoc, mul_smul_comm, hP.eq, smul_smul, ← sq,
            smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,
            smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← map_mul, ← sq]
      _ = (t ^ 2 - 2 * t * α) • P + algebraMap 𝕜 𝒜 (α ^ 2) := by
          module
  have hu : t ^ 2 - 2 * t * α = 0 := by
    by_contra hu_ne
    let u := t ^ 2 - 2 * t * α
    have hu_ne' : u ≠ 0 := hu_ne
    have hPsq : (P - algebraMap 𝕜 𝒜 (-(α ^ 2 / u))) ^ 2 = 0 := by
      have hfactor : P - algebraMap 𝕜 𝒜 (-(α ^ 2 / u)) =
          u⁻¹ • (u • P + algebraMap 𝕜 𝒜 (α ^ 2)) := by
        rw [smul_add, inv_smul_smul₀ hu_ne', Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_smul, neg_smul, sub_neg_eq_add, div_eq_inv_mul]
      rw [hfactor, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq, ← hM2_exp, hM4,
        smul_zero]
    exact isIdempotentElem_not_add_squareZero hP hP0 hP1 (-(α ^ 2 / u))
      (mem_squareZeroSet_iff.mpr hPsq) (by simp)
  have hv : α ^ 2 = 0 := by
    rw [hu, zero_smul, zero_add] at hM2_exp
    rw [hM2_exp, ← map_pow] at hM4
    have h1_ne : (1 : 𝒜) ≠ 0 := fun h1 ↦ hP0 (by rw [← mul_one P, h1, mul_zero])
    by_contra hv_ne
    have h4ne : (α ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
    rw [Algebra.algebraMap_eq_smul_one] at hM4
    have hz := congrArg (fun x : 𝒜 ↦ ((α ^ 2) ^ 2)⁻¹ • x) hM4
    rw [inv_smul_smul₀ h4ne, smul_zero] at hz
    exact h1_ne hz
  have hα0' : α = 0 := sq_eq_zero_iff.mp hv
  have ht0 : t = 0 := by
    rw [hα0', mul_zero, sub_zero] at hu
    exact sq_eq_zero_iff.mp hu
  refine ⟨sub_eq_zero.mp ht0, ?_⟩
  rw [ht0, hα0', zero_smul, zero_add, map_zero] at hlin
  exact eq_neg_of_add_eq_zero_right hlin

/-- **Step 3**: For any nontrivial idempotent `P : 𝒜`, there exist scalars `lamP, muP, muQ : 𝕜` and
a square-zero element `NP ∈ squareZeroSet 𝒜` commuting with `P` such that
`Φ P = lamP • P + algebraMap 𝕜 𝒜 muP + NP` and
`Φ (1 - P) = lamP • (1 - P) + algebraMap 𝕜 𝒜 muQ - NP`. -/
theorem step_3
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ∃ (lamP muP muQ : 𝕜) (NP : 𝒜), P * NP = NP * P ∧ NP ∈ squareZeroSet 𝒜 ∧
      Φ P = lamP • P + algebraMap 𝕜 𝒜 muP + NP ∧
      Φ (1 - P) = lamP • (1 - P) + algebraMap 𝕜 𝒜 muQ - NP := by
  obtain ⟨lamP, muP, NP, hPNP, hNP, hPhiP⟩ := step_3_single h𝒜 hsurj hΦ hP hP0 hP1
  have hQ0 : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hQ1 : 1 - P ≠ 1 := fun h ↦ hP0 (sub_eq_self.mp h)
  obtain ⟨lamQ, muQ, NQ, -, hNQ, hPhiQ⟩ := step_3_single h𝒜 hsurj hΦ hP.one_sub hQ0 hQ1
  obtain ⟨hlam, hN⟩ :=
    claim_3_3 h𝒜 hsurj hΦ hP hP0 hP1 hPNP hNP hNQ hPhiP hPhiQ
  refine ⟨lamP, muP, muQ, NP, hPNP, hNP, hPhiP, ?_⟩
  rw [hPhiQ, ← hlam, hN, ← sub_eq_add_neg]

/-! ### 4. Canonical Peirce invariants for nontrivial idempotents -/

section CanonicalInvariants

variable {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
  {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
  {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
  (hΦ : IsStrongThreeCommutativityPreserving Φ)
  {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)

/-- The canonical scalar coefficient `λ_P` in the Peirce diagonalization of `Φ P` for a
nontrivial idempotent `P : 𝒜`. -/
noncomputable def idempScalar : 𝕜 :=
  (step_3_single h𝒜 hsurj hΦ hP hP0 hP1).choose

/-- The canonical scalar shift `μ_P` in the Peirce diagonalization of `Φ P` for a nontrivial
idempotent `P : 𝒜`. -/
noncomputable def idempShift : 𝕜 :=
  (step_3_single h𝒜 hsurj hΦ hP hP0 hP1).choose_spec.choose

/-- The canonical square-zero remainder `N_P` in the Peirce diagonalization of `Φ P` for a
nontrivial idempotent `P : 𝒜`. -/
noncomputable def idempNil : 𝒜 :=
  (step_3_single h𝒜 hsurj hΦ hP hP0 hP1).choose_spec.choose_spec.choose

/-- Commutation of `idempNil` with `P`. -/
theorem idempNil_comm :
    P * idempNil h𝒜 hsurj hΦ hP hP0 hP1 = idempNil h𝒜 hsurj hΦ hP hP0 hP1 * P :=
  (step_3_single h𝒜 hsurj hΦ hP hP0 hP1).choose_spec.choose_spec.choose_spec.1

/-- Square-zero property of `idempNil`. -/
theorem idempNil_mem_squareZeroSet :
    idempNil h𝒜 hsurj hΦ hP hP0 hP1 ∈ squareZeroSet 𝒜 :=
  (step_3_single h𝒜 hsurj hΦ hP hP0 hP1).choose_spec.choose_spec.choose_spec.2.1

/-- Peirce diagonalization identity
`Φ P = idempScalar • P + algebraMap 𝕜 𝒜 idempShift + idempNil`. -/
theorem idemp_eq :
    Φ P = idempScalar h𝒜 hsurj hΦ hP hP0 hP1 • P +
      algebraMap 𝕜 𝒜 (idempShift h𝒜 hsurj hΦ hP hP0 hP1) +
      idempNil h𝒜 hsurj hΦ hP hP0 hP1 :=
  (step_3_single h𝒜 hsurj hΦ hP hP0 hP1).choose_spec.choose_spec.choose_spec.2.2

/-- Characterization of `idempScalar`, `idempShift`, and `idempNil` by uniqueness of the Peirce
diagonalization. -/
theorem idemp_eq_unique {lam mu : 𝕜} {N : 𝒜}
    (hPN : P * N = N * P) (hN : N ∈ squareZeroSet 𝒜)
    (heq : Φ P = lam • P + algebraMap 𝕜 𝒜 mu + N) :
    lam = idempScalar h𝒜 hsurj hΦ hP hP0 hP1 ∧
      mu = idempShift h𝒜 hsurj hΦ hP hP0 hP1 ∧
      N = idempNil h𝒜 hsurj hΦ hP hP0 hP1 :=
  peirce_decomp_unique hP hP0 hP1 hPN (idempNil_comm h𝒜 hsurj hΦ hP hP0 hP1)
    hN (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP hP0 hP1)
    (heq.symm.trans (idemp_eq h𝒜 hsurj hΦ hP hP0 hP1))

/-- Complement scalar equality `λ_{1 - P} = λ_P`. -/
theorem idempScalar_one_sub :
    idempScalar h𝒜 hsurj hΦ hP.one_sub (sub_ne_zero.mpr hP1.symm)
        (fun h ↦ hP0 (sub_eq_self.mp h)) =
      idempScalar h𝒜 hsurj hΦ hP hP0 hP1 := by
  have hQ0 : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hQ1 : 1 - P ≠ 1 := fun h ↦ hP0 (sub_eq_self.mp h)
  exact (claim_3_3 h𝒜 hsurj hΦ hP hP0 hP1
    (idempNil_comm h𝒜 hsurj hΦ hP hP0 hP1)
    (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP hP0 hP1)
    (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP.one_sub hQ0 hQ1)
    (idemp_eq h𝒜 hsurj hΦ hP hP0 hP1)
    (idemp_eq h𝒜 hsurj hΦ hP.one_sub hQ0 hQ1)).1.symm

/-- Complement nilpotent negation `N_{1 - P} = -N_P`. -/
theorem idempNil_one_sub :
    idempNil h𝒜 hsurj hΦ hP.one_sub (sub_ne_zero.mpr hP1.symm)
        (fun h ↦ hP0 (sub_eq_self.mp h)) =
      -idempNil h𝒜 hsurj hΦ hP hP0 hP1 := by
  have hQ0 : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hQ1 : 1 - P ≠ 1 := fun h ↦ hP0 (sub_eq_self.mp h)
  exact (claim_3_3 h𝒜 hsurj hΦ hP hP0 hP1
    (idempNil_comm h𝒜 hsurj hΦ hP hP0 hP1)
    (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP hP0 hP1)
    (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP.one_sub hQ0 hQ1)
    (idemp_eq h𝒜 hsurj hΦ hP hP0 hP1)
    (idemp_eq h𝒜 hsurj hΦ hP.one_sub hQ0 hQ1)).2

end CanonicalInvariants

end StepThree

end Papers.arxiv_1601_06336

end
