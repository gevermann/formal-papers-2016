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

public import Papers.arxiv_1610_00771.EPRClaims
public import Papers.arxiv_1610_00771.EPRSwaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2 (Part 3): Sequential Swap Separation — Theorem 2.1 and Corollary 2.2

Completes Section 2 of Chao–Reichardt–Sutherland–Vidick
(`arXiv:1610.00771`), assembling the sequential swap prefix `S_0 ⋯ S_{j-1}`, the separated
reflections `P'_j`, and the Stone–von Neumann extraction of `n` EPR pairs.

## Main definitions

* `Papers.arxiv_1610_00771.swapPrefix`, `Papers.arxiv_1610_00771.swapPrefixRev`:
  the prefix swap products `S_0 ⋯ S_{k-1}` and `S_{k-1} ⋯ S_0`.
* `Papers.arxiv_1610_00771.separatedOp`: the separated reflection
  `P'_j = (S_0 ⋯ S_{j-1}) (P_j ⊗ 1) (S_{j-1} ⋯ S_0)`.

## Main results

* `Papers.arxiv_1610_00771.swapPrefix_conj_approx`: general telescoping separation lemma shared
  by Theorem 2.1 and Appendix A (Theorem A.1).
* `Papers.arxiv_1610_00771.epr_stabilizers_from_math`: Theorem 2.1.
* `Papers.arxiv_1610_00771.epr_pairs_from_stabilizers`: Corollary 2.2.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder

private theorem neg_kronecker {α β γ δ : Type*} (A : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (-A) ⊗ₖ C = -(A ⊗ₖ C) := by
  rw [← neg_one_smul ℂ A, smul_kronecker, neg_one_smul]

private theorem kronecker_neg {α β γ δ : Type*} (A : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    A ⊗ₖ (-C) = -(A ⊗ₖ C) := by
  rw [← neg_one_smul ℂ C, kronecker_smul, neg_one_smul]

private theorem sub_kronecker {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  rw [sub_eq_add_neg, add_kronecker, neg_kronecker, ← sub_eq_add_neg]

private theorem kronecker_sub {α β γ δ : Type*} (A : Matrix α β ℂ) (B C : Matrix γ δ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  rw [sub_eq_add_neg, kronecker_add, kronecker_neg, ← sub_eq_add_neg]

/-! ### Sequential swap prefix and Theorem 2.1 (`t:EPRstabilizersfrommath`) -/

/-- The prefix swap product `S_0 S_1 ⋯ S_{k-1}` acting on `H_D ⊗ (ℂ²)^{⊗ 2n}_{D'}`. -/
noncomputable def swapPrefix {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) : (k : ℕ) → k ≤ n →
    Matrix (ι × (Fin n → Bool × Bool)) (ι × (Fin n → Bool × Bool)) ℂ
  | 0, _ => 1
  | k + 1, hk => swapPrefix X Z k (Nat.le_of_succ_le hk) * aliceSwapOp X Z ⟨k, hk⟩

/-- The reversed prefix swap product `S_{k-1} ⋯ S_1 S_0` (= `(swapPrefix X Z k hk)ᴴ`). -/
noncomputable def swapPrefixRev {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) : (k : ℕ) → k ≤ n →
    Matrix (ι × (Fin n → Bool × Bool)) (ι × (Fin n → Bool × Bool)) ℂ
  | 0, _ => 1
  | k + 1, hk => aliceSwapOp X Z ⟨k, hk⟩ * swapPrefixRev X Z k (Nat.le_of_succ_le hk)

theorem swapPrefix_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) :
    ∀ (k : ℕ) (hk : k ≤ n), (swapPrefix X Z k hk)ᴴ = swapPrefixRev X Z k hk
  | 0, _ => conjTranspose_one
  | k + 1, hk => by
    simp only [swapPrefix, swapPrefixRev, conjTranspose_mul,
      (aliceSwapOp_isReflection hX hZ hanti ⟨k, hk⟩).conjTranspose_eq,
      swapPrefix_conjTranspose hX hZ hanti k (Nat.le_of_succ_le hk)]

theorem swapPrefix_mul_rev {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) :
    ∀ (k : ℕ) (hk : k ≤ n), swapPrefix X Z k hk * swapPrefixRev X Z k hk = 1
  | 0, _ => Matrix.one_mul 1
  | k + 1, hk => by
    simp only [swapPrefix, swapPrefixRev]
    calc swapPrefix X Z k (Nat.le_of_succ_le hk) * aliceSwapOp X Z ⟨k, hk⟩ *
            (aliceSwapOp X Z ⟨k, hk⟩ * swapPrefixRev X Z k (Nat.le_of_succ_le hk))
        = swapPrefix X Z k (Nat.le_of_succ_le hk) *
            (aliceSwapOp X Z ⟨k, hk⟩ * aliceSwapOp X Z ⟨k, hk⟩) *
            swapPrefixRev X Z k (Nat.le_of_succ_le hk) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [(aliceSwapOp_isReflection hX hZ hanti ⟨k, hk⟩).mul_self, Matrix.mul_one,
            swapPrefix_mul_rev hX hZ hanti k (Nat.le_of_succ_le hk)]

theorem swapPrefixRev_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) :
    ∀ (k : ℕ) (hk : k ≤ n), swapPrefixRev X Z k hk * swapPrefix X Z k hk = 1
  | 0, _ => Matrix.one_mul 1
  | k + 1, hk => by
    simp only [swapPrefix, swapPrefixRev]
    calc aliceSwapOp X Z ⟨k, hk⟩ * swapPrefixRev X Z k (Nat.le_of_succ_le hk) *
            (swapPrefix X Z k (Nat.le_of_succ_le hk) * aliceSwapOp X Z ⟨k, hk⟩)
        = aliceSwapOp X Z ⟨k, hk⟩ *
            (swapPrefixRev X Z k (Nat.le_of_succ_le hk) *
              swapPrefix X Z k (Nat.le_of_succ_le hk)) *
            aliceSwapOp X Z ⟨k, hk⟩ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [swapPrefixRev_mul hX hZ hanti k (Nat.le_of_succ_le hk), Matrix.mul_one,
            (aliceSwapOp_isReflection hX hZ hanti ⟨k, hk⟩).mul_self]

/-- The separated reflection `P'_j = (S_0 ⋯ S_{j-1}) (P_j ⊗ 1) (S_{j-1} ⋯ S_0)` (L425). -/
noncomputable def separatedOp {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (P : Fin n → Matrix ι ι ℂ) (j : Fin n) :
    Matrix (ι × (Fin n → Bool × Bool)) (ι × (Fin n → Bool × Bool)) ℂ :=
  swapPrefix X Z j.1 (Nat.le_of_lt j.2) *
    (P j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
    swapPrefixRev X Z j.1 (Nat.le_of_lt j.2)

theorem separatedOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (P : Fin n → Matrix ι ι ℂ) (j : Fin n) :
    separatedOp X Z P j =
      swapPrefix X Z j.1 (Nat.le_of_lt j.2) *
        (P j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
        swapPrefixRev X Z j.1 (Nat.le_of_lt j.2) := by
  rw [separatedOp]

theorem separatedOp_isReflection {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z P : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0)
    (hP : ∀ j, IsReflection (P j)) (j : Fin n) :
    IsReflection (separatedOp X Z P j) := by
  rw [separatedOp, ← swapPrefix_conjTranspose hX hZ hanti j.1 (Nat.le_of_lt j.2)]
  exact ((hP j).kronecker IsReflection.one).conj_unitary
    (by rw [swapPrefix_conjTranspose hX hZ hanti]; exact swapPrefixRev_mul hX hZ hanti _ _)
    (by rw [swapPrefix_conjTranspose hX hZ hanti]; exact swapPrefix_mul_rev hX hZ hanti _ _)

theorem separatedOp_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) (j : Fin n) :
    anticommutator (separatedOp X Z X j) (separatedOp X Z Z j) = 0 := by
  rw [anticommutator_eq, separatedOp, separatedOp]
  set U := swapPrefix X Z j.1 (Nat.le_of_lt j.2)
  set V := swapPrefixRev X Z j.1 (Nat.le_of_lt j.2)
  have hVU : V * U = 1 := swapPrefixRev_mul hX hZ hanti j.1 (Nat.le_of_lt j.2)
  have hXZ : X j * Z j + Z j * X j = 0 := by rw [← anticommutator_eq]; exact hanti j
  calc U * (X j ⊗ₖ 1) * V * (U * (Z j ⊗ₖ 1) * V) + U * (Z j ⊗ₖ 1) * V * (U * (X j ⊗ₖ 1) * V)
      = U * ((X j ⊗ₖ 1) * (V * U) * (Z j ⊗ₖ 1) + (Z j ⊗ₖ 1) * (V * U) * (X j ⊗ₖ 1)) * V := by
        simp only [Matrix.mul_assoc, mul_add, add_mul]
    _ = U * (((X j * Z j + Z j * X j) ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) * V := by
        rw [hVU, Matrix.mul_one, Matrix.mul_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_one, add_kronecker]
    _ = 0 := by rw [hXZ, zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

/-- Suffix swap product `S_a S_{a+1} ⋯ S_{b-1}` for `a ≤ b ≤ n`. -/
private noncomputable def swapSeg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (a : ℕ) : (b : ℕ) → b ≤ n →
    Matrix (ι × (Fin n → Bool × Bool)) (ι × (Fin n → Bool × Bool)) ℂ
  | 0, _ => 1
  | b + 1, hb =>
    if a ≤ b then swapSeg X Z a b (Nat.le_of_succ_le hb) * aliceSwapOp X Z ⟨b, hb⟩ else 1

private theorem swapPrefix_split {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (a : ℕ) (ha : a ≤ n) :
    ∀ (b : ℕ) (hb : b ≤ n), a ≤ b →
      swapPrefix X Z b hb = swapPrefix X Z a ha * swapSeg X Z a b hb
  | 0, hb, hab => by
    have : a = 0 := Nat.eq_zero_of_le_zero hab
    subst this; simp [swapPrefix, swapSeg]
  | b + 1, hb, hab => by
    by_cases hlt : a ≤ b
    · simp only [swapPrefix, swapSeg, ite_eq_left hlt,
        swapPrefix_split X Z a ha b (Nat.le_of_succ_le hb) hlt, Matrix.mul_assoc]
    · have heq : a = b + 1 := by omega
      subst heq
      simp [swapSeg, hlt]

private theorem swapSeg_commute_pairQubitLeft {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (i : Fin n) (a : ℕ) (hia : i.1 < a) (M : Matrix Bool Bool ℂ) :
    ∀ (b : ℕ) (hb : b ≤ n),
      swapSeg X Z a b hb * ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i M) =
        ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i M) * swapSeg X Z a b hb
  | 0, _ => by simp [swapSeg]
  | b + 1, hb => by
    simp only [swapSeg]
    by_cases h : a ≤ b
    · rw [ite_eq_left h, Matrix.mul_assoc,
        aliceSwapOp_commute_pairQubitLeft_of_ne X Z
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega) M,
        ← Matrix.mul_assoc, swapSeg_commute_pairQubitLeft X Z i a hia M b (Nat.le_of_succ_le hb),
        Matrix.mul_assoc]
    · rw [ite_eq_right h]; simp

/-- Exact commutation `[P'_i, Q'_j] = 0` for `i ≠ j` (L429–435). -/
theorem separatedOp_commute {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z P Q : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0)
    (hP_spec : ∀ i, ∃ M : Matrix Bool Bool ℂ,
      aliceSwapOp X Z i * (P i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
        ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i M) * aliceSwapOp X Z i)
    (hQ_spec : ∀ j, ∃ M : Matrix Bool Bool ℂ,
      aliceSwapOp X Z j * (Q j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
        ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j M) * aliceSwapOp X Z j)
    {i j : Fin n} (hij : i ≠ j) :
    commutator (separatedOp X Z P i) (separatedOp X Z Q j) = 0 := by
  have hlt_case : ∀ {P₁ Q₁ : Fin n → Matrix ι ι ℂ} {i₁ j₁ : Fin n},
      i₁.1 < j₁.1 →
      (∃ M : Matrix Bool Bool ℂ,
        aliceSwapOp X Z i₁ * (P₁ i₁ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
          ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i₁ M) * aliceSwapOp X Z i₁) →
      separatedOp X Z P₁ i₁ * separatedOp X Z Q₁ j₁ =
        separatedOp X Z Q₁ j₁ * separatedOp X Z P₁ i₁ := by
    intro P₁ Q₁ i₁ j₁ hlt ⟨M, hM⟩
    set U := swapPrefix X Z (i₁.1 + 1) i₁.2
    have hU1 : Uᴴ * U = 1 := by
      rw [swapPrefix_conjTranspose hX hZ hanti]; exact swapPrefixRev_mul hX hZ hanti _ _
    have hU2 : U * Uᴴ = 1 := by
      rw [swapPrefix_conjTranspose hX hZ hanti]; exact swapPrefix_mul_rev hX hZ hanti _ _
    have hS : IsReflection (aliceSwapOp X Z i₁) := aliceSwapOp_isReflection hX hZ hanti i₁
    have hP_conj :
        Uᴴ * separatedOp X Z P₁ i₁ * U = (1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i₁ M := by
      rw [separatedOp, swapPrefix_conjTranspose hX hZ hanti]
      simp only [U, swapPrefix, swapPrefixRev]
      calc aliceSwapOp X Z i₁ * swapPrefixRev X Z i₁.1 (Nat.le_of_lt i₁.2) *
              (swapPrefix X Z i₁.1 (Nat.le_of_lt i₁.2) * (P₁ i₁ ⊗ₖ 1) *
                swapPrefixRev X Z i₁.1 (Nat.le_of_lt i₁.2)) *
              (swapPrefix X Z i₁.1 (Nat.le_of_lt i₁.2) * aliceSwapOp X Z i₁)
          = aliceSwapOp X Z i₁ *
              (swapPrefixRev X Z i₁.1 (Nat.le_of_lt i₁.2) *
                swapPrefix X Z i₁.1 (Nat.le_of_lt i₁.2)) *
              (P₁ i₁ ⊗ₖ 1) *
              (swapPrefixRev X Z i₁.1 (Nat.le_of_lt i₁.2) *
                swapPrefix X Z i₁.1 (Nat.le_of_lt i₁.2)) *
              aliceSwapOp X Z i₁ := by simp only [Matrix.mul_assoc]
        _ = aliceSwapOp X Z i₁ * (P₁ i₁ ⊗ₖ 1) * aliceSwapOp X Z i₁ := by
            rw [swapPrefixRev_mul hX hZ hanti, Matrix.mul_one, Matrix.mul_one]
        _ = (1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i₁ M := by
            rw [hM, Matrix.mul_assoc, hS.mul_self, Matrix.mul_one]
    have hQ_conj :
        Uᴴ * separatedOp X Z Q₁ j₁ * U =
          swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2) * (Q₁ j₁ ⊗ₖ 1) *
            (swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2))ᴴ := by
      have hsp := swapPrefix_split X Z (i₁.1 + 1) i₁.2 j₁.1 (Nat.le_of_lt j₁.2) hlt
      rw [separatedOp, ← swapPrefix_conjTranspose hX hZ hanti j₁.1 (Nat.le_of_lt j₁.2), hsp,
        conjTranspose_mul]
      calc Uᴴ * (U * swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2) * (Q₁ j₁ ⊗ₖ 1) *
              ((swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2))ᴴ * Uᴴ)) * U
          = (Uᴴ * U) * swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2) * (Q₁ j₁ ⊗ₖ 1) *
              (swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2))ᴴ * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have hcomm_inner :
        (Uᴴ * separatedOp X Z P₁ i₁ * U) * (Uᴴ * separatedOp X Z Q₁ j₁ * U) =
          (Uᴴ * separatedOp X Z Q₁ j₁ * U) * (Uᴴ * separatedOp X Z P₁ i₁ * U) := by
      rw [hP_conj, hQ_conj]
      set W := swapSeg X Z (i₁.1 + 1) j₁.1 (Nat.le_of_lt j₁.2)
      set L := (1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n i₁ M
      have hWL : W * L = L * W :=
        swapSeg_commute_pairQubitLeft X Z i₁ (i₁.1 + 1) (Nat.lt_succ_self _) M _ _
      have hWhL : Wᴴ * L = L * Wᴴ := by
        have hM' := swapSeg_commute_pairQubitLeft X Z i₁ (i₁.1 + 1) (Nat.lt_succ_self _) Mᴴ
          j₁.1 (Nat.le_of_lt j₁.2)
        have hct := congrArg Matrix.conjTranspose hM'
        simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
          pairQubitLeftOp_conjTranspose, conjTranspose_conjTranspose] at hct
        exact hct.symm
      have hQL : (Q₁ j₁ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) * L =
          L * (Q₁ j₁ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) := by
        simp only [L, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      calc L * (W * (Q₁ j₁ ⊗ₖ 1) * Wᴴ)
          = (L * W) * (Q₁ j₁ ⊗ₖ 1) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (L * (Q₁ j₁ ⊗ₖ 1)) * Wᴴ := by rw [← hWL]; simp only [Matrix.mul_assoc]
        _ = W * (Q₁ j₁ ⊗ₖ 1) * (L * Wᴴ) := by rw [← hQL]; simp only [Matrix.mul_assoc]
        _ = W * (Q₁ j₁ ⊗ₖ 1) * Wᴴ * L := by rw [← hWhL]; simp only [Matrix.mul_assoc]
    have hconj :
        U * ((Uᴴ * separatedOp X Z P₁ i₁ * U) * (Uᴴ * separatedOp X Z Q₁ j₁ * U)) * Uᴴ =
          U * ((Uᴴ * separatedOp X Z Q₁ j₁ * U) * (Uᴴ * separatedOp X Z P₁ i₁ * U)) * Uᴴ := by
      rw [hcomm_inner]
    have hsimp (A B : Matrix (ι × (Fin n → Bool × Bool)) (ι × (Fin n → Bool × Bool)) ℂ) :
        U * ((Uᴴ * A * U) * (Uᴴ * B * U)) * Uᴴ = A * B := by
      calc U * ((Uᴴ * A * U) * (Uᴴ * B * U)) * Uᴴ
          = (U * Uᴴ) * A * (U * Uᴴ) * B * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = A * B := by rw [hU2, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    rw [hsimp, hsimp] at hconj
    exact hconj
  rw [commutator_eq_zero_iff]
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · exact hlt_case hlt (hP_spec i)
  · exact (hlt_case hgt (hQ_spec j)).symm

/-- Inductive telescoping core of Theorem 2.1 (and Theorem A.1): given a `c_pull` swap-pull
bound and a `c_comm` swap-commutator bound for `i < k`, we have
`‖((S_0⋯S_{k-1})(P ⊗ 1)(S_{k-1}⋯S_0) - P ⊗ 1) |ψ'⟩‖ ≤ (2 c_pull + c_comm) k`. -/
theorem swapPrefix_conj_approx {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    (θ : ℝ) {ψ : EuclideanSpace ℂ (ιA × ιB)}
    {X_A Z_A : Fin n → Matrix ιA ιA ℂ} {X_B Z_B : Fin n → Matrix ιB ιB ℂ}
    (hXA : ∀ j, IsReflection (X_A j)) (hZA : ∀ j, IsReflection (Z_A j))
    (hantiA : ∀ j, anticommutator (X_A j) (Z_A j) = 0)
    (hXB : ∀ j, IsReflection (X_B j)) (hZB : ∀ j, IsReflection (Z_B j))
    (hantiB : ∀ j, anticommutator (X_B j) (Z_B j) = 0)
    {P : Matrix ιA ιA ℂ} (hP : IsReflection P)
    {c_pull c_comm : ℝ} (k : ℕ) (hk : k ≤ n)
    (hpull : ∀ i : Fin n,
      ‖applyOp (aliceSwapOp X_A Z_A i ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ) -
        applyOp (bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B i)
          (extendedPsiState n θ ψ)‖ ≤ c_pull)
    (hcomm : ∀ i : Fin n, i.1 < k →
      ‖applyOp (commutator (aliceSwapOp X_A Z_A i)
            (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ)‖ ≤ c_comm) :
    ‖applyOp ((swapPrefix X_A Z_A k hk *
          (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
          swapPrefixRev X_A Z_A k hk) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ) -
      applyOp ((P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ)‖ ≤ (2 * c_pull + c_comm) * (k : ℝ) := by
  let ψ' := extendedPsiState n θ ψ
  let oneB : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ := 1
  let P_ext : Matrix ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) _ ℂ :=
    (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ oneB
  let S (i : Fin n) := aliceSwapOp X_A Z_A i ⊗ₖ oneB
  let S' (i : Fin n) := bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B i
  have hS_refl (i : Fin n) : IsReflection (S i) :=
    (aliceSwapOp_isReflection hXA hZA hantiA i).kronecker IsReflection.one
  have hS'_refl (i : Fin n) : IsReflection (S' i) :=
    bobSwapOnAliceAncilla_isReflection hXB hZB hantiB i
  have hP_refl : IsReflection P_ext :=
    (hP.kronecker IsReflection.one).kronecker IsReflection.one
  have hSS' (i j : Fin n) : S i * S' j = S' j * S i :=
    aliceSwapOp_commute_bobSwapOnAliceAncilla X_A Z_A X_B Z_B i j
  have hPS' (j : Fin n) : P_ext * S' j = S' j * P_ext :=
    aliceOrigOp_commute_bobSwapOnAliceAncilla P X_B Z_B j
  let bobPref : (m : ℕ) → m ≤ n →
      Matrix ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) _ ℂ :=
    fun m hm => Nat.recOn (motive := fun r => r ≤ n → _) m (fun _ => 1)
      (fun r ih hr => ih (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩) hm
  have hbobPref_unit : ∀ (m : ℕ) (hm : m ≤ n), (bobPref m hm)ᴴ * bobPref m hm = 1 := by
    intro m; induction m with
    | zero => intro _; simp [bobPref]
    | succ r ih =>
      intro hr
      change (bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩)ᴴ *
        (bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩) = 1
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (bobPref r _)ᴴ,
        ih (Nat.le_of_succ_le hr), Matrix.one_mul, (hS'_refl ⟨r, hr⟩).conjTranspose_mul_self]
  have hbobPref_comm_S (i : Fin n) : ∀ (m : ℕ) (hm : m ≤ n),
      S i * bobPref m hm = bobPref m hm * S i := by
    intro m; induction m with
    | zero => intro _; simp [bobPref]
    | succ r ih =>
      intro hr
      change S i * (bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩) =
        bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩ * S i
      rw [← Matrix.mul_assoc, ih (Nat.le_of_succ_le hr), Matrix.mul_assoc, hSS', Matrix.mul_assoc]
  have hbobPref_comm_P : ∀ (m : ℕ) (hm : m ≤ n),
      P_ext * bobPref m hm = bobPref m hm * P_ext := by
    intro m; induction m with
    | zero => intro _; simp [bobPref]
    | succ r ih =>
      intro hr
      change P_ext * (bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩) =
        bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩ * P_ext
      rw [← Matrix.mul_assoc, ih (Nat.le_of_succ_le hr), Matrix.mul_assoc, hPS', Matrix.mul_assoc]
  have hpull_pref : ∀ (m : ℕ) (hm : m ≤ n),
      ‖applyOp (swapPrefixRev X_A Z_A m hm ⊗ₖ oneB) ψ' - applyOp (bobPref m hm) ψ'‖ ≤
        c_pull * (m : ℝ) := by
    intro m; induction m with
    | zero => intro _; simp [swapPrefixRev, bobPref, oneB]
    | succ r ih =>
      intro hr
      have h1 : swapPrefixRev X_A Z_A (r + 1) hr ⊗ₖ oneB =
          S ⟨r, hr⟩ * (swapPrefixRev X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) := by
        simp [swapPrefixRev, S, ← mul_kronecker_mul, oneB]
      have h2 : bobPref (r + 1) hr = bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩ := rfl
      rw [h1, h2, applyOp_mul, applyOp_mul]
      calc ‖applyOp (S ⟨r, hr⟩)
                (applyOp (swapPrefixRev X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) ψ') -
              applyOp (bobPref r (Nat.le_of_succ_le hr)) (applyOp (S' ⟨r, hr⟩) ψ')‖
          ≤ ‖applyOp (S ⟨r, hr⟩)
                (applyOp (swapPrefixRev X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) ψ') -
              applyOp (S ⟨r, hr⟩) (applyOp (bobPref r (Nat.le_of_succ_le hr)) ψ')‖ +
            ‖applyOp (S ⟨r, hr⟩) (applyOp (bobPref r (Nat.le_of_succ_le hr)) ψ') -
              applyOp (bobPref r (Nat.le_of_succ_le hr)) (applyOp (S' ⟨r, hr⟩) ψ')‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c_pull * (r : ℝ) + c_pull := by
            refine add_le_add ?_ ?_
            · rw [norm_applyOp_sub_eq_of_isometry (hS_refl ⟨r, hr⟩).conjTranspose_mul_self]
              exact ih (Nat.le_of_succ_le hr)
            · rw [← applyOp_mul, hbobPref_comm_S, applyOp_mul,
                norm_applyOp_sub_eq_of_isometry (hbobPref_unit r (Nat.le_of_succ_le hr))]
              exact hpull ⟨r, hr⟩
        _ = c_pull * ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  have hunwind : ∀ (m : ℕ) (hm : m ≤ n), m ≤ k →
      ‖applyOp ((swapPrefix X_A Z_A m hm ⊗ₖ oneB) * P_ext * bobPref m hm) ψ' -
          applyOp P_ext ψ'‖ ≤ (c_pull + c_comm) * (m : ℝ) := by
    intro m; induction m with
    | zero =>
      intro _ _
      simp [swapPrefix, bobPref, oneB]
    | succ r ih =>
      intro hr hrm
      have hpre : swapPrefix X_A Z_A (r + 1) hr ⊗ₖ oneB =
          (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) * S ⟨r, hr⟩ := by
        simp [swapPrefix, S, ← mul_kronecker_mul, oneB]
      have hbob : bobPref (r + 1) hr = bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩ := rfl
      have hU_unit : (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB)ᴴ *
          (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) = 1 := by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, swapPrefix_conjTranspose hXA hZA hantiA,
          swapPrefixRev_mul hXA hZA hantiA, conjTranspose_one, Matrix.one_mul, one_kronecker_one]
      let W := (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) *
        bobPref r (Nat.le_of_succ_le hr)
      have hW_unit : Wᴴ * W = 1 := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (swapPrefix _ _ _ _ ⊗ₖ oneB)ᴴ,
          hU_unit, Matrix.one_mul, hbobPref_unit]
      have hstep1 :
          applyOp ((swapPrefix X_A Z_A (r + 1) hr ⊗ₖ oneB) * P_ext * bobPref (r + 1) hr) ψ' =
            applyOp (W * S ⟨r, hr⟩ * P_ext) (applyOp (S' ⟨r, hr⟩) ψ') := by
        rw [hpre, hbob, ← applyOp_mul]
        congr 1
        calc (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) * S ⟨r, hr⟩ * P_ext *
                (bobPref r (Nat.le_of_succ_le hr) * S' ⟨r, hr⟩)
            = (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) * S ⟨r, hr⟩ *
                (P_ext * bobPref r (Nat.le_of_succ_le hr)) * S' ⟨r, hr⟩ := by
              simp only [Matrix.mul_assoc]
          _ = (swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) *
                (S ⟨r, hr⟩ * bobPref r (Nat.le_of_succ_le hr)) * P_ext * S' ⟨r, hr⟩ := by
              rw [hbobPref_comm_P]; simp only [Matrix.mul_assoc]
          _ = W * S ⟨r, hr⟩ * P_ext * S' ⟨r, hr⟩ := by
              rw [hbobPref_comm_S]; simp only [W, Matrix.mul_assoc]
      have hstep2 :
          applyOp ((swapPrefix X_A Z_A r (Nat.le_of_succ_le hr) ⊗ₖ oneB) * P_ext *
              bobPref r (Nat.le_of_succ_le hr)) ψ' =
            applyOp (W * P_ext) ψ' := by
        congr 1
        rw [Matrix.mul_assoc, hbobPref_comm_P, ← Matrix.mul_assoc]
      have hcomm_r :
          ‖applyOp (S ⟨r, hr⟩ * P_ext * S ⟨r, hr⟩) ψ' - applyOp P_ext ψ'‖ ≤ c_comm := by
        have h1 := hcomm ⟨r, hr⟩ (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hrm)
        have heq : commutator (aliceSwapOp X_A Z_A ⟨r, hr⟩)
              (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ oneB =
            S ⟨r, hr⟩ * P_ext - P_ext * S ⟨r, hr⟩ := by
          simp [commutator_eq, sub_kronecker, S, P_ext, ← mul_kronecker_mul, oneB]
        rw [heq, applyOp_sub] at h1
        rw [← norm_applyOp_reflection (hS_refl ⟨r, hr⟩), applyOp_map_sub, ← applyOp_mul,
          ← applyOp_mul, ← Matrix.mul_assoc (S ⟨r, hr⟩) (S ⟨r, hr⟩),
          (hS_refl ⟨r, hr⟩).mul_self, Matrix.one_mul, ← Matrix.mul_assoc, norm_sub_rev] at h1
        exact h1
      calc ‖applyOp ((swapPrefix X_A Z_A (r + 1) hr ⊗ₖ oneB) * P_ext * bobPref (r + 1) hr) ψ' -
              applyOp P_ext ψ'‖
          ≤ ‖applyOp (W * S ⟨r, hr⟩ * P_ext) (applyOp (S' ⟨r, hr⟩) ψ') -
              applyOp (W * S ⟨r, hr⟩ * P_ext) (applyOp (S ⟨r, hr⟩) ψ')‖ +
            ‖applyOp (W * S ⟨r, hr⟩ * P_ext) (applyOp (S ⟨r, hr⟩) ψ') -
              applyOp (W * P_ext) ψ'‖ +
            ‖applyOp (W * P_ext) ψ' - applyOp P_ext ψ'‖ := by
            rw [hstep1]
            exact le_trans (norm_sub_le_norm_sub_add_norm_sub _ (applyOp (W * P_ext) ψ') _)
              (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
        _ ≤ c_pull + c_comm + (c_pull + c_comm) * (r : ℝ) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · have hWSP : (W * S ⟨r, hr⟩ * P_ext)ᴴ * (W * S ⟨r, hr⟩ * P_ext) = 1 := by
                calc (W * S ⟨r, hr⟩ * P_ext)ᴴ * (W * S ⟨r, hr⟩ * P_ext)
                    = P_extᴴ * (((S ⟨r, hr⟩)ᴴ * ((Wᴴ * W) * S ⟨r, hr⟩)) * P_ext) := by
                      simp only [conjTranspose_mul, Matrix.mul_assoc]
                  _ = 1 := by
                      rw [hW_unit, Matrix.one_mul, (hS_refl ⟨r, hr⟩).conjTranspose_mul_self,
                        Matrix.one_mul, hP_refl.conjTranspose_mul_self]
              rw [norm_applyOp_sub_eq_of_isometry hWSP, norm_sub_rev]
              exact hpull ⟨r, hr⟩
            · rw [← applyOp_mul, show W * S ⟨r, hr⟩ * P_ext * S ⟨r, hr⟩ =
                W * (S ⟨r, hr⟩ * P_ext * S ⟨r, hr⟩) by simp only [Matrix.mul_assoc],
                applyOp_mul W, applyOp_mul W, norm_applyOp_sub_eq_of_isometry hW_unit]
              exact hcomm_r
            · rw [← hstep2]
              exact ih (Nat.le_of_succ_le hr) (Nat.le_of_succ_le hrm)
        _ = (c_pull + c_comm) * ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  have hUP_unit : ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext)ᴴ *
      ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext) = 1 := by
    have hU : (swapPrefix X_A Z_A k hk ⊗ₖ oneB)ᴴ * (swapPrefix X_A Z_A k hk ⊗ₖ oneB) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, swapPrefix_conjTranspose hXA hZA hantiA,
        swapPrefixRev_mul hXA hZA hantiA, conjTranspose_one, Matrix.one_mul, one_kronecker_one]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (swapPrefix _ _ _ _ ⊗ₖ oneB)ᴴ,
      hU, Matrix.one_mul, hP_refl.conjTranspose_mul_self]
  have hL :
      applyOp ((swapPrefix X_A Z_A k hk *
          (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
          swapPrefixRev X_A Z_A k hk) ⊗ₖ oneB) ψ' =
        applyOp ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext)
          (applyOp (swapPrefixRev X_A Z_A k hk ⊗ₖ oneB) ψ') := by
    rw [← applyOp_mul]
    congr 1
    simp only [P_ext, ← mul_kronecker_mul, oneB, Matrix.mul_one]
  change ‖applyOp _ ψ' - applyOp P_ext ψ'‖ ≤ _
  rw [hL]
  calc ‖applyOp ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext)
            (applyOp (swapPrefixRev X_A Z_A k hk ⊗ₖ oneB) ψ') -
          applyOp P_ext ψ'‖
      ≤ ‖applyOp ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext)
            (applyOp (swapPrefixRev X_A Z_A k hk ⊗ₖ oneB) ψ') -
          applyOp ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext)
            (applyOp (bobPref k hk) ψ')‖ +
        ‖applyOp ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext * bobPref k hk) ψ' -
          applyOp P_ext ψ'‖ := by
        rw [applyOp_mul ((swapPrefix X_A Z_A k hk ⊗ₖ oneB) * P_ext) (bobPref k hk)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ c_pull * (k : ℝ) + (c_pull + c_comm) * (k : ℝ) := by
        refine add_le_add ?_ (hunwind k hk le_rfl)
        rw [norm_applyOp_sub_eq_of_isometry hUP_unit]
        exact hpull_pref k hk
    _ = (2 * c_pull + c_comm) * (k : ℝ) := by ring

/-- Symmetry reindex swapping Alice's and Bob's registers in `extendedPsiState`. -/
private theorem extendedPsiState_swap {ιA ιB : Type*} (n : ℕ) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    reindexVec (Equiv.prodComm (ιA × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)))
        (extendedPsiState n θ ψ) =
      extendedPsiState n θ (reindexVec (Equiv.prodComm ιA ιB) ψ) := by
  ext ⟨⟨b, b'⟩, ⟨a, a'⟩⟩
  simp [reindexVec_apply, extendedPsiState_apply]
  ring

/-- **Theorem 2.1**: given `n` pairs of anticommuting
reflections `(X_j, Z_j)` on `H_A` and `H_B` satisfying `‖[P_i, Q_j]_D |ψ⟩‖ ≤ ε` (`i ≠ j`) and
`‖((P_j)_A ⊗ (P_j)_B) |ψ⟩ - |ψ⟩‖ ≤ ε`, there exist reflections `X'_j, Z'_j` on
`H_D ⊗ (ℂ²)^{⊗ 2n}_{D'}` (`D ∈ {A, B}`) satisfying `{X'_j, Z'_j} = 0`, `[P'_i, Q'_j] = 0` (`i ≠ j`),
`‖(P'_j - P_j ⊗ 1) |ψ'⟩‖ ≤ 7 n ε`, and Eq. `(\ref{e:eprccl})`:
`‖((P'_j)_{AA'} ⊗ (P'_j)_{BB'}) |ψ'⟩ - |ψ'⟩‖ ≤ 15 n ε`. -/
theorem epr_stabilizers_from_math {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (X_A Z_A : Fin n → Matrix ιA ιA ℂ) (X_B Z_B : Fin n → Matrix ιB ιB ℂ)
    (hXA : ∀ j, IsReflection (X_A j)) (hZA : ∀ j, IsReflection (Z_A j))
    (hXB : ∀ j, IsReflection (X_B j)) (hZB : ∀ j, IsReflection (Z_B j))
    (hantiA : ∀ j, anticommutator (X_A j) (Z_A j) = 0)
    (hantiB : ∀ j, anticommutator (X_B j) (Z_B j) = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcommA_XX : ∀ i j, i ≠ j →
      ‖applyOp (commutator (X_A i) (X_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_XZ : ∀ i j, i ≠ j →
      ‖applyOp (commutator (X_A i) (Z_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_ZX : ∀ i j, i ≠ j →
      ‖applyOp (commutator (Z_A i) (X_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_ZZ : ∀ i j, i ≠ j →
      ‖applyOp (commutator (Z_A i) (Z_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommB_XX : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (X_B i) (X_B j)) ψ‖ ≤ ε)
    (hcommB_XZ : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (X_B i) (Z_B j)) ψ‖ ≤ ε)
    (hcommB_ZX : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (Z_B i) (X_B j)) ψ‖ ≤ ε)
    (hcommB_ZZ : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (Z_B i) (Z_B j)) ψ‖ ≤ ε)
    (hstabX : ∀ j, ‖applyOp (X_A j ⊗ₖ X_B j) ψ - ψ‖ ≤ ε)
    (hstabZ : ∀ j, ‖applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ‖ ≤ ε) :
    ∃ (X_A' Z_A' : Fin n → Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ)
      (X_B' Z_B' : Fin n → Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ),
      (∀ j, IsReflection (X_A' j) ∧ IsReflection (Z_A' j) ∧
        IsReflection (X_B' j) ∧ IsReflection (Z_B' j)) ∧
      (∀ j, anticommutator (X_A' j) (Z_A' j) = 0 ∧ anticommutator (X_B' j) (Z_B' j) = 0) ∧
      (∀ i j, i ≠ j →
        commutator (X_A' i) (X_A' j) = 0 ∧ commutator (X_A' i) (Z_A' j) = 0 ∧
        commutator (Z_A' i) (Z_A' j) = 0 ∧
        commutator (X_B' i) (X_B' j) = 0 ∧ commutator (X_B' i) (Z_B' j) = 0 ∧
        commutator (Z_B' i) (Z_B' j) = 0) ∧
      (∀ j,
        ‖applyOp ((X_A' j - X_A j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedEPRState n ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
        ‖applyOp ((Z_A' j - Z_A j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedEPRState n ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (X_B' j - X_B j ⊗ₖ 1)) (extendedEPRState n ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (Z_B' j - Z_B j ⊗ₖ 1)) (extendedEPRState n ψ)‖ ≤ 7 * (n : ℝ) * ε) ∧
      (∀ j,
        ‖applyOp (X_A' j ⊗ₖ X_B' j) (extendedEPRState n ψ) - extendedEPRState n ψ‖ ≤
          15 * (n : ℝ) * ε ∧
        ‖applyOp (Z_A' j ⊗ₖ Z_B' j) (extendedEPRState n ψ) - extendedEPRState n ψ‖ ≤
          15 * (n : ℝ) * ε) := by
  have _ := hψ
  let X_A' := separatedOp X_A Z_A X_A
  let Z_A' := separatedOp X_A Z_A Z_A
  let X_B' := separatedOp X_B Z_B X_B
  let Z_B' := separatedOp X_B Z_B Z_B
  let ψ' := extendedEPRState n ψ
  have hApprox_Alice : ∀ (P : Fin n → Matrix ιA ιA ℂ) (hP : ∀ j, IsReflection (P j))
      (hcommX : ∀ i j, i ≠ j →
        ‖applyOp (commutator (X_A i) (P j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
      (hcommZ : ∀ i j, i ≠ j →
        ‖applyOp (commutator (Z_A i) (P j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε) (j : Fin n),
      ‖applyOp ((separatedOp X_A Z_A P j - P j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤
        7 * (n : ℝ) * ε := by
    intro P hP hcommX hcommZ j
    rw [sub_kronecker, applyOp_sub]
    have h := swapPrefix_conj_approx (Real.pi / 4) hXA hZA hantiA hXB hZB hantiB (hP j)
      (c_pull := 2 * ε) (c_comm := 3 * ε) j.1 (Nat.le_of_lt j.2)
      (fun i => by rw [← extendedEPRState_eq]; exact
        pull_swap_from_alice_to_bob hXA hZA hXB hZB hantiB hstabX hstabZ i)
      (fun i hi => pauli_swap_commute_on_different_qubits (Real.pi / 4) hXA hZB (hP j) i
        (hcommX i j (by intro heq; subst heq; omega))
        (hcommZ i j (by intro heq; subst heq; omega))
        (hstabZ i))
    have hjle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt j.2
    have hbound : (2 * (2 * ε) + 3 * ε) * (j.1 : ℝ) ≤ 7 * (n : ℝ) * ε := by nlinarith
    rw [show ψ' = extendedPsiState n (Real.pi / 4) ψ from extendedEPRState_eq n ψ]
    exact le_trans h hbound
  let eAB := Equiv.prodComm ιA ιB
  let eExt := Equiv.prodComm (ιA × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool))
  let ψ_sw := reindexVec eAB ψ
  have hstabX_sw (j : Fin n) : ‖applyOp (X_B j ⊗ₖ X_A j) ψ_sw - ψ_sw‖ ≤ ε := by
    have h1 := hstabX j
    rw [← norm_reindexVec eAB, reindexVec_sub] at h1
    have hre : reindexVec eAB (applyOp (X_A j ⊗ₖ X_B j) ψ) =
        applyOp (X_B j ⊗ₖ X_A j) ψ_sw := by
      ext ⟨b, a⟩
      simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        kroneckerMap_apply, eAB, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, ψ_sw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
      ring
    rwa [hre] at h1
  have hstabZ_sw (j : Fin n) : ‖applyOp (Z_B j ⊗ₖ Z_A j) ψ_sw - ψ_sw‖ ≤ ε := by
    have h1 := hstabZ j
    rw [← norm_reindexVec eAB, reindexVec_sub] at h1
    have hre : reindexVec eAB (applyOp (Z_A j ⊗ₖ Z_B j) ψ) =
        applyOp (Z_B j ⊗ₖ Z_A j) ψ_sw := by
      ext ⟨b, a⟩
      simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        kroneckerMap_apply, eAB, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, ψ_sw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
      ring
    rwa [hre] at h1
  have hcomm_sw : ∀ (M : Matrix ιB ιB ℂ),
      ‖applyOp (M ⊗ₖ (1 : Matrix ιA ιA ℂ)) ψ_sw‖ = ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ M) ψ‖ := by
    intro M
    rw [← norm_reindexVec eAB (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ M) ψ)]
    congr 1
    ext ⟨b, a⟩
    simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, eAB, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, ψ_sw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
    ring
  have hApprox_Bob : ∀ (P : Fin n → Matrix ιB ιB ℂ) (hP : ∀ j, IsReflection (P j))
      (hcommX : ∀ i j, i ≠ j →
        ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (X_B i) (P j)) ψ‖ ≤ ε)
      (hcommZ : ∀ i j, i ≠ j →
        ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (Z_B i) (P j)) ψ‖ ≤ ε) (j : Fin n),
      ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (separatedOp X_B Z_B P j - P j ⊗ₖ 1)) ψ'‖ ≤ 7 * (n : ℝ) * ε := by
    intro P hP hcommX hcommZ j
    have hre : ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ
          (separatedOp X_B Z_B P j - P j ⊗ₖ 1)) ψ'‖ =
        ‖applyOp ((separatedOp X_B Z_B P j - P j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιA × (Fin n → Bool × Bool)) _ ℂ)) (extendedEPRState n ψ_sw)‖ := by
      rw [← norm_reindexVec eExt]
      congr 1
      rw [show extendedEPRState n ψ_sw = reindexVec eExt ψ' by
        dsimp only [ψ']
        rw [extendedEPRState_eq, extendedEPRState_eq]
        exact (extendedPsiState_swap n (Real.pi / 4) ψ).symm]
      ext ⟨b, a⟩
      simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
      simp only [kroneckerMap_apply, eExt, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
      ring
    rw [hre, sub_kronecker, applyOp_sub, extendedEPRState_eq]
    have h := swapPrefix_conj_approx (Real.pi / 4) hXB hZB hantiB hXA hZA hantiA (hP j)
      (c_pull := 2 * ε) (c_comm := 3 * ε) j.1 (Nat.le_of_lt j.2)
      (fun i => by rw [← extendedEPRState_eq]; exact
        pull_swap_from_alice_to_bob hXB hZB hXA hZA hantiA hstabX_sw hstabZ_sw i)
      (fun i hi => pauli_swap_commute_on_different_qubits (Real.pi / 4) hXB hZA (hP j) i
        (by rw [hcomm_sw]; exact hcommX i j (by intro heq; subst heq; omega))
        (by rw [hcomm_sw]; exact hcommZ i j (by intro heq; subst heq; omega))
        (hstabZ_sw i))
    have hjle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt j.2
    have hbound : (2 * (2 * ε) + 3 * ε) * (j.1 : ℝ) ≤ 7 * (n : ℝ) * ε := by nlinarith
    exact le_trans h hbound
  have hAX := hApprox_Alice X_A hXA hcommA_XX hcommA_ZX
  have hAZ := hApprox_Alice Z_A hZA hcommA_XZ hcommA_ZZ
  have hBX := hApprox_Bob X_B hXB hcommB_XX hcommB_ZX
  have hBZ := hApprox_Bob Z_B hZB hcommB_XZ hcommB_ZZ
  have hstab_sep : ∀ (P_A : Fin n → Matrix ιA ιA ℂ) (P_B : Fin n → Matrix ιB ιB ℂ)
      (hPA : ∀ j, IsReflection (P_A j)) (hPB : ∀ j, IsReflection (P_B j))
      (hA_ap : ∀ j,
        ‖applyOp ((separatedOp X_A Z_A P_A j - P_A j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤
          7 * (n : ℝ) * ε)
      (hB_ap : ∀ j,
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (separatedOp X_B Z_B P_B j - P_B j ⊗ₖ 1)) ψ'‖ ≤ 7 * (n : ℝ) * ε)
      (hstab : ∀ j, ‖applyOp (P_A j ⊗ₖ P_B j) ψ - ψ‖ ≤ ε) (j : Fin n),
      ‖applyOp (separatedOp X_A Z_A P_A j ⊗ₖ separatedOp X_B Z_B P_B j) ψ' - ψ'‖ ≤
        15 * (n : ℝ) * ε := by
    intro P_A P_B hPA hPB hA_ap hB_ap hstab j
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
    set PA' := separatedOp X_A Z_A P_A j
    set PB' := separatedOp X_B Z_B P_B j
    set PA0 := P_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)
    set PB0 := P_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)
    have h1 : ‖applyOp (PA' ⊗ₖ PB') ψ' - applyOp (PA' ⊗ₖ PB0) ψ'‖ ≤ 7 * (n : ℝ) * ε := by
      rw [← applyOp_sub, ← kronecker_sub,
        show PA' ⊗ₖ (PB' - PB0) = (PA' ⊗ₖ 1) * (1 ⊗ₖ (PB' - PB0)) by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
        applyOp_mul,
        norm_applyOp_reflection
          ((separatedOp_isReflection hXA hZA hantiA hPA j).kronecker IsReflection.one)]
      exact hB_ap j
    have h2 : ‖applyOp (PA' ⊗ₖ PB0) ψ' - applyOp (PA0 ⊗ₖ PB0) ψ'‖ ≤ 7 * (n : ℝ) * ε := by
      rw [← applyOp_sub, ← sub_kronecker,
        show (PA' - PA0) ⊗ₖ PB0 = (1 ⊗ₖ PB0) * ((PA' - PA0) ⊗ₖ 1) by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
        applyOp_mul,
        norm_applyOp_reflection (IsReflection.one.kronecker ((hPB j).kronecker IsReflection.one))]
      exact hA_ap j
    have h3 : ‖applyOp (PA0 ⊗ₖ PB0) ψ' - ψ'‖ ≤ ε := by
      have hrew : applyOp (PA0 ⊗ₖ PB0) ψ' - ψ' =
          extendedEPRState n (applyOp (P_A j ⊗ₖ P_B j) ψ - ψ) := by
        ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
        simp only [PiLp.sub_apply, ψ', extendedEPRState_eq, PA0, PB0,
          applyOp_kronecker_extendedPsiState, applyOp_one, extendedPsiState_apply, sub_mul]
      rw [hrew, extendedEPRState_eq, norm_extendedPsiState]
      exact hstab j
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (applyOp (PA0 ⊗ₖ PB0) ψ') _) ?_
    refine le_trans (add_le_add
      (norm_sub_le_norm_sub_add_norm_sub _ (applyOp (PA' ⊗ₖ PB0) ψ') _) le_rfl) ?_
    nlinarith
  refine ⟨X_A', Z_A', X_B', Z_B', ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨separatedOp_isReflection hXA hZA hantiA hXA j,
      separatedOp_isReflection hXA hZA hantiA hZA j,
      separatedOp_isReflection hXB hZB hantiB hXB j,
      separatedOp_isReflection hXB hZB hantiB hZB j⟩
  · intro j
    exact ⟨separatedOp_anticommute hXA hZA hantiA j, separatedOp_anticommute hXB hZB hantiB j⟩
  · intro i j hij
    have hAXs : ∀ k, ∃ M : Matrix Bool Bool ℂ,
        aliceSwapOp X_A Z_A k * (X_A k ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitLeftOp n k M) * aliceSwapOp X_A Z_A k :=
      fun k => ⟨pauliX, aliceSwapOp_mul_X hXA hZA hantiA k⟩
    have hAZs : ∀ k, ∃ M : Matrix Bool Bool ℂ,
        aliceSwapOp X_A Z_A k * (Z_A k ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitLeftOp n k M) * aliceSwapOp X_A Z_A k :=
      fun k => ⟨pauliZ, aliceSwapOp_mul_Z hXA hZA hantiA k⟩
    have hBXs : ∀ k, ∃ M : Matrix Bool Bool ℂ,
        aliceSwapOp X_B Z_B k * (X_B k ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
          ((1 : Matrix ιB ιB ℂ) ⊗ₖ pairQubitLeftOp n k M) * aliceSwapOp X_B Z_B k :=
      fun k => ⟨pauliX, aliceSwapOp_mul_X hXB hZB hantiB k⟩
    have hBZs : ∀ k, ∃ M : Matrix Bool Bool ℂ,
        aliceSwapOp X_B Z_B k * (Z_B k ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
          ((1 : Matrix ιB ιB ℂ) ⊗ₖ pairQubitLeftOp n k M) * aliceSwapOp X_B Z_B k :=
      fun k => ⟨pauliZ, aliceSwapOp_mul_Z hXB hZB hantiB k⟩
    exact ⟨separatedOp_commute hXA hZA hantiA hAXs hAXs hij,
      separatedOp_commute hXA hZA hantiA hAXs hAZs hij,
      separatedOp_commute hXA hZA hantiA hAZs hAZs hij,
      separatedOp_commute hXB hZB hantiB hBXs hBXs hij,
      separatedOp_commute hXB hZB hantiB hBXs hBZs hij,
      separatedOp_commute hXB hZB hantiB hBZs hBZs hij⟩
  · intro j; exact ⟨hAX j, hAZ j, hBX j, hBZ j⟩
  · intro j
    exact ⟨hstab_sep X_A X_B hXA hXB hAX hBX hstabX j,
      hstab_sep Z_A Z_B hZA hZB hAZ hBZ hstabZ j⟩

/-! ### Corollary 2.2 (`t:EPRpairsfromstabilizers`) -/

/-- **Corollary 2.2**: under the assumptions of Theorem 2.1,
there exist unitaries `U_D : H_D ⊗ (ℂ²)^{⊗ 2n}_{D'} → (ℂ²)^{⊗ n}_D ⊗ Ĥ_D` (`D ∈ {A, B}`) and a
unit state `|extra⟩ ∈ Ĥ_A ⊗ Ĥ_B` such that `(U_A ⊗ U_B) |ψ'⟩` is `O(n^{3/2} ε)`-close to
`|EPR⟩^{⊗ n}_{AB} ⊗ |extra⟩`, and `U_D (P_j ⊗ 1) U_D†` is `O(n^{3/2} ε)`-close to
`σ^p_j ⊗ 1_{Ĥ_D}` on `|EPR⟩^{⊗ n}_{AB} ⊗ |extra⟩` for `P ∈ {X, Z}` and `j ∈ [n]`. -/
theorem epr_pairs_from_stabilizers {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (X_A Z_A : Fin n → Matrix ιA ιA ℂ) (X_B Z_B : Fin n → Matrix ιB ιB ℂ)
    (hXA : ∀ j, IsReflection (X_A j)) (hZA : ∀ j, IsReflection (Z_A j))
    (hXB : ∀ j, IsReflection (X_B j)) (hZB : ∀ j, IsReflection (Z_B j))
    (hantiA : ∀ j, anticommutator (X_A j) (Z_A j) = 0)
    (hantiB : ∀ j, anticommutator (X_B j) (Z_B j) = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcommA_XX : ∀ i j, i ≠ j →
      ‖applyOp (commutator (X_A i) (X_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_XZ : ∀ i j, i ≠ j →
      ‖applyOp (commutator (X_A i) (Z_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_ZX : ∀ i j, i ≠ j →
      ‖applyOp (commutator (Z_A i) (X_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_ZZ : ∀ i j, i ≠ j →
      ‖applyOp (commutator (Z_A i) (Z_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommB_XX : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (X_B i) (X_B j)) ψ‖ ≤ ε)
    (hcommB_XZ : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (X_B i) (Z_B j)) ψ‖ ≤ ε)
    (hcommB_ZX : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (Z_B i) (X_B j)) ψ‖ ≤ ε)
    (hcommB_ZZ : ∀ i j, i ≠ j →
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (Z_B i) (Z_B j)) ψ‖ ≤ ε)
    (hstabX : ∀ j, ‖applyOp (X_A j ⊗ₖ X_B j) ψ - ψ‖ ≤ ε)
    (hstabZ : ∀ j, ‖applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ‖ ≤ ε) :
    ∃ (L_A : Finset (ιA × (Fin n → Bool × Bool)))
      (L_B : Finset (ιB × (Fin n → Bool × Bool)))
      (U_A : Matrix ((Fin n → Bool) × L_A) (ιA × (Fin n → Bool × Bool)) ℂ)
      (U_B : Matrix ((Fin n → Bool) × L_B) (ιB × (Fin n → Bool × Bool)) ℂ)
      (extra : EuclideanSpace ℂ (L_A × L_B)),
      U_Aᴴ * U_A = 1 ∧ U_A * U_Aᴴ = 1 ∧ U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1 ∧ ‖extra‖ = 1 ∧
      let target := reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
        (tensorVec (maxEntangled (Fin n → Bool)) extra)
      ‖applyOp (U_A ⊗ₖ U_B) (extendedEPRState n ψ) - target‖ ≤
        22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
      (∀ j,
        ‖applyOp ((U_A * (X_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliX ⊗ₖ 1) ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
          51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
        ‖applyOp ((U_A * (Z_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliZ ⊗ₖ 1) ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
          51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
          (U_B * (X_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliX ⊗ₖ 1)) target‖ ≤
          51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
          (U_B * (Z_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliZ ⊗ₖ 1)) target‖ ≤
          51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε) := by
  obtain ⟨X_A', Z_A', X_B', Z_B', hrefl, hanti', hcomm', happrox, hstab'⟩ :=
    epr_stabilizers_from_math hψ X_A Z_A X_B Z_B hXA hZA hXB hZB hantiA hantiB hε
      hcommA_XX hcommA_XZ hcommA_ZX hcommA_ZZ hcommB_XX hcommB_XZ hcommB_ZX hcommB_ZZ
      hstabX hstabZ
  obtain ⟨L_A, U_A, hUA1, hUA2, hUAX, hUAZ⟩ :=
    exists_unitary_of_pauli_reflections X_A' Z_A'
      (fun j => (hrefl j).1) (fun j => (hrefl j).2.1) (fun j => (hanti' j).1)
      (fun i j hij => (hcomm' i j hij).1)
      (fun i j hij => (hcomm' i j hij).2.2.1)
      (fun i j hij => (hcomm' i j hij).2.1)
  obtain ⟨L_B, U_B, hUB1, hUB2, hUBX, hUBZ⟩ :=
    exists_unitary_of_pauli_reflections X_B' Z_B'
      (fun j => (hrefl j).2.2.1) (fun j => (hrefl j).2.2.2) (fun j => (hanti' j).2)
      (fun i j hij => (hcomm' i j hij).2.2.2.1)
      (fun i j hij => (hcomm' i j hij).2.2.2.2.2)
      (fun i j hij => (hcomm' i j hij).2.2.2.2.1)
  let ψ_rot := applyOp (U_A ⊗ₖ U_B) (extendedEPRState n ψ)
  have hUAB1 : (U_A ⊗ₖ U_B)ᴴ * (U_A ⊗ₖ U_B) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA1, hUB1, one_kronecker_one]
  have hψ_rot : ‖ψ_rot‖ = 1 := by
    rw [norm_applyOp_of_isometry hUAB1, extendedEPRState_eq, norm_extendedPsiState, hψ]
  have hpair (j : Fin n) :
      ∃ φ_j : EuclideanSpace ℂ (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)),
        ‖reindexVec (splitCoordPairEquiv j (L_A × L_B))
            (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot) -
          tensorVec (psiTheta (Real.pi / 4)) φ_j‖ ≤ 15 * (n : ℝ) * ε := by
    classical
    let φ_j_full := reindexVec (splitCoordPairEquiv j (L_A × L_B))
      (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot)
    have hφ_norm : ‖φ_j_full‖ = 1 := by
      rw [norm_reindexVec, norm_reindexVec, hψ_rot]
    have hpauli_pair (M : Matrix Bool Bool ℂ)
        (hM : ‖applyOp ((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
            (qubitOp n j M ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot - ψ_rot‖ ≤ 15 * (n : ℝ) * ε) :
        ‖applyOp ((M ⊗ₖ M) ⊗ₖ
            (1 : Matrix (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)) _ ℂ))
            φ_j_full - φ_j_full‖ ≤ 15 * (n : ℝ) * ε := by
      refine le_trans (le_of_eq ?_) hM
      rw [← norm_reindexVec (pairRegsEquiv n L_A L_B),
        ← norm_reindexVec (splitCoordPairEquiv j (L_A × L_B)),
        reindexVec_sub, reindexVec_sub]
      congr 2
      ext ⟨⟨a, b⟩, ⟨r, ⟨lA, lB⟩⟩⟩
      simp only [φ_j_full, applyOp_apply, reindexVec_apply, mulVec, dotProduct]
      let fA (a' : Bool) : Fin n → Bool := fun k => if hk : k = j then a' else (r ⟨k, hk⟩).1
      let fB (b' : Bool) : Fin n → Bool := fun k => if hk : k = j then b' else (r ⟨k, hk⟩).2
      have hLHS :
          ∑ p : Bool × Bool, ∑ q : ({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B),
              (((M ⊗ₖ M) ⊗ₖ (1 : Matrix _ _ ℂ)) ((a, b), (r, (lA, lB))) (p, q)) *
                (reindexVec (splitCoordPairEquiv j (L_A × L_B))
                  (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot)).ofLp (p, q) =
            ∑ a' : Bool, ∑ b' : Bool, M a a' * M b b' * ψ_rot.ofLp ((fA a', lA), (fB b', lB)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single (r, (lA, lB))]
        · have hidx : (pairRegsEquiv n L_A L_B).symm
              ((splitCoordPairEquiv j (L_A × L_B)).symm ((a', b'), (r, (lA, lB)))) =
              ((fA a', lA), (fB b', lB)) := by
            simp only [splitCoordPairEquiv_symm_apply, pairRegsEquiv_symm_apply]
            refine Prod.ext (Prod.ext (funext fun k => ?_) rfl)
              (Prod.ext (funext fun k => ?_) rfl)
            · simp only [fA]; split_ifs <;> rfl
            · simp only [fB]; split_ifs <;> rfl
          simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, reindexVec_apply, hidx]
        · intro q _ hq
          rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq), mul_zero, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      have hRHS :
          ∑ xA : Fin n → Bool, ∑ lA' : L_A, ∑ xB : Fin n → Bool, ∑ lB' : L_B,
              (((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                (qubitOp n j M ⊗ₖ (1 : Matrix L_B L_B ℂ)))
                ((fA a, lA), (fB b, lB)) ((xA, lA'), (xB, lB'))) *
                ψ_rot.ofLp ((xA, lA'), (xB, lB')) =
            ∑ a' : Bool, ∑ b' : Bool, M a a' * M b b' * ψ_rot.ofLp ((fA a', lA), (fB b', lB)) := by
        have hstepB (xA : Fin n → Bool) (lA' : L_A) :
            ∑ xB : Fin n → Bool, ∑ lB' : L_B,
                (((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                  (qubitOp n j M ⊗ₖ (1 : Matrix L_B L_B ℂ)))
                  ((fA a, lA), (fB b, lB)) ((xA, lA'), (xB, lB'))) *
                  ψ_rot.ofLp ((xA, lA'), (xB, lB')) =
              ∑ b' : Bool, (qubitOp n j M (fA a) xA * (1 : Matrix L_A L_A ℂ) lA lA') *
                M b b' * ψ_rot.ofLp ((xA, lA'), (fB b', lB)) := by
          have hsuppB : ∀ xB : Fin n → Bool, xB ∉ Finset.univ.image fB →
              ∑ lB' : L_B, (((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                  (qubitOp n j M ⊗ₖ (1 : Matrix L_B L_B ℂ)))
                  ((fA a, lA), (fB b, lB)) ((xA, lA'), (xB, lB'))) *
                  ψ_rot.ofLp ((xA, lA'), (xB, lB')) = 0 := by
            intro xB hxB
            have hne : ¬ (∀ k, k ≠ j → fB b k = xB k) := by
              intro h1; apply hxB
              refine Finset.mem_image.mpr ⟨xB j, Finset.mem_univ _, funext fun k => ?_⟩
              by_cases hk : k = j
              · subst hk; simp [fB]
              · have h1k := h1 k hk; simp only [fB, hk, ↓reduceDIte] at h1k ⊢; exact h1k
            refine Finset.sum_eq_zero fun lB' _ => ?_
            simp [kroneckerMap_apply, qubitOp_apply, hne]
          have hfB_inj : Function.Injective fB := fun b₁ b₂ h => by
            have := congrFun h j; simpa [fB] using this
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fB) (Finset.subset_univ _)
            (fun xB _ hxB => hsuppB xB hxB), Finset.sum_image (fun _ _ _ _ h => hfB_inj h)]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single lB]
          · have hkB : ∀ k, k ≠ j → fB b k = fB b' k := fun k hk => by simp [fB, hk]
            simp only [kroneckerMap_apply, qubitOp_apply, ite_eq_left hkB,
              Matrix.one_apply_eq, mul_one, fB, ↓reduceDIte]
          · intro lB' _ hlB'; simp [kroneckerMap_apply, Ne.symm hlB']
          · intro hn; exact absurd (Finset.mem_univ lB) hn
        simp_rw [hstepB]
        have hsuppA : ∀ xA : Fin n → Bool, xA ∉ Finset.univ.image fA →
            ∑ lA' : L_A, ∑ b' : Bool,
                (qubitOp n j M (fA a) xA * (1 : Matrix L_A L_A ℂ) lA lA') *
                  M b b' * ψ_rot.ofLp ((xA, lA'), (fB b', lB)) = 0 := by
          intro xA hxA
          have hne : ¬ (∀ k, k ≠ j → fA a k = xA k) := by
            intro h1; apply hxA
            refine Finset.mem_image.mpr ⟨xA j, Finset.mem_univ _, funext fun k => ?_⟩
            by_cases hk : k = j
            · subst hk; simp [fA]
            · have h1k := h1 k hk; simp only [fA, hk, ↓reduceDIte] at h1k ⊢; exact h1k
          refine Finset.sum_eq_zero fun lA' _ => Finset.sum_eq_zero fun b' _ => ?_
          simp [qubitOp_apply, hne]
        have hfA_inj : Function.Injective fA := fun a₁ a₂ h => by
          have := congrFun h j; simpa [fA] using this
        rw [← Finset.sum_subset (s₁ := Finset.univ.image fA) (Finset.subset_univ _)
          (fun xA _ hxA => hsuppA xA hxA), Finset.sum_image (fun _ _ _ _ h => hfA_inj h)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single lA]
        · refine Finset.sum_congr rfl fun b' _ => ?_
          have hkA : ∀ k, k ≠ j → fA a k = fA a' k := fun k hk => by simp [fA, hk]
          simp only [qubitOp_apply, ite_eq_left hkA, Matrix.one_apply_eq, mul_one,
            fA, ↓reduceDIte]
        · intro lA' _ hlA'
          refine Finset.sum_eq_zero fun b' _ => ?_
          simp [Ne.symm hlA']
        · intro hn; exact absurd (Finset.mem_univ lA) hn
      have h2 : (pairRegsEquiv n L_A L_B).symm
          ((splitCoordPairEquiv j (L_A × L_B)).symm ((a, b), (r, (lA, lB)))) =
          ((fA a, lA), (fB b, lB)) := by
        simp only [splitCoordPairEquiv_symm_apply, pairRegsEquiv_symm_apply]
        refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) (Prod.ext (funext fun k => ?_) rfl)
        · simp only [fA]; split_ifs <;> rfl
        · simp only [fB]; split_ifs <;> rfl
      simp only [reindexVec_apply] at hLHS
      rw [h2, Fintype.sum_prod_type, hLHS, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact hRHS.symm
    have hXrot :
        ‖applyOp ((qubitOp n j pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
            (qubitOp n j pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot - ψ_rot‖ ≤
          15 * (n : ℝ) * ε := by
      rw [← hUAX j, ← hUBX j,
        show (U_A * X_A' j * U_Aᴴ) ⊗ₖ (U_B * X_B' j * U_Bᴴ) =
          (U_A ⊗ₖ U_B) * (X_A' j ⊗ₖ X_B' j) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        ← applyOp_map_sub, norm_applyOp_of_isometry hUAB1]
      exact (hstab' j).1
    have hZrot :
        ‖applyOp ((qubitOp n j pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
            (qubitOp n j pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot - ψ_rot‖ ≤
          15 * (n : ℝ) * ε := by
      rw [← hUAZ j, ← hUBZ j,
        show (U_A * Z_A' j * U_Aᴴ) ⊗ₖ (U_B * Z_B' j * U_Bᴴ) =
          (U_A ⊗ₖ U_B) * (Z_A' j ⊗ₖ Z_B' j) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        ← applyOp_map_sub, norm_applyOp_of_isometry hUAB1]
      exact (hstab' j).2
    obtain ⟨φ', _, hdist⟩ := epr_state_stabilized hφ_norm
      (hpauli_pair pauliX hXrot) (hpauli_pair pauliZ hZrot)
    exact ⟨φ', by rwa [psiTheta_pi_div_four]⟩
  obtain ⟨extra, hextra, hdist⟩ :=
    many_psiTheta_stabilized (Real.pi / 4) hψ_rot (by positivity) hpair
  rw [psiThetaTensorPower_pi_div_four] at hdist
  have h15_bound : Real.sqrt (2 * (n : ℝ)) * (15 * (n : ℝ) * ε) ≤
      22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : Real.sqrt (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hn_nn (by norm_num)]
      norm_num
    have hsqrt2 : Real.sqrt 2 ≤ 22 / 15 := by
      rw [Real.sqrt_le_iff]
      norm_num
    rw [Real.sqrt_mul zero_le_two]
    calc Real.sqrt 2 * Real.sqrt (n : ℝ) * (15 * (n : ℝ) * ε)
        = (15 * Real.sqrt 2) * (Real.sqrt (n : ℝ) * (n : ℝ)) * ε := by ring
      _ = (15 * Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by rw [hpow]
      _ ≤ 22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
          have h1 : 15 * Real.sqrt 2 ≤ 22 := by linarith
          have h2 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * ε := by positivity
          nlinarith
  have hdist22 :
      ‖ψ_rot - reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
        (tensorVec (maxEntangled (Fin n → Bool)) extra)‖ ≤ 22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε :=
    le_trans hdist h15_bound
  let target := reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
    (tensorVec (maxEntangled (Fin n → Bool)) extra)
  have hop_A : ∀ (P : Fin n → Matrix ιA ιA ℂ)
      (P' : Fin n → Matrix (ιA × (Fin n → Bool × Bool)) _ ℂ)
      (Q : Matrix Bool Bool ℂ) (hP : ∀ j, IsReflection (P j)) (hQ : IsReflection Q)
      (hconj : ∀ j, U_A * P' j * U_Aᴴ = qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ))
      (hap : ∀ j,
        ‖applyOp ((P' j - P j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedEPRState n ψ)‖ ≤ 7 * (n : ℝ) * ε)
      (j : Fin n),
      ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ - qubitOp n j Q ⊗ₖ 1) ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
        51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
    intro P P' Q hP hQ hconj hap j
    classical
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      simpa using h1
    have hR1 := (((hP j).kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).conj_unitary
      hUA1 hUA2).kronecker (IsReflection.one (ι := (Fin n → Bool) × L_B))
    have hR2 := ((qubitOp_isReflection j hQ).kronecker (IsReflection.one (ι := L_A))).kronecker
      (IsReflection.one (ι := (Fin n → Bool) × L_B))
    let I_B : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ := 1
    have hstep1 :
        ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
          applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot‖ ≤
          22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR1, norm_sub_rev]
      exact hdist22
    have hstep2 :
        ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot -
          applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot‖ ≤
          7 * (n : ℝ) * ε := by
      rw [← hconj j, ← applyOp_sub, ← sub_kronecker,
        show (U_A * (P j ⊗ₖ 1) * U_Aᴴ - U_A * P' j * U_Aᴴ) ⊗ₖ I_B =
          (U_A ⊗ₖ U_B) * (((P j ⊗ₖ 1 - P' j) ⊗ₖ 1)) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUB2],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        norm_applyOp_of_isometry hUAB1,
        show ((P j ⊗ₖ 1 - P' j) ⊗ₖ (1 : Matrix (ιB × (Fin n → Bool × Bool)) _ ℂ)) =
          -((P' j - P j ⊗ₖ 1) ⊗ₖ 1) by rw [← neg_kronecker, neg_sub],
        applyOp_neg, norm_neg]
      exact hap j
    have hstep3 :
        ‖applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot -
          applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) target‖ ≤
          22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR2]
      exact hdist22
    rw [sub_kronecker, applyOp_sub]
    calc ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
            applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) target‖
        ≤ ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
            applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot‖ +
          ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot -
            applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot‖ +
          ‖applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot -
            applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) target‖ := by
          exact le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
      _ ≤ 51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by nlinarith
  have hop_B : ∀ (P : Fin n → Matrix ιB ιB ℂ)
      (P' : Fin n → Matrix (ιB × (Fin n → Bool × Bool)) _ ℂ)
      (Q : Matrix Bool Bool ℂ) (hP : ∀ j, IsReflection (P j)) (hQ : IsReflection Q)
      (hconj : ∀ j, U_B * P' j * U_Bᴴ = qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))
      (hap : ∀ j,
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (P' j - P j ⊗ₖ 1)) (extendedEPRState n ψ)‖ ≤ 7 * (n : ℝ) * ε)
      (j : Fin n),
      ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
        (U_B * (P j ⊗ₖ 1) * U_Bᴴ - qubitOp n j Q ⊗ₖ 1)) target‖ ≤
        51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
    intro P P' Q hP hQ hconj hap j
    classical
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      simpa using h1
    have hR1 := (IsReflection.one (ι := (Fin n → Bool) × L_A)).kronecker
      (((hP j).kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).conj_unitary hUB1 hUB2)
    have hR2 := (IsReflection.one (ι := (Fin n → Bool) × L_A)).kronecker
      ((qubitOp_isReflection j hQ).kronecker (IsReflection.one (ι := L_B)))
    let I_A : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ := 1
    have hstep1 :
        ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) target -
          applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot‖ ≤
          22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR1, norm_sub_rev]
      exact hdist22
    have hstep2 :
        ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot -
          applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot‖ ≤
          7 * (n : ℝ) * ε := by
      rw [← hconj j, ← applyOp_sub, ← kronecker_sub,
        show I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ - U_B * P' j * U_Bᴴ) =
          (U_A ⊗ₖ U_B) * (1 ⊗ₖ (P j ⊗ₖ 1 - P' j)) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUA2],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        norm_applyOp_of_isometry hUAB1,
        show ((1 : Matrix (ιA × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ (P j ⊗ₖ 1 - P' j)) =
          -(1 ⊗ₖ (P' j - P j ⊗ₖ 1)) by rw [← kronecker_neg, neg_sub],
        applyOp_neg, norm_neg]
      exact hap j
    have hstep3 :
        ‖applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot -
          applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) target‖ ≤
          22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR2]
      exact hdist22
    rw [kronecker_sub, applyOp_sub]
    calc ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) target -
            applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) target‖
        ≤ ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) target -
            applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot‖ +
          ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot -
            applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot‖ +
          ‖applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot -
            applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) target‖ := by
          exact le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
      _ ≤ 51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by nlinarith
  refine ⟨L_A, L_B, U_A, U_B, extra, hUA1, hUA2, hUB1, hUB2, hextra, hdist22, fun j => ?_⟩
  exact ⟨hop_A X_A X_A' pauliX hXA pauliX_isReflection hUAX (fun k => (happrox k).1) j,
    hop_A Z_A Z_A' pauliZ hZA pauliZ_isReflection hUAZ (fun k => (happrox k).2.1) j,
    hop_B X_B X_B' pauliX hXB pauliX_isReflection hUBX (fun k => (happrox k).2.2.1) j,
    hop_B Z_B Z_B' pauliZ hZB pauliZ_isReflection hUBZ (fun k => (happrox k).2.2.2) j⟩

end Papers.arxiv_1610_00771
