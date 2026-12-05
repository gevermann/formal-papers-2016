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

public import Papers.arxiv_1610_00771.AppendixPsiClaims

/-!
# Appendix A.1 (Part 2): Separating `n` Copies of `|ψ_θ⟩` (Theorem A.1 & Corollary A.3)

Formalizes the multi-qubit separation results of Appendix A.1 of
Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`), proved unconditionally under standard Lean
axioms:

* **Repaired Theorem A.1** (`\label{t:psifrommath}`, L704–735): establishes the true
  `|ψ_θ⟩`-stabilizer relations (A.2)–(A.3) for separated observables `X'_j, Z'_j`.
* **Corollary A.3** (`\label{c:psifrommath}`, L753–761): extracts `n` copies of `|ψ_θ⟩` and
  local Pauli operators up to `O(n^{3/2} ε)`.

## Main results

* `Papers.arxiv_1610_00771.psi_from_math`: repaired **Theorem A.1**.
* `Papers.arxiv_1610_00771.psi_pairs_from_stabilizers`: **Corollary A.3**.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker

private theorem reindexVec_smul {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    reindexVec e (c • v) = c • reindexVec e v := by
  ext k; simp [reindexVec_apply]

private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

private theorem kronecker_neg {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

private theorem qubitOp_add (n : ℕ) (j : Fin n) (A B : Matrix Bool Bool ℂ) :
    qubitOp n j (A + B) = qubitOp n j A + qubitOp n j B := by
  ext x y; simp only [qubitOp_apply, Matrix.add_apply]; split_ifs <;> simp

private theorem qubitOp_sub (n : ℕ) (j : Fin n) (A B : Matrix Bool Bool ℂ) :
    qubitOp n j (A - B) = qubitOp n j A - qubitOp n j B := by
  ext x y; simp only [qubitOp_apply, Matrix.sub_apply]; split_ifs <;> simp

private theorem sub_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

/-- **Repaired Theorem A.1** (`\label{t:psifrommath}`, Appendix A.1, L704–735):
under assumptions (A.1)–(A.4) for any `θ : ℝ`, there exist reflections `X'_j, Z'_j` on
`H_D ⊗ (ℂ²)^{⊗ 2n}_{D'}` (`D ∈ {A, B}`) with exact single-qubit anticommutation, exact
cross-qubit commutation, `‖(P'_j - P_j ⊗ I)_D |ψ'⟩‖ ≤ 7 n ε`, and the true `|ψ_θ⟩`-stabilizer
relations (A.2)–(A.3) up to `15 n ε` and `29 n ε` (replacing the false EPR conclusion at L732). -/
theorem psi_from_math {n : ℕ} (θ : ℝ) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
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
    (hstabZ : ∀ j, ‖applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ‖ ≤ ε)
    (hstabX_AB : ∀ j, ‖applyOp ((Real.sin θ : ℂ) • (X_A j ⊗ₖ (1 + Z_B j)) -
      (Real.cos θ : ℂ) • ((1 - Z_A j) ⊗ₖ X_B j)) ψ‖ ≤ ε)
    (hstabX_BA : ∀ j, ‖applyOp ((Real.sin θ : ℂ) • ((1 + Z_A j) ⊗ₖ X_B j) -
      (Real.cos θ : ℂ) • (X_A j ⊗ₖ (1 - Z_B j))) ψ‖ ≤ ε) :
    ∃ (X_A' Z_A' : Fin n → Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ)
      (X_B' Z_B' : Fin n → Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ),
      (∀ j, IsReflection (X_A' j) ∧ IsReflection (Z_A' j) ∧
        IsReflection (X_B' j) ∧ IsReflection (Z_B' j)) ∧
      (∀ j, anticommutator (X_A' j) (Z_A' j) = 0 ∧ anticommutator (X_B' j) (Z_B' j) = 0) ∧
      (∀ i j, i ≠ j →
        commutator (X_A' i) (X_A' j) = 0 ∧ commutator (X_A' i) (Z_A' j) = 0 ∧
        commutator (Z_A' i) (Z_A' j) = 0 ∧ commutator (X_B' i) (X_B' j) = 0 ∧
        commutator (X_B' i) (Z_B' j) = 0 ∧ commutator (Z_B' i) (Z_B' j) = 0) ∧
      (∀ j,
        ‖applyOp ((X_A' j - X_A j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
        ‖applyOp ((Z_A' j - Z_A j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (X_B' j - X_B j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (Z_B' j - Z_B j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε) ∧
      (∀ j,
        ‖applyOp (Z_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ) - extendedPsiState n θ ψ‖ ≤
          15 * (n : ℝ) * ε ∧
        ‖applyOp ((Real.sin θ : ℂ) • (X_A' j ⊗ₖ (1 + Z_B' j)) -
          (Real.cos θ : ℂ) • ((1 - Z_A' j) ⊗ₖ X_B' j)) (extendedPsiState n θ ψ)‖ ≤
          43 * (n : ℝ) * ε ∧
        ‖applyOp ((Real.sin θ : ℂ) • ((1 + Z_A' j) ⊗ₖ X_B' j) -
          (Real.cos θ : ℂ) • (X_A' j ⊗ₖ (1 - Z_B' j))) (extendedPsiState n θ ψ)‖ ≤
          43 * (n : ℝ) * ε) := by
  let X_A' := separatedOp X_A Z_A X_A
  let Z_A' := separatedOp X_A Z_A Z_A
  let X_B' := separatedOp X_B Z_B X_B
  let Z_B' := separatedOp X_B Z_B Z_B
  have hrefl (j : Fin n) : IsReflection (X_A' j) ∧ IsReflection (Z_A' j) ∧
      IsReflection (X_B' j) ∧ IsReflection (Z_B' j) :=
    ⟨separatedOp_isReflection hXA hZA hantiA hXA j,
     separatedOp_isReflection hXA hZA hantiA hZA j,
     separatedOp_isReflection hXB hZB hantiB hXB j,
     separatedOp_isReflection hXB hZB hantiB hZB j⟩
  have hpullA (i : Fin n) :
      ‖applyOp (aliceSwapOp X_A Z_A i ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ) -
        applyOp (bobSwapOnAliceAncilla X_B Z_B i) (extendedPsiState n θ ψ)‖ ≤ 2 * ε :=
    pull_swap_psiTheta θ hψ X_A Z_A X_B Z_B i (hXA i) (hZA i) (hXB i) (hZB i)
      (hantiA i) (hantiB i) hε (hstabZ i) (hstabX_AB i)
  have hpullB_sw (i : Fin n) :
      ‖applyOp (aliceSwapOp X_B Z_B i ⊗ₖ
          (1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ (reindexVec (Equiv.prodComm ιA ιB) ψ)) -
        applyOp (bobSwapOnAliceAncilla X_A Z_A i)
          (extendedPsiState n θ (reindexVec (Equiv.prodComm ιA ιB) ψ))‖ ≤ 2 * ε := by
    let e := Equiv.prodComm ιA ιB
    have hψ' : ‖reindexVec e ψ‖ = 1 := by rw [norm_reindexVec, hψ]
    have hZ' : ‖applyOp (Z_B i ⊗ₖ Z_A i) (reindexVec e ψ) - reindexVec e ψ‖ ≤ ε := by
      have heq : applyOp (Z_B i ⊗ₖ Z_A i) (reindexVec e ψ) =
          reindexVec e (applyOp (Z_A i ⊗ₖ Z_B i) ψ) := by
        ext ⟨b, a⟩
        simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct, Fintype.sum_prod_type,
          e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, kroneckerMap_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [heq, ← reindexVec_sub, norm_reindexVec]; exact hstabZ i
    have hX' : ‖applyOp ((Real.sin θ : ℂ) • (X_B i ⊗ₖ (1 + Z_A i)) -
        (Real.cos θ : ℂ) • ((1 - Z_B i) ⊗ₖ X_A i)) (reindexVec e ψ)‖ ≤ ε := by
      have heq : applyOp ((Real.sin θ : ℂ) • (X_B i ⊗ₖ (1 + Z_A i)) -
          (Real.cos θ : ℂ) • ((1 - Z_B i) ⊗ₖ X_A i)) (reindexVec e ψ) =
          reindexVec e (applyOp ((Real.sin θ : ℂ) • ((1 + Z_A i) ⊗ₖ X_B i) -
            (Real.cos θ : ℂ) • (X_A i ⊗ₖ (1 - Z_B i))) ψ) := by
        ext ⟨b, a⟩
        simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct, Fintype.sum_prod_type,
          e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, Matrix.sub_apply,
          Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [heq, norm_reindexVec]; exact hstabX_BA i
    exact pull_swap_psiTheta θ hψ' X_B Z_B X_A Z_A i (hXB i) (hZB i) (hXA i) (hZA i)
      (hantiB i) (hantiA i) hε hZ' hX'
  have hap_A (P : Fin n → Matrix ιA ιA ℂ) (hP : ∀ j, IsReflection (P j))
      (hcommX : ∀ i j, i ≠ j → ‖applyOp (commutator (X_A i) (P j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
      (hcommZ : ∀ i j, i ≠ j → ‖applyOp (commutator (Z_A i) (P j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
      (j : Fin n) :
      ‖applyOp ((separatedOp X_A Z_A P j - P j ⊗ₖ 1) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
    rw [sub_kronecker, applyOp_sub]
    have hstep := swapPrefix_conj_approx θ hXA hZA hantiA hXB hZB hantiB (hP j)
      (c_pull := 2 * ε) (c_comm := 3 * ε) j.1 (Nat.le_of_lt j.2) hpullA
      (fun i hi => pauli_swap_commute_on_different_qubits θ hXA hZB (hP j) i
        (hcommX i j (by intro heq; subst heq; omega))
        (hcommZ i j (by intro heq; subst heq; omega))
        (hstabZ i))
    have hle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt j.isLt
    have hbound : (2 * (2 * ε) + 3 * ε) * (j.1 : ℝ) ≤ 7 * (n : ℝ) * ε := by nlinarith
    rw [separatedOp_eq]
    exact le_trans hstep hbound
  have hap_B (P : Fin n → Matrix ιB ιB ℂ) (hP : ∀ j, IsReflection (P j))
      (hcommX : ∀ i j, i ≠ j → ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (X_B i) (P j)) ψ‖ ≤ ε)
      (hcommZ : ∀ i j, i ≠ j → ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator (Z_B i) (P j)) ψ‖ ≤ ε)
      (j : Fin n) :
      ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
        (separatedOp X_B Z_B P j - P j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
    let e := Equiv.prodComm ιA ιB
    let e' := Equiv.prodComm (ιA × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool))
    have hcomm_sw (Q : Matrix ιB ιB ℂ) (M : Matrix ιB ιB ℂ)
        (hM : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator Q M) ψ‖ ≤ ε) :
        ‖applyOp (commutator Q M ⊗ₖ (1 : Matrix ιA ιA ℂ)) (reindexVec e ψ)‖ ≤ ε := by
      have heq : applyOp (commutator Q M ⊗ₖ (1 : Matrix ιA ιA ℂ)) (reindexVec e ψ) =
          reindexVec e (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ commutator Q M) ψ) := by
        ext ⟨b, a⟩
        simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct, Fintype.sum_prod_type,
          e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, kroneckerMap_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [heq, norm_reindexVec]; exact hM
    have hZ_sw (i : Fin n) :
        ‖applyOp (Z_B i ⊗ₖ Z_A i) (reindexVec e ψ) - reindexVec e ψ‖ ≤ ε := by
      have heq : applyOp (Z_B i ⊗ₖ Z_A i) (reindexVec e ψ) - reindexVec e ψ =
          reindexVec e (applyOp (Z_A i ⊗ₖ Z_B i) ψ - ψ) := by
        rw [reindexVec_sub]; congr 1
        ext ⟨b, a⟩
        simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct, Fintype.sum_prod_type,
          e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, kroneckerMap_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [heq, norm_reindexVec]; exact hstabZ i
    have hstep := swapPrefix_conj_approx θ hXB hZB hantiB hXA hZA hantiA (hP j)
      (c_pull := 2 * ε) (c_comm := 3 * ε) j.1 (Nat.le_of_lt j.2) hpullB_sw
      (fun i hi => pauli_swap_commute_on_different_qubits θ hXB hZA (hP j) i
        (hcomm_sw (X_B i) (P j) (hcommX i j (by intro heq; subst heq; omega)))
        (hcomm_sw (Z_B i) (P j) (hcommZ i j (by intro heq; subst heq; omega)))
        (hZ_sw i))
    have hswap_norm :
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (separatedOp X_B Z_B P j - P j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ =
        ‖applyOp (separatedOp X_B Z_B P j ⊗ₖ
          (1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ (reindexVec e ψ)) -
          applyOp ((P j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ (reindexVec e ψ))‖ := by
      rw [← norm_reindexVec e', ← applyOp_sub, ← sub_kronecker]
      congr 1
      ext ⟨⟨b, xB⟩, ⟨a, xA⟩⟩
      simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pB _ => Finset.sum_congr rfl fun pA _ => ?_
      rcases pB with ⟨b', yB⟩
      rcases pA with ⟨a', yA⟩
      simp only [kroneckerMap_apply, e', e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap,
        extendedPsiState_apply, reindexVec_apply]
      ring
    rw [hswap_norm]
    have hle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt j.isLt
    have hbound : (2 * (2 * ε) + 3 * ε) * (j.1 : ℝ) ≤ 7 * (n : ℝ) * ε := by nlinarith
    rw [separatedOp_eq]
    exact le_trans hstep hbound
  have happrox (j : Fin n) :
      ‖applyOp ((X_A' j - X_A j ⊗ₖ 1) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
      ‖applyOp ((Z_A' j - Z_A j ⊗ₖ 1) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
      ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
        (X_B' j - X_B j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε ∧
      ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
        (Z_B' j - Z_B j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε :=
    ⟨hap_A X_A hXA hcommA_XX hcommA_ZX j,
     hap_A Z_A hZA hcommA_XZ hcommA_ZZ j,
     hap_B X_B hXB hcommB_XX hcommB_ZX j,
     hap_B Z_B hZB hcommB_XZ hcommB_ZZ j⟩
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
  refine ⟨X_A', Z_A', X_B', Z_B', hrefl,
    fun j => ⟨separatedOp_anticommute hXA hZA hantiA j,
      separatedOp_anticommute hXB hZB hantiB j⟩,
    fun i j hij => ⟨separatedOp_commute hXA hZA hantiA hAXs hAXs hij,
      separatedOp_commute hXA hZA hantiA hAXs hAZs hij,
      separatedOp_commute hXA hZA hantiA hAZs hAZs hij,
      separatedOp_commute hXB hZB hantiB hBXs hBXs hij,
      separatedOp_commute hXB hZB hantiB hBXs hBZs hij,
      separatedOp_commute hXB hZB hantiB hBZs hBZs hij⟩,
    happrox, fun j => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
  -- Bound (P'_A ⊗ Q'_B - (P_A ⊗ 1) ⊗ (Q_B ⊗ 1)) |ψ'⟩ ≤ 14 n ε for any reflections P, Q
  have hprod_diff {PA : Matrix ιA ιA ℂ} {PB : Matrix ιB ιB ℂ}
      {PA' : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ}
      {PB' : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ}
      (hPA : IsReflection PA) (hPB' : IsReflection PB')
      (hA : ‖applyOp ((PA' - PA ⊗ₖ 1) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε)
      (hB : ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
        (PB' - PB ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε) :
      ‖applyOp (PA' ⊗ₖ PB') (extendedPsiState n θ ψ) -
        applyOp ((PA ⊗ₖ 1) ⊗ₖ (PB ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 14 * (n : ℝ) * ε := by
    have hs1 : ‖applyOp (PA' ⊗ₖ PB') (extendedPsiState n θ ψ) -
        applyOp ((PA ⊗ₖ 1) ⊗ₖ PB') (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
      rw [← applyOp_sub, ← sub_kronecker,
        show (PA' - PA ⊗ₖ 1) ⊗ₖ PB' =
          ((1 : Matrix (ιA × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ PB') * ((PA' - PA ⊗ₖ 1) ⊗ₖ 1) by
          rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
        applyOp_mul,
        norm_applyOp_reflection
          ((IsReflection.one (ι := ιA × (Fin n → Bool × Bool))).kronecker hPB')]
      exact hA
    have hs2 : ‖applyOp ((PA ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ PB')
          (extendedPsiState n θ ψ) -
        applyOp ((PA ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
          (PB ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) (extendedPsiState n θ ψ)‖ ≤
        7 * (n : ℝ) * ε := by
      rw [← applyOp_sub, ← kronecker_sub,
        show (PA ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ (PB' - PB ⊗ₖ 1) =
          ((PA ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ 1) * (1 ⊗ₖ (PB' - PB ⊗ₖ 1)) by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
        applyOp_mul,
        norm_applyOp_reflection
          ((hPA.kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).kronecker
            (IsReflection.one (ι := ιB × (Fin n → Bool × Bool))))]
      exact hB
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (applyOp (PA' ⊗ₖ PB') (extendedPsiState n θ ψ))
      (applyOp ((PA ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ PB') (extendedPsiState n θ ψ))
      (applyOp ((PA ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
        (PB ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) (extendedPsiState n θ ψ))]
  have hsin_le : ‖(Real.sin θ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one θ
  have hcos_le : ‖(Real.cos θ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one θ
  have hZ_stab' :
      ‖applyOp (Z_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ) - extendedPsiState n θ ψ‖ ≤
        15 * (n : ℝ) * ε := by
    have h0 : ‖applyOp ((Z_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
          (Z_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) (extendedPsiState n θ ψ) -
        extendedPsiState n θ ψ‖ ≤ ε := by
      have hsub : applyOp ((Z_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
            (Z_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) (extendedPsiState n θ ψ) -
          extendedPsiState n θ ψ =
          extendedPsiState n θ (applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ) := by
        ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
        simp only [PiLp.sub_apply, applyOp_kronecker_extendedPsiState, applyOp_one,
          extendedPsiState_apply]
        ring
      rw [hsub, norm_extendedPsiState]; exact hstabZ j
    have hd := hprod_diff (hZA j) (hrefl j).2.2.2 (happrox j).2.1 (happrox j).2.2.2
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (applyOp (Z_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ))
      (applyOp ((Z_A j ⊗ₖ 1) ⊗ₖ (Z_B j ⊗ₖ 1)) (extendedPsiState n θ ψ))
      (extendedPsiState n θ ψ)
    nlinarith
  have hX_AB' :
      ‖applyOp ((Real.sin θ : ℂ) • (X_A' j ⊗ₖ (1 + Z_B' j)) -
        (Real.cos θ : ℂ) • ((1 - Z_A' j) ⊗ₖ X_B' j)) (extendedPsiState n θ ψ)‖ ≤
        43 * (n : ℝ) * ε := by
    let Ianc : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ := 1
    let IA : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ := 1
    let IB : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ := 1
    let v_orig := applyOp ((Real.sin θ : ℂ) • ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB + Z_B j ⊗ₖ Ianc)) -
      (Real.cos θ : ℂ) • ((IA - Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc))) (extendedPsiState n θ ψ)
    have hv_orig : ‖v_orig‖ ≤ ε := by
      have heq : v_orig = extendedPsiState n θ (applyOp
          ((Real.sin θ : ℂ) • (X_A j ⊗ₖ (1 + Z_B j)) -
            (Real.cos θ : ℂ) • ((1 - Z_A j) ⊗ₖ X_B j)) ψ) := by
        dsimp only [v_orig, Ianc, IA, IB]
        simp only [kronecker_add, sub_kronecker, applyOp_sub, applyOp_smul, applyOp_add,
          ← one_kronecker_one, applyOp_kronecker_extendedPsiState, applyOp_one]
        ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, extendedPsiState_apply,
          smul_eq_mul]
        ring
      rw [heq, norm_extendedPsiState]; exact hstabX_AB j
    have hdiff_s :
        ‖applyOp (X_A' j ⊗ₖ (IB + Z_B' j)) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB + Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)‖ ≤
          21 * (n : ℝ) * ε := by
      simp only [kronecker_add, applyOp_add]
      have h1 : ‖applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
        rw [← applyOp_sub, ← sub_kronecker]; exact (happrox j).1
      have h2 := hprod_diff (hXA j) (hrefl j).2.2.2 (happrox j).1 (happrox j).2.2.2
      have hrew : (applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) +
          applyOp (X_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ)) -
          (applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ) +
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) =
          (applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
            applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ)) +
          (applyOp (X_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ) -
            applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) := by abel
      rw [hrew]
      linarith [norm_add_le
        (applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ))
        (applyOp (X_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))]
    have hdiff_c :
        ‖applyOp ((IA - Z_A' j) ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp ((IA - Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)‖ ≤
          21 * (n : ℝ) * ε := by
      simp only [sub_kronecker, applyOp_sub]
      have h1 : ‖applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
        rw [← applyOp_sub, ← kronecker_sub]; exact (happrox j).2.2.1
      have h2 := hprod_diff (hZA j) (hrefl j).2.2.1 (happrox j).2.1 (happrox j).2.2.1
      have hrew : (applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp (Z_A' j ⊗ₖ X_B' j) (extendedPsiState n θ ψ)) -
          (applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ) -
          applyOp ((Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) =
          (applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
            applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) -
          (applyOp (Z_A' j ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
            applyOp ((Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) := by abel
      rw [hrew]
      linarith [norm_sub_le
        (applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))
        (applyOp (Z_A' j ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp ((Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))]
    have hsplit :
        applyOp ((Real.sin θ : ℂ) • (X_A' j ⊗ₖ (IB + Z_B' j)) -
          (Real.cos θ : ℂ) • ((IA - Z_A' j) ⊗ₖ X_B' j)) (extendedPsiState n θ ψ) =
        v_orig +
          (Real.sin θ : ℂ) • (applyOp (X_A' j ⊗ₖ (IB + Z_B' j)) (extendedPsiState n θ ψ) -
            applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB + Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) -
          (Real.cos θ : ℂ) • (applyOp ((IA - Z_A' j) ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
            applyOp ((IA - Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) := by
      simp only [v_orig, applyOp_sub, applyOp_smul, smul_sub]; abel
    rw [hsplit]
    refine le_trans (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    rw [norm_smul, norm_smul]
    nlinarith [norm_nonneg (applyOp (X_A' j ⊗ₖ (IB + Z_B' j)) (extendedPsiState n θ ψ) -
        applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB + Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)),
      norm_nonneg (applyOp ((IA - Z_A' j) ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
        applyOp ((IA - Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))]
  have hX_BA' :
      ‖applyOp ((Real.sin θ : ℂ) • ((1 + Z_A' j) ⊗ₖ X_B' j) -
        (Real.cos θ : ℂ) • (X_A' j ⊗ₖ (1 - Z_B' j))) (extendedPsiState n θ ψ)‖ ≤
        43 * (n : ℝ) * ε := by
    let Ianc : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ := 1
    let IA : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ := 1
    let IB : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ := 1
    let v_orig := applyOp ((Real.sin θ : ℂ) • ((IA + Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) -
      (Real.cos θ : ℂ) • ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB - Z_B j ⊗ₖ Ianc))) (extendedPsiState n θ ψ)
    have hv_orig : ‖v_orig‖ ≤ ε := by
      have heq : v_orig = extendedPsiState n θ (applyOp
          ((Real.sin θ : ℂ) • ((1 + Z_A j) ⊗ₖ X_B j) -
            (Real.cos θ : ℂ) • (X_A j ⊗ₖ (1 - Z_B j))) ψ) := by
        dsimp only [v_orig, Ianc, IA, IB]
        simp only [add_kronecker, kronecker_sub, applyOp_sub, applyOp_smul, applyOp_add,
          ← one_kronecker_one, applyOp_kronecker_extendedPsiState, applyOp_one]
        ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, extendedPsiState_apply,
          smul_eq_mul]
        ring
      rw [heq, norm_extendedPsiState]; exact hstabX_BA j
    have hdiff_s :
        ‖applyOp ((IA + Z_A' j) ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp ((IA + Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)‖ ≤
          21 * (n : ℝ) * ε := by
      simp only [add_kronecker, applyOp_add]
      have h1 : ‖applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
        rw [← applyOp_sub, ← kronecker_sub]; exact (happrox j).2.2.1
      have h2 := hprod_diff (hZA j) (hrefl j).2.2.1 (happrox j).2.1 (happrox j).2.2.1
      have hrew : (applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) +
          applyOp (Z_A' j ⊗ₖ X_B' j) (extendedPsiState n θ ψ)) -
          (applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ) +
          applyOp ((Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) =
          (applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
            applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) +
          (applyOp (Z_A' j ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
            applyOp ((Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) := by abel
      rw [hrew]
      linarith [norm_add_le
        (applyOp (IA ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp (IA ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))
        (applyOp (Z_A' j ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
          applyOp ((Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))]
    have hdiff_c :
        ‖applyOp (X_A' j ⊗ₖ (IB - Z_B' j)) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB - Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)‖ ≤
          21 * (n : ℝ) * ε := by
      simp only [kronecker_sub, applyOp_sub]
      have h1 : ‖applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε := by
        rw [← applyOp_sub, ← sub_kronecker]; exact (happrox j).1
      have h2 := hprod_diff (hXA j) (hrefl j).2.2.2 (happrox j).1 (happrox j).2.2.2
      have hrew : (applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
          applyOp (X_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ)) -
          (applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) =
          (applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
            applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ)) -
          (applyOp (X_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ) -
            applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) := by abel
      rw [hrew]
      linarith [norm_sub_le
        (applyOp (X_A' j ⊗ₖ IB) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ IB) (extendedPsiState n θ ψ))
        (applyOp (X_A' j ⊗ₖ Z_B' j) (extendedPsiState n θ ψ) -
          applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))]
    have hsplit :
        applyOp ((Real.sin θ : ℂ) • ((IA + Z_A' j) ⊗ₖ X_B' j) -
          (Real.cos θ : ℂ) • (X_A' j ⊗ₖ (IB - Z_B' j))) (extendedPsiState n θ ψ) =
        v_orig +
          (Real.sin θ : ℂ) • (applyOp ((IA + Z_A' j) ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
            applyOp ((IA + Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) -
          (Real.cos θ : ℂ) • (applyOp (X_A' j ⊗ₖ (IB - Z_B' j)) (extendedPsiState n θ ψ) -
            applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB - Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)) := by
      simp only [v_orig, applyOp_sub, applyOp_smul, smul_sub]; abel
    rw [hsplit]
    refine le_trans (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    rw [norm_smul, norm_smul]
    nlinarith [norm_nonneg (applyOp ((IA + Z_A' j) ⊗ₖ X_B' j) (extendedPsiState n θ ψ) -
        applyOp ((IA + Z_A j ⊗ₖ Ianc) ⊗ₖ (X_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ)),
      norm_nonneg (applyOp (X_A' j ⊗ₖ (IB - Z_B' j)) (extendedPsiState n θ ψ) -
        applyOp ((X_A j ⊗ₖ Ianc) ⊗ₖ (IB - Z_B j ⊗ₖ Ianc)) (extendedPsiState n θ ψ))]
  exact ⟨hZ_stab', hX_AB', hX_BA'⟩

/-- **Corollary A.3** (`\label{c:psifrommath}`, Appendix A.1, L753–761):
under the hypotheses of Theorem A.1 (`psi_from_math`), there exist local unitaries `U_A, U_B` and
a unit ancilla state `|extra⟩` certifying `|ψ_θ⟩^{⊗ n} ⊗ |extra⟩` and all `2n` Pauli observables
up to `O(n^{3/2} ε)`. -/
theorem psi_pairs_from_stabilizers {n : ℕ} (θ : ℝ) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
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
    (hstabZ : ∀ j, ‖applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ‖ ≤ ε)
    (hstabX_AB : ∀ j, ‖applyOp ((Real.sin θ : ℂ) • (X_A j ⊗ₖ (1 + Z_B j)) -
      (Real.cos θ : ℂ) • ((1 - Z_A j) ⊗ₖ X_B j)) ψ‖ ≤ ε)
    (hstabX_BA : ∀ j, ‖applyOp ((Real.sin θ : ℂ) • ((1 + Z_A j) ⊗ₖ X_B j) -
      (Real.cos θ : ℂ) • (X_A j ⊗ₖ (1 - Z_B j))) ψ‖ ≤ ε) :
    ∃ (L_A : Finset (ιA × (Fin n → Bool × Bool)))
      (L_B : Finset (ιB × (Fin n → Bool × Bool)))
      (U_A : Matrix ((Fin n → Bool) × L_A) (ιA × (Fin n → Bool × Bool)) ℂ)
      (U_B : Matrix ((Fin n → Bool) × L_B) (ιB × (Fin n → Bool × Bool)) ℂ)
      (extra : EuclideanSpace ℂ (L_A × L_B)),
      U_Aᴴ * U_A = 1 ∧ U_A * U_Aᴴ = 1 ∧ U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1 ∧ ‖extra‖ = 1 ∧
      let target := reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
        (tensorVec (psiThetaTensorPower θ n) extra)
      ‖applyOp (U_A ⊗ₖ U_B) (extendedPsiState n θ ψ) - target‖ ≤
        61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
      (∀ j,
        ‖applyOp ((U_A * (X_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliX ⊗ₖ 1) ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
          129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
        ‖applyOp ((U_A * (Z_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliZ ⊗ₖ 1) ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
          129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
          (U_B * (X_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliX ⊗ₖ 1)) target‖ ≤
          129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε ∧
        ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
          (U_B * (Z_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliZ ⊗ₖ 1)) target‖ ≤
          129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε) := by
  obtain ⟨X_A', Z_A', X_B', Z_B', hrefl, hanti', hcomm', happrox, hstab'⟩ :=
    psi_from_math θ hψ X_A Z_A X_B Z_B hXA hZA hXB hZB hantiA hantiB hε
      hcommA_XX hcommA_XZ hcommA_ZX hcommA_ZZ hcommB_XX hcommB_XZ hcommB_ZX hcommB_ZZ
      hstabZ hstabX_AB hstabX_BA
  obtain ⟨L_A, U_A, hUA1, hUA2, hUAX, hUAZ⟩ :=
    exists_unitary_of_pauli_reflections X_A' Z_A'
      (fun j => (hrefl j).1) (fun j => (hrefl j).2.1) (fun j => (hanti' j).1)
      (fun i j hij => (hcomm' i j hij).1) (fun i j hij => (hcomm' i j hij).2.2.1)
      (fun i j hij => (hcomm' i j hij).2.1)
  obtain ⟨L_B, U_B, hUB1, hUB2, hUBX, hUBZ⟩ :=
    exists_unitary_of_pauli_reflections X_B' Z_B'
      (fun j => (hrefl j).2.2.1) (fun j => (hrefl j).2.2.2) (fun j => (hanti' j).2)
      (fun i j hij => (hcomm' i j hij).2.2.2.1) (fun i j hij => (hcomm' i j hij).2.2.2.2.2)
      (fun i j hij => (hcomm' i j hij).2.2.2.2.1)
  let ψ_rot := applyOp (U_A ⊗ₖ U_B) (extendedPsiState n θ ψ)
  have hUAB1 : (U_A ⊗ₖ U_B)ᴴ * (U_A ⊗ₖ U_B) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA1, hUB1, one_kronecker_one]
  have hψ_rot : ‖ψ_rot‖ = 1 := by
    rw [norm_applyOp_of_isometry hUAB1, norm_extendedPsiState, hψ]
  have hpair (j : Fin n) :
      ∃ φ_j : EuclideanSpace ℂ (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)),
        ‖reindexVec (splitCoordPairEquiv j (L_A × L_B))
            (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot) -
          tensorVec (psiTheta θ) φ_j‖ ≤ 43 * (n : ℝ) * ε := by
    classical
    let φ_j_full := reindexVec (splitCoordPairEquiv j (L_A × L_B))
      (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot)
    have hφ_norm : ‖φ_j_full‖ = 1 := by rw [norm_reindexVec, norm_reindexVec, hψ_rot]
    have hcomm_pair (M N : Matrix Bool Bool ℂ) :
        applyOp ((M ⊗ₖ N) ⊗ₖ
            (1 : Matrix (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)) _ ℂ)) φ_j_full =
          reindexVec (splitCoordPairEquiv j (L_A × L_B))
            (reindexVec (pairRegsEquiv n L_A L_B)
              (applyOp ((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                (qubitOp n j N ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot)) := by
      ext ⟨⟨a, b⟩, ⟨r, ⟨lA, lB⟩⟩⟩
      simp only [φ_j_full, applyOp_apply, reindexVec_apply, mulVec, dotProduct]
      let fA (a' : Bool) : Fin n → Bool := fun k => if hk : k = j then a' else (r ⟨k, hk⟩).1
      let fB (b' : Bool) : Fin n → Bool := fun k => if hk : k = j then b' else (r ⟨k, hk⟩).2
      have hLHS :
          ∑ p : Bool × Bool, ∑ q : ({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B),
              (((M ⊗ₖ N) ⊗ₖ (1 : Matrix _ _ ℂ)) ((a, b), (r, (lA, lB))) (p, q)) *
                (reindexVec (splitCoordPairEquiv j (L_A × L_B))
                  (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot)).ofLp (p, q) =
            ∑ a' : Bool, ∑ b' : Bool, M a a' * N b b' * ψ_rot.ofLp ((fA a', lA), (fB b', lB)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single (r, (lA, lB))]
        · have hidx : (pairRegsEquiv n L_A L_B).symm
              ((splitCoordPairEquiv j (L_A × L_B)).symm ((a', b'), (r, (lA, lB)))) =
              ((fA a', lA), (fB b', lB)) := by
            simp only [splitCoordPairEquiv_symm_apply, pairRegsEquiv_symm_apply]
            refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) (Prod.ext (funext fun k => ?_) rfl)
            · simp only [fA]; split_ifs <;> rfl
            · simp only [fB]; split_ifs <;> rfl
          simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, reindexVec_apply, hidx]
        · intro q _ hq
          rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq), mul_zero, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      have hRHS :
          ∑ xA : Fin n → Bool, ∑ lA' : L_A, ∑ xB : Fin n → Bool, ∑ lB' : L_B,
              (((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                (qubitOp n j N ⊗ₖ (1 : Matrix L_B L_B ℂ)))
                ((fA a, lA), (fB b, lB)) ((xA, lA'), (xB, lB'))) *
                ψ_rot.ofLp ((xA, lA'), (xB, lB')) =
            ∑ a' : Bool, ∑ b' : Bool, M a a' * N b b' * ψ_rot.ofLp ((fA a', lA), (fB b', lB)) := by
        have hstepB (xA : Fin n → Bool) (lA' : L_A) :
            ∑ xB : Fin n → Bool, ∑ lB' : L_B,
                (((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                  (qubitOp n j N ⊗ₖ (1 : Matrix L_B L_B ℂ)))
                  ((fA a, lA), (fB b, lB)) ((xA, lA'), (xB, lB'))) *
                  ψ_rot.ofLp ((xA, lA'), (xB, lB')) =
              ∑ b' : Bool, (qubitOp n j M (fA a) xA * (1 : Matrix L_A L_A ℂ) lA lA') *
                N b b' * ψ_rot.ofLp ((xA, lA'), (fB b', lB)) := by
          have hsuppB (xB : Fin n → Bool) (hxB : xB ∉ Finset.univ.image fB) :
              ∑ lB' : L_B, (((qubitOp n j M ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
                (qubitOp n j N ⊗ₖ (1 : Matrix L_B L_B ℂ)))
                ((fA a, lA), (fB b, lB)) ((xA, lA'), (xB, lB'))) *
                ψ_rot.ofLp ((xA, lA'), (xB, lB')) = 0 := by
            have hne : ¬ (∀ k, k ≠ j → fB b k = xB k) := by
              intro hall; apply hxB
              exact Finset.mem_image.mpr ⟨xB j, Finset.mem_univ _, funext fun k => by
                by_cases hk : k = j
                · subst hk; simp [fB]
                · rw [← hall k hk]; simp [fB, hk]⟩
            refine Finset.sum_eq_zero fun lB' _ => by
              simp [kroneckerMap_apply, qubitOp_apply, hne]
          have hfB_inj : Function.Injective fB := fun b₁ b₂ h => by
            have := congrFun h j; simpa [fB] using this
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fB) (Finset.subset_univ _)
            (fun xB _ hxB => hsuppB xB hxB), Finset.sum_image (fun _ _ _ _ h => hfB_inj h)]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single lB]
          · have hkB : ∀ k, k ≠ j → fB b k = fB b' k := fun k hk => by simp [fB, hk]
            simp only [kroneckerMap_apply, qubitOp_apply, ite_eq_left hkB, Matrix.one_apply_eq,
              mul_one, fB, ↓reduceDIte]
          · intro lB' _ hlB'; simp [kroneckerMap_apply, Ne.symm hlB']
          · intro hn; exact absurd (Finset.mem_univ lB) hn
        simp_rw [hstepB]
        have hsuppA (xA : Fin n → Bool) (hxA : xA ∉ Finset.univ.image fA) :
            ∑ lA' : L_A, ∑ b' : Bool,
              (qubitOp n j M (fA a) xA * (1 : Matrix L_A L_A ℂ) lA lA') *
                N b b' * ψ_rot.ofLp ((xA, lA'), (fB b', lB)) = 0 := by
          have hne : ¬ (∀ k, k ≠ j → fA a k = xA k) := by
            intro hall; apply hxA
            exact Finset.mem_image.mpr ⟨xA j, Finset.mem_univ _, funext fun k => by
              by_cases hk : k = j
              · subst hk; simp [fA]
              · rw [← hall k hk]; simp [fA, hk]⟩
          refine Finset.sum_eq_zero fun lA' _ => Finset.sum_eq_zero fun b' _ => by
            simp [qubitOp_apply, hne]
        have hfA_inj : Function.Injective fA := fun a₁ a₂ h => by
          have := congrFun h j; simpa [fA] using this
        rw [← Finset.sum_subset (s₁ := Finset.univ.image fA) (Finset.subset_univ _)
          (fun xA _ hxA => hsuppA xA hxA), Finset.sum_image (fun _ _ _ _ h => hfA_inj h)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single lA]
        · refine Finset.sum_congr rfl fun b' _ => ?_
          have hkA : ∀ k, k ≠ j → fA a k = fA a' k := fun k hk => by simp [fA, hk]
          simp only [qubitOp_apply, ite_eq_left hkA, Matrix.one_apply_eq, mul_one, fA, ↓reduceDIte]
        · intro lA' _ hlA'
          refine Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hlA']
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
    have hZ_j :
        ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ
          (1 : Matrix (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)) _ ℂ)) φ_j_full -
          φ_j_full‖ ≤ 43 * (n : ℝ) * ε := by
      rw [hcomm_pair, show φ_j_full = reindexVec (splitCoordPairEquiv j (L_A × L_B))
          (reindexVec (pairRegsEquiv n L_A L_B) ψ_rot) from rfl,
        ← reindexVec_sub, ← reindexVec_sub, norm_reindexVec, norm_reindexVec,
        ← hUAZ j, ← hUBZ j,
        show (U_A * Z_A' j * U_Aᴴ) ⊗ₖ (U_B * Z_B' j * U_Bᴴ) =
          (U_A ⊗ₖ U_B) * (Z_A' j ⊗ₖ Z_B' j) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        ← applyOp_map_sub, norm_applyOp_of_isometry hUAB1]
      have h15 := (hstab' j).1
      have hnn : 0 ≤ (n : ℝ) * ε := by positivity
      linarith
    have hX_j :
        ‖applyOp (((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
          (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) ⊗ₖ
            (1 : Matrix (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)) _ ℂ)) φ_j_full‖ ≤
          43 * (n : ℝ) * ε := by
      rw [sub_kronecker, smul_kronecker, smul_kronecker, applyOp_sub, applyOp_smul, applyOp_smul,
        hcomm_pair, hcomm_pair, ← reindexVec_smul, ← reindexVec_smul, ← reindexVec_smul,
        ← reindexVec_smul, ← reindexVec_sub, ← reindexVec_sub, norm_reindexVec, norm_reindexVec]
      have h1 : qubitOp n j (1 + pauliZ) ⊗ₖ (1 : Matrix L_B L_B ℂ) =
          U_B * (1 + Z_B' j) * U_Bᴴ := by
        rw [qubitOp_add, qubitOp_one, add_kronecker, one_kronecker_one, ← hUBZ j, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_one, hUB2]
      have h2 : qubitOp n j (1 - pauliZ) ⊗ₖ (1 : Matrix L_A L_A ℂ) =
          U_A * (1 - Z_A' j) * U_Aᴴ := by
        rw [qubitOp_sub, qubitOp_one, sub_kronecker, one_kronecker_one, ← hUAZ j, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_one, hUA2]
      rw [← hUAX j, ← hUBX j, h1, h2,
        show (U_A * X_A' j * U_Aᴴ) ⊗ₖ (U_B * (1 + Z_B' j) * U_Bᴴ) =
          (U_A ⊗ₖ U_B) * (X_A' j ⊗ₖ (1 + Z_B' j)) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul],
        show (U_A * (1 - Z_A' j) * U_Aᴴ) ⊗ₖ (U_B * X_B' j * U_Bᴴ) =
          (U_A ⊗ₖ U_B) * ((1 - Z_A' j) ⊗ₖ X_B' j) * (U_A ⊗ₖ U_B)ᴴ by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul],
        applyOp_mul, applyOp_mul, applyOp_mul, applyOp_mul,
        ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        ← applyOp_map_smul (U_A ⊗ₖ U_B), ← applyOp_map_smul (U_A ⊗ₖ U_B), ← applyOp_map_sub,
        norm_applyOp_of_isometry hUAB1, ← applyOp_smul, ← applyOp_smul, ← applyOp_sub]
      exact (hstab' j).2.1
    obtain ⟨φ', _, hdist⟩ := psi_stabilized_eq_a3 θ hφ_norm (by positivity) hZ_j hX_j
    exact ⟨φ', hdist⟩
  obtain ⟨extra, hextra, hdist⟩ :=
    many_psiTheta_stabilized θ hψ_rot (by positivity) hpair
  have h61_bound : Real.sqrt (2 * (n : ℝ)) * (43 * (n : ℝ) * ε) ≤
      61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : Real.sqrt (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hn_nn (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 ≤ 61 / 43 := by rw [Real.sqrt_le_iff]; norm_num
    rw [Real.sqrt_mul zero_le_two]
    calc Real.sqrt 2 * Real.sqrt (n : ℝ) * (43 * (n : ℝ) * ε)
        = (43 * Real.sqrt 2) * (Real.sqrt (n : ℝ) * (n : ℝ)) * ε := by ring
      _ = (43 * Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by rw [hpow]
      _ ≤ 61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
          have h1 : 43 * Real.sqrt 2 ≤ 61 := by linarith
          have h2 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * ε := by positivity
          nlinarith
  have hdist61 :
      ‖ψ_rot - reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
        (tensorVec (psiThetaTensorPower θ n) extra)‖ ≤ 61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε :=
    le_trans hdist h61_bound
  let target := reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
    (tensorVec (psiThetaTensorPower θ n) extra)
  have hop_A : ∀ (P : Fin n → Matrix ιA ιA ℂ)
      (P' : Fin n → Matrix (ιA × (Fin n → Bool × Bool)) _ ℂ)
      (Q : Matrix Bool Bool ℂ) (hP : ∀ j, IsReflection (P j)) (hQ : IsReflection Q)
      (hconj : ∀ j, U_A * P' j * U_Aᴴ = qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ))
      (hap : ∀ j,
        ‖applyOp ((P' j - P j ⊗ₖ 1) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε)
      (j : Fin n),
      ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ - qubitOp n j Q ⊗ₖ 1) ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
        129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
    intro P P' Q hP hQ hconj hap j
    classical
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    have hR1 := (((hP j).kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).conj_unitary
      hUA1 hUA2).kronecker (IsReflection.one (ι := (Fin n → Bool) × L_B))
    have hR2 := ((qubitOp_isReflection j hQ).kronecker (IsReflection.one (ι := L_A))).kronecker
      (IsReflection.one (ι := (Fin n → Bool) × L_B))
    let I_B : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ := 1
    have hstep1 : ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
        applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot‖ ≤ 61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR1, norm_sub_rev]
      exact hdist61
    have hstep2 : ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot -
        applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot‖ ≤ 7 * (n : ℝ) * ε := by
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
    have hstep3 : ‖applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot -
        applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) target‖ ≤
        61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR2]
      exact hdist61
    rw [sub_kronecker, applyOp_sub]
    calc ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
            applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) target‖
        ≤ ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
            applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot‖ +
          ‖applyOp ((U_A * (P j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot -
            applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot‖ +
          ‖applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) ψ_rot -
            applyOp ((qubitOp n j Q ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ I_B) target‖ :=
          le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
      _ ≤ 129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by nlinarith
  have hop_B : ∀ (P : Fin n → Matrix ιB ιB ℂ)
      (P' : Fin n → Matrix (ιB × (Fin n → Bool × Bool)) _ ℂ)
      (Q : Matrix Bool Bool ℂ) (hP : ∀ j, IsReflection (P j)) (hQ : IsReflection Q)
      (hconj : ∀ j, U_B * P' j * U_Bᴴ = qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))
      (hap : ∀ j,
        ‖applyOp ((1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
          (P' j - P j ⊗ₖ 1)) (extendedPsiState n θ ψ)‖ ≤ 7 * (n : ℝ) * ε)
      (j : Fin n),
      ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
        (U_B * (P j ⊗ₖ 1) * U_Bᴴ - qubitOp n j Q ⊗ₖ 1)) target‖ ≤
        129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
    intro P P' Q hP hQ hconj hap j
    classical
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    have hR1 := (IsReflection.one (ι := (Fin n → Bool) × L_A)).kronecker
      (((hP j).kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).conj_unitary hUB1 hUB2)
    have hR2 := (IsReflection.one (ι := (Fin n → Bool) × L_A)).kronecker
      ((qubitOp_isReflection j hQ).kronecker (IsReflection.one (ι := L_B)))
    let I_A : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ := 1
    have hstep1 : ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) target -
        applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot‖ ≤ 61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR1, norm_sub_rev]
      exact hdist61
    have hstep2 : ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot -
        applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot‖ ≤ 7 * (n : ℝ) * ε := by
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
    have hstep3 : ‖applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot -
        applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) target‖ ≤
        61 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR2]
      exact hdist61
    rw [kronecker_sub, applyOp_sub]
    calc ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) target -
            applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) target‖
        ≤ ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) target -
            applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot‖ +
          ‖applyOp (I_A ⊗ₖ (U_B * (P j ⊗ₖ 1) * U_Bᴴ)) ψ_rot -
            applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot‖ +
          ‖applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) ψ_rot -
            applyOp (I_A ⊗ₖ (qubitOp n j Q ⊗ₖ (1 : Matrix L_B L_B ℂ))) target‖ :=
          le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
      _ ≤ 129 * (n : ℝ) ^ (3 / 2 : ℝ) * ε := by nlinarith
  refine ⟨L_A, L_B, U_A, U_B, extra, hUA1, hUA2, hUB1, hUB2, hextra, hdist61, fun j => ?_⟩
  exact ⟨hop_A X_A X_A' pauliX hXA pauliX_isReflection hUAX (fun k => (happrox k).1) j,
    hop_A Z_A Z_A' pauliZ hZA pauliZ_isReflection hUAZ (fun k => (happrox k).2.1) j,
    hop_B X_B X_B' pauliX hXB pauliX_isReflection hUBX (fun k => (happrox k).2.2.1) j,
    hop_B Z_B Z_B' pauliZ hZB pauliZ_isReflection hUBZ (fun k => (happrox k).2.2.2) j⟩

end Papers.arxiv_1610_00771
