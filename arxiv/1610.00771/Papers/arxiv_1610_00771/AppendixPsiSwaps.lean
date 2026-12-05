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
# Appendix A.1 (Part 3): Ancilla SWAP Circuit Analysis (Lemma A.4)

Formalizes the ancilla-based SWAP circuit and Lemma A.4 (`\label{lem:psiswap}`, L770–801) of
Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`), proved unconditionally under standard Lean
axioms:

* **Counterexample to literal Lemma A.4 Eq. `(\ref{eq:t-def-u})` L770**: proves that the
  literal gate order `U_lit = H (CTL-Z) H (CTL-X)` violates Eq. `(\ref{eq:swap-switch})` at
  `ε = 0` for every `θ` with `sin(2θ) ≠ 0`.
* **Repaired Lemma A.4 (`psi_swap_lemma`)**: proves Eq. `(\ref{eq:t-u-pst})`,
  Eq. `(\ref{eq:swap-switch})` (`2 ε`), and Eq. `(\ref{eq:swap-t-com})` (`3 ε`) for the
  reversed gate order `U_rev = (CTL-X) H (CTL-Z) H`.

## Main definitions

* `Papers.arxiv_1610_00771.ctrlAncOp`: ancilla-controlled operator `CTL_{anc}-R`.
* `Papers.arxiv_1610_00771.psiSwapULiteral`, `Papers.arxiv_1610_00771.psiSwapU`: literal
  (L770) and repaired gate-order extraction unitaries `U_j`.

## Main results

* `Papers.arxiv_1610_00771.psi_swap_literal_gate_order_counterexample`: counterexample to
  literal Lemma A.4 Eq. `(\ref{eq:t-def-u})` L770.
* `Papers.arxiv_1610_00771.psi_swap_lemma`: repaired **Lemma A.4**.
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

private theorem reindexVec_reindexVec_symm {ι κ : Type*} (e : ι ≃ κ) (v : EuclideanSpace ℂ κ) :
    reindexVec e (reindexVec e.symm v) = v := by
  ext p; simp [reindexVec_apply]

private theorem reindexVec_symm_reindexVec {ι κ : Type*} (e : ι ≃ κ) (v : EuclideanSpace ℂ ι) :
    reindexVec e.symm (reindexVec e v) = v := by
  ext p; simp [reindexVec_apply]

private theorem reflection_mul4_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Matrix ι ι ℂ} (hA : IsReflection A) (hB : IsReflection B)
    (hC : IsReflection C) (hD : IsReflection D) :
    (A * B * C * D)ᴴ * (A * B * C * D) = 1 := by
  calc (A * B * C * D)ᴴ * (A * B * C * D)
      = D * (C * (B * ((A * A) * (B * (C * D))))) := by
        simp only [conjTranspose_mul, hA.conjTranspose_eq, hB.conjTranspose_eq,
          hC.conjTranspose_eq, hD.conjTranspose_eq, Matrix.mul_assoc]
    _ = D * (C * ((B * B) * (C * D))) := by rw [hA.mul_self, Matrix.one_mul, Matrix.mul_assoc]
    _ = D * ((C * C) * D) := by rw [hB.mul_self, Matrix.one_mul, Matrix.mul_assoc]
    _ = D * D := by rw [hC.mul_self, Matrix.one_mul]
    _ = 1 := hD.mul_self

/-! ### Lemma A.4: Gate-order counterexample & repaired SWAP -/

/-- Ancilla-controlled operator `CTL_{anc}-R` acting on `ι × Bool`: acts as `1` when ancilla is
`false` (`|0⟩`) and as `R` when ancilla is `true` (`|1⟩`). -/
def ctrlAncOp {ι : Type*} [DecidableEq ι] (R : Matrix ι ι ℂ) :
    Matrix (ι × Bool) (ι × Bool) ℂ :=
  fun p q => if p.2 = q.2 then (if p.2 then R p.1 q.1 else (1 : Matrix ι ι ℂ) p.1 q.1) else 0

theorem ctrlAncOp_isReflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : IsReflection R) :
    IsReflection (ctrlAncOp R) := by
  refine IsReflection.of_parts ?_ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [conjTranspose_apply, ctrlAncOp]
    cases a <;> cases b
    · simp only [↓reduceIte, Bool.false_eq_true, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp
    · simp
    · simpa [conjTranspose_apply] using congrFun (congrFun hR.conjTranspose_eq i) j
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    cases a <;> cases b
    · rw [Finset.sum_comm, Fintype.sum_bool]
      simp [ctrlAncOp, Matrix.one_apply]
    · rw [Finset.sum_comm, Fintype.sum_bool]
      simp [ctrlAncOp, Matrix.one_apply]
    · rw [Finset.sum_comm, Fintype.sum_bool]
      simp [ctrlAncOp, Matrix.one_apply]
    · rw [Finset.sum_comm, Fintype.sum_bool]
      have h := congrFun (congrFun hR.mul_self i) j
      simpa [ctrlAncOp, Matrix.mul_apply, Matrix.one_apply] using h

/-- Literal gate-order unitary `U_lit = H (CTL-Z) H (CTL-X)` from Eq. `(\ref{eq:t-def-u})`
(L770), which acts as CNOT on `|·⟩|0⟩` rather than swapping the qubit into the ancilla. -/
noncomputable def psiSwapULiteral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Z : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) * ctrlAncOp Z *
    ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) * ctrlAncOp X

/-- Repaired gate-order extraction unitary `U_rev = (CTL-X) H (CTL-Z) H` (L770 reversed),
which extracts a qubit `(X, Z)` into ancilla `|0⟩` and resets the original qubit to `|0⟩`. -/
noncomputable def psiSwapU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Z : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  ctrlAncOp X * ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) *
    ctrlAncOp Z * ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix)

theorem psiSwapU_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Z : Matrix ι ι ℂ} (hX : IsReflection X) (hZ : IsReflection Z) :
    (psiSwapU X Z)ᴴ * psiSwapU X Z = 1 ∧ psiSwapU X Z * (psiSwapU X Z)ᴴ = 1 := by
  have h1 := ctrlAncOp_isReflection hX
  have h2 := (IsReflection.one (ι := ι)).kronecker hadamardMatrix_isReflection
  have h3 := ctrlAncOp_isReflection hZ
  refine ⟨reflection_mul4_unitary h1 h2 h3 h2, ?_⟩
  have hrev := reflection_mul4_unitary h2 h3 h2 h1
  have heq : (psiSwapU X Z)ᴴ = ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) * ctrlAncOp Z *
      ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) * ctrlAncOp X := by
    simp only [psiSwapU, conjTranspose_mul, h1.conjTranspose_eq, h2.conjTranspose_eq,
      h3.conjTranspose_eq, ← Matrix.mul_assoc]
  calc psiSwapU X Z * (psiSwapU X Z)ᴴ
      = ((psiSwapU X Z)ᴴ)ᴴ * (psiSwapU X Z)ᴴ := by rw [conjTranspose_conjTranspose]
    _ = 1 := by rw [heq]; exact hrev

private theorem psiSwapU_col_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Z : Matrix ι ι ℂ) (i j : ι) (b : Bool) :
    psiSwapU X Z (i, b) (j, false) =
      if b = false then (((2 : ℂ)⁻¹) • (1 + Z)) i j
      else (X * (((2 : ℂ)⁻¹) • (1 - Z))) i j := by
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 2⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  let Hmat : Matrix (ι × Bool) (ι × Bool) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix
  have hHZ (r s : ι) (a u : Bool) :
      (Hmat * ctrlAncOp Z) (r, a) (s, u) =
        Gate.hadamardMatrix a u * (if u then Z r s else (1 : Matrix ι ι ℂ) r s) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Fintype.sum_bool]
      cases u <;> simp [Hmat, kroneckerMap_apply, ctrlAncOp]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Hmat, kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr')]
    · intro hn; exact absurd (Finset.mem_univ r) hn
  let M_HZH : Matrix (ι × Bool) (ι × Bool) ℂ :=
    fun p q =>
      if p.2 = q.2 then (((2 : ℂ)⁻¹) • (1 + Z)) p.1 q.1
      else (((2 : ℂ)⁻¹) • (1 - Z)) p.1 q.1
  have hHZH : Hmat * ctrlAncOp Z * Hmat = M_HZH := by
    ext ⟨r, a⟩ ⟨s, c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Fintype.sum_bool, hHZ, hHZ]
      cases a <;> cases c <;>
        simp [Hmat, M_HZH, kroneckerMap_apply, Gate.hadamardMatrix, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
        ring_nf <;> rw [hsq2] <;> ring
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Hmat, kroneckerMap_apply, Matrix.one_apply_ne hs']
    · intro hn; exact absurd (Finset.mem_univ s) hn
  have hU_eq : psiSwapU X Z = ctrlAncOp X * M_HZH := by
    rw [← hHZH]; simp only [psiSwapU, Hmat, Matrix.mul_assoc]
  rw [hU_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  cases b
  · rw [Finset.sum_eq_single i]
    · rw [Fintype.sum_bool]
      simp [ctrlAncOp, M_HZH]
    · intro k _ hk
      refine Finset.sum_eq_zero fun w _ => ?_
      cases w <;> simp [ctrlAncOp, Matrix.one_apply_ne (Ne.symm hk)]
    · intro hn; exact absurd (Finset.mem_univ i) hn
  · simp_rw [Fintype.sum_bool]
    simp [ctrlAncOp, M_HZH, Matrix.mul_apply]

/-- **Counterexample to literal Lemma A.4 Eq. `(\ref{eq:t-def-u})` L770** (`arXiv:1610.00771`,
`main.tex:770,793`):
For `n = 1` and any `θ` with `sin(2θ) ≠ 0` (e.g., `θ = π/4` or `π/6`), using the literal gate
order `U_lit = H (CTL-Z) H (CTL-X)` on `|ψ_θ⟩_{AB} ⊗ |ψ_θ⟩_{A'_1 A'_2} ⊗ |00⟩_{A'' B''}` with
exact Paulis `(σ^x, σ^z)` (`ε = 0`) yields `‖(S_lit - S'_lit)|ψ'⟩‖ = |sin(2θ)| > 0`, refuting
Eq. `(\ref{eq:swap-switch})` (`O(ε)`). -/
theorem psi_swap_literal_gate_order_counterexample {θ : ℝ} (hsin : Real.sin (2 * θ) ≠ 0) :
    let U := psiSwapULiteral pauliX pauliZ
    let swapAnc1 : Matrix ((Bool × Bool) × (Bool × Bool)) ((Bool × Bool) × (Bool × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0
    let S_lit : Matrix (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool))
        (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) ℂ :=
      (((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) * swapAnc1 * (U ⊗ₖ 1)) ⊗ₖ
        (1 : Matrix (Bool × Bool) _ ℂ))
    let swapAnc2 : Matrix (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool))
        (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.2.2 ∧
        p.2.1 = q.2.1 ∧ p.2.2 = q.1.2.2 then 1 else 0
    let S'_lit : Matrix (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool))
        (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) ℂ :=
      ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ Uᴴ) * swapAnc2 *
        ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U)
    let ψ_ext : EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) :=
      WithLp.toLp 2 fun p =>
        (psiTheta θ).ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp p.1.2 *
          (if p.1.1.2 = false ∧ p.2.2 = false then 1 else 0)
    ‖ψ_ext‖ = 1 ∧
    0 < ‖applyOp S_lit ψ_ext - applyOp S'_lit ψ_ext‖ := by
  dsimp only
  set U := psiSwapULiteral pauliX pauliZ
  -- Compute exact action of U_lit = H (CTL-Z) H (CTL-X) on basis vectors |c, d⟩:
  -- U_lit |c, d⟩ = |c ^^ d, c⟩.
  have hU_entry (a b c d : Bool) :
      U (a, b) (c, d) = if a = (c ^^ d) ∧ b = c then 1 else 0 := by
    have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    simp only [U, psiSwapULiteral, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      kroneckerMap_apply, ctrlAncOp, Gate.hadamardMatrix, pauliX_apply, pauliZ_apply,
      Matrix.one_apply]
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp <;> ring_nf <;> rw [hsq2] <;> norm_num
  have hUh_entry (a b c d : Bool) :
      Uᴴ (a, b) (c, d) = if c = (a ^^ b) ∧ d = a then 1 else 0 := by
    rw [conjTranspose_apply, hU_entry]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · have hsq : ‖(WithLp.toLp 2 fun p : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool) =>
        (psiTheta θ).ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp p.1.2 *
          (if p.1.1.2 = false ∧ p.2.2 = false then (1 : ℂ) else 0))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, psiTheta_apply]
      simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, false_and, and_false, and_self,
        mul_zero, mul_one, zero_mul, norm_zero, zero_pow two_ne_zero, add_zero, zero_add,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsc := Real.cos_sq_add_sin_sq θ
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  · -- Check the single entry (((true, true), (false, true)), (false, false)):
    -- S_lit gives cos θ * sin θ while S'_lit gives 0 (since S'_lit preserves a'' = false).
    set idx : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool) :=
      (((true, true), (false, true)), (false, false))
    let swapAnc1 : Matrix ((Bool × Bool) × (Bool × Bool)) ((Bool × Bool) × (Bool × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0
    let swapAnc2 : Matrix (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool))
        (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.2.2 ∧
        p.2.1 = q.2.1 ∧ p.2.2 = q.1.2.2 then 1 else 0
    let ψ_ext : EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) :=
      WithLp.toLp 2 fun p =>
        (psiTheta θ).ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp p.1.2 *
          (if p.1.1.2 = false ∧ p.2.2 = false then 1 else 0)
    have hL_idx :
        (applyOp (((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) * swapAnc1 * (U ⊗ₖ 1)) ⊗ₖ
          (1 : Matrix (Bool × Bool) _ ℂ)) ψ_ext).ofLp idx =
        (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
      have hfac : (((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) * swapAnc1 * (U ⊗ₖ 1)) ⊗ₖ
            (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) =
          ((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) *
            (swapAnc1 ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) *
            ((U ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) := by
        simp only [← mul_kronecker_mul, Matrix.mul_one]
      rw [hfac, applyOp_mul, applyOp_mul]
      have hstep1 (v : EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool))) :
          (applyOp ((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ))
            v).ofLp idx = v.ofLp (((false, true), (false, true)), (false, false)) := by
        rw [applyOp_apply, mulVec, dotProduct, Finset.sum_eq_single (((false, true), (false, true)),
          (false, false))]
        · simp [idx, kroneckerMap_apply, conjTranspose_apply, hU_entry]
        · intro q _ hq
          rcases q with ⟨⟨⟨c, d⟩, a'⟩, b⟩
          by_cases h1 : (c = false ∧ d = true) ∧ a' = (false, true) ∧ b = (false, false)
          · exfalso; apply hq
            rcases h1 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
          · rw [kroneckerMap_apply, kroneckerMap_apply, conjTranspose_apply, hU_entry]
            by_cases hcd : c = false ∧ d = true
            · rcases hcd with ⟨rfl, rfl⟩
              by_cases ha' : (false, true) = a'
              · subst ha'
                have hb : (false, false) ≠ b := fun g => h1 ⟨⟨rfl, rfl⟩, rfl, g.symm⟩
                simp [idx, hb]
              · simp [idx, Matrix.one_apply, ha']
            · have hne : ¬ (c = (true ^^ true) ∧ d = true) := by
                simpa using hcd
              dsimp only [idx]
              rw [ite_eq_right hne, star_zero, zero_mul, zero_mul, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      have hstep2 (v : EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool))) :
          (applyOp (swapAnc1 ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) v).ofLp
            (((false, true), (false, true)), (false, false)) =
          v.ofLp (((false, false), (true, true)), (false, false)) := by
        rw [applyOp_apply, mulVec, dotProduct, Finset.sum_eq_single (((false, false), (true, true)),
          (false, false))]
        · rw [kroneckerMap_apply]
          simp [swapAnc1]
        · intro q _ hq
          rcases q with ⟨⟨⟨a, a''⟩, ⟨a1, a2⟩⟩, b⟩
          rw [kroneckerMap_apply]
          by_cases h1 : (false = a ∧ true = a1 ∧ false = a'' ∧ true = a2) ∧ (false, false) = b
          · exfalso; apply hq
            rcases h1 with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
          · by_cases ha : false = a ∧ true = a1 ∧ false = a'' ∧ true = a2
            · have hb : (false, false) ≠ b := fun g => h1 ⟨ha, g⟩
              rcases ha with ⟨rfl, rfl, rfl, rfl⟩
              simp only [Matrix.one_apply, hb, ↓reduceIte, mul_zero, zero_mul]
            · simp only [swapAnc1, ha, ↓reduceIte, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      have hstep3 :
          (applyOp ((U ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ))
            ψ_ext).ofLp (((false, false), (true, true)), (false, false)) =
          (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
        rw [applyOp_apply, mulVec, dotProduct, Finset.sum_eq_single (((false, false), (true, true)),
          (false, false))]
        · simp [kroneckerMap_apply, hU_entry, ψ_ext, psiTheta_apply]
        · intro q _ hq
          rcases q with ⟨⟨⟨c, d⟩, a'⟩, b⟩
          rw [kroneckerMap_apply, kroneckerMap_apply, hU_entry]
          by_cases hcd : false = (c ^^ d) ∧ false = c
          · rcases hcd with ⟨h1, h2⟩
            have hc : c = false := h2.symm
            subst hc
            have hd : d = false := by
              cases d
              · rfl
              · exact absurd h1 (by decide)
            subst hd
            by_cases ha' : (true, true) = a'
            · subst ha'
              have hb : (false, false) ≠ b := fun g => hq (by rw [g])
              simp [hb]
            · simp [ha']
          · simp only [hcd, ↓reduceIte, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [hstep1, hstep2, hstep3]
    have hR_idx :
        (applyOp (((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ Uᴴ) * swapAnc2 *
          ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U)) ψ_ext).ofLp idx = 0 := by
      rw [applyOp_mul, applyOp_mul]
      have hzero (v : EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)))
          (hv : ∀ a' b, v.ofLp (((true, true), a'), b) = 0) :
          (applyOp ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ Uᴴ) v).ofLp idx = 0 := by
        rw [applyOp_apply, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨⟨p1, a'⟩, b⟩
        by_cases hp : ((true, true), (false, true)) = (p1, a')
        · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          rw [hv, mul_zero]
        · simp [idx, kroneckerMap_apply, hp]
      apply hzero
      intro a' b
      rw [applyOp_apply, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨⟨p1, a''⟩, b'⟩
      by_cases hp : (true, true) = p1
      · subst hp
        have hstep : (applyOp ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U) ψ_ext).ofLp
            (((true, true), a''), b') = 0 := by
          rw [applyOp_apply, mulVec, dotProduct]
          refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨⟨r1, ra⟩, rb⟩
          by_cases hr : ((true, true), a'') = (r1, ra)
          · rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
            simp [ψ_ext]
          · simp [kroneckerMap_apply, hr]
        rw [hstep, mul_zero]
      · simp [swapAnc2, hp]
    have hge : ‖(Real.cos θ : ℂ) * (Real.sin θ : ℂ)‖ ≤
        ‖applyOp (((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) * swapAnc1 * (U ⊗ₖ 1)) ⊗ₖ
            (1 : Matrix (Bool × Bool) _ ℂ)) ψ_ext -
          applyOp (((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ Uᴴ) * swapAnc2 *
            ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U)) ψ_ext‖ := by
      have hcomp := PiLp.norm_apply_le
        (applyOp (((Uᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) * swapAnc1 * (U ⊗ₖ 1)) ⊗ₖ
            (1 : Matrix (Bool × Bool) _ ℂ)) ψ_ext -
          applyOp (((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ Uᴴ) * swapAnc2 *
            ((1 : Matrix ((Bool × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U)) ψ_ext) idx
      rw [PiLp.sub_apply, hL_idx, hR_idx, sub_zero] at hcomp
      exact hcomp
    have hcs_pos : 0 < ‖(Real.cos θ : ℂ) * (Real.sin θ : ℂ)‖ := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_pos]
      intro h0
      apply hsin
      rw [Real.sin_two_mul]
      linarith
    exact lt_of_lt_of_le hcs_pos hge

/-- **Repaired Lemma A.4** (`\label{lem:psiswap}`, Appendix A.1, L770–801):
Using the reversed gate order `U_rev = (CTL-X) H (CTL-Z) H` (`psiSwapU`), on the ancilla-extended
state `|ψ⟩_{AB} ⊗ |00⟩_{A''B''}` satisfying Eq. (A.1)–(A.3):
1. `(U_A ⊗ U_B) (|ψ⟩ ⊗ |00⟩)` is within `ε` of `|junk⟩_{AB} ⊗ |ψ_θ⟩_{A''B''}` (Eq. `eq:t-u-pst`),
2. `‖(S_rev - S'_rev) |ψ_ext⟩‖ ≤ 2 ε` (Eq. `eq:swap-switch`),
3. for any reflection `P` with `‖[P, X_A] |ψ⟩‖ ≤ ε` and `‖[P, Z_A] |ψ⟩‖ ≤ ε`,
   `‖[U_A, P ⊗ 1] (|ψ⟩ ⊗ |00⟩)‖ ≤ 3 ε` (proving Eq. `eq:swap-t-com`). -/
theorem psi_swap_lemma (θ : ℝ) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (X_A Z_A : Matrix ιA ιA ℂ) (X_B Z_B : Matrix ιB ιB ℂ)
    (hXA : IsReflection X_A) (hZA : IsReflection Z_A)
    (hXB : IsReflection X_B) (hZB : IsReflection Z_B)
    (hantiA : anticommutator X_A Z_A = 0) (hantiB : anticommutator X_B Z_B = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstabZ : ‖applyOp (Z_A ⊗ₖ Z_B) ψ - ψ‖ ≤ ε)
    (hstabX : ‖applyOp ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) -
      (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B)) ψ‖ ≤ ε) :
    let U_A := psiSwapU X_A Z_A
    let U_B := psiSwapU X_B Z_B
    let ψ_00 : EuclideanSpace ℂ ((ιA × Bool) × (ιB × Bool)) :=
      WithLp.toLp 2 fun p => if p.1.2 = false ∧ p.2.2 = false then ψ.ofLp (p.1.1, p.2.1) else 0
    let swapAnc1 : Matrix ((ιA × Bool) × (Bool × Bool)) ((ιA × Bool) × (Bool × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0
    let S_rev : Matrix (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool))
        (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ℂ :=
      (((U_Aᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) * swapAnc1 * (U_A ⊗ₖ 1)) ⊗ₖ
        (1 : Matrix (ιB × Bool) _ ℂ))
    let swapAnc2 : Matrix (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool))
        (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.2.2 ∧
        p.2.1 = q.2.1 ∧ p.2.2 = q.1.2.2 then 1 else 0
    let S'_rev : Matrix (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool))
        (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ℂ :=
      ((1 : Matrix ((ιA × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U_Bᴴ) * swapAnc2 *
        ((1 : Matrix ((ιA × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ U_B)
    let ψ_ext : EuclideanSpace ℂ (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) :=
      WithLp.toLp 2 fun p =>
        ψ.ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp p.1.2 *
          (if p.1.1.2 = false ∧ p.2.2 = false then 1 else 0)
    (∃ junk : EuclideanSpace ℂ (ιA × ιB), ‖junk‖ = 1 ∧
      ‖applyOp (U_A ⊗ₖ U_B) ψ_00 -
        reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool)
          (tensorVec junk (psiTheta θ))‖ ≤ ε) ∧
    ‖applyOp S_rev ψ_ext - applyOp S'_rev ψ_ext‖ ≤ 2 * ε ∧
    (∀ (P : Matrix ιA ιA ℂ), IsReflection P →
      ‖applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε →
      ‖applyOp (commutator P Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε →
      ‖applyOp (commutator U_A (P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ
        (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00‖ ≤ 3 * ε) := by
  classical
  dsimp only
  let U_A := psiSwapU X_A Z_A
  let U_B := psiSwapU X_B Z_B
  let ψ_00 : EuclideanSpace ℂ ((ιA × Bool) × (ιB × Bool)) :=
    WithLp.toLp 2 fun p => if p.1.2 = false ∧ p.2.2 = false then ψ.ofLp (p.1.1, p.2.1) else 0
  -- Part 1: Eq. (eq:t-u-pst) using 1-qubit Stone–von Neumann + psi_stabilized_eq_a3
  have hpart1 : ∃ junk : EuclideanSpace ℂ (ιA × ιB), ‖junk‖ = 1 ∧
      ‖applyOp (U_A ⊗ₖ U_B) ψ_00 -
        reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool)
          (tensorVec junk (psiTheta θ))‖ ≤ ε := by
    obtain ⟨L_A, W_A, hUA1, hUA2, hUAX, hUAZ⟩ := exists_unitary_of_pauli_reflections
      (n := 1) (fun _ => X_A) (fun _ => Z_A) (fun _ => hXA) (fun _ => hZA) (fun _ => hantiA)
      (fun a b hab => absurd (Subsingleton.elim a b) hab)
      (fun a b hab => absurd (Subsingleton.elim a b) hab)
      (fun a b hab => absurd (Subsingleton.elim a b) hab)
    obtain ⟨L_B, W_B, hUB1, hUB2, hUBX, hUBZ⟩ := exists_unitary_of_pauli_reflections
      (n := 1) (fun _ => X_B) (fun _ => Z_B) (fun _ => hXB) (fun _ => hZB) (fun _ => hantiB)
      (fun a b hab => absurd (Subsingleton.elim a b) hab)
      (fun a b hab => absurd (Subsingleton.elim a b) hab)
      (fun a b hab => absurd (Subsingleton.elim a b) hab)
    let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    let V_A : Matrix (Bool × L_A) ιA ℂ :=
      W_A.submatrix (Equiv.prodCongr e1.symm (Equiv.refl L_A)) id
    let V_B : Matrix (Bool × L_B) ιB ℂ :=
      W_B.submatrix (Equiv.prodCongr e1.symm (Equiv.refl L_B)) id
    have hVA1 : V_Aᴴ * V_A = 1 := by
      ext a b
      have h := congrFun (congrFun hUA1 a) b
      rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodCongr e1.symm (Equiv.refl L_A))] at h
      simpa [V_A, conjTranspose_apply, Matrix.mul_apply] using h
    have hVA2 : V_A * V_Aᴴ = 1 := by
      ext ⟨a, l⟩ ⟨b, l'⟩
      simpa [V_A, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        e1.symm.injective.eq_iff] using congrFun (congrFun hUA2 (e1.symm a, l)) (e1.symm b, l')
    have hVB1 : V_Bᴴ * V_B = 1 := by
      ext a b
      have h := congrFun (congrFun hUB1 a) b
      rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodCongr e1.symm (Equiv.refl L_B))] at h
      simpa [V_B, conjTranspose_apply, Matrix.mul_apply] using h
    have hVB2 : V_B * V_Bᴴ = 1 := by
      ext ⟨a, l⟩ ⟨b, l'⟩
      simpa [V_B, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        e1.symm.injective.eq_iff] using congrFun (congrFun hUB2 (e1.symm a, l)) (e1.symm b, l')
    have hq1 (M : Matrix Bool Bool ℂ) (a b : Bool) :
        qubitOp 1 0 M (e1.symm a) (e1.symm b) = M a b := by simp [qubitOp_apply, e1]
    have hVAX : V_A * X_A * V_Aᴴ = pauliX ⊗ₖ (1 : Matrix L_A L_A ℂ) := by
      ext ⟨a, l⟩ ⟨b, l'⟩
      simpa [V_A, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using
        congrFun (congrFun (hUAX 0) (e1.symm a, l)) (e1.symm b, l')
    have hVAZ : V_A * Z_A * V_Aᴴ = pauliZ ⊗ₖ (1 : Matrix L_A L_A ℂ) := by
      ext ⟨a, l⟩ ⟨b, l'⟩
      simpa [V_A, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using
        congrFun (congrFun (hUAZ 0) (e1.symm a, l)) (e1.symm b, l')
    have hVBX : V_B * X_B * V_Bᴴ = pauliX ⊗ₖ (1 : Matrix L_B L_B ℂ) := by
      ext ⟨a, l⟩ ⟨b, l'⟩
      simpa [V_B, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using
        congrFun (congrFun (hUBX 0) (e1.symm a, l)) (e1.symm b, l')
    have hVBZ : V_B * Z_B * V_Bᴴ = pauliZ ⊗ₖ (1 : Matrix L_B L_B ℂ) := by
      ext ⟨a, l⟩ ⟨b, l'⟩
      simpa [V_B, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, hq1] using
        congrFun (congrFun (hUBZ 0) (e1.symm a, l)) (e1.symm b, l')
    let e := Equiv.prodProdProdComm Bool L_A Bool L_B
    let φ : EuclideanSpace ℂ ((Bool × Bool) × (L_A × L_B)) :=
      reindexVec e (applyOp (V_A ⊗ₖ V_B) ψ)
    have hVAB1 : (V_A ⊗ₖ V_B)ᴴ * (V_A ⊗ₖ V_B) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hVA1, hVB1, one_kronecker_one]
    have hφ_norm : ‖φ‖ = 1 := by rw [norm_reindexVec, norm_applyOp_of_isometry hVAB1, hψ]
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
        · intro q _ hq
          rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq), mul_zero, zero_mul]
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
        show φ = reindexVec e (applyOp (V_A ⊗ₖ V_B) ψ) from rfl, hcomm_e, hcomm_e,
        ← reindexVec_smul, ← reindexVec_smul, ← reindexVec_sub, norm_reindexVec,
        ← applyOp_mul, ← applyOp_mul]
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
    obtain ⟨φ', hφ', hclose⟩ := psi_stabilized_eq_a3 θ hφ_norm hε hZ_φ hX_φ
    let ket00 : EuclideanSpace ℂ (Bool × Bool) :=
      WithLp.toLp 2 fun p => if p = (false, false) then 1 else 0
    have hket00 : ‖ket00‖ = 1 := by
      have hsq : ‖ket00‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [ket00]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let junk : EuclideanSpace ℂ (ιA × ιB) :=
      applyOp (V_Aᴴ ⊗ₖ V_Bᴴ) (reindexVec e.symm (tensorVec ket00 φ'))
    have hVAB2 : (V_Aᴴ ⊗ₖ V_Bᴴ)ᴴ * (V_Aᴴ ⊗ₖ V_Bᴴ) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
        ← mul_kronecker_mul, hVA2, hVB2, one_kronecker_one]
    have hjunk : ‖junk‖ = 1 := by
      rw [norm_applyOp_of_isometry hVAB2, norm_reindexVec, norm_tensorVec, hket00, hφ', one_mul]
    refine ⟨junk, hjunk, ?_⟩
    let ψ_ideal : EuclideanSpace ℂ (ιA × ιB) :=
      applyOp (V_Aᴴ ⊗ₖ V_Bᴴ) (reindexVec e.symm (tensorVec (psiTheta θ) φ'))
    let ψ_ideal_00 : EuclideanSpace ℂ ((ιA × Bool) × (ιB × Bool)) :=
      WithLp.toLp 2 fun p =>
        if p.1.2 = false ∧ p.2.2 = false then ψ_ideal.ofLp (p.1.1, p.2.1) else 0
    -- Compute (U_A ⊗ U_B) ψ_ideal_00 = |junk⟩ ⊗ |ψ_θ⟩ directly via hU_col_false
    have hU_ideal : applyOp (U_A ⊗ₖ U_B) ψ_ideal_00 =
        reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool) (tensorVec junk (psiTheta θ)) := by
      let E (b : Bool) : Matrix Bool Bool ℂ := fun a a' => if a = false ∧ a' = b then 1 else 0
      let M_A (b : Bool) : Matrix ιA ιA ℂ :=
        if b = false then ((2 : ℂ)⁻¹) • (1 + Z_A) else X_A * (((2 : ℂ)⁻¹) • (1 - Z_A))
      let M_B (b : Bool) : Matrix ιB ιB ℂ :=
        if b = false then ((2 : ℂ)⁻¹) • (1 + Z_B) else X_B * (((2 : ℂ)⁻¹) • (1 - Z_B))
      have hE_eq (b : Bool) :
          (if b = false then ((2 : ℂ)⁻¹) • (1 + pauliZ)
            else pauliX * (((2 : ℂ)⁻¹) • (1 - pauliZ))) = E b := by
        ext a a'
        cases b <;> cases a <;> cases a' <;>
          simp [E, Matrix.mul_apply, pauliX_apply, pauliZ_apply] <;> norm_num
      have hMA_conj (b : Bool) : M_A b * V_Aᴴ = V_Aᴴ * (E b ⊗ₖ (1 : Matrix L_A L_A ℂ)) := by
        have h1 : V_A * M_A b * V_Aᴴ = E b ⊗ₖ (1 : Matrix L_A L_A ℂ) := by
          cases b
          · dsimp only [M_A]; simp only [↓reduceIte]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
              hVA2, hVAZ, ← one_kronecker_one, ← add_kronecker, ← smul_kronecker]
            congr 1; simpa using hE_eq false
          · dsimp only [M_A]; simp only [Bool.true_eq_false, ↓reduceIte]
            rw [show V_A * (X_A * (((2 : ℂ)⁻¹) • (1 - Z_A))) * V_Aᴴ =
                (V_A * X_A * V_Aᴴ) * (V_A * (((2 : ℂ)⁻¹) • (1 - Z_A)) * V_Aᴴ) by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc V_Aᴴ V_A, hVA1, Matrix.one_mul]]
            rw [hVAX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.sub_mul, hVA2, hVAZ, ← one_kronecker_one, ← sub_kronecker, ← smul_kronecker,
              ← mul_kronecker_mul, Matrix.mul_one]
            congr 1; simpa using hE_eq true
        calc M_A b * V_Aᴴ = (V_Aᴴ * V_A) * (M_A b * V_Aᴴ) := by rw [hVA1, Matrix.one_mul]
          _ = V_Aᴴ * (V_A * M_A b * V_Aᴴ) := by simp only [Matrix.mul_assoc]
          _ = V_Aᴴ * (E b ⊗ₖ 1) := by rw [h1]
      have hMB_conj (b : Bool) : M_B b * V_Bᴴ = V_Bᴴ * (E b ⊗ₖ (1 : Matrix L_B L_B ℂ)) := by
        have h1 : V_B * M_B b * V_Bᴴ = E b ⊗ₖ (1 : Matrix L_B L_B ℂ) := by
          cases b
          · dsimp only [M_B]; simp only [↓reduceIte]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
              hVB2, hVBZ, ← one_kronecker_one, ← add_kronecker, ← smul_kronecker]
            congr 1; simpa using hE_eq false
          · dsimp only [M_B]; simp only [Bool.true_eq_false, ↓reduceIte]
            rw [show V_B * (X_B * (((2 : ℂ)⁻¹) • (1 - Z_B))) * V_Bᴴ =
                (V_B * X_B * V_Bᴴ) * (V_B * (((2 : ℂ)⁻¹) • (1 - Z_B)) * V_Bᴴ) by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc V_Bᴴ V_B, hVB1, Matrix.one_mul]]
            rw [hVBX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.sub_mul, hVB2, hVBZ, ← one_kronecker_one, ← sub_kronecker, ← smul_kronecker,
              ← mul_kronecker_mul, Matrix.mul_one]
            congr 1; simpa using hE_eq true
        calc M_B b * V_Bᴴ = (V_Bᴴ * V_B) * (M_B b * V_Bᴴ) := by rw [hVB1, Matrix.one_mul]
          _ = V_Bᴴ * (V_B * M_B b * V_Bᴴ) := by simp only [Matrix.mul_assoc]
          _ = V_Bᴴ * (E b ⊗ₖ 1) := by rw [h1]
      ext ⟨⟨iA, bA⟩, ⟨iB, bB⟩⟩
      have hLHS : (applyOp (U_A ⊗ₖ U_B) ψ_ideal_00).ofLp ((iA, bA), (iB, bB)) =
          (applyOp (M_A bA ⊗ₖ M_B bB) ψ_ideal).ofLp (iA, iB) := by
        simp only [applyOp_apply, mulVec, dotProduct, ψ_ideal_00, kroneckerMap_apply]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Bool.true_eq_false, ↓reduceIte, false_and, and_false, and_self, mul_zero,
          add_zero, zero_add, Finset.sum_const_zero, U_A, U_B, psiSwapU_col_false]
        dsimp only [M_A, M_B]
        cases bA <;> cases bB <;> simp
      rw [hLHS]
      have hact : applyOp (M_A bA ⊗ₖ M_B bB) ψ_ideal =
          ((psiTheta θ).ofLp (bA, bB)) • junk := by
        dsimp only [ψ_ideal, junk]
        rw [← applyOp_mul, ← mul_kronecker_mul, hMA_conj bA, hMB_conj bB, mul_kronecker_mul,
          applyOp_mul]
        have hstep : applyOp ((E bA ⊗ₖ (1 : Matrix L_A L_A ℂ)) ⊗ₖ
              (E bB ⊗ₖ (1 : Matrix L_B L_B ℂ))) (reindexVec e.symm (tensorVec (psiTheta θ) φ')) =
            ((psiTheta θ).ofLp (bA, bB)) • reindexVec e.symm (tensorVec ket00 φ') := by
          have h1 := hcomm_e (E bA) (E bB) (reindexVec e.symm (tensorVec (psiTheta θ) φ'))
          rw [reindexVec_reindexVec_symm] at h1
          have h2 : applyOp ((E bA ⊗ₖ E bB) ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ))
              (tensorVec (psiTheta θ) φ') =
              ((psiTheta θ).ofLp (bA, bB)) • tensorVec ket00 φ' := by
            ext ⟨⟨a, b⟩, l⟩
            simp only [applyOp_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul,
              tensorVec_apply, ket00]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single bA]
            · rw [Finset.sum_eq_single bB]
              · rw [Finset.sum_eq_single l]
                · rw [kroneckerMap_apply, kroneckerMap_apply]
                  simp only [E, Matrix.one_apply_eq, mul_one]
                  cases a <;> cases b <;> simp
                · intro l' _ hl'
                  simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hl')]
                · intro hn; exact absurd (Finset.mem_univ l) hn
              · intro b' _ hb'
                refine Finset.sum_eq_zero fun l' _ => ?_
                rw [kroneckerMap_apply, kroneckerMap_apply]
                simp [E, hb']
              · intro hn; exact absurd (Finset.mem_univ bB) hn
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun l' _ => ?_
              rw [kroneckerMap_apply, kroneckerMap_apply]
              simp [E, ha']
            · intro hn; exact absurd (Finset.mem_univ bA) hn
          rw [h2] at h1
          have h3 := congrArg (reindexVec e.symm) h1
          rw [reindexVec_symm_reindexVec, reindexVec_smul] at h3
          exact h3.symm
        rw [hstep, applyOp_map_smul]
      rw [hact, PiLp.smul_apply, smul_eq_mul, reindexVec_apply, tensorVec_apply]
      simp [Equiv.prodProdProdComm, mul_comm]
    rw [← hU_ideal, ← applyOp_map_sub]
    have hUAB_iso : (U_A ⊗ₖ U_B)ᴴ * (U_A ⊗ₖ U_B) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, (psiSwapU_unitary hXA hZA).1,
        (psiSwapU_unitary hXB hZB).1, one_kronecker_one]
    rw [norm_applyOp_of_isometry hUAB_iso]
    have hpad_norm : ‖ψ_00 - ψ_ideal_00‖ = ‖ψ - ψ_ideal‖ := by
      have hsq : ‖ψ_00 - ψ_ideal_00‖ ^ 2 = ‖ψ - ψ_ideal‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, PiLp.sub_apply]
        simp [ψ_00, ψ_ideal_00]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hpad_norm]
    have hrot : ‖ψ - ψ_ideal‖ = ‖φ - tensorVec (psiTheta θ) φ'‖ := by
      rw [← norm_applyOp_of_isometry hVAB1 (ψ - ψ_ideal), applyOp_map_sub, ← norm_reindexVec e]
      rw [reindexVec_sub]
      congr 2
      dsimp only [ψ_ideal]
      rw [← applyOp_mul, ← mul_kronecker_mul, hVA2, hVB2, one_kronecker_one, applyOp_one,
        reindexVec_reindexVec_symm]
    rw [hrot]; exact hclose
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part 2: Eq. (eq:swap-switch): ‖(S_rev - S'_rev) ψ_ext‖ ≤ 2 ε
    obtain ⟨junk, _, hjunk_close⟩ := hpart1
    let swapAnc1 : Matrix ((ιA × Bool) × (Bool × Bool)) ((ιA × Bool) × (Bool × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0
    let swapAnc2 : Matrix (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool))
        (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ℂ :=
      fun p q => if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.2.2 ∧
        p.2.1 = q.2.1 ∧ p.2.2 = q.1.2.2 then 1 else 0
    let ψ_ext : EuclideanSpace ℂ (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) :=
      WithLp.toLp 2 fun p =>
        ψ.ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp p.1.2 *
          (if p.1.1.2 = false ∧ p.2.2 = false then 1 else 0)
    let W : Matrix (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool))
        (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ℂ :=
      (U_A ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ⊗ₖ U_B
    have hW1 : Wᴴ * W = 1 := by
      simp only [W, U_A, U_B, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.mul_one, (psiSwapU_unitary hXA hZA).1, (psiSwapU_unitary hXB hZB).1,
        one_kronecker_one]
    have hWS1 : W * (((U_Aᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) * swapAnc1 * (U_A ⊗ₖ 1)) ⊗ₖ
        (1 : Matrix (ιB × Bool) _ ℂ)) =
        (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) _ ℂ)) * W := by
      simp only [W, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      congr 1
      rw [← Matrix.mul_assoc (U_A ⊗ₖ _), ← Matrix.mul_assoc (U_A ⊗ₖ _), ← mul_kronecker_mul,
        (psiSwapU_unitary hXA hZA).2, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]
    have hWS2 : W * (((1 : Matrix ((ιA × Bool) × (Bool × Bool)) ((ιA × Bool) × (Bool × Bool)) ℂ) ⊗ₖ
          U_Bᴴ) * swapAnc2 *
        ((1 : Matrix ((ιA × Bool) × (Bool × Bool)) ((ιA × Bool) × (Bool × Bool)) ℂ) ⊗ₖ U_B)) =
        swapAnc2 * W := by
      have hleft :
          W * ((1 : Matrix ((ιA × Bool) × (Bool × Bool)) ((ιA × Bool) × (Bool × Bool)) ℂ) ⊗ₖ U_Bᴴ) =
          (U_A ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) ⊗ₖ (1 : Matrix (ιB × Bool) _ ℂ) := by
        simp only [W, ← mul_kronecker_mul, Matrix.mul_one]
        rw [show U_B * U_Bᴴ = 1 from (psiSwapU_unitary hXB hZB).2]
      have hcomm : ((U_A ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) ⊗ₖ (1 : Matrix (ιB × Bool) _ ℂ)) *
          swapAnc2 = swapAnc2 * ((U_A ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) ⊗ₖ
          (1 : Matrix (ιB × Bool) _ ℂ)) := by
        ext ⟨⟨p1, ⟨a1, a2⟩⟩, ⟨iB, b''⟩⟩ ⟨⟨q1, ⟨c1, c2⟩⟩, ⟨jB, d''⟩⟩
        rw [Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_single ((q1, (a1, a2)), (iB, b'')),
          Finset.sum_eq_single ((p1, (a1, b'')), (iB, a2))]
        · simp only [kroneckerMap_apply, Matrix.one_apply, swapAnc2, ↓reduceIte, mul_one, one_mul,
            true_and]
          by_cases h : a1 = c1 ∧ b'' = c2 ∧ iB = jB ∧ a2 = d''
          · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
          · have hL : ¬ (a1 = c1 ∧ a2 = d'' ∧ iB = jB ∧ b'' = c2) := fun g =>
              h ⟨g.1, g.2.2.2, g.2.2.1, g.2.1⟩
            simp only [hL, ↓reduceIte, mul_zero]
            split_ifs with h1 h2
            · exfalso
              rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact h ⟨rfl, rfl, rfl, rfl⟩
            · simp
            · simp
            · simp
        · intro ⟨⟨r1, ⟨r2, r3⟩⟩, ⟨r4, r5⟩⟩ _ hr
          have hne : ¬ (p1 = r1 ∧ a1 = r2 ∧ a2 = r5 ∧ iB = r4 ∧ b'' = r3) := fun g =>
            hr (by rcases g with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl)
          simp only [swapAnc2, hne, ↓reduceIte, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
        · intro ⟨⟨r1, ⟨r2, r3⟩⟩, ⟨r4, r5⟩⟩ _ hr
          rw [kroneckerMap_apply, kroneckerMap_apply]
          by_cases h1 : (a1, a2) = (r2, r3)
          · by_cases h2 : (iB, b'') = (r4, r5)
            · have h3 : r1 ≠ q1 := fun g => hr (by
                rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                rw [g])
              simp only [swapAnc2, h3, false_and, ↓reduceIte, mul_zero]
            · simp only [Matrix.one_apply, h2, ↓reduceIte, mul_zero, zero_mul]
          · simp only [Matrix.one_apply, h1, ↓reduceIte, mul_zero, zero_mul]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, hleft, hcomm, Matrix.mul_assoc]
      congr 1
      simp only [W, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    let targ_ext : EuclideanSpace ℂ (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) :=
      WithLp.toLp 2 fun p =>
        junk.ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp (p.1.1.2, p.2.2) * (psiTheta θ).ofLp p.1.2
    have hW_close : ‖applyOp W ψ_ext - targ_ext‖ ≤ ε := by
      have hslice (c : Bool × Bool) (pA : ιA × Bool) (pB : ιB × Bool) :
          (applyOp W ψ_ext - targ_ext).ofLp ((pA, c), pB) =
            (psiTheta θ).ofLp c *
              (applyOp (U_A ⊗ₖ U_B) ψ_00 -
                reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool)
                  (tensorVec junk (psiTheta θ))).ofLp (pA, pB) := by
        simp only [PiLp.sub_apply, applyOp_apply, mulVec, dotProduct, W, ψ_ext, targ_ext, ψ_00,
          reindexVec_apply, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
          kroneckerMap_apply]
        have hcol : ∑ q : ((ιA × Bool) × (Bool × Bool)) × (ιB × Bool),
            (U_A pA q.1.1 * (1 : Matrix (Bool × Bool) _ ℂ) c q.1.2 * U_B pB q.2) *
              (ψ.ofLp (q.1.1.1, q.2.1) * (psiTheta θ).ofLp q.1.2 *
                if q.1.1.2 = false ∧ q.2.2 = false then (1 : ℂ) else 0) =
            (psiTheta θ).ofLp c * ∑ q : (ιA × Bool) × (ιB × Bool),
              (U_A pA q.1 * U_B pB q.2) *
                (if q.1.2 = false ∧ q.2.2 = false then ψ.ofLp (q.1.1, q.2.1) else 0) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          dsimp only
          rw [Finset.sum_eq_single c]
          · conv_rhs => rw [Fintype.sum_prod_type]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p2 _ => ?_
            simp only [Matrix.one_apply_eq, mul_one]
            split_ifs <;> ring
          · intro x _ hx
            refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ => by
              simp [Matrix.one_apply_ne (Ne.symm hx)]
          · intro hn; exact absurd (Finset.mem_univ c) hn
        rw [hcol, tensorVec_apply]; ring
      have hsq : ‖applyOp W ψ_ext - targ_ext‖ ^ 2 =
          ‖applyOp (U_A ⊗ₖ U_B) ψ_00 -
            reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool)
              (tensorVec junk (psiTheta θ))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp_rw [hslice, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq (psiTheta θ), norm_psiTheta,
          one_pow, one_mul]
        conv_rhs => rw [Fintype.sum_prod_type]
      have hnorm_eq : ‖applyOp W ψ_ext - targ_ext‖ =
          ‖applyOp (U_A ⊗ₖ U_B) ψ_00 -
            reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool)
              (tensorVec junk (psiTheta θ))‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hnorm_eq]; exact hjunk_close
    have hswap_targ : applyOp (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) _ ℂ)) targ_ext =
        applyOp swapAnc2 targ_ext := by
      ext ⟨⟨⟨iA, a''⟩, ⟨a1, a2⟩⟩, ⟨iB, b''⟩⟩
      rw [applyOp_apply, applyOp_apply, mulVec, mulVec, dotProduct, dotProduct]
      rw [Finset.sum_eq_single (((iA, a1), (a'', a2)), (iB, b''))]
      · rw [Finset.sum_eq_single (((iA, a''), (a1, b'')), (iB, a2))]
        · rw [kroneckerMap_apply]
          cases a'' <;> cases a1 <;> cases a2 <;> cases b'' <;>
            simp [swapAnc1, swapAnc2, targ_ext, psiTheta_apply] <;> ring
        · intro q _ hq
          by_cases h : (iA, a'') = q.1.1 ∧ a1 = q.1.2.1 ∧ a2 = q.2.2 ∧
              iB = q.2.1 ∧ b'' = q.1.2.2
          · exfalso; apply hq
            exact Prod.ext (Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.2.2.symm))
              (Prod.ext h.2.2.2.1.symm h.2.2.1.symm)
          · simp [swapAnc2, h]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro q _ hq
        rcases q with ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩, qB⟩
        rw [kroneckerMap_apply]
        by_cases h : (iA = q1 ∧ a'' = q3 ∧ a1 = q2 ∧ a2 = q4) ∧ (iB, b'') = qB
        · exfalso; apply hq
          rcases h with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
        · by_cases h1 : iA = q1 ∧ a'' = q3 ∧ a1 = q2 ∧ a2 = q4
          · have h2 : (iB, b'') ≠ qB := fun g => h ⟨h1, g⟩
            simp [swapAnc1, h1, h2]
          · simp [swapAnc1, h1]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hS1_iso : (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ))ᴴ *
        (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) = 1 := by
      have hs1 : swapAnc1ᴴ * swapAnc1 = 1 := by
        ext ⟨⟨i1, a1⟩, ⟨b1, c1⟩⟩ ⟨⟨i2, a2⟩, ⟨b2, c2⟩⟩
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [conjTranspose_apply]
        simp only [swapAnc1]
        rw [Finset.sum_eq_single ((i1, b1), (a1, c1))]
        · by_cases h : ((i1, a1), (b1, c1)) = ((i2, a2), (b2, c2))
          · simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; simp
          · have hne : ¬ (i1 = i2 ∧ b1 = b2 ∧ a1 = a2 ∧ c1 = c2) := fun g =>
              h (Prod.ext (Prod.ext g.1 g.2.2.1) (Prod.ext g.2.1 g.2.2.2))
            simp [h, hne]
        · intro q _ hq
          by_cases h : q.1.1 = i1 ∧ q.1.2 = b1 ∧ q.2.1 = a1 ∧ q.2.2 = c1
          · exfalso; exact hq (Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2))
          · simp [h]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hs1, Matrix.mul_one,
        one_kronecker_one]
    have hS2_iso : swapAnc2ᴴ * swapAnc2 = 1 := by
      ext ⟨⟨p1, ⟨a1, b1⟩⟩, ⟨i1, c1⟩⟩ ⟨⟨p2, ⟨a2, b2⟩⟩, ⟨i2, c2⟩⟩
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [conjTranspose_apply]
      simp only [swapAnc2]
      rw [Finset.sum_eq_single ((p1, (a1, c1)), (i1, b1))]
      · by_cases h : ((p1, (a1, b1)), (i1, c1)) = ((p2, (a2, b2)), (i2, c2))
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩; simp
        · have hne : ¬ (p1 = p2 ∧ a1 = a2 ∧ c1 = c2 ∧ i1 = i2 ∧ b1 = b2) := fun g =>
            h (Prod.ext (Prod.ext g.1 (Prod.ext g.2.1 g.2.2.2.2)) (Prod.ext g.2.2.2.1 g.2.2.1))
          simp [h, hne]
      · intro q _ hq
        by_cases h : q.1.1 = p1 ∧ q.1.2.1 = a1 ∧ q.1.2.2 = c1 ∧ q.2.1 = i1 ∧ q.2.2 = b1
        · exfalso; exact hq (Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))
            (Prod.ext h.2.2.2.1 h.2.2.2.2))
        · simp [h]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [← norm_applyOp_of_isometry hW1, applyOp_map_sub, ← applyOp_mul, ← applyOp_mul,
      hWS1, hWS2, applyOp_mul, applyOp_mul]
    have hsub_eq : applyOp (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) (applyOp W ψ_ext) -
        applyOp swapAnc2 (applyOp W ψ_ext) =
        applyOp (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) (applyOp W ψ_ext - targ_ext) -
          applyOp swapAnc2 (applyOp W ψ_ext - targ_ext) := by
      rw [applyOp_map_sub, applyOp_map_sub, hswap_targ]; abel
    rw [hsub_eq]
    calc ‖applyOp (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ))
              (applyOp W ψ_ext - targ_ext) -
            applyOp swapAnc2 (applyOp W ψ_ext - targ_ext)‖
        ≤ ‖applyOp (swapAnc1 ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ))
              (applyOp W ψ_ext - targ_ext)‖ +
          ‖applyOp swapAnc2 (applyOp W ψ_ext - targ_ext)‖ := norm_sub_le _ _
      _ = ‖applyOp W ψ_ext - targ_ext‖ + ‖applyOp W ψ_ext - targ_ext‖ := by
          rw [norm_applyOp_of_isometry hS1_iso, norm_applyOp_of_isometry hS2_iso]
      _ ≤ 2 * ε := by linarith
  · -- Part 3: ‖[psiSwapU X_A Z_A, P ⊗ 1] ⊗ 1 · ψ_00‖ ≤ 3 ε
    intro P hP hcommX hcommZ
    let v₀ : EuclideanSpace ℂ (ιA × ιB) :=
      applyOp (((-(2 : ℂ)⁻¹) • commutator P Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ
    let v₁ : EuclideanSpace ℂ (ιA × ιB) :=
      applyOp (((2 : ℂ)⁻¹ • (X_A * commutator P Z_A - commutator P X_A * (1 - Z_A))) ⊗ₖ
        (1 : Matrix ιB ιB ℂ)) ψ
    have hv_entry (iA : ιA) (bA : Bool) (iB : ιB) (bB : Bool) :
        (applyOp (commutator U_A (P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ
          (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00).ofLp ((iA, bA), (iB, bB)) =
        if bB = false then (if bA = false then v₀.ofLp (iA, iB) else v₁.ofLp (iA, iB)) else 0 := by
      have hcomm_mat : commutator U_A (P ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
          U_A * (P ⊗ₖ 1) - (P ⊗ₖ 1) * U_A := commutator_eq _ _
      rw [hcomm_mat, sub_kronecker, applyOp_sub, PiLp.sub_apply]
      have hterm1 : (applyOp ((U_A * (P ⊗ₖ (1 : Matrix Bool Bool ℂ))) ⊗ₖ
            (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00).ofLp ((iA, bA), (iB, bB)) =
          if bB = false then
            (if bA = false then (applyOp ((((2 : ℂ)⁻¹) • (1 + Z_A) * P) ⊗ₖ 1) ψ).ofLp (iA, iB)
            else (applyOp ((X_A * (((2 : ℂ)⁻¹) • (1 - Z_A)) * P) ⊗ₖ 1) ψ).ofLp (iA, iB))
          else 0 := by
        simp only [applyOp_apply, mulVec, dotProduct, ψ_00, kroneckerMap_apply]
        conv_lhs => rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Bool.true_eq_false, ↓reduceIte, false_and, and_false, and_self, mul_zero,
          add_zero, zero_add, Finset.sum_const_zero, Matrix.mul_apply, Fintype.sum_prod_type,
          Fintype.sum_bool, kroneckerMap_apply, Matrix.one_apply, U_A, psiSwapU_col_false]
        cases bB
        · cases bA <;> simp only [↓reduceIte, Bool.true_eq_false, mul_one,
            Prod.mk.injEq, and_true]
        · simp
      have hterm2 : (applyOp (((P ⊗ₖ (1 : Matrix Bool Bool ℂ)) * U_A) ⊗ₖ
            (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00).ofLp ((iA, bA), (iB, bB)) =
          if bB = false then
            (if bA = false then (applyOp ((P * (((2 : ℂ)⁻¹) • (1 + Z_A))) ⊗ₖ 1) ψ).ofLp (iA, iB)
            else (applyOp ((P * (X_A * (((2 : ℂ)⁻¹) • (1 - Z_A)))) ⊗ₖ 1) ψ).ofLp (iA, iB))
          else 0 := by
        simp only [applyOp_apply, mulVec, dotProduct, ψ_00, kroneckerMap_apply]
        conv_lhs => rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Bool.true_eq_false, ↓reduceIte, false_and, and_false, and_self, mul_zero,
          add_zero, zero_add, Finset.sum_const_zero, Matrix.mul_apply, Fintype.sum_prod_type,
          Fintype.sum_bool, kroneckerMap_apply, Matrix.one_apply, U_A, psiSwapU_col_false]
        cases bB
        · cases bA <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_one,
            mul_zero, zero_mul, add_zero, zero_add, Prod.mk.injEq, and_true]
        · simp
      rw [hterm1, hterm2]
      cases bB
      · simp only [↓reduceIte]
        cases bA
        · simp only [↓reduceIte]
          dsimp only [v₀]
          rw [← PiLp.sub_apply, ← applyOp_sub, ← sub_kronecker]
          refine congrArg (fun M => (applyOp (M ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ).ofLp (iA, iB)) ?_
          rw [commutator_eq, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.add_mul,
            Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, neg_smul, ← smul_neg]
          congr 1; abel
        · simp only [Bool.true_eq_false, ↓reduceIte]
          dsimp only [v₁]
          rw [← PiLp.sub_apply, ← applyOp_sub, ← sub_kronecker]
          refine congrArg (fun M => (applyOp (M ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ).ofLp (iA, iB)) ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
          congr 1
          simp only [commutator_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      · simp
    have hnorm_split : ‖applyOp (commutator U_A (P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ
        (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00‖ ≤ ‖v₀‖ + ‖v₁‖ := by
      have hsq : ‖applyOp (commutator U_A (P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ
          (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_lhs => rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hv_entry]
        simp only [↓reduceIte, Bool.true_eq_false, norm_zero, zero_pow two_ne_zero,
          zero_add, Finset.sum_add_distrib]
        rw [add_comm]
      have hle : ‖applyOp (commutator U_A (P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ
          (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ψ_00‖ ^ 2 ≤ (‖v₀‖ + ‖v₁‖) ^ 2 := by
        rw [hsq]; nlinarith [norm_nonneg v₀, norm_nonneg v₁]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
    have hv₀_le : ‖v₀‖ ≤ (1 / 2 : ℝ) * ε := by
      dsimp only [v₀]
      rw [smul_kronecker, applyOp_smul, norm_smul, show ‖(-(2 : ℂ)⁻¹)‖ = 1 / 2 by norm_num]
      linarith
    have hv₁_le : ‖v₁‖ ≤ (5 / 2 : ℝ) * ε := by
      dsimp only [v₁]
      rw [smul_kronecker, applyOp_smul, norm_smul, show ‖((2 : ℂ)⁻¹)‖ = 1 / 2 by norm_num,
        sub_kronecker, applyOp_sub]
      have hpartA : ‖applyOp ((X_A * commutator P Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε := by
        rw [show (X_A * commutator P Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
            (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * (commutator P Z_A ⊗ₖ 1) by
            rw [← mul_kronecker_mul, Matrix.mul_one],
          applyOp_mul, @norm_applyOp_reflection _ _ instDecidableEqProd _
            (hXA.kronecker (IsReflection.one (ι := ιB)))]
        exact hcommZ
      have hpartB :
          ‖applyOp ((commutator P X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ 4 * ε := by
        have hdecomp : applyOp ((commutator P X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ =
            applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ))
              (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ - applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ) +
            applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B))
              (applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ) := by
          rw [applyOp_map_sub, ← applyOp_mul, ← applyOp_mul, ← applyOp_mul, ← applyOp_sub,
            ← applyOp_add]
          congr 1
          simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          simp only [kronecker_sub, Matrix.mul_sub, Matrix.mul_one, sub_kronecker]
          abel
        rw [hdecomp]
        have hcomm_op (w : EuclideanSpace ℂ (ιA × ιB)) :
            ‖applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) w‖ ≤ 2 * ‖w‖ := by
          rw [commutator_eq, sub_kronecker, applyOp_sub]
          have h1 := norm_sub_le (applyOp ((P * X_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) w)
            (applyOp ((X_A * P) ⊗ₖ (1 : Matrix ιB ιB ℂ)) w)
          have hn1 : ‖applyOp ((P * X_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) w‖ = ‖w‖ := by
            rw [show (P * X_A) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
                (P ⊗ₖ (1 : Matrix ιB ιB ℂ)) * (X_A ⊗ₖ 1) by
                rw [← mul_kronecker_mul, Matrix.mul_one],
              applyOp_mul, @norm_applyOp_reflection _ _ instDecidableEqProd _
                (hP.kronecker (IsReflection.one (ι := ιB))),
              @norm_applyOp_reflection _ _ instDecidableEqProd _
                (hXA.kronecker (IsReflection.one (ι := ιB)))]
          have hn2 : ‖applyOp ((X_A * P) ⊗ₖ (1 : Matrix ιB ιB ℂ)) w‖ = ‖w‖ := by
            rw [show (X_A * P) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
                (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * (P ⊗ₖ 1) by
                rw [← mul_kronecker_mul, Matrix.mul_one],
              applyOp_mul, @norm_applyOp_reflection _ _ instDecidableEqProd _
                (hXA.kronecker (IsReflection.one (ι := ιB))),
              @norm_applyOp_reflection _ _ instDecidableEqProd _
                (hP.kronecker (IsReflection.one (ι := ιB)))]
          linarith
        have hZ_diff : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ -
            applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε := by
          rw [norm_sub_rev, ← norm_applyOp_sub_reflection_eq
            ((IsReflection.one (ι := ιA)).kronecker hZB), ← applyOp_mul, ← mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one]
          exact hstabZ
        have h1mZB (w : EuclideanSpace ℂ (ιA × ιB)) :
            ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B)) w‖ ≤ 2 * ‖w‖ := by
          rw [kronecker_sub, one_kronecker_one, applyOp_sub, applyOp_one]
          have h1 := norm_sub_le w (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) w)
          rw [@norm_applyOp_reflection _ _ instDecidableEqProd _
            ((IsReflection.one (ι := ιA)).kronecker hZB)] at h1
          linarith
        have ht1 : ‖applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ))
            (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ - applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ)‖ ≤
            2 * ε :=
          le_trans (hcomm_op _) (mul_le_mul_of_nonneg_left hZ_diff zero_le_two)
        have ht2 : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B))
            (applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ)‖ ≤ 2 * ε :=
          le_trans (h1mZB _) (mul_le_mul_of_nonneg_left hcommX zero_le_two)
        linarith [norm_add_le
          (applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ))
            (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ - applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ))
          (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B))
            (applyOp (commutator P X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ))]
      have hsub_le := norm_sub_le
        (applyOp ((X_A * commutator P Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ)
        (applyOp ((commutator P X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ)
      linarith
    linarith

end Papers.arxiv_1610_00771
