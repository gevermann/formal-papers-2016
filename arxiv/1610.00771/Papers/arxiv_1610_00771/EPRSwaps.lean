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

public import Papers.arxiv_1610_00771.Defs

/-!
# Section 2 (Part 2): Extended States, Swap Operators, and Lemmas 2.5–2.6

Defines the extended ancilla states `|ψ'⟩`, the local swap reflections `(S_j)_{AA'}` and
cross-party swap reflections `(S'_j)_{BA'}`, their algebraic commutation identities, and proves
Lemmas 2.5 and 2.6 of Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`).

## Main definitions

* `Papers.arxiv_1610_00771.extendedPsiState`, `Papers.arxiv_1610_00771.extendedEPRState`:
  the extended state `|ψ'⟩ = |ψ⟩ ⊗ |ψ_θ⟩^{⊗ n}_{A'} ⊗ |ψ_θ⟩^{⊗ n}_{B'}`.
* `Papers.arxiv_1610_00771.aliceSwapOp`, `Papers.arxiv_1610_00771.bobSwapOnAliceAncilla`:
  the swap reflections `(S_j)_{AA'}` and `(S'_j)_{BA'}` from Section 2.

## Main results

* `Papers.arxiv_1610_00771.aliceSwapOp_isReflection`,
  `Papers.arxiv_1610_00771.bobSwapOnAliceAncilla_isReflection`: both swap operators are
  Hermitian involutions.
* `Papers.arxiv_1610_00771.aliceSwapOp_mul_X`, `Papers.arxiv_1610_00771.aliceSwapOp_mul_Z`:
  conjugation of `X_j ⊗ 1` and `Z_j ⊗ 1` by `S_j` yields `1 ⊗ σ^x_{2j-1}` and `1 ⊗ σ^z_{2j-1}`.
* `Papers.arxiv_1610_00771.pull_swap_from_alice_to_bob`: Lemma 2.5.
* `Papers.arxiv_1610_00771.pauli_swap_commute_on_different_qubits`: Lemma 2.6.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder

/-! ### Extended state `|ψ'⟩` -/

/-- The extended state `|ψ'⟩ = |ψ⟩ ⊗ |ψ_θ⟩^{⊗ n}_{A'} ⊗ |ψ_θ⟩^{⊗ n}_{B'}` on
`(H_A ⊗ (ℂ²)^{⊗ 2n}_{A'}) ⊗ (H_B ⊗ (ℂ²)^{⊗ 2n}_{B'})`. -/
noncomputable def extendedPsiState {ιA ιB : Type*} (n : ℕ) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    EuclideanSpace ℂ ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) :=
  WithLp.toLp 2 fun p =>
    ψ.ofLp (p.1.1, p.2.1) * (ancillaState n θ).ofLp p.1.2 * (ancillaState n θ).ofLp p.2.2

/-- The extended EPR state `|ψ'⟩ = |ψ⟩ ⊗ |EPR⟩^{⊗ n}_{A'} ⊗ |EPR⟩^{⊗ n}_{B'}` (Theorem 2.1). -/
noncomputable def extendedEPRState {ιA ιB : Type*} (n : ℕ)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    EuclideanSpace ℂ ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) :=
  extendedPsiState n (Real.pi / 4) ψ

@[simp]
theorem extendedPsiState_apply {ιA ιB : Type*} (n : ℕ) (θ : ℝ)
    (ψ : EuclideanSpace ℂ (ιA × ιB))
    (a : ιA) (a' : Fin n → Bool × Bool) (b : ιB) (b' : Fin n → Bool × Bool) :
    (extendedPsiState n θ ψ).ofLp ((a, a'), (b, b')) =
      ψ.ofLp (a, b) * (ancillaState n θ).ofLp a' * (ancillaState n θ).ofLp b' := by rfl

theorem extendedEPRState_eq {ιA ιB : Type*} (n : ℕ) (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    extendedEPRState n ψ = extendedPsiState n (Real.pi / 4) ψ := by rfl

theorem norm_extendedPsiState {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (n : ℕ) (θ : ℝ) (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    ‖extendedPsiState n θ ψ‖ = ‖ψ‖ := by
  let e : ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) ≃
      ((ιA × ιB) × ((Fin n → Bool × Bool) × (Fin n → Bool × Bool))) :=
    Equiv.prodProdProdComm ιA (Fin n → Bool × Bool) ιB (Fin n → Bool × Bool)
  rw [← norm_reindexVec e]
  have hrew : reindexVec e (extendedPsiState n θ ψ) =
      tensorVec ψ (tensorVec (ancillaState n θ) (ancillaState n θ)) := by
    ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
    simp [reindexVec_apply, e, extendedPsiState_apply, tensorVec_apply, mul_assoc]
  rw [hrew, norm_tensorVec, norm_tensorVec, norm_ancillaState, mul_one, mul_one]

theorem applyOp_kronecker_extendedPsiState {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (n : ℕ) (θ : ℝ) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (A : Matrix ιA ιA ℂ) (A' : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)
    (B : Matrix ιB ιB ℂ) (B' : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ) :
    applyOp ((A ⊗ₖ A') ⊗ₖ (B ⊗ₖ B')) (extendedPsiState n θ ψ) =
      WithLp.toLp 2 fun p =>
        (applyOp (A ⊗ₖ B) ψ).ofLp (p.1.1, p.2.1) *
          (applyOp A' (ancillaState n θ)).ofLp p.1.2 *
          (applyOp B' (ancillaState n θ)).ofLp p.2.2 := by
  ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
  rw [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, extendedPsiState_apply, kroneckerMap_apply]
  change ∑ i : ιA, ∑ i' : Fin n → Bool × Bool, ∑ j : ιB, ∑ j' : Fin n → Bool × Bool,
      A a i * A' a' i' * (B b j * B' b' j') *
        (ψ.ofLp (i, j) * (ancillaState n θ).ofLp i' * (ancillaState n θ).ofLp j') =
    (applyOp (A ⊗ₖ B) ψ).ofLp (a, b) * (applyOp A' (ancillaState n θ)).ofLp a' *
      (applyOp B' (ancillaState n θ)).ofLp b'
  rw [applyOp_apply, applyOp_apply, applyOp_apply, mulVec, mulVec, mulVec,
    dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type]
  simp_rw [kroneckerMap_apply]
  calc ∑ i : ιA, ∑ i' : Fin n → Bool × Bool, ∑ j : ιB, ∑ j' : Fin n → Bool × Bool,
        A a i * A' a' i' * (B b j * B' b' j') *
          (ψ.ofLp (i, j) * (ancillaState n θ).ofLp i' * (ancillaState n θ).ofLp j')
      = ∑ i : ιA, ∑ j : ιB, ∑ i' : Fin n → Bool × Bool, ∑ j' : Fin n → Bool × Bool,
          (A a i * B b j * ψ.ofLp (i, j)) *
            (A' a' i' * (ancillaState n θ).ofLp i') *
            (B' b' j' * (ancillaState n θ).ofLp j') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ =>
          Finset.sum_congr rfl fun j' _ => by ring
    _ = (∑ i : ιA, ∑ j : ιB, A a i * B b j * ψ.ofLp (i, j)) *
          (∑ i' : Fin n → Bool × Bool, A' a' i' * (ancillaState n θ).ofLp i') *
          (∑ j' : Fin n → Bool × Bool, B' b' j' * (ancillaState n θ).ofLp j') := by
        symm
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm

theorem norm_applyOp_orig_extendedPsiState {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (n : ℕ) (θ : ℝ) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (M : Matrix ιA ιA ℂ) (N : Matrix ιB ιB ℂ) :
    ‖applyOp ((M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        (N ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)))
        (extendedPsiState n θ ψ)‖ =
      ‖applyOp (M ⊗ₖ N) ψ‖ := by
  rw [applyOp_kronecker_extendedPsiState]
  simp_rw [applyOp_one]
  exact norm_extendedPsiState n θ (applyOp (M ⊗ₖ N) ψ)

/-! ### Swap operators `(S_j)_{AA'}` and `(S'_j)_{BA'}` -/

/-- The local swap operator `(S_j)_{AA'}` on `H_D ⊗ (ℂ²)^{⊗ 2n}_{D'}` (Section 2, L420):
`S_j = (1/2) (1 ⊗ 1 + X_j ⊗ σ^x_{2j-1} + Z_j ⊗ σ^z_{2j-1} + i (X_j Z_j) ⊗ σ^y_{2j-1})`. -/
noncomputable def aliceSwapOp {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (j : Fin n) :
    Matrix (ι × (Fin n → Bool × Bool)) (ι × (Fin n → Bool × Bool)) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ) +
    X j ⊗ₖ pairQubitLeftOp n j pauliX +
    Z j ⊗ₖ pairQubitLeftOp n j pauliZ +
    (Complex.I • (X j * Z j)) ⊗ₖ pairQubitLeftOp n j pauliY)

/-- The cross-party swap operator `(S'_j)_{BA'}` swapping Bob's `j`-th qubit with the second half
(`2j`) of Alice's `j`-th appended EPR pair (Section 2, L438). -/
noncomputable def bobSwapOnAliceAncilla {ιA ιB : Type*}
    [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    (X_B Z_B : Fin n → Matrix ιB ιB ℂ) (j : Fin n) :
    Matrix ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool)))
      ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) ℂ :=
  ((2 : ℂ)⁻¹) • (1 +
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j pauliX) ⊗ₖ
      (X_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) +
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j pauliZ) ⊗ₖ
      (Z_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) +
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j pauliY) ⊗ₖ
      ((Complex.I • (X_B j * Z_B j)) ⊗ₖ
        (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)))

theorem aliceSwapOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) (j : Fin n) :
    aliceSwapOp X Z j =
      ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ
        (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ) +
        X j ⊗ₖ pairQubitLeftOp n j pauliX +
        Z j ⊗ₖ pairQubitLeftOp n j pauliZ +
        (Complex.I • (X j * Z j)) ⊗ₖ pairQubitLeftOp n j pauliY) := by rfl

theorem bobSwapOnAliceAncilla_eq {ιA ιB : Type*}
    [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    (X_B Z_B : Fin n → Matrix ιB ιB ℂ) (j : Fin n) :
    bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j =
      ((2 : ℂ)⁻¹) • (1 +
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j pauliX) ⊗ₖ
          (X_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) +
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j pauliZ) ⊗ₖ
          (Z_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) +
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j pauliY) ⊗ₖ
          ((Complex.I • (X_B j * Z_B j)) ⊗ₖ
            (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) := by rfl

private theorem isReflection_I_mul_XZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Z : Matrix ι ι ℂ} (hX : IsReflection X) (hZ : IsReflection Z)
    (hanti : anticommutator X Z = 0) :
    IsReflection (Complex.I • (X * Z)) := by
  have hZX : Z * X = -(X * Z) := by
    have h := anticommutator_eq_zero_iff.mp hanti
    simpa [neg_neg] using congrArg Neg.neg h.symm
  refine IsReflection.of_parts ?_ ?_
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, hZ.conjTranspose_eq,
      hX.conjTranspose_eq, hZX, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, Matrix.mul_assoc,
      ← Matrix.mul_assoc Z X Z, hZX, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hZ.mul_self, Matrix.mul_one, hX.mul_self, neg_one_smul, neg_neg]

private theorem sub_kronecker {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  rw [sub_eq_add_neg, add_kronecker, ← neg_one_smul ℂ B, smul_kronecker, neg_one_smul,
    ← sub_eq_add_neg]

/-- Generic algebraic fact: if `(X, Z)` and `(px, pz)` are anticommuting reflections with
`Y = i X Z` and `py = i px pz`, then `(1/2)(1⊗1 + X⊗px + Z⊗pz + Y⊗py)` is a reflection. -/
private theorem swapMatrix_isReflection {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X Z : Matrix ι ι ℂ} {px pz py : Matrix κ κ ℂ}
    (hX : IsReflection X) (hZ : IsReflection Z) (hanti : anticommutator X Z = 0)
    (hpx : IsReflection px) (hpz : IsReflection pz) (hpy : IsReflection py)
    (hpxz : px * pz = (-Complex.I) • py) (hpzx : pz * px = Complex.I • py)
    (hpxy : px * py = Complex.I • pz) (hpyx : py * px = (-Complex.I) • pz)
    (hpyz : py * pz = Complex.I • px) (hpzy : pz * py = (-Complex.I) • px) :
    IsReflection (((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) +
      X ⊗ₖ px + Z ⊗ₖ pz + (Complex.I • (X * Z)) ⊗ₖ py)) := by
  have hY : IsReflection (Complex.I • (X * Z)) := isReflection_I_mul_XZ hX hZ hanti
  have hZX : Z * X = -(X * Z) := by
    have h := anticommutator_eq_zero_iff.mp hanti
    simpa [neg_neg] using congrArg Neg.neg h.symm
  let Y : Matrix ι ι ℂ := Complex.I • (X * Z)
  have hY_herm : Yᴴ = Y := hY.conjTranspose_eq
  have hY_sq : Y * Y = 1 := hY.mul_self
  have hXY : X * Y = Complex.I • Z := by
    change X * (Complex.I • (X * Z)) = Complex.I • Z
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hX.mul_self, Matrix.one_mul]
  have hYX : Y * X = (-Complex.I) • Z := by
    change (Complex.I • (X * Z)) * X = (-Complex.I) • Z
    calc (Complex.I • (X * Z)) * X = Complex.I • (X * (Z * X)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = Complex.I • (X * (-(X * Z))) := by rw [hZX]
      _ = (-Complex.I) • Z := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, hX.mul_self, Matrix.one_mul, smul_neg, neg_smul]
  have hYZ : Y * Z = Complex.I • X := by
    change (Complex.I • (X * Z)) * Z = Complex.I • X
    rw [Matrix.smul_mul, Matrix.mul_assoc, hZ.mul_self, Matrix.mul_one]
  have hZY : Z * Y = (-Complex.I) • X := by
    change Z * (Complex.I • (X * Z)) = (-Complex.I) • X
    calc Z * (Complex.I • (X * Z)) = Complex.I • ((Z * X) * Z) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = Complex.I • ((-(X * Z)) * Z) := by rw [hZX]
      _ = (-Complex.I) • X := by
          rw [Matrix.neg_mul, Matrix.mul_assoc, hZ.mul_self, Matrix.mul_one, smul_neg, neg_smul]
  have hXZ_eq : X * Z = (-Complex.I) • Y := by
    change X * Z = (-Complex.I) • (Complex.I • (X * Z))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hZX_eq : Z * X = Complex.I • Y := by
    calc Z * X = -(X * Z) := hZX
      _ = -((-Complex.I) • Y) := by rw [hXZ_eq]
      _ = Complex.I • Y := by rw [neg_smul, neg_neg]
  change IsReflection (((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) +
      X ⊗ₖ px + Z ⊗ₖ pz + Y ⊗ₖ py))
  refine IsReflection.of_parts ?_ ?_
  · rw [IsHermitian, conjTranspose_smul]
    simp only [Complex.star_def, map_inv₀, map_ofNat, conjTranspose_add,
      conjTranspose_kronecker, conjTranspose_one, hX.conjTranspose_eq, hZ.conjTranspose_eq,
      hY_herm, hpx.conjTranspose_eq, hpz.conjTranspose_eq, hpy.conjTranspose_eq]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hX.mul_self, hZ.mul_self, hY_sq, hpx.mul_self, hpz.mul_self, hpy.mul_self,
      hXZ_eq, hZX_eq, hXY, hYX, hYZ, hZY, hpxz, hpzx, hpxy, hpyx, hpyz, hpzy,
      smul_kronecker, kronecker_smul, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg,
      neg_one_smul, one_kronecker_one]
    have h4 : ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
        ((1 : Matrix (ι × κ) (ι × κ) ℂ) + 1 + 1 + 1) = 1 := by
      rw [show (1 : Matrix (ι × κ) (ι × κ) ℂ) + 1 + 1 + 1 = (4 : ℂ) • 1 by
        ext p q; simp; ring, smul_smul]
      norm_num
    convert h4 using 2
    abel

private theorem pauliX_mul_pauliY_eq : pauliX * pauliY = Complex.I • pauliZ := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pauliY]

private theorem pauliY_mul_pauliX_eq : pauliY * pauliX = (-Complex.I) • pauliZ := by
  rw [pauliY_mul_pauliX, pauliX_mul_pauliY_eq, neg_smul]

private theorem pauliY_mul_pauliZ_eq : pauliY * pauliZ = Complex.I • pauliX := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pauliY]

private theorem pauliZ_mul_pauliY_eq : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pauliY]

private theorem pauliZ_mul_pauliX_eq : pauliZ * pauliX = Complex.I • pauliY := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pauliY]

theorem aliceSwapOp_isReflection {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) (j : Fin n) :
    IsReflection (aliceSwapOp X Z j) := by
  exact swapMatrix_isReflection (hX j) (hZ j) (hanti j)
    (pairQubitLeftOp_isReflection j pauliX_isReflection)
    (pairQubitLeftOp_isReflection j pauliZ_isReflection)
    (pairQubitLeftOp_isReflection j pauliY_isReflection)
    (by rw [pairQubitLeftOp_mul, pauliX_mul_pauliZ_eq_neg_I_pauliY, pairQubitLeftOp_smul])
    (by rw [pairQubitLeftOp_mul, pauliZ_mul_pauliX_eq, pairQubitLeftOp_smul])
    (by rw [pairQubitLeftOp_mul, pauliX_mul_pauliY_eq, pairQubitLeftOp_smul])
    (by rw [pairQubitLeftOp_mul, pauliY_mul_pauliX_eq, pairQubitLeftOp_smul])
    (by rw [pairQubitLeftOp_mul, pauliY_mul_pauliZ_eq, pairQubitLeftOp_smul])
    (by rw [pairQubitLeftOp_mul, pauliZ_mul_pauliY_eq, pairQubitLeftOp_smul])

theorem aliceSwapOp_mul_X {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) (j : Fin n) :
    aliceSwapOp X Z j * (X j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j pauliX) * aliceSwapOp X Z j := by
  have _ := hZ j
  let Yj : Matrix ι ι ℂ := Complex.I • (X j * Z j)
  have hZX : Z j * X j = -(X j * Z j) := by
    have h := anticommutator_eq_zero_iff.mp (hanti j)
    simpa [neg_neg] using congrArg Neg.neg h.symm
  have hYX : Yj * X j = (-Complex.I) • Z j := by
    change (Complex.I • (X j * Z j)) * X j = (-Complex.I) • Z j
    calc (Complex.I • (X j * Z j)) * X j = Complex.I • (X j * (Z j * X j)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = Complex.I • (X j * (-(X j * Z j))) := by rw [hZX]
      _ = (-Complex.I) • Z j := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, (hX j).mul_self, Matrix.one_mul,
            smul_neg, neg_smul]
  have hZX_eq : Z j * X j = Complex.I • Yj := by
    change Z j * X j = Complex.I • (Complex.I • (X j * Z j))
    rw [hZX, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hpx_sq : pairQubitLeftOp n j pauliX * pairQubitLeftOp n j pauliX = 1 :=
    (pairQubitLeftOp_isReflection j pauliX_isReflection).mul_self
  have hpxz : pairQubitLeftOp n j pauliX * pairQubitLeftOp n j pauliZ =
      (-Complex.I) • pairQubitLeftOp n j pauliY := by
    rw [pairQubitLeftOp_mul, pauliX_mul_pauliZ_eq_neg_I_pauliY, pairQubitLeftOp_smul]
  have hpxy : pairQubitLeftOp n j pauliX * pairQubitLeftOp n j pauliY =
      Complex.I • pairQubitLeftOp n j pauliZ := by
    rw [pairQubitLeftOp_mul, pauliX_mul_pauliY_eq, pairQubitLeftOp_smul]
  rw [aliceSwapOp, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  change ((1 : Matrix ι ι ℂ) ⊗ₖ 1 + X j ⊗ₖ pairQubitLeftOp n j pauliX +
      Z j ⊗ₖ pairQubitLeftOp n j pauliZ + Yj ⊗ₖ pairQubitLeftOp n j pauliY) *
      (X j ⊗ₖ 1) =
    ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j pauliX) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ 1 + X j ⊗ₖ pairQubitLeftOp n j pauliX +
        Z j ⊗ₖ pairQubitLeftOp n j pauliZ + Yj ⊗ₖ pairQubitLeftOp n j pauliY)
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    (hX j).mul_self, hZX_eq, hYX, hpx_sq, hpxz, hpxy, smul_kronecker, kronecker_smul]
  abel

theorem aliceSwapOp_mul_Z {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X Z : Fin n → Matrix ι ι ℂ}
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0) (j : Fin n) :
    aliceSwapOp X Z j * (Z j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j pauliZ) * aliceSwapOp X Z j := by
  have _ := hX j
  have _ := hanti j
  let Yj : Matrix ι ι ℂ := Complex.I • (X j * Z j)
  have hYZ : Yj * Z j = Complex.I • X j := by
    change (Complex.I • (X j * Z j)) * Z j = Complex.I • X j
    rw [Matrix.smul_mul, Matrix.mul_assoc, (hZ j).mul_self, Matrix.mul_one]
  have hXZ_eq : X j * Z j = (-Complex.I) • Yj := by
    change X j * Z j = (-Complex.I) • (Complex.I • (X j * Z j))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hpz_sq : pairQubitLeftOp n j pauliZ * pairQubitLeftOp n j pauliZ = 1 :=
    (pairQubitLeftOp_isReflection j pauliZ_isReflection).mul_self
  have hpzx : pairQubitLeftOp n j pauliZ * pairQubitLeftOp n j pauliX =
      Complex.I • pairQubitLeftOp n j pauliY := by
    rw [pairQubitLeftOp_mul, pauliZ_mul_pauliX_eq, pairQubitLeftOp_smul]
  have hpzy : pairQubitLeftOp n j pauliZ * pairQubitLeftOp n j pauliY =
      (-Complex.I) • pairQubitLeftOp n j pauliX := by
    rw [pairQubitLeftOp_mul, pauliZ_mul_pauliY_eq, pairQubitLeftOp_smul]
  rw [aliceSwapOp, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  change ((1 : Matrix ι ι ℂ) ⊗ₖ 1 + X j ⊗ₖ pairQubitLeftOp n j pauliX +
      Z j ⊗ₖ pairQubitLeftOp n j pauliZ + Yj ⊗ₖ pairQubitLeftOp n j pauliY) *
      (Z j ⊗ₖ 1) =
    ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j pauliZ) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ 1 + X j ⊗ₖ pairQubitLeftOp n j pauliX +
        Z j ⊗ₖ pairQubitLeftOp n j pauliZ + Yj ⊗ₖ pairQubitLeftOp n j pauliY)
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    (hZ j).mul_self, hXZ_eq, hYZ, hpz_sq, hpzx, hpzy, smul_kronecker, kronecker_smul]
  abel

theorem aliceSwapOp_commute_pairQubitLeft_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X Z : Fin n → Matrix ι ι ℂ) {i j : Fin n} (hij : i ≠ j) (M : Matrix Bool Bool ℂ) :
    aliceSwapOp X Z i * ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j M) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ pairQubitLeftOp n j M) * aliceSwapOp X Z i := by
  rw [aliceSwapOp, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    pairQubitLeftOp_commute_of_ne hij]

theorem aliceSwapOp_commute_bobSwapOnAliceAncilla {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    (X_A Z_A : Fin n → Matrix ιA ιA ℂ) (X_B Z_B : Fin n → Matrix ιB ιB ℂ)
    (i j : Fin n) :
    (aliceSwapOp X_A Z_A i ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) *
        bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j =
      bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j *
        (aliceSwapOp X_A Z_A i ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) := by
  have hA (M : Matrix Bool Bool ℂ) :
      aliceSwapOp X_A Z_A i * ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j M) =
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n j M) * aliceSwapOp X_A Z_A i := by
    rw [aliceSwapOp, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      pairQubitLeftOp_commute_right]
  rw [bobSwapOnAliceAncilla, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul, hA]

theorem aliceOrigOp_commute_bobSwapOnAliceAncilla {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    (M : Matrix ιA ιA ℂ) (X_B Z_B : Fin n → Matrix ιB ιB ℂ) (j : Fin n) :
    ((M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) *
        bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j =
      bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j *
        ((M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) := by
  rw [bobSwapOnAliceAncilla, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul]

theorem bobSwapOnAliceAncilla_isReflection {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    {X_B Z_B : Fin n → Matrix ιB ιB ℂ}
    (hX : ∀ j, IsReflection (X_B j)) (hZ : ∀ j, IsReflection (Z_B j))
    (hanti : ∀ j, anticommutator (X_B j) (Z_B j) = 0) (j : Fin n) :
    IsReflection (bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j) := by
  let e : ((ιA × (Fin n → Bool × Bool)) × (ιB × (Fin n → Bool × Bool))) ≃
      ((ιB × (Fin n → Bool × Bool)) × (ιA × (Fin n → Bool × Bool))) :=
    { toFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      invFun := fun q => ((q.2.1, q.1.2), (q.1.1, q.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let swapB : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ :=
    ((2 : ℂ)⁻¹) • ((1 : Matrix ιB ιB ℂ) ⊗ₖ 1 +
      X_B j ⊗ₖ pairQubitRightOp n j pauliX +
      Z_B j ⊗ₖ pairQubitRightOp n j pauliZ +
      (Complex.I • (X_B j * Z_B j)) ⊗ₖ pairQubitRightOp n j pauliY)
  have hswapB : IsReflection swapB :=
    swapMatrix_isReflection (hX j) (hZ j) (hanti j)
      (pairQubitRightOp_isReflection j pauliX_isReflection)
      (pairQubitRightOp_isReflection j pauliZ_isReflection)
      (pairQubitRightOp_isReflection j pauliY_isReflection)
      (by rw [pairQubitRightOp_mul, pauliX_mul_pauliZ_eq_neg_I_pauliY, pairQubitRightOp_smul])
      (by rw [pairQubitRightOp_mul, pauliZ_mul_pauliX_eq, pairQubitRightOp_smul])
      (by rw [pairQubitRightOp_mul, pauliX_mul_pauliY_eq, pairQubitRightOp_smul])
      (by rw [pairQubitRightOp_mul, pauliY_mul_pauliX_eq, pairQubitRightOp_smul])
      (by rw [pairQubitRightOp_mul, pauliY_mul_pauliZ_eq, pairQubitRightOp_smul])
      (by rw [pairQubitRightOp_mul, pauliZ_mul_pauliY_eq, pairQubitRightOp_smul])
  have hsub2 : bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B j =
      (swapB ⊗ₖ
        (1 : Matrix (ιA × (Fin n → Bool × Bool)) (ιA × (Fin n → Bool × Bool)) ℂ)).submatrix
        e e := by
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [bobSwapOnAliceAncilla, swapB, submatrix_apply, e, Equiv.coe_fn_mk,
      Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb' : b₁' = b₂'
    · subst ha; subst hb'
      simp only [↓reduceIte, mul_one, one_mul, true_and, and_true]
      by_cases hb : b₁ = b₂ <;> by_cases ha' : a₁' = a₂' <;> simp [hb, ha'] <;> ring
    · simp [ha, hb']
    · simp [ha, hb']
    · simp [ha, hb']
  rw [hsub2]
  exact (hswapB.kronecker IsReflection.one).submatrix_equiv e

/-! ### Lemmas 2.5 and 2.6 -/

/-- **Lemma 2.5**:
`‖(S_i)_{AA'} |ψ'⟩ - (S'_i)_{BA'} |ψ'⟩‖ ≤ 2 ε`. -/
theorem pull_swap_from_alice_to_bob {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    {ψ : EuclideanSpace ℂ (ιA × ιB)}
    {X_A Z_A : Fin n → Matrix ιA ιA ℂ} {X_B Z_B : Fin n → Matrix ιB ιB ℂ}
    (hXA : ∀ j, IsReflection (X_A j)) (hZA : ∀ j, IsReflection (Z_A j))
    (hXB : ∀ j, IsReflection (X_B j)) (hZB : ∀ j, IsReflection (Z_B j))
    (hantiB : ∀ j, anticommutator (X_B j) (Z_B j) = 0)
    {ε : ℝ}
    (hstabX : ∀ j, ‖applyOp (X_A j ⊗ₖ X_B j) ψ - ψ‖ ≤ ε)
    (hstabZ : ∀ j, ‖applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ‖ ≤ ε)
    (i : Fin n) :
    ‖applyOp (aliceSwapOp X_A Z_A i ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedEPRState n ψ) -
      applyOp (bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B i) (extendedEPRState n ψ)‖ ≤ 2 * ε := by
  have _ := hZA i
  have hXdiff : ‖applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
      applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) ψ‖ ≤ ε := by
    have h1 := hstabX i
    rw [show X_A i ⊗ₖ X_B i = ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) * (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      applyOp_mul, norm_applyOp_sub_reflection_eq (IsReflection.one.kronecker (hXB i))] at h1
    exact h1
  have hZdiff : ‖applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
      applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ‖ ≤ ε := by
    have h1 := hstabZ i
    rw [show Z_A i ⊗ₖ Z_B i = ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) * (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      applyOp_mul, norm_applyOp_sub_reflection_eq (IsReflection.one.kronecker (hZB i))] at h1
    exact h1
  have hYdiff : ‖applyOp ((Complex.I • (X_A i * Z_A i)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ +
      applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Complex.I • (X_B i * Z_B i))) ψ‖ ≤ 2 * ε := by
    have hZXB : Z_B i * X_B i = -(X_B i * Z_B i) := by
      have h := anticommutator_eq_zero_iff.mp (hantiB i)
      simpa [neg_neg] using congrArg Neg.neg h.symm
    have hrew :
        applyOp ((Complex.I • (X_A i * Z_A i)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ +
          applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Complex.I • (X_B i * Z_B i))) ψ =
        Complex.I • (applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ))
            (applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
              applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ) +
          applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i)
            (applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
              applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) ψ)) := by
      have hneg : ((1 : Matrix ιA ιA ℂ) ⊗ₖ (-(X_B i * Z_B i))) =
          -(((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B i * Z_B i))) := by
        rw [← neg_one_smul ℂ (X_B i * Z_B i), Matrix.kronecker_smul, neg_one_smul]
      simp only [applyOp_map_sub, ← applyOp_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul, smul_kronecker, kronecker_smul, applyOp_smul, hZXB, hneg,
        applyOp_neg, smul_add, smul_sub, smul_neg]
      abel
    rw [hrew, norm_smul, Complex.norm_I, one_mul]
    calc ‖applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ))
              (applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
                applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ) +
            applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i)
              (applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
                applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) ψ)‖
        ≤ ‖applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ))
              (applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
                applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ)‖ +
          ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i)
              (applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
                applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) ψ)‖ := norm_add_le _ _
      _ = ‖applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
            applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ‖ +
          ‖applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
            applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) ψ‖ := by
          rw [norm_applyOp_reflection ((hXA i).kronecker IsReflection.one),
            norm_applyOp_reflection (IsReflection.one.kronecker (hZB i))]
      _ ≤ ε + ε := add_le_add hZdiff hXdiff
      _ = 2 * ε := by ring
  let ψ' := extendedEPRState n ψ
  have hXterm :
      ‖applyOp ((X_A i ⊗ₖ pairQubitLeftOp n i pauliX) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliX) ⊗ₖ
            (X_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ'‖ ≤ ε := by
    have hL := applyOp_kronecker_extendedPsiState n (Real.pi / 4) ψ
      (X_A i) (pairQubitLeftOp n i pauliX) 1 1
    have hR := applyOp_kronecker_extendedPsiState n (Real.pi / 4) ψ
      1 (pairQubitRightOp n i pauliX) (X_B i) 1
    have heq :
        applyOp ((X_A i ⊗ₖ pairQubitLeftOp n i pauliX) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliX) ⊗ₖ
            (X_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ' =
        applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliX) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedEPRState n
            (applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
              applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B i) ψ)) := by
      rw [← one_kronecker_one (α := ℂ) (m := ιB) (n := Fin n → Bool × Bool)]
      simp only [ψ', extendedEPRState_eq]
      rw [hL, hR, applyOp_kronecker_extendedPsiState]
      ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
      simp only [PiLp.sub_apply, one_kronecker_one, applyOp_one,
        applyOp_pairQubitLeft_eq_right_pauliX]
      ring
    rw [heq, norm_applyOp_reflection ((IsReflection.one.kronecker
        (pairQubitRightOp_isReflection i pauliX_isReflection)).kronecker IsReflection.one),
      extendedEPRState_eq, norm_extendedPsiState]
    exact hXdiff
  have hZterm :
      ‖applyOp ((Z_A i ⊗ₖ pairQubitLeftOp n i pauliZ) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliZ) ⊗ₖ
            (Z_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ'‖ ≤ ε := by
    have hL := applyOp_kronecker_extendedPsiState n (Real.pi / 4) ψ
      (Z_A i) (pairQubitLeftOp n i pauliZ) 1 1
    have hR := applyOp_kronecker_extendedPsiState n (Real.pi / 4) ψ
      1 (pairQubitRightOp n i pauliZ) (Z_B i) 1
    have heq :
        applyOp ((Z_A i ⊗ₖ pairQubitLeftOp n i pauliZ) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliZ) ⊗ₖ
            (Z_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ' =
        applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliZ) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedEPRState n
            (applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
              applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ)) := by
      rw [← one_kronecker_one (α := ℂ) (m := ιB) (n := Fin n → Bool × Bool)]
      simp only [ψ', extendedEPRState_eq]
      rw [hL, hR, applyOp_kronecker_extendedPsiState]
      ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
      simp only [PiLp.sub_apply, one_kronecker_one, applyOp_one,
        applyOp_pairQubitLeft_eq_right_pauliZ]
      ring
    rw [heq, norm_applyOp_reflection ((IsReflection.one.kronecker
        (pairQubitRightOp_isReflection i pauliZ_isReflection)).kronecker IsReflection.one),
      extendedEPRState_eq, norm_extendedPsiState]
    exact hZdiff
  have hYterm :
      ‖applyOp (((Complex.I • (X_A i * Z_A i)) ⊗ₖ pairQubitLeftOp n i pauliY) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliY) ⊗ₖ
            ((Complex.I • (X_B i * Z_B i)) ⊗ₖ
              (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ'‖ ≤ 2 * ε := by
    have hL := applyOp_kronecker_extendedPsiState n (Real.pi / 4) ψ
      (Complex.I • (X_A i * Z_A i)) (pairQubitLeftOp n i pauliY) 1 1
    have hR := applyOp_kronecker_extendedPsiState n (Real.pi / 4) ψ
      1 (pairQubitRightOp n i pauliY) (Complex.I • (X_B i * Z_B i)) 1
    have heq :
        applyOp (((Complex.I • (X_A i * Z_A i)) ⊗ₖ pairQubitLeftOp n i pauliY) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliY) ⊗ₖ
            ((Complex.I • (X_B i * Z_B i)) ⊗ₖ
              (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ' =
        -applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliY) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedEPRState n
            (applyOp ((Complex.I • (X_A i * Z_A i)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ +
              applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (Complex.I • (X_B i * Z_B i))) ψ)) := by
      rw [← one_kronecker_one (α := ℂ) (m := ιB) (n := Fin n → Bool × Bool)]
      simp only [ψ', extendedEPRState_eq]
      rw [hL, hR, applyOp_kronecker_extendedPsiState]
      ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, one_kronecker_one, applyOp_one,
        applyOp_pairQubitLeft_eq_neg_right_pauliY]
      ring
    rw [heq, norm_neg, norm_applyOp_reflection ((IsReflection.one.kronecker
        (pairQubitRightOp_isReflection i pauliY_isReflection)).kronecker IsReflection.one),
      extendedEPRState_eq, norm_extendedPsiState]
    exact hYdiff
  have hdiff_eq :
      applyOp (aliceSwapOp X_A Z_A i ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
        applyOp (bobSwapOnAliceAncilla (ιA := ιA) X_B Z_B i) ψ' =
      ((2 : ℂ)⁻¹) •
        ((applyOp ((X_A i ⊗ₖ pairQubitLeftOp n i pauliX) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliX) ⊗ₖ
            (X_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ') +
        (applyOp ((Z_A i ⊗ₖ pairQubitLeftOp n i pauliZ) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliZ) ⊗ₖ
            (Z_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ') +
        (applyOp (((Complex.I • (X_A i * Z_A i)) ⊗ₖ pairQubitLeftOp n i pauliY) ⊗ₖ
            (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) ψ' -
          applyOp (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitRightOp n i pauliY) ⊗ₖ
            ((Complex.I • (X_B i * Z_B i)) ⊗ₖ
              (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ')) := by
    simp only [aliceSwapOp, bobSwapOnAliceAncilla, smul_kronecker, add_kronecker,
      one_kronecker_one, applyOp_smul, applyOp_add]
    rw [← smul_sub]
    congr 1
    abel
  change ‖applyOp _ ψ' - applyOp _ ψ'‖ ≤ 2 * ε
  rw [hdiff_eq, norm_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
  rw [h2]
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_add_le _ _) (add_le_add hXterm hZterm)) hYterm))
    (by norm_num)) ?_
  linarith

/-- **Lemma 2.6**:
for `i ≠ j` and `P_A` either `X_A` or `Z_A`, `‖[S_i, P_j ⊗ 1]_{AA'} |ψ'⟩‖ ≤ 3 ε`. -/
theorem pauli_swap_commute_on_different_qubits {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {n : ℕ}
    (θ : ℝ) {ψ : EuclideanSpace ℂ (ιA × ιB)}
    {X_A Z_A : Fin n → Matrix ιA ιA ℂ} {Z_B : Fin n → Matrix ιB ιB ℂ}
    (hXA : ∀ j, IsReflection (X_A j)) (hZB : ∀ j, IsReflection (Z_B j))
    {P : Matrix ιA ιA ℂ} (hP : IsReflection P)
    {ε : ℝ} (i : Fin n)
    (hcommX : ‖applyOp (commutator (X_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommZ : ‖applyOp (commutator (Z_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hstabZ : ‖applyOp (Z_A i ⊗ₖ Z_B i) ψ - ψ‖ ≤ ε) :
    ‖applyOp (commutator (aliceSwapOp X_A Z_A i)
          (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
        (extendedPsiState n θ ψ)‖ ≤ 3 * ε := by
  have hZdiff : ‖applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
      applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ‖ ≤ ε := by
    have h1 := hstabZ
    rw [show Z_A i ⊗ₖ Z_B i = ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) * (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      applyOp_mul, norm_applyOp_sub_reflection_eq (IsReflection.one.kronecker (hZB i))] at h1
    exact h1
  have hcommXZ : ‖applyOp (commutator (X_A i * Z_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ 4 * ε := by
    have hdecomp :
        applyOp (commutator (X_A i * Z_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ =
          applyOp (X_A i ⊗ₖ (1 : Matrix ιB ιB ℂ))
            (applyOp (commutator (Z_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ) +
          applyOp (commutator (X_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ))
            (applyOp (Z_A i ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
              applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i) ψ) +
          applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B i)
            (applyOp (commutator (X_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ) := by
      simp only [commutator_eq, applyOp_map_sub, ← applyOp_mul, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, sub_kronecker, sub_mul, applyOp_sub]
      simp only [Matrix.mul_assoc]
      abel
    have hcomm_bound (v : EuclideanSpace ℂ (ιA × ιB)) :
        ‖applyOp (commutator (X_A i) P ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
      rw [commutator_eq, sub_kronecker, applyOp_sub]
      have h1 : ‖applyOp ((X_A i * P) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ = ‖v‖ := by
        rw [show (X_A i * P) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
          (X_A i ⊗ₖ 1) * (P ⊗ₖ 1) by rw [← mul_kronecker_mul, Matrix.mul_one],
          applyOp_mul, norm_applyOp_reflection ((hXA i).kronecker IsReflection.one),
          norm_applyOp_reflection (hP.kronecker IsReflection.one)]
      have h2 : ‖applyOp ((P * X_A i) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ = ‖v‖ := by
        rw [show (P * X_A i) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
          (P ⊗ₖ 1) * (X_A i ⊗ₖ 1) by rw [← mul_kronecker_mul, Matrix.mul_one],
          applyOp_mul, norm_applyOp_reflection (hP.kronecker IsReflection.one),
          norm_applyOp_reflection ((hXA i).kronecker IsReflection.one)]
      calc ‖applyOp ((X_A i * P) ⊗ₖ 1) v - applyOp ((P * X_A i) ⊗ₖ 1) v‖
          ≤ ‖applyOp ((X_A i * P) ⊗ₖ 1) v‖ + ‖applyOp ((P * X_A i) ⊗ₖ 1) v‖ := norm_sub_le _ _
        _ = 2 * ‖v‖ := by rw [h1, h2]; ring
    rw [hdecomp]
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    rw [norm_applyOp_reflection ((hXA i).kronecker IsReflection.one),
      norm_applyOp_reflection (IsReflection.one.kronecker (hZB i))]
    have hmid := le_trans (hcomm_bound _) (mul_le_mul_of_nonneg_left hZdiff (by norm_num))
    linarith [hcommX, hcommZ]
  have hcomm_swap :
      commutator (aliceSwapOp X_A Z_A i)
        (P ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) =
      ((2 : ℂ)⁻¹) • (
        commutator (X_A i) P ⊗ₖ pairQubitLeftOp n i pauliX +
        commutator (Z_A i) P ⊗ₖ pairQubitLeftOp n i pauliZ +
        (Complex.I • commutator (X_A i * Z_A i) P) ⊗ₖ pairQubitLeftOp n i pauliY) := by
    rw [commutator_eq, aliceSwapOp, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    congr 1
    simp only [commutator_eq, add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub, sub_kronecker]
    abel
  have hterm_norm (M : Matrix ιA ιA ℂ) (Q : Matrix Bool Bool ℂ) (hQ : IsReflection Q) :
      ‖applyOp ((M ⊗ₖ pairQubitLeftOp n i Q) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ)‖ =
        ‖applyOp (M ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ := by
    rw [show (M ⊗ₖ pairQubitLeftOp n i Q) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ) =
      (((1 : Matrix ιA ιA ℂ) ⊗ₖ pairQubitLeftOp n i Q) ⊗ₖ
        (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ)) *
      ((M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        ((1 : Matrix ιB ιB ℂ) ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        one_kronecker_one, Matrix.one_mul],
      applyOp_mul,
      norm_applyOp_reflection
        ((IsReflection.one.kronecker (pairQubitLeftOp_isReflection i hQ)).kronecker
          IsReflection.one),
      norm_applyOp_orig_extendedPsiState]
  rw [hcomm_swap, smul_kronecker, add_kronecker, add_kronecker, applyOp_smul, applyOp_add,
    applyOp_add, norm_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
  rw [h2]
  have hbound_sum :
      ‖applyOp ((commutator (X_A i) P ⊗ₖ pairQubitLeftOp n i pauliX) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ) +
        applyOp ((commutator (Z_A i) P ⊗ₖ pairQubitLeftOp n i pauliZ) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ) +
        applyOp (((Complex.I • commutator (X_A i * Z_A i) P) ⊗ₖ pairQubitLeftOp n i pauliY) ⊗ₖ
          (1 : Matrix (ιB × (Fin n → Bool × Bool)) (ιB × (Fin n → Bool × Bool)) ℂ))
          (extendedPsiState n θ ψ)‖ ≤ ε + ε + 4 * ε := by
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) ?_) ?_)
    · rw [hterm_norm _ _ pauliX_isReflection, hterm_norm _ _ pauliZ_isReflection]
      exact add_le_add hcommX hcommZ
    · rw [hterm_norm _ _ pauliY_isReflection, smul_kronecker, applyOp_smul, norm_smul,
        Complex.norm_I, one_mul]
      exact hcommXZ
  refine le_trans (mul_le_mul_of_nonneg_left hbound_sum (by norm_num)) ?_
  linarith

end Papers.arxiv_1610_00771
