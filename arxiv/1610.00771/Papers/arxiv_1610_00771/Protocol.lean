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
public import Papers.arxiv_1610_00771.Strategy

/-!
# Section 3.2: Protocol Completeness, Theorem 3.2, and Combined Robustness

Formalizes completeness of the honest `n`-EPR strategy (`honestStrategy`, Section 3.2.1),
soundness (**Theorem 3.2**), and the combined `O(n^{5/2} √δ)`
robustness corollary (`protocol_robustness`, L610) of Chao–Reichardt–Sutherland–Vidick
(`arXiv:1610.00771`), all proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1610_00771.honestStrategy`: honest `n`-EPR strategy (Section 3.2.1).
* `Papers.arxiv_1610_00771.doubleEmbedState`: doubling embedding into `(ℂ² ⊗ H_A) ⊗ (ℂ² ⊗ H_B)`.

## Main results

* `Papers.arxiv_1610_00771.acceptProb_honestStrategy`: completeness (`acceptProb = omegaOpt`).
* `Papers.arxiv_1610_00771.n_epr_soundness`: **Theorem 3.2**.
* `Papers.arxiv_1610_00771.protocol_robustness`: combined `O(n^{5/2} √δ)` self-testing guarantee
  (L610).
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

private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

private theorem kronecker_neg {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

/-! ### Completeness: Honest `n`-EPR strategy (Section 3.2.1) -/

/-- Honest `n`-EPR strategy from Section 3.2.1 (L567–583). -/
noncomputable def honestStrategy (n : ℕ) :
    ProtocolStrategy n (Fin n → Bool) (Fin n → Bool) where
  state := maxEntangled (Fin n → Bool)
  norm_state := by
    rw [← psiThetaTensorPower_pi_div_four]
    exact norm_psiThetaTensorPower (Real.pi / 4) n
  Z_A i := qubitOp n i pauliZ
  X_A i := qubitOp n i pauliX
  Z_B i := qubitOp n i pauliZ
  X_B i := qubitOp n i pauliX
  isReflection_Z_A i := qubitOp_isReflection i pauliZ_isReflection
  isReflection_X_A i := qubitOp_isReflection i pauliX_isReflection
  isReflection_Z_B i := qubitOp_isReflection i pauliZ_isReflection
  isReflection_X_B i := qubitOp_isReflection i pauliX_isReflection
  measA i j hij b c :=
    TwoBitProjMeas.ofCommutingReflections
      (qubitOp n i (if b then chshOptBob1 else Gate.hadamardMatrix))
      (qubitOp n j (if c then chshOptBob1 else Gate.hadamardMatrix))
      (qubitOp_isReflection i (by cases b <;> [exact hadamardMatrix_isReflection;
        exact chshOptBob1_isReflection]))
      (qubitOp_isReflection j (by cases c <;> [exact hadamardMatrix_isReflection;
        exact chshOptBob1_isReflection]))
      (commutator_eq_zero_iff.mpr (qubitOp_commute (ne_of_lt hij) _ _))
  measB i j hij b c :=
    TwoBitProjMeas.ofCommutingReflections
      (qubitOp n i (if b then chshOptBob1 else Gate.hadamardMatrix))
      (qubitOp n j (if c then chshOptBob1 else Gate.hadamardMatrix))
      (qubitOp_isReflection i (by cases b <;> [exact hadamardMatrix_isReflection;
        exact chshOptBob1_isReflection]))
      (qubitOp_isReflection j (by cases c <;> [exact hadamardMatrix_isReflection;
        exact chshOptBob1_isReflection]))
      (commutator_eq_zero_iff.mpr (qubitOp_commute (ne_of_lt hij) _ _))

private theorem honest_expect_qubitOp (n : ℕ) (i : Fin n) (M₁ M₂ : Matrix Bool Bool ℂ) :
    star (maxEntangled (Fin n → Bool)).ofLp ⬝ᵥ
        (applyOp (qubitOp n i M₁ ⊗ₖ qubitOp n i M₂) (maxEntangled (Fin n → Bool))).ofLp =
      star bell.ofLp ⬝ᵥ (applyOp (M₁ ⊗ₖ M₂) bell).ofLp := by
  have hvec {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
      (applyOp A v).ofLp = A *ᵥ v.ofLp := by ext p; exact applyOp_apply A v p
  rw [hvec, hvec, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, bell_eq_maxEntangled,
    star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
  have htr : ((qubitOp n i M₁)ᵀ * qubitOp n i M₂).trace =
      (2 : ℂ) ^ (n - 1) * (M₁ᵀ * M₂).trace := by
    have hT : (qubitOp n i M₁)ᵀ = qubitOp n i M₁ᵀ := by
      ext x y
      simp only [transpose_apply, qubitOp_apply]
      have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
        forall_congr' fun k => imp_congr_right fun _ => eq_comm
      simp only [hiff]
    rw [hT, qubitOp_mul, Matrix.trace]
    have hdiag (x : Fin n → Bool) :
        Matrix.diag (qubitOp n i (M₁ᵀ * M₂)) x = (M₁ᵀ * M₂) (x i) (x i) := by
      simp [Matrix.diag_apply, qubitOp_apply]
    simp_rw [hdiag]
    let e := Equiv.piSplitAt i (fun _ : Fin n => Bool)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hval (a : Bool) (r : {k : Fin n // k ≠ i} → Bool) :
        e.symm (a, r) i = a := by
      simp [e]
    simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_unique,
      Fintype.card_fin]
    rw [← Finset.mul_sum, Matrix.trace]
    simp [Matrix.diag_apply]
  rw [htr, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : ((2 ^ n : ℕ) : ℂ) = 2 * (2 : ℂ) ^ (n - 1) := by
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hn1]
  rw [hpow]
  have hne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]; norm_num

/-- **Completeness** (Section 3.2.1, L579–583): the honest `n`-EPR strategy (`n ≥ 2`) is accepted
with probability `ω_opt = (1/3)(1 + 2 cos²(π/8))`. -/
theorem acceptProb_honestStrategy {n : ℕ} (hn : 2 ≤ n) :
    acceptProb (honestStrategy n) = omegaOpt := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : subProtocol1Prob (honestStrategy n) = 1 := by
    rw [subProtocol1Prob_eq]
    have hterm (i : Fin n) :
        agreeProb (honestStrategy n).state ((honestStrategy n).Z_A i) ((honestStrategy n).Z_B i) +
        agreeProb (honestStrategy n).state ((honestStrategy n).X_A i) ((honestStrategy n).X_B i) =
        2 := by
      have hZ :
          agreeProb (honestStrategy n).state (qubitOp n i pauliZ) (qubitOp n i pauliZ) = 1 := by
        dsimp only [honestStrategy]
        rw [agreeProb_eq, honest_expect_qubitOp]
        have hZZ : applyOp (pauliZ ⊗ₖ pauliZ) bell = bell := by
          rw [show pauliZ ⊗ₖ pauliZ = (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (1 ⊗ₖ pauliZ) by
            rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], applyOp_mul,
            ← applyOp_pauliZ_kronecker_bell, ← applyOp_mul, ← mul_kronecker_mul,
            pauliZ_isReflection.mul_self, Matrix.mul_one, one_kronecker_one, applyOp_one]
        have h1 : star bell.ofLp ⬝ᵥ bell.ofLp = 1 := by
          have h := inner_eq_star_dotProduct bell bell
          rw [inner_self_eq_norm_sq_to_K, norm_bell] at h
          simpa using h.symm
        rw [hZZ, h1, Complex.one_re]; norm_num
      have hX :
          agreeProb (honestStrategy n).state (qubitOp n i pauliX) (qubitOp n i pauliX) = 1 := by
        dsimp only [honestStrategy]
        rw [agreeProb_eq, honest_expect_qubitOp]
        have hXX : applyOp (pauliX ⊗ₖ pauliX) bell = bell := by
          rw [show pauliX ⊗ₖ pauliX = (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (1 ⊗ₖ pauliX) by
            rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], applyOp_mul,
            ← applyOp_pauliX_kronecker_bell, ← applyOp_mul, ← mul_kronecker_mul,
            pauliX_isReflection.mul_self, Matrix.mul_one, one_kronecker_one, applyOp_one]
        have h1 : star bell.ofLp ⬝ᵥ bell.ofLp = 1 := by
          have h := inner_eq_star_dotProduct bell bell
          rw [inner_self_eq_norm_sq_to_K, norm_bell] at h
          simpa using h.symm
        rw [hXX, h1, Complex.one_re]; norm_num
      change agreeProb _ (qubitOp n i pauliZ) (qubitOp n i pauliZ) +
        agreeProb _ (qubitOp n i pauliX) (qubitOp n i pauliX) = 2
      rw [hZ, hX]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmargB (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
      (honestStrategy n).margObsB i j hij b c =
        qubitOp n i (if b then chshOptBob1 else Gate.hadamardMatrix) := by
    rw [ProtocolStrategy.margObsB_eq]
    by_cases hlt : i < j
    · rw [dite_eq_left hlt]; dsimp only [honestStrategy]
      exact TwoBitProjMeas.margFirst_ofCommutingReflections _ _ _ _ _
    · rw [dite_eq_right hlt]; dsimp only [honestStrategy]
      exact TwoBitProjMeas.margSecond_ofCommutingReflections _ _ _ _ _
  have hchsh_i (i : Fin n) :
      chshWinProb (maxEntangled (Fin n → Bool)) (qubitOp n i pauliZ) (qubitOp n i pauliX)
        (qubitOp n i Gate.hadamardMatrix) (qubitOp n i chshOptBob1) =
        Real.cos (Real.pi / 8) ^ 2 := by
    rw [← chshWinProb_optimal, chshWinProb_eq, chshWinProb_eq, chshCorrelation_eq,
      chshCorrelation_eq]
    congr 3
    simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
      dotProduct_add, honest_expect_qubitOp]
  have h2 : subProtocol2Prob (honestStrategy n) = Real.cos (Real.pi / 8) ^ 2 := by
    rw [subProtocol2Prob_eq]
    have hterm (p : {x // x ∈ (Finset.univ : Finset (Fin n)).offDiag}) (c : Bool) :
        chshWinProb (honestStrategy n).state ((honestStrategy n).Z_A p.1.1)
          ((honestStrategy n).X_A p.1.1)
          ((honestStrategy n).margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
          ((honestStrategy n).margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c) =
        Real.cos (Real.pi / 8) ^ 2 := by
      rw [hmargB, hmargB]; exact hchsh_i p.1.1
    simp_rw [hterm, Fintype.sum_bool, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_attach, card_offDiag_fin n]
    have hn_sub : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn_pos.ne', hn_sub]; ring
  have h3 : subProtocol3Prob (honestStrategy n) = Real.cos (Real.pi / 8) ^ 2 := by
    rw [subProtocol3Prob_eq]
    have hswap : (honestStrategy n).swap = honestStrategy n := by
      have hst : reindexVec (Equiv.prodComm (Fin n → Bool) (Fin n → Bool))
          (maxEntangled (Fin n → Bool)) = maxEntangled (Fin n → Bool) := by
        ext ⟨x, y⟩
        simp only [reindexVec_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap,
          maxEntangled_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Ne.symm hxy]
      exact ProtocolStrategy.ext (by rw [ProtocolStrategy.swap_state]; exact hst)
        (by simp [honestStrategy]) (by simp [honestStrategy]) (by simp [honestStrategy])
        (by simp [honestStrategy]) (by simp [honestStrategy]) (by simp [honestStrategy])
    rw [hswap, h2]
  rw [acceptProb_eq, omegaOpt_eq, h1, h2, h3]; ring

/-! ### Doubling extension and Theorem 3.2 (`t:nEPRsoundness`) -/

/-- Embed `|ψ⟩ ∈ H_A ⊗ H_B` into `(ℂ² ⊗ H_A) ⊗ (ℂ² ⊗ H_B)` supported on `|00⟩` (`false, false`). -/
noncomputable def doubleEmbedState {ιA ιB : Type*}
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    EuclideanSpace ℂ ((Bool × ιA) × (Bool × ιB)) :=
  WithLp.toLp 2 fun p => if p.1.1 = false ∧ p.2.1 = false then ψ.ofLp (p.1.2, p.2.2) else 0

@[simp]
theorem doubleEmbedState_apply {ιA ιB : Type*}
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (a : Bool) (x : ιA) (b : Bool) (y : ιB) :
    (doubleEmbedState ψ).ofLp ((a, x), (b, y)) =
      if a = false ∧ b = false then ψ.ofLp (x, y) else 0 := by rfl

theorem norm_doubleEmbedState {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    ‖doubleEmbedState ψ‖ = ‖ψ‖ := by
  have hsq : ‖doubleEmbedState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, doubleEmbedState_apply]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem applyOp_pauliZ_kronecker_doubleEmbedState {ιA ιB : Type*}
    [Fintype ιA] [Fintype ιB] (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    applyOp ((pauliZ ⊗ₖ A) ⊗ₖ (pauliZ ⊗ₖ B)) (doubleEmbedState ψ) =
      doubleEmbedState (applyOp (A ⊗ₖ B) ψ) := by
  ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
  simp only [applyOp_apply, doubleEmbedState_apply, mulVec, dotProduct]
  conv_lhs => rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, doubleEmbedState_apply, kroneckerMap_apply]
  cases a <;> cases b <;> simp

private theorem applyOp_pauliZ_one_kronecker_doubleEmbedState {ιA ιB : Type*}
    [Fintype ιA] [Fintype ιB] (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    applyOp ((pauliZ ⊗ₖ A) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ B)) (doubleEmbedState ψ) =
      doubleEmbedState (applyOp (A ⊗ₖ B) ψ) := by
  ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
  simp only [applyOp_apply, doubleEmbedState_apply, mulVec, dotProduct]
  conv_lhs => rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, doubleEmbedState_apply, kroneckerMap_apply]
  cases a <;> cases b <;> simp

private theorem chshWinProb_doubleEmbed {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB))
    (A₀ A₁ : Matrix ιA ιA ℂ) (B₀ B₁ : Matrix ιB ιB ℂ) :
    chshWinProb (doubleEmbedState ψ) (pauliZ ⊗ₖ A₀) (pauliZ ⊗ₖ A₁)
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ B₀) ((1 : Matrix Bool Bool ℂ) ⊗ₖ B₁) =
      chshWinProb ψ A₀ A₁ B₀ B₁ := by
  have hterm (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
      star (doubleEmbedState ψ).ofLp ⬝ᵥ
          (applyOp ((pauliZ ⊗ₖ A) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ B))
            (doubleEmbedState ψ)).ofLp =
        star ψ.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) ψ).ofLp := by
    rw [applyOp_pauliZ_one_kronecker_doubleEmbedState, dotProduct, dotProduct]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, doubleEmbedState_apply]; simp
  rw [chshWinProb_eq, chshWinProb_eq, chshCorrelation_eq, chshCorrelation_eq]
  congr 3
  simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
    dotProduct_add, hterm]

private theorem subProtocol1_elem_bound {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) {δ : ℝ} (hδ : 0 ≤ δ)
    (hacc : omegaOpt - δ ≤ acceptProb S) (i : Fin n) :
    ‖applyOp (S.Z_A i ⊗ₖ S.Z_B i) S.state - S.state‖ ≤ 5 * (n : ℝ) * Real.sqrt δ ∧
    ‖applyOp (S.X_A i ⊗ₖ S.X_B i) S.state - S.state‖ ≤ 5 * (n : ℝ) * Real.sqrt δ := by
  have h2 := subProtocol2Prob_le_cos_sq hn S
  have h3 := subProtocol2Prob_le_cos_sq hn S.swap
  have h1_ge : 1 - 3 * δ ≤ subProtocol1Prob S := by
    rw [acceptProb_eq, omegaOpt_eq, subProtocol3Prob_eq] at hacc; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hn
  have hsum_le :
      ∑ k : Fin n, ((1 - agreeProb S.state (S.Z_A k) (S.Z_B k)) +
        (1 - agreeProb S.state (S.X_A k) (S.X_B k))) ≤ 6 * (n : ℝ) * δ := by
    have hrew : ∑ k : Fin n, ((1 - agreeProb S.state (S.Z_A k) (S.Z_B k)) +
        (1 - agreeProb S.state (S.X_A k) (S.X_B k))) =
        2 * (n : ℝ) - ∑ k : Fin n, (agreeProb S.state (S.Z_A k) (S.Z_B k) +
          agreeProb S.state (S.X_A k) (S.X_B k)) := by
      have h2n : (2 * (n : ℝ)) = ∑ _k : Fin n, (2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h2n, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    rw [subProtocol1Prob_eq, one_div,
      le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))] at h1_ge
    nlinarith
  have hnonneg (k : Fin n) :
      0 ≤ (1 - agreeProb S.state (S.Z_A k) (S.Z_B k)) +
        (1 - agreeProb S.state (S.X_A k) (S.X_B k)) := by
    linarith [agreeProb_le_one S.norm_state (S.isReflection_Z_A k) (S.isReflection_Z_B k),
      agreeProb_le_one S.norm_state (S.isReflection_X_A k) (S.isReflection_X_B k)]
  have hi_le : (1 - agreeProb S.state (S.Z_A i) (S.Z_B i)) +
      (1 - agreeProb S.state (S.X_A i) (S.X_B i)) ≤ 6 * (n : ℝ) * δ :=
    le_trans (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i)) hsum_le
  have hnorm_bound {A : Matrix ιA ιA ℂ} {B : Matrix ιB ιB ℂ}
      (hA : IsReflection A) (hB : IsReflection B)
      (hprob : 1 - agreeProb S.state A B ≤ 6 * (n : ℝ) * δ) :
      ‖applyOp (A ⊗ₖ B) S.state - S.state‖ ≤ 5 * (n : ℝ) * Real.sqrt δ := by
    rw [agreeProb_eq_one_sub_quarter_norm_sq S.norm_state hA hB] at hprob
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide) hn
    have hsq : ‖applyOp (A ⊗ₖ B) S.state - S.state‖ ^ 2 ≤ (5 * (n : ℝ) * Real.sqrt δ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hδ]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  constructor
  · exact hnorm_bound (S.isReflection_Z_A i) (S.isReflection_Z_B i)
      (by linarith [agreeProb_le_one S.norm_state (S.isReflection_X_A i) (S.isReflection_X_B i)])
  · exact hnorm_bound (S.isReflection_X_A i) (S.isReflection_X_B i)
      (by linarith [agreeProb_le_one S.norm_state (S.isReflection_Z_A i) (S.isReflection_Z_B i)])

private theorem subProtocol2_elem_bound {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) {δ : ℝ}
    (hacc : omegaOpt - δ ≤ acceptProb S)
    (i j : Fin n) (hij : i ≠ j) (c : Bool) :
    Real.cos (Real.pi / 8) ^ 2 - 6 * (n : ℝ) * ((n : ℝ) - 1) * δ ≤
      chshWinProb S.state (S.Z_A i) (S.X_A i)
        (S.margObsB i j hij false c) (S.margObsB i j hij true c) := by
  have h1 := subProtocol1Prob_le_one (le_trans (by decide) hn) S
  have h3 := subProtocol2Prob_le_cos_sq hn S.swap
  have h2_ge : Real.cos (Real.pi / 8) ^ 2 - 3 * δ ≤ subProtocol2Prob S := by
    rw [acceptProb_eq, omegaOpt_eq, subProtocol3Prob_eq] at hacc; linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  let f : {x // x ∈ (Finset.univ : Finset (Fin n)).offDiag} → Bool → ℝ := fun p b =>
    Real.cos (Real.pi / 8) ^ 2 -
      chshWinProb S.state (S.Z_A p.1.1) (S.X_A p.1.1)
        (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false b)
        (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true b)
  have hf_nn (p : {x // x ∈ (Finset.univ : Finset (Fin n)).offDiag}) (b : Bool) : 0 ≤ f p b := by
    dsimp only [f]
    linarith [chshWinProb_le_cos_sq_pi_div_eight S.norm_state
      (S.isReflection_Z_A p.1.1) (S.isReflection_X_A p.1.1)
      (S.margObsB_isReflection p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false b)
      (S.margObsB_isReflection p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true b)]
  have hsum_le :
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach, ∑ b : Bool, f p b ≤
        6 * (n : ℝ) * ((n : ℝ) - 1) * δ := by
    have hrew :
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach, ∑ b : Bool, f p b =
          2 * (n : ℝ) * ((n : ℝ) - 1) * Real.cos (Real.pi / 8) ^ 2 -
            ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
              ∑ b : Bool,
                chshWinProb S.state (S.Z_A p.1.1) (S.X_A p.1.1)
                  (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false b)
                  (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true b) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        Finset.card_attach, nsmul_eq_mul, card_offDiag_fin n]
      ring
    rw [hrew]
    rw [subProtocol2Prob_eq, one_div, le_inv_mul_iff₀ hden] at h2_ge
    nlinarith
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hterm_le : f ⟨(i, j), hmem⟩ c ≤ 6 * (n : ℝ) * ((n : ℝ) - 1) * δ := by
    calc f ⟨(i, j), hmem⟩ c
        ≤ ∑ b : Bool, f ⟨(i, j), hmem⟩ b :=
          Finset.single_le_sum (fun b _ => hf_nn _ b) (Finset.mem_univ c)
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach, ∑ b : Bool, f p b :=
          Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun b _ => hf_nn p b)
            (Finset.mem_attach _ _)
      _ ≤ 6 * (n : ℝ) * ((n : ℝ) - 1) * δ := hsum_le
  dsimp only [f] at hterm_le
  linarith

private theorem sqrt_six_mul_n_sub_one_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt (6 * (n : ℝ) * ((n : ℝ) - 1) * δ) ≤ (5 / 2 : ℝ) * (n : ℝ) * Real.sqrt δ := by
  have hsq : 6 * (n : ℝ) * ((n : ℝ) - 1) * δ ≤ ((5 / 2 : ℝ) * (n : ℝ) * Real.sqrt δ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hδ]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Side-specific soundness bounds for Player 1 (Alice) under the doubling extension.
Used symmetrically for Alice (`S`) and Bob (`S.swap`). -/
private theorem n_epr_soundness_alice {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) {δ : ℝ} (hδ : 0 ≤ δ)
    (hacc : omegaOpt - δ ≤ acceptProb S) :
    let ψ_ext := doubleEmbedState S.state
    let Z'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.Z_A i
    let X'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.X_A i
    let Xbar_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i =>
      polarBasisXBar (Z'_A i) (X'_A i)
        (pauliZ_isReflection.kronecker (S.isReflection_Z_A i))
        (pauliZ_isReflection.kronecker (S.isReflection_X_A i))
        (hasBalancedEigenspaces_pauliZ_kronecker (S.Z_A i))
    (∀ i, ‖applyOp ((X'_A i - Xbar_A i) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
      60 * (n : ℝ) * Real.sqrt δ) ∧
    (∀ i j, i ≠ j →
      ‖applyOp (commutator (Z'_A i) (Z'_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
        464 * (n : ℝ) * Real.sqrt δ ∧
      ‖applyOp (commutator (Z'_A i) (Xbar_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
        464 * (n : ℝ) * Real.sqrt δ ∧
      ‖applyOp (commutator (Xbar_A i) (Z'_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
        464 * (n : ℝ) * Real.sqrt δ ∧
      ‖applyOp (commutator (Xbar_A i) (Xbar_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
        464 * (n : ℝ) * Real.sqrt δ) := by
  dsimp only
  set ψ_ext := doubleEmbedState S.state
  have hψ_ext : ‖ψ_ext‖ = 1 := by rw [norm_doubleEmbedState, S.norm_state]
  set Z'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.Z_A i
  set X'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.X_A i
  have hZ'_A (i : Fin n) : IsReflection (Z'_A i) :=
    pauliZ_isReflection.kronecker (S.isReflection_Z_A i)
  have hX'_A (i : Fin n) : IsReflection (X'_A i) :=
    pauliZ_isReflection.kronecker (S.isReflection_X_A i)
  have hbal_A (i : Fin n) : HasBalancedEigenspaces (Z'_A i) :=
    hasBalancedEigenspaces_pauliZ_kronecker (S.Z_A i)
  set Xbar_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i =>
    polarBasisXBar (Z'_A i) (X'_A i) (hZ'_A i) (hX'_A i) (hbal_A i)
  have hXbar_A (i : Fin n) : IsReflection (Xbar_A i) :=
    polarBasisXBar_isReflection (Z'_A i) (X'_A i) (hZ'_A i) (hX'_A i) (hbal_A i)
  have hanti_A (i : Fin n) : anticommutator (Z'_A i) (Xbar_A i) = 0 :=
    polarBasisXBar_anticommute (Z'_A i) (X'_A i) (hZ'_A i) (hX'_A i) (hbal_A i)
  set γ : ℝ := 6 * (n : ℝ) * ((n : ℝ) - 1) * δ
  have hγ : 0 ≤ γ := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    dsimp only [γ]; positivity
  have hsqrtγ : Real.sqrt γ ≤ (5 / 2 : ℝ) * (n : ℝ) * Real.sqrt δ :=
    sqrt_six_mul_n_sub_one_le hδ
  have hwin_ext (i j : Fin n) (hij : i ≠ j) (c : Bool) :
      Real.cos (Real.pi / 8) ^ 2 - γ ≤
        chshWinProb ψ_ext (Z'_A i) (X'_A i)
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB i j hij false c)
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB i j hij true c) := by
    rw [chshWinProb_doubleEmbed]
    exact subProtocol2_elem_bound hn S hacc i j hij c
  constructor
  · intro i
    have hex_j : ∃ j : Fin n, i ≠ j := by
      by_cases hi : i.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have h1 := congrArg Fin.val h; dsimp only at h1; omega
      · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        have h1 := congrArg Fin.val h; dsimp only at h1; omega
    obtain ⟨j, hij⟩ := hex_j
    obtain ⟨hanti, _⟩ := chsh_anticomm_both hψ_ext (hZ'_A i) (hX'_A i)
      ((IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection i j hij false false))
      ((IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection i j hij true false))
      hγ (hwin_ext i j hij false)
    have hclose := le_trans (norm_sub_polarBasisXBar_left_le (Z'_A i) (X'_A i)
      (hZ'_A i) (hX'_A i) (hbal_A i) ψ_ext) hanti
    nlinarith
  · intro i j hij
    let H (k : Fin n) (b : Bool) : Matrix (Bool × ιA) (Bool × ιA) ℂ :=
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (Z'_A k + bitSign b • Xbar_A k)
    have hH_refl (k : Fin n) (b : Bool) : IsReflection (H k b) := by
      refine IsReflection.of_parts ?_ ?_
      · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
          (hZ'_A k).conjTranspose_eq, (hXbar_A k).conjTranspose_eq, star_bitSign,
          Complex.star_def, Complex.conj_ofReal]
      · dsimp only [H]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hZ'_A k).mul_self,
          (hXbar_A k).mul_self, bitSign_mul_self, one_smul]
        have ha : Z'_A k * Xbar_A k + Xbar_A k * Z'_A k = 0 := by
          rw [← anticommutator_eq]; exact hanti_A k
        have hmid : (1 + bitSign b • (Z'_A k * Xbar_A k)) +
            (bitSign b • (Xbar_A k * Z'_A k) + 1) = (2 : ℂ) • 1 := by
          calc _ = ((1 : Matrix _ _ ℂ) + 1) +
                bitSign b • (Z'_A k * Xbar_A k + Xbar_A k * Z'_A k) := by rw [smul_add]; abel
            _ = (2 : ℂ) • 1 := by
                rw [ha, smul_zero, add_zero, show (2 : ℂ) = 1 + 1 by norm_num, add_smul]
                simp only [one_smul]
        rw [hmid, smul_smul]
        have hinv : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
        rw [hinv, one_smul]
    have hstab (u v : Fin n) (huv : u ≠ v) (b c : Bool) :
        ‖applyOp (H u b ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext -
          applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv b c)) ψ_ext‖ ≤
          58 * (n : ℝ) * Real.sqrt δ := by
      have hch := chsh_hadamard_stabilizer hψ_ext (hZ'_A u) (hX'_A u)
        ((IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection u v huv false c))
        ((IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection u v huv true c))
        (hbal_A u) hγ (hwin_ext u v huv c) b
      dsimp only at hch
      have hRb : IsReflection ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv b c) :=
        (IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection u v huv b c)
      have hite : (if b then (1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv true c
          else (1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv false c) =
          (1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv b c := by cases b <;> rfl
      rw [hite] at hch
      have hrew : H u b ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv b c) =
          ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB u v huv b c)) *
          (H u b ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) := by
        rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hH_eq : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
          (Z'_A u + (if b then (-1 : ℂ) else 1) • Xbar_A u) = H u b := by
        cases b <;> simp [H]
      rw [hH_eq, hrew, applyOp_mul,
        norm_applyOp_sub_reflection_eq ((IsReflection.one (ι := Bool × ιA)).kronecker hRb)] at hch
      have hnn : 0 ≤ (n : ℝ) * Real.sqrt δ := by positivity
      linarith [hch, hsqrtγ]
    have hcomm_H (b c : Bool) :
        ‖applyOp (commutator (H i b) (H j c) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          232 * (n : ℝ) * Real.sqrt δ := by
      let R1 := (1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB i j hij b c
      let R2 := (1 : Matrix Bool Bool ℂ) ⊗ₖ S.margObsB j i hij.symm c b
      have hR1 : IsReflection R1 :=
        (IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection i j hij b c)
      have hR2 : IsReflection R2 :=
        (IsReflection.one (ι := Bool)).kronecker (S.margObsB_isReflection j i hij.symm c b)
      have hR12 : R2 * R1 = R1 * R2 := by
        simp only [R1, R2, ← mul_kronecker_mul, Matrix.mul_one]
        congr 1; exact (commutator_eq_zero_iff.mp (S.margObsB_commute i j hij b c)).symm
      have hs1 : ‖applyOp ((H i b * H j c) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext -
          applyOp (H i b ⊗ₖ R2) ψ_ext‖ ≤ 58 * (n : ℝ) * Real.sqrt δ := by
        rw [show (H i b * H j c) ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ) =
            (H i b ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ)) * (H j c ⊗ₖ 1) by
            rw [← mul_kronecker_mul, Matrix.mul_one],
          show H i b ⊗ₖ R2 = (H i b ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ)) * (1 ⊗ₖ R2) by
            rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
          applyOp_mul, applyOp_mul, ← applyOp_map_sub,
          norm_applyOp_reflection ((hH_refl i b).kronecker (IsReflection.one (ι := Bool × ιB)))]
        exact hstab j i hij.symm c b
      have hs2 : ‖applyOp (H i b ⊗ₖ R2) ψ_ext -
          applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ (R2 * R1)) ψ_ext‖ ≤
          58 * (n : ℝ) * Real.sqrt δ := by
        rw [show H i b ⊗ₖ R2 = ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ R2) * (H i b ⊗ₖ 1) by
            rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
          show (1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ (R2 * R1) =
            ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ R2) * ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ R1) by
            rw [← mul_kronecker_mul (1 : Matrix (Bool × ιA) _ ℂ) 1 R2 R1, Matrix.one_mul],
          applyOp_mul, applyOp_mul, ← applyOp_map_sub,
          norm_applyOp_reflection ((IsReflection.one (ι := Bool × ιA)).kronecker hR2)]
        exact hstab i j hij b c
      have hs3 : ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ (R1 * R2)) ψ_ext -
          applyOp (H j c ⊗ₖ R1) ψ_ext‖ ≤ 58 * (n : ℝ) * Real.sqrt δ := by
        rw [show H j c ⊗ₖ R1 = ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ R1) * (H j c ⊗ₖ 1) by
            rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
          show (1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ (R1 * R2) =
            ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ R1) * ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ R2) by
            rw [← mul_kronecker_mul (1 : Matrix (Bool × ιA) _ ℂ) 1 R1 R2, Matrix.one_mul],
          applyOp_mul, applyOp_mul, ← applyOp_map_sub,
          norm_applyOp_reflection ((IsReflection.one (ι := Bool × ιA)).kronecker hR1),
          norm_sub_rev]
        exact hstab j i hij.symm c b
      have hs4 : ‖applyOp (H j c ⊗ₖ R1) ψ_ext -
          applyOp ((H j c * H i b) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          58 * (n : ℝ) * Real.sqrt δ := by
        rw [show (H j c * H i b) ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ) =
            (H j c ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ)) * (H i b ⊗ₖ 1) by
            rw [← mul_kronecker_mul, Matrix.mul_one],
          show H j c ⊗ₖ R1 = (H j c ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ)) * (1 ⊗ₖ R1) by
            rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
          applyOp_mul, applyOp_mul, ← applyOp_map_sub,
          norm_applyOp_reflection ((hH_refl j c).kronecker (IsReflection.one (ι := Bool × ιB))),
          norm_sub_rev]
        exact hstab i j hij b c
      have hsub : commutator (H i b) (H j c) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ) =
          (H i b * H j c) ⊗ₖ 1 - (H j c * H i b) ⊗ₖ 1 := by
        rw [commutator_eq, sub_kronecker]
      rw [hsub, applyOp_sub]
      rw [hR12] at hs2
      calc ‖applyOp ((H i b * H j c) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext -
              applyOp ((H j c * H i b) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖
          ≤ ‖applyOp ((H i b * H j c) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext -
              applyOp (H i b ⊗ₖ R2) ψ_ext‖ +
            (‖applyOp (H i b ⊗ₖ R2) ψ_ext -
              applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ (R1 * R2)) ψ_ext‖ +
            (‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ (R1 * R2)) ψ_ext -
              applyOp (H j c ⊗ₖ R1) ψ_ext‖ +
            ‖applyOp (H j c ⊗ₖ R1) ψ_ext -
              applyOp ((H j c * H i b) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖)) :=
            le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _) (add_le_add le_rfl
              (le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
                (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))))
        _ ≤ 232 * (n : ℝ) * Real.sqrt δ := by linarith
    -- Unscale H_i^b * H_j^c by 2 to get [Z_i + s_b Xbar_i, Z_j + s_c Xbar_j]
    let C (b c : Bool) : Matrix (Bool × ιA) (Bool × ιA) ℂ :=
      commutator (Z'_A i + bitSign b • Xbar_A i) (Z'_A j + bitSign c • Xbar_A j)
    have hC_bound (b c : Bool) :
        ‖applyOp (C b c ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ := by
      have hC_eq : C b c = (2 : ℂ) • commutator (H i b) (H j c) := by
        dsimp only [C, H]
        rw [commutator_eq, commutator_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, smul_smul, ← smul_sub, smul_smul]
        have h2 : (2 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
        rw [h2, one_smul]
      rw [hC_eq, smul_kronecker, applyOp_smul, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith [hcomm_H b c]
    have hC_expand (b c : Bool) :
        C b c = commutator (Z'_A i) (Z'_A j) + bitSign c • commutator (Z'_A i) (Xbar_A j) +
          bitSign b • commutator (Xbar_A i) (Z'_A j) +
          (bitSign b * bitSign c) • commutator (Xbar_A i) (Xbar_A j) := by
      simp only [C, commutator_eq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_sub]
      rw [mul_comm (bitSign c) (bitSign b)]; abel
    have havg {M : Matrix (Bool × ιA) (Bool × ιA) ℂ} (s00 s01 s10 s11 : ℂ)
        (hs00 : ‖s00‖ = 1) (hs01 : ‖s01‖ = 1) (hs10 : ‖s10‖ = 1) (hs11 : ‖s11‖ = 1)
        (hlin : (4 : ℂ) • M =
          s00 • C false false + s01 • C false true + s10 • C true false + s11 • C true true) :
        ‖applyOp (M ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ := by
      have h4 : (4 : ℝ) * ‖applyOp (M ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ =
          ‖applyOp (((4 : ℂ) • M) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ := by
        rw [smul_kronecker, applyOp_smul, norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have hle :
          ‖applyOp (((4 : ℂ) • M) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
            4 * (464 * (n : ℝ) * Real.sqrt δ) := by
        rw [hlin]
        simp only [add_kronecker, smul_kronecker, applyOp_add, applyOp_smul]
        refine le_trans (norm_add_le _ _) (le_trans (add_le_add (le_trans (norm_add_le _ _)
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) ?_)
        simp only [norm_smul, hs00, hs01, hs10, hs11, one_mul]
        linarith [hC_bound false false, hC_bound false true, hC_bound true false,
          hC_bound true true]
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [refine havg 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_;
       refine havg 1 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_;
       refine havg 1 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_;
       refine havg 1 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_] <;>
      (simp only [hC_expand, bitSign_false, bitSign_true, one_smul, neg_one_smul, mul_one,
        mul_neg, neg_neg]; rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num];
        simp only [add_smul, one_smul]; abel)

/-- **Theorem 3.2**:
For `n ≥ 2` and any strategy accepted with probability at least `ω_opt - δ` (`δ ≥ 0`), under the
direct-sum doubling extension `H'_D = ℂ² ⊗ H_D` with `|ψ_ext⟩ = |00⟩ ⊗ |ψ⟩`, `Z'_i = σ^z ⊗ Z_i`,
and `X'_i = σ^z ⊗ X_i`, there exist reflections `(X̄_i)_D` on `H'_D` satisfying:
1. exact anticommutation `{(Z'_i)_D, (X̄_i)_D} = 0`,
2. closeness `‖((X'_i - X̄_i)_D) |ψ_ext⟩‖ ≤ 60 n √δ`,
3. approximate commutation `‖[P_i, Q_j]_D |ψ_ext⟩‖ ≤ 464 n √δ` for `i ≠ j`, `P, Q ∈ {X̄, Z'}`,
4. approximate EPR stabilization `‖((P_i)_A ⊗ (P_i)_B) |ψ_ext⟩ - |ψ_ext⟩‖ ≤ 125 n √δ`. -/
theorem n_epr_soundness {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) {δ : ℝ} (hδ : 0 ≤ δ)
    (hacc : omegaOpt - δ ≤ acceptProb S) :
    let ψ_ext := doubleEmbedState S.state
    let Z'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.Z_A i
    let X'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.X_A i
    let Z'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.Z_B i
    let X'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.X_B i
    ∃ (Xbar_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ)
      (Xbar_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ),
      (∀ i, IsReflection (Xbar_A i) ∧ IsReflection (Xbar_B i) ∧
        anticommutator (Z'_A i) (Xbar_A i) = 0 ∧ anticommutator (Z'_B i) (Xbar_B i) = 0) ∧
      (∀ i,
        ‖applyOp ((X'_A i - Xbar_A i) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          60 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ (X'_B i - Xbar_B i)) ψ_ext‖ ≤
          60 * (n : ℝ) * Real.sqrt δ) ∧
      (∀ i j, i ≠ j →
        ‖applyOp (commutator (Z'_A i) (Z'_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp (commutator (Z'_A i) (Xbar_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp (commutator (Xbar_A i) (Z'_A j) ⊗ₖ (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp (commutator (Xbar_A i) (Xbar_A j) ⊗ₖ
          (1 : Matrix (Bool × ιB) (Bool × ιB) ℂ)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ commutator (Z'_B i) (Z'_B j)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ commutator (Z'_B i) (Xbar_B j)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ commutator (Xbar_B i) (Z'_B j)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ
          commutator (Xbar_B i) (Xbar_B j)) ψ_ext‖ ≤
          464 * (n : ℝ) * Real.sqrt δ) ∧
      (∀ i,
        ‖applyOp (Z'_A i ⊗ₖ Z'_B i) ψ_ext - ψ_ext‖ ≤ 5 * (n : ℝ) * Real.sqrt δ ∧
        ‖applyOp (Xbar_A i ⊗ₖ Xbar_B i) ψ_ext - ψ_ext‖ ≤ 125 * (n : ℝ) * Real.sqrt δ) := by
  dsimp only
  set ψ_ext := doubleEmbedState S.state
  set Z'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.Z_A i
  set X'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.X_A i
  set Z'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.Z_B i
  set X'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.X_B i
  set Xbar_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i =>
    polarBasisXBar (Z'_A i) (X'_A i)
      (pauliZ_isReflection.kronecker (S.isReflection_Z_A i))
      (pauliZ_isReflection.kronecker (S.isReflection_X_A i))
      (hasBalancedEigenspaces_pauliZ_kronecker (S.Z_A i))
  set Xbar_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i =>
    polarBasisXBar (Z'_B i) (X'_B i)
      (pauliZ_isReflection.kronecker (S.isReflection_Z_B i))
      (pauliZ_isReflection.kronecker (S.isReflection_X_B i))
      (hasBalancedEigenspaces_pauliZ_kronecker (S.Z_B i))
  obtain ⟨hcloseA, hcommA⟩ := n_epr_soundness_alice hn S hδ hacc
  have hacc_swap : omegaOpt - δ ≤ acceptProb S.swap := by
    have hswap2 : S.swap.swap = S := S.swap_swap
    have h1 : subProtocol1Prob S.swap = subProtocol1Prob S := by
      rw [subProtocol1Prob_eq, subProtocol1Prob_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hag (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
          agreeProb (reindexVec (Equiv.prodComm ιA ιB) S.state) B A =
            agreeProb S.state A B := by
        rw [agreeProb_eq, agreeProb_eq]
        congr 3
        rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.star_apply, reindexVec_apply, applyOp_apply, mulVec, dotProduct,
          Fintype.sum_prod_type, kroneckerMap_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
          Prod.swap]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [S.swap_state, S.swap_Z_A, S.swap_Z_B, S.swap_X_A, S.swap_X_B, hag, hag]
    rw [acceptProb_eq, subProtocol3Prob_eq, hswap2, h1]
    rw [acceptProb_eq, subProtocol3Prob_eq] at hacc
    linarith
  obtain ⟨hcloseB_sw, hcommB_sw⟩ := n_epr_soundness_alice hn S.swap hδ hacc_swap
  have hXbar_eq {Z₁ Z₂ X₁ X₂ : Matrix (Bool × ιB) (Bool × ιB) ℂ}
      (hZeq : Z₁ = Z₂) (hXeq : X₁ = X₂)
      (hZ₁ : IsReflection Z₁) (hX₁ : IsReflection X₁) (hb₁ : HasBalancedEigenspaces Z₁)
      (hZ₂ : IsReflection Z₂) (hX₂ : IsReflection X₂) (hb₂ : HasBalancedEigenspaces Z₂) :
      polarBasisXBar Z₁ X₁ hZ₁ hX₁ hb₁ = polarBasisXBar Z₂ X₂ hZ₂ hX₂ hb₂ := by
    subst hZeq; subst hXeq; rfl
  have hXbar_sw (i : Fin n) :
      polarBasisXBar (pauliZ ⊗ₖ S.swap.Z_A i) (pauliZ ⊗ₖ S.swap.X_A i)
        (pauliZ_isReflection.kronecker (S.swap.isReflection_Z_A i))
        (pauliZ_isReflection.kronecker (S.swap.isReflection_X_A i))
        (hasBalancedEigenspaces_pauliZ_kronecker (S.swap.Z_A i)) = Xbar_B i :=
    hXbar_eq (by rw [S.swap_Z_A]) (by rw [S.swap_X_A]) _ _ _ _ _ _
  dsimp only at hcloseB_sw hcommB_sw
  simp only [hXbar_sw, ProtocolStrategy.swap_Z_A, ProtocolStrategy.swap_X_A] at hcloseB_sw hcommB_sw
  have hnorm_swap (M : Matrix (Bool × ιB) (Bool × ιB) ℂ) :
      ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ M) ψ_ext‖ =
        ‖applyOp (M ⊗ₖ (1 : Matrix (Bool × ιA) (Bool × ιA) ℂ))
          (doubleEmbedState S.swap.state)‖ := by
    let e := Equiv.prodComm (Bool × ιA) (Bool × ιB)
    rw [← norm_reindexVec e]
    congr 1
    ext ⟨⟨b, y⟩, ⟨a, x⟩⟩
    simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct, kroneckerMap_apply, e,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, ProtocolStrategy.swap_state]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨b', y'⟩ _ => Finset.sum_congr rfl fun ⟨a', x'⟩ _ => ?_
    dsimp only [ψ_ext]
    simp only [doubleEmbedState_apply, reindexVec_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap]
    cases a' <;> cases b' <;>
      simp only [Bool.true_eq_false, ↓reduceIte, false_and, and_false, and_self, mul_zero]
    ring
  refine ⟨Xbar_A, Xbar_B, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨polarBasisXBar_isReflection _ _ _ _ _, polarBasisXBar_isReflection _ _ _ _ _,
      polarBasisXBar_anticommute _ _ _ _ _, polarBasisXBar_anticommute _ _ _ _ _⟩
  · intro i
    refine ⟨hcloseA i, ?_⟩
    rw [hnorm_swap]
    exact hcloseB_sw i
  · intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := hcommA i j hij
    obtain ⟨g1, g2, g3, g4⟩ := hcommB_sw i j hij
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> rw [hnorm_swap]
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  · intro i
    obtain ⟨hZ1, hX1⟩ := subProtocol1_elem_bound hn S hδ hacc i
    have hZ_ext : ‖applyOp (Z'_A i ⊗ₖ Z'_B i) ψ_ext - ψ_ext‖ ≤ 5 * (n : ℝ) * Real.sqrt δ := by
      have hrew : applyOp (Z'_A i ⊗ₖ Z'_B i) ψ_ext - ψ_ext =
          doubleEmbedState (applyOp (S.Z_A i ⊗ₖ S.Z_B i) S.state - S.state) := by
        ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
        dsimp only [Z'_A, Z'_B, ψ_ext]
        rw [PiLp.sub_apply, applyOp_pauliZ_kronecker_doubleEmbedState]
        simp only [doubleEmbedState_apply, PiLp.sub_apply]; split_ifs <;> simp
      rw [hrew, norm_doubleEmbedState]; exact hZ1
    have hX'_ext : ‖applyOp (X'_A i ⊗ₖ X'_B i) ψ_ext - ψ_ext‖ ≤ 5 * (n : ℝ) * Real.sqrt δ := by
      have hrew : applyOp (X'_A i ⊗ₖ X'_B i) ψ_ext - ψ_ext =
          doubleEmbedState (applyOp (S.X_A i ⊗ₖ S.X_B i) S.state - S.state) := by
        ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
        dsimp only [X'_A, X'_B, ψ_ext]
        rw [PiLp.sub_apply, applyOp_pauliZ_kronecker_doubleEmbedState]
        simp only [doubleEmbedState_apply, PiLp.sub_apply]; split_ifs <;> simp
      rw [hrew, norm_doubleEmbedState]; exact hX1
    refine ⟨hZ_ext, ?_⟩
    have hXB_close :
        ‖applyOp ((1 : Matrix (Bool × ιA) (Bool × ιA) ℂ) ⊗ₖ (X'_B i - Xbar_B i)) ψ_ext‖ ≤
          60 * (n : ℝ) * Real.sqrt δ := by
      rw [hnorm_swap]; exact hcloseB_sw i
    have hs1 : ‖applyOp (Xbar_A i ⊗ₖ Xbar_B i) ψ_ext - applyOp (X'_A i ⊗ₖ Xbar_B i) ψ_ext‖ ≤
        60 * (n : ℝ) * Real.sqrt δ := by
      rw [← applyOp_sub, ← sub_kronecker,
        show (Xbar_A i - X'_A i) ⊗ₖ Xbar_B i =
          ((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ Xbar_B i) * ((Xbar_A i - X'_A i) ⊗ₖ 1) by
          rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
        applyOp_mul,
        norm_applyOp_reflection ((IsReflection.one (ι := Bool × ιA)).kronecker
          (polarBasisXBar_isReflection _ _ _ _ _)),
        show (Xbar_A i - X'_A i) ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ) = -((X'_A i - Xbar_A i) ⊗ₖ 1) by
          rw [← neg_kronecker, neg_sub],
        applyOp_neg, norm_neg]
      exact hcloseA i
    have hs2 : ‖applyOp (X'_A i ⊗ₖ Xbar_B i) ψ_ext - applyOp (X'_A i ⊗ₖ X'_B i) ψ_ext‖ ≤
        60 * (n : ℝ) * Real.sqrt δ := by
      rw [← applyOp_sub, ← kronecker_sub,
        show X'_A i ⊗ₖ (Xbar_B i - X'_B i) =
          (X'_A i ⊗ₖ (1 : Matrix (Bool × ιB) _ ℂ)) * (1 ⊗ₖ (Xbar_B i - X'_B i)) by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
        applyOp_mul,
        norm_applyOp_reflection ((pauliZ_isReflection.kronecker (S.isReflection_X_A i)).kronecker
          (IsReflection.one (ι := Bool × ιB))),
        show (1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ (Xbar_B i - X'_B i) = -(1 ⊗ₖ (X'_B i - Xbar_B i)) by
          rw [← kronecker_neg, neg_sub],
        applyOp_neg, norm_neg]
      exact hXB_close
    calc ‖applyOp (Xbar_A i ⊗ₖ Xbar_B i) ψ_ext - ψ_ext‖
        ≤ ‖applyOp (Xbar_A i ⊗ₖ Xbar_B i) ψ_ext - applyOp (X'_A i ⊗ₖ Xbar_B i) ψ_ext‖ +
          (‖applyOp (X'_A i ⊗ₖ Xbar_B i) ψ_ext - applyOp (X'_A i ⊗ₖ X'_B i) ψ_ext‖ +
            ‖applyOp (X'_A i ⊗ₖ X'_B i) ψ_ext - ψ_ext‖) :=
          le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ 125 * (n : ℝ) * Real.sqrt δ := by linarith

/-- **Combined Robustness Guarantee** (Section 3.2.2, L609–611): combining **Theorem 3.2**
(`n_epr_soundness`) and **Corollary 2.2** (`epr_pairs_from_stabilizers`) certifies `n` EPR pairs
and Pauli observables up to `O(n^{5/2} √δ)` error. -/
theorem protocol_robustness {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) {δ : ℝ} (hδ : 0 ≤ δ)
    (hacc : omegaOpt - δ ≤ acceptProb S) :
    let ψ_ext := doubleEmbedState S.state
    let Z'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.Z_A i
    let X'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.X_A i
    let Z'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.Z_B i
    let X'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.X_B i
    ∃ (L_A : Finset ((Bool × ιA) × (Fin n → Bool × Bool)))
      (L_B : Finset ((Bool × ιB) × (Fin n → Bool × Bool)))
      (U_A : Matrix ((Fin n → Bool) × L_A) ((Bool × ιA) × (Fin n → Bool × Bool)) ℂ)
      (U_B : Matrix ((Fin n → Bool) × L_B) ((Bool × ιB) × (Fin n → Bool × Bool)) ℂ)
      (extra : EuclideanSpace ℂ (L_A × L_B)),
      U_Aᴴ * U_A = 1 ∧ U_A * U_Aᴴ = 1 ∧ U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1 ∧ ‖extra‖ = 1 ∧
      let target := reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
        (tensorVec (maxEntangled (Fin n → Bool)) extra)
      ‖applyOp (U_A ⊗ₖ U_B) (extendedEPRState n ψ_ext) - target‖ ≤
        10208 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ ∧
      (∀ j,
        ‖applyOp ((U_A * (X'_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliX ⊗ₖ 1) ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
          44140 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((U_A * (Z'_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliZ ⊗ₖ 1) ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ)) target‖ ≤
          23664 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
          (U_B * (X'_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliX ⊗ₖ 1)) target‖ ≤
          44140 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ ∧
        ‖applyOp ((1 : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ) ⊗ₖ
          (U_B * (Z'_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliZ ⊗ₖ 1)) target‖ ≤
          23664 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ) := by
  classical
  dsimp only
  set ψ_ext := doubleEmbedState S.state
  have hψ_ext : ‖ψ_ext‖ = 1 := by rw [norm_doubleEmbedState, S.norm_state]
  set Z'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.Z_A i
  set X'_A : Fin n → Matrix (Bool × ιA) (Bool × ιA) ℂ := fun i => pauliZ ⊗ₖ S.X_A i
  set Z'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.Z_B i
  set X'_B : Fin n → Matrix (Bool × ιB) (Bool × ιB) ℂ := fun i => pauliZ ⊗ₖ S.X_B i
  obtain ⟨Xbar_A, Xbar_B, hrefl, hclose, hcomm, hstab⟩ := n_epr_soundness hn S hδ hacc
  set ε : ℝ := 464 * (n : ℝ) * Real.sqrt δ
  have hε : 0 ≤ ε := by positivity
  have hnn : 0 ≤ (n : ℝ) * Real.sqrt δ := by positivity
  obtain ⟨L_A, L_B, U_A, U_B, extra, hUA1, hUA2, hUB1, hUB2, hextra, hdist, hops⟩ :=
    epr_pairs_from_stabilizers hψ_ext Xbar_A Z'_A Xbar_B Z'_B
      (fun j => (hrefl j).1) (fun j => pauliZ_isReflection.kronecker (S.isReflection_Z_A j))
      (fun j => (hrefl j).2.1) (fun j => pauliZ_isReflection.kronecker (S.isReflection_Z_B j))
      (fun j => by rw [anticommutator_eq, add_comm, ← anticommutator_eq]; exact (hrefl j).2.2.1)
      (fun j => by rw [anticommutator_eq, add_comm, ← anticommutator_eq]; exact (hrefl j).2.2.2)
      hε
      (fun i j hij => (hcomm i j hij).2.2.2.1) (fun i j hij => (hcomm i j hij).2.2.1)
      (fun i j hij => (hcomm i j hij).2.1) (fun i j hij => (hcomm i j hij).1)
      (fun i j hij => (hcomm i j hij).2.2.2.2.2.2.2) (fun i j hij => (hcomm i j hij).2.2.2.2.2.2.1)
      (fun i j hij => (hcomm i j hij).2.2.2.2.2.1) (fun i j hij => (hcomm i j hij).2.2.2.2.1)
      (fun j => le_trans (hstab j).2 (by dsimp only [ε]; linarith))
      (fun j => le_trans (hstab j).1 (by dsimp only [ε]; linarith))
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add_one' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have h52_ge : (n : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide) hn
    have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ (5 / 2 : ℝ) by norm_num)
    simpa using h1
  have hdist' :
      ‖applyOp (U_A ⊗ₖ U_B) (extendedEPRState n ψ_ext) -
        reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
          (tensorVec (maxEntangled (Fin n → Bool)) extra)‖ ≤
        10208 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
    have hmul : 22 * (n : ℝ) ^ (3 / 2 : ℝ) * ε = 10208 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
      calc 22 * (n : ℝ) ^ (3 / 2 : ℝ) * (464 * (n : ℝ) * Real.sqrt δ)
          = 10208 * ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ)) * Real.sqrt δ := by ring
        _ = 10208 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by rw [hpow]
    rwa [hmul] at hdist
  set target := reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
    (tensorVec (maxEntangled (Fin n → Bool)) extra)
  have hUAB1 : (U_A ⊗ₖ U_B)ᴴ * (U_A ⊗ₖ U_B) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA1, hUB1, one_kronecker_one]
  refine ⟨L_A, L_B, U_A, U_B, extra, hUA1, hUA2, hUB1, hUB2, hextra, hdist', fun j => ?_⟩
  obtain ⟨hXA_op, hZA_op, hXB_op, hZB_op⟩ := hops j
  have h51 : 51 * (n : ℝ) ^ (3 / 2 : ℝ) * ε = 23664 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
    calc 51 * (n : ℝ) ^ (3 / 2 : ℝ) * (464 * (n : ℝ) * Real.sqrt δ)
        = 23664 * ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ)) * Real.sqrt δ := by ring
      _ = 23664 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by rw [hpow]
  rw [h51] at hXA_op hZA_op hXB_op hZB_op
  -- Bridge X'_A to Xbar_A and X'_B to Xbar_B on target via triangle inequality
  let I_B : Matrix ((Fin n → Bool) × L_B) ((Fin n → Bool) × L_B) ℂ := 1
  let I_A : Matrix ((Fin n → Bool) × L_A) ((Fin n → Bool) × L_A) ℂ := 1
  let ψ_rot := applyOp (U_A ⊗ₖ U_B) (extendedEPRState n ψ_ext)
  have hXA_bridge :
      ‖applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target‖ ≤
        20476 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
    have hdiff_on_rot :
        ‖applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot‖ ≤
          60 * (n : ℝ) * Real.sqrt δ := by
      rw [show (U_A * ((X'_A j - Xbar_A j) ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) * U_Aᴴ) ⊗ₖ
          I_B = (U_A ⊗ₖ U_B) * (((X'_A j - Xbar_A j) ⊗ₖ 1) ⊗ₖ
            ((1 : Matrix (Bool × ιB) _ ℂ) ⊗ₖ 1)) * (U_A ⊗ₖ U_B)ᴴ by
          rw [one_kronecker_one, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
            Matrix.mul_one, hUB2],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        norm_applyOp_of_isometry hUAB1, extendedEPRState_eq, norm_applyOp_orig_extendedPsiState]
      exact (hclose j).1
    have hstep (M : Matrix (Bool × ιA) (Bool × ιA) ℂ) (hM : IsReflection M) :
        ‖applyOp ((U_A * (M ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
          applyOp ((U_A * (M ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot‖ ≤
          10208 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
      have hR := ((hM.kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).conj_unitary
        hUA1 hUA2).kronecker (IsReflection.one (ι := (Fin n → Bool) × L_B))
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR, norm_sub_rev]
      exact hdist'
    have hsplit :
        applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
          applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot =
        (applyOp ((U_A * (X'_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
          applyOp ((U_A * (X'_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot) -
        (applyOp ((U_A * (Xbar_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
          applyOp ((U_A * (Xbar_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot) := by
      simp only [sub_kronecker, Matrix.mul_sub, Matrix.sub_mul, applyOp_sub]; abel
    have h1 := hstep (X'_A j) (pauliZ_isReflection.kronecker (S.isReflection_X_A j))
    have h2 := hstep (Xbar_A j) (hrefl j).1
    have htri := norm_sub_le
      (applyOp ((U_A * (X'_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
        applyOp ((U_A * (X'_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot)
      (applyOp ((U_A * (Xbar_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target -
        applyOp ((U_A * (Xbar_A j ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot)
    rw [← hsplit] at htri
    have hsq_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    nlinarith [norm_le_insert'
      (applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target)
      (applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) ψ_rot)]
  have hXB_bridge :
      ‖applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) target‖ ≤
        20476 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
    have hdiff_on_rot :
        ‖applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) ψ_rot‖ ≤
          60 * (n : ℝ) * Real.sqrt δ := by
      rw [show I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) *
          U_Bᴴ) = (U_A ⊗ₖ U_B) * (((1 : Matrix (Bool × ιA) _ ℂ) ⊗ₖ 1) ⊗ₖ
            ((X'_B j - Xbar_B j) ⊗ₖ 1)) * (U_A ⊗ₖ U_B)ᴴ by
          rw [one_kronecker_one, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
            Matrix.mul_one, hUA2],
        applyOp_mul, applyOp_mul, ← applyOp_mul (U_A ⊗ₖ U_B)ᴴ (U_A ⊗ₖ U_B), hUAB1, applyOp_one,
        norm_applyOp_of_isometry hUAB1, extendedEPRState_eq, norm_applyOp_orig_extendedPsiState]
      exact (hclose j).2
    have hstep (M : Matrix (Bool × ιB) (Bool × ιB) ℂ) (hM : IsReflection M) :
        ‖applyOp (I_A ⊗ₖ (U_B * (M ⊗ₖ 1) * U_Bᴴ)) target -
          applyOp (I_A ⊗ₖ (U_B * (M ⊗ₖ 1) * U_Bᴴ)) ψ_rot‖ ≤
          10208 * (n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt δ := by
      have hR := (IsReflection.one (ι := (Fin n → Bool) × L_A)).kronecker
        ((hM.kronecker (IsReflection.one (ι := Fin n → Bool × Bool))).conj_unitary hUB1 hUB2)
      rw [← applyOp_map_sub, @norm_applyOp_reflection _ _ instDecidableEqProd _ hR, norm_sub_rev]
      exact hdist'
    have hsplit :
        applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) target -
          applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) ψ_rot =
        (applyOp (I_A ⊗ₖ (U_B * (X'_B j ⊗ₖ 1) * U_Bᴴ)) target -
          applyOp (I_A ⊗ₖ (U_B * (X'_B j ⊗ₖ 1) * U_Bᴴ)) ψ_rot) -
        (applyOp (I_A ⊗ₖ (U_B * (Xbar_B j ⊗ₖ 1) * U_Bᴴ)) target -
          applyOp (I_A ⊗ₖ (U_B * (Xbar_B j ⊗ₖ 1) * U_Bᴴ)) ψ_rot) := by
      simp only [sub_kronecker, Matrix.mul_sub, Matrix.sub_mul, kronecker_sub, applyOp_sub]; abel
    have h1 := hstep (X'_B j) (pauliZ_isReflection.kronecker (S.isReflection_X_B j))
    have h2 := hstep (Xbar_B j) (hrefl j).2.1
    have htri := norm_sub_le
      (applyOp (I_A ⊗ₖ (U_B * (X'_B j ⊗ₖ 1) * U_Bᴴ)) target -
        applyOp (I_A ⊗ₖ (U_B * (X'_B j ⊗ₖ 1) * U_Bᴴ)) ψ_rot)
      (applyOp (I_A ⊗ₖ (U_B * (Xbar_B j ⊗ₖ 1) * U_Bᴴ)) target -
        applyOp (I_A ⊗ₖ (U_B * (Xbar_B j ⊗ₖ 1) * U_Bᴴ)) ψ_rot)
    rw [← hsplit] at htri
    have hsq_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    nlinarith [norm_le_insert'
      (applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) target)
      (applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) ψ_rot)]
  refine ⟨?_, hZA_op, ?_, hZB_op⟩
  · have hrew :
        applyOp ((U_A * (X'_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliX ⊗ₖ 1) ⊗ₖ I_B) target =
        applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target +
          applyOp ((U_A * (Xbar_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliX ⊗ₖ 1) ⊗ₖ I_B) target := by
      simp only [sub_kronecker, Matrix.mul_sub, Matrix.sub_mul, applyOp_sub]; abel
    rw [hrew]
    linarith [norm_add_le
      (applyOp ((U_A * ((X'_A j - Xbar_A j) ⊗ₖ 1) * U_Aᴴ) ⊗ₖ I_B) target)
      (applyOp ((U_A * (Xbar_A j ⊗ₖ 1) * U_Aᴴ - qubitOp n j pauliX ⊗ₖ 1) ⊗ₖ I_B) target)]
  · have hrew :
        applyOp (I_A ⊗ₖ (U_B * (X'_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliX ⊗ₖ 1)) target =
        applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) target +
          applyOp (I_A ⊗ₖ (U_B * (Xbar_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliX ⊗ₖ 1)) target := by
      simp only [sub_kronecker, Matrix.mul_sub, Matrix.sub_mul, kronecker_sub, applyOp_sub]; abel
    rw [hrew]
    linarith [norm_add_le
      (applyOp (I_A ⊗ₖ (U_B * ((X'_B j - Xbar_B j) ⊗ₖ 1) * U_Bᴴ)) target)
      (applyOp (I_A ⊗ₖ (U_B * (Xbar_B j ⊗ₖ 1) * U_Bᴴ - qubitOp n j pauliX ⊗ₖ 1)) target)]

end Papers.arxiv_1610_00771
