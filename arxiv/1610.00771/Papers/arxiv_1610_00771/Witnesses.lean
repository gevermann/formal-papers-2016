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
public import Papers.arxiv_1610_00771.Protocol
public import Papers.arxiv_1610_00771.Attack
public import Papers.arxiv_1610_00771.AppendixPsiSeparation
public import Papers.arxiv_1610_00771.AppendixPsiSwaps
public import Papers.arxiv_1610_00771.AppendixPsiTest

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:1610.00771`)

Constructs non-degenerate intended-domain joint-hypothesis witnesses instantiating all headline
theorems of Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`) under standard Lean axioms:

* `witness_epr_stabilizers_and_pairs`: instantiates Theorem 2.1 (`epr_stabilizers_from_math`) and
  Corollary 2.2 (`epr_pairs_from_stabilizers`) on `n = 2` EPR pairs (`Fin 2 → Bool`, `ε = 0`).
* `witness_epr_lemma`: instantiates Lemma 3.1 (`epr_lemma`) on `|Φ⁺⟩` with optimal CHSH
  observables (`γ = 0`).
* `witness_protocol_soundness_and_robustness`: instantiates Theorem 3.2 (`n_epr_soundness`) and
  `protocol_robustness` on `honestStrategy 2` (`n = 2`, `δ = 0`).
* `witness_attack_low_dimension_strategy`: instantiates Lemma 3.3 (`attack_low_dimension_strategy`)
  at `n = 2`, `ε = 1 / 10`.
* `witness_psi_separation_and_pairs`: instantiates Repaired Theorem A.1 (`psi_from_math`) and
  Corollary A.3 (`psi_pairs_from_stabilizers`) on `n = 2` copies of `|ψ_{π/6}⟩` (`ε = 0`).
* `witness_psi_swap_lemma`: instantiates Repaired Lemma A.4 (`psi_swap_lemma`) on `|ψ_{π/6}⟩`.
* `witness_psi_test_and_xHat`: instantiates Repaired Theorem A.5 (`psi_test`) and Eq. (A.8)–(A.9)
  (`xHat_approx_swap_and_anticomm`) at `α = 1`, `θ = tiltedAngle 1`.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker

private theorem applyOp_qubitOp_kronecker_psiThetaTensorPower (θ : ℝ) (n : ℕ) (j : Fin n)
    (M N : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    (applyOp (qubitOp n j M ⊗ₖ qubitOp n j N) (psiThetaTensorPower θ n)).ofLp (x, y) =
      (applyOp (M ⊗ₖ N) (psiTheta θ)).ofLp (x j, y j) *
        ∏ k ∈ Finset.univ.erase j, (psiTheta θ).ofLp (x k, y k) := by
  rw [applyOp_apply, mulVec, dotProduct]
  let f : Bool × Bool → (Fin n → Bool) × (Fin n → Bool) :=
    fun ab => (Function.update x j ab.1, Function.update y j ab.2)
  have hfinj : Function.Injective f := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 := congrFun (congrArg Prod.fst h) j
    have h2 := congrFun (congrArg Prod.snd h) j
    simp only [f, Function.update_self] at h1 h2
    exact Prod.ext h1 h2
  have hsupp : ∀ p : (Fin n → Bool) × (Fin n → Bool), p ∉ Finset.univ.image f →
      (qubitOp n j M ⊗ₖ qubitOp n j N) (x, y) p * (psiThetaTensorPower θ n).ofLp p = 0 := by
    intro ⟨x', y'⟩ hp
    rw [kroneckerMap_apply, qubitOp_apply, qubitOp_apply]
    by_cases h1 : ∀ k, k ≠ j → x k = x' k
    · by_cases h2 : ∀ k, k ≠ j → y k = y' k
      · exfalso; apply hp
        refine Finset.mem_image.mpr ⟨(x' j, y' j), Finset.mem_univ _, ?_⟩
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · by_cases hk : k = j
          · subst hk; simp [f]
          · simp [f, Function.update_of_ne hk, h1 k hk]
        · by_cases hk : k = j
          · subst hk; simp [f]
          · simp [f, Function.update_of_ne hk, h2 k hk]
      · simp [h2]
    · simp [h1]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => hsupp p hp),
    Finset.sum_image (fun a _ b _ hab => hfinj hab), applyOp_apply, mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  have hx : ∀ k, k ≠ j → x k = (f (a, b)).1 k := fun k hk => by simp [f, Function.update_of_ne hk]
  have hy : ∀ k, k ≠ j → y k = (f (a, b)).2 k := fun k hk => by simp [f, Function.update_of_ne hk]
  have hprod : (psiThetaTensorPower θ n).ofLp (f (a, b)) =
      (psiTheta θ).ofLp (a, b) * ∏ k ∈ Finset.univ.erase j, (psiTheta θ).ofLp (x k, y k) := by
    rw [psiThetaTensorPower_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [f, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [kroneckerMap_apply, qubitOp_apply, qubitOp_apply, ite_eq_left hx, ite_eq_left hy, hprod,
    kroneckerMap_apply]
  simp only [f, Function.update_self, mul_assoc]

private theorem qubitOp_pauliX_pauliZ_anticomm (n : ℕ) (j : Fin n) :
    anticommutator (qubitOp n j pauliX) (qubitOp n j pauliZ) = 0 := by
  rw [anticommutator_eq, qubitOp_mul, qubitOp_mul]
  ext x y
  rw [Matrix.add_apply, qubitOp_apply, qubitOp_apply, Matrix.zero_apply]
  split_ifs
  · cases x j <;> cases y j <;> simp [Matrix.mul_apply]
  · simp

private theorem applyOp_qubitOp_Z_psiThetaTensorPower (θ : ℝ) (n : ℕ) (j : Fin n) :
    applyOp (qubitOp n j pauliZ ⊗ₖ qubitOp n j pauliZ) (psiThetaTensorPower θ n) =
      psiThetaTensorPower θ n := by
  ext ⟨x, y⟩
  rw [applyOp_qubitOp_kronecker_psiThetaTensorPower, applyOp_pauliZ_kronecker_psiTheta,
    psiThetaTensorPower_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

private theorem applyOp_qubitOp_X_eprTensorPower (n : ℕ) (j : Fin n) :
    applyOp (qubitOp n j pauliX ⊗ₖ qubitOp n j pauliX) (psiThetaTensorPower (Real.pi / 4) n) =
      psiThetaTensorPower (Real.pi / 4) n := by
  have hXX : applyOp (pauliX ⊗ₖ pauliX) bell = bell := by
    ext ⟨a, b⟩
    cases a <;> cases b <;>
      simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        bell_apply]
  ext ⟨x, y⟩
  rw [applyOp_qubitOp_kronecker_psiThetaTensorPower, psiTheta_pi_div_four, hXX,
    ← psiTheta_pi_div_four, psiThetaTensorPower_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

private theorem applyOp_qubitOp_psi_stab_AB (θ : ℝ) (n : ℕ) (j : Fin n) :
    applyOp ((Real.sin θ : ℂ) • (qubitOp n j pauliX ⊗ₖ (1 + qubitOp n j pauliZ)) -
      (Real.cos θ : ℂ) • ((1 - qubitOp n j pauliZ) ⊗ₖ qubitOp n j pauliX))
        (psiThetaTensorPower θ n) = 0 := by
  have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = qubitOp n j 1 := (qubitOp_one j).symm
  have hadd : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + qubitOp n j pauliZ =
      qubitOp n j (1 + pauliZ) := by
    ext x y; rw [h1, Matrix.add_apply, qubitOp_apply, qubitOp_apply, qubitOp_apply]
    split_ifs <;> simp
  have hsub : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - qubitOp n j pauliZ =
      qubitOp n j (1 - pauliZ) := by
    ext x y; rw [h1, Matrix.sub_apply, qubitOp_apply, qubitOp_apply, qubitOp_apply]
    split_ifs <;> simp
  rw [hadd, hsub, applyOp_sub, applyOp_smul, applyOp_smul]
  ext ⟨x, y⟩
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, smul_eq_mul,
    applyOp_qubitOp_kronecker_psiThetaTensorPower, applyOp_qubitOp_kronecker_psiThetaTensorPower,
    ← mul_assoc, ← mul_assoc, ← sub_mul]
  suffices h0 : (Real.sin θ : ℂ) * (applyOp (pauliX ⊗ₖ (1 + pauliZ)) (psiTheta θ)).ofLp (x j, y j) -
      (Real.cos θ : ℂ) * (applyOp ((1 - pauliZ) ⊗ₖ pauliX) (psiTheta θ)).ofLp (x j, y j) = 0 by
    rw [h0, zero_mul]
  cases x j <;> cases y j <;>
    simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      psiTheta_apply]
  ring

private theorem applyOp_qubitOp_psi_stab_BA (θ : ℝ) (n : ℕ) (j : Fin n) :
    applyOp ((Real.sin θ : ℂ) • ((1 + qubitOp n j pauliZ) ⊗ₖ qubitOp n j pauliX) -
      (Real.cos θ : ℂ) • (qubitOp n j pauliX ⊗ₖ (1 - qubitOp n j pauliZ)))
        (psiThetaTensorPower θ n) = 0 := by
  have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = qubitOp n j 1 := (qubitOp_one j).symm
  have hadd : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + qubitOp n j pauliZ =
      qubitOp n j (1 + pauliZ) := by
    ext x y; rw [h1, Matrix.add_apply, qubitOp_apply, qubitOp_apply, qubitOp_apply]
    split_ifs <;> simp
  have hsub : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - qubitOp n j pauliZ =
      qubitOp n j (1 - pauliZ) := by
    ext x y; rw [h1, Matrix.sub_apply, qubitOp_apply, qubitOp_apply, qubitOp_apply]
    split_ifs <;> simp
  rw [hadd, hsub, applyOp_sub, applyOp_smul, applyOp_smul]
  ext ⟨x, y⟩
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, smul_eq_mul,
    applyOp_qubitOp_kronecker_psiThetaTensorPower, applyOp_qubitOp_kronecker_psiThetaTensorPower,
    ← mul_assoc, ← mul_assoc, ← sub_mul]
  suffices h0 : (Real.sin θ : ℂ) * (applyOp ((1 + pauliZ) ⊗ₖ pauliX) (psiTheta θ)).ofLp (x j, y j) -
      (Real.cos θ : ℂ) * (applyOp (pauliX ⊗ₖ (1 - pauliZ)) (psiTheta θ)).ofLp (x j, y j) = 0 by
    rw [h0, zero_mul]
  cases x j <;> cases y j <;>
    simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      psiTheta_apply]
  ring

private theorem norm_comm_qubitOp_left_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))) :
    ‖applyOp (commutator (qubitOp n i M) (qubitOp n j N) ⊗ₖ
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ψ‖ ≤ 0 := by
  have hc : commutator (qubitOp n i M) (qubitOp n j N) = 0 :=
    commutator_eq_zero_iff.mpr (qubitOp_commute hij M N)
  rw [hc, zero_kronecker, applyOp_zero, norm_zero]

private theorem norm_comm_qubitOp_right_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))) :
    ‖applyOp ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
      commutator (qubitOp n i M) (qubitOp n j N)) ψ‖ ≤ 0 := by
  have hc : commutator (qubitOp n i M) (qubitOp n j N) = 0 :=
    commutator_eq_zero_iff.mpr (qubitOp_commute hij M N)
  rw [hc, kronecker_zero, applyOp_zero, norm_zero]

/-- Non-vacuity witness for **Theorem 2.1** (`epr_stabilizers_from_math`) and **Corollary 2.2**
(`epr_pairs_from_stabilizers`) on `n = 2` ideal EPR pairs (`Fin 2 → Bool`, `ε = 0`). -/
theorem witness_epr_stabilizers_and_pairs :
    let ψ := psiThetaTensorPower (Real.pi / 4) 2
    ∃ (L_A : Finset ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)))
      (L_B : Finset ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)))
      (U_A : Matrix ((Fin 2 → Bool) × L_A) ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)) ℂ)
      (U_B : Matrix ((Fin 2 → Bool) × L_B) ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)) ℂ)
      (extra : EuclideanSpace ℂ (L_A × L_B)),
      U_Aᴴ * U_A = 1 ∧ U_Bᴴ * U_B = 1 ∧ ‖extra‖ = 1 ∧
      ‖applyOp (U_A ⊗ₖ U_B) (extendedEPRState 2 ψ) -
        reindexVec (Equiv.prodProdProdComm (Fin 2 → Bool) L_A (Fin 2 → Bool) L_B).symm
          (tensorVec (maxEntangled (Fin 2 → Bool)) extra)‖ = 0 := by
  dsimp only
  set ψ := psiThetaTensorPower (Real.pi / 4) 2
  set X : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun j => qubitOp 2 j pauliX
  set Z : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun j => qubitOp 2 j pauliZ
  obtain ⟨L_A, L_B, U_A, U_B, extra, hUA1, _, hUB1, _, hextra, hstate, _⟩ :=
    epr_pairs_from_stabilizers (norm_psiThetaTensorPower (Real.pi / 4) 2) X Z X Z
      (fun j => qubitOp_isReflection j pauliX_isReflection)
      (fun j => qubitOp_isReflection j pauliZ_isReflection)
      (fun j => qubitOp_isReflection j pauliX_isReflection)
      (fun j => qubitOp_isReflection j pauliZ_isReflection)
      (fun j => qubitOp_pauliX_pauliZ_anticomm 2 j)
      (fun j => qubitOp_pauliX_pauliZ_anticomm 2 j)
      (le_refl (0 : ℝ))
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliX pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliX pauliZ ψ)
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliZ pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliZ pauliZ ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliX pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliX pauliZ ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliZ pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliZ pauliZ ψ)
      (fun j => by rw [applyOp_qubitOp_X_eprTensorPower, sub_self, norm_zero])
      (fun j => by rw [applyOp_qubitOp_Z_psiThetaTensorPower, sub_self, norm_zero])
  rw [mul_zero] at hstate
  exact ⟨L_A, L_B, U_A, U_B, extra, hUA1, hUB1, hextra, le_antisymm hstate (norm_nonneg _)⟩

/-- Non-vacuity witness for **Lemma 3.1** (`epr_lemma`) on `|Φ⁺⟩` with optimal CHSH observables
`R₁₀ = σ^z`, `R₁₁ = σ^x`, `R₂₀ = H`, `R₂₁ = -σ^x H σ^x` (`γ = 0`). -/
theorem witness_epr_lemma :
    ∃ (hbal₁ : HasBalancedEigenspaces pauliZ) (hbal₂ : HasBalancedEigenspaces Gate.hadamardMatrix),
      let L₁ := polarBasisAncilla pauliZ pauliX pauliZ_isReflection pauliX_isReflection hbal₁
      let L₂ := polarBasisAncilla Gate.hadamardMatrix chshOptBob1
        hadamardMatrix_isReflection chshOptBob1_isReflection hbal₂
      let U₁ := polarBasisUnitary pauliZ pauliX pauliZ_isReflection pauliX_isReflection hbal₁
      let U₂ := polarBasisUnitary Gate.hadamardMatrix chshOptBob1
        hadamardMatrix_isReflection chshOptBob1_isReflection hbal₂
      ∃ ψ_hat : EuclideanSpace ℂ (L₁ × L₂), ‖ψ_hat‖ = 1 ∧
        applyOp (U₁ ⊗ₖ U₂) bell =
          reindexVec (Equiv.prodProdProdComm Bool L₁ Bool L₂).symm
            (tensorVec (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ chshHGMatrix) bell) ψ_hat) := by
  have hbal₁ : HasBalancedEigenspaces pauliZ :=
    (hasBalancedEigenspaces_iff_trace_eq_zero pauliZ).mpr (by simp [Matrix.trace])
  have hbal₂ : HasBalancedEigenspaces Gate.hadamardMatrix :=
    (hasBalancedEigenspaces_iff_trace_eq_zero Gate.hadamardMatrix).mpr (by
      simp [Matrix.trace, Gate.hadamardMatrix])
  have hres := epr_lemma norm_bell pauliZ_isReflection pauliX_isReflection
    hadamardMatrix_isReflection chshOptBob1_isReflection hbal₁ hbal₂ (le_refl (0 : ℝ))
    (by rw [chshWinProb_optimal, sub_zero])
  obtain ⟨_, _, _, _, _, _, _, _, ψ_hat, hnorm, hdist⟩ := hres
  rw [Real.sqrt_zero, mul_zero] at hdist
  exact ⟨hbal₁, hbal₂, ψ_hat, hnorm, sub_eq_zero.mp (norm_le_zero_iff.mp hdist)⟩

/-- Non-vacuity witness for **Theorem 3.2** (`n_epr_soundness`) and `protocol_robustness` on the
concrete `2`-EPR honest strategy `honestStrategy 2` (`δ = 0`). -/
theorem witness_protocol_soundness_and_robustness :
    let S := honestStrategy 2
    acceptProb S = omegaOpt ∧
    ∃ (L_A : Finset ((Bool × (Fin 2 → Bool)) × (Fin 2 → Bool × Bool)))
      (L_B : Finset ((Bool × (Fin 2 → Bool)) × (Fin 2 → Bool × Bool)))
      (U_A : Matrix ((Fin 2 → Bool) × L_A) ((Bool × (Fin 2 → Bool)) × (Fin 2 → Bool × Bool)) ℂ)
      (U_B : Matrix ((Fin 2 → Bool) × L_B) ((Bool × (Fin 2 → Bool)) × (Fin 2 → Bool × Bool)) ℂ)
      (extra : EuclideanSpace ℂ (L_A × L_B)),
      U_Aᴴ * U_A = 1 ∧ U_Bᴴ * U_B = 1 ∧ ‖extra‖ = 1 ∧
      ‖applyOp (U_A ⊗ₖ U_B) (extendedEPRState 2 (doubleEmbedState S.state)) -
        reindexVec (Equiv.prodProdProdComm (Fin 2 → Bool) L_A (Fin 2 → Bool) L_B).symm
          (tensorVec (maxEntangled (Fin 2 → Bool)) extra)‖ = 0 := by
  have hacc : acceptProb (honestStrategy 2) = omegaOpt := acceptProb_honestStrategy le_rfl
  obtain ⟨L_A, L_B, U_A, U_B, extra, hUA1, _, hUB1, _, hextra, hstate, _⟩ :=
    protocol_robustness (n := 2) le_rfl (honestStrategy 2) (le_refl (0 : ℝ))
      (by rw [hacc, sub_zero])
  rw [Real.sqrt_zero, mul_zero] at hstate
  exact ⟨hacc, L_A, L_B, U_A, U_B, extra, hUA1, hUB1, hextra, le_antisymm hstate (norm_nonneg _)⟩

/-- Non-vacuity witness for **Lemma 3.3** (`attack_low_dimension_strategy`) at `n = 2, ε = 1/10`. -/
theorem witness_attack_low_dimension_strategy :
    ∃ (k : ℕ) (S : ProtocolStrategy 2 (Fin k → Bool) (Fin k → Bool)),
      (k : ℝ) ≤ 5000 * (Real.log (2 : ℝ) / (1 / 10 : ℝ) ^ 2) ∧
      omegaOpt - (1 / 10 : ℝ) ≤ acceptProb S :=
  attack_low_dimension_strategy (n := 2) le_rfl (by norm_num)

/-- Non-vacuity witness for **Repaired Theorem A.1** (`psi_from_math`) and **Corollary A.3**
(`psi_pairs_from_stabilizers`) on `n = 2` copies of the non-maximally-entangled state `|ψ_{π/6}⟩`
(`ε = 0`). -/
theorem witness_psi_separation_and_pairs :
    let θ : ℝ := Real.pi / 6
    let ψ := psiThetaTensorPower θ 2
    ∃ (L_A : Finset ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)))
      (L_B : Finset ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)))
      (U_A : Matrix ((Fin 2 → Bool) × L_A) ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)) ℂ)
      (U_B : Matrix ((Fin 2 → Bool) × L_B) ((Fin 2 → Bool) × (Fin 2 → Bool × Bool)) ℂ)
      (extra : EuclideanSpace ℂ (L_A × L_B)),
      U_Aᴴ * U_A = 1 ∧ U_Bᴴ * U_B = 1 ∧ ‖extra‖ = 1 ∧
      ‖applyOp (U_A ⊗ₖ U_B) (extendedPsiState 2 θ ψ) -
        reindexVec (Equiv.prodProdProdComm (Fin 2 → Bool) L_A (Fin 2 → Bool) L_B).symm
          (tensorVec (psiThetaTensorPower θ 2) extra)‖ = 0 := by
  dsimp only
  set θ : ℝ := Real.pi / 6
  set ψ := psiThetaTensorPower θ 2
  set X : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun j => qubitOp 2 j pauliX
  set Z : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun j => qubitOp 2 j pauliZ
  obtain ⟨L_A, L_B, U_A, U_B, extra, hUA1, _, hUB1, _, hextra, hstate, _⟩ :=
    psi_pairs_from_stabilizers θ (norm_psiThetaTensorPower θ 2) X Z X Z
      (fun j => qubitOp_isReflection j pauliX_isReflection)
      (fun j => qubitOp_isReflection j pauliZ_isReflection)
      (fun j => qubitOp_isReflection j pauliX_isReflection)
      (fun j => qubitOp_isReflection j pauliZ_isReflection)
      (fun j => qubitOp_pauliX_pauliZ_anticomm 2 j)
      (fun j => qubitOp_pauliX_pauliZ_anticomm 2 j)
      (le_refl (0 : ℝ))
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliX pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliX pauliZ ψ)
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliZ pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_left_zero hij pauliZ pauliZ ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliX pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliX pauliZ ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliZ pauliX ψ)
      (fun _ _ hij => norm_comm_qubitOp_right_zero hij pauliZ pauliZ ψ)
      (fun j => by rw [applyOp_qubitOp_Z_psiThetaTensorPower, sub_self, norm_zero])
      (fun j => by rw [applyOp_qubitOp_psi_stab_AB, norm_zero])
      (fun j => by rw [applyOp_qubitOp_psi_stab_BA, norm_zero])
  rw [mul_zero] at hstate
  exact ⟨L_A, L_B, U_A, U_B, extra, hUA1, hUB1, hextra, le_antisymm hstate (norm_nonneg _)⟩

/-- Non-vacuity witness for **Repaired Lemma A.4** (`psi_swap_lemma`) on `|ψ_{π/6}⟩` (`ε = 0`). -/
theorem witness_psi_swap_lemma :
    let θ : ℝ := Real.pi / 6
    let U := psiSwapU pauliX pauliZ
    let ψ_00 : EuclideanSpace ℂ ((Bool × Bool) × (Bool × Bool)) :=
      WithLp.toLp 2 fun p =>
        if p.1.2 = false ∧ p.2.2 = false then (psiTheta θ).ofLp (p.1.1, p.2.1) else 0
    ∃ junk : EuclideanSpace ℂ (Bool × Bool),
      ‖junk‖ = 1 ∧
      applyOp (U ⊗ₖ U) ψ_00 =
        reindexVec (Equiv.prodProdProdComm Bool Bool Bool Bool)
          (tensorVec junk (psiTheta θ)) := by
  dsimp only
  set θ : ℝ := Real.pi / 6
  have hanti : anticommutator pauliX pauliZ = 0 := by
    ext a b; cases a <;> cases b <;> simp [anticommutator_eq, Matrix.mul_apply]
  have hstabZ : ‖applyOp (pauliZ ⊗ₖ pauliZ) (psiTheta θ) - psiTheta θ‖ ≤ 0 := by
    rw [applyOp_pauliZ_kronecker_psiTheta, sub_self, norm_zero]
  have hstabX : ‖applyOp ((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
      (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) (psiTheta θ)‖ ≤ 0 := by
    have h0 : applyOp ((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + pauliZ)) -
        (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ pauliX)) (psiTheta θ) = 0 := by
      ext ⟨a, b⟩
      cases a <;> cases b <;>
        simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
          psiTheta_apply]
      ring
    rw [h0, norm_zero]
  obtain ⟨⟨junk, hjunk_norm, hjunk⟩, _, _⟩ := psi_swap_lemma θ (norm_psiTheta θ) pauliX pauliZ
    pauliX pauliZ pauliX_isReflection pauliZ_isReflection pauliX_isReflection pauliZ_isReflection
    hanti hanti (le_refl (0 : ℝ)) hstabZ hstabX
  exact ⟨junk, hjunk_norm, sub_eq_zero.mp (norm_le_zero_iff.mp hjunk)⟩

/-- Non-vacuity witness for **Repaired Theorem A.5** (`psi_test`) and **Eq. (A.8)–(A.9)**
(`xHat_approx_swap_and_anticomm`) at `α = 1`, `θ = tiltedAngle 1` (`ε = 0`). -/
theorem witness_psi_test_and_xHat :
    let θ := tiltedAngle 1
    let ψ := psiTheta θ
    ∃ (Z_B X_B : Matrix Bool Bool ℂ),
      IsReflection Z_B ∧ IsReflection X_B ∧
      applyOp (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ) - (1 : Matrix Bool Bool ℂ) ⊗ₖ Z_B) ψ = 0 ∧
      applyOp ((Real.sin θ : ℂ) • (pauliX ⊗ₖ (1 + Z_B)) -
        (Real.cos θ : ℂ) • ((1 - pauliZ) ⊗ₖ X_B)) ψ = 0 ∧
      applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) -
        (1 : Matrix Bool Bool ℂ) ⊗ₖ xHat θ X_B Z_B) ψ = 0 ∧
      applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ anticommutator X_B Z_B) ψ = 0 := by
  dsimp only
  have hα0 : (0 : ℝ) < 1 := zero_lt_one
  have hα2 : (1 : ℝ) < 2 := one_lt_two
  obtain ⟨B₀, B₁, hB₀, hB₁, hach⟩ := tiltedCHSH_achievable hα0 hα2
  obtain ⟨Z_B, X_B, hZB, hXB, hZ0, hX0⟩ := psi_test hα0 hα2 (norm_psiTheta (tiltedAngle 1))
    pauliZ pauliX B₀ B₁ pauliZ_isReflection pauliX_isReflection hB₀ hB₁ (le_refl (0 : ℝ))
    (by rw [hach, sub_zero])
  rw [Real.sqrt_zero, mul_zero] at hZ0 hX0
  obtain ⟨_, _, _, _, _, hsin_pos, hcos_pos⟩ := tiltedAngle_props hα0 hα2
  obtain ⟨hx1, _, _, hantiB⟩ := xHat_approx_swap_and_anticomm hsin_pos hcos_pos
    pauliX_isReflection pauliZ_isReflection hXB hZB (le_refl (0 : ℝ)) hZ0 hX0
  rw [mul_zero] at hx1 hantiB
  exact ⟨Z_B, X_B, hZB, hXB, norm_le_zero_iff.mp hZ0, norm_le_zero_iff.mp hX0,
    norm_le_zero_iff.mp hx1, norm_le_zero_iff.mp hantiB⟩

end Papers.arxiv_1610_00771
