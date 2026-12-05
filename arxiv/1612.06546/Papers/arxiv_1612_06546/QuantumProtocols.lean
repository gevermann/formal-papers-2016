module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Measurement

import CslibFrontier.Computability.Communication.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Quantum Protocols for Fourier Sampling, DFS, and DDFS

This module formalizes the exact quantum upper bounds in Section 1 of Ashley Montanaro,
*Quantum states cannot be transmitted efficiently classically* (`arXiv:1612.06546`):

- The `n`-qubit pure phase state `|ψ_f⟩ = N^{-1/2} ∑_x f(x) |x⟩` (`phaseState`) and diagonal
  phase unitary `U_g` (`phaseUnitary`) together with the `n`-qubit Hadamard unitary `H^{⊗ n}`
  (`hadamardUnitary`).
- Exact 1-way `n`-qubit quantum realization of Distributed Fourier Sampling (`dfs_quantum_exact`),
  showing that Distributed Fourier Sampling is an exact special case of Distributed Quantum
  Sampling (`dfs_is_special_case_of_dqs`).
- Exact 0-communication `n`-Bell-pair quantum realization of Doubly Distributed Fourier Sampling
  (`ddfs_quantum_pair_prob`, `ddfs_quantum_xor_dist`), matching `commcomp-v7.tex:191-201`.
-/

public section

open scoped BigOperators Kronecker
open Matrix Cslib Cslib.BitString Cslib.Communication Cslib.Quantum

namespace Papers.arxiv_1612_06546

/-! ### Phase states, phase unitaries, and `n`-qubit Hadamard unitaries -/

/-- The `n`-qubit pure state `|ψ_f⟩ = 2^{-n/2} ∑_{x ∈ {0,1}^n} f(x) |x⟩` associated with
`f : BitString n → Bool` (read as `±1` via `signVal`). -/
noncomputable def phaseState {n : ℕ} (f : BooleanFunction n) :
    EuclideanSpace ℂ (BitString n) :=
  WithLp.toLp 2 fun x => ((Real.sqrt (2 ^ n : ℝ))⁻¹ * signVal (f x) : ℝ)

/-- `phaseState f` is a unit vector in `ℂ^{2^n}`. -/
theorem norm_phaseState {n : ℕ} (f : BooleanFunction n) : ‖phaseState f‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm (x : BitString n) :
      ‖(phaseState f).ofLp x‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ := by
    simp only [phaseState, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_signVal, mul_one, inv_pow, sq_abs,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- `phaseState f` bundled as an element of the unit sphere. -/
noncomputable def phaseStateSphere {n : ℕ} (f : BooleanFunction n) :
    Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1 :=
  ⟨phaseState f, by simp [norm_phaseState]⟩

/-- The diagonal phase unitary `U_g |x⟩ = g(x) |x⟩` on `ℂ^{2^n}`. -/
noncomputable def phaseUnitary {n : ℕ} (g : BooleanFunction n) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => (signVal (g x) : ℂ)

/-- `phaseUnitary g` is unitary. -/
theorem phaseUnitary_mem_unitaryGroup {n : ℕ} (g : BooleanFunction n) :
    phaseUnitary g ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, signVal_mul_self,
      Complex.ofReal_one]
  · rfl

/-- The `n`-qubit Hadamard matrix `H^{⊗ n}` with `(s, x)` entry `2^{-n/2} (-1)^{s · x}`. -/
noncomputable def hadamardUnitary (n : ℕ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun s x => ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x : ℝ)

/-- `hadamardUnitary n` is unitary. -/
theorem hadamardUnitary_mem_unitaryGroup (n : ℕ) :
    hadamardUnitary n ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [hadamardUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  have hreal_r :
      ∑ s : BitString n,
        ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x) *
        ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) y) =
      (2 ^ n : ℝ)⁻¹ * ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y := by
    rw [← Equiv.sum_comp (bitStringEquivFinset n) (fun S => chi ℝ S x * chi ℝ S y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsq : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ = (2 ^ n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc
      (Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x *
          ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) y)
          = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹) *
              (chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n s) y) := by
            ring
      _ = (2 ^ n : ℝ)⁻¹ *
            (chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n s) y) := by
            rw [hsq]
  have hreal :
      ∑ s : BitString n,
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) y : ℝ) : ℂ) =
      (((2 ^ n : ℝ)⁻¹ * ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y : ℝ) : ℂ) := by
    rw [← hreal_r, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Complex.ofReal_mul]
  rw [hreal, sum_chi_mul_chi, Fintype.card_fin]
  split_ifs with hxy
  · have h1 : ((2 ^ n : ℝ)⁻¹ : ℝ) * (2 ^ n : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
    exact_mod_cast h1
  · simp

/-- The measurement POVM `M_g` performed by Bob in the quantum protocol for Distributed Fourier
Sampling: apply `U_g`, then `H^{⊗ n}`, then measure in the computational basis. -/
noncomputable def dfsPOVM {n : ℕ} (g : BooleanFunction n) :
    POVM (BitString n) (BitString n) :=
  POVM.basis.comap (hadamardUnitary n * phaseUnitary g)
    (Submonoid.mul_mem _ (hadamardUnitary_mem_unitaryGroup n) (phaseUnitary_mem_unitaryGroup g))

/-- **Exact 1-way `n`-qubit quantum protocol for Distributed Fourier Sampling**
(`commcomp-v7.tex:153`): measuring `|ψ_f⟩` with Bob's POVM `M_g` produces `p_{fg}` exactly. -/
theorem dfs_quantum_exact {n : ℕ} (f g : BooleanFunction n) :
    (dfsPOVM g).measure (phaseState f) (norm_phaseState f) = dfsDist n f g := by
  ext s
  rw [POVM.measure_apply, dfsPOVM, POVM.prob_comap, POVM.prob_basis,
    dfsDist_eq_fourierSamplingDist, fourierSamplingDist_apply]
  congr 1
  have hamp :
      ((hadamardUnitary n * phaseUnitary g) *ᵥ (phaseState f).ofLp) s =
        (fourierCoeff (fun x => signVal (xor (f x) (g x))) (bitStringEquivFinset n s) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, fourierCoeff_eq_sum, Fintype.card_fin]
    have hmul (x : BitString n) :
        (phaseUnitary g *ᵥ (phaseState f).ofLp) x =
          ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (signVal (f x) * signVal (g x)) : ℝ) := by
      simp only [phaseUnitary, Matrix.mulVec_diagonal, phaseState, WithLp.ofLp_toLp]
      push_cast
      ring
    simp_rw [hmul, hadamardUnitary, Matrix.of_apply]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) =
        ((2 ^ n : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
    rw [signVal_xor]
    push_cast
    calc
      ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * (chi ℝ (bitStringEquivFinset n s) x : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((signVal (f x) : ℂ) * (signVal (g x) : ℂ)))
          = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) *
              ((signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
                (chi ℝ (bitStringEquivFinset n s) x : ℂ)) := by ring
      _ = ((2 ^ n : ℝ)⁻¹ : ℂ) *
            ((signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
              (chi ℝ (bitStringEquivFinset n s) x : ℂ)) := by rw [hsq]
      _ = (signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
            (chi ℝ (bitStringEquivFinset n s) x : ℂ) / (2 : ℂ) ^ n := by
            rw [div_eq_inv_mul]
            push_cast
            rfl
  rw [WithLp.ofLp_toLp, hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Distributed Fourier Sampling is a special case of Distributed Quantum Sampling**:
any classical communication protocol for DQS yields a protocol for DFS of at most the same
communication cost and inaccuracy. -/
theorem dfs_of_dqs {n : ℕ} {ε : ℝ}
    {μ : PublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1)
      (POVM (BitString n) (BitString n))
      (POVM (BitString n) (BitString n) → BitString n)}
    (hμ : SolvesDQS n ε μ) :
    ∃ ν : PublicCoin (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n),
      ν.depth ≤ μ.depth ∧ SolvesDFS n ε ν := by
  let mapP :
      Protocol (Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1)
        (POVM (BitString n) (BitString n))
        (POVM (BitString n) (BitString n) → BitString n) →
      Protocol (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n) :=
    fun p => (p.comap phaseStateSphere dfsPOVM).map fun out g => out (dfsPOVM g)
  refine ⟨μ.map mapP, ?_, ?_⟩
  · rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simpa [mapP] using PublicCoin.depth_le_depth hp
  · intro f g
    have hdist :
        bobOutputDist (μ.map mapP) f g = bobOutputDist μ (phaseStateSphere f) (dfsPOVM g) := by
      rw [bobOutputDist_eq_map, bobOutputDist_eq_map, PMF.map_comp]
      congr 1
      funext p
      simp [mapP]
    rw [hdist, ← dfs_quantum_exact f g]
    exact hμ (phaseStateSphere f) (dfsPOVM g)

/-! ### Exact 0-communication `n`-Bell-pair quantum protocol for DDFS -/

/-- The bipartite POVM `M_f ⊗ M_g` applied locally by Alice and Bob to `n` shared Bell pairs in
the quantum protocol for Doubly Distributed Fourier Sampling (`commcomp-v7.tex:191-201`). -/
noncomputable def ddfsPOVM {n : ℕ} (f g : BooleanFunction n) :
    POVM (BitString n × BitString n) (BitString n × BitString n) :=
  (dfsPOVM f).kronecker (dfsPOVM g)

/-- **Exact pair probabilities of the `n`-Bell-pair DDFS protocol** (`commcomp-v7.tex:199`):
measuring `|Φ_n⟩ = N^{-1/2} ∑_x |x⟩|x⟩` locally with `M_f ⊗ M_g` yields `(s, t)` with probability
`p_{fg}(s ⊕ t) / 2^n`. -/
theorem ddfs_quantum_pair_prob {n : ℕ} (f g : BooleanFunction n) (s t : BitString n) :
    (ddfsPOVM f g).prob (maxEntangled (BitString n)) (s, t) =
      (dfsDist n f g (fun i => xor (s i) (t i))).toReal / (2 ^ n : ℝ) := by
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by simp
  set A : Matrix (BitString n) (BitString n) ℂ := hadamardUnitary n * phaseUnitary f
  set B : Matrix (BitString n) (BitString n) ℂ := hadamardUnitary n * phaseUnitary g
  have hprob :
      ((ddfsPOVM f g).prob (maxEntangled (BitString n)) (s, t) : ℂ) =
        (∑ x : BitString n, A s x * B t x) *
          star (∑ x : BitString n, A s x * B t x) / (Fintype.card (BitString n) : ℂ) := by
    have heff :
        (ddfsPOVM f g).effect (s, t) =
          (Aᴴ * Matrix.single s s 1 * A) ⊗ₖ (Bᴴ * Matrix.single t t 1 * B) := by
      simp [ddfsPOVM, dfsPOVM, POVM.kronecker, POVM.comap, A, B]
    rw [POVM.ofReal_prob, heff, star_maxEntangled_dotProduct_kronecker_mulVec]
    congr 1
    have hEntry (U : Matrix (BitString n) (BitString n) ℂ) (u i j : BitString n) :
        (Uᴴ * Matrix.single u u (1 : ℂ) * U) i j = star (U u i) * U u j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · simp [Matrix.conjTranspose_apply]
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      · intro x _ hx
        have h0 : (Uᴴ * Matrix.single u u (1 : ℂ)) i x = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hx]
        rw [h0, zero_mul]
      · simp
    simp_rw [hEntry]
    rw [star_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  have hsum :
      ∑ x : BitString n, A s x * B t x =
        (fourierCoeff (fun x => signVal (xor (f x) (g x)))
          (bitStringEquivFinset n (fun i => xor (s i) (t i))) : ℂ) := by
    have hA (x : BitString n) :
        A s x = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x *
          signVal (f x) : ℝ) := by
      simp only [A, hadamardUnitary, phaseUnitary, Matrix.mul_diagonal, Matrix.of_apply]
      push_cast
      ring
    have hB (x : BitString n) :
        B t x = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n t) x *
          signVal (g x) : ℝ) := by
      simp only [B, hadamardUnitary, phaseUnitary, Matrix.mul_diagonal, Matrix.of_apply]
      push_cast
      ring
    have hsymm :
        symmDiff (bitStringEquivFinset n s) (bitStringEquivFinset n t) =
          bitStringEquivFinset n (fun i => xor (s i) (t i)) := by
      ext i
      simp only [Finset.mem_symmDiff, mem_bitStringEquivFinset]
      cases s i <;> cases t i <;> decide
    simp_rw [hA, hB]
    rw [fourierCoeff_eq_sum, Fintype.card_fin]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) =
        ((2 ^ n : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
    have hchi : chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n t) x =
        chi ℝ (bitStringEquivFinset n (fun i => xor (s i) (t i))) x := by
      rw [chi_mul_chi, hsymm]
    rw [signVal_xor]
    push_cast
    calc
      ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * (chi ℝ (bitStringEquivFinset n s) x : ℂ) *
          (signVal (f x) : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * (chi ℝ (bitStringEquivFinset n t) x : ℂ) *
            (signVal (g x) : ℂ))
          = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) *
              (((chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n t) x : ℝ) : ℂ) *
                ((signVal (f x) : ℂ) * (signVal (g x) : ℂ))) := by
              push_cast; ring
      _ = ((2 ^ n : ℝ)⁻¹ : ℂ) *
            ((chi ℝ (bitStringEquivFinset n (fun i => xor (s i) (t i))) x : ℂ) *
              ((signVal (f x) : ℂ) * (signVal (g x) : ℂ))) := by rw [hsq, hchi]
      _ = (signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
            (chi ℝ (bitStringEquivFinset n (fun i => xor (s i) (t i))) x : ℂ) / (2 : ℂ) ^ n := by
            rw [div_eq_inv_mul]
            push_cast
            ring
  rw [hsum] at hprob
  apply Complex.ofReal_injective
  rw [hprob, dfsDist_eq_fourierSamplingDist, toReal_fourierSamplingDist_apply]
  simp only [Complex.star_def, Complex.conj_ofReal, sq]
  rw [← hcard]
  push_cast
  rfl

/-- **Exact 0-communication `n`-Bell-pair quantum protocol for DDFS** (`commcomp-v7.tex:201`):
the XOR `s ⊕ t` of Alice's and Bob's local measurement outcomes has exact distribution `p_{fg}`. -/
theorem ddfs_quantum_xor_dist {n : ℕ} (f g : BooleanFunction n) :
    IsDDFSTarget n f g ((ddfsPOVM f g).measure (maxEntangled (BitString n)) norm_maxEntangled) := by
  rw [isDDFSTarget_iff]
  refine PMF.ext fun u : BitString n => ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hsum_eq :
      ∑ s : BitString n, ∑ t : BitString n,
        (if u = fun i => xor (s i) (t i) then
          (ddfsPOVM f g).measure (maxEntangled (BitString n)) norm_maxEntangled (s, t)
         else 0) =
      ∑ s : BitString n,
        (ddfsPOVM f g).measure (maxEntangled (BitString n)) norm_maxEntangled
          (s, fun i => xor (s i) (u i)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (fun i => xor (s i) (u i))]
    · simp
    · intro t _ ht
      have hne : u ≠ fun i => xor (s i) (t i) := by
        intro heq
        apply ht
        funext i
        have hi := congrFun heq i
        cases s i <;> cases t i <;> cases u i <;> simp_all
      simp [hne]
    · simp
  convert hsum_eq using 1
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : u = fun i => xor (s i) (t i) <;> simp [h]
  have hterm (s : BitString n) :
      (ddfsPOVM f g).measure (maxEntangled (BitString n)) norm_maxEntangled
        (s, fun i => xor (s i) (u i)) =
      ENNReal.ofReal ((dfsDist n f g u).toReal / (2 ^ n : ℝ)) := by
    rw [POVM.measure_apply, ddfs_quantum_pair_prob]
    have hx : (fun i => xor (s i) (xor (s i) (u i))) = u := by
      funext i; cases s i <;> cases u i <;> decide
    rw [hx]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

end Papers.arxiv_1612_06546
