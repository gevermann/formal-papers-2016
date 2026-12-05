module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Isaac L. Chuang,
   "Hamiltonian Simulation by Qubitization", arXiv:1610.06546, https://arxiv.org/abs/1610.06546,
   DOI: https://doi.org/10.22331/q-2019-07-12-163. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_1610_06546.QSPCircuit

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.Bell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_1610_06546.JacobiAnger
import Papers.arxiv_1610_06546.QSP

/-!
# Optimal Hamiltonian Simulation by Qubitization and Applications (Theorem 1, Corollaries 1–3)

Formalizes the main theorem and all three application corollaries of Guang Hao Low and
Isaac L. Chuang, *"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`, Sec. 1 & Sec. 5,
`main.tex:207-214, 553-611`):

## Main definitions

* `IsQubitizationSimulation`: joint approximation guarantee (full-state error `≤ ε ‖ψ‖`,
  signal-operator error `≤ ε`, success probability `≥ 1 - 2ε`, and post-selected trace distance
  `≤ ε` for `ε < 1`) shared by Theorem 1 and Corollaries 1–3.
* `sparsePsi`, `sparseChi`: repaired two-garbage-qubit sparse-matrix block-encoding states
  (Cor. 1, `main.tex:584`; see `README.md` Formalization Notes for the garbage-state collision
  repair).
* `sparsePsiLit`, `sparseChiLit`: literal single-garbage-qubit states printed in `main.tex:584`,
  retained explicitly for `literal_sparse_encoding_counterexample`.
* `purifiedSwap`: unitary swap between the second ancilla register and the system register for
  purified density-matrix exponentiation (Cor. 3, `main.tex:600-611`).

## Main results

* `optimal_hamiltonian_simulation_by_qubitization` (**Theorem 1**, `thm:QueryComplexity`,
  `main.tex:207-214`): given unitary `U` on `α × σ` and unit `G` with `H = hermitianPart (⟨G|U|G⟩)`,
  constructs a `(q + 2)`-qubit QSP circuit on `walkIterate (qubitizeState G) ...` with query count
  `2 * pairs.length ≤ 8 * optQueryComplexity t ε + 24`, full-state error `≤ ε ‖ψ‖`, signal-operator
  error `≤ ε`, success probability `≥ 1 - 2ε`, and post-selected trace distance `≤ ε` (for `ε < 1`).
* `hamiltonian_simulation_sparse` (**Corollary 1**, `cor:HamSparse`, `main.tex:579-585`):
  block-encodes any `d`-sparse Hermitian matrix `H` with `‖H‖_max ≤ M` via repaired unitaries
  `U₁, U₂` satisfying `⟨G_sp | U₂ᴴ U₁ | G_sp⟩ = H / (d M)`, simulating `e^{-i H t}` in
  `≤ 8 * optQueryComplexity (d * M * t) ε + 24` queries.
* `literal_sparse_encoding_counterexample`: concrete `2 × 2` witness (`H = pauliX`, `d = 2`,
  `M = 1`) refuting the literal colliding-garbage formula in `main.tex:584`.
* `hamiltonian_simulation_lcu` (**Corollary 2**, `cor:HamSum`, `main.tex:589-596`):
  simulates `H = ∑_j α_j U_j` in `≤ 8 * optQueryComplexity (α * t) ε + 24` queries.
* `hamiltonian_simulation_purified_density_matrix` (**Corollary 3**, `cor:HamPure`,
  `main.tex:600-611`): simulates `e^{-i ρ t}` for `ρ = Tr_{a₁}[|G⟩⟨G|]` using `purifiedSwap` in
  `≤ 8 * optQueryComplexity t ε + 24` queries.
* `thm1_and_cor2_nondegenerate_witness`, `cor1_nondegenerate_witness`,
  `cor3_nondegenerate_witness`: unconditional non-degenerate joint-hypothesis witnesses.

## References

* G. H. Low and I. L. Chuang, *Hamiltonian Simulation by Qubitization*,
  Quantum 3, 163 (2019), `arXiv:1610.06546`, Thm. 1 and Corollaries 1–3.
-/

public section

open scoped Matrix Kronecker ComplexOrder
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

section HelperLemmas

private theorem inner_eq_sum_star_mul {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    inner ℂ u v = ∑ i : ι, star (u.ofLp i) * v.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem norm_toEuclideanCLM_hermitianPart_le_one {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianPart (signalOp G U))‖ ≤ 1 := by
  have hC : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)‖ ≤ 1 :=
    norm_toEuclideanCLM_signalOp_le_one hG hU
  have hCh : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)ᴴ‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)‖ := by
    rw [← toEuclideanCLM_adjoint, LinearIsometryEquiv.norm_map]
  have hdef : hermitianPart (signalOp G U) =
      ((2 : ℂ)⁻¹) • (signalOp G U + (signalOp G U)ᴴ) := by
    ext i j
    simp only [hermitianPart_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [hdef, map_smul, norm_smul, map_add, norm_inv, Complex.norm_ofNat]
  have htri := norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)ᴴ)
  linarith

private theorem phaseReflection_zero_eq_one {α σ : Type*} [Fintype α] [Finite σ]
    [DecidableEq α] [DecidableEq σ] {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) :
    phaseReflection σ G 0 = 1 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective (ContinuousLinearMap.ext fun v => ?_)
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G 0) v =
    Matrix.toEuclideanCLM (𝕜 := ℂ) 1 v
  rw [map_one, one_apply_eq_self]
  set Pv := Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v
  let ψ : EuclideanSpace ℂ σ := WithLp.toLp 2 fun i => ∑ a : α, star (G.ofLp a) * v.ofLp (a, i)
  have hPv_eq : Pv = prodState G ψ := by
    ext ⟨a, i⟩
    simp only [Pv, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, signalProj_apply,
      prodState_apply, ψ, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have horth : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (v - Pv) = 0 := by
    rw [map_sub, show Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) Pv = Pv by
      dsimp only [Pv]; rw [← mul_apply_eq_comp, ← map_mul, signalProj_mul_self hG],
      sub_self]
  have hv_split : v = prodState G ψ + (v - Pv) := by rw [← hPv_eq]; abel
  conv_lhs => rw [hv_split]
  rw [map_add, phaseReflection_mulVec_prodState hG 0 ψ,
    phaseReflection_mulVec_of_proj_eq_zero G 0 horth]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  rw [← hPv_eq]; abel

private theorem phasedIterate_pi_div_two {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    (W : Matrix (α × σ) (α × σ) ℂ) :
    phasedIterate G W (Real.pi / 2) = W := by
  rw [phasedIterate_eq, sub_self, neg_add_cancel, phaseReflection_zero_eq_one hG,
    Matrix.one_mul, Matrix.mul_one]

private theorem hermitianPart_real_smul_of_isHermitian {σ : Type*} {H : Matrix σ σ ℂ}
    (hH : H.IsHermitian) (c : ℝ) :
    hermitianPart ((c : ℂ) • H) = (c : ℂ) • H := by
  ext i j
  simp only [hermitianPart_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hij : (starRingEnd ℂ) (H j i) = H i j := by
    have := congr_fun (congr_fun hH.eq i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
  rw [hij]; ring

end HelperLemmas

section Theorem1Main

/-- Joint approximation guarantee for qubitization-based Hamiltonian simulation (`arXiv:1610.06546`,
Thm. 1 & Cor. 1–3): `V_proj` approximates `e^{-i H t}` on `|G'⟩ ⊗ |ψ⟩` to full-state error
`ε ‖ψ‖`, projected signal-operator error `ε`, success probability `≥ 1 - 2ε`, and (for `ε < 1`)
post-selected pure-state trace distance `≤ ε`. -/
abbrev IsQubitizationSimulation {α' σ : Type*} [Fintype α'] [Fintype σ]
    [DecidableEq α'] [DecidableEq σ] (G' : EuclideanSpace ℂ α')
    (H : Matrix σ σ ℂ) (t ε : ℝ) (V_proj : Matrix (α' × σ) (α' × σ) ℂ) : Prop :=
  (∀ ψ : EuclideanSpace ℂ σ,
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G' ψ) -
      prodState G'
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * t) • H)) ψ)‖ ≤
      ε * ‖ψ‖) ∧
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
    (signalOp G' V_proj - NormedSpace.exp ((-Complex.I * t) • H))‖ ≤ ε ∧
  (∀ ψ : EuclideanSpace ℂ σ, ‖ψ‖ = 1 →
    1 - 2 * ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G' ψ)‖ ^ 2) ∧
  (∀ ψ : EuclideanSpace ℂ σ, ‖ψ‖ = 1 → ε < 1 →
    let ψ_out := Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G' ψ)
    ψ_out ≠ 0 ∧
    traceDistance (pureState (((‖ψ_out‖⁻¹ : ℝ) : ℂ) • ψ_out))
      (pureState (prodState G'
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * t) • H)) ψ))) ≤ ε)

/-- **Theorem 1 (`thm:QueryComplexity`, `main.tex:207-214`): Optimal Hamiltonian simulation by
qubitization.** Given any unitary signal oracle `U` on `α × σ` and unit ancilla state `G` with
Hermitian signal component `H = hermitianPart (signalOp G U)`, for any evolution time `t > 0` and
error `0 < ε ≤ 1`, using the extended `(q + 2)`-qubit QSP circuit on
`W = walkIterate (qubitizeState G) (qubitizeSwap α σ) (qubitizeOracle U)` with phase `Φ = -π / 2`:
1. Query count `0 < pairs.length` and `2 * pairs.length ≤ 8 * optQueryComplexity t ε + 24`.
2. Full state error
   `‖qspProject (qspSeq W (-π/2) pairs) (|G'⟩ ⊗ |ψ⟩) - |G'⟩ ⊗ e^{-i H t}|ψ⟩‖ ≤ ε ‖ψ‖`.
3. Projected signal-operator error
   `‖signalOp G' (qspProject (qspSeq W (-π/2) pairs)) - e^{-i H t}‖ ≤ ε`.
4. Success probability `≥ 1 - 2ε`, and for `ε < 1`, post-selected pure-state trace distance `≤ ε`.
Matching unconditional lower bound `optQueryComplexity t ε ≤ 30 * T + 25` is proved in
`hamiltonian_simulation_query_lower_bound`. -/
theorem optimal_hamiltonian_simulation_by_qubitization
    {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let H := hermitianPart (signalOp G U)
    let G' := qubitizeState G
    let W := walkIterate G' (qubitizeSwap α σ) (qubitizeOracle U)
    ∃ pairs : List (ℝ × ℝ),
      0 < pairs.length ∧
      (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity t ε + 24 ∧
      IsQubitizationSimulation G' H t ε (qspProject (qspSeq W (-Real.pi / 2) pairs)) := by
  dsimp only
  set H := hermitianPart (signalOp G U)
  set G' := qubitizeState G
  set S' := qubitizeSwap α σ
  set U' := qubitizeOracle U
  set W := walkIterate G' S' U'
  have hH : H.IsHermitian := isHermitian_hermitianPart (signalOp G U)
  have hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1 :=
    norm_toEuclideanCLM_hermitianPart_le_one hG hU
  obtain ⟨hG', hU', hS', hSU', hSU2'⟩ := exists_hermitian_qubitization hG hU
  obtain ⟨N, hN_pos, hN_even, hN_le, hJA⟩ := exists_even_qsp_degree_opt ht hε0 hε1
  set M : ℕ := N / 2
  have h2M : 2 * M = N := by obtain ⟨k, hk⟩ := hN_even; dsimp only [M]; omega
  have hM_pos : 0 < M := by omega
  let h : ℝ → ℝ := fun θ => t * Real.sin θ
  have hh0 : h 0 = 0 := by simp [h]
  have happrox : ∀ θ : ℝ,
      ‖((∑ k : Fin (M + 1), jacobiAngerCosCoeff t M k * Real.cos (k.val * θ) : ℝ) : ℂ) +
        Complex.I * ((∑ k : Fin (M + 1), jacobiAngerSinCoeff t M k * Real.sin (k.val * θ) :
          ℝ) : ℂ) -
        Complex.exp (Complex.I * (h θ : ℂ))‖ ≤ ε / 8 := fun θ => by
    have h1 := hJA θ
    simpa only [h, Complex.ofReal_mul, ← mul_assoc] using h1
  obtain ⟨pairs, hpairs_len, hscalar⟩ := qsp_phase_synthesis hM_pos hε0 hh0
    (jacobiAngerCosCoeff t M) (jacobiAngerSinCoeff t M) happrox
  have hsym : ∀ j : σ, h (-Real.pi / 2 - Real.arccos (hH.eigenvalues j)) =
      h (-Real.pi / 2 + Real.arccos (hH.eigenvalues j)) := fun j => by
    dsimp only [h]
    have h1 : Real.sin (-Real.pi / 2 - Real.arccos (hH.eigenvalues j)) =
        -Real.cos (Real.arccos (hH.eigenvalues j)) := by
      rw [show -Real.pi / 2 - Real.arccos (hH.eigenvalues j) =
        -(Real.arccos (hH.eigenvalues j) + Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_add_pi_div_two]
    have h2 : Real.sin (-Real.pi / 2 + Real.arccos (hH.eigenvalues j)) =
        -Real.cos (Real.arccos (hH.eigenvalues j)) := by
      rw [show -Real.pi / 2 + Real.arccos (hH.eigenvalues j) =
        -(Real.pi / 2 - Real.arccos (hH.eigenvalues j)) by ring, Real.sin_neg,
        Real.sin_pi_div_two_sub]
    rw [h1, h2]
  have hqsp := qsp_on_qubitized_iterate hG' hS' hU' hH hH_norm hSU' hSU2'
    (-Real.pi / 2) (Real.pi / 2) hsym hε0.le pairs hscalar
  dsimp only at hqsp
  rw [phasedIterate_pi_div_two hG' W] at hqsp
  have hF_eq : hermitianFunc hH
      (fun lam => Complex.exp (Complex.I * (h (-Real.pi / 2 - Real.arccos lam) : ℂ))) =
      NormedSpace.exp ((-Complex.I * t) • H) := by
    rw [← hermitianFunc_exp hH t]
    refine hermitianFunc_congr_eigenvalues hH fun j => ?_
    have hlam : |hH.eigenvalues j| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
    have hbounds := abs_le.mp hlam
    dsimp only [h]
    have hsin : Real.sin (-Real.pi / 2 - Real.arccos (hH.eigenvalues j)) = -hH.eigenvalues j := by
      rw [show -Real.pi / 2 - Real.arccos (hH.eigenvalues j) =
        -(Real.arccos (hH.eigenvalues j) + Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_add_pi_div_two, Real.cos_arccos hbounds.1 hbounds.2]
    rw [hsin]
    congr 1; push_cast; ring
  rw [hF_eq] at hqsp
  refine ⟨pairs, by omega, ?_, hqsp⟩
  have hlenR : (2 * pairs.length : ℝ) = (N : ℝ) := by
    have : 2 * pairs.length = N := by omega
    exact_mod_cast this
  linarith

end Theorem1Main

section Corollary1Sparse

/-- Unit-modulus phase `z / |z|` of a complex number `z` (and `1` when `z = 0`). -/
private noncomputable def complexPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem star_complexPhase_mul_self (z : ℂ) :
    star (complexPhase z) * complexPhase z = 1 := by
  unfold complexPhase
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hne]
    rw [mul_comm, Complex.mul_conj']

private theorem sqrt_norm_mul_sqrt_norm_mul_complexPhase (z : ℂ) :
    ((Real.sqrt ‖z‖ : ℝ) : ℂ) * ((Real.sqrt ‖z‖ : ℝ) : ℂ) * complexPhase z = z := by
  unfold complexPhase
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg z)]
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact mul_div_cancel₀ z hne

/-- Repaired sparse-encoding state `|ψ_j⟩` on `((Fin 2 × Fin 2) × σ) × σ` using orthogonal garbage
flag `|1, 0⟩` (Cor. 1, `main.tex:584` repair). -/
noncomputable def sparsePsi {σ : Type*} [DecidableEq σ] {d : ℕ}
    (H : Matrix σ σ ℂ) (M : ℝ) (f : σ → Fin d → σ) (j : σ) :
    EuclideanSpace ℂ (((Fin 2 × Fin 2) × σ) × σ) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (((0, 0), k), s) =>
      if s = j ∧ k ∈ Finset.univ.image (f j) then
        ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (star (H j k))
      else 0
    | (((1, 0), k), s) =>
      if s = j ∧ k ∈ Finset.univ.image (f j) then
        ((Real.sqrt ((1 - ‖H j k‖ / M) / (d : ℝ)) : ℝ) : ℂ)
      else 0
    | _ => 0

/-- Repaired sparse-encoding state `|χ_k⟩` on `((Fin 2 × Fin 2) × σ) × σ` using orthogonal garbage
flag `|0, 1⟩` (Cor. 1, `main.tex:584` repair). -/
noncomputable def sparseChi {σ : Type*} [DecidableEq σ] {d : ℕ}
    (H : Matrix σ σ ℂ) (M : ℝ) (f : σ → Fin d → σ) (k : σ) :
    EuclideanSpace ℂ (((Fin 2 × Fin 2) × σ) × σ) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (((0, 0), a2), s) =>
      if a2 = k ∧ s ∈ Finset.univ.image (f k) then
        ((Real.sqrt (‖H k s‖ / ((d : ℝ) * M)) : ℝ) : ℂ)
      else 0
    | (((0, 1), a2), s) =>
      if a2 = k ∧ s ∈ Finset.univ.image (f k) then
        ((Real.sqrt ((1 - ‖H k s‖ / M) / (d : ℝ)) : ℝ) : ℂ)
      else 0
    | _ => 0

private theorem inner_sparsePsi {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ} (hd : 0 < d)
    {H : Matrix σ σ ℂ} {M : ℝ} (hM : 0 < M) (hmax : ∀ j k : σ, ‖H j k‖ ≤ M)
    {f : σ → Fin d → σ} (hf_inj : ∀ j : σ, Function.Injective (f j)) (j j' : σ) :
    inner ℂ (sparsePsi H M f j) (sparsePsi H M f j') = if j = j' then 1 else 0 := by
  rw [inner_eq_sum_star_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sparsePsi, Fin.sum_univ_two, Fin.isValue]
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
    have hterm1 : (∑ k : σ, ∑ s : σ,
        star (if s = j ∧ k ∈ Finset.univ.image (f j) then
          ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (star (H j k)) else 0) *
        (if s = j ∧ k ∈ Finset.univ.image (f j) then
          ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (star (H j k)) else 0)) =
        ∑ k ∈ Finset.univ.image (f j), ((‖H j k‖ / ((d : ℝ) * M) : ℝ) : ℂ) := by
      calc ∑ k : σ, ∑ s : σ, _
          = ∑ k : σ, if k ∈ Finset.univ.image (f j) then ((‖H j k‖ / ((d : ℝ) * M) : ℝ) : ℂ)
              else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single j]
            · by_cases hk : k ∈ Finset.univ.image (f j)
              · simp only [true_and, hk, ↓reduceIte, star_mul', Complex.star_def,
                  Complex.conj_ofReal]
                have hph := star_complexPhase_mul_self (star (H j k))
                have hsq : ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) *
                    ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) =
                    ((‖H j k‖ / ((d : ℝ) * M) : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
                calc _
                    = (((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) *
                        ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ)) *
                        (star (complexPhase (star (H j k))) * complexPhase (star (H j k))) := by
                      simp only [Complex.star_def]; ring
                  _ = ((‖H j k‖ / ((d : ℝ) * M) : ℝ) : ℂ) := by rw [hsq, hph, mul_one]
              · simp [hk]
            · intro s _ hs; simp [hs]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hterm2 : (∑ k : σ, ∑ s : σ,
        star (if s = j ∧ k ∈ Finset.univ.image (f j) then
          ((Real.sqrt ((1 - ‖H j k‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0) *
        (if s = j ∧ k ∈ Finset.univ.image (f j) then
          ((Real.sqrt ((1 - ‖H j k‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0)) =
        ∑ k ∈ Finset.univ.image (f j), (((1 - ‖H j k‖ / M) / (d : ℝ) : ℝ) : ℂ) := by
      calc ∑ k : σ, ∑ s : σ, _
          = ∑ k : σ, if k ∈ Finset.univ.image (f j) then
              (((1 - ‖H j k‖ / M) / (d : ℝ) : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single j]
            · by_cases hk : k ∈ Finset.univ.image (f j)
              · simp only [true_and, hk, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
                have hle : ‖H j k‖ / M ≤ 1 := (div_le_one hM).mpr (hmax j k)
                have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
                exact div_nonneg (by linarith) hdR.le
              · simp [hk]
            · intro s _ hs; simp [hs]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    have hadd : ∀ k ∈ Finset.univ.image (f j),
        ((‖H j k‖ / ((d : ℝ) * M) : ℝ) : ℂ) + (((1 - ‖H j k‖ / M) / (d : ℝ) : ℝ) : ℂ) =
        ((d : ℂ))⁻¹ := fun k _ => by
      have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      push_cast; field_simp [hdne, hMne]; ring
    rw [Finset.sum_congr rfl hadd, Finset.sum_const,
      Finset.card_image_of_injective _ (hf_inj j), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]
  · simp only [hjj, ↓reduceIte, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
    have hzero1 : (∑ k : σ, ∑ s : σ,
        star (if s = j ∧ k ∈ Finset.univ.image (f j) then
          ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (star (H j k)) else 0) *
        (if s = j' ∧ k ∈ Finset.univ.image (f j') then
          ((Real.sqrt (‖H j' k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (star (H j' k))
          else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : s = j
      · subst hs; simp [hjj]
      · simp [hs]
    have hzero2 : (∑ k : σ, ∑ s : σ,
        star (if s = j ∧ k ∈ Finset.univ.image (f j) then
          ((Real.sqrt ((1 - ‖H j k‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0) *
        (if s = j' ∧ k ∈ Finset.univ.image (f j') then
          ((Real.sqrt ((1 - ‖H j' k‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : s = j
      · subst hs; simp [hjj]
      · simp [hs]
    rw [hzero1, hzero2, add_zero]

private theorem inner_sparseChi {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ} (hd : 0 < d)
    {H : Matrix σ σ ℂ} {M : ℝ} (hM : 0 < M) (hmax : ∀ j k : σ, ‖H j k‖ ≤ M)
    {f : σ → Fin d → σ} (hf_inj : ∀ j : σ, Function.Injective (f j)) (k k' : σ) :
    inner ℂ (sparseChi H M f k) (sparseChi H M f k') = if k = k' then 1 else 0 := by
  rw [inner_eq_sum_star_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sparseChi, Fin.sum_univ_two, Fin.isValue]
  by_cases hkk : k = k'
  · subst hkk
    simp only [↓reduceIte, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
    have hterm1 : (∑ a2 : σ, ∑ s : σ,
        star (if a2 = k ∧ s ∈ Finset.univ.image (f k) then
          ((Real.sqrt (‖H k s‖ / ((d : ℝ) * M)) : ℝ) : ℂ) else 0) *
        (if a2 = k ∧ s ∈ Finset.univ.image (f k) then
          ((Real.sqrt (‖H k s‖ / ((d : ℝ) * M)) : ℝ) : ℂ) else 0)) =
        ∑ s ∈ Finset.univ.image (f k), ((‖H k s‖ / ((d : ℝ) * M) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single k]
      · calc ∑ s : σ, _
            = ∑ s : σ, if s ∈ Finset.univ.image (f k) then ((‖H k s‖ / ((d : ℝ) * M) : ℝ) : ℂ)
                else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : s ∈ Finset.univ.image (f k)
              · simp only [true_and, hs, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
              · simp [hs]
          _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      · intro a2 _ ha2; exact Finset.sum_eq_zero fun s _ => by simp [ha2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hterm2 : (∑ a2 : σ, ∑ s : σ,
        star (if a2 = k ∧ s ∈ Finset.univ.image (f k) then
          ((Real.sqrt ((1 - ‖H k s‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0) *
        (if a2 = k ∧ s ∈ Finset.univ.image (f k) then
          ((Real.sqrt ((1 - ‖H k s‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0)) =
        ∑ s ∈ Finset.univ.image (f k), (((1 - ‖H k s‖ / M) / (d : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single k]
      · calc ∑ s : σ, _
            = ∑ s : σ, if s ∈ Finset.univ.image (f k) then
                (((1 - ‖H k s‖ / M) / (d : ℝ) : ℝ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : s ∈ Finset.univ.image (f k)
              · simp only [true_and, hs, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
                have hle : ‖H k s‖ / M ≤ 1 := (div_le_one hM).mpr (hmax k s)
                have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
                exact div_nonneg (by linarith) hdR.le
              · simp [hs]
          _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      · intro a2 _ ha2; exact Finset.sum_eq_zero fun s _ => by simp [ha2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    have hadd : ∀ s ∈ Finset.univ.image (f k),
        ((‖H k s‖ / ((d : ℝ) * M) : ℝ) : ℂ) + (((1 - ‖H k s‖ / M) / (d : ℝ) : ℝ) : ℂ) =
        ((d : ℂ))⁻¹ := fun s _ => by
      have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      push_cast; field_simp [hdne, hMne]; ring
    rw [Finset.sum_congr rfl hadd, Finset.sum_const,
      Finset.card_image_of_injective _ (hf_inj k), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]
  · simp only [hkk, ↓reduceIte, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
    have hzero1 : (∑ a2 : σ, ∑ s : σ,
        star (if a2 = k ∧ s ∈ Finset.univ.image (f k) then
          ((Real.sqrt (‖H k s‖ / ((d : ℝ) * M)) : ℝ) : ℂ) else 0) *
        (if a2 = k' ∧ s ∈ Finset.univ.image (f k') then
          ((Real.sqrt (‖H k' s‖ / ((d : ℝ) * M)) : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases ha2 : a2 = k
      · subst ha2; simp [hkk]
      · simp [ha2]
    have hzero2 : (∑ a2 : σ, ∑ s : σ,
        star (if a2 = k ∧ s ∈ Finset.univ.image (f k) then
          ((Real.sqrt ((1 - ‖H k s‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0) *
        (if a2 = k' ∧ s ∈ Finset.univ.image (f k') then
          ((Real.sqrt ((1 - ‖H k' s‖ / M) / (d : ℝ)) : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases ha2 : a2 = k
      · subst ha2; simp [hkk]
      · simp [ha2]
    rw [hzero1, hzero2, add_zero]

private theorem inner_sparseChi_sparsePsi {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}
    (hd : 0 < d) {H : Matrix σ σ ℂ} (hH : H.IsHermitian) {M : ℝ} (hM : 0 < M)
    {f : σ → Fin d → σ} (hf_supp : ∀ j k : σ, H j k ≠ 0 → ∃ l : Fin d, f j l = k) (k j : σ) :
    inner ℂ (sparseChi H M f k) (sparsePsi H M f j) =
      ((((d : ℝ) * M)⁻¹ : ℝ) : ℂ) * H k j := by
  rw [inner_eq_sum_star_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sparseChi, sparsePsi, Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul,
    star_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · have hH_sym : star (H j k) = H k j := by
        have := congr_fun (congr_fun hH.eq k) j
        simpa [Matrix.conjTranspose_apply] using this
      have hnorm_sym : ‖H j k‖ = ‖H k j‖ := by rw [← hH_sym, norm_star]
      by_cases hkj : H k j = 0
      · have hjk : H j k = 0 := by rw [← star_eq_zero, hH_sym, hkj]
        simp [hkj, hjk]
      · have hjk : H j k ≠ 0 := fun h => hkj (by rw [← hH_sym, h, star_zero])
        obtain ⟨l₁, hl₁⟩ := hf_supp k j hkj
        obtain ⟨l₂, hl₂⟩ := hf_supp j k hjk
        have hmem1 : j ∈ Finset.univ.image (f k) :=
          Finset.mem_image.mpr ⟨l₁, Finset.mem_univ _, hl₁⟩
        have hmem2 : k ∈ Finset.univ.image (f j) :=
          Finset.mem_image.mpr ⟨l₂, Finset.mem_univ _, hl₂⟩
        simp only [true_and, hmem1, hmem2, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          hH_sym, hnorm_sym]
        have hsq : ((Real.sqrt (‖H k j‖ / ((d : ℝ) * M)) : ℝ) : ℂ) *
            (((Real.sqrt (‖H k j‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (H k j)) =
            ((((d : ℝ) * M)⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt ‖H k j‖ : ℝ) : ℂ) * ((Real.sqrt ‖H k j‖ : ℝ) : ℂ) *
                complexPhase (H k j)) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
            ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _)]
          push_cast [div_eq_mul_inv]; ring
        rw [hsq, sqrt_norm_mul_sqrt_norm_mul_complexPhase]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a2 _ ha2; exact Finset.sum_eq_zero fun s _ => by simp [ha2]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary 1 (`cor:HamSparse`, `main.tex:579-585`): Hamiltonian simulation of a `d`-sparse
Hermitian matrix.** Given a `d`-sparse Hermitian matrix `H` on `σ` (`d ≥ 1`, `‖H‖_max ≤ M`,
`M > 0`) with injective row-index oracle `f : σ → Fin d → σ` covering all nonzero entries, there
exist a unit ancilla state `G_sp` on `(Fin 2 × Fin 2) × σ` and unitaries `U₁, U₂` implementing the
repaired sparse-encoding isometries `|G_sp⟩|j⟩ ↦ |ψ_j⟩`, `|G_sp⟩|j⟩ ↦ |χ_j⟩` such that
`signalOp G_sp (U₂ᴴ * U₁) = (d M)⁻¹ • H`, and QSP on the qubitized iterate of `(G_sp, U₂ᴴ * U₁)`
simulates `e^{-i H t}` for time `t > 0` and error `0 < ε ≤ 1` in
`2 * pairs.length ≤ 8 * optQueryComplexity (d * M * t) ε + 24` queries. -/
theorem hamiltonian_simulation_sparse
    {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {d : ℕ} (hd : 0 < d) {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hmax : ∀ j k : σ, ‖H j k‖ ≤ M)
    (f : σ → Fin d → σ) (hf_inj : ∀ j : σ, Function.Injective (f j))
    (hf_supp : ∀ j k : σ, H j k ≠ 0 → ∃ l : Fin d, f j l = k)
    {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (G_sp : EuclideanSpace ℂ ((Fin 2 × Fin 2) × σ))
      (U₁ U₂ : Matrix (((Fin 2 × Fin 2) × σ) × σ) (((Fin 2 × Fin 2) × σ) × σ) ℂ),
      ‖G_sp‖ = 1 ∧
      U₁ ∈ Matrix.unitaryGroup (((Fin 2 × Fin 2) × σ) × σ) ℂ ∧
      U₂ ∈ Matrix.unitaryGroup (((Fin 2 × Fin 2) × σ) × σ) ℂ ∧
      (∀ j : σ, Matrix.toEuclideanCLM (𝕜 := ℂ) U₁ (prodState G_sp (ket j)) = sparsePsi H M f j) ∧
      (∀ j : σ, Matrix.toEuclideanCLM (𝕜 := ℂ) U₂ (prodState G_sp (ket j)) = sparseChi H M f j) ∧
      signalOp G_sp (U₂ᴴ * U₁) = ((((d : ℝ) * M)⁻¹ : ℝ) : ℂ) • H ∧
      let G' := qubitizeState G_sp
      let W := walkIterate G' (qubitizeSwap ((Fin 2 × Fin 2) × σ) σ) (qubitizeOracle (U₂ᴴ * U₁))
      ∃ pairs : List (ℝ × ℝ),
        0 < pairs.length ∧
        (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity ((d : ℝ) * M * t) ε + 24 ∧
        IsQubitizationSimulation G' H t ε (qspProject (qspSeq W (-Real.pi / 2) pairs)) := by
  let s₀ : σ := Classical.arbitrary σ
  let G_sp : EuclideanSpace ℂ ((Fin 2 × Fin 2) × σ) := ket ((0, 0), s₀)
  have hG_sp : ‖G_sp‖ = 1 := norm_ket ((0, 0), s₀)
  let A₀ : Matrix (((Fin 2 × Fin 2) × σ) × σ) σ ℂ :=
    Matrix.of fun p j => (prodState G_sp (ket j)).ofLp p
  let B₁ : Matrix (((Fin 2 × Fin 2) × σ) × σ) σ ℂ :=
    Matrix.of fun p j => (sparsePsi H M f j).ofLp p
  let B₂ : Matrix (((Fin 2 × Fin 2) × σ) × σ) σ ℂ :=
    Matrix.of fun p j => (sparseChi H M f j).ofLp p
  have hA₀ : A₀ᴴ * A₀ = 1 := by
    ext j j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A₀, Matrix.of_apply, Matrix.one_apply]
    have h1 : (∑ p : ((Fin 2 × Fin 2) × σ) × σ,
        star ((prodState G_sp (ket j)).ofLp p) * (prodState G_sp (ket j')).ofLp p) =
        inner ℂ (prodState G_sp (ket j)) (prodState G_sp (ket j')) :=
      (inner_eq_sum_star_mul _ _).symm
    rw [h1, inner_prodState, inner_self_eq_norm_sq_to_K, hG_sp, inner_eq_sum_star_mul]
    simp only [RCLike.ofReal_one, one_pow, one_mul, ket_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB₁ : B₁ᴴ * B₁ = 1 := by
    ext j j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B₁, Matrix.of_apply, Matrix.one_apply]
    have h1 : (∑ p : ((Fin 2 × Fin 2) × σ) × σ,
        star ((sparsePsi H M f j).ofLp p) * (sparsePsi H M f j').ofLp p) =
        inner ℂ (sparsePsi H M f j) (sparsePsi H M f j') :=
      (inner_eq_sum_star_mul _ _).symm
    rw [h1, inner_sparsePsi hd hM hmax hf_inj]
  have hB₂ : B₂ᴴ * B₂ = 1 := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B₂, Matrix.of_apply, Matrix.one_apply]
    have h1 : (∑ p : ((Fin 2 × Fin 2) × σ) × σ,
        star ((sparseChi H M f k).ofLp p) * (sparseChi H M f k').ofLp p) =
        inner ℂ (sparseChi H M f k) (sparseChi H M f k') :=
      (inner_eq_sum_star_mul _ _).symm
    rw [h1, inner_sparseChi hd hM hmax hf_inj]
  obtain ⟨U₁, hU₁, hU₁A⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq A₀ B₁
    (hA₀.trans hB₁.symm)
  obtain ⟨U₂, hU₂, hU₂A⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq A₀ B₂
    (hA₀.trans hB₂.symm)
  have hU₁_act : ∀ j : σ, Matrix.toEuclideanCLM (𝕜 := ℂ) U₁ (prodState G_sp (ket j)) =
      sparsePsi H M f j := fun j => by
    ext p
    have h := congr_fun (congr_fun hU₁A p) j
    simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      A₀, B₁, Matrix.of_apply] using h
  have hU₂_act : ∀ j : σ, Matrix.toEuclideanCLM (𝕜 := ℂ) U₂ (prodState G_sp (ket j)) =
      sparseChi H M f j := fun j => by
    ext p
    have h := congr_fun (congr_fun hU₂A p) j
    simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      A₀, B₂, Matrix.of_apply] using h
  have hU₂_conj : U₂ᴴ ∈ Matrix.unitaryGroup (((Fin 2 × Fin 2) × σ) × σ) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU₂
  have hU_sp : U₂ᴴ * U₁ ∈ Matrix.unitaryGroup (((Fin 2 × Fin 2) × σ) × σ) ℂ :=
    (Matrix.unitaryGroup (((Fin 2 × Fin 2) × σ) × σ) ℂ).mul_mem hU₂_conj hU₁
  have hsig : signalOp G_sp (U₂ᴴ * U₁) = ((((d : ℝ) * M)⁻¹ : ℝ) : ℂ) • H := by
    ext k j
    have hentry : signalOp G_sp (U₂ᴴ * U₁) k j = (A₀ᴴ * (U₂ᴴ * U₁) * A₀) k j := by
      have hterm : ∀ (b : (Fin 2 × Fin 2) × σ) (s : σ),
          (A₀ᴴ * (U₂ᴴ * U₁)) k (b, s) * A₀ (b, s) j =
            if s = j then
              (∑ a : (Fin 2 × Fin 2) × σ, star (G_sp.ofLp a) * (U₂ᴴ * U₁) (a, k) (b, j)) *
                G_sp.ofLp b
            else 0 := fun b s => by
        by_cases hs : s = j
        · subst hs
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [↓reduceIte, Matrix.conjTranspose_apply, A₀, Matrix.of_apply,
            prodState_apply, ket_apply, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [A₀, prodState_apply, ket_apply, hs]
      calc signalOp G_sp (U₂ᴴ * U₁) k j
          = ∑ a : (Fin 2 × Fin 2) × σ, ∑ b : (Fin 2 × Fin 2) × σ,
              star (G_sp.ofLp a) * (U₂ᴴ * U₁) (a, k) (b, j) * G_sp.ofLp b :=
            signalOp_apply G_sp (U₂ᴴ * U₁) k j
        _ = ∑ b : (Fin 2 × Fin 2) × σ,
              (∑ a : (Fin 2 × Fin 2) × σ, star (G_sp.ofLp a) * (U₂ᴴ * U₁) (a, k) (b, j)) *
                G_sp.ofLp b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ b : (Fin 2 × Fin 2) × σ, ∑ s : σ, (A₀ᴴ * (U₂ᴴ * U₁)) k (b, s) * A₀ (b, s) j := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [hterm]
            rw [Finset.sum_eq_single j]
            · simp
            · intro s _ hs; simp [hs]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (A₀ᴴ * (U₂ᴴ * U₁) * A₀) k j := by
            rw [Matrix.mul_apply]
            exact (Fintype.sum_prod_type (fun p => (A₀ᴴ * (U₂ᴴ * U₁)) k p * A₀ p j)).symm
    rw [hentry]
    have hprod : A₀ᴴ * (U₂ᴴ * U₁) * A₀ = B₂ᴴ * B₁ := by
      calc A₀ᴴ * (U₂ᴴ * U₁) * A₀ = (U₂ * A₀)ᴴ * (U₁ * A₀) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = B₂ᴴ * B₁ := by rw [hU₁A, hU₂A]
    rw [hprod, Matrix.mul_apply]
    have h1 : (∑ p : ((Fin 2 × Fin 2) × σ) × σ, B₂ᴴ k p * B₁ p j) =
        inner ℂ (sparseChi H M f k) (sparsePsi H M f j) := by
      simp only [Matrix.conjTranspose_apply, B₁, B₂, Matrix.of_apply]
      exact (inner_eq_sum_star_mul _ _).symm
    rw [h1, inner_sparseChi_sparsePsi hd hH hM hf_supp]
    simp
  have hτ : 0 < (d : ℝ) * M * t := by positivity
  have hthm1 := optimal_hamiltonian_simulation_by_qubitization hG_sp hU_sp hτ hε0 hε1
  dsimp only at hthm1
  have hH_herm : hermitianPart (signalOp G_sp (U₂ᴴ * U₁)) =
      ((((d : ℝ) * M)⁻¹ : ℝ) : ℂ) • H := by
    rw [hsig, hermitianPart_real_smul_of_isHermitian hH]
  have hexp_eq : (-Complex.I * (((d : ℝ) * M * t : ℝ) : ℂ)) •
      hermitianPart (signalOp G_sp (U₂ᴴ * U₁)) = (-Complex.I * t) • H := by
    rw [hH_herm, smul_smul]
    congr 1
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    push_cast; field_simp [hdne, hMne]
  dsimp only [IsQubitizationSimulation] at hthm1 ⊢
  rw [hexp_eq] at hthm1
  exact ⟨G_sp, U₁, U₂, hG_sp, hU₁, hU₂, hU₁_act, hU₂_act, hsig, hthm1⟩

/-- Literal single-garbage-qubit sparse-encoding state `|ψ_j^{lit}⟩` printed in `main.tex:584`,
retained explicitly for `literal_sparse_encoding_counterexample`. -/
noncomputable def sparsePsiLit {σ : Type*} [DecidableEq σ] {d : ℕ}
    (H : Matrix σ σ ℂ) (M : ℝ) (f : σ → Fin d → σ) (j : σ) :
    EuclideanSpace ℂ ((Fin 2 × σ) × σ) :=
  WithLp.toLp 2 fun p =>
    match p with
    | ((0, k), s) =>
      if s = j ∧ k ∈ Finset.univ.image (f j) then
        ((Real.sqrt (‖H j k‖ / ((d : ℝ) * M)) : ℝ) : ℂ) * complexPhase (star (H j k))
      else 0
    | ((1, k), s) =>
      if s = j ∧ k ∈ Finset.univ.image (f j) then
        ((Real.sqrt ((1 - ‖H j k‖ / M) / (d : ℝ)) : ℝ) : ℂ)
      else 0

/-- Literal single-garbage-qubit sparse-encoding state `|χ_k^{lit}⟩` printed in `main.tex:584`,
sharing the SAME garbage basis state `|1⟩_{a₁}` as `sparsePsiLit`. -/
noncomputable def sparseChiLit {σ : Type*} [DecidableEq σ] {d : ℕ}
    (H : Matrix σ σ ℂ) (M : ℝ) (f : σ → Fin d → σ) (k : σ) :
    EuclideanSpace ℂ ((Fin 2 × σ) × σ) :=
  WithLp.toLp 2 fun p =>
    match p with
    | ((0, a2), s) =>
      if a2 = k ∧ s ∈ Finset.univ.image (f k) then
        ((Real.sqrt (‖H k s‖ / ((d : ℝ) * M)) : ℝ) : ℂ)
      else 0
    | ((1, a2), s) =>
      if a2 = k ∧ s ∈ Finset.univ.image (f k) then
        ((Real.sqrt ((1 - ‖H k s‖ / M) / (d : ℝ)) : ℝ) : ℂ)
      else 0

/-- **Counterexample to the literal colliding-garbage formula in Corollary 1 (`main.tex:584`)**:
for the 2-sparse Hermitian matrix `H = pauliX` (`M = 1`, `d = 2`, `f j l = l`), the shared garbage
state `|1⟩_{a₁}` contributes a spurious overlap `1 / 2` to `⟨χ_0^{lit} | ψ_0^{lit}⟩`, so
`⟨χ_0^{lit} | ψ_0^{lit}⟩ = 1 / 2 ≠ 0 = H_{0,0} / (d M)`. -/
theorem literal_sparse_encoding_counterexample :
    let f : Fin 2 → Fin 2 → Fin 2 := fun _ l => l
    pauliX.IsHermitian ∧
    (∀ j k : Fin 2, ‖pauliX j k‖ ≤ (1 : ℝ)) ∧
    (∀ j : Fin 2, Function.Injective (f j)) ∧
    (∀ j k : Fin 2, pauliX j k ≠ 0 → ∃ l : Fin 2, f j l = k) ∧
    inner ℂ (sparseChiLit pauliX 1 f 0) (sparsePsiLit pauliX 1 f 0) = (2⁻¹ : ℂ) ∧
    inner ℂ (sparseChiLit pauliX 1 f 0) (sparsePsiLit pauliX 1 f 0) ≠
      ((((2 : ℝ) * 1)⁻¹ : ℝ) : ℂ) * pauliX 0 0 := by
  dsimp only
  have hH : pauliX.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, pauliX_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hmax : ∀ j k : Fin 2, ‖pauliX j k‖ ≤ (1 : ℝ) := fun j k => by
    fin_cases j <;> fin_cases k <;> simp [pauliX_apply]
  have hinner : inner ℂ (sparseChiLit pauliX 1 (fun _ l => l) 0)
      (sparsePsiLit pauliX 1 (fun _ l => l) 0) = (2⁻¹ : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [Pi.star_apply, sparseChiLit, sparsePsiLit, Fin.sum_univ_two, Fin.isValue]
    have himg : ∀ k : Fin 2, k ∈ Finset.univ.image (fun l : Fin 2 => l) := fun k =>
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    simp only [himg, and_true, Fin.reduceEq, ↓reduceIte, pauliX_apply, norm_zero, zero_div,
      Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero, star_zero, add_zero, zero_add,
      sub_zero, one_div, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  refine ⟨hH, hmax, fun _ => Function.injective_id, fun _ k _ => ⟨k, rfl⟩, hinner, ?_⟩
  rw [hinner]
  simp [pauliX_apply]

end Corollary1Sparse

section Corollary2LCU

/-- **Corollary 2 (`cor:HamSum`, `main.tex:589-596`): Hamiltonian simulation of a linear combination
of unitaries (LCU).** Given nonnegative coefficients `coeff : ι → ℝ` with positive `ℓ₁`-norm
`α = ∑ j, coeff j` and unitaries `Us : ι → Matrix σ σ ℂ` whose weighted sum
`H = ∑ j, (coeff j : ℂ) • Us j` is Hermitian, QSP on the qubitized iterate of
`(lcuState coeff, lcuSelect Us)` simulates `e^{-i H t}` for time `t > 0` and error `0 < ε ≤ 1` in
`2 * pairs.length ≤ 8 * optQueryComplexity (α * t) ε + 24` queries. -/
theorem hamiltonian_simulation_lcu
    {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (coeff : ι → ℝ) (hnonneg : ∀ j : ι, 0 ≤ coeff j) (hpos : 0 < ∑ j : ι, coeff j)
    (Us : ι → Matrix σ σ ℂ) (hUs : ∀ j : ι, Us j ∈ Matrix.unitaryGroup σ ℂ)
    (hH : (∑ j : ι, (coeff j : ℂ) • Us j).IsHermitian)
    {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let α := ∑ j : ι, coeff j
    let H := ∑ j : ι, (coeff j : ℂ) • Us j
    let G' := qubitizeState (lcuState coeff)
    let W := walkIterate G' (qubitizeSwap ι σ) (qubitizeOracle (lcuSelect Us))
    ∃ pairs : List (ℝ × ℝ),
      0 < pairs.length ∧
      (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity (α * t) ε + 24 ∧
      IsQubitizationSimulation G' H t ε (qspProject (qspSeq W (-Real.pi / 2) pairs)) := by
  dsimp only
  set α := ∑ j : ι, coeff j
  set H := ∑ j : ι, (coeff j : ℂ) • Us j
  obtain ⟨hG, hU, hsig, _⟩ := lcu_block_encoding coeff hnonneg hpos Us hUs
  have hτ : 0 < α * t := mul_pos hpos ht
  have hthm1 := optimal_hamiltonian_simulation_by_qubitization hG hU hτ hε0 hε1
  dsimp only at hthm1
  have hH_herm : hermitianPart (signalOp (lcuState coeff) (lcuSelect Us)) =
      ((α⁻¹ : ℝ) : ℂ) • H := by
    rw [hsig, hermitianPart_real_smul_of_isHermitian hH]
  have hexp_eq : (-Complex.I * ((α * t : ℝ) : ℂ)) •
      hermitianPart (signalOp (lcuState coeff) (lcuSelect Us)) = (-Complex.I * t) • H := by
    rw [hH_herm, smul_smul]
    congr 1
    have hαne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast; field_simp [hαne]
  dsimp only [IsQubitizationSimulation] at hthm1 ⊢
  rw [hexp_eq] at hthm1
  exact hthm1

end Corollary2LCU

section Corollary3PurifiedDensityMatrix

/-- Unitary `SWAP_{a₂, s}` on `(α₁ × σ) × σ` swapping the second ancilla register `a₂` and the
system register `s` (`arXiv:1610.06546`, Cor. 3, `main.tex:605`). -/
def purifiedSwap (α₁ σ : Type*) [DecidableEq α₁] [DecidableEq σ] :
    Matrix ((α₁ × σ) × σ) ((α₁ × σ) × σ) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2 ∧ p.2 = q.1.2 then 1 else 0

/-- `purifiedSwap α₁ σ` is Hermitian. -/
theorem isHermitian_purifiedSwap (α₁ σ : Type*) [DecidableEq α₁] [DecidableEq σ] :
    (purifiedSwap α₁ σ).IsHermitian := by
  ext ⟨⟨a1, a2⟩, s⟩ ⟨⟨b1, b2⟩, r⟩
  simp only [Matrix.conjTranspose_apply, purifiedSwap, Matrix.of_apply]
  have hiff : (b1 = a1 ∧ b2 = s ∧ r = a2) ↔ (a1 = b1 ∧ a2 = r ∧ s = b2) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h3.symm, h2.symm⟩
  rw [apply_ite star, star_one, star_zero]
  exact if_congr hiff rfl rfl

/-- `purifiedSwap α₁ σ` is involutive. -/
theorem purifiedSwap_mul_self (α₁ σ : Type*) [Fintype α₁] [Fintype σ]
    [DecidableEq α₁] [DecidableEq σ] :
    purifiedSwap α₁ σ * purifiedSwap α₁ σ = 1 := by
  ext ⟨⟨a1, a2⟩, s⟩ ⟨⟨b1, b2⟩, r⟩
  simp only [Matrix.mul_apply, purifiedSwap, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((a1, s), a2)]
  · simp only [true_and, ↓reduceIte, one_mul, Prod.mk.injEq]
    by_cases h : (a1 = b1 ∧ a2 = b2) ∧ s = r
    · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; simp
    · have hnot : ¬ (a1 = b1 ∧ s = r ∧ a2 = b2) := by tauto
      simp [h, hnot]
  · intro ⟨⟨c1, c2⟩, t⟩ _ hct
    have hnot : ¬ (a1 = c1 ∧ a2 = t ∧ s = c2) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hct rfl
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `purifiedSwap α₁ σ` is unitary. -/
theorem purifiedSwap_mem_unitaryGroup (α₁ σ : Type*) [Fintype α₁] [Fintype σ]
    [DecidableEq α₁] [DecidableEq σ] :
    purifiedSwap α₁ σ ∈ Matrix.unitaryGroup ((α₁ × σ) × σ) ℂ :=
  (isHermitian_purifiedSwap α₁ σ).mem_unitaryGroup_of_mul_self (purifiedSwap_mul_self α₁ σ)

/-- **Block-encoding identity for a purified density matrix** (`arXiv:1610.06546`, Cor. 3,
`main.tex:606-610`): for any bipartite state `G : EuclideanSpace ℂ (α₁ × σ)`,
`⟨G | SWAP_{a₂, s} | G⟩ = Tr_{a₁}[|G⟩⟨G|]`. -/
theorem signalOp_purifiedSwap {α₁ σ : Type*} [Fintype α₁] [Fintype σ]
    [DecidableEq α₁] [DecidableEq σ] (G : EuclideanSpace ℂ (α₁ × σ)) :
    signalOp G (purifiedSwap α₁ σ) = partialTraceLeft (pureState G) := by
  ext i j
  simp only [signalOp_apply, purifiedSwap, Matrix.of_apply, partialTraceLeft_apply,
    pureState_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [true_and, ↓reduceIte, mul_one]; ring
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'; exact Finset.sum_eq_zero fun r _ => by simp [Ne.symm hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    exact Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun r _ => by simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary 3 (`cor:HamPure`, `main.tex:600-611`): Hamiltonian simulation of a purified density
matrix.** Given a unit purification `G : EuclideanSpace ℂ (α₁ × σ)` of the density matrix
`ρ = partialTraceLeft (pureState G)`, QSP on the qubitized iterate of `(G, purifiedSwap α₁ σ)`
simulates `e^{-i ρ t}` for time `t > 0` and error `0 < ε ≤ 1` in
`2 * pairs.length ≤ 8 * optQueryComplexity t ε + 24` queries. -/
theorem hamiltonian_simulation_purified_density_matrix
    {α₁ σ : Type*} [Fintype α₁] [Fintype σ] [DecidableEq α₁] [DecidableEq σ]
    {G : EuclideanSpace ℂ (α₁ × σ)} (hG : ‖G‖ = 1)
    {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ρ := partialTraceLeft (pureState G)
    let G' := qubitizeState G
    let W := walkIterate G' (qubitizeSwap (α₁ × σ) σ) (qubitizeOracle (purifiedSwap α₁ σ))
    IsDensityMatrix ρ ∧
    ∃ pairs : List (ℝ × ℝ),
      0 < pairs.length ∧
      (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity t ε + 24 ∧
      IsQubitizationSimulation G' ρ t ε (qspProject (qspSeq W (-Real.pi / 2) pairs)) := by
  dsimp only
  set ρ := partialTraceLeft (pureState G)
  have hρ_dm : IsDensityMatrix ρ := (isDensityMatrix_pureState hG).partialTraceLeft
  have hρ_herm : ρ.IsHermitian := hρ_dm.posSemidef.isHermitian
  have hthm1 := optimal_hamiltonian_simulation_by_qubitization hG
    (purifiedSwap_mem_unitaryGroup α₁ σ) ht hε0 hε1
  dsimp only at hthm1
  have hsig : hermitianPart (signalOp G (purifiedSwap α₁ σ)) = ρ := by
    rw [signalOp_purifiedSwap]
    simpa using hermitianPart_real_smul_of_isHermitian hρ_herm 1
  rw [hsig] at hthm1
  exact ⟨hρ_dm, hthm1⟩

end Corollary3PurifiedDensityMatrix

section NonDegenerateWitnesses

private theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    pauliX_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    pauliZ_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1** (`thm:QueryComplexity`)
and **Corollary 2** (`cor:HamSum`): the 2-term non-commuting LCU Hamiltonian
`H = (1/2) σ_x + (1/2) σ_z` on `Fin 2` at `t = 1`, `ε = 1/2`. -/
theorem thm1_and_cor2_nondegenerate_witness :
    let coeff : Fin 2 → ℝ := fun _ => 1 / 2
    let Us : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]
    let H := ∑ j : Fin 2, (coeff j : ℂ) • Us j
    H ≠ 0 ∧ H * H ≠ 0 ∧
    (∃ pairs : List (ℝ × ℝ),
      0 < pairs.length ∧
      (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity 1 (1 / 2) + 24 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (signalOp (qubitizeState (lcuState coeff))
          (qspProject (qspSeq
            (walkIterate (qubitizeState (lcuState coeff)) (qubitizeSwap (Fin 2) (Fin 2))
              (qubitizeOracle (lcuSelect Us)))
            (-Real.pi / 2) pairs)) -
          NormedSpace.exp ((-Complex.I * (1 : ℝ)) • H))‖ ≤ 1 / 2) := by
  dsimp only
  let coeff : Fin 2 → ℝ := fun _ => 1 / 2
  let Us : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]
  have hnonneg : ∀ j : Fin 2, 0 ≤ coeff j := fun _ => by norm_num
  have hsum : ∑ j : Fin 2, coeff j = 1 := by rw [Fin.sum_univ_two]; norm_num
  have hUs : ∀ j : Fin 2, Us j ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun j => by
    fin_cases j
    · exact pauliX_mem_unitaryGroup
    · exact pauliZ_mem_unitaryGroup
  have hH : (∑ j : Fin 2, (coeff j : ℂ) • Us j).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Us, coeff, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i <;> fin_cases j <;> simp [pauliX_apply, pauliZ_apply]
  have hne0 : (∑ j : Fin 2, (coeff j : ℂ) • Us j) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Fin.sum_univ_two, coeff, Us, pauliX_apply, pauliZ_apply] at h00
  have hsq_ne0 : (∑ j : Fin 2, (coeff j : ℂ) • Us j) *
      (∑ j : Fin 2, (coeff j : ℂ) • Us j) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, coeff, Us, pauliX_apply, pauliZ_apply] at h00
  obtain ⟨pairs, hp_pos, hp_len, _, hsig, _, _⟩ :=
    hamiltonian_simulation_lcu coeff hnonneg (by linarith) Us hUs hH
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hsum, one_mul] at hp_len
  exact ⟨hne0, hsq_ne0, ⟨pairs, hp_pos, hp_len, hsig⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 1** (`cor:HamSparse`):
the 2-sparse non-diagonal Hermitian matrix `pauliX` on `Fin 2` with `M = 1`, `t = 1`, `ε = 1/2`. -/
theorem cor1_nondegenerate_witness :
    ∃ (G_sp : EuclideanSpace ℂ ((Fin 2 × Fin 2) × Fin 2))
      (U₁ U₂ : Matrix (((Fin 2 × Fin 2) × Fin 2) × Fin 2) (((Fin 2 × Fin 2) × Fin 2) × Fin 2) ℂ)
      (pairs : List (ℝ × ℝ)),
      ‖G_sp‖ = 1 ∧
      signalOp G_sp (U₂ᴴ * U₁) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • pauliX ∧
      0 < pairs.length ∧
      (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity 2 (1 / 2) + 24 := by
  have hH : pauliX.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, pauliX_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hmax : ∀ j k : Fin 2, ‖pauliX j k‖ ≤ (1 : ℝ) := fun j k => by
    fin_cases j <;> fin_cases k <;> simp [pauliX_apply]
  obtain ⟨G_sp, U₁, U₂, hG, _, _, _, _, hsig, pairs, hp_pos, hp_len, _⟩ :=
    hamiltonian_simulation_sparse (show 0 < 2 by omega) hH zero_lt_one hmax
      (fun _ l => l) (fun _ => Function.injective_id) (fun _ k _ => ⟨k, rfl⟩)
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨G_sp, U₁, U₂, pairs, hG, ?_, hp_pos, ?_⟩
  · simpa using hsig
  · simpa using hp_len

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 3** (`cor:HamPure`):
the Bell state `maxEntangled (Fin 2)` purifying the genuinely mixed rank-2 density matrix
`ρ = (1/2) I₂` (`ρ * ρ ≠ ρ`) at `t = 1`, `ε = 1/2`. -/
theorem cor3_nondegenerate_witness :
    let G := maxEntangled (Fin 2)
    let ρ := partialTraceLeft (pureState G)
    IsDensityMatrix ρ ∧
    ρ * ρ ≠ ρ ∧
    ∃ pairs : List (ℝ × ℝ),
      0 < pairs.length ∧
      (2 * pairs.length : ℝ) ≤ 8 * optQueryComplexity 1 (1 / 2) + 24 := by
  dsimp only
  have hG : ‖maxEntangled (Fin 2)‖ = 1 := norm_maxEntangled
  obtain ⟨hdm, pairs, hp_pos, hp_len, _⟩ :=
    hamiltonian_simulation_purified_density_matrix hG
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hρ_eq : partialTraceLeft (pureState (maxEntangled (Fin 2))) =
      ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa using partialTraceLeft_pureState_maxEntangled (ι := Fin 2)
  have hmixed : partialTraceLeft (pureState (maxEntangled (Fin 2))) *
      partialTraceLeft (pureState (maxEntangled (Fin 2))) ≠
      partialTraceLeft (pureState (maxEntangled (Fin 2))) := by
    rw [hρ_eq]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨hdm, hmixed, pairs, hp_pos, hp_len⟩

end NonDegenerateWitnesses

end Papers.arxiv_1610_06546
