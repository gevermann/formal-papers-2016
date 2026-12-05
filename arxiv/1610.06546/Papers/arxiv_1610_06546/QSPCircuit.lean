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

public import Papers.arxiv_1610_06546.Qubitization
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Phased Iterate Diagonalization and QSP Circuit Action (Section 4.2, Eq. 15–16)

Formalizes the circuit-level backbone of Section 4.2 (`sec:QSP_with_control`) of Guang Hao Low and
Isaac L. Chuang, *"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`):
* Post-selected pure-state trace distance bound (`traceDistance_pureState_normalize_le_norm_sub`).
* Diagonalization of `e^{iΦ} W_φ` inside every qubitization subspace (`Eq:Iterate_Diagonalized`,
  `main.tex:515-523`).
* Exact reduction of `qspStep`, `qspPair`, `qspSeq`, and `qspProject` (`Eq:QSP`, `main.tex:530-535`)
  on any eigenstate of `e^{iΦ} W` to `su2SeqTheta` on the QSP ancilla qubit.

## Main definitions

* `eigenSubspacePlus`, `eigenSubspaceMinus`: eigenvectors `|G_{λ±}⟩ = (|G_λ⟩ ± e^{iφ}|G_λ^⊥⟩)/√2`
  of `e^{iΦ} W_φ` (`main.tex:523`).

## Main results

* `traceDistance_pureState_normalize_le_norm_sub`:
  `traceDistance (pureState (‖v‖⁻¹ • v)) (pureState u) ≤ ‖v - u‖` for unit `u` and nonzero `v`.
* `phasedIterate_diagonalization`: `e^{iΦ} W_φ |G_{λ±}⟩ = e^{i(Φ ∓ arccos λ)} |G_{λ±}⟩`
  (`main.tex:515-523`).
* `qspSeq_mulVec_prodState_of_eigenvector`, `qspProject_qspSeq_of_eigenvector`: eigenstate action
  of `qspSeq W Φ pairs` and `qspProject (qspSeq W Φ pairs)` (`main.tex:530-535`).
-/

public section

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

section PureStateTraceDistance

private theorem kronecker_conjTranspose {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-- For unit vectors `u, v`, `‖⟨u, v⟩‖ ≤ rootFidelity (pureState u) (pureState v)`. -/
private theorem norm_inner_le_rootFidelity_pureState {τ : Type*} [Fintype τ] [DecidableEq τ]
    (u v : EuclideanSpace ℂ τ) :
    ‖inner ℂ u v‖ ≤ rootFidelity (pureState u) (pureState v) := by
  let ψ : EuclideanSpace ℂ (τ × Unit) := prodState u (ket ())
  let φ : EuclideanSpace ℂ (τ × Unit) := prodState v (ket ())
  have hρ : partialTraceRight (pureState ψ) = pureState u := by
    ext i j
    simp [ψ, partialTraceRight_apply, pureState_apply, prodState_apply, ket]
  have hσ : partialTraceRight (pureState φ) = pureState v := by
    ext i j
    simp [φ, partialTraceRight_apply, pureState_apply, prodState_apply, ket]
  have hket1 : ‖(ket () : EuclideanSpace ℂ Unit)‖ = 1 := by
    have hsq : ‖(ket () : EuclideanSpace ℂ Unit)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [ket]
    nlinarith [norm_nonneg (ket () : EuclideanSpace ℂ Unit)]
  by_cases h0 : inner ℂ u v = 0
  · rw [h0, norm_zero]
    have hle := inner_localUnitary_re_le_rootFidelity ψ φ (1 : Matrix Unit Unit ℂ)
      (Submonoid.one_mem _)
    have h1act :
        WithLp.toLp 2 (((1 : Matrix τ τ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ ψ.ofLp) = ψ := by
      ext ⟨i, ⟨⟩⟩
      dsimp only [ψ]
      rw [PiLp.toLp_apply, kronecker_mulVec_prodState, Matrix.one_mulVec, Matrix.one_mulVec]
      simp [prodState_apply]
    rw [hρ, hσ, h1act] at hle
    dsimp only [ψ, φ] at hle
    rw [inner_prodState, h0, zero_mul, Complex.zero_re] at hle
    exact hle
  · set c : ℂ := inner ℂ u v
    set z : ℂ := c / (‖c‖ : ℂ)
    have hnorm_pos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr h0
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    have hz_mul : star z * c = (‖c‖ : ℂ) := by
      dsimp only [z]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm,
        Complex.mul_conj', sq, mul_div_cancel_right₀]
      exact Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ => z
    have hU : U ∈ Matrix.unitaryGroup Unit ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fintype.sum_unique, U, Matrix.of_apply, ↓reduceIte, Complex.star_def]
      rw [Complex.mul_conj', hz_norm, Complex.ofReal_one, one_pow]
    have hact : WithLp.toLp 2 (((1 : Matrix τ τ ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) = z • ψ := by
      ext ⟨i, ⟨⟩⟩
      dsimp only [ψ]
      rw [PiLp.toLp_apply, kronecker_mulVec_prodState, Matrix.one_mulVec]
      dsimp only
      have hUket : (U *ᵥ (ket ()).ofLp) () = z * (ket ()).ofLp () := by
        simp [Matrix.mulVec, dotProduct, U, ket]
      rw [hUket]
      simp only [PiLp.smul_apply, prodState_apply, smul_eq_mul]
      ring
    have hle := inner_localUnitary_re_le_rootFidelity ψ φ U hU
    rw [hρ, hσ, hact, inner_smul_left] at hle
    dsimp only [ψ, φ] at hle
    rw [inner_prodState, inner_self_eq_norm_sq_to_K, hket1] at hle
    simp only [map_one, one_pow, mul_one] at hle
    have hstar_eq : (starRingEnd ℂ) z * inner ℂ u v = (‖c‖ : ℂ) := by
      simpa [Complex.star_def, c] using hz_mul
    rw [hstar_eq, Complex.ofReal_re] at hle
    exact hle

/-- Post-selected pure-state trace distance bound: for any unit vector `u` and any nonzero vector
`v` (with normalized state `v' = ‖v‖⁻¹ • v`),
`traceDistance (pureState v') (pureState u) ≤ ‖v - u‖`. -/
theorem traceDistance_pureState_normalize_le_norm_sub {τ : Type*} [Fintype τ] [DecidableEq τ]
    {u v : EuclideanSpace ℂ τ} (hu : ‖u‖ = 1) (hv : v ≠ 0) :
    traceDistance (pureState (((‖v‖⁻¹ : ℝ) : ℂ) • v)) (pureState u) ≤ ‖v - u‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let v' : EuclideanSpace ℂ τ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hv'_norm : ‖v'‖ = 1 := by
    dsimp only [v']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have htd := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hv'_norm) (isDensityMatrix_pureState hu)
  have hfid : ‖inner ℂ v' u‖ ≤ rootFidelity (pureState v') (pureState u) :=
    norm_inner_le_rootFidelity_pureState v' u
  have hsq_fid : ‖inner ℂ v' u‖ ^ 2 ≤ rootFidelity (pureState v') (pureState u) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (inner ℂ v' u)]) hfid
  have hle_sqrt : traceDistance (pureState v') (pureState u) ≤
      Real.sqrt (1 - ‖inner ℂ v' u‖ ^ 2) :=
    htd.trans (Real.sqrt_le_sqrt (by linarith))
  refine hle_sqrt.trans ?_
  rw [Real.sqrt_le_left (norm_nonneg _)]
  set z : ℂ := inner ℂ u v
  let w : EuclideanSpace ℂ τ := v - z • u
  have huw : inner ℂ u w = 0 := by
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp [z]
  have hv_sq : ‖v‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
    have hsplit : v = z • u + w := by dsimp only [w]; abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ), inner_smul_left, huw, mul_zero,
      RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero, norm_smul, hu, mul_one]
  have hdiff_sq : ‖v - u‖ ^ 2 = ‖z - 1‖ ^ 2 + ‖w‖ ^ 2 := by
    have hsplit : v - u = (z - 1) • u + w := by
      dsimp only [w]; rw [sub_smul, one_smul]; abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ), inner_smul_left, huw, mul_zero,
      RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero, norm_smul, hu, mul_one]
  have hv'_inner : ‖inner ℂ v' u‖ = ‖z‖ / ‖v‖ := by
    dsimp only [v']
    rw [inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), ← inner_conj_symm,
      RCLike.norm_conj, div_eq_inv_mul]
  have h1sub : 1 - ‖inner ℂ v' u‖ ^ 2 = ‖w‖ ^ 2 / ‖v‖ ^ 2 := by
    rw [hv'_inner, div_pow, one_sub_div (pow_ne_zero 2 hv_pos.ne'), hv_sq]
    ring
  rw [h1sub, div_le_iff₀ (sq_pos_of_pos hv_pos)]
  have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz1_sq : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  rw [hv_sq, hdiff_sq, hz_sq, hz1_sq]
  have hr : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have key : (z.re ^ 2 + z.im ^ 2 + ‖w‖ ^ 2) * ((z.re - 1) ^ 2 + z.im ^ 2 + ‖w‖ ^ 2) - ‖w‖ ^ 2 =
      (z.re * (1 - z.re) - ‖w‖ ^ 2) ^ 2 +
        z.im ^ 2 * (z.re ^ 2 + (1 - z.re) ^ 2 + 2 * ‖w‖ ^ 2) + z.im ^ 4 := by
    ring
  nlinarith [sq_nonneg (z.re * (1 - z.re) - ‖w‖ ^ 2), sq_nonneg z.im,
    sq_nonneg z.re, sq_nonneg (1 - z.re), sq_nonneg (z.im ^ 2)]

end PureStateTraceDistance

section IterateDiagonalization

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]

/-- The `+` eigenvector `|G_{λ+}⟩ = (|G_λ⟩ + e^{iφ}|G_λ^⊥⟩)/√2` of `e^{iΦ} W_φ`
(`arXiv:1610.06546`, Sec. 4.2, `main.tex:523`). -/
noncomputable def eigenSubspacePlus (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (φ : ℝ) (j : σ) : EuclideanSpace ℂ (α × σ) :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
    (eigenSubspaceVec G hH j + Complex.exp (Complex.I * φ) • eigenSubspacePerp G S U hH j)

/-- The `-` eigenvector `|G_{λ-}⟩ = (|G_λ⟩ - e^{iφ}|G_λ^⊥⟩)/√2` of `e^{iΦ} W_φ`
(`arXiv:1610.06546`, Sec. 4.2, `main.tex:523`). -/
noncomputable def eigenSubspaceMinus (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (φ : ℝ) (j : σ) : EuclideanSpace ℂ (α × σ) :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
    (eigenSubspaceVec G hH j - Complex.exp (Complex.I * φ) • eigenSubspacePerp G S U hH j)

/-- Formula for `eigenSubspacePlus`. -/
theorem eigenSubspacePlus_eq (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (φ : ℝ) (j : σ) :
    eigenSubspacePlus G S U hH φ j =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        (eigenSubspaceVec G hH j + Complex.exp (Complex.I * φ) • eigenSubspacePerp G S U hH j) := by
  rfl

/-- Formula for `eigenSubspaceMinus`. -/
theorem eigenSubspaceMinus_eq (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (φ : ℝ) (j : σ) :
    eigenSubspaceMinus G S U hH φ j =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        (eigenSubspaceVec G hH j - Complex.exp (Complex.I * φ) • eigenSubspacePerp G S U hH j) := by
  rfl

/-- Expansion `|G_λ⟩ = (|G_{λ+}⟩ + |G_{λ-}⟩) / √2`. -/
theorem eigenSubspaceVec_eq_add_plus_minus (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (φ : ℝ) (j : σ) :
    eigenSubspaceVec G hH j =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        (eigenSubspacePlus G S U hH φ j + eigenSubspaceMinus G S U hH φ j) := by
  unfold eigenSubspacePlus eigenSubspaceMinus
  rw [← smul_add, smul_smul]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hs2]
  ext p
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Pairwise orthogonality of `eigenSubspaceVec` and `eigenSubspacePerp` across distinct
eigenstates `j ≠ k`. -/
theorem eigenSubspace_inner_relations
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (hSU : signalOp G (S * U) = H) (j k : σ) :
    inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) = (if j = k then 1 else 0) ∧
    inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerp G S U hH k) = 0 ∧
    (|hH.eigenvalues j| < 1 → |hH.eigenvalues k| < 1 →
      inner ℂ (eigenSubspacePerp G S U hH j) (eigenSubspacePerp G S U hH k) =
        (if j = k then 1 else 0)) := by
  have hGinner : inner ℂ G G = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hG]; simp
  have h1 : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) =
      if j = k then 1 else 0 := by
    rw [eigenSubspaceVec_eq, eigenSubspaceVec_eq, inner_prodState, hGinner, one_mul]
    by_cases hjk : j = k
    · subst hjk
      simp [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 j]
    · simp only [hjk, ↓reduceIte, hH.eigenvectorBasis.orthonormal.2 hjk]
  have hSU_inner : ∀ a b : σ,
      inner ℂ (eigenSubspaceVec G hH a)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH b)) =
        if a = b then (hH.eigenvalues b : ℂ) else 0 := fun a b => by
    rw [eigenSubspaceVec_eq, eigenSubspaceVec_eq, ← inner_signalOp, hSU]
    have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis b) =
        (hH.eigenvalues b : ℂ) • hH.eigenvectorBasis b := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis b, PiLp.smul_apply,
        Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hv, inner_smul_right]
    by_cases hab : a = b
    · subst hab
      simp [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 a]
    · simp only [hab, ↓reduceIte, hH.eigenvectorBasis.orthonormal.2 hab, mul_zero]
  have h2_raw : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerpRaw G S U hH k) = 0 := by
    rw [eigenSubspacePerpRaw_eq, inner_sub_right, inner_smul_right, hSU_inner, h1]
    split_ifs <;> ring
  have h2 : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerp G S U hH k) = 0 := by
    rw [eigenSubspacePerp_eq, inner_smul_right, h2_raw, mul_zero]
  refine ⟨h1, h2, fun hj hk => ?_⟩
  have hSU_unit : S * U ∈ Matrix.unitaryGroup (α × σ) ℂ := Submonoid.mul_mem _ hS hU
  have hSU_pres : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH k)) =
      inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, toEuclideanCLM_adjoint,
      ← mul_apply_eq_comp, ← map_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hSU_unit, map_one, one_apply_eq_self]
  have hSU_inner_rev :
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j))
        (eigenSubspaceVec G hH k) =
        if k = j then (hH.eigenvalues j : ℂ) else 0 := by
    rw [← inner_conj_symm, hSU_inner]
    split_ifs <;> simp
  have hraw : inner ℂ (eigenSubspacePerpRaw G S U hH j) (eigenSubspacePerpRaw G S U hH k) =
      if j = k then ((1 - hH.eigenvalues j ^ 2 : ℝ) : ℂ) else 0 := by
    rw [eigenSubspacePerpRaw_eq, eigenSubspacePerpRaw_eq, inner_sub_left, inner_sub_right,
      inner_sub_right, hSU_pres, h1, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, h1, hSU_inner, hSU_inner_rev]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Complex.conj_ofReal]
      push_cast; ring
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  rw [eigenSubspacePerp_eq, eigenSubspacePerp_eq, inner_smul_left, inner_smul_right, hraw]
  by_cases hjk : j = k
  · subst hjk
    have hpos : 0 < 1 - hH.eigenvalues j ^ 2 := by
      have habs := abs_lt.mp hj
      nlinarith
    simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
    have hsqrt_ne : (Real.sqrt (1 - hH.eigenvalues j ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Real.sqrt (1 - hH.eigenvalues j ^ 2) : ℂ) *
        (Real.sqrt (1 - hH.eigenvalues j ^ 2) : ℂ) = ((1 - hH.eigenvalues j ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (by
      rw [← hsq]; exact mul_ne_zero hsqrt_ne hsqrt_ne)]
  · simp [hjk]

/-- **Diagonalization of `e^{iΦ} W_φ`** (`arXiv:1610.06546`, Sec. 4.2, `Eq:Iterate_Diagonalized`,
`main.tex:515-523`): inside every qubitization subspace `H_λ`, `|G_{λ+}⟩` and `|G_{λ-}⟩` are
orthonormal eigenvectors of `e^{iΦ} W_φ` with eigenvalues `e^{i(Φ - arccos λ)}` and
`e^{i(Φ + arccos λ)}` respectively (when `|λ| < 1`), and when `|λ| = 1`, `|G_λ⟩` is a unit
eigenvector with eigenvalue `e^{i(Φ - arccos λ)} = e^{i(Φ + arccos λ)}`. -/
theorem phasedIterate_diagonalization
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1)
    (hSU : signalOp G (S * U) = H) (hSU2 : signalOp G (S * U * (S * U)) = 1)
    (Φ φ : ℝ) (j : σ) :
    let lam := hH.eigenvalues j
    let θ := Real.arccos lam
    let Wφ := phasedIterate G (walkIterate G S U) φ
    let UΦ := Complex.exp (Complex.I * Φ) • Wφ
    (|lam| < 1 →
      ‖eigenSubspacePlus G S U hH φ j‖ = 1 ∧
      ‖eigenSubspaceMinus G S U hH φ j‖ = 1 ∧
      inner ℂ (eigenSubspacePlus G S U hH φ j) (eigenSubspaceMinus G S U hH φ j) = 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) UΦ (eigenSubspacePlus G S U hH φ j) =
        Complex.exp (Complex.I * (Φ - θ)) • eigenSubspacePlus G S U hH φ j ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) UΦ (eigenSubspaceMinus G S U hH φ j) =
        Complex.exp (Complex.I * (Φ + θ)) • eigenSubspaceMinus G S U hH φ j) ∧
    (¬ |lam| < 1 →
      Matrix.toEuclideanCLM (𝕜 := ℂ) UΦ (eigenSubspaceVec G hH j) =
        Complex.exp (Complex.I * (Φ - θ)) • eigenSubspaceVec G hH j ∧
      Complex.exp (Complex.I * (Φ - θ)) = Complex.exp (Complex.I * (Φ + θ))) := by
  dsimp only
  set lam := hH.eigenvalues j
  set θ := Real.arccos lam
  set Wφ := phasedIterate G (walkIterate G S U) φ
  set UΦ := Complex.exp (Complex.I * Φ) • Wφ
  have hlam_abs : |lam| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
  have hlam_Icc : lam ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hlam_abs
  have hcos : Real.cos θ = lam := Real.cos_arccos hlam_Icc.1 hlam_Icc.2
  have hsin : Real.sin θ = Real.sqrt (1 - lam ^ 2) := Real.sin_arccos lam
  have hexp_neg : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (lam : ℂ) - Complex.I * (Real.sqrt (1 - lam ^ 2) : ℂ) := by
    have h1 : -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I := by ring
    rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos, hsin]
    ring
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (lam : ℂ) + Complex.I * (Real.sqrt (1 - lam ^ 2) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin]
    ring
  have hact := (phased_iterate_block_form hG hS hU hH hH_norm hSU hSU2 φ).1 j
  dsimp only at hact
  have hrel := eigenSubspace_inner_relations hG hS hU hH hSU j j
  have heφ_mul : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have heφ_conj : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor
  · intro hlt
    have hperp1 : inner ℂ (eigenSubspacePerp G S U hH j) (eigenSubspacePerp G S U hH j) = 1 := by
      simpa using hrel.2.2 hlt hlt
    have hvec1 : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH j) = 1 := by
      simpa using hrel.1
    have hvp0 : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerp G S U hH j) = 0 := hrel.2.1
    have hpv0 : inner ℂ (eigenSubspacePerp G S U hH j) (eigenSubspaceVec G hH j) = 0 := by
      rw [← inner_conj_symm, hvp0, map_zero]
    have hplus_norm : ‖eigenSubspacePlus G S U hH φ j‖ = 1 := by
      have hsq : inner ℂ (eigenSubspacePlus G S U hH φ j)
          (eigenSubspacePlus G S U hH φ j) = 1 := by
        unfold eigenSubspacePlus
        rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
          hvec1, hvp0, hpv0, hperp1, map_inv₀, Complex.conj_ofReal, heφ_conj]
        simp only [mul_zero, add_zero, zero_add, mul_one]
        linear_combination 2 * hs2 +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * heφ_mul
      have hsq' : ‖eigenSubspacePlus G S U hH φ j‖ ^ 2 = 1 :=
        Complex.ofReal_injective (by simpa [inner_self_eq_norm_sq_to_K] using hsq)
      nlinarith [norm_nonneg (eigenSubspacePlus G S U hH φ j)]
    have hminus_norm : ‖eigenSubspaceMinus G S U hH φ j‖ = 1 := by
      have hsq : inner ℂ (eigenSubspaceMinus G S U hH φ j)
          (eigenSubspaceMinus G S U hH φ j) = 1 := by
        unfold eigenSubspaceMinus
        rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
          hvec1, hvp0, hpv0, hperp1, map_inv₀, Complex.conj_ofReal, heφ_conj]
        simp only [mul_zero, sub_zero, zero_sub, mul_one]
        linear_combination 2 * hs2 +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * heφ_mul
      have hsq' : ‖eigenSubspaceMinus G S U hH φ j‖ ^ 2 = 1 :=
        Complex.ofReal_injective (by simpa [inner_self_eq_norm_sq_to_K] using hsq)
      nlinarith [norm_nonneg (eigenSubspaceMinus G S U hH φ j)]
    have horth : inner ℂ (eigenSubspacePlus G S U hH φ j)
        (eigenSubspaceMinus G S U hH φ j) = 0 := by
      unfold eigenSubspacePlus eigenSubspaceMinus
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        hvec1, hvp0, hpv0, hperp1, map_inv₀, Complex.conj_ofReal, heφ_conj]
      simp only [mul_zero, sub_zero, zero_sub, mul_one]
      linear_combination -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * heφ_mul
    have hWplus : Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspacePlus G S U hH φ j) =
        Complex.exp (-(Complex.I * (θ : ℂ))) • eigenSubspacePlus G S U hH φ j := by
      unfold eigenSubspacePlus
      rw [map_smul, map_add, map_smul, hact.1, hact.2 hlt, hexp_neg]
      ext p
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, neg_mul]
      linear_combination -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I *
        (Real.sqrt (1 - lam ^ 2) : ℂ) * (eigenSubspaceVec G hH j).ofLp p) * heφ_mul
    have hWminus : Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspaceMinus G S U hH φ j) =
        Complex.exp (Complex.I * (θ : ℂ)) • eigenSubspaceMinus G S U hH φ j := by
      unfold eigenSubspaceMinus
      rw [map_smul, map_sub, map_smul, hact.1, hact.2 hlt, hexp_pos]
      ext p
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, neg_mul]
      linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I *
        (Real.sqrt (1 - lam ^ 2) : ℂ) * (eigenSubspaceVec G hH j).ofLp p) * heφ_mul
    refine ⟨hplus_norm, hminus_norm, horth, ?_, ?_⟩
    · dsimp only [UΦ]
      rw [map_smul, smul_apply, hWplus, smul_smul, ← Complex.exp_add]
      congr 2; ring
    · dsimp only [UΦ]
      rw [map_smul, smul_apply, hWminus, smul_smul, ← Complex.exp_add]
      congr 2; ring
  · intro hnlt
    have habs1 : |lam| = 1 := le_antisymm hlam_abs (not_lt.mp hnlt)
    have hlam2 : lam ^ 2 = 1 := by rw [← sq_abs, habs1, one_pow]
    have hg0 : Real.sqrt (1 - lam ^ 2) = 0 := by simp [hlam2]
    have hWvec : Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspaceVec G hH j) =
        (lam : ℂ) • eigenSubspaceVec G hH j := by
      rw [hact.1]
      change ((lam : ℂ) • eigenSubspaceVec G hH j +
        (-Complex.I * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sqrt (1 - lam ^ 2) : ℂ)) •
          eigenSubspacePerp G S U hH j) = _
      rw [hg0]
      simp
    have hlam_eq_neg : (lam : ℂ) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
      rw [hexp_neg, hg0]; simp
    have hlam_eq_pos : (lam : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [hexp_pos, hg0]; simp
    constructor
    · dsimp only [UΦ]
      rw [map_smul, smul_apply, hWvec, hlam_eq_neg, smul_smul, ← Complex.exp_add]
      congr 2; ring
    · rw [mul_sub, mul_add, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
        ← hlam_eq_neg, ← hlam_eq_pos]

end IterateDiagonalization

section QSPCircuitAction

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Local 2×2 action of `qspCtrl` on an eigenstate of `e^{iΦ} W` with eigenphase `θ`:
`pureState ketPlus + e^{iθ} • pureState ketMinus = e^{iθ/2} • su2RotTheta 0 θ`. -/
private theorem qspCtrl_block_eq (θ : ℝ) :
    pureState ketPlus + Complex.exp (Complex.I * θ) • pureState ketMinus =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • su2RotTheta 0 θ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  have hexp_split : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1_eq : (1 : ℂ) = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; simp
  have hp_exp : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm_exp : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [show -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = (-((θ / 2 : ℝ) : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  have hcos : (Real.cos (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2 := by
    rw [hp_exp, hm_exp]; ring
  have hsin : Complex.I * (Real.sin (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2 := by
    rw [hp_exp, hm_exp]; ring
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, pureState_apply, ketPlus_apply, ketMinus_apply,
    su2RotTheta_eq, Matrix.sub_apply, Matrix.one_apply, pauliPhi_apply, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self,
      and_false, false_and, star_neg, hstar, mul_one, mul_zero, sub_zero, zero_sub, mul_neg,
      neg_mul, neg_neg]
  · linear_combination (1 + Complex.exp (Complex.I * (θ : ℂ))) * hs2 +
      (2⁻¹ : ℂ) * h1_eq + (2⁻¹ : ℂ) * hexp_split -
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * hcos
  · linear_combination (1 - Complex.exp (Complex.I * (θ : ℂ))) * hs2 +
      (2⁻¹ : ℂ) * h1_eq - (2⁻¹ : ℂ) * hexp_split +
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * hsin
  · linear_combination (1 - Complex.exp (Complex.I * (θ : ℂ))) * hs2 +
      (2⁻¹ : ℂ) * h1_eq - (2⁻¹ : ℂ) * hexp_split +
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * hsin
  · linear_combination (1 + Complex.exp (Complex.I * (θ : ℂ))) * hs2 +
      (2⁻¹ : ℂ) * h1_eq + (2⁻¹ : ℂ) * hexp_split -
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * hcos

/-- Conjugating `su2RotTheta 0 θ` by `qspZRot φ` yields `su2RotTheta φ θ`. -/
private theorem qspZRot_conj_su2RotTheta (φ θ : ℝ) :
    qspZRot φ * su2RotTheta 0 θ * qspZRot (-φ) = su2RotTheta φ θ := by
  have he0 : Complex.exp (-Complex.I * (φ : ℂ) / 2) *
      Complex.exp (-Complex.I * (-(φ : ℂ)) / 2) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (φ : ℂ) / 2 + -Complex.I * -(φ : ℂ) / 2 = 0 by ring,
      Complex.exp_zero]
  have he1 : Complex.exp (Complex.I * (φ : ℂ) / 2) *
      Complex.exp (Complex.I * (-(φ : ℂ)) / 2) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (φ : ℂ) / 2 + Complex.I * -(φ : ℂ) / 2 = 0 by ring,
      Complex.exp_zero]
  have hem : Complex.exp (-Complex.I * (φ : ℂ) / 2) *
      Complex.exp (Complex.I * (-(φ : ℂ)) / 2) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hep : Complex.exp (Complex.I * (φ : ℂ) / 2) *
      Complex.exp (-Complex.I * (-(φ : ℂ)) / 2) = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  ext i j
  simp only [Matrix.mul_apply, qspZRot_eq, Matrix.diagonal_apply, su2RotTheta_eq,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliPhi_apply, Fin.sum_univ_two,
    smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, Complex.exp_zero]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self,
      and_false, false_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  · linear_combination (Real.cos (θ / 2) : ℂ) * he0
  · linear_combination -(Complex.I * (Real.sin (θ / 2) : ℂ)) * hem
  · linear_combination -(Complex.I * (Real.sin (θ / 2) : ℂ)) * hep
  · linear_combination (Real.cos (θ / 2) : ℂ) * he1

/-- `(su2RotTheta (φ + π) θ)ᴴ = su2RotTheta φ θ`. -/
private theorem su2RotTheta_add_pi_conjTranspose (φ θ : ℝ) :
    (su2RotTheta (φ + Real.pi) θ)ᴴ = su2RotTheta φ θ := by
  rw [su2RotTheta_eq, pauliPhi_add_pi, smul_neg, sub_neg_eq_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (pauliPhi_isHermitian φ).eq]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
    ← sub_eq_add_neg, su2RotTheta_eq]

/-- `(qspZRot φ)ᴴ = qspZRot (-φ)`. -/
private theorem qspZRot_conjTranspose (φ : ℝ) : (qspZRot φ)ᴴ = qspZRot (-φ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, qspZRot_eq, Matrix.diagonal_apply, Complex.star_def]
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj, map_ofNat]

/-- Action of `qspStep W Φ φ` on `prodState u v` when `(e^{iΦ} • W) v = e^{iθ} • v`. -/
theorem qspStep_mulVec_prodState_of_eigenvector (W : Matrix τ τ ℂ) (Φ φ θ : ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) (v : EuclideanSpace ℂ τ)
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) v =
      Complex.exp (Complex.I * θ) • v) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (qspStep W Φ φ) (prodState u v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • su2RotTheta φ θ) u) v := by
  have hv_mulVec : (Complex.exp (Complex.I * Φ) • W) *ᵥ v.ofLp =
      Complex.exp (Complex.I * θ) • v.ofLp := by
    ext k
    have h := congr_arg (fun w : EuclideanSpace ℂ τ => w.ofLp k) hv
    simpa only [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, Pi.smul_apply] using h
  rw [qspStep_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-φ) ⊗ₖ (1 : Matrix τ τ ℂ)) (prodState u v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-φ)) u) v := by
    ext ⟨i, k⟩
    simp [Matrix.ofLp_toEuclideanCLM, kronecker_mulVec_prodState, prodState_apply]
  have h2 : ∀ w : EuclideanSpace ℂ (Fin 2),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot φ ⊗ₖ (1 : Matrix τ τ ℂ)) (prodState w v) =
        prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot φ) w) v := fun w => by
    ext ⟨i, k⟩
    simp [Matrix.ofLp_toEuclideanCLM, kronecker_mulVec_prodState, prodState_apply]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot φ ⊗ₖ (1 : Matrix τ τ ℂ))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspCtrl W Φ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-φ) ⊗ₖ (1 : Matrix τ τ ℂ)) (prodState u v))) = _
  rw [h1]
  have hctrl' : Matrix.toEuclideanCLM (𝕜 := ℂ) (qspCtrl W Φ)
      (prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-φ)) u) v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • su2RotTheta 0 θ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-φ)) u)) v := by
    rw [← qspCtrl_block_eq]
    ext ⟨i, k⟩
    simp only [Matrix.ofLp_toEuclideanCLM, qspCtrl_eq, Matrix.add_mulVec,
      kronecker_mulVec_prodState, Matrix.one_mulVec, hv_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, prodState_apply, Matrix.smul_mulVec]
    ring
  rw [hctrl', h2]
  congr 1
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    mul_smul_comm, smul_mul_assoc, qspZRot_conj_su2RotTheta]

/-- Action of `(qspStep W Φ (φ + π))ᴴ` on `prodState u v` when `W` is unitary and
`(e^{iΦ} • W) v = e^{iθ} • v`. -/
theorem qspStep_conjTranspose_mulVec_prodState_of_eigenvector
    {W : Matrix τ τ ℂ} (hW : W ∈ Matrix.unitaryGroup τ ℂ) (Φ φ θ : ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) (v : EuclideanSpace ℂ τ)
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) v =
      Complex.exp (Complex.I * θ) • v) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (qspStep W Φ (φ + Real.pi))ᴴ (prodState u v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • su2RotTheta φ θ) u) v := by
  have hU_unit : Complex.exp (Complex.I * Φ) • W ∈ Matrix.unitaryGroup τ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, ← Complex.exp_conj]
    have h1 : Complex.exp (Complex.I * (Φ : ℂ)) *
        Complex.exp ((starRingEnd ℂ) (Complex.I * (Φ : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [h1, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp hW
  have hv_adj : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W)ᴴ v =
      Complex.exp (-(Complex.I * θ)) • v := by
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W)ᴴ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp hU_unit, map_one, one_apply_eq_self]
    rw [hv, map_smul] at hmul
    have := congr_arg (fun w => Complex.exp (-(Complex.I * (θ : ℂ))) • w) hmul
    rw [smul_smul, ← Complex.exp_add] at this
    simpa using this
  have hstep_adj : (qspStep W Φ (φ + Real.pi))ᴴ =
      (qspZRot (φ + Real.pi) ⊗ₖ (1 : Matrix τ τ ℂ)) *
        (pureState ketPlus ⊗ₖ (1 : Matrix τ τ ℂ) +
          pureState ketMinus ⊗ₖ (Complex.exp (Complex.I * Φ) • W)ᴴ) *
        (qspZRot (-(φ + Real.pi)) ⊗ₖ (1 : Matrix τ τ ℂ)) := by
    rw [qspStep_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      kronecker_conjTranspose, kronecker_conjTranspose, Matrix.conjTranspose_one,
      qspZRot_conjTranspose, qspZRot_conjTranspose, neg_neg, qspCtrl_eq,
      Matrix.conjTranspose_add, kronecker_conjTranspose, kronecker_conjTranspose,
      Matrix.conjTranspose_one, (posSemidef_pureState ketPlus).isHermitian.eq,
      (posSemidef_pureState ketMinus).isHermitian.eq]
  have hv_adj_mulVec : (Complex.exp (Complex.I * Φ) • W)ᴴ *ᵥ v.ofLp =
      Complex.exp (-(Complex.I * θ)) • v.ofLp := by
    ext k
    have h := congr_arg (fun w : EuclideanSpace ℂ τ => w.ofLp k) hv_adj
    simpa only [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, Pi.smul_apply] using h
  have hblock_adj :
      pureState ketPlus + Complex.exp (-(Complex.I * θ)) • pureState ketMinus =
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • (su2RotTheta 0 θ)ᴴ := by
    have h := congr_arg Matrix.conjTranspose (qspCtrl_block_eq θ)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (posSemidef_pureState ketPlus).isHermitian.eq,
      (posSemidef_pureState ketMinus).isHermitian.eq] at h
    have hc1 : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have hc2 : star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [map_ofNat]
    rw [hc1, hc2] at h
    exact h
  rw [hstep_adj, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-(φ + Real.pi)) ⊗ₖ (1 : Matrix τ τ ℂ))
      (prodState u v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-(φ + Real.pi))) u) v := by
    ext ⟨i, k⟩
    simp [Matrix.ofLp_toEuclideanCLM, kronecker_mulVec_prodState, prodState_apply]
  have h2 : ∀ w : EuclideanSpace ℂ (Fin 2),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (φ + Real.pi) ⊗ₖ (1 : Matrix τ τ ℂ))
        (prodState w v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (φ + Real.pi)) w) v := fun w => by
    ext ⟨i, k⟩
    simp [Matrix.ofLp_toEuclideanCLM, kronecker_mulVec_prodState, prodState_apply]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (φ + Real.pi) ⊗ₖ (1 : Matrix τ τ ℂ))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) _
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-(φ + Real.pi)) ⊗ₖ (1 : Matrix τ τ ℂ))
        (prodState u v))) = _
  rw [h1]
  have hmid : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (pureState ketPlus ⊗ₖ (1 : Matrix τ τ ℂ) +
        pureState ketMinus ⊗ₖ (Complex.exp (Complex.I * Φ) • W)ᴴ)
      (prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-(φ + Real.pi))) u) v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • (su2RotTheta 0 θ)ᴴ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspZRot (-(φ + Real.pi))) u)) v := by
    rw [← hblock_adj]
    ext ⟨i, k⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.add_mulVec, kronecker_mulVec_prodState,
      Matrix.one_mulVec, hv_adj_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      prodState_apply, Matrix.smul_mulVec]
    ring
  rw [hmid, h2]
  congr 1
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    mul_smul_comm, smul_mul_assoc]
  have hconj_eq : qspZRot (φ + Real.pi) * (su2RotTheta 0 θ)ᴴ * qspZRot (-(φ + Real.pi)) =
      su2RotTheta φ θ := by
    have h := congr_arg Matrix.conjTranspose (qspZRot_conj_su2RotTheta (φ + Real.pi) θ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      qspZRot_conjTranspose, qspZRot_conjTranspose, neg_neg,
      su2RotTheta_add_pi_conjTranspose] at h
    exact h
  rw [hconj_eq]

/-- Action of a single QSP pair `qspPair W Φ φ₁ φ₂` on `prodState u v` for an eigenstate `v` of
`e^{iΦ} W` with eigenphase `θ`: the global phases `e^{±iθ/2}` cancel exactly. -/
theorem qspPair_mulVec_prodState_of_eigenvector
    {W : Matrix τ τ ℂ} (hW : W ∈ Matrix.unitaryGroup τ ℂ) (Φ φ₁ φ₂ θ : ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) (v : EuclideanSpace ℂ τ)
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) v =
      Complex.exp (Complex.I * θ) • v) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (qspPair W Φ φ₁ φ₂) (prodState u v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2RotTheta φ₂ θ * su2RotTheta φ₁ θ) u) v := by
  rw [qspPair_eq, map_mul, mul_apply_eq_comp]
  rw [qspStep_mulVec_prodState_of_eigenvector W Φ φ₁ θ u v hv,
    qspStep_conjTranspose_mulVec_prodState_of_eigenvector hW Φ φ₂ θ _ v hv]
  congr 1
  rw [← mul_apply_eq_comp, ← map_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
  simp

/-- Action of the full QSP circuit `qspSeq W Φ pairs` on `prodState u v` for an eigenstate `v` of
`e^{iΦ} W` with eigenphase `θ` (`arXiv:1610.06546`, Sec. 4.2, Eq. 16). -/
theorem qspSeq_mulVec_prodState_of_eigenvector
    {W : Matrix τ τ ℂ} (hW : W ∈ Matrix.unitaryGroup τ ℂ) (Φ θ : ℝ)
    (pairs : List (ℝ × ℝ)) (u : EuclideanSpace ℂ (Fin 2)) (v : EuclideanSpace ℂ τ)
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) v =
      Complex.exp (Complex.I * θ) • v) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (qspSeq W Φ pairs) (prodState u v) =
      prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) θ) u) v := by
  induction pairs generalizing u with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨φ₁, φ₂⟩
    rw [qspSeq_cons, map_mul, mul_apply_eq_comp]
    rw [qspPair_mulVec_prodState_of_eigenvector hW Φ φ₁ φ₂ θ u v hv, ih]
    congr 1
    rw [← mul_apply_eq_comp, ← map_mul]
    simp [Matrix.mul_assoc]

/-- Projected QSP operator `qspProject (qspSeq W Φ pairs)` acts on any eigenstate `v` of
`e^{iΦ} W` with eigenphase `θ` as scalar multiplication by
`⟨+| su2SeqTheta (flattenPairs pairs) θ |+⟩`. -/
theorem qspProject_qspSeq_of_eigenvector
    {W : Matrix τ τ ℂ} (hW : W ∈ Matrix.unitaryGroup τ ℂ) (Φ θ : ℝ)
    (pairs : List (ℝ × ℝ)) (v : EuclideanSpace ℂ τ)
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) v =
      Complex.exp (Complex.I * θ) • v) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (qspProject (qspSeq W Φ pairs)) v =
      (inner ℂ ketPlus
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) θ) ketPlus)) • v := by
  set u : EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) θ) ketPlus
  have h1 : prodState ketPlus
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (qspProject (qspSeq W Φ pairs)) v) =
      prodState ketPlus ((inner ℂ ketPlus u) • v) := by
    rw [qspProject_eq, ← signalProj_mulVec_apply_prodState,
      qspSeq_mulVec_prodState_of_eigenvector hW Φ θ pairs ketPlus v hv]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj τ ketPlus) (prodState u v) = _
    ext ⟨i, k⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, signalProj_apply,
      prodState_apply, PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 2, ∑ b : τ,
        ketPlus.ofLp i * star (ketPlus.ofLp a) * (if k = b then (1 : ℂ) else 0) *
          (u.ofLp a * v.ofLp b) =
        ketPlus.ofLp i * star (ketPlus.ofLp a) * u.ofLp a * v.ofLp k := fun a => by
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro h; exfalso; exact h (Finset.mem_univ k)
    simp_rw [hinner]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply]; ring
  have hne : ketPlus.ofLp (0 : Fin 2) ≠ 0 := by
    rw [ketPlus_apply]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  ext k
  have hk := congr_arg (fun w : EuclideanSpace ℂ (Fin 2 × τ) => w.ofLp (0, k)) h1
  simp only [prodState_apply] at hk
  exact mul_left_cancel₀ hne hk

end QSPCircuitAction

end Papers.arxiv_1610_06546
