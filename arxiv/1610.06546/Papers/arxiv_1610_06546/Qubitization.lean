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

public import Papers.arxiv_1610_06546.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Qubitization, LCU, and Phased Iterates

Formalizes Section 3 (`Sec:Qubitization`, Theorems 2 and 3, Section 3.1 LCU) and Section 4 Lemma 1
(`Cor:PhasedIterate`) of Guang Hao Low and Isaac L. Chuang,
*"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`).

## Main results

* `hermitian_qubitization_iff` (`Thm:Subspace`, `main.tex:386-403`): necessary and sufficient
  conditions `⟨G|SU|G⟩ = H` and `⟨G|(SU)²|G⟩ = I` for `W = (2|G⟩⟨G| - I) S U` to have an `SU(2)`
  invariant subspace `H_λ = span{|G_λ⟩, |G_λ^⊥⟩}` for every eigenstate of Hermitian `H`.
* `signalOp_walkIterate_pow` (`main.tex:331, 450`): powers of the qubitization iterate realize
  Chebyshev polynomials `⟨G | W^L | G⟩ = T_L[H]`.
* `exists_hermitian_qubitization` (`Thm.Existence_of_S`, `main.tex:408-420`): explicit `(m+1)`-qubit
  construction querying controlled-`U` and controlled-`Uᴴ` once to qubitize `H = (C + Cᴴ)/2`.
* `lcu_block_encoding` (`Sec:LCU`, `main.tex:423-440`): LCU state preparation and selector unitary
  encoding `H / α`.
* `phased_iterate_block_form` (`Cor:PhasedIterate`, `main.tex:464-477`): block action of `Z_φ` and
  the phased iterate `W_φ = Z_{φ - π/2} W Z_{-φ + π/2}` (with
  `literal_phaseReflection_counterexample` witnessing the sign discrepancy at `main.tex:466`).
-/

public section

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

private lemma eq_of_prodState_eq_left {α σ : Type*} [Fintype α]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) {v w : EuclideanSpace ℂ σ}
    (h : prodState G v = prodState G w) : v = w := by
  have hGne : ∃ a : α, G.ofLp a ≠ 0 := by
    by_contra h0
    push Not at h0
    have hG0 : G = 0 := by ext a; exact h0 a
    rw [hG0, norm_zero] at hG
    norm_num at hG
  obtain ⟨a, ha⟩ := hGne
  ext i
  have hpi := congr_arg (fun x : EuclideanSpace ℂ (α × σ) => x.ofLp (a, i)) h
  simp only [prodState_apply] at hpi
  exact mul_left_cancel₀ ha hpi

section QubitizationConditions

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]

/-- If a unitary `V` satisfies `⟨G | V | G⟩ = 1` for a unit vector `G`, then `V` fixes `|G⟩ ⊗ |ψ⟩`
for every system state `ψ`. -/
theorem unitary_mulVec_prodState_eq_of_signalOp_eq_one
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {V : Matrix (α × σ) (α × σ) ℂ} (hV : V ∈ Matrix.unitaryGroup (α × σ) ℂ)
    (h1 : signalOp G V = 1) (ψ : EuclideanSpace ℂ σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) V (prodState G ψ) = prodState G ψ := by
  set x := prodState G ψ
  set y := Matrix.toEuclideanCLM (𝕜 := ℂ) V x
  have hnorm_y : ‖y‖ = ‖x‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM V).mp hV x
  have hinner : inner ℂ x y = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [x, y]
    rw [← inner_signalOp, h1, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      norm_prodState, hG, one_mul]
    simp
  have hdiff_sq : ‖y - x‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm_y]
    have hre : RCLike.re (inner ℂ y x) = ‖x‖ ^ 2 := by
      rw [← inner_conj_symm, hinner]
      simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.ofReal_re]
    linarith
  have hdiff : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff)

/-- Applying `signalProj σ G` to `eigenSubspacePerpRaw G S U hH j` yields `0` when
`signalOp G (S * U) = H`. -/
theorem signalProj_eigenSubspacePerpRaw
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ} {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (hSU : signalOp G (S * U) = H) (j : σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (eigenSubspacePerpRaw G S U hH j) = 0 := by
  rw [eigenSubspacePerpRaw_eq, eigenSubspaceVec_eq, map_sub, map_smul,
    signalProj_mulVec_prodState hG, signalProj_mulVec_apply_prodState, hSU]
  have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
      (hH.eigenvalues j : ℂ) • hH.eigenvectorBasis j := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis j, PiLp.smul_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
  rw [hv]
  have hsmul : prodState G ((hH.eigenvalues j : ℂ) • hH.eigenvectorBasis j) =
      (hH.eigenvalues j : ℂ) • prodState G (hH.eigenvectorBasis j) := by
    ext p
    simp [prodState_apply, mul_left_comm]
  rw [hsmul, sub_self]

/-- The norm of `eigenSubspacePerpRaw G S U hH j` equals `√(1 - λ_j²)`. -/
theorem norm_eigenSubspacePerpRaw
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hSU : signalOp G (S * U) = H) (j : σ) :
    ‖eigenSubspacePerpRaw G S U hH j‖ = Real.sqrt (1 - hH.eigenvalues j ^ 2) := by
  set lam := hH.eigenvalues j
  set gvec := eigenSubspaceVec G hH j
  set vvec := Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec
  have hg_norm : ‖gvec‖ = 1 := by
    rw [show gvec = prodState G (hH.eigenvectorBasis j) from eigenSubspaceVec_eq G hH j,
      norm_prodState, hG, hH.eigenvectorBasis.orthonormal.1 j, mul_one]
  have hSU_unit : S * U ∈ Matrix.unitaryGroup (α × σ) ℂ := Submonoid.mul_mem _ hS hU
  have hv_norm : ‖vvec‖ = 1 := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (S * U)).mp hSU_unit gvec, hg_norm]
  have hinner : inner ℂ gvec vvec = (lam : ℂ) := by
    dsimp only [gvec, vvec]
    rw [eigenSubspaceVec_eq, ← inner_signalOp, hSU]
    have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
        (lam : ℂ) • hH.eigenvectorBasis j := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis j, PiLp.smul_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
    rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 j]
    simp
  have hsq : ‖eigenSubspacePerpRaw G S U hH j‖ ^ 2 = 1 - lam ^ 2 := by
    rw [eigenSubspacePerpRaw_eq]
    change ‖(lam : ℂ) • gvec - vvec‖ ^ 2 = 1 - lam ^ 2
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hg_norm, hv_norm, Complex.norm_real, Real.norm_eq_abs,
      mul_one, sq_abs]
    have hre : RCLike.re (inner ℂ ((lam : ℂ) • gvec) vvec) = lam ^ 2 := by
      rw [inner_smul_left, hinner]
      simp only [RCLike.re_to_complex, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re, sq]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Mutual orthogonality of distinct eigenstate subspaces `H_{λ_j} ⊥ H_{λ_k}` for `j ≠ k`. -/
theorem inner_eigenSubspace_eq_zero_of_ne
    {G : EuclideanSpace ℂ α}
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hSU : signalOp G (S * U) = H)
    {j k : σ} (hjk : j ≠ k) :
    inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) = 0 ∧
    inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerpRaw G S U hH k) = 0 ∧
    inner ℂ (eigenSubspacePerpRaw G S U hH j) (eigenSubspacePerpRaw G S U hH k) = 0 := by
  have horth : inner ℂ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hjk
  have hgg : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) = 0 := by
    rw [eigenSubspaceVec_eq, eigenSubspaceVec_eq, inner_prodState, horth, mul_zero]
  have hgv : ∀ a b : σ, a ≠ b →
      inner ℂ (eigenSubspaceVec G hH a)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH b)) = 0 := by
    intro a b hab
    rw [eigenSubspaceVec_eq, eigenSubspaceVec_eq, ← inner_signalOp, hSU]
    have hHb : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis b) =
        (hH.eigenvalues b : ℂ) • hH.eigenvectorBasis b := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis b, PiLp.smul_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
    rw [hHb, inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hab, mul_zero]
  have hgp : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerpRaw G S U hH k) = 0 := by
    rw [eigenSubspacePerpRaw_eq, inner_sub_right, inner_smul_right, hgg, hgv j k hjk]
    ring
  have hvg : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j))
      (eigenSubspaceVec G hH k) = 0 := by
    rw [← inner_conj_symm, hgv k j hjk.symm, map_zero]
  have hvv : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH k)) = 0 := by
    have hSU_unit : S * U ∈ Matrix.unitaryGroup (α × σ) ℂ := Submonoid.mul_mem _ hS hU
    calc inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH k))
        = inner ℂ (eigenSubspaceVec G hH j)
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U)).adjoint
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH k))) := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℂ (eigenSubspaceVec G hH j)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) ((S * U)ᴴ * (S * U)) (eigenSubspaceVec G hH k)) := by
          rw [toEuclideanCLM_adjoint,
            map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (S * U)ᴴ (S * U), mul_apply_eq_comp]
      _ = inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) := by
          have h1 : (S * U)ᴴ * (S * U) = 1 := Matrix.mem_unitaryGroup_iff'.mp hSU_unit
          rw [h1, map_one, one_apply_eq_self]
      _ = 0 := hgg
  refine ⟨hgg, hgp, ?_⟩
  rw [eigenSubspacePerpRaw_eq, eigenSubspacePerpRaw_eq, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    hgg, hgv j k hjk, hvg, hvv]
  ring

/-- **Theorem 2 (`Thm:Subspace`, `main.tex:386-403`): Conditions on Hermitian qubitization.**
For a unit ancilla state `G`, unitaries `S, U` on `α × σ`, and a Hermitian contraction `H`
(`‖H‖ ≤ 1`), the qubitization iterate `W = (2|G⟩⟨G| - I) S U` preserves every eigenstate subspace
`H_{λ_j} = span{|G_{λ_j}⟩, |G_{λ_j}^⊥⟩}` with `SU(2)` block action
`[[λ_j, -√(1 - λ_j²)], [√(1 - λ_j²), λ_j]]` (and `|G_{λ_j}^⊥⟩ ⊥ H_G`) if and only if
`⟨G | S U | G⟩ = H` and `⟨G | (S U)² | G⟩ = I`. -/
theorem hermitian_qubitization_iff
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1) :
    (signalOp G (S * U) = H ∧ signalOp G (S * U * (S * U)) = 1) ↔
      ∀ j : σ,
        let lam := hH.eigenvalues j
        let g := Real.sqrt (1 - lam ^ 2)
        let W := walkIterate G S U
        Matrix.toEuclideanCLM (𝕜 := ℂ) W (eigenSubspaceVec G hH j) =
            (lam : ℂ) • eigenSubspaceVec G hH j +
              (g : ℂ) • eigenSubspacePerp G S U hH j ∧
          (|lam| < 1 →
            Matrix.toEuclideanCLM (𝕜 := ℂ) W (eigenSubspacePerp G S U hH j) =
              (-(g : ℂ)) • eigenSubspaceVec G hH j +
                (lam : ℂ) • eigenSubspacePerp G S U hH j) ∧
          (|lam| < 1 →
            Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G)
              (eigenSubspacePerp G S U hH j) = 0) := by
  have hSU_unit : S * U ∈ Matrix.unitaryGroup (α × σ) ℂ := Submonoid.mul_mem _ hS hU
  constructor
  · rintro ⟨hSU, hSU2⟩ j
    dsimp only
    set lam := hH.eigenvalues j
    set g := Real.sqrt (1 - lam ^ 2)
    set gvec := eigenSubspaceVec G hH j
    set raw := eigenSubspacePerpRaw G S U hH j
    set perp := eigenSubspacePerp G S U hH j
    have hlam_le : |lam| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
    have hproj_raw : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) raw = 0 :=
      signalProj_eigenSubspacePerpRaw hG hH hSU j
    have hR_raw : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) raw = -raw :=
      signalReflection_mulVec_of_proj_eq_zero G hproj_raw
    have hR_g : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) gvec = gvec := by
      dsimp only [gvec]
      rw [eigenSubspaceVec_eq]
      exact signalReflection_mulVec_prodState hG (hH.eigenvectorBasis j)
    have hSU_g : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec = (lam : ℂ) • gvec - raw := by
      have hr : raw = (lam : ℂ) • gvec - Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec :=
        eigenSubspacePerpRaw_eq G S U hH j
      rw [hr]
      abel
    have hW_g_raw : Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U) gvec =
        (lam : ℂ) • gvec + raw := by
      rw [walkIterate_eq, Matrix.mul_assoc, map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec) = _
      rw [hSU_g, map_sub, map_smul, hR_g, hR_raw, sub_neg_eq_add]
    have hSU2_g : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U * (S * U)) gvec = gvec := by
      dsimp only [gvec]
      rw [eigenSubspaceVec_eq]
      exact unitary_mulVec_prodState_eq_of_signalOp_eq_one hG
        (Submonoid.mul_mem _ hSU_unit hSU_unit) hSU2 (hH.eigenvectorBasis j)
    have hW_raw : Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U) raw =
        (-(1 - lam ^ 2 : ℝ) : ℂ) • gvec + (lam : ℂ) • raw := by
      have hSU_raw : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) raw =
          (-(1 - lam ^ 2 : ℝ) : ℂ) • gvec - (lam : ℂ) • raw := by
        have hr : raw = (lam : ℂ) • gvec - Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec :=
          eigenSubspacePerpRaw_eq G S U hH j
        conv_lhs => rw [hr]
        rw [map_sub, map_smul]
        have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec) = gvec := by
          have := hSU2_g
          rw [map_mul, mul_apply_eq_comp] at this
          exact this
        rw [hcomp, hSU_g]
        push_cast
        module
      rw [walkIterate_eq, Matrix.mul_assoc, map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) raw) = _
      rw [hSU_raw, map_sub, map_smul, map_smul, hR_g, hR_raw, smul_neg, sub_neg_eq_add]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hg0 : g = 0
      · have hraw0 : raw = 0 := by
          have hn := norm_eigenSubspacePerpRaw hG hS hU hH hSU j
          exact norm_eq_zero.mp (hn.trans hg0)
        rw [hW_g_raw, hraw0, hg0]
        simp
      · have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
        rw [hW_g_raw]
        congr 1
        dsimp only [perp]
        rw [eigenSubspacePerp_eq, smul_smul, mul_inv_cancel₀ hg_ne, one_smul]
    · intro hlt
      have hpos : 0 < 1 - lam ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam]
      have hg_pos : 0 < g := Real.sqrt_pos.mpr hpos
      have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
      have hgsq : (g : ℂ) * (g : ℂ) = ((1 - lam ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      dsimp only [perp]
      rw [eigenSubspacePerp_eq, map_smul, hW_raw, smul_add, smul_smul, smul_smul, smul_smul]
      have hc1 : (g : ℂ)⁻¹ * -((1 - lam ^ 2 : ℝ) : ℂ) = -(g : ℂ) := by
        rw [← hgsq]
        field_simp [hg_ne]
      have hc2 : (g : ℂ)⁻¹ * (lam : ℂ) = (lam : ℂ) * (g : ℂ)⁻¹ := mul_comm _ _
      rw [hc1, hc2]
    · intro _
      dsimp only [perp]
      rw [eigenSubspacePerp_eq, map_smul, hproj_raw, smul_zero]
  · intro hblock
    have hSU : signalOp G (S * U) = H := by
      have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G (S * U)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) H := by
        refine ContinuousLinearMap.coe_inj.mp ?_
        refine hH.eigenvectorBasis.toBasis.ext fun j => ?_
        have hj := hblock j
        dsimp only at hj
        set lam := hH.eigenvalues j
        set g := Real.sqrt (1 - lam ^ 2)
        have hlam_le : |lam| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
        have hproj_W : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U) (eigenSubspaceVec G hH j)) =
            (lam : ℂ) • eigenSubspaceVec G hH j := by
          rw [hj.1, map_add, map_smul, map_smul, eigenSubspaceVec_eq,
            signalProj_mulVec_prodState hG]
          by_cases hlt : |lam| < 1
          · rw [hj.2.2 hlt, smul_zero, add_zero]
          · have heq1 : lam ^ 2 = 1 := by
              have : |lam| = 1 := le_antisymm hlam_le (not_lt.mp hlt)
              rw [← sq_abs, this, one_pow]
            have hg0 : g = 0 := by simp [g, heq1]
            rw [hg0]
            simp
        have h1 : prodState G
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G (S * U)) (hH.eigenvectorBasis j)) =
            prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j)) := by
          have hW_sig : signalOp G (walkIterate G S U) = signalOp G (S * U) := by
            rw [walkIterate_eq, Matrix.mul_assoc]
            exact signalOp_signalReflection_mul hG (S * U)
          rw [← hW_sig, ← signalProj_mulVec_apply_prodState, ← eigenSubspaceVec_eq G hH j,
            hproj_W, eigenSubspaceVec_eq]
          have hHv : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
              (lam : ℂ) • hH.eigenvectorBasis j := by
            ext i
            rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis j, PiLp.smul_apply,
              Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [hHv]
          ext p
          simp [prodState_apply, mul_left_comm]
        have hGne : ∃ a : α, G.ofLp a ≠ 0 := by
          by_contra h
          push Not at h
          have h0 : G = 0 := by ext a; exact h a
          rw [h0, norm_zero] at hG
          norm_num at hG
        obtain ⟨a, ha⟩ := hGne
        ext i
        have hpi := congr_arg (fun v : EuclideanSpace ℂ (α × σ) => v.ofLp (a, i)) h1
        simp only [prodState_apply] at hpi
        exact mul_left_cancel₀ ha hpi
      exact Matrix.toEuclideanCLM.injective hlin
    refine ⟨hSU, ?_⟩
    have hSU2_vec : ∀ j : σ,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U * (S * U)) (eigenSubspaceVec G hH j) =
          eigenSubspaceVec G hH j := by
      intro j
      have hj := hblock j
      dsimp only at hj
      set lam := hH.eigenvalues j
      set g := Real.sqrt (1 - lam ^ 2)
      set gvec := eigenSubspaceVec G hH j
      set perp := eigenSubspacePerp G S U hH j
      have hlam_le : |lam| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
      have hR2 : signalReflection σ G * signalReflection σ G = 1 :=
        signalReflection_mul_self hG
      have hR_W : signalReflection σ G * walkIterate G S U = S * U := by
        rw [walkIterate_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR2, Matrix.one_mul]
      have hR_g : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) gvec = gvec := by
        dsimp only [gvec]
        rw [eigenSubspaceVec_eq]
        exact signalReflection_mulVec_prodState hG (hH.eigenvectorBasis j)
      by_cases hlt : |lam| < 1
      · have hpos : 0 < 1 - lam ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam]
        have hgsq : (g : ℂ) * (g : ℂ) = ((1 - lam ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
        have hR_perp : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) perp = -perp :=
          signalReflection_mulVec_of_proj_eq_zero G (hj.2.2 hlt)
        have hSU_g : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec =
            (lam : ℂ) • gvec - (g : ℂ) • perp := by
          rw [← hR_W, map_mul, mul_apply_eq_comp]
          change Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U) gvec) = _
          rw [hj.1, map_add, map_smul, map_smul, hR_g, hR_perp, smul_neg, ← sub_eq_add_neg]
        have hSU_perp : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) perp =
            (-(g : ℂ)) • gvec - (lam : ℂ) • perp := by
          rw [← hR_W, map_mul, mul_apply_eq_comp]
          change Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U) perp) = _
          rw [hj.2.1 hlt, map_add, map_smul, map_smul, hR_g, hR_perp, smul_neg, ← sub_eq_add_neg]
        rw [map_mul, mul_apply_eq_comp]
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec) = _
        rw [hSU_g, map_sub, map_smul, map_smul, hSU_g, hSU_perp]
        have hcomb : (lam : ℂ) * (lam : ℂ) + (g : ℂ) * (g : ℂ) = 1 := by
          rw [hgsq]; push_cast; ring
        calc (lam : ℂ) • ((lam : ℂ) • gvec - (g : ℂ) • perp) -
              (g : ℂ) • ((-(g : ℂ)) • gvec - (lam : ℂ) • perp)
            = ((lam : ℂ) * (lam : ℂ) + (g : ℂ) * (g : ℂ)) • gvec := by module
          _ = gvec := by rw [hcomb, one_smul]
      · have hlam2 : lam ^ 2 = 1 := by
          have : |lam| = 1 := le_antisymm hlam_le (not_lt.mp hlt)
          rw [← sq_abs, this, one_pow]
        have hg0 : g = 0 := by simp [g, hlam2]
        have hSU_g : Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec = (lam : ℂ) • gvec := by
          rw [← hR_W, map_mul, mul_apply_eq_comp]
          change Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U) gvec) = _
          rw [hj.1, hg0]
          simp [hR_g]
        rw [map_mul, mul_apply_eq_comp]
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) gvec) = _
        rw [hSU_g, map_smul, hSU_g, smul_smul]
        have h1 : (lam : ℂ) * (lam : ℂ) = 1 := by
          rw [← sq, ← Complex.ofReal_pow, hlam2, Complex.ofReal_one]
        rw [h1, one_smul]
    have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G (S * U * (S * U))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix σ σ ℂ) := by
      refine ContinuousLinearMap.coe_inj.mp ?_
      refine hH.eigenvectorBasis.toBasis.ext fun j => ?_
      have h1 : prodState G
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G (S * U * (S * U)))
            (hH.eigenvectorBasis j)) =
          prodState G (hH.eigenvectorBasis j) := by
        rw [← signalProj_mulVec_apply_prodState, ← eigenSubspaceVec_eq G hH j, hSU2_vec j,
          eigenSubspaceVec_eq, signalProj_mulVec_prodState hG]
      simpa using eq_of_prodState_eq_left hG h1
    exact Matrix.toEuclideanCLM.injective hlin

/-- Powers of the qubitization iterate act on each eigenstate subspace via Chebyshev polynomials
`T_L` and `U_{L-1}`, so `⟨G | W^L | G⟩ = T_L[H]` (`arXiv:1610.06546`, Sec. 2 & Sec. 4). -/
theorem signalOp_walkIterate_pow
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1)
    (hSU : signalOp G (S * U) = H) (hSU2 : signalOp G (S * U * (S * U)) = 1) (L : ℕ) :
    signalOp G ((walkIterate G S U) ^ L) =
      hermitianFunc hH (fun lam => (((Polynomial.Chebyshev.T ℝ (L : ℤ)).eval lam : ℝ) : ℂ)) := by
  have hblk := (hermitian_qubitization_iff hG hS hU hH hH_norm).mp ⟨hSU, hSU2⟩
  have hpow : ∀ j : σ, ∀ k : ℕ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((walkIterate G S U) ^ k) (eigenSubspaceVec G hH j) =
        (((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (hH.eigenvalues j) : ℝ) : ℂ) •
            eigenSubspaceVec G hH j +
          if k = 0 then 0
          else ((Real.sqrt (1 - hH.eigenvalues j ^ 2) *
            (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval (hH.eigenvalues j) : ℝ) : ℂ) •
              eigenSubspacePerp G S U hH j := by
    intro j k
    have hj := hblk j
    dsimp only at hj
    set lam := hH.eigenvalues j
    set g := Real.sqrt (1 - lam ^ 2)
    have hlam_le : |lam| ≤ 1 := abs_eigenvalues_le_one hH hH_norm j
    induction k with
    | zero =>
      simp [Polynomial.Chebyshev.T_zero]
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U ^ k) (eigenSubspaceVec G hH j)) = _
      rw [ih]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
          Complex.ofReal_one, one_smul, ↓reduceIte, add_zero, one_ne_zero, zero_add,
          Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, Nat.sub_self,
          Polynomial.Chebyshev.U_zero, mul_one]
        exact hj.1
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [map_add, map_smul, map_smul, hj.1]
        have hT_rec : (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval lam =
            lam * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam -
              (1 - lam ^ 2) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam := by
          have h1 := congr_arg (Polynomial.eval lam)
            (Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U (R := ℝ) (m : ℤ))
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_pow] at h1
          have h1m : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
          have h2m : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
          rw [h1m, h2m]
          exact h1
        have hU_rec : (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval lam =
            (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam +
              lam * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam := by
          have h1 := congr_arg (Polynomial.eval lam)
            (Polynomial.Chebyshev.U_eq_X_mul_U_add_T (R := ℝ) (m : ℤ))
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at h1
          have h2m : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
          rw [h2m]
          linarith
        by_cases hlt : |lam| < 1
        · rw [hj.2.1 hlt]
          have hpos : 0 < 1 - lam ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam]
          have hgsq : g ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt hpos.le
          have hT' : (((Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval lam : ℝ) : ℂ) =
              (((Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam : ℝ) : ℂ) * (lam : ℂ) -
                ((g * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam : ℝ) : ℂ) * (g : ℂ) := by
            have hr : (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval lam =
                (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam * lam -
                  g * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam * g := by
              linear_combination hT_rec + (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam * hgsq
            exact_mod_cast hr
          have hU'' : ((g * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval lam : ℝ) : ℂ) =
              (((Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam : ℝ) : ℂ) * (g : ℂ) +
                ((g * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam : ℝ) : ℂ) * (lam : ℂ) := by
            have hr : g * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval lam =
                (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam * g +
                  g * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam * lam := by
              linear_combination g * hU_rec
            exact_mod_cast hr
          rw [show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) by omega, hT', hU'']
          module
        · have hlam2 : lam ^ 2 = 1 := by
            have : |lam| = 1 := le_antisymm hlam_le (not_lt.mp hlt)
            rw [← sq_abs, this, one_pow]
          have hg0 : g = 0 := by simp [g, hlam2]
          have hT : (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval lam =
              lam * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval lam := by
            linear_combination hT_rec + (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval lam * hlam2
          simp only [hg0, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
          rw [smul_smul, show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) by omega, hT]
          push_cast
          ring_nf
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G ((walkIterate G S U) ^ L)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (hermitianFunc hH
          (fun lam => (((Polynomial.Chebyshev.T ℝ (L : ℤ)).eval lam : ℝ) : ℂ))) := by
    refine ContinuousLinearMap.coe_inj.mp ?_
    refine hH.eigenvectorBasis.toBasis.ext fun j => ?_
    have hproj : prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (signalOp G ((walkIterate G S U) ^ L)) (hH.eigenvectorBasis j)) =
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (hermitianFunc hH
            (fun lam => (((Polynomial.Chebyshev.T ℝ (L : ℤ)).eval lam : ℝ) : ℂ)))
          (hH.eigenvectorBasis j)) := by
      rw [← signalProj_mulVec_apply_prodState, ← eigenSubspaceVec_eq G hH j, hpow j L,
        map_add, map_smul, eigenSubspaceVec_eq, signalProj_mulVec_prodState hG,
        hermitianFunc_mulVec_eigenvectorBasis]
      have hterm0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G)
          (if L = 0 then 0
            else ((Real.sqrt (1 - hH.eigenvalues j ^ 2) *
              (Polynomial.Chebyshev.U ℝ ((L - 1 : ℕ) : ℤ)).eval
                (hH.eigenvalues j) : ℝ) : ℂ) •
                eigenSubspacePerp G S U hH j) = 0 := by
        split_ifs with hL0
        · simp
        · by_cases hlt : |hH.eigenvalues j| < 1
          · rw [map_smul, (hblk j).2.2 hlt, smul_zero]
          · have hlam2 : hH.eigenvalues j ^ 2 = 1 := by
              have : |hH.eigenvalues j| = 1 :=
                le_antisymm (abs_eigenvalues_le_one hH hH_norm j) (not_lt.mp hlt)
              rw [← sq_abs, this, one_pow]
            simp [hlam2]
      rw [hterm0, add_zero]
      ext p
      simp [prodState_apply, mul_left_comm]
    exact eq_of_prodState_eq_left hG hproj
  exact Matrix.toEuclideanCLM.injective hlin

end QubitizationConditions

section ExistenceOfS

/-- Ancilla-only swap unitary `S = (|0⟩⟨1| + |1⟩⟨0|) ⊗ I_{as}` (`arXiv:1610.06546`, Thm. 3). -/
noncomputable def qubitizeSwap (α σ : Type*) [DecidableEq α] [DecidableEq σ] :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  (pauliX ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ (1 : Matrix σ σ ℂ)

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]

/-- Controlled-`Uᴴ` oracle `Q₁ = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Uᴴ` (`arXiv:1610.06546`, Thm. 3 proof). -/
noncomputable def qubitizeQ1 (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = 0 ∧ q.1.1 = 0 then if (p.1.2, p.2) = (q.1.2, q.2) then 1 else 0
    else if p.1.1 = 1 ∧ q.1.1 = 1 then Uᴴ (p.1.2, p.2) (q.1.2, q.2)
    else 0

/-- Controlled-`U` oracle `Q₂ = |0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ I` (`arXiv:1610.06546`, Thm. 3 proof). -/
noncomputable def qubitizeQ2 (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = 0 ∧ q.1.1 = 0 then U (p.1.2, p.2) (q.1.2, q.2)
    else if p.1.1 = 1 ∧ q.1.1 = 1 then if (p.1.2, p.2) = (q.1.2, q.2) then 1 else 0
    else 0

/-- Combined signal oracle `U' = Q₁ Q₂ = |0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ Uᴴ`
(`arXiv:1610.06546`, Thm. 3, `main.tex:413`). -/
noncomputable def qubitizeOracle (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  qubitizeQ1 U * qubitizeQ2 U

/-- Extended ancilla state `|G'⟩ = |+⟩ ⊗ |G⟩` (`arXiv:1610.06546`, Thm. 3, `main.tex:414`). -/
noncomputable def qubitizeState (G : EuclideanSpace ℂ α) : EuclideanSpace ℂ (Fin 2 × α) :=
  prodState ketPlus G

/-- Entrywise formula for `qubitizeOracle U = |0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ Uᴴ`. -/
theorem qubitizeOracle_apply (U : Matrix (α × σ) (α × σ) ℂ) (p q : (Fin 2 × α) × σ) :
    qubitizeOracle U p q =
      if p.1.1 = 0 ∧ q.1.1 = 0 then U (p.1.2, p.2) (q.1.2, q.2)
      else if p.1.1 = 1 ∧ q.1.1 = 1 then Uᴴ (p.1.2, p.2) (q.1.2, q.2)
      else 0 := by
  unfold qubitizeOracle qubitizeQ1 qubitizeQ2
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases p with ⟨⟨pb, pa⟩, ps⟩
  rcases q with ⟨⟨qb, qa⟩, qs⟩
  fin_cases pb <;> fin_cases qb <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, Matrix.of_apply]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, and_self, ↓reduceIte, Fin.reduceEq, and_false, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single pa]
    · rw [Finset.sum_eq_single ps]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [Ne.symm ha]
    · simp
  · rw [Fin.sum_univ_two]; simp
  · rw [Fin.sum_univ_two]; simp
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, and_self]
    rw [Finset.sum_eq_single qa]
    · rw [Finset.sum_eq_single qs]
      · simp
      · intro s _ hs; simp [hs]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [ha]
    · simp

/-- `qubitizeOracle U` is unitary whenever `U` is unitary. -/
theorem qubitizeOracle_mem_unitaryGroup {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    qubitizeOracle U ∈ Matrix.unitaryGroup ((Fin 2 × α) × σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext ⟨⟨pb, pa⟩, ps⟩ ⟨⟨qb, qa⟩, qs⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, qubitizeOracle_apply]
  fin_cases pb <;> fin_cases qb <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceEq, false_and, ↓reduceIte, Prod.mk.injEq, true_and]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, Finset.sum_const_zero, add_zero]
    have h := congr_fun (congr_fun h1 (pa, ps)) (qa, qs)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
    simpa only [Matrix.conjTranspose_apply] using h
  · rw [Fin.sum_univ_two]; simp
  · rw [Fin.sum_univ_two]; simp
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    have h := congr_fun (congr_fun h2 (pa, ps)) (qa, qs)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
    simpa only [Matrix.conjTranspose_apply, star_star] using h

/-- `qubitizeSwap α σ` is Hermitian and unitary. -/
theorem qubitizeSwap_mem_unitaryGroup :
    qubitizeSwap α σ ∈ Matrix.unitaryGroup ((Fin 2 × α) × σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold qubitizeSwap
  have hX_H : pauliX.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, pauliX_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hX2 : pauliX * pauliX = 1 := by
    ext i j
    simp only [Matrix.mul_apply, pauliX_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, hX_H.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hX2, Matrix.mul_one, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private theorem qubitizeSwap_mul_qubitizeOracle_apply (U : Matrix (α × σ) (α × σ) ℂ)
    (p q : (Fin 2 × α) × σ) :
    (qubitizeSwap α σ * qubitizeOracle U) p q =
      if p.1.1 = 1 ∧ q.1.1 = 0 then U (p.1.2, p.2) (q.1.2, q.2)
      else if p.1.1 = 0 ∧ q.1.1 = 1 then Uᴴ (p.1.2, p.2) (q.1.2, q.2)
      else 0 := by
  rcases p with ⟨⟨pb, pa⟩, ps⟩
  rcases q with ⟨⟨qb, qa⟩, qs⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [qubitizeSwap, Matrix.kroneckerMap_apply, pauliX_apply, Matrix.one_apply,
    qubitizeOracle_apply]
  fin_cases pb <;> fin_cases qb <;> rw [Fin.sum_univ_two] <;> simp only [Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and,
    zero_mul, mul_zero, one_mul, Finset.sum_const_zero, add_zero, zero_add]
  · rw [Finset.sum_eq_single pa]
    · rw [Finset.sum_eq_single ps]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm ha]
    · simp
  · rw [Finset.sum_eq_single pa]
    · rw [Finset.sum_eq_single ps]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm ha]
    · simp

/-- `qubitizeSwap * qubitizeOracle U` is involutive when `U` is unitary. -/
theorem qubitizeSwap_mul_qubitizeOracle_sq {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    (qubitizeSwap α σ * qubitizeOracle U) * (qubitizeSwap α σ * qubitizeOracle U) = 1 := by
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext ⟨⟨pb, pa⟩, ps⟩ ⟨⟨qb, qa⟩, qs⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.one_apply]
  simp_rw [qubitizeSwap_mul_qubitizeOracle_apply]
  fin_cases pb <;> fin_cases qb <;> rw [Fin.sum_univ_two] <;> simp only [Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Prod.mk.injEq, true_and]
  · have h := congr_fun (congr_fun h2 (pa, ps)) (qa, qs)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
    exact h
  · have h := congr_fun (congr_fun h1 (pa, ps)) (qa, qs)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
    exact h

/-- **Theorem 3 (`Thm.Existence_of_S`, `main.tex:408-420`): Existence of Hermitian qubitization.**
For any unit ancilla state `G` and unitary signal oracle `U` on `α × σ`, the extended `(m+1)`-qubit
oracle `U' = Q₁ Q₂` (using `1` query to controlled-`U` and `1` query to controlled-`Uᴴ`), extended
ancilla state `|G'⟩ = |+⟩ ⊗ |G⟩`, and ancilla-only swap `S = σ_x ⊗ I` satisfy both conditions of
Theorem 2 (`Thm:Subspace`) for the Hermitian component `H = (⟨G|U|G⟩ + ⟨G|U|G⟩ᴴ) / 2`. -/
theorem exists_hermitian_qubitization
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    ‖qubitizeState G‖ = 1 ∧
    qubitizeOracle U ∈ Matrix.unitaryGroup ((Fin 2 × α) × σ) ℂ ∧
    qubitizeSwap α σ ∈ Matrix.unitaryGroup ((Fin 2 × α) × σ) ℂ ∧
    signalOp (qubitizeState G) (qubitizeSwap α σ * qubitizeOracle U) =
      hermitianPart (signalOp G U) ∧
    signalOp (qubitizeState G)
      ((qubitizeSwap α σ * qubitizeOracle U) * (qubitizeSwap α σ * qubitizeOracle U)) = 1 := by
  have hnorm : ‖qubitizeState G‖ = 1 := by
    rw [qubitizeState, norm_prodState, norm_ketPlus, hG, mul_one]
  have hsq := qubitizeSwap_mul_qubitizeOracle_sq hU
  refine ⟨hnorm, qubitizeOracle_mem_unitaryGroup hU, qubitizeSwap_mem_unitaryGroup, ?_, ?_⟩
  · have h2 : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i j
    simp only [signalOp_apply, hermitianPart_apply, signalOp_conjTranspose,
      Fintype.sum_prod_type, qubitizeState, prodState_apply, ketPlus_apply, star_mul']
    simp_rw [qubitizeSwap_mul_qubitizeOracle_apply]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.sum_univ_two, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [add_comm, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (G.ofLp a) * U (a, i) (b, j) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * G.ofLp b)
          = (star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (star (G.ofLp a) * U (a, i) (b, j) * G.ofLp b) := by ring
        _ = 2⁻¹ * (star (G.ofLp a) * U (a, i) (b, j) * G.ofLp b) := by rw [h2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (G.ofLp a) * Uᴴ (a, i) (b, j) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * G.ofLp b)
          = (star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (star (G.ofLp a) * Uᴴ (a, i) (b, j) * G.ofLp b) := by ring
        _ = 2⁻¹ * (star (G.ofLp a) * Uᴴ (a, i) (b, j) * G.ofLp b) := by rw [h2]
  · rw [hsq, signalOp_one_of_norm_eq_one hnorm]

end ExistenceOfS

section LCU

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

/-- LCU ancilla state `|G⟩ = ∑_j √(α_j / α) |j⟩` (`arXiv:1610.06546`, Sec. 3.1, Eq. 9). -/
noncomputable def lcuState (coeff : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j => ((Real.sqrt (coeff j / ∑ k, coeff k) : ℝ) : ℂ)

/-- LCU selector unitary `U = ∑_j |j⟩⟨j| ⊗ U_j` (`arXiv:1610.06546`, Sec. 3.1, Eq. 9). -/
noncomputable def lcuSelect (Us : ι → Matrix σ σ ℂ) : Matrix (ι × σ) (ι × σ) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then Us p.1 p.2 q.2 else 0

/-- **Section 3.1 (`Sec:LCU`, `main.tex:423-440`): Block encoding of an LCU Hamiltonian.**
Given nonnegative coefficients `coeff : ι → ℝ` with positive sum `α = ∑ j, coeff j` and unitaries
`Us : ι → Matrix σ σ ℂ`, the LCU state `|G⟩` and selector `U` satisfy `‖G‖ = 1`, `U` unitary,
`⟨G | U | G⟩ = (∑_j coeff_j U_j) / α`, and `‖∑_j coeff_j U_j‖ ≤ α`. -/
theorem lcu_block_encoding (coeff : ι → ℝ) (hnonneg : ∀ j, 0 ≤ coeff j)
    (hpos : 0 < ∑ j, coeff j) (Us : ι → Matrix σ σ ℂ)
    (hUs : ∀ j, Us j ∈ Matrix.unitaryGroup σ ℂ) :
    ‖lcuState coeff‖ = 1 ∧
    lcuSelect Us ∈ Matrix.unitaryGroup (ι × σ) ℂ ∧
    signalOp (lcuState coeff) (lcuSelect Us) =
      (((∑ j, coeff j : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, (coeff j : ℂ) • Us j ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, (coeff j : ℂ) • Us j)‖ ≤ ∑ j, coeff j := by
  set α := ∑ j, coeff j
  have hnorm : ‖lcuState coeff‖ = 1 := by
    have hsq : ‖lcuState coeff‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [lcuState, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq' : ∀ x : ι, Real.sqrt (coeff x / ∑ k, coeff k) ^ 2 = coeff x / α :=
        fun x => Real.sq_sqrt (div_nonneg (hnonneg x) hpos.le)
      simp_rw [hsq']
      rw [← Finset.sum_div, div_self hpos.ne']
    nlinarith [norm_nonneg (lcuState coeff)]
  have hsel : lcuSelect Us ∈ Matrix.unitaryGroup (ι × σ) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨j, i⟩ ⟨k, l⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, lcuSelect, Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, true_and]
        have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (hUs j)) i) l
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using h
      · intro r _ hr
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr]
      · simp
    · simp only [hjk, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hjr : j = r
      · subst hjr; simp [Ne.symm hjk]
      · simp [hjr]
  have hsig : signalOp (lcuState coeff) (lcuSelect Us) =
      (((α⁻¹ : ℝ) : ℂ)) • ∑ j, (coeff j : ℂ) • Us j := by
    ext i l
    simp only [signalOp_apply, lcuState, lcuSelect, Matrix.of_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hsq : ((Real.sqrt (coeff j / α) : ℝ) : ℂ) * ((Real.sqrt (coeff j / α) : ℝ) : ℂ) =
          ((coeff j / α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hnonneg j) hpos.le)]
      calc ((Real.sqrt (coeff j / α) : ℝ) : ℂ) * Us j i l * ((Real.sqrt (coeff j / α) : ℝ) : ℂ)
          = (((Real.sqrt (coeff j / α) : ℝ) : ℂ) * ((Real.sqrt (coeff j / α) : ℝ) : ℂ)) *
              Us j i l := by ring
        _ = ((coeff j / α : ℝ) : ℂ) * Us j i l := by rw [hsq]
        _ = ((α⁻¹ : ℝ) : ℂ) * ((coeff j : ℂ) * Us j i l) := by
            push_cast [div_eq_mul_inv]; ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · simp
  have hbound : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, (coeff j : ℂ) • Us j)‖ ≤ α := by
    rw [map_sum]
    calc ‖∑ j : ι, Matrix.toEuclideanCLM (𝕜 := ℂ) ((coeff j : ℂ) • Us j)‖
        ≤ ∑ j : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((coeff j : ℂ) • Us j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, coeff j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hnonneg j)]
          have hu := norm_toEuclideanCLM_unitary_le_one (hUs j)
          nlinarith [hnonneg j]
  exact ⟨hnorm, hsel, hsig, hbound⟩

end LCU

section PhasedIterateLemma

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]

/-- Block-diagonal action of `phaseReflection σ G φ` on `H_G` and `H_G^⊥`: matches
`e^{-iφ/2} diag(e^{-iφ/2}, e^{iφ/2})` (`arXiv:1610.06546`, Lemma 1 / Eq. 12). -/
theorem phaseReflection_block_form
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) (φ : ℝ)
    (ψ : EuclideanSpace ℂ σ) {v : EuclideanSpace ℂ (α × σ)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G φ) (prodState G ψ) =
      (Complex.exp (-Complex.I * φ / 2) * Complex.exp (-Complex.I * φ / 2)) • prodState G ψ ∧
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G φ) v =
      (Complex.exp (-Complex.I * φ / 2) * Complex.exp (Complex.I * φ / 2)) • v := by
  constructor
  · rw [phaseReflection_mulVec_prodState hG, ← Complex.exp_add]
    congr 2
    ring
  · rw [phaseReflection_mulVec_of_proj_eq_zero G φ hv, ← Complex.exp_add]
    have h0 : -Complex.I * (φ : ℂ) / 2 + Complex.I * (φ : ℂ) / 2 = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]

/-- **Lemma 1 (`Cor:PhasedIterate`, `main.tex:464-477`): Block form of the phased iterate.**
Under the qubitization conditions of Theorem 2, the phased iterate
`W_φ = Z_{φ - π/2} W Z_{-φ + π/2}` (with `Z_φ = (e^{-iφ} - 1)|G⟩⟨G| + I`) acts on every
eigenstate subspace `H_{λ_j} = span{|G_{λ_j}⟩, |G_{λ_j}^⊥⟩}` as the `SU(2)` matrix `su2Rot φ λ_j`
(Eq. 11) and preserves the signal operator `⟨G | W_φ | G⟩ = H`. -/
theorem phased_iterate_block_form
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1)
    (hSU : signalOp G (S * U) = H) (hSU2 : signalOp G (S * U * (S * U)) = 1) (φ : ℝ) :
    (∀ j : σ,
      let lam := hH.eigenvalues j
      let g := Real.sqrt (1 - lam ^ 2)
      let Wφ := phasedIterate G (walkIterate G S U) φ
      Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspaceVec G hH j) =
          (lam : ℂ) • eigenSubspaceVec G hH j +
            (-Complex.I * Complex.exp (Complex.I * φ) * (g : ℂ)) •
              eigenSubspacePerp G S U hH j ∧
        (|lam| < 1 →
          Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspacePerp G S U hH j) =
            (-Complex.I * Complex.exp (-Complex.I * φ) * (g : ℂ)) •
                eigenSubspaceVec G hH j +
              (lam : ℂ) • eigenSubspacePerp G S U hH j)) ∧
    signalOp G (phasedIterate G (walkIterate G S U) φ) = H := by
  have hblk := (hermitian_qubitization_iff hG hS hU hH hH_norm).mp ⟨hSU, hSU2⟩
  have hphase_cancel :
      Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ) +
        -Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hphase_pos :
      Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (Complex.I * (φ : ℂ)) := by
    have h1 : -Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * (φ : ℂ) + -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have hphase_neg :
      -Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) := by
    have h1 : -Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ) =
        -Complex.I * (φ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have hact : ∀ j : σ,
      let lam := hH.eigenvalues j
      let g := Real.sqrt (1 - lam ^ 2)
      let Wφ := phasedIterate G (walkIterate G S U) φ
      Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspaceVec G hH j) =
          (lam : ℂ) • eigenSubspaceVec G hH j +
            (-Complex.I * Complex.exp (Complex.I * φ) * (g : ℂ)) •
              eigenSubspacePerp G S U hH j ∧
        (|lam| < 1 →
          Matrix.toEuclideanCLM (𝕜 := ℂ) Wφ (eigenSubspacePerp G S U hH j) =
            (-Complex.I * Complex.exp (-Complex.I * φ) * (g : ℂ)) •
                eigenSubspaceVec G hH j +
              (lam : ℂ) • eigenSubspacePerp G S U hH j) := by
    intro j
    have hj := hblk j
    dsimp only at hj ⊢
    set lam := hH.eigenvalues j
    set g := Real.sqrt (1 - lam ^ 2)
    constructor
    · rw [phasedIterate_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (φ - Real.pi / 2))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (-φ + Real.pi / 2))
            (eigenSubspaceVec G hH j))) = _
      rw [eigenSubspaceVec_eq, phaseReflection_mulVec_prodState hG, map_smul, map_smul,
        ← eigenSubspaceVec_eq G hH j, hj.1, map_add, map_smul, map_smul, eigenSubspaceVec_eq,
        phaseReflection_mulVec_prodState hG, ← eigenSubspaceVec_eq G hH j]
      by_cases hlt : |lam| < 1
      · rw [phaseReflection_mulVec_of_proj_eq_zero G _ (hj.2.2 hlt), smul_add, smul_smul,
          smul_smul, smul_smul]
        have hc1 : Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ)) * (lam : ℂ) *
            Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) = (lam : ℂ) := by
          calc _ = (lam : ℂ) * (Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ))) := by ring
            _ = (lam : ℂ) := by rw [hphase_cancel, mul_one]
        rw [hc1, hphase_pos]
      · have hlam2 : lam ^ 2 = 1 := by
          have : |lam| = 1 := le_antisymm (abs_eigenvalues_le_one hH hH_norm j) (not_lt.mp hlt)
          rw [← sq_abs, this, one_pow]
        have hg0 : g = 0 := by simp [g, hlam2]
        rw [hg0]
        simp only [Complex.ofReal_zero, zero_smul, add_zero, smul_smul, mul_zero]
        have hc1 : Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ)) *
            ((lam : ℂ) * Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))) = (lam : ℂ) := by
          calc _ = (lam : ℂ) * (Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ))) := by ring
            _ = (lam : ℂ) := by rw [hphase_cancel, mul_one]
        rw [hc1]
    · intro hlt
      rw [phasedIterate_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (φ - Real.pi / 2))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkIterate G S U)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (-φ + Real.pi / 2))
            (eigenSubspacePerp G S U hH j))) = _
      rw [phaseReflection_mulVec_of_proj_eq_zero G _ (hj.2.2 hlt), hj.2.1 hlt, map_add, map_smul,
        map_smul, eigenSubspaceVec_eq, phaseReflection_mulVec_prodState hG,
        ← eigenSubspaceVec_eq G hH j, phaseReflection_mulVec_of_proj_eq_zero G _ (hj.2.2 hlt),
        smul_smul]
      have hc : (-(g : ℂ)) * Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) =
          -Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) * (g : ℂ) := by
        calc (-(g : ℂ)) * Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))
            = (-Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))) * (g : ℂ) := by ring
          _ = -Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) * (g : ℂ) := by rw [hphase_neg]
      rw [hc]
  refine ⟨hact, ?_⟩
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G (phasedIterate G (walkIterate G S U) φ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) H := by
    refine ContinuousLinearMap.coe_inj.mp ?_
    refine hH.eigenvectorBasis.toBasis.ext fun j => ?_
    have h1 : prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (signalOp G (phasedIterate G (walkIterate G S U) φ)) (hH.eigenvectorBasis j)) =
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j)) := by
      rw [← signalProj_mulVec_apply_prodState, ← eigenSubspaceVec_eq G hH j, (hact j).1,
        map_add, map_smul, map_smul, eigenSubspaceVec_eq, signalProj_mulVec_prodState hG]
      have hperp0 : (-Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
          (Real.sqrt (1 - hH.eigenvalues j ^ 2) : ℂ)) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (eigenSubspacePerp G S U hH j) = 0 := by
        by_cases hlt : |hH.eigenvalues j| < 1
        · rw [(hblk j).2.2 hlt, smul_zero]
        · have hlam2 : hH.eigenvalues j ^ 2 = 1 := by
            have : |hH.eigenvalues j| = 1 :=
              le_antisymm (abs_eigenvalues_le_one hH hH_norm j) (not_lt.mp hlt)
            rw [← sq_abs, this, one_pow]
          simp [hlam2]
      rw [hperp0, add_zero]
      have hHv : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
          (hH.eigenvalues j : ℂ) • hH.eigenvectorBasis j := by
        ext i
        rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis j, PiLp.smul_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hHv]
      ext p
      simp [prodState_apply, mul_left_comm]
    exact eq_of_prodState_eq_left hG h1
  exact Matrix.toEuclideanCLM.injective hlin

/-- Counterexample witnessing the sign discrepancy in the literal formula
`Z_φ^{lit} = (1 + e^{-iφ})|G⟩⟨G| - I` printed at `main.tex:466`: on `|1⟩ ∈ H_G^⊥` at `φ = 0`,
`Z_0^{lit}` acts by `-1` rather than `+1` (contradicting Eq. 12 `main.tex:468`), and conjugating
`W = [[0, -1], [1, 0]]` at `φ = π/2` flips the off-diagonal sign to `-1` (`W_{-π/2}`) rather than
leaving `W = W_{π/2}` invariant (Eq. 11 `main.tex:454`). -/
theorem literal_phaseReflection_counterexample :
    let G : EuclideanSpace ℂ (Fin 2) := ket (0 : Fin 2)
    let vPerp : EuclideanSpace ℂ (Fin 2 × Fin 1) := prodState (ket (1 : Fin 2)) (ket (0 : Fin 1))
    let W : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
      (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 1 then (-1 : ℂ)
        else if i = 1 ∧ j = 0 then 1 else 0) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflectionLit (Fin 1) G 0) vPerp = -vPerp ∧
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflectionLit (Fin 1) G 0) vPerp ≠ vPerp ∧
    (phaseReflectionLit (Fin 1) G (Real.pi / 2 - Real.pi / 2) * W *
        phaseReflectionLit (Fin 1) G (-(Real.pi / 2) + Real.pi / 2)) ((1 : Fin 2), (0 : Fin 1))
        ((0 : Fin 2), (0 : Fin 1)) = -1 := by
  dsimp only
  set G : EuclideanSpace ℂ (Fin 2) := ket (0 : Fin 2)
  set vPerp : EuclideanSpace ℂ (Fin 2 × Fin 1) := prodState (ket (1 : Fin 2)) (ket (0 : Fin 1))
  have hproj0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj (Fin 1) G) vPerp = 0 := by
    ext ⟨a, i⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, signalProj_apply,
      vPerp, prodState_apply, G, ket, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases a <;> fin_cases i <;> simp
  have hv_act : Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflectionLit (Fin 1) G 0) vPerp = -vPerp :=
    phaseReflectionLit_mulVec_of_proj_eq_zero G 0 hproj0
  have hv_ne : (-vPerp : EuclideanSpace ℂ (Fin 2 × Fin 1)) ≠ vPerp := by
    intro h
    have h1 := congr_arg (fun u : EuclideanSpace ℂ (Fin 2 × Fin 1) => u.ofLp (1, 0)) h
    simp [vPerp, prodState_apply, ket] at h1
    norm_num at h1
  refine ⟨hv_act, hv_act.symm ▸ hv_ne, ?_⟩
  have h0 : Real.pi / 2 - Real.pi / 2 = 0 := sub_self _
  have h0' : -(Real.pi / 2) + Real.pi / 2 = 0 := neg_add_cancel _
  rw [h0, h0']
  simp only [Matrix.mul_apply, phaseReflectionLit_apply, signalProj_apply,
    Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, G, ket,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  norm_num

end PhasedIterateLemma

end Papers.arxiv_1610_06546
