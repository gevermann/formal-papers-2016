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

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Qubitization of Normal Operators (Appendix A)

Formalizes Appendix A (`Sec:NormalOperators`, `main.tex:625-669`) of Guang Hao Low and
Isaac L. Chuang, *"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`).

## Main results

* `normal_polar_decomposition` (`main.tex:628-631`): any normal matrix `H` (`Hᴴ H = H Hᴴ`)
  admits a commuting polar decomposition `H = H_U H_H` with unitary `H_U` and positive
  semidefinite `H_H`.
* `normal_alternating_iterate_subspace` (`main.tex:634-667`, Eq. 25): alternating phased
  iterates `W_{φ+}` and `W_{φ-}` map between the 2D invariant subspaces
  `span{|G,ψ⟩, |G_-^⊥⟩}` and `span{|G,ψ⟩, |G_+^⊥⟩}` with the exact `2 × 2` matrices of Eq. (25).
-/

public section

open scoped ComplexOrder Matrix ComplexConjugate
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

section NormalOperators

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]

/-- A matrix `H` commuting with a Hermitian matrix `M` commutes with every spectral function
`hermitianFunc hM f`. -/
private theorem commute_hermitianFunc_of_commute {H M : Matrix σ σ ℂ} (hM : M.IsHermitian)
    (hcomm : H * M = M * H) (f : ℝ → ℂ) :
    H * hermitianFunc hM f = hermitianFunc hM f * H := by
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (H * hermitianFunc hM f) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianFunc hM f * H) := by
    refine ContinuousLinearMap.coe_inj.mp ?_
    refine hM.eigenvectorBasis.toBasis.ext fun j => ?_
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (H * hermitianFunc hM f) (hM.eigenvectorBasis j) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianFunc hM f * H) (hM.eigenvectorBasis j)
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    rw [hermitianFunc_mulVec_eigenvectorBasis, map_smul]
    set w := Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j)
    have hw_exp : w = ∑ k : σ, inner ℂ (hM.eigenvectorBasis k) w • hM.eigenvectorBasis k :=
      (hM.eigenvectorBasis.sum_repr' w).symm
    have hMw : Matrix.toEuclideanCLM (𝕜 := ℂ) M w = (hM.eigenvalues j : ℂ) • w := by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (M * H) (hM.eigenvectorBasis j) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (H * M) (hM.eigenvectorBasis j) := by rw [hcomm]
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h1
      change Matrix.toEuclideanCLM (𝕜 := ℂ) M w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) H (Matrix.toEuclideanCLM (𝕜 := ℂ) M (hM.eigenvectorBasis j))
        at h1
      have hMj : Matrix.toEuclideanCLM (𝕜 := ℂ) M (hM.eigenvectorBasis j) =
          (hM.eigenvalues j : ℂ) • hM.eigenvectorBasis j := by
        ext i
        rw [Matrix.ofLp_toEuclideanCLM, hM.mulVec_eigenvectorBasis j, PiLp.smul_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [h1, hMj, map_smul]
    have hcoeff : ∀ k : σ, hM.eigenvalues k ≠ hM.eigenvalues j →
        inner ℂ (hM.eigenvectorBasis k) w = 0 := by
      intro k hk
      have h1 : inner ℂ (hM.eigenvectorBasis k) (Matrix.toEuclideanCLM (𝕜 := ℂ) M w) =
          (hM.eigenvalues j : ℂ) * inner ℂ (hM.eigenvectorBasis k) w := by
        rw [hMw, inner_smul_right]
      have h2 : inner ℂ (hM.eigenvectorBasis k) (Matrix.toEuclideanCLM (𝕜 := ℂ) M w) =
          (hM.eigenvalues k : ℂ) * inner ℂ (hM.eigenvectorBasis k) w := by
        have hadj : (Matrix.toEuclideanCLM (𝕜 := ℂ) M).adjoint =
            Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
          rw [toEuclideanCLM_adjoint, hM.eq]
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
        have hMk : Matrix.toEuclideanCLM (𝕜 := ℂ) M (hM.eigenvectorBasis k) =
            (hM.eigenvalues k : ℂ) • hM.eigenvectorBasis k := by
          ext i
          rw [Matrix.ofLp_toEuclideanCLM, hM.mulVec_eigenvectorBasis k, PiLp.smul_apply,
            Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [hMk, inner_smul_left]
        simp
      have hdiff : ((hM.eigenvalues k : ℂ) - (hM.eigenvalues j : ℂ)) *
          inner ℂ (hM.eigenvectorBasis k) w = 0 := by
        linear_combination h2.symm.trans h1
      have hne : (hM.eigenvalues k : ℂ) - (hM.eigenvalues j : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne hk)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    conv_rhs => rw [hw_exp]
    rw [map_sum]
    have hsum : ∑ k : σ, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianFunc hM f)
          (inner ℂ (hM.eigenvectorBasis k) w • hM.eigenvectorBasis k) =
        ∑ k : σ, (f (hM.eigenvalues j) * inner ℂ (hM.eigenvectorBasis k) w) •
          hM.eigenvectorBasis k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hermitianFunc_mulVec_eigenvectorBasis, smul_smul]
      by_cases hk : hM.eigenvalues k = hM.eigenvalues j
      · rw [hk, mul_comm]
      · rw [hcoeff k hk, zero_mul, mul_zero]
    rw [hsum]
    simp_rw [← smul_smul, ← Finset.smul_sum, ← hw_exp]
  exact Matrix.toEuclideanCLM.injective hlin

/-- **Appendix A (`Sec:NormalOperators`, `main.tex:628-631`): Commuting polar decomposition of a
normal matrix.** Any normal matrix `H` (`Hᴴ H = H Hᴴ`) decomposes as `H = H_U * H_H` where `H_U`
is unitary, `H_H` is positive semidefinite, and `H_U * H_H = H_H * H_U`. -/
theorem normal_polar_decomposition {H : Matrix σ σ ℂ} (hnorm : Hᴴ * H = H * Hᴴ) :
    ∃ (HU HH : Matrix σ σ ℂ),
      HU ∈ Matrix.unitaryGroup σ ℂ ∧
      HH.PosSemidef ∧
      H = HU * HH ∧
      HU * HH = HH * HU := by
  set M := Hᴴ * H
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self H
  have hM : M.IsHermitian := hM_psd.isHermitian
  have hM_eig_nonneg : ∀ j : σ, 0 ≤ hM.eigenvalues j := hM_psd.eigenvalues_nonneg
  have hHM : H * M = M * H := by
    dsimp only [M]
    rw [← Matrix.mul_assoc, ← hnorm, Matrix.mul_assoc]
  let fSqrtR : ℝ → ℝ := fun lam => Real.sqrt lam
  let fSqrt : ℝ → ℂ := fun lam => (fSqrtR lam : ℂ)
  let fInv : ℝ → ℂ := fun lam => if lam = 0 then 0 else ((Real.sqrt lam)⁻¹ : ℂ)
  let fZero : ℝ → ℂ := fun lam => if lam = 0 then 1 else 0
  set HH := hermitianFunc hM fSqrt
  set Minv := hermitianFunc hM fInv
  set P0 := hermitianFunc hM fZero
  set HU := H * Minv + P0
  have hHH_psd : HH.PosSemidef :=
    posSemidef_hermitianFunc_of_nonneg hM fun j => Real.sqrt_nonneg _
  have hHP0 : H * P0 = 0 := by
    have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (H * P0) = 0 := by
      refine ContinuousLinearMap.coe_inj.mp ?_
      refine hM.eigenvectorBasis.toBasis.ext fun j => ?_
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (H * P0) (hM.eigenvectorBasis j) = 0
      rw [map_mul, mul_apply_eq_comp]
      rw [hermitianFunc_mulVec_eigenvectorBasis]
      simp only [fZero]
      by_cases hj0 : hM.eigenvalues j = 0
      · simp only [hj0, ↓reduceIte, one_smul]
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j)‖ ^ 2 = 0 := by
          have hinner :
              ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j)‖ ^ 2 : ℝ) : ℂ) =
                inner ℂ (hM.eigenvectorBasis j)
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) M (hM.eigenvectorBasis j)) := by
            calc ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j)‖ ^ 2 : ℝ) : ℂ)
                = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j))
                    (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j)) := by
                  rw [inner_self_eq_norm_sq_to_K]; simp
              _ = inner ℂ (hM.eigenvectorBasis j)
                    (Matrix.toEuclideanCLM (𝕜 := ℂ) Hᴴ
                      (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hM.eigenvectorBasis j))) := by
                  rw [← toEuclideanCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]
              _ = inner ℂ (hM.eigenvectorBasis j)
                    (Matrix.toEuclideanCLM (𝕜 := ℂ) M (hM.eigenvectorBasis j)) := by
                  dsimp only [M]
                  rw [map_mul, mul_apply_eq_comp]
          have hMj : Matrix.toEuclideanCLM (𝕜 := ℂ) M (hM.eigenvectorBasis j) = 0 := by
            ext i
            rw [Matrix.ofLp_toEuclideanCLM, hM.mulVec_eigenvectorBasis j, hj0, zero_smul]
            rfl
          rw [hMj, inner_zero_right] at hinner
          exact Complex.ofReal_eq_zero.mp hinner
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) H
          (hM.eigenvectorBasis j))])
      · simp [hj0]
    exact Matrix.toEuclideanCLM.injective (hlin.trans (map_zero _).symm)
  have hP0_H : P0.IsHermitian :=
    isHermitian_hermitianFunc_of_star_eq hM fun j => by
      dsimp only [fZero]; split_ifs <;> simp
  have hMinv_H : Minv.IsHermitian :=
    isHermitian_hermitianFunc_of_star_eq hM fun j => by
      dsimp only [fInv]; split_ifs <;> simp
  have hMinv_HH : Minv * HH = 1 - P0 := by
    rw [← hermitianFunc_mul, ← hermitianFunc_one hM]
    have hsub : hermitianFunc hM (fun _ => 1) - P0 =
        hermitianFunc hM (fun lam => 1 - fZero lam) := by
      have hadd := hermitianFunc_add hM (fun lam => 1 - fZero lam) fZero
      have heq : (fun lam => 1 - fZero lam + fZero lam) = fun _ => 1 := by
        funext lam; ring
      rw [heq] at hadd
      exact (eq_sub_of_add_eq hadd.symm).symm
    rw [hsub]
    refine hermitianFunc_congr_eigenvalues hM fun i => ?_
    dsimp only [fInv, fSqrt, fSqrtR, fZero]
    by_cases h0 : hM.eigenvalues i = 0
    · simp [h0]
    · have hpos : 0 < hM.eigenvalues i := lt_of_le_of_ne (hM_eig_nonneg i) (Ne.symm h0)
      have hne : (Real.sqrt (hM.eigenvalues i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      simp [h0, inv_mul_cancel₀ hne]
  have hP0_HH : P0 * HH = 0 := by
    rw [← hermitianFunc_mul, ← hermitianFunc_zero hM]
    refine hermitianFunc_congr_eigenvalues hM fun i => ?_
    dsimp only [fZero, fSqrt, fSqrtR]
    by_cases hz : hM.eigenvalues i = 0 <;> simp [hz]
  have hH_eq : H = HU * HH := by
    dsimp only [HU]
    rw [add_mul, Matrix.mul_assoc, hMinv_HH, hP0_HH, add_zero, mul_sub, Matrix.mul_one, hHP0,
      sub_zero]
  have hcomm_U_H : HU * HH = HH * HU := by
    have hH_HH := commute_hermitianFunc_of_commute hM hHM fSqrt
    have hMinv_HH_comm : Minv * HH = HH * Minv := by
      rw [← hermitianFunc_mul, ← hermitianFunc_mul]
      congr 1; funext lam; ring
    have hP0_HH_comm : P0 * HH = HH * P0 := by
      rw [← hermitianFunc_mul, ← hermitianFunc_mul]
      congr 1; funext lam; ring
    dsimp only [HU]
    rw [add_mul, mul_add, Matrix.mul_assoc, hMinv_HH_comm, ← Matrix.mul_assoc, hH_HH,
      Matrix.mul_assoc, hP0_HH_comm]
  have hHU_unit : HU ∈ Matrix.unitaryGroup σ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    dsimp only [HU]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hMinv_H.eq, hP0_H.eq, add_mul, mul_add, mul_add]
    have h1 : Minv * Hᴴ * (H * Minv) = 1 - P0 := by
      have hMid : M = hermitianFunc hM (fun lam => (lam : ℂ)) := (hermitianFunc_id hM).symm
      calc Minv * Hᴴ * (H * Minv) = Minv * M * Minv := by simp only [M, Matrix.mul_assoc]
        _ = Minv * hermitianFunc hM (fun lam => (lam : ℂ)) * Minv := by nth_rw 1 [hMid]
        _ = hermitianFunc hM (fun lam => fInv lam * (lam : ℂ) * fInv lam) := by
            rw [← hermitianFunc_mul, ← hermitianFunc_mul]
        _ = 1 - P0 := by
            rw [← hMinv_HH, ← hermitianFunc_mul]
            refine hermitianFunc_congr_eigenvalues hM fun i => ?_
            dsimp only [fInv, fSqrt, fSqrtR]
            by_cases hz : hM.eigenvalues i = 0
            · simp [hz]
            · have hpos : 0 < hM.eigenvalues i := lt_of_le_of_ne (hM_eig_nonneg i) (Ne.symm hz)
              have hne : (Real.sqrt (hM.eigenvalues i) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
              have hsq : (Real.sqrt (hM.eigenvalues i) : ℂ) *
                  (Real.sqrt (hM.eigenvalues i) : ℂ) = (hM.eigenvalues i : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
              simp only [hz, ↓reduceIte]
              rw [← hsq]
              field_simp [hne]
    have h2 : Minv * Hᴴ * P0 = 0 := by
      have hH_P0_comm := commute_hermitianFunc_of_commute hM hHM fZero
      have hP0_H_zero : P0 * H = 0 := by rw [← hH_P0_comm, hHP0]
      have hHadj_P0 : Hᴴ * P0 = 0 := by
        have := congr_arg Matrix.conjTranspose hP0_H_zero
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hP0_H.eq] at this
        exact this
      rw [Matrix.mul_assoc, hHadj_P0, Matrix.mul_zero]
    have h3 : P0 * (H * Minv) = 0 := by
      have hH_P0_comm := commute_hermitianFunc_of_commute hM hHM fZero
      rw [← Matrix.mul_assoc, ← hH_P0_comm, hHP0, Matrix.zero_mul]
    have h4 : P0 * P0 = P0 := by
      rw [← hermitianFunc_mul]
      refine hermitianFunc_congr_eigenvalues hM fun i => ?_
      dsimp only [fZero]; split_ifs <;> simp
    rw [h1, h2, h3, h4]
    abel
  exact ⟨HU, HH, hHU_unit, hHH_psd, hH_eq, hcomm_U_H⟩

/-- **Appendix A (`Sec:NormalOperators`, `main.tex:634-667`): Alternating phased iterates for normal
signal operators.**
Given a unit ancilla `G`, unitary `U` on `α × σ`, and an eigenstate `ψ` of a normal signal operator
`H = ⟨G | U | G⟩` with `H ψ = (r * e^{iθ}) ψ` and `Hᴴ ψ = (r * e^{-iθ}) ψ` (`0 ≤ r < 1`), define
`|G_+^⊥⟩ = (r e^{iθ} |G,ψ⟩ - U |G,ψ⟩) / √(1 - r²)` and
`|G_-^⊥⟩ = (r e^{-iθ} |G,ψ⟩ - Uᴴ |G,ψ⟩) / √(1 - r²)`. Then the alternating phased iterates
`W_{φ+} = Z_{φ-π/2} R U Z_{-φ+π/2}` and `W_{φ-} = Z_{φ-π/2} R Uᴴ Z_{-φ+π/2}` map
`span{|G,ψ⟩, |G_-^⊥⟩} → span{|G,ψ⟩, |G_+^⊥⟩}` and `span{|G,ψ⟩, |G_+^⊥⟩} → span{|G,ψ⟩, |G_-^⊥⟩}`
with the exact `2 × 2` matrices of Eq. (25), so every even alternating product `W_{φ₂-} W_{φ₁+}`
preserves `span{|G,ψ⟩, |G_-^⊥⟩}`. -/
theorem normal_alternating_iterate_subspace
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {ψ : EuclideanSpace ℂ σ} {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U) ψ =
      ((r : ℂ) * Complex.exp (Complex.I * θ)) • ψ)
    (heigAdj : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)ᴴ ψ =
      ((r : ℂ) * Complex.exp (-Complex.I * θ)) • ψ)
    (φ : ℝ) :
    let g := Real.sqrt (1 - r ^ 2)
    let gVec := prodState G ψ
    let gPlus := ((g : ℂ)⁻¹) •
      (((r : ℂ) * Complex.exp (Complex.I * θ)) • gVec -
        Matrix.toEuclideanCLM (𝕜 := ℂ) U gVec)
    let gMinus := ((g : ℂ)⁻¹) •
      (((r : ℂ) * Complex.exp (-Complex.I * θ)) • gVec -
        Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ gVec)
    let Wp := phasedIterate G (signalReflection σ G * U) φ
    let Wm := phasedIterate G (signalReflection σ G * Uᴴ) φ
    Matrix.toEuclideanCLM (𝕜 := ℂ) Wp gVec =
        ((r : ℂ) * Complex.exp (Complex.I * θ)) • gVec +
          (-Complex.I * Complex.exp (Complex.I * φ) * (g : ℂ)) • gPlus ∧
    Matrix.toEuclideanCLM (𝕜 := ℂ) Wp gMinus =
        (-Complex.I * Complex.exp (-Complex.I * φ) * (g : ℂ)) • gVec +
          ((r : ℂ) * Complex.exp (-Complex.I * θ)) • gPlus ∧
    Matrix.toEuclideanCLM (𝕜 := ℂ) Wm gVec =
        ((r : ℂ) * Complex.exp (-Complex.I * θ)) • gVec +
          (-Complex.I * Complex.exp (Complex.I * φ) * (g : ℂ)) • gMinus ∧
    Matrix.toEuclideanCLM (𝕜 := ℂ) Wm gPlus =
        (-Complex.I * Complex.exp (-Complex.I * φ) * (g : ℂ)) • gVec +
          ((r : ℂ) * Complex.exp (Complex.I * θ)) • gMinus := by
  dsimp only
  set g := Real.sqrt (1 - r ^ 2)
  set gVec := prodState G ψ
  set lamP : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  set lamM : ℂ := (r : ℂ) * Complex.exp (-Complex.I * θ)
  set rawP := lamP • gVec - Matrix.toEuclideanCLM (𝕜 := ℂ) U gVec
  set rawM := lamM • gVec - Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ gVec
  set gPlus := ((g : ℂ)⁻¹) • rawP
  set gMinus := ((g : ℂ)⁻¹) • rawM
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hpos
  have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  have hgsq : (g : ℂ) * (g : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  have hlamPM : lamP * lamM = (r : ℂ) ^ 2 := by
    dsimp only [lamP, lamM]
    calc (r : ℂ) * Complex.exp (Complex.I * θ) * ((r : ℂ) * Complex.exp (-Complex.I * θ))
        = (r : ℂ) ^ 2 * (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by ring
      _ = (r : ℂ) ^ 2 := by rw [← Complex.exp_add]; simp
  have hcoeff : lamP * lamM - 1 = (-(g : ℂ)) * (g : ℂ) := by
    rw [hlamPM, neg_mul, hgsq]
    push_cast
    ring
  have hprojP : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) gPlus = 0 := by
    dsimp only [gPlus, rawP]
    rw [map_smul, map_sub, map_smul, signalProj_mulVec_prodState hG,
      signalProj_mulVec_apply_prodState, heig]
    have hsm : prodState G (lamP • ψ) = lamP • gVec := by
      ext p; simp [gVec, prodState_apply, mul_left_comm]
    rw [hsm, sub_self, smul_zero]
  have hprojM : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) gMinus = 0 := by
    dsimp only [gMinus, rawM]
    rw [map_smul, map_sub, map_smul, signalProj_mulVec_prodState hG,
      signalProj_mulVec_apply_prodState, ← signalOp_conjTranspose, heigAdj]
    have hsm : prodState G (lamM • ψ) = lamM • gVec := by
      ext p; simp [gVec, prodState_apply, mul_left_comm]
    rw [hsm, sub_self, smul_zero]
  have hRg : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) gVec = gVec :=
    signalReflection_mulVec_prodState hG ψ
  have hRP : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) gPlus = -gPlus :=
    signalReflection_mulVec_of_proj_eq_zero G hprojP
  have hRM : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) gMinus = -gMinus :=
    signalReflection_mulVec_of_proj_eq_zero G hprojM
  have hUg : Matrix.toEuclideanCLM (𝕜 := ℂ) U gVec = lamP • gVec - (g : ℂ) • gPlus := by
    dsimp only [gPlus, rawP]
    rw [smul_smul, mul_inv_cancel₀ hg_ne, one_smul]
    abel
  have hUdg : Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ gVec = lamM • gVec - (g : ℂ) • gMinus := by
    dsimp only [gMinus, rawM]
    rw [smul_smul, mul_inv_cancel₀ hg_ne, one_smul]
    abel
  have hUUd : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUdU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUgM : Matrix.toEuclideanCLM (𝕜 := ℂ) U gMinus = (-(g : ℂ)) • gVec - lamM • gPlus := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) U (lamM • gVec - (g : ℂ) • gMinus) = gVec := by
      rw [← hUdg]
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (U * Uᴴ) gVec = gVec := by
        rw [hUUd, map_one, one_apply_eq_self]
      rw [map_mul, mul_apply_eq_comp] at hmul
      exact hmul
    rw [map_sub, map_smul, map_smul, hUg] at h1
    have h2 : (g : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) U gMinus =
        (g : ℂ) • ((-(g : ℂ)) • gVec - lamM • gPlus) := by
      calc (g : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) U gMinus
          = lamM • (lamP • gVec - (g : ℂ) • gPlus) - gVec := by nth_rw 2 [← h1]; abel
        _ = (lamP * lamM - 1) • gVec - ((g : ℂ) * lamM) • gPlus := by module
        _ = ((-(g : ℂ)) * (g : ℂ)) • gVec - ((g : ℂ) * lamM) • gPlus := by rw [hcoeff]
        _ = (g : ℂ) • ((-(g : ℂ)) • gVec - lamM • gPlus) := by module
    exact smul_right_injective _ hg_ne h2
  have hUdgP : Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ gPlus = (-(g : ℂ)) • gVec - lamP • gMinus := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ (lamP • gVec - (g : ℂ) • gPlus) = gVec := by
      rw [← hUg]
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * U) gVec = gVec := by
        rw [hUdU, map_one, one_apply_eq_self]
      rw [map_mul, mul_apply_eq_comp] at hmul
      exact hmul
    rw [map_sub, map_smul, map_smul, hUdg] at h1
    have h2 : (g : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ gPlus =
        (g : ℂ) • ((-(g : ℂ)) • gVec - lamP • gMinus) := by
      calc (g : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ gPlus
          = lamP • (lamM • gVec - (g : ℂ) • gMinus) - gVec := by nth_rw 2 [← h1]; abel
        _ = (lamP * lamM - 1) • gVec - ((g : ℂ) * lamP) • gMinus := by module
        _ = ((-(g : ℂ)) * (g : ℂ)) • gVec - ((g : ℂ) * lamP) • gMinus := by rw [hcoeff]
        _ = (g : ℂ) • ((-(g : ℂ)) • gVec - lamP • gMinus) := by module
    exact smul_right_injective _ hg_ne h2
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
  have hcc : ∀ z : ℂ,
      Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ)) * z *
        Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) = z := fun z => by
    calc _ = z * (Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ))) := by ring
      _ = z := by rw [hphase_cancel, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phasedIterate_eq, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (φ - Real.pi / 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (-φ + Real.pi / 2)) gVec))) = _
    rw [phaseReflection_mulVec_prodState hG, map_smul, map_smul, map_smul, hUg, map_sub,
      map_smul, map_smul, hRg, hRP, smul_neg, sub_neg_eq_add, map_add, map_smul, map_smul,
      phaseReflection_mulVec_prodState hG, phaseReflection_mulVec_of_proj_eq_zero G _ hprojP,
      smul_add, smul_smul, smul_smul, smul_smul, hcc, hphase_pos]
  · rw [phasedIterate_eq, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (φ - Real.pi / 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (-φ + Real.pi / 2)) gMinus))) = _
    rw [phaseReflection_mulVec_of_proj_eq_zero G _ hprojM, hUgM, map_sub, map_smul, map_smul,
      hRg, hRP, smul_neg, sub_neg_eq_add, map_add, map_smul, map_smul,
      phaseReflection_mulVec_prodState hG, phaseReflection_mulVec_of_proj_eq_zero G _ hprojP,
      smul_smul]
    congr 2
    calc -(g : ℂ) * Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))
        = (-Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))) * (g : ℂ) := by ring
      _ = -Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) * (g : ℂ) := by rw [hphase_neg]
  · rw [phasedIterate_eq, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (φ - Real.pi / 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (-φ + Real.pi / 2)) gVec))) = _
    rw [phaseReflection_mulVec_prodState hG, map_smul, map_smul, map_smul, hUdg, map_sub,
      map_smul, map_smul, hRg, hRM, smul_neg, sub_neg_eq_add, map_add, map_smul, map_smul,
      phaseReflection_mulVec_prodState hG, phaseReflection_mulVec_of_proj_eq_zero G _ hprojM,
      smul_add, smul_smul, smul_smul, smul_smul, hcc, hphase_pos]
  · rw [phasedIterate_eq, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (φ - Real.pi / 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G (-φ + Real.pi / 2)) gPlus))) = _
    rw [phaseReflection_mulVec_of_proj_eq_zero G _ hprojP, hUdgP, map_sub, map_smul, map_smul,
      hRg, hRM, smul_neg, sub_neg_eq_add, map_add, map_smul, map_smul,
      phaseReflection_mulVec_prodState hG, phaseReflection_mulVec_of_proj_eq_zero G _ hprojM,
      smul_smul]
    congr 2
    calc -(g : ℂ) * Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))
        = (-Complex.exp (-Complex.I * ((φ - Real.pi / 2 : ℝ) : ℂ))) * (g : ℂ) := by ring
      _ = -Complex.I * Complex.exp (-Complex.I * (φ : ℂ)) * (g : ℂ) := by rw [hphase_neg]

end NormalOperators

end Papers.arxiv_1610_06546
