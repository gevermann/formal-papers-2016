module

/- Source paper attribution (adapted work):
   Adapted from: Haishan Ye, Luo Luo, Zhihua Zhang, "Revisiting Sub-sampled Newton Methods",
   arXiv:1608.02875v2, https://arxiv.org/abs/1608.02875. Copyright (c) 2016 Haishan Ye, Luo Luo,
   Zhihua Zhang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02875.UnifyingFramework

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Regularized Sub-sampled Newton Methods (`NewSamp` and `RegSubNewton`)

Formalization of Section 5.2 and Appendices A and C of *Revisiting Sub-sampled Newton Methods*
(`arXiv:1608.02875v2`, submitted 2016-09-05):

1. **`NewSamp` (Algorithm 7, Theorem 8)**:
   `newSampCutoff`, `newSampCutoff_eq`,
   `newSampHessian`, `newSampHessian_def`,
   `newSampHessian_apply_eigenvector_lt`,
   `newSampHessian_apply_eigenvector_ge`,
   `newSampHessian_posDef`, `l2_opNorm_newSampHessian_inv`,
   `l2_opNorm_one_sub_mul_newSampHessian_inv`,
   `newSampXi`, `newSampXi_def`,
   `newSamp_gamma_le`, `newSampSingleStep_probReal`,
   `newSamp_finiteHorizon_probReal`,
   `newSamp_finiteHorizon_linearQuadratic_probReal`.
2. **Regularized Sub-sampled Newton (Algorithm 8, Theorem 9)**:
   `regSubHessian`, `regSubHessian_def`,
   `regSubHessian_posDef`, `regSubHessian_spectral_bounds`,
   `regSubXi`, `regSubXi_def`,
   `regSubNewtonSingleStep_probReal`,
   `regSubNewton_finiteHorizon_probReal`,
   `regSubNewton_finiteHorizon_linearQuadratic_probReal`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`):
- Sec. 5.2 & App. A/C (Algorithm 7, Theorem 8): `newSampCutoff`,
  `newSampHessian`, `newSampXi`, `newSampSingleStep_probReal`,
  `newSamp_finiteHorizon_probReal`, `newSamp_finiteHorizon_linearQuadratic_probReal`.
- Sec. 5.2 & App. A/C (Algorithm 8, Theorem 9):
  `regSubHessian`, `regSubXi`, `regSubNewtonSingleStep_probReal`,
  `regSubNewton_finiteHorizon_probReal`, `regSubNewton_finiteHorizon_linearQuadratic_probReal`.

## Formalization Notes

Sec. 5.2 (Theorem 8) and App. C (line 999): the operator deviation identity
`‖I - H_S [H^{(t)}]^{-1}‖ = 1 - η^{(t)} λ_p / λ_{r+1}` and the convergence condition
`ξ^{(t)} < 1` require `0 < η^{(t)} ≤ 1`; for `η^{(t)} > 1`, `|1 - η^{(t)}|` violates the bound
and iterates can diverge even when `ξ^{(t)} < 1` (see `README.md`, Note 5).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. NewSamp (Algorithm 7, Theorem 8) -/

section NewSampSection

private lemma cfc_posDef_of_pos {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian)
    {g : ℝ → ℝ} (hg : ∀ i, 0 < g (hH.eigenvalues i)) : (cfc g H).PosDef := by
  rw [hH.cfc_eq g, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  exact Unitary.isUnit_coe.posDef_star_right_conjugate_iff.mpr
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ by simpa using hg i)

private lemma cfc_l2_opNorm_eq {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian)
    (g : ℝ → ℝ) : ‖cfc g H‖ = ‖fun i : Fin p ↦ g (hH.eigenvalues i)‖ := by
  rw [hH.cfc_eq g, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ),
    Matrix.l2_opNorm_unitary_conj hH.eigenvectorUnitary,
    show (RCLike.ofReal (K := ℝ) ∘ g ∘ hH.eigenvalues) = fun i ↦ g (hH.eigenvalues i) from rfl]
  exact Matrix.l2_opNorm_diagonal _

/-- Spectral cutoff `λ_{r+1}` (0-indexed `r`) of a symmetric matrix `H`, defaulting to `0` if not
Hermitian. -/
def newSampCutoff {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (r : Fin p) : ℝ :=
  @dite ℝ H.IsHermitian (Classical.propDecidable _)
    (fun hH ↦ hH.eigenvalues₀ (r.cast (Fintype.card_fin p).symm)) (fun _ ↦ 0)

/-- Definitional evaluation of `newSampCutoff` for Hermitian matrices. -/
theorem newSampCutoff_eq {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian)
    (r : Fin p) :
    newSampCutoff H r = hH.eigenvalues₀ (r.cast (Fintype.card_fin p).symm) :=
  dite_eq_left hH

/-- `NewSamp` regularized subsampled Hessian
`η⁻¹ * (U_r (Λ_r - λ_{r+1} I) U_r^T + λ_{r+1} I)` via Hermitian functional calculus
`cfc (fun x ↦ η⁻¹ * max x (newSampCutoff H r)) H`. -/
def newSampHessian {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (r : Fin p) (η : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  cfc (fun x ↦ η⁻¹ * max x (newSampCutoff H r)) H

/-- Definitional unfolding of `newSampHessian`. -/
theorem newSampHessian_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (r : Fin p) (η : ℝ) :
    newSampHessian H r η = cfc (fun x ↦ η⁻¹ * max x (newSampCutoff H r)) H := by rfl

/-- On an eigenvector of `H` with index `k ≤ r`, `newSampHessian H r η` scales by `η⁻¹ * λ_k`. -/
theorem newSampHessian_apply_eigenvector_lt {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.IsHermitian) {r k : Fin p} (hk : k ≤ r) (η : ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    let k' : Fin (Fintype.card (Fin p)) := k.cast (Fintype.card_fin p).symm
    (newSampHessian H r η).toEuclideanLin (hH.eigenvectorBasis (e k')) =
      (η⁻¹ * hH.eigenvalues₀ k') • hH.eigenvectorBasis (e k') := by
  intro e k'
  have he (j : Fin (Fintype.card (Fin p))) : hH.eigenvalues (e j) = hH.eigenvalues₀ j := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have heig : H.toEuclideanLin (hH.eigenvectorBasis (e k')) =
      (hH.eigenvalues₀ k' : ℝ) • hH.eigenvectorBasis (e k') := by
    have hmul := hH.mulVec_eigenvectorBasis (e k')
    rw [he k'] at hmul
    exact WithLp.ofLp_injective 2 hmul
  have hk' : k' ≤ r.cast (Fintype.card_fin p).symm := hk
  rw [newSampHessian_def, newSampCutoff_eq hH,
    hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ heig]
  congr 1
  exact congrArg (η⁻¹ * ·) (show max _ _ = hH.eigenvalues₀ k' from
    max_eq_left (hH.eigenvalues₀_antitone hk'))

/-- On an eigenvector of `H` with index `r ≤ k`, `newSampHessian H r η` floors the eigenvalue
to `η⁻¹ * λ_{r+1}`. -/
theorem newSampHessian_apply_eigenvector_ge {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.IsHermitian) {r k : Fin p} (hk : r ≤ k) (η : ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    let k' : Fin (Fintype.card (Fin p)) := k.cast (Fintype.card_fin p).symm
    let r' : Fin (Fintype.card (Fin p)) := r.cast (Fintype.card_fin p).symm
    (newSampHessian H r η).toEuclideanLin (hH.eigenvectorBasis (e k')) =
      (η⁻¹ * hH.eigenvalues₀ r') • hH.eigenvectorBasis (e k') := by
  intro e k' r'
  have he (j : Fin (Fintype.card (Fin p))) : hH.eigenvalues (e j) = hH.eigenvalues₀ j := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have heig : H.toEuclideanLin (hH.eigenvectorBasis (e k')) =
      (hH.eigenvalues₀ k' : ℝ) • hH.eigenvectorBasis (e k') := by
    have hmul := hH.mulVec_eigenvectorBasis (e k')
    rw [he k'] at hmul
    exact WithLp.ofLp_injective 2 hmul
  have hk' : r' ≤ k' := hk
  rw [newSampHessian_def, newSampCutoff_eq hH,
    hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ heig]
  congr 1
  exact congrArg (η⁻¹ * ·) (show max _ _ = hH.eigenvalues₀ r' from
    max_eq_right (hH.eigenvalues₀_antitone hk'))

/-- Positive definiteness of `newSampHessian H r η` when `H` is Hermitian, `0 < λ_{r+1}(H)`, and
`0 < η`. -/
theorem newSampHessian_posDef {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian)
    {r : Fin p} (hr : 0 < hH.eigenvalues₀ (r.cast (Fintype.card_fin p).symm))
    {η : ℝ} (hη : 0 < η) : (newSampHessian H r η).PosDef := by
  rw [newSampHessian_def, newSampCutoff_eq hH]
  exact cfc_posDef_of_pos hH fun i ↦ mul_pos (inv_pos.mpr hη) (lt_of_lt_of_le hr (le_max_right _ _))

/-- Inverse spectral norm identity `‖(newSampHessian H r η)⁻¹‖ = η / λ_{r+1}(H)`. -/
theorem l2_opNorm_newSampHessian_inv {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian)
    {r : Fin p} (hr : 0 < hH.eigenvalues₀ (r.cast (Fintype.card_fin p).symm))
    {η : ℝ} (hη : 0 < η) :
    ‖(newSampHessian H r η)⁻¹‖ = η / hH.eigenvalues₀ (r.cast (Fintype.card_fin p).symm) := by
  let r' : Fin (Fintype.card (Fin p)) := r.cast (Fintype.card_fin p).symm
  have hcont : ContinuousOn (fun x : ℝ ↦ η⁻¹ * max x (hH.eigenvalues₀ r')) (spectrum ℝ H) :=
    Matrix.finite_real_spectrum.continuousOn _
  have hne : ∀ x ∈ spectrum ℝ H, η⁻¹ * max x (hH.eigenvalues₀ r') ≠ 0 := fun x _ ↦
    (mul_pos (inv_pos.mpr hη) (lt_of_lt_of_le hr (le_max_right _ _))).ne'
  have hinv : (newSampHessian H r η)⁻¹ =
      cfc (fun x ↦ (η⁻¹ * max x (hH.eigenvalues₀ r'))⁻¹) H := by
    rw [newSampHessian_def, newSampCutoff_eq hH, Matrix.nonsing_inv_eq_ringInverse,
      ← cfc_inv _ H hne hcont hH.isSelfAdjoint]
  rw [hinv, cfc_l2_opNorm_eq hH]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (div_pos hη hr).le).mpr fun i ↦ ?_) ?_
  · have hpos : 0 < η⁻¹ * max (hH.eigenvalues i) (hH.eigenvalues₀ r') :=
      mul_pos (inv_pos.mpr hη) (lt_of_lt_of_le hr (le_max_right _ _))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_inv, inv_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (le_max_right _ _)) hη.le
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    have he : hH.eigenvalues (e r') = hH.eigenvalues₀ r' := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hle := norm_le_pi_norm
      (fun i : Fin p ↦ (η⁻¹ * max (hH.eigenvalues i) (hH.eigenvalues₀ r'))⁻¹) (e r')
    rw [he, max_self, Real.norm_of_nonneg (by positivity)] at hle
    simpa only [mul_inv, inv_inv, div_eq_mul_inv] using hle

/-- Spectral error bound `‖1 - H * (newSampHessian H r η)⁻¹‖ ≤ 1 - η * λ_min(H) / λ_{r+1}(H)`
when `H.PosSemidef`, `0 < λ_{r+1}(H)`, and `0 < η ≤ 1`. -/
theorem l2_opNorm_one_sub_mul_newSampHessian_inv {p : ℕ} [NeZero p]
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef) {r : Fin p}
    (hr : 0 < hH.isHermitian.eigenvalues₀ (r.cast (Fintype.card_fin p).symm))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ‖1 - H * (newSampHessian H r η)⁻¹‖ ≤
      1 - η * hH.isHermitian.minEigenvalue /
        hH.isHermitian.eigenvalues₀ (r.cast (Fintype.card_fin p).symm) := by
  let r' : Fin (Fintype.card (Fin p)) := r.cast (Fintype.card_fin p).symm
  let lamR := hH.isHermitian.eigenvalues₀ r'
  have hcont : ContinuousOn (fun x : ℝ ↦ η⁻¹ * max x lamR) (spectrum ℝ H) :=
    Matrix.finite_real_spectrum.continuousOn _
  have hne : ∀ x ∈ spectrum ℝ H, η⁻¹ * max x lamR ≠ 0 := fun x _ ↦
    (mul_pos (inv_pos.mpr hη0) (lt_of_lt_of_le hr (le_max_right _ _))).ne'
  have hinv : (newSampHessian H r η)⁻¹ = cfc (fun x ↦ (η⁻¹ * max x lamR)⁻¹) H := by
    rw [newSampHessian_def, newSampCutoff_eq hH.isHermitian,
      Matrix.nonsing_inv_eq_ringInverse, ← cfc_inv _ H hne hcont hH.isHermitian.isSelfAdjoint]
  have hid : H * (newSampHessian H r η)⁻¹ = cfc (fun x ↦ x * (η⁻¹ * max x lamR)⁻¹) H := by
    rw [hinv, hH.isHermitian.mul_cfc]
  have hdiff : 1 - H * (newSampHessian H r η)⁻¹ =
      cfc (fun x ↦ 1 - x * (η⁻¹ * max x lamR)⁻¹) H := by
    rw [hid, ← cfc_const_one ℝ H hH.isHermitian.isSelfAdjoint,
      ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) _ H
        (Matrix.finite_real_spectrum.continuousOn _)
        (Matrix.finite_real_spectrum.continuousOn _)]
  have hmin_nn : 0 ≤ hH.isHermitian.minEigenvalue :=
    (hH.isHermitian.posSemidef_iff_minEigenvalue_nonneg).mp hH
  have hmin_le : hH.isHermitian.minEigenvalue ≤ lamR :=
    hH.isHermitian.minEigenvalue_le_eigenvalues₀ r'
  have hbd_nn : 0 ≤ 1 - η * hH.isHermitian.minEigenvalue / lamR := by
    have hfrac : η * hH.isHermitian.minEigenvalue / lamR ≤ 1 * 1 := by
      rw [mul_one, div_le_one hr]
      exact (mul_le_mul_of_nonneg_right hη1 hmin_nn).trans (by linarith)
    linarith
  rw [hdiff, cfc_l2_opNorm_eq hH.isHermitian, pi_norm_le_iff_of_nonneg hbd_nn]
  intro i
  have hxi_ge : hH.isHermitian.minEigenvalue ≤ hH.isHermitian.eigenvalues i :=
    hH.isHermitian.minEigenvalue_le_eigenvalues i
  have hval_nonneg : 0 ≤ 1 - hH.isHermitian.eigenvalues i *
      (η⁻¹ * max (hH.isHermitian.eigenvalues i) lamR)⁻¹ := by
    have hle1 : hH.isHermitian.eigenvalues i / max (hH.isHermitian.eigenvalues i) lamR ≤ 1 :=
      (div_le_one (lt_of_lt_of_le hr (le_max_right _ _))).mpr (le_max_left _ _)
    have hmul_le : η * (hH.isHermitian.eigenvalues i /
        max (hH.isHermitian.eigenvalues i) lamR) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle1 hη0.le).trans (by linarith)
    rw [mul_inv, inv_inv]
    linarith [show hH.isHermitian.eigenvalues i *
        (η * (max (hH.isHermitian.eigenvalues i) lamR)⁻¹) =
        η * (hH.isHermitian.eigenvalues i / max (hH.isHermitian.eigenvalues i) lamR) by ring]
  rw [Real.norm_of_nonneg hval_nonneg, mul_inv, inv_inv]
  have h1 : hH.isHermitian.minEigenvalue / lamR ≤
      hH.isHermitian.eigenvalues i / max (hH.isHermitian.eigenvalues i) lamR := by
    by_cases hcmp : lamR ≤ hH.isHermitian.eigenvalues i
    · rw [max_eq_left hcmp, div_self (hr.trans_le hcmp).ne']
      exact (div_le_one hr).mpr hmin_le
    · push Not at hcmp
      rw [max_eq_right hcmp.le]
      exact div_le_div_of_nonneg_right hxi_ge hr.le
  linarith [mul_le_mul_of_nonneg_left h1 hη0.le,
    show hH.isHermitian.eigenvalues i * (η * (max (hH.isHermitian.eigenvalues i) lamR)⁻¹) =
      η * (hH.isHermitian.eigenvalues i / max (hH.isHermitian.eigenvalues i) lamR) by ring,
    show η * (hH.isHermitian.minEigenvalue / lamR) =
      η * hH.isHermitian.minEigenvalue / lamR by ring]

/-- Contraction quantity `ξ^{(t)} = 1 - η * λ_p / λ_{r+1} + η * (4K / λ_{r+1}) √(log(2p/δ)/|S|)`
in Theorem 8. -/
def newSampXi (K σMin lamR δ η : ℝ) (p sCard : ℕ) : ℝ :=
  1 - η * σMin / lamR +
    η * (4 * K / lamR) * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))

/-- Definitional unfolding of `newSampXi`. -/
theorem newSampXi_def (K σMin lamR δ η : ℝ) (p sCard : ℕ) :
    newSampXi K σMin lamR δ η p sCard =
      1 - η * σMin / lamR +
        η * (4 * K / lamR) * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ)) := by rfl

/-- Deterministic `NewSamp` residual bound from operator concentration `‖H_S - ∇²F‖ ≤ err`. -/
theorem newSamp_gamma_le {p : ℕ} [NeZero p] {A H_S : Matrix (Fin p) (Fin p) ℝ}
    (hH_psd : H_S.PosSemidef) {r : Fin p}
    (hr : 0 < hH_psd.isHermitian.eigenvalues₀ (r.cast (Fintype.card_fin p).symm))
    {η err : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (herr : ‖H_S - A‖ ≤ err) :
    (newSampHessian H_S r η).PosDef ∧
      ‖(A - newSampHessian H_S r η) * (newSampHessian H_S r η)⁻¹‖ ≤
        1 - η * H_S.lambdaMin / hH_psd.isHermitian.eigenvalues₀ (r.cast (Fintype.card_fin p).symm) +
          η * err / hH_psd.isHermitian.eigenvalues₀ (r.cast (Fintype.card_fin p).symm) := by
  let r' : Fin (Fintype.card (Fin p)) := r.cast (Fintype.card_fin p).symm
  let H := newSampHessian H_S r η
  have hpd := newSampHessian_posDef hH_psd.isHermitian hr hη0
  have hlam : H_S.lambdaMin = hH_psd.isHermitian.minEigenvalue :=
    lambdaMin_eq_minEigenvalue hH_psd.isHermitian
  have hinv_norm := l2_opNorm_newSampHessian_inv hH_psd.isHermitian hr hη0
  have hI_norm := l2_opNorm_one_sub_mul_newSampHessian_inv hH_psd hr hη0 hη1
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hpd.isUnit
  have hsplit : (A - H) * H⁻¹ = (A - H_S) * H⁻¹ - (1 - H_S * H⁻¹) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_nonsing_inv H hH_det]; abel
  refine ⟨hpd, ?_⟩
  calc ‖(A - H) * H⁻¹‖
      = ‖(A - H_S) * H⁻¹ - (1 - H_S * H⁻¹)‖ := congrArg norm hsplit
    _ ≤ ‖(A - H_S) * H⁻¹‖ + ‖1 - H_S * H⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖A - H_S‖ * ‖H⁻¹‖ +
          (1 - η * hH_psd.isHermitian.minEigenvalue / hH_psd.isHermitian.eigenvalues₀ r') :=
        add_le_add (Matrix.l2_opNorm_mul _ _) hI_norm
    _ ≤ err * (η / hH_psd.isHermitian.eigenvalues₀ r') +
          (1 - η * H_S.lambdaMin / hH_psd.isHermitian.eigenvalues₀ r') := by
        rw [norm_sub_rev, hinv_norm, hlam]
        gcongr
    _ = 1 - η * H_S.lambdaMin / hH_psd.isHermitian.eigenvalues₀ r' +
          η * err / hH_psd.isHermitian.eigenvalues₀ r' := by ring

/-- **Theorem 8 (`NewSamp`, single-step `1 - δ` bound)**: with probability at least `1 - δ`,
whenever `0 < λ_{r+1}(H_S)`, the `NewSamp` preconditioner `H` is positive definite and
`‖(∇² F(x) - H) * H⁻¹‖ ≤ newSampXi K (H_S.lambdaMin) (newSampCutoff H_S r) δ η p sCard`. -/
theorem newSampSingleStep_probReal {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (r : Fin p) {K δ η : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) x).PosSemidef)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hs : 1 ≤ sCard) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | 0 < newSampCutoff (subsampledHessian f x ω) r →
        let H := newSampHessian (subsampledHessian f x ω) r η
        H.PosDef ∧
          ‖(hessianMatrix (finiteSumObj f) x - H) * H⁻¹‖ ≤
            newSampXi K (subsampledHessian f x ω).lambdaMin
              (newSampCutoff (subsampledHessian f x ω) r) δ η p sCard} := by
  have hconc := probReal_norm_subsampledHessian_sub_le_sqrt hf_diff hg_diff hK hK0 hδ0 hδ1 hs
  refine hconc.trans (measureReal_mono fun ω hω hr ↦ ?_)
  have hS_psd := posSemidef_subsampledHessian hpsd ω
  rw [newSampCutoff_eq hS_psd.isHermitian] at hr ⊢
  obtain ⟨hpd, hle⟩ := newSamp_gamma_le hS_psd hr hη0 hη1 hω
  refine ⟨hpd, hle.trans_eq ?_⟩
  rw [newSampXi_def]; ring

private lemma newSamp_eps_lt_sigma {K σ δ : ℝ} {p sCard : ℕ} (hp : p ≠ 0) (hK0 : 0 < K)
    (hσ0 : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    2 * (4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))) < σ ∧
      (4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))) ≤ σ := by
  have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp)
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) / δ) :=
    Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))
  have hs_pos : (0 : ℝ) < sCard := lt_of_lt_of_le (by positivity) hs_card.le
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  have hε_nn : 0 ≤ εBern := by positivity
  have h4ε_sq : (2 * εBern) ^ 2 < σ ^ 2 := by
    have hsq : εBern ^ 2 = 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ) := by
      dsimp only [εBern]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hs_pos.le)]; ring
    rw [show (2 * εBern) ^ 2 = 4 * εBern ^ 2 by ring, hsq, ← mul_div_assoc, div_lt_iff₀ hs_pos]
    calc 4 * (16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ))
        = (64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2) * σ ^ 2 := by
          field_simp [hσ0.ne']; ring
      _ < (sCard : ℝ) * σ ^ 2 := mul_lt_mul_of_pos_right hs_card (sq_pos_of_pos hσ0)
      _ = σ ^ 2 * (sCard : ℝ) := by ring
  have h2ε_lt : 2 * εBern < σ := by nlinarith
  exact ⟨h2ε_lt, by linarith⟩

private lemma newSamp_gammaBar_bound {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {y : EuclideanSpace ℝ (Fin p)}
    (r : Fin p) {K σ δ η : ℝ}
    (hK : HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) y).PosSemidef)
    (hf_diff : ∀ i : Fin n, ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (f i) z)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) y)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ))
    (ω : Fin sCard → Fin n)
    (hω : ‖subsampledHessian f y ω - hessianMatrix (finiteSumObj f) y‖ ≤
      4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))) :
    let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
    (newSampHessian (subsampledHessian f y ω) r η).PosDef ∧
      ‖(hessianMatrix (finiteSumObj f) y - newSampHessian (subsampledHessian f y ω) r η) *
          (newSampHessian (subsampledHessian f y ω) r η)⁻¹‖ ≤
        1 - η * (σ - 2 * εBern) / K := by
  let r' : Fin (Fintype.card (Fin p)) := r.cast (Fintype.card_fin p).symm
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  have h2ε_lt := (newSamp_eps_lt_sigma (NeZero.ne p) hK0 hσ0 hδ0 hδ1 hs_card).1
  have hS_psd := posSemidef_subsampledHessian hpsd ω
  have hA_symm : (hessianMatrix (finiteSumObj f) y).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_diff hg_diff]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) y) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
      fun i _ ↦ isSymm_hessianMatrix (hf_diff i) (hg_diff i)).smul _
  have hweyl := (Matrix.isHermitian_iff_isSymm.mpr hA_symm).abs_minEigenvalue_sub_le_l2_opNorm
    hS_psd.isHermitian
  rw [← lambdaMin_eq_minEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hA_symm),
    ← lambdaMin_eq_minEigenvalue hS_psd.isHermitian, norm_sub_rev] at hweyl
  have hmin_ge : σ - εBern ≤ (subsampledHessian f y ω).lambdaMin := by
    linarith [(abs_le.mp (hweyl.trans hω)).2, hasMinHessianEig_iff.mp hσ]
  have hlamR_ge : σ - εBern ≤ hS_psd.isHermitian.eigenvalues₀ r' :=
    hmin_ge.trans (by
      rw [lambdaMin_eq_minEigenvalue hS_psd.isHermitian]
      exact hS_psd.isHermitian.minEigenvalue_le_eigenvalues₀ r')
  have hlamR_pos : 0 < hS_psd.isHermitian.eigenvalues₀ r' := by
    linarith [show 0 ≤ εBern by positivity]
  have hlamR_le_K : hS_psd.isHermitian.eigenvalues₀ r' ≤ K := by
    have hle1 : hS_psd.isHermitian.eigenvalues₀ r' ≤ hS_psd.isHermitian.maxEigenvalue :=
      hS_psd.isHermitian.eigenvalues₀_le_maxEigenvalue r'
    rw [← hS_psd.l2_opNorm_eq_maxEigenvalue] at hle1
    exact hle1.trans (norm_subsampledHessian_le hK hK0.le ω)
  obtain ⟨hpd, hle⟩ := newSamp_gamma_le hS_psd hlamR_pos hη0 hη1 hω
  refine ⟨hpd, hle.trans ?_⟩
  have hdiv : (σ - 2 * εBern) / K ≤
      ((subsampledHessian f y ω).lambdaMin - εBern) / hS_psd.isHermitian.eigenvalues₀ r' := by
    calc (σ - 2 * εBern) / K
        ≤ ((subsampledHessian f y ω).lambdaMin - εBern) / K :=
          div_le_div_of_nonneg_right (by linarith) hK0.le
      _ ≤ ((subsampledHessian f y ω).lambdaMin - εBern) / hS_psd.isHermitian.eigenvalues₀ r' :=
          div_le_div_of_nonneg_left (by linarith) hlamR_pos hlamR_le_K
  have hmul := mul_le_mul_of_nonneg_left hdiv hη0.le
  linarith [show 1 - η * (subsampledHessian f y ω).lambdaMin / hS_psd.isHermitian.eigenvalues₀ r' +
      η * εBern / hS_psd.isHermitian.eigenvalues₀ r' =
      1 - η * (((subsampledHessian f y ω).lambdaMin - εBern) /
        hS_psd.isHermitian.eigenvalues₀ r') by ring,
    show 1 - η * (σ - 2 * εBern) / K = 1 - η * ((σ - 2 * εBern) / K) by ring]

private lemma newSamp_gammaBar_bounds {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ η : ℝ} (hK : HasComponentHessianBound f xStar K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) xStar σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    (let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
     let γbar := 1 - η * (σ - 2 * εBern) / K
     0 ≤ γbar ∧ γbar < 1) := by
  have h2ε := (newSamp_eps_lt_sigma (NeZero.ne p) hK0 hσ0 hδ0 hδ1 hs_card).1
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  have hminK := sigma_le_K_of_finiteSumObj (mem_of_mem_nhds hU) hf hK hK0.le hσ hσ0
  have hfrac : η * (σ - 2 * εBern) / K ≤ 1 := by
    rw [div_le_one hK0]
    exact (mul_le_mul_of_nonneg_right hη1 (sub_pos.mpr h2ε).le).trans
      (by linarith [show 0 ≤ εBern by positivity])
  have hpos : 0 < η * (σ - 2 * εBern) / K := div_pos (mul_pos hη0 (sub_pos.mpr h2ε)) hK0
  exact ⟨by linarith, by linarith⟩

private lemma finiteSumObj_bernstein_prob {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K δ : ℝ} (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 1 ≤ sCard)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ U) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {a | ‖subsampledHessian f y a - hessianMatrix (finiteSumObj f) y‖ ≤
        4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))} :=
  probReal_norm_subsampledHessian_sub_le_sqrt
    (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
      hz.differentiableAt (by norm_num))
    (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
    (hK y hy) hK0 hδ0 hδ1 hs

/-- **Theorem 8, Part 1 (`NewSamp`, finite-horizon `(1 - δ) ^ T` linear contraction)**:
under `64 * K ^ 2 * log (2 * p / δ) / σ ^ 2 < sCard` and `0 < η ≤ 1`, with probability at least
`(1 - δ) ^ T` all `T` iterates stay in `U` and contract linearly in `starNorm Hstar`. -/
theorem newSamp_finiteHorizon_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    (hpsd : ∀ i : Fin n, ∀ y ∈ U, (hessianMatrix (f i) y).PosSemidef)
    (r : Fin p) {K σ δ η : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hs : 1 ≤ sCard)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
     let γbar := 1 - η * (σ - 2 * εBern) / K
     let stepDir := fun y ω ↦ (newSampHessian (subsampledHessian f y ω) r η)⁻¹.toEuclideanLin
       (gradient F y)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n | ∀ t : Fin T,
             let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
             let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
             xt ∈ Metric.ball xStar r₁ ∧
               (newSampHessian (subsampledHessian f xt (ω t)) r η).PosDef ∧
               ‖(hessianMatrix F xt - newSampHessian (subsampledHessian f xt (ω t)) r η) *
                 (newSampHessian (subsampledHessian f xt (ω t)) r η)⁻¹‖ ≤ γbar ∧
               xnext = xt - stepDir xt (ω t) ∧
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  let γbar := 1 - η * (σ - 2 * εBern) / K
  obtain ⟨hγ0, hγ1⟩ := newSamp_gammaBar_bounds hU hf (hK xStar (mem_of_mem_nhds hU)) hK0
    (hσ xStar (mem_of_mem_nhds hU)) hσ0 hδ0 hδ1 hη0 hη1 hs_card
  have hmain := finiteSumObj_adaptive_finiteHorizon (T := T)
    (uniformIndexProductMeasure n sCard) hU hmin hf hσ hσ0 hδ1.le hγ0 hγ1
    (fun y a ↦ newSampHessian (subsampledHessian f y a) r η)
    (fun y a ↦ ‖subsampledHessian f y a - hessianMatrix (finiteSumObj f) y‖ ≤ εBern)
    (fun y hy ↦ finiteSumObj_bernstein_prob hf hK hK0 hδ0 hδ1 hs hy)
    (fun y hy a ha ↦ by
      have hgb := newSamp_gammaBar_bound r (hK y hy) hK0 (hσ y hy) hσ0
        (fun i ↦ hpsd i y hy)
        (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
          hz.differentiableAt (by norm_num))
        (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
        hδ0 hδ1 hη0 hη1 hs_card a ha
      exact ⟨hgb.1.isUnit, hgb.2⟩)
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hprob⟩ := hmain
  refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hprob hx₀).trans (measureReal_mono fun ω hω t ↦ ?_)⟩
  obtain ⟨hb, ha, hstep, hcontr⟩ := hω t
  have hgb := newSamp_gammaBar_bound r (hK _ (hr₁_U hb)) hK0 (hσ _ (hr₁_U hb)) hσ0
    (fun i ↦ hpsd i _ (hr₁_U hb))
    (fun i ↦ ((hf i _ (hr₁_U hb)).eventually (by norm_num)).mono fun _ hz ↦
      hz.differentiableAt (by norm_num))
    (fun i ↦ (hf i _ (hr₁_U hb)).hasFDerivAt_gradient.differentiableAt)
    hδ0 hδ1 hη0 hη1 hs_card (ω t) ha
  exact ⟨hb, hgb.1, hgb.2, hstep, hcontr⟩

/-- **Theorem 8, Part 2 (`NewSamp`, finite-horizon `(1 - δ) ^ T` linear-quadratic contraction)**:
adding `HasLipschitzHessianOn (finiteSumObj f) U L` yields `HasLinearQuadraticStep` at every step
`t < T` with probability at least `(1 - δ) ^ T`. -/
theorem newSamp_finiteHorizon_linearQuadratic_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    (hpsd : ∀ i : Fin n, ∀ y ∈ U, (hessianMatrix (f i) y).PosSemidef)
    (r : Fin p) {K σ δ η L : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L) (hs : 1 ≤ sCard)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
     let γbar := 1 - η * (σ - 2 * εBern) / K
     let stepDir := fun y ω ↦ (newSampHessian (subsampledHessian f y ω) r η)⁻¹.toEuclideanLin
       (gradient F y)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n | ∀ t : Fin T,
             let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
             let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
             HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  obtain ⟨hγ0, hγ1⟩ := newSamp_gammaBar_bounds hU hf (hK xStar (mem_of_mem_nhds hU)) hK0
    (hσ xStar (mem_of_mem_nhds hU)) hσ0 hδ0 hδ1 hη0 hη1 hs_card
  have hmain := finiteSumObj_adaptive_linearQuadratic (T := T)
    (uniformIndexProductMeasure n sCard) hU hmin hf hσ hσ0 hδ1.le hγ0 hγ1 hL0 hLip
    (fun y a ↦ newSampHessian (subsampledHessian f y a) r η)
    (fun y a ↦ ‖subsampledHessian f y a - hessianMatrix (finiteSumObj f) y‖ ≤ εBern)
    (fun y hy ↦ finiteSumObj_bernstein_prob hf hK hK0 hδ0 hδ1 hs hy)
    (fun y hy a ha ↦ by
      have hgb := newSamp_gammaBar_bound r (hK y hy) hK0 (hσ y hy) hσ0
        (fun i ↦ hpsd i y hy)
        (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
          hz.differentiableAt (by norm_num))
        (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
        hδ0 hδ1 hη0 hη1 hs_card a ha
      exact ⟨hgb.1.isUnit, hgb.2⟩)
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hprob⟩ := hmain
  exact ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hprob hx₀).trans (measureReal_mono fun ω hω t ↦ (hω t).2.2)⟩

end NewSampSection

/-! ### 2. Regularized Sub-sampled Newton (Algorithm 8, Theorem 9) -/

section RegSubNewtonSection

/-- Regularized subsampled Hessian `H + α • 1` (Algorithm 8). -/
def regSubHessian {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  H + α • 1

/-- Definitional unfolding of `regSubHessian`. -/
theorem regSubHessian_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) :
    regSubHessian H α = H + α • 1 := by rfl

/-- Regularized subsampled Hessian `H + α • 1` is positive definite for PSD `H` and `0 < α`. -/
theorem regSubHessian_posDef {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    {α : ℝ} (hα : 0 < α) : (regSubHessian H α).PosDef := by
  rw [regSubHessian_def, add_comm]
  exact (Matrix.PosDef.one.smul hα).add_posSemidef hH

/-- Inverse spectral norm and identity-deviation bounds for `regSubHessian H α` when `H.PosSemidef`
and `0 < α`. -/
theorem regSubHessian_spectral_bounds {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) {α : ℝ} (hα : 0 < α) :
    ‖(regSubHessian H α)⁻¹‖ ≤ (H.lambdaMin + α)⁻¹ ∧
      ‖1 - H * (regSubHessian H α)⁻¹‖ ≤ 1 - H.lambdaMin / (H.lambdaMin + α) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x + α) (spectrum ℝ H) :=
    Matrix.finite_real_spectrum.continuousOn _
  have hmin_nn : 0 ≤ H.lambdaMin := hH.lambdaMin_nonneg
  have hsum_pos : 0 < H.lambdaMin + α := add_pos_of_nonneg_of_pos hmin_nn hα
  have hreg_cfc : regSubHessian H α = cfc (fun x ↦ x + α) H := by
    rw [regSubHessian_def, cfc_add H (fun x : ℝ ↦ x) (fun _ ↦ α)
      (Matrix.finite_real_spectrum.continuousOn _)
      (Matrix.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ H hH.isHermitian.isSelfAdjoint,
      cfc_const α H hH.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hne : ∀ x ∈ spectrum ℝ H, x + α ≠ 0 := fun x hx ↦ by
    rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg i) hα).ne'
  have hinv_cfc : (regSubHessian H α)⁻¹ = cfc (fun x ↦ (x + α)⁻¹) H := by
    rw [hreg_cfc, Matrix.nonsing_inv_eq_ringInverse,
      ← cfc_inv _ H hne hcont hH.isHermitian.isSelfAdjoint]
  have hid_cfc : 1 - H * (regSubHessian H α)⁻¹ = cfc (fun x ↦ 1 - x * (x + α)⁻¹) H := by
    rw [hinv_cfc, hH.isHermitian.mul_cfc, ← cfc_const_one ℝ H hH.isHermitian.isSelfAdjoint,
      ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) _ H
        (Matrix.finite_real_spectrum.continuousOn _)
        (Matrix.finite_real_spectrum.continuousOn _)]
  have hnorm_inv : ‖(regSubHessian H α)⁻¹‖ ≤ (H.lambdaMin + α)⁻¹ := by
    rw [hinv_cfc, cfc_l2_opNorm_eq hH.isHermitian,
      pi_norm_le_iff_of_nonneg (inv_pos.mpr hsum_pos).le]
    intro i
    have hxi_ge : H.lambdaMin ≤ hH.isHermitian.eigenvalues i :=
      hH.isHermitian.lambdaMin_le_eigenvalues i
    have hxi_pos : 0 < hH.isHermitian.eigenvalues i + α := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hxi_pos.le)]
    exact inv_anti₀ hsum_pos (by linarith)
  have hnorm_id : ‖1 - H * (regSubHessian H α)⁻¹‖ ≤ 1 - H.lambdaMin / (H.lambdaMin + α) := by
    have hbd_nn : 0 ≤ 1 - H.lambdaMin / (H.lambdaMin + α) := by
      have : H.lambdaMin / (H.lambdaMin + α) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      linarith
    rw [hid_cfc, cfc_l2_opNorm_eq hH.isHermitian, pi_norm_le_iff_of_nonneg hbd_nn]
    intro i
    have hxi_ge : H.lambdaMin ≤ hH.isHermitian.eigenvalues i :=
      hH.isHermitian.lambdaMin_le_eigenvalues i
    have hxi_pos : 0 < hH.isHermitian.eigenvalues i + α := by linarith
    have heq : 1 - hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i + α)⁻¹ =
        α / (hH.isHermitian.eigenvalues i + α) := by
      field_simp [hxi_pos.ne']; ring
    have heq2 : 1 - H.lambdaMin / (H.lambdaMin + α) = α / (H.lambdaMin + α) := by
      field_simp [hsum_pos.ne']; ring
    rw [heq, Real.norm_of_nonneg (div_pos hα hxi_pos).le, heq2]
    exact div_le_div_of_nonneg_left hα.le hsum_pos (by linarith)
  exact ⟨hnorm_inv, hnorm_id⟩

/-- Contraction quantity `ξ^{(t)} = 1 - λ_p / (λ_p + α) + (4K / (λ_p + α)) √(log(2p/δ)/|S|)`
in Theorem 9. -/
def regSubXi (K σMin α δ : ℝ) (p sCard : ℕ) : ℝ :=
  1 - σMin / (σMin + α) +
    (4 * K / (σMin + α)) * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))

/-- Definitional unfolding of `regSubXi`. -/
theorem regSubXi_def (K σMin α δ : ℝ) (p sCard : ℕ) :
    regSubXi K σMin α δ p sCard =
      1 - σMin / (σMin + α) +
        (4 * K / (σMin + α)) * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ)) := by rfl

private lemma regSub_gamma_le {p : ℕ} {A H_S : Matrix (Fin p) (Fin p) ℝ}
    (hH_psd : H_S.PosSemidef) {α err : ℝ} (hα : 0 < α) (herr : ‖H_S - A‖ ≤ err) :
    (regSubHessian H_S α).PosDef ∧
      ‖(A - regSubHessian H_S α) * (regSubHessian H_S α)⁻¹‖ ≤
        1 - H_S.lambdaMin / (H_S.lambdaMin + α) + err / (H_S.lambdaMin + α) := by
  let H := regSubHessian H_S α
  have hpd := regSubHessian_posDef hH_psd hα
  obtain ⟨hinv, hid⟩ := regSubHessian_spectral_bounds hH_psd hα
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hpd.isUnit
  have hsplit : (A - H) * H⁻¹ = (A - H_S) * H⁻¹ - (1 - H_S * H⁻¹) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_nonsing_inv H hH_det]; abel
  have hsum_pos : 0 < H_S.lambdaMin + α := add_pos_of_nonneg_of_pos hH_psd.lambdaMin_nonneg hα
  refine ⟨hpd, ?_⟩
  calc ‖(A - H) * H⁻¹‖
      = ‖(A - H_S) * H⁻¹ - (1 - H_S * H⁻¹)‖ := congrArg norm hsplit
    _ ≤ ‖(A - H_S) * H⁻¹‖ + ‖1 - H_S * H⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖A - H_S‖ * ‖H⁻¹‖ + (1 - H_S.lambdaMin / (H_S.lambdaMin + α)) :=
        add_le_add (Matrix.l2_opNorm_mul _ _) hid
    _ ≤ err * (H_S.lambdaMin + α)⁻¹ + (1 - H_S.lambdaMin / (H_S.lambdaMin + α)) := by
        rw [norm_sub_rev]
        exact add_le_add (mul_le_mul herr hinv (norm_nonneg _) (herr.trans' (norm_nonneg _))) le_rfl
    _ = 1 - H_S.lambdaMin / (H_S.lambdaMin + α) + err / (H_S.lambdaMin + α) := by
        rw [div_eq_mul_inv]; ring

/-- **Theorem 9 (`RegSubNewton`, single-step `1 - δ` bound)**: with probability at least `1 - δ`,
`regSubHessian H_S α` is positive definite and
`‖(∇² F(x) - H) * H⁻¹‖ ≤ regSubXi K (H_S.lambdaMin) α δ p sCard`. -/
theorem regSubNewtonSingleStep_probReal {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K α δ : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) x).PosSemidef)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 1 ≤ sCard) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | (regSubHessian (subsampledHessian f x ω) α).PosDef ∧
        ‖(hessianMatrix (finiteSumObj f) x - regSubHessian (subsampledHessian f x ω) α) *
            (regSubHessian (subsampledHessian f x ω) α)⁻¹‖ ≤
          regSubXi K (subsampledHessian f x ω).lambdaMin α δ p sCard} := by
  have hconc := probReal_norm_subsampledHessian_sub_le_sqrt hf_diff hg_diff hK hK0 hδ0 hδ1 hs
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨hpd, hle⟩ := regSub_gamma_le (posSemidef_subsampledHessian hpsd ω) hα hω
  refine ⟨hpd, hle.trans_eq ?_⟩
  rw [regSubXi_def]; ring

private lemma regSub_gammaBar_bound {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {y : EuclideanSpace ℝ (Fin p)}
    {K σ α δ : ℝ} (hK : HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hpsd : ∀ i : Fin n, (hessianMatrix (f i) y).PosSemidef)
    (hf_diff : ∀ i : Fin n, ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (f i) z)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) y)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ))
    (ω : Fin sCard → Fin n)
    (hω : ‖subsampledHessian f y ω - hessianMatrix (finiteSumObj f) y‖ ≤
      4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))) :
    let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
    (regSubHessian (subsampledHessian f y ω) α).PosDef ∧
      ‖(hessianMatrix (finiteSumObj f) y - regSubHessian (subsampledHessian f y ω) α) *
          (regSubHessian (subsampledHessian f y ω) α)⁻¹‖ ≤
        1 - (σ - 2 * εBern) / (K + α) := by
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  have h2ε := (newSamp_eps_lt_sigma (NeZero.ne p) hK0 hσ0 hδ0 hδ1 hs_card).1
  have hS_psd := posSemidef_subsampledHessian hpsd ω
  have hA_symm : (hessianMatrix (finiteSumObj f) y).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_diff hg_diff]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) y) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
      fun i _ ↦ isSymm_hessianMatrix (hf_diff i) (hg_diff i)).smul _
  have hweyl := (Matrix.isHermitian_iff_isSymm.mpr hA_symm).abs_minEigenvalue_sub_le_l2_opNorm
    hS_psd.isHermitian
  rw [← lambdaMin_eq_minEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hA_symm),
    ← lambdaMin_eq_minEigenvalue hS_psd.isHermitian, norm_sub_rev] at hweyl
  have hmin_ge : σ - εBern ≤ (subsampledHessian f y ω).lambdaMin := by
    linarith [(abs_le.mp (hweyl.trans hω)).2, hasMinHessianEig_iff.mp hσ]
  have hmin_le_K : (subsampledHessian f y ω).lambdaMin ≤ K := by
    have hle1 : (subsampledHessian f y ω).lambdaMin ≤ (subsampledHessian f y ω).lambdaMax :=
      hS_psd.isHermitian.isSymm.lambdaMin_le_lambdaMax
    rw [hS_psd.lambdaMax_eq_norm] at hle1
    exact hle1.trans (norm_subsampledHessian_le hK hK0.le ω)
  obtain ⟨hpd, hle⟩ := regSub_gamma_le hS_psd hα hω
  refine ⟨hpd, hle.trans ?_⟩
  have hsum_pos : 0 < (subsampledHessian f y ω).lambdaMin + α :=
    add_pos_of_nonneg_of_pos hS_psd.lambdaMin_nonneg hα
  have hdiv : (σ - 2 * εBern) / (K + α) ≤
      ((subsampledHessian f y ω).lambdaMin - εBern) /
        ((subsampledHessian f y ω).lambdaMin + α) := by
    calc (σ - 2 * εBern) / (K + α)
        ≤ ((subsampledHessian f y ω).lambdaMin - εBern) / (K + α) :=
          div_le_div_of_nonneg_right (by linarith) (add_pos hK0 hα).le
      _ ≤ ((subsampledHessian f y ω).lambdaMin - εBern) /
            ((subsampledHessian f y ω).lambdaMin + α) :=
          div_le_div_of_nonneg_left (by linarith) hsum_pos (by linarith)
  linarith [show 1 - (subsampledHessian f y ω).lambdaMin /
        ((subsampledHessian f y ω).lambdaMin + α) +
      εBern / ((subsampledHessian f y ω).lambdaMin + α) =
      1 - ((subsampledHessian f y ω).lambdaMin - εBern) /
        ((subsampledHessian f y ω).lambdaMin + α) by ring]

private lemma regSub_gammaBar_bounds {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ α δ : ℝ} (hK : HasComponentHessianBound f xStar K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) xStar σ) (hσ0 : 0 < σ)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    (let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
     let γbar := 1 - (σ - 2 * εBern) / (K + α)
     0 ≤ γbar ∧ γbar < 1) := by
  have h2ε := (newSamp_eps_lt_sigma (NeZero.ne p) hK0 hσ0 hδ0 hδ1 hs_card).1
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  have hminK := sigma_le_K_of_finiteSumObj (mem_of_mem_nhds hU) hf hK hK0.le hσ hσ0
  have hfrac : (σ - 2 * εBern) / (K + α) ≤ 1 := by
    rw [div_le_one (add_pos hK0 hα)]
    linarith [show 0 ≤ εBern by positivity]
  have hpos : 0 < (σ - 2 * εBern) / (K + α) := div_pos (sub_pos.mpr h2ε) (add_pos hK0 hα)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 9, Part 1 (`RegSubNewton`, finite-horizon `(1 - δ) ^ T` linear contraction)**:
under `64 * K ^ 2 * log (2 * p / δ) / σ ^ 2 < sCard` and `0 < α`, with probability at least
`(1 - δ) ^ T` all `T` iterates stay in `U` and contract linearly in `starNorm Hstar`. -/
theorem regSubNewton_finiteHorizon_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    (hpsd : ∀ i : Fin n, ∀ y ∈ U, (hessianMatrix (f i) y).PosSemidef)
    {K σ α δ : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 1 ≤ sCard)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
     let γbar := 1 - (σ - 2 * εBern) / (K + α)
     let stepDir := fun y ω ↦ (regSubHessian (subsampledHessian f y ω) α)⁻¹.toEuclideanLin
       (gradient F y)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n | ∀ t : Fin T,
             let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
             let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
             xt ∈ Metric.ball xStar r₁ ∧
               (regSubHessian (subsampledHessian f xt (ω t)) α).PosDef ∧
               ‖(hessianMatrix F xt - regSubHessian (subsampledHessian f xt (ω t)) α) *
                 (regSubHessian (subsampledHessian f xt (ω t)) α)⁻¹‖ ≤ γbar ∧
               xnext = xt - stepDir xt (ω t) ∧
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  let γbar := 1 - (σ - 2 * εBern) / (K + α)
  obtain ⟨hγ0, hγ1⟩ := regSub_gammaBar_bounds hU hf (hK xStar (mem_of_mem_nhds hU)) hK0
    (hσ xStar (mem_of_mem_nhds hU)) hσ0 hα hδ0 hδ1 hs_card
  have hmain := finiteSumObj_adaptive_finiteHorizon (T := T)
    (uniformIndexProductMeasure n sCard) hU hmin hf hσ hσ0 hδ1.le hγ0 hγ1
    (fun y a ↦ regSubHessian (subsampledHessian f y a) α)
    (fun y a ↦ ‖subsampledHessian f y a - hessianMatrix (finiteSumObj f) y‖ ≤ εBern)
    (fun y hy ↦ finiteSumObj_bernstein_prob hf hK hK0 hδ0 hδ1 hs hy)
    (fun y hy a ha ↦ by
      have hgb := regSub_gammaBar_bound (hK y hy) hK0 (hσ y hy) hσ0
        (fun i ↦ hpsd i y hy)
        (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
          hz.differentiableAt (by norm_num))
        (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
        hα hδ0 hδ1 hs_card a ha
      exact ⟨hgb.1.isUnit, hgb.2⟩)
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hprob⟩ := hmain
  refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hprob hx₀).trans (measureReal_mono fun ω hω t ↦ ?_)⟩
  obtain ⟨hb, ha, hstep, hcontr⟩ := hω t
  have hgb := regSub_gammaBar_bound (hK _ (hr₁_U hb)) hK0 (hσ _ (hr₁_U hb)) hσ0
    (fun i ↦ hpsd i _ (hr₁_U hb))
    (fun i ↦ ((hf i _ (hr₁_U hb)).eventually (by norm_num)).mono fun _ hz ↦
      hz.differentiableAt (by norm_num))
    (fun i ↦ (hf i _ (hr₁_U hb)).hasFDerivAt_gradient.differentiableAt)
    hα hδ0 hδ1 hs_card (ω t) ha
  exact ⟨hb, hgb.1, hgb.2, hstep, hcontr⟩

/-- **Theorem 9, Part 2 (`RegSubNewton`, finite-horizon `(1 - δ) ^ T` linear-quadratic
contraction)**: adding `HasLipschitzHessianOn (finiteSumObj f) U L` yields `HasLinearQuadraticStep`
at every step `t < T` with probability at least `(1 - δ) ^ T`. -/
theorem regSubNewton_finiteHorizon_linearQuadratic_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    (hpsd : ∀ i : Fin n, ∀ y ∈ U, (hessianMatrix (f i) y).PosSemidef)
    {K σ α δ L : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L) (hs : 1 ≤ sCard)
    (hs_card : 64 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / σ ^ 2 < (sCard : ℝ)) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
     let γbar := 1 - (σ - 2 * εBern) / (K + α)
     let stepDir := fun y ω ↦ (regSubHessian (subsampledHessian f y ω) α)⁻¹.toEuclideanLin
       (gradient F y)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n | ∀ t : Fin T,
             let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
             let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
             HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  let εBern := 4 * K * Real.sqrt (Real.log (2 * (p : ℝ) / δ) / (sCard : ℝ))
  obtain ⟨hγ0, hγ1⟩ := regSub_gammaBar_bounds hU hf (hK xStar (mem_of_mem_nhds hU)) hK0
    (hσ xStar (mem_of_mem_nhds hU)) hσ0 hα hδ0 hδ1 hs_card
  have hmain := finiteSumObj_adaptive_linearQuadratic (T := T)
    (uniformIndexProductMeasure n sCard) hU hmin hf hσ hσ0 hδ1.le hγ0 hγ1 hL0 hLip
    (fun y a ↦ regSubHessian (subsampledHessian f y a) α)
    (fun y a ↦ ‖subsampledHessian f y a - hessianMatrix (finiteSumObj f) y‖ ≤ εBern)
    (fun y hy ↦ finiteSumObj_bernstein_prob hf hK hK0 hδ0 hδ1 hs hy)
    (fun y hy a ha ↦ by
      have hgb := regSub_gammaBar_bound (hK y hy) hK0 (hσ y hy) hσ0
        (fun i ↦ hpsd i y hy)
        (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
          hz.differentiableAt (by norm_num))
        (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
        hα hδ0 hδ1 hs_card a ha
      exact ⟨hgb.1.isUnit, hgb.2⟩)
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hprob⟩ := hmain
  exact ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hprob hx₀).trans (measureReal_mono fun ω hω t ↦ (hω t).2.2)⟩

end RegSubNewtonSection

end Papers.arxiv_1608_02875

end

end
