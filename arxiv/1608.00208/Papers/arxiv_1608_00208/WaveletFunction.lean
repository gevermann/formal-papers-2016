module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.CompactSupport

/-!
# Two-Scaling Equation and Compactly Supported Frame Wavelet Function

Formalization of the first half of Section 9 (`\label{ss:psi}`: `\label{eq:2rel}`,
`\label{def:psi}`, `\label{eq:defpsi}`, and compact support of `\psi`) of Xingde Dai,
*Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`, https://arxiv.org/abs/1608.00208).

## Main declarations

* `Papers.arxiv_1608_00208.scalingG_eq_filterM0_mul_inv`,
  `Papers.arxiv_1608_00208.scalingPhi_eq_sum_cubeLattice`,
  `Papers.arxiv_1608_00208.scalingPhi_eq_tsum`,
  `Papers.arxiv_1608_00208.coeFn_scalingPhi_two_scaling`: the two-scaling relation for `φ`.
* `Papers.arxiv_1608_00208.waveletCoeff`, `Papers.arxiv_1608_00208.waveletCoeffCubeRadius`,
  `Papers.arxiv_1608_00208.isSupportedInCube_waveletCoeff`,
  `Papers.arxiv_1608_00208.waveletPsi`,
  `Papers.arxiv_1608_00208.waveletPsi_eq_sum_cubeLattice`,
  `Papers.arxiv_1608_00208.coeFn_waveletPsi`,
  `Papers.arxiv_1608_00208.compactWaveletPsi`,
  `Papers.arxiv_1608_00208.waveletSupportRadius`,
  `Papers.arxiv_1608_00208.exists_compactSupport_ae_eq_waveletPsi`,
  `Papers.arxiv_1608_00208.ae_eq_zero_of_lt_norm_waveletPsi`: the Parseval frame wavelet
  candidate `ψ` and its compactly supported measurable representative.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9 (lines 1364–1404).

## Formalization notes

None on the statements formalized here.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

/-! ### 1. Two-Scaling Equation for `scalingPhi` -/

section TwoScaling

variable {d : ℕ}

private lemma wf_matrix_map_pow_ofReal (B : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, (B ^ k).map (algebraMap ℝ ℂ) = (B.map (algebraMap ℝ ℂ)) ^ k :=
  Nat.rec (by simp [Matrix.map_one]) fun _ ih ↦ by
    rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul

private lemma wf_map_intCast_transpose_inv_eq {A : Matrix (Fin d) (Fin d) ℤ}
    (hdet : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0) :
    (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = ((Aᵀ.map (Int.castRingHom ℝ))⁻¹).map (algebraMap ℝ ℂ) := by
  have hmap : Aᵀ.map (Int.castRingHom ℂ) =
      (Aᵀ.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by ext i j; simp
  exact Matrix.inv_eq_right_inv (by
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.map_one _ (map_zero _) (map_one _)])

private lemma wf_quasiMeasurePreserving_matLin (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    QuasiMeasurePreserving (matLin M) (volume : Measure (EuclideanSpace ℝ (Fin d))) volume := by
  refine Measure.ContinuousLinearMap.quasiMeasurePreserving volume (matLin M) ?_
  change LinearMap.det (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0
  rw [det_toLinearMap_matLin]; exact hM

private lemma wf_det_inv_ne_zero {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    M⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM

private lemma wf_coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2Space d) :
    (⇑(∑ i ∈ s, f i) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ ∑ i ∈ s, (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with t _
    simp
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t h1 h2
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Fourier-space scaling functional equation `g(ξ) = m₀((Aᵀ)⁻¹ ξ) · g((Aᵀ)⁻¹ ξ)`. -/
theorem scalingG_eq_filterM0_mul_inv {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hlaw : IsFiniteLawtonSolution A h)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    scalingG A h ξ =
      filterM0 h (realToComplexVec (matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ξ)) *
        scalingG A h (matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ξ) := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]; exact (isExpansive_transpose_iff _).mpr hAexp
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let B := AT⁻¹
  have hBC := wf_map_intCast_transpose_inv_eq hATexp.det_ne_zero
  let z := realToComplexVec ξ
  let f : ℕ → ℂ := fun j ↦ filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z)
  have hm0 : Multipliable f := multipliable_scalingGComplex hAexp hlaw z
  let hstep : (Aᵀ.map (Int.castRingHom ℂ))⁻¹ *ᵥ z =
      realToComplexVec (matLin B ξ) := by
    dsimp only [z]
    rw [hBC, ← matLin_realToComplexVec B ξ]
  have hshift_eq : (fun j : ℕ ↦ f (j + 1)) =
      fun j ↦ filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ
        realToComplexVec (matLin B ξ)) := by
    funext j
    dsimp only [f]
    rw [pow_succ, ← Matrix.mulVec_mulVec, hstep]
  have hm1 : Multipliable (fun j : ℕ ↦ f (j + 1)) := by
    rw [hshift_eq]
    exact multipliable_scalingGComplex hAexp hlaw (realToComplexVec (matLin B ξ))
  have hp0 : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), f i) atTop (𝓝 (∏' j : ℕ, f j)) :=
    hm0.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have hp1 : Tendsto (fun n : ℕ ↦ f 0 * ∏ i ∈ Finset.range n, f (i + 1)) atTop
      (𝓝 (f 0 * ∏' j : ℕ, f (j + 1))) :=
    hm1.hasProd.tendsto_prod_nat.const_mul (f 0)
  have heq : (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), f i) =
      fun n ↦ f 0 * ∏ i ∈ Finset.range n, f (i + 1) :=
    funext fun n ↦ (Finset.prod_range_succ' f n).trans (mul_comm _ _)
  have htprod : ∏' j : ℕ, f j = f 0 * ∏' j : ℕ, f (j + 1) :=
    tendsto_nhds_unique (heq ▸ hp0) hp1
  have hf0 : f 0 = filterM0 h (realToComplexVec (matLin B ξ)) := by
    dsimp only [f]
    rw [zero_add, pow_one, hstep]
  have hsc0 : scalingG A h ξ = ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∏' j : ℕ, f j := rfl
  have hsc1 : scalingG A h (matLin B ξ) =
      ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∏' j : ℕ, f (j + 1) := by
    change ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
      ∏' j : ℕ, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ
        realToComplexVec (matLin B ξ)) = _
    rw [← hshift_eq]
  rw [hsc0, htprod, hf0, hsc1]; ring

private lemma wf_coeFn_fourierL2_sum_dilateIntL2_translateL2 {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det.natAbs = 2) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (f : L2Space d) :
    (⇑(fourierL2 d (∑ n ∈ s, c n • dilateIntL2 A (translateL2 (intVec n) f))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ∑ n ∈ s, c n * Complex.exp (-Complex.I *
          (⟪intVec n, matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ξ⟫_ℝ : ℂ))) *
        (fourierL2 d f) (matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ξ) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAt_ne : Aᵀ.det ≠ 0 := by simpa only [Matrix.det_transpose] using hAne
  have hAT_det : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0 := det_map_intCast_ne_zero.mpr hAt_ne
  let B := (Aᵀ.map (Int.castRingHom ℝ))⁻¹
  have hqmp : QuasiMeasurePreserving (matLin B) volume volume :=
    wf_quasiMeasurePreserving_matLin B (wf_det_inv_ne_zero hAT_det)
  have hmapT : (A.map (Int.castRingHom ℝ))ᵀ = Aᵀ.map (Int.castRingHom ℝ) := by ext i j; simp
  have hmap_sum : fourierL2 d (∑ n ∈ s, c n • dilateIntL2 A (translateL2 (intVec n) f)) =
      ∑ n ∈ s, c n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ map_smul _ _ _
  have hterm : ∀ n : Fin d → ℤ,
      (⇑(c n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f))) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun ξ ↦ c n * (((Real.sqrt 2 : ℂ))⁻¹ *
          Complex.exp (-Complex.I * (⟪intVec n, matLin B ξ⟫_ℝ : ℂ)) *
          (fourierL2 d f) (matLin B ξ)) := fun n ↦ by
    have hconj : fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f)) =
        (fourierConj (dilateIntL2 A) ^ (1 : ℤ))
          (fourierL2 d (translateL2 (intVec n) f)) := by
      rw [zpow_one, fourierConj_apply, LinearIsometryEquiv.symm_apply_apply]
    have h1 := coeFn_fourierConj_dilateIntL2_zpow hA 1 (translateL2 (intVec n) f)
    have h2 := hqmp.ae_eq_comp (coeFn_modulateNegL2 (intVec n) (fourierL2 d f))
    rw [← fourierL2_translateL2] at h2
    have hsmul := Lp.coeFn_smul (c n) (fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f)))
    filter_upwards [hsmul, h1, h2] with ξ hξs hξ1 hξ2
    rw [hξs, Pi.smul_apply, smul_eq_mul, hconj, hξ1]
    have heq_mat : ((matEquiv ((A.map (Int.castRingHom ℝ))ᵀ)
        (by rw [Matrix.det_transpose]; exact det_map_intCast_ne_zero.mpr hAne)) ^ (-1 : ℤ)) ξ =
        matLin B ξ := by
      have hAT' : ((A.map (Int.castRingHom ℝ))ᵀ).det ≠ 0 := by rwa [hmapT]
      rw [zpow_neg_one, matEquiv_inv _ hAT' (wf_det_inv_ne_zero hAT'), matEquiv_apply]; congr 2
    rw [heq_mat]
    dsimp only [Function.comp_apply] at hξ2
    rw [hξ2, zpow_one, real_inner_comm (matLin B ξ) (intVec n)]
    ring_nf
  have hsum_ae : ∀ᵐ ξ ∂volume, ∀ n ∈ s,
      (c n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f))) ξ =
        c n * (((Real.sqrt 2 : ℂ))⁻¹ *
          Complex.exp (-Complex.I * (⟪intVec n, matLin B ξ⟫_ℝ : ℂ)) *
          (fourierL2 d f) (matLin B ξ)) :=
    (Filter.eventually_all_finset _).mpr fun n _ ↦ hterm n
  filter_upwards [hmap_sum ▸ wf_coeFn_finset_sum s
    (fun n ↦ c n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f))), hsum_ae] with ξ h1 h2
  rw [h1, Finset.sum_congr rfl h2]
  have hsqrt : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (Real.sqrt 2 : ℂ)⁻¹ := rfl
  rw [hsqrt, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- **Two-scaling equation (finite-cube form)**:
`φ = ∑ n ∈ cubeLattice d N₀, h n • D_A T_n φ`. -/
theorem scalingPhi_eq_sum_cubeLattice {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (hcube : IsSupportedInCube N₀ h) :
    scalingPhi hAexp hAdet hpart hlaw =
      ∑ n ∈ cubeLattice d N₀,
        h n • dilateIntL2 A (translateL2 (intVec n) (scalingPhi hAexp hAdet hpart hlaw)) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAT_det : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0 :=
    det_map_intCast_ne_zero.mpr (by simpa only [Matrix.det_transpose] using hAne)
  let B := (Aᵀ.map (Int.castRingHom ℝ))⁻¹
  have hqmp : QuasiMeasurePreserving (matLin B) volume volume :=
    wf_quasiMeasurePreserving_matLin B (wf_det_inv_ne_zero hAT_det)
  apply (fourierL2 d).injective
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw,
    hqmp.ae_eq_comp (coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw),
    wf_coeFn_fourierL2_sum_dilateIntL2_translateL2 hAdet (cubeLattice d N₀) h
      (scalingPhi hAexp hAdet hpart hlaw)] with ξ hL hB hR
  dsimp only [Function.comp_apply] at hB
  rw [hL, hR, hB, scalingG_eq_filterM0_mul_inv hAexp hlaw ξ,
    filterM0_realToComplexVec_eq_sum_cubeLattice hcube]

/-- **Two-scaling equation (`tsum` form)**:
`φ = ∑' n : Fin d → ℤ, h n • D_A T_n φ`. -/
theorem scalingPhi_eq_tsum {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    scalingPhi hAexp hAdet hpart hlaw =
      ∑' n : Fin d → ℤ,
        h n • dilateIntL2 A (translateL2 (intVec n) (scalingPhi hAexp hAdet hpart hlaw)) := by
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  conv_lhs => rw [scalingPhi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube]
  exact (tsum_eq_sum fun n hn ↦ by rw [hcube n hn, zero_smul]).symm

/-- Almost-everywhere evaluation of a finite linear combination of `D_A T_n f` when
`|det A| = 2`. -/
theorem coeFn_sum_dilateIntL2_translateL2 {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (f : L2Space d) :
    (⇑(∑ n ∈ s, c n • dilateIntL2 A (translateL2 (intVec n) f)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt 2 : ℂ) * ∑ n ∈ s,
        c n * f (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hqmpA := wf_quasiMeasurePreserving_matLin (A.map (Int.castRingHom ℝ))
    (det_map_intCast_ne_zero.mpr hAne)
  have hterm : ∀ n : Fin d → ℤ,
      (⇑(c n • dilateIntL2 A (translateL2 (intVec n) f)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun t ↦ c n * ((Real.sqrt 2 : ℂ) * f (matLin (A.map (Int.castRingHom ℝ)) t - intVec n)) :=
    fun n ↦ by
      have h1 := Lp.coeFn_smul (c n) (dilateIntL2 A (translateL2 (intVec n) f))
      have h2 := coeFn_dilateIntL2_zpow_natAbs_two hAdet 1 (translateL2 (intVec n) f)
      have h3 := hqmpA.ae_eq_comp (coeFn_translateL2 (intVec n) f)
      filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
      dsimp only [Function.comp_apply] at ht3
      simp only [zpow_one, Pi.smul_apply, smul_eq_mul, matEquiv_apply] at ht1 ht2 ⊢
      rw [ht1, ht2, ht3]
  have hae : ∀ᵐ t ∂volume, ∀ n ∈ s,
      (c n • dilateIntL2 A (translateL2 (intVec n) f)) t =
        c n * ((Real.sqrt 2 : ℂ) * f (matLin (A.map (Int.castRingHom ℝ)) t - intVec n)) :=
    (Filter.eventually_all_finset _).mpr fun n _ ↦ hterm n
  filter_upwards [wf_coeFn_finset_sum s
    (fun n ↦ c n • dilateIntL2 A (translateL2 (intVec n) f)), hae] with t hsum hpt
  rw [hsum, Finset.sum_congr rfl hpt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Pointwise a.e. two-scaling relation:
`φ(t) = √2 ∑_{n ∈ Λ₀} h_n φ(A t - n)` almost everywhere. -/
theorem coeFn_scalingPhi_two_scaling {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (hcube : IsSupportedInCube N₀ h) :
    (⇑(scalingPhi hAexp hAdet hpart hlaw) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt 2 : ℂ) * ∑ n ∈ cubeLattice d N₀,
        h n * (scalingPhi hAexp hAdet hpart hlaw)
          (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) := by
  have h1 := coeFn_sum_dilateIntL2_translateL2 hAdet (cubeLattice d N₀) h
    (scalingPhi hAexp hAdet hpart hlaw)
  rw [← scalingPhi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube] at h1
  exact h1

end TwoScaling

/-! ### 2. Parseval's Frame Wavelet `waveletPsi` and Compact Support -/

section WaveletDefinition

variable {d : ℕ}

/-- Wavelet filter coefficient `(-1)^(q_A ⬝ᵥ n) * conj(h(ℓ_A - n))`. -/
@[expose] def waveletCoeff (lA qA : Fin d → ℤ) (h : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  ((-1 : ℂ) ^ (qA ⬝ᵥ n)) * starRingEnd ℂ (h (lA - n))

/-- Definitional equation for `waveletCoeff`. -/
theorem waveletCoeff_def (lA qA : Fin d → ℤ) (h : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    waveletCoeff lA qA h n = ((-1 : ℂ) ^ (qA ⬝ᵥ n)) * starRingEnd ℂ (h (lA - n)) := rfl

/-- Evaluation formula for `waveletCoeff`. -/
@[simp, grind =]
theorem waveletCoeff_apply (lA qA : Fin d → ℤ) (h : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    waveletCoeff lA qA h n = ((-1 : ℂ) ^ (qA ⬝ᵥ n)) * starRingEnd ℂ (h (lA - n)) := rfl

/-- Radius of the integer cube containing the support of `waveletCoeff lA qA h`. -/
@[expose] def waveletCoeffCubeRadius (lA : Fin d → ℤ) (N₀ : ℕ) : ℕ :=
  N₀ + Finset.univ.sup fun i : Fin d ↦ (lA i).natAbs

/-- Definitional equation for `waveletCoeffCubeRadius`. -/
theorem waveletCoeffCubeRadius_def (lA : Fin d → ℤ) (N₀ : ℕ) :
    waveletCoeffCubeRadius lA N₀ = N₀ + Finset.univ.sup fun i : Fin d ↦ (lA i).natAbs := rfl

/-- Finite cube support of `waveletCoeff lA qA h` when `h` is supported in `cubeLattice d N₀`. -/
theorem isSupportedInCube_waveletCoeff (lA qA : Fin d → ℤ) {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) :
    IsSupportedInCube (waveletCoeffCubeRadius lA N₀) (waveletCoeff lA qA h) := by
  intro n hn
  rw [waveletCoeff_apply]
  suffices hnot : lA - n ∉ cubeLattice d N₀ by
    rw [hh _ hnot, map_zero, mul_zero]
  intro hmem
  apply hn
  rw [mem_cubeLattice_iff]
  intro i
  have hi := mem_cubeLattice_iff.mp hmem i
  have hsup : ((lA i).natAbs : ℤ) ≤
      (Finset.univ.sup fun j : Fin d ↦ (lA j).natAbs : ℕ) := by
    exact_mod_cast Finset.le_sup (f := fun j : Fin d ↦ (lA j).natAbs) (Finset.mem_univ i)
  have hle : |n i| ≤ (waveletCoeffCubeRadius lA N₀ : ℤ) := by
    have hdiff : |lA i - n i| ≤ (N₀ : ℤ) := abs_le.mpr hi
    have hli : |lA i| = ((lA i).natAbs : ℤ) := Int.abs_eq_natAbs _
    calc |n i| = |lA i - (lA i - n i)| := by congr 1; ring
      _ ≤ |lA i| + |lA i - n i| := abs_sub _ _
      _ ≤ (Finset.univ.sup fun j : Fin d ↦ (lA j).natAbs : ℕ) + (N₀ : ℤ) := by
          gcongr; exact hli ▸ hsup
      _ = (waveletCoeffCubeRadius lA N₀ : ℤ) := by
          rw [waveletCoeffCubeRadius_def]; push_cast; ring
  exact abs_le.mp hle

/-- The Parseval's frame wavelet candidate
`ψ = ∑' n, (-1)^{q_A ⬝ᵥ n} conj(h(ℓ_A - n)) D_A T_n φ`. -/
@[expose] def waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : L2Space d :=
  ∑' n : Fin d → ℤ,
    waveletCoeff lA qA h n • dilateIntL2 A (translateL2 (intVec n)
      (scalingPhi hAexp hAdet hpart hlaw))

/-- Definitional equation for `waveletPsi`. -/
theorem waveletPsi_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    waveletPsi hAexp hAdet hpart hlaw =
      ∑' n : Fin d → ℤ,
        waveletCoeff lA qA h n • dilateIntL2 A (translateL2 (intVec n)
          (scalingPhi hAexp hAdet hpart hlaw)) := rfl

/-- Finite-cube sum formula for `waveletPsi`. -/
theorem waveletPsi_eq_sum_cubeLattice {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (hcube : IsSupportedInCube N₀ h) :
    waveletPsi hAexp hAdet hpart hlaw =
      ∑ n ∈ cubeLattice d (waveletCoeffCubeRadius lA N₀),
        waveletCoeff lA qA h n • dilateIntL2 A (translateL2 (intVec n)
          (scalingPhi hAexp hAdet hpart hlaw)) := by
  rw [waveletPsi_def]
  exact tsum_eq_sum fun n hn ↦ by
    rw [isSupportedInCube_waveletCoeff lA qA hcube _ hn, zero_smul]

/-- Pointwise a.e. expansion of `waveletPsi`:
`ψ(t) = √2 ∑_{n ∈ cubeLattice d M} (-1)^{q_A ⬝ᵥ n} conj(h(ℓ_A - n)) φ(A t - n)`. -/
theorem coeFn_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (hcube : IsSupportedInCube N₀ h) :
    (⇑(waveletPsi hAexp hAdet hpart hlaw) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt 2 : ℂ) * ∑ n ∈ cubeLattice d (waveletCoeffCubeRadius lA N₀),
        waveletCoeff lA qA h n * (scalingPhi hAexp hAdet hpart hlaw)
          (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) := by
  have h1 := coeFn_sum_dilateIntL2_translateL2 hAdet
    (cubeLattice d (waveletCoeffCubeRadius lA N₀)) (waveletCoeff lA qA h)
    (scalingPhi hAexp hAdet hpart hlaw)
  rw [← waveletPsi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube] at h1
  exact h1

/-- Canonical compactly supported measurable representative of `waveletPsi` constructed from
`compactScalingPhi`. -/
@[expose] def compactWaveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : EuclideanSpace ℝ (Fin d) → ℂ :=
  fun t ↦ (Real.sqrt 2 : ℂ) *
    ∑ n ∈ cubeLattice d (waveletCoeffCubeRadius lA hlaw.exists_cube.choose),
      waveletCoeff lA qA h n *
        compactScalingPhi hAexp hAdet hpart hlaw (matLin (A.map (Int.castRingHom ℝ)) t - intVec n)

/-- Definitional equation for `compactWaveletPsi`. -/
theorem compactWaveletPsi_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    compactWaveletPsi hAexp hAdet hpart hlaw =
      fun t ↦ (Real.sqrt 2 : ℂ) *
        ∑ n ∈ cubeLattice d (waveletCoeffCubeRadius lA hlaw.exists_cube.choose),
          waveletCoeff lA qA h n *
            compactScalingPhi hAexp hAdet hpart hlaw
              (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) := rfl

/-- `compactWaveletPsi` agrees almost everywhere with `waveletPsi`. -/
theorem compactWaveletPsi_ae_eq_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    compactWaveletPsi hAexp hAdet hpart hlaw =ᵐ[volume]
      (⇑(waveletPsi hAexp hAdet hpart hlaw) : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hqmpA := wf_quasiMeasurePreserving_matLin (A.map (Int.castRingHom ℝ))
    (det_map_intCast_ne_zero.mpr hAne)
  have hterm : ∀ n : Fin d → ℤ,
      (fun t ↦ compactScalingPhi hAexp hAdet hpart hlaw
          (matLin (A.map (Int.castRingHom ℝ)) t - intVec n)) =ᵐ[volume]
        fun t ↦ (scalingPhi hAexp hAdet hpart hlaw)
          (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) := fun n ↦ by
    have hmp := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (intVec n)).quasiMeasurePreserving.comp hqmpA
    exact hmp.ae_eq_comp (compactScalingPhi_ae_eq_scalingPhi hAexp hAdet hpart hlaw)
  have hae : ∀ᵐ t ∂volume,
      ∀ n ∈ cubeLattice d (waveletCoeffCubeRadius lA hlaw.exists_cube.choose),
        compactScalingPhi hAexp hAdet hpart hlaw
            (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) =
          (scalingPhi hAexp hAdet hpart hlaw)
            (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) :=
    (Filter.eventually_all_finset _).mpr fun n _ ↦ hterm n
  filter_upwards [hae, coeFn_waveletPsi hAexp hAdet hpart hlaw hlaw.exists_cube.choose_spec] with
    t h1 h2
  rw [compactWaveletPsi_def, h2]
  dsimp only
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h1 n hn]

/-- `compactWaveletPsi` is measurable. -/
theorem measurable_compactWaveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    Measurable (compactWaveletPsi hAexp hAdet hpart hlaw) := by
  rw [compactWaveletPsi_def]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun n _ ↦ Measurable.const_mul ?_ _
  exact (measurable_compactScalingPhi hAexp hAdet hpart hlaw).comp
    ((matLin (A.map (Int.castRingHom ℝ))).continuous.sub continuous_const).measurable

/-- An explicit compact-support radius for `waveletPsi`. -/
@[expose] def waveletSupportRadius {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : ℝ :=
  ‖matLin ((A.map (Int.castRingHom ℝ))⁻¹)‖ *
    (scalingSupportRadius hAexp hAdet hpart hlaw +
      Real.sqrt d * (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ))

/-- Nonnegativity of `waveletSupportRadius`. -/
theorem waveletSupportRadius_nonneg {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    0 ≤ waveletSupportRadius hAexp hAdet hpart hlaw := by
  have h1 := scalingSupportRadius_nonneg hAexp hAdet hpart hlaw
  have h2 : 0 ≤ Real.sqrt d * (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ) := by
    positivity
  exact mul_nonneg (norm_nonneg _) (add_nonneg h1 h2)

/-- Support containment `Function.support (compactWaveletPsi ...) ⊆
closedBall 0 (waveletSupportRadius ...)`. -/
theorem support_compactWaveletPsi_subset_closedBall {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    Function.support (compactWaveletPsi hAexp hAdet hpart hlaw) ⊆
      Metric.closedBall 0 (waveletSupportRadius hAexp hAdet hpart hlaw) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAR : (A.map (Int.castRingHom ℝ)).det ≠ 0 := det_map_intCast_ne_zero.mpr hAne
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  rw [not_le] at hlt
  apply ht
  rw [compactWaveletPsi_def]
  dsimp only
  suffices hzero : ∀ n ∈ cubeLattice d (waveletCoeffCubeRadius lA hlaw.exists_cube.choose),
      compactScalingPhi hAexp hAdet hpart hlaw
        (matLin (A.map (Int.castRingHom ℝ)) t - intVec n) = 0 by
    rw [Finset.sum_eq_zero fun n hn ↦ by rw [hzero n hn, mul_zero], mul_zero]
  intro n hn
  have hnorm_n : ‖intVec n‖ ≤
      Real.sqrt d * (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖intVec n i‖ ^ 2
        ≤ ∑ _ : Fin d, (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hi := abs_le.mpr (mem_cubeLattice_iff.mp hn i)
            rw [Real.norm_eq_abs, intVec_apply, sq_le_sq, abs_abs,
              abs_of_nonneg (a := (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ))
                (Nat.cast_nonneg _)]
            exact_mod_cast hi
      _ = (d : ℝ) * (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ) ^ 2 := by simp
  have ht_eq : t = matLin ((A.map (Int.castRingHom ℝ))⁻¹)
      (matLin (A.map (Int.castRingHom ℝ)) t) := by
    rw [← matLin_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAR),
      matLin_one, ContinuousLinearMap.id_apply]
  have hAt_ge : scalingSupportRadius hAexp hAdet hpart hlaw +
      Real.sqrt d * (waveletCoeffCubeRadius lA hlaw.exists_cube.choose : ℝ) <
      ‖matLin (A.map (Int.castRingHom ℝ)) t‖ := by
    by_contra hle
    have hle' := not_lt.mp hle
    have hnorm_t : ‖t‖ ≤ waveletSupportRadius hAexp hAdet hpart hlaw := by
      calc ‖t‖ = ‖matLin ((A.map (Int.castRingHom ℝ))⁻¹)
              (matLin (A.map (Int.castRingHom ℝ)) t)‖ := by rw [← ht_eq]
        _ ≤ ‖matLin ((A.map (Int.castRingHom ℝ))⁻¹)‖ *
              ‖matLin (A.map (Int.castRingHom ℝ)) t‖ :=
            (matLin ((A.map (Int.castRingHom ℝ))⁻¹)).le_opNorm _
        _ ≤ waveletSupportRadius hAexp hAdet hpart hlaw :=
            mul_le_mul_of_nonneg_left hle' (norm_nonneg _)
    exact absurd hlt (not_lt.mpr hnorm_t)
  have hsub_gt : scalingSupportRadius hAexp hAdet hpart hlaw <
      ‖matLin (A.map (Int.castRingHom ℝ)) t - intVec n‖ := by
    have htri := norm_sub_norm_le (matLin (A.map (Int.castRingHom ℝ)) t) (intVec n)
    linarith
  have hnot_mem : matLin (A.map (Int.castRingHom ℝ)) t - intVec n ∉
      Metric.closedBall 0 (scalingSupportRadius hAexp hAdet hpart hlaw) := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hsub_gt
  rw [compactScalingPhi_def, Set.indicator_of_notMem hnot_mem]

/-- `compactWaveletPsi` has compact support. -/
theorem hasCompactSupport_compactWaveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    HasCompactSupport (compactWaveletPsi hAexp hAdet hpart hlaw) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (support_compactWaveletPsi_subset_closedBall hAexp hAdet hpart hlaw)

/-- The wavelet function `waveletPsi` admits a compactly supported measurable representative in
`L²(ℝ^d)`. -/
theorem exists_compactSupport_ae_eq_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ ψc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport ψc ∧ Measurable ψc ∧
      ψc =ᵐ[volume] (waveletPsi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨compactWaveletPsi hAexp hAdet hpart hlaw,
    hasCompactSupport_compactWaveletPsi hAexp hAdet hpart hlaw,
    measurable_compactWaveletPsi hAexp hAdet hpart hlaw,
    compactWaveletPsi_ae_eq_waveletPsi hAexp hAdet hpart hlaw⟩

/-- `waveletPsi` vanishes almost everywhere outside the closed ball of radius
`waveletSupportRadius`. -/
theorem ae_eq_zero_of_lt_norm_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∀ᵐ t ∂volume, waveletSupportRadius hAexp hAdet hpart hlaw < ‖t‖ →
      (waveletPsi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 := by
  filter_upwards [compactWaveletPsi_ae_eq_waveletPsi hAexp hAdet hpart hlaw] with t ht hlt
  rw [← ht]
  by_contra hne
  have hmem := support_compactWaveletPsi_subset_closedBall hAexp hAdet hpart hlaw
    (Function.mem_support.mpr hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact absurd hlt (not_lt.mpr hmem)

end WaveletDefinition

end Papers.arxiv_1608_00208
