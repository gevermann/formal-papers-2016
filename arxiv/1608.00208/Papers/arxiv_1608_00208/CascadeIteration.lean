module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.ScalingFunction

/-!
# Cascade Iteration, Unconditional Weak Convergence, and Sharp `L²` Equivalence

Formalization of Section 10.2 (`\label{eq:Psi}`, `\label{eq:iteratefinal_k}`,
`\label{eq:iteratefinal_0}`, `\label{theom:iterate}`, `\label{eq:iteratelimit}`) of Xingde Dai,
*Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`), together with the sharp correction of the `L²`-norm convergence claim.

## Main declarations

* `Papers.arxiv_1608_00208.cascadeFun`, `Papers.arxiv_1608_00208.cascadeOp`,
  `Papers.arxiv_1608_00208.coeFn_fourierL2_cascadeFun`,
  `Papers.arxiv_1608_00208.coeFn_fourierL2_iterate_cascadeOp`: the cascade operator `Ψ` and its
  iterated Fourier representation.
* `Papers.arxiv_1608_00208.unitCubeSet`, `Papers.arxiv_1608_00208.unitCubeL2`,
  `Papers.arxiv_1608_00208.unitCubeFourierFactor`,
  `Papers.arxiv_1608_00208.unitCubeL2_fourier_rep`,
  `Papers.arxiv_1608_00208.tendsto_cascadeFourierProd`,
  `Papers.arxiv_1608_00208.tendsto_fourierL2_iterate_cascadeOp`:
  the unit-cube seed `χ_{[0,1)^d}` and
  pointwise convergence in Fourier space to `scalingG A h`.
* `Papers.arxiv_1608_00208.orthonormal_translateL2_of_unitCubeSet`,
  `Papers.arxiv_1608_00208.orthonormal_translateL2_cascadeFun`,
  `Papers.arxiv_1608_00208.norm_iterate_cascadeOp_unitCubeL2`,
  `Papers.arxiv_1608_00208.tendsto_inner_iterate_cascadeOp`,
  `Papers.arxiv_1608_00208.tendsto_inner_iterate_cascadeOp_unitCubeL2`,
  `Papers.arxiv_1608_00208.tendsto_iterate_cascadeOp_iff_tendsto_norm`,
  `Papers.arxiv_1608_00208.tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one`:
  orthonormality of integer translates, unconditional norm `1` of iterates of `χ_{[0,1)^d}`,
  unconditional weak convergence, and the sharp equivalence between `L²`-norm convergence and
  `‖scalingPhi ...‖ = 1` (resp. `‖Ψ^k φ₀‖ → ‖scalingPhi ...‖`).
* `Papers.arxiv_1608_00208.threeStepFilter1D`,
  `Papers.arxiv_1608_00208.isFiniteLawtonSolution_threeStepFilter1D`,
  `Papers.arxiv_1608_00208.norm_scalingPhi_threeStepFilter1D_lt_one`,
  `Papers.arxiv_1608_00208.not_tendsto_iterate_cascadeOp_unitCubeL2_threeStepFilter1D`,
  `Papers.arxiv_1608_00208.scalingPhi_haarFilter1D_eq_unitCubeL2`,
  `Papers.arxiv_1608_00208.halfUnitCubeL2`,
  `Papers.arxiv_1608_00208.norm_iterate_cascadeOp_halfUnitCubeL2`,
  `Papers.arxiv_1608_00208.not_tendsto_iterate_cascadeOp_halfUnitCubeL2`:
  two `d = 1` counterexamples
  showing that `L²`-norm convergence requires `‖scalingPhi ...‖ = 1` (even starting from
  `χ_{[0,1)^d}`) and `‖Ψ^k φ₀‖ → ‖scalingPhi ...‖` (even when `‖scalingPhi ...‖ = 1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`), Section 10.2:
* `\label{eq:Psi}`, `\label{eq:iteratefinal_k}`, `\label{eq:iteratefinal_0}`: `cascadeFun`,
  `cascadeOp`, `coeFn_fourierL2_cascadeFun`, `coeFn_fourierL2_iterate_cascadeOp`.
* `\label{theom:iterate}`, `\label{eq:iteratelimit}`: `tendsto_fourierL2_iterate_cascadeOp`,
  `tendsto_inner_iterate_cascadeOp`, `tendsto_inner_iterate_cascadeOp_unitCubeL2`,
  `tendsto_iterate_cascadeOp_iff_tendsto_norm`,
  `tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one`.

## Formalization notes

In Section 10.2 (`\label{theom:iterate}`, `\label{eq:iteratelimit}`), the source infers strong
`L²`-norm convergence `Ψ^k φ₀ → φ` and `Ψ^k χ_{[0,1)^d} → φ` from pointwise convergence in
Fourier space together with uniform convergence of `g_k` on bounded sets. Because pointwise/locally
uniform convergence in `L²` only preserves norm in the limit under an additional tightness or norm
condition (not merely `‖g‖₂ ≤ 1`), the unconditional claim holds weakly
(`tendsto_inner_iterate_cascadeOp`, `tendsto_inner_iterate_cascadeOp_unitCubeL2`) and yields strong
`L²` convergence if and only if `‖Ψ^k φ₀‖ → ‖φ‖`, equivalently `‖φ‖ = 1` for `φ₀ = χ_{[0,1)^d}`.
Both `d = 1` counterexamples (`threeStepFilter1D` with `‖φ‖ < 1` starting from `χ_{[0,1)}`, and
`halfUnitCubeL2` with `‖Ψ^k φ₀‖ = √2` and `‖φ‖ = 1`) demonstrate that the norm condition is
necessary.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

/-! ### 1. The Cascade Operator `Ψ` -/

section CascadeOperator

variable {d : ℕ}

private lemma cascade_scalingGComplex_eq (A : Matrix (Fin d) (Fin d) ℤ)
    (h : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) :
    scalingGComplex A h z = ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
      ∏' j : ℕ, filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ z) := rfl

private lemma cascade_scalingG_eq (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    scalingG A h ξ = scalingGComplex A h (realToComplexVec ξ) := rfl

private lemma cascade_coeFn_fourierL2_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    (⇑(fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) : EuclideanSpace ℝ (Fin d) → ℂ)
        =ᵐ[volume] scalingG A h := by
  rw [fourierL2_scalingPhi]
  exact (memLp_scalingG hAexp hAdet hpart hlaw).coeFn_toLp

private lemma cascade_quasiMeasurePreserving_matLin (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.det ≠ 0) :
    QuasiMeasurePreserving (matLin M) (volume : Measure (EuclideanSpace ℝ (Fin d))) volume := by
  refine Measure.ContinuousLinearMap.quasiMeasurePreserving volume (matLin M) ?_
  change LinearMap.det (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0
  rw [det_toLinearMap_matLin]; exact hM

private lemma cascade_det_inv_ne_zero {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    M⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM

private lemma cascade_coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2Space d) :
    (⇑(∑ i ∈ s, f i) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∑ i ∈ s, (f i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ
    simp
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ξ hξ1 hξ2
    rw [Finset.sum_insert ha, hξ1, Pi.add_apply, hξ2, Finset.sum_insert ha]

private lemma cascade_map_intCast_transpose_inv_eq {A : Matrix (Fin d) (Fin d) ℤ}
    (hdet : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0) :
    (Aᵀ.map (Int.castRingHom ℂ))⁻¹ = ((Aᵀ.map (Int.castRingHom ℝ))⁻¹).map (algebraMap ℝ ℂ) := by
  have hmap : Aᵀ.map (Int.castRingHom ℂ) =
      (Aᵀ.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by ext i j; simp
  exact Matrix.inv_eq_right_inv (by
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.map_one _ (map_zero _) (map_one _)])

private lemma cascade_matrix_map_pow_ofReal (B : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, (B ^ k).map (algebraMap ℝ ℂ) = (B.map (algebraMap ℝ ℂ)) ^ k :=
  Nat.rec (by simp [Matrix.map_one]) fun _ ih ↦ by
    rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul

private lemma cascade_norm_sq_eq_integral (f : L2Space d) :
    ‖f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

/-- The cascade operator `Ψ f = ∑' n, h_n • D_A T_n f` on `L2Space d`. -/
@[expose]
def cascadeFun (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ)
    (f : L2Space d) : L2Space d :=
  ∑' n : Fin d → ℤ, h n • dilateIntL2 A (translateL2 (intVec n) f)

/-- Definitional equation for `cascadeFun`. -/
theorem cascadeFun_def (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ) (f : L2Space d) :
    cascadeFun A h f = ∑' n : Fin d → ℤ, h n • dilateIntL2 A (translateL2 (intVec n) f) := rfl

/-- Finite-sum formula for `cascadeFun` when `h` is supported in `cubeLattice d N₀`. -/
theorem cascadeFun_eq_sum_cubeLattice {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : IsSupportedInCube N₀ h) (A : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d) :
    cascadeFun A h f =
      ∑ n ∈ cubeLattice d N₀, h n • dilateIntL2 A (translateL2 (intVec n) f) := by
  rw [cascadeFun_def]
  exact tsum_eq_sum fun n hn ↦ by rw [hh.eq_zero_of_notMem hn, zero_smul]

/-- Additivity of `cascadeFun` for finitely supported sequences `h`. -/
theorem cascadeFun_add {h : (Fin d → ℤ) → ℂ} (hsupp : ∃ N₀ : ℕ, IsSupportedInCube N₀ h)
    (A : Matrix (Fin d) (Fin d) ℤ) (f g : L2Space d) :
    cascadeFun A h (f + g) = cascadeFun A h f + cascadeFun A h g := by
  obtain ⟨N₀, hcube⟩ := hsupp
  rw [cascadeFun_eq_sum_cubeLattice hcube, cascadeFun_eq_sum_cubeLattice hcube,
    cascadeFun_eq_sum_cubeLattice hcube, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_add, map_add, smul_add]

/-- Complex linearity in scalar multiplication for `cascadeFun` when `h` is finitely supported. -/
theorem cascadeFun_smul {h : (Fin d → ℤ) → ℂ} (hsupp : ∃ N₀ : ℕ, IsSupportedInCube N₀ h)
    (A : Matrix (Fin d) (Fin d) ℤ) (c : ℂ) (f : L2Space d) :
    cascadeFun A h (c • f) = c • cascadeFun A h f := by
  obtain ⟨N₀, hcube⟩ := hsupp
  rw [cascadeFun_eq_sum_cubeLattice hcube, cascadeFun_eq_sum_cubeLattice hcube, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, map_smul, smul_comm]

/-- Operator-norm bound for `cascadeFun` when `h` is supported in `cubeLattice d N₀`. -/
theorem norm_cascadeFun_le {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ} (hh : IsSupportedInCube N₀ h)
    (A : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d) :
    ‖cascadeFun A h f‖ ≤ (∑ n ∈ cubeLattice d N₀, ‖h n‖) * ‖f‖ := by
  rw [cascadeFun_eq_sum_cubeLattice hh]
  calc ‖∑ n ∈ cubeLattice d N₀, h n • dilateIntL2 A (translateL2 (intVec n) f)‖
      ≤ ∑ n ∈ cubeLattice d N₀, ‖h n • dilateIntL2 A (translateL2 (intVec n) f)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ cubeLattice d N₀, ‖h n‖ * ‖f‖ := Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    _ = (∑ n ∈ cubeLattice d N₀, ‖h n‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm

/-- The cascade operator `Ψ` as a bounded linear operator `L2Space d →L[ℂ] L2Space d` for a
finitely supported sequence `h`. -/
@[expose]
def cascadeOp (A : Matrix (Fin d) (Fin d) ℤ) {h : (Fin d → ℤ) → ℂ}
    (hsupp : ∃ N₀ : ℕ, IsSupportedInCube N₀ h) : L2Space d →L[ℂ] L2Space d :=
  LinearMap.mkContinuous
    { toFun := cascadeFun A h
      map_add' := cascadeFun_add hsupp A
      map_smul' := fun c f ↦ cascadeFun_smul hsupp A c f }
    (∑ n ∈ cubeLattice d hsupp.choose, ‖h n‖)
    (fun f ↦ norm_cascadeFun_le hsupp.choose_spec A f)

/-- Evaluation lemma for `cascadeOp`. -/
@[simp]
theorem cascadeOp_apply (A : Matrix (Fin d) (Fin d) ℤ) {h : (Fin d → ℤ) → ℂ}
    (hsupp : ∃ N₀ : ℕ, IsSupportedInCube N₀ h) (f : L2Space d) :
    cascadeOp A hsupp f = cascadeFun A h f := rfl

/-- Fourier-space formula for `cascadeFun A h f`:
`𝓕 (Ψ f)(ξ) = m₀((Aᵀ)⁻¹ ξ) · (𝓕 f)((Aᵀ)⁻¹ ξ)` almost everywhere. -/
theorem coeFn_fourierL2_cascadeFun {N₀ : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det.natAbs = 2)
    {h : (Fin d → ℤ) → ℂ} (hh : IsSupportedInCube N₀ h) (f : L2Space d) :
    (⇑(fourierL2 d (cascadeFun A h f)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ filterM0 h (realToComplexVec (matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ξ)) *
        (fourierL2 d f) (matLin ((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ξ) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAt_ne : Aᵀ.det ≠ 0 := by simpa only [Matrix.det_transpose] using hAne
  have hAT_det : (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0 := det_map_intCast_ne_zero.mpr hAt_ne
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let B := AT⁻¹
  have hB_det : B.det ≠ 0 := cascade_det_inv_ne_zero hAT_det
  have hqmp : QuasiMeasurePreserving (matLin B) volume volume :=
    cascade_quasiMeasurePreserving_matLin B hB_det
  have hmapT : (A.map (Int.castRingHom ℝ))ᵀ = AT := by ext i j; simp [AT]
  have hmap_sum : fourierL2 d (cascadeFun A h f) =
      ∑ n ∈ cubeLattice d N₀,
        h n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f)) := by
    rw [cascadeFun_eq_sum_cubeLattice hh, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ map_smul _ _ _
  have hterm : ∀ n : Fin d → ℤ,
      (⇑(h n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f))) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun ξ ↦ h n * (((Real.sqrt 2 : ℂ))⁻¹ *
          Complex.exp (-Complex.I * (⟪intVec n, matLin B ξ⟫_ℝ : ℂ)) *
          (fourierL2 d f) (matLin B ξ)) := fun n ↦ by
    have hconj : fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f)) =
        (fourierConj (dilateIntL2 A) ^ (1 : ℤ))
          (fourierL2 d (translateL2 (intVec n) f)) := by
      rw [zpow_one, fourierConj_apply, LinearIsometryEquiv.symm_apply_apply]
    have h1 := coeFn_fourierConj_dilateIntL2_zpow hA 1 (translateL2 (intVec n) f)
    have h2 := hqmp.ae_eq_comp (coeFn_modulateNegL2 (intVec n) (fourierL2 d f))
    rw [← fourierL2_translateL2] at h2
    have hsmul := Lp.coeFn_smul (h n) (fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f)))
    filter_upwards [hsmul, h1, h2] with ξ hξs hξ1 hξ2
    rw [hξs, Pi.smul_apply, smul_eq_mul, hconj, hξ1]
    have heq_mat : ((matEquiv ((A.map (Int.castRingHom ℝ))ᵀ)
        (by rw [Matrix.det_transpose]; exact det_map_intCast_ne_zero.mpr hAne)) ^ (-1 : ℤ)) ξ =
        matLin B ξ := by
      have hAT' : ((A.map (Int.castRingHom ℝ))ᵀ).det ≠ 0 := by rwa [hmapT]
      rw [zpow_neg_one, matEquiv_inv _ hAT' (by rwa [hmapT]), matEquiv_apply]
      congr 2
    rw [heq_mat]
    dsimp only [Function.comp_apply] at hξ2
    rw [hξ2, zpow_one, real_inner_comm (matLin B ξ) (intVec n)]
    ring_nf
  have hsum_ae : ∀ᵐ ξ ∂volume, ∀ n ∈ cubeLattice d N₀,
      (h n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f))) ξ =
        h n * (((Real.sqrt 2 : ℂ))⁻¹ *
          Complex.exp (-Complex.I * (⟪intVec n, matLin B ξ⟫_ℝ : ℂ)) *
          (fourierL2 d f) (matLin B ξ)) :=
    (Filter.eventually_all_finset _).mpr fun n _ ↦ hterm n
  filter_upwards [hmap_sum ▸ cascade_coeFn_finset_sum (cubeLattice d N₀)
    (fun n ↦ h n • fourierL2 d (dilateIntL2 A (translateL2 (intVec n) f))), hsum_ae] with ξ hξ1 hξ2
  rw [hξ1, Finset.sum_congr rfl hξ2, filterM0_realToComplexVec_eq_sum_cubeLattice hh,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Iterated Fourier-space formula for `(cascadeOp A hsupp)^[k] f₀`. -/
theorem coeFn_fourierL2_iterate_cascadeOp {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det.natAbs = 2)
    {h : (Fin d → ℤ) → ℂ} (hsupp : ∃ N₀ : ℕ, IsSupportedInCube N₀ h) (f₀ : L2Space d) (k : ℕ) :
    (⇑(fourierL2 d ((cascadeOp A hsupp)^[k] f₀)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (∏ j ∈ Finset.range k,
          filterM0 h (realToComplexVec
            (matLin (((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ^ (j + 1)) ξ))) *
        (fourierL2 d f₀) (matLin (((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ^ k) ξ) := by
  obtain ⟨N₀, hcube⟩ := hsupp
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let B := AT⁻¹
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAT_det : AT.det ≠ 0 := det_map_intCast_ne_zero.mpr (by simpa only [Matrix.det_transpose])
  have hB_det : B.det ≠ 0 := cascade_det_inv_ne_zero hAT_det
  have hqmp : QuasiMeasurePreserving (matLin B) volume volume :=
    cascade_quasiMeasurePreserving_matLin B hB_det
  induction k with
  | zero =>
    filter_upwards with ξ
    simp only [iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
      matLin_one, ContinuousLinearMap.id_apply]
  | succ k ih =>
    have hstep := coeFn_fourierL2_cascadeFun hA hcube ((cascadeOp A ⟨N₀, hcube⟩)^[k] f₀)
    have hcomp := hqmp.ae_eq_comp ih
    filter_upwards [hstep, hcomp] with ξ hξ1 hξ2
    rw [Function.iterate_succ_apply', cascadeOp_apply, hξ1]
    dsimp only [Function.comp_apply] at hξ2
    rw [hξ2, ← mul_assoc, Finset.prod_range_succ']
    have hpow0 : matLin B ξ = matLin (B ^ (0 + 1)) ξ := by rw [zero_add, pow_one]
    have hprod : (∏ j ∈ Finset.range k, filterM0 h (realToComplexVec (matLin (B ^ (j + 1))
        (matLin B ξ)))) =
        ∏ j ∈ Finset.range k, filterM0 h (realToComplexVec (matLin (B ^ (j + 2)) ξ)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [← matLin_mul_apply, ← pow_succ]
    have htail : (fourierL2 d f₀) (matLin (B ^ k) (matLin B ξ)) =
        (fourierL2 d f₀) (matLin (B ^ (k + 1)) ξ) := by
      rw [← matLin_mul_apply, ← pow_succ]
    rw [hprod, htail, hpow0]
    ring

end CascadeOperator

/-! ### 2. Unit Cube Initial Seed `χ_{[0,1)^d}` and Pointwise Fourier Convergence -/

section UnitCubeAndPointwise

private lemma cascade_norm_exp_neg_I_mul_inner {d : ℕ} (t ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (⟪t, ξ⟫_ℝ : ℂ) = ((-⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cascade_bochnerFourier_prefactor (d : ℕ) :
    (((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ := by
  rw [finrank_euclideanSpace_fin, ← Complex.ofReal_inv]
  congr 1
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul hpi.le, ← Real.rpow_neg hpi.le]
  congr 1; ring

private lemma cascade_integrable_indicator_const {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hV : volume S < ⊤) (c₀ : ℂ) :
    Integrable (S.indicator fun _ ↦ c₀) volume :=
  (integrableOn_const (hs := hV.ne)).integrable_indicator hS

private lemma cascade_memLp_indicator_const {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hV : volume S < ⊤) (c₀ : ℂ) :
    MemLp (S.indicator fun _ ↦ c₀) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (cascade_integrable_indicator_const hS hV c₀).aestronglyMeasurable).mpr ?_
  have h1 : Integrable (S.indicator fun _ ↦ ‖c₀‖ ^ 2) volume :=
    (integrableOn_const (hs := hV.ne)).integrable_indicator hS
  exact h1.congr (.of_forall fun t ↦ by by_cases ht : t ∈ S <;> simp [ht])

private lemma cascade_norm_toLp_indicator_const {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hV : volume S < ⊤) (c₀ : ℂ) :
    ‖(cascade_memLp_indicator_const hS hV c₀).toLp (S.indicator fun _ ↦ c₀)‖ =
      Real.sqrt (‖c₀‖ ^ 2 * volume.real S) := by
  let f := (cascade_memLp_indicator_const hS hV c₀).toLp (S.indicator fun _ ↦ c₀)
  have hsq : ‖f‖ ^ 2 = ‖c₀‖ ^ 2 * volume.real S := by
    have heq : (fun t ↦ ‖f t‖ ^ 2) =ᵐ[volume] S.indicator (fun _ ↦ ‖c₀‖ ^ 2) := by
      filter_upwards [(cascade_memLp_indicator_const hS hV c₀).coeFn_toLp] with t ht
      rw [ht]; by_cases hm : t ∈ S <;> simp [hm]
    rw [cascade_norm_sq_eq_integral f, integral_congr_ae heq, integral_indicator hS,
      setIntegral_const, smul_eq_mul, mul_comm]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

private lemma cascade_coeFn_fourierL2_indicator_const {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hV : volume S < ⊤) (c₀ : ℂ) :
    (⇑(fourierL2 d ((cascade_memLp_indicator_const hS hV c₀).toLp (S.indicator fun _ ↦ c₀))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ t in S, c₀ * Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) := by
  have hboch := (cascade_integrable_indicator_const hS hV c₀).coeFn_bochnerPlancherelEquiv_toLp
    (cascade_memLp_indicator_const hS hV c₀)
  filter_upwards [hboch] with ξ hξ
  rw [fourierL2_def, hξ, bochnerFourier_def, Complex.real_smul, cascade_bochnerFourier_prefactor]
  congr 1
  rw [← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S
  · simp only [ht, Set.indicator_of_mem, smul_eq_mul]; ring_nf
  · simp [ht]

private lemma cascade_continuous_fourierFactor {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hV : volume S < ⊤) (c₀ : ℂ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in S, c₀ * Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hV⟩
  exact MeasureTheory.continuous_of_dominated (bound := fun _ ↦ ‖c₀‖)
    (fun ξ ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun ξ ↦ .of_forall fun t ↦ by
      rw [norm_mul, cascade_norm_exp_neg_I_mul_inner, mul_one])
    (integrable_const ‖c₀‖)
    (.of_forall fun t ↦ by fun_prop)

/-- The half-open unit cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def unitCubeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Ico 0 1}

/-- Definitional equation for `unitCubeSet`. -/
theorem unitCubeSet_def (d : ℕ) :
    unitCubeSet d = {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ∈ Set.Ico 0 1} := rfl

/-- Membership characterization for `unitCubeSet`. -/
@[simp, grind =]
theorem mem_unitCubeSet_iff {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ unitCubeSet d ↔ ∀ i : Fin d, 0 ≤ t i ∧ t i < 1 := by
  simp [unitCubeSet_def, Set.mem_Ico]

/-- Measurability of `unitCubeSet d`. -/
theorem measurableSet_unitCubeSet (d : ℕ) : MeasurableSet (unitCubeSet d) := by
  rw [show unitCubeSet d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) by ext x; simp [unitCubeSet_def]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

/-- Lebesgue measure of the half-open unit cube `unitCubeSet d` is `1`. -/
@[simp]
theorem volume_unitCubeSet (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCubeSet d) = 1 := by
  rw [show unitCubeSet d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) by ext x; simp [unitCubeSet_def],
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

/-- Integrability of the indicator of `unitCubeSet d`. -/
theorem integrable_unitCubeSet_indicator (d : ℕ) :
    Integrable ((unitCubeSet d).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ))) volume :=
  cascade_integrable_indicator_const (measurableSet_unitCubeSet d)
    (by rw [volume_unitCubeSet]; exact ENNReal.one_lt_top) 1

/-- Square-integrability of the indicator of `unitCubeSet d`. -/
theorem memLp_unitCubeSet_indicator (d : ℕ) :
    MemLp ((unitCubeSet d).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ))) 2 volume :=
  cascade_memLp_indicator_const (measurableSet_unitCubeSet d)
    (by rw [volume_unitCubeSet]; exact ENNReal.one_lt_top) 1

/-- The indicator function `χ_{[0,1)^d}` packaged as an element of `L2Space d`. -/
@[expose]
def unitCubeL2 (d : ℕ) : L2Space d :=
  (memLp_unitCubeSet_indicator d).toLp ((unitCubeSet d).indicator fun _ ↦ (1 : ℂ))

/-- Definitional equation for `unitCubeL2`. -/
theorem unitCubeL2_def (d : ℕ) :
    unitCubeL2 d =
      (memLp_unitCubeSet_indicator d).toLp ((unitCubeSet d).indicator fun _ ↦ (1 : ℂ)) := rfl

/-- Almost-everywhere representative of `unitCubeL2 d`. -/
theorem coeFn_unitCubeL2 (d : ℕ) :
    (⇑(unitCubeL2 d) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (unitCubeSet d).indicator fun _ ↦ (1 : ℂ) :=
  (memLp_unitCubeSet_indicator d).coeFn_toLp

/-- The `L²`-norm of `unitCubeL2 d` is `1`. -/
@[simp]
theorem norm_unitCubeL2 (d : ℕ) : ‖unitCubeL2 d‖ = 1 := by
  have h := cascade_norm_toLp_indicator_const (measurableSet_unitCubeSet d)
    (by rw [volume_unitCubeSet]; exact ENNReal.one_lt_top) 1
  rw [unitCubeL2_def]
  change ‖(memLp_unitCubeSet_indicator d).toLp ((unitCubeSet d).indicator fun _ ↦ (1 : ℂ))‖ = 1
  rw [h, Measure.real_def, volume_unitCubeSet]; norm_num

/-- The Fourier integral factor `ξ ↦ ∫ t in [0,1)^d, exp (-i ⟪t, ξ⟫)` of `χ_{[0,1)^d}`. -/
@[expose]
def unitCubeFourierFactor (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in unitCubeSet d, Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))

/-- Definitional equation for `unitCubeFourierFactor`. -/
theorem unitCubeFourierFactor_def (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    unitCubeFourierFactor d ξ =
      ∫ t in unitCubeSet d, Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) := rfl

/-- Continuity of `unitCubeFourierFactor d`. -/
theorem continuous_unitCubeFourierFactor (d : ℕ) : Continuous (unitCubeFourierFactor d) := by
  have h := cascade_continuous_fourierFactor (S := unitCubeSet d)
    (by rw [volume_unitCubeSet]; exact ENNReal.one_lt_top) 1
  simp only [one_mul] at h; exact h

/-- Uniform bound `‖unitCubeFourierFactor d ξ‖ ≤ 1`. -/
theorem norm_unitCubeFourierFactor_le_one (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖unitCubeFourierFactor d ξ‖ ≤ 1 := by
  rw [unitCubeFourierFactor_def]
  calc ‖∫ t in unitCubeSet d, Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))‖
      ≤ ∫ t in unitCubeSet d, ‖Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ in unitCubeSet d, (1 : ℝ) := setIntegral_congr_fun (measurableSet_unitCubeSet d)
        fun t _ ↦ cascade_norm_exp_neg_I_mul_inner t ξ
    _ = 1 := by rw [setIntegral_const, Measure.real_def, volume_unitCubeSet]; simp

/-- Value of `unitCubeFourierFactor d` at `0`. -/
@[simp]
theorem unitCubeFourierFactor_zero (d : ℕ) : unitCubeFourierFactor d 0 = 1 := by
  rw [unitCubeFourierFactor_def]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    setIntegral_const, Measure.real_def, volume_unitCubeSet]
  simp

/-- Exact Fourier representation of `unitCubeL2 d`:
`𝓕 (χ_{[0,1)^d})(ξ) = (2π)^{-d/2} ∫_{[0,1)^d} exp (-i ⟪t, ξ⟫) dt` almost everywhere. -/
theorem unitCubeL2_fourier_rep (d : ℕ) :
    (⇑(fourierL2 d (unitCubeL2 d)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * unitCubeFourierFactor d ξ := by
  simpa only [unitCubeL2_def, unitCubeFourierFactor_def, one_mul] using
    cascade_coeFn_fourierL2_indicator_const (measurableSet_unitCubeSet d)
      (by rw [volume_unitCubeSet]; exact ENNReal.one_lt_top) 1

/-- Pointwise convergence everywhere of the explicit Fourier cascade products
`g_k(ξ) = (2π)^{-d/2} (∏_{j=1}^k m₀((Aᵀ)^{-j} ξ)) f₀((Aᵀ)^{-k} ξ)` to `scalingG A h ξ` whenever
`f₀` is continuous at `0` with `f₀(0) = 1`. -/
theorem tendsto_cascadeFourierProd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) {f₀_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₀_cont : ContinuousAt f₀_fn 0) (hf₀_zero : f₀_fn 0 = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        (∏ j ∈ Finset.range k, filterM0 h (realToComplexVec
          (matLin (((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ^ (j + 1)) ξ))) *
        f₀_fn (matLin (((Aᵀ.map (Int.castRingHom ℝ))⁻¹) ^ k) ξ))
      atTop (𝓝 (scalingG A h ξ)) := by
  have hATexp : (Aᵀ.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.transpose_map]; exact (isExpansive_transpose_iff _).mpr hAexp
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let B := AT⁻¹
  obtain ⟨C, r, hC, hr0, hr1, hbound⟩ := exists_norm_inv_pow_le_of_isExpansive hATexp
  have harg_zero : Tendsto (fun k : ℕ ↦ matLin (B ^ k) ξ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm0 : Tendsto (fun k : ℕ ↦ C * ‖ξ‖ * r ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * ‖ξ‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm0
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc ‖matLin (B ^ k) ξ‖ ≤ ‖matLin (B ^ k)‖ * ‖ξ‖ := (matLin (B ^ k)).le_opNorm ξ
      _ ≤ (C * r ^ k) * ‖ξ‖ := mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg ξ)
      _ = C * ‖ξ‖ * r ^ k := by ring
  have hf_lim : Tendsto (fun k : ℕ ↦ f₀_fn (matLin (B ^ k) ξ)) atTop (𝓝 1) := by
    rw [← hf₀_zero]; exact hf₀_cont.tendsto.comp harg_zero
  have hp := (multipliable_scalingGComplex hAexp hlaw (realToComplexVec ξ)).hasProd.tendsto_prod_nat
  have hBC := cascade_map_intCast_transpose_inv_eq hATexp.det_ne_zero
  have hprod_eq : ∀ k : ℕ, (∏ j ∈ Finset.range k,
      filterM0 h (realToComplexVec (matLin (B ^ (j + 1)) ξ))) =
      ∏ j ∈ Finset.range k,
        filterM0 h (((Aᵀ.map (Int.castRingHom ℂ))⁻¹ ^ (j + 1)) *ᵥ realToComplexVec ξ) := by
    intro k; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hBC, ← cascade_matrix_map_pow_ofReal B (j + 1), ← matLin_realToComplexVec]
  have hprod_lim : Tendsto (fun k : ℕ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∏ j ∈ Finset.range k, filterM0 h (realToComplexVec (matLin (B ^ (j + 1)) ξ)))
      atTop (𝓝 (scalingG A h ξ)) := by
    simp_rw [hprod_eq]
    rw [cascade_scalingG_eq, cascade_scalingGComplex_eq]
    exact hp.const_mul _
  simpa only [mul_one] using hprod_lim.mul hf_lim

/-- Pointwise a.e. convergence of `fourierL2 d ((cascadeOp A hlaw.exists_cube)^[k] φ₀)` to
`scalingG A h` when `𝓕 φ₀ = (2π)^{-d/2} f₀_fn` a.e., with `f₀_fn` continuous at `0` and
`f₀_fn 0 = 1`. -/
theorem tendsto_fourierL2_iterate_cascadeOp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hlaw : IsFiniteLawtonSolution A h)
    {φ₀ : L2Space d} {f₀_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ₀ : (⇑(fourierL2 d φ₀) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * f₀_fn ξ)
    (hf₀_cont : ContinuousAt f₀_fn 0) (hf₀_zero : f₀_fn 0 = 1) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume,
      Tendsto (fun k : ℕ ↦ (fourierL2 d ((cascadeOp A hlaw.exists_cube)^[k] φ₀)) ξ)
        atTop (𝓝 (scalingG A h ξ)) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let B := AT⁻¹
  have hAT_det : AT.det ≠ 0 := det_map_intCast_ne_zero.mpr (by simpa only [Matrix.det_transpose])
  have hB_det : B.det ≠ 0 := cascade_det_inv_ne_zero hAT_det
  have hk_ae : ∀ k : ℕ,
      (⇑(fourierL2 d ((cascadeOp A hlaw.exists_cube)^[k] φ₀)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
          (∏ j ∈ Finset.range k, filterM0 h (realToComplexVec (matLin (B ^ (j + 1)) ξ))) *
          f₀_fn (matLin (B ^ k) ξ) := fun k ↦ by
    have hpow_det : (B ^ k).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero k hB_det
    have hqmp := cascade_quasiMeasurePreserving_matLin (B ^ k) hpow_det
    filter_upwards [coeFn_fourierL2_iterate_cascadeOp hAdet hlaw.exists_cube φ₀ k,
      hqmp.ae_eq_comp hφ₀] with ξ hξ1 hξ2
    dsimp only [Function.comp_apply] at hξ2
    rw [hξ1, hξ2]; ring
  filter_upwards [ae_all_iff.mpr hk_ae] with ξ hξ
  exact (tendsto_cascadeFourierProd hAexp hlaw hf₀_cont hf₀_zero ξ).congr fun k ↦ (hξ k).symm

end UnitCubeAndPointwise

/-! ### 3. Orthonormality, Unconditional Weak Convergence, and Sharp Equivalence -/

section OrthonormalityAndWeakConvergence

variable {d : ℕ}

private lemma cascade_shift_orth_of_unitCubeSet {φ₀ : L2Space d}
    {φ_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ₀ : (⇑φ₀ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] (unitCubeSet d).indicator φ_fn) :
    Pairwise fun ℓ₁ ℓ₂ : Fin d → ℤ ↦
      ⟪translateL2 (intVec ℓ₁) φ₀, translateL2 (intVec ℓ₂) φ₀⟫_ℂ = 0 := by
  intro ℓ₁ ℓ₂ hne
  rw [L2.inner_def]
  have hmp₁ := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (intVec ℓ₁)).quasiMeasurePreserving
  have hmp₂ := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (intVec ℓ₂)).quasiMeasurePreserving
  have hint0 : (fun t ↦ ⟪(translateL2 (intVec ℓ₁) φ₀) t, (translateL2 (intVec ℓ₂) φ₀) t⟫_ℂ)
      =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [coeFn_translateL2 (intVec ℓ₁) φ₀, hmp₁.ae_eq_comp hφ₀,
      coeFn_translateL2 (intVec ℓ₂) φ₀, hmp₂.ae_eq_comp hφ₀] with t ht1 hc1 ht2 hc2
    dsimp only [Function.comp_apply] at hc1 hc2
    rw [ht1, hc1, ht2, hc2]
    by_cases h1 : t - intVec ℓ₁ ∈ unitCubeSet d
    · have h2 : t - intVec ℓ₂ ∉ unitCubeSet d := fun h2 ↦ hne (funext fun i ↦ by
        obtain ⟨a1, b1⟩ := mem_unitCubeSet_iff.mp h1 i
        obtain ⟨a2, b2⟩ := mem_unitCubeSet_iff.mp h2 i
        simp only [PiLp.sub_apply, intVec_apply] at a1 b1 a2 b2
        have hdiff1 : ((ℓ₁ i - ℓ₂ i : ℤ) : ℝ) < 1 := by push_cast; linarith
        have hdiff2 : (-1 : ℝ) < ((ℓ₁ i - ℓ₂ i : ℤ) : ℝ) := by push_cast; linarith
        have hi1 : ℓ₁ i - ℓ₂ i < 1 := by exact_mod_cast hdiff1
        have hi2 : -1 < ℓ₁ i - ℓ₂ i := by exact_mod_cast hdiff2
        omega)
      simp [Set.indicator_of_notMem h2]
    · simp [Set.indicator_of_notMem h1]
  rw [integral_congr_ae hint0, integral_zero]

private lemma cascade_shift_orth_cascadeFun {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    {h : (Fin d → ℤ) → ℂ} (hlaw : IsFiniteLawtonSolution A h) {f : L2Space d}
    (horth : Pairwise fun ℓ₁ ℓ₂ : Fin d → ℤ ↦
      ⟪translateL2 (intVec ℓ₁) f, translateL2 (intVec ℓ₂) f⟫_ℂ = 0) :
    (Pairwise fun ℓ₁ ℓ₂ : Fin d → ℤ ↦
      ⟪translateL2 (intVec ℓ₁) (cascadeFun A h f),
       translateL2 (intVec ℓ₂) (cascadeFun A h f)⟫_ℂ = 0) ∧
    ‖cascadeFun A h f‖ = ‖f‖ := by
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
    have hm := congrArg (A.adjugate *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hm
    exact funext fun i ↦ mul_left_cancel₀ hA (by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hm i)
  have htrans : ∀ r : Fin d → ℤ, translateL2 (intVec r) (cascadeFun A h f) =
      dilateIntL2 A (∑ m ∈ cubeLattice d N₀, h m • translateL2 (intVec (A *ᵥ r + m)) f) := by
    intro r
    rw [cascadeFun_eq_sum_cubeLattice hcube, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    change (translateL2 (intVec r) * dilateIntL2 A) (translateL2 (intVec m) f) = _
    rw [translateL2_intVec_mul_dilateIntL2 hA r]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, translateL2_add, intVec_add]
  have hinner_eq : ∀ r₁ r₂ : Fin d → ℤ,
      ⟪translateL2 (intVec r₁) (cascadeFun A h f),
       translateL2 (intVec r₂) (cascadeFun A h f)⟫_ℂ =
        if r₁ = r₂ then ((‖f‖ ^ 2 : ℝ) : ℂ) else 0 := fun r₁ r₂ ↦ by
    rw [htrans r₁, htrans r₂, (dilateIntL2 A).inner_map_map, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    have hdiag : ∀ m ∈ cubeLattice d N₀,
        (∑ n ∈ cubeLattice d N₀, starRingEnd ℂ (h m) * (h n *
          ⟪translateL2 (intVec (A *ᵥ r₁ + m)) f, translateL2 (intVec (A *ᵥ r₂ + n)) f⟫_ℂ)) =
        h (m + A *ᵥ (r₁ - r₂)) * starRingEnd ℂ (h m) * ((‖f‖ ^ 2 : ℝ) : ℂ) := fun m _ ↦ by
      let k := A *ᵥ (r₁ - r₂)
      have hterm : ∀ n ∈ cubeLattice d N₀,
          starRingEnd ℂ (h m) * (h n *
            ⟪translateL2 (intVec (A *ᵥ r₁ + m)) f, translateL2 (intVec (A *ᵥ r₂ + n)) f⟫_ℂ) =
          if n = m + k then h (m + k) * starRingEnd ℂ (h m) * ((‖f‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro n _
        by_cases hn : n = m + k
        · subst hn
          have heq : A *ᵥ r₂ + (m + k) = A *ᵥ r₁ + m := by
            dsimp only [k]; rw [Matrix.mulVec_sub]; abel
          simp only [↓reduceIte, heq, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map,
            Complex.coe_algebraMap]
          push_cast; ring
        · have hne : A *ᵥ r₁ + m ≠ A *ᵥ r₂ + n := fun h0 ↦ hn (by
            dsimp only [k]
            rw [Matrix.mulVec_sub, show n = (A *ᵥ r₂ + n) - A *ᵥ r₂ by abel, ← h0]; abel)
          simp only [hn, ite_false]
          rw [horth hne, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · rw [hcube.eq_zero_of_notMem hmem, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul]
    have htsum : (∑ m ∈ cubeLattice d N₀, h (m + A *ᵥ (r₁ - r₂)) * starRingEnd ℂ (h m)) =
        starRingEnd ℂ (∑' m : Fin d → ℤ, h m * starRingEnd ℂ (h (m + A *ᵥ (r₁ - r₂)))) := by
      rw [hcube.tsum_mul_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hlaw_k := hlaw.orthogonality ⟨r₁ - r₂, rfl⟩
    rw [Matrix.mulVecLin_apply] at hlaw_k
    rw [htsum, hlaw_k]
    by_cases hr : r₁ = r₂
    · simp [hr]
    · have hk0 : A *ᵥ (r₁ - r₂) ≠ 0 := fun h0 ↦ hr (sub_eq_zero.mp (hinj (h0.trans
        (Matrix.mulVec_zero A).symm)))
      simp [hr, hk0]
  refine ⟨fun r₁ r₂ hne ↦ by dsimp only; rw [hinner_eq r₁ r₂]; simp [hne], ?_⟩
  have h0 := hinner_eq 0 0
  rw [intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq,
    inner_self_eq_norm_sq_to_K] at h0
  simp only [↓reduceIte, Complex.coe_algebraMap] at h0
  rw [← Complex.ofReal_pow] at h0
  have hsq : ‖cascadeFun A h f‖ ^ 2 = ‖f‖ ^ 2 := Complex.ofReal_injective h0
  nlinarith [norm_nonneg (cascadeFun A h f), norm_nonneg f]

/-- Any `φ₀ : L2Space d` supported a.e. on `unitCubeSet d` with `‖φ₀‖ = 1` has orthonormal
integer translates `{T_ℓ φ₀ | ℓ ∈ ℤ^d}`. -/
theorem orthonormal_translateL2_of_unitCubeSet {φ₀ : L2Space d}
    {φ_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ₀ : (⇑φ₀ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] (unitCubeSet d).indicator φ_fn)
    (hnorm : ‖φ₀‖ = 1) :
    Orthonormal ℂ (fun ℓ : Fin d → ℤ ↦ translateL2 (intVec ℓ) φ₀) :=
  ⟨fun ℓ ↦ by rw [LinearIsometryEquiv.norm_map, hnorm], cascade_shift_orth_of_unitCubeSet hφ₀⟩

/-- The integer translates of `unitCubeL2 d` form an orthonormal family in `L2Space d`. -/
theorem orthonormal_translateL2_unitCubeL2 (d : ℕ) :
    Orthonormal ℂ (fun ℓ : Fin d → ℤ ↦ translateL2 (intVec ℓ) (unitCubeL2 d)) :=
  orthonormal_translateL2_of_unitCubeSet (coeFn_unitCubeL2 d) (norm_unitCubeL2 d)

/-- The cascade operator `cascadeFun A h` associated with a finite Lawton solution and nonsingular
`A` preserves orthonormality of integer translates `{T_ℓ f | ℓ ∈ ℤ^d}`. -/
theorem orthonormal_translateL2_cascadeFun {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    {h : (Fin d → ℤ) → ℂ} (hlaw : IsFiniteLawtonSolution A h) {f : L2Space d}
    (hf : Orthonormal ℂ (fun ℓ : Fin d → ℤ ↦ translateL2 (intVec ℓ) f)) :
    Orthonormal ℂ (fun ℓ : Fin d → ℤ ↦ translateL2 (intVec ℓ) (cascadeFun A h f)) := by
  have hf_norm : ‖f‖ = 1 := by
    have h0 := hf.1 0; dsimp only at h0
    rwa [intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq] at h0
  obtain ⟨horth, hnorm⟩ := cascade_shift_orth_cascadeFun hA hlaw hf.2
  exact ⟨fun ℓ ↦ by rw [LinearIsometryEquiv.norm_map, hnorm, hf_norm], horth⟩

/-- Unconditionally for every `d`, every `A` with `A.det ≠ 0`, and every finite Lawton solution
`h`, every cascade iterate of `unitCubeL2 d` has `L²`-norm `1`. -/
theorem norm_iterate_cascadeOp_unitCubeL2 {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    {h : (Fin d → ℤ) → ℂ} (hlaw : IsFiniteLawtonSolution A h) (k : ℕ) :
    ‖(cascadeOp A hlaw.exists_cube)^[k] (unitCubeL2 d)‖ = 1 := by
  have horth : ∀ m : ℕ, Orthonormal ℂ
      (fun ℓ : Fin d → ℤ ↦ translateL2 (intVec ℓ)
        ((cascadeOp A hlaw.exists_cube)^[m] (unitCubeL2 d))) := by
    intro m; induction m with
    | zero => simpa using orthonormal_translateL2_unitCubeL2 d
    | succ m ih =>
      rw [Function.iterate_succ_apply', cascadeOp_apply]
      exact orthonormal_translateL2_cascadeFun hA hlaw ih
  have h0 := (horth k).1 0; dsimp only at h0
  rwa [intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq] at h0

/-- **Unconditional weak convergence**: if `f₀_fn` is bounded and continuous at `0` with
`f₀_fn 0 = 1`, `𝓕 φ₀ = (2π)^{-d/2} f₀_fn` a.e., and `(‖(cascadeOp ...)^[k] φ₀‖)` is bounded,
then `(cascadeOp ...)^[k] φ₀` converges weakly in `L²(ℝ^d)` to `scalingPhi ...`. -/
theorem tendsto_inner_iterate_cascadeOp {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) {φ₀ : L2Space d}
    {f₀_fn : EuclideanSpace ℝ (Fin d) → ℂ} (hf₀_bdd : ∃ B : ℝ, ∀ ξ, ‖f₀_fn ξ‖ ≤ B)
    (hf₀_cont : ContinuousAt f₀_fn 0) (hf₀_zero : f₀_fn 0 = 1)
    (hφ₀ : (⇑(fourierL2 d φ₀) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * f₀_fn ξ)
    (hM : ∃ M : ℝ, ∀ k : ℕ, ‖(cascadeOp A hlaw.exists_cube)^[k] φ₀‖ ≤ M) (ψ : L2Space d) :
    Tendsto (fun k : ℕ ↦ ⟪ψ, (cascadeOp A hlaw.exists_cube)^[k] φ₀⟫_ℂ)
      atTop (𝓝 ⟪ψ, scalingPhi hAexp hAdet hpart hlaw⟫_ℂ) := by
  let u : ℕ → L2Space d := fun k ↦ (cascadeOp A hlaw.exists_cube)^[k] φ₀
  let φ : L2Space d := scalingPhi hAexp hAdet hpart hlaw
  obtain ⟨B, hB⟩ := hf₀_bdd
  obtain ⟨M, hM_bound⟩ := hM
  let c : ℝ := (Real.sqrt (2 * Real.pi) ^ d)⁻¹
  have hc_pos : 0 < c := by positivity
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let Bmat := AT⁻¹
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAT_det : AT.det ≠ 0 := det_map_intCast_ne_zero.mpr (by simpa only [Matrix.det_transpose])
  have hBmat_det : Bmat.det ≠ 0 := cascade_det_inv_ne_zero hAT_det
  have hu_bound : ∀ k : ℕ, ∀ᵐ ξ ∂volume, ‖(fourierL2 d (u k)) ξ‖ ≤ c * max B 0 := fun k ↦ by
    have hpow_det : (Bmat ^ k).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero k hBmat_det
    have hqmp := cascade_quasiMeasurePreserving_matLin (Bmat ^ k) hpow_det
    filter_upwards [coeFn_fourierL2_iterate_cascadeOp hAdet hlaw.exists_cube φ₀ k,
      hqmp.ae_eq_comp hφ₀] with ξ hξ1 hξ2
    dsimp only [Function.comp_apply] at hξ2
    rw [hξ1, hξ2, norm_mul, norm_mul, norm_prod]
    have hprod_le : (∏ j ∈ Finset.range k,
        ‖filterM0 h (realToComplexVec (matLin (Bmat ^ (j + 1)) ξ))‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_filterM0_le_one hpart hlaw _
    have hc_norm : ‖(((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹)‖ = c := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hc_norm]
    calc (∏ j ∈ Finset.range k, ‖filterM0 h (realToComplexVec (matLin (Bmat ^ (j + 1)) ξ))‖) *
          (c * ‖f₀_fn (matLin (Bmat ^ k) ξ)‖)
        ≤ 1 * (c * max B 0) := mul_le_mul hprod_le
          (mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left B 0)) hc_pos.le)
          (by positivity) zero_le_one
      _ = c * max B 0 := one_mul _
  have hu_ae := tendsto_fourierL2_iterate_cascadeOp hAexp hAdet hlaw hφ₀ hf₀_cont hf₀_zero
  let gψ := fourierL2 d ψ
  let ballInd : ℕ → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun R ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (⇑gψ)
  have hball_mem : ∀ R : ℕ, MemLp (ballInd R) 2 volume := fun R ↦
    (Lp.memLp gψ).indicator (measurableSet_closedBall : MeasurableSet _).nullMeasurableSet
  let ψ_approx : ℕ → L2Space d := fun R ↦ (fourierL2 d).symm ((hball_mem R).toLp (ballInd R))
  have hψ_approx_tend : Tendsto ψ_approx atTop (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun R : ℕ ↦ ‖ψ_approx R - ψ‖ ^ 2) atTop (𝓝 0) := by
      have hball_int : Integrable (fun ξ ↦ ‖gψ ξ‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gψ)).mp (Lp.memLp gψ)
      have heq_sq : ∀ R : ℕ, ‖ψ_approx R - ψ‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ballInd R ξ - gψ ξ‖ ^ 2 := fun R ↦ by
        rw [← (fourierL2 d).norm_map (ψ_approx R - ψ), map_sub, (fourierL2 d).apply_symm_apply,
          cascade_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hball_mem R).toLp (ballInd R)) gψ,
          (hball_mem R).coeFn_toLp] with ξ hξ1 hξ2
        rw [hξ1, Pi.sub_apply, hξ2]
      simp_rw [heq_sq]
      have h0 : (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ)) = 0 :=
        integral_zero (EuclideanSpace ℝ (Fin d)) ℝ
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖gψ ξ‖ ^ 2)
        (fun R ↦ ((hball_mem R).aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable gψ)).norm.pow 2)
        hball_int ?_ ?_
      · intro R; refine .of_forall fun ξ ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;>
          simp [ballInd, hmem]
      · refine .of_forall fun ξ ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun R hR ↦ ?_
        have hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hN.trans (Nat.cast_le.mpr hR)
        simp [ballInd, hmem]
    have hrt : Tendsto (fun R ↦ Real.sqrt (‖ψ_approx R - ψ‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hrt
  have hweak_approx : ∀ R : ℕ,
      Tendsto (fun k : ℕ ↦ ⟪ψ_approx R, u k⟫_ℂ) atTop (𝓝 ⟪ψ_approx R, φ⟫_ℂ) := fun R ↦ by
    have heq_inner : ∀ k : ℕ, ⟪ψ_approx R, u k⟫_ℂ =
        ∫ ξ : EuclideanSpace ℝ (Fin d), ⟪(fourierL2 d (ψ_approx R)) ξ, (fourierL2 d (u k)) ξ⟫_ℂ :=
      fun k ↦ by rw [← (fourierL2 d).inner_map_map, L2.inner_def]
    have heq_lim : ⟪ψ_approx R, φ⟫_ℂ =
        ∫ ξ : EuclideanSpace ℝ (Fin d), ⟪(fourierL2 d (ψ_approx R)) ξ, scalingG A h ξ⟫_ℂ := by
      rw [← (fourierL2 d).inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [cascade_coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw] with ξ hξ
      rw [hξ]
    simp_rw [heq_inner]; rw [heq_lim]
    have hψR_int : Integrable (fun ξ ↦ ‖(fourierL2 d (ψ_approx R)) ξ‖) volume := by
      have h1_mem : MemLp ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun _ ↦ (1 : ℝ))) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          (aestronglyMeasurable_const.indicator measurableSet_closedBall)).mpr ?_
        have hint : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun _ ↦ (1 : ℝ))) volume :=
          (integrableOn_const
            (hs := (isCompact_closedBall 0 (R : ℝ)).measure_lt_top.ne)).integrable_indicator
              measurableSet_closedBall
        exact hint.congr (.of_forall fun ξ ↦ by
          by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;> simp [hmem])
      refine ((Lp.memLp gψ).norm.integrable_mul h1_mem).congr ?_
      filter_upwards [(hball_mem R).coeFn_toLp] with ξ hξ
      rw [show fourierL2 d (ψ_approx R) = (hball_mem R).toLp (ballInd R) from
        (fourierL2 d).apply_symm_apply _, hξ]
      by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;>
        simp [ballInd, hmem]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ (c * max B 0) *
        ‖(fourierL2 d (ψ_approx R)) ξ‖)
      (fun k ↦ (L2.integrable_inner (fourierL2 d (ψ_approx R))
        (fourierL2 d (u k))).aestronglyMeasurable)
      (hψR_int.const_mul (c * max B 0)) ?_ ?_
    · intro k; filter_upwards [hu_bound k] with ξ hξ
      calc ‖⟪(fourierL2 d (ψ_approx R)) ξ, (fourierL2 d (u k)) ξ⟫_ℂ‖
          ≤ ‖(fourierL2 d (ψ_approx R)) ξ‖ * ‖(fourierL2 d (u k)) ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖(fourierL2 d (ψ_approx R)) ξ‖ * (c * max B 0) :=
            mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
        _ = (c * max B 0) * ‖(fourierL2 d (ψ_approx R)) ξ‖ := mul_comm _ _
    · filter_upwards [hu_ae] with ξ hξ
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hξ
  rw [Metric.tendsto_atTop]; intro ε hε
  let M' : ℝ := max M 0 + ‖φ‖ + 1
  have hM'_pos : 0 < M' := by dsimp only [M']; positivity
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hψ_approx_tend) (ε / (3 * M')) (by positivity)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hweak_approx R)) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hψ_dist : ‖ψ - ψ_approx R‖ < ε / (3 * M') := by
    have h := hR R le_rfl; rw [dist_eq_norm, norm_sub_rev] at h; exact h
  have h1 : ‖⟪ψ - ψ_approx R, u k⟫_ℂ‖ ≤ ‖ψ - ψ_approx R‖ * M' :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((hM_bound k).trans (by dsimp only [M']; linarith [le_max_left M 0, norm_nonneg φ]))
      (norm_nonneg _))
  have h2 : ‖⟪ψ_approx R, u k⟫_ℂ - ⟪ψ_approx R, φ⟫_ℂ‖ < ε / 3 := by
    have h := hK k hk; rwa [dist_eq_norm] at h
  have h3 : ‖⟪ψ_approx R - ψ, φ⟫_ℂ‖ ≤ ‖ψ - ψ_approx R‖ * M' := by
    calc ‖⟪ψ_approx R - ψ, φ⟫_ℂ‖ ≤ ‖ψ_approx R - ψ‖ * ‖φ‖ := norm_inner_le_norm _ _
      _ = ‖ψ - ψ_approx R‖ * ‖φ‖ := by rw [norm_sub_rev]
      _ ≤ ‖ψ - ψ_approx R‖ * M' := mul_le_mul_of_nonneg_left
          (by dsimp only [M']; linarith [le_max_right M 0]) (norm_nonneg _)
  have htri : dist ⟪ψ, u k⟫_ℂ ⟪ψ, φ⟫_ℂ ≤
      ‖⟪ψ - ψ_approx R, u k⟫_ℂ‖ + ‖⟪ψ_approx R, u k⟫_ℂ - ⟪ψ_approx R, φ⟫_ℂ‖ +
      ‖⟪ψ_approx R - ψ, φ⟫_ℂ‖ := by
    rw [dist_eq_norm, show ⟪ψ, u k⟫_ℂ - ⟪ψ, φ⟫_ℂ =
        ⟪ψ - ψ_approx R, u k⟫_ℂ + (⟪ψ_approx R, u k⟫_ℂ - ⟪ψ_approx R, φ⟫_ℂ) +
        ⟪ψ_approx R - ψ, φ⟫_ℂ by rw [inner_sub_left, inner_sub_left]; ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h13 : ‖ψ - ψ_approx R‖ * M' < ε / 3 := by
    calc ‖ψ - ψ_approx R‖ * M' < (ε / (3 * M')) * M' := mul_lt_mul_of_pos_right hψ_dist hM'_pos
      _ = ε / 3 := by field_simp [hM'_pos.ne']
  linarith

/-- Unconditional weak convergence in `L²(ℝ^d)` for iterates of `χ_{[0,1)^d}`:
`⟪ψ, Ψ^k χ_{[0,1)^d}⟫ → ⟪ψ, φ⟫` for every `ψ ∈ L²(ℝ^d)`. -/
theorem tendsto_inner_iterate_cascadeOp_unitCubeL2 {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) (ψ : L2Space d) :
    Tendsto (fun k : ℕ ↦ ⟪ψ, (cascadeOp A hlaw.exists_cube)^[k] (unitCubeL2 d)⟫_ℂ)
      atTop (𝓝 ⟪ψ, scalingPhi hAexp hAdet hpart hlaw⟫_ℂ) :=
  tendsto_inner_iterate_cascadeOp hAexp hAdet hpart hlaw
    ⟨1, norm_unitCubeFourierFactor_le_one d⟩
    (continuous_unitCubeFourierFactor d).continuousAt (unitCubeFourierFactor_zero d)
    (unitCubeL2_fourier_rep d)
    ⟨1, fun k ↦ (norm_iterate_cascadeOp_unitCubeL2 (Int.natAbs_ne_zero.mp (by omega)) hlaw k).le⟩
    ψ

/-- **Sharp `L²`-norm convergence criterion for general initial seeds**: under the Fourier
assumptions on `φ₀`, `Ψ^k φ₀ → φ` in `L²`-norm if and only if `‖Ψ^k φ₀‖ → ‖φ‖`. -/
theorem tendsto_iterate_cascadeOp_iff_tendsto_norm {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    {φ₀ : L2Space d} {f₀_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₀_bdd : ∃ B : ℝ, ∀ ξ, ‖f₀_fn ξ‖ ≤ B)
    (hf₀_cont : ContinuousAt f₀_fn 0) (hf₀_zero : f₀_fn 0 = 1)
    (hφ₀ : (⇑(fourierL2 d φ₀) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * f₀_fn ξ) :
    Tendsto (fun k : ℕ ↦ (cascadeOp A hlaw.exists_cube)^[k] φ₀)
        atTop (𝓝 (scalingPhi hAexp hAdet hpart hlaw)) ↔
      Tendsto (fun k : ℕ ↦ ‖(cascadeOp A hlaw.exists_cube)^[k] φ₀‖)
        atTop (𝓝 ‖scalingPhi hAexp hAdet hpart hlaw‖) := by
  let u : ℕ → L2Space d := fun k ↦ (cascadeOp A hlaw.exists_cube)^[k] φ₀
  let φ : L2Space d := scalingPhi hAexp hAdet hpart hlaw
  refine ⟨fun hten ↦ continuous_norm.continuousAt.tendsto.comp hten, fun hnorm ↦ ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm.eventually (Iic_mem_nhds (by linarith :
    ‖φ‖ < ‖φ‖ + 1)))
  let M : ℝ := max (‖φ‖ + 1) (∑ i ∈ Finset.range K, ‖u i‖)
  have hM : ∀ k : ℕ, ‖u k‖ ≤ M := fun k ↦ by
    by_cases hk : k < K
    · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (u i))
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · exact (hK k (Nat.le_of_not_lt hk)).trans (le_max_left _ _)
  have hweak := tendsto_inner_iterate_cascadeOp hAexp hAdet hpart hlaw
    hf₀_bdd hf₀_cont hf₀_zero hφ₀ ⟨M, hM⟩ φ
  have hre_tend : Tendsto (fun k : ℕ ↦ (⟪φ, u k⟫_ℂ).re) atTop (𝓝 (‖φ‖ ^ 2)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hweak
    rwa [show (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) φ; simpa using this] at hre
  have hsq_tend : Tendsto (fun k : ℕ ↦ ‖u k - φ‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ‖u k - φ‖ ^ 2) =
        fun k : ℕ ↦ ‖u k‖ ^ 2 - 2 * (⟪φ, u k⟫_ℂ).re + ‖φ‖ ^ 2 := by
      ext k
      rw [norm_sub_sq (𝕜 := ℂ) (u k) φ, RCLike.re_to_complex, ← inner_conj_symm (u k) φ,
        Complex.conj_re]
    rw [heq]
    have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖u k‖ ^ 2) atTop (𝓝 (‖φ‖ ^ 2)) := hnorm.pow 2
    have hlim0 : ‖φ‖ ^ 2 - 2 * ‖φ‖ ^ 2 + ‖φ‖ ^ 2 = 0 := by ring
    rw [← hlim0]
    exact (hnorm_sq.sub (hre_tend.const_mul (2 : ℝ))).add (tendsto_const_nhds (x := ‖φ‖ ^ 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrt : Tendsto (fun k : ℕ ↦ Real.sqrt (‖u k - φ‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hrt

/-- **Sharp `L²`-norm convergence criterion for `χ_{[0,1)^d}`**:
`Ψ^k χ_{[0,1)^d} → φ` in `L²(ℝ^d)` if and only if `‖φ‖ = 1`. -/
theorem tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    Tendsto (fun k : ℕ ↦ (cascadeOp A hlaw.exists_cube)^[k] (unitCubeL2 d))
        atTop (𝓝 (scalingPhi hAexp hAdet hpart hlaw)) ↔
      ‖scalingPhi hAexp hAdet hpart hlaw‖ = 1 := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  rw [tendsto_iterate_cascadeOp_iff_tendsto_norm hAexp hAdet hpart hlaw
    ⟨1, norm_unitCubeFourierFactor_le_one d⟩
    (continuous_unitCubeFourierFactor d).continuousAt (unitCubeFourierFactor_zero d)
    (unitCubeL2_fourier_rep d)]
  simp_rw [norm_iterate_cascadeOp_unitCubeL2 hAne hlaw]
  exact ⟨fun h1 ↦ (tendsto_const_nhds_iff.mp h1).symm,
    fun h1 ↦ by rw [h1]; exact tendsto_const_nhds⟩

end OrthonormalityAndWeakConvergence

/-! ### 4. Two `d = 1` Counterexamples to Unconditional `L²`-Norm Convergence -/

section Counterexamples1D

private lemma cascade_mem_intLatticeSubgroup_haarMat1D (v : Fin 1 → ℤ) :
    v ∈ Matrix.intLatticeSubgroup haarMat1D ↔ Even (v 0) := by
  rw [Matrix.mem_intLatticeSubgroup_iff]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x 0, by simp [Matrix.mulVec, dotProduct, haarMat1D_apply]; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨fun _ ↦ k, funext fun i ↦ by
      rw [Subsingleton.elim i 0]; simp [Matrix.mulVec, dotProduct, haarMat1D_apply]; omega⟩

/-- The `3`-step Haar-like filter `h(0) = h(3) = 1 / √2` on `ℤ` (`0` elsewhere), associated
with `haarMat1D = [[2]]`. -/
@[expose]
def threeStepFilter1D (n : Fin 1 → ℤ) : ℂ :=
  if n 0 = 0 ∨ n 0 = 3 then ((Real.sqrt 2 : ℂ))⁻¹ else 0

/-- Definitional equation for `threeStepFilter1D`. -/
theorem threeStepFilter1D_def (n : Fin 1 → ℤ) :
    threeStepFilter1D n =
      if n 0 = 0 ∨ n 0 = 3 then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := rfl

private lemma cascade_threeStepFilter1D_eq_zero_of_notMem {n : Fin 1 → ℤ}
    (hn : n ∉ ({(fun _ ↦ 0), (fun _ ↦ 3)} : Finset (Fin 1 → ℤ))) :
    threeStepFilter1D n = 0 := by
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rw [threeStepFilter1D_def, ite_eq_right_iff]
  rintro (h0 | h3)
  · exact absurd (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0) hn.1
  · exact absurd (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h3) hn.2

private lemma cascade_haarFilter1D_eq_zero_of_notMem {n : Fin 1 → ℤ}
    (hn : n ∉ ({(0 : Fin 1 → ℤ), (fun _ ↦ 1)} : Finset (Fin 1 → ℤ))) :
    haarFilter1D n = 0 := by
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rw [haarFilter1D_def, ite_eq_right_iff]
  rintro (h0 | h1)
  · exact absurd (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0) hn.1
  · exact absurd (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h1) hn.2

/-- `threeStepFilter1D` is a finite solution to Lawton's equations for `haarMat1D = [[2]]`. -/
theorem isFiniteLawtonSolution_threeStepFilter1D :
    IsFiniteLawtonSolution haarMat1D threeStepFilter1D := by
  have hcube : IsSupportedInCube 3 threeStepFilter1D := fun n hn ↦ by
    rw [threeStepFilter1D_def, ite_eq_right_iff]
    intro h03; exfalso; apply hn
    rw [mem_cubeLattice_iff]; intro i; rw [Subsingleton.elim i 0]
    rcases h03 with h0 | h3 <;> exact ⟨by omega, by omega⟩
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  let z0 : Fin 1 → ℤ := fun _ ↦ 0
  let z3 : Fin 1 → ℤ := fun _ ↦ 3
  have hz_ne : z0 ≠ z3 := fun h ↦ by simpa [z0, z3] using congrFun h 0
  refine ⟨⟨3, hcube⟩, fun k hk ↦ ?_, ?_⟩
  · have hsum_eq : (∑' n : Fin 1 → ℤ, threeStepFilter1D n *
          starRingEnd ℂ (threeStepFilter1D (n + k))) =
        ∑ n ∈ ({z0, z3} : Finset (Fin 1 → ℤ)),
          threeStepFilter1D n * starRingEnd ℂ (threeStepFilter1D (n + k)) :=
      tsum_eq_sum fun n hn ↦ by rw [cascade_threeStepFilter1D_eq_zero_of_notMem hn, zero_mul]
    rw [hsum_eq, Finset.sum_pair hz_ne]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [add_zero, ↓reduceIte, threeStepFilter1D_def, z0, z3, OfNat.zero_ne_ofNat,
        or_false, or_true, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, hs]; norm_num
    · have hk0' : k 0 ≠ 0 := fun h ↦ hk0 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
      obtain ⟨_, _⟩ := (cascade_mem_intLatticeSubgroup_haarMat1D k).mp hk
      have hne : k 0 ≠ 3 ∧ 3 + k 0 ≠ 0 ∧ 3 + k 0 ≠ 3 := by omega
      simp [hk0, threeStepFilter1D_def, z0, z3, hk0', hne.1, hne.2.1, hne.2.2]
  · have hsum_eq : (∑' n : Fin 1 → ℤ, threeStepFilter1D n) =
        ∑ n ∈ ({z0, z3} : Finset (Fin 1 → ℤ)), threeStepFilter1D n :=
      tsum_eq_sum fun _ hn ↦ cascade_threeStepFilter1D_eq_zero_of_notMem hn
    rw [hsum_eq, Finset.sum_pair hz_ne]
    simp only [threeStepFilter1D_def, z0, z3, OfNat.zero_ne_ofNat, or_false, or_true, ↓reduceIte]
    field_simp [hsqrt]; rw [sq, hs]; norm_num

private lemma cascade_filterM0_threeStepFilter1D (z : Fin 1 → ℂ) :
    filterM0 threeStepFilter1D z = filterM0 haarFilter1D ((3 : ℂ) • z) := by
  let z0 : Fin 1 → ℤ := 0
  let z1 : Fin 1 → ℤ := fun _ ↦ 1
  let z3 : Fin 1 → ℤ := fun _ ↦ 3
  have hz01 : z0 ≠ z1 := fun h ↦ by simpa [z0, z1] using congrFun h 0
  have hz03 : z0 ≠ z3 := fun h ↦ by simpa [z0, z3] using congrFun h 0
  rw [filterM0_def, filterM0_def]; congr 1
  have hL : (∑' n : Fin 1 → ℤ, threeStepFilter1D n *
        Complex.exp (-Complex.I * ∑ i : Fin 1, (n i : ℂ) * z i)) =
      ∑ n ∈ ({z0, z3} : Finset (Fin 1 → ℤ)),
        threeStepFilter1D n * Complex.exp (-Complex.I * ∑ i : Fin 1, (n i : ℂ) * z i) :=
    tsum_eq_sum fun n hn ↦ by rw [cascade_threeStepFilter1D_eq_zero_of_notMem hn, zero_mul]
  have hR : (∑' n : Fin 1 → ℤ, haarFilter1D n *
        Complex.exp (-Complex.I * ∑ i : Fin 1, (n i : ℂ) * ((3 : ℂ) • z) i)) =
      ∑ n ∈ ({z0, z1} : Finset (Fin 1 → ℤ)),
        haarFilter1D n * Complex.exp (-Complex.I * ∑ i : Fin 1, (n i : ℂ) * ((3 : ℂ) • z) i) :=
    tsum_eq_sum fun n hn ↦ by rw [cascade_haarFilter1D_eq_zero_of_notMem hn, zero_mul]
  rw [hL, hR, Finset.sum_pair hz03, Finset.sum_pair hz01]
  simp only [threeStepFilter1D_def, haarFilter1D_def, z0, z1, z3, Pi.zero_apply,
    OfNat.zero_ne_ofNat, zero_ne_one, or_false, or_true, ↓reduceIte, Fin.sum_univ_one, Fin.isValue,
    Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, Pi.smul_apply, smul_eq_mul, Int.cast_ofNat,
    Int.cast_one, one_mul]

/-- For `threeStepFilter1D`, `‖scalingPhi‖ < 1` (in fact `‖scalingPhi‖² ≤ 1/3`). -/
theorem norm_scalingPhi_threeStepFilter1D_lt_one :
    ‖scalingPhi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_threeStepFilter1D‖ < 1 := by
  let φ₃ := scalingPhi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
    isPartitionTriple_haarMat1D isFiniteLawtonSolution_threeStepFilter1D
  have hG_scale : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      scalingG haarMat1D threeStepFilter1D ξ =
        scalingG haarMat1D haarFilter1D ((3 : ℝ) • ξ) := fun ξ ↦ by
    rw [cascade_scalingG_eq, cascade_scalingG_eq, cascade_scalingGComplex_eq,
      cascade_scalingGComplex_eq, realToComplexVec_smul]
    congr 1; refine tprod_congr fun j ↦ ?_
    rw [Matrix.mulVec_smul]; exact cascade_filterM0_threeStepFilter1D _
  have hnorm_sq : ‖φ₃‖ ^ 2 ≤ (1 / 3 : ℝ) := by
    rw [← (fourierL2 1).norm_map φ₃, cascade_norm_sq_eq_integral]
    have heq : (fun ξ ↦ ‖(fourierL2 1 φ₃) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ ↦ ‖scalingG haarMat1D haarFilter1D ((3 : ℝ) • ξ)‖ ^ 2 := by
      filter_upwards [cascade_coeFn_fourierL2_scalingPhi isExpansive_haarMat1D
        (by rw [det_haarMat1D]; rfl) isPartitionTriple_haarMat1D
        isFiniteLawtonSolution_threeStepFilter1D] with ξ hξ
      rw [hξ, hG_scale ξ]
    rw [integral_congr_ae heq, Measure.integral_comp_smul
      (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (fun y ↦ ‖scalingG haarMat1D haarFilter1D y‖ ^ 2) (3 : ℝ), finrank_euclideanSpace_fin,
      pow_one, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 3), smul_eq_mul]
    have hle1 := (integral_norm_scalingG_sq_le_one isExpansive_haarMat1D
      (by rw [det_haarMat1D]; rfl) isPartitionTriple_haarMat1D
      isFiniteLawtonSolution_haarFilter1D).2
    linarith
  nlinarith [norm_nonneg φ₃]

/-- Counterexample 1: for `threeStepFilter1D`, `Ψ^k χ_{[0,1)}` does NOT converge in `L²`-norm to
`scalingPhi`. -/
theorem not_tendsto_iterate_cascadeOp_unitCubeL2_threeStepFilter1D :
    ¬ Tendsto (fun k : ℕ ↦
        (cascadeOp haarMat1D isFiniteLawtonSolution_threeStepFilter1D.exists_cube)^[k]
          (unitCubeL2 1))
      atTop (𝓝 (scalingPhi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
        isPartitionTriple_haarMat1D isFiniteLawtonSolution_threeStepFilter1D)) := by
  rw [tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one]
  exact norm_scalingPhi_threeStepFilter1D_lt_one.ne

private noncomputable def cascade_equivReal1D : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma cascade_mp_equivReal1D :
    MeasurePreserving cascade_equivReal1D
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma cascade_haarInv_apply (ξ : EuclideanSpace ℝ (Fin 1)) :
    matLin ((haarMat1Dᵀ.map (Int.castRingHom ℝ))⁻¹) ξ = (2⁻¹ : ℝ) • ξ := by
  have hinv : (haarMat1Dᵀ.map (Int.castRingHom ℝ))⁻¹ =
      Matrix.of (fun _ _ : Fin 1 ↦ (2⁻¹ : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, haarMat1D_apply]
  ext i; rw [Subsingleton.elim i 0]
  simp only [hinv, matLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    PiLp.smul_apply, smul_eq_mul, Fin.isValue]

private lemma cascade_filterM0_haar (ξ : EuclideanSpace ℝ (Fin 1)) :
    filterM0 haarFilter1D (realToComplexVec ((2⁻¹ : ℝ) • ξ)) =
      (1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * ((ξ 0 : ℂ) / 2))) := by
  have hcube : IsSupportedInCube 1 haarFilter1D := fun n hn ↦ by
    rw [haarFilter1D_def, ite_eq_right_iff]; intro h01; exfalso; apply hn
    rw [mem_cubeLattice_iff]; intro i; rw [Subsingleton.elim i 0]
    rcases h01 with h0 | h1 <;> exact ⟨by omega, by omega⟩
  let z0 : Fin 1 → ℤ := 0
  let z1 : Fin 1 → ℤ := fun _ ↦ 1
  have hz01 : z0 ≠ z1 := fun h ↦ by simpa [z0, z1] using congrFun h 0
  rw [filterM0_realToComplexVec_eq_sum_cubeLattice hcube]
  have hsum_eq : (∑ n ∈ cubeLattice 1 1, haarFilter1D n *
        Complex.exp (-Complex.I * (⟪intVec n, (2⁻¹ : ℝ) • ξ⟫_ℝ : ℂ))) =
      ∑ n ∈ ({z0, z1} : Finset (Fin 1 → ℤ)), haarFilter1D n *
        Complex.exp (-Complex.I * (⟪intVec n, (2⁻¹ : ℝ) • ξ⟫_ℝ : ℂ)) :=
    (Finset.sum_subset (fun n hn ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> simp [mem_cubeLattice_iff, z0, z1]) fun n _ hn ↦ by
      rw [cascade_haarFilter1D_eq_zero_of_notMem hn, zero_mul]).symm
  rw [hsum_eq, Finset.sum_pair hz01]
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  simp only [haarFilter1D_def, z0, z1, Pi.zero_apply, zero_ne_one, or_false, or_true, ↓reduceIte,
    intVec_zero, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hinner : (⟪intVec z1, (2⁻¹ : ℝ) • ξ⟫_ℝ : ℂ) = (ξ 0 : ℂ) / 2 := by
    rw [inner_intVec]; simp [z1]; ring
  rw [hinner]
  have hhalf : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, hs]; norm_num
  calc ((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ +
        ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp (-Complex.I * ((ξ 0 : ℂ) / 2)))
      = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) *
          (1 + Complex.exp (-Complex.I * ((ξ 0 : ℂ) / 2))) := by ring
    _ = (1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * ((ξ 0 : ℂ) / 2))) := by rw [hhalf]

/-- The `1`-dimensional Haar scaling function `scalingPhi` coincides with `χ_{[0, 1)}`
(`unitCubeL2 1`). -/
theorem scalingPhi_haarFilter1D_eq_unitCubeL2 :
    scalingPhi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D = unitCubeL2 1 := by
  let c : ℂ := ((Real.sqrt (2 * Real.pi) ^ 1 : ℝ) : ℂ)⁻¹
  let F : EuclideanSpace ℝ (Fin 1) → ℂ := fun ξ ↦ c * unitCubeFourierFactor 1 ξ
  let B := (haarMat1Dᵀ.map (Int.castRingHom ℝ))⁻¹
  have hstep : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      F ξ = filterM0 haarFilter1D (realToComplexVec (matLin B ξ)) * F (matLin B ξ) := fun ξ ↦ by
    have hpre : unitCubeSet 1 = cascade_equivReal1D ⁻¹' Set.Ico (0 : ℝ) 1 := by
      ext t; simp [mem_unitCubeSet_iff, cascade_equivReal1D]
    have hint_eq : ∀ s : ℝ, unitCubeFourierFactor 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ s) =
        ∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * ((x : ℂ) * (s : ℂ))) := fun s ↦ by
      rw [unitCubeFourierFactor_def, hpre]
      have heq_f : (fun t : EuclideanSpace ℝ (Fin 1) ↦
            Complex.exp (-Complex.I * (⟪t, WithLp.toLp 2 fun _ : Fin 1 ↦ s⟫_ℝ : ℂ))) =
          fun t ↦ Complex.exp (-Complex.I * ((cascade_equivReal1D t : ℂ) * (s : ℂ))) := by
        ext t; simp [cascade_equivReal1D, PiLp.inner_apply]; ring_nf
      rw [heq_f, cascade_mp_equivReal1D.setIntegral_preimage_emb
        cascade_equivReal1D.measurableEmbedding
        (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) * (s : ℂ)))),
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hξ_rep : ξ = WithLp.toLp 2 fun _ : Fin 1 ↦ ξ 0 := by ext i; fin_cases i; rfl
    have hB_rep : matLin B ξ = WithLp.toLp 2 fun _ : Fin 1 ↦ ξ 0 / 2 := by
      dsimp only [B]; rw [cascade_haarInv_apply]; ext i; fin_cases i; simp [div_eq_inv_mul]
    let ξ₀ : ℂ := (ξ 0 : ℂ)
    have hsplit : (∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) =
        (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) +
        (∫ x in (1 / 2 : ℝ)..1, Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 (1 / 2))
        ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (1 / 2) 1)).symm
    have hleft : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) =
        (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((u : ℂ) * (ξ₀ / 2))) := by
      have hc := (intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Complex.exp (-Complex.I * ((u : ℂ) * (ξ₀ / 2)))) (a := (0 : ℝ))
        (b := (1 / 2 : ℝ)) (c := (2 : ℝ))) (by norm_num : (2 : ℝ) ≠ 0)
      simp only [mul_zero, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hc
      have harg : (fun x : ℝ ↦ Complex.exp (-Complex.I * (((2 * x : ℝ) : ℂ) * (ξ₀ / 2)))) =
          fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) * ξ₀)) := by
        ext x; congr 2; push_cast; ring
      rw [harg] at hc
      calc ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))
          = (2 : ℝ)⁻¹ • ((2 : ℝ) • ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
              Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
        _ = (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((u : ℂ) * (ξ₀ / 2))) := by
            rw [hc, Complex.real_smul, Complex.real_smul, Complex.real_smul]
            push_cast; ring
    have hright : (∫ x in (1 / 2 : ℝ)..1, Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) =
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ξ₀ / 2)) *
          ∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((u : ℂ) * (ξ₀ / 2))) := by
      have hsh' : ∫ x in (1 / 2 : ℝ)..1, Complex.exp (-Complex.I * ((x : ℂ) * ξ₀)) =
          ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-Complex.I * (ξ₀ / 2)) * Complex.exp (-Complex.I * ((y : ℂ) * ξ₀)) := by
        have h1 := intervalIntegral.integral_comp_add_right
          (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) * ξ₀))) (1 / 2)
          (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        rw [show (0 + 1 / 2 : ℝ) = 1 / 2 by norm_num,
          show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] at h1
        rw [← h1]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsh', intervalIntegral.integral_const_mul, hleft]; ring
    dsimp only [F, B]
    rw [cascade_haarInv_apply, cascade_filterM0_haar, ← cascade_haarInv_apply,
      show (matLin ((haarMat1Dᵀ.map (Int.castRingHom ℝ))⁻¹) ξ) = matLin B ξ from rfl, hB_rep]
    conv_lhs => rw [hξ_rep, hint_eq (ξ 0), hsplit, hleft, hright]
    rw [hint_eq (ξ 0 / 2)]; dsimp only [ξ₀]; push_cast; ring
  have hiter : ∀ (J : ℕ) (ξ : EuclideanSpace ℝ (Fin 1)),
      F ξ = c * (∏ j ∈ Finset.range J, filterM0 haarFilter1D (realToComplexVec
          (matLin (B ^ (j + 1)) ξ))) *
        unitCubeFourierFactor 1 (matLin (B ^ J) ξ) := fun J ↦ by
    induction J with
    | zero =>
      intro ξ
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, matLin_one,
        ContinuousLinearMap.id_apply, F]
    | succ J ih =>
      intro ξ
      rw [hstep ξ, ih (matLin B ξ), Finset.prod_range_succ']
      have hpow0 : matLin B ξ = matLin (B ^ (0 + 1)) ξ := by rw [zero_add, pow_one]
      have hprod : (∏ j ∈ Finset.range J, filterM0 haarFilter1D (realToComplexVec
          (matLin (B ^ (j + 1)) (matLin B ξ)))) =
          ∏ j ∈ Finset.range J, filterM0 haarFilter1D (realToComplexVec (matLin (B ^ (j + 2)) ξ)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [← matLin_mul_apply, ← pow_succ]
      have htail : matLin (B ^ J) (matLin B ξ) = matLin (B ^ (J + 1)) ξ := by
        rw [← matLin_mul_apply, ← pow_succ]
      rw [hprod, htail, hpow0]; ring
  have hF_eq : ∀ ξ : EuclideanSpace ℝ (Fin 1), F ξ = scalingG haarMat1D haarFilter1D ξ := fun ξ ↦ by
    have hlim := tendsto_cascadeFourierProd isExpansive_haarMat1D
      isFiniteLawtonSolution_haarFilter1D (continuous_unitCubeFourierFactor 1).continuousAt
      (unitCubeFourierFactor_zero 1) ξ
    exact tendsto_const_nhds_iff.mp (hlim.congr fun J ↦ (hiter J ξ).symm)
  apply (fourierL2 1).injective
  apply Lp.ext_iff.mpr
  filter_upwards [cascade_coeFn_fourierL2_scalingPhi isExpansive_haarMat1D
    (by rw [det_haarMat1D]; rfl) isPartitionTriple_haarMat1D
    isFiniteLawtonSolution_haarFilter1D, unitCubeL2_fourier_rep 1] with ξ hξ1 hξ2
  rw [hξ1, hξ2, ← hF_eq ξ]

/-- The half-unit interval `[0, 1/2)` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def halfUnitCubeSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {t | t 0 ∈ Set.Ico (0 : ℝ) (1 / 2)}

/-- Definitional equation for `halfUnitCubeSet`. -/
theorem halfUnitCubeSet_def :
    halfUnitCubeSet = {t : EuclideanSpace ℝ (Fin 1) | t 0 ∈ Set.Ico (0 : ℝ) (1 / 2)} := rfl

/-- Membership characterization for `halfUnitCubeSet`. -/
@[simp, grind =]
theorem mem_halfUnitCubeSet_iff {t : EuclideanSpace ℝ (Fin 1)} :
    t ∈ halfUnitCubeSet ↔ 0 ≤ t 0 ∧ t 0 < 1 / 2 := by
  simp [halfUnitCubeSet_def, Set.mem_Ico]

/-- Measurability of `halfUnitCubeSet`. -/
theorem measurableSet_halfUnitCubeSet : MeasurableSet halfUnitCubeSet :=
  measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 0).measurable

/-- Lebesgue measure of `halfUnitCubeSet` is `1/2`. -/
@[simp]
theorem volume_halfUnitCubeSet :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) halfUnitCubeSet = ENNReal.ofReal (1 / 2) := by
  rw [show halfUnitCubeSet = cascade_equivReal1D ⁻¹' Set.Ico (0 : ℝ) (1 / 2) by
    ext t; simp [halfUnitCubeSet_def, cascade_equivReal1D]]
  rw [cascade_mp_equivReal1D.measure_preimage measurableSet_Ico.nullMeasurableSet,
    Real.volume_Ico, sub_zero]

/-- Square-integrability of `2 χ_{[0, 1/2)}`. -/
theorem memLp_halfUnitCubeSet_indicator :
    MemLp (halfUnitCubeSet.indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℂ))) 2 volume :=
  cascade_memLp_indicator_const measurableSet_halfUnitCubeSet
    (by rw [volume_halfUnitCubeSet]; exact ENNReal.ofReal_lt_top) 2

/-- The `1`-dimensional seed `2 χ_{[0, 1/2)}` in `L2Space 1`
(with `L¹` mass `1` and `L²` norm `√2`). -/
@[expose]
def halfUnitCubeL2 : L2Space 1 :=
  memLp_halfUnitCubeSet_indicator.toLp (halfUnitCubeSet.indicator fun _ ↦ (2 : ℂ))

/-- Definitional equation for `halfUnitCubeL2`. -/
theorem halfUnitCubeL2_def :
    halfUnitCubeL2 =
      memLp_halfUnitCubeSet_indicator.toLp (halfUnitCubeSet.indicator fun _ ↦ (2 : ℂ)) := rfl

/-- Almost-everywhere representative of `halfUnitCubeL2`. -/
theorem coeFn_halfUnitCubeL2 :
    (⇑halfUnitCubeL2 : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      halfUnitCubeSet.indicator fun _ ↦ (2 : ℂ) :=
  memLp_halfUnitCubeSet_indicator.coeFn_toLp

/-- The `L²`-norm of `halfUnitCubeL2` is `√2`. -/
@[simp]
theorem norm_halfUnitCubeL2 : ‖halfUnitCubeL2‖ = Real.sqrt 2 := by
  have h := cascade_norm_toLp_indicator_const measurableSet_halfUnitCubeSet
    (by rw [volume_halfUnitCubeSet]; exact ENNReal.ofReal_lt_top) 2
  rw [halfUnitCubeL2_def]
  change ‖(cascade_memLp_indicator_const measurableSet_halfUnitCubeSet
    (by rw [volume_halfUnitCubeSet]; exact ENNReal.ofReal_lt_top) 2).toLp _‖ = Real.sqrt 2
  rw [h, Measure.real_def, volume_halfUnitCubeSet, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The Fourier integral factor `ξ ↦ ∫_{[0, 1/2)} 2 exp (-i ⟪t, ξ⟫) dt` of `halfUnitCubeL2`. -/
@[expose]
def halfUnitCubeFourierFactor (ξ : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ∫ t in halfUnitCubeSet, (2 : ℂ) * Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))

/-- Definitional equation for `halfUnitCubeFourierFactor`. -/
theorem halfUnitCubeFourierFactor_def (ξ : EuclideanSpace ℝ (Fin 1)) :
    halfUnitCubeFourierFactor ξ =
      ∫ t in halfUnitCubeSet, (2 : ℂ) * Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) := rfl

/-- Fourier representation of `halfUnitCubeL2` in terms of `halfUnitCubeFourierFactor`. -/
theorem coeFn_fourierL2_halfUnitCubeL2 :
    (⇑(fourierL2 1 halfUnitCubeL2) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ 1 : ℝ) : ℂ)⁻¹ * halfUnitCubeFourierFactor ξ :=
  cascade_coeFn_fourierL2_indicator_const measurableSet_halfUnitCubeSet
    (by rw [volume_halfUnitCubeSet]; exact ENNReal.ofReal_lt_top) 2

/-- Continuity of `halfUnitCubeFourierFactor`. -/
theorem continuous_halfUnitCubeFourierFactor : Continuous halfUnitCubeFourierFactor :=
  cascade_continuous_fourierFactor (S := halfUnitCubeSet)
    (by rw [volume_halfUnitCubeSet]; exact ENNReal.ofReal_lt_top) 2

/-- Uniform bound `‖halfUnitCubeFourierFactor ξ‖ ≤ 1`. -/
theorem norm_halfUnitCubeFourierFactor_le_one (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖halfUnitCubeFourierFactor ξ‖ ≤ 1 := by
  rw [halfUnitCubeFourierFactor_def]
  calc ‖∫ t in halfUnitCubeSet, (2 : ℂ) * Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))‖
      ≤ ∫ t in halfUnitCubeSet, ‖(2 : ℂ) * Complex.exp (-Complex.I * (⟪t, ξ⟫_ℝ : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ in halfUnitCubeSet, (2 : ℝ) := setIntegral_congr_fun measurableSet_halfUnitCubeSet
        fun t _ ↦ by rw [norm_mul, cascade_norm_exp_neg_I_mul_inner]; norm_num
    _ = 1 := by
      rw [setIntegral_const, Measure.real_def, volume_halfUnitCubeSet,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num

/-- Value of `halfUnitCubeFourierFactor` at `0`. -/
@[simp]
theorem halfUnitCubeFourierFactor_zero : halfUnitCubeFourierFactor 0 = 1 := by
  rw [halfUnitCubeFourierFactor_def]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    setIntegral_const, Measure.real_def, volume_halfUnitCubeSet,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Every Haar cascade iterate of `halfUnitCubeL2` has `L²`-norm `√2`. -/
theorem norm_iterate_cascadeOp_halfUnitCubeL2 (k : ℕ) :
    ‖(cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[k] halfUnitCubeL2‖ =
      Real.sqrt 2 := by
  have hAne : haarMat1D.det ≠ 0 := by rw [det_haarMat1D]; norm_num
  have horth0 : Pairwise fun ℓ₁ ℓ₂ : Fin 1 → ℤ ↦
      ⟪translateL2 (intVec ℓ₁) halfUnitCubeL2,
       translateL2 (intVec ℓ₂) halfUnitCubeL2⟫_ℂ = 0 := by
    refine cascade_shift_orth_of_unitCubeSet (φ_fn := fun t ↦ if t 0 < 1 / 2 then (2 : ℂ) else 0) ?_
    filter_upwards [coeFn_halfUnitCubeL2] with t ht
    rw [ht]
    by_cases h1 : t ∈ halfUnitCubeSet
    · have h2 : t ∈ unitCubeSet 1 := mem_unitCubeSet_iff.mpr fun i ↦ by
        rw [Subsingleton.elim i 0]
        obtain ⟨a, b⟩ := mem_halfUnitCubeSet_iff.mp h1
        exact ⟨a, by linarith⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_halfUnitCubeSet_iff.mp h1).2 h]
    · by_cases h2 : t ∈ unitCubeSet 1
      · have hnot : ¬ t 0 < 1 / 2 := fun hlt ↦ h1 (mem_halfUnitCubeSet_iff.mpr
          ⟨(mem_unitCubeSet_iff.mp h2 0).1, hlt⟩)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hind : ∀ m : ℕ,
      (Pairwise fun ℓ₁ ℓ₂ : Fin 1 → ℤ ↦
        ⟪translateL2 (intVec ℓ₁)
            ((cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[m]
              halfUnitCubeL2),
         translateL2 (intVec ℓ₂)
            ((cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[m]
              halfUnitCubeL2)⟫_ℂ = 0) ∧
      ‖(cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[m]
          halfUnitCubeL2‖ = Real.sqrt 2 := by
    intro m; induction m with
    | zero => exact ⟨horth0, norm_halfUnitCubeL2⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', cascadeOp_apply]
      obtain ⟨horth', hnorm'⟩ := cascade_shift_orth_cascadeFun hAne
        isFiniteLawtonSolution_haarFilter1D ih.1
      exact ⟨horth', hnorm'.trans ih.2⟩
  exact (hind k).2

/-- The Haar cascade iterates of `halfUnitCubeL2` still converge weakly to `scalingPhi` (which
has norm `1`). -/
theorem tendsto_inner_iterate_cascadeOp_halfUnitCubeL2 (ψ : L2Space 1) :
    Tendsto (fun k : ℕ ↦
        ⟪ψ, (cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[k]
          halfUnitCubeL2⟫_ℂ)
      atTop (𝓝 ⟪ψ, scalingPhi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
        isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D⟫_ℂ) :=
  tendsto_inner_iterate_cascadeOp isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
    isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
    ⟨1, norm_halfUnitCubeFourierFactor_le_one⟩ continuous_halfUnitCubeFourierFactor.continuousAt
    halfUnitCubeFourierFactor_zero coeFn_fourierL2_halfUnitCubeL2
    ⟨Real.sqrt 2, fun k ↦ (norm_iterate_cascadeOp_halfUnitCubeL2 k).le⟩ ψ

/-- Counterexample 2: even when `‖scalingPhi‖ = 1` (for the `1`-D Haar filter) and the initial
seed `halfUnitCubeL2` satisfies `f₀_fn` continuous, bounded by `1`, with `f₀_fn 0 = 1` (so
iterates converge weakly to `scalingPhi`), `Ψ^k halfUnitCubeL2` does NOT converge in `L²`-norm to
`scalingPhi` because `‖Ψ^k halfUnitCubeL2‖ = √2 ≠ 1`. -/
theorem not_tendsto_iterate_cascadeOp_halfUnitCubeL2 :
    ¬ Tendsto (fun k : ℕ ↦
        (cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[k]
          halfUnitCubeL2)
      atTop (𝓝 (scalingPhi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
        isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D)) := by
  intro hten
  have hnorm := continuous_norm.continuousAt.tendsto.comp hten
  rw [scalingPhi_haarFilter1D_eq_unitCubeL2, norm_unitCubeL2] at hnorm
  have hnorm' : Tendsto (fun _ : ℕ ↦ Real.sqrt 2) atTop (𝓝 1) :=
    hnorm.congr fun k ↦ norm_iterate_cascadeOp_halfUnitCubeL2 k
  have hsqrt : Real.sqrt 2 = 1 := tendsto_const_nhds_iff.mp hnorm'
  have hsq : (Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [hsqrt]
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

end Counterexamples1D

end Papers.arxiv_1608_00208
