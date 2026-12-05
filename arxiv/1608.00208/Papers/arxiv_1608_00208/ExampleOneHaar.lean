module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.MRASummary

/-!
# Three-Dimensional Haar Wavelet Construction and Telescoping-Index Counterexample

Formalization of Example 1 from Section 11 of Xingde Dai, *Equations For Parseval's Frame Wavelets
In $L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`,
https://arxiv.org/abs/1608.00208), constructing the compactly supported three-dimensional Haar
scaling function and Parseval frame wavelet associated with `A₀ = S⁻¹ A S` under standard Lean
axioms, together with a concrete one-dimensional Haar counterexample refuting the off-by-one lower
index in the finite telescoping displays of Section 9.

## Main declarations

* `Papers.arxiv_1608_00208.LJ_haar1D_zero`, `Papers.arxiv_1608_00208.LJ_haar1D_one`,
  `Papers.arxiv_1608_00208.LJ_haar1D_two`, `Papers.arxiv_1608_00208.LJ_haar1D_neg_one`,
  `Papers.arxiv_1608_00208.not_sum_Icc_neg_add_one_eq_LJ_sub_haar1D`,
  `Papers.arxiv_1608_00208.not_sum_Icc_neg_add_one_projF_eq_projI_sub_haar1D`:
  exact frame-energy evaluations on the one-dimensional Haar system and refutation of the Section 9
  summation range `j ∈ [-J + 1, J]` at `J = 1`.
* `Papers.arxiv_1608_00208.example1MatA0`, `Papers.arxiv_1608_00208.example1MatS`,
  `Papers.arxiv_1608_00208.example1VecLA`, `Papers.arxiv_1608_00208.example1VecQA`,
  `Papers.arxiv_1608_00208.det_example1MatS`,
  `Papers.arxiv_1608_00208.isUnimodularInt_example1MatS`,
  `Papers.arxiv_1608_00208.det_example1MatA0`,
  `Papers.arxiv_1608_00208.example1MatA0_eq_conj`,
  `Papers.arxiv_1608_00208.isExpansive_example1MatA0`,
  `Papers.arxiv_1608_00208.isRoot_charpoly_example1MatA_iff`,
  `Papers.arxiv_1608_00208.not_isRoot_charpoly_example1MatA_sixthRoot`:
  three-dimensional Haar dilation matrices, unimodular conjugation `A₀ = S⁻¹ A S`, expansiveness,
  and characteristic-polynomial roots.
* `Papers.arxiv_1608_00208.intLatticeSubgroup_example1MatA`,
  `Papers.arxiv_1608_00208.intLatticeSubgroup_example1MatA_eq_transpose`,
  `Papers.arxiv_1608_00208.example1Lattice_eq_span_add_even`,
  `Papers.arxiv_1608_00208.isPartitionTriple_example1MatA`:
  characterization of `A ℤ³ = Aᵀ ℤ³` and verification of the Partition Theorem properties `(1)–(5)`.
* `Papers.arxiv_1608_00208.isLawtonSolution_example1_twoPoint_iff`,
  `Papers.arxiv_1608_00208.example1_twoPoint_system_iff`,
  `Papers.arxiv_1608_00208.example1Filter`,
  `Papers.arxiv_1608_00208.isSupportedInCube_example1Filter`,
  `Papers.arxiv_1608_00208.isFiniteLawtonSolution_example1Filter`:
  reduction of Lawton's equations for `{0, ℓ_A}`-supported real filters to two equations and
  uniqueness of the solution `h_0 = h_{ℓ_A} = 1 / √2`.
* `Papers.arxiv_1608_00208.example1_unitCubeL2_two_scaling`,
  `Papers.arxiv_1608_00208.dilateIntL2_example1MatS_scalingPhi_eq_unitCubeL2`,
  `Papers.arxiv_1608_00208.simScalingPhi_example1_eq_unitCubeL2`,
  `Papers.arxiv_1608_00208.example1_scalingPhi_two_scaling`,
  `Papers.arxiv_1608_00208.example1SetQPos`, `Papers.arxiv_1608_00208.example1SetQNeg`,
  `Papers.arxiv_1608_00208.coeFn_dilateIntL2_example1MatS_waveletPsi`,
  `Papers.arxiv_1608_00208.coeFn_simWaveletPsi_example1`,
  `Papers.arxiv_1608_00208.isParsevalFrameWavelet_example1`,
  `Papers.arxiv_1608_00208.example1_mra_pipeline_witness`:
  exact formulas `φ_{A₀} = χ_{[0, 1)³}` and `ψ_{A₀} = χ_{Q⁺} - χ_{Q⁻}`, Parseval frame wavelet
  property for `example1MatA0`, and non-degenerate 3D multiresolution/cascade witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9 (lines 1478–1491, finite telescoping summation bounds in the proof of
  `\ref{theom_frame}`).
* Section 11, Example 1 (lines 1831–1892).

## Formalization notes

* Section 9 (lines 1479, 1483, and 1488 of `main.tex`, `arXiv:1608.00208v1`) writes the finite
  telescoping sum over `j = -J + 1` to `J` (`∑_{j=-J+1}^J F_j = I_J - I_{-J}`). Since Proposition
  `\ref{prop:telleskope}` gives `I_{j+1} - I_j = F_j`, the true range is `j = -J` to `J - 1`
  (`Finset.Ico (-J) J`); `not_sum_Icc_neg_add_one_eq_LJ_sub_haar1D` shows the literal `[-J + 1, J]`
  identity fails for `1`-dimensional Haar at `J = 1` and `f = χ_{[0, 1)}` (`0 ≠ 1 / 2`).
* Section 11, Example 1 (line 1841 of `main.tex`, `arXiv:1608.00208v1`) lists the eigenvalues of
  `A` as `{∛2 e^{i k π / 3}, k = 0, 1, 2}`, omitting a factor of `2` in the exponent: the
  characteristic polynomial of `A` is `μ³ - 2` (`isRoot_charpoly_example1MatA_iff`), whereas at
  `k = 1` one has `(∛2 e^{i π / 3})³ = -2 ≠ 2` (`not_isRoot_charpoly_example1MatA_sixthRoot`).
* Section 11, Example 1 (lines 1888–1889 of `main.tex`, `arXiv:1608.00208v1`) writes
  `Q⁺ ≡ χ_{[0, 0.5) × [0, 1)²}` and `Q⁻ ≡ χ_{[0.5, 1) × [0, 1)²}` inside `ψ_{A₀} = χ_{Q⁺} - χ_{Q⁻}`;
  `Q⁺` and `Q⁻` denote the half-cubes themselves rather than their indicator functions.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

/-! ### 1. One-Dimensional Haar Frame Energies and Telescoping-Index Counterexample -/

section Haar1DTelescopingCounterexample

private def haar1DVec (m : ℤ) : Fin 1 → ℤ := fun _ ↦ m
private lemma haar1DVec_zero : haar1DVec 0 = 0 := rfl
private lemma haar1DVec_add (a b : ℤ) : haar1DVec (a + b) = haar1DVec a + haar1DVec b := rfl
private lemma haar1DVec_eq_self (l : Fin 1 → ℤ) : haar1DVec (l 0) = l := by ext i; fin_cases i; rfl
private lemma haar1DVec_inj {a b : ℤ} : haar1DVec a = haar1DVec b ↔ a = b :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ by rw [h]⟩

private lemma haar1D_isSupportedInCube : IsSupportedInCube 1 haarFilter1D := by
  rw [isSupportedInCube_iff]; intro n hn; rw [haarFilter1D_def]
  refine ite_eq_right_iff.mpr fun h01 ↦ False.elim (hn (mem_cubeLattice_iff.mpr fun i ↦ ?_))
  rw [Subsingleton.elim i 0]; rcases h01 with h0 | h1 <;> omega

private lemma haar1D_two_scaling_unitCubeL2 :
    unitCubeL2 1 =
      ((Real.sqrt 2 : ℂ))⁻¹ •
          dilateIntL2 haarMat1D (translateL2 (intVec (haar1DVec 0)) (unitCubeL2 1)) +
        ((Real.sqrt 2 : ℂ))⁻¹ •
          dilateIntL2 haarMat1D (translateL2 (intVec (haar1DVec 1)) (unitCubeL2 1)) := by
  have hphi := scalingPhi_eq_sum_cubeLattice isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
    isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D haar1D_isSupportedInCube
  rw [scalingPhi_haarFilter1D_eq_unitCubeL2] at hphi
  have hsub : ({haar1DVec 0, haar1DVec 1} : Finset (Fin 1 → ℤ)) ⊆ cubeLattice 1 1 := fun n hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hn
    refine mem_cubeLattice_iff.mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0]; rcases hn with rfl | rfl <;> simp [haar1DVec]
  have hzero : ∀ n ∈ cubeLattice 1 1, n ∉ ({haar1DVec 0, haar1DVec 1} : Finset (Fin 1 → ℤ)) →
      haarFilter1D n • dilateIntL2 haarMat1D (translateL2 (intVec n) (unitCubeL2 1)) = 0 := by
    intro n _ hn; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h0 : haarFilter1D n = 0 := by
      rw [haarFilter1D_def]; refine ite_eq_right_iff.mpr ?_; rintro (h0 | h1)
      · exact False.elim (hn.1 (by rw [← haar1DVec_eq_self n, h0]))
      · exact False.elim (hn.2 (by rw [← haar1DVec_eq_self n, h1]))
    rw [h0, zero_smul]
  conv_lhs => rw [hphi]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by rw [ne_eq, haar1DVec_inj]; decide)]
  simp [haarFilter1D_def, haar1DVec]

private lemma haar1D_dilate_symm_translate (m : ℤ) :
    (dilateIntL2 haarMat1D).symm (translateL2 (intVec (haar1DVec m)) (unitCubeL2 1)) =
      ((Real.sqrt 2 : ℂ))⁻¹ • translateL2 (intVec (haar1DVec (2 * m))) (unitCubeL2 1) +
        ((Real.sqrt 2 : ℂ))⁻¹ • translateL2 (intVec (haar1DVec (2 * m + 1))) (unitCubeL2 1) := by
  have hAne : haarMat1D.det ≠ 0 := by rw [det_haarMat1D]; decide
  have hmul : haarMat1D *ᵥ haar1DVec m = haar1DVec (2 * m) := by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, haar1DVec]
  have hinter : ∀ r : ℤ,
      translateL2 (intVec (haar1DVec m))
          (dilateIntL2 haarMat1D (translateL2 (intVec (haar1DVec r)) (unitCubeL2 1))) =
        dilateIntL2 haarMat1D (translateL2 (intVec (haar1DVec (2 * m + r))) (unitCubeL2 1)) := by
    intro r
    have hc := DFunLike.congr_fun (translateL2_intVec_mul_dilateIntL2 hAne (haar1DVec m))
      (translateL2 (intVec (haar1DVec r)) (unitCubeL2 1))
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at hc
    rw [hc, hmul, translateL2_add, ← intVec_add, ← haar1DVec_add]
  conv_lhs => rw [haar1D_two_scaling_unitCubeL2]
  rw [map_add, map_smul, map_smul, hinter 0, hinter 1, add_zero, map_add, map_smul, map_smul,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma haar1D_inner_translate (a b : ℤ) :
    ⟪translateL2 (intVec (haar1DVec a)) (unitCubeL2 1),
      translateL2 (intVec (haar1DVec b)) (unitCubeL2 1)⟫_ℂ = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [inner_self_eq_norm_sq_to_K, norm_unitCubeL2]
  · simp only [hab, ↓reduceIte]
    exact (orthonormal_translateL2_unitCubeL2 1).2 (by rwa [ne_eq, haar1DVec_inj])

private lemma haar1D_norm_inv_sqrt2_sq : ‖(((Real.sqrt 2 : ℂ))⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt zero_le_two]; norm_num

/-- At scale `J = 0`, the one-dimensional Haar scaling energy of `unitCubeL2 1` equals `1`. -/
theorem LJ_haar1D_zero :
    LJ isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D 0 (unitCubeL2 1) = 1 := by
  rw [LJ_def]
  simp only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq, scalingPhi_haarFilter1D_eq_unitCubeL2]
  rw [tsum_eq_single (0 : Fin 1 → ℤ)]
  · have h0 := haar1D_inner_translate 0 0
    simp only [haar1DVec_zero, intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq,
      ↓reduceIte] at h0
    simp only [intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq, h0]; norm_num
  · intro l hl
    have hl0 : 0 ≠ l 0 := fun h ↦ hl (by rw [← haar1DVec_eq_self l, ← h]; rfl)
    have hin := haar1D_inner_translate 0 (l 0); rw [haar1DVec_eq_self] at hin
    simp only [haar1DVec_zero, intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq,
      hl0, ↓reduceIte] at hin
    rw [hin, norm_zero, sq]; ring

/-- At scale `J = 1`, the one-dimensional Haar scaling energy of `unitCubeL2 1` equals `1`. -/
theorem LJ_haar1D_one :
    LJ isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D 1 (unitCubeL2 1) = 1 := by
  rw [LJ_eq_L0_adjoint, L0_def, zpow_neg_one, scalingPhi_haarFilter1D_eq_unitCubeL2]
  have hu : (dilateIntL2 haarMat1D)⁻¹ (unitCubeL2 1) =
      ((Real.sqrt 2 : ℂ))⁻¹ • translateL2 (intVec (haar1DVec 0)) (unitCubeL2 1) +
        ((Real.sqrt 2 : ℂ))⁻¹ • translateL2 (intVec (haar1DVec 1)) (unitCubeL2 1) := by
    change (dilateIntL2 haarMat1D).symm (unitCubeL2 1) = _
    simpa only [haar1DVec_zero, intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq,
      mul_zero, zero_add] using haar1D_dilate_symm_translate 0
  rw [hu, tsum_eq_sum (s := ({haar1DVec 0, haar1DVec 1} : Finset (Fin 1 → ℤ)))]
  · rw [Finset.sum_pair (by rw [ne_eq, haar1DVec_inj]; decide)]
    simp only [inner_add_left, inner_smul_left, haar1D_inner_translate, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add, RCLike.norm_conj,
      haar1D_norm_inv_sqrt2_sq]; norm_num
  · intro l hl; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have h0 : 0 ≠ l 0 := fun h ↦ hl.1 (by rw [← haar1DVec_eq_self l, ← h])
    have h1 : 1 ≠ l 0 := fun h ↦ hl.2 (by rw [← haar1DVec_eq_self l, ← h])
    rw [← haar1DVec_eq_self l, inner_add_left, inner_smul_left, inner_smul_left,
      haar1D_inner_translate, haar1D_inner_translate]; simp [h0, h1]

/-- At scale `J = 2`, the one-dimensional Haar scaling energy of `unitCubeL2 1` equals `1`. -/
theorem LJ_haar1D_two :
    LJ isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D 2 (unitCubeL2 1) = 1 := by
  rw [LJ_eq_L0_adjoint, L0_def, scalingPhi_haarFilter1D_eq_unitCubeL2]
  let w : ℤ → L2Space 1 := fun m ↦ translateL2 (intVec (haar1DVec m)) (unitCubeL2 1)
  have hzpow : (dilateIntL2 haarMat1D ^ (-2 : ℤ)) (unitCubeL2 1) =
      (dilateIntL2 haarMat1D).symm ((dilateIntL2 haarMat1D).symm (unitCubeL2 1)) := by
    rw [show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, zpow_neg_one]; rfl
  have hhalf : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  have hu1 : (dilateIntL2 haarMat1D).symm (unitCubeL2 1) =
      ((Real.sqrt 2 : ℂ))⁻¹ • w 0 + ((Real.sqrt 2 : ℂ))⁻¹ • w 1 := by
    have h0 := haar1D_dilate_symm_translate 0; simp only [mul_zero, zero_add] at h0
    have hw0 : translateL2 (intVec (haar1DVec 0)) (unitCubeL2 1) = unitCubeL2 1 := by
      simp [haar1DVec_zero]
    exact hw0 ▸ h0
  have hu2 : (dilateIntL2 haarMat1D ^ (-2 : ℤ)) (unitCubeL2 1) =
      (1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3) := by
    rw [hzpow, hu1, map_add, map_smul, map_smul, haar1D_dilate_symm_translate 0,
      haar1D_dilate_symm_translate 1]
    change ((Real.sqrt 2 : ℂ))⁻¹ • (((Real.sqrt 2 : ℂ))⁻¹ • w (2 * 0) +
        ((Real.sqrt 2 : ℂ))⁻¹ • w (2 * 0 + 1)) +
      ((Real.sqrt 2 : ℂ))⁻¹ • (((Real.sqrt 2 : ℂ))⁻¹ • w (2 * 1) +
        ((Real.sqrt 2 : ℂ))⁻¹ • w (2 * 1 + 1)) = _
    simp only [Int.reduceMul, Int.reduceAdd, smul_add, smul_smul, hhalf]; abel
  have hinner_w : ∀ m : ℤ,
      ⟪(1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3), w m⟫_ℂ =
        (1 / 2 : ℂ) * ((if 0 = m then 1 else 0) + (if 1 = m then 1 else 0) +
          (if 2 = m then 1 else 0) + (if 3 = m then 1 else 0)) := fun m ↦ by
    rw [inner_smul_left, inner_add_left, inner_add_left, inner_add_left,
      haar1D_inner_translate, haar1D_inner_translate, haar1D_inner_translate,
      haar1D_inner_translate, map_div₀, map_one, map_ofNat]
  rw [hu2]
  let S4 : Finset (Fin 1 → ℤ) := {haar1DVec 0, haar1DVec 1, haar1DVec 2, haar1DVec 3}
  rw [tsum_eq_sum (s := S4)]
  · have h0123 : haar1DVec 0 ∉ ({haar1DVec 1, haar1DVec 2, haar1DVec 3} : Finset (Fin 1 → ℤ)) ∧
        haar1DVec 1 ∉ ({haar1DVec 2, haar1DVec 3} : Finset (Fin 1 → ℤ)) ∧
        haar1DVec 2 ∉ ({haar1DVec 3} : Finset (Fin 1 → ℤ)) := by simp [haar1DVec_inj]
    dsimp only [S4]
    rw [Finset.sum_insert h0123.1, Finset.sum_insert h0123.2.1, Finset.sum_insert h0123.2.2,
      Finset.sum_singleton]
    change ‖⟪(1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3), w 0⟫_ℂ‖ ^ 2 +
      (‖⟪(1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3), w 1⟫_ℂ‖ ^ 2 +
        (‖⟪(1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3), w 2⟫_ℂ‖ ^ 2 +
          ‖⟪(1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3), w 3⟫_ℂ‖ ^ 2)) = 1
    rw [hinner_w 0, hinner_w 1, hinner_w 2, hinner_w 3]; norm_num
  · intro l hl; dsimp only [S4] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have h0 : 0 ≠ l 0 := fun h ↦ hl.1 (by rw [← haar1DVec_eq_self l, ← h])
    have h1 : 1 ≠ l 0 := fun h ↦ hl.2.1 (by rw [← haar1DVec_eq_self l, ← h])
    have h2 : 2 ≠ l 0 := fun h ↦ hl.2.2.1 (by rw [← haar1DVec_eq_self l, ← h])
    have h3 : 3 ≠ l 0 := fun h ↦ hl.2.2.2 (by rw [← haar1DVec_eq_self l, ← h])
    rw [← haar1DVec_eq_self l]
    change ‖⟪(1 / 2 : ℂ) • (w 0 + w 1 + w 2 + w 3), w (l 0)⟫_ℂ‖ ^ 2 = 0
    rw [hinner_w (l 0)]; simp [h0, h1, h2, h3]

/-- At scale `J = -1`, the one-dimensional Haar scaling energy of `unitCubeL2 1` equals `1 / 2`. -/
theorem LJ_haar1D_neg_one :
    LJ isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D (-1) (unitCubeL2 1) =
      1 / 2 := by
  rw [LJ_eq_L0_adjoint, L0_def, neg_neg, zpow_one, scalingPhi_haarFilter1D_eq_unitCubeL2]
  have hinner : ∀ l : Fin 1 → ℤ,
      ⟪dilateIntL2 haarMat1D (unitCubeL2 1), translateL2 (intVec l) (unitCubeL2 1)⟫_ℂ =
        if l = 0 then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := fun l ↦ by
    have hu0 : unitCubeL2 1 = translateL2 (intVec (haar1DVec 0)) (unitCubeL2 1) := by
      simp [haar1DVec_zero]
    conv_lhs =>
      rw [← (dilateIntL2 haarMat1D).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
        ← haar1DVec_eq_self l, haar1D_dilate_symm_translate (l 0)]
    nth_rw 1 [hu0]
    rw [inner_add_right, inner_smul_right, inner_smul_right, haar1D_inner_translate,
      haar1D_inner_translate]
    have hodd : (0 : ℤ) ≠ 2 * l 0 + 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, mul_zero, add_zero]
    by_cases hl0 : l = 0
    · subst hl0; simp
    · have hne : (0 : ℤ) ≠ 2 * l 0 := fun h0 ↦
        hl0 (by rw [← haar1DVec_eq_self l, show l 0 = 0 by omega, haar1DVec_zero])
      simp [hl0, hne]
  rw [tsum_eq_single (0 : Fin 1 → ℤ)]
  · simp only [hinner 0, ↓reduceIte, haar1D_norm_inv_sqrt2_sq]
  · intro l hl; rw [hinner l, ite_eq_right_iff.mpr fun h ↦ absurd h hl]; simp

/-- Concrete counterexample on one-dimensional Haar (`J = 1`, `f = χ_{[0, 1)}`) refuting the
off-by-one telescoping lower index `∑_{j = -J + 1}^J`: the wavelet-energy sum over `j ∈ {0, 1}`
vanishes, whereas `L_1(f) - L_{-1}(f) = 1 / 2`. -/
theorem not_sum_Icc_neg_add_one_eq_LJ_sub_haar1D :
    (∑ j ∈ Finset.Icc (-(1 : ℤ) + 1) (1 : ℤ),
      ∑' l : Fin 1 → ℤ,
        ‖⟪unitCubeL2 1,
          (dilateIntL2 haarMat1D ^ j) (translateL2 (intVec l)
            (waveletPsi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
              isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D))⟫_ℂ‖ ^ 2) ≠
      LJ isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
          (1 : ℤ) (unitCubeL2 1) -
        LJ isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
          (-(1 : ℤ)) (unitCubeL2 1) := by
  have ht0 := LJ_add_one_eq_LJ_add_tsum_waveletPsi isExpansive_haarMat1D
    (by rw [det_haarMat1D]; rfl) isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
    0 (unitCubeL2 1)
  have ht1 := LJ_add_one_eq_LJ_add_tsum_waveletPsi isExpansive_haarMat1D
    (by rw [det_haarMat1D]; rfl) isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
    1 (unitCubeL2 1)
  rw [zero_add, LJ_haar1D_one, LJ_haar1D_zero] at ht0
  rw [show (1 : ℤ) + 1 = 2 by norm_num, LJ_haar1D_two, LJ_haar1D_one] at ht1
  have hw0 : (∑' l : Fin 1 → ℤ,
      ‖⟪unitCubeL2 1, (dilateIntL2 haarMat1D ^ (0 : ℤ)) (translateL2 (intVec l)
        (waveletPsi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D))⟫_ℂ‖ ^ 2) = 0 := by
    linarith
  have hw1 : (∑' l : Fin 1 → ℤ,
      ‖⟪unitCubeL2 1, (dilateIntL2 haarMat1D ^ (1 : ℤ)) (translateL2 (intVec l)
        (waveletPsi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D))⟫_ℂ‖ ^ 2) = 0 := by
    linarith
  have hIcc : Finset.Icc (-(1 : ℤ) + 1) (1 : ℤ) = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide), hw0, hw1, LJ_haar1D_one, LJ_haar1D_neg_one]; norm_num

/-- Operator-level refutation of `∑_{j = -J + 1}^J F_j(f) = I_J(f) - I_{-J}(f)` on one-dimensional
Haar at `J = 1` and `f = unitCubeL2 1`. -/
theorem not_sum_Icc_neg_add_one_projF_eq_projI_sub_haar1D :
    (∑ j ∈ Finset.Icc (-(1 : ℤ) + 1) (1 : ℤ),
      projF isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
        isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D j (unitCubeL2 1)) ≠
      projI isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D (1 : ℤ) (unitCubeL2 1) -
        projI isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
          (-(1 : ℤ)) (unitCubeL2 1) := by
  intro heq
  have hin := congrArg (fun g : L2Space 1 ↦ ⟪g, unitCubeL2 1⟫_ℂ) heq
  rw [sum_inner, inner_sub_left, inner_projI_eq_LJ, inner_projI_eq_LJ] at hin
  have hsum : (∑ j ∈ Finset.Icc (-(1 : ℤ) + 1) (1 : ℤ),
        ⟪projF isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
          isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D j (unitCubeL2 1),
          unitCubeL2 1⟫_ℂ) =
      ((∑ j ∈ Finset.Icc (-(1 : ℤ) + 1) (1 : ℤ),
        ∑' l : Fin 1 → ℤ,
          ‖⟪unitCubeL2 1,
            (dilateIntL2 haarMat1D ^ j) (translateL2 (intVec l)
              (waveletPsi isExpansive_haarMat1D (by rw [det_haarMat1D]; rfl)
                isPartitionTriple_haarMat1D
                isFiniteLawtonSolution_haarFilter1D))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_projF_eq_tsum _ _ _ _ j _
  rw [hsum, ← Complex.ofReal_sub] at hin
  exact not_sum_Icc_neg_add_one_eq_LJ_sub_haar1D (Complex.ofReal_injective hin)

end Haar1DTelescopingCounterexample

/-! ### 2. Three-Dimensional Haar Matrices, Lattice Structure, and Partition Triple -/

section Example1MatricesAndPartition

/-- The canonical three-dimensional Haar cyclic-dilation matrix
`A₀ = ![![0, 1, 0], ![0, 0, 1], ![2, 0, 0]]`. -/
def example1MatA0 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 2 | _, _ => 0

/-- Definitional equation for `example1MatA0`. -/
theorem example1MatA0_def : example1MatA0 =
    Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 2 | _, _ => 0 := by rfl

/-- Entry evaluation for `example1MatA0`. -/
@[simp, grind =]
theorem example1MatA0_apply (i j : Fin 3) : example1MatA0 i j =
    match i, j with | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 2 | _, _ => 0 := by rfl

/-- The unimodular integer similarity matrix `S = ![![-1, 0, 1], ![1, 0, 0], ![0, 1, 0]]`. -/
def example1MatS : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => -1 | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0

/-- Definitional equation for `example1MatS`. -/
theorem example1MatS_def : example1MatS = Matrix.of fun i j ↦
    match i, j with | 0, 0 => -1 | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0 := by rfl

/-- Entry evaluation for `example1MatS`. -/
@[simp, grind =]
theorem example1MatS_apply (i j : Fin 3) : example1MatS i j =
    match i, j with | 0, 0 => -1 | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0 := by rfl

/-- The coset-representative vector `ℓ_A = ![1, 0, 0]` for `example1MatA`. -/
def example1VecLA : Fin 3 → ℤ := fun i ↦ match i with | 0 => 1 | _ => 0

/-- Definitional equation for `example1VecLA`. -/
theorem example1VecLA_def :
    example1VecLA = fun i : Fin 3 ↦ match i with | 0 => 1 | _ => 0 := by rfl

/-- Coordinate evaluation for `example1VecLA`. -/
@[simp, grind =]
theorem example1VecLA_apply (i : Fin 3) :
    example1VecLA i = match i with | 0 => 1 | _ => 0 := by rfl

/-- The parity-functional vector `q_A = ![1, 1, 0]` for `example1MatA`. -/
def example1VecQA : Fin 3 → ℤ := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 0

/-- Definitional equation for `example1VecQA`. -/
theorem example1VecQA_def :
    example1VecQA = fun i : Fin 3 ↦ match i with | 0 => 1 | 1 => 1 | 2 => 0 := by rfl

/-- Coordinate evaluation for `example1VecQA`. -/
@[simp, grind =]
theorem example1VecQA_apply (i : Fin 3) :
    example1VecQA i = match i with | 0 => 1 | 1 => 1 | 2 => 0 := by rfl

/-- `example1MatS` has determinant `1`. -/
theorem det_example1MatS : example1MatS.det = 1 := by rw [Matrix.det_fin_three]; decide

/-- `example1MatS` is a unimodular integer matrix (`|det S| = 1`). -/
theorem isUnimodularInt_example1MatS : IsUnimodularInt example1MatS := by
  rw [isUnimodularInt_iff, det_example1MatS]; rfl

/-- `example1MatA0` has determinant `2`. -/
theorem det_example1MatA0 : example1MatA0.det = 2 := by rw [Matrix.det_fin_three]; decide

/-- Matrix similarity identity `A₀ = S⁻¹ * A * S`. -/
theorem example1MatA0_eq_conj :
    example1MatA0 = example1MatS⁻¹ * example1MatA * example1MatS := by
  have hcomm : example1MatS * example1MatA0 = example1MatA * example1MatS := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc example1MatA0
      = (example1MatS⁻¹ * example1MatS) * example1MatA0 := by
          rw [isUnimodularInt_example1MatS.inv_mul_cancel, Matrix.one_mul]
    _ = example1MatS⁻¹ * (example1MatS * example1MatA0) := Matrix.mul_assoc _ _ _
    _ = example1MatS⁻¹ * example1MatA * example1MatS := by rw [hcomm, Matrix.mul_assoc]

/-- `example1MatA0` is expansive over `ℝ`. -/
theorem isExpansive_example1MatA0 : (example1MatA0.map (Int.castRingHom ℝ)).IsExpansive := by
  have hsim : IntegrallySimilarBy example1MatA0 example1MatA example1MatS := by
    rw [integrallySimilarBy_iff_mul_eq isUnimodularInt_example1MatS]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact (isExpansive_iff_of_integrallySimilarBy hsim).mp isExpansive_example1MatA

/-- Complex eigenvalues of `example1MatA` are precisely the solutions to `μ ^ 3 = 2`. -/
theorem isRoot_charpoly_example1MatA_iff (μ : ℂ) :
    (((example1MatA.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).charpoly).IsRoot μ ↔
      μ ^ 3 = 2 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly,
    show Matrix.scalar (Fin 3) μ = μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]]
  have hdet : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      ((example1MatA.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ))).det = μ ^ 3 - 2 := by
    rw [Matrix.det_fin_three]; simp [example1MatA_apply]; ring
  rw [hdet, sub_eq_zero]

/-- Witness for the missing factor of `2` in the eigenvalue phase formula: at `k = 1`,
`∛2 * exp(i * π / 3)` cubes to `-2` rather than `2`, so it is not an eigenvalue of `example1MatA`.
-/
theorem not_isRoot_charpoly_example1MatA_sixthRoot :
    ¬ (((example1MatA.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).charpoly).IsRoot
      (((2 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) * Complex.exp (Complex.I * Real.pi / 3)) := by
  rw [isRoot_charpoly_example1MatA_iff, mul_pow, ← Complex.ofReal_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul zero_le_two, show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
    ← Complex.exp_nat_mul, show (3 : ℕ) * (Complex.I * Real.pi / 3) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]
  norm_num

/-- Membership in `Matrix.intLatticeSubgroup example1MatA`: `v ∈ A ℤ³` if and only if
`v 0 - v 1` is even. -/
theorem intLatticeSubgroup_example1MatA (v : Fin 3 → ℤ) :
    v ∈ Matrix.intLatticeSubgroup example1MatA ↔ Even (v 0 - v 1) := by
  rw [Matrix.mem_intLatticeSubgroup_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have h0 : (example1MatA *ᵥ u) 0 = 2 * u 1 - u 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have h1 : (example1MatA *ᵥ u) 1 = u 2 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h0, h1]; exact ⟨u 1 - u 2, by ring⟩
  · rintro ⟨k, hk⟩; refine ⟨![v 2 - (k + v 1), k + v 1, v 1], ?_⟩; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; omega
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Equality of image lattices `A ℤ³ = Aᵀ ℤ³` for `example1MatA`. -/
theorem intLatticeSubgroup_example1MatA_eq_transpose :
    Matrix.intLatticeSubgroup example1MatA = Matrix.intLatticeSubgroup example1MatAᵀ := by
  ext v; rw [intLatticeSubgroup_example1MatA, Matrix.mem_intLatticeSubgroup_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨![-k, v 2 - k, v 0], ?_⟩; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; omega
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rintro ⟨u, rfl⟩
    have h0 : (example1MatAᵀ *ᵥ u) 0 = u 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : (example1MatAᵀ *ᵥ u) 1 = 2 * u 0 + u 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h0, h1]; exact ⟨-u 0, by ring⟩

/-- Explicit spanning decomposition `A ℤ³ = {α ![0, 0, 1] + β ![1, 1, 0] + 2 w | α, β ∈ ℤ, w ∈ ℤ³}`.
-/
theorem example1Lattice_eq_span_add_even :
    (Matrix.intLatticeSubgroup example1MatA : Set (Fin 3 → ℤ)) =
      {v : Fin 3 → ℤ | ∃ (α β : ℤ) (w : Fin 3 → ℤ),
        v = α • ![0, 0, 1] + β • ![1, 1, 0] + (2 : ℤ) • w} := by
  ext v; simp only [SetLike.mem_coe, intLatticeSubgroup_example1MatA, Set.mem_ofPred]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨v 2, v 1, ![k, 0, 0], ?_⟩; ext i; fin_cases i
    · simp; omega
    · simp
    · simp
  · rintro ⟨α, β, w, rfl⟩; refine ⟨w 0 - w 1, ?_⟩; simp; ring

/-- `(example1MatA, example1VecLA, example1VecQA)` forms an integer lattice partition triple
(`IsPartitionTriple`). -/
theorem isPartitionTriple_example1MatA :
    IsPartitionTriple example1MatA example1VecLA example1VecQA := by
  refine IsPartitionTriple.of_core (by rw [det_example1MatA]; rfl)
    intLatticeSubgroup_example1MatA_eq_transpose ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro v ⟨u, hu, rfl⟩ hv
    obtain ⟨k₁, hk₁⟩ := (intLatticeSubgroup_example1MatA u).mp hu
    obtain ⟨k₂, hk₂⟩ := (intLatticeSubgroup_example1MatA (example1VecLA + u)).mp hv
    simp only [Pi.add_apply, example1VecLA_apply] at hk₂; omega
  · ext v; simp only [Set.mem_union, Set.mem_image, SetLike.mem_coe, Set.mem_univ, iff_true]
    rcases Int.even_or_odd (v 0 - v 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ((intLatticeSubgroup_example1MatA v).mpr ⟨k, hk⟩)
    · refine Or.inl ⟨v - example1VecLA, (intLatticeSubgroup_example1MatA _).mpr ⟨k, ?_⟩, by abel⟩
      simp only [Pi.sub_apply, example1VecLA_apply]; omega
  · intro v hv; obtain ⟨k, hk⟩ := (intLatticeSubgroup_example1MatA v).mp hv
    refine ⟨k + v 1, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three, example1VecQA_apply, one_mul, zero_mul, add_zero]
    omega
  · rintro v ⟨u, hu, rfl⟩; obtain ⟨k, hk⟩ := (intLatticeSubgroup_example1MatA u).mp hu
    refine ⟨k + u 1, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, example1VecQA_apply,
      example1VecLA_apply, one_mul, zero_mul, add_zero]; omega

end Example1MatricesAndPartition

/-! ### 3. Reduced Lawton Equations, Scaling Function, and 3D Haar Wavelet -/

section Example1FilterAndWavelet

private lemma example1_zero_ne_vecLA : (0 : Fin 3 → ℤ) ≠ example1VecLA :=
  fun h ↦ by simpa using congrFun h 0

private lemma example1_pair_subset_cubeLattice :
    ({0, example1VecLA} : Finset (Fin 3 → ℤ)) ⊆ cubeLattice 3 1 := fun n hn ↦ by
  rw [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact zero_mem_cubeLattice 3 1
  · refine mem_cubeLattice_iff.mpr fun i ↦ ?_; fin_cases i <;> simp

/-- For a real filter `h : (Fin 3 → ℤ) → ℝ` supported on `{0, example1VecLA}`, Lawton's equations
associated with `example1MatA` reduce to the two algebraic equations
`h 0 ^ 2 + h example1VecLA ^ 2 = 1` and `h 0 + h example1VecLA = √2`. -/
theorem isLawtonSolution_example1_twoPoint_iff {h : (Fin 3 → ℤ) → ℝ}
    (hsupp : ∀ n : Fin 3 → ℤ, n ≠ 0 → n ≠ example1VecLA → h n = 0) :
    IsFiniteLawtonSolution example1MatA (fun n ↦ (h n : ℂ)) ↔
      h 0 ^ 2 + h example1VecLA ^ 2 = 1 ∧ h 0 + h example1VecLA = Real.sqrt 2 := by
  let S2 : Finset (Fin 3 → ℤ) := {0, example1VecLA}
  have hnotS2 : ∀ n : Fin 3 → ℤ, n ∉ S2 → h n = 0 := fun n hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; exact hsupp n hn.1 hn.2
  have hcube : IsSupportedInCube 1 (fun n ↦ (h n : ℂ)) :=
    isSupportedInCube_iff.mpr fun n hn ↦ by
      simp [hnotS2 n fun hm ↦ hn (example1_pair_subset_cubeLattice hm)]
  rw [isFiniteLawtonSolution_iff, and_iff_right ⟨1, hcube⟩, isLawtonSolution_iff]
  have hsum_lin : (∑' n : Fin 3 → ℤ, (h n : ℂ)) = ((h 0 + h example1VecLA : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := S2) fun n hn ↦ by simp [hnotS2 n hn],
      Finset.sum_pair example1_zero_ne_vecLA, Complex.ofReal_add]
  have hsum_zero : (∑' n : Fin 3 → ℤ, (h n : ℂ) * starRingEnd ℂ (h (n + 0) : ℂ)) =
      ((h 0 ^ 2 + h example1VecLA ^ 2 : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := S2) fun n hn ↦ by simp [hnotS2 n hn],
      Finset.sum_pair example1_zero_ne_vecLA]
    simp only [add_zero, Complex.conj_ofReal]; push_cast; ring
  have horth_ne : ∀ k ∈ Matrix.intLatticeSubgroup example1MatA, k ≠ 0 →
      (∑' n : Fin 3 → ℤ, (h n : ℂ) * starRingEnd ℂ (h (n + k) : ℂ)) = 0 := by
    intro k hk hkne; obtain ⟨m, hm⟩ := (intLatticeSubgroup_example1MatA k).mp hk
    have hfun : ∀ n : Fin 3 → ℤ, (h n : ℂ) * starRingEnd ℂ (h (n + k) : ℂ) = 0 := fun n ↦ by
      by_cases hn0 : n = 0
      · subst hn0
        have hkL : k ≠ example1VecLA := fun heq ↦ by
          rw [heq] at hm; simp only [example1VecLA_apply] at hm; omega
        simp [hsupp k hkne hkL]
      · by_cases hn1 : n = example1VecLA
        · subst hn1
          have hnk0 : example1VecLA + k ≠ 0 := fun heq ↦ by
            have h0 := congrFun heq 0; have h1 := congrFun heq 1
            simp only [Pi.add_apply, Pi.zero_apply, example1VecLA_apply] at h0 h1; omega
          have hnk1 : example1VecLA + k ≠ example1VecLA := fun heq ↦
            hkne (add_left_cancel (heq.trans (add_zero example1VecLA).symm))
          simp [hsupp (example1VecLA + k) hnk0 hnk1]
        · simp [hsupp n hn0 hn1]
    simp only [hfun, tsum_zero]
  constructor
  · rintro ⟨horth, hlin⟩
    have h0 := horth 0 (Matrix.intLatticeSubgroup example1MatA).zero_mem
    simp only [↓reduceIte, hsum_zero] at h0; rw [hsum_lin] at hlin
    exact ⟨by exact_mod_cast h0, Complex.ofReal_injective hlin⟩
  · rintro ⟨hsq, hlin⟩; refine ⟨fun k hk ↦ ?_, by rw [hsum_lin, hlin]⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, hsum_zero, hsq, Complex.ofReal_one]
    · simp only [hk0, ↓reduceIte]; exact horth_ne k hk hk0

/-- The real two-equation system `a ^ 2 + b ^ 2 = 1 ∧ a + b = √2` has the unique solution
`a = (√2)⁻¹` and `b = (√2)⁻¹`. -/
theorem example1_twoPoint_system_iff (a b : ℝ) :
    a ^ 2 + b ^ 2 = 1 ∧ a + b = Real.sqrt 2 ↔
      a = (Real.sqrt 2)⁻¹ ∧ b = (Real.sqrt 2)⁻¹ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  constructor
  · rintro ⟨hsq, hsum⟩
    have hdiff_sq : (a - b) ^ 2 = 0 := by
      calc (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 := by ring
        _ = 2 * 1 - Real.sqrt 2 ^ 2 := by rw [hsq, hsum]
        _ = 0 := by linarith
    have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq); subst hab
    have ha : a = (Real.sqrt 2)⁻¹ := by
      apply mul_right_cancel₀ hne2; rw [inv_mul_cancel₀ hne2]
      calc a * Real.sqrt 2 = (a + a) * Real.sqrt 2 / 2 := by ring
        _ = Real.sqrt 2 ^ 2 / 2 := by rw [hsum, sq]
        _ = 1 := by linarith
    exact ⟨ha, ha⟩
  · rintro ⟨rfl, rfl⟩; refine ⟨by rw [inv_pow, hsq2]; norm_num, ?_⟩
    apply mul_right_cancel₀ hne2; rw [add_mul, inv_mul_cancel₀ hne2, ← sq, hsq2]; norm_num

/-- The two-tap low-pass filter `h_0 = h_{ℓ_A} = (√2)⁻¹` and `h_n = 0` otherwise for
`example1MatA`. -/
def example1Filter (n : Fin 3 → ℤ) : ℂ :=
  if n = 0 ∨ n = example1VecLA then ((Real.sqrt 2 : ℂ))⁻¹ else 0

/-- Definitional equation for `example1Filter`. -/
theorem example1Filter_def (n : Fin 3 → ℤ) :
    example1Filter n = if n = 0 ∨ n = example1VecLA then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by rfl

/-- Evaluation formula for `example1Filter`. -/
@[simp, grind =]
theorem example1Filter_apply (n : Fin 3 → ℤ) :
    example1Filter n = if n = 0 ∨ n = example1VecLA then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by rfl

/-- `example1Filter` is supported in the unit integer cube `[-1, 1]³`. -/
theorem isSupportedInCube_example1Filter : IsSupportedInCube 1 example1Filter := by
  rw [isSupportedInCube_iff]; intro n hn; rw [example1Filter_apply]
  exact ite_eq_right_iff.mpr fun h ↦
    False.elim (hn (example1_pair_subset_cubeLattice (by simpa using h)))

/-- `example1Filter` is a finite solution to Lawton's equations for `example1MatA`. -/
theorem isFiniteLawtonSolution_example1Filter :
    IsFiniteLawtonSolution example1MatA example1Filter := by
  let hR : (Fin 3 → ℤ) → ℝ := fun n ↦
    if n = 0 ∨ n = example1VecLA then (Real.sqrt 2)⁻¹ else 0
  have heq : example1Filter = fun n ↦ (hR n : ℂ) := by
    ext n; dsimp only [hR]; rw [example1Filter_apply]; split_ifs <;> simp
  rw [heq, isLawtonSolution_example1_twoPoint_iff fun n hn0 hn1 ↦ by simp [hR, hn0, hn1]]
  have h0 : hR 0 = (Real.sqrt 2)⁻¹ := by simp [hR]
  have h1 : hR example1VecLA = (Real.sqrt 2)⁻¹ := by simp [hR]
  rw [h0, h1]; exact (example1_twoPoint_system_iff _ _).mpr ⟨rfl, rfl⟩

private lemma example1_sum_filter_cubeLattice {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : (Fin 3 → ℤ) → M) :
    (∑ n ∈ cubeLattice 3 1, example1Filter n • f n) =
      ((Real.sqrt 2 : ℂ))⁻¹ • f 0 + ((Real.sqrt 2 : ℂ))⁻¹ • f example1VecLA := by
  have hzero : ∀ n ∈ cubeLattice 3 1, n ∉ ({0, example1VecLA} : Finset (Fin 3 → ℤ)) →
      example1Filter n • f n = 0 := fun n _ hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [example1Filter_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h), zero_smul]
  rw [← Finset.sum_subset example1_pair_subset_cubeLattice hzero,
    Finset.sum_pair example1_zero_ne_vecLA]
  simp

private def example1VecE3 : Fin 3 → ℤ := fun i ↦ match i with | 2 => 1 | _ => 0

private lemma example1_zero_ne_vecE3 : (0 : Fin 3 → ℤ) ≠ example1VecE3 :=
  fun h ↦ by simpa [example1VecE3] using congrFun h 2

private lemma example1MatS_inv_mulVec_vecLA :
    example1MatS⁻¹ *ᵥ example1VecLA = example1VecE3 := by
  have hS : example1MatS *ᵥ example1VecE3 = example1VecLA := by ext i; fin_cases i <;> decide
  rw [← hS, Matrix.mulVec_mulVec, isUnimodularInt_example1MatS.inv_mul_cancel, Matrix.one_mulVec]

private lemma example1_qmp_matLin (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) :
    QuasiMeasurePreserving (matLin M) (volume : Measure (EuclideanSpace ℝ (Fin 3))) volume := by
  refine Measure.ContinuousLinearMap.quasiMeasurePreserving volume (matLin M) ?_
  change LinearMap.det (matLin M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 0
  rwa [det_toLinearMap_matLin]

private lemma example1_matLin_A0_apply (t : EuclideanSpace ℝ (Fin 3)) :
    matLin (example1MatA0.map (Int.castRingHom ℝ)) t 0 = t 1 ∧
      matLin (example1MatA0.map (Int.castRingHom ℝ)) t 1 = t 2 ∧
      matLin (example1MatA0.map (Int.castRingHom ℝ)) t 2 = 2 * t 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [matLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma example1_forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The half-cube `Q⁺ = [0, 1/2) × [0, 1) × [0, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
def example1SetQPos : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t | t 0 ∈ Set.Ico 0 (1 / 2) ∧ t 1 ∈ Set.Ico 0 1 ∧ t 2 ∈ Set.Ico 0 1}

/-- Definitional equation for `example1SetQPos`. -/
theorem example1SetQPos_def : example1SetQPos =
    {t | t 0 ∈ Set.Ico 0 (1 / 2) ∧ t 1 ∈ Set.Ico 0 1 ∧ t 2 ∈ Set.Ico 0 1} := by rfl

/-- Coordinate characterization of membership in `example1SetQPos`. -/
@[simp, grind =]
theorem mem_example1SetQPos_iff {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ example1SetQPos ↔
      (0 ≤ t 0 ∧ t 0 < 1 / 2) ∧ (0 ≤ t 1 ∧ t 1 < 1) ∧ (0 ≤ t 2 ∧ t 2 < 1) := by
  simp [example1SetQPos_def]

/-- The half-cube `Q⁻ = [1/2, 1) × [0, 1) × [0, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
def example1SetQNeg : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t | t 0 ∈ Set.Ico (1 / 2) 1 ∧ t 1 ∈ Set.Ico 0 1 ∧ t 2 ∈ Set.Ico 0 1}

/-- Definitional equation for `example1SetQNeg`. -/
theorem example1SetQNeg_def : example1SetQNeg =
    {t | t 0 ∈ Set.Ico (1 / 2) 1 ∧ t 1 ∈ Set.Ico 0 1 ∧ t 2 ∈ Set.Ico 0 1} := by rfl

/-- Coordinate characterization of membership in `example1SetQNeg`. -/
@[simp, grind =]
theorem mem_example1SetQNeg_iff {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ example1SetQNeg ↔
      (1 / 2 ≤ t 0 ∧ t 0 < 1) ∧ (0 ≤ t 1 ∧ t 1 < 1) ∧ (0 ≤ t 2 ∧ t 2 < 1) := by
  simp [example1SetQNeg_def]

private lemma example1_mem_unitCubeSet_A0_iff (t : EuclideanSpace ℝ (Fin 3)) :
    matLin (example1MatA0.map (Int.castRingHom ℝ)) t ∈ unitCubeSet 3 ↔ t ∈ example1SetQPos := by
  obtain ⟨h0, h1, h2⟩ := example1_matLin_A0_apply t
  rw [mem_unitCubeSet_iff, example1_forall_fin_three, h0, h1, h2, mem_example1SetQPos_iff]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨by linarith, by linarith⟩, a, b⟩,
    fun ⟨a, b, c⟩ ↦ ⟨b, c, ⟨by linarith, by linarith⟩⟩⟩

private lemma example1_mem_unitCubeSet_A0_sub_e3_iff (t : EuclideanSpace ℝ (Fin 3)) :
    matLin (example1MatA0.map (Int.castRingHom ℝ)) t - intVec example1VecE3 ∈ unitCubeSet 3 ↔
      t ∈ example1SetQNeg := by
  obtain ⟨h0, h1, h2⟩ := example1_matLin_A0_apply t
  rw [mem_unitCubeSet_iff, example1_forall_fin_three, mem_example1SetQNeg_iff]
  simp only [PiLp.sub_apply, intVec_apply, h0, h1, h2, example1VecE3, Int.cast_zero, sub_zero,
    Int.cast_one]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨by linarith, by linarith⟩, a, b⟩,
    fun ⟨a, b, c⟩ ↦ ⟨b, c, ⟨by linarith, by linarith⟩⟩⟩

private lemma example1_conj_dilate_translate (n : Fin 3 → ℤ) (g : L2Space 3) :
    dilateIntL2 example1MatS
        (dilateIntL2 example1MatA
          (translateL2 (intVec n) ((dilateIntL2 example1MatS)⁻¹ g))) =
      dilateIntL2 example1MatA0 (translateL2 (intVec (example1MatS⁻¹ *ᵥ n)) g) := by
  have hAne : example1MatA.det ≠ 0 := by rw [det_example1MatA]; decide
  have hS : example1MatS.det.natAbs = 1 := by rw [det_example1MatS]; rfl
  have hD := DFunLike.congr_fun
    (conj_dilateIntL2_zpow hAne hS example1MatA0_eq_conj 1)
    (translateL2 (intVec (example1MatS⁻¹ *ᵥ n)) g)
  have hT := DFunLike.congr_fun (conj_translateL2_intVec hS n) g
  simp only [zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply] at hD hT
  rw [← hD, ← hT]; simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]

/-- Two-scaling identity `(1 / √2) • D_{A₀}(χ_{[0, 1)³} + T_{e₃} χ_{[0, 1)³}) = χ_{[0, 1)³}` in
`L²(ℝ³)`. -/
theorem example1_unitCubeL2_two_scaling :
    ((Real.sqrt 2 : ℂ))⁻¹ • dilateIntL2 example1MatA0
        (unitCubeL2 3 + translateL2 (intVec ![0, 0, 1]) (unitCubeL2 3)) =
      unitCubeL2 3 := by
  have hA0det : example1MatA0.det.natAbs = 2 := by rw [det_example1MatA0]; rfl
  have hA0R : (example1MatA0.map (Int.castRingHom ℝ)).det ≠ 0 :=
    det_map_intCast_ne_zero.mpr (by rw [det_example1MatA0]; decide)
  have hqmp := example1_qmp_matLin (example1MatA0.map (Int.castRingHom ℝ)) hA0R
  have he3 : (![0, 0, 1] : Fin 3 → ℤ) = example1VecE3 := by ext i; fin_cases i <;> rfl
  rw [he3]
  let S2 : Finset (Fin 3 → ℤ) := {0, example1VecE3}
  let c : (Fin 3 → ℤ) → ℂ := fun _ ↦ ((Real.sqrt 2 : ℂ))⁻¹
  have hrewrite : ((Real.sqrt 2 : ℂ))⁻¹ • dilateIntL2 example1MatA0
        (unitCubeL2 3 + translateL2 (intVec example1VecE3) (unitCubeL2 3)) =
      ∑ m ∈ S2, c m • dilateIntL2 example1MatA0 (translateL2 (intVec m) (unitCubeL2 3)) := by
    rw [Finset.sum_pair example1_zero_ne_vecE3]; simp [c]
  have hsqrt : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne')
  rw [hrewrite]; apply Lp.ext_iff.mpr
  filter_upwards [coeFn_sum_dilateIntL2_translateL2 hA0det S2 c (unitCubeL2 3),
    hqmp.ae_eq_comp (coeFn_unitCubeL2 3),
    ((measurePreserving_sub_right volume (intVec example1VecE3)).quasiMeasurePreserving.comp
      hqmp).ae_eq_comp (coeFn_unitCubeL2 3),
    coeFn_unitCubeL2 3] with t ht_sum ht0 hte3 ht_rhs
  dsimp only [Function.comp_apply] at ht0 hte3
  rw [ht_sum, Finset.sum_pair example1_zero_ne_vecE3, intVec_zero, sub_zero, ht0, hte3, ht_rhs]
  dsimp only [c]; rw [mul_add, ← mul_assoc, ← mul_assoc, hsqrt, one_mul, one_mul]
  by_cases ht : t ∈ unitCubeSet 3
  · rw [Set.indicator_of_mem ht]
    have ht' := example1_forall_fin_three.mp (mem_unitCubeSet_iff.mp ht)
    by_cases hhalf : t 0 < 1 / 2
    · have hpos : t ∈ example1SetQPos := mem_example1SetQPos_iff.mpr ⟨⟨ht'.1.1, hhalf⟩, ht'.2⟩
      have hneg : t ∉ example1SetQNeg := fun hn ↦ by linarith [(mem_example1SetQNeg_iff.mp hn).1.1]
      rw [Set.indicator_of_mem ((example1_mem_unitCubeSet_A0_iff t).mpr hpos),
        Set.indicator_of_notMem (mt (example1_mem_unitCubeSet_A0_sub_e3_iff t).mp hneg), add_zero]
    · have hpos : t ∉ example1SetQPos := fun hp ↦ hhalf (mem_example1SetQPos_iff.mp hp).1.2
      have hneg : t ∈ example1SetQNeg :=
        mem_example1SetQNeg_iff.mpr ⟨⟨not_lt.mp hhalf, ht'.1.2⟩, ht'.2⟩
      rw [Set.indicator_of_notMem (mt (example1_mem_unitCubeSet_A0_iff t).mp hpos),
        Set.indicator_of_mem ((example1_mem_unitCubeSet_A0_sub_e3_iff t).mpr hneg), zero_add]
  · rw [Set.indicator_of_notMem ht]
    have hpos : t ∉ example1SetQPos := fun hp ↦ ht (by
      obtain ⟨h0, h1, h2⟩ := mem_example1SetQPos_iff.mp hp
      exact mem_unitCubeSet_iff.mpr (example1_forall_fin_three.mpr ⟨⟨h0.1, by linarith⟩, h1, h2⟩))
    have hneg : t ∉ example1SetQNeg := fun hn ↦ ht (by
      obtain ⟨h0, h1, h2⟩ := mem_example1SetQNeg_iff.mp hn
      exact mem_unitCubeSet_iff.mpr (example1_forall_fin_three.mpr ⟨⟨by linarith, h0.2⟩, h1, h2⟩))
    rw [Set.indicator_of_notMem (mt (example1_mem_unitCubeSet_A0_iff t).mp hpos),
      Set.indicator_of_notMem (mt (example1_mem_unitCubeSet_A0_sub_e3_iff t).mp hneg), add_zero]

/-- **Exact 3D Haar scaling function**: under unimodular conjugation `U_S`, the scaling function
`scalingPhi` associated with `(example1MatA, example1Filter)` equals the indicator `unitCubeL2 3`
of `[0, 1)³`. -/
theorem dilateIntL2_example1MatS_scalingPhi_eq_unitCubeL2 :
    dilateIntL2 example1MatS
      (scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
        isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter) =
      unitCubeL2 3 := by
  let u₀ : L2Space 3 := (dilateIntL2 example1MatS)⁻¹ (unitCubeL2 3)
  have hcas_S : dilateIntL2 example1MatS (cascadeFun example1MatA example1Filter u₀) =
      unitCubeL2 3 := by
    rw [cascadeFun_eq_sum_cubeLattice isSupportedInCube_example1Filter example1MatA u₀,
      example1_sum_filter_cubeLattice, map_add, map_smul, map_smul,
      example1_conj_dilate_translate 0, example1_conj_dilate_translate example1VecLA,
      Matrix.mulVec_zero, example1MatS_inv_mulVec_vecLA]
    have he3 : example1VecE3 = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
    simp only [intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq, he3,
      ← smul_add, ← map_add]
    exact example1_unitCubeL2_two_scaling
  have hfix : cascadeOp example1MatA isFiniteLawtonSolution_example1Filter.exists_cube u₀ = u₀ := by
    apply (dilateIntL2 example1MatS).injective; rw [cascadeOp_apply, hcas_S]
    exact ((dilateIntL2 example1MatS).apply_symm_apply (unitCubeL2 3)).symm
  have hiter : ∀ k : ℕ,
      (cascadeOp example1MatA isFiniteLawtonSolution_example1Filter.exists_cube)^[k] u₀ = u₀ :=
    fun k ↦ Function.iterate_fixed hfix k
  have hSne : example1MatS.det ≠ 0 := by rw [det_example1MatS]; decide
  have hST_abs : example1MatSᵀ.det.natAbs = 1 := by
    rw [Matrix.det_transpose, det_example1MatS]; rfl
  have hST_R : (example1MatSᵀ.map (Int.castRingHom ℝ)).det ≠ 0 :=
    det_map_intCast_ne_zero.mpr (by rw [Matrix.det_transpose, det_example1MatS]; decide)
  have hfourier_u0 : fourierL2 3 u₀ = dilateIntL2 example1MatSᵀ (fourierL2 3 (unitCubeL2 3)) := by
    have hfc : fourierConj ((dilateIntL2 example1MatS)⁻¹) = dilateIntL2 example1MatSᵀ := by
      rw [fourierConj_inv, fourierConj_dilateIntL2 hSne, inv_inv]
    have hap := DFunLike.congr_fun hfc (fourierL2 3 (unitCubeL2 3))
    rwa [fourierConj_apply, LinearIsometryEquiv.symm_apply_apply] at hap
  let f₀_fn : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun ξ ↦ unitCubeFourierFactor 3 (matLin (example1MatSᵀ.map (Int.castRingHom ℝ)) ξ)
  have hu0_rep : (⇑(fourierL2 3 u₀) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * f₀_fn ξ := by
    rw [hfourier_u0]
    filter_upwards [coeFn_dilateIntL2_of_natAbs_det_eq_one hST_abs (fourierL2 3 (unitCubeL2 3)),
      (example1_qmp_matLin _ hST_R).ae_eq_comp (unitCubeL2_fourier_rep 3)] with ξ h1 h2
    dsimp only [Function.comp_apply] at h2; rw [h1, h2]
  have hu0_eq : u₀ = scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter := by
    refine ext_inner_left ℂ fun ψ ↦ ?_
    have hlim := tendsto_inner_iterate_cascadeOp isExpansive_example1MatA
      (by rw [det_example1MatA]; rfl) isPartitionTriple_example1MatA
      isFiniteLawtonSolution_example1Filter
      ⟨1, fun ξ ↦ norm_unitCubeFourierFactor_le_one 3 _⟩
      ((continuous_unitCubeFourierFactor 3).comp (matLin _).continuous).continuousAt
      (by simp [unitCubeFourierFactor_zero]) hu0_rep ⟨‖u₀‖, fun k ↦ by rw [hiter k]⟩ ψ
    exact tendsto_const_nhds_iff.mp (hlim.congr fun k ↦ by rw [hiter k])
  rw [← hu0_eq]; exact (dilateIntL2 example1MatS).apply_symm_apply (unitCubeL2 3)

/-- Two-scaling fixed-point equation `φ_A = (1 / √2) • D_A(φ_A + T_{ℓ_A} φ_A)` for
`(example1MatA, example1Filter)`. -/
theorem example1_scalingPhi_two_scaling :
    scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
        isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter =
      ((Real.sqrt 2 : ℂ))⁻¹ • dilateIntL2 example1MatA
        (scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
            isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter +
          translateL2 (intVec example1VecLA)
            (scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
              isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter)) := by
  let φ := scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
    isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter
  have hphi := scalingPhi_eq_sum_cubeLattice isExpansive_example1MatA
    (by rw [det_example1MatA]; rfl) isPartitionTriple_example1MatA
    isFiniteLawtonSolution_example1Filter isSupportedInCube_example1Filter
  change φ = ((Real.sqrt 2 : ℂ))⁻¹ • dilateIntL2 example1MatA
    (φ + translateL2 (intVec example1VecLA) φ)
  change φ = ∑ n ∈ cubeLattice 3 1,
    example1Filter n • dilateIntL2 example1MatA (translateL2 (intVec n) φ) at hphi
  conv_lhs => rw [hphi]
  rw [example1_sum_filter_cubeLattice]; simp [map_add, smul_add]

/-- **Exact 3D Haar wavelet**: under unimodular conjugation `U_S`, the wavelet `waveletPsi`
associated with `(example1MatA, example1VecLA, example1VecQA, example1Filter)` agrees almost
everywhere with `χ_{Q⁺} - χ_{Q⁻}`. -/
theorem coeFn_dilateIntL2_example1MatS_waveletPsi :
    (⇑(dilateIntL2 example1MatS
      (waveletPsi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
        isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter)) :
      EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun t ↦ example1SetQPos.indicator (fun _ ↦ (1 : ℂ)) t -
        example1SetQNeg.indicator (fun _ ↦ (1 : ℂ)) t := by
  let φ := scalingPhi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
    isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter
  have hφ_inv : φ = (dilateIntL2 example1MatS)⁻¹ (unitCubeL2 3) := by
    apply (dilateIntL2 example1MatS).injective
    rw [dilateIntL2_example1MatS_scalingPhi_eq_unitCubeL2]
    exact ((dilateIntL2 example1MatS).apply_symm_apply (unitCubeL2 3)).symm
  have hpsi := waveletPsi_eq_sum_cubeLattice isExpansive_example1MatA
    (by rw [det_example1MatA]; rfl) isPartitionTriple_example1MatA
    isFiniteLawtonSolution_example1Filter isSupportedInCube_example1Filter
  have hsub : ({0, example1VecLA} : Finset (Fin 3 → ℤ)) ⊆
      cubeLattice 3 (waveletCoeffCubeRadius example1VecLA 1) :=
    Finset.Subset.trans example1_pair_subset_cubeLattice (cubeLattice_mono (Nat.le_add_right 1 _))
  have hzero : ∀ n ∈ cubeLattice 3 (waveletCoeffCubeRadius example1VecLA 1),
      n ∉ ({0, example1VecLA} : Finset (Fin 3 → ℤ)) →
      waveletCoeff example1VecLA example1VecQA example1Filter n •
        dilateIntL2 example1MatA (translateL2 (intVec n) φ) = 0 := fun n _ hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hnot : ¬ (example1VecLA - n = 0 ∨ example1VecLA - n = example1VecLA) := by
      rintro (h1 | h2)
      · exact hn.2 (sub_eq_zero.mp h1).symm
      · exact hn.1 (sub_eq_self.mp h2)
    rw [waveletCoeff_apply, example1Filter_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
      map_zero, mul_zero, zero_smul]
  have hc0 : waveletCoeff example1VecLA example1VecQA example1Filter 0 =
      ((Real.sqrt 2 : ℂ))⁻¹ := by rw [waveletCoeff_apply]; simp
  have hc1 : waveletCoeff example1VecLA example1VecQA example1Filter example1VecLA =
      -((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [waveletCoeff_apply]
    have hdot : example1VecQA ⬝ᵥ example1VecLA = 1 := by simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, sub_self, example1Filter_apply]; simp
  let S2 : Finset (Fin 3 → ℤ) := {0, example1VecE3}
  let cw : (Fin 3 → ℤ) → ℂ := fun m ↦
    if m = 0 then ((Real.sqrt 2 : ℂ))⁻¹ else -((Real.sqrt 2 : ℂ))⁻¹
  have hUS_psi : dilateIntL2 example1MatS
      (waveletPsi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
        isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter) =
      ∑ m ∈ S2, cw m • dilateIntL2 example1MatA0 (translateL2 (intVec m) (unitCubeL2 3)) := by
    rw [hpsi, ← Finset.sum_subset hsub hzero, Finset.sum_pair example1_zero_ne_vecLA]
    change dilateIntL2 example1MatS (waveletCoeff example1VecLA example1VecQA example1Filter 0 •
          dilateIntL2 example1MatA (translateL2 (intVec 0) φ) +
        waveletCoeff example1VecLA example1VecQA example1Filter example1VecLA •
          dilateIntL2 example1MatA (translateL2 (intVec example1VecLA) φ)) = _
    rw [hc0, hc1, hφ_inv, map_add, map_smul, map_smul, example1_conj_dilate_translate 0,
      example1_conj_dilate_translate example1VecLA, Matrix.mulVec_zero,
      example1MatS_inv_mulVec_vecLA, Finset.sum_pair example1_zero_ne_vecE3]
    simp [cw, example1_zero_ne_vecE3.symm]
  have hA0det : example1MatA0.det.natAbs = 2 := by rw [det_example1MatA0]; rfl
  have hA0R : (example1MatA0.map (Int.castRingHom ℝ)).det ≠ 0 :=
    det_map_intCast_ne_zero.mpr (by rw [det_example1MatA0]; decide)
  have hqmp := example1_qmp_matLin (example1MatA0.map (Int.castRingHom ℝ)) hA0R
  have hsqrt : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne')
  rw [hUS_psi]
  filter_upwards [coeFn_sum_dilateIntL2_translateL2 hA0det S2 cw (unitCubeL2 3),
    hqmp.ae_eq_comp (coeFn_unitCubeL2 3),
    ((measurePreserving_sub_right volume (intVec example1VecE3)).quasiMeasurePreserving.comp
      hqmp).ae_eq_comp (coeFn_unitCubeL2 3)] with t ht_sum ht0 hte3
  dsimp only [Function.comp_apply] at ht0 hte3
  rw [ht_sum, Finset.sum_pair example1_zero_ne_vecE3, intVec_zero, sub_zero, ht0, hte3]
  have hcw0 : cw 0 = ((Real.sqrt 2 : ℂ))⁻¹ := by simp [cw]
  have hcwe3 : cw example1VecE3 = -((Real.sqrt 2 : ℂ))⁻¹ := by
    simp [cw, example1_zero_ne_vecE3.symm]
  rw [hcw0, hcwe3, mul_add, ← mul_assoc, hsqrt, one_mul, neg_mul, mul_neg, ← mul_assoc, hsqrt,
    one_mul, ← sub_eq_add_neg]
  have hp : (unitCubeSet 3).indicator (fun _ ↦ (1 : ℂ))
      (matLin (example1MatA0.map (Int.castRingHom ℝ)) t) =
      example1SetQPos.indicator (fun _ ↦ (1 : ℂ)) t := by
    by_cases hp : t ∈ example1SetQPos
    · rw [Set.indicator_of_mem hp,
        Set.indicator_of_mem ((example1_mem_unitCubeSet_A0_iff t).mpr hp)]
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (mt (example1_mem_unitCubeSet_A0_iff t).mp hp)]
  have hn : (unitCubeSet 3).indicator (fun _ ↦ (1 : ℂ))
      (matLin (example1MatA0.map (Int.castRingHom ℝ)) t - intVec example1VecE3) =
      example1SetQNeg.indicator (fun _ ↦ (1 : ℂ)) t := by
    by_cases hn : t ∈ example1SetQNeg
    · rw [Set.indicator_of_mem hn,
        Set.indicator_of_mem ((example1_mem_unitCubeSet_A0_sub_e3_iff t).mpr hn)]
    · rw [Set.indicator_of_notMem hn,
        Set.indicator_of_notMem (mt (example1_mem_unitCubeSet_A0_sub_e3_iff t).mp hn)]
  rw [hp, hn]

/-- Exact identity `simScalingPhi example1MatS ... = unitCubeL2 3` for the conjugated 3D Haar
scaling function `φ_{A₀}` associated with `example1MatA0`. -/
theorem simScalingPhi_example1_eq_unitCubeL2 :
    simScalingPhi example1MatS isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter = unitCubeL2 3 := by
  rw [simScalingPhi_def]
  exact dilateIntL2_example1MatS_scalingPhi_eq_unitCubeL2

/-- Almost-everywhere evaluation `ψ_{A₀} = χ_{Q⁺} - χ_{Q⁻}` stated directly on `simWaveletPsi`. -/
theorem coeFn_simWaveletPsi_example1 :
    (⇑(simWaveletPsi example1MatS isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter) :
      EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun t ↦ example1SetQPos.indicator (fun _ ↦ (1 : ℂ)) t -
        example1SetQNeg.indicator (fun _ ↦ (1 : ℂ)) t := by
  rw [simWaveletPsi_def]
  exact coeFn_dilateIntL2_example1MatS_waveletPsi

/-- The conjugated 3D Haar wavelet `ψ_{A₀}` is a compactly supported Parseval's frame wavelet in
`L²(ℝ³)` associated with the non-diagonal dilation matrix `example1MatA0`. -/
theorem isParsevalFrameWavelet_example1 :
    IsParsevalFrameWavelet example1MatA0
      (simWaveletPsi example1MatS isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
        isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter) :=
  isParsevalFrameWavelet_simWaveletPsi isExpansive_example1MatA (by rw [det_example1MatA]; rfl)
    (by rw [det_example1MatS]; rfl) example1MatA0_eq_conj
    isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter

/-- Non-degenerate `3`-dimensional instantiation of the full multiresolution and strong `L²`-norm
cascade pipeline for `example1MatA0` (`d = 3`, non-diagonal `A₀`, non-identity unimodular `S`). -/
theorem example1_mra_pipeline_witness :
    let hdetA : example1MatA.det.natAbs = 2 := by rw [det_example1MatA]; rfl
    let φA := scalingPhi isExpansive_example1MatA hdetA
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter
    let φA0 := simScalingPhi example1MatS isExpansive_example1MatA hdetA
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter
    let ψA0 := simWaveletPsi example1MatS isExpansive_example1MatA hdetA
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter
    IsParsevalFrameWavelet example1MatA0 ψA0 ∧
      φA0 = unitCubeL2 3 ∧
      Tendsto (fun k : ℕ ↦
          (cascadeOp example1MatA isFiniteLawtonSolution_example1Filter.exists_cube)^[k]
            (unitCubeL2 3))
        atTop (𝓝 φA) ∧
      (∀ n : ℤ, mraSubmodule example1MatA0 φA0 n ≤ mraSubmodule example1MatA0 φA0 (n + 1)) ∧
      closure (⋃ n : ℤ, (mraSubmodule example1MatA0 φA0 n : Set (L2Space 3))) = Set.univ := by
  intro hdetA φA φA0 ψA0
  have hS : example1MatS.det.natAbs = 1 := by rw [det_example1MatS]; rfl
  have hnorm : ‖φA‖ = 1 := by
    have h1 : ‖dilateIntL2 example1MatS φA‖ = ‖unitCubeL2 3‖ :=
      congrArg (‖·‖) dilateIntL2_example1MatS_scalingPhi_eq_unitCubeL2
    rwa [LinearIsometryEquiv.norm_map, norm_unitCubeL2] at h1
  exact ⟨isParsevalFrameWavelet_example1,
    simScalingPhi_example1_eq_unitCubeL2,
    (tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one
      isExpansive_example1MatA hdetA isPartitionTriple_example1MatA
      isFiniteLawtonSolution_example1Filter).mpr hnorm,
    mraSubmodule_mono isExpansive_example1MatA hdetA hS example1MatA0_eq_conj
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter,
    closure_iUnion_mraSubmodule_eq_univ isExpansive_example1MatA hdetA hS example1MatA0_eq_conj
      isPartitionTriple_example1MatA isFiniteLawtonSolution_example1Filter⟩

end Example1FilterAndWavelet

end Papers.arxiv_1608_00208
