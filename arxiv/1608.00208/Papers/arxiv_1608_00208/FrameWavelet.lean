module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.TelescopingIdentity
public import Papers.arxiv_1608_00208.FrequencyCutoffAndDecay
public import Papers.arxiv_1608_00208.FrameIdentity

/-!
# Positive-Scale Frame Energy Convergence and Parseval Frame Wavelet Theorem

Formalization of the positive-scale frame energy limit (`\label{prop:isnorm}`, together with its
Appendix decomposition into `U_J` and `V_J` and intermediate equations `\label{eq:r}`,
`\label{eq:s}`, `\label{eq:i}`, and `\label{eq:haha}`) and the Parseval frame wavelet theorem
(`\label{theom_frame}` and `\label{eq:psieq2}`) in Section 9 of Xingde Dai, *Equations For
Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1608_00208.frameEnergyUJ`, `Papers.arxiv_1608_00208.frameEnergyVJ`,
  `Papers.arxiv_1608_00208.frameEnergyUJ_eq_scalingG`,
  `Papers.arxiv_1608_00208.frameEnergyVJ_eq_scalingG`,
  `Papers.arxiv_1608_00208.LJ_eq_frameEnergyUJ_add_frameEnergyVJ`
* `Papers.arxiv_1608_00208.tendsto_frameEnergyUJ`
* `Papers.arxiv_1608_00208.eventually_frameEnergyVJ_cutoffLow_eq_zero`,
  `Papers.arxiv_1608_00208.tendsto_frameEnergyVJ_cutoffLow`,
  `Papers.arxiv_1608_00208.tendsto_LJ_cutoffLow`
* `Papers.arxiv_1608_00208.cutoffCrossTerm`,
  `Papers.arxiv_1608_00208.abs_cutoffCrossTerm_le_sqrt`,
  `Papers.arxiv_1608_00208.abs_cutoffCrossTerm_le`,
  `Papers.arxiv_1608_00208.LJ_sub_norm_sq_eq_cutoff`,
  `Papers.arxiv_1608_00208.tendsto_LJ_atTop`,
  `Papers.arxiv_1608_00208.tendsto_frameEnergyVJ`
* `Papers.arxiv_1608_00208.tsum_tsum_waveletPsi_eq_norm_sq`,
  `Papers.arxiv_1608_00208.isParsevalFrame_waveletSystem_waveletPsi`,
  `Papers.arxiv_1608_00208.isParsevalFrameWavelet_waveletPsi`,
  `Papers.arxiv_1608_00208.hasSum_waveletSystem_waveletPsi`,
  `Papers.arxiv_1608_00208.hasSum_projF_waveletPsi`,
  `Papers.arxiv_1608_00208.tendsto_sum_Ico_projF`,
  `Papers.arxiv_1608_00208.tendsto_projI_neg_atTop`,
  `Papers.arxiv_1608_00208.tendsto_projI_atTop`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9, Theorem `\label{theom_frame}` and `\label{eq:psieq2}` (lines 1462–1504),
* Section 9, Proposition `\label{prop:isnorm}` (lines 1644–1650),
* Appendix proof of Proposition `\label{prop:isnorm}` (lines 2802–2910: `U_J`, `V_J`,
  `\label{eq:r}`, `\label{eq:s}`, `\label{eq:i}`, and `\label{eq:haha}`).

## Formalization notes

* Appendix line 2847 (`arXiv:1608.00208v1`) writes `\beta \equiv \|(A^\tau)^{-1}\|^{-1} > 1`,
  which fails in general in the Euclidean operator norm even for expansive integer matrices of
  determinant `2` (see `inv_transpose_opNorm_gt_one_example1MatA`). Using the spectral-radius
  contraction bound `\|(A^\tau)^{-J}\| \le C / \beta^J` with `\beta > 1`
  (`exists_β_gt_one_norm_inv_pow_le`) yields `2\rho < \|2\pi (A^\tau)^J \vec{\ell}\|` for all
  sufficiently large `J` and nonzero `\vec{\ell} \in \mathbb{Z}^d`, establishing the support
  disjointness for `V_J(f_\rho)`.
* Appendix lines 2886 (`\label{eq:haha}`) and 2902 (`arXiv:1608.00208v1`) repeat the exponent
  typo `(2B + 1)^2` from `\label{eq:x}` in place of `(2B + 1)^d`; `abs_cutoffCrossTerm_le` uses
  the exact `d`-dimensional Bessel factor `(2B + 1)^d`.
* Section 9 lines 1479, 1483, and 1488 (`arXiv:1608.00208v1`) index the finite telescoping sum
  from `j = -J + 1` to `J` (`\sum_{j=-J+1}^J F_j = I_J - I_{-J}`) after stating
  `I_j - I_{j-1} = F_{j-1}` (`I_{j+1} - I_j = F_j`); the exact telescoping index range is
  `j \in [-J, J - 1]` (`Finset.Ico (-J) J`), and line 1484 omits the subscript `A` on `D^{-J}`.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_1608_00208

/-! ### 1. Diagonal and Off-Diagonal Fourier Frame Energies (`U_J` and `V_J`) -/

section DecompositionUJVJ

variable {d : ℕ}

private lemma fw_norm_sq_eq_integral (g : L2Space d) :
    ‖g‖ ^ 2 = ∫ s : EuclideanSpace ℝ (Fin d), ‖g s‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (.of_forall fun s ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g s))

private lemma fw_quasiMeasurePreserving_transpose_zpow {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (J : ℤ) :
    QuasiMeasurePreserving
      (⇑(matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet) ^ J))
      volume volume := by
  let hAT := det_transpose_map_intCast_ne_zero hAdet
  let E_J := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) hAT ^ J
  refine ⟨E_J.continuous.measurable.aemeasurable, ?_⟩
  have hdet_E : LinearMap.det (E_J.toLinearEquiv.toLinearMap) =
      (Aᵀ.map (Int.castRingHom ℝ)).det ^ J := det_toLinearMap_matEquiv_zpow _ hAT J
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (show LinearMap.det (E_J.toLinearEquiv.toLinearMap) ≠ 0 by
      rw [hdet_E]; exact zpow_ne_zero J hAT)
  change Measure.map (⇑E_J.toLinearEquiv.toLinearMap) volume ≪ volume
  rw [hmap]
  exact Measure.smul_absolutelyContinuous

private lemma fw_aestronglyMeasurable_term {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hlaw : IsFiniteLawtonSolution A h) (J : ℤ)
    (f : L2Space d) (l : Fin d → ℤ) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    AEStronglyMeasurable (fun s : EuclideanSpace ℝ (Fin d) ↦
      (fourierL2 d f) s *
        starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
        scalingG A h ((E ^ (-J)) s - (2 * Real.pi) • intVec l) *
        starRingEnd ℂ (scalingG A h ((E ^ (-J)) s))) volume := by
  intro E
  have hm1 : StronglyMeasurable (⇑(fourierL2 d f) : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Lp.stronglyMeasurable _
  have hm2 : StronglyMeasurable
      (fun s ↦ starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l))))) :=
    Complex.continuous_conj.comp_stronglyMeasurable
      (hm1.comp_measurable (continuous_id.sub continuous_const).measurable)
  have hm3 : Continuous (fun s ↦ scalingG A h ((E ^ (-J)) s - (2 * Real.pi) • intVec l)) :=
    (continuous_scalingG hAexp hlaw).comp ((E ^ (-J)).continuous.sub continuous_const)
  have hm4 : Continuous (fun s ↦ starRingEnd ℂ (scalingG A h ((E ^ (-J)) s))) :=
    Complex.continuous_conj.comp ((continuous_scalingG hAexp hlaw).comp (E ^ (-J)).continuous)
  exact (((hm1.mul hm2).mul hm3.stronglyMeasurable).mul
    hm4.stronglyMeasurable).aestronglyMeasurable

/-- Diagonal scale-`J` Fourier frame energy
`(2π)^d ∫_{ℝ^d} ‖(𝓕 f)(s)‖² ‖(𝓕 φ)((Aᵀ)^{-J} s)‖² ds`. -/
def frameEnergyUJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) : ℝ :=
  let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
  (2 * Real.pi) ^ d * ∫ s : EuclideanSpace ℝ (Fin d),
    ‖(fourierL2 d f) s‖ ^ 2 *
      ‖(fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)‖ ^ 2

/-- Definitional equation for `frameEnergyUJ`. -/
theorem frameEnergyUJ_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    frameEnergyUJ hAexp hAdet hpart hlaw J f =
      let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
      (2 * Real.pi) ^ d * ∫ s : EuclideanSpace ℝ (Fin d),
        ‖(fourierL2 d f) s‖ ^ 2 *
          ‖(fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)‖ ^ 2 := by
  rw [frameEnergyUJ]

/-- Representation of `frameEnergyUJ` with the continuous Fourier scaling profile `scalingG`. -/
theorem frameEnergyUJ_eq_scalingG {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    frameEnergyUJ hAexp hAdet hpart hlaw J f =
      (2 * Real.pi) ^ d * ∫ s : EuclideanSpace ℝ (Fin d),
        ‖(fourierL2 d f) s‖ ^ 2 * ‖scalingG A h ((E ^ (-J)) s)‖ ^ 2 := by
  intro E
  rw [frameEnergyUJ_def]
  have hae0 :
      (fun s ↦ (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)) =ᵐ[volume]
      fun s ↦ scalingG A h ((E ^ (-J)) s) :=
    (fw_quasiMeasurePreserving_transpose_zpow hAdet (-J)).ae_eq_comp
      (coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw)
  refine congrArg ((2 * Real.pi) ^ d * ·) (integral_congr_ae ?_)
  filter_upwards [hae0] with s hs
  change ‖(fourierL2 d f) s‖ ^ 2 *
      ‖(fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)‖ ^ 2 = _
  rw [hs]

/-- Off-diagonal scale-`J` Fourier frame energy summing over nonzero lattice shifts
`ℓ ∈ ℤ^d \ {0}`. -/
def frameEnergyVJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) : ℂ :=
  let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
  ((2 * Real.pi) ^ d : ℂ) * ∫ s : EuclideanSpace ℝ (Fin d),
    ∑' l : {l : Fin d → ℤ // l ≠ 0},
      (fourierL2 d f) s *
        starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l.1)))) *
        (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))
          ((E ^ (-J)) s - (2 * Real.pi) • intVec l.1) *
        starRingEnd ℂ ((fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s))

/-- Definitional equation for `frameEnergyVJ`. -/
theorem frameEnergyVJ_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    frameEnergyVJ hAexp hAdet hpart hlaw J f =
      let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
      ((2 * Real.pi) ^ d : ℂ) * ∫ s : EuclideanSpace ℝ (Fin d),
        ∑' l : {l : Fin d → ℤ // l ≠ 0},
          (fourierL2 d f) s *
            starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l.1)))) *
            (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))
              ((E ^ (-J)) s - (2 * Real.pi) • intVec l.1) *
            starRingEnd ℂ ((fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)) := by
  rw [frameEnergyVJ]

/-- Representation of `frameEnergyVJ` with the continuous Fourier scaling profile `scalingG`. -/
theorem frameEnergyVJ_eq_scalingG {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    frameEnergyVJ hAexp hAdet hpart hlaw J f =
      ((2 * Real.pi) ^ d : ℂ) * ∫ s : EuclideanSpace ℝ (Fin d),
        ∑' l : {l : Fin d → ℤ // l ≠ 0},
          (fourierL2 d f) s *
            starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l.1)))) *
            scalingG A h ((E ^ (-J)) s - (2 * Real.pi) • intVec l.1) *
            starRingEnd ℂ (scalingG A h ((E ^ (-J)) s)) := by
  intro E
  rw [frameEnergyVJ_def]
  have hφ := coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw
  have hqmp := fw_quasiMeasurePreserving_transpose_zpow hAdet (-J)
  have hae0 :
      (fun s ↦ (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)) =ᵐ[volume]
      fun s ↦ scalingG A h ((E ^ (-J)) s) := hqmp.ae_eq_comp hφ
  have hae_l : ∀ l : {l : Fin d → ℤ // l ≠ 0},
      (fun s ↦ (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))
        ((E ^ (-J)) s - (2 * Real.pi) • intVec l.1)) =ᵐ[volume]
      fun s ↦ scalingG A h ((E ^ (-J)) s - (2 * Real.pi) • intVec l.1) := fun l ↦
    ((measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((2 * Real.pi) • intVec l.1)).quasiMeasurePreserving.comp hqmp).ae_eq_comp hφ
  refine congrArg (((2 * Real.pi) ^ d : ℂ) * ·) (integral_congr_ae ?_)
  filter_upwards [hae0, ae_all_iff.mpr hae_l] with s hs0 hsl
  refine tsum_congr fun l ↦ ?_
  change (fourierL2 d f) s *
      starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l.1)))) *
      (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))
        ((E ^ (-J)) s - (2 * Real.pi) • intVec l.1) *
      starRingEnd ℂ ((fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) s)) = _
  rw [hs0, hsl l]

/-- Decomposition of the scale-`J` scaling frame energy into its `ℓ = 0` diagonal part
`frameEnergyUJ` and nonzero-shift part `frameEnergyVJ`. -/
theorem LJ_eq_frameEnergyUJ_add_frameEnergyVJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    (LJ hAexp hAdet hpart hlaw J f : ℂ) =
      (frameEnergyUJ hAexp hAdet hpart hlaw J f : ℂ) +
        frameEnergyVJ hAexp hAdet hpart hlaw J f := by
  classical
  let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
  let T : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ := fun s l ↦
    (fourierL2 d f) s *
      starRingEnd ℂ ((fourierL2 d f) (s - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
      scalingG A h ((E ^ (-J)) s - (2 * Real.pi) • intVec l) *
      starRingEnd ℂ (scalingG A h ((E ^ (-J)) s))
  obtain ⟨hae_summ, hint_norm⟩ :=
    integrable_frameIdentity_norm_tsum hAexp hAdet hpart hlaw J f
  have hT0_eq : ∀ s, T s 0 =
      ((‖(fourierL2 d f) s‖ ^ 2 * ‖scalingG A h ((E ^ (-J)) s)‖ ^ 2 : ℝ) : ℂ) := fun s ↦ by
    dsimp only [T]
    rw [intVec_zero, map_zero, smul_zero, sub_zero, sub_zero, mul_assoc,
      Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.ofReal_mul]
  have hsplit_ae : (fun s ↦ ∑' l : Fin d → ℤ, T s l) =ᵐ[volume]
      fun s ↦ T s 0 + ∑' l : {l : Fin d → ℤ // l ≠ 0}, T s l.1 := by
    filter_upwards [hae_summ] with s hs
    have hsT : Summable (T s) := hs.of_norm
    rw [hsT.tsum_eq_add_tsum_ite 0]
    congr 1
    have hsub := tsum_subtype ({0}ᶜ : Set (Fin d → ℤ)) (T s)
    rw [show (∑' l : {l : Fin d → ℤ // l ≠ 0}, T s l.1) =
        ∑' l : ↑({0}ᶜ : Set (Fin d → ℤ)), T s l.1 from rfl, hsub]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : l = 0
    · subst hl
      simp
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hl h0).elim),
        Set.indicator_of_mem (by simp [hl])]
  have hint_0 : Integrable (fun s ↦ T s 0) volume := by
    refine hint_norm.mono' (fw_aestronglyMeasurable_term hAexp hAdet hlaw J f 0) ?_
    filter_upwards [hae_summ] with s hs
    exact hs.le_tsum 0 fun _ _ ↦ norm_nonneg _
  have hint_ne : Integrable (fun s ↦ ∑' l : {l : Fin d → ℤ // l ≠ 0}, T s l.1) volume := by
    have hsm : AEStronglyMeasurable (fun s ↦ ∑' l : {l : Fin d → ℤ // l ≠ 0}, T s l.1) volume :=
      AEStronglyMeasurable.tsum fun l ↦ fw_aestronglyMeasurable_term hAexp hAdet hlaw J f l.1
    refine hint_norm.mono' hsm ?_
    filter_upwards [hae_summ] with s hs
    have hs_sub : Summable (fun l : {l : Fin d → ℤ // l ≠ 0} ↦ ‖T s l.1‖) :=
      hs.comp_injective Subtype.val_injective
    calc ‖∑' l : {l : Fin d → ℤ // l ≠ 0}, T s l.1‖
        ≤ ∑' l : {l : Fin d → ℤ // l ≠ 0}, ‖T s l.1‖ := norm_tsum_le_tsum_norm hs_sub
      _ ≤ ∑' l : Fin d → ℤ, ‖T s l‖ :=
          hs_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
            (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hs
  rw [LJ_eq_integral_tsum_scalingG hAexp hAdet hpart hlaw J f,
    frameEnergyUJ_eq_scalingG hAexp hAdet hpart hlaw J f,
    frameEnergyVJ_eq_scalingG hAexp hAdet hpart hlaw J f]
  change ((2 * Real.pi) ^ d : ℂ) * ∫ s, ∑' l : Fin d → ℤ, T s l =
    ((((2 * Real.pi) ^ d * ∫ s,
        ‖(fourierL2 d f) s‖ ^ 2 * ‖scalingG A h ((E ^ (-J)) s)‖ ^ 2 : ℝ) : ℂ)) +
      ((2 * Real.pi) ^ d : ℂ) * ∫ s, ∑' l : {l : Fin d → ℤ // l ≠ 0}, T s l.1
  rw [integral_congr_ae hsplit_ae, integral_add hint_0 hint_ne, mul_add]
  congr 1
  simp_rw [hT0_eq]
  rw [integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Real-part decomposition `L_J(f) = U_J(f) + Re(V_J(f))`. -/
theorem LJ_eq_frameEnergyUJ_add_re_frameEnergyVJ {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw J f =
      frameEnergyUJ hAexp hAdet hpart hlaw J f +
        (frameEnergyVJ hAexp hAdet hpart hlaw J f).re := by
  have h := congrArg Complex.re (LJ_eq_frameEnergyUJ_add_frameEnergyVJ hAexp hAdet hpart hlaw J f)
  simpa only [Complex.add_re, Complex.ofReal_re] using h

end DecompositionUJVJ

/-! ### 2. Limit of `U_J(f)` and Vanishing of `V_J(f_ρ)` -/

section PositiveScaleCutoff

variable {d : ℕ}

private lemma fw_matEquiv_pow_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (J : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    (matEquiv M hM ^ J) s = matLin (M ^ J) s := by
  have heq : matEquiv M hM ^ J =
      matEquiv (M ^ J) (by rw [Matrix.det_pow]; exact pow_ne_zero J hM) := by
    induction J with
    | zero => simp [matEquiv_one]
    | succ n ih =>
      rw [pow_succ, ih, ← matEquiv_mul (M ^ n) M
        (by rw [Matrix.det_pow]; exact pow_ne_zero n hM) hM
        (by rw [Matrix.det_mul, Matrix.det_pow]; exact mul_ne_zero (pow_ne_zero n hM) hM)]
      congr 1
  rw [heq, matEquiv_apply]

private lemma fw_matEquiv_neg_nat_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (J : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    (matEquiv M hM ^ (-(J : ℤ))) s = matLin (M⁻¹ ^ J) s := by
  have hMinv : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  rw [zpow_neg, zpow_natCast, ← inv_pow, matEquiv_inv M hM hMinv]
  exact fw_matEquiv_pow_apply M⁻¹ hMinv J s

private lemma fw_tendsto_const_div_pow_zero {C β : ℝ} (hβ : 1 < β) :
    Tendsto (fun J : ℕ ↦ C / β ^ J) atTop (𝓝 0) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hinv0 : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ0.le
  have hinv1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hinv0 hinv1).const_mul C
  rw [mul_zero] at hlim
  refine hlim.congr fun J ↦ ?_
  rw [inv_pow, div_eq_mul_inv]

/-- Positive-scale convergence of the diagonal Fourier energy:
`lim_{J → +∞} U_J(f) = ‖f‖²` for every `f ∈ L²(ℝ^d)`. -/
theorem tendsto_frameEnergyUJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ frameEnergyUJ hAexp hAdet hpart hlaw (J : ℤ) f) atTop (𝓝 (‖f‖ ^ 2)) := by
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let hAT := det_transpose_map_intCast_ne_zero hAdet
  let E := matEquiv AT hAT
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (2 * Real.pi) ^ d * ‖scalingG A h ξ‖ ^ 2
  have hsqrt_sq : (Real.sqrt (2 * Real.pi) ^ d) ^ 2 = (2 * Real.pi) ^ d := by
    rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)]
  have hw_nonneg : ∀ ξ, 0 ≤ w ξ := fun ξ ↦ by positivity
  have hw_le_one : ∀ ξ, w ξ ≤ 1 := fun ξ ↦ by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_scalingG_le hAexp hpart hlaw ξ) 2
    rw [inv_pow, hsqrt_sq] at hle
    calc (2 * Real.pi) ^ d * ‖scalingG A h ξ‖ ^ 2
        ≤ (2 * Real.pi) ^ d * ((2 * Real.pi) ^ d)⁻¹ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hw_zero : w 0 = 1 := by
    dsimp only [w]
    rw [scalingG_zero hlaw, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), inv_pow, hsqrt_sq,
      mul_inv_cancel₀ (by positivity)]
  have hw_cont : Continuous w :=
    continuous_const.mul (((continuous_scalingG hAexp hlaw).norm).pow 2)
  obtain ⟨C, β, _, hβ, hbound⟩ := exists_β_gt_one_norm_inv_pow_le hAexp
  have hpt_zero : ∀ s : EuclideanSpace ℝ (Fin d),
      Tendsto (fun J : ℕ ↦ (E ^ (-(J : ℤ))) s) atTop (𝓝 0) := fun s ↦ by
    refine squeeze_zero_norm (a := fun J : ℕ ↦ (C / β ^ J) * ‖s‖) (fun J ↦ ?_) ?_
    · rw [fw_matEquiv_neg_nat_apply AT hAT J s]
      exact ((matLin (AT⁻¹ ^ J)).le_opNorm s).trans
        (mul_le_mul_of_nonneg_right (hbound J) (norm_nonneg s))
    · simpa only [zero_mul] using (fw_tendsto_const_div_pow_zero hβ).mul_const ‖s‖
  have heq : ∀ J : ℕ, frameEnergyUJ hAexp hAdet hpart hlaw (J : ℤ) f =
      ∫ s : EuclideanSpace ℝ (Fin d), ‖(fourierL2 d f) s‖ ^ 2 * w ((E ^ (-(J : ℤ))) s) :=
    fun J ↦ by
      rw [frameEnergyUJ_eq_scalingG hAexp hAdet hpart hlaw (J : ℤ) f, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun s ↦ by dsimp only [w, E, AT, hAT]; ring)
  simp_rw [heq]
  have hf_int : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖(fourierL2 d f) s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (fourierL2 d f))).mp
      (Lp.memLp (fourierL2 d f))
  have hmeas : ∀ J : ℕ, AEStronglyMeasurable
      (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖(fourierL2 d f) s‖ ^ 2 * w ((E ^ (-(J : ℤ))) s))
      volume := fun J ↦
    ((Lp.aestronglyMeasurable (fourierL2 d f)).norm.pow 2).mul
      (hw_cont.comp (E ^ (-(J : ℤ))).continuous).aestronglyMeasurable
  have hdom : ∀ J : ℕ, ∀ᵐ s ∂volume,
      ‖‖(fourierL2 d f) s‖ ^ 2 * w ((E ^ (-(J : ℤ))) s)‖ ≤ ‖(fourierL2 d f) s‖ ^ 2 :=
    fun J ↦ .of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nonneg _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (hw_le_one _)
  have hpt : ∀ᵐ s ∂volume, Tendsto
      (fun J : ℕ ↦ ‖(fourierL2 d f) s‖ ^ 2 * w ((E ^ (-(J : ℤ))) s))
      atTop (𝓝 (‖(fourierL2 d f) s‖ ^ 2)) := .of_forall fun s ↦ by
    have hw_lim : Tendsto (fun J : ℕ ↦ w ((E ^ (-(J : ℤ))) s)) atTop (𝓝 1) := by
      rw [← hw_zero]
      exact (hw_cont.tendsto 0).comp (hpt_zero s)
    simpa only [mul_one] using hw_lim.const_mul (‖(fourierL2 d f) s‖ ^ 2)
  have hlim := tendsto_integral_of_dominated_convergence _ hmeas hf_int hdom hpt
  rwa [← fw_norm_sq_eq_integral (fourierL2 d f), (fourierL2 d).norm_map f] at hlim

/-- Eventual vanishing of the off-diagonal Fourier energy `V_J(f_ρ)` for any low-frequency cutoff
radius `ρ > 0`. -/
theorem eventually_frameEnergyVJ_cutoffLow_eq_zero {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ J : ℕ in atTop, frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) = 0 := by
  let AT := Aᵀ.map (Int.castRingHom ℝ)
  let hAT := det_transpose_map_intCast_ne_zero hAdet
  let E := matEquiv AT hAT
  obtain ⟨C, β, hC, hβ, hbound⟩ := exists_β_gt_one_norm_inv_pow_le hAexp
  have h2ρ_pos : 0 < 2 * ρ := by positivity
  filter_upwards [(fw_tendsto_const_div_pow_zero (C := C) hβ).eventually
    (gt_mem_nhds (inv_pos.mpr h2ρ_pos))] with J hJ
  have hsep : ∀ l : {l : Fin d → ℤ // l ≠ 0},
      2 * ρ < ‖(2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1))‖ := fun ⟨l, hl⟩ ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
    have hli : (1 : ℝ) ≤ ‖intVec l i‖ := by
      rw [intVec_apply, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hi
    have hnorm_l : (1 : ℝ) ≤ ‖intVec l‖ := hli.trans (PiLp.norm_apply_le (intVec l) i)
    have hinv_cancel : (E ^ (-(J : ℤ))) ((E ^ (J : ℤ)) (intVec l)) = intVec l := by
      change ((E ^ (-(J : ℤ))) * (E ^ (J : ℤ))) (intVec l) = intVec l
      rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
    have hle_op : (1 : ℝ) ≤ (C / β ^ J) * ‖(E ^ (J : ℤ)) (intVec l)‖ := by
      calc (1 : ℝ)
          ≤ ‖intVec l‖ := hnorm_l
        _ = ‖matLin (AT⁻¹ ^ J) ((E ^ (J : ℤ)) (intVec l))‖ := by
            rw [← fw_matEquiv_neg_nat_apply AT hAT J, hinv_cancel]
        _ ≤ ‖matLin (AT⁻¹ ^ J)‖ * ‖(E ^ (J : ℤ)) (intVec l)‖ :=
            (matLin (AT⁻¹ ^ J)).le_opNorm _
        _ ≤ (C / β ^ J) * ‖(E ^ (J : ℤ)) (intVec l)‖ :=
            mul_le_mul_of_nonneg_right (hbound J) (norm_nonneg _)
    have hE_pos : 0 < ‖(E ^ (J : ℤ)) (intVec l)‖ := by
      by_contra hnot
      have h0 : ‖(E ^ (J : ℤ)) (intVec l)‖ = 0 :=
        le_antisymm (not_lt.mp hnot) (norm_nonneg _)
      rw [h0, mul_zero] at hle_op
      linarith
    have hlt_inv : (1 : ℝ) < (2 * ρ)⁻¹ * ‖(E ^ (J : ℤ)) (intVec l)‖ :=
      hle_op.trans_lt (mul_lt_mul_of_pos_right hJ hE_pos)
    have hlt_E : 2 * ρ < ‖(E ^ (J : ℤ)) (intVec l)‖ := by
      have hm := mul_lt_mul_of_pos_left hlt_inv h2ρ_pos
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ h2ρ_pos.ne', one_mul] at hm
    have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc 2 * ρ
        < 1 * ‖(E ^ (J : ℤ)) (intVec l)‖ := by rwa [one_mul]
      _ ≤ (2 * Real.pi) * ‖(E ^ (J : ℤ)) (intVec l)‖ :=
          mul_le_mul_of_nonneg_right h2pi_ge (norm_nonneg _)
      _ = ‖(2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [frameEnergyVJ_eq_scalingG hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ)]
  let Bρ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ
  have hae1 := fourierL2_cutoffLow f ρ
  have hae2 : ∀ l : {l : Fin d → ℤ // l ≠ 0},
      (fun s ↦ (fourierL2 d (cutoffLow f ρ)) (s - (2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1))))
        =ᵐ[volume]
      fun s ↦ Bρ.indicator (⇑(fourierL2 d f))
        (s - (2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1))) := fun l ↦
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1)))).quasiMeasurePreserving.ae_eq_comp hae1
  have hae_zero : (fun s : EuclideanSpace ℝ (Fin d) ↦ ∑' l : {l : Fin d → ℤ // l ≠ 0},
      (fourierL2 d (cutoffLow f ρ)) s *
        starRingEnd ℂ ((fourierL2 d (cutoffLow f ρ))
          (s - (2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1)))) *
        scalingG A h ((E ^ (-(J : ℤ))) s - (2 * Real.pi) • intVec l.1) *
        starRingEnd ℂ (scalingG A h ((E ^ (-(J : ℤ))) s))) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hae1, ae_all_iff.mpr hae2] with s hs1 hs2
    have hterm : ∀ l : {l : Fin d → ℤ // l ≠ 0},
        (fourierL2 d (cutoffLow f ρ)) s *
          starRingEnd ℂ ((fourierL2 d (cutoffLow f ρ))
            (s - (2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1)))) *
          scalingG A h ((E ^ (-(J : ℤ))) s - (2 * Real.pi) • intVec l.1) *
          starRingEnd ℂ (scalingG A h ((E ^ (-(J : ℤ))) s)) = 0 := fun l ↦ by
      rw [hs1, hs2 l]
      by_cases hsB : s ∈ Bρ
      · have hs_norm : ‖s‖ ≤ ρ := mem_closedBall_zero_iff.mp hsB
        have hnotB : s - (2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1)) ∉ Bρ := by
          rw [mem_closedBall_zero_iff, not_le, norm_sub_rev]
          linarith [hsep l,
            norm_sub_norm_le ((2 * Real.pi) • ((E ^ (J : ℤ)) (intVec l.1))) s]
        rw [Set.indicator_of_notMem hnotB, map_zero, mul_zero, zero_mul, zero_mul]
      · rw [Set.indicator_of_notMem hsB, zero_mul, zero_mul, zero_mul]
    simp only [hterm, tsum_zero]
  change ((2 * Real.pi) ^ d : ℂ) * ∫ s, _ = 0
  rw [integral_congr_ae hae_zero, integral_zero, mul_zero]

/-- Off-diagonal Fourier energy limit `lim_{J → +∞} V_J(f_ρ) = 0` for any `ρ > 0`. -/
theorem tendsto_frameEnergyVJ_cutoffLow {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun J : ℕ ↦ frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ))
      atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <|
    (eventually_frameEnergyVJ_cutoffLow_eq_zero hAexp hAdet hpart hlaw f hρ).mono fun _ hJ ↦
      hJ.symm

/-- Low-frequency frame energy convergence `lim_{J → +∞} L_J(f_ρ) = ‖f_ρ‖²` for every `ρ > 0`. -/
theorem tendsto_LJ_cutoffLow {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun J : ℕ ↦ LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ))
      atTop (𝓝 (‖cutoffLow f ρ‖ ^ 2)) := by
  have heq : (fun J : ℕ ↦ LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ)) =
      fun J : ℕ ↦ frameEnergyUJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) +
        (frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ)).re :=
    funext fun J ↦
      LJ_eq_frameEnergyUJ_add_re_frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ)
  rw [heq]
  have hre : Tendsto
      (fun J : ℕ ↦ (frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ)).re)
      atTop (𝓝 0) := by
    have hcomp := (Complex.continuous_re.tendsto 0).comp
      (tendsto_frameEnergyVJ_cutoffLow hAexp hAdet hpart hlaw f hρ)
    rw [Complex.zero_re] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  simpa only [add_zero] using
    (tendsto_frameEnergyUJ hAexp hAdet hpart hlaw (cutoffLow f ρ)).add hre

end PositiveScaleCutoff

/-! ### 3. Cross-Term Estimate and Full `L²` Limit `L_J(f) → ‖f‖²` -/

section PositiveScaleLimit

variable {d : ℕ}

/-- Cross-term series `D_ρ` coupling the low-frequency and high-frequency parts of `f` at scale
`J`. -/
def cutoffCrossTerm {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) (ρ : ℝ) : ℝ :=
  ∑' l : Fin d → ℤ, RCLike.re (
    ⟪cutoffLow f ρ,
      (dilateIntL2 A ^ J) (translateL2 (intVec l)
        (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ *
      starRingEnd ℂ ⟪cutoffHigh f ρ,
        (dilateIntL2 A ^ J) (translateL2 (intVec l)
          (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ +
    ⟪cutoffHigh f ρ,
      (dilateIntL2 A ^ J) (translateL2 (intVec l)
        (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ *
      starRingEnd ℂ ⟪cutoffLow f ρ,
        (dilateIntL2 A ^ J) (translateL2 (intVec l)
          (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ)

/-- Definitional equation for `cutoffCrossTerm`. -/
theorem cutoffCrossTerm_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) (ρ : ℝ) :
    cutoffCrossTerm hAexp hAdet hpart hlaw J f ρ =
      ∑' l : Fin d → ℤ, RCLike.re (
        ⟪cutoffLow f ρ,
          (dilateIntL2 A ^ J) (translateL2 (intVec l)
            (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ *
          starRingEnd ℂ ⟪cutoffHigh f ρ,
            (dilateIntL2 A ^ J) (translateL2 (intVec l)
              (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ +
        ⟪cutoffHigh f ρ,
          (dilateIntL2 A ^ J) (translateL2 (intVec l)
            (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ *
          starRingEnd ℂ ⟪cutoffLow f ρ,
            (dilateIntL2 A ^ J) (translateL2 (intVec l)
              (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ) := by
  rw [cutoffCrossTerm]

private lemma fw_cutoffCrossTerm_eq_two_re_inner {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) (ρ : ℝ) :
    let hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J
    cutoffCrossTerm hAexp hAdet hpart hlaw J f ρ =
      2 * RCLike.re ⟪hb.analysisCLM (cutoffLow f ρ), hb.analysisCLM (cutoffHigh f ρ)⟫_ℂ := by
  intro hb
  let u := hb.analysisCLM (cutoffLow f ρ)
  let v := hb.analysisCLM (cutoffHigh f ρ)
  have hsum_uv : Summable (fun l : Fin d → ℤ ↦ ⟪(u : (Fin d → ℤ) → ℂ) l, v l⟫_ℂ) :=
    lp.summable_inner u v
  have hsum_vu : Summable (fun l : Fin d → ℤ ↦ ⟪(v : (Fin d → ℤ) → ℂ) l, u l⟫_ℂ) :=
    lp.summable_inner v u
  have hterm : ∀ l : Fin d → ℤ,
      RCLike.re (
        ⟪cutoffLow f ρ,
          (dilateIntL2 A ^ J) (translateL2 (intVec l)
            (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ *
          starRingEnd ℂ ⟪cutoffHigh f ρ,
            (dilateIntL2 A ^ J) (translateL2 (intVec l)
              (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ +
        ⟪cutoffHigh f ρ,
          (dilateIntL2 A ^ J) (translateL2 (intVec l)
            (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ *
          starRingEnd ℂ ⟪cutoffLow f ρ,
            (dilateIntL2 A ^ J) (translateL2 (intVec l)
              (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ) =
      Complex.reCLM (⟪(u : (Fin d → ℤ) → ℂ) l, v l⟫_ℂ + ⟪(v : (Fin d → ℤ) → ℂ) l, u l⟫_ℂ) := by
    intro l
    have hu : (u : (Fin d → ℤ) → ℂ) l =
        ⟪(dilateIntL2 A ^ J) (translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)),
          cutoffLow f ρ⟫_ℂ := hb.analysisCLM_apply (cutoffLow f ρ) l
    have hv : (v : (Fin d → ℤ) → ℂ) l =
        ⟪(dilateIntL2 A ^ J) (translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)),
          cutoffHigh f ρ⟫_ℂ := hb.analysisCLM_apply (cutoffHigh f ρ) l
    rw [RCLike.re_to_complex, Complex.reCLM_apply]
    congr 1
    rw [RCLike.inner_apply, RCLike.inner_apply, hu, hv,
      ← inner_conj_symm (cutoffLow f ρ), ← inner_conj_symm (cutoffHigh f ρ),
      starRingEnd_self_apply, starRingEnd_self_apply]
    ring
  rw [cutoffCrossTerm_def, tsum_congr hterm, ← Complex.reCLM.map_tsum (hsum_uv.add hsum_vu),
    hsum_uv.tsum_add hsum_vu, ← lp.inner_eq_tsum u v, ← lp.inner_eq_tsum v u,
    Complex.reCLM_apply, RCLike.re_to_complex, ← inner_conj_symm u v, Complex.add_re,
    Complex.conj_re]
  ring

private lemma fw_norm_analysisCLM_eq_sqrt_LJ {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (g : L2Space d) :
    ‖(besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J).analysisCLM g‖ =
      Real.sqrt (LJ hAexp hAdet hpart hlaw J g) := by
  let hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J
  have hsq : ‖hb.analysisCLM g‖ ^ 2 = LJ hAexp hAdet hpart hlaw J g := by
    rw [hb.norm_analysisCLM_apply_sq, LJ_def]
    exact tsum_congr fun l ↦ congrArg (· ^ 2) (norm_inner_symm _ _)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz bound `|D_ρ| ≤ 2 √(L_J(f_ρ)) √(L_J(f_{\overline{ρ}}))` on the cutoff cross
term. -/
theorem abs_cutoffCrossTerm_le_sqrt {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) (ρ : ℝ) :
    |cutoffCrossTerm hAexp hAdet hpart hlaw J f ρ| ≤
      2 * Real.sqrt (LJ hAexp hAdet hpart hlaw J (cutoffLow f ρ)) *
        Real.sqrt (LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ)) := by
  let hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J
  rw [fw_cutoffCrossTerm_eq_two_re_inner hAexp hAdet hpart hlaw J f ρ, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  have hre : |RCLike.re ⟪hb.analysisCLM (cutoffLow f ρ), hb.analysisCLM (cutoffHigh f ρ)⟫_ℂ| ≤
      ‖hb.analysisCLM (cutoffLow f ρ)‖ * ‖hb.analysisCLM (cutoffHigh f ρ)‖ :=
    (RCLike.re_to_complex ▸ Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [← fw_norm_analysisCLM_eq_sqrt_LJ hAexp hAdet hpart hlaw J (cutoffLow f ρ),
    ← fw_norm_analysisCLM_eq_sqrt_LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ)]
  exact mul_le_mul_of_nonneg_left hre (by norm_num)

/-- Scale-uniform Bessel bound on the cutoff cross term:
`|D_ρ| ≤ 2 (2 B_φ + 1)^d ‖φ‖² ‖f_ρ‖ ‖f_{\overline{ρ}}‖`. -/
theorem abs_cutoffCrossTerm_le {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) (ρ : ℝ) :
    |cutoffCrossTerm hAexp hAdet hpart hlaw J f ρ| ≤
      2 * (((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
        ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2) *
        ‖cutoffLow f ρ‖ * ‖cutoffHigh f ρ‖ := by
  let C_φ : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  have hC_nn : 0 ≤ C_φ := by positivity
  have hsqrt_le : ∀ g : L2Space d,
      Real.sqrt (LJ hAexp hAdet hpart hlaw J g) ≤ Real.sqrt C_φ * ‖g‖ := fun g ↦ by
    calc Real.sqrt (LJ hAexp hAdet hpart hlaw J g)
        ≤ Real.sqrt (C_φ * ‖g‖ ^ 2) := Real.sqrt_le_sqrt (LJ_le hAexp hAdet hpart hlaw J g)
      _ = Real.sqrt C_φ * ‖g‖ := by
          rw [Real.sqrt_mul hC_nn, Real.sqrt_sq (norm_nonneg g)]
  calc |cutoffCrossTerm hAexp hAdet hpart hlaw J f ρ|
      ≤ 2 * Real.sqrt (LJ hAexp hAdet hpart hlaw J (cutoffLow f ρ)) *
          Real.sqrt (LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ)) :=
        abs_cutoffCrossTerm_le_sqrt hAexp hAdet hpart hlaw J f ρ
    _ ≤ 2 * (Real.sqrt C_φ * ‖cutoffLow f ρ‖) * (Real.sqrt C_φ * ‖cutoffHigh f ρ‖) := by
        gcongr
        · exact hsqrt_le (cutoffLow f ρ)
        · exact hsqrt_le (cutoffHigh f ρ)
    _ = 2 * (Real.sqrt C_φ * Real.sqrt C_φ) * ‖cutoffLow f ρ‖ * ‖cutoffHigh f ρ‖ := by ring
    _ = 2 * C_φ * ‖cutoffLow f ρ‖ * ‖cutoffHigh f ρ‖ := by rw [Real.mul_self_sqrt hC_nn]

/-- Exact cutoff decomposition of the frame-energy discrepancy `L_J(f) - ‖f‖²`. -/
theorem LJ_sub_norm_sq_eq_cutoff {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) (ρ : ℝ) :
    LJ hAexp hAdet hpart hlaw J f - ‖f‖ ^ 2 =
      (LJ hAexp hAdet hpart hlaw J (cutoffLow f ρ) - ‖cutoffLow f ρ‖ ^ 2) -
        ‖cutoffHigh f ρ‖ ^ 2 + LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ) +
        cutoffCrossTerm hAexp hAdet hpart hlaw J f ρ := by
  let hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J
  have hLJ : ∀ g : L2Space d, LJ hAexp hAdet hpart hlaw J g = ‖hb.analysisCLM g‖ ^ 2 := fun g ↦ by
    rw [hb.norm_analysisCLM_apply_sq, LJ_def]
    exact tsum_congr fun l ↦ congrArg (· ^ 2) (norm_inner_symm _ _)
  have hf_add : hb.analysisCLM f =
      hb.analysisCLM (cutoffLow f ρ) + hb.analysisCLM (cutoffHigh f ρ) := by
    rw [← map_add, cutoffLow_add_cutoffHigh]
  have hexp := norm_add_sq (𝕜 := ℂ)
    (hb.analysisCLM (cutoffLow f ρ)) (hb.analysisCLM (cutoffHigh f ρ))
  rw [← hf_add] at hexp
  rw [hLJ f, hLJ (cutoffLow f ρ), hLJ (cutoffHigh f ρ),
    fw_cutoffCrossTerm_eq_two_re_inner hAexp hAdet hpart hlaw J f ρ,
    (norm_sq_eq_cutoffLow_add_cutoffHigh f ρ).2]
  linarith

/-- Positive-scale frame energy limit:
`lim_{J → +∞} L_J(f) = ‖f‖²` for every `f ∈ L²(ℝ^d)`. -/
theorem tendsto_LJ_atTop {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ LJ hAexp hAdet hpart hlaw (J : ℤ) f) atTop (𝓝 (‖f‖ ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_φ : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  have hC_nn : 0 ≤ C_φ := by positivity
  let R : ℝ → ℝ := fun ρ ↦
    (1 + C_φ) * ‖cutoffHigh f ρ‖ ^ 2 + (2 * C_φ * ‖f‖) * ‖cutoffHigh f ρ‖
  have hnorm_high : Tendsto (fun ρ : ℝ ↦ ‖cutoffHigh f ρ‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp (tendsto_norm_cutoffHigh_sq f)
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun ρ ↦ Real.sqrt_sq (norm_nonneg _)
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ (1 + C_φ) * ‖cutoffHigh f ρ‖ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_norm_cutoffHigh_sq f).const_mul (1 + C_φ)
    have h2 : Tendsto (fun ρ : ℝ ↦ (2 * C_φ * ‖f‖) * ‖cutoffHigh f ρ‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hnorm_high.const_mul (2 * C_φ * ‖f‖)
    simpa only [R, add_zero] using h1.add h2
  obtain ⟨ρ, hρ_pos, hR_lt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hR_lim.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hlow_norm_le : ‖cutoffLow f ρ‖ ≤ ‖f‖ := by
    have hsq_le : ‖cutoffLow f ρ‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      linarith [(norm_sq_eq_cutoffLow_add_cutoffHigh f ρ).2, sq_nonneg ‖cutoffHigh f ρ‖]
    nlinarith [norm_nonneg (cutoffLow f ρ), norm_nonneg f]
  have hlow_lim := Metric.tendsto_atTop.mp
    (tendsto_LJ_cutoffLow hAexp hAdet hpart hlaw f hρ_pos) (ε / 2) (half_pos hε)
  obtain ⟨J₀, hJ₀⟩ := hlow_lim
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  rw [Real.dist_eq, LJ_sub_norm_sq_eq_cutoff hAexp hAdet hpart hlaw (J : ℤ) f ρ]
  have hlow_err : |LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) - ‖cutoffLow f ρ‖ ^ 2| <
      ε / 2 := by simpa only [Real.dist_eq] using hJ₀ J hJ
  have hLJ_high_nn : 0 ≤ LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffHigh f ρ) := by
    rw [LJ_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hLJ_high_le : LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffHigh f ρ) ≤
      C_φ * ‖cutoffHigh f ρ‖ ^ 2 :=
    LJ_cutoffHigh_le hAexp hAdet hpart hlaw f ρ (J : ℤ)
  have hcross_le : |cutoffCrossTerm hAexp hAdet hpart hlaw (J : ℤ) f ρ| ≤
      (2 * C_φ * ‖f‖) * ‖cutoffHigh f ρ‖ := by
    calc |cutoffCrossTerm hAexp hAdet hpart hlaw (J : ℤ) f ρ|
        ≤ 2 * C_φ * ‖cutoffLow f ρ‖ * ‖cutoffHigh f ρ‖ :=
          abs_cutoffCrossTerm_le hAexp hAdet hpart hlaw (J : ℤ) f ρ
      _ ≤ (2 * C_φ * ‖f‖) * ‖cutoffHigh f ρ‖ := by gcongr
  have hlow_le := le_abs_self (LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) -
    ‖cutoffLow f ρ‖ ^ 2)
  have hlow_neg := neg_abs_le (LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) -
    ‖cutoffLow f ρ‖ ^ 2)
  have htri : |(LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) - ‖cutoffLow f ρ‖ ^ 2) -
        ‖cutoffHigh f ρ‖ ^ 2 + LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffHigh f ρ) +
        cutoffCrossTerm hAexp hAdet hpart hlaw (J : ℤ) f ρ| ≤
      |LJ hAexp hAdet hpart hlaw (J : ℤ) (cutoffLow f ρ) - ‖cutoffLow f ρ‖ ^ 2| + R ρ := by
    rw [abs_le]
    dsimp only [R]
    constructor <;>
      linarith [abs_le.mp hcross_le, sq_nonneg ‖cutoffHigh f ρ‖,
        mul_nonneg hC_nn (sq_nonneg ‖cutoffHigh f ρ‖),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC_nn)
          (mul_nonneg (norm_nonneg f) (norm_nonneg (cutoffHigh f ρ))),
        hLJ_high_nn, hLJ_high_le, hlow_le, hlow_neg]
  linarith

/-- Positive-scale decay of the off-diagonal Fourier energy:
`lim_{J → +∞} V_J(f) = 0` for every `f ∈ L²(ℝ^d)`. -/
theorem tendsto_frameEnergyVJ {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) f) atTop (𝓝 0) := by
  have heq : (fun J : ℕ ↦ frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) f) =
      fun J : ℕ ↦ (LJ hAexp hAdet hpart hlaw (J : ℤ) f : ℂ) -
        (frameEnergyUJ hAexp hAdet hpart hlaw (J : ℤ) f : ℂ) := funext fun J ↦
    eq_sub_of_add_eq'
      (LJ_eq_frameEnergyUJ_add_frameEnergyVJ hAexp hAdet hpart hlaw (J : ℤ) f).symm
  rw [heq]
  have h1 : Tendsto (fun J : ℕ ↦ (LJ hAexp hAdet hpart hlaw (J : ℤ) f : ℂ))
      atTop (𝓝 ((‖f‖ ^ 2 : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto (‖f‖ ^ 2)).comp
      (tendsto_LJ_atTop hAexp hAdet hpart hlaw f)).congr fun _ ↦ rfl
  have h2 : Tendsto (fun J : ℕ ↦ (frameEnergyUJ hAexp hAdet hpart hlaw (J : ℤ) f : ℂ))
      atTop (𝓝 ((‖f‖ ^ 2 : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto (‖f‖ ^ 2)).comp
      (tendsto_frameEnergyUJ hAexp hAdet hpart hlaw f)).congr fun _ ↦ rfl
  simpa only [sub_self] using h1.sub h2

end PositiveScaleLimit

/-! ### 4. Parseval Frame Wavelet Theorem and Reconstruction Series -/

section ParsevalFrameWaveletTheorem

variable {d : ℕ}

private lemma fw_tendsto_Ico_neg_nat :
    Tendsto (fun J : ℕ ↦ Finset.Ico (-(J : ℤ)) J) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro S
  let J₀ : ℕ := S.sup (fun j : ℤ ↦ j.natAbs) + 1
  refine eventually_atTop.mpr ⟨J₀, fun J hJ j hj ↦ ?_⟩
  have hle : j.natAbs ≤ S.sup (fun k : ℤ ↦ k.natAbs) := Finset.le_sup hj
  simp only [Finset.mem_Ico]
  omega

/-- Iterated wavelet energy Parseval identity:
`∑' j : ℤ, ∑' ℓ : ℤ^d, ‖⟪f, D_A^j T_ℓ ψ⟫_ℂ‖² = ‖f‖²` for every `f ∈ L²(ℝ^d)`. -/
theorem tsum_tsum_waveletPsi_eq_norm_sq {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    Summable (fun j : ℤ ↦ ∑' l : Fin d → ℤ,
      ‖⟪f, (dilateIntL2 A ^ j) (translateL2 (intVec l)
        (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2) ∧
      (∑' j : ℤ, ∑' l : Fin d → ℤ,
        ‖⟪f, (dilateIntL2 A ^ j) (translateL2 (intVec l)
          (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2 := by
  let ψ := waveletPsi hAexp hAdet hpart hlaw
  let a : ℤ → ℝ := fun j ↦ ∑' l : Fin d → ℤ,
    ‖⟪f, (dilateIntL2 A ^ j) (translateL2 (intVec l) ψ)⟫_ℂ‖ ^ 2
  have ha_nn : 0 ≤ a := fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  let C_φ : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  have ha_summ : Summable a := by
    refine summable_of_sum_le (c := C_φ * ‖f‖ ^ 2) ha_nn fun S ↦ ?_
    let J : ℕ := S.sup (fun j : ℤ ↦ j.natAbs) + 1
    have hsub : S ⊆ Finset.Ico (-(J : ℤ)) J := fun j hj ↦ by
      have hle : j.natAbs ≤ S.sup (fun k : ℤ ↦ k.natAbs) := Finset.le_sup hj
      simp only [Finset.mem_Ico]
      omega
    have hLJ_neg_nn : 0 ≤ LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f := by
      rw [LJ_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _
    calc ∑ j ∈ S, a j
        ≤ ∑ j ∈ Finset.Ico (-(J : ℤ)) J, a j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ha_nn j
      _ = LJ hAexp hAdet hpart hlaw (J : ℤ) f - LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f :=
          sum_Ico_neg_nat_tsum_waveletPsi_eq_LJ_sub hAexp hAdet hpart hlaw J f
      _ ≤ LJ hAexp hAdet hpart hlaw (J : ℤ) f := by linarith
      _ ≤ C_φ * ‖f‖ ^ 2 := LJ_le hAexp hAdet hpart hlaw (J : ℤ) f
  have hlim1 : Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.Ico (-(J : ℤ)) J, a j) atTop (𝓝 (∑' j, a j)) :=
    ha_summ.hasSum.comp fw_tendsto_Ico_neg_nat
  have hlim2 : Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.Ico (-(J : ℤ)) J, a j) atTop (𝓝 (‖f‖ ^ 2)) := by
    have heq : (fun J : ℕ ↦ ∑ j ∈ Finset.Ico (-(J : ℤ)) J, a j) =
        fun J : ℕ ↦ LJ hAexp hAdet hpart hlaw (J : ℤ) f -
          LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f := funext fun J ↦
      sum_Ico_neg_nat_tsum_waveletPsi_eq_LJ_sub hAexp hAdet hpart hlaw J f
    rw [heq]
    simpa only [sub_zero] using
      (tendsto_LJ_atTop hAexp hAdet hpart hlaw f).sub
        (tendsto_LJ_neg_atTop hAexp hAdet hpart hlaw f)
  exact ⟨ha_summ, tendsto_nhds_unique hlim1 hlim2⟩

/-- The affine wavelet system `{D_A^n T_ℓ ψ : (n, ℓ) ∈ ℤ × ℤ^d}` generated by `waveletPsi` is a
Parseval frame for `L²(ℝ^d)`. -/
theorem isParsevalFrame_waveletSystem_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    IsParsevalFrame ℂ (waveletSystem A (waveletPsi hAexp hAdet hpart hlaw)) := by
  let ψ := waveletPsi hAexp hAdet hpart hlaw
  rw [isParsevalFrame_iff_tsum_norm_inner_sq]
  intro f
  obtain ⟨hsumm_j, htsum_j⟩ := tsum_tsum_waveletPsi_eq_norm_sq hAexp hAdet hpart hlaw f
  have hsumm_l : ∀ j : ℤ,
      Summable (fun l : Fin d → ℤ ↦ ‖⟪f, waveletSystem A ψ (j, l)⟫_ℂ‖ ^ 2) := fun j ↦ by
    have hb := (besselFamily_dilate_translate_waveletPsi hAexp hAdet hpart hlaw j).summable f
    refine hb.congr fun l ↦ ?_
    rw [waveletSystem_apply, norm_inner_symm]
  have hsumm_prod : Summable (fun p : ℤ × (Fin d → ℤ) ↦ ‖⟪f, waveletSystem A ψ p⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hsumm_l, hsumm_j⟩
  refine ⟨hsumm_prod, ?_⟩
  rw [hsumm_prod.tsum_prod' hsumm_l]
  exact htsum_j

/-- `waveletPsi` is a Parseval frame wavelet associated with `A` in `L²(ℝ^d)`. -/
theorem isParsevalFrameWavelet_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    IsParsevalFrameWavelet A (waveletPsi hAexp hAdet hpart hlaw) :=
  ⟨hAexp, hAdet, isParsevalFrame_waveletSystem_waveletPsi hAexp hAdet hpart hlaw⟩

/-- Unconditional `L²(ℝ^d)`-norm wavelet reconstruction series
`f = ∑' (n, ℓ), ⟪D_A^n T_ℓ ψ, f⟫_ℂ • D_A^n T_ℓ ψ`. -/
theorem hasSum_waveletSystem_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    HasSum (fun p : ℤ × (Fin d → ℤ) ↦
      ⟪waveletSystem A (waveletPsi hAexp hAdet hpart hlaw) p, f⟫_ℂ •
        waveletSystem A (waveletPsi hAexp hAdet hpart hlaw) p) f :=
  ((isParsevalFrameWavelet_iff_hasSum A _).mp
    (isParsevalFrameWavelet_waveletPsi hAexp hAdet hpart hlaw)).2.2 f

/-- Scale-wise `L²(ℝ^d)`-norm reconstruction series `f = ∑' n : ℤ, F_n(f)`. -/
theorem hasSum_projF_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    HasSum (fun n : ℤ ↦ projF hAexp hAdet hpart hlaw n f) f :=
  (hasSum_waveletSystem_waveletPsi hAexp hAdet hpart hlaw f).prod_fiberwise fun n ↦
    hasSum_projF hAexp hAdet hpart hlaw n f

/-- Symmetric finite-scale `L²(ℝ^d)`-norm convergence
`lim_{J → +∞} ∑_{j = -J}^{J - 1} F_j(f) = f`. -/
theorem tendsto_sum_Ico_projF {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.Ico (-(J : ℤ)) J, projF hAexp hAdet hpart hlaw j f)
      atTop (𝓝 f) :=
  (hasSum_projF_waveletPsi hAexp hAdet hpart hlaw f).comp fw_tendsto_Ico_neg_nat

/-- Negative-scale `L²(ℝ^d)`-norm decay `lim_{J → +∞} I_{-J}(f) = 0`. -/
theorem tendsto_projI_neg_atTop {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ projI hAexp hAdet hpart hlaw (-(J : ℤ)) f) atTop (𝓝 0) := by
  let C_φ : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  refine squeeze_zero_norm
    (a := fun J : ℕ ↦ Real.sqrt C_φ * Real.sqrt (LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f))
    (fun J ↦ ?_) ?_
  · let hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw (-(J : ℤ))
    have hs_syn := hb.hasSum_synthesisCLM (hb.analysisCLM f)
    simp only [IsBesselFamily.analysisCLM_apply] at hs_syn
    have hproj : projI hAexp hAdet hpart hlaw (-(J : ℤ)) f =
        hb.synthesisCLM (hb.analysisCLM f) :=
      (hasSum_projI hAexp hAdet hpart hlaw (-(J : ℤ)) f).unique hs_syn
    rw [hproj]
    calc ‖hb.synthesisCLM (hb.analysisCLM f)‖
        ≤ ‖hb.synthesisCLM‖ * ‖hb.analysisCLM f‖ := hb.synthesisCLM.le_opNorm _
      _ ≤ Real.sqrt C_φ * ‖hb.analysisCLM f‖ :=
          mul_le_mul_of_nonneg_right hb.norm_synthesisCLM_le (norm_nonneg _)
      _ = Real.sqrt C_φ * Real.sqrt (LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f) := by
          rw [fw_norm_analysisCLM_eq_sqrt_LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f]
  · have hs : Tendsto
        (fun J : ℕ ↦ Real.sqrt (LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_LJ_neg_atTop hAexp hAdet hpart hlaw f)
      rw [Real.sqrt_zero] at hc
      exact hc.congr fun _ ↦ rfl
    simpa only [mul_zero] using hs.const_mul (Real.sqrt C_φ)

/-- Positive-scale `L²(ℝ^d)`-norm convergence `lim_{J → +∞} I_J(f) = f`. -/
theorem tendsto_projI_atTop {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ projI hAexp hAdet hpart hlaw (J : ℤ) f) atTop (𝓝 f) := by
  have heq : (fun J : ℕ ↦ projI hAexp hAdet hpart hlaw (J : ℤ) f) =
      fun J : ℕ ↦ (∑ j ∈ Finset.Ico (-(J : ℤ)) J, projF hAexp hAdet hpart hlaw j f) +
        projI hAexp hAdet hpart hlaw (-(J : ℤ)) f := funext fun J ↦
    eq_add_of_sub_eq
      (sum_Ico_neg_projF_eq_projI_sub hAexp hAdet hpart hlaw (Nat.cast_nonneg J) f).symm
  rw [heq]
  simpa only [add_zero] using
    (tendsto_sum_Ico_projF hAexp hAdet hpart hlaw f).add
      (tendsto_projI_neg_atTop hAexp hAdet hpart hlaw f)

end ParsevalFrameWaveletTheorem

end Papers.arxiv_1608_00208
