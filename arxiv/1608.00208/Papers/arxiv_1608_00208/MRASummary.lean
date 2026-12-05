module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.FrameWavelet
public import Papers.arxiv_1608_00208.CascadeIteration

/-!
# Frame Multiresolution Analysis Summary and Main Results Pipeline

Formalization of Section 10.1 (`V^{(0)}_B(f)`, `V^{(n)}_B(f)`, `φ_{A_0}`, `ψ_{A_0}`, and Theorem
`\label{theom:mra}` items 1–4) and the end-to-end construction pipeline in Section 2
(`\label{ss:mainresults}` steps `(A)`–`(E)` and `(C_1)`–`(C_3)`) of Xingde Dai, *Equations For
Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1608_00208.mraSubmodule0`, `Papers.arxiv_1608_00208.mraSubmodule`,
  `Papers.arxiv_1608_00208.mraSubmodule_eq_topologicalClosure_span`,
  `Papers.arxiv_1608_00208.mraSubmodule_zero`,
  `Papers.arxiv_1608_00208.isClosed_mraSubmodule`,
  `Papers.arxiv_1608_00208.map_dilateIntL2_mraSubmodule`
* `Papers.arxiv_1608_00208.simScalingPhi`, `Papers.arxiv_1608_00208.simWaveletPsi`,
  `Papers.arxiv_1608_00208.coeFn_simScalingPhi`, `Papers.arxiv_1608_00208.coeFn_simWaveletPsi`,
  `Papers.arxiv_1608_00208.exists_compactSupport_ae_eq_simScalingPhi`,
  `Papers.arxiv_1608_00208.exists_compactSupport_ae_eq_simWaveletPsi`
* `Papers.arxiv_1608_00208.isParsevalFrameWavelet_simWaveletPsi`,
  `Papers.arxiv_1608_00208.simScalingPhi_two_scaling`,
  `Papers.arxiv_1608_00208.simWaveletPsi_two_scaling`,
  `Papers.arxiv_1608_00208.mraSubmodule_scalingPhi_mono`,
  `Papers.arxiv_1608_00208.waveletPsi_mem_mraSubmodule_one`,
  `Papers.arxiv_1608_00208.mraSubmodule_mono`,
  `Papers.arxiv_1608_00208.closure_iUnion_mraSubmodule_eq_univ`,
  `Papers.arxiv_1608_00208.topologicalClosure_iSup_mraSubmodule_eq_top`,
  `Papers.arxiv_1608_00208.mra_summary_theorem`
* `Papers.arxiv_1608_00208.exists_similar_partitionTriple_of_expansive`,
  `Papers.arxiv_1608_00208.main_pipeline_fourier_scaling`,
  `Papers.arxiv_1608_00208.main_pipeline_parsevalFrameWavelet`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 2, Main Results (`\label{ss:mainresults}`, lines 258–353): steps `(A)`–`(E)` and
  `(C_1)`–`(C_3)`.
* Section 10.1, Summary (`lines 1653–1745`): multiresolution subspaces `V^{(0)}_B(f)` and
  `V^{(n)}_B(f)`, similarity-transformed generators `φ_{A_0}` and `ψ_{A_0}`, Theorem
  `\label{theom:mra}` items 1–4, and equation `\label{eq:mra3}`.

## Formalization notes

* Section 2, Step `(C)` (line 306 of `arXiv:1608.00208v1`) states unconditionally that
  `Ψ^k χ_{[0,1)^d}` converges to `φ_A` in the `L^2(ℝ^d)`-norm by citing Theorem
  `\ref{theom:iterate}`. As established in `CascadeIteration`, weak `L^2(ℝ^d)` convergence holds
  unconditionally (`tendsto_inner_iterate_cascadeOp_unitCubeL2`), whereas strong `L^2(ℝ^d)`-norm
  convergence holds if and only if `‖φ_A‖ = 1`
  (`tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one`, with `threeStepFilter1D`
  providing an explicit `d = 1` counterexample when `‖φ_A‖ < 1`). Both conclusions are recorded
  explicitly in `main_pipeline_parsevalFrameWavelet`.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_1608_00208

/-! ### 1. Multiresolution Subspaces `V^{(0)}_B(f)` and `V^{(n)}_B(f)` -/

section MRASubmodules

variable {d : ℕ}

private lemma mra_map_topologicalClosure_linearIsometryEquiv
    (M : Submodule ℂ (L2Space d)) (e : L2Space d ≃ₗᵢ[ℂ] L2Space d) :
    M.topologicalClosure.map e.toLinearIsometry.toLinearMap =
      (M.map e.toLinearIsometry.toLinearMap).topologicalClosure := by
  apply SetLike.coe_injective
  have hcoe : ∀ N : Submodule ℂ (L2Space d),
      (N.map e.toLinearIsometry.toLinearMap : Set (L2Space d)) =
        e.toHomeomorph '' (N : Set (L2Space d)) := fun _ ↦ rfl
  rw [hcoe, Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe, hcoe,
    e.toHomeomorph.image_closure]

private lemma mra_quasiMeasurePreserving_matLin (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.det ≠ 0) :
    QuasiMeasurePreserving (matLin M) (volume : Measure (EuclideanSpace ℝ (Fin d))) volume := by
  refine Measure.ContinuousLinearMap.quasiMeasurePreserving volume (matLin M) ?_
  change LinearMap.det (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0
  rw [det_toLinearMap_matLin]
  exact hM

/-- The base shift-invariant closed subspace
`V^{(0)}(f) = \overline{\mathrm{span}} \{T_ℓ f : ℓ ∈ ℤ^d\}` in `L²(ℝ^d)`. -/
def mraSubmodule0 (f : L2Space d) : Submodule ℂ (L2Space d) :=
  (Submodule.span ℂ (Set.range fun l : Fin d → ℤ ↦ translateL2 (intVec l) f)).topologicalClosure

/-- Definitional equation for `mraSubmodule0`. -/
theorem mraSubmodule0_def (f : L2Space d) :
    mraSubmodule0 f =
      (Submodule.span ℂ
        (Set.range fun l : Fin d → ℤ ↦ translateL2 (intVec l) f)).topologicalClosure := by
  rfl

/-- `mraSubmodule0 f` is a closed subset of `L2Space d`. -/
theorem isClosed_mraSubmodule0 (f : L2Space d) :
    IsClosed (mraSubmodule0 f : Set (L2Space d)) := by
  rw [mraSubmodule0_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Every integer translate `T_ℓ f` belongs to `mraSubmodule0 f`. -/
theorem translateL2_intVec_mem_mraSubmodule0 (f : L2Space d) (l : Fin d → ℤ) :
    translateL2 (intVec l) f ∈ mraSubmodule0 f := by
  rw [mraSubmodule0_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, rfl⟩)

/-- The generator `f` belongs to `mraSubmodule0 f`. -/
theorem self_mem_mraSubmodule0 (f : L2Space d) : f ∈ mraSubmodule0 f := by
  simpa only [intVec_zero, translateL2_zero, LinearIsometryEquiv.coe_one, id_eq] using
    translateL2_intVec_mem_mraSubmodule0 f 0

/-- The scale-`n` multiresolution subspace `V^{(n)}_B(f) = D_B^n V^{(0)}(f)` in `L²(ℝ^d)`. -/
def mraSubmodule (B : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d) (n : ℤ) :
    Submodule ℂ (L2Space d) :=
  (mraSubmodule0 f).map (dilateIntL2 B ^ n).toLinearIsometry.toLinearMap

/-- Definitional equation for `mraSubmodule`. -/
theorem mraSubmodule_def (B : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d) (n : ℤ) :
    mraSubmodule B f n =
      (mraSubmodule0 f).map (dilateIntL2 B ^ n).toLinearIsometry.toLinearMap := by
  rfl

/-- Equivalence between `D_B^n V^{(0)}(f)` and the closed linear span of
`{D_B^n T_ℓ f : ℓ ∈ ℤ^d}`. -/
theorem mraSubmodule_eq_topologicalClosure_span (B : Matrix (Fin d) (Fin d) ℤ)
    (f : L2Space d) (n : ℤ) :
    mraSubmodule B f n =
      (Submodule.span ℂ
        (Set.range fun l : Fin d → ℤ ↦
          (dilateIntL2 B ^ n) (translateL2 (intVec l) f))).topologicalClosure := by
  rw [mraSubmodule_def, mraSubmodule0_def,
    mra_map_topologicalClosure_linearIsometryEquiv, LinearMap.map_span, ← Set.range_comp]
  rfl

/-- At scale `0`, `mraSubmodule B f 0` coincides with `mraSubmodule0 f`. -/
@[simp]
theorem mraSubmodule_zero (B : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d) :
    mraSubmodule B f 0 = mraSubmodule0 f := by
  rw [mraSubmodule_def, zpow_zero]
  exact Submodule.map_id _

/-- Every scale subspace `mraSubmodule B f n` is closed in `L2Space d`. -/
theorem isClosed_mraSubmodule (B : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d) (n : ℤ) :
    IsClosed (mraSubmodule B f n : Set (L2Space d)) := by
  rw [mraSubmodule_eq_topologicalClosure_span]
  exact Submodule.isClosed_topologicalClosure _

/-- Every dilated integer translate `D_B^n T_ℓ f` lies in `mraSubmodule B f n`. -/
theorem dilateIntL2_zpow_translateL2_mem_mraSubmodule (B : Matrix (Fin d) (Fin d) ℤ)
    (f : L2Space d) (n : ℤ) (l : Fin d → ℤ) :
    (dilateIntL2 B ^ n) (translateL2 (intVec l) f) ∈ mraSubmodule B f n := by
  rw [mraSubmodule_def]
  exact Submodule.mem_map_of_mem (translateL2_intVec_mem_mraSubmodule0 f l)

/-- Dilation shift law `D_B^m (V^{(n)}_B(f)) = V^{(m + n)}_B(f)` for integer powers `m, n : ℤ`. -/
theorem map_dilateIntL2_zpow_mraSubmodule (B : Matrix (Fin d) (Fin d) ℤ) (f : L2Space d)
    (m n : ℤ) :
    (mraSubmodule B f n).map (dilateIntL2 B ^ m).toLinearIsometry.toLinearMap =
      mraSubmodule B f (m + n) := by
  rw [mraSubmodule_def, mraSubmodule_def, ← Submodule.map_comp]
  have hcomp :
      (dilateIntL2 B ^ m).toLinearIsometry.toLinearMap.comp
          (dilateIntL2 B ^ n).toLinearIsometry.toLinearMap =
        (dilateIntL2 B ^ (m + n)).toLinearIsometry.toLinearMap := by
    ext g
    rw [LinearMap.comp_apply, zpow_add]
    rfl
  rw [hcomp]

/-- Unimodular similarity covariance `U_S V^{(n)}_A(f) = V^{(n)}_{A_0}(U_S f)` when `det A ≠ 0`,
`|det S| = 1`, and `A_0 = S⁻¹ * A * S`. -/
theorem map_dilateIntL2_mraSubmodule {A₀ A S : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det ≠ 0) (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (f : L2Space d) (n : ℤ) :
    (mraSubmodule A f n).map (dilateIntL2 S).toLinearIsometry.toLinearMap =
      mraSubmodule A₀ (dilateIntL2 S f) n := by
  have hSu : IsUnimodularInt S := isUnimodularInt_iff.mpr hS
  rw [mraSubmodule_eq_topologicalClosure_span, mraSubmodule_eq_topologicalClosure_span,
    mra_map_topologicalClosure_linearIsometryEquiv, LinearMap.map_span, ← Set.range_comp]
  congr 2
  have hconj : ∀ l : Fin d → ℤ,
      dilateIntL2 S ((dilateIntL2 A ^ n) (translateL2 (intVec l) f)) =
        (dilateIntL2 A₀ ^ n) (translateL2 (intVec (S⁻¹ *ᵥ l)) (dilateIntL2 S f)) := fun l ↦ by
    rw [← conj_dilateIntL2_zpow hA hS hA₀ n, ← conj_translateL2_intVec hS l]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.symm_apply_apply]
  ext g
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨S⁻¹ *ᵥ l, (hconj l).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨S *ᵥ m, ?_⟩
    change dilateIntL2 S ((dilateIntL2 A ^ n) (translateL2 (intVec (S *ᵥ m)) f)) = _
    rw [hconj (S *ᵥ m), Matrix.mulVec_mulVec, hSu.inv_mul_cancel, Matrix.one_mulVec]

end MRASubmodules

/-! ### 2. Similarity-Transformed Scaling and Wavelet Functions `φ_{A_0}` and `ψ_{A_0}` -/

section SimilarityGenerators

variable {d : ℕ}

/-- Similarity-transformed scaling function `φ_{A_0} := U_S φ_A` in `L2Space d`. -/
def simScalingPhi (S : Matrix (Fin d) (Fin d) ℤ)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) : L2Space d :=
  dilateIntL2 S (scalingPhi hAexp hAdet hpart hlaw)

/-- Definitional equation for `simScalingPhi`. -/
theorem simScalingPhi_def (S : Matrix (Fin d) (Fin d) ℤ)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    simScalingPhi S hAexp hAdet hpart hlaw =
      dilateIntL2 S (scalingPhi hAexp hAdet hpart hlaw) := by
  rfl

/-- Similarity-transformed wavelet function `ψ_{A_0} := U_S ψ_A` in `L2Space d`. -/
def simWaveletPsi (S : Matrix (Fin d) (Fin d) ℤ)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) : L2Space d :=
  dilateIntL2 S (waveletPsi hAexp hAdet hpart hlaw)

/-- Definitional equation for `simWaveletPsi`. -/
theorem simWaveletPsi_def (S : Matrix (Fin d) (Fin d) ℤ)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    simWaveletPsi S hAexp hAdet hpart hlaw =
      dilateIntL2 S (waveletPsi hAexp hAdet hpart hlaw) := by
  rfl

/-- Unitary dilation preserves the `L²`-norm of `scalingPhi`. -/
@[simp]
theorem norm_simScalingPhi (S : Matrix (Fin d) (Fin d) ℤ)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    ‖simScalingPhi S hAexp hAdet hpart hlaw‖ = ‖scalingPhi hAexp hAdet hpart hlaw‖ := by
  rw [simScalingPhi_def, LinearIsometryEquiv.norm_map]

/-- Unitary dilation preserves the `L²`-norm of `waveletPsi`. -/
@[simp]
theorem norm_simWaveletPsi (S : Matrix (Fin d) (Fin d) ℤ)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    ‖simWaveletPsi S hAexp hAdet hpart hlaw‖ = ‖waveletPsi hAexp hAdet hpart hlaw‖ := by
  rw [simWaveletPsi_def, LinearIsometryEquiv.norm_map]

/-- Almost-everywhere evaluation `φ_{A_0}(t) = φ_A(S t)` when `|det S| = 1`. -/
theorem coeFn_simScalingPhi {S : Matrix (Fin d) (Fin d) ℤ} (hS : S.det.natAbs = 1)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    (⇑(simScalingPhi S hAexp hAdet hpart hlaw) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (scalingPhi hAexp hAdet hpart hlaw) (matLin (S.map (Int.castRingHom ℝ)) t) := by
  rw [simScalingPhi_def]
  exact coeFn_dilateIntL2_of_natAbs_det_eq_one hS (scalingPhi hAexp hAdet hpart hlaw)

/-- Almost-everywhere evaluation `ψ_{A_0}(t) = ψ_A(S t)` when `|det S| = 1`. -/
theorem coeFn_simWaveletPsi {S : Matrix (Fin d) (Fin d) ℤ} (hS : S.det.natAbs = 1)
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    (⇑(simWaveletPsi S hAexp hAdet hpart hlaw) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (waveletPsi hAexp hAdet hpart hlaw) (matLin (S.map (Int.castRingHom ℝ)) t) := by
  rw [simWaveletPsi_def]
  exact coeFn_dilateIntL2_of_natAbs_det_eq_one hS (waveletPsi hAexp hAdet hpart hlaw)

private lemma mra_exists_compactSupport_ae_eq_dilateIntL2 {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) {g : L2Space d} {gc : EuclideanSpace ℝ (Fin d) → ℂ}
    (hgc_cpt : HasCompactSupport gc) (hgc_meas : Measurable gc)
    (hgc_ae : gc =ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℂ)) :
    ∃ fc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport fc ∧ Measurable fc ∧
      fc =ᵐ[volume] (dilateIntL2 S g : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hSR : (S.map (Int.castRingHom ℝ)).det ≠ 0 := det_map_intCast_ne_zero.mpr hSne
  let e := (matEquiv (S.map (Int.castRingHom ℝ)) hSR).toHomeomorph
  refine ⟨gc ∘ e, hgc_cpt.comp_homeomorph e, hgc_meas.comp e.continuous.measurable, ?_⟩
  have hqmp := mra_quasiMeasurePreserving_matLin (S.map (Int.castRingHom ℝ)) hSR
  exact (hqmp.ae_eq_comp hgc_ae).trans (coeFn_dilateIntL2_of_natAbs_det_eq_one hS g).symm

/-- `simScalingPhi` admits a compactly supported measurable representative when `|det S| = 1`. -/
theorem exists_compactSupport_ae_eq_simScalingPhi {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ φc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport φc ∧ Measurable φc ∧
      φc =ᵐ[volume] (simScalingPhi S hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) := by
  rw [simScalingPhi_def]
  exact mra_exists_compactSupport_ae_eq_dilateIntL2 hS
    (hasCompactSupport_compactScalingPhi hAexp hAdet hpart hlaw)
    (measurable_compactScalingPhi hAexp hAdet hpart hlaw)
    (compactScalingPhi_ae_eq_scalingPhi hAexp hAdet hpart hlaw)

/-- `simWaveletPsi` admits a compactly supported measurable representative when `|det S| = 1`. -/
theorem exists_compactSupport_ae_eq_simWaveletPsi {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) :
    ∃ ψc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport ψc ∧ Measurable ψc ∧
      ψc =ᵐ[volume] (simWaveletPsi S hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) := by
  rw [simWaveletPsi_def]
  exact mra_exists_compactSupport_ae_eq_dilateIntL2 hS
    (hasCompactSupport_compactWaveletPsi hAexp hAdet hpart hlaw)
    (measurable_compactWaveletPsi hAexp hAdet hpart hlaw)
    (compactWaveletPsi_ae_eq_waveletPsi hAexp hAdet hpart hlaw)

end SimilarityGenerators

/-! ### 3. Frame Multiresolution Analysis Summary Theorem -/

section MRASummaryTheorem

variable {d : ℕ}

/-- `IntegrallySimilarBy A₀ A S` holds if and only if `|det S| = 1` and `A₀ = S⁻¹ * A * S`. -/
theorem integrallySimilarBy_iff_eq_inv_mul_mul {A₀ A S : Matrix (Fin d) (Fin d) ℤ} :
    IntegrallySimilarBy A₀ A S ↔ S.det.natAbs = 1 ∧ A₀ = S⁻¹ * A * S := by
  constructor
  · intro hsim
    exact ⟨isUnimodularInt_iff.mp hsim.1, hsim.eq_inv_mul_mul⟩
  · rintro ⟨hS, hA₀⟩
    have hSu : IsUnimodularInt S := isUnimodularInt_iff.mpr hS
    refine ⟨hSu, ?_⟩
    rw [hA₀]
    calc A = 1 * A * 1 := by simp
      _ = (S * S⁻¹) * A * (S * S⁻¹) := by rw [hSu.mul_inv_cancel]
      _ = S * (S⁻¹ * A * S) * S⁻¹ := by simp only [Matrix.mul_assoc]

/-- Under `|det S| = 1` and `A₀ = S⁻¹ * A * S`, `A` is expansive if and only if `A₀` is
expansive. -/
theorem isExpansive_iff_of_eq_inv_mul_mul {A₀ A S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S) :
    (A.map (Int.castRingHom ℝ)).IsExpansive ↔ (A₀.map (Int.castRingHom ℝ)).IsExpansive :=
  isExpansive_iff_of_integrallySimilarBy (integrallySimilarBy_iff_eq_inv_mul_mul.mpr ⟨hS, hA₀⟩)

/-- Under `|det S| = 1` and `A₀ = S⁻¹ * A * S`, `|det A| = |det A₀|`. -/
theorem natAbs_det_eq_of_eq_inv_mul_mul {A₀ A S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S) :
    A.det.natAbs = A₀.det.natAbs :=
  (integrallySimilarBy_iff_eq_inv_mul_mul.mpr ⟨hS, hA₀⟩).natAbs_det_eq

private lemma mra_dilateIntL2_conj_apply {A₀ A S : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det ≠ 0) (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (n : Fin d → ℤ) (f : L2Space d) :
    dilateIntL2 S (dilateIntL2 A (translateL2 (intVec n) f)) =
      dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n)) (dilateIntL2 S f)) := by
  have h1 := conj_dilateIntL2_zpow hA hS hA₀ 1
  rw [zpow_one, zpow_one] at h1
  rw [← h1, ← conj_translateL2_intVec hS n]
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.symm_apply_apply]

/-- `ψ_{A_0}` is a Parseval's frame wavelet associated with `A_0`. -/
theorem isParsevalFrameWavelet_simWaveletPsi
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    IsParsevalFrameWavelet A₀ (simWaveletPsi S hAexp hAdet hpart hlaw) := by
  rw [simWaveletPsi_def]
  exact isParsevalFrameWavelet_of_conj hAexp hAdet hS hA₀
    (isParsevalFrameWavelet_waveletPsi hAexp hAdet hpart hlaw)

/-- Finite-cube two-scaling equation for `φ_{A_0}`:
`φ_{A_0} = ∑_{n ∈ Λ_0} h_n D_{A_0} T_{S⁻¹ n} φ_{A_0}`. -/
theorem simScalingPhi_two_scaling
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (hcube : IsSupportedInCube N₀ h) :
    simScalingPhi S hAexp hAdet hpart hlaw =
      ∑ n ∈ cubeLattice d N₀,
        h n • dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
          (simScalingPhi S hAexp hAdet hpart hlaw)) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  conv_lhs =>
    rw [simScalingPhi_def, scalingPhi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, mra_dilateIntL2_conj_apply hAne hS hA₀ n, ← simScalingPhi_def]

/-- Infinite-series two-scaling equation for `φ_{A_0}`. -/
theorem simScalingPhi_eq_tsum
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    simScalingPhi S hAexp hAdet hpart hlaw =
      ∑' n : Fin d → ℤ,
        h n • dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
          (simScalingPhi S hAexp hAdet hpart hlaw)) := by
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  conv_lhs => rw [simScalingPhi_two_scaling hAexp hAdet hS hA₀ hpart hlaw hcube]
  exact (tsum_eq_sum fun n hn ↦ by rw [hcube n hn, zero_smul]).symm

/-- Finite-cube expansion of `ψ_{A_0}` over `cubeLattice d (waveletCoeffCubeRadius lA N₀)`. -/
theorem simWaveletPsi_eq_sum_cubeLattice
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (hcube : IsSupportedInCube N₀ h) :
    simWaveletPsi S hAexp hAdet hpart hlaw =
      ∑ n ∈ cubeLattice d (waveletCoeffCubeRadius lA N₀),
        waveletCoeff lA qA h n • dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
          (simScalingPhi S hAexp hAdet hpart hlaw)) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  rw [simWaveletPsi_def, waveletPsi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, mra_dilateIntL2_conj_apply hAne hS hA₀ n, ← simScalingPhi_def]

/-- Infinite-series expansion of `ψ_{A_0}` in terms of `φ_{A_0}`. -/
theorem simWaveletPsi_eq_tsum
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    simWaveletPsi S hAexp hAdet hpart hlaw =
      ∑' n : Fin d → ℤ,
        ((-1 : ℂ) ^ (qA ⬝ᵥ n) * starRingEnd ℂ (h (lA - n))) •
          dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
            (simScalingPhi S hAexp hAdet hpart hlaw)) := by
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  simp_rw [← waveletCoeff_apply]
  rw [simWaveletPsi_eq_sum_cubeLattice hAexp hAdet hS hA₀ hpart hlaw hcube]
  have hsupp := isSupportedInCube_waveletCoeff lA qA hcube
  exact (tsum_eq_sum fun n hn ↦ by rw [hsupp n hn, zero_smul]).symm

/-- Shifted-cube two-scaling expansion of `ψ_{A_0}` over `{n ∈ ℤ^d : ℓ_A - n ∈ Λ_0}`. -/
theorem simWaveletPsi_two_scaling
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (hcube : IsSupportedInCube N₀ h) :
    simWaveletPsi S hAexp hAdet hpart hlaw =
      ∑ n ∈ (cubeLattice d N₀).map ⟨fun m ↦ lA - m, fun _ _ hsub ↦ sub_right_inj.mp hsub⟩,
        ((-1 : ℂ) ^ (qA ⬝ᵥ n) * starRingEnd ℂ (h (lA - n))) •
          dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
            (simScalingPhi S hAexp hAdet hpart hlaw)) := by
  rw [simWaveletPsi_eq_tsum hAexp hAdet hS hA₀ hpart hlaw]
  refine tsum_eq_sum fun n hn ↦ ?_
  have hnot : lA - n ∉ cubeLattice d N₀ := fun hmem ↦ hn <|
    Finset.mem_map.mpr ⟨lA - n, hmem, sub_sub_cancel lA n⟩
  rw [hcube (lA - n) hnot, map_zero, mul_zero, zero_smul]

private lemma mra_translateL2_sum_dilate_mem_one {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det ≠ 0) (f : L2Space d) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    translateL2 (intVec k) (∑ n ∈ s, c n • dilateIntL2 A (translateL2 (intVec n) f)) ∈
      mraSubmodule A f 1 := by
  rw [map_sum]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ (c n) ?_
  have hcomm : translateL2 (intVec k) (dilateIntL2 A (translateL2 (intVec n) f)) =
      (dilateIntL2 A ^ (1 : ℤ)) (translateL2 (intVec (A *ᵥ k + n)) f) := by
    change (translateL2 (intVec k) * dilateIntL2 A) (translateL2 (intVec n) f) = _
    rw [translateL2_intVec_mul_dilateIntL2 hA k, zpow_one]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, translateL2_add, intVec_add]
  rw [hcomm]
  exact dilateIntL2_zpow_translateL2_mem_mraSubmodule A f 1 (A *ᵥ k + n)

/-- Base nesting `V^{(0)}_A(φ_A) ≤ V^{(1)}_A(φ_A)` for `scalingPhi`. -/
theorem mraSubmodule_scalingPhi_zero_le_one
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) 0 ≤
      mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) 1 := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  let φ := scalingPhi hAexp hAdet hpart hlaw
  rw [mraSubmodule_zero, mraSubmodule0_def]
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_mraSubmodule A φ 1)
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hφ_eq : translateL2 (intVec k) φ =
      translateL2 (intVec k)
        (∑ n ∈ cubeLattice d N₀, h n • dilateIntL2 A (translateL2 (intVec n) φ)) :=
    congrArg (translateL2 (intVec k)) (scalingPhi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube)
  change translateL2 (intVec k) φ ∈ mraSubmodule A φ 1
  rw [hφ_eq]
  exact mra_translateL2_sum_dilate_mem_one hAne φ (cubeLattice d N₀) h k

/-- Scale nesting `V^{(n)}_A(φ_A) ≤ V^{(n + 1)}_A(φ_A)` for every `n ∈ ℤ`. -/
theorem mraSubmodule_scalingPhi_mono
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) (n : ℤ) :
    mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) n ≤
      mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) (n + 1) := by
  let φ := scalingPhi hAexp hAdet hpart hlaw
  have h01 := mraSubmodule_scalingPhi_zero_le_one hAexp hAdet hpart hlaw
  have hmap := Submodule.map_mono (f := (dilateIntL2 A ^ n).toLinearIsometry.toLinearMap) h01
  rwa [map_dilateIntL2_zpow_mraSubmodule, map_dilateIntL2_zpow_mraSubmodule, add_zero] at hmap

/-- Monotonicity of `n ↦ mraSubmodule A (scalingPhi ...) n` over `ℤ`. -/
theorem monotone_mraSubmodule_scalingPhi
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    Monotone (mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw)) :=
  monotone_int_of_le_succ (mraSubmodule_scalingPhi_mono hAexp hAdet hpart hlaw)

/-- Every integer translate `T_k ψ_A` lies in `V^{(1)}_A(φ_A)`. -/
theorem translateL2_waveletPsi_mem_mraSubmodule_one
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (k : Fin d → ℤ) :
    translateL2 (intVec k) (waveletPsi hAexp hAdet hpart hlaw) ∈
      mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) 1 := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  obtain ⟨N₀, hcube⟩ := hlaw.exists_cube
  rw [waveletPsi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube]
  exact mra_translateL2_sum_dilate_mem_one hAne (scalingPhi hAexp hAdet hpart hlaw)
    (cubeLattice d (waveletCoeffCubeRadius lA N₀)) (waveletCoeff lA qA h) k

/-- Every scale-`n` wavelet atom `D_A^n T_k ψ_A` belongs to `V^{(n + 1)}_A(φ_A)`. -/
theorem waveletSystem_waveletPsi_mem_mraSubmodule_succ
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (n : ℤ) (k : Fin d → ℤ) :
    waveletSystem A (waveletPsi hAexp hAdet hpart hlaw) (n, k) ∈
      mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) (n + 1) := by
  rw [waveletSystem_apply, ← map_dilateIntL2_zpow_mraSubmodule]
  exact Submodule.mem_map_of_mem
    (translateL2_waveletPsi_mem_mraSubmodule_one hAexp hAdet hpart hlaw k)

/-- Nonpositive-scale containment `D_A^m T_k ψ_A ∈ V^{(1)}_A(φ_A)` for every `m ≤ 0` and
`k ∈ ℤ^d`. -/
theorem waveletPsi_mem_mraSubmodule_one
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    {m : ℤ} (hm : m ≤ 0) (k : Fin d → ℤ) :
    waveletSystem A (waveletPsi hAexp hAdet hpart hlaw) (m, k) ∈
      mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) 1 :=
  monotone_mraSubmodule_scalingPhi hAexp hAdet hpart hlaw (by omega : m + 1 ≤ 1)
    (waveletSystem_waveletPsi_mem_mraSubmodule_succ hAexp hAdet hpart hlaw m k)

/-- Full wavelet-system inclusion
`{D_A^n T_k ψ_A : (n, k) ∈ ℤ × ℤ^d} ⊆ ⋃ n : ℤ, V^{(n)}_A(φ_A)`. -/
theorem range_waveletSystem_subset_iUnion_mraSubmodule
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    Set.range (waveletSystem A (waveletPsi hAexp hAdet hpart hlaw)) ⊆
      ⋃ n : ℤ,
        (mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) n : Set (L2Space d)) := by
  rintro _ ⟨⟨n, k⟩, rfl⟩
  exact Set.mem_iUnion.mpr
    ⟨n + 1, waveletSystem_waveletPsi_mem_mraSubmodule_succ hAexp hAdet hpart hlaw n k⟩

/-- Scale nesting `V^{(n)}_{A_0}(φ_{A_0}) ≤ V^{(n + 1)}_{A_0}(φ_{A_0})` for every `n ∈ ℤ`. -/
theorem mraSubmodule_mono
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) (n : ℤ) :
    mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) n ≤
      mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) (n + 1) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  rw [simScalingPhi_def, ← map_dilateIntL2_mraSubmodule hAne hS hA₀,
    ← map_dilateIntL2_mraSubmodule hAne hS hA₀]
  exact Submodule.map_mono (mraSubmodule_scalingPhi_mono hAexp hAdet hpart hlaw n)

/-- Monotonicity of `n ↦ mraSubmodule A₀ (simScalingPhi S ...) n` over `ℤ`. -/
theorem monotone_mraSubmodule
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    Monotone (mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw)) :=
  monotone_int_of_le_succ (mraSubmodule_mono hAexp hAdet hS hA₀ hpart hlaw)

/-- Density of `⋃ n : ℤ, V^{(n)}_A(φ_A)` in `L²(ℝ^d)`. -/
theorem closure_iUnion_mraSubmodule_scalingPhi_eq_univ
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    closure (⋃ n : ℤ,
      (mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) n : Set (L2Space d))) =
        Set.univ := by
  let V := mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw)
  let ψ := waveletPsi hAexp hAdet hpart hlaw
  have hdir : Directed (· ≤ ·) V :=
    (monotone_mraSubmodule_scalingPhi hAexp hAdet hpart hlaw).directed_le
  have hiSup_coe : ((⨆ n : ℤ, V n : Submodule ℂ (L2Space d)) : Set (L2Space d)) =
      ⋃ n : ℤ, (V n : Set (L2Space d)) := Submodule.coe_iSup_of_directed V hdir
  have hspan_le : Submodule.span ℂ (Set.range (waveletSystem A ψ)) ≤ ⨆ n : ℤ, V n := by
    rw [Submodule.span_le, hiSup_coe]
    exact range_waveletSystem_subset_iUnion_mraSubmodule hAexp hAdet hpart hlaw
  have hdense_span :
      Dense (Submodule.span ℂ (Set.range (waveletSystem A ψ)) : Set (L2Space d)) :=
    (isParsevalFrame_iff.mp
      (isParsevalFrame_waveletSystem_waveletPsi hAexp hAdet hpart hlaw)).dense_span_range
  rw [← hiSup_coe]
  exact (hdense_span.mono hspan_le).closure_eq

/-- Submodule supremum density `(⨆ n : ℤ, V^{(n)}_A(φ_A)).topologicalClosure = ⊤`. -/
theorem topologicalClosure_iSup_mraSubmodule_scalingPhi_eq_top
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    (⨆ n : ℤ, mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) n).topologicalClosure = ⊤ := by
  let V := mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw)
  have hdir : Directed (· ≤ ·) V :=
    (monotone_mraSubmodule_scalingPhi hAexp hAdet hpart hlaw).directed_le
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.coe_iSup_of_directed V hdir,
    closure_iUnion_mraSubmodule_scalingPhi_eq_univ hAexp hAdet hpart hlaw, Submodule.top_coe]

/-- Density of `⋃ n : ℤ, V^{(n)}_{A_0}(φ_{A_0})` in `L²(ℝ^d)`. -/
theorem closure_iUnion_mraSubmodule_eq_univ
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    closure (⋃ n : ℤ,
      (mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) n : Set (L2Space d))) =
        Set.univ := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  let e := (dilateIntL2 S).toHomeomorph
  have himg : ∀ n : ℤ,
      (mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) n : Set (L2Space d)) =
        e '' (mraSubmodule A (scalingPhi hAexp hAdet hpart hlaw) n : Set (L2Space d)) := fun n ↦ by
    rw [simScalingPhi_def, ← map_dilateIntL2_mraSubmodule hAne hS hA₀]
    rfl
  simp_rw [himg]
  rw [← Set.image_iUnion, ← e.image_closure,
    closure_iUnion_mraSubmodule_scalingPhi_eq_univ hAexp hAdet hpart hlaw,
    Set.image_univ_of_surjective e.surjective]

/-- Submodule supremum density `(⨆ n : ℤ, V^{(n)}_{A_0}(φ_{A_0})).topologicalClosure = ⊤`. -/
theorem topologicalClosure_iSup_mraSubmodule_eq_top
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    (⨆ n : ℤ,
      mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) n).topologicalClosure = ⊤ := by
  let V₀ := mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw)
  have hdir : Directed (· ≤ ·) V₀ :=
    (monotone_mraSubmodule hAexp hAdet hS hA₀ hpart hlaw).directed_le
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.coe_iSup_of_directed V₀ hdir,
    closure_iUnion_mraSubmodule_eq_univ hAexp hAdet hS hA₀ hpart hlaw, Submodule.top_coe]

/-- **Frame Multiresolution Analysis Summary Theorem**:
for `A_0 = S⁻¹ * A * S` with `|det S| = 1`, expansive `A` with `|det A| = 2`, partition triple
`(A, lA, qA)`, and finite Lawton solution `h` supported in `Λ_0 = cubeLattice d N₀`,
`ψ_{A_0}` is a Parseval's frame wavelet associated with `A_0`, `φ_{A_0}` and `ψ_{A_0}` satisfy
the conjugated two-scaling equations, and `{V^{(n)}_{A_0}(φ_{A_0})}_{n ∈ ℤ}` is an ascending
family of closed subspaces with dense union in `L²(ℝ^d)`. -/
theorem mra_summary_theorem
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {N₀ : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (hcube : IsSupportedInCube N₀ h) :
    IsParsevalFrameWavelet A₀ (simWaveletPsi S hAexp hAdet hpart hlaw) ∧
      simScalingPhi S hAexp hAdet hpart hlaw =
        (∑ n ∈ cubeLattice d N₀,
          h n • dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
            (simScalingPhi S hAexp hAdet hpart hlaw))) ∧
      simWaveletPsi S hAexp hAdet hpart hlaw =
        (∑ n ∈ (cubeLattice d N₀).map ⟨fun m ↦ lA - m, fun _ _ hsub ↦ sub_right_inj.mp hsub⟩,
          ((-1 : ℂ) ^ (qA ⬝ᵥ n) * starRingEnd ℂ (h (lA - n))) •
            dilateIntL2 A₀ (translateL2 (intVec (S⁻¹ *ᵥ n))
              (simScalingPhi S hAexp hAdet hpart hlaw))) ∧
      (∀ n : ℤ,
        mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) n ≤
          mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) (n + 1)) ∧
      closure (⋃ n : ℤ,
        (mraSubmodule A₀ (simScalingPhi S hAexp hAdet hpart hlaw) n : Set (L2Space d))) =
          Set.univ :=
  ⟨isParsevalFrameWavelet_simWaveletPsi hAexp hAdet hS hA₀ hpart hlaw,
    simScalingPhi_two_scaling hAexp hAdet hS hA₀ hpart hlaw hcube,
    simWaveletPsi_two_scaling hAexp hAdet hS hA₀ hpart hlaw hcube,
    mraSubmodule_mono hAexp hAdet hS hA₀ hpart hlaw,
    closure_iUnion_mraSubmodule_eq_univ hAexp hAdet hS hA₀ hpart hlaw⟩

end MRASummaryTheorem

/-! ### 4. Main Results Construction Pipeline -/

section MainResultsPipeline

/-- **Partition Reduction for Expansive Determinant-`±2` Matrices**:
for any `d × d` expansive integral matrix `A₀` with `|det A₀| = 2`, there exist integral matrices
`A, S` and vectors `lA, qA ∈ ℤ^d` such that `|det S| = 1`, `A₀ = S⁻¹ * A * S`, `A` is expansive
with `|det A| = 2`, and `IsPartitionTriple A lA qA` holds. -/
theorem exists_similar_partitionTriple_of_expansive {d : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℤ)
    (hA₀exp : (A₀.map (Int.castRingHom ℝ)).IsExpansive)
    (hA₀det : A₀.det.natAbs = 2) :
    ∃ A S : Matrix (Fin d) (Fin d) ℤ, ∃ lA qA : Fin d → ℤ,
      S.det.natAbs = 1 ∧
        A₀ = S⁻¹ * A * S ∧
        (A.map (Int.castRingHom ℝ)).IsExpansive ∧
        A.det.natAbs = 2 ∧
        IsPartitionTriple A lA qA := by
  have hd : NeZero d := ⟨by
    rintro rfl
    have hdet1 : A₀.det = 1 := Matrix.det_isEmpty
    rw [hdet1] at hA₀det
    norm_num at hA₀det⟩
  obtain ⟨A, S, lA, qA, hsim, hA₀, hAdet, hpart⟩ :=
    exists_integrallySimilar_partitionTriple A₀ hA₀det
  exact ⟨A, S, lA, qA, isUnimodularInt_iff.mp hsim.1, hA₀,
    isExpansive_of_integrallySimilarBy hsim hA₀exp, hAdet, hpart⟩

/-- **Fourier Infinite-Product and Paley–Wiener Construction of `φ_A`**:
the infinite-product profile `scalingG A h` lies in `L²(ℝ^d)`, its complex extension
`scalingGComplex A h` is entire on `ℂ^d`, and `φ_A = scalingPhi ...` has Fourier transform
`scalingG A h` almost everywhere together with a compactly supported measurable representative. -/
theorem main_pipeline_fourier_scaling {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    MemLp (scalingG A h) 2 volume ∧
      Differentiable ℂ (scalingGComplex A h) ∧
      ((⇑(fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) : EuclideanSpace ℝ (Fin d) → ℂ)
        =ᵐ[volume] scalingG A h) ∧
      (∃ φc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport φc ∧ Measurable φc ∧
        φc =ᵐ[volume] (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ)) :=
  ⟨memLp_scalingG hAexp hAdet hpart hlaw,
    differentiable_scalingGComplex_of_isExpansive hAexp hlaw,
    coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw,
    exists_compactSupport_ae_eq_scalingPhi hAexp hAdet hpart hlaw⟩

/-- **End-to-End Compactly Supported Parseval Frame Wavelet Pipeline**:
given an integral similarity `A₀ = S⁻¹ * A * S` (`|det S| = 1`) to an expansive `d × d` integral
matrix `A` with `|det A| = 2`, partition triple `(A, lA, qA)`, and finite Lawton solution `h`:
1. `φ_A = scalingPhi ...` has compact support, is the unconditional weak `L²(ℝ^d)` limit of the
   cascade iterates `(cascadeOp A _)^[k] (unitCubeL2 d)`, and is their strong `L²(ℝ^d)`-norm
   limit if and only if `‖φ_A‖ = 1`;
2. `ψ_A = waveletPsi ...` has compact support and is a Parseval's frame wavelet associated with
   `A`;
3. `ψ = simWaveletPsi S ... = dilateIntL2 S ψ_A` satisfies `ψ(t) = ψ_A(S t)` almost everywhere,
   has compact support, and is a Parseval's frame wavelet associated with `A₀`. -/
theorem main_pipeline_parsevalFrameWavelet {d : ℕ}
    {A₀ A S : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hA₀ : A₀ = S⁻¹ * A * S)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) :
    let φA := scalingPhi hAexp hAdet hpart hlaw
    let ψA := waveletPsi hAexp hAdet hpart hlaw
    let ψ := simWaveletPsi S hAexp hAdet hpart hlaw
    (∃ φc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport φc ∧ Measurable φc ∧
        φc =ᵐ[volume] (φA : EuclideanSpace ℝ (Fin d) → ℂ)) ∧
      (∀ g : L2Space d,
        Tendsto (fun k : ℕ ↦ ⟪g, (cascadeOp A hlaw.exists_cube)^[k] (unitCubeL2 d)⟫_ℂ)
          atTop (𝓝 ⟪g, φA⟫_ℂ)) ∧
      (Tendsto (fun k : ℕ ↦ (cascadeOp A hlaw.exists_cube)^[k] (unitCubeL2 d))
          atTop (𝓝 φA) ↔ ‖φA‖ = 1) ∧
      (∃ ψAc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport ψAc ∧ Measurable ψAc ∧
        ψAc =ᵐ[volume] (ψA : EuclideanSpace ℝ (Fin d) → ℂ)) ∧
      IsParsevalFrameWavelet A ψA ∧
      (∃ ψc : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport ψc ∧ Measurable ψc ∧
        ψc =ᵐ[volume] (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) ∧
      IsParsevalFrameWavelet A₀ ψ :=
  ⟨exists_compactSupport_ae_eq_scalingPhi hAexp hAdet hpart hlaw,
    tendsto_inner_iterate_cascadeOp_unitCubeL2 hAexp hAdet hpart hlaw,
    tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one hAexp hAdet hpart hlaw,
    exists_compactSupport_ae_eq_waveletPsi hAexp hAdet hpart hlaw,
    isParsevalFrameWavelet_waveletPsi hAexp hAdet hpart hlaw,
    exists_compactSupport_ae_eq_simWaveletPsi hS hAexp hAdet hpart hlaw,
    isParsevalFrameWavelet_simWaveletPsi hAexp hAdet hS hA₀ hpart hlaw⟩

/-- Concrete `1`-dimensional Haar instantiation witnessing joint satisfiability of the full
multiresolution and strong `L²`-norm cascade pipeline. -/
theorem haar1D_mra_pipeline_witness :
    let hdet2 : haarMat1D.det.natAbs = 2 := by rw [det_haarMat1D]; rfl
    let φ := simScalingPhi (1 : Matrix (Fin 1) (Fin 1) ℤ) isExpansive_haarMat1D hdet2
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
    let ψ := simWaveletPsi (1 : Matrix (Fin 1) (Fin 1) ℤ) isExpansive_haarMat1D hdet2
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D
    IsParsevalFrameWavelet haarMat1D ψ ∧
      Tendsto (fun k : ℕ ↦
          (cascadeOp haarMat1D isFiniteLawtonSolution_haarFilter1D.exists_cube)^[k]
            (unitCubeL2 1))
        atTop (𝓝 φ) ∧
      closure (⋃ n : ℤ, (mraSubmodule haarMat1D φ n : Set (L2Space 1))) = Set.univ := by
  intro hdet2 φ ψ
  have hS1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).det.natAbs = 1 := by simp
  have hconj1 : haarMat1D = (1 : Matrix (Fin 1) (Fin 1) ℤ)⁻¹ * haarMat1D * 1 := by simp
  have hφ_eq : φ = scalingPhi isExpansive_haarMat1D hdet2
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D := by
    dsimp only [φ]
    rw [simScalingPhi_def, dilateIntL2_one, LinearIsometryEquiv.coe_one, id_eq]
  have hnorm1 : ‖scalingPhi isExpansive_haarMat1D hdet2
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D‖ = 1 := by
    rw [scalingPhi_haarFilter1D_eq_unitCubeL2, norm_unitCubeL2]
  refine ⟨isParsevalFrameWavelet_simWaveletPsi isExpansive_haarMat1D hdet2 hS1 hconj1
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D, ?_,
    closure_iUnion_mraSubmodule_eq_univ isExpansive_haarMat1D hdet2 hS1 hconj1
      isPartitionTriple_haarMat1D isFiniteLawtonSolution_haarFilter1D⟩
  rw [hφ_eq]
  exact (tendsto_iterate_cascadeOp_unitCubeL2_iff_norm_scalingPhi_eq_one
    isExpansive_haarMat1D hdet2 isPartitionTriple_haarMat1D
    isFiniteLawtonSolution_haarFilter1D).mpr hnorm1

end MainResultsPipeline

end Papers.arxiv_1608_00208
