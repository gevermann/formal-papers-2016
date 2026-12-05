module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.LinearAlgebra.Matrix.IntegerLattice

import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Parseval Frame Wavelets and the Reduction Theorem

Formalization of Section 1 (Introduction: normalized tight frames, translation and dilation
operators, Parseval's frame wavelets) and Section 5 (Reduction Theorem: Fourier-Plancherel
conjugation, operator identities, and integral similarity reduction) of Xingde Dai's
arXiv:1608.00208v1, *Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact
Supports*.

## Main declarations

* `Papers.arxiv_1608_00208.intVec`, `Papers.arxiv_1608_00208.matLin`,
  `Papers.arxiv_1608_00208.matEquiv`,
  `Papers.arxiv_1608_00208.L2Space`: Euclidean space lattice embeddings, matrix operators, and
  `L²(ℝ^d; ℂ)`.
* `Papers.arxiv_1608_00208.isParsevalFrame_iff_tsum_norm_inner_sq`,
  `Papers.arxiv_1608_00208.isParsevalFrame_iff_forall_hasSum`: norm-squared and `HasSum`
  characterizations of Parseval frames on complex Hilbert spaces.
* `Papers.arxiv_1608_00208.translateL2`, `Papers.arxiv_1608_00208.matrixScaleL2`,
  `Papers.arxiv_1608_00208.dilateIntL2`, `Papers.arxiv_1608_00208.waveletSystem`,
  `Papers.arxiv_1608_00208.IsParsevalFrameWavelet`: unitary translation, dilation, affine wavelet
  systems, and Parseval frame wavelets.
* `Papers.arxiv_1608_00208.fourierL2`, `Papers.arxiv_1608_00208.fourierConj`,
  `Papers.arxiv_1608_00208.modulateNegL2`:
  unitary Bochner-Plancherel Fourier transform and Fourier
  conjugation on `L2Space d`.
* `Papers.arxiv_1608_00208.conj_translateL2`, `Papers.arxiv_1608_00208.conj_dilateIntL2_zpow`,
  `Papers.arxiv_1608_00208.translateL2_mul_dilateIntL2`,
  `Papers.arxiv_1608_00208.fourierConj_translateL2`,
  `Papers.arxiv_1608_00208.fourierConj_dilateIntL2`,
  `Papers.arxiv_1608_00208.adjoint_dilateIntL2_transpose`,
  `Papers.arxiv_1608_00208.translateL2_mul_dilateIntL2_zpow`,
  `Papers.arxiv_1608_00208.coeFn_fourierConj_dilateIntL2_zpow`:
  operator identities for translations,
  dilations, and Fourier conjugation.
* `Papers.arxiv_1608_00208.isParsevalFrameWavelet_of_conj`: invariance of Parseval frame wavelets
  under unimodular integral similarity `B = S⁻¹ * A * S`.

## Source correspondence

From `main.tex` (`arXiv:1608.00208v1`):

* Section 1 (`\label{eq:frame}`, `\label{eq:frameeq}`):
  `isParsevalFrame_iff_tsum_norm_inner_sq`, `isParsevalFrame_iff_forall_hasSum`.
* Definition `\label{def:defpsi0}` (`\label{eq:framew}`, `\label{eq:frameweq}`):
  `waveletSystem`, `IsParsevalFrameWavelet`, `isParsevalFrameWavelet_iff_tsum`,
  `isParsevalFrameWavelet_iff_hasSum`.
* Section 5 (`\label{lem:noproof}`):
  * `\label{eq:P}`: `conj_translateL2`, `conj_translateL2_intVec`.
  * `\label{eq:Q}`: `conj_dilateIntL2_zpow`.
  * `\label{eq:R}`: `translateL2_mul_dilateIntL2`, `translateL2_intVec_mul_dilateIntL2`.
  * `\label{eq:multiplier}`: `fourierConj_translateL2`, `fourierL2_translateL2`.
  * Unlabelled display in `\label{lem:noproof}`: `fourierConj_dilateIntL2`,
    `adjoint_dilateIntL2_transpose`.
  * `\label{eq:3.6}`: `translateL2_mul_dilateIntL2_zpow`.
  * `\label{eq:3.7}`: `coeFn_fourierConj_dilateIntL2_zpow`,
    `conj_coeFn_fourierConj_dilateIntL2_zpow`.
* Theorem `\label{theom:redsym}` (and Appendix `\textsc{Proof of Theorem \ref{theom:redsym}}`):
  `isParsevalFrameWavelet_of_conj`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter Topology InnerProductSpace
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_1608_00208

/-! ### 1. Euclidean Space Lattice Embeddings and Matrix Linear Operators -/

section EuclideanSpaceAPI

variable {d : ℕ}

/-- Embed an integer lattice vector `n : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def intVec (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (n i : ℝ))

/-- Definitional equation for `Papers.arxiv_1608_00208.intVec`. -/
theorem intVec_def (n : Fin d → ℤ) :
    intVec n = WithLp.toLp 2 (fun i : Fin d ↦ (n i : ℝ)) := rfl

/-- Coordinate evaluation `(intVec n) i = (n i : ℝ)`. -/
@[simp, grind =]
theorem intVec_apply (n : Fin d → ℤ) (i : Fin d) : intVec n i = (n i : ℝ) := rfl

/-- `intVec` maps `0` to `0`. -/
@[simp] theorem intVec_zero : intVec (0 : Fin d → ℤ) = 0 := by ext i; simp

/-- `intVec` preserves vector addition. -/
@[simp] theorem intVec_add (m n : Fin d → ℤ) : intVec (m + n) = intVec m + intVec n := by
  ext i; simp

/-- `intVec` preserves negation. -/
@[simp] theorem intVec_neg (n : Fin d → ℤ) : intVec (-n) = -intVec n := by ext i; simp

/-- `intVec` preserves vector subtraction. -/
@[simp] theorem intVec_sub (m n : Fin d → ℤ) : intVec (m - n) = intVec m - intVec n := by
  ext i; simp

/-- `intVec` preserves integer scalar multiplication. -/
theorem intVec_zsmul (c : ℤ) (n : Fin d → ℤ) : intVec (c • n) = (c : ℝ) • intVec n := by
  ext i; simp [zsmul_eq_mul]

/-- The lattice embedding `intVec` is injective. -/
theorem intVec_injective : Function.Injective (intVec (d := d)) := fun _ _ h ↦ by
  ext i; simpa only [intVec_apply, Int.cast_inj] using
    congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h

/-- Injectivity equivalence `intVec m = intVec n ↔ m = n`. -/
@[simp] theorem intVec_inj {m n : Fin d → ℤ} : intVec m = intVec n ↔ m = n :=
  intVec_injective.eq_iff

/-- Euclidean inner product of two embedded integer vectors equals their integer dot product. -/
theorem inner_intVec_intVec (m n : Fin d → ℤ) :
    ⟪intVec m, intVec n⟫_ℝ = ((m ⬝ᵥ n : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, dotProduct]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, intVec_apply, intVec_apply, mul_comm]

/-- Coordinate expansion of `⟪intVec n, x⟫_ℝ`. -/
theorem inner_intVec (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪intVec n, x⟫_ℝ = ∑ i : Fin d, (n i : ℝ) * x i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, intVec_apply, mul_comm]

/-- Coordinate expansion of `⟪x, intVec n⟫_ℝ`. -/
theorem inner_right_intVec (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    ⟪x, intVec n⟫_ℝ = ∑ i : Fin d, x i * (n i : ℝ) := by
  rw [real_inner_comm, inner_intVec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Continuous linear map on `EuclideanSpace ℝ (Fin d)` induced by a real square matrix `M`. -/
@[expose]
def matLin (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional equation for `Papers.arxiv_1608_00208.matLin`. -/
theorem matLin_def (M : Matrix (Fin d) (Fin d) ℝ) :
    matLin M = (Matrix.toEuclideanLin M).toContinuousLinearMap := rfl

/-- Coordinate evaluation `(matLin M x) i = (M *ᵥ x.ofLp) i`. -/
@[simp, grind =]
theorem matLin_apply (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matLin M x i = (M *ᵥ x.ofLp) i := rfl

/-- `matLin 1` is the identity continuous linear map. -/
@[simp] theorem matLin_one :
    matLin (1 : Matrix (Fin d) (Fin d) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i; simp [matLin_apply]

/-- `matLin` turns matrix multiplication into operator composition. -/
theorem matLin_mul (M N : Matrix (Fin d) (Fin d) ℝ) :
    matLin (M * N) = (matLin M).comp (matLin N) := by
  ext x i
  have hN : (matLin N x).ofLp = N *ᵥ x.ofLp := by ext j; exact matLin_apply N x j
  rw [ContinuousLinearMap.comp_apply, matLin_apply, matLin_apply, hN, Matrix.mulVec_mulVec]

/-- Application of `matLin (M * N)` to a vector `x`. -/
theorem matLin_mul_apply (M N : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matLin (M * N) x = matLin M (matLin N x) :=
  DFunLike.congr_fun (matLin_mul M N) x

/-- Matrix action on embedded integer vectors matches integer matrix-vector multiplication. -/
theorem matLin_map_intVec (A : Matrix (Fin d) (Fin d) ℤ) (n : Fin d → ℤ) :
    matLin (A.map (Int.castRingHom ℝ)) (intVec n) = intVec (A *ᵥ n) := by
  ext i
  simp only [matLin_apply, intVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
  push_cast; rfl

/-- Transpose adjoint identity `⟪x, matLin M y⟫_ℝ = ⟪matLin Mᵀ x, y⟫_ℝ`. -/
theorem inner_matLin_right (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, matLin M y⟫_ℝ = ⟪matLin Mᵀ x, y⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  have hM : Mᴴ = Mᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hM] at hadj
  change ⟪x, (Matrix.toEuclideanLin M) y⟫_ℝ = ⟪(Matrix.toEuclideanLin Mᵀ) x, y⟫_ℝ
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Transpose adjoint identity `⟪matLin M x, y⟫_ℝ = ⟪x, matLin Mᵀ y⟫_ℝ`. -/
theorem inner_matLin_left (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪matLin M x, y⟫_ℝ = ⟪x, matLin Mᵀ y⟫_ℝ := by
  simpa only [Matrix.transpose_transpose] using (inner_matLin_right Mᵀ x y).symm

/-- Determinant of the underlying linear map of `matLin M` equals `M.det`. -/
theorem det_toLinearMap_matLin (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      M.det := by
  change LinearMap.det (Matrix.toEuclideanLin M) = M.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- Characterization of `(A.map (Int.castRingHom ℝ)).det ≠ 0`. -/
theorem det_map_intCast_ne_zero {A : Matrix (Fin d) (Fin d) ℤ} :
    (A.map (Int.castRingHom ℝ)).det ≠ 0 ↔ A.det ≠ 0 := by
  have h := RingHom.map_det (Int.castRingHom ℝ) A
  rw [RingHom.mapMatrix_apply] at h; rw [← h]; simp

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin d)` induced by an invertible real
matrix `M`. -/
@[expose]
def matEquiv (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse' (matLin M) (matLin M⁻¹)
    (by apply ContinuousLinearMap.ext; intro x
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← matLin_mul_apply,
          Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), matLin_one,
          ContinuousLinearMap.id_apply])
    (by apply ContinuousLinearMap.ext; intro x
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← matLin_mul_apply,
          Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), matLin_one,
          ContinuousLinearMap.id_apply])

/-- Definitional equation for `Papers.arxiv_1608_00208.matEquiv` as a continuous linear map. -/
theorem coe_matEquiv (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    (matEquiv M hM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = matLin M := rfl

/-- Evaluation formula `matEquiv M hM x = matLin M x`. -/
@[simp, grind =]
theorem matEquiv_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : matEquiv M hM x = matLin M x := rfl

/-- Inverse evaluation formula `(matEquiv M hM).symm x = matLin M⁻¹ x`. -/
@[simp, grind =]
theorem matEquiv_symm_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : (matEquiv M hM).symm x = matLin M⁻¹ x := rfl

/-- Inverse of `matEquiv M hM` is `matEquiv M⁻¹ hMinv`. -/
theorem matEquiv_symm (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (hMinv : M⁻¹.det ≠ 0) :
    (matEquiv M hM).symm = matEquiv M⁻¹ hMinv := by
  apply DFunLike.ext; intro x; simp

/-- Group inverse of `matEquiv M hM` is `matEquiv M⁻¹ hMinv`. -/
theorem matEquiv_inv (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (hMinv : M⁻¹.det ≠ 0) :
    (matEquiv M hM)⁻¹ = matEquiv M⁻¹ hMinv := matEquiv_symm M hM hMinv

/-- `matEquiv 1` is the identity continuous linear equivalence. -/
@[simp] theorem matEquiv_one (h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp) :
    matEquiv (1 : Matrix (Fin d) (Fin d) ℝ) h1 = 1 := by
  apply DFunLike.ext; intro x
  rw [matEquiv_apply, matLin_one, ContinuousLinearMap.id_apply]; rfl

/-- Group multiplication on `matEquiv` corresponds to matrix multiplication. -/
theorem matEquiv_mul (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (hMN : (M * N).det ≠ 0) :
    matEquiv (M * N) hMN = matEquiv M hM * matEquiv N hN := by
  apply DFunLike.ext; intro x; exact matLin_mul_apply M N x

/-- Determinant of the linear map underlying `matEquiv M hM ^ J` equals `M.det ^ J`. -/
theorem det_toLinearMap_matEquiv_zpow (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (J : ℤ) :
    LinearMap.det
        ((matEquiv M hM ^ J :
            EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearEquiv.toLinearMap) =
      M.det ^ J := by
  have hmul : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      LinearMap.det (e₁ * e₂).toLinearEquiv.toLinearMap =
        LinearMap.det e₁.toLinearEquiv.toLinearMap *
          LinearMap.det e₂.toLinearEquiv.toLinearMap := fun e₁ e₂ ↦ by
    change LinearMap.det (e₁.toLinearEquiv.toLinearMap.comp e₂.toLinearEquiv.toLinearMap) = _
    rw [LinearMap.det_comp]
  have hpow : ∀ (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (r : ℝ),
      LinearMap.det e.toLinearEquiv.toLinearMap = r → ∀ n : ℕ,
        LinearMap.det (e ^ n).toLinearEquiv.toLinearMap = r ^ n := fun e r hr n ↦ by
    induction n with
    | zero =>
      rw [pow_zero]
      change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = 1
      rw [LinearMap.det_id]
    | succ n ih => rw [pow_succ, hmul, ih, hr, pow_succ]
  have hMinv : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM
  cases J with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      hpow (matEquiv M hM) M.det (det_toLinearMap_matLin M) n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv : LinearMap.det (matEquiv M hM)⁻¹.toLinearEquiv.toLinearMap = (M.det)⁻¹ := by
      rw [matEquiv_inv M hM hMinv]
      change LinearMap.det (matLin M⁻¹).toLinearMap = _
      rw [det_toLinearMap_matLin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h := hpow (matEquiv M hM)⁻¹ (M.det)⁻¹ hinv (n + 1)
    rw [h, inv_pow, ← zpow_negSucc]

end EuclideanSpaceAPI

/-! ### 2. `L²(ℝ^d)` Space and Parseval Frame Characterizations -/

section L2AndParseval

/-- The complex Hilbert space `L²(ℝ^d; ℂ)` with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin d)`. -/
abbrev L2Space (d : ℕ) : Type :=
  MeasureTheory.Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume

/-- A family `v : ι → H` in a complex inner product space is a Parseval frame if and only if
`∑' i, ‖⟪f, v i⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2` for every `f : H`. -/
theorem isParsevalFrame_iff_tsum_norm_inner_sq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} :
    IsParsevalFrame ℂ v ↔
      ∀ f : H, Summable (fun i ↦ ‖⟪f, v i⟫_ℂ‖ ^ 2) ∧ (∑' i, ‖⟪f, v i⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [isParsevalFrame_iff, isHilbertFrame_iff]
  simp only [zero_lt_one, le_rfl, one_mul, true_and]
  refine forall_congr' fun f ↦ ?_
  have hnorm : (fun i ↦ ‖⟪v i, f⟫_ℂ‖ ^ 2) = fun i ↦ ‖⟪f, v i⟫_ℂ‖ ^ 2 := by
    ext i; rw [norm_inner_symm]
  rw [hnorm]
  exact ⟨fun ⟨hs, h1, h2⟩ ↦ ⟨hs, le_antisymm h2 h1⟩, fun ⟨hs, heq⟩ ↦ ⟨hs, heq.ge, heq.le⟩⟩

/-- A family `v : ι → H` in a complex Hilbert space is a Parseval frame if and only if every
`f : H` admits the unconditional reconstruction expansion `∑' i, ⟪v i, f⟫_ℂ • v i = f`. -/
theorem isParsevalFrame_iff_forall_hasSum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ι → H} :
    IsParsevalFrame ℂ v ↔ ∀ f : H, HasSum (fun i ↦ ⟪v i, f⟫_ℂ • v i) f := by
  constructor
  · intro hv
    have hf : IsHilbertFrame ℂ v 1 1 := isParsevalFrame_iff.mp hv
    have hframe_id : hf.isBesselFamily.frameCLM = ContinuousLinearMap.id ℂ H := by
      apply ContinuousLinearMap.coe_injective; rw [ContinuousLinearMap.coe_id]
      refine (ext_inner_map hf.isBesselFamily.frameCLM.toLinearMap LinearMap.id).mp fun x ↦ ?_
      change ⟪hf.isBesselFamily.frameCLM x, x⟫_ℂ = ⟪x, x⟫_ℂ
      rw [hf.isBesselFamily.inner_frameCLM_self, inner_self_eq_norm_sq_to_K]
      have htsum : (∑' i, ‖⟪v i, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
        simpa only [norm_inner_symm] using ((isParsevalFrame_iff_tsum_norm_inner_sq).mp hv x).2
      rw [htsum]; norm_cast
    have hdual_eq : hf.dualFamily = v := by
      funext i; rw [IsHilbertFrame.dualFamily_apply]
      have h1 : hf.frameEquiv (v i) = v i := by
        rw [IsHilbertFrame.frameEquiv_apply, hframe_id, ContinuousLinearMap.id_apply]
      exact hf.frameEquiv.symm_apply_eq.mpr h1.symm
    intro f; simpa only [hdual_eq] using hf.hasSum_dualFamily_inner f
  · intro hsum; rw [isParsevalFrame_iff_tsum_norm_inner_sq]; intro f
    have hre := Complex.reCLM.hasSum ((innerSL ℂ f).hasSum (hsum f))
    have hterm : (fun i ↦ Complex.reCLM (innerSL ℂ f (⟪v i, f⟫_ℂ • v i))) =
        fun i ↦ ‖⟪f, v i⟫_ℂ‖ ^ 2 := by
      funext i
      rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm f (v i), Complex.reCLM_apply]
      change (⟪v i, f⟫_ℂ * starRingEnd ℂ ⟪v i, f⟫_ℂ).re = ‖starRingEnd ℂ ⟪v i, f⟫_ℂ‖ ^ 2
      rw [Complex.mul_conj', Complex.norm_conj]; norm_cast
    have htarget : Complex.reCLM (innerSL ℂ f f) = ‖f‖ ^ 2 := by
      rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, Complex.reCLM_apply]; norm_cast
    rw [hterm, htarget] at hre; exact ⟨hre.summable, hre.tsum_eq⟩

end L2AndParseval

/-! ### 3. Translation, Matrix Dilation, and Parseval Frame Wavelets -/

section WeightedL2Operators

variable {d : ℕ}

private def l2WeightedLI (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℂ) (hqmp : QuasiMeasurePreserving T volume volume)
    (hmem : ∀ f : L2Space d, MemLp (fun t ↦ w t * f (T t)) 2 volume)
    (hnorm : ∀ f : L2Space d,
      eLpNorm (fun t ↦ w t * f (T t)) 2 volume = eLpNorm (⇑f) 2 volume) :
    L2Space d →ₗᵢ[ℂ] L2Space d where
  toFun f := (hmem f).toLp (fun t ↦ w t * f (T t))
  map_add' f g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(hmem (f + g)).coeFn_toLp,
      Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), (hmem f).coeFn_toLp,
      (hmem g).coeFn_toLp, hqmp.ae_eq_comp (Lp.coeFn_add f g)] with t ht1 ht2 ht3 ht4 ht5
    dsimp only [Function.comp_apply] at ht5
    rw [ht1, ht2, Pi.add_apply, ht3, ht4, ht5, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext_iff.mpr
    filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
      (hmem f).coeFn_toLp, hqmp.ae_eq_comp (Lp.coeFn_smul c f)] with t ht1 ht2 ht3 ht4
    dsimp only [Function.comp_apply] at ht4
    rw [RingHom.id_apply, ht1, ht2, Pi.smul_apply, ht3, ht4, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem f).coeFn_toLp, hnorm f]

private def l2WeightedLIE (T Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w winv : EuclideanSpace ℝ (Fin d) → ℂ)
    (hqmp : QuasiMeasurePreserving T volume volume)
    (hqmp_inv : QuasiMeasurePreserving Tinv volume volume)
    (hmem : ∀ f : L2Space d, MemLp (fun t ↦ w t * f (T t)) 2 volume)
    (hmem_inv : ∀ f : L2Space d, MemLp (fun t ↦ winv t * f (Tinv t)) 2 volume)
    (hnorm : ∀ f : L2Space d,
      eLpNorm (fun t ↦ w t * f (T t)) 2 volume = eLpNorm (⇑f) 2 volume)
    (hnorm_inv : ∀ f : L2Space d,
      eLpNorm (fun t ↦ winv t * f (Tinv t)) 2 volume = eLpNorm (⇑f) 2 volume)
    (hTTinv : ∀ t, T (Tinv t) = t) (hTinvT : ∀ t, Tinv (T t) = t)
    (hwwinv : ∀ t, winv t * w (Tinv t) = 1) (hwinvw : ∀ t, w t * winv (T t) = 1) :
    L2Space d ≃ₗᵢ[ℂ] L2Space d where
  toFun := l2WeightedLI T w hqmp hmem hnorm
  invFun := l2WeightedLI Tinv winv hqmp_inv hmem_inv hnorm_inv
  left_inv f := by
    apply Lp.ext_iff.mpr
    filter_upwards [(hmem_inv _).coeFn_toLp,
      hqmp_inv.ae_eq_comp ((hmem f).coeFn_toLp)] with t ht1 ht2
    dsimp only [l2WeightedLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply] at ht1 ht2 ⊢
    rw [ht1, ht2, ← mul_assoc, hwwinv, one_mul, hTTinv]
  right_inv f := by
    apply Lp.ext_iff.mpr
    filter_upwards [(hmem _).coeFn_toLp,
      hqmp.ae_eq_comp ((hmem_inv f).coeFn_toLp)] with t ht1 ht2
    dsimp only [l2WeightedLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply] at ht1 ht2 ⊢
    rw [ht1, ht2, ← mul_assoc, hwinvw, one_mul, hTinvT]
  map_add' := (l2WeightedLI T w hqmp hmem hnorm).map_add
  map_smul' := (l2WeightedLI T w hqmp hmem hnorm).map_smul
  norm_map' := (l2WeightedLI T w hqmp hmem hnorm).norm_map

private theorem coeFn_l2WeightedLIE (T Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w winv : EuclideanSpace ℝ (Fin d) → ℂ) (hqmp : QuasiMeasurePreserving T volume volume)
    (hqmp_inv : QuasiMeasurePreserving Tinv volume volume)
    (hmem : ∀ f : L2Space d, MemLp (fun t ↦ w t * f (T t)) 2 volume)
    (hmem_inv : ∀ f : L2Space d, MemLp (fun t ↦ winv t * f (Tinv t)) 2 volume)
    (hnorm : ∀ f : L2Space d,
      eLpNorm (fun t ↦ w t * f (T t)) 2 volume = eLpNorm (⇑f) 2 volume)
    (hnorm_inv : ∀ f : L2Space d,
      eLpNorm (fun t ↦ winv t * f (Tinv t)) 2 volume = eLpNorm (⇑f) 2 volume)
    (hTTinv : ∀ t, T (Tinv t) = t) (hTinvT : ∀ t, Tinv (T t) = t)
    (hwwinv : ∀ t, winv t * w (Tinv t) = 1) (hwinvw : ∀ t, w t * winv (T t) = 1)
    (f : L2Space d) :
    (⇑(l2WeightedLIE T Tinv w winv hqmp hqmp_inv hmem hmem_inv hnorm hnorm_inv hTTinv hTinvT
      hwwinv hwinvw f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun t ↦ w t * f (T t) :=
  (hmem f).coeFn_toLp

end WeightedL2Operators

section TranslationOperator

variable {d : ℕ}

private theorem memLp_translate (v : EuclideanSpace ℝ (Fin d)) (f : L2Space d) :
    MemLp (fun t ↦ (1 : ℂ) * f (t - v)) 2 volume := by
  have h := (Lp.memLp f).comp_measurePreserving
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) v)
  simpa only [one_mul, Function.comp_def] using h

private theorem eLpNorm_translate (v : EuclideanSpace ℝ (Fin d)) (f : L2Space d) :
    eLpNorm (fun t ↦ (1 : ℂ) * f (t - v)) 2 volume = eLpNorm (⇑f) 2 volume := by
  rw [show (fun t ↦ (1 : ℂ) * f (t - v)) = ⇑f ∘ (· - v) by ext t; simp,
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
      (measurePreserving_sub_right volume v)]

/-- Unitary translation operator `(T_v f)(t) = f(t - v)` on `L2Space d`. -/
def translateL2 (v : EuclideanSpace ℝ (Fin d)) : L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  l2WeightedLIE (· - v) (· - -v) (fun _ ↦ 1) (fun _ ↦ 1)
    (measurePreserving_sub_right volume v).quasiMeasurePreserving
    (measurePreserving_sub_right volume (-v)).quasiMeasurePreserving
    (memLp_translate v) (memLp_translate (-v)) (eLpNorm_translate v) (eLpNorm_translate (-v))
    (fun t ↦ by simp) (fun t ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Almost-everywhere evaluation `(translateL2 v f) t = f (t - v)`. -/
theorem coeFn_translateL2 (v : EuclideanSpace ℝ (Fin d)) (f : L2Space d) :
    (⇑(translateL2 v f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun t ↦ f (t - v) := by
  have h : (⇑(translateL2 v f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (1 : ℂ) * f (t - v) := (memLp_translate v f).coeFn_toLp
  filter_upwards [h] with t ht
  simpa only [one_mul] using ht

/-- `translateL2 0 = 1`. -/
@[simp] theorem translateL2_zero : translateL2 (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  apply LinearIsometryEquiv.ext; intro f; apply Lp.ext_iff.mpr
  filter_upwards [coeFn_translateL2 0 f] with t ht
  simpa only [sub_zero, LinearIsometryEquiv.coe_one, id_eq] using ht

/-- Composition law `translateL2 u * translateL2 v = translateL2 (u + v)`. -/
theorem translateL2_mul (u v : EuclideanSpace ℝ (Fin d)) :
    translateL2 u * translateL2 v = translateL2 (u + v) := by
  apply LinearIsometryEquiv.ext; intro f; apply Lp.ext_iff.mpr
  have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) u
  filter_upwards [coeFn_translateL2 u (translateL2 v f),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_translateL2 v f),
    coeFn_translateL2 (u + v) f] with t ht1 ht2 ht3
  dsimp only [Function.comp_apply, LinearIsometryEquiv.coe_mul] at ht2 ⊢
  rw [ht1, ht2, ht3, sub_sub]

/-- Pointwise addition law `translateL2 u (translateL2 v f) = translateL2 (u + v) f`. -/
theorem translateL2_add (u v : EuclideanSpace ℝ (Fin d)) (f : L2Space d) :
    translateL2 u (translateL2 v f) = translateL2 (u + v) f :=
  DFunLike.congr_fun (translateL2_mul u v) f

/-- Equivalence inverse `(translateL2 v).symm = translateL2 (-v)`. -/
@[simp] theorem translateL2_symm (v : EuclideanSpace ℝ (Fin d)) :
    (translateL2 v).symm = translateL2 (-v) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Group inverse `(translateL2 v)⁻¹ = translateL2 (-v)`. -/
@[simp] theorem translateL2_inv (v : EuclideanSpace ℝ (Fin d)) :
    (translateL2 v)⁻¹ = translateL2 (-v) :=
  translateL2_symm v

end TranslationOperator

section MatrixScaleAndDilation

variable {d : ℕ}

private theorem map_matEquiv_volume (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    Measure.map (matEquiv M hM) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal |(M.det)⁻¹| • volume := by
  have hdet : LinearMap.det
      (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    rw [det_toLinearMap_matLin]; exact hM
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hdet
  rwa [det_toLinearMap_matLin] at h

private theorem quasiMeasurePreserving_matLin (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    QuasiMeasurePreserving (matLin M) (volume : Measure (EuclideanSpace ℝ (Fin d))) volume := by
  refine Measure.ContinuousLinearMap.quasiMeasurePreserving volume (matLin M) ?_
  change LinearMap.det (matLin M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0
  rw [det_toLinearMap_matLin]; exact hM

private theorem eLpNorm_matrixScale_two {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : AEStronglyMeasurable g volume) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    eLpNorm (fun t ↦ (Real.sqrt |M.det| : ℂ) * g (matLin M t)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      eLpNorm g 2 volume := by
  have hcomp_meas : AEStronglyMeasurable (fun t ↦ g (matLin M t)) volume :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_matLin M hM)
  have hcomp : eLpNorm (fun t ↦ g (matLin M t)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (Real.sqrt |M.det|⁻¹) * eLpNorm g 2 volume := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcomp_meas,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg, eLpNorm', eLpNorm']
    simp only [ENNReal.toReal_ofNat]
    have hmap_eq := map_matEquiv_volume M hM
    have hmap : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ^ (2 : ℝ)
          ∂(Measure.map (matEquiv M hM) volume) =
        ∫⁻ t : EuclideanSpace ℝ (Fin d), ‖g (matLin M t)‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_map' ?_ (matEquiv M hM).continuous.measurable.aemeasurable
      exact (hg.eNorm.pow_const (2 : ℝ)).mono_ac
        (by rw [hmap_eq]; exact Measure.smul_absolutelyContinuous)
    have hlint : ∫⁻ t : EuclideanSpace ℝ (Fin d), ‖g (matLin M t)‖ₑ ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal |(M.det)⁻¹| *
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [← hmap, hmap_eq, lintegral_smul_measure, smul_eq_mul]
    rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity), abs_inv, Real.sqrt_eq_rpow]
  have hscale : (fun t ↦ (Real.sqrt |M.det| : ℂ) * g (matLin M t)) =
      (Real.sqrt |M.det| : ℂ) • (fun t ↦ g (matLin M t)) := rfl
  rw [hscale, eLpNorm_const_smul, hcomp, ← mul_assoc]
  have hspos : 0 < Real.sqrt |M.det| := Real.sqrt_pos.mpr (abs_pos.mpr hM)
  have hen : ‖(Real.sqrt |M.det| : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt |M.det|) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hspos.le]
  rw [hen, ← ENNReal.ofReal_mul hspos.le, Real.sqrt_inv, mul_inv_cancel₀ hspos.ne',
    ENNReal.ofReal_one, one_mul]

/-- Scaling by `√|M.det|` composed with `matLin M` preserves `MemLp · 2 volume`. -/
theorem memLp_matrixScale {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    MemLp (fun t ↦ (Real.sqrt |M.det| : ℂ) * g (matLin M t)) 2 volume := by
  rw [memLp_iff, eLpNorm_matrixScale_two hg.aestronglyMeasurable M hM]; exact hg.eLpNorm_lt_top

private lemma det_inv_ne_zero {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) : M⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM

private lemma sqrt_abs_det_mul_inv {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    (Real.sqrt |M⁻¹.det| : ℂ) * (Real.sqrt |M.det| : ℂ) = 1 := by
  have hdet : M⁻¹.det = (M.det)⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [← Complex.ofReal_mul, hdet, abs_inv, Real.sqrt_inv,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr hM)).ne', Complex.ofReal_one]

/-- Unitary matrix scaling operator `(U_M f)(t) = √|det M| * f(M t)` on `L2Space d` for an
invertible real `d × d` matrix `M`. -/
def matrixScaleL2 (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  let hMinv := det_inv_ne_zero hM
  let hunit := isUnit_iff_ne_zero.mpr hM
  l2WeightedLIE (matLin M) (matLin M⁻¹)
    (fun _ ↦ (Real.sqrt |M.det| : ℂ)) (fun _ ↦ (Real.sqrt |M⁻¹.det| : ℂ))
    (quasiMeasurePreserving_matLin M hM) (quasiMeasurePreserving_matLin M⁻¹ hMinv)
    (fun f ↦ memLp_matrixScale (Lp.memLp f) M hM)
    (fun f ↦ memLp_matrixScale (Lp.memLp f) M⁻¹ hMinv)
    (fun f ↦ eLpNorm_matrixScale_two (Lp.aestronglyMeasurable f) M hM)
    (fun f ↦ eLpNorm_matrixScale_two (Lp.aestronglyMeasurable f) M⁻¹ hMinv)
    (fun t ↦ by
      rw [← matLin_mul_apply, Matrix.mul_nonsing_inv M hunit, matLin_one,
        ContinuousLinearMap.id_apply])
    (fun t ↦ by
      rw [← matLin_mul_apply, Matrix.nonsing_inv_mul M hunit, matLin_one,
        ContinuousLinearMap.id_apply])
    (fun _ ↦ sqrt_abs_det_mul_inv hM)
    (fun _ ↦ by rw [mul_comm]; exact sqrt_abs_det_mul_inv hM)

/-- Almost-everywhere evaluation `(matrixScaleL2 M hM f) t = √|M.det| * f (matLin M t)`. -/
theorem coeFn_matrixScaleL2 (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (f : L2Space d) :
    (⇑(matrixScaleL2 M hM f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt |M.det| : ℂ) * f (matLin M t) := by
  unfold matrixScaleL2
  exact coeFn_l2WeightedLIE _ _ _ _ _ _ _ _ _ _ _ _ _ _ f

/-- `matrixScaleL2 1 = 1`. -/
@[simp] theorem matrixScaleL2_one (h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp) :
    matrixScaleL2 (1 : Matrix (Fin d) (Fin d) ℝ) h1 = 1 := by
  apply LinearIsometryEquiv.ext; intro f; apply Lp.ext_iff.mpr
  filter_upwards [coeFn_matrixScaleL2 1 h1 f] with t ht
  simpa only [Matrix.det_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul, matLin_one,
    ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_one, id_eq] using ht

/-- Contravariant composition:
`matrixScaleL2 (M * N) _ = matrixScaleL2 N hN * matrixScaleL2 M hM`. -/
theorem matrixScaleL2_mul (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (hMN : (M * N).det ≠ 0) :
    matrixScaleL2 (M * N) hMN = matrixScaleL2 N hN * matrixScaleL2 M hM := by
  apply LinearIsometryEquiv.ext; intro f; apply Lp.ext_iff.mpr
  have hqmp := quasiMeasurePreserving_matLin N hN
  filter_upwards [coeFn_matrixScaleL2 (M * N) hMN f,
    coeFn_matrixScaleL2 N hN (matrixScaleL2 M hM f),
    hqmp.ae_eq_comp (coeFn_matrixScaleL2 M hM f)] with t ht1 ht2 ht3
  dsimp only [Function.comp_apply, LinearIsometryEquiv.coe_mul] at ht3 ⊢
  rw [ht1, ht2, ht3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (abs_nonneg _),
    ← abs_mul, mul_comm N.det M.det, ← Matrix.det_mul, ← matLin_mul_apply]

/-- Pointwise contravariant composition
`matrixScaleL2 (M * N) _ f = matrixScaleL2 N hN (matrixScaleL2 M hM f)`. -/
theorem matrixScaleL2_mul_apply (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (hN : N.det ≠ 0) (hMN : (M * N).det ≠ 0) (f : L2Space d) :
    matrixScaleL2 (M * N) hMN f = matrixScaleL2 N hN (matrixScaleL2 M hM f) :=
  DFunLike.congr_fun (matrixScaleL2_mul M N hM hN hMN) f

/-- Equivalence inverse `(matrixScaleL2 M hM).symm = matrixScaleL2 M⁻¹ hMinv`. -/
theorem matrixScaleL2_symm (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (hMinv : M⁻¹.det ≠ 0) :
    (matrixScaleL2 M hM).symm = matrixScaleL2 M⁻¹ hMinv :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Group inverse `(matrixScaleL2 M hM)⁻¹ = matrixScaleL2 M⁻¹ hMinv`. -/
theorem matrixScaleL2_inv (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (hMinv : M⁻¹.det ≠ 0) :
    (matrixScaleL2 M hM)⁻¹ = matrixScaleL2 M⁻¹ hMinv :=
  matrixScaleL2_symm M hM hMinv

/-- Hilbert adjoint of `matrixScaleL2 M hM` is its inverse. -/
theorem adjoint_matrixScaleL2 (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    (matrixScaleL2 M hM).toLinearIsometry.toContinuousLinearMap.adjoint =
      (matrixScaleL2 M hM).symm.toLinearIsometry.toContinuousLinearMap :=
  (matrixScaleL2 M hM).adjoint_eq_symm

/-- Pointwise `zpow` evaluation of `matrixScaleL2 M hM`. -/
theorem coeFn_matrixScaleL2_zpow (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (J : ℤ)
    (f : L2Space d) :
    (⇑((matrixScaleL2 M hM ^ J) f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt (|M.det| ^ J) : ℂ) * f ((matEquiv M hM ^ J) t) := by
  have hpow : ∀ (N : Matrix (Fin d) (Fin d) ℝ) (hN : N.det ≠ 0) (n : ℕ) (g : L2Space d),
      (⇑((matrixScaleL2 N hN ^ n) g) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun t ↦ (Real.sqrt (|N.det| ^ n) : ℂ) * g ((matEquiv N hN ^ n) t) := by
    intro N hN n g
    induction n with
    | zero =>
      filter_upwards with t
      simp only [pow_zero, LinearIsometryEquiv.coe_one, id_eq, Real.sqrt_one,
        Complex.ofReal_one, one_mul]
      rfl
    | succ n ih =>
      have hqmp := quasiMeasurePreserving_matLin N hN
      filter_upwards [coeFn_matrixScaleL2 N hN ((matrixScaleL2 N hN ^ n) g),
        hqmp.ae_eq_comp ih] with t ht1 ht2
      dsimp only [Function.comp_apply] at ht2
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ht1, ht2, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.sqrt_mul (abs_nonneg _), ← pow_succ',
        pow_succ (matEquiv N hN) n]
      rfl
  cases J with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow M hM n f
  | negSucc n =>
    have hMinv := det_inv_ne_zero hM
    rw [zpow_negSucc, ← inv_pow, matrixScaleL2_inv M hM hMinv]
    have hdet_inv : M⁻¹.det = (M.det)⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have heq : matEquiv M⁻¹ hMinv ^ (n + 1) = (matEquiv M hM) ^ Int.negSucc n := by
      rw [zpow_negSucc, ← inv_pow, matEquiv_inv M hM hMinv]
    filter_upwards [hpow M⁻¹ hMinv (n + 1) f] with t ht
    rw [ht, hdet_inv, abs_inv, inv_pow, ← zpow_negSucc, heq]

/-- Unitary dilation operator `D_A` on `L2Space d` associated with an integral `d × d` matrix `A`
(totalized to `1` when `det A = 0`). -/
@[expose]
def dilateIntL2 (A : Matrix (Fin d) (Fin d) ℤ) : L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  if h : (A.map (Int.castRingHom ℝ)).det ≠ 0 then
    matrixScaleL2 (A.map (Int.castRingHom ℝ)) h
  else
    1

/-- Definitional unfolding of `Papers.arxiv_1608_00208.dilateIntL2`. -/
theorem dilateIntL2_def (A : Matrix (Fin d) (Fin d) ℤ) :
    dilateIntL2 A =
      if h : (A.map (Int.castRingHom ℝ)).det ≠ 0 then
        matrixScaleL2 (A.map (Int.castRingHom ℝ)) h
      else
        1 := rfl

/-- Identification `dilateIntL2 A = matrixScaleL2 (A.map (Int.castRingHom ℝ)) _` when
`A.det ≠ 0`. -/
theorem dilateIntL2_eq_matrixScaleL2 {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0) :
    dilateIntL2 A =
      matrixScaleL2 (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA) := by
  rw [dilateIntL2_def]
  split_ifs with h
  · rfl
  · exact (h (det_map_intCast_ne_zero.mpr hA)).elim

/-- Almost-everywhere evaluation `(dilateIntL2 A f) t = √|(A.det : ℝ)| * f (matLin (A.map ℝ) t)`. -/
theorem coeFn_dilateIntL2 {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0) (f : L2Space d) :
    (⇑(dilateIntL2 A f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt |(A.det : ℝ)| : ℂ) * f (matLin (A.map (Int.castRingHom ℝ)) t) := by
  rw [dilateIntL2_eq_matrixScaleL2 hA]
  have hdet : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) := by
    have h := RingHom.map_det (Int.castRingHom ℝ) A; rw [RingHom.mapMatrix_apply] at h; exact h.symm
  simpa only [hdet] using
    coeFn_matrixScaleL2 (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA) f

/-- Almost-everywhere evaluation of `(dilateIntL2 A ^ J) f` for `J : ℤ` and `A.det ≠ 0`. -/
theorem coeFn_dilateIntL2_zpow {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0) (J : ℤ)
    (f : L2Space d) :
    (⇑((dilateIntL2 A ^ J) f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt (|(A.det : ℝ)| ^ J) : ℂ) *
        f ((matEquiv (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA) ^ J) t) := by
  rw [dilateIntL2_eq_matrixScaleL2 hA]
  have hdet : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) := by
    have h := RingHom.map_det (Int.castRingHom ℝ) A; rw [RingHom.mapMatrix_apply] at h; exact h.symm
  simpa only [hdet] using
    coeFn_matrixScaleL2_zpow (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA) J f

/-- Specialization of `coeFn_dilateIntL2_zpow` when `A.det.natAbs = 2`. -/
theorem coeFn_dilateIntL2_zpow_natAbs_two {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det.natAbs = 2)
    (J : ℤ) (f : L2Space d) :
    (⇑((dilateIntL2 A ^ J) f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt ((2 : ℝ) ^ J) : ℂ) *
        f ((matEquiv (A.map (Int.castRingHom ℝ))
          (det_map_intCast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by omega))) ^ J) t) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have habs : |(A.det : ℝ)| = (2 : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hA]; norm_num
  simpa only [habs] using coeFn_dilateIntL2_zpow hAne J f

/-- Specialization of `coeFn_dilateIntL2` when `S.det.natAbs = 1`. -/
theorem coeFn_dilateIntL2_of_natAbs_det_eq_one {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) (f : L2Space d) :
    (⇑(dilateIntL2 S f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ f (matLin (S.map (Int.castRingHom ℝ)) t) := by
  have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have habs : |(S.det : ℝ)| = 1 := by rw [← Int.cast_abs, Int.abs_eq_natAbs, hS]; norm_num
  simpa only [habs, Real.sqrt_one, Complex.ofReal_one, one_mul] using coeFn_dilateIntL2 hSne f

/-- Specialization of `coeFn_dilateIntL2_zpow` when `S.det.natAbs = 1`. -/
theorem coeFn_dilateIntL2_zpow_of_natAbs_det_eq_one {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) (J : ℤ) (f : L2Space d) :
    (⇑((dilateIntL2 S ^ J) f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ f ((matEquiv (S.map (Int.castRingHom ℝ))
        (det_map_intCast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by omega))) ^ J) t) := by
  have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have habs : |(S.det : ℝ)| = 1 := by rw [← Int.cast_abs, Int.abs_eq_natAbs, hS]; norm_num
  simpa only [habs, one_zpow, Real.sqrt_one, Complex.ofReal_one, one_mul] using
    coeFn_dilateIntL2_zpow hSne J f

/-- `dilateIntL2 1 = 1`. -/
@[simp] theorem dilateIntL2_one : dilateIntL2 (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  rw [dilateIntL2_eq_matrixScaleL2 (by simp)]
  simp only [Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), matrixScaleL2_one]

end MatrixScaleAndDilation

section WaveletDefs

variable {d : ℕ}

/-- The affine wavelet family `{D_A ^ n T_ℓ ψ | (n, ℓ) ∈ ℤ × ℤ^d}` in `L2Space d`. -/
@[expose]
def waveletSystem (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d)
    (p : ℤ × (Fin d → ℤ)) : L2Space d :=
  (dilateIntL2 A ^ p.1) (translateL2 (intVec p.2) ψ)

/-- Definitional equation for `Papers.arxiv_1608_00208.waveletSystem`. -/
theorem waveletSystem_def (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d)
    (p : ℤ × (Fin d → ℤ)) :
    waveletSystem A ψ p = (dilateIntL2 A ^ p.1) (translateL2 (intVec p.2) ψ) := rfl

/-- Evaluation formula for `Papers.arxiv_1608_00208.waveletSystem`. -/
@[simp, grind =]
theorem waveletSystem_apply (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d)
    (n : ℤ) (l : Fin d → ℤ) :
    waveletSystem A ψ (n, l) = (dilateIntL2 A ^ n) (translateL2 (intVec l) ψ) := rfl

/-- A function `ψ : L2Space d` is a Parseval's frame wavelet associated with `A` if `A` is
expansive with `|det A| = 2` and `{D_A ^ n T_ℓ ψ}` is a Parseval frame for `L2Space d`. -/
@[expose]
def IsParsevalFrameWavelet (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d) : Prop :=
  (A.map (Int.castRingHom ℝ)).IsExpansive ∧ A.det.natAbs = 2 ∧
    IsParsevalFrame ℂ (waveletSystem A ψ)

/-- Definitional equation for `Papers.arxiv_1608_00208.IsParsevalFrameWavelet`. -/
theorem isParsevalFrameWavelet_def (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d) :
    IsParsevalFrameWavelet A ψ =
      ((A.map (Int.castRingHom ℝ)).IsExpansive ∧ A.det.natAbs = 2 ∧
        IsParsevalFrame ℂ (waveletSystem A ψ)) := rfl

/-- Characterization of `Papers.arxiv_1608_00208.IsParsevalFrameWavelet`. -/
@[simp, grind =]
theorem isParsevalFrameWavelet_iff (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d) :
    IsParsevalFrameWavelet A ψ ↔
      (A.map (Int.castRingHom ℝ)).IsExpansive ∧ A.det.natAbs = 2 ∧
        IsParsevalFrame ℂ (waveletSystem A ψ) := Iff.rfl

/-- Norm-squared Parseval frame characterization of `IsParsevalFrameWavelet`. -/
theorem isParsevalFrameWavelet_iff_tsum (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d) :
    IsParsevalFrameWavelet A ψ ↔
      (A.map (Int.castRingHom ℝ)).IsExpansive ∧ A.det.natAbs = 2 ∧
        ∀ f : L2Space d,
          Summable (fun p : ℤ × (Fin d → ℤ) ↦ ‖⟪f, waveletSystem A ψ p⟫_ℂ‖ ^ 2) ∧
            (∑' p : ℤ × (Fin d → ℤ), ‖⟪f, waveletSystem A ψ p⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [isParsevalFrameWavelet_iff, isParsevalFrame_iff_tsum_norm_inner_sq]

/-- Unconditional `HasSum` reconstruction characterization of `IsParsevalFrameWavelet`. -/
theorem isParsevalFrameWavelet_iff_hasSum (A : Matrix (Fin d) (Fin d) ℤ) (ψ : L2Space d) :
    IsParsevalFrameWavelet A ψ ↔
      (A.map (Int.castRingHom ℝ)).IsExpansive ∧ A.det.natAbs = 2 ∧
        ∀ f : L2Space d, HasSum
          (fun p : ℤ × (Fin d → ℤ) ↦ ⟪waveletSystem A ψ p, f⟫_ℂ • waveletSystem A ψ p) f := by
  rw [isParsevalFrameWavelet_iff, isParsevalFrame_iff_forall_hasSum]

end WaveletDefs

/-! ### 4. Unitary Fourier-Plancherel Transform, Conjugation, and Lemma 5.1 Identities -/

section FourierConjugation

variable {d : ℕ}

/-- The unitary Bochner-Plancherel Fourier transform `𝓕 : L2Space d ≃ₗᵢ[ℂ] L2Space d`. -/
@[expose]
def fourierL2 (d : ℕ) : L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ

/-- Definitional equation for `Papers.arxiv_1608_00208.fourierL2`. -/
theorem fourierL2_def (d : ℕ) :
    fourierL2 d = Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ := rfl

/-- Fourier conjugation `V̂ := 𝓕 ∘ V ∘ 𝓕⁻¹` of a unitary operator `V` on `L2Space d`. -/
@[expose]
def fourierConj (V : L2Space d ≃ₗᵢ[ℂ] L2Space d) : L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  fourierL2 d * V * (fourierL2 d)⁻¹

/-- Definitional equation for `Papers.arxiv_1608_00208.fourierConj`. -/
theorem fourierConj_def (V : L2Space d ≃ₗᵢ[ℂ] L2Space d) :
    fourierConj V = fourierL2 d * V * (fourierL2 d)⁻¹ := rfl

/-- Pointwise evaluation `fourierConj V g = fourierL2 d (V ((fourierL2 d).symm g))`. -/
@[simp, grind =]
theorem fourierConj_apply (V : L2Space d ≃ₗᵢ[ℂ] L2Space d) (g : L2Space d) :
    fourierConj V g = fourierL2 d (V ((fourierL2 d).symm g)) := rfl

/-- `fourierConj 1 = 1`. -/
@[simp] theorem fourierConj_one : fourierConj (1 : L2Space d ≃ₗᵢ[ℂ] L2Space d) = 1 := by
  simp [fourierConj_def]

/-- `fourierConj` preserves operator multiplication. -/
@[simp] theorem fourierConj_mul (U V : L2Space d ≃ₗᵢ[ℂ] L2Space d) :
    fourierConj (U * V) = fourierConj U * fourierConj V := by
  simp only [fourierConj_def, mul_assoc]
  rw [← mul_assoc (fourierL2 d)⁻¹ (fourierL2 d), inv_mul_cancel, one_mul]

/-- `fourierConj` preserves inverses. -/
@[simp] theorem fourierConj_inv (V : L2Space d ≃ₗᵢ[ℂ] L2Space d) :
    fourierConj V⁻¹ = (fourierConj V)⁻¹ := by
  simp [fourierConj_def, mul_assoc]

/-- `fourierConj` preserves integer powers. -/
@[simp] theorem fourierConj_zpow (V : L2Space d ≃ₗᵢ[ℂ] L2Space d) (J : ℤ) :
    fourierConj (V ^ J) = fourierConj V ^ J := by
  let φ : (L2Space d ≃ₗᵢ[ℂ] L2Space d) →* (L2Space d ≃ₗᵢ[ℂ] L2Space d) :=
    { toFun := fourierConj
      map_one' := fourierConj_one
      map_mul' := fourierConj_mul }
  exact φ.map_zpow V J

private theorem eLpNorm_modulateNeg_two {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : AEStronglyMeasurable g volume) (l : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun s ↦ Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) * g s) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      eLpNorm g 2 volume := by
  have hnorm : (fun s ↦ ‖Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) * g s‖) = fun s ↦ ‖g s‖ := by
    ext s
    have h1 : ‖Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(⟪s, l⟫_ℝ : ℂ) * Complex.I = ((-⟪s, l⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h1, one_mul]
  have hm : AEStronglyMeasurable
      (fun s ↦ Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) * g s) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg
  rw [← eLpNorm_norm, hnorm, eLpNorm_norm] <;> first | exact hg | exact hm

private theorem memLp_modulateNeg (l : EuclideanSpace ℝ (Fin d)) (g : L2Space d) :
    MemLp (fun s ↦ Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) * g s) 2 volume := by
  rw [memLp_iff, eLpNorm_modulateNeg_two (Lp.aestronglyMeasurable g) l]
  exact (Lp.memLp g).eLpNorm_lt_top

/-- Unitary modulation operator `(M_{e^{-i ⟪s, ℓ⟫}} g)(s) = exp(-i ⟪s, ℓ⟫) * g(s)` on
`L2Space d`. -/
def modulateNegL2 (l : EuclideanSpace ℝ (Fin d)) : L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  l2WeightedLIE id id
    (fun s ↦ Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I))
    (fun s ↦ Complex.exp (-(⟪s, -l⟫_ℝ : ℂ) * Complex.I))
    (QuasiMeasurePreserving.id volume) (QuasiMeasurePreserving.id volume)
    (memLp_modulateNeg l) (memLp_modulateNeg (-l))
    (fun g ↦ eLpNorm_modulateNeg_two (Lp.aestronglyMeasurable g) l)
    (fun g ↦ eLpNorm_modulateNeg_two (Lp.aestronglyMeasurable g) (-l))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun s ↦ by rw [← Complex.exp_add]; simp [inner_neg_right])
    (fun s ↦ by rw [← Complex.exp_add]; simp [inner_neg_right])

/-- Almost-everywhere evaluation of `modulateNegL2 l g`. -/
theorem coeFn_modulateNegL2 (l : EuclideanSpace ℝ (Fin d)) (g : L2Space d) :
    (⇑(modulateNegL2 l g) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun s ↦ Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) * g s := by
  unfold modulateNegL2
  exact coeFn_l2WeightedLIE _ _ _ _ _ _ _ _ _ _ _ _ _ _ g

/-- `modulateNegL2 0 = 1`. -/
@[simp] theorem modulateNegL2_zero : modulateNegL2 (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  apply LinearIsometryEquiv.ext; intro g; apply Lp.ext_iff.mpr
  filter_upwards [coeFn_modulateNegL2 0 g] with s hs
  simpa only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    one_mul, LinearIsometryEquiv.coe_one, id_eq] using hs

/-- Multiplication law `modulateNegL2 u * modulateNegL2 v = modulateNegL2 (u + v)`. -/
theorem modulateNegL2_mul (u v : EuclideanSpace ℝ (Fin d)) :
    modulateNegL2 u * modulateNegL2 v = modulateNegL2 (u + v) := by
  apply LinearIsometryEquiv.ext; intro g; apply Lp.ext_iff.mpr
  filter_upwards [coeFn_modulateNegL2 u (modulateNegL2 v g), coeFn_modulateNegL2 v g,
    coeFn_modulateNegL2 (u + v) g] with s hs1 hs2 hs3
  rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hs1, hs2, hs3, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; rw [inner_add_right]; push_cast; ring

/-- Equivalence inverse `(modulateNegL2 l).symm = modulateNegL2 (-l)`. -/
@[simp] theorem modulateNegL2_symm (l : EuclideanSpace ℝ (Fin d)) :
    (modulateNegL2 l).symm = modulateNegL2 (-l) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Group inverse `(modulateNegL2 l)⁻¹ = modulateNegL2 (-l)`. -/
@[simp] theorem modulateNegL2_inv (l : EuclideanSpace ℝ (Fin d)) :
    (modulateNegL2 l)⁻¹ = modulateNegL2 (-l) :=
  modulateNegL2_symm l

end FourierConjugation

section Lemma51

variable {d : ℕ}

private theorem isUnit_det_of_natAbs_eq_one {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) : IsUnit S.det :=
  Int.isUnit_iff_natAbs_eq.mpr hS

private theorem map_intCast_inv_of_natAbs_eq_one {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : S.det.natAbs = 1) :
    (S⁻¹).map (Int.castRingHom ℝ) = (S.map (Int.castRingHom ℝ))⁻¹ := by
  have hunit := isUnit_det_of_natAbs_eq_one hS
  have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hunitR : IsUnit (S.map (Int.castRingHom ℝ)).det :=
    isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero.mpr hSne)
  calc (S⁻¹).map (Int.castRingHom ℝ)
      = (S⁻¹).map (Int.castRingHom ℝ) *
          ((S.map (Int.castRingHom ℝ)) * (S.map (Int.castRingHom ℝ))⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hunitR, Matrix.mul_one]
    _ = ((S⁻¹).map (Int.castRingHom ℝ) * S.map (Int.castRingHom ℝ)) *
          (S.map (Int.castRingHom ℝ))⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (S.map (Int.castRingHom ℝ))⁻¹ := by
        rw [← Matrix.map_mul, Matrix.nonsing_inv_mul S hunit,
          Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mul]

/-- Conjugation identity `U_S T_ℓ U_S⁻¹ = T_{S⁻¹ ℓ}` for an invertible integer matrix `S` with
`|det S| = 1`. -/
theorem conj_translateL2 {S : Matrix (Fin d) (Fin d) ℤ} (hS : S.det.natAbs = 1)
    (l : EuclideanSpace ℝ (Fin d)) :
    dilateIntL2 S * translateL2 l * (dilateIntL2 S)⁻¹ =
      translateL2 (matLin ((S.map (Int.castRingHom ℝ))⁻¹) l) := by
  have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hSℝ := det_map_intCast_ne_zero.mpr hSne
  have hSℝ_inv := det_inv_ne_zero hSℝ
  apply LinearIsometryEquiv.ext; intro f; apply Lp.ext_iff.mpr
  have hqmpS := quasiMeasurePreserving_matLin (S.map (Int.castRingHom ℝ)) hSℝ
  have hmpT := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) l
  have hinv_eq : (dilateIntL2 S)⁻¹ = matrixScaleL2 (S.map (Int.castRingHom ℝ))⁻¹ hSℝ_inv := by
    rw [dilateIntL2_eq_matrixScaleL2 hSne, matrixScaleL2_inv _ hSℝ hSℝ_inv]
  have h2 := hqmpS.ae_eq_comp (coeFn_translateL2 l ((dilateIntL2 S)⁻¹ f))
  rw [hinv_eq] at h2
  have hdet_inv : |(S.map (Int.castRingHom ℝ))⁻¹.det| = 1 := by
    have habs : |(S.det : ℝ)| = 1 := by rw [← Int.cast_abs, Int.abs_eq_natAbs, hS]; norm_num
    have hdetS : (S.map (Int.castRingHom ℝ)).det = (S.det : ℝ) := by
      have h := RingHom.map_det (Int.castRingHom ℝ) S
      rw [RingHom.mapMatrix_apply] at h; exact h.symm
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hdetS, habs, inv_one]
  filter_upwards [coeFn_dilateIntL2_of_natAbs_det_eq_one hS (translateL2 l ((dilateIntL2 S)⁻¹ f)),
    h2, (hmpT.quasiMeasurePreserving.comp hqmpS).ae_eq_comp
      (coeFn_matrixScaleL2 (S.map (Int.castRingHom ℝ))⁻¹ hSℝ_inv f),
    coeFn_translateL2 (matLin ((S.map (Int.castRingHom ℝ))⁻¹) l) f] with t ht1 ht2 ht3 ht4
  dsimp only [Function.comp_apply, LinearIsometryEquiv.coe_mul] at ht2 ht3 ⊢
  rw [ht1, hinv_eq, ht2, ht3, ht4, hdet_inv, Real.sqrt_one, Complex.ofReal_one,
    one_mul, map_sub, ← matLin_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSℝ),
    matLin_one, ContinuousLinearMap.id_apply]

/-- Specialization of `conj_translateL2` to integer lattice translations `intVec n`. -/
theorem conj_translateL2_intVec {S : Matrix (Fin d) (Fin d) ℤ} (hS : S.det.natAbs = 1)
    (n : Fin d → ℤ) :
    dilateIntL2 S * translateL2 (intVec n) * (dilateIntL2 S)⁻¹ =
      translateL2 (intVec (S⁻¹ *ᵥ n)) := by
  rw [conj_translateL2 hS (intVec n), ← map_intCast_inv_of_natAbs_eq_one hS, matLin_map_intVec]

/-- Conjugation identity `U_S D_A ^ J U_S⁻¹ = D_B ^ J` for `B = S⁻¹ * A * S` with `|det S| = 1`
and `det A ≠ 0`. -/
theorem conj_dilateIntL2_zpow {A S B : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    (hS : S.det.natAbs = 1) (hB : B = S⁻¹ * A * S) (J : ℤ) :
    dilateIntL2 S * (dilateIntL2 A ^ J) * (dilateIntL2 S)⁻¹ = dilateIntL2 B ^ J := by
  have h1 : dilateIntL2 S * dilateIntL2 A * (dilateIntL2 S)⁻¹ = dilateIntL2 B := by
    have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hunitS := isUnit_det_of_natAbs_eq_one hS
    have hSinv_ne : S⁻¹.det ≠ 0 :=
      left_ne_zero_of_mul_eq_one (Matrix.det_nonsing_inv_mul_det S hunitS)
    have hBne : B.det ≠ 0 := by
      rw [hB, Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hSinv_ne hA) hSne
    have hAℝ := det_map_intCast_ne_zero.mpr hA
    have hSℝ := det_map_intCast_ne_zero.mpr hSne
    have hSinvℝ : (S.map (Int.castRingHom ℝ))⁻¹.det ≠ 0 := by
      rw [← map_intCast_inv_of_natAbs_eq_one hS]; exact det_map_intCast_ne_zero.mpr hSinv_ne
    have hBℝ := det_map_intCast_ne_zero.mpr hBne
    have hASℝ : (A.map (Int.castRingHom ℝ) * S.map (Int.castRingHom ℝ)).det ≠ 0 := by
      rw [← Matrix.map_mul]; exact det_map_intCast_ne_zero.mpr (by rw [Matrix.det_mul]; positivity)
    have hSASℝ : ((S.map (Int.castRingHom ℝ))⁻¹ *
        (A.map (Int.castRingHom ℝ) * S.map (Int.castRingHom ℝ))).det ≠ 0 := by
      rw [← map_intCast_inv_of_natAbs_eq_one hS, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.mul_assoc, ← hB]
      exact hBℝ
    rw [dilateIntL2_eq_matrixScaleL2 hSne, dilateIntL2_eq_matrixScaleL2 hA,
      dilateIntL2_eq_matrixScaleL2 hBne, matrixScaleL2_inv _ hSℝ hSinvℝ,
      ← matrixScaleL2_mul (A.map (Int.castRingHom ℝ)) (S.map (Int.castRingHom ℝ)) hAℝ hSℝ hASℝ,
      ← matrixScaleL2_mul ((S.map (Int.castRingHom ℝ))⁻¹) _ hSinvℝ hASℝ hSASℝ]
    congr 1
    rw [hB, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, map_intCast_inv_of_natAbs_eq_one hS]
  let φ : (L2Space d ≃ₗᵢ[ℂ] L2Space d) →* (L2Space d ≃ₗᵢ[ℂ] L2Space d) :=
    { toFun := fun x ↦ dilateIntL2 S * x * (dilateIntL2 S)⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [mul_assoc]; rw [← mul_assoc (dilateIntL2 S)⁻¹ (dilateIntL2 S), inv_mul_cancel,
          one_mul] }
  change φ (dilateIntL2 A ^ J) = dilateIntL2 B ^ J
  rw [φ.map_zpow, show φ (dilateIntL2 A) = dilateIntL2 B from h1]

/-- Intertwining identity `T_ℓ D_A = D_A T_{A ℓ}` for `det A ≠ 0`. -/
theorem translateL2_mul_dilateIntL2 {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    (l : EuclideanSpace ℝ (Fin d)) :
    translateL2 l * dilateIntL2 A =
      dilateIntL2 A * translateL2 (matLin (A.map (Int.castRingHom ℝ)) l) := by
  apply LinearIsometryEquiv.ext; intro f; apply Lp.ext_iff.mpr
  have hmpT := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) l
  have hqmpA := quasiMeasurePreserving_matLin (A.map (Int.castRingHom ℝ))
    (det_map_intCast_ne_zero.mpr hA)
  filter_upwards [coeFn_translateL2 l (dilateIntL2 A f),
    hmpT.quasiMeasurePreserving.ae_eq_comp (coeFn_dilateIntL2 hA f),
    coeFn_dilateIntL2 hA (translateL2 (matLin (A.map (Int.castRingHom ℝ)) l) f),
    hqmpA.ae_eq_comp (coeFn_translateL2 (matLin (A.map (Int.castRingHom ℝ)) l) f)]
    with t ht1 ht2 ht3 ht4
  dsimp only [Function.comp_apply, LinearIsometryEquiv.coe_mul] at ht2 ht4 ⊢
  rw [ht1, ht2, ht3, ht4, map_sub]

/-- Specialization of `translateL2_mul_dilateIntL2` to integer lattice translations `intVec n`. -/
theorem translateL2_intVec_mul_dilateIntL2 {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    (n : Fin d → ℤ) :
    translateL2 (intVec n) * dilateIntL2 A = dilateIntL2 A * translateL2 (intVec (A *ᵥ n)) := by
  rw [translateL2_mul_dilateIntL2 hA, matLin_map_intVec]

/-- Fourier transform of translation: `𝓕 (T_ℓ f) = M_{e^{-i ⟪·, ℓ⟫}} (𝓕 f)`. -/
theorem fourierL2_translateL2 (l : EuclideanSpace ℝ (Fin d)) (f : L2Space d) :
    fourierL2 d (translateL2 l f) = modulateNegL2 l (fourierL2 d f) := by
  let P : L2Space d → Prop := fun g ↦
    fourierL2 d (translateL2 l g) = modulateNegL2 l (fourierL2 d g)
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((fourierL2 d).continuous.comp (translateL2 l).continuous)
      ((modulateNegL2 l).continuous.comp (fourierL2 d).continuous)) fun φ ↦ ?_
  have hφ₂ : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 volume
  have htoLp : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ =
      hφ₂.toLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ (φ : EuclideanSpace ℝ (Fin d) → ℂ) (t - l)
  have hψ_int : Integrable ψ := φ.integrable.comp_sub_right l
  have hψ₂ : MemLp ψ 2 volume := hφ₂.comp_measurePreserving (measurePreserving_sub_right volume l)
  have hTφ : translateL2 l (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) = hψ₂.toLp ψ := by
    apply Lp.ext_iff.mpr
    have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) l
    have hto : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ = φ.toLp 2 volume := rfl
    rw [hto]
    filter_upwards [coeFn_translateL2 l (φ.toLp 2 volume),
      hmp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume),
      hψ₂.coeFn_toLp] with t ht1 ht2 ht3
    dsimp only [Function.comp_apply] at ht2
    rw [ht1, ht2, ht3]
  have hboch : ∀ s : EuclideanSpace ℝ (Fin d),
      bochnerFourier ψ s = Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) *
        bochnerFourier (φ : EuclideanSpace ℝ (Fin d) → ℂ) s := fun s ↦ by
    rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul, mul_left_comm]
    congr 1
    have hrew : (fun t ↦ Complex.exp (-(⟪t, s⟫_ℝ : ℂ) * Complex.I) • ψ t) =
        fun t ↦ Complex.exp (-(⟪s, l⟫_ℝ : ℂ) * Complex.I) *
          (Complex.exp (-(⟪t - l, s⟫_ℝ : ℂ) * Complex.I) •
            (φ : EuclideanSpace ℝ (Fin d) → ℂ) (t - l)) := by
      ext t; simp only [ψ, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; rw [inner_sub_left, real_inner_comm s l]; push_cast; ring
    rw [hrew, integral_const_mul]
    congr 1
    simpa only [sub_add_cancel] using integral_sub_right_eq_self
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(⟪u, s⟫_ℝ : ℂ) * Complex.I) • (φ : EuclideanSpace ℝ (Fin d) → ℂ) u) l
  apply Lp.ext_iff.mpr; rw [hTφ, htoLp]
  filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂,
    coeFn_modulateNegL2 l (fourierL2 d (hφ₂.toLp (φ : EuclideanSpace ℝ (Fin d) → ℂ))),
    φ.integrable.coeFn_bochnerPlancherelEquiv_toLp hφ₂] with s hsL hsR1 hsR2
  change (fourierL2 d (hψ₂.toLp ψ)) s = _
  rw [fourierL2_def] at hsR1 ⊢; rw [hsL, hsR1, hsR2, hboch s]

/-- Fourier conjugation of translation: `T̂_ℓ = M_{e^{-i ⟪s, ℓ⟫}}`. -/
theorem fourierConj_translateL2 (l : EuclideanSpace ℝ (Fin d)) :
    fourierConj (translateL2 l) = modulateNegL2 l := by
  apply LinearIsometryEquiv.ext; intro g
  rw [fourierConj_apply, fourierL2_translateL2]; simp

private theorem integrable_comp_matLin_iff {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    Integrable (fun t ↦ g (matLin M t)) (volume : Measure (EuclideanSpace ℝ (Fin d))) ↔
      Integrable g volume := by
  have he := (matEquiv M hM).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmap : Measure.map (⇑(matEquiv M hM).toHomeomorph.toMeasurableEquiv) volume =
      Measure.map (⇑(matEquiv M hM)) volume := rfl
  have hne : ENNReal.ofReal |(M.det)⁻¹| ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hM))
  rw [show (fun t ↦ g (matLin M t)) = g ∘ ⇑(matEquiv M hM).toHomeomorph.toMeasurableEquiv from
      rfl,
    ← he.integrable_map_iff, hmap, map_matEquiv_volume M hM,
    integrable_smul_measure hne ENNReal.ofReal_ne_top]

private theorem integral_comp_matLin (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    ∫ t : EuclideanSpace ℝ (Fin d), g (matLin M t) =
      |M.det|⁻¹ • ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  have he := (matEquiv M hM).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmap : Measure.map (⇑(matEquiv M hM).toHomeomorph.toMeasurableEquiv) volume =
      Measure.map (⇑(matEquiv M hM)) volume := rfl
  change ∫ t, g ((matEquiv M hM).toHomeomorph.toMeasurableEquiv t) = _
  rw [← he.integral_map, hmap, map_matEquiv_volume M hM, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

private lemma sqrt_mul_inv_real {r : ℝ} (hr : 0 < r) : Real.sqrt r * r⁻¹ = Real.sqrt r⁻¹ := by
  rw [Real.sqrt_inv]
  calc Real.sqrt r * r⁻¹ = Real.sqrt r * (Real.sqrt r * Real.sqrt r)⁻¹ := by
        rw [Real.mul_self_sqrt hr.le]
    _ = Real.sqrt r * ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) := by rw [mul_inv]
    _ = (Real.sqrt r)⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_mul]

/-- Fourier conjugation of matrix scaling: `Û_M = (U_{Mᵀ})⁻¹` for `det M ≠ 0`. -/
theorem fourierConj_matrixScaleL2 (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (hMt : Mᵀ.det ≠ 0 := by simpa only [Matrix.det_transpose] using hM) :
    fourierConj (matrixScaleL2 M hM) = (matrixScaleL2 Mᵀ hMt)⁻¹ := by
  have hMt_inv := det_inv_ne_zero hMt
  have heq : ∀ f : L2Space d,
      fourierL2 d (matrixScaleL2 M hM f) = (matrixScaleL2 Mᵀ hMt)⁻¹ (fourierL2 d f) := fun f ↦ by
    let P : L2Space d → Prop := fun g ↦
      fourierL2 d (matrixScaleL2 M hM g) = (matrixScaleL2 Mᵀ hMt)⁻¹ (fourierL2 d g)
    refine DenseRange.induction_on (p := P)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq ((fourierL2 d).continuous.comp (matrixScaleL2 M hM).continuous)
        (((matrixScaleL2 Mᵀ hMt)⁻¹).continuous.comp (fourierL2 d).continuous)) fun φ ↦ ?_
    have hφ₂ : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 volume
    have htoLp : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ =
        hφ₂.toLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
      Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
    let ψ : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun t ↦ (Real.sqrt |M.det| : ℂ) * (φ : EuclideanSpace ℝ (Fin d) → ℂ) (matLin M t)
    have hψ_int : Integrable ψ :=
      ((integrable_comp_matLin_iff M hM).mpr φ.integrable).const_mul (Real.sqrt |M.det| : ℂ)
    have hψ₂ : MemLp ψ 2 volume := memLp_matrixScale hφ₂ M hM
    have hUφ : matrixScaleL2 M hM (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) = hψ₂.toLp ψ := by
      apply Lp.ext_iff.mpr
      have hto : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ = φ.toLp 2 volume := rfl
      rw [hto]
      filter_upwards [coeFn_matrixScaleL2 M hM (φ.toLp 2 volume),
        (quasiMeasurePreserving_matLin M hM).ae_eq_comp (φ.coeFn_toLp 2 volume),
        hψ₂.coeFn_toLp] with t ht1 ht2 ht3
      dsimp only [Function.comp_apply] at ht2
      rw [ht1, ht2, ht3]
    have hboch : ∀ s : EuclideanSpace ℝ (Fin d),
        bochnerFourier ψ s = (Real.sqrt |(Mᵀ)⁻¹.det| : ℂ) *
          bochnerFourier (φ : EuclideanSpace ℝ (Fin d) → ℂ) (matLin (Mᵀ)⁻¹ s) := fun s ↦ by
      rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul]
      have hpull : (∫ t : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪t, s⟫_ℝ : ℂ) * Complex.I) • ψ t) = (Real.sqrt |M.det| : ℂ) *
            ∫ t : EuclideanSpace ℝ (Fin d), Complex.exp (-(⟪t, s⟫_ℝ : ℂ) * Complex.I) *
              (φ : EuclideanSpace ℝ (Fin d) → ℂ) (matLin M t) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only [ψ]; rw [smul_eq_mul]; ring)
      let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
        Complex.exp (-(⟪y, matLin (Mᵀ)⁻¹ s⟫_ℝ : ℂ) * Complex.I) •
          (φ : EuclideanSpace ℝ (Fin d) → ℂ) y
      have hrew : (fun t : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(⟪t, s⟫_ℝ : ℂ) * Complex.I) *
            (φ : EuclideanSpace ℝ (Fin d) → ℂ) (matLin M t)) = fun t ↦ g (matLin M t) := by
        ext t; dsimp only [g]; rw [smul_eq_mul]; congr 1
        have hinner : ⟪t, s⟫_ℝ = ⟪matLin M t, matLin (Mᵀ)⁻¹ s⟫_ℝ := by
          rw [inner_matLin_left, ← matLin_mul_apply,
            Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hMt), matLin_one,
            ContinuousLinearMap.id_apply]
        rw [hinner]
      have hsub := integral_comp_matLin g M hM
      rw [← hrew] at hsub
      have hcoeff : (Real.sqrt |M.det| : ℂ) * ((|M.det|⁻¹ : ℝ) : ℂ) =
          (Real.sqrt |(Mᵀ)⁻¹.det| : ℂ) := by
        have hdet_mtinv : (Mᵀ)⁻¹.det = (M.det)⁻¹ := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
        rw [hdet_mtinv, abs_inv, ← Complex.ofReal_mul, sqrt_mul_inv_real (abs_pos.mpr hM)]
      rw [hpull, hsub, Complex.real_smul]
      let cπ : ℂ :=
        (((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) : ℝ) : ℂ)
      change cπ * ((Real.sqrt |M.det| : ℂ) * (((|M.det|⁻¹ : ℝ) : ℂ) * ∫ y, g y)) =
        (Real.sqrt |(Mᵀ)⁻¹.det| : ℂ) * (cπ * ∫ y, g y)
      rw [← hcoeff]; ring
    apply Lp.ext_iff.mpr
    rw [hUφ, htoLp, matrixScaleL2_inv Mᵀ hMt hMt_inv]
    filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂,
      coeFn_matrixScaleL2 (Mᵀ)⁻¹ hMt_inv
        (fourierL2 d (hφ₂.toLp (φ : EuclideanSpace ℝ (Fin d) → ℂ))),
      (quasiMeasurePreserving_matLin (Mᵀ)⁻¹ hMt_inv).ae_eq_comp
        (φ.integrable.coeFn_bochnerPlancherelEquiv_toLp hφ₂)] with s hsL hsR1 hsR2
    dsimp only [Function.comp_apply] at hsR2
    change (fourierL2 d (hψ₂.toLp ψ)) s = _
    rw [fourierL2_def] at hsR1 ⊢; rw [hsL, hsR1, hsR2, hboch s]
  apply LinearIsometryEquiv.ext; intro g; rw [fourierConj_apply, heq]; simp

/-- Fourier conjugation of integer dilation: `D̂_A = D_{Aᵀ}⁻¹` when `det A ≠ 0`. -/
theorem fourierConj_dilateIntL2 {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0) :
    fourierConj (dilateIntL2 A) = (dilateIntL2 Aᵀ)⁻¹ := by
  have hAt : Aᵀ.det ≠ 0 := by simpa only [Matrix.det_transpose] using hA
  have hAℝ := det_map_intCast_ne_zero.mpr hA
  have hAtℝ : ((A.map (Int.castRingHom ℝ))ᵀ).det ≠ 0 := by
    simpa only [Matrix.det_transpose] using hAℝ
  rw [dilateIntL2_eq_matrixScaleL2 hA, dilateIntL2_eq_matrixScaleL2 hAt]
  have hmap : Aᵀ.map (Int.castRingHom ℝ) = (A.map (Int.castRingHom ℝ))ᵀ := by ext i j; simp
  rw [fourierConj_matrixScaleL2 (A.map (Int.castRingHom ℝ)) hAℝ hAtℝ]
  congr 2

/-- Adjoint identity for the transpose dilation operator: `D_{Aᵀ}^* = D_{Aᵀ}⁻¹`. -/
theorem adjoint_dilateIntL2_transpose (A : Matrix (Fin d) (Fin d) ℤ) :
    (dilateIntL2 Aᵀ).toLinearIsometry.toContinuousLinearMap.adjoint =
      ((dilateIntL2 Aᵀ)⁻¹).toLinearIsometry.toContinuousLinearMap :=
  (dilateIntL2 Aᵀ).adjoint_eq_symm

private theorem translateL2_mul_dilateIntL2_zpow_all {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det ≠ 0) (J : ℤ) (l : EuclideanSpace ℝ (Fin d)) :
    translateL2 l * (dilateIntL2 A ^ J) = (dilateIntL2 A ^ J) * translateL2
      ((matEquiv (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA) ^ J) l) := by
  let E := matEquiv (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA)
  have hstep : ∀ (U : L2Space d ≃ₗᵢ[ℂ] L2Space d)
      (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (h : ∀ x, translateL2 x * U = U * translateL2 (e x)) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      translateL2 x * (U ^ n) = (U ^ n) * translateL2 ((e ^ n) x) := fun U e h n x ↦ by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, pow_zero, mul_one, one_mul]
      rfl
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, h x, mul_assoc, ih (e x), ← mul_assoc, ← pow_succ',
        pow_succ e n]
      rfl
  have hpos := hstep (dilateIntL2 A) E (translateL2_mul_dilateIntL2 hA)
  have hinv : ∀ x : EuclideanSpace ℝ (Fin d),
      translateL2 x * (dilateIntL2 A)⁻¹ = (dilateIntL2 A)⁻¹ * translateL2 (E⁻¹ x) := fun x ↦ by
    have h := congrArg (fun V ↦ (dilateIntL2 A)⁻¹ * V * (dilateIntL2 A)⁻¹)
      (translateL2_mul_dilateIntL2 hA (E⁻¹ x))
    have hEx : matLin (A.map (Int.castRingHom ℝ)) (E⁻¹ x) = x := E.apply_symm_apply x
    rw [hEx] at h
    simpa only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc (dilateIntL2 A)⁻¹ (dilateIntL2 A),
      inv_mul_cancel, one_mul] using h.symm
  cases J with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpos n l
  | negSucc n =>
    simpa only [zpow_negSucc, ← inv_pow] using hstep (dilateIntL2 A)⁻¹ E⁻¹ hinv (n + 1) l

/-- Integer-power intertwining identity `T_{A^{-J} ℓ} D_A^J = D_A^J T_ℓ` for `det A ≠ 0` and
`J : ℤ`. -/
theorem translateL2_mul_dilateIntL2_zpow {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0)
    (J : ℤ) (l : EuclideanSpace ℝ (Fin d)) :
    translateL2
        ((matEquiv (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA) ^ (-J)) l) *
        (dilateIntL2 A ^ J) =
      (dilateIntL2 A ^ J) * translateL2 l := by
  let E := matEquiv (A.map (Int.castRingHom ℝ)) (det_map_intCast_ne_zero.mpr hA)
  have h := translateL2_mul_dilateIntL2_zpow_all hA J ((E ^ (-J)) l)
  have hcancel : (E ^ J) ((E ^ (-J)) l) = l := by
    change (E ^ J * E ^ (-J)) l = l; rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
  rwa [hcancel] at h

/-- Pointwise evaluation formula for `(D̂_A ^ J) (𝓕 φ)` when `|det A| = 2`. -/
theorem coeFn_fourierConj_dilateIntL2_zpow {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.det.natAbs = 2)
    (J : ℤ) (φ : L2Space d) :
    (⇑((fourierConj (dilateIntL2 A) ^ J) (fourierL2 d φ)) : EuclideanSpace ℝ (Fin d) → ℂ)
        =ᵐ[volume]
      fun t ↦ ((Real.sqrt ((2 : ℝ) ^ J))⁻¹ : ℂ) *
        (fourierL2 d φ)
          (((matEquiv ((A.map (Int.castRingHom ℝ))ᵀ)
            (by rw [Matrix.det_transpose]
                exact det_map_intCast_ne_zero.mpr
                  (Int.natAbs_ne_zero.mp (by omega)))) ^ (-J)) t) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAt : Aᵀ.det.natAbs = 2 := by simpa only [Matrix.det_transpose] using hA
  rw [fourierConj_dilateIntL2 hAne, inv_zpow']
  have hmap : Aᵀ.map (Int.castRingHom ℝ) = (A.map (Int.castRingHom ℝ))ᵀ := by ext i j; simp
  have hrt : Real.sqrt ((2 : ℝ) ^ (-J)) = (Real.sqrt ((2 : ℝ) ^ J))⁻¹ := by
    rw [zpow_neg, Real.sqrt_inv]
  filter_upwards [coeFn_dilateIntL2_zpow_natAbs_two hAt (-J) (fourierL2 d φ)] with t ht
  rw [ht, hrt, Complex.ofReal_inv]; simp_rw [hmap]

/-- Complex conjugate pointwise evaluation of `(D̂_A ^ J) (𝓕 φ)` when `|det A| = 2`. -/
theorem conj_coeFn_fourierConj_dilateIntL2_zpow {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det.natAbs = 2) (J : ℤ) (φ : L2Space d) :
    (fun t ↦ starRingEnd ℂ (((fourierConj (dilateIntL2 A) ^ J) (fourierL2 d φ)) t))
        =ᵐ[volume]
      fun t ↦ ((Real.sqrt ((2 : ℝ) ^ J))⁻¹ : ℂ) *
        starRingEnd ℂ ((fourierL2 d φ)
          (((matEquiv ((A.map (Int.castRingHom ℝ))ᵀ)
            (by rw [Matrix.det_transpose]
                exact det_map_intCast_ne_zero.mpr
                  (Int.natAbs_ne_zero.mp (by omega)))) ^ (-J)) t)) := by
  filter_upwards [coeFn_fourierConj_dilateIntL2_zpow hA J φ] with t ht
  rw [ht, map_mul, map_inv₀, Complex.conj_ofReal]

end Lemma51

/-! ### 5. Theorem 5.1 (Reduction Theorem) -/

section ReductionTheorem

variable {d : ℕ}

/-- **Reduction Theorem**: If `A` is an expansive `d × d` integer matrix with `|det A| = 2`,
`S` is a unimodular integer matrix (`|det S| = 1`), `B = S⁻¹ * A * S`, and `ψA` is a Parseval's
frame wavelet associated with `A`, then `U_S ψA` is a Parseval's frame wavelet associated with
`B`. -/
theorem isParsevalFrameWavelet_of_conj {A S B : Matrix (Fin d) (Fin d) ℤ} {ψA : L2Space d}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hS : S.det.natAbs = 1) (hB : B = S⁻¹ * A * S)
    (hψ : IsParsevalFrameWavelet A ψA) :
    IsParsevalFrameWavelet B (dilateIntL2 S ψA) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hSne : S.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hunitS : IsUnit S.det := isUnit_det_of_natAbs_eq_one hS
  have hBexp : (B.map (Int.castRingHom ℝ)).IsExpansive := by
    rw [Matrix.isExpansive_iff]; intro μ hμ
    let fC : ℤ →+* ℂ := (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ)
    have hfC_map : ∀ M : Matrix (Fin d) (Fin d) ℤ,
        (M.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) = M.map fC := fun M ↦ by
      rw [Matrix.map_map]; rfl
    have hS_inv_C : (S⁻¹).map fC = (S.map fC)⁻¹ := by
      rw [← hfC_map, map_intCast_inv_of_natAbs_eq_one hS, Matrix.map_nonsing_inv, hfC_map]
    have hchar : B.map fC = (S.map fC)⁻¹ * (A.map fC) * (S.map fC) := by
      rw [hB, Matrix.map_mul, Matrix.map_mul, hS_inv_C]
    have hunitSC : IsUnit (S.map fC).det := by
      have hd : (S.map fC).det = fC S.det := by
        rw [← RingHom.mapMatrix_apply, RingHom.map_det]
      rw [hd]; exact isUnit_iff_ne_zero.mpr (by simp [fC, hSne])
    have hpoly : ((B.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).charpoly =
        ((A.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).charpoly := by
      rw [hfC_map, hfC_map, hchar, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunitSC, Matrix.mul_one]
    rw [hpoly] at hμ; exact hAexp μ hμ
  have hBdet : B.det.natAbs = 2 := by
    have hSSinv : S⁻¹.det * S.det = 1 := Matrix.det_nonsing_inv_mul_det S hunitS
    rw [show B.det = A.det by
      rw [hB, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hSSinv, one_mul]]
    exact hAdet
  refine (isParsevalFrameWavelet_iff B (dilateIntL2 S ψA)).mpr ⟨hBexp, hBdet, ?_⟩
  let σ : (ℤ × (Fin d → ℤ)) ≃ (ℤ × (Fin d → ℤ)) :=
    { toFun := fun p ↦ (p.1, S⁻¹ *ᵥ p.2)
      invFun := fun p ↦ (p.1, S *ᵥ p.2)
      left_inv := fun ⟨n, l⟩ ↦ Prod.ext rfl (by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunitS, Matrix.one_mulVec])
      right_inv := fun ⟨n, l⟩ ↦ Prod.ext rfl (by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hunitS, Matrix.one_mulVec]) }
  have hsys : waveletSystem B (dilateIntL2 S ψA) ∘ σ =
      fun p ↦ dilateIntL2 S (waveletSystem A ψA p) := by
    funext ⟨n, l⟩
    change waveletSystem B (dilateIntL2 S ψA) (n, S⁻¹ *ᵥ l) =
      dilateIntL2 S (waveletSystem A ψA (n, l))
    rw [waveletSystem_apply, waveletSystem_apply, ← conj_dilateIntL2_zpow hAne hS hB n,
      ← conj_translateL2_intVec hS l]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.symm_apply_apply]
  have hframe_map : IsParsevalFrame ℂ (fun p ↦ dilateIntL2 S (waveletSystem A ψA p)) :=
    isParsevalFrame_iff.mpr
      ((isHilbertFrame_map_linearIsometryEquiv_iff (dilateIntL2 S)).mpr
        (isParsevalFrame_iff.mp hψ.2.2))
  rw [isParsevalFrame_iff, ← isHilbertFrame_comp_equiv_iff σ, hsys]
  exact isParsevalFrame_iff.mp hframe_map

end ReductionTheorem

end Papers.arxiv_1608_00208
