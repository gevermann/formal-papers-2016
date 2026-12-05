module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Papers.arxiv_1612_06546.XiFacts
import Papers.arxiv_1612_06546.GaussianCosh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Complex Haar Sphere Projections and Lemma `lem:randomproj` (Appendix A)

This module formalizes the Haar-random projection machinery of Appendix A
(`commcomp-v7.tex:647-708`):

- `complexToRealIso` and `complexHaarSphere`: the unitarily invariant Haar probability measure on
  the unit sphere of `ℂ^N`, constructed via the real linear isometry `ℂ^N ≃ₗᵢ[ℝ] ℝ^{N × 2}` from
  `TauCeti.Probability.uniformSphereMeasure`.
- `haar_acceptProb_law`: for a rank-`r` projective measurement `M` on `ℂ^N` (`1 ≤ r < N`), the
  acceptance probability `⟨ψ|M|ψ⟩` under `complexHaarSphere N` has exact law `Beta(r, N - r)`.
- `haar_rankOne_tail` (`commcomp-v7.tex:704`): for `N ≥ 2`, `‖ψ‖ = 1`, and `x ∈ [0, 1]`,
  `Pr_{φ ~ Haar}[|⟨φ|ψ⟩|² ≥ x] = (1 - x)^{N - 1}`.
- `lem_randomproj_literal_false` (**refutation of the literal constant**,
  `commcomp-v7.tex:649-655`):
  on a genuine rank-`500` projective measurement in `ℂ^{200000}` at `δ = 1`,
  `Pr[⟨ψ|P|ψ⟩ ≥ 2 r / N] > exp (-r / 3)`, refuting the literal constant `1 / 3` near `δ = 1`
  (arising from the `1 / 3` approximation to the exact Bennett et al. decay-rate constant
  `1 - log 2 ≈ 0.30685`).
- `bennett_randomproj_bound`: exact Bennett et al. bound
  `Pr[⟨ψ|P|ψ⟩ ≥ (1 + δ) r / N] ≤ exp (-r (δ - log (1 + δ)))`.
- `lem_randomproj_repaired`: sharp repaired version of Lemma `lem:randomproj` with constant
  `1 - log 2` (`> 3 / 10`) valid for all `δ ≥ 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

public section

namespace Papers.arxiv_1612_06546

/-! ### Complex-to-real isometry and Haar measure on the unit sphere of `ℂ^N` -/

/-- Canonical real linear isometry equivalence `ℂ^N ≃ₗᵢ[ℝ] ℝ^{N × 2}` splitting each complex
coordinate into its real and imaginary parts. -/
noncomputable def complexToRealIso (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin 2) where
  toFun ψ := WithLp.toLp 2 fun p => if p.2 = 0 then (ψ.ofLp p.1).re else (ψ.ofLp p.1).im
  invFun v := WithLp.toLp 2 fun i => ⟨v.ofLp (i, 0), v.ofLp (i, 1)⟩
  map_add' ψ φ := by
    ext p
    by_cases hp : p.2 = 0 <;> simp [hp]
  map_smul' c ψ := by
    ext p
    by_cases hp : p.2 = 0 <;> simp [hp]
  left_inv ψ := by
    ext i
    simp
  right_inv v := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin N × Fin 2 =>
          if p.2 = 0 then (ψ.ofLp p.1).re else (ψ.ofLp p.1).im)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    change ‖WithLp.toLp 2 (fun p : Fin N × Fin 2 =>
      if p.2 = 0 then (ψ.ofLp p.1).re else (ψ.ofLp p.1).im)‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun p : Fin N × Fin 2 =>
      if p.2 = 0 then (ψ.ofLp p.1).re else (ψ.ofLp p.1).im))]

/-- Explicit coordinate evaluation of `complexToRealIso`. -/
theorem complexToRealIso_apply (N : ℕ) (ψ : EuclideanSpace ℂ (Fin N)) (p : Fin N × Fin 2) :
    (complexToRealIso N ψ).ofLp p =
      if p.2 = 0 then (ψ.ofLp p.1).re else (ψ.ofLp p.1).im := by rfl

/-- Measurable equivalence between the complex unit sphere in `ℂ^N` and the real unit sphere in
`ℝ^{N × 2}`. -/
noncomputable def complexSphereIso (N : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin 2)) 1 :=
  { toFun := Subtype.map (complexToRealIso N) fun x hx => by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    invFun := Subtype.map (complexToRealIso N).symm fun y hy => by
      simpa [Metric.mem_sphere, dist_zero_right] using hy
    left_inv := fun ⟨x, _⟩ => Subtype.ext ((complexToRealIso N).left_inv x)
    right_inv := fun ⟨y, _⟩ => Subtype.ext ((complexToRealIso N).right_inv y)
    measurable_toFun :=
      (((complexToRealIso N).continuous.comp continuous_subtype_val).subtype_mk _).measurable
    measurable_invFun :=
      (((complexToRealIso N).symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable }

/-- Explicit underlying vector of `(complexSphereIso N).symm v`. -/
theorem complexSphereIso_symm_val (N : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin 2)) 1) :
    ((complexSphereIso N).symm v).1 = (complexToRealIso N).symm v.1 := by rfl

/-- Explicit underlying vector of `complexSphereIso N ψ`. -/
theorem complexSphereIso_val (N : ℕ)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    (complexSphereIso N ψ).1 = complexToRealIso N ψ.1 := by rfl

/-- The unitarily invariant Haar probability measure on the unit sphere of `ℂ^N`. -/
noncomputable def complexHaarSphere (N : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N × Fin 2))).map
    (complexSphereIso N).symm

/-- Pushforward definition of `complexHaarSphere`. -/
theorem complexHaarSphere_eq (N : ℕ) :
    complexHaarSphere N =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N × Fin 2))).map
        (complexSphereIso N).symm := by rfl

/-- `complexHaarSphere N` is a probability measure for every `N ≥ 1`. -/
theorem isProbabilityMeasure_complexHaarSphere {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (complexHaarSphere N) := by
  have : Nonempty (Fin N × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin N × Fin 2)) := inferInstance
  refine ⟨?_⟩
  rw [complexHaarSphere_eq, Measure.map_apply (complexSphereIso N).symm.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Unitary invariance of `complexHaarSphere N`: pushing forward along any `ℂ`-linear isometry
equivalence `U` leaves `complexHaarSphere N` unchanged. -/
theorem complexHaarSphere_map_unitary {N : ℕ}
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    (complexHaarSphere N).map
        (Subtype.map U fun x hx => by simpa [Metric.mem_sphere, dist_zero_right] using hx) =
      complexHaarSphere N := by
  let U_real : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin N) :=
    { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }
  let R : EuclideanSpace ℝ (Fin N × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin 2) :=
    ((complexToRealIso N).symm.trans U_real).trans (complexToRealIso N)
  have hR := LinearIsometryEquiv.map_uniformSphereMeasure R
  let fU : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
    Subtype.map U fun x hx => by simpa [Metric.mem_sphere, dist_zero_right] using hx
  let fR : Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin 2)) 1 :=
    Subtype.map R fun x hx => by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hmeas_U : Measurable fU :=
    ((U.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hmeas_R : Measurable fR :=
    ((R.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  change (complexHaarSphere N).map fU = complexHaarSphere N
  change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N × Fin 2))).map fR =
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N × Fin 2)) at hR
  rw [complexHaarSphere_eq, Measure.map_map hmeas_U (complexSphereIso N).symm.measurable]
  conv_rhs => rw [← hR]
  rw [Measure.map_map (complexSphereIso N).symm.measurable hmeas_R]
  congr 1

/-! ### Rank of a projective measurement and exact `Beta(r, N - r)` law -/

/-- `M.acceptProb ψ = (⟪ψ, M.mat.toEuclideanLin ψ⟫_ℂ).re`. -/
theorem ProjectiveMeasurement.acceptProb_eq_inner_re {N : ℕ} (M : ProjectiveMeasurement N)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    M.acceptProb ψ = (@inner ℂ (EuclideanSpace ℂ (Fin N)) _ ψ (M.mat.toEuclideanLin ψ)).re := by
  rw [ProjectiveMeasurement.acceptProb_eq, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, Matrix.ofLp_toLpLin]
  rfl

/-- `ψ ↦ M.acceptProb ψ.1` is measurable on the unit sphere of `ℂ^N`. -/
theorem ProjectiveMeasurement.measurable_acceptProb {N : ℕ} (M : ProjectiveMeasurement N) :
    Measurable fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 => M.acceptProb ψ.1 := by
  have hcont : Continuous fun ψ : EuclideanSpace ℂ (Fin N) => M.acceptProb ψ := by
    have heq : (fun ψ : EuclideanSpace ℂ (Fin N) => M.acceptProb ψ) =
        fun ψ => (@inner ℂ (EuclideanSpace ℂ (Fin N)) _ ψ (M.mat.toEuclideanLin ψ)).re :=
      funext M.acceptProb_eq_inner_re
    rw [heq]
    exact Complex.continuous_re.comp
      (Continuous.inner continuous_id (LinearMap.continuous_of_finiteDimensional _))
  exact (hcont.comp continuous_subtype_val).measurable

/-- Rank of a projective measurement `M` on `ℂ^N`: dimension of the range of `M`. -/
noncomputable def ProjectiveMeasurement.rank {N : ℕ} (M : ProjectiveMeasurement N) : ℕ :=
  Module.finrank ℂ (LinearMap.range M.mat.toEuclideanLin)

/-- Explicit finrank formula for `ProjectiveMeasurement.rank`. -/
theorem ProjectiveMeasurement.rank_eq {N : ℕ} (M : ProjectiveMeasurement N) :
    M.rank = Module.finrank ℂ (LinearMap.range M.mat.toEuclideanLin) := by rfl

/-- Every eigenvalue of a Hermitian idempotent matrix is `0` or `1`. -/
private theorem ProjectiveMeasurement.eigenvalues_eq_zero_or_one {N : ℕ}
    (M : ProjectiveMeasurement N) (i : Fin N) :
    M.isHermitian.eigenvalues i = 0 ∨ M.isHermitian.eigenvalues i = 1 := by
  set v : EuclideanSpace ℂ (Fin N) := M.isHermitian.eigenvectorBasis i
  set lam : ℝ := M.isHermitian.eigenvalues i
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := M.isHermitian.eigenvectorBasis.orthonormal.1 i
    simp [v, h0] at h1
  have hmv : M.mat.toEuclideanLin v = (lam : ℂ) • v := by
    simp [v, lam, M.isHermitian.toEuclideanLin_eigenvectorBasis]
  have hsq : M.mat.toEuclideanLin (M.mat.toEuclideanLin v) = M.mat.toEuclideanLin v := by
    ext j
    have h1 : (M.mat.toEuclideanLin (M.mat.toEuclideanLin v)).ofLp =
        (M.mat * M.mat).mulVec v.ofLp := by
      rw [Matrix.ofLp_toLpLin 2 2, Matrix.ofLp_toLpLin 2 2]
      change M.mat.mulVec (M.mat.mulVec v.ofLp) = _
      rw [Matrix.mulVec_mulVec]
    have h2 : (M.mat.toEuclideanLin v).ofLp = M.mat.mulVec v.ofLp :=
      Matrix.ofLp_toLpLin 2 2 M.mat v
    rw [h1, h2, M.mul_self]
  rw [hmv, map_smul, hmv, smul_smul] at hsq
  have hsub : (((lam : ℂ) * (lam : ℂ) - (lam : ℂ)) • v) = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hcoef : (lam : ℂ) * (lam : ℂ) - (lam : ℂ) = 0 :=
    (smul_eq_zero.mp hsub).resolve_right hv_ne
  have hreal : lam * lam - lam = 0 := by
    have := congrArg Complex.re hcoef
    simpa using this
  have hfac : lam * (lam - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The number of unit eigenvalues of `M` equals `M.rank`. -/
theorem ProjectiveMeasurement.card_eigenvalues_one_eq_rank {N : ℕ}
    (M : ProjectiveMeasurement N) :
    (Finset.univ.filter fun i : Fin N => M.isHermitian.eigenvalues i = 1).card = M.rank := by
  classical
  let b := M.isHermitian.eigenvectorBasis
  let S : Finset (Fin N) := Finset.univ.filter fun i => M.isHermitian.eigenvalues i = 1
  have hrange : LinearMap.range M.mat.toEuclideanLin =
      Submodule.span ℂ (b '' (S : Set (Fin N))) := by
    apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩
      have hexp : ψ = ∑ i : Fin N, b.repr ψ i • b i := (b.sum_repr ψ).symm
      rw [hexp, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, show b i = M.isHermitian.eigenvectorBasis i from rfl,
        M.isHermitian.toEuclideanLin_eigenvectorBasis]
      rcases M.eigenvalues_eq_zero_or_one i with h0 | h1
      · simp [h0]
      · simp only [h1, RCLike.ofReal_one, one_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have h1 : M.isHermitian.eigenvalues i = 1 := (Finset.mem_filter.mp hi).2
      refine ⟨b i, ?_⟩
      rw [show b i = M.isHermitian.eigenvectorBasis i from rfl,
        M.isHermitian.toEuclideanLin_eigenvectorBasis]
      simp [h1]
  rw [ProjectiveMeasurement.rank, hrange]
  have hli : LinearIndependent ℂ (fun x : S => b x.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hset : b '' (S : Set (Fin N)) = Set.range (fun x : S => b x.1) := by
    ext v; simp
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe]

/-- Exact Beta law of `M.acceptProb ψ`: for a rank-`r` projective measurement `M` on `ℂ^N` with
`1 ≤ r < N`, `⟨ψ|M|ψ⟩` under `complexHaarSphere N` has exact law `Beta(r, N - r)`. -/
theorem haar_acceptProb_law {N : ℕ} (M : ProjectiveMeasurement N)
    (hr1 : 1 ≤ M.rank) (hrN : M.rank < N) :
    (complexHaarSphere N).map (fun ψ => M.acceptProb ψ.1) =
      ProbabilityTheory.betaMeasure (M.rank : ℝ) ((N - M.rank : ℕ) : ℝ) := by
  classical
  let b := M.isHermitian.eigenvectorBasis
  let U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) := b.repr
  let S : Finset (Fin N) := Finset.univ.filter fun i => M.isHermitian.eigenvalues i = 1
  have hScard : S.card = M.rank := M.card_eigenvalues_one_eq_rank
  have hacc (ψ : EuclideanSpace ℂ (Fin N)) :
      M.acceptProb ψ = ∑ i ∈ S, ‖(U ψ).ofLp i‖ ^ 2 := by
    have hexp : ψ = ∑ j : Fin N, (U ψ).ofLp j • b j := by
      simpa [U] using (b.sum_repr ψ).symm
    have hinner :
        @inner ℂ (EuclideanSpace ℂ (Fin N)) _ ψ (M.mat.toEuclideanLin ψ) =
          ∑ j : Fin N, (M.isHermitian.eigenvalues j : ℂ) * (‖(U ψ).ofLp j‖ : ℂ) ^ 2 := by
      conv_lhs => rw [hexp]
      rw [map_sum]
      simp_rw [map_smul, show ∀ j, b j = M.isHermitian.eigenvectorBasis j from fun _ => rfl,
        M.isHermitian.toEuclideanLin_eigenvectorBasis]
      simpa using M.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis
        (fun j => (U ψ).ofLp j)
    have hre : M.acceptProb ψ = ∑ j : Fin N, M.isHermitian.eigenvalues j * ‖(U ψ).ofLp j‖ ^ 2 := by
      rw [ProjectiveMeasurement.acceptProb_eq_inner_re, hinner, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : (M.isHermitian.eigenvalues j : ℂ) * (‖(U ψ).ofLp j‖ : ℂ) ^ 2 =
          ((M.isHermitian.eigenvalues j * ‖(U ψ).ofLp j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hre, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => M.isHermitian.eigenvalues j = 1)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j => ¬ M.isHermitian.eigenvalues j = 1),
          M.isHermitian.eigenvalues j * ‖(U ψ).ofLp j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne1 : M.isHermitian.eigenvalues j ≠ 1 := (Finset.mem_filter.mp hj).2
      have h0 : M.isHermitian.eigenvalues j = 0 :=
        (M.eigenvalues_eq_zero_or_one j).resolve_right hne1
      simp [h0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : M.isHermitian.eigenvalues j = 1 := (Finset.mem_filter.mp hj).2
    simp [h1]
  -- Push `complexHaarSphere N` by `U` (unitary invariance!) then `complexSphereIso N` to get
  -- `uniformSphereMeasure (EuclideanSpace ℝ (Fin N × Fin 2))`.
  let T : Finset (Fin N × Fin 2) := S ×ˢ (Finset.univ : Finset (Fin 2))
  have hT_card : T.card = 2 * M.rank := by
    simp [T, hScard, mul_comm]
  have hTc_card : Tᶜ.card = 2 * (N - M.rank) := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hT_card]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTc_ne : Tᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_real (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin 2)) 1) :
      ∑ p ∈ T, (v.1.ofLp p) ^ 2 =
        M.acceptProb (U.symm ((complexSphereIso N).symm v).1) := by
    rw [hacc]
    have hU : U (U.symm ((complexSphereIso N).symm v).1) = ((complexSphereIso N).symm v).1 :=
      U.apply_symm_apply _
    rw [hU]
    simp only [T, Finset.sum_product, Fin.sum_univ_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hre : (((complexSphereIso N).symm v).1.ofLp i).re = v.1.ofLp (i, 0) := rfl
    have him : (((complexSphereIso N).symm v).1.ofLp i).im = v.1.ofLp (i, 1) := rfl
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hmap_U := complexHaarSphere_map_unitary U.symm
  have hmeas_acc := M.measurable_acceptProb
  let fUsym : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
    Subtype.map U.symm fun x hx => by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hmeas_Usym : Measurable fUsym :=
    ((U.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  change (complexHaarSphere N).map fUsym = complexHaarSphere N at hmap_U
  conv_lhs => rw [← hmap_U, complexHaarSphere_eq]
  rw [Measure.map_map hmeas_acc hmeas_Usym,
    Measure.map_map (hmeas_acc.comp hmeas_Usym) (complexSphereIso N).symm.measurable]
  have hfun_eq :
      ((fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 => M.acceptProb ψ.1) ∘ fUsym) ∘
        (complexSphereIso N).symm =
      fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin 2)) 1 => ∑ p ∈ T,
        (v.1.ofLp p) ^ 2 := by
    funext v
    exact (hsum_real v).symm
  rw [hfun_eq, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hT_ne hTc_ne, hT_card, hTc_card]
  congr 1 <;> push_cast <;> ring

/-! ### Exact rank-1 simplex tail (`commcomp-v7.tex:704`) -/

/-- Rank-1 projective measurement `|ψ⟩⟨ψ|` for a unit vector `ψ ∈ ℂ^N`. -/
noncomputable def rankOneMeasurement {N : ℕ} (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    ProjectiveMeasurement N where
  mat := Matrix.of fun i j => ψ.1.ofLp i * star (ψ.1.ofLp j)
  isHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  mul_self := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hnorm : ∑ k : Fin N, star (ψ.1.ofLp k) * ψ.1.ofLp k = 1 := by
      have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ.1
      rw [EuclideanSpace.inner_eq_star_dotProduct, h1] at h2
      simpa [dotProduct, mul_comm] using h2
    calc
      ∑ k : Fin N, (ψ.1.ofLp i * star (ψ.1.ofLp k)) * (ψ.1.ofLp k * star (ψ.1.ofLp j))
          = ψ.1.ofLp i * (∑ k : Fin N, star (ψ.1.ofLp k) * ψ.1.ofLp k) * star (ψ.1.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ.1.ofLp i * star (ψ.1.ofLp j) := by rw [hnorm, mul_one]

theorem rankOneMeasurement_acceptProb {N : ℕ}
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (φ : EuclideanSpace ℂ (Fin N)) :
    (rankOneMeasurement ψ).acceptProb φ = ‖@inner ℂ (EuclideanSpace ℂ (Fin N)) _ φ ψ.1‖ ^ 2 := by
  rw [ProjectiveMeasurement.acceptProb_eq, EuclideanSpace.inner_eq_star_dotProduct]
  have hmul : (rankOneMeasurement ψ).mat *ᵥ φ.ofLp =
      (∑ j : Fin N, star (ψ.1.ofLp j) * φ.ofLp j) • ψ.1.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, rankOneMeasurement, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  set z : ℂ := ψ.1.ofLp ⬝ᵥ star φ.ofLp
  have hconj : starRingEnd ℂ z = ∑ j : Fin N, star (ψ.1.ofLp j) * φ.ofLp j := by
    simp only [z, dotProduct, map_sum, map_mul, Pi.star_apply, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [← hconj, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem rankOneMeasurement_rank {N : ℕ}
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    (rankOneMeasurement ψ).rank = 1 := by
  rw [ProjectiveMeasurement.rank]
  have hrange : LinearMap.range (rankOneMeasurement ψ).mat.toEuclideanLin =
      Submodule.span ℂ {ψ.1} := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      have hmul : (rankOneMeasurement ψ).mat.toEuclideanLin φ =
          (∑ j : Fin N, star (ψ.1.ofLp j) * φ.ofLp j) • ψ.1 := by
        ext i
        have h1 : ((rankOneMeasurement ψ).mat.toEuclideanLin φ).ofLp i =
            ((rankOneMeasurement ψ).mat.mulVec φ.ofLp) i :=
          congrFun (Matrix.ofLp_toLpLin 2 2 (rankOneMeasurement ψ).mat φ) i
        rw [h1]
        simp only [Matrix.mulVec, dotProduct, rankOneMeasurement, Matrix.of_apply, PiLp.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨ψ.1, ?_⟩
      have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
      have hnorm : ∑ j : Fin N, star (ψ.1.ofLp j) * ψ.1.ofLp j = 1 := by
        have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ.1
        rw [EuclideanSpace.inner_eq_star_dotProduct, h1] at h2
        simpa [dotProduct, mul_comm] using h2
      ext i
      have h2 : ((rankOneMeasurement ψ).mat.toEuclideanLin ψ.1).ofLp i =
          ((rankOneMeasurement ψ).mat.mulVec ψ.1.ofLp) i :=
        congrFun (Matrix.ofLp_toLpLin 2 2 (rankOneMeasurement ψ).mat ψ.1) i
      rw [h2]
      simp only [Matrix.mulVec, dotProduct, rankOneMeasurement, Matrix.of_apply]
      calc
        ∑ j : Fin N, ψ.1.ofLp i * star (ψ.1.ofLp j) * ψ.1.ofLp j
            = ψ.1.ofLp i * ∑ j : Fin N, star (ψ.1.ofLp j) * ψ.1.ofLp j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ψ.1.ofLp i := by rw [hnorm, mul_one]
  rw [hrange]
  have hne : ψ.1 ≠ 0 := by
    intro h0
    have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
    simp [h0] at h1
  exact finrank_span_singleton hne

/-- Exact tail probability of `Beta(1, m)` for `m ≥ 1` and `x ∈ [0, 1]`:
`(betaMeasure 1 m).real (Set.Ici x) = (1 - x) ^ m`. -/
theorem betaMeasure_one_nat_tail {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (ProbabilityTheory.betaMeasure 1 (m : ℝ)).real (Set.Ici x) = (1 - x) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
  · have hzero : (ProbabilityTheory.betaMeasure 1 (m : ℝ)) (Set.Ici (1 : ℝ)) = 0 := by
      rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ measurableSet_Ici]
      refine setLIntegral_eq_zero measurableSet_Ici fun t ht => ?_
      have hnot : ¬ (0 < t ∧ t < 1) := fun h => not_lt.mpr (Set.mem_Ici.mp ht) h.2
      simp [ProbabilityTheory.betaPDFReal, hnot]
    rw [Measure.real, hzero, ENNReal.toReal_zero, sub_self, zero_pow (by omega)]
  have hbeta : ProbabilityTheory.beta 1 (m : ℝ) = ((m : ℝ))⁻¹ := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul,
      show (1 + (m : ℝ)) = (m : ℝ) + 1 by ring, Real.Gamma_add_one hm_pos.ne',
      div_mul_cancel_right₀ (Real.Gamma_pos_of_pos hm_pos).ne']
  have hpdf_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ProbabilityTheory.betaPDFReal 1 (m : ℝ) t = (m : ℝ) * (1 - t) ^ (m - 1) := fun t ht => by
    rw [ProbabilityTheory.betaPDFReal]
    simp only [ht.1, ht.2, and_self, ↓reduceIte, hbeta, one_div, inv_inv, sub_self, Real.rpow_zero,
      mul_one]
    rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
      Real.rpow_natCast]
  have hmeas_eq :
      (ProbabilityTheory.betaMeasure 1 (m : ℝ)) (Set.Ici x) =
        ENNReal.ofReal (∫ t in x..1, (m : ℝ) * (1 - t) ^ (m - 1)) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ measurableSet_Ici]
    have hrestrict :
        ∫⁻ t in Set.Ici x, ENNReal.ofReal (ProbabilityTheory.betaPDFReal 1 (m : ℝ) t) ∂volume =
          ∫⁻ t in Set.Ioo x 1, ENNReal.ofReal ((m : ℝ) * (1 - t) ^ (m - 1)) ∂volume := by
      have hae1 :
          (volume.restrict (Set.Ici x)) = volume.restrict (Set.Ioi x) :=
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      rw [hae1]
      have hsplit : Set.Ioi x = Set.Ioo x 1 ∪ Set.Ici 1 := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro h
          by_cases h1 : t < 1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr (not_lt.mp h1)
        · rintro (⟨h, _⟩ | h1)
          · exact h
          · linarith
      have hdisj : Disjoint (Set.Ioo x 1) (Set.Ici 1) := by
        rw [Set.disjoint_iff]; intro t ⟨ht1, ht2⟩; linarith [ht1.2, Set.mem_Ici.mp ht2]
      rw [hsplit, lintegral_union measurableSet_Ici hdisj]
      have hzero : ∫⁻ t in Set.Ici 1,
          ENNReal.ofReal (ProbabilityTheory.betaPDFReal 1 (m : ℝ) t) ∂volume = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ici fun t ht => ?_
        have hnot : ¬ (0 < t ∧ t < 1) := fun h => not_lt.mpr (Set.mem_Ici.mp ht) h.2
        simp [ProbabilityTheory.betaPDFReal, hnot]
      rw [hzero, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx0 ht.1, ht.2⟩
      rw [hpdf_eq t ht01]
    rw [hrestrict]
    have hcont : Continuous (fun t : ℝ => (m : ℝ) * (1 - t) ^ (m - 1)) := by fun_prop
    have hint : IntegrableOn (fun t : ℝ => (m : ℝ) * (1 - t) ^ (m - 1)) (Set.Ioo x 1) volume :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
          have : 0 ≤ 1 - t := by linarith [ht.2]
          positivity),
      intervalIntegral.integral_of_le hx1, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hftc : ∫ t in x..1, (m : ℝ) * (1 - t) ^ (m - 1) = (1 - x) ^ m := by
    have hderiv (t : ℝ) (_ : t ∈ Set.uIcc x 1) :
        HasDerivAt (fun u : ℝ => -(1 - u) ^ m) ((m : ℝ) * (1 - t) ^ (m - 1)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · funext u; rfl
        · ring
      have h2 := (h1.pow m).neg
      convert h2 using 1
      ring
    have hcont : Continuous (fun t : ℝ => (m : ℝ) * (1 - t) ^ (m - 1)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x 1)]
    have hpow0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    simp [hpow0]
  rw [Measure.real, hmeas_eq, hftc, ENNReal.toReal_ofReal (pow_nonneg (by linarith) m)]

/-- **Exact rank-1 Haar overlap tail** (`commcomp-v7.tex:704`): for `N ≥ 2`, any unit state
`ψ ∈ ℂ^N`, and any `x ∈ [0, 1]`,
`Pr_{φ ~ Haar}[|⟨φ|ψ⟩|² ≥ x] = (1 - x)^{N - 1}`. -/
theorem haar_rankOne_tail {N : ℕ} (hN : 2 ≤ N)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (complexHaarSphere N).real
        {φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          x ≤ ‖@inner ℂ (EuclideanSpace ℂ (Fin N)) _ φ.1 ψ.1‖ ^ 2} =
      (1 - x) ^ (N - 1) := by
  let M := rankOneMeasurement ψ
  have hr : M.rank = 1 := rankOneMeasurement_rank ψ
  have hlaw := haar_acceptProb_law M (by omega) (by omega)
  rw [hr, Nat.cast_one] at hlaw
  have hmeas_acc := M.measurable_acceptProb
  have hset : {φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        x ≤ ‖@inner ℂ (EuclideanSpace ℂ (Fin N)) _ φ.1 ψ.1‖ ^ 2} =
      (fun φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 => M.acceptProb φ.1) ⁻¹'
        Set.Ici x := by
    ext φ
    simp [M, rankOneMeasurement_acceptProb]
  rw [hset, ← betaMeasure_one_nat_tail (m := N - 1) (by omega) hx0 hx1]
  simp only [Measure.real, ← hlaw, Measure.map_apply hmeas_acc measurableSet_Ici]

/-! ### Refutation of the literal constant in Lemma `lem:randomproj` (`commcomp-v7.tex:649-655`) -/

/-- Explicit rank-`r` coordinate projector in `ℂ^N`. -/
def coordProjector (N r : ℕ) : ProjectiveMeasurement N where
  mat := Matrix.diagonal fun i : Fin N => if i.val < r then (1 : ℂ) else 0
  isHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h : i.val < r <;> simp [Matrix.conjTranspose_apply, h]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  mul_self := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : i.val < r <;> simp [h]

theorem coordProjector_rank {N r : ℕ} (hrN : r ≤ N) : (coordProjector N r).rank = r := by
  rw [ProjectiveMeasurement.rank]
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.val < r
  let b := EuclideanSpace.basisFun (Fin N) ℂ
  have hrange : LinearMap.range (coordProjector N r).mat.toEuclideanLin =
      Submodule.span ℂ (b '' (S : Set (Fin N))) := by
    apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩
      have hexp : (coordProjector N r).mat.toEuclideanLin ψ =
          ∑ i ∈ S, ψ.ofLp i • b i := by
        ext j
        have h1 : ((coordProjector N r).mat.toEuclideanLin ψ).ofLp j =
            ((coordProjector N r).mat.mulVec ψ.ofLp) j :=
          congrFun (Matrix.ofLp_toLpLin 2 2 (coordProjector N r).mat ψ) j
        rw [h1]
        simp only [coordProjector, Matrix.mulVec_diagonal]
        have hsum_j : (∑ i ∈ S, ψ.ofLp i • b i).ofLp j =
            ∑ i ∈ S, ψ.ofLp i * (if j = i then (1 : ℂ) else 0) := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [b, EuclideanSpace.basisFun_apply]
        rw [hsum_j]
        by_cases hj : j.val < r
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro i _ hij; simp [Ne.symm hij]
          · intro h; exact absurd hjS h
        · have hjS : j ∉ S := by simp [S, hj]
          simp only [hj, ite_false, zero_mul]
          symm
          refine Finset.sum_eq_zero fun i hi => ?_
          have hij : j ≠ i := fun h => hjS (h ▸ hi)
          simp [hij]
      rw [hexp]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi,
        rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi_lt : i.val < r := (Finset.mem_filter.mp hi).2
      refine ⟨b i, ?_⟩
      ext j
      have h1 : ((coordProjector N r).mat.toEuclideanLin (b i)).ofLp j =
          ((coordProjector N r).mat.mulVec (b i).ofLp) j :=
        congrFun (Matrix.ofLp_toLpLin 2 2 (coordProjector N r).mat (b i)) j
      rw [h1]
      simp only [coordProjector, Matrix.mulVec_diagonal, b, EuclideanSpace.basisFun_apply]
      by_cases hij : j = i
      · subst hij; simp [hi_lt]
      · simp [hij]
  rw [hrange]
  have hli : LinearIndependent ℂ (fun x : S => b x.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hset : b '' (S : Set (Fin N)) = Set.range (fun x : S => b x.1) := by ext v; simp
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe]
  have hS : S = Finset.univ.image (Fin.castLE hrN) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [hS, Finset.card_image_of_injective _ (Fin.castLE_injective hrN), Finset.card_univ,
    Fintype.card_fin]

/-- Symbolic identity `(beta r (N - r))⁻¹ = (N - r) * (N - 1).choose (r - 1)` for `1 ≤ r < N`,
avoiding any kernel reduction of concrete factorials. -/
private theorem inv_beta_nat_eq_choose {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    (ProbabilityTheory.beta (r : ℝ) ((N - r : ℕ) : ℝ))⁻¹ =
      ((N - r : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ) := by
  have hG1 : Real.Gamma (r : ℝ) = (Nat.factorial (r - 1) : ℝ) := by
    rw [show (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hr1, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial]
  have hNr1 : 1 ≤ N - r := by omega
  have hG2 : Real.Gamma ((N - r : ℕ) : ℝ) = (Nat.factorial (N - r - 1) : ℝ) := by
    rw [show ((N - r : ℕ) : ℝ) = ((N - r - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub hNr1, Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
  have hN1 : 1 ≤ N := by omega
  have hG3 : Real.Gamma ((r : ℝ) + ((N - r : ℕ) : ℝ)) = (Nat.factorial (N - 1) : ℝ) := by
    have hsum : (r : ℝ) + ((N - r : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      have : r + (N - r) = (N - 1) + 1 := by omega
      exact_mod_cast this
    rw [hsum, Real.Gamma_nat_eq_factorial]
  rw [ProbabilityTheory.beta, inv_div, hG1, hG2, hG3]
  have hsub : (N - 1) - (r - 1) = N - r := by omega
  have hcho := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ N - 1 by omega)
  rw [hsub] at hcho
  have hfac : Nat.factorial (N - r) = (N - r) * Nat.factorial (N - r - 1) :=
    (Nat.mul_factorial_pred (show N - r ≠ 0 by omega)).symm
  have hchoR : (((N - 1).choose (r - 1) : ℝ) * (Nat.factorial (r - 1) : ℝ) *
      (((N - r : ℕ) : ℝ) * (Nat.factorial (N - r - 1) : ℝ))) = (Nat.factorial (N - 1) : ℝ) := by
    have hmul : (N - 1).choose (r - 1) * Nat.factorial (r - 1) *
        ((N - r) * Nat.factorial (N - r - 1)) = Nat.factorial (N - 1) := by
      rw [← hfac]; exact hcho
    exact_mod_cast hmul
  have hne1 : (Nat.factorial (r - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - 1)
  have hne2 : (Nat.factorial (N - r - 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (N - r - 1)
  rw [div_eq_iff (mul_ne_zero hne1 hne2)]
  linarith

/-- Symbolic Beta tail lower bound proving `exp (-r / 3) < Pr[Beta(r, N - r) ≥ 2 r / N]` when
`r = 500` and `N = 400 * r`, keeping `r` and `N` abstract during exponentiation and Stirling
estimates so the kernel never expands large powers or factorials. -/
private theorem beta_tail_gt_exp_neg_div_three {N r : ℕ} (hr : r = 500) (hN : N = 400 * r) :
    Real.exp (-(r : ℝ) / 3) <
      (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)).real
        (Set.Ici ((1 + 1 : ℝ) * (r : ℝ) / (N : ℝ))) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hrN : r < N := by omega
  have hNr1 : 1 ≤ N - r := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hNr_eq : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  let k : ℕ := r - 1
  let m : ℕ := N - r - 1
  let n : ℕ := N - 1
  have hk_eq : (k : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hm_eq : (m : ℝ) = ((N - r : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub hNr1, Nat.cast_one]
  have hn_eq : (n : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN_eq_r : (N : ℝ) = 400 * (r : ℝ) := by exact_mod_cast hN
  have hr_val : (r : ℝ) = 500 := by exact_mod_cast hr
  let a : ℝ := (2 * (r : ℝ)) / (N : ℝ)
  let p : ℝ := (2 * (r : ℝ) + 1) / (N : ℝ)
  have ha_eq : (1 + 1 : ℝ) * (r : ℝ) / (N : ℝ) = a := by dsimp only [a]; ring
  rw [ha_eq]
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hap : a < p := by
    dsimp only [a, p]
    rw [div_lt_div_iff_of_pos_right hN_pos]
    linarith
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    rw [div_lt_one hN_pos]
    linarith
  have hsub : Set.Icc a p ⊆ Set.Ici a := fun _ ht => ht.1
  have hmono_pdf : ∀ t ∈ Set.Icc a p,
      ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p ≤
        ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hp_lt1
    simp only [ProbabilityTheory.betaPDFReal, hp_pos, hp_lt1, ht0, ht1, and_self, ↓reduceIte]
    have hbeta_pos : 0 < ProbabilityTheory.beta (r : ℝ) ((N - r : ℕ) : ℝ) :=
      ProbabilityTheory.beta_pos hr_pos hNr_pos
    rw [one_div, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hbeta_pos.le)
    rw [← hk_eq, ← hm_eq, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast]
    let g : ℝ → ℝ := fun u => (k : ℝ) * Real.log u + (m : ℝ) * Real.log (1 - u)
    have hg_anti : AntitoneOn g (Set.Icc a p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a p)
      · refine ContinuousOn.add ?_ ?_
        · exact continuousOn_const.mul (Real.continuousOn_log.mono fun u hu =>
            ne_of_gt (lt_of_lt_of_le ha_pos hu.1))
        · exact continuousOn_const.mul (Real.continuousOn_log.comp
            (continuousOn_const.sub continuousOn_id) fun u hu =>
              ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hu.2 hp_lt1)))
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : u ≠ 0 := ne_of_gt (lt_trans ha_pos hu.1)
        have h1u : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hu.2 hp_lt1))
        have hlin : HasDerivAt (fun w : ℝ => 1 - w) (-1) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) using 1
          · funext w; rfl
          · ring
        exact (((Real.hasDerivAt_log hu0).const_mul (k : ℝ)).add
          (((Real.hasDerivAt_log h1u).comp u hlin).const_mul
            (m : ℝ))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := lt_trans ha_pos hu.1
        have h1u : 0 < 1 - u := sub_pos.mpr (lt_trans hu.2 hp_lt1)
        have hlin : HasDerivAt (fun w : ℝ => 1 - w) (-1) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) using 1
          · funext w; rfl
          · ring
        have hd : HasDerivAt g ((k : ℝ) / u - (m : ℝ) / (1 - u)) u := by
          have h1 := (Real.hasDerivAt_log hu0.ne').const_mul (k : ℝ)
          have h2 := ((Real.hasDerivAt_log h1u.ne').comp u hlin).const_mul (m : ℝ)
          have hsum : HasDerivAt g ((k : ℝ) * u⁻¹ + (m : ℝ) * ((1 - u)⁻¹ * -1)) u := h1.add h2
          exact hsum.congr_deriv (by ring)
        rw [hd.deriv, sub_nonpos, div_le_div_iff₀ hu0 h1u]
        have hu_ge : (2 * (r : ℝ)) / (N : ℝ) < u := hu.1
        have hNu : 2 * (r : ℝ) < u * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hu_ge
        nlinarith [hk_eq, hm_eq, hNr_eq]
    have hlog_le : g p ≤ g t := hg_anti ht ⟨hap.le, le_rfl⟩ ht.2
    have hexp := Real.exp_le_exp.mpr hlog_le
    have hge_eq (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
        Real.exp (g u) = u ^ k * (1 - u) ^ m := by
      dsimp only [g]
      rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hu0 k),
        Real.exp_log (pow_pos (sub_pos.mpr hu1) m)]
    rw [hge_eq p hp_pos hp_lt1, hge_eq t ht0 ht1] at hexp
    exact hexp
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasureBeta hr_pos hNr_pos
  have hpdf_nonneg : 0 ≤ ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p :=
    TauCeti.Probability.betaPDFReal_nonneg hr_pos hNr_pos p
  have hlow_box :
      (1 / (N : ℝ)) * ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p ≤
        (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)).real (Set.Ici a) := by
    have hlen : volume (Set.Icc a p) = ENNReal.ofReal (1 / (N : ℝ)) := by
      rw [Real.volume_Icc]
      congr 1; dsimp only [a, p]; ring
    have h1 : ENNReal.ofReal ((1 / (N : ℝ)) *
          ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p) ≤
        (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)) (Set.Ici a) := by
      calc
        ENNReal.ofReal ((1 / (N : ℝ)) *
            ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p)
            = ENNReal.ofReal (ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p) *
                volume (Set.Icc a p) := by
              rw [hlen, ← ENNReal.ofReal_mul hpdf_nonneg, mul_comm]
        _ = ∫⁻ _ in Set.Icc a p,
              ENNReal.ofReal (ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) p) ∂volume :=
              by rw [setLIntegral_const]
        _ ≤ ∫⁻ t in Set.Icc a p,
              ENNReal.ofReal (ProbabilityTheory.betaPDFReal (r : ℝ) ((N - r : ℕ) : ℝ) t) ∂volume :=
              setLIntegral_mono' measurableSet_Icc fun t ht =>
                ENNReal.ofReal_le_ofReal (hmono_pdf t ht)
        _ = (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)) (Set.Icc a p) := by
              rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
                withDensity_apply _ measurableSet_Icc]
        _ ≤ (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)) (Set.Ici a) :=
              measure_mono hsub
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  have hinv_beta := inv_beta_nat_eq_choose hr1 hrN
  have hstirl := stirling_binEntropy_le_choose (n := n) (k := k) (by omega) (by omega)
  refine lt_of_lt_of_le ?_ hlow_box
  simp only [ProbabilityTheory.betaPDFReal, hp_pos, hp_lt1, and_self, ↓reduceIte,
    one_div, hinv_beta]
  rw [← hk_eq, ← hm_eq, Real.rpow_natCast, Real.rpow_natCast]
  have hN_val : (N : ℝ) = 200000 := by linarith
  have hNr_val : ((N - r : ℕ) : ℝ) = 199500 := by linarith
  have hn_val : (n : ℝ) = 199999 := by linarith
  have hk_val : (k : ℝ) = 499 := by linarith
  have hm_val : (m : ℝ) = 199499 := by linarith
  have hnk_eq : (n : ℝ) - (k : ℝ) = ((N - r : ℕ) : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by linarith
  -- Prefactor lower bound matching `stirling_binEntropy_le_choose`.
  have hnk_nat : ((n - k : ℕ) : ℝ) = ((N - r : ℕ) : ℝ) := by
    have : n - k = N - r := by omega
    exact_mod_cast this
  have hpre_ge : Real.exp (-5) ≤
      (N : ℝ)⁻¹ * ((N - r : ℕ) : ℝ) *
        (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 *
          Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
    have hpi_e : (1 / 4 : ℝ) ≤ Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (Real.exp_pos 1))]
      have hsq2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith only [Real.pi_gt_three]
      have he2 : Real.exp 1 ^ 2 ≤ 8 := by
        have h1 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
        have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have h2 : Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1.le 2
        linarith only [h2]
      linarith only [hsq2, he2]
    have hsqrt : (1 / 25 : ℝ) ≤ Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), hnk_nat, hn_val, hk_val, hNr_val]
      norm_num
    have hfrac : (399 / 400 : ℝ) ≤ (N : ℝ)⁻¹ * ((N - r : ℕ) : ℝ) := by
      rw [hN_val, hNr_val]; norm_num
    have hexp5 : Real.exp (-5) ≤ (1 / 120 : ℝ) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h2 : (120 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
      have h3 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      have h4 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      linarith only [h2, h3, h4]
    have hprod1 : (1 / 100 : ℝ) ≤ Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 *
        Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
      calc
        (1 / 100 : ℝ) = (1 / 4) * (1 / 25) := by norm_num
        _ ≤ Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 *
              Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) :=
            mul_le_mul hpi_e hsqrt (by norm_num) (by positivity)
    have hprod2 : Real.exp (-5) ≤ (N : ℝ)⁻¹ * ((N - r : ℕ) : ℝ) * (1 / 100) := by
      linarith only [hfrac, hexp5]
    exact hprod2.trans (mul_le_mul_of_nonneg_left hprod1 (by positivity))
  -- Exponential lower bound via `binEntropy` and `neg_sub_two_sq_le_log_one_sub`.
  have hexp_main :
      Real.exp (-(r : ℝ) / 3 + 5) <
        Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) * p ^ k * (1 - p) ^ m := by
    have hrhs_eq :
        Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) * p ^ k * (1 - p) ^ m =
          Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ)) +
            (k : ℝ) * Real.log p + (m : ℝ) * Real.log (1 - p)) := by
      rw [Real.exp_add, Real.exp_add, ← Real.log_pow, ← Real.log_pow,
        Real.exp_log (pow_pos hp_pos k), Real.exp_log (pow_pos (sub_pos.mpr hp_lt1) m)]
    rw [hrhs_eq]
    apply Real.exp_lt_exp.mpr
    have hbe :
        (n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ)) =
          -(k : ℝ) * Real.log ((k : ℝ) / (n : ℝ)) -
            ((N - r : ℕ) : ℝ) * Real.log (((N - r : ℕ) : ℝ) / (n : ℝ)) := by
      rw [binEntropy_eq]
      have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((N - r : ℕ) : ℝ) / (n : ℝ) := by
        rw [one_sub_div hn_pos.ne', hnk_eq]
      rw [h1sub]
      field_simp [hn_pos.ne']
    rw [hbe]
    have hp_val : p = 1001 / 200000 := by dsimp only [p]; rw [hr_val, hN_val]; norm_num
    have hterm1 : (k : ℝ) * Real.log 2 ≤
        (k : ℝ) * Real.log p - (k : ℝ) * Real.log ((k : ℝ) / (n : ℝ)) := by
      rw [← mul_sub, ← Real.log_div hp_pos.ne' (by positivity)]
      have hge2 : (2 : ℝ) ≤ p / ((k : ℝ) / (n : ℝ)) := by
        rw [hp_val, hk_val, hn_val]; norm_num
      have hlog := Real.log_le_log (by norm_num) hge2
      exact mul_le_mul_of_nonneg_left hlog hk_pos.le
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hterm2 :
        -((r : ℝ) + 5) ≤ (m : ℝ) * Real.log (1 - p) -
          ((N - r : ℕ) : ℝ) * Real.log (((N - r : ℕ) : ℝ) / (n : ℝ)) := by
      have hsplit :
          (m : ℝ) * Real.log (1 - p) -
              ((N - r : ℕ) : ℝ) * Real.log (((N - r : ℕ) : ℝ) / (n : ℝ)) =
            (m : ℝ) * Real.log ((1 - p) / (((N - r : ℕ) : ℝ) / (n : ℝ))) -
              Real.log (((N - r : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Real.log_div (sub_pos.mpr hp_lt1).ne' (by positivity), hm_val, hNr_val]
        ring
      rw [hsplit]
      have hlog_neg : Real.log (((N - r : ℕ) : ℝ) / (n : ℝ)) ≤ 0 :=
        Real.log_nonpos (by positivity) (by rw [hNr_val, hn_val]; norm_num)
      let u : ℝ := 502 / 199500
      have hratio : 1 - u ≤ (1 - p) / (((N - r : ℕ) : ℝ) / (n : ℝ)) := by
        dsimp only [u]; rw [hp_val, hNr_val, hn_val]; norm_num
      have hlog_lb := (neg_sub_two_sq_le_log_one_sub (u := u) (by dsimp only [u]; norm_num)
        (by dsimp only [u]; norm_num)).trans (Real.log_le_log (by dsimp only [u]; norm_num) hratio)
      rw [hm_val, hr_val]
      have hmu : -(500 + 5 : ℝ) ≤ (199499 : ℝ) * (-u - 2 * u ^ 2) := by
        dsimp only [u]; norm_num
      have hmul_log : (199499 : ℝ) * (-u - 2 * u ^ 2) ≤
          (199499 : ℝ) * Real.log ((1 - p) / (((N - r : ℕ) : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_lb (by norm_num)
      linarith only [hmu, hmul_log, hlog_neg]
    have ht1_num : (499 : ℝ) * 0.693 < (k : ℝ) * Real.log 2 := by
      rw [hk_val]; linarith only [hlog2]
    rw [hr_val] at hterm2 ⊢
    linarith only [hterm1, hterm2, ht1_num]
  have hcomb :
      Real.exp (-(r : ℝ) / 3) <
        ((N : ℝ)⁻¹ * ((N - r : ℕ) : ℝ) *
          (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 *
            Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))))) *
        (Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) * p ^ k * (1 - p) ^ m) := by
    have heq : Real.exp (-(r : ℝ) / 3) = Real.exp (-5) * Real.exp (-(r : ℝ) / 3 + 5) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hpre_ge (Real.exp_pos _).le)
      (mul_lt_mul_of_pos_left hexp_main (lt_of_lt_of_le (Real.exp_pos _) hpre_ge))
  have hfinal_le :
      ((N : ℝ)⁻¹ * ((N - r : ℕ) : ℝ) *
          (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 *
            Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))))) *
        (Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) * p ^ k * (1 - p) ^ m) ≤
      (N : ℝ)⁻¹ * (((N - r : ℕ) : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ m) := by
    have hmul := mul_le_mul_of_nonneg_left hstirl
      (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹ * ((N - r : ℕ) : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (by positivity : (0 : ℝ) ≤ p ^ k * (1 - p) ^ m)
    linarith only [hmul2]
  exact lt_of_lt_of_le hcomb hfinal_le

/-- **Refutation of the literal constant in Lemma `lem:randomproj`** (`commcomp-v7.tex:649-655`):
for the genuine rank-`500` projective measurement `P = coordProjector 200000 500` in `ℂ^{200000}`
and `δ = 1 ≥ 0`,
`Pr_{ψ ~ Haar}[⟨ψ|P|ψ⟩ ≥ (1 + 1) * (500 / 200000)] > exp (-500 / 3)`.
(The literal constant `1 / 3` fails near `δ = 1` because the exact exponent from Bennett et al. is
`1 - log 2 ≈ 0.30685 < 1 / 3`; see `lem_randomproj_repaired` for the sharp repair.) -/
theorem lem_randomproj_literal_false :
    let N : ℕ := 200000
    let r : ℕ := 500
    let P : ProjectiveMeasurement N := coordProjector N r
    P.rank = r ∧
    Real.exp (-(r : ℝ) / 3) <
      (complexHaarSphere N).real
        {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          (1 + 1 : ℝ) * (r : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} := by
  set N : ℕ := 200000
  set r : ℕ := 500
  set P : ProjectiveMeasurement N := coordProjector N r
  have hr_eq : P.rank = r := coordProjector_rank (by omega)
  refine ⟨hr_eq, ?_⟩
  have hlaw := haar_acceptProb_law P (by omega) (by omega)
  rw [hr_eq] at hlaw
  have hmeas_acc := P.measurable_acceptProb
  have hprob_eq :
      (complexHaarSphere N).real
          {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
            (1 + 1 : ℝ) * (r : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} =
        (ProbabilityTheory.betaMeasure (r : ℝ) ((N - r : ℕ) : ℝ)).real
          (Set.Ici ((1 + 1 : ℝ) * (r : ℝ) / (N : ℝ))) := by
    simp only [Measure.real, ← hlaw, Measure.map_apply hmeas_acc measurableSet_Ici]
    rfl
  rw [hprob_eq]
  exact beta_tail_gt_exp_neg_div_three rfl rfl

/-! ### Exact Bennett et al. bound and sharp repaired Lemma `lem:randomproj` -/

/-- Exact Chernoff bound for `Beta(a, b)` via Gamma-ratio representation
(`map_div_add_gammaMeasure`): for `a, b > 0` and `δ ≥ 0`,
`Pr[Beta(a, b) ≥ (1 + δ) * a / (a + b)] ≤ exp (-a * (δ - log (1 + δ)))`. -/
theorem betaMeasure_tail_le_exp {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) :
    (ProbabilityTheory.betaMeasure a b).real (Set.Ici ((1 + δ) * a / (a + b))) ≤
      Real.exp (-a * (δ - Real.log (1 + δ))) := by
  set p : ℝ := (1 + δ) * a / (a + b)
  by_cases hp1 : 1 ≤ p
  · -- When `p ≥ 1`, `Beta(a, b)` is supported on `(0, 1)`, so `Pr[Beta(a, b) ≥ p] = 0`.
    have hzero : (ProbabilityTheory.betaMeasure a b) (Set.Ici p) = 0 := by
      rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ measurableSet_Ici]
      refine setLIntegral_eq_zero measurableSet_Ici fun x hx => ?_
      have hnot : ¬ (0 < x ∧ x < 1) := fun h => not_lt.mpr (hp1.trans (Set.mem_Ici.mp hx)) h.2
      simp [ProbabilityTheory.betaPDFReal, hnot]
    rw [Measure.real, hzero, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  push Not at hp1
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let μ₁ := ProbabilityTheory.gammaMeasure a 1
  let μ₂ := ProbabilityTheory.gammaMeasure b 1
  have : IsProbabilityMeasure μ₁ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha one_pos
  have : IsProbabilityMeasure μ₂ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb one_pos
  have hbeta_eq : (μ₁.prod μ₂).map (fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) =
      ProbabilityTheory.betaMeasure a b :=
    TauCeti.Probability.map_div_add_gammaMeasure ha hb one_pos
  -- Choose `t = δ / ((1 + δ) * (1 - p)) ≥ 0` so `t * (1 - p) = δ / (1 + δ) < 1`.
  let t : ℝ := δ / ((1 + δ) * (1 - p))
  have ht0 : 0 ≤ t := by positivity
  have ht1p : t * (1 - p) = δ / (1 + δ) := by
    dsimp only [t]; field_simp [(by linarith : (1 + δ : ℝ) ≠ 0), h1p.ne']
  have ht1p_lt : t * (1 - p) < 1 := by
    rw [ht1p, div_lt_one (by linarith)]; linarith
  have hntp_lt : -(t * p) < 1 := by linarith [mul_nonneg ht0 hp_pos.le]
  have hint1 : Integrable (fun x : ℝ => Real.exp ((t * (1 - p)) * x)) μ₁ :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha one_pos ht1p_lt
  have hint2 : Integrable (fun y : ℝ => Real.exp ((-(t * p)) * y)) μ₂ :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hb one_pos hntp_lt
  have hmgf1 : ∫ x, Real.exp ((t * (1 - p)) * x) ∂μ₁ = (1 - t * (1 - p)) ^ (-a) := by
    have h := TauCeti.Probability.mgf_id_gammaMeasure ha one_pos ht1p_lt
    simpa [mgf, μ₁] using h
  have hmgf2 : ∫ y, Real.exp ((-(t * p)) * y) ∂μ₂ = (1 + t * p) ^ (-b) := by
    have h := TauCeti.Probability.mgf_id_gammaMeasure hb one_pos hntp_lt
    simpa [mgf, μ₂, sub_neg_eq_add] using h
  have hprod_int : Integrable (fun z : ℝ × ℝ => Real.exp (t * ((1 - p) * z.1 - p * z.2)))
      (μ₁.prod μ₂) := by
    have heq : (fun z : ℝ × ℝ => Real.exp (t * ((1 - p) * z.1 - p * z.2))) =
        fun z => Real.exp ((t * (1 - p)) * z.1) * Real.exp ((-(t * p)) * z.2) := by
      funext z; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact hint1.mul_prod hint2
  have hprod_val :
      ∫ z : ℝ × ℝ, Real.exp (t * ((1 - p) * z.1 - p * z.2)) ∂(μ₁.prod μ₂) =
        (1 - t * (1 - p)) ^ (-a) * (1 + t * p) ^ (-b) := by
    have heq : (fun z : ℝ × ℝ => Real.exp (t * ((1 - p) * z.1 - p * z.2))) =
        fun z => Real.exp ((t * (1 - p)) * z.1) * Real.exp ((-(t * p)) * z.2) := by
      funext z; rw [← Real.exp_add]; congr 1; ring
    rw [heq,
      MeasureTheory.integral_prod_mul (f := fun x : ℝ => Real.exp ((t * (1 - p)) * x))
        (g := fun y : ℝ => Real.exp ((-(t * p)) * y)),
      hmgf1, hmgf2]
  -- On `{z | z.1 > 0 ∧ z.2 > 0 ∧ p ≤ z.1 / (z.1 + z.2)}`, `(1 - p) z.1 - p z.2 ≥ 0`, so `exp ≥ 1`.
  have hpos_ae : ∀ᵐ z : ℝ × ℝ ∂(μ₁.prod μ₂), 0 < z.1 ∧ 0 < z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_gammaMeasure a 1)).and
      (Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_gammaMeasure b 1))
  let E : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) ⁻¹' Set.Ici p
  have hE_meas : MeasurableSet E :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) measurableSet_Ici
  have hpre_eq : (ProbabilityTheory.betaMeasure a b).real (Set.Ici p) = (μ₁.prod μ₂).real E := by
    rw [Measure.real, Measure.real, ← hbeta_eq,
      Measure.map_apply (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 / (z.1 + z.2))
        measurableSet_Ici]
  have hmarkov : (μ₁.prod μ₂).real E ≤
      ∫ z : ℝ × ℝ, Real.exp (t * ((1 - p) * z.1 - p * z.2)) ∂(μ₁.prod μ₂) := by
    calc
      (μ₁.prod μ₂).real E = ∫ _ in E, (1 : ℝ) ∂(μ₁.prod μ₂) := by simp
      _ ≤ ∫ z in E, Real.exp (t * ((1 - p) * z.1 - p * z.2)) ∂(μ₁.prod μ₂) := by
            refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top _ _))
              hprod_int.integrableOn ?_
            filter_upwards [ae_restrict_of_ae hpos_ae, ae_restrict_mem hE_meas] with z ⟨hz1,
              hz2⟩ hzE
            have hdiv : p ≤ z.1 / (z.1 + z.2) := hzE
            have hsum_pos : 0 < z.1 + z.2 := add_pos hz1 hz2
            have hlin : p * (z.1 + z.2) ≤ z.1 := (le_div_iff₀ hsum_pos).mp hdiv
            have hdiff : 0 ≤ (1 - p) * z.1 - p * z.2 := by linarith
            exact Real.one_le_exp (mul_nonneg ht0 hdiff)
      _ ≤ ∫ z : ℝ × ℝ, Real.exp (t * ((1 - p) * z.1 - p * z.2)) ∂(μ₁.prod μ₂) :=
            setIntegral_le_integral hprod_int (.of_forall fun _ => (Real.exp_pos _).le)
  rw [hpre_eq]
  refine hmarkov.trans ?_
  rw [hprod_val]
  -- Simplify `(1 - t (1 - p)) ^ (-a) * (1 + t p) ^ (-b) ≤ exp (-a (δ - log (1 + δ)))`.
  have hfac1 : (1 - t * (1 - p)) ^ (-a) = Real.exp (a * Real.log (1 + δ)) := by
    rw [ht1p, show 1 - δ / (1 + δ) =
      (1 + δ)⁻¹ by field_simp [(by linarith : (1 + δ : ℝ) ≠ 0)]; ring,
      Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv,
      Real.rpow_def_of_pos (by linarith), mul_comm]
  have h1tp : (1 + t * p)⁻¹ = 1 - δ * a / b := by
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have h1δ : (1 + δ : ℝ) ≠ 0 := by linarith
    have h1p_eq : 1 - p = (b - δ * a) / (a + b) := by
      dsimp only [p]; field_simp [hab]; ring
    have hb_sub : 0 < b - δ * a := by
      have : 0 < (b - δ * a) / (a + b) := h1p_eq ▸ h1p
      exact (div_pos_iff_of_pos_right (add_pos ha hb)).mp this
    have htp : t * p = δ * a / (b - δ * a) := by
      dsimp only [t, p]
      rw [h1p_eq]
      field_simp [hab, h1δ, hb_sub.ne']
    rw [htp]
    field_simp [hb.ne', hb_sub.ne']
    ring
  have hfac2 : (1 + t * p) ^ (-b) ≤ Real.exp (-a * δ) := by
    have h1tp_pos : 0 < 1 + t * p := by linarith [mul_nonneg ht0 hp_pos.le]
    have hbase : 0 < 1 - δ * a / b := by rw [← h1tp]; positivity
    rw [Real.rpow_neg h1tp_pos.le, ← Real.inv_rpow h1tp_pos.le, h1tp]
    have hle : 1 - δ * a / b ≤ Real.exp (-(δ * a / b)) := by
      linarith [Real.add_one_le_exp (-(δ * a / b))]
    calc
      (1 - δ * a / b) ^ b ≤ (Real.exp (-(δ * a / b))) ^ b :=
        Real.rpow_le_rpow hbase.le hle hb.le
      _ = Real.exp (-a * δ) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp [hb.ne']
  calc
    (1 - t * (1 - p)) ^ (-a) * (1 + t * p) ^ (-b)
        ≤ Real.exp (a * Real.log (1 + δ)) * Real.exp (-a * δ) := by
          rw [hfac1]; gcongr
    _ = Real.exp (-a * (δ - Real.log (1 + δ))) := by
          rw [← Real.exp_add]; congr 1; ring

/-- **Exact Bennett et al. bound** (`commcomp-v7.tex:649-655`, cited source):
for any rank-`r` projective measurement `P` on `ℂ^N` (`1 ≤ r ≤ N`) and any `δ ≥ 0`,
`Pr_{ψ ~ Haar}[⟨ψ|P|ψ⟩ ≥ (1 + δ) r / N] ≤ exp (-r (δ - log (1 + δ)))`. -/
theorem bennett_randomproj_bound {N : ℕ} (P : ProjectiveMeasurement N)
    (hr1 : 1 ≤ P.rank) (hrN : P.rank ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (complexHaarSphere N).real
        {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          (1 + δ) * (P.rank : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} ≤
      Real.exp (-(P.rank : ℝ) * (δ - Real.log (1 + δ))) := by
  have hN1 : 1 ≤ N := le_trans hr1 hrN
  have : IsProbabilityMeasure (complexHaarSphere N) := isProbabilityMeasure_complexHaarSphere hN1
  rcases eq_or_lt_of_le hrN with heq | hlt
  · -- When `P.rank = N`, `P.acceptProb ψ ≤ 1`: trivial for `δ = 0`, empty event for `δ > 0`.
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simp only [add_zero, Real.log_one, sub_self, mul_zero, Real.exp_zero]
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    · have hempty :
          {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
            (1 + δ) * (P.rank : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} = ∅ := by
        ext ψ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hratio : (1 + δ) * (P.rank : ℝ) / (N : ℝ) = 1 + δ := by
          rw [heq, mul_div_cancel_right₀ _ hNpos.ne']
        rw [hratio]
        -- `P.acceptProb ψ ≤ ‖ψ‖² = 1` because every eigenvalue of `P` is `≤ 1`.
        have hle1 : P.acceptProb ψ.1 ≤ 1 := by
          let b := P.isHermitian.eigenvectorBasis
          have hexp : ψ.1 = ∑ j : Fin N, b.repr ψ.1 j • b j := (b.sum_repr ψ.1).symm
          have hinner :
              @inner ℂ (EuclideanSpace ℂ (Fin N)) _ ψ.1 (P.mat.toEuclideanLin ψ.1) =
                ∑ j : Fin N, (P.isHermitian.eigenvalues j : ℂ) * (‖b.repr ψ.1 j‖ : ℂ) ^ 2 := by
            conv_lhs => rw [hexp]
            rw [map_sum]
            simp_rw [map_smul, show ∀ j, b j = P.isHermitian.eigenvectorBasis j from fun _ => rfl,
              P.isHermitian.toEuclideanLin_eigenvectorBasis]
            simpa using P.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis
              (fun j => b.repr ψ.1 j)
          have hre : P.acceptProb ψ.1 =
              ∑ j : Fin N, P.isHermitian.eigenvalues j * ‖b.repr ψ.1 j‖ ^ 2 := by
            rw [ProjectiveMeasurement.acceptProb_eq_inner_re, hinner, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hc : (P.isHermitian.eigenvalues j : ℂ) * (‖b.repr ψ.1 j‖ : ℂ) ^ 2 =
                ((P.isHermitian.eigenvalues j * ‖b.repr ψ.1 j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            rw [hc, Complex.ofReal_re]
          rw [hre]
          calc
            ∑ j : Fin N, P.isHermitian.eigenvalues j * ‖b.repr ψ.1 j‖ ^ 2
                ≤ ∑ j : Fin N, 1 * ‖b.repr ψ.1 j‖ ^ 2 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rcases P.eigenvalues_eq_zero_or_one j with h0 | h1
                  · rw [h0, zero_mul, one_mul]; positivity
                  · rw [h1]
            _ = ‖b.repr ψ.1‖ ^ 2 := by
                  simp_rw [one_mul]
                  exact (EuclideanSpace.norm_sq_eq (b.repr ψ.1)).symm
            _ = ‖ψ.1‖ ^ 2 := by rw [b.repr.norm_map]
            _ = 1 := by rw [mem_sphere_zero_iff_norm.mp ψ.2, one_pow]
        linarith
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  · have hlaw := haar_acceptProb_law P hr1 hlt
    have hmeas_acc := P.measurable_acceptProb
    have hprob_eq :
        (complexHaarSphere N).real
            {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
              (1 + δ) * (P.rank : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} =
          (ProbabilityTheory.betaMeasure (P.rank : ℝ) ((N - P.rank : ℕ) : ℝ)).real
            (Set.Ici ((1 + δ) * (P.rank : ℝ) / ((P.rank : ℝ) + ((N - P.rank : ℕ) : ℝ)))) := by
      have hsumN : (P.rank : ℝ) + ((N - P.rank : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hrN
      rw [hsumN]
      simp only [Measure.real, ← hlaw, Measure.map_apply hmeas_acc measurableSet_Ici]
      rfl
    rw [hprob_eq]
    exact betaMeasure_tail_le_exp (by exact_mod_cast hr1) (by exact_mod_cast Nat.sub_pos_of_lt hlt)
      hδ

/-- Elementary sharp lower bound on `δ - log (1 + δ)` for all `δ ≥ 0`:
`(1 - log 2) * δ² ≤ δ - log (1 + δ)` for `0 ≤ δ ≤ 1`, and
`(1 - log 2) * δ ≤ δ - log (1 + δ)` for `1 ≤ δ`. -/
theorem sub_log_one_add_ge_sharp {δ : ℝ} (hδ : 0 ≤ δ) :
    (if δ ≤ 1 then (1 - Real.log 2) * δ ^ 2 else (1 - Real.log 2) * δ) ≤
      δ - Real.log (1 + δ) := by
  by_cases h1 : δ ≤ 1
  · simp only [h1, ↓reduceIte]
    -- Show `f(u) = u - log (1 + u) - (1 - log 2) * u² ≥ 0` on `[0, 1]`.
    -- Its derivative `f'(u) = u * (1 / (1 + u) - 2 (1 - log 2))` is `≥ 0` on `[0, u₀]` and
    -- `≤ 0` on `[u₀, 1]` where `u₀ = 1 / (2 (1 - log 2)) - 1 ∈ (0, 1)`, so `min` is at `0` or `1`!
    let c : ℝ := 1 - Real.log 2
    have hc_pos : 0 < c := by dsimp only [c]; linarith [Real.log_two_lt_d9]
    let u₀ : ℝ := (2 * c)⁻¹ - 1
    have hu₀_pos : 0 < u₀ := by
      have h2c : 2 * c < 1 := by dsimp only [c]; linarith [Real.log_two_gt_d9]
      have hinv : 1 < (2 * c)⁻¹ := one_lt_inv₀ (by positivity) |>.mpr h2c
      dsimp only [u₀]; linarith
    have hu₀_lt1 : u₀ < 1 := by
      have h2c : (1 / 2 : ℝ) < 2 * c := by dsimp only [c]; linarith [Real.log_two_lt_d9]
      have hinv : (2 * c)⁻¹ < 2 := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        linarith
      dsimp only [u₀]; linarith
    let f : ℝ → ℝ := fun u => u - Real.log (1 + u) - c * u ^ 2
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      refine ((continuousOn_id.sub ?_).sub (continuousOn_const.mul (continuousOn_id.pow 2)))
      exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun u hu => ne_of_gt (by linarith [hu.1])
    have hf_deriv (u : ℝ) (hu : 0 ≤ u) :
        HasDerivAt f (u * ((1 + u)⁻¹ - 2 * c)) u := by
      have h1u : 1 + u ≠ 0 := by linarith
      have hlin : HasDerivAt (fun w : ℝ => 1 + w) 1 u := by
        convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u) using 1
        · funext w; rfl
        · ring
      have hd1 := hasDerivAt_id u
      have hd2 := (Real.hasDerivAt_log h1u).comp u hlin
      have hd3 := ((hasDerivAt_pow 2 u).const_mul c)
      have hsum : HasDerivAt f (1 - (1 + u)⁻¹ * 1 - c * ((2 : ℕ) * u ^ (2 - 1))) u :=
        (hd1.sub hd2).sub hd3
      exact hsum.congr_deriv (by push_cast; field_simp [h1u]; ring)
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 0 := by dsimp only [f, c]; norm_num
    by_cases hle : δ ≤ u₀
    · have hmono : MonotoneOn f (Set.Icc 0 u₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u₀)
        · exact hf_cont.mono (Set.Icc_subset_Icc_right hu₀_lt1.le)
        · intro u hu
          rw [interior_Icc] at hu
          exact (hf_deriv u hu.1.le).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hf_deriv u hu.1.le).deriv]
          have h1u : 1 + u ≤ (2 * c)⁻¹ := by dsimp only [u₀] at hu; linarith [hu.2]
          have hinv : 2 * c ≤ (1 + u)⁻¹ := by
            rw [le_inv_comm₀ (by positivity) (by linarith [hu.1])]
            exact h1u
          exact mul_nonneg hu.1.le (sub_nonneg.mpr hinv)
      have := hmono ⟨le_rfl, hu₀_pos.le⟩ ⟨hδ, hle⟩ hδ
      rw [hf0] at this
      dsimp only [f, c] at this; linarith
    · push Not at hle
      have hanti : AntitoneOn f (Set.Icc u₀ 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u₀ 1)
        · exact hf_cont.mono (Set.Icc_subset_Icc_left hu₀_pos.le)
        · intro u hu
          rw [interior_Icc] at hu
          exact (hf_deriv u (hu₀_pos.le.trans hu.1.le)).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hf_deriv u (hu₀_pos.le.trans hu.1.le)).deriv]
          have h1u : (2 * c)⁻¹ ≤ 1 + u := by dsimp only [u₀] at hu; linarith [hu.1]
          have hinv : (1 + u)⁻¹ ≤ 2 * c := by
            rw [inv_le_comm₀ (by linarith [hu.1, hu₀_pos]) (by positivity)]
            exact h1u
          exact mul_nonpos_of_nonneg_of_nonpos (hu₀_pos.le.trans hu.1.le) (sub_nonpos.mpr hinv)
      have := hanti ⟨hle.le, h1⟩ ⟨hu₀_lt1.le, le_rfl⟩ h1
      rw [hf1] at this
      dsimp only [f, c] at this; linarith
  · simp only [h1, ↓reduceIte]
    push Not at h1
    let g : ℝ → ℝ := fun u => u - Real.log (1 + u) - (1 - Real.log 2) * u
    have hg1 : g 1 = 0 := by dsimp only [g]; norm_num
    have hmono : MonotoneOn g (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · refine ((continuousOn_id.sub ?_).sub (continuousOn_const.mul continuousOn_id))
        exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
          fun u hu => ne_of_gt (by linarith [Set.mem_Ici.mp hu])
      · intro u hu
        rw [interior_Ici] at hu
        have h1u : 1 + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
        have hlin : HasDerivAt (fun w : ℝ => 1 + w) 1 u := by
          convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u) using 1
          · funext w; rfl
          · ring
        exact (((hasDerivAt_id u).sub ((Real.hasDerivAt_log h1u).comp u hlin)).sub
          ((hasDerivAt_id u).const_mul (1 - Real.log 2))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu1 : 1 < u := Set.mem_Ioi.mp hu
        have h1u : 1 + u ≠ 0 := by linarith
        have hlin : HasDerivAt (fun w : ℝ => 1 + w) 1 u := by
          convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u) using 1
          · funext w; rfl
          · ring
        have hd : HasDerivAt g (Real.log 2 - (1 + u)⁻¹) u := by
          have hsum : HasDerivAt g (1 - (1 + u)⁻¹ * 1 - (1 - Real.log 2) * 1) u :=
            ((hasDerivAt_id u).sub ((Real.hasDerivAt_log h1u).comp u hlin)).sub
              ((hasDerivAt_id u).const_mul (1 - Real.log 2))
          exact hsum.congr_deriv (by ring)
        rw [hd.deriv]
        have hinv : (1 + u)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        linarith [Real.log_two_gt_d9]
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h1.le) h1.le
    rw [hg1] at this
    dsimp only [g] at this; linarith

/-- **Sharp repaired Lemma `lem:randomproj`** (`commcomp-v7.tex:649-655`):
for any rank-`r` projective measurement `P` on `ℂ^N` (`1 ≤ r ≤ N`) and any `δ ≥ 0`,
`Pr_{ψ ~ Haar}[⟨ψ|P|ψ⟩ ≥ (1 + δ) r / N] ≤ exp (-r (1 - log 2) δ²)` for `0 ≤ δ ≤ 1`, and
`≤ exp (-r (1 - log 2) δ)` for `δ ≥ 1` (with `1 - log 2 > 3 / 10`). -/
theorem lem_randomproj_repaired {N : ℕ} (P : ProjectiveMeasurement N)
    (hr1 : 1 ≤ P.rank) (hrN : P.rank ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (complexHaarSphere N).real
        {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          (1 + δ) * (P.rank : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} ≤
      if δ ≤ 1 then Real.exp (-(P.rank : ℝ) * (1 - Real.log 2) * δ ^ 2)
      else Real.exp (-(P.rank : ℝ) * (1 - Real.log 2) * δ) := by
  have h := bennett_randomproj_bound P hr1 hrN hδ
  have hsh := sub_log_one_add_ge_sharp hδ
  refine h.trans ?_
  by_cases h1 : δ ≤ 1
  · simp only [h1, ↓reduceIte] at hsh ⊢
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) P.rank])
  · simp only [h1, ↓reduceIte] at hsh ⊢
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) P.rank])

/-- Clean numerical corollary of `lem_randomproj_repaired` with constant `3 / 10` (`< 1 - log 2`)
for all `δ ≥ 0`. -/
theorem lem_randomproj_three_tenths {N : ℕ} (P : ProjectiveMeasurement N)
    (hr1 : 1 ≤ P.rank) (hrN : P.rank ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (complexHaarSphere N).real
        {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          (1 + δ) * (P.rank : ℝ) / (N : ℝ) ≤ P.acceptProb ψ.1} ≤
      if δ ≤ 1 then Real.exp (-(P.rank : ℝ) * δ ^ 2 * (3 / 10))
      else Real.exp (-(P.rank : ℝ) * δ * (3 / 10)) := by
  have h := lem_randomproj_repaired P hr1 hrN hδ
  have hc : (3 / 10 : ℝ) ≤ 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hrc : (P.rank : ℝ) * (3 / 10) ≤ (P.rank : ℝ) * (1 - Real.log 2) :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  refine h.trans ?_
  by_cases h1 : δ ≤ 1
  · simp only [h1, ↓reduceIte]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  · simp only [h1, ↓reduceIte]
    exact Real.exp_le_exp.mpr (by nlinarith)

end Papers.arxiv_1612_06546
