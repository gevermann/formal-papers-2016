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
public import Papers.arxiv_1612_06546.HaarProjection
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Chi.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dimension-Doubling Embeddings and Subspace Projections (Appendix A)

This module provides the linear-algebraic embedding and projection helpers used by Raz's `O(√N)`
classical protocol for Vector in Subspace (`Papers.arxiv_1612_06546.VectorInSubspace`):

- `embedState` and `embedMeas`: embed `(ψ, M)` from `ℂ^N` into `ℂ^{2N}` with `rank(embedMeas M) = N`
  while preserving `⟨ψ|M|ψ⟩`.
- `ProjectiveMeasurement.compl`: orthogonal complement measurement `I - M`.
- `ProjectiveMeasurement.acceptProb_eq_norm_sq`, `norm_apply_le`, `acceptProb_add_smul`: norm and
  bilinear expansion identities for projective measurements.
- `complexToRealIso_inner`: real inner product equals the real part of the complex inner product.
- `exists_dominating_proj_on_orth`: dominates the restriction of a rank-`N` projection to
  `(span ℂ {ψ})ᗮ` by a rank-`N` projection on `ℂ^{2N - 1}`.
-/

open MeasureTheory ProbabilityTheory Cslib Cslib.Communication
open scoped ENNReal NNReal Matrix

public section

namespace Papers.arxiv_1612_06546

/-! ### Dimension doubling and measurement complement -/

/-- Embed a unit vector `ψ ∈ ℂ^N` into the first `N` coordinates of `ℂ^{2N}`. -/
noncomputable def embedState {N : ℕ}
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 :=
  ⟨WithLp.toLp 2 fun i : Fin (2 * N) => if h : i.val < N then ψ.1.ofLp ⟨i.val, h⟩ else 0, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin (2 * N) =>
          if h : i.val < N then ψ.1.ofLp ⟨i.val, h⟩ else 0)‖ ^ 2 = ‖ψ.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let S : Finset (Fin (2 * N)) := Finset.univ.filter fun i => i.val < N
      rw [← Finset.sum_add_sum_compl S]
      have hzero : ∑ i ∈ Sᶜ, ‖(if h : i.val < N then ψ.1.ofLp ⟨i.val, h⟩ else 0)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ (i.val < N) := by simpa [S] using hi
        simp [hnot]
      rw [hzero, add_zero]
      have hS : S = Finset.univ.image (Fin.castLE (show N ≤ 2 * N by omega)) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
    rw [h1, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin (2 * N) =>
      if h : i.val < N then ψ.1.ofLp ⟨i.val, h⟩ else 0))]⟩

/-- Embed a projective measurement `M` on `ℂ^N` into `ℂ^{2N}` by padding the lower-right `N × N`
block with `N - M.rank` ones on the diagonal, ensuring `rank = N` while preserving acceptance
probabilities on `embedState ψ`. -/
noncomputable def embedMeas {N : ℕ} (M : ProjectiveMeasurement N) :
    ProjectiveMeasurement (2 * N) where
  mat := Matrix.of fun i j : Fin (2 * N) =>
    if hi : i.val < N then
      if hj : j.val < N then M.mat ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j ∧ i.val - N < N - M.rank then (1 : ℂ) else 0
  isHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hi : i.val < N <;> by_cases hj : j.val < N
    · simp only [hi, hj, ↓reduceDIte]
      have h := congrFun (congrFun M.isHermitian.eq ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.conjTranspose_apply] using h
    · simp only [hi, hj, ↓reduceDIte]
      have hne : j ≠ i := fun h => hj (h ▸ hi)
      simp [hne]
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hne]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij
        by_cases hlt : i.val - N < N - M.rank <;> simp [hlt]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
  mul_self := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i.val < N <;> by_cases hj : j.val < N
    · simp only [hi, hj, ↓reduceDIte]
      let S : Finset (Fin (2 * N)) := Finset.univ.filter fun k => k.val < N
      rw [← Finset.sum_add_sum_compl S]
      have hzero :
          ∑ k ∈ Sᶜ,
              (if hk : k.val < N then M.mat ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
              (if hk : k.val < N then M.mat ⟨k.val, hk⟩ ⟨j.val, hj⟩ else
                if k = j ∧ k.val - N < N - M.rank then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : ¬ (k.val < N) := by simpa [S] using hk
        simp [hnot]
      rw [hzero, add_zero]
      have hS : S = Finset.univ.image (Fin.castLE (show N ≤ 2 * N by omega)) := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
        · rintro ⟨r, rfl⟩; exact r.2
      rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
      have hmul := congrFun (congrFun M.mul_self ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.mul_apply] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [r.2]
    · simp only [hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < N
      · simp [hk]
      · simp [hk]
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < N
      · have hne : i ≠ k := fun h => hi (h ▸ hk)
        simp [hk, hne]
      · have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [hk, hkj]
    · simp only [hi, hj, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          by_cases hlt : i.val - N < N - M.rank <;> simp [hi, hlt]
        · simp [hi, hij]
      · intro k _ hki
        have hne : i ≠ k := Ne.symm hki
        simp [hne]
      · simp

/-- `embedMeas M` preserves the acceptance probability of `embedState ψ`. -/
theorem embedMeas_acceptProb {N : ℕ} (M : ProjectiveMeasurement N)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    (embedMeas M).acceptProb (embedState ψ).1 = M.acceptProb ψ.1 := by
  rw [ProjectiveMeasurement.acceptProb_eq, ProjectiveMeasurement.acceptProb_eq]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  let S : Finset (Fin (2 * N)) := Finset.univ.filter fun k => k.val < N
  have hS : S = Finset.univ.image (Fin.castLE (show N ≤ 2 * N by omega)) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
    · rintro ⟨r, rfl⟩; exact r.2
  rw [← Finset.sum_add_sum_compl S]
  have hzero_out :
      ∑ i ∈ Sᶜ, star ((embedState ψ).1.ofLp i) *
          (∑ j : Fin (2 * N), (embedMeas M).mat i j * (embedState ψ).1.ofLp j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ (i.val < N) := by simpa [S] using hi
    simp [embedState, hnot]
  rw [hzero_out, add_zero, hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [embedState, WithLp.ofLp_toLp, Fin.val_castLE, i.2, ↓reduceDIte]
  congr 1
  rw [← Finset.sum_add_sum_compl S]
  have hzero_in :
      ∑ j ∈ Sᶜ, (embedMeas M).mat (Fin.castLE (show N ≤ 2 * N by omega) i) j *
          (if h : j.val < N then ψ.1.ofLp ⟨j.val, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : ¬ (j.val < N) := by simpa [S] using hj
    simp [hnot]
  rw [hzero_in, add_zero, hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [embedMeas, i.2, j.2]

/-- `embedMeas M` has exact rank `N` inside `ℂ^{2N}`. -/
theorem embedMeas_rank {N : ℕ} (M : ProjectiveMeasurement N) :
    (embedMeas M).rank = N := by
  have hr_le : M.rank ≤ N := by
    rw [ProjectiveMeasurement.rank_eq]
    have h := Submodule.finrank_le (LinearMap.range M.mat.toEuclideanLin)
    simpa using h
  -- Embed `ℂ^N` into the first `N` coordinates via a `ℂ`-linear isometry `ι₁`.
  let ι₁ : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 * N)) :=
    { toFun := fun v => WithLp.toLp 2 fun i : Fin (2 * N) =>
        if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0
      map_add' := fun u v => by
        ext i; by_cases hi : i.val < N <;> simp [hi]
      map_smul' := fun c v => by
        ext i; by_cases hi : i.val < N <;> simp [hi]
      norm_map' := fun v => by
        have hsq : ‖WithLp.toLp 2 (fun i : Fin (2 * N) =>
              if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          let S : Finset (Fin (2 * N)) := Finset.univ.filter fun i => i.val < N
          rw [← Finset.sum_add_sum_compl S]
          have h0 : ∑ i ∈ Sᶜ, ‖(if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0)‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hnot : ¬ (i.val < N) := by simpa [S] using hi
            simp [hnot]
          rw [h0, add_zero]
          have hS : S = Finset.univ.image (Fin.castLE (show N ≤ 2 * N by omega)) := by
            ext i
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
            · rintro ⟨j, rfl⟩; exact j.2
          rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [j.2]
        change ‖WithLp.toLp 2 (fun i : Fin (2 * N) =>
          if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0)‖ = ‖v‖
        nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (fun i : Fin (2 * N) =>
          if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0))] }
  let S₁ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) :=
    (LinearMap.range M.mat.toEuclideanLin).map ι₁.toLinearMap
  let b := EuclideanSpace.basisFun (Fin (2 * N)) ℂ
  let idx₂ : Finset (Fin (2 * N)) :=
    Finset.univ.filter fun i => ¬ (i.val < N) ∧ i.val - N < N - M.rank
  let S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) :=
    Submodule.span ℂ (b '' (idx₂ : Set (Fin (2 * N))))
  have hrange : LinearMap.range (embedMeas M).mat.toEuclideanLin = S₁ ⊔ S₂ := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      let φ₁ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i : Fin N =>
        φ.ofLp ⟨i.val, by omega⟩
      have hdecomp : (embedMeas M).mat.toEuclideanLin φ =
          ι₁ (M.mat.toEuclideanLin φ₁) + ∑ i ∈ idx₂, φ.ofLp i • b i := by
        ext k
        simp only [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
        by_cases hk : k.val < N
        · have hk_not : k ∉ idx₂ := by simp [idx₂, hk]
          have hsum2 : ∑ i ∈ idx₂, φ.ofLp i * (if k = i then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : k ≠ i := fun h => hk_not (h ▸ hi)
            simp [hne]
          rw [hsum2, add_zero]
          simp only [ι₁, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
            hk, ↓reduceDIte, Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.mulVec,
            dotProduct]
          let S : Finset (Fin (2 * N)) := Finset.univ.filter fun j => j.val < N
          rw [← Finset.sum_add_sum_compl S]
          have h0 : ∑ j ∈ Sᶜ, (embedMeas M).mat k j * φ.ofLp j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnot : ¬ (j.val < N) := by simpa [S] using hj
            simp [embedMeas, hk, hnot]
          rw [h0, add_zero]
          have hS : S = Finset.univ.image (Fin.castLE (show N ≤ 2 * N by omega)) := by
            ext j
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
            · rintro ⟨r, rfl⟩; exact r.2
          rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [embedMeas, hk, r.2, φ₁, Fin.castLE]
        · simp only [ι₁, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
            hk, ↓reduceDIte, zero_add]
          rw [Finset.sum_eq_single k]
          · by_cases hlt : k.val - N < N - M.rank
            · have hk_mem : k ∈ idx₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hlt⟩
              rw [Finset.sum_eq_single k]
              · simp [embedMeas, hk, hlt]
              · intro i _ hik; simp [Ne.symm hik]
              · intro h; exact absurd hk_mem h
            · have hk_not : k ∉ idx₂ := by simp [idx₂, hlt]
              simp only [embedMeas, Matrix.of_apply, hk, ↓reduceDIte, hlt, and_false, ite_false,
                zero_mul]
              symm
              refine Finset.sum_eq_zero fun i hi => ?_
              have hne : k ≠ i := fun h => hk_not (h ▸ hi)
              simp [hne]
          · intro j _ hjk
            simp [embedMeas, hk, Ne.symm hjk]
          · simp
      rw [hdecomp]
      refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨φ₁, rfl⟩) ?_
      exact Submodule.sum_mem S₂ fun i hi =>
        Submodule.smul_mem S₂ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨ι₁ v, ?_⟩
        ext k
        simp only [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ι₁,
          LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        by_cases hk : k.val < N
        · simp only [hk, ↓reduceDIte]
          let S : Finset (Fin (2 * N)) := Finset.univ.filter fun j => j.val < N
          rw [← Finset.sum_add_sum_compl S]
          have h0 : ∑ j ∈ Sᶜ, (embedMeas M).mat k j *
              (if h : j.val < N then v.ofLp ⟨j.val, h⟩ else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnot : ¬ (j.val < N) := by simpa [S] using hj
            simp [hnot]
          rw [h0, add_zero]
          have hS : S = Finset.univ.image (Fin.castLE (show N ≤ 2 * N by omega)) := by
            ext j
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
            · rintro ⟨r, rfl⟩; exact r.2
          rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [embedMeas, hk, r.2]
        · simp only [hk, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j.val < N
          · have hne : k ≠ j := fun h => hk (h ▸ hj)
            simp [embedMeas, hk, hne]
          · simp [hj]
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨b i, ?_⟩
        ext k
        simp only [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, b,
          EuclideanSpace.basisFun_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hki : k = i
          · subst hki; simp [embedMeas, hi1, hi2]
          · by_cases hk : k.val < N
            · simp [embedMeas, hk, hi1, hki]
            · simp [embedMeas, hk, hki]
        · intro j _ hji; simp [hji]
        · simp
  have hdisj : Disjoint S₁ S₂ := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := hx1
    have hsupp : ∀ k : Fin (2 * N), k.val < N → (ι₁ v).ofLp k = 0 := by
      -- Every element of `S₂` vanishes on coordinates `< N`.
      have hS2 : ∀ y ∈ S₂, ∀ k : Fin (2 * N), k.val < N → y.ofLp k = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, hi, rfl⟩ := hz
          have hi1 : ¬ (i.val < N) := (Finset.mem_filter.mp hi).2.1
          intro k hk
          have hne : k ≠ i := fun h => hi1 (h ▸ hk)
          simp [b, EuclideanSpace.basisFun_apply, hne]
        | zero => intro _ _; simp
        | add a b _ _ ha hb => intro k hk; simp [ha k hk, hb k hk]
        | smul c a _ ha => intro k hk; simp [ha k hk]
      exact hS2 _ hx2
    ext k
    by_cases hk : k.val < N
    · exact hsupp k hk
    · simp [ι₁, hk]
  have hdim1 : Module.finrank ℂ S₁ = M.rank := by
    rw [ProjectiveMeasurement.rank_eq]
    have hcomp :
        LinearMap.range (ι₁.toLinearMap.comp (LinearMap.range M.mat.toEuclideanLin).subtype) =
          S₁ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hcomp]
    exact (LinearEquiv.ofInjective
      (ι₁.toLinearMap.comp (LinearMap.range M.mat.toEuclideanLin).subtype)
      (ι₁.injective.comp Subtype.val_injective)).finrank_eq.symm
  have hdim2 : Module.finrank ℂ S₂ = N - M.rank := by
    have hli : LinearIndependent ℂ (fun x : idx₂ => b x.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hset : b '' (idx₂ : Set (Fin (2 * N))) = Set.range (fun x : idx₂ => b x.1) := by
      ext v; simp
    rw [show S₂ = Submodule.span ℂ (Set.range fun x : idx₂ => b x.1) by rw [← hset],
      finrank_span_eq_card hli, Fintype.card_coe]
    let f : Fin (N - M.rank) → Fin (2 * N) := fun j => ⟨N + j.val, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab => by
      ext; have := congrArg Fin.val hab; dsimp only [f] at this; omega
    have hidx : idx₂ = Finset.univ.image f := by
      ext i
      simp only [idx₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨i.val - N, h2⟩, ?_⟩
        ext; simp; omega
      · rintro ⟨j, rfl⟩
        exact ⟨by simp, by simp [j.2]⟩
    rw [hidx, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hdisj.eq_bot, finrank_bot, add_zero, hdim1, hdim2] at hsup
  rw [ProjectiveMeasurement.rank_eq, hrange, hsup]
  omega

/-- Orthogonal complement projective measurement `I - M`. -/
def ProjectiveMeasurement.compl {N : ℕ} (M : ProjectiveMeasurement N) :
    ProjectiveMeasurement N where
  mat := 1 - M.mat
  isHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, M.isHermitian.eq]
  mul_self := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, M.mul_self]
    abel

/-- `M.compl.acceptProb ψ = 1 - M.acceptProb ψ` for every unit vector `ψ`. -/
theorem ProjectiveMeasurement.compl_acceptProb {N : ℕ} (M : ProjectiveMeasurement N)
    {ψ : EuclideanSpace ℂ (Fin N)} (hψ : ‖ψ‖ = 1) :
    M.compl.acceptProb ψ = 1 - M.acceptProb ψ := by
  rw [ProjectiveMeasurement.acceptProb_eq, ProjectiveMeasurement.acceptProb_eq,
    ProjectiveMeasurement.compl, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    Complex.sub_re]
  have h1 : (star ψ.ofLp ⬝ᵥ ψ.ofLp).re = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hψ] at h
    have hre := congrArg Complex.re h
    simpa using hre
  rw [h1]

/-- `M.compl.rank = N - M.rank`. -/
theorem ProjectiveMeasurement.compl_rank {N : ℕ} (M : ProjectiveMeasurement N) :
    M.compl.rank = N - M.rank := by
  have hker : LinearMap.range M.compl.mat.toEuclideanLin =
      LinearMap.ker M.mat.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      ext i
      have h0 : M.mat * (1 - M.mat) = 0 := by
        rw [mul_sub, mul_one, M.mul_self, sub_self]
      have hmul : M.mat *ᵥ ((1 - M.mat) *ᵥ v.ofLp) = 0 := by
        rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
      change (M.mat.toEuclideanLin (M.compl.mat.toEuclideanLin v)).ofLp i = 0
      rw [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.ofLp_toLpLin 2 2,
        Matrix.toLin'_apply]
      exact congrFun hmul i
    · intro v hv
      refine ⟨v, ?_⟩
      have hmv : M.mat.toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv
      ext i
      have hi : (M.mat *ᵥ v.ofLp) i = 0 := by
        simpa [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply] using
          congrFun (congrArg WithLp.ofLp hmv) i
      simp [ProjectiveMeasurement.compl, Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, hi]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mat.toEuclideanLin
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := by simp
  rw [hdim] at hrn
  rw [ProjectiveMeasurement.rank_eq, ProjectiveMeasurement.rank_eq, hker]
  omega

/-- Acceptance probability of any projective measurement on any vector `ψ` equals `‖M ψ‖²`. -/
theorem ProjectiveMeasurement.acceptProb_eq_norm_sq {N : ℕ} (M : ProjectiveMeasurement N)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    M.acceptProb ψ = ‖M.mat.toEuclideanLin ψ‖ ^ 2 := by
  have hinner_eq : star ψ.ofLp ⬝ᵥ (M.mat *ᵥ ψ.ofLp) =
      star (M.mat *ᵥ ψ.ofLp) ⬝ᵥ (M.mat *ᵥ ψ.ofLp) := by
    have hhm : M.matᴴ * M.mat = M.mat := by rw [M.isHermitian.eq, M.mul_self]
    calc
      star ψ.ofLp ⬝ᵥ (M.mat *ᵥ ψ.ofLp)
          = star ψ.ofLp ⬝ᵥ ((M.matᴴ * M.mat) *ᵥ ψ.ofLp) := by rw [hhm]
      _ = star ψ.ofLp ⬝ᵥ (M.matᴴ *ᵥ (M.mat *ᵥ ψ.ofLp)) := by rw [Matrix.mulVec_mulVec]
      _ = (star ψ.ofLp ᵥ* M.matᴴ) ⬝ᵥ (M.mat *ᵥ ψ.ofLp) := by rw [Matrix.dotProduct_mulVec]
      _ = star (M.mat *ᵥ ψ.ofLp) ⬝ᵥ (M.mat *ᵥ ψ.ofLp) := by
            congr 1
            ext i
            simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
              Matrix.mulVec, star_sum, star_mul', mul_comm]
  rw [ProjectiveMeasurement.acceptProb_eq, hinner_eq, EuclideanSpace.norm_sq_eq, dotProduct,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- For any projective measurement `M` and any vector `ψ`, `‖M ψ‖ ≤ ‖ψ‖`. -/
theorem ProjectiveMeasurement.norm_apply_le {N : ℕ} (M : ProjectiveMeasurement N)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖M.mat.toEuclideanLin ψ‖ ≤ ‖ψ‖ := by
  have hsub : M.acceptProb ψ + M.compl.acceptProb ψ = ‖ψ‖ ^ 2 := by
    rw [ProjectiveMeasurement.acceptProb_eq, ProjectiveMeasurement.acceptProb_eq,
      ProjectiveMeasurement.compl, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      Complex.sub_re]
    have hre' : (star ψ.ofLp ⬝ᵥ ψ.ofLp).re = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    linarith only [hre']
  have h1 := M.acceptProb_eq_norm_sq ψ
  have h2 := M.compl.acceptProb_eq_norm_sq ψ
  have hsq : ‖M.mat.toEuclideanLin ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    nlinarith [sq_nonneg ‖M.compl.mat.toEuclideanLin ψ‖]
  nlinarith [norm_nonneg (M.mat.toEuclideanLin ψ), norm_nonneg ψ]

/-- Expansion of `M.acceptProb (α • ψ + β • φ)` for `α : ℂ`, `β : ℝ`. -/
theorem ProjectiveMeasurement.acceptProb_add_smul {N : ℕ} (M : ProjectiveMeasurement N)
    (α : ℂ) (β : ℝ) (ψ φ : EuclideanSpace ℂ (Fin N)) :
    M.acceptProb (α • ψ + (β : ℂ) • φ) =
      ‖α‖ ^ 2 * M.acceptProb ψ +
        2 * β * (star α * @inner ℂ (EuclideanSpace ℂ (Fin N)) _ (M.mat.toEuclideanLin ψ) φ).re +
        β ^ 2 * M.acceptProb φ := by
  have hacc (u : EuclideanSpace ℂ (Fin N)) :
      M.acceptProb u = (@inner ℂ (EuclideanSpace ℂ (Fin N)) _ u (M.mat.toEuclideanLin u)).re :=
    M.acceptProb_eq_inner_re u
  have hsym (u v : EuclideanSpace ℂ (Fin N)) :
      @inner ℂ (EuclideanSpace ℂ (Fin N)) _ u (M.mat.toEuclideanLin v) =
        @inner ℂ (EuclideanSpace ℂ (Fin N)) _ (M.mat.toEuclideanLin u) v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm v.ofLp, Matrix.ofLp_toLpLin 2 2, Matrix.ofLp_toLpLin 2 2]
    change star u.ofLp ⬝ᵥ (M.mat *ᵥ v.ofLp) = star (M.mat *ᵥ u.ofLp) ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec]
    congr 1
    ext i
    simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrFun (congrFun M.isHermitian.eq j) i
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h, mul_comm]
  rw [hacc, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, Complex.add_re]
  have h1 : (starRingEnd ℂ α * (α * @inner ℂ _ _ ψ (M.mat.toEuclideanLin ψ))).re =
      ‖α‖ ^ 2 * M.acceptProb ψ := by
    have hmul : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj' α
    rw [← mul_assoc, hmul, Complex.re_ofReal_mul, hacc]
  have h4 : ((β : ℂ) * ((β : ℂ) * @inner ℂ _ _ φ (M.mat.toEuclideanLin φ))).re =
      β ^ 2 * M.acceptProb φ := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq, hacc]
  have h23 :
      (starRingEnd ℂ α * ((β : ℂ) * @inner ℂ _ _ ψ (M.mat.toEuclideanLin φ))).re +
        ((β : ℂ) * (α * @inner ℂ _ _ φ (M.mat.toEuclideanLin ψ))).re =
      2 * β * (star α * @inner ℂ _ _ (M.mat.toEuclideanLin ψ) φ).re := by
    rw [hsym ψ φ]
    have hconj : @inner ℂ _ _ φ (M.mat.toEuclideanLin ψ) =
        starRingEnd ℂ (@inner ℂ _ _ (M.mat.toEuclideanLin ψ) φ) :=
      (inner_conj_symm φ (M.mat.toEuclideanLin ψ)).symm
    rw [hconj]
    have ha : starRingEnd ℂ α * ((β : ℂ) * @inner ℂ _ _ (M.mat.toEuclideanLin ψ) φ) =
        (β : ℂ) * (star α * @inner ℂ _ _ (M.mat.toEuclideanLin ψ) φ) := by
      rw [Complex.star_def]; ring
    have hb : (β : ℂ) * (α * starRingEnd ℂ (@inner ℂ _ _ (M.mat.toEuclideanLin ψ) φ)) =
        (β : ℂ) * starRingEnd ℂ (star α * @inner ℂ _ _ (M.mat.toEuclideanLin ψ) φ) := by
      simp [map_mul]
    rw [ha, hb, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re]
    ring
  linarith

/-! ### Complex-to-real inner product and orthogonal splitting of Haar measure -/

/-- `complexToRealIso m` sends the real inner product to the real part of the complex inner
product. -/
theorem complexToRealIso_inner {m : ℕ} (φ ψ : EuclideanSpace ℂ (Fin m)) :
    @inner ℝ (EuclideanSpace ℝ (Fin m × Fin 2)) _
        (complexToRealIso m φ) (complexToRealIso m ψ) =
      (@inner ℂ (EuclideanSpace ℂ (Fin m)) _ φ ψ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp only [complexToRealIso_apply, one_ne_zero, ↓reduceIte, RCLike.inner_apply,
    conj_trivial, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Projection of a projective measurement `M` onto a subspace `W = (span ℂ {ψ})ᗮ` is dominated by
a projective measurement `Q` of rank `N` on `ℂ^{2N - 1}` whenever `M.rank = N`. -/
theorem exists_dominating_proj_on_orth {N : ℕ} (hN : 1 ≤ N)
    (M : ProjectiveMeasurement (2 * N)) (hMrank : M.rank = N)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (J : EuclideanSpace ℂ (Fin (2 * N - 1)) ≃ₗᵢ[ℂ] (Submodule.span ℂ {ψ.1})ᗮ) :
    ∃ Q : ProjectiveMeasurement (2 * N - 1),
      Q.rank = N ∧ ∀ η : EuclideanSpace ℂ (Fin (2 * N - 1)),
        M.acceptProb (J η).1 ≤ Q.acceptProb η := by
  classical
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) := (Submodule.span ℂ {ψ.1})ᗮ
  let R_M : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) := LinearMap.range M.mat.toEuclideanLin
  let S : Submodule ℂ W := R_M.map W.orthogonalProjectionOnto.toLinearMap
  let S' : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N - 1))) := S.map J.symm.toLinearMap
  have hS'_dim : Module.finrank ℂ S' ≤ N := by
    calc
      Module.finrank ℂ S' = Module.finrank ℂ S := J.symm.toLinearEquiv.finrank_map_eq S
      _ ≤ Module.finrank ℂ R_M := Submodule.finrank_map_le _ _
      _ = N := by rw [← ProjectiveMeasurement.rank_eq M, hMrank]
  -- Enlarge `S'` to a subspace `T` of exact dimension `N` inside `ℂ^{2N - 1}`.
  let bS := stdOrthonormalBasis ℂ S'
  let vS : Fin (Module.finrank ℂ S') → EuclideanSpace ℂ (Fin (2 * N - 1)) := fun i => (bS i).1
  have hvS : Orthonormal ℂ vS := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact bS.orthonormal.1 i
    · exact bS.orthonormal.2 hij
  let s : Set (Fin (2 * N - 1)) := {i | i.val < Module.finrank ℂ S'}
  let vExt : Fin (2 * N - 1) → EuclideanSpace ℂ (Fin (2 * N - 1)) :=
    fun i => if h : i.val < Module.finrank ℂ S' then vS ⟨i.val, h⟩ else 0
  have hvExt : Orthonormal ℂ (s.domRestrict vExt) := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · have hi' : i.val < Module.finrank ℂ S' := hi
      simp only [Set.domRestrict_apply, vExt, hi', ↓reduceDIte]
      exact hvS.1 ⟨i.val, hi'⟩
    · have hi' : i.val < Module.finrank ℂ S' := hi
      have hj' : j.val < Module.finrank ℂ S' := hj
      simp only [Set.domRestrict_apply, vExt, hi', hj', ↓reduceDIte]
      apply hvS.2
      intro heq
      apply hij
      exact Subtype.ext (Fin.ext (congrArg (Fin.val (n := Module.finrank ℂ S')) heq))
  obtain ⟨B, hB⟩ := hvExt.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hBv (i : Fin (Module.finrank ℂ S')) : B ⟨i.val, by omega⟩ = vS i := by
    have hmem : (⟨i.val, by omega⟩ : Fin (2 * N - 1)) ∈ s := i.2
    simpa [vExt, i.2] using hB ⟨i.val, by omega⟩ hmem
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N - 1))) :=
    Submodule.span ℂ (B '' {i : Fin (2 * N - 1) | i.val < N})
  have hS'_le_T : S' ≤ T := by
    intro x hx
    have hexp : (⟨x, hx⟩ : S') = ∑ i : Fin (Module.finrank ℂ S'), bS.repr ⟨x, hx⟩ i • bS i :=
      (bS.sum_repr ⟨x, hx⟩).symm
    have hx_eq : x = ∑ i : Fin (Module.finrank ℂ S'), bS.repr ⟨x, hx⟩ i • vS i := by
      have := congrArg Subtype.val hexp
      simpa [vS] using this
    rw [hx_eq]
    refine Submodule.sum_mem T fun i _ => Submodule.smul_mem T _ ?_
    rw [← hBv i]
    exact Submodule.subset_span ⟨⟨i.val, by omega⟩, by change i.val < N; omega, rfl⟩
  -- Build `Q` directly in the orthonormal basis `B`: `Q = ∑_{i < N} |B i⟩⟨B i|`.
  let QmatB : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℂ :=
    Matrix.of fun r c => ∑ i : Fin (2 * N - 1) with i.val < N,
      (B i).ofLp r * star ((B i).ofLp c)
  have hQ_herm : QmatB.IsHermitian := by
    ext r c
    simp only [Matrix.conjTranspose_apply, QmatB, Matrix.of_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQ_apply (η : EuclideanSpace ℂ (Fin (2 * N - 1))) :
      QmatB.toEuclideanLin η = ∑ i : Fin (2 * N - 1) with i.val < N,
        @inner ℂ _ _ (B i) η • B i := by
    ext r
    simp only [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, QmatB,
      Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Pi.star_apply]
    ring
  have hQ_idem : QmatB * QmatB = QmatB := by
    ext r c
    have hlin : QmatB.toEuclideanLin (QmatB.toEuclideanLin
        (EuclideanSpace.basisFun (Fin (2 * N - 1)) ℂ c)) =
        QmatB.toEuclideanLin (EuclideanSpace.basisFun (Fin (2 * N - 1)) ℂ c) := by
      conv_lhs => arg 2; rw [hQ_apply]
      conv_rhs => rw [hQ_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_smul, hQ_apply, Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq_to_K, B.orthonormal.1 i]; simp
      · intro j _ hji
        rw [B.orthonormal.2 hji, zero_smul]
      · intro h; exact absurd hi h
    have hr := congrFun (congrArg WithLp.ofLp hlin) r
    simp only [Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply, Matrix.mulVec_mulVec] at hr
    simpa [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      PiLp.single_apply] using hr
  let Q : ProjectiveMeasurement (2 * N - 1) := ⟨QmatB, hQ_herm, hQ_idem⟩
  have hQ_range : LinearMap.range Q.mat.toEuclideanLin = T := by
    apply le_antisymm
    · rintro _ ⟨η, rfl⟩
      rw [show Q.mat = QmatB from rfl, hQ_apply]
      refine Submodule.sum_mem T fun i hi => Submodule.smul_mem T _ ?_
      exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨B i, ?_⟩
      rw [show Q.mat = QmatB from rfl, hQ_apply, Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq_to_K, B.orthonormal.1 i]; simp
      · intro j _ hji; rw [B.orthonormal.2 hji, zero_smul]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) h
  have hQ_rank : Q.rank = N := by
    rw [ProjectiveMeasurement.rank_eq, hQ_range]
    let idxN : Finset (Fin (2 * N - 1)) := Finset.univ.filter fun i => i.val < N
    have hli : LinearIndependent ℂ (fun x : idxN => B x.1) :=
      B.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hset : B '' {i : Fin (2 * N - 1) | i.val < N} = Set.range (fun x : idxN => B x.1) := by
      ext v; simp [idxN]
    rw [show T = Submodule.span ℂ (Set.range fun x : idxN => B x.1) by rw [← hset],
      finrank_span_eq_card hli, Fintype.card_coe]
    have hidx : idxN = Finset.univ.image (Fin.castLE (show N ≤ 2 * N - 1 by omega)) := by
      ext i
      simp only [idxN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hidx, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨Q, hQ_rank, fun η => ?_⟩
  -- Decompose `η = Q η + (η - Q η)`; show `η - Q η ∈ S'ᗮ`, hence `M (J (η - Q η)) = 0`!
  have hrem_orth : η - Q.mat.toEuclideanLin η ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro t ht
    induction ht using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      rw [inner_sub_right, show Q.mat = QmatB from rfl, hQ_apply, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq_to_K, B.orthonormal.1 i]; simp
      · intro j _ hji; rw [B.orthonormal.2 (Ne.symm hji), mul_zero]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) h
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have hM_rem_zero : M.mat.toEuclideanLin (J (η - Q.mat.toEuclideanLin η)).1 = 0 := by
    -- Show `J (η - Q η) ⊥ R_M`, so `‖M (J (η - Q η))‖² = 0`.
    have hinner0 : @inner ℂ _ _ (J (η - Q.mat.toEuclideanLin η)).1
        (M.mat.toEuclideanLin (J (η - Q.mat.toEuclideanLin η)).1) = 0 := by
      set u : EuclideanSpace ℂ (Fin (2 * N)) :=
        M.mat.toEuclideanLin (J (η - Q.mat.toEuclideanLin η)).1
      have hu_mem : u ∈ R_M := ⟨_, rfl⟩
      have hproj_mem : J.symm (W.orthogonalProjectionOnto u) ∈ S' :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hu_mem)
      have hT_mem : J.symm (W.orthogonalProjectionOnto u) ∈ T := hS'_le_T hproj_mem
      have horth : @inner ℂ _ _ (J.symm (W.orthogonalProjectionOnto u))
          (η - Q.mat.toEuclideanLin η) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hT_mem hrem_orth
      have h1 : @inner ℂ _ _ (W.orthogonalProjectionOnto u) (J (η - Q.mat.toEuclideanLin η)) =
        0 := by
        have := J.symm.inner_map_map (W.orthogonalProjectionOnto u) (J (η - Q.mat.toEuclideanLin η))
        rw [J.symm_apply_apply] at this
        exact this.symm.trans horth
      have h2 : @inner ℂ _ _ u (J (η - Q.mat.toEuclideanLin η)).1 = 0 := by
        have hdecomp : u = (W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin (2 * N))) +
            (u - W.starProjection u) := by
          change u = W.starProjection u + (u - W.starProjection u)
          abel
        rw [hdecomp, inner_add_left]
        have hsub_orth : u - W.starProjection u ∈ Wᗮ :=
          Submodule.sub_starProjection_mem_orthogonal u
        have h3 : @inner ℂ _ _ (u - W.starProjection u) (J (η - Q.mat.toEuclideanLin η)).1 = 0 := by
          exact Submodule.inner_left_of_mem_orthogonal (J (η - Q.mat.toEuclideanLin η)).2 hsub_orth
        rw [h3, add_zero]
        exact h1
      rw [← inner_conj_symm, h2, map_zero]
    have hacc0 : M.acceptProb (J (η - Q.mat.toEuclideanLin η)).1 = 0 := by
      rw [M.acceptProb_eq_inner_re, hinner0, Complex.zero_re]
    rw [M.acceptProb_eq_norm_sq] at hacc0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hacc0)
  have hM_eq : M.mat.toEuclideanLin (J η).1 =
      M.mat.toEuclideanLin (J (Q.mat.toEuclideanLin η)).1 := by
    have hsplit : (J η).1 = (J (Q.mat.toEuclideanLin η)).1 +
        (J (η - Q.mat.toEuclideanLin η)).1 := by
      have : J η = J (Q.mat.toEuclideanLin η) + J (η - Q.mat.toEuclideanLin η) := by
        rw [← map_add, add_sub_cancel]
      exact congrArg Subtype.val this
    rw [hsplit, map_add, hM_rem_zero, add_zero]
  rw [M.acceptProb_eq_norm_sq, Q.acceptProb_eq_norm_sq, hM_eq]
  have hle : ‖M.mat.toEuclideanLin (J (Q.mat.toEuclideanLin η)).1‖ ≤
      ‖(J (Q.mat.toEuclideanLin η)).1‖ :=
    M.norm_apply_le _
  have hJnorm : ‖(J (Q.mat.toEuclideanLin η)).1‖ = ‖Q.mat.toEuclideanLin η‖ := by
    change ‖J (Q.mat.toEuclideanLin η)‖ = ‖Q.mat.toEuclideanLin η‖
    exact J.norm_map _
  rw [hJnorm] at hle
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)]; exact hle)

/-! ### One-way binary encoding protocol and `argmax` index selector -/

/-- One-way communication protocol in which Alice sends a `k`-bit string `s x` and Bob outputs
`g (s x) y` (total depth `≤ k + 1`). -/
def sendBitsAndDecide {X Y : Type*} :
    (k : ℕ) → (X → BitString k) → (BitString k → Y → Bool) → Protocol X Y Bool
  | 0, _, g => .bob (fun y => g Fin.elim0 y) (.output false) (.output true)
  | k + 1, s, g =>
      .alice (fun x => s x 0)
        (sendBitsAndDecide k (fun x i => s x i.succ) fun r y => g (Fin.cons false r) y)
        (sendBitsAndDecide k (fun x i => s x i.succ) fun r y => g (Fin.cons true r) y)

/-- Running `sendBitsAndDecide k s g` on `(x, y)` returns `g (s x) y`. -/
theorem sendBitsAndDecide_run {X Y : Type*} :
    ∀ (k : ℕ) (s : X → BitString k) (g : BitString k → Y → Bool) (x : X) (y : Y),
      (sendBitsAndDecide k s g).run x y = g (s x) y
  | 0, s, g, x, y => by
      have hs : s x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hs]
      simp only [sendBitsAndDecide, Protocol.run]
      cases g Fin.elim0 y <;> rfl
  | k + 1, s, g, x, y => by
      simp only [sendBitsAndDecide, Protocol.run]
      cases h0 : s x 0
      · simp only [Bool.cond_false]
        rw [sendBitsAndDecide_run k]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp
      · simp only [Bool.cond_true]
        rw [sendBitsAndDecide_run k]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp

/-- `sendBitsAndDecide k s g` communicates at most `k + 1` bits. -/
theorem sendBitsAndDecide_depth_le {X Y : Type*} :
    ∀ (k : ℕ) (s : X → BitString k) (g : BitString k → Y → Bool),
      (sendBitsAndDecide k s g).depth ≤ k + 1
  | 0, _, _ => by simp [sendBitsAndDecide, Protocol.depth]
  | k + 1, s, g => by
      simp only [sendBitsAndDecide, Protocol.depth]
      have h0 := sendBitsAndDecide_depth_le k (fun x i => s x i.succ)
        fun r y => g (Fin.cons false r) y
      have h1 := sendBitsAndDecide_depth_le k (fun x i => s x i.succ)
        fun r y => g (Fin.cons true r) y
      omega

/-- Encode a natural number `< 2 ^ k` into its `k`-bit binary representation. -/
def natToBits (k n : ℕ) : BitString k :=
  fun i => n.testBit i.val

/-- Decode a `k`-bit string back to a natural number `< 2 ^ k`. -/
def bitsToNat : ∀ {k : ℕ}, BitString k → ℕ
  | 0, _ => 0
  | k + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin k => b i.succ)

/-- Decoding a `k`-bit encoding of `n < 2 ^ k` recovers `n`. -/
theorem bitsToNat_natToBits : ∀ (k n : ℕ), n < 2 ^ k → bitsToNat (natToBits k n) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | k + 1, n, hn => by
      simp only [bitsToNat, natToBits, Fin.val_zero]
      have hshift : (fun i : Fin k => n.testBit i.succ.val) = natToBits k (n / 2) := by
        funext i
        simp [natToBits, Nat.testBit_div_two]
      rw [hshift, bitsToNat_natToBits k (n / 2) (by rw [pow_succ'] at hn; omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp only [Nat.testBit_zero, h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [Nat.testBit_zero, h1, decide_true, ↓reduceIte]
        omega

/-- Deterministic `argmax` index selector over `K ≥ 1` real scores (breaking ties by smallest
index). -/
noncomputable def argmaxIdx {K : ℕ} (hK : 1 ≤ K) (score : Fin K → ℝ) : Fin K := by
  classical
  have hne : (Finset.univ.filter fun j : Fin K => ∀ k : Fin K, score k ≤ score j).Nonempty := by
    have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ score huniv
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hj k (Finset.mem_univ _)⟩⟩
  exact (Finset.univ.filter fun j : Fin K => ∀ k : Fin K, score k ≤ score j).min' hne

/-- Every score is bounded above by the score at `argmaxIdx hK score`. -/
theorem argmaxIdx_ge {K : ℕ} (hK : 1 ≤ K) (score : Fin K → ℝ) (k : Fin K) :
    score k ≤ score (argmaxIdx hK score) := by
  classical
  have hne : (Finset.univ.filter fun j : Fin K => ∀ r : Fin K, score r ≤ score j).Nonempty := by
    have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ score huniv
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hj r (Finset.mem_univ _)⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2 k

/-- Characterization of `argmaxIdx hK score = i`: `i` maximizes `score`, and every strictly smaller
index fails to maximize `score`. -/
theorem argmaxIdx_eq_iff {K : ℕ} (hK : 1 ≤ K) (score : Fin K → ℝ) (i : Fin K) :
    argmaxIdx hK score = i ↔
      (∀ k : Fin K, score k ≤ score i) ∧ ∀ k : Fin K, k < i → ∃ l : Fin K, score k < score l := by
  classical
  let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K => ∀ k : Fin K, score k ≤ score j
  have hne : S.Nonempty := by
    have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ score huniv
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hj k (Finset.mem_univ _)⟩⟩
  change S.min' hne = i ↔ (∀ k, score k ≤ score i) ∧ ∀ k < i, ∃ l, score k < score l
  constructor
  · intro hmin
    refine ⟨(Finset.mem_filter.mp (hmin ▸ Finset.min'_mem S hne)).2, fun k hki => ?_⟩
    have hk_not : k ∉ S := fun hk => not_le.mpr hki (hmin ▸ Finset.min'_le S k hk)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hk_not
    exact hk_not
  · rintro ⟨hi_max, hlt_not⟩
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max⟩
    apply le_antisymm (Finset.min'_le S i hi_mem)
    by_contra hlt
    push Not at hlt
    obtain ⟨l, hl⟩ := hlt_not (S.min' hne) hlt
    have hmin_max := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2 l
    linarith only [hl, hmin_max]

/-- Measurability of the bad-acceptance event for `argmaxIdx` over `K` complex unit vectors. -/
theorem argmax_bad_measurableSet {m K : ℕ} (hK : 1 ≤ K)
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) (Me : ProjectiveMeasurement m) :
    MeasurableSet
      {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 |
        (1 / 2 : ℝ) ≤ Me.acceptProb
          (ω (argmaxIdx hK fun j =>
            ‖@inner ℂ (EuclideanSpace ℂ (Fin m)) _ (ω j).1 ψe.1‖ ^ 2)).1} := by
  have hacc_meas : Measurable fun φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 =>
      Me.acceptProb φ.1 := Me.measurable_acceptProb
  have hscore_meas (j : Fin K) :
      Measurable fun ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 =>
        ‖@inner ℂ (EuclideanSpace ℂ (Fin m)) _ (ω j).1 ψe.1‖ ^ 2 := by
    have hcont : Continuous fun φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 =>
        ‖@inner ℂ (EuclideanSpace ℂ (Fin m)) _ φ.1 ψe.1‖ ^ 2 :=
      ((Continuous.inner continuous_subtype_val continuous_const).norm).pow 2
    exact hcont.measurable.comp (measurable_pi_apply j)
  have hargmax_meas (i : Fin K) :
      MeasurableSet {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 |
        argmaxIdx hK (fun j => ‖@inner ℂ _ _ (ω j).1 ψe.1‖ ^ 2) = i} := by
    have heq : {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 |
          argmaxIdx hK (fun j => ‖@inner ℂ _ _ (ω j).1 ψe.1‖ ^ 2) = i} =
        (⋂ k : Fin K, {ω | ‖@inner ℂ _ _ (ω k).1 ψe.1‖ ^ 2 ≤ ‖@inner ℂ _ _ (ω i).1 ψe.1‖ ^ 2}) ∩
        (⋂ (k : Fin K) (_ : k < i),
          ⋃ l : Fin K, {ω | ‖@inner ℂ _ _ (ω k).1 ψe.1‖ ^ 2 < ‖@inner ℂ _ _ (ω l).1 ψe.1‖ ^ 2})
            := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      exact argmaxIdx_eq_iff hK (fun j => ‖@inner ℂ _ _ (ω j).1 ψe.1‖ ^ 2) i
    rw [heq]
    refine (MeasurableSet.iInter fun k => measurableSet_le (hscore_meas k) (hscore_meas i)).inter ?_
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact MeasurableSet.iUnion fun l => measurableSet_lt (hscore_meas k) (hscore_meas l)
  have hsplit :
      {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 |
        (1 / 2 : ℝ) ≤ Me.acceptProb
          (ω (argmaxIdx hK fun j => ‖@inner ℂ _ _ (ω j).1 ψe.1‖ ^ 2)).1} =
      ⋃ i : Fin K,
        ({ω | argmaxIdx hK (fun j => ‖@inner ℂ _ _ (ω j).1 ψe.1‖ ^ 2) = i} ∩
          {ω | (1 / 2 : ℝ) ≤ Me.acceptProb (ω i).1}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨i, rfl, h⟩; exact h
  rw [hsplit]
  exact MeasurableSet.iUnion fun i =>
    (hargmax_meas i).inter (measurableSet_le measurable_const
      (hacc_meas.comp (measurable_pi_apply i)))

/-- Polar decomposition of `complexHaarSphere m` with respect to an orthogonal splitting
`E = V₁ ⊕ V₁ᗮ`: pushing `(stdGaussian V₁ × chi(dim V₁ᗮ)) × uniformSphere(V₁ᗮ)` forward via
`((g₁, r₂), u₂) ↦ (complexSphereIso m).symm (sphereDirection e (g₁ + r₂ • u₂))` recovers
`complexHaarSphere m`. -/
theorem stdGaussian_polar_splitting {m : ℕ}
    (V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin 2)))
    (hV₂_pos : 0 < Module.finrank ℝ (V₁ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin 2))))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Fin 2)) 1)
    (e₂ : Metric.sphere (0 : (V₁ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin 2)))) 1) :
    let E := EuclideanSpace ℝ (Fin m × Fin 2)
    let V₂ : Submodule ℝ E := V₁ᗮ
    let ν₁ : Measure (V₁ × ℝ) :=
      (stdGaussian V₁).prod (TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1)
    let ν₂ : Measure (Metric.sphere (0 : V₂) 1) := TauCeti.Probability.uniformSphereMeasure V₂
    let Φ : (V₁ × ℝ) → Metric.sphere (0 : V₂) 1 →
        Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 :=
      fun p₁ u₂ =>
        (complexSphereIso m).symm (TauCeti.sphereDirection e ((p₁.1 : E) + p₁.2 • (u₂.1 : E)))
    (ν₁.prod ν₂).map (fun p => Φ p.1 p.2) = complexHaarSphere m := by
  intro E V₂ ν₁ ν₂ Φ
  have : Nontrivial V₂ := Module.nontrivial_of_finrank_pos hV₂_pos
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have : IsProbabilityMeasure ν₁ := inferInstance
  have : IsProbabilityMeasure ν₂ := inferInstance
  have hΦ_meas : Measurable (fun p : (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 => Φ p.1 p.2) := by
    refine (complexSphereIso m).symm.measurable.comp ?_
    refine (TauCeti.measurable_sphereDirection e).comp ?_
    exact (continuous_subtype_val.comp continuous_fst.fst).measurable.add
      ((continuous_snd.comp continuous_fst).measurable.smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).measurable)
  let Ksub : Fin 2 → Submodule ℝ E := ![V₁, V₂]
  have hKsub : Pairwise fun i j => Ksub i ⟂ Ksub j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Submodule.isOrtho_orthogonal_right V₁
    · exact Submodule.isOrtho_orthogonal_left V₁
    · exact absurd rfl hij
  have hpi := TauCeti.Probability.map_orthogonalProjectionOnto_stdGaussian_pi Ksub hKsub
  have hprod1 :
      (stdGaussian E).map (fun x => (V₁.orthogonalProjectionOnto x,
        V₂.orthogonalProjectionOnto x)) =
        (stdGaussian V₁).prod (stdGaussian V₂) := by
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    let pairFn : ((i : Fin 2) → Ksub i) → V₁ × V₂ := fun f => (f 0, f 1)
    have hpair_meas : Measurable pairFn :=
      (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
    have heq_f : (fun x : E => (V₁.orthogonalProjectionOnto x, V₂.orthogonalProjectionOnto x)) =
        pairFn ∘ (fun x : E => fun i : Fin 2 => (Ksub i).orthogonalProjectionOnto x) := by
      funext x; rfl
    rw [heq_f, ← Measure.map_map hpair_meas
      (measurable_pi_iff.mpr fun i => (Ksub i).orthogonalProjectionOnto.continuous.measurable),
      hpi, Measure.map_apply hpair_meas (hs.prod ht)]
    let st : (i : Fin 2) → Set (Ksub i)
      | ⟨0, _⟩ => s
      | ⟨1, _⟩ => t
    have hpre : pairFn ⁻¹' (s ×ˢ t) = Set.univ.pi st := by
      ext f
      simp only [pairFn, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · exact h0
        · exact h1
      · intro h
        exact ⟨h 0, h 1⟩
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
    rfl
  have hpol := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm (E := V₂) e₂
  let gPolar : E → (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 := fun x =>
    ((V₁.orthogonalProjectionOnto x, ‖V₂.orthogonalProjectionOnto x‖),
      TauCeti.sphereDirection e₂ (V₂.orthogonalProjectionOnto x))
  have hgPolar_meas : Measurable gPolar :=
    (V₁.orthogonalProjectionOnto.continuous.measurable.prodMk
      (continuous_norm.comp V₂.orthogonalProjectionOnto.continuous).measurable).prodMk
      ((TauCeti.measurable_sphereDirection e₂).comp
        V₂.orthogonalProjectionOnto.continuous.measurable)
  have hprod2 : (stdGaussian E).map gPolar = ν₁.prod ν₂ := by
    let swap : V₁ × (Metric.sphere (0 : V₂) 1 × ℝ) → (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 :=
      fun p => ((p.1, p.2.2), p.2.1)
    have hswap_meas : Measurable swap :=
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd)
    have hmid :
        ((stdGaussian V₁).prod (stdGaussian V₂)).map
            (Prod.map id (fun v₂ : V₂ => (TauCeti.sphereDirection e₂ v₂, ‖v₂‖))) =
          (stdGaussian V₁).prod
            (ν₂.prod (TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1)) := by
      rw [← Measure.map_prod_map _ _ measurable_id
        ((TauCeti.measurable_sphereDirection e₂).prodMk continuous_norm.measurable),
        Measure.map_id, hpol]
    have hswap_law :
        ((stdGaussian V₁).prod
            (ν₂.prod (TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1))).map swap =
          ν₁.prod ν₂ := by
      symm
      refine Measure.prod_eq fun A B hA hB => ?_
      rw [Measure.map_apply hswap_meas (hA.prod hB)]
      rw [Measure.prod_apply (hswap_meas (hA.prod hB)), Measure.prod_apply hA]
      rw [← lintegral_mul_const _ (measurable_measure_prodMk_left hA)]
      refine lintegral_congr fun v₁ => ?_
      rw [Measure.prod_apply (hswap_meas (hA.prod hB) |>.preimage (measurable_prodMk_left))]
      have hslice (u₂ : Metric.sphere (0 : V₂) 1) :
          TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1
            (Prod.mk u₂ ⁻¹' (Prod.mk v₁ ⁻¹' (swap ⁻¹' (A ×ˢ B)))) =
          B.indicator (fun _ =>
            TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1
              (Prod.mk v₁ ⁻¹' A)) u₂ := by
        by_cases hu : u₂ ∈ B
        · simp only [Set.indicator_of_mem hu]
          congr 1; ext r; simp [swap, hu]
        · simp only [Set.indicator_of_notMem hu]
          have hempty : Prod.mk u₂ ⁻¹' (Prod.mk v₁ ⁻¹' (swap ⁻¹' (A ×ˢ B))) = ∅ := by
            ext r; simp [swap, hu]
          rw [hempty, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator hB, setLIntegral_const]
    rw [← hswap_law, ← hmid, ← hprod1,
      Measure.map_map hswap_meas
        (measurable_id.prodMap
          ((TauCeti.measurable_sphereDirection e₂).prodMk continuous_norm.measurable)),
      Measure.map_map
        (hswap_meas.comp (measurable_id.prodMap
          ((TauCeti.measurable_sphereDirection e₂).prodMk continuous_norm.measurable)))
        (V₁.orthogonalProjectionOnto.continuous.measurable.prodMk
          V₂.orthogonalProjectionOnto.continuous.measurable)]
    rfl
  rw [← hprod2, Measure.map_map hΦ_meas hgPolar_meas]
  have hcomp :
      (fun p : (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 => Φ p.1 p.2) ∘ gPolar =
      (complexSphereIso m).symm ∘ TauCeti.sphereDirection e := by
    funext x
    simp only [Function.comp_apply, Φ, gPolar]
    congr 2
    have hnorm_smul :
        ‖V₂.orthogonalProjectionOnto x‖ •
          ((TauCeti.sphereDirection e₂ (V₂.orthogonalProjectionOnto x) : V₂) : E) =
        (V₂.orthogonalProjectionOnto x : E) := by
      have h := congrArg Subtype.val
        (TauCeti.norm_smul_sphereDirection e₂ (V₂.orthogonalProjectionOnto x))
      simpa using h
    rw [hnorm_smul]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  rw [hcomp, ← Measure.map_map (complexSphereIso m).symm.measurable
    (TauCeti.measurable_sphereDirection e),
    TauCeti.Probability.stdGaussian_map_sphereDirection e, complexHaarSphere_eq]

/-- Lift a single-coordinate coupling `(ν₁ × ν₂).map Φ = ν` to `Fin K`-indexed product measures. -/
theorem map_pi_prod_coupling {K : ℕ} {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν₁ : Measure α) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure β) [IsProbabilityMeasure ν₂]
    (ν : Measure γ) (Φ : α → β → γ)
    (hΦ_meas : Measurable fun p : α × β => Φ p.1 p.2)
    (hmap : (ν₁.prod ν₂).map (fun p => Φ p.1 p.2) = ν) :
    ((Measure.pi fun _ : Fin K => ν₁).prod (Measure.pi fun _ : Fin K => ν₂)).map
        (fun p : (Fin K → α) × (Fin K → β) => fun j => Φ (p.1 j) (p.2 j)) =
      Measure.pi fun _ : Fin K => ν := by
  have hΦK_meas :
      Measurable (fun p : (Fin K → α) × (Fin K → β) => fun j => Φ (p.1 j) (p.2 j)) :=
    measurable_pi_iff.mpr fun j =>
      show Measurable
          ((fun p : α × β => Φ p.1 p.2) ∘ fun x : (Fin K → α) × (Fin K → β) => (x.1 j, x.2 j)) from
        hΦ_meas.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
  have : IsProbabilityMeasure ν := ⟨by
    rw [← hmap, Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hΦK_meas (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hΦK_meas (MeasurableSet.univ_pi hs))]
  have hslice (ω₁ : Fin K → α) :
      (Measure.pi fun _ : Fin K => ν₂)
          (Prod.mk ω₁ ⁻¹' ((fun p : (Fin K → α) × (Fin K → β) => fun j => Φ (p.1 j) (p.2 j)) ⁻¹'
            Set.univ.pi s)) =
        ∏ j : Fin K, ν₂ {u₂ | Φ (ω₁ j) u₂ ∈ s j} := by
    have hpre :
        Prod.mk ω₁ ⁻¹' ((fun p : (Fin K → α) × (Fin K → β) => fun j => Φ (p.1 j) (p.2 j)) ⁻¹'
            Set.univ.pi s) =
          Set.univ.pi fun j : Fin K => {u₂ | Φ (ω₁ j) u₂ ∈ s j} := by
      ext ω₂; simp
    rw [hpre, Measure.pi_pi]
  simp_rw [hslice]
  have hmeas_fac (j : Fin K) : Measurable fun p₁ : α => ν₂ {u₂ | Φ p₁ u₂ ∈ s j} :=
    measurable_measure_prodMk_left (hΦ_meas (hs j))
  rw [MeasureTheory.lintegral_fintype_prod_eq_prod (μ := fun _ : Fin K => ν₁)
    (f := fun j p₁ => ν₂ {u₂ | Φ p₁ u₂ ∈ s j}) hmeas_fac]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hmap, Measure.map_apply hΦ_meas (hs j), Measure.prod_apply (hΦ_meas (hs j))]
  rfl

/-- The real 2-plane `span_ℝ {complexToRealIso ψe, complexToRealIso (I • ψe)}` in `ℝ^{m × 2}`. -/
noncomputable def complexLineSubspace {m : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin 2)) :=
  Submodule.span ℝ {complexToRealIso m ψe.1, complexToRealIso m (Complex.I • ψe.1)}

/-- The real 2-plane `complexLineSubspace ψe` has real dimension `2`. -/
theorem finrank_complexLineSubspace {m : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    Module.finrank ℝ (complexLineSubspace ψe) = 2 := by
  let E := EuclideanSpace ℝ (Fin m × Fin 2)
  let u₀ : E := complexToRealIso m ψe.1
  let u₁ : E := complexToRealIso m (Complex.I • ψe.1)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [show u₀ = complexToRealIso m ψe.1 from rfl, (complexToRealIso m).norm_map]
    exact mem_sphere_zero_iff_norm.mp ψe.2
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [show u₁ = complexToRealIso m (Complex.I • ψe.1) from rfl, (complexToRealIso m).norm_map,
      norm_smul, Complex.norm_I, one_mul]
    exact mem_sphere_zero_iff_norm.mp ψe.2
  have hu₀₁_orth : @inner ℝ E _ u₀ u₁ = 0 := by
    rw [show u₀ = complexToRealIso m ψe.1 from rfl,
      show u₁ = complexToRealIso m (Complex.I • ψe.1) from rfl, complexToRealIso_inner,
      inner_smul_right, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp ψe.2]
    simp
  have hu_on : Orthonormal ℝ ![u₀, u₁] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simpa using (by first | exact hu₀_norm | exact hu₁_norm)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hu₀₁_orth
      · simpa [real_inner_comm] using hu₀₁_orth
      · exact absurd rfl hij
  have hV₁_eq : complexLineSubspace ψe = Submodule.span ℝ (Set.range ![u₀, u₁]) := by
    change Submodule.span ℝ {u₀, u₁} = Submodule.span ℝ (Set.range ![u₀, u₁])
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  rw [hV₁_eq, finrank_span_eq_card hu_on.linearIndependent, Fintype.card_fin]

/-- Every vector in `complexLineSubspace ψe` maps under `(complexToRealIso m).symm` to a complex
scalar multiple of `ψe`. -/
theorem complexLineSubspace_mem {m : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) (g₁ : complexLineSubspace ψe) :
    (complexToRealIso m).symm (g₁ : EuclideanSpace ℝ (Fin m × Fin 2)) =
      (@inner ℂ (EuclideanSpace ℂ (Fin m)) _ ψe.1
        ((complexToRealIso m).symm (g₁ : EuclideanSpace ℝ (Fin m × Fin 2)))) • ψe.1 := by
  let E := EuclideanSpace ℝ (Fin m × Fin 2)
  let u₀ : E := complexToRealIso m ψe.1
  let u₁ : E := complexToRealIso m (Complex.I • ψe.1)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [show u₀ = complexToRealIso m ψe.1 from rfl, (complexToRealIso m).norm_map]
    exact mem_sphere_zero_iff_norm.mp ψe.2
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [show u₁ = complexToRealIso m (Complex.I • ψe.1) from rfl, (complexToRealIso m).norm_map,
      norm_smul, Complex.norm_I, one_mul]
    exact mem_sphere_zero_iff_norm.mp ψe.2
  have hu₀₁_orth : @inner ℝ E _ u₀ u₁ = 0 := by
    rw [show u₀ = complexToRealIso m ψe.1 from rfl,
      show u₁ = complexToRealIso m (Complex.I • ψe.1) from rfl, complexToRealIso_inner,
      inner_smul_right, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp ψe.2]
    simp
  have hg : (g₁ : E) ∈ Submodule.span ℝ {u₀, u₁} := g₁.2
  have hcoeff : ∀ x ∈ Submodule.span ℝ {u₀, u₁},
      x = (@inner ℝ E _ u₀ x) • u₀ + (@inner ℝ E _ u₁ x) • u₁ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow, one_smul, real_inner_comm, hu₀₁_orth,
          zero_smul, add_zero]
      · rw [hu₀₁_orth, zero_smul, zero_add, real_inner_self_eq_norm_sq, hu₁_norm, one_pow,
          one_smul]
    | zero => simp
    | add a b _ _ ha hb =>
      rw [inner_add_right, inner_add_right, add_smul, add_smul]
      conv_lhs => rw [ha, hb]
      abel
    | smul c a _ ha =>
      rw [real_inner_smul_right, real_inner_smul_right, mul_smul, mul_smul, ← smul_add, ← ha]
  have hx := hcoeff (g₁ : E) hg
  have hre : @inner ℝ E _ u₀ (g₁ : E) =
      (@inner ℂ _ _ ψe.1 ((complexToRealIso m).symm (g₁ : E))).re := by
    have h := complexToRealIso_inner ψe.1 ((complexToRealIso m).symm (g₁ : E))
    rw [(complexToRealIso m).apply_symm_apply] at h
    exact h
  have him : @inner ℝ E _ u₁ (g₁ : E) =
      (@inner ℂ _ _ ψe.1 ((complexToRealIso m).symm (g₁ : E))).im := by
    have h := complexToRealIso_inner (Complex.I • ψe.1) ((complexToRealIso m).symm (g₁ : E))
    rw [(complexToRealIso m).apply_symm_apply] at h
    rw [show u₁ = complexToRealIso m (Complex.I • ψe.1) from rfl, h, inner_smul_left]
    simp [Complex.conj_I]
  have hmap := congrArg (complexToRealIso m).symm hx
  rw [map_add, map_smul, map_smul] at hmap
  have hsym0 : (complexToRealIso m).symm u₀ = ψe.1 := (complexToRealIso m).symm_apply_apply _
  have hsym1 : (complexToRealIso m).symm u₁ = Complex.I • ψe.1 :=
    (complexToRealIso m).symm_apply_apply _
  rw [hsym0, hsym1, hre, him] at hmap
  set z : ℂ := @inner ℂ _ _ ψe.1 ((complexToRealIso m).symm (g₁ : E))
  calc
    (complexToRealIso m).symm (g₁ : E)
        = z.re • ψe.1 + z.im • (Complex.I • ψe.1) := hmap
    _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • ψe.1 := by
          rw [add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
            RCLike.real_smul_eq_coe_smul (K := ℂ)]
          rfl
    _ = z • ψe.1 := by rw [Complex.re_add_im]

/-- Every vector in `(complexLineSubspace ψe)ᗮ` is complex-orthogonal to `ψe`. -/
theorem complexLineSubspace_orth_mem {m : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1)
    (v₂ : (complexLineSubspace ψe)ᗮ) :
    @inner ℂ (EuclideanSpace ℂ (Fin m)) _ ψe.1
      ((complexToRealIso m).symm (v₂ : EuclideanSpace ℝ (Fin m × Fin 2))) = 0 := by
  let u₀ := complexToRealIso m ψe.1
  let u₁ := complexToRealIso m (Complex.I • ψe.1)
  have hu₀_mem : u₀ ∈ complexLineSubspace ψe := Submodule.subset_span (Set.mem_insert u₀ {u₁})
  have hu₁_mem : u₁ ∈ complexLineSubspace ψe :=
    Submodule.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁))
  apply Complex.ext
  · have h := complexToRealIso_inner ψe.1
      ((complexToRealIso m).symm (v₂ : EuclideanSpace ℝ (Fin m × Fin 2)))
    rw [(complexToRealIso m).apply_symm_apply] at h
    rw [← h, Complex.zero_re]
    exact Submodule.inner_right_of_mem_orthogonal hu₀_mem v₂.2
  · have h := complexToRealIso_inner (Complex.I • ψe.1)
      ((complexToRealIso m).symm (v₂ : EuclideanSpace ℝ (Fin m × Fin 2)))
    rw [(complexToRealIso m).apply_symm_apply] at h
    have horth := Submodule.inner_right_of_mem_orthogonal hu₁_mem v₂.2
    rw [show u₁ = complexToRealIso m (Complex.I • ψe.1) from rfl, h, inner_smul_left] at horth
    simpa [Complex.conj_I] using horth

/-- Real linear isometry equivalence identifying `ℝ^{(2N - 1) × 2}` with
`(complexLineSubspace ψe)ᗮ`. -/
noncomputable def orthSpaceRealIso {N : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (J : EuclideanSpace ℂ (Fin (2 * N - 1)) ≃ₗᵢ[ℂ]
      ((Submodule.span ℂ {ψe.1})ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))))) :
    EuclideanSpace ℝ (Fin (2 * N - 1) × Fin 2) ≃ₗᵢ[ℝ] (complexLineSubspace ψe)ᗮ where
  toFun v := ⟨complexToRealIso (2 * N) (J ((complexToRealIso (2 * N - 1)).symm v)).1, by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · rw [complexToRealIso_inner]
        have horth := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton ψe.1))
          (J ((complexToRealIso (2 * N - 1)).symm v)).2
        rw [horth, Complex.zero_re]
      · rw [complexToRealIso_inner, inner_smul_left]
        have horth := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton ψe.1))
          (J ((complexToRealIso (2 * N - 1)).symm v)).2
        rw [horth, mul_zero, Complex.zero_re]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]⟩
  invFun v₂ := complexToRealIso (2 * N - 1)
    (J.symm ⟨(complexToRealIso (2 * N)).symm (v₂ : EuclideanSpace ℝ (Fin (2 * N) × Fin 2)), by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [inner_smul_left, complexLineSubspace_orth_mem ψe v₂, mul_zero]⟩)
  map_add' x y := by ext i; simp
  map_smul' c x := by
    ext i
    have h : J (c • (complexToRealIso (2 * N - 1)).symm x) =
        c • J ((complexToRealIso (2 * N - 1)).symm x) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp [h]
  left_inv v := by
    dsimp only
    have h1 : (⟨(complexToRealIso (2 * N)).symm (complexToRealIso (2 * N)
          (J ((complexToRealIso (2 * N - 1)).symm v)).1), by
            rw [(complexToRealIso (2 * N)).symm_apply_apply]
            exact (J ((complexToRealIso (2 * N - 1)).symm v)).2⟩ :
          (Submodule.span ℂ {ψe.1})ᗮ) =
        J ((complexToRealIso (2 * N - 1)).symm v) := by
      ext i; simp
    rw [h1, J.symm_apply_apply, (complexToRealIso (2 * N - 1)).apply_symm_apply]
  right_inv v₂ := by
    ext i
    dsimp only
    rw [(complexToRealIso (2 * N - 1)).symm_apply_apply, J.apply_symm_apply,
      (complexToRealIso (2 * N)).apply_symm_apply]
  norm_map' v := by
    change ‖complexToRealIso (2 * N) (J ((complexToRealIso (2 * N - 1)).symm v)).1‖ = ‖v‖
    rw [(complexToRealIso (2 * N)).norm_map]
    change ‖J ((complexToRealIso (2 * N - 1)).symm v)‖ = ‖v‖
    rw [J.norm_map, (complexToRealIso (2 * N - 1)).symm.norm_map]

/-- Formula for `(complexToRealIso (2 * N)).symm` applied to `orthSpaceRealIso`. -/
theorem orthSpaceRealIso_symm_apply {N : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (J : EuclideanSpace ℂ (Fin (2 * N - 1)) ≃ₗᵢ[ℂ]
      ((Submodule.span ℂ {ψe.1})ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N)))))
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1) :
    (complexToRealIso (2 * N)).symm
        ((orthSpaceRealIso ψe J (complexSphereIso (2 * N - 1) η).1 :
          (complexLineSubspace ψe)ᗮ) : EuclideanSpace ℝ (Fin (2 * N) × Fin 2)) =
      (J η.1).1 := by
  rw [complexSphereIso_val]
  simp [orthSpaceRealIso]

/-- Pushing `complexHaarSphere (2 * N - 1)` forward along `orthSpaceRealIso` yields
`uniformSphereMeasure (complexLineSubspace ψe)ᗮ`. -/
theorem orthSpaceRealIso_law {N : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (J : EuclideanSpace ℂ (Fin (2 * N - 1)) ≃ₗᵢ[ℂ]
      ((Submodule.span ℂ {ψe.1})ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))))) :
    let R₂ := orthSpaceRealIso ψe J
    let fR : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 →
        Metric.sphere (0 : (complexLineSubspace ψe)ᗮ) 1 :=
      fun η => ⟨R₂ (complexSphereIso (2 * N - 1) η).1, by simp⟩
    (complexHaarSphere (2 * N - 1)).map fR =
      TauCeti.Probability.uniformSphereMeasure (complexLineSubspace ψe)ᗮ := by
  intro R₂ fR
  have hfR_meas : Measurable fR :=
    ((R₂.continuous.measurable.comp measurable_subtype_coe).comp
      (complexSphereIso (2 * N - 1)).measurable).subtype_mk
  have h := LinearIsometryEquiv.map_uniformSphereMeasure R₂
  rw [complexHaarSphere_eq,
    Measure.map_map hfR_meas (complexSphereIso (2 * N - 1)).symm.measurable]
  convert h using 2
  funext ⟨v, hv⟩
  ext i
  simp [fR, complexSphereIso_val, complexSphereIso_symm_val]

end Papers.arxiv_1612_06546
