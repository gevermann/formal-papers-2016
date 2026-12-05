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
import Papers.arxiv_1612_06546.GaussianAnticoncentration
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Boolean-Cube Skewed Anticoncentration (Corollary `cor:cube` and Lemma `lem:tech`)

This module transfers the Gaussian skewed anticoncentration bound
(`gaussian_skewed_anticoncentration`)
to the Boolean hypercube via Sheppard's orthant formula
(`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`), proving:

- `cube_skewed_anticoncentration` (**Corollary `cor:cube`**, `commcomp-v7.tex:538-555`):
  for all `c, ε > 0`, there exist `δ > 0` and `N₀` such that for all `N ≥ N₀`,
  `0 ≤ p ≤ c / √N` (with `p ≤ 1`), every rectangle `R = A × B ⊆ {±1}^N × {±1}^N` with
  `ξ_0(R) ≥ 2^{-δ N}`, and every `s ∈ ℝ`,
  `(1 / 2) * (e^s ξ_{-p}(R) + e^{-s} ξ_p(R)) ≥ (1 - ε) ξ_0(R)`.
- `lem_tech` (**Lemma `lem:tech`**, `commcomp-v7.tex:323-328`): the `ε = 1 / 3`, `p = √(b / N)`
  specialization used in the proof of Theorem `thm:main`.
-/

open MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped ENNReal RealInnerProductSpace

public section

namespace Papers.arxiv_1612_06546

/-- Sign bit of a real number: `false` (`+1`) for `0 ≤ x`, `true` (`-1`) for `x < 0`. -/
private noncomputable def signBit (x : ℝ) : Bool :=
  decide (x < 0)

private theorem measurable_signBit : Measurable signBit := by
  classical
  intro s _
  have hpre : signBit ⁻¹' s =
      (if true ∈ s then Set.Iio (0 : ℝ) else ∅) ∪
        (if false ∈ s then Set.Ici (0 : ℝ) else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, signBit]
    by_cases hx : x < 0
    · simp [hx]
    · simp [hx, not_lt.mp hx]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs <;>
    first | exact measurableSet_Iio | exact measurableSet_Ici | exact MeasurableSet.empty

/-- Sign-vector map `ℝ^N → BitString N` sending `x ↦ (signBit (x 0), …, signBit (x (N-1)))`. -/
private noncomputable def signVec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : BitString N :=
  fun i => signBit (x.ofLp i)

private theorem measurable_signVec {N : ℕ} : Measurable (@signVec N) := by
  refine measurable_pi_iff.mpr fun i => measurable_signBit.comp ?_
  exact (EuclideanSpace.proj i).continuous.measurable

/-- One-dimensional correlated Gaussian pair measure `(x, η x + √(1 - η²) z)` on `ℝ × ℝ`. -/
private noncomputable def corrPair1D (η : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun p => (p.1, η * p.1 + Real.sqrt (1 - η ^ 2) * p.2)

private theorem isProbabilityMeasure_corrPair1D (η : ℝ) :
    IsProbabilityMeasure (corrPair1D η) := by
  refine ⟨?_⟩
  rw [corrPair1D, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- Exact orthant probabilities for a 1D correlated Gaussian pair `(x, η x + √(1 - η²) z)` via
Sheppard's formula (`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`). -/
private theorem corrPair1D_orthant_eq {η : ℝ} (hη : η ∈ Set.Icc (-1 : ℝ) 1) (a b : Bool) :
    (corrPair1D η).real {p : ℝ × ℝ | signBit p.1 = a ∧ signBit p.2 = b} =
      xiCoordWeight (1 - 2 * Real.arccos η / Real.pi) a b := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have h1η : 0 ≤ 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  set σ : ℝ := Real.sqrt (1 - η ^ 2)
  let u : E₂ := WithLp.toLp 2 ![1, 0]
  let v : E₂ := WithLp.toLp 2 ![η, σ]
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_two]
  have hσ2 : σ ^ 2 = 1 - η ^ 2 := Real.sq_sqrt h1η
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [hσ2]
    norm_num
  have huv : ⟪u, v⟫ = η := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, v, dotProduct, Fin.sum_univ_two]
  -- Identify `corrPair1D η` with the pushforward of `stdGaussian E₂` along `(⟪u, ·⟫, ⟪v, ·⟫)`.
  let φ : E₂ → ℝ × ℝ := fun w => (⟪u, w⟫, ⟪v, w⟫)
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_eq : (stdGaussian E₂).map φ = corrPair1D η := by
    let b₂ : OrthonormalBasis (Fin 2) ℝ E₂ := EuclideanSpace.basisFun (Fin 2) ℝ
    let e2 : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun _ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        measurable_toFun := by
          refine measurable_pi_iff.mpr fun i => ?_
          fin_cases i
          · exact measurable_fst
          · exact measurable_snd
        measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1) }
    have hpi : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e2 =
        Measure.pi fun _ : Fin 2 => gaussianReal 0 1 := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply e2.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e2 ⁻¹' (Set.univ.pi s) = s 0 ×ˢ s 1 := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e2, MeasurableEquiv.coe_mk]
        constructor
        · intro h; exact ⟨h 0, h 1⟩
        · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
      rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
    have hsum_eq (x y : ℝ) : ∑ i : Fin 2, e2 (x, y) i • b₂ i = WithLp.toLp 2 ![x, y] := by
      have h := b₂.sum_repr (WithLp.toLp 2 ![x, y])
      convert h using 2 with i
      fin_cases i <;> rfl
    have hu_inner (x y : ℝ) : ⟪u, WithLp.toLp 2 ![x, y]⟫ = x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u, dotProduct, Fin.sum_univ_two]
    have hv_inner (x y : ℝ) : ⟪v, WithLp.toLp 2 ![x, y]⟫ = η * x + σ * y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_trivial]
      ring
    rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b₂, ← hpi,
      Measure.map_map (by fun_prop) e2.measurable,
      Measure.map_map hφ_meas (by fun_prop), corrPair1D]
    congr 1
    funext ⟨x, y⟩
    simp only [Function.comp_apply, hsum_eq, φ]
    exact Prod.ext (hu_inner x y) (hv_inner x y)
  -- Measure of `{w | signBit ⟪u, w⟫ = a ∧ signBit ⟪v, w⟫ = b}` under `stdGaussian E₂`.
  let S : Bool → Bool → Set E₂ := fun a' b' =>
    {w : E₂ | signBit ⟪u, w⟫ = a' ∧ signBit ⟪v, w⟫ = b'}
  have hS_meas (a' b' : Bool) : MeasurableSet (S a' b') := by
    have h1 : MeasurableSet {w : E₂ | signBit ⟪u, w⟫ = a'} :=
      (measurable_signBit.comp (Continuous.inner continuous_const continuous_id).measurable)
        (measurableSet_singleton a')
    have h2 : MeasurableSet {w : E₂ | signBit ⟪v, w⟫ = b'} :=
      (measurable_signBit.comp (Continuous.inner continuous_const continuous_id).measurable)
        (measurableSet_singleton b')
    exact h1.inter h2
  have hS_eq (a' b' : Bool) :
      (corrPair1D η).real {p : ℝ × ℝ | signBit p.1 = a' ∧ signBit p.2 = b'} =
        (stdGaussian E₂).real (S a' b') := by
    have hm : MeasurableSet {p : ℝ × ℝ | signBit p.1 = a' ∧ signBit p.2 = b'} :=
      ((measurable_signBit.comp measurable_fst) (measurableSet_singleton a')).inter
        ((measurable_signBit.comp measurable_snd) (measurableSet_singleton b'))
    simp only [Measure.real, ← hmap_eq, Measure.map_apply hφ_meas hm]
    rfl
  -- Negation invariance of `stdGaussian E₂` gives `S false false = S true true` and
  -- `S false true = S true false` in measure (since `{⟪u, w⟫ = 0}` and `{⟪v, w⟫ = 0}` are null).
  have hnull_u : (stdGaussian E₂) {w : E₂ | ⟪u, w⟫ = 0} = 0 := by
    have hmap_u : (stdGaussian E₂).map (fun w : E₂ => ⟪u, w⟫) = gaussianReal 0 1 := by
      have h1 : (fun w : E₂ => ⟪u, w⟫) = Prod.fst ∘ φ := rfl
      rw [h1, ← Measure.map_map measurable_fst hφ_meas, hmap_eq, corrPair1D,
        Measure.map_map measurable_fst (by fun_prop)]
      have hfst : (Prod.fst ∘ fun p : ℝ × ℝ => (p.1, η * p.1 + σ * p.2)) = Prod.fst := rfl
      rw [hfst, ← Measure.fst, Measure.fst_prod]
    have h0 : (gaussianReal 0 1) ({0} : Set ℝ) = 0 :=
      ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
    rw [← hmap_u, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h0
    exact h0
  have hnull_v : (stdGaussian E₂) {w : E₂ | ⟪v, w⟫ = 0} = 0 := by
    let R : E₂ ≃ₗᵢ[ℝ] E₂ :=
      { toFun := fun w =>
          WithLp.toLp 2 ![η * w.ofLp 0 - σ * w.ofLp 1, σ * w.ofLp 0 + η * w.ofLp 1]
        invFun := fun w =>
          WithLp.toLp 2 ![η * w.ofLp 0 + σ * w.ofLp 1, -σ * w.ofLp 0 + η * w.ofLp 1]
        map_add' := fun x y => by
          ext i
          fin_cases i
          · change η * (x.ofLp 0 + y.ofLp 0) - σ * (x.ofLp 1 + y.ofLp 1) =
              (η * x.ofLp 0 - σ * x.ofLp 1) + (η * y.ofLp 0 - σ * y.ofLp 1)
            ring
          · change σ * (x.ofLp 0 + y.ofLp 0) + η * (x.ofLp 1 + y.ofLp 1) =
              (σ * x.ofLp 0 + η * x.ofLp 1) + (σ * y.ofLp 0 + η * y.ofLp 1)
            ring
        map_smul' := fun c x => by
          ext i
          fin_cases i
          · change η * (c * x.ofLp 0) - σ * (c * x.ofLp 1) = c * (η * x.ofLp 0 - σ * x.ofLp 1)
            ring
          · change σ * (c * x.ofLp 0) + η * (c * x.ofLp 1) = c * (σ * x.ofLp 0 + η * x.ofLp 1)
            ring
        left_inv := fun w => by
          ext i
          fin_cases i
          · change η * (η * w.ofLp 0 - σ * w.ofLp 1) + σ * (σ * w.ofLp 0 + η * w.ofLp 1) =
              w.ofLp 0
            linear_combination w.ofLp 0 * hσ2
          · change -σ * (η * w.ofLp 0 - σ * w.ofLp 1) + η * (σ * w.ofLp 0 + η * w.ofLp 1) =
              w.ofLp 1
            linear_combination w.ofLp 1 * hσ2
        right_inv := fun w => by
          ext i
          fin_cases i
          · change η * (η * w.ofLp 0 + σ * w.ofLp 1) - σ * (-σ * w.ofLp 0 + η * w.ofLp 1) =
              w.ofLp 0
            linear_combination w.ofLp 0 * hσ2
          · change σ * (η * w.ofLp 0 + σ * w.ofLp 1) + η * (-σ * w.ofLp 0 + η * w.ofLp 1) =
              w.ofLp 1
            linear_combination w.ofLp 1 * hσ2
        norm_map' := fun w => by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          congr 1
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          change (η * w.ofLp 0 - σ * w.ofLp 1) ^ 2 + (σ * w.ofLp 0 + η * w.ofLp 1) ^ 2 =
            (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2
          linear_combination ((w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2) * hσ2 }
    have hRu : R u = v := by
      ext i
      fin_cases i <;> simp [R, u, v]
    have hpre_v : R ⁻¹' {w : E₂ | ⟪v, w⟫ = 0} = {w : E₂ | ⟪u, w⟫ = 0} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hRu, R.inner_map_map]
    have hmeas_v : MeasurableSet {w : E₂ | ⟪v, w⟫ = 0} :=
      measurableSet_eq_fun (Continuous.inner continuous_const continuous_id).measurable
        measurable_const
    rw [← ProbabilityTheory.stdGaussian_map R,
      Measure.map_apply R.continuous.measurable hmeas_v, hpre_v]
    exact hnull_u
  have hneg_pres : (stdGaussian E₂).map (Neg.neg : E₂ → E₂) = stdGaussian E₂ := by
    exact ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ : E₂ ≃ₗᵢ[ℝ] E₂)
  have hsymm (a' b' : Bool) : (stdGaussian E₂).real (S (!a') (!b')) =
    (stdGaussian E₂).real (S a' b') := by
    have hpre : (stdGaussian E₂).real (S (!a') (!b')) =
        (stdGaussian E₂).real (Neg.neg ⁻¹' S (!a') (!b')) := by
      conv_lhs => rw [← hneg_pres]
      simp only [Measure.real, Measure.map_apply measurable_neg (hS_meas (!a') (!b'))]
    rw [hpre]
    have hae : (Neg.neg ⁻¹' S (!a') (!b') : Set E₂) =ᵐ[stdGaussian E₂] S a' b' := by
      have hae0 : ∀ᵐ w ∂stdGaussian E₂, ⟪u, w⟫ ≠ 0 ∧ ⟪v, w⟫ ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        refine measure_mono_null (fun w hw => ?_) (measure_union_null hnull_u hnull_v)
        simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hw
        exact hw
      refine hae0.mono fun w hnot => ?_
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, inner_neg_right, signBit]
      have hflip (r : ℝ) (hr : r ≠ 0) (c : Bool) : (decide (-r < 0) = !c) ↔
        (decide (r < 0) = c) := by
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · have : ¬ (-r < 0) := by linarith
          cases c <;> simp [hlt, this]
        · have : -r < 0 := by linarith
          have hnot' : ¬ (r < 0) := by linarith
          cases c <;> simp [hnot', this]
      exact and_congr (hflip ⟪u, w⟫ hnot.1 a') (hflip ⟪v, w⟫ hnot.2 b')
    exact congrArg ENNReal.toReal (measure_congr hae)
  -- Sheppard's formula gives `Pr[signBit ⟪u, w⟫ ≠ signBit ⟪v, w⟫] = arccos η / π`.
  have hshep : (stdGaussian E₂).real (S false true) + (stdGaussian E₂).real (S true false) =
      Real.arccos η / Real.pi := by
    have hdisj : Disjoint (S false true) (S true false) := by
      rw [Set.disjoint_iff]
      intro w ⟨h1, h2⟩
      have := h1.1.symm.trans h2.1
      contradiction
    have hunion : S false true ∪ S true false = {w : E₂ | (0 : ℝ) ∈ Set.uIoc ⟪u, w⟫ ⟪v, w⟫} := by
      ext w
      simp only [Set.mem_union, S, Set.mem_ofPred_eq, Set.mem_uIoc, signBit]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hu0 : 0 ≤ ⟪u, w⟫ := not_lt.mp (by simpa using h1)
          have hv0 : ⟪v, w⟫ < 0 := by simpa using h2
          exact Or.inr ⟨hv0, hu0⟩
        · have hu0 : ⟪u, w⟫ < 0 := by simpa using h1
          have hv0 : 0 ≤ ⟪v, w⟫ := not_lt.mp (by simpa using h2)
          exact Or.inl ⟨hu0, hv0⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨by simp [h1], by simp [not_lt.mpr h2]⟩
        · exact Or.inl ⟨by simp [not_lt.mpr h2], by simp [h1]⟩
    rw [← measureReal_union hdisj (hS_meas true false), hunion,
      ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos hu hv, huv]
  -- Partition `Set.univ` into the four orthants to get the sum of `S false false` and `S true
  -- true`.
  have htot : (stdGaussian E₂).real (S false false) + (stdGaussian E₂).real (S true true) +
      ((stdGaussian E₂).real (S false true) + (stdGaussian E₂).real (S true false)) = 1 := by
    have hd1 : Disjoint (S false false) (S true true) := by
      rw [Set.disjoint_iff]; intro w ⟨h1, h2⟩; have := h1.1.symm.trans h2.1; contradiction
    have hd2 : Disjoint (S false true) (S true false) := by
      rw [Set.disjoint_iff]; intro w ⟨h1, h2⟩; have := h1.1.symm.trans h2.1; contradiction
    have hd12 : Disjoint (S false false ∪ S true true) (S false true ∪ S true false) := by
      rw [Set.disjoint_iff]
      intro w ⟨h1, h2⟩
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact absurd (hb1.symm.trans hb2) (by decide)
      · exact absurd (ha1.symm.trans ha2) (by decide)
      · exact absurd (ha1.symm.trans ha2) (by decide)
      · exact absurd (hb1.symm.trans hb2) (by decide)
    have hall : (S false false ∪ S true true) ∪ (S false true ∪ S true false) = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
      cases h1 : signBit ⟪u, w⟫ <;> cases h2 : signBit ⟪v, w⟫ <;> simp
    rw [← measureReal_union hd1 (hS_meas true true),
      ← measureReal_union hd2 (hS_meas true false),
      ← measureReal_union hd12 ((hS_meas false true).union (hS_meas true false)),
      hall, probReal_univ]
  have hff_tt := hsymm false false
  have hft_tf := hsymm false true
  simp only [Bool.not_false, Bool.not_true] at hff_tt hft_tf
  have h2div : 2 * Real.arccos η / Real.pi = 2 * (Real.arccos η / Real.pi) := mul_div_assoc 2 _ _
  rw [hS_eq, xiCoordWeight_eq]
  cases a <;> cases b <;> simp only [signVal_false, signVal_true] <;>
    linarith only [hshep, htot, hff_tt, hft_tf, h2div]

/-- Orthant cylinder set in `ℝ^N` corresponding to a finite set `A ⊆ BitString N`. -/
private noncomputable def orthantSet {N : ℕ} (A : Finset (BitString N)) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  signVec ⁻¹' (A : Set (BitString N))

private theorem measurableSet_orthantSet {N : ℕ} (A : Finset (BitString N)) :
    MeasurableSet (orthantSet A) :=
  measurable_signVec (Set.Finite.measurableSet A.finite_toSet)

/-- Under `gaussCorrelated N η`, each single orthant `{signVec x = a ∧ signVec y = b}` has exact
probability `xiWeight N (1 - 2 arccos η / π) (a, b)`. -/
private theorem gaussCorrelated_single_orthant {N : ℕ} {η : ℝ} (hη : η ∈ Set.Icc (-1 : ℝ) 1)
    (a b : BitString N) :
    (gaussCorrelated N η).real
        ({p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
          signVec p.1 = a ∧ signVec p.2 = b}) =
      xiWeight N (1 - 2 * Real.arccos η / Real.pi) (a, b) := by
  let E := EuclideanSpace ℝ (Fin N)
  let σ : ℝ := Real.sqrt (1 - η ^ 2)
  let γ : Measure ℝ := gaussianReal 0 1
  let bN : OrthonormalBasis (Fin N) ℝ E := EuclideanSpace.basisFun (Fin N) ℝ
  let eLp : (Fin N → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  have hstd : stdGaussN N = (Measure.pi fun _ : Fin N => γ).map eLp := by
    rw [stdGaussN_eq, ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis bN]
    congr 1
    funext x
    have h := bN.sum_repr (eLp x)
    convert h using 2 with i
    rfl
  let Φ : (Fin N → ℝ) × (Fin N → ℝ) → E × E := fun xz =>
    (eLp xz.1, η • eLp xz.1 + σ • eLp xz.2)
  have hΦ_meas : Measurable Φ := by
    have h1 : Measurable fun xz : (Fin N → ℝ) × (Fin N → ℝ) => eLp xz.1 :=
      eLp.measurable.comp measurable_fst
    have h2 : Measurable fun xz : (Fin N → ℝ) × (Fin N → ℝ) => eLp xz.2 :=
      eLp.measurable.comp measurable_snd
    exact h1.prodMk ((h1.const_smul η).add (h2.const_smul σ))
  have hgauss_map :
      gaussCorrelated N η =
        ((Measure.pi fun _ : Fin N => γ).prod (Measure.pi fun _ : Fin N => γ)).map Φ := by
    rw [gaussCorrelated_eq, hstd, Measure.map_prod_map _ _ eLp.measurable eLp.measurable,
      Measure.map_map (by fun_prop) (eLp.measurable.prodMap eLp.measurable)]
    rfl
  let S : Set (E × E) := {p : E × E | signVec p.1 = a ∧ signVec p.2 = b}
  have hS_meas : MeasurableSet S :=
    ((measurable_signVec.comp measurable_fst) (measurableSet_singleton a)).inter
      ((measurable_signVec.comp measurable_snd) (measurableSet_singleton b))
  let I : Fin N → Set ℝ := fun i => {t : ℝ | signBit t = a i}
  let J : Fin N → Set ℝ := fun i => {t : ℝ | signBit t = b i}
  have hI_meas (i : Fin N) : MeasurableSet (I i) :=
    measurable_signBit (measurableSet_singleton (a i))
  have hJ_meas (i : Fin N) : MeasurableSet (J i) :=
    measurable_signBit (measurableSet_singleton (b i))
  let g : Fin N → ℝ → ℝ≥0∞ := fun i r =>
    (I i).indicator (fun r => γ {t : ℝ | η * r + σ * t ∈ J i}) r
  have hg_meas (i : Fin N) : Measurable (g i) := by
    refine Measurable.indicator ?_ (hI_meas i)
    have hset : MeasurableSet {p : ℝ × ℝ | η * p.1 + σ * p.2 ∈ J i} :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => η * p.1 + σ * p.2) (hJ_meas i)
    exact measurable_measure_prodMk_left hset
  have hcoord (x z : Fin N → ℝ) (i : Fin N) :
      signVec (η • eLp x + σ • eLp z) i = signBit (η * x i + σ * z i) := rfl
  have hslice (x : Fin N → ℝ) :
      (Measure.pi fun _ : Fin N => γ) (Prod.mk x ⁻¹' (Φ ⁻¹' S)) = ∏ i : Fin N, g i (x i) := by
    by_cases hx : ∀ i : Fin N, x i ∈ I i
    · have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' S) =
      Set.univ.pi fun i : Fin N => {t : ℝ | η * x i + σ * t ∈ J i} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_univ_pi, S, Set.mem_ofPred_eq, Φ, J]
        constructor
        · rintro ⟨_, h2⟩ i
          have hi := congrFun h2 i
          rwa [hcoord] at hi
        · intro hz
          refine ⟨funext fun i => hx i, funext fun i => ?_⟩
          rw [hcoord]
          exact hz i
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [g, hx i]
    · push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hempty : Prod.mk x ⁻¹' (Φ ⁻¹' S) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, S, Set.mem_ofPred_eq, Φ]
        rintro ⟨h1, _⟩
        exact hi₀ (congrFun h1 i₀)
      rw [hempty, measure_empty]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀])
  have h1D (i : Fin N) :
      ∫⁻ r, g i r ∂γ = corrPair1D η {p : ℝ × ℝ | signBit p.1 = a i ∧ signBit p.2 = b i} := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | signBit p.1 = a i ∧ signBit p.2 = b i} :=
      ((measurable_signBit.comp measurable_fst) (measurableSet_singleton (a i))).inter
        ((measurable_signBit.comp measurable_snd) (measurableSet_singleton (b i)))
    rw [corrPair1D, Measure.map_apply (by fun_prop) hm1,
      Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, η * p.1 + σ * p.2)) hm1)]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ I i
    · simp only [g, Set.indicator_of_mem hr]
      congr 1
      ext t
      have hr' : signBit r = a i := hr
      simp [J, hr']
    · simp only [g, Set.indicator_of_notMem hr]
      have hempty :
          Prod.mk r ⁻¹' ((fun p : ℝ × ℝ => (p.1, η * p.1 + σ * p.2)) ⁻¹'
            {p : ℝ × ℝ | signBit p.1 = a i ∧ signBit p.2 = b i}) = ∅ := by
        ext t
        have hr' : signBit r ≠ a i := hr
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 _
        exact hr' h1
      rw [hempty, measure_empty]
  have hmeas_enn :
      gaussCorrelated N η S =
        ∏ i : Fin N, corrPair1D η {p : ℝ × ℝ | signBit p.1 = a i ∧ signBit p.2 = b i} := by
    rw [hgauss_map, Measure.map_apply hΦ_meas hS_meas, Measure.prod_apply (hΦ_meas hS_meas)]
    simp_rw [hslice]
    rw [MeasureTheory.lintegral_fintype_prod_eq_prod hg_meas]
    exact Finset.prod_congr rfl fun i _ => h1D i
  rw [Measure.real, hmeas_enn, ENNReal.toReal_prod, xiWeight_eq_prod]
  refine Finset.prod_congr rfl fun i _ => corrPair1D_orthant_eq hη (a i) (b i)

/-- Exact orthant-rectangle identity: for `η ∈ [-1, 1]` and `p = 1 - 2 arccos η / π`,
`(gaussCorrelated N η).real (orthantSet A ×ˢ orthantSet B) = xiRectProb p hp A B`. -/
private theorem gaussCorrelated_orthantRect_eq {N : ℕ} {η : ℝ} (hη : η ∈ Set.Icc (-1 : ℝ) 1)
    (A B : Finset (BitString N)) :
    let p : ℝ := 1 - 2 * Real.arccos η / Real.pi
    have hp : p ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : 0 ≤ Real.arccos η := Real.arccos_nonneg η
      have h2 : Real.arccos η ≤ Real.pi := Real.arccos_le_pi η
      have hpi : 0 < Real.pi := Real.pi_pos
      have hdiv1 : 0 ≤ 2 * Real.arccos η / Real.pi := by positivity
      have hdiv2 : 2 * Real.arccos η / Real.pi ≤ 2 := by
        rw [div_le_iff₀ hpi]; linarith
      exact ⟨by linarith, by linarith⟩
    (gaussCorrelated N η).real (orthantSet A ×ˢ orthantSet B) = xiRectProb p hp A B := by
  intro p hp
  let E := EuclideanSpace ℝ (Fin N)
  have hunion :
      orthantSet A ×ˢ orthantSet B =
        ⋃ ab ∈ A ×ˢ B, {q : E × E | signVec q.1 = ab.1 ∧ signVec q.2 = ab.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, orthantSet, Set.mem_preimage, Finset.mem_coe, Set.mem_iUnion,
      Finset.mem_product]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨(signVec x, signVec y), ⟨hx, hy⟩, rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨ha, hb⟩
  have hdisj : Set.PairwiseDisjoint (↑(A ×ˢ B) : Set (BitString N × BitString N))
      fun ab => {q : E × E | signVec q.1 = ab.1 ∧ signVec q.2 = ab.2} := by
    intro ab₁ _ ab₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro q ⟨h1, h2⟩
    apply hne
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have hmeas (ab : BitString N × BitString N) :
      MeasurableSet {q : E × E | signVec q.1 = ab.1 ∧ signVec q.2 = ab.2} :=
    ((measurable_signVec.comp measurable_fst) (measurableSet_singleton ab.1)).inter
      ((measurable_signVec.comp measurable_snd) (measurableSet_singleton ab.2))
  rw [hunion, measureReal_biUnion_finset hdisj (fun ab _ => hmeas ab), xiRectProb_eq_sum,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [gaussCorrelated_single_orthant hη a b, toReal_xiDist_apply]

/-- **Corollary `cor:cube`** (`commcomp-v7.tex:538-555`):
for all `c, ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`,
all `0 ≤ p ≤ c / √N` (with `p ≤ 1`), all rectangles `A × B ⊆ BitString N × BitString N`
satisfying `ξ_0(A × B) ≥ 2^{-δ N}`, and all `s ∈ ℝ`,
`(1 / 2) * (e^s ξ_{-p}(A × B) + e^{-s} ξ_p(A × B)) ≥ (1 - ε) ξ_0(A × B)`. -/
theorem cube_skewed_anticoncentration {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℝ, (hp0 : 0 ≤ p) → p ≤ c / Real.sqrt (N : ℝ) →
      (hp : p ≤ 1) →
      ∀ (A B : Finset (BitString N)),
        (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B →
        ∀ s : ℝ,
          (1 - ε) * xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B ≤
            (1 / 2) * (Real.exp s * xiRectProb (-p) ⟨by linarith, by linarith⟩ A B +
              Real.exp (-s) * xiRectProb p ⟨by linarith, hp⟩ A B) := by
  let c' : ℝ := Real.pi * c / 2
  have hc' : 0 < c' := by positivity
  obtain ⟨δ, hδ_pos, N₀, hgauss⟩ := gaussian_skewed_anticoncentration hc' hε
  refine ⟨δ, hδ_pos, max N₀ 1, fun N hN p hp0 hp_le hp1 A B hR s => ?_⟩
  have hN_ge : N ≥ N₀ := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast (by omega : 0 < N)
  set η : ℝ := Real.sin (Real.pi * p / 2)
  have harg0 : 0 ≤ Real.pi * p / 2 := by positivity
  have harg_le : Real.pi * p / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hη0 : 0 ≤ η := Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
  have hη_le1 : η ≤ 1 := Real.sin_le_one _
  have hη_le : η ≤ c' / Real.sqrt (N : ℝ) := by
    calc
      η ≤ Real.pi * p / 2 := Real.sin_le harg0
      _ ≤ Real.pi * (c / Real.sqrt (N : ℝ)) / 2 := by gcongr
      _ = c' / Real.sqrt (N : ℝ) := by dsimp only [c']; ring
  have harccos_η : 1 - 2 * Real.arccos η / Real.pi = p := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin,
      Real.arcsin_sin (by linarith [Real.pi_pos]) harg_le]
    field_simp [Real.pi_pos.ne']
    ring
  have harccos_neg_η : 1 - 2 * Real.arccos (-η) / Real.pi = -p := by
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin,
      Real.arcsin_sin (by linarith [Real.pi_pos]) harg_le]
    field_simp [Real.pi_pos.ne']
    ring
  have harccos_0 : 1 - 2 * Real.arccos (0 : ℝ) / Real.pi = 0 := by
    rw [Real.arccos_zero]
    field_simp [Real.pi_pos.ne']
    ring
  -- Connect `gaussCorrelated N 0`, `gaussCorrelated N η`, `gaussCorrelated N (-η)` on orthants.
  have h0_eq :
      (stdGaussN N).real (orthantSet A) * (stdGaussN N).real (orthantSet B) =
        xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B := by
    have hprod0 : gaussCorrelated N 0 = (stdGaussN N).prod (stdGaussN N) := by
      rw [gaussCorrelated_eq]
      have hid : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
          (p.1, (0 : ℝ) • p.1 + Real.sqrt (1 - (0 : ℝ) ^ 2) • p.2)) = id := by
        funext ⟨x, y⟩; simp
      rw [hid, Measure.map_id]
    have h := gaussCorrelated_orthantRect_eq (N := N) (η := 0) ⟨by norm_num, by norm_num⟩ A B
    dsimp only at h
    rw [hprod0] at h
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul] at h
    rw [Measure.real, Measure.real]
    simpa only [harccos_0] using h
  have hreal_le1 : ∀ S : Set (EuclideanSpace ℝ (Fin N)), (stdGaussN N).real S ≤ 1 := fun _ => by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hA_lb : (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ (stdGaussN N).real (orthantSet A) := by
    calc
      (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B := hR
      _ = (stdGaussN N).real (orthantSet A) * (stdGaussN N).real (orthantSet B) := h0_eq.symm
      _ ≤ (stdGaussN N).real (orthantSet A) * 1 :=
            mul_le_mul_of_nonneg_left (hreal_le1 _) measureReal_nonneg
      _ = (stdGaussN N).real (orthantSet A) := mul_one _
  have hB_lb : (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ (stdGaussN N).real (orthantSet B) := by
    calc
      (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B := hR
      _ = (stdGaussN N).real (orthantSet A) * (stdGaussN N).real (orthantSet B) := h0_eq.symm
      _ ≤ 1 * (stdGaussN N).real (orthantSet B) :=
            mul_le_mul_of_nonneg_right (hreal_le1 _) measureReal_nonneg
      _ = (stdGaussN N).real (orthantSet B) := one_mul _
  have hmain := hgauss N hN_ge η hη0 hη_le (orthantSet A) (orthantSet B)
    (measurableSet_orthantSet A) (measurableSet_orthantSet B) hA_lb hB_lb s
  have hpos_eq :
      (gaussCorrelated N η).real (orthantSet A ×ˢ orthantSet B) =
        xiRectProb p ⟨by linarith, hp1⟩ A B := by
    have h := gaussCorrelated_orthantRect_eq (N := N) (η := η) ⟨by linarith, hη_le1⟩ A B
    dsimp only at h
    simpa [harccos_η] using h
  have hneg_eq :
      (gaussCorrelated N (-η)).real (orthantSet A ×ˢ orthantSet B) =
        xiRectProb (-p) ⟨by linarith, by linarith⟩ A B := by
    have h := gaussCorrelated_orthantRect_eq (N := N) (η := -η) ⟨by linarith, by linarith⟩ A B
    dsimp only at h
    simpa [harccos_neg_η] using h
  rw [mul_assoc, h0_eq, hpos_eq, hneg_eq] at hmain
  exact hmain

/-- **Lemma `lem:tech`** (`commcomp-v7.tex:323-328`):
for all `b > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`, every rectangle
`R = A × B ⊆ BitString N × BitString N` with `ξ_0(R) ≥ 2^{-δ N}`, and every `s ∈ ℝ`,
`(1 / 2) * (e^s ξ_{-√(b / N)}(R) + e^{-s} ξ_{√(b / N)}(R)) ≥ (2 / 3) * ξ_0(R)`. -/
theorem lem_tech {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∃ (hN₀ : b ≤ (N₀ : ℝ)), ∀ (N : ℕ) (hN : N₀ ≤ N),
      have hp1 : Real.sqrt (b / (N : ℝ)) ≤ 1 :=
        Real.sqrt_le_one.mpr ((div_le_one (by
          have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith)).mpr (by
            have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith))
      ∀ (A B : Finset (BitString N)),
        (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B →
        ∀ s : ℝ,
          (2 / 3 : ℝ) * xiRectProb 0 ⟨by norm_num, by norm_num⟩ A B ≤
            (1 / 2) * (Real.exp s *
                xiRectProb (-Real.sqrt (b / (N : ℝ)))
                  ⟨by linarith [Real.sqrt_nonneg (b / (N : ℝ))],
                   by linarith [Real.sqrt_nonneg (b / (N : ℝ))]⟩ A B +
              Real.exp (-s) *
                xiRectProb (Real.sqrt (b / (N : ℝ)))
                  ⟨by linarith [Real.sqrt_nonneg (b / (N : ℝ))], hp1⟩ A B) := by
  obtain ⟨δ, hδ_pos, N₀, hcube⟩ :=
    cube_skewed_anticoncentration (c := Real.sqrt b) (ε := 1 / 3) (Real.sqrt_pos.mpr hb)
      (by norm_num)
  refine ⟨δ, hδ_pos, max N₀ (Nat.ceil b + 1), ?_, fun N hN A B hR s => ?_⟩
  · have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
    have h2 : (Nat.ceil b : ℝ) + 1 ≤ (max N₀ (Nat.ceil b + 1) : ℕ) := by
      exact_mod_cast le_max_right N₀ (Nat.ceil b + 1)
    linarith
  · have hN_ge : N ≥ N₀ := le_trans (le_max_left _ _) hN
    have hN_b : b ≤ (N : ℝ) := by
      have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have h2 : (Nat.ceil b : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hN
      linarith
    have hp1 : Real.sqrt (b / (N : ℝ)) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr hN_b)
    have hp_eq : Real.sqrt (b / (N : ℝ)) = Real.sqrt b / Real.sqrt (N : ℝ) :=
      Real.sqrt_div hb.le _
    have h := hcube N hN_ge (Real.sqrt (b / (N : ℝ))) (Real.sqrt_nonneg _) hp_eq.le hp1 A B hR s
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at h
    exact h

end Papers.arxiv_1612_06546
