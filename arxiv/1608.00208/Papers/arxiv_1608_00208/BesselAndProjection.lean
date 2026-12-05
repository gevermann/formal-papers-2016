module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.WaveletFunction

/-!
# Compact-Support Bessel Bounds, Frame Operators, and Frame Energies

Formalization of the compact-support Bessel inequality (`\label{eq:x}` from the Appendix proof of
`\label{prop:go0}`) together with the scaling and wavelet frame operators `projI`, `projF` and
frame energies `L0`, `LJ` in Section 9 of Xingde Dai, *Equations For Parseval's Frame Wavelets In
$L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`).

## Main declarations

* `Papers.arxiv_1608_00208.halfOpenCube`,
  `Papers.arxiv_1608_00208.closedBall_subset_halfOpenCube`
* `Papers.arxiv_1608_00208.isBesselFamily_translateL2_of_ae_cubeSupport`,
  `Papers.arxiv_1608_00208.isBesselFamily_dilate_translate_of_ae_cubeSupport`,
  `Papers.arxiv_1608_00208.scalingBesselCubeRadius`,
  `Papers.arxiv_1608_00208.besselFamily_dilate_translate_scalingPhi`,
  `Papers.arxiv_1608_00208.waveletBesselCubeRadius`,
  `Papers.arxiv_1608_00208.besselFamily_dilate_translate_waveletPsi`
* `Papers.arxiv_1608_00208.projI`, `Papers.arxiv_1608_00208.projF`,
  `Papers.arxiv_1608_00208.hasSum_projI`, `Papers.arxiv_1608_00208.hasSum_projF`
* `Papers.arxiv_1608_00208.L0`, `Papers.arxiv_1608_00208.LJ`,
  `Papers.arxiv_1608_00208.LJ_zero`, `Papers.arxiv_1608_00208.LJ_eq_L0_adjoint`,
  `Papers.arxiv_1608_00208.re_inner_projI_eq_LJ`,
  `Papers.arxiv_1608_00208.inner_projI_eq_LJ`,
  `Papers.arxiv_1608_00208.inner_projF_eq_tsum`,
  `Papers.arxiv_1608_00208.LJ_le_of_ae_cubeSupport`,
  `Papers.arxiv_1608_00208.LJ_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9 (lines 1406–1435) and Appendix lines 2689–2729 (`\label{eq:x}`).

## Formalization notes

* Lines 2712, 2720, and 2728 of `main.tex` print `(2B+1)^2` instead of `(2B+1)^d` for the cube
  cardinality in the `d`-dimensional Bessel bound; `isBesselFamily_translateL2_of_ae_cubeSupport`
  and `LJ_le_of_ae_cubeSupport` use the exact dimension exponent `(2 * B + 1) ^ d`.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

section BesselAndProjection

variable {d : ℕ}

/-- Half-open coordinate cube `{t | ∀ i, a ≤ t i ∧ t i < b}` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def halfOpenCube (d : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i : Fin d, t i ∈ Set.Ico a b}

/-- Definitional equation for `halfOpenCube`. -/
theorem halfOpenCube_def (d : ℕ) (a b : ℝ) :
    halfOpenCube d a b = {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ∈ Set.Ico a b} := rfl

/-- Membership characterization for `halfOpenCube`. -/
@[simp, grind =]
theorem mem_halfOpenCube_iff {d : ℕ} {a b : ℝ} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ halfOpenCube d a b ↔ ∀ i : Fin d, a ≤ t i ∧ t i < b := by
  simp [halfOpenCube_def, Set.mem_Ico]

/-- Measurability of `halfOpenCube d a b`. -/
theorem measurableSet_halfOpenCube (d : ℕ) (a b : ℝ) : MeasurableSet (halfOpenCube d a b) := by
  rw [show halfOpenCube d a b = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico a b) by ext x; simp [halfOpenCube_def]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

/-- Closed balls lie in symmetric half-open integer cubes `halfOpenCube d (-B) B` for `R < B`. -/
theorem closedBall_subset_halfOpenCube {R : ℝ} {B : ℕ} (hRB : R < (B : ℝ)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ halfOpenCube d (-(B : ℝ)) B := by
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right] at ht
  rw [mem_halfOpenCube_iff]
  intro i
  have hi : |t i| < (B : ℝ) := (PiLp.norm_apply_le t i).trans_lt (ht.trans_lt hRB)
  exact ⟨by linarith [abs_lt.mp hi], (abs_lt.mp hi).2⟩

private noncomputable def modCubeEquiv (d B : ℕ) :
    cubeLattice d B × (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun p i := (2 * (B : ℤ) + 1) * p.2 i + p.1.1 i
  invFun n :=
    (⟨fun i ↦ (n i + B) % (2 * (B : ℤ) + 1) - B, mem_cubeLattice_iff.mpr fun i ↦ by
      have hm : 0 < (2 * (B : ℤ) + 1) := by positivity
      have h0 : 0 ≤ (n i + B) % (2 * (B : ℤ) + 1) := Int.emod_nonneg _ hm.ne'
      have h1 : (n i + B) % (2 * (B : ℤ) + 1) < 2 * (B : ℤ) + 1 := Int.emod_lt_of_pos _ hm
      omega⟩,
     fun i ↦ (n i + B) / (2 * (B : ℤ) + 1))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, l⟩
    have hr' := mem_cubeLattice_iff.mp hr
    have hm : 0 < (2 * (B : ℤ) + 1) := by positivity
    ext i
    · dsimp only
      have hri := hr' i
      have h1 : (2 * (B : ℤ) + 1) * l i + r i + (B : ℤ) =
          (r i + B) + (2 * (B : ℤ) + 1) * l i := by ring
      rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    · dsimp only
      have hri := hr' i
      have h1 : (2 * (B : ℤ) + 1) * l i + r i + (B : ℤ) =
          (r i + B) + (2 * (B : ℤ) + 1) * l i := by ring
      rw [h1, Int.add_mul_ediv_left _ _ hm.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add]
  right_inv n := by
    ext i; dsimp only
    have h := Int.emod_def (n i + B) (2 * (B : ℤ) + 1)
    omega

private lemma bp_norm_sq_eq_integral (f : L2Space d) :
    ‖f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

private lemma bp_tsum_integral_partition_norm_sq (f : L2Space d) (B : ℕ) (r : Fin d → ℤ) :
    let E_B : Set (EuclideanSpace ℝ (Fin d)) := halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)
    let E : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun l ↦ {t | t - intVec ((2 * (B : ℤ) + 1) • l + r) ∈ E_B}
    Summable (fun l : Fin d → ℤ ↦ ∫ t in E l, ‖f t‖ ^ 2) ∧
      ∑' l : Fin d → ℤ, ∫ t in E l, ‖f t‖ ^ 2 = ‖f‖ ^ 2 := by
  intro E_B E
  have hBpos : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
  have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦
    (measurableSet_halfOpenCube d _ _).preimage (continuous_id.sub continuous_const).measurable
  have hE_disj : Pairwise (Disjoint on E) := fun l₁ l₂ hne ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_ofPred_eq, mem_halfOpenCube_iff] at ht1 ht2
    apply hne; ext i
    obtain ⟨h1a, h1b⟩ := ht1 i
    obtain ⟨h2a, h2b⟩ := ht2 i
    simp only [PiLp.sub_apply, intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1a h1b h2a h2b
    have hdiff : |((l₁ i : ℝ) - (l₂ i : ℝ)) * (2 * (B : ℝ) + 1)| < 2 * (B : ℝ) + 1 := by
      refine abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hBpos] at hdiff
    have hr1 : |(l₁ i : ℝ) - (l₂ i : ℝ)| < 1 := by nlinarith [abs_nonneg ((l₁ i : ℝ) - (l₂ i : ℝ))]
    have hi1 : |l₁ i - l₂ i| < (1 : ℤ) := by exact_mod_cast hr1
    obtain ⟨ha, hb⟩ := abs_lt.mp hi1
    omega
  have hE_union : (⋃ l : Fin d → ℤ, E l) = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊(t i - (r i : ℝ) + (B : ℝ) + 1 / 2) / (2 * (B : ℝ) + 1)⌋, ?_⟩
    rw [Set.mem_ofPred_eq, mem_halfOpenCube_iff]
    intro i
    simp only [PiLp.sub_apply, intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    set q := (t i - (r i : ℝ) + (B : ℝ) + 1 / 2) / (2 * (B : ℝ) + 1)
    have hfl1 : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
    have hfl2 : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
    have hm1 : (2 * (B : ℝ) + 1) * (⌊q⌋ : ℝ) ≤ t i - (r i : ℝ) + (B : ℝ) + 1 / 2 := by
      calc (2 * (B : ℝ) + 1) * (⌊q⌋ : ℝ) ≤ (2 * (B : ℝ) + 1) * q :=
            mul_le_mul_of_nonneg_left hfl1 hBpos.le
        _ = t i - (r i : ℝ) + (B : ℝ) + 1 / 2 := by dsimp only [q]; field_simp [hBpos.ne']
    have hm2 : t i - (r i : ℝ) + (B : ℝ) + 1 / 2 < (2 * (B : ℝ) + 1) * ((⌊q⌋ : ℝ) + 1) := by
      calc t i - (r i : ℝ) + (B : ℝ) + 1 / 2 = (2 * (B : ℝ) + 1) * q := by
            dsimp only [q]; field_simp [hBpos.ne']
        _ < (2 * (B : ℝ) + 1) * ((⌊q⌋ : ℝ) + 1) :=
            mul_lt_mul_of_pos_left hfl2 hBpos
    exact ⟨by linarith, by linarith⟩
  have hfi : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hs := hasSum_integral_iUnion hE_meas hE_disj hfi.integrableOn
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, hE_union, Measure.restrict_univ, bp_norm_sq_eq_integral f]

/-- **Compact-support Bessel bound**: if `φ₀ ∈ L²(ℝ^d)` vanishes almost everywhere outside
`[-B, B)^d` (`B : ℕ`), then its integer translates `{T_k φ₀ | k ∈ ℤ^d}` form a Bessel family
with bound `(2 * B + 1) ^ d * ‖φ₀‖ ^ 2`. -/
theorem isBesselFamily_translateL2_of_ae_cubeSupport (φ₀ : L2Space d) (B : ℕ)
    (hsupp : ∀ᵐ t ∂volume, t ∉ halfOpenCube d (-(B : ℝ)) B →
      (φ₀ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0) :
    IsBesselFamily ℂ (fun k : Fin d → ℤ ↦ translateL2 (intVec k) φ₀)
      (((2 * (B : ℝ) + 1) ^ d) * ‖φ₀‖ ^ 2) := by
  rw [isBesselFamily_iff]
  refine ⟨by positivity, fun f ↦ ?_⟩
  let E_B : Set (EuclideanSpace ℝ (Fin d)) := halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)
  have hsub_EB : halfOpenCube d (-(B : ℝ)) B ⊆ E_B := fun t ht ↦ by
    rw [mem_halfOpenCube_iff] at ht ⊢
    intro i; obtain ⟨h1, h2⟩ := ht i; exact ⟨by linarith, by linarith⟩
  have hterm_le : ∀ (r : Fin d → ℤ) (l : Fin d → ℤ),
      let k := (2 * (B : ℤ) + 1) • l + r
      let E : Set (EuclideanSpace ℝ (Fin d)) := {t | t - intVec k ∈ E_B}
      ‖⟪translateL2 (intVec k) φ₀, f⟫_ℂ‖ ^ 2 ≤
        (∫ t in E, ‖f t‖ ^ 2) * ‖φ₀‖ ^ 2 := fun r l ↦ by
    intro k E
    have hE_meas : MeasurableSet E :=
      (measurableSet_halfOpenCube d _ _).preimage (continuous_id.sub continuous_const).measurable
    have hφ_ind : (⇑(translateL2 (intVec k) φ₀) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        E.indicator (⇑(translateL2 (intVec k) φ₀)) := by
      have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (intVec k)
      filter_upwards [coeFn_translateL2 (intVec k) φ₀,
        hmp.quasiMeasurePreserving.ae hsupp] with t ht1 ht2
      by_cases htE : t ∈ E
      · rw [Set.indicator_of_mem htE]
      · rw [Set.indicator_of_notMem htE, ht1]
        have hnot : t - intVec k ∉ halfOpenCube d (-(B : ℝ)) B := fun hmem ↦
          htE (hsub_EB hmem)
        exact ht2 hnot
    have hf_memLp : MemLp (E.indicator (⇑f)) 2 volume :=
      (Lp.memLp f).indicator hE_meas.nullMeasurableSet
    let f_E : L2Space d := hf_memLp.toLp (E.indicator (⇑f))
    have hinner_eq : ⟪translateL2 (intVec k) φ₀, f⟫_ℂ =
        ⟪translateL2 (intVec k) φ₀, f_E⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ_ind, hf_memLp.coeFn_toLp] with t hφ hfE
      rw [hfE]
      by_cases htE : t ∈ E
      · rw [Set.indicator_of_mem htE]
      · simp [hφ, htE]
    have hfE_norm_sq : ‖f_E‖ ^ 2 = ∫ t in E, ‖f t‖ ^ 2 := by
      have hae : (fun t ↦ ‖f_E t‖ ^ 2) =ᵐ[volume] E.indicator (fun t ↦ ‖f t‖ ^ 2) := by
        filter_upwards [hf_memLp.coeFn_toLp] with t ht
        rw [ht]
        by_cases htE : t ∈ E <;> simp [htE]
      rw [bp_norm_sq_eq_integral f_E, integral_congr_ae hae, integral_indicator hE_meas]
    calc ‖⟪translateL2 (intVec k) φ₀, f⟫_ℂ‖ ^ 2
        = ‖⟪translateL2 (intVec k) φ₀, f_E⟫_ℂ‖ ^ 2 := by rw [hinner_eq]
      _ ≤ (‖translateL2 (intVec k) φ₀‖ * ‖f_E‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖f_E‖ ^ 2 * ‖φ₀‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
      _ = (∫ t in E, ‖f t‖ ^ 2) * ‖φ₀‖ ^ 2 := by rw [hfE_norm_sq]
  have hrow_sum : ∀ r : cubeLattice d B,
      Summable (fun l : Fin d → ℤ ↦
        ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2) ∧
      (∑' l : Fin d → ℤ,
        ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2) ≤
        ‖φ₀‖ ^ 2 * ‖f‖ ^ 2 := fun r ↦ by
    obtain ⟨hs, hsum⟩ := bp_tsum_integral_partition_norm_sq f B r.1
    have hs_mul : Summable (fun l : Fin d → ℤ ↦
        (∫ t in {t | t - intVec ((2 * (B : ℤ) + 1) • l + r.1) ∈ E_B}, ‖f t‖ ^ 2) * ‖φ₀‖ ^ 2) :=
      hs.mul_right (‖φ₀‖ ^ 2)
    have hsum_k : Summable (fun l : Fin d → ℤ ↦
        ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2) :=
      hs_mul.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun l ↦ hterm_le r.1 l)
    refine ⟨hsum_k, ?_⟩
    calc ∑' l : Fin d → ℤ,
          ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2
        ≤ ∑' l : Fin d → ℤ,
            (∫ t in {t | t - intVec ((2 * (B : ℤ) + 1) • l + r.1) ∈ E_B}, ‖f t‖ ^ 2) *
              ‖φ₀‖ ^ 2 := hsum_k.tsum_le_tsum (fun l ↦ hterm_le r.1 l) hs_mul
      _ = (∑' l : Fin d → ℤ,
            ∫ t in {t | t - intVec ((2 * (B : ℤ) + 1) • l + r.1) ∈ E_B}, ‖f t‖ ^ 2) * ‖φ₀‖ ^ 2 :=
          tsum_mul_right
      _ = ‖f‖ ^ 2 * ‖φ₀‖ ^ 2 := by rw [hsum]
      _ = ‖φ₀‖ ^ 2 * ‖f‖ ^ 2 := mul_comm _ _
  have hev : ∀ p : cubeLattice d B × (Fin d → ℤ),
      modCubeEquiv d B p = (2 * (B : ℤ) + 1) • p.2 + p.1.1 := fun p ↦ funext fun i ↦ by
    simp [modCubeEquiv, Pi.smul_def, add_comm]
  have hs_prod : Summable (fun p : cubeLattice d B × (Fin d → ℤ) ↦
      ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • p.2 + p.1.1)) φ₀, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun r ↦ (hrow_sum r).1, Summable.of_finite⟩
  have hcomp : Summable (fun k : Fin d → ℤ ↦ ‖⟪translateL2 (intVec k) φ₀, f⟫_ℂ‖ ^ 2) :=
    (modCubeEquiv d B).summable_iff.mp
      (hs_prod.congr fun p ↦ by dsimp only [Function.comp_apply]; rw [hev p])
  refine ⟨hcomp, ?_⟩
  have htsum_eq : ∑' k : Fin d → ℤ, ‖⟪translateL2 (intVec k) φ₀, f⟫_ℂ‖ ^ 2 =
      ∑ r : cubeLattice d B, ∑' l : Fin d → ℤ,
        ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2 := by
    rw [← (modCubeEquiv d B).tsum_eq]
    have hcongr : (∑' p : cubeLattice d B × (Fin d → ℤ),
          ‖⟪translateL2 (intVec (modCubeEquiv d B p)) φ₀, f⟫_ℂ‖ ^ 2) =
        ∑' p : cubeLattice d B × (Fin d → ℤ),
          ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • p.2 + p.1.1)) φ₀, f⟫_ℂ‖ ^ 2 :=
      tsum_congr fun p ↦ by rw [hev p]
    rw [hcongr, hs_prod.tsum_prod' (fun r ↦ (hrow_sum r).1),
      tsum_fintype fun r : cubeLattice d B ↦ ∑' l : Fin d → ℤ,
        ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2]
  rw [htsum_eq]
  calc ∑ r : cubeLattice d B, ∑' l : Fin d → ℤ,
        ‖⟪translateL2 (intVec ((2 * (B : ℤ) + 1) • l + r.1)) φ₀, f⟫_ℂ‖ ^ 2
      ≤ ∑ _ : cubeLattice d B, ‖φ₀‖ ^ 2 * ‖f‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ (hrow_sum r).2
    _ = ((2 * (B : ℝ) + 1) ^ d) * ‖φ₀‖ ^ 2 * ‖f‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_cubeLattice,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring

/-- Bessel family bound for dilated integer translates `{D_A^J T_k φ₀ | k ∈ ℤ^d}` when `φ₀`
vanishes a.e. outside `[-B, B)^d`. -/
theorem isBesselFamily_dilate_translate_of_ae_cubeSupport (A : Matrix (Fin d) (Fin d) ℤ)
    (φ₀ : L2Space d) (B : ℕ)
    (hsupp : ∀ᵐ t ∂volume, t ∉ halfOpenCube d (-(B : ℝ)) B →
      (φ₀ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0)
    (J : ℤ) :
    IsBesselFamily ℂ (fun k : Fin d → ℤ ↦ (dilateIntL2 A ^ J) (translateL2 (intVec k) φ₀))
      (((2 * (B : ℝ) + 1) ^ d) * ‖φ₀‖ ^ 2) :=
  (isBesselFamily_map_linearIsometryEquiv_iff (dilateIntL2 A ^ J)).mpr
    (isBesselFamily_translateL2_of_ae_cubeSupport φ₀ B hsupp)

/-- Integer Bessel support radius `⌈scalingSupportRadius ...⌉₊ + 1` for `scalingPhi`. -/
@[expose] def scalingBesselCubeRadius {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : ℕ :=
  ⌈scalingSupportRadius hAexp hAdet hpart hlaw⌉₊ + 1

/-- `{D_A^J T_k φ | k ∈ ℤ^d}` is a Bessel family for every `J : ℤ`. -/
theorem besselFamily_dilate_translate_scalingPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) :
    IsBesselFamily ℂ
      (fun k : Fin d → ℤ ↦ (dilateIntL2 A ^ J) (translateL2 (intVec k)
        (scalingPhi hAexp hAdet hpart hlaw)))
      (((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
        ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2) := by
  refine isBesselFamily_dilate_translate_of_ae_cubeSupport A _ _ ?_ J
  have hlt : scalingSupportRadius hAexp hAdet hpart hlaw <
      (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) := by
    rw [scalingBesselCubeRadius]; push_cast
    linarith [Nat.le_ceil (scalingSupportRadius hAexp hAdet hpart hlaw)]
  filter_upwards [ae_eq_zero_of_lt_norm_scalingPhi hAexp hAdet hpart hlaw] with t ht hnot
  refine ht ?_
  by_contra hle
  exact hnot (closedBall_subset_halfOpenCube hlt (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; exact not_lt.mp hle)))

/-- Integer Bessel support radius `⌈waveletSupportRadius ...⌉₊ + 1` for `waveletPsi`. -/
@[expose] def waveletBesselCubeRadius {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) : ℕ :=
  ⌈waveletSupportRadius hAexp hAdet hpart hlaw⌉₊ + 1

/-- `{D_A^J T_k ψ | k ∈ ℤ^d}` is a Bessel family for every `J : ℤ`. -/
theorem besselFamily_dilate_translate_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) :
    IsBesselFamily ℂ
      (fun k : Fin d → ℤ ↦ (dilateIntL2 A ^ J) (translateL2 (intVec k)
        (waveletPsi hAexp hAdet hpart hlaw)))
      (((2 * (waveletBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
        ‖waveletPsi hAexp hAdet hpart hlaw‖ ^ 2) := by
  refine isBesselFamily_dilate_translate_of_ae_cubeSupport A _ _ ?_ J
  have hlt : waveletSupportRadius hAexp hAdet hpart hlaw <
      (waveletBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) := by
    rw [waveletBesselCubeRadius]; push_cast
    linarith [Nat.le_ceil (waveletSupportRadius hAexp hAdet hpart hlaw)]
  filter_upwards [ae_eq_zero_of_lt_norm_waveletPsi hAexp hAdet hpart hlaw] with t ht hnot
  refine ht ?_
  by_contra hle
  exact hnot (closedBall_subset_halfOpenCube hlt (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; exact not_lt.mp hle)))

/-- The scaling frame operator `I_J(f) = ∑' k, ⟪D_A^J T_k φ, f⟫_ℂ • D_A^J T_k φ`. -/
def projI {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) : L2Space d →L[ℂ] L2Space d :=
  (besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J).frameCLM

/-- The wavelet frame operator `F_J(f) = ∑' k, ⟪D_A^J T_k ψ, f⟫_ℂ • D_A^J T_k ψ`. -/
def projF {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) : L2Space d →L[ℂ] L2Space d :=
  (besselFamily_dilate_translate_waveletPsi hAexp hAdet hpart hlaw J).frameCLM

/-- Unconditional `HasSum` expansion of `projI ... J f`. -/
theorem hasSum_projI {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) :
    HasSum (fun k : Fin d → ℤ ↦
        ⟪(dilateIntL2 A ^ J) (translateL2 (intVec k) (scalingPhi hAexp hAdet hpart hlaw)), f⟫_ℂ •
          (dilateIntL2 A ^ J) (translateL2 (intVec k) (scalingPhi hAexp hAdet hpart hlaw)))
      (projI hAexp hAdet hpart hlaw J f) := by
  let hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J
  have hs := hb.hasSum_synthesisCLM (hb.analysisCLM f)
  simp only [IsBesselFamily.analysisCLM_apply, ← IsBesselFamily.frameCLM_apply] at hs
  rw [projI]
  exact hs

/-- Unconditional `HasSum` expansion of `projF ... J f`. -/
theorem hasSum_projF {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) :
    HasSum (fun k : Fin d → ℤ ↦
        ⟪(dilateIntL2 A ^ J) (translateL2 (intVec k) (waveletPsi hAexp hAdet hpart hlaw)), f⟫_ℂ •
          (dilateIntL2 A ^ J) (translateL2 (intVec k) (waveletPsi hAexp hAdet hpart hlaw)))
      (projF hAexp hAdet hpart hlaw J f) := by
  let hb := besselFamily_dilate_translate_waveletPsi hAexp hAdet hpart hlaw J
  have hs := hb.hasSum_synthesisCLM (hb.analysisCLM f)
  simp only [IsBesselFamily.analysisCLM_apply, ← IsBesselFamily.frameCLM_apply] at hs
  rw [projF]
  exact hs

/-- Scaling frame energy `L₀(f) = ∑' ℓ, |⟨f, T_ℓ φ⟩|²`. -/
@[expose] def L0 {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) : ℝ :=
  ∑' l : Fin d → ℤ, ‖⟪f, translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)⟫_ℂ‖ ^ 2

/-- Definitional equation for `L0`. -/
theorem L0_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) :
    L0 hAexp hAdet hpart hlaw f =
      ∑' l : Fin d → ℤ, ‖⟪f, translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)⟫_ℂ‖ ^ 2 :=
  rfl

/-- Scale-`J` scaling frame energy `L_J(f) = ∑' ℓ, |⟨f, D_A^J T_ℓ φ⟩|²`. -/
@[expose] def LJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) : ℝ :=
  ∑' l : Fin d → ℤ,
    ‖⟪f, (dilateIntL2 A ^ J) (translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2

/-- Definitional equation for `LJ`. -/
theorem LJ_def {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw J f = ∑' l : Fin d → ℤ,
      ‖⟪f, (dilateIntL2 A ^ J) (translateL2 (intVec l)
        (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2 :=
  rfl

/-- `LJ` at `J = 0` equals `L0`. -/
@[simp]
theorem LJ_zero {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw 0 f = L0 hAexp hAdet hpart hlaw f := by
  simp [LJ_def, L0_def]

/-- Adjoint identity `L_J(f) = L₀((D_A^J)^* f)`. -/
theorem LJ_eq_L0_adjoint {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw J f = L0 hAexp hAdet hpart hlaw ((dilateIntL2 A ^ (-J)) f) := by
  rw [LJ_def, L0_def]
  refine tsum_congr fun l ↦ ?_
  have hinner :
      ⟪f, (dilateIntL2 A ^ J) (translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ =
        ⟪(dilateIntL2 A ^ (-J)) f,
          translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)⟫_ℂ := by
    calc ⟪f, (dilateIntL2 A ^ J) (translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw))⟫_ℂ
        = ⟪(dilateIntL2 A ^ (-J)) f, (dilateIntL2 A ^ (-J))
            ((dilateIntL2 A ^ J) (translateL2 (intVec l)
              (scalingPhi hAexp hAdet hpart hlaw)))⟫_ℂ :=
          ((dilateIntL2 A ^ (-J)).inner_map_map _ _).symm
      _ = ⟪(dilateIntL2 A ^ (-J)) f,
            translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)⟫_ℂ := by
          congr 1; change ((dilateIntL2 A ^ (-J)) * (dilateIntL2 A ^ J)) _ = _
          rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
  rw [hinner]

/-- Inner-product representation `RCLike.re ⟪projI J f, f⟫_ℂ = L_J(f)`. -/
theorem re_inner_projI_eq_LJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    RCLike.re ⟪projI hAexp hAdet hpart hlaw J f, f⟫_ℂ = LJ hAexp hAdet hpart hlaw J f := by
  rw [projI, IsBesselFamily.re_inner_frameCLM_self, LJ_def]
  exact tsum_congr fun l ↦ congrArg (· ^ 2) (norm_inner_symm _ _)

/-- Complex inner-product representation `⟪projI J f, f⟫_ℂ = (L_J(f) : ℂ)`. -/
theorem inner_projI_eq_LJ {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    ⟪projI hAexp hAdet hpart hlaw J f, f⟫_ℂ = (LJ hAexp hAdet hpart hlaw J f : ℂ) := by
  rw [projI, IsBesselFamily.inner_frameCLM_self, LJ_def]
  congr 1; exact tsum_congr fun l ↦ congrArg (· ^ 2) (norm_inner_symm _ _)

/-- Complex inner-product representation `⟪projF J f, f⟫_ℂ = ∑' ℓ, ‖⟪f, D_A^J T_ℓ ψ⟫_ℂ‖²`. -/
theorem inner_projF_eq_tsum {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    ⟪projF hAexp hAdet hpart hlaw J f, f⟫_ℂ =
      ((∑' l : Fin d → ℤ,
        ‖⟪f, (dilateIntL2 A ^ J) (translateL2 (intVec l)
          (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [projF, IsBesselFamily.inner_frameCLM_self]
  congr 1; exact tsum_congr fun l ↦ congrArg (· ^ 2) (norm_inner_symm _ _)

/-- Uniform Bessel upper bound `L_J(f) ≤ (2B + 1)^d ‖φ‖² ‖f‖²` for any cube support radius `B`. -/
theorem LJ_le_of_ae_cubeSupport {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (B : ℕ)
    (hsupp : ∀ᵐ t ∂volume, t ∉ halfOpenCube d (-(B : ℝ)) B →
      (scalingPhi hAexp hAdet hpart hlaw : EuclideanSpace ℝ (Fin d) → ℂ) t = 0)
    (J : ℤ) (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw J f ≤
      ((2 * (B : ℝ) + 1) ^ d) * ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2 * ‖f‖ ^ 2 := by
  have hb := isBesselFamily_dilate_translate_of_ae_cubeSupport A
    (scalingPhi hAexp hAdet hpart hlaw) B hsupp J
  rw [LJ_def]
  simpa only [norm_inner_symm] using hb.tsum_le f

/-- Canonical Bessel bound `L_J(f) ≤ (2 * B_φ + 1)^d ‖φ‖² ‖f‖²`. -/
theorem LJ_le {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℤ) (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw J f ≤
      ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
        ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2 * ‖f‖ ^ 2 := by
  have hb := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw J
  rw [LJ_def]
  simpa only [norm_inner_symm] using hb.tsum_le f

end BesselAndProjection

end Papers.arxiv_1608_00208
