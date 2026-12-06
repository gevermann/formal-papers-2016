module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.GreenKernel
public import Papers.arxiv_1610_09062.GreenPotential
import Mathlib.Analysis.Convolution
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_1610_09062.BootstrapStep
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.SchauderUpgrade
import Papers.arxiv_1610_09062.SingularityClassification
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Scale-Invariant Singularity Bounds: Green Representation and Initial `L^{m₁}` Step

This module establishes the pointwise Green representation, rescaling/Hölder helpers, far-field
Riesz bounds, and the initial `L^{m₁}(B_4)` regularity dichotomy (`step 0`) in the subcritical
Dirac regime Eq. (1.8) for Huyuan Chen and Feng Zhou, *"Isolated singularities of positive
solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`, in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). The full scale-invariant `O(‖x‖^{2 - N})`
bound and sharp pole asymptotic `lim_{x → 0} u(x) ‖x‖^{N - 2} = c_N k` are completed in
`PoleAsymptotics.lean`.

## Main declarations

* `eqOn_greenPotential_add_const_mul_greenKernel_of_choquard`: pointwise representation
  `u(x) = 𝔾[I_α[u^p] u^q](x) + k Γ₀(x)` on `ℝ^N \ {0}` for distributional Dirac solutions.
* `exists_far_bounds_of_choquard`, `continuousOn_and_contDiffOn_greenPotential_choquard`,
  `exists_rieszPotentialReal_compl_ball8_bdd`: far-field bounds and punctured regularity of
  `𝔾[I_α[u^p] u^q]`.
* `exists_memLp_or_scaleInvariant_step0`: step-0 dichotomy yielding either `O(‖x‖^{2 - N})` or
  `MemLp (greenPotential f) m₁ (volume.restrict (ball 0 4))` for some `m₁ > N / (N - 2)`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eqs. (1.5), (1.8), Proof of Theorem 1.2):
  `eqOn_greenPotential_add_const_mul_greenKernel_of_choquard`,
  `exists_memLp_or_scaleInvariant_step0`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise

section HelpersAndRepresentation

private lemma dim_propsSIB {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroSIB {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma measurable_of_continuousOn_compl_zeroSIB {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContinuousOn g ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    Measurable g :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable

/-- Two-term `(a + b)^p ≤ 2^p (a^p + b^p)` bound for nonnegative reals and `0 < p`. -/
lemma rpow_add_le_two_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) h1 hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hab]; linarith [Real.rpow_nonneg hb p]

/-- Set-restricted Hölder inequality `∫_S A B ≤ (∫_S A^p)^{1/p} (∫_S B^q)^{1/q}` for
nonnegative functions in conjugate `L^p`/`L^q` spaces. -/
lemma setIntegral_mul_le_holder {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {A B : EuclideanSpace ℝ (Fin N) → ℝ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict S))
    (hB_meas : AEStronglyMeasurable B (volume.restrict S))
    (hA_nn : ∀ᵐ y ∂volume.restrict S, 0 ≤ A y)
    (hB_nn : ∀ᵐ y ∂volume.restrict S, 0 ≤ B y)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hA_int : Integrable (fun y ↦ A y ^ p) (volume.restrict S))
    (hB_int : Integrable (fun y ↦ B y ^ q) (volume.restrict S)) :
    Integrable (fun y ↦ A y * B y) (volume.restrict S) ∧
    ∫ y in S, A y * B y ≤
      (∫ y in S, A y ^ p) ^ (1 / p) * (∫ y in S, B y ^ q) ^ (1 / q) := by
  have h_hol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq
    (f := fun y ↦ ENNReal.ofReal (A y)) (g := fun y ↦ ENNReal.ofReal (B y))
    hA_meas.aemeasurable.ennreal_ofReal hB_meas.aemeasurable.ennreal_ofReal
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hA_eq : (∫⁻ y in S, ENNReal.ofReal (A y) ^ p) =
      ENNReal.ofReal (∫ y in S, A y ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hA_int
      (hA_nn.mono fun y hy ↦ Real.rpow_nonneg hy p)]
    refine lintegral_congr_ae (hA_nn.mono fun y hy ↦ ?_)
    dsimp only; exact ENNReal.ofReal_rpow_of_nonneg hy hp_pos.le
  have hB_eq : (∫⁻ y in S, ENNReal.ofReal (B y) ^ q) =
      ENNReal.ofReal (∫ y in S, B y ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB_int
      (hB_nn.mono fun y hy ↦ Real.rpow_nonneg hy q)]
    refine lintegral_congr_ae (hB_nn.mono fun y hy ↦ ?_)
    dsimp only; exact ENNReal.ofReal_rpow_of_nonneg hy hq_pos.le
  have hA_int_nn : 0 ≤ ∫ y in S, A y ^ p :=
    integral_nonneg_of_ae (hA_nn.mono fun _ hy ↦ Real.rpow_nonneg hy p)
  have hB_int_nn : 0 ≤ ∫ y in S, B y ^ q :=
    integral_nonneg_of_ae (hB_nn.mono fun _ hy ↦ Real.rpow_nonneg hy q)
  have h_rhs :
      (∫⁻ y in S, ENNReal.ofReal (A y) ^ p) ^ (1 / p) *
        (∫⁻ y in S, ENNReal.ofReal (B y) ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∫ y in S, A y ^ p) ^ (1 / p) * (∫ y in S, B y ^ q) ^ (1 / q)) := by
    rw [hA_eq, hB_eq, ENNReal.ofReal_rpow_of_nonneg hA_int_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hB_int_nn (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA_int_nn _)]
  have h_lhs : (∫⁻ y in S, ‖A y * B y‖ₑ) =
      ∫⁻ y in S, (fun y ↦ ENNReal.ofReal (A y) * ENNReal.ofReal (B y)) y := by
    refine lintegral_congr_ae ?_
    filter_upwards [hA_nn, hB_nn] with y hyA hyB
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hyA hyB),
      ENNReal.ofReal_mul hyA]
  have hfin : (∫⁻ y in S, ‖A y * B y‖ₑ) < ⊤ := by
    rw [h_lhs]
    exact h_hol.trans_lt (h_rhs ▸ ENNReal.ofReal_lt_top)
  have hint : Integrable (fun y ↦ A y * B y) (volume.restrict S) :=
    ⟨hA_meas.mul hB_meas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hA_int_nn _)
    (Real.rpow_nonneg hB_int_nn _)), ← h_rhs]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [hA_nn, hB_nn] with y hyA hyB; exact mul_nonneg hyA hyB)]
  calc ∫⁻ y in S, ENNReal.ofReal (A y * B y)
      = ∫⁻ y in S, (fun y ↦ ENNReal.ofReal (A y) * ENNReal.ofReal (B y)) y := by
        refine lintegral_congr_ae ?_
        filter_upwards [hA_nn, hB_nn] with y hyA hyB
        exact ENNReal.ofReal_mul hyA
    _ ≤ _ := h_hol

/-- Scaling identity for the exterior integral of `‖y‖ ^ s` over `(closedBall 0 R)ᶜ`. -/
lemma setIntegral_compl_closedBall_norm_rpow {N : ℕ}
    {s R : ℝ} (hR : 0 < R) :
    ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, ‖y‖ ^ s =
      R ^ ((N : ℝ) + s) *
        ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖z‖ ^ s := by
  have himg : R • (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ =
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ := by
    ext y
    simp only [mem_smul_set, mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    · intro hy
      refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact (lt_inv_mul_iff₀ hR).mpr (by linarith)
  have hchg := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s)
    (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ hR
  rw [himg, smul_eq_mul, finrank_euclideanSpace_fin] at hchg
  have hchg' : ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, ‖y‖ ^ s =
      R ^ N * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖R • z‖ ^ s :=
    ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hR.ne')).mp hchg).symm
  rw [hchg']
  have heq : ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖R • z‖ ^ s =
      R ^ s * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖z‖ ^ s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall.compl fun z _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg z)]
  rw [heq, ← Real.rpow_natCast R N, ← mul_assoc, ← Real.rpow_add hR]

/-- Dilation scaling of `eLpNorm` for an indicator function composed with `c⁻¹ • ·`. -/
lemma eLpNorm_smul_set_indicator_comp {N : ℕ} {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (S : Set (EuclideanSpace ℝ (Fin N))) (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    eLpNorm ((c • S).indicator (fun w ↦ F (c⁻¹ • w))) (ENNReal.ofReal m) volume =
      ENNReal.ofReal (c ^ ((N : ℝ) / m)) *
        eLpNorm (S.indicator F) (ENNReal.ofReal m) volume := by
  have heq : (c • S).indicator (fun w ↦ F (c⁻¹ • w)) =
      fun w ↦ (S.indicator F) (c⁻¹ • w) := by
    ext w
    by_cases hw : w ∈ c • S
    · have hcw : c⁻¹ • w ∈ S := by
        rcases (mem_smul_set.mp hw) with ⟨z, hz, rfl⟩
        simpa [smul_smul, hc.ne'] using hz
      simp [hw, hcw]
    · have hcw : c⁻¹ • w ∉ S := fun hmem ↦ hw (mem_smul_set.mpr
        ⟨c⁻¹ • w, hmem, smul_inv_smul₀ hc.ne' w⟩)
      simp [hw, hcw]
  rw [heq, MeasureTheory.Measure.eLpNorm_comp_inv_smul (μ := volume) (S.indicator F) hc.ne'
    (ENNReal.ofReal m), finrank_euclideanSpace_fin, abs_of_pos hc,
    ENNReal.toReal_ofReal hm.le]

/-- Far-field pointwise bounds on both `I_α[u^p] u^q` (`‖x‖ > 1`) and `u` (`‖x‖ ≥ 1 / 2`) for
nonnegative classical punctured Choquard solutions satisfying `L¹` or `‖x‖^{-ᾱ}` decay. -/
lemma exists_far_bounds_of_choquard {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar))) :
    let f : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
    ∃ M_f > 0, ∃ M_out ≥ 0,
      (∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → f x ≤ M_f) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out) := by
  obtain ⟨M_f, hM_f_pos, hf_far_pt⟩ :
      ∃ M_f > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
        rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q ≤ M_f := by
    rcases hup_decay with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
    · exact (locallyIntegrable_and_bdd_far_nonlinearity_of_integrable hN hα₀ hαN hp₀ hq₀ hq₁ hu
        hnn hup_int).2.2.2
    · exact (locallyIntegrable_and_bdd_far_nonlinearity hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn
        hup_loc ⟨αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩).2.2.2
  obtain ⟨R₁, _, hR₁⟩ :=
    tendsto_cocompact_iff_forall_norm_le.mp hu.tendsto_zero 1 zero_lt_one
  let R := max R₁ 1
  let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R \ ball 0 (1 / 2)
  have hK_sub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦
    mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
      have h : 1 / 2 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
      linarith))
  obtain ⟨C_K, hC_K⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).diff
    (isOpen_ball (x := 0) (ε := 1 / 2))).exists_bound_of_continuousOn
    (hu.contDiffOn.continuousOn.mono hK_sub)
  refine ⟨M_f, hM_f_pos, max C_K 1, by positivity, hf_far_pt, fun x hx ↦ ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · have hmem : x ∈ K := ⟨mem_closedBall_zero_iff.mpr hxR,
      by simpa [mem_ball_zero_iff, not_lt] using hx⟩
    have hC_x : |u x| ≤ C_K := by simpa [Real.norm_eq_abs] using hC_K x hmem
    exact hC_x.trans (le_max_left _ _)
  · push Not at hxR
    have h1 := hR₁ x ((le_max_left R₁ 1).trans hxR.le)
    rw [sub_zero] at h1
    exact h1.le.trans (le_max_right _ _)

/-- Punctured continuity, Green integrability away from `0`, and `C¹({0}ᶜ)` regularity of
`greenPotential (I_α[u^p] u^q)` for a classical punctured Choquard solution. -/
lemma continuousOn_and_contDiffOn_greenPotential_choquard {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    {M_f : ℝ}
    (hf_loc : LocallyIntegrable
      (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume)
    (hf_far_pt : ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
      rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q ≤ M_f) :
    let f : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
    ContinuousOn f ({0}ᶜ) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsGreenIntegrableAt f x) ∧
      ContDiffOn ℝ 1 (greenPotential f) ({0}ᶜ) := by
  have hNpos : 0 < N := by omega
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  have hf_cont : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
    ((hu.contDiffOn.continuousOn_laplacian isOpen_compl_singleton).neg.add
      hu.contDiffOn.continuousOn).congr fun x (hx : x ≠ 0) ↦ (hu.eq hx).symm
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ f x := fun x hx ↦
    mul_nonneg (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroSIB hNpos).mono fun z hz ↦
      Real.rpow_nonneg (hnn z hz) p)) (Real.rpow_nonneg (hnn x hx) q)
  have hf_far :
      ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M := by
    refine ⟨2, M_f, ae_of_all _ fun y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [abs_of_nonneg (hf_nn y hy0)]
    exact hf_far_pt y (by linarith)
  have hf_bdd_U : ∀ x₀ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
      ball x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |f y| ≤ C := fun x₀ hx₀ ↦ by
    have hx₀_ne : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    let r : ℝ := ‖x₀‖ / 2
    have hr : 0 < r := by positivity
    have hcb : closedBall x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have := norm_sub_norm_le x₀ y; have := mem_closedBall_iff_norm.mp hy
        rw [norm_sub_rev] at this; dsimp [r] at *; linarith))
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn (hf_cont.mono hcb)
    refine ⟨r, hr, C, ball_subset_closedBall.trans hcb, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa [Real.norm_eq_abs] using hC y (ball_subset_closedBall hy)
  refine ⟨hf_cont, fun x hx ↦ ?_,
    contDiffOn_one_greenPotential_of_locallyBdd hN isOpen_compl_singleton hf_loc hf_far hf_bdd_U⟩
  exact isGreenIntegrableAt_of_locallyIntegrable_bdd_far hN hf_loc hf_far
    (fun z hz ↦ let ⟨r, hr, C, _, hC⟩ := hf_bdd_U z hz; ⟨r, hr, C, hC⟩)
    (mem_compl_singleton_iff.mpr hx)

/-- Pointwise Green–Dirac representation `u(x) = 𝔾[I_α[u^p] u^q](x) + k Γ₀(x)` on `ℝ^N \ {0}`
for nonnegative classical punctured Choquard solutions satisfying the distributional Dirac identity
with mass `k`. -/
theorem eqOn_greenPotential_add_const_mul_greenKernel_of_choquard {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)))
    (hu_dirac : IsDistributionalDiracChoquardSol α p q k u) :
    ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      u x = greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x +
        k * greenKernel x := by
  have hNpos : 0 < N := by omega
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  obtain ⟨M_f, _, M_out, _, hf_far_pt, hu_out⟩ :=
    exists_far_bounds_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn hup_decay
  have hf_far :
      ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M := by
    refine ⟨2, M_f, ae_of_all _ fun y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hf_nn : 0 ≤ f y := mul_nonneg
      (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroSIB hNpos).mono fun z hz ↦
        Real.rpow_nonneg (hnn z hz) p))
      (Real.rpow_nonneg (hnn y hy0) q)
    rw [abs_of_nonneg hf_nn]
    exact hf_far_pt y (by linarith)
  have hu_far :
      ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |u y| ≤ M :=
    ⟨1, M_out, ae_of_all _ fun y hy ↦ hu_out y (by linarith)⟩
  have hu_ae_gp := ae_eq_greenPotential_add_const_mul_greenKernel_of_distributional hN
    hu_dirac.locallyIntegrable hu_dirac.locallyIntegrable_nonlinearity hu_far hf_far
    (fun _ hξ hξc ↦ hu_dirac.integral_eq hξ hξc)
  obtain ⟨_, _, hgp_cd1⟩ := continuousOn_and_contDiffOn_greenPotential_choquard hN hu hnn
    hu_dirac.locallyIntegrable_nonlinearity hf_far_pt
  exact eqOn_greenPotential_add_const_mul_greenKernel_of_continuousOn hu_ae_gp
    hu.contDiffOn.continuousOn hgp_cd1.continuousOn

end HelpersAndRepresentation

section StepZero

/-- Uniform bound on `ball 0 4` for the far-field Riesz potential `I_α[1_{B_8^c} u₊^p]` under
either `u^p ∈ L¹(ℝ^N)` or `u^p ∈ L¹_loc(ℝ^N)` with exterior bound `u(y)^p ≤ c₀ ‖y‖^{-ᾱ}`. -/
lemma exists_rieszPotentialReal_compl_ball8_bdd {N : ℕ} (hN : 3 ≤ N)
    {α p : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_nn : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 ≤ u y)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
          ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u y ^ p ≤ c₀ * ‖y‖ ^ (-αbar))) :
    let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
    let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator (fun y ↦ uPos y ^ p)
    ∃ C_far ≥ 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4,
      IsRieszIntegrableAt α g_far x ∧ rieszPotentialReal α g_far x ≤ C_far := by
  obtain ⟨hNpos, _, _, hfin, _⟩ := dim_propsSIB hN
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator (fun y ↦ uPos y ^ p)
  have huPos_ae : uPos =ᵐ[volume] u :=
    (ae_ne_zeroSIB hNpos).mono fun y hy ↦ max_eq_left (hu_nn y hy)
  have huPosp_ae : (fun y ↦ uPos y ^ p) =ᵐ[volume] (fun y ↦ u y ^ p) :=
    huPos_ae.mono fun y hy ↦ by dsimp only; rw [hy]
  have huPosp_nn : ∀ y, 0 ≤ uPos y ^ p := fun y ↦ Real.rpow_nonneg (le_max_right _ _) p
  rcases hup_decay with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
  · have hg_int : Integrable g_far volume :=
      (hup_int.congr huPosp_ae.symm).indicator measurableSet_ball.compl
    let C_far : ℝ := (4 : ℝ) ^ (α - (N : ℝ)) * ∫ y, |u y ^ p|
    refine ⟨C_far, by positivity, fun x hx ↦ ?_⟩
    have hx_int : IsRieszIntegrableAt α g_far x :=
      isRieszIntegrableAt_of_ball_bdd_of_decay hN (M := 0) hα₀ hαN one_pos (Or.inl hg_int) x
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
          have hy8 : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 := mem_ball_zero_iff.mpr (by
            have h1 := mem_ball_zero_iff.mp hx; have h2 := mem_ball_iff_norm.mp hy
            have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this; linarith)
          simp [g_far, hy8])
    refine ⟨hx_int, ?_⟩
    have hpt : ∀ y, ‖x - y‖ ^ (α - (N : ℝ)) * g_far y ≤
        (4 : ℝ) ^ (α - (N : ℝ)) * |uPos y ^ p| := fun y ↦ by
      by_cases hy8 : y ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ
      · have hy_ge : 8 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy8
        have hx_lt : ‖x‖ < 4 := mem_ball_zero_iff.mp hx
        have hxy : 4 ≤ ‖x - y‖ := by
          have := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at this; linarith
        rw [show g_far y = uPos y ^ p from Set.indicator_of_mem hy8 _,
          abs_of_nonneg (huPosp_nn y)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hxy (by linarith)) (huPosp_nn y)
      · simp only [g_far, Set.indicator_of_notMem hy8, mul_zero]; positivity
    rw [rieszPotentialReal_def]
    calc ∫ y, ‖x - y‖ ^ (α - (N : ℝ)) * g_far y
        ≤ ∫ y, (4 : ℝ) ^ (α - (N : ℝ)) * |uPos y ^ p| :=
          integral_mono ((isRieszIntegrableAt_iff α g_far x).mp hx_int)
            ((hup_int.congr huPosp_ae.symm).abs.const_mul _) hpt
      _ = C_far := by
          rw [integral_const_mul]
          congr 1
          exact integral_congr_ae (huPosp_ae.mono fun y hy ↦ by simp [hy])
  · have hg_meas : AEStronglyMeasurable g_far volume :=
      (hup_loc.aestronglyMeasurable.congr huPosp_ae.symm).indicator measurableSet_ball.compl
    have hint_tail : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ (α - (N : ℝ) - αbar)) (ball 0 8)ᶜ volume := by
      have hsub : (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ ⊆ (closedBall 0 4)ᶜ :=
        compl_subset_compl.mpr (closedBall_subset_ball (by norm_num))
      exact ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin N))
        (mu := volume) (R := 4) (by norm_num)).mpr (by rw [hfin]; linarith)).mono_set hsub
    let C_t : ℝ := c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ))
    let C_far : ℝ := C_t * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ,
      ‖y‖ ^ (α - (N : ℝ) - αbar)
    refine ⟨C_far, by
      dsimp [C_far, C_t]
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball.compl
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), fun x hx ↦ ?_⟩
    have hpt : ∀ y ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ,
        ‖x - y‖ ^ (α - (N : ℝ)) * g_far y ≤ C_t * ‖y‖ ^ (α - (N : ℝ) - αbar) := fun y hy ↦ by
      have hy_ge : 8 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
      have hy_pos : 0 < ‖y‖ := by linarith
      have hx_lt : ‖x‖ < 4 := mem_ball_zero_iff.mp hx
      have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at this; linarith
      have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
      have hu_eq_y : uPos y = u y := max_eq_left (hu_nn y hy_ne)
      rw [show g_far y = u y ^ p by simp [g_far, hy, hu_eq_y]]
      calc ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) * (c₀ * ‖y‖ ^ (-αbar)) :=
            mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith))
              (hup_far y (by linarith)) (Real.rpow_nonneg (hu_nn y hy_ne) p) (by positivity)
        _ = C_t * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-αbar)) := by
            rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le, ← one_div]
            dsimp [C_t]; ring
        _ = C_t * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
            rw [← Real.rpow_add hy_pos, ← sub_eq_add_neg]
    have hint_c : IntegrableOn (fun y ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g_far y)
        (ball 0 8)ᶜ volume := by
      have hk_meas : AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
        (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
      refine (hint_tail.const_mul C_t).mono' (hk_meas.restrict.mul hg_meas.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      have hnn : 0 ≤ ‖x - y‖ ^ (α - (N : ℝ)) * g_far y :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Set.indicator_nonneg (fun _ _ ↦ huPosp_nn _) y)
      rw [Real.norm_of_nonneg hnn]
      exact hpt y hy
    have hint_in : IntegrableOn (fun y ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g_far y)
        (ball 0 8) volume :=
      integrableOn_zero.congr_fun (fun y hy ↦ by simp [g_far, hy]) measurableSet_ball
    have hx_int : IsRieszIntegrableAt α g_far x := by
      rw [isRieszIntegrableAt_iff, ← integrableOn_univ,
        ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 8)]
      exact hint_in.union hint_c
    refine ⟨hx_int, ?_⟩
    have hsplit : rieszPotentialReal α g_far x =
        ∫ y in (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ,
          ‖x - y‖ ^ (α - (N : ℝ)) * g_far y := by
      rw [rieszPotentialReal_def, ← setIntegral_univ,
        ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 8),
        setIntegral_union disjoint_compl_right measurableSet_ball.compl hint_in hint_c]
      have h0 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 8,
          ‖x - y‖ ^ (α - (N : ℝ)) * g_far y = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [g_far, hy]
      rw [h0, zero_add]
    rw [hsplit]
    dsimp [C_far]
    rw [← integral_const_mul]
    exact setIntegral_mono_ae_restrict hint_c (hint_tail.const_mul C_t)
      ((ae_restrict_mem measurableSet_ball.compl).mono fun y hy ↦ hpt y hy)

/-- Initial step of the scale-invariant regularity estimate in the subcritical regime Eq. (1.8):
either `v(x) = 𝔾[f](x)` is already bounded by `C ‖x‖^{2 - N}` on `0 < ‖x‖ ≤ 1`, or `v` belongs to
`L^{m₁}(B_4)` for some exponent `m₁ > N / (N - 2)`. -/
lemma exists_memLp_or_scaleInvariant_step0 {N : ℕ} {α p q k M_f : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1) (hM_f : 0 ≤ M_f)
    (hreg : IsSubcriticalDiracRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)))
    (hf_loc : LocallyIntegrable
      (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume)
    (hf_compl2 : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume,
      y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
      |rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q| ≤ M_f)
    (hf_green_int : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      IsGreenIntegrableAt (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x)
    (heq_gp : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      u x = greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x +
        k * greenKernel x) :
    let f : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
    let v : EuclideanSpace ℝ (Fin N) → ℝ := greenPotential f
    (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ ≤ 1 →
      v x ≤ C * ‖x‖ ^ (2 - (N : ℝ))) ∨
    ∃ m₁ : ℝ, (N : ℝ) / ((N : ℝ) - 2) < m₁ ∧
      MemLp v (ENNReal.ofReal m₁) (volume.restrict (ball 0 4)) := by
  obtain ⟨hNpos, hN3, hN0, hfin, _⟩ := dim_propsSIB hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hN_crit : 1 < (N : ℝ) / ((N : ℝ) - 2) := (one_lt_div hN2).mpr (by linarith)
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  let v : EuclideanSpace ℝ (Fin N) → ℝ := greenPotential f
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  have huPos_eq : ∀ x ≠ 0, uPos x = u x := fun x hx ↦ max_eq_left (hnn x hx)
  have huPos_nn : ∀ y, 0 ≤ uPos y := fun y ↦ le_max_right _ _
  have huPos_meas : Measurable uPos :=
    measurable_of_continuousOn_compl_zeroSIB
      (fun x hx ↦ (hu.contDiffOn.continuousOn x hx).sup continuousWithinAt_const)
  have hv_ae_k : uPos =ᵐ[volume] fun x ↦ v x + k * greenKernel x :=
    (ae_ne_zeroSIB hNpos).mono fun x hx ↦ by
      dsimp only; rw [huPos_eq x hx, heq_gp x hx]
  let L₀ : ℝ := max (max 1 p) ((N : ℝ) * (p + q) / ((N : ℝ) + α))
  have hL₀_lt : L₀ < (N : ℝ) / ((N : ℝ) - 2) := by
    obtain ⟨hpq_crit, hp_crit⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
    have h1 : (N : ℝ) * (p + q) / ((N : ℝ) + α) < (N : ℝ) / ((N : ℝ) - 2) := by
      rw [div_lt_iff₀ (by positivity)]
      calc (N : ℝ) * (p + q)
          < (N : ℝ) * (((N : ℝ) + α) / ((N : ℝ) - 2)) := mul_lt_mul_of_pos_left hpq_crit hN0
        _ = (N : ℝ) / ((N : ℝ) - 2) * ((N : ℝ) + α) := by ring
    exact max_lt (max_lt hN_crit hp_crit) h1
  let m₀ : ℝ := (L₀ + (N : ℝ) / ((N : ℝ) - 2)) / 2
  have hm0_gt_L0 : L₀ < m₀ := by dsimp [m₀]; linarith
  have hm0_lt_crit : m₀ < (N : ℝ) / ((N : ℝ) - 2) := by dsimp [m₀]; linarith
  have hm0_gt_1 : 1 < m₀ := ((le_max_left 1 p).trans (le_max_left _ _)).trans_lt hm0_gt_L0
  have hm0_pos : 0 < m₀ := zero_lt_one.trans hm0_gt_1
  have hp_lt_m0 : p < m₀ := ((le_max_right 1 p).trans (le_max_left _ _)).trans_lt hm0_gt_L0
  have hpq_m0 : (p + q) / m₀ < 1 + α / (N : ℝ) := by
    have h1 : (N : ℝ) * (p + q) / ((N : ℝ) + α) < m₀ := (le_max_right _ _).trans_lt hm0_gt_L0
    have hmul : (N : ℝ) * (p + q) < m₀ * ((N : ℝ) + α) := (div_lt_iff₀ (by positivity)).mp h1
    have h1α : 1 + α / (N : ℝ) = ((N : ℝ) + α) / (N : ℝ) := by field_simp [hN0.ne']
    rw [h1α, div_lt_div_iff₀ hm0_pos hN0]
    nlinarith
  have hv_mem_b8 : MemLp v (ENNReal.ofReal m₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 8)) := by
    let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator f
    let f₂ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator f
    have hf₁_int : Integrable f₁ volume :=
      ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 8)).mono_set
        ball_subset_closedBall).integrable_indicator measurableSet_ball
    have hf₂_meas : AEStronglyMeasurable f₂ volume :=
      hf_loc.aestronglyMeasurable.indicator measurableSet_ball.compl
    have hf₂_bdd : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, |f₂ y| ≤ M_f := by
      filter_upwards [hf_compl2] with y hy
      by_cases hy8 : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8
      · simp [f₂, hy8, hM_f]
      · dsimp [f₂]; rw [Set.indicator_of_mem (mem_compl hy8)]
        exact hy fun hy2 ↦ hy8 (ball_subset_ball (by norm_num) hy2)
    obtain ⟨hgp1_ae, _, _, _⟩ := greenPotential_integrable_of_integrable hf₁_int
    have hgp2_int : ∀ x, IsGreenIntegrableAt f₂ x := isGreenIntegrableAt_of_bdd hf₂_meas hf₂_bdd
    have hgp_split : v =ᵐ[volume] fun x ↦ greenPotential f₁ x + greenPotential f₂ x :=
      hgp1_ae.mono fun x hx1 ↦ by
        dsimp [v]
        have hsum : f = f₁ + f₂ := funext fun y ↦ by
          by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 <;> simp [f₁, f₂, hy]
        rw [hsum, greenPotential_add hx1 (hgp2_int x)]
    have hgp1_eq_conv : greenPotential f₁ =
        f₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (greenKernel (N := N)) := funext fun x ↦ by
      rw [greenPotential_def, convolution_def]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
    have hgp1_mem : MemLp (greenPotential f₁) (ENNReal.ofReal m₀) volume := by
      rw [MemLp, hgp1_eq_conv]
      have hK_mem := memLp_greenKernel_of_lt hN hm0_gt_1.le hm0_lt_crit
      have hf₁_mem1 : MemLp f₁ 1 volume := memLp_one_iff_integrable.mpr hf₁_int
      have h_young := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
        (ContinuousLinearMap.lsmul ℝ ℝ) (f := f₁) (g := greenKernel (N := N)) (μ := volume)
        (p := 1) (r := ENNReal.ofReal m₀) (q := ENNReal.ofReal m₀)
        le_rfl (ENNReal.one_le_ofReal.mpr hm0_gt_1.le) (by simp)
        hf₁_int.aestronglyMeasurable measurable_greenKernel.aestronglyMeasurable
      exact h_young.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top hf₁_mem1.eLpNorm_lt_top) hK_mem.eLpNorm_lt_top)
    have hgp2_mem : MemLp (greenPotential f₂) (ENNReal.ofReal m₀)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 8)) :=
      memLp_of_ae_bound_ball hm0_pos
        ((contDiff_one_greenPotential_of_bdd hf₂_meas
          hf₂_bdd).continuous.aestronglyMeasurable.restrict)
        (ae_of_all _ fun x ↦ abs_greenPotential_le_of_bdd hf₂_bdd x)
    exact ((hgp1_mem.mono_measure Measure.restrict_le_self).add hgp2_mem).ae_eq
      (ae_restrict_of_ae hgp_split.symm)
  have huPos_b8_mem : MemLp uPos (ENNReal.ofReal m₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 8)) := by
    have hK_mem := (memLp_greenKernel_of_lt hN hm0_gt_1.le hm0_lt_crit).const_mul k
    exact (hv_mem_b8.add (hK_mem.mono_measure Measure.restrict_le_self)).ae_eq
      (ae_restrict_of_ae hv_ae_k.symm)
  obtain ⟨C_far8, hC_far8_nn, hC_far8⟩ :=
    exists_rieszPotentialReal_compl_ball8_bdd hN hα₀ hαN hnn
      (hup_decay.imp_right fun ⟨h1, αbar, c₀, h2, h3, h4, h5⟩ ↦ ⟨h1, αbar, c₀, h2, h3, h4.le, h5⟩)
  let ε_s : ℝ := min ((1 - q) / 4) ((1 - α / (N : ℝ)) / 2)
  have hε_s_pos : 0 < ε_s := lt_min (div_pos (sub_pos.mpr hq₁) (by norm_num))
    (half_pos (sub_pos.mpr ((div_lt_one hN0).mpr hαN)))
  have hε_s_q : ε_s ≤ (1 - q) / 4 := min_le_left _ _
  have hε_s_α : ε_s ≤ (1 - α / (N : ℝ)) / 2 := min_le_right _ _
  let inv_s : ℝ := max (p / m₀) (α / (N : ℝ) + ε_s)
  let s : ℝ := inv_s⁻¹
  have hαN_lt1 : α / (N : ℝ) + ε_s < 1 := by
    have : α / (N : ℝ) < 1 := (div_lt_one hN0).mpr hαN
    linarith
  have hpm_lt1 : p / m₀ < 1 := (div_lt_one hm0_pos).mpr hp_lt_m0
  have hinv_s_gt_αN : α / (N : ℝ) < inv_s :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hε_s_pos) (le_max_right _ _)
  have hinv_s_pos : 0 < inv_s := lt_trans (div_pos hα₀ hN0) hinv_s_gt_αN
  have hinv_s_lt1 : inv_s < 1 := max_lt hpm_lt1 hαN_lt1
  have hs_gt1 : 1 < s := (one_lt_inv₀ hinv_s_pos).mpr hinv_s_lt1
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hps_le_m0 : p * s ≤ m₀ := by
    have h1 : p / m₀ ≤ inv_s := le_max_left _ _
    calc p * s = p / inv_s := (div_eq_mul_inv p inv_s).symm
      _ ≤ p / (p / m₀) := div_le_div_of_nonneg_left hp₀.le (div_pos hp₀ hm0_pos) h1
      _ = m₀ := by field_simp [hp₀.ne', hm0_pos.ne']
  let inv_rI : ℝ := inv_s - α / (N : ℝ)
  let r_I : ℝ := inv_rI⁻¹
  have hinv_rI_ge_ε : ε_s ≤ inv_rI := by
    dsimp [inv_rI, inv_s]; linarith [le_max_right (p / m₀) (α / (N : ℝ) + ε_s)]
  have hinv_rI_pos : 0 < inv_rI := hε_s_pos.trans_le hinv_rI_ge_ε
  have hinv_rI_lt1 : inv_rI < 1 := by dsimp [inv_rI]; linarith [div_pos hα₀ hN0]
  have hrI_gt1 : 1 < r_I := (one_lt_inv₀ hinv_rI_pos).mpr hinv_rI_lt1
  have hrI_pos : 0 < r_I := zero_lt_one.trans hrI_gt1
  let g_near : EuclideanSpace ℝ (Fin N) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator (fun y ↦ uPos y ^ p)
  have hg_near_meas : AEStronglyMeasurable g_near volume :=
    (huPos_meas.pow_const p).aestronglyMeasurable.indicator measurableSet_ball
  have hg_near_mem : MemLp g_near (ENNReal.ofReal s) volume := by
    rw [MemLp]
    have hps_pos : 0 < p * s := mul_pos hp₀ hs_pos
    have hs_inv : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal p * (ENNReal.ofReal (p * s))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_inv_of_pos hps_pos,
        ← ENNReal.ofReal_mul hp₀.le]
      congr 1; field_simp [hp₀.ne', hs_pos.ne']
    have h_rpow := TauCeti.eLpNorm_le_eLpNorm_rpow
      (f := (ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos) (u := g_near)
      (p := ENNReal.ofReal (p * s)) (s := ENNReal.ofReal s) hp₀.le hg_near_meas hs_inv
      (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8
        · simp only [g_near, Set.indicator_of_mem hy, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (huPos_nn y) p), abs_of_nonneg (huPos_nn y)]
          exact le_rfl
        · simp [g_near, hy, Real.zero_rpow hp₀.ne'])
    have h_mon : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
        (ENNReal.ofReal (p * s)) volume < ⊤ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
      have h_le := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := uPos) (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 8))
        (ENNReal.ofReal_le_ofReal hps_le_m0) huPos_meas.aestronglyMeasurable.restrict
      refine h_le.trans_lt (ENNReal.mul_lt_top huPos_b8_mem.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ?_ ?_))
      · rw [ENNReal.toReal_ofReal hps_pos.le, ENNReal.toReal_ofReal hm0_pos.le, sub_nonneg]
        exact one_div_le_one_div_of_le hps_pos hps_le_m0
      · simpa [Measure.restrict_apply_univ] using measure_ball_lt_top.ne
    exact h_rpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp₀.le h_mon.ne)
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  let rI_nn : ℝ≥0 := ⟨r_I, hrI_pos.le⟩
  obtain ⟨_, hC_hls⟩ := by
    have hp_nn : 1 < s_nn := Subtype.mk_lt_mk.mpr hs_gt1
    have hpq_nn : (rI_nn : ℝ)⁻¹ =
        (s_nn : ℝ)⁻¹ - α / Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [hfin]
      change r_I⁻¹ = s⁻¹ - α / (N : ℝ)
      simp only [r_I, s, inv_rI, inv_inv]
    exact TauCeti.exists_eLpNorm_rieszPotential_le (E := EuclideanSpace ℝ (Fin N))
      (F := ℝ) volume hα₀ hp_nn hpq_nn
  have hI_near_eLp : eLpNorm (TauCeti.rieszPotential volume α g_near)
      (ENNReal.ofReal r_I) volume < ⊤ := by
    have h_bnd := hC_hls g_near
    have hp_eq : (s_nn : ℝ≥0∞) = ENNReal.ofReal s := ENNReal.ofReal_coe_nnreal.symm
    have hq_eq : (rI_nn : ℝ≥0∞) = ENNReal.ofReal r_I := ENNReal.ofReal_coe_nnreal.symm
    rw [hp_eq, hq_eq] at h_bnd
    exact h_bnd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_near_mem.eLpNorm_lt_top)
  have hI_near_lt_top : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume,
      TauCeti.rieszPotential volume α g_near x < ⊤ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top (by simpa using hrI_pos) hI_near_eLp.ne
  have hg_near_int_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α g_near x :=
    hI_near_lt_top.mono fun x hx ↦
      (isRieszIntegrableAt_iff_rieszPotential_lt_top hNpos hg_near_meas
        (ae_of_all _ fun y ↦
          Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) y)).mpr hx
  let φ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ (TauCeti.rieszPotential volume α g_near x).toReal + C_far8
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) :=
    ((TauCeti.aemeasurable_rieszPotential
      hg_near_meas.eNorm).ennreal_toReal.aestronglyMeasurable.add_const C_far8).restrict
  have hφ_eLp : eLpNorm φ (ENNReal.ofReal r_I)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) < ⊤ := by
    have hrI_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r_I := ENNReal.one_le_ofReal.mpr hrI_gt1.le
    have h1 : eLpNorm (fun x ↦ (TauCeti.rieszPotential volume α g_near x).toReal)
        (ENNReal.ofReal r_I) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) < ⊤ := by
      refine (MeasureTheory.eLpNorm_mono_eNorm
        ((TauCeti.aemeasurable_rieszPotential
          hg_near_meas.eNorm).ennreal_toReal.aestronglyMeasurable.restrict)
        (fun x ↦ by
          change ‖(TauCeti.rieszPotential volume α g_near x).toReal‖ₑ ≤
            ‖TauCeti.rieszPotential volume α g_near x‖ₑ
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le)).trans_lt
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hI_near_eLp)
    have h2 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ C_far8)
        (ENNReal.ofReal r_I) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) < ⊤ :=
      (memLp_of_ae_bound_ball hrI_pos aestronglyMeasurable_const
        (ae_of_all _ fun _ ↦ (abs_of_nonneg hC_far8_nn).le)).eLpNorm_lt_top
    exact (eLpNorm_add_le hrI_ge1).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ uPos x ^ q
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) :=
    (huPos_meas.pow_const q).aestronglyMeasurable.restrict
  have huPos_b4_mem : MemLp uPos (ENNReal.ofReal m₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) :=
    huPos_b8_mem.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)
  have hψ_eLp : eLpNorm ψ (ENNReal.ofReal (m₀ / q))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) < ⊤ := by
    have hmq_pos : 0 < m₀ / q := div_pos hm0_pos hq₀
    have hinv_q : (ENNReal.ofReal (m₀ / q))⁻¹ = ENNReal.ofReal q * (ENNReal.ofReal m₀)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hmq_pos, ← ENNReal.ofReal_inv_of_pos hm0_pos,
        ← ENNReal.ofReal_mul hq₀.le]
      congr 1; field_simp [hm0_pos.ne', hq₀.ne']
    have h_rpow := TauCeti.eLpNorm_le_eLpNorm_rpow
      (f := uPos) (u := ψ) (p := ENNReal.ofReal m₀) (s := ENNReal.ofReal (m₀ / q))
      hq₀.le hψ_meas hinv_q (ae_of_all _ fun y ↦ by
        simp only [ψ, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (huPos_nn y) q),
          abs_of_nonneg (huPos_nn y)]
        exact le_rfl)
    exact h_rpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq₀.le huPos_b4_mem.eLpNorm_lt_top.ne)
  let inv_rf : ℝ := inv_rI + q / m₀
  let r_f : ℝ := inv_rf⁻¹
  have hinv_rf_pos : 0 < inv_rf := add_pos hinv_rI_pos (div_pos hq₀ hm0_pos)
  have hinv_rf_lt1 : inv_rf < 1 := by
    have h1 : (p + q) / m₀ - α / (N : ℝ) < 1 := by linarith
    have h2 : ε_s + q / m₀ < 1 := by
      have hqm : q / m₀ < q := (div_lt_iff₀ hm0_pos).mpr (by nlinarith)
      linarith
    dsimp [inv_rf, inv_rI, inv_s]
    rcases le_total (p / m₀) (α / (N : ℝ) + ε_s) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]
      linarith [show p / m₀ - α / (N : ℝ) + q / m₀ = (p + q) / m₀ - α / (N : ℝ) by ring]
  have hrf_gt1 : 1 < r_f := (one_lt_inv₀ hinv_rf_pos).mpr hinv_rf_lt1
  have hrf_pos : 0 < r_f := zero_lt_one.trans hrf_gt1
  have hf_b4_mem : MemLp f (ENNReal.ofReal r_f)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) := by
    have h_ht : ENNReal.HolderTriple (ENNReal.ofReal r_I) (ENNReal.ofReal (m₀ / q))
        (ENNReal.ofReal r_f) := by
      have hmq_pos : 0 < m₀ / q := div_pos hm0_pos hq₀
      have heq : ((ENNReal.ofReal r_I)⁻¹ + (ENNReal.ofReal (m₀ / q))⁻¹)⁻¹ = ENNReal.ofReal r_f := by
        rw [← ENNReal.ofReal_inv_of_pos hrI_pos, ← ENNReal.ofReal_inv_of_pos hmq_pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hrI_pos.le) (inv_nonneg.mpr hmq_pos.le),
          ← ENNReal.ofReal_inv_of_pos (by dsimp [r_I]; positivity)]
        congr 1; simp [r_f, inv_rf, r_I, div_eq_mul_inv]
      exact heq ▸ ENNReal.HolderTriple.of (ENNReal.ofReal r_I) (ENNReal.ofReal (m₀ / q))
    have h_prod :=
      MeasureTheory.eLpNorm_smul_le_mul_eLpNorm hφ_meas hψ_meas (hpqr := h_ht)
    have h_prod_lt : eLpNorm (φ • ψ) (ENNReal.ofReal r_f)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) < ⊤ :=
      h_prod.trans_lt (ENNReal.mul_lt_top hφ_eLp hψ_eLp)
    have hf_le_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4),
        ‖f x‖ ≤ ‖(φ • ψ) x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zeroSIB hNpos),
        ae_restrict_of_ae hg_near_int_ae] with x hx hx0 hx_near
      obtain ⟨hx_far, hx_far_le⟩ := hC_far8 x hx
      have huPosp_ae : (fun z ↦ uPos z ^ p) =ᵐ[volume] (fun z ↦ u z ^ p) :=
        (ae_ne_zeroSIB hNpos).mono fun z hz ↦ by dsimp only; rw [huPos_eq z hz]
      have hI_eq : rieszPotentialReal α (fun z ↦ u z ^ p) x =
          rieszPotentialReal α g_near x +
            rieszPotentialReal α ((ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator
              (fun y ↦ uPos y ^ p)) x := by
        rw [← rieszPotentialReal_congr_ae huPosp_ae]
        have hsplit : (fun z ↦ uPos z ^ p) =
            g_near + (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator (fun y ↦ uPos y ^ p) :=
          funext fun y ↦ by by_cases hy : y ∈ ball 0 8 <;> simp [g_near, hy]
        conv_lhs => rw [hsplit]
        exact rieszPotentialReal_add hx_near hx_far
      have hI_near_eq : rieszPotentialReal α g_near x =
          (TauCeti.rieszPotential volume α g_near x).toReal :=
        rieszPotentialReal_eq_toReal_rieszPotential hNpos
          (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) y)
          hx_near
      have hf_x_nn : 0 ≤ f x := mul_nonneg
        (rieszPotentialReal_nonneg_of_ae (huPosp_ae.symm.mono fun z hz ↦ by
          dsimp only at hz; rw [hz]; exact Real.rpow_nonneg (huPos_nn z) p))
        (Real.rpow_nonneg (hnn x hx0) q)
      have hI_le_φ : rieszPotentialReal α (fun z ↦ u z ^ p) x ≤ φ x := by
        rw [hI_eq, hI_near_eq]; exact add_le_add_right hx_far_le _ |>.trans_eq rfl
      have hφ_nn : 0 ≤ φ x := add_nonneg ENNReal.toReal_nonneg hC_far8_nn
      have hψ_nn : 0 ≤ ψ x := Real.rpow_nonneg (huPos_nn x) q
      rw [Real.norm_of_nonneg hf_x_nn]
      change f x ≤ ‖φ x * ψ x‖
      rw [Real.norm_of_nonneg (mul_nonneg hφ_nn hψ_nn)]
      dsimp [f, ψ]
      rw [← huPos_eq x hx0]
      exact mul_le_mul_of_nonneg_right hI_le_φ hψ_nn
    exact (MeasureTheory.eLpNorm_mono_ae hf_loc.aestronglyMeasurable.restrict hf_le_ae).trans_lt
      h_prod_lt
  let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator f
  let g₂ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ.indicator f
  have hg₁_int : Integrable g₁ volume :=
    ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 4)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hg₁_mem : MemLp g₁ (ENNReal.ofReal r_f) volume := by
    rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact hf_b4_mem.eLpNorm_lt_top
  have hg₂_meas : AEStronglyMeasurable g₂ volume :=
    hf_loc.aestronglyMeasurable.indicator measurableSet_ball.compl
  have hg₂_bdd : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, |g₂ y| ≤ M_f := by
    filter_upwards [hf_compl2] with y hy
    by_cases hy4 : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4
    · simp [g₂, hy4, hM_f]
    · dsimp [g₂]; rw [Set.indicator_of_mem (mem_compl hy4)]
      exact hy fun hy2 ↦ hy4 (ball_subset_ball (by norm_num) hy2)
  have hg₂_int : ∀ x, IsGreenIntegrableAt g₂ x := isGreenIntegrableAt_of_bdd hg₂_meas hg₂_bdd
  have hg₁_int_pt : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      IsGreenIntegrableAt g₁ x := fun x hx ↦ by
    have hsub : g₁ = f - g₂ := funext fun y ↦ by
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 <;> simp [g₁, g₂, hy]
    rw [hsub]
    exact isGreenIntegrableAt_sub (hf_green_int x hx) (hg₂_int x)
  have hv_split_pt : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      v x = greenPotential g₁ x + greenPotential g₂ x := fun x hx ↦ by
    dsimp [v]
    rw [show f = g₁ + g₂ from funext fun y ↦ by
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 <;> simp [g₁, g₂, hy],
      greenPotential_add (hg₁_int_pt x hx) (hg₂_int x)]
  obtain ⟨hgp1_ae_int, _, _, _⟩ := greenPotential_integrable_of_integrable hg₁_int
  have hv_split_ae : v =ᵐ[volume] fun x ↦ greenPotential g₁ x + greenPotential g₂ x :=
    hgp1_ae_int.mono fun x hx1 ↦ by
      dsimp [v]
      rw [show f = g₁ + g₂ from funext fun y ↦ by
        by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 <;> simp [g₁, g₂, hy],
        greenPotential_add hx1 (hg₂_int x)]
  by_cases h_done : inv_rf < 2 / (N : ℝ)
  · left
    let inv_rf' : ℝ := 1 - inv_rf
    let r_f' : ℝ := inv_rf'⁻¹
    have hinv_rf'_pos : 0 < inv_rf' := by dsimp [inv_rf']; linarith
    have hrf'_gt1 : 1 < r_f' := (one_lt_inv₀ hinv_rf'_pos).mpr (by dsimp [inv_rf']; linarith)
    have hrf'_crit : r_f' < (N : ℝ) / ((N : ℝ) - 2) := by
      have hinv_gt : ((N : ℝ) - 2) / (N : ℝ) < inv_rf' := by
        dsimp [inv_rf']; linarith [show ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) by
          field_simp [hN0.ne']]
      calc r_f' = inv_rf'⁻¹ := rfl
        _ < (((N : ℝ) - 2) / (N : ℝ))⁻¹ := inv_strictAnti₀ (div_pos hN2 hN0) hinv_gt
        _ = (N : ℝ) / ((N : ℝ) - 2) := by rw [inv_div]
    have hK_mem : MemLp (greenKernel (N := N)) (ENNReal.ofReal r_f') volume :=
      memLp_greenKernel_of_lt hN hrf'_gt1.le hrf'_crit
    have hconj : Real.HolderConjugate r_f r_f' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hrf_gt1, ?_⟩
      simp only [r_f, r_f', inv_rf', inv_inv]; ring
    have hK_lin : ∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ ^ r_f' < ⊤ := by
      have hrp_pos : 0 < r_f' := zero_lt_one.trans hrf'_gt1
      have h_eLp := hK_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hrp_pos) ENNReal.ofReal_ne_top
        measurable_greenKernel.aestronglyMeasurable, ENNReal.toReal_ofReal hrp_pos.le] at h_eLp
      exact lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hrp_pos)] at h_eLp
        exact lt_irrefl ⊤ h_eLp
    have hg₁_lin : ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖g₁ y‖ₑ ^ r_f < ⊤ := by
      have h_eLp := hg₁_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hrf_pos) ENNReal.ofReal_ne_top
        hg₁_int.aestronglyMeasurable, ENNReal.toReal_ofReal hrf_pos.le] at h_eLp
      exact lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hrf_pos)] at h_eLp
        exact lt_irrefl ⊤ h_eLp
    let C_enn : ℝ≥0∞ :=
      (∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ ^ r_f') ^ (1 / r_f') *
      (∫⁻ y : EuclideanSpace ℝ (Fin N), ‖g₁ y‖ₑ ^ r_f) ^ (1 / r_f)
    have hC_enn_lt : C_enn < ⊤ := ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans hrf'_gt1).le)
        hK_lin.ne)
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hrf_pos.le) hg₁_lin.ne)
    have hgp1_bd : ∀ x : EuclideanSpace ℝ (Fin N), |greenPotential g₁ x| ≤ C_enn.toReal :=
      fun x ↦ by
        have h_hol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm
          (f := fun y ↦ ‖greenKernel (x - y)‖ₑ) (g := fun y ↦ ‖g₁ y‖ₑ)
          (measurable_greenKernel.comp (measurable_const.sub measurable_id)).eNorm.aemeasurable
          hg₁_int.aestronglyMeasurable.eNorm
        have hK_shift : ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖greenKernel (x - y)‖ₑ ^ r_f' =
            ∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ ^ r_f' := by
          simp_rw [greenKernel_sub_comm x]
          exact lintegral_sub_right_eq_self (fun z ↦ ‖greenKernel z‖ₑ ^ r_f') x
        rw [hK_shift] at h_hol
        have h_norm_int : ‖greenPotential g₁ x‖ₑ ≤ C_enn := by
          rw [greenPotential_def]
          refine (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans ?_
          calc ∫⁻ y, ‖greenKernel (x - y) * g₁ y‖ₑ
              = ∫⁻ y, ‖greenKernel (x - y)‖ₑ * ‖g₁ y‖ₑ := by simp_rw [eNorm_mul]
            _ ≤ C_enn := by simpa [C_enn] using h_hol
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hC_enn_lt.ne]
        simpa [Real.eNorm_eq_ofReal_abs] using h_norm_int
    refine ⟨C_enn.toReal + M_f + 1, by positivity, fun x hx hx1 ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1_le : (1 : ℝ) ≤ ‖x‖ ^ (2 - (N : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx1 (by linarith)
    have hvx : v x ≤ C_enn.toReal + M_f := by
      rw [hv_split_pt x hx]
      exact (le_abs_self _).trans ((abs_add_le _ _).trans
        (add_le_add (hgp1_bd x) (abs_greenPotential_le_of_bdd hg₂_bdd x)))
    have h_nn : 0 ≤ C_enn.toReal + M_f + 1 :=
      add_nonneg (add_nonneg ENNReal.toReal_nonneg hM_f) zero_le_one
    exact hvx.trans ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right h_nn h1_le))
  · right
    push Not at h_done
    let δ_t : ℝ := min (1 / (2 * (N : ℝ))) ((1 - inv_rf) / 2)
    have hδ_t_pos : 0 < δ_t := lt_min (by positivity) (half_pos (sub_pos.mpr hinv_rf_lt1))
    let inv_t : ℝ := ((N : ℝ) - 2) / (N : ℝ) + δ_t
    let t : ℝ := inv_t⁻¹
    have hinv_t_gt : ((N : ℝ) - 2) / (N : ℝ) < inv_t := lt_add_of_pos_right _ hδ_t_pos
    have hinv_t_pos : 0 < inv_t := lt_trans (div_pos hN2 hN0) hinv_t_gt
    have hinv_t_lt1 : inv_t < 1 := by
      have h1 : δ_t ≤ 1 / (2 * (N : ℝ)) := min_le_left _ _
      have h2 : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp [hN0.ne']
      have h3 : 1 / (2 * (N : ℝ)) < 2 / (N : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hN0]; linarith
      dsimp [inv_t]; linarith
    have ht_gt1 : 1 < t := (one_lt_inv₀ hinv_t_pos).mpr hinv_t_lt1
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have ht_crit : t < (N : ℝ) / ((N : ℝ) - 2) := by
      calc t = inv_t⁻¹ := rfl
        _ < (((N : ℝ) - 2) / (N : ℝ))⁻¹ := inv_strictAnti₀ (div_pos hN2 hN0) hinv_t_gt
        _ = (N : ℝ) / ((N : ℝ) - 2) := by rw [inv_div]
    let inv_m₁ : ℝ := inv_rf + inv_t - 1
    let m₁ : ℝ := inv_m₁⁻¹
    have hinv_m1_pos : 0 < inv_m₁ := by
      have : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp [hN0.ne']
      dsimp [inv_m₁, inv_t]; linarith
    have hinv_m1_lt : inv_m₁ < ((N : ℝ) - 2) / (N : ℝ) := by
      have h1 : δ_t ≤ (1 - inv_rf) / 2 := min_le_right _ _
      dsimp [inv_m₁, inv_t]; linarith
    have hm1_gt_crit : (N : ℝ) / ((N : ℝ) - 2) < m₁ := by
      calc (N : ℝ) / ((N : ℝ) - 2) = (((N : ℝ) - 2) / (N : ℝ))⁻¹ := (inv_div _ _).symm
        _ < inv_m₁⁻¹ := inv_strictAnti₀ hinv_m1_pos hinv_m1_lt
    have hK_mem := memLp_greenKernel_of_lt hN ht_gt1.le ht_crit
    have hgp1_eq_conv : greenPotential g₁ =
        g₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (greenKernel (N := N)) := funext fun x ↦ by
      rw [greenPotential_def, convolution_def]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
    have hgp1_mem : MemLp (greenPotential g₁) (ENNReal.ofReal m₁) volume := by
      rw [MemLp, hgp1_eq_conv]
      have hpqr : (ENNReal.ofReal r_f)⁻¹ + (ENNReal.ofReal t)⁻¹ =
          1 + (ENNReal.ofReal m₁)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos hrf_pos, ← ENNReal.ofReal_inv_of_pos ht_pos,
          ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hinv_m1_pos),
          show (m₁ : ℝ)⁻¹ = inv_m₁ from inv_inv _,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hrf_pos.le) (inv_nonneg.mpr ht_pos.le),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hinv_m1_pos.le]
        congr 1; simp only [r_f, t, inv_inv]; dsimp [inv_m₁]; ring
      have h_young := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
        (ContinuousLinearMap.lsmul ℝ ℝ) (f := g₁) (g := greenKernel (N := N)) (μ := volume)
        (p := ENNReal.ofReal r_f) (r := ENNReal.ofReal t) (q := ENNReal.ofReal m₁)
        (ENNReal.one_le_ofReal.mpr hrf_gt1.le) (ENNReal.one_le_ofReal.mpr ht_gt1.le) hpqr
        hg₁_int.aestronglyMeasurable measurable_greenKernel.aestronglyMeasurable
      exact h_young.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top hg₁_mem.eLpNorm_lt_top) hK_mem.eLpNorm_lt_top)
    have hgp2_mem : MemLp (greenPotential g₂) (ENNReal.ofReal m₁)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) :=
      memLp_of_ae_bound_ball (inv_pos.mpr hinv_m1_pos)
        ((contDiff_one_greenPotential_of_bdd hg₂_meas
          hg₂_bdd).continuous.aestronglyMeasurable.restrict)
        (ae_of_all _ fun x ↦ abs_greenPotential_le_of_bdd hg₂_bdd x)
    exact ⟨m₁, hm1_gt_crit, ((hgp1_mem.mono_measure Measure.restrict_le_self).add hgp2_mem).ae_eq
      (ae_restrict_of_ae hv_split_ae.symm)⟩

end StepZero

end Papers.arxiv_1610_09062
