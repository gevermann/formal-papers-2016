module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr neighborhoods in
   three-fold difference sets", arXiv:1608.02111 (v1), https://arxiv.org/abs/1608.02111. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02111.CompactConvolution
public import Papers.arxiv_1608_02111.KroneckerFactor
public import Papers.arxiv_1608_02111.WeakLimits

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Kronecker Reduction of Three-Fold Difference Sets

Completion of Section 5.4 and Proposition 4.1 of Griesmer's *Bohr neighborhoods in three-fold
difference sets* (`arXiv:1608.02111v1`):
- universal empirical weak* limit lemma (Lemma 5.5) for Borel measures on compact abelian groups;
- weak $L^2(\mu)$ limit identification (Lemma 5.4) via van der Corput orthogonal vanishing,
  Hilbert-space orthogonal projection onto the Kronecker factor, and Fubini's theorem;
- recurrence-to-sumset reduction (Lemma 5.3) and Proposition 4.1, reducing three-fold difference
  sets in arbitrary countable abelian groups to three-fold convolutions on compact Hausdorff
  second-countable abelian groups.

## Main declarations

- `folnerEmpiricalMeasure`, `integral_folnerEmpiricalMeasure`, `measureWeakFunctional`,
  `lemWeakStar_of_regular`, `lemWeakStar`, `lemWeakStar_of_subseq`.
- `folnerIndicatorAvgLp`, `folnerKroneckerAvgLp`,
  `tendsto_norm_folnerIndicatorAvgLp_sub_kroneckerAvgLp_zero`, `lemWeakLimits`,
  `exists_weakL2_limit_subseq`.
- `lemRecurrenceToSumset`, `propComplete`.

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Lemma 5.5: `folnerEmpiricalMeasure`, `integral_folnerEmpiricalMeasure`,
  `lemWeakStar_of_regular`, `lemWeakStar`, `lemWeakStar_of_subseq`.
- Lemma 5.4: `folnerIndicatorAvgLp`, `folnerKroneckerAvgLp`,
  `tendsto_norm_folnerIndicatorAvgLp_sub_kroneckerAvgLp_zero`, `lemWeakLimits`,
  `exists_weakL2_limit_subseq`.
- Lemma 5.3: `lemRecurrenceToSumset`.
- Proposition 4.1: `propComplete`.

## Formalization notes

- In `ThreefoldDifferences.tex` (Lemma 5.4, line 412), the displayed limit writes
  $g \circ R_\rho^{-1} \circ \pi$ in place of $g \circ R_\rho^{-a} \circ \pi$, although the
  summation variable is $a \in A_n$ and line 426 in the proof uses $g(\pi(x) - \rho(a)) =
  (g \circ R_\rho^{-a} \circ \pi)(x)$. Formalized with the intended shift $g \circ R_\rho^{-a}
  \circ \pi$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_1608_02111

/-! ### 1. Empirical Borel Measures and Lemma 5.5 -/

section WeakStarEmpirical

variable {Γ Z : Type*}

/-- Empirical Borel measure $\nu_n = |\Phi_n|^{-1} \sum_{\gamma \in A \cap \Phi_n}
\delta_{\rho(\gamma)}$ on $Z$ (Section 5.4, Lemma 5.5). -/
def folnerEmpiricalMeasure [AddCommGroup Γ] [AddCommGroup Z] [MeasurableSpace Z]
    (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ) : Measure Z := by
  classical
  exact ENNReal.ofReal ((Φ n).card : ℝ)⁻¹ •
    ∑ γ ∈ (Φ n).filter (· ∈ A), Measure.dirac (ρ γ)

private lemma finset_sum_dirac_univ_lt_top {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (x : ι → α) :
    (∑ i ∈ s, Measure.dirac (x i)) Set.univ < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨by simp, ih⟩

instance isFiniteMeasure_folnerEmpiricalMeasure [AddCommGroup Γ] [AddCommGroup Z]
    [MeasurableSpace Z] (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ) :
    IsFiniteMeasure (folnerEmpiricalMeasure Φ A ρ n) := by
  classical
  refine ⟨?_⟩
  rw [folnerEmpiricalMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finset_sum_dirac_univ_lt_top _ _)

private lemma integral_finset_sum_dirac {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (x : ι → α) (ψ : α → E) :
    ∫ z, ψ z ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, ψ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hint_a : Integrable ψ (Measure.dirac (x a)) := integrable_dirac eNorm_lt_top
    have hint_t : Integrable ψ (∑ i ∈ t, Measure.dirac (x i)) := by
      clear ha ih
      induction t using Finset.induction_on with
      | empty => exact integrable_zero_measure
      | @insert b u hb ihu =>
        rw [Finset.sum_insert hb, integrable_add_measure]
        exact ⟨integrable_dirac eNorm_lt_top, ihu⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hint_a hint_t,
      integral_dirac, ih]

/-- Integration against `folnerEmpiricalMeasure` computes the empirical average
$|\Phi_n|^{-1} \sum_{\gamma \in A \cap \Phi_n} \psi(\rho(\gamma))$ for any function
$\psi : Z \to E$ (Lemma 5.5). -/
theorem integral_folnerEmpiricalMeasure [AddCommGroup Γ] [AddCommGroup Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ) (ψ : Z → E) :
    ∫ z, ψ z ∂folnerEmpiricalMeasure Φ A ρ n =
      ((Φ n).card : ℝ)⁻¹ • ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ := by
  classical
  rw [folnerEmpiricalMeasure, integral_smul_measure, integral_finset_sum_dirac,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)), Finset.sum_filter]
  congr 1

/-- Weak* linear functional on $C(Z, \mathbb{R})$ associated to a finite Borel measure $\nu$. -/
@[expose] def measureWeakFunctional [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] : WeakDual ℝ C(Z, ℝ) :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun ψ : C(Z, ℝ) ↦ ∫ z, ψ z ∂ν
        map_add' := fun ψ₁ ψ₂ ↦ integral_add
          (ψ₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (ψ₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        map_smul' := fun c ψ ↦ integral_smul c (ψ : Z → ℝ) }
      (ν.real Set.univ)
      fun ψ ↦ by
        have hint : Integrable (fun z ↦ ‖ψ z‖) ν :=
          ψ.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
        calc ‖∫ z, ψ z ∂ν‖ ≤ ∫ z, ‖ψ z‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Z, ‖ψ‖ ∂ν :=
              integral_mono hint (integrable_const _) fun z ↦ ψ.norm_coe_le_norm z
          _ = ν.real Set.univ * ‖ψ‖ := by simp [smul_eq_mul])

@[simp, grind =]
theorem measureWeakFunctional_apply [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] (ψ : C(Z, ℝ)) :
    measureWeakFunctional ν ψ = ∫ z, ψ z ∂ν := rfl

/-- On a compact $T_2$ Borel abelian group, `measureWeakFunctional` of `folnerEmpiricalMeasure`
coincides identically with `folnerSetFunctional`. -/
theorem measureWeakFunctional_folnerEmpiricalMeasure [AddCommGroup Γ] [AddCommGroup Z]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ) :
    measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ n) = folnerSetFunctional Φ A ρ n := by
  refine DFunLike.ext _ _ fun ψ ↦ ?_
  rw [measureWeakFunctional_apply, folnerSetFunctional_apply, integral_folnerEmpiricalMeasure]
  simp [smul_eq_mul]

section LemWeakStar

variable [AddCommGroup Γ] [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

omit [AddCommGroup Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] in
private lemma mapClusterPt_eval_le_lim_kr {α : Type*} {L : WeakDual ℝ C(Z, ℝ)}
    {l : Filter α} {u : α → WeakDual ℝ C(Z, ℝ)} (hL : MapClusterPt L l u)
    (ψ : C(Z, ℝ)) {v : α → ℝ} {b : ℝ} (hle : ∀ i, u i ψ ≤ v i) (hb : Tendsto v l (𝓝 b)) :
    L ψ ≤ b := by
  by_contra! hgt
  let ε : ℝ := (L ψ - b) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hcl : MapClusterPt (L ψ) l (fun i ↦ u i ψ) :=
    hL.map (WeakDual.eval_continuous ψ).continuousAt tendsto_map
  have hfreq : ∃ᶠ i in l, u i ψ ∈ Metric.ball (L ψ) ε :=
    hcl.frequently (Metric.ball_mem_nhds _ hε)
  have hev : ∀ᶠ i in l, v i ∈ Metric.ball b ε := hb.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨i, hi1, hi2⟩ := (hfreq.and_eventually hev).exists
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hi1 hi2
  dsimp only [ε] at hi1 hi2
  linarith [hle i]

omit [AddCommGroup Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] in
private lemma mapClusterPt_eval_eq_of_tendsto_kr {α : Type*} {L : WeakDual ℝ C(Z, ℝ)}
    {l : Filter α} {u : α → WeakDual ℝ C(Z, ℝ)} (hL : MapClusterPt L l u)
    (ψ : C(Z, ℝ)) {b : ℝ} (hb : Tendsto (fun i ↦ u i ψ) l (𝓝 b)) :
    L ψ = b :=
  le_antisymm (mapClusterPt_eval_le_lim_kr hL ψ (fun _ ↦ le_rfl) hb) <| by
    have h := mapClusterPt_eval_le_lim_kr hL (-ψ) (v := fun i ↦ -(u i ψ))
      (fun i ↦ by simp) hb.neg
    simpa using h

omit [T2Space Z] in
private lemma measure_regular_of_addHaar (m : Measure Z) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] : m.Regular := by
  let _ : MeasurableSpace (Multiplicative Z) := ‹MeasurableSpace Z›
  let _ : BorelSpace (Multiplicative Z) := ‹BorelSpace Z›
  have hreg : (TauCeti.haarProb (Multiplicative Z)).Regular := inferInstance
  have hm_eq : (m : Measure (Multiplicative Z)) = TauCeti.haarProb (Multiplicative Z) := by
    let mM : Measure (Multiplicative Z) := m
    have _ : mM.IsHaarMeasure :=
      { map_mul_left_eq_self := fun g ↦ map_add_left_eq_self m g.toAdd
        lt_top_of_isCompact := fun K _ ↦ measure_lt_top m K
        open_pos := fun U hU hne ↦ (hU.measure_pos m hne).ne' }
    have _ : IsProbabilityMeasure mM := ‹IsProbabilityMeasure m›
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure mM (TauCeti.haarProb (Multiplicative Z))
  change (m : Measure (Multiplicative Z)).Regular
  rwa [hm_eq]

/-- **Lemma 5.5 for regular Borel measures**: if $\nu$ is a regular
finite Borel measure on $Z$ that is a weak* limit of the empirical measures $\nu_n$, then
$\nu \ll m$, $d\nu = f\,dm$ for a measurable $f : Z \to [0, 1]$ supported in $\overline{\rho(A)}$,
and $\nu(Z) = d$. -/
theorem lemWeakStar_of_regular (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {A : Set Γ} {d : ℝ}
    (hd_lim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 d))
    {ρ : Γ →+ Z} (hρ_dense : DenseRange ρ)
    (ν : Measure Z) [IsFiniteMeasure ν] [ν.Regular]
    (hν_lim : MapClusterPt (measureWeakFunctional ν) atTop
      (fun n ↦ measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ n))) :
    ν ≪ m ∧ ∃ f : Z → ℝ, Measurable f ∧ (∀ z : Z, f z ∈ Set.Icc 0 1) ∧
      ν = m.withDensity (fun z ↦ ENNReal.ofReal (f z)) ∧
      ν.real Set.univ = d ∧ {z : Z | 0 < f z} ⊆ closure (ρ '' A) := by
  have _ : m.Regular := measure_regular_of_addHaar m
  have hfun : (fun n ↦ measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ n)) =
      folnerSetFunctional Φ A ρ :=
    funext (measureWeakFunctional_folnerEmpiricalMeasure Φ A ρ)
  have hL : MapClusterPt (measureWeakFunctional ν) atTop (folnerSetFunctional Φ A ρ) :=
    hfun ▸ hν_lim
  have hL_le_haar : ∀ ψ : C(Z, ℝ), 0 ≤ ψ → measureWeakFunctional ν ψ ≤ ∫ z : Z, ψ z ∂m :=
    fun ψ hψ ↦ mapClusterPt_eval_le_lim_kr hL ψ
      (v := fun n ↦ ((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, ψ (ρ γ))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun γ _ ↦ by
          by_cases hγ : γ ∈ A
          · simp [hγ]
          · rw [Set.indicator_of_notMem hγ]; exact hψ (ρ γ))
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (tendsto_folnerAvg_continuousMap m hΦ hρ_dense ψ)
  have hone_seq : (fun n ↦ folnerSetFunctional Φ A ρ n 1) =
      fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ) := by
    ext n
    classical
    rw [folnerSetFunctional_apply, div_eq_inv_mul]
    congr 1
    have hsum : ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ (1 : C(Z, ℝ)) (ρ x)) γ =
        (((Φ n).filter (· ∈ A)).card : ℝ) := by
      simp [Set.indicator_apply, Finset.sum_boole]
    rw [hsum]
    have hset : (((Φ n).filter (· ∈ A) : Finset Γ) : Set Γ) = A ∩ (Φ n : Set Γ) := by
      ext x; simp [and_comm]
    rw [← hset, Set.ncard_coe_finset]
  have hL_one : measureWeakFunctional ν 1 = d :=
    mapClusterPt_eval_eq_of_tendsto_kr hL 1 (hone_seq ▸ hd_lim)
  have hν_univ : ν.real Set.univ = d := by
    have h1 : measureWeakFunctional ν 1 = ν.real Set.univ := by
      rw [measureWeakFunctional_apply]; simp
    exact h1.symm.trans hL_one
  have hL_vanish : ∀ ψ : C(Z, ℝ), (∀ z ∈ closure (ρ '' A), ψ z = 0) →
      measureWeakFunctional ν ψ = 0 := fun ψ hψ ↦ by
    refine mapClusterPt_eval_eq_of_tendsto_kr hL ψ (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [folnerSetFunctional_apply]
    have hsum0 : ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        by_cases hγ : γ ∈ A
        · rw [Set.indicator_of_mem hγ]
          exact hψ (ρ γ) (subset_closure ⟨γ, hγ, rfl⟩)
        · exact Set.indicator_of_notMem hγ _
    rw [hsum0, mul_zero]
  have hν_le_m : ν ≤ m := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν S)]
    refine iSup₂_le fun K hKS ↦ iSup_le fun hK ↦ ?_
    refine le_trans ?_ (measure_mono hKS)
    rw [hK.measure_eq_biInf_integral_hasCompactSupport ν,
      hK.measure_eq_biInf_integral_hasCompactSupport m]
    refine iInf_mono fun f ↦ iInf_mono fun hf ↦ iInf_mono fun _ ↦
      iInf_mono fun _ ↦ iInf_mono fun hf0 ↦ ?_
    let ψ : C(Z, ℝ) := ⟨f, hf⟩
    exact ENNReal.ofReal_le_ofReal (hL_le_haar ψ fun z ↦ hf0 z)
  have hν_ac : ν ≪ m := Measure.absolutelyContinuous_of_le hν_le_m
  have hν_compl : ν (closure (ρ '' A))ᶜ = 0 := by
    have hopen : IsOpen (closure (ρ '' A))ᶜ := isClosed_closure.isOpen_compl
    rw [hopen.measurableSet.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν _)]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKU hK
    have hdisj : Disjoint (closure (ρ '' A)) K :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ hKU hz2 hz1
    obtain ⟨ψ, hψ0, hψ1, hψ_mem⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      hK.isClosed hdisj
    have hψ_int0 : ∫ z : Z, ψ z ∂ν = 0 := hL_vanish ψ hψ0
    have hψ_nonneg : 0 ≤ᵐ[ν] ψ := Eventually.of_forall fun z ↦ (hψ_mem z).1
    have hψ_int : Integrable ψ ν :=
      ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hK_le : ∫ z in K, ψ z ∂ν ≤ ∫ z : Z, ψ z ∂ν :=
      setIntegral_le_integral hψ_int hψ_nonneg
    have hK_eq : ∫ z in K, ψ z ∂ν = ν.real K := by
      rw [setIntegral_congr_fun hK.measurableSet (fun z hz ↦ show ψ z = (1 : ℝ) from hψ1 hz),
        setIntegral_const, smul_eq_mul, mul_one]
    have hreal0 : ν.real K = 0 := by linarith [measureReal_nonneg (μ := ν) (s := K)]
    exact (measureReal_eq_zero_iff (measure_ne_top ν K)).mp hreal0
  let f₀ : Z → ℝ := fun z ↦ (ν.rnDeriv m z).toReal
  have hf₀_meas : Measurable f₀ := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hrn_le_one : ν.rnDeriv m ≤ᵐ[m] 1 := Measure.rnDeriv_le_one_of_le hν_le_m
  have hf₀_le_one : ∀ᵐ z ∂m, f₀ z ≤ 1 := by
    filter_upwards [hrn_le_one] with z hz
    exact ENNReal.toReal_mono ENNReal.one_ne_top hz
  have hf₀_zero_compl : ∀ᵐ z ∂m, z ∈ (closure (ρ '' A))ᶜ → f₀ z = 0 := by
    have hlint : ∫⁻ z in (closure (ρ '' A))ᶜ, ν.rnDeriv m z ∂m = 0 := by
      rw [Measure.setLIntegral_rnDeriv hν_ac, hν_compl]
    have hae := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν m)).mp hlint
    rw [EventuallyEq, ae_restrict_iff' isClosed_closure.isOpen_compl.measurableSet] at hae
    filter_upwards [hae] with z hz hzU
    simp [f₀, hz hzU]
  classical
  let f : Z → ℝ := fun z ↦ if z ∈ closure (ρ '' A) then max 0 (min 1 (f₀ z)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite isClosed_closure.measurableSet
      (measurable_const.max (measurable_const.min hf₀_meas)) measurable_const
  have hf_Icc : ∀ z : Z, f z ∈ Set.Icc 0 1 := fun z ↦ by
    dsimp only [f]
    split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_supp : {z : Z | 0 < f z} ⊆ closure (ρ '' A) := fun z hz ↦ by
    by_contra hz_not
    have h0 : f z = 0 := by simp [f, hz_not]
    exact lt_irrefl (0 : ℝ) (h0 ▸ hz)
  have hf_ae_rn : (fun z ↦ ENNReal.ofReal (f z)) =ᵐ[m] ν.rnDeriv m := by
    filter_upwards [hrn_le_one, hf₀_le_one, hf₀_zero_compl] with z hrn1 hz1 hzU
    by_cases hzA : z ∈ closure (ρ '' A)
    · have h0 : 0 ≤ f₀ z := ENNReal.toReal_nonneg
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hzA h, min_eq_right hz1, max_eq_right h0]
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hrn1)
    · have hz0 : (ν.rnDeriv m z).toReal = 0 := hzU hzA
      have hf0 : f z = 0 := ite_eq_right hzA
      rw [hf0, ENNReal.ofReal_zero]
      have hrn_ne : ν.rnDeriv m z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hrn1
      exact ((ENNReal.toReal_eq_zero_iff _).mp hz0).resolve_right hrn_ne |>.symm
  have hν_wd : ν = m.withDensity (fun z ↦ ENNReal.ofReal (f z)) := by
    rw [withDensity_congr_ae hf_ae_rn, Measure.withDensity_rnDeriv_eq ν m hν_ac]
  exact ⟨hν_ac, f, hf_meas, hf_Icc, hν_wd, hν_univ, hf_supp⟩

/-- **Lemma 5.5**: on a compact Hausdorff second-countable abelian group
$Z$, if a finite Borel measure $\nu$ is a weak* limit of the empirical measures $\nu_n$, then
$\nu \ll m$, $d\nu = f\,dm$ for a measurable $f : Z \to [0, 1]$ supported in $\overline{\rho(A)}$,
and $\nu(Z) = d$. -/
theorem lemWeakStar [SecondCountableTopology Z]
    (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {A : Set Γ} {d : ℝ}
    (hd_lim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 d))
    {ρ : Γ →+ Z} (hρ_dense : DenseRange ρ)
    (ν : Measure Z) [IsFiniteMeasure ν]
    (hν_lim : MapClusterPt (measureWeakFunctional ν) atTop
      (fun n ↦ measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ n))) :
    ν ≪ m ∧ ∃ f : Z → ℝ, Measurable f ∧ (∀ z : Z, f z ∈ Set.Icc 0 1) ∧
      ν = m.withDensity (fun z ↦ ENNReal.ofReal (f z)) ∧
      ν.real Set.univ = d ∧ {z : Z | 0 < f z} ⊆ closure (ρ '' A) := by
  have _ : TopologicalSpace.MetrizableSpace Z :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Z
  have _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  exact lemWeakStar_of_regular m hΦ hd_lim hρ_dense ν hν_lim

/-- Subsequential complex-test-function form of Lemma 5.5. -/
theorem lemWeakStar_of_subseq [SecondCountableTopology Z]
    (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {A : Set Γ} {d : ℝ}
    (hd_lim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 d))
    {ρ : Γ →+ Z} (hρ_dense : DenseRange ρ)
    (ν : Measure Z) [IsFiniteMeasure ν] {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hν_sub : ∀ ψ : C(Z, ℂ),
      Tendsto (fun k ↦ ∫ z, ψ z ∂folnerEmpiricalMeasure Φ A ρ (σ k)) atTop
        (𝓝 (∫ z, ψ z ∂ν))) :
    ν ≪ m ∧ ∃ f : Z → ℝ, Measurable f ∧ (∀ z : Z, f z ∈ Set.Icc 0 1) ∧
      ν = m.withDensity (fun z ↦ ENNReal.ofReal (f z)) ∧
      ν.real Set.univ = d ∧ {z : Z | 0 < f z} ⊆ closure (ρ '' A) := by
  have hcl : MapClusterPt (measureWeakFunctional ν) atTop
      (fun n ↦ measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ n)) := by
    have htend : Tendsto (fun k ↦ measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ (σ k)))
        atTop (𝓝 (measureWeakFunctional ν)) := by
      refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ C(Z, ℝ))
        (fun f g h ↦ ContinuousLinearMap.ext (LinearMap.congr_fun h))).mpr fun ψ ↦ ?_
      let ψC : C(Z, ℂ) := ⟨fun z ↦ (ψ z : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
      have hre := (Complex.continuous_re.tendsto _).comp (hν_sub ψC)
      change Tendsto (fun k ↦ Complex.re (∫ z, ψC z ∂folnerEmpiricalMeasure Φ A ρ (σ k)))
        atTop (𝓝 (Complex.re (∫ z, ψC z ∂ν))) at hre
      have hlhs : (fun k ↦ Complex.re (∫ z, ψC z ∂folnerEmpiricalMeasure Φ A ρ (σ k))) =
          fun k ↦ topDualPairing ℝ C(Z, ℝ)
            (measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ (σ k))) ψ := by
        ext k
        change Complex.re (∫ z, (ψ z : ℂ) ∂folnerEmpiricalMeasure Φ A ρ (σ k)) =
          measureWeakFunctional (folnerEmpiricalMeasure Φ A ρ (σ k)) ψ
        rw [measureWeakFunctional_apply, integral_complex_ofReal, Complex.ofReal_re]
      have hrhs : Complex.re (∫ z, ψC z ∂ν) =
          topDualPairing ℝ C(Z, ℝ) (measureWeakFunctional ν) ψ := by
        change Complex.re (∫ z, (ψ z : ℂ) ∂ν) = measureWeakFunctional ν ψ
        rw [measureWeakFunctional_apply, integral_complex_ofReal, Complex.ofReal_re]
      rw [hlhs, hrhs] at hre
      exact hre
    exact ClusterPt.mono htend.mapClusterPt (Filter.map_mono hσ.tendsto_atTop)
  exact lemWeakStar m hΦ hd_lim hρ_dense ν hcl

end LemWeakStar

end WeakStarEmpirical

/-! ### 2. Weak $L^2(\mu)$ Limits (Lemma 5.4) -/

section WeakLimitsSection

private lemma ae_finset_sum_lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : X → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx]; rfl
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x hx_add hx_t
    dsimp only [Pi.add_apply] at hx_add
    rw [hx_add, hx_t, Finset.sum_insert ha]

private def indicatorLpℂ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : Set X} (hD : MeasurableSet D) : Lp ℂ 2 μ :=
  (MemLp.of_bound
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((measurable_const.indicator hD).aestronglyMeasurable :
        AEStronglyMeasurable (D.indicator (1 : X → ℝ)) μ))
    1 (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]; change |(1 : ℝ)| ≤ 1; norm_num
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one)).toLp
    (fun x ↦ ((D.indicator (1 : X → ℝ) x : ℝ) : ℂ))

private lemma indicatorLpℂ_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : Set X} (hD : MeasurableSet D) :
    (indicatorLpℂ μ hD : X → ℂ) =ᵐ[μ] fun x ↦ ((D.indicator (1 : X → ℝ) x : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
  [MeasurableConstVAdd Γ X]

private def kroneckerLiftLpℂ (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1) :
    Lp ℂ 2 μ :=
  (MemLp.of_bound
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hg_meas.comp (measurable_kroneckerFactorMap Γ μ herg)).aestronglyMeasurable)
    1 (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      change |g (kroneckerFactorMap Γ μ herg x)| ≤ 1
      rw [abs_of_nonneg (hg_bdd _).1]
      exact (hg_bdd _).2)).toLp
    (fun x ↦ (g (kroneckerFactorMap Γ μ herg x) : ℂ))

omit [Countable Γ] [CompactSpace X] [T2Space X] [MeasurableConstVAdd Γ X] in
private lemma kroneckerLiftLpℂ_ae (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1) :
    (kroneckerLiftLpℂ μ herg hg_meas hg_bdd : X → ℂ) =ᵐ[μ]
      fun x ↦ (g (kroneckerFactorMap Γ μ herg x) : ℂ) :=
  MemLp.coeFn_toLp _

/-- Følner average $F_n = |\Phi_n|^{-1} \sum_{a \in A \cap \Phi_n} 1_D \circ T^{-a}$ in
$L^2(\mu; \mathbb{C})$ (Equation (5.8), Lemma 5.4). -/
def folnerIndicatorAvgLp (Φ : ℕ → Finset Γ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] {D : Set X} (hD : MeasurableSet D)
    (n : ℕ) : Lp ℂ 2 μ :=
  ((Φ n).card : ℝ)⁻¹ • ∑ a ∈ Φ n, Set.indicator A (fun γ ↦ koopmanVAdd μ γ (indicatorLpℂ μ hD)) a

/-- Følner Kronecker-factor average $|\Phi_n|^{-1} \sum_{a \in A \cap \Phi_n}
g \circ R_\rho^{-a} \circ \pi$ in $L^2(\mu; \mathbb{C})$ (Lemma 5.4). -/
def folnerKroneckerAvgLp (Φ : ℕ → Finset Γ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1)
    (n : ℕ) : Lp ℂ 2 μ :=
  ((Φ n).card : ℝ)⁻¹ •
    ∑ a ∈ Φ n, Set.indicator A (fun γ ↦ koopmanVAdd μ γ (kroneckerLiftLpℂ μ herg hg_meas hg_bdd)) a

omit [Countable Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [ContinuousConstVAdd Γ X] in
private lemma norm_folnerIndicatorAvgLp_le (Φ : ℕ → Finset Γ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] {D : Set X} (hD : MeasurableSet D)
    (n : ℕ) :
    ‖folnerIndicatorAvgLp Φ A μ hD n‖ ≤ 1 := by
  rw [folnerIndicatorAvgLp, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rcases (Φ n).eq_empty_or_nonempty with he | hne
  · simp [he]
  · have hpos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hnorm_ind : ‖indicatorLpℂ μ hD‖ ≤ 1 := by
      have hsq : ‖indicatorLpℂ μ hD‖ ^ 2 ≤ 1 := by
        have hinner : ((‖indicatorLpℂ μ hD‖ ^ 2 : ℝ) : ℂ) =
            ⟪indicatorLpℂ μ hD, indicatorLpℂ μ hD⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [L2.inner_def] at hinner
        have hae : (fun x ↦ ⟪(indicatorLpℂ μ hD : X → ℂ) x, (indicatorLpℂ μ hD : X → ℂ) x⟫_ℂ) =ᵐ[μ]
            fun x ↦ ((D.indicator (1 : X → ℝ) x ^ 2 : ℝ) : ℂ) := by
          filter_upwards [indicatorLpℂ_ae μ hD] with x hx
          rw [hx, inner_self_eq_norm_sq_to_K, Complex.norm_real, Real.norm_eq_abs]
          norm_cast; rw [sq_abs]; rfl
        rw [integral_congr_ae hae, integral_complex_ofReal] at hinner
        have hre := Complex.ofReal_injective hinner
        rw [hre]
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const 1) (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
        by_cases hx : x ∈ D <;> simp [hx]
      nlinarith [norm_nonneg (indicatorLpℂ μ hD)]
    calc ((Φ n).card : ℝ)⁻¹ *
          ‖∑ a ∈ Φ n, Set.indicator A (fun γ ↦ koopmanVAdd μ γ (indicatorLpℂ μ hD)) a‖
        ≤ ((Φ n).card : ℝ)⁻¹ * ∑ _ ∈ Φ n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun a _ ↦ ?_)) (inv_nonneg.mpr hpos.le)
          by_cases ha : a ∈ A
          · rw [Set.indicator_of_mem ha, (koopmanVAdd μ a).norm_map]
            exact hnorm_ind
          · simp [ha]
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne']

omit [Countable Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [ContinuousConstVAdd Γ X] in
private lemma folnerIndicatorAvgLp_ae_eq (Φ : ℕ → Finset Γ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] {D : Set X} (hD : MeasurableSet D)
    (n : ℕ) :
    (folnerIndicatorAvgLp Φ A μ hD n : X → ℂ) =ᵐ[μ]
      fun x ↦ ((Φ n).card : ℂ)⁻¹ *
        ∑ a ∈ Φ n, Set.indicator A (fun γ ↦ ((D.indicator (1 : X → ℝ) (γ +ᵥ x) : ℝ) : ℂ)) a := by
  classical
  have hae_term : ∀ a : Γ,
      ((Set.indicator A (fun γ ↦ koopmanVAdd μ γ (indicatorLpℂ μ hD)) a : Lp ℂ 2 μ) : X → ℂ)
        =ᵐ[μ]
        fun x ↦ Set.indicator A (fun γ ↦ ((D.indicator (1 : X → ℝ) (γ +ᵥ x) : ℝ) : ℂ)) a := by
    intro a
    by_cases ha : a ∈ A
    · simp only [Set.indicator_of_mem ha]
      have hmp := measurePreserving_vadd_const μ a
      filter_upwards [Lp.coeFn_compMeasurePreserving (indicatorLpℂ μ hD) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp (indicatorLpℂ_ae μ hD)] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx2
      change (Lp.compMeasurePreserving (a +ᵥ ·) hmp (indicatorLpℂ μ hD) : X → ℂ) x =
        ((D.indicator (1 : X → ℝ) (a +ᵥ x) : ℝ) : ℂ)
      rw [hx1, Function.comp_apply, hx2]
    · simp only [Set.indicator_of_notMem ha]
      exact Lp.coeFn_zero ℂ 2 μ
  have hae_sum := ae_finset_sum_lp (Φ n)
    (fun a ↦ Set.indicator A (fun γ ↦ koopmanVAdd μ γ (indicatorLpℂ μ hD)) a)
  have hae_all : ∀ᵐ x ∂μ, ∀ a ∈ Φ n,
      ((Set.indicator A (fun γ ↦
        koopmanVAdd μ γ (indicatorLpℂ μ hD)) a : Lp ℂ 2 μ) : X → ℂ) x =
        Set.indicator A (fun γ ↦ ((D.indicator (1 : X → ℝ) (γ +ᵥ x) : ℝ) : ℂ)) a :=
    (ae_ball_iff (Φ n).finite_toSet.countable).mpr fun a _ ↦ hae_term a
  rw [folnerIndicatorAvgLp]
  filter_upwards [Lp.coeFn_smul ((Φ n).card : ℝ)⁻¹
      (∑ a ∈ Φ n, Set.indicator A (fun γ ↦ koopmanVAdd μ γ (indicatorLpℂ μ hD)) a),
    hae_sum, hae_all] with x hsmul hsum hall
  dsimp only [Pi.smul_apply] at hsmul
  rw [hsmul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, hsum]
  change ((↑((Φ n).card : ℝ)⁻¹ : ℂ) * _) = _
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun a ha ↦ hall a ha

omit [CompactSpace X] [T2Space X] in
/-- **Følner van der Corput $L^2$-error vanishing** (Lemma 5.4):
$\lim_{n\to\infty} \| F_n - |\Phi_n|^{-1} \sum_{a \in A_n} g \circ R_\rho^{-a} \circ \pi
\|_{L^2(\mu)} = 0$. -/
theorem tendsto_norm_folnerIndicatorAvgLp_sub_kroneckerAvgLp_zero
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ)
    {D : Set X} (hD : MeasurableSet D)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1)
    (hg_cond : μ[D.indicator (1 : X → ℝ) |
      (KroneckerGroup.instMeasurableSpace).comap (kroneckerFactorMap Γ μ herg)] =ᵐ[μ]
      g ∘ kroneckerFactorMap Γ μ herg) :
    Tendsto (fun n : ℕ ↦
      ‖folnerIndicatorAvgLp Φ A μ hD n -
        folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n‖) atTop (𝓝 0) := by
  let π := kroneckerFactorMap Γ μ herg
  let mZ := KroneckerGroup.instMeasurableSpace (Γ := Γ) (X := X) (μ := μ)
  let h : X → ℝ := fun x ↦ D.indicator (1 : X → ℝ) x - g (π x)
  have hh_meas : Measurable h := (measurable_const.indicator hD).sub
    (hg_meas.comp (measurable_kroneckerFactorMap Γ μ herg))
  have hh_bdd : ∀ x : X, |h x| ≤ 1 := fun x ↦ by
    have hD_bdd : D.indicator (1 : X → ℝ) x ∈ Set.Icc 0 1 := by
      by_cases hx : x ∈ D <;> simp [hx]
    have hg_x := hg_bdd (π x)
    exact abs_le.mpr ⟨by linarith [hD_bdd.1, hg_x.2], by linarith [hD_bdd.2, hg_x.1]⟩
  have hh_mem_top : MemLp (fun x ↦ (h x : ℂ)) ⊤ μ :=
    MemLp.of_bound
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas.aestronglyMeasurable)
      1 (Eventually.of_forall fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hh_bdd x)
  have hh_orth_base : ∀ fTil : kroneckerGroup Γ μ → ℝ, Measurable fTil →
      (∀ z, |fTil z| ≤ 1) → ∫ x, fTil (π x) * h x ∂μ = 0 := fun fTil hf_m hf_b ↦ by
    have hfπ_sm : StronglyMeasurable[mZ.comap π] (fun x ↦ fTil (π x)) :=
      hf_m.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    have hD_int : Integrable (D.indicator (1 : X → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hD
    have hprod_int : Integrable (fun x ↦ fTil (π x) * D.indicator (1 : X → ℝ) x) μ :=
      hD_int.bdd_mul (hf_m.comp (measurable_kroneckerFactorMap Γ μ herg)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_b (π x))
    have hgπ_int : Integrable (fun x ↦ fTil (π x) * g (π x)) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((hf_m.comp (measurable_kroneckerFactorMap Γ μ herg)).mul
          (hg_meas.comp (measurable_kroneckerFactorMap Γ μ herg))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bdd (π x)).1]
          exact mul_le_mul (hf_b (π x)) (hg_bdd (π x)).2 (hg_bdd (π x)).1 zero_le_one
            |>.trans_eq (mul_one 1))
    have hce : ∫ x, fTil (π x) * D.indicator (1 : X → ℝ) x ∂μ =
        ∫ x, fTil (π x) * g (π x) ∂μ := by
      have hm_le : mZ.comap π ≤ ‹MeasurableSpace X› :=
        (measurable_kroneckerFactorMap Γ μ herg).comap_le
      calc ∫ x, fTil (π x) * D.indicator (1 : X → ℝ) x ∂μ
          = ∫ x, μ[fun y ↦ fTil (π y) * D.indicator (1 : X → ℝ) y | mZ.comap π] x ∂μ :=
            (integral_condExp hm_le).symm
        _ = ∫ x, fTil (π x) * μ[D.indicator (1 : X → ℝ) | mZ.comap π] x ∂μ :=
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hfπ_sm hprod_int hD_int)
        _ = ∫ x, fTil (π x) * g (π x) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hg_cond] with x hx
            rw [hx, Function.comp_apply]
    have hsplit : (fun x ↦ fTil (π x) * h x) =
        fun x ↦ fTil (π x) * D.indicator (1 : X → ℝ) x - fTil (π x) * g (π x) := by
      ext x; dsimp only [h]; ring
    rw [hsplit, integral_sub hprod_int hgπ_int, hce, sub_self]
  have hvdc := tendsto_norm_folnerSubsetAvg_ofReal_zero hh_mem_top (fun v hv ↦ by
    refine inner_eq_zero_of_orthogonal_factor Γ μ herg hh_meas hh_bdd hh_orth_base v fun γ ↦ ?_
    obtain ⟨c, hc⟩ := hv (-γ)
    exact ⟨c, by rw [koopmanVAdd_def] at hc; exact hc⟩) hΦ A
  refine hvdc.congr fun n ↦ ?_
  congr 1
  have hsub_lp : indicatorLpℂ μ hD - kroneckerLiftLpℂ μ herg hg_meas hg_bdd =
      (hh_mem_top.mono_exponent le_top).toLp (fun x ↦ (h x : ℂ)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (indicatorLpℂ μ hD) (kroneckerLiftLpℂ μ herg hg_meas hg_bdd),
      indicatorLpℂ_ae μ hD, kroneckerLiftLpℂ_ae μ herg hg_meas hg_bdd,
      (hh_mem_top.mono_exponent le_top).coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [Pi.sub_apply] at hx1
    rw [hx1, hx2, hx3, hx4]
    change ((D.indicator (1 : X → ℝ) x : ℝ) : ℂ) - (g (π x) : ℂ) = (h x : ℂ)
    simp [h]
  rw [folnerIndicatorAvgLp, folnerKroneckerAvgLp, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A
  · simp only [Set.indicator_of_mem ha, ← map_sub, hsub_lp]
  · simp [ha]

omit [Countable Γ] [CompactSpace X] [T2Space X] in
private lemma folnerKroneckerAvgLp_mem_range (Φ : ℕ → Finset Γ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1)
    (n : ℕ) :
    folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n ∈
      LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := (2 : ℝ≥0∞))
        (kroneckerFactorMap Γ μ herg)
        (measurePreserving_kroneckerFactorMap Γ μ herg)).toLinearMap := by
  classical
  let m := kroneckerHaar Γ μ
  let ρ := kroneckerHom Γ μ
  let π := kroneckerFactorMap Γ μ herg
  let compπ := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := (2 : ℝ≥0∞)) π
    (measurePreserving_kroneckerFactorMap Γ μ herg)
  let U : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range compπ.toLinearMap
  have hterm_mem : ∀ a : Γ, koopmanVAdd μ a (kroneckerLiftLpℂ μ herg hg_meas hg_bdd) ∈ U := by
    intro a
    let ga : kroneckerGroup Γ μ → ℂ := fun z ↦ (g (z - ρ a) : ℂ)
    have hga_meas : Measurable ga :=
      Complex.continuous_ofReal.measurable.comp
        (hg_meas.comp (continuous_id.sub continuous_const).measurable)
    have hga_mem : MemLp ga 2 m :=
      MemLp.of_bound hga_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_bdd _).1]
        exact (hg_bdd _).2)
    refine ⟨hga_mem.toLp ga, Lp.ext ?_⟩
    have hmp := measurePreserving_vadd_const μ a
    have hpi_mp := measurePreserving_kroneckerFactorMap Γ μ herg
    have hpi_vadd : (fun x ↦ π (a +ᵥ x)) =ᵐ[μ] fun x ↦ π x - ρ a := by
      have h := kroneckerFactorMap_ae_vadd Γ μ herg (-a)
      filter_upwards [h] with x hx
      simpa [sub_eq_add_neg] using hx
    filter_upwards [Lp.coeFn_compMeasurePreserving (hga_mem.toLp ga) hpi_mp,
      hpi_mp.quasiMeasurePreserving.ae_eq_comp hga_mem.coeFn_toLp,
      Lp.coeFn_compMeasurePreserving (kroneckerLiftLpℂ μ herg hg_meas hg_bdd) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (kroneckerLiftLpℂ_ae μ herg hg_meas hg_bdd),
      hpi_vadd] with x h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h1 h2 h3 h4
    change (Lp.compMeasurePreserving π hpi_mp (hga_mem.toLp ga) : X → ℂ) x =
      (koopmanVAdd μ a (kroneckerLiftLpℂ μ herg hg_meas hg_bdd) : X → ℂ) x
    rw [h1, h2, koopmanVAdd_apply, h3, h4]
    change (g (π x - ρ a) : ℂ) = (g (π (a +ᵥ x)) : ℂ)
    rw [h5]
  change folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n ∈ U
  rw [folnerKroneckerAvgLp, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine U.smul_mem _ (U.sum_mem fun a _ ↦ ?_)
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha]; exact hterm_mem a
  · rw [Set.indicator_of_notMem ha]; exact U.zero_mem

omit [CompactSpace X] [T2Space X] in
/-- **Lemma 5.4**: if $F \in L^2(\mu; \mathbb{C})$ is the weak $L^2$
limit of $F_n = |\Phi_n|^{-1} \sum_{a \in A_n} 1_D \circ T^{-a}$ where $\mathbf{\Phi}$ is a
Følner sequence with convergent density $d_{\mathbf{\Phi}}(A) = d$, then:
1. $F$ lies in the Kronecker subspace $L^2(\pi^{-1}(\mathcal{Z}))$ and is also the weak $L^2(\mu)$
   limit of $|\Phi_n|^{-1} \sum_{a \in A_n} g \circ R_\rho^{-a} \circ \pi$;
2. $F = (f * g) \circ \pi$ $\mu$-a.e. for a Borel function $f : Z \to [0, 1]$ supported in
   $\overline{\rho(A)}$ with $\int_Z f\,dm = d$. -/
theorem lemWeakLimits
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {A : Set Γ} {d : ℝ}
    (hd_lim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 d))
    (μ : Measure X) [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    (herg : ErgodicVAdd Γ X μ) {D : Set X} (hD : MeasurableSet D)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1)
    (hg_cond : μ[D.indicator (1 : X → ℝ) |
      (KroneckerGroup.instMeasurableSpace).comap (kroneckerFactorMap Γ μ herg)] =ᵐ[μ]
      g ∘ kroneckerFactorMap Γ μ herg)
    (F : Lp ℂ 2 μ)
    (hF_weak : ∀ ψ : Lp ℂ 2 μ,
      Tendsto (fun n : ℕ ↦ ⟪ψ, folnerIndicatorAvgLp Φ A μ hD n⟫_ℂ) atTop (𝓝 ⟪ψ, F⟫_ℂ)) :
    (F ∈ LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := (2 : ℝ≥0∞))
        (kroneckerFactorMap Γ μ herg)
        (measurePreserving_kroneckerFactorMap Γ μ herg)).toLinearMap ∧
      ∀ ψ : Lp ℂ 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪ψ, folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n⟫_ℂ)
          atTop (𝓝 ⟪ψ, F⟫_ℂ)) ∧
    ∃ f : kroneckerGroup Γ μ → ℝ, Measurable f ∧ (∀ z, f z ∈ Set.Icc 0 1) ∧
      ∫ z, f z ∂kroneckerHaar Γ μ = d ∧
      {z | 0 < f z} ⊆ closure (kroneckerHom Γ μ '' A) ∧
      (F : X → ℂ) =ᵐ[μ] fun x ↦ (compactRealConv f g (kroneckerFactorMap Γ μ herg x) : ℂ) := by
  let Z := kroneckerGroup Γ μ
  let m := kroneckerHaar Γ μ
  let ρ := kroneckerHom Γ μ
  let π := kroneckerFactorMap Γ μ herg
  let compπ := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := (2 : ℝ≥0∞)) π
    (measurePreserving_kroneckerFactorMap Γ μ herg)
  let U : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range compπ.toLinearMap
  have hdiff_norm := tendsto_norm_folnerIndicatorAvgLp_sub_kroneckerAvgLp_zero
    hΦ A μ herg hD hg_meas hg_bdd hg_cond
  have hG_weak : ∀ ψ : Lp ℂ 2 μ,
      Tendsto (fun n : ℕ ↦ ⟪ψ, folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n⟫_ℂ)
        atTop (𝓝 ⟪ψ, F⟫_ℂ) := by
    intro ψ
    have herr0 : Tendsto (fun n : ℕ ↦
        ⟪ψ, folnerIndicatorAvgLp Φ A μ hD n⟫_ℂ -
          ⟪ψ, folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n⟫_ℂ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hdiff_norm.const_mul ‖ψ‖)
      rw [← inner_sub_right]
      exact norm_inner_le_norm _ _
    have hsub := (hF_weak ψ).sub herr0
    simpa only [sub_zero, sub_sub_cancel] using hsub
  have hU_closed : IsClosed (U : Set (Lp ℂ 2 μ)) := compπ.isometry.isClosedEmbedding.isClosed_range
  have _ : U.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hU_closed
  have hF_mem_U : F ∈ U := by
    let err : Lp ℂ 2 μ := F - U.starProjection F
    have herr_orth : err ∈ Uᗮ := U.sub_starProjection_mem_orthogonal F
    have hlim0 : Tendsto (fun n : ℕ ↦ ⟪err, folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n⟫_ℂ)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (inner_eq_zero_symm.mp
        (herr_orth _ (folnerKroneckerAvgLp_mem_range Φ A μ herg hg_meas hg_bdd n))).symm
    have herr_F : ⟪err, F⟫_ℂ = 0 := tendsto_nhds_unique (hG_weak err) hlim0
    have herr_proj : ⟪err, U.starProjection F⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (herr_orth _ (U.starProjection_apply_mem F))
    have herr_self : ⟪err, err⟫_ℂ = 0 := by
      rw [inner_sub_right, herr_F, herr_proj, sub_zero]
    have herr_zero : err = 0 := inner_self_eq_zero.mp herr_self
    have hFeq : F = U.starProjection F := sub_eq_zero.mp herr_zero
    rw [hFeq]
    exact U.starProjection_apply_mem F
  refine ⟨⟨hF_mem_U, hG_weak⟩, ?_⟩
  have _ : SecondCountableTopology Z := instSecondCountableTopologyKroneckerGroup μ
  have _ : TopologicalSpace.MetrizableSpace Z :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Z
  have _ : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  have _ : m.WeaklyRegular := Measure.Regular.weaklyRegular
  obtain ⟨σ, f, hσ_mono, hf_meas, hf_Icc, hf_int, hf_supp, hσ_lim⟩ :=
    exists_subseq_tendsto_integral_density m hΦ hd_lim (denseRange_kroneckerHom Γ μ)
  have hf_lp : MemLp f 2 (haarAddProb Z) := memLp_two_of_mem_Icc hf_meas hf_Icc
  have hg_lp : MemLp g 2 (haarAddProb Z) := memLp_two_of_mem_Icc hg_meas hg_bdd
  have hfg_cont : Continuous (compactRealConv f g) := continuous_compactRealConv hf_lp hg_lp
  have hfg_memZ : MemLp (fun z ↦ (compactRealConv f g z : ℂ)) 2 m :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hfg_cont.aestronglyMeasurable) 1 (Eventually.of_forall fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hfg_bdd := compactRealConv_mem_Icc hf_meas hg_meas hf_Icc hg_bdd z
        rw [abs_of_nonneg hfg_bdd.1]; exact hfg_bdd.2)
  let fg_lpZ : Lp ℂ 2 m := hfg_memZ.toLp (fun z ↦ (compactRealConv f g z : ℂ))
  let fg_lp : Lp ℂ 2 μ := compπ fg_lpZ
  have hfg_lp_ae : (fg_lp : X → ℂ) =ᵐ[μ] fun x ↦ (compactRealConv f g (π x) : ℂ) := by
    have hmp := measurePreserving_kroneckerFactorMap Γ μ herg
    filter_upwards [Lp.coeFn_compMeasurePreserving fg_lpZ hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp hfg_memZ.coeFn_toLp] with x h1 h2
    exact h1.trans h2
  have heq_cont : ∀ ψC : C(Z, ℂ),
      ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC), F⟫_ℂ =
        ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC), fg_lp⟫_ℂ := fun ψC ↦ by
    let φ : C(Z, ℂ) := ⟨fun z ↦ star (ψC z), continuous_star.comp ψC.continuous⟩
    have hψ_sub : Tendsto (fun k : ℕ ↦
        ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC),
          folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd (σ k)⟫_ℂ)
        atTop (𝓝 ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC), F⟫_ℂ) :=
      (hG_weak (compπ (ContinuousMap.toLp 2 m ℂ ψC))).comp hσ_mono.tendsto_atTop
    have hterm_calc : ∀ n : ℕ,
        ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC),
          folnerKroneckerAvgLp Φ A μ herg hg_meas hg_bdd n⟫_ℂ =
        ∫ z : Z, (g z : ℂ) * (((Φ n).card : ℂ)⁻¹ *
          ∑ a ∈ Φ n, Set.indicator A (fun γ ↦ φ (z + ρ γ)) a) ∂m := fun n ↦ by
      classical
      rw [folnerKroneckerAvgLp, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        inner_sum]
      have hterm_a : ∀ a : Γ,
          ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC),
            Set.indicator A (fun γ ↦
              koopmanVAdd μ γ (kroneckerLiftLpℂ μ herg hg_meas hg_bdd)) a⟫_ℂ =
            ∫ z : Z, (g z : ℂ) * Set.indicator A (fun γ ↦ φ (z + ρ γ)) a ∂m := fun a ↦ by
        by_cases ha : a ∈ A
        · have hpi_mp := measurePreserving_kroneckerFactorMap Γ μ herg
          have hva_mp := measurePreserving_vadd_const μ a
          have hpi_vadd : (fun x ↦ kroneckerFactorMap Γ μ herg (a +ᵥ x)) =ᵐ[μ]
              fun x ↦ π x - ρ a := by
            filter_upwards [kroneckerFactorMap_ae_vadd Γ μ herg (-a)] with x hx
            simpa [sub_eq_add_neg] using hx
          have h1 : ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC),
              koopmanVAdd μ a (kroneckerLiftLpℂ μ herg hg_meas hg_bdd)⟫_ℂ =
              ∫ x : X, φ (π x) * (g (π x - ρ a) : ℂ) ∂μ := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 m ℂ ψC) hpi_mp,
              hpi_mp.quasiMeasurePreserving.ae_eq_comp
                (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) m ψC),
              Lp.coeFn_compMeasurePreserving (kroneckerLiftLpℂ μ herg hg_meas hg_bdd) hva_mp,
              hva_mp.quasiMeasurePreserving.ae_eq_comp
                (kroneckerLiftLpℂ_ae μ herg hg_meas hg_bdd),
              hpi_vadd] with x hx1 hx2 hx3 hx4 hx5
            change ⟪(Lp.compMeasurePreserving π hpi_mp
              (ContinuousMap.toLp 2 m ℂ ψC) : X → ℂ) x,
              (koopmanVAdd μ a (kroneckerLiftLpℂ μ herg hg_meas hg_bdd) : X → ℂ) x⟫_ℂ =
              φ (π x) * (g (π x - ρ a) : ℂ)
            rw [hx1, hx2, Function.comp_apply, koopmanVAdd_apply, hx3, hx4,
              Function.comp_apply, hx5, RCLike.inner_apply, mul_comm]
            rfl
          have hmeas_z : AEStronglyMeasurable (fun z : Z ↦ φ z * (g (z - ρ a) : ℂ)) (μ.map π) := by
            rw [hpi_mp.map_eq]
            exact φ.continuous.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable
                (hg_meas.comp (continuous_id.sub continuous_const).measurable).aestronglyMeasurable)
          have h2 : ∫ x : X, φ (π x) * (g (π x - ρ a) : ℂ) ∂μ =
              ∫ z : Z, φ z * (g (z - ρ a) : ℂ) ∂m := by
            calc ∫ x : X, φ (π x) * (g (π x - ρ a) : ℂ) ∂μ
                = ∫ z : Z, φ z * (g (z - ρ a) : ℂ) ∂(μ.map π) :=
                  (integral_map hpi_mp.measurable.aemeasurable hmeas_z).symm
              _ = ∫ z : Z, φ z * (g (z - ρ a) : ℂ) ∂m := by rw [hpi_mp.map_eq]
          have h3 : ∫ z : Z, φ z * (g (z - ρ a) : ℂ) ∂m =
              ∫ z : Z, (g z : ℂ) * φ (z + ρ a) ∂m := by
            rw [← integral_add_right_eq_self (μ := m) (fun z : Z ↦ φ z * (g (z - ρ a) : ℂ)) (ρ a)]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [add_sub_cancel_right, mul_comm]
          rw [Set.indicator_of_mem ha]
          refine (h1.trans (h2.trans h3)).trans ?_
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [Set.indicator_of_mem ha]
        · rw [Set.indicator_of_notMem ha, inner_zero_right]
          symm
          refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [Set.indicator_of_notMem ha, mul_zero]; rfl
      simp_rw [hterm_a]
      have hint_term : ∀ a ∈ Φ n,
          Integrable (fun z : Z ↦ (g z : ℂ) * Set.indicator A (fun γ ↦ φ (z + ρ γ)) a) m :=
        fun a _ ↦ by
          have ham : AEStronglyMeasurable
              (fun z : Z ↦ Set.indicator A (fun γ ↦ φ (z + ρ γ)) a) m := by
            by_cases ha : a ∈ A
            · simp only [Set.indicator_of_mem ha]
              exact (φ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
            · simp only [Set.indicator_of_notMem ha]
              exact aestronglyMeasurable_const
          refine (integrable_const ‖φ‖).mono'
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable
              hg_meas.aestronglyMeasurable).mul ham)
            (Eventually.of_forall fun z ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_bdd z).1]
          refine mul_le_of_le_one_left (norm_nonneg _) (hg_bdd z).2 |>.trans ?_
          by_cases ha : a ∈ A
          · rw [Set.indicator_of_mem ha]; exact φ.norm_coe_le_norm _
          · simp [ha, norm_nonneg]
      rw [← integral_finsetSum (Φ n) hint_term, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [Finset.mul_sum, mul_left_comm]
    let avg : ℕ → Z → ℂ := fun k z ↦
      (g z : ℂ) * (((Φ (σ k)).card : ℂ)⁻¹ *
        ∑ a ∈ Φ (σ k), Set.indicator A (fun γ ↦ φ (z + ρ γ)) a)
    have havg_meas : ∀ k, AEStronglyMeasurable (avg k) m := fun k ↦ by
      have hterm_am : ∀ a ∈ Φ (σ k),
          AEStronglyMeasurable (fun z : Z ↦ Set.indicator A (fun γ ↦ φ (z + ρ γ)) a) m :=
        fun a _ ↦ by
          by_cases ha : a ∈ A
          · simp only [Set.indicator_of_mem ha]
            exact (φ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          · simp only [Set.indicator_of_notMem ha]
            exact aestronglyMeasurable_const
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas.aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum (Φ (σ k)) hterm_am))
    have havg_bdd : ∀ k, ∀ᵐ z ∂m, ‖avg k z‖ ≤ ‖φ‖ := fun k ↦ Eventually.of_forall fun z ↦ by
      dsimp only [avg]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_bdd z).1]
      refine mul_le_of_le_one_left (norm_nonneg _) (hg_bdd z).2 |>.trans ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hpos : (0 : ℝ) < ((Φ (σ k)).card : ℝ) := Nat.cast_pos.mpr (hΦ.1 (σ k)).card_pos
      calc ((Φ (σ k)).card : ℝ)⁻¹ * ‖∑ a ∈ Φ (σ k), Set.indicator A (fun γ ↦ φ (z + ρ γ)) a‖
          ≤ ((Φ (σ k)).card : ℝ)⁻¹ * ∑ _ ∈ Φ (σ k), ‖φ‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun a _ ↦ ?_)) (inv_nonneg.mpr hpos.le)
            by_cases ha : a ∈ A
            · rw [Set.indicator_of_mem ha]; exact φ.norm_coe_le_norm _
            · simp [ha, norm_nonneg]
        _ = ‖φ‖ := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have havg_lim : ∀ᵐ z ∂m, Tendsto (fun k ↦ avg k z) atTop
        (𝓝 ((g z : ℂ) * ∫ w : Z, φ (z + w) * (f w : ℂ) ∂m)) := Eventually.of_forall fun z ↦ by
      let φz : C(Z, ℂ) :=
        ⟨fun w ↦ φ (z + w), φ.continuous.comp (continuous_const.add continuous_id)⟩
      have hlim_z := tendsto_integral_density_complex_of_real m hf_meas hf_Icc hσ_lim φz
      refine tendsto_const_nhds.mul (hlim_z.congr fun k ↦ ?_)
      change ((Φ (σ k)).card : ℂ)⁻¹ * ∑ γ ∈ Φ (σ k), A.indicator (fun x ↦ φ (z + ρ x)) γ = _
      rfl
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖) havg_meas
      (integrable_const _) havg_bdd havg_lim
    have heq_fub : ∫ z : Z, (g z : ℂ) * ∫ w : Z, φ (z + w) * (f w : ℂ) ∂m ∂m =
        ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC), fg_lp⟫_ℂ := by
      have hint_prod1 : Integrable (Function.uncurry fun z w : Z ↦
          (g z : ℂ) * (φ (z + w) * (f w : ℂ))) (m.prod m) := by
        refine (integrable_const ‖φ‖).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · exact ((Complex.continuous_ofReal.measurable.comp
            (hg_meas.comp measurable_fst)).mul
            ((φ.continuous.comp (continuous_fst.add continuous_snd)).measurable.mul
              (Complex.continuous_ofReal.measurable.comp
                (hf_meas.comp measurable_snd)))).aestronglyMeasurable
        · dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (hg_bdd p.1).1, abs_of_nonneg (hf_Icc p.2).1]
          refine mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (hf_Icc p.2).1)
            (hg_bdd p.1).2 |>.trans ?_
          exact mul_le_of_le_one_right (norm_nonneg _) (hf_Icc p.2).2 |>.trans
            (φ.norm_coe_le_norm _)
      have hint_prod2 : Integrable (Function.uncurry fun w u : Z ↦
          (f w : ℂ) * ((g (u - w) : ℂ) * φ u)) (m.prod m) := by
        refine (integrable_const ‖φ‖).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · exact ((Complex.continuous_ofReal.measurable.comp
            (hf_meas.comp measurable_fst)).mul
            ((Complex.continuous_ofReal.measurable.comp
              (hg_meas.comp (continuous_snd.sub continuous_fst).measurable)).mul
              (φ.continuous.comp continuous_snd).measurable)).aestronglyMeasurable
        · dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (hf_Icc p.1).1, abs_of_nonneg (hg_bdd _).1]
          refine mul_le_of_le_one_left (mul_nonneg (hg_bdd _).1 (norm_nonneg _))
            (hf_Icc p.1).2 |>.trans ?_
          exact mul_le_of_le_one_left (norm_nonneg _) (hg_bdd _).2 |>.trans
            (φ.norm_coe_le_norm _)
      calc ∫ z : Z, (g z : ℂ) * ∫ w : Z, φ (z + w) * (f w : ℂ) ∂m ∂m
          = ∫ z : Z, ∫ w : Z, (g z : ℂ) * (φ (z + w) * (f w : ℂ)) ∂m ∂m := by
            congr 1; ext z; exact (integral_const_mul _ _).symm
        _ = ∫ w : Z, ∫ z : Z, (g z : ℂ) * (φ (z + w) * (f w : ℂ)) ∂m ∂m :=
            integral_integral_swap hint_prod1
        _ = ∫ w : Z, ∫ u : Z, (f w : ℂ) * ((g (u - w) : ℂ) * φ u) ∂m ∂m := by
            refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            dsimp only
            rw [← integral_add_right_eq_self (μ := m)
              (fun z : Z ↦ (g z : ℂ) * (φ (z + w) * (f w : ℂ))) (-w)]
            refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [neg_add_cancel_right, ← sub_eq_add_neg]; ring
        _ = ∫ u : Z, ∫ w : Z, (f w : ℂ) * ((g (u - w) : ℂ) * φ u) ∂m ∂m :=
            integral_integral_swap hint_prod2
        _ = ∫ u : Z, φ u * (compactRealConv f g u : ℂ) ∂m := by
            refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
            have hconv_u : (compactRealConv f g u : ℂ) =
                ∫ w : Z, (f w : ℂ) * (g (u - w) : ℂ) ∂m := by
              rw [show m = haarAddProb Z from rfl, compactRealConv_mul_apply,
                ← integral_complex_ofReal]
              refine integral_congr_ae (Eventually.of_forall fun w ↦ Complex.ofReal_mul _ _)
            dsimp only
            rw [hconv_u, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            dsimp only; ring
        _ = ⟪compπ (ContinuousMap.toLp 2 m ℂ ψC), fg_lp⟫_ℂ := by
            have hpi_mp := measurePreserving_kroneckerFactorMap Γ μ herg
            have hmeas_u : AEStronglyMeasurable
                (fun u : Z ↦ φ u * (compactRealConv f g u : ℂ)) (μ.map π) := by
              rw [hpi_mp.map_eq]
              exact (φ.continuous.mul (Complex.continuous_ofReal.comp
                hfg_cont)).aestronglyMeasurable
            have hint_map : ∫ u : Z, φ u * (compactRealConv f g u : ℂ) ∂m =
                ∫ u : Z, φ u * (compactRealConv f g u : ℂ) ∂(μ.map π) := by
              rw [hpi_mp.map_eq]
            rw [hint_map, integral_map hpi_mp.measurable.aemeasurable hmeas_u, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 m ℂ ψC) hpi_mp,
              hpi_mp.quasiMeasurePreserving.ae_eq_comp
                (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) m ψC),
              hfg_lp_ae] with x hx1 hx2 hx3
            change φ (π x) * (compactRealConv f g (π x) : ℂ) =
              ⟪(Lp.compMeasurePreserving π hpi_mp
                (ContinuousMap.toLp 2 m ℂ ψC) : X → ℂ) x, (fg_lp : X → ℂ) x⟫_ℂ
            rw [hx1, hx2, Function.comp_apply, hx3, RCLike.inner_apply, mul_comm]
            rfl
    exact tendsto_nhds_unique (hψ_sub.congr fun k ↦ hterm_calc (σ k))
      (heq_fub ▸ hdom)
  have heq_sub : ∀ ψ₀ : Lp ℂ 2 m, ⟪compπ ψ₀, F⟫_ℂ = ⟪compπ ψ₀, fg_lp⟫_ℂ := by
    have hdense := ContinuousMap.toLp_denseRange (E := ℂ) m (p := (2 : ℝ≥0∞)) ℂ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    intro ψ₀
    have hcont1 : Continuous fun u : Lp ℂ 2 m ↦ ⟪compπ u, F⟫_ℂ :=
      continuous_inner.comp (compπ.continuous.prodMk continuous_const)
    have hcont2 : Continuous fun u : Lp ℂ 2 m ↦ ⟪compπ u, fg_lp⟫_ℂ :=
      continuous_inner.comp (compπ.continuous.prodMk continuous_const)
    exact congrFun (hdense.equalizer hcont1 hcont2 (funext heq_cont)) ψ₀
  have hF_eq_fg : F = fg_lp := by
    refine ext_inner_left ℂ fun ψ ↦ ?_
    have hsplit : ψ = (ψ - U.starProjection ψ) + U.starProjection ψ := by simp
    have hfg_mem_U : fg_lp ∈ U := ⟨fg_lpZ, rfl⟩
    have horth1 : ⟪ψ - U.starProjection ψ, F⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (U.sub_starProjection_mem_orthogonal ψ F hF_mem_U)
    have horth2 : ⟪ψ - U.starProjection ψ, fg_lp⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (U.sub_starProjection_mem_orthogonal ψ fg_lp hfg_mem_U)
    obtain ⟨ψ₀, hψ₀⟩ := U.starProjection_apply_mem ψ
    calc ⟪ψ, F⟫_ℂ = ⟪ψ - U.starProjection ψ, F⟫_ℂ + ⟪U.starProjection ψ, F⟫_ℂ := by
          conv_lhs => rw [hsplit, inner_add_left]
      _ = ⟪compπ ψ₀, F⟫_ℂ := by rw [horth1, zero_add]; exact congrArg (⟪·, F⟫_ℂ) hψ₀.symm
      _ = ⟪compπ ψ₀, fg_lp⟫_ℂ := heq_sub ψ₀
      _ = ⟪ψ - U.starProjection ψ, fg_lp⟫_ℂ + ⟪U.starProjection ψ, fg_lp⟫_ℂ := by
          rw [horth2, zero_add]; exact congrArg (⟪·, fg_lp⟫_ℂ) hψ₀
      _ = ⟪ψ, fg_lp⟫_ℂ := by conv_rhs => rw [hsplit, inner_add_left]
  refine ⟨f, hf_meas, hf_Icc, hf_int, hf_supp, ?_⟩
  rw [hF_eq_fg]
  exact hfg_lp_ae

omit [Countable Γ] [CompactSpace X] [T2Space X] [ContinuousConstVAdd Γ X] in
/-- Existence of a weakly $L^2(\mu)$-convergent subsequence of `folnerIndicatorAvgLp`
(Section 5.4). -/
theorem exists_weakL2_limit_subseq (Φ : ℕ → Finset Γ) (A : Set Γ) (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] {D : Set X} (hD : MeasurableSet D) :
    ∃ (σ : ℕ → ℕ) (F : Lp ℂ 2 μ), StrictMono σ ∧
      ∀ ψ : Lp ℂ 2 μ,
        Tendsto (fun k : ℕ ↦ ⟪ψ, folnerIndicatorAvgLp Φ A μ hD (σ k)⟫_ℂ) atTop (𝓝 ⟪ψ, F⟫_ℂ) := by
  let φ : ℕ → WeakDual ℂ (Lp ℂ 2 μ) := fun n ↦
    StrongDual.toWeakDual
      (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ) (folnerIndicatorAvgLp Φ A μ hD n))
  have hmem : ∀ n : ℕ,
      φ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 2 μ)) 1 :=
    fun n ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      dsimp only [φ]
      rw [StrongDual.toStrongDual_toWeakDual,
        (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).norm_map]
      exact norm_folnerIndicatorAvgLp_le Φ A μ hD n
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨φ₀, _, σ, hσ_mono, hσ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℂ (Lp ℂ 2 μ) 0 1).subseq_of_frequently_in
      (Eventually.of_forall hmem).frequently
  let F : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (WeakDual.toStrongDual φ₀)
  refine ⟨σ, F, hσ_mono, fun ψ ↦ ?_⟩
  have heval : Tendsto (fun k : ℕ ↦ φ (σ k) ψ) atTop (𝓝 (φ₀ ψ)) :=
    (WeakDual.eval_continuous ψ).continuousAt.tendsto.comp hσ_lim
  have hconj := (Complex.continuous_conj.tendsto _).comp heval
  suffices hstar : star (φ₀ ψ) = ⟪ψ, F⟫_ℂ by
    refine hstar ▸ hconj.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, φ]
    rw [StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply, inner_conj_symm]
  have hF_eq : φ₀ ψ = ⟪F, ψ⟫_ℂ := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ) (x := F) (y := ψ)]
    dsimp only [F]
    rw [(InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).apply_symm_apply]
    rfl
  rw [hF_eq, Complex.star_def, inner_conj_symm]

end WeakLimitsSection

/-! ### 3. Recurrence-to-Sumset Reduction and Proposition 4.1 -/

section RecurrenceAndPropComplete

universe u

/-- **Lemma 5.3**: in the ergodic Furstenberg system
$(X, \mu, T)$ associated to $B \subseteq \Gamma$ with Kronecker factor $(Z, m, \rho, \pi)$ and
$g \circ \pi = P_{\mathcal{Z}} 1_D$, there exists a Borel function $f : Z \to [0, 1]$ with
$\int_Z f\,dm = d^*(A)$ supported in $\overline{\rho(A)}$ such that $(f * g) \circ \pi$ is
$\mu$-a.e. supported on $A \cdot D$ and
$\{\gamma \in \Gamma : f * g * g_-(\rho(\gamma)) > 0\} \subseteq
\{\gamma \in \Gamma : \mu((A \cdot D) \cap T^\gamma D) > 0\}$. -/
theorem lemRecurrenceToSumset {Γ : Type*} [AddCommGroup Γ] [Countable Γ] (A B : Set Γ)
    (μ : Measure (orbitClosureGroup B)) [VAddInvariantMeasure Γ (orbitClosureGroup B) μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ (orbitClosureGroup B) μ)
    {g : kroneckerGroup Γ μ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1)
    (hg_cond : μ[(originCylinderGroup B).indicator (1 : orbitClosureGroup B → ℝ) |
      (KroneckerGroup.instMeasurableSpace).comap (kroneckerFactorMap Γ μ herg)] =ᵐ[μ]
      g ∘ kroneckerFactorMap Γ μ herg) :
    ∃ f : kroneckerGroup Γ μ → ℝ, Measurable f ∧ (∀ z, f z ∈ Set.Icc 0 1) ∧
      ∫ z, f z ∂kroneckerHaar Γ μ = upperBanachDensity A ∧
      {z | 0 < f z} ⊆ closure (kroneckerHom Γ μ '' A) ∧
      (∀ᵐ x ∂μ, x ∉ vaddSet (-A) (originCylinderGroup B) →
        compactRealConv f g (kroneckerFactorMap Γ μ herg x) = 0) ∧
      {γ : Γ | 0 < compactThreefoldConv f g (kroneckerHom Γ μ γ)} ⊆
        {γ : Γ | 0 < μ (vaddSet (-A) (originCylinderGroup B) ∩
          (γ +ᵥ ·) ⁻¹' originCylinderGroup B)} := by
  let D : Set (orbitClosureGroup B) := originCylinderGroup B
  have hD_meas : MeasurableSet D := (isClopen_originCylinderGroup B).isOpen.measurableSet
  let m := kroneckerHaar Γ μ
  let ρ := kroneckerHom Γ μ
  let π := kroneckerFactorMap Γ μ herg
  obtain ⟨Φ, hΦ_fol, hΦ_den⟩ := exists_hasFolnerDensity_upperBanachDensity A
  obtain ⟨σ, F, hσ_mono, hF_weak⟩ := exists_weakL2_limit_subseq Φ A μ hD_meas
  have hΦσ : IsFolnerSeq (Φ ∘ σ) := hΦ_fol.comp_strictMono hσ_mono
  have hd_sub : Tendsto (fun k ↦ (((A ∩ ((Φ ∘ σ) k : Set Γ)).ncard : ℕ) : ℝ) /
      (((Φ ∘ σ) k).card : ℝ)) atTop (𝓝 (upperBanachDensity A)) :=
    hΦ_den.comp hσ_mono.tendsto_atTop
  have hF_weak' : ∀ ψ : Lp ℂ 2 μ,
      Tendsto (fun k : ℕ ↦ ⟪ψ, folnerIndicatorAvgLp (Φ ∘ σ) A μ hD_meas k⟫_ℂ) atTop
        (𝓝 ⟪ψ, F⟫_ℂ) := hF_weak
  obtain ⟨_, f, hf_meas, hf_Icc, hf_int, hf_supp, hF_ae⟩ :=
    lemWeakLimits hΦσ hd_sub μ herg hD_meas hg_meas hg_bdd hg_cond F hF_weak'
  let S : Set (orbitClosureGroup B) := vaddSet (-A) D
  have hS_meas : MeasurableSet S := measurableSet_vaddSet (-A) hD_meas
  have hfg_lp_supp : ∀ᵐ x ∂μ, x ∉ S → compactRealConv f g (π x) = 0 := by
    let fg_fun : orbitClosureGroup B → ℝ := fun x ↦ compactRealConv f g (π x)
    have hfg_cont : Continuous (compactRealConv f g) :=
      continuous_compactRealConv (memLp_two_of_mem_Icc hf_meas hf_Icc)
        (memLp_two_of_mem_Icc hg_meas hg_bdd)
    have hfg_meas : Measurable fg_fun :=
      hfg_cont.measurable.comp (measurable_kroneckerFactorMap Γ μ herg)
    let v_fun : orbitClosureGroup B → ℂ := Sᶜ.indicator fun x ↦ (fg_fun x : ℂ)
    have hv_mem : MemLp v_fun 2 μ :=
      MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hfg_meas.aestronglyMeasurable |>.indicator hS_meas.compl) 1
        (Eventually.of_forall fun x ↦ by
          dsimp only [v_fun]
          by_cases hx : x ∈ Sᶜ
          · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
            have hbdd := compactRealConv_mem_Icc hf_meas hg_meas hf_Icc hg_bdd (π x)
            rw [abs_of_nonneg hbdd.1]; exact hbdd.2
          · simp [hx])
    let v_lp : Lp ℂ 2 μ := hv_mem.toLp v_fun
    have hv_orth : ∀ k : ℕ, ⟪v_lp, folnerIndicatorAvgLp (Φ ∘ σ) A μ hD_meas k⟫_ℂ = 0 := fun k ↦ by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv_mem.coeFn_toLp,
        folnerIndicatorAvgLp_ae_eq (Φ ∘ σ) A μ hD_meas k] with x hxv hxF
      rw [hxv, hxF, RCLike.inner_apply]
      by_cases hxS : x ∈ S
      · have hxSc : x ∉ Sᶜ := fun h ↦ h hxS
        simp [v_fun, hxSc]
      · have hzero : ∀ a ∈ A, D.indicator (1 : orbitClosureGroup B → ℝ) (a +ᵥ x) = 0 :=
            fun a ha ↦ by
          by_cases hax : a +ᵥ x ∈ D
          · exact absurd (mem_vaddSet_iff_neg_vadd_mem.mpr ⟨-a, Set.neg_mem_neg.mpr ha,
              by simpa using hax⟩) hxS
          · simp [hax]
        have hsum0 : ∑ a ∈ (Φ ∘ σ) k, Set.indicator A
            (fun γ ↦ ((D.indicator (1 : orbitClosureGroup B → ℝ) (γ +ᵥ x) : ℝ) : ℂ)) a = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            by_cases ha : a ∈ A
            · rw [Set.indicator_of_mem ha, hzero a ha, Complex.ofReal_zero]
            · exact Set.indicator_of_notMem ha _
        dsimp only [Function.comp_apply] at hsum0 ⊢
        rw [hsum0, mul_zero, zero_mul]; rfl
    have hv_F : ⟪v_lp, F⟫_ℂ = 0 := tendsto_nhds_unique (hF_weak' v_lp)
      (tendsto_const_nhds.congr fun k ↦ (hv_orth k).symm)
    have hv_int_sq : ∫ x : orbitClosureGroup B, Sᶜ.indicator (fun y ↦ fg_fun y ^ 2) x ∂μ = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero, ← hv_F, L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp, hF_ae] with x hxv hxF
      rw [hxv, hxF, RCLike.inner_apply]
      dsimp only [v_fun, fg_fun]
      by_cases hx : x ∈ Sᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        change ((compactRealConv f g (π x) ^ 2 : ℝ) : ℂ) =
          (compactRealConv f g (π x) : ℂ) * star (compactRealConv f g (π x) : ℂ)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      · simp [hx]
    have hsq_nonneg : ∀ x : orbitClosureGroup B,
        0 ≤ Sᶜ.indicator (fun y ↦ fg_fun y ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ Sᶜ
      · rw [Set.indicator_of_mem hx]; exact sq_nonneg _
      · simp [hx]
    have hsq_int : Integrable (fun x : orbitClosureGroup B ↦
        Sᶜ.indicator (fun y ↦ fg_fun y ^ 2) x) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((hfg_meas.pow_const 2).indicator hS_meas.compl).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Sᶜ
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
            have hbdd := compactRealConv_mem_Icc hf_meas hg_meas hf_Icc hg_bdd (π x)
            nlinarith [hbdd.1, hbdd.2]
          · simp [hx])
    have hae_zero := (integral_eq_zero_iff_of_nonneg hsq_nonneg hsq_int).mp hv_int_sq
    filter_upwards [hae_zero] with x hx hnx
    have hxSc : x ∈ Sᶜ := hnx
    change Sᶜ.indicator (fun y ↦ fg_fun y ^ 2) x = 0 at hx
    rw [Set.indicator_of_mem hxSc] at hx
    exact sq_eq_zero_iff.mp hx
  refine ⟨f, hf_meas, hf_Icc, hf_int, hf_supp, hfg_lp_supp, fun γ hγ ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hγ ⊢
  have hconv_eq : compactThreefoldConv f g (ρ γ) =
      ∫ x : orbitClosureGroup B,
        compactRealConv f g (π x) * D.indicator (1 : orbitClosureGroup B → ℝ) (γ +ᵥ x) ∂μ := by
    have h2 : compactThreefoldConv f g (ρ γ) =
        ∫ z : kroneckerGroup Γ μ, compactRealConv f g z * g (z - ρ γ) ∂m := by
      rw [compactThreefoldConv_apply, show m = haarAddProb (kroneckerGroup Γ μ) from rfl,
        compactRealConv_mul_apply]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [negReflect_apply, neg_sub]
    have hfg_cont := continuous_compactRealConv (memLp_two_of_mem_Icc hf_meas hf_Icc)
      (memLp_two_of_mem_Icc hg_meas hg_bdd)
    have hfg_mem : MemLp (compactRealConv f g) 2 m :=
      MemLp.of_bound hfg_cont.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        have hb := compactRealConv_mem_Icc hf_meas hg_meas hf_Icc hg_bdd z
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
    have h3 := eqnKroneckerIntegrate Γ μ herg hD_meas hfg_mem
      hg_meas.aestronglyMeasurable hg_cond γ
    rw [h2, ← h3]
  by_contra! hle0
  have hnull : μ (S ∩ (γ +ᵥ ·) ⁻¹' D) = 0 := le_antisymm hle0 zero_le
  have hae_not_mem : ∀ᵐ x ∂μ, x ∉ S ∩ (γ +ᵥ ·) ⁻¹' D :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
  have hae_zero : (fun x : orbitClosureGroup B ↦
      compactRealConv f g (π x) * D.indicator (1 : orbitClosureGroup B → ℝ) (γ +ᵥ x)) =ᵐ[μ]
      fun _ ↦ 0 := by
    filter_upwards [hfg_lp_supp, hae_not_mem] with x hx_supp hx_not
    by_cases hxS : x ∈ S
    · have hxD : γ +ᵥ x ∉ D := fun hmem ↦ hx_not ⟨hxS, hmem⟩
      simp [hxD]
    · rw [hx_supp hxS, zero_mul]
  have hint0 : ∫ x : orbitClosureGroup B,
      compactRealConv f g (π x) * D.indicator (1 : orbitClosureGroup B → ℝ) (γ +ᵥ x) ∂μ = 0 := by
    rw [integral_congr_ae hae_zero]; exact integral_zero _ _
  linarith [hconv_eq]

/-- **Proposition 4.1**: for any countable abelian group $\Gamma$ and
subsets $A, B \subseteq \Gamma$, there exist a compact Hausdorff second-countable Borel abelian
group $Z$ with normalized Haar probability measure $m$, a homomorphism $\rho : \Gamma \to+ Z$ with
dense range, and Borel measurable functions $f, g : Z \to [0, 1]$ satisfying $\int_Z f\,dm =
d^*(A)$, $\int_Z g\,dm = d^*(B)$, $\{z \in Z : f(z) > 0\} \subseteq \overline{\rho(A)}$, and
$\{\gamma \in \Gamma : (f * g * g_-)(\rho(\gamma)) > 0\} \subseteq A + B - B$. -/
theorem propComplete {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A B : Set Γ) :
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : TopologicalSpace Z)
      (_ : IsTopologicalAddGroup Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : SecondCountableTopology Z)
      (m : Measure Z) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (ρ : Γ →+ Z) (f g : Z → ℝ),
      DenseRange ρ ∧ Measurable f ∧ Measurable g ∧
      (∀ z : Z, f z ∈ Set.Icc 0 1) ∧ (∀ z : Z, g z ∈ Set.Icc 0 1) ∧
      ∫ z : Z, f z ∂m = upperBanachDensity A ∧
      ∫ z : Z, g z ∂m = upperBanachDensity B ∧
      {z : Z | 0 < f z} ⊆ closure (ρ '' A) ∧
      {γ : Γ | 0 < MeasureTheory.convolution
        (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m)
        (negReflect g) (ContinuousLinearMap.mul ℝ ℝ) m (ρ γ)} ⊆ A + B - B := by
  obtain ⟨μ, herg, hprob, hμD, hsub_sumset⟩ := exists_ergodic_witness_sumset_threefold A B
  have hD_meas : MeasurableSet (originCylinderGroup B) :=
    (isClopen_originCylinderGroup B).isOpen.measurableSet
  obtain ⟨g, hg_meas, hg_bounds, hg_int, hg_cond, -⟩ :=
    eqnKroneckerFactor Γ μ herg hD_meas
  obtain ⟨f, hf_meas, hf_Icc, hf_int, hf_supp, -, hrec⟩ :=
    lemRecurrenceToSumset A B μ herg hg_meas hg_bounds hg_cond
  refine ⟨kroneckerGroup Γ μ, KroneckerGroup.instAddCommGroup, KroneckerGroup.instTopologicalSpace,
    KroneckerGroup.instIsTopologicalAddGroup, KroneckerGroup.instCompactSpace,
    KroneckerGroup.instT2Space, KroneckerGroup.instMeasurableSpace, KroneckerGroup.instBorelSpace,
    instSecondCountableTopologyKroneckerGroup μ, kroneckerHaar Γ μ,
    instIsAddHaarMeasureKroneckerHaar μ, instIsProbabilityMeasureKroneckerHaar μ,
    kroneckerHom Γ μ, f, g, denseRange_kroneckerHom Γ μ, hf_meas, hg_meas, hf_Icc, hg_bounds,
    hf_int, hg_int.trans hμD, hf_supp, ?_⟩
  have hconv_eq := threefold_convolution_mul_eq_compactThreefoldConv (kroneckerHaar Γ μ) f g
  intro γ hγ
  rw [Set.mem_ofPred_eq, hconv_eq] at hγ
  exact hsub_sumset (hrec hγ)

end RecurrenceAndPropComplete

end Papers.arxiv_1608_02111
