module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova,
"Multivariate compounds with equal number of summands", arXiv:1612.02978 (v1),
https://arxiv.org/abs/1612.02978. Original paper copyright (c) 2016 Pavlina K. Jordanova,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/
public import Papers.arxiv_1612_02978.MultinomialMoments

/-!
# Bivariate Conditional Distributions and Regression of Compound Multinomial Sums

This module formalizes the bivariate conditional probability mass function, conditional
probability generating function, conditional expectation, and regression ratio identity for
coordinate sums `X_{i,N} = equalCompoundSum N Y · i` with i.i.d. multinomial summands
`Y m ~ Mn(s; p_1, ..., p_k)` in Section 3.1 (Theorem 2, items 5 and 6) of
Pavlina K. Jordanova, *Multivariate compounds with equal number of summands*
(`arXiv:1612.02978v1`) under standard Lean axioms:

1. **Bivariate conditional PMF (Eq. (29), Theorem 2, item 5)**:
   - `cond_prob_equalCompoundSum_multinomial_coord`: explicit series formula for
     `P(X_{i,N} = x_i | X_{j,N} = x_j)` (`i ≠ j`).
2. **Bivariate conditional PGF (Eq. (30), Theorem 2, item 5)**:
   - `cond_pgf_equalCompoundSum_multinomial_coord`: closed-form series ratio for
     `G_{X_{i,N}}(z_i | X_{j,N} = x_j)` (`|z_i| ≤ 1`, `i ≠ j`).
3. **Bivariate conditional expectation & regression ratio (Eq. (31),
   Eq. (34), Theorem 2, items 5 and 6)**:
   - `integrable_cond_equalCompoundSum_multinomial_coord`: unconditional conditional integrability
     of `X_{i,N}` given `X_{j,N} = x_j` for `0 < p_j` and any count law `N : Ω → ℕ`,
   - `cond_integral_equalCompoundSum_multinomial_coord`: explicit series ratio for
     `E[X_{i,N} | X_{j,N} = x_j]` for `i ≠ j` and `0 < p_j`,
   - `cond_integral_equalCompoundSum_multinomial_coord_eq_ratio`: regression ratio identity
     `E[X_{i,N} | X_{j,N} = x_j] = (p_i / p_j) * (x_j + 1) * P(X_{j,N} = x_j + 1) /`
     `P(X_{j,N} = x_j)` for `i ≠ j` and `0 < p_j`.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1612_02978

/-! ### 1. Private Helpers for Antidiagonal Binomial Series & Summability -/

section ConditionalSeriesHelpers

private lemma measureReal_eq_map_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) (b : β) :
    μ.real {ω | f ω = b} = (μ.map f).real {b} := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hf (measurableSet_singleton b)]
  rfl

private def bivariateCoeff {Ω : Type*} [MeasurableSpace Ω] (s : ℕ) (pi pj : ℝ)
    (P : Measure Ω) (N : Ω → ℕ) (r : ℕ) (z : ℝ) (xi m : ℕ) : ℝ :=
  ((pi ^ xi) / (xi.factorial : ℝ)) *
    (((m + xi + r).factorial : ℝ) / (m.factorial : ℝ)) *
    (1 - (pi + pj)) ^ m * P.real {ω | s * N ω = m + xi + r} * z ^ xi

private def antiFinEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv := by
    rintro ⟨k, ⟨i, hi⟩⟩
    have hk : i + (k - i) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)
    refine Sigma.ext hk ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hk)).mpr rfl
  right_inv := by
    rintro ⟨xi, m⟩
    exact Prod.ext rfl (Nat.add_sub_cancel_left xi m)

private lemma summable_and_tsum_tsum_of_majorant (f g : ℕ → ℕ → ℝ)
    (hg_nonneg : ∀ xi m : ℕ, 0 ≤ g xi m)
    (hfg : ∀ xi m : ℕ, ‖f xi m‖ ≤ g xi m)
    (hdiag : Summable (fun k : ℕ ↦ ∑ i : Fin (k + 1), g i.1 (k - i.1))) :
    Summable (fun xi : ℕ ↦ ∑' m : ℕ, f xi m) ∧
      (∑' xi : ℕ, ∑' m : ℕ, f xi m) =
        ∑' k : ℕ, ∑ i : Fin (k + 1), f i.1 (k - i.1) := by
  let F : ∀ k : ℕ, Fin (k + 1) → ℝ := fun k i ↦ f i.1 (k - i.1)
  let G : ∀ k : ℕ, Fin (k + 1) → ℝ := fun k i ↦ g i.1 (k - i.1)
  have hsigma_g : Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦ G p.1 p.2) := by
    refine (summable_sigma_of_nonneg
      (fun (p : Σ k : ℕ, Fin (k + 1)) ↦ hg_nonneg p.2.1 (p.1 - p.2.1))).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp_rw [tsum_fintype]
    exact hdiag
  have hprod_g : Summable (fun q : ℕ × ℕ ↦ g q.1 q.2) :=
    (Equiv.summable_iff antiFinEquiv (f := fun q : ℕ × ℕ ↦ g q.1 q.2)).mp hsigma_g
  have hprod_f : Summable (fun q : ℕ × ℕ ↦ f q.1 q.2) :=
    Summable.of_norm_bounded hprod_g fun q ↦ hfg q.1 q.2
  have hsigma_f : Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦ F p.1 p.2) :=
    (Equiv.summable_iff antiFinEquiv (f := fun q : ℕ × ℕ ↦ f q.1 q.2)).mpr hprod_f
  refine ⟨hprod_f.prod, ?_⟩
  calc (∑' xi : ℕ, ∑' m : ℕ, f xi m)
      = ∑' q : ℕ × ℕ, f q.1 q.2 := (Summable.tsum_prod hprod_f).symm
    _ = ∑' p : Σ k : ℕ, Fin (k + 1), F p.1 p.2 :=
          (Equiv.tsum_eq antiFinEquiv (fun q : ℕ × ℕ ↦ f q.1 q.2)).symm
    _ = ∑' k : ℕ, ∑ i : Fin (k + 1), F k i := by
          rw [hsigma_f.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
          exact tsum_congr fun k ↦ tsum_fintype _

private lemma sum_fin_bivariateCoeff {Ω : Type*} [MeasurableSpace Ω] (s : ℕ)
    (pi pj : ℝ) (P : Measure Ω) (N : Ω → ℕ) (r : ℕ) (z : ℝ) (k : ℕ) :
    (∑ i : Fin (k + 1), bivariateCoeff s pi pj P N r z i.1 (k - i.1)) =
      (((r + k).factorial : ℝ) / (k.factorial : ℝ)) *
        (pi * z + 1 - (pi + pj)) ^ k * P.real {ω | s * N ω = r + k} := by
  rw [Fin.sum_univ_eq_sum_range (fun xi ↦ bivariateCoeff s pi pj P N r z xi (k - xi))]
  have hterm : ∀ xi ∈ Finset.range (k + 1),
      bivariateCoeff s pi pj P N r z xi (k - xi) =
        (((r + k).factorial : ℝ) / (k.factorial : ℝ)) * P.real {ω | s * N ω = r + k} *
          ((pi * z) ^ xi * (1 - (pi + pj)) ^ (k - xi) * (k.choose xi : ℝ)) := by
    intro xi hxi
    have hxi_le : xi ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hxi)
    have hidx : k - xi + xi + r = r + k := by omega
    have hchoose : (k.choose xi : ℝ) * (xi.factorial : ℝ) * ((k - xi).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxi_le
    have hxif_ne : (xi.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xi.factorial_ne_zero
    have hkmf_ne : ((k - xi).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (k - xi).factorial_ne_zero
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hch_ne : (k.choose xi : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hxi_le).ne'
    dsimp only [bivariateCoeff]
    rw [hidx, mul_pow]
    have hfact_rel : (1 / (xi.factorial : ℝ)) * (1 / ((k - xi).factorial : ℝ)) =
        (k.choose xi : ℝ) / (k.factorial : ℝ) := by
      rw [← hchoose]
      field_simp [hxif_ne, hkmf_ne, hch_ne]
    calc ((pi ^ xi) / (xi.factorial : ℝ)) *
          (((r + k).factorial : ℝ) / ((k - xi).factorial : ℝ)) *
          (1 - (pi + pj)) ^ (k - xi) * P.real {ω | s * N ω = r + k} * z ^ xi
        = ((1 / (xi.factorial : ℝ)) * (1 / ((k - xi).factorial : ℝ))) *
            ((r + k).factorial : ℝ) * P.real {ω | s * N ω = r + k} *
            (pi ^ xi * z ^ xi * (1 - (pi + pj)) ^ (k - xi)) := by ring
      _ = ((k.choose xi : ℝ) / (k.factorial : ℝ)) *
            ((r + k).factorial : ℝ) * P.real {ω | s * N ω = r + k} *
            (pi ^ xi * z ^ xi * (1 - (pi + pj)) ^ (k - xi)) := by rw [hfact_rel]
      _ = (((r + k).factorial : ℝ) / (k.factorial : ℝ)) * P.real {ω | s * N ω = r + k} *
            (pi ^ xi * z ^ xi * (1 - (pi + pj)) ^ (k - xi) * (k.choose xi : ℝ)) := by
          field_simp [hkf_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow,
    show pi * z + (1 - (pi + pj)) = pi * z + 1 - (pi + pj) from by ring]
  ring

private lemma summable_and_tsum_tsum_bivariateCoeff {Ω : Type*} [MeasurableSpace Ω] (s : ℕ)
    {pi pj : ℝ} (hpi : 0 ≤ pi) (hpij : pi + pj ≤ 1)
    (P : Measure Ω) (N : Ω → ℕ) (r : ℕ) {z : ℝ} (hz : |z| ≤ 1)
    (hdiag : Summable (fun k : ℕ ↦
      (((r + k).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - pj) ^ k * P.real {ω | s * N ω = r + k})) :
    Summable (fun xi : ℕ ↦ ∑' m : ℕ, bivariateCoeff s pi pj P N r z xi m) ∧
      (∑' xi : ℕ, ∑' m : ℕ, bivariateCoeff s pi pj P N r z xi m) =
        ∑' k : ℕ, (((r + k).factorial : ℝ) / (k.factorial : ℝ)) *
          (pi * z + 1 - (pi + pj)) ^ k * P.real {ω | s * N ω = r + k} := by
  have hcomp_nonneg : 0 ≤ 1 - (pi + pj) := sub_nonneg.mpr hpij
  have hnonneg_one : ∀ xi m : ℕ, 0 ≤ bivariateCoeff s pi pj P N r 1 xi m := fun xi m ↦ by
    dsimp only [bivariateCoeff]
    rw [one_pow, mul_one]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hpi _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (pow_nonneg hcomp_nonneg _))
      measureReal_nonneg
  have hfg : ∀ xi m : ℕ,
      ‖bivariateCoeff s pi pj P N r z xi m‖ ≤ bivariateCoeff s pi pj P N r 1 xi m :=
    fun xi m ↦ by
      have hrel : bivariateCoeff s pi pj P N r z xi m =
          bivariateCoeff s pi pj P N r 1 xi m * z ^ xi := by
        dsimp only [bivariateCoeff]
        ring
      rw [hrel, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hnonneg_one xi m)]
      exact mul_le_of_le_one_right (hnonneg_one xi m) (pow_le_one₀ (abs_nonneg z) hz)
  have hdiag_one : Summable (fun k : ℕ ↦
      ∑ i : Fin (k + 1), bivariateCoeff s pi pj P N r 1 i.1 (k - i.1)) := by
    have heq : (fun k : ℕ ↦ ∑ i : Fin (k + 1), bivariateCoeff s pi pj P N r 1 i.1 (k - i.1)) =
        fun k : ℕ ↦ (((r + k).factorial : ℝ) / (k.factorial : ℝ)) *
          (1 - pj) ^ k * P.real {ω | s * N ω = r + k} := by
      ext k
      rw [sum_fin_bivariateCoeff]
      ring_nf
    rw [heq]
    exact hdiag
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_tsum_of_majorant _ _ hnonneg_one hfg hdiag_one
  refine ⟨hsum, ?_⟩
  rw [htsum]
  exact tsum_congr fun k ↦ sum_fin_bivariateCoeff s pi pj P N r z k

private lemma tsum_tsum_bivariateCoeff {Ω : Type*} [MeasurableSpace Ω] (s : ℕ)
    {pi pj : ℝ} (hpi : 0 ≤ pi) (hpij : pi + pj ≤ 1)
    (P : Measure Ω) (N : Ω → ℕ) (r : ℕ) {z : ℝ} (hz : |z| ≤ 1)
    (hdiag : Summable (fun k : ℕ ↦
      (((r + k).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - pj) ^ k * P.real {ω | s * N ω = r + k})) :
    (∑' xi : ℕ, ∑' m : ℕ, bivariateCoeff s pi pj P N r z xi m) =
      ∑' k : ℕ, (((r + k).factorial : ℝ) / (k.factorial : ℝ)) *
        (pi * z + 1 - (pi + pj)) ^ k * P.real {ω | s * N ω = r + k} :=
  (summable_and_tsum_tsum_bivariateCoeff s hpi hpij P N r hz hdiag).2

private lemma summable_disjoint_fibers {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : AEMeasurable Z P) (shift : ℕ) :
    Summable (fun k : ℕ ↦ P.real {ω | Z ω = shift + k}) := by
  have hfib (k : ℕ) : NullMeasurableSet {ω | Z ω = shift + k} P :=
    hZ.nullMeasurable (measurableSet_singleton (shift + k))
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) fun k : ℕ ↦ {ω | Z ω = shift + k}) :=
    fun a b hab ↦ Disjoint.aedisjoint (disjoint_left.mpr fun ω h1 h2 ↦ by
      change Z ω = shift + a at h1
      change Z ω = shift + b at h2
      omega)
  have h_le : (∑' k : ℕ, P {ω | Z ω = shift + k}) ≤ 1 := by
    rw [← measure_iUnion₀ hdisj hfib]
    exact prob_le_one
  have hne_top : (∑' k : ℕ, P {ω | Z ω = shift + k}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top h_le
  simpa only [measureReal_def] using ENNReal.summable_toReal hne_top

private lemma integrable_and_integral_natCast_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℕ} (hZ : AEMeasurable Z μ)
    (hsum : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {ω | Z ω = m})) :
    Integrable (fun ω ↦ (Z ω : ℝ)) μ ∧
      (∫ ω, (Z ω : ℝ) ∂μ) = ∑' m : ℕ, (m : ℝ) * μ.real {ω | Z ω = m} := by
  have hfib_null (m : ℕ) : NullMeasurableSet {ω | Z ω = m} μ :=
    hZ.nullMeasurable (measurableSet_singleton m)
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun m : ℕ ↦ {ω | Z ω = m}) :=
    fun _ _ hmn ↦ Disjoint.aedisjoint (disjoint_left.mpr fun _ h1 h2 ↦ hmn (h1.symm.trans h2))
  have hiUnion : (⋃ m : ℕ, {ω | Z ω = m}) = Set.univ := by
    ext ω
    simp
  have hnonneg : ∀ m : ℕ, 0 ≤ (m : ℝ) * μ.real {ω | Z ω = m} := fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hlint_fib (m : ℕ) :
      (∫⁻ ω in {ω | Z ω = m}, ENNReal.ofReal (Z ω : ℝ) ∂μ) =
        ENNReal.ofReal ((m : ℝ) * μ.real {ω | Z ω = m}) := by
    have hae : ∀ᵐ ω ∂(μ.restrict {ω | Z ω = m}),
        ENNReal.ofReal (Z ω : ℝ) = ENNReal.ofReal (m : ℝ) := by
      filter_upwards [ae_restrict_mem₀ (hfib_null m)] with ω hω
      change Z ω = m at hω
      rw [hω]
    rw [lintegral_congr_ae hae, setLIntegral_const, ENNReal.ofReal_mul (Nat.cast_nonneg m),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hlint_total : (∫⁻ ω, ENNReal.ofReal (Z ω : ℝ) ∂μ) =
      ENNReal.ofReal (∑' m : ℕ, (m : ℝ) * μ.real {ω | Z ω = m}) := by
    calc (∫⁻ ω, ENNReal.ofReal (Z ω : ℝ) ∂μ)
        = ∫⁻ ω in Set.univ, ENNReal.ofReal (Z ω : ℝ) ∂μ := by rw [Measure.restrict_univ]
      _ = ∫⁻ ω in ⋃ m : ℕ, {ω | Z ω = m}, ENNReal.ofReal (Z ω : ℝ) ∂μ := by rw [hiUnion]
      _ = ∑' m : ℕ, ∫⁻ ω in {ω | Z ω = m}, ENNReal.ofReal (Z ω : ℝ) ∂μ :=
          lintegral_iUnion₀ hfib_null hdisj _
      _ = ∑' m : ℕ, ENNReal.ofReal ((m : ℝ) * μ.real {ω | Z ω = m}) := tsum_congr hlint_fib
      _ = ENNReal.ofReal (∑' m : ℕ, (m : ℝ) * μ.real {ω | Z ω = m}) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum).symm
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ (Z ω : ℝ)) μ :=
    ((measurable_from_nat (α := ℝ)).comp_aemeasurable hZ).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun ω ↦ (Z ω : ℝ)) μ := by
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖(Z ω : ℝ)‖ₑ) = fun ω ↦ ENNReal.ofReal (Z ω : ℝ) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnorm, hlint_total]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hZ_meas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hZ_meas,
    hlint_total, ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

private lemma summable_denom_series {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}
    {s : ℕ} {p : StdSimplex ℝ≥0 ι} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {j : ι} {xj : ℕ}
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    Summable (fun k : ℕ ↦
      (((xj + k).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - (p.weights j : ℝ)) ^ k * P.real {ω | s * N ω = xj + k}) := by
  have hsN : AEMeasurable (fun ω ↦ s * N ω) P :=
    (measurable_const.mul measurable_id).comp_aemeasurable hN
  have hpj_nonneg : 0 ≤ (p.weights j : ℝ) := (p.weights j).coe_nonneg
  have hcomp_nonneg : 0 ≤ 1 - (p.weights j : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one j)
  rcases eq_or_lt_of_le hpj_nonneg with hpj0 | hpj_pos
  · have hxj0 : xj = 0 := by
      by_contra hxj_ne
      have hprob0 : P.real {ω | equalCompoundSum N Y ω j = xj} = 0 := by
        rw [prob_equalCompoundSum_multinomial_coord_eq_tsum hN hY_indep hY_law hNY j xj, ← hpj0]
        simp [zero_pow hxj_ne]
      exact hc ((measureReal_eq_zero_iff (measure_ne_top P _)).mp hprob0)
    subst hxj0
    have hterm_eq : ∀ k : ℕ,
        (((0 + k).factorial : ℝ) / (k.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ k * P.real {ω | s * N ω = 0 + k} =
        P.real {ω | s * N ω = 0 + k} := fun k ↦ by
      rw [← hpj0]
      simp [Nat.factorial_ne_zero]
    simp_rw [hterm_eq]
    exact summable_disjoint_fibers hsN 0
  · refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      ((summable_disjoint_fibers hsN xj).mul_left
        ((xj.factorial : ℝ) / (p.weights j : ℝ) ^ xj))
    · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg hcomp_nonneg _)) measureReal_nonneg
    · have hbin_le : (binomial (xj + k) (p.multinomialCellProbability j)).real {xj} ≤ 1 :=
        measureReal_le_one
      rw [measureReal_def, binomial_singleton,
        Convexity.StdSimplex.coe_multinomialCellProbability,
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg hpj_pos.le _)) (pow_nonneg hcomp_nonneg _))] at hbin_le
      have hchoose : ((xj + k).choose xj : ℝ) * ((xj.factorial : ℝ) * (k.factorial : ℝ)) =
          ((xj + k).factorial : ℝ) := by
        have hnat : (xj + k).choose xj * (xj.factorial * k.factorial) = (xj + k).factorial := by
          have hsub : xj + k - xj = k := by omega
          rw [← mul_assoc]
          simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right xj k)
        exact_mod_cast hnat
      have hxjf_ne : (xj.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xj.factorial_ne_zero
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpj_pow_ne : (p.weights j : ℝ) ^ xj ≠ 0 := pow_ne_zero xj hpj_pos.ne'
      have hcoeff_le : (((xj + k).factorial : ℝ) / (k.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ k ≤ (xj.factorial : ℝ) / (p.weights j : ℝ) ^ xj := by
        have hrel : (((xj + k).factorial : ℝ) / (k.factorial : ℝ)) *
            (1 - (p.weights j : ℝ)) ^ k =
            (((xj + k).choose xj : ℝ) * (p.weights j : ℝ) ^ xj *
              (1 - (p.weights j : ℝ)) ^ (xj + k - xj)) *
              ((xj.factorial : ℝ) / (p.weights j : ℝ) ^ xj) := by
          have hsub : xj + k - xj = k := by omega
          rw [hsub, ← hchoose]
          field_simp [hxjf_ne, hkf_ne, hpj_pow_ne]
        rw [hrel]
        exact mul_le_of_le_one_left
          (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hpj_pos.le _)) hbin_le
      exact mul_le_mul_of_nonneg_right hcoeff_le measureReal_nonneg

private lemma summable_num_mean_series {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℕ}
    (s : ℕ) {p : StdSimplex ℝ≥0 ι} (hN : AEMeasurable N P)
    {j : ι} (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ) :
    Summable (fun k : ℕ ↦
      (((xj + k + 1).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - (p.weights j : ℝ)) ^ k * P.real {ω | s * N ω = xj + k + 1}) := by
  have hsN : AEMeasurable (fun ω ↦ s * N ω) P :=
    (measurable_const.mul measurable_id).comp_aemeasurable hN
  have hcomp_nonneg : 0 ≤ 1 - (p.weights j : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one j)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_disjoint_fibers hsN (xj + 1)).mul_left
      (((xj + 1).factorial : ℝ) / (p.weights j : ℝ) ^ (xj + 1)))
  · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hcomp_nonneg _)) measureReal_nonneg
  · have hbin_le :
        (binomial (xj + k + 1) (p.multinomialCellProbability j)).real {xj + 1} ≤ 1 :=
      measureReal_le_one
    rw [measureReal_def, binomial_singleton,
      Convexity.StdSimplex.coe_multinomialCellProbability,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hpj.le _)) (pow_nonneg hcomp_nonneg _))] at hbin_le
    have hchoose : ((xj + k + 1).choose (xj + 1) : ℝ) *
        (((xj + 1).factorial : ℝ) * (k.factorial : ℝ)) = ((xj + k + 1).factorial : ℝ) := by
      have hnat : (xj + k + 1).choose (xj + 1) * ((xj + 1).factorial * k.factorial) =
          (xj + k + 1).factorial := by
        have hsub : xj + k + 1 - (xj + 1) = k := by omega
        rw [← mul_assoc]
        simpa only [hsub] using
          Nat.choose_mul_factorial_mul_factorial (by omega : xj + 1 ≤ xj + k + 1)
      exact_mod_cast hnat
    have hxjf_ne : (((xj + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (xj + 1).factorial_ne_zero
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hpj_pow_ne : (p.weights j : ℝ) ^ (xj + 1) ≠ 0 := pow_ne_zero (xj + 1) hpj.ne'
    have hcoeff_le : (((xj + k + 1).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - (p.weights j : ℝ)) ^ k ≤
        ((xj + 1).factorial : ℝ) / (p.weights j : ℝ) ^ (xj + 1) := by
      have hrel : (((xj + k + 1).factorial : ℝ) / (k.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ k =
          (((xj + k + 1).choose (xj + 1) : ℝ) * (p.weights j : ℝ) ^ (xj + 1) *
            (1 - (p.weights j : ℝ)) ^ (xj + k + 1 - (xj + 1))) *
            (((xj + 1).factorial : ℝ) / (p.weights j : ℝ) ^ (xj + 1)) := by
        have hsub : xj + k + 1 - (xj + 1) = k := by omega
        rw [hsub, ← hchoose]
        field_simp [hxjf_ne, hkf_ne, hpj_pow_ne]
      rw [hrel]
      exact mul_le_of_le_one_left
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hpj.le _)) hbin_le
    have hset_eq : {ω | s * N ω = xj + k + 1} = {ω | s * N ω = xj + 1 + k} := by
      ext ω; simp [Nat.add_right_comm]
    rw [hset_eq]
    exact mul_le_mul_of_nonneg_right hcoeff_le measureReal_nonneg

end ConditionalSeriesHelpers

/-! ### 2. Bivariate Conditional PMF, PGF, Expectation & Regression (Theorem 2, Items 5–6) -/

section ConditionalsAndRegression

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}

/-- **Bivariate conditional PMF of multinomial compound coordinates** (Eq. (29),
Theorem 2, item 5): for `i ≠ j` and `P(X_{j,N} = x_j) ≠ 0`,
`P(X_{i,N} = x_i | X_{j,N} = x_j) = (p_i^{x_i} / x_i!) * (∑' m, ((m + x_i + x_j)! / m!) *`
`(1 - (p_i + p_j))^m * P(s * N = m + x_i + x_j)) / (∑' m, ((x_j + m)! / m!) * (1 - p_j)^m *`
`P(s * N = x_j + m))`. -/
theorem cond_prob_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (xi xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]).real
      {ω | equalCompoundSum N Y ω i = xi} =
      ((p.weights i : ℝ) ^ xi / (xi.factorial : ℝ)) *
        (∑' m : ℕ, (((m + xi + xj).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - ((p.weights i : ℝ) + (p.weights j : ℝ))) ^ m *
          P.real {ω | s * N ω = m + xi + xj}) /
        (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}) := by
  have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  have hXj : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω j) P :=
    (measurable_pi_apply j).comp_aemeasurable hX_meas
  rw [show P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj] =
        cond P ((fun ω ↦ equalCompoundSum N Y ω j) ⁻¹' {xj}) from rfl,
      ProbabilityTheory.cond, measureReal_def, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.restrict_apply₀' (hXj.nullMeasurable (measurableSet_singleton xj)),
      ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul]
  let e : Fin 2 ↪ ι := ⟨![i, j], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  let x : Fin 2 → ℕ := ![xi, xj]
  have hinter_eq : {ω | equalCompoundSum N Y ω i = xi} ∩
      (fun ω ↦ equalCompoundSum N Y ω j) ⁻¹' {xj} =
      {ω | ∀ r : Fin 2, equalCompoundSum N Y ω (e r) = x r} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Fin.forall_fin_two]
    change equalCompoundSum N Y ω i = xi ∧ equalCompoundSum N Y ω j = xj ↔
      equalCompoundSum N Y ω i = xi ∧ equalCompoundSum N Y ω j = xj
    rfl
  have hden := prob_equalCompoundSum_multinomial_coord_eq_tsum hN hY_indep hY_law hNY j xj
  have hden_ne : P.real {ω | equalCompoundSum N Y ω j = xj} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc
  have hpj_pow_ne : (p.weights j : ℝ) ^ xj ≠ 0 := by
    intro h0
    rw [hden, h0, zero_div, zero_mul] at hden_ne
    exact hden_ne rfl
  have hxjf_ne : (xj.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xj.factorial_ne_zero
  change P.real ({ω | equalCompoundSum N Y ω i = xi} ∩
      (fun ω ↦ equalCompoundSum N Y ω j) ⁻¹' {xj}) /
    P.real {ω | equalCompoundSum N Y ω j = xj} = _
  rw [hinter_eq, prob_equalCompoundSum_multinomial_subvector hN hY_indep hY_law hNY e x, hden]
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, he0, he1, x, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hidx_eq : ∀ m : ℕ, m + (xi + xj) = m + xi + xj := fun m ↦ by omega
  have hadd_comm : ∀ m : ℕ, m + xj = xj + m := fun m ↦ Nat.add_comm m xj
  simp_rw [hidx_eq, hadd_comm]
  field_simp [hpj_pow_ne, hxjf_ne]

/-- **Bivariate conditional PGF of multinomial compound coordinates** (Eq. (30),
Theorem 2, item 5): for `i ≠ j`, `P(X_{j,N} = x_j) ≠ 0`, and `|z_i| ≤ 1`,
`G_{X_{i,N}}(z_i | X_{j,N} = x_j) = (∑' m, ((x_j + m)! / m!) * (p_i * z_i + 1 - p_i - p_j)^m *`
`P(s * N = x_j + m)) / (∑' m, ((x_j + m)! / m!) * (1 - p_j)^m * P(s * N = x_j + m))`. -/
theorem cond_pgf_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) {zi : ℝ} (hzi : |zi| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i)
      (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) zi =
      (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
        ((p.weights i : ℝ) * zi + 1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ m *
        P.real {ω | s * N ω = xj + m}) /
      (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
        (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}) := by
  let μ_c := P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]
  have : IsProbabilityMeasure μ_c := cond_isProbabilityMeasure hc
  have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  have hXi_c : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) μ_c := by
    rw [show μ_c = cond P ((fun ω ↦ equalCompoundSum N Y ω j) ⁻¹' {xj}) from rfl,
      ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable hX_meas).restrict.smul_measure _
  have hpgf_sum := TauCeti.Probability.hasSum_pgf
    (μ_c.map (fun ω ↦ equalCompoundSum N Y ω i)) (t := zi) hzi
  rw [← TauCeti.Probability.pgf_map hXi_c zi, ← hpgf_sum.tsum_eq]
  let D : ℝ := ∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
    (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}
  have hterm : ∀ xi : ℕ,
      (μ_c.map (fun ω ↦ equalCompoundSum N Y ω i)).real {xi} * zi ^ xi =
        (∑' m : ℕ, bivariateCoeff s (p.weights i : ℝ) (p.weights j : ℝ) P N xj zi xi m) / D :=
    fun xi ↦ by
      rw [← measureReal_eq_map_singleton hXi_c xi,
        cond_prob_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY hij xi xj hc,
        div_mul_eq_mul_div, ← tsum_mul_left, ← tsum_mul_right]
      congr 1
      refine tsum_congr fun m ↦ ?_
      dsimp only [bivariateCoeff]
      ring
  simp_rw [hterm]
  rw [tsum_div_const]
  have hpij : (p.weights i : ℝ) + (p.weights j : ℝ) ≤ 1 := by
    classical
    have hsum_le : (p.weights i : ℝ) + (p.weights j : ℝ) ≤ ∑ r : ι, (p.weights r : ℝ) := by
      have hpair : ∑ r ∈ ({i, j} : Finset ι), (p.weights r : ℝ) ≤
          ∑ r : ι, (p.weights r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ (p.weights _).coe_nonneg
      rwa [Finset.sum_pair hij] at hpair
    exact hsum_le.trans_eq (by exact_mod_cast p.total_of_fintype)
  rw [tsum_tsum_bivariateCoeff s (p.weights i).coe_nonneg hpij P N xj hzi
    (summable_denom_series hN hY_indep hY_law hNY hc)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  ring

private lemma summable_and_tsum_bivariateCoeff_one_eq [Finite ι]
    (hN : AEMeasurable N P) {i j : ι} (hij : i ≠ j)
    (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ) :
    Summable (fun xi : ℕ ↦ ∑' m : ℕ,
        bivariateCoeff s (p.weights i : ℝ) (p.weights j : ℝ) P N (xj + 1) 1 xi m) ∧
      (∑' xi : ℕ, ∑' m : ℕ,
        bivariateCoeff s (p.weights i : ℝ) (p.weights j : ℝ) P N (xj + 1) 1 xi m) =
        ∑' m : ℕ, (((xj + m + 1).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m + 1} := by
  have hpij : (p.weights i : ℝ) + (p.weights j : ℝ) ≤ 1 := by
    let _ := Fintype.ofFinite ι
    classical
    have hsum_le : (p.weights i : ℝ) + (p.weights j : ℝ) ≤ ∑ r : ι, (p.weights r : ℝ) := by
      have hpair : ∑ r ∈ ({i, j} : Finset ι), (p.weights r : ℝ) ≤
          ∑ r : ι, (p.weights r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ (p.weights _).coe_nonneg
      rwa [Finset.sum_pair hij] at hpair
    exact hsum_le.trans_eq (by exact_mod_cast p.total_of_fintype)
  have hdiag : Summable (fun k : ℕ ↦
      (((xj + 1 + k).factorial : ℝ) / (k.factorial : ℝ)) *
        (1 - (p.weights j : ℝ)) ^ k * P.real {ω | s * N ω = xj + 1 + k}) := by
    refine (summable_num_mean_series s hN hpj xj).congr fun k ↦ ?_
    have hidx : xj + k + 1 = xj + 1 + k := by omega
    rw [hidx]
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_tsum_bivariateCoeff s (p.weights i).coe_nonneg
    hpij P N (xj + 1) (z := 1) (by norm_num) hdiag
  refine ⟨hsum, ?_⟩
  rw [htsum]
  refine tsum_congr fun k ↦ ?_
  have hidx : xj + 1 + k = xj + k + 1 := by omega
  have hpi_cancel : (p.weights i : ℝ) * 1 + 1 - ((p.weights i : ℝ) + (p.weights j : ℝ)) =
      1 - (p.weights j : ℝ) := by ring
  rw [hidx, hpi_cancel]

private lemma summable_and_tsum_succ_cond_prob_eq [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    Summable (fun xi : ℕ ↦ ((xi + 1 : ℕ) : ℝ) *
        (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]).real
          {ω | equalCompoundSum N Y ω i = xi + 1}) ∧
      (∑' xi : ℕ, ((xi + 1 : ℕ) : ℝ) *
        (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]).real
          {ω | equalCompoundSum N Y ω i = xi + 1}) =
        (p.weights i : ℝ) *
          (∑' m : ℕ, (((xj + m + 1).factorial : ℝ) / (m.factorial : ℝ)) *
            (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m + 1}) /
          (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
            (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}) := by
  let D : ℝ := ∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
    (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}
  have hterm : ∀ xi : ℕ,
      ((xi + 1 : ℕ) : ℝ) *
        (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]).real
          {ω | equalCompoundSum N Y ω i = xi + 1} =
        ((p.weights i : ℝ) / D) *
          ∑' m : ℕ, bivariateCoeff s (p.weights i : ℝ) (p.weights j : ℝ) P N (xj + 1) 1 xi m :=
    fun xi ↦ by
      rw [cond_prob_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY hij (xi + 1) xj hc]
      have hxif_ne : (xi.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xi.factorial_ne_zero
      have hxi1_ne : ((xi + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcoeff_xi : ((xi + 1 : ℕ) : ℝ) *
          ((p.weights i : ℝ) ^ (xi + 1) / ((xi + 1).factorial : ℝ)) =
          (p.weights i : ℝ) * ((p.weights i : ℝ) ^ xi / (xi.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
        field_simp [hxif_ne, hxi1_ne]
      rw [mul_div_assoc', ← mul_assoc, hcoeff_xi, mul_assoc, mul_div_right_comm, ← tsum_mul_left]
      refine congrArg (((p.weights i : ℝ) / D) * ·) (tsum_congr fun m ↦ ?_)
      dsimp only [bivariateCoeff]
      have hidx : m + (xi + 1) + xj = m + xi + (xj + 1) := by omega
      rw [hidx, one_pow, mul_one]
      ring
  obtain ⟨hsum_biv, htsum_biv⟩ := summable_and_tsum_bivariateCoeff_one_eq hN hij hpj xj
  refine ⟨?_, ?_⟩
  · simp_rw [hterm]
    exact hsum_biv.mul_left ((p.weights i : ℝ) / D)
  · rw [tsum_congr hterm, tsum_mul_left, htsum_biv, div_mul_eq_mul_div]

private lemma integrable_and_cond_integral_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
      (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) ∧
    ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂(P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) =
      (p.weights i : ℝ) *
        (∑' m : ℕ, (((xj + m + 1).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m + 1}) /
        (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}) := by
  let μ_c := P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]
  have : IsProbabilityMeasure μ_c := cond_isProbabilityMeasure hc
  have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  have hXi_c : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) μ_c := by
    rw [show μ_c = cond P ((fun ω ↦ equalCompoundSum N Y ω j) ⁻¹' {xj}) from rfl,
      ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable hX_meas).restrict.smul_measure _
  obtain ⟨hsum_succ, htsum_succ⟩ :=
    summable_and_tsum_succ_cond_prob_eq hN hY_indep hY_law hNY hij hpj xj hc
  have hsum_all : Summable (fun m : ℕ ↦ (m : ℝ) * μ_c.real {ω | equalCompoundSum N Y ω i = m}) :=
    (summable_nat_add_iff 1).mp hsum_succ
  obtain ⟨hint_c, hint_eq⟩ := integrable_and_integral_natCast_eq_tsum hXi_c hsum_all
  refine ⟨hint_c, ?_⟩
  rw [hint_eq, hsum_all.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact htsum_succ

/-- **Conditional integrability of multinomial compound coordinates** (Theorem 2, items 5–6):
for `0 < p_j`, `P(X_{j,N} = x_j) ≠ 0`, and any count law `N : Ω → ℕ`, `(X_{i,N} : ℝ)` is
integrable with respect to the conditioned probability measure `P[|X_{j,N} ← x_j]`. -/
theorem integrable_cond_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
      (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) := by
  by_cases hij : i = j
  · subst hij
    let μ_c := P[|(fun ω ↦ equalCompoundSum N Y ω i) ← xj]
    have : IsProbabilityMeasure μ_c := cond_isProbabilityMeasure hc
    have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
      aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
    have hXi_null : NullMeasurableSet {ω | equalCompoundSum N Y ω i = xj} P :=
      ((measurable_pi_apply i).comp_aemeasurable hX_meas).nullMeasurable
        (measurableSet_singleton xj)
    have hae : (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) =ᵐ[μ_c] fun _ ↦ (xj : ℝ) := by
      filter_upwards [ae_cond_mem₀ hXi_null] with ω hω
      change equalCompoundSum N Y ω i = xj at hω
      rw [hω]
    exact (integrable_const (xj : ℝ)).congr hae.symm
  · exact (integrable_and_cond_integral_equalCompoundSum_multinomial_coord
      hN hY_indep hY_law hNY hij hpj xj hc).1

/-- **Bivariate conditional expectation of multinomial compound coordinates**
(Eq. (31), Theorem 2, item 5): for `i ≠ j`, `0 < p_j`, and
`P(X_{j,N} = x_j) ≠ 0`,
`E[X_{i,N} | X_{j,N} = x_j] = p_i * (∑' m, ((x_j + m + 1)! / m!) * (1 - p_j)^m *`
`P(s * N = x_j + m + 1)) / (∑' m, ((x_j + m)! / m!) * (1 - p_j)^m * P(s * N = x_j + m))`. -/
theorem cond_integral_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂(P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) =
      (p.weights i : ℝ) *
        (∑' m : ℕ, (((xj + m + 1).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m + 1}) /
        (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}) :=
  (integrable_and_cond_integral_equalCompoundSum_multinomial_coord
    hN hY_indep hY_law hNY hij hpj xj hc).2

/-- **Regression ratio identity for multinomial compound coordinates** (Eq. (34),
Theorem 2, item 6): for `i ≠ j`, `0 < p_j`, and `P(X_{j,N} = x_j) ≠ 0`,
`E[X_{i,N} | X_{j,N} = x_j] = (p_i / p_j) * (x_j + 1) * P(X_{j,N} = x_j + 1) / P(X_{j,N} = x_j)`.
-/
theorem cond_integral_equalCompoundSum_multinomial_coord_eq_ratio [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (hpj : 0 < (p.weights j : ℝ)) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂(P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) =
      ((p.weights i : ℝ) / (p.weights j : ℝ)) * ((xj + 1 : ℕ) : ℝ) *
        (P.real {ω | equalCompoundSum N Y ω j = xj + 1} /
          P.real {ω | equalCompoundSum N Y ω j = xj}) := by
  rw [cond_integral_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY hij hpj xj hc,
    prob_equalCompoundSum_multinomial_coord_eq_tsum hN hY_indep hY_law hNY j (xj + 1),
    prob_equalCompoundSum_multinomial_coord_eq_tsum hN hY_indep hY_law hNY j xj]
  have hden := prob_equalCompoundSum_multinomial_coord_eq_tsum hN hY_indep hY_law hNY j xj
  have hidx : ∀ m : ℕ, m + (xj + 1) = xj + m + 1 := fun m ↦ by omega
  have hidx0 : ∀ m : ℕ, m + xj = xj + m := fun m ↦ by omega
  simp_rw [hidx0] at hden
  have hden_ne : P.real {ω | equalCompoundSum N Y ω j = xj} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc
  have hseries_ne : (∑' m : ℕ, (((xj + m).factorial : ℝ) / (m.factorial : ℝ)) *
      (1 - (p.weights j : ℝ)) ^ m * P.real {ω | s * N ω = xj + m}) ≠ 0 := by
    intro h0
    rw [hden, h0, mul_zero] at hden_ne
    exact hden_ne rfl
  simp_rw [hidx, hidx0]
  have hxjf_ne : (xj.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xj.factorial_ne_zero
  have hxj1_ne : ((xj + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpj_pow_ne : (p.weights j : ℝ) ^ xj ≠ 0 := pow_ne_zero xj hpj.ne'
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
  field_simp [hpj.ne', hpj_pow_ne, hxjf_ne, hxj1_ne, hseries_ne]

end ConditionalsAndRegression

end Papers.arxiv_1612_02978

end
