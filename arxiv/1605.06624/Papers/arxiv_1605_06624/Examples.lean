module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.PSeries
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_1605_06624.ConeOrder
public import Papers.arxiv_1605_06624.GreensFormula

/-!
# Concrete Examples, Intended-Domain Instantiation, and Necessity Counterexamples

This module complements the abstract results of `arXiv:1605.06624v1` (`DualScheme`,
`GreensFormula`, and `ConeOrder`) with:

1. **Section 1 Example 1 (lines 149–172)**: the 1D elliptic integration-by-parts identity on
   `(0, 1)` for `a(u, v) = ∫₀¹ (u' v' + u v) dt = ∫₀¹ (-u'' + u) v dt + u'(1) v(1) - u'(0) v(0)`.
2. **Section 1 Example 2 (lines 173–214)**: the 1D nonlinear `p`-Laplacian integration-by-parts
   identity on `(0, 1)` for `h(u, v) = ∫₀¹ |u'|^{p-1} sign(u') v' dt` with `v(0) = 0`.
3. **Non-degenerate infinite-dimensional trace triple**: an explicit Hilbert/Banach trace triple
   on `L = lp (fun _ : ℕ ↦ ℝ) 2` with compact diagonal injection `j₁ : B₁ →L[ℝ] L`, trace functional
   `γ₀ : B₁ →L[ℝ] ℝ`, closed proper hyperplane `B₀ = ker γ₀`, dense `j₀(B₀)` in `L`, standard
   positive cone `ProperCone.nonnegL2Cone`, and linear operator `G = innerSL ℝ`, verifying joint
   non-vacuity of `IsTraceTriple`, `greens_formula`, `closure_image_precomp_strongDual`, and
   `sSup_dual_le_of_mem_strongDual`.
4. **General hypothesis-necessity counterexamples**:
   - `not_injective_precomp_of_not_denseRange`: whenever `γ₀` has closed proper range (so it is not
     surjective), `precomp ℝ γ₀` fails to be injective.
   - `IsTraceTriple.exists_preimage_apply_lt`: for any trace triple and any `u` with `γ₀ u ≠ 0`,
     arbitrary preimages `w' ∈ (precomp ℝ j)⁻¹ {v'}` without the positivity constraint `w' ∈ D₁⁺`
     are unbounded below at `u`.

## Main declarations

- `Papers.arxiv_1605_06624.example1_linear_greens_formula`: 1D linear integration-by-parts
  identity (Section 1, Example 1).
- `Papers.arxiv_1605_06624.example2_nonlinear_pLaplace_greens_formula`: 1D nonlinear
  `p`-Laplacian integration-by-parts identity (Section 1, Example 2).
- `Papers.arxiv_1605_06624.weightedL2TraceTriple`: non-degenerate infinite-dimensional
  `IsTraceTriple` instance.
- `Papers.arxiv_1605_06624.weightedL2_greens_formula_and_cone_witness`: joint intended-domain
  instantiation of Green's formula and cone-duality theorems.
- `Papers.arxiv_1605_06624.not_injective_precomp_of_not_denseRange`: counterexample to
  injectivity of `precomp ℝ γ₀` without surjectivity of `γ₀`.
- `Papers.arxiv_1605_06624.IsTraceTriple.exists_preimage_apply_lt`: general unboundedness below
  in Lemma 3 and Proposition 5 without `w' ∈ D₁⁺`.

## Source correspondence

- `Green_s_formulas_and_variational_equations.tex` (`arXiv:1605.06624v1`) Section 1
  Examples 1–2 (lines 149–214), Section 1 line 90, and Section 3 lines 491–509, 558–568.

## Formalization notes

- Section 1 (lines 163–165) prints `=` instead of `+` before `⟨γ₀ u, γ₀ v⟩`;
  `example1_linear_greens_formula` establishes the additive decomposition.
- Section 1 Example 2 (line 205) prints `γ₁ v = v'(1)` where the boundary evaluation `v(1)` is
  intended; `example2_nonlinear_pLaplace_greens_formula` uses `v 1`.
- Formalizes the counterexamples demonstrating why surjectivity of `γ₀` and positivity `w' ∈ D₁⁺`
  are necessary in Sections 1–3.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_1605_06624

section CalculusExamples

/-- **Section 1, Example 1 (lines 149–172).** On `(0, 1)`, for `u ∈ C²([0, 1])` with derivatives
`u', u''` and `v ∈ C¹([0, 1])` with derivative `v'`, the bilinear form `∫₀¹ (u' v' + u v) dt`
decomposes into `∫₀¹ (-u'' + u) v dt + (u'(1) v(1) - u'(0) v(0))`. -/
theorem example1_linear_greens_formula {u u' u'' v v' : ℝ → ℝ}
    (hu'' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u' (u'' x) x)
    (hv' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hcu : Continuous u) (hcu' : Continuous u') (hcu'' : Continuous u'')
    (hcv : Continuous v) (hcv' : Continuous v') :
    (∫ x in (0 : ℝ)..1, (u' x * v' x + u x * v x)) =
      (∫ x in (0 : ℝ)..1, (-u'' x + u x) * v x) +
        (u' 1 * v 1 - u' 0 * v 0) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu'' hv' (hcu''.intervalIntegrable 0 1) (hcv'.intervalIntegrable 0 1)
  have hint₁ : IntervalIntegrable (fun x ↦ u' x * v' x) volume 0 1 :=
    (hcu'.mul hcv').intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun x ↦ u x * v x) volume 0 1 :=
    (hcu.mul hcv).intervalIntegrable 0 1
  have hint₃ : IntervalIntegrable (fun x ↦ -u'' x * v x) volume 0 1 :=
    (hcu''.neg.mul hcv).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint₁ hint₂, hibp, sub_eq_add_neg,
    ← intervalIntegral.integral_neg]
  have hneg : (∫ x in (0 : ℝ)..1, -(u'' x * v x)) =
      ∫ x in (0 : ℝ)..1, -u'' x * v x := by
    congr 1 with x
    ring
  rw [hneg, add_assoc (u' 1 * v 1 - u' 0 * v 0),
    ← intervalIntegral.integral_add hint₃ hint₂]
  have hlin : (∫ x in (0 : ℝ)..1, (-u'' x * v x + u x * v x)) =
      ∫ x in (0 : ℝ)..1, (-u'' x + u x) * v x := by
    congr 1 with x
    ring
  rw [hlin, add_comm]

/-- **Section 1, Example 1 with Dirichlet boundary conditions.** When `v 0 = 0` and `v 1 = 0`, the
boundary pairing in `example1_linear_greens_formula` vanishes. -/
theorem example1_linear_greens_formula_dirichlet {u u' u'' v v' : ℝ → ℝ}
    (hu'' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u' (u'' x) x)
    (hv' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hcu : Continuous u) (hcu' : Continuous u') (hcu'' : Continuous u'')
    (hcv : Continuous v) (hcv' : Continuous v')
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    (∫ x in (0 : ℝ)..1, (u' x * v' x + u x * v x)) =
      ∫ x in (0 : ℝ)..1, (-u'' x + u x) * v x := by
  rw [example1_linear_greens_formula hu'' hv' hcu hcu' hcu'' hcv hcv', hv0, hv1]
  ring

/-- **Section 1, Example 2 (lines 173–214).** For the 1D nonlinear `p`-Laplacian flux
`Φ(x) = |u'(x)|^{p-1} sign(u'(x))` and test functions `v` vanishing at `0` (`v 0 = 0`),
the boundary pairing reduces to the evaluation `Φ(1) * v(1)` at `x = 1`. -/
theorem example2_nonlinear_pLaplace_greens_formula (p : ℕ) {u' dflux v v' : ℝ → ℝ}
    (hv0 : v 0 = 0)
    (hflux : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ |u' t| ^ (p - 1) * Real.sign (u' t)) (dflux x) x)
    (hv' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hcdflux : Continuous dflux) (hcv' : Continuous v') :
    let flux : ℝ → ℝ := fun x ↦ |u' x| ^ (p - 1) * Real.sign (u' x)
    (∫ x in (0 : ℝ)..1, flux x * v' x) =
      (∫ x in (0 : ℝ)..1, (-dflux x) * v x) + flux 1 * v 1 := by
  intro flux
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hflux hv' (hcdflux.intervalIntegrable 0 1) (hcv'.intervalIntegrable 0 1)
  rw [hibp, hv0, mul_zero, sub_zero, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  have hneg : (∫ x in (0 : ℝ)..1, -(dflux x * v x)) =
      ∫ x in (0 : ℝ)..1, (-dflux x) * v x := by
    congr 1 with x
    ring
  rw [hneg, add_comm]

end CalculusExamples

section HypothesisNecessityCounterexamples

/-- **Surjectivity necessity counterexample (Section 1, line 90).** If a continuous linear map
`T : E →L[ℝ] F` does not have dense range (in particular, if `range T` is closed and `T` is not
surjective), then its Banach transpose
`ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E` is **not** injective. -/
theorem not_injective_precomp_of_not_denseRange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : ¬ DenseRange T) :
    ¬ Function.Injective
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  intro hinj
  have hnot_top : T.range.topologicalClosure ≠ ⊤ := by
    intro htop
    apply hT
    intro y
    have hy : y ∈ (T.range.topologicalClosure : Set F) := by simp [htop]
    simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using hy
  obtain ⟨y, hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hnot_top)
  have hy2 : y ∉ T.range.topologicalClosure := hy.2
  rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero] at hy2
  push Not at hy2
  obtain ⟨f, hf_range, hfy⟩ := hy2
  have hf_pre :
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) f = 0 := by
    ext x
    exact hf_range (T x) ⟨x, rfl⟩
  have hf_zero : f = 0 := hinj (hf_pre.trans (map_zero _).symm)
  exact hfy (by simp [hf_zero])

/-- **Positivity necessity counterexample (Section 3, Lemma 3 and Proposition 5).** In any trace
triple, for every `u : B₁` with `γ₀ u ≠ 0`, every `v' ∈ range (precomp ℝ j₀)`, and every real
threshold `M : ℝ`, there exists an unconstrained preimage `w' ∈ (precomp ℝ j)⁻¹ {v'}` (without
`w' ∈ D₁⁺`) satisfying `w' u < M`. Hence `sInf {w' u | precomp ℝ j w' = v'} = -∞` and Lemma 3
fails without positivity `w' ∈ D₁⁺`. -/
theorem IsTraceTriple.exists_preimage_apply_lt {L B₀ B₁ T : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}
    (ht : IsTraceTriple j₀ j₁ j γ₀) {u : B₁} (hu : γ₀ u ≠ 0)
    (v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap)
    (M : ℝ) :
    ∃ w' : StrongDual ℝ B₁,
      ContinuousLinearMap.precomp ℝ j w' = v'.1 ∧ w' u < M := by
  obtain ⟨z', _, hz'_eval⟩ := exists_dual_vector ℝ (γ₀ u) (norm_ne_zero_iff.mpr hu)
  have hz'_pos : 0 < z' (γ₀ u) := by
    rw [hz'_eval]
    exact norm_pos_iff.mpr hu
  let c : ℝ := (M - ht.overlineOmega v' u - 1) / z' (γ₀ u)
  let w' : StrongDual ℝ B₁ :=
    ht.overlineOmega v' + ContinuousLinearMap.precomp ℝ γ₀ (c • z')
  refine ⟨w', ?_, ?_⟩
  · ext v
    have h1 :
        (ContinuousLinearMap.precomp ℝ j (ht.overlineOmega v')) v = v'.1 v :=
      DFunLike.congr_fun (ht.precomp_j_overlineOmega v') v
    have h2 :
        (ContinuousLinearMap.precomp ℝ j (ContinuousLinearMap.precomp ℝ γ₀ (c • z'))) v = 0 := by
      simp [ContinuousLinearMap.precomp_apply, ht.gamma₀_j v]
    change (ContinuousLinearMap.precomp ℝ j (ht.overlineOmega v')) v +
        (ContinuousLinearMap.precomp ℝ j (ContinuousLinearMap.precomp ℝ γ₀ (c • z'))) v = v'.1 v
    rw [h1, h2, add_zero]
  · have hval : w' u = M - 1 := by
      change ht.overlineOmega v' u + c * z' (γ₀ u) = M - 1
      dsimp only [c]
      have hne : z' (γ₀ u) ≠ 0 := ne_of_gt hz'_pos
      field_simp [hne]
      ring
    linarith

end HypothesisNecessityCounterexamples

section ConcreteInfiniteDimensionalTraceTriple

/-- Ambient Hilbert space `L = ℓ²(ℕ)`. -/
abbrev L2Seq := lp (fun _ : ℕ ↦ ℝ) 2

/-- The alternating harmonic sequence `n ↦ (-1)^n / (n + 1)` in `ℓ²(ℕ)`. -/
def altHarmonicSeq : L2Seq :=
  ⟨fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1), memℓp_gen (by
    have h0 := (Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two
    refine h0.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, abs_of_pos hpos, one_div]
    rw [← Real.inv_rpow (le_of_lt hpos)])⟩

@[simp]
theorem altHarmonicSeq_apply (n : ℕ) :
    altHarmonicSeq n = (-1 : ℝ) ^ n / ((n : ℝ) + 1) :=
  rfl

/-- Compact diagonal embedding `j₁ : ℓ²(ℕ) →L[ℝ] ℓ²(ℕ)` sending `w n ↦ (n + 1)⁻¹ * w n`. -/
def diagWeightCLM : L2Seq →L[ℝ] L2Seq :=
  let toL2 : L2Seq → L2Seq := fun w ↦
    ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * w n, memℓp_gen (by
      refine (lp.memℓp w).summable (by norm_num) |>.of_nonneg_of_le
        (fun _ ↦ by positivity) (fun n ↦ ?_)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        Real.norm_eq_abs, Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (by positivity) hle1 (by norm_num)))⟩
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := fun w₁ w₂ ↦ by
        ext n
        exact mul_add ((n : ℝ) + 1)⁻¹ (w₁ n) (w₂ n)
      map_smul' := fun c w ↦ by
        ext n
        exact mul_left_comm ((n : ℝ) + 1)⁻¹ c (w n) }
    1
    fun w ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖toL2 w‖ ^ 2 ≤ ‖w‖ ^ 2
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [← Real.rpow_natCast ‖toL2 w‖ 2, ← Real.rpow_natCast ‖w‖ 2, Nat.cast_ofNat, ← h2,
        lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num), h2]
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        ((lp.memℓp (toL2 w)).summable (by norm_num))
        ((lp.memℓp w).summable (by norm_num))
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      change ‖((n : ℝ) + 1)⁻¹ * w n‖ ^ (2 : ℝ) ≤ ‖w n‖ ^ (2 : ℝ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos), Real.norm_eq_abs,
        Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (by positivity) hle1 (by norm_num))

@[simp]
theorem diagWeightCLM_apply (w : L2Seq) (n : ℕ) :
    diagWeightCLM w n = ((n : ℝ) + 1)⁻¹ * w n :=
  rfl

theorem injective_diagWeightCLM : Function.Injective diagWeightCLM := by
  intro w₁ w₂ h
  ext n
  have hn : diagWeightCLM w₁ n = diagWeightCLM w₂ n := congrArg (fun z : L2Seq ↦ z n) h
  simp only [diagWeightCLM_apply] at hn
  have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ hne hn

/-- `diagWeightCLM` fixes the first basis vector `lp.single 2 0 1`. -/
theorem diagWeightCLM_single_zero :
    diagWeightCLM (lp.single 2 0 1) = lp.single 2 0 1 := by
  ext n
  simp only [diagWeightCLM_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    norm_num
  · ring

/-- The trace functional `γ₀ : ℓ²(ℕ) →L[ℝ] ℝ` given by inner product with `altHarmonicSeq`. -/
def traceHarmonicCLM : L2Seq →L[ℝ] ℝ :=
  innerSL ℝ altHarmonicSeq

theorem surjective_traceHarmonicCLM : Function.Surjective traceHarmonicCLM := by
  intro t
  refine ⟨t • lp.single 2 0 1, ?_⟩
  simp only [traceHarmonicCLM, innerSL_apply_apply, map_smul, smul_eq_mul]
  rw [lp.inner_single_right]
  simp [altHarmonicSeq_apply]

/-- Closed proper hyperplane `B₀ = ker γ₀` in `ℓ²(ℕ)`. -/
abbrev HarmonicKernel : Submodule ℝ L2Seq :=
  LinearMap.ker (traceHarmonicCLM.toLinearMap : L2Seq →ₗ[ℝ] ℝ)

private lemma norm_sq_sum_single_inj {idx : ℕ → ℕ} (hidx : Function.Injective idx)
    (K : ℕ) (c : ℝ) :
    ‖∑ k ∈ Finset.range K, lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) c‖ ^ 2 = (K : ℝ) * c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hrow : ∀ k ∈ Finset.range K,
      inner ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) c)
        (∑ l ∈ Finset.range K, lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx l) c) = c ^ 2 := by
    intro k hk
    rw [lp.inner_single_left, lp.coeFn_sum, Finset.sum_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single k]
    · simp only [lp.single_apply (E := fun _ : ℕ ↦ ℝ), Pi.single_apply, ↓reduceIte]
      ring
    · intro l _ hlk
      simp only [lp.single_apply (E := fun _ : ℕ ↦ ℝ), Pi.single_apply, hidx.ne hlk.symm,
        ↓reduceIte]
    · intro hk_not
      exact absurd hk hk_not
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma traceHarmonicCLM_sum_single (idx : ℕ → ℕ) (K : ℕ) (c : ℝ) :
    traceHarmonicCLM
        (∑ k ∈ Finset.range K,
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) (c * ((idx k : ℝ) + 1))) =
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (idx k) * c := by
  simp only [traceHarmonicCLM, innerSL_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lp.inner_single_right]
  simp only [altHarmonicSeq_apply, RCLike.inner_apply, conj_trivial]
  have hne : (idx k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

private lemma diagWeightCLM_sum_single (idx : ℕ → ℕ) (K : ℕ) (c : ℕ → ℝ) :
    diagWeightCLM
        (∑ k ∈ Finset.range K,
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) (c k * ((idx k : ℝ) + 1))) =
      ∑ k ∈ Finset.range K, lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) (c k) := by
  ext m
  simp only [diagWeightCLM_apply, lp.coeFn_sum, Finset.sum_apply,
    lp.single_apply (E := fun _ : ℕ ↦ ℝ), Pi.single_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hmk
  · rw [hmk]
    have hne : (idx k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  · ring

private lemma exists_kernel_corr (w₀ : L2Seq) {δ : ℝ} (hδ : 0 < δ) :
    ∃ corr : L2Seq, w₀ - corr ∈ HarmonicKernel ∧ ‖diagWeightCLM corr‖ < δ := by
  generalize hα : traceHarmonicCLM w₀ = α
  obtain ⟨K, hK⟩ := exists_nat_gt ((|α| / δ) ^ 2)
  obtain ⟨K₁, hK₁_nat, hK₁_gt⟩ : ∃ K₁ : ℕ, 0 < K₁ ∧ (|α| / δ) ^ 2 < (K₁ : ℝ) :=
    ⟨max K 1, by omega, lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))⟩
  have hK₁_pos : (0 : ℝ) < K₁ := Nat.cast_pos.mpr hK₁_nat
  have hKne : (K₁ : ℝ) ≠ 0 := ne_of_gt hK₁_pos
  let idx : ℕ → ℕ := fun k ↦ 2 * k
  let corr : L2Seq :=
    ∑ k ∈ Finset.range K₁,
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) ((α / K₁) * ((idx k : ℝ) + 1))
  refine ⟨corr, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change traceHarmonicCLM (w₀ - corr) = 0
    rw [map_sub, hα, sub_eq_zero, traceHarmonicCLM_sum_single]
    have hterm : ∀ k ∈ Finset.range K₁, (-1 : ℝ) ^ (idx k) * (α / K₁) = α / K₁ := by
      intro k _
      have heven : (-1 : ℝ) ^ (idx k) = 1 := by
        dsimp [idx]
        rw [pow_mul]
        norm_num
      rw [heven, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKne]
  · have hjcorr : diagWeightCLM corr =
        ∑ k ∈ Finset.range K₁, lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) (α / K₁) :=
      diagWeightCLM_sum_single idx K₁ (fun _ ↦ α / K₁)
    have hcorr_norm_sq : ‖diagWeightCLM corr‖ ^ 2 = α ^ 2 / K₁ := by
      rw [hjcorr, norm_sq_sum_single_inj (fun a b h ↦ by dsimp [idx] at h; omega)]
      field_simp [hKne]
    have hr0 : 0 ≤ ‖diagWeightCLM corr‖ := norm_nonneg _
    generalize hr : ‖diagWeightCLM corr‖ = r at hr0 hcorr_norm_sq
    have hsq : r ^ 2 < δ ^ 2 := by
      rw [hcorr_norm_sq, div_lt_iff₀ hK₁_pos]
      have hδ2 : (0 : ℝ) < δ ^ 2 := sq_pos_of_pos hδ
      have hmul : |α| ^ 2 < (K₁ : ℝ) * δ ^ 2 := by
        rw [← div_lt_iff₀ hδ2]
        calc
          |α| ^ 2 / δ ^ 2 = (|α| / δ) ^ 2 := by ring
          _ < (K₁ : ℝ) := hK₁_gt
      rw [sq_abs] at hmul
      linarith [hmul, mul_comm (K₁ : ℝ) (δ ^ 2)]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq

theorem denseRange_diagWeight_comp_subtypeL :
    DenseRange (diagWeightCLM.comp HarmonicKernel.subtypeL) := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨N, hN⟩ :=
    ((lp.hasSum_single (E := fun _ : ℕ ↦ ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y).tendsto_sum_nat.eventually
      (Metric.ball_mem_nhds y (half_pos hε))).exists
  obtain ⟨w₀, hjw₀⟩ : ∃ w₀ : L2Seq,
      diagWeightCLM w₀ = ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (y n) :=
    ⟨_, diagWeightCLM_sum_single (fun n ↦ n) N (fun n ↦ y n)⟩
  generalize hz :
    (∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (y n) : L2Seq) = z at hN hjw₀
  have hz_dist : dist z y < ε / 2 := hN
  obtain ⟨corr, hw_mem, hcorr_norm⟩ := exists_kernel_corr w₀ (half_pos hε)
  refine ⟨⟨w₀ - corr, hw_mem⟩, ?_⟩
  have hdist_zw :
      dist z ((diagWeightCLM.comp HarmonicKernel.subtypeL) ⟨w₀ - corr, hw_mem⟩) < ε / 2 := by
    rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
      map_sub, hjw₀, dist_eq_norm, sub_sub_cancel]
    exact hcorr_norm
  calc
    dist y ((diagWeightCLM.comp HarmonicKernel.subtypeL) ⟨w₀ - corr, hw_mem⟩)
      ≤ dist y z +
          dist z ((diagWeightCLM.comp HarmonicKernel.subtypeL) ⟨w₀ - corr, hw_mem⟩) :=
      dist_triangle y z _
    _ = dist z y +
          dist z ((diagWeightCLM.comp HarmonicKernel.subtypeL) ⟨w₀ - corr, hw_mem⟩) := by
      rw [dist_comm y z]
    _ < ε / 2 + ε / 2 := add_lt_add hz_dist hdist_zw
    _ = ε := add_halves ε

/-- **Joint Intended-Domain Non-Vacuity Witness.** The weighted Hilbert space system
`(L2Seq, HarmonicKernel, L2Seq, ℝ)` with `(diagWeightCLM.comp HarmonicKernel.subtypeL,
diagWeightCLM, HarmonicKernel.subtypeL, traceHarmonicCLM)` is a genuine infinite-dimensional
`IsTraceTriple` with surjective boundary trace `γ₀`. -/
theorem weightedL2TraceTriple :
    IsTraceTriple (diagWeightCLM.comp HarmonicKernel.subtypeL)
      diagWeightCLM HarmonicKernel.subtypeL traceHarmonicCLM where
  reflexive_L := (NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace).2
  reflexive_B₀ := (NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace).2
  reflexive_B₁ := (NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace).2
  reflexive_T := (NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace).2
  injective_j₀ := injective_diagWeightCLM.comp Subtype.val_injective
  denseRange_j₀ := denseRange_diagWeight_comp_subtypeL
  injective_j₁ := injective_diagWeightCLM
  denseRange_j₁ := denseRange_diagWeight_comp_subtypeL.mono
    (Set.range_comp_subset_range _ _)
  isometry_j := fun _ _ ↦ rfl
  comp_eq := rfl
  isClosed_range_gamma₀ := by
    rw [surjective_traceHarmonicCLM.range_eq]
    exact isClosed_univ
  range_j_eq_ker_gamma₀ := by
    ext x
    simp [HarmonicKernel]

/-- **Joint instantiation of Green's formula and cone duality on `weightedL2TraceTriple`.**
For `G = innerSL ℝ : L2Seq →L[ℝ] StrongDual ℝ L2Seq`, the element
`u₀ = diagWeightCLM (lp.single 2 0 1)` belongs to `domainBG G` and satisfies Green's formula with
nontrivial boundary trace `γ₀ u₀ ≠ 0`, while `closure_image_precomp_strongDual` applies on
`ProperCone.nonnegL2Cone`. -/
theorem weightedL2_greens_formula_and_cone_witness :
    let ht := weightedL2TraceTriple
    let G : L2Seq → StrongDual ℝ L2Seq := fun u ↦ innerSL ℝ u
    let u₀ : L2Seq := diagWeightCLM (lp.single 2 0 1)
    ∃ (hu₀ : u₀ ∈ ht.domainBG G),
      traceHarmonicCLM u₀ ≠ 0 ∧
      (∀ y : L2Seq,
        G u₀ y =
          ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ HarmonicKernel.subtypeL (G u₀), hu₀⟩ y +
            ht.gammaG surjective_traceHarmonicCLM G ⟨u₀, hu₀⟩ (traceHarmonicCLM y)) ∧
      closure ((ContinuousLinearMap.precomp ℝ diagWeightCLM :
          StrongDual ℝ L2Seq →L[ℝ] StrongDual ℝ L2Seq) ''
            (ProperCone.strongDual ProperCone.nonnegL2Cone : Set (StrongDual ℝ L2Seq))) =
        (ProperCone.strongDual
            (IsTraceTriple.inducedCone diagWeightCLM ProperCone.nonnegL2Cone) :
          Set (StrongDual ℝ L2Seq)) := by
  intro ht G u₀
  have hu₀ : u₀ ∈ ht.domainBG G := by
    rw [ht.mem_domainBG_iff]
    refine ⟨innerSL ℝ (lp.single 2 0 1), ?_⟩
    ext v
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, G, u₀, diagWeightCLM_single_zero, innerSL_apply_apply]
    rw [lp.inner_single_left, lp.inner_single_left]
    simp [diagWeightCLM_apply]
  refine ⟨hu₀, ?_, ?_, ?_⟩
  · simp only [traceHarmonicCLM, innerSL_apply_apply, u₀, diagWeightCLM_single_zero]
    rw [lp.inner_single_right]
    simp [altHarmonicSeq_apply]
  · intro y
    exact ht.greens_formula surjective_traceHarmonicCLM G ⟨u₀, hu₀⟩ y
  · exact ht.closure_image_precomp_j₁_strongDual ProperCone.nonnegL2Cone

end ConcreteInfiniteDimensionalTraceTriple

end Papers.arxiv_1605_06624
