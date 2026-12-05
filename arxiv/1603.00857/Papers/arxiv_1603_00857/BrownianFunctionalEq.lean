module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chiarini, L. Cioletti, "Bounds on the
   Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials",
   arXiv:1603.00857 (v1), https://arxiv.org/abs/1603.00857v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1603_00857.BrownianPotentialRPF
public import Papers.arxiv_1603_00857.DyadicSkorokhodIsometry

import PaperLib.Probability.FunctionalLimit.Donsker

/-!
# Stochastic Functional Equation and Quotient Representation for $\lambda_B$

This module formalizes Section 4 and the corrected Section 7 $m$-ary
extension (`ll. 1010–1031`) of Chiarini–Cioletti (`arXiv:1603.00857v1`), together with compiling
disproofs (`sec7_twoTermFunctionalEq_false_for_three`, `sec7_twoTermRatio_false_for_three`) of the
two-term truncation in Section 7:
- fiber constancy of Ruelle iterates $\mathscr{L}^n(1)$ and of $h_B$ on $t_m$-fibers;
- the Skorokhod-pullback eigenprocess $X_s = \Theta_m^{-1}(h_B)(s) = h_B(\mathrm{upperLift}\ s)$
  (`eigenProcess`, `binaryEigenProcess`), its measurability, strict positivity, and almost-sure
  continuity on all of $[0, 1]$ (`ae_eigenProcess_spec`);
- the $m$-ary stochastic functional equation
  $\sum_{a=0}^{m-1} \exp(B_{a/m + s/m}) X_{a/m + s/m} = \lambda_B X_s$
  (`ae_stochasticFunctionalEq_brownianPotential`) and its binary specialization
  $\exp(B_{s/2}) X_{s/2} + \exp(B_{1/2 + s/2}) X_{1/2 + s/2} = \lambda_B X_s$
  (`ae_binaryStochasticFunctionalEq`);
- the main eigenvalue representation (Eq. (3))
  $\lambda_B = 1 + \exp(B_{1/2}) X_{1/2} / X_0$ and its limit-quotient form
  $\lambda_B = 1 + \exp(B_{1/2}) \lim_{n \to \infty}
  \mathscr{L}^n(1)(1, 0, \dots) / \mathscr{L}^n(1)(0, 0, \dots)$ (and $m$-ary sum over $a \ge 1$).

## Main declarations

- `ruelleOp_iterate_one_fiberConst`, `eigenfunctionLimit_fiberConst`,
  `brownianEigenfunction_fiberConst`.
- `eigenProcess`, `binaryEigenProcess`, `aemeasurable_eigenProcess`, `measurable_eigenProcess`,
  `ae_eigenProcess_spec`.
- `ae_stochasticFunctionalEq_brownianPotential`, `ae_binaryStochasticFunctionalEq`,
  `ae_brownianSpectralRadius_ratio_eq`, `ae_binaryBrownianSpectralRadius_ratio_eq`,
  `ae_brownianSpectralRadius_limit_quotient_eq`,
  `ae_binaryBrownianSpectralRadius_limit_quotient_eq`.
- `sec7_twoTermFunctionalEq_false_for_three`, `sec7_twoTermRatio_false_for_three`.

## Source correspondence

- `ruellebrownian.tex` (`arXiv:1603.00857v1`), Section 4 (ll. 739–807) and
  Section 7 (`ll. 1010–1031`).

## Formalization notes

In Section 7 (`ruellebrownian.tex` ll. 1015–1031), the displayed $m$-ary stochastic functional
equation and $t = 0$ eigenvalue formula write only the two $a = 0, 1$ summands, omitting the
strictly positive branches $a = 2, \dots, m - 1$ when $m \ge 3$. Both the corrected $m$-ary
statements (`ae_stochasticFunctionalEq_brownianPotential`, `ae_brownianSpectralRadius_ratio_eq`,
`ae_brownianSpectralRadius_limit_quotient_eq`) and compiling `m = 3` counterexamples on
`gluedWienerProcess` / `stdWienerInfinitePi` (`sec7_twoTermFunctionalEq_false_for_three`,
`sec7_twoTermRatio_false_for_three`) are proved below.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_1603_00857

open scoped Papers.arxiv_1603_00857

/-! ### 1. Fiber Constancy of Ruelle Iterates and Eigenfunctions -/

section FiberConstancy

/-- If a potential `f : ShiftSpace m → ℝ` is constant on $t_m$-fibers, then so is every Ruelle
iterate `(ruelleOp m f)^[n] (fun _ ↦ 1)`. -/
theorem ruelleOp_iterate_one_fiberConst (m : ℕ) (hm : 2 ≤ m) {f : ShiftSpace m → ℝ}
    (hf : ∀ x y : ShiftSpace m, baseExpand m hm x = baseExpand m hm y → f x = f y) (n : ℕ)
    {x y : ShiftSpace m} (hxy : baseExpand m hm x = baseExpand m hm y) :
    (ruelleOp m f)^[n] (fun _ ↦ 1) x = (ruelleOp m f)^[n] (fun _ ↦ 1) y := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (ruelleOp m f) k (fun _ ↦ 1),
      ruelleOp_def, ruelleOp_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : baseExpand m hm (consShift a x) = baseExpand m hm (consShift a y) := by
      rw [baseExpand_consShift, baseExpand_consShift, hxy]
    rw [hf _ _ ha, ih ha]

/-- For every random potential `X` whose realization `X ψ` is constant on $t_m$-fibers, the
canonical eigenfunction limit `eigenfunctionLimit m X ψ` is also constant on $t_m$-fibers. -/
theorem eigenfunctionLimit_fiberConst (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (X : Ψ → ShiftSpace m → ℝ) (ψ : Ψ)
    (hf : ∀ x y : ShiftSpace m, baseExpand m hm x = baseExpand m hm y → X ψ x = X ψ y)
    {x y : ShiftSpace m} (hxy : baseExpand m hm x = baseExpand m hm y) :
    eigenfunctionLimit m X ψ x = eigenfunctionLimit m X ψ y := by
  rw [eigenfunctionLimit_def, eigenfunctionLimit_def]
  congr 1; ext n; congr 1
  exact ruelleOp_iterate_one_fiberConst m hm hf n hxy

/-- Every realization of the Brownian potential `brownianPotential m hm B ψ` is constant on
$t_m$-fibers. -/
theorem brownianPotential_fiberConst (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) {x y : ShiftSpace m}
    (hxy : baseExpand m hm x = baseExpand m hm y) :
    brownianPotential m hm B ψ x = brownianPotential m hm B ψ y := by
  rw [brownianPotential_def, brownianPotential_def, hxy]

/-- Every realization of `brownianEigenfunction m hm B ψ` is constant on $t_m$-fibers. -/
theorem brownianEigenfunction_fiberConst (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) {x y : ShiftSpace m}
    (hxy : baseExpand m hm x = baseExpand m hm y) :
    brownianEigenfunction m hm B ψ x = brownianEigenfunction m hm B ψ y := by
  rw [brownianEigenfunction_def, brownianEigenfunction_def]
  exact eigenfunctionLimit_fiberConst m hm (brownianPotential m hm B) ψ
    (fun _ _ h ↦ brownianPotential_fiberConst m hm B ψ h) hxy

end FiberConstancy

/-! ### 2. Skorokhod Pullback Eigenprocess $X_s = \Theta_m^{-1}(h_B)(s)$ -/

section EigenProcess

/-- The eigenprocess $X_s(\psi) = h_B(\psi, \mathrm{upperLift}\ s)$ on $[0, 1]$, agreeing with
$\Theta_m^{-1}(h_B(\psi, \cdot))(s)$ whenever $h_B(\psi, \cdot)$ is continuous. -/
noncomputable def eigenProcess (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (s : unitInterval) (ψ : Ψ) : ℝ :=
  brownianEigenfunction m hm B ψ (upperLift m hm s)

lemma eigenProcess_def (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (s : unitInterval) (ψ : Ψ) :
    eigenProcess m hm B s ψ = brownianEigenfunction m hm B ψ (upperLift m hm s) := by
  rw [eigenProcess]

/-- Binary eigenprocess $X_s = \Theta^{-1}(h_B)(s)$ on $[0, 1]$ (`m = 2`). -/
noncomputable def binaryEigenProcess {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (s : unitInterval)
    (ψ : Ψ) : ℝ :=
  eigenProcess 2 (by norm_num) B s ψ

lemma binaryEigenProcess_def {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (s : unitInterval) (ψ : Ψ) :
    binaryEigenProcess B s ψ = eigenProcess 2 (by norm_num) B s ψ := by
  rw [binaryEigenProcess]

/-- Evaluation of $X_0$ at $0^\infty$: $X_0(\psi) = h_B(\psi, 0^\infty)$. -/
theorem eigenProcess_zero_eq_constZero (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) :
    let : NeZero m := ⟨by omega⟩
    eigenProcess m hm B 0 ψ = brownianEigenfunction m hm B ψ (constZero m) := by
  have : NeZero m := ⟨by omega⟩
  rw [eigenProcess_def, upperLift_zero m hm]

/-- Evaluation of $X_{a/m}$ at $a 0^\infty$:
$X_{a/m}(\psi) = h_B(\psi, (a, 0, 0, \dots))$. -/
theorem eigenProcess_branchZero_eq_consShift_constZero (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    (B : ℝ≥0 → Ψ → ℝ) (a : Fin m) (ψ : Ψ) :
    let : NeZero m := ⟨by omega⟩
    eigenProcess m hm B (branchUnitInterval m hm a 0) ψ =
      brownianEigenfunction m hm B ψ (consShift a (constZero m)) := by
  have : NeZero m := ⟨by omega⟩
  rw [eigenProcess_def, upperLift_branchUnitInterval_zero]

/-- Binary evaluation $X_{1/2}(\psi) = h_B(\psi, (1, 0, 0, \dots))$. -/
theorem binaryEigenProcess_half_eq {Ψ : Type*} (B : ℝ≥0 → Ψ → ℝ) (ψ : Ψ) :
    binaryEigenProcess B ⟨1 / 2, by norm_num, by norm_num⟩ ψ =
      binaryBrownianEigenfunction B ψ (consShift 1 (constZero 2)) := by
  rw [binaryEigenProcess_def, binaryBrownianEigenfunction_def]
  have h12 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) =
      branchUnitInterval 2 (by norm_num) 1 0 := by
    ext; simp
  rw [h12, eigenProcess_branchZero_eq_consShift_constZero]

/-- `eigenProcess m hm B s` is a.e.-measurable for every `s : unitInterval`. -/
theorem aemeasurable_eigenProcess (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) (s : unitInterval) :
    AEMeasurable (eigenProcess m hm B s) P := by
  have heq : eigenProcess m hm B s =
      fun ψ ↦ brownianEigenfunction m hm B ψ (upperLift m hm s) :=
    funext fun ψ ↦ eigenProcess_def m hm B s ψ
  rw [heq]
  exact aemeasurable_brownianEigenfunction m hm hB (upperLift m hm s)

/-- On a complete probability space, `eigenProcess m hm B s` is measurable for every
`s ∈ [0, 1]`. -/
theorem measurable_eigenProcess (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} [P.IsComplete] {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P)
    (s : unitInterval) :
    Measurable (eigenProcess m hm B s) := by
  have heq : eigenProcess m hm B s =
      fun ψ ↦ brownianEigenfunction m hm B ψ (upperLift m hm s) :=
    funext fun ψ ↦ eigenProcess_def m hm B s ψ
  rw [heq]
  exact measurable_brownianEigenfunction m hm hB (upperLift m hm s)

/-- Almost surely, $s \mapsto X_s(\psi)$ is continuous on $[0, 1]$, strictly positive, and lifts
under $\Theta_m$ to $h_B(\psi, \cdot)$. -/
theorem ae_eigenProcess_spec (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P,
      Continuous (fun s : unitInterval ↦ eigenProcess m hm B s ψ) ∧
      (∀ s : unitInterval, 0 < eigenProcess m hm B s ψ) ∧
      ∃ F : SkorokhodAmbiguity m hm,
        (∀ s : unitInterval, F s = eigenProcess m hm B s ψ) ∧
        ∀ x : ShiftSpace m, thetaMap m hm F x = brownianEigenfunction m hm B ψ x := by
  filter_upwards [ae_brownianEigenpair_of_lt_half m hm hB (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with ψ ⟨_, hhold, hpos, _⟩
  let hC : C(ShiftSpace m, ℝ) := ⟨brownianEigenfunction m hm B ψ, hhold.continuous⟩
  let F : SkorokhodAmbiguity m hm := thetaInvMap m hm hC
  have hF_eq (s : unitInterval) : F s = eigenProcess m hm B s ψ := by
    rw [eigenProcess_def]; rfl
  have hcont_F : Continuous F :=
    continuous_thetaInvMap_of_fiberConst hC fun x y hxy ↦
      brownianEigenfunction_fiberConst m hm B ψ hxy
  refine ⟨hcont_F.congr hF_eq, fun s ↦ ?_, F, hF_eq, fun x ↦ ?_⟩
  · rw [eigenProcess_def]; exact hpos _
  · have hθ := DFunLike.congr_fun (thetaMap_thetaInvMap m hm hC) x
    exact hθ

end EigenProcess

/-! ### 3. Stochastic Functional Equation & Main Eigenvalue Quotient Formula -/

section FunctionalEquation

private lemma branchUnitInterval_toNNReal_eq (m : ℕ) (hm : 2 ≤ m) (a : Fin m)
    (s : unitInterval) :
    unitInterval.toNNReal (branchUnitInterval m hm a s) =
      ((a : ℕ) : ℝ≥0) / m + unitInterval.toNNReal s / m := by
  ext
  simp [coe_branchUnitInterval]

/-- Almost-sure $m$-ary stochastic functional equation (`2 ≤ m`): for every $s \in [0, 1]$,
$\sum_{a=0}^{m-1} \exp(B_{a/m + s/m}) X_{a/m + s/m} = \lambda_B X_s$. -/
theorem ae_stochasticFunctionalEq_brownianPotential (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, ∀ s : unitInterval,
      (∑ a : Fin m,
          Real.exp (B (unitInterval.toNNReal (branchUnitInterval m hm a s)) ψ) *
            eigenProcess m hm B (branchUnitInterval m hm a s) ψ) =
        brownianSpectralRadius m hm B ψ * eigenProcess m hm B s ψ := by
  filter_upwards [ae_brownianEigenpair_of_lt_half m hm hB (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with ψ ⟨_, hhold, _, heig, _⟩ s
  let hC : C(ShiftSpace m, ℝ) := ⟨brownianEigenfunction m hm B ψ, hhold.continuous⟩
  have hfib : ∀ x y : ShiftSpace m, baseExpand m hm x = baseExpand m hm y → hC x = hC y :=
    fun _ _ hxy ↦ brownianEigenfunction_fiberConst m hm B ψ hxy
  have hstep := heig (upperLift m hm s)
  rw [ruelleOp_def] at hstep
  rw [eigenProcess_def, ← hstep]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpot_eq : brownianPotential m hm B ψ (consShift a (upperLift m hm s)) =
      B (unitInterval.toNNReal (branchUnitInterval m hm a s)) ψ := by
    rw [brownianPotential_def, baseExpand_consShift, baseExpand_upperLift]
  have heig_branch : eigenProcess m hm B (branchUnitInterval m hm a s) ψ =
      brownianEigenfunction m hm B ψ (consShift a (upperLift m hm s)) := by
    rw [eigenProcess_def]
    have hθ := thetaInvMap_branchUnitInterval_of_fiberConst hC hfib a s
    rw [thetaInvMap_apply] at hθ
    exact hθ
  rw [hpot_eq, heig_branch]

/-- Almost-sure binary stochastic functional equation (`m = 2`): for every $s \in [0, 1]$,
$\exp(B_{s/2}) X_{s/2} + \exp(B_{1/2 + s/2}) X_{1/2 + s/2} = \lambda_B X_s$. -/
theorem ae_binaryStochasticFunctionalEq {Ψ : Type*} [MeasurableSpace Ψ] {P : Measure Ψ}
    {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P, ∀ s : unitInterval,
      Real.exp (B (unitInterval.toNNReal s / 2) ψ) *
          binaryEigenProcess B ⟨(s : ℝ) / 2, div_nonneg s.2.1 zero_le_two, by linarith [s.2.2]⟩ ψ +
        Real.exp (B ((1 : ℝ≥0) / 2 + unitInterval.toNNReal s / 2) ψ) *
          binaryEigenProcess B ⟨1 / 2 + (s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩ ψ =
        binaryBrownianSpectralRadius B ψ * binaryEigenProcess B s ψ := by
  filter_upwards [ae_stochasticFunctionalEq_brownianPotential 2 (by norm_num) hB] with ψ hψ s
  have hs := hψ s
  rw [Fin.sum_univ_two] at hs
  have hb0 : branchUnitInterval 2 (by norm_num) 0 s =
      ⟨(s : ℝ) / 2, div_nonneg s.2.1 zero_le_two, by linarith [s.2.2]⟩ := by
    ext; simp
  have hb1 : branchUnitInterval 2 (by norm_num) 1 s =
      ⟨1 / 2 + (s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩ := by
    ext; simp
  have ht0 : unitInterval.toNNReal (branchUnitInterval 2 (by norm_num) 0 s) =
      unitInterval.toNNReal s / 2 := by
    ext; simp [coe_branchUnitInterval]
  have ht1 : unitInterval.toNNReal (branchUnitInterval 2 (by norm_num) 1 s) =
      (1 : ℝ≥0) / 2 + unitInterval.toNNReal s / 2 := by
    ext; simp [coe_branchUnitInterval]
  rw [ht0, ht1, hb0, hb1] at hs
  simpa only [binaryEigenProcess_def, binaryBrownianSpectralRadius_def] using hs

/-- Almost-sure $m$-ary main eigenvalue ratio identity (`2 ≤ m`, evaluated at $s = 0$):
$\lambda_B = 1 + \sum_{a \in \mathrm{Fin}\,m \setminus \{0\}}
\exp(B_{a/m}) X_{a/m} / X_0$. -/
theorem ae_brownianSpectralRadius_ratio_eq (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    let : NeZero m := ⟨by omega⟩
    ∀ᵐ ψ ∂P,
      brownianSpectralRadius m hm B ψ =
        1 + ∑ a ∈ Finset.univ.erase (0 : Fin m),
          Real.exp (B (((a : ℕ) : ℝ≥0) / m) ψ) *
            (eigenProcess m hm B (branchUnitInterval m hm a 0) ψ /
              eigenProcess m hm B 0 ψ) := by
  have : NeZero m := ⟨by omega⟩
  filter_upwards [ae_stochasticFunctionalEq_brownianPotential m hm hB,
    ae_eigenProcess_spec m hm hB, hB.eval_zero_ae_eq_zero] with ψ hfe ⟨_, hpos, _⟩ hB0
  have h0_pos : 0 < eigenProcess m hm B 0 ψ := hpos 0
  have hs0 := hfe 0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))] at hs0
  have hb0 : branchUnitInterval m hm 0 0 = 0 := by ext; simp
  have ht0 : unitInterval.toNNReal (branchUnitInterval m hm 0 0) = 0 := by simp [hb0]
  rw [ht0, hb0, hB0, Real.exp_zero, one_mul] at hs0
  have hta (a : Fin m) :
      unitInterval.toNNReal (branchUnitInterval m hm a 0) = ((a : ℕ) : ℝ≥0) / m := by
    ext; simp [coe_branchUnitInterval]
  have hdiv := congrArg (fun r : ℝ ↦ r / eigenProcess m hm B 0 ψ) hs0.symm
  rw [mul_div_cancel_right₀ _ h0_pos.ne', add_div, div_self h0_pos.ne', Finset.sum_div] at hdiv
  rw [hdiv]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hta a, mul_div_assoc]

/-- Almost-sure binary main eigenvalue ratio formula (`m = 2`):
$\lambda_B = 1 + \exp(B_{1/2}) X_{1/2} / X_0$. -/
theorem ae_binaryBrownianSpectralRadius_ratio_eq {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P,
      binaryBrownianSpectralRadius B ψ =
        1 + Real.exp (B (1 / 2) ψ) *
          (binaryEigenProcess B ⟨1 / 2, by norm_num, by norm_num⟩ ψ /
            binaryEigenProcess B 0 ψ) := by
  filter_upwards [ae_brownianSpectralRadius_ratio_eq 2 (by norm_num) hB] with ψ hψ
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.sum_singleton] at hψ
  have hb1 : branchUnitInterval 2 (by norm_num) 1 0 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext; simp
  rw [hb1] at hψ
  simpa only [binaryBrownianSpectralRadius_def, binaryEigenProcess_def, Fin.val_one,
    Nat.cast_one, Nat.cast_ofNat] using hψ

/-- Almost-sure $m$-ary quotient-limit representation of $\lambda_B$ (`2 ≤ m`): for each branch
$a \in \mathrm{Fin}\,m$, $X_{a/m} / X_0 = \lim_{n \to \infty}
\mathscr{L}^n(1)(a 0^\infty) / \mathscr{L}^n(1)(0^\infty)$ and
$\lambda_B = 1 + \sum_{a \neq 0} \exp(B_{a/m}) \lim_{n \to \infty}
\mathscr{L}^n(1)(a 0^\infty) / \mathscr{L}^n(1)(0^\infty)$. -/
theorem ae_brownianSpectralRadius_limit_quotient_eq (m : ℕ) (hm : 2 ≤ m) {Ψ : Type*}
    [MeasurableSpace Ψ] {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    let : NeZero m := ⟨by omega⟩
    ∀ᵐ ψ ∂P,
      (∀ a : Fin m,
        Tendsto (fun n : ℕ ↦
            (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1)
                (consShift a (constZero m)) /
              (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1) (constZero m))
          atTop
          (𝓝 (eigenProcess m hm B (branchUnitInterval m hm a 0) ψ /
            eigenProcess m hm B 0 ψ))) ∧
      brownianSpectralRadius m hm B ψ =
        1 + ∑ a ∈ Finset.univ.erase (0 : Fin m),
          Real.exp (B (((a : ℕ) : ℝ≥0) / m) ψ) *
            limUnder atTop (fun n : ℕ ↦
              (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1)
                  (consShift a (constZero m)) /
                (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1) (constZero m)) := by
  have : NeZero m := ⟨by omega⟩
  filter_upwards [ae_brownianEigenpair_of_lt_half m hm hB (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2),
    ae_brownianSpectralRadius_ratio_eq m hm hB] with ψ ⟨hlam_pos, _, hpos, _, hconv, _⟩ hrat
  have hquot (a : Fin m) :
      Tendsto (fun n : ℕ ↦
          (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1)
              (consShift a (constZero m)) /
            (ruelleOp m (brownianPotential m hm B ψ))^[n] (fun _ ↦ 1) (constZero m))
        atTop
        (𝓝 (eigenProcess m hm B (branchUnitInterval m hm a 0) ψ /
          eigenProcess m hm B 0 ψ)) := by
    have hnum := hconv (consShift a (constZero m))
    have hden := hconv (constZero m)
    have hdiv := hnum.div hden (hpos (constZero m)).ne'
    rw [← eigenProcess_branchZero_eq_consShift_constZero, ← eigenProcess_zero_eq_constZero] at hdiv
    refine hdiv.congr fun n ↦ ?_
    have hc_ne : (brownianSpectralRadius m hm B ψ)⁻¹ ^ n ≠ 0 :=
      pow_ne_zero n (inv_ne_zero hlam_pos.ne')
    exact mul_div_mul_left _ _ hc_ne
  refine ⟨hquot, ?_⟩
  rw [hrat]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [(hquot a).limUnder_eq]

/-- Almost-sure binary quotient-limit representation (`m = 2`):
$X_{1/2} / X_0 = \lim_{n \to \infty}
\mathscr{L}^n(1)(1, 0, \dots) / \mathscr{L}^n(1)(0, 0, \dots)$ and
$\lambda_B = 1 + \exp(B_{1/2}) \lim_{n \to \infty}
\mathscr{L}^n(1)(1, 0, \dots) / \mathscr{L}^n(1)(0, 0, \dots)$. -/
theorem ae_binaryBrownianSpectralRadius_limit_quotient_eq {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {B : ℝ≥0 → Ψ → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ψ ∂P,
      Tendsto (fun n : ℕ ↦
          (ruelleOp 2 (binaryBrownianPotential B ψ))^[n] (fun _ ↦ 1)
              (consShift 1 (constZero 2)) /
            (ruelleOp 2 (binaryBrownianPotential B ψ))^[n] (fun _ ↦ 1) (constZero 2))
        atTop
        (𝓝 (binaryEigenProcess B ⟨1 / 2, by norm_num, by norm_num⟩ ψ /
          binaryEigenProcess B 0 ψ)) ∧
      binaryBrownianSpectralRadius B ψ =
        1 + Real.exp (B (1 / 2) ψ) *
          limUnder atTop (fun n : ℕ ↦
            (ruelleOp 2 (binaryBrownianPotential B ψ))^[n] (fun _ ↦ 1)
                (consShift 1 (constZero 2)) /
              (ruelleOp 2 (binaryBrownianPotential B ψ))^[n] (fun _ ↦ 1) (constZero 2)) := by
  filter_upwards [ae_brownianSpectralRadius_limit_quotient_eq 2 (by norm_num) hB] with
    ψ ⟨hquot, hlim⟩
  have hb1 : branchUnitInterval 2 (by norm_num) 1 0 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext; simp
  have hq1 := hquot 1
  rw [hb1] at hq1
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.sum_singleton] at hlim
  have hpot : brownianPotential 2 (by norm_num) B ψ = binaryBrownianPotential B ψ :=
    funext fun x ↦ (binaryBrownianPotential_def B ψ x).symm
  refine ⟨by simpa only [hpot, binaryEigenProcess_def] using hq1, ?_⟩
  simpa only [binaryBrownianSpectralRadius_def, hpot, Fin.val_one, Nat.cast_one,
    Nat.cast_ofNat] using hlim

end FunctionalEquation

/-! ### 4. Section 7 Two-Term Truncation Disproof (`m = 3`) -/

section Section7ErratumCounterexample

/-- For `m = 3` and standard Brownian motion `gluedWienerProcess` on `stdWienerInfinitePi`, the
two-term functional equation omitting the `a = 2` branch fails to hold almost surely. -/
theorem sec7_twoTermFunctionalEq_false_for_three :
    ¬ (∀ᵐ ω ∂stdWienerInfinitePi, ∀ s : unitInterval,
      Real.exp (gluedWienerProcess (unitInterval.toNNReal s / 3) ω) *
          eigenProcess 3 (by norm_num) gluedWienerProcess
            (branchUnitInterval 3 (by norm_num) 0 s) ω +
        Real.exp (gluedWienerProcess ((1 : ℝ≥0) / 3 + unitInterval.toNNReal s / 3) ω) *
          eigenProcess 3 (by norm_num) gluedWienerProcess
            (branchUnitInterval 3 (by norm_num) 1 s) ω =
        brownianSpectralRadius 3 (by norm_num) gluedWienerProcess ω *
          eigenProcess 3 (by norm_num) gluedWienerProcess s ω) := by
  intro hfalse
  have hae : ∀ᵐ ω ∂stdWienerInfinitePi, False := by
    filter_upwards [hfalse,
      ae_stochasticFunctionalEq_brownianPotential 3 (by norm_num)
        isBrownianReal_gluedWienerProcess,
      ae_eigenProcess_spec 3 (by norm_num) isBrownianReal_gluedWienerProcess] with
      ω h2 h3 ⟨_, hpos, _⟩
    have h2_0 := h2 0
    have h3_0 := h3 0
    rw [Fin.sum_univ_three] at h3_0
    have ht0 : unitInterval.toNNReal (branchUnitInterval 3 (by norm_num) 0 0) =
        unitInterval.toNNReal (0 : unitInterval) / 3 := by
      ext; simp [coe_branchUnitInterval]
    have ht1 : unitInterval.toNNReal (branchUnitInterval 3 (by norm_num) 1 0) =
        (1 : ℝ≥0) / 3 + unitInterval.toNNReal (0 : unitInterval) / 3 := by
      ext; simp [coe_branchUnitInterval]
    rw [ht0, ht1, h2_0] at h3_0
    have hterm_pos : 0 <
        Real.exp (gluedWienerProcess
            (unitInterval.toNNReal (branchUnitInterval 3 (by norm_num) 2 0)) ω) *
          eigenProcess 3 (by norm_num) gluedWienerProcess
            (branchUnitInterval 3 (by norm_num) 2 0) ω :=
      mul_pos (Real.exp_pos _) (hpos _)
    linarith
  have h0 : stdWienerInfinitePi Set.univ = 0 := by
    simpa using ae_iff.mp hae
  exact one_ne_zero (measure_univ (μ := stdWienerInfinitePi).symm.trans h0)

/-- For `m = 3` and standard Brownian motion `gluedWienerProcess` on `stdWienerInfinitePi`, the
two-term eigenvalue quotient formula omitting the `a = 2` branch fails to hold almost surely. -/
theorem sec7_twoTermRatio_false_for_three :
    ¬ (∀ᵐ ω ∂stdWienerInfinitePi,
      brownianSpectralRadius 3 (by norm_num) gluedWienerProcess ω =
        1 + Real.exp (gluedWienerProcess ((1 : ℝ≥0) / 3) ω) *
          limUnder atTop (fun n : ℕ ↦
            (ruelleOp 3 (brownianPotential 3 (by norm_num) gluedWienerProcess ω))^[n] (fun _ ↦ 1)
                (consShift 1 (constZero 3)) /
              (ruelleOp 3 (brownianPotential 3 (by norm_num) gluedWienerProcess ω))^[n] (fun _ ↦ 1)
                (constZero 3))) := by
  intro hfalse
  have hae : ∀ᵐ ω ∂stdWienerInfinitePi, False := by
    filter_upwards [hfalse,
      ae_brownianSpectralRadius_ratio_eq 3 (by norm_num) isBrownianReal_gluedWienerProcess,
      ae_brownianSpectralRadius_limit_quotient_eq 3 (by norm_num)
        isBrownianReal_gluedWienerProcess,
      ae_eigenProcess_spec 3 (by norm_num) isBrownianReal_gluedWienerProcess] with
      ω htwo hrat ⟨hquot, _⟩ ⟨_, hpos, _⟩
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hrat
    rw [(hquot 1).limUnder_eq] at htwo
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hrat
    have h2_pos : 0 <
        Real.exp (gluedWienerProcess (((2 : Fin 3).val : ℝ≥0) / 3) ω) *
          (eigenProcess 3 (by norm_num) gluedWienerProcess
              (branchUnitInterval 3 (by norm_num) 2 0) ω /
            eigenProcess 3 (by norm_num) gluedWienerProcess 0 ω) :=
      mul_pos (Real.exp_pos _) (div_pos (hpos _) (hpos 0))
    linarith
  have h0 : stdWienerInfinitePi Set.univ = 0 := by
    simpa using ae_iff.mp hae
  exact one_ne_zero (measure_univ (μ := stdWienerInfinitePi).symm.trans h0)

end Section7ErratumCounterexample

end Papers.arxiv_1603_00857
