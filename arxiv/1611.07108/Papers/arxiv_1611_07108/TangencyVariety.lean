module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Tien-Son Pham, Nguyen Van
   Tuyen, "On the existence of Pareto solutions for polynomial vector optimization problems",
   arXiv:1611.07108, https://arxiv.org/abs/1611.07108, DOI:
   https://doi.org/10.1007/s10107-018-1271-7. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_1611_07108.Preliminaries
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Tangency Varieties and Fritz–John Sphere Optimality

Formalizes the definitions of regular/critical values, the tangency variety $\Gamma(f)$,
tangency values at infinity $T_\infty(f)$, the Fritz–John optimality condition on sphere-constrained
extended sublevel sets, and Lemma 3.1 under standard Lean axioms for Do Sang Kim, Tien-Son Pham,
and Nguyen Van Tuyen, *On the existence of Pareto solutions for polynomial vector optimization
problems* (`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.IsRegularValue`,
  `Papers.arxiv_1611_07108.criticalValues`,
  `Papers.arxiv_1611_07108.tangencyVariety`,
  `Papers.arxiv_1611_07108.tangencyValuesAtInf`: regular/critical values, tangency variety
  $\Gamma(f)$, and tangency values at infinity $T_\infty(f)$.
- `Papers.arxiv_1611_07108.exists_mem_tangencyVariety_sphere_sublevel`: reusable Fritz–John
  optimality condition for sphere-constrained extended-sublevel Pareto optima of $C^1$ maps.
- `Papers.arxiv_1611_07108.lemma_3_1`: nonemptiness, unboundedness, and semi-algebraicity of
  $\Gamma(f)$.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`:
- Section 3.2 (lines 287–311): Regular and critical values, Definition 3.2, Lemma 3.1.
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology
open scoped Manifold

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

section TangencyDefs

variable {n m : ℕ}

/-- A point $t \in \mathbb{R}^m$ is a **regular value** of $f \colon \mathbb{R}^n \to \mathbb{R}^m$
if $Df(x)$ is surjective at every $x \in f^{-1}(t)$, specialized from `TauCeti.IsRegularValue`. -/
def IsRegularValue (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : Prop :=
  TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f t

theorem isRegularValue_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) :
    IsRegularValue f t =
      TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f t :=
  rfl

@[simp, grind =]
theorem isRegularValue_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {t : EuclideanSpace ℝ (Fin m)} :
    IsRegularValue f t ↔ ∀ x ∈ f ⁻¹' {t}, Function.Surjective (fderiv ℝ f x) := by
  simp only [IsRegularValue, TauCeti.isRegularValue_iff,
    TauCeti.isRegularPoint_iff_surjective_fderiv, mem_preimage, mem_singleton_iff]

theorem isRegularValue_iff_preimage_eq_empty_or
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    IsRegularValue f t ↔ f ⁻¹' {t} = ∅ ∨ ∀ x ∈ f ⁻¹' {t}, Function.Surjective (fderiv ℝ f x) := by
  rw [isRegularValue_iff]
  constructor
  · exact fun h ↦ Or.inr h
  · rintro (hemp | hsurj) x hx
    · rw [hemp] at hx; exact hx.elim
    · exact hsurj x hx

/-- The set of **critical values**
$K_0(f) = \{t \in \mathbb{R}^m \mid \neg \mathrm{IsRegularValue}\,f\,t\}$. -/
def criticalValues (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {t | ¬ IsRegularValue f t}

theorem criticalValues_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    criticalValues f = {t | ¬ IsRegularValue f t} := rfl

@[simp, grind =]
theorem mem_criticalValues_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ criticalValues f ↔ ¬ IsRegularValue f t := Iff.rfl

theorem criticalValues_eq_image (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    criticalValues f = f '' {x | ¬ Function.Surjective (fderiv ℝ f x)} := by
  ext t
  simp only [mem_criticalValues_iff, isRegularValue_iff, mem_preimage, mem_singleton_iff,
    not_forall, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, hfx, hns⟩ ↦ ⟨x, hns, hfx⟩, fun ⟨x, hns, hfx⟩ ↦ ⟨x, hfx, hns⟩⟩

/-- The **tangency variety** of $f \colon \mathbb{R}^n \to \mathbb{R}^m$,
$\Gamma(f) = \{x \in \mathbb{R}^n \mid \exists (\lambda, \mu) \in (\mathbb{R}^m \times \mathbb{R})
\setminus \{0\},\; \sum_{i=1}^m \lambda_i \nabla f_i(x) + \mu x = 0\}$. -/
def tangencyVariety (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ (lam : Fin m → ℝ) (μ : ℝ),
    (lam ≠ 0 ∨ μ ≠ 0) ∧ ∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x + μ • x = 0}

theorem tangencyVariety_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    tangencyVariety f = {x | ∃ (lam : Fin m → ℝ) (μ : ℝ),
      (lam ≠ 0 ∨ μ ≠ 0) ∧ ∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x + μ • x = 0} := rfl

@[simp, grind =]
theorem mem_tangencyVariety_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ tangencyVariety f ↔ ∃ (lam : Fin m → ℝ) (μ : ℝ),
      (lam ≠ 0 ∨ μ ≠ 0) ∧ ∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x + μ • x = 0 := Iff.rfl

/-- The set of **tangency values (at infinity)** of $f$:
$T_\infty(f) = \{t \in \mathbb{R}^m \mid \exists \{x^k\} \subset \Gamma(f),\; \|x^k\| \to +\infty
\text{ and } f(x^k) \to t\}$. -/
def tangencyValuesAtInf (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ k, x k ∈ tangencyVariety f) ∧
    Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 t)}

theorem tangencyValuesAtInf_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    tangencyValuesAtInf f = {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, x k ∈ tangencyVariety f) ∧
      Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 t)} := rfl

@[simp, grind =]
theorem mem_tangencyValuesAtInf_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ tangencyValuesAtInf f ↔ ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, x k ∈ tangencyVariety f) ∧
      Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) := Iff.rfl

end TangencyDefs

/-! ### 3. Fritz–John Necessary Condition on Sphere-Constrained Sublevel Sets -/

section FritzJohnPenalty

private lemma hasDerivAt_posPartSq (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2 / 2) (max 0 s) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ δ : ℝ, δ ≠ 0 →
      ‖δ⁻¹ * ((max 0 (s + δ)) ^ 2 / 2 - (max 0 s) ^ 2 / 2) - max 0 s‖ ≤ |δ| / 2 := by
    intro δ hδ
    rw [Real.norm_eq_abs]
    by_cases hs : 0 ≤ s <;> by_cases hsδ : 0 ≤ s + δ
    · rw [max_eq_right hsδ, max_eq_right hs]
      have hid : δ⁻¹ * ((s + δ) ^ 2 / 2 - s ^ 2 / 2) - s = δ / 2 := by
        field_simp [hδ]; ring
      rw [hid, abs_div, abs_two]
    · push Not at hsδ
      rw [max_eq_left hsδ.le, max_eq_right hs]
      have hneg : δ < 0 := by linarith
      have hid2 : δ⁻¹ * ((0 : ℝ) ^ 2 / 2 - s ^ 2 / 2) - s =
          (-s ^ 2 - 2 * s * δ) / (2 * δ) := by
        field_simp [hδ]; ring
      have hnum : |(-s ^ 2 - 2 * s * δ)| ≤ δ ^ 2 := by
        have h1 : (-s ^ 2 - 2 * s * δ) = δ ^ 2 - (s + δ) ^ 2 := by ring
        rw [h1, abs_le]
        have hs2 : 0 ≤ (s + δ) ^ 2 := sq_nonneg _
        have hlt : (s + δ) ^ 2 ≤ δ ^ 2 := by nlinarith
        constructor <;> linarith
      rw [hid2, abs_div, abs_mul, abs_two, abs_of_neg hneg]
      have hden : 0 < 2 * (-δ) := by linarith
      have h1 : |(-s ^ 2 - 2 * s * δ)| / (2 * -δ) ≤ δ ^ 2 / (2 * -δ) :=
        div_le_div_of_nonneg_right hnum hden.le
      have h2 : δ ^ 2 / (2 * -δ) = (-δ) / 2 := by field_simp [hδ]
      linarith [h1, h2]
    · push Not at hs
      rw [max_eq_right hsδ, max_eq_left hs.le]
      have hpos : 0 < δ := by linarith
      have hid : δ⁻¹ * ((s + δ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) - 0 = (s + δ) ^ 2 / (2 * δ) := by
        field_simp [hδ]; ring
      rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * δ),
        abs_of_nonneg (sq_nonneg _), abs_of_pos hpos]
      have hsq : (s + δ) ^ 2 ≤ δ ^ 2 := by nlinarith
      calc (s + δ) ^ 2 / (2 * δ) ≤ δ ^ 2 / (2 * δ) := by gcongr
        _ = δ / 2 := by field_simp [hpos.ne']
    · push Not at hs hsδ
      rw [max_eq_left hsδ.le, max_eq_left hs.le]
      simp only [sub_self, mul_zero, abs_zero]
      positivity
  exact Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε)),
      self_mem_nhdsWithin] with δ hδ (hδne : δ ≠ 0)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
    rw [dist_eq_norm, smul_eq_mul, Real.norm_eq_abs]
    exact (hbound δ hδne).trans_lt (by linarith)

private lemma hasFDerivAt_quartic_sub {n : ℕ} (yStar x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - yStar‖ ^ 4 / 4)
      ((‖x - yStar‖ ^ 2) • innerSL ℝ (x - yStar)) x := by
  have hnormsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - yStar‖ ^ 2)
      (2 • innerSL ℝ (x - yStar)) x := by
    have hcomp := (hasStrictFDerivAt_norm_sq (x - yStar)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const yStar)
    simpa [Function.comp_def] using hcomp
  have hpow := (hasDerivAt_pow 2 (‖x - yStar‖ ^ 2)).comp_hasFDerivAt x hnormsq
  have hdiv := hpow.const_mul (4⁻¹ : ℝ)
  convert hdiv using 1
  · ext y; dsimp [Function.comp_def]; ring
  · ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring

private lemma hasFDerivAt_sphere_sq_sq {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - R ^ 2) ^ 2 / 4)
      (((‖x‖ ^ 2 - R ^ 2)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 - R ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (R ^ 2)
  have h2 := ((hasDerivAt_pow 2 (‖x‖ ^ 2 - R ^ 2)).comp_hasFDerivAt x h1).const_mul (4⁻¹ : ℝ)
  convert h2 using 1
  · ext y; dsimp [Function.comp_def]; ring
  · ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring

/-- **Reusable Fritz–John necessary optimality condition** on sphere-constrained extended
sublevel sets: if $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is $C^1$, $m \ge 1$,
$\bar t \in (\mathbb{R} \cup \{+\infty\})^m$, and $x_0 \in \mathbb{R}^n$ has $\|x_0\| > 0$
and $f(x_0) \le \bar t$, then there exists $y \in \mathbb{R}^n$ with $\|y\| = \|x_0\|$,
$f(y) \le \bar t$, $y$ Pareto efficient on $\{x \mid \|x\| = \|x_0\| \wedge f(x) \le \bar t\}$,
and $y \in \Gamma(f)$. -/
theorem exists_mem_tangencyVariety_sphere_sublevel {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) (hm : 1 ≤ m) (tbar : Fin m → WithTop ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_pos : 0 < ‖x₀‖) (hx₀_le : euclidLETop (f x₀) tbar) :
    ∃ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ = ‖x₀‖ ∧ euclidLETop (f y) tbar ∧
      Multiobjective.IsEfficient
        {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = ‖x₀‖ ∧ euclidLETop (f x) tbar}
        (fun x ↦ (f x).ofLp) y ∧
      y ∈ tangencyVariety f := by
  let R : ℝ := ‖x₀‖
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = R ∧ euclidLETop (f x) tbar}
  have hf_cont : Continuous f := hf.continuous
  have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R ∩
      f ⁻¹' {z : EuclideanSpace ℝ (Fin m) | euclidLETop z tbar} := by
    ext x; simp [S]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) R).inter_right
      ((isClosed_setOf_euclidLETop tbar).preimage hf_cont)
  have hx₀S : x₀ ∈ S := ⟨rfl, hx₀_le⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin m, f x i
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦ (coordCLM m i).continuous.comp hf_cont
  obtain ⟨yStar, hyStar_S, hyStar_min⟩ := hS_compact.exists_isMinOn ⟨x₀, hx₀S⟩ hg_cont.continuousOn
  have hyStar_eff :
      Multiobjective.IsEfficient S (fun x ↦ (f x).ofLp) yStar := by
    refine Multiobjective.isEfficient_of_isMinOn_weightedObj hyStar_S (w := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) ?_
    intro x hx
    simpa [Multiobjective.weightedObj_apply, g] using hyStar_min hx
  have hf_comp : ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ f x i) := fun i ↦
    (coordCLM m i).contDiff.comp hf
  have hf_diff : ∀ i : Fin m, Differentiable ℝ (fun x ↦ f x i) := fun i ↦
    (hf_comp i).differentiable one_ne_zero
  have hgrad_cont : ∀ i : Fin m, Continuous fun x ↦ gradient (fun y ↦ f y i) x := fun i ↦ by
    have hf' := (hf_comp i).continuous_fderiv one_ne_zero
    have hdual : (fun x ↦ gradient (fun y ↦ f y i) x) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun y ↦ f y i) x) := rfl
    rw [hdual]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hf'
  let h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    match tbar i with
    | ⊤ => 0
    | (r : ℝ) => f x i - r
  have hh_diff : ∀ i x, DifferentiableAt ℝ (h i) x := fun i x ↦ by
    dsimp [h]
    cases tbar i with
    | top => exact differentiableAt_const 0
    | coe r => exact (hf_diff i x).sub_const r
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ continuous_iff_continuousAt.mpr fun x ↦
    (hh_diff i x).continuousAt
  have hh_grad : ∀ i x, HasGradientAt (h i)
      (match tbar i with | ⊤ => 0 | (_ : ℝ) => gradient (fun y ↦ f y i) x) x := fun i x ↦ by
    dsimp [h]
    cases tbar i with
    | top =>
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hasFDerivAt_const (0 : ℝ) x
    | coe r =>
      have hg0 : HasGradientAt (fun y ↦ f y i) (gradient (fun y ↦ f y i) x) x :=
        (hf_diff i x).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg0 ⊢
      exact hg0.sub_const r
  let σ : ℝ → ℝ := fun s ↦ (max 0 s) ^ 2 / 2
  have hσ_cont : Continuous σ := (continuous_const.max continuous_id).pow 2 |>.div_const 2
  let P : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun l x ↦
    g x + ‖x - yStar‖ ^ 4 / 4 +
      (l : ℝ) * ∑ i : Fin m, σ (h i x) +
      (l : ℝ) * ((‖x‖ ^ 2 - R ^ 2) ^ 2 / 4)
  have hP_cont : ∀ l : ℕ, Continuous (P l) := fun l ↦ by
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ g x + ‖x - yStar‖ ^ 4 / 4 :=
      hg_cont.add (((continuous_id.sub continuous_const).norm.pow 4).div_const 4)
    have h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (l : ℝ) * ∑ i : Fin m, σ (h i x) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hσ_cont.comp (hh_cont i))
    have h3 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        (l : ℝ) * ((‖x‖ ^ 2 - R ^ 2) ^ 2 / 4) :=
      continuous_const.mul ((((continuous_norm.pow 2).sub continuous_const).pow 2).div_const 4)
    exact (h1.add h2).add h3
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall yStar 1
  have hB_compact : IsCompact B := isCompact_closedBall yStar 1
  have hP_yStar : ∀ l, P l yStar = g yStar := fun l ↦ by
    have hσ0 : ∀ i, σ (h i yStar) = 0 := fun i ↦ by
      have hle := hyStar_S.2 i
      dsimp [σ, h]
      cases htbar : tbar i with
      | top => simp
      | coe r =>
        rw [htbar, WithTop.coe_le_coe] at hle
        rw [max_eq_left (sub_nonpos.mpr hle)]
        ring
    simp [P, hσ0, hyStar_S.1]
  have hmin_l : ∀ l : ℕ, ∃ z ∈ B, IsMinOn (P l) B z := fun l ↦
    hB_compact.exists_isMinOn ⟨yStar, Metric.mem_closedBall_self zero_le_one⟩
      (hP_cont l).continuousOn
  choose z hzB hzmin using hmin_l
  have hz_tendsto : Tendsto z atTop (𝓝 yStar) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ l in atTop, z l ∈ B ∩ {x | ε ≤ dist x yStar} := by
      refine hnot.mono fun l hl ↦ ⟨hzB l, ?_⟩
      push Not at hl
      exact hl
    obtain ⟨zHat, ⟨hzHat_B, hzHat_dist⟩, φ, hφ, hφ_lim⟩ :=
      (hB_compact.inter_right (isClosed_le continuous_const
        (continuous_id.dist continuous_const))).tendsto_subseq' hfreq
    have hle_yStar : ∀ k, P (φ k) (z (φ k)) ≤ g yStar := fun k ↦ by
      rw [← hP_yStar (φ k)]
      exact hzmin (φ k) (Metric.mem_closedBall_self zero_le_one)
    have hpen_le : ∀ k, (φ k : ℝ) * (∑ i : Fin m, σ (h i (z (φ k))) +
        (‖z (φ k)‖ ^ 2 - R ^ 2) ^ 2 / 4) ≤ g yStar - g (z (φ k)) := fun k ↦ by
      have h0 : 0 ≤ ‖z (φ k) - yStar‖ ^ 4 / 4 := by positivity
      have hk := hle_yStar k
      dsimp only [P] at hk
      linarith
    have hg_bound : ∃ M : ℝ, ∀ k, g yStar - g (z (φ k)) ≤ M := by
      obtain ⟨u, _, hu⟩ := hB_compact.exists_isMaxOn ⟨yStar, Metric.mem_closedBall_self zero_le_one⟩
        (continuous_const.sub hg_cont).continuousOn
      exact ⟨g yStar - g u, fun k ↦ hu (hzB (φ k))⟩
    obtain ⟨M, hM⟩ := hg_bound
    have hpen_zero : Tendsto (fun k ↦ ∑ i : Fin m, σ (h i (z (φ k))) +
        (‖z (φ k)‖ ^ 2 - R ^ 2) ^ 2 / 4) atTop (𝓝 0) := by
      have hle_div : ∀ᶠ k in atTop,
          ∑ i : Fin m, σ (h i (z (φ k))) + (‖z (φ k)‖ ^ 2 - R ^ 2) ^ 2 / 4 ≤
            M / (φ k : ℝ) := by
        filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk
        have hkpos : (0 : ℝ) < (φ k : ℝ) := by exact_mod_cast hk
        exact (le_div_iff₀' hkpos).mpr ((hpen_le k).trans (hM k))
      have hdiv_zero : Tendsto (fun k : ℕ ↦ M / (φ k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      have hnonneg : ∀ k, 0 ≤ ∑ i : Fin m, σ (h i (z (φ k))) +
          (‖z (φ k)‖ ^ 2 - R ^ 2) ^ 2 / 4 := fun k ↦ by
        refine add_nonneg (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (by norm_num))
          (by positivity)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
        (Eventually.of_forall hnonneg) hle_div
    have hpen_lim : Tendsto (fun k ↦ ∑ i : Fin m, σ (h i (z (φ k))) +
        (‖z (φ k)‖ ^ 2 - R ^ 2) ^ 2 / 4) atTop
        (𝓝 (∑ i : Fin m, σ (h i zHat) + (‖zHat‖ ^ 2 - R ^ 2) ^ 2 / 4)) :=
      ((continuous_finsetSum Finset.univ fun i _ ↦ hσ_cont.comp (hh_cont i)).add
        ((((continuous_norm.pow 2).sub continuous_const).pow 2).div_const 4)
        ).continuousAt.tendsto.comp hφ_lim
    have hpen_eq0 : ∑ i : Fin m, σ (h i zHat) + (‖zHat‖ ^ 2 - R ^ 2) ^ 2 / 4 = 0 :=
      tendsto_nhds_unique hpen_lim hpen_zero
    have hσ_nonneg : ∀ i, 0 ≤ σ (h i zHat) := fun i ↦ div_nonneg (sq_nonneg _) (by norm_num)
    have hsq_nonneg : 0 ≤ (‖zHat‖ ^ 2 - R ^ 2) ^ 2 / 4 := by positivity
    have hsum_σ0 : ∑ i : Fin m, σ (h i zHat) = 0 := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, σ (h i zHat) := Finset.sum_nonneg fun i _ ↦ hσ_nonneg i
      linarith
    have hsq0 : (‖zHat‖ ^ 2 - R ^ 2) ^ 2 / 4 = 0 := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, σ (h i zHat) := Finset.sum_nonneg fun i _ ↦ hσ_nonneg i
      linarith
    have hzHat_norm : ‖zHat‖ = R := by
      have hsq : ‖zHat‖ ^ 2 = R ^ 2 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination 4 * hsq0))
      have h0 : 0 ≤ R := norm_nonneg x₀
      nlinarith [norm_nonneg zHat]
    have hzHat_le : euclidLETop (f zHat) tbar := fun i ↦ by
      have hi0 : σ (h i zHat) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hσ_nonneg j) |>.mp hsum_σ0 i (Finset.mem_univ i)
      dsimp [σ, h] at hi0 ⊢
      cases htbar : tbar i with
      | top => simp
      | coe r =>
        rw [htbar] at hi0
        have hmax0 : max 0 (f zHat i - r) = 0 := sq_eq_zero_iff.mp (by linear_combination 2 * hi0)
        have hle0 : f zHat i - r ≤ 0 := max_eq_left_iff.mp hmax0
        exact WithTop.coe_le_coe.mpr (sub_nonpos.mp hle0)
    have hzHat_S : zHat ∈ S := ⟨hzHat_norm, hzHat_le⟩
    have hg_le : g zHat + ‖zHat - yStar‖ ^ 4 / 4 ≤ g yStar := by
      have hlim_g : Tendsto (fun k ↦ g (z (φ k)) + ‖z (φ k) - yStar‖ ^ 4 / 4) atTop
          (𝓝 (g zHat + ‖zHat - yStar‖ ^ 4 / 4)) :=
        (hg_cont.add (((continuous_id.sub continuous_const).norm.pow 4).div_const 4)
          ).continuousAt.tendsto.comp hφ_lim
      refine le_of_tendsto hlim_g (Eventually.of_forall fun k ↦ ?_)
      have hk := hle_yStar k
      have hpen_nn : 0 ≤ (φ k : ℝ) * ∑ i : Fin m, σ (h i (z (φ k))) +
          (φ k : ℝ) * ((‖z (φ k)‖ ^ 2 - R ^ 2) ^ 2 / 4) := by
        refine add_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (by norm_num)))
          (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      dsimp only [P] at hk
      linarith
    have hnorm4 : ‖zHat - yStar‖ ^ 4 / 4 ≤ 0 := by
      have hyStar_le : g yStar ≤ g zHat := hyStar_min hzHat_S
      linarith
    have hdist0 : dist zHat yStar = 0 := by
      rw [dist_eq_norm]
      have hpow0 : ‖zHat - yStar‖ ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
      exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linear_combination hpow0))
    have hge_eps : ε ≤ dist zHat yStar := hzHat_dist
    linarith
  have hev_ball : ∀ᶠ l in atTop, z l ∈ Metric.ball yStar 1 :=
    hz_tendsto.eventually (Metric.ball_mem_nhds yStar zero_lt_one)
  have hstat : ∀ᶠ l : ℕ in atTop,
      (∑ i : Fin m, (1 + (l : ℝ) * (match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l)))) •
          gradient (fun y ↦ f y i) (z l) +
        ((l : ℝ) * (‖z l‖ ^ 2 - R ^ 2)) • (z l)) +
      (‖z l - yStar‖ ^ 2) • (z l - yStar) = 0 := by
    filter_upwards [hev_ball] with l hl_ball
    have hloc : IsLocalMin (P l) (z l) :=
      (hzmin l).isLocalMin (mem_nhds_iff.mpr
        ⟨Metric.ball yStar 1, Metric.ball_subset_closedBall, Metric.isOpen_ball, hl_ball⟩)
    have hP_fderiv : HasFDerivAt (P l) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((∑ i : Fin m, (1 + (l : ℝ) * (match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l)))) •
            gradient (fun y ↦ f y i) (z l) +
          ((l : ℝ) * (‖z l‖ ^ 2 - R ^ 2)) • (z l)) +
        (‖z l - yStar‖ ^ 2) • (z l - yStar))) (z l) := by
      have hg_d : HasFDerivAt g
          (InnerProductSpace.toDual ℝ _ (∑ i : Fin m, gradient (fun y ↦ f y i) (z l))) (z l) := by
        have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
          (hf_diff i (z l)).hasGradientAt.hasFDerivAt
        have hg_eq : g = ∑ i : Fin m, fun x ↦ f x i := by
          ext x
          simp [g]
        rw [hg_eq]
        convert hsum using 1
        rw [map_sum]
      have hq_d := hasFDerivAt_quartic_sub yStar (z l)
      have hpen1_d : HasFDerivAt (fun x ↦ (l : ℝ) * ∑ i : Fin m, σ (h i x))
          (InnerProductSpace.toDual ℝ _ (∑ i : Fin m, ((l : ℝ) *
            (match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l)))) •
              gradient (fun y ↦ f y i) (z l))) (z l) := by
        have hterm : ∀ i : Fin m, HasFDerivAt (fun x ↦ σ (h i x))
            (InnerProductSpace.toDual ℝ _
              ((match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l))) •
                gradient (fun y ↦ f y i) (z l))) (z l) := fun i ↦ by
          have hσ_d := (hasDerivAt_posPartSq (h i (z l))).comp_hasFDerivAt (z l)
            (hh_grad i (z l)).hasFDerivAt
          have hσ_fn : (fun x ↦ σ (h i x)) = (fun t ↦ max 0 t ^ 2 / 2) ∘ h i := rfl
          rw [hσ_fn]
          convert hσ_d using 1
          ext v
          simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
            smul_eq_mul, inner_smul_left, starRingEnd_apply, star_trivial]
          cases tbar i <;> simp
        have hsum := (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (l : ℝ)
        have hpen_eq : (fun x ↦ (l : ℝ) * ∑ i : Fin m, σ (h i x)) =
            fun x ↦ (l : ℝ) * (∑ i : Fin m, fun y ↦ σ (h i y)) x := by
          ext x; simp
        rw [hpen_eq]
        convert hsum using 1
        simp only [map_sum, map_smul, Finset.smul_sum, mul_smul]
      have hpen2_d : HasFDerivAt (fun x ↦ (l : ℝ) * ((‖x‖ ^ 2 - R ^ 2) ^ 2 / 4))
          (InnerProductSpace.toDual ℝ _ (((l : ℝ) * (‖z l‖ ^ 2 - R ^ 2)) • z l)) (z l) := by
        have h := (hasFDerivAt_sphere_sq_sq R (z l)).const_mul (l : ℝ)
        convert h using 1
        ext v
        simp [smul_smul, mul_assoc]
      have htot := ((hg_d.add hq_d).add hpen1_d).add hpen2_d
      convert htot using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, add_apply,
        Pi.smul_apply, smul_eq_mul, inner_add_left, sum_inner, inner_smul_left,
        starRingEnd_apply, star_trivial, innerSL_apply_apply]
      have hsum_eq :
          ∑ i : Fin m, (1 + (l : ℝ) * (match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l)))) *
            inner ℝ (gradient (fun y ↦ f y i) (z l)) v =
          ∑ i : Fin m, inner ℝ (gradient (fun y ↦ f y i) (z l)) v +
            ∑ i : Fin m, (l : ℝ) * (match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l))) *
              inner ℝ (gradient (fun y ↦ f y i) (z l)) v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum_eq]
      ring
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      ((hloc.hasFDerivAt_eq_zero hP_fderiv).trans (map_zero _).symm)
  let lamTilde : ℕ → Fin m → ℝ := fun l i ↦
    1 + (l : ℝ) * (match tbar i with | ⊤ => 0 | (_ : ℝ) => max 0 (h i (z l)))
  let muTilde : ℕ → ℝ := fun l ↦ (l : ℝ) * (‖z l‖ ^ 2 - R ^ 2)
  let N : ℕ → ℝ := fun l ↦ √(∑ i : Fin m, lamTilde l i ^ 2 + muTilde l ^ 2)
  have hlamTilde_ge_one : ∀ l i, 1 ≤ lamTilde l i := fun l i ↦ by
    dsimp [lamTilde]
    cases tbar i with
    | top => simp
    | coe r =>
      have : 0 ≤ (l : ℝ) * max 0 (h i (z l)) := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
      linarith
  have hN_ge_one : ∀ l, 1 ≤ N l := fun l ↦ by
    let i₀ : Fin m := ⟨0, hm⟩
    have hsq_ge : 1 ≤ ∑ i : Fin m, lamTilde l i ^ 2 + muTilde l ^ 2 := by
      have h1 : 1 ≤ lamTilde l i₀ ^ 2 := by nlinarith [hlamTilde_ge_one l i₀]
      have hsum_ge : lamTilde l i₀ ^ 2 ≤ ∑ i : Fin m, lamTilde l i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (lamTilde l i)) (Finset.mem_univ i₀)
      linarith [sq_nonneg (muTilde l)]
    exact Real.one_le_sqrt.mpr hsq_ge
  let w : ℕ → EuclideanSpace ℝ (Fin (m + 1)) := fun l ↦
    WithLp.toLp 2 (Fin.snoc (fun i ↦ lamTilde l i / N l) (muTilde l / N l))
  have hw_sphere : ∀ l, w l ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun l ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    have hN_pos : 0 < N l := lt_of_lt_of_le zero_lt_one (hN_ge_one l)
    have hsq : ‖w l‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m, (w l) i.castSucc = lamTilde l i / N l := fun i ↦ by
        simp [w, Fin.snoc_castSucc]
      have hlast : (w l) (Fin.last m) = muTilde l / N l := by simp [w, Fin.snoc_last]
      simp_rw [hcast, hlast, div_pow, ← Finset.sum_div, ← add_div]
      have hNsq : (∑ i : Fin m, lamTilde l i ^ 2 + muTilde l ^ 2) = (N l) ^ 2 :=
        (Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))).symm
      rw [hNsq]
      exact div_self (pow_ne_zero 2 hN_pos.ne')
    nlinarith [norm_nonneg (w l)]
  obtain ⟨wHat, hwHat_sphere, ψ, hψ, hψ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).tendsto_subseq hw_sphere
  let lamHat : Fin m → ℝ := fun i ↦ wHat i.castSucc
  let muHat : ℝ := wHat (Fin.last m)
  have hwHat_ne : lamHat ≠ 0 ∨ muHat ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hwHat0 : wHat = 0 := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact hzero.2
      · exact congrFun hzero.1 i
    rw [Metric.mem_sphere, dist_zero_right, hwHat0, norm_zero] at hwHat_sphere
    norm_num at hwHat_sphere
  have hsum_tendsto : Tendsto (fun k ↦
      ∑ i : Fin m, (w (ψ k) i.castSucc) • gradient (fun y ↦ f y i) (z (ψ k)) +
        (w (ψ k) (Fin.last m)) • z (ψ k)) atTop
      (𝓝 (∑ i : Fin m, lamHat i • gradient (fun y ↦ f y i) yStar + muHat • yStar)) := by
    have hzψ : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝 yStar) :=
      hz_tendsto.comp hψ.tendsto_atTop
    have hlam_lim : ∀ i : Fin m, Tendsto (fun k ↦ w (ψ k) i.castSucc) atTop (𝓝 (lamHat i)) :=
      fun i ↦ ((coordCLM (m + 1) i.castSucc).continuous.tendsto wHat).comp hψ_lim
    have hmu_lim : Tendsto (fun k ↦ w (ψ k) (Fin.last m)) atTop (𝓝 muHat) :=
      ((coordCLM (m + 1) (Fin.last m)).continuous.tendsto wHat).comp hψ_lim
    have hgrad_lim : ∀ i : Fin m,
        Tendsto (fun k ↦ gradient (fun y ↦ f y i) (z (ψ k))) atTop
          (𝓝 (gradient (fun y ↦ f y i) yStar)) :=
      fun i ↦ (hgrad_cont i).continuousAt.tendsto.comp hzψ
    exact (tendsto_finsetSum Finset.univ fun i _ ↦ (hlam_lim i).smul (hgrad_lim i)).add
      (hmu_lim.smul hzψ)
  have hsum_zero : Tendsto (fun k ↦
      ∑ i : Fin m, (w (ψ k) i.castSucc) • gradient (fun y ↦ f y i) (z (ψ k)) +
        (w (ψ k) (Fin.last m)) • z (ψ k)) atTop (𝓝 0) := by
    have hnorm_bound : ∀ᶠ k in atTop,
        ‖∑ i : Fin m, (w (ψ k) i.castSucc) • gradient (fun y ↦ f y i) (z (ψ k)) +
          (w (ψ k) (Fin.last m)) • z (ψ k)‖ ≤ ‖z (ψ k) - yStar‖ ^ 3 := by
      filter_upwards [hψ.tendsto_atTop.eventually hev_ball,
        hψ.tendsto_atTop.eventually hstat] with k _ hk_stat
      have hN_pos : 0 < N (ψ k) := lt_of_lt_of_le zero_lt_one (hN_ge_one (ψ k))
      have hdiv :
          ∑ i : Fin m, (w (ψ k) i.castSucc) • gradient (fun y ↦ f y i) (z (ψ k)) +
            (w (ψ k) (Fin.last m)) • z (ψ k) =
          (N (ψ k))⁻¹ •
            (∑ i : Fin m, lamTilde (ψ k) i • gradient (fun y ↦ f y i) (z (ψ k)) +
              muTilde (ψ k) • z (ψ k)) := by
        simp only [w, Fin.snoc_castSucc, Fin.snoc_last, smul_add, Finset.smul_sum, smul_smul,
          inv_mul_eq_div]
      have hneg :
          ∑ i : Fin m, lamTilde (ψ k) i • gradient (fun y ↦ f y i) (z (ψ k)) +
            muTilde (ψ k) • z (ψ k) =
          -((‖z (ψ k) - yStar‖ ^ 2) • (z (ψ k) - yStar)) := by
        dsimp only [lamTilde, muTilde]
        exact eq_neg_of_add_eq_zero_left hk_stat
      rw [hdiv, hneg, smul_neg, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
        Real.norm_of_nonneg (sq_nonneg _)]
      have hinv_le : (N (ψ k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hN_ge_one (ψ k))
      have hpow : ‖z (ψ k) - yStar‖ ^ 2 * ‖z (ψ k) - yStar‖ = ‖z (ψ k) - yStar‖ ^ 3 := by ring
      calc (N (ψ k))⁻¹ * (‖z (ψ k) - yStar‖ ^ 2 * ‖z (ψ k) - yStar‖)
          ≤ 1 * ‖z (ψ k) - yStar‖ ^ 3 := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = ‖z (ψ k) - yStar‖ ^ 3 := one_mul _
    have hpow3_zero : Tendsto (fun k ↦ ‖z (ψ k) - yStar‖ ^ 3) atTop (𝓝 0) := by
      have hzψ : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝 yStar) :=
        hz_tendsto.comp hψ.tendsto_atTop
      have hsub0 : Tendsto (fun k ↦ z (ψ k) - yStar) atTop (𝓝 (yStar - yStar)) :=
        hzψ.sub tendsto_const_nhds
      rw [sub_self] at hsub0
      have h0 : Tendsto (fun k ↦ ‖z (ψ k) - yStar‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hsub0
      simpa using h0.pow 3
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound hpow3_zero
  have heq0 : ∑ i : Fin m, lamHat i • gradient (fun y ↦ f y i) yStar + muHat • yStar = 0 :=
    tendsto_nhds_unique hsum_tendsto hsum_zero
  exact ⟨yStar, hyStar_S.1, hyStar_S.2, hyStar_eff, lamHat, muHat, hwHat_ne, heq0⟩

end FritzJohnPenalty

/-! ### 4. Lemma 3.1, Proposition 3.1, and Theorem 3.1 -/

section Lemma31AndProp31

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- For every polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, the tangency variety $\Gamma(f)$ is semi-algebraic. -/
theorem IsPolynomialMap.isEuclidSemialgebraic_tangencyVariety (hf : IsPolynomialMap f) :
    IsEuclidSemialgebraic (tangencyVariety f) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ
  have hS : IsEuclidSemialgebraic S := by
    have h0 : IsEuclidSemialgebraic ({(0 : EuclideanSpace ℝ (Fin (m + 1)))} :
        Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [isEuclidSemialgebraic_iff]
      convert TauCeti.IsSemialgebraic.iInter fun i : Fin (m + 1) ↦
        TauCeti.isSemialgebraic_eval_eq (X i) (0 : MvPolynomial (Fin (m + 1)) ℝ) using 1
      ext u
      simp [WithLp.ext_iff, funext_iff]
    exact h0.compl
  let G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i x ↦ gradient (fun y ↦ f y i) x
  have hG : ∀ i, IsPolynomialMap (G i) := fun i ↦ hf.isPolynomialMap_gradient i
  let P : EuclideanSpace ℝ (Fin (n + (m + 1))) → EuclideanSpace ℝ (Fin n) := fun z ↦
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1))
    let w : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (z.ofLp ∘ Fin.natAdd n)
    ∑ i : Fin m, w i.castSucc • G i x + w (Fin.last m) • x
  have hP_poly : IsPolynomialMap P := by
    obtain ⟨p, hp⟩ : ∃ p : Fin m → Fin n → MvPolynomial (Fin n) ℝ,
        ∀ i x j, G i x j = MvPolynomial.eval x.ofLp (p i j) := by
      choose p hp using fun i ↦ hG i
      exact ⟨p, hp⟩
    let q : Fin n → MvPolynomial (Fin (n + (m + 1))) ℝ := fun j ↦
      ∑ i : Fin m, X (Fin.natAdd n i.castSucc) * MvPolynomial.rename (Fin.castAdd (m + 1)) (p i j) +
        X (Fin.natAdd n (Fin.last m)) * X (Fin.castAdd (m + 1) j)
    refine ⟨q, fun z j ↦ ?_⟩
    simp only [P, q, map_add, map_sum, map_mul, eval_X, eval_rename, PiLp.add_apply]
    congr 1
    change (∑ i : Fin m, (z.ofLp (Fin.natAdd n i.castSucc)) •
        G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1)))).ofLp j =
      ∑ i : Fin m, z.ofLp (Fin.natAdd n i.castSucc) *
        MvPolynomial.eval (z.ofLp ∘ Fin.castAdd (m + 1)) (p i j)
    have hcoord : (∑ i : Fin m, (z.ofLp (Fin.natAdd n i.castSucc)) •
        G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1)))) j =
      ∑ i : Fin m, ((z.ofLp (Fin.natAdd n i.castSucc)) •
        G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1)))) j := by
      have hm := map_sum (coordCLM n j)
        (fun i : Fin m ↦ (z.ofLp (Fin.natAdd n i.castSucc)) •
          G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1)))) Finset.univ
      exact hm
    change (∑ i : Fin m, (z.ofLp (Fin.natAdd n i.castSucc)) •
        G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1)))) j = _
    rw [hcoord]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change z.ofLp (Fin.natAdd n i.castSucc) *
        (G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1)))).ofLp j = _
    rw [hp i]
  have hzero : IsEuclidProdSemialgebraic
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m + 1)) |
        ∑ i : Fin m, p.2 i.castSucc • G i p.1 + p.2 (Fin.last m) • p.1 = 0} := by
    have hpre : IsEuclidSemialgebraic (P ⁻¹' {(0 : EuclideanSpace ℝ (Fin n))}) := by
      have h0 : IsEuclidSemialgebraic ({(0 : EuclideanSpace ℝ (Fin n))} :
          Set (EuclideanSpace ℝ (Fin n))) := by
        rw [isEuclidSemialgebraic_iff]
        convert TauCeti.IsSemialgebraic.iInter fun j : Fin n ↦
          TauCeti.isSemialgebraic_eval_eq (X j) (0 : MvPolynomial (Fin n) ℝ) using 1
        ext u
        simp [WithLp.ext_iff, funext_iff]
      exact hP_poly.isEuclidSemialgebraicMap.isEuclidSemialgebraic_preimage h0
    rw [isEuclidProdSemialgebraic_iff_sum]
    rw [isEuclidSemialgebraic_iff,
      ← TauCeti.isSemialgebraic_preimage_comp_equiv
        (finSumFinEquiv : Fin n ⊕ Fin (m + 1) ≃ Fin (n + (m + 1))).symm] at hpre
    convert hpre using 1
    ext w
    simp only [mem_preimage, mem_ofPred_eq]
    have h1 : w ∘ Sum.inl = (w ∘ finSumFinEquiv.symm) ∘ Fin.castAdd (m + 1) := by ext i; simp
    have h2 : w ∘ Sum.inr = (w ∘ finSumFinEquiv.symm) ∘ Fin.natAdd n := by ext j; simp
    refine iff_of_eq (congrArg (· = 0) ?_)
    dsimp only [P]
    rw [← h1, ← h2]
  have heq : tangencyVariety f = {x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) |
      ∃ w ∈ S, (x, w) ∈ {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m + 1)) |
        ∑ i : Fin m, p.2 i.castSucc • G i p.1 + p.2 (Fin.last m) • p.1 = 0}} := by
    ext x
    simp only [mem_tangencyVariety_iff, mem_ofPred_eq, mem_univ, true_and, S, mem_compl_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨lam, μ, hne, hsum⟩
      refine ⟨WithLp.toLp 2 (Fin.snoc lam μ), ?_, ?_⟩
      · intro h0
        rcases hne with hlam | hμ
        · exact hlam (funext fun i ↦ by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i.castSucc) h0
            simpa [Fin.snoc_castSucc] using this)
        · exact hμ (by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (Fin.last m)) h0
            simpa [Fin.snoc_last] using this)
      · simpa [G, Fin.snoc_castSucc, Fin.snoc_last] using hsum
    · rintro ⟨w, hw0, hsum⟩
      refine ⟨fun i ↦ w i.castSucc, w (Fin.last m), ?_, hsum⟩
      by_contra hzero
      push Not at hzero
      apply hw0
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact hzero.2
      · exact congrFun hzero.1 i
  rw [heq]
  exact isEuclidSemialgebraic_setOf_exists isEuclidSemialgebraic_univ hS hzero

/-- For $n \ge 1$, $m \ge 1$, and any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, the tangency variety $\Gamma(f)$ is nonempty. -/
theorem IsPolynomialMap.tangencyVariety_nonempty (hf : IsPolynomialMap f)
    (hn : 1 ≤ n) (hm : 1 ≤ m) : (tangencyVariety f).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have hx₀_pos : 0 < ‖x₀‖ := by
    rw [EuclideanSpace.norm_eq]
    have hpos : 0 < ∑ i : Fin n, ‖x₀ i‖ ^ 2 := by
      have hterm : 0 < ‖x₀ ⟨0, hn⟩‖ ^ 2 := by simp [x₀]
      have hge := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x₀ i‖)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      linarith
    exact Real.sqrt_pos.mpr hpos
  obtain ⟨y, -, -, -, hy⟩ := exists_mem_tangencyVariety_sphere_sublevel
    (hf.contDiff (k := 1)) hm (⊤ : Fin m → WithTop ℝ) hx₀_pos (euclidLETop_top _)
  exact ⟨y, hy⟩

/-- For $n \ge 1$, $m \ge 1$, and any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, $\Gamma(f)$ is unbounded. -/
theorem IsPolynomialMap.not_isBounded_tangencyVariety (hf : IsPolynomialMap f)
    (hn : 1 ≤ n) (hm : 1 ≤ m) : ¬ Bornology.IsBounded (tangencyVariety f) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  rintro ⟨R, hR⟩
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by positivity
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ r)
  have hx₀_norm : ‖x₀‖ = r := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [x₀, Real.sqrt_sq hr.le]
    · intro j _ hj; simp [x₀, Pi.single_eq_of_ne hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  obtain ⟨y, hy_norm, -, -, hy⟩ := exists_mem_tangencyVariety_sphere_sublevel
    (hf.contDiff (k := 1)) hm (⊤ : Fin m → WithTop ℝ) (hx₀_norm ▸ hr) (euclidLETop_top _)
  have hyR : dist y 0 ≤ R := hR hy
  rw [dist_zero_right, hy_norm, hx₀_norm] at hyR
  dsimp [r] at hyR
  linarith [le_max_left R 0]

/-- For $n \ge 1$, $m \ge 1$, and any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, $\Gamma(f)$ is a nonempty, unbounded, semi-algebraic
set. -/
theorem lemma_3_1 (hf : IsPolynomialMap f) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (tangencyVariety f).Nonempty ∧ ¬ Bornology.IsBounded (tangencyVariety f) ∧
      IsEuclidSemialgebraic (tangencyVariety f) :=
  ⟨hf.tangencyVariety_nonempty hn hm, hf.not_isBounded_tangencyVariety hn hm,
    hf.isEuclidSemialgebraic_tangencyVariety⟩

end Lemma31AndProp31

end Papers.arxiv_1611_07108
