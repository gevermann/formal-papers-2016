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

public import Papers.arxiv_1611_07108.ParetoTangency

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Palais–Smale Conditions, M-Tameness, and Properness at Sublevels

Formalizes Subsection 3.3 under standard Lean axioms for Do Sang Kim, Tien-Son Pham, and
Nguyen Van Tuyen, *On the existence of Pareto solutions for polynomial vector optimization
problems* (`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.l1UnitSphere`, `Papers.arxiv_1611_07108.rabierNu`,
  `Papers.arxiv_1611_07108.exists_mem_l1UnitSphere_eq_rabierNu`,
  `Papers.arxiv_1611_07108.rabierNu_dim_one`: the $\ell^1$-unit sphere in $\mathbb{R}^m$, the
  Rabier function $\nu_f(x)$, minimum attainment, and scalar reduction to $\|\nabla f(x)\|$.
- `Papers.arxiv_1611_07108.palaisSmaleSublevel`,
  `Papers.arxiv_1611_07108.weakPalaisSmaleSublevel`,
  `Papers.arxiv_1611_07108.tangencySublevel`, `Papers.arxiv_1611_07108.palaisSmaleValuesAtInf`,
  `Papers.arxiv_1611_07108.weakPalaisSmaleValuesAtInf`,
  `Papers.arxiv_1611_07108.proposition_3_2`, `Papers.arxiv_1611_07108.remark35iiMap`:
  extended-sublevel and global Palais–Smale, weak Palais–Smale, and tangency value sets at
  infinity, asymptotic inclusions, and the dimension-gap witness.
- `Papers.arxiv_1611_07108.sectionAt`, `Papers.arxiv_1611_07108.sectionAtTop`,
  `Papers.arxiv_1611_07108.IsBoundedSection`, `Papers.arxiv_1611_07108.example32Map`,
  `Papers.arxiv_1611_07108.IsProperAtSublevel`, `Papers.arxiv_1611_07108.IsProperMap`,
  `Papers.arxiv_1611_07108.sumTwoVarsMap`,
  `Papers.arxiv_1611_07108.IsPolynomialMap.isProperAtSublevel_tfae`,
  `Papers.arxiv_1611_07108.theorem_3_2`: bounded sections, strict sublevel inclusion witness,
  properness at sublevels, converse-failure witness, and equivalence of properness, Palais–Smale,
  weak Palais–Smale, and $M$-tameness on bounded image sections.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`, Subsection 3.3 (lines 376–595): Rabier function and
extended-sublevel asymptotic value sets (lines 378–395), Proposition 3.2 (`\label{Proposition32}`,
lines 398–482), Remark 3.5(ii) (lines 490–495), Definition 3.3 (lines 498–501), Remark 3.6(i)–(iii)
(lines 503–515), Example 3.2 (lines 517–525), Definition 3.4 (lines 527–535), Remark 3.7 and
converse-failure example (lines 537–545), and Theorem 3.2 (`\label{Theorem32}`, lines 547–595).
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma abs_apply_le_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg v, abs_nonneg (v i), sq_abs (v i)]

private lemma tendsto_apply_of_tendsto {k : ℕ} {α : Type*} {l : Filter α}
    {u : α → EuclideanSpace ℝ (Fin k)} {t : EuclideanSpace ℝ (Fin k)}
    (h : Tendsto u l (𝓝 t)) (i : Fin k) : Tendsto (fun a ↦ u a i) l (𝓝 (t i)) :=
  ((coordCLM k i).continuous.tendsto t).comp h

/-! ### 1. Rabier Function and Extended-Sublevel Asymptotic Value Sets -/

section RabierAndSublevels
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The $\ell^1$-unit sphere $\{\lambda \in \mathbb{R}^m \mid \sum_{i=1}^m |\lambda_i| = 1\}$. -/
def l1UnitSphere (m : ℕ) : Set (Fin m → ℝ) := {lam | ∑ i : Fin m, |lam i| = 1}
theorem l1UnitSphere_def (m : ℕ) :
    l1UnitSphere m = {lam : Fin m → ℝ | ∑ i : Fin m, |lam i| = 1} := rfl
@[simp, grind =] theorem mem_l1UnitSphere_iff {lam : Fin m → ℝ} :
    lam ∈ l1UnitSphere m ↔ ∑ i : Fin m, |lam i| = 1 := Iff.rfl

/-- For $m \ge 1$, the $\ell^1$-unit sphere in $\mathbb{R}^m$ is nonempty. -/
theorem nonempty_l1UnitSphere (hm : 1 ≤ m) : (l1UnitSphere m).Nonempty := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
  rw [mem_l1UnitSphere_iff, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- The $\ell^1$-unit sphere in $\mathbb{R}^m$ is compact. -/
theorem isCompact_l1UnitSphere (m : ℕ) : IsCompact (l1UnitSphere m) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).abs)
      continuous_const) ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun lam hlam ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  rw [Real.norm_eq_abs, ← mem_l1UnitSphere_iff.mp hlam]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)

/-- The **Rabier function** $\nu_f(x) = \inf_{\sum |\lambda_i|=1} \|\sum \lambda_i \nabla f_i(x)\|$.
-/
noncomputable def rabierNu (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun lam : Fin m → ℝ ↦ ‖∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x‖) ''
    l1UnitSphere m)
theorem rabierNu_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : rabierNu f x =
      sInf ((fun lam : Fin m → ℝ ↦ ‖∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x‖) ''
        l1UnitSphere m) := rfl
/-- The Rabier function $\nu_f(x)$ is nonnegative everywhere. -/
theorem rabierNu_nonneg (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rabierNu f x :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Any multiplier $\lambda$ on the $\ell^1$-unit sphere gives an upper bound on $\nu_f(x)$. -/
theorem rabierNu_le_of_mem_l1UnitSphere {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hlam : lam ∈ l1UnitSphere m) :
    rabierNu f x ≤ ‖∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨lam, hlam, rfl⟩

/-- Scaling bound for `rabierNu` by any multiplier $\lambda$ with $\sum_i |\lambda_i| > 0$. -/
theorem rabierNu_le_div_sum_abs {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hS : 0 < ∑ i : Fin m, |lam i|) :
    rabierNu f x ≤
      (‖∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x‖) / ∑ i : Fin m, |lam i| := by
  let S : ℝ := ∑ i : Fin m, |lam i|
  let lamNorm : Fin m → ℝ := fun i ↦ lam i / S
  have hmem : lamNorm ∈ l1UnitSphere m := by
    rw [mem_l1UnitSphere_iff]
    simp_rw [show ∀ i, |lamNorm i| = |lam i| / S from fun _ ↦ by rw [abs_div, abs_of_pos hS],
      ← Finset.sum_div]
    exact div_self hS.ne'
  have hsum : ∑ i : Fin m, lamNorm i • gradient (fun y ↦ f y i) x =
      S⁻¹ • ∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [lamNorm]; rw [div_eq_inv_mul, mul_smul]
  exact (rabierNu_le_of_mem_l1UnitSphere hmem).trans_eq
    (by rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le), inv_mul_eq_div])

/-- For $m \ge 1$, the infimum defining $\nu_f(x)$ is attained on `l1UnitSphere m`. -/
theorem exists_mem_l1UnitSphere_eq_rabierNu (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam ∈ l1UnitSphere m,
      ‖∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x‖ = rabierNu f x := by
  let g : (Fin m → ℝ) → ℝ := fun lam ↦ ‖∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x‖
  have hg_cont : Continuous g :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const).norm
  obtain ⟨lam₀, hlam₀, hmin⟩ :=
    (isCompact_l1UnitSphere m).exists_isMinOn (nonempty_l1UnitSphere hm) hg_cont.continuousOn
  exact ⟨lam₀, hlam₀, le_antisymm
    (le_csInf ((nonempty_l1UnitSphere hm).image g) fun _ ⟨_, hlam, h⟩ ↦ h ▸ hmin hlam)
    (rabierNu_le_of_mem_l1UnitSphere hlam₀)⟩

/-- For $m \ge 1$, $\nu_f(x) = 0$ iff the component gradients $\nabla f_i(x)$ are linearly
dependent. -/
theorem rabierNu_eq_zero_iff (hm : 1 ≤ m) {x : EuclideanSpace ℝ (Fin n)} :
    rabierNu f x = 0 ↔
      ∃ lam : Fin m → ℝ, lam ≠ 0 ∧ ∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨lam, hlam, hsum⟩ ↦ ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := exists_mem_l1UnitSphere_eq_rabierNu hm f x
    rw [h0, norm_eq_zero] at heq
    exact ⟨lam, fun hlam0 ↦ by have hsum : ∑ i, |lam i| = 1 := hlam; simp [hlam0] at hsum, heq⟩
  · have hS : 0 < ∑ i : Fin m, |lam i| := by
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle (Finset.sum_nonneg fun i _ ↦ abs_nonneg (lam i))
      exact hlam (funext fun i ↦ abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (lam j)).mp h0 i
          (Finset.mem_univ i)))
    have hle := rabierNu_le_div_sum_abs (f := f) (x := x) hS
    rw [hsum, norm_zero, zero_div] at hle; exact le_antisymm hle (rabierNu_nonneg f x)

/-- For scalar maps ($m = 1$), $\nu_f(x) = \|\nabla f_1(x)\|$. -/
theorem rabierNu_dim_one (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin n)) : rabierNu f x = ‖gradient (fun y ↦ f y 0) x‖ := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_l1UnitSphere_eq_rabierNu le_rfl f x
  rw [mem_l1UnitSphere_iff, Fin.sum_univ_one] at hlam
  rw [← heq, Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, hlam, one_mul]

/-- Palais–Smale value set at infinity $\widetilde{K}_{\infty, \le \bar t}(f)$ at sublevel
$\bar t$. -/
def palaisSmaleSublevel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : Fin m → WithTop ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ k, euclidLETop (f (x k)) tbar) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧ Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0)}
theorem palaisSmaleSublevel_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : Fin m → WithTop ℝ) : palaisSmaleSublevel f tbar =
      {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, euclidLETop (f (x k)) tbar) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
        Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0)} := rfl
@[simp, grind =] theorem mem_palaisSmaleSublevel_iff {tbar : Fin m → WithTop ℝ}
    {t : EuclideanSpace ℝ (Fin m)} : t ∈ palaisSmaleSublevel f tbar ↔
      ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, euclidLETop (f (x k)) tbar) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
        Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0) := Iff.rfl
/-- Weak Palais–Smale value set at infinity $K_{\infty, \le \bar t}(f)$ at sublevel $\bar t$. -/
def weakPalaisSmaleSublevel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : Fin m → WithTop ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ k, euclidLETop (f (x k)) tbar) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
    Tendsto (fun k ↦ ‖x k‖ * rabierNu f (x k)) atTop (𝓝 0)}
theorem weakPalaisSmaleSublevel_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : Fin m → WithTop ℝ) : weakPalaisSmaleSublevel f tbar =
      {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, euclidLETop (f (x k)) tbar) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
        Tendsto (fun k ↦ ‖x k‖ * rabierNu f (x k)) atTop (𝓝 0)} := rfl
@[simp, grind =] theorem mem_weakPalaisSmaleSublevel_iff {tbar : Fin m → WithTop ℝ}
    {t : EuclideanSpace ℝ (Fin m)} : t ∈ weakPalaisSmaleSublevel f tbar ↔
      ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, euclidLETop (f (x k)) tbar) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
        Tendsto (fun k ↦ ‖x k‖ * rabierNu f (x k)) atTop (𝓝 0) := Iff.rfl
/-- Tangency value set at infinity $T_{\infty, \le \bar t}(f)$ at sublevel $\bar t$. -/
def tangencySublevel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : Fin m → WithTop ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ k, x k ∈ tangencyVariety f) ∧ (∀ k, euclidLETop (f (x k)) tbar) ∧
    Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t)}
theorem tangencySublevel_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : Fin m → WithTop ℝ) : tangencySublevel f tbar =
      {t | ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ tangencyVariety f) ∧
        (∀ k, euclidLETop (f (x k)) tbar) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 t)} := rfl
@[simp, grind =] theorem mem_tangencySublevel_iff {tbar : Fin m → WithTop ℝ}
    {t : EuclideanSpace ℝ (Fin m)} : t ∈ tangencySublevel f tbar ↔
      ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ tangencyVariety f) ∧
        (∀ k, euclidLETop (f (x k)) tbar) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) := Iff.rfl
/-- Global Palais–Smale value set at infinity $\widetilde{K}_\infty(f)$. -/
def palaisSmaleValuesAtInf (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) := palaisSmaleSublevel f ⊤
theorem palaisSmaleValuesAtInf_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    palaisSmaleValuesAtInf f = palaisSmaleSublevel f ⊤ := rfl
@[simp, grind =] theorem mem_palaisSmaleValuesAtInf_iff {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ palaisSmaleValuesAtInf f ↔ ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
      Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0) :=
  exists_congr fun _ ↦ ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ euclidLETop_top _, h1, h2, h3⟩⟩
/-- Global weak Palais–Smale value set at infinity $K_\infty(f)$. -/
def weakPalaisSmaleValuesAtInf (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) := weakPalaisSmaleSublevel f ⊤
theorem weakPalaisSmaleValuesAtInf_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    weakPalaisSmaleValuesAtInf f = weakPalaisSmaleSublevel f ⊤ := rfl
@[simp, grind =] theorem mem_weakPalaisSmaleValuesAtInf_iff {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ weakPalaisSmaleValuesAtInf f ↔ ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) ∧
      Tendsto (fun k ↦ ‖x k‖ * rabierNu f (x k)) atTop (𝓝 0) :=
  exists_congr fun _ ↦ ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ euclidLETop_top _, h1, h2, h3⟩⟩
/-- Specializing `tangencySublevel` to $\bar t = \top$ recovers `tangencyValuesAtInf`. -/
@[simp] theorem tangencySublevel_top_eq (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    tangencySublevel f ⊤ = tangencyValuesAtInf f := by
  ext t; simp only [mem_tangencySublevel_iff, mem_tangencyValuesAtInf_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ euclidLETop_top _, h1, h2⟩⟩
end RabierAndSublevels

/-! ### 2. Proposition 3.2 and Remark 3.5(ii) -/

section Proposition32
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- For any map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ and extended bound $\bar t$,
$K_{\infty, \le \bar t}(f) \subseteq \widetilde{K}_{\infty, \le \bar t}(f)$. -/
theorem weakPalaisSmaleSublevel_subset_palaisSmaleSublevel
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) :
    weakPalaisSmaleSublevel f tbar ⊆ palaisSmaleSublevel f tbar := by
  rintro t ⟨x, hx_le, hx_norm, hx_f, hx_wnu⟩
  refine ⟨x, hx_le, hx_norm, hx_f,
    squeeze_zero' (Eventually.of_forall fun k ↦ rabierNu_nonneg f (x k)) ?_ hx_wnu⟩
  filter_upwards [hx_norm.eventually (eventually_ge_atTop 1)] with k hk
  exact le_mul_of_one_le_left (rabierNu_nonneg f (x k)) hk

/-- For any polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ with $m \ge 1$ and any
extended bound $\bar t \in (\mathbb{R} \cup \{+\infty\})^m$,
$T_{\infty, \le \bar t}(f) \subseteq K_{\infty, \le \bar t}(f)$. -/
theorem IsPolynomialMap.tangencySublevel_subset_weakPalaisSmaleSublevel
    (hf : IsPolynomialMap f) (hm : 1 ≤ m) (tbar : Fin m → WithTop ℝ) :
    tangencySublevel f tbar ⊆ weakPalaisSmaleSublevel f tbar := by
  rintro t ⟨x, hx_tan, hx_le, hx_norm, hx_f⟩
  let xPart : EuclideanSpace ℝ (Fin (n + (m + 1))) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd (m + 1))
  let wPart : EuclideanSpace ℝ (Fin (n + (m + 1))) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Fin.natAdd n)
  have hxPart_poly : IsPolynomialMap xPart :=
    ⟨fun j ↦ X (Fin.castAdd (m + 1) j), fun _ _ ↦ by simp [xPart]⟩
  have hwPart_poly : IsPolynomialMap wPart :=
    ⟨fun l ↦ X (Fin.natAdd n l), fun _ _ ↦ by simp [wPart]⟩
  let P : EuclideanSpace ℝ (Fin (n + (m + 1))) → EuclideanSpace ℝ (Fin n) := fun z ↦
    ∑ i : Fin m, (wPart z i.castSucc) • gradient (fun y ↦ f y i) (xPart z) +
      (wPart z (Fin.last m)) • xPart z
  have hP_poly : IsPolynomialMap P := by
    choose p hp using fun i ↦ hf.isPolynomialMap_gradient i
    refine ⟨fun j ↦ ∑ i : Fin m, X (Fin.natAdd n i.castSucc) *
        MvPolynomial.rename (Fin.castAdd (m + 1)) (p i j) +
      X (Fin.natAdd n (Fin.last m)) * X (Fin.castAdd (m + 1) j), fun z j ↦ ?_⟩
    simp only [P, map_add, map_sum, map_mul, eval_X, eval_rename, PiLp.add_apply]
    congr 1
    exact (map_sum (coordCLM n j)
      (fun i : Fin m ↦ (wPart z i.castSucc) • gradient (fun y ↦ f y i) (xPart z))
      Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ by
        change wPart z i.castSucc * (gradient (fun y ↦ f y i) (xPart z)).ofLp j = _
        rw [hp i]; rfl)
  let Fproj : EuclideanSpace ℝ (Fin (n + (m + 1))) → EuclideanSpace ℝ (Fin m) := f ∘ xPart
  have hFproj_sa : IsEuclidSemialgebraicMap Fproj :=
    hf.isEuclidSemialgebraicMap.comp hxPart_poly.isEuclidSemialgebraicMap
  let A : Set (EuclideanSpace ℝ (Fin (n + (m + 1)))) :=
    (Fproj ⁻¹' {u | euclidLETop u tbar}) ∩ (P ⁻¹' {(0 : EuclideanSpace ℝ (Fin n))}) ∩
      (wPart ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have hA_sa : IsEuclidSemialgebraic A := by
    have h0 : IsEuclidSemialgebraic ({(0 : EuclideanSpace ℝ (Fin n))} :
        Set (EuclideanSpace ℝ (Fin n))) := by
      rw [isEuclidSemialgebraic_iff]
      convert TauCeti.IsSemialgebraic.iInter fun j : Fin n ↦
        TauCeti.isSemialgebraic_eval_eq (X j) (0 : MvPolynomial (Fin n) ℝ) using 1
      ext u; simp [WithLp.ext_iff, funext_iff]
    exact ((hFproj_sa.isEuclidSemialgebraic_preimage
      (isEuclidSemialgebraic_setOf_euclidLETop tbar)).inter
      (hP_poly.isEuclidSemialgebraicMap.isEuclidSemialgebraic_preimage h0)).inter
      (hwPart_poly.isEuclidSemialgebraicMap.isEuclidSemialgebraic_preimage
        (isEuclidSemialgebraic_sphere 0 1))
  choose lam₀ μ₀ hne₀ htan₀ using hx_tan
  let w₀ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦ WithLp.toLp 2 (Fin.snoc (lam₀ k) (μ₀ k))
  have hw₀_pos : ∀ k, 0 < ‖w₀ k‖ := fun k ↦ norm_pos_iff.mpr fun h0 ↦ by
    rcases hne₀ k with hlam | hμ
    · exact hlam (funext fun i ↦ by
        simpa [w₀, Fin.snoc_castSucc] using
          congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i.castSucc) h0)
    · exact hμ (by
        simpa [w₀, Fin.snoc_last] using
          congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (Fin.last m)) h0)
  let wSeq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦ (‖w₀ k‖⁻¹) • w₀ k
  let zSeq : ℕ → EuclideanSpace ℝ (Fin (n + (m + 1))) :=
    fun k ↦ WithLp.toLp 2 (Fin.append (x k).ofLp (wSeq k).ofLp)
  have hxPart_zSeq : ∀ k, xPart (zSeq k) = x k := fun k ↦ by ext j; simp [xPart, zSeq]
  have hwPart_zSeq : ∀ k, wPart (zSeq k) = wSeq k := fun k ↦ by ext l; simp [wPart, zSeq]
  have hzSeq_A : ∀ k, zSeq k ∈ A := fun k ↦ by
    refine ⟨⟨by simpa [Fproj, hxPart_zSeq] using hx_le k, ?_⟩, ?_⟩
    · simp only [mem_preimage, mem_singleton_iff, P, hxPart_zSeq, hwPart_zSeq]
      simp_rw [show ∀ i : Fin m, wSeq k i.castSucc = ‖w₀ k‖⁻¹ * lam₀ k i from
          fun _ ↦ by simp [wSeq, w₀, Fin.snoc_castSucc],
        show wSeq k (Fin.last m) = ‖w₀ k‖⁻¹ * μ₀ k by simp [wSeq, w₀, Fin.snoc_last],
        mul_smul, ← Finset.smul_sum, ← smul_add, htan₀ k, smul_zero]
    · simp [hwPart_zSeq, wSeq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw₀_pos k).le),
        inv_mul_cancel₀ (hw₀_pos k).ne']
  have hzSeq_norm : Tendsto (fun k ↦ ‖zSeq k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hx_norm
    have hsq : ‖x k‖ ^ 2 ≤ ‖zSeq k‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
      linarith [show ∑ j, (zSeq k (Fin.castAdd (m + 1) j)) ^ 2 = ∑ j, (x k j) ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ by simp [zSeq],
        Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (zSeq k (Fin.natAdd n r))]
    nlinarith [norm_nonneg (x k), norm_nonneg (zSeq k)]
  obtain ⟨ε, hε, ψ, hψ_cd, hψ_sa, hψ_A, hψ_norm, hψ_F⟩ := curve_selection_at_infinity_finite
    hA_sa hFproj_sa hzSeq_A hzSeq_norm (by simpa [Fproj, hxPart_zSeq] using hx_f)
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ xPart (ψ τ)
  let lam : ℝ → Fin m → ℝ := fun τ i ↦ wPart (ψ τ) i.castSucc
  let μ : ℝ → ℝ := fun τ ↦ wPart (ψ τ) (Fin.last m)
  have hw_norm : ∀ τ ∈ Set.Ioo 0 ε, ‖wPart (ψ τ)‖ = 1 := fun τ hτ ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using (hψ_A τ hτ).2
  have hφ_norm : Tendsto (fun τ ↦ ‖φ τ‖) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [Ioo_mem_nhdsGT hε,
      hψ_norm.eventually (eventually_ge_atTop (max B 0 + 1))] with τ hτ hB
    have hsq : ‖ψ τ‖ ^ 2 = ‖φ τ‖ ^ 2 + 1 := by
      have hw1 : ‖wPart (ψ τ)‖ ^ 2 = 1 := by rw [hw_norm τ hτ, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
      have h1 : ∑ j : Fin n, (ψ τ (Fin.castAdd (m + 1) j)) ^ 2 = ‖φ τ‖ ^ 2 :=
        (EuclideanSpace.real_norm_sq_eq (φ τ)).symm
      have h2 : ∑ r : Fin (m + 1), (ψ τ (Fin.natAdd n r)) ^ 2 = ‖wPart (ψ τ)‖ ^ 2 :=
        (EuclideanSpace.real_norm_sq_eq (wPart (ψ τ))).symm
      change ∑ j, (ψ τ (Fin.castAdd (m + 1) j)) ^ 2 + ∑ r, (ψ τ (Fin.natAdd n r)) ^ 2 = _
      rw [h1, h2, hw1]
    nlinarith [norm_nonneg (ψ τ), norm_nonneg (φ τ), le_max_left B 0]
  have hφ_cd : ContDiffOn ℝ ⊤ φ (Set.Ioo 0 ε) := hxPart_poly.contDiff.comp_contDiffOn hψ_cd
  have hφ_sa : IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
      {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ Set.Ioo 0 ε} :=
    (hxPart_poly.isEuclidSemialgebraicMap.isEuclidSemialgebraicOn
      isEuclidSemialgebraic_univ).comp hψ_sa (mapsTo_univ _ _)
  let N : ℝ → ℝ := fun τ ↦ ‖φ τ‖ ^ 2
  have hN_top : Tendsto N (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_id).comp hφ_norm
  obtain ⟨δN, hδN_pos, hδN_gt⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hN_top.eventually (eventually_gt_atTop 0))
  let ε₁ : ℝ := min ε δN
  have hε₁ : 0 < ε₁ := lt_min hε hδN_pos
  have hN_sa₁ : TauCeti.IsUnarySemialgebraicOn N (Set.Ioo 0 ε₁) :=
    isUnarySemialgebraicOn_norm_sq_curve (hφ_sa.mono (by
      rw [isEuclidSemialgebraic_iff]
      exact TauCeti.isSemialgebraic_fin1_of_isOpenIntervalOrRay (.Ioo 0 ε₁))
      fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
  have hN_ne₁ : ∀ τ ∈ Set.Ioo 0 ε₁, N τ ≠ 0 := fun τ hτ ↦
    (hδN_gt ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩).ne'
  obtain ⟨cN, qN, hcN, -, hN_tend⟩ := growth_dichotomy_lemma hε₁ hN_sa₁ hN_ne₁
  have hqN_ne : (qN : ℝ) ≠ 0 := by
    exact_mod_cast (neg_of_tendsto_atTop_of_tendsto_div_rpow hcN hN_tend
      (hN_top.congr fun τ ↦ (abs_of_nonneg (sq_nonneg _)).symm)).ne
  have hN_logd : Tendsto (fun τ ↦ τ * deriv N τ / N τ) (𝓝[>] 0) (𝓝 (qN : ℝ)) :=
    tendsto_mul_deriv_div_self hε₁ hN_sa₁ hcN hN_tend
  let g : Fin m → ℝ → ℝ := fun i τ ↦ f (φ τ) i - t i
  have hg_deriv_lim : ∀ i : Fin m, Tendsto (fun τ ↦ τ * deriv (g i) τ) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have hg_sa : TauCeti.IsUnarySemialgebraicOn (g i) (Set.Ioo 0 ε) :=
      ((hf.sub (isPolynomialMap_const t)).isEuclidSemialgebraicMap.isEuclidSemialgebraicOn
        isEuclidSemialgebraic_univ).isUnarySemialgebraicOn_comp_curve hφ_sa (fun _ _ ↦ trivial) i
    have hg_tend0 : Tendsto (g i) (𝓝[>] 0) (𝓝 0) := by
      have hsub := (tendsto_apply_of_tendsto hψ_F i).sub (tendsto_const_nhds (x := t i))
      rw [sub_self] at hsub; exact hsub
    simpa using tendsto_mul_deriv_div_rpow hε hg_sa
      (by simpa using hg_tend0 : Tendsto (fun τ ↦ g i τ / τ ^ ((0 : ℚ) : ℝ)) (𝓝[>] 0) (𝓝 0))
  have hlam_abs_le : ∀ τ ∈ Set.Ioo 0 ε, ∀ i : Fin m, |lam τ i| ≤ 1 := fun τ hτ i ↦ by
    simpa [lam, hw_norm τ hτ] using abs_apply_le_norm (wPart (ψ τ)) i.castSucc
  have hchain : ∀ τ ∈ Set.Ioo 0 ε,
      μ τ * (τ * deriv N τ / 2) = - ∑ i : Fin m, lam τ i * (τ * deriv (g i) τ) := fun τ hτ ↦ by
    have hφ_diff : DifferentiableAt ℝ φ τ :=
      (hφ_cd.differentiableOn (by simp) τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)
    have hN_d : HasDerivAt N (2 * inner ℝ (φ τ) (deriv φ τ)) τ := by
      have hcomp := (hasStrictFDerivAt_norm_sq (φ τ)).hasFDerivAt.comp_hasDerivAt τ
        hφ_diff.hasDerivAt
      have hd_eq : (2 • innerSL ℝ (φ τ)) (deriv φ τ) = 2 * inner ℝ (φ τ) (deriv φ τ) := by
        simp only [two_smul, add_apply, innerSL_apply_apply]; ring
      exact hd_eq ▸ hcomp
    have hg_d : ∀ i : Fin m,
        HasDerivAt (g i) (inner ℝ (gradient (fun y ↦ f y i) (φ τ)) (deriv φ τ)) τ := fun i ↦ by
      have hfi := (hf.differentiable_apply i (φ τ)).hasGradientAt.hasFDerivAt.comp_hasDerivAt τ
        hφ_diff.hasDerivAt
      simpa [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfi.sub_const (t i)
    have htan_τ : ∑ i : Fin m, lam τ i • gradient (fun y ↦ f y i) (φ τ) + μ τ • φ τ = 0 :=
      (hψ_A τ hτ).1.2
    have hinner0 : inner ℝ (∑ i : Fin m, lam τ i • gradient (fun y ↦ f y i) (φ τ) + μ τ • φ τ)
        (deriv φ τ) = 0 := by rw [htan_τ, inner_zero_left]
    rw [inner_add_left, sum_inner, inner_smul_left] at hinner0
    simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, ← (hg_d _).deriv] at hinner0
    rw [hN_d.deriv]
    have hmul := mul_eq_zero_of_right τ hinner0
    rw [mul_add, Finset.mul_sum, show ∑ i, τ * (lam τ i * deriv (g i) τ) =
      ∑ i, lam τ i * (τ * deriv (g i) τ) from Finset.sum_congr rfl fun _ _ ↦ by ring] at hmul
    linarith
  have hnum_lim : Tendsto (fun τ ↦ μ τ * (τ * deriv N τ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hterm0 : ∀ i : Fin m,
        Tendsto (fun τ ↦ lam τ i * (τ * deriv (g i) τ)) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [abs_zero] using (hg_deriv_lim i).abs))
      filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hlam_abs_le τ hτ i)
    refine (by simpa using (tendsto_finsetSum Finset.univ fun i _ ↦ hterm0 i).neg :
      Tendsto (fun τ ↦ - ∑ i, lam τ i * (τ * deriv (g i) τ)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ; exact (hchain τ hτ).symm
  have hden_lim : Tendsto (fun τ ↦ τ * deriv N τ / (2 * N τ)) (𝓝[>] 0) (𝓝 ((qN : ℝ) / 2)) :=
    (hN_logd.div_const 2).congr fun _ ↦ by ring
  have hden_ne : (qN : ℝ) / 2 ≠ 0 := div_ne_zero hqN_ne two_ne_zero
  have hμN_lim : Tendsto (fun τ ↦ μ τ * ‖φ τ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hdiv := hnum_lim.div hden_lim hden_ne; rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₁, hden_lim.eventually_ne hden_ne] with τ hτ hden0
    have hN0 : N τ ≠ 0 := hN_ne₁ τ hτ
    have hτ0 : τ ≠ 0 := hτ.1.ne'
    have hd0 : deriv N τ ≠ 0 := fun h0 ↦ by simp [h0] at hden0
    dsimp [N] at hN0 hd0 ⊢; field_simp [hN0, hd0, hτ0]
  have hμ_lim : Tendsto μ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [abs_zero] using hμN_lim.abs))
    filter_upwards [hN_top.eventually (eventually_ge_atTop 1)] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ τ‖)]
    exact le_mul_of_one_le_right (abs_nonneg _) hτ
  have hwnu_lim : Tendsto (fun τ ↦ ‖φ τ‖ * rabierNu f (φ τ)) (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun τ ↦ 2 * |μ τ * ‖φ τ‖ ^ 2|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hμN_lim.abs.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun τ ↦
      mul_nonneg (norm_nonneg _) (rabierNu_nonneg f (φ τ))) ?_ hbound
    have hμ_sq_small : ∀ᶠ τ in 𝓝[>] 0, (μ τ) ^ 2 ≤ 1 / 2 := by
      have h0 : Tendsto (fun τ ↦ (μ τ) ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hμ_lim.pow 2
      filter_upwards [h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
      exact hτ.le
    filter_upwards [Ioo_mem_nhdsGT hε, hμ_sq_small] with τ hτ hμ_half
    have hunit_sq : ∑ i : Fin m, (lam τ i) ^ 2 + (μ τ) ^ 2 = 1 := by
      have hw1 : ‖wPart (ψ τ)‖ ^ 2 = 1 := by rw [hw_norm τ hτ, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at hw1
    have hS_ge : 1 / 2 ≤ ∑ i : Fin m, |lam τ i| := by
      linarith [show ∑ i, (lam τ i) ^ 2 ≤ ∑ i, |lam τ i| from Finset.sum_le_sum fun i _ ↦ by
        nlinarith [hlam_abs_le τ hτ i, abs_nonneg (lam τ i), sq_abs (lam τ i)]]
    have htan_τ : ∑ i : Fin m, lam τ i • gradient (fun y ↦ f y i) (φ τ) + μ τ • φ τ = 0 :=
      (hψ_A τ hτ).1.2
    by_cases hμ0 : μ τ = 0
    · rw [(rabierNu_eq_zero_iff hm).mpr ⟨lam τ, fun h0 ↦ by simp [h0] at hS_ge; linarith,
        by simpa [hμ0] using htan_τ⟩]; simp [hμ0]
    · have hS_pos : 0 < ∑ i : Fin m, |lam τ i| := by linarith
      have hnu_le := rabierNu_le_div_sum_abs (f := f) (x := φ τ) hS_pos
      rw [eq_neg_of_add_eq_zero_left htan_τ, norm_neg, norm_smul, Real.norm_eq_abs] at hnu_le
      have hdiv_le : |μ τ| * ‖φ τ‖ / ∑ i : Fin m, |lam τ i| ≤ 2 * (|μ τ| * ‖φ τ‖) :=
        (div_le_iff₀ hS_pos).mpr (by nlinarith [mul_nonneg (abs_nonneg (μ τ)) (norm_nonneg (φ τ))])
      calc ‖φ τ‖ * rabierNu f (φ τ)
          ≤ ‖φ τ‖ * (2 * (|μ τ| * ‖φ τ‖)) :=
            mul_le_mul_of_nonneg_left (hnu_le.trans hdiv_le) (norm_nonneg _)
        _ = 2 * |μ τ * ‖φ τ‖ ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖φ τ‖)]; ring
  let τSeq : ℕ → ℝ := fun k ↦ min (ε / 2) (1 / (k + 2 : ℝ))
  have hτ_mem : ∀ k, τSeq k ∈ Set.Ioo 0 ε := fun k ↦
    ⟨lt_min (half_pos hε) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hτ_tend : Tendsto τSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun k ↦ (hτ_mem k).1.le) (fun _ ↦ min_le_right _ _)
      (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ))))), Eventually.of_forall fun k ↦ (hτ_mem k).1⟩
  exact ⟨fun k ↦ φ (τSeq k), fun k ↦ (hψ_A (τSeq k) (hτ_mem k)).1.1, hφ_norm.comp hτ_tend,
    hψ_F.comp hτ_tend, hwnu_lim.comp hτ_tend⟩

/-- When $n \le m$, the tangency variety of any differentiable map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$ is the entire domain $\mathbb{R}^n$. -/
theorem tangencyVariety_eq_univ_of_le (hf : Differentiable ℝ f) (hnm : n ≤ m) :
    tangencyVariety f = Set.univ := by
  ext x; simp only [mem_tangencyVariety_iff, mem_univ, iff_true]
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.snoc (fderiv ℝ f x v).ofLp (inner ℝ x v))
      map_add' := fun u v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc_last, inner_add_right]
      map_smul' := fun c v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc_last, inner_smul_right] }
  have hrange_ne_top : LinearMap.range L ≠ ⊤ := fun htop ↦ by
    have hle := LinearMap.finrank_range_le L
    have htop_eq : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := (LinearEquiv.ofTop ⊤ rfl).finrank_eq
    rw [htop, htop_eq, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle; omega
  obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Submodule.orthogonal_eq_bot_iff.not).mpr hrange_ne_top)
  refine ⟨fun i ↦ w i.castSucc, w (Fin.last m), ?_, ?_⟩
  · by_contra hzero; push Not at hzero; apply hw_ne
    ext j; exact Fin.lastCases hzero.2 (fun i ↦ congrFun hzero.1 i) j
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_zero_left, inner_add_left, sum_inner]
    simp_rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have horth_v : inner ℝ (L v) w = 0 :=
      real_inner_comm w (L v) ▸ (Submodule.mem_orthogonal' _ w).mp hw_orth _ ⟨v, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc] at horth_v
    have hcast : ∀ i : Fin m, w i.castSucc * inner ℝ (gradient (fun y ↦ f y i) x) v =
        w.ofLp i.castSucc * star ((L v).ofLp i.castSucc) := fun i ↦ by
      rw [← fderiv_apply_eq_inner_gradient (hf x) v i]; simp [L, Fin.snoc_castSucc]
    have hlast : w (Fin.last m) * inner ℝ x v =
        w.ofLp (Fin.last m) * star ((L v).ofLp (Fin.last m)) := by simp [L, Fin.snoc_last]
    exact (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hcast i) hlast).trans horth_v

/-- For any polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ with $m \ge 1$ and any
$\bar t \in (\mathbb{R} \cup \{+\infty\})^m$,
$T_{\infty, \le \bar t}(f) \subseteq K_{\infty, \le \bar t}(f) \subseteq
\widetilde{K}_{\infty, \le \bar t}(f)$, with equalities when $n \le m$. -/
theorem proposition_3_2 (hf : IsPolynomialMap f) (hm : 1 ≤ m) (tbar : Fin m → WithTop ℝ) :
    tangencySublevel f tbar ⊆ weakPalaisSmaleSublevel f tbar ∧
      weakPalaisSmaleSublevel f tbar ⊆ palaisSmaleSublevel f tbar ∧
      (n ≤ m → tangencySublevel f tbar = weakPalaisSmaleSublevel f tbar ∧
        weakPalaisSmaleSublevel f tbar = palaisSmaleSublevel f tbar) := by
  have h1 := hf.tangencySublevel_subset_weakPalaisSmaleSublevel hm tbar
  have h2 := weakPalaisSmaleSublevel_subset_palaisSmaleSublevel f tbar
  refine ⟨h1, h2, fun hnm ↦ ?_⟩
  have h3 : palaisSmaleSublevel f tbar ⊆ tangencySublevel f tbar := by
    rintro t ⟨x, hx_le, hx_norm, hx_f, _⟩
    refine ⟨x, fun k ↦ ?_, hx_le, hx_norm, hx_f⟩
    rw [tangencyVariety_eq_univ_of_le hf.differentiable hnm]; trivial
  exact ⟨Subset.antisymm h1 (h2.trans h3), Subset.antisymm h2 (h3.trans h1)⟩

/-! #### Remark 3.5(ii): Full-Dimensional Palais–Smale Value Set at Infinity -/

/-- The polynomial $f \colon \mathbb{R}^3 \to \mathbb{R}$ defined by
$f(x_1, x_2, x_3) = x_1 + x_1^2 x_2 + x_1^4 x_2 x_3$. -/
noncomputable def remark35iiMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0 + x 0 ^ 2 * x 1 + x 0 ^ 4 * x 1 * x 2]
theorem remark35iiMap_def (x : EuclideanSpace ℝ (Fin 3)) :
    remark35iiMap x = WithLp.toLp 2 ![x 0 + x 0 ^ 2 * x 1 + x 0 ^ 4 * x 1 * x 2] := rfl
@[simp, grind =] theorem remark35iiMap_apply (x : EuclideanSpace ℝ (Fin 3)) :
    remark35iiMap x 0 = x 0 + x 0 ^ 2 * x 1 + x 0 ^ 4 * x 1 * x 2 := rfl

/-- `remark35iiMap` is a polynomial map $\mathbb{R}^3 \to \mathbb{R}^1$. -/
theorem isPolynomialMap_remark35iiMap : IsPolynomialMap remark35iiMap :=
  ⟨![X 0 + X 0 ^ 2 * X 1 + X 0 ^ 4 * X 1 * X 2], fun x i ↦ by fin_cases i; simp⟩

private lemma gradient_remark35iiMap (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y ↦ remark35iiMap y 0) x =
      WithLp.toLp 2 ![1 + 2 * x 0 * x 1 + 4 * x 0 ^ 3 * x 1 * x 2,
        x 0 ^ 2 + x 0 ^ 4 * x 2, x 0 ^ 4 * x 1] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ remark35iiMap y 0) =
      fun y ↦ MvPolynomial.eval y.ofLp
        (X 0 + X 0 ^ 2 * X 1 + X 0 ^ 4 * X 1 * X 2 : MvPolynomial (Fin 3) ℝ) := by ext y; simp
  rw [heq, gradient_mvPolynomial_eval]; ext j; fin_cases j <;> simp <;> ring

/-- Every real value lies in $\widetilde{K}_\infty(f)$ for `remark35iiMap`. -/
theorem palaisSmaleValuesAtInf_remark35iiMap :
    palaisSmaleValuesAtInf remark35iiMap = Set.univ := by
  refine eq_univ_iff_forall.mpr fun t ↦ mem_palaisSmaleValuesAtInf_iff.mpr ?_
  let c : ℝ := t 0
  let σ : ℝ := if 0 ≤ c then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by rw [← sq_abs, hσ_abs, one_pow]
  have hσc : σ * c = |c| := by
    dsimp [σ]; split_ifs with hc
    · rw [one_mul, abs_of_nonneg hc]
    · push Not at hc; rw [neg_one_mul, abs_of_neg hc]
  let x₁ : ℕ → ℝ := fun k ↦ σ / (k + 1 : ℝ)
  let u : ℕ → ℝ := fun k ↦ 2 * c + x₁ k / 2
  let v : ℕ → ℝ := fun k ↦ -c - x₁ k / 2
  have hx₁_ne : ∀ k, x₁ k ≠ 0 := fun _ ↦
    div_ne_zero (fun h0 ↦ by simp [h0] at hσ_abs) (by positivity)
  have hu_abs : ∀ k, |u k| = 2 * |c| + 1 / (2 * (k + 1 : ℝ)) := fun k ↦ by
    have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hprod : σ * u k = 2 * |c| + 1 / (2 * (k + 1 : ℝ)) := by
      dsimp [u, x₁]; rw [← hσc, ← hσ_sq]; field_simp [hk0]
    calc |u k| = |σ| * |u k| := by rw [hσ_abs, one_mul]
      _ = |σ * u k| := (abs_mul σ (u k)).symm
      _ = 2 * |c| + 1 / (2 * (k + 1 : ℝ)) := by rw [hprod, abs_of_pos (by positivity)]
  have hu_ne : ∀ k, u k ≠ 0 := fun k h0 ↦ by
    have habs := hu_abs k; rw [h0, abs_zero] at habs
    linarith [show 0 < 2 * |c| + 1 / (2 * (k + 1 : ℝ)) by positivity]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 ![x₁ k, u k / (x₁ k) ^ 2, v k / ((x₁ k) ^ 2 * u k)]
  have hx₁_lim : Tendsto x₁ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine ⟨xSeq, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun k ↦ (?_ : (k + 1 : ℝ) / 2 ≤ |(xSeq k) 1|).trans
      (abs_apply_le_norm (xSeq k) 1)) (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    change (k + 1 : ℝ) / 2 ≤ |u k / (x₁ k) ^ 2|
    have hx₁_sq : (x₁ k) ^ 2 = 1 / (k + 1 : ℝ) ^ 2 := by dsimp [x₁]; rw [div_pow, hσ_sq]
    rw [abs_div, hu_abs k, abs_of_pos (sq_pos_of_ne_zero (hx₁_ne k)), hx₁_sq]
    have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
    exact (by field_simp [hk0] : (k + 1 : ℝ) / 2 =
      (1 / (2 * (k + 1 : ℝ))) / (1 / (k + 1 : ℝ) ^ 2)).trans_le
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg c]) (by positivity))
  · have hval : ∀ k, remark35iiMap (xSeq k) 0 = c + x₁ k := fun k ↦ by
      change x₁ k + (x₁ k) ^ 2 * (u k / (x₁ k) ^ 2) +
          (x₁ k) ^ 4 * (u k / (x₁ k) ^ 2) * (v k / ((x₁ k) ^ 2 * u k)) = c + x₁ k
      have hx0 := hx₁_ne k; have hu0 := hu_ne k
      rw [← (by dsimp [u, v]; ring : u k + v k = c)]; field_simp [hx0, hu0]; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ k, ‖remark35iiMap (xSeq k) - t‖ = |x₁ k| := fun k ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hsub : (remark35iiMap (xSeq k) - t) 0 = x₁ k := by
        change remark35iiMap (xSeq k) 0 - c = x₁ k; rw [hval k, add_sub_cancel_left]
      rw [hsub, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    simp_rw [hnorm]; simpa using hx₁_lim.abs
  · simp_rw [rabierNu_dim_one]
    have hg0 : ∀ k, gradient (fun y ↦ remark35iiMap y 0) (xSeq k) 0 = 0 := fun k ↦ by
      rw [gradient_remark35iiMap]
      change 1 + 2 * x₁ k * (u k / (x₁ k) ^ 2) +
          4 * (x₁ k) ^ 3 * (u k / (x₁ k) ^ 2) * (v k / ((x₁ k) ^ 2 * u k)) = 0
      have hx0 := hx₁_ne k; have hu0 := hu_ne k
      have hlin : 2 * u k + 4 * v k = -x₁ k := by dsimp [u, v]; ring
      rw [(by field_simp [hx0, hu0]; ring : 1 + 2 * x₁ k * (u k / (x₁ k) ^ 2) +
        4 * (x₁ k) ^ 3 * (u k / (x₁ k) ^ 2) * (v k / ((x₁ k) ^ 2 * u k)) =
          1 + (2 * u k + 4 * v k) / x₁ k), hlin, neg_div_self hx0, add_neg_cancel]
    have hg1_lim : Tendsto (fun k ↦ gradient (fun y ↦ remark35iiMap y 0) (xSeq k) 1)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hx₁_lim.pow 2))
      rw [gradient_remark35iiMap, Real.norm_eq_abs]
      change |(x₁ k) ^ 2 + (x₁ k) ^ 4 * (v k / ((x₁ k) ^ 2 * u k))| ≤ (x₁ k) ^ 2
      have hx0 := hx₁_ne k; have hu0 := hu_ne k
      have hid : (x₁ k) ^ 2 + (x₁ k) ^ 4 * (v k / ((x₁ k) ^ 2 * u k)) =
          (x₁ k) ^ 2 * (c / u k) := by
        rw [← (by dsimp [u, v]; ring : u k + v k = c)]; field_simp [hx0, hu0]
      rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div]
      refine mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (abs_pos.mpr hu0)).mpr ?_)
      rw [hu_abs k]; linarith [abs_nonneg c, show (0 : ℝ) ≤ 1 / (2 * (k + 1 : ℝ)) by positivity]
    have hg2_lim : Tendsto (fun k ↦ gradient (fun y ↦ remark35iiMap y 0) (xSeq k) 2)
        atTop (𝓝 0) := by
      have hid : ∀ k, gradient (fun y ↦ remark35iiMap y 0) (xSeq k) 2 = (x₁ k) ^ 2 * u k :=
        fun k ↦ by
          rw [gradient_remark35iiMap]
          change (x₁ k) ^ 4 * (u k / (x₁ k) ^ 2) = (x₁ k) ^ 2 * u k
          have hx0 := hx₁_ne k; field_simp [hx0]
      simp_rw [hid]
      have hu_lim : Tendsto u atTop (𝓝 (2 * c)) := by
        simpa [u] using (tendsto_const_nhds (x := 2 * c)).add (hx₁_lim.div_const 2)
      simpa using (hx₁_lim.pow 2).mul hu_lim
    have hnorm_eq : ∀ k, ‖gradient (fun y ↦ remark35iiMap y 0) (xSeq k)‖ =
        √((gradient (fun y ↦ remark35iiMap y 0) (xSeq k) 1) ^ 2 +
          (gradient (fun y ↦ remark35iiMap y 0) (xSeq k) 2) ^ 2) := fun k ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hg0 k]; simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]; simpa using ((hg1_lim.pow 2).add (hg2_lim.pow 2)).sqrt

/-- The Palais–Smale value set at infinity of `remark35iiMap` has full dimension $1$. -/
theorem euclidSemialgebraicDim_palaisSmaleValuesAtInf_remark35iiMap :
    euclidSemialgebraicDim (palaisSmaleValuesAtInf remark35iiMap) = 1 := by
  rw [palaisSmaleValuesAtInf_remark35iiMap, euclidSemialgebraicDim_univ]; rfl

/-- Zero belongs to the tangency value set at infinity $T_\infty(f)$ of `remark35iiMap`. -/
theorem zero_mem_tangencyValuesAtInf_remark35iiMap :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ tangencyValuesAtInf remark35iiMap := by
  let x₁ : ℕ → ℝ := fun k ↦ 1 / (k + 4 : ℝ)
  have hex_s : ∀ k : ℕ, ∃ s ∈ Set.Icc (1 / 8 : ℝ) (1 / 2),
      1 - √(s + (x₁ k) ^ 2 * s ^ 2) *
        (2 + 4 * (x₁ k) ^ 2 * s - (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * s)) = 0 := fun k ↦ by
    have hx₁_pos : 0 < x₁ k := by dsimp [x₁]; positivity
    have hx₁_le : x₁ k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hx₁_sq_le : (x₁ k) ^ 2 ≤ 1 / 16 := by nlinarith
    have hx₁_pow6_le : (x₁ k) ^ 6 ≤ 1 / 4096 := by
      nlinarith [sq_nonneg (x₁ k), show (x₁ k) ^ 4 ≤ 1 / 256 by nlinarith]
    let H : ℝ → ℝ := fun s ↦ 1 - √(s + (x₁ k) ^ 2 * s ^ 2) *
      (2 + 4 * (x₁ k) ^ 2 * s - (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * s))
    have hH_cont : ContinuousOn H (Set.Icc (1 / 8 : ℝ) (1 / 2)) :=
      continuousOn_const.sub (ContinuousOn.mul
        ((continuous_id.add (continuous_const.mul (continuous_id.pow 2))).sqrt).continuousOn
        (((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).sub
          (ContinuousOn.div continuousOn_const
            ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) fun s hs ↦
              by linarith [mul_nonneg (sq_nonneg (x₁ k)) (by linarith [hs.1] : (0 : ℝ) ≤ s)])))
    have hH_lo : 0 ≤ H (1 / 8) := by
      have hsqrt_le : √((1 / 8 : ℝ) + (x₁ k) ^ 2 * (1 / 8) ^ 2) ≤ 2 / 5 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      have hfac_le : 2 + 4 * (x₁ k) ^ 2 * (1 / 8 : ℝ) -
          (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * (1 / 8 : ℝ)) ≤ 9 / 4 := by
        nlinarith [show 0 ≤ (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * (1 / 8 : ℝ)) by positivity]
      have hfac_nn : 0 ≤ 2 + 4 * (x₁ k) ^ 2 * (1 / 8 : ℝ) -
          (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * (1 / 8 : ℝ)) := by
        linarith [hx₁_pow6_le, sq_nonneg (x₁ k), show (x₁ k) ^ 6 /
          (1 + (x₁ k) ^ 2 * (1 / 8 : ℝ)) ≤ (x₁ k) ^ 6 from
            div_le_self (by positivity) (by nlinarith [sq_nonneg (x₁ k)])]
      have hprod := mul_le_mul hsqrt_le hfac_le hfac_nn (by norm_num)
      dsimp [H]; linarith
    have hH_hi : H (1 / 2) ≤ 0 := by
      have hsqrt_ge : (7 / 10 : ℝ) ≤ √((1 / 2 : ℝ) + (x₁ k) ^ 2 * (1 / 2) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (x₁ k)]
      have hfac_ge : (19 / 10 : ℝ) ≤ 2 + 4 * (x₁ k) ^ 2 * (1 / 2 : ℝ) -
          (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * (1 / 2 : ℝ)) := by
        nlinarith [hx₁_pow6_le, sq_nonneg (x₁ k), show (x₁ k) ^ 6 /
          (1 + (x₁ k) ^ 2 * (1 / 2 : ℝ)) ≤ (x₁ k) ^ 6 from
            div_le_self (by positivity) (by nlinarith [sq_nonneg (x₁ k)])]
      have hprod := mul_le_mul hsqrt_ge hfac_ge (by norm_num) (Real.sqrt_nonneg _)
      dsimp [H]; linarith
    exact intermediate_value_Icc' (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) hH_cont ⟨hH_hi, hH_lo⟩
  choose s hs_mem hs_eq using hex_s
  let x₂ : ℕ → ℝ := fun k ↦ √(s k + (x₁ k) ^ 2 * (s k) ^ 2) / x₁ k
  let x₃ : ℕ → ℝ := fun k ↦ -(1 + (x₁ k) ^ 2 * s k) / (x₁ k) ^ 2
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ WithLp.toLp 2 ![x₁ k, x₂ k, x₃ k]
  refine mem_tangencyValuesAtInf_iff.mpr ⟨xSeq, fun k ↦ ?_, ?_, ?_⟩
  · rw [mem_tangencyVariety_iff]
    have hx₁_pos : 0 < x₁ k := by dsimp [x₁]; positivity
    have hx₁_ne : x₁ k ≠ 0 := hx₁_pos.ne'
    have hs_pos : 0 < s k := by linarith [(hs_mem k).1]
    have h1_pos : 0 < 1 + (x₁ k) ^ 2 * s k := by positivity
    have hx₃_ne : x₃ k ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1_pos.ne') (pow_ne_zero 2 hx₁_ne)
    let μ : ℝ := -((x₁ k) ^ 4 * x₂ k / x₃ k)
    refine ⟨![1], μ, Or.inl fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, gradient_remark35iiMap]
    have hx₂_sq : (x₂ k) ^ 2 = -s k * x₃ k := by
      dsimp [x₂, x₃]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hx₁_ne]
    ext j; fin_cases j
    · change (1 + 2 * x₁ k * x₂ k + 4 * (x₁ k) ^ 3 * x₂ k * x₃ k) + μ * x₁ k = 0
      have hx₁x₂ : x₁ k * x₂ k = √(s k + (x₁ k) ^ 2 * (s k) ^ 2) := mul_div_cancel₀ _ hx₁_ne
      have hid : (1 + 2 * x₁ k * x₂ k + 4 * (x₁ k) ^ 3 * x₂ k * x₃ k) + μ * x₁ k =
          1 - (x₁ k * x₂ k) *
            (2 + 4 * (x₁ k) ^ 2 * s k - (x₁ k) ^ 6 / (1 + (x₁ k) ^ 2 * s k)) := by
        dsimp [μ, x₃]; have h1ne := h1_pos.ne'; field_simp [hx₁_ne, h1ne]; ring
      rw [hid, hx₁x₂]; exact hs_eq k
    · change ((x₁ k) ^ 2 + (x₁ k) ^ 4 * x₃ k) + μ * x₂ k = 0
      have hterm1 : (x₁ k) ^ 2 + (x₁ k) ^ 4 * x₃ k = -(x₁ k) ^ 4 * s k := by
        dsimp [x₃]; field_simp [hx₁_ne]; ring
      dsimp [μ]; rw [hterm1]
      calc -(x₁ k) ^ 4 * s k + -((x₁ k) ^ 4 * x₂ k / x₃ k) * x₂ k
          = -(x₁ k) ^ 4 * s k - (x₁ k) ^ 4 * (x₂ k) ^ 2 / x₃ k := by ring
        _ = 0 := by rw [hx₂_sq]; field_simp [hx₃_ne]; ring
    · change (x₁ k) ^ 4 * x₂ k + μ * x₃ k = 0
      dsimp [μ]; field_simp [hx₃_ne]; ring
  · refine tendsto_atTop_mono (fun k ↦ (?_ : (k : ℝ) ≤ |x₃ k|).trans
      (abs_apply_le_norm (xSeq k) 2)) tendsto_natCast_atTop_atTop
    have hs_nn : 0 ≤ s k := by linarith [(hs_mem k).1]
    have hx₁_sq : (x₁ k) ^ 2 = 1 / (k + 4 : ℝ) ^ 2 := by dsimp [x₁]; rw [div_pow, one_pow]
    rw [abs_of_neg (div_neg_of_neg_of_pos (by nlinarith) (by dsimp [x₁]; positivity))]
    dsimp [x₃]; rw [hx₁_sq]
    have hge : (k + 4 : ℝ) ^ 2 ≤ (1 + 1 / (k + 4 : ℝ) ^ 2 * s k) / (1 / (k + 4 : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_one_div_cancel (by positivity : (k + 4 : ℝ) ^ 2 ≠ 0),
        show 0 ≤ 1 / (k + 4 : ℝ) ^ 2 * s k by positivity]
    nlinarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hx₁_lim : Tendsto x₁ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hx₁_lim.const_mul 2)
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)]
    have hx₁_pos : 0 < x₁ k := by dsimp [x₁]; positivity
    have hx₁_ne : x₁ k ≠ 0 := hx₁_pos.ne'
    have hx₁_le1 : x₁ k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hs_hi : s k ≤ 1 / 2 := (hs_mem k).2
    have hs_nn : 0 ≤ s k := by linarith [(hs_mem k).1]
    have hval : remark35iiMap (xSeq k) 0 =
        x₁ k - (x₁ k) ^ 3 * s k * √(s k + (x₁ k) ^ 2 * (s k) ^ 2) := by
      change x₁ k + (x₁ k) ^ 2 * x₂ k + (x₁ k) ^ 4 * x₂ k * x₃ k = _
      dsimp [x₂, x₃]; field_simp [hx₁_ne]; ring
    rw [hval]
    have hsq1 : (x₁ k) ^ 2 ≤ 1 := by nlinarith
    have hsq2 : (s k) ^ 2 ≤ 1 / 4 := by nlinarith
    have hsqrt_le : √(s k + (x₁ k) ^ 2 * (s k) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [mul_le_mul hsq1 hsq2 (sq_nonneg _) zero_le_one])
    have hprod_le : (x₁ k) ^ 3 * s k * √(s k + (x₁ k) ^ 2 * (s k) ^ 2) ≤ x₁ k := by
      have hfac1 : s k * √(s k + (x₁ k) ^ 2 * (s k) ^ 2) ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (s k + (x₁ k) ^ 2 * (s k) ^ 2)]
      have h3 : (x₁ k) ^ 3 ≤ x₁ k := by
        calc (x₁ k) ^ 3 = x₁ k * (x₁ k) ^ 2 := by ring
          _ ≤ x₁ k * 1 := mul_le_mul_of_nonneg_left hsq1 hx₁_pos.le
          _ = x₁ k := mul_one _
      exact (by ring : (x₁ k) ^ 3 * s k * √(s k + (x₁ k) ^ 2 * (s k) ^ 2) =
        (x₁ k) ^ 3 * (s k * √(s k + (x₁ k) ^ 2 * (s k) ^ 2))).trans_le
        ((mul_le_mul_of_nonneg_left hfac1 (by positivity)).trans (by linarith))
    rw [abs_le]; exact ⟨by linarith, by linarith [show 0 ≤ (x₁ k) ^ 3 * s k *
      √(s k + (x₁ k) ^ 2 * (s k) ^ 2) by positivity]⟩

/-- For `remark35iiMap`, $\dim T_\infty(f) = 0$. -/
theorem euclidSemialgebraicDim_tangencyValuesAtInf_remark35iiMap :
    euclidSemialgebraicDim (tangencyValuesAtInf remark35iiMap) = 0 := by
  obtain ⟨d, _, hd⟩ := exists_natCast_eq_euclidSemialgebraicDim
    ⟨0, zero_mem_tangencyValuesAtInf_remark35iiMap⟩
  have hle := isPolynomialMap_remark35iiMap.euclidSemialgebraicDim_tangencyValuesAtInf_le le_rfl
  rw [hd] at hle ⊢; norm_cast at hle ⊢; omega
end Proposition32

/-! ### 3. Sections, Bounded Sections, Remark 3.6(i)–(iii), and Example 3.2 -/

section SectionsAndBoundedSections
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The **section** $[A]_{\bar t} = A \cap \{t \in \mathbb{R}^m \mid t \le \bar t\}$ of a set
$A \subseteq \mathbb{R}^m$ at $\bar t \in \mathbb{R}^m$. -/
def sectionAt (A : Set (EuclideanSpace ℝ (Fin m))) (tbar : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) := A ∩ {t | euclidLE t tbar}
theorem sectionAt_def (A : Set (EuclideanSpace ℝ (Fin m))) (tbar : EuclideanSpace ℝ (Fin m)) :
    sectionAt A tbar = A ∩ {t | euclidLE t tbar} := rfl
@[simp, grind =] theorem mem_sectionAt_iff {A : Set (EuclideanSpace ℝ (Fin m))}
    {tbar t : EuclideanSpace ℝ (Fin m)} :
    t ∈ sectionAt A tbar ↔ t ∈ A ∧ euclidLE t tbar := Iff.rfl

/-- Orthant-difference representation $[A]_{\bar t} = A \cap (\bar t - \mathbb{R}^m_+)$. -/
theorem sectionAt_eq_inter_sub_nonnegOrthant (A : Set (EuclideanSpace ℝ (Fin m)))
    (tbar : EuclideanSpace ℝ (Fin m)) :
    sectionAt A tbar = A ∩ {t | ∃ v ∈ nonnegOrthant m, t = tbar - v} := by
  ext t
  simp only [mem_sectionAt_iff, mem_inter_iff, mem_ofPred_eq, euclidLE_iff_sub_mem_nonnegOrthant]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨tbar - t, h, (sub_sub_cancel tbar t).symm⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩; simpa using hv

/-- Extended section $[A]_{\bar t} = A \cap \{t \in \mathbb{R}^m \mid t \le \bar t\}$ for
$\bar t \in (\mathbb{R} \cup \{+\infty\})^m$. -/
def sectionAtTop (A : Set (EuclideanSpace ℝ (Fin m))) (tbar : Fin m → WithTop ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := A ∩ {t | euclidLETop t tbar}
theorem sectionAtTop_def (A : Set (EuclideanSpace ℝ (Fin m))) (tbar : Fin m → WithTop ℝ) :
    sectionAtTop A tbar = A ∩ {t | euclidLETop t tbar} := rfl
@[simp, grind =] theorem mem_sectionAtTop_iff {A : Set (EuclideanSpace ℝ (Fin m))}
    {tbar : Fin m → WithTop ℝ} {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ sectionAtTop A tbar ↔ t ∈ A ∧ euclidLETop t tbar := Iff.rfl

/-- Compatibility of `sectionAtTop` on finite vectors `toWithTopVec tbar` with `sectionAt`. -/
@[simp] theorem sectionAtTop_toWithTopVec (A : Set (EuclideanSpace ℝ (Fin m)))
    (tbar : EuclideanSpace ℝ (Fin m)) :
    sectionAtTop A (toWithTopVec tbar) = sectionAt A tbar := by ext t; simp

/-- A section $[A]_{\bar t}$ is **bounded** if $[A]_{\bar t} \subseteq a + \mathbb{R}^m_+$ for
some $a \in \mathbb{R}^m$. -/
def IsBoundedSection (A : Set (EuclideanSpace ℝ (Fin m)))
    (tbar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ a : EuclideanSpace ℝ (Fin m), sectionAt A tbar ⊆ {t | ∃ v ∈ nonnegOrthant m, t = a + v}
theorem isBoundedSection_def (A : Set (EuclideanSpace ℝ (Fin m)))
    (tbar : EuclideanSpace ℝ (Fin m)) : IsBoundedSection A tbar =
      (∃ a : EuclideanSpace ℝ (Fin m),
        sectionAt A tbar ⊆ {t | ∃ v ∈ nonnegOrthant m, t = a + v}) := rfl
/-- Coordinatewise characterization of `IsBoundedSection`. -/
theorem isBoundedSection_iff_euclidLE {A : Set (EuclideanSpace ℝ (Fin m))}
    {tbar : EuclideanSpace ℝ (Fin m)} : IsBoundedSection A tbar ↔
      ∃ a : EuclideanSpace ℝ (Fin m), ∀ t ∈ sectionAt A tbar, euclidLE a t := by
  rw [isBoundedSection_def]
  refine exists_congr fun a ↦ ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := h ht; exact fun i ↦ le_add_of_nonneg_right (hv i)
  · exact ⟨t - a, euclidLE_iff_sub_mem_nonnegOrthant.mp (h t ht), (add_sub_cancel a t).symm⟩

/-- A section $[A]_{\bar t}$ is bounded iff it is metrically bounded in $\mathbb{R}^m$. -/
theorem isBoundedSection_iff_isBounded {A : Set (EuclideanSpace ℝ (Fin m))}
    {tbar : EuclideanSpace ℝ (Fin m)} :
    IsBoundedSection A tbar ↔ Bornology.IsBounded (sectionAt A tbar) := by
  rw [isBoundedSection_iff_euclidLE, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ⟨WithLp.toLp 2 (fun _ ↦ -max R 0), fun t ht i ↦ ?_⟩⟩
  · let R : ℝ := √(∑ i : Fin m, (max |a i| |tbar i|) ^ 2)
    refine ⟨R, fun t ht ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖t‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      dsimp [R]; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |t i| ≤ max |a i| |tbar i| := abs_le.mpr
        ⟨by linarith [ha t ht i, neg_abs_le (a i), le_max_left |a i| |tbar i|],
          by linarith [ht.2 i, le_abs_self (tbar i), le_max_right |a i| |tbar i|]⟩
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [Real.sqrt_nonneg (∑ i : Fin m, (max |a i| |tbar i|) ^ 2), norm_nonneg t]
  · have hd : dist t 0 ≤ R := hR ht
    rw [dist_zero_right] at hd; change -max R 0 ≤ t i
    linarith [abs_apply_le_norm t i, neg_abs_le (t i), le_max_left R 0]
/-- Metric boundedness of any bounded section $[A]_{\bar t}$. -/
theorem IsBoundedSection.isBounded {A : Set (EuclideanSpace ℝ (Fin m))}
    {tbar : EuclideanSpace ℝ (Fin m)} (hbdd : IsBoundedSection A tbar) :
    Bornology.IsBounded (sectionAt A tbar) := isBoundedSection_iff_isBounded.mp hbdd

/-- If $\bar x$ is a Pareto solution of $f$, $[f(\mathbb{R}^n)]_{f(\bar x)} = \{f(\bar x)\}$. -/
theorem sectionAt_range_eq_singleton_of_mem_paretoSolutions
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : xBar ∈ paretoSolutions f) :
    sectionAt (Set.range f) (f xBar) = {f xBar} := by
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE] at hx
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨xBar, rfl⟩, euclidLE_refl _⟩)
  rintro _ ⟨⟨x, rfl⟩, hle⟩; exact mem_singleton_iff.mpr (hx.2 x hle)
/-- If $\bar x$ is a Pareto solution of $f$, $[f(\mathbb{R}^n)]_{f(\bar x)}$ is bounded. -/
theorem isBoundedSection_range_of_mem_paretoSolutions
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : xBar ∈ paretoSolutions f) :
    IsBoundedSection (Set.range f) (f xBar) := by
  rw [isBoundedSection_iff_euclidLE, sectionAt_range_eq_singleton_of_mem_paretoSolutions hx]
  exact ⟨f xBar, fun t ht ↦ mem_singleton_iff.mp ht ▸ euclidLE_refl _⟩
/-- Existence of a Pareto solution implies that $f(\mathbb{R}^n)$ admits a bounded section. -/
theorem exists_isBoundedSection_range_of_nonempty_paretoSolutions
    (hne : (paretoSolutions f).Nonempty) :
    ∃ tbar ∈ Set.range f, IsBoundedSection (Set.range f) tbar :=
  let ⟨xBar, hxBar⟩ := hne
  ⟨f xBar, ⟨xBar, rfl⟩, isBoundedSection_range_of_mem_paretoSolutions hxBar⟩

/-- Sequential compactness characterization of bounded image sections $[f(\mathbb{R}^n)]_{\bar t}$.
-/
theorem isBoundedSection_range_iff_seq
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (tbar : EuclideanSpace ℝ (Fin m)) :
    IsBoundedSection (Set.range f) tbar ↔
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, euclidLE (f (x k)) tbar) →
        ∃ (t : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 t) := by
  rw [isBoundedSection_iff_isBounded, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨fun ⟨R, hR⟩ x hx_le ↦ ?_, fun hseq ↦ ?_⟩
  · obtain ⟨t, -, φ, hφ, hlim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).tendsto_subseq
        fun k ↦ hR ⟨⟨x k, rfl⟩, hx_le k⟩
    exact ⟨t, φ, hφ, hlim⟩
  · by_contra hnot; push Not at hnot
    have hex : ∀ k : ℕ, ∃ x, euclidLE (f x) tbar ∧ (k : ℝ) < ‖f x‖ := fun k ↦ by
      obtain ⟨_, ⟨⟨x, rfl⟩, hle⟩, hball⟩ := Set.not_subset.mp (hnot (k : ℝ))
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball; exact ⟨x, hle, hball⟩
    choose x hx_le hx_gt using hex
    obtain ⟨t, φ, hφ, hlim⟩ := hseq x hx_le
    refine not_tendsto_atTop_of_tendsto_nhds hlim.norm
      (tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop)
    exact (show (k : ℝ) ≤ (φ k : ℝ) by exact_mod_cast hφ.id_le k).trans (hx_gt (φ k)).le

/-- Inclusion $\widetilde{K}_{\infty, \le \bar t}(f) \subseteq [\widetilde{K}_\infty(f)]_{\bar t}$.
-/
theorem palaisSmaleSublevel_subset_sectionAtTop
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) :
    palaisSmaleSublevel f tbar ⊆ sectionAtTop (palaisSmaleValuesAtInf f) tbar :=
  fun _ ⟨x, hx_le, hx_norm, hx_f, hx_nu⟩ ↦ ⟨mem_palaisSmaleValuesAtInf_iff.mpr ⟨x, hx_norm, hx_f,
    hx_nu⟩, euclidLETop_of_tendsto hx_f (Eventually.of_forall hx_le)⟩
/-- Inclusion $K_{\infty, \le \bar t}(f) \subseteq [K_\infty(f)]_{\bar t}$. -/
theorem weakPalaisSmaleSublevel_subset_sectionAtTop
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) :
    weakPalaisSmaleSublevel f tbar ⊆ sectionAtTop (weakPalaisSmaleValuesAtInf f) tbar :=
  fun _ ⟨x, hx_le, hx_norm, hx_f, hx_wnu⟩ ↦ ⟨mem_weakPalaisSmaleValuesAtInf_iff.mpr ⟨x, hx_norm,
    hx_f, hx_wnu⟩, euclidLETop_of_tendsto hx_f (Eventually.of_forall hx_le)⟩
/-- Inclusion $T_{\infty, \le \bar t}(f) \subseteq [T_\infty(f)]_{\bar t}$. -/
theorem tangencySublevel_subset_sectionAtTop
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) :
    tangencySublevel f tbar ⊆ sectionAtTop (tangencyValuesAtInf f) tbar :=
  fun _ ⟨x, hx_tan, hx_le, hx_norm, hx_f⟩ ↦
    ⟨⟨x, hx_tan, hx_norm, hx_f⟩, euclidLETop_of_tendsto hx_f (Eventually.of_forall hx_le)⟩

/-! #### Example 3.2: Strict Sublevel Inclusion Witness -/

/-- The polynomial $f(x_1, x_2) = (x_1 x_2 - 1)^2 + x_1^2$ on $\mathbb{R}^2$. -/
noncomputable def example32Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(x 0 * x 1 - 1) ^ 2 + x 0 ^ 2]
theorem example32Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    example32Map x = WithLp.toLp 2 ![(x 0 * x 1 - 1) ^ 2 + x 0 ^ 2] := rfl
@[simp, grind =] theorem example32Map_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example32Map x 0 = (x 0 * x 1 - 1) ^ 2 + x 0 ^ 2 := rfl
/-- `example32Map` is a polynomial map $\mathbb{R}^2 \to \mathbb{R}^1$. -/
theorem isPolynomialMap_example32Map : IsPolynomialMap example32Map :=
  ⟨![(X 0 * X 1 - 1) ^ 2 + X 0 ^ 2], fun x i ↦ by fin_cases i; simp⟩
/-- `example32Map` is strictly positive on $\mathbb{R}^2$. -/
theorem example32Map_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < example32Map x 0 := by
  rw [example32Map_apply]
  by_cases hx0 : x 0 = 0
  · simp [hx0]
  · linarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 * x 1 - 1)]
/-- At sublevel $0$, $\widetilde{K}_{\infty, \le 0}(f) = \emptyset$ for `example32Map`. -/
theorem palaisSmaleSublevel_example32Map_zero :
    palaisSmaleSublevel example32Map (toWithTopVec 0) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro t ⟨x, hx_le, _, _, _⟩
  have hle : example32Map (x 0) 0 ≤ 0 := (euclidLETop_toWithTopVec_iff.mp (hx_le 0)) 0
  linarith [example32Map_pos (x 0)]
/-- At sublevel $0$, $K_{\infty, \le 0}(f) = \emptyset$ for `example32Map`. -/
theorem weakPalaisSmaleSublevel_example32Map_zero :
    weakPalaisSmaleSublevel example32Map (toWithTopVec 0) = ∅ :=
  eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel _ _)
    palaisSmaleSublevel_example32Map_zero
/-- At sublevel $0$, $T_{\infty, \le 0}(f) = \emptyset$ for `example32Map`. -/
theorem tangencySublevel_example32Map_zero :
    tangencySublevel example32Map (toWithTopVec 0) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro t ⟨x, _, hx_le, _, _⟩
  have hle : example32Map (x 0) 0 ≤ 0 := (euclidLETop_toWithTopVec_iff.mp (hx_le 0)) 0
  linarith [example32Map_pos (x 0)]

private lemma gradient_example32Map (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example32Map y 0) x =
      WithLp.toLp 2 ![2 * (x 0 * x 1 - 1) * x 1 + 2 * x 0, 2 * (x 0 * x 1 - 1) * x 0] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ example32Map y 0) =
      fun y ↦ MvPolynomial.eval y.ofLp
        ((X 0 * X 1 - 1) ^ 2 + X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) := by ext y; simp
  rw [heq, gradient_mvPolynomial_eval]; ext j; fin_cases j <;> simp <;> ring

private lemma zero_mem_tangencyValuesAtInf_example32Map :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ tangencyValuesAtInf example32Map := by
  have hweak : (0 : EuclideanSpace ℝ (Fin 1)) ∈ weakParetoValues example32Map := by
    rw [mem_weakParetoValues_iff_forall_lt]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
      fun x hlt ↦ (example32Map_pos x).not_gt (hlt 0)⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hε)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / (K + 1 : ℝ), (K + 1 : ℝ)]
    refine ⟨example32Map x, ⟨x, rfl⟩, ?_⟩
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), example32Map_apply]
    have hK0 : (K + 1 : ℝ) ≠ 0 := by positivity
    have hx_val : (x 0 * x 1 - 1) ^ 2 + x 0 ^ 2 = (1 / (K + 1 : ℝ)) ^ 2 := by
      change (1 / (K + 1 : ℝ) * (K + 1 : ℝ) - 1) ^ 2 + (1 / (K + 1 : ℝ)) ^ 2 = _
      rw [one_div_mul_cancel hK0, sub_self, zero_pow (by decide), zero_add]
    rw [hx_val, abs_of_nonneg (sq_nonneg _)]
    exact (pow_lt_pow_left₀ hK (by positivity) (by decide)).trans_eq (Real.sq_sqrt hε.le)
  have hsub :=
    isPolynomialMap_example32Map.weakParetoValues_subset_criticalValues_union_tangencyValuesAtInf
  rcases hsub hweak with hcrit | htan
  · rw [criticalValues_eq_image] at hcrit
    obtain ⟨x, _, hfx⟩ := hcrit
    have h0 : example32Map x 0 = 0 := congrArg (fun v ↦ v 0) hfx
    linarith [example32Map_pos x]
  · exact htan

private lemma palaisSmaleValuesAtInf_example32Map_subset :
    palaisSmaleValuesAtInf example32Map ⊆ {(0 : EuclideanSpace ℝ (Fin 1))} := by
  rintro t ht; rw [mem_palaisSmaleValuesAtInf_iff] at ht
  obtain ⟨x, hx_norm, hx_f, hx_nu⟩ := ht; simp_rw [rabierNu_dim_one] at hx_nu
  have hg0_lim : Tendsto (fun k ↦ 2 * (x k 0 * x k 1 - 1) * x k 1 + 2 * x k 0) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hx_nu)
    rw [Real.norm_eq_abs]
    calc |2 * (x k 0 * x k 1 - 1) * x k 1 + 2 * x k 0|
        = |gradient (fun y ↦ example32Map y 0) (x k) 0| := by rw [gradient_example32Map]; rfl
      _ ≤ ‖gradient (fun y ↦ example32Map y 0) (x k)‖ := abs_apply_le_norm _ 0
  have hf0_lim : Tendsto (fun k ↦ (x k 0 * x k 1 - 1) ^ 2 + (x k 0) ^ 2) atTop (𝓝 (t 0)) :=
    tendsto_apply_of_tendsto hx_f 0
  let M : ℝ := √(|t 0| + 1) + 1
  have hx0_le : ∀ᶠ k in atTop, |x k 0| ≤ M := by
    filter_upwards [hf0_lim.eventually (Iio_mem_nhds (lt_of_le_of_lt (le_abs_self (t 0))
      (lt_add_one |t 0|)))] with k hk
    have habs : |x k 0| ≤ √(|t 0| + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x k 0 * x k 1 - 1)])
    dsimp [M]; linarith
  have hx1_top : Tendsto (fun k ↦ |x k 1|) atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [hx0_le, hx_norm.eventually (eventually_ge_atTop (max B 0 + M + 1))]
      with k hk0 hkn
    have hsq : ‖x k‖ ^ 2 = (x k 0) ^ 2 + (x k 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsum : ‖x k‖ ≤ |x k 0| + |x k 1| := by
      nlinarith [norm_nonneg (x k), abs_nonneg (x k 0), abs_nonneg (x k 1),
        sq_abs (x k 0), sq_abs (x k 1)]
    linarith [le_max_left B 0]
  have hterm_lim : Tendsto (fun k ↦ x k 0 * x k 1 - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 1 + 2 * M)).div_atTop
        (hx1_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))
    filter_upwards [hx0_le, hx1_top.eventually (eventually_gt_atTop 0),
      Metric.tendsto_nhds.mp hg0_lim 1 zero_lt_one] with k hk0 hk1 hg0
    rw [Real.dist_eq, sub_zero] at hg0
    rw [Real.norm_eq_abs, le_div_iff₀ (by positivity : 0 < 2 * |x k 1|)]
    let A := 2 * (x k 0 * x k 1 - 1) * x k 1
    let B := 2 * x k 0
    have htri := abs_sub_le (A + B) 0 B
    rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at htri
    dsimp [A, B] at htri
    rw [abs_mul, abs_mul, abs_two, abs_mul, abs_two] at htri; linarith
  have hx0_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hx1_top))
    filter_upwards [hx1_top.eventually (eventually_gt_atTop 0),
      Metric.tendsto_nhds.mp hterm_lim 1 zero_lt_one] with k hk1 hterm
    rw [Real.dist_eq, sub_zero] at hterm
    rw [Real.norm_eq_abs, le_div_iff₀ hk1, ← abs_mul]
    linarith [show |x k 0 * x k 1| ≤ |x k 0 * x k 1 - 1| + 1 by
      simpa using abs_add_le (x k 0 * x k 1 - 1) 1]
  have hf0_zero : Tendsto (fun k ↦ (x k 0 * x k 1 - 1) ^ 2 + (x k 0) ^ 2) atTop (𝓝 0) := by
    simpa using (hterm_lim.pow 2).add (hx0_lim.pow 2)
  rw [mem_singleton_iff]; ext i; fin_cases i; exact tendsto_nhds_unique hf0_lim hf0_zero

/-- For `example32Map`, $\widetilde{K}_\infty(f) = \{0\}$. -/
theorem palaisSmaleValuesAtInf_example32Map : palaisSmaleValuesAtInf example32Map = {0} := by
  refine Subset.antisymm palaisSmaleValuesAtInf_example32Map_subset (singleton_subset_iff.mpr ?_)
  have h1 := isPolynomialMap_example32Map.tangencySublevel_subset_weakPalaisSmaleSublevel le_rfl ⊤
  rw [tangencySublevel_top_eq] at h1
  exact weakPalaisSmaleSublevel_subset_palaisSmaleSublevel example32Map ⊤
    (h1 zero_mem_tangencyValuesAtInf_example32Map)
/-- For `example32Map`, $K_\infty(f) = \{0\}$. -/
theorem weakPalaisSmaleValuesAtInf_example32Map :
    weakPalaisSmaleValuesAtInf example32Map = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · rw [← palaisSmaleValuesAtInf_example32Map]
    exact weakPalaisSmaleSublevel_subset_palaisSmaleSublevel example32Map ⊤
  · have h1 := isPolynomialMap_example32Map.tangencySublevel_subset_weakPalaisSmaleSublevel le_rfl ⊤
    rw [tangencySublevel_top_eq] at h1; exact h1 zero_mem_tangencyValuesAtInf_example32Map
/-- For `example32Map`, $T_\infty(f) = \{0\}$. -/
theorem tangencyValuesAtInf_example32Map : tangencyValuesAtInf example32Map = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr zero_mem_tangencyValuesAtInf_example32Map)
  rw [← tangencySublevel_top_eq, ← weakPalaisSmaleValuesAtInf_example32Map]
  exact isPolynomialMap_example32Map.tangencySublevel_subset_weakPalaisSmaleSublevel le_rfl ⊤
/-- For `example32Map`, $[\widetilde{K}_\infty(f)]_0 = \{0\}$. -/
theorem sectionAt_palaisSmaleValuesAtInf_example32Map_zero :
    sectionAt (palaisSmaleValuesAtInf example32Map) 0 = {0} := by
  rw [palaisSmaleValuesAtInf_example32Map]; ext t
  simp only [mem_sectionAt_iff, mem_singleton_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ euclidLE_refl 0⟩⟩
/-- For `example32Map`, $[K_\infty(f)]_0 = \{0\}$. -/
theorem sectionAt_weakPalaisSmaleValuesAtInf_example32Map_zero :
    sectionAt (weakPalaisSmaleValuesAtInf example32Map) 0 = {0} := by
  rw [weakPalaisSmaleValuesAtInf_example32Map]; ext t
  simp only [mem_sectionAt_iff, mem_singleton_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ euclidLE_refl 0⟩⟩
/-- For `example32Map`, $[T_\infty(f)]_0 = \{0\}$. -/
theorem sectionAt_tangencyValuesAtInf_example32Map_zero :
    sectionAt (tangencyValuesAtInf example32Map) 0 = {0} := by
  rw [tangencyValuesAtInf_example32Map]; ext t
  simp only [mem_sectionAt_iff, mem_singleton_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ euclidLE_refl 0⟩⟩
end SectionsAndBoundedSections

/-! ### 4. Properness at Sublevels, Remark 3.7, Converse-Failure Witness, and Theorem 3.2 -/

section PropernessAndTheorem32
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is **proper at sublevel $\bar t$** if for
every compact subset $A \subseteq [\mathbb{R}^m]_{\bar t}$, $f^{-1}(A)$ is compact. -/
def IsProperAtSublevel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ A ⊆ sectionAt Set.univ tbar, IsCompact A → IsCompact (f ⁻¹' A)
theorem isProperAtSublevel_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (tbar : EuclideanSpace ℝ (Fin m)) : IsProperAtSublevel f tbar =
      (∀ A ⊆ sectionAt Set.univ tbar, IsCompact A → IsCompact (f ⁻¹' A)) := rfl
/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is **proper** if it is proper at every
sublevel $\bar t \in \mathbb{R}^m$. -/
def IsProperMap (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ tbar : EuclideanSpace ℝ (Fin m), IsProperAtSublevel f tbar
theorem isProperMap_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsProperMap f = (∀ tbar : EuclideanSpace ℝ (Fin m), IsProperAtSublevel f tbar) := rfl
/-- A map $f$ is proper at every sublevel iff $f^{-1}(A)$ is compact for all compact $A$. -/
theorem isProperMap_iff_forall_isCompact_preimage :
    IsProperMap f ↔ ∀ A : Set (EuclideanSpace ℝ (Fin m)), IsCompact A → IsCompact (f ⁻¹' A) := by
  refine ⟨fun hprop A hA ↦ ?_, fun h tbar A _ hA ↦ h A hA⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hA.isBounded
  refine hprop (WithLp.toLp 2 (fun _ ↦ max R 0)) A (fun t ht ↦ ⟨trivial, fun i ↦ ?_⟩) hA
  have hd : dist t 0 ≤ R := hR ht
  rw [dist_zero_right] at hd; change t i ≤ max R 0
  linarith [abs_apply_le_norm t i, le_abs_self (t i), le_max_left R 0]

private lemma not_exists_unbounded_sublevel_tendsto_of_isProperAtSublevel
    {tbar : EuclideanSpace ℝ (Fin m)} (hprop : IsProperAtSublevel f tbar) :
    ¬ ∃ (t : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, euclidLETop (f (x k)) (toWithTopVec tbar)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) := by
  rintro ⟨t, x, hx_le, hx_norm, hx_f⟩
  have hx_le' : ∀ k, euclidLE (f (x k)) tbar := fun k ↦ euclidLETop_toWithTopVec_iff.mp (hx_le k)
  have ht_le : euclidLE t tbar :=
    (isClosed_setOf_euclidLE tbar).mem_of_tendsto hx_f (Eventually.of_forall hx_le')
  let A : Set (EuclideanSpace ℝ (Fin m)) := insert t (Set.range fun k ↦ f (x k))
  have hA_sub : A ⊆ sectionAt Set.univ tbar :=
    Set.insert_subset ⟨trivial, ht_le⟩ (Set.range_subset_iff.mpr fun k ↦ ⟨trivial, hx_le' k⟩)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (hprop A hA_sub hx_f.isCompact_insert_range).isBounded
  obtain ⟨k, hk⟩ := (hx_norm.eventually (eventually_gt_atTop R)).exists
  have hxk_R : dist (x k) 0 ≤ R := hR (Or.inr ⟨k, rfl⟩)
  rw [dist_zero_right] at hxk_R; linarith

/-- Properness at sublevel $\bar t$ implies $\widetilde{K}_{\infty, \le \bar t}(f) = \emptyset$. -/
theorem IsProperAtSublevel.palaisSmaleSublevel_eq_empty {tbar : EuclideanSpace ℝ (Fin m)}
    (hprop : IsProperAtSublevel f tbar) : palaisSmaleSublevel f (toWithTopVec tbar) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun t ⟨x, hx_le, hx_norm, hx_f, _⟩ ↦
    not_exists_unbounded_sublevel_tendsto_of_isProperAtSublevel hprop ⟨t, x, hx_le, hx_norm, hx_f⟩
/-- Properness at sublevel $\bar t$ implies $K_{\infty, \le \bar t}(f) = \emptyset$. -/
theorem IsProperAtSublevel.weakPalaisSmaleSublevel_eq_empty {tbar : EuclideanSpace ℝ (Fin m)}
    (hprop : IsProperAtSublevel f tbar) : weakPalaisSmaleSublevel f (toWithTopVec tbar) = ∅ :=
  eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel _ _)
    hprop.palaisSmaleSublevel_eq_empty
/-- Properness at sublevel $\bar t$ implies $T_{\infty, \le \bar t}(f) = \emptyset$. -/
theorem IsProperAtSublevel.tangencySublevel_eq_empty {tbar : EuclideanSpace ℝ (Fin m)}
    (hprop : IsProperAtSublevel f tbar) : tangencySublevel f (toWithTopVec tbar) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun t ⟨x, _, hx_le, hx_norm, hx_f⟩ ↦
    not_exists_unbounded_sublevel_tendsto_of_isProperAtSublevel hprop ⟨t, x, hx_le, hx_norm, hx_f⟩

/-! #### Converse-Failure Witness $f(x_1, x_2) = x_1 + x_2$ -/

/-- The linear polynomial $f(x_1, x_2) = x_1 + x_2$ on $\mathbb{R}^2$. -/
noncomputable def sumTwoVarsMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0 + x 1]
theorem sumTwoVarsMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    sumTwoVarsMap x = WithLp.toLp 2 ![x 0 + x 1] := rfl
@[simp, grind =] theorem sumTwoVarsMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sumTwoVarsMap x 0 = x 0 + x 1 := rfl
/-- `sumTwoVarsMap` is a polynomial map $\mathbb{R}^2 \to \mathbb{R}^1$. -/
theorem isPolynomialMap_sumTwoVarsMap : IsPolynomialMap sumTwoVarsMap :=
  ⟨![X 0 + X 1], fun x i ↦ by fin_cases i; simp⟩

/-- For every $\bar t$, $\widetilde{K}_{\infty, \le \bar t}(f) = \emptyset$ for `sumTwoVarsMap`. -/
theorem palaisSmaleSublevel_sumTwoVarsMap (tbar : Fin 1 → WithTop ℝ) :
    palaisSmaleSublevel sumTwoVarsMap tbar = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro t ⟨x, _, _, _, hx_nu⟩
  have hnu : ∀ k, rabierNu sumTwoVarsMap (x k) = √2 := fun k ↦ by
    rw [rabierNu_dim_one]
    have hgrad : gradient (fun y ↦ sumTwoVarsMap y 0) (x k) = WithLp.toLp 2 ![1, 1] := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ sumTwoVarsMap y 0) =
          fun y ↦ MvPolynomial.eval y.ofLp (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) := by ext y; simp
      rw [heq, gradient_mvPolynomial_eval]; ext j; fin_cases j <;> simp
    rw [hgrad, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  simp_rw [hnu] at hx_nu
  linarith [tendsto_nhds_unique tendsto_const_nhds hx_nu,
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
/-- For every $\bar t$, $K_{\infty, \le \bar t}(f) = \emptyset$ for `sumTwoVarsMap`. -/
theorem weakPalaisSmaleSublevel_sumTwoVarsMap (tbar : Fin 1 → WithTop ℝ) :
    weakPalaisSmaleSublevel sumTwoVarsMap tbar = ∅ :=
  eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel _ _)
    (palaisSmaleSublevel_sumTwoVarsMap tbar)
/-- For every $\bar t$, $T_{\infty, \le \bar t}(f) = \emptyset$ for `sumTwoVarsMap`. -/
theorem tangencySublevel_sumTwoVarsMap (tbar : Fin 1 → WithTop ℝ) :
    tangencySublevel sumTwoVarsMap tbar = ∅ :=
  eq_empty_of_subset (isPolynomialMap_sumTwoVarsMap.tangencySublevel_subset_weakPalaisSmaleSublevel
    le_rfl tbar) (weakPalaisSmaleSublevel_sumTwoVarsMap tbar)

/-- `sumTwoVarsMap` fails to be proper at every sublevel $\bar t \in \mathbb{R}^1$. -/
theorem not_isProperAtSublevel_sumTwoVarsMap (tbar : EuclideanSpace ℝ (Fin 1)) :
    ¬ IsProperAtSublevel sumTwoVarsMap tbar := fun hprop ↦ by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (hprop {tbar} (singleton_subset_iff.mpr ⟨trivial, euclidLE_refl tbar⟩)
      isCompact_singleton).isBounded
  let r : ℝ := max R 0 + 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, tbar 0 - r]
  have hx_le : dist x 0 ≤ R := hR (by
    rw [mem_preimage, mem_singleton_iff]; ext i; fin_cases i
    change r + (tbar 0 - r) = tbar 0; ring)
  rw [dist_zero_right] at hx_le
  have hr_le : |r| ≤ ‖x‖ := abs_apply_le_norm x 0
  rw [abs_of_pos (by dsimp [r]; linarith [le_max_right R 0])] at hr_le
  dsimp [r] at hr_le; linarith [le_max_left R 0]

/-! #### Theorem 3.2: Equivalence of Sublevel Properness, Palais–Smale, and M-Tameness -/

/-- For any polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ with $m \ge 1$ and any
$\bar t \in \mathbb{R}^m$ with $[f(\mathbb{R}^n)]_{\bar t}$ bounded, properness at sublevel
$\bar t$, the Palais–Smale condition, the weak Palais–Smale condition, and $M$-tameness at
sublevel $\bar t$ are mutually equivalent. -/
theorem IsPolynomialMap.isProperAtSublevel_tfae (hf : IsPolynomialMap f) (hm : 1 ≤ m)
    {tbar : EuclideanSpace ℝ (Fin m)} (hbdd : IsBoundedSection (Set.range f) tbar) :
    [IsProperAtSublevel f tbar, palaisSmaleSublevel f (toWithTopVec tbar) = ∅,
     weakPalaisSmaleSublevel f (toWithTopVec tbar) = ∅,
     tangencySublevel f (toWithTopVec tbar) = ∅].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.palaisSmaleSublevel_eq_empty
  tfae_have 2 → 3 := fun h ↦
    eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel f _) h
  tfae_have 3 → 4 := fun h ↦
    eq_empty_of_subset (hf.tangencySublevel_subset_weakPalaisSmaleSublevel hm _) h
  tfae_have 4 → 1 := by
    intro htan A hA_sub hA_compact
    refine Metric.isCompact_of_isClosed_isBounded (hA_compact.isClosed.preimage hf.continuous) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]; by_contra hnot; push Not at hnot
    have hex : ∀ k : ℕ, ∃ x ∈ f ⁻¹' A, (k + 1 : ℝ) < ‖x‖ := fun k ↦ by
      obtain ⟨x, hxA, hball⟩ := Set.not_subset.mp (hnot (k + 1 : ℝ))
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball; exact ⟨x, hxA, hball⟩
    choose x hxA hx_gt using hex
    have hy_ex : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
        ‖y‖ = ‖x k‖ ∧ euclidLETop (f y) (toWithTopVec tbar) ∧ y ∈ tangencyVariety f := fun k ↦ by
      obtain ⟨y, hy_norm, hy_le, -, hy_tan⟩ := exists_mem_tangencyVariety_sphere_sublevel
        (hf.contDiff (k := 1)) hm (toWithTopVec tbar)
        (lt_trans (by positivity : (0 : ℝ) < k + 1) (hx_gt k))
        (euclidLETop_toWithTopVec_iff.mpr (hA_sub (hxA k)).2)
      exact ⟨y, hy_norm, hy_le, hy_tan⟩
    choose y hy_norm hy_le hy_tan using hy_ex
    obtain ⟨t, φ, hφ, hlim⟩ := (isBoundedSection_range_iff_seq f tbar).mp hbdd y
      fun k ↦ euclidLETop_toWithTopVec_iff.mp (hy_le k)
    have hy_top : Tendsto (fun k ↦ ‖y k‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by rw [hy_norm k]; linarith [hx_gt k])
        tendsto_natCast_atTop_atTop
    have ht_mem : t ∈ tangencySublevel f (toWithTopVec tbar) :=
      ⟨fun k ↦ y (φ k), fun k ↦ hy_tan (φ k), fun k ↦ hy_le (φ k),
        hy_top.comp hφ.tendsto_atTop, hlim⟩
    rw [htan] at ht_mem; exact ht_mem
  tfae_finish

/-- If $f$ is continuous and proper at sublevel $\bar t$, $[f(\mathbb{R}^n)]_{\bar t}$ is closed.
-/
theorem IsProperAtSublevel.isClosed_sectionAt_range {tbar : EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hprop : IsProperAtSublevel f tbar) :
    IsClosed (sectionAt (Set.range f) tbar) := by
  rw [← isSeqClosed_iff_isClosed]; intro tSeq t htSeq ht_lim
  choose x hx_eq using fun k ↦ (htSeq k).1
  have ht_le : euclidLE t tbar := (isClosed_setOf_euclidLE tbar).mem_of_tendsto ht_lim
    (Eventually.of_forall fun k ↦ (htSeq k).2)
  let A : Set (EuclideanSpace ℝ (Fin m)) := insert t (Set.range tSeq)
  have hA_sub : A ⊆ sectionAt Set.univ tbar :=
    Set.insert_subset ⟨trivial, ht_le⟩ (Set.range_subset_iff.mpr fun k ↦ ⟨trivial, (htSeq k).2⟩)
  obtain ⟨xBar, -, φ, hφ, hx_lim⟩ :=
    (hprop A hA_sub ht_lim.isCompact_insert_range).tendsto_subseq fun k ↦
      (by change f (x k) ∈ A; rw [hx_eq k]; exact Or.inr ⟨k, rfl⟩ : x k ∈ f ⁻¹' A)
  exact ⟨⟨xBar, tendsto_nhds_unique ((hf.tendsto xBar).comp hx_lim)
    ((ht_lim.comp hφ.tendsto_atTop).congr fun k ↦ (hx_eq (φ k)).symm)⟩, ht_le⟩

/-- If $f$ is continuous, $[f(\mathbb{R}^n)]_{\bar t}$ is bounded, and $f$ is proper at sublevel
$\bar t$, then $[f(\mathbb{R}^n)]_{\bar t}$ is compact. -/
theorem IsProperAtSublevel.isCompact_sectionAt_range {tbar : EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hbdd : IsBoundedSection (Set.range f) tbar)
    (hprop : IsProperAtSublevel f tbar) : IsCompact (sectionAt (Set.range f) tbar) :=
  Metric.isCompact_of_isClosed_isBounded (hprop.isClosed_sectionAt_range hf) hbdd.isBounded

/-- For any polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ with $m \ge 1$ and any
$\bar t \in f(\mathbb{R}^n)$ with $[f(\mathbb{R}^n)]_{\bar t}$ bounded, properness, the
Palais–Smale condition, the weak Palais–Smale condition, and $M$-tameness at sublevel $\bar t$ are
equivalent, and when satisfied, $[f(\mathbb{R}^n)]_{\bar t}$ is nonempty and closed. -/
theorem theorem_3_2 (hf : IsPolynomialMap f) (hm : 1 ≤ m) {tbar : EuclideanSpace ℝ (Fin m)}
    (htbar : tbar ∈ Set.range f) (hbdd : IsBoundedSection (Set.range f) tbar) :
    [IsProperAtSublevel f tbar, palaisSmaleSublevel f (toWithTopVec tbar) = ∅,
     weakPalaisSmaleSublevel f (toWithTopVec tbar) = ∅,
     tangencySublevel f (toWithTopVec tbar) = ∅].TFAE ∧
    (IsProperAtSublevel f tbar →
      (sectionAt (Set.range f) tbar).Nonempty ∧ IsClosed (sectionAt (Set.range f) tbar)) :=
  ⟨hf.isProperAtSublevel_tfae hm hbdd, fun hprop ↦
    ⟨⟨tbar, htbar, euclidLE_refl tbar⟩, hprop.isClosed_sectionAt_range hf.continuous⟩⟩
end PropernessAndTheorem32

end Papers.arxiv_1611_07108
