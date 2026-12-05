/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Jan Heiland, "Exponential
   Stability and Stabilization of Extended Linearizations via Continuous Updates of Riccati
   Based Feedback", arXiv:1607.08441 (v1), https://arxiv.org/abs/1607.08441, DOI:
   https://doi.org/10.1002/rnc.3949. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1607_08441.Defs
public import Papers.arxiv_1607_08441.GlobalStability

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Local Conditions for Exponential Stability and Dynamic Integral Bounds

This module formalizes Section 3 (`chapters/stabexlin.tex`) of Benner and Heiland
(`arXiv:1607.08441v1`):

1. **Finite-horizon reachable sets (`sdcReachSlice`, `sdcReachTube`)**: formalization of the
   terminal reachable slice $X_T$ and trajectory reachable tube $X_{[0,T]}$ from Definition 3.1
   (with the finite-escape fallback `Set.univ`), together with bounded-tube existence of
   finite-horizon solutions (`forall_exists_sdcSolIcc_of_bounded_tube`).
2. **Repaired discrete-grid local exponential stability (`locConExpDec_repaired`,
   `locConExpDec_repaired_closedBall`)**: amending Theorem 3.3 by evaluating the vector-field
   bound $M_{\mathrm{tube}}$ over the full trajectory tube $X_{[0,t^*]}$ rather than the terminal
   slice $X_{t^*}$ and requiring terminal-slice inclusion $X_{t^*} \subseteq X_0$ (which holds
   automatically when $X_0 = \overline{B(0, R)}$).
3. **Repaired dynamic integral-mean estimate (`dynamicQuotient`, `dynamicBound`,
   `locConExpDec_dynamic_repaired`, `dynamicIntegral_le_of_isInClassSKLMOT`)**: amending Lemma 3.4
   (Eq. (17)) by enforcing the integral-mean bound uniformly across all intermediate times
   $\tau \in [0, t^*]$ along the rescaled Hinrichsen--Ilchmann shift schedule
   $\rho(\tau) = \max\{0, \tau - \sqrt{\log 2 / (K m^*)}\}$ (or $0$ when $K m^* = 0$).

## Source correspondence

- Compiled source: `arXiv:1607.08441v1` (`chapters/stabexlin.tex`, Section 3):
  - Definition 3.1: `sdcReachSlice`, `sdcReachTube`, `forall_exists_sdcSolIcc_of_bounded_tube`.
  - Theorem 3.3: `locConExpDec_repaired`, `locConExpDec_repaired_closedBall`.
  - Lemma 3.4 and Eqs. (17), (21): `dynamicQuotient`, `dynamicBound`,
    `dynamicIntegral_le_of_isInClassSKLMOT`, `locConExpDec_dynamic_repaired`.

## Formalization notes

- **Theorem 3.3**: the literal statement evaluates $M_{t^*} = \sup_{x \in X_{t^*}} \|A(x)x\|$
  over the terminal slice $X_{t^*}$ (assuming $M_t$ increases with $t$) and omits terminal-slice
  invariance $X_{t^*} \subseteq X_0$; amended in `locConExpDec_repaired` and
  `locConExpDec_repaired_closedBall` (counterexamples in `Counterexamples.lean` and
  `DynamicCounterexample.lean`).
- **Lemma 3.4 (Eq. (17))**: the literal statement optimizes $\rho \in \mathbb{R}_{\ge 0}$ at the
  single endpoint $t^*$ rather than enforcing the integral-mean bound at
  $\rho(\tau) = \max\{0, \tau - \sqrt{\log 2 / (K m^*)}\}$ across all intermediate times
  $\tau \in [0, t^*]$; amended in `locConExpDec_dynamic_repaired` (counterexample in
  `DynamicCounterexample.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1607_08441

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix.Norms.L2Operator Topology

section ReachableSets

variable {n : ℕ}

/-- Terminal reachable slice `X_T` of the SDC system `ξ'(t) = A (ξ t) ξ t` starting from `X₀` at
horizon `T`, with the `Set.univ` fallback when some `x₀ ∈ X₀` fails to admit a solution on `[0, T]`
(Definition 3.1). -/
noncomputable def sdcReachSlice
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  @ite _ (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀)
    (Classical.propDecidable _)
    { x | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ξ T = x }
    Set.univ

/-- Trajectory reachable tube `X_{[0,T]}` of the SDC system `ξ'(t) = A (ξ t) ξ t` starting from
`X₀` over `[0, T]`, with the `Set.univ` fallback when some `x₀ ∈ X₀` fails to admit a solution on
`[0, T]` (Definition 3.1). -/
noncomputable def sdcReachTube
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  @ite _ (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀)
    (Classical.propDecidable _)
    { x | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
      IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ∃ t ∈ Icc (0 : ℝ) T, ξ t = x }
    Set.univ

/-- Defining formula for `sdcReachSlice`. -/
theorem sdcReachSlice_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    sdcReachSlice A X₀ T =
      @ite _ (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀)
        (Classical.propDecidable _)
        { x | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ξ T = x }
        Set.univ :=
  rfl

/-- Defining formula for `sdcReachTube`. -/
theorem sdcReachTube_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    sdcReachTube A X₀ T =
      @ite _ (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀)
        (Classical.propDecidable _)
        { x | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ∃ t ∈ Icc (0 : ℝ) T, ξ t = x }
        Set.univ :=
  rfl

/-- Explicit set characterization of `sdcReachSlice` when every `x₀ ∈ X₀` admits a solution on
`[0, T]`. -/
theorem sdcReachSlice_eq_of_forall_exists
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀) :
    sdcReachSlice A X₀ T =
      { x | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ξ T = x } := by
  rw [sdcReachSlice_def]
  exact ite_eq_left hex

/-- Explicit set characterization of `sdcReachTube` when every `x₀ ∈ X₀` admits a solution on
`[0, T]`. -/
theorem sdcReachTube_eq_of_forall_exists
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀) :
    sdcReachTube A X₀ T =
      { x | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ∃ t ∈ Icc (0 : ℝ) T, ξ t = x } := by
  rw [sdcReachTube_def]
  exact ite_eq_left hex

/-- Membership characterization for `sdcReachSlice` when every initial state in `X₀` admits a
solution on `[0, T]`. -/
theorem mem_sdcReachSlice_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sdcReachSlice A X₀ T ↔
      ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ξ T = x := by
  rw [sdcReachSlice_eq_of_forall_exists hex, mem_ofPred_eq]

/-- Membership characterization for `sdcReachTube` when every initial state in `X₀` admits a
solution on `[0, T]`. -/
theorem mem_sdcReachTube_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sdcReachTube A X₀ T ↔
      ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        IsSDCSolIcc A T ξ ∧ ξ 0 ∈ X₀ ∧ ∃ t ∈ Icc (0 : ℝ) T, ξ t = x := by
  rw [sdcReachTube_eq_of_forall_exists hex, mem_ofPred_eq]

/-- Boundedness of the trajectory tube `sdcReachTube A X₀ T` implies that every initial state
`x₀ ∈ X₀` admits a finite-horizon SDC solution on `[0, T]` (handling both `n = 0` and `0 < n`). -/
theorem forall_exists_sdcSolIcc_of_bounded_tube
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hbdd : Bornology.IsBounded (sdcReachTube A X₀ T)) :
    ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀ := by
  by_cases hn : n = 0
  · subst hn
    intro x₀ _
    refine ⟨fun _ ↦ 0, (isSDCSolIcc_def A T (fun _ ↦ 0)).2 ⟨continuousOn_const, fun t _ ↦ ?_⟩,
      Subsingleton.elim 0 x₀⟩
    have hd : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 0))) 0 (Icc 0 T) t :=
      hasDerivWithinAt_const t (Icc 0 T) 0
    rwa [Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A 0) 0)] at hd
  · by_contra hnot
    have htube : sdcReachTube A X₀ T = Set.univ := by
      rw [sdcReachTube_def]
      exact ite_eq_right fun h ↦ False.elim (hnot h)
    rw [htube] at hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let x : EuclideanSpace ℝ (Fin n) :=
      (max R 0 + 1) • (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))
    have hx_mem : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR (mem_univ x)
    rw [mem_closedBall_zero_iff] at hx_mem
    have hsingle : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simp [EuclideanSpace.single]
    have hx_norm : ‖x‖ = max R 0 + 1 := by
      dsimp only [x]
      rw [norm_smul, hsingle, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]

/-- Any `A ∈ IsInClassSKLMOT` on `sdcReachTube A X₀ T` guarantees finite-horizon solution
existence on `[0, T]` for every `x₀ ∈ X₀`. -/
theorem IsInClassSKLMOT.forall_exists_sdcSolIcc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω T : ℝ}
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T)) :
    ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀ :=
  forall_exists_sdcSolIcc_of_bounded_tube hA.isBounded

/-- For `0 ≤ T`, the terminal slice `sdcReachSlice A X₀ T` is contained in `sdcReachTube A X₀ T`.
-/
theorem sdcReachSlice_subset_sdcReachTube
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 ≤ T) :
    sdcReachSlice A X₀ T ⊆ sdcReachTube A X₀ T := by
  by_cases hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀
  · rw [sdcReachSlice_eq_of_forall_exists hex, sdcReachTube_eq_of_forall_exists hex]
    rintro x ⟨ξ, hξ, hx₀, rfl⟩
    exact ⟨ξ, hξ, hx₀, T, ⟨hT, le_rfl⟩, rfl⟩
  · have hs : sdcReachSlice A X₀ T = Set.univ := by
      rw [sdcReachSlice_def]
      exact ite_eq_right fun h ↦ False.elim (hex h)
    have ht : sdcReachTube A X₀ T = Set.univ := by
      rw [sdcReachTube_def]
      exact ite_eq_right fun h ↦ False.elim (hex h)
    rw [hs, ht]

/-- For `0 ≤ T`, `X₀` is contained in `sdcReachTube A X₀ T`. -/
theorem subset_sdcReachTube
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 ≤ T) :
    X₀ ⊆ sdcReachTube A X₀ T := by
  by_cases hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T ξ ∧ ξ 0 = x₀
  · rw [sdcReachTube_eq_of_forall_exists hex]
    intro x₀ hx₀
    obtain ⟨ξ, hξ, h0⟩ := hex x₀ hx₀
    exact ⟨ξ, hξ, h0 ▸ hx₀, 0, ⟨le_rfl, hT⟩, h0⟩
  · have ht : sdcReachTube A X₀ T = Set.univ := by
      rw [sdcReachTube_def]
      exact ite_eq_right fun h ↦ False.elim (hex h)
    rw [ht]
    exact subset_univ X₀

/-- Any point `ξ t` (`t ∈ [0, T]`) of a finite-horizon SDC solution `ξ` starting in `X₀` belongs to
`sdcReachTube A X₀ T`. -/
theorem mem_sdcReachTube_of_isSDCSolIcc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ) (hx₀ : ξ 0 ∈ X₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ξ t ∈ sdcReachTube A X₀ T := by
  by_cases hex : ∀ y₀ ∈ X₀, ∃ η : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T η ∧ η 0 = y₀
  · exact (mem_sdcReachTube_iff hex).2 ⟨ξ, hξ, hx₀, t, ht, rfl⟩
  · have ht_univ : sdcReachTube A X₀ T = Set.univ := by
      rw [sdcReachTube_def]
      exact ite_eq_right fun h ↦ False.elim (hex h)
    rw [ht_univ]
    exact mem_univ _

/-- The terminal value `ξ T` of any finite-horizon SDC solution `ξ` starting in `X₀` belongs to
`sdcReachSlice A X₀ T`. -/
theorem mem_sdcReachSlice_of_isSDCSolIcc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A T ξ) (hx₀ : ξ 0 ∈ X₀) :
    ξ T ∈ sdcReachSlice A X₀ T := by
  by_cases hex : ∀ y₀ ∈ X₀, ∃ η : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A T η ∧ η 0 = y₀
  · exact (mem_sdcReachSlice_iff hex).2 ⟨ξ, hξ, hx₀, rfl⟩
  · have hs_univ : sdcReachSlice A X₀ T = Set.univ := by
      rw [sdcReachSlice_def]
      exact ite_eq_right fun h ↦ False.elim (hex h)
    rw [hs_univ]
    exact mem_univ _

end ReachableSets

section LocalExponentialDecay

variable {n : ℕ}

private lemma lipschitzOnWith_sdcField
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {LA : NNReal} (hA : LipschitzWith LA A) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x)
      (closedBall 0 R) := by
  let C : ℝ := ‖A 0‖ + (LA : ℝ) * R + 1
  have hC : 0 ≤ C := by positivity
  let L : NNReal := ⟨(LA : ℝ) * R + C, by positivity⟩
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  have hAy : ‖A y‖ ≤ C := by
    have h1 : ‖A y‖ - ‖A 0‖ ≤ dist (A y) (A 0) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    have h2 : dist (A y) (A 0) ≤ (LA : ℝ) * ‖y‖ := by
      simpa [dist_zero_right] using hA.dist_le_mul y 0
    have h3 : (LA : ℝ) * ‖y‖ ≤ (LA : ℝ) * R := mul_le_mul_of_nonneg_left hy LA.coe_nonneg
    linarith
  have hsplit :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x - Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) y =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y) := by
    ext i
    simp
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x‖ ≤ (LA : ℝ) * R * ‖x - y‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y)‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x - A y‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ ((LA : ℝ) * ‖x - y‖) * R := by
        gcongr
        simpa [dist_eq_norm] using hA.dist_le_mul x y
      _ = (LA : ℝ) * R * ‖x - y‖ := by ring
  have hterm2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖ ≤ C * ‖x - y‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)‖ * ‖x - y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A y‖ * ‖x - y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ C * ‖x - y‖ := by gcongr
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y) x‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (x - y)‖ := norm_add_le _ _
    _ ≤ (LA : ℝ) * R * ‖x - y‖ + C * ‖x - y‖ := add_le_add hterm1 hterm2
    _ = ((L : NNReal) : ℝ) * dist x y := by
      simp only [L, dist_eq_norm]
      rw [← add_mul]
      rfl

private lemma isSDCSolIcc_mono {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A t₂ ξ) :
    IsSDCSolIcc A t₁ ξ := by
  obtain ⟨hcont, hderiv⟩ := (isSDCSolIcc_def A t₂ ξ).1 hξ
  exact (isSDCSolIcc_def A t₁ ξ).2 ⟨hcont.mono (Icc_subset_Icc le_rfl ht),
    fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans ht⟩).mono (Icc_subset_Icc le_rfl ht)⟩

private lemma isSDCSolIcc_shift {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolOn A ξ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (T : ℝ) :
    IsSDCSolIcc A T (fun s ↦ ξ (t₀ + s)) := by
  obtain ⟨hcont, hderiv⟩ := (isSDCSolOn_def A ξ).1 hξ
  refine (isSDCSolIcc_def A T (fun s ↦ ξ (t₀ + s))).2
    ⟨hcont.comp (by fun_prop) fun s hs ↦ add_nonneg ht₀ hs.1, fun s hs ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Icc 0 T) s := by
    simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_add t₀
  have h2 := (hderiv (t₀ + s) (add_nonneg ht₀ hs.1)).scomp s h1
    (fun u hu ↦ add_nonneg ht₀ hu.1)
  rwa [one_smul] at h2

private lemma eqOn_of_isSDCSolIcc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {LA : NNReal} (hLA : LipschitzWith LA A) {b : ℝ} (_hb : 0 ≤ b)
    {ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ (Fin n)} (h₁ : IsSDCSolIcc A b ξ₁) (h₂ : IsSDCSolIcc A b ξ₂)
    (h0 : ξ₁ 0 = ξ₂ 0) :
    EqOn ξ₁ ξ₂ (Icc 0 b) := by
  obtain ⟨h₁_cont, h₁_deriv⟩ := (isSDCSolIcc_def A b ξ₁).1 h₁
  obtain ⟨h₂_cont, h₂_deriv⟩ := (isSDCSolIcc_def A b ξ₂).1 h₂
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).bddAbove_image h₁_cont.norm
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).bddAbove_image h₂_cont.norm
  let R : ℝ := max (max B₁ B₂) 0
  have hR : 0 ≤ R := le_max_right _ 0
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x
  obtain ⟨Lv, hLv⟩ := lipschitzOnWith_sdcField hLA (by positivity : 0 ≤ R + 1)
  have hLv_ball : LipschitzOnWith Lv v (ball 0 (R + 1)) := hLv.mono ball_subset_closedBall
  have h1_ball : ∀ s ∈ Ico (0 : ℝ) b, ξ₁ s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) b := Ico_subset_Icc_self hs
    rw [mem_ball_zero_iff]
    have hle1 : ‖ξ₁ s‖ ≤ B₁ := hB₁ ⟨s, hs_icc, rfl⟩
    have hle2 : B₁ ≤ R := le_trans (le_max_left B₁ B₂) (le_max_left _ 0)
    linarith
  have h2_ball : ∀ s ∈ Ico (0 : ℝ) b, ξ₂ s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) b := Ico_subset_Icc_self hs
    rw [mem_ball_zero_iff]
    have hle1 : ‖ξ₂ s‖ ≤ B₂ := hB₂ ⟨s, hs_icc, rfl⟩
    have hle2 : B₂ ≤ R := le_trans (le_max_right B₁ B₂) (le_max_left _ 0)
    linarith
  have h1_deriv : ∀ s ∈ Ico (0 : ℝ) b, HasDerivWithinAt ξ₁ (v (ξ₁ s)) (Ici s) s := by
    intro s hs
    have hd := (h₁_deriv s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc hs.1 le_rfl)
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
  have h2_deriv : ∀ s ∈ Ico (0 : ℝ) b, HasDerivWithinAt ξ₂ (v (ξ₂ s)) (Ici s) s := by
    intro s hs
    have hd := (h₂_deriv s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc hs.1 le_rfl)
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ y ↦ v y) (s := fun _ ↦ ball 0 (R + 1)) (a := (0 : ℝ)) (b := b)
    (fun _ _ ↦ hLv_ball) h₁_cont h1_deriv h1_ball h₂_cont h2_deriv h2_ball h0

private lemma sdcReachTube_subset_of_le
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hLA : ∃ LA : NNReal, LipschitzWith LA A)
    (hbdd : Bornology.IsBounded (sdcReachTube A X₀ T)) :
    sdcReachTube A X₀ t ⊆ sdcReachTube A X₀ T := by
  obtain ⟨LA, hLA⟩ := hLA
  have hexT := forall_exists_sdcSolIcc_of_bounded_tube hbdd
  have hext : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A t ξ ∧ ξ 0 = x₀ := by
    intro x₀ hx₀
    obtain ⟨ξ, hξ, h0⟩ := hexT x₀ hx₀
    exact ⟨ξ, isSDCSolIcc_mono htT hξ, h0⟩
  rw [sdcReachTube_eq_of_forall_exists hext, sdcReachTube_eq_of_forall_exists hexT]
  rintro x ⟨ξ, hξ, hx₀, s, hs, rfl⟩
  obtain ⟨η, hη, h0⟩ := hexT (ξ 0) hx₀
  have heq : EqOn ξ η (Icc 0 t) :=
    eqOn_of_isSDCSolIcc hLA ht hξ (isSDCSolIcc_mono htT hη) h0.symm
  exact ⟨η, hη, h0 ▸ hx₀, s, ⟨hs.1, hs.2.trans htT⟩, (heq hs).symm⟩

private lemma eqOn_globalSolution_cut_of_isSDCSolIcc
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {R tstar : ℝ} {Lcut : NNReal}
    (htube_R : sdcReachTube A X₀ tstar ⊆ closedBall 0 R)
    (hcut_lip : LipschitzWith Lcut
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A (TauCeti.radialRetraction (R + 1) x))
          (TauCeti.radialRetraction (R + 1) x)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin n)} (hη : IsSDCSolIcc A tstar η)
    (hη_mem : η 0 ∈ X₀)
    (h0 : ODE.globalSolution _ hcut_lip x₀ t₀ = η 0) :
    EqOn (fun s ↦ ODE.globalSolution _ hcut_lip x₀ (t₀ + s)) η (Icc 0 tstar) := by
  let vcut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A (TauCeti.radialRetraction (R + 1) x))
      (TauCeti.radialRetraction (R + 1) x)
  let ξ := ODE.globalSolution vcut hcut_lip x₀
  have hξ_deriv := ODE.hasDerivAt_globalSolution vcut hcut_lip x₀
  have hξ_cont := ODE.continuous_globalSolution_apply vcut hcut_lip x₀
  obtain ⟨hη_cont, hη_deriv⟩ := (isSDCSolIcc_def A tstar η).1 hη
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun _ y ↦ vcut y) (s := fun _ ↦ univ) (a := (0 : ℝ)) (b := tstar)
    (fun _ _ ↦ hcut_lip.lipschitzOnWith)
    (hξ_cont.comp (by fun_prop)).continuousOn
    (fun s _ ↦ ?_)
    (fun _ _ ↦ mem_univ _)
    hη_cont
    (fun s hs ↦ ?_)
    (fun _ _ ↦ mem_univ _)
    (by
      have h0' : ξ (t₀ + 0) = η 0 := by
        rw [add_zero]
        exact h0
      exact h0')
  · have hd := ((hξ_deriv (t₀ + s)).scomp s
      ((hasDerivAt_id s).const_add t₀)).hasDerivWithinAt (s := Ici s)
    rw [one_smul] at hd
    exact hd
  · have hmem_tube : η s ∈ sdcReachTube A X₀ tstar :=
      mem_sdcReachTube_of_isSDCSolIcc hη hη_mem (Ico_subset_Icc_self hs)
    have hnorm : ‖η s‖ ≤ R + 1 :=
      le_trans (mem_closedBall_zero_iff.1 (htube_R hmem_tube)) (by linarith)
    have hret : TauCeti.radialRetraction (R + 1) (η s) = η s :=
      TauCeti.radialRetraction_of_norm_le hnorm
    have hd := (hη_deriv s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc hs.1 le_rfl)
    have hd' := hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
    have hvcut_eq : vcut (η s) = Matrix.toEuclideanCLM (𝕜 := ℝ) (A (η s)) (η s) := by
      dsimp only [vcut]
      rw [hret]
    rwa [hvcut_eq]

private lemma exists_sdcSolOn_staying_in_tube
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω T tstar : ℝ}
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (htstar_pos : 0 < tstar) (htstar_le : tstar ≤ T)
    (hinv : sdcReachSlice A X₀ tstar ⊆ X₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
      IsSDCSolOn A ξ ∧ ξ 0 = x₀ ∧
      (∀ k : ℕ, ξ ((k : ℝ) * tstar) ∈ X₀) ∧
      (∀ t ≥ (0 : ℝ), ξ t ∈ sdcReachTube A X₀ tstar) := by
  obtain ⟨LA, hLA⟩ := hA.lipschitz
  have hexT := hA.forall_exists_sdcSolIcc
  have hext : ∀ y₀ ∈ X₀, ∃ η : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar η ∧ η 0 = y₀ :=
    fun y₀ hy₀ ↦ let ⟨η, hη, h0⟩ := hexT y₀ hy₀; ⟨η, isSDCSolIcc_mono htstar_le hη, h0⟩
  have hsub : sdcReachTube A X₀ tstar ⊆ sdcReachTube A X₀ T :=
    sdcReachTube_subset_of_le htstar_pos.le htstar_le ⟨LA, hLA⟩ hA.isBounded
  have hbdd_tstar : Bornology.IsBounded (sdcReachTube A X₀ tstar) := hA.isBounded.subset hsub
  obtain ⟨R₀, hR₀⟩ := hbdd_tstar.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have htube_R : sdcReachTube A X₀ tstar ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x
  obtain ⟨Lv, hLv⟩ := lipschitzOnWith_sdcField hLA (by positivity : 0 ≤ R + 1)
  let vcut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ v (TauCeti.radialRetraction (R + 1) x)
  have hvcut_lip : LipschitzWith (Lv * 2) vcut := hLv.comp_radialRetraction (by positivity)
  let ξ : ℝ → EuclideanSpace ℝ (Fin n) := ODE.globalSolution vcut hvcut_lip x₀
  have hξ_deriv := ODE.hasDerivAt_globalSolution vcut hvcut_lip x₀
  have hξ_cont := ODE.continuous_globalSolution_apply vcut hvcut_lip x₀
  have hξ_zero := ODE.globalSolution_zero vcut hvcut_lip x₀
  have hstep : ∀ k : ℕ,
      ξ ((k : ℝ) * tstar) ∈ X₀ ∧
      ∀ s ∈ Icc (0 : ℝ) tstar, ξ ((k : ℝ) * tstar + s) ∈ sdcReachTube A X₀ tstar := by
    intro k
    induction k with
    | zero =>
      have hk0 : ξ ((0 : ℕ) * tstar) ∈ X₀ := by
        dsimp only [ξ]
        rw [Nat.cast_zero, zero_mul, hξ_zero]
        exact hx₀
      refine ⟨hk0, ?_⟩
      obtain ⟨η, hη, hη0⟩ := hext x₀ hx₀
      have h0_eq : ODE.globalSolution vcut hvcut_lip x₀ 0 = η 0 := by
        rw [hξ_zero, hη0]
      have heq := eqOn_globalSolution_cut_of_isSDCSolIcc htube_R hvcut_lip hη (hη0 ▸ hx₀) h0_eq
      intro s hs
      have heq_s : ξ ((0 : ℕ) * tstar + s) = η s := by
        rw [Nat.cast_zero, zero_mul]
        exact heq hs
      rw [heq_s]
      exact mem_sdcReachTube_of_isSDCSolIcc hη (hη0 ▸ hx₀) hs
    | succ k ih =>
      obtain ⟨hk_mem, _⟩ := ih
      have hk1_mem : ξ (((k + 1 : ℕ) : ℝ) * tstar) ∈ X₀ := by
        obtain ⟨η, hη, hη0⟩ := hext (ξ ((k : ℝ) * tstar)) hk_mem
        have heq := eqOn_globalSolution_cut_of_isSDCSolIcc htube_R hvcut_lip hη
          (hη0 ▸ hk_mem) hη0.symm
        have hslice : ξ ((k : ℝ) * tstar + tstar) ∈ sdcReachSlice A X₀ tstar := by
          have heq_tstar : ξ ((k : ℝ) * tstar + tstar) = η tstar := heq ⟨htstar_pos.le, le_rfl⟩
          rw [heq_tstar]
          exact mem_sdcReachSlice_of_isSDCSolIcc hη (hη0 ▸ hk_mem)
        have hcast : (((k + 1 : ℕ) : ℝ) * tstar) = (k : ℝ) * tstar + tstar := by
          push_cast
          ring
        rw [hcast]
        exact hinv hslice
      refine ⟨hk1_mem, ?_⟩
      obtain ⟨η, hη, hη0⟩ := hext (ξ (((k + 1 : ℕ) : ℝ) * tstar)) hk1_mem
      have heq := eqOn_globalSolution_cut_of_isSDCSolIcc htube_R hvcut_lip hη
        (hη0 ▸ hk1_mem) hη0.symm
      intro s hs
      have heq_s : ξ (((k + 1 : ℕ) : ℝ) * tstar + s) = η s := heq hs
      rw [heq_s]
      exact mem_sdcReachTube_of_isSDCSolIcc hη (hη0 ▸ hk1_mem) hs
  have hξ_tube : ∀ t ≥ (0 : ℝ), ξ t ∈ sdcReachTube A X₀ tstar := by
    intro t ht
    let k : ℕ := Nat.floor (t / tstar)
    let s : ℝ := t - (k : ℝ) * tstar
    have hk_le : (k : ℝ) * tstar ≤ t :=
      (le_div_iff₀ htstar_pos).1 (Nat.floor_le (div_nonneg ht htstar_pos.le))
    have hlt_k1 : t < ((k : ℝ) + 1) * tstar :=
      (div_lt_iff₀ htstar_pos).1 (Nat.lt_floor_add_one (t / tstar))
    have hs_icc : s ∈ Icc (0 : ℝ) tstar := ⟨sub_nonneg.2 hk_le, by linarith⟩
    have ht_eq : (k : ℝ) * tstar + s = t := by
      dsimp only [s]
      ring
    rw [← ht_eq]
    exact (hstep k).2 s hs_icc
  have hξ_sol : IsSDCSolOn A ξ := by
    refine (isSDCSolOn_def A ξ).2 ⟨hξ_cont.continuousOn, fun t ht ↦ ?_⟩
    have hnorm : ‖ξ t‖ ≤ R + 1 :=
      le_trans (mem_closedBall_zero_iff.1 (htube_R (hξ_tube t ht))) (by linarith)
    have hret : TauCeti.radialRetraction (R + 1) (ξ t) = ξ t :=
      TauCeti.radialRetraction_of_norm_le hnorm
    have hd := (hξ_deriv t).hasDerivWithinAt (s := Ici 0)
    have hv_eq : vcut (ξ t) = Matrix.toEuclideanCLM (𝕜 := ℝ) (A (ξ t)) (ξ t) := by
      dsimp only [vcut, v]
      rw [hret]
    rwa [hv_eq] at hd
  exact ⟨ξ, hξ_sol, hξ_zero, fun k ↦ (hstep k).1, hξ_tube⟩

private lemma global_exp_stability_of_interval_decay
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω T tstar neg_ω_tstar : ℝ}
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (htstar_pos : 0 < tstar) (htstar_le : tstar ≤ T)
    (hinv : sdcReachSlice A X₀ tstar ⊆ X₀)
    (hstep_decay :
      ∀ η : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar η → η 0 ∈ X₀ →
        ∀ τ ∈ Icc (0 : ℝ) tstar, ‖η τ‖ ≤ K * Real.exp (neg_ω_tstar * τ) * ‖η 0‖)
    (hω_tstar : neg_ω_tstar < 0)
    (hωstar : Real.log K / tstar + neg_ω_tstar < 0) :
    let neg_ωstar : ℝ := Real.log K / tstar + neg_ω_tstar
    (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ ∧ ξ 0 = x₀) ∧
    (∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X₀ →
      ∀ N : ℕ,
        ‖ξ ((N : ℝ) * tstar)‖ ≤ ‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar))) ∧
    IsUniformlyExpStableOn A X₀ := by
  intro neg_ωstar
  obtain ⟨LA, hLA⟩ := hA.lipschitz
  have hex : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ ∧ ξ 0 = x₀ := by
    intro x₀ hx₀
    obtain ⟨ξ, hξ, h0, _⟩ := exists_sdcSolOn_staying_in_tube hA htstar_pos htstar_le hinv hx₀
    exact ⟨ξ, hξ, h0⟩
  have hgrid : ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X₀ →
      ∀ N : ℕ,
        ‖ξ ((N : ℝ) * tstar)‖ ≤ ‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar)) := by
    intro ξ hξ hx₀
    obtain ⟨Ξ, hΞ, hΞ0, hΞ_mem, _⟩ :=
      exists_sdcSolOn_staying_in_tube hA htstar_pos htstar_le hinv hx₀
    have heq_all : ∀ t ≥ (0 : ℝ), ξ t = Ξ t := by
      intro t ht
      let T' : ℝ := max t 1
      exact eqOn_of_isSDCSolIcc hLA (by positivity : 0 ≤ T')
        (hξ.toIcc (T := T')) (hΞ.toIcc (T := T')) hΞ0.symm ⟨ht, le_max_left t 1⟩
    have hK_pos : 0 < K := hA.unifStab.K_pos
    have hexp_step : K * Real.exp (neg_ω_tstar * tstar) = Real.exp (neg_ωstar * tstar) := by
      have harg : Real.log K + neg_ω_tstar * tstar = neg_ωstar * tstar := by
        dsimp only [neg_ωstar]
        field_simp [htstar_pos.ne']
      calc K * Real.exp (neg_ω_tstar * tstar)
          = Real.exp (Real.log K) * Real.exp (neg_ω_tstar * tstar) := by
            rw [Real.exp_log hK_pos]
        _ = Real.exp (Real.log K + neg_ω_tstar * tstar) := (Real.exp_add _ _).symm
        _ = Real.exp (neg_ωstar * tstar) := by rw [harg]
    intro N
    induction N with
    | zero =>
      simp
    | succ N ih =>
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) * tstar := mul_nonneg (Nat.cast_nonneg N) htstar_pos.le
      have hN_mem : ξ ((N : ℝ) * tstar) ∈ X₀ := by
        rw [heq_all _ hN_nn]
        exact hΞ_mem N
      let η : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ ξ ((N : ℝ) * tstar + s)
      have hη_icc : IsSDCSolIcc A tstar η := isSDCSolIcc_shift hξ hN_nn tstar
      have hη0_mem : η 0 ∈ X₀ := by simpa [η] using hN_mem
      have hη_decay : ‖η tstar‖ ≤ K * Real.exp (neg_ω_tstar * tstar) * ‖ξ ((N : ℝ) * tstar)‖ := by
        simpa [η] using hstep_decay η hη_icc hη0_mem tstar ⟨htstar_pos.le, le_rfl⟩
      have hcast : (((N + 1 : ℕ) : ℝ) * tstar) = (N : ℝ) * tstar + tstar := by
        push_cast
        ring
      rw [hcast]
      calc ‖ξ ((N : ℝ) * tstar + tstar)‖
          = ‖η tstar‖ := rfl
        _ ≤ K * Real.exp (neg_ω_tstar * tstar) * ‖ξ ((N : ℝ) * tstar)‖ := hη_decay
        _ = Real.exp (neg_ωstar * tstar) * ‖ξ ((N : ℝ) * tstar)‖ := by rw [hexp_step]
        _ ≤ Real.exp (neg_ωstar * tstar) *
              (‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar))) := by
            gcongr
        _ = ‖ξ 0‖ * (Real.exp (neg_ωstar * ((N : ℝ) * tstar)) *
              Real.exp (neg_ωstar * tstar)) := by ring
        _ = ‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar + tstar)) := by
            rw [← Real.exp_add]
            congr 2
            ring
  refine ⟨hex, hgrid, ?_⟩
  let K_glob : ℝ := K * Real.exp (-neg_ωstar * tstar)
  let ω_glob : ℝ := -neg_ωstar
  have hK_glob : 0 < K_glob := mul_pos hA.unifStab.K_pos (Real.exp_pos _)
  have hω_glob : 0 < ω_glob := neg_pos.2 hωstar
  rw [isUniformlyExpStableOn_def]
  refine ⟨K_glob, hK_glob, ω_glob, hω_glob, fun ξ hξ hx₀ t ht ↦ ?_⟩
  obtain ⟨Ξ, hΞ, hΞ0, hΞ_mem, _⟩ :=
    exists_sdcSolOn_staying_in_tube hA htstar_pos htstar_le hinv hx₀
  have heq_all : ∀ u ≥ (0 : ℝ), ξ u = Ξ u := by
    intro u hu
    let T' : ℝ := max u 1
    exact eqOn_of_isSDCSolIcc hLA (by positivity : 0 ≤ T')
      (hξ.toIcc (T := T')) (hΞ.toIcc (T := T')) hΞ0.symm ⟨hu, le_max_left u 1⟩
  let N : ℕ := Nat.floor (t / tstar)
  let s : ℝ := t - (N : ℝ) * tstar
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) * tstar := mul_nonneg (Nat.cast_nonneg N) htstar_pos.le
  have hk_le : (N : ℝ) * tstar ≤ t :=
    (le_div_iff₀ htstar_pos).1 (Nat.floor_le (div_nonneg ht htstar_pos.le))
  have hlt_k1 : t < ((N : ℝ) + 1) * tstar :=
    (div_lt_iff₀ htstar_pos).1 (Nat.lt_floor_add_one (t / tstar))
  have hs_icc : s ∈ Icc (0 : ℝ) tstar := ⟨sub_nonneg.2 hk_le, by linarith⟩
  have hN_mem : ξ ((N : ℝ) * tstar) ∈ X₀ := by
    rw [heq_all _ hN_nn]
    exact hΞ_mem N
  let η : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ ξ ((N : ℝ) * tstar + u)
  have hη_icc : IsSDCSolIcc A tstar η := isSDCSolIcc_shift hξ hN_nn tstar
  have hη0_mem : η 0 ∈ X₀ := by simpa [η] using hN_mem
  have hη_s : ‖η s‖ ≤ K * Real.exp (neg_ω_tstar * s) * ‖ξ ((N : ℝ) * tstar)‖ := by
    simpa [η] using hstep_decay η hη_icc hη0_mem s hs_icc
  have hexp_s_le : Real.exp (neg_ω_tstar * s) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hω_tstar.le hs_icc.1)
  have hN_decay := hgrid ξ hξ hx₀ N
  have hexp_N : Real.exp (neg_ωstar * ((N : ℝ) * tstar)) ≤
      Real.exp (-neg_ωstar * tstar) * Real.exp (-ω_glob * t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hN_eq : (N : ℝ) * tstar = t - s := by
      dsimp only [s]
      ring
    have h1 : (-neg_ωstar) * s ≤ (-neg_ωstar) * tstar :=
      mul_le_mul_of_nonneg_left hs_icc.2 hω_glob.le
    dsimp only [ω_glob]
    rw [hN_eq]
    linarith
  have ht_eq : (N : ℝ) * tstar + s = t := by
    dsimp only [s]
    ring
  calc ‖ξ t‖ = ‖η s‖ := by rw [← ht_eq]
    _ ≤ K * Real.exp (neg_ω_tstar * s) * ‖ξ ((N : ℝ) * tstar)‖ := hη_s
    _ ≤ K * 1 * ‖ξ ((N : ℝ) * tstar)‖ := by
        gcongr
        exact hA.unifStab.K_pos.le
    _ = K * ‖ξ ((N : ℝ) * tstar)‖ := by rw [mul_one]
    _ ≤ K * (‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar))) := by
        gcongr
        exact hA.unifStab.K_pos.le
    _ ≤ K * (‖ξ 0‖ * (Real.exp (-neg_ωstar * tstar) * Real.exp (-ω_glob * t))) := by
        gcongr
        exact hA.unifStab.K_pos.le
    _ = K_glob * Real.exp (-ω_glob * t) * ‖ξ 0‖ := by
        dsimp only [K_glob]
        ring

private lemma isUnifLipStableOn_mono
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z : Set (EuclideanSpace ℝ (Fin n))} {K L ω : ℝ}
    (hA : IsUnifLipStableOn A Y K L ω) (hsub : Z ⊆ Y) :
    IsUnifLipStableOn A Z K L ω where
  K_pos := hA.K_pos
  L_nonneg := hA.L_nonneg
  ω_pos := hA.ω_pos
  lipOn x hx y hy := hA.lipOn x (hsub hx) y (hsub hy)
  expBound x hx s hs := hA.expBound x (hsub hx) s hs

private lemma isUnifLipStableOn_sdcReachTube_of_le
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω t T : ℝ}
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (ht : 0 ≤ t) (htT : t ≤ T) :
    IsUnifLipStableOn A (sdcReachTube A X₀ t) K L ω :=
  isUnifLipStableOn_mono hA.unifStab
    (sdcReachTube_subset_of_le ht htT hA.lipschitz hA.isBounded)

private lemma bddAbove_norm_sdcField_tube_of_le
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω t T : ℝ}
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (ht : 0 ≤ t) (htT : t ≤ T) :
    BddAbove
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) ''
        sdcReachTube A X₀ t) :=
  bddAbove_norm_sdcField
    (hA.isBounded.subset (sdcReachTube_subset_of_le ht htT hA.lipschitz hA.isBounded))
    (isUnifLipStableOn_sdcReachTube_of_le hA ht htT)

/-- Repaired localized discrete-grid exponential decay theorem (Theorem 3.3):
given `T > 0`, `A ∈ IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T)`, `0 < tstar ≤ T`, and
terminal slice invariance `sdcReachSlice A X₀ tstar ⊆ X₀`, if with
`M_tube := sSup ((fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)`
both `-ω_tstar := √(K * L * M_tube * log 2) - ω < 0` and `-ωstar := log K / tstar - ω_tstar < 0`,
then every `x₀ ∈ X₀` admits a global forward solution, every global forward solution starting in
`X₀` decays exponentially at rate `ωstar` on the grid `ℕ * tstar`, and `IsUniformlyExpStableOn A X₀`
holds. -/
theorem locConExpDec_repaired
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω T tstar : ℝ}
    (_hT : 0 < T)
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (htstar_pos : 0 < tstar) (htstar_le : tstar ≤ T)
    (hinv : sdcReachSlice A X₀ tstar ⊆ X₀)
    (hω_tstar :
      let M_tube : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
      Real.sqrt (K * L * M_tube * Real.log 2) - ω < 0)
    (hωstar :
      let M_tube : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
      Real.log K / tstar + (Real.sqrt (K * L * M_tube * Real.log 2) - ω) < 0) :
    let M_tube : ℝ := sSup
      ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
    let neg_ωstar : ℝ :=
      Real.log K / tstar + (Real.sqrt (K * L * M_tube * Real.log 2) - ω)
    (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ ∧ ξ 0 = x₀) ∧
    (∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X₀ →
      ∀ N : ℕ,
        ‖ξ ((N : ℝ) * tstar)‖ ≤ ‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar))) ∧
    IsUniformlyExpStableOn A X₀ := by
  intro M_tube
  have hunif_tstar := isUnifLipStableOn_sdcReachTube_of_le hA htstar_pos.le htstar_le
  have hbdd_field := bddAbove_norm_sdcField_tube_of_le hA htstar_pos.le htstar_le
  have hM_nn : 0 ≤ M_tube := by
    by_cases hne : X₀.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx_tube : x₀ ∈ sdcReachTube A X₀ tstar :=
        subset_sdcReachTube A X₀ htstar_pos.le hx₀
      exact le_trans (norm_nonneg _) (le_csSup hbdd_field ⟨x₀, hx_tube, rfl⟩)
    · rw [not_nonempty_iff_eq_empty] at hne
      have hext : ∀ x₀ ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))),
          ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar ξ ∧ ξ 0 = x₀ :=
        fun _ hx ↦ False.elim hx
      have htube_empty : sdcReachTube A ∅ tstar = ∅ := by
        rw [sdcReachTube_eq_of_forall_exists hext]
        ext x
        simp
      dsimp only [M_tube]
      rw [hne, htube_empty, Set.image_empty, Real.sSup_empty]
  have hstep_decay :
      ∀ η : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar η → η 0 ∈ X₀ →
        ∀ τ ∈ Icc (0 : ℝ) tstar,
          ‖η τ‖ ≤ K * Real.exp ((Real.sqrt (K * L * M_tube * Real.log 2) - ω) * τ) * ‖η 0‖ := by
    intro η hη hη0 τ hτ
    exact norm_sdcSol_le_exp_Icc hunif_tstar hM_nn
      (fun x hx ↦ le_csSup hbdd_field ⟨x, hx, rfl⟩) hη
      (fun s hs ↦ mem_sdcReachTube_of_isSDCSolIcc hη hη0 hs) hτ
  exact global_exp_stability_of_interval_decay hA htstar_pos htstar_le hinv hstep_decay
    hω_tstar hωstar

/-- Closed-ball specialization of `locConExpDec_repaired`: when `X₀ = Metric.closedBall 0 R`
(`0 ≤ R`), terminal slice invariance `sdcReachSlice A X₀ tstar ⊆ X₀` follows automatically from
`‖ξ tstar‖ ≤ exp (-ωstar * tstar) * ‖x₀‖ ≤ R`. -/
theorem locConExpDec_repaired_closedBall
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {R K L M_T ω T tstar : ℝ}
    (hR : 0 ≤ R) (hT : 0 < T)
    (hA : IsInClassSKLMOT A K L M_T ω
      (sdcReachTube A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) T))
    (htstar_pos : 0 < tstar) (htstar_le : tstar ≤ T)
    (hω_tstar :
      let X₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
      let M_tube : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
      Real.sqrt (K * L * M_tube * Real.log 2) - ω < 0)
    (hωstar :
      let X₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
      let M_tube : ℝ := sSup
        ((fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
      Real.log K / tstar + (Real.sqrt (K * L * M_tube * Real.log 2) - ω) < 0) :
    let X₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
    let M_tube : ℝ := sSup
      ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
    let neg_ωstar : ℝ :=
      Real.log K / tstar + (Real.sqrt (K * L * M_tube * Real.log 2) - ω)
    (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ ∧ ξ 0 = x₀) ∧
    (∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X₀ →
      ∀ N : ℕ,
        ‖ξ ((N : ℝ) * tstar)‖ ≤ ‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar))) ∧
    IsUniformlyExpStableOn A X₀ := by
  intro X₀ M_tube
  have hunif_tstar := isUnifLipStableOn_sdcReachTube_of_le hA htstar_pos.le htstar_le
  have hbdd_field := bddAbove_norm_sdcField_tube_of_le hA htstar_pos.le htstar_le
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ X₀ := by
    simp [X₀, hR]
  have hM_nn : 0 ≤ M_tube :=
    le_trans (norm_nonneg _)
      (le_csSup hbdd_field ⟨0, subset_sdcReachTube A X₀ htstar_pos.le h0_mem, rfl⟩)
  have hexT := hA.forall_exists_sdcSolIcc
  have hext : ∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar ξ ∧ ξ 0 = x₀ :=
    fun x₀ hx₀ ↦ let ⟨ξ, hξ, h0⟩ := hexT x₀ hx₀; ⟨ξ, isSDCSolIcc_mono htstar_le hξ, h0⟩
  have hinv : sdcReachSlice A X₀ tstar ⊆ X₀ := by
    rw [sdcReachSlice_eq_of_forall_exists hext]
    rintro y ⟨ξ, hξ, hx₀, rfl⟩
    have hexp_tstar := norm_sdcSol_le_exp_Icc hunif_tstar hM_nn
      (fun x hx ↦ le_csSup hbdd_field ⟨x, hx, rfl⟩) hξ
      (fun s hs ↦ mem_sdcReachTube_of_isSDCSolIcc hξ hx₀ hs) ⟨htstar_pos.le, le_rfl⟩
    let neg_ωstar : ℝ :=
      Real.log K / tstar + (Real.sqrt (K * L * M_tube * Real.log 2) - ω)
    have hK_pos : 0 < K := hA.unifStab.K_pos
    have hexp_eq : K * Real.exp ((Real.sqrt (K * L * M_tube * Real.log 2) - ω) * tstar) =
        Real.exp (neg_ωstar * tstar) := by
      have harg : Real.log K + (Real.sqrt (K * L * M_tube * Real.log 2) - ω) * tstar =
          neg_ωstar * tstar := by
        dsimp only [neg_ωstar]
        field_simp [htstar_pos.ne']
      calc K * Real.exp ((Real.sqrt (K * L * M_tube * Real.log 2) - ω) * tstar)
          = Real.exp (Real.log K) *
              Real.exp ((Real.sqrt (K * L * M_tube * Real.log 2) - ω) * tstar) := by
            rw [Real.exp_log hK_pos]
        _ = Real.exp (Real.log K + (Real.sqrt (K * L * M_tube * Real.log 2) - ω) * tstar) :=
            (Real.exp_add _ _).symm
        _ = Real.exp (neg_ωstar * tstar) := by rw [harg]
    have hexp_le_one : Real.exp (neg_ωstar * tstar) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hωstar) htstar_pos.le)
    have hx0_le : ‖ξ 0‖ ≤ R := by
      simpa [X₀, mem_closedBall_zero_iff] using hx₀
    rw [mem_closedBall_zero_iff]
    calc ‖ξ tstar‖
        ≤ K * Real.exp ((Real.sqrt (K * L * M_tube * Real.log 2) - ω) * tstar) * ‖ξ 0‖ :=
          hexp_tstar
      _ = Real.exp (neg_ωstar * tstar) * ‖ξ 0‖ := by rw [hexp_eq]
      _ ≤ 1 * R := mul_le_mul hexp_le_one hx0_le (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  exact locConExpDec_repaired hT hA htstar_pos htstar_le hinv hω_tstar hωstar

end LocalExponentialDecay

section DynamicIntegralMean

variable {n : ℕ}

/-- Dynamic integral-mean quotient (Lemma 3.4, Eq. (17)):
`dynamicQuotient A ω ξ t ρ =
  (∫ s in 0..t, exp (-ω * (t - s)) * ‖A (ξ s) - A (ξ ρ)‖ * ‖ξ s‖) /
  (∫ s in 0..t, exp (-ω * (t - s)) * |s - ρ| * ‖ξ s‖)`. -/
noncomputable def dynamicQuotient
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t ρ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖A (ξ s) - A (ξ ρ)‖ * ‖ξ s‖) /
    (∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * |s - ρ| * ‖ξ s‖)

/-- Unfolding lemma for `dynamicQuotient`. -/
theorem dynamicQuotient_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t ρ : ℝ) :
    dynamicQuotient A ω ξ t ρ =
      (∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖A (ξ s) - A (ξ ρ)‖ * ‖ξ s‖) /
        (∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * |s - ρ| * ‖ξ s‖) :=
  rfl

/-- Endpoint dynamic integral-mean bound `m_t` (Lemma 3.4, Eq. (17)):
`inf_{ρ ≥ 0} sup_{ξ ∈ Ξ_{[0,t]}} dynamicQuotient A ω ξ t ρ`. -/
noncomputable def dynamicBound
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (ω t : ℝ) : ℝ :=
  sInf ((fun ρ : ℝ ↦ sSup ((fun ξ : ℝ → EuclideanSpace ℝ (Fin n) ↦
    dynamicQuotient A ω ξ t ρ) '' { ξ | IsSDCSolIcc A t ξ ∧ ξ 0 ∈ X₀ })) '' Ici 0)

/-- Unfolding lemma for `dynamicBound`. -/
theorem dynamicBound_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (ω t : ℝ) :
    dynamicBound A X₀ ω t =
      sInf ((fun ρ : ℝ ↦ sSup ((fun ξ : ℝ → EuclideanSpace ℝ (Fin n) ↦
        dynamicQuotient A ω ξ t ρ) '' { ξ | IsSDCSolIcc A t ξ ∧ ξ 0 ∈ X₀ })) '' Ici 0) :=
  rfl

private lemma continuousOn_sdcComp_local
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {L T : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : ContinuousOn ξ (Icc 0 T))
    (hmem : ∀ s ∈ Icc (0 : ℝ) T, ξ s ∈ X) :
    ContinuousOn (fun s ↦ A (ξ s)) (Icc 0 T) := by
  refine ContinuousOn.comp ?_ hξ hmem
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    rw [dist_eq_norm]
    have h0 := hLip y hy x hx
    rw [zero_mul] at h0
    exact h0.trans_lt hε
  · refine ⟨ε / L, div_pos hε hL_pos, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    exact (hLip y hy x hx).trans_lt ((lt_div_iff₀' hL_pos).1 hxy)

private lemma continuousOn_scaledSDCNorm_local
    {K L M ω T : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ContinuousOn ξ (Icc 0 T)) (hα_pos : 0 < Real.sqrt (K * L * M)) :
    ContinuousOn (scaledSDCNorm K L M ω ξ) (Icc 0 (Real.sqrt (K * L * M) * T)) := by
  let α : ℝ := Real.sqrt (K * L * M)
  have hα_pos' : 0 < α := hα_pos
  have hsub : ContinuousOn (fun s : ℝ ↦ ξ (s / α)) (Icc 0 (α * T)) := by
    refine hξ.comp (by fun_prop) fun s hs ↦ ?_
    exact ⟨div_nonneg hs.1 hα_pos'.le,
      (div_le_iff₀ hα_pos').2 (mul_comm α T ▸ hs.2)⟩
  have hnum : ContinuousOn (fun s : ℝ ↦ Real.exp (ω * s / α) * ‖ξ (s / α)‖) (Icc 0 (α * T)) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ω * s / α)).continuousOn.mul hsub.norm
  exact hnum.div_const (K * ‖ξ 0‖)

private lemma eq_zero_of_le_mul_integral_local
    {T B C : ℝ} (hC : 0 ≤ C)
    {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume 0 T)
    (hw_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t)
    (hw_bdd : ∀ t ∈ Icc (0 : ℝ) T, w t ≤ B)
    (hw_gron : ∀ t ∈ Icc (0 : ℝ) T, w t ≤ C * ∫ s in (0 : ℝ)..t, w s) :
    ∀ t ∈ Icc (0 : ℝ) T, w t = 0 := by
  have hiter : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      w t ≤ B * ((C * t) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hw_bdd t ht
    | succ k ih =>
      intro t ht
      have htT : t ∈ uIcc (0 : ℝ) T := (uIcc_of_le (ht.1.trans ht.2)).symm ▸ ht
      have hint_w : IntervalIntegrable w volume 0 t :=
        hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc htT)
      have hint_pow : IntervalIntegrable
          (fun s : ℝ ↦ (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k) volume 0 t :=
        ((by fun_prop : Continuous fun s : ℝ ↦
          (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k).intervalIntegrable 0 t)
      have hmono : (∫ s in (0 : ℝ)..t, w s) ≤
          ∫ s in (0 : ℝ)..t, (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k := by
        refine intervalIntegral.integral_mono_on ht.1 hint_w hint_pow fun s hs ↦ ?_
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        calc w s ≤ B * ((C * s) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := ih s hsT
          _ = (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k := by ring
      have hpow_deriv : ∀ s : ℝ,
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (s ^ k) s := by
        intro s
        convert (hasDerivAt_pow (k + 1) s).div_const ((k + 1 : ℕ) : ℝ) using 1
        push_cast
        field_simp
      have heval : ∫ s in (0 : ℝ)..t, (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * s ^ k =
          (B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hpow_deriv s)
            ((by fun_prop : Continuous fun s : ℝ ↦ s ^ k).intervalIntegrable 0 t)]
        simp [zero_pow (Nat.succ_ne_zero k)]
      have hstep : w t ≤
          C * ((B * C ^ k / ((Nat.factorial k : ℕ) : ℝ)) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) :=
        (hw_gron t ht).trans (mul_le_mul_of_nonneg_left (hmono.trans_eq heval) hC)
      refine hstep.trans_eq ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  intro t ht
  have htend : Tendsto (fun k : ℕ ↦ B * ((C * t) ^ k / ((Nat.factorial k : ℕ) : ℝ)))
      atTop (𝓝 (B * 0)) :=
    tendsto_const_nhds.mul (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero
  rw [mul_zero] at htend
  have hle : w t ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ht)
  exact le_antisymm hle (hw_nonneg t ht)

private lemma norm_sdcSol_tau_le_exp_of_dynamic
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {K L ω tstar mstar : ℝ}
    (hA : IsUnifLipStableOn A X K L ω) (hmstar : 0 ≤ mstar)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A tstar ξ)
    (hmem : ∀ s ∈ Icc (0 : ℝ) tstar, ξ s ∈ X)
    (hdyn :
      let c : ℝ := Real.sqrt (Real.log 2)
      let ρ : ℝ → ℝ := fun τ ↦
        if K * mstar = 0 then 0 else max 0 (τ - c / Real.sqrt (K * mstar))
      ∀ τ ∈ Icc (0 : ℝ) tstar,
        (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * ‖A (ξ s) - A (ξ (ρ τ))‖ * ‖ξ s‖) ≤
          mstar * ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * |s - ρ τ| * ‖ξ s‖)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) tstar) :
    ‖ξ τ₀‖ ≤ K * Real.exp ((Real.sqrt (K * mstar * Real.log 2) - ω) * τ₀) * ‖ξ 0‖ := by
  have hK_pos : 0 < K := hA.K_pos
  have hK_nn : 0 ≤ K := hK_pos.le
  let c : ℝ := Real.sqrt (Real.log 2)
  let ρ : ℝ → ℝ := fun τ ↦
    if K * mstar = 0 then 0 else max 0 (τ - c / Real.sqrt (K * mstar))
  have hρ_icc : ∀ τ ∈ Icc (0 : ℝ) tstar, ρ τ ∈ Icc (0 : ℝ) τ := by
    intro τ hτ
    dsimp only [ρ]
    split_ifs with hkm
    · exact ⟨le_rfl, hτ.1⟩
    · have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
      have hdiv_nn : 0 ≤ c / Real.sqrt (K * mstar) := div_nonneg hc_nn (Real.sqrt_nonneg _)
      exact ⟨le_max_left _ _, max_le hτ.1 (sub_le_self τ hdiv_nn)⟩
  have hraw_ineq : ∀ τ ∈ Icc (0 : ℝ) tstar,
      ‖ξ τ‖ ≤ K * Real.exp (-ω * τ) * ‖ξ 0‖ +
        K * mstar * ∫ s in (0 : ℝ)..τ, |s - ρ τ| * Real.exp (-ω * (τ - s)) * ‖ξ s‖ := by
    intro τ hτ
    have hρτ : ρ τ ∈ Icc (0 : ℝ) tstar :=
      ⟨(hρ_icc τ hτ).1, (hρ_icc τ hτ).2.trans hτ.2⟩
    have hraw := norm_sdcSol_le_integral_raw_Icc hA hξ hmem hτ hρτ
    have hint1 :
        (∫ s in (0 : ℝ)..τ, ‖A (ξ s) - A (ξ (ρ τ))‖ * Real.exp (-ω * (τ - s)) * ‖ξ s‖) =
          ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * ‖A (ξ s) - A (ξ (ρ τ))‖ * ‖ξ s‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hint2 :
        (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * |s - ρ τ| * ‖ξ s‖) =
          ∫ s in (0 : ℝ)..τ, |s - ρ τ| * Real.exp (-ω * (τ - s)) * ‖ξ s‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hd := hdyn τ hτ
    rw [← hint1, hint2] at hd
    calc ‖ξ τ‖
        ≤ K * Real.exp (-ω * τ) * ‖ξ 0‖ +
            K * ∫ s in (0 : ℝ)..τ,
              ‖A (ξ s) - A (ξ (ρ τ))‖ * Real.exp (-ω * (τ - s)) * ‖ξ s‖ := hraw
      _ ≤ K * Real.exp (-ω * τ) * ‖ξ 0‖ +
            K * (mstar * ∫ s in (0 : ℝ)..τ, |s - ρ τ| * Real.exp (-ω * (τ - s)) * ‖ξ s‖) := by
          gcongr
      _ = K * Real.exp (-ω * τ) * ‖ξ 0‖ +
            K * mstar * ∫ s in (0 : ℝ)..τ, |s - ρ τ| * Real.exp (-ω * (τ - s)) * ‖ξ s‖ := by
          ring
  by_cases hkm : K * mstar = 0
  · have hsqrt0 : Real.sqrt (K * mstar * Real.log 2) = 0 := by
      rw [hkm, zero_mul, Real.sqrt_zero]
    have hsol := hraw_ineq τ₀ hτ₀
    rw [hkm, zero_mul, add_zero] at hsol
    simpa [hsqrt0] using hsol
  · have hkm_pos : 0 < K * mstar := lt_of_le_of_ne (mul_nonneg hK_nn hmstar) (Ne.symm hkm)
    let α : ℝ := Real.sqrt (K * mstar)
    have hα_pos : 0 < α := Real.sqrt_pos.2 hkm_pos
    have hα_sq : α ^ 2 = K * mstar := Real.sq_sqrt hkm_pos.le
    have hξ_cont : ContinuousOn ξ (Icc 0 tstar) := ((isSDCSolIcc_def A tstar ξ).1 hξ).1
    by_cases hx₀ : ξ 0 = 0
    · let w : ℝ → ℝ := fun s ↦ Real.exp (ω * s) * ‖ξ s‖
      have hw_nonneg : ∀ s ∈ Icc (0 : ℝ) τ₀, 0 ≤ w s := fun s _ ↦ by positivity
      have hw_cont : ContinuousOn w (Icc 0 τ₀) :=
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ω * s)).continuousOn.mul
          (hξ_cont.mono (Icc_subset_Icc le_rfl hτ₀.2)).norm
      have hw_int : IntervalIntegrable w volume 0 τ₀ := hw_cont.intervalIntegrable_of_Icc hτ₀.1
      obtain ⟨B, hB_mem⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ₀)).bddAbove_image hw_cont
      let B₀ : ℝ := max B 0
      have hw_bdd : ∀ s ∈ Icc (0 : ℝ) τ₀, w s ≤ B₀ :=
        fun s hs ↦ le_trans (hB_mem ⟨s, hs, rfl⟩) (le_max_left B 0)
      let C : ℝ := K * mstar * τ₀
      have hC_nn : 0 ≤ C := mul_nonneg hkm_pos.le hτ₀.1
      have hw_gron : ∀ s ∈ Icc (0 : ℝ) τ₀, w s ≤ C * ∫ u in (0 : ℝ)..s, w u := by
        intro s hs
        have hs_tstar : s ∈ Icc (0 : ℝ) tstar := ⟨hs.1, hs.2.trans hτ₀.2⟩
        have hsol := hraw_ineq s hs_tstar
        rw [hx₀, norm_zero, mul_zero, zero_add] at hsol
        have hρs := hρ_icc s hs_tstar
        have hint_le : (∫ u in (0 : ℝ)..s, |u - ρ s| * Real.exp (-ω * (s - u)) * ‖ξ u‖) ≤
            τ₀ * Real.exp (-ω * s) * ∫ u in (0 : ℝ)..s, w u := by
          have hker : ContinuousOn
              (fun u ↦ |u - ρ s| * Real.exp (-ω * (s - u)) * ‖ξ u‖) (Icc 0 s) := by
            have h1 : ContinuousOn (fun u : ℝ ↦ |u - ρ s|) (Icc 0 s) := by fun_prop
            have h2 : ContinuousOn (fun u : ℝ ↦ Real.exp (-ω * (s - u))) (Icc 0 s) := by
              fun_prop
            exact (h1.mul h2).mul (hξ_cont.mono (Icc_subset_Icc le_rfl hs_tstar.2)).norm
          have hint1 := hker.intervalIntegrable_of_Icc (μ := volume) hs.1
          have hsτ₀ : s ∈ uIcc (0 : ℝ) τ₀ := (uIcc_of_le hτ₀.1).symm ▸ hs
          have hint2 := (hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hsτ₀)).const_mul
            (τ₀ * Real.exp (-ω * s))
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hs.1 hint1 hint2 fun u hu ↦ ?_
          have huτ₀ : u ≤ τ₀ := hu.2.trans hs.2
          have hρτ₀ : ρ s ≤ τ₀ := hρs.2.trans hs.2
          have habs : |u - ρ s| ≤ τ₀ :=
            (abs_sub_le_of_le_of_le hu.1 huτ₀ hρs.1 hρτ₀).trans_eq (sub_zero τ₀)
          have hexp_eq : Real.exp (-ω * (s - u)) = Real.exp (-ω * s) * Real.exp (ω * u) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp_eq]
          calc |u - ρ s| * (Real.exp (-ω * s) * Real.exp (ω * u)) * ‖ξ u‖
              = |u - ρ s| * (Real.exp (-ω * s) * w u) := by
                dsimp only [w]
                ring
            _ ≤ τ₀ * (Real.exp (-ω * s) * w u) := by gcongr
            _ = τ₀ * Real.exp (-ω * s) * w u := by ring
        have hmul : ‖ξ s‖ ≤ Real.exp (-ω * s) * (C * ∫ u in (0 : ℝ)..s, w u) := by
          calc ‖ξ s‖
              ≤ K * mstar * ∫ u in (0 : ℝ)..s,
                  |u - ρ s| * Real.exp (-ω * (s - u)) * ‖ξ u‖ := hsol
            _ ≤ K * mstar * (τ₀ * Real.exp (-ω * s) * ∫ u in (0 : ℝ)..s, w u) :=
                mul_le_mul_of_nonneg_left hint_le hkm_pos.le
            _ = Real.exp (-ω * s) * (C * ∫ u in (0 : ℝ)..s, w u) := by
                dsimp only [C]
                ring
        have hexp_cancel : Real.exp (ω * s) * Real.exp (-ω * s) = 1 := by
          rw [← Real.exp_add]
          have : ω * s + -ω * s = 0 := by ring
          rw [this, Real.exp_zero]
        calc w s = Real.exp (ω * s) * ‖ξ s‖ := rfl
          _ ≤ Real.exp (ω * s) * (Real.exp (-ω * s) * (C * ∫ u in (0 : ℝ)..s, w u)) := by
              gcongr
          _ = (Real.exp (ω * s) * Real.exp (-ω * s)) * (C * ∫ u in (0 : ℝ)..s, w u) := by ring
          _ = C * ∫ u in (0 : ℝ)..s, w u := by rw [hexp_cancel, one_mul]
      have hwt : w τ₀ = 0 :=
        eq_zero_of_le_mul_integral_local hC_nn hw_int hw_nonneg hw_bdd hw_gron τ₀ ⟨hτ₀.1, le_rfl⟩
      have hnorm0 : ‖ξ τ₀‖ = 0 := (mul_eq_zero.1 hwt).resolve_left (Real.exp_pos _).ne'
      rw [hnorm0, hx₀, norm_zero, mul_zero]
    · have hx0_pos : 0 < ‖ξ 0‖ := norm_pos_iff.2 hx₀
      have hdenom_pos : 0 < K * ‖ξ 0‖ := mul_pos hK_pos hx0_pos
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc_pos : 0 < c := Real.sqrt_pos.2 hlog2_pos
      let u : ℝ := α * τ₀
      have hu_nn : 0 ≤ u := mul_nonneg hα_pos.le hτ₀.1
      let r₂ : ℝ → ℝ := fun s ↦ max 0 (s - c)
      let v₂ : ℝ → ℝ := fun s ↦ Real.exp (s * c)
      let ζ : ℝ → ℝ := scaledSDCNorm K 1 mstar ω ξ
      have hsqrt1 : Real.sqrt (K * 1 * mstar) = α := by
        dsimp only [α]
        rw [mul_one]
      have hζ_cont_T : ContinuousOn ζ (Icc 0 (Real.sqrt (K * 1 * mstar) * tstar)) :=
        continuousOn_scaledSDCNorm_local hξ_cont (hsqrt1.symm ▸ hα_pos)
      have hu_le_T : u ≤ Real.sqrt (K * 1 * mstar) * tstar := by
        rw [hsqrt1]
        exact mul_le_mul_of_nonneg_left hτ₀.2 hα_pos.le
      have hζ_cont : ContinuousOn ζ (Icc 0 u) :=
        hζ_cont_T.mono (Icc_subset_Icc le_rfl hu_le_T)
      have hζ_int : IntervalIntegrable ζ volume 0 u :=
        hζ_cont.intervalIntegrable_of_Icc hu_nn
      have hv_cont : ContinuousOn v₂ (Icc 0 u) := by
        dsimp only [v₂]
        fun_prop
      have hv_int : IntervalIntegrable v₂ volume 0 u := hv_cont.intervalIntegrable_of_Icc hu_nn
      obtain ⟨Bζ, hBζ_mem⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).bddAbove_image hζ_cont.norm
      have hζ_bdd : ∀ s ∈ Icc (0 : ℝ) u, |ζ s| ≤ Bζ :=
        fun s hs ↦ hBζ_mem ⟨s, hs, rfl⟩
      have hv_bdd : ∀ s ∈ Icc (0 : ℝ) u, |v₂ s| ≤ Real.exp (u * c) := by
        intro s hs
        dsimp only [v₂]
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs.2 hc_pos.le)
      have hr_bdd : ∀ s ∈ Icc (0 : ℝ) u, |r₂ s| ≤ u := by
        intro s hs
        have hr_nn : 0 ≤ r₂ s := le_max_left _ _
        have hr_le : r₂ s ≤ u := max_le hu_nn (by linarith [hs.2, hc_pos])
        rwa [abs_of_nonneg hr_nn]
      have hζ_ineq : ∀ s ∈ Icc (0 : ℝ) u,
          ζ s ≤ 1 + ∫ v in (0 : ℝ)..s, |v - r₂ s| * ζ v := by
        intro s hs
        have hs_div : s / α ∈ Icc (0 : ℝ) tstar :=
          ⟨div_nonneg hs.1 hα_pos.le,
            (div_le_iff₀ hα_pos).2 (by
              simpa [mul_comm] using hs.2.trans (mul_le_mul_of_nonneg_left hτ₀.2 hα_pos.le))⟩
        have hρ_eq : ρ (s / α) = r₂ s / α := by
          dsimp only [ρ, r₂]
          rw [ite_eq_right fun h ↦ False.elim (hkm h)]
          have hsub_div : s / α - c / Real.sqrt (K * mstar) = (s - c) / α := by
            dsimp only [α]
            ring
          rw [hsub_div]
          rcases le_total 0 (s - c) with hsc | hsc
          · have h1 : 0 ≤ (s - c) / α := div_nonneg hsc hα_pos.le
            rw [max_eq_right h1, max_eq_right hsc]
          · have h1 : (s - c) / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsc hα_pos.le
            rw [max_eq_left h1, max_eq_left hsc, zero_div]
        have hsol := hraw_ineq (s / α) hs_div
        rw [hρ_eq] at hsol
        have hscaled : ζ s ≤
            Real.exp (ω * s / α) *
              (K * Real.exp (-ω * (s / α)) * ‖ξ 0‖ +
                K * mstar * ∫ v in (0 : ℝ)..(s / α),
                  |v - r₂ s / α| * Real.exp (-ω * (s / α - v)) * ‖ξ v‖) /
              (K * ‖ξ 0‖) := by
          dsimp only [ζ]
          rw [scaledSDCNorm_def, show Real.sqrt (K * 1 * mstar) = α by simp [α]]
          gcongr
        have hfirst : Real.exp (ω * s / α) * (K * Real.exp (-ω * (s / α)) * ‖ξ 0‖) /
            (K * ‖ξ 0‖) = 1 := by
          have hexp1 : Real.exp (ω * s / α) * Real.exp (-ω * (s / α)) = 1 := by
            rw [← Real.exp_add]
            have : ω * s / α + -ω * (s / α) = 0 := by ring
            rw [this, Real.exp_zero]
          calc Real.exp (ω * s / α) * (K * Real.exp (-ω * (s / α)) * ‖ξ 0‖) / (K * ‖ξ 0‖)
              = (Real.exp (ω * s / α) * Real.exp (-ω * (s / α))) *
                  ((K * ‖ξ 0‖) / (K * ‖ξ 0‖)) := by ring
            _ = 1 := by rw [hexp1, div_self hdenom_pos.ne', mul_one]
        let g : ℝ → ℝ := fun v ↦ |v - r₂ s / α| * Real.exp (-ω * (s / α - v)) * ‖ξ v‖
        have hcomp : ∫ v in (0 : ℝ)..(s / α), g v =
            α⁻¹ * ∫ v in (0 : ℝ)..s, g (v / α) := by
          rw [intervalIntegral.integral_comp_div g hα_pos.ne' (a := (0 : ℝ)) (b := s), zero_div,
            smul_eq_mul, inv_mul_cancel_left₀ hα_pos.ne']
        have hsecond : Real.exp (ω * s / α) *
            (K * mstar * ∫ v in (0 : ℝ)..(s / α), g v) / (K * ‖ξ 0‖) =
            ∫ v in (0 : ℝ)..s, |v - r₂ s| * ζ v := by
          rw [hcomp]
          have hfactor : Real.exp (ω * s / α) *
              (K * mstar * (α⁻¹ * ∫ v in (0 : ℝ)..s, g (v / α))) / (K * ‖ξ 0‖) =
              ∫ v in (0 : ℝ)..s,
                (Real.exp (ω * s / α) * (K * mstar) * α⁻¹ / (K * ‖ξ 0‖)) * g (v / α) := by
            rw [intervalIntegral.integral_const_mul]
            ring
          rw [hfactor]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          dsimp only [g, ζ]
          rw [scaledSDCNorm_def, show Real.sqrt (K * 1 * mstar) = α by simp [α]]
          have habs : |v / α - r₂ s / α| = |v - r₂ s| / α := by
            rw [← sub_div, abs_div, abs_of_pos hα_pos]
          have hexp2 : Real.exp (ω * s / α) * Real.exp (-ω * (s / α - v / α)) =
              Real.exp (ω * v / α) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [habs]
          calc (Real.exp (ω * s / α) * (K * mstar) * α⁻¹ / (K * ‖ξ 0‖)) *
                (|v - r₂ s| / α * Real.exp (-ω * (s / α - v / α)) * ‖ξ (v / α)‖)
              = (Real.exp (ω * s / α) * Real.exp (-ω * (s / α - v / α))) *
                  ((K * mstar) / (α * α)) *
                  (|v - r₂ s| * ‖ξ (v / α)‖ / (K * ‖ξ 0‖)) := by ring
            _ = Real.exp (ω * v / α) * 1 * (|v - r₂ s| * ‖ξ (v / α)‖ / (K * ‖ξ 0‖)) := by
                rw [hexp2, ← sq, hα_sq, div_self hkm]
            _ = |v - r₂ s| * (Real.exp (ω * v / α) * ‖ξ (v / α)‖ / (K * ‖ξ 0‖)) := by ring
        calc ζ s
            ≤ Real.exp (ω * s / α) *
                (K * Real.exp (-ω * (s / α)) * ‖ξ 0‖ +
                  K * mstar * ∫ v in (0 : ℝ)..(s / α), g v) / (K * ‖ξ 0‖) := hscaled
          _ = Real.exp (ω * s / α) * (K * Real.exp (-ω * (s / α)) * ‖ξ 0‖) / (K * ‖ξ 0‖) +
                Real.exp (ω * s / α) *
                  (K * mstar * ∫ v in (0 : ℝ)..(s / α), g v) / (K * ‖ξ 0‖) := by ring
          _ = 1 + ∫ v in (0 : ℝ)..s, |v - r₂ s| * ζ v := by
              rw [hfirst, hsecond]
      have hv_ineq : ∀ s ∈ Icc (0 : ℝ) u,
          1 + ∫ v in (0 : ℝ)..s, |v - r₂ s| * v₂ v ≤ v₂ s :=
        fun s hs ↦ expSqrtLogTwo_supersol s hs.1
      have hcmp := le_supersol_of_le_integral_supersol hu_nn hζ_int hv_int
        hζ_bdd hv_bdd hr_bdd hζ_ineq hv_ineq u ⟨hu_nn, le_rfl⟩
      dsimp only [ζ] at hcmp
      rw [scaledSDCNorm_def, show Real.sqrt (K * 1 * mstar) = α by simp [α]] at hcmp
      have hu_div : u / α = τ₀ := by
        dsimp only [u]
        field_simp [hα_pos.ne']
      have hu_exp : ω * u / α = ω * τ₀ := by
        rw [mul_div_assoc, hu_div]
      rw [hu_div, hu_exp] at hcmp
      have hstep1 : Real.exp (ω * τ₀) * ‖ξ τ₀‖ ≤ Real.exp (u * c) * (K * ‖ξ 0‖) :=
        (div_le_iff₀ hdenom_pos).1 hcmp
      have hstep2 : ‖ξ τ₀‖ ≤ Real.exp (-ω * τ₀) * (Real.exp (u * c) * (K * ‖ξ 0‖)) := by
        have hexp_cancel : Real.exp (-ω * τ₀) * Real.exp (ω * τ₀) = 1 := by
          rw [← Real.exp_add]
          have : -ω * τ₀ + ω * τ₀ = 0 := by ring
          rw [this, Real.exp_zero]
        calc ‖ξ τ₀‖ = Real.exp (-ω * τ₀) * (Real.exp (ω * τ₀) * ‖ξ τ₀‖) := by
              rw [← mul_assoc, hexp_cancel, one_mul]
          _ ≤ Real.exp (-ω * τ₀) * (Real.exp (u * c) * (K * ‖ξ 0‖)) := by gcongr
      have hsqrt_prod : α * c = Real.sqrt (K * mstar * Real.log 2) := by
        dsimp only [α, c]
        exact (Real.sqrt_mul hkm_pos.le (Real.log 2)).symm
      refine hstep2.trans_eq ?_
      have hexp_comb : Real.exp (-ω * τ₀) * Real.exp (u * c) =
          Real.exp ((Real.sqrt (K * mstar * Real.log 2) - ω) * τ₀) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [u]
        rw [mul_assoc, mul_comm τ₀ c, ← mul_assoc, hsqrt_prod]
        ring
      calc Real.exp (-ω * τ₀) * (Real.exp (u * c) * (K * ‖ξ 0‖))
          = K * (Real.exp (-ω * τ₀) * Real.exp (u * c)) * ‖ξ 0‖ := by ring
        _ = K * Real.exp ((Real.sqrt (K * mstar * Real.log 2) - ω) * τ₀) * ‖ξ 0‖ := by
            rw [hexp_comb]

/-- Any `A ∈ IsInClassSKLMOT` satisfies the dynamic integral-mean inequality on `[0, tstar]` with
constant `mstar = L * M_tube`, where
`M_tube := sSup ((fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)`. -/
theorem dynamicIntegral_le_of_isInClassSKLMOT
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω T tstar : ℝ}
    (_hT : 0 < T)
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (htstar_pos : 0 < tstar) (htstar_le : tstar ≤ T)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : IsSDCSolIcc A tstar ξ) (hx₀ : ξ 0 ∈ X₀)
    {τ ρ_val : ℝ} (hτ : τ ∈ Icc (0 : ℝ) tstar) (hρ : ρ_val ∈ Icc (0 : ℝ) tstar) :
    let M_tube : ℝ := sSup
      ((fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖) '' sdcReachTube A X₀ tstar)
    (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * ‖A (ξ s) - A (ξ ρ_val)‖ * ‖ξ s‖) ≤
      (L * M_tube) * ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * |s - ρ_val| * ‖ξ s‖ := by
  intro M_tube
  have hunif_tstar := isUnifLipStableOn_sdcReachTube_of_le hA htstar_pos.le htstar_le
  have hbdd_field := bddAbove_norm_sdcField_tube_of_le hA htstar_pos.le htstar_le
  have hmem : ∀ s ∈ Icc (0 : ℝ) tstar, ξ s ∈ sdcReachTube A X₀ tstar :=
    fun s hs ↦ mem_sdcReachTube_of_isSDCSolIcc hξ hx₀ hs
  have hbound : ∀ x ∈ sdcReachTube A X₀ tstar,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) x‖ ≤ M_tube :=
    fun x hx ↦ le_csSup hbdd_field ⟨x, hx, rfl⟩
  have hlip_ξ := lipschitzOnWith_sdcSol_Icc hξ hmem hbound
  have hξ_cont : ContinuousOn ξ (Icc 0 tstar) := ((isSDCSolIcc_def A tstar ξ).1 hξ).1
  have hA_cont := continuousOn_sdcComp_local hunif_tstar.L_nonneg hunif_tstar.lipOn hξ_cont hmem
  have hint1 : IntervalIntegrable
      (fun s ↦ Real.exp (-ω * (τ - s)) * ‖A (ξ s) - A (ξ ρ_val)‖ * ‖ξ s‖) volume 0 τ := by
    have hc1 : ContinuousOn (fun s ↦ Real.exp (-ω * (τ - s))) (Icc 0 τ) := by fun_prop
    have hc2 : ContinuousOn (fun s ↦ ‖A (ξ s) - A (ξ ρ_val)‖) (Icc 0 τ) :=
      ((hA_cont.mono (Icc_subset_Icc le_rfl hτ.2)).sub continuousOn_const).norm
    exact ((hc1.mul hc2).mul
      (hξ_cont.mono (Icc_subset_Icc le_rfl hτ.2)).norm).intervalIntegrable_of_Icc hτ.1
  have hint2 : IntervalIntegrable
      (fun s ↦ (L * M_tube) * (Real.exp (-ω * (τ - s)) * |s - ρ_val| * ‖ξ s‖)) volume 0 τ := by
    have hc1 : ContinuousOn (fun s ↦ Real.exp (-ω * (τ - s))) (Icc 0 τ) := by fun_prop
    have hc2 : ContinuousOn (fun s : ℝ ↦ |s - ρ_val|) (Icc 0 τ) := by fun_prop
    have hc3 := (hc1.mul hc2).mul (hξ_cont.mono (Icc_subset_Icc le_rfl hτ.2)).norm
    exact (hc3.const_mul (L * M_tube)).intervalIntegrable_of_Icc hτ.1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hτ.1 hint1 hint2 fun s hs ↦ ?_
  have hs_tstar : s ∈ Icc (0 : ℝ) tstar := ⟨hs.1, hs.2.trans hτ.2⟩
  have h1 : ‖A (ξ s) - A (ξ ρ_val)‖ ≤ L * ‖ξ s - ξ ρ_val‖ :=
    hunif_tstar.lipOn (ξ s) (hmem s hs_tstar) (ξ ρ_val) (hmem ρ_val hρ)
  have h2 : ‖ξ s - ξ ρ_val‖ ≤ M_tube * |s - ρ_val| := by
    simpa [norm_sub_rev, abs_sub_comm] using hlip_ξ s hs_tstar ρ_val hρ
  have h3 : ‖A (ξ s) - A (ξ ρ_val)‖ ≤ L * (M_tube * |s - ρ_val|) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hunif_tstar.L_nonneg)
  calc Real.exp (-ω * (τ - s)) * ‖A (ξ s) - A (ξ ρ_val)‖ * ‖ξ s‖
      ≤ Real.exp (-ω * (τ - s)) * (L * (M_tube * |s - ρ_val|)) * ‖ξ s‖ := by
        gcongr
    _ = (L * M_tube) * (Real.exp (-ω * (τ - s)) * |s - ρ_val| * ‖ξ s‖) := by ring

/-- Repaired dynamic integral-mean stability theorem (Lemma 3.4, Eqs. (17) and (21)):
if for `0 < tstar ≤ T` (`sdcReachSlice A X₀ tstar ⊆ X₀`), there exists `mstar ≥ 0` such that with
`c := √(log 2)` and `ρ(τ) := max 0 (τ - c / √(K * mstar))` (or `0` if `K * mstar = 0`), every
trajectory `ξ` on `[0, tstar]` with `ξ 0 ∈ X₀` satisfies the dynamic integral-mean inequality for
all intermediate times `τ ∈ [0, tstar]`, and `√(K * mstar * log 2) - ω < 0` and
`-ωstar := log K / tstar + √(K * mstar * log 2) - ω < 0`, then every global forward solution
starting in `X₀` decays exponentially at rate `ωstar` on `ℕ * tstar` and `IsUniformlyExpStableOn
A X₀` holds. -/
theorem locConExpDec_dynamic_repaired
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K L M_T ω T tstar mstar : ℝ}
    (_hT : 0 < T)
    (hA : IsInClassSKLMOT A K L M_T ω (sdcReachTube A X₀ T))
    (htstar_pos : 0 < tstar) (htstar_le : tstar ≤ T)
    (hinv : sdcReachSlice A X₀ tstar ⊆ X₀)
    (hmstar : 0 ≤ mstar)
    (hdyn :
      let c : ℝ := Real.sqrt (Real.log 2)
      let ρ : ℝ → ℝ := fun τ ↦
        if K * mstar = 0 then 0 else max 0 (τ - c / Real.sqrt (K * mstar))
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar ξ → ξ 0 ∈ X₀ →
        ∀ τ ∈ Icc (0 : ℝ) tstar,
          (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * ‖A (ξ s) - A (ξ (ρ τ))‖ * ‖ξ s‖) ≤
            mstar * ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * |s - ρ τ| * ‖ξ s‖)
    (hω_tstar : Real.sqrt (K * mstar * Real.log 2) - ω < 0)
    (hωstar : Real.log K / tstar + (Real.sqrt (K * mstar * Real.log 2) - ω) < 0) :
    let neg_ωstar : ℝ :=
      Real.log K / tstar + (Real.sqrt (K * mstar * Real.log 2) - ω)
    (∀ x₀ ∈ X₀, ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ ∧ ξ 0 = x₀) ∧
    (∀ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolOn A ξ → ξ 0 ∈ X₀ →
      ∀ N : ℕ,
        ‖ξ ((N : ℝ) * tstar)‖ ≤ ‖ξ 0‖ * Real.exp (neg_ωstar * ((N : ℝ) * tstar))) ∧
    IsUniformlyExpStableOn A X₀ := by
  have hunif_tstar := isUnifLipStableOn_sdcReachTube_of_le hA htstar_pos.le htstar_le
  have hstep_decay :
      ∀ η : ℝ → EuclideanSpace ℝ (Fin n), IsSDCSolIcc A tstar η → η 0 ∈ X₀ →
        ∀ τ ∈ Icc (0 : ℝ) tstar,
          ‖η τ‖ ≤ K * Real.exp ((Real.sqrt (K * mstar * Real.log 2) - ω) * τ) * ‖η 0‖ := by
    intro η hη hη0 τ hτ
    exact norm_sdcSol_tau_le_exp_of_dynamic hunif_tstar hmstar hη
      (fun s hs ↦ mem_sdcReachTube_of_isSDCSolIcc hη hη0 hs) (hdyn η hη hη0) hτ
  exact global_exp_stability_of_interval_decay hA htstar_pos htstar_le hinv hstep_decay
    hω_tstar hωstar

end DynamicIntegralMean

end Papers.arxiv_1607_08441
