module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Papers.arxiv_1608_02543.CountingDefs
public import Papers.arxiv_1608_02543.NonConstantDichotomy

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Logarithmic Derivative Tools, Truncated Counting Lemmas, and Valiron--Mokhon'ko

Establishes the finite-measure logarithmic derivative lemma `m(r, f⁽ᵏ⁾ / f) = S(r, f)` for all
non-constant meromorphic functions (rational or transcendental), together with Lemmas 2.1, 2.2,
and 2.3 from Section 2 of Banerjee and Chakraborty, *On the Generalizations Of Br\"{u}ck
Conjecture* (`arXiv:1608.02543`).

## Main declarations

* `isSmallErrorMeas_proximity_iteratedDeriv_div`,
  `IsSmallErrorMeas.of_nonConstantMeromorphic_iteratedDeriv_div`,
  `isSmallErrorMeas_proximity_logDeriv`,
  `IsSmallErrorMeas.of_nonConstantMeromorphic_logDeriv`.
* `lemma2_1`, `lemma2_1_ge_one`, `isSmallErrorMeas_lemma2_1_excess` (`\label{l2.1}`).
* `lemma2_2`, `lemma2_2_ge_one`, `isSmallErrorMeas_lemma2_2_excess` (`\label{l2.2}`).
* `lemma2_3`, `lemma2_3_poly`, `characteristic_evalRatFunc_comp_sub_isSmallErrorMeas`
  (`\label{l2.3}`, Valiron--Mokhon'ko).

## Source correspondence

* `main.tex`, Section 2 (lines 183–185).
-/

public section

open Asymptotics Bornology Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
  ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Private Utilities -/

private lemma finite_poly_roots' {p : ℂ[X]} (hp : p ≠ 0) : {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    exact hz

private lemma poly_eval_ne_zero_codiscrete' {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots' hp).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma meromorphic_poly_eval' (p : ℂ[X]) : Meromorphic fun w ↦ p.eval w :=
  fun z ↦ (p.differentiable.analyticAt z).meromorphicAt

private lemma codiscrete_deriv_congr {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[codiscrete ℂ] g) : deriv f =ᶠ[codiscrete ℂ] deriv g :=
  hf.meromorphicOn.deriv_eventuallyEq_codiscreteWithin hg.meromorphicOn h

private lemma codiscrete_iteratedDeriv_congr {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (h : f =ᶠ[codiscrete ℂ] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[codiscrete ℂ] iteratedDeriv k g := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact codiscrete_deriv_congr (meromorphic_iteratedDeriv hf k)
      (meromorphic_iteratedDeriv hg k) ih

/-! ### Section 1: Finite-Measure Logarithmic Derivative Lemma -/

private noncomputable def ratDeriv (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (r.num.derivative * r.denom - r.num * r.denom.derivative) /
    algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2)

private lemma evalRatFunc_ratDeriv (r : RatFunc ℂ) :
    evalRatFunc (ratDeriv r) =ᶠ[codiscrete ℂ] deriv (evalRatFunc r) := by
  have h1 := evalRatFunc_eq_div_eventuallyEq (pow_ne_zero 2 (RatFunc.denom_ne_zero r))
    (rfl : ratDeriv r = _)
  filter_upwards [h1, poly_eval_ne_zero_codiscrete' (RatFunc.denom_ne_zero r)] with z hz hdz
  rw [hz, eval_sub, eval_mul, eval_mul, eval_pow]
  have hd : HasDerivAt (evalRatFunc r)
      ((r.num.derivative.eval z * r.denom.eval z - r.num.eval z * r.denom.derivative.eval z) /
        (r.denom.eval z) ^ 2) z := by
    have hfun : evalRatFunc r = fun w ↦ r.num.eval w / r.denom.eval w :=
      funext (evalRatFunc_def r)
    rw [hfun]
    exact (r.num.hasDerivAt z).div (r.denom.hasDerivAt z) hdz
  exact hd.deriv.symm

private lemma ratDeriv_eq_of_div {r : RatFunc ℂ} {p q : ℂ[X]} (hq : q ≠ 0)
    (hr : r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) :
    ratDeriv r =
      algebraMap ℂ[X] (RatFunc ℂ) (p.derivative * q - p * q.derivative) /
        algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2) := by
  apply evalRatFunc_injective_codiscrete
  have hdiv : evalRatFunc r =ᶠ[codiscrete ℂ] fun z ↦ p.eval z / q.eval z :=
    evalRatFunc_eq_div_eventuallyEq hq hr
  have hder := codiscrete_deriv_congr (meromorphic_evalRatFunc r)
    ((meromorphic_poly_eval' p).div (meromorphic_poly_eval' q)) hdiv
  have h2 := evalRatFunc_eq_div_eventuallyEq
    (r := algebraMap ℂ[X] (RatFunc ℂ) (p.derivative * q - p * q.derivative) /
      algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2))
    (p := p.derivative * q - p * q.derivative) (q := q ^ 2) (pow_ne_zero 2 hq) rfl
  filter_upwards [evalRatFunc_ratDeriv r, hder, h2, poly_eval_ne_zero_codiscrete' hq]
    with z hz1 hz2 hz3 hqz
  rw [hz1, hz2, hz3, ((p.hasDerivAt z).div (q.hasDerivAt z) hqz).deriv]
  simp [eval_sub, eval_mul, eval_pow]

private lemma ratDeriv_mul (u v : RatFunc ℂ) :
    ratDeriv (u * v) = ratDeriv u * v + u * ratDeriv v := by
  apply evalRatFunc_injective_codiscrete
  have hmul : evalRatFunc (u * v) =ᶠ[codiscrete ℂ] evalRatFunc u * evalRatFunc v :=
    evalRatFunc_mul_eventuallyEq u v
  have hder := codiscrete_deriv_congr (meromorphic_evalRatFunc (u * v))
    ((meromorphic_evalRatFunc u).mul (meromorphic_evalRatFunc v)) hmul
  have hu_open : ∀ᶠ z in codiscrete ℂ, DifferentiableAt ℂ (evalRatFunc u) z := by
    filter_upwards [poly_eval_ne_zero_codiscrete' (RatFunc.denom_ne_zero u)] with z hdz
    rw [show evalRatFunc u = fun w ↦ u.num.eval w / u.denom.eval w from funext (evalRatFunc_def u)]
    exact u.num.differentiableAt.div u.denom.differentiableAt hdz
  have hv_open : ∀ᶠ z in codiscrete ℂ, DifferentiableAt ℂ (evalRatFunc v) z := by
    filter_upwards [poly_eval_ne_zero_codiscrete' (RatFunc.denom_ne_zero v)] with z hdz
    rw [show evalRatFunc v = fun w ↦ v.num.eval w / v.denom.eval w from funext (evalRatFunc_def v)]
    exact v.num.differentiableAt.div v.denom.differentiableAt hdz
  filter_upwards [evalRatFunc_ratDeriv (u * v), hder, hu_open, hv_open,
    evalRatFunc_add_eventuallyEq (ratDeriv u * v) (u * ratDeriv v),
    evalRatFunc_mul_eventuallyEq (ratDeriv u) v,
    evalRatFunc_mul_eventuallyEq u (ratDeriv v),
    evalRatFunc_ratDeriv u, evalRatFunc_ratDeriv v]
    with z hz1 hz2 hdu hdv hadd hm1 hm2 hru hrv
  rw [hz1, hz2, hadd, hm1, hm2, hru, hrv]
  exact deriv_mul hdu hdv

private noncomputable def ratIterDeriv (k : ℕ) (r : RatFunc ℂ) : RatFunc ℂ :=
  Nat.rec r (fun _ ↦ ratDeriv) k

private lemma evalRatFunc_ratIterDeriv (r : RatFunc ℂ) (k : ℕ) :
    iteratedDeriv k (evalRatFunc r) =ᶠ[codiscrete ℂ] evalRatFunc (ratIterDeriv k r) := by
  induction k with
  | zero => simp [ratIterDeriv, iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ratIterDeriv]
    have hder := codiscrete_deriv_congr (meromorphic_iteratedDeriv (meromorphic_evalRatFunc r) k)
      (meromorphic_evalRatFunc (ratIterDeriv k r)) ih
    exact hder.trans (evalRatFunc_ratDeriv (ratIterDeriv k r)).symm

private def IsProperRat (u : RatFunc ℂ) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧
    u = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q ∧
      p.natDegree ≤ q.natDegree

private def IsStrictlyProperRat (u : RatFunc ℂ) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧
    u = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q ∧
      (p = 0 ∨ p.natDegree < q.natDegree)

private lemma isProperRat_one : IsProperRat 1 :=
  ⟨1, 1, one_ne_zero, by simp, le_rfl⟩

private lemma isStrictlyProperRat_to_isProperRat {u : RatFunc ℂ}
    (hu : IsStrictlyProperRat u) : IsProperRat u := by
  obtain ⟨p, q, hq, hu_eq, hpq⟩ := hu
  refine ⟨p, q, hq, hu_eq, ?_⟩
  rcases hpq with rfl | hlt
  · simp
  · exact hlt.le

private lemma isStrictlyProperRat_add {u v : RatFunc ℂ}
    (hu : IsStrictlyProperRat u) (hv : IsStrictlyProperRat v) :
    IsStrictlyProperRat (u + v) := by
  obtain ⟨p₁, q₁, hq₁, rfl, hpq₁⟩ := hu
  obtain ⟨p₂, q₂, hq₂, rfl, hpq₂⟩ := hv
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_, ?_⟩
  · rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hq₁) (RatFunc.algebraMap_ne_zero hq₂),
      map_add, map_mul, map_mul, map_mul]
    ring
  · by_cases hsum : p₁ * q₂ + p₂ * q₁ = 0
    · exact Or.inl hsum
    · right
      rw [Polynomial.natDegree_mul hq₁ hq₂]
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rcases hpq₁ with rfl | h1
        · simp only [zero_mul, natDegree_zero]
          rcases hpq₂ with rfl | h2
          · simp at hsum
          · omega
        · by_cases hp₁ : p₁ = 0
          · subst hp₁
            simp only [zero_mul, natDegree_zero]
            rcases hpq₂ with rfl | h2
            · simp at hsum
            · omega
          · rw [Polynomial.natDegree_mul hp₁ hq₂]
            omega
      · rcases hpq₂ with rfl | h2
        · simp only [zero_mul, natDegree_zero]
          rcases hpq₁ with rfl | h1
          · simp at hsum
          · omega
        · by_cases hp₂ : p₂ = 0
          · subst hp₂
            simp only [zero_mul, natDegree_zero]
            rcases hpq₁ with rfl | h1
            · simp at hsum
            · omega
          · rw [Polynomial.natDegree_mul hp₂ hq₁]
            omega

private lemma isStrictlyProperRat_mul_of_proper {u v : RatFunc ℂ}
    (hu : IsProperRat u) (hv : IsStrictlyProperRat v) :
    IsStrictlyProperRat (u * v) := by
  obtain ⟨p₁, q₁, hq₁, rfl, hpq₁⟩ := hu
  obtain ⟨p₂, q₂, hq₂, rfl, hpq₂⟩ := hv
  refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_, ?_⟩
  · rw [div_mul_div_comm, map_mul, map_mul]
  · by_cases hp : p₁ * p₂ = 0
    · exact Or.inl hp
    · right
      have hp₁ : p₁ ≠ 0 := left_ne_zero_of_mul hp
      have hp₂ : p₂ ≠ 0 := right_ne_zero_of_mul hp
      rw [Polynomial.natDegree_mul hp₁ hp₂, Polynomial.natDegree_mul hq₁ hq₂]
      rcases hpq₂ with rfl | hlt
      · exact absurd rfl hp₂
      · omega

private lemma isStrictlyProperRat_ratDeriv_of_proper {u : RatFunc ℂ} (hu : IsProperRat u) :
    IsStrictlyProperRat (ratDeriv u) := by
  obtain ⟨p, q, hq, hu_eq, hpq⟩ := hu
  refine ⟨p.derivative * q - p * q.derivative, q ^ 2, pow_ne_zero 2 hq,
    ratDeriv_eq_of_div hq hu_eq, ?_⟩
  by_cases hnum : p.derivative * q - p * q.derivative = 0
  · exact Or.inl hnum
  · right
    rw [Polynomial.natDegree_pow, two_mul]
    have hq_pos : 0 < q.natDegree := by
      by_contra hq0
      have hq_eq : q.natDegree = 0 := by omega
      have hp_eq : p.natDegree = 0 := by omega
      have hqd : q.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_eq, Polynomial.derivative_C]
      have hpd : p.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp_eq, Polynomial.derivative_C]
      exact hnum (by simp [hqd, hpd])
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · by_cases hpd : p.derivative = 0
      · rw [hpd, zero_mul, natDegree_zero]
        omega
      · rw [Polynomial.natDegree_mul hpd hq]
        have := Polynomial.natDegree_derivative_lt (p := p) fun h0 ↦ hpd (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
        omega
    · by_cases hqd : q.derivative = 0
      · rw [hqd, mul_zero, natDegree_zero]
        omega
      · by_cases hp0 : p = 0
        · subst hp0
          simp only [zero_mul, natDegree_zero]
          omega
        · rw [Polynomial.natDegree_mul hp0 hqd]
          have := Polynomial.natDegree_derivative_lt (p := q) fun h0 ↦ by omega
          omega

private lemma isStrictlyProperRat_ratDeriv_div {r : RatFunc ℂ} (hr : r ≠ 0) :
    IsStrictlyProperRat (ratDeriv r / r) := by
  have hp0 : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hq0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
    (RatFunc.num_div_denom r).symm
  have hder := ratDeriv_eq_of_div hq0 hr_eq
  have hr_inv : r⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) r.denom / algebraMap ℂ[X] (RatFunc ℂ) r.num := by
    conv_lhs => rw [hr_eq, inv_div]
  refine ⟨r.num.derivative * r.denom - r.num * r.denom.derivative, r.num * r.denom,
    mul_ne_zero hp0 hq0, ?_, ?_⟩
  · rw [div_eq_mul_inv, hder, hr_inv, div_mul_div_comm, map_mul, map_pow]
    have hq_alg : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero hq0
    have hp_alg : algebraMap ℂ[X] (RatFunc ℂ) r.num ≠ 0 := RatFunc.algebraMap_ne_zero hp0
    field_simp [hq_alg, hp_alg]
  · by_cases hnum : r.num.derivative * r.denom - r.num * r.denom.derivative = 0
    · exact Or.inl hnum
    · right
      rw [Polynomial.natDegree_mul hp0 hq0]
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · by_cases hpd : r.num.derivative = 0
        · rw [hpd, zero_mul, natDegree_zero]
          by_contra hle
          have hp_eq : r.num.natDegree = 0 := by omega
          have hq_eq : r.denom.natDegree = 0 := by omega
          have hqd : r.denom.derivative = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hq_eq, Polynomial.derivative_C]
          exact hnum (by simp [hpd, hqd])
        · rw [Polynomial.natDegree_mul hpd hq0]
          have := Polynomial.natDegree_derivative_lt (p := r.num) fun h0 ↦ hpd (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
          omega
      · by_cases hqd : r.denom.derivative = 0
        · rw [hqd, mul_zero, natDegree_zero]
          by_contra hle
          have hp_eq : r.num.natDegree = 0 := by omega
          have hq_eq : r.denom.natDegree = 0 := by omega
          have hpd : r.num.derivative = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hp_eq, Polynomial.derivative_C]
          exact hnum (by simp [hpd, hqd])
        · rw [Polynomial.natDegree_mul hp0 hqd]
          have := Polynomial.natDegree_derivative_lt (p := r.denom) fun h0 ↦ hqd (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
          omega

private lemma isProperRat_ratIterDeriv_div {r : RatFunc ℂ} (hr : r ≠ 0) (k : ℕ) :
    IsProperRat (ratIterDeriv k r / r) ∧
      (1 ≤ k → IsStrictlyProperRat (ratIterDeriv k r / r)) := by
  induction k with
  | zero =>
    refine ⟨?_, fun h ↦ by omega⟩
    simpa [ratIterDeriv, div_self hr] using isProperRat_one
  | succ k ih =>
    have hk_prop : IsProperRat (ratIterDeriv k r / r) := ih.1
    set u : RatFunc ℂ := ratIterDeriv k r / r
    have heq : ratIterDeriv (k + 1) r / r = ratDeriv u + u * (ratDeriv r / r) := by
      have hur : ratIterDeriv k r = u * r := (div_mul_cancel₀ _ hr).symm
      change ratDeriv (ratIterDeriv k r) / r = _
      rw [hur, ratDeriv_mul]
      field_simp [hr]
    have hstrict : IsStrictlyProperRat (ratIterDeriv (k + 1) r / r) := by
      rw [heq]
      exact isStrictlyProperRat_add (isStrictlyProperRat_ratDeriv_of_proper hk_prop)
        (isStrictlyProperRat_mul_of_proper hk_prop (isStrictlyProperRat_ratDeriv_div hr))
    exact ⟨isStrictlyProperRat_to_isProperRat hstrict, fun _ ↦ hstrict⟩

private lemma isBigO_proximity_evalRatFunc_one_of_strictlyProper {s : RatFunc ℂ}
    (hs : IsStrictlyProperRat s) :
    proximity (evalRatFunc s) ⊤ =O[atTop] (1 : ℝ → ℝ) := by
  obtain ⟨p, q, hq, hs_eq, hpq⟩ := hs
  have hcod : evalRatFunc s =ᶠ[codiscrete ℂ] fun z ↦ p.eval z / q.eval z :=
    evalRatFunc_eq_div_eventuallyEq hq hs_eq
  rcases hpq with rfl | hdeg
  · have hzero : ∀ᶠ r in atTop, proximity (evalRatFunc s) ⊤ r = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [proximity_congr_codiscrete hcod (by linarith)]
      have h0 : (fun z : ℂ ↦ (0 : ℂ[X]).eval z / q.eval z) = fun _ ↦ 0 := by ext z; simp
      rw [h0, proximity_const, norm_zero, posLog_zero]
    exact Asymptotics.isBigO_iff.mpr ⟨0, hzero.mono fun r hr ↦ by simp [hr]⟩
  · by_cases hp0 : p = 0
    · subst hp0
      have hzero : ∀ᶠ r in atTop, proximity (evalRatFunc s) ⊤ r = 0 := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [proximity_congr_codiscrete hcod (by linarith)]
        have h0 : (fun z : ℂ ↦ (0 : ℂ[X]).eval z / q.eval z) = fun _ ↦ 0 := by ext z; simp
        rw [h0, proximity_const, norm_zero, posLog_zero]
      exact Asymptotics.isBigO_iff.mpr ⟨0, hzero.mono fun r hr ↦ by simp [hr]⟩
    · have hpeq : p.eval ~[cobounded ℂ] fun z : ℂ ↦ p.leadingCoeff * z ^ p.natDegree :=
        Polynomial.isEquivalent_cobounded_leading_monomial
      have hqeq : q.eval ~[cobounded ℂ] fun z : ℂ ↦ q.leadingCoeff * z ^ q.natDegree :=
        Polynomial.isEquivalent_cobounded_leading_monomial
      have hdiv_eq := hpeq.div hqeq
      have hlead_tend : Tendsto (fun z : ℂ ↦
          (p.leadingCoeff * z ^ p.natDegree) / (q.leadingCoeff * z ^ q.natDegree))
          (cobounded ℂ) (𝓝 0) := by
        set c : ℂ := p.leadingCoeff / q.leadingCoeff
        set d : ℕ := q.natDegree - p.natDegree
        have hd_pos : 0 < d := by omega
        have hlim0 : Tendsto (fun z : ℂ ↦ c * (z⁻¹) ^ d) (cobounded ℂ) (𝓝 (c * 0 ^ d)) :=
          tendsto_const_nhds.mul ((tendsto_inv₀_cobounded (α := ℂ)).pow d)
        rw [zero_pow hd_pos.ne', mul_zero] at hlim0
        refine hlim0.congr' ?_
        have hcb : ∀ᶠ z : ℂ in cobounded ℂ, (2 : ℝ) ≤ ‖z‖ :=
          Filter.hasBasis_cobounded_norm.eventually_iff.mpr ⟨(2 : ℝ), trivial, fun _ hz ↦ hz⟩
        filter_upwards [hcb] with z hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hpow : z ^ q.natDegree = z ^ p.natDegree * z ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hdeg.le]
        rw [inv_pow, hpow]
        dsimp only [c]
        field_simp [hz0, Polynomial.leadingCoeff_ne_zero.mpr hp0,
          Polynomial.leadingCoeff_ne_zero.mpr hq]
      have htend : Tendsto (fun z ↦ p.eval z / q.eval z) (cobounded ℂ) (𝓝 0) :=
        hdiv_eq.tendsto_nhds_iff.mpr hlead_tend
      obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
        (htend.eventually (Metric.ball_mem_nhds 0 one_pos))
      have hzero : ∀ᶠ r in atTop, proximity (evalRatFunc s) ⊤ r = 0 := by
        filter_upwards [eventually_ge_atTop (max 1 R₀)] with r hr
        have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
        have hrR₀ : R₀ ≤ r := (le_max_right 1 R₀).trans hr
        rw [proximity_congr_codiscrete hcod (by linarith), proximity_top]
        have hsphere : EqOn (fun z ↦ posLog ‖p.eval z / q.eval z‖) (fun _ ↦ 0)
            (sphere (0 : ℂ) |r|) := by
          intro z hz
          have hzn : ‖z‖ = r := by simpa [abs_of_pos (zero_lt_one.trans_le hr1)] using hz
          have hball : dist (p.eval z / q.eval z) 0 < 1 := hR₀ (hrR₀.trans_eq hzn.symm)
          rw [dist_zero_right] at hball
          exact (posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hball.le)
        rw [circleAverage_congr_sphere hsphere, circleAverage_const]
      exact Asymptotics.isBigO_iff.mpr ⟨0, hzero.mono fun r hr ↦ by simp [hr]⟩

/-- **Finite-measure logarithmic derivative lemma**: for every non-constant meromorphic function
`f : ℂ → ℂ` and every `k : ℕ`, `m(r, f⁽ᵏ⁾ / f) = S(r, f)` outside an exceptional set of finite
linear measure (`≤ 2`). -/
theorem isSmallErrorMeas_proximity_iteratedDeriv_div {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (k : ℕ) :
    IsSmallErrorMeas f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) := by
  rcases hf.isRationalFunction_or_isTranscendental with hrat | ht
  · refine IsSmallErrorMeas.of_nonConstantMeromorphic_isBigO_one hf ?_
    obtain ⟨q, hfq⟩ := (isRationalFunction_def f).mp hrat
    have hq0 : q ≠ 0 := by
      rintro rfl
      refine hf.not_eventuallyEq_const ⟨0, hfq.mono fun z hz ↦ ?_⟩
      simpa [evalRatFunc_zero] using hz
    have hk_eq : (fun z ↦ iteratedDeriv k f z / f z) =ᶠ[codiscrete ℂ]
        evalRatFunc (ratIterDeriv k q / q) := by
      have hk := codiscrete_iteratedDeriv_congr hf.meromorphic (meromorphic_evalRatFunc q) hfq k
      have hk_rat := hk.trans (evalRatFunc_ratIterDeriv q k)
      have hdiv := evalRatFunc_div_eventuallyEq (ratIterDeriv k q) q
      filter_upwards [hk_rat, hfq, hdiv] with z h1 h2 h3
      rw [h1, h2, h3]
    have hbigO_prox : ∀ {S₁ S₂ : ℝ → ℝ}, S₁ =ᶠ[atTop] S₂ → S₂ =O[atTop] (1 : ℝ → ℝ) →
        S₁ =O[atTop] (1 : ℝ → ℝ) := fun heq hO ↦ heq.trans_isBigO hO
    refine hbigO_prox ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
      proximity_congr_codiscrete hk_eq (by linarith)) ?_
    rcases eq_or_ne k 0 with rfl | hk_pos
    · have h1 : evalRatFunc (ratIterDeriv 0 q / q) = evalRatFunc 1 := by
        simp [ratIterDeriv, div_self hq0]
      rw [h1]
      have hzero : (fun r ↦ proximity (evalRatFunc 1) ⊤ r) =ᶠ[atTop] 0 := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
        have heq1 : evalRatFunc 1 = fun _ : ℂ ↦ 1 := funext evalRatFunc_one
        rw [heq1, proximity_const]
        simp
      exact hzero.trans_isBigO (Asymptotics.isBigO_zero _ _)
    · exact isBigO_proximity_evalRatFunc_one_of_strictlyProper
        ((isProperRat_ratIterDeriv_div hq0 k).2 (Nat.pos_of_ne_zero hk_pos))
  · obtain ⟨E, _, _, hE_lt, C, _, hbound⟩ :=
      exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf.meromorphic k
    refine (isSmallErrorMeas_def f _).mpr ⟨E ∩ Ioi 0, inter_subset_right,
      (measure_mono inter_subset_left).trans_lt hE_lt, fun ε hε ↦ ?_⟩
    have hT_top : Tendsto (characteristic f ⊤) atTop atTop := ht.tendsto_characteristic_top_atTop
    have hlogT : Tendsto (fun r ↦ posLog (characteristic f ⊤ r) / characteristic f ⊤ r)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine (h1.comp hT_top).congr' ?_
      filter_upwards [hT_top.eventually_ge_atTop 1] with r hr
      dsimp only [Function.comp_apply]
      rw [posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hr)]; exact hr)]
    have hinvT : Tendsto (fun r ↦ (1 : ℝ) / characteristic f ⊤ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT_top
    have hsum_lim : Tendsto (fun r ↦
        C * (posLog (characteristic f ⊤ r) + Real.log r + 1) / characteristic f ⊤ r)
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun r ↦ C * (posLog (characteristic f ⊤ r) / characteristic f ⊤ r +
          Real.log r / characteristic f ⊤ r + 1 / characteristic f ⊤ r)) atTop (𝓝 0) := by
        simpa using ((hlogT.add ht.2.2).add hinvT).const_mul C
      exact hsum.congr fun r ↦ by ring
    have hlt := hsum_lim.eventually (Iio_mem_nhds hε)
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.2.1, hlt] with r hr1 hTpos hlt' hrE
    have hr_notE : r ∉ E := fun hmem ↦ hrE ⟨hmem, zero_lt_one.trans_le hr1⟩
    have hprox := (hbound hr1 hr_notE).1
    have hle : C * (posLog (characteristic f ⊤ r) + Real.log r + 1) ≤
        ε * characteristic f ⊤ r := (div_lt_iff₀ hTpos).mp hlt' |>.le
    rw [abs_of_nonneg (proximity_nonneg r)]
    exact hprox.trans hle

/-- Dot-notation alias for `isSmallErrorMeas_proximity_iteratedDeriv_div`. -/
theorem IsSmallErrorMeas.of_nonConstantMeromorphic_iteratedDeriv_div {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (k : ℕ) :
    IsSmallErrorMeas f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) :=
  isSmallErrorMeas_proximity_iteratedDeriv_div hf k

/-- Special case `k = 1` of the finite-measure logarithmic derivative lemma:
`m(r, f' / f) = S(r, f)` for any non-constant meromorphic function `f`. -/
theorem isSmallErrorMeas_proximity_logDeriv {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) :
    IsSmallErrorMeas f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
  have heq : (fun z ↦ iteratedDeriv 1 f z / f z) = logDeriv f := by
    ext z
    rw [iteratedDeriv_one, logDeriv_apply]
  simpa only [heq] using isSmallErrorMeas_proximity_iteratedDeriv_div hf 1

/-- Dot-notation alias for `isSmallErrorMeas_proximity_logDeriv`. -/
theorem IsSmallErrorMeas.of_nonConstantMeromorphic_logDeriv {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) :
    IsSmallErrorMeas f (fun r ↦ proximity (logDeriv f) ⊤ r) :=
  isSmallErrorMeas_proximity_logDeriv hf

/-! ### Section 2: Truncated Counting Bounds (Lemmas 2.1 and 2.2) -/

private lemma divisor_iteratedDeriv_lt_zero {f : ℂ → ℂ} {z : ℂ} {a : ℤ}
    (ha : meromorphicOrderAt f z = (a : WithTop ℤ)) (haneg : a < 0) (k : ℕ) :
    meromorphicOrderAt (iteratedDeriv k f) z = ((a - k : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using ha
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne : ((a - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hd := meromorphicOrderAt_deriv_eq_sub_one hne ih
    simpa [Nat.cast_add, sub_sub] using hd

private lemma meromorphicOrderAt_iteratedDeriv_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (h : 0 ≤ meromorphicOrderAt f z) (k : ℕ) :
    0 ≤ meromorphicOrderAt (iteratedDeriv k f) z := by
  obtain ⟨G, hGa, hGeq⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp h
  have hkeq : iteratedDeriv k f =ᶠ[𝓝[≠] z] iteratedDeriv k G := by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hGeq
    | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact ih.nhdsNE_deriv
  rw [meromorphicOrderAt_congr hkeq, iteratedDeriv_eq_iterate]
  exact (hGa.iterated_deriv k).meromorphicOrderAt_nonneg

private lemma divisor_deriv_ge_sub_one {g : ℂ → ℂ} (hg : Meromorphic g)
    (hg_ne : ¬ (g =ᶠ[codiscrete ℂ] 0)) (hd_ne : ¬ (deriv g =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    divisor g univ z - 1 ≤ divisor (deriv g) univ z := by
  have hg_ntop : meromorphicOrderAt g z ≠ ⊤ := fun htop ↦
    hg_ne (hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  have hd_ntop : meromorphicOrderAt (deriv g) z ≠ ⊤ := fun htop ↦
    hd_ne (hg.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  lift meromorphicOrderAt g z to ℤ using hg_ntop with a ha
  lift meromorphicOrderAt (deriv g) z to ℤ using hd_ntop with b hb
  rw [divisor_apply hg.meromorphicOn (mem_univ z),
    divisor_apply hg.deriv.meromorphicOn (mem_univ z), ← ha, ← hb,
    WithTop.untop₀_coe, WithTop.untop₀_coe]
  by_cases ha0 : a = 0
  · subst ha0
    have hld := meromorphicOrderAt_logDeriv_nonneg (hg z) ha.symm
    rw [logDeriv, meromorphicOrderAt_div (hg z).deriv (hg z), ← ha, ← hb] at hld
    have hle : (0 : ℤ) ≤ b := by
      exact_mod_cast (show ((0 : ℤ) : WithTop ℤ) ≤ ((b : ℤ) : WithTop ℤ) by
        simpa [sub_zero] using hld)
    omega
  · have hld := meromorphicOrderAt_logDeriv_eq_neg_one
      (by rw [← ha]; exact_mod_cast ha0) (by rw [← ha]; exact WithTop.coe_ne_top)
    rw [logDeriv, meromorphicOrderAt_div (hg z).deriv (hg z), ← ha, ← hb] at hld
    have heq : b - a = -1 := by
      exact_mod_cast (show ((b - a : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by
        simpa using hld)
    omega

private lemma divisor_iteratedDeriv_ge_sub {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ)
    (hk_ne : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    divisor f univ z - k ≤ divisor (iteratedDeriv k f) univ z := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hk_ne' : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hk_ne <| by
      rw [iteratedDeriv_succ]
      have hcd := codiscrete_deriv_congr (meromorphic_iteratedDeriv hf k)
        (Meromorphic.const 0) h0
      exact hcd.mono fun _ hw ↦ by simpa [deriv_const] using hw
    have h1 := ih hk_ne'
    have h2 := divisor_deriv_ge_sub_one (meromorphic_iteratedDeriv hf k) hk_ne'
      (by rwa [← iteratedDeriv_succ]) z
    rw [← iteratedDeriv_succ] at h2
    omega

private lemma divisor_iteratedDeriv_relations {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (k : ℕ)
    (hk_ne : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    let a := divisor f univ z
    let b := divisor (iteratedDeriv k f) univ z
    (a < 0 → b = a - k) ∧ (0 ≤ a → 0 ≤ b) ∧ a - k ≤ b := by
  have hgm := meromorphic_iteratedDeriv hf.meromorphic k
  have hk_ntop : meromorphicOrderAt (iteratedDeriv k f) z ≠ ⊤ := fun htop ↦
    hk_ne (hgm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with a ha
  lift meromorphicOrderAt (iteratedDeriv k f) z to ℤ using hk_ntop with b hb
  have ha_eq : divisor f univ z = a := by
    rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← ha, WithTop.untop₀_coe]
  have hb_eq : divisor (iteratedDeriv k f) univ z = b := by
    rw [divisor_apply (meromorphic_iteratedDeriv hf.meromorphic k).meromorphicOn (mem_univ z),
      ← hb, WithTop.untop₀_coe]
  rw [ha_eq, hb_eq]
  refine ⟨fun hneg ↦ ?_, fun hnn ↦ ?_, ?_⟩
  · have hk_ord := divisor_iteratedDeriv_lt_zero ha.symm hneg k
    rw [← hb] at hk_ord
    exact_mod_cast hk_ord
  · have hnn' : 0 ≤ meromorphicOrderAt f z := by rw [← ha]; exact_mod_cast hnn
    have hk_nn := meromorphicOrderAt_iteratedDeriv_nonneg hf.meromorphic hnn' k
    rw [← hb] at hk_nn
    exact_mod_cast hk_nn
  · simpa [ha_eq, hb_eq] using divisor_iteratedDeriv_ge_sub hf.meromorphic k hk_ne z

private lemma divisor_iteratedDeriv_div_eq {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (k : ℕ)
    (hk_ne : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) :
    divisor (fun z ↦ iteratedDeriv k f z / f z) univ =
      divisor (iteratedDeriv k f) univ - divisor f univ := by
  have hgm := meromorphic_iteratedDeriv hf.meromorphic k
  ext z
  have hz : z ∈ (univ : Set ℂ) := mem_univ z
  have hk_ntop : meromorphicOrderAt (iteratedDeriv k f) z ≠ ⊤ := fun htop ↦
    hk_ne (hgm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with a ha
  lift meromorphicOrderAt (iteratedDeriv k f) z to ℤ using hk_ntop with b hb
  have hdiv : meromorphicOrderAt (fun w ↦ iteratedDeriv k f w / f w) z =
      ((b - a : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (iteratedDeriv k f / f) z = _
    rw [meromorphicOrderAt_div (hgm z) (hf.meromorphic z), ← ha, ← hb]
    norm_cast
  have hdiv_lhs : divisor (fun z ↦ iteratedDeriv k f z / f z) univ z =
      (meromorphicOrderAt (fun w ↦ iteratedDeriv k f w / f w) z).untop₀ :=
    divisor_apply (hgm.div hf.meromorphic).meromorphicOn hz
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, hdiv_lhs,
    divisor_apply hgm.meromorphicOn hz, divisor_apply hf.meromorphic.meromorphicOn hz,
    hdiv, ← hb, ← ha, WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe]

private lemma logCounting_divisor_iteratedDeriv_div_le {f : ℂ → ℂ} (hf : NonConstantMeromorphic f)
    (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (divisor (fun z ↦ iteratedDeriv k f z / f z) univ).logCounting r ≤
      proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r +
        |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ iteratedDeriv k f z / f z) 0‖| := by
  set h : ℂ → ℂ := fun z ↦ iteratedDeriv k f z / f z
  have hhm : Meromorphic h := (meromorphic_iteratedDeriv hf.meromorphic k).div hf.meromorphic
  have hinv := characteristic_sub_characteristic_inv_of_ne_zero hhm (by linarith : r ≠ 0)
  have hdiff : (divisor h univ).logCounting r =
      proximity h ⊤ r - proximity h 0 r - Real.log ‖meromorphicTrailingCoeffAt h 0‖ := by
    have heq : (divisor h univ).logCounting r = logCounting h 0 r - logCounting h ⊤ r := by
      rw [log_counting_zero_sub_logCounting_top, Pi.sub_apply]
    have hprox0 : proximity h⁻¹ ⊤ r = proximity h 0 r := by rw [proximity_inv]
    have hcnt0 : logCounting h⁻¹ ⊤ r = logCounting h 0 r := by rw [logCounting_inv]
    change (proximity h ⊤ r + logCounting h ⊤ r) -
        (proximity h⁻¹ ⊤ r + logCounting h⁻¹ ⊤ r) = _ at hinv
    rw [hprox0, hcnt0] at hinv
    linarith
  have h0_nn : 0 ≤ proximity h 0 r := proximity_nonneg r
  linarith [neg_abs_le (Real.log ‖meromorphicTrailingCoeffAt h 0‖)]

/-- **Lemma 2.1 (`\label{l2.1}`, `main.tex:183`)**, explicit `1 ≤ r` form:
`N_p(r, 0; f^{(k)}) ≤ N_{p+k}(r, 0; f) + k \overline{N}(r, ∞; f) + S(r, f)`. -/
theorem lemma2_1_ge_one {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (p k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        truncatedOrderCounting p (iteratedDeriv k f) 0 r ≤
          truncatedOrderCounting (p + k) f 0 r + (k : ℝ) * truncatedLogCounting f ⊤ r + S r := by
  by_cases hk0 : iteratedDeriv k f =ᶠ[codiscrete ℂ] 0
  · refine ⟨fun _ ↦ 0, IsSmallErrorMeas.zero f, fun r hr ↦ ?_⟩
    have hdiv0 : valDivisor (iteratedDeriv k f) 0 = 0 := by
      rw [valDivisor_zero, divisor_congr_codiscreteWithin hk0 isOpen_univ]
      have hz0 : divisor (0 : ℂ → ℂ) univ = 0 := by
        ext z
        simp
      rw [hz0, posPart_zero]
    have hlhs : truncatedOrderCounting p (iteratedDeriv k f) 0 r = 0 := by
      rw [truncatedOrderCounting_def, hdiv0]
      simp
    rw [hlhs, add_zero]
    exact add_nonneg (truncatedOrderCounting_nonneg hr)
      (mul_nonneg (Nat.cast_nonneg k) (truncatedLogCounting_nonneg hr))
  · set h : ℂ → ℂ := fun z ↦ iteratedDeriv k f z / f z
    set C : ℝ := |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
    refine ⟨fun r ↦ proximity h ⊤ r + C,
      (isSmallErrorMeas_proximity_iteratedDeriv_div hf k).add
        (IsSmallErrorMeas.of_nonConstantMeromorphic_const hf C), fun r hr ↦ ?_⟩
    set D_lhs := (valDivisor (iteratedDeriv k f) 0).truncate (p : ℤ) (Int.natCast_nonneg p)
    set D_f0 := (valDivisor f 0).truncate ((p + k : ℕ) : ℤ) (Int.natCast_nonneg (p + k))
    set D_finf := (valDivisor f ⊤).truncate (1 : ℕ) (Int.natCast_nonneg 1)
    have hdiv_le : D_lhs ≤ D_f0 + (k : ℤ) • D_finf + divisor h univ := fun z ↦ by
      have hdiv_h : divisor h univ = divisor (iteratedDeriv k f) univ - divisor f univ :=
        divisor_iteratedDeriv_div_eq hf k hk0
      simp only [D_lhs, D_f0, D_finf, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Function.locallyFinsuppWithin.truncate_apply, valDivisor_zero, valDivisor_top,
        posPart_def, negPart_def, hdiv_h, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply]
      obtain ⟨hneg, hnn, hdiff⟩ := divisor_iteratedDeriv_relations hf k hk0 z
      set a : ℤ := divisor f univ z
      set b : ℤ := divisor (iteratedDeriv k f) univ z
      change min (max b 0) (p : ℤ) ≤
        min (max a 0) ((p + k : ℕ) : ℤ) + (k : ℤ) * min (max (-a) 0) 1 + (b - a)
      rcases lt_or_ge a 0 with ha_neg | ha_nn
      · have hb : b = a - k := hneg ha_neg
        have hmin : min (max (-a) 0) 1 = 1 := by omega
        rw [hmin, mul_one]
        omega
      · have hb : 0 ≤ b := hnn ha_nn
        have hmin : min (max (-a) 0) 1 = 0 := by omega
        rw [hmin, mul_zero]
        omega
    have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
    rw [map_add, map_add, map_zsmul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      zsmul_eq_mul] at hcnt
    have h1 : D_lhs.logCounting r = truncatedOrderCounting p (iteratedDeriv k f) 0 r :=
      (truncatedOrderCounting_def p (iteratedDeriv k f) 0 r).symm
    have h2 : D_f0.logCounting r = truncatedOrderCounting (p + k) f 0 r :=
      (truncatedOrderCounting_def (p + k) f 0 r).symm
    have h3 : D_finf.logCounting r = truncatedLogCounting f ⊤ r := by
      rw [← truncatedOrderCounting_one, truncatedOrderCounting_def]
    rw [h1, h2, h3] at hcnt
    have hdiv_bd := logCounting_divisor_iteratedDeriv_div_le hf k hr
    push_cast at hcnt
    linarith

/-- **Lemma 2.1 (`\label{l2.1}`, `main.tex:183`)**:
`N_p(r, 0; f^{(k)}) ≤ N_{p+k}(r, 0; f) + k \overline{N}(r, ∞; f) + S(r, f)`. -/
theorem lemma2_1 {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (p k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ᶠ r in atTop,
        truncatedOrderCounting p (iteratedDeriv k f) 0 r ≤
          truncatedOrderCounting (p + k) f 0 r + (k : ℝ) * truncatedLogCounting f ⊤ r + S r := by
  obtain ⟨S, hS, hbound⟩ := lemma2_1_ge_one hf p k
  exact ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ hbound r hr⟩

/-- Excess form of Lemma 2.1 (`\label{l2.1}`). -/
theorem isSmallErrorMeas_lemma2_1_excess {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (p k : ℕ) :
    IsSmallErrorMeas f (fun r ↦ max 0 (truncatedOrderCounting p (iteratedDeriv k f) 0 r -
      (truncatedOrderCounting (p + k) f 0 r + (k : ℝ) * truncatedLogCounting f ⊤ r))) := by
  obtain ⟨S, hS, hbound⟩ := lemma2_1_ge_one hf p k
  refine hS.of_abs_le ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 := hbound r hr
  have hnn : 0 ≤ max 0 (truncatedOrderCounting p (iteratedDeriv k f) 0 r -
      (truncatedOrderCounting (p + k) f 0 r + (k : ℝ) * truncatedLogCounting f ⊤ r)) :=
    le_max_left _ _
  rw [abs_of_nonneg hnn]
  have hnonneg0 : 0 ≤ truncatedOrderCounting p (iteratedDeriv k f) 0 r :=
    @truncatedOrderCounting_nonneg p (iteratedDeriv k f) 0 r hr
  have hnonneg1 : 0 ≤ truncatedOrderCounting (p + k) f 0 r :=
    @truncatedOrderCounting_nonneg (p + k) f 0 r hr
  have hnonneg2 : 0 ≤ truncatedLogCounting f ⊤ r := truncatedLogCounting_nonneg hr
  have hmul_nn : 0 ≤ (k : ℝ) * truncatedLogCounting f ⊤ r :=
    mul_nonneg (Nat.cast_nonneg k) hnonneg2
  exact max_le (by linarith [abs_nonneg (S r)])
    ((sub_le_iff_le_add'.mpr h1).trans (le_abs_self (S r)))

/-- **Lemma 2.2 (`\label{l2.2}`, `main.tex:184`)**, explicit `1 ≤ r` form:
`N(r, 0; f^{(k)} | f ≠ 0) ≤ k \overline{N}(r, ∞; f) + N(r, 0; f | < k) +
k \overline{N}(r, 0; f | ≥ k) + S(r, f)`. -/
theorem lemma2_2_ge_one {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        countingNeVal (iteratedDeriv k f) f 0 0 r ≤
          (k : ℝ) * truncatedLogCounting f ⊤ r + countingLt f 0 k r +
            (k : ℝ) * reducedCountingGe f 0 k r + S r := by
  by_cases hk0 : iteratedDeriv k f =ᶠ[codiscrete ℂ] 0
  · refine ⟨fun _ ↦ 0, IsSmallErrorMeas.zero f, fun r hr ↦ ?_⟩
    have hdiv0 : valDivisor (iteratedDeriv k f) 0 = 0 := by
      rw [valDivisor_zero, divisor_congr_codiscreteWithin hk0 isOpen_univ]
      have hz0 : divisor (0 : ℂ → ℂ) univ = 0 := by
        ext z
        simp
      rw [hz0, posPart_zero]
    have hlhs : countingNeVal (iteratedDeriv k f) f 0 0 r = 0 := by
      have hf0 : filterDivisor (valDivisor (iteratedDeriv k f) 0) (fun z ↦ valMult f 0 z = 0) =
          0 := by
        ext z
        classical
        simp [filterDivisor_apply, hdiv0]
      rw [countingNeVal_def, hf0]
      simp
    rw [hlhs, add_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg k) (truncatedLogCounting_nonneg hr))
      (countingLt_nonneg f 0 k hr))
      (mul_nonneg (Nat.cast_nonneg k) (reducedCountingGe_nonneg f 0 k hr))
  · set h : ℂ → ℂ := fun z ↦ iteratedDeriv k f z / f z
    set C : ℝ := |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
    refine ⟨fun r ↦ proximity h ⊤ r + C,
      (isSmallErrorMeas_proximity_iteratedDeriv_div hf k).add
        (IsSmallErrorMeas.of_nonConstantMeromorphic_const hf C), fun r hr ↦ ?_⟩
    set D_lhs := filterDivisor (valDivisor (iteratedDeriv k f) 0) (fun z ↦ valMult f 0 z = 0)
    set D_finf := (valDivisor f ⊤).truncate (1 : ℕ) (Int.natCast_nonneg 1)
    set D_lt := filterDivisor (valDivisor f 0) (fun z ↦ valMult f 0 z < k)
    set D_ge := (filterDivisor (valDivisor f 0) (fun z ↦ k ≤ valMult f 0 z)).truncate₁
    have hdiv_le : D_lhs ≤ (k : ℤ) • D_finf + D_lt + (k : ℤ) • D_ge + divisor h univ := fun z ↦ by
      classical
      have hdiv_h : divisor h univ = divisor (iteratedDeriv k f) univ - divisor f univ :=
        divisor_iteratedDeriv_div_eq hf k hk0
      simp only [D_lhs, D_finf, D_lt, D_ge, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply, valDivisor_zero,
        valDivisor_top, valMult_zero, zeroMultiplicity_def, posPart_def, negPart_def, hdiv_h,
        Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, Nat.cast_one]
      obtain ⟨hneg, hnn, hdiff⟩ := divisor_iteratedDeriv_relations hf k hk0 z
      set a : ℤ := divisor f univ z
      set b : ℤ := divisor (iteratedDeriv k f) univ z
      have hsup_b : (divisor (iteratedDeriv k f) univ ⊔ 0) z = max b 0 := rfl
      have hsup_a : (divisor f univ ⊔ 0) z = max a 0 := rfl
      have hsup_na : (-divisor f univ ⊔ 0) z = max (-a) 0 := rfl
      rw [hsup_b, hsup_a, hsup_na]
      rcases lt_or_ge a 0 with ha_neg | ha_nn
      · have hb : b = a - k := hneg ha_neg
        have hto : a.toNat = 0 := Int.toNat_of_nonpos ha_neg.le
        have hmin : min (max (-a) 0) 1 = 1 := by omega
        have hmaxa : max a 0 = 0 := max_eq_right ha_neg.le
        have hmin0 : min (0 : ℤ) 1 = 0 := rfl
        rw [hto, hmin, hmaxa]
        split_ifs <;> simp only [hmin0, mul_zero, mul_one] <;> omega
      · have hb : 0 ≤ b := hnn ha_nn
        have hto : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nn
        have hmin : min (max (-a) 0) 1 = 0 := by omega
        rw [hmin, mul_zero, zero_add]
        rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
        · have hto0 : a.toNat = 0 := by omega
          have hmaxa : max a 0 = 0 := by omega
          have hmin0 : min (0 : ℤ) 1 = 0 := rfl
          rw [hto0, hmaxa]
          split_ifs <;> simp only [hmin0, mul_zero] <;> omega
        · have h0 : a.toNat ≠ 0 := by omega
          have hmaxa : max a 0 = a := max_eq_left ha_nn
          have hmin1 : min a 1 = 1 := min_eq_right (by omega)
          have hmin0 : min (0 : ℤ) 1 = 0 := rfl
          simp only [h0, ↓reduceIte, hmaxa]
          by_cases hk : a.toNat < k
          · have hnk : ¬ k ≤ a.toNat := by omega
            simp only [hk, hnk, ↓reduceIte, hmin0, mul_zero]; omega
          · have hnk : k ≤ a.toNat := by omega
            simp only [hk, hnk, ↓reduceIte, hmin1, mul_one]; omega
    have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
    rw [map_add, map_add, map_add, map_zsmul, map_zsmul, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul] at hcnt
    have h1 : D_lhs.logCounting r = countingNeVal (iteratedDeriv k f) f 0 0 r :=
      (countingNeVal_def (iteratedDeriv k f) f 0 0 r).symm
    have h2 : D_finf.logCounting r = truncatedLogCounting f ⊤ r := by
      rw [← truncatedOrderCounting_one, truncatedOrderCounting_def]
    have h3 : D_lt.logCounting r = countingLt f 0 k r := (countingLt_def f 0 k r).symm
    have h4 : D_ge.logCounting r = reducedCountingGe f 0 k r :=
      (reducedCountingGe_def f 0 k r).symm
    rw [h1, h2, h3, h4] at hcnt
    have hdiv_bd := logCounting_divisor_iteratedDeriv_div_le hf k hr
    push_cast at hcnt
    linarith

/-- **Lemma 2.2 (`\label{l2.2}`, `main.tex:184`)**:
`N(r, 0; f^{(k)} | f ≠ 0) ≤ k \overline{N}(r, ∞; f) + N(r, 0; f | < k) +
k \overline{N}(r, 0; f | ≥ k) + S(r, f)`. -/
theorem lemma2_2 {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ᶠ r in atTop,
        countingNeVal (iteratedDeriv k f) f 0 0 r ≤
          (k : ℝ) * truncatedLogCounting f ⊤ r + countingLt f 0 k r +
            (k : ℝ) * reducedCountingGe f 0 k r + S r := by
  obtain ⟨S, hS, hbound⟩ := lemma2_2_ge_one hf k
  exact ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ hbound r hr⟩

/-- Excess form of Lemma 2.2 (`\label{l2.2}`). -/
theorem isSmallErrorMeas_lemma2_2_excess {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (k : ℕ) :
    IsSmallErrorMeas f (fun r ↦ max 0 (countingNeVal (iteratedDeriv k f) f 0 0 r -
      ((k : ℝ) * truncatedLogCounting f ⊤ r + countingLt f 0 k r +
        (k : ℝ) * reducedCountingGe f 0 k r))) := by
  obtain ⟨S, hS, hbound⟩ := lemma2_2_ge_one hf k
  refine hS.of_abs_le ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 := hbound r hr
  have hnn : 0 ≤ max 0 (countingNeVal (iteratedDeriv k f) f 0 0 r -
      ((k : ℝ) * truncatedLogCounting f ⊤ r + countingLt f 0 k r +
        (k : ℝ) * reducedCountingGe f 0 k r)) := le_max_left _ _
  rw [abs_of_nonneg hnn]
  exact max_le (abs_nonneg (S r)) ((sub_le_iff_le_add'.mpr h1).trans (le_abs_self (S r)))

/-! ### Section 3: Valiron--Mokhon'ko Rational Characteristic Theorem (Lemma 2.3) -/

/-- **Lemma 2.3 (Valiron--Mokhon'ko, `\label{l2.3}`, `main.tex:185`)**: for any non-constant
meromorphic function `f : ℂ → ℂ` and nonzero coprime polynomials `P, Q : ℂ[X]`,
`T(r, P(f) / Q(f)) = max (deg P) (deg Q) * T(r, f) + S(r, f)`. -/
theorem lemma2_3 {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) :
    IsSmallErrorMeas f (fun r ↦ characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r -
      (max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r) :=
  IsSmallErrorMeas.of_nonConstantMeromorphic_isBigO_one hf
    (isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP hQ hcop hf.meromorphic
      hf.not_eventuallyEq_const)

/-- Polynomial specialization of Lemma 2.3 (`Q = 1`):
`T(r, P(f)) = (deg P) * T(r, f) + S(r, f)`. -/
theorem lemma2_3_poly {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) {P : ℂ[X]} (hP : P ≠ 0) :
    IsSmallErrorMeas f (fun r ↦ characteristic (fun z ↦ P.eval (f z)) ⊤ r -
      (P.natDegree : ℝ) * characteristic f ⊤ r) :=
  IsSmallErrorMeas.of_nonConstantMeromorphic_isBigO_one hf
    (isBigO_characteristic_polynomial_comp_sub hP hf.meromorphic)

/-- `RatFunc ℂ` specialization of Lemma 2.3: for any nonzero `R : RatFunc ℂ`,
`T(r, R(f)) = max (deg R.num) (deg R.denom) * T(r, f) + S(r, f)`. -/
theorem characteristic_evalRatFunc_comp_sub_isSmallErrorMeas {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) {R : RatFunc ℂ} (hR : R ≠ 0) :
    IsSmallErrorMeas f (fun r ↦ characteristic (fun z ↦ evalRatFunc R (f z)) ⊤ r -
      (max R.num.natDegree R.denom.natDegree : ℝ) * characteristic f ⊤ r) := by
  have h1 := lemma2_3 hf (RatFunc.num_ne_zero hR) (RatFunc.denom_ne_zero R)
    (RatFunc.isCoprime_num_denom R)
  refine h1.congr_eventually (Eventually.of_forall fun r ↦ ?_)
  have heq : (fun z ↦ R.num.eval (f z) / R.denom.eval (f z)) = fun z ↦ evalRatFunc R (f z) := by
    ext z
    exact (evalRatFunc_def R (f z)).symm
  rw [heq]

end Papers.arxiv_1608_02543
