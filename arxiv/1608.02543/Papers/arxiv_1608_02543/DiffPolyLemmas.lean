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

public import Papers.arxiv_1608_02543.CountingDefs
public import Papers.arxiv_1608_02543.DiffPolyDefs
public import Papers.arxiv_1608_02543.LogDerivTools

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers

/-!
# Differential Polynomial Proximity, Counting, and Characteristic Estimates

Establishes Lemmas 2.4–2.7 and the repaired Lemma 2.8 for differential polynomials `P[f]` with
small meromorphic coefficients over a non-constant meromorphic function `f : ℂ → ℂ`.
See `main.tex`, Section 2 (lines 186–204). Lemma 2.8
(`main.tex:198`) omits `\ol d(P) N(r, 0; f)` present in its proof (`main.tex:204`);
`lemma2_8_repaired` includes this term and assumes `Q[f] ≢ 0` and `0 < \underline d(Q)`.
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Private Proximity and Monomial Helpers -/

private noncomputable def diffPolyProxIntegrand {k : ℕ}
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log (P.support.card) + ∑ d ∈ P.support, (log⁺ ‖P.coeff d z‖ +
    ∑ i : Fin (k + 1), (d i : ℝ) * log⁺ ‖iteratedDeriv i.val f z / f z‖)

private noncomputable def diffPolyProxErr {k : ℕ}
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.log (P.support.card) + ∑ d ∈ P.support, (proximity (P.coeff d) ⊤ r +
    ∑ i : Fin (k + 1), (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i.val f z / f z) ⊤ r)

private lemma diffPolyProxIntegrand_nonneg {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} (hP : P ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ diffPolyProxIntegrand P f z :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast (MvPolynomial.support_nonempty.mpr hP).card_pos))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg posLog_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg))

private lemma circleIntegrable_const_mul {f : ℂ → ℝ} (c : ℝ) {z : ℂ} {r : ℝ}
    (hf : CircleIntegrable f z r) : CircleIntegrable (fun w ↦ c * f w) z r := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (show CircleIntegrable (fun w ↦ c • f w) z r from CircleIntegrable.const_smul (a := c) hf)

private lemma circleIntegrable_diffPolyProxIntegrand {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {f : ℂ → ℂ} (hf : Meromorphic f)
    (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (r : ℝ) :
    CircleIntegrable (diffPolyProxIntegrand P f) 0 r :=
  (circleIntegrable_const _ 0 r).add (CircleIntegrable.fun_sum P.support fun d hd ↦
    (hcoeff d hd).meromorphicOn.circleIntegrable_posLog_norm.add
      (CircleIntegrable.fun_sum Finset.univ fun i _ ↦ circleIntegrable_const_mul (d i : ℝ)
        (((meromorphic_iteratedDeriv hf i.val).div hf).meromorphicOn.circleIntegrable_posLog_norm)))

private lemma circleAverage_diffPolyProxIntegrand {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {f : ℂ → ℂ} (hf : Meromorphic f)
    (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (r : ℝ) :
    circleAverage (diffPolyProxIntegrand P f) 0 r = diffPolyProxErr P f r := by
  have hmul : ∀ (d : Fin (k + 1) →₀ ℕ) (i : Fin (k + 1)), CircleIntegrable
      (fun z ↦ (d i : ℝ) * log⁺ ‖iteratedDeriv i.val f z / f z‖) 0 r := fun d i ↦
    circleIntegrable_const_mul (d i : ℝ) (((meromorphic_iteratedDeriv hf i.val).div
      hf).meromorphicOn.circleIntegrable_posLog_norm)
  have hterm : ∀ d ∈ P.support, CircleIntegrable (fun z ↦ log⁺ ‖P.coeff d z‖ +
      ∑ i : Fin (k + 1), (d i : ℝ) * log⁺ ‖iteratedDeriv i.val f z / f z‖) 0 r := fun d hd ↦
    (hcoeff d hd).meromorphicOn.circleIntegrable_posLog_norm.add
      (CircleIntegrable.fun_sum Finset.univ fun i _ ↦ hmul d i)
  rw [show diffPolyProxIntegrand P f = fun z ↦ Real.log (P.support.card) + ∑ d ∈ P.support,
      (log⁺ ‖P.coeff d z‖ + ∑ i : Fin (k + 1), (d i : ℝ) *
        log⁺ ‖iteratedDeriv i.val f z / f z‖) from rfl,
    circleAverage_fun_add (circleIntegrable_const _ 0 r) (CircleIntegrable.fun_sum _ hterm),
    circleAverage_const, circleAverage_fun_sum hterm, diffPolyProxErr]
  refine congrArg (Real.log P.support.card + ·) (Finset.sum_congr rfl fun d hd ↦ ?_)
  rw [circleAverage_fun_add (hcoeff d hd).meromorphicOn.circleIntegrable_posLog_norm
    (CircleIntegrable.fun_sum Finset.univ fun i _ ↦ hmul d i),
    circleAverage_fun_sum fun i _ ↦ hmul d i]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by
    simpa only [smul_eq_mul, ← proximity_top] using circleAverage_fun_smul (a := (d i : ℝ))
      (c := 0) (R := r) (f := fun z ↦ log⁺ ‖iteratedDeriv i.val f z / f z‖))

private lemma circleIntegrable_mul_posLog_add_err {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (c r : ℝ) :
    CircleIntegrable (fun z ↦ c * log⁺ ‖g z‖ + diffPolyProxIntegrand P f z) 0 r :=
  (circleIntegrable_const_mul c hg.meromorphicOn.circleIntegrable_posLog_norm).add
    (circleIntegrable_diffPolyProxIntegrand hf hcoeff r)

private lemma circleAverage_mul_posLog_add_err {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (c r : ℝ) :
    circleAverage (fun z ↦ c * log⁺ ‖g z‖ + diffPolyProxIntegrand P f z) 0 r =
      c * proximity g ⊤ r + diffPolyProxErr P f r := by
  rw [circleAverage_fun_add (circleIntegrable_const_mul c
        hg.meromorphicOn.circleIntegrable_posLog_norm)
      (circleIntegrable_diffPolyProxIntegrand hf hcoeff r),
    circleAverage_diffPolyProxIntegrand hf hcoeff r]
  have hsmul := circleAverage_fun_smul (a := c) (c := 0) (R := r) (f := fun z ↦ log⁺ ‖g z‖)
  simp only [smul_eq_mul] at hsmul; rw [hsmul, proximity_top]

private lemma isSmallErrorMeas_diffPolyProxErr {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    IsSmallErrorMeas f (diffPolyProxErr P f) :=
  (IsSmallErrorMeas.of_nonConstantMeromorphic_const hf (Real.log P.support.card)).add
    (IsSmallErrorMeas.sum P.support fun d hd ↦
      ((hP.2 d hd).2.2.proximity_top_of_isSmallErrorMeas_characteristic).add
        (IsSmallErrorMeas.sum Finset.univ fun i _ ↦
          (isSmallErrorMeas_proximity_iteratedDeriv_div hf i.val).const_mul (d i : ℝ)))

private lemma proximity_le_of_ne_zero {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f g h : ℂ → ℂ} (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P)
    (hg : Meromorphic g) (hh : Meromorphic h) {c : ℝ} {r : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c)
    (hpw : ∀ z : ℂ, f z ≠ 0 → log⁺ ‖g z‖ ≤ c * log⁺ ‖h z‖ + diffPolyProxIntegrand P f z) :
    proximity g ⊤ r ≤ c * proximity h ⊤ r + diffPolyProxErr P f r := by
  have hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d) := fun d hd ↦ (hP.2 d hd).1
  set lhsFn : ℂ → ℝ := fun z ↦ if f z = 0 then 0 else log⁺ ‖g z‖
  have hcod : lhsFn =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ log⁺ ‖g z‖ :=
    (hf.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun x _ ↦ hf.meromorphicOrderAt_ne_top x).mono fun z hz ↦ by simp [lhsFn, hz]
  have hle : ∀ z : ℂ, lhsFn z ≤ c * log⁺ ‖h z‖ + diffPolyProxIntegrand P f z := fun z ↦ by
    dsimp only [lhsFn]
    by_cases hfz : f z = 0
    · simp only [hfz, ↓reduceIte]
      exact add_nonneg (mul_nonneg hc posLog_nonneg) (diffPolyProxIntegrand_nonneg hP.1 f z)
    · simpa only [hfz, ↓reduceIte] using hpw z hfz
  have havg := circleAverage_mono ((circleIntegrable_congr_codiscreteWithin hcod).mpr
      hg.meromorphicOn.circleIntegrable_posLog_norm)
    (circleIntegrable_mul_posLog_add_err hf.meromorphic hh hcoeff c r) fun z _ ↦ hle z
  rw [proximity_top, ← circleAverage_congr_codiscreteWithin hcod (by linarith)]
  exact havg.trans_eq (circleAverage_mul_posLog_add_err hf.meromorphic hh hcoeff c r)

private lemma norm_evalDiffPoly_div_pow_le {k : ℕ}
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0)
    (m : ℕ) {M : ℝ} (hM : ∀ d ∈ P.support, ‖f z‖ ^ monomialDeg d / ‖f z‖ ^ m ≤ M) :
    ‖evalDiffPoly P f z / f z ^ m‖ ≤ M * ∑ d ∈ P.support,
      ‖P.coeff d z‖ * ∏ i : Fin (k + 1), ‖iteratedDeriv i.val f z / f z‖ ^ d i := by
  have hterm : ∀ d ∈ P.support, P.coeff d z * (∏ i : Fin (k + 1),
      iteratedDeriv i.val f z ^ d i) / f z ^ m = (f z ^ monomialDeg d / f z ^ m) *
        (P.coeff d z * ∏ i : Fin (k + 1), (iteratedDeriv i.val f z / f z) ^ d i) := fun d _ ↦ by
    rw [show ∏ i : Fin (k + 1), iteratedDeriv i.val f z ^ d i = f z ^ monomialDeg d *
        ∏ i : Fin (k + 1), (iteratedDeriv i.val f z / f z) ^ d i by
      rw [monomialDeg_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow, mul_div_cancel₀ _ hfz]]; ring
  rw [evalDiffPoly_def, Finset.sum_div, Finset.sum_congr rfl hterm, Finset.mul_sum]
  refine (norm_sum_le P.support _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  rw [norm_mul, norm_div, norm_pow, norm_pow, norm_mul, norm_prod]; simp_rw [norm_pow]
  exact mul_le_mul_of_nonneg_right (hM d hd) (by positivity)

private lemma posLog_sum_monomial_div_le {k : ℕ}
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    log⁺ (∑ d ∈ P.support, ‖P.coeff d z‖ * ∏ i : Fin (k + 1),
      ‖iteratedDeriv i.val f z / f z‖ ^ d i) ≤ diffPolyProxIntegrand P f z := by
  refine (posLog_sum P.support _).trans ?_; rw [diffPolyProxIntegrand]
  refine add_le_add_right (Finset.sum_le_sum fun d _ ↦ ?_) _
  have h1 : log⁺ (‖P.coeff d z‖ * ∏ i : Fin (k + 1), ‖iteratedDeriv i.val f z / f z‖ ^ d i) ≤
      log⁺ ‖P.coeff d z‖ + log⁺ (∏ i : Fin (k + 1), ‖iteratedDeriv i.val f z / f z‖ ^ d i) :=
    posLog_mul
  linarith [(posLog_prod Finset.univ (fun i ↦ ‖iteratedDeriv i.val f z / f z‖ ^ d i)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ posLog_pow _ _)]

private lemma posLog_norm_le_mul_add_err {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) (m n : ℕ) (g : ℂ)
    (hM : ∀ d ∈ P.support, ‖f z‖ ^ monomialDeg d / ‖f z‖ ^ m ≤ max 1 ‖g‖ ^ n) :
    log⁺ ‖evalDiffPoly P f z / f z ^ m‖ ≤ (n : ℝ) * log⁺ ‖g‖ + diffPolyProxIntegrand P f z := by
  have hpl := (posLog_le_posLog (by linarith [norm_nonneg (evalDiffPoly P f z / f z ^ m)])
    (norm_evalDiffPoly_div_pow_le P hfz m hM)).trans posLog_mul
  have hpl_pow : log⁺ (max 1 ‖g‖ ^ n) = (n : ℝ) * log⁺ ‖g‖ := by
    rw [posLog_pow, posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact le_max_left 1 _),
      posLog_eq_log_max_one (norm_nonneg _)]
  linarith [posLog_sum_monomial_div_le P f z]

/-! ### Private Divisor and Pole-Order Helpers -/

private noncomputable def monoTerm {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (d : Fin (k + 1) →₀ ℕ) (w : ℂ) : ℂ :=
  P.coeff d w * ∏ i : Fin (k + 1), iteratedDeriv i.val f w ^ d i

private lemma negPart_divisor_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ d ∈ s, Meromorphic (g d)) {z : ℂ} {M : ℤ} (hM : 0 ≤ M)
    (hbd : ∀ d ∈ s, (divisor (g d) univ)⁻ z ≤ M) : (divisor (∑ d ∈ s, g d) univ)⁻ z ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show divisor (0 : ℂ → ℂ) univ = 0 by ext w; simp] using hM
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    have hmax := negPart_divisor_add_le_max (U := (univ : Set ℂ))
      (hg d (Finset.mem_insert_self d s)).meromorphicOn
      (Meromorphic.sum fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)).meromorphicOn z
    rw [Function.locallyFinsuppWithin.max_apply] at hmax
    exact hmax.trans (max_le (hbd d (Finset.mem_insert_self d s)) (ih (fun x hx ↦ hg x
      (Finset.mem_insert_of_mem hx)) (fun x hx ↦ hbd x (Finset.mem_insert_of_mem hx))))

private lemma meromorphicOrderAt_iteratedDeriv_of_forall_ne {f : ℂ → ℂ} {z : ℂ} {a : ℤ}
    (ha : meromorphicOrderAt f z = (a : WithTop ℤ)) {m : ℕ}
    (hne : ∀ j : ℕ, j < m → a ≠ (j : ℤ)) :
    meromorphicOrderAt (iteratedDeriv m f) z = ((a - m : ℤ) : WithTop ℤ) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using ha
  | succ m ih =>
    rw [iteratedDeriv_succ]
    simpa [Nat.cast_add, sub_sub] using meromorphicOrderAt_deriv_eq_sub_one
      (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (hne m (Nat.lt_succ_self m))))
      (ih fun j hj ↦ hne j (hj.trans (Nat.lt_succ_self m)))

private lemma meromorphicOrderAt_iteratedDeriv_nonneg' {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (h : 0 ≤ meromorphicOrderAt f z) (m : ℕ) :
    0 ≤ meromorphicOrderAt (iteratedDeriv m f) z := by
  obtain ⟨G, hGa, hGeq⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp h
  have hkeq : iteratedDeriv m f =ᶠ[𝓝[≠] z] iteratedDeriv m G := by
    induction m with
    | zero => simpa using hGeq
    | succ m ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.nhdsNE_deriv
  rw [meromorphicOrderAt_congr hkeq, iteratedDeriv_eq_iterate]
  exact (hGa.iterated_deriv m).meromorphicOrderAt_nonneg

private lemma meromorphic_monomialTerm {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f : ℂ → ℂ} (hf : Meromorphic f) {d : Fin (k + 1) →₀ ℕ} (hcoeff : Meromorphic (P.coeff d)) :
    Meromorphic (monoTerm P f d) := fun w ↦ (hcoeff w).mul
  (MeromorphicAt.fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i.val w).pow (d i))

private lemma divisor_div_pow_eq {g f : ℂ → ℂ} (hg : Meromorphic g) (hf : Meromorphic f)
    (hg_ntop : ∀ w, meromorphicOrderAt g w ≠ ⊤) (hf_ntop : ∀ w, meromorphicOrderAt f w ≠ ⊤)
    (n : ℕ) (z : ℂ) :
    divisor (fun w ↦ g w / f w ^ n) univ z = divisor g univ z - (n : ℤ) * divisor f univ z := by
  lift meromorphicOrderAt g z to ℤ using hg_ntop z with p hp
  lift meromorphicOrderAt f z to ℤ using hf_ntop z with a ha
  have hgm : Meromorphic (fun w ↦ g w / f w ^ n) := fun w ↦ (hg w).div ((hf w).pow n)
  have hord : meromorphicOrderAt (fun w ↦ g w / f w ^ n) z =
      ((p - (n : ℤ) * a : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (g / f ^ n) z = _
    rw [meromorphicOrderAt_div (hg z) ((fun w ↦ (hf w).pow n) z),
      meromorphicOrderAt_pow (hf z), ← hp, ← ha]; norm_cast
  rw [divisor_apply hgm.meromorphicOn (mem_univ z), divisor_apply hg.meromorphicOn (mem_univ z),
    divisor_apply hf.meromorphicOn (mem_univ z), hord, ← hp, ← ha, WithTop.untop₀_coe,
    WithTop.untop₀_coe, WithTop.untop₀_coe]

private lemma divisor_monomialTerm_eq {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f : ℂ → ℂ} (hf : Meromorphic f) {d : Fin (k + 1) →₀ ℕ} (hcoeff : Meromorphic (P.coeff d))
    (ht_nz : ¬ (monoTerm P f d =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    divisor (monoTerm P f d) univ z = divisor (P.coeff d) univ z +
      ∑ i : Fin (k + 1), (d i : ℤ) * divisor (iteratedDeriv i.val f) univ z := by
  have hc_ntop : meromorphicOrderAt (P.coeff d) z ≠ ⊤ := fun htop ↦
    ht_nz ((hcoeff.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩).mono
      fun w hw ↦ by simp [monoTerm, hw])
  have hi_ntop : ∀ i : Fin (k + 1), d i ≠ 0 →
      meromorphicOrderAt (iteratedDeriv i.val f) z ≠ ⊤ := fun i hdi htop ↦ ht_nz <|
    ((meromorphic_iteratedDeriv hf i.val).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨z, htop⟩).mono fun w hw ↦ by
      rw [monoTerm, Pi.zero_apply, mul_eq_zero]
      exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw, hdi]))
  have hpow_ord : ∀ i : Fin (k + 1), meromorphicOrderAt (fun w ↦ iteratedDeriv i.val f w ^ d i) z =
      (((d i : ℤ) * divisor (iteratedDeriv i.val f) univ z : ℤ) : WithTop ℤ) := fun i ↦ by
    by_cases hdi : d i = 0
    · simp [hdi, meromorphicOrderAt_const]
    · have him := meromorphic_iteratedDeriv hf i.val
      lift meromorphicOrderAt (iteratedDeriv i.val f) z to ℤ using hi_ntop i hdi with bi hbi
      rw [divisor_apply him.meromorphicOn (mem_univ z), ← hbi, WithTop.untop₀_coe]
      change meromorphicOrderAt ((iteratedDeriv i.val f) ^ d i) z = _
      rw [meromorphicOrderAt_pow (him z), ← hbi]; norm_cast
  lift meromorphicOrderAt (P.coeff d) z to ℤ using hc_ntop with c hc
  have hm_prod : Meromorphic (fun w ↦ ∏ i : Fin (k + 1), iteratedDeriv i.val f w ^ d i) :=
    fun w ↦ MeromorphicAt.fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i.val w).pow (d i)
  rw [divisor_apply (meromorphic_monomialTerm hf hcoeff).meromorphicOn (mem_univ z),
    divisor_apply hcoeff.meromorphicOn (mem_univ z), ← hc, WithTop.untop₀_coe,
    show monoTerm P f d = (P.coeff d) * fun w ↦
      ∏ i : Fin (k + 1), iteratedDeriv i.val f w ^ d i from rfl,
    meromorphicOrderAt_mul (hcoeff z) (hm_prod z), ← hc,
    meromorphicOrderAt_fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i.val).pow z]
  simp_rw [hpow_ord]; norm_cast

private lemma neg_divisor_monomialTerm_lt {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (d : Fin (k + 1) →₀ ℕ)
    (hcoeff : Meromorphic (P.coeff d)) (ht_nz : ¬ (monoTerm P f d =ᶠ[codiscrete ℂ] 0))
    {z : ℂ} (hne : ∀ j : ℕ, j < k + 1 → divisor f univ z ≠ (j : ℤ)) :
    -divisor (monoTerm P f d) univ z = -divisor (P.coeff d) univ z -
      divisor f univ z * (monomialDeg d : ℤ) + ((monomialWeight d : ℤ) - monomialDeg d) := by
  lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with a ha
  have ha_eq : divisor f univ z = a := by
    rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← ha, WithTop.untop₀_coe]
  have hi_eq : ∀ i : Fin (k + 1),
      divisor (iteratedDeriv i.val f) univ z = a - i.val := fun i ↦ by
    rw [divisor_apply (meromorphic_iteratedDeriv hf.meromorphic i.val).meromorphicOn (mem_univ z),
      meromorphicOrderAt_iteratedDeriv_of_forall_ne ha.symm (m := i.val)
        fun j hj ↦ ha_eq ▸ hne j (hj.trans i.isLt), WithTop.untop₀_coe]
  have hw_sub : (monomialWeight d : ℤ) - monomialDeg d =
      ∑ i : Fin (k + 1), (i.val : ℤ) * (d i : ℤ) := by
    have h1 := monomialWeight_sub_monomialDeg d; zify [monomialDeg_le_monomialWeight d] at h1
    exact h1
  rw [divisor_monomialTerm_eq hf.meromorphic hcoeff ht_nz z, ha_eq, hw_sub, monomialDeg_def]
  push_cast; rw [Finset.mul_sum]; simp_rw [hi_eq]
  have hsum : ∑ i : Fin (k + 1), (d i : ℤ) * (a - (i.val : ℤ)) =
      ∑ i : Fin (k + 1), a * (d i : ℤ) - ∑ i : Fin (k + 1), (i.val : ℤ) * (d i : ℤ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma neg_divisor_monomialTerm_nonneg {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) (d : Fin (k + 1) →₀ ℕ)
    (hcoeff : Meromorphic (P.coeff d)) (ht_nz : ¬ (monoTerm P f d =ᶠ[codiscrete ℂ] 0))
    {z : ℂ} (ha_nn : 0 ≤ divisor f univ z) :
    -divisor (monoTerm P f d) univ z ≤ -divisor (P.coeff d) univ z := by
  have ha_ord : 0 ≤ meromorphicOrderAt f z := by
    lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with n hn
    rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe]
      at ha_nn
    exact_mod_cast ha_nn
  have hsum_nn : 0 ≤ ∑ i : Fin (k + 1), (d i : ℤ) * divisor (iteratedDeriv i.val f) univ z :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (by
      rw [divisor_apply (meromorphic_iteratedDeriv hf.meromorphic i.val).meromorphicOn
        (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr
        (meromorphicOrderAt_iteratedDeriv_nonneg' hf.meromorphic ha_ord i.val))
  rw [divisor_monomialTerm_eq hf.meromorphic hcoeff ht_nz z]; linarith

private lemma neg_divisor_coeff_le_sum {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {d : Fin (k + 1) →₀ ℕ} (hd : d ∈ P.support) (z : ℂ) :
    -divisor (P.coeff d) univ z ≤ (∑ e ∈ P.support, (divisor (P.coeff e) univ)⁻) z :=
  (show -divisor (P.coeff d) univ z ≤ (divisor (P.coeff d) univ)⁻ z by
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]; exact le_max_left _ _).trans
    (by rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
        exact Finset.single_le_sum (fun e _ ↦ negPart_nonneg (divisor (P.coeff e) univ) z) hd)

private lemma negPart_sum_nonneg {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (z : ℂ) :
    0 ≤ (∑ e ∈ P.support, (divisor (P.coeff e) univ)⁻) z := by
  rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  exact Finset.sum_nonneg fun e _ ↦ negPart_nonneg (divisor (P.coeff e) univ) z

private lemma negPart_divisor_evalDiffPoly_div_le {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {f : ℂ → ℂ} (hf : NonConstantMeromorphic f)
    (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (m : ℕ) {z : ℂ} {M : ℤ} (hM : 0 ≤ M)
    (hbd : ∀ d ∈ P.support, ¬ (monoTerm P f d =ᶠ[codiscrete ℂ] 0) →
      -(divisor (monoTerm P f d) univ z - (m : ℤ) * divisor f univ z) ≤ M) :
    (divisor (fun w ↦ evalDiffPoly P f w / f w ^ m) univ)⁻ z ≤ M := by
  rw [show (fun w ↦ evalDiffPoly P f w / f w ^ m) = ∑ d ∈ P.support, fun w ↦
      monoTerm P f d w / f w ^ m by ext w; simp [evalDiffPoly_def, monoTerm, Finset.sum_div]]
  refine negPart_divisor_sum_le P.support (fun d w ↦ monoTerm P f d w / f w ^ m)
    (fun d hd w ↦ ((meromorphic_monomialTerm hf.meromorphic (hcoeff d hd)) w).div
      ((hf.meromorphic w).pow m)) hM fun d hd ↦ ?_
  by_cases hT0 : monoTerm P f d =ᶠ[codiscrete ℂ] 0
  · have hg0 : (fun w ↦ monoTerm P f d w / f w ^ m) =ᶠ[codiscrete ℂ] 0 :=
      hT0.mono fun w hw ↦ by simp [hw]
    simpa [divisor_congr_codiscreteWithin hg0 isOpen_univ,
      show divisor (0 : ℂ → ℂ) univ = 0 by ext w; simp] using hM
  · have hT_m := meromorphic_monomialTerm hf.meromorphic (hcoeff d hd)
    have hT_ntop : ∀ w, meromorphicOrderAt (monoTerm P f d) w ≠ ⊤ := fun w htop ↦
      hT0 (hT_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨w, htop⟩)
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_div_pow_eq hT_m hf.meromorphic hT_ntop hf.meromorphicOrderAt_ne_top m z]
    exact max_le (hbd d hd hT0) hM

private lemma filterDivisor_apply_of_pos {D : Function.locallyFinsupp ℂ ℤ} {P : ℂ → Prop} {z : ℂ}
    (h : P z) : filterDivisor D P z = D z := by
  classical
  rw [filterDivisor_apply]; change (if P z then D z else 0) = D z
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma filterDivisor_apply_of_neg {D : Function.locallyFinsupp ℂ ℤ} {P : ℂ → Prop} {z : ℂ}
    (h : ¬ P z) : filterDivisor D P z = 0 := by
  classical
  rw [filterDivisor_apply]; change (if P z then D z else 0) = 0
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-! ### Section 1: Lemmas 2.4 and 2.5 -/

/-- **Lemma 2.4 (`\label{l2.4}`, `main.tex:186-187`)**, explicit `1 ≤ r` form:
`m(r, P[f] / f^{\ol d(P)}) ≤ (\ol d(P) - \underline d(P)) m(r, 1/f) + S(r, f)`. -/
theorem lemma2_4_ge_one {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        proximity (fun z ↦ evalDiffPoly P f z / f z ^ upperDeg P) ⊤ r ≤
          ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * proximity f 0 r + S r := by
  have hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d) := fun d hd ↦ (hP.2 d hd).1
  refine ⟨diffPolyProxErr P f, isSmallErrorMeas_diffPolyProxErr hf hP, fun r hr ↦ ?_⟩
  rw [← proximity_inv (f := f)]
  refine proximity_le_of_ne_zero hf hP ((meromorphic_evalDiffPoly hcoeff hf.meromorphic).div
      fun w ↦ (hf.meromorphic w).pow (upperDeg P)) hf.meromorphic.inv hr
    (sub_nonneg.mpr (by exact_mod_cast lowerDeg_le_upperDeg P)) fun z hfz ↦ ?_
  have hpl := posLog_norm_le_mul_add_err hfz (upperDeg P) (upperDeg P - lowerDeg P) (f z)⁻¹
    fun d hd ↦ by
      rw [show ‖f z‖ ^ monomialDeg d / ‖f z‖ ^ upperDeg P =
          ‖(f z)⁻¹‖ ^ (upperDeg P - monomialDeg d) by
        have hpow : ‖f z‖ ^ upperDeg P =
            ‖f z‖ ^ monomialDeg d * ‖f z‖ ^ (upperDeg P - monomialDeg d) := by
          rw [← pow_add, Nat.add_sub_of_le (monomialDeg_le_upperDeg hd)]
        rw [hpow, norm_inv, inv_pow]; field_simp [pow_ne_zero _ (norm_ne_zero_iff.mpr hfz)]]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans (pow_le_pow_right₀
        (le_max_left 1 _) (Nat.sub_le_sub_left (lowerDeg_le_monomialDeg hd) (upperDeg P)))
  rwa [Nat.cast_sub (lowerDeg_le_upperDeg P)] at hpl

/-- **Lemma 2.4 (`\label{l2.4}`, `main.tex:186-187`)**:
`m(r, P[f] / f^{\ol d(P)}) ≤ (\ol d(P) - \underline d(P)) m(r, 1/f) + S(r, f)`. -/
theorem lemma2_4 {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ᶠ r in atTop,
        proximity (fun z ↦ evalDiffPoly P f z / f z ^ upperDeg P) ⊤ r ≤
          ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * proximity f 0 r + S r :=
  let ⟨S, hS, hbd⟩ := lemma2_4_ge_one hf hP
  ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ hbd r hr⟩

/-- **Lemma 2.5 (`\label{l2.5}`, `main.tex:188-194`)**, explicit `1 ≤ r` form. -/
theorem lemma2_5_ge_one {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        ValueDistribution.logCounting (fun z ↦ evalDiffPoly P f z / f z ^ upperDeg P) ⊤ r ≤
          ((diffWeight P : ℝ) - (upperDeg P : ℝ)) * truncatedLogCounting f ⊤ r +
          ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * countingGe f 0 (k + 1) r +
          (muWeight P : ℝ) * reducedCountingGe f 0 (k + 1) r +
          (upperDeg P : ℝ) * countingLe f 0 k r + S r := by
  have hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d) := fun d hd ↦ (hP.2 d hd).1
  refine ⟨fun r ↦ ∑ d ∈ P.support, ValueDistribution.logCounting (P.coeff d) ⊤ r,
    IsSmallErrorMeas.sum P.support fun d hd ↦
      (hP.2 d hd).2.2.logCounting_top_of_isSmallErrorMeas_characteristic, fun r hr ↦ ?_⟩
  set D_inf1 := (valDivisor f ⊤).truncate₁
  set D_ge := filterDivisor (valDivisor f 0) (fun z ↦ k + 1 ≤ valMult f 0 z)
  set D_ge1 := D_ge.truncate₁
  set D_le := filterDivisor (valDivisor f 0) (fun z ↦ valMult f 0 z ≤ k)
  set D_c := ∑ d ∈ P.support, (divisor (P.coeff d) univ)⁻
  set D_rhs : Function.locallyFinsupp ℂ ℤ :=
    ((diffWeight P : ℤ) - upperDeg P) • D_inf1 + ((upperDeg P : ℤ) - lowerDeg P) • D_ge +
    (muWeight P : ℤ) • D_ge1 + (upperDeg P : ℤ) • D_le + D_c
  have hD_le :
      (divisor (fun z ↦ evalDiffPoly P f z / f z ^ upperDeg P) univ)⁻ ≤ D_rhs := fun z ↦ by
    have hRhs_nn : 0 ≤ D_rhs z := by
      simp only [D_rhs, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (by have := upperDeg_le_diffWeight P; omega)
          (Function.locallyFinsuppWithin.truncate_nonneg _ zero_le_one (valDivisor_nonneg f ⊤) z))
        (mul_nonneg (by have := lowerDeg_le_upperDeg P; omega) (filterDivisor_nonneg
          (valDivisor_nonneg f 0) _ z))) (mul_nonneg (Int.natCast_nonneg _)
        (Function.locallyFinsuppWithin.truncate_nonneg _ zero_le_one (filterDivisor_nonneg
          (valDivisor_nonneg f 0) _) z))) (mul_nonneg (Int.natCast_nonneg _)
        (filterDivisor_nonneg (valDivisor_nonneg f 0) _ z))) (negPart_sum_nonneg P z)
    refine negPart_divisor_evalDiffPoly_div_le hf hcoeff (upperDeg P) hRhs_nn fun d hd hT0 ↦ ?_
    set a : ℤ := divisor f univ z
    have hinf1 : D_inf1 z = min (max (-a) 0) 1 := by
      rw [Function.locallyFinsuppWithin.truncate_apply, valDivisor_top,
        Function.locallyFinsuppWithin.negPart_apply, negPart_def]
    have hv0 : valDivisor f 0 z = max a 0 := by
      rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def]
    have hvm : (valMult f 0 z : ℤ) = max a 0 := by rw [int_cast_valMult, hv0]
    have hD_rhs_eval : D_rhs z = ((diffWeight P : ℤ) - upperDeg P) * min (max (-a) 0) 1 +
        ((upperDeg P : ℤ) - lowerDeg P) * D_ge z + (muWeight P : ℤ) * min (D_ge z) 1 +
        (upperDeg P : ℤ) * D_le z + D_c z := by
      simp only [D_rhs, D_ge1, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hinf1, Function.locallyFinsuppWithin.truncate_apply]
    have hc_le := neg_divisor_coeff_le_sum hd z
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · have hneg_T := neg_divisor_monomialTerm_lt hf d (hcoeff d hd) hT0 fun j _ ↦ by
        change a ≠ (j : ℤ); omega
      rw [show D_rhs z = ((diffWeight P : ℤ) - upperDeg P) + D_c z by
        rw [hD_rhs_eval, filterDivisor_apply_of_neg (by omega), show D_le z = 0 by
          dsimp only [D_le]; rw [filterDivisor_apply_of_pos (by omega), hv0]; omega,
          show min (max (-a) 0) 1 = 1 by omega, show min (0 : ℤ) 1 = 0 by rfl]; ring]
      linarith [le_mul_of_one_le_left (show (0 : ℤ) ≤ upperDeg P - monomialDeg d from by
        have := monomialDeg_le_upperDeg hd; omega) (by omega : 1 ≤ -a), (by
          exact_mod_cast monomialWeight_le_diffWeight hd : (monomialWeight d : ℤ) ≤ diffWeight P)]
    · rcases lt_or_ge a (k + 1 : ℤ) with ha_le | ha_ge
      · have hneg_T := neg_divisor_monomialTerm_nonneg hf d (hcoeff d hd) hT0 ha_nn
        rw [show D_rhs z = (upperDeg P : ℤ) * a + D_c z by
          rw [hD_rhs_eval, filterDivisor_apply_of_neg (by omega), show D_le z = a by
            dsimp only [D_le]; rw [filterDivisor_apply_of_pos (by omega), hv0]; omega,
            show min (max (-a) 0) 1 = 0 by omega, show min (0 : ℤ) 1 = 0 by rfl]; ring]; linarith
      · have hneg_T := neg_divisor_monomialTerm_lt hf d (hcoeff d hd) hT0 fun j hj ↦ by
          change a ≠ (j : ℤ); omega
        rw [show D_rhs z = ((upperDeg P : ℤ) - lowerDeg P) * a + muWeight P + D_c z by
          rw [hD_rhs_eval, show D_ge z = a by
            dsimp only [D_ge]; rw [filterDivisor_apply_of_pos (by omega), hv0]; omega,
            filterDivisor_apply_of_neg (by omega), show min (max (-a) 0) 1 = 0 by omega,
            show min a 1 = 1 by omega]; ring]
        have h1 := monomialWeight_sub_monomialDeg_le_muWeight hd
        zify [monomialDeg_le_monomialWeight d] at h1
        have hmul := mul_le_mul_of_nonneg_right (by
          have := lowerDeg_le_monomialDeg hd; omega :
          (upperDeg P : ℤ) - monomialDeg d ≤ upperDeg P - lowerDeg P) ha_nn
        rw [mul_comm _ a] at hmul; linarith
  have hcnt := Function.locallyFinsuppWithin.logCounting_le hD_le hr
  rw [← ValueDistribution.logCounting_top] at hcnt; refine hcnt.trans_eq ?_
  simp only [D_rhs, D_c, map_add, map_zsmul, map_sum, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply, zsmul_eq_mul]
  rw [show D_inf1.logCounting r = truncatedLogCounting f ⊤ r by rw [truncatedLogCounting_top]; rfl,
    ← countingGe_def, ← reducedCountingGe_def, ← countingLe_def]
  simp_rw [← ValueDistribution.logCounting_top]; push_cast; rfl

/-- **Lemma 2.5 (`\label{l2.5}`, `main.tex:188-194`)**. -/
theorem lemma2_5 {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ᶠ r in atTop,
        ValueDistribution.logCounting (fun z ↦ evalDiffPoly P f z / f z ^ upperDeg P) ⊤ r ≤
          ((diffWeight P : ℝ) - (upperDeg P : ℝ)) * truncatedLogCounting f ⊤ r +
          ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * countingGe f 0 (k + 1) r +
          (muWeight P : ℝ) * reducedCountingGe f 0 (k + 1) r +
          (upperDeg P : ℝ) * countingLe f 0 k r + S r :=
  let ⟨S, hS, hbd⟩ := lemma2_5_ge_one hf hP
  ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ hbd r hr⟩

/-! ### Section 2: Lemmas 2.6 and 2.7 -/

private lemma proximity_evalDiffPoly_le {k : ℕ} {f : ℂ → ℂ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} (hf : NonConstantMeromorphic f)
    (hP : IsSmallCoeffDiffPoly f P) {r : ℝ} (hr : 1 ≤ r) :
    proximity (evalDiffPoly P f) ⊤ r ≤
      (upperDeg P : ℝ) * proximity f ⊤ r + diffPolyProxErr P f r :=
  proximity_le_of_ne_zero hf hP
    (meromorphic_evalDiffPoly (fun d hd ↦ (hP.2 d hd).1) hf.meromorphic) hf.meromorphic hr
    (Nat.cast_nonneg _) fun z hfz ↦ by
      simpa only [pow_zero, div_one] using posLog_norm_le_mul_add_err hfz 0 (upperDeg P) (f z)
        fun d hd ↦ by simpa only [pow_zero, div_one] using (pow_le_pow_left₀ (norm_nonneg _)
          (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left 1 _)
            (monomialDeg_le_upperDeg hd))

private lemma logCounting_evalDiffPoly_le {k : ℕ} {f : ℂ → ℂ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} (hf : NonConstantMeromorphic f)
    (hP : IsSmallCoeffDiffPoly f P) {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.logCounting (evalDiffPoly P f) ⊤ r ≤
      (diffWeight P : ℝ) * ValueDistribution.logCounting f ⊤ r +
        ∑ d ∈ P.support, ValueDistribution.logCounting (P.coeff d) ⊤ r := by
  have hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d) := fun d hd ↦ (hP.2 d hd).1
  set D_c := ∑ d ∈ P.support, (divisor (P.coeff d) univ)⁻
  set D_rhs : Function.locallyFinsupp ℂ ℤ := (diffWeight P : ℤ) • (divisor f univ)⁻ + D_c
  have hD_le : (divisor (evalDiffPoly P f) univ)⁻ ≤ D_rhs := fun z ↦ by
    have hRhs_nn : 0 ≤ D_rhs z := by
      simp only [D_rhs, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (negPart_nonneg (divisor f univ) z))
        (negPart_sum_nonneg P z)
    rw [show evalDiffPoly P f = fun w ↦ evalDiffPoly P f w / f w ^ 0 by ext w; simp]
    refine negPart_divisor_evalDiffPoly_div_le hf hcoeff 0 hRhs_nn fun d hd hT0 ↦ ?_
    set a : ℤ := divisor f univ z
    have hinf : (divisor f univ)⁻ z = max (-a) 0 := by
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]
    have hD_rhs_eval : D_rhs z = (diffWeight P : ℤ) * max (-a) 0 + D_c z := by
      simp only [D_rhs, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinf]
    have hc_le := neg_divisor_coeff_le_sum hd z; simp only [Nat.cast_zero, zero_mul, sub_zero]
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · have hneg_T := neg_divisor_monomialTerm_lt hf d (hcoeff d hd) hT0 fun j _ ↦ by
        change a ≠ (j : ℤ); omega
      rw [hD_rhs_eval, show max (-a) 0 = -a by omega]
      linarith [le_mul_of_one_le_left (show (0 : ℤ) ≤ monomialWeight d - monomialDeg d from by
        have := monomialDeg_le_monomialWeight d; omega) (by omega : 1 ≤ -a),
        mul_le_mul_of_nonneg_left (by exact_mod_cast monomialWeight_le_diffWeight hd :
          (monomialWeight d : ℤ) ≤ diffWeight P) (by omega : 0 ≤ -a)]
    · have hneg_T := neg_divisor_monomialTerm_nonneg hf d (hcoeff d hd) hT0 ha_nn
      rw [hD_rhs_eval, show max (-a) 0 = 0 by omega]; linarith
  have hcnt := Function.locallyFinsuppWithin.logCounting_le hD_le hr
  rw [← ValueDistribution.logCounting_top] at hcnt; refine hcnt.trans_eq ?_
  simp only [D_rhs, D_c, map_add, map_zsmul, map_sum, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply, zsmul_eq_mul]
  simp_rw [← ValueDistribution.logCounting_top]; push_cast; rfl

/-- **Lemma 2.6 (`\label{l2.6}`, `main.tex:195`)**, explicit `1 ≤ r` form:
`T(r, P[f]) ≤ \Gamma_P T(r, f) + S(r, f)`. -/
theorem lemma2_6_ge_one {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        characteristic (evalDiffPoly P f) ⊤ r ≤
          (diffWeight P : ℝ) * characteristic f ⊤ r + S r := by
  refine ⟨fun r ↦ diffPolyProxErr P f r +
      ∑ d ∈ P.support, ValueDistribution.logCounting (P.coeff d) ⊤ r,
    (isSmallErrorMeas_diffPolyProxErr hf hP).add (IsSmallErrorMeas.sum P.support fun d hd ↦
      (hP.2 d hd).2.2.logCounting_top_of_isSmallErrorMeas_characteristic), fun r hr ↦ ?_⟩
  have hm_mul := mul_le_mul_of_nonneg_right
    (by exact_mod_cast upperDeg_le_diffWeight P : (upperDeg P : ℝ) ≤ diffWeight P)
    (proximity_nonneg (f := f) (a := ⊤) r)
  change proximity (evalDiffPoly P f) ⊤ r + ValueDistribution.logCounting (evalDiffPoly P f) ⊤ r ≤
    (diffWeight P : ℝ) * (proximity f ⊤ r + ValueDistribution.logCounting f ⊤ r) + _
  linarith [proximity_evalDiffPoly_le hf hP hr, logCounting_evalDiffPoly_le hf hP hr]

/-- **Lemma 2.6 (`\label{l2.6}`, `main.tex:195`)**:
`T(r, P[f]) ≤ \Gamma_P T(r, f) + S(r, f)`. -/
theorem lemma2_6 {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ᶠ r in atTop,
        characteristic (evalDiffPoly P f) ⊤ r ≤
          (diffWeight P : ℝ) * characteristic f ⊤ r + S r :=
  let ⟨S, hS, hbd⟩ := lemma2_6_ge_one hf hP
  ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ hbd r hr⟩

/-- **Lemma 2.7 (`\label{l2.7}`, `main.tex:196-197`)**:
any quantity `S(r, P[f])` is `S(r, f)`. -/
theorem lemma2_7 {k : ℕ} {f : ℂ → ℂ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P)
    {S : ℝ → ℝ} (hS : IsSmallErrorMeas (evalDiffPoly P f) S) : IsSmallErrorMeas f S := by
  obtain ⟨E₀, hE₀sub, hE₀, hbd₀⟩ := hS
  obtain ⟨S₀, hS₀, hlem⟩ := lemma2_6_ge_one hf hP
  obtain ⟨E₁, hE₁sub, hE₁, hbd₁⟩ := hS₀
  refine ⟨E₀ ∪ E₁, union_subset hE₀sub hE₁sub, measure_union_lt_top hE₀ hE₁, fun ε hε ↦ ?_⟩
  have hden_pos : 0 < (diffWeight P : ℝ) + 1 := by positivity
  have hδ_pos : 0 < ε / ((diffWeight P : ℝ) + 1) := div_pos hε hden_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd₀ _ hδ_pos, hbd₁ 1 zero_lt_one]
    with r hr1 hr0 hr1' hrE
  have hS₀_le : S₀ r ≤ 1 * characteristic f ⊤ r := (abs_le.mp (hr1' fun h ↦ hrE (Or.inr h))).2
  have hT_le : characteristic (evalDiffPoly P f) ⊤ r ≤
      ((diffWeight P : ℝ) + 1) * characteristic f ⊤ r := by have := hlem r hr1; linarith
  exact ((hr0 fun h ↦ hrE (Or.inl h)).trans
    (mul_le_mul_of_nonneg_left hT_le hδ_pos.le)).trans_eq (by field_simp [hden_pos.ne'])

/-! ### Section 3: Lower-Degree Proximity Bound and Repaired Lemma 2.8 -/

/-- Lower-degree proximity lower bound (`main.tex:199-203`):
`\underline d(Q) m(r, 1/f) ≤ m(r, 1/Q[f]) + S(r, f)` whenever `Q[f] ≢ 0`. -/
theorem lowerDeg_proximity_inv_le {k : ℕ} {f : ℂ → ℂ}
    {Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} (hf : NonConstantMeromorphic f)
    (hQ : IsSmallCoeffDiffPoly f Q) (hQ_nz : ¬ (evalDiffPoly Q f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        (lowerDeg Q : ℝ) * proximity f 0 r ≤ proximity (evalDiffPoly Q f) 0 r + S r := by
  have hcoeff : ∀ d ∈ Q.support, Meromorphic (Q.coeff d) := fun d hd ↦ (hQ.2 d hd).1
  have hm_Q : Meromorphic (evalDiffPoly Q f) := meromorphic_evalDiffPoly hcoeff hf.meromorphic
  have hQ_ntop : ∀ z : ℂ, meromorphicOrderAt (evalDiffPoly Q f) z ≠ ⊤ := fun z htop ↦
    hQ_nz (hm_Q.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  refine ⟨diffPolyProxErr Q f, isSmallErrorMeas_diffPolyProxErr hf hQ, fun r hr ↦ ?_⟩
  set lhsFn : ℂ → ℝ := fun z ↦
    if f z = 0 ∨ evalDiffPoly Q f z = 0 then 0 else (lowerDeg Q : ℝ) * log⁺ ‖(f z)⁻¹‖
  have hcod : lhsFn =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)]
      fun z ↦ (lowerDeg Q : ℝ) * log⁺ ‖(f z)⁻¹‖ := by
    filter_upwards [hf.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        (U := sphere (0 : ℂ) |r|) fun x _ ↦ hf.meromorphicOrderAt_ne_top x,
      hm_Q.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        (U := sphere (0 : ℂ) |r|) fun x _ ↦ hQ_ntop x] with z hfz hQz
    simp [lhsFn, hfz, hQz]
  have hpw : ∀ z : ℂ, lhsFn z ≤
      (1 : ℝ) * log⁺ ‖(evalDiffPoly Q f z)⁻¹‖ + diffPolyProxIntegrand Q f z := fun z ↦ by
    dsimp only [lhsFn]
    have hrhs_nn : 0 ≤ (1 : ℝ) * log⁺ ‖(evalDiffPoly Q f z)⁻¹‖ + diffPolyProxIntegrand Q f z :=
      add_nonneg (mul_nonneg zero_le_one posLog_nonneg) (diffPolyProxIntegrand_nonneg hQ.1 f z)
    by_cases hzero : f z = 0 ∨ evalDiffPoly Q f z = 0
    · simpa [hzero] using hrhs_nn
    · push Not at hzero; rcases hzero with ⟨hfz, hQz⟩
      rw [ite_eq_right (by simp [hfz, hQz])]
      by_cases hnorm : 1 < ‖f z‖
      · rw [show log⁺ ‖(f z)⁻¹‖ = 0 from (posLog_eq_zero_iff _).mpr (by
          rw [abs_of_nonneg (norm_nonneg _), norm_inv]; exact inv_le_one_of_one_le₀ hnorm.le),
          mul_zero]; exact hrhs_nn
      · have hM_bd : ∀ d ∈ Q.support, ‖f z‖ ^ monomialDeg d / ‖f z‖ ^ lowerDeg Q ≤ 1 := by
          intro d hd
          rw [show ‖f z‖ ^ monomialDeg d / ‖f z‖ ^ lowerDeg Q =
              ‖f z‖ ^ (monomialDeg d - lowerDeg Q) by
            have : ‖f z‖ ^ monomialDeg d =
                ‖f z‖ ^ lowerDeg Q * ‖f z‖ ^ (monomialDeg d - lowerDeg Q) := by
              rw [← pow_add, Nat.add_sub_of_le (lowerDeg_le_monomialDeg hd)]
            rw [this, mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hfz))]]
          exact pow_le_one₀ (norm_nonneg _) (le_of_not_gt hnorm)
        have hnorm_tot : ‖(f z)⁻¹‖ ^ lowerDeg Q ≤ (∑ d ∈ Q.support, ‖Q.coeff d z‖ *
            ∏ i : Fin (k + 1), ‖iteratedDeriv i.val f z / f z‖ ^ d i) *
              ‖(evalDiffPoly Q f z)⁻¹‖ := by
          rw [← norm_pow, show (f z)⁻¹ ^ lowerDeg Q =
              (evalDiffPoly Q f z / f z ^ lowerDeg Q) * (evalDiffPoly Q f z)⁻¹ by
            rw [inv_pow]; field_simp [pow_ne_zero _ hfz, hQz], norm_mul]
          exact mul_le_mul_of_nonneg_right (by
            simpa using norm_evalDiffPoly_div_pow_le Q hfz (lowerDeg Q) hM_bd) (norm_nonneg _)
        have hpl := (posLog_le_posLog (by
            linarith [pow_nonneg (norm_nonneg (f z)⁻¹) (lowerDeg Q)]) hnorm_tot).trans posLog_mul
        rw [posLog_pow] at hpl; linarith [posLog_sum_monomial_div_le Q f z]
  have havg := circleAverage_mono ((circleIntegrable_congr_codiscreteWithin hcod).mpr
      (circleIntegrable_const_mul (lowerDeg Q : ℝ)
        hf.meromorphic.inv.meromorphicOn.circleIntegrable_posLog_norm))
    (circleIntegrable_mul_posLog_add_err hf.meromorphic hm_Q.inv hcoeff 1 r) fun z _ ↦ hpw z
  rw [circleAverage_congr_codiscreteWithin hcod (by linarith),
    circleAverage_mul_posLog_add_err hf.meromorphic hm_Q.inv hcoeff 1 r] at havg
  have hlhs_eq : circleAverage (fun z ↦ (lowerDeg Q : ℝ) * log⁺ ‖(f z)⁻¹‖) 0 r =
      (lowerDeg Q : ℝ) * proximity f 0 r := by
    have h1 := circleAverage_fun_smul (a := (lowerDeg Q : ℝ)) (c := 0) (R := r)
      (f := fun z ↦ log⁺ ‖(f z)⁻¹‖)
    simp only [smul_eq_mul] at h1; rw [h1, ← proximity_inv (f := f), proximity_top]; rfl
  linarith [havg, hlhs_eq, (by rw [proximity_inv] :
    proximity (evalDiffPoly Q f)⁻¹ ⊤ r = proximity (evalDiffPoly Q f) 0 r)]

/-- **Repaired Lemma 2.8 (`\label{l2.8}`, `main.tex:198-204`)**, explicit `1 ≤ r` form. -/
theorem lemma2_8_repaired_ge_one {k : ℕ} {f : ℂ → ℂ}
    {P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P)
    (hQ : IsSmallCoeffDiffPoly f Q) (hQ_nz : ¬ (evalDiffPoly Q f =ᶠ[codiscrete ℂ] 0))
    (hQ_deg : 0 < lowerDeg Q) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ r : ℝ, 1 ≤ r →
        ValueDistribution.logCounting (evalDiffPoly P f) 0 r ≤
          ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) / (lowerDeg Q : ℝ) *
              proximity (evalDiffPoly Q f) 0 r +
            ((diffWeight P : ℝ) - (upperDeg P : ℝ)) * truncatedLogCounting f ⊤ r +
            ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * countingGe f 0 (k + 1) r +
            (muWeight P : ℝ) * reducedCountingGe f 0 (k + 1) r +
            (upperDeg P : ℝ) * countingLe f 0 k r +
            (upperDeg P : ℝ) * ValueDistribution.logCounting f 0 r + S r := by
  by_cases hP0 : evalDiffPoly P f =ᶠ[codiscrete ℂ] 0
  · refine ⟨fun _ ↦ 0, IsSmallErrorMeas.zero f, fun r hr ↦ ?_⟩
    rw [logCounting_congr_codiscrete hP0, logCounting_const_zero, Pi.zero_apply, add_zero]
    have hdeg : (0 : ℝ) ≤ upperDeg P - lowerDeg P :=
      sub_nonneg.mpr (by exact_mod_cast lowerDeg_le_upperDeg P)
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (div_nonneg hdeg (Nat.cast_nonneg _)) (proximity_nonneg r)) (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast upperDeg_le_diffWeight P)) (truncatedLogCounting_nonneg
      hr))) (mul_nonneg hdeg (countingGe_nonneg f 0 (k + 1) hr))) (mul_nonneg (Nat.cast_nonneg _)
      (reducedCountingGe_nonneg f 0 (k + 1) hr))) (mul_nonneg (Nat.cast_nonneg _)
      (countingLe_nonneg f 0 k hr))) (mul_nonneg (Nat.cast_nonneg _) (logCounting_nonneg hr))
  · have hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d) := fun d hd ↦ (hP.2 d hd).1
    have hm_P : Meromorphic (evalDiffPoly P f) := meromorphic_evalDiffPoly hcoeff hf.meromorphic
    have hP_ntop : ∀ z : ℂ, meromorphicOrderAt (evalDiffPoly P f) z ≠ ⊤ := fun z htop ↦
      hP0 (hm_P.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
    set g : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / f z ^ upperDeg P
    have hm_g : Meromorphic g := hm_P.div fun w ↦ (hf.meromorphic w).pow (upperDeg P)
    set C : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
    obtain ⟨S₁, hS₁, hlem4⟩ := lemma2_4_ge_one hf hP
    obtain ⟨S₂, hS₂, hlemQ⟩ := lowerDeg_proximity_inv_le hf hQ hQ_nz
    obtain ⟨S₃, hS₃, hlem5⟩ := lemma2_5_ge_one hf hP
    set c : ℝ := ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) / (lowerDeg Q : ℝ)
    refine ⟨fun r ↦ c * S₂ r + S₁ r + S₃ r + C, (((hS₂.const_mul c).add hS₁).add hS₃).add
      (IsSmallErrorMeas.of_nonConstantMeromorphic_const hf C), fun r hr ↦ ?_⟩
    have hN_split : ValueDistribution.logCounting (evalDiffPoly P f) 0 r ≤
        ValueDistribution.logCounting g 0 r +
          (upperDeg P : ℝ) * ValueDistribution.logCounting f 0 r := by
      have hdiv_le : (divisor (evalDiffPoly P f) univ)⁺ ≤
          (divisor g univ)⁺ + (upperDeg P : ℤ) • (divisor f univ)⁺ := fun z ↦ by
        have hdiv_g := divisor_div_pow_eq hm_P hf.meromorphic hP_ntop hf.meromorphicOrderAt_ne_top
          (upperDeg P) z
        simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_zsmul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, posPart_def]
        change max (divisor (evalDiffPoly P f) univ z) 0 ≤
          max (divisor g univ z) 0 + (upperDeg P : ℤ) * max (divisor f univ z) 0
        have hf_mul := mul_le_mul_of_nonneg_left (le_max_left (divisor f univ z) 0)
          (Int.natCast_nonneg (upperDeg P))
        exact max_le (by linarith [le_max_left (divisor g univ z) 0])
          (add_nonneg (le_max_right _ _) (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _)))
      have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
      simp only [map_add, map_zsmul, Pi.add_apply, zsmul_eq_mul,
        ← ValueDistribution.logCounting_zero] at hcnt; push_cast at hcnt; exact hcnt
    have hFMT : ValueDistribution.logCounting g 0 r ≤
        proximity g ⊤ r + ValueDistribution.logCounting g ⊤ r + C := by
      have h1 : ValueDistribution.logCounting g 0 r ≤ characteristic g⁻¹ ⊤ r := by
        rw [← logCounting_inv]; exact le_add_of_nonneg_left (proximity_nonneg r)
      have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hm_g (R := r))).1
      have hchar : characteristic g ⊤ r =
          proximity g ⊤ r + ValueDistribution.logCounting g ⊤ r := rfl
      dsimp only [C]; linarith
    have hQ_bd : ((upperDeg P : ℝ) - lowerDeg P) * proximity f 0 r ≤
        c * proximity (evalDiffPoly Q f) 0 r + c * S₂ r := by
      have hlow : (0 : ℝ) < lowerDeg Q := by exact_mod_cast hQ_deg
      have hdiv := div_le_div_of_nonneg_right (hlemQ r hr) hlow.le
      rw [mul_comm (lowerDeg Q : ℝ) _, mul_div_cancel_right₀ _ hlow.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ upperDeg P - lowerDeg P from
        sub_nonneg.mpr (by exact_mod_cast lowerDeg_le_upperDeg P))
      rw [show ((upperDeg P : ℝ) - lowerDeg P) * ((proximity (evalDiffPoly Q f) 0 r + S₂ r) /
          lowerDeg Q) = c * proximity (evalDiffPoly Q f) 0 r + c * S₂ r by
        dsimp only [c]; ring] at hmul; exact hmul
    have h4 := hlem4 r hr; have h5 := hlem5 r hr; dsimp only [c] at hQ_bd ⊢; linarith

/-- **Repaired Lemma 2.8 (`\label{l2.8}`, `main.tex:198-204`)**. -/
theorem lemma2_8_repaired {k : ℕ} {f : ℂ → ℂ}
    {P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hf : NonConstantMeromorphic f) (hP : IsSmallCoeffDiffPoly f P)
    (hQ : IsSmallCoeffDiffPoly f Q) (hQ_nz : ¬ (evalDiffPoly Q f =ᶠ[codiscrete ℂ] 0))
    (hQ_deg : 0 < lowerDeg Q) :
    ∃ S : ℝ → ℝ, IsSmallErrorMeas f S ∧
      ∀ᶠ r in atTop,
        ValueDistribution.logCounting (evalDiffPoly P f) 0 r ≤
          ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) / (lowerDeg Q : ℝ) *
              proximity (evalDiffPoly Q f) 0 r +
            ((diffWeight P : ℝ) - (upperDeg P : ℝ)) * truncatedLogCounting f ⊤ r +
            ((upperDeg P : ℝ) - (lowerDeg P : ℝ)) * countingGe f 0 (k + 1) r +
            (muWeight P : ℝ) * reducedCountingGe f 0 (k + 1) r +
            (upperDeg P : ℝ) * countingLe f 0 k r +
            (upperDeg P : ℝ) * ValueDistribution.logCounting f 0 r + S r :=
  let ⟨S, hS, hbd⟩ := lemma2_8_repaired_ge_one hf hP hQ hQ_nz hQ_deg
  ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ hbd r hr⟩

end Papers.arxiv_1608_02543
