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

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers
import Papers.arxiv_1608_02543.SpecialFuncHelpers

/-!
# Examples 1.9–1.12: Homogeneous and Non-Homogeneous Trigonometric Examples

Formalizes Examples 1.9, 1.10 (both literal disproof and repaired statement), 1.11, and 1.12 from
Section 1 of Banerjee and Chakraborty, *On the Generalizations Of Br\"{u}ck Conjecture*
(`arXiv:1608.02543`).

## Main declarations

* `ex1_9`: `f = sin z`, homogeneous `P[f] = -exp (-2 i z)`, `Q[f] = -exp (2 i z)` sharing `1` CM.
* `ex1_10_disproof`: explicit disproof of literal Example 1.10 (`Q[f] = -i sin (2 z)` at `z₀ = 0`).
* `ex1_10_repaired`: repaired Example 1.10 with `Q[f] = (f')^2 - 2 i f f' - f^2 = exp (-2 i z)`.
* `ex1_11`: `f = cos z`, non-homogeneous `P[f] = exp (3 i z)`, `Q[f] = exp (-3 i z)` sharing
  `1` CM, with the corrected ratio `(Q[f] - 1) / (P[f] - 1) = -exp (-3 i z)`.
* `ex1_12`: `f = cos z`, non-homogeneous `P[f] = exp (i z) + 2`, `Q[f] = -exp (-i z)` sharing
  `1` CM.

## Source correspondence

* `main.tex`, Section 1 (lines 152–157).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Private Trigonometric, Exponential, and Monomial Helpers -/

private lemma id1_sin (z : ℂ) : iteratedDeriv 1 Complex.sin z = Complex.cos z := by
  rw [iteratedDeriv_one, Complex.deriv_sin]
private lemma id2_sin (z : ℂ) : iteratedDeriv 2 Complex.sin z = -Complex.sin z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_sin, Complex.deriv_cos]
private lemma id3_sin (z : ℂ) : iteratedDeriv 3 Complex.sin z = -Complex.cos z := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 Complex.sin = fun w ↦ -Complex.sin w from
    funext id2_sin]; exact (Complex.hasDerivAt_sin z).neg.deriv
private lemma id1_cos (z : ℂ) : iteratedDeriv 1 Complex.cos z = -Complex.sin z := by
  rw [iteratedDeriv_one, Complex.deriv_cos]
private lemma id2_cos (z : ℂ) : iteratedDeriv 2 Complex.cos z = -Complex.cos z := by
  rw [iteratedDeriv_succ, show iteratedDeriv 1 Complex.cos = fun w ↦ -Complex.sin w from
    funext id1_cos]; exact (Complex.hasDerivAt_sin z).neg.deriv
private lemma id3_cos (z : ℂ) : iteratedDeriv 3 Complex.cos z = Complex.sin z := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 Complex.cos = fun w ↦ -Complex.cos w from
    funext id2_cos]; exact ((Complex.hasDerivAt_cos z).neg.congr_deriv (by ring)).deriv

private lemma ici_one_inf : HasInfiniteLinearMeasure (Set.Ici (1 : ℝ)) :=
  ⟨fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx, by rw [Real.volume_Ici]⟩

private lemma an_cexp (c a : ℂ) : AnalyticOnNhd ℂ (fun z : ℂ ↦ c * Complex.exp (a * z)) univ :=
  ((differentiable_const c).mul (Complex.differentiable_exp.comp
    ((differentiable_const a).mul differentiable_id))).differentiableOn.analyticOnNhd isOpen_univ

private lemma an_add_cexp (A c a : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ A + c * Complex.exp (a * z)) univ :=
  analyticOnNhd_const.add (an_cexp c a)

private lemma exp_mul_add_neg (u v : ℂ) (h : u + v = 0) : Complex.exp u * Complex.exp v = 1 := by
  rw [← Complex.exp_add, h, Complex.exp_zero]

private lemma exp_linear_pair_props {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f univ)
    (Pfn Qfn ufn : ℂ → ℂ) {A c u₀ v₀ : ℂ} {a b d : ℝ}
    (hP : Pfn = fun z ↦ A + c * Complex.exp ((a : ℂ) * Complex.I * z))
    (hQ : Qfn = fun z ↦ u₀ * Complex.exp ((b : ℂ) * Complex.I * z))
    (hU : ufn = fun z ↦ v₀ * Complex.exp ((d : ℂ) * Complex.I * z))
    (hc : c ≠ 0) (ha : a ≠ 0) (hu : u₀ = 1 ∨ u₀ = -1) (hb : b ≠ 0) (hv : v₀ ≠ 0)
    (hunit : ∀ z : ℂ, Qfn z - 1 = ufn z * (Pfn z - 1)) {z₀ : ℂ} (hz₀ : Pfn z₀ - 1 ≠ 0) :
    ShareValueCM (1 : ℂ) Pfn Qfn ∧ (fun z ↦ (Qfn z - 1) / (Pfn z - 1)) =ᶠ[codiscrete ℂ] ufn ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qfn 0 r +
        2 * truncatedLogCounting Qfn 0 r +
        truncatedLogCounting (deriv (fun z ↦ Pfn z / (1 : ℂ))) 0 r +
        reducedCountingNeVal (deriv (fun z ↦ Pfn z / (1 : ℂ)))
          (fun z ↦ Pfn z / (1 : ℂ)) 0 0 r <
        (1 / 2 : ℝ) * characteristic Qfn ⊤ r + (0 : ℝ)) := by
  have hP_an : AnalyticOnNhd ℂ Pfn univ := by
    rw [hP]; exact (an_add_cexp A c ((a : ℂ) * Complex.I)).congr isOpen_univ fun _ _ ↦ by ring_nf
  have hQ_an : AnalyticOnNhd ℂ Qfn univ := by
    rw [hQ]; exact (an_cexp u₀ ((b : ℂ) * Complex.I)).congr isOpen_univ fun _ _ ↦ by ring_nf
  have hU_an : AnalyticOnNhd ℂ ufn univ := by
    rw [hU]; exact (an_cexp v₀ ((d : ℂ) * Complex.I)).congr isOpen_univ fun _ _ ↦ by ring_nf
  have hP1_ne : ∀ᶠ z : ℂ in codiscrete ℂ, Pfn z - 1 ≠ 0 := by
    refine codiscrete_ne_zero_of_ne_top (meromorphic_of_analyticOnNhd
      (hP_an.sub (analyticOnNhd_const (v := (1 : ℂ))))) (z := z₀) ?_
    have han : AnalyticAt ℂ (fun z ↦ Pfn z - 1) z₀ := (hP_an z₀ (mem_univ z₀)).sub analyticAt_const
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hz₀]; simp
  have hdP : deriv (fun z ↦ Pfn z / (1 : ℂ)) =
      fun z ↦ c * ((a : ℂ) * Complex.I) * Complex.exp (((a : ℂ) * Complex.I) * z) := by
    rw [show (fun z ↦ Pfn z / (1 : ℂ)) = Pfn from funext fun _ ↦ div_one _, hP]; ext z
    have hexp := (Complex.hasDerivAt_exp _).comp z
      (by simpa using (hasDerivAt_id z).const_mul ((a : ℂ) * Complex.I))
    exact (((hasDerivAt_const z A).add (hexp.const_mul c)).congr_deriv (by ring)).deriv
  have hQ_char : ∀ r ∈ Set.Ici (1 : ℝ), 0 < characteristic Qfn ⊤ r := fun r hr ↦ by
    have hchar_eq : characteristic Qfn ⊤ r = |b| * r / Real.pi := by
      rw [hQ]; rcases hu with rfl | rfl
      · simpa using characteristic_cexp_mul_I_top b (zero_le_one.trans hr)
      · rw [show (fun z : ℂ ↦ (-1 : ℂ) * Complex.exp ((b : ℂ) * Complex.I * z)) =
            -(fun z : ℂ ↦ Complex.exp ((b : ℂ) * Complex.I * z)) from by ext z; simp,
          characteristic_neg_top, characteristic_cexp_mul_I_top b (zero_le_one.trans hr)]
    rw [hchar_eq]; exact div_pos (mul_pos (abs_pos.mpr hb) (zero_lt_one.trans_le hr)) Real.pi_pos
  refine ⟨shareValueCM_of_mul_unit (meromorphic_of_analyticOnNhd hP_an)
      (meromorphic_of_analyticOnNhd hQ_an) hU_an
      (fun z ↦ by rw [hU]; exact mul_ne_zero hv (Complex.exp_ne_zero _)) hunit,
    (by filter_upwards [hP1_ne] with z hz; rw [hunit z, mul_div_cancel_right₀ _ hz]),
    ineq_1_9_of_zero_lhs hf_an hQ_an ?_
      (by rw [hdP]; exact an_cexp (c * ((a : ℂ) * Complex.I)) ((a : ℂ) * Complex.I)) ?_ hQ_char⟩
  · intro z; rw [hQ]; rcases hu with rfl | rfl <;> simp [Complex.exp_ne_zero]
  · intro z; rw [hdP]; exact mul_ne_zero (mul_ne_zero hc
      (mul_ne_zero (by exact_mod_cast ha) Complex.I_ne_zero)) (Complex.exp_ne_zero _)

private lemma mc_add {k : ℕ} (p q : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial.map constPolyHom (p + q) = MvPolynomial.map constPolyHom p +
      MvPolynomial.map constPolyHom q := map_add _ p q
private lemma mc_sub {k : ℕ} (p q : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial.map constPolyHom (p - q) = MvPolynomial.map constPolyHom p -
      MvPolynomial.map constPolyHom q := map_sub _ p q
private lemma mc_neg {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial.map constPolyHom (-p) = -MvPolynomial.map constPolyHom p := map_neg _ p
private lemma mc_mul {k : ℕ} (p q : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial.map constPolyHom (p * q) = MvPolynomial.map constPolyHom p *
      MvPolynomial.map constPolyHom q := map_mul _ p q
private lemma mc_pow {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℂ) (n : ℕ) :
    MvPolynomial.map constPolyHom (p ^ n) = MvPolynomial.map constPolyHom p ^ n := map_pow _ p n
private lemma mc_C {k : ℕ} (c : ℂ) : MvPolynomial.map constPolyHom
    (MvPolynomial.C c : MvPolynomial (Fin (k + 1)) ℂ) = MvPolynomial.C (fun _ ↦ c) := by
  rw [MvPolynomial.map_C]; rfl
private lemma mc_X {k : ℕ} (i : Fin (k + 1)) : MvPolynomial.map constPolyHom
    (MvPolynomial.X i : MvPolynomial (Fin (k + 1)) ℂ) = MvPolynomial.X i := MvPolynomial.map_X _ _

private lemma isSmall_of_map {k : ℕ} {f : ℂ → ℂ} (hf : NonConstantMeromorphic f)
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (P₀ : MvPolynomial (Fin (k + 1)) ℂ)
    {z₀ : ℂ} (hz₀ : evalDiffPoly P f z₀ ≠ 0) (h : P = MvPolynomial.map constPolyHom P₀ := by
      simp only [mc_add, mc_sub, mc_neg, mc_mul, mc_pow, mc_C, mc_X]; rfl) :
    IsSmallCoeffDiffPoly f P := by
  rw [h]; exact isSmallCoeffDiffPoly_of_map_const hf fun h0 ↦ hz₀ (by rw [h, h0, evalDiffPoly_zero])

private lemma neg_const_fn (c : ℂ) : -(fun _ : ℂ ↦ c) = fun _ ↦ -c := rfl
private lemma monomial_smul_single {k : ℕ} (i : Fin (k + 1)) (n : ℕ) :
    n • Finsupp.single i 1 = Finsupp.single i n := by ext j; simp [Finsupp.single_apply]
private lemma neg_monomial_eq {k : ℕ} (d : Fin (k + 1) →₀ ℕ) (c : ℂ → ℂ) :
    -MvPolynomial.monomial d c = MvPolynomial.monomial d (-c) :=
  (map_neg (MvPolynomial.monomial d) c).symm
private lemma mem_support_of_coeff0 {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {d : Fin (k + 1) →₀ ℕ} (h : P.coeff d 0 ≠ 0) : d ∈ P.support :=
  MvPolynomial.mem_support_iff.mpr fun h0 ↦ h (congr_fun h0 0)
private lemma coeff_add0 {k : ℕ} (p q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (d : Fin (k + 1) →₀ ℕ) : (p + q).coeff d 0 = p.coeff d 0 + q.coeff d 0 := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
private lemma coeff_mon0 {k : ℕ} (d e : Fin (k + 1) →₀ ℕ) (c : ℂ → ℂ) :
    (MvPolynomial.monomial d c).coeff e 0 = if d = e then c 0 else 0 := by
  rw [MvPolynomial.coeff_monomial]; split_ifs <;> rfl
private lemma if_fne {k : ℕ} {α : Type*} (d₁ d₂ : Fin (k + 1) →₀ ℕ) (i : Fin (k + 1))
    (x y : α) (h : d₁ i ≠ d₂ i) : (if d₁ = d₂ then x else y) = y :=
  ite_eq_right fun heq ↦ h (congrArg (· i) heq)
private lemma all_deg_add {k a b : ℕ} {p q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    (hp : ∀ d ∈ p.support, a ≤ monomialDeg d ∧ monomialDeg d ≤ b)
    (hq : ∀ d ∈ q.support, a ≤ monomialDeg d ∧ monomialDeg d ≤ b) :
    ∀ d ∈ (p + q).support, a ≤ monomialDeg d ∧ monomialDeg d ≤ b :=
  fun d hd ↦ (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hp d) (hq d)
private lemma adm {k a b : ℕ} {d : Fin (k + 1) →₀ ℕ} {c : ℂ → ℂ}
    (h : a ≤ monomialDeg d ∧ monomialDeg d ≤ b) : ∀ e ∈ (MvPolynomial.monomial d c).support,
    a ≤ monomialDeg e ∧ monomialDeg e ≤ b := fun _ he ↦ by
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]; exact h

private lemma upper_lower_of_deg {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {dlo dhi : Fin (k + 1) →₀ ℕ} (a b : ℕ) (hdlo : dlo ∈ P.support) (hdhi : dhi ∈ P.support)
    (hdeg : ∀ d ∈ P.support, a ≤ monomialDeg d ∧ monomialDeg d ≤ b)
    (hla : monomialDeg dlo ≤ a) (hhb : b ≤ monomialDeg dhi) :
    upperDeg P = b ∧ lowerDeg P = a := by
  refine ⟨le_antisymm (Finset.sup_le fun d hd ↦ (hdeg d hd).2)
    (hhb.trans (monomialDeg_le_upperDeg hdhi)),
    le_antisymm ((lowerDeg_le_monomialDeg hdlo).trans hla) ?_⟩
  rw [lowerDeg_def, dite_eq_left ⟨dlo, hdlo⟩]; exact Finset.le_inf' _ _ fun d hd ↦ (hdeg d hd).1

/-! ### Example 1.9 -/

/-- Formalization of Example 1.9 (`\label{ex1.9}`, `main.tex:154`). -/
theorem ex1_9 :
    let f : ℂ → ℂ := Complex.sin
    let P : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 2 * MvPolynomial.X 3
    let Q : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 3 ^ 2
    let Qf : ℂ → ℂ := evalDiffPoly Q f
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ ¬ EachMonomialHasF Q ∧
      upperDeg P = 2 ∧ lowerDeg P = 2 ∧ lowerDeg Q = 2 ∧
      ¬ (2 * upperDeg P - lowerDeg P < lowerDeg Q) ∧
      evalDiffPoly P f = (fun z ↦ -Complex.exp (-2 * Complex.I * z)) ∧
      Qf = (fun z ↦ -Complex.exp (2 * Complex.I * z)) ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (∀ r : ℝ, 0 ≤ r → characteristic Qf ⊤ r = 2 * r / Real.pi) ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ Complex.exp (2 * Complex.I * z)) ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
        2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
        reducedCountingNeVal (deriv F1) F1 0 0 r < (1 / 2 : ℝ) * characteristic Qf ⊤ r + 0) ∧
      HasInfiniteLinearMeasure (Set.Ici (1 : ℝ)) ∧ IsSmallErrorMeas Qf (fun _ ↦ (0 : ℝ)) ∧
      (∀ z : ℂ, evalDiffPoly P f z ≠ 1 →
        (Qf z - 1) / (evalDiffPoly P f z - 1) = Complex.exp (2 * Complex.I * z)) ∧
      (∀ z : ℂ, evalDiffPoly P f z * Qf z = 1) := by
  intro f P Q Qf F1
  have hP_eval : evalDiffPoly P f = fun z ↦ -Complex.exp (-2 * Complex.I * z) := by
    ext z; simp only [P, f, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, id1_sin, id2_sin, id3_sin]
    rw [show -2 * Complex.I * z = -(2 * z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_two_mul', Complex.sin_two_mul]; ring
  have hQ_eval : Qf = fun z ↦ -Complex.exp (2 * Complex.I * z) := by
    ext z; simp only [Qf, Q, f, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, id1_sin, id3_sin]
    rw [show 2 * Complex.I * z = (2 * z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_two_mul', Complex.sin_two_mul]; ring
  have hP_sc := isSmall_of_map nonConstantMeromorphic_csin P (MvPolynomial.X 2 ^ 2 -
    MvPolynomial.X 1 ^ 2 + MvPolynomial.C (2 * Complex.I) * MvPolynomial.X 2 * MvPolynomial.X 3)
    (z₀ := 0) (by rw [hP_eval]; norm_num)
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_csin Q (MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C (2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 3 ^ 2)
    (z₀ := 0) (by change Qf 0 ≠ 0; rw [hQ_eval]; norm_num)
  let dp1 : Fin 4 →₀ ℕ := Finsupp.single 2 2; let dp2 : Fin 4 →₀ ℕ := Finsupp.single 1 2
  let dp3 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
  have hP_mon : P = MvPolynomial.monomial dp1 1 + MvPolynomial.monomial dp2 (-1) +
      MvPolynomial.monomial dp3 (fun _ ↦ 2 * Complex.I) := by
    simp only [P, dp1, dp2, dp3, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, monomial_smul_single,
      neg_monomial_eq, one_pow, mul_one]
  have hdp1_in : dp1 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp2 dp1 1 _ _ (by simp [dp2, dp1]),
      if_fne dp3 dp1 3 _ _ (by simp [dp3, dp1]), Pi.one_apply, add_zero]; exact one_ne_zero
  obtain ⟨hP_upper, hP_lower⟩ := upper_lower_of_deg 2 2 hdp1_in hdp1_in (by
    rw [hP_mon]; exact all_deg_add (all_deg_add (adm (by simp [dp1])) (adm (by simp [dp2])))
      (adm (by simp [dp3, monomialDeg_add]))) (by simp [dp1]) (by simp [dp1])
  let dq1 : Fin 4 →₀ ℕ := Finsupp.single 0 2
  let dq2 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let dq3 : Fin 4 →₀ ℕ := Finsupp.single 3 2
  have hQ_mon : Q = MvPolynomial.monomial dq1 1 + MvPolynomial.monomial dq2
      (fun _ ↦ -(2 * Complex.I)) + MvPolynomial.monomial dq3 (-1) := by
    simp only [Q, dq1, dq2, dq3, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, monomial_smul_single,
      neg_monomial_eq, one_pow, mul_one, neg_const_fn]
  have hdq3_in : dq3 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dq1 dq3 3 _ _ (by simp [dq1, dq3]),
      if_fne dq2 dq3 3 _ _ (by simp [dq2, dq3]), zero_add, Pi.neg_apply, Pi.one_apply]; norm_num
  obtain ⟨_, hQ_lower⟩ := upper_lower_of_deg 2 2 hdq3_in hdq3_in (by
    rw [hQ_mon]; exact all_deg_add (all_deg_add (adm (by simp [dq1]))
      (adm (by simp [dq2, monomialDeg_add]))) (adm (by simp [dq3]))) (by simp [dq3]) (by simp [dq3])
  have hunit : ∀ z : ℂ, Qf z - 1 = Complex.exp (2 * Complex.I * z) * (evalDiffPoly P f z - 1) :=
    fun z ↦ by
      rw [hP_eval, hQ_eval]
      linear_combination exp_mul_add_neg (2 * Complex.I * z) (-2 * Complex.I * z) (by ring)
  obtain ⟨hshare, hratio, hineq⟩ := exp_linear_pair_props analyticOnNhd_csin
    (evalDiffPoly P f) Qf (fun z ↦ Complex.exp (2 * Complex.I * z)) (A := 0) (c := -1) (u₀ := -1)
    (v₀ := 1) (a := -2) (b := 2) (d := 2) (by rw [hP_eval]; ext z; push_cast; ring)
    (by rw [hQ_eval]; ext z; push_cast; ring) (by ext z; push_cast; ring) (by norm_num)
    (by norm_num) (Or.inr rfl) (by norm_num) one_ne_zero hunit (z₀ := 0) (by rw [hP_eval]; norm_num)
  have hchar : ∀ r : ℝ, 0 ≤ r → characteristic Qf ⊤ r = 2 * r / Real.pi := fun r hr ↦ by
    rw [show Qf = -(fun z : ℂ ↦ Complex.exp ((2 : ℝ) * Complex.I * z)) from by
        rw [hQ_eval]; ext z; push_cast; simp [Pi.neg_apply],
      characteristic_neg_top, characteristic_cexp_mul_I_top 2 hr, abs_of_pos (by norm_num)]
  exact ⟨nonConstantMeromorphic_csin, hP_sc, hQ_sc, ⟨dq3, hdq3_in, 3, by simp, by simp [dq3]⟩,
    fun h ↦ by have h0 := h dq3 hdq3_in; simp [dq3] at h0, hP_upper, hP_lower, hQ_lower, by omega,
    hP_eval, hQ_eval, hshare, hchar, hratio, hineq, ici_one_inf, IsSmallErrorMeas.zero _,
    fun z hz ↦ by rw [hunit z, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz)], fun z ↦ by
      rw [hP_eval, hQ_eval, neg_mul_neg]
      exact exp_mul_add_neg (-2 * Complex.I * z) (2 * Complex.I * z) (by ring)⟩

/-! ### Example 1.10 (Disproof of Literal Text and Repaired Statement) -/

private noncomputable def ex1_10_P : MvPolynomial (Fin 2) (ℂ → ℂ) :=
  MvPolynomial.C (fun _ ↦ (3 : ℂ)) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1

private lemma ex1_10_P_eval :
    evalDiffPoly ex1_10_P Complex.sin = fun z ↦ 2 - Complex.exp (2 * Complex.I * z) := by
  ext z; simp only [ex1_10_P, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul,
    evalDiffPoly_pow, evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one,
    iteratedDeriv_zero, id1_sin]
  rw [show 2 * Complex.I * z = (2 * z) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_two_mul', Complex.sin_two_mul]; linear_combination 2 * Complex.sin_sq_add_cos_sq z

private lemma ex1_10_P_sc : IsSmallCoeffDiffPoly Complex.sin ex1_10_P :=
  isSmall_of_map nonConstantMeromorphic_csin ex1_10_P
    (MvPolynomial.C 3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C (2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1)
    (z₀ := 0) (by rw [ex1_10_P_eval]; norm_num)
    (by simp only [ex1_10_P, mc_add, mc_sub, mc_mul, mc_pow, mc_C, mc_X])

/-- Disproof of the literal Example 1.10 (`\label{ex1.10}`, `main.tex:155`). -/
theorem ex1_10_disproof :
    let f : ℂ → ℂ := Complex.sin
    let P : MvPolynomial (Fin 2) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ (3 : ℂ)) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1
    let Q_lit : MvPolynomial (Fin 2) (ℂ → ℂ) :=
      MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 0 ^ 2
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q_lit ∧
      evalDiffPoly P f = (fun z ↦ 2 - Complex.exp (2 * Complex.I * z)) ∧
      evalDiffPoly Q_lit f = (fun z ↦ -Complex.I * Complex.sin (2 * z)) ∧
      evalDiffPoly P f 0 = 1 ∧ evalDiffPoly Q_lit f 0 = 0 ∧
      evalDiffPoly Q_lit f ≠ (fun z ↦ Complex.exp (-2 * Complex.I * z)) ∧
      ¬ ShareValueIM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q_lit f) ∧
      ¬ ShareValueCM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q_lit f) := by
  intro f P Q_lit
  have hP_eval : evalDiffPoly P f = fun z ↦ 2 - Complex.exp (2 * Complex.I * z) := ex1_10_P_eval
  have hQ_eval : evalDiffPoly Q_lit f = fun z ↦ -Complex.I * Complex.sin (2 * z) := by
    ext z; simp only [Q_lit, f, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, id1_sin]
    rw [Complex.sin_two_mul]; ring
  have hP0 : evalDiffPoly P f 0 = 1 := by rw [hP_eval]; norm_num
  have hQ0 : evalDiffPoly Q_lit f 0 = 0 := by rw [hQ_eval]; simp
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_csin Q_lit (MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C (2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2)
    (z₀ := ((Real.pi / 4 : ℝ) : ℂ)) (by
      rw [hQ_eval]; dsimp only
      rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp)
  have hvalP : 0 < valMult (evalDiffPoly P f) (1 : ℂ) 0 := by
    have hP1 : (fun z ↦ evalDiffPoly P f z - 1) =
        fun z ↦ 1 + (-1 : ℂ) * Complex.exp (2 * Complex.I * z) := by rw [hP_eval]; ext z; ring
    have hexp := ((Complex.hasDerivAt_exp (2 * Complex.I * (0 : ℂ))).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I))).const_mul (-1 : ℂ)
    have htot : HasDerivAt (fun z : ℂ ↦ 1 + (-1 : ℂ) * Complex.exp (2 * Complex.I * z))
        (-2 * Complex.I) 0 := by
      simpa [Pi.add_def] using ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hexp).congr_deriv (by simp)
    have han := an_add_cexp 1 (-1) (2 * Complex.I)
    have hord := (han 0 (mem_univ 0)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp)
      (by rw [htot.deriv]; exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [valMult_coe, zeroMultiplicity_def, hP1,
      divisor_apply (meromorphic_of_analyticOnNhd han).meromorphicOn (mem_univ 0),
      (han 0 (mem_univ 0)).meromorphicOrderAt_eq, hord]; simp
  have hvalQ : valMult (evalDiffPoly Q_lit f) (1 : ℂ) 0 = 0 := by
    have han : AnalyticOnNhd ℂ (fun z ↦ -Complex.I * Complex.sin (2 * z) - 1) univ :=
      (analyticOnNhd_const.mul ((Complex.differentiable_sin.comp
        ((differentiable_const 2).mul differentiable_id)).differentiableOn.analyticOnNhd
        isOpen_univ)).sub analyticOnNhd_const
    rw [valMult_coe, zeroMultiplicity_def, show (fun z ↦ evalDiffPoly Q_lit f z - 1) =
        fun z ↦ -Complex.I * Complex.sin (2 * z) - 1 from by rw [hQ_eval],
      divisor_apply (meromorphic_of_analyticOnNhd han).meromorphicOn (mem_univ 0),
      (han 0 (mem_univ 0)).meromorphicOrderAt_eq,
      (han 0 (mem_univ 0)).analyticOrderAt_eq_zero.mpr (by norm_num)]; simp
  exact ⟨nonConstantMeromorphic_csin, ex1_10_P_sc, hQ_sc, hP_eval, hQ_eval, hP0, hQ0,
    fun h ↦ by have h0 := congr_fun h 0; rw [hQ0] at h0; norm_num at h0,
    fun h ↦ by have := ((shareValueIM_iff _ _ _).mp h 0).mp hvalP; omega,
    fun h ↦ by have := (shareValueCM_iff _ _ _).mp h 0; omega⟩

/-- Repaired formalization of Example 1.10 (`\label{ex1.10}`, `main.tex:155`) with
`Q_rep[f] = (f')^2 - 2 i f f' - f^2`. -/
theorem ex1_10_repaired :
    let f : ℂ → ℂ := Complex.sin
    let P : MvPolynomial (Fin 2) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ (3 : ℂ)) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1
    let Q_rep : MvPolynomial (Fin 2) (ℂ → ℂ) :=
      MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (fun _ ↦ 2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 0 ^ 2
    let Qf : ℂ → ℂ := evalDiffPoly Q_rep f
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q_rep ∧
      ContainsDeriv Q_rep ∧ ¬ EachMonomialHasF Q_rep ∧
      upperDeg P = 2 ∧ lowerDeg P = 2 ∧ lowerDeg Q_rep = 2 ∧
      ¬ (2 * upperDeg P - lowerDeg P < lowerDeg Q_rep) ∧
      evalDiffPoly P f = (fun z ↦ 2 - Complex.exp (2 * Complex.I * z)) ∧
      Qf = (fun z ↦ Complex.exp (-2 * Complex.I * z)) ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ Complex.exp (-2 * Complex.I * z)) ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
        2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
        reducedCountingNeVal (deriv F1) F1 0 0 r < (1 / 2 : ℝ) * characteristic Qf ⊤ r + 0) ∧
      HasInfiniteLinearMeasure (Set.Ici (1 : ℝ)) ∧ IsSmallErrorMeas Qf (fun _ ↦ (0 : ℝ)) ∧
      (∀ z : ℂ, evalDiffPoly P f z * Qf z - 2 * Qf z + 1 = 0) := by
  intro f P Q_rep Qf F1
  have hP_eval : evalDiffPoly P f = fun z ↦ 2 - Complex.exp (2 * Complex.I * z) := ex1_10_P_eval
  have hQ_eval : Qf = fun z ↦ Complex.exp (-2 * Complex.I * z) := by
    ext z; simp only [Qf, Q_rep, f, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, id1_sin]
    rw [show -2 * Complex.I * z = -(2 * z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_two_mul', Complex.sin_two_mul]; ring
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_csin Q_rep (MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C (2 * Complex.I) * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2)
    (z₀ := 0) (by change Qf 0 ≠ 0; rw [hQ_eval]; norm_num)
  let dp1 : Fin 2 →₀ ℕ := Finsupp.single 0 2; let dp2 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let dp3 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hP_mon : P = MvPolynomial.monomial dp1 (fun _ ↦ (3 : ℂ)) + MvPolynomial.monomial dp2 1 +
      MvPolynomial.monomial dp3 (fun _ ↦ -(2 * Complex.I)) := by
    simp only [P, dp1, dp2, dp3, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, monomial_smul_single,
      neg_monomial_eq, one_pow, mul_one, neg_const_fn]
  have hdp1_in : dp1 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp2 dp1 1 _ _ (by simp [dp2, dp1]),
      if_fne dp3 dp1 1 _ _ (by simp [dp3, dp1]), add_zero]; norm_num
  obtain ⟨hP_upper, hP_lower⟩ := upper_lower_of_deg 2 2 hdp1_in hdp1_in (by
    rw [hP_mon]; exact all_deg_add (all_deg_add (adm (by simp [dp1])) (adm (by simp [dp2])))
      (adm (by simp [dp3, monomialDeg_add]))) (by simp [dp1]) (by simp [dp1])
  have hQ_mon : Q_rep = MvPolynomial.monomial dp2 1 + MvPolynomial.monomial dp3
      (fun _ ↦ -(2 * Complex.I)) + MvPolynomial.monomial dp1 (-1) := by
    simp only [Q_rep, dp1, dp2, dp3, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, monomial_smul_single,
      neg_monomial_eq, one_pow, mul_one, neg_const_fn]
  have hdp2_in : dp2 ∈ Q_rep.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp3 dp2 0 _ _ (by simp [dp3, dp2]),
      if_fne dp1 dp2 0 _ _ (by simp [dp1, dp2]), add_zero, Pi.one_apply]; exact one_ne_zero
  obtain ⟨_, hQ_lower⟩ := upper_lower_of_deg 2 2 hdp2_in hdp2_in (by
    rw [hQ_mon]; exact all_deg_add (all_deg_add (adm (by simp [dp2]))
      (adm (by simp [dp3, monomialDeg_add]))) (adm (by simp [dp1]))) (by simp [dp2]) (by simp [dp2])
  have hunit : ∀ z : ℂ, Qf z - 1 = Complex.exp (-2 * Complex.I * z) * (evalDiffPoly P f z - 1) :=
    fun z ↦ by
      rw [hP_eval, hQ_eval]
      linear_combination exp_mul_add_neg (-2 * Complex.I * z) (2 * Complex.I * z) (by ring)
  obtain ⟨hshare, hratio, hineq⟩ := exp_linear_pair_props analyticOnNhd_csin
    (evalDiffPoly P f) Qf (fun z ↦ Complex.exp (-2 * Complex.I * z)) (A := 2) (c := -1) (u₀ := 1)
    (v₀ := 1) (a := 2) (b := -2) (d := -2) (by rw [hP_eval]; ext z; push_cast; ring)
    (by rw [hQ_eval]; ext z; push_cast; ring) (by ext z; push_cast; ring) (by norm_num)
    (by norm_num) (Or.inl rfl) (by norm_num) one_ne_zero hunit (z₀ := Real.pi / 2) (by
      rw [hP_eval]; dsimp only
      rw [show 2 * Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I]; norm_num)
  have hid : ∀ z : ℂ, evalDiffPoly P f z * Qf z - 2 * Qf z + 1 = 0 := fun z ↦ by
    rw [hP_eval, hQ_eval]
    linear_combination -exp_mul_add_neg (2 * Complex.I * z) (-2 * Complex.I * z) (by ring)
  exact ⟨nonConstantMeromorphic_csin, ex1_10_P_sc, hQ_sc,
    ⟨dp2, hdp2_in, 1, by simp, by simp [dp2]⟩,
    fun h ↦ by have h0 := h dp2 hdp2_in; simp [dp2] at h0, hP_upper, hP_lower, hQ_lower,
    by omega, hP_eval, hQ_eval, hshare, hratio, hineq, ici_one_inf, IsSmallErrorMeas.zero _, hid⟩

/-! ### Example 1.11 -/

/-- Formalization of Example 1.11 (`\label{ex1.11}`, `main.tex:156`), including the sign
correction `(Q[f] - 1) / (P[f] - 1) = -exp (-3 i z)`. -/
theorem ex1_11 :
    let f : ℂ → ℂ := Complex.cos
    let P : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (fun _ ↦ 3 * Complex.I) * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 +
        MvPolynomial.C (fun _ ↦ (3 : ℂ)) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
        MvPolynomial.C (fun _ ↦ 3 * Complex.I) * MvPolynomial.X 1 -
        MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 3 ^ 3
    let Q : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ (3 : ℂ)) * MvPolynomial.X 2 -
        MvPolynomial.C (fun _ ↦ (4 : ℂ)) * MvPolynomial.X 2 ^ 3 +
        MvPolynomial.C (fun _ ↦ 3 * Complex.I) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 3 ^ 3
    let Qf : ℂ → ℂ := evalDiffPoly Q f
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ ¬ EachMonomialHasF Q ∧
      evalDiffPoly P f = (fun z ↦ Complex.exp (3 * Complex.I * z)) ∧
      Qf = (fun z ↦ Complex.exp (-3 * Complex.I * z)) ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ -Complex.exp (-3 * Complex.I * z)) ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
        2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
        reducedCountingNeVal (deriv F1) F1 0 0 r < (1 / 2 : ℝ) * characteristic Qf ⊤ r + 0) ∧
      HasInfiniteLinearMeasure (Set.Ici (1 : ℝ)) ∧ IsSmallErrorMeas Qf (fun _ ↦ (0 : ℝ)) ∧
      ¬ ((fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ Complex.exp (-3 * Complex.I * z))) ∧
      (∀ z : ℂ, evalDiffPoly P f z * Qf z = 1) ∧
      upperDeg P ≠ lowerDeg P ∧ upperDeg P = 3 ∧ lowerDeg P = 1 ∧
      lowerDeg Q = 1 ∧ ¬ (2 * upperDeg P - lowerDeg P < lowerDeg Q) := by
  intro f P Q Qf F1
  have hP_eval : evalDiffPoly P f = fun z ↦ Complex.exp (3 * Complex.I * z) := by
    ext z; simp only [P, f, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, id1_cos, id2_cos, id3_cos]
    rw [show 3 * Complex.I * z = (3 * z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_three_mul, Complex.sin_three_mul]
    linear_combination -3 * Complex.cos z * Complex.sin_sq_add_cos_sq z
  have hQ_eval : Qf = fun z ↦ Complex.exp (-3 * Complex.I * z) := by
    ext z; simp only [Qf, Q, f, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul,
      evalDiffPoly_pow, evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, id1_cos, id2_cos, id3_cos]
    rw [show -3 * Complex.I * z = -(3 * z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_three_mul, Complex.sin_three_mul]
    linear_combination (-3 * Complex.I * Complex.sin z) * Complex.sin_sq_add_cos_sq z
  have hP_sc := isSmall_of_map nonConstantMeromorphic_ccos P (MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C (3 * Complex.I) * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 +
    MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
    MvPolynomial.C (3 * Complex.I) * MvPolynomial.X 1 - MvPolynomial.C Complex.I *
    MvPolynomial.X 3 ^ 3) (z₀ := 0) (by rw [hP_eval]; norm_num)
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_ccos Q (MvPolynomial.C 3 * MvPolynomial.X 2 -
    MvPolynomial.C 4 * MvPolynomial.X 2 ^ 3 + MvPolynomial.C (3 * Complex.I) *
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.C Complex.I * MvPolynomial.X 3 ^ 3)
    (z₀ := 0) (by change Qf 0 ≠ 0; rw [hQ_eval]; norm_num)
  let dp1 : Fin 4 →₀ ℕ := Finsupp.single 0 3
  let dp2 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 2
  let dp3 : Fin 4 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1
  let dp4 : Fin 4 →₀ ℕ := Finsupp.single 1 1; let dp5 : Fin 4 →₀ ℕ := Finsupp.single 3 3
  have hP_mon : P = MvPolynomial.monomial dp1 1 +
      MvPolynomial.monomial dp2 (fun _ ↦ 3 * Complex.I) + MvPolynomial.monomial dp3 (fun _ ↦ 3) +
      MvPolynomial.monomial dp4 (fun _ ↦ -(3 * Complex.I)) +
      MvPolynomial.monomial dp5 (fun _ ↦ -Complex.I) := by
    simp only [P, dp1, dp2, dp3, dp4, dp5, sub_eq_add_neg, MvPolynomial.X,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      monomial_smul_single, neg_monomial_eq, one_pow, mul_one, neg_const_fn]
  have hdp1_in : dp1 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp2 dp1 1 _ _ (by simp [dp2, dp1]),
      if_fne dp3 dp1 1 _ _ (by simp [dp3, dp1]), if_fne dp4 dp1 1 _ _ (by simp [dp4, dp1]),
      if_fne dp5 dp1 3 _ _ (by simp [dp5, dp1]), add_zero, Pi.one_apply]; exact one_ne_zero
  have hdp4_in : dp4 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp1 dp4 0 _ _ (by simp [dp1, dp4]),
      if_fne dp2 dp4 3 _ _ (by simp [dp2, dp4]), if_fne dp3 dp4 2 _ _ (by simp [dp3, dp4]),
      if_fne dp5 dp4 3 _ _ (by simp [dp5, dp4]), zero_add, add_zero]
    intro h; have := congr_arg Complex.im h; norm_num at this
  obtain ⟨hP_upper, hP_lower⟩ := upper_lower_of_deg 1 3 hdp4_in hdp1_in (by
    rw [hP_mon]; exact all_deg_add (all_deg_add (all_deg_add (all_deg_add (adm (by simp [dp1]))
      (adm (by simp [dp2, monomialDeg_add]))) (adm (by simp [dp3, monomialDeg_add])))
      (adm (by simp [dp4]))) (adm (by simp [dp5]))) (by simp [dp4]) (by simp [dp1])
  let dq1 : Fin 4 →₀ ℕ := Finsupp.single 2 1; let dq2 : Fin 4 →₀ ℕ := Finsupp.single 2 3
  let dq3 : Fin 4 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let dq4 : Fin 4 →₀ ℕ := Finsupp.single 3 3
  have hQ_mon : Q = MvPolynomial.monomial dq1 (fun _ ↦ 3) + MvPolynomial.monomial dq2
      (fun _ ↦ (-4 : ℂ)) + MvPolynomial.monomial dq3 (fun _ ↦ 3 * Complex.I) +
      MvPolynomial.monomial dq4 (fun _ ↦ Complex.I) := by
    simp only [Q, dq1, dq2, dq3, dq4, sub_eq_add_neg, MvPolynomial.X,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      monomial_smul_single, neg_monomial_eq, one_pow, mul_one, neg_const_fn]
  have hdq1_in : dq1 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dq2 dq1 2 _ _ (by simp [dq2, dq1]),
      if_fne dq3 dq1 0 _ _ (by simp [dq3, dq1]), if_fne dq4 dq1 3 _ _ (by simp [dq4, dq1]),
      add_zero]; norm_num
  have hdq4_in : dq4 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dq1 dq4 2 _ _ (by simp [dq1, dq4]),
      if_fne dq2 dq4 2 _ _ (by simp [dq2, dq4]), if_fne dq3 dq4 0 _ _ (by simp [dq3, dq4]),
      zero_add]; exact Complex.I_ne_zero
  obtain ⟨_, hQ_lower⟩ := upper_lower_of_deg 1 3 hdq1_in hdq4_in (by
    rw [hQ_mon]; exact all_deg_add (all_deg_add (all_deg_add (adm (by simp [dq1]))
      (adm (by simp [dq2]))) (adm (by simp [dq3, monomialDeg_add]))) (adm (by simp [dq4])))
    (by simp [dq1]) (by simp [dq4])
  have hunit : ∀ z : ℂ, Qf z - 1 =
      (-Complex.exp (-3 * Complex.I * z)) * (evalDiffPoly P f z - 1) := fun z ↦ by
    rw [hP_eval, hQ_eval]
    linear_combination exp_mul_add_neg (-3 * Complex.I * z) (3 * Complex.I * z) (by ring)
  obtain ⟨hshare, hratio, hineq⟩ := exp_linear_pair_props analyticOnNhd_ccos
    (evalDiffPoly P f) Qf (fun z ↦ -Complex.exp (-3 * Complex.I * z)) (A := 0) (c := 1) (u₀ := 1)
    (v₀ := -1) (a := 3) (b := -3) (d := -3) (by rw [hP_eval]; ext z; push_cast; ring)
    (by rw [hQ_eval]; ext z; push_cast; ring) (by ext z; push_cast; ring) one_ne_zero
    (by norm_num) (Or.inl rfl) (by norm_num) (by norm_num) hunit (z₀ := Real.pi / 3) (by
      rw [hP_eval]; dsimp only
      rw [show 3 * Complex.I * ((Real.pi : ℂ) / 3) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I]; norm_num)
  have hnot_pos : ¬ ((fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
      fun z ↦ Complex.exp (-3 * Complex.I * z)) := fun h ↦ by
    have hzero : (fun z : ℂ ↦ 2 * Complex.exp (-3 * Complex.I * z)) =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hratio, h] with z h1 h2; simp only [Pi.zero_apply]
      linear_combination -(h1.symm.trans h2)
    have hre := congr_arg Complex.re (eq_of_eventuallyEq_codiscrete_const hzero (z₀ := 0)
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousAt)
    norm_num at hre
  exact ⟨nonConstantMeromorphic_ccos, hP_sc, hQ_sc, ⟨dq1, hdq1_in, 2, by simp, by simp [dq1]⟩,
    fun h ↦ by have h0 := h dq1 hdq1_in; simp [dq1] at h0, hP_eval, hQ_eval, hshare, hratio,
    hineq, ici_one_inf, IsSmallErrorMeas.zero _, hnot_pos, fun z ↦ by
      rw [hP_eval, hQ_eval]
      exact exp_mul_add_neg (3 * Complex.I * z) (-3 * Complex.I * z) (by ring),
    by omega, hP_upper, hP_lower, hQ_lower, by omega⟩

/-! ### Example 1.12 -/

/-- Formalization of Example 1.12 (`\label{ex1.12}`, `main.tex:157`). -/
theorem ex1_12 :
    let f : ℂ → ℂ := Complex.cos
    let P : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      -(MvPolynomial.C (fun _ ↦ (2 : ℂ)) * MvPolynomial.X 0 * MvPolynomial.X 2) +
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 +
        MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 3
    let Q : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      -MvPolynomial.X 0 + MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 3
    let Qf : ℂ → ℂ := evalDiffPoly Q f
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ ¬ EachMonomialHasF Q ∧
      evalDiffPoly P f = (fun z ↦ Complex.exp (Complex.I * z) + 2) ∧
      Qf = (fun z ↦ -Complex.exp (-Complex.I * z)) ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ -Complex.exp (-Complex.I * z)) ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
        2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
        reducedCountingNeVal (deriv F1) F1 0 0 r < (1 / 2 : ℝ) * characteristic Qf ⊤ r + 0) ∧
      HasInfiniteLinearMeasure (Set.Ici (1 : ℝ)) ∧ IsSmallErrorMeas Qf (fun _ ↦ (0 : ℝ)) ∧
      (∀ z : ℂ, evalDiffPoly P f z * Qf z - 2 * Qf z + 1 = 0) ∧
      upperDeg P ≠ lowerDeg P ∧ upperDeg P = 2 ∧ lowerDeg P = 1 ∧
      lowerDeg Q = 1 ∧ ¬ (2 * upperDeg P - lowerDeg P < lowerDeg Q) := by
  intro f P Q Qf F1
  have hP_eval : evalDiffPoly P f = fun z ↦ Complex.exp (Complex.I * z) + 2 := by
    ext z; simp only [P, f, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_neg, evalDiffPoly_mul,
      evalDiffPoly_pow, evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, id1_cos, id2_cos, id3_cos]
    rw [show Complex.I * z = z * Complex.I by ring, Complex.exp_mul_I]
    linear_combination 2 * Complex.sin_sq_add_cos_sq z
  have hQ_eval : Qf = fun z ↦ -Complex.exp (-Complex.I * z) := by
    ext z; simp only [Qf, Q, f, evalDiffPoly_add, evalDiffPoly_neg, evalDiffPoly_mul,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      iteratedDeriv_zero, id3_cos]
    rw [show -Complex.I * z = (-z) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]; ring
  have hP_sc := isSmall_of_map nonConstantMeromorphic_ccos P (-(MvPolynomial.C 2 *
    MvPolynomial.X 0 * MvPolynomial.X 2) + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 *
    MvPolynomial.X 3 - MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3)
    (z₀ := 0) (by rw [hP_eval]; norm_num)
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_ccos Q (-MvPolynomial.X 0 +
    MvPolynomial.C Complex.I * MvPolynomial.X 3) (z₀ := 0) (by
      change Qf 0 ≠ 0; rw [hQ_eval]; norm_num)
  let dp1 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let dp2 : Fin 4 →₀ ℕ := Finsupp.single 1 2
  let dp3 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
  let dp4 : Fin 4 →₀ ℕ := Finsupp.single 2 1; let dp5 : Fin 4 →₀ ℕ := Finsupp.single 3 1
  have hP_mon : P = MvPolynomial.monomial dp1 (fun _ ↦ (-2 : ℂ)) + MvPolynomial.monomial dp2 1 +
      MvPolynomial.monomial dp3 (-1) + MvPolynomial.monomial dp4 (-1) +
      MvPolynomial.monomial dp5 (fun _ ↦ Complex.I) := by
    simp only [P, dp1, dp2, dp3, dp4, dp5, sub_eq_add_neg, MvPolynomial.X,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      monomial_smul_single, neg_monomial_eq, one_pow, mul_one, neg_const_fn]
  have hdp2_in : dp2 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp1 dp2 0 _ _ (by simp [dp1, dp2]),
      if_fne dp3 dp2 3 _ _ (by simp [dp3, dp2]), if_fne dp4 dp2 2 _ _ (by simp [dp4, dp2]),
      if_fne dp5 dp2 3 _ _ (by simp [dp5, dp2]), zero_add, add_zero, Pi.one_apply]
    exact one_ne_zero
  have hdp4_in : dp4 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp1 dp4 0 _ _ (by simp [dp1, dp4]),
      if_fne dp2 dp4 1 _ _ (by simp [dp2, dp4]), if_fne dp3 dp4 1 _ _ (by simp [dp3, dp4]),
      if_fne dp5 dp4 3 _ _ (by simp [dp5, dp4]), zero_add, add_zero, Pi.neg_apply, Pi.one_apply]
    norm_num
  obtain ⟨hP_upper, hP_lower⟩ := upper_lower_of_deg 1 2 hdp4_in hdp2_in (by
    rw [hP_mon]; exact all_deg_add (all_deg_add (all_deg_add (all_deg_add (adm (by
      simp [dp1, monomialDeg_add])) (adm (by simp [dp2]))) (adm (by
      simp [dp3, monomialDeg_add]))) (adm (by simp [dp4]))) (adm (by simp [dp5])))
    (by simp [dp4]) (by simp [dp2])
  let dq1 : Fin 4 →₀ ℕ := Finsupp.single 0 1
  have hQ_mon : Q = MvPolynomial.monomial dq1 (-1) +
      MvPolynomial.monomial dp5 (fun _ ↦ Complex.I) := by
    simp only [Q, dq1, dp5, MvPolynomial.X, MvPolynomial.C_mul_monomial, neg_monomial_eq, mul_one]
  have hdp5_in : dp5 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dq1 dp5 3 _ _ (by simp [dq1, dp5]),
      zero_add]; exact Complex.I_ne_zero
  obtain ⟨_, hQ_lower⟩ := upper_lower_of_deg 1 1 hdp5_in hdp5_in (by
    rw [hQ_mon]; exact all_deg_add (adm (by simp [dq1])) (adm (by simp [dp5])))
    (by simp [dp5]) (by simp [dp5])
  have hunit : ∀ z : ℂ, Qf z - 1 = (-Complex.exp (-Complex.I * z)) * (evalDiffPoly P f z - 1) :=
    fun z ↦ by
      rw [hP_eval, hQ_eval]
      linear_combination exp_mul_add_neg (-Complex.I * z) (Complex.I * z) (by ring)
  obtain ⟨hshare, hratio, hineq⟩ := exp_linear_pair_props analyticOnNhd_ccos
    (evalDiffPoly P f) Qf (fun z ↦ -Complex.exp (-Complex.I * z)) (A := 2) (c := 1) (u₀ := -1)
    (v₀ := -1) (a := 1) (b := -1) (d := -1) (by rw [hP_eval]; ext z; simp [add_comm])
    (by rw [hQ_eval]; ext z; simp) (by ext z; simp) one_ne_zero one_ne_zero
    (Or.inr rfl) (by norm_num) (by norm_num) hunit (z₀ := 0) (by rw [hP_eval]; norm_num)
  have hid : ∀ z : ℂ, evalDiffPoly P f z * Qf z - 2 * Qf z + 1 = 0 := fun z ↦ by
    rw [hP_eval, hQ_eval]
    linear_combination -exp_mul_add_neg (Complex.I * z) (-Complex.I * z) (by ring)
  exact ⟨nonConstantMeromorphic_ccos, hP_sc, hQ_sc, ⟨dp5, hdp5_in, 3, by simp, by simp [dp5]⟩,
    fun h ↦ by have h0 := h dp5 hdp5_in; simp [dp5] at h0, hP_eval, hQ_eval, hshare, hratio,
    hineq, ici_one_inf, IsSmallErrorMeas.zero _, hid, by omega, hP_upper, hP_lower, hQ_lower,
    by omega⟩

end Papers.arxiv_1608_02543
