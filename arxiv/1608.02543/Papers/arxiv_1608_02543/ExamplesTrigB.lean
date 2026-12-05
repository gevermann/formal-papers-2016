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
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1608_02543.ExampleHelpers
import Papers.arxiv_1608_02543.SpecialFuncHelpers

/-!
# Examples 1.13–1.15: Non-Homogeneous and Necessity Examples

Formalizes Examples 1.13, 1.14, and 1.15 from Section 1 of Banerjee and Chakraborty,
*On the Generalizations Of Br\"{u}ck Conjecture* (`arXiv:1608.02543`).

## Main declarations

* `ex1_13`: `f = cos z`, `P[f] = 1 + i - exp (-i z)`, `Q[f] = i exp (i z)` sharing both `i` and
  `1` CM and satisfying `(1.9)` for both `a = i` and `a = 1`.
* `ex1_14`: `f = sin z`, `P[f] = exp (i z)`, `Q[f] = exp (i z) + exp (-i z) - 1` sharing `1` IM,
  with `P[f] Q[f] - λ Q[f]` non-constant for all `λ ∈ ℂ` and inequality `(1.9)` failing.
* `ex1_15`: `f = cos z`, `P[f] = exp (i z)`, `Q[f] = exp (i z) + exp (-i z) - 1` sharing `1` IM,
  with `P[f] Q[f] - λ Q[f]` non-constant for all `λ ∈ ℂ` and inequality `(1.9)` failing.

## Source correspondence

* `main.tex`, Section 1 (lines 158–162).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Private Helpers -/

private lemma id1_sin (z : ℂ) : iteratedDeriv 1 Complex.sin z = Complex.cos z := by
  rw [iteratedDeriv_one, Complex.deriv_sin]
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
private lemma codiscrete_ne_zero_of_an {g : ℂ → ℂ} (han : AnalyticOnNhd ℂ g univ) {z : ℂ}
    (hz : g z ≠ 0) : ∀ᶠ w in codiscrete ℂ, g w ≠ 0 := by
  refine codiscrete_ne_zero_of_ne_top (meromorphic_of_analyticOnNhd han) (z := z) ?_
  have haz := han z (mem_univ z)
  rw [haz.meromorphicOrderAt_eq, haz.analyticOrderAt_eq_zero.mpr hz]; simp

private lemma cexp_I_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
private lemma cexp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
private lemma cexp_I_pi_div_two : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
  rw [show Complex.I * ((Real.pi : ℂ) / 2) = (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
private lemma cexp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
  rw [show -Complex.I * ((Real.pi : ℂ) / 2) = -(Complex.I * ((Real.pi : ℂ) / 2)) by ring,
    Complex.exp_neg, cexp_I_pi_div_two, Complex.inv_I]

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

private lemma shareValueIM_unit_mul_sq {a : ℂ} {f₁ f₂ g u : ℂ → ℂ}
    (hg : Meromorphic g) (hu : AnalyticOnNhd ℂ u univ) (hu_ne : ∀ z : ℂ, u z ≠ 0)
    (h₁ : (fun z ↦ f₁ z - a) =ᶠ[codiscrete ℂ] g)
    (h₂ : (fun z ↦ f₂ z - a) =ᶠ[codiscrete ℂ] fun z ↦ u z * g z ^ 2) :
    ShareValueIM (a : WithTop ℂ) f₁ f₂ := by
  rw [shareValueIM_iff]; intro z; simp only [valMult_coe, zeroMultiplicity_def]
  have hu_mero := meromorphic_of_analyticOnNhd hu
  have hm2 : Meromorphic (fun w ↦ u w * g w ^ 2) := fun w ↦ (hu_mero w).mul ((hg w).pow 2)
  rw [divisor_congr_codiscreteWithin h₁ isOpen_univ,
    divisor_congr_codiscreteWithin h₂ isOpen_univ, divisor_apply hg.meromorphicOn (mem_univ z),
    divisor_apply hm2.meromorphicOn (mem_univ z)]
  have hu_ord : meromorphicOrderAt u z = 0 := by
    rw [(hu z (mem_univ z)).meromorphicOrderAt_eq,
      (hu z (mem_univ z)).analyticOrderAt_eq_zero.mpr (hu_ne z)]; simp
  have hord : meromorphicOrderAt (fun w ↦ u w * g w ^ 2) z = 2 * meromorphicOrderAt g z := by
    change meromorphicOrderAt (u * g ^ 2) z = _
    rw [meromorphicOrderAt_mul (hu_mero z) ((hg z).pow 2), hu_ord, zero_add,
      meromorphicOrderAt_pow (hg z)]; simp
  rw [hord]; cases hgz : meromorphicOrderAt g z with
  | top => simp [WithTop.mul_top (by norm_num : (2 : WithTop ℤ) ≠ 0)]
  | coe n =>
    rw [(by norm_cast : (2 : WithTop ℤ) * (n : WithTop ℤ) = ((2 * n : ℤ) : WithTop ℤ)),
      WithTop.untop₀_coe, WithTop.untop₀_coe]; constructor <;> intro hn <;> omega

/-! ### Example 1.13 -/

/-- Formalization of Example 1.13 (`\label{ex1.13}`, `main.tex:158`). -/
theorem ex1_13 :
    let f : ℂ → ℂ := Complex.cos
    let P : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      -MvPolynomial.X 0 - MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 1 +
        MvPolynomial.C (fun _ ↦ 1 + Complex.I) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (fun _ ↦ 1 + Complex.I) * MvPolynomial.X 2 ^ 2
    let Q : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 0 - MvPolynomial.X 3
    let Qf : ℂ → ℂ := evalDiffPoly Q f
    let FI : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / Complex.I
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ ¬ EachMonomialHasF Q ∧
      evalDiffPoly P f = (fun z ↦ 1 + Complex.I - Complex.exp (-Complex.I * z)) ∧
      Qf = (fun z ↦ Complex.I * Complex.exp (Complex.I * z)) ∧
      ShareValueCM (Complex.I : ℂ) (evalDiffPoly P f) Qf ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
        2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv FI) 0 r +
        reducedCountingNeVal (deriv FI) FI 0 0 r < (1 / 2 : ℝ) * characteristic Qf ⊤ r + 0) ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
        2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
        reducedCountingNeVal (deriv F1) F1 0 0 r < (1 / 2 : ℝ) * characteristic Qf ⊤ r + 0) ∧
      HasInfiniteLinearMeasure (Set.Ici (1 : ℝ)) ∧ IsSmallErrorMeas Qf (fun _ ↦ (0 : ℝ)) ∧
      (fun z ↦ (Qf z - Complex.I) / (evalDiffPoly P f z - Complex.I)) =ᶠ[codiscrete ℂ]
        (fun z ↦ Complex.I * Complex.exp (Complex.I * z)) ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ Complex.exp (Complex.I * z)) ∧
      (∀ z : ℂ, evalDiffPoly P f z * Qf z - (1 + Complex.I) * Qf z + Complex.I = 0) ∧
      upperDeg P ≠ lowerDeg P ∧ upperDeg P = 2 ∧ lowerDeg P = 1 ∧
      lowerDeg Q = 1 ∧ ¬ (2 * upperDeg P - lowerDeg P < lowerDeg Q) := by
  intro f P Q Qf FI F1
  have hP_eval : evalDiffPoly P f = fun z ↦ 1 + Complex.I - Complex.exp (-Complex.I * z) := by
    ext z; simp only [P, f, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_neg, evalDiffPoly_mul,
      evalDiffPoly_pow, evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      iteratedDeriv_zero, id1_cos, id2_cos]
    rw [show -Complex.I * z = (-z) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]; linear_combination (1 + Complex.I) * Complex.sin_sq_add_cos_sq z
  have hQ_eval : Qf = fun z ↦ Complex.I * Complex.exp (Complex.I * z) := by
    ext z; simp only [Qf, Q, f, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_C, evalDiffPoly_X,
      Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, id3_cos]
    rw [show Complex.I * z = z * Complex.I by ring, Complex.exp_mul_I]
    ring_nf; rw [Complex.I_sq]; ring
  have hP_sc := isSmall_of_map nonConstantMeromorphic_ccos P (-MvPolynomial.X 0 -
    MvPolynomial.C Complex.I * MvPolynomial.X 1 + MvPolynomial.C (1 + Complex.I) *
    MvPolynomial.X 1 ^ 2 + MvPolynomial.C (1 + Complex.I) * MvPolynomial.X 2 ^ 2) (z₀ := 0) (by
      rw [hP_eval]; intro h; have := congr_arg Complex.im h; norm_num at this)
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_ccos Q (MvPolynomial.C Complex.I *
    MvPolynomial.X 0 - MvPolynomial.X 3) (z₀ := 0) (by
      change Qf 0 ≠ 0; rw [hQ_eval]; simp [Complex.I_ne_zero])
  let dp1 : Fin 4 →₀ ℕ := Finsupp.single 0 1; let dp2 : Fin 4 →₀ ℕ := Finsupp.single 1 1
  let dp3 : Fin 4 →₀ ℕ := Finsupp.single 1 2; let dp4 : Fin 4 →₀ ℕ := Finsupp.single 2 2
  have hP_mon : P = MvPolynomial.monomial dp1 (-1) + MvPolynomial.monomial dp2
      (fun _ ↦ -Complex.I) + MvPolynomial.monomial dp3 (fun _ ↦ 1 + Complex.I) +
      MvPolynomial.monomial dp4 (fun _ ↦ 1 + Complex.I) := by
    simp only [P, dp1, dp2, dp3, dp4, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_pow, monomial_smul_single, neg_monomial_eq, one_pow, mul_one,
      neg_const_fn]
  have hdp1_in : dp1 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp2 dp1 1 _ _ (by simp [dp2, dp1]),
      if_fne dp3 dp1 1 _ _ (by simp [dp3, dp1]), if_fne dp4 dp1 2 _ _ (by simp [dp4, dp1]),
      add_zero, Pi.neg_apply, Pi.one_apply]; norm_num
  have hdp4_in : dp4 ∈ P.support := mem_support_of_coeff0 <| by
    rw [hP_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp1 dp4 0 _ _ (by simp [dp1, dp4]),
      if_fne dp2 dp4 1 _ _ (by simp [dp2, dp4]), if_fne dp3 dp4 1 _ _ (by simp [dp3, dp4]),
      zero_add]; intro h; have := congr_arg Complex.re h; norm_num at this
  obtain ⟨hP_upper, hP_lower⟩ := upper_lower_of_deg 1 2 hdp1_in hdp4_in (by
    rw [hP_mon]; exact all_deg_add (all_deg_add (all_deg_add (adm (by simp [dp1])) (adm (by
      simp [dp2]))) (adm (by simp [dp3]))) (adm (by simp [dp4]))) (by simp [dp1]) (by simp [dp4])
  let dq2 : Fin 4 →₀ ℕ := Finsupp.single 3 1
  have hQ_mon : Q = MvPolynomial.monomial dp1 (fun _ ↦ Complex.I) +
      MvPolynomial.monomial dq2 (-1) := by
    simp only [Q, dp1, dq2, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      neg_monomial_eq, mul_one]
  have hdq2_in : dq2 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dp1 dq2 3 _ _ (by simp [dp1, dq2]),
      zero_add, Pi.neg_apply, Pi.one_apply]; norm_num
  obtain ⟨_, hQ_lower⟩ := upper_lower_of_deg 1 1 hdq2_in hdq2_in (by
    rw [hQ_mon]; exact all_deg_add (adm (by simp [dp1])) (adm (by simp [dq2])))
    (by simp [dq2]) (by simp [dq2])
  have hP_an : AnalyticOnNhd ℂ (evalDiffPoly P f) univ := by
    rw [hP_eval]; exact (an_add_cexp (1 + Complex.I) (-1) (-Complex.I)).congr
      isOpen_univ fun _ _ ↦ by ring
  have hQ_an : AnalyticOnNhd ℂ Qf univ := by rw [hQ_eval]; exact an_cexp Complex.I Complex.I
  have hunit_I : ∀ z : ℂ, Qf z - Complex.I =
      (Complex.I * Complex.exp (Complex.I * z)) * (evalDiffPoly P f z - Complex.I) := fun z ↦ by
    rw [hP_eval, hQ_eval]
    linear_combination Complex.I * exp_mul_add_neg (Complex.I * z) (-Complex.I * z) (by ring)
  have hunit_1 : ∀ z : ℂ, Qf z - 1 = Complex.exp (Complex.I * z) * (evalDiffPoly P f z - 1) :=
    fun z ↦ by
      rw [hP_eval, hQ_eval]
      linear_combination exp_mul_add_neg (Complex.I * z) (-Complex.I * z) (by ring)
  have hPI_ne := codiscrete_ne_zero_of_an (hP_an.sub (analyticOnNhd_const (v := Complex.I)))
    (z := Real.pi) (by
      change evalDiffPoly P f Real.pi - Complex.I ≠ 0; rw [hP_eval]; dsimp only
      rw [cexp_neg_I_pi]; intro h; have := congr_arg Complex.re h; norm_num at this)
  have hP1_ne := codiscrete_ne_zero_of_an (hP_an.sub (analyticOnNhd_const (v := (1 : ℂ))))
    (z := 0) (by rw [hP_eval]; intro h; have := congr_arg Complex.im h; norm_num at this)
  have hQ_char : ∀ r ∈ Set.Ici (1 : ℝ), 0 < characteristic Qf ⊤ r := fun r hr ↦ (by
    have hpr : proximity Qf ⊤ r =
        proximity (fun z : ℂ ↦ Complex.exp ((1 : ℝ) * Complex.I * z)) ⊤ r := by
      simp only [proximity_top]; congr 1; ext z
      rw [hQ_eval, norm_mul, Complex.norm_I, one_mul]; simp
    have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((1 : ℝ) * Complex.I * z)) :=
      Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
    rw [characteristic_top_eq_proximity_of_differentiable (fun z ↦ (hQ_an z
        (mem_univ z)).differentiableAt) r, hpr,
      ← characteristic_top_eq_proximity_of_differentiable hexp_diff r,
      characteristic_cexp_mul_I_top 1 (zero_le_one.trans hr), abs_one, one_mul]
    exact div_pos (zero_lt_one.trans_le hr) Real.pi_pos)
  have hineq_c : ∀ {c : ℂ} (hc : c ≠ 0), ∀ r ∈ Set.Ici (1 : ℝ),
        4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
          2 * truncatedLogCounting Qf 0 r +
          truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / c)) 0 r +
          reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / c))
            (fun z ↦ evalDiffPoly P f z / c) 0 0 r <
          (1 / 2 : ℝ) * characteristic Qf ⊤ r + (0 : ℝ) := fun {c} hc ↦ (by
    have hd : deriv (fun z ↦ evalDiffPoly P f z / c) =
        fun z ↦ (Complex.I / c) * Complex.exp (-Complex.I * z) := by
      ext z; have he := (Complex.hasDerivAt_exp _).comp z
        (by simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (-Complex.I))
      have hP_d : HasDerivAt (evalDiffPoly P f) (Complex.I * Complex.exp (-Complex.I * z)) z := by
        rw [hP_eval]; exact ((hasDerivAt_const z (1 + Complex.I)).sub he).congr_deriv (by ring)
      exact (hP_d.div_const c |>.congr_deriv (by ring)).deriv
    refine ineq_1_9_of_zero_lhs analyticOnNhd_ccos hQ_an
      (fun z ↦ by rw [hQ_eval]; exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
      (by rw [hd]; exact an_cexp (Complex.I / c) (-Complex.I)) (fun z ↦ by
        rw [hd]; exact mul_ne_zero (div_ne_zero Complex.I_ne_zero hc) (Complex.exp_ne_zero _))
      hQ_char)
  have hid : ∀ z : ℂ, evalDiffPoly P f z * Qf z - (1 + Complex.I) * Qf z + Complex.I = 0 :=
    fun z ↦ by
      rw [hP_eval, hQ_eval]
      linear_combination -Complex.I * exp_mul_add_neg (-Complex.I * z) (Complex.I * z) (by ring)
  exact ⟨nonConstantMeromorphic_ccos, hP_sc, hQ_sc, ⟨dq2, hdq2_in, 3, by simp, by simp [dq2]⟩,
    fun h ↦ by have h0 := h dq2 hdq2_in; simp [dq2] at h0, hP_eval, hQ_eval,
    shareValueCM_of_mul_unit (meromorphic_of_analyticOnNhd hP_an) (meromorphic_of_analyticOnNhd
      hQ_an) (an_cexp Complex.I Complex.I) (fun z ↦ mul_ne_zero Complex.I_ne_zero
      (Complex.exp_ne_zero _)) hunit_I,
    shareValueCM_of_mul_unit (meromorphic_of_analyticOnNhd hP_an) (meromorphic_of_analyticOnNhd
      hQ_an) ((an_cexp 1 Complex.I).congr isOpen_univ fun _ _ ↦ by simp)
      (fun _ ↦ Complex.exp_ne_zero _) hunit_1,
    hineq_c Complex.I_ne_zero, hineq_c one_ne_zero, ici_one_inf, IsSmallErrorMeas.zero _,
    (by filter_upwards [hPI_ne] with z hz; change evalDiffPoly P f z - Complex.I ≠ 0 at hz
        rw [hunit_I z, mul_div_cancel_right₀ _ hz]),
    (by filter_upwards [hP1_ne] with z hz; change evalDiffPoly P f z - 1 ≠ 0 at hz
        rw [hunit_1 z, mul_div_cancel_right₀ _ hz]),
    hid, by omega, hP_upper, hP_lower, hQ_lower, by omega⟩

/-! ### Examples 1.14 and 1.15 -/

private noncomputable def ex14_15_P (z : ℂ) : ℂ := Complex.exp (Complex.I * z)

private noncomputable def ex14_15_Q (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) - 1

private lemma an_ex14_15_Q : AnalyticOnNhd ℂ ex14_15_Q univ :=
  ((an_cexp 1 Complex.I).add (an_cexp 1 (-Complex.I))).congr isOpen_univ (fun _ _ ↦ by simp)
    |>.sub analyticOnNhd_const

private lemma analyticOrderAt_ex14_15_Q (z : ℂ) :
    analyticOrderAt ex14_15_Q z = if ex14_15_Q z = 0 then 1 else 0 := by
  have han := an_ex14_15_Q z (mem_univ z)
  by_cases hz : ex14_15_Q z = 0
  · simp only [hz, ↓reduceIte]
    have hd : HasDerivAt ex14_15_Q
        (Complex.I * (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z))) z :=
      ((((Complex.hasDerivAt_exp _).comp z ((hasDerivAt_id z).const_mul Complex.I)).add
        ((Complex.hasDerivAt_exp _).comp z ((hasDerivAt_id z).const_mul (-Complex.I)))).sub
        (hasDerivAt_const z (1 : ℂ))).congr_deriv (by simp; ring)
    have hd_ne : deriv ex14_15_Q z ≠ 0 := fun hd0 ↦ by
      rw [hd.deriv] at hd0
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left Complex.I_ne_zero)
      have hsum : Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) = 1 :=
        sub_eq_zero.mp hz
      have h4 : (4 : ℂ) = 1 := by
        linear_combination congrArg₂ (· * ·) (by linear_combination hsum + heq :
          2 * Complex.exp (Complex.I * z) = 1) (by linear_combination hsum - heq :
          2 * Complex.exp (-Complex.I * z) = 1) -
          4 * exp_mul_add_neg (Complex.I * z) (-Complex.I * z) (by ring)
      norm_num at h4
    exact han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd_ne
  · simp only [hz, ↓reduceIte]; exact han.analyticOrderAt_eq_zero.mpr hz

private lemma counting_eq_ex14_15_Q (r : ℝ) :
    truncatedOrderCounting 2 ex14_15_Q 0 r = ValueDistribution.logCounting ex14_15_Q 0 r ∧
      truncatedLogCounting ex14_15_Q 0 r = ValueDistribution.logCounting ex14_15_Q 0 r := by
  have hbd : ∀ z : ℂ, 0 ≤ divisor ex14_15_Q univ z ∧ divisor ex14_15_Q univ z ≤ 1 := fun z ↦ by
    rw [an_ex14_15_Q.divisor_apply (mem_univ z), analyticOrderAt_ex14_15_Q z]; split_ifs <;> simp
  have htr2 : (valDivisor ex14_15_Q 0).truncate ((2 : ℕ) : ℤ) (Int.natCast_nonneg 2) =
      (divisor ex14_15_Q univ)⁺ := by
    ext z; rw [Function.locallyFinsuppWithin.truncate_apply, valDivisor_zero,
      Function.locallyFinsuppWithin.posPart_apply, posPart_def]; obtain ⟨_, _⟩ := hbd z; omega
  have htr1 : (divisor ex14_15_Q univ)⁺.truncate₁ = (divisor ex14_15_Q univ)⁺ := by
    ext z; rw [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.posPart_apply, posPart_def]; obtain ⟨_, _⟩ := hbd z; omega
  exact ⟨by rw [truncatedOrderCounting_def, htr2, ValueDistribution.logCounting_zero],
    by rw [truncatedLogCounting_zero, htr1, ValueDistribution.logCounting_zero]⟩

private lemma logCounting_ex14_15_Q_ge {r : ℝ} (hr : 4 * Real.pi ≤ r) :
    (r / Real.pi - 8 / 3) * Real.log 2 ≤ ValueDistribution.logCounting ex14_15_Q 0 r := by
  have hpi := Real.pi_pos; let ρ : ℝ := r / 2
  let N : ℕ := Nat.floor ((ρ - Real.pi / 3) / (2 * Real.pi))
  let zpt : ℝ → ℤ → ℂ := fun σ n ↦ ((2 * (n : ℝ) * Real.pi + σ * (Real.pi / 3) : ℝ) : ℂ)
  let s : Finset ℂ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (zpt 1) ∪
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (zpt (-1))
  have hinj : ∀ σ : ℝ, Function.Injective (zpt σ) := fun σ m n h ↦ by
    have hre := congrArg Complex.re h; simp only [zpt, Complex.ofReal_re] at hre
    have heq := mul_right_cancel₀ hpi.ne' (by linarith : 2 * (m : ℝ) * Real.pi = 2 * n * Real.pi)
    exact_mod_cast (by linarith : (m : ℝ) = n)
  have hdisj : Disjoint ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (zpt 1))
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (zpt (-1))) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hz2
    have hre := congrArg Complex.re hn; simp only [zpt, Complex.ofReal_re] at hre
    have hm := mul_right_cancel₀ hpi.ne' (by
      linarith : (2 * (m : ℝ) - 2 * n + 2 / 3) * Real.pi = 0 * Real.pi)
    have hint : (3 * (m - n) : ℤ) = -1 := by exact_mod_cast (by linarith : 3 * ((m : ℝ) - n) = -1)
    omega
  have hs_card : r / Real.pi - 8 / 3 ≤ (s.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (hinj 1),
      Finset.card_image_of_injective _ (hinj (-1)), Int.card_Icc]
    have hfl := mul_lt_mul_of_pos_left (Nat.sub_one_lt_floor ((ρ - Real.pi / 3) / (2 * Real.pi)))
      (by positivity : 0 < 4 * Real.pi)
    have hcast : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℝ) = 2 * (N : ℝ) + 1 := by
      exact_mod_cast (by omega : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1)
    have hdiv : ((ρ - Real.pi / 3) / (2 * Real.pi)) * (4 * Real.pi) =
        2 * ρ - 2 * Real.pi / 3 := by field_simp [hpi.ne']; ring
    have hrp : (r / Real.pi - 8 / 3) * Real.pi = r - 8 / 3 * Real.pi := by field_simp [hpi.ne']
    have h2rho : 2 * ρ = r := by dsimp [ρ]; ring
    push_cast [hcast]; rw [← two_mul]
    exact le_of_mul_le_mul_right (by linarith : (r / Real.pi - 8 / 3) * Real.pi ≤ _) hpi
  have hs_ball : ∀ z ∈ s, ‖z‖ ≤ ρ := fun z hz ↦ by
    have h2N : 2 * (N : ℝ) * Real.pi + Real.pi / 3 ≤ ρ := by
      have hm := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (by
        dsimp [ρ]; linarith [Real.pi_gt_three]) (by positivity) :
        0 ≤ (ρ - Real.pi / 3) / (2 * Real.pi))) (by positivity : 0 ≤ 2 * Real.pi)
      rw [div_mul_cancel₀ _ (by positivity)] at hm; linarith
    have hmem : ∀ {σ : ℝ} {n : ℤ}, σ = 1 ∨ σ = -1 → n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        ‖zpt σ n‖ ≤ ρ := fun {σ n} hσ hn ↦ by
      rw [Finset.mem_Icc] at hn; rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hn1 : -(N : ℝ) ≤ n := by exact_mod_cast hn.1
      have hn2 : (n : ℝ) ≤ N := by exact_mod_cast hn.2
      rcases hσ with rfl | rfl <;> constructor <;> nlinarith [hpi]
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz1; exact hmem (Or.inl rfl) hn
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz2; exact hmem (Or.inr rfl) hn
  have hs_pos : ∀ z ∈ s, 1 ≤ divisor ex14_15_Q univ z := fun z hz ↦ by
    have hex : ∀ x : ℝ, ex14_15_Q (x : ℂ) = ((2 * Real.cos x - 1 : ℝ) : ℂ) := fun x ↦ by
      dsimp [ex14_15_Q]; have h2c : Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) =
        2 * Complex.cos x := by simpa [mul_comm, neg_mul] using (Complex.two_cos (x : ℂ)).symm
      rw [h2c, ← Complex.ofReal_cos]; push_cast; ring
    have hzpt : ∀ {σ : ℝ} {n : ℤ}, σ = 1 ∨ σ = -1 → ex14_15_Q (zpt σ n) = 0 := fun {σ n} hσ ↦ by
      rcases hσ with rfl | rfl <;> rw [hex]
      · rw [show 2 * (n : ℝ) * Real.pi + 1 * (Real.pi / 3) = Real.pi / 3 + n * (2 * Real.pi)
          by ring, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_three]; norm_num
      · rw [show 2 * (n : ℝ) * Real.pi + (-1) * (Real.pi / 3) = -(Real.pi / 3) +
          n * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_neg,
          Real.cos_pi_div_three]; norm_num
    have hqz : ex14_15_Q z = 0 := by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1; exact hzpt (Or.inl rfl)
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz2; exact hzpt (Or.inr rfl)
    rw [an_ex14_15_Q.divisor_apply (mem_univ z), analyticOrderAt_ex14_15_Q z]; simp [hqz]
  have hbd := card_subset_le_logCounting_zero (ρ := ρ) (r := r)
    (by dsimp [ρ]; linarith [Real.pi_gt_three]) (by dsimp [ρ]; linarith [Real.pi_gt_three])
    hs_ball hs_pos
  rw [show r / ρ = 2 by dsimp [ρ]; field_simp [show r ≠ 0 by linarith]] at hbd
  exact (mul_le_mul_of_nonneg_right hs_card (Real.log_pos one_lt_two).le).trans hbd

private lemma characteristic_ex14_15_Q_le {r : ℝ} (hr : 1 ≤ r) :
    characteristic ex14_15_Q ⊤ r ≤ 2 * r / Real.pi + 2 * Real.log 2 := by
  have hm1 : Meromorphic (fun z : ℂ ↦ Complex.exp (Complex.I * z)) :=
    meromorphic_of_analyticOnNhd ((an_cexp 1 Complex.I).congr isOpen_univ fun _ _ ↦ by simp)
  have hm2 : Meromorphic (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) :=
    meromorphic_of_analyticOnNhd ((an_cexp 1 (-Complex.I)).congr isOpen_univ fun _ _ ↦ by simp)
  have hadd := characteristic_add_top_le hm1 hm2 hr
  have hshift := abs_characteristic_sub_characteristic_shift_le
    (a₀ := (1 : ℂ)) (hm1.add hm2) (r := r)
  simp only [norm_one, Real.posLog_one, zero_add] at hshift
  rw [show (fun x ↦ ((fun z ↦ Complex.exp (Complex.I * z)) +
    fun z ↦ Complex.exp (-Complex.I * z)) x - (1 : ℂ)) = ex14_15_Q from rfl] at hshift
  have hc1 : characteristic (fun z : ℂ ↦ Complex.exp (Complex.I * z)) ⊤ r = r / Real.pi := by
    simpa using characteristic_cexp_mul_I_top 1 (zero_le_one.trans hr)
  have hc2 : characteristic (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) ⊤ r = r / Real.pi := by
    rw [show (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) =
        fun z : ℂ ↦ Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * z) from by ext z; push_cast; ring_nf,
      characteristic_cexp_mul_I_top (-1) (zero_le_one.trans hr), abs_neg, abs_one, one_mul]
  have h2r : r / Real.pi + r / Real.pi = 2 * r / Real.pi := by ring
  linarith [(abs_le.mp hshift).1]

private lemma ex14_15_core (f : ℂ → ℂ) :
    ShareValueIM (1 : ℂ) ex14_15_P ex14_15_Q ∧
      (fun z ↦ (ex14_15_Q z - 1) / (ex14_15_P z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ (Complex.exp (Complex.I * z) - 1) / Complex.exp (Complex.I * z)) ∧
      (¬ ∃ c : ℂ, c ≠ 0 ∧
        (fun z ↦ ex14_15_Q z - 1) =ᶠ[codiscrete ℂ] fun z ↦ c * (ex14_15_P z - 1)) ∧
      (∀ lam : ℂ, NonConstantMeromorphic (fun z ↦ ex14_15_P z * ex14_15_Q z - lam * ex14_15_Q z)) ∧
      (∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
        ∀ S : ℝ → ℝ, IsSmallErrorMeas ex14_15_Q S → ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 ex14_15_Q 0 r +
            2 * truncatedLogCounting ex14_15_Q 0 r +
            truncatedLogCounting (deriv (fun z ↦ ex14_15_P z / (1 : ℂ))) 0 r +
            reducedCountingNeVal (deriv (fun z ↦ ex14_15_P z / (1 : ℂ)))
              (fun z ↦ ex14_15_P z / (1 : ℂ)) 0 0 r <
            lam * characteristic ex14_15_Q ⊤ r + S r) := by
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ ex14_15_P z - 1) univ :=
    ((an_cexp 1 Complex.I).congr isOpen_univ fun _ _ ↦ by simp [ex14_15_P]).sub
      analyticOnNhd_const
  have hQ_fac : ∀ z : ℂ, ex14_15_Q z - 1 =
      Complex.exp (-Complex.I * z) * (ex14_15_P z - 1) ^ 2 := fun z ↦ by
    dsimp [ex14_15_P, ex14_15_Q]
    linear_combination (2 - Complex.exp (Complex.I * z)) *
      exp_mul_add_neg (-Complex.I * z) (Complex.I * z) (by ring)
  have hP1_ne := codiscrete_ne_zero_of_an hg_an (z := Real.pi)
    (by dsimp [ex14_15_P]; rw [cexp_I_pi]; norm_num)
  have hratio : (fun z ↦ (ex14_15_Q z - 1) / (ex14_15_P z - 1)) =ᶠ[codiscrete ℂ]
      fun z ↦ (Complex.exp (Complex.I * z) - 1) / Complex.exp (Complex.I * z) := by
    filter_upwards [hP1_ne] with z hz; rw [hQ_fac z]; dsimp [ex14_15_P] at hz ⊢
    rw [sq, mul_div_assoc, mul_div_cancel_right₀ _ hz,
      show -Complex.I * z = -(Complex.I * z) by ring, Complex.exp_neg, inv_mul_eq_div]
  have hnoc : ¬ ∃ c : ℂ, c ≠ 0 ∧
      (fun z ↦ ex14_15_Q z - 1) =ᶠ[codiscrete ℂ] fun z ↦ c * (ex14_15_P z - 1) := by
    rintro ⟨c, _, hc⟩
    have hdiff : (fun z ↦ (ex14_15_Q z - 1) - c * (ex14_15_P z - 1)) =ᶠ[codiscrete ℂ]
        fun _ ↦ (0 : ℂ) := hc.mono fun z hz ↦ sub_eq_zero.mpr hz
    have hcont : Continuous (fun z ↦ (ex14_15_Q z - 1) - c * (ex14_15_P z - 1)) :=
      ((continuousOn_univ.mp an_ex14_15_Q.continuousOn).sub continuous_const).sub
        (continuous_const.mul (continuousOn_univ.mp hg_an.continuousOn))
    have hpi := eq_of_eventuallyEq_codiscrete_const hdiff (z₀ := Real.pi) hcont.continuousAt
    have hpi2 := eq_of_eventuallyEq_codiscrete_const hdiff (z₀ := Real.pi / 2) hcont.continuousAt
    dsimp [ex14_15_P, ex14_15_Q] at hpi hpi2
    rw [cexp_I_pi, cexp_neg_I_pi] at hpi; rw [cexp_I_pi_div_two, cexp_neg_I_pi_div_two] at hpi2
    rw [(by linear_combination hpi / 2 : c = 2)] at hpi2
    have him := congr_arg Complex.im hpi2; norm_num at him
  have hnonconst : ∀ lam : ℂ, NonConstantMeromorphic
      (fun z ↦ ex14_15_P z * ex14_15_Q z - lam * ex14_15_Q z) := fun lam ↦ by
    let g : ℂ → ℂ := fun z ↦ ex14_15_P z * ex14_15_Q z - lam * ex14_15_Q z
    have han_g : AnalyticOnNhd ℂ g univ := (((an_cexp 1 Complex.I).congr isOpen_univ
      fun _ _ ↦ by simp [ex14_15_P]).mul an_ex14_15_Q).sub (analyticOnNhd_const.mul an_ex14_15_Q)
    by_cases h02 : g 0 = g (Real.pi / 2)
    · refine nonConstantMeromorphic_of_values (meromorphic_of_analyticOnNhd han_g)
        (han_g 0 (mem_univ 0)) (han_g Real.pi (mem_univ Real.pi)) fun h0p ↦ ?_
      change g 0 = g Real.pi at h0p
      dsimp [g, ex14_15_P, ex14_15_Q] at h02 h0p
      rw [cexp_I_pi_div_two, cexp_neg_I_pi_div_two] at h02; rw [cexp_I_pi, cexp_neg_I_pi] at h0p
      norm_num at h02 h0p
      have him := congr_arg Complex.im (by linear_combination -2 * h02 + h0p :
        (0 : ℂ) = 2 * (1 + Complex.I) + 2)
      norm_num at him
    · exact nonConstantMeromorphic_of_values (meromorphic_of_analyticOnNhd han_g)
        (han_g 0 (mem_univ 0)) (han_g (Real.pi / 2) (mem_univ (Real.pi / 2))) h02
  refine ⟨shareValueIM_unit_mul_sq (meromorphic_of_analyticOnNhd hg_an)
    ((an_cexp 1 (-Complex.I)).congr isOpen_univ fun _ _ ↦ by simp)
    (fun _ ↦ Complex.exp_ne_zero _) (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall hQ_fac), hratio, hnoc, hnonconst, fun lam hlam I hI S hS hineq ↦ ?_⟩
  set ε : ℝ := (1 - lam) / 2; set μ : ℝ := lam + ε
  have hε : 0 < ε := by dsimp [ε]; linarith [hlam.2]
  have hμ_pos : 0 < μ := by dsimp [μ, ε]; linarith [hlam.1, hlam.2]
  have hμ_lt : μ < 1 := by dsimp [μ, ε]; linarith [hlam.2]
  set δ : ℝ := (3 * Real.log 2 - 2 * μ) / Real.pi
  have hδ : 0 < δ := div_pos (by linarith [Real.log_two_gt_d9]) Real.pi_pos
  rw [isSmallErrorMeas_def] at hS; obtain ⟨E, _, hE_lt, hS_bd⟩ := hS
  obtain ⟨r, ⟨hrI, hrE⟩, hr4pi, hrS, hrlin⟩ :=
    ((exists_frequently_mem_diff_of_infinite_measure hI hE_lt).and_eventually
      ((eventually_ge_atTop (4 * Real.pi)).and ((hS_bd ε hε).and
        ((Tendsto.const_mul_atTop hδ tendsto_id).eventually_gt_atTop
          (8 * Real.log 2 + μ * (2 * Real.log 2)))))).exists
  dsimp only [id] at hrlin; have hr1 : 1 ≤ r := by linarith [Real.pi_gt_three]
  have h_ineq := hineq r hrI
  have h_nn : 0 ≤ truncatedLogCounting f ⊤ r ∧
      0 ≤ truncatedLogCounting (deriv (fun z ↦ ex14_15_P z / (1 : ℂ))) 0 r :=
    ⟨truncatedLogCounting_nonneg hr1, truncatedLogCounting_nonneg hr1⟩
  have h_nn4 : 0 ≤ reducedCountingNeVal (deriv (fun z ↦ ex14_15_P z / (1 : ℂ)))
      (fun z ↦ ex14_15_P z / (1 : ℂ)) 0 0 r := by
    rw [reducedCountingNeVal_def]; exact Function.locallyFinsuppWithin.logCounting_truncate_nonneg
      (filterDivisor_nonneg (valDivisor_nonneg _ _) _) hr1
  obtain ⟨hcnt1, hcnt2⟩ := counting_eq_ex14_15_Q r
  have hlog_ge := logCounting_ex14_15_Q_ge hr4pi
  have hRHS : lam * characteristic ex14_15_Q ⊤ r + S r ≤
      μ * (2 * r / Real.pi) + μ * (2 * Real.log 2) := by
    dsimp [μ]; nlinarith [characteristic_ex14_15_Q_le hr1, (abs_le.mp (hrS hrE)).2]
  have hmul : 3 * ((r / Real.pi - 8 / 3) * Real.log 2) =
      3 * Real.log 2 * (r / Real.pi) - 8 * Real.log 2 := by ring
  have hδr : δ * r = 3 * Real.log 2 * (r / Real.pi) - μ * (2 * r / Real.pi) := by
    dsimp [δ]; ring
  rw [hcnt1, hcnt2] at h_ineq; linarith

/-! ### Example 1.14 -/

/-- Formalization of Example 1.14 (`\label{ex1.14}`, `main.tex:161`). -/
theorem ex1_14 :
    let f : ℂ → ℂ := Complex.sin
    let P : MvPolynomial (Fin 2) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 0 + MvPolynomial.X 1
    let Q : MvPolynomial (Fin 2) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ (2 : ℂ)) * MvPolynomial.X 1 -
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    let Qf : ℂ → ℂ := evalDiffPoly Q f
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ evalDiffPoly P f = (fun z ↦ Complex.exp (Complex.I * z)) ∧
      Qf = (fun z ↦ Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) - 1) ∧
      ShareValueIM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ (Complex.exp (Complex.I * z) - 1) / Complex.exp (Complex.I * z)) ∧
      (¬ ∃ c : ℂ, c ≠ 0 ∧ (fun z ↦ Qf z - 1) =ᶠ[codiscrete ℂ]
        fun z ↦ c * (evalDiffPoly P f z - 1)) ∧
      (∀ lam : ℂ, NonConstantMeromorphic (fun z ↦ evalDiffPoly P f z * Qf z - lam * Qf z)) ∧
      (∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
        ∀ S : ℝ → ℝ, IsSmallErrorMeas Qf S → ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
            2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
            reducedCountingNeVal (deriv F1) F1 0 0 r < lam * characteristic Qf ⊤ r + S r) := by
  intro f P Q Qf F1
  have hP_eval : evalDiffPoly P f = ex14_15_P := by
    ext z; simp only [P, f, ex14_15_P, evalDiffPoly_add, evalDiffPoly_mul, evalDiffPoly_C,
      evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, id1_sin]
    rw [show Complex.I * z = z * Complex.I by ring, Complex.exp_mul_I]; ring
  have hQ_eval : Qf = ex14_15_Q := by
    ext z; simp only [Qf, Q, f, ex14_15_Q, evalDiffPoly_sub, evalDiffPoly_add, evalDiffPoly_mul,
      evalDiffPoly_pow, evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one,
      iteratedDeriv_zero, id1_sin]
    rw [show Complex.I * z = z * Complex.I by ring, show -Complex.I * z = (-z) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    linear_combination -Complex.sin_sq_add_cos_sq z
  have hP_sc := isSmall_of_map nonConstantMeromorphic_csin P (MvPolynomial.C Complex.I *
    MvPolynomial.X 0 + MvPolynomial.X 1) (z₀ := 0) (by rw [hP_eval]; dsimp [ex14_15_P]; norm_num)
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_csin Q (MvPolynomial.C 2 * MvPolynomial.X 1 -
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) (z₀ := 0) (by
      change Qf 0 ≠ 0; rw [hQ_eval]; dsimp [ex14_15_Q]; norm_num)
  let dq1 : Fin 2 →₀ ℕ := Finsupp.single 1 1; let dq2 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let dq3 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hQ_mon : Q = MvPolynomial.monomial dq1 (fun _ ↦ 2) + MvPolynomial.monomial dq2 (-1) +
      MvPolynomial.monomial dq3 (-1) := by
    simp only [Q, dq1, dq2, dq3, sub_eq_add_neg, neg_add, MvPolynomial.X,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_pow, monomial_smul_single,
      neg_monomial_eq, one_pow, mul_one, add_assoc]
  have hdq1_in : dq1 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dq2 dq1 0 _ _ (by simp [dq2, dq1]),
      if_fne dq3 dq1 1 _ _ (by simp [dq3, dq1]), add_zero]; norm_num
  obtain ⟨hshare, hratio, hnoc, hnonconst, hnot_ineq⟩ := ex14_15_core f
  rw [← hP_eval, ← hQ_eval] at hshare hratio hnoc hnonconst hnot_ineq
  exact ⟨nonConstantMeromorphic_csin, hP_sc, hQ_sc, ⟨dq1, hdq1_in, 1, by simp, by simp [dq1]⟩,
    hP_eval, hQ_eval, hshare, hratio, hnoc, hnonconst, hnot_ineq⟩

/-! ### Example 1.15 -/

/-- Formalization of Example 1.15 (`\label{ex1.15}`, `main.tex:162`). -/
theorem ex1_15 :
    let f : ℂ → ℂ := Complex.cos
    let P : MvPolynomial (Fin 3) (ℂ → ℂ) :=
      MvPolynomial.X 0 - MvPolynomial.C (fun _ ↦ Complex.I) * MvPolynomial.X 1
    let Q : MvPolynomial (Fin 3) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ (2 : ℂ)) * MvPolynomial.X 0 -
        (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2)
    let Qf : ℂ → ℂ := evalDiffPoly Q f
    let F1 : ℂ → ℂ := fun z ↦ evalDiffPoly P f z / (1 : ℂ)
    NonConstantMeromorphic f ∧ IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ evalDiffPoly P f = (fun z ↦ Complex.exp (Complex.I * z)) ∧
      Qf = (fun z ↦ Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) - 1) ∧
      ShareValueIM (1 : ℂ) (evalDiffPoly P f) Qf ∧
      (fun z ↦ (Qf z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun z ↦ (Complex.exp (Complex.I * z) - 1) / Complex.exp (Complex.I * z)) ∧
      (¬ ∃ c : ℂ, c ≠ 0 ∧ (fun z ↦ Qf z - 1) =ᶠ[codiscrete ℂ]
        fun z ↦ c * (evalDiffPoly P f z - 1)) ∧
      (∀ lam : ℂ, NonConstantMeromorphic (fun z ↦ evalDiffPoly P f z * Qf z - lam * Qf z)) ∧
      (∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
        ∀ S : ℝ → ℝ, IsSmallErrorMeas Qf S → ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r + truncatedOrderCounting 2 Qf 0 r +
            2 * truncatedLogCounting Qf 0 r + truncatedLogCounting (deriv F1) 0 r +
            reducedCountingNeVal (deriv F1) F1 0 0 r < lam * characteristic Qf ⊤ r + S r) := by
  intro f P Q Qf F1
  have hP_eval : evalDiffPoly P f = ex14_15_P := by
    ext z; simp only [P, f, ex14_15_P, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_C,
      evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, id1_cos]
    rw [show Complex.I * z = z * Complex.I by ring, Complex.exp_mul_I]; ring
  have hQ_eval : Qf = ex14_15_Q := by
    ext z; simp only [Qf, Q, f, ex14_15_Q, evalDiffPoly_sub, evalDiffPoly_add, evalDiffPoly_mul,
      evalDiffPoly_pow, evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      iteratedDeriv_zero, id1_cos, id2_cos]
    rw [show Complex.I * z = z * Complex.I by ring, show -Complex.I * z = (-z) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    linear_combination -Complex.sin_sq_add_cos_sq z
  have hP_sc := isSmall_of_map nonConstantMeromorphic_ccos P (MvPolynomial.X 0 -
    MvPolynomial.C Complex.I * MvPolynomial.X 1) (z₀ := 0) (by
      rw [hP_eval]; dsimp [ex14_15_P]; norm_num)
  have hQ_sc := isSmall_of_map nonConstantMeromorphic_ccos Q (MvPolynomial.C 2 * MvPolynomial.X 0 -
    (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2)) (z₀ := 0) (by
      change Qf 0 ≠ 0; rw [hQ_eval]; dsimp [ex14_15_Q]; norm_num)
  let dq1 : Fin 3 →₀ ℕ := Finsupp.single 0 1; let dq2 : Fin 3 →₀ ℕ := Finsupp.single 1 2
  let dq3 : Fin 3 →₀ ℕ := Finsupp.single 2 2
  have hQ_mon : Q = MvPolynomial.monomial dq1 (fun _ ↦ 2) + MvPolynomial.monomial dq2 (-1) +
      MvPolynomial.monomial dq3 (-1) := by
    simp only [Q, dq1, dq2, dq3, sub_eq_add_neg, neg_add, MvPolynomial.X,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_pow, monomial_smul_single,
      neg_monomial_eq, one_pow, mul_one, add_assoc]
  have hdq2_in : dq2 ∈ Q.support := mem_support_of_coeff0 <| by
    rw [hQ_mon]; simp only [coeff_add0, coeff_mon0, if_fne dq1 dq2 0 _ _ (by simp [dq1, dq2]),
      if_fne dq3 dq2 2 _ _ (by simp [dq3, dq2]), zero_add, add_zero, Pi.neg_apply, Pi.one_apply]
    norm_num
  obtain ⟨hshare, hratio, hnoc, hnonconst, hnot_ineq⟩ := ex14_15_core f
  rw [← hP_eval, ← hQ_eval] at hshare hratio hnoc hnonconst hnot_ineq
  exact ⟨nonConstantMeromorphic_ccos, hP_sc, hQ_sc, ⟨dq2, hdq2_in, 1, by simp, by simp [dq2]⟩,
    hP_eval, hQ_eval, hshare, hratio, hnoc, hnonconst, hnot_ineq⟩

end Papers.arxiv_1608_02543
