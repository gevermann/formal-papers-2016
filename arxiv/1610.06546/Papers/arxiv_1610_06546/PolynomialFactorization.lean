module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Isaac L. Chuang,
   "Hamiltonian Simulation by Qubitization", arXiv:1610.06546, https://arxiv.org/abs/1610.06546,
   DOI: https://doi.org/10.22331/q-2019-07-12-163. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Real Polynomial Sum-of-Two-Squares and Fejér–Riesz Factorization

Self-contained polynomial spectral factorization tools supporting Sections 4.1–4.2 of Guang Hao Low
and Isaac L. Chuang, *"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`).

## Main results

* `nonneg_real_poly_eq_sum_two_squares`: every real polynomial nonnegative on `ℝ` is a sum of two
  real polynomial squares.
* `fejer_riesz_real_poly_Icc`: every real polynomial `Q` nonnegative on `[0, 1]` factors as
  `Q(cos²(θ/2)) = ‖q(e^{iθ})‖²` for a real polynomial `q` with `q.natDegree ≤ Q.natDegree`.
* `fejer_riesz_even_trig`: every nonnegative even trigonometric polynomial `∑ c_k cos(kθ)` factors
  as `B(θ)² + D(θ)²` with real degree-`≤ M` cosine polynomial `B` and sine polynomial `D`.
-/

public section

open scoped ComplexConjugate Polynomial

namespace Papers.arxiv_1610_06546

section RealPolynomialFactorization

/-- Dividing a real polynomial `p` with a non-real complex root `z` (`z.im ≠ 0`) by the real
irreducible quadratic `(X - a)² + b²` (`a = z.re`, `b = z.im`) leaves zero remainder. -/
private theorem dvd_quadratic_of_isRoot_complex {p : ℝ[X]} {z : ℂ}
    (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z) (him : z.im ≠ 0) :
    ((Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)) ∣ p := by
  let d : ℝ[X] := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
  have hd_monic : d.Monic := by
    have hX : ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).Monic :=
      (Polynomial.monic_X_sub_C z.re).pow 2
    have hdeg_lt : (Polynomial.C (z.im ^ 2) : ℝ[X]).degree <
        ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree := by
      have hd2 : ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree = 2 := by
        rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; rfl
      rw [hd2]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact hX.add_of_left hdeg_lt
  have hd_deg : d.natDegree = 2 := by
    have hdeg : d.degree = 2 := by
      have hd2 : ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree = 2 := by
        rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; rfl
      have hlt : (Polynomial.C (z.im ^ 2) : ℝ[X]).degree <
          ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree := by
        rw [hd2]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hd2]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  let r : ℝ[X] := p %ₘ d
  have hdiv : p = r + d * (p /ₘ d) := (Polynomial.modByMonic_add_div p d).symm
  have hr_deg : r.degree < 2 := by
    have hlt := Polynomial.degree_modByMonic_lt p hd_monic
    have hd2 : d.degree = 2 :=
      (Polynomial.degree_eq_natDegree hd_monic.ne_zero).trans (by simp [hd_deg])
    rwa [hd2] at hlt
  have hr_eq' : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hge : (2 : WithBot ℕ) ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
        exact_mod_cast (show 2 ≤ k + 2 by omega)
      have h0 : r.coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg hge)
      rw [h0]
      simp
  have hd_z : (d.map (algebraMap ℝ ℂ)).eval z = 0 := by
    simp only [d, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hzr : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [show (algebraMap ℝ ℂ) z.re = (z.re : ℂ) from rfl,
      show (algebraMap ℝ ℂ) (z.im ^ 2) = ((z.im ^ 2 : ℝ) : ℂ) from rfl, hzr]
    push_cast
    linear_combination (z.im : ℂ) ^ 2 * Complex.I_sq
  have hr_z : (r.map (algebraMap ℝ ℂ)).eval z = 0 := by
    have hpz : (p.map (algebraMap ℝ ℂ)).eval z = 0 := hz
    rw [hdiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hd_z, zero_mul, add_zero] at hpz
    exact hpz
  rw [hr_eq'] at hr_z
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hr_z
  have hc1 : r.coeff 1 = 0 := by
    have him0 := congr_arg Complex.im hr_z
    simp only [Complex.add_im, Complex.mul_im, Complex.zero_im] at him0
    have hre_map : ∀ t : ℝ, ((algebraMap ℝ ℂ) t).im = 0 := fun _ => rfl
    have hre_map' : ∀ t : ℝ, ((algebraMap ℝ ℂ) t).re = t := fun _ => rfl
    rw [hre_map, hre_map, hre_map', zero_mul, add_zero, zero_add] at him0
    exact (mul_eq_zero.mp him0).resolve_right him
  have hc0 : r.coeff 0 = 0 := by
    rw [hc1, RingHom.map_zero, zero_mul, add_zero] at hr_z
    exact Complex.ofReal_eq_zero.mp hr_z
  have hr0 : r = 0 := by rw [hr_eq', hc0, hc1]; simp
  refine ⟨p /ₘ d, ?_⟩
  nth_rw 1 [hdiv]
  rw [hr0, zero_add]

/-- If a real polynomial `p` is nonnegative on an open interval `(a, b)` and vanishes at an
interior point `r ∈ (a, b)`, then `(X - C r)² ∣ p`. -/
private theorem sq_sub_dvd_of_nonneg_Ioo {p : ℝ[X]} {a b r : ℝ} (har : a < r) (hrb : r < b)
    (hnonneg : ∀ x, a < x → x < b → 0 ≤ p.eval x) (hr0 : p.eval r = 0) :
    (Polynomial.X - Polynomial.C r) ^ 2 ∣ p := by
  have hdvd1 : Polynomial.X - Polynomial.C r ∣ p := Polynomial.dvd_iff_isRoot.mpr hr0
  rcases hdvd1 with ⟨q, hq⟩
  have hqr : q.eval r = 0 := by
    by_contra hne
    have hcont : ContinuousAt (fun x => q.eval x) r := q.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (|q.eval r| / 2) (by positivity)
    let t : ℝ := min (δ / 2) (min ((r - a) / 2) ((b - r) / 2))
    have ht_pos : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht_lt_ra : t < r - a :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have ht_lt_br : t < b - r :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hdist : dist (r + t) r < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]; exact ht_lt_δ
      have hclose := hδ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      have hq_neg : q.eval (r + t) < 0 := by
        have habs : |q.eval r| = -q.eval r := abs_of_neg hneg
        linarith
      have hp_nonneg : 0 ≤ p.eval (r + t) := hnonneg (r + t) (by linarith) (by linarith)
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hp_nonneg
      nlinarith
    · have hdist : dist (r - t) r < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]; exact ht_lt_δ
      have hclose := hδ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      have hq_pos : 0 < q.eval (r - t) := by
        have habs : |q.eval r| = q.eval r := abs_of_pos hpos
        linarith
      have hp_nonneg : 0 ≤ p.eval (r - t) := hnonneg (r - t) (by linarith) (by linarith)
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hp_nonneg
      nlinarith
  obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
  refine ⟨q2, ?_⟩
  rw [hq, hq2, sq, mul_assoc]

/-- Every real polynomial nonnegative on all of `ℝ` is a sum of squares of two real polynomials. -/
theorem nonneg_real_poly_eq_sum_two_squares (p : ℝ[X]) (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ U V : ℝ[X], p = U ^ 2 + V ^ 2 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p hp with
  | ind n ih =>
    by_cases h0 : p = 0
    · exact ⟨0, 0, by simp [h0]⟩
    by_cases hdeg0 : n = 0
    · rw [hdeg0] at hn
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : 0 ≤ p.coeff 0 := by
        have h := hp 0
        rw [hpC, Polynomial.eval_C] at h
        exact h
      refine ⟨Polynomial.C (Real.sqrt (p.coeff 0)), 0, ?_⟩
      nth_rw 1 [hpC]
      rw [zero_pow two_ne_zero, add_zero, ← Polynomial.C_pow, Real.sq_sqrt hc0]
    · have hpos_deg : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
        have hmap_deg : (p.map (algebraMap ℝ ℂ)).natDegree = n := by
          rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hn]
        have hmap_ne : p.map (algebraMap ℝ ℂ) ≠ 0 := fun hm =>
          h0 (Polynomial.map_injective (algebraMap ℝ ℂ) (fun _ _ h => Complex.ofReal_injective h)
            (hm.trans (Polynomial.map_zero _).symm))
        rw [Polynomial.degree_eq_natDegree hmap_ne, hmap_deg]
        exact_mod_cast Nat.pos_of_ne_zero hdeg0
      obtain ⟨z, hz⟩ := Complex.exists_root hpos_deg
      by_cases him : z.im = 0
      · have hzR : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
        have hr0 : p.eval z.re = 0 := by
          have h : (algebraMap ℝ ℂ) (p.eval z.re) = 0 := by
            rw [← Polynomial.eval_map_apply (f := algebraMap ℝ ℂ)]
            rw [Polynomial.IsRoot, hzR] at hz
            exact hz
          exact Complex.ofReal_eq_zero.mp h
        obtain ⟨q, hq⟩ := sq_sub_dvd_of_nonneg_Ioo (a := z.re - 1) (b := z.re + 1)
          (by linarith) (by linarith) (fun x _ _ => hp x) hr0
        have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact h0 hq
        have hsq_ne : (Polynomial.X - Polynomial.C z.re) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero z.re)
        have hq_deg : q.natDegree < n := by
          have hdeg : p.natDegree = ((Polynomial.X - Polynomial.C z.re) ^ 2).natDegree +
              q.natDegree := by
            rw [hq, Polynomial.natDegree_mul hsq_ne hq_ne]
          have h2 : ((Polynomial.X - Polynomial.C z.re) ^ 2).natDegree = 2 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
          omega
        have hq_nonneg : ∀ x : ℝ, 0 ≤ q.eval x := by
          intro x
          by_cases hxr : x = z.re
          · subst hxr
            by_contra hneg
            push Not at hneg
            have hcont := q.continuous.continuousAt (x := z.re)
            rw [Metric.continuousAt_iff] at hcont
            obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-q.eval z.re / 2) (by linarith)
            have hdist : dist (z.re + δ / 2) z.re < δ := by
              rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
            have hclose := hδ hdist
            rw [Real.dist_eq, abs_lt] at hclose
            have hq_neg : q.eval (z.re + δ / 2) < 0 := by linarith
            have hp_nn := hp (z.re + δ / 2)
            rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hp_nn
            nlinarith [sq_pos_of_pos (show 0 < δ / 2 by linarith)]
          · have hp_nn := hp x
            rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hp_nn
            have hpos_sq : 0 < (x - z.re) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
            exact nonneg_of_mul_nonneg_right hp_nn hpos_sq
        obtain ⟨U, V, hUV⟩ := ih q.natDegree hq_deg q hq_nonneg rfl
        refine ⟨(Polynomial.X - Polynomial.C z.re) * U, (Polynomial.X - Polynomial.C z.re) * V, ?_⟩
        rw [hq, hUV]
        ring
      · obtain ⟨q, hq⟩ := dvd_quadratic_of_isRoot_complex hz him
        let d : ℝ[X] := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
        have hd_pos : ∀ x : ℝ, 0 < d.eval x := fun x => by
          simp only [d, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          nlinarith [sq_nonneg (x - z.re), sq_pos_of_ne_zero him]
        have hd_ne : d ≠ 0 := by
          intro hd0; have := hd_pos 0; rw [hd0, Polynomial.eval_zero] at this
          exact lt_irrefl 0 this
        have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact h0 hq
        have hd_deg : d.natDegree = 2 := by
          have h2 : ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree = 2 := by
            rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; rfl
          have hlt : (Polynomial.C (z.im ^ 2) : ℝ[X]).degree <
              ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree := by
            rw [h2]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          exact Polynomial.natDegree_eq_of_degree_eq_some
            (by rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, h2]; rfl)
        have hq_deg : q.natDegree < n := by
          have hdeg : p.natDegree = d.natDegree + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul hd_ne hq_ne]
          omega
        have hq_nonneg : ∀ x : ℝ, 0 ≤ q.eval x := fun x => by
          have hp_nn := hp x
          rw [hq, Polynomial.eval_mul] at hp_nn
          exact nonneg_of_mul_nonneg_right hp_nn (hd_pos x)
        obtain ⟨U, V, hUV⟩ := ih q.natDegree hq_deg q hq_nonneg rfl
        refine ⟨(Polynomial.X - Polynomial.C z.re) * U - Polynomial.C z.im * V,
          (Polynomial.X - Polynomial.C z.re) * V + Polynomial.C z.im * U, ?_⟩
        rw [hq, hUV]
        have hC2 : Polynomial.C (z.im ^ 2) = (Polynomial.C z.im) ^ 2 := by rw [map_pow]
        change ((Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)) *
          (U ^ 2 + V ^ 2) = _
        rw [hC2]
        ring

/-- Any polynomial `p : ℝ[X]` nonnegative on `[0, 1]` factors as `p(cos²(θ/2)) = |q(e^{iθ})|²`
for some real polynomial `q : ℝ[X]` with `q.natDegree ≤ p.natDegree` (Real Fejér–Riesz theorem
in the `[0, 1]` algebraic parameterization). -/
theorem fejer_riesz_real_poly_Icc (Q : ℝ[X]) (hQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q.eval u) :
    ∃ q : ℝ[X], q.natDegree ≤ Q.natDegree ∧
      ∀ θ : ℝ, Q.eval (Real.cos (θ / 2) ^ 2) =
        ‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * θ))‖ ^ 2 := by
  have hcos_sq : ∀ θ : ℝ, Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := fun θ => by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hlin_norm : ∀ (a b θ : ℝ),
      ‖((Polynomial.C a + Polynomial.C b * Polynomial.X).map (algebraMap ℝ ℂ)).eval
        (Complex.exp (Complex.I * θ))‖ ^ 2 =
        (a - b) ^ 2 + 4 * a * b * Real.cos (θ / 2) ^ 2 := fun a b θ => by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [show (algebraMap ℝ ℂ) a = (a : ℂ) from rfl, show (algebraMap ℝ ℂ) b = (b : ℂ) from rfl,
      hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, zero_mul, add_zero,
      mul_one]
    rw [hcos_sq]
    linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q hQ with
  | ind n ih =>
    by_cases h0 : Q = 0
    · exact ⟨0, by simp, fun θ => by simp [h0]⟩
    by_cases hdeg0 : n = 0
    · rw [hdeg0] at hn
      have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : 0 ≤ Q.coeff 0 := by
        have h := hQ 0 ⟨le_refl 0, zero_le_one⟩
        rw [hQC, Polynomial.eval_C] at h
        exact h
      refine ⟨Polynomial.C (Real.sqrt (Q.coeff 0)), by simp, fun θ => ?_⟩
      nth_rw 1 [hQC]
      simp only [Polynomial.eval_C, Polynomial.map_C,
        show (algebraMap ℝ ℂ) (Real.sqrt (Q.coeff 0)) = (Real.sqrt (Q.coeff 0) : ℂ) from rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hc0]
    · have hpos_deg : 0 < (Q.map (algebraMap ℝ ℂ)).degree := by
        have hmap_deg : (Q.map (algebraMap ℝ ℂ)).natDegree = n := by
          rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hn]
        have hmap_ne : Q.map (algebraMap ℝ ℂ) ≠ 0 := fun hm =>
          h0 (Polynomial.map_injective (algebraMap ℝ ℂ) (fun _ _ h => Complex.ofReal_injective h)
            (hm.trans (Polynomial.map_zero _).symm))
        rw [Polynomial.degree_eq_natDegree hmap_ne, hmap_deg]
        exact_mod_cast Nat.pos_of_ne_zero hdeg0
      obtain ⟨z, hz⟩ := Complex.exists_root hpos_deg
      by_cases him : z.im = 0
      · have hzR : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
        have hr0 : Q.eval z.re = 0 := by
          have h : (algebraMap ℝ ℂ) (Q.eval z.re) = 0 := by
            rw [← Polynomial.eval_map_apply (f := algebraMap ℝ ℂ)]
            rw [Polynomial.IsRoot, hzR] at hz
            exact hz
          exact Complex.ofReal_eq_zero.mp h
        set r := z.re
        by_cases hr_le0 : r ≤ 0
        · obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
          have hQ1_ne : Q1 ≠ 0 := fun h => by rw [h, mul_zero] at hQ1; exact h0 hQ1
          have hQ1_deg : Q1.natDegree = n - 1 := by
            have hd : Q.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q1.natDegree := by
              rw [hQ1, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ1_ne]
            rw [Polynomial.natDegree_X_sub_C] at hd; omega
          have hQ1_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q1.eval u := by
            intro u ⟨hu0, hu1⟩
            by_cases hur : u = r
            · subst hur
              by_contra hneg; push Not at hneg
              have hcont := Q1.continuous.continuousAt (x := r)
              rw [Metric.continuousAt_iff] at hcont
              obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-Q1.eval r / 2) (by linarith)
              let t := min (δ / 2) (1 / 2)
              have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
              have hdist : dist (r + t) r < δ := by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
                exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have hclose := hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
              have hQ1_neg : Q1.eval (r + t) < 0 := by linarith
              have hQ_nn := hQ (r + t)
                ⟨by linarith, by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]⟩
              rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hQ_nn
              nlinarith
            · have hpos_f : 0 < u - r :=
                lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hur))
              have hQ_nn := hQ u ⟨hu0, hu1⟩
              rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hQ_nn
              exact nonneg_of_mul_nonneg_right hQ_nn hpos_f
          obtain ⟨q1, hq1_deg, hq1_eq⟩ := ih Q1.natDegree (by omega) Q1 hQ1_nn rfl
          let a : ℝ := (Real.sqrt (1 - r) + Real.sqrt (-r)) / 2
          let b : ℝ := (Real.sqrt (1 - r) - Real.sqrt (-r)) / 2
          let qf : ℝ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
          refine ⟨qf * q1, ?_, fun θ => ?_⟩
          · calc (qf * q1).natDegree ≤ qf.natDegree + q1.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 1 + (n - 1) := by
                have hqf : qf.natDegree ≤ 1 := by
                  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                  · simp
                  · exact (Polynomial.natDegree_mul_le).trans (by simp)
                omega
              _ = n := by omega
          · rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              hq1_eq θ, Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow,
              hlin_norm a b θ]
            congr 1
            have h1 : (a - b) ^ 2 = -r := by
              dsimp only [a, b]
              have : (Real.sqrt (1 - r) + Real.sqrt (-r)) / 2 -
                  (Real.sqrt (1 - r) - Real.sqrt (-r)) / 2 = Real.sqrt (-r) := by ring
              rw [this, Real.sq_sqrt (by linarith)]
            have h2 : 4 * a * b = 1 := by
              dsimp only [a, b]
              have : 4 * ((Real.sqrt (1 - r) + Real.sqrt (-r)) / 2) *
                  ((Real.sqrt (1 - r) - Real.sqrt (-r)) / 2) =
                  Real.sqrt (1 - r) ^ 2 - Real.sqrt (-r) ^ 2 := by ring
              rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
              ring
            rw [h1, h2]; ring
        · by_cases hr_ge1 : 1 ≤ r
          · obtain ⟨Q1', hQ1'⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
            let Q1 : ℝ[X] := -Q1'
            have hQ1 : Q = (Polynomial.C r - Polynomial.X) * Q1 := by
              rw [hQ1']; dsimp only [Q1]; ring
            have hQ1_ne : Q1 ≠ 0 := fun h => by rw [h, mul_zero] at hQ1; exact h0 hQ1
            have hCX_ne : Polynomial.C r - Polynomial.X ≠ 0 := by
              intro h; have := congr_arg (Polynomial.eval (r + 1)) h; simp at this
            have hQ1_deg : Q1.natDegree = n - 1 := by
              have hd : Q.natDegree = (Polynomial.C r - Polynomial.X).natDegree + Q1.natDegree := by
                rw [hQ1, Polynomial.natDegree_mul hCX_ne hQ1_ne]
              have hCX_deg : (Polynomial.C r - Polynomial.X).natDegree = 1 := by
                have heq : Polynomial.C r - Polynomial.X = -(Polynomial.X - Polynomial.C r) := by
                  ring
                rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
              omega
            have hQ1_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q1.eval u := by
              intro u ⟨hu0, hu1⟩
              by_cases hur : u = r
              · subst hur
                by_contra hneg; push Not at hneg
                have hcont := Q1.continuous.continuousAt (x := r)
                rw [Metric.continuousAt_iff] at hcont
                obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-Q1.eval r / 2) (by linarith)
                let t := min (δ / 2) (1 / 2)
                have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
                have hdist : dist (r - t) r < δ := by
                  rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
                  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
                have hclose := hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
                have hQ1_neg : Q1.eval (r - t) < 0 := by linarith
                have hQ_nn := hQ (r - t)
                  ⟨by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)], by linarith⟩
                rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
                  Polynomial.eval_X] at hQ_nn
                nlinarith
              · have hpos_f : 0 < r - u :=
                  lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hur)))
                have hQ_nn := hQ u ⟨hu0, hu1⟩
                rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
                  Polynomial.eval_X] at hQ_nn
                exact nonneg_of_mul_nonneg_right hQ_nn hpos_f
            obtain ⟨q1, hq1_deg, hq1_eq⟩ := ih Q1.natDegree (by omega) Q1 hQ1_nn rfl
            let a : ℝ := (Real.sqrt r + Real.sqrt (r - 1)) / 2
            let b : ℝ := -(Real.sqrt r - Real.sqrt (r - 1)) / 2
            let qf : ℝ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
            refine ⟨qf * q1, ?_, fun θ => ?_⟩
            · calc (qf * q1).natDegree ≤ qf.natDegree + q1.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 1 + (n - 1) := by
                  have hqf : qf.natDegree ≤ 1 := by
                    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                    · simp
                    · exact (Polynomial.natDegree_mul_le).trans (by simp)
                  omega
                _ = n := by omega
            · rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
                Polynomial.eval_X, hq1_eq θ, Polynomial.map_mul, Polynomial.eval_mul, norm_mul,
                mul_pow, hlin_norm a b θ]
              congr 1
              have h1 : (a - b) ^ 2 = r := by
                dsimp only [a, b]
                have : (Real.sqrt r + Real.sqrt (r - 1)) / 2 -
                    -(Real.sqrt r - Real.sqrt (r - 1)) / 2 = Real.sqrt r := by ring
                rw [this, Real.sq_sqrt (by linarith)]
              have h2 : 4 * a * b = -1 := by
                dsimp only [a, b]
                have : 4 * ((Real.sqrt r + Real.sqrt (r - 1)) / 2) *
                    (-(Real.sqrt r - Real.sqrt (r - 1)) / 2) =
                    -(Real.sqrt r ^ 2 - Real.sqrt (r - 1) ^ 2) := by ring
                rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
                ring
              rw [h1, h2]; ring
          · have hr0_lt : 0 < r := lt_of_not_ge hr_le0
            have hr1_lt : r < 1 := lt_of_not_ge hr_ge1
            obtain ⟨Q2, hQ2⟩ := sq_sub_dvd_of_nonneg_Ioo hr0_lt hr1_lt
              (fun x h0x hx1 => hQ x ⟨h0x.le, hx1.le⟩) hr0
            have hQ2_ne : Q2 ≠ 0 := fun h => by rw [h, mul_zero] at hQ2; exact h0 hQ2
            have hsq_ne : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
            have hQ2_deg : Q2.natDegree = n - 2 := by
              have hd : Q.natDegree = ((Polynomial.X - Polynomial.C r) ^ 2).natDegree +
                  Q2.natDegree := by rw [hQ2, Polynomial.natDegree_mul hsq_ne hQ2_ne]
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hd; omega
            have hQ2_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q2.eval u := by
              intro u ⟨hu0, hu1⟩
              by_cases hur : u = r
              · subst hur
                by_contra hneg; push Not at hneg
                have hcont := Q2.continuous.continuousAt (x := r)
                rw [Metric.continuousAt_iff] at hcont
                obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-Q2.eval r / 2) (by linarith)
                let t := min (δ / 2) ((1 - r) / 2)
                have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
                have hdist : dist (r + t) r < δ := by
                  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
                  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
                have hclose := hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
                have hQ2_neg : Q2.eval (r + t) < 0 := by linarith
                have hQ_nn := hQ (r + t)
                  ⟨by linarith, by linarith [min_le_right (δ / 2) ((1 - r) / 2)]⟩
                rw [hQ2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] at hQ_nn
                nlinarith [sq_pos_of_pos ht_pos]
              · have hQ_nn := hQ u ⟨hu0, hu1⟩
                rw [hQ2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] at hQ_nn
                exact nonneg_of_mul_nonneg_right hQ_nn (sq_pos_of_ne_zero (sub_ne_zero.mpr hur))
            have hn2 : 2 ≤ n := by
              have hd : Q.natDegree = ((Polynomial.X - Polynomial.C r) ^ 2).natDegree +
                  Q2.natDegree := by rw [hQ2, Polynomial.natDegree_mul hsq_ne hQ2_ne]
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hd; omega
            obtain ⟨q2, hq2_deg, hq2_eq⟩ := ih Q2.natDegree (by omega) Q2 hQ2_nn rfl
            let qf : ℝ[X] := Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2 +
              Polynomial.C (1 / 2 - r) * Polynomial.X + Polynomial.C (1 / 4 : ℝ)
            refine ⟨qf * q2, ?_, fun θ => ?_⟩
            · calc (qf * q2).natDegree ≤ qf.natDegree + q2.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 2 + (n - 2) := by
                  have hqf : qf.natDegree ≤ 2 := by
                    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
                    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                    · exact Polynomial.natDegree_mul_le.trans (by simp)
                    · exact Polynomial.natDegree_mul_le.trans (by simp)
                  omega
                _ = n := by omega
            · rw [hQ2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C, hq2_eq θ, Polynomial.map_mul,
                Polynomial.eval_mul, norm_mul, mul_pow]
              congr 1
              set e := Complex.exp (Complex.I * (θ : ℂ))
              have he_norm : ‖e‖ = 1 := by
                dsimp only [e]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
              have he_ne : e ≠ 0 := by
                intro h; rw [h, norm_zero] at he_norm; norm_num at he_norm
              have he_add : e + e⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
                dsimp only [e]
                rw [← Complex.exp_neg, mul_comm Complex.I, Complex.exp_mul_I]
                have hneg : -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I := by ring
                rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
                push_cast; ring
              have hval : (qf.map (algebraMap ℝ ℂ)).eval e =
                  e * (((Real.cos (θ / 2) ^ 2 - r : ℝ) : ℂ)) := by
                simp only [qf, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
                  Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
                  Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
                rw [show (algebraMap ℝ ℂ) (1 / 4 : ℝ) = (1 / 4 : ℂ) by norm_num,
                  show (algebraMap ℝ ℂ) (1 / 2 - r) = (1 / 2 : ℂ) - (r : ℂ) by push_cast; rfl,
                  hcos_sq θ]
                have hcalc : (1 / 4 : ℂ) * e ^ 2 + ((1 / 2 : ℂ) - (r : ℂ)) * e + (1 / 4 : ℂ) =
                    e * ((1 / 4 : ℂ) * (e + e⁻¹) + ((1 / 2 : ℂ) - (r : ℂ))) := by
                  field_simp [he_ne]; ring
                rw [hcalc, he_add]
                push_cast; ring
              rw [hval, norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · obtain ⟨Q2, hQ2⟩ := dvd_quadratic_of_isRoot_complex hz him
        let d : ℝ[X] := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
        have hd_pos : ∀ x : ℝ, 0 < d.eval x := fun x => by
          simp only [d, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          nlinarith [sq_nonneg (x - z.re), sq_pos_of_ne_zero him]
        have hd_ne : d ≠ 0 := fun hd0 => by
          have := hd_pos 0; rw [hd0, Polynomial.eval_zero] at this; exact lt_irrefl 0 this
        have hQ2_ne : Q2 ≠ 0 := fun h => by rw [h, mul_zero] at hQ2; exact h0 hQ2
        have hd_deg : d.natDegree = 2 := by
          have h2 : ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree = 2 := by
            rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; rfl
          have hlt : (Polynomial.C (z.im ^ 2) : ℝ[X]).degree <
              ((Polynomial.X - Polynomial.C z.re : ℝ[X]) ^ 2).degree := by
            rw [h2]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          exact Polynomial.natDegree_eq_of_degree_eq_some
            (by rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, h2]; rfl)
        have hQ2_deg : Q2.natDegree = n - 2 := by
          have hd : Q.natDegree = d.natDegree + Q2.natDegree := by
            rw [hQ2, Polynomial.natDegree_mul hd_ne hQ2_ne]
          omega
        have hn2 : 2 ≤ n := by
          have hd : Q.natDegree = d.natDegree + Q2.natDegree := by
            rw [hQ2, Polynomial.natDegree_mul hd_ne hQ2_ne]
          omega
        have hQ2_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q2.eval u := fun u hu => by
          have hQ_nn := hQ u hu
          rw [hQ2, Polynomial.eval_mul] at hQ_nn
          exact nonneg_of_mul_nonneg_right hQ_nn (hd_pos u)
        obtain ⟨q2, hq2_deg, hq2_eq⟩ := ih Q2.natDegree (by omega) Q2 hQ2_nn rfl
        have hroot_quad : ∃ w : ℂ, w ^ 2 + (2 - 4 * z) * w + 1 = 0 := by
          let polyW : ℂ[X] := Polynomial.X ^ 2 + Polynomial.C (2 - 4 * z) * Polynomial.X + 1
          have hdegW : 0 < polyW.degree := by
            have h2 : (Polynomial.X ^ 2 : ℂ[X]).degree = 2 := by
              rw [Polynomial.degree_pow, Polynomial.degree_X]; rfl
            have hlt1 : (Polynomial.C (2 - 4 * z) * Polynomial.X : ℂ[X]).degree <
                (Polynomial.X ^ 2 : ℂ[X]).degree := by
              have hle1 : (Polynomial.C (2 - 4 * z) * Polynomial.X : ℂ[X]).degree ≤ 1 :=
                (Polynomial.degree_mul_le _ _).trans
                  (by rw [Polynomial.degree_X]
                      exact (add_le_add (Polynomial.degree_C_le (a := 2 - 4 * z)) (le_refl 1)).trans
                        (by decide))
              rw [h2]
              exact lt_of_le_of_lt hle1 (by decide)
            have hdeg12 :
                (Polynomial.X ^ 2 + Polynomial.C (2 - 4 * z) * Polynomial.X : ℂ[X]).degree = 2 := by
              rw [Polynomial.degree_add_eq_left_of_degree_lt hlt1, h2]
            have hlt2 : (1 : ℂ[X]).degree <
                (Polynomial.X ^ 2 + Polynomial.C (2 - 4 * z) * Polynomial.X : ℂ[X]).degree := by
              rw [hdeg12, Polynomial.degree_one]; decide
            rw [Polynomial.degree_add_eq_left_of_degree_lt hlt2, hdeg12]; decide
          obtain ⟨w, hw⟩ := Complex.exists_root hdegW
          refine ⟨w, ?_⟩
          simpa [polyW, Polynomial.IsRoot] using hw
        obtain ⟨w, hw⟩ := hroot_quad
        have hw_ne : w ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
        have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let qf : ℝ[X] := Polynomial.C ((4 * ‖w‖)⁻¹) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * w.re) * Polynomial.X + Polynomial.C (‖w‖ ^ 2))
        refine ⟨qf * q2, ?_, fun θ => ?_⟩
        · calc (qf * q2).natDegree ≤ qf.natDegree + q2.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 2 + (n - 2) := by
              have hqf : qf.natDegree ≤ 2 := by
                refine Polynomial.natDegree_mul_le.trans ?_
                simp only [Polynomial.natDegree_C, zero_add]
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
                exact Polynomial.natDegree_mul_le.trans
                  (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; norm_num)
              omega
            _ = n := by omega
        · rw [hQ2, Polynomial.eval_mul, hq2_eq θ, Polynomial.map_mul, Polynomial.eval_mul,
            norm_mul, mul_pow]
          congr 1
          set e := Complex.exp (Complex.I * (θ : ℂ))
          have he_norm : ‖e‖ = 1 := by
            dsimp only [e]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          have he_ne : e ≠ 0 := fun h => by rw [h, norm_zero] at he_norm; norm_num at he_norm
          have he_inv : e⁻¹ = conj e := by
            dsimp only [e]
            rw [← Complex.exp_neg, ← Complex.exp_conj]
            simp
          have he_add : e + e⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
            dsimp only [e]
            rw [← Complex.exp_neg, mul_comm Complex.I, Complex.exp_mul_I]
            have hneg : -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I := by ring
            rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
            push_cast; ring
          have hd_eq : d.eval (Real.cos (θ / 2) ^ 2) =
              ‖((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) - z‖ ^ 2 := by
            simp only [d, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
              Complex.ofReal_im]
            ring
          have hfact_num : e ^ 2 + (2 - 4 * z) * e + 1 = (e - w) * (e - w⁻¹) := by
            have hsum : w + w⁻¹ = -(2 - 4 * z) := by
              have h1 : w * (w + w⁻¹) = w ^ 2 + 1 := by field_simp [hw_ne]
              have h2 : w * (-(2 - 4 * z)) = w ^ 2 + 1 := by linear_combination -hw
              exact mul_left_cancel₀ hw_ne (h1.trans h2.symm)
            calc e ^ 2 + (2 - 4 * z) * e + 1
                = e ^ 2 - (w + w⁻¹) * e + 1 := by rw [hsum]; ring
              _ = (e - w) * (e - w⁻¹) := by field_simp [hw_ne]; ring
          have hu_minus_z : ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) - z =
              (e ^ 2 + (2 - 4 * z) * e + 1) / (4 * e) := by
            rw [hcos_sq θ]
            have hcalc : (e ^ 2 + (2 - 4 * z) * e + 1) / (4 * e) =
                (e + e⁻¹ + 2) / 4 - z := by field_simp [he_ne]; ring
            rw [hcalc, he_add]
            push_cast; ring
          have hnorm_inv : ‖e - w⁻¹‖ = ‖w‖⁻¹ * ‖e - conj w‖ := by
            have h1 : e - w⁻¹ = w⁻¹ * e * (w - e⁻¹) := by field_simp [hw_ne, he_ne]
            rw [h1, norm_mul, norm_mul, norm_inv, he_norm, mul_one, he_inv]
            congr 1
            have h2 : ‖conj (w - conj e)‖ = ‖w - conj e‖ := RCLike.norm_conj _
            rw [← h2, map_sub]
            have hcc : (starRingEnd ℂ) ((starRingEnd ℂ) e) = e := Complex.conj_conj e
            rw [hcc, norm_sub_rev]
          have hqf_eval : (qf.map (algebraMap ℝ ℂ)).eval e =
              (((4 * ‖w‖)⁻¹ : ℝ) : ℂ) * ((e - w) * (e - conj w)) := by
            simp only [qf, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
              Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
              Polynomial.eval_X]
            rw [show (algebraMap ℝ ℂ) (4 * ‖w‖)⁻¹ = (((4 * ‖w‖)⁻¹ : ℝ) : ℂ) from rfl,
              show (algebraMap ℝ ℂ) (2 * w.re) = ((2 * w.re : ℝ) : ℂ) from rfl,
              show (algebraMap ℝ ℂ) (‖w‖ ^ 2) = ((‖w‖ ^ 2 : ℝ) : ℂ) from rfl]
            congr 1
            have hsum_w : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
              rw [Complex.add_conj]
            have hmul_w : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj', Complex.ofReal_pow]
            linear_combination e * hsum_w - hmul_w
          rw [hd_eq, hu_minus_z, hfact_num, norm_div, norm_mul, norm_mul,
            show ‖(4 : ℂ)‖ = 4 by norm_num, he_norm, mul_one, hnorm_inv, hqf_eval, norm_mul,
            norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (by positivity))]
          field_simp [hw_norm_pos.ne']

/-- Real Fejér–Riesz theorem for nonnegative even trigonometric polynomials: any cosine sum
`f(θ) = ∑_{k=0}^{2M} c_k cos(k θ) ≥ 0` admits real cosine and sine polynomials `B(θ), D(θ)` of
degree `≤ M` (with `D_0 = 0`) such that `B(θ)² + D(θ)² = f(θ)` for all `θ ∈ ℝ`. -/
theorem fejer_riesz_even_trig (M : ℕ) (c : Fin (2 * M + 1) → ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ ∑ k : Fin (2 * M + 1), c k * Real.cos (k.val * θ)) :
    ∃ (b d : Fin (M + 1) → ℝ), d 0 = 0 ∧
      ∀ θ : ℝ,
        (∑ k : Fin (M + 1), b k * Real.cos (k.val * θ)) ^ 2 +
          (∑ k : Fin (M + 1), d k * Real.sin (k.val * θ)) ^ 2 =
        ∑ k : Fin (2 * M + 1), c k * Real.cos (k.val * θ) := by
  let Q : ℝ[X] := ∑ k : Fin (2 * M + 1),
    Polynomial.C (c k) * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).comp (2 * Polynomial.X - 1)
  have hQ_eval : ∀ θ : ℝ, Q.eval (Real.cos (θ / 2) ^ 2) =
      ∑ k : Fin (2 * M + 1), c k * Real.cos (k.val * θ) := fun θ => by
    have h2u : 2 * Real.cos (θ / 2) ^ 2 - 1 = Real.cos θ := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one, h2u, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  have hQ_deg : Q.natDegree ≤ 2 * M := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    have hlin : (2 * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_mul_le.trans (by simp)
    calc (Polynomial.C (c k) *
            (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).comp (2 * Polynomial.X - 1)).natDegree
        ≤ (Polynomial.C (c k)).natDegree +
            ((Polynomial.Chebyshev.T ℝ (k.val : ℤ)).comp (2 * Polynomial.X - 1)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree *
            (2 * Polynomial.X - 1 : ℝ[X]).natDegree := by
          gcongr
          · simp
          · exact Polynomial.natDegree_comp_le
      _ ≤ k.val * 1 := by
          rw [zero_add, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
          gcongr
      _ ≤ 2 * M := by omega
  have hQ_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q.eval u := by
    intro u ⟨hu0, hu1⟩
    let θ := 2 * Real.arccos (Real.sqrt u)
    have hcos : Real.cos (θ / 2) ^ 2 = u := by
      dsimp only [θ]
      rw [show 2 * Real.arccos (Real.sqrt u) / 2 = Real.arccos (Real.sqrt u) by ring,
        Real.cos_arccos (by linarith [Real.sqrt_nonneg u])
          (Real.sqrt_le_one.mpr hu1), Real.sq_sqrt hu0]
    rw [← hcos, hQ_eval θ]
    exact hnonneg θ
  obtain ⟨q, hq_deg, hq_eq⟩ := fejer_riesz_real_poly_Icc Q hQ_nn
  have hq_le : q.natDegree ≤ 2 * M := hq_deg.trans hQ_deg
  let b : Fin (M + 1) → ℝ := fun k =>
    if k.val = 0 then q.coeff M else q.coeff (M + k.val) + q.coeff (M - k.val)
  let d : Fin (M + 1) → ℝ := fun k =>
    if k.val = 0 then 0 else q.coeff (M + k.val) - q.coeff (M - k.val)
  refine ⟨b, d, by simp [d], fun θ => ?_⟩
  rw [← hQ_eval θ, hq_eq θ]
  set e := Complex.exp (Complex.I * (θ : ℂ))
  set eShift := Complex.exp (-(Complex.I * ((M : ℝ) * (θ : ℝ) : ℂ)))
  have hshift_norm : ‖eShift‖ = 1 := by
    dsimp only [eShift]
    rw [show -(Complex.I * ((M : ℝ) * (θ : ℝ) : ℂ)) = (((-(M * θ) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hval_eq : eShift * (q.map (algebraMap ℝ ℂ)).eval e =
      ((∑ k : Fin (M + 1), b k * Real.cos (k.val * θ) : ℝ) : ℂ) +
        ((∑ k : Fin (M + 1), d k * Real.sin (k.val * θ) : ℝ) : ℂ) * Complex.I := by
    have hsum_q : (q.map (algebraMap ℝ ℂ)).eval e =
        ∑ j ∈ Finset.range (2 * M + 1), (q.coeff j : ℂ) * e ^ j := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * M + 1) (by
        calc (q.map (algebraMap ℝ ℂ)).natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
          _ < 2 * M + 1 := by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_map]; rfl
    rw [hsum_q, Finset.mul_sum]
    have hterm : ∀ j : ℕ, eShift * ((q.coeff j : ℂ) * e ^ j) =
        (q.coeff j : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - (M : ℤ) : ℤ) * θ : ℝ)) := fun j => by
      dsimp only [eShift, e]
      rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    simp_rw [hterm]
    have hsplit : ∑ j ∈ Finset.range (2 * M + 1),
          (q.coeff j : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - (M : ℤ) : ℤ) * θ : ℝ)) =
        (q.coeff M : ℂ) +
          ∑ k ∈ Finset.Icc 1 M,
            ((q.coeff (M + k) : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * θ)) +
             (q.coeff (M - k) : ℂ) * Complex.exp (-(Complex.I * ((k : ℝ) * θ)))) := by
      have hrange : Finset.range (2 * M + 1) =
          insert M ((Finset.Icc 1 M).image (fun k => M + k) ∪
            (Finset.Icc 1 M).image (fun k => M - k)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_Icc]
        constructor
        · intro hj
          rcases lt_trichotomy j M with hlt | rfl | hgt
          · right; right; exact ⟨M - j, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left; exact ⟨j - M, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨hk1, hkM⟩, rfl⟩ | ⟨k, ⟨hk1, hkM⟩, rfl⟩) <;> omega
      rw [hrange, Finset.sum_insert]
      · rw [Finset.sum_union]
        · rw [Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
          · congr 1
            · simp
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
              congr 1
              · congr 2; push_cast; ring
              · congr 2
                have hcast : ((M - k : ℕ) : ℤ) - (M : ℤ) = -(k : ℤ) := by omega
                rw [hcast]; push_cast; ring
          · intro x hx y hy hxy
            have hxM := (Finset.mem_Icc.mp (Finset.mem_coe.mp hx)).2
            have hyM := (Finset.mem_Icc.mp (Finset.mem_coe.mp hy)).2
            dsimp only at hxy
            omega
          · intro x _ y _ hxy
            dsimp only at hxy
            omega
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hj1
          obtain ⟨k2, hk2, hEq⟩ := Finset.mem_image.mp hj2
          have := (Finset.mem_Icc.mp hk1).1
          have := (Finset.mem_Icc.mp hk2).1
          omega
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rintro (⟨k, ⟨hk1, _⟩, hEq⟩ | ⟨k, ⟨hk1, _⟩, hEq⟩) <;> omega
    rw [hsplit]
    have hrhs_split :
        ((∑ k : Fin (M + 1), b k * Real.cos (k.val * θ) : ℝ) : ℂ) +
          ((∑ k : Fin (M + 1), d k * Real.sin (k.val * θ) : ℝ) : ℂ) * Complex.I =
        (q.coeff M : ℂ) +
          ∑ k ∈ Finset.Icc 1 M,
            (((q.coeff (M + k) + q.coeff (M - k)) * Real.cos (k * θ) : ℝ) : ℂ) +
          ∑ k ∈ Finset.Icc 1 M,
            (((q.coeff (M + k) - q.coeff (M - k)) * Real.sin (k * θ) : ℝ) : ℂ) * Complex.I := by
      have hsum_fin : ∀ f : ℕ → ℝ,
          ∑ k : Fin (M + 1), f k.val = f 0 + ∑ k ∈ Finset.Icc 1 M, f k := fun f => by
        rw [Fin.sum_univ_eq_sum_range, show M + 1 = 1 + M by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_one]
        congr 1
        refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
        · intro a ha
          have haM : a < M := Finset.mem_range.mp ha
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ c _ h
          dsimp only at h; omega
        · intro y hy
          have hy' := Finset.mem_Icc.mp (Finset.mem_coe.mp hy)
          exact ⟨y - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro a _; rw [add_comm]
      have hb_eq : ∑ k : Fin (M + 1), b k * Real.cos (k.val * θ) =
          q.coeff M +
            ∑ k ∈ Finset.Icc 1 M, (q.coeff (M + k) + q.coeff (M - k)) * Real.cos (k * θ) := by
        have h1 := hsum_fin (fun k =>
          (if k = 0 then q.coeff M else q.coeff (M + k) + q.coeff (M - k)) * Real.cos (k * θ))
        change ∑ k : Fin (M + 1),
          (if k.val = 0 then q.coeff M else q.coeff (M + k.val) + q.coeff (M - k.val)) *
            Real.cos (k.val * θ) = _
        rw [h1]
        simp only [↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [hk0]
      have hd_eq : ∑ k : Fin (M + 1), d k * Real.sin (k.val * θ) =
          ∑ k ∈ Finset.Icc 1 M, (q.coeff (M + k) - q.coeff (M - k)) * Real.sin (k * θ) := by
        have h1 := hsum_fin (fun k =>
          (if k = 0 then 0 else q.coeff (M + k) - q.coeff (M - k)) * Real.sin (k * θ))
        change ∑ k : Fin (M + 1),
          (if k.val = 0 then 0 else q.coeff (M + k.val) - q.coeff (M - k.val)) *
            Real.sin (k.val * θ) = _
        rw [h1]
        simp only [↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [hk0]
      rw [hb_eq, hd_eq]
      push_cast
      rw [Finset.sum_mul]
    rw [hrhs_split, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : Complex.exp (Complex.I * ((k : ℝ) * θ)) =
        (Real.cos (k * θ) : ℂ) + (Real.sin (k * θ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      push_cast; rfl
    have hm : Complex.exp (-(Complex.I * ((k : ℝ) * θ))) =
        (Real.cos (k * θ) : ℂ) - (Real.sin (k * θ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((k : ℝ) * (θ : ℂ))) = (-((k * θ : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hp, hm]
    push_cast; ring
  have hnorm_eq : ‖(q.map (algebraMap ℝ ℂ)).eval e‖ ^ 2 =
      ‖eShift * (q.map (algebraMap ℝ ℂ)).eval e‖ ^ 2 := by
    rw [norm_mul, hshift_norm, one_mul]
  rw [hnorm_eq, hval_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, zero_mul, add_zero]
  ring

end RealPolynomialFactorization

end Papers.arxiv_1610_06546
