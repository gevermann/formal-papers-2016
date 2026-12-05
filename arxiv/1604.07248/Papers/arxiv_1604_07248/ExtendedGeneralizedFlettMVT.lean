module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali Pandey, Sahadeo Padhye, "Extended
   Generalized Flett's Mean Value Theorem", arXiv:1604.07248 (v1),
   https://arxiv.org/abs/1604.07248. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1604_07248.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Extended Generalized Flett's Mean Value Theorem

Formalization of Section 4 of `arXiv:1604.07248v1` (*Extended Generalised Flett's Mean Value
Theorem* by Rupali Pandey and Sahadeo Padhye).

## Main declarations

- `Papers.arxiv_1604_07248.egfmvtAux`: the auxiliary function $G(x)$ (`main.tex:302-313`).
- `Papers.arxiv_1604_07248.extended_generalized_flett_mvt_general`: general boundary-sign form
  of Extended Generalized Flett's Mean Value Theorem.
- `Papers.arxiv_1604_07248.extended_generalized_flett_mvt`: repaired Theorem 4.1
  (`main.tex:290-356`) incorporating $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$.
- `Papers.arxiv_1604_07248.extended_generalized_flett_mvt_strictMono`: strictly monotone variant
  of Theorem 4.1.
- `Papers.arxiv_1604_07248.egfmvt_counterexample`: counterexample ($n = 1$, $f(x) = g_1(x) = x$ on
  $[0, 1]$) showing Theorem 4.1 fails without $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$.
- `Papers.arxiv_1604_07248.egfmvt_example`: verification of Example 4.2 (`main.tex:358-379`).

## Source correspondence

- Theorem 4.1 (`main.tex:290-356`): `egfmvtAux`, `extended_generalized_flett_mvt_general`,
  `extended_generalized_flett_mvt`, `extended_generalized_flett_mvt_strictMono`, and
  `egfmvt_counterexample`.
- Example 4.2 (`main.tex:358-379`): `egfmvt_example`.

## Formalization notes

In the proof of Theorem 4.1 (`main.tex:322-338`), the authors assume $G(b) \neq 0$ with
$G(b) > 0$ or $G(b) < 0$, deduce $G'(b) < 0$ and $\exists x_1 \in (a, b)$ with $G(x_1) > G(b)$,
and claim $0 = G(a) < G(b) < G(x_1)$, which fails whenever $G(b) < 0$ (i.e., when
$f^{(n)}(b) - f^{(n)}(a) < f(b) - f(a)$). Taking $n = 1$, $[a, b] = [0, 1]$, and
$f(x) = g_1(x) = x$ satisfies every stated hypothesis of Theorem 4.1 while $G(1) = -1 < 0$ and
$f^{(2)}(\xi) = 0 \neq 1$ for all $\xi \in (0, 1)$. Adding $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$
(or more generally $G(b) = 0 \vee G(b) G'(b) < 0$) restores validity.
-/

namespace Papers.arxiv_1604_07248

open Set Finset
open scoped BigOperators

private lemma continuousOn_finset_sum_mem {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {D : Set ℝ}
    (hF : ∀ i ∈ s, ContinuousOn (F i) D) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | insert i s hi ih =>
    have h1 : ContinuousOn (F i) D := hF i (mem_insert_self i s)
    have h2 : ContinuousOn (fun x ↦ ∑ j ∈ s, F j x) D :=
      ih fun j hj ↦ hF j (mem_insert_of_mem hj)
    have hadd : ContinuousOn (fun x ↦ F i x + ∑ j ∈ s, F j x) D := h1.add h2
    simpa [sum_insert hi] using hadd

private lemma deriv_quad_aux (a b c x : ℝ) :
    deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) x = 2 * a * x + b := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (a * (2 * x ^ 1) + b * 1) x :=
    (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c
  rw [h1.deriv]
  ring

public section

/-- Auxiliary function $G(x)$ (`main.tex:302-313`):
$$G(x) = n\bigl(f^{(n)}(x) - f^{(n)}(a)\bigr)
  - \sum_{i=1}^n \frac{{}_a^b K(f)}{{}_a^b K(g_i)}\bigl(g_i(x) - g_i(a)\bigr).$$ -/
@[expose] noncomputable def egfmvtAux (n : ℕ) (f : ℝ → ℝ) (g : Fin n → ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (n : ℝ) * (iteratedDeriv n f x - iteratedDeriv n f a) -
    ∑ i : Fin n, (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b) * (g i x - g i a)

lemma egfmvtAux_apply (n : ℕ) (f : ℝ → ℝ) (g : Fin n → ℝ → ℝ) (a b x : ℝ) :
    egfmvtAux n f g a b x =
      (n : ℝ) * (iteratedDeriv n f x - iteratedDeriv n f a) -
        ∑ i : Fin n, (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b) * (g i x - g i a) :=
  rfl

@[simp]
lemma egfmvtAux_self_left (n : ℕ) (f : ℝ → ℝ) (g : Fin n → ℝ → ℝ) (a b : ℝ) :
    egfmvtAux n f g a b a = 0 := by
  simp [egfmvtAux_apply]

lemma egfmvtAux_self_right (n : ℕ) (f : ℝ → ℝ) (g : Fin n → ℝ → ℝ) {a b : ℝ}
    (hab : a ≠ b) (hg_ne : ∀ i, g i b - g i a ≠ 0) :
    egfmvtAux n f g a b b =
      (n : ℝ) * ((iteratedDeriv n f b - iteratedDeriv n f a) - (f b - f a)) := by
  rw [egfmvtAux_apply]
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b) * (g i b - g i a) = f b - f a := by
    intro i _
    rw [slopeQuotient_div_slopeQuotient f (g i) 0 hab, diffQuotient_zero]
    exact div_mul_cancel₀ _ (hg_ne i)
  rw [sum_congr rfl hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma hasDerivAt_egfmvtAux {n : ℕ} {a b x : ℝ} (hab : a ≠ b)
    {f : ℝ → ℝ} {g : Fin n → ℝ → ℝ}
    (hdfn : DifferentiableAt ℝ (iteratedDeriv n f) x)
    (hdg : ∀ i, DifferentiableAt ℝ (g i) x) :
    HasDerivAt (egfmvtAux n f g a b)
      ((n : ℝ) * iteratedDeriv (n + 1) f x -
        (f b - f a) * ∑ i : Fin n, deriv (g i) x / (g i b - g i a)) x := by
  have h1 :
      HasDerivAt (fun t ↦ (n : ℝ) * (iteratedDeriv n f t - iteratedDeriv n f a))
        ((n : ℝ) * iteratedDeriv (n + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hdfn.hasDerivAt.sub_const (iteratedDeriv n f a)).const_mul (n : ℝ)
  have h2 :
      HasDerivAt
        (fun t ↦ ∑ i : Fin n, (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b) * (g i t - g i a))
        (∑ i : Fin n, (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b) * deriv (g i) x) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hdg i).hasDerivAt.sub_const (g i a)).const_mul
      (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b)
  have hsub := h1.sub h2
  have hsum_eq :
      (∑ i : Fin n, (slopeQuotient f 0 a b / slopeQuotient (g i) 0 a b) * deriv (g i) x) =
        (f b - f a) * ∑ i : Fin n, deriv (g i) x / (g i b - g i a) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [slopeQuotient_div_slopeQuotient f (g i) 0 hab, diffQuotient_zero]
    ring
  rw [hsum_eq] at hsub
  exact hsub

/-- **General boundary-sign Extended Generalized Flett's Mean Value Theorem**: if $1 \le n$,
$a < b$, $f^{(n)}$ and $g_1, \dots, g_n$ are continuous on $[a, b]$, differentiable on $(a, b)$,
and differentiable at $b$ with $g_i(b) \neq g_i(a)$, and $G = \mathrm{egfmvtAux}\,n\,f\,g\,a\,b$
satisfies $G(b) = 0$ or $G(b) \cdot G'(b) < 0$, then there exists $\xi \in (a, b)$ such that
$$f^{(n+1)}(\xi) = {}_a^b K(f) \sum_{i=1}^n \frac{g'_i(\xi)}{n \cdot {}_a^b K(g_i)}.$$ -/
theorem extended_generalized_flett_mvt_general {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {g : Fin n → ℝ → ℝ}
    (hfnc : ContinuousOn (iteratedDeriv n f) (Icc a b))
    (hfnd : DifferentiableOn ℝ (iteratedDeriv n f) (Ioo a b))
    (hfnb : DifferentiableAt ℝ (iteratedDeriv n f) b)
    (hgc : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgd : ∀ i, DifferentiableOn ℝ (g i) (Ioo a b))
    (hgb : ∀ i, DifferentiableAt ℝ (g i) b)
    (hg_ne : ∀ i, g i b - g i a ≠ 0)
    (hsign : egfmvtAux n f g a b b = 0 ∨
      egfmvtAux n f g a b b * deriv (egfmvtAux n f g a b) b < 0) :
    ∃ ξ ∈ Ioo a b,
      iteratedDeriv (n + 1) f ξ =
        slopeQuotient f 0 a b *
          ∑ i : Fin n, deriv (g i) ξ / ((n : ℝ) * slopeQuotient (g i) 0 a b) := by
  let G := egfmvtAux n f g a b
  have hGc : ContinuousOn G (Icc a b) := by
    refine (continuousOn_const.mul (hfnc.sub continuousOn_const)).sub ?_
    exact continuousOn_finset_sum_mem univ fun i _ ↦
      continuousOn_const.mul ((hgc i).sub continuousOn_const)
  have hGb_has :
      HasDerivAt G
        ((n : ℝ) * iteratedDeriv (n + 1) f b -
          (f b - f a) * ∑ i : Fin n, deriv (g i) b / (g i b - g i a)) b :=
    hasDerivAt_egfmvtAux hab.ne hfnb hgb
  have hsign' : G b = G a ∨ (G b - G a) * deriv G b < 0 := by
    dsimp [G]
    rw [egfmvtAux_self_left, sub_zero]
    exact hsign
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ :=
    exists_deriv_eq_zero_of_boundary_sign hab hGc hGb_has.differentiableAt hsign'
  have hξ_nhds : Ioo a b ∈ nhds ξ := Ioo_mem_nhds hξ_mem.1 hξ_mem.2
  have hfn_ξ : DifferentiableAt ℝ (iteratedDeriv n f) ξ := hfnd.differentiableAt hξ_nhds
  have hdg_ξ : ∀ i, DifferentiableAt ℝ (g i) ξ := fun i ↦ (hgd i).differentiableAt hξ_nhds
  have hGξ_has :
      HasDerivAt G
        ((n : ℝ) * iteratedDeriv (n + 1) f ξ -
          (f b - f a) * ∑ i : Fin n, deriv (g i) ξ / (g i b - g i a)) ξ :=
    hasDerivAt_egfmvtAux hab.ne hfn_ξ hdg_ξ
  have hderiv_eq :
      (n : ℝ) * iteratedDeriv (n + 1) f ξ -
        (f b - f a) * ∑ i : Fin n, deriv (g i) ξ / (g i b - g i a) = 0 := by
    rw [← hGξ_has.deriv]
    exact hξ_deriv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine ⟨ξ, hξ_mem, ?_⟩
  have hmul :
      (n : ℝ) * iteratedDeriv (n + 1) f ξ =
        (f b - f a) * ∑ i : Fin n, deriv (g i) ξ / (g i b - g i a) :=
    sub_eq_zero.mp hderiv_eq
  have hdiv :
      iteratedDeriv (n + 1) f ξ =
        ((f b - f a) * ∑ i : Fin n, deriv (g i) ξ / (g i b - g i a)) / (n : ℝ) :=
    eq_div_of_mul_eq hn_ne (by linarith)
  rw [hdiv, slopeQuotient_zero, mul_sum, div_eq_mul_inv, Finset.sum_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [slopeQuotient_zero]
  have hgi_ne : g i b - g i a ≠ 0 := hg_ne i
  field_simp

/-- **Extended Generalized Flett's Mean Value Theorem** (`main.tex:290-356`, Theorem 4.1 repaired):
assuming $1 \le n$, $a < b$, $f^{(n)}$ and $g_1, \dots, g_n$ continuous on $[a, b]$,
differentiable on $(a, b)$, and differentiable at $b$, $g_i(b) \neq g_i(a)$,
$(f(b) - f(a)) \sum_{i=1}^n \frac{g'_i(b)}{g_i(b) - g_i(a)} > 0$, $f^{(n+1)}(b) = 0$, and the
boundary-growth condition $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$, there exists $\xi \in (a, b)$
such that
$$f^{(n+1)}(\xi) = {}_a^b K(f) \sum_{i=1}^n \frac{g'_i(\xi)}{n \cdot {}_a^b K(g_i)}.$$ -/
theorem extended_generalized_flett_mvt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {g : Fin n → ℝ → ℝ}
    (hfnc : ContinuousOn (iteratedDeriv n f) (Icc a b))
    (hfnd : DifferentiableOn ℝ (iteratedDeriv n f) (Ioo a b))
    (hfnb : DifferentiableAt ℝ (iteratedDeriv n f) b)
    (hgc : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgd : ∀ i, DifferentiableOn ℝ (g i) (Ioo a b))
    (hgb : ∀ i, DifferentiableAt ℝ (g i) b)
    (hg_ne : ∀ i, g i b - g i a ≠ 0)
    (hpos : 0 < (f b - f a) * ∑ i : Fin n, deriv (g i) b / (g i b - g i a))
    (hfn_top : iteratedDeriv (n + 1) f b = 0)
    (hgrowth : f b - f a ≤ iteratedDeriv n f b - iteratedDeriv n f a) :
    ∃ ξ ∈ Ioo a b,
      iteratedDeriv (n + 1) f ξ =
        slopeQuotient f 0 a b *
          ∑ i : Fin n, deriv (g i) ξ / ((n : ℝ) * slopeQuotient (g i) 0 a b) := by
  have hGb_eq :
      egfmvtAux n f g a b b =
        (n : ℝ) * ((iteratedDeriv n f b - iteratedDeriv n f a) - (f b - f a)) :=
    egfmvtAux_self_right n f g hab.ne hg_ne
  have hGb_has :
      HasDerivAt (egfmvtAux n f g a b)
        ((n : ℝ) * iteratedDeriv (n + 1) f b -
          (f b - f a) * ∑ i : Fin n, deriv (g i) b / (g i b - g i a)) b :=
    hasDerivAt_egfmvtAux hab.ne hfnb hgb
  have hGb_deriv_neg : deriv (egfmvtAux n f g a b) b < 0 := by
    rw [hGb_has.deriv, hfn_top, mul_zero, zero_sub]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hGb_nonneg : 0 ≤ egfmvtAux n f g a b b := by
    rw [hGb_eq]
    exact mul_nonneg hn_pos.le (sub_nonneg.mpr hgrowth)
  have hsign :
      egfmvtAux n f g a b b = 0 ∨
        egfmvtAux n f g a b b * deriv (egfmvtAux n f g a b) b < 0 := by
    rcases eq_or_lt_of_le hGb_nonneg with heq | hgt
    · exact Or.inl heq.symm
    · exact Or.inr (mul_neg_of_pos_of_neg hgt hGb_deriv_neg)
  exact extended_generalized_flett_mvt_general hn hab hfnc hfnd hfnb hgc hgd hgb hg_ne hsign

/-- Strictly monotone specialization of `extended_generalized_flett_mvt`, matching the paper's
assumption that $f, g_1, \dots, g_n$ are increasing on $[a, b]$ with $g'_i(b) > 0$. -/
theorem extended_generalized_flett_mvt_strictMono {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {g : Fin n → ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Icc a b))
    (hg_mono : ∀ i, StrictMonoOn (g i) (Icc a b))
    (hfnc : ContinuousOn (iteratedDeriv n f) (Icc a b))
    (hfnd : DifferentiableOn ℝ (iteratedDeriv n f) (Ioo a b))
    (hfnb : DifferentiableAt ℝ (iteratedDeriv n f) b)
    (hgc : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgd : ∀ i, DifferentiableOn ℝ (g i) (Ioo a b))
    (hgb : ∀ i, DifferentiableAt ℝ (g i) b)
    (hgb_pos : ∀ i, 0 < deriv (g i) b)
    (hfn_top : iteratedDeriv (n + 1) f b = 0)
    (hgrowth : f b - f a ≤ iteratedDeriv n f b - iteratedDeriv n f a) :
    ∃ ξ ∈ Ioo a b,
      iteratedDeriv (n + 1) f ξ =
        slopeQuotient f 0 a b *
          ∑ i : Fin n, deriv (g i) ξ / ((n : ℝ) * slopeQuotient (g i) 0 a b) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hfb_gt : 0 < f b - f a := sub_pos.mpr (hf_mono ha_mem hb_mem hab)
  have hgb_gt : ∀ i, 0 < g i b - g i a := fun i ↦
    sub_pos.mpr (hg_mono i ha_mem hb_mem hab)
  have hg_ne : ∀ i, g i b - g i a ≠ 0 := fun i ↦ (hgb_gt i).ne'
  have hsum_pos : 0 < ∑ i : Fin n, deriv (g i) b / (g i b - g i a) := by
    have hnonempty : (univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
      exact univ_nonempty
    exact sum_pos (fun i _ ↦ div_pos (hgb_pos i) (hgb_gt i)) hnonempty
  exact extended_generalized_flett_mvt hn hab hfnc hfnd hfnb hgc hgd hgb hg_ne
    (mul_pos hfb_gt hsum_pos) hfn_top hgrowth

/-- **Counterexample to Theorem 4.1 without $f^{(n)}(b) - f^{(n)}(a) \ge f(b) - f(a)$**
(`main.tex:290-298`): for $n = 1$, $[a, b] = [0, 1]$, $f(x) = x$, and $g_1(x) = x$, both functions
are smooth and strictly increasing on $[0, 1]$ with $f^{(2)}(0) = 0 = f^{(2)}(1)$, yet
$G(1) = -1 < 0$ and for every $\xi \in (0, 1)$, $f^{(2)}(\xi) = 0 \neq 1$. -/
theorem egfmvt_counterexample :
    let a : ℝ := 0
    let b : ℝ := 1
    let f : ℝ → ℝ := fun x ↦ x
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    StrictMonoOn f (Icc a b) ∧
      (∀ i, StrictMonoOn (g i) (Icc a b)) ∧
      iteratedDeriv 2 f a = 0 ∧
      iteratedDeriv 2 f b = 0 ∧
      egfmvtAux 1 f g a b b = -1 ∧
      ∀ ξ ∈ Ioo a b,
        iteratedDeriv 2 f ξ ≠
          slopeQuotient f 0 a b *
            ∑ i : Fin 1, deriv (g i) ξ / ((1 : ℝ) * slopeQuotient (g i) 0 a b) := by
  intro a b f g
  have hderiv1_f : iteratedDeriv 1 f = fun _ : ℝ ↦ (1 : ℝ) := by
    ext x
    rw [iteratedDeriv_one]
    exact deriv_id x
  have hderiv2_f : ∀ x : ℝ, iteratedDeriv 2 f x = 0 := by
    intro x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hderiv1_f, deriv_const]
  refine ⟨strictMonoOn_id, fun _ ↦ strictMonoOn_id, hderiv2_f a, hderiv2_f b, ?_, ?_⟩
  · rw [egfmvtAux_self_right 1 f g (by norm_num) (fun _ ↦ by dsimp [g, a, b]; norm_num)]
    rw [hderiv1_f]
    dsimp [f, a, b]
    norm_num
  · intro ξ _hξ
    rw [hderiv2_f ξ, Fin.sum_univ_one]
    have hdg : deriv (g 0) ξ = 1 := deriv_id ξ
    rw [hdg, slopeQuotient_zero]
    dsimp [f, g, a, b]
    norm_num

/-- **Worked Example 4.2** (`main.tex:358-379`): for $n = 2$, $[a, b] = [0, 4]$, $f(x) = x^4 + 1$,
$g_1(x) = x^2 - 2x + 12$, and $g_2(x) = x^2 + 4x$, $\xi = 1 \in (0, 4)$ is the unique interior
point satisfying the Extended Generalized Flett's Mean Value Theorem equation (both sides equal
$24$). -/
theorem egfmvt_example :
    let a : ℝ := 0
    let b : ℝ := 4
    let f : ℝ → ℝ := fun x ↦ x ^ 4 + 1
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 - 2 * x + 12, fun x ↦ x ^ 2 + 4 * x]
    (∀ ξ ∈ Ioo a b,
      (iteratedDeriv 3 f ξ =
        slopeQuotient f 0 a b *
          ∑ i : Fin 2, deriv (g i) ξ / ((2 : ℝ) * slopeQuotient (g i) 0 a b)) ↔ ξ = 1) := by
  intro a b f g ξ _hξ
  have hderiv1 : iteratedDeriv 1 f = fun x : ℝ ↦ 4 * x ^ 3 := by
    ext x
    rw [iteratedDeriv_one]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 1) (4 * x ^ 3) x := by
      simpa using (hasDerivAt_pow 4 x).add_const (1 : ℝ)
    exact h1.deriv
  have hderiv2 : iteratedDeriv 2 f = fun x : ℝ ↦ 12 * x ^ 2 := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hderiv1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (4 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
    rw [h1.deriv]
    ring
  have hderiv3 : ∀ x : ℝ, iteratedDeriv 3 f x = 24 * x := by
    intro x
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hderiv2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2) (12 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (12 : ℝ)
    rw [h1.deriv]
    ring
  have hdg0 : deriv (g 0) ξ = 2 * ξ - 2 := by
    have heq : g 0 = fun t : ℝ ↦ 1 * t ^ 2 + (-2) * t + 12 := by
      ext t
      dsimp [g]
      ring
    rw [heq, deriv_quad_aux]
    ring
  have hdg1 : deriv (g 1) ξ = 2 * ξ + 4 := by
    have heq : g 1 = fun t : ℝ ↦ 1 * t ^ 2 + 4 * t + 0 := by
      ext t
      dsimp [g]
      ring
    rw [heq, deriv_quad_aux]
    ring
  rw [hderiv3 ξ, Fin.sum_univ_two, hdg0, hdg1, slopeQuotient_zero, slopeQuotient_zero,
    slopeQuotient_zero]
  have hf_val : (f b - f a) / (b - a) = 64 := by
    dsimp [f, a, b]
    norm_num
  have hg0_val : (g 0 b - g 0 a) / (b - a) = 2 := by
    dsimp [g, a, b]
    norm_num
  have hg1_val : (g 1 b - g 1 a) / (b - a) = 8 := by
    dsimp [g, a, b]
    norm_num
  rw [hf_val, hg0_val, hg1_val]
  constructor
  · intro heq
    linarith
  · rintro rfl
    norm_num

end

end Papers.arxiv_1604_07248
