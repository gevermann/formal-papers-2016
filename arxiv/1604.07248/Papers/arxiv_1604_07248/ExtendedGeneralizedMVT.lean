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
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Extended Generalized Mean Value Theorem

Formalization of Section 3 of `arXiv:1604.07248v1` (*Extended Generalised Flett's Mean Value
Theorem* by Rupali Pandey and Sahadeo Padhye, citing Mafuta 2014).

## Main declarations

- `Papers.arxiv_1604_07248.extended_generalized_mvt`: Extended Generalized Mean Value Theorem
  (`main.tex:210-239`) with the true denominator $n \ge 1$.
- `Papers.arxiv_1604_07248.egmvt_printed_formula_counterexample`: counterexample showing that the
  printed denominator $b - a$ in `main.tex:219` fails on the paper's own Example 3.2.
- `Papers.arxiv_1604_07248.egmvt_example`: verification of Example 3.2 (`main.tex:241-256`).
- `Papers.arxiv_1604_07248.extended_generalized_mvt_higher`: $k$-th derivative corollary
  (`main.tex:258-280`).

## Source correspondence

- Theorem 3.1 (`main.tex:210-239`): `extended_generalized_mvt` and
  `egmvt_printed_formula_counterexample`.
- Example 3.2 (`main.tex:241-256`): `egmvt_example`.
- Corollary 3.3 (`main.tex:258-280`): `extended_generalized_mvt_higher`.

## Formalization notes

In `main.tex:219`, the statement of Theorem 3.1 prints $(f(b) - f(a)) / (b - a)$ in front of the
sum instead of $(f(b) - f(a)) / n$ (as proved in `main.tex:237` and applied in `main.tex:252` and
`main.tex:266`), and tacitly requires $n \ge 1$. Both the counterexample to the printed denominator
and the repaired statement are formalized here.
-/

namespace Papers.arxiv_1604_07248

open Set Finset
open scoped BigOperators

private lemma continuousOn_sum_of_mem {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {D : Set ℝ}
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

private lemma deriv_quad (a b c x : ℝ) :
    deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) x = 2 * a * x + b := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (a * (2 * x ^ 1) + b * 1) x :=
    (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c
  rw [h1.deriv]
  ring

public section

/-- **Extended Generalized Mean Value Theorem** (`main.tex:210-239`, citing Mafuta 2014, with
corrected denominator $n \ge 1$): if $1 \le n$, $a < b$, $f$ and $g_1, \dots, g_n$ are continuous
on $[a, b]$ and differentiable on $(a, b)$ with $g'_i(x) \neq 0$ on $(a, b)$, then there exists
$\xi \in (a, b)$ such that
$$f'(\xi) = \frac{f(b) - f(a)}{n} \sum_{i=1}^n \frac{g'_i(\xi)}{g_i(b) - g_i(a)}.$$ -/
theorem extended_generalized_mvt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {g : Fin n → ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hgc : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgd : ∀ i, DifferentiableOn ℝ (g i) (Ioo a b))
    (hg' : ∀ i, ∀ x ∈ Ioo a b, deriv (g i) x ≠ 0) :
    ∃ ξ ∈ Ioo a b,
      deriv f ξ = ((f b - f a) / (n : ℝ)) *
        ∑ i : Fin n, deriv (g i) ξ / (g i b - g i a) := by
  have hg_diff_ne : ∀ i : Fin n, g i b - g i a ≠ 0 := by
    intro i
    obtain ⟨c, hc_mem, hc_eq⟩ := lagrange_mvt hab (hgc i) (hgd i)
    intro hzero
    rw [hzero, zero_div] at hc_eq
    exact hg' i c hc_mem hc_eq
  let c_coeff : Fin n → ℝ := fun i ↦ (f b - f a) / (g i b - g i a)
  let F : ℝ → ℝ := fun x ↦
    (n : ℝ) * (f x - f a) - ∑ i : Fin n, c_coeff i * (g i x - g i a)
  have hFc : ContinuousOn F (Icc a b) := by
    refine (continuousOn_const.mul (hfc.sub continuousOn_const)).sub ?_
    exact continuousOn_sum_of_mem univ fun i _ ↦
      continuousOn_const.mul ((hgc i).sub continuousOn_const)
  have hFa : F a = 0 := by
    simp [F]
  have hFb : F b = 0 := by
    dsimp [F, c_coeff]
    have hterm : ∀ i ∈ (univ : Finset (Fin n)),
        (f b - f a) / (g i b - g i a) * (g i b - g i a) = f b - f a := by
      intro i _
      exact div_mul_cancel₀ _ (hg_diff_ne i)
    rw [sum_congr rfl hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_zero hab hFc (hFa.trans hFb.symm)
  have hξ_nhds : Ioo a b ∈ nhds ξ := Ioo_mem_nhds hξ_mem.1 hξ_mem.2
  have hdf_ξ : DifferentiableAt ℝ f ξ := hfd.differentiableAt hξ_nhds
  have hdg_ξ : ∀ i, DifferentiableAt ℝ (g i) ξ := fun i ↦ (hgd i).differentiableAt hξ_nhds
  have hF_hasDeriv :
      HasDerivAt F
        ((n : ℝ) * deriv f ξ - ∑ i : Fin n, c_coeff i * deriv (g i) ξ) ξ := by
    have h1 : HasDerivAt (fun x ↦ (n : ℝ) * (f x - f a)) ((n : ℝ) * deriv f ξ) ξ :=
      (hdf_ξ.hasDerivAt.sub_const (f a)).const_mul (n : ℝ)
    have h2 :
        HasDerivAt (fun x ↦ ∑ i : Fin n, c_coeff i * (g i x - g i a))
          (∑ i : Fin n, c_coeff i * deriv (g i) ξ) ξ := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      exact ((hdg_ξ i).hasDerivAt.sub_const (g i a)).const_mul (c_coeff i)
    exact h1.sub h2
  have hderiv_eq :
      (n : ℝ) * deriv f ξ - ∑ i : Fin n, c_coeff i * deriv (g i) ξ = 0 := by
    rw [← hF_hasDeriv.deriv]
    exact hξ_deriv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨ξ, hξ_mem, ?_⟩
  have hmul : (n : ℝ) * deriv f ξ = ∑ i : Fin n, c_coeff i * deriv (g i) ξ :=
    sub_eq_zero.mp hderiv_eq
  have hdiv : deriv f ξ = (∑ i : Fin n, c_coeff i * deriv (g i) ξ) / (n : ℝ) :=
    eq_div_of_mul_eq hn_ne (by linarith)
  rw [hdiv]
  have hsum_rw :
      ∑ i : Fin n, c_coeff i * deriv (g i) ξ =
        (f b - f a) * ∑ i : Fin n, deriv (g i) ξ / (g i b - g i a) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [c_coeff]
    ring
  rw [hsum_rw]
  ring

/-- **Counterexample to the printed denominator in Theorem 3.1** (`main.tex:219`): on $[0, 3]$
with $n = 2$, $f(x) = x + 1$, $g_1(x) = x^2 + 4x - 4$, and $g_2(x) = x^2 + 3x$, all hypotheses of
Theorem 3.1 hold, yet no $\xi \in (0, 3)$ satisfies the printed formula with $b - a = 3$ in the
denominator. -/
theorem egmvt_printed_formula_counterexample :
    let a : ℝ := 0
    let b : ℝ := 3
    let f : ℝ → ℝ := fun x ↦ x + 1
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 + 4 * x - 4, fun x ↦ x ^ 2 + 3 * x]
    (∀ i, ∀ x ∈ Ioo a b, deriv (g i) x ≠ 0) ∧
      ∀ ξ ∈ Ioo a b,
        deriv f ξ ≠ ((f b - f a) / (b - a)) *
          ∑ i : Fin 2, deriv (g i) ξ / (g i b - g i a) := by
  intro a b f g
  have hdf : ∀ x : ℝ, deriv f x = 1 := fun x ↦
    ((hasDerivAt_id x).add_const (1 : ℝ)).deriv
  have hdg0 : ∀ x : ℝ, deriv (g 0) x = 2 * x + 4 := by
    intro x
    have heq : g 0 = fun t : ℝ ↦ 1 * t ^ 2 + 4 * t + (-4) := by
      ext t
      dsimp [g]
      ring
    rw [heq, deriv_quad]
    ring
  have hdg1 : ∀ x : ℝ, deriv (g 1) x = 2 * x + 3 := by
    intro x
    have heq : g 1 = fun t : ℝ ↦ 1 * t ^ 2 + 3 * t + 0 := by
      ext t
      dsimp [g]
      ring
    rw [heq, deriv_quad]
    ring
  refine ⟨?_, ?_⟩
  · intro i x hx
    fin_cases i
    · dsimp
      rw [hdg0 x]
      linarith [hx.1]
    · dsimp
      rw [hdg1 x]
      linarith [hx.1]
  · intro ξ hξ
    rw [hdf ξ, Fin.sum_univ_two, hdg0 ξ, hdg1 ξ]
    have hg0_val : g 0 b - g 0 a = 21 := by
      dsimp [g, a, b]
      norm_num
    have hg1_val : g 1 b - g 1 a = 18 := by
      dsimp [g, a, b]
      norm_num
    have hf_val : (f b - f a) / (b - a) = 1 := by
      dsimp [f, a, b]
      norm_num
    rw [hg0_val, hg1_val, hf_val]
    linarith [hξ.2]

/-- **Worked Example 3.2** (`main.tex:241-256`, citing Mafuta 2014): for $f(x) = x + 1$,
$g_1(x) = x^2 + 4x - 4$, and $g_2(x) = x^2 + 3x$ on $[0, 3]$, the unique $\xi \in (0, 3)$
satisfying the Extended Generalized Mean Value Theorem is $\xi = 3 / 2$. -/
theorem egmvt_example :
    let a : ℝ := 0
    let b : ℝ := 3
    let f : ℝ → ℝ := fun x ↦ x + 1
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 + 4 * x - 4, fun x ↦ x ^ 2 + 3 * x]
    (∀ ξ ∈ Ioo a b,
      (deriv f ξ = ((f b - f a) / (2 : ℝ)) *
        ∑ i : Fin 2, deriv (g i) ξ / (g i b - g i a)) ↔ ξ = 3 / 2) := by
  intro a b f g ξ _hξ
  have hdf : deriv f ξ = 1 :=
    ((hasDerivAt_id ξ).add_const (1 : ℝ)).deriv
  have hdg0 : deriv (g 0) ξ = 2 * ξ + 4 := by
    have heq : g 0 = fun t : ℝ ↦ 1 * t ^ 2 + 4 * t + (-4) := by
      ext t
      dsimp [g]
      ring
    rw [heq, deriv_quad]
    ring
  have hdg1 : deriv (g 1) ξ = 2 * ξ + 3 := by
    have heq : g 1 = fun t : ℝ ↦ 1 * t ^ 2 + 3 * t + 0 := by
      ext t
      dsimp [g]
      ring
    rw [heq, deriv_quad]
    ring
  rw [hdf, Fin.sum_univ_two, hdg0, hdg1]
  have hg0_val : g 0 b - g 0 a = 21 := by
    dsimp [g, a, b]
    norm_num
  have hg1_val : g 1 b - g 1 a = 18 := by
    dsimp [g, a, b]
    norm_num
  have hf_val : (f b - f a) / (2 : ℝ) = 3 / 2 := by
    dsimp [f, a, b]
    norm_num
  rw [hg0_val, hg1_val, hf_val]
  constructor
  · intro heq
    linarith
  · rintro rfl
    norm_num

/-- **Higher-order Extended Generalized Mean Value Theorem** (`main.tex:258-280`, Corollary 3.3,
citing Mafuta 2014): if $1 \le n$, $1 \le k$, $a < b$, $f^{(k-1)}$ and $g_i^{(k-1)}$ are
continuous on $[a, b]$ and differentiable on $(a, b)$ with $g_i^{(k)}(x) \neq 0$ on $(a, b)$, then
there exists $\xi \in (a, b)$ such that
$$f^{(k)}(\xi) = \frac{f^{(k-1)}(b) - f^{(k-1)}(a)}{n}
  \sum_{i=1}^n \frac{g_i^{(k)}(\xi)}{g_i^{(k-1)}(b) - g_i^{(k-1)}(a)}.$$ -/
theorem extended_generalized_mvt_higher {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {g : Fin n → ℝ → ℝ}
    (hfc : ContinuousOn (iteratedDeriv (k - 1) f) (Icc a b))
    (hfd : DifferentiableOn ℝ (iteratedDeriv (k - 1) f) (Ioo a b))
    (hgc : ∀ i, ContinuousOn (iteratedDeriv (k - 1) (g i)) (Icc a b))
    (hgd : ∀ i, DifferentiableOn ℝ (iteratedDeriv (k - 1) (g i)) (Ioo a b))
    (hg' : ∀ i, ∀ x ∈ Ioo a b, iteratedDeriv k (g i) x ≠ 0) :
    ∃ ξ ∈ Ioo a b,
      iteratedDeriv k f ξ =
        ((iteratedDeriv (k - 1) f b - iteratedDeriv (k - 1) f a) / (n : ℝ)) *
          ∑ i : Fin n, iteratedDeriv k (g i) ξ /
            (iteratedDeriv (k - 1) (g i) b - iteratedDeriv (k - 1) (g i) a) := by
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hderiv_iter :
      ∀ (h : ℝ → ℝ) (x : ℝ), deriv (iteratedDeriv (k - 1) h) x = iteratedDeriv k h x := by
    intro h x
    rw [← iteratedDeriv_succ, hk_succ]
  have hg'_deriv : ∀ i, ∀ x ∈ Ioo a b, deriv (iteratedDeriv (k - 1) (g i)) x ≠ 0 := by
    intro i x hx
    rw [hderiv_iter]
    exact hg' i x hx
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    extended_generalized_mvt hn hab hfc hfd hgc hgd hg'_deriv
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [← hderiv_iter f ξ]
  simpa [hderiv_iter] using hξ_eq

end

end Papers.arxiv_1604_07248
