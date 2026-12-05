module

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Real $h(x)$-Fibonacci Polynomials

Formalizes Section 2 of Cristina Flaut, Vitalii Shpakivskyi, and Elena Vlad,
*"On $h(x)$ -- Fibonacci polynomials in an arbitrary algebra"* (`arXiv:1611.04993v1`).
Given a real polynomial $h \in \mathbb{R}[X]$, the $h(x)$-Fibonacci polynomials
$F_{h,n}(x)$ satisfy $F_{h,0}(x) = 0$, $F_{h,1}(x) = 1$, and
$F_{h,n+2}(x) = h(x) F_{h,n+1}(x) + F_{h,n}(x)$.

## Main declarations

- `realHFibPoly`, `realHFib`: the $n$-th $h(x)$-Fibonacci polynomial and its evaluation at
  $x \in \mathbb{R}$ (Eq. (1)).
- `charRootPlus`, `charRootMinus`: the characteristic roots
  $\alpha(x), \beta(x) = (h(x) \pm \sqrt{h(x)^2 + 4}) / 2$ (Eq. (3)).
- `realHFib_generating_powerSeries`, `realHFib_generating_tsum`: formal and analytic generating
  functions $g(t) = t / (1 - h(x) t - t^2)$ (Section 2, Property 1).
- `realHFib_eq_sum_choose`, `realHFib_eq_sum_choose_odd`, `realHFib_eq_chebyshevU`,
  `realHFib_binet`, `tendsto_realHFib_succ_div`, `sum_realHFib_eq`, `realHFib_catalan`,
  `realHFib_vajda`, `realHFib_eq_sum_iteratedDeriv`: Properties 2–10 of Section 2 (Eqs. (2)–(5)).

## Source correspondence

- `main.tex` (`arXiv:1611.04993v1`), Section 1 (Eq. (1)) and Section 2 (Properties 1–10,
  Eqs. (2)–(5)).

## Formalization notes

Properties 1–4 and 6–10 make explicit the natural domain conditions implicit in the source
($1 \le n$, $r \le n$, $h(x) \ne 0$, $|t|\alpha(x) < 1$, and $|t||\beta(x)| < 1$); in particular,
Property 6 (`tendsto_realHFib_succ_div`) requires $h(x) > 0$ (see `README.md`).
-/

public section

namespace Papers.arxiv_1611_04993

open Polynomial

/-- The $n$-th $h(x)$-Fibonacci polynomial $F_{h,n} \in \mathbb{R}[X]$, obtained by composing
the $n$-th Fibonacci polynomial with $h \in \mathbb{R}[X]$ (Eq. (1)). -/
@[expose] noncomputable def realHFibPoly (h : ℝ[X]) (n : ℕ) : ℝ[X] :=
  (Polynomial.fibonacciPoly ℝ n).comp h

/-- Evaluation $F_{h,n}(x)$ of the $n$-th $h(x)$-Fibonacci polynomial at $x \in \mathbb{R}$. -/
@[expose] noncomputable def realHFib (h : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  (realHFibPoly h n).eval x

theorem realHFibPoly_def (h : ℝ[X]) (n : ℕ) :
    realHFibPoly h n = (Polynomial.fibonacciPoly ℝ n).comp h :=
  rfl

theorem realHFib_def (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    realHFib h n x = (realHFibPoly h n).eval x :=
  rfl

@[simp]
theorem realHFibPoly_zero (h : ℝ[X]) : realHFibPoly h 0 = 0 := by
  simp [realHFibPoly_def, Polynomial.fibonacciPoly_zero]

@[simp]
theorem realHFibPoly_one (h : ℝ[X]) : realHFibPoly h 1 = 1 := by
  simp [realHFibPoly_def, Polynomial.fibonacciPoly_one]

theorem realHFibPoly_add_two (h : ℝ[X]) (n : ℕ) :
    realHFibPoly h (n + 2) = h * realHFibPoly h (n + 1) + realHFibPoly h n := by
  simp [realHFibPoly_def, Polynomial.fibonacciPoly_add_two, Polynomial.add_comp,
    Polynomial.mul_comp]

@[simp]
theorem realHFib_zero (h : ℝ[X]) (x : ℝ) : realHFib h 0 x = 0 := by
  simp [realHFib_def]

@[simp]
theorem realHFib_one (h : ℝ[X]) (x : ℝ) : realHFib h 1 x = 1 := by
  simp [realHFib_def]

theorem realHFib_add_two (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    realHFib h (n + 2) x = h.eval x * realHFib h (n + 1) x + realHFib h n x := by
  simp [realHFib_def, realHFibPoly_add_two]

/-- Equivalence between $F_{h,n}(x)$ and the Horadam sequence with parameters
$(0, 1, h(x), 1)$. -/
theorem realHFib_eq_horadam (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    realHFib h n x = LinearRecurrence.horadam 0 1 (h.eval x) 1 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [realHFib_add_two, LinearRecurrence.horadam_add_two, ih (n + 1) (by omega),
        ih n (by omega), one_mul]

/-- Larger root $\alpha(x) = \frac{h(x) + \sqrt{h^2(x) + 4}}{2}$ of $v^2 - h(x)v - 1 = 0$
(Eq. (3)). -/
@[expose] noncomputable def charRootPlus (h : ℝ[X]) (x : ℝ) : ℝ :=
  LinearRecurrence.horadamRootPlus (h.eval x) 1

/-- Smaller root $\beta(x) = \frac{h(x) - \sqrt{h^2(x) + 4}}{2}$ of $v^2 - h(x)v - 1 = 0$
(Eq. (3)). -/
@[expose] noncomputable def charRootMinus (h : ℝ[X]) (x : ℝ) : ℝ :=
  LinearRecurrence.horadamRootMinus (h.eval x) 1

theorem charRootPlus_def (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x = (h.eval x + Real.sqrt (h.eval x ^ 2 + 4)) / 2 := by
  simp [charRootPlus, LinearRecurrence.horadamRootPlus_def]

theorem charRootMinus_def (h : ℝ[X]) (x : ℝ) :
    charRootMinus h x = (h.eval x - Real.sqrt (h.eval x ^ 2 + 4)) / 2 := by
  simp [charRootMinus, LinearRecurrence.horadamRootMinus_def]

private lemma disc_pos (s : ℝ) : 0 < s ^ 2 + 4 * 1 := by
  nlinarith [sq_nonneg s]

private lemma disc_nonneg (s : ℝ) : 0 ≤ s ^ 2 + 4 * 1 :=
  le_of_lt (disc_pos s)

theorem charRootPlus_add_charRootMinus (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x + charRootMinus h x = h.eval x :=
  LinearRecurrence.horadamRootPlus_add_horadamRootMinus (h.eval x) 1

theorem charRootPlus_sub_charRootMinus (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x - charRootMinus h x = Real.sqrt (h.eval x ^ 2 + 4) := by
  simpa [charRootPlus, charRootMinus] using
    LinearRecurrence.horadamRootPlus_sub_horadamRootMinus (h.eval x) 1

theorem charRootPlus_sub_charRootMinus_ne_zero (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x - charRootMinus h x ≠ 0 :=
  sub_ne_zero.mpr (LinearRecurrence.horadamRootPlus_ne_horadamRootMinus (disc_pos (h.eval x)))

theorem charRootPlus_mul_charRootMinus (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x * charRootMinus h x = -1 := by
  simpa [charRootPlus, charRootMinus] using
    LinearRecurrence.horadamRootPlus_mul_horadamRootMinus (disc_nonneg (h.eval x))

theorem charRootPlus_pos (h : ℝ[X]) (x : ℝ) : 0 < charRootPlus h x := by
  rw [charRootPlus_def]
  have hlt : |h.eval x| < Real.sqrt (h.eval x ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le (h.eval x)]

theorem charRootPlus_ne_zero (h : ℝ[X]) (x : ℝ) : charRootPlus h x ≠ 0 :=
  ne_of_gt (charRootPlus_pos h x)

theorem charRootMinus_ne_zero (h : ℝ[X]) (x : ℝ) : charRootMinus h x ≠ 0 := by
  intro h0
  have hmul := charRootPlus_mul_charRootMinus h x
  rw [h0, mul_zero] at hmul
  norm_num at hmul

theorem charRootPlus_sq (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x ^ 2 = h.eval x * charRootPlus h x + 1 := by
  have hadd := charRootPlus_add_charRootMinus h x
  have hmul := charRootPlus_mul_charRootMinus h x
  linear_combination charRootPlus h x * hadd - hmul

theorem charRootMinus_sq (h : ℝ[X]) (x : ℝ) :
    charRootMinus h x ^ 2 = h.eval x * charRootMinus h x + 1 := by
  have hadd := charRootPlus_add_charRootMinus h x
  have hmul := charRootPlus_mul_charRootMinus h x
  linear_combination charRootMinus h x * hadd - hmul

theorem charRootPlus_div_charRootMinus (h : ℝ[X]) (x : ℝ) :
    charRootPlus h x / charRootMinus h x = -(charRootPlus h x ^ 2) := by
  rw [div_eq_iff (charRootMinus_ne_zero h x)]
  calc
    charRootPlus h x = -(charRootPlus h x * (-1)) := by ring
    _ = -(charRootPlus h x * (charRootPlus h x * charRootMinus h x)) := by
        rw [charRootPlus_mul_charRootMinus]
    _ = -(charRootPlus h x ^ 2) * charRootMinus h x := by ring

theorem charRootMinus_div_charRootPlus (h : ℝ[X]) (x : ℝ) :
    charRootMinus h x / charRootPlus h x = -(charRootMinus h x ^ 2) := by
  rw [div_eq_iff (charRootPlus_ne_zero h x)]
  calc
    charRootMinus h x = -(charRootMinus h x * (-1)) := by ring
    _ = -(charRootMinus h x * (charRootPlus h x * charRootMinus h x)) := by
        rw [charRootPlus_mul_charRootMinus]
    _ = -(charRootMinus h x ^ 2) * charRootPlus h x := by ring

theorem abs_charRootMinus_lt_charRootPlus (h : ℝ[X]) (x : ℝ) (hh : 0 < h.eval x) :
    |charRootMinus h x| < charRootPlus h x := by
  have hpos := charRootPlus_pos h x
  have hmul := charRootPlus_mul_charRootMinus h x
  have habs_mul : charRootPlus h x * |charRootMinus h x| = 1 := by
    have : |charRootPlus h x * charRootMinus h x| = 1 := by rw [hmul]; norm_num
    rwa [abs_mul, abs_of_pos hpos] at this
  have hgt_one : 1 < charRootPlus h x := by
    rw [charRootPlus_def]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h2 : 2 < Real.sqrt (h.eval x ^ 2 + 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_pos hh])
    linarith
  nlinarith

/-- **Section 2, Property 5 (Binet formula, Eq. (4))**:
$F_{h,n}(x) = \frac{\alpha(x)^n - \beta(x)^n}{\alpha(x) - \beta(x)}$ for all $n \in \mathbb{N}$. -/
theorem realHFib_binet (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    realHFib h n x =
      (charRootPlus h x ^ n - charRootMinus h x ^ n) /
        (charRootPlus h x - charRootMinus h x) := by
  rw [realHFib_eq_horadam]
  exact LinearRecurrence.horadam_real_hyperbolic_zero_one (disc_pos (h.eval x)) n

/-- **Section 2, Property 1 (Formal power series generating function)**:
In $\mathbb{R}\llbracket T \rrbracket$,
$(\sum_{n=0}^\infty F_{h,n}(x) T^n)(1 - h(x)T - T^2) = T$. -/
theorem realHFib_generating_powerSeries (h : ℝ[X]) (x : ℝ) :
    (PowerSeries.mk fun n ↦ realHFib h n x) *
        (1 - PowerSeries.C (h.eval x) * PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X := by
  ext n
  set G : PowerSeries ℝ := PowerSeries.mk fun k ↦ realHFib h k x
  have hsplit : G * (1 - PowerSeries.C (h.eval x) * PowerSeries.X - PowerSeries.X ^ 2) =
      G - PowerSeries.C (h.eval x) * (PowerSeries.X * G) -
        PowerSeries.X * (PowerSeries.X * G) := by
    ring
  rw [hsplit]
  rcases n with _ | _ | n
  · simp [G]
  · simp [G]
  · simp only [G, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_X, Nat.reduceEqDiff, ↓reduceIte]
    rw [realHFib_add_two]
    ring

/-- **Section 2, Property 1 (Analytic generating function)**:
For $|t| \alpha(x) < 1$ and $|t| |\beta(x)| < 1$, the series $\sum_{n=0}^\infty F_{h,n}(x) t^n$
converges to $\frac{t}{1 - h(x) t - t^2}$. -/
theorem realHFib_generating_tsum (h : ℝ[X]) (x t : ℝ)
    (htα : |t| * charRootPlus h x < 1) (htβ : |t| * |charRootMinus h x| < 1) :
    ∑' n : ℕ, realHFib h n x * t ^ n = t / (1 - h.eval x * t - t ^ 2) := by
  set α := charRootPlus h x
  set β := charRootMinus h x
  set d := α - β
  have hd : d ≠ 0 := charRootPlus_sub_charRootMinus_ne_zero h x
  have hα_pos : 0 < α := charRootPlus_pos h x
  have hαt : ‖α * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα_pos, mul_comm]
    exact htα
  have hβt : ‖β * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact htβ
  have hsumα : Summable (fun n : ℕ ↦ (α * t) ^ n) :=
    summable_geometric_of_norm_lt_one hαt
  have hsumβ : Summable (fun n : ℕ ↦ (β * t) ^ n) :=
    summable_geometric_of_norm_lt_one hβt
  have hterm : (fun n : ℕ ↦ realHFib h n x * t ^ n) =
      fun n : ℕ ↦ d⁻¹ * ((α * t) ^ n - (β * t) ^ n) := by
    ext n
    rw [realHFib_binet, div_eq_inv_mul, mul_pow, mul_pow]
    ring
  rw [hterm, tsum_mul_left, hsumα.tsum_sub hsumβ,
    tsum_geometric_of_norm_lt_one hαt, tsum_geometric_of_norm_lt_one hβt]
  have hαβ_add : α + β = h.eval x := charRootPlus_add_charRootMinus h x
  have hαβ_mul : α * β = -1 := charRootPlus_mul_charRootMinus h x
  have hden : (1 - α * t) * (1 - t * β) = 1 - t * h.eval x - t ^ 2 := by
    linear_combination -t * hαβ_add + t ^ 2 * hαβ_mul
  have hd_eq : α - β = d := rfl
  have hgoal : d⁻¹ * ((1 - α * t)⁻¹ - (1 - t * β)⁻¹) = t / (1 - t * h.eval x - t ^ 2) := by
    rw [← hden, ← hd_eq]
    have h1a : 1 - α * t ≠ 0 := by
      intro h0
      have : ‖α * t‖ = 1 := by
        have : α * t = 1 := by linarith
        rw [this, norm_one]
      linarith
    have h1b : 1 - t * β ≠ 0 := by
      intro h0
      have : ‖β * t‖ = 1 := by
        have : β * t = 1 := by linarith
        rw [this, norm_one]
      linarith
    have hfrac : (1 - α * t)⁻¹ - (1 - t * β)⁻¹ =
        (α - β) * t * ((1 - α * t) * (1 - t * β))⁻¹ := by
      rw [inv_sub_inv h1a h1b, div_eq_mul_inv]
      congr 1
      ring
    rw [hfrac, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, mul_comm, div_eq_inv_mul]
  simpa only [mul_comm (h.eval x) t, mul_comm β t] using hgoal

/-- **Section 2, Property 2 (Eq. (2))**:
For $n \ge 1$,
$F_{h,n}(x) = \sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \binom{n-k-1}{k} h(x)^{n-2k-1}$. -/
theorem realHFib_eq_sum_choose (h : ℝ[X]) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    realHFib h n x =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        ((n - k - 1).choose k : ℝ) * h.eval x ^ (n - 2 * k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, realHFib_def, realHFibPoly_def,
    Polynomial.fibonacciPoly_succ_eq_sum, Polynomial.sum_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : m + 1 - 2 * k - 1 = m - 2 * k := by omega
  have hsub' : m + 1 - k - 1 = m - k := by omega
  simp only [Polynomial.coe_evalRingHom, hsub, hsub', Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]

/-- **Section 2, Property 3**:
For $n \ge 1$,
$F_{h,n}(x) = 2^{1-n}
\sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \binom{n}{2k+1} h(x)^{n-2k-1} (h(x)^2 + 4)^k$. -/
theorem realHFib_eq_sum_choose_odd (h : ℝ[X]) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    realHFib h n x =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          (n.choose (2 * k + 1) : ℝ) * h.eval x ^ (n - 2 * k - 1) *
            (h.eval x ^ 2 + 4) ^ k := by
  set s := h.eval x
  set r := Real.sqrt (s ^ 2 + 4)
  have hr_sq : r ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by nlinarith [sq_nonneg s])
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0] at hr_sq
    nlinarith [sq_nonneg s]
  have hα : charRootPlus h x = (s + r) / 2 := charRootPlus_def h x
  have hβ : charRootMinus h x = (s - r) / 2 := charRootMinus_def h x
  have hsub : charRootPlus h x - charRootMinus h x = r := charRootPlus_sub_charRootMinus h x
  rw [realHFib_binet, hsub, hα, hβ, div_pow, div_pow, ← sub_div, div_div]
  have hbin_add : (s + r) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * s ^ (n - j) * r ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hbin_sub : (s - r) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * s ^ (n - j) * ((-1 : ℝ) ^ j * r ^ j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [neg_pow]
      ring
  have hdiff : (s + r) ^ n - (s - r) ^ n =
      2 * r * ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (n.choose (2 * k + 1) : ℝ) * s ^ (n - 2 * k - 1) * (s ^ 2 + 4) ^ k := by
    rw [hbin_add, hbin_sub, ← Finset.sum_sub_distrib]
    set oddSet := (Finset.range ((n - 1) / 2 + 1)).image (fun k ↦ 2 * k + 1)
    have hsub_set : oddSet ⊆ Finset.range (n + 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢
      omega
    have hsum_odd :
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * s ^ (n - j) * r ^ j -
            (n.choose j : ℝ) * s ^ (n - j) * ((-1 : ℝ) ^ j * r ^ j)) =
        ∑ j ∈ oddSet,
          ((n.choose j : ℝ) * s ^ (n - j) * r ^ j -
            (n.choose j : ℝ) * s ^ (n - j) * ((-1 : ℝ) ^ j * r ^ j)) := by
      symm
      refine Finset.sum_subset hsub_set fun j hj hnotmem ↦ ?_
      rw [Finset.mem_range] at hj
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have heven : (-1 : ℝ) ^ j = 1 := by
          subst hk
          simp [← two_mul, pow_mul]
        rw [heven]
        ring
      · exfalso
        apply hnotmem
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk.symm⟩
    rw [hsum_odd, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    have hrpow : r ^ (2 * k + 1) = r * (s ^ 2 + 4) ^ k := by
      rw [pow_succ', pow_mul, hr_sq]
    have hsub_idx : n - (2 * k + 1) = n - 2 * k - 1 := by omega
    rw [hodd, hrpow, hsub_idx]
    ring
  rw [hdiff]
  have h2pow : (2 : ℝ) ^ (1 - (n : ℤ)) = 2 * ((2 : ℝ) ^ n)⁻¹ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, div_eq_mul_inv]
  rw [h2pow]
  field_simp [hr_ne]

/-- **Section 2, Property 4**:
For $n \ge 1$, $F_{h,n}(x) = i^{n-1} U_{n-1}\left(\frac{h(x)}{2i}\right)$, where $U_m$ is the
Chebyshev polynomial of the second kind. -/
theorem realHFib_eq_chebyshevU (h : ℝ[X]) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (realHFib h n x : ℂ) =
      Complex.I ^ (n - 1) *
        (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval
          (((Polynomial.eval x h : ℝ) : ℂ) / (2 * Complex.I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  set s : ℂ := ((Polynomial.eval x h : ℝ) : ℂ)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp only [Nat.reduceAdd, realHFib_add_two, realHFib_one, realHFib_zero, mul_one, add_zero,
        pow_one, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, s]
      field_simp [Complex.I_ne_zero]
    · rw [realHFib_add_two, Complex.ofReal_add, Complex.ofReal_mul,
        ih (m + 1) (by omega), ih m (by omega)]
      have hU : Polynomial.Chebyshev.U ℂ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℂ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℂ (m : ℤ) := by
        have := Polynomial.Chebyshev.U_add_two ℂ (m : ℤ)
        simp only [Nat.cast_add, Nat.cast_ofNat] at this ⊢
        exact this
      rw [hU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hp1 : Complex.I ^ (m + 2) = Complex.I ^ 2 * Complex.I ^ m := by ring
      have hp2 : Complex.I ^ (m + 1) = Complex.I * Complex.I ^ m := by ring
      rw [hp1, hp2, show ((Polynomial.eval x h : ℝ) : ℂ) = s from rfl]
      field_simp [Complex.I_ne_zero]
      linear_combination eval (s / (Complex.I * 2)) (Chebyshev.U ℂ ↑m) * Complex.I_mul_I

/-- **Section 2, Property 6**:
For $h(x) > 0$, $\lim_{n \to \infty} \frac{F_{h,n+1}(x)}{F_{h,n}(x)} = \alpha(x)$. -/
theorem tendsto_realHFib_succ_div (h : ℝ[X]) (x : ℝ) (hh : 0 < h.eval x) :
    Filter.Tendsto (fun n : ℕ ↦ realHFib h (n + 1) x / realHFib h n x)
      Filter.atTop (nhds (charRootPlus h x)) := by
  set α := charRootPlus h x
  set β := charRootMinus h x
  have hα_pos : 0 < α := charRootPlus_pos h x
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hd_ne : α - β ≠ 0 := charRootPlus_sub_charRootMinus_ne_zero h x
  have hratio : ‖β / α‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hα_pos, div_lt_one hα_pos]
    exact abs_charRootMinus_lt_charRootPlus h x hh
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ (β / α) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio
  have htend1 : Filter.Tendsto (fun n : ℕ ↦ (β / α) ^ (n + 1)) Filter.atTop (nhds 0) :=
    htend0.comp (Filter.tendsto_add_atTop_nat 1)
  have hnum : Filter.Tendsto (fun n : ℕ ↦ α * (1 - (β / α) ^ (n + 1)))
      Filter.atTop (nhds (α * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub htend1)
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - (β / α) ^ n)
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub htend0
  have hquot : Filter.Tendsto (fun n : ℕ ↦ α * (1 - (β / α) ^ (n + 1)) / (1 - (β / α) ^ n))
      Filter.atTop (nhds α) := by
    have hd : Filter.Tendsto (fun n : ℕ ↦ α * (1 - (β / α) ^ (n + 1)) / (1 - (β / α) ^ n))
        Filter.atTop (nhds (α * (1 - 0) / (1 - 0))) :=
      hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [sub_zero, mul_one, div_one] using hd
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hαn : α ^ n ≠ 0 := pow_ne_zero n hα_ne
  have hsub_ne : α ^ n - β ^ n ≠ 0 := by
    intro h0
    have heq : α ^ n = β ^ n := sub_eq_zero.mp h0
    have habs : α ^ n = |β| ^ n := by
      rw [← abs_of_pos (pow_pos hα_pos n), heq, abs_pow]
    have hlt : |β| ^ n < α ^ n :=
      pow_lt_pow_left₀ (abs_charRootMinus_lt_charRootPlus h x hh) (abs_nonneg β) (by omega)
    linarith
  rw [realHFib_binet, realHFib_binet, div_div_div_cancel_right₀ hd_ne]
  change α * (1 - (β / α) ^ (n + 1)) / (1 - (β / α) ^ n) =
    (α ^ (n + 1) - β ^ (n + 1)) / (α ^ n - β ^ n)
  rw [div_pow, div_pow, pow_succ α n]
  field_simp [hα_ne, hαn, hsub_ne]

/-- **Section 2, Property 7 (denominator-cleared form of Eq. (5))**:
$h(x) \sum_{k=1}^n F_{h,k}(x) = F_{h,n+1}(x) + F_{h,n}(x) - 1$. -/
theorem mul_sum_realHFib_eq (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    h.eval x * ∑ k ∈ Finset.Icc 1 n, realHFib h k x =
      realHFib h (n + 1) x + realHFib h n x - 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih, realHFib_add_two]
    ring

/-- **Section 2, Property 7 (Eq. (5))**:
For $h(x) \ne 0$, $\sum_{k=1}^n F_{h,k}(x) = \frac{F_{h,n+1}(x) + F_{h,n}(x) - 1}{h(x)}$. -/
theorem sum_realHFib_eq (h : ℝ[X]) (n : ℕ) (x : ℝ) (hh : h.eval x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, realHFib h k x =
      (realHFib h (n + 1) x + realHFib h n x - 1) / h.eval x := by
  rw [eq_div_iff hh, mul_comm, mul_sum_realHFib_eq]

/-- **Section 2, Property 8 (Catalan identity for real $h(x)$-Fibonacci polynomials)**:
For $r \le n$, $F_{h,n-r}(x) F_{h,n+r}(x) - F_{h,n}(x)^2 = (-1)^{n-r-1} F_{h,r}(x)^2$. -/
theorem realHFib_catalan (h : ℝ[X]) {n r : ℕ} (hr : r ≤ n) (x : ℝ) :
    realHFib h (n - r) x * realHFib h (n + r) x - realHFib h n x ^ 2 =
      (-1 : ℝ) ^ ((n : ℤ) - r - 1) * realHFib h r x ^ 2 := by
  set α := charRootPlus h x
  set β := charRootMinus h x
  have hd : α - β ≠ 0 := charRootPlus_sub_charRootMinus_ne_zero h x
  have hαβ : α * β = -1 := charRootPlus_mul_charRootMinus h x
  rw [realHFib_binet, realHFib_binet, realHFib_binet, realHFib_binet]
  have h_idx : (n - r) + (n + r) = 2 * n := by omega
  have h_zpow : -((-1 : ℝ) ^ (n - r)) = (-1 : ℝ) ^ ((n : ℤ) - r - 1) := by
    have hexp : ((n : ℤ) - r - 1) + 1 = ((n - r : ℕ) : ℤ) := by omega
    have hmul1 : (-1 : ℝ) ^ ((n : ℤ) - r - 1) * (-1 : ℝ) = (-1 : ℝ) ^ (n - r) := by
      calc
        (-1 : ℝ) ^ ((n : ℤ) - r - 1) * (-1 : ℝ) = (-1 : ℝ) ^ (((n : ℤ) - r - 1) + 1) := by
          rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        _ = (-1 : ℝ) ^ (((n - r : ℕ) : ℤ)) := by rw [hexp]
        _ = (-1 : ℝ) ^ (n - r) := zpow_natCast _ _
    linarith
  have h_anr : α ^ (n + r) = α ^ (n - r) * α ^ (2 * r) := by
    rw [← pow_add, show (n - r) + 2 * r = n + r by omega]
  have h_bnr : β ^ (n + r) = β ^ (n - r) * β ^ (2 * r) := by
    rw [← pow_add, show (n - r) + 2 * r = n + r by omega]
  have h_an : α ^ n = α ^ (n - r) * α ^ r := by
    rw [← pow_add, show (n - r) + r = n by omega]
  have h_bn : β ^ n = β ^ (n - r) * β ^ r := by
    rw [← pow_add, show (n - r) + r = n by omega]
  have hnum : (α ^ (n - r) - β ^ (n - r)) * (α ^ (n + r) - β ^ (n + r)) -
      (α ^ n - β ^ n) ^ 2 =
      (-1 : ℝ) ^ ((n : ℤ) - r - 1) * (α ^ r - β ^ r) ^ 2 := by
    calc
      (α ^ (n - r) - β ^ (n - r)) * (α ^ (n + r) - β ^ (n + r)) - (α ^ n - β ^ n) ^ 2
        = (α ^ ((n - r) + (n + r)) + β ^ ((n - r) + (n + r))) -
            (α ^ (2 * n) + β ^ (2 * n)) -
            α ^ (n - r) * β ^ (n + r) - β ^ (n - r) * α ^ (n + r) +
            2 * (α ^ n * β ^ n) := by
          rw [pow_add, pow_add, show 2 * n = n + n by omega, pow_add]
          ring
      _ = -((α * β) ^ (n - r) * (α ^ r - β ^ r) ^ 2) := by
          rw [h_idx, h_anr, h_bnr, h_an, h_bn, mul_pow]
          ring
      _ = -((-1 : ℝ) ^ (n - r)) * (α ^ r - β ^ r) ^ 2 := by
          rw [hαβ]
          ring
      _ = (-1 : ℝ) ^ ((n : ℤ) - r - 1) * (α ^ r - β ^ r) ^ 2 := by
          rw [h_zpow]
  change ((α ^ (n - r) - β ^ (n - r)) / (α - β)) * ((α ^ (n + r) - β ^ (n + r)) / (α - β)) -
      ((α ^ n - β ^ n) / (α - β)) ^ 2 =
    (-1 : ℝ) ^ ((n : ℤ) - r - 1) * ((α ^ r - β ^ r) / (α - β)) ^ 2
  rw [div_mul_div_comm, ← sq, div_pow, ← sub_div, div_pow, mul_div_assoc', hnum]

/-- **Section 2, Property 9 (Vajda / d'Ocagne-type identity)**:
If $a + b = c + d$ and $r \le a, b, c, d$, then
$F_{h,a}(x) F_{h,b}(x) - F_{h,c}(x) F_{h,d}(x) =
(-1)^r (F_{h,a-r}(x) F_{h,b-r}(x) - F_{h,c-r}(x) F_{h,d-r}(x))$. -/
theorem realHFib_vajda (h : ℝ[X]) {a b c d r : ℕ} (habcd : a + b = c + d)
    (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) (hd_le : r ≤ d) (x : ℝ) :
    realHFib h a x * realHFib h b x - realHFib h c x * realHFib h d x =
      (-1 : ℝ) ^ r *
        (realHFib h (a - r) x * realHFib h (b - r) x -
          realHFib h (c - r) x * realHFib h (d - r) x) := by
  set α := charRootPlus h x
  set β := charRootMinus h x
  have hαβ : α * β = -1 := charRootPlus_mul_charRootMinus h x
  rw [realHFib_binet, realHFib_binet, realHFib_binet, realHFib_binet,
    realHFib_binet, realHFib_binet, realHFib_binet, realHFib_binet]
  have ha_a : α ^ a = α ^ (a - r) * α ^ r := by rw [← pow_add, show (a - r) + r = a by omega]
  have hb_a : α ^ b = α ^ (b - r) * α ^ r := by rw [← pow_add, show (b - r) + r = b by omega]
  have hc_a : α ^ c = α ^ (c - r) * α ^ r := by rw [← pow_add, show (c - r) + r = c by omega]
  have hd_a : α ^ d = α ^ (d - r) * α ^ r := by rw [← pow_add, show (d - r) + r = d by omega]
  have ha_b : β ^ a = β ^ (a - r) * β ^ r := by rw [← pow_add, show (a - r) + r = a by omega]
  have hb_b : β ^ b = β ^ (b - r) * β ^ r := by rw [← pow_add, show (b - r) + r = b by omega]
  have hc_b : β ^ c = β ^ (c - r) * β ^ r := by rw [← pow_add, show (c - r) + r = c by omega]
  have hd_b : β ^ d = β ^ (d - r) * β ^ r := by rw [← pow_add, show (d - r) + r = d by omega]
  have hsub_eq : (a - r) + (b - r) = (c - r) + (d - r) := by omega
  have hnum : (α ^ a - β ^ a) * (α ^ b - β ^ b) - (α ^ c - β ^ c) * (α ^ d - β ^ d) =
      (α * β) ^ r *
        ((α ^ (a - r) - β ^ (a - r)) * (α ^ (b - r) - β ^ (b - r)) -
          (α ^ (c - r) - β ^ (c - r)) * (α ^ (d - r) - β ^ (d - r))) := by
    rw [ha_a, hb_a, hc_a, hd_a, ha_b, hb_b, hc_b, hd_b, mul_pow]
    have hα_cancel : α ^ (a - r) * α ^ (b - r) = α ^ (c - r) * α ^ (d - r) := by
      rw [← pow_add, ← pow_add, hsub_eq]
    have hβ_cancel : β ^ (a - r) * β ^ (b - r) = β ^ (c - r) * β ^ (d - r) := by
      rw [← pow_add, ← pow_add, hsub_eq]
    linear_combination
      (α ^ r * α ^ r - α ^ r * β ^ r) * hα_cancel - (α ^ r * β ^ r - β ^ r * β ^ r) * hβ_cancel
  change ((α ^ a - β ^ a) / (α - β)) * ((α ^ b - β ^ b) / (α - β)) -
      ((α ^ c - β ^ c) / (α - β)) * ((α ^ d - β ^ d) / (α - β)) =
    (-1 : ℝ) ^ r *
      (((α ^ (a - r) - β ^ (a - r)) / (α - β)) * ((α ^ (b - r) - β ^ (b - r)) / (α - β)) -
        ((α ^ (c - r) - β ^ (c - r)) / (α - β)) * ((α ^ (d - r) - β ^ (d - r)) / (α - β)))
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    ← sq, ← sub_div, ← sub_div, mul_div_assoc', hnum, hαβ]

private lemma iteratedDeriv_X_pow (m k : ℕ) (hk : k ≤ m) :
    (Polynomial.derivative^[k] (Polynomial.X ^ m : ℝ[X])) =
      Polynomial.C ((m.choose k * k.factorial : ℕ) : ℝ) * Polynomial.X ^ (m - k) := by
  induction k generalizing m with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih m (by omega)]
    have hm : 1 ≤ m - k := by omega
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      show m - k - 1 = m - (k + 1) by omega, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hchoose : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) :=
      Nat.choose_succ_right_eq m k
    exact_mod_cast
      (show m.choose k * k.factorial * (m - k) = m.choose (k + 1) * (k + 1).factorial by
        calc
          m.choose k * k.factorial * (m - k)
            = (m.choose k * (m - k)) * k.factorial := by ring
          _ = (m.choose (k + 1) * (k + 1)) * k.factorial := by rw [hchoose]
          _ = m.choose (k + 1) * ((k + 1) * k.factorial) := by ring
          _ = m.choose (k + 1) * (k + 1).factorial := by rw [Nat.factorial_succ])

/-- **Section 2, Property 10 (Differential representation)**:
For $n \ge 1$,
$F_{h,n}(x) = \sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \frac{1}{k!}
\left.\frac{d^k}{du^k}(u^{n-k-1})\right|_{u=h(x)}$. -/
theorem realHFib_eq_sum_iteratedDeriv (h : ℝ[X]) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    realHFib h n x =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (k.factorial : ℝ)⁻¹ *
          ((Polynomial.derivative^[k] (Polynomial.X ^ (n - k - 1) : ℝ[X])).eval (h.eval x)) := by
  rw [realHFib_eq_sum_choose h hn x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ n - k - 1 := by omega
  rw [iteratedDeriv_X_pow (n - k - 1) k hle, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul,
    show n - k - 1 - k = n - 2 * k - 1 by omega]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

end Papers.arxiv_1611_04993
