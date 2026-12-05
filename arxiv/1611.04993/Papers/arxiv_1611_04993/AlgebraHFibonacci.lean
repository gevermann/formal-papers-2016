module

public import Papers.arxiv_1611_04993.RealHFibonacci
public import TauCeti.Algebra.Octonion.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# $h(x)$-Fibonacci Polynomials in an Arbitrary Unital Algebra

Formalizes Section 3 of Cristina Flaut, Vitalii Shpakivskyi, and Elena Vlad,
*"On $h(x)$ -- Fibonacci polynomials in an arbitrary algebra"* (`arXiv:1611.04993v1`).
Given a field $K$ extending $\mathbb{R}$ (such as $\mathbb{R}$ or $\mathbb{C}$), a unital
possibly non-associative $(m+1)$-dimensional $K$-algebra $A$ with basis
$\{e_0, e_1, \ldots, e_m\}$, and $h \in \mathbb{R}[X]$, the $h(x)$-Fibonacci elements
$Q_{h,n}(x) \in A$ are defined by $Q_{h,n}(x) = \sum_{k=0}^m F_{h,n+k}(x) e_k$.

## Main declarations

- `algebraHFib`: the $n$-th $h(x)$-Fibonacci element $Q_{h,n}(x) \in A$ (Definition 3.1, Eq. (6)).
- `algebraHFib_add_two`, `mul_sum_algebraHFib_eq`, `sum_algebraHFib_eq`: the three-term
  recurrence and finite-sum identities (Proposition 3.2(i)–(ii)).
- `charRootPlusAlg`, `charRootMinusAlg`, `algebraHFib_binet`: the algebra elements
  $\alpha^*(x), \beta^*(x)$ and Binet-style formula (Theorem 3.3, Eq. (7)).
- `algebraHFibGenSeries`, `algebraHFibGenSeries_convolution`, `summable_algebraHFibGenFun`,
  `algebraHFibGenFun_eq`: formal and analytic generating functions (Definition 3.5, Eq. (8), and
  Theorem 3.6).
- `algebraHFib_catalan`, `theorem_3_8_printed_counterexample`: Catalan-style identity with
  amended exponents $\alpha^{2r}(x), \beta^{2r}(x)$ and explicit counterexample to the printed
  formula (Theorem 3.8).
- `algebraHFib_cassini`: Cassini-style identity obtained at $r = 1$ (Corollary 3.9).
- `algebraHFib_docagne`: d'Ocagne-type identity (Theorem 3.11).
- `quaternionHFib_binet`, `octonionHFib_binet`: concrete instantiations on the quaternion
  algebra $\mathbb{H}$ and the non-associative octonion algebra $\mathbb{O}$
  (Remarks 3.4, 3.7, and 3.10).

## Source correspondence

- `main.tex` (`arXiv:1611.04993v1`), Section 3 (Eqs. (6)–(8), Definitions 3.1 and 3.5,
  Proposition 3.2, Theorems 3.3, 3.6, 3.8, and 3.11, Corollary 3.9, and Remarks 3.4, 3.7,
  and 3.10).

## Formalization notes

In Theorem 3.8 (`main.tex:374-383`), the printed right-hand side writes $\alpha^2(x)$ and
$\beta^2(x)$ instead of $\alpha^{2r}(x)$ and $\beta^{2r}(x)$. At $r = 0$, $n = 0$, $h(x) = 1$,
and $A = \mathbb{R}$, the left-hand side is $0$ whereas the printed formula evaluates to $-1/5$
(`theorem_3_8_printed_counterexample`). With $\alpha^{2r}(x)$ and $\beta^{2r}(x)$, the identity
holds unconditionally for all $0 \le r \le n$ (`algebraHFib_catalan`) and specializes at $r = 1$
to Corollary 3.9 (`algebraHFib_cassini`). See `README.md` for details.
-/

public section

namespace Papers.arxiv_1611_04993

open Polynomial

section LinearIdentities

variable {K : Type*} [Field K] [Algebra ℝ K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-- **Definition 3.1 (Eq. (6))**:
The $n$-th $h(x)$-Fibonacci element $Q_{h,n}(x) = \sum_{k=0}^m F_{h,n+k}(x) e_k$ in a unital
$(m+1)$-dimensional $K$-algebra $A$ with basis $e = \{e_0, \ldots, e_m\}$. -/
@[expose] noncomputable def algebraHFib {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (n : ℕ) (x : ℝ) : A :=
  ∑ k : Fin (m + 1), algebraMap ℝ K (realHFib h (n + k) x) • e k

theorem algebraHFib_def {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (n : ℕ) (x : ℝ) :
    algebraHFib h e n x =
      ∑ k : Fin (m + 1), algebraMap ℝ K (realHFib h (n + k) x) • e k :=
  rfl

/-- **Proposition 3.2(i)**:
$Q_{h,n+2}(x) = h(x) Q_{h,n+1}(x) + Q_{h,n}(x)$ for every $n \in \mathbb{N}$. -/
theorem algebraHFib_add_two {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (n : ℕ) (x : ℝ) :
    algebraHFib h e (n + 2) x =
      algebraMap ℝ K (h.eval x) • algebraHFib h e (n + 1) x + algebraHFib h e n x := by
  simp only [algebraHFib_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hidx : n + 2 + (k : ℕ) = (n + (k : ℕ)) + 2 := by omega
  have hidx1 : n + 1 + (k : ℕ) = (n + (k : ℕ)) + 1 := by omega
  rw [hidx, hidx1, realHFib_add_two, map_add, map_mul, add_smul, mul_smul]

/-- **Proposition 3.2(ii) (denominator-cleared form)**:
$h(x) \sum_{k=1}^p Q_{h,k}(x) = Q_{h,p+1}(x) + Q_{h,p}(x) - Q_{h,0}(x) - Q_{h,1}(x)$. -/
theorem mul_sum_algebraHFib_eq {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (p : ℕ) (x : ℝ) :
    algebraMap ℝ K (h.eval x) • ∑ k ∈ Finset.Icc 1 p, algebraHFib h e k x =
      algebraHFib h e (p + 1) x + algebraHFib h e p x -
        algebraHFib h e 0 x - algebraHFib h e 1 x := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    have hIcc : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : p + 1 ∉ Finset.Icc 1 p := by simp
    rw [hIcc, Finset.sum_insert hnotmem, smul_add, ih, algebraHFib_add_two]
    abel

/-- **Proposition 3.2(ii)**:
For $h(x) \ne 0$,
$\sum_{k=1}^p Q_{h,k}(x) = \frac{1}{h(x)} (Q_{h,p+1}(x) + Q_{h,p}(x) - Q_{h,0}(x) - Q_{h,1}(x))$. -/
theorem sum_algebraHFib_eq {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (p : ℕ) (x : ℝ) (hh : h.eval x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 p, algebraHFib h e k x =
      (algebraMap ℝ K (h.eval x))⁻¹ •
        (algebraHFib h e (p + 1) x + algebraHFib h e p x -
          algebraHFib h e 0 x - algebraHFib h e 1 x) := by
  have hhK : algebraMap ℝ K (h.eval x) ≠ 0 :=
    (map_ne_zero (algebraMap ℝ K)).mpr hh
  rw [← mul_sum_algebraHFib_eq, inv_smul_smul₀ hhK]

/-- Auxiliary algebra element $\alpha^*(x) = \sum_{k=0}^m \alpha^k(x) e_k$ in `Theorem 3.3`. -/
@[expose] noncomputable def charRootPlusAlg {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) : A :=
  ∑ k : Fin (m + 1), algebraMap ℝ K (charRootPlus h x ^ (k : ℕ)) • e k

/-- Auxiliary algebra element $\beta^*(x) = \sum_{k=0}^m \beta^k(x) e_k$ in `Theorem 3.3`. -/
@[expose] noncomputable def charRootMinusAlg {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) : A :=
  ∑ k : Fin (m + 1), algebraMap ℝ K (charRootMinus h x ^ (k : ℕ)) • e k

theorem charRootPlusAlg_def {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) :
    charRootPlusAlg h e x =
      ∑ k : Fin (m + 1), algebraMap ℝ K (charRootPlus h x ^ (k : ℕ)) • e k :=
  rfl

theorem charRootMinusAlg_def {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) :
    charRootMinusAlg h e x =
      ∑ k : Fin (m + 1), algebraMap ℝ K (charRootMinus h x ^ (k : ℕ)) • e k :=
  rfl

/-- **Theorem 3.3 (Eq. (7), Binet-style formula)**:
For every $n \in \mathbb{N}$,
$Q_{h,n}(x) = \frac{\alpha^*(x)\alpha^n(x) - \beta^*(x)\beta^n(x)}{\alpha(x) - \beta(x)}$. -/
theorem algebraHFib_binet {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (n : ℕ) (x : ℝ) :
    algebraHFib h e n x =
      (algebraMap ℝ K (charRootPlus h x - charRootMinus h x))⁻¹ •
        (algebraMap ℝ K (charRootPlus h x ^ n) • charRootPlusAlg h e x -
          algebraMap ℝ K (charRootMinus h x ^ n) • charRootMinusAlg h e x) := by
  simp only [algebraHFib_def, charRootPlusAlg_def, charRootMinusAlg_def, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realHFib_binet, div_eq_inv_mul, pow_add, pow_add, mul_sub, map_sub, map_mul, map_mul,
    map_mul, map_mul, sub_smul]
  simp only [mul_smul]
  rw [← smul_sub, map_inv₀]

/-- **Definition 3.5 (Eq. (8), formal generating series)**:
Coefficient sequence $n \mapsto Q_{h,n}(x)$ of the formal generating series
$G(t) = \sum_{n=0}^\infty Q_{h,n}(x) t^n$. -/
noncomputable def algebraHFibGenSeries {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) (n : ℕ) : A :=
  algebraHFib h e n x

/-- **Theorem 3.6 (Formal generating function relation)**:
Multiplying $G(t) = \sum_{n=0}^\infty Q_{h,n}(x) t^n$ by $1 - h(x)t - t^2$ yields
$Q_{h,0}(x) + (Q_{h,1}(x) - h(x) Q_{h,0}(x)) t$: every coefficient of degree $n + 2$ vanishes,
while the degree-$0$ and degree-$1$ coefficients equal $Q_{h,0}(x)$ and
$Q_{h,1}(x) - h(x) Q_{h,0}(x)$, respectively. -/
theorem algebraHFibGenSeries_convolution {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) (n : ℕ) :
    (let G := algebraHFibGenSeries h e x
     let c : ℕ → K := fun j ↦
       if j = 0 then 1 else if j = 1 then -algebraMap ℝ K (h.eval x) else if j = 2 then -1 else 0
     ∑ p ∈ Finset.antidiagonal n, c p.1 • G p.2) =
      if n = 0 then algebraHFib h e 0 x
      else if n = 1 then algebraHFib h e 1 x - algebraMap ℝ K (h.eval x) • algebraHFib h e 0 x
      else 0 := by
  dsimp only [algebraHFibGenSeries]
  rcases n with _ | _ | n
  · simp
  · rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
    simp [sub_eq_add_neg]
  · rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map,
      Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_smul,
      Nat.reduceEqDiff, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd,
      Function.Embedding.coeFn_mk, Function.Embedding.refl_apply, Nat.succ_eq_add_one]
    have hrest :
        ∑ x_1 ∈ Finset.antidiagonal n,
          (if x_1.1 = 0 then (-1 : K) else 0) • algebraHFib h e x_1.2 x =
          -algebraHFib h e n x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, n)).mpr (zero_add n))]
      have herase :
          ∑ x_1 ∈ (Finset.antidiagonal n).erase (0, n),
            (if x_1.1 = 0 then (-1 : K) else 0) • algebraHFib h e x_1.2 x = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : p ≠ (0, n) := (Finset.mem_erase.mp hp).1
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        have hp1 : p.1 ≠ 0 := by
          intro h0
          exact hne (Prod.ext h0 (by omega))
        simp [hp1]
      rw [herase, add_zero]
      simp
    rw [hrest, algebraHFib_add_two, neg_smul]
    abel

end LinearIdentities

section MultiplicativeIdentities

variable {K : Type*} [Field K] [Algebra ℝ K]
variable {A : Type*} [NonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

omit [Algebra ℝ K] in
private lemma smul_mul_smul_nonassoc (c₁ c₂ : K) (u v : A) :
    (c₁ • u) * (c₂ • v) = (c₁ * c₂) • (u * v) := by
  rw [smul_mul_assoc, mul_smul_comm, mul_smul]

/-- **Theorem 3.8 (Catalan's identity, repaired exponents)**:
For nonnegative integers $n, r$ with $r \le n$,
$$Q_{h,n+r}(x) Q_{h,n-r}(x) - Q_{h,n}^2(x) =
\frac{(-1)^{n+r+1}}{h^2(x)+4}\left(\alpha^*(x)\beta^*(x)[(-1)^{r+1}+\alpha^{2r}(x)]
+ \beta^*(x)\alpha^*(x)[(-1)^{r+1}+\beta^{2r}(x)]\right).$$ -/
theorem algebraHFib_catalan {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) {n r : ℕ} (hr : r ≤ n) (x : ℝ) :
    algebraHFib h e (n + r) x * algebraHFib h e (n - r) x -
        algebraHFib h e n x * algebraHFib h e n x =
      algebraMap ℝ K ((-1 : ℝ) ^ (n + r + 1) / (h.eval x ^ 2 + 4)) •
        (algebraMap ℝ K ((-1 : ℝ) ^ (r + 1) + charRootPlus h x ^ (2 * r)) •
            (charRootPlusAlg h e x * charRootMinusAlg h e x) +
          algebraMap ℝ K ((-1 : ℝ) ^ (r + 1) + charRootMinus h x ^ (2 * r)) •
            (charRootMinusAlg h e x * charRootPlusAlg h e x)) := by
  set α := charRootPlus h x
  set β := charRootMinus h x
  set d := α - β
  set αs := charRootPlusAlg h e x
  set βs := charRootMinusAlg h e x
  set dK := algebraMap ℝ K d
  have hd_sq : d ^ 2 = h.eval x ^ 2 + 4 := by
    rw [show d = Real.sqrt (h.eval x ^ 2 + 4) from charRootPlus_sub_charRootMinus h x]
    exact Real.sq_sqrt (by nlinarith [sq_nonneg (h.eval x)])
  have hαβ : α * β = -1 := charRootPlus_mul_charRootMinus h x
  have hbinet_expand : ∀ k : ℕ,
      algebraHFib h e k x =
        dK⁻¹ • (algebraMap ℝ K (α ^ k) • αs - algebraMap ℝ K (β ^ k) • βs) := fun k ↦
    algebraHFib_binet h e k x
  rw [hbinet_expand (n + r), hbinet_expand (n - r), hbinet_expand n,
    smul_mul_smul_nonassoc, smul_mul_smul_nonassoc, ← smul_sub]
  have h_anr : α ^ (n + r) = α ^ (n - r) * α ^ (2 * r) := by
    rw [← pow_add, show (n - r) + 2 * r = n + r by omega]
  have h_bnr : β ^ (n + r) = β ^ (n - r) * β ^ (2 * r) := by
    rw [← pow_add, show (n - r) + 2 * r = n + r by omega]
  have h_an : α ^ n = α ^ (n - r) * α ^ r := by
    rw [← pow_add, show (n - r) + r = n by omega]
  have h_bn : β ^ n = β ^ (n - r) * β ^ r := by
    rw [← pow_add, show (n - r) + r = n by omega]
  have h_alg_expand :
      (algebraMap ℝ K (α ^ (n + r)) • αs - algebraMap ℝ K (β ^ (n + r)) • βs) *
          (algebraMap ℝ K (α ^ (n - r)) • αs - algebraMap ℝ K (β ^ (n - r)) • βs) -
        (algebraMap ℝ K (α ^ n) • αs - algebraMap ℝ K (β ^ n) • βs) *
          (algebraMap ℝ K (α ^ n) • αs - algebraMap ℝ K (β ^ n) • βs) =
      algebraMap ℝ K ((-1 : ℝ) ^ (n + r + 1) * ((-1 : ℝ) ^ (r + 1) + α ^ (2 * r))) •
          (αs * βs) +
        algebraMap ℝ K ((-1 : ℝ) ^ (n + r + 1) * ((-1 : ℝ) ^ (r + 1) + β ^ (2 * r))) •
          (βs * αs) := by
    simp only [sub_mul, mul_sub, smul_mul_smul_nonassoc, ← map_mul]
    rw [← pow_add, ← pow_add, show n + r + (n - r) = 2 * n by omega]
    have hopp : (-1 : ℝ) ^ (n + r + 1) = -((-1 : ℝ) ^ (n - r)) := by
      rw [show n + r + 1 = (n - r) + (2 * r + 1) by omega, pow_add, pow_add, pow_mul]
      norm_num
    have hr_succ : -((-1 : ℝ) ^ r) = (-1 : ℝ) ^ (r + 1) := by
      rw [pow_succ]
      ring
    have hcoeff1 :
        α ^ (n + r) * β ^ (n - r) - α ^ n * β ^ n =
          -((-1 : ℝ) ^ (n + r + 1) * ((-1 : ℝ) ^ (r + 1) + α ^ (2 * r))) := by
      rw [h_anr, h_an, h_bn]
      have h1 : α ^ (n - r) * α ^ (2 * r) * β ^ (n - r) -
          α ^ (n - r) * α ^ r * (β ^ (n - r) * β ^ r) =
          (α * β) ^ (n - r) * (α ^ (2 * r) - (α * β) ^ r) := by
        rw [mul_pow, mul_pow]
        ring
      rw [h1, hαβ, hopp]
      linear_combination -((-1 : ℝ) ^ (n - r)) * hr_succ
    have hcoeff2 :
        β ^ (n + r) * α ^ (n - r) - β ^ n * α ^ n =
          -((-1 : ℝ) ^ (n + r + 1) * ((-1 : ℝ) ^ (r + 1) + β ^ (2 * r))) := by
      rw [h_bnr, h_an, h_bn]
      have h1 : β ^ (n - r) * β ^ (2 * r) * α ^ (n - r) -
          β ^ (n - r) * β ^ r * (α ^ (n - r) * α ^ r) =
          (α * β) ^ (n - r) * (β ^ (2 * r) - (α * β) ^ r) := by
        rw [mul_pow, mul_pow]
        ring
      rw [h1, hαβ, hopp]
      linear_combination -((-1 : ℝ) ^ (n - r)) * hr_succ
    have h_sub_rewrite :
        (algebraMap ℝ K (α ^ (2 * n)) • (αs * αs) -
            algebraMap ℝ K (β ^ (n + r) * α ^ (n - r)) • (βs * αs) -
            (algebraMap ℝ K (α ^ (n + r) * β ^ (n - r)) • (αs * βs) -
              algebraMap ℝ K (β ^ (2 * n)) • (βs * βs))) -
          (algebraMap ℝ K (α ^ n * α ^ n) • (αs * αs) -
            algebraMap ℝ K (β ^ n * α ^ n) • (βs * αs) -
            (algebraMap ℝ K (α ^ n * β ^ n) • (αs * βs) -
              algebraMap ℝ K (β ^ n * β ^ n) • (βs * βs))) =
        -(algebraMap ℝ K (α ^ (n + r) * β ^ (n - r) - α ^ n * β ^ n) • (αs * βs)) +
          -(algebraMap ℝ K (β ^ (n + r) * α ^ (n - r) - β ^ n * α ^ n) • (βs * αs)) := by
      have h2n : α ^ (2 * n) = α ^ n * α ^ n := by rw [two_mul, pow_add]
      have h2nb : β ^ (2 * n) = β ^ n * β ^ n := by rw [two_mul, pow_add]
      rw [h2n, h2nb]
      simp only [map_sub, sub_smul]
      abel
    rw [h_sub_rewrite, hcoeff1, hcoeff2, map_neg, map_neg, neg_smul, neg_smul, neg_neg, neg_neg]
  rw [h_alg_expand, smul_add, ← mul_inv, ← sq dK, ← map_pow, hd_sq,
    map_mul, map_mul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← mul_smul]
  congr 1
  rw [mul_comm, ← map_inv₀, ← map_mul, div_eq_inv_mul]
  congr 1
  ring

/-- **Counterexample to the printed statement of Theorem 3.8 (`main.tex:374-383`)**:
In the printed statement of `Theorem 3.8`, the right-hand side contains $\alpha^2(x)$ and
$\beta^2(x)$ instead of $\alpha^{2r}(x)$ and $\beta^{2r}(x)$. For the 1-dimensional unital
$\mathbb{R}$-algebra $A = \mathbb{R}$ ($m = 0$, basis $\{1\}$) with $h(x) = 1$, $x = 0$, $n = 0$,
and $r = 0$, the left-hand side is $0$ whereas the printed right-hand side evaluates to $-1/5$. -/
theorem theorem_3_8_printed_counterexample :
    let h : ℝ[X] := 1
    let e : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    let n : ℕ := 0
    let r : ℕ := 0
    let printedRhs : ℝ :=
      ((-1 : ℝ) ^ (n + r + 1) / (h.eval 0 ^ 2 + 4)) •
        (((-1 : ℝ) ^ (r + 1) + charRootPlus h 0 ^ 2) •
            (charRootPlusAlg h e 0 * charRootMinusAlg h e 0) +
          ((-1 : ℝ) ^ (r + 1) + charRootMinus h 0 ^ 2) •
            (charRootMinusAlg h e 0 * charRootPlusAlg h e 0))
    r ≤ n ∧
      algebraHFib h e (n + r) 0 * algebraHFib h e (n - r) 0 -
          algebraHFib h e n 0 * algebraHFib h e n 0 ≠
        printedRhs := by
  dsimp only
  refine ⟨le_rfl, ?_⟩
  have h1 : (1 : ℝ[X]).eval 0 = 1 := Polynomial.eval_one
  have hlhs :
      algebraHFib (1 : ℝ[X]) (Module.Basis.singleton (Fin 1) ℝ) (0 + 0) 0 *
          algebraHFib (1 : ℝ[X]) (Module.Basis.singleton (Fin 1) ℝ) (0 - 0) 0 -
        algebraHFib (1 : ℝ[X]) (Module.Basis.singleton (Fin 1) ℝ) 0 0 *
          algebraHFib (1 : ℝ[X]) (Module.Basis.singleton (Fin 1) ℝ) 0 0 = 0 := by
    simp [algebraHFib_def]
  have hαs : charRootPlusAlg (1 : ℝ[X]) (Module.Basis.singleton (Fin 1) ℝ) 0 = 1 := by
    simp [charRootPlusAlg_def]
  have hβs : charRootMinusAlg (1 : ℝ[X]) (Module.Basis.singleton (Fin 1) ℝ) 0 = 1 := by
    simp [charRootMinusAlg_def]
  have hadd : charRootPlus (1 : ℝ[X]) 0 + charRootMinus (1 : ℝ[X]) 0 = 1 := by
    simpa [h1] using charRootPlus_add_charRootMinus (1 : ℝ[X]) 0
  have hmul : charRootPlus (1 : ℝ[X]) 0 * charRootMinus (1 : ℝ[X]) 0 = -1 :=
    charRootPlus_mul_charRootMinus (1 : ℝ[X]) 0
  rw [hlhs, hαs, hβs, h1]
  intro heq
  have hsq_sum : charRootPlus (1 : ℝ[X]) 0 ^ 2 + charRootMinus (1 : ℝ[X]) 0 ^ 2 = 3 := by
    linear_combination (charRootPlus (1 : ℝ[X]) 0 + charRootMinus (1 : ℝ[X]) 0 + 1) * hadd -
      2 * hmul
  simp only [zero_add, pow_one, one_pow, smul_eq_mul, mul_one] at heq
  linarith

/-- **Corollary 3.9 (Cassini's identity)**:
For every natural number $n \ge 1$,
$$Q_{h,n+1}(x) Q_{h,n-1}(x) - Q_{h,n}^2(x) =
\frac{(-1)^n}{h^2(x)+4}\left(\alpha^*(x)\beta^*(x)[1+\alpha^2(x)]
+ \beta^*(x)\alpha^*(x)[1+\beta^2(x)]\right).$$ -/
theorem algebraHFib_cassini {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    algebraHFib h e (n + 1) x * algebraHFib h e (n - 1) x -
        algebraHFib h e n x * algebraHFib h e n x =
      algebraMap ℝ K ((-1 : ℝ) ^ n / (h.eval x ^ 2 + 4)) •
        (algebraMap ℝ K (1 + charRootPlus h x ^ 2) •
            (charRootPlusAlg h e x * charRootMinusAlg h e x) +
          algebraMap ℝ K (1 + charRootMinus h x ^ 2) •
            (charRootMinusAlg h e x * charRootPlusAlg h e x)) := by
  have hcat := algebraHFib_catalan h e (r := 1) hn x
  have hsign : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]
    norm_num
  have hr1 : (-1 : ℝ) ^ (1 + 1) = 1 := by norm_num
  simpa only [hsign, hr1, mul_one] using hcat

/-- **Theorem 3.11 (d'Ocagne's identity)**:
For nonnegative integers $n, r$ with $r > n$,
$$Q_{h,r}(x) Q_{h,n+1}(x) - Q_{h,r+1}(x) Q_{h,n}(x) =
\frac{(-1)^n}{\alpha(x)-\beta(x)}\left(\alpha^*(x)\beta^*(x)\alpha^{r-n}(x)
- \beta^*(x)\alpha^*(x)\beta^{r-n}(x)\right).$$ -/
theorem algebraHFib_docagne {m : ℕ} (h : ℝ[X])
    (e : Module.Basis (Fin (m + 1)) K A) {n r : ℕ} (hnr : n < r) (x : ℝ) :
    algebraHFib h e r x * algebraHFib h e (n + 1) x -
        algebraHFib h e (r + 1) x * algebraHFib h e n x =
      algebraMap ℝ K ((-1 : ℝ) ^ n / (charRootPlus h x - charRootMinus h x)) •
        (algebraMap ℝ K (charRootPlus h x ^ (r - n)) •
            (charRootPlusAlg h e x * charRootMinusAlg h e x) -
          algebraMap ℝ K (charRootMinus h x ^ (r - n)) •
            (charRootMinusAlg h e x * charRootPlusAlg h e x)) := by
  set α := charRootPlus h x
  set β := charRootMinus h x
  set d := α - β
  set αs := charRootPlusAlg h e x
  set βs := charRootMinusAlg h e x
  set dK := algebraMap ℝ K d
  have hd_ne : d ≠ 0 := charRootPlus_sub_charRootMinus_ne_zero h x
  have hdK_ne : dK ≠ 0 := (map_ne_zero (algebraMap ℝ K)).mpr hd_ne
  have hαβ : α * β = -1 := charRootPlus_mul_charRootMinus h x
  have hbinet_expand : ∀ k : ℕ,
      algebraHFib h e k x =
        dK⁻¹ • (algebraMap ℝ K (α ^ k) • αs - algebraMap ℝ K (β ^ k) • βs) := fun k ↦
    algebraHFib_binet h e k x
  rw [hbinet_expand r, hbinet_expand (n + 1), hbinet_expand (r + 1), hbinet_expand n,
    smul_mul_smul_nonassoc, smul_mul_smul_nonassoc, ← smul_sub]
  have h_idx : r + (n + 1) = (r + 1) + n := by omega
  have h_ar : α ^ r = α ^ n * α ^ (r - n) := by
    rw [← pow_add, show n + (r - n) = r by omega]
  have h_br : β ^ r = β ^ n * β ^ (r - n) := by
    rw [← pow_add, show n + (r - n) = r by omega]
  have h_alg_expand :
      (algebraMap ℝ K (α ^ r) • αs - algebraMap ℝ K (β ^ r) • βs) *
          (algebraMap ℝ K (α ^ (n + 1)) • αs - algebraMap ℝ K (β ^ (n + 1)) • βs) -
        (algebraMap ℝ K (α ^ (r + 1)) • αs - algebraMap ℝ K (β ^ (r + 1)) • βs) *
          (algebraMap ℝ K (α ^ n) • αs - algebraMap ℝ K (β ^ n) • βs) =
      algebraMap ℝ K (d * ((-1 : ℝ) ^ n * α ^ (r - n))) • (αs * βs) -
        algebraMap ℝ K (d * ((-1 : ℝ) ^ n * β ^ (r - n))) • (βs * αs) := by
    simp only [sub_mul, mul_sub, smul_mul_smul_nonassoc, ← map_mul]
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, h_idx]
    have hcoeff1 :
        α ^ (r + 1) * β ^ n - α ^ r * β ^ (n + 1) =
          d * ((-1 : ℝ) ^ n * α ^ (r - n)) := by
      rw [pow_succ, pow_succ, h_ar]
      have h1 : α ^ n * α ^ (r - n) * α * β ^ n - α ^ n * α ^ (r - n) * (β ^ n * β) =
          (α - β) * ((α * β) ^ n * α ^ (r - n)) := by
        rw [mul_pow]
        ring
      rw [h1, hαβ]
    have hcoeff2 :
        β ^ (r + 1) * α ^ n - β ^ r * α ^ (n + 1) =
          -(d * ((-1 : ℝ) ^ n * β ^ (r - n))) := by
      rw [pow_succ, pow_succ, h_br]
      have h1 : β ^ n * β ^ (r - n) * β * α ^ n - β ^ n * β ^ (r - n) * (α ^ n * α) =
          -((α - β) * ((α * β) ^ n * β ^ (r - n))) := by
        rw [mul_pow]
        ring
      rw [h1, hαβ]
    have h_sub_rewrite :
        (algebraMap ℝ K (α ^ (r + 1 + n)) • (αs * αs) -
            algebraMap ℝ K (β ^ r * α ^ (n + 1)) • (βs * αs) -
            (algebraMap ℝ K (α ^ r * β ^ (n + 1)) • (αs * βs) -
              algebraMap ℝ K (β ^ (r + 1 + n)) • (βs * βs))) -
          (algebraMap ℝ K (α ^ (r + 1 + n)) • (αs * αs) -
            algebraMap ℝ K (β ^ (r + 1) * α ^ n) • (βs * αs) -
            (algebraMap ℝ K (α ^ (r + 1) * β ^ n) • (αs * βs) -
              algebraMap ℝ K (β ^ (r + 1 + n)) • (βs * βs))) =
        algebraMap ℝ K (α ^ (r + 1) * β ^ n - α ^ r * β ^ (n + 1)) • (αs * βs) +
          algebraMap ℝ K (β ^ (r + 1) * α ^ n - β ^ r * α ^ (n + 1)) • (βs * αs) := by
      simp only [map_sub, sub_smul]
      abel
    rw [h_sub_rewrite, hcoeff1, hcoeff2, map_neg, neg_smul, ← sub_eq_add_neg]
  rw [h_alg_expand, smul_sub, ← mul_inv,
    show algebraMap ℝ K (d * ((-1 : ℝ) ^ n * α ^ (r - n))) =
      dK * algebraMap ℝ K ((-1 : ℝ) ^ n * α ^ (r - n)) from map_mul _ _ _,
    show algebraMap ℝ K (d * ((-1 : ℝ) ^ n * β ^ (r - n))) =
      dK * algebraMap ℝ K ((-1 : ℝ) ^ n * β ^ (r - n)) from map_mul _ _ _]
  simp only [dK, ← mul_smul, smul_sub, map_div₀, map_mul]
  congr 1 <;> congr 1 <;> field_simp [hdK_ne]

end MultiplicativeIdentities

section AnalyticGeneratingFunction

variable {K : Type*} [RCLike K]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- **Definition 3.5 & Theorem 3.6 (Summability of the analytic generating series)**:
When $|t| \alpha(x) < 1$ and $|t| |\beta(x)| < 1$ in a Banach $K$-algebra
($K = \mathbb{R}, \mathbb{C}$), the series $\sum_{n=0}^\infty t^n Q_{h,n}(x)$ is summable. -/
theorem summable_algebraHFibGenFun
    {m : ℕ} (h : ℝ[X]) (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) {t : K}
    (htα : ‖t‖ * charRootPlus h x < 1) (htβ : ‖t‖ * |charRootMinus h x| < 1) :
    Summable (fun n : ℕ ↦ t ^ n • algebraHFib h e n x) := by
  have h1 : Summable (fun n : ℕ ↦
      ((algebraMap ℝ K (charRootPlus h x - charRootMinus h x))⁻¹ *
        (t * algebraMap ℝ K (charRootPlus h x)) ^ n) • charRootPlusAlg h e x) := by
    have hnorm : ‖t * algebraMap ℝ K (charRootPlus h x)‖ < 1 := by
      rw [norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (charRootPlus_pos h x)]
      exact htα
    exact ((summable_geometric_of_norm_lt_one hnorm).mul_left _).smul_const _
  have h2 : Summable (fun n : ℕ ↦
      ((algebraMap ℝ K (charRootPlus h x - charRootMinus h x))⁻¹ *
        (t * algebraMap ℝ K (charRootMinus h x)) ^ n) • charRootMinusAlg h e x) := by
    have hnorm : ‖t * algebraMap ℝ K (charRootMinus h x)‖ < 1 := by
      rw [norm_mul, norm_algebraMap', Real.norm_eq_abs]
      exact htβ
    exact ((summable_geometric_of_norm_lt_one hnorm).mul_left _).smul_const _
  have hdecomp : (fun n : ℕ ↦ t ^ n • algebraHFib h e n x) =
      fun n : ℕ ↦
        ((algebraMap ℝ K (charRootPlus h x - charRootMinus h x))⁻¹ *
          (t * algebraMap ℝ K (charRootPlus h x)) ^ n) • charRootPlusAlg h e x -
        ((algebraMap ℝ K (charRootPlus h x - charRootMinus h x))⁻¹ *
          (t * algebraMap ℝ K (charRootMinus h x)) ^ n) • charRootMinusAlg h e x := by
    ext n
    simp only [algebraHFib_binet, smul_sub, ← mul_smul, mul_pow, map_pow]
    congr 2 <;> ring
  rw [hdecomp]
  exact h1.sub h2

/-- **Theorem 3.6 (Analytic generating function)**:
For $|t| \alpha(x) < 1$ and $|t| |\beta(x)| < 1$ in a Banach $K$-algebra
($K = \mathbb{R}, \mathbb{C}$),
$$G(t) = \sum_{n=0}^\infty t^n Q_{h,n}(x) =
(1 - h(x)t - t^2)^{-1} \left(Q_{h,0}(x) + t (Q_{h,1}(x) - h(x) Q_{h,0}(x))\right).$$ -/
theorem algebraHFibGenFun_eq
    {m : ℕ} (h : ℝ[X]) (e : Module.Basis (Fin (m + 1)) K A) (x : ℝ) {t : K}
    (htα : ‖t‖ * charRootPlus h x < 1) (htβ : ‖t‖ * |charRootMinus h x| < 1) :
    ∑' n : ℕ, t ^ n • algebraHFib h e n x =
      (1 - algebraMap ℝ K (h.eval x) * t - t ^ 2)⁻¹ •
        (algebraHFib h e 0 x +
          t • (algebraHFib h e 1 x - algebraMap ℝ K (h.eval x) • algebraHFib h e 0 x)) := by
  set G : A := ∑' n : ℕ, t ^ n • algebraHFib h e n x
  set sK : K := algebraMap ℝ K (h.eval x)
  have hsum0 : Summable (fun n : ℕ ↦ t ^ n • algebraHFib h e n x) :=
    summable_algebraHFibGenFun h e x htα htβ
  have hsum1 : Summable (fun n : ℕ ↦ (sK * t) • (t ^ n • algebraHFib h e n x)) :=
    hsum0.const_smul (sK * t)
  have hshift0 : G =
      algebraHFib h e 0 x + t • algebraHFib h e 1 x +
        ∑' n : ℕ, t ^ (n + 2) • algebraHFib h e (n + 2) x := by
    have hstep1 :
        ∑' b : ℕ, t ^ (b + 1) • algebraHFib h e (b + 1) x =
          t ^ 1 • algebraHFib h e 1 x +
            ∑' n : ℕ, t ^ (n + 2) • algebraHFib h e (n + 2) x :=
      (hsum0.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    rw [show G = ∑' n : ℕ, t ^ n • algebraHFib h e n x from rfl,
      hsum0.tsum_eq_zero_add, hstep1]
    simp [pow_zero, pow_one, add_assoc]
  have hshift1 : (sK * t) • G =
      (sK * t) • algebraHFib h e 0 x +
        ∑' n : ℕ, t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x) := by
    rw [show G = ∑' n : ℕ, t ^ n • algebraHFib h e n x from rfl,
      ← hsum0.tsum_const_smul (sK * t), hsum1.tsum_eq_zero_add]
    simp only [pow_zero, one_smul]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  have hshift2 : t ^ 2 • G =
      ∑' n : ℕ, t ^ (n + 2) • algebraHFib h e n x := by
    rw [show G = ∑' n : ℕ, t ^ n • algebraHFib h e n x from rfl,
      ← hsum0.tsum_const_smul (t ^ 2)]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_smul, pow_add, mul_comm (t ^ n) (t ^ 2)]
  have hsum_rec0 :
      Summable (fun n : ℕ ↦ t ^ (n + 2) • algebraHFib h e (n + 2) x) :=
    hsum0.comp_injective (add_left_injective 2)
  have hsum_rec1 :
      Summable (fun n : ℕ ↦ t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x)) := by
    have : (fun n : ℕ ↦ t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x)) =
        fun n : ℕ ↦ (sK * t) • (t ^ (n + 1) • algebraHFib h e (n + 1) x) := by
      ext n
      rw [← mul_smul, ← mul_smul]
      congr 1
      ring
    rw [this]
    exact (hsum0.comp_injective (add_left_injective 1)).const_smul (sK * t)
  have hsum_rec2 :
      Summable (fun n : ℕ ↦ t ^ (n + 2) • algebraHFib h e n x) := by
    have : (fun n : ℕ ↦ t ^ (n + 2) • algebraHFib h e n x) =
        fun n : ℕ ↦ t ^ 2 • (t ^ n • algebraHFib h e n x) := by
      ext n
      rw [← mul_smul, pow_add, mul_comm (t ^ 2)]
    rw [this]
    exact hsum0.const_smul (t ^ 2)
  have hcomb : (1 - sK * t - t ^ 2) • G =
      algebraHFib h e 0 x + t • (algebraHFib h e 1 x - sK • algebraHFib h e 0 x) := by
    rw [sub_smul, sub_smul, one_smul, hshift2, hshift1, hshift0]
    have htail :
        (∑' n : ℕ, t ^ (n + 2) • algebraHFib h e (n + 2) x) -
          (∑' n : ℕ, t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x)) -
          (∑' n : ℕ, t ^ (n + 2) • algebraHFib h e n x) = 0 := by
      rw [← hsum_rec0.tsum_sub hsum_rec1, ← (hsum_rec0.sub hsum_rec1).tsum_sub hsum_rec2]
      have hzero : (fun n : ℕ ↦
          t ^ (n + 2) • algebraHFib h e (n + 2) x -
            t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x) -
            t ^ (n + 2) • algebraHFib h e n x) = fun _ ↦ (0 : A) := by
        ext n
        rw [← smul_sub, ← smul_sub, algebraHFib_add_two]
        simp [sK]
      rw [hzero, tsum_zero]
    calc
      algebraHFib h e 0 x + t • algebraHFib h e 1 x +
          (∑' n : ℕ, t ^ (n + 2) • algebraHFib h e (n + 2) x) -
        ((sK * t) • algebraHFib h e 0 x +
          (∑' n : ℕ, t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x))) -
        (∑' n : ℕ, t ^ (n + 2) • algebraHFib h e n x)
        = (algebraHFib h e 0 x + t • algebraHFib h e 1 x - (sK * t) • algebraHFib h e 0 x) +
            ((∑' n : ℕ, t ^ (n + 2) • algebraHFib h e (n + 2) x) -
              (∑' n : ℕ, t ^ (n + 2) • (sK • algebraHFib h e (n + 1) x)) -
              (∑' n : ℕ, t ^ (n + 2) • algebraHFib h e n x)) := by
          abel
      _ = algebraHFib h e 0 x + t • (algebraHFib h e 1 x - sK • algebraHFib h e 0 x) := by
          rw [htail, add_zero, smul_sub, mul_comm sK t, mul_smul]
          abel
  have hden_ne : 1 - sK * t - t ^ 2 ≠ 0 := by
    have hden_fac :
        1 - sK * t - t ^ 2 = (1 - algebraMap ℝ K (charRootPlus h x) * t) *
          (1 - algebraMap ℝ K (charRootMinus h x) * t) := by
      have hadd := congrArg (algebraMap ℝ K) (charRootPlus_add_charRootMinus h x)
      have hmul := congrArg (algebraMap ℝ K) (charRootPlus_mul_charRootMinus h x)
      rw [map_add] at hadd
      rw [map_mul, map_neg, map_one] at hmul
      linear_combination t * hadd - t ^ 2 * hmul
    rw [hden_fac]
    apply mul_ne_zero
    · intro h0
      have hnorm1 : ‖algebraMap ℝ K (charRootPlus h x) * t‖ = 1 := by
        have : algebraMap ℝ K (charRootPlus h x) * t = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      rw [norm_mul, norm_algebraMap', Real.norm_eq_abs,
        abs_of_pos (charRootPlus_pos h x), mul_comm] at hnorm1
      linarith
    · intro h0
      have hnorm1 : ‖algebraMap ℝ K (charRootMinus h x) * t‖ = 1 := by
        have : algebraMap ℝ K (charRootMinus h x) * t = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      rw [norm_mul, norm_algebraMap', Real.norm_eq_abs, mul_comm] at hnorm1
      linarith
  rw [← hcomb, inv_smul_smul₀ hden_ne]

end AnalyticGeneratingFunction

section ConcreteAlgebras

/-- Canonical basis of the 4-dimensional non-commutative quaternion algebra $\mathbb{H}$
(`Remarks 3.4, 3.7, 3.10`, Catarino 2015). -/
noncomputable def quaternionBasis : Module.Basis (Fin 4) ℝ (Quaternion ℝ) :=
  Module.finBasisOfFinrankEq ℝ (Quaternion ℝ)
    (QuaternionAlgebra.finrank_eq_four (R := ℝ) (c₁ := -1) (c₂ := 0) (c₃ := -1))

/-- **Remarks 3.4, 3.7, 3.10 (Quaternion specialization)**:
Binet-style formula for $h(x)$-Fibonacci quaternion polynomials in $\mathbb{H}$. -/
theorem quaternionHFib_binet (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    algebraHFib h quaternionBasis n x =
      (charRootPlus h x - charRootMinus h x)⁻¹ •
        (charRootPlus h x ^ n • charRootPlusAlg h quaternionBasis x -
          charRootMinus h x ^ n • charRootMinusAlg h quaternionBasis x) :=
  algebraHFib_binet h quaternionBasis n x

/-- Canonical basis of the 8-dimensional non-associative octonion algebra $\mathbb{O}$
(`Remarks 3.4, 3.7`, İpek–Arı 2015). -/
noncomputable def octonionBasis : Module.Basis (Fin 8) ℝ (TauCeti.Octonion ℝ) :=
  Module.finBasisOfFinrankEq ℝ (TauCeti.Octonion ℝ) (TauCeti.Octonion.finrank_eq_eight ℝ)

/-- **Remarks 3.4, 3.7 (Octonion specialization)**:
Binet-style formula for $h(x)$-Fibonacci octonion polynomials in the non-associative algebra
$\mathbb{O}$. -/
theorem octonionHFib_binet (h : ℝ[X]) (n : ℕ) (x : ℝ) :
    algebraHFib h octonionBasis n x =
      (charRootPlus h x - charRootMinus h x)⁻¹ •
        (charRootPlus h x ^ n • charRootPlusAlg h octonionBasis x -
          charRootMinus h x ^ n • charRootMinusAlg h octonionBasis x) :=
  algebraHFib_binet h octonionBasis n x

end ConcreteAlgebras

end Papers.arxiv_1611_04993
