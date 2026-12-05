module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.PowerSeries.SubstInv

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Compositional Inverse Group and Derivative-Operator Lagrange Inversion

This module formalizes Section 1 (lines 50–53) and the first half of Section 5 (lines 271–300) of
A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion formula"* (`arXiv:1602.03728v1`):

1. **Group under formal power series composition** (`MvDiffOp.FormalCompGroup R`): the group of
   formal power series $f(X) = \sum_{m \ge 1} c_m X^m \in R\llbracket X \rrbracket$ with
   $f(0) = 0$ and invertible linear coefficient $f'(0) \in R^\times$ (over $\mathbb{C}$,
   $a_1 \ne 0$, denoted $\mathbf{C}_1\llbracket x \rrbracket$ on line 271), with group operation
   $(f \diamond g)(X) = f(g(X))$, identity $X$, and compositional inverse $f^{\langle -1 \rangle}$.
2. **Classic derivative-at-zero Lagrange inversion** (line 275): for $n \ge 1$ and $f = X \cdot u$
   with $u \in (R\llbracket X \rrbracket)^\times$, the exponential inverse coefficient
   $b_n = n! \cdot [X^n] f^{\langle -1 \rangle}(X)$ equals
   $\left.\frac{d^{n-1}}{dX^{n-1}}\bigl(u(X)^{-n}\bigr)\right|_{X=0}$.
3. **Counterexample to the line 52 typographical omission**
   (`MvDiffOp.printed_line52_ne_substInv_complex`): for
   $f(X) = X (1 + X)^{-1} \in \mathbb{C}\llbracket X \rrbracket$ ($f(0) = 0$, $f'(0) = 1 \ne 0$),
   $[X^2] f^{\langle -1 \rangle}(X) = 1$, whereas the line 52 formula omitting the outer exponent
   $m$ on $(x / f(x))^m$ gives $\frac{1}{2} \ne 1$.
4. **Operator-iterate form of Lagrange inversion** (Eq. (4) and Lemma 7,
   lines 279–300): for $g = f^{\langle -1 \rangle}$ and $D_f(h) := \frac{1}{f'(X)} h'(X)$,
   $g^{(n)}(f(X)) = D_f^{[n-1]}\!\left(\frac{1}{f'(X)}\right)$ and
   $b_n = g^{(n)}(0) = \left.D_f^{[n-1]}\!\left(\frac{1}{f'(X)}\right)\right|_{X=0}$ for all
   $n \ge 1$.

## Main declarations

- `MvDiffOp.FormalCompGroup`, `MvDiffOp.FormalCompGroup.instGroup`,
  `MvDiffOp.mem_formalCompSubgroup_complex_iff`, `MvDiffOp.ratGeomCompElem`,
  `MvDiffOp.treeCompElem`: formal compositional group $R_1\llbracket X \rrbracket$ and concrete
  non-degenerate inhabitants $X(1+X)^{-1}$ and $X e^{-X}$.
- `MvDiffOp.divX`, `MvDiffOp.xDiv`, `MvDiffOp.iteratedDeriv_zero_eq_factorial_mul_coeff`,
  `MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv`,
  `MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv_xDiv`,
  `MvDiffOp.substInvOfIsUnit_eq_mk_iteratedDeriv_xDiv`,
  `MvDiffOp.substInv_complex_eq_mk_iteratedDeriv_xDiv`: formal quotient $X / f(X)$ and classic
  Lagrange inversion in derivative-at-zero coefficient and series forms (lines 52 and 275).
- `MvDiffOp.printed_line52_ne_substInv_complex`: counterexample on $\mathbb{C}\llbracket X
  \rrbracket$ witnessing the omitted exponent $m$ in line 52.
- `MvDiffOp.invDeriv`, `MvDiffOp.invDerivOp`,
  `MvDiffOp.iteratedDeriv_substInv_subst_eq`,
  `MvDiffOp.iteratedDeriv_zero_substInv_eq`,
  `MvDiffOp.factorial_mul_coeff_substInv_eq`,
  `MvDiffOp.factorial_mul_coeff_substInv_complex_eq`: Eq. (4) and Lemma 7.

## Source correspondence

All declarations live under `namespace Papers.arxiv_1602_03728`.

- Section 1, lines 50–53 (`arXiv:1602.03728v1`):
  `MvDiffOp.xDiv`, `MvDiffOp.substInvOfIsUnit_eq_mk_iteratedDeriv_xDiv`,
  `MvDiffOp.substInv_complex_eq_mk_iteratedDeriv_xDiv`,
  `MvDiffOp.printed_line52_ne_substInv_complex`.
- Section 5, lines 271–276: `MvDiffOp.FormalCompGroup`, `MvDiffOp.FormalCompGroup.instGroup`,
  `MvDiffOp.mem_formalCompSubgroup_complex_iff`,
  `MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv`,
  `MvDiffOp.factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv_xDiv`.
- Section 5, Lemma 7 and Eq. (4) (lines 279–300):
  `MvDiffOp.iteratedDeriv_substInv_subst_eq`, `MvDiffOp.iteratedDeriv_zero_substInv_eq`,
  `MvDiffOp.factorial_mul_coeff_substInv_eq`,
  `MvDiffOp.factorial_mul_coeff_substInv_complex_eq`.

## Formalization notes

In Section 1, line 52 of `arXiv:1602.03728v1`, the recalled Lagrange inversion formula is printed
without the outer power $m$ on $\bigl(x / f(x)\bigr)^m$ (whereas Section 5, line 275 states the
accurate exponent $\bigl(x / f(x)\bigr)^n$); `MvDiffOp.printed_line52_ne_substInv_complex`
verifies the discrepancy at $m = 2$ for $f(x) = x(1 + x)^{-1} \in \mathbb{C}\llbracket x
\rrbracket$.
-/

@[expose] public section

noncomputable section

open PowerSeries
open scoped PowerSeries

namespace Papers.arxiv_1602_03728

namespace MvDiffOp

section FormalCompGroup

variable (R : Type*) [CommRing R]

/-- The group `R_1⟦X⟧` of formal power series `f(X) = a_1 X + a_2 X^2 / 2! + ⋯` with zero constant
term and unit linear coefficient `coeff 1 f ∈ Rˣ`, under formal power series composition
`(f * g)(X) = f(g(X))`. -/
abbrev FormalCompGroup : Type _ :=
  {f : R⟦X⟧ // constantCoeff f = 0 ∧ IsUnit (coeff 1 f)}

namespace FormalCompGroup

variable {R}

/-- Underlying formal power series of an element of `MvDiffOp.FormalCompGroup R`. -/
def series (f : FormalCompGroup R) : R⟦X⟧ := f.1

/-- Coercion from `MvDiffOp.FormalCompGroup R` to its underlying formal power series `R⟦X⟧`. -/
scoped instance instCoeOut : CoeOut (FormalCompGroup R) R⟦X⟧ where
  coe := series

@[simp]
theorem series_mk (f : R⟦X⟧) (hf : constantCoeff f = 0 ∧ IsUnit (coeff 1 f)) :
    series ⟨f, hf⟩ = f := rfl

@[ext]
theorem ext {f g : FormalCompGroup R} (h : f.series = g.series) : f = g :=
  Subtype.ext h

@[simp]
theorem constantCoeff_series (f : FormalCompGroup R) : constantCoeff f.series = 0 :=
  f.2.1

/-- Linear coefficient `coeff 1 f.series` of `f : FormalCompGroup R` is a unit in `R`. -/
theorem isUnit_coeff_one_series (f : FormalCompGroup R) : IsUnit (coeff 1 f.series) :=
  f.2.2

/-- Every element of `FormalCompGroup R` has zero constant term, hence may be substituted into
arbitrary formal power series. -/
theorem hasSubst_series (f : FormalCompGroup R) : HasSubst f.series :=
  .of_constantCoeff_zero' f.constantCoeff_series

private theorem coeff_one_subst {f g : R⟦X⟧} (hg0 : constantCoeff g = 0) :
    coeff 1 (f.subst g) = coeff 1 f * coeff 1 g := by
  rw [PowerSeries.coeff_subst_eq_sum_range f hg0 1, Finset.sum_range_succ, Finset.sum_range_one]
  have hg_zero : coeff 1 (g ^ 0) = 0 := by simp
  rw [hg_zero, smul_zero, zero_add, pow_one, smul_eq_mul]

/-- Identity element `X` of `MvDiffOp.FormalCompGroup R`. -/
scoped instance instOne : One (FormalCompGroup R) where
  one := ⟨X, constantCoeff_X, by simp⟩

/-- Composition product `(f * g)(X) = f(g(X))` on `MvDiffOp.FormalCompGroup R`. -/
scoped instance instMul : Mul (FormalCompGroup R) where
  mul f g :=
    ⟨f.series.subst g.series,
      by rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero g.constantCoeff_series,
          f.constantCoeff_series, map_zero],
      by rw [coeff_one_subst g.constantCoeff_series]
         exact f.isUnit_coeff_one_series.mul g.isUnit_coeff_one_series⟩

/-- Compositional inverse `f⁻¹ = f^{\langle -1 \rangle}` on `MvDiffOp.FormalCompGroup R`. -/
scoped instance instInv : Inv (FormalCompGroup R) where
  inv f :=
    ⟨f.series.substInvOfIsUnit f.isUnit_coeff_one_series,
      constantCoeff_substInvOfIsUnit f.series f.isUnit_coeff_one_series,
      isUnit_coeff_one_of_subst_eq_X
        (HasSubst.substInvOfIsUnit f.series f.isUnit_coeff_one_series)
        (f.series.subst_substInvOfIsUnit_right f.constantCoeff_series f.isUnit_coeff_one_series)⟩

@[simp]
theorem series_one : (1 : FormalCompGroup R).series = X := rfl

@[simp]
theorem series_mul (f g : FormalCompGroup R) :
    (f * g).series = f.series.subst g.series := rfl

@[simp]
theorem series_inv (f : FormalCompGroup R) :
    (f⁻¹).series = f.series.substInvOfIsUnit f.isUnit_coeff_one_series := rfl

/-- `MvDiffOp.FormalCompGroup R` is a group under formal power series substitution. -/
scoped instance instGroup : Group (FormalCompGroup R) where
  mul_assoc f g h := by
    ext : 1
    exact subst_comp_subst_apply g.hasSubst_series h.hasSubst_series f.series
  one_mul f := by
    ext : 1
    exact subst_X f.hasSubst_series
  mul_one f := by
    ext : 1
    exact X_subst f.series
  inv_mul_cancel f := by
    ext : 1
    exact f.series.subst_substInvOfIsUnit_left f.constantCoeff_series f.isUnit_coeff_one_series

end FormalCompGroup

/-- Over `ℂ`, membership in `ℂ_1⟦X⟧` (`FormalCompGroup ℂ`) is equivalent to `f(0) = 0` and
`a_1 = coeff 1 f ≠ 0`. -/
theorem mem_formalCompSubgroup_complex_iff (f : ℂ⟦X⟧) :
    (constantCoeff f = 0 ∧ IsUnit (coeff 1 f)) ↔ constantCoeff f = 0 ∧ coeff 1 f ≠ 0 := by
  rw [isUnit_iff_ne_zero]

/-- Concrete rational power series `f(X) = X (1 + X)⁻¹ ∈ FormalCompGroup R` over any commutative
ring `R`. -/
def ratGeomCompElem : FormalCompGroup R :=
  ⟨lagrangeParam (1 + X : R⟦X⟧) (by simp),
    constantCoeff_lagrangeParam _ _,
    isUnit_coeff_one_lagrangeParam _ _⟩

/-- Concrete transcendental power series `f(X) = X e^{-X} ∈ FormalCompGroup R` over any commutative
`ℚ`-algebra `R`. -/
def treeCompElem [Algebra ℚ R] : FormalCompGroup R :=
  ⟨lagrangeParam (exp R) (by simp),
    constantCoeff_lagrangeParam _ _,
    isUnit_coeff_one_lagrangeParam _ _⟩

end FormalCompGroup

/-! ### Classic Lagrange inversion and line 52 counterexample -/

section ClassicLagrangeAndErratum

variable {R : Type*} [CommRing R]

/-- Quotient power series `f(X) / X = ∑_{k ≥ 0} ([X^{k + 1}] f) X^k` obtained by shifting
coefficients down by one degree. -/
def divX (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ coeff (k + 1) f

/-- Definitional unfolding of `MvDiffOp.divX`. -/
theorem divX_def (f : R⟦X⟧) : divX f = PowerSeries.mk fun k ↦ coeff (k + 1) f := rfl

@[simp]
theorem coeff_divX (f : R⟦X⟧) (k : ℕ) : coeff k (divX f) = coeff (k + 1) f :=
  coeff_mk k _

@[simp]
theorem constantCoeff_divX (f : R⟦X⟧) : constantCoeff (divX f) = coeff 1 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divX]

/-- When `f(0) = 0`, multiplying `divX f` by `X` recovers `f`. -/
theorem X_mul_divX {f : R⟦X⟧} (hf0 : constantCoeff f = 0) : X * divX f = f := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      coeff_zero_eq_constantCoeff_apply, hf0]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_divX]

/-- When `coeff 1 f` is a unit in `R`, `divX f` is a unit in `R⟦X⟧`. -/
theorem isUnit_divX {f : R⟦X⟧} (hf1 : IsUnit (coeff 1 f)) : IsUnit (divX f) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_divX]
  exact hf1

/-- Formal reciprocal quotient `X / f(X) := (f(X) / X)⁻¹ ∈ R⟦X⟧` for any `f ∈ R⟦X⟧` with unit
linear coefficient `hf1 : IsUnit (coeff 1 f)`. -/
def xDiv (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) : R⟦X⟧ :=
  ↑((isUnit_divX hf1).unit⁻¹)

/-- Definitional unfolding of `MvDiffOp.xDiv`. -/
theorem xDiv_def (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    xDiv f hf1 = ↑((isUnit_divX hf1).unit⁻¹) := rfl

@[simp]
theorem divX_mul_xDiv (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    divX f * xDiv f hf1 = 1 := by
  let U : R⟦X⟧ˣ := (isUnit_divX hf1).unit
  have hU : (U : R⟦X⟧) = divX f := IsUnit.unit_spec _
  calc
    divX f * xDiv f hf1 = (U : R⟦X⟧) * ↑(U⁻¹) := by rw [hU, xDiv_def]
    _ = 1 := U.mul_inv

@[simp]
theorem xDiv_mul_divX (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    xDiv f hf1 * divX f = 1 := by
  rw [mul_comm, divX_mul_xDiv]

/-- Whenever `f(0) = 0` and `f'(0) ∈ Rˣ`, `f(X) * (X / f(X)) = X` in `R⟦X⟧`. -/
theorem mul_xDiv_eq_X {f : R⟦X⟧} (hf0 : constantCoeff f = 0) (hf1 : IsUnit (coeff 1 f)) :
    f * xDiv f hf1 = X := by
  calc
    f * xDiv f hf1 = (X * divX f) * xDiv f hf1 := by rw [X_mul_divX hf0]
    _ = X := by rw [mul_assoc, divX_mul_xDiv, mul_one]

/-- Over a field `K` (such as `ℂ`), `xDiv f hf1` agrees with the ring inverse `(divX f)⁻¹` in
`K⟦X⟧`. -/
theorem xDiv_eq_inv_divX {K : Type*} [Field K] (f : K⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    xDiv f hf1 = (divX f)⁻¹ := by
  have hd0 : constantCoeff (divX f) ≠ 0 := by
    rw [constantCoeff_divX]
    exact hf1.ne_zero
  apply (isUnit_divX hf1).mul_left_cancel
  rw [divX_mul_xDiv, PowerSeries.mul_inv_cancel _ hd0]

/-- Evaluating the `k`-th formal derivative `(d⁄dX)^[k] h` at `X = 0` extracts `k! * [X^k] h`. -/
theorem iteratedDeriv_zero_eq_factorial_mul_coeff (k : ℕ) (h : R⟦X⟧) :
    constantCoeff ((d⁄dX)^[k] h) = (k.factorial : R) * coeff k h := by
  induction k generalizing h with
  | zero =>
    simp [coeff_zero_eq_constantCoeff]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (d⁄dX h), coeff_derivative, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Classic Lagrange inversion in derivative-at-zero form: if `f = X * u` with `u ∈ R⟦X⟧ˣ`
(so `u(X) = f(X)/X` and `u⁻¹(X) = X/f(X)`), then for every `n ≥ 1`,
`b_n = n! * [X^n] f^{\langle -1 \rangle}(X) = constantCoeff ((d⁄dX)^[n - 1] ((u⁻¹ : R⟦X⟧) ^ n))`. -/
theorem factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv {f : R⟦X⟧} {u : R⟦X⟧ˣ}
    (hf : f = X * (u : R⟦X⟧)) (hf1 : IsUnit (coeff 1 f)) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) * coeff n (f.substInvOfIsUnit hf1) =
      constantCoeff ((d⁄dX)^[n - 1] ((↑(u⁻¹) : R⟦X⟧) ^ n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, iteratedDeriv_zero_eq_factorial_mul_coeff]
  have hlag := nsmul_coeff_subst_substInvOfIsUnit_helper f u hf hf1 m
  exact hlag
where
  nsmul_coeff_subst_substInvOfIsUnit_helper (f : R⟦X⟧) (u : R⟦X⟧ˣ)
      (hf : f = X * (u : R⟦X⟧)) (hf1 : IsUnit (coeff 1 f)) (m : ℕ) :
      ((m + 1).factorial : R) * coeff (m + 1) (f.substInvOfIsUnit hf1) =
        (m.factorial : R) * coeff m ((↑(u⁻¹) : R⟦X⟧) ^ (m + 1)) := by
    have hlag := nsmul_coeff_succ_subst_substInvOfIsUnit (X : R⟦X⟧) hf hf1 m
    have hhas : HasSubst (f.substInvOfIsUnit hf1) := HasSubst.substInvOfIsUnit f hf1
    rw [subst_X hhas, derivative_X, one_mul, nsmul_eq_mul] at hlag
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_left_comm ((m + 1 : ℕ) : R), hlag]

/-- Classic Lagrange inversion in derivative-at-zero form directly in terms of `xDiv f hf1`
(`X / f(X)`): for any `f ∈ R⟦X⟧` with `f(0) = 0`, `f'(0) ∈ Rˣ`, and `n ≥ 1`,
`b_n = n! * [X^n] f^{\langle -1 \rangle}(X) = constantCoeff ((d⁄dX)^[n - 1] (xDiv f hf1 ^ n))`. -/
theorem factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv_xDiv {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf1 : IsUnit (coeff 1 f)) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) * coeff n (f.substInvOfIsUnit hf1) =
      constantCoeff ((d⁄dX)^[n - 1] (xDiv f hf1 ^ n)) := by
  let u : R⟦X⟧ˣ := (isUnit_divX hf1).unit
  have hu : (u : R⟦X⟧) = divX f := IsUnit.unit_spec _
  have hf : f = X * (u : R⟦X⟧) := by rw [hu, X_mul_divX hf0]
  exact factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv hf hf1 hn

/-- Series-level Lagrange inversion formula over any commutative `ℚ`-algebra `R`: for `f ∈ R⟦X⟧`
with `f(0) = 0` and `f'(0) ∈ Rˣ`,
`f^{\langle -1 \rangle}(X) = ∑_{m ≥ 1} ((d⁄dX)^{m - 1} (X / f(X))^m)|_{X=0} * X^m / m!`. -/
theorem substInvOfIsUnit_eq_mk_iteratedDeriv_xDiv [Algebra ℚ R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf1 : IsUnit (coeff 1 f)) :
    f.substInvOfIsUnit hf1 =
      PowerSeries.mk fun m ↦
        if m = 0 then 0
        else algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
          constantCoeff ((d⁄dX)^[m - 1] (xDiv f hf1 ^ m)) := by
  ext m
  rw [coeff_mk]
  cases m with
  | zero =>
    rw [ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply, constantCoeff_substInvOfIsUnit]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k),
      ← factorial_mul_coeff_substInv_eq_constantCoeff_iteratedDeriv_xDiv hf0 hf1 (Nat.succ_pos k)]
    have hcast : ((k + 1).factorial : R) = algebraMap ℚ R ((k + 1).factorial : ℚ) := by simp
    have hne : ((k + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    rw [hcast, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- Series-level Lagrange inversion formula over `ℂ⟦X⟧`: for `f ∈ ℂ⟦X⟧` with `f(0) = 0` and
`coeff 1 f ≠ 0`,
`f^{\langle -1 \rangle}(X) = ∑_{m ≥ 1} ((d⁄dX)^{m - 1} (X / f(X))^m)|_{X=0} * X^m / m!`. -/
theorem substInv_complex_eq_mk_iteratedDeriv_xDiv {f : ℂ⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf1 : coeff 1 f ≠ 0) :
    f.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hf1) =
      PowerSeries.mk fun m ↦
        if m = 0 then 0
        else constantCoeff
            ((d⁄dX)^[m - 1] (xDiv f (isUnit_iff_ne_zero.mpr hf1) ^ m)) *
          (m.factorial : ℂ)⁻¹ := by
  have hu : IsUnit (coeff 1 f) := isUnit_iff_ne_zero.mpr hf1
  rw [substInvOfIsUnit_eq_mk_iteratedDeriv_xDiv hf0 hu]
  ext m
  simp only [coeff_mk]
  split_ifs with hm
  · rfl
  · have hq : algebraMap ℚ ℂ ((m.factorial : ℚ)⁻¹) = (m.factorial : ℂ)⁻¹ := by simp
    rw [hq, mul_comm]

/-- Witness on `ℂ⟦X⟧` showing that omitting the outer exponent `m` on `(X / f(X))^m` in Lagrange
inversion yields a different coefficient and power series at `m = 2`: for
`f(X) = X (1 + X)⁻¹ ∈ ℂ⟦X⟧`, `f(0) = 0`, `f'(0) = 1 ≠ 0`, and `X / f(X) = 1 + X`, the
compositional inverse has `[X^2] f^{\langle -1 \rangle} = 1`, whereas
`(1 / 2!) * (d/dX (1 + X))|_{X=0} = 1 / 2 ≠ 1`. -/
theorem printed_line52_ne_substInv_complex :
    ∃ (f : ℂ⟦X⟧) (u : ℂ⟦X⟧ˣ) (hf1 : IsUnit (coeff 1 f)),
      constantCoeff f = 0 ∧ coeff 1 f ≠ 0 ∧ f = X * (u : ℂ⟦X⟧) ∧
        xDiv f hf1 = ↑(u⁻¹) ∧
        coeff 2 (f.substInvOfIsUnit hf1) = 1 ∧
        constantCoeff ((d⁄dX)^[2 - 1] (xDiv f hf1)) * ((2 : ℕ).factorial : ℂ)⁻¹ =
          (1 / 2 : ℂ) ∧
        f.substInvOfIsUnit hf1 ≠
          (PowerSeries.mk fun m ↦
            if m = 0 then 0
            else constantCoeff ((d⁄dX)^[m - 1] (xDiv f hf1)) * (m.factorial : ℂ)⁻¹) := by
  let φ : ℂ⟦X⟧ := 1 + X
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  let v : ℂ⟦X⟧ˣ := (isUnit_iff_constantCoeff.mpr hφ).unit
  have hv : (v : ℂ⟦X⟧) = 1 + X := IsUnit.unit_spec (isUnit_iff_constantCoeff.mpr hφ)
  let u : ℂ⟦X⟧ˣ := v⁻¹
  have hu_inv : (↑(u⁻¹) : ℂ⟦X⟧) = 1 + X := by simp [u, hv]
  let f : ℂ⟦X⟧ := lagrangeParam φ hφ
  have hf_eq : f = X * (u : ℂ⟦X⟧) := lagrangeParam_def φ hφ
  have hf0 : constantCoeff f = 0 := constantCoeff_lagrangeParam φ hφ
  have hf1 : IsUnit (coeff 1 f) := isUnit_coeff_one_lagrangeParam φ hφ
  have hf1_ne : coeff 1 f ≠ 0 := hf1.ne_zero
  have hdiv : divX f = (u : ℂ⟦X⟧) := by
    ext k
    rw [coeff_divX, hf_eq, coeff_succ_X_mul]
  have hxdiv : xDiv f hf1 = ↑(u⁻¹) := by
    apply (isUnit_divX hf1).mul_left_cancel
    rw [divX_mul_xDiv, hdiv, u.mul_inv]
  -- Compute `[X^2] f^{\langle -1 \rangle} = 1` via `coeff_succ_lagrangeSeries` at `n = 1`.
  have hinv_coeff : coeff 2 (f.substInvOfIsUnit hf1) = 1 := by
    rw [← lagrangeSeries_def φ hφ, coeff_succ_lagrangeSeries φ hφ 1]
    have hsq : coeff 1 ((1 + X : ℂ⟦X⟧) ^ 2) = 2 := by
      have hxp : (1 + X : ℂ⟦X⟧) ^ 2 = 1 + C 2 * X + X ^ 2 := by
        rw [map_ofNat]
        ring
      rw [hxp]
      simp [coeff_X_pow]
    rw [show φ = 1 + X from rfl, hsq]
    norm_num
  -- Compute the unexponentiated formula at `m = 2`: `(d/dX (1 + X))|_{X=0} / 2! = 1 / 2`.
  have hline52 :
      constantCoeff ((d⁄dX)^[2 - 1] (xDiv f hf1)) * ((2 : ℕ).factorial : ℂ)⁻¹ =
        (1 / 2 : ℂ) := by
    rw [hxdiv, hu_inv]
    simp only [Nat.reduceSub, Function.iterate_one, map_add, derivative_one, derivative_X,
      zero_add, constantCoeff_one, Nat.factorial_two]
    norm_num
  refine ⟨f, u, hf1, hf0, hf1_ne, hf_eq, hxdiv, hinv_coeff, hline52, ?_⟩
  intro hser
  have hc2 := congrArg (coeff 2) hser
  rw [hinv_coeff, coeff_mk, ite_eq_right (by decide : (2 : ℕ) ≠ 0), hline52] at hc2
  norm_num at hc2

end ClassicLagrangeAndErratum

/-! ### Operator-iterate form of Lagrange inversion -/

section OperatorLagrange

variable {R : Type*} [CommRing R]

/-- Given `f ∈ R⟦X⟧` with `coeff 1 f ∈ Rˣ`, its formal derivative `d⁄dX f` has unit constant
coefficient `coeff 1 f`, hence is a unit in `R⟦X⟧`. -/
theorem isUnit_derivative_of_isUnit_coeff_one {f : R⟦X⟧} (hf1 : IsUnit (coeff 1 f)) :
    IsUnit (d⁄dX f) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simpa using hf1

/-- The reciprocal derivative series `1 / f'(X) ∈ R⟦X⟧` for a formal power series `f` with
`IsUnit (coeff 1 f)`. -/
def invDeriv (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) : R⟦X⟧ :=
  ↑((isUnit_derivative_of_isUnit_coeff_one hf1).unit⁻¹)

/-- Definitional unfolding of `MvDiffOp.invDeriv`. -/
theorem invDeriv_def (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    invDeriv f hf1 = ↑((isUnit_derivative_of_isUnit_coeff_one hf1).unit⁻¹) := rfl

@[simp]
theorem mul_invDeriv (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    d⁄dX f * invDeriv f hf1 = 1 := by
  let U : R⟦X⟧ˣ := (isUnit_derivative_of_isUnit_coeff_one hf1).unit
  have hU : (U : R⟦X⟧) = d⁄dX f := IsUnit.unit_spec _
  calc
    d⁄dX f * invDeriv f hf1 = (U : R⟦X⟧) * ↑(U⁻¹) := by rw [hU, invDeriv_def]
    _ = 1 := U.mul_inv

@[simp]
theorem invDeriv_mul (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    invDeriv f hf1 * d⁄dX f = 1 := by
  rw [mul_comm, mul_invDeriv]

/-- Over a field `K` (such as `ℂ`), `invDeriv f hf1` agrees with the ring inverse `(d⁄dX f)⁻¹` in
`K⟦X⟧`. -/
theorem invDeriv_eq_inv {K : Type*} [Field K] (f : K⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    invDeriv f hf1 = (d⁄dX f)⁻¹ := by
  have hd0 : constantCoeff (d⁄dX f) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simpa using hf1.ne_zero
  apply (isUnit_derivative_of_isUnit_coeff_one hf1).mul_left_cancel
  rw [mul_invDeriv, PowerSeries.mul_inv_cancel _ hd0]

/-- The univariate first-order differential operator `D_f = (1 / f'(X)) (d / dX)` on `R⟦X⟧`
associated to `f ∈ R⟦X⟧` with `IsUnit (coeff 1 f)`. -/
def invDerivOp (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun h := invDeriv f hf1 * d⁄dX h
  map_add' h₁ h₂ := by rw [map_add, mul_add]
  map_smul' c h := by rw [Derivation.map_smul, mul_smul_comm]; rfl

@[simp]
theorem invDerivOp_apply (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) (h : R⟦X⟧) :
    invDerivOp f hf1 h = invDeriv f hf1 * d⁄dX h := rfl

/-- Higher-derivative chain-rule identity for compositional inverses: for any `f ∈ R⟦X⟧` with
`f(0) = 0` and `f'(0) ∈ Rˣ`, letting `g = f^{\langle -1 \rangle}`, we have
`((d⁄dX)^[n] g).subst f = (invDerivOp f hf1)^[n - 1] (invDeriv f hf1)` for every `n ≥ 1`. -/
theorem iteratedDeriv_substInv_subst_eq {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) {n : ℕ} (hn : 1 ≤ n) :
    ((d⁄dX)^[n] (f.substInvOfIsUnit hf1)).subst f =
      (invDerivOp f hf1)^[n - 1] (invDeriv f hf1) := by
  have hfs : HasSubst f := .of_constantCoeff_zero' hf0
  set g : R⟦X⟧ := f.substInvOfIsUnit hf1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    simp only [zero_add, tsub_self, Function.iterate_one, Function.iterate_zero, id_eq]
    have hgf : g.subst f = X := f.subst_substInvOfIsUnit_left hf0 hf1
    have hchain : (d⁄dX g).subst f * d⁄dX f = 1 := by
      rw [← derivative_subst hfs (f := g), hgf, derivative_X]
    calc
      (d⁄dX g).subst f = ((d⁄dX g).subst f * d⁄dX f) * invDeriv f hf1 := by
        rw [mul_assoc, mul_invDeriv, mul_one]
      _ = invDeriv f hf1 := by rw [hchain, one_mul]
  | succ m ih =>
    have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
    have hsub0 : m + 1 - 1 = m := by omega
    rw [hsub0] at ih
    have hchain :
        d⁄dX (((d⁄dX)^[m + 1] g).subst f) =
          ((d⁄dX)^[m + 1 + 1] g).subst f * d⁄dX f := by
      rw [derivative_subst hfs (f := (d⁄dX)^[m + 1] g),
        Function.iterate_succ_apply' (d⁄dX) (m + 1) g]
    rw [ih] at hchain
    rw [hsub1, Function.iterate_succ_apply' (invDerivOp f hf1) m]
    calc
      ((d⁄dX)^[m + 1 + 1] g).subst f
        = (((d⁄dX)^[m + 1 + 1] g).subst f * d⁄dX f) * invDeriv f hf1 := by
            rw [mul_assoc, mul_invDeriv, mul_one]
      _ = invDerivOp f hf1 ((invDerivOp f hf1)^[m] (invDeriv f hf1)) := by
            rw [← hchain, invDerivOp_apply, mul_comm]

/-- Derivative-at-zero formula for compositional inverses: for any `f ∈ R⟦X⟧` with `f(0) = 0` and
`f'(0) ∈ Rˣ`, letting `g = f^{\langle -1 \rangle}`,
`g^{(n)}(0) = constantCoeff ((invDerivOp f hf1)^[n - 1] (invDeriv f hf1))` for all `n ≥ 1`. -/
theorem iteratedDeriv_zero_substInv_eq {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) {n : ℕ} (hn : 1 ≤ n) :
    constantCoeff ((d⁄dX)^[n] (f.substInvOfIsUnit hf1)) =
      constantCoeff ((invDerivOp f hf1)^[n - 1] (invDeriv f hf1)) := by
  have h := congrArg constantCoeff (iteratedDeriv_substInv_subst_eq hf0 hf1 hn)
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hf0, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  exact h

/-- Operator-iterate form of Lagrange inversion over any commutative ring `R`: for `f ∈ R⟦X⟧` with
`f(0) = 0` and `f'(0) ∈ Rˣ` and any `n ≥ 1`, the exponential inverse coefficient
`b_n = n! * [X^n] f^{\langle -1 \rangle}(X)` equals
`constantCoeff ((invDerivOp f hf1)^[n - 1] (invDeriv f hf1))`. -/
theorem factorial_mul_coeff_substInv_eq {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) * coeff n (f.substInvOfIsUnit hf1) =
      constantCoeff ((invDerivOp f hf1)^[n - 1] (invDeriv f hf1)) := by
  rw [← iteratedDeriv_zero_eq_factorial_mul_coeff, iteratedDeriv_zero_substInv_eq hf0 hf1 hn]

/-- Specialization of operator-iterate Lagrange inversion to `ℂ⟦X⟧`: for `f ∈ ℂ⟦X⟧` with
`f(0) = 0`, `a_1 = coeff 1 f ≠ 0`, and `n ≥ 1`,
`b_n = n! * [X^n] f^{\langle -1 \rangle}(X) = (((d⁄dX f)⁻¹ * d⁄dX)^[n - 1] (d⁄dX f)⁻¹)|_{X=0}`. -/
theorem factorial_mul_coeff_substInv_complex_eq {f : ℂ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : coeff 1 f ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℂ) * coeff n (f.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hf1)) =
      constantCoeff (((fun h : ℂ⟦X⟧ ↦ (d⁄dX f)⁻¹ * d⁄dX h)^[n - 1]) (d⁄dX f)⁻¹) := by
  have hu : IsUnit (coeff 1 f) := isUnit_iff_ne_zero.mpr hf1
  rw [factorial_mul_coeff_substInv_eq hf0 hu hn]
  have hfun : (invDerivOp f hu : ℂ⟦X⟧ → ℂ⟦X⟧) = fun h ↦ (d⁄dX f)⁻¹ * d⁄dX h := by
    ext h k
    rw [invDerivOp_apply, invDeriv_eq_inv]
  rw [hfun, invDeriv_eq_inv f hu]

end OperatorLagrange

end MvDiffOp

end Papers.arxiv_1602_03728

end
