module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Three Multiplications on Multivariate Differential Operators

This module formalizes Section 2 of A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion
formula"* (`arXiv:1602.03728v1`), introducing the space of $n$-variable formal differential
operators $\mathrm{Diff}_n$ over a commutative ring $R$, the homogeneous differential-order
submodules $\mathrm{Diff}_{n,k}$ and first-order vector fields $\mathrm{Vect}(n) =
\mathrm{Diff}_{n,1}$, and the three binary multiplications:

1. **Composition** $\diamond$ (`Mul` / `Ring` / `Algebra R` on `MvDiffOp n R`), defined on
   generators by
   $u \partial^\alpha \diamond v \partial^\beta = \sum_{\gamma \le \alpha} \binom{\alpha}{\gamma}
   u \partial^\gamma(v) \partial^{\alpha - \gamma + \beta}$, together with its faithful action
   `MvDiffOp.act` on `MvPowerSeries (Fin n) R` over torsion-free coefficient rings.
2. **White multiplication** $\circ$ (`MvDiffOp.white`), defined on generators by
   $u \partial^\alpha \circ v \partial^\beta = u \partial^\alpha(v) \partial^\beta$.
3. **Black multiplication** $\bullet$ (`MvDiffOp.black`, bundled as `CommRing` / `Algebra` on the
   type synonym `BlackMvDiffOp n R`), defined on generators by
   $u \partial^\alpha \bullet v \partial^\beta = (u v) \partial^{\alpha + \beta}$.

## Main declarations

- `MvDiffOp`, `MvDiffOp.monomialOp`, `MvDiffOp.pderivOp`, `MvDiffOp.diffOrderSubmodule`,
  `MvDiffOp.vectSubmodule`, `MvDiffOp.mem_vectSubmodule_iff`: formal differential operators,
  homogeneous differential-order submodules, and first-order vector fields.
- `MvDiffOp.multiChoose`, `MvDiffOp.iterPderiv`, `MvDiffOp.iterPderiv_comp`,
  `MvDiffOp.iterPderiv_mul`: multi-index binomial coefficients and iterated partial derivatives
  $\partial^\alpha = \alpha! \cdot D^\alpha$ via multivariate Hasse derivatives.
- `MvDiffOp.comp_assoc`, `MvDiffOp.act`, `MvDiffOp.act_injective`: associative ring/algebra
  structure for composition $\diamond$ and faithful endomorphism action on
  `MvPowerSeries (Fin n) R`.
- `MvDiffOp.white`, `MvDiffOp.black`, `BlackMvDiffOp`, `MvDiffOp.toBlack`,
  `BlackMvDiffOp.ofBlack`: white ($\circ$) and black ($\bullet$) multiplications and the commutative
  black-multiplication algebra.
- `MvDiffOp.whiteAssoc`, `MvDiffOp.whiteAssoc_eq_black_white`, `MvDiffOp.white_black_leibniz`,
  `MvDiffOp.whiteAssoc_comm_of_mem_vect`, `MvDiffOp.comp_eq_white_add_black`,
  `MvDiffOp.white_white_eq_comp_white`, `MvDiffOp.white_finset_prod_black`: identities of
  Proposition 2, Corollary 3, and the finite-product black Leibniz rule.

## Source correspondence

All declarations live under `namespace Papers.arxiv_1602_03728`.

- Section 2 (`arXiv:1602.03728v1`, lines 63–124):
  - Definitions of $\mathrm{Diff}_n$, $\mathrm{Diff}_{n,k}$, $\mathrm{Vect}(n)$, $\diamond$,
    $\circ$, $\bullet$ (lines 65–81): `MvDiffOp`, `MvDiffOp.diffOrderSubmodule`,
    `MvDiffOp.vectSubmodule`, `MvDiffOp.instRing`, `MvDiffOp.white`, `MvDiffOp.black`,
    `BlackMvDiffOp`.
  - Proposition 2 (lines 83–95): `MvDiffOp.comp_assoc`,
    `MvDiffOp.black_assoc`, `MvDiffOp.black_comm`, `MvDiffOp.whiteAssoc_eq_black_white`,
    `MvDiffOp.white_black_leibniz`, `MvDiffOp.whiteAssoc_comm_of_mem_vect`.
  - Corollary 3 and proof decomposition (lines 115–124):
    `MvDiffOp.comp_eq_white_add_black`, `MvDiffOp.white_white_eq_comp_white`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1602_03728

/-- Formal linear differential operators in `n` variables with coefficients in
`MvPowerSeries (Fin n) R`, represented as finitely supported multi-index families
`∑ α, u_α ∂^α`. -/
abbrev MvDiffOp (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  (Fin n →₀ ℕ) →₀ MvPowerSeries (Fin n) R

/-- Type synonym for `MvDiffOp n R` equipped with the associative, commutative black
multiplication `•` (`u ∂^α • v ∂^β = (u * v) ∂^(α + β)`). -/
def BlackMvDiffOp (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MvDiffOp n R

namespace MvDiffOp

section IterPderiv

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Multi-index factorial `α! = ∏ i, (α i)!` for `α : Fin n →₀ ℕ`. -/
def multiFactorial (α : Fin n →₀ ℕ) : ℕ :=
  α.prod fun _ k ↦ k.factorial

/-- Definitional unfolding of `MvDiffOp.multiFactorial`. -/
theorem multiFactorial_def (α : Fin n →₀ ℕ) :
    multiFactorial α = α.prod fun _ k ↦ k.factorial := rfl

@[simp]
theorem multiFactorial_zero : multiFactorial (0 : Fin n →₀ ℕ) = 1 := by
  simp [multiFactorial_def]

@[simp]
theorem multiFactorial_single (i : Fin n) (k : ℕ) :
    multiFactorial (Finsupp.single i k) = k.factorial := by
  rw [multiFactorial_def]
  exact Finsupp.prod_single_index (by simp)

/-- Multi-index factorial `multiFactorial α` is strictly positive for every `α`. -/
theorem multiFactorial_pos (α : Fin n →₀ ℕ) : 0 < multiFactorial α := by
  rw [multiFactorial_def, Finsupp.prod]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Multi-index binomial coefficient `∏ i, (α i).choose (γ i)` for `α, γ : Fin n →₀ ℕ`. -/
def multiChoose (α γ : Fin n →₀ ℕ) : ℕ :=
  ∏ i : Fin n, (α i).choose (γ i)

/-- Definitional unfolding of `MvDiffOp.multiChoose`. -/
theorem multiChoose_def (α γ : Fin n →₀ ℕ) :
    multiChoose α γ = ∏ i : Fin n, (α i).choose (γ i) := rfl

@[simp]
theorem multiChoose_zero_right (α : Fin n →₀ ℕ) : multiChoose α 0 = 1 := by
  simp [multiChoose_def]

@[simp]
theorem multiChoose_self (α : Fin n →₀ ℕ) : multiChoose α α = 1 := by
  simp [multiChoose_def]

/-- Multi-index binomial coefficient `multiChoose α γ` vanishes unless `γ ≤ α`. -/
theorem multiChoose_eq_zero_of_not_le {α γ : Fin n →₀ ℕ} (h : ¬ γ ≤ α) :
    multiChoose α γ = 0 := by
  rw [Finsupp.le_def, not_forall] at h
  obtain ⟨i, hi⟩ := h
  rw [multiChoose_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt (lt_of_not_ge hi))

private lemma prod_choose_eq_zero_of_not_le {α β : Fin n →₀ ℕ} (h : ¬ α ≤ β) :
    (α.prod fun j k ↦ (β j).choose k) = 0 := by
  rw [Finsupp.le_def, not_forall] at h
  obtain ⟨i, hi⟩ := h
  have hi_lt : β i < α i := lt_of_not_ge hi
  have hi_mem : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [Finsupp.prod]
  exact Finset.prod_eq_zero hi_mem (Nat.choose_eq_zero_of_lt hi_lt)

private lemma multiFactorial_eq_univ_prod (α : Fin n →₀ ℕ) :
    multiFactorial α = ∏ i : Fin n, (α i).factorial := by
  rw [multiFactorial_def, Finsupp.prod]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero]

private lemma multiChoose_mul_multiFactorial {α γ : Fin n →₀ ℕ} (h : γ ≤ α) :
    multiChoose α γ * multiFactorial γ * multiFactorial (α - γ) = multiFactorial α := by
  rw [multiChoose_def, multiFactorial_eq_univ_prod, multiFactorial_eq_univ_prod,
    multiFactorial_eq_univ_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.tsub_apply]
  exact Nat.choose_mul_factorial_mul_factorial (h i)

private lemma add_prod_choose_mul_multiFactorial (α β : Fin n →₀ ℕ) :
    (α.prod fun j k ↦ (k + β j).choose k) * multiFactorial α * multiFactorial β =
      multiFactorial (α + β) := by
  have hprod : (α.prod fun j k ↦ (k + β j).choose k) =
      ∏ j : Fin n, (β j + α j).choose (α j) := by
    rw [Finsupp.prod]
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).trans ?_
    · rw [Finsupp.notMem_support_iff.mp hj, Nat.choose_zero_right]
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]
  rw [hprod, multiFactorial_eq_univ_prod, multiFactorial_eq_univ_prod,
    multiFactorial_eq_univ_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finsupp.add_apply]
  have h := Nat.add_choose_mul_factorial_mul_factorial (β j) (α j)
  calc
    (β j + α j).choose (α j) * (α j).factorial * (β j).factorial
      = (β j + α j).choose (α j) * (β j).factorial * (α j).factorial := by ring
    _ = (β j + α j).factorial := h
    _ = (α j + β j).factorial := by rw [add_comm]

/-- The iterated partial derivative operator `∂^α = α! • hasseDeriv α` on `n`-variable formal
power series `MvPowerSeries (Fin n) R`. -/
def iterPderiv (α : Fin n →₀ ℕ) : MvPowerSeries (Fin n) R →ₗ[R] MvPowerSeries (Fin n) R :=
  multiFactorial α • MvPowerSeries.hasseDeriv α

/-- Definitional unfolding of `MvDiffOp.iterPderiv`. -/
theorem iterPderiv_def (α : Fin n →₀ ℕ) :
    (iterPderiv α : MvPowerSeries (Fin n) R →ₗ[R] MvPowerSeries (Fin n) R) =
      multiFactorial α • MvPowerSeries.hasseDeriv α := rfl

@[simp]
theorem iterPderiv_zero :
    (iterPderiv (0 : Fin n →₀ ℕ) : MvPowerSeries (Fin n) R →ₗ[R] MvPowerSeries (Fin n) R) =
      LinearMap.id := by
  simp [iterPderiv_def]

/-- Pointwise evaluation `iterPderiv 0 f = f`. -/
theorem iterPderiv_zero_apply (f : MvPowerSeries (Fin n) R) :
    iterPderiv (0 : Fin n →₀ ℕ) f = f := by
  simp [iterPderiv_zero]

@[simp]
theorem iterPderiv_single_one (i : Fin n) :
    (iterPderiv (Finsupp.single i 1) : MvPowerSeries (Fin n) R →ₗ[R] MvPowerSeries (Fin n) R) =
      (MvPowerSeries.pderiv i).toLinearMap := by
  ext f m; simp [iterPderiv_def]

/-- Pointwise evaluation `iterPderiv (single i 1) f = MvPowerSeries.pderiv i f`. -/
theorem iterPderiv_single_one_apply (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    iterPderiv (Finsupp.single i 1) f = MvPowerSeries.pderiv i f := by
  simp [iterPderiv_def]

/-- In a single variable `X_i`, `iterPderiv (single i k)` agrees with the `k`-fold iterate of
`MvPowerSeries.pderiv i`. -/
theorem iterPderiv_single_apply (i : Fin n) (k : ℕ) (f : MvPowerSeries (Fin n) R) :
    iterPderiv (Finsupp.single i k) f = (MvPowerSeries.pderiv i)^[k] f := by
  rw [iterPderiv_def, LinearMap.smul_apply, multiFactorial_single,
    MvPowerSeries.factorial_smul_hasseDeriv_single]

@[simp]
theorem iterPderiv_C {α : Fin n →₀ ℕ} (hα : α ≠ 0) (c : R) :
    iterPderiv α (MvPowerSeries.C c : MvPowerSeries (Fin n) R) = 0 := by
  rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_C hα, smul_zero]

@[simp]
theorem iterPderiv_one {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    iterPderiv α (1 : MvPowerSeries (Fin n) R) = 0 := by
  rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_one hα, smul_zero]

/-- Composition law `∂^α ∘ ∂^β = ∂^(α + β)` for multi-index partial derivatives. -/
theorem iterPderiv_comp (α β : Fin n →₀ ℕ) :
    (iterPderiv α : MvPowerSeries (Fin n) R →ₗ[R] _).comp (iterPderiv β) =
      iterPderiv (α + β) := by
  rw [iterPderiv_def, iterPderiv_def, iterPderiv_def, LinearMap.comp_smul, LinearMap.smul_comp,
    MvPowerSeries.hasseDeriv_comp, smul_smul, smul_smul]
  congr 1
  calc
    multiFactorial β * multiFactorial α * (α.prod fun j k ↦ (k + β j).choose k)
      = (α.prod fun j k ↦ (k + β j).choose k) * multiFactorial α * multiFactorial β := by ring
    _ = multiFactorial (α + β) := add_prod_choose_mul_multiFactorial α β

/-- Pointwise composition law `∂^α (∂^β f) = ∂^(α + β) f`. -/
theorem iterPderiv_iterPderiv (α β : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) R) :
    iterPderiv α (iterPderiv β f) = iterPderiv (α + β) f :=
  LinearMap.congr_fun (iterPderiv_comp α β) f

/-- Multi-index Leibniz rule `∂^α (f * g) = ∑_{γ ≤ α} α.multiChoose γ • (∂^γ f * ∂^(α - γ) g)`. -/
theorem iterPderiv_mul (α : Fin n →₀ ℕ) (f g : MvPowerSeries (Fin n) R) :
    iterPderiv α (f * g) =
      ∑ γ ∈ Finset.Iic α, multiChoose α γ • (iterPderiv γ f * iterPderiv (α - γ) g) := by
  rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_mul, Finset.smul_sum]
  refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    exact Finset.mem_Iic.mpr (hx ▸ le_self_add)
  · intro x₁ hx₁ x₂ hx₂ h1
    rw [Finset.mem_antidiagonal] at hx₁ hx₂
    have h2 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := hx₁.trans hx₂.symm
    rw [h1] at h2
    exact Prod.ext h1 (add_left_cancel h2)
  · intro γ hγ
    have hle : γ ≤ α := Finset.mem_Iic.mp hγ
    exact ⟨(γ, α - γ), Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle), rfl⟩
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hle : x.1 ≤ α := hx ▸ le_self_add
    have h2 : α - x.1 = x.2 := by rw [← hx, add_tsub_cancel_left]
    rw [← h2, iterPderiv_def, iterPderiv_def, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_mul_smul_comm, smul_smul, ← multiChoose_mul_multiFactorial hle]
    congr 1; ring

/-- Evaluating `∂^α X^α` at the origin yields `α!`. -/
theorem constantCoeff_iterPderiv_monomial_self (α : Fin n →₀ ℕ) :
    MvPowerSeries.constantCoeff (iterPderiv α (MvPowerSeries.monomial α (1 : R))) =
      (multiFactorial α : R) := by
  rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_monomial, tsub_self,
    map_nsmul, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
    ite_eq_left rfl]
  have hp : (α.prod fun j k ↦ (α j).choose k) = 1 :=
    Finset.prod_eq_one fun j _ ↦ Nat.choose_self (α j)
  simp [hp]

/-- Evaluating `∂^α X^β` at the origin vanishes whenever `α ≠ β`. -/
theorem constantCoeff_iterPderiv_monomial_of_ne {α β : Fin n →₀ ℕ} (hne : α ≠ β) :
    MvPowerSeries.constantCoeff (iterPderiv α (MvPowerSeries.monomial β (1 : R))) = 0 := by
  rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_monomial, map_nsmul,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial]
  by_cases hle : α ≤ β
  · have hsub : (0 : Fin n →₀ ℕ) ≠ β - α := fun h0 ↦
      hne (le_antisymm hle (tsub_eq_zero_iff_le.mp h0.symm))
    rw [ite_eq_right hsub, smul_zero]
  · rw [prod_choose_eq_zero_of_not_le hle]; simp

end IterPderiv

section GeneratorsAndOrder

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The single-term differential operator `u ∂^α ∈ MvDiffOp n R`. -/
def monomialOp (α : Fin n →₀ ℕ) (u : MvPowerSeries (Fin n) R) : MvDiffOp n R :=
  Finsupp.single α u

/-- Definitional unfolding of `MvDiffOp.monomialOp`. -/
theorem monomialOp_def (α : Fin n →₀ ℕ) (u : MvPowerSeries (Fin n) R) :
    monomialOp α u = Finsupp.single α u := rfl

@[simp]
theorem monomialOp_zero (α : Fin n →₀ ℕ) : monomialOp α (0 : MvPowerSeries (Fin n) R) = 0 :=
  Finsupp.single_zero α

@[simp]
theorem monomialOp_add (α : Fin n →₀ ℕ) (u v : MvPowerSeries (Fin n) R) :
    monomialOp α (u + v) = monomialOp α u + monomialOp α v :=
  Finsupp.single_add α u v

@[simp]
theorem smul_monomialOp {S : Type*} [Semiring S] [Module S (MvPowerSeries (Fin n) R)]
    (c : S) (α : Fin n →₀ ℕ) (u : MvPowerSeries (Fin n) R) :
    c • monomialOp α u = monomialOp α (c • u) :=
  Finsupp.smul_single c α u

/-- Linear induction principle on `MvDiffOp n R` stated directly in terms of `monomialOp`. -/
theorem induction_on {P : MvDiffOp n R → Prop} (X : MvDiffOp n R) (h0 : P 0)
    (hadd : ∀ Y Z, P Y → P Z → P (Y + Z))
    (hmon : ∀ α u, P (monomialOp α u)) : P X :=
  Finsupp.induction_linear X h0 hadd hmon

/-- Additive homomorphism sending `u ↦ u ∂^α`. -/
def monomialOpAddHom (α : Fin n →₀ ℕ) : MvPowerSeries (Fin n) R →+ MvDiffOp n R :=
  Finsupp.singleAddHom α

@[simp]
theorem monomialOpAddHom_apply (α : Fin n →₀ ℕ) (u : MvPowerSeries (Fin n) R) :
    monomialOpAddHom α u = monomialOp α u := rfl

/-- The first-order partial differential operator `u ∂_i = u ∂^(e_i)`. -/
def pderivOp (i : Fin n) (u : MvPowerSeries (Fin n) R) : MvDiffOp n R :=
  monomialOp (Finsupp.single i 1) u

/-- Definitional unfolding of `MvDiffOp.pderivOp`. -/
theorem pderivOp_def (i : Fin n) (u : MvPowerSeries (Fin n) R) :
    pderivOp i u = monomialOp (Finsupp.single i 1) u := rfl

@[simp]
theorem pderivOp_zero (i : Fin n) : pderivOp i (0 : MvPowerSeries (Fin n) R) = 0 :=
  monomialOp_zero _

@[simp]
theorem pderivOp_add (i : Fin n) (u v : MvPowerSeries (Fin n) R) :
    pderivOp i (u + v) = pderivOp i u + pderivOp i v :=
  monomialOp_add _ u v

/-- Total differential order `|α| = ∑ i, α i` of a multi-index `α : Fin n →₀ ℕ`. -/
def multiOrder (α : Fin n →₀ ℕ) : ℕ :=
  α.sum fun _ m ↦ m

/-- Definitional unfolding of `MvDiffOp.multiOrder`. -/
theorem multiOrder_def (α : Fin n →₀ ℕ) : multiOrder α = α.sum fun _ m ↦ m := rfl

@[simp]
theorem multiOrder_zero : multiOrder (0 : Fin n →₀ ℕ) = 0 := by
  simp [multiOrder_def]

@[simp]
theorem multiOrder_single (i : Fin n) (m : ℕ) :
    multiOrder (Finsupp.single i m) = m := by
  simp [multiOrder_def]

@[simp]
theorem multiOrder_add (α β : Fin n →₀ ℕ) :
    multiOrder (α + β) = multiOrder α + multiOrder β :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Total differential order `multiOrder α` vanishes if and only if `α = 0`. -/
theorem multiOrder_eq_zero_iff {α : Fin n →₀ ℕ} :
    multiOrder α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hi
    have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr hi
    have hle : α i ≤ multiOrder α := by
      rw [multiOrder_def, Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  · rintro rfl; exact multiOrder_zero

/-- Total differential order `multiOrder α` equals `1` if and only if `α = Finsupp.single i 1`
for some coordinate `i : Fin n`. -/
theorem multiOrder_eq_one_iff {α : Fin n →₀ ℕ} :
    multiOrder α = 1 ↔ ∃ i : Fin n, α = Finsupp.single i 1 := by
  constructor
  · intro h
    have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at h
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    refine ⟨i, ?_⟩
    have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum : α i + ∑ j ∈ α.support.erase i, α j = 1 := by
      have h1 := Finset.add_sum_erase α.support (fun j ↦ α j) hi
      have h2 : ∑ j ∈ α.support, α j = 1 := by
        change multiOrder α = 1
        exact h
      exact h1.trans h2
    have hi_eq : α i = 1 := by omega
    have herase : ∑ j ∈ α.support.erase i, α j = 0 := by omega
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi_eq]
    · rw [Finsupp.single_eq_of_ne hj]
      by_cases hjm : j ∈ α.support
      · exact Nat.eq_zero_of_le_zero (herase ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hj, hjm⟩))
      · exact Finsupp.notMem_support_iff.mp hjm
  · rintro ⟨i, rfl⟩
    exact multiOrder_single i 1

variable (n R) in
/-- The `R`-submodule `Diff_{n, k}` of homogeneous differential operators of differential order
`k`, consisting of operators `X = ∑ u_α ∂^α` with `u_α = 0` whenever `|α| ≠ k`. -/
def diffOrderSubmodule (k : ℕ) :
    Submodule R (MvDiffOp n R) where
  carrier := {X | ∀ α ∈ X.support, multiOrder α = k}
  zero_mem' := by simp
  add_mem' {X} {Y} hX hY α hα := by
    rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
    · exact hX α h
    · exact hY α h
  smul_mem' _ {X} hX α hα := hX α (Finsupp.support_smul hα)

/-- Membership characterization of `MvDiffOp.diffOrderSubmodule`. -/
theorem mem_diffOrderSubmodule_iff {k : ℕ} {X : MvDiffOp n R} :
    X ∈ diffOrderSubmodule n R k ↔ ∀ α ∈ X.support, multiOrder α = k := Iff.rfl

/-- A monomial differential operator `monomialOp α u` belongs to `diffOrderSubmodule n R k`
whenever `multiOrder α = k`. -/
theorem monomialOp_mem_diffOrderSubmodule {α : Fin n →₀ ℕ} {k : ℕ} (hα : multiOrder α = k)
    (u : MvPowerSeries (Fin n) R) :
    monomialOp α u ∈ diffOrderSubmodule n R k := by
  intro β hβ
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hβ)]
  exact hα

variable (n R) in
/-- The `R`-submodule `Vect(n) = Diff_{n, 1}` of formal first-order differential operators
(vector fields) `∑_{i=1}^n u_i ∂_i`. -/
abbrev vectSubmodule : Submodule R (MvDiffOp n R) :=
  diffOrderSubmodule n R 1

@[simp]
theorem pderivOp_mem_vectSubmodule (i : Fin n) (u : MvPowerSeries (Fin n) R) :
    pderivOp i u ∈ vectSubmodule n R :=
  monomialOp_mem_diffOrderSubmodule (multiOrder_single i 1) u

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → MvDiffOp n R)
    (α : Fin n →₀ ℕ) :
    (∑ i ∈ s, f i) α = ∑ i ∈ s, f i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- Decomposition of first-order differential operators: `X ∈ Vect(n)` if and only if
`X = ∑ i : Fin n, X (single i 1) ∂_i`. -/
theorem eq_sum_pderivOp_of_mem_vectSubmodule {X : MvDiffOp n R}
    (hX : X ∈ vectSubmodule n R) :
    X = ∑ i : Fin n, pderivOp i (X (Finsupp.single i 1)) := by
  refine Finsupp.ext fun α ↦ ?_
  rw [finsupp_sum_apply]
  by_cases hα : multiOrder α = 1
  · obtain ⟨i₀, rfl⟩ := multiOrder_eq_one_iff.mp hα
    rw [Finset.sum_eq_single i₀]
    · simp [pderivOp_def, monomialOp_def]
    · intro j _ hj
      have hne : Finsupp.single i₀ (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦
        hj (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0) |>.mp h.symm)
      simp [pderivOp_def, monomialOp_def, Finsupp.single_eq_of_ne hne]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  · have hXα : X α = 0 := by
      by_contra h0
      exact hα (hX α (Finsupp.mem_support_iff.mpr h0))
    rw [hXα]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : α ≠ Finsupp.single i 1 := fun h ↦ by subst h; exact hα (multiOrder_single i 1)
    simp [pderivOp_def, monomialOp_def, Finsupp.single_eq_of_ne hne]

/-- An operator lies in `Vect(n)` if and only if it is of the form `∑_{i=1}^n u_i ∂_i`. -/
theorem mem_vectSubmodule_iff {X : MvDiffOp n R} :
    X ∈ vectSubmodule n R ↔ ∃ u : Fin n → MvPowerSeries (Fin n) R,
      X = ∑ i : Fin n, pderivOp i (u i) := by
  constructor
  · intro hX
    exact ⟨fun i ↦ X (Finsupp.single i 1), eq_sum_pderivOp_of_mem_vectSubmodule hX⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ pderivOp_mem_vectSubmodule i (u i)

end GeneratorsAndOrder

section Multiplications

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Composition `X ⋄ Y` of formal differential operators, bi-additively extending
`u ∂^α ⋄ v ∂^β = ∑_{γ ≤ α} (α.multiChoose γ) u ∂^γ(v) ∂^(α - γ + β)`. -/
def compAddHom : MvDiffOp n R →+ MvDiffOp n R →+ MvDiffOp n R :=
  Finsupp.liftAddHom fun α ↦
    { toFun := fun u ↦ Finsupp.liftAddHom fun β ↦
        { toFun := fun v ↦
            ∑ γ ∈ Finset.Iic α, monomialOp (α - γ + β) (multiChoose α γ • (u * iterPderiv γ v))
          map_zero' := by simp
          map_add' := fun v₁ v₂ ↦ by
            simp only [map_add, mul_add, smul_add, monomialOp_add, Finset.sum_add_distrib] }
      map_zero' := by ext β v : 2; simp
      map_add' := fun u₁ u₂ ↦ by ext β v : 2; simp [add_mul, smul_add, Finset.sum_add_distrib] }

/-- Multiplication on `MvDiffOp n R` given by formal differential operator composition `⋄`. -/
scoped instance instMul : Mul (MvDiffOp n R) where
  mul X Y := compAddHom X Y

/-- Multiplicative identity `1 = 1 ∂^0` on `MvDiffOp n R`. -/
scoped instance instOne : One (MvDiffOp n R) where
  one := monomialOp 0 1

/-- Definitional unfolding of `1 : MvDiffOp n R`. -/
theorem one_def : (1 : MvDiffOp n R) = monomialOp 0 1 := rfl

/-- Definitional unfolding of `(*)` on `MvDiffOp n R` in terms of `MvDiffOp.compAddHom`. -/
theorem mul_eq_compAddHom (X Y : MvDiffOp n R) : X * Y = compAddHom X Y := rfl

@[simp]
theorem monomialOp_mul_monomialOp (α β : Fin n →₀ ℕ) (u v : MvPowerSeries (Fin n) R) :
    monomialOp α u * monomialOp β v =
      ∑ γ ∈ Finset.Iic α, monomialOp (α - γ + β) (multiChoose α γ • (u * iterPderiv γ v)) := by
  change compAddHom (Finsupp.single α u) (Finsupp.single β v) = _
  simp [compAddHom]

private theorem zero_mul_op (X : MvDiffOp n R) : (0 : MvDiffOp n R) * X = 0 := by
  change compAddHom 0 X = 0; simp

private theorem mul_zero_op (X : MvDiffOp n R) : X * (0 : MvDiffOp n R) = 0 := by
  change compAddHom X 0 = 0; simp

private theorem add_mul_op (X Y Z : MvDiffOp n R) : (X + Y) * Z = X * Z + Y * Z := by
  change compAddHom (X + Y) Z = compAddHom X Z + compAddHom Y Z; simp

private theorem mul_add_op (X Y Z : MvDiffOp n R) : X * (Y + Z) = X * Y + X * Z := by
  change compAddHom X (Y + Z) = compAddHom X Y + compAddHom X Z; simp

private lemma multiChoose_vandermonde (α β σ : Fin n →₀ ℕ) :
    (∑ x ∈ (Finset.Iic α ×ˢ Finset.Iic β).filter (fun x ↦ x.1 + x.2 = σ),
        multiChoose α x.1 * multiChoose β x.2) =
      multiChoose (α + β) σ := by
  classical
  have hfilter :
      (Finset.Iic α ×ˢ Finset.Iic β).filter (fun x ↦ x.1 + x.2 = σ) =
        (Finset.antidiagonal σ).filter (fun x ↦ x.1 ≤ α ∧ x.2 ≤ β) := by
    ext ⟨γ, η⟩; simp [and_comm]
  have hsup :
      (∑ x ∈ (Finset.antidiagonal σ).filter (fun x ↦ x.1 ≤ α ∧ x.2 ≤ β),
          multiChoose α x.1 * multiChoose β x.2) =
        ∑ x ∈ Finset.antidiagonal σ, multiChoose α x.1 * multiChoose β x.2 := by
    refine Finset.sum_subset (Finset.filter_subset _ (Finset.antidiagonal σ)) fun x hx hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    have hnot' := hnot hx
    by_cases h1 : x.1 ≤ α
    · rw [multiChoose_eq_zero_of_not_le (hnot' h1), mul_zero]
    · rw [multiChoose_eq_zero_of_not_le h1, zero_mul]
  have hbij :
      (∑ x ∈ Finset.antidiagonal σ, multiChoose α x.1 * multiChoose β x.2) =
        ∏ i : Fin n, ∑ uv ∈ Finset.antidiagonal (σ i),
          (α i).choose uv.1 * (β i).choose uv.2 := by
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun x _ i _ ↦ (x.1 i, x.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx
      exact Finset.mem_pi.mpr fun i _ ↦
        Finset.mem_antidiagonal.mpr (by simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f i) hx)
    · intro x₁ _ x₂ _ h
      have h1 : ∀ i, (x₁.1 i, x₁.2 i) = (x₂.1 i, x₂.2 i) := fun i ↦
        congrFun (congrFun h i) (Finset.mem_univ i)
      exact Prod.ext (Finsupp.ext fun i ↦ (Prod.mk.inj (h1 i)).1)
        (Finsupp.ext fun i ↦ (Prod.mk.inj (h1 i)).2)
    · intro f hf
      let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (f i (Finset.mem_univ i)).1)
      let η : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (f i (Finset.mem_univ i)).2)
      refine ⟨(γ, η), Finset.mem_antidiagonal.mpr ?_, ?_⟩
      · ext i
        simpa [γ, η] using Finset.mem_antidiagonal.mp (Finset.mem_pi.mp hf i (Finset.mem_univ i))
      · ext i hi <;> simp [γ, η]
    · intro x _
      rw [multiChoose_def, multiChoose_def, ← Finset.prod_mul_distrib]
      exact (Finset.prod_attach _ _).symm
  rw [hfilter, hsup, hbij, multiChoose_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.add_apply, ← Nat.add_choose_eq]

private lemma multiChoose_trinomial {α γ δ : Fin n →₀ ℕ} (hγα : γ ≤ α) (hδγ : δ ≤ γ) :
    multiChoose α γ * multiChoose γ δ =
      multiChoose α δ * multiChoose (α - δ) (γ - δ) := by
  rw [multiChoose_def, multiChoose_def, multiChoose_def, multiChoose_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.tsub_apply, Finsupp.tsub_apply]
  have h1 := Nat.choose_mul_factorial_mul_factorial (hγα i)
  have h2 := Nat.choose_mul_factorial_mul_factorial (hδγ i)
  have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans (hδγ i) (hγα i))
  have hsub : γ i - δ i ≤ α i - δ i := Nat.sub_le_sub_right (hγα i) (δ i)
  have h4 := Nat.choose_mul_factorial_mul_factorial hsub
  have hsub_eq : (α i - δ i) - (γ i - δ i) = α i - γ i := by
    have := hγα i; have := hδγ i; omega
  rw [hsub_eq] at h4
  have hpos : 0 < (δ i).factorial * (γ i - δ i).factorial * (α i - γ i).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (α i).choose (γ i) * (γ i).choose (δ i) *
        ((δ i).factorial * (γ i - δ i).factorial * (α i - γ i).factorial)
      = (α i).choose (γ i) * ((γ i).choose (δ i) * (δ i).factorial * (γ i - δ i).factorial) *
          (α i - γ i).factorial := by ring
    _ = (α i).choose (γ i) * (γ i).factorial * (α i - γ i).factorial := by rw [h2]
    _ = (α i).factorial := h1
    _ = (α i).choose (δ i) * (δ i).factorial * (α i - δ i).factorial := h3.symm
    _ = (α i).choose (δ i) * (δ i).factorial *
          ((α i - δ i).choose (γ i - δ i) * (γ i - δ i).factorial * (α i - γ i).factorial) := by
          rw [h4]
    _ = (α i).choose (δ i) * (α i - δ i).choose (γ i - δ i) *
          ((δ i).factorial * (γ i - δ i).factorial * (α i - γ i).factorial) := by ring

private lemma monomialOp_finset_sum {ι : Type*} (α : Fin n →₀ ℕ) (s : Finset ι)
    (g : ι → MvPowerSeries (Fin n) R) :
    monomialOp α (∑ x ∈ s, g x) = ∑ x ∈ s, monomialOp α (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, monomialOp_add, ih, Finset.sum_insert ha]

/-- Associativity of composition `X ⋄ (Y ⋄ Z) = (X ⋄ Y) ⋄ Z` over any commutative ring `R`. -/
theorem comp_assoc (X Y Z : MvDiffOp n R) : X * (Y * Z) = X * Y * Z := by
  induction X using induction_on with
  | h0 => simp only [zero_mul_op]
  | hadd X₁ X₂ h₁ h₂ => rw [add_mul_op, add_mul_op, add_mul_op, h₁, h₂]
  | hmon α u =>
    induction Y using induction_on with
    | h0 => simp only [zero_mul_op, mul_zero_op]
    | hadd Y₁ Y₂ h₁ h₂ => rw [add_mul_op, mul_add_op, mul_add_op, add_mul_op, h₁, h₂]
    | hmon β v =>
      induction Z using induction_on with
      | h0 => simp only [mul_zero_op]
      | hadd Z₁ Z₂ h₁ h₂ => rw [mul_add_op, mul_add_op, mul_add_op, h₁, h₂]
      | hmon ξ w =>
        classical
        have hmul_sum_r : ∀ (S : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvDiffOp n R),
            monomialOp α u * ∑ x ∈ S, f x = ∑ x ∈ S, monomialOp α u * f x := by
          intro S f
          induction S using Finset.induction_on with
          | empty => exact mul_zero_op _
          | insert a S ha ih => rw [Finset.sum_insert ha, mul_add_op, ih, Finset.sum_insert ha]
        have hmul_sum_l : ∀ (S : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvDiffOp n R),
            (∑ x ∈ S, f x) * monomialOp ξ w = ∑ x ∈ S, f x * monomialOp ξ w := by
          intro S f
          induction S using Finset.induction_on with
          | empty => exact zero_mul_op _
          | insert a S ha ih => rw [Finset.sum_insert ha, add_mul_op, ih, Finset.sum_insert ha]
        rw [monomialOp_mul_monomialOp β ξ v w, hmul_sum_r, monomialOp_mul_monomialOp α β u v,
          hmul_sum_l]
        have hLHS :
            (∑ η ∈ Finset.Iic β,
                monomialOp α u *
                  monomialOp (β - η + ξ) (multiChoose β η • (v * iterPderiv η w))) =
              ∑ t ∈ (Finset.Iic α ×ˢ Finset.Iic (α + β)).filter
                  (fun t ↦ t.2 ≤ α - t.1 + β),
                monomialOp (α - t.1 + β - t.2 + ξ)
                  ((multiChoose α t.1 * multiChoose (α - t.1 + β) t.2) •
                    (u * iterPderiv t.1 v * iterPderiv t.2 w)) := by
          let Term : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin n →₀ ℕ) → MvDiffOp n R := fun x ↦
            monomialOp (α - x.2 + β - (x.1.2 - x.2 + x.1.1) + ξ)
              ((multiChoose α x.2 * multiChoose (α - x.2) (x.1.2 - x.2) * multiChoose β x.1.1) •
                (u * iterPderiv x.2 v * iterPderiv (x.1.2 - x.2 + x.1.1) w))
          let W := ((Finset.Iic β ×ˢ Finset.Iic α) ×ˢ Finset.Iic α).filter (fun x ↦ x.2 ≤ x.1.2)
          trans ∑ x ∈ W, Term x
          · have hsplit :
                ∑ x ∈ W, Term x =
                  ∑ η ∈ Finset.Iic β, ∑ γ ∈ Finset.Iic α, ∑ δ ∈ Finset.Iic γ,
                    Term ((η, γ), δ) := by
              rw [← Finset.sum_product']
              symm
              trans ∑ s ∈ (Finset.Iic β ×ˢ Finset.Iic α).sigma (fun p ↦ Finset.Iic p.2),
                Term (s.1, s.2)
              · rw [Finset.sum_sigma]
              · refine Finset.sum_bij (fun s _ ↦ (s.1, s.2)) ?_ ?_ ?_ ?_
                · intro s hs
                  simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Iic] at hs
                  simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
                  exact ⟨⟨hs.1, le_trans hs.2 hs.1.2⟩, hs.2⟩
                · intro s₁ _ s₂ _ h
                  rcases s₁ with ⟨⟨e₁, g₁⟩, d₁⟩; rcases s₂ with ⟨⟨e₂, g₂⟩, d₂⟩
                  have h1 := (Prod.mk.inj h).1
                  have h2 : d₁ = d₂ := (Prod.mk.inj h).2
                  have he : e₁ = e₂ := (Prod.mk.inj h1).1
                  have hg : g₁ = g₂ := (Prod.mk.inj h1).2
                  subst he; subst hg; subst h2; rfl
                · intro x hx
                  simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hx
                  exact ⟨⟨x.1, x.2⟩, Finset.mem_sigma.mpr
                    ⟨Finset.mem_product.mpr
                        ⟨Finset.mem_Iic.mpr hx.1.1.1, Finset.mem_Iic.mpr hx.1.1.2⟩,
                      Finset.mem_Iic.mpr hx.2⟩, rfl⟩
                · intro _ _; rfl
            rw [hsplit]
            refine Finset.sum_congr rfl fun η hη ↦ ?_
            have hη_le : η ≤ β := Finset.mem_Iic.mp hη
            rw [monomialOp_mul_monomialOp]
            refine Finset.sum_congr rfl fun γ hγ ↦ ?_
            have hγ_le : γ ≤ α := Finset.mem_Iic.mp hγ
            rw [map_nsmul, iterPderiv_mul, mul_smul_comm, smul_smul, Finset.mul_sum,
              Finset.smul_sum, monomialOp_finset_sum]
            refine Finset.sum_congr rfl fun δ hδ ↦ ?_
            have hδ_le : δ ≤ γ := Finset.mem_Iic.mp hδ
            have hidx : α - γ + (β - η + ξ) = α - δ + β - (γ - δ + η) + ξ := by
              ext i
              have h1 := hη_le i; have h2 := hγ_le i; have h3 := hδ_le i
              simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
            dsimp only [Term]
            rw [hidx, iterPderiv_iterPderiv, mul_smul_comm, smul_smul, ← mul_assoc u]
            congr 2
            have htri := multiChoose_trinomial hγ_le hδ_le
            calc
              multiChoose α γ * multiChoose β η * multiChoose γ δ
                = (multiChoose α γ * multiChoose γ δ) * multiChoose β η := by ring
              _ = multiChoose α δ * multiChoose (α - δ) (γ - δ) * multiChoose β η := by
                rw [htri]
          · let V := (Finset.Iic α ×ˢ Finset.Iic (α + β)).filter (fun t ↦ t.2 ≤ α - t.1 + β)
            let proj : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin n →₀ ℕ) →
                (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
              fun x ↦ (x.2, x.1.2 - x.2 + x.1.1)
            have hmaps : ∀ x ∈ W, proj x ∈ V := by
              intro x hx
              simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hx
              simp only [V, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
              have hle : x.1.2 - x.2 + x.1.1 ≤ α - x.2 + β :=
                add_le_add (tsub_le_tsub_right hx.1.1.2 x.2) hx.1.1.1
              exact ⟨⟨hx.1.2, le_trans hle (add_le_add tsub_le_self le_rfl)⟩, hle⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rcases p with ⟨δ, σ⟩
            dsimp only
            have hcongr :
                (∑ x ∈ W.filter (fun x ↦ proj x = (δ, σ)), Term x) =
                  ∑ x ∈ W.filter (fun x ↦ proj x = (δ, σ)),
                    monomialOp (α - δ + β - σ + ξ)
                      ((multiChoose α δ *
                          (multiChoose (α - δ) (x.1.2 - δ) * multiChoose β x.1.1)) •
                        (u * iterPderiv δ v * iterPderiv σ w)) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hp_eq : proj x = (δ, σ) := (Finset.mem_filter.mp hx).2
              have hδx : x.2 = δ := (Prod.mk.inj hp_eq).1
              have hσx : x.1.2 - x.2 + x.1.1 = σ := (Prod.mk.inj hp_eq).2
              dsimp only [Term]
              rw [hδx] at hσx ⊢
              rw [hσx, mul_assoc]
            rw [hcongr, ← monomialOp_finset_sum, ← Finset.sum_smul, ← Finset.mul_sum]
            congr 3
            rw [← multiChoose_vandermonde (α - δ) β σ]
            refine Finset.sum_bij
              (fun (x : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin n →₀ ℕ)) _ ↦ (x.1.2 - δ, x.1.1))
              ?_ ?_ ?_ ?_
            · intro x hx
              simp only [W, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
                Prod.mk.injEq] at hx
              obtain ⟨⟨⟨⟨hη, hγ⟩, _⟩, _⟩, rfl, rfl⟩ := hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
              exact ⟨⟨tsub_le_tsub_right hγ x.2, hη⟩, trivial⟩
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [W, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
                Prod.mk.injEq] at hx₁ hx₂
              obtain ⟨⟨_, hδ₁⟩, rfl, _⟩ := hx₁
              obtain ⟨⟨_, hδ₂⟩, hδ₂_eq, _⟩ := hx₂
              have h1 : x₁.1.2 - x₁.2 = x₂.1.2 - x₁.2 := (Prod.mk.inj heq).1
              have h2 : x₁.1.1 = x₂.1.1 := (Prod.mk.inj heq).2
              have hγ_eq : x₁.1.2 = x₂.1.2 := by
                rw [← tsub_add_cancel_of_le hδ₁, h1, ← hδ₂_eq, tsub_add_cancel_of_le hδ₂]
              exact Prod.ext (Prod.ext h2 hγ_eq) hδ₂_eq.symm
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hy
              obtain ⟨⟨hy1, hy2⟩, hysum⟩ := hy
              have hδ_le_α : δ ≤ α := (Finset.mem_Iic.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp hp).1).1)
              have hdy_le_α : δ + y.1 ≤ α := by
                intro i
                have h1 := hδ_le_α i; have h2 := hy1 i
                simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h2 ⊢; omega
              refine ⟨((y.2, δ + y.1), δ), ?_, ?_⟩
              · simp only [W, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
                  Prod.mk.injEq]
                exact ⟨⟨⟨⟨hy2, hdy_le_α⟩, hδ_le_α⟩, le_self_add⟩, trivial,
                  by rw [add_tsub_cancel_left, hysum]⟩
              · simp
            · intro _ _; rfl
        rw [hLHS]
        symm
        trans ∑ s ∈ (Finset.Iic α).sigma (fun δ ↦ Finset.Iic (α - δ + β)),
          monomialOp (α - s.1 + β - s.2 + ξ)
            ((multiChoose α s.1 * multiChoose (α - s.1 + β) s.2) •
              (u * iterPderiv s.1 v * iterPderiv s.2 w))
        · rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [monomialOp_mul_monomialOp]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp only
          rw [smul_mul_assoc, smul_smul, mul_comm (multiChoose (α - δ + β) σ)]
        · refine Finset.sum_bij (fun s _ ↦ (s.1, s.2)) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_sigma, Finset.mem_Iic] at hs
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
            exact ⟨⟨hs.1, le_trans hs.2 (add_le_add tsub_le_self le_rfl)⟩, hs.2⟩
          · intro s₁ _ s₂ _ h
            rcases s₁ with ⟨d₁, c₁⟩; rcases s₂ with ⟨d₂, c₂⟩
            have h1 := (Prod.mk.inj h).1; subst h1
            have h2 := (Prod.mk.inj h).2; subst h2
            rfl
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hp
            exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_Iic.mpr hp.1.1, Finset.mem_Iic.mpr hp.2⟩, rfl⟩
          · intro _ _; rfl

/-- Associative unital ring structure on `MvDiffOp n R` with multiplication given by differential
operator composition `⋄`. -/
scoped instance instRing : Ring (MvDiffOp n R) where
  left_distrib X Y Z := by exact mul_add_op X Y Z
  right_distrib X Y Z := by exact add_mul_op X Y Z
  zero_mul X := by exact zero_mul_op X
  mul_zero X := by exact mul_zero_op X
  mul_assoc X Y Z := (comp_assoc X Y Z).symm
  one_mul X := by
    induction X using induction_on with
    | h0 => exact mul_zero_op 1
    | hadd Y Z hY hZ => rw [mul_add_op, hY, hZ]
    | hmon β v =>
      have hIic0 : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by ext γ; simp
      rw [one_def, monomialOp_mul_monomialOp, hIic0, Finset.sum_singleton]; simp
  mul_one X := by
    induction X using induction_on with
    | h0 => exact zero_mul_op 1
    | hadd Y Z hY hZ => rw [add_mul_op, hY, hZ]
    | hmon α u =>
      rw [one_def, monomialOp_mul_monomialOp, Finset.sum_eq_single 0]
      · simp
      · intro γ _ hγ0; rw [iterPderiv_one hγ0, mul_zero, smul_zero, monomialOp_zero]
      · intro h0; exact absurd (Finset.mem_Iic.mpr (zero_le (a := α))) h0

private theorem smul_mul_assoc_op (c : R) (X Y : MvDiffOp n R) :
    (c • X) * Y = c • (X * Y) := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => rw [smul_add, add_mul, h₁, h₂, add_mul, smul_add]
  | hmon α u =>
    induction Y using induction_on with
    | h0 => simp
    | hadd Y₁ Y₂ h₁ h₂ => rw [mul_add, mul_add, smul_add, h₁, h₂]
    | hmon β v =>
      rw [smul_monomialOp, monomialOp_mul_monomialOp, monomialOp_mul_monomialOp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_monomialOp, smul_mul_assoc, smul_comm (multiChoose α γ)]

private theorem mul_smul_comm_op (c : R) (X Y : MvDiffOp n R) :
    X * (c • Y) = c • (X * Y) := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => rw [add_mul, add_mul, smul_add, h₁, h₂]
  | hmon α u =>
    induction Y using induction_on with
    | h0 => simp
    | hadd Y₁ Y₂ h₁ h₂ => rw [smul_add, mul_add, mul_add, smul_add, h₁, h₂]
    | hmon β v =>
      rw [smul_monomialOp, monomialOp_mul_monomialOp, monomialOp_mul_monomialOp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_monomialOp, LinearMap.map_smul, mul_smul_comm, smul_comm (multiChoose α γ)]

/-- `R`-algebra structure on `MvDiffOp n R` via scalar zero-order operators `c • 1`. -/
scoped instance instAlgebra : Algebra R (MvDiffOp n R) :=
  Algebra.ofModule (fun c X Y ↦ by exact smul_mul_assoc_op c X Y)
    (fun c X Y ↦ by exact mul_smul_comm_op c X Y)

/-- Scalar embedding `algebraMap R (MvDiffOp n R) c` equals the zero-order operator
`monomialOp 0 (C c)`. -/
theorem algebraMap_eq_monomialOp (c : R) :
    algebraMap R (MvDiffOp n R) c = monomialOp 0 (MvPowerSeries.C c) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_monomialOp, Algebra.smul_def, mul_one]
  rfl

/-- Underlying `R`-linear endomorphism of `X ∈ MvDiffOp n R` acting on `MvPowerSeries (Fin n) R`. -/
def actLinear (X : MvDiffOp n R) : Module.End R (MvPowerSeries (Fin n) R) where
  toFun f := X.sum fun α u ↦ u * iterPderiv α f
  map_add' f g := by simp [mul_add, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' c f := by
    dsimp
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [LinearMap.map_smul, mul_smul_comm]

@[simp]
theorem actLinear_zero : actLinear (0 : MvDiffOp n R) = 0 := by
  ext f m; simp [actLinear]

@[simp]
theorem actLinear_add (X Y : MvDiffOp n R) :
    actLinear (X + Y) = actLinear X + actLinear Y := by
  ext f m
  have hsum : (X + Y).sum (fun α u ↦ u * iterPderiv α f) =
      X.sum (fun α u ↦ u * iterPderiv α f) + Y.sum (fun α u ↦ u * iterPderiv α f) :=
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  exact congrArg (MvPowerSeries.coeff m) hsum

@[simp]
theorem actLinear_monomialOp (α : Fin n →₀ ℕ) (u f : MvPowerSeries (Fin n) R) :
    actLinear (monomialOp α u) f = u * iterPderiv α f := by
  change (Finsupp.single α u).sum (fun β v ↦ v * iterPderiv β f) = _; simp

private theorem actLinear_finset_sum {ι : Type*} (s : Finset ι) (g : ι → MvDiffOp n R) :
    actLinear (∑ i ∈ s, g i) = ∑ i ∈ s, actLinear (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact actLinear_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, actLinear_add, ih, Finset.sum_insert ha]

/-- The natural `R`-algebra homomorphism `MvDiffOp n R →ₐ[R] Module.End R (MvPowerSeries (Fin n) R)`
sending `u ∂^α` to the differential operator `f ↦ u * ∂^α(f)`. -/
def act : MvDiffOp n R →ₐ[R] Module.End R (MvPowerSeries (Fin n) R) where
  toFun := actLinear
  map_one' := by
    ext f m
    rw [one_def, actLinear_monomialOp, iterPderiv_zero_apply, one_mul, one_apply_eq_self]
  map_zero' := actLinear_zero
  map_add' := actLinear_add
  map_mul' X Y := by
    induction X using induction_on with
    | h0 => simp
    | hadd X₁ X₂ h₁ h₂ => rw [add_mul, actLinear_add, actLinear_add, add_mul, h₁, h₂]
    | hmon α u =>
      induction Y using induction_on with
      | h0 => simp
      | hadd Y₁ Y₂ h₁ h₂ => rw [mul_add, actLinear_add, actLinear_add, mul_add, h₁, h₂]
      | hmon β v =>
        ext f m
        rw [monomialOp_mul_monomialOp, actLinear_finset_sum, LinearMap.sum_apply,
          mul_apply_eq_comp, actLinear_monomialOp, actLinear_monomialOp, iterPderiv_mul,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [actLinear_monomialOp, iterPderiv_iterPderiv, mul_smul_comm, smul_mul_assoc, mul_assoc]
  commutes' c := by
    ext f m
    rw [algebraMap_eq_monomialOp, actLinear_monomialOp, iterPderiv_zero_apply,
      Module.algebraMap_end_apply, Algebra.smul_def]
    rfl

@[simp]
theorem act_monomialOp (α : Fin n →₀ ℕ) (u f : MvPowerSeries (Fin n) R) :
    act (monomialOp α u) f = u * iterPderiv α f :=
  actLinear_monomialOp α u f

@[simp]
theorem act_pderivOp (i : Fin n) (u f : MvPowerSeries (Fin n) R) :
    act (pderivOp i u) f = u * MvPowerSeries.pderiv i f := by
  simp [pderivOp_def]

/-- Over an additively torsion-free commutative ring `R` (such as any `ℚ`-algebra or `ℂ`),
`MvDiffOp.act` embeds `MvDiffOp n R` faithfully into endomorphisms of `MvPowerSeries (Fin n) R`. -/
theorem act_injective [IsAddTorsionFree R] :
    Function.Injective (act : MvDiffOp n R →ₐ[R] Module.End R (MvPowerSeries (Fin n) R)) := by
  intro X Y hXY
  rw [← sub_eq_zero]
  set D := X - Y
  have hD : ∀ f : MvPowerSeries (Fin n) R, act D f = 0 := fun f ↦ by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact DFunLike.congr_fun hXY f
  by_contra hne
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ :=
    Finset.exists_min_image D.support multiOrder (Finsupp.support_nonempty_iff.mpr hne)
  have hex_μ : ∃ μ : Fin n →₀ ℕ, MvPowerSeries.coeff μ (D α₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact Finsupp.mem_support_iff.mp hα₀_mem (MvPowerSeries.ext hall)
  obtain ⟨μ, hμ⟩ := hex_μ
  have heval : MvPowerSeries.coeff μ (act D (MvPowerSeries.monomial α₀ 1)) = 0 := by
    rw [hD, map_zero]
  have hcalc : MvPowerSeries.coeff μ (act D (MvPowerSeries.monomial α₀ 1)) =
      multiFactorial α₀ • MvPowerSeries.coeff μ (D α₀) := by
    change MvPowerSeries.coeff μ
        (D.sum fun α u ↦ u * iterPderiv α (MvPowerSeries.monomial α₀ 1)) = _
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single α₀]
    · rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_monomial, tsub_self]
      have hp : (α₀.prod fun j k ↦ (α₀ j).choose k) = 1 :=
        Finset.prod_eq_one fun j _ ↦ Nat.choose_self (α₀ j)
      have hmon1 : MvPowerSeries.monomial (0 : Fin n →₀ ℕ)
          (((α₀.prod fun j k ↦ (α₀ j).choose k : ℕ) : R) * 1) = 1 := by
        rw [hp, Nat.cast_one, one_mul, MvPowerSeries.monomial_zero_eq_C_apply, map_one]
      rw [hmon1, mul_smul_comm, mul_one, map_nsmul]
    · intro α hα hne_α
      by_cases hle : α ≤ α₀
      · have hlt_order : multiOrder α < multiOrder α₀ := by
          obtain ⟨j, hj_ne⟩ : ∃ j, α j ≠ α₀ j := by
            by_contra hall; push Not at hall; exact hne_α (Finsupp.ext hall)
          have hj_lt : α j < α₀ j := lt_of_le_of_ne (hle j) hj_ne
          have hj_mem : j ∈ α₀.support := Finsupp.mem_support_iff.mpr (by omega)
          have hsub_supp : α.support ⊆ α₀.support := fun k hk ↦ by
            have hk_ne : α k ≠ 0 := Finsupp.mem_support_iff.mp hk
            have hk_le : α k ≤ α₀ k := hle k
            exact Finsupp.mem_support_iff.mpr (by omega)
          rw [multiOrder_def, multiOrder_def, Finsupp.sum_of_support_subset α hsub_supp _
            (fun _ _ ↦ rfl), Finsupp.sum]
          exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨j, hj_mem, hj_lt⟩
        exact absurd (hα₀_min α hα) (not_le_of_gt hlt_order)
      · rw [iterPderiv_def, LinearMap.smul_apply, MvPowerSeries.hasseDeriv_monomial,
          prod_choose_eq_zero_of_not_le hle]; simp
    · intro hnot; exact absurd hα₀_mem hnot
  rw [hcalc] at heval
  exact hμ ((nsmul_eq_zero_iff_right (multiFactorial_pos α₀).ne').mp heval)

/-! ### White (`∘`) and black (`•`) multiplications -/

/-- White multiplication `X ∘ Y` (`MvDiffOp.white`) on formal differential operators, extending
`u ∂^α ∘ v ∂^β = u ∂^α(v) ∂^β` `R`-bilinearly. -/
def white : MvDiffOp n R →ₗ[R] MvDiffOp n R →ₗ[R] MvDiffOp n R :=
  Finsupp.lsum R fun α ↦
    { toFun := fun u ↦
        Finsupp.lsum R fun β ↦
          { toFun := fun v ↦ monomialOp β (u * iterPderiv α v)
            map_add' := fun v₁ v₂ ↦ by simp [map_add, mul_add]
            map_smul' := fun c v ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by
        refine LinearMap.ext fun Y ↦ ?_
        induction Y using induction_on with
        | h0 => simp
        | hadd Y₁ Y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | hmon β v => simp [monomialOp_def, add_mul]
      map_smul' := fun c u ↦ by
        refine LinearMap.ext fun Y ↦ ?_
        induction Y using induction_on with
        | h0 => simp
        | hadd Y₁ Y₂ h₁ h₂ => rw [map_add, LinearMap.smul_apply, map_add, smul_add,
            ← LinearMap.smul_apply, ← LinearMap.smul_apply, h₁, h₂]
        | hmon β v => simp [monomialOp_def] }

@[simp]
theorem white_monomialOp (α β : Fin n →₀ ℕ) (u v : MvPowerSeries (Fin n) R) :
    white (monomialOp α u) (monomialOp β v) = monomialOp β (u * iterPderiv α v) := by
  simp [white, monomialOp_def]

@[simp]
theorem one_white (Y : MvDiffOp n R) : white 1 Y = Y := by
  induction Y using induction_on with
  | h0 => simp
  | hadd Y₁ Y₂ h₁ h₂ => rw [map_add, h₁, h₂]
  | hmon β v => rw [one_def, white_monomialOp, iterPderiv_zero_apply, one_mul]

/-- Black multiplication `X • Y` (`MvDiffOp.black`) on formal differential operators, extending
`u ∂^α • v ∂^β = (u * v) ∂^(α + β)` `R`-bilinearly. -/
def black : MvDiffOp n R →ₗ[R] MvDiffOp n R →ₗ[R] MvDiffOp n R :=
  Finsupp.lsum R fun α ↦
    { toFun := fun u ↦
        Finsupp.lsum R fun β ↦
          { toFun := fun v ↦ monomialOp (α + β) (u * v)
            map_add' := fun v₁ v₂ ↦ by simp [mul_add]
            map_smul' := fun c v ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by
        refine LinearMap.ext fun Y ↦ ?_
        induction Y using induction_on with
        | h0 => simp
        | hadd Y₁ Y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | hmon β v => simp [monomialOp_def, add_mul]
      map_smul' := fun c u ↦ by
        refine LinearMap.ext fun Y ↦ ?_
        induction Y using induction_on with
        | h0 => simp
        | hadd Y₁ Y₂ h₁ h₂ => rw [map_add, LinearMap.smul_apply, map_add, smul_add,
            ← LinearMap.smul_apply, ← LinearMap.smul_apply, h₁, h₂]
        | hmon β v => simp [monomialOp_def] }

@[simp]
theorem black_monomialOp (α β : Fin n →₀ ℕ) (u v : MvPowerSeries (Fin n) R) :
    black (monomialOp α u) (monomialOp β v) = monomialOp (α + β) (u * v) := by
  simp [black, monomialOp_def]

@[simp]
theorem one_black (X : MvDiffOp n R) : black 1 X = X := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => rw [map_add, h₁, h₂]
  | hmon β v => rw [one_def, black_monomialOp, zero_add, one_mul]

@[simp]
theorem black_one (X : MvDiffOp n R) : black X 1 = X := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => rw [LinearMap.map_add₂, h₁, h₂]
  | hmon α u => rw [one_def, black_monomialOp, add_zero, mul_one]

/-- Associativity of black multiplication `X • (Y • Z) = (X • Y) • Z` on `MvDiffOp n R`. -/
theorem black_assoc (X Y Z : MvDiffOp n R) :
    black X (black Y Z) = black (black X Y) Z := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => simp [h₁, h₂]
  | hmon α u =>
    induction Y using induction_on with
    | h0 => simp
    | hadd Y₁ Y₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | hmon β v =>
      induction Z using induction_on with
      | h0 => simp
      | hadd Z₁ Z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | hmon γ w => simp [add_assoc, mul_assoc]

/-- Commutativity of black multiplication `X • Y = Y • X` on `MvDiffOp n R`. -/
theorem black_comm (X Y : MvDiffOp n R) : black X Y = black Y X := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hmon α u =>
    induction Y using induction_on with
    | h0 => simp
    | hadd Y₁ Y₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | hmon β v => simp [add_comm, mul_comm]

/-! ### Associator, Leibniz, and left-representation identities -/

/-- The white associator `(X, Y, Z)^∘ = X ∘ (Y ∘ Z) - (X ∘ Y) ∘ Z` on `MvDiffOp n R`. -/
def whiteAssoc (X Y Z : MvDiffOp n R) : MvDiffOp n R :=
  white X (white Y Z) - white (white X Y) Z

/-- Definitional unfolding of `MvDiffOp.whiteAssoc`. -/
theorem whiteAssoc_def (X Y Z : MvDiffOp n R) :
    whiteAssoc X Y Z = white X (white Y Z) - white (white X Y) Z := rfl

/-- White-associator formula `(X, Y, Z)^∘ = (X • Y) ∘ Z` for `X ∈ vectSubmodule n R` and arbitrary
`Y, Z ∈ MvDiffOp n R`. -/
theorem whiteAssoc_eq_black_white {X : MvDiffOp n R} (hX : X ∈ vectSubmodule n R)
    (Y Z : MvDiffOp n R) :
    whiteAssoc X Y Z = white (black X Y) Z := by
  rw [eq_sum_pderivOp_of_mem_vectSubmodule hX, whiteAssoc_def]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set u := X (Finsupp.single i 1)
  induction Y using induction_on with
  | h0 => simp
  | hadd Y₁ Y₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [← h₁, ← h₂]; abel
  | hmon α v =>
    induction Z using induction_on with
    | h0 => simp
    | hadd Z₁ Z₂ h₁ h₂ =>
      simp only [map_add]
      rw [← h₁, ← h₂]; abel
    | hmon β w =>
      rw [pderivOp_def, white_monomialOp, white_monomialOp, white_monomialOp, white_monomialOp,
        black_monomialOp, white_monomialOp, iterPderiv_single_one_apply,
        iterPderiv_single_one_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        ← iterPderiv_single_one_apply, iterPderiv_iterPderiv]
      rw [monomialOp_def, monomialOp_def, monomialOp_def, ← Finsupp.single_sub]
      congr 1; ring

/-- Leibniz rule `X ∘ (Y • Z) = (X ∘ Y) • Z + Y • (X ∘ Z)` for `X ∈ vectSubmodule n R` and
`Y, Z ∈ MvDiffOp n R`. -/
theorem white_black_leibniz {X : MvDiffOp n R} (hX : X ∈ vectSubmodule n R)
    (Y Z : MvDiffOp n R) :
    white X (black Y Z) = black (white X Y) Z + black Y (white X Z) := by
  rw [eq_sum_pderivOp_of_mem_vectSubmodule hX]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set u := X (Finsupp.single i 1)
  induction Y using induction_on with
  | h0 => simp
  | hadd Y₁ Y₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [h₁, h₂]; abel
  | hmon α v =>
    induction Z using induction_on with
    | h0 => simp
    | hadd Z₁ Z₂ h₁ h₂ =>
      simp only [map_add]
      rw [h₁, h₂]; abel
    | hmon β w =>
      rw [pderivOp_def, black_monomialOp, white_monomialOp, white_monomialOp, black_monomialOp,
        white_monomialOp, black_monomialOp, iterPderiv_single_one_apply,
        iterPderiv_single_one_apply, iterPderiv_single_one_apply, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, ← monomialOp_add]
      congr 1; ring

/-- Left-symmetry of the white associator `(X, Y, Z)^∘ = (Y, X, Z)^∘` for first-order operators
`X, Y ∈ vectSubmodule n R` and any `Z ∈ MvDiffOp n R`. -/
theorem whiteAssoc_comm_of_mem_vect {X Y : MvDiffOp n R}
    (hX : X ∈ vectSubmodule n R) (hY : Y ∈ vectSubmodule n R) (Z : MvDiffOp n R) :
    whiteAssoc X Y Z = whiteAssoc Y X Z := by
  rw [whiteAssoc_eq_black_white hX, whiteAssoc_eq_black_white hY, black_comm]

/-- Decomposition `X ⋄ Y = X ∘ Y + X • Y` for any first-order differential operator
`X ∈ vectSubmodule n R` and any `Y ∈ MvDiffOp n R`. -/
theorem comp_eq_white_add_black {X : MvDiffOp n R} (hX : X ∈ vectSubmodule n R)
    (Y : MvDiffOp n R) :
    X * Y = white X Y + black X Y := by
  rw [eq_sum_pderivOp_of_mem_vectSubmodule hX, Finset.sum_mul]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set u := X (Finsupp.single i 1)
  induction Y using induction_on with
  | h0 => simp
  | hadd Y₁ Y₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, add_add_add_comm]
  | hmon β v =>
    classical
    have hIic : Finset.Iic (Finsupp.single i 1) = {0, Finsupp.single i 1} := by
      ext γ
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hγ
        by_cases h0 : γ i = 0
        · left
          ext j
          by_cases hj : j = i
          · subst hj; simpa using h0
          · exact le_antisymm (by simpa [Finsupp.single_eq_of_ne hj] using hγ j) (Nat.zero_le _)
        · right
          have h1 : γ i = 1 := by have := hγ i; simp only [Finsupp.single_eq_same] at this; omega
          ext j
          by_cases hj : j = i
          · subst hj; simpa using h1
          · simpa [Finsupp.single_eq_of_ne hj] using
              le_antisymm (by simpa [Finsupp.single_eq_of_ne hj] using hγ j) (Nat.zero_le _)
      · rintro (rfl | rfl)
        · exact zero_le (a := Finsupp.single i 1)
        · exact le_rfl
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h; simp at this
    rw [pderivOp_def, monomialOp_mul_monomialOp, hIic, Finset.sum_pair hne,
      white_monomialOp, black_monomialOp, multiChoose_zero_right, multiChoose_self,
      one_smul, one_smul, tsub_zero, tsub_self, zero_add, iterPderiv_zero_apply, add_comm]

/-- Left-representation identity `X ∘ (Y ∘ Z) = (X ⋄ Y) ∘ Z` for `X ∈ vectSubmodule n R` and
`Y, Z ∈ MvDiffOp n R`. -/
theorem white_white_eq_comp_white {X : MvDiffOp n R} (hX : X ∈ vectSubmodule n R)
    (Y Z : MvDiffOp n R) :
    white X (white Y Z) = white (X * Y) Z := by
  have h := whiteAssoc_eq_black_white hX Y Z
  rw [whiteAssoc_def, sub_eq_iff_eq_add] at h
  rw [h, add_comm, ← LinearMap.map_add₂, ← comp_eq_white_add_black hX Y]

/-- White multiplication preserves the submodule `vectSubmodule n R` of first-order vector fields:
if `Y ∈ vectSubmodule n R`, then `X ∘ Y ∈ vectSubmodule n R` for every `X ∈ MvDiffOp n R`. -/
theorem white_mem_vectSubmodule (X : MvDiffOp n R) {Y : MvDiffOp n R}
    (hY : Y ∈ vectSubmodule n R) :
    white X Y ∈ vectSubmodule n R := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ => rw [LinearMap.map_add₂]; exact Submodule.add_mem _ h₁ h₂
  | hmon α u =>
    rw [eq_sum_pderivOp_of_mem_vectSubmodule hY, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [pderivOp_def, white_monomialOp]
    exact pderivOp_mem_vectSubmodule i _

end Multiplications

end MvDiffOp

/-! ### Commutative algebra `BlackMvDiffOp` for black multiplication -/

namespace BlackMvDiffOp

section Instances

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Additive abelian group structure on `BlackMvDiffOp n R` inherited from `MvDiffOp n R`. -/
instance instAddCommGroup : AddCommGroup (BlackMvDiffOp n R) :=
  inferInstanceAs (AddCommGroup (MvDiffOp n R))

/-- Scalar multiplication on `BlackMvDiffOp n R` inherited from `MvDiffOp n R`. -/
instance instModule {S : Type*} [Semiring S] [Module S (MvDiffOp n R)] :
    Module S (BlackMvDiffOp n R) :=
  inferInstanceAs (Module S (MvDiffOp n R))

/-- Scalar-tower compatibility on `BlackMvDiffOp n R` inherited from `MvDiffOp n R`. -/
instance instIsScalarTower {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] [SMul S₁ S₂]
    [Module S₁ (MvDiffOp n R)] [Module S₂ (MvDiffOp n R)]
    [IsScalarTower S₁ S₂ (MvDiffOp n R)] :
    IsScalarTower S₁ S₂ (BlackMvDiffOp n R) :=
  inferInstanceAs (IsScalarTower S₁ S₂ (MvDiffOp n R))

/-- Commuting-scalar compatibility on `BlackMvDiffOp n R` inherited from `MvDiffOp n R`. -/
instance instSMulCommClass {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂]
    [Module S₁ (MvDiffOp n R)] [Module S₂ (MvDiffOp n R)]
    [SMulCommClass S₁ S₂ (MvDiffOp n R)] :
    SMulCommClass S₁ S₂ (BlackMvDiffOp n R) :=
  inferInstanceAs (SMulCommClass S₁ S₂ (MvDiffOp n R))

end Instances

end BlackMvDiffOp

namespace MvDiffOp

section BlackEquiv

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Canonical `R`-linear equivalence from `MvDiffOp n R` to `BlackMvDiffOp n R`. -/
def toBlack : MvDiffOp n R ≃ₗ[R] BlackMvDiffOp n R where
  toFun X := X
  invFun X := X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end BlackEquiv

end MvDiffOp

namespace BlackMvDiffOp

section Algebra

open scoped MvDiffOp

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Canonical `R`-linear equivalence from `BlackMvDiffOp n R` back to `MvDiffOp n R`. -/
def ofBlack : BlackMvDiffOp n R ≃ₗ[R] MvDiffOp n R :=
  MvDiffOp.toBlack.symm

@[simp]
theorem ofBlack_toBlack (X : MvDiffOp n R) : ofBlack (MvDiffOp.toBlack X) = X := rfl

@[simp]
theorem toBlack_ofBlack (X : BlackMvDiffOp n R) : MvDiffOp.toBlack (ofBlack X) = X := rfl

/-- Scalar compatibility of `BlackMvDiffOp.ofBlack`. -/
theorem ofBlack_smul {S : Type*} [Semiring S] [Module S (MvDiffOp n R)]
    (c : S) (X : BlackMvDiffOp n R) :
    ofBlack (c • X) = c • ofBlack X := rfl

/-- Scalar compatibility of `MvDiffOp.toBlack`. -/
theorem toBlack_smul {S : Type*} [Semiring S] [Module S (MvDiffOp n R)]
    (c : S) (X : MvDiffOp n R) :
    MvDiffOp.toBlack (c • X) = c • MvDiffOp.toBlack X := rfl

/-- Multiplicative identity on `BlackMvDiffOp n R`. -/
instance instOne : One (BlackMvDiffOp n R) where
  one := MvDiffOp.toBlack 1

/-- Multiplication on `BlackMvDiffOp n R` given by `MvDiffOp.black`. -/
instance instMul : Mul (BlackMvDiffOp n R) where
  mul X Y := MvDiffOp.toBlack (MvDiffOp.black (ofBlack X) (ofBlack Y))

@[simp]
theorem ofBlack_one : ofBlack (1 : BlackMvDiffOp n R) = 1 := rfl

@[simp]
theorem toBlack_one : MvDiffOp.toBlack (1 : MvDiffOp n R) = 1 := rfl

@[simp]
theorem ofBlack_mul (X Y : BlackMvDiffOp n R) :
    ofBlack (X * Y) = MvDiffOp.black (ofBlack X) (ofBlack Y) := rfl

@[simp]
theorem toBlack_black (X Y : MvDiffOp n R) :
    MvDiffOp.toBlack (MvDiffOp.black X Y) = MvDiffOp.toBlack X * MvDiffOp.toBlack Y := rfl

/-- Commutative ring structure on `BlackMvDiffOp n R` induced by black multiplication `•`. -/
instance instCommRing : CommRing (BlackMvDiffOp n R) where
  left_distrib X Y Z := ofBlack.injective (by simp [map_add])
  right_distrib X Y Z := ofBlack.injective (by simp)
  zero_mul X := ofBlack.injective (by simp)
  mul_zero X := ofBlack.injective (by simp)
  mul_assoc X Y Z := ofBlack.injective (by simp [MvDiffOp.black_assoc])
  mul_comm X Y := ofBlack.injective (by simp [MvDiffOp.black_comm])
  one_mul X := ofBlack.injective (by simp)
  mul_one X := ofBlack.injective (by simp)

/-- `S`-algebra structure on `BlackMvDiffOp n R` for any commutative ring `S` over which `R` is an
`S`-algebra (in particular `Algebra R (BlackMvDiffOp n R)` and `Algebra ℚ (BlackMvDiffOp n R)`). -/
instance instAlgebra {S : Type*} [CommRing S] [Algebra S R] :
    Algebra S (BlackMvDiffOp n R) :=
  Algebra.ofModule
    (fun c X Y ↦ ofBlack.injective <| by
      rw [ofBlack_mul, ofBlack_smul, ofBlack_smul, ofBlack_mul,
        ← algebraMap_smul R c (ofBlack X), ← algebraMap_smul R c (MvDiffOp.black _ _),
        LinearMap.map_smul₂])
    (fun c X Y ↦ ofBlack.injective <| by
      rw [ofBlack_mul, ofBlack_smul, ofBlack_smul, ofBlack_mul,
        ← algebraMap_smul R c (ofBlack Y), ← algebraMap_smul R c (MvDiffOp.black _ _),
        LinearMap.map_smul])

@[simp]
theorem ofBlack_algebraMap {S : Type*} [CommRing S] [Algebra S R] (c : S) :
    ofBlack (algebraMap S (BlackMvDiffOp n R) c) =
      MvDiffOp.monomialOp 0 (MvPowerSeries.C (algebraMap S R c)) := by
  rw [Algebra.algebraMap_eq_smul_one, ofBlack_smul, ofBlack_one, MvDiffOp.one_def,
    ← algebraMap_smul R c, MvDiffOp.smul_monomialOp, Algebra.smul_def, mul_one]
  rfl

@[simp]
theorem ofBlack_pow_monomialOp (α : Fin n →₀ ℕ) (u : MvPowerSeries (Fin n) R) (k : ℕ) :
    ofBlack ((MvDiffOp.toBlack (MvDiffOp.monomialOp α u)) ^ k) =
      MvDiffOp.monomialOp (k • α) (u ^ k) := by
  induction k with
  | zero => simp [MvDiffOp.one_def]
  | succ k ih =>
    rw [pow_succ, ofBlack_mul, ih, ofBlack_toBlack, MvDiffOp.black_monomialOp,
      succ_nsmul, pow_succ]

end Algebra

end BlackMvDiffOp

namespace MvDiffOp

section BlackProdLeibniz

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Left-associated `m`-th white power `L^{∘ m}`, with `L^{∘ 0} = 0`, `L^{∘ 1} = L`, and
`L^{∘ (k + 2)} = L^{∘ (k + 1)} ∘ L`. -/
def whitePow (L : MvDiffOp n R) : ℕ → MvDiffOp n R
  | 0 => 0
  | 1 => L
  | k + 2 => white (whitePow L (k + 1)) L

@[simp]
theorem whitePow_zero (L : MvDiffOp n R) : whitePow L 0 = 0 := rfl

@[simp]
theorem whitePow_one (L : MvDiffOp n R) : whitePow L 1 = L := rfl

@[simp]
theorem whitePow_succ_succ (L : MvDiffOp n R) (k : ℕ) :
    whitePow L (k + 2) = white (whitePow L (k + 1)) L := rfl

/-- Second white power `L^{∘ 2} = L ∘ L`. -/
theorem whitePow_two (L : MvDiffOp n R) : whitePow L 2 = white L L := rfl

/-- Finite-product Leibniz rule for white multiplication over black products: for any first-order
operator `X ∈ vectSubmodule n R` and finite family `f : ι → MvDiffOp n R`,
`toBlack (X ∘ ∏^•_{a ∈ s} f a) = ∑_{a ∈ s} toBlack (X ∘ f a) * ∏_{b ∈ s \ {a}} toBlack (f b)`. -/
theorem white_finset_prod_black {ι : Type*} [DecidableEq ι] {X : MvDiffOp n R}
    (hX : X ∈ vectSubmodule n R) (s : Finset ι) (f : ι → MvDiffOp n R) :
    toBlack (white X (BlackMvDiffOp.ofBlack (∏ a ∈ s, toBlack (f a)))) =
      ∑ a ∈ s, toBlack (white X (f a)) * ∏ b ∈ s.erase a, toBlack (f b) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, BlackMvDiffOp.ofBlack_one, eq_sum_pderivOp_of_mem_vectSubmodule hX,
      map_sum, LinearMap.sum_apply, Finset.sum_empty]
    have h0 : ∑ i : Fin n, white (pderivOp i (X (Finsupp.single i 1))) 1 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
      rw [pderivOp_def, one_def, white_monomialOp, iterPderiv_one hne, mul_zero, monomialOp_zero]
    rw [h0, map_zero]
  | insert a₀ s ha₀ ih =>
    rw [Finset.prod_insert ha₀, BlackMvDiffOp.ofBlack_mul, BlackMvDiffOp.ofBlack_toBlack,
      white_black_leibniz hX, map_add, BlackMvDiffOp.toBlack_black, BlackMvDiffOp.toBlack_black,
      BlackMvDiffOp.toBlack_ofBlack, ih, Finset.mul_sum, Finset.sum_insert ha₀,
      Finset.erase_insert ha₀]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a₀ ≠ a := fun h ↦ ha₀ (h ▸ ha)
    have hnot : a₀ ∉ s.erase a := fun h ↦ ha₀ (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot]
    ring

end BlackProdLeibniz

end MvDiffOp

end Papers.arxiv_1602_03728

end
