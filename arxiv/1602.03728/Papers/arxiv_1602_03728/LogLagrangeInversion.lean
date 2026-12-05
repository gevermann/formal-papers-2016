module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_1602_03728.BellVectorFieldPowers
public import Papers.arxiv_1602_03728.CompositionalInverse

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Logarithmic Form of the Lagrange Inversion Formula

This module formalizes Theorem 1 (Section 1, lines 55–57, proved in Section 5,
line 301) and the rooted-tree benchmark example $f(x) = x e^{-x}$ (Section 5, lines 303–309) of
A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion formula"* (`arXiv:1602.03728v1`):

1. **Univariate formal power series bridge** (`MvDiffOp.toMvSeries`, `MvDiffOp.lagrangeVect`,
   `MvDiffOp.evalExpZero`): canonical `R`-algebra isomorphism $R\llbracket X \rrbracket \simeq_R
   \mathrm{MvPowerSeries}\,(\mathrm{Fin}\,1)\,R$, lifting the univariate operator
   $D_f = \frac{1}{f'(X)} \frac{d}{dX}$ to a first-order vector field
   $\mathcal{L}_f \in \mathrm{Vect}(1)$, together with the multiplicative `R`-algebra evaluation
   homomorphism $\mathrm{evalExpZero} : \mathrm{BlackMvDiffOp}\,1\,R \to_{\mathrm{Alg}} R$ sending
   $u \partial^k \mapsto u(0) = \left.(u \partial^k)(e^X)\right|_{X=0}$.
2. **Logarithmic form of Lagrange inversion** (`MvDiffOp.substInvOfIsUnit_eq_logOf`,
   `MvDiffOp.FormalCompGroup.series_inv_eq_logOf`, `MvDiffOp.substInv_complex_eq_logOf`,
   Theorem 1): for any commutative $\mathbb{Q}$-algebra $R$ (in particular $R =
   \mathbb{C}$) and any $f \in R\llbracket X \rrbracket$ with $f(0) = 0$ and invertible linear
   coefficient $f'(0) \in R^\times$,
   $$f^{\langle -1 \rangle}(X) = \ln \sum_{m \ge 0}
     \left.\left(\frac{1}{f'(X)} \frac{d}{dX}\right)^m (e^X)\right|_{X=0} \frac{X^m}{m!}.$$
3. **Cayley rooted-tree example** $f(X) = X e^{-X}$ (lines 303–309):
   - $f^{\langle -1 \rangle}(X) = T_{\mathrm{tree}, R}(X) = \sum_{m \ge 1} m^{m-1} \frac{X^m}{m!}$
     (`MvDiffOp.substInv_treeParam_eq_rootedTreeSeries`,
     `MvDiffOp.coeff_substInv_treeParam_of_pos`);
   - $f'(X) = e^{-X} (1 - X)$ and $\frac{1}{f'(X)} = \frac{e^X}{1 - X}$
     (`MvDiffOp.derivative_treeParam_eq`, `MvDiffOp.invDeriv_treeParam_eq`);
   - $\left.\left(\frac{e^X}{1 - X} \frac{d}{dX}\right)^m (e^X)\right|_{X=0} = (m + 1)^{m - 1}$
     for every $m \in \mathbb{N}$, including $m = 0$ where $(0 + 1)^{-1} = 1$ in $\mathbb{Q}$
     (`MvDiffOp.constantCoeff_iterate_treeParam_exp_eq`);
   - $f^{\langle -1 \rangle}(X) = \ln \sum_{m \ge 0} (m + 1)^{m - 1} \frac{X^m}{m!}$
     (`MvDiffOp.substInv_treeParam_eq_logOf`, `MvDiffOp.substInv_treeParam_complex_eq_logOf`).

## Main declarations

- `MvDiffOp.toMvSeries`, `MvDiffOp.lagrangeVect`, `MvDiffOp.evalExpZero`,
  `MvDiffOp.evalExpZero_toBlack_eq_constantCoeff_act_exp`: univariate differential-operator bridge
  and black-algebra evaluation at $e^X|_{X=0}$.
- `MvDiffOp.map_logOf_of_constantCoeff_eq_one`: compatibility of `PowerSeries.logOf` with ring
  homomorphisms between commutative $\mathbb{Q}$-algebras on series with constant term $1$.
- `MvDiffOp.substInvOfIsUnit_eq_logOf`, `MvDiffOp.substInvOfIsUnit_eq_logOf_act_lagrangeVect`,
  `MvDiffOp.FormalCompGroup.series_inv_eq_logOf`, `MvDiffOp.substInv_complex_eq_logOf`: Theorem 1
  over arbitrary commutative $\mathbb{Q}$-algebras, via `MvDiffOp` composition powers, on
  `FormalCompGroup R`, and over $\mathbb{C}\llbracket X \rrbracket$.
- `MvDiffOp.treeParam`, `MvDiffOp.substInv_treeParam_eq_rootedTreeSeries`,
  `MvDiffOp.coeff_substInv_treeParam_of_pos`, `MvDiffOp.derivative_treeParam_eq`,
  `MvDiffOp.invDeriv_treeParam_eq`, `MvDiffOp.constantCoeff_iterate_treeParam_exp_eq`,
  `MvDiffOp.substInv_treeParam_eq_logOf`, `MvDiffOp.substInv_treeParam_complex_eq_logOf`: Section 5
  Example $f(x) = x e^{-x}$.

## Source correspondence

All declarations live under `namespace Papers.arxiv_1602_03728`.

- Section 1, Theorem 1 (`arXiv:1602.03728v1`, lines 55–57) and Section 5 proof (line 301):
  `MvDiffOp.substInvOfIsUnit_eq_logOf`, `MvDiffOp.substInvOfIsUnit_eq_logOf_act_lagrangeVect`,
  `MvDiffOp.FormalCompGroup.series_inv_eq_logOf`, `MvDiffOp.substInv_complex_eq_logOf`.
- Section 5 Example $f(x) = x e^{-x}$ (lines 303–309):
  `MvDiffOp.treeParam`, `MvDiffOp.substInv_treeParam_eq_rootedTreeSeries`,
  `MvDiffOp.coeff_substInv_treeParam_of_pos`, `MvDiffOp.derivative_treeParam_eq`,
  `MvDiffOp.invDeriv_treeParam_eq`, `MvDiffOp.constantCoeff_iterate_treeParam_exp_eq`,
  `MvDiffOp.substInv_treeParam_eq_logOf`, `MvDiffOp.substInv_treeParam_complex_eq_logOf`.
-/

@[expose] public section

noncomputable section

open PowerSeries
open scoped PowerSeries

namespace Papers.arxiv_1602_03728

namespace MvDiffOp

open scoped FormalCompGroup

/-! ### Univariate bridge between `R⟦X⟧` and `MvDiffOp 1 R` -/

section UnivariateBridge

variable {R : Type*} [CommRing R]

/-- Canonical equivalence `Unit ≃ Fin 1` indexing the single variable of `R⟦X⟧`. -/
def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := Subsingleton.elim _ i

/-- Canonical `R`-algebra isomorphism between univariate formal power series `R⟦X⟧` and
`1`-variable multivariate formal power series `MvPowerSeries (Fin 1) R`. -/
def toMvSeries : R⟦X⟧ ≃ₐ[R] MvPowerSeries (Fin 1) R :=
  MvPowerSeries.renameEquiv R unitEquivFinOne

@[simp]
theorem coeff_toMvSeries (g : R⟦X⟧) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k) (toMvSeries g) = coeff k g := by
  have hsingle : Finsupp.embDomain unitEquivFinOne.toEmbedding (Finsupp.single () k) =
      Finsupp.single (0 : Fin 1) k := by
    simp [unitEquivFinOne]
  have hren : MvPowerSeries.rename unitEquivFinOne g =
      MvPowerSeries.rename unitEquivFinOne.toEmbedding g := by
    ext d; rfl
  change MvPowerSeries.coeff (Finsupp.single 0 k) (MvPowerSeries.rename unitEquivFinOne g) =
    MvPowerSeries.coeff (Finsupp.single () k) g
  rw [hren, ← hsingle, MvPowerSeries.coeff_embDomain_rename]

@[simp]
theorem coeff_toMvSeries_symm (G : MvPowerSeries (Fin 1) R) (k : ℕ) :
    coeff k (toMvSeries.symm G) = MvPowerSeries.coeff (Finsupp.single 0 k) G := by
  rw [← coeff_toMvSeries (toMvSeries.symm G) k, AlgEquiv.apply_symm_apply]

@[simp]
theorem constantCoeff_toMvSeries (g : R⟦X⟧) :
    MvPowerSeries.constantCoeff (toMvSeries g) = constantCoeff g := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero (0 : Fin 1),
    coeff_toMvSeries, coeff_zero_eq_constantCoeff]

@[simp]
theorem constantCoeff_toMvSeries_symm (G : MvPowerSeries (Fin 1) R) :
    constantCoeff (toMvSeries.symm G) = MvPowerSeries.constantCoeff G := by
  rw [← constantCoeff_toMvSeries (toMvSeries.symm G), AlgEquiv.apply_symm_apply]

@[simp]
theorem toMvSeries_X : toMvSeries (X : R⟦X⟧) = MvPowerSeries.X 0 := by
  change MvPowerSeries.rename unitEquivFinOne (MvPowerSeries.X () : MvPowerSeries Unit R) =
    MvPowerSeries.X 0
  rw [MvPowerSeries.rename_X]; rfl

/-- `MvDiffOp.toMvSeries` intertwines univariate formal differentiation `d⁄dX` with partial
differentiation `MvPowerSeries.pderiv 0`. -/
theorem pderiv_toMvSeries (g : R⟦X⟧) :
    MvPowerSeries.pderiv 0 (toMvSeries g) = toMvSeries (d⁄dX g) := by
  ext d
  have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  rw [hd, MvPowerSeries.coeff_pderiv, ← Finsupp.single_add, coeff_toMvSeries, coeff_toMvSeries,
    coeff_derivative]
  simp [mul_comm]

/-- Iterated partial differentiation `iterPderiv (single 0 k)` on `toMvSeries g` corresponds to
`toMvSeries ((d⁄dX)^[k] g)`. -/
theorem iterPderiv_single_toMvSeries (k : ℕ) (g : R⟦X⟧) :
    iterPderiv (Finsupp.single 0 k) (toMvSeries g) = toMvSeries ((d⁄dX)^[k] g) := by
  rw [iterPderiv_single_apply]
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pderiv_toMvSeries, ih]

/-- First-order vector field `(1 / f'(X)) ∂_0 ∈ MvDiffOp 1 R` lifting
`MvDiffOp.invDerivOp f hf1`. -/
def lagrangeVect (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) : MvDiffOp 1 R :=
  pderivOp 0 (toMvSeries (invDeriv f hf1))

/-- Definitional unfolding of `MvDiffOp.lagrangeVect`. -/
theorem lagrangeVect_def (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    lagrangeVect f hf1 = pderivOp 0 (toMvSeries (invDeriv f hf1)) := rfl

/-- `MvDiffOp.lagrangeVect f hf1` belongs to `vectSubmodule 1 R`. -/
@[simp]
theorem lagrangeVect_mem_vectSubmodule (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) :
    lagrangeVect f hf1 ∈ vectSubmodule 1 R :=
  pderivOp_mem_vectSubmodule 0 _

/-- Action of `lagrangeVect f hf1` on `toMvSeries h` agrees with
`toMvSeries (invDerivOp f hf1 h)`. -/
theorem act_lagrangeVect_toMvSeries (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) (h : R⟦X⟧) :
    act (lagrangeVect f hf1) (toMvSeries h) = toMvSeries (invDerivOp f hf1 h) := by
  rw [lagrangeVect_def, act_pderivOp, pderiv_toMvSeries, ← map_mul, invDerivOp_apply]

/-- Action of the `m`-th composition power `(lagrangeVect f hf1) ^ m` on `toMvSeries h` agrees with
`toMvSeries ((invDerivOp f hf1)^[m] h)`. -/
theorem act_lagrangeVect_pow_toMvSeries (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) (m : ℕ)
    (h : R⟦X⟧) :
    act (lagrangeVect f hf1 ^ m) (toMvSeries h) = toMvSeries ((invDerivOp f hf1)^[m] h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, act_lagrangeVect_toMvSeries,
      Function.iterate_succ_apply']

/-- White multiplication on a univariate first-order operator `pderivOp 0 u` acts directly on its
coefficient series: `white X (pderivOp 0 u) = pderivOp 0 (act X u)`. -/
theorem white_pderivOp_zero (X : MvDiffOp 1 R) (u : MvPowerSeries (Fin 1) R) :
    white X (pderivOp 0 u) = pderivOp 0 (act X u) := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ =>
    rw [LinearMap.map_add₂, map_add, LinearMap.add_apply, pderivOp_add, h₁, h₂]
  | hmon α w =>
    rw [pderivOp_def, pderivOp_def, white_monomialOp, act_monomialOp]

/-- The `(m + 1)`-st Bell argument of `lagrangeVect f hf1` equals
`toBlack (pderivOp 0 (toMvSeries ((invDerivOp f hf1)^[m] (invDeriv f hf1))))`. -/
theorem bellArgSeq_lagrangeVect_succ (f : R⟦X⟧) (hf1 : IsUnit (coeff 1 f)) (m : ℕ) :
    bellArgSeq (lagrangeVect f hf1) (m + 1) =
      toBlack (pderivOp 0 (toMvSeries ((invDerivOp f hf1)^[m] (invDeriv f hf1)))) := by
  rw [bellArgSeq_succ, lagrangeVect_def, white_pderivOp_zero, ← lagrangeVect_def,
    act_lagrangeVect_pow_toMvSeries]

/-! ### Multiplicative black-algebra evaluation at `e^X|_{X=0}` -/

private def evalExpZeroAddHom : BlackMvDiffOp 1 R →+ R where
  toFun X := (BlackMvDiffOp.ofBlack X).sum fun _ u ↦ MvPowerSeries.constantCoeff u
  map_zero' := by simp
  map_add' X Y := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ map_zero MvPowerSeries.constantCoeff)
      (fun _ ↦ map_add MvPowerSeries.constantCoeff)

private lemma evalExpZeroAddHom_toBlack_monomialOp (α : Fin 1 →₀ ℕ)
    (u : MvPowerSeries (Fin 1) R) :
    evalExpZeroAddHom (toBlack (monomialOp α u)) = MvPowerSeries.constantCoeff u := by
  change (BlackMvDiffOp.ofBlack (toBlack (monomialOp α u))).sum
      (fun _ w ↦ MvPowerSeries.constantCoeff w) = MvPowerSeries.constantCoeff u
  rw [BlackMvDiffOp.ofBlack_toBlack, monomialOp_def,
    Finsupp.sum_single_index (a := α) (b := u) (map_zero MvPowerSeries.constantCoeff)]

private lemma evalExpZeroAddHom_mul (X Y : BlackMvDiffOp 1 R) :
    evalExpZeroAddHom (X * Y) = evalExpZeroAddHom X * evalExpZeroAddHom Y := by
  obtain ⟨X₀, rfl⟩ := toBlack.surjective X
  obtain ⟨Y₀, rfl⟩ := toBlack.surjective Y
  induction X₀ using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ =>
    rw [map_add, add_mul, map_add, map_add, h₁, h₂, add_mul]
  | hmon α u =>
    induction Y₀ using induction_on with
    | h0 => simp
    | hadd Y₁ Y₂ h₁ h₂ =>
      rw [map_add, mul_add, map_add, map_add, h₁, h₂, mul_add]
    | hmon β v =>
      rw [← BlackMvDiffOp.toBlack_black, black_monomialOp, evalExpZeroAddHom_toBlack_monomialOp,
        evalExpZeroAddHom_toBlack_monomialOp, evalExpZeroAddHom_toBlack_monomialOp, map_mul]

/-- Multiplicative `R`-algebra homomorphism `BlackMvDiffOp 1 R →ₐ[R] R` sending every black
generator `u ∂^k` to `u(0)` (equivalently `((u ∂^k)(e^X))|_{X=0}` since `∂^k(e^X)|_{X=0} = 1`),
turning black products and `ln^•` into ordinary formal power series products and `ln`. -/
def evalExpZero : BlackMvDiffOp 1 R →ₐ[R] R where
  toFun X := (BlackMvDiffOp.ofBlack X).sum fun _ u ↦ MvPowerSeries.constantCoeff u
  map_one' := by
    have h1 := evalExpZeroAddHom_toBlack_monomialOp (0 : Fin 1 →₀ ℕ) (1 : MvPowerSeries (Fin 1) R)
    rw [map_one] at h1
    exact h1
  map_mul' X Y := by exact evalExpZeroAddHom_mul X Y
  map_zero' := by simp
  map_add' X Y := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ map_zero MvPowerSeries.constantCoeff)
      (fun _ ↦ map_add MvPowerSeries.constantCoeff)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_self, RingHom.id_apply]
    have h1 : BlackMvDiffOp.ofBlack (1 : BlackMvDiffOp 1 R) = monomialOp 0 1 := rfl
    rw [h1, smul_monomialOp, monomialOp_def,
      Finsupp.sum_single_index (a := (0 : Fin 1 →₀ ℕ)) (b := c • (1 : MvPowerSeries (Fin 1) R))
        (map_zero MvPowerSeries.constantCoeff),
      MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C, map_one, mul_one]

@[simp]
theorem evalExpZero_toBlack_monomialOp (α : Fin 1 →₀ ℕ) (u : MvPowerSeries (Fin 1) R) :
    evalExpZero (toBlack (monomialOp α u)) = MvPowerSeries.constantCoeff u := by
  exact evalExpZeroAddHom_toBlack_monomialOp α u

@[simp]
theorem evalExpZero_toBlack_pderivOp (u : MvPowerSeries (Fin 1) R) :
    evalExpZero (toBlack (pderivOp 0 u)) = MvPowerSeries.constantCoeff u := by
  rw [pderivOp_def, evalExpZero_toBlack_monomialOp]

/-- Over any commutative `ℚ`-algebra `R`, `evalExpZero (toBlack X)` equals the constant term
`(X(e^X))|_{X=0}` of `X` acting on `e^X`. -/
theorem evalExpZero_toBlack_eq_constantCoeff_act_exp [Algebra ℚ R] (X : MvDiffOp 1 R) :
    evalExpZero (toBlack X) =
      constantCoeff (toMvSeries.symm (act X (toMvSeries (PowerSeries.exp R)))) := by
  induction X using induction_on with
  | h0 => simp
  | hadd X₁ X₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂]
  | hmon α u =>
    have hα : α = Finsupp.single 0 (α 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    have hd_exp : (d⁄dX)^[α 0] (PowerSeries.exp R) = PowerSeries.exp R := by
      induction α 0 with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, PowerSeries.derivative_exp]
    rw [evalExpZero_toBlack_monomialOp, hα, act_monomialOp, iterPderiv_single_toMvSeries, hd_exp,
      constantCoeff_toMvSeries_symm, map_mul, constantCoeff_toMvSeries,
      PowerSeries.constantCoeff_exp, mul_one]

end UnivariateBridge

/-! ### Ring homomorphism compatibility of `PowerSeries.logOf` and Theorem 1 -/

section LogLagrangeTheorem

/-- Ring homomorphisms between commutative `ℚ`-algebras commute with `PowerSeries.logOf` on formal
power series with constant term `1`. -/
theorem map_logOf_of_constantCoeff_eq_one {A B : Type*} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (φ : A →+* B) {F : A⟦X⟧} (hF : constantCoeff F = 1) :
    (PowerSeries.logOf F).map φ = PowerSeries.logOf (F.map φ) := by
  have hlog0 : constantCoeff (PowerSeries.logOf F) = 0 := PowerSeries.constantCoeff_logOf hF
  have hsub : HasSubst (PowerSeries.logOf F) := .of_constantCoeff_zero' hlog0
  have hmap0 : constantCoeff ((PowerSeries.logOf F).map φ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hlog0,
      map_zero]
  have hexp_map : (PowerSeries.exp B).subst ((PowerSeries.logOf F).map φ) = F.map φ := by
    have hms :
        ((PowerSeries.exp A).subst (PowerSeries.logOf F)).map φ =
          ((PowerSeries.exp A).map φ).subst ((PowerSeries.logOf F).map φ) :=
      PowerSeries.map_subst (h := φ) hsub (PowerSeries.exp A)
    rw [← PowerSeries.map_exp φ, ← hms, PowerSeries.subst_exp_logOf hF]
    rfl
  rw [← hexp_map, PowerSeries.logOf_subst_exp hmap0]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Logarithmic form of the Lagrange inversion formula** over any commutative `ℚ`-algebra `R`:
for any `f ∈ R⟦X⟧` with `f(0) = 0` and invertible linear coefficient `hf1 : IsUnit (coeff 1 f)`,
`f^{\langle -1 \rangle}(X) = logOf (∑_{m ≥ 0} (((1 / f'(X)) d/dX)^[m] (e^X))|_{X=0} * X^m / m!)`. -/
theorem substInvOfIsUnit_eq_logOf {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) :
    f.substInvOfIsUnit hf1 =
      PowerSeries.logOf (PowerSeries.mk fun m ↦
        algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
          constantCoeff ((invDerivOp f hf1)^[m] (PowerSeries.exp R))) := by
  let L : MvDiffOp 1 R := lagrangeVect f hf1
  have hL : L ∈ vectSubmodule 1 R := lagrangeVect_mem_vectSubmodule f hf1
  have hbell := expGenSeries_bellArgSeq_eq_logOf_compExpSeries hL
  let φ : BlackMvDiffOp 1 R →+* R := (evalExpZero (R := R)).toRingHom
  have hmap := congrArg (PowerSeries.map φ) hbell
  rw [PowerSeries.map_expGenSeries,
    map_logOf_of_constantCoeff_eq_one φ (constantCoeff_compExpSeries L)] at hmap
  have hLHS :
      PowerSeries.expGenSeries (fun m ↦ φ (bellArgSeq L m)) = f.substInvOfIsUnit hf1 := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_expGenSeries_zero, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_substInvOfIsUnit]
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ]
      change algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
          evalExpZero (bellArgSeq L (m + 1)) = coeff (m + 1) (f.substInvOfIsUnit hf1)
      have hpos : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hmai1 := (factorial_mul_coeff_substInv_eq hf0 hf1 hpos).symm
      rw [Nat.add_sub_cancel] at hmai1
      rw [bellArgSeq_lagrangeVect_succ, evalExpZero_toBlack_pderivOp, constantCoeff_toMvSeries,
        hmai1]
      have hcast : ((m + 1).factorial : R) = algebraMap ℚ R ((m + 1).factorial : ℚ) := by simp
      have hne : ((m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      rw [hcast, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  have hRHS :
      (compExpSeries L).map φ =
        PowerSeries.mk fun m ↦
          algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
            constantCoeff ((invDerivOp f hf1)^[m] (PowerSeries.exp R)) := by
    ext m
    rw [coeff_map, coeff_compExpSeries, coeff_mk, map_mul, RingHom.map_rat_algebraMap]
    congr 1
    change evalExpZero (toBlack (L ^ m)) = _
    rw [evalExpZero_toBlack_eq_constantCoeff_act_exp, act_lagrangeVect_pow_toMvSeries,
      AlgEquiv.symm_apply_apply]
  rw [hLHS, hRHS] at hmap
  exact hmap

/-- Differential-operator composition-power form of the logarithmic Lagrange inversion formula,
evaluating the `m`-th `⋄`-power `lagrangeVect f hf1 ^ m ∈ MvDiffOp 1 R` directly on `e^X` at
`X = 0`. -/
theorem substInvOfIsUnit_eq_logOf_act_lagrangeVect {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) :
    f.substInvOfIsUnit hf1 =
      PowerSeries.logOf (PowerSeries.mk fun m ↦
        algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
          MvPowerSeries.constantCoeff
            (act (lagrangeVect f hf1 ^ m) (toMvSeries (PowerSeries.exp R)))) := by
  rw [substInvOfIsUnit_eq_logOf hf0 hf1]
  congr 1
  ext m
  rw [coeff_mk, coeff_mk, act_lagrangeVect_pow_toMvSeries, constantCoeff_toMvSeries]

/-- Group-element form of the logarithmic Lagrange inversion formula on
`MvDiffOp.FormalCompGroup R`: the inverse `(f⁻¹).series` of `f : FormalCompGroup R` equals
`PowerSeries.logOf` of the exponential differential-operator generating series. -/
theorem FormalCompGroup.series_inv_eq_logOf (f : FormalCompGroup R) :
    (f⁻¹).series =
      PowerSeries.logOf (PowerSeries.mk fun m ↦
        algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
          constantCoeff
            ((invDerivOp f.series f.isUnit_coeff_one_series)^[m] (PowerSeries.exp R))) := by
  rw [FormalCompGroup.series_inv]
  exact substInvOfIsUnit_eq_logOf f.constantCoeff_series f.isUnit_coeff_one_series

/-- **Logarithmic form of the Lagrange inversion formula over `ℂ⟦X⟧`**: for any `f ∈ ℂ⟦X⟧` with
`f(0) = 0` and `a_1 = coeff 1 f ≠ 0`,
`f^{\langle -1 \rangle}(X) = ln ∑_{m ≥ 0} (((1 / f'(X)) d/dX)^m (e^X))|_{X=0} * X^m / m!`. -/
theorem substInv_complex_eq_logOf {f : ℂ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : coeff 1 f ≠ 0) :
    f.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hf1) =
      PowerSeries.logOf (PowerSeries.mk fun m ↦
        constantCoeff (((fun h : ℂ⟦X⟧ ↦ (d⁄dX f)⁻¹ * d⁄dX h)^[m]) (PowerSeries.exp ℂ)) *
          (m.factorial : ℂ)⁻¹) := by
  have hu : IsUnit (coeff 1 f) := isUnit_iff_ne_zero.mpr hf1
  rw [substInvOfIsUnit_eq_logOf hf0 hu]
  congr 1
  ext m
  simp only [coeff_mk]
  have hfun : (invDerivOp f hu : ℂ⟦X⟧ → ℂ⟦X⟧) = fun h ↦ (d⁄dX f)⁻¹ * d⁄dX h := by
    ext h k
    rw [invDerivOp_apply, invDeriv_eq_inv]
  have hq : algebraMap ℚ ℂ ((m.factorial : ℚ)⁻¹) = (m.factorial : ℂ)⁻¹ := by
    simp
  rw [hfun, hq, mul_comm]

end LogLagrangeTheorem

/-! ### Cayley rooted-tree series `f(X) = X e^{-X}` -/

section TreeExample

/-- The formal power series `f(X) = X e^{-X} = lagrangeParam (exp R) _`. -/
def treeParam (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.lagrangeParam (PowerSeries.exp R) (by simp)

/-- Definitional unfolding of `MvDiffOp.treeParam`. -/
theorem treeParam_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    treeParam R = PowerSeries.lagrangeParam (PowerSeries.exp R) (by simp) := rfl

/-- Explicit product form `treeParam R = X * evalNegHom (exp R)` (`x e^{-x}`). -/
theorem treeParam_eq_X_mul_evalNegHom_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    treeParam R = X * PowerSeries.evalNegHom (PowerSeries.exp R) := by
  apply (PowerSeries.isUnit_exp R).mul_right_cancel
  rw [treeParam_def, PowerSeries.lagrangeParam_mul_self, mul_assoc, mul_comm _ (PowerSeries.exp R),
    PowerSeries.exp_mul_exp_neg_eq_one, mul_one]

/-- Constant term `(X e^{-X})|_{X=0} = 0`. -/
@[simp]
theorem constantCoeff_treeParam (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (treeParam R) = 0 :=
  PowerSeries.constantCoeff_lagrangeParam _ _

/-- Linear coefficient `[X^1] (X e^{-X}) = 1`. -/
@[simp]
theorem coeff_one_treeParam (R : Type*) [CommRing R] [Algebra ℚ R] :
    coeff 1 (treeParam R) = 1 := by
  rw [treeParam_eq_X_mul_evalNegHom_exp, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  have heval : PowerSeries.evalNegHom (PowerSeries.exp R) = PowerSeries.rescale (-1 : R) (exp R) :=
    rfl
  rw [heval, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]

/-- Linear coefficient of `treeParam R` is a unit in `R`. -/
theorem isUnit_coeff_one_treeParam (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsUnit (coeff 1 (treeParam R)) :=
  PowerSeries.isUnit_coeff_one_lagrangeParam _ _

/-- Compositional inverse `(X e^{-X})^{\langle -1 \rangle}` equals Cayley's rooted labeled tree
exponential generating series `PowerSeries.rootedTreeSeries R`. -/
theorem substInv_treeParam_eq_rootedTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    (treeParam R).substInvOfIsUnit (isUnit_coeff_one_treeParam R) =
      PowerSeries.rootedTreeSeries R := by
  have hsub : HasSubst (PowerSeries.rootedTreeSeries R) :=
    .of_constantCoeff_zero' (PowerSeries.constantCoeff_rootedTreeSeries R)
  have h1 := (treeParam R).eq_substInvOfIsUnit_of_subst_eq_X (constantCoeff_treeParam R)
    (isUnit_coeff_one_treeParam R) hsub
  symm
  apply h1
  rw [treeParam_def, PowerSeries.rootedTreeSeries_def, PowerSeries.subst_lagrangeSeries_right]

/-- Positive-degree coefficients of `(X e^{-X})^{\langle -1 \rangle}`: for every `m ≥ 1`,
`[X^m] f^{\langle -1 \rangle}(X) = m^{m - 1} / m!`. -/
theorem coeff_substInv_treeParam_of_pos (R : Type*) [CommRing R] [Algebra ℚ R] {m : ℕ}
    (hm : 1 ≤ m) :
    coeff m ((treeParam R).substInvOfIsUnit (isUnit_coeff_one_treeParam R)) =
      algebraMap ℚ R (((m : ℚ) ^ (m - 1)) / (m.factorial : ℚ)) := by
  rw [substInv_treeParam_eq_rootedTreeSeries, PowerSeries.coeff_rootedTreeSeries_of_pos R hm]

/-- Formal derivative `(X e^{-X})' = e^{-X} (1 - X)`. -/
theorem derivative_treeParam_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    d⁄dX (treeParam R) = PowerSeries.evalNegHom (PowerSeries.exp R) * (1 - X) := by
  have hderiv_neg :
      d⁄dX (PowerSeries.evalNegHom (PowerSeries.exp R)) =
        -PowerSeries.evalNegHom (PowerSeries.exp R) := by
    ext k
    have heval :
        PowerSeries.evalNegHom (PowerSeries.exp R) = PowerSeries.rescale (-1 : R) (exp R) := rfl
    rw [coeff_derivative, map_neg, heval, coeff_rescale, coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp]
    have hcast : ((k : R) + 1) = algebraMap ℚ R ((k : ℚ) + 1) := by simp
    have h1 :
        algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k : R) + 1) =
          algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
      rw [hcast, ← map_mul, Nat.factorial_succ]
      congr 1
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    calc
      ((-1 : R) ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) * ((k : R) + 1)
        = (-1 : R) ^ (k + 1) *
            (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k : R) + 1)) := by ring
      _ = (-1 : R) ^ (k + 1) * algebraMap ℚ R (1 / (k.factorial : ℚ)) := by rw [h1]
      _ = -((-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ))) := by rw [pow_succ]; ring
  rw [treeParam_eq_X_mul_evalNegHom_exp, Derivation.leibniz, derivative_X, hderiv_neg,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Reciprocal derivative `1 / (X e^{-X})' = e^X * (1 - X)⁻¹`. -/
theorem invDeriv_treeParam_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    invDeriv (treeParam R) (isUnit_coeff_one_treeParam R) =
      PowerSeries.exp R * PowerSeries.invOfUnit (1 - X) 1 := by
  apply (isUnit_derivative_of_isUnit_coeff_one (isUnit_coeff_one_treeParam R)).mul_left_cancel
  rw [mul_invDeriv, derivative_treeParam_eq]
  have h1 : (1 - X : R⟦X⟧) * PowerSeries.invOfUnit (1 - X) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 - X) 1 (by simp)
  symm
  calc
    (PowerSeries.evalNegHom (PowerSeries.exp R) * (1 - X)) *
        (PowerSeries.exp R * PowerSeries.invOfUnit (1 - X) 1)
      = (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) *
          ((1 - X) * PowerSeries.invOfUnit (1 - X) 1) := by ring
    _ = 1 := by rw [PowerSeries.exp_mul_exp_neg_eq_one, h1, mul_one]

/-- Iterated operator evaluation `(((e^X / (1 - X)) d/dX)^m (e^X))|_{X=0} = (m + 1)^{m - 1}` for
all `m : ℕ` (using integer exponent `(m : ℤ) - 1` so `m = 0` yields `1^{-1} = 1` in `ℚ`, avoiding
`ℕ` truncated subtraction). -/
theorem constantCoeff_iterate_treeParam_exp_eq (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    constantCoeff
        ((invDerivOp (treeParam R) (isUnit_coeff_one_treeParam R))^[m] (PowerSeries.exp R)) =
      algebraMap ℚ R (((m + 1 : ℚ) ^ ((m : ℤ) - 1))) := by
  let F : R⟦X⟧ := PowerSeries.mk fun k ↦
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
      constantCoeff
        ((invDerivOp (treeParam R) (isUnit_coeff_one_treeParam R))^[k] (PowerSeries.exp R))
  have hF0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  have hlog : PowerSeries.rootedTreeSeries R = PowerSeries.logOf F := by
    rw [← substInv_treeParam_eq_rootedTreeSeries R]
    exact substInvOfIsUnit_eq_logOf (constantCoeff_treeParam R) (isUnit_coeff_one_treeParam R)
  have hexp : (PowerSeries.exp R).subst (PowerSeries.rootedTreeSeries R) = F := by
    rw [hlog, PowerSeries.subst_exp_logOf hF0]
  have hcoeff_F : coeff m F = coeff (m + 1) (PowerSeries.rootedTreeSeries R) := by
    have htree := PowerSeries.rootedTreeSeries_eq_X_mul_exp_subst R
    have hc := congrArg (coeff (m + 1)) htree
    rw [coeff_succ_X_mul, hexp] at hc
    exact hc.symm
  rw [coeff_mk, PowerSeries.coeff_succ_rootedTreeSeries R m] at hcoeff_F
  have hmul := congrArg (fun a : R ↦ algebraMap ℚ R (m.factorial : ℚ) * a) hcoeff_F
  have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hfac_ne, map_one, one_mul, ← map_mul] at hmul
  rw [hmul]
  congr 1
  cases m with
  | zero => norm_num
  | succ k =>
    have hsub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hsub, zpow_natCast, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    have hk2 : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkfac : ((k + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    push_cast at hk2 ⊢
    rw [Nat.factorial_succ k] at hkfac
    push_cast at hkfac
    rw [pow_succ ((k : ℚ) + 1 + 1) k]
    field_simp

/-- **Logarithmic representation of `(X e^{-X})^{\langle -1 \rangle}`**:
`(X e^{-X})^{\langle -1 \rangle} = ln ∑_{m ≥ 0} (m + 1)^{m - 1} X^m / m!` over any commutative
`ℚ`-algebra `R`. -/
theorem substInv_treeParam_eq_logOf (R : Type*) [CommRing R] [Algebra ℚ R] :
    (treeParam R).substInvOfIsUnit (isUnit_coeff_one_treeParam R) =
      PowerSeries.logOf (PowerSeries.mk fun m ↦
        algebraMap ℚ R (((m + 1 : ℚ) ^ ((m : ℤ) - 1)) / (m.factorial : ℚ))) := by
  rw [substInvOfIsUnit_eq_logOf (constantCoeff_treeParam R) (isUnit_coeff_one_treeParam R)]
  congr 1
  ext m
  rw [coeff_mk, coeff_mk, constantCoeff_iterate_treeParam_exp_eq, ← map_mul, inv_mul_eq_div]

/-- Specialization of `MvDiffOp.substInv_treeParam_eq_logOf` to `ℂ⟦X⟧`. -/
theorem substInv_treeParam_complex_eq_logOf :
    (treeParam ℂ).substInvOfIsUnit (isUnit_coeff_one_treeParam ℂ) =
      PowerSeries.logOf (PowerSeries.mk fun m ↦
        ((m + 1 : ℂ) ^ ((m : ℤ) - 1)) / (m.factorial : ℂ)) := by
  rw [substInv_treeParam_eq_logOf ℂ]
  congr 1
  ext m
  simp

end TreeExample

end MvDiffOp

end Papers.arxiv_1602_03728

end
