module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Pfister, Dorin Popescu,
   "Construction of Neron Desingularization for Two Dimensional Rings", arXiv:1612.01827v1,
   https://arxiv.org/abs/1612.01827. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.RegularLocalRing.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-!
# Counterexamples for Formalization Notes in arXiv:1612.01827v1

This module formalizes genuine-carrier counterexamples over 2-dimensional regular (hence
Cohen–Macaulay, Noetherian, Henselian) local formal power series rings for two statement
discrepancies in Gerhard Pfister and Dorin Popescu, *Construction of Neron Desingularization for
Two Dimensional Rings* (`arXiv:1612.01827v1`), verified under standard Lean axioms:

1. **Part 1 (`MvPowerSeries (Fin 2) ℚ`): Defining ideal of $D$ in Lemma 4 and Step 15**.
   Over $A = A' = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$ with $u = \mathrm{id}_A$,
   $I = (Y_0(Y_0 - X_1),\, X_0^3(Y_0 - X_1),\, X_1(Y_0 - X_1)) \subset A[Y_0]$,
   $v : B = A[Y_0]/I \to_A A'$ ($Y_0 \mapsto X_1$), $d = X_0^6$, $d' = X_1^2$, and
   $y' = X_1 + X_0^{18} \equiv v(Y_0) \pmod{(d^3, d'^3)}$, the mod-$d^3$ reduction $\bar v$ factors
   through $\bar D_{\mathrm{lit}} = \bar A \otimes_A (A[Y'_0, T_0]/(I(Y'_0), h_0, g_1))_{s s' s''}$,
   yet no $A$-algebra homomorphism $D_{\mathrm{lit}} \to_A A'$ exists over $A$. Omitting $I(Y')$
   gives $D_{\mathrm{rep}} = (A[Y'_0, T_0]/(h_0, g_1))_{s s' s''}$, which admits an $A$-algebra
   lift $\omega : D_{\mathrm{rep}} \to_A A'$.
2. **Part 2 (`MvPowerSeries (Fin 2) (ZMod 2)`): Omitted $\gamma \in H_{B/A}$ in standalone Lemma 3
   (2) and (3)**. Over $A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$ with regular non-unit
   parameter $\gamma = X_1 \in \mathfrak{m}_A$:
   - For $B_2 = A[Y_0, Y_1]/(Y_0^4, Y_0^2 Y_1^2)$, $\Omega_{(B_2)_\gamma / A}$ and
     $(\Omega_{B_2/A})_\gamma$ are free of rank $2$ over $(B_2)_\gamma$, yet for
     $I'_2 = (Y_0^4, Y_0^2 Y_1^2, Y_2, Y_3) \subset A[Y_0, Y_1, Y_2, Y_3]$, $(I'_2 / I'^2_2)_\gamma$
     is **not** free over $(A[Y, Y']/I'_2)_\gamma \simeq_A (B_2)_\gamma$.
   - For $B_3 = A[Y_0]/(Y_0^2)$, $(I_3 / I_3^2)_\gamma$ is free of rank $1$ over $(B_3)_\gamma$,
     yet $\gamma^k \notin (((g) : I_3) \Delta_g) B_3$ for all $r \le 1$, $g : \mathrm{Fin}\, r \to
     I_3$, and $k \in \mathbb{N}$.

## Main declarations

- `CounterexampleBaseRing`, `counterexampleBaseRing_properties`,
  `counterexampleBaseRing_standing_hypotheses`, `sourceIdeal_colon_membership_and_congruence`,
  `exists_mod_dCube_factorization_literalD`, `not_exists_algHom_literalD`,
  `exists_algHom_repairedD_lift`.
- `CharTwoBaseRing`, `charTwoBaseRing_properties`, `ConormalCounterexampleAlg`,
  `ConormalCounterexampleLoc`, `ExtendedConormalAlg`, `ExtendedConormalLoc`,
  `extendedConormalAlgEquiv`, `extendedConormalLocEquiv`,
  `free_kaehlerDifferential_conormalCounterexampleLoc`, `not_free_extendedConormalCotangent_loc`.
- `JacobianCounterexampleAlg`, `JacobianCounterexampleLoc`,
  `free_jacobianCounterexampleCotangent`, `not_mem_colon_mul_jacobian_charTwo`.

## Source correspondence

- `main.tex` (`arXiv:1612.01827v1`):
  - Section 2, Lemma 3 (2)–(3) (lines 264, 267):
    `free_kaehlerDifferential_conormalCounterexampleLoc`,
    `not_free_extendedConormalCotangent_loc`, `free_jacobianCounterexampleCotangent`,
    `not_mem_colon_mul_jacobian_charTwo`.
  - Section 2, Lemma 4 (lines 347–348) and Section 3, Step 15 (line 464):
    `exists_mod_dCube_factorization_literalD`, `not_exists_algHom_literalD`,
    `exists_algHom_repairedD_lift`.

## Formalization notes

1. `main.tex` (`arXiv:1612.01827v1`) lines 347–348 (proof of Lemma 4) and line 464 (Step 15)
   include $I(Y')$ in $D = (A[Y', T] / (I(Y'), h(Y', T), g(T)))_{s s' s''}$; $D$ must omit
   $I(Y')$ over $A$ (retaining $I(Y') \equiv 0 \pmod{d^3}$ in $\bar D$, as used at line 356).
2. `main.tex` (`arXiv:1612.01827v1`) standalone Lemma 3 (2) (line 264) and Lemma 3 (3) (line 267)
   omit $\gamma \in H_{B/A}$ (established in the proof of Theorem 2 at line 254 and stated in
   Lemma 3 (1) at line 261); without $\gamma \in H_{B/A}$, both fail in characteristic $2$.
-/

public section

namespace Papers.arxiv_1612_01827

open TensorProduct

private lemma henselianLocalRing_of_ringEquiv.{u} {R S : Type u} [CommRing R] [CommRing S]
    [HenselianLocalRing R] [IsLocalRing S] (e : S ≃+* R) : HenselianLocalRing S := by
  refine ((HenselianLocalRing.TFAE S).out 3 1).mp ?_
  intro K _ φ hφ f hf a₀ ha₀ hd
  have hR := ((HenselianLocalRing.TFAE R).out 1 3).mp ‹HenselianLocalRing R›
  obtain ⟨b, hb, hφb⟩ := hR (φ.comp e.symm.toRingHom) (hφ.comp e.symm.surjective)
    (f.map e.toRingHom) (hf.map e.toRingHom) a₀
    (by simpa [Polynomial.eval₂_map, RingHom.comp_assoc] using ha₀)
    (by simpa [Polynomial.derivative_map, Polynomial.eval₂_map, RingHom.comp_assoc] using hd)
  refine ⟨e.symm b, ?_, hφb⟩
  have hb' : (f.map e.toRingHom).eval (e.toRingHom (e.symm b)) = 0 := by
    simpa [Polynomial.IsRoot] using hb
  rw [Polynomial.eval_map_apply] at hb'
  exact e.injective (hb'.trans (map_zero e).symm)

private noncomputable def powerSeriesRingEquivOfRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : PowerSeries R ≃+* PowerSeries S where
  toFun := PowerSeries.map e
  invFun := PowerSeries.map e.symm
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp
  map_mul' f g := map_mul _ f g
  map_add' f g := map_add _ f g

private lemma henselianLocalRing_mvPowerSeries_two_of_field (k : Type*) [Field k] :
    HenselianLocalRing (MvPowerSeries (Fin 2) k) := by
  let e1 : MvPowerSeries (Fin 1) k ≃+* PowerSeries k :=
    (MvPowerSeries.finSuccEquiv k 0).toRingEquiv.trans
      (powerSeriesRingEquivOfRingEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) k).toRingEquiv)
  let e2 : MvPowerSeries (Fin 2) k ≃+* PowerSeries (PowerSeries k) :=
    (MvPowerSeries.finSuccEquiv k 1).toRingEquiv.trans (powerSeriesRingEquivOfRingEquiv e1)
  have hk : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have hComp : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries (PowerSeries k)))
      (PowerSeries (PowerSeries k)) :=
    @PowerSeries.isAdicComplete_maximalIdeal _ _ _
      (@PowerSeries.isAdicComplete_maximalIdeal _ _ _ hk)
  exact @henselianLocalRing_of_ringEquiv (PowerSeries (PowerSeries k))
    (MvPowerSeries (Fin 2) k) _ _ (@TauCeti.IsAdicComplete.henselianLocalRing _ _ _ hComp) _ e2

/-! ### 1. Characteristic-zero base ring and Section 2 standing hypotheses -/

/-- The 2-dimensional formal power series ring $A = A' = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$
serving as the base ring in the characteristic-zero counterexample. -/
abbrev CounterexampleBaseRing : Type := MvPowerSeries (Fin 2) ℚ

private lemma sup_pow_le_pow_sup_pow (I J : Ideal CounterexampleBaseRing) (n a b : ℕ)
    (hn : n = a + b + 1) : (I ⊔ J) ^ n ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
  have hAux : ∀ s a b : ℕ, a + b = s → (I ⊔ J) ^ (s + 1) ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
    intro s; induction s with
    | zero => intro a b hab; obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab; simp
    | succ s ih =>
        intro a b hab; rw [pow_succ', Ideal.sup_mul]; refine sup_le ?_ ?_
        · rcases a with _ | a
          · exact Ideal.mul_le_left.trans ((pow_one I).symm.le.trans le_sup_left)
          · exact (Ideal.mul_mono_right (ih a b (by omega))).trans ((Ideal.mul_sup _ _ _).le.trans
              (sup_le_sup (le_of_eq (pow_succ' I (a + 1)).symm) Ideal.mul_le_right))
        · rcases b with _ | b
          · exact Ideal.mul_le_left.trans ((pow_one J).symm.le.trans le_sup_right)
          · exact (Ideal.mul_mono_right (ih a b (by omega))).trans ((Ideal.mul_sup _ _ _).le.trans
              (sup_le_sup Ideal.mul_le_right (le_of_eq (pow_succ' J (b + 1)).symm)))
  subst hn; exact hAux (a + b) a b rfl

/-- First coordinate variable $X_0 \in \mathbb{Q}\llbracket X_0, X_1 \rrbracket$. -/
noncomputable def xZero : CounterexampleBaseRing := MvPowerSeries.X 0

/-- Defining equation for `xZero`. -/
theorem xZero_def : xZero = MvPowerSeries.X 0 := by rfl

/-- Second coordinate variable $X_1 \in \mathbb{Q}\llbracket X_0, X_1 \rrbracket$. -/
noncomputable def xOne : CounterexampleBaseRing := MvPowerSeries.X 1

/-- Defining equation for `xOne`. -/
theorem xOne_def : xOne = MvPowerSeries.X 1 := by rfl

/-- Power $d = X_0^6$ of the first regular-sequence element. -/
noncomputable def dElem : CounterexampleBaseRing := xZero ^ 6

/-- Power $d' = X_1^2$ of the second regular-sequence element. -/
noncomputable def dPrimeElem : CounterexampleBaseRing := xOne ^ 2

/-- Approximation $y' = X_1 + d^3 = X_1 + X_0^{18} \in A$ satisfying
$v(Y_0) - y' = -d^3 \in (d^3, d'^3) A'$. -/
noncomputable def yApprox : CounterexampleBaseRing := xOne + dElem ^ 3

/-- The base ring $A = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$ is a 2-dimensional regular,
Cohen–Macaulay, Noetherian, Henselian local ring, and $(X_0, X_1)$ is a regular sequence
($X_1 \notin (X_0)$). -/
theorem counterexampleBaseRing_properties :
    IsLocalRing CounterexampleBaseRing ∧
      IsNoetherianRing CounterexampleBaseRing ∧
      IsRegularLocalRing CounterexampleBaseRing ∧
      TauCeti.Ring.IsCohenMacaulay CounterexampleBaseRing ∧
      HenselianLocalRing CounterexampleBaseRing ∧
      ringKrullDim CounterexampleBaseRing = 2 ∧
      xOne ∉ Ideal.span {xZero} :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    henselianLocalRing_mvPowerSeries_two_of_field ℚ,
    MvPowerSeries.ringKrullDim_rat 2,
    MvPowerSeries.X_notMem_span_X_of_ne (by decide : (1 : Fin 2) ≠ 0)⟩

/-- Standing-hypothesis verification on $A = A' = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$:
the induced map on $\mathfrak{m}_A$-adic completions for $\mathrm{id} : A \to_A A$ is bijective,
and $d = X_0^6$ and $d' = X_1^2$ lie in $\mathfrak{m}_A$ and generate an $\mathfrak{m}_A$-primary
ideal with $\mathfrak{m}_A^7 \le (d, d')$ and $\mathfrak{m}_A^{23} \le (d^3, d'^3)$. -/
theorem counterexampleBaseRing_standing_hypotheses :
    Function.Bijective
        (AdicCompletion.map (IsLocalRing.maximalIdeal CounterexampleBaseRing)
          (AlgHom.id CounterexampleBaseRing CounterexampleBaseRing).toLinearMap) ∧
      dElem ∈ IsLocalRing.maximalIdeal CounterexampleBaseRing ∧
      dPrimeElem ∈ IsLocalRing.maximalIdeal CounterexampleBaseRing ∧
      IsLocalRing.maximalIdeal CounterexampleBaseRing ^ 7 ≤ Ideal.span {dElem, dPrimeElem} ∧
      IsLocalRing.maximalIdeal CounterexampleBaseRing ^ 23 ≤
        Ideal.span {dElem ^ 3, dPrimeElem ^ 3} ∧
      (Ideal.span {dElem, dPrimeElem}).radical =
        IsLocalRing.maximalIdeal CounterexampleBaseRing ∧
      (Ideal.span {dElem, dPrimeElem}).IsPrimary := by
  have hBij : Function.Bijective
      (AdicCompletion.map (IsLocalRing.maximalIdeal CounterexampleBaseRing)
        (AlgHom.id CounterexampleBaseRing CounterexampleBaseRing).toLinearMap) := by
    rw [show (AlgHom.id CounterexampleBaseRing CounterexampleBaseRing).toLinearMap =
      LinearMap.id from rfl, AdicCompletion.map_id]
    exact Function.bijective_id
  have hdMem : dElem ∈ IsLocalRing.maximalIdeal CounterexampleBaseRing :=
    Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal ℚ (0 : Fin 2)) 6 (by omega)
  have hd'Mem : dPrimeElem ∈ IsLocalRing.maximalIdeal CounterexampleBaseRing :=
    Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal ℚ (1 : Fin 2)) 2 (by omega)
  have hMaxEq : IsLocalRing.maximalIdeal CounterexampleBaseRing =
      Ideal.span {xZero} ⊔ Ideal.span {xOne} := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X ℚ (Fin 2), ← Ideal.span_insert]
    congr 1; ext f; simp [Fin.exists_fin_two, xZero, xOne, eq_comm]
  have hPow7 : IsLocalRing.maximalIdeal CounterexampleBaseRing ^ 7 ≤
      Ideal.span {dElem, dPrimeElem} := by
    rw [hMaxEq, Ideal.span_insert]
    apply le_trans (sup_pow_le_pow_sup_pow _ _ 7 5 1 rfl)
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]
    rw [show xZero ^ (5 + 1) = dElem from rfl, show xOne ^ (1 + 1) = dPrimeElem from rfl]
  have hPow23 : IsLocalRing.maximalIdeal CounterexampleBaseRing ^ 23 ≤
      Ideal.span {dElem ^ 3, dPrimeElem ^ 3} := by
    rw [hMaxEq, Ideal.span_insert]
    apply le_trans (sup_pow_le_pow_sup_pow _ _ 23 17 5 rfl)
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]
    have h0 : xZero ^ (17 + 1) = dElem ^ 3 := by rw [dElem]; ring
    have h1 : xOne ^ (5 + 1) = dPrimeElem ^ 3 := by rw [dPrimeElem]; ring
    rw [h0, h1]
  have hRad : (Ideal.span {dElem, dPrimeElem}).radical =
      IsLocalRing.maximalIdeal CounterexampleBaseRing := by
    refine le_antisymm ?_ fun f hf ↦ ⟨7, hPow7 (Ideal.pow_mem_pow hf 7)⟩
    rw [(IsLocalRing.maximalIdeal.isMaximal CounterexampleBaseRing).isPrime.radical_le_iff,
      Ideal.span_le]
    rintro f (rfl | rfl)
    · exact hdMem
    · exact hd'Mem
  exact ⟨hBij, hdMem, hd'Mem, hPow7, hPow23, hRad, Ideal.isPrimary_of_isMaximal_radical
    (hRad ▸ IsLocalRing.maximalIdeal.isMaximal CounterexampleBaseRing)⟩

/-! ### 2. Finite-type presentation `B = A[Y_0]/I` and morphism `v : B →ₐ[A] A'` -/

/-- Univariate polynomial ring $A[Y_0]$ over $A = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$. -/
abbrev BasePolyRing : Type := MvPolynomial (Fin 1) CounterexampleBaseRing

/-- Polynomial variable $Y_0 \in A[Y_0]$. -/
noncomputable def yVar : BasePolyRing := MvPolynomial.X 0

/-- Defining equation for `yVar`. -/
theorem yVar_def : yVar = MvPolynomial.X 0 := by rfl

/-- First generator $f'_1 = Y_0 (Y_0 - X_1) \in I$. -/
noncomputable def genFPrime : BasePolyRing := yVar * (yVar - MvPolynomial.C xOne)

/-- Defining equation for `genFPrime`. -/
theorem genFPrime_def : genFPrime = yVar * (yVar - MvPolynomial.C xOne) := by rfl

/-- Second generator $f_2 = X_0^3 (Y_0 - X_1) \in I$. -/
noncomputable def genF : BasePolyRing :=
  MvPolynomial.C (xZero ^ 3) * (yVar - MvPolynomial.C xOne)

/-- Defining equation for `genF`. -/
theorem genF_def : genF = MvPolynomial.C (xZero ^ 3) * (yVar - MvPolynomial.C xOne) := by rfl

/-- Third generator $f_3 = X_1 (Y_0 - X_1) \in I$. -/
noncomputable def genF3 : BasePolyRing := MvPolynomial.C xOne * (yVar - MvPolynomial.C xOne)

/-- Defining equation for `genF3`. -/
theorem genF3_def : genF3 = MvPolynomial.C xOne * (yVar - MvPolynomial.C xOne) := by rfl

/-- Defining ideal $I = (Y_0(Y_0 - X_1),\, X_0^3(Y_0 - X_1),\, X_1(Y_0 - X_1)) \subset A[Y_0]$. -/
noncomputable def sourceIdeal : Ideal BasePolyRing := Ideal.span {genFPrime, genF, genF3}

/-- Defining equation for `sourceIdeal`. -/
theorem sourceIdeal_def : sourceIdeal = Ideal.span {genFPrime, genF, genF3} := by rfl

/-- Finite-type $A$-algebra $B = A[Y_0] / I$. -/
abbrev SourceAlgebra : Type := BasePolyRing ⧸ sourceIdeal

/-- Verification that $L'_1 = Y_0 \in ((f'_1) : I)$ yields
$P' = (2 Y_0 - X_1) Y_0 \equiv d' \pmod I$ and $L_1 = X_0^3 \in ((f_2) : I)$ yields
$P = X_0^6 = d$. -/
theorem sourceIdeal_colon_membership_and_congruence :
    (yVar * genFPrime ∈ Ideal.span {genFPrime} ∧
      yVar * genF ∈ Ideal.span {genFPrime} ∧
      yVar * genF3 ∈ Ideal.span {genFPrime}) ∧
    (2 * yVar - MvPolynomial.C xOne) * yVar - MvPolynomial.C dPrimeElem ∈ sourceIdeal ∧
    (MvPolynomial.C (xZero ^ 3) * genFPrime ∈ Ideal.span {genF} ∧
      MvPolynomial.C (xZero ^ 3) * genF ∈ Ideal.span {genF} ∧
      MvPolynomial.C (xZero ^ 3) * genF3 ∈ Ideal.span {genF}) ∧
    (MvPolynomial.C (xZero ^ 3) : BasePolyRing) * MvPolynomial.C (xZero ^ 3) =
      MvPolynomial.C dElem := by
  refine ⟨⟨Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), ?_, ?_⟩, ?_,
    ⟨?_, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), ?_⟩, ?_⟩
  · rw [show yVar * genF = MvPolynomial.C (xZero ^ 3) * genFPrime by
      simp only [genF, genFPrime]; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [show yVar * genF3 = MvPolynomial.C xOne * genFPrime by simp only [genF3, genFPrime]; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [show (2 * yVar - MvPolynomial.C xOne) * yVar - MvPolynomial.C dPrimeElem =
        2 * genFPrime + genF3 by rw [dPrimeElem, sq, map_mul]; simp only [genFPrime, genF3]; ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp))
  · rw [show MvPolynomial.C (xZero ^ 3) * genFPrime = yVar * genF by
      simp only [genF, genFPrime]; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [show MvPolynomial.C (xZero ^ 3) * genF3 = MvPolynomial.C xOne * genF by
      simp only [genF, genF3]; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [← map_mul, dElem]; congr 1; ring

private noncomputable def evalAtXOne :
    BasePolyRing →ₐ[CounterexampleBaseRing] CounterexampleBaseRing :=
  MvPolynomial.aeval fun _ : Fin 1 ↦ xOne

private lemma sourceIdeal_le_ker_evalAtXOne : sourceIdeal ≤ RingHom.ker evalAtXOne := by
  rw [sourceIdeal, Ideal.span_le]; intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hp with rfl | rfl | rfl <;> simp [evalAtXOne, genFPrime, genF, genF3, yVar]

/-- The $A$-algebra morphism $v : B = A[Y_0]/I \to_A A'$ sending $Y_0 \mapsto X_1$. -/
noncomputable def sourceMor :
    SourceAlgebra →ₐ[CounterexampleBaseRing] CounterexampleBaseRing :=
  Ideal.Quotient.liftₐ sourceIdeal evalAtXOne fun _ hp ↦ sourceIdeal_le_ker_evalAtXOne hp

/-- Evaluation of `sourceMor` on the residue class of $Y_0$. -/
@[simp]
theorem sourceMor_mk_yVar : sourceMor (Ideal.Quotient.mk sourceIdeal yVar) = xOne := by
  simp [sourceMor, evalAtXOne, yVar]

/-! ### 3. The system `(h_0, g_1)`, localizing element `s s' s''`, and `D_lit` vs. `D_rep` -/

/-- Two-variable polynomial ring $A[Y'_0, T_0]$ over
$A = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$. -/
abbrev LiftPolyRing : Type := MvPolynomial (Fin 2) CounterexampleBaseRing

/-- Variable $Y'_0 \in A[Y'_0, T_0]$. -/
noncomputable def yPrimeVar : LiftPolyRing := MvPolynomial.X 0

/-- Variable $T_0 \in A[Y'_0, T_0]$. -/
noncomputable def tVar : LiftPolyRing := MvPolynomial.X 1

/-- Linear relation $h_0(Y'_0, T_0) = (Y'_0 - y') - d' y' T_0$ with $s = 1$ and
$G_1(y') = y'$. -/
noncomputable def hPoly : LiftPolyRing :=
  (yPrimeVar - MvPolynomial.C yApprox) - MvPolynomial.C (dPrimeElem * yApprox) * tVar

/-- Quadratic relation $g_1(T_0) = T_0 + y'^2 T_0^2$ with $p' = 2$, $s = 1$, $b'_1 = 0$, and
$Q_1(T_0) = y'^2 T_0^2$. -/
noncomputable def gPoly : LiftPolyRing := tVar + MvPolynomial.C (yApprox ^ 2) * tVar ^ 2

/-- Jacobian minor $s' = \partial g_1 / \partial T_0 = 1 + 2 y'^2 T_0 \in 1 + (T_0)$. -/
noncomputable def sPrimePoly : LiftPolyRing := 1 + MvPolynomial.C (2 * yApprox ^ 2) * tVar

/-- Multiplier $s'' = 1 + (4 y' - X_1) y' T_0 + 2 d' y'^2 T_0^2 \in 1 + (T_0)$ satisfying
$P'(y' + d' y' T_0) \equiv d' s'' \pmod{d^3}$. -/
noncomputable def sDoublePrimePoly : LiftPolyRing :=
  1 + MvPolynomial.C ((4 * yApprox - xOne) * yApprox) * tVar +
    MvPolynomial.C (2 * dPrimeElem * yApprox ^ 2) * tVar ^ 2

/-- Localizing element $s s' s'' = s' s'' \in A[Y'_0, T_0]$ (since $s = 1$). -/
noncomputable def locDenomPoly : LiftPolyRing := sPrimePoly * sDoublePrimePoly

/-- Image $I(Y'_0) \subset A[Y'_0, T_0]$ of the defining ideal $I \subset A[Y_0]$ under
$Y_0 \mapsto Y'_0$. -/
noncomputable def liftedSourceIdeal : Ideal LiftPolyRing :=
  Ideal.span
    {yPrimeVar * (yPrimeVar - MvPolynomial.C xOne),
      MvPolynomial.C (xZero ^ 3) * (yPrimeVar - MvPolynomial.C xOne),
      MvPolynomial.C xOne * (yPrimeVar - MvPolynomial.C xOne)}

/-- Un-repaired defining ideal $(I(Y'_0), h_0, g_1) \subset A[Y'_0, T_0]$ including $I(Y'_0)$. -/
noncomputable def literalIdeal : Ideal LiftPolyRing := liftedSourceIdeal ⊔ Ideal.span {hPoly, gPoly}

/-- Repaired defining ideal $(h_0, g_1) \subset A[Y'_0, T_0]$ omitting $I(Y'_0)$. -/
noncomputable def repairedIdeal : Ideal LiftPolyRing := Ideal.span {hPoly, gPoly}

/-- Un-repaired localization
$D_{\mathrm{lit}} = (A[Y'_0, T_0] / (I(Y'_0), h_0, g_1))_{s s' s''}$. -/
abbrev LiteralD : Type := Localization.Away (Ideal.Quotient.mk literalIdeal locDenomPoly)

/-- Repaired localization $D_{\mathrm{rep}} = (A[Y'_0, T_0] / (h_0, g_1))_{s s' s''}$. -/
abbrev RepairedD : Type := Localization.Away (Ideal.Quotient.mk repairedIdeal locDenomPoly)

/-! ### 4. Modulo-`d^3` factorization, non-existence of a lift on `D_lit`, and repair on `D_rep` -/

/-- Quotient ring $\bar A = \bar A' = A / (d^3)$ modulo $d^3 = X_0^{18}$. -/
abbrev ModDCubeRing : Type := CounterexampleBaseRing ⧸ Ideal.span {dElem ^ 3}

/-- Base change $\bar B = \bar A \otimes_A B$. -/
abbrev ModDCubeB : Type := ModDCubeRing ⊗[CounterexampleBaseRing] SourceAlgebra

/-- Base change $\bar D_{\mathrm{lit}} = \bar A \otimes_A D_{\mathrm{lit}}$. -/
abbrev ModDCubeLiteralD : Type := ModDCubeRing ⊗[CounterexampleBaseRing] LiteralD

private noncomputable def embedBasePolyToLiftPoly :
    BasePolyRing →ₐ[CounterexampleBaseRing] LiftPolyRing :=
  MvPolynomial.aeval fun _ : Fin 1 ↦ yPrimeVar

private lemma sourceIdeal_map_le_literalIdeal :
    sourceIdeal ≤ RingHom.ker
      ((Ideal.Quotient.mkₐ CounterexampleBaseRing literalIdeal).comp embedBasePolyToLiftPoly) := by
  rw [sourceIdeal, Ideal.span_le]; intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mem_sup_left (Ideal.subset_span ?_)
  rcases hp with rfl | rfl | rfl
  · simp [embedBasePolyToLiftPoly, genFPrime, yVar]
  · simp [embedBasePolyToLiftPoly, genF, yVar]
  · simp [embedBasePolyToLiftPoly, genF3, yVar]

private noncomputable def sourceToLiteralD :
    SourceAlgebra →ₐ[CounterexampleBaseRing] LiteralD :=
  (IsScalarTower.toAlgHom CounterexampleBaseRing (LiftPolyRing ⧸ literalIdeal) LiteralD).comp
    (Ideal.Quotient.liftₐ sourceIdeal
      ((Ideal.Quotient.mkₐ CounterexampleBaseRing literalIdeal).comp embedBasePolyToLiftPoly)
      fun _ hp ↦ sourceIdeal_map_le_literalIdeal hp)

private noncomputable def evalLiftAtModDCube :
    LiftPolyRing →ₐ[CounterexampleBaseRing] ModDCubeRing :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    if i = 0 then Ideal.Quotient.mk (Ideal.span {dElem ^ 3}) xOne else 0

private lemma literalIdeal_le_ker_evalLiftAtModDCube :
    literalIdeal ≤ RingHom.ker evalLiftAtModDCube := by
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hp with rfl | rfl | rfl <;> simp [evalLiftAtModDCube, yPrimeVar]
  · intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hp with rfl | rfl
    · have h0 : evalLiftAtModDCube hPoly =
          -(Ideal.Quotient.mk (Ideal.span {dElem ^ 3}) dElem) ^ 3 := by
        simp [evalLiftAtModDCube, hPoly, yPrimeVar, tVar, yApprox]
      rw [h0, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), neg_zero]
    · simp [evalLiftAtModDCube, gPoly, tVar]

private noncomputable def quotLiteralToModDCube :
    (LiftPolyRing ⧸ literalIdeal) →ₐ[CounterexampleBaseRing] ModDCubeRing :=
  Ideal.Quotient.liftₐ literalIdeal evalLiftAtModDCube
    fun _ hp ↦ literalIdeal_le_ker_evalLiftAtModDCube hp

private lemma quotLiteralToModDCube_mk (p : LiftPolyRing) :
    quotLiteralToModDCube (Ideal.Quotient.mk literalIdeal p) = evalLiftAtModDCube p := rfl

private lemma isUnit_quotLiteralToModDCube_denom :
    IsUnit (quotLiteralToModDCube (Ideal.Quotient.mk literalIdeal locDenomPoly)) := by
  have h1 : quotLiteralToModDCube (Ideal.Quotient.mk literalIdeal locDenomPoly) = 1 := by
    rw [quotLiteralToModDCube_mk]
    simp [evalLiftAtModDCube, locDenomPoly, sPrimePoly, sDoublePrimePoly, tVar]
  exact h1 ▸ isUnit_one

private noncomputable def literalDToModDCube :
    LiteralD →ₐ[CounterexampleBaseRing] ModDCubeRing :=
  IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk literalIdeal locDenomPoly)
    isUnit_quotLiteralToModDCube_denom

/-- Modulo $d^3 = X_0^{18}$, the reduction $\bar v : \bar B \to_{\bar A} \bar A'$ factors
through $\bar D_{\mathrm{lit}} = \bar A \otimes_A D_{\mathrm{lit}}$ via
$\bar\omega : \bar D_{\mathrm{lit}} \to_{\bar A} \bar A'$ sending
$Y'_0 \mapsto \overline{X_1}$ and $T_0 \mapsto 0$. -/
theorem exists_mod_dCube_factorization_literalD :
    ∃ (ιBar : ModDCubeB →ₐ[ModDCubeRing] ModDCubeLiteralD)
      (ωBar : ModDCubeLiteralD →ₐ[ModDCubeRing] ModDCubeRing),
      ωBar.comp ιBar =
        Algebra.TensorProduct.lift (Algebra.ofId ModDCubeRing ModDCubeRing)
          ((Ideal.Quotient.mkₐ CounterexampleBaseRing (Ideal.span {dElem ^ 3})).comp sourceMor)
          fun _ _ ↦ Commute.all _ _ := by
  refine ⟨Algebra.TensorProduct.map (AlgHom.id ModDCubeRing ModDCubeRing) sourceToLiteralD,
    Algebra.TensorProduct.lift (Algebra.ofId ModDCubeRing ModDCubeRing) literalDToModDCube
      fun _ _ ↦ Commute.all _ _, ?_⟩
  refine Algebra.TensorProduct.ext' fun r b ↦ ?_
  have hrb : r ⊗ₜ[CounterexampleBaseRing] b =
      r • ((1 : ModDCubeRing) ⊗ₜ[CounterexampleBaseRing] b) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hrb, map_smul, map_smul]; congr 1; clear r hrb
  simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, Ideal.Quotient.mkₐ_eq_mk]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  let lhs : BasePolyRing →ₐ[CounterexampleBaseRing] ModDCubeRing :=
    literalDToModDCube.comp
      (sourceToLiteralD.comp (Ideal.Quotient.mkₐ CounterexampleBaseRing sourceIdeal))
  let rhs : BasePolyRing →ₐ[CounterexampleBaseRing] ModDCubeRing :=
    ((Ideal.Quotient.mkₐ CounterexampleBaseRing (Ideal.span {dElem ^ 3})).comp sourceMor).comp
      (Ideal.Quotient.mkₐ CounterexampleBaseRing sourceIdeal)
  suffices lhs = rhs by exact DFunLike.congr_fun this p
  refine MvPolynomial.algHom_ext fun i ↦ ?_; fin_cases i
  simp only [lhs, rhs, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    sourceToLiteralD, IsScalarTower.coe_toAlgHom', literalDToModDCube,
    IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, sourceMor]
  erw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
  simp [embedBasePolyToLiftPoly, evalLiftAtModDCube, evalAtXOne, yPrimeVar]

/-- **Part 1 counterexample theorem**: there does not exist any $A$-algebra homomorphism
$\omega : D_{\mathrm{lit}} \to_A A'$ on the un-repaired ring
$D_{\mathrm{lit}} = (A[Y'_0, T_0] / (I(Y'_0), h_0, g_1))_{s s' s''}$
(and in particular $\bar\omega$ cannot lift to an $A$-algebra homomorphism
$D_{\mathrm{lit}} \to A'$). -/
theorem not_exists_algHom_literalD :
    ¬ Nonempty (LiteralD →ₐ[CounterexampleBaseRing] CounterexampleBaseRing) := by
  rintro ⟨ω⟩
  let toLit : LiftPolyRing →ₐ[CounterexampleBaseRing] LiteralD :=
    (IsScalarTower.toAlgHom CounterexampleBaseRing (LiftPolyRing ⧸ literalIdeal) LiteralD).comp
      (Ideal.Quotient.mkₐ CounterexampleBaseRing literalIdeal)
  let a : CounterexampleBaseRing := ω (toLit yPrimeVar)
  let τ : CounterexampleBaseRing := ω (toLit tVar)
  have htoLitC (r : CounterexampleBaseRing) : ω (toLit (MvPolynomial.C r)) = r := ω.commutes r
  have hAnnZero :
      ω (toLit (MvPolynomial.C (xZero ^ 3) * (yPrimeVar - MvPolynomial.C xOne))) = 0 := by
    have hq : Ideal.Quotient.mk literalIdeal
        (MvPolynomial.C (xZero ^ 3) * (yPrimeVar - MvPolynomial.C xOne)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hq, map_zero, map_zero]
  have hProd : xZero ^ 3 * (a - xOne) = 0 := by
    simpa only [map_mul, map_sub, htoLitC, a] using hAnnZero
  have ha : a = xOne :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left
      (pow_ne_zero 3 (MvPowerSeries.prime_X ℚ (σ := Fin 2) 0).ne_zero))
  have hhZero : ω (toLit hPoly) = 0 := by
    have hq : Ideal.Quotient.mk literalIdeal hPoly = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hq, map_zero, map_zero]
  have hRel : (a - yApprox) - (dPrimeElem * yApprox) * τ = 0 := by
    rw [hPoly] at hhZero; simpa only [map_sub, map_mul, htoLitC, a, τ] using hhZero
  have hPow : -(xZero ^ 18) = MvPowerSeries.X (R := ℚ) (1 : Fin 2) * (xOne * yApprox * τ) := by
    have h1 : -(xZero ^ 6) ^ 3 = xOne ^ 2 * yApprox * τ := by
      rw [ha, dPrimeElem, show xOne - yApprox = -(xZero ^ 6) ^ 3 by simp [yApprox, dElem]] at hRel
      exact sub_eq_zero.mp hRel
    calc
      -(xZero ^ 18) = -(xZero ^ 6) ^ 3 := by ring
      _ = xOne ^ 2 * yApprox * τ := h1
      _ = MvPowerSeries.X (R := ℚ) (1 : Fin 2) * (xOne * yApprox * τ) := by
        simp only [xOne, sq, mul_assoc]
  have hCoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 18)) hPow
  have hLHS : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 18) (-(xZero ^ 18)) = (-1 : ℚ) := by
    rw [map_neg, xZero, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same]
  have hRHS : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 18)
      (MvPowerSeries.X (R := ℚ) (1 : Fin 2) * (xOne * yApprox * τ)) = (0 : ℚ) := by
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Finsupp.single_le_iff]; simp)
  rw [hLHS, hRHS] at hCoeff; norm_num at hCoeff

private noncomputable def evalLiftAtRepaired :
    LiftPolyRing →ₐ[CounterexampleBaseRing] CounterexampleBaseRing :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then yApprox else 0

private lemma repairedIdeal_le_ker_evalLiftAtRepaired :
    repairedIdeal ≤ RingHom.ker evalLiftAtRepaired := by
  rw [repairedIdeal, Ideal.span_le]; intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hp with rfl | rfl <;> simp [evalLiftAtRepaired, hPoly, gPoly, yPrimeVar, tVar]

private noncomputable def quotRepairedToBase :
    (LiftPolyRing ⧸ repairedIdeal) →ₐ[CounterexampleBaseRing] CounterexampleBaseRing :=
  Ideal.Quotient.liftₐ repairedIdeal evalLiftAtRepaired
    fun _ hp ↦ repairedIdeal_le_ker_evalLiftAtRepaired hp

private lemma quotRepairedToBase_mk (p : LiftPolyRing) :
    quotRepairedToBase (Ideal.Quotient.mk repairedIdeal p) = evalLiftAtRepaired p := rfl

private lemma isUnit_quotRepairedToBase_denom :
    IsUnit (quotRepairedToBase (Ideal.Quotient.mk repairedIdeal locDenomPoly)) := by
  have h1 : quotRepairedToBase (Ideal.Quotient.mk repairedIdeal locDenomPoly) = 1 := by
    rw [quotRepairedToBase_mk]
    simp [evalLiftAtRepaired, locDenomPoly, sPrimePoly, sDoublePrimePoly, tVar]
  exact h1 ▸ isUnit_one

/-- **Part 1 positive repair theorem**: omitting $I(Y'_0)$ from the defining ideal of $D$ yields
$D_{\mathrm{rep}} = (A[Y'_0, T_0] / (h_0, g_1))_{s s' s''}$, which admits an $A$-algebra lift
$\omega : D_{\mathrm{rep}} \to_A A'$ sending $Y'_0 \mapsto y'$ and $T_0 \mapsto 0$
(lifting the mod-$d^3$ reduction $\bar\omega_{\mathrm{rep}}$). -/
theorem exists_algHom_repairedD_lift :
    ∃ ω : RepairedD →ₐ[CounterexampleBaseRing] CounterexampleBaseRing,
      ω (algebraMap (LiftPolyRing ⧸ repairedIdeal) RepairedD
          (Ideal.Quotient.mk repairedIdeal yPrimeVar)) = yApprox ∧
        ω (algebraMap (LiftPolyRing ⧸ repairedIdeal) RepairedD
          (Ideal.Quotient.mk repairedIdeal tVar)) = 0 ∧
        Ideal.Quotient.mk (Ideal.span {dElem ^ 3})
          (ω (algebraMap (LiftPolyRing ⧸ repairedIdeal) RepairedD
            (Ideal.Quotient.mk repairedIdeal yPrimeVar))) =
          Ideal.Quotient.mk (Ideal.span {dElem ^ 3}) xOne := by
  refine ⟨IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk repairedIdeal locDenomPoly)
    isUnit_quotRepairedToBase_denom, ?_, ?_, ?_⟩
  · rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [quotRepairedToBase_mk, evalLiftAtRepaired, yPrimeVar]
  · rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [quotRepairedToBase_mk, evalLiftAtRepaired, tVar]
  · rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change Ideal.Quotient.mk (Ideal.span {dElem ^ 3})
      (quotRepairedToBase (Ideal.Quotient.mk repairedIdeal yPrimeVar)) =
      Ideal.Quotient.mk (Ideal.span {dElem ^ 3}) xOne
    rw [quotRepairedToBase_mk, Ideal.Quotient.eq]
    exact (show evalLiftAtRepaired yPrimeVar - xOne = dElem ^ 3 by
      simp [evalLiftAtRepaired, yPrimeVar, yApprox]) ▸ Ideal.subset_span rfl

/-! ### 5. Characteristic-2 base ring for omitted `γ ∈ H_{B/A}` counterexamples -/

/-- The 2-dimensional formal power series ring
$A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$ over $\mathbb{F}_2 = \mathrm{ZMod}\, 2$. -/
abbrev CharTwoBaseRing : Type := MvPowerSeries (Fin 2) (ZMod 2)

/-- First coordinate variable $X_0 \in \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$. -/
noncomputable def xZeroCharTwo : CharTwoBaseRing := MvPowerSeries.X 0

/-- Second coordinate variable $\gamma = X_1 \in \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$. -/
noncomputable def xOneCharTwo : CharTwoBaseRing := MvPowerSeries.X 1

private lemma charP_charTwoBaseRing : CharP CharTwoBaseRing 2 :=
  charP_of_injective_ringHom (Function.LeftInverse.injective MvPowerSeries.constantCoeff_C) 2

/-- The characteristic-$2$ base ring $A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$ is a
2-dimensional regular, Cohen–Macaulay, Noetherian, Henselian local ring of characteristic $2$,
with regular sequence $(X_0, X_1)$ and regular non-unit parameter
$\gamma = X_1 \in \mathfrak{m}_A$. -/
theorem charTwoBaseRing_properties :
    CharP CharTwoBaseRing 2 ∧
      IsLocalRing CharTwoBaseRing ∧
      IsNoetherianRing CharTwoBaseRing ∧
      IsRegularLocalRing CharTwoBaseRing ∧
      TauCeti.Ring.IsCohenMacaulay CharTwoBaseRing ∧
      HenselianLocalRing CharTwoBaseRing ∧
      ringKrullDim CharTwoBaseRing = 2 ∧
      IsRegular xZeroCharTwo ∧
      IsRegular xOneCharTwo ∧
      xOneCharTwo ∈ IsLocalRing.maximalIdeal CharTwoBaseRing ∧
      xOneCharTwo ∉ Ideal.span {xZeroCharTwo} := by
  have hReg : IsRegularLocalRing CharTwoBaseRing :=
    MvPowerSeries.isRegularLocalRing_of_field (ZMod 2) (Fin 2)
  exact ⟨charP_charTwoBaseRing, inferInstance, inferInstance, hReg, inferInstance,
    henselianLocalRing_mvPowerSeries_two_of_field (ZMod 2),
    MvPowerSeries.ringKrullDim_fin_of_field (ZMod 2) 2,
    isRegular_iff_ne_zero.mpr (MvPowerSeries.prime_X (ZMod 2) (σ := Fin 2) 0).ne_zero,
    isRegular_iff_ne_zero.mpr (MvPowerSeries.prime_X (ZMod 2) (σ := Fin 2) 1).ne_zero,
    MvPowerSeries.X_mem_maximalIdeal (ZMod 2) (1 : Fin 2),
    MvPowerSeries.X_notMem_span_X_of_ne (by decide : (1 : Fin 2) ≠ 0)⟩

private lemma pderiv_sq_eq_zero_of_charTwo {σ : Type*} (j : σ)
    (p : MvPolynomial σ CharTwoBaseRing) :
    MvPolynomial.pderiv j (p ^ 2) = 0 := by
  have _ : CharP CharTwoBaseRing 2 := charP_charTwoBaseRing
  have _ : CharP (MvPolynomial σ CharTwoBaseRing) 2 :=
    charP_of_injective_ringHom (MvPolynomial.C_injective σ CharTwoBaseRing) 2
  have h2 : (2 : MvPolynomial σ CharTwoBaseRing) = 0 := by
    change ((2 : ℕ) : MvPolynomial σ CharTwoBaseRing) = 0
    exact CharP.cast_eq_zero (MvPolynomial σ CharTwoBaseRing) 2
  rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; rw [← two_mul, h2, zero_mul]

/-! ### 6. Counterexample to standalone Lemma 3 (2) without `γ ∈ H_{B/A}` -/

/-- Two-variable polynomial ring $A[Y_0, Y_1]$ over
$A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$. -/
abbrev CharTwoPolyTwo : Type := MvPolynomial (Fin 2) CharTwoBaseRing

/-- Defining ideal $I_2 = (Y_0^4, Y_0^2 Y_1^2) \subset A[Y_0, Y_1]$. -/
noncomputable def conormalCounterexampleIdeal : Ideal CharTwoPolyTwo :=
  Ideal.span {(MvPolynomial.X 0 : CharTwoPolyTwo) ^ 4,
    (MvPolynomial.X 0 : CharTwoPolyTwo) ^ 2 * (MvPolynomial.X 1 : CharTwoPolyTwo) ^ 2}

/-- Quotient $A$-algebra $B_2 = A[Y_0, Y_1] / (Y_0^4, Y_0^2 Y_1^2)$. -/
abbrev ConormalCounterexampleAlg : Type := CharTwoPolyTwo ⧸ conormalCounterexampleIdeal

/-- Localization $(B_2)_\gamma$ away from $\gamma = X_1$. -/
abbrev ConormalCounterexampleLoc : Type :=
  Localization.Away (algebraMap CharTwoBaseRing ConormalCounterexampleAlg xOneCharTwo)

private lemma kaehlerD_eq_zero_of_pderiv_eq_zero {σ : Type*} {p : MvPolynomial σ CharTwoBaseRing}
    (hp : ∀ j : σ, MvPolynomial.pderiv j p = 0) :
    KaehlerDifferential.D CharTwoBaseRing (MvPolynomial σ CharTwoBaseRing) p = 0 := by
  apply (KaehlerDifferential.mvPolynomialBasis CharTwoBaseRing σ).repr.injective
  rw [map_zero]; ext j
  rw [KaehlerDifferential.mvPolynomialBasis_repr_apply, hp j, Finsupp.coe_zero, Pi.zero_apply]

/-- Over $A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$, the differential module of
$B_2 = A[Y_0, Y_1]/(Y_0^4, Y_0^2 Y_1^2)$ localized at $\gamma = X_1$ is free over $(B_2)_\gamma$
(both as $\Omega_{(B_2)_\gamma / A}$ and as $(B_2)_\gamma \otimes_{B_2} \Omega_{B_2/A}$ and
`LocalizedModule`). -/
theorem free_kaehlerDifferential_conormalCounterexampleLoc :
    Module.Free ConormalCounterexampleLoc Ω[ConormalCounterexampleLoc⁄CharTwoBaseRing] ∧
      Module.Free ConormalCounterexampleLoc
        (ConormalCounterexampleLoc ⊗[ConormalCounterexampleAlg]
          Ω[ConormalCounterexampleAlg⁄CharTwoBaseRing]) ∧
      Module.Free ConormalCounterexampleLoc
        (LocalizedModule
          (Submonoid.powers (algebraMap CharTwoBaseRing ConormalCounterexampleAlg xOneCharTwo))
          Ω[ConormalCounterexampleAlg⁄CharTwoBaseRing]) := by
  let fKer := KaehlerDifferential.kerToTensor CharTwoBaseRing CharTwoPolyTwo
    ConormalCounterexampleAlg
  have hfKerZero : fKer = 0 := by
    have hSub : conormalCounterexampleIdeal ≤
        (LinearMap.ker fKer).map (Submodule.subtype _) := by
      change Ideal.span {(MvPolynomial.X 0 : CharTwoPolyTwo) ^ 4,
          (MvPolynomial.X 0 : CharTwoPolyTwo) ^ 2 * (MvPolynomial.X 1 : CharTwoPolyTwo) ^ 2} ≤ _
      rw [Ideal.span_le]; intro p hp
      have hpMemIdeal : p ∈ conormalCounterexampleIdeal := Ideal.subset_span hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have hpKer : p ∈ RingHom.ker (algebraMap CharTwoPolyTwo ConormalCounterexampleAlg) := by
        rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]; exact hpMemIdeal
      refine ⟨⟨p, hpKer⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (1 : ConormalCounterexampleAlg) ⊗ₜ[CharTwoPolyTwo]
        KaehlerDifferential.D CharTwoBaseRing CharTwoPolyTwo p = 0
      have hDp : KaehlerDifferential.D CharTwoBaseRing CharTwoPolyTwo p = 0 := by
        rcases hp with rfl | rfl
        · rw [show (MvPolynomial.X 0 : CharTwoPolyTwo) ^ 4 =
            ((MvPolynomial.X 0 : CharTwoPolyTwo) ^ 2) ^ 2 by ring]
          exact kaehlerD_eq_zero_of_pderiv_eq_zero fun j ↦ pderiv_sq_eq_zero_of_charTwo j _
        · rw [show (MvPolynomial.X 0 : CharTwoPolyTwo) ^ 2 * (MvPolynomial.X 1) ^ 2 =
            ((MvPolynomial.X 0 : CharTwoPolyTwo) * MvPolynomial.X 1) ^ 2 by ring]
          exact kaehlerD_eq_zero_of_pderiv_eq_zero fun j ↦ pderiv_sq_eq_zero_of_charTwo j _
      rw [hDp, tmul_zero]
    ext ⟨p, hp⟩
    have hpMem : p ∈ conormalCounterexampleIdeal := by
      rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at hp
    obtain ⟨y, hy, hyEq⟩ := hSub hpMem
    have hy' : y = ⟨p, hp⟩ := Subtype.ext hyEq
    rw [← hy', LinearMap.mem_ker.mp hy, LinearMap.zero_apply]
  have hCotZero : KaehlerDifferential.kerCotangentToTensor CharTwoBaseRing CharTwoPolyTwo
      ConormalCounterexampleAlg = 0 := by
    ext x; obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
    change fKer y = 0; rw [hfKerZero, LinearMap.zero_apply]
  have hSurjP : Function.Surjective
      (algebraMap CharTwoPolyTwo ConormalCounterexampleAlg) := Ideal.Quotient.mk_surjective
  have hBijB : Function.Bijective
      (KaehlerDifferential.mapBaseChange CharTwoBaseRing CharTwoPolyTwo
        ConormalCounterexampleAlg) := by
    refine ⟨?_, KaehlerDifferential.mapBaseChange_surjective _ _ _ hSurjP⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    have hz' : z ∈ LinearMap.range
        (KaehlerDifferential.kerCotangentToTensor CharTwoBaseRing CharTwoPolyTwo
          ConormalCounterexampleAlg) := by
      rw [KaehlerDifferential.range_kerCotangentToTensor _ _ _ hSurjP]; exact hz
    rwa [hCotZero, LinearMap.range_zero, Submodule.mem_bot] at hz'
  let bLocTensor : Module.Basis (Fin 2) ConormalCounterexampleLoc
      (ConormalCounterexampleLoc ⊗[ConormalCounterexampleAlg]
        Ω[ConormalCounterexampleAlg⁄CharTwoBaseRing]) :=
    (((KaehlerDifferential.mvPolynomialBasis CharTwoBaseRing (Fin 2)).baseChange
      ConormalCounterexampleAlg).map (LinearEquiv.ofBijective _ hBijB)).baseChange
      ConormalCounterexampleLoc
  have _ : Algebra.FormallySmooth ConormalCounterexampleAlg ConormalCounterexampleLoc :=
    Algebra.FormallySmooth.of_isLocalization
      (Submonoid.powers (algebraMap CharTwoBaseRing ConormalCounterexampleAlg xOneCharTwo))
  have _ : Algebra.FormallyUnramified ConormalCounterexampleAlg ConormalCounterexampleLoc :=
    Algebra.FormallyUnramified.of_isLocalization
      (Submonoid.powers (algebraMap CharTwoBaseRing ConormalCounterexampleAlg xOneCharTwo))
  have hInjLoc : Function.Injective
      (KaehlerDifferential.mapBaseChange CharTwoBaseRing ConormalCounterexampleAlg
        ConormalCounterexampleLoc) :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (Algebra.H1Cotangent.exact_δ_mapBaseChange _ _ _)).mpr (Subsingleton.elim _ _)
  have hSurjLoc : Function.Surjective
      (KaehlerDifferential.mapBaseChange CharTwoBaseRing ConormalCounterexampleAlg
        ConormalCounterexampleLoc) := by
    rw [← LinearMap.range_eq_top, KaehlerDifferential.range_mapBaseChange,
      Subsingleton.elim (KaehlerDifferential.map CharTwoBaseRing ConormalCounterexampleAlg
        ConormalCounterexampleLoc ConormalCounterexampleLoc) 0, LinearMap.ker_zero]
  exact ⟨Module.Free.of_basis (bLocTensor.map (LinearEquiv.ofBijective _ ⟨hInjLoc, hSurjLoc⟩)),
    Module.Free.of_basis bLocTensor,
    Module.Free.of_basis (bLocTensor.map (LocalizedModule.equivTensorProduct _ _).symm)⟩

/-- Four-variable polynomial ring $A[Y_0, Y_1, Y_2, Y_3]$ over
$A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$. -/
abbrev CharTwoPolyFour : Type := MvPolynomial (Fin 4) CharTwoBaseRing

/-- Extended ideal $I'_2 = (I_2, Y_2, Y_3) = (Y_0^4, Y_0^2 Y_1^2, Y_2, Y_3)$ in
$A[Y_0, Y_1, Y_2, Y_3]$. -/
noncomputable def extendedConormalIdeal : Ideal CharTwoPolyFour :=
  Ideal.span {(MvPolynomial.X 0 : CharTwoPolyFour) ^ 4,
    (MvPolynomial.X 0 : CharTwoPolyFour) ^ 2 * (MvPolynomial.X 1 : CharTwoPolyFour) ^ 2,
    MvPolynomial.X 2, MvPolynomial.X 3}

/-- Quotient $A$-algebra $A[Y_0, Y_1, Y_2, Y_3] / I'_2$. -/
abbrev ExtendedConormalAlg : Type := CharTwoPolyFour ⧸ extendedConormalIdeal

/-- Localization $(A[Y_0, Y_1, Y_2, Y_3] / I'_2)_\gamma$ away from $\gamma = X_1$. -/
abbrev ExtendedConormalLoc : Type :=
  Localization.Away (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo)

private noncomputable def polyFourToPolyTwo :
    CharTwoPolyFour →ₐ[CharTwoBaseRing] CharTwoPolyTwo :=
  MvPolynomial.aeval fun i : Fin 4 ↦
    if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else 0

private noncomputable def polyTwoToPolyFour :
    CharTwoPolyTwo →ₐ[CharTwoBaseRing] CharTwoPolyFour :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1

/-- Canonical $A$-algebra isomorphism $A[Y_0, Y_1, Y_2, Y_3] / I'_2 \simeq_A B_2$ sending
$Y_2, Y_3 \mapsto 0$. -/
noncomputable def extendedConormalAlgEquiv :
    ExtendedConormalAlg ≃ₐ[CharTwoBaseRing] ConormalCounterexampleAlg := by
  let fBase : CharTwoPolyFour →ₐ[CharTwoBaseRing] ConormalCounterexampleAlg :=
    (Ideal.Quotient.mkₐ CharTwoBaseRing conormalCounterexampleIdeal).comp polyFourToPolyTwo
  let gBase : CharTwoPolyTwo →ₐ[CharTwoBaseRing] ExtendedConormalAlg :=
    (Ideal.Quotient.mkₐ CharTwoBaseRing extendedConormalIdeal).comp polyTwoToPolyFour
  have hfKer : extendedConormalIdeal ≤ RingHom.ker fBase := by
    change Ideal.span _ ≤ _; rw [Ideal.span_le]; intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [show polyFourToPolyTwo ((MvPolynomial.X 0 : CharTwoPolyFour) ^ 4) =
        (MvPolynomial.X 0 : CharTwoPolyTwo) ^ 4 by simp [polyFourToPolyTwo]]
      exact Ideal.subset_span (by simp)
    · rw [show polyFourToPolyTwo ((MvPolynomial.X 0 : CharTwoPolyFour) ^ 2 *
        (MvPolynomial.X 1) ^ 2) = (MvPolynomial.X 0 : CharTwoPolyTwo) ^ 2 *
        (MvPolynomial.X 1) ^ 2 by simp [polyFourToPolyTwo]]
      exact Ideal.subset_span (by simp)
    · simp [polyFourToPolyTwo]
    · simp [polyFourToPolyTwo]
  have hgKer : conormalCounterexampleIdeal ≤ RingHom.ker gBase := by
    change Ideal.span _ ≤ _; rw [Ideal.span_le]; intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rcases hp with rfl | rfl
    · rw [show polyTwoToPolyFour ((MvPolynomial.X 0 : CharTwoPolyTwo) ^ 4) =
        (MvPolynomial.X 0 : CharTwoPolyFour) ^ 4 by simp [polyTwoToPolyFour]]
      exact Ideal.subset_span (by simp)
    · rw [show polyTwoToPolyFour ((MvPolynomial.X 0 : CharTwoPolyTwo) ^ 2 *
        (MvPolynomial.X 1) ^ 2) = (MvPolynomial.X 0 : CharTwoPolyFour) ^ 2 *
        (MvPolynomial.X 1) ^ 2 by simp [polyTwoToPolyFour]]
      exact Ideal.subset_span (by simp)
  let f := Ideal.Quotient.liftₐ extendedConormalIdeal fBase fun _ hp ↦ hfKer hp
  let g := Ideal.Quotient.liftₐ conormalCounterexampleIdeal gBase fun _ hp ↦ hgKer hp
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext; intro b; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    let lhs := (f.comp g).comp (Ideal.Quotient.mkₐ CharTwoBaseRing conormalCounterexampleIdeal)
    let rhs := (AlgHom.id CharTwoBaseRing ConormalCounterexampleAlg).comp
      (Ideal.Quotient.mkₐ CharTwoBaseRing conormalCounterexampleIdeal)
    suffices lhs = rhs by exact DFunLike.congr_fun this p
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change fBase (polyTwoToPolyFour (MvPolynomial.X i)) =
      Ideal.Quotient.mk conormalCounterexampleIdeal (MvPolynomial.X i)
    fin_cases i <;> simp [fBase, polyTwoToPolyFour, polyFourToPolyTwo]
  · apply AlgHom.ext; intro b; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    let lhs := (g.comp f).comp (Ideal.Quotient.mkₐ CharTwoBaseRing extendedConormalIdeal)
    let rhs := (AlgHom.id CharTwoBaseRing ExtendedConormalAlg).comp
      (Ideal.Quotient.mkₐ CharTwoBaseRing extendedConormalIdeal)
    suffices lhs = rhs by exact DFunLike.congr_fun this p
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change gBase (polyFourToPolyTwo (MvPolynomial.X i)) =
      Ideal.Quotient.mk extendedConormalIdeal (MvPolynomial.X i)
    fin_cases i
    · simp [gBase, polyFourToPolyTwo, polyTwoToPolyFour]
    · simp [gBase, polyFourToPolyTwo, polyTwoToPolyFour]
    · symm; rw [show gBase (polyFourToPolyTwo _) = 0 by simp [gBase, polyFourToPolyTwo],
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · symm; rw [show gBase (polyFourToPolyTwo _) = 0 by simp [gBase, polyFourToPolyTwo],
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)

/-- Canonical $A$-algebra isomorphism $(A[Y_0, Y_1, Y_2, Y_3] / I'_2)_\gamma \simeq_A (B_2)_\gamma$
identifying the localized base rings at $\gamma = X_1$. -/
noncomputable def extendedConormalLocEquiv :
    ExtendedConormalLoc ≃ₐ[CharTwoBaseRing] ConormalCounterexampleLoc := by
  let s₁ := algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo
  let s₂ := algebraMap CharTwoBaseRing ConormalCounterexampleAlg xOneCharTwo
  let φ₁ : ExtendedConormalAlg →ₐ[CharTwoBaseRing] ConormalCounterexampleLoc :=
    (IsScalarTower.toAlgHom CharTwoBaseRing ConormalCounterexampleAlg
      ConormalCounterexampleLoc).comp extendedConormalAlgEquiv.toAlgHom
  let φ₂ : ConormalCounterexampleAlg →ₐ[CharTwoBaseRing] ExtendedConormalLoc :=
    (IsScalarTower.toAlgHom CharTwoBaseRing ExtendedConormalAlg
      ExtendedConormalLoc).comp extendedConormalAlgEquiv.symm.toAlgHom
  have hs₁ : IsUnit (φ₁ s₁) := by
    have hEq : φ₁ s₁ = algebraMap ConormalCounterexampleAlg ConormalCounterexampleLoc s₂ := by
      simp only [φ₁, s₁, s₂, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.commutes, IsScalarTower.coe_toAlgHom']
    exact hEq ▸ IsLocalization.Away.algebraMap_isUnit s₂
  have hs₂ : IsUnit (φ₂ s₂) := by
    have hEq : φ₂ s₂ = algebraMap ExtendedConormalAlg ExtendedConormalLoc s₁ := by
      simp only [φ₂, s₁, s₂, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.commutes, IsScalarTower.coe_toAlgHom']
    exact hEq ▸ IsLocalization.Away.algebraMap_isUnit s₁
  let f : ExtendedConormalLoc →ₐ[CharTwoBaseRing] ConormalCounterexampleLoc :=
    IsLocalization.Away.liftAlgHom s₁ hs₁
  let g : ConormalCounterexampleLoc →ₐ[CharTwoBaseRing] ExtendedConormalLoc :=
    IsLocalization.Away.liftAlgHom s₂ hs₂
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext; intro z
    refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers s₂) ?_) z
    refine RingHom.ext fun b ↦ ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      AlgHom.coe_comp, f, g, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [φ₁, φ₂]
  · apply AlgHom.ext; intro z
    refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers s₁) ?_) z
    refine RingHom.ext fun b ↦ ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      AlgHom.coe_comp, f, g, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [φ₁, φ₂]

private def CharTwoResidueField : Type := FractionRing (PowerSeries (ZMod 2))

private noncomputable instance instFieldCharTwoResidueField : Field CharTwoResidueField :=
  inferInstanceAs (Field (FractionRing (PowerSeries (ZMod 2))))

private noncomputable def charTwoToPowerSeries : CharTwoBaseRing →+* PowerSeries (ZMod 2) :=
  (PowerSeries.map (MvPowerSeries.isEmptyEquiv (Fin 0) (ZMod 2)).toRingHom).comp
    ((MvPowerSeries.finSuccEquiv (ZMod 2) 0).toRingHom.comp
      (PowerSeries.constantCoeff.comp (MvPowerSeries.finSuccEquiv (ZMod 2) 1).toRingHom))

private lemma charTwoToPowerSeries_xOne :
    charTwoToPowerSeries xOneCharTwo = PowerSeries.X := by
  change PowerSeries.map (MvPowerSeries.isEmptyEquiv (Fin 0) (ZMod 2)).toRingHom
    (MvPowerSeries.finSuccEquiv (ZMod 2) 0
      (PowerSeries.constantCoeff
        (MvPowerSeries.finSuccEquiv (ZMod 2) 1 (MvPowerSeries.X (0 : Fin 1).succ)))) =
    PowerSeries.X
  rw [MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.constantCoeff_C,
    MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]

private noncomputable def fracToResidueEquiv :
    FractionRing (PowerSeries (ZMod 2)) ≃+* CharTwoResidueField :=
  RingEquiv.refl (FractionRing (PowerSeries (ZMod 2)))

private noncomputable def charTwoToFrac : CharTwoBaseRing →+* CharTwoResidueField :=
  fracToResidueEquiv.toRingHom.comp
    ((algebraMap (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2)))).comp
      charTwoToPowerSeries)

private lemma isUnit_charTwoToFrac_xOne : IsUnit (charTwoToFrac xOneCharTwo) := by
  have hNe : charTwoToFrac xOneCharTwo ≠ 0 := by
    rw [charTwoToFrac, RingHom.comp_apply, RingHom.comp_apply, charTwoToPowerSeries_xOne]
    exact (map_ne_zero_iff _ fracToResidueEquiv.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries (ZMod 2))
        (FractionRing (PowerSeries (ZMod 2))))).mpr PowerSeries.X_ne_zero)
  exact hNe.isUnit

private def GoodConormalDeg (m : Fin 4 →₀ ℕ) : Prop :=
  4 ≤ m 0 ∨ (2 ≤ m 0 ∧ 2 ≤ m 1) ∨ 1 ≤ m 2 ∨ 1 ≤ m 3

private noncomputable def conormalGenPoly : Fin 4 → CharTwoPolyFour
  | ⟨0, _⟩ => (MvPolynomial.X 0) ^ 4
  | ⟨1, _⟩ => (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2
  | ⟨2, _⟩ => MvPolynomial.X 2
  | ⟨3, _⟩ => MvPolynomial.X 3

private noncomputable def conormalTargetIdx : Fin 4 → (Fin 4 →₀ ℕ)
  | ⟨0, _⟩ => Finsupp.single 0 4
  | ⟨1, _⟩ => Finsupp.single 0 2 + Finsupp.single 1 2
  | ⟨2, _⟩ => Finsupp.single 2 1
  | ⟨3, _⟩ => Finsupp.single 3 1

private lemma conormalGenPoly_eq_monomial (j : Fin 4) :
    conormalGenPoly j = MvPolynomial.monomial (conormalTargetIdx j) 1 := by
  fin_cases j
  · simp [conormalGenPoly, conormalTargetIdx, MvPolynomial.X_pow_eq_monomial]
  · simp [conormalGenPoly, conormalTargetIdx, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial]
  · rfl
  · rfl

private lemma conormalTargetIdx_injective : Function.Injective conormalTargetIdx := by
  intro j k hjk
  have h0 := DFunLike.congr_fun hjk 0; have h1 := DFunLike.congr_fun hjk 1
  have h2 := DFunLike.congr_fun hjk 2; have h3 := DFunLike.congr_fun hjk 3
  fin_cases j <;> fin_cases k <;> simp [conormalTargetIdx] at h0 h1 h2 h3 ⊢

private lemma extendedConormalIdeal_eq_span_range :
    extendedConormalIdeal = Ideal.span (Set.range conormalGenPoly) := by
  change Ideal.span _ = Ideal.span _; congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [conormalGenPoly]

private lemma goodConormalDeg_of_mem_extendedConormalIdeal {x : CharTwoPolyFour}
    (hx : x ∈ extendedConormalIdeal) :
    ∀ m : Fin 4 →₀ ℕ, x.coeff m ≠ 0 → GoodConormalDeg m := by
  let S : Ideal CharTwoPolyFour :=
    { carrier := {p | ∀ m, p.coeff m ≠ 0 → GoodConormalDeg m}
      zero_mem' := fun m hm ↦ by simp at hm
      add_mem' := fun {p q} hp hq m hm ↦ by
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
        by_cases hpm : p.coeff m = 0
        · rw [hpm, zero_add] at hm; exact hq m hm
        · exact hp m hpm
      smul_mem' := fun p {q} hq m hm ↦ by
        rw [smul_eq_mul, MvPolynomial.coeff_mul] at hm
        obtain ⟨uv, huvMem, huvNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        have hqNe : q.coeff uv.2 ≠ 0 := right_ne_zero_of_mul huvNe
        have huvEq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huvMem
        have hle : ∀ k : Fin 4, uv.2 k ≤ m k := fun k ↦ by
          have hk := DFunLike.congr_fun huvEq k
          simp only [Finsupp.add_apply] at hk; omega
        rcases hq uv.2 hqNe with h0 | ⟨h0, h1⟩ | h2 | h3
        · exact Or.inl (le_trans h0 (hle 0))
        · exact Or.inr (Or.inl ⟨le_trans h0 (hle 0), le_trans h1 (hle 1)⟩)
        · exact Or.inr (Or.inr (Or.inl (le_trans h2 (hle 2))))
        · exact Or.inr (Or.inr (Or.inr (le_trans h3 (hle 3)))) }
  have hle : extendedConormalIdeal ≤ S := by
    rw [extendedConormalIdeal_eq_span_range, Ideal.span_le]
    rintro p ⟨j, rfl⟩ m hm
    change (conormalGenPoly j).coeff m ≠ 0 at hm
    rw [conormalGenPoly_eq_monomial, MvPolynomial.coeff_monomial] at hm
    have hmEq : conormalTargetIdx j = m := by
      by_contra hne; exact hm (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    rw [← hmEq]; fin_cases j
    · exact Or.inl (by simp [conormalTargetIdx])
    · exact Or.inr (Or.inl ⟨by simp [conormalTargetIdx], by simp [conormalTargetIdx]⟩)
    · exact Or.inr (Or.inr (Or.inl (by simp [conormalTargetIdx])))
    · exact Or.inr (Or.inr (Or.inr (by simp [conormalTargetIdx])))
  exact hle hx

private lemma coeff_conormalTargetIdx_mul (p : CharTwoPolyFour) {x : CharTwoPolyFour}
    (hx : x ∈ extendedConormalIdeal) (j : Fin 4) :
    (p * x).coeff (conormalTargetIdx j) =
      MvPolynomial.constantCoeff p * x.coeff (conormalTargetIdx j) := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.constantCoeff_eq]
  refine Finset.sum_eq_single (0, conormalTargetIdx j) ?_ ?_
  · intro uv huvMem huvNe
    by_cases hzx : x.coeff uv.2 = 0
    · rw [hzx, mul_zero]
    · exfalso; apply huvNe
      have hGood := goodConormalDeg_of_mem_extendedConormalIdeal hx uv.2 hzx
      have huvEq : uv.1 + uv.2 = conormalTargetIdx j := Finset.mem_antidiagonal.mp huvMem
      have hk (k : Fin 4) : uv.1 k + uv.2 k = conormalTargetIdx j k := by
        simpa using DFunLike.congr_fun huvEq k
      have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2; have hk3 := hk 3
      have hCoords : uv.1 0 = 0 ∧ uv.1 1 = 0 ∧ uv.1 2 = 0 ∧ uv.1 3 = 0 := by
        fin_cases j <;>
          simp only [conormalTargetIdx, Finsupp.add_apply, Finsupp.single_apply,
            Fin.reduceEq, ite_true, ite_false] at hk0 hk1 hk2 hk3 <;>
          rcases hGood with hG | ⟨hG0, hG1⟩ | hG | hG <;> omega
      have huv1Zero : uv.1 = 0 := by
        ext i; fin_cases i
        · exact hCoords.1
        · exact hCoords.2.1
        · exact hCoords.2.2.1
        · exact hCoords.2.2.2
      exact Prod.ext huv1Zero (by rwa [huv1Zero, zero_add] at huvEq)
  · intro hNotMem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hNotMem

private lemma constantCoeff_eq_zero_of_mem_extendedConormalIdeal {x : CharTwoPolyFour}
    (hx : x ∈ extendedConormalIdeal) : MvPolynomial.constantCoeff x = 0 := by
  rw [MvPolynomial.constantCoeff_eq]; by_contra hNe
  rcases goodConormalDeg_of_mem_extendedConormalIdeal hx 0 hNe with hG | ⟨hG0, _⟩ | hG | hG
  · simp at hG
  · simp at hG0
  · simp at hG
  · simp at hG

private lemma coeff_conormalTargetIdx_genPoly (j k : Fin 4) :
    (conormalGenPoly j).coeff (conormalTargetIdx k) = if j = k then 1 else 0 := by
  rw [conormalGenPoly_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hNe : conormalTargetIdx j ≠ conormalTargetIdx k :=
      fun h ↦ hjk (conormalTargetIdx_injective h)
    simp [hNe, hjk]

private noncomputable def polyFourToResidueField : CharTwoPolyFour →+* CharTwoResidueField :=
  charTwoToFrac.comp MvPolynomial.constantCoeff

private noncomputable def extendedAlgToResidueField :
    ExtendedConormalAlg →+* CharTwoResidueField :=
  Ideal.Quotient.lift extendedConormalIdeal polyFourToResidueField fun x hp ↦ by
    change charTwoToFrac (MvPolynomial.constantCoeff x) = 0
    rw [constantCoeff_eq_zero_of_mem_extendedConormalIdeal hp, map_zero]

private lemma isUnit_extendedAlgToResidueField_xOne :
    IsUnit (extendedAlgToResidueField
      (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo)) := by
  change IsUnit (charTwoToFrac
    (MvPolynomial.constantCoeff (MvPolynomial.C xOneCharTwo : CharTwoPolyFour)))
  rw [MvPolynomial.constantCoeff_C]; exact isUnit_charTwoToFrac_xOne

private noncomputable def extendedLocToResidueField :
    ExtendedConormalLoc →+* CharTwoResidueField :=
  IsLocalization.Away.lift (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo)
    isUnit_extendedAlgToResidueField_xOne

private noncomputable instance instAlgebraPolyFourResidueField :
    Algebra CharTwoPolyFour CharTwoResidueField := polyFourToResidueField.toAlgebra

private noncomputable instance instAlgebraExtendedAlgResidueField :
    Algebra ExtendedConormalAlg CharTwoResidueField := extendedAlgToResidueField.toAlgebra

private noncomputable instance instAlgebraExtendedLocResidueField :
    Algebra ExtendedConormalLoc CharTwoResidueField := extendedLocToResidueField.toAlgebra

private instance instIsScalarTowerPolyFourExtendedAlgResidueField :
    IsScalarTower CharTwoPolyFour ExtendedConormalAlg CharTwoResidueField :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private instance instIsScalarTowerExtendedAlgExtendedLocResidueField :
    IsScalarTower ExtendedConormalAlg ExtendedConormalLoc CharTwoResidueField :=
  IsScalarTower.of_algebraMap_eq fun b ↦
    (IsLocalization.Away.lift_eq
      (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo)
      isUnit_extendedAlgToResidueField_xOne b).symm

/-- **Part 2A counterexample theorem** (standalone Lemma 3 (2) without $\gamma \in H_{B/A}$):
over $A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$ with $\gamma = X_1$, even though
$\Omega_{(B_2)_\gamma / A}$ and $(\Omega_{B_2/A})_\gamma$ are free over $(B_2)_\gamma$, the
conormal module $(I'_2 / I'^2_2)_\gamma$ for
$I'_2 = (Y_0^4, Y_0^2 Y_1^2, Y_2, Y_3) \subset A[Y_0, Y_1, Y_2, Y_3]$ is **not** free over
$(A[Y_0, Y_1, Y_2, Y_3] / I'_2)_\gamma \simeq_A (B_2)_\gamma$. -/
theorem not_free_extendedConormalCotangent_loc :
    ¬ Module.Free ExtendedConormalLoc
        (ExtendedConormalLoc ⊗[ExtendedConormalAlg] extendedConormalIdeal.Cotangent) ∧
      ¬ Module.Free ExtendedConormalLoc
        (LocalizedModule
          (Submonoid.powers (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo))
          extendedConormalIdeal.Cotangent) := by
  have hNotFreeTensor : ¬ Module.Free ExtendedConormalLoc
      (ExtendedConormalLoc ⊗[ExtendedConormalAlg] extendedConormalIdeal.Cotangent) := by
    intro hFree
    let Mγ := ExtendedConormalLoc ⊗[ExtendedConormalAlg] extendedConormalIdeal.Cotangent
    have hGenMem (j : Fin 4) : conormalGenPoly j ∈ extendedConormalIdeal := by
      rw [extendedConormalIdeal_eq_span_range]; exact Ideal.subset_span ⟨j, rfl⟩
    let b : Fin 4 → Mγ := fun j ↦
      (1 : ExtendedConormalLoc) ⊗ₜ[ExtendedConormalAlg]
        extendedConormalIdeal.toCotangent ⟨conormalGenPoly j, hGenMem j⟩
    have hSpan : (⊤ : Submodule ExtendedConormalLoc Mγ) ≤
        Submodule.span ExtendedConormalLoc (Set.range b) := by
      intro z _
      refine TensorProduct.inductionOn z ?_ (fun u v hu hv ↦ Submodule.add_mem _ hu hv)
      intro s c
      obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective extendedConormalIdeal c
      have hxSpan : x ∈ Submodule.span CharTwoPolyFour (Set.range conormalGenPoly) := by
        rwa [← Ideal.span, ← extendedConormalIdeal_eq_span_range]
      obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun CharTwoPolyFour).mp hxSpan
      have hxSub : (⟨x, hx⟩ : extendedConormalIdeal) =
          ∑ j : Fin 4, cf j • ⟨conormalGenPoly j, hGenMem j⟩ := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using hcf.symm
      rw [hxSub, map_sum, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hTerm : s ⊗ₜ[ExtendedConormalAlg]
          extendedConormalIdeal.toCotangent (cf j • ⟨conormalGenPoly j, hGenMem j⟩) =
          (algebraMap ExtendedConormalAlg ExtendedConormalLoc
            (algebraMap CharTwoPolyFour ExtendedConormalAlg (cf j)) * s) • b j := by
        dsimp only [b]
        rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul ExtendedConormalAlg,
          ← TensorProduct.smul_tmul, ← algebraMap_smul ExtendedConormalLoc, smul_eq_mul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hTerm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hSurjComb : Function.Surjective (Finsupp.linearCombination ExtendedConormalLoc b) := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, top_le_iff.mp hSpan]
    have _ : Module.Finite ExtendedConormalLoc Mγ := Module.Finite.of_surjective _ hSurjComb
    have _ : Nontrivial ExtendedConormalLoc := extendedLocToResidueField.domain_nontrivial
    let ι := Module.Free.ChooseBasisIndex ExtendedConormalLoc Mγ
    let e : Module.Basis ι ExtendedConormalLoc Mγ :=
      Module.Free.chooseBasis ExtendedConormalLoc Mγ
    let phiIdeal : extendedConormalIdeal →ₗ[CharTwoPolyFour] (Fin 4 → CharTwoResidueField) :=
      { toFun := fun x k ↦ charTwoToFrac (x.1.coeff (conormalTargetIdx k))
        map_add' := fun x y ↦ by ext k; simp [AddMonoidAlgebra.coeff_add]
        map_smul' := fun p x ↦ by
          ext k
          change charTwoToFrac ((p * x.1).coeff (conormalTargetIdx k)) =
            polyFourToResidueField p * charTwoToFrac (x.1.coeff (conormalTargetIdx k))
          rw [coeff_conormalTargetIdx_mul p x.2 k, map_mul]; rfl }
    have hPhiIdealMul (x y : extendedConormalIdeal) : phiIdeal (x * y) = 0 := by
      have hxy : x * y = x.1 • y := Subtype.ext rfl
      rw [hxy, map_smul]
      have hx0 : polyFourToResidueField x.1 = 0 := by
        change charTwoToFrac (MvPolynomial.constantCoeff x.1) = 0
        rw [constantCoeff_eq_zero_of_mem_extendedConormalIdeal x.2, map_zero]
      change polyFourToResidueField x.1 • phiIdeal y = 0; rw [hx0, zero_smul]
    let phiCotP := Ideal.Cotangent.lift phiIdeal hPhiIdealMul
    let phiCot : extendedConormalIdeal.Cotangent →ₗ[ExtendedConormalAlg]
        (Fin 4 → CharTwoResidueField) :=
      { toFun := phiCotP
        map_add' := phiCotP.map_add
        map_smul' := fun bAlg c ↦ by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective bAlg
          rw [← Ideal.Quotient.algebraMap_eq,
            IsScalarTower.algebraMap_smul ExtendedConormalAlg p c, phiCotP.map_smul]; rfl }
    let phiLoc : Mγ →ₗ[ExtendedConormalLoc] (Fin 4 → CharTwoResidueField) :=
      (TensorProduct.isBaseChange ExtendedConormalAlg extendedConormalIdeal.Cotangent
        ExtendedConormalLoc).lift phiCot
    have hPhiLocB (j : Fin 4) : phiLoc (b j) = Pi.single j 1 := by
      change (TensorProduct.isBaseChange ExtendedConormalAlg extendedConormalIdeal.Cotangent
        ExtendedConormalLoc).lift phiCot
        (TensorProduct.mk ExtendedConormalAlg ExtendedConormalLoc
          extendedConormalIdeal.Cotangent 1
          (extendedConormalIdeal.toCotangent ⟨conormalGenPoly j, hGenMem j⟩)) =
        Pi.single j 1
      rw [IsBaseChange.lift_eq]
      change phiCotP (extendedConormalIdeal.toCotangent ⟨conormalGenPoly j, hGenMem j⟩) =
        Pi.single j 1
      rw [Ideal.Cotangent.lift_toCotangent]; ext k
      have hVal : phiIdeal ⟨conormalGenPoly j, hGenMem j⟩ k =
          charTwoToFrac ((conormalGenPoly j).coeff (conormalTargetIdx k)) := rfl
      rw [hVal, coeff_conormalTargetIdx_genPoly]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h ↦ hjk h.symm
        simp [hjk, hkj, Pi.single_eq_of_ne]
    let psi : (ι → CharTwoResidueField) →ₗ[CharTwoResidueField] (Fin 4 → CharTwoResidueField) :=
      Fintype.linearCombination CharTwoResidueField fun i ↦ phiLoc (e i)
    have hPsiSurj : Function.Surjective psi := by
      intro v
      refine ⟨fun i ↦ ∑ j : Fin 4,
          v j * algebraMap ExtendedConormalLoc CharTwoResidueField (e.repr (b j) i), ?_⟩
      change ∑ i : ι, (∑ j : Fin 4,
          v j * algebraMap ExtendedConormalLoc CharTwoResidueField (e.repr (b j) i)) •
          phiLoc (e i) = v
      calc
        ∑ i : ι, (∑ j : Fin 4,
            v j * algebraMap ExtendedConormalLoc CharTwoResidueField (e.repr (b j) i)) •
            phiLoc (e i)
          = ∑ i : ι, ∑ j : Fin 4,
              v j • (algebraMap ExtendedConormalLoc CharTwoResidueField (e.repr (b j) i) •
                phiLoc (e i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
        _ = ∑ j : Fin 4, v j • ∑ i : ι,
              algebraMap ExtendedConormalLoc CharTwoResidueField (e.repr (b j) i) •
                phiLoc (e i) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum.symm
        _ = ∑ j : Fin 4, v j • phiLoc (b j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
            have hLin : ∑ i : ι,
                algebraMap ExtendedConormalLoc CharTwoResidueField (e.repr (b j) i) •
                  phiLoc (e i) = phiLoc (∑ i : ι, (e.repr (b j) i) • e i) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [LinearMap.map_smul, IsScalarTower.algebraMap_smul]
            rw [hLin, e.sum_repr (b j)]
        _ = v := by ext k; simp [hPhiLocB, Pi.single_apply]
    have hCardLe : Fintype.card (Fin 4) ≤ Module.finrank ExtendedConormalLoc Mγ := by
      have hFinrank := LinearMap.finrank_le_finrank_of_surjective hPsiSurj
      rw [Module.finrank_pi, Module.finrank_pi] at hFinrank
      rwa [Module.finrank_eq_card_chooseBasisIndex]
    have hLinInd : LinearIndependent ExtendedConormalLoc b :=
      linearIndependent_of_top_le_span_of_card_le_finrank hSpan hCardLe
    let a₀ : ExtendedConormalAlg :=
      algebraMap CharTwoPolyFour ExtendedConormalAlg ((MvPolynomial.X 1) ^ 2)
    let a₁ : ExtendedConormalAlg :=
      algebraMap CharTwoPolyFour ExtendedConormalAlg (-((MvPolynomial.X 0) ^ 2))
    let r₀ : ExtendedConormalLoc := algebraMap ExtendedConormalAlg ExtendedConormalLoc a₀
    let r₁ : ExtendedConormalLoc := algebraMap ExtendedConormalAlg ExtendedConormalLoc a₁
    let coeffRel : Fin 4 → ExtendedConormalLoc
      | ⟨0, _⟩ => r₀
      | ⟨1, _⟩ => r₁
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 0
    have hRelZero : ∑ j : Fin 4, coeffRel j • b j = 0 := by
      rw [Fin.sum_univ_four]
      change r₀ • b 0 + r₁ • b 1 + (0 : ExtendedConormalLoc) • b 2 +
        (0 : ExtendedConormalLoc) • b 3 = 0
      rw [zero_smul, zero_smul, add_zero, add_zero]
      have h0 : r₀ • b 0 = (1 : ExtendedConormalLoc) ⊗ₜ[ExtendedConormalAlg]
          (a₀ • extendedConormalIdeal.toCotangent ⟨conormalGenPoly 0, hGenMem 0⟩) := by
        change algebraMap ExtendedConormalAlg ExtendedConormalLoc a₀ • (1 ⊗ₜ _) = _
        rw [algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      have h1 : r₁ • b 1 = (1 : ExtendedConormalLoc) ⊗ₜ[ExtendedConormalAlg]
          (a₁ • extendedConormalIdeal.toCotangent ⟨conormalGenPoly 1, hGenMem 1⟩) := by
        change algebraMap ExtendedConormalAlg ExtendedConormalLoc a₁ • (1 ⊗ₜ _) = _
        rw [algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      rw [h0, h1, ← tmul_add]
      have hSubZero : a₀ • extendedConormalIdeal.toCotangent ⟨conormalGenPoly 0, hGenMem 0⟩ +
          a₁ • extendedConormalIdeal.toCotangent ⟨conormalGenPoly 1, hGenMem 1⟩ = 0 := by
        dsimp only [a₀, a₁]
        rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
          ← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
        have hElemZero : ((MvPolynomial.X 1 : CharTwoPolyFour) ^ 2) •
              (⟨conormalGenPoly 0, hGenMem 0⟩ : extendedConormalIdeal) +
            (-((MvPolynomial.X 0 : CharTwoPolyFour) ^ 2)) •
              (⟨conormalGenPoly 1, hGenMem 1⟩ : extendedConormalIdeal) = 0 := by
          apply Subtype.ext
          change (MvPolynomial.X 1 : CharTwoPolyFour) ^ 2 * (MvPolynomial.X 0) ^ 4 +
            (-((MvPolynomial.X 0 : CharTwoPolyFour) ^ 2)) *
              ((MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2) = 0
          ring
        rw [hElemZero, map_zero]
      rw [hSubZero, tmul_zero]
    have hr₀Zero : r₀ = 0 :=
      (Fintype.linearIndependent_iff.mp hLinInd coeffRel hRelZero) 0
    obtain ⟨⟨_, n, rfl⟩, hmn⟩ :=
      (IsLocalization.map_eq_zero_iff
        (Submonoid.powers (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo))
        ExtendedConormalLoc a₀).mp hr₀Zero
    have hMem : MvPolynomial.C (xOneCharTwo ^ n) * (MvPolynomial.X 1 : CharTwoPolyFour) ^ 2 ∈
        extendedConormalIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      have hLHS : Ideal.Quotient.mk extendedConormalIdeal (MvPolynomial.C (xOneCharTwo ^ n)) *
          Ideal.Quotient.mk extendedConormalIdeal ((MvPolynomial.X 1 : CharTwoPolyFour) ^ 2) =
          (algebraMap CharTwoBaseRing ExtendedConormalAlg xOneCharTwo) ^ n * a₀ := by
        rw [← map_pow]; rfl
      exact hLHS.trans hmn
    have hCoeffNe : (MvPolynomial.C (xOneCharTwo ^ n) *
        (MvPolynomial.X 1 : CharTwoPolyFour) ^ 2).coeff (Finsupp.single 1 2) ≠ 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte, mul_one]
      exact pow_ne_zero n (MvPowerSeries.prime_X (ZMod 2) (σ := Fin 2) 1).ne_zero
    have hGood := goodConormalDeg_of_mem_extendedConormalIdeal hMem (Finsupp.single 1 2) hCoeffNe
    simp [GoodConormalDeg] at hGood
  refine ⟨hNotFreeTensor, ?_⟩
  intro hFreeLoc
  exact hNotFreeTensor (Module.Free.of_equiv (LocalizedModule.equivTensorProduct _ _))

/-! ### 7. Counterexample to standalone Lemma 3 (3) without `γ ∈ H_{B/A}` -/

/-- Univariate polynomial ring $A[Y_0]$ over
$A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$. -/
abbrev CharTwoPolyOne : Type := MvPolynomial (Fin 1) CharTwoBaseRing

/-- Defining ideal $I_3 = (Y_0^2) \subset A[Y_0]$. -/
noncomputable def jacobianCounterexampleIdeal : Ideal CharTwoPolyOne :=
  Ideal.span {(MvPolynomial.X 0 : CharTwoPolyOne) ^ 2}

/-- Quotient $A$-algebra $B_3 = A[Y_0] / (Y_0^2)$. -/
abbrev JacobianCounterexampleAlg : Type := CharTwoPolyOne ⧸ jacobianCounterexampleIdeal

/-- Localization $(B_3)_\gamma$ away from $\gamma = X_1$. -/
abbrev JacobianCounterexampleLoc : Type :=
  Localization.Away (algebraMap CharTwoBaseRing JacobianCounterexampleAlg xOneCharTwo)

/-- For $I_3 = (Y_0^2) \subset A[Y_0]$ over $A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$,
the conormal module $I_3 / I_3^2$ and its localization $(I_3 / I_3^2)_\gamma$ at $\gamma = X_1$
are free of rank $1$ over $B_3$ and $(B_3)_\gamma$, respectively. -/
theorem free_jacobianCounterexampleCotangent :
    Module.Free JacobianCounterexampleAlg jacobianCounterexampleIdeal.Cotangent ∧
      Module.Free JacobianCounterexampleLoc
        (JacobianCounterexampleLoc ⊗[JacobianCounterexampleAlg]
          jacobianCounterexampleIdeal.Cotangent) ∧
      Module.Free JacobianCounterexampleLoc
        (LocalizedModule
          (Submonoid.powers (algebraMap CharTwoBaseRing JacobianCounterexampleAlg xOneCharTwo))
          jacobianCounterexampleIdeal.Cotangent) := by
  let g₀ : CharTwoPolyOne := (MvPolynomial.X 0 : CharTwoPolyOne) ^ 2
  have hg₀Mem : g₀ ∈ jacobianCounterexampleIdeal := Ideal.subset_span rfl
  have hg₀Ne : g₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : CharTwoPolyOne ↦ p.coeff (Finsupp.single (0 : Fin 1) 2)) h0
    change ((MvPolynomial.X 0 : CharTwoPolyOne) ^ 2).coeff (Finsupp.single 0 2) =
      (0 : CharTwoPolyOne).coeff (Finsupp.single 0 2) at hc
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
    simp at hc
  let φ : JacobianCounterexampleAlg →ₗ[JacobianCounterexampleAlg]
      jacobianCounterexampleIdeal.Cotangent :=
    LinearMap.toSpanSingleton JacobianCounterexampleAlg jacobianCounterexampleIdeal.Cotangent
      (jacobianCounterexampleIdeal.toCotangent ⟨g₀, hg₀Mem⟩)
  have hInj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro b hb
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : jacobianCounterexampleIdeal.toCotangent
        ⟨p * g₀, Ideal.mul_mem_left _ p hg₀Mem⟩ = 0 := by
      have hb1 : (algebraMap CharTwoPolyOne JacobianCounterexampleAlg p) •
          jacobianCounterexampleIdeal.toCotangent ⟨g₀, hg₀Mem⟩ = 0 := by
        simpa [φ, LinearMap.toSpanSingleton_apply] using hb
      rwa [IsScalarTower.algebraMap_smul, ← LinearMap.map_smul] at hb1
    rw [Ideal.toCotangent_eq_zero] at hb'
    change p * g₀ ∈ Ideal.span {g₀} ^ 2 at hb'
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb'
    obtain ⟨q, hq⟩ := hb'
    have hp : p = g₀ * q := mul_right_cancel₀ hg₀Ne (by rw [hq]; ring)
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨q, hp⟩
  have hSurj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective jacobianCounterexampleIdeal z
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp (hx : x ∈ Ideal.span {g₀})
    refine ⟨algebraMap CharTwoPolyOne JacobianCounterexampleAlg p, ?_⟩
    simp only [φ, LinearMap.toSpanSingleton_apply]
    rw [IsScalarTower.algebraMap_smul, ← LinearMap.map_smul]
    congr 1; apply Subtype.ext; exact mul_comm p g₀
  let bUnit : Module.Basis Unit JacobianCounterexampleAlg
      jacobianCounterexampleIdeal.Cotangent :=
    (Module.Basis.singleton Unit JacobianCounterexampleAlg).map
      (LinearEquiv.ofBijective φ ⟨hInj, hSurj⟩)
  let bLoc : Module.Basis Unit JacobianCounterexampleLoc
      (JacobianCounterexampleLoc ⊗[JacobianCounterexampleAlg]
        jacobianCounterexampleIdeal.Cotangent) :=
    bUnit.baseChange JacobianCounterexampleLoc
  exact ⟨Module.Free.of_basis bUnit, Module.Free.of_basis bLoc,
    Module.Free.of_basis (bLoc.map (LocalizedModule.equivTensorProduct _ _).symm)⟩

/-- **Part 2B counterexample theorem** (standalone Lemma 3 (3) without $\gamma \in H_{B/A}$):
over $A = \mathbb{F}_2\llbracket X_0, X_1 \rrbracket$ with $I_3 = (Y_0^2) \subset A[Y_0]$,
$B_3 = A[Y_0]/I_3$, and $\gamma = X_1$, even though $(I_3 / I_3^2)_\gamma$ is free over
$(B_3)_\gamma$, no power $\gamma^k$ lies in $(((g) : I_3) \Delta_g) B_3$ for any $r \le 1$ and
any $r$-tuple $g : \mathrm{Fin}\, r \to I_3$. -/
theorem not_mem_colon_mul_jacobian_charTwo (r : ℕ) (hr : r ≤ 1)
    (g : Fin r → jacobianCounterexampleIdeal) (k : ℕ) :
    (algebraMap CharTwoBaseRing JacobianCounterexampleAlg xOneCharTwo) ^ k ∉
      (((Ideal.span (Set.range fun i ↦ (g i : CharTwoPolyOne)) :
          Submodule CharTwoPolyOne CharTwoPolyOne).colon
        (jacobianCounterexampleIdeal : Set CharTwoPolyOne)) *
        Ideal.span (Set.range fun μ : Fin r ↪ Fin 1 ↦
          ((Matrix.of fun i j ↦
            MvPolynomial.pderiv j (g i : CharTwoPolyOne)).submatrix id μ).det)).map
        (Ideal.Quotient.mk jacobianCounterexampleIdeal) := by
  let colonMul : Ideal CharTwoPolyOne :=
    ((Ideal.span (Set.range fun i ↦ (g i : CharTwoPolyOne)) :
        Submodule CharTwoPolyOne CharTwoPolyOne).colon
      (jacobianCounterexampleIdeal : Set CharTwoPolyOne)) *
      Ideal.span (Set.range fun μ : Fin r ↪ Fin 1 ↦
        ((Matrix.of fun i j ↦
          MvPolynomial.pderiv j (g i : CharTwoPolyOne)).submatrix id μ).det)
  have hLeIdeal : colonMul ≤ jacobianCounterexampleIdeal := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · have hRange : (Set.range fun i : Fin 0 ↦ (g i : CharTwoPolyOne)) = ∅ :=
        Set.range_eq_empty_iff.mpr inferInstance
      have hColonBot : ((Ideal.span (Set.range fun i : Fin 0 ↦ (g i : CharTwoPolyOne)) :
          Submodule CharTwoPolyOne CharTwoPolyOne).colon
          (jacobianCounterexampleIdeal : Set CharTwoPolyOne)) = ⊥ := by
        rw [hRange, Ideal.span_empty, eq_bot_iff]; intro p hp
        rw [Submodule.mem_colon] at hp
        have hp0 : p * (MvPolynomial.X 0 : CharTwoPolyOne) ^ 2 = 0 :=
          (Submodule.mem_bot CharTwoPolyOne).mp (hp _ (Ideal.subset_span rfl))
        have hXNe : (MvPolynomial.X 0 : CharTwoPolyOne) ^ 2 ≠ 0 := by
          intro h0
          have hc := congrArg
            (fun q : CharTwoPolyOne ↦ q.coeff (Finsupp.single (0 : Fin 1) 2)) h0
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
          simp at hc
        exact (Submodule.mem_bot CharTwoPolyOne).mpr ((mul_eq_zero.mp hp0).resolve_right hXNe)
      change ((Ideal.span (Set.range fun i : Fin 0 ↦ (g i : CharTwoPolyOne)) :
          Submodule CharTwoPolyOne CharTwoPolyOne).colon
          (jacobianCounterexampleIdeal : Set CharTwoPolyOne)) * _ ≤ _
      rw [hColonBot, Submodule.bot_mul]
      exact bot_le
    · refine Ideal.mul_le_right.trans (Ideal.span_le.mpr ?_)
      rintro d ⟨μ, rfl⟩
      dsimp only
      rw [Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
        ((g 0).2 : (g 0 : CharTwoPolyOne) ∈ Ideal.span {(MvPolynomial.X 0 : CharTwoPolyOne) ^ 2})
      rw [hq, Derivation.leibniz, pderiv_sq_eq_zero_of_charTwo (μ 0), smul_zero, add_zero,
        smul_eq_mul]
      exact Ideal.mul_mem_right _ jacobianCounterexampleIdeal (Ideal.subset_span rfl)
  have hImgBot : colonMul.map (Ideal.Quotient.mk jacobianCounterexampleIdeal) ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap]; intro p hp
    rw [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hLeIdeal hp
  intro hMem
  have hZero : (algebraMap CharTwoBaseRing JacobianCounterexampleAlg xOneCharTwo) ^ k = 0 :=
    (Submodule.mem_bot JacobianCounterexampleAlg).mp (hImgBot hMem)
  let evalZero : CharTwoPolyOne →ₐ[CharTwoBaseRing] CharTwoBaseRing := MvPolynomial.aeval 0
  have hKerZero : jacobianCounterexampleIdeal ≤ RingHom.ker evalZero := by
    change Ideal.span _ ≤ _; rw [Ideal.span_le]; intro p hp
    rw [Set.mem_singleton_iff] at hp; subst hp; simp [evalZero]
  let quotEvalZero : JacobianCounterexampleAlg →ₐ[CharTwoBaseRing] CharTwoBaseRing :=
    Ideal.Quotient.liftₐ jacobianCounterexampleIdeal evalZero fun _ hp ↦ hKerZero hp
  have hEval : quotEvalZero
      ((algebraMap CharTwoBaseRing JacobianCounterexampleAlg xOneCharTwo) ^ k) =
      xOneCharTwo ^ k := by
    rw [map_pow, AlgHom.commutes]; rfl
  rw [hZero, map_zero] at hEval
  exact pow_ne_zero k (MvPowerSeries.prime_X (ZMod 2) (σ := Fin 2) 1).ne_zero hEval.symm

end Papers.arxiv_1612_01827

end
