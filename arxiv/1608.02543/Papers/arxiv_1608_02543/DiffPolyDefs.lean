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

public import PaperLib.Analysis.Nevanlinna.LogDeriv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_1608_02543.CountingDefs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv

/-!
# Differential Polynomials and Their Degree and Weight Invariants

Formalizes differential monomials `M_j[f] = f^{n_0} (f')^{n_1} ... (f^{(k)})^{n_k}` and
differential polynomials `P[f] = ∑ b_j M_j[f]` using `MvPolynomial (Fin (k + 1)) (ℂ → ℂ)`,
matching `main.tex` (lines 116–127, 138–142).

## Main declarations

* `monomialDeg`, `monomialWeight`, `upperDeg`, `lowerDeg`, `diffWeight`, `muWeight`.
* `IsHomogeneousDiffPoly`, `IsLinearDiffPoly`, `IsNonlinearDiffPoly`,
  `ContainsDeriv`, `EachMonomialHasF`, `IsSmallCoeffDiffPoly`.
* `evalDiffPoly`, `meromorphic_evalDiffPoly`, and invariant inequalities.

## Source correspondence

* `main.tex`, Section 1 (lines 116–127, 138–142).
-/

@[expose] public section

open Filter MeromorphicOn ValueDistribution

namespace Papers.arxiv_1608_02543

/-- Degree `d(M) = ∑_{i=0}^k n_i` of a differential monomial exponent `d : Fin (k + 1) →₀ ℕ`. -/
def monomialDeg {k : ℕ} (d : Fin (k + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin (k + 1), d i

/-- Weight `Γ_M = ∑_{i=0}^k (i + 1) * n_i` of a differential monomial exponent. -/
def monomialWeight {k : ℕ} (d : Fin (k + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin (k + 1), (i.val + 1) * d i

theorem monomialDeg_def {k : ℕ} (d : Fin (k + 1) →₀ ℕ) :
    monomialDeg d = ∑ i : Fin (k + 1), d i := rfl

theorem monomialWeight_def {k : ℕ} (d : Fin (k + 1) →₀ ℕ) :
    monomialWeight d = ∑ i : Fin (k + 1), (i.val + 1) * d i := rfl

@[simp]
theorem monomialDeg_zero (k : ℕ) : monomialDeg (0 : Fin (k + 1) →₀ ℕ) = 0 := by
  simp [monomialDeg]

@[simp]
theorem monomialWeight_zero (k : ℕ) : monomialWeight (0 : Fin (k + 1) →₀ ℕ) = 0 := by
  simp [monomialWeight]

@[simp]
theorem monomialDeg_single {k : ℕ} (i : Fin (k + 1)) (n : ℕ) :
    monomialDeg (Finsupp.single i n) = n := by
  simp [monomialDeg]

@[simp]
theorem monomialWeight_single {k : ℕ} (i : Fin (k + 1)) (n : ℕ) :
    monomialWeight (Finsupp.single i n) = (i.val + 1) * n := by
  simp [monomialWeight, Finsupp.single_apply]

theorem monomialDeg_add {k : ℕ} (d₁ d₂ : Fin (k + 1) →₀ ℕ) :
    monomialDeg (d₁ + d₂) = monomialDeg d₁ + monomialDeg d₂ := by
  simp [monomialDeg, Finset.sum_add_distrib]

theorem monomialWeight_add {k : ℕ} (d₁ d₂ : Fin (k + 1) →₀ ℕ) :
    monomialWeight (d₁ + d₂) = monomialWeight d₁ + monomialWeight d₂ := by
  simp [monomialWeight, mul_add, Finset.sum_add_distrib]

theorem monomialDeg_le_monomialWeight {k : ℕ} (d : Fin (k + 1) →₀ ℕ) :
    monomialDeg d ≤ monomialWeight d := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Nat.le_mul_of_pos_left (d i) (Nat.succ_pos i.val)

theorem monomialWeight_sub_monomialDeg {k : ℕ} (d : Fin (k + 1) →₀ ℕ) :
    monomialWeight d - monomialDeg d = ∑ i : Fin (k + 1), i.val * d i := by
  have h : monomialDeg d + ∑ i : Fin (k + 1), i.val * d i = monomialWeight d := by
    rw [monomialDeg, monomialWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  omega

theorem monomialWeight_le_mul_monomialDeg {k : ℕ} (d : Fin (k + 1) →₀ ℕ) :
    monomialWeight d ≤ (k + 1) * monomialDeg d := by
  rw [monomialWeight, monomialDeg, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Nat.mul_le_mul_right (d i) (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.isLt))

/-- Upper degree `\ol d(P) = max { d(M_j) : j }` of a differential polynomial
`P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)`. -/
noncomputable def upperDeg {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : ℕ :=
  P.support.sup monomialDeg

/-- Lower degree `\underline d(P) = min { d(M_j) : j }` of a differential polynomial
(`0` if `P = 0`). -/
noncomputable def lowerDeg {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : ℕ :=
  if h : P.support.Nonempty then P.support.inf' h monomialDeg else 0

/-- Weight `Γ_P = max { Γ_{M_j} : j }` of a differential polynomial. -/
noncomputable def diffWeight {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : ℕ :=
  P.support.sup monomialWeight

/-- Total derivative-excess weight `μ = max { Γ_{M_j} - d(M_j) : j }` (`main.tex:127`). -/
noncomputable def muWeight {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : ℕ :=
  P.support.sup fun d ↦ monomialWeight d - monomialDeg d

/-- A differential polynomial is homogeneous if `\ol d(P) = \underline d(P)`. -/
def IsHomogeneousDiffPoly {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : Prop :=
  upperDeg P = lowerDeg P

/-- A differential polynomial is linear if `\ol d(P) = 1`. -/
def IsLinearDiffPoly {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : Prop :=
  upperDeg P = 1

/-- A differential polynomial is non-linear if `1 < \ol d(P)`. -/
def IsNonlinearDiffPoly {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : Prop :=
  1 < upperDeg P

/-- `P` contains at least one derivative `f^{(i)}` (`i ≥ 1`) with nonzero exponent. -/
def ContainsDeriv {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : Prop :=
  ∃ d ∈ P.support, ∃ i : Fin (k + 1), 0 < i.val ∧ 0 < d i

/-- Every monomial of `P` contains a positive power of `f` (`n_{0j} ≥ 1`). -/
def EachMonomialHasF {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : Prop :=
  ∀ d ∈ P.support, 0 < d 0

/-- Evaluate a differential polynomial `P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)` at `f` and `z`. -/
noncomputable def evalDiffPoly {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ d ∈ P.support, P.coeff d z * ∏ i : Fin (k + 1), iteratedDeriv i.val f z ^ d i

/-- Admissibility condition for a differential polynomial `P[f]` in `main.tex:121, 138`:
`P ≠ 0` and every monomial coefficient `P.coeff d` (`d ∈ P.support`) is a nonzero meromorphic
small function with respect to `f`. -/
def IsSmallCoeffDiffPoly {k : ℕ} (f : ℂ → ℂ)
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) : Prop :=
  P ≠ 0 ∧ ∀ d ∈ P.support,
    Meromorphic (P.coeff d) ∧ ¬ (P.coeff d =ᶠ[codiscrete ℂ] 0) ∧
      IsSmallErrorMeas f (characteristic (P.coeff d) ⊤)

theorem upperDeg_def {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    upperDeg P = P.support.sup monomialDeg := rfl

theorem lowerDeg_def {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    lowerDeg P = if h : P.support.Nonempty then P.support.inf' h monomialDeg else 0 := rfl

theorem diffWeight_def {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    diffWeight P = P.support.sup monomialWeight := rfl

theorem muWeight_def {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    muWeight P = P.support.sup fun d ↦ monomialWeight d - monomialDeg d := rfl

theorem isHomogeneousDiffPoly_iff {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    IsHomogeneousDiffPoly P ↔ upperDeg P = lowerDeg P := Iff.rfl

theorem isLinearDiffPoly_iff {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    IsLinearDiffPoly P ↔ upperDeg P = 1 := Iff.rfl

theorem isNonlinearDiffPoly_iff {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    IsNonlinearDiffPoly P ↔ 1 < upperDeg P := Iff.rfl

theorem containsDeriv_iff {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    ContainsDeriv P ↔ ∃ d ∈ P.support, ∃ i : Fin (k + 1), 0 < i.val ∧ 0 < d i := Iff.rfl

theorem eachMonomialHasF_iff {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    EachMonomialHasF P ↔ ∀ d ∈ P.support, 0 < d 0 := Iff.rfl

theorem isSmallCoeffDiffPoly_iff {k : ℕ} (f : ℂ → ℂ)
    (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    IsSmallCoeffDiffPoly f P ↔
      P ≠ 0 ∧ ∀ d ∈ P.support,
        Meromorphic (P.coeff d) ∧ ¬ (P.coeff d =ᶠ[codiscrete ℂ] 0) ∧
          IsSmallErrorMeas f (characteristic (P.coeff d) ⊤) := Iff.rfl

theorem evalDiffPoly_def {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (f : ℂ → ℂ)
    (z : ℂ) :
    evalDiffPoly P f z =
      ∑ d ∈ P.support, P.coeff d z * ∏ i : Fin (k + 1), iteratedDeriv i.val f z ^ d i :=
  rfl

@[simp]
theorem evalDiffPoly_zero {k : ℕ} (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (0 : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) f z = 0 := by
  simp [evalDiffPoly_def]

@[simp]
theorem evalDiffPoly_C {k : ℕ} (b : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (MvPolynomial.C b : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) f z = b z := by
  classical
  by_cases hb : b = 0
  · subst hb; simp [evalDiffPoly_def]
  · simp [evalDiffPoly_def, MvPolynomial.support_C, hb]

@[simp]
theorem evalDiffPoly_X {k : ℕ} (i : Fin (k + 1)) (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (MvPolynomial.X i : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) f z =
      iteratedDeriv i.val f z := by
  classical
  rw [evalDiffPoly_def, MvPolynomial.support_X]
  simp [MvPolynomial.coeff_X, Finsupp.single_apply]

@[simp]
theorem evalDiffPoly_monomial {k : ℕ} (d : Fin (k + 1) →₀ ℕ) (b : ℂ → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (MvPolynomial.monomial d b) f z =
      b z * ∏ i : Fin (k + 1), iteratedDeriv i.val f z ^ d i := by
  classical
  by_cases hb : b = 0
  · subst hb; simp [evalDiffPoly_def]
  · rw [evalDiffPoly_def, MvPolynomial.support_monomial, ite_eq_right hb, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem evalDiffPoly_eq_eval₂Hom {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly P f z =
      MvPolynomial.eval₂Hom (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)
        (fun i : Fin (k + 1) ↦ iteratedDeriv i.val f z) P := by
  classical
  change evalDiffPoly P f z =
    MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)
      (fun i : Fin (k + 1) ↦ iteratedDeriv i.val f z) P
  rw [evalDiffPoly_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Pi.evalRingHom_apply]

@[simp]
theorem evalDiffPoly_one {k : ℕ} (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (1 : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) f z = 1 := by
  rw [evalDiffPoly_eq_eval₂Hom, map_one]

@[simp]
theorem evalDiffPoly_neg {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (-P) f z = -evalDiffPoly P f z := by
  rw [evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, map_neg]

@[simp]
theorem evalDiffPoly_add {k : ℕ} (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (P + Q) f z = evalDiffPoly P f z + evalDiffPoly Q f z := by
  rw [evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, map_add]

@[simp]
theorem evalDiffPoly_sub {k : ℕ} (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (P - Q) f z = evalDiffPoly P f z - evalDiffPoly Q f z := by
  rw [evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, map_sub]

@[simp]
theorem evalDiffPoly_mul {k : ℕ} (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (P * Q) f z = evalDiffPoly P f z * evalDiffPoly Q f z := by
  rw [evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, map_mul]

@[simp]
theorem evalDiffPoly_pow {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) (n : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    evalDiffPoly (P ^ n) f z = evalDiffPoly P f z ^ n := by
  rw [evalDiffPoly_eq_eval₂Hom, evalDiffPoly_eq_eval₂Hom, map_pow]

theorem monomialDeg_le_upperDeg {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {d : Fin (k + 1) →₀ ℕ} (hd : d ∈ P.support) : monomialDeg d ≤ upperDeg P :=
  Finset.le_sup hd

theorem lowerDeg_le_monomialDeg {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {d : Fin (k + 1) →₀ ℕ} (hd : d ∈ P.support) : lowerDeg P ≤ monomialDeg d := by
  have hne : P.support.Nonempty := ⟨d, hd⟩
  rw [lowerDeg, dite_eq_left hne]
  exact Finset.inf'_le monomialDeg hd

theorem lowerDeg_le_upperDeg {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    lowerDeg P ≤ upperDeg P := by
  by_cases hne : P.support.Nonempty
  · obtain ⟨d, hd⟩ := hne
    exact (lowerDeg_le_monomialDeg hd).trans (monomialDeg_le_upperDeg hd)
  · simp [lowerDeg, hne]

theorem monomialWeight_le_diffWeight {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {d : Fin (k + 1) →₀ ℕ} (hd : d ∈ P.support) : monomialWeight d ≤ diffWeight P :=
  Finset.le_sup hd

theorem monomialWeight_sub_monomialDeg_le_muWeight {k : ℕ}
    {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)} {d : Fin (k + 1) →₀ ℕ} (hd : d ∈ P.support) :
    monomialWeight d - monomialDeg d ≤ muWeight P :=
  Finset.le_sup (f := fun e ↦ monomialWeight e - monomialDeg e) hd

theorem upperDeg_le_diffWeight {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    upperDeg P ≤ diffWeight P := by
  refine Finset.sup_le fun d hd ↦ ?_
  exact (monomialDeg_le_monomialWeight d).trans (monomialWeight_le_diffWeight hd)

theorem diffWeight_le_mul_upperDeg {k : ℕ} (P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)) :
    diffWeight P ≤ (k + 1) * upperDeg P := by
  refine Finset.sup_le fun d hd ↦ ?_
  exact (monomialWeight_le_mul_monomialDeg d).trans
    (Nat.mul_le_mul_left (k + 1) (monomialDeg_le_upperDeg hd))

/-- Evaluating a differential polynomial with meromorphic coefficients at a meromorphic function
yields a meromorphic function on `ℂ`. -/
theorem meromorphic_evalDiffPoly {k : ℕ} {P : MvPolynomial (Fin (k + 1)) (ℂ → ℂ)}
    {f : ℂ → ℂ} (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (hf : Meromorphic f) :
    Meromorphic (evalDiffPoly P f) := by
  have heq : evalDiffPoly P f =
      ∑ d ∈ P.support, (P.coeff d * ∏ i : Fin (k + 1), (iteratedDeriv i.val f) ^ d i) := by
    ext z
    simp [evalDiffPoly_def]
  rw [heq]
  refine Meromorphic.sum fun d hd ↦ (hcoeff d hd).mul ?_
  exact Meromorphic.prod fun i _ ↦ (meromorphic_iteratedDeriv hf i.val).pow

end Papers.arxiv_1608_02543
