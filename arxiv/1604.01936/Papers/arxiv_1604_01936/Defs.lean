module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions for Degeneration of Fermat Hypersurfaces (`arXiv:1604.01936`)

This module defines the fundamental objects of Thanh Hoai Hoang, *"Degeneration of Fermat
hypersurfaces in positive characteristic"* (`arXiv:1604.01936`, `Thesis.tex`):
the Frobenius-twisted matrix `frobMatrix`, the degree-`q + 1` Hermitian form `hermitianPoly`,
its projective hypersurface locus `hermitianLocus` and projective scheme `hermitianScheme`,
the equivalence relation `HermitianEquiv` ($A \sim A'$), the projective automorphism and
point-set stabilizer subgroups `projHypersurfaceAut` and `projLocusStab` inside
`Matrix.ProjGenLinGroup`, the nilpotent Jordan block `shiftBlock` ($E_r$), and the normal-form
matrices `normalFormMatrix` ($W_s$).

## Main declarations

- `Papers.arxiv_1604_01936.frobMatrix`, `Papers.arxiv_1604_01936.frobGL`: entrywise `q`-th
  power on matrices and `GL`.
- `Papers.arxiv_1604_01936.hermitianPoly`: `∑ i j, C (A i j) * X i * X j ^ q`, with homogeneity,
  coefficient injectivity (`1 < q`), coordinate-substitution rule (`linearSubst_hermitianPoly`),
  and partial derivatives (`pderiv_hermitianPoly`).
- `Papers.arxiv_1604_01936.hermitianLocus`, `Papers.arxiv_1604_01936.hermitianScheme`:
  canonical hypersurface locus in `ℙ k (Fin m → k)` and `Scheme` `Proj (k[X]/(f_A))`.
- `Papers.arxiv_1604_01936.HermitianEquiv`: `∃ T : GL ι k, Tᵀ * A * frobMatrix q T = B`.
- `Papers.arxiv_1604_01936.schemeIsoOfLinearSubst`: `k`-scheme isomorphism of projective
  hypersurfaces induced by an invertible linear substitution scaling the defining form.
- `Papers.arxiv_1604_01936.projHypersurfaceAut`, `Papers.arxiv_1604_01936.projLocusStab`:
  projective automorphism subgroup preserving the hypersurface ideal (and equality with the
  set-stabilizer for squarefree forms over algebraically closed fields).
- `Papers.arxiv_1604_01936.shiftBlock`, `Papers.arxiv_1604_01936.normalFormMatrix`:
  the `r × r` subdiagonal shift `E_r` and `(n + 1) × (n + 1)` normal forms `W_s`, with rank `n`.
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

section FrobeniusMatrix

/-- Entrywise `q`-th power `M^(q)` of a matrix `M`. -/
def frobMatrix {R : Type*} [MonoidWithZero R] (q : ℕ) {ι κ : Type*}
    (M : Matrix ι κ R) : Matrix ι κ R :=
  M.map (· ^ q)

/-- Definitional unfolding of `frobMatrix`. -/
theorem frobMatrix_def {R : Type*} [MonoidWithZero R] (q : ℕ) {ι κ : Type*}
    (M : Matrix ι κ R) : frobMatrix q M = M.map (· ^ q) := by rfl

/-- Entry formula for `frobMatrix`. -/
@[simp, grind =]
theorem frobMatrix_apply {R : Type*} [MonoidWithZero R] (q : ℕ) {ι κ : Type*}
    (M : Matrix ι κ R) (i : ι) (j : κ) : frobMatrix q M i j = M i j ^ q := by rfl

/-- Frobenius twist commutes with transpose. -/
@[simp]
theorem frobMatrix_transpose {R : Type*} [MonoidWithZero R] (q : ℕ) {ι κ : Type*}
    (M : Matrix ι κ R) : (frobMatrix q M)ᵀ = frobMatrix q Mᵀ := by rfl

/-- Frobenius twist of the zero matrix (when `0 < q`). -/
@[simp]
theorem frobMatrix_zero {R : Type*} [MonoidWithZero R] {q : ℕ} (hq : 0 < q) {ι κ : Type*} :
    frobMatrix q (0 : Matrix ι κ R) = 0 := by
  ext i j; simp [zero_pow hq.ne']

/-- Frobenius twist of the identity matrix (when `0 < q`). -/
@[simp]
theorem frobMatrix_one {R : Type*} [Semiring R] {q : ℕ} (hq : 0 < q) {ι : Type*}
    [DecidableEq ι] : frobMatrix q (1 : Matrix ι ι R) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, zero_pow hq.ne']

/-- Frobenius twist of a diagonal matrix (when `0 < q`). -/
@[simp]
theorem frobMatrix_diagonal {R : Type*} [Semiring R] {q : ℕ} (hq : 0 < q) {ι : Type*}
    [DecidableEq ι] (v : ι → R) :
    frobMatrix q (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ v i ^ q) := by
  ext i j; by_cases hij : i = j <;> simp [hij, zero_pow hq.ne']

/-- Composition law for `frobMatrix`. -/
theorem frobMatrix_frobMatrix {R : Type*} [MonoidWithZero R] (q₁ q₂ : ℕ) {ι κ : Type*}
    (M : Matrix ι κ R) : frobMatrix q₁ (frobMatrix q₂ M) = frobMatrix (q₁ * q₂) M := by
  ext i j; simp [pow_mul']

/-- Under `CharP R p` with `p` prime, `frobMatrix (p ^ e)` equals `Matrix.map` along
`iterateFrobenius R p e`. -/
theorem frobMatrix_eq_map_iterateFrobenius {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (e : ℕ) {ι κ : Type*} (M : Matrix ι κ R) :
    frobMatrix (p ^ e) M = M.map (iterateFrobenius R p e) := by
  ext i j; simp [iterateFrobenius_def]

/-- Frobenius twist is additive when `q = p ^ e` in characteristic `p`. -/
theorem frobMatrix_add {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ)
    {ι κ : Type*} (A B : Matrix ι κ R) :
    frobMatrix (p ^ e) (A + B) = frobMatrix (p ^ e) A + frobMatrix (p ^ e) B := by
  simp [frobMatrix_eq_map_iterateFrobenius p e, Matrix.map_add]

/-- Frobenius twist is multiplicative when `q = p ^ e` in characteristic `p`. -/
theorem frobMatrix_mul {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ)
    {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ μ R) :
    frobMatrix (p ^ e) (A * B) = frobMatrix (p ^ e) A * frobMatrix (p ^ e) B := by
  simp [frobMatrix_eq_map_iterateFrobenius p e, Matrix.map_mul]

/-- Scalar multiplication under `frobMatrix`. -/
@[simp]
theorem frobMatrix_smul {R : Type*} [CommSemiring R] (q : ℕ) {ι κ : Type*} (c : R)
    (M : Matrix ι κ R) : frobMatrix q (c • M) = c ^ q • frobMatrix q M := by
  ext i j; simp [mul_pow]

/-- Determinant commutes with `frobMatrix (p ^ e)` in characteristic `p`. -/
theorem det_frobMatrix {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    (frobMatrix (p ^ e) A).det = A.det ^ (p ^ e) := by
  rw [frobMatrix_eq_map_iterateFrobenius p e]
  change ((iterateFrobenius R p e).mapMatrix A).det = _
  rw [← RingHom.map_det]
  simp [iterateFrobenius_def]

/-- Frobenius twist on `GL ι R` when `q = p ^ e` in characteristic `p`. -/
noncomputable def frobGL {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] : GL ι R →* GL ι R :=
  Matrix.GeneralLinearGroup.map (iterateFrobenius R p e)

/-- Definitional unfolding of `frobGL`. -/
theorem frobGL_def {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    frobGL (R := R) p e (ι := ι) = Matrix.GeneralLinearGroup.map (iterateFrobenius R p e) := by rfl

/-- Underlying matrix of `frobGL p e T` is `frobMatrix (p ^ e) T`. -/
@[simp]
theorem coe_frobGL {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : GL ι R) :
    ((frobGL p e T : GL ι R) : Matrix ι ι R) = frobMatrix (p ^ e) (T : Matrix ι ι R) := by
  ext i j
  simp [frobGL_def, iterateFrobenius_def]

/-- A matrix `A` is invertible iff `frobMatrix (p ^ e) A` is invertible over a field. -/
theorem det_frobMatrix_ne_zero_iff {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι k) :
    (frobMatrix (p ^ e) A).det ≠ 0 ↔ A.det ≠ 0 := by
  rw [det_frobMatrix p e, ne_eq,
    pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]

/-- Over an algebraically closed field `k`, every `y : k` has a `q`-th root when `0 < q`. -/
theorem exists_pow_eq_of_isAlgClosed {k : Type*} [Field k] [IsAlgClosed k]
    {q : ℕ} (hq : 0 < q) (y : k) : ∃ x : k, x ^ q = y := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C y) (by
    rw [Polynomial.degree_X_pow_sub_C hq y]
    exact ne_of_gt (by positivity))
  refine ⟨x, ?_⟩
  simpa [Polynomial.IsRoot, sub_eq_zero] using hx

/-- Over an algebraically closed field `k`, every vector `w : ι → k` is `v ^ q` for some `v`. -/
theorem exists_vec_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {q : ℕ} (hq : 0 < q)
    {ι : Type*} (w : ι → k) : ∃ v : ι → k, (fun i ↦ v i ^ q) = w := by
  choose v hv using fun i ↦ exists_pow_eq_of_isAlgClosed hq (w i)
  exact ⟨v, funext hv⟩

end FrobeniusMatrix

section HermitianPoly

/-- The degree-`q + 1` Hermitian polynomial `∑ i j, C (A i j) * X i * X j ^ q` associated to
a square matrix `A`. -/
noncomputable def hermitianPoly {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι R) : MvPolynomial ι R :=
  ∑ i : ι, ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j ^ q

/-- Definitional unfolding of `hermitianPoly`. -/
theorem hermitianPoly_def {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι R) :
    hermitianPoly q A =
      ∑ i : ι, ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j ^ q := by
  rfl

/-- Evaluation of `hermitianPoly q A` at `v`. -/
@[simp, grind =]
theorem eval_hermitianPoly {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι R) (v : ι → R) :
    eval v (hermitianPoly q A) = ∑ i : ι, ∑ j : ι, A i j * v i * v j ^ q := by
  simp [hermitianPoly_def]

/-- `aeval` of `hermitianPoly q A`. -/
@[simp, grind =]
theorem aeval_hermitianPoly {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (q : ℕ) {ι : Type*} [Fintype ι] (A : Matrix ι ι R) (v : ι → S) :
    aeval v (hermitianPoly q A) =
      ∑ i : ι, ∑ j : ι, algebraMap R S (A i j) * v i * v j ^ q := by
  simp [hermitianPoly_def]

/-- `hermitianPoly q A` is homogeneous of degree `q + 1`. -/
theorem isHomogeneous_hermitianPoly {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*}
    [Fintype ι] (A : Matrix ι ι R) : (hermitianPoly q A).IsHomogeneous (q + 1) := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have h1 : (C (A i j) * X i : MvPolynomial ι R).IsHomogeneous 1 := by
    simpa [zero_add] using (isHomogeneous_C ι (A i j)).mul (isHomogeneous_X R i)
  simpa [add_comm 1 q] using h1.mul (isHomogeneous_X_pow j q)

/-- Matrix addition corresponds to polynomial addition under `hermitianPoly`. -/
@[simp]
theorem hermitianPoly_add {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι R) : hermitianPoly q (A + B) = hermitianPoly q A + hermitianPoly q B := by
  simp only [hermitianPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Scalar multiplication corresponds under `hermitianPoly`. -/
@[simp]
theorem hermitianPoly_smul {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*} [Fintype ι]
    (c : R) (A : Matrix ι ι R) : hermitianPoly q (c • A) = C c * hermitianPoly q A := by
  simp only [hermitianPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
    mul_assoc]

/-- `hermitianPoly` of zero is zero. -/
@[simp]
theorem hermitianPoly_zero {R : Type*} [CommSemiring R] (q : ℕ) {ι : Type*} [Fintype ι] :
    hermitianPoly q (0 : Matrix ι ι R) = 0 := by
  simp [hermitianPoly_def]

/-- `hermitianPoly` of the identity matrix `1` is the Fermat polynomial `fermatPoly (q + 1)`. -/
theorem hermitianPoly_one {R : Type*} [CommSemiring R] (q m : ℕ) :
    hermitianPoly q (1 : Matrix (Fin m) (Fin m) R) = fermatPoly (q + 1) m := by
  classical
  simp only [hermitianPoly_def, fermatPoly_def, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [pow_succ']
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Ring map commutes with `hermitianPoly`. -/
@[simp]
theorem map_hermitianPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : ℕ) {ι : Type*} [Fintype ι] (A : Matrix ι ι R) :
    MvPolynomial.map f (hermitianPoly q A) = hermitianPoly q (A.map f) := by
  simp [hermitianPoly_def]

/-- When `1 < q`, the coefficient of `X i * X j ^ q` in `hermitianPoly q A` is `A i j`. -/
theorem coeff_hermitianPoly {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 < q) {ι : Type*}
    [Fintype ι] (A : Matrix ι ι R) (i j : ι) :
    (hermitianPoly q A).coeff (Finsupp.single i 1 + Finsupp.single j q) = A i j := by
  classical
  have hsingle : ∀ a b : ι,
      (C (A a b) * X a * X b ^ q : MvPolynomial ι R) =
        monomial (Finsupp.single a 1 + Finsupp.single b q) (A a b) := by
    intro a b
    have hX : (X a : MvPolynomial ι R) = monomial (Finsupp.single a 1) 1 := by
      rw [← pow_one (X a), X_pow_eq_monomial]
    rw [mul_assoc, X_pow_eq_monomial, hX, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  simp only [hermitianPoly_def, hsingle, coeff_sum, coeff_monomial]
  have heq : ∀ a b : ι,
      Finsupp.single a 1 + Finsupp.single b q = Finsupp.single i 1 + Finsupp.single j q ↔
        a = i ∧ b = j := by
    intro a b
    refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    have hb : b = j := by
      by_contra hbj
      have hbc : (if a = b then 1 else 0) + q = (if i = b then 1 else 0) := by
        simpa [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm hbj] using
          congrArg (fun f : ι →₀ ℕ ↦ f b) h
      split_ifs at hbc <;> omega
    subst hb
    have ha' : Finsupp.single a 1 = Finsupp.single i 1 := add_right_cancel h
    exact ⟨Finsupp.single_left_injective Nat.one_ne_zero ha', rfl⟩
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      rw [ite_eq_right_iff.mpr (fun h ↦ (hbj ((heq i b).mp h).2).elim)]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ (hai ((heq a b).mp h).1).elim)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Injectivity of `hermitianPoly q` when `1 < q`. -/
theorem hermitianPoly_injective {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 < q) {ι : Type*}
    [Fintype ι] : Function.Injective (hermitianPoly (R := R) q (ι := ι)) := by
  intro A B hAB
  ext i j
  have hc := congrArg (fun p : MvPolynomial ι R ↦ p.coeff (Finsupp.single i 1 + Finsupp.single j q))
    hAB
  rwa [coeff_hermitianPoly hq, coeff_hermitianPoly hq] at hc

/-- `hermitianPoly q A = hermitianPoly q B ↔ A = B` when `1 < q`. -/
theorem hermitianPoly_eq_iff {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 < q) {ι : Type*}
    [Fintype ι] (A B : Matrix ι ι R) :
    hermitianPoly q A = hermitianPoly q B ↔ A = B :=
  (hermitianPoly_injective hq).eq_iff

/-- `hermitianPoly q A = 0 ↔ A = 0` when `1 < q`. -/
@[simp]
theorem hermitianPoly_eq_zero_iff {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 < q)
    {ι : Type*} [Fintype ι] (A : Matrix ι ι R) :
    hermitianPoly q A = 0 ↔ A = 0 := by
  simpa using hermitianPoly_eq_iff hq A 0

/-- **Remark 2.1 (`Thesis.tex:113-123`)**: coordinate transformation `x_i ↦ ∑_k t_{ik} x_k`
(`linearSubst T`) pulls back `hermitianPoly q A` to `hermitianPoly q (Tᵀ * A * frobMatrix q T)`
whenever `q = p ^ e` in characteristic `p`. -/
theorem linearSubst_hermitianPoly {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : ℕ) {ι : Type*} [Fintype ι] (T A : Matrix ι ι R) :
    MvPolynomial.linearSubst T (hermitianPoly (p ^ e) A) =
      hermitianPoly (p ^ e) (Tᵀ * A * frobMatrix (p ^ e) T) := by
  have hpow : ∀ (f : ι → MvPolynomial ι R),
      (∑ l : ι, f l) ^ (p ^ e) = ∑ l : ι, f l ^ (p ^ e) := by
    intro f
    have : CharP (MvPolynomial ι R) p := inferInstance
    simpa only [iterateFrobenius_def] using
      map_sum (iterateFrobenius (MvPolynomial ι R) p e) f (Finset.univ : Finset ι)
  rw [MvPolynomial.linearSubst_eq_aeval]
  simp only [hermitianPoly_def, map_sum, map_mul, map_pow, aeval_C, aeval_X,
    MvPolynomial.algebraMap_eq]
  have hterm : ∀ i j : ι,
      C (A i j) * (∑ k : ι, C (T i k) * X k) * (∑ l : ι, C (T j l) * X l) ^ (p ^ e) =
        ∑ k : ι, ∑ l : ι,
          C (T i k * A i j * (T j l ^ (p ^ e))) * X k * X l ^ (p ^ e) := by
    intro i j
    rw [hpow, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_pow, ← C_pow, map_mul]
    ring
  simp_rw [hterm]
  trans ∑ k : ι, ∑ l : ι, ∑ i : ι, ∑ j : ι,
      C (T i k * A i j * T j l ^ (p ^ e)) * X k * X l ^ (p ^ e)
  · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hsum : (∑ i : ι, ∑ j : ι, C (T i k * A i j * T j l ^ (p ^ e)) * X k * X l ^ (p ^ e)) =
      C ((Tᵀ * A * frobMatrix (p ^ e) T) k l) * X k * X l ^ (p ^ e) := by
    simp_rw [← Finset.sum_mul, ← map_sum]
    congr 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  exact hsum

/-- Partial derivatives of `hermitianPoly q A` when `p ∣ q` in characteristic `p`:
`∂(f_A)/∂x_k = ∑ j, A k j * x_j ^ q`. -/
theorem pderiv_hermitianPoly {R : Type*} [CommRing R] {p q : ℕ} [CharP R p] (hpq : p ∣ q)
    {ι : Type*} [Fintype ι] (A : Matrix ι ι R) (k : ι) :
    MvPolynomial.pderiv k (hermitianPoly q A) = ∑ j : ι, C (A k j) * X j ^ q := by
  classical
  have hqR : (q : MvPolynomial ι R) = 0 := by
    obtain ⟨m, rfl⟩ := hpq
    have hp0 : (p : MvPolynomial ι R) = 0 :=
      (CharP.cast_eq_zero_iff (MvPolynomial ι R) p p).mpr dvd_rfl
    rw [Nat.cast_mul, hp0, zero_mul]
  simp only [hermitianPoly_def, map_sum, Derivation.leibniz, pderiv_X, pderiv_pow,
    pderiv_C, smul_eq_mul, hqR, zero_mul, mul_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Pi.single_eq_of_ne hik, mul_zero, mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Evaluation of `pderiv k (hermitianPoly q A)` at `v` equals `(A *ᵥ (v ^ q)) k`. -/
@[simp]
theorem eval_pderiv_hermitianPoly {R : Type*} [CommRing R] {p q : ℕ} [CharP R p] (hpq : p ∣ q)
    {ι : Type*} [Fintype ι] (A : Matrix ι ι R) (k : ι) (v : ι → R) :
    eval v (pderiv k (hermitianPoly q A)) = (A *ᵥ (fun j ↦ v j ^ q)) k := by
  rw [pderiv_hermitianPoly hpq]
  simp [Matrix.mulVec, dotProduct]

end HermitianPoly

section LocusAndScheme

/-- The projective hypersurface locus `X_A ⊆ ℙ k (ι → k)` cut out by `hermitianPoly q A`. -/
noncomputable def hermitianLocus {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι k) : Set (ℙ k (ι → k)) :=
  (hermitianPoly q A).hypersurfaceLocus

/-- Definitional unfolding of `hermitianLocus`. -/
theorem hermitianLocus_def {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι k) : hermitianLocus q A = (hermitianPoly q A).hypersurfaceLocus := by rfl

/-- Membership in `hermitianLocus` by homogeneous coordinates. -/
@[simp]
theorem mk_mem_hermitianLocus_iff {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι k) {v : ι → k} (hv : v ≠ 0) :
    Projectivization.mk k v hv ∈ hermitianLocus q A ↔
      ∑ i : ι, ∑ j : ι, A i j * v i * v j ^ q = 0 := by
  rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q A) v hv,
    eval_hermitianPoly]

/-- Representative evaluation criterion for `hermitianLocus`. -/
theorem mem_hermitianLocus_iff {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι]
    (A : Matrix ι ι k) (x : ℙ k (ι → k)) :
    x ∈ hermitianLocus q A ↔ ∑ i : ι, ∑ j : ι, A i j * x.rep i * x.rep j ^ q = 0 := by
  rw [hermitianLocus_def, mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q A),
    eval_hermitianPoly]

private noncomputable def linearSubstAlgEquiv {k : Type u} [Field k] {n : ℕ}
    (T : GL (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
    (MvPolynomial.linearSubst ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
      have hmul : ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
          (T : Matrix _ _ k) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
      have hmul : (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
          ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])

/-- The projective hypersurface scheme `Proj(k[X_0,…,X_n]/(f_A))` over `Spec k`. -/
noncomputable abbrev hermitianScheme {k : Type u} [Field k] (q : ℕ) {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Scheme.{u} :=
  TauCeti.AlgebraicGeometry.projectiveHypersurface (isHomogeneous_hermitianPoly q A)

private noncomputable def linearSubstQuotientEquiv {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    (MvPolynomial (Fin (n + 1)) k ⧸
        (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG).toIdeal) ≃ₐ[k]
      (MvPolynomial (Fin (n + 1)) k ⧸
        (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG').toIdeal) := by
  refine Ideal.quotientEquivAlg _ _ (linearSubstAlgEquiv T) ?_
  simp only [TauCeti.AlgebraicGeometry.projectiveHypersurface.toIdeal_ideal, Ideal.map_span,
    Set.image_singleton]
  have hφG : (linearSubstAlgEquiv T : _ →+* _) G = C c.1 * G' := hsub
  rw [hφG]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨C c⁻¹.1, ?_⟩
    rw [mul_right_comm, ← C_mul, Units.mul_inv, C_1, one_mul]
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨C c.1, mul_comm _ _⟩

private lemma linearSubst_symm_isHomogeneous {k : Type*} [Field k] {n m : ℕ}
    (T : GL (Fin (n + 1)) k) {p : MvPolynomial (Fin (n + 1)) k} (hp : p.IsHomogeneous m) :
    (MvPolynomial.linearSubst
      ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) p).IsHomogeneous m :=
  hp.linearSubst _

private noncomputable def linearSubstGradedHom {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG).quotientGrading →+*ᵍ
      (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG').quotientGrading where
  toRingHom := (linearSubstQuotientEquiv hG hG' T c hsub).toRingHom
  map_mem {m x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [mem_homogeneousSubmodule] at hp
    change linearSubstQuotientEquiv hG hG' T c hsub (Ideal.Quotient.mk _ p) ∈
      (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG').quotientGrading m
    rw [linearSubstQuotientEquiv, Ideal.quotientEquivAlg_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((mem_homogeneousSubmodule m _).mpr (hp.linearSubst _))

private noncomputable def linearSubstSymmGradedHom {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG').quotientGrading →+*ᵍ
      (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG).quotientGrading where
  toRingHom := (linearSubstQuotientEquiv hG hG' T c hsub).symm.toRingHom
  map_mem {m x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [mem_homogeneousSubmodule] at hp
    have hsymm : (linearSubstQuotientEquiv hG hG' T c hsub).symm (Ideal.Quotient.mk _ p) =
        Ideal.Quotient.mk _ ((linearSubstAlgEquiv T).symm p) := by
      rw [AlgEquiv.symm_apply_eq, linearSubstQuotientEquiv, Ideal.quotientEquivAlg_mk,
        AlgEquiv.apply_symm_apply]
    change (linearSubstQuotientEquiv hG hG' T c hsub).symm (Ideal.Quotient.mk _ p) ∈
      (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hG).quotientGrading m
    rw [hsymm]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((mem_homogeneousSubmodule m _).mpr (linearSubst_symm_isHomogeneous T hp))

private lemma linearSubstGradedHom_rightInverse {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    Function.RightInverse (linearSubstSymmGradedHom hG hG' T c hsub)
      (linearSubstGradedHom hG hG' T c hsub) :=
  fun x ↦ (linearSubstQuotientEquiv hG hG' T c hsub).apply_symm_apply x

private lemma linearSubstGradedHom_leftInverse {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    Function.LeftInverse (linearSubstSymmGradedHom hG hG' T c hsub)
      (linearSubstGradedHom hG hG' T c hsub) :=
  fun x ↦ (linearSubstQuotientEquiv hG hG' T c hsub).symm_apply_apply x

/-- Two projective hypersurfaces whose homogeneous defining polynomials differ by an invertible
linear substitution `linearSubst T G = C c.1 * G'` are isomorphic as schemes over `Spec k`. -/
noncomputable def schemeIsoOfLinearSubst {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    TauCeti.AlgebraicGeometry.projectiveHypersurface hG' ≅
      TauCeti.AlgebraicGeometry.projectiveHypersurface hG :=
  Proj.mapIso (linearSubstGradedHom hG hG' T c hsub) (linearSubstSymmGradedHom hG hG' T c hsub)
    (linearSubstGradedHom_rightInverse hG hG' T c hsub)
    (linearSubstGradedHom_leftInverse hG hG' T c hsub)

/-- `schemeIsoOfLinearSubst` is a scheme isomorphism over `Spec (.of k)`. -/
theorem schemeIsoOfLinearSubst_isOver {k : Type u} [Field k] {n d : ℕ}
    {G G' : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hG' : G'.IsHomogeneous d)
    (T : GL (Fin (n + 1)) k) (c : kˣ)
    (hsub : MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) G =
      MvPolynomial.C c.1 * G') :
    Scheme.Hom.IsOver (schemeIsoOfLinearSubst hG hG' T c hsub).hom (Spec (.of k)) where
  comp_over := by
    rw [schemeIsoOfLinearSubst, Proj.mapIso_hom, HomogeneousIdeal.over_proj_quotientGrading,
      HomogeneousIdeal.over_proj_quotientGrading]
    refine Proj.map_toSpecCoeff _ (linearSubstGradedHom hG hG' T c hsub) _ fun r ↦ Subtype.ext ?_
    change (linearSubstQuotientEquiv hG hG' T c hsub) (algebraMap k _ r) = algebraMap k _ r
    exact (linearSubstQuotientEquiv hG hG' T c hsub).commutes r

end LocusAndScheme

section EquivalenceAndAutomorphisms

/-- Hermitian congruence `A ~ B`: there exists `T ∈ GL ι k` such that `Tᵀ * A * T^(q) = B`. -/
def HermitianEquiv {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι k) : Prop :=
  ∃ T : GL ι k, (T : Matrix ι ι k)ᵀ * A * frobMatrix q (T : Matrix ι ι k) = B

/-- Definitional unfolding of `HermitianEquiv`. -/
theorem hermitianEquiv_def {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι k) :
    HermitianEquiv q A B =
      ∃ T : GL ι k, (T : Matrix ι ι k)ᵀ * A * frobMatrix q (T : Matrix ι ι k) = B := by rfl

/-- Unfolding `HermitianEquiv`. -/
@[simp]
theorem hermitianEquiv_iff {k : Type*} [Field k] (q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι k) :
    HermitianEquiv q A B ↔
      ∃ T : GL ι k, (T : Matrix ι ι k)ᵀ * A * frobMatrix q (T : Matrix ι ι k) = B := Iff.rfl

/-- Reflexivity of `HermitianEquiv` (when `0 < q`). -/
theorem hermitianEquiv_refl {k : Type*} [Field k] {q : ℕ} (hq : 0 < q) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι k) : HermitianEquiv q A A :=
  ⟨1, by simp [hq]⟩

/-- Symmetry of `HermitianEquiv` (when `q = p ^ e` in characteristic `p`). -/
theorem hermitianEquiv_symm {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι k}
    (h : HermitianEquiv (p ^ e) A B) : HermitianEquiv (p ^ e) B A := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T⁻¹, ?_⟩
  have hT_inv : ((T⁻¹ : GL ι k) : Matrix ι ι k)ᵀ * (T : Matrix ι ι k)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one]
  have hT_frob : frobMatrix (p ^ e) (T : Matrix ι ι k) *
      frobMatrix (p ^ e) ((T⁻¹ : GL ι k) : Matrix ι ι k) = 1 := by
    rw [← coe_frobGL p e, ← coe_frobGL p e, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul,
      mul_inv_cancel, map_one, Matrix.GeneralLinearGroup.coe_one]
  calc ((T⁻¹ : GL ι k) : Matrix ι ι k)ᵀ * B * frobMatrix (p ^ e) ((T⁻¹ : GL ι k) : Matrix ι ι k)
    _ = ((T⁻¹ : GL ι k) : Matrix ι ι k)ᵀ * ((T : Matrix ι ι k)ᵀ * A *
          frobMatrix (p ^ e) (T : Matrix ι ι k)) *
        frobMatrix (p ^ e) ((T⁻¹ : GL ι k) : Matrix ι ι k) := by rw [hT]
    _ = (((T⁻¹ : GL ι k) : Matrix ι ι k)ᵀ * (T : Matrix ι ι k)ᵀ) * A *
          (frobMatrix (p ^ e) (T : Matrix ι ι k) *
            frobMatrix (p ^ e) ((T⁻¹ : GL ι k) : Matrix ι ι k)) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [hT_inv, hT_frob, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of `HermitianEquiv` (when `q = p ^ e` in characteristic `p`). -/
theorem hermitianEquiv_trans {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Matrix ι ι k}
    (h1 : HermitianEquiv (p ^ e) A B) (h2 : HermitianEquiv (p ^ e) B C) :
    HermitianEquiv (p ^ e) A C := by
  obtain ⟨T₁, hT₁⟩ := h1
  obtain ⟨T₂, hT₂⟩ := h2
  refine ⟨T₁ * T₂, ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, frobMatrix_mul p e,
    ← hT₂, ← hT₁]
  simp only [Matrix.mul_assoc]

/-- `HermitianEquiv` preserves matrix rank (when `q = p ^ e` in characteristic `p`). -/
theorem HermitianEquiv.rank_eq {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι k}
    (h : HermitianEquiv (p ^ e) A B) : A.rank = B.rank := by
  obtain ⟨T, hT⟩ := h
  rw [← hT]
  have hT' : IsUnit ((T : Matrix ι ι k)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact T.det.isUnit
  have hTq : IsUnit (frobMatrix (p ^ e) (T : Matrix ι ι k)).det := by
    rw [det_frobMatrix p e]
    exact (T.det.isUnit.pow _)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hTq,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hT']

/-- `HermitianEquiv` preserves invertibility (`det ≠ 0`) when `q = p ^ e`. -/
theorem HermitianEquiv.det_ne_zero_iff {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι k}
    (h : HermitianEquiv (p ^ e) A B) : A.det ≠ 0 ↔ B.det ≠ 0 := by
  obtain ⟨T, hT⟩ := h
  rw [← hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_frobMatrix p e]
  have hT0 : (T : Matrix ι ι k).det ≠ 0 := T.det.ne_zero
  simp [hT0]

/-- `HermitianEquiv` preserves nonzero-ness when `q = p ^ e`. -/
theorem HermitianEquiv.ne_zero_iff {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι k}
    (h : HermitianEquiv (p ^ e) A B) : A ≠ 0 ↔ B ≠ 0 := by
  constructor
  · intro hA hB
    apply hA
    obtain ⟨T, hT⟩ := hermitianEquiv_symm p e h
    rw [hB, Matrix.mul_zero, Matrix.zero_mul] at hT
    exact hT.symm
  · intro hB hA
    apply hB
    obtain ⟨T, hT⟩ := h
    rw [hA, Matrix.mul_zero, Matrix.zero_mul] at hT
    exact hT.symm

/-- `HermitianEquiv` gives a scheme isomorphism `hermitianScheme q B ≅ hermitianScheme q A`
over `Spec (.of k)`. -/
noncomputable def HermitianEquiv.schemeIso {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k}
    (h : HermitianEquiv (p ^ e) A B) :
    hermitianScheme (p ^ e) B ≅ hermitianScheme (p ^ e) A :=
  let T := h.choose
  schemeIsoOfLinearSubst (isHomogeneous_hermitianPoly (p ^ e) A)
    (isHomogeneous_hermitianPoly (p ^ e) B) T 1 (by
      rw [linearSubst_hermitianPoly p e, h.choose_spec, Units.val_one, map_one, one_mul])

/-- `schemeIso` of `HermitianEquiv` is an isomorphism over `Spec (.of k)`. -/
theorem HermitianEquiv.schemeIso_isOver {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k}
    (h : HermitianEquiv (p ^ e) A B) :
    Scheme.Hom.IsOver (h.schemeIso p e).hom (Spec (.of k)) :=
  schemeIsoOfLinearSubst_isOver (isHomogeneous_hermitianPoly (p ^ e) A)
    (isHomogeneous_hermitianPoly (p ^ e) B) h.choose 1 (by
      rw [linearSubst_hermitianPoly p e, h.choose_spec, Units.val_one, map_one, one_mul])

/-- Pullback of `hermitianLocus` along `T : GL ι k` agrees with `linearSubst T`. -/
theorem preimage_smul_hermitianLocus {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T : GL ι k) (F : MvPolynomial ι k) {d : ℕ} (hF : F.IsHomogeneous d) :
    (fun x : ℙ k (ι → k) ↦ Matrix.ProjGenLinGroup.mk T • x) ⁻¹' F.hypersurfaceLocus =
      (MvPolynomial.linearSubst (T : Matrix ι ι k) F).hypersurfaceLocus := by
  ext x
  induction x using Projectivization.ind with | h v hv =>
  rw [Set.mem_preimage, Projectivization.PGL.mk_smul_mk T hv,
    mk_mem_hypersurfaceLocus_iff hF _ _,
    mk_mem_hypersurfaceLocus_iff (hF.linearSubst _) v hv, ← aeval_eq_eval,
    ← aeval_eq_eval, MvPolynomial.aeval_linearSubst]
  change (aeval ((T : Matrix ι ι k) *ᵥ v)) F = 0 ↔
    (aeval ((T : Matrix ι ι k).map (algebraMap k k) *ᵥ v)) F = 0
  simp [Matrix.map_id]

/-- `HermitianEquiv` induces a projective linear bijection on `hermitianLocus` extending to
`Matrix.ProjGenLinGroup ι k`. -/
theorem HermitianEquiv.exists_pgl_smul_image_hermitianLocus {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (e : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι k} (h : HermitianEquiv (p ^ e) A B) :
    ∃ g : Matrix.ProjGenLinGroup ι k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) B = hermitianLocus (p ^ e) A := by
  obtain ⟨T, hT⟩ := h
  refine ⟨Matrix.ProjGenLinGroup.mk T, ?_⟩
  have hpre : (fun x : ℙ k (ι → k) ↦ Matrix.ProjGenLinGroup.mk T • x) ⁻¹'
      hermitianLocus (p ^ e) A = hermitianLocus (p ^ e) B := by
    rw [hermitianLocus_def, preimage_smul_hermitianLocus T _ (isHomogeneous_hermitianPoly _ A),
      linearSubst_hermitianPoly p e, hT, hermitianLocus_def]
  rw [← hpre]
  exact Set.image_preimage_eq _ (MulAction.toPerm (Matrix.ProjGenLinGroup.mk T)).surjective

/-- Over an algebraically closed field `k`, `HermitianEquiv (p ^ e) A B` is equivalent to the
existence of `T : GL ι k` and `c : kˣ` such that
`linearSubst T (hermitianPoly (p ^ e) A) = C c.1 * hermitianPoly (p ^ e) B`. -/
theorem hermitianEquiv_iff_exists_linearSubst {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι k) :
    HermitianEquiv (p ^ e) A B ↔
      ∃ (T : GL ι k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix ι ι k) (hermitianPoly (p ^ e) A) =
          MvPolynomial.C c.1 * hermitianPoly (p ^ e) B := by
  have hq : 1 < p ^ e := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, 1, by rw [linearSubst_hermitianPoly p e, hT]; simp⟩
  · rintro ⟨T, c, hsub⟩
    rw [linearSubst_hermitianPoly p e, ← hermitianPoly_smul] at hsub
    have hmat := hermitianPoly_injective hq hsub
    obtain ⟨α, hα⟩ := exists_pow_eq_of_isAlgClosed (q := p ^ e + 1) (Nat.succ_pos _) c⁻¹.1
    have hα0 : α ≠ 0 := fun h ↦ by
      rw [h, zero_pow (Nat.succ_ne_zero _)] at hα
      exact c⁻¹.ne_zero hα.symm
    let u := Units.mk0 α hα0
    refine ⟨Matrix.GeneralLinearGroup.scalar ι u * T, ?_⟩
    have hdiag : ∀ r : k, Matrix.diagonal (fun _ : ι ↦ r) = r • (1 : Matrix ι ι k) := fun r ↦ by
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.transpose_mul, Matrix.diagonal_transpose,
      frobMatrix_mul p e, frobMatrix_diagonal (Nat.zero_lt_of_lt hq), hdiag, hdiag]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
      hmat]
    have hscal : u.1 ^ (p ^ e) * (u.1 * c.1) = 1 := by
      rw [← mul_assoc, mul_comm (u.1 ^ (p ^ e)), ← pow_succ']
      change α ^ (p ^ e + 1) * c.1 = 1
      rw [hα, Units.inv_mul]
    rw [hscal, one_smul]

/-- Subgroup `Aut(V_+(F)) ≤ Matrix.ProjGenLinGroup (Fin m) k` of projective linear automorphisms
preserving the homogeneous defining ideal `(F)`. -/
def projHypersurfaceAut {k : Type*} [Field k] {m : ℕ} (F : MvPolynomial (Fin m) k) :
    Subgroup (Matrix.ProjGenLinGroup (Fin m) k) where
  carrier := {g | ∃ M : GL (Fin m) k, Matrix.ProjGenLinGroup.mk M = g ∧
    ∃ c : kˣ, MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F = MvPolynomial.C c.1 * F}
  one_mem' := ⟨1, Matrix.ProjGenLinGroup.mk_one, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨M₁, rfl, c₁, h₁⟩ ⟨M₂, rfl, c₂, h₂⟩
    refine ⟨M₁ * M₂, map_mul _ M₁ M₂, c₁ * c₂, ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_mul, MvPolynomial.linearSubst_mul_apply, h₁, map_mul,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, h₂,
      Units.val_mul, map_mul]
    ring
  inv_mem' := by
    rintro _ ⟨M, rfl, c, h⟩
    let Minv : GL (Fin m) k := M⁻¹
    refine ⟨Minv, map_inv _ M, c⁻¹, ?_⟩
    have hid : MvPolynomial.linearSubst (Minv : Matrix (Fin m) (Fin m) k)
        (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F) = F := by
      rw [← MvPolynomial.linearSubst_mul_apply]
      have hmul : (M : Matrix (Fin m) (Fin m) k) * (Minv : Matrix (Fin m) (Fin m) k) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
    calc MvPolynomial.linearSubst (Minv : Matrix (Fin m) (Fin m) k) F
      _ = MvPolynomial.C c⁻¹.1 * MvPolynomial.linearSubst (Minv : Matrix (Fin m) (Fin m) k)
            (MvPolynomial.C c.1 * F) := by
          rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
            ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul]
      _ = MvPolynomial.C c⁻¹.1 * F := by rw [← h, hid]

/-- Unfolding membership in `projHypersurfaceAut`. -/
theorem mem_projHypersurfaceAut_iff {k : Type*} [Field k] {m : ℕ} (F : MvPolynomial (Fin m) k)
    (g : Matrix.ProjGenLinGroup (Fin m) k) :
    g ∈ projHypersurfaceAut F ↔
      ∃ M : GL (Fin m) k, Matrix.ProjGenLinGroup.mk M = g ∧
        ∃ c : kˣ, MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F =
          MvPolynomial.C c.1 * F := Iff.rfl

/-- Representative-independent form of membership in `projHypersurfaceAut`. -/
theorem mk_mem_projHypersurfaceAut_iff {k : Type*} [Field k] {m d : ℕ}
    {F : MvPolynomial (Fin m) k} (hF : F.IsHomogeneous d) (M : GL (Fin m) k) :
    Matrix.ProjGenLinGroup.mk M ∈ projHypersurfaceAut F ↔
      ∃ c : kˣ, MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F =
        MvPolynomial.C c.1 * F := by
  constructor
  · rintro ⟨N, hNM, c, hN⟩
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hNM
    have hu_eq : (N : Matrix (Fin m) (Fin m) k) *
        Matrix.GeneralLinearGroup.scalar (Fin m) u = (M : Matrix (Fin m) (Fin m) k) := by
      simpa [Matrix.GeneralLinearGroup.coe_mul] using
        congrArg (fun X : GL (Fin m) k ↦ (X : Matrix (Fin m) (Fin m) k)) hu
    have hdiag : (Matrix.GeneralLinearGroup.scalar (Fin m) u : Matrix (Fin m) (Fin m) k) =
        u.1 • (1 : Matrix (Fin m) (Fin m) k) := by
      ext i j
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.one_apply]
    have hsc : (N : Matrix (Fin m) (Fin m) k) * (u.1 • (1 : Matrix (Fin m) (Fin m) k)) =
        u.1 • (N : Matrix (Fin m) (Fin m) k) := by simp
    have hsubM : MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F =
        MvPolynomial.C (u.1 ^ d * c.1) * F := by
      rw [← hu_eq, hdiag, hsc, hF.linearSubst_smul, hN, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, mul_comm (u.1 ^ d)]
    exact ⟨u ^ d * c, by simpa using hsubM⟩
  · intro h
    exact ⟨M, rfl, h⟩

/-- Matrix characterization of `projHypersurfaceAut (hermitianPoly (p ^ e) A)` when `0 < e`:
`[M] ∈ Aut(X_A)` iff `∃ δ : kˣ, Mᵀ * A * M^(q) = δ • A`. -/
theorem mk_mem_projHypersurfaceAut_hermitianPoly_iff {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ} (A : Matrix (Fin m) (Fin m) k)
    (M : GL (Fin m) k) :
    Matrix.ProjGenLinGroup.mk M ∈ projHypersurfaceAut (hermitianPoly (p ^ e) A) ↔
      ∃ δ : kˣ, (M : Matrix (Fin m) (Fin m) k)ᵀ * A *
        frobMatrix (p ^ e) (M : Matrix (Fin m) (Fin m) k) = δ.1 • A := by
  have hq : 1 < p ^ e := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  rw [mk_mem_projHypersurfaceAut_iff (isHomogeneous_hermitianPoly (p ^ e) A)]
  refine exists_congr fun δ ↦ ?_
  rw [linearSubst_hermitianPoly p e, ← hermitianPoly_smul, hermitianPoly_eq_iff hq]

/-- Projective point-set stabilizer `{ g | g '' F.hypersurfaceLocus = F.hypersurfaceLocus }`. -/
def projLocusStab {k : Type*} [Field k] {m : ℕ} (F : MvPolynomial (Fin m) k) :
    Subgroup (Matrix.ProjGenLinGroup (Fin m) k) where
  carrier := {g | (fun x ↦ g • x) '' F.hypersurfaceLocus = F.hypersurfaceLocus}
  one_mem' := by simp
  mul_mem' := by
    intro g₁ g₂ hg₁ hg₂
    change (fun x ↦ (g₁ * g₂) • x) '' F.hypersurfaceLocus = F.hypersurfaceLocus
    have hcomp : (fun x : ℙ k (Fin m → k) ↦ (g₁ * g₂) • x) =
        (fun x ↦ g₁ • x) ∘ (fun x ↦ g₂ • x) := funext fun x ↦ mul_smul g₁ g₂ x
    rw [hcomp, Set.image_comp, hg₂, hg₁]
  inv_mem' := by
    intro g hg
    change (fun x ↦ g⁻¹ • x) '' F.hypersurfaceLocus = F.hypersurfaceLocus
    conv_lhs => rw [← hg]
    rw [← Set.image_comp]
    simp

/-- Unfolding membership in `projLocusStab`. -/
theorem mem_projLocusStab_iff {k : Type*} [Field k] {m : ℕ} (F : MvPolynomial (Fin m) k)
    (g : Matrix.ProjGenLinGroup (Fin m) k) :
    g ∈ projLocusStab F ↔ (fun x ↦ g • x) '' F.hypersurfaceLocus = F.hypersurfaceLocus := Iff.rfl

private lemma dvd_of_squarefree_dvd_pow {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] :
    ∀ {f g : R} {n : ℕ}, Squarefree f → f ∣ g ^ n → f ∣ g := by
  intro f g n hf hdvd
  suffices h : ∀ f : R, Squarefree f → ∀ g : R, f ∣ g ^ n → f ∣ g from h f hf g hdvd
  intro f₀ hf₀
  induction f₀ using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro g' _
    exact (not_isUnit_zero (hf₀ 0 (by simp))).elim
  | unit u hu =>
    intro g' _
    exact hu.dvd
  | mul f' p _ hp ih =>
    intro g' hdvd'
    have hpf : p ∣ p * f' := dvd_mul_right p f'
    have hsf' : Squarefree f' := hf₀.of_mul_right
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hpg : p ∣ g' := hp_prime.dvd_of_dvd_pow (hpf.trans hdvd')
    obtain ⟨g'', rfl⟩ := hpg
    have hrel : ¬ p ∣ f' := fun hpf' ↦ hp.not_isUnit (hf₀ p (mul_dvd_mul_left p hpf'))
    have hcancel : ∀ {b : R}, f' ∣ p * b → f' ∣ b := by
      rintro b ⟨d, hd⟩
      rcases hp_prime.dvd_or_dvd (⟨b, hd.symm⟩ : p ∣ f' * d) with hpf' | ⟨d', rfl⟩
      · exact (hrel hpf').elim
      · refine ⟨d', mul_left_cancel₀ hp_prime.ne_zero ?_⟩
        linear_combination hd
    have hcancel_pow : ∀ (k : ℕ) {b : R}, f' ∣ p ^ k * b → f' ∣ b := by
      intro k
      induction k with
      | zero => intro b hb; simpa using hb
      | succ k ihk =>
        intro b hb
        apply ihk
        apply hcancel
        convert hb using 1
        ring
    have hf'_dvd : f' ∣ g'' := by
      apply ih hsf' g''
      cases n with
      | zero =>
        simp only [pow_zero] at hdvd' ⊢
        exact dvd_trans (dvd_mul_left f' p) hdvd'
      | succ k =>
        apply hcancel_pow k
        obtain ⟨r, hr⟩ := hdvd'
        refine ⟨r, mul_left_cancel₀ hp_prime.ne_zero ?_⟩
        rw [mul_pow, pow_succ'] at hr
        linear_combination hr
    exact mul_dvd_mul_left p hf'_dvd

private lemma isRadical_span_singleton_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f : R} (hf : Squarefree f) : (Ideal.span {f}).IsRadical := by
  intro g ⟨n, hn⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  exact dvd_of_squarefree_dvd_pow hf hn

/-- For any nonzero squarefree homogeneous polynomial `F` of degree `1 ≤ d` over an algebraically
closed field `k`, the hypersurface automorphism group equals the point-set stabilizer in `PGL`. -/
theorem projHypersurfaceAut_eq_projLocusStab_of_squarefree {k : Type*} [Field k] [IsAlgClosed k]
    {m d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin m) k} (hF : F.IsHomogeneous d)
    (hsf : Squarefree F) : projHypersurfaceAut F = projLocusStab F := by
  ext g
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [mk_mem_projHypersurfaceAut_iff hF, mem_projLocusStab_iff]
  constructor
  · rintro ⟨c, hM⟩
    have hpre : (fun x : ℙ k (Fin m → k) ↦ Matrix.ProjGenLinGroup.mk M • x) ⁻¹'
        F.hypersurfaceLocus = F.hypersurfaceLocus := by
      rw [preimage_smul_hermitianLocus M F hF, hM]
      ext x
      induction x using Projectivization.ind with | h v hv =>
      rw [mk_mem_hypersurfaceLocus_iff (by
        simpa using (isHomogeneous_C (Fin m) c.1).mul hF) v hv,
        mk_mem_hypersurfaceLocus_iff hF v hv, eval_mul, eval_C, mul_eq_zero,
        or_iff_right c.ne_zero]
    have hsurj : Function.Surjective
        (fun x : ℙ k (Fin m → k) ↦ Matrix.ProjGenLinGroup.mk M • x) :=
      (MulAction.toPerm (Matrix.ProjGenLinGroup.mk M)).surjective
    conv_lhs => rw [← hpre]
    exact Set.image_preimage_eq _ hsurj
  · intro hstab
    have heq_loc : (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F).hypersurfaceLocus =
        F.hypersurfaceLocus := by
      rw [← preimage_smul_hermitianLocus M F hF]
      ext x
      constructor
      · intro hx
        change Matrix.ProjGenLinGroup.mk M • x ∈ F.hypersurfaceLocus at hx
        rw [← hstab] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        rwa [← MulAction.injective (Matrix.ProjGenLinGroup.mk M) hyx]
      · intro hx
        have hmem : Matrix.ProjGenLinGroup.mk M • x ∈ F.hypersurfaceLocus := by
          rw [← hstab]
          exact ⟨x, hx, rfl⟩
        exact hmem
    have hradF : (Ideal.span {F}).IsRadical := isRadical_span_singleton_of_squarefree hsf
    let Minv : GL (Fin m) k := M⁻¹
    let φ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k))
        (MvPolynomial.linearSubst (Minv : Matrix (Fin m) (Fin m) k))
        (by
          ext i
          simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
          have hmul : (Minv : Matrix (Fin m) (Fin m) k) * (M : Matrix (Fin m) (Fin m) k) =
              1 := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.GeneralLinearGroup.coe_one]
          rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
        (by
          ext i
          simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
          have hmul : (M : Matrix (Fin m) (Fin m) k) * (Minv : Matrix (Fin m) (Fin m) k) =
              1 := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.GeneralLinearGroup.coe_one]
          rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
    have hsfM : Squarefree (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F) := by
      intro d hdvd
      have hdvd' : φ.symm d * φ.symm d ∣ F := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨φ.symm q, ?_⟩
        have h1 : φ.symm (φ F) = φ.symm (d * d * q) := congrArg φ.symm hq
        rw [φ.symm_apply_apply, map_mul, map_mul] at h1
        exact h1
      have hu := hsf (φ.symm d) hdvd'
      simpa using hu.map φ.toRingEquiv
    have hradM :
        (Ideal.span {MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F}).IsRadical :=
      isRadical_span_singleton_of_squarefree hsfM
    have hI1 : Projectivization.projVanishingIdeal k F.hypersurfaceLocus = Ideal.span {F} := by
      rw [MvPolynomial.hypersurfaceLocus_def,
        Projectivization.projVanishingIdeal_zeroLocus_eq_radical
          (d := fun _ : Unit ↦ d) (fun _ ↦ hF) (fun _ ↦ hd)]
      simpa using hradF.radical
    have hI2 : Projectivization.projVanishingIdeal k
        (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F).hypersurfaceLocus =
        Ideal.span {MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F} := by
      rw [MvPolynomial.hypersurfaceLocus_def,
        Projectivization.projVanishingIdeal_zeroLocus_eq_radical
          (d := fun _ : Unit ↦ d) (fun _ ↦ hF.linearSubst _) (fun _ ↦ hd)]
      simpa using hradM.radical
    have hspan : Ideal.span {MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F} =
        Ideal.span {F} := by
      rw [← hI2, heq_loc, hI1]
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hspan).symm
    obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    exact ⟨Units.mk0 c hc.ne_zero, by rw [← hu, mul_comm, huc]; rfl⟩

end EquivalenceAndAutomorphisms

section NormalForms

/-- The `r × r` subdiagonal Jordan shift matrix `E_r` (`Thesis.tex:53-59`). -/
def shiftBlock (R : Type*) [Zero R] [One R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  fun (i j : Fin r) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `shiftBlock`. -/
theorem shiftBlock_def (R : Type*) [Zero R] [One R] (r : ℕ) :
    shiftBlock R r = fun (i j : Fin r) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `shiftBlock`. -/
@[simp, grind =]
theorem shiftBlock_apply (R : Type*) [Zero R] [One R] (r : ℕ) (i j : Fin r) :
    shiftBlock R r i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- `E_1 = (0)`. -/
@[simp]
theorem shiftBlock_one (R : Type*) [Zero R] [One R] : shiftBlock R 1 = 0 := by
  ext i j; fin_cases i; fin_cases j; simp

/-- The normal-form matrix `W_s = blockDiag(I_s, E_{n - s + 1})` of size `(n + 1) × (n + 1)`
(`Thesis.tex:64-70`). -/
def normalFormMatrix (R : Type*) [Zero R] [One R] (n s : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) < s then (if i = j then 1 else 0)
    else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `normalFormMatrix`. -/
theorem normalFormMatrix_def (R : Type*) [Zero R] [One R] (n s : ℕ) :
    normalFormMatrix R n s = fun (i j : Fin (n + 1)) ↦
      if (i : ℕ) < s then (if i = j then 1 else 0)
      else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entry formula for `normalFormMatrix`. -/
@[simp, grind =]
theorem normalFormMatrix_apply (R : Type*) [Zero R] [One R] (n s : ℕ) (i j : Fin (n + 1)) :
    normalFormMatrix R n s i j =
      if (i : ℕ) < s then (if i = j then 1 else 0)
      else if s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- `W_0 = E_{n+1}` (Remark 2.9, `Thesis.tex:566`). -/
theorem normalFormMatrix_zero (R : Type*) [Zero R] [One R] (n : ℕ) :
    normalFormMatrix R n 0 = shiftBlock R (n + 1) := by
  ext i j; simp [normalFormMatrix_apply, shiftBlock_apply]

/-- The last column of `W_s` is zero when `s ≤ n`. -/
theorem normalFormMatrix_last_col (R : Type*) [Zero R] [One R] {n s : ℕ} (hs : s ≤ n)
    (i : Fin (n + 1)) : normalFormMatrix R n s i (Fin.last n) = 0 := by
  rw [normalFormMatrix_apply]
  split_ifs with h1 h2 h3
  · subst h2; simp at h1; omega
  · rfl
  · simp only [Fin.val_last] at h3; omega
  · rfl

/-- The row `s` of `W_s` is identically zero when `s ≤ n`. -/
theorem normalFormMatrix_row_s (R : Type*) [Zero R] [One R] {n s : ℕ} (hs : s ≤ n)
    (j : Fin (n + 1)) : normalFormMatrix R n s ⟨s, Nat.lt_succ_of_le hs⟩ j = 0 := by
  rw [normalFormMatrix_apply]
  split_ifs with h1 h2 h3
  · simp at h1
  · rfl
  · simp at h3; omega
  · rfl

/-- Kernel of `W_s` is spanned by `e_n = (0, …, 0, 1)` whenever `s ≤ n`. -/
theorem normalFormMatrix_mulVec_eq_zero_iff {k : Type*} [Field k] {n s : ℕ} (hs : s ≤ n)
    (v : Fin (n + 1) → k) :
    normalFormMatrix k n s *ᵥ v = 0 ↔ ∀ j : Fin (n + 1), (j : ℕ) < n → v j = 0 := by
  constructor
  · intro hv j hj
    by_cases hjs : (j : ℕ) < s
    · have hi := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, normalFormMatrix_apply, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single j] at hi
      · simpa [hjs] using hi
      · intro l _ hlj; simp [hjs, hlj.symm]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
    · let i : Fin (n + 1) := ⟨j + 1, by omega⟩
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, normalFormMatrix_apply, Pi.zero_apply] at hi
      have his : ¬ (i : ℕ) < s := by simp [i]; omega
      rw [Finset.sum_eq_single j] at hi
      · have hsj : s ≤ (j : ℕ) := by omega
        simpa [i, his, hsj] using hi
      · intro l _ hlj
        have : ¬ (i : ℕ) = (l : ℕ) + 1 := fun h ↦ hlj (Fin.ext (by simp [i] at h; omega))
        simp [his, this]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
  · intro hv
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [normalFormMatrix_apply]
    split_ifs with _ hij hcomp
    · subst hij; rw [hv i (by omega), mul_zero]
    · exact zero_mul _
    · rw [hv j (by omega), mul_zero]
    · exact zero_mul _

/-- `Matrix.rank (W_s) = n` for all `0 ≤ s ≤ n`. -/
theorem normalFormMatrix_rank {k : Type*} [Field k] {n s : ℕ} (hs : s ≤ n) :
    (normalFormMatrix k n s).rank = n := by
  let f : Fin n → Fin (n + 1) := fun j ↦
    if (j : ℕ) < s then j.castSucc else j.succ
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val hab)
    · have := congrArg Fin.val hab; simp at this; omega
    · have := congrArg Fin.val hab; simp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  have hcol : ∀ j : Fin n, (normalFormMatrix k n s).col j.castSucc = Pi.single (f j) 1 := by
    intro j
    ext i
    rw [Matrix.col_apply, normalFormMatrix_apply, Pi.single_apply]
    dsimp only [f]
    by_cases hjs : (j : ℕ) < s <;> by_cases his : (i : ℕ) < s
    · simp only [hjs, his, ↓reduceIte]
    · have hne : i ≠ j.castSucc := fun h ↦ his (by simpa [h] using hjs)
      have hne' : ¬ (s ≤ (j.castSucc : ℕ) ∧ (i : ℕ) = (j.castSucc : ℕ) + 1) := by
        rintro ⟨h, _⟩; simp at h; omega
      simp only [hjs, his, hne, hne', ↓reduceIte]
    · have hne1 : i ≠ j.castSucc := fun h ↦ hjs (by simpa [h] using his)
      have hne2 : i ≠ j.succ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [hjs, his, hne1, hne2, ↓reduceIte]
    · have hsj : s ≤ (j.castSucc : ℕ) := by simp; omega
      by_cases hij : i = j.succ
      · subst hij
        have hns : ¬ (j.succ : ℕ) < s := his
        have hval : (j.succ : ℕ) = (j.castSucc : ℕ) + 1 := rfl
        rw [ite_eq_right_iff.mpr (fun h ↦ (hns h).elim)]
        simp only [hjs, hsj, hval, and_self, ↓reduceIte]
      · have hij' : ¬ (s ≤ (j.castSucc : ℕ) ∧ (i : ℕ) = (j.castSucc : ℕ) + 1) :=
          fun ⟨_, h⟩ ↦ hij (Fin.ext (by simp [Fin.val_succ] at *; omega))
        simp only [hjs, his, hij, hij', ↓reduceIte]
  have hmulVec_eq_sum : ∀ v : Fin (n + 1) → k,
      normalFormMatrix k n s *ᵥ v = ∑ j, v j • (normalFormMatrix k n s).col j := by
    intro v; ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hrange : LinearMap.range (normalFormMatrix k n s).mulVecLin =
      Submodule.span k (Set.range fun j : Fin n ↦ Pi.single (f j) (1 : k)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, hmulVec_eq_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj_last : j = Fin.last n
      · subst hj_last
        have hc0 : (normalFormMatrix k n s).col (Fin.last n) = 0 := by
          ext i; exact normalFormMatrix_last_col k hs i
        simp [hc0]
      · let j₀ : Fin n := ⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
          (fun h ↦ hj_last (Fin.ext h))⟩
        have hj_eq : j = j₀.castSucc := Fin.ext rfl
        rw [hj_eq, hcol j₀]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j₀))
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j.castSucc 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      exact hcol j
  have hli : LinearIndependent k (fun j : Fin n ↦ (Pi.single (f j) 1 : Fin (n + 1) → k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hfj := congrFun hc (f j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfj
    rw [Finset.sum_eq_single j] at hfj
    · simpa using hfj
    · intro b _ hbj
      have hne : f j ≠ f b := fun h ↦ hbj (hf_inj h.symm)
      simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- `W_s ≠ 0` whenever `1 ≤ n` and `s ≤ n`. -/
theorem normalFormMatrix_ne_zero (R : Type*) [Ring R] [Nontrivial R] {n s : ℕ} (hn : 1 ≤ n)
    (hs : s ≤ n) : normalFormMatrix R n s ≠ 0 := by
  intro h0
  by_cases hs0 : s = 0
  · subst hs0
    have h := congrFun (congrFun h0 ⟨1, by omega⟩) 0
    simp [normalFormMatrix_apply] at h
  · have h := congrFun (congrFun h0 0) 0
    simp [normalFormMatrix_apply, Nat.pos_of_ne_zero hs0] at h

end NormalForms

end Papers.arxiv_1604_01936
