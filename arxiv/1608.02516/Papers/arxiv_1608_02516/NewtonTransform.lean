module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fortuné Massamba, Samuel Ssekajja, "Higher
   order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact
   manifolds", arXiv:1608.02516, https://arxiv.org/abs/1608.02516. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.Vieta
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeGauss
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeIdentities
public import PaperLib.Geometry.Contact.IndefiniteFlatKenmotsu
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Higher-Order Mean Curvatures and Newton Transformations

This module formalizes Section 3 of Massamba–Ssekajja (`arXiv:1608.02516v1`):

- Algebraic invariants of an endomorphism `A : V →ₗ[ℝ] V` over a finite-dimensional real vector
  space `V` (`d = Module.finrank ℝ V`):
  - `higherMeanCurv A r`: $S_r(A) = (-1)^r \mathrm{coeff}_{d-r}(Q_A)$ for $r \le d$ and $0$ for
    $r > d$ (where $Q_A(t) = A.\mathrm{charpoly}$), equal to $\sigma_r(\kappa_0, \dots,
    \kappa_{d-1})$ when $A$ is diagonalizable (`higherMeanCurv_eq_esymm_of_diagonal`).
  - `normMeanCurv A r`: $H_r(A) = \binom{d}{r}^{-1} S_r(A)$ ($H_0 = 1$, $H_1 = d^{-1}
    \mathrm{tr}(A)$).
  - `newtonTrans A r`: $T_r(A) = \sum_{\alpha=0}^{r} (-1)^\alpha S_\alpha(A)\, A^{r-\alpha}$.
  - Recurrence `(3.3)` (`newtonTrans_succ`), Cayley–Hamilton vanishing `T_d(A) = 0`
    (`newtonTrans_finrank_eq_zero`), commutativity `Commute (newtonTrans A r) A`, self-adjointness
    with respect to any bilinear form making `A` self-adjoint (`bilin_newtonTrans_symm`), and
    eigenvector action `T_r Z_β = (-1)^r S_r^β Z_β` (`newtonTrans_apply_basis`, Eq. `(3.13)`).
  - Trace identities `(3.14)` (`trace_newtonTrans`, `tr(T_r) = (-1)^r (d - r) S_r`), `(3.15)`
    (`trace_comp_newtonTrans`, `tr(A ∘ T_{r-1}) = (-1)^{r-1} r S_r`), and `(3.16)`
    (`trace_sq_comp_newtonTrans`, `tr(A^2 ∘ T_{r-1}) = (-1)^r (-S_1 S_r + (r + 1) S_{r+1})`),
    plus the Fréchet/directional derivative identity `(3.17)` (`hasDerivAt_higherMeanCurv`,
    `mfderiv_higherMeanCurv_endo_eq`).
- Specialization to half-lightlike submanifolds (`meanCurvStar`, `normMeanCurvStar`,
  `newtonTransStar`, `meanCurvN`, `newtonTransN`, `r`-umbilical `IsRUmbilical`, `r`-maximal
  `IsRMaximal`, and the screen-change transformations `(3.4)–(3.7)` relating $A_E^*$ and
  $A_E'^*$ with the corrected radical-shifted Newton identity vs. Eqs. `(3.9)–(3.11)`).

All declarations are strictly inside `namespace Papers.arxiv_1608_02516` under standard Lean
axioms.
-/

public section

open Bundle CovariantDerivative Function Manifold Polynomial TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1608_02516

section LinearAlgebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Higher-order mean curvature** $S_r(A)$ of a linear endomorphism $A : V \to_\mathbb{R} V$
($d = \dim V$): $S_r(A) = (-1)^r \mathrm{coeff}_{d - r}(A.\mathrm{charpoly})$ for $r \le d$, and
$0$ for $r > d$. In Section 3, $Q_A(t) = \det(t\mathbb{I} - A) = \sum_{\alpha=0}^{d}
(-1)^\alpha S_\alpha(A)\,t^{d-\alpha}$. -/
def higherMeanCurv (A : V →ₗ[ℝ] V) (r : ℕ) : ℝ :=
  if r ≤ Module.finrank ℝ V then (-1 : ℝ) ^ r * A.charpoly.coeff (Module.finrank ℝ V - r)
  else 0

/-- Unapplied definition of `higherMeanCurv`. -/
theorem higherMeanCurv_def (A : V →ₗ[ℝ] V) (r : ℕ) :
    higherMeanCurv A r =
      if r ≤ Module.finrank ℝ V then (-1 : ℝ) ^ r * A.charpoly.coeff (Module.finrank ℝ V - r)
      else 0 := by rfl

theorem higherMeanCurv_of_le (A : V →ₗ[ℝ] V) {r : ℕ} (hr : r ≤ Module.finrank ℝ V) :
    higherMeanCurv A r = (-1 : ℝ) ^ r * A.charpoly.coeff (Module.finrank ℝ V - r) := by
  rw [higherMeanCurv_def]; exact ite_eq_left hr

@[simp] theorem higherMeanCurv_of_gt (A : V →ₗ[ℝ] V) {r : ℕ} (hr : Module.finrank ℝ V < r) :
    higherMeanCurv A r = 0 := by
  rw [higherMeanCurv_def]; exact ite_eq_right (not_le.mpr hr)

/-- $S_0(A) = 1$ (since `A.charpoly` is monic of degree `finrank ℝ V`). -/
@[simp] theorem higherMeanCurv_zero (A : V →ₗ[ℝ] V) : higherMeanCurv A 0 = 1 := by
  rw [higherMeanCurv_of_le A (Nat.zero_le _), pow_zero, one_mul, Nat.sub_zero,
    ← LinearMap.charpoly_natDegree A]
  exact A.charpoly_monic.leadingCoeff

/-- Characteristic polynomial expansion in terms of `higherMeanCurv`:
$Q_A(t) = \sum_{\alpha=0}^{d} (-1)^\alpha S_\alpha(A)\, X^{d - \alpha}$. -/
theorem charpoly_eq_sum_higherMeanCurv (A : V →ₗ[ℝ] V) :
    A.charpoly = ∑ α ∈ Finset.range (Module.finrank ℝ V + 1),
      C ((-1 : ℝ) ^ α * higherMeanCurv A α) * X ^ (Module.finrank ℝ V - α) := by
  set d := Module.finrank ℝ V
  have hdeg : A.charpoly.natDegree = d := A.charpoly_natDegree
  ext k
  change A.charpoly.coeff k =
    (∑ α ∈ Finset.range (d + 1), C ((-1 : ℝ) ^ α * higherMeanCurv A α) * X ^ (d - α)).coeff k
  rw [finsetSum_coeff]
  by_cases hk : k ≤ d
  · have hsingle :
        (C ((-1 : ℝ) ^ (d - k) * higherMeanCurv A (d - k)) * X ^ (d - (d - k))).coeff k =
          (-1 : ℝ) ^ (d - k) * higherMeanCurv A (d - k) := by
      rw [coeff_C_mul_X_pow, ite_eq_left (Nat.sub_sub_self hk).symm]
    have hsum : ∑ α ∈ Finset.range (d + 1),
        (C ((-1 : ℝ) ^ α * higherMeanCurv A α) * X ^ (d - α)).coeff k =
        (-1 : ℝ) ^ (d - k) * higherMeanCurv A (d - k) := by
      rw [← hsingle]
      refine Finset.sum_eq_single (d - k) (fun α hα hne ↦ ?_) (fun hnot ↦ ?_)
      · rw [coeff_C_mul_X_pow]
        split_ifs with heq
        · exfalso; apply hne
          have hαle : α ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
          omega
        · rfl
      · exfalso; apply hnot
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le d k))
    rw [hsum, higherMeanCurv_of_le A (Nat.sub_le d k), Nat.sub_sub_self hk, ← mul_assoc,
      ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
  · have hkgt : A.charpoly.natDegree < k := by rw [hdeg]; omega
    rw [coeff_eq_zero_of_natDegree_lt hkgt]
    refine Eq.symm (Finset.sum_eq_zero fun α hα ↦ ?_)
    rw [coeff_C_mul_X_pow]
    split_ifs with heq
    · exfalso; exact hk (heq ▸ Nat.sub_le d α)
    · rfl

/-- $S_1(A) = \mathrm{tr}(A)$ (Section 3). -/
@[simp] theorem higherMeanCurv_one (A : V →ₗ[ℝ] V) :
    higherMeanCurv A 1 = LinearMap.trace ℝ V A := by
  by_cases h0 : Module.finrank ℝ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp h0
    have hA0 : A = 0 := Subsingleton.elim A 0
    rw [higherMeanCurv_of_gt A (by omega), hA0, map_zero]
  · have hpos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero h0
    rw [higherMeanCurv_of_le A hpos, pow_one]
    let b := Module.finBasis ℝ V
    have : Nonempty (Fin (Module.finrank ℝ V)) := ⟨⟨0, hpos⟩⟩
    rw [LinearMap.trace_eq_matrix_trace ℝ b A, ← LinearMap.charpoly_toMatrix A b,
      Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
    ring

/-- Normalized $r$-th mean curvature $H_r(A) = \binom{\dim V}{r}^{-1} S_r(A)$ (Section 3). -/
def normMeanCurv (A : V →ₗ[ℝ] V) (r : ℕ) : ℝ :=
  ((Nat.choose (Module.finrank ℝ V) r : ℝ)⁻¹) * higherMeanCurv A r

/-- Unapplied definition of `normMeanCurv`. -/
theorem normMeanCurv_def (A : V →ₗ[ℝ] V) (r : ℕ) :
    normMeanCurv A r = ((Nat.choose (Module.finrank ℝ V) r : ℝ)⁻¹) * higherMeanCurv A r := by rfl

/-- $H_0(A) = 1$. -/
@[simp] theorem normMeanCurv_zero (A : V →ₗ[ℝ] V) : normMeanCurv A 0 = 1 := by
  rw [normMeanCurv_def, higherMeanCurv_zero, Nat.choose_zero_right]; norm_num

/-- $H_1(A) = (\dim V)^{-1}\,\mathrm{tr}(A)$. -/
theorem normMeanCurv_one (A : V →ₗ[ℝ] V) :
    normMeanCurv A 1 = ((Module.finrank ℝ V : ℝ)⁻¹) * LinearMap.trace ℝ V A := by
  rw [normMeanCurv_def, higherMeanCurv_one, Nat.choose_one_right]

/-- Diagonalizable eigenvalue formula for `higherMeanCurv`: if `A` has an eigenvector basis
`b : Module.Basis ι ℝ V` with eigenvalues `κ : ι → ℝ` (`A (b i) = κ i • b i`), then
$S_r(A) = \sigma_r(\{\kappa_i\}_{i \in \iota})$ (`(Finset.univ.val.map κ).esymm r`). -/
theorem higherMeanCurv_eq_esymm_of_basis {ι : Type*} [Fintype ι]
    {A : V →ₗ[ℝ] V} (b : Module.Basis ι ℝ V) (κ : ι → ℝ) (hκ : ∀ i, A (b i) = κ i • b i)
    (r : ℕ) :
    higherMeanCurv A r = (Finset.univ.val.map κ).esymm r := by
  classical
  have hmat : LinearMap.toMatrix b b A = Matrix.diagonal κ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hκ j, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all [eq_comm]
  have hcp : A.charpoly = ((Finset.univ.val.map κ).map (fun t ↦ X - C t)).prod := by
    rw [← LinearMap.charpoly_toMatrix A b, hmat, Matrix.charpoly_diagonal,
      Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hcard : (Finset.univ.val.map κ).card = Module.finrank ℝ V := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Module.finrank_eq_card_basis b]
  by_cases hr : r ≤ Module.finrank ℝ V
  · have hk : Module.finrank ℝ V - r ≤ (Finset.univ.val.map κ).card := by omega
    rw [higherMeanCurv_of_le A hr, hcp, Multiset.prod_X_sub_C_coeff _ hk, hcard,
      Nat.sub_sub_self hr, ← mul_assoc, ← pow_add, ← two_mul,
      Even.neg_one_pow (even_two_mul r), one_mul]
  · have hgt : Module.finrank ℝ V < r := Nat.lt_of_not_ge hr
    rw [higherMeanCurv_of_gt A hgt, Finset.esymm_map_val]
    have hcard_univ : (Finset.univ : Finset ι).card < r := by
      rw [Finset.card_univ, ← Module.finrank_eq_card_basis b]; exact hgt
    rw [Finset.powersetCard_eq_empty.mpr hcard_univ, Finset.sum_empty]

end LinearAlgebraic

section NewtonTransformations

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Newton transformation** $T_r(A) : V \to_\mathbb{R} V$ of order `r` associated to an
endomorphism $A : V \to_\mathbb{R} V$:
$T_r(A) = \sum_{\alpha=0}^{r} (-1)^\alpha S_\alpha(A)\, A^{r - \alpha}$. -/
def newtonTrans (A : V →ₗ[ℝ] V) (r : ℕ) : V →ₗ[ℝ] V :=
  ∑ α ∈ Finset.range (r + 1), ((-1 : ℝ) ^ α * higherMeanCurv A α) • A ^ (r - α)

/-- Unapplied definition of `newtonTrans`. -/
theorem newtonTrans_def (A : V →ₗ[ℝ] V) (r : ℕ) :
    newtonTrans A r =
      ∑ α ∈ Finset.range (r + 1), ((-1 : ℝ) ^ α * higherMeanCurv A α) • A ^ (r - α) := by rfl

/-- At order `0`, `newtonTrans A 0` is the identity endomorphism. -/
@[simp] theorem newtonTrans_zero (A : V →ₗ[ℝ] V) : newtonTrans A 0 = 1 := by
  rw [newtonTrans_def, Finset.range_one, Finset.sum_singleton, pow_zero, higherMeanCurv_zero,
    one_mul, Nat.sub_zero, pow_zero, one_smul]

/-- Pointwise evaluation formula for `newtonTrans`. -/
theorem newtonTrans_apply (A : V →ₗ[ℝ] V) (r : ℕ) (v : V) :
    newtonTrans A r v =
      ∑ α ∈ Finset.range (r + 1), ((-1 : ℝ) ^ α * higherMeanCurv A α) • (A ^ (r - α)) v := by
  rw [newtonTrans_def, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma neg_one_pow_mul_higherMeanCurv_eq_coeff (A : V →ₗ[ℝ] V) (k : ℕ) :
    (-1 : ℝ) ^ k * higherMeanCurv A k = A.projectiveCharpolyRev.coeff k := by
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, Polynomial.coeff_reverse,
    A.charpoly_natDegree]
  by_cases hk : k ≤ Module.finrank ℝ V
  · rw [higherMeanCurv_of_le A hk, Polynomial.revAt_le hk, ← mul_assoc, ← pow_add, ← two_mul,
      Even.neg_one_pow (even_two_mul k), one_mul]
  · have hgt : Module.finrank ℝ V < k := Nat.lt_of_not_ge hk
    have hrev : revAt (Module.finrank ℝ V) k = k := by
      change (if k ≤ Module.finrank ℝ V then Module.finrank ℝ V - k else k) = k
      rw [ite_eq_right hk]
    rw [higherMeanCurv_of_gt A hgt, mul_zero, hrev,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [A.charpoly_natDegree])]

private lemma newtonTrans_eq_faddeevEnd (A : V →ₗ[ℝ] V) (r : ℕ) :
    newtonTrans A r = A.faddeevEnd r := by
  rw [newtonTrans_def, LinearMap.faddeevEnd_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_pow_mul_higherMeanCurv_eq_coeff]

/-- Recurrence relation for `newtonTrans` (left composition):
$T_{r+1}(A) = (-1)^{r+1} S_{r+1}(A)\,\mathbb{I} + A \circ T_r(A)$. -/
theorem newtonTrans_succ (A : V →ₗ[ℝ] V) (r : ℕ) :
    newtonTrans A (r + 1) =
      ((-1 : ℝ) ^ (r + 1) * higherMeanCurv A (r + 1)) • 1 + A ∘ₗ newtonTrans A r := by
  rw [newtonTrans_eq_faddeevEnd, newtonTrans_eq_faddeevEnd, LinearMap.faddeevEnd_succ,
    ← neg_one_pow_mul_higherMeanCurv_eq_coeff, add_comm]; rfl

/-- Recurrence relation for `newtonTrans` (right composition):
$T_{r+1}(A) = (-1)^{r+1} S_{r+1}(A)\,\mathbb{I} + T_r(A) \circ A$. -/
theorem newtonTrans_succ_right (A : V →ₗ[ℝ] V) (r : ℕ) :
    newtonTrans A (r + 1) =
      ((-1 : ℝ) ^ (r + 1) * higherMeanCurv A (r + 1)) • 1 + newtonTrans A r ∘ₗ A := by
  rw [newtonTrans_eq_faddeevEnd, newtonTrans_eq_faddeevEnd, LinearMap.faddeevEnd_succ_right,
    ← neg_one_pow_mul_higherMeanCurv_eq_coeff, add_comm]; rfl

/-- Vanishing of `newtonTrans A r` at and above `Module.finrank ℝ V` (Cayley–Hamilton). -/
theorem newtonTrans_eq_zero_of_le (A : V →ₗ[ℝ] V) {r : ℕ} (hr : Module.finrank ℝ V ≤ r) :
    newtonTrans A r = 0 := by
  rw [newtonTrans_eq_faddeevEnd]; exact A.faddeevEnd_eq_zero_of_finrank_le hr

/-- At `r = Module.finrank ℝ V`, `newtonTrans A (Module.finrank ℝ V) = 0`. -/
@[simp] theorem newtonTrans_finrank_eq_zero (A : V →ₗ[ℝ] V) :
    newtonTrans A (Module.finrank ℝ V) = 0 := newtonTrans_eq_zero_of_le A le_rfl

/-- Every endomorphism commuting with `A` commutes with `newtonTrans A r`. -/
theorem commute_newtonTrans_of_commute {A B : V →ₗ[ℝ] V} (h : A ∘ₗ B = B ∘ₗ A) (r : ℕ) :
    newtonTrans A r ∘ₗ B = B ∘ₗ newtonTrans A r := by
  rw [newtonTrans_eq_faddeevEnd]; exact LinearMap.commute_faddeevEnd h r

/-- Every `newtonTrans A r` commutes with `A`. -/
theorem commute_newtonTrans (A : V →ₗ[ℝ] V) (r : ℕ) :
    newtonTrans A r ∘ₗ A = A ∘ₗ newtonTrans A r := by
  rw [newtonTrans_eq_faddeevEnd]; exact (LinearMap.commute_self_faddeevEnd A r).symm

/-- Conjugation invariance of `higherMeanCurv` under any linear equivalence. -/
theorem higherMeanCurv_conj {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (r : ℕ) :
    higherMeanCurv (e.conj A) r = higherMeanCurv A r := by
  simp only [higherMeanCurv_def, e.finrank_eq, e.charpoly_conj]

/-- Conjugation equivariance of `newtonTrans` under any linear equivalence. -/
theorem newtonTrans_conj {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (r : ℕ) :
    newtonTrans (e.conj A) r = e.conj (newtonTrans A r) := by
  rw [newtonTrans_def, newtonTrans_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [higherMeanCurv_conj, map_smul]; congr 1; generalize r - α = k
  induction k with
  | zero => ext w; simp [LinearEquiv.conj_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((e.conj A) ^ k) ∘ₗ e.conj A = e.conj ((A ^ k) ∘ₗ A)
    rw [ih, ← e.conj_comp]

/-- **Self-adjointness of `newtonTrans`**: if `A` is self-adjoint with respect to `g`, then
`newtonTrans A r` is also self-adjoint with respect to `g`. -/
theorem bilin_newtonTrans_symm (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {A : V →ₗ[ℝ] V}
    (hA : ∀ u v, g (A u) v = g u (A v)) (r : ℕ) (u v : V) :
    g (newtonTrans A r u) v = g u (newtonTrans A r v) := by
  have hpow : ∀ k u v, g ((A ^ k) u) v = g u ((A ^ k) v) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u v; rw [pow_succ', mul_apply_eq_comp, hA, ih, ← mul_apply_eq_comp, ← pow_succ',
        pow_succ]
  rw [newtonTrans_apply, newtonTrans_apply, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, hpow]

/-- Eigenbasis action of `newtonTrans`: for an eigenbasis `b` with `A (b j) = κ j • b j`,
`newtonTrans A r (b i) = (-1)^r * σ_r(κ \ {κ i}) • b i`. -/
theorem newtonTrans_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) {A : V →ₗ[ℝ] V} (κ : ι → ℝ) (hκ : ∀ j, A (b j) = κ j • b j)
    (i : ι) (r : ℕ) :
    newtonTrans A r (b i) =
      ((-1 : ℝ) ^ r * ((Finset.univ.erase i).val.map κ).esymm r) • b i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hcons : Finset.univ.val.map κ = κ i ::ₘ (Finset.univ.erase i).val.map κ := by
      rw [← Multiset.cons_erase (Finset.mem_univ i), Multiset.map_cons]; rfl
    rw [newtonTrans_succ, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.comp_apply, ih, map_smul, hκ i, higherMeanCurv_eq_esymm_of_basis b κ hκ,
      hcons, Multiset.esymm_cons, smul_smul, ← add_smul]
    congr 1; ring

/-- Trace identity `(3.15)`: $\mathrm{tr}(A \circ T_{r-1}(A)) = (-1)^{r-1}\, r\, S_r(A)$
for `1 ≤ r`. -/
theorem trace_comp_newtonTrans (A : V →ₗ[ℝ] V) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ V (A ∘ₗ newtonTrans A (r - 1)) =
      (-1 : ℝ) ^ (r - 1) * (r : ℝ) * higherMeanCurv A r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have htr := A.mul_coeff_projectiveCharpolyRev_succ_eq_neg_projectiveTrace m
  rw [← neg_one_pow_mul_higherMeanCurv_eq_coeff, LinearMap.projectiveTrace_eq_trace,
    ← newtonTrans_eq_faddeevEnd] at htr
  have htr' := congrArg Neg.neg htr
  rw [neg_neg] at htr'
  calc LinearMap.trace ℝ V (A ∘ₗ newtonTrans A (m + 1 - 1))
      = LinearMap.trace ℝ V (A * newtonTrans A m) := rfl
    _ = -(((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (m + 1) * higherMeanCurv A (m + 1))) := htr'.symm
    _ = (-1 : ℝ) ^ (m + 1 - 1) * ((m + 1 : ℕ) : ℝ) * higherMeanCurv A (m + 1) := by
        simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Trace identity `(3.14)`: $\mathrm{tr}(T_r(A)) = (-1)^r (\dim V - r)\, S_r(A)$ for
$r \le \dim V$, and $0$ for $r > \dim V$. -/
theorem trace_newtonTrans (A : V →ₗ[ℝ] V) (r : ℕ) :
    LinearMap.trace ℝ V (newtonTrans A r) =
      if r ≤ Module.finrank ℝ V then
        (-1 : ℝ) ^ r * ((Module.finrank ℝ V - r : ℕ) : ℝ) * higherMeanCurv A r
      else 0 := by
  by_cases hr_le : r ≤ Module.finrank ℝ V
  · rw [ite_eq_left hr_le]
    cases r with
    | zero =>
      rw [newtonTrans_zero, LinearMap.trace_one, pow_zero, Nat.sub_zero, one_mul,
        higherMeanCurv_zero, mul_one]
    | succ m =>
      have htr := trace_comp_newtonTrans A (Nat.succ_pos m)
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at htr
      rw [newtonTrans_succ, map_add, map_smul, LinearMap.trace_one, smul_eq_mul, htr,
        Nat.cast_sub hr_le, Nat.cast_add, Nat.cast_one,
        show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by rw [pow_succ]; ring]; ring
  · rw [ite_eq_right hr_le, newtonTrans_eq_zero_of_le A (Nat.lt_of_not_ge hr_le).le, map_zero]

/-- Trace identity `(3.16)`:
$\mathrm{tr}(A^2 \circ T_{r-1}(A)) = (-1)^r (-S_1(A) S_r(A) + (r + 1) S_{r+1}(A))$. -/
theorem trace_sq_comp_newtonTrans (A : V →ₗ[ℝ] V) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ V ((A ^ (2 : ℕ)) ∘ₗ newtonTrans A (r - 1)) =
      (-1 : ℝ) ^ r *
        (-higherMeanCurv A 1 * higherMeanCurv A r + (r + 1 : ℝ) * higherMeanCurv A (r + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  have hrec := congrArg (fun L : V →ₗ[ℝ] V ↦ LinearMap.trace ℝ V (A ∘ₗ L)) (newtonTrans_succ A m)
  have htr1 := trace_comp_newtonTrans A (by omega : 1 ≤ m + 2)
  rw [show m + 2 - 1 = m + 1 from rfl] at htr1
  rw [LinearMap.comp_add, LinearMap.comp_smul,
    show A ∘ₗ (1 : V →ₗ[ℝ] V) = A from LinearMap.ext fun _ ↦ rfl, map_add, map_smul,
    smul_eq_mul, htr1, ← higherMeanCurv_one A] at hrec
  have hsq : (A ^ (2 : ℕ)) ∘ₗ newtonTrans A m = A ∘ₗ (A ∘ₗ newtonTrans A m) := by
    ext v; simp [pow_two]
  rw [Nat.add_sub_cancel, hsq, eq_sub_of_add_eq' hrec.symm]
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring

end NewtonTransformations

section DerivativeIdentity

section NormedEndo

open scoped Matrix.Norms.Operator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma eval_matrix_charpoly_eq_det (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    A.charpoly.eval t = (t • (1 : Matrix (Fin d) (Fin d) ℝ) - A).det := by
  have hmap : (Polynomial.evalRingHom t).mapMatrix A.charmatrix =
      t • (1 : Matrix (Fin d) (Fin d) ℝ) - A := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, hmap]

private lemma contDiff_charpoly_coeff (k : ℕ) :
    ContDiff ℝ ⊤ (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff k) := by
  set d := Module.finrank ℝ V
  by_cases hk : d < k
  · have hz : (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff k) = 0 := funext fun L ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [L.toLinearMap.charpoly_natDegree])
    rw [hz]; exact contDiff_const
  have hk_le : k ≤ d := Nat.le_of_not_lt hk
  let b := Module.finBasis ℝ V
  let toMatCLM : (V →L[ℝ] V) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ) with
      cont := ((LinearMap.toMatrix b b).toLinearMap.comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }
  let evLin : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun c i ↦ ((Polynomial.degreeLTEquiv ℝ (d + 1)).symm c).1.eval (i : ℝ)
      map_add' := fun _ _ ↦ by ext i; simp [map_add, Polynomial.eval_add]
      map_smul' := fun _ _ ↦ by ext i; simp [map_smul, Polynomial.eval_smul] }
  have hev_inj : Function.Injective evLin := by
    rw [injective_iff_map_eq_zero]; intro c hc
    set q := ((Polynomial.degreeLTEquiv ℝ (d + 1)).symm c)
    have hq0 : q.1 = 0 := by
      by_contra hne
      let s : Finset ℝ := Finset.univ.image (fun i : Fin (d + 1) ↦ (i : ℝ))
      have hsub : s.val ⊆ q.1.roots := fun r hr ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hr)
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot]; exact congrFun hc i
      have hcard_s : s.card = d + 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)),
          Finset.card_fin]
      have hcard_le : s.card ≤ q.1.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset s.nodup).mpr hsub)
      have hdeg := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp q.2)
      have hle := Polynomial.card_roots' q.1; omega
    exact (Polynomial.degreeLTEquiv ℝ (d + 1)).symm.injective
      ((Subtype.ext hq0).trans (map_zero _).symm)
  let evEquiv := LinearEquiv.ofBijective evLin
    ⟨hev_inj, LinearMap.injective_iff_surjective.mp hev_inj⟩
  let evCLE : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
    { evEquiv with
      continuous_toFun := evEquiv.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := evEquiv.symm.toLinearMap.continuous_of_finiteDimensional }
  let kFin : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  let detVec : (V →L[ℝ] V) → (Fin (d + 1) → ℝ) :=
    fun L i ↦ ((i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - toMatCLM L).det
  have hdet_cd : ContDiff ℝ ⊤ detVec := contDiff_pi.mpr fun i ↦
    (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin d) (r := (⊤ : ℕ∞ω))).comp
      (contDiff_const.sub toMatCLM.contDiff)
  have hcoeff_eq : (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff k) =
      fun L ↦ evCLE.symm (detVec L) kFin := funext fun L ↦ by
    have hp : L.toLinearMap.charpoly ∈ Polynomial.degreeLT ℝ (d + 1) :=
      Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (by
          change L.toLinearMap.charpoly.natDegree < d + 1
          rw [L.toLinearMap.charpoly_natDegree]; exact Nat.lt_succ_self _)))
    have hdet_ev : evEquiv (Polynomial.degreeLTEquiv ℝ (d + 1) ⟨L.toLinearMap.charpoly, hp⟩) =
        detVec L := by
      ext i
      change ((Polynomial.degreeLTEquiv ℝ (d + 1)).symm
        ((Polynomial.degreeLTEquiv ℝ (d + 1)) ⟨L.toLinearMap.charpoly, hp⟩)).1.eval (i : ℝ) = _
      rw [LinearEquiv.symm_apply_apply]
      change L.toLinearMap.charpoly.eval (i : ℝ) = detVec L i
      rw [← LinearMap.charpoly_toMatrix L.toLinearMap b]
      exact eval_matrix_charpoly_eq_det d (LinearMap.toMatrix b b L.toLinearMap) (i : ℝ)
    have hk_eq := congrFun (congrArg evEquiv.symm hdet_ev) kFin
    rw [evEquiv.symm_apply_apply] at hk_eq
    change L.toLinearMap.charpoly.coeff k = evEquiv.symm (detVec L) kFin
    rw [← hk_eq]; rfl
  rw [hcoeff_eq]
  exact ((ContinuousLinearMap.proj kFin).contDiff.comp evCLE.symm.contDiff).comp hdet_cd

/-- Smoothness of `higherMeanCurv` on `V →L[ℝ] V`. -/
@[fun_prop] theorem contDiff_higherMeanCurv {r : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) := by
  by_cases hr : r ≤ Module.finrank ℝ V
  · have hfn : (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) =
        fun L ↦ (-1 : ℝ) ^ r * L.toLinearMap.charpoly.coeff (Module.finrank ℝ V - r) :=
      funext fun L ↦ higherMeanCurv_of_le L.toLinearMap hr
    rw [hfn]; exact (contDiff_const.mul (contDiff_charpoly_coeff _)).of_le le_top
  · have hfn : (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) = fun _ ↦ (0 : ℝ) :=
      funext fun L ↦ higherMeanCurv_of_gt L.toLinearMap (Nat.lt_of_not_ge hr)
    rw [hfn]; exact contDiff_const

/-- Smoothness of `newtonTrans` on `V →L[ℝ] V`. -/
@[fun_prop] theorem contDiff_newtonTrans (r : ℕ) {n : ℕ∞ω} :
    ContDiff ℝ n
      (fun L : V →L[ℝ] V ↦ (newtonTrans L.toLinearMap r).toContinuousLinearMap) := by
  have hsum : (fun L : V →L[ℝ] V ↦ (newtonTrans L.toLinearMap r).toContinuousLinearMap) =
      fun L ↦ ∑ α ∈ Finset.range (r + 1),
        ((-1 : ℝ) ^ α * higherMeanCurv L.toLinearMap α) • (L ^ (r - α)) := by
    funext L; ext v
    simp only [LinearMap.coe_toContinuousLinearMap', newtonTrans_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; congr 1
    have hpow_app : ∀ (k : ℕ) (w : V), (L.toLinearMap ^ k) w = (L ^ k) w := fun k w ↦ by
      induction k generalizing w with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, pow_succ, mul_apply_eq_comp, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ih]; rfl
    exact hpow_app (r - α) v
  rw [hsum]; refine ContDiff.sum fun α _ ↦ ?_
  have hpow : ContDiff ℝ n (fun L : V →L[ℝ] V ↦ L ^ (r - α)) := by
    induction r - α with
    | zero => simpa using contDiff_const
    | succ k ih => simpa [pow_succ] using ih.mul contDiff_id
  exact (contDiff_const.mul contDiff_higherMeanCurv).smul hpow

/-- Continuous linear map realizing the directional derivative of `higherMeanCurv · r` at `L₀`:
$H \mapsto (-1)^{r-1} \mathrm{tr}(T_{r-1}(L_0) \circ H)$. -/
def higherMeanCurvDeriv (L₀ : V →L[ℝ] V) (r : ℕ) : (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        (-1 : ℝ) ^ (r - 1) *
          LinearMap.trace ℝ V (newtonTrans L₀.toLinearMap (r - 1) ∘ₗ H.toLinearMap)
      map_add' := fun _ _ ↦ by
        simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.comp_add, map_add, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul, map_smul,
          smul_eq_mul, RingHom.id_apply]; ring }

/-- Evaluation of `higherMeanCurvDeriv`. -/
@[simp] theorem higherMeanCurvDeriv_apply (L₀ H : V →L[ℝ] V) (r : ℕ) :
    higherMeanCurvDeriv L₀ r H =
      (-1 : ℝ) ^ (r - 1) *
        LinearMap.trace ℝ V (newtonTrans L₀.toLinearMap (r - 1) ∘ₗ H.toLinearMap) := by rfl

/-- Fréchet derivative of `higherMeanCurv · r` at `L₀ : V →L[ℝ] V` for `1 ≤ r`. -/
theorem hasFDerivAt_higherMeanCurv (L₀ : V →L[ℝ] V) {r : ℕ} (hr : 1 ≤ r) :
    HasFDerivAt (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r)
      (higherMeanCurvDeriv L₀ r) L₀ := by
  set d := Module.finrank ℝ V
  by_cases hr_le : r ≤ d
  swap
  · have hz : (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) = fun _ ↦ (0 : ℝ) :=
      funext fun L ↦ higherMeanCurv_of_gt L.toLinearMap (Nat.lt_of_not_ge hr_le)
    have hT0 : newtonTrans L₀.toLinearMap (r - 1) = 0 :=
      newtonTrans_eq_zero_of_le L₀.toLinearMap (by omega)
    have hc0 : higherMeanCurvDeriv L₀ r = 0 := by ext H; simp [hT0]
    rw [hz, hc0]; exact hasFDerivAt_const 0 L₀
  have hd_pos : 1 ≤ d := le_trans hr hr_le
  let b := Module.finBasis ℝ V
  let toMat : (V →L[ℝ] V) → Matrix (Fin d) (Fin d) ℝ := fun L ↦ LinearMap.toMatrix b b L.toLinearMap
  have hdiff_c : ∀ k, DifferentiableAt ℝ
      (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff k) L₀ :=
    fun k ↦ (contDiff_charpoly_coeff k).differentiable (by simp) L₀
  have hf_diff : DifferentiableAt ℝ (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) L₀ :=
    (contDiff_higherMeanCurv (n := ⊤)).differentiable (by simp) L₀
  refine hf_diff.hasFDerivAt.congr_fderiv ?_; ext H
  let c : ℕ → ℝ := fun k ↦ fderiv ℝ (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff k) L₀ H
  have hpoly_eq : (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range d,
        Polynomial.C (-Matrix.trace ((toMat L₀).faddeevMatrix (d - 1 - k) * toMat H)) *
          Polynomial.X ^ k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    change (Polynomial.evalRingHom t) (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * X ^ k) =
      (Polynomial.evalRingHom t) (∑ k ∈ Finset.range d,
        Polynomial.C (-Matrix.trace ((toMat L₀).faddeevMatrix (d - 1 - k) * toMat H)) * X ^ k)
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    have hdet_sum (L : V →L[ℝ] V) : (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L).det =
        ∑ k ∈ Finset.range (d + 1), L.toLinearMap.charpoly.coeff k * t ^ k := by
      rw [← eval_matrix_charpoly_eq_det d (toMat L) t, LinearMap.charpoly_toMatrix]
      exact Polynomial.eval_eq_sum_range' (by rw [L.toLinearMap.charpoly_natDegree]; omega) t
    have hline : HasDerivAt (fun s : ℝ ↦ L₀ + s • H) H 0 :=
      ((hasDerivAt_const 0 L₀).add ((hasDerivAt_id 0).smul_const H)).congr_deriv (by simp)
    have hderiv_lhs : deriv
        (fun s : ℝ ↦ (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat (L₀ + s • H)).det) 0 =
        ∑ k ∈ Finset.range (d + 1), c k * t ^ k := by
      simp_rw [hdet_sum]
      have hd_sum : HasDerivAt
          (fun s : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
            (L₀ + s • H).toLinearMap.charpoly.coeff k * t ^ k)
          (∑ k ∈ Finset.range (d + 1), (t ^ k •
            fderiv ℝ (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff k) L₀) H) 0 :=
        HasDerivAt.fun_sum fun k _ ↦
          ((hdiff_c k).hasFDerivAt.mul_const (t ^ k)).comp_hasDerivAt_of_eq 0 hline (by simp)
      exact hd_sum.deriv.trans (Finset.sum_congr rfl fun k _ ↦ mul_comm (t ^ k) (c k))
    have hderiv_rhs : deriv
        (fun s : ℝ ↦ (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat (L₀ + s • H)).det) 0 =
        ∑ k ∈ Finset.range d,
          (-Matrix.trace ((toMat L₀).faddeevMatrix (d - 1 - k) * toMat H)) * t ^ k := by
      have hcurve : (fun s : ℝ ↦ (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat (L₀ + s • H)).det) =
          Matrix.det ∘ fun s ↦ (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀) - s • toMat H :=
        funext fun s ↦ by simp [toMat, map_add, map_smul, sub_add_eq_sub_sub]
      rw [hcurve]
      have hγ : HasDerivAt
          (fun s : ℝ ↦ (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀) - s • toMat H)
          (-toMat H) 0 :=
        ((hasDerivAt_const 0 _).sub ((hasDerivAt_id 0).smul_const (toMat H))).congr_deriv (by simp)
      let LdetLin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦
            Matrix.trace ((t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀).adjugate * M)
          map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c M ↦ by
            rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
      have hdet_hf : HasFDerivAt (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ)
          LdetLin.toContinuousLinearMap (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀) :=
        (Matrix.differentiable_det _).hasFDerivAt.congr_fderiv <| by
          ext M; exact Matrix.fderiv_det_apply_adjugate _ M
      have hchain := hdet_hf.comp_hasDerivAt_of_eq 0 hγ (by simp)
      rw [hchain.deriv]
      change Matrix.trace
          ((t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀).adjugate * (-toMat H)) = _
      rw [Matrix.mul_neg, Matrix.trace_neg]
      have hadj_eval : (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀).adjugate =
          ((toMat L₀).charmatrix.adjugate).map (Polynomial.eval t) := by
        have hcm : (Polynomial.evalRingHom t).mapMatrix (toMat L₀).charmatrix =
            t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀ := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
        rw [← hcm, ← RingHom.map_adjugate]; rfl
      have hadj_sum : (t • (1 : Matrix (Fin d) (Fin d) ℝ) - toMat L₀).adjugate =
          ∑ k ∈ Finset.range d, t ^ k • (toMat L₀).faddeevMatrix (d - 1 - k) := by
        rw [hadj_eval]; ext i j
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hdeg_ij : ((toMat L₀).charmatrix.adjugate i j).natDegree < d := by
          by_cases h0 : (toMat L₀).charmatrix.adjugate i j = 0
          · simpa [h0]
          · by_contra hge
            have hc0 := Matrix.coeff_matPolyEquiv_adjugate_charmatrix_eq_zero (toMat L₀)
              (by simpa [Fintype.card_fin] using Nat.le_of_not_lt hge)
            exact (Polynomial.leadingCoeff_ne_zero.mpr h0)
              (by simpa [matPolyEquiv_coeff_apply] using congrArg (fun M ↦ M i j) hc0)
        rw [Polynomial.eval_eq_sum_range' hdeg_ij t]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Matrix.coeff_adjugate_charmatrix_apply (toMat L₀)
          (by simpa using Finset.mem_range.mp hk) i j, Fintype.card_fin, mul_comm]
      rw [hadj_sum, Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    exact hderiv_lhs.symm.trans hderiv_rhs
  have hc_dr : c (d - r) = -Matrix.trace ((toMat L₀).faddeevMatrix (r - 1) * toMat H) := by
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (d - r)) hpoly_eq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single (d - r) (fun k _ hne ↦ by rw [ite_eq_right hne.symm])
        (fun hm ↦ False.elim (hm (Finset.mem_range.mpr (by omega)))),
      Finset.sum_eq_single (d - r) (fun k _ hne ↦ by rw [ite_eq_right hne.symm])
        (fun hm ↦ False.elim (hm (Finset.mem_range.mpr (by omega)))),
      ite_eq_left rfl, ite_eq_left rfl] at hcoeff
    rwa [show d - 1 - (d - r) = r - 1 by omega] at hcoeff
  have htr_mat : Matrix.trace ((toMat L₀).faddeevMatrix (r - 1) * toMat H) =
      LinearMap.trace ℝ V (newtonTrans L₀.toLinearMap (r - 1) ∘ₗ H.toLinearMap) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b,
      newtonTrans_eq_faddeevEnd, LinearMap.toMatrix_faddeevEnd]
  have hhmc_eq : (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) =
      fun L ↦ (-1 : ℝ) ^ r * L.toLinearMap.charpoly.coeff (d - r) :=
    funext fun L ↦ higherMeanCurv_of_le L.toLinearMap hr_le
  have hderiv_hmc : fderiv ℝ (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) L₀ =
      (-1 : ℝ) ^ r • fderiv ℝ (fun L : V →L[ℝ] V ↦ L.toLinearMap.charpoly.coeff (d - r)) L₀ := by
    rw [hhmc_eq, fderiv_const_mul (hdiff_c (d - r))]
  rw [hderiv_hmc, smul_apply, smul_eq_mul, higherMeanCurvDeriv_apply]
  change (-1 : ℝ) ^ r * c (d - r) = _; rw [hc_dr, htr_mat]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- `fderiv` evaluation formula for `higherMeanCurv · r` on `V →L[ℝ] V` (`1 ≤ r`). -/
theorem fderiv_higherMeanCurv_apply (L₀ H : V →L[ℝ] V) {r : ℕ} (hr : 1 ≤ r) :
    fderiv ℝ (fun L : V →L[ℝ] V ↦ higherMeanCurv L.toLinearMap r) L₀ H =
      (-1 : ℝ) ^ (r - 1) *
        LinearMap.trace ℝ V (newtonTrans L₀.toLinearMap (r - 1) ∘ₗ H.toLinearMap) := by
  rw [(hasFDerivAt_higherMeanCurv L₀ hr).fderiv, higherMeanCurvDeriv_apply]

/-- Chain-rule `HasFDerivAt` for `higherMeanCurv` along a differentiable family. -/
theorem hasFDerivAt_higherMeanCurv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → V →L[ℝ] V} {A' : E →L[ℝ] V →L[ℝ] V} {x₀ : E}
    (hA : HasFDerivAt A A' x₀) {r : ℕ} (hr : 1 ≤ r) :
    HasFDerivAt (fun x ↦ higherMeanCurv (A x).toLinearMap r)
      ((higherMeanCurvDeriv (A x₀) r).comp A') x₀ :=
  (hasFDerivAt_higherMeanCurv (A x₀) hr).comp x₀ hA

/-- `1`-parameter derivative identity for `higherMeanCurv` along a curve of endomorphisms
(`1 ≤ r`): $\frac{d}{dt}\big|_{t_0} S_r(A(t)) = (-1)^{r-1} \mathrm{tr}(T_{r-1}(A(t_0)) \circ
A'(t_0))$. -/
theorem hasDerivAt_higherMeanCurv {A : ℝ → V →L[ℝ] V} {A' : V →L[ℝ] V} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) {r : ℕ} (hr : 1 ≤ r) :
    HasDerivAt (fun t ↦ higherMeanCurv (A t).toLinearMap r)
      ((-1 : ℝ) ^ (r - 1) *
        LinearMap.trace ℝ V (newtonTrans (A t₀).toLinearMap (r - 1) ∘ₗ A'.toLinearMap))
      t₀ := by
  have hd := (hasFDerivAt_higherMeanCurv (A t₀) hr).comp_hasDerivAt t₀ hA
  rw [higherMeanCurvDeriv_apply] at hd; exact hd

end NormedEndo

section ManifoldEndo

open scoped Topology

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma conj_trivializationAt_eq
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [e.IsLinear ℝ]
    {y : M} (hy : y ∈ e.baseSet) (A : TangentSpace I y →L[ℝ] TangentSpace I y) :
    (e.continuousLinearEquivAt ℝ y hy).toLinearEquiv.conj A.toLinearMap =
      ((e.continuousLinearMapAt ℝ y).comp (A.comp (e.symmL ℝ y))).toLinearMap := by
  ext v
  change (e.continuousLinearEquivAt ℝ y hy) (A ((e.continuousLinearEquivAt ℝ y hy).symm v)) =
    (e.continuousLinearMapAt ℝ y) (A (e.symmL ℝ y v))
  rw [e.continuousLinearEquivAt_apply ℝ y hy, e.continuousLinearEquivAt_symm_apply ℝ y hy,
    e.symmL_apply hy, e.continuousLinearMapAt_apply_of_mem ℝ hy]

/-- Smoothness of $x \mapsto S_r(T_x)$ for a smooth tangent-endomorphism field `T`. -/
theorem contMDiff_higherMeanCurv_section
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {n : ℕ∞ω} (hn : n ≤ ∞ := by simp)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)))
    (r : ℕ) : ContMDiff I 𝓘(ℝ) n (fun y ↦ higherMeanCurv (T y).toLinearMap r) := by
  intro x
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le hn
  set e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  let T_loc : M → E →L[ℝ] E := fun y ↦ (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y))
  have hs_symm (v : E) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y (e.symm y v)) e.baseSet := by
    rw [e.contMDiffOn_section_iff e.open_baseSet Set.Subset.rfl]
    exact (contMDiffOn_const (c := v)).congr fun y hy ↦ by simp [e.apply_mk_symm hy]
  have hTloc_v (v : E) : ContMDiffAt I 𝓘(ℝ, E) n (fun y ↦ T_loc y v) x := by
    have hco := ((e.contMDiffOn_section_iff e.open_baseSet Set.Subset.rfl).mp
      ((hT.contMDiffOn).clm_bundle_apply (hs_symm v))).contMDiffAt (e.open_baseSet.mem_nhds hx)
    refine hco.congr_of_eventuallyEq (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx)
      fun y hy ↦ ?_)
    dsimp only [T_loc, ContinuousLinearMap.comp_apply]
    rw [e.symmL_apply hy, e.continuousLinearMapAt_apply_of_mem ℝ hy]
  have hTloc_cd : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) n T_loc x := by
    let projCLM := fun i ↦
      ContinuousLinearMap.smulRightL ℝ E E (LinearMap.toContinuousLinearMap (b.coord i))
    have hsum : T_loc = fun y ↦ ∑ i, projCLM i (T_loc y (b i)) := by
      funext y; ext v; rw [FunLike.coe_sum, Finset.sum_apply]
      have hterm (i) : (projCLM i (T_loc y (b i))) v = b.repr v i • T_loc y (b i) := rfl
      simp_rw [hterm]; conv_lhs => rw [← b.sum_repr v]; simp only [map_sum, map_smul]
    rw [hsum]
    exact ContMDiffAt.sum fun i _ ↦ ((projCLM i).contMDiff.contMDiffAt).comp x (hTloc_v (b i))
  refine (((contDiff_higherMeanCurv (V := E) (r := r) (n := n)).contMDiff).contMDiffAt.comp
    x hTloc_cd).congr_of_eventuallyEq (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx)
      fun y hy ↦ ?_)
  change higherMeanCurv (T y).toLinearMap r = higherMeanCurv (T_loc y).toLinearMap r
  rw [← conj_trivializationAt_eq e hy (T y), higherMeanCurv_conj]

/-- Smoothness of $x \mapsto T_r(T_x)$ for a smooth tangent-endomorphism field `T`. -/
theorem contMDiff_newtonTrans_section
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {n : ℕ∞ω} (hn : n ≤ ∞ := by simp)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)))
    (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (newtonTrans (T y).toLinearMap r).toContinuousLinearMap) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le hn
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (ContinuousLinearMap.id ℝ (TangentSpace I y))) :=
    TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a y hy _ ↦ by
        rw [ContinuousLinearMap.inCoordinates_eq hy hy]; ext v
        exact ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y
          hy).apply_symm_apply v
  have hpow : ∀ k : ℕ, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y ^ k)) := fun k ↦ by
    induction k with
    | zero => exact hid
    | succ k ih => simpa [pow_succ, ContinuousLinearMap.mul_def] using ih.clm_bundle_comp hT
  have hsum : (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (newtonTrans (T y).toLinearMap r).toContinuousLinearMap) =
      fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (∑ α ∈ Finset.range (r + 1),
          ((-1 : ℝ) ^ α * higherMeanCurv (T y).toLinearMap α) • (T y ^ (r - α))) := by
    funext y; congr 1; ext v
    simp only [LinearMap.coe_toContinuousLinearMap', newtonTrans_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; congr 1
    have hpow_app : ∀ (k : ℕ) (w : TangentSpace I y), ((T y).toLinearMap ^ k) w = (T y ^ k) w :=
      fun k w ↦ by
        induction k generalizing w with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ, mul_apply_eq_comp, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ih]; rfl
    exact hpow_app (r - α) v
  rw [hsum]
  exact ContMDiff.sum_section fun α _ ↦
    (contMDiff_const.mul (contMDiff_higherMeanCurv_section T hn hT α)).smul_section (hpow (r - α))

private lemma trace_newtonTrans_conj_eq
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (eqv : V ≃ₗ[ℝ] W) (A H : V →ₗ[ℝ] V) (A_loc D_loc G_loc : W →ₗ[ℝ] W) (r : ℕ)
    (hA : eqv.conj A = A_loc)
    (hH : eqv.conj H = D_loc + G_loc ∘ₗ A_loc - A_loc ∘ₗ G_loc) :
    LinearMap.trace ℝ V (newtonTrans A (r - 1) ∘ₗ H) =
      LinearMap.trace ℝ W (newtonTrans A_loc (r - 1) ∘ₗ D_loc) := by
  rw [← LinearMap.trace_conj' _ eqv, eqv.conj_comp, ← newtonTrans_conj, hA, hH,
    LinearMap.comp_sub, LinearMap.comp_add, map_sub, map_add]
  have hcomm : LinearMap.trace ℝ W (newtonTrans A_loc (r - 1) ∘ₗ (G_loc ∘ₗ A_loc)) =
      LinearMap.trace ℝ W (newtonTrans A_loc (r - 1) ∘ₗ (A_loc ∘ₗ G_loc)) := by
    calc LinearMap.trace ℝ W (newtonTrans A_loc (r - 1) ∘ₗ (G_loc ∘ₗ A_loc))
        = LinearMap.trace ℝ W ((newtonTrans A_loc (r - 1) ∘ₗ G_loc) ∘ₗ A_loc) := by
            rw [← LinearMap.comp_assoc]
      _ = LinearMap.trace ℝ W (A_loc ∘ₗ (newtonTrans A_loc (r - 1) ∘ₗ G_loc)) :=
            LinearMap.trace_comp_comm' _ _
      _ = LinearMap.trace ℝ W ((newtonTrans A_loc (r - 1) ∘ₗ A_loc) ∘ₗ G_loc) := by
            rw [← LinearMap.comp_assoc, commute_newtonTrans]
      _ = LinearMap.trace ℝ W (newtonTrans A_loc (r - 1) ∘ₗ (A_loc ∘ₗ G_loc)) := by
            rw [LinearMap.comp_assoc]
  rw [hcomm, add_sub_cancel_right]

private lemma localEndo_mdiffAt
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [e.IsLinear ℝ]
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet) :
    let T_loc : M → E →L[ℝ] E :=
      fun y ↦ (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y))
    (∀ v : E, MDiffAt (T% (fun y ↦ e.symm y v)) x) ∧
      (∀ v : E, MDifferentiableAt I 𝓘(ℝ, E) (fun y ↦ T_loc y v) x) ∧
      MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) T_loc x := by
  let b := Module.finBasis ℝ E
  let T_loc : M → E →L[ℝ] E := fun y ↦ (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y))
  have hs_symm (v : E) : MDiffAt (T% (fun y ↦ e.symm y v)) x := by
    rw [e.mdifferentiableAt_section_iff I _ hx]
    exact (mdifferentiableAt_const (c := v)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
        congrArg Prod.snd (e.apply_mk_symm hy v))
  have hTloc_v (v : E) : MDifferentiableAt I 𝓘(ℝ, E) (fun y ↦ T_loc y v) x := by
    refine ((e.mdifferentiableAt_section_iff I (fun y ↦ T y (e.symm y v)) hx).mp
      (hT.clm_bundle_apply (hs_symm v))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ ?_)
    dsimp only [T_loc, ContinuousLinearMap.comp_apply]
    rw [e.symmL_apply hy, e.continuousLinearMapAt_apply_of_mem ℝ hy]
  have hTloc_diff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) T_loc x := by
    let projCLM := fun i ↦
      ContinuousLinearMap.smulRightL ℝ E E (LinearMap.toContinuousLinearMap (b.coord i))
    have hsum : T_loc = ∑ i, fun y ↦ projCLM i (T_loc y (b i)) := by
      funext y; ext v; rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
      have hterm (i) : (projCLM i (T_loc y (b i))) v = b.repr v i • T_loc y (b i) := rfl
      simp_rw [hterm]; conv_lhs => rw [← b.sum_repr v]; simp only [map_sum, map_smul]
    rw [hsum]
    exact MDifferentiableAt.sum fun i _ ↦ (projCLM i).mdifferentiableAt.comp x (hTloc_v _)
  exact ⟨hs_symm, hTloc_v, hTloc_diff⟩

private lemma conj_cov_hom_eq
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (u : TangentSpace I x) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [e.IsLinear ℝ]
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet) (T_loc : M → E →L[ℝ] E)
    (hTloc_eq : ∀ y, T_loc y = (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y)))
    (hs_symm : ∀ v : E, MDiffAt (T% (fun y ↦ e.symm y v)) x)
    (hTloc_v : ∀ v : E, MDifferentiableAt I 𝓘(ℝ, E) (fun y ↦ T_loc y v) x)
    (hTloc_diff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) T_loc x) :
    (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv.conj (cov.hom cov T x u).toLinearMap =
      (mvfderiv I T_loc x u).toLinearMap +
        ((christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) x).flip
          (e.continuousLinearMapAt ℝ x u)).toLinearMap ∘ₗ (T_loc x).toLinearMap -
        (T_loc x).toLinearMap ∘ₗ
          ((christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) x).flip
            (e.continuousLinearMapAt ℝ x u)).toLinearMap := by
  set eqvx := (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv
  set Γ := christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) x
  ext v
  change (e ⟨x, cov.hom cov T x u (eqvx.symm v)⟩).2 =
    (mvfderiv I T_loc x u) v + Γ (T_loc x v) (e.continuousLinearMapAt ℝ x u) -
      T_loc x (Γ v (e.continuousLinearMapAt ℝ x u))
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx,
    show eqvx.symm v = e.symm x v from
      Bundle.Trivialization.continuousLinearEquivAt_symm_apply ℝ e x hx ▸ rfl]
  have hu_eq : e.symm x (e.continuousLinearMapAt ℝ x u) = u := by
    rw [← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt hx]
  have hcongr_cov : cov (fun y ↦ T y (e.symm y v)) x u =
      cov (fun y ↦ e.symm y (T_loc y v)) x u := by
    have hsec : MDiffAt (T% (fun y ↦ e.symm y (T_loc y v))) x := by
      rw [e.mdifferentiableAt_section_iff I _ hx]
      exact (hTloc_v v).congr_of_eventuallyEq
        (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
          congrArg Prod.snd (e.apply_mk_symm hy (T_loc y v)))
    refine congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
      ((cov.isCovariantDerivativeOn (s := e.baseSet)).congr_of_eventuallyEq
        (hT.clm_bundle_apply (hs_symm v)) hsec (e.open_baseSet.mem_nhds hx) ?_)
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [hTloc_eq y]; dsimp only [ContinuousLinearMap.comp_apply]; symm
    conv_lhs =>
      rw [← e.symmL_apply (R := ℝ) hy, e.symmL_continuousLinearMapAt (R := ℝ) hy,
        e.symmL_apply (R := ℝ) hy]
  have hcov1 : cov (fun y ↦ e.symm y (T_loc y v)) x u =
      e.symm x (mvfderiv I (fun y ↦ T_loc y v) x u +
        Γ (T_loc x v) (e.continuousLinearMapAt ℝ x u)) := by
    have hc1 := covariantDerivative_symm_comp_apply_symm b
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hx (hTloc_v v) (e.continuousLinearMapAt ℝ x u)
    rwa [hu_eq] at hc1
  have hcov2 : cov (fun y ↦ e.symm y v) x u = e.symm x (Γ v (e.continuousLinearMapAt ℝ x u)) := by
    conv_lhs => rw [← hu_eq]
    exact covariantDerivative_symm_apply_symm b
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hx v (e.continuousLinearMapAt ℝ x u)
  rw [cov.hom_apply cov hT (hs_symm v) u, hcongr_cov, hcov1, hcov2, map_sub]
  have h1 : e.continuousLinearMapAt ℝ x
      (e.symm x (mvfderiv I (fun y ↦ T_loc y v) x u +
        Γ (T_loc x v) (e.continuousLinearMapAt ℝ x u))) =
      mvfderiv I (fun y ↦ T_loc y v) x u + Γ (T_loc x v) (e.continuousLinearMapAt ℝ x u) := by
    rw [e.continuousLinearMapAt_apply_of_mem ℝ hx]; exact congrArg Prod.snd (e.apply_mk_symm hx _)
  have h2 : e.continuousLinearMapAt ℝ x (T x (e.symm x (Γ v (e.continuousLinearMapAt ℝ x u)))) =
      T_loc x (Γ v (e.continuousLinearMapAt ℝ x u)) := by
    rw [hTloc_eq x]; dsimp only [ContinuousLinearMap.comp_apply]; rw [e.symmL_apply hx]
  have h3 : (mvfderiv I T_loc x u) v = mvfderiv I (fun y ↦ T_loc y v) x u :=
    ((ContinuousLinearMap.apply ℝ E v).mvfderiv_comp_apply hTloc_diff u).symm
  rw [h1, h2, h3]

private lemma mvfderiv_higherMeanCurv_chain
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (u : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [e.IsLinear ℝ]
    (hx : x ∈ e.baseSet) (T_loc : M → E →L[ℝ] E)
    (hTloc_eq : ∀ y, T_loc y = (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y)))
    (hTloc_diff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) T_loc x) :
    mvfderiv I (fun y ↦ higherMeanCurv (T y).toLinearMap r) x u =
      (-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ E
        (newtonTrans (T_loc x).toLinearMap (r - 1) ∘ₗ (mvfderiv I T_loc x u).toLinearMap) := by
  have heq_hmc : (fun y ↦ higherMeanCurv (T y).toLinearMap r) =ᶠ[𝓝 x]
      fun y ↦ higherMeanCurv (T_loc y).toLinearMap r :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ by
      change higherMeanCurv (T y).toLinearMap r = higherMeanCurv (T_loc y).toLinearMap r
      rw [hTloc_eq y, ← conj_trivializationAt_eq e hy (T y), higherMeanCurv_conj]
  rw [heq_hmc.mvfderiv_eq]
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    ((hasFDerivAt_higherMeanCurv (T_loc x) hr).differentiableAt) hTloc_diff u
  change (d% ((fun L : E →L[ℝ] E ↦ higherMeanCurv L.toLinearMap r) ∘ T_loc) x) u = _
  rw [hcomp, (hasFDerivAt_higherMeanCurv (T_loc x) hr).fderiv, higherMeanCurvDeriv_apply]

private lemma mvfderiv_higherMeanCurv_aux
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (u : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [e.IsLinear ℝ]
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet) (T_loc : M → E →L[ℝ] E)
    (hTloc_eq : ∀ y, T_loc y = (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y)))
    (hs_symm : ∀ v : E, MDiffAt (T% (fun y ↦ e.symm y v)) x)
    (hTloc_v : ∀ v : E, MDifferentiableAt I 𝓘(ℝ, E) (fun y ↦ T_loc y v) x)
    (hTloc_diff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) T_loc x) :
    mvfderiv I (fun y ↦ higherMeanCurv (T y).toLinearMap r) x u =
      (-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ (TangentSpace I x)
        (newtonTrans (T x).toLinearMap (r - 1) ∘ₗ (cov.hom cov T x u).toLinearMap) := by
  let eqvx := (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv
  let Γ_u := ((christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) x).flip
    (e.continuousLinearMapAt ℝ x u)).toLinearMap
  have hconj_T : eqvx.conj (T x).toLinearMap = (T_loc x).toLinearMap := by
    rw [hTloc_eq x]; exact conj_trivializationAt_eq e hx (T x)
  exact (mvfderiv_higherMeanCurv_chain T u hr e hx T_loc hTloc_eq hTloc_diff).trans
    (congrArg ((-1 : ℝ) ^ (r - 1) * ·)
      (trace_newtonTrans_conj_eq eqvx (T x).toLinearMap (cov.hom cov T x u).toLinearMap
        (T_loc x).toLinearMap (mvfderiv I T_loc x u).toLinearMap Γ_u r hconj_T
        (conj_cov_hom_eq cov T hT u b e hx T_loc hTloc_eq hs_symm hTloc_v hTloc_diff)).symm)

/-- **Directional derivative identity for higher-order mean curvatures on manifolds**:
for any covariant derivative `cov` on `TM`, differentiable endomorphism field `T`, point `x : M`,
tangent vector `u : TangentSpace I x`, and `1 ≤ r`,
$u(S_r(T)) = (-1)^{r-1}\,\mathrm{tr}\!\left(T_{r-1}(T_x) \circ (\nabla_u T)_x\right)$. -/
theorem mvfderiv_higherMeanCurv
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (u : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r) :
    mvfderiv I (fun y ↦ higherMeanCurv (T y).toLinearMap r) x u =
      (-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ (TangentSpace I x)
        (newtonTrans (T x).toLinearMap (r - 1) ∘ₗ (cov.hom cov T x u).toLinearMap) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let T_loc : M → E →L[ℝ] E :=
    fun y ↦ (e.continuousLinearMapAt ℝ y).comp ((T y).comp (e.symmL ℝ y))
  obtain ⟨hs_symm, hTloc_v, hTloc_diff⟩ := localEndo_mdiffAt T hT e hx
  exact mvfderiv_higherMeanCurv_aux cov T hT u hr (Module.finBasis ℝ E) e hx T_loc (fun _ ↦ rfl)
    hs_symm hTloc_v hTloc_diff

end ManifoldEndo

end DerivativeIdentity

section HalfLightlikeOperators

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

omit [FiniteDimensional ℝ E] in
private lemma finrank_tangentSpace (x : M) :
    Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
  (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq

private def inducedMetricBilin (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ H.inducedMetric x u v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

section Invariants

variable (H : HalfLightlikeSubmanifold I M J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))

/-- $r$-th higher mean curvature $S_r^*(x)$ of `H.shapeEStar covAmb x`. -/
def meanCurvStar (x : M) (r : ℕ) : ℝ := higherMeanCurv (H.shapeEStar covAmb x).toLinearMap r

theorem meanCurvStar_def (x : M) (r : ℕ) :
    meanCurvStar H covAmb x r = higherMeanCurv (H.shapeEStar covAmb x).toLinearMap r := by rfl

@[simp] theorem meanCurvStar_zero (x : M) : meanCurvStar H covAmb x 0 = 1 := higherMeanCurv_zero _

@[simp] theorem meanCurvStar_one (x : M) :
    meanCurvStar H covAmb x 1 =
      LinearMap.trace ℝ (TangentSpace I x) (H.shapeEStar covAmb x).toLinearMap :=
  higherMeanCurv_one _

/-- Normalized $r$-th mean curvature $H_r^*(x)$ of `H.shapeEStar covAmb x`. -/
def normMeanCurvStar (x : M) (r : ℕ) : ℝ := normMeanCurv (H.shapeEStar covAmb x).toLinearMap r

theorem normMeanCurvStar_def (x : M) (r : ℕ) :
    normMeanCurvStar H covAmb x r = normMeanCurv (H.shapeEStar covAmb x).toLinearMap r := by rfl

@[simp] theorem normMeanCurvStar_zero (x : M) : normMeanCurvStar H covAmb x 0 = 1 :=
  normMeanCurv_zero _

theorem normMeanCurvStar_one (x : M) :
    normMeanCurvStar H covAmb x 1 = ((Module.finrank ℝ E : ℝ)⁻¹) *
      LinearMap.trace ℝ (TangentSpace I x) (H.shapeEStar covAmb x).toLinearMap := by
  rw [normMeanCurvStar_def, normMeanCurv_one, finrank_tangentSpace]

/-- Newton transformation $T_r^*(x)$ of `H.shapeEStar covAmb x`. -/
def newtonTransStar (x : M) (r : ℕ) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (newtonTrans (H.shapeEStar covAmb x).toLinearMap r).toContinuousLinearMap

theorem newtonTransStar_def (x : M) (r : ℕ) :
    newtonTransStar H covAmb x r =
      (newtonTrans (H.shapeEStar covAmb x).toLinearMap r).toContinuousLinearMap := by rfl

@[simp] theorem newtonTransStar_toLinearMap (x : M) (r : ℕ) :
    (newtonTransStar H covAmb x r).toLinearMap =
      newtonTrans (H.shapeEStar covAmb x).toLinearMap r := by rfl

@[simp] theorem newtonTransStar_zero (x : M) :
    newtonTransStar H covAmb x 0 = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v; simp [newtonTransStar_def]

theorem newtonTransStar_succ (x : M) (r : ℕ) :
    newtonTransStar H covAmb x (r + 1) =
      ((-1 : ℝ) ^ (r + 1) * meanCurvStar H covAmb x (r + 1)) •
          ContinuousLinearMap.id ℝ (TangentSpace I x) +
        (H.shapeEStar covAmb x).comp (newtonTransStar H covAmb x r) := by
  ext v; simp [newtonTransStar_def, meanCurvStar_def, newtonTrans_succ]

@[simp] theorem newtonTransStar_finrank_eq_zero (x : M) :
    newtonTransStar H covAmb x (Module.finrank ℝ E) = 0 := by
  ext v
  simp [newtonTransStar_def, newtonTrans_eq_zero_of_le _ (finrank_tangentSpace (I := I) x).le]

theorem commute_newtonTransStar (x : M) (r : ℕ) :
    (newtonTransStar H covAmb x r).comp (H.shapeEStar covAmb x) =
      (H.shapeEStar covAmb x).comp (newtonTransStar H covAmb x r) := by
  ext v
  exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ L v)
    (commute_newtonTrans (H.shapeEStar covAmb x).toLinearMap r)

/-- $r$-th higher mean curvature $S_r(A_N)$ of `H.shapeN covAmb x`. -/
def meanCurvN (x : M) (r : ℕ) : ℝ := higherMeanCurv (H.shapeN covAmb x).toLinearMap r

theorem meanCurvN_def (x : M) (r : ℕ) :
    meanCurvN H covAmb x r = higherMeanCurv (H.shapeN covAmb x).toLinearMap r := by rfl

@[simp] theorem meanCurvN_zero (x : M) : meanCurvN H covAmb x 0 = 1 := higherMeanCurv_zero _

@[simp] theorem meanCurvN_one (x : M) :
    meanCurvN H covAmb x 1 =
      LinearMap.trace ℝ (TangentSpace I x) (H.shapeN covAmb x).toLinearMap :=
  higherMeanCurv_one _

/-- Normalized $r$-th mean curvature $H_r(A_N)$ of `H.shapeN covAmb x`. -/
def normMeanCurvN (x : M) (r : ℕ) : ℝ := normMeanCurv (H.shapeN covAmb x).toLinearMap r

theorem normMeanCurvN_def (x : M) (r : ℕ) :
    normMeanCurvN H covAmb x r = normMeanCurv (H.shapeN covAmb x).toLinearMap r := by rfl

@[simp] theorem normMeanCurvN_zero (x : M) : normMeanCurvN H covAmb x 0 = 1 := normMeanCurv_zero _

theorem normMeanCurvN_one (x : M) :
    normMeanCurvN H covAmb x 1 = ((Module.finrank ℝ E : ℝ)⁻¹) *
      LinearMap.trace ℝ (TangentSpace I x) (H.shapeN covAmb x).toLinearMap := by
  rw [normMeanCurvN_def, normMeanCurv_one, finrank_tangentSpace]

/-- Newton transformation $T_r(A_N)$ of `H.shapeN covAmb x`. -/
def newtonTransN (x : M) (r : ℕ) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (newtonTrans (H.shapeN covAmb x).toLinearMap r).toContinuousLinearMap

theorem newtonTransN_def (x : M) (r : ℕ) :
    newtonTransN H covAmb x r =
      (newtonTrans (H.shapeN covAmb x).toLinearMap r).toContinuousLinearMap := by rfl

@[simp] theorem newtonTransN_toLinearMap (x : M) (r : ℕ) :
    (newtonTransN H covAmb x r).toLinearMap =
      newtonTrans (H.shapeN covAmb x).toLinearMap r := by rfl

@[simp] theorem newtonTransN_zero (x : M) :
    newtonTransN H covAmb x 0 = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v; simp [newtonTransN_def]

theorem newtonTransN_succ (x : M) (r : ℕ) :
    newtonTransN H covAmb x (r + 1) =
      ((-1 : ℝ) ^ (r + 1) * meanCurvN H covAmb x (r + 1)) •
          ContinuousLinearMap.id ℝ (TangentSpace I x) +
        (H.shapeN covAmb x).comp (newtonTransN H covAmb x r) := by
  ext v; simp [newtonTransN_def, meanCurvN_def, newtonTrans_succ]

/-- Whenever `A_E^* E_x = 0`, `E_x` is an eigenvector of `T_r^*` with eigenvalue
`(-1)^r * S_r^*`. -/
theorem newtonTransStar_radSec_of_shapeEStar_radSec {x : M}
    (hAE : H.shapeEStar covAmb x (H.radSec x) = 0) (r : ℕ) :
    newtonTransStar H covAmb x r (H.radSec x) =
      ((-1 : ℝ) ^ r * meanCurvStar H covAmb x r) • H.radSec x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [newtonTransStar_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ih, map_smul, hAE, smul_zero, add_zero]

theorem radForm_newtonTransStar (x : M) (r : ℕ) (u : TangentSpace I x) :
    H.radForm x (newtonTransStar H covAmb x r u) =
      (-1 : ℝ) ^ r * meanCurvStar H covAmb x r * H.radForm x u := by
  cases r with
  | zero => simp
  | succ r =>
    rw [newtonTransStar_succ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, H.radForm_shapeEStar, smul_eq_mul,
      add_zero]

theorem screenProj_newtonTransStar_of_mem_screen {x : M} (r : ℕ)
    {u : TangentSpace I x} (hu : H.screenProj x u = u) :
    H.screenProj x (newtonTransStar H covAmb x r u) = newtonTransStar H covAmb x r u := by
  have h0 : H.radForm x u = 0 := hu ▸ H.radForm_screenProj x u
  have h := H.eq_screenProj_add_radForm_smul x (newtonTransStar H covAmb x r u)
  rw [radForm_newtonTransStar, h0, mul_zero, zero_smul, add_zero] at h; exact h.symm

/-- Eq. `(3.14)` for `shapeEStar`: $\mathrm{tr}(T_r^*) = (-1)^r (n + 1 - r)\, S_r^*$. -/
theorem trace_newtonTransStar (x : M) (r : ℕ) :
    LinearMap.trace ℝ (TangentSpace I x) (newtonTransStar H covAmb x r).toLinearMap =
      if r ≤ Module.finrank ℝ E then
        (-1 : ℝ) ^ r * ((Module.finrank ℝ E - r : ℕ) : ℝ) * meanCurvStar H covAmb x r
      else 0 := by
  rw [newtonTransStar_toLinearMap, trace_newtonTrans, meanCurvStar_def, finrank_tangentSpace]

/-- Eq. `(3.15)` for `shapeEStar`: $\mathrm{tr}(A_E^* \circ T_{r-1}^*) = (-1)^{r-1} r S_r^*$. -/
theorem trace_comp_newtonTransStar (x : M) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((H.shapeEStar covAmb x).toLinearMap ∘ₗ
          (newtonTransStar H covAmb x (r - 1)).toLinearMap) =
      (-1 : ℝ) ^ (r - 1) * (r : ℝ) * meanCurvStar H covAmb x r := by
  rw [newtonTransStar_toLinearMap, trace_comp_newtonTrans _ hr, meanCurvStar_def]

/-- Eq. `(3.16)` for `shapeEStar`:
$\mathrm{tr}((A_E^*)^2 \circ T_{r-1}^*) = (-1)^r (-S_1^* S_r^* + (r + 1) S_{r+1}^*)$. -/
theorem trace_sq_comp_newtonTransStar (x : M) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace ℝ (TangentSpace I x)
        (((H.shapeEStar covAmb x).toLinearMap ^ (2 : ℕ)) ∘ₗ
          (newtonTransStar H covAmb x (r - 1)).toLinearMap) =
      (-1 : ℝ) ^ r * (-meanCurvStar H covAmb x 1 * meanCurvStar H covAmb x r +
        (r + 1 : ℝ) * meanCurvStar H covAmb x (r + 1)) := by
  rw [newtonTransStar_toLinearMap, trace_sq_comp_newtonTrans _ hr, meanCurvStar_def,
    meanCurvStar_def, meanCurvStar_def]

/-- Eq. `(3.17)` for `shapeEStar`:
$u(S_r^*) = (-1)^{r-1} \mathrm{tr}(T_{r-1}^* \circ (\nabla_u A_E^*))$. -/
theorem mvfderiv_meanCurvStar [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (x : M) (u : TangentSpace I x) {r : ℕ} (hr : 1 ≤ r) :
    mvfderiv I (fun y ↦ meanCurvStar H covAmb y r) x u =
      (-1 : ℝ) ^ (r - 1) * LinearMap.trace ℝ (TangentSpace I x)
        ((newtonTransStar H covAmb x (r - 1)).toLinearMap ∘ₗ
          (cov.hom cov (H.shapeEStar covAmb) x u).toLinearMap) :=
  mvfderiv_higherMeanCurv cov (H.shapeEStar covAmb)
    ((H.contMDiff_shapeEStar covAmb).mdifferentiable (by simp) x) u hr

theorem contMDiff_meanCurvStar [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (r : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ meanCurvStar H covAmb y r) :=
  contMDiff_higherMeanCurv_section (H.shapeEStar covAmb) le_rfl (H.contMDiff_shapeEStar covAmb) r

theorem contMDiff_normMeanCurvStar [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞] (r : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ normMeanCurvStar H covAmb y r) := by
  have heq : (fun y ↦ normMeanCurvStar H covAmb y r) =
      fun y ↦ ((Nat.choose (Module.finrank ℝ E) r : ℝ)⁻¹) * meanCurvStar H covAmb y r :=
    funext fun y ↦ by
      simp [normMeanCurvStar_def, normMeanCurv_def, meanCurvStar_def, finrank_tangentSpace]
  rw [heq]; exact contMDiff_const.mul (contMDiff_meanCurvStar H covAmb r)

theorem contMDiff_newtonTransStar [T2Space M] [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞] (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (newtonTransStar H covAmb y r)) :=
  contMDiff_newtonTrans_section (H.shapeEStar covAmb) le_rfl (H.contMDiff_shapeEStar covAmb) r

theorem contMDiff_meanCurvN [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (r : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ meanCurvN H covAmb y r) :=
  contMDiff_higherMeanCurv_section (H.shapeN covAmb) le_rfl (H.contMDiff_shapeN covAmb) r

theorem contMDiff_normMeanCurvN [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (r : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ normMeanCurvN H covAmb y r) := by
  have heq : (fun y ↦ normMeanCurvN H covAmb y r) =
      fun y ↦ ((Nat.choose (Module.finrank ℝ E) r : ℝ)⁻¹) * meanCurvN H covAmb y r :=
    funext fun y ↦ by
      simp [normMeanCurvN_def, normMeanCurv_def, meanCurvN_def, finrank_tangentSpace]
  rw [heq]; exact contMDiff_const.mul (contMDiff_meanCurvN H covAmb r)

theorem contMDiff_newtonTransN [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (newtonTransN H covAmb y r)) :=
  contMDiff_newtonTrans_section (H.shapeN covAmb) le_rfl (H.contMDiff_shapeN covAmb) r

/-- Eq. `(3.13)`: on an adapted screen eigenbasis `{E_x} ∪ {Z_i}` with `A_E^* E_x = 0` and
`A_E^* Z_i = κ_i Z_i`, $T_r^* Z_i = (-1)^r S_r^{*i} Z_i$. -/
theorem newtonTransStar_apply_screenBasis {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis (Option ι) ℝ (TangentSpace I x)) (hb0 : b none = H.radSec x)
    (hAE : H.shapeEStar covAmb x (H.radSec x) = 0)
    (κ : ι → ℝ) (hκ : ∀ i, H.shapeEStar covAmb x (b (some i)) = κ i • b (some i))
    (i : ι) (r : ℕ) :
    newtonTransStar H covAmb x r (b (some i)) =
      ((-1 : ℝ) ^ r * ((Finset.univ.erase i).val.map κ).esymm r) • b (some i) := by
  let κ₀ : Option ι → ℝ := Option.elim' 0 κ
  have hκ₀ : ∀ a, (H.shapeEStar covAmb x).toLinearMap (b a) = κ₀ a • b a := by
    rintro (_ | j); exacts [by simpa [κ₀, hb0] using hAE, hκ j]
  have happ := newtonTrans_apply_basis b κ₀ hκ₀ (some i) r
  have hset : Finset.univ.erase (some i) =
      insert (none : Option ι) ((Finset.univ.erase i).image some) := by ext (_ | j) <;> simp
  have hval : (Finset.univ.erase (some i)).val.map κ₀ =
      (0 : ℝ) ::ₘ ((Finset.univ.erase i).val.map κ) := by
    rw [hset, Finset.insert_val_of_notMem (by simp), Multiset.map_cons,
      Finset.image_val_of_injOn (Option.some_injective ι).injOn, Multiset.map_map]; rfl
  have hes : ∀ (s : Multiset ℝ) (k : ℕ), ((0 : ℝ) ::ₘ s).esymm k = s.esymm k := fun s k ↦ by
    cases k <;> simp [Multiset.esymm_cons]
  rwa [hval, hes] at happ

/-- **`r`-umbilical half-lightlike submanifold** (`arXiv:1608.02516`, Eq. `(3.12)`): at every
point `x : M`, `H.shapeEStar covAmb x` admits an adapted screen eigenbasis `{E_x} ∪ {Z_i}`
whose screen-deleted symmetric functions $S_r^{*i}$ agree for all $i, j$. -/
def IsRUmbilical (r : ℕ) : Prop :=
  ∀ x : M, ∃ (b : Module.Basis (Option (Fin (Module.finrank ℝ E - 1))) ℝ (TangentSpace I x))
      (κ : Fin (Module.finrank ℝ E - 1) → ℝ),
    b none = H.radSec x ∧ (∀ i, H.screenProj x (b (some i)) = b (some i)) ∧
    (∀ i, H.shapeEStar covAmb x (b (some i)) = κ i • b (some i)) ∧
    ∀ i j, ((Finset.univ.erase i).val.map κ).esymm r =
      ((Finset.univ.erase j).val.map κ).esymm r

omit [FiniteDimensional ℝ E] in
theorem isRUmbilical_def (r : ℕ) :
    IsRUmbilical H covAmb r ↔
      ∀ x : M, ∃ (b : Module.Basis (Option (Fin (Module.finrank ℝ E - 1))) ℝ (TangentSpace I x))
          (κ : Fin (Module.finrank ℝ E - 1) → ℝ),
        b none = H.radSec x ∧ (∀ i, H.screenProj x (b (some i)) = b (some i)) ∧
        (∀ i, H.shapeEStar covAmb x (b (some i)) = κ i • b (some i)) ∧
        ∀ i j, ((Finset.univ.erase i).val.map κ).esymm r =
          ((Finset.univ.erase j).val.map κ).esymm r := Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem isRUmbilical_one_iff :
    IsRUmbilical H covAmb 1 ↔
      ∀ x : M, ∃ (b : Module.Basis (Option (Fin (Module.finrank ℝ E - 1))) ℝ (TangentSpace I x))
          (κ : ℝ),
        b none = H.radSec x ∧ (∀ i, H.screenProj x (b (some i)) = b (some i)) ∧
        (∀ i, H.shapeEStar covAmb x (b (some i)) = κ • b (some i)) := by
  constructor
  · intro h x; obtain ⟨b, κ, hb0, hscr, hκ, heq⟩ := h x
    by_cases hpos : 0 < Module.finrank ℝ E - 1
    · refine ⟨b, κ ⟨0, hpos⟩, hb0, hscr, fun i ↦ ?_⟩
      have hsum := heq i ⟨0, hpos⟩; simp only [Multiset.esymm_one] at hsum
      change ∑ k ∈ Finset.univ.erase i, κ k = ∑ k ∈ Finset.univ.erase ⟨0, hpos⟩, κ k at hsum
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hsum
      rw [hκ i, show κ i = κ ⟨0, hpos⟩ by linarith]
    · exact ⟨b, 0, hb0, hscr, fun i ↦ False.elim (hpos i.pos)⟩
  · intro h x; obtain ⟨b, κ, hb0, hscr, hκ⟩ := h x
    exact ⟨b, fun _ ↦ κ, hb0, hscr, hκ, fun i j ↦ by simp [Multiset.esymm_one]⟩

/-- **`r`-maximal half-lightlike submanifold** (`arXiv:1608.02516`, Eq. `(3.12)`): $H_r^* = 0$
everywhere on `M`. -/
def IsRMaximal (r : ℕ) : Prop := ∀ x : M, normMeanCurvStar H covAmb x r = 0

theorem isRMaximal_def (r : ℕ) :
    IsRMaximal H covAmb r ↔ ∀ x : M, normMeanCurvStar H covAmb x r = 0 := Iff.rfl

theorem isRMaximal_iff_meanCurvStar_eq_zero {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    IsRMaximal H covAmb r ↔ ∀ x : M, meanCurvStar H covAmb x r = 0 := by
  have hpos : (Nat.choose (Module.finrank ℝ E) r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hr))
  refine forall_congr' fun x ↦ ?_
  rw [normMeanCurvStar_def, normMeanCurv_def, finrank_tangentSpace, mul_eq_zero, inv_eq_zero]
  exact or_iff_right hpos

end Invariants

section ImplicitCov

variable (H : HalfLightlikeSubmanifold I M J N gAmb)

theorem newtonTransStar_radSec_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (x : M) (r : ℕ) :
    newtonTransStar H covAmb x r (H.radSec x) =
      ((-1 : ℝ) ^ r * meanCurvStar H covAmb x r) • H.radSec x :=
  newtonTransStar_radSec_of_shapeEStar_radSec H covAmb
    (H.shapeEStar_radSec_of_isLeviCivitaConnection hLC x) r

theorem newtonTransStar_radSec_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (r : ℕ) :
    newtonTransStar H covAmb x r (H.radSec x) =
      ((-1 : ℝ) ^ r * meanCurvStar H covAmb x r) • H.radSec x :=
  newtonTransStar_radSec_of_shapeEStar_radSec H covAmb (H.shapeEStar_radSec_of_ssnm hSSNM x) r

theorem bilin_newtonTransStar_symm_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (x : M) (r : ℕ) (u v : TangentSpace I x) :
    H.inducedMetric x (newtonTransStar H covAmb x r u) v =
      H.inducedMetric x u (newtonTransStar H covAmb x r v) :=
  bilin_newtonTrans_symm (inducedMetricBilin H x)
    (H.inducedMetric_shapeEStar_symm_of_isLeviCivitaConnection hLC x) r u v

theorem bilin_newtonTransStar_symm_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (r : ℕ) (u v : TangentSpace I x) :
    H.inducedMetric x (newtonTransStar H covAmb x r u) v =
      H.inducedMetric x u (newtonTransStar H covAmb x r v) :=
  bilin_newtonTrans_symm (inducedMetricBilin H x)
    (H.inducedMetric_shapeEStar_symm_of_ssnm hSSNM x) r u v

end ImplicitCov

end HalfLightlikeOperators

end Papers.arxiv_1608_02516
