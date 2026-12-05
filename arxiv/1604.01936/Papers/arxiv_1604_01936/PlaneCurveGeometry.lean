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

public import Papers.arxiv_1604_01936.FermatEquiv
public import Papers.arxiv_1604_01936.IrreducibilityAndComponents
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety

import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal

/-!
# Plane Curve Degenerations, Strangeness, Nonreflexivity, and Closure (`arXiv:1604.01936`)

This module formalizes the rank-1 plane curve classification (Theorem 5.1(i)),
tangent lines, strangeness and nonreflexivity of `X_1` vs. non-strangeness of the Fermat curve
`X_I`, and the parameter space `𝒫 = ℙ(PlaneCurveMonomial q → k)` together with the projective
Zariski closure `closure ℒ_* = ℋ` from §5 (`Thesis.tex:655-687`) of Thanh Hoai Hoang,
*"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.planeDegenerateZ0`,
  `Papers.arxiv_1604_01936.planeDegenerateZ1`,
  `Papers.arxiv_1604_01936.theoinplane_rank_one`:
  rank-1 normal forms `Z_0 : x_0^{q+1} = 0` and `Z_1 : x_1 x_0^q = 0`, their non-equivalence,
  reducibility of `Z_0, Z_1, X_0, X_2`, and classification of rank-1 plane curves.
- `Papers.arxiv_1604_01936.planeCurveTangentLine`,
  `Papers.arxiv_1604_01936.planeCurveTangentLine_eq_projTangentSpace`,
  `Papers.arxiv_1604_01936.IsStrangePlaneCurve`,
  `Papers.arxiv_1604_01936.IsNonreflexivePlaneCurveForm`:
  projective tangent lines, strangeness (with `X_1` strange and `X_I` not strange), and
  nonreflexivity of `X_1`.
- `Papers.arxiv_1604_01936.PlaneCurveMonomial`,
  `Papers.arxiv_1604_01936.planeCurveForm`,
  `Papers.arxiv_1604_01936.hermitianPlaneMap`,
  `Papers.arxiv_1604_01936.planeCurveHermitianSubspace`,
  `Papers.arxiv_1604_01936.planeCurveIrredReducedSet`,
  `Papers.arxiv_1604_01936.planeCurveFermatOrbit`,
  `Papers.arxiv_1604_01936.planeCurveStrangeSet`,
  `Papers.arxiv_1604_01936.closure_projZariski_planeCurveFermatOrbit`:
  degree-`q + 1` plane curve parameter space `𝒫`, the closed Hermitian subspace `ℋ`,
  `ℒ_* ⊆ ℒ`, and the projective Zariski closure `closure ℒ_* = ℋ`.
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

universe u

section RankOnePlaneCurves

/-- The rank-1 plane curve matrix `Z_0` with `(0, 0)` entry `1` and all other entries `0`,
corresponding to `x_0^{q+1} = 0` (`Thesis.tex:660`). -/
def planeDegenerateZ0 (k : Type*) [CommSemiring k] : Matrix (Fin 3) (Fin 3) k :=
  fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `planeDegenerateZ0`. -/
theorem planeDegenerateZ0_def (k : Type*) [CommSemiring k] :
    planeDegenerateZ0 k = fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- Entry formula for `planeDegenerateZ0`. -/
@[simp, grind =]
theorem planeDegenerateZ0_apply (k : Type*) [CommSemiring k] (i j : Fin 3) :
    planeDegenerateZ0 k i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- The rank-1 plane curve matrix `Z_1` with `(1, 0)` entry `1` and all other entries `0`,
corresponding to `x_0^q x_1 = 0` (`Thesis.tex:660`). -/
def planeDegenerateZ1 (k : Type*) [CommSemiring k] : Matrix (Fin 3) (Fin 3) k :=
  fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `planeDegenerateZ1`. -/
theorem planeDegenerateZ1_def (k : Type*) [CommSemiring k] :
    planeDegenerateZ1 k = fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- Entry formula for `planeDegenerateZ1`. -/
@[simp, grind =]
theorem planeDegenerateZ1_apply (k : Type*) [CommSemiring k] (i j : Fin 3) :
    planeDegenerateZ1 k i j = if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- `hermitianPoly q (planeDegenerateZ0 k) = X 0 ^ (q + 1)`. -/
@[simp]
theorem hermitianPoly_planeDegenerateZ0 (k : Type*) [CommSemiring k] (q : ℕ) :
    hermitianPoly q (planeDegenerateZ0 k) = (X 0 : MvPolynomial (Fin 3) k) ^ (q + 1) := by
  rw [hermitianPoly_def, Fin.sum_univ_three]
  simp only [planeDegenerateZ0_apply, Fin.sum_univ_three, Fin.isValue]
  simp [pow_succ']

/-- `hermitianPoly q (planeDegenerateZ1 k) = X 1 * X 0 ^ q`. -/
@[simp]
theorem hermitianPoly_planeDegenerateZ1 (k : Type*) [CommSemiring k] (q : ℕ) :
    hermitianPoly q (planeDegenerateZ1 k) =
      (X 1 : MvPolynomial (Fin 3) k) * (X 0 : MvPolynomial (Fin 3) k) ^ q := by
  rw [hermitianPoly_def, Fin.sum_univ_three]
  simp only [planeDegenerateZ1_apply, Fin.sum_univ_three, Fin.isValue]
  simp

/-- `planeDegenerateZ0 k` has rank `1`. -/
theorem planeDegenerateZ0_rank (k : Type*) [Field k] : (planeDegenerateZ0 k).rank = 1 := by
  have heq : planeDegenerateZ0 k = Matrix.rankNormalForm k 3 3 1 := by
    ext i j
    rw [planeDegenerateZ0_apply, Matrix.rankNormalForm_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [heq, Matrix.rankNormalForm_rank (by omega)]

/-- `planeDegenerateZ1 k` has rank `1`. -/
theorem planeDegenerateZ1_rank (k : Type*) [Field k] : (planeDegenerateZ1 k).rank = 1 := by
  have heq : planeDegenerateZ1 k =
      (planeDegenerateZ0 k).submatrix (Equiv.swap (0 : Fin 3) 1) (Equiv.refl (Fin 3)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, Equiv.swap_apply_def]
  rw [heq, Matrix.rank_submatrix, planeDegenerateZ0_rank]

/-- `planeDegenerateZ0 k` is nonzero over any nontrivial ring. -/
theorem planeDegenerateZ0_ne_zero (k : Type*) [CommSemiring k] [Nontrivial k] :
    planeDegenerateZ0 k ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrFun h0 0) 0; simp at h

/-- `planeDegenerateZ1 k` is nonzero over any nontrivial ring. -/
theorem planeDegenerateZ1_ne_zero (k : Type*) [CommSemiring k] [Nontrivial k] :
    planeDegenerateZ1 k ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrFun h0 1) 0; simp at h

/-- `Z_0` and `Z_1` are never Hermitian-congruent (`¬ HermitianEquiv q Z_0 Z_1`). -/
theorem not_hermitianEquiv_planeDegenerateZ0_Z1 (k : Type*) [Field k] (q : ℕ) :
    ¬ HermitianEquiv q (planeDegenerateZ0 k) (planeDegenerateZ1 k) := by
  rw [hermitianEquiv_iff]
  rintro ⟨T, hT⟩
  have hmul : ∀ a b : Fin 3,
      (((T : Matrix (Fin 3) (Fin 3) k)ᵀ * planeDegenerateZ0 k *
        frobMatrix q (T : Matrix (Fin 3) (Fin 3) k)) a b) =
        (T : Matrix (Fin 3) (Fin 3) k) 0 a * (T : Matrix (Fin 3) (Fin 3) k) 0 b ^ q :=
    fun a b ↦ by simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h10 := congrFun (congrFun hT 1) 0
  have h11 := congrFun (congrFun hT 1) 1
  rw [hmul 1 0, planeDegenerateZ1_apply] at h10
  rw [hmul 1 1, planeDegenerateZ1_apply] at h11
  simp only [one_ne_zero, ↓reduceIte, and_self, ← pow_succ'] at h10 h11
  rw [eq_zero_of_pow_eq_zero h11, zero_mul] at h10
  exact zero_ne_one h10

/-- The projective curves `Z_0` and `Z_1` are not `PGL`-equivalent when `0 < q`. -/
theorem not_exists_pgl_image_planeDegenerateZ0_Z1 (k : Type*) [Field k] {q : ℕ} (hq : 0 < q) :
    ¬ ∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus q (planeDegenerateZ0 k) =
        hermitianLocus q (planeDegenerateZ1 k) := by
  rintro ⟨g, hg⟩
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk T =>
  have hmem_z0 : ∀ x ∈ hermitianLocus q (planeDegenerateZ0 k), x.rep 0 = 0 := fun x hx ↦ by
    rw [hermitianLocus_def, mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q _),
      hermitianPoly_planeDegenerateZ0, eval_pow, eval_X] at hx
    exact eq_zero_of_pow_eq_zero hx
  have hz : ∀ v : Fin 3 → k, (hv : v ≠ 0) → v 1 * v 0 ^ q = 0 →
      ∑ i : Fin 3, ((T⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) 0 i * v i = 0 := by
    intro v hv hev
    have hmem : Projectivization.mk k v hv ∈ hermitianLocus q (planeDegenerateZ1 k) := by
      rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _),
        hermitianPoly_planeDegenerateZ1]
      simpa using hev
    obtain ⟨x, hx, hxy⟩ := hg.symm ▸ hmem
    have hx_rep : Projectivization.mk k ((T⁻¹ : GL (Fin 3) k) • v)
        ((smul_ne_zero_iff_ne _).mpr hv) = x := by
      rw [← Projectivization.PGL.mk_smul_mk T⁻¹ hv, map_inv, ← hxy, inv_smul_smul]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp (hx_rep.trans x.mk_rep.symm)
    have h0 := congrFun hc 0
    rw [Pi.smul_apply, smul_eq_mul, hmem_z0 x hx, mul_zero] at h0
    have h0' : (((T⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) *ᵥ v) 0 = 0 := h0.symm
    simpa [Matrix.mulVec, dotProduct] using h0'
  refine (T⁻¹ : GL (Fin 3) k).det.ne_zero (Matrix.det_eq_zero_of_row_eq_zero 0 fun i ↦ ?_)
  fin_cases i
  · simpa [Fin.sum_univ_three] using hz ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0)) (by simp)
  · simpa [Fin.sum_univ_three] using
      hz ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)) (by simp [zero_pow hq.ne'])
  · simpa [Fin.sum_univ_three] using
      hz ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2)) (by simp [zero_pow hq.ne'])

/-- `hermitianPoly q (planeDegenerateZ0 k)` is not irreducible when `0 < q`. -/
theorem not_irreducible_hermitianPoly_planeDegenerateZ0 (k : Type*) [Field k] {q : ℕ}
    (hq : 0 < q) : ¬ Irreducible (hermitianPoly q (planeDegenerateZ0 k)) := by
  rw [hermitianPoly_planeDegenerateZ0, pow_succ']; intro hirr
  exact (hirr.isUnit_or_isUnit rfl).elim MvPolynomial.prime_X.not_isUnit fun hu ↦
    MvPolynomial.prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self (X 0) hq.ne').trans hu.dvd))

/-- `hermitianPoly q (planeDegenerateZ1 k)` is not irreducible when `0 < q`. -/
theorem not_irreducible_hermitianPoly_planeDegenerateZ1 (k : Type*) [Field k] {q : ℕ}
    (hq : 0 < q) : ¬ Irreducible (hermitianPoly q (planeDegenerateZ1 k)) := by
  rw [hermitianPoly_planeDegenerateZ1]; intro hirr
  exact (hirr.isUnit_or_isUnit rfl).elim MvPolynomial.prime_X.not_isUnit fun hu ↦
    MvPolynomial.prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self (X 0) hq.ne').trans hu.dvd))

/-- `hermitianPoly q (normalFormMatrix k 2 0)` (`X_0`) is not irreducible when `0 < q`. -/
theorem not_irreducible_hermitianPoly_normalFormMatrix_two_zero (k : Type*) [Field k] {q : ℕ}
    (hq : 0 < q) : ¬ Irreducible (hermitianPoly q (normalFormMatrix k 2 0)) := by
  have heq : hermitianPoly q (normalFormMatrix k 2 0) =
      (X 1 : MvPolynomial (Fin 3) k) * (X 0 ^ q + X 1 ^ (q - 1) * X 2) := by
    rw [hermitianPoly_normalFormMatrix_eq k q (by omega : 0 ≤ 2),
      normalFormTailPoly_of_lt k q (by omega : 0 < 2), normalFormBasePoly_def,
      normalFormBaseRestricted_of_ne k q (by omega : 0 ≠ 2), map_sum, Fin.sum_univ_two]
    have hpow : (X 1 : MvPolynomial (Fin 3) k) ^ q = X 1 * X 1 ^ (q - 1) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
    simp only [Fin.isValue, Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_one,
      Nat.reduceLT, ↓reduceDIte, map_mul, map_pow, rename_X, Fin.castSucc_one, Fin.castSucc_zero,
      Nat.reduceSub, Fin.mk_one, map_zero, add_zero]
    change (X 1 : MvPolynomial (Fin 3) k) ^ q * X 2 + X 1 * X 0 ^ q = _; rw [hpow]; ring
  rw [heq]; intro hirr
  refine (hirr.isUnit_or_isUnit rfl).elim MvPolynomial.prime_X.not_isUnit fun hu ↦ ?_
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have h0 : (0 : k) = c := by simpa [zero_pow hq.ne'] using congrArg (eval (0 : Fin 3 → k)) hc
  have h1 : (1 : k) = c := by simpa using congrArg (eval ![1, 0, 0]) hc
  exact one_ne_zero (h1.trans h0.symm)

/-- `hermitianPoly q (normalFormMatrix k 2 2)` (`X_2`) is not irreducible over an algebraically
closed field `k` when `0 < q`. -/
theorem not_irreducible_hermitianPoly_normalFormMatrix_two_two (k : Type*) [Field k]
    [IsAlgClosed k] {q : ℕ} (hq : 0 < q) :
    ¬ Irreducible (hermitianPoly q (normalFormMatrix k 2 2)) := by
  have heq : hermitianPoly q (normalFormMatrix k 2 2) =
      (X 0 : MvPolynomial (Fin 3) k) ^ (q + 1) + (X 1 : MvPolynomial (Fin 3) k) ^ (q + 1) := by
    rw [hermitianPoly_normalFormMatrix_eq k q (le_refl 2), normalFormTailPoly_self, zero_mul,
      zero_add, normalFormBasePoly_self, Fin.sum_univ_two]; rfl
  obtain ⟨ζ, hζ⟩ := exists_pow_eq_of_isAlgClosed (k := k) (Nat.succ_pos q) (-1)
  let L : MvPolynomial (Fin 3) k := X 0 - C ζ * X 1
  let G : MvPolynomial (Fin 3) k := ∑ i ∈ Finset.range (q + 1), X 0 ^ i * (C ζ * X 1) ^ (q - i)
  have hfac : hermitianPoly q (normalFormMatrix k 2 2) = L * G := by
    rw [heq]
    have hsub := geom_sum₂_mul (X (0 : Fin 3) : MvPolynomial (Fin 3) k) (C ζ * X 1) (q + 1)
    rw [mul_pow, ← C_pow, hζ, map_neg, map_one, neg_one_mul, sub_neg_eq_add] at hsub
    simpa [L, G, mul_comm L G, Nat.add_sub_cancel] using hsub.symm
  rw [hfac]; intro hirr
  refine (hirr.isUnit_or_isUnit rfl).elim (fun hu ↦ ?_) (fun hu ↦ ?_)
  · obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h0 : (0 : k) = c := by simpa [L] using congrArg (eval ![0, 0, 0]) hc
    have h1 : (1 : k) = c := by simpa [L] using congrArg (eval ![1, 0, 0]) hc
    exact one_ne_zero (h1.trans h0.symm)
  · obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hG_hom : G.IsHomogeneous q := IsHomogeneous.sum _ _ _ fun i hi ↦ by
      have hlin : (C ζ * X (1 : Fin 3) : MvPolynomial (Fin 3) k).IsHomogeneous 1 := by
        simpa [zero_add] using (isHomogeneous_C (Fin 3) ζ).mul (isHomogeneous_X k 1)
      simpa [one_mul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] using
        (isHomogeneous_X_pow 0 i).mul (hlin.pow (q - i))
    have hG0 : G ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, heq] at hfac
      have hev := congrArg (eval ![1, 0, 0]) hfac; simp at hev
    have hdeg := hG_hom.totalDegree hG0; rw [hc, totalDegree_C] at hdeg; omega

private lemma rank_one_outer_prod {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (hA : A.rank = 1) : ∃ u v : Fin 3 → k, u ≠ 0 ∧ v ≠ 0 ∧ A = fun i j ↦ u i * v j := by
  obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm A
  rw [hA] at hXY
  have hA_eq : A = uX⁻¹.1 * Matrix.rankNormalForm k 3 3 1 * uY⁻¹.1 := by
    rw [← hXY]; simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  let u : Fin 3 → k := fun i ↦ uX⁻¹.1 i 0; let v : Fin 3 → k := fun j ↦ uY⁻¹.1 0 j
  have hA_uv : A = fun i j ↦ u i * v j := by
    ext i j; rw [hA_eq]
    simp [Matrix.mul_apply, Matrix.rankNormalForm_apply, Fin.sum_univ_three, u, v]
  refine ⟨u, v, fun h0 ↦ ?_, fun h0 ↦ ?_, hA_uv⟩ <;>
    exact one_ne_zero (by
      rw [show A = 0 by rw [hA_uv]; ext i j; simp [congrFun h0], Matrix.rank_zero] at hA
      exact hA.symm)

private lemma rank_one_congruence_formula {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) (u w : Fin 3 → k) (T : Matrix (Fin 3) (Fin 3) k) :
    (Tᵀ * Matrix.of (fun a b ↦ u a * w b ^ (p ^ e)) * frobMatrix (p ^ e) T) =
      Matrix.of fun i j ↦ (Tᵀ *ᵥ u) i * ((Tᵀ *ᵥ w) j) ^ (p ^ e) := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hinner (a : Fin 3) :
      (Matrix.of (fun r b ↦ u r * w b ^ (p ^ e)) * frobMatrix (p ^ e) T) a j =
        u a * ((Tᵀ *ᵥ w) j) ^ (p ^ e) := by
    rw [Matrix.mul_apply]
    have hpow : ((Tᵀ *ᵥ w) j) ^ (p ^ e) = ∑ b : Fin 3, w b ^ (p ^ e) * T b j ^ (p ^ e) := by
      change iterateFrobenius k p e (∑ b : Fin 3, T b j * w b) = _; rw [map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [map_mul, iterateFrobenius_def, iterateFrobenius_def]; ring
    rw [hpow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Matrix.of_apply, frobMatrix_apply]; ring
  simp_rw [hinner, ← mul_assoc]; rw [← Finset.sum_mul]; rfl

private lemma exists_gl_transpose_mulVec_of_linearIndependent {k : Type*} [Field k] {r : ℕ}
    (hr : r ≤ 3) {v : Fin r → (Fin 3 → k)} (hv : LinearIndependent k v) :
    ∃ T : GL (Fin 3) k, ∀ i : Fin r,
      (T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ v i = Pi.single (Fin.castLE hr i) 1 := by
  let b' : Module.Basis (Fin 3) k (Fin 3 → k) :=
    ((Submodule.span k (Set.range v)).extendBasis (Module.Basis.span hv)).reindex
      (finCongr (Module.finrank_fin_fun k))
  let eStd := Pi.basisFun k (Fin 3)
  let L : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k) := b'.equiv eStd (Equiv.refl (Fin 3))
  let M := LinearMap.toMatrix eStd eStd L.toLinearMap
  let N := LinearMap.toMatrix eStd eStd L.symm.toLinearMap
  have hMN : M * N = 1 := by
    dsimp only [M, N]; rw [← LinearMap.toMatrix_mul,
      show L.toLinearMap * L.symm.toLinearMap = 1 from LinearMap.ext L.apply_symm_apply,
      LinearMap.toMatrix_one]
  have hNM : N * M = 1 := by
    dsimp only [M, N]; rw [← LinearMap.toMatrix_mul,
      show L.symm.toLinearMap * L.toLinearMap = 1 from LinearMap.ext L.symm_apply_apply,
      LinearMap.toMatrix_one]
  refine ⟨⟨Mᵀ, Nᵀ, by rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hMN, Matrix.transpose_one]⟩, fun i ↦ ?_⟩
  have hmul : M *ᵥ v i = L (v i) := by
    have h := LinearMap.toMatrix_mulVec_repr eStd eStd L.toLinearMap (v i)
    have hr' : ∀ x : Fin 3 → k, ⇑(eStd.repr x) = x := fun x ↦
      funext (Pi.basisFun_repr k (Fin 3) x)
    change M *ᵥ ⇑(eStd.repr (v i)) = ⇑(eStd.repr (L (v i))) at h; rwa [hr', hr'] at h
  have hbi : b' (Fin.castLE hr i) = v i := by
    have hcast : (finCongr (Module.finrank_fin_fun k)).symm (Fin.castLE hr i) =
        Fin.castLE (by rw [Module.finrank_fin_fun]; exact hr) i := by ext; rfl
    rw [Module.Basis.reindex_apply, hcast, Submodule.extendBasis_castLE]
    exact congrArg Subtype.val (Module.Basis.span_apply hv i)
  rw [Matrix.transpose_transpose, hmul, ← hbi]; simp [L, eStd, Pi.basisFun_apply]

/-- **Theorem 5.1(i) (`Thesis.tex:660, 671-676`)**: over an algebraically closed
field `k` of characteristic `p > 0`, for `q = p ^ e` (`0 < e`), every rank-`1` `3 × 3` matrix
`A` is Hermitian-congruent to `Z_0` (`x_0^{q+1} = 0`) or `Z_1` (`x_0^q x_1 = 0`). -/
theorem theoinplane_rank_one {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA : A.rank = 1) :
    HermitianEquiv (p ^ e) A (planeDegenerateZ0 k) ∨
      HermitianEquiv (p ^ e) A (planeDegenerateZ1 k) := by
  have hq : 0 < p ^ e := Nat.zero_lt_of_lt (one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne')
  obtain ⟨u, v, hu, hv, hA_uv⟩ := rank_one_outer_prod hA
  obtain ⟨w, hw_pow⟩ := exists_vec_pow_eq (k := k) hq v
  have hw : w ≠ 0 := fun h0 ↦ hv <| funext fun j ↦ by
    have hj := congrFun hw_pow j; rw [h0, Pi.zero_apply, zero_pow hq.ne'] at hj; exact hj.symm
  have hA_eq : A = Matrix.of (fun a b ↦ u a * w b ^ (p ^ e)) := by
    ext a b; rw [hA_uv, Matrix.of_apply, congrFun hw_pow b]
  by_cases hli : LinearIndependent k ![w, u]
  · right
    obtain ⟨T, hT⟩ := exists_gl_transpose_mulVec_of_linearIndependent (by decide : 2 ≤ 3) hli
    rw [hermitianEquiv_iff]; refine ⟨T, ?_⟩
    rw [hA_eq, rank_one_congruence_formula]; ext i j
    have hwT := hT 0; have huT := hT 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.castLE_zero] at hwT huT
    rw [Matrix.of_apply, huT, hwT, Pi.single_apply, Pi.single_apply]
    fin_cases i <;> fin_cases j <;> simp [zero_pow hq.ne']
  · left; rw [Fintype.linearIndependent_iff] at hli; push Not at hli
    obtain ⟨c, hc0, j₀, hj₀⟩ := hli
    have hc_sum : c 0 • w + c 1 • u = 0 := by simpa [Fin.sum_univ_two] using hc0
    have hc0_ne : c 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hc_sum
      fin_cases j₀ <;> [exact hj₀ h0; exact hj₀ ((smul_eq_zero.mp hc_sum).resolve_right hu)]
    let α : k := -(c 1 / c 0)
    have hw_eq : w = α • u := by
      rw [← inv_smul_smul₀ hc0_ne w, eq_neg_of_add_eq_zero_left hc_sum, smul_neg, smul_smul]
      ext i; simp [α, div_eq_mul_inv, mul_comm]
    have hα : α ≠ 0 := fun h0 ↦ hw (by rw [hw_eq, h0, zero_smul])
    obtain ⟨β, hβ⟩ := exists_pow_eq_of_isAlgClosed (k := k) (Nat.succ_pos (p ^ e))
      ((α ^ (p ^ e))⁻¹)
    have hβ0 : β ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at hβ; exact inv_ne_zero (pow_ne_zero _ hα) hβ.symm
    have hli1 : LinearIndependent k ![β⁻¹ • u] := by
      rw [Fintype.linearIndependent_iff]; intro d hd i; fin_cases i; rw [Fin.sum_univ_one] at hd
      exact (smul_eq_zero.mp hd).resolve_right (smul_ne_zero (inv_ne_zero hβ0) hu)
    obtain ⟨T, hT⟩ := exists_gl_transpose_mulVec_of_linearIndependent (by decide : 1 ≤ 3) hli1
    rw [hermitianEquiv_iff]; refine ⟨T, ?_⟩; rw [hA_eq, rank_one_congruence_formula]
    have hu'T : (T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ (β⁻¹ • u) = Pi.single 0 1 := by
      simpa using hT 0
    have huT : (T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ u = β • Pi.single 0 1 := by
      rw [show u = β • (β⁻¹ • u) by simp [smul_inv_smul₀ hβ0], Matrix.mulVec_smul, hu'T]
    have hwT : (T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ w = (α * β) • Pi.single 0 1 := by
      rw [hw_eq, Matrix.mulVec_smul, huT, smul_smul]
    ext i j; rw [Matrix.of_apply, huT, hwT, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, Pi.single_apply, Pi.single_apply]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, planeDegenerateZ0_apply,
        and_self]
      rw [mul_pow, ← mul_assoc, mul_comm β, mul_assoc, ← pow_succ', hβ,
        mul_inv_cancel₀ (pow_ne_zero _ hα)]
    all_goals simp [zero_pow hq.ne']

/-- Scheme isomorphism corollary of `theoinplane_rank_one` (Theorem 5.1(i)). -/
theorem theoinplane_rank_one_schemeIso {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k}
    (hA : A.rank = 1) :
    Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (planeDegenerateZ0 k)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (planeDegenerateZ1 k)) :=
  (theoinplane_rank_one p he hA).elim
    (fun h0 ↦ Or.inl ⟨(hermitianEquiv_symm p e h0).schemeIso p e⟩)
    (fun h1 ↦ Or.inr ⟨(hermitianEquiv_symm p e h1).schemeIso p e⟩)

/-- `PGL` locus-image corollary of `theoinplane_rank_one` (Theorem 5.1(i)). -/
theorem theoinplane_rank_one_pgl {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA : A.rank = 1) :
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeDegenerateZ0 k) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeDegenerateZ1 k) =
        hermitianLocus (p ^ e) A) :=
  (theoinplane_rank_one p he hA).elim
    (fun h0 ↦ Or.inl (h0.exists_pgl_smul_image_hermitianLocus p e))
    (fun h1 ↦ Or.inr (h1.exists_pgl_smul_image_hermitianLocus p e))

end RankOnePlaneCurves

section TangentLinesStrangenessNonreflexivity

/-- The projective tangent line to the plane curve defined by `F` at `x ∈ ℙ²`:
`{ y | ∑ i, eval x.rep (pderiv i F) * y.rep i = 0 }` (`Thesis.tex:680`). -/
noncomputable def planeCurveTangentLine {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k)
    (x : ℙ k (Fin 3 → k)) : Set (ℙ k (Fin 3 → k)) :=
  {y | ∑ i : Fin 3, eval x.rep (pderiv i F) * y.rep i = 0}

/-- Definitional unfolding of `planeCurveTangentLine`. -/
theorem planeCurveTangentLine_def {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k)
    (x : ℙ k (Fin 3 → k)) :
    planeCurveTangentLine F x =
      {y | ∑ i : Fin 3, eval x.rep (pderiv i F) * y.rep i = 0} := by rfl

/-- Membership characterization for `planeCurveTangentLine`. -/
@[simp, grind =]
theorem mem_planeCurveTangentLine_iff {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k)
    (x y : ℙ k (Fin 3 → k)) :
    y ∈ planeCurveTangentLine F x ↔ ∑ i : Fin 3, eval x.rep (pderiv i F) * y.rep i = 0 := Iff.rfl

private lemma eval_pderiv_smul_of_isHomogeneous {k : Type*} [Field k] {d : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) (c : k) (hc : c ≠ 0)
    (v : Fin 3 → k) (i : Fin 3) :
    eval (c • v) (pderiv i F) = c ^ (d - 1) * eval v (pderiv i F) := by
  by_cases hd : d = 0
  · classical
    subst hd; rw [totalDegree_eq_zero_iff_eq_C.mp
      (if h0 : F = 0 then by simp [h0] else hF.totalDegree h0)]; simp
  · let p : Fin 3 → MvPolynomial (Fin 3) k := fun j ↦ C c * X j
    have hp_sub : p = fun j ↦ ∑ l : Fin 3, C ((c • (1 : Matrix (Fin 3) (Fin 3) k)) j l) * X l :=
      funext fun j ↦ by rw [Fin.sum_univ_three]; fin_cases j <;> simp [p]
    have hp_eval : aeval p F = C (c ^ d) * F := by
      rw [show aeval p F = MvPolynomial.linearSubst (c • (1 : Matrix (Fin 3) (Fin 3) k)) F by
        rw [MvPolynomial.linearSubst_eq_aeval, hp_sub], hF.linearSubst_smul,
        MvPolynomial.linearSubst_one, AlgHom.id_apply, Algebra.smul_def]; rfl
    have hder := congrArg (fun q ↦ eval v (pderiv i q)) hp_eval
    rw [eval_pderiv_aeval_eq_sum] at hder
    have hpi : (fun j ↦ eval v (p j)) = c • v := funext fun j ↦ by simp [p]
    have hpd (j : Fin 3) : eval v (pderiv i (p j)) = if j = i then c else 0 := by
      by_cases hji : j = i <;> simp [p, hji]
    rw [hpi] at hder
    simp only [hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hder
    have hrhs : eval v (pderiv i (C (c ^ d) * F)) = c ^ d * eval v (pderiv i F) := by
      simp [Derivation.leibniz]
    rw [hrhs, mul_comm _ c, show c ^ d = c * c ^ (d - 1) by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ'], mul_assoc] at hder
    exact mul_left_cancel₀ hc hder

private lemma rep_mk_eq_smul (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {v : V} (hv : v ≠ 0) : ∃ c : kˣ, (Projectivization.mk k v hv).rep = c.1 • v := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp (Projectivization.mk k v hv).mk_rep
  exact ⟨Units.mk0 a fun h0 ↦
    (Projectivization.mk k v hv).rep_ne_zero (by rw [← ha, h0, zero_smul]), ha.symm⟩

/-- Representative-independent formula for `planeCurveTangentLine` of a homogeneous polynomial. -/
theorem mk_mem_planeCurveTangentLine_mk_iff {k : Type*} [Field k] {d : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) {v w : Fin 3 → k}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk k w hw ∈ planeCurveTangentLine F (Projectivization.mk k v hv) ↔
      ∑ i : Fin 3, eval v (pderiv i F) * w i = 0 := by
  obtain ⟨a, ha⟩ := rep_mk_eq_smul k hv; obtain ⟨b, hb⟩ := rep_mk_eq_smul k hw
  rw [mem_planeCurveTangentLine_iff, ha, hb]
  have hsum : (∑ i : Fin 3, eval (a.1 • v) (pderiv i F) * (b.1 • w) i) =
      (a.1 ^ (d - 1) * b.1) * ∑ i : Fin 3, eval v (pderiv i F) * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_pderiv_smul_of_isHomogeneous hF a.1 a.ne_zero v i, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ a.ne_zero) b.ne_zero)]

private lemma sum_eval_pderiv_mul_of_eval_eq_zero {k : Type*} [Field k]
    {F r : MvPolynomial (Fin 3) k} {v w : Fin 3 → k} (hvF : eval v F = 0) :
    (∑ i : Fin 3, eval v (pderiv i (F * r)) * w i) =
      eval v r * ∑ i : Fin 3, eval v (pderiv i F) * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Derivation.leibniz, hvF]; ring

private lemma vanishingIdeal_affineCone_hypersurfaceLocus {k : Type*} [Field k] [IsAlgClosed k]
    {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d)
    (hirr : Irreducible F) :
    MvPolynomial.vanishingIdeal k (Projectivization.affineCone F.hypersurfaceLocus) =
      Ideal.span {F} := by
  rw [← Projectivization.projVanishingIdeal_def,
    Projectivization.projVanishingIdeal_hypersurfaceLocus_eq_span hd hF hirr]

/-- Connection between `planeCurveTangentLine` and PaperLib's
`Projectivization.projTangentSpace` for an irreducible homogeneous plane curve over an
algebraically closed field. -/
theorem planeCurveTangentLine_eq_projTangentSpace {k : Type*} [Field k] [IsAlgClosed k]
    {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d)
    (hirr : Irreducible F) {x : ℙ k (Fin 3 → k)} (hx : x ∈ F.hypersurfaceLocus) :
    planeCurveTangentLine F x =
      (Projectivization.projTangentSpace F.hypersurfaceLocus x : Set (ℙ k (Fin 3 → k))) := by
  have hx_eval : eval x.rep F = 0 := (mem_hypersurfaceLocus_iff_eval_rep hF x).mp hx
  have hvan := vanishingIdeal_affineCone_hypersurfaceLocus hd hF hirr; ext y
  rw [mem_planeCurveTangentLine_iff, SetLike.mem_coe, Projectivization.projTangentSpace_def,
    Submodule.mem_projectivization_iff_submodule_le, y.submodule_eq,
    Submodule.span_singleton_le_iff_mem, Projectivization.mem_affineTangentSpace_iff, hvan]
  refine ⟨fun hy g hg ↦ ?_, fun hy ↦ hy F (Ideal.subset_span rfl)⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg
  rw [sum_eval_pderiv_mul_of_eval_eq_zero hx_eval, hy, mul_zero]

/-- At a nonsingular point (`∃ i, eval x.rep (pderiv i F) ≠ 0`) of an irreducible homogeneous
plane curve over an algebraically closed field, `x` is a `Projectivization.IsSmoothPoint` and
its affine tangent space has dimension `2`. -/
theorem isSmoothPoint_hypersurfaceLocus_of_exists_pderiv_ne_zero {k : Type*} [Field k]
    [IsAlgClosed k] {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d)
    (hirr : Irreducible F) {x : ℙ k (Fin 3 → k)} (hx : x ∈ F.hypersurfaceLocus)
    (hgrad : ∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) :
    Projectivization.IsSmoothPoint F.hypersurfaceLocus x ∧
      Module.finrank k (Projectivization.affineTangentSpace F.hypersurfaceLocus x) = 2 := by
  have hx_eval : eval x.rep F = 0 := (mem_hypersurfaceLocus_iff_eval_rep hF x).mp hx
  have hvan := vanishingIdeal_affineCone_hypersurfaceLocus hd hF hirr
  let φ : (Fin 3 → k) →ₗ[k] k :=
    { toFun := fun w ↦ ∑ i : Fin 3, eval x.rep (pderiv i F) * w i
      map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker : Projectivization.affineTangentSpace F.hypersurfaceLocus x = LinearMap.ker φ := by
    ext w; rw [Projectivization.mem_affineTangentSpace_iff, hvan, LinearMap.mem_ker]
    refine ⟨fun hw ↦ hw F (Ideal.subset_span rfl), fun hw g hg ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg
    have hw' : (∑ i : Fin 3, eval x.rep (pderiv i F) * w i) = 0 := hw
    rw [sum_eval_pderiv_mul_of_eval_eq_zero hx_eval, hw', mul_zero]
  obtain ⟨i₀, hi₀⟩ := hgrad
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun c ↦
    ⟨(c / eval x.rep (pderiv i₀ F)) • Pi.single i₀ 1, by
      simp [φ, Pi.single_apply, div_mul_cancel₀ _ hi₀]⟩
  have hdim_tan : Module.finrank k
      (Projectivization.affineTangentSpace F.hypersurfaceLocus x) = 2 := by
    have hrk := φ.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk; rw [hker]; omega
  have hV_irr : Projectivization.IsIrreducibleHypersurface F.hypersurfaceLocus :=
    ⟨d, F, hd, hF, hirr, rfl⟩
  have hproj_dim : Projectivization.projDim k F.hypersurfaceLocus = 1 := by
    simpa using (Projectivization.isIrreducibleHypersurface_iff_projDim (K := k) (n := 2)
      (by omega) hV_irr.isClosed_projZariski hV_irr.isIrreducible_projZariski).mp hV_irr
  have hcone_dim : Projectivization.affineConeDim k F.hypersurfaceLocus = 2 := by
    have h := Projectivization.projDim_add_one_eq_affineConeDim (K := k) hV_irr.nonempty; omega
  exact ⟨(Projectivization.isSmoothPoint_def _ _).mpr ⟨hx, hdim_tan.trans hcone_dim.symm⟩,
    hdim_tan⟩

/-- A plane curve form `F` is *strange* if all tangent lines at its smooth points pass through a
common point `Q ∈ ℙ²` (`Thesis.tex:680, 686`). -/
def IsStrangePlaneCurve {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  ∃ Q : ℙ k (Fin 3 → k), ∀ x ∈ F.hypersurfaceLocus,
    (∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) → Q ∈ planeCurveTangentLine F x

/-- Definitional unfolding of `IsStrangePlaneCurve`. -/
theorem isStrangePlaneCurve_def {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) :
    IsStrangePlaneCurve F =
      (∃ Q : ℙ k (Fin 3 → k), ∀ x ∈ F.hypersurfaceLocus,
        (∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) → Q ∈ planeCurveTangentLine F x) := by rfl

/-- Characterization of `IsStrangePlaneCurve`. -/
@[simp, grind =]
theorem isStrangePlaneCurve_iff {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) :
    IsStrangePlaneCurve F ↔
      ∃ Q : ℙ k (Fin 3 → k), ∀ x ∈ F.hypersurfaceLocus,
        (∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) → Q ∈ planeCurveTangentLine F x := Iff.rfl

/-- `IsStrangePlaneCurve` is invariant under scaling by a unit `c : kˣ`. -/
theorem isStrangePlaneCurve_C_mul_iff {k : Type*} [Field k] (c : kˣ)
    (F : MvPolynomial (Fin 3) k) :
    IsStrangePlaneCurve (MvPolynomial.C c.1 * F) ↔ IsStrangePlaneCurve F := by
  have hloc : (MvPolynomial.C c.1 * F).hypersurfaceLocus = F.hypersurfaceLocus := by
    ext x
    simp only [mem_hypersurfaceLocus_iff, map_mul, eval_C, mul_eq_zero, Units.ne_zero, false_or]
  have hpd : ∀ i : Fin 3, pderiv i (MvPolynomial.C c.1 * F) = MvPolynomial.C c.1 * pderiv i F :=
    fun i ↦ by simp [Derivation.leibniz]
  have htan : ∀ x : ℙ k (Fin 3 → k),
      planeCurveTangentLine (MvPolynomial.C c.1 * F) x = planeCurveTangentLine F x := fun x ↦ by
    ext y; simp only [mem_planeCurveTangentLine_iff, hpd, map_mul, eval_C]
    have hsum : (∑ i : Fin 3, c.1 * eval x.rep (pderiv i F) * y.rep i) =
        c.1 * ∑ i : Fin 3, eval x.rep (pderiv i F) * y.rep i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, mul_eq_zero, or_iff_right c.ne_zero]
  simp only [isStrangePlaneCurve_iff, hloc, hpd, htan, map_mul, eval_C, ne_eq, mul_eq_zero,
    Units.ne_zero, false_or]

private lemma pgl_mk_smul_rep {k : Type*} [Field k] (T : GL (Fin 3) k) (x : ℙ k (Fin 3 → k)) :
    ∃ c : k, c ≠ 0 ∧
      (Matrix.ProjGenLinGroup.mk T • x).rep = c • ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ x.rep) := by
  have hne : (T : Matrix (Fin 3) (Fin 3) k) *ᵥ x.rep ≠ 0 := by
    change T • x.rep ≠ 0; exact (smul_ne_zero_iff_ne T).mpr x.rep_ne_zero
  have hx_mk : Matrix.ProjGenLinGroup.mk T • x =
      Projectivization.mk k ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ x.rep) hne := by
    conv_lhs => rw [← x.mk_rep, Projectivization.PGL.mk_smul_mk]
    rfl
  obtain ⟨c, hc⟩ := rep_mk_eq_smul k hne; exact ⟨c.1, c.ne_zero, by rw [hx_mk, hc]⟩

private lemma eval_pderiv_linearSubst_eq_mulVec {k : Type*} [Field k]
    (T : Matrix (Fin 3) (Fin 3) k) (F : MvPolynomial (Fin 3) k) (v : Fin 3 → k) :
    (fun j ↦ eval v (pderiv j (MvPolynomial.linearSubst T F))) =
      Tᵀ *ᵥ (fun i ↦ eval (T *ᵥ v) (pderiv i F)) := by
  let p : Fin 3 → MvPolynomial (Fin 3) k := fun i ↦ ∑ j : Fin 3, C (T i j) * X j
  have hsub : MvPolynomial.linearSubst T F = aeval p F := by
    rw [MvPolynomial.linearSubst_eq_aeval]
  have hp : (fun i ↦ eval v (p i)) = T *ᵥ v := funext fun i ↦ by
    simp [p, Matrix.mulVec, dotProduct]
  have hpd : ∀ i j : Fin 3, eval v (pderiv j (p i)) = T i j := fun i j ↦ by
    simp [p, pderiv_X, Pi.single_apply]
  ext j; rw [hsub, eval_pderiv_aeval_eq_sum]
  simp [hp, hpd, Matrix.mulVec, dotProduct, mul_comm]

private lemma sum_eval_pderiv_linearSubst {k : Type*} [Field k] (T : Matrix (Fin 3) (Fin 3) k)
    (F : MvPolynomial (Fin 3) k) (v w : Fin 3 → k) :
    ∑ j : Fin 3, eval v (pderiv j (MvPolynomial.linearSubst T F)) * w j =
      ∑ i : Fin 3, eval (T *ᵥ v) (pderiv i F) * (T *ᵥ w) i := by
  simp_rw [congrFun (eval_pderiv_linearSubst_eq_mulVec T F v), Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_pderiv_linearSubst_ne_zero_iff {k : Type*} [Field k] {d : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) (T : GL (Fin 3) k)
    (x : ℙ k (Fin 3 → k)) :
    (∃ j : Fin 3,
      eval x.rep (pderiv j (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F)) ≠ 0) ↔
    (∃ i : Fin 3, eval (Matrix.ProjGenLinGroup.mk T • x).rep (pderiv i F) ≠ 0) := by
  obtain ⟨c, hc0, hc⟩ := pgl_mk_smul_rep T x
  let gradF : Fin 3 → k := fun i ↦ eval ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ x.rep) (pderiv i F)
  have hvec := eval_pderiv_linearSubst_eq_mulVec (T : Matrix (Fin 3) (Fin 3) k) F x.rep
  have hscale : ∀ i : Fin 3,
      eval (Matrix.ProjGenLinGroup.mk T • x).rep (pderiv i F) = c ^ (d - 1) * gradF i :=
    fun i ↦ by rw [hc, eval_pderiv_smul_of_isHomogeneous hF c hc0 _ i]
  have hdet : ((T : Matrix (Fin 3) (Fin 3) k)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact T.det.ne_zero
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra! hall
    have hg0 : gradF = 0 := funext fun i ↦
      (mul_eq_zero.mp (by rw [← hscale i]; exact hall i)).resolve_left (pow_ne_zero _ hc0)
    have h0 := congrFun hvec j
    change eval x.rep (pderiv j (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F)) =
      ((T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ gradF) j at h0
    rw [hg0, Matrix.mulVec_zero, Pi.zero_apply] at h0
    exact hj h0
  · by_contra! hall
    have hmul0 : (T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ gradF = 0 := by
      change (T : Matrix (Fin 3) (Fin 3) k)ᵀ *ᵥ (fun i ↦ eval (_ *ᵥ x.rep) (pderiv i F)) = 0
      rw [← hvec]; exact funext hall
    have hg0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul0) i
    exact hi (by simp [hscale i, hg0])

/-- **Projective invariance of strangeness**: `IsStrangePlaneCurve` is invariant under
`linearSubst T` for `T : GL (Fin 3) k` when `F` is homogeneous. -/
theorem isStrangePlaneCurve_linearSubst_iff {k : Type*} [Field k] {d : ℕ}
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) (T : GL (Fin 3) k) :
    IsStrangePlaneCurve (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F) ↔
      IsStrangePlaneCurve F := by
  have hpre := preimage_smul_hermitianLocus T F hF
  have htan (x Q : ℙ k (Fin 3 → k)) :
      Q ∈ planeCurveTangentLine (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F) x ↔
      Matrix.ProjGenLinGroup.mk T • Q ∈
        planeCurveTangentLine F (Matrix.ProjGenLinGroup.mk T • x) := by
    obtain ⟨a, ha0, ha⟩ := pgl_mk_smul_rep T x; obtain ⟨b, hb0, hb⟩ := pgl_mk_smul_rep T Q
    rw [mem_planeCurveTangentLine_iff, mem_planeCurveTangentLine_iff,
      sum_eval_pderiv_linearSubst, ha, hb]
    have hsum : (∑ i : Fin 3,
        eval (a • ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ x.rep)) (pderiv i F) *
          (b • ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ Q.rep)) i) =
        (a ^ (d - 1) * b) * ∑ i : Fin 3,
          eval ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ x.rep) (pderiv i F) *
            ((T : Matrix (Fin 3) (Fin 3) k) *ᵥ Q.rep) i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_pderiv_smul_of_isHomogeneous hF a ha0 _ i, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ ha0) hb0)]
  refine ⟨fun ⟨Q', hQ'⟩ ↦ ⟨Matrix.ProjGenLinGroup.mk T • Q', fun y hy hgrad ↦ ?_⟩,
    fun ⟨Q, hQ⟩ ↦ ⟨(Matrix.ProjGenLinGroup.mk T)⁻¹ • Q, fun x hx hgrad ↦ ?_⟩⟩
  · let x := (Matrix.ProjGenLinGroup.mk T)⁻¹ • y
    have hxy : Matrix.ProjGenLinGroup.mk T • x = y := smul_inv_smul _ y
    rw [← hxy]; exact (htan x Q').mp (hQ' x (by rw [← hpre, Set.mem_preimage, hxy]; exact hy)
      ((exists_pderiv_linearSubst_ne_zero_iff hF T x).mpr (by rwa [hxy])))
  · rw [htan, smul_inv_smul]; exact hQ _ (by rw [← hpre] at hx; exact hx)
      ((exists_pderiv_linearSubst_ne_zero_iff hF T x).mp hgrad)

/-- Every projective tangent line to `X_1 : x_0^{q+1} + x_1^q x_2 = 0` passes through
`[0 : 1 : 0]` when `p ∣ q` in characteristic `p` (`Thesis.tex:680`). -/
theorem basePoint_one_mem_planeCurveTangentLine_two_one {k : Type*} [Field k] (p : ℕ)
    [CharP k p] {q : ℕ} (hpq : p ∣ q) (x : ℙ k (Fin 3 → k)) :
    Projectivization.mk k ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)) ∈
      planeCurveTangentLine (hermitianPoly q (normalFormMatrix k 2 1)) x := by
  obtain ⟨c, hc⟩ := rep_mk_eq_smul k (v := ![(0 : k), 1, 0])
    (fun h ↦ one_ne_zero (congrFun h 1))
  rw [mem_planeCurveTangentLine_iff, hc, Fin.sum_univ_three]
  have h1 : eval x.rep (pderiv 1 (hermitianPoly q (normalFormMatrix k 2 1))) = 0 := by
    rw [eval_pderiv_hermitianPoly hpq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, normalFormMatrix_apply]
  simp [h1]

/-- `X_1` (`normalFormMatrix k 2 1`) is a strange plane curve (`Thesis.tex:680`). -/
theorem isStrangePlaneCurve_normalFormMatrix_two_one {k : Type*} [Field k] (p : ℕ) [CharP k p]
    {q : ℕ} (hpq : p ∣ q) :
    IsStrangePlaneCurve (hermitianPoly q (normalFormMatrix k 2 1)) :=
  ⟨Projectivization.mk k ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)),
    fun x _ _ ↦ basePoint_one_mem_planeCurveTangentLine_two_one p hpq x⟩

/-- The smooth Fermat curve `X_I` (`hermitianPoly (p ^ e) 1`) is NOT strange (`0 < e`). -/
theorem not_isStrangePlaneCurve_fermat {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    ¬ IsStrangePlaneCurve (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) := by
  let q := p ^ e; have hpq : p ∣ q := dvd_pow_self p he.ne'
  have hq : 1 < q := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  obtain ⟨S, hS_card, hS_roots, -⟩ :=
    exists_finset_hermitianPoly_normalFormMatrix_two_two (k := k) p he
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hne⟩ := Finset.one_lt_card.mp (by rw [hS_card]; omega)
  have hroot₁ : ζ₁ ^ (q + 1) = -1 := hS_roots ζ₁ hζ₁
  have hroot₂ : ζ₂ ^ (q + 1) = -1 := hS_roots ζ₂ hζ₂
  have hζ₁0 : ζ₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.succ_ne_zero q)] at hroot₁
    exact one_ne_zero (neg_eq_zero.mp hroot₁.symm)
  have hpow_ne : ζ₁ ^ q ≠ ζ₂ ^ q := fun heq ↦ by
    have hmul : ζ₁ * ζ₁ ^ q = ζ₂ * ζ₂ ^ q := by rw [← pow_succ', ← pow_succ', hroot₁, hroot₂]
    rw [← heq] at hmul; exact hne (mul_right_cancel₀ (pow_ne_zero q hζ₁0) hmul)
  rintro ⟨Q, hQ⟩
  let fI := hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k)
  have hfI_hom : fI.IsHomogeneous (q + 1) := isHomogeneous_hermitianPoly q 1
  have hmem_tan (v : Fin 3 → k) (hv : v ≠ 0) (hv0 : ∑ i : Fin 3, v i ^ (q + 1) = 0)
      (hvpd : v 0 ^ q ≠ 0) : ∑ i : Fin 3, v i ^ q * Q.rep i = 0 := by
    let x : ℙ k (Fin 3 → k) := Projectivization.mk k v hv
    have hx_mem : x ∈ fI.hypersurfaceLocus := by
      rw [mk_mem_hypersurfaceLocus_iff hfI_hom, eval_hermitianPoly]
      simpa [Matrix.one_apply, pow_succ'] using hv0
    have hx_grad : ∃ i : Fin 3, eval x.rep (pderiv i fI) ≠ 0 := by
      obtain ⟨c, hc⟩ := rep_mk_eq_smul k hv; refine ⟨0, ?_⟩
      rw [hc, eval_pderiv_smul_of_isHomogeneous hfI_hom c.1 c.ne_zero v 0]
      dsimp only [fI]; rw [eval_pderiv_hermitianPoly hpq 1 0 v, Nat.add_sub_cancel]
      simpa using mul_ne_zero (pow_ne_zero q c.ne_zero) hvpd
    have htan := hQ x hx_mem hx_grad
    rw [← Q.mk_rep, mk_mem_planeCurveTangentLine_mk_iff hfI_hom hv Q.rep_ne_zero] at htan
    dsimp only [fI] at htan; simpa [eval_pderiv_hermitianPoly hpq] using htan
  have ht1 : Q.rep 0 + ζ₁ ^ q * Q.rep 1 = 0 := by
    simpa [Fin.sum_univ_three, zero_pow (Nat.zero_lt_of_lt hq).ne'] using
      hmem_tan ![1, ζ₁, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0))
        (by simp [Fin.sum_univ_three, hroot₁, zero_pow (Nat.succ_ne_zero q)]) (by simp)
  have ht2 : Q.rep 0 + ζ₂ ^ q * Q.rep 1 = 0 := by
    simpa [Fin.sum_univ_three, zero_pow (Nat.zero_lt_of_lt hq).ne'] using
      hmem_tan ![1, ζ₂, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0))
        (by simp [Fin.sum_univ_three, hroot₂, zero_pow (Nat.succ_ne_zero q)]) (by simp)
  have ht3 : Q.rep 0 + ζ₁ ^ q * Q.rep 2 = 0 := by
    simpa [Fin.sum_univ_three, zero_pow (Nat.zero_lt_of_lt hq).ne'] using
      hmem_tan ![1, 0, ζ₁] (fun h0 ↦ one_ne_zero (congrFun h0 0))
        (by simp [Fin.sum_univ_three, hroot₁, zero_pow (Nat.succ_ne_zero q)]) (by simp)
  have hQ1 : Q.rep 1 = 0 := (mul_eq_zero.mp
    (by linear_combination ht1 - ht2 : (ζ₁ ^ q - ζ₂ ^ q) * Q.rep 1 = 0)).resolve_left
    (sub_ne_zero.mpr hpow_ne)
  have hQ0 : Q.rep 0 = 0 := by simpa [hQ1] using ht1
  have hQ2 : Q.rep 2 = 0 := by
    rw [hQ0, zero_add, mul_eq_zero] at ht3; exact ht3.resolve_left (pow_ne_zero q hζ₁0)
  exact Q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> simp [hQ0, hQ1, hQ2])

/-- A plane curve form `F` is *nonreflexive* in characteristic `p` if every partial derivative
`∂F/∂x_i` is a `p`-th power (`Thesis.tex:680`). -/
def IsNonreflexivePlaneCurveForm {k : Type*} [CommSemiring k] (p : ℕ)
    (F : MvPolynomial (Fin 3) k) : Prop :=
  ∀ i : Fin 3, ∃ g : MvPolynomial (Fin 3) k, pderiv i F = g ^ p

/-- Definitional unfolding of `IsNonreflexivePlaneCurveForm`. -/
theorem isNonreflexivePlaneCurveForm_def {k : Type*} [CommSemiring k] (p : ℕ)
    (F : MvPolynomial (Fin 3) k) :
    IsNonreflexivePlaneCurveForm p F =
      (∀ i : Fin 3, ∃ g : MvPolynomial (Fin 3) k, pderiv i F = g ^ p) := by rfl

/-- Characterization of `IsNonreflexivePlaneCurveForm`. -/
@[simp, grind =]
theorem isNonreflexivePlaneCurveForm_iff {k : Type*} [CommSemiring k] (p : ℕ)
    (F : MvPolynomial (Fin 3) k) :
    IsNonreflexivePlaneCurveForm p F ↔
      ∀ i : Fin 3, ∃ g : MvPolynomial (Fin 3) k, pderiv i F = g ^ p := Iff.rfl

/-- All second partial derivatives of a nonreflexive plane curve form vanish identically in
characteristic `p`. -/
theorem pderiv_pderiv_eq_zero_of_isNonreflexivePlaneCurveForm {k : Type*} [CommRing k] (p : ℕ)
    [CharP k p] {F : MvPolynomial (Fin 3) k} (hF : IsNonreflexivePlaneCurveForm p F)
    (i j : Fin 3) : pderiv j (pderiv i F) = 0 := by
  obtain ⟨g, hg⟩ := hF i
  have hp0 : (p : MvPolynomial (Fin 3) k) = 0 :=
    (CharP.cast_eq_zero_iff (MvPolynomial (Fin 3) k) p p).mpr dvd_rfl
  rw [hg, pderiv_pow, hp0, zero_mul, zero_mul]

/-- `X_1` (`normalFormMatrix k 2 1`) is nonreflexive when `q = p ^ e` (`0 < e`) in
characteristic `p` (`Thesis.tex:680`). -/
theorem isNonreflexivePlaneCurveForm_normalFormMatrix_two_one {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    IsNonreflexivePlaneCurveForm p (hermitianPoly (p ^ e) (normalFormMatrix k 2 1)) := by
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  intro i; rw [pderiv_hermitianPoly hpq]; fin_cases i
  · exact ⟨X 0 ^ (p ^ (e - 1)), by
      rw [Fin.sum_univ_three]; simp only [Fin.isValue, normalFormMatrix_apply]
      norm_num [← pow_mul, ← hpe]⟩
  · exact ⟨0, by
      rw [zero_pow (Fact.out : p.Prime).ne_zero, Fin.sum_univ_three]
      simp only [Fin.isValue, normalFormMatrix_apply]; norm_num⟩
  · exact ⟨X 1 ^ (p ^ (e - 1)), by
      rw [Fin.sum_univ_three]; simp only [Fin.isValue, normalFormMatrix_apply]
      norm_num [← pow_mul, ← hpe]⟩

/-- Away from `P_0 = [0 : 0 : 1]`, the projective gradient (Gauss map) of `X_1` equals
`[x₀^q : 0 : x₁^q]` and lies on the dual line `{u | u.rep 1 = 0}` (`Thesis.tex:680`). -/
theorem gaussPoint_normalFormMatrix_two_one_mem_dualLine {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {x : ℙ k (Fin 3 → k)}
    (hx0 : x ≠ basePoint k 2) :
    let grad : Fin 3 → k := fun i ↦
      eval x.rep (pderiv i (hermitianPoly (p ^ e) (normalFormMatrix k 2 1)))
    ∃ hgrad : grad ≠ 0,
      grad = ![x.rep 0 ^ (p ^ e), 0, x.rep 1 ^ (p ^ e)] ∧
      (Projectivization.mk k grad hgrad).rep 1 = 0 := by
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hgrad_ne : ∃ i : Fin 3,
      eval x.rep (pderiv i (hermitianPoly (p ^ e) (normalFormMatrix k 2 1))) ≠ 0 := by
    by_contra! hall
    exact hx0 (x.mk_rep ▸
      (pderiv_hermitianPoly_normalFormMatrix_eq_zero_iff p he (by omega : 1 ≤ 2) x.rep_ne_zero).mp
        hall)
  have hgrad_eq : (fun i : Fin 3 ↦
      eval x.rep (pderiv i (hermitianPoly (p ^ e) (normalFormMatrix k 2 1)))) =
      ![x.rep 0 ^ (p ^ e), 0, x.rep 1 ^ (p ^ e)] := by
    ext i; rw [eval_pderiv_hermitianPoly hpq]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, normalFormMatrix_apply]
  have hne : (fun i : Fin 3 ↦
      eval x.rep (pderiv i (hermitianPoly (p ^ e) (normalFormMatrix k 2 1)))) ≠ 0 :=
    Function.ne_iff.mpr hgrad_ne
  refine ⟨hne, hgrad_eq, ?_⟩
  obtain ⟨c, hc⟩ := rep_mk_eq_smul k hne
  have h1 : eval x.rep (pderiv 1 (hermitianPoly (p ^ e) (normalFormMatrix k 2 1))) = 0 :=
    congrFun hgrad_eq 1
  simp [hc, h1]

/-- Every point of `X_1 \ {P_0}` is a `Projectivization.IsSmoothPoint` over an algebraically
closed field of characteristic `p`. -/
theorem isSmoothPoint_normalFormMatrix_two_one {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {x : ℙ k (Fin 3 → k)}
    (hx : x ∈ hermitianLocus (p ^ e) (normalFormMatrix k 2 1)) (hx0 : x ≠ basePoint k 2) :
    Projectivization.IsSmoothPoint (hermitianLocus (p ^ e) (normalFormMatrix k 2 1)) x := by
  have hq : 0 < p ^ e := Nat.pow_pos (Fact.out : p.Prime).pos
  obtain ⟨hgrad, -⟩ := gaussPoint_normalFormMatrix_two_one_mem_dualLine p he hx0
  rw [hermitianLocus_def] at hx ⊢
  exact (isSmoothPoint_hypersurfaceLocus_of_exists_pderiv_ne_zero (by omega : 1 ≤ p ^ e + 1)
    (isHomogeneous_hermitianPoly (p ^ e) _)
    (irreducible_hermitianPoly_normalFormMatrix hq (by omega) (by omega) (by decide))
    hx (Function.ne_iff.mp hgrad)).1

end TangentLinesStrangenessNonreflexivity

section ParameterSpaceAndClosure

/-- Ordered triples `J = (j_0, j_1, j_2) ∈ ℕ³` with `j_0 + j_1 + j_2 = q + 1`, indexing the
homogeneous coordinates of the degree-`q + 1` plane curve space `𝒫` (`Thesis.tex:686`). -/
@[ext]
structure PlaneCurveMonomial (q : ℕ) : Type where
  /-- Exponent triple `(j_0, j_1, j_2) ∈ ℕ³`. -/
  val : Fin 3 → ℕ
  /-- Total degree `j_0 + j_1 + j_2 = q + 1`. -/
  property : val 0 + val 1 + val 2 = q + 1
  deriving DecidableEq

/-- Explicit bijection between `PlaneCurveMonomial q` and
`Σ a : Fin (q + 2), Fin (q + 2 - a.1)`. -/
def planeCurveMonomialEquivSigma (q : ℕ) :
    PlaneCurveMonomial q ≃ Σ a : Fin (q + 2), Fin (q + 2 - a.1) where
  toFun J :=
    ⟨⟨J.val 0, by have := J.property; omega⟩, ⟨J.val 1, by dsimp; have := J.property; omega⟩⟩
  invFun x := ⟨![x.1.1, x.2.1, q + 1 - x.1.1 - x.2.1], by
    have h1 := x.1.isLt; have h2 := x.2.isLt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩
  left_inv J := by ext i; have := J.property; fin_cases i <;> simp; omega
  right_inv x := by rcases x with ⟨a, b⟩; rfl

/-- Definitional unfolding of `planeCurveMonomialEquivSigma`. -/
theorem planeCurveMonomialEquivSigma_def (q : ℕ) :
    (planeCurveMonomialEquivSigma q :
      PlaneCurveMonomial q → Σ a : Fin (q + 2), Fin (q + 2 - a.1)) = fun J ↦
      ⟨⟨J.val 0, by have := J.property; omega⟩, ⟨J.val 1, by dsimp; have := J.property; omega⟩⟩ :=
  by rfl

/-- Evaluation of `planeCurveMonomialEquivSigma`. -/
@[simp]
theorem planeCurveMonomialEquivSigma_apply (q : ℕ) (J : PlaneCurveMonomial q) :
    planeCurveMonomialEquivSigma q J =
      ⟨⟨J.val 0, by have := J.property; omega⟩, ⟨J.val 1, by dsimp; have := J.property; omega⟩⟩ :=
  by rfl

/-- `Fintype` instance on `PlaneCurveMonomial q`. -/
instance instFintypePlaneCurveMonomial (q : ℕ) : Fintype (PlaneCurveMonomial q) :=
  Fintype.ofEquiv _ (planeCurveMonomialEquivSigma q).symm

private lemma sum_range_sub_eq_choose (n : ℕ) :
    ∑ i ∈ Finset.range n, (n - i) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]; simp only [Nat.succ_sub_succ_eq_sub, ih]
    rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

/-- Number of degree-`(q + 1)` monomials in `3` variables: `Fintype.card (PlaneCurveMonomial q) =
(q + 3).choose 2` (so projective space `𝒫 = ℙ(PlaneCurveMonomial q → k)` has projective
dimension `binom(q + 3, 2) - 1`). -/
theorem card_planeCurveMonomial (q : ℕ) :
    Fintype.card (PlaneCurveMonomial q) = (q + 3).choose 2 := by
  rw [Fintype.card_congr (planeCurveMonomialEquivSigma q), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun i ↦ q + 2 - i]
  exact sum_range_sub_eq_choose (q + 2)

/-- Exponent `Finsupp` `Fin 3 →₀ ℕ` associated to `J : PlaneCurveMonomial q`. -/
noncomputable def planeCurveMonomialExp {q : ℕ} (J : PlaneCurveMonomial q) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm J.val

/-- Definitional unfolding of `planeCurveMonomialExp`. -/
theorem planeCurveMonomialExp_def {q : ℕ} (J : PlaneCurveMonomial q) :
    planeCurveMonomialExp J = Finsupp.equivFunOnFinite.symm J.val := by rfl

/-- Coordinate evaluation of `planeCurveMonomialExp`. -/
@[simp, grind =]
theorem planeCurveMonomialExp_apply {q : ℕ} (J : PlaneCurveMonomial q) (i : Fin 3) :
    planeCurveMonomialExp J i = J.val i := by rfl

/-- `planeCurveMonomialExp` is injective. -/
theorem planeCurveMonomialExp_injective {q : ℕ} :
    Function.Injective (planeCurveMonomialExp (q := q)) := fun _ _ h ↦
  PlaneCurveMonomial.ext <| funext fun i ↦ by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) h

/-- Degree of `planeCurveMonomialExp J` is `q + 1`. -/
@[simp]
theorem degree_planeCurveMonomialExp {q : ℕ} (J : PlaneCurveMonomial q) :
    (planeCurveMonomialExp J).degree = q + 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; simpa using J.property

/-- Linear parameterization `planeCurveForm q : (PlaneCurveMonomial q → k) →ₗ[k]
MvPolynomial (Fin 3) k` sending coordinate vector `(ξ_J)` to `∑ J, ξ_J x^J` (`Thesis.tex:686`). -/
noncomputable def planeCurveForm {k : Type*} [CommSemiring k] (q : ℕ) :
    (PlaneCurveMonomial q → k) →ₗ[k] MvPolynomial (Fin 3) k where
  toFun ξ := ∑ J : PlaneCurveMonomial q, MvPolynomial.monomial (planeCurveMonomialExp J) (ξ J)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_monomial, Finset.smul_sum, RingHom.id_apply]

/-- Definitional unfolding of `planeCurveForm`. -/
theorem planeCurveForm_def (k : Type*) [CommSemiring k] (q : ℕ) :
    (planeCurveForm (k := k) q : (PlaneCurveMonomial q → k) → MvPolynomial (Fin 3) k) =
      fun ξ ↦ ∑ J : PlaneCurveMonomial q,
        MvPolynomial.monomial (planeCurveMonomialExp J) (ξ J) := by rfl

/-- Evaluation of `planeCurveForm`. -/
@[simp, grind =]
theorem planeCurveForm_apply {k : Type*} [CommSemiring k] (q : ℕ)
    (ξ : PlaneCurveMonomial q → k) :
    planeCurveForm q ξ =
      ∑ J : PlaneCurveMonomial q, MvPolynomial.monomial (planeCurveMonomialExp J) (ξ J) := by rfl

/-- Coefficient of `planeCurveMonomialExp J` in `planeCurveForm q ξ` is `ξ J`. -/
theorem coeff_planeCurveForm {k : Type*} [CommSemiring k] (q : ℕ) (ξ : PlaneCurveMonomial q → k)
    (J : PlaneCurveMonomial q) :
    (planeCurveForm q ξ).coeff (planeCurveMonomialExp J) = ξ J := by
  rw [planeCurveForm_apply, coeff_sum, Finset.sum_eq_single J]
  · simp
  · intro J' _ hJ'; rw [coeff_monomial, ite_eq_right_iff]
    exact fun heq ↦ (hJ' (planeCurveMonomialExp_injective heq)).elim
  · exact fun hJ ↦ (hJ (Finset.mem_univ J)).elim

/-- `planeCurveForm q` is injective. -/
theorem planeCurveForm_injective {k : Type*} [CommSemiring k] (q : ℕ) :
    Function.Injective (planeCurveForm (k := k) q) := fun _ _ h ↦ funext fun J ↦ by
  have hc := congrArg (fun f : MvPolynomial (Fin 3) k ↦ f.coeff (planeCurveMonomialExp J)) h
  rwa [coeff_planeCurveForm, coeff_planeCurveForm] at hc

/-- Every `planeCurveForm q ξ` is homogeneous of degree `q + 1`. -/
theorem isHomogeneous_planeCurveForm {k : Type*} [CommSemiring k] (q : ℕ)
    (ξ : PlaneCurveMonomial q → k) : (planeCurveForm q ξ).IsHomogeneous (q + 1) := by
  rw [planeCurveForm_apply]
  exact IsHomogeneous.sum _ _ _ fun J _ ↦
    isHomogeneous_monomial (ξ J) (degree_planeCurveMonomialExp J)

/-- Every homogeneous polynomial of degree `q + 1` lies in the range of `planeCurveForm q`. -/
theorem exists_planeCurveForm_of_isHomogeneous {k : Type*} [CommSemiring k] {q : ℕ}
    {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous (q + 1)) :
    ∃ ξ : PlaneCurveMonomial q → k, planeCurveForm q ξ = f := by
  refine ⟨fun J ↦ f.coeff (planeCurveMonomialExp J), ?_⟩
  ext m; by_cases hm : m.degree = q + 1
  · let J : PlaneCurveMonomial q := ⟨fun i ↦ m i, by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm; exact hm⟩
    have hm_eq : planeCurveMonomialExp J = m := by ext i; rfl
    rw [← hm_eq, coeff_planeCurveForm]
  · rw [planeCurveForm_apply, coeff_sum]
    have h1 : f.coeff m = 0 := by
      by_contra h0; apply hm
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hf h0
    rw [h1]
    refine Finset.sum_eq_zero fun J _ ↦ by
      rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun heq ↦
        (hm (by rw [← heq, degree_planeCurveMonomialExp])).elim

/-- The triple `J ∈ PlaneCurveMonomial q` corresponding to the Hermitian term `x_{p.1} x_{p.2}^q`
for `p : Fin 3 × Fin 3`. -/
def hermitianPlaneTriple (q : ℕ) (p : Fin 3 × Fin 3) : PlaneCurveMonomial q :=
  ⟨fun r ↦ (if r = p.1 then 1 else 0) + (if r = p.2 then q else 0), by
    rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp <;> omega⟩

/-- Definitional unfolding of `hermitianPlaneTriple`. -/
theorem hermitianPlaneTriple_def (q : ℕ) (p : Fin 3 × Fin 3) :
    (hermitianPlaneTriple q p).val =
      fun r ↦ (if r = p.1 then 1 else 0) + (if r = p.2 then q else 0) := by rfl

/-- Coordinate formula for `hermitianPlaneTriple`. -/
@[simp, grind =]
theorem hermitianPlaneTriple_apply (q : ℕ) (p : Fin 3 × Fin 3) (r : Fin 3) :
    (hermitianPlaneTriple q p).val r =
      (if r = p.1 then 1 else 0) + (if r = p.2 then q else 0) := by rfl

private lemma planeCurveMonomialExp_hermitianPlaneTriple (q : ℕ) (p : Fin 3 × Fin 3) :
    planeCurveMonomialExp (hermitianPlaneTriple q p) =
      Finsupp.single p.1 1 + Finsupp.single p.2 q := by
  ext r; simp [Finsupp.single_apply, eq_comm]

/-- When `1 < q`, the 9 Hermitian monomial triples `hermitianPlaneTriple q p` are distinct. -/
theorem hermitianPlaneTriple_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (hermitianPlaneTriple q) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hexp := congrArg planeCurveMonomialExp h
  rw [planeCurveMonomialExp_hermitianPlaneTriple,
    planeCurveMonomialExp_hermitianPlaneTriple] at hexp
  have hb : b₁ = b₂ := by
    by_contra hne
    have hbc := congrArg (fun f : Fin 3 →₀ ℕ ↦ f b₁) hexp
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte,
      Ne.symm hne] at hbc
    split_ifs at hbc <;> omega
  subst hb
  exact Prod.ext (Finsupp.single_left_injective Nat.one_ne_zero (add_right_cancel hexp)) rfl

/-- The `Finset` of at most `9` Hermitian triples `{(q+1,0,0), (0,q+1,0), (0,0,q+1),
(q,1,0), (q,0,1), (1,q,0), (0,q,1), (1,0,q), (0,1,q)}` (`Thesis.tex:686`). -/
def hermitianPlaneExps (q : ℕ) : Finset (PlaneCurveMonomial q) :=
  Finset.univ.image (hermitianPlaneTriple q)

/-- Definitional unfolding of `hermitianPlaneExps`. -/
theorem hermitianPlaneExps_def (q : ℕ) :
    hermitianPlaneExps q = Finset.univ.image (hermitianPlaneTriple q) := by rfl

/-- Membership characterization for `hermitianPlaneExps`. -/
@[simp]
theorem mem_hermitianPlaneExps_iff (q : ℕ) (J : PlaneCurveMonomial q) :
    J ∈ hermitianPlaneExps q ↔ ∃ p : Fin 3 × Fin 3, hermitianPlaneTriple q p = J := by
  simp [hermitianPlaneExps_def]

/-- Explicit 9-triple characterization of `hermitianPlaneExps q` (`Thesis.tex:686`). -/
theorem mem_hermitianPlaneExps_iff_val (q : ℕ) (J : PlaneCurveMonomial q) :
    J ∈ hermitianPlaneExps q ↔
      J.val = ![q + 1, 0, 0] ∨ J.val = ![0, q + 1, 0] ∨ J.val = ![0, 0, q + 1] ∨
      J.val = ![q, 1, 0] ∨ J.val = ![q, 0, 1] ∨ J.val = ![1, q, 0] ∨
      J.val = ![0, q, 1] ∨ J.val = ![1, 0, q] ∨ J.val = ![0, 1, q] := by
  have hval (i j : Fin 3) (v : Fin 3 → ℕ)
      (hv : ∀ r : Fin 3, (hermitianPlaneTriple q (i, j)).val r = v r) :
      (hermitianPlaneTriple q (i, j)).val = v := funext hv
  have h00 := hval 0 0 ![q + 1, 0, 0] fun r ↦ by fin_cases r <;> simp [add_comm]
  have h11 := hval 1 1 ![0, q + 1, 0] fun r ↦ by fin_cases r <;> simp [add_comm]
  have h22 := hval 2 2 ![0, 0, q + 1] fun r ↦ by fin_cases r <;> simp [add_comm]
  have h10 := hval 1 0 ![q, 1, 0] fun r ↦ by fin_cases r <;> simp
  have h20 := hval 2 0 ![q, 0, 1] fun r ↦ by fin_cases r <;> simp
  have h01 := hval 0 1 ![1, q, 0] fun r ↦ by fin_cases r <;> simp
  have h21 := hval 2 1 ![0, q, 1] fun r ↦ by fin_cases r <;> simp
  have h02 := hval 0 2 ![1, 0, q] fun r ↦ by fin_cases r <;> simp
  have h12 := hval 1 2 ![0, 1, q] fun r ↦ by fin_cases r <;> simp
  rw [mem_hermitianPlaneExps_iff]; constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h20, h01, h21, h02, h12]
  · have mk_eq {p : Fin 3 × Fin 3} {v : Fin 3 → ℕ}
        (h1 : (hermitianPlaneTriple q p).val = v) (h2 : J.val = v) :
        hermitianPlaneTriple q p = J := PlaneCurveMonomial.ext (h1.trans h2.symm)
    rintro (h | h | h | h | h | h | h | h | h)
    exacts [⟨(0, 0), mk_eq h00 h⟩, ⟨(1, 1), mk_eq h11 h⟩, ⟨(2, 2), mk_eq h22 h⟩,
      ⟨(1, 0), mk_eq h10 h⟩, ⟨(2, 0), mk_eq h20 h⟩, ⟨(0, 1), mk_eq h01 h⟩,
      ⟨(2, 1), mk_eq h21 h⟩, ⟨(0, 2), mk_eq h02 h⟩, ⟨(1, 2), mk_eq h12 h⟩]

/-- Cardinality of `hermitianPlaneExps q` is `9` when `1 < q`. -/
theorem card_hermitianPlaneExps {q : ℕ} (hq : 1 < q) : (hermitianPlaneExps q).card = 9 := by
  rw [hermitianPlaneExps_def,
    Finset.card_image_of_injective _ (hermitianPlaneTriple_injective hq),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Linear embedding `hermitianPlaneMap q : ((Fin 3 × Fin 3) → k) →ₗ[k]
(PlaneCurveMonomial q → k)` sending a `3 × 3` matrix `A` to the monomial coordinates of
`hermitianPoly q A` (`Thesis.tex:686`). -/
def hermitianPlaneMap {k : Type*} [CommSemiring k] (q : ℕ) :
    ((Fin 3 × Fin 3) → k) →ₗ[k] (PlaneCurveMonomial q → k) where
  toFun A J := ∑ p : Fin 3 × Fin 3, if hermitianPlaneTriple q p = J then A p else 0
  map_add' A B := funext fun J ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c A := funext fun J ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

/-- Definitional unfolding of `hermitianPlaneMap`. -/
theorem hermitianPlaneMap_def (k : Type*) [CommSemiring k] (q : ℕ) :
    (hermitianPlaneMap (k := k) q : ((Fin 3 × Fin 3) → k) → (PlaneCurveMonomial q → k)) =
      fun A J ↦ ∑ p : Fin 3 × Fin 3, if hermitianPlaneTriple q p = J then A p else 0 := by rfl

/-- Coordinate formula for `hermitianPlaneMap`. -/
@[simp, grind =]
theorem hermitianPlaneMap_apply {k : Type*} [CommSemiring k] (q : ℕ)
    (A : (Fin 3 × Fin 3) → k) (J : PlaneCurveMonomial q) :
    hermitianPlaneMap q A J =
      ∑ p : Fin 3 × Fin 3, if hermitianPlaneTriple q p = J then A p else 0 := by rfl

/-- Coordinate formula: `planeCurveForm q (hermitianPlaneMap q A) = hermitianPoly q A`. -/
theorem planeCurveForm_hermitianPlaneMap {k : Type*} [CommSemiring k] (q : ℕ)
    (A : (Fin 3 × Fin 3) → k) :
    planeCurveForm q (hermitianPlaneMap q A) =
      hermitianPoly q (Matrix.of fun i j ↦ A (i, j)) := by
  rw [planeCurveForm_apply]
  have hsum : (∑ J : PlaneCurveMonomial q,
      monomial (planeCurveMonomialExp J) (hermitianPlaneMap q A J)) =
      ∑ J : PlaneCurveMonomial q, ∑ p : Fin 3 × Fin 3,
        if hermitianPlaneTriple q p = J then monomial (planeCurveMonomialExp J) (A p) else 0 :=
    Finset.sum_congr rfl fun J _ ↦ by
      rw [hermitianPlaneMap_apply, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [hsum, Finset.sum_comm]
  have hp_eq (p : Fin 3 × Fin 3) :
      (∑ J : PlaneCurveMonomial q, if hermitianPlaneTriple q p = J then
        monomial (planeCurveMonomialExp J) (A p) else 0) = C (A p) * X p.1 * X p.2 ^ q := by
    rw [Finset.sum_eq_single (hermitianPlaneTriple q p)
      (fun J _ hJp ↦ ite_eq_right_iff.mpr fun h ↦ (hJp h.symm).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), planeCurveMonomialExp_hermitianPlaneTriple,
      show (X p.1 : MvPolynomial (Fin 3) k) = monomial (Finsupp.single p.1 1) 1 by
        rw [← pow_one (X p.1), X_pow_eq_monomial],
      mul_assoc, X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  simp_rw [hp_eq]; rw [hermitianPoly_def, Fintype.sum_prod_type]; rfl

/-- `hermitianPlaneMap q` is injective when `1 < q`. -/
theorem hermitianPlaneMap_injective {k : Type*} [CommSemiring k] {q : ℕ} (hq : 1 < q) :
    Function.Injective (hermitianPlaneMap (k := k) q) := fun A B hAB ↦ by
  have hpoly : hermitianPoly q (Matrix.of fun i j ↦ A (i, j)) =
      hermitianPoly q (Matrix.of fun i j ↦ B (i, j)) := by
    rw [← planeCurveForm_hermitianPlaneMap, hAB, planeCurveForm_hermitianPlaneMap]
  exact funext fun ⟨i, j⟩ ↦ congrFun (congrFun (hermitianPoly_injective hq hpoly) i) j

/-- Characterization of the range of `hermitianPlaneMap q` as the subspace `{ξ | ∀ J ∉
hermitianPlaneExps q, ξ J = 0}` (`Thesis.tex:686`). -/
theorem mem_range_hermitianPlaneMap_iff {k : Type*} [CommSemiring k] (q : ℕ)
    (ξ : PlaneCurveMonomial q → k) :
    ξ ∈ LinearMap.range (hermitianPlaneMap (k := k) q) ↔
      ∀ J ∉ hermitianPlaneExps q, ξ J = 0 := by
  classical
  refine ⟨?_, fun hξ ↦ ?_⟩
  · rintro ⟨A, rfl⟩ J hJ; rw [hermitianPlaneMap_apply]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦
      (hJ ((mem_hermitianPlaneExps_iff q J).mpr ⟨p, hp⟩)).elim
  · let pick (J : PlaneCurveMonomial q) : Fin 3 × Fin 3 :=
      if h : J ∈ hermitianPlaneExps q then
        ((mem_hermitianPlaneExps_iff q J).mp h).choose else (0, 0)
    have hpick {J} (hJ : J ∈ hermitianPlaneExps q) : hermitianPlaneTriple q (pick J) = J := by
      simp only [pick, hJ, ↓reduceDIte]
      exact ((mem_hermitianPlaneExps_iff q J).mp hJ).choose_spec
    refine ⟨fun p ↦ if pick (hermitianPlaneTriple q p) = p then
        ξ (hermitianPlaneTriple q p) else 0, funext fun J ↦ ?_⟩
    rw [hermitianPlaneMap_apply]
    by_cases hJ : J ∈ hermitianPlaneExps q
    · rw [Finset.sum_eq_single (pick J) (fun p _ hpp₀ ↦ by split_ifs with hp <;> simp_all)
        (fun hm ↦ (hm (Finset.mem_univ (pick J))).elim)]
      simp [hpick hJ]
    · rw [hξ J hJ]
      exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦
        (hJ ((mem_hermitianPlaneExps_iff q J).mpr ⟨p, hp⟩)).elim

/-- The linear subspace `ℋ ⊆ 𝒫` of Hermitian curves of degree `q + 1`, defined by
`ξ_J = 0` for `J ∉ hermitianPlaneExps q` (`Thesis.tex:686`). -/
def planeCurveHermitianSubspace (k : Type*) [Field k] (q : ℕ) :
    Set (ℙ k (PlaneCurveMonomial q → k)) :=
  { P | P.rep ∈ LinearMap.range (hermitianPlaneMap (k := k) q) }

/-- Definitional unfolding of `planeCurveHermitianSubspace`. -/
theorem planeCurveHermitianSubspace_def (k : Type*) [Field k] (q : ℕ) :
    planeCurveHermitianSubspace k q =
      { P | P.rep ∈ LinearMap.range (hermitianPlaneMap (k := k) q) } := by rfl

/-- Membership characterization for `planeCurveHermitianSubspace`. -/
@[simp, grind =]
theorem mem_planeCurveHermitianSubspace_iff {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveHermitianSubspace k q ↔
      P.rep ∈ LinearMap.range (hermitianPlaneMap (k := k) q) := Iff.rfl

/-- Coordinate characterization of `planeCurveHermitianSubspace`: `ξ_J = 0` for all non-Hermitian
exponent triples `J ∉ hermitianPlaneExps q` (`Thesis.tex:686`). -/
theorem mem_planeCurveHermitianSubspace_iff_forall {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveHermitianSubspace k q ↔ ∀ J ∉ hermitianPlaneExps q, P.rep J = 0 := by
  rw [mem_planeCurveHermitianSubspace_iff, mem_range_hermitianPlaneMap_iff]

/-- Homogeneous-coordinate membership for `planeCurveHermitianSubspace`. -/
theorem mk_mem_planeCurveHermitianSubspace_iff {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    Projectivization.mk k ξ hξ ∈ planeCurveHermitianSubspace k q ↔
      ξ ∈ LinearMap.range (hermitianPlaneMap (k := k) q) := by
  obtain ⟨c, hc⟩ := rep_mk_eq_smul k hξ
  rw [mem_planeCurveHermitianSubspace_iff, hc]
  exact ⟨fun h ↦ by simpa [inv_smul_smul₀ c.ne_zero] using
      (LinearMap.range (hermitianPlaneMap (k := k) q)).smul_mem c.1⁻¹ h,
    fun h ↦ (LinearMap.range (hermitianPlaneMap (k := k) q)).smul_mem c.1 h⟩

/-- `planeCurveHermitianSubspace k q` is the projective zero locus of the coordinates `X J` for
`J ∉ hermitianPlaneExps q`. -/
theorem planeCurveHermitianSubspace_eq_zeroLocus (k : Type*) [Field k] (q : ℕ) :
    planeCurveHermitianSubspace k q =
      Projectivization.zeroLocus
        (fun J : { J : PlaneCurveMonomial q // J ∉ hermitianPlaneExps q } ↦
          (MvPolynomial.X J.1 : MvPolynomial (PlaneCurveMonomial q) k)) := by
  ext P; rw [mem_planeCurveHermitianSubspace_iff_forall, Projectivization.mem_zeroLocus_iff]
  refine ⟨fun h J v hv ↦ ?_, fun h J hJ ↦ ?_⟩
  · rw [P.submodule_eq, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv; simp [h J.1 J.2]
  · simpa using h ⟨J, hJ⟩ P.rep (P.submodule_eq ▸ Submodule.mem_span_singleton_self P.rep)

/-- `ℋ = planeCurveHermitianSubspace k q` is closed in `Projectivization.projZariskiTopology`. -/
theorem isClosed_projZariski_planeCurveHermitianSubspace (k : Type*) [Field k] (q : ℕ) :
    @IsClosed (ℙ k (PlaneCurveMonomial q → k))
      (Projectivization.projZariskiTopology k (PlaneCurveMonomial q))
      (planeCurveHermitianSubspace k q) := by
  rw [planeCurveHermitianSubspace_eq_zeroLocus]
  exact Projectivization.isClosed_projZariski_zeroLocus _

private lemma planeCurveForm_rep_mk {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    ∃ u : kˣ, planeCurveForm q (Projectivization.mk k ξ hξ).rep =
      MvPolynomial.C u.1 * planeCurveForm q ξ := by
  obtain ⟨a, ha⟩ := rep_mk_eq_smul k hξ
  exact ⟨a, by rw [ha, map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]⟩

private lemma isUnit_mul_squarefree_iff {R : Type*} [CommMonoid R] {u a : R} (hu : IsUnit u) :
    Squarefree (u * a) ↔ Squarefree a := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨fun h ↦ h.of_mul_right, fun h d ⟨r, hr⟩ ↦ h d ⟨v⁻¹.1 * r, ?_⟩⟩
  simpa [mul_assoc, mul_left_comm] using congrArg (v⁻¹.1 * ·) hr

private noncomputable def linearSubstAlgEquiv {k : Type*} [Field k] (T : GL (Fin 3) k) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
  AlgEquiv.ofAlgHom (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k))
    (MvPolynomial.linearSubst ((T⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k))
    (AlgHom.ext fun f ↦ by simp [← MvPolynomial.linearSubst_mul_apply])
    (AlgHom.ext fun f ↦ by simp [← MvPolynomial.linearSubst_mul_apply])

/-- The locus `ℒ ⊆ 𝒫` of reduced irreducible projective plane curves of degree `q + 1`
(`Thesis.tex:686`). -/
def planeCurveIrredReducedSet (k : Type*) [Field k] (q : ℕ) :
    Set (ℙ k (PlaneCurveMonomial q → k)) :=
  { P | Irreducible (planeCurveForm q P.rep) ∧ Squarefree (planeCurveForm q P.rep) }

/-- Definitional unfolding of `planeCurveIrredReducedSet`. -/
theorem planeCurveIrredReducedSet_def (k : Type*) [Field k] (q : ℕ) :
    planeCurveIrredReducedSet k q =
      { P | Irreducible (planeCurveForm q P.rep) ∧ Squarefree (planeCurveForm q P.rep) } := by rfl

/-- Membership characterization for `planeCurveIrredReducedSet`. -/
@[simp, grind =]
theorem mem_planeCurveIrredReducedSet_iff {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveIrredReducedSet k q ↔
      Irreducible (planeCurveForm q P.rep) ∧ Squarefree (planeCurveForm q P.rep) := Iff.rfl

/-- Homogeneous-coordinate membership for `planeCurveIrredReducedSet`. -/
theorem mk_mem_planeCurveIrredReducedSet_iff {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    Projectivization.mk k ξ hξ ∈ planeCurveIrredReducedSet k q ↔
      Irreducible (planeCurveForm q ξ) ∧ Squarefree (planeCurveForm q ξ) := by
  obtain ⟨u, hform⟩ := planeCurveForm_rep_mk q hξ
  have hu : IsUnit (MvPolynomial.C u.1 : MvPolynomial (Fin 3) k) := u.isUnit.map MvPolynomial.C
  rw [mem_planeCurveIrredReducedSet_iff, hform, irreducible_isUnit_mul hu,
    isUnit_mul_squarefree_iff hu]

/-- The locus `ℒ_* ⊆ 𝒫` of plane curves projectively isomorphic to `X_I` (`Thesis.tex:686`). -/
def planeCurveFermatOrbit (k : Type*) [Field k] (q : ℕ) :
    Set (ℙ k (PlaneCurveMonomial q → k)) :=
  { P | ∃ (T : GL (Fin 3) k) (c : kˣ),
    MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q P.rep) =
      MvPolynomial.C c.1 * hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k) }

/-- Definitional unfolding of `planeCurveFermatOrbit`. -/
theorem planeCurveFermatOrbit_def (k : Type*) [Field k] (q : ℕ) :
    planeCurveFermatOrbit k q =
      { P | ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q P.rep) =
          MvPolynomial.C c.1 * hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k) } := by rfl

/-- Membership characterization for `planeCurveFermatOrbit`. -/
@[simp, grind =]
theorem mem_planeCurveFermatOrbit_iff {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveFermatOrbit k q ↔
      ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q P.rep) =
          MvPolynomial.C c.1 * hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k) := Iff.rfl

private lemma exists_linearSubst_symm {k : Type*} [Field k] {F G : MvPolynomial (Fin 3) k}
    (h : ∃ (T : GL (Fin 3) k) (c : kˣ),
      MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F = MvPolynomial.C c.1 * G) :
    ∃ (T : GL (Fin 3) k) (c : kˣ),
      MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) G = MvPolynomial.C c.1 * F := by
  obtain ⟨T, c, h⟩ := h; refine ⟨T⁻¹, c⁻¹, ?_⟩
  have h1 : (linearSubstAlgEquiv T).symm ((linearSubstAlgEquiv T) F) =
      (linearSubstAlgEquiv T).symm (MvPolynomial.C c.1 * G) := congrArg _ h
  rw [AlgEquiv.symm_apply_apply, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq] at h1
  have h2 := congrArg (MvPolynomial.C c⁻¹.1 * ·) h1
  rw [← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul] at h2
  exact h2.symm

/-- Symmetric form of membership in `planeCurveFermatOrbit` (`linearSubst T (hermitianPoly q 1) =
C c.1 * planeCurveForm q P.rep`). -/
theorem mem_planeCurveFermatOrbit_iff_symm {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveFermatOrbit k q ↔
      ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k)
            (hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k)) =
          MvPolynomial.C c.1 * planeCurveForm q P.rep := by
  rw [mem_planeCurveFermatOrbit_iff]; exact ⟨exists_linearSubst_symm, exists_linearSubst_symm⟩

/-- Homogeneous-coordinate membership for `planeCurveFermatOrbit`. -/
theorem mk_mem_planeCurveFermatOrbit_iff {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    Projectivization.mk k ξ hξ ∈ planeCurveFermatOrbit k q ↔
      ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q ξ) =
          MvPolynomial.C c.1 * hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k) := by
  obtain ⟨ua, hform⟩ := planeCurveForm_rep_mk q hξ
  rw [mem_planeCurveFermatOrbit_iff, hform]
  refine ⟨fun ⟨T, c, h⟩ ↦ ⟨T, ua⁻¹ * c, ?_⟩, fun ⟨T, c, h⟩ ↦ ⟨T, ua * c, ?_⟩⟩
  · rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq] at h
    have h' := congrArg (MvPolynomial.C ua⁻¹.1 * ·) h
    rwa [← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul,
      ← mul_assoc, ← C_mul, ← Units.val_mul] at h'
  · rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, h,
      ← mul_assoc, ← C_mul, ← Units.val_mul]

/-- The locus `ℒ_1 ⊆ 𝒫` of strange plane curves of degree `q + 1` (`Thesis.tex:686`). -/
def planeCurveStrangeSet (k : Type*) [Field k] (q : ℕ) :
    Set (ℙ k (PlaneCurveMonomial q → k)) :=
  { P | IsStrangePlaneCurve (planeCurveForm q P.rep) }

/-- Definitional unfolding of `planeCurveStrangeSet`. -/
theorem planeCurveStrangeSet_def (k : Type*) [Field k] (q : ℕ) :
    planeCurveStrangeSet k q = { P | IsStrangePlaneCurve (planeCurveForm q P.rep) } := by rfl

/-- Membership characterization for `planeCurveStrangeSet`. -/
@[simp, grind =]
theorem mem_planeCurveStrangeSet_iff {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveStrangeSet k q ↔ IsStrangePlaneCurve (planeCurveForm q P.rep) := Iff.rfl

/-- Homogeneous-coordinate membership for `planeCurveStrangeSet`. -/
theorem mk_mem_planeCurveStrangeSet_iff {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    Projectivization.mk k ξ hξ ∈ planeCurveStrangeSet k q ↔
      IsStrangePlaneCurve (planeCurveForm q ξ) := by
  obtain ⟨ua, hform⟩ := planeCurveForm_rep_mk q hξ
  rw [mem_planeCurveStrangeSet_iff, hform, isStrangePlaneCurve_C_mul_iff]

/-- Every curve in `ℒ_*` lies in the Hermitian subspace `ℋ` (`Thesis.tex:686`). -/
theorem planeCurveFermatOrbit_subset_hermitianSubspace {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (e : ℕ) :
    planeCurveFermatOrbit k (p ^ e) ⊆ planeCurveHermitianSubspace k (p ^ e) := by
  intro P hP
  obtain ⟨T, c, hsub⟩ := (mem_planeCurveFermatOrbit_iff_symm (p ^ e) P).mp hP
  have hc_inv : planeCurveForm (p ^ e) P.rep =
      MvPolynomial.C c⁻¹.1 * MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k)
        (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) := by
    rw [hsub, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul]
  rw [linearSubst_hermitianPoly p e, ← hermitianPoly_smul] at hc_inv
  let M : Matrix (Fin 3) (Fin 3) k := c⁻¹.1 •
    ((T : Matrix (Fin 3) (Fin 3) k)ᵀ * 1 * frobMatrix (p ^ e) (T : Matrix (Fin 3) (Fin 3) k))
  have hpoly : planeCurveForm (p ^ e) P.rep =
      planeCurveForm (p ^ e) (hermitianPlaneMap (p ^ e) fun ij ↦ M ij.1 ij.2) := by
    rw [planeCurveForm_hermitianPlaneMap]; exact hc_inv
  rw [mem_planeCurveHermitianSubspace_iff]
  exact ⟨fun ij ↦ M ij.1 ij.2, (planeCurveForm_injective (p ^ e) hpoly).symm⟩

/-- Every curve in `ℒ_*` is reduced and irreducible (`ℒ_* ⊆ ℒ`) (`Thesis.tex:686`). -/
theorem planeCurveFermatOrbit_subset_irredReduced {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    planeCurveFermatOrbit k (p ^ e) ⊆ planeCurveIrredReducedSet k (p ^ e) := by
  intro P hP
  obtain ⟨T, c, hsub⟩ := (mem_planeCurveFermatOrbit_iff (p ^ e) P).mp hP
  have hsm := (isSmoothHypersurfaceForm_hermitianPoly_iff_rank_eq p he 1).mpr
    (Matrix.rank_of_det_ne_zero (A := (1 : Matrix (Fin 3) (Fin 3) k)) (by simp))
  have hirr_fermat : Irreducible (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) :=
    TauCeti.AlgebraicGeometry.projectiveHypersurface.irreducible_of_smoothHypersurface (n := 1)
      (K := k) (isHomogeneous_hermitianPoly (p ^ e) 1)
      (fun b hb hbG ↦ hsm.exists_pderiv_ne_zero hb (by simpa [aeval_eq_eval] using hbG))
      le_rfl (Nat.succ_pos _)
  let φ := linearSubstAlgEquiv T
  have hirr_sub : Irreducible (φ (planeCurveForm (p ^ e) P.rep)) := by
    change Irreducible (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) _)
    rw [hsub]; exact (irreducible_isUnit_mul (c.isUnit.map MvPolynomial.C)).mpr hirr_fermat
  have hirr : Irreducible (planeCurveForm (p ^ e) P.rep) :=
    ⟨fun huF ↦ hirr_sub.not_isUnit (huF.map φ.toRingHom), fun a b hab ↦
      (hirr_sub.isUnit_or_isUnit (by rw [← map_mul, hab] :
        φ (planeCurveForm (p ^ e) P.rep) = φ a * φ b)).elim
        (fun h ↦ Or.inl (by simpa using h.map φ.symm.toRingHom))
        (fun h ↦ Or.inr (by simpa using h.map φ.symm.toRingHom))⟩
  exact ⟨hirr, hirr.squarefree⟩

/-- **Projective Zariski closure of `ℒ_*`**: over an algebraically closed field `k` of
characteristic `p > 0` (`q = p ^ e`, `0 < e`), the closure of `planeCurveFermatOrbit k (p ^ e)` in
`Projectivization.projZariskiTopology` equals the Hermitian subspace
`planeCurveHermitianSubspace k (p ^ e)` (`Thesis.tex:686`). -/
theorem closure_projZariski_planeCurveFermatOrbit {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    @closure (ℙ k (PlaneCurveMonomial (p ^ e) → k))
      (Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e)))
      (planeCurveFermatOrbit k (p ^ e)) =
      planeCurveHermitianSubspace k (p ^ e) := by
  let q := p ^ e
  have hq : 1 < q := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  let _ : TopologicalSpace (ℙ k (PlaneCurveMonomial q → k)) :=
    Projectivization.projZariskiTopology k (PlaneCurveMonomial q)
  refine subset_antisymm
    (closure_minimal (planeCurveFermatOrbit_subset_hermitianSubspace p e)
      (isClosed_projZariski_planeCurveHermitianSubspace k q)) ?_
  let S := closure (planeCurveFermatOrbit k q)
  have hS_closed : @IsClosed (PlaneCurveMonomial q → k)
      (AlgebraicGeometry.affineZariskiTopology k (PlaneCurveMonomial q))
      (Projectivization.affineCone S) :=
    Projectivization.isClosed_projZariski_iff_isClosed_affineCone.mp isClosed_closure
  let Ppoly : PlaneCurveMonomial q → MvPolynomial (Fin 3 × Fin 3) k := fun J ↦
    ∑ ij : Fin 3 × Fin 3, if hermitianPlaneTriple q ij = J then MvPolynomial.X ij else 0
  have hcont : @Continuous ((Fin 3 × Fin 3) → k) (PlaneCurveMonomial q → k)
      (AlgebraicGeometry.affineZariskiTopology k (Fin 3 × Fin 3))
      (AlgebraicGeometry.affineZariskiTopology k (PlaneCurveMonomial q))
      (hermitianPlaneMap q) := by
    rw [show (hermitianPlaneMap (k := k) q :
        ((Fin 3 × Fin 3) → k) → (PlaneCurveMonomial q → k)) = fun M J ↦ aeval M (Ppoly J) by
      ext M J; simp only [Ppoly, hermitianPlaneMap_apply, map_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ by split_ifs <;> simp]
    exact AlgebraicGeometry.continuous_affineZariski_poly Ppoly
  let _ : TopologicalSpace ((Fin 3 × Fin 3) → k) :=
    AlgebraicGeometry.affineZariskiTopology k (Fin 3 × Fin 3)
  have hC_closed : IsClosed ((hermitianPlaneMap q) ⁻¹' Projectivization.affineCone S) :=
    @IsClosed.preimage _ _ _ (AlgebraicGeometry.affineZariskiTopology k (PlaneCurveMonomial q))
      _ hcont _ hS_closed
  let detPoly : MvPolynomial (Fin 3 × Fin 3) k :=
    (Matrix.of fun i j : Fin 3 ↦ (MvPolynomial.X (i, j) : MvPolynomial (Fin 3 × Fin 3) k)).det
  have hdet_eval (M : (Fin 3 × Fin 3) → k) :
      aeval M detPoly = (Matrix.of fun i j ↦ M (i, j)).det := by
    change (aeval M).toRingHom _ = _; rw [RingHom.map_det]; congr 1; ext i j; simp
  let U : Set ((Fin 3 × Fin 3) → k) := {M | (Matrix.of fun i j ↦ M (i, j)).det ≠ 0}
  have hU_open : IsOpen U := by
    rw [AlgebraicGeometry.isOpen_affineZariski_iff]; refine ⟨Ideal.span {detPoly}, ?_⟩; ext M
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, U, MvPolynomial.zeroLocus_span,
      Set.mem_singleton_iff, not_not, forall_eq, hdet_eval]
  have hU_ne : U.Nonempty := ⟨fun p ↦ (1 : Matrix (Fin 3) (Fin 3) k) p.1 p.2, by
    change (1 : Matrix (Fin 3) (Fin 3) k).det ≠ 0; simp⟩
  have hU_sub : U ⊆ (hermitianPlaneMap q) ⁻¹' Projectivization.affineCone S := fun M hM ↦ by
    have hM0 : M ≠ 0 := fun h0 ↦ hM (by
      rw [show (Matrix.of fun i j ↦ M (i, j)) = 0 by ext i j; simp [h0], Matrix.det_zero])
    have hΦ0 : hermitianPlaneMap q M ≠ 0 := fun h0 ↦
      hM0 (hermitianPlaneMap_injective hq (by rwa [map_zero]))
    rw [Set.mem_preimage, Projectivization.mem_affineCone_iff_mk_mem hΦ0]; apply subset_closure
    rw [mk_mem_planeCurveFermatOrbit_iff q hΦ0, planeCurveForm_hermitianPlaneMap]
    obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp
      (exists_hermitianEquiv_one_of_det_ne_zero p he hM)
    refine ⟨T, 1, ?_⟩; dsimp only [q]; rw [linearSubst_hermitianPoly p e, hT]; simp
  have hC_univ : (hermitianPlaneMap q) ⁻¹' Projectivization.affineCone S = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro M; by_contra hM
    obtain ⟨_, -, hzU, hzC⟩ := (AlgebraicGeometry.isIrreducible_affineZariski_univ :
        IsIrreducible (Set.univ : Set ((Fin 3 × Fin 3) → k))).isPreirreducible
      U _ hU_open hC_closed.isOpen_compl ⟨hU_ne.some, trivial, hU_ne.some_mem⟩ ⟨M, trivial, hM⟩
    exact hzC (hU_sub hzU)
  intro P hP; obtain ⟨M, hM⟩ := (mem_planeCurveHermitianSubspace_iff q P).mp hP
  rw [← Projectivization.rep_mem_affineCone_iff, ← hM]
  change M ∈ (hermitianPlaneMap q) ⁻¹' Projectivization.affineCone S; rw [hC_univ]; trivial

end ParameterSpaceAndClosure

end Papers.arxiv_1604_01936
