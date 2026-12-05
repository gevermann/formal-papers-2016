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

public import Papers.arxiv_1604_01936.MatrixReduction
public import Papers.arxiv_1604_01936.PlaneCurveOpen

import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
import Mathlib.FieldTheory.Separable

/-!
# Classification and Degeneration Closure of Hermitian Plane Curves (`arXiv:1604.01936`)

This module completes the formalization of §5 (`Thesis.tex:655-687`) of Thanh Hoai Hoang,
*"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under
standard Lean axioms:

- Explicit defining equations of the rank-2 normal forms `X_0, X_1, X_2` and the full rank-2
  and rank `< 3` classification **Theorem 5.1** (`Thesis.tex:657-666`), with
  pairwise non-equivalence of all six plane curve classes `{Z_0, Z_1, X_0, X_1, X_2, X_I}` under
  both `HermitianEquiv` and `PGL_3(k)`.
- The `X_1`-orbit `planeCurveX1Orbit` (`ℒ_{X_1}`) inside `𝒫 = ℙ(PlaneCurveMonomial q → k)` and
  the Zariski closure identifications (`Thesis.tex:686`):
  `closure ℒ_* ∩ ℒ = ℒ_* ∪ ℒ_{X_1}` and `(closure ℒ_* ∩ ℒ) ∩ ℒ_1 = ℒ_{X_1}`, both in the
  ambient projective space `𝒫` and in the Zariski-open subspace `ℒ`.

## Main declarations

- `Papers.arxiv_1604_01936.hermitianPoly_normalFormMatrix_two_zero`,
  `Papers.arxiv_1604_01936.hermitianPoly_normalFormMatrix_two_one`,
  `Papers.arxiv_1604_01936.hermitianPoly_normalFormMatrix_two_two`:
  explicit equations `x_0^q x_1 + x_1^q x_2`, `x_0^{q+1} + x_1^q x_2`, and
  `x_0^{q+1} + x_1^{q+1}`.
- `Papers.arxiv_1604_01936.theoinplane_rank_two`,
  `Papers.arxiv_1604_01936.theoinplane`,
  `Papers.arxiv_1604_01936.theoinplane_schemeIso`,
  `Papers.arxiv_1604_01936.theoinplane_pgl`:
  Theorem 5.1 for rank-2 and arbitrary nonzero rank-`< 3` plane curves.
- `Papers.arxiv_1604_01936.planeCurveDegenerateFamily_pairwise_not_hermitianEquiv`,
  `Papers.arxiv_1604_01936.planeCurveDegenerateFamily_pairwise_not_pgl`:
  pairwise distinctness of `{Z_0, Z_1, X_0, X_1, X_2, X_I}`.
- `Papers.arxiv_1604_01936.planeCurveX1Orbit`,
  `Papers.arxiv_1604_01936.closure_projZariski_planeCurveFermatOrbit_inter_irredReduced`,
  and the strange-locus intersection theorem:
  `ℒ_{X_1}` and the closure theorems in `ℒ` (`Thesis.tex:686`).
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

universe u

section RankTwoAndCombinedClassification

/-- Explicit equation of `X_0`: `hermitianPoly q (normalFormMatrix k 2 0) =
X 0 ^ q * X 1 + X 1 ^ q * X 2` (`Thesis.tex:662`). -/
@[simp]
theorem hermitianPoly_normalFormMatrix_two_zero (k : Type*) [CommSemiring k] (q : ℕ) :
    hermitianPoly q (normalFormMatrix k 2 0) =
      (X 0 : MvPolynomial (Fin 3) k) ^ q * X 1 + X 1 ^ q * X 2 := by
  rw [hermitianPoly_def, normalFormMatrix_def]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    C (if (i : ℕ) < 0 then (if i = j then 1 else 0)
      else if 0 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then (1 : k) else 0) *
      X i * X j ^ q) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num
  ring

/-- Explicit equation of `X_1`: `hermitianPoly q (normalFormMatrix k 2 1) =
X 0 ^ (q + 1) + X 1 ^ q * X 2` (`Thesis.tex:663`). -/
@[simp]
theorem hermitianPoly_normalFormMatrix_two_one (k : Type*) [CommSemiring k] (q : ℕ) :
    hermitianPoly q (normalFormMatrix k 2 1) =
      (X 0 : MvPolynomial (Fin 3) k) ^ (q + 1) + X 1 ^ q * X 2 := by
  rw [hermitianPoly_def, normalFormMatrix_def]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    C (if (i : ℕ) < 1 then (if i = j then 1 else 0)
      else if 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then (1 : k) else 0) *
      X i * X j ^ q) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num
  rw [pow_succ']
  ring

/-- Explicit equation of `X_2`: `hermitianPoly q (normalFormMatrix k 2 2) =
X 0 ^ (q + 1) + X 1 ^ (q + 1)` (`Thesis.tex:664`). -/
@[simp]
theorem hermitianPoly_normalFormMatrix_two_two (k : Type*) [CommSemiring k] (q : ℕ) :
    hermitianPoly q (normalFormMatrix k 2 2) =
      (X 0 : MvPolynomial (Fin 3) k) ^ (q + 1) + X 1 ^ (q + 1) := by
  rw [hermitianPoly_def, normalFormMatrix_def]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    C (if (i : ℕ) < 2 then (if i = j then 1 else 0)
      else if 2 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then (1 : k) else 0) *
      X i * X j ^ q) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num
  simp only [← pow_succ']

/-- **Theorem 5.1(ii) (`Thesis.tex:661-665`)**: over an algebraically closed field
`k` of characteristic `p > 0`, for `q = p ^ e` (`0 < e`), every rank-`2` `3 × 3` matrix `A` is
Hermitian-congruent to `W_0`, `W_1`, or `W_2`. -/
theorem theoinplane_rank_two {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA : A.rank = 2) :
    HermitianEquiv (p ^ e) A (normalFormMatrix k 2 0) ∨
      HermitianEquiv (p ^ e) A (normalFormMatrix k 2 1) ∨
      HermitianEquiv (p ^ e) A (normalFormMatrix k 2 2) := by
  obtain ⟨s, hs, hAs⟩ :=
    exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he (by omega : 1 ≤ 2) hA
  interval_cases s
  · exact Or.inl hAs
  · exact Or.inr (Or.inl hAs)
  · exact Or.inr (Or.inr hAs)

/-- Scheme-isomorphism form of **Theorem 5.1(ii)** (`Thesis.tex:661-665`). -/
theorem theoinplane_rank_two_schemeIso {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k}
    (hA : A.rank = 2) :
    Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (normalFormMatrix k 2 0)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (normalFormMatrix k 2 1)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (normalFormMatrix k 2 2)) := by
  rcases theoinplane_rank_two p he hA with h0 | h1 | h2
  · exact Or.inl ⟨(hermitianEquiv_symm p e h0).schemeIso p e⟩
  · exact Or.inr (Or.inl ⟨(hermitianEquiv_symm p e h1).schemeIso p e⟩)
  · exact Or.inr (Or.inr ⟨(hermitianEquiv_symm p e h2).schemeIso p e⟩)

/-- `PGL`-locus-image form of **Theorem 5.1(ii)** (`Thesis.tex:661-665`). -/
theorem theoinplane_rank_two_pgl {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA : A.rank = 2) :
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k 2 0) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k 2 1) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k 2 2) =
        hermitianLocus (p ^ e) A) := by
  rcases theoinplane_rank_two p he hA with h0 | h1 | h2
  · exact Or.inl (h0.exists_pgl_smul_image_hermitianLocus p e)
  · exact Or.inr (Or.inl (h1.exists_pgl_smul_image_hermitianLocus p e))
  · exact Or.inr (Or.inr (h2.exists_pgl_smul_image_hermitianLocus p e))

private lemma rank_pos_of_ne_zero {k : Type*} [Field k] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) k} (hA : A ≠ 0) : 0 < A.rank := by
  by_contra h0
  have hr : A.rank = 0 := Nat.eq_zero_of_not_pos h0
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  apply hA; ext i j
  have hv : A *ᵥ (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hv
  simpa using congrFun hv i

/-- **Theorem 5.1 (`Thesis.tex:657-666`)**: every nonzero matrix `A : M_3(k)`
with `A.rank < 3` is Hermitian-congruent to `Z_0` or `Z_1` (when `A.rank = 1`) or to `W_0`,
`W_1`, or `W_2` (when `A.rank = 2`). -/
theorem theoinplane {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA0 : A ≠ 0) (hrank : A.rank < 3) :
    (A.rank = 1 ∧ (HermitianEquiv (p ^ e) A (planeDegenerateZ0 k) ∨
      HermitianEquiv (p ^ e) A (planeDegenerateZ1 k))) ∨
    (A.rank = 2 ∧ (HermitianEquiv (p ^ e) A (normalFormMatrix k 2 0) ∨
      HermitianEquiv (p ^ e) A (normalFormMatrix k 2 1) ∨
      HermitianEquiv (p ^ e) A (normalFormMatrix k 2 2))) := by
  have hpos : 0 < A.rank := rank_pos_of_ne_zero hA0
  have hcases : A.rank = 1 ∨ A.rank = 2 := by omega
  rcases hcases with h1 | h2
  · exact Or.inl ⟨h1, theoinplane_rank_one p he h1⟩
  · exact Or.inr ⟨h2, theoinplane_rank_two p he h2⟩

/-- Combined scheme-isomorphism form of **Theorem 5.1 (`Thesis.tex:657-666`)**:
every nonzero `A : M_3(k)` with `A.rank < 3` gives a curve isomorphic to one of `Z_0, Z_1, X_0,
X_1, X_2`. -/
theorem theoinplane_schemeIso {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA0 : A ≠ 0)
    (hrank : A.rank < 3) :
    Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (planeDegenerateZ0 k)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (planeDegenerateZ1 k)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (normalFormMatrix k 2 0)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (normalFormMatrix k 2 1)) ∨
      Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) (normalFormMatrix k 2 2)) := by
  rcases theoinplane p he hA0 hrank with ⟨_, h0 | h1⟩ | ⟨_, h0 | h1 | h2⟩
  · exact Or.inl ⟨(hermitianEquiv_symm p e h0).schemeIso p e⟩
  · exact Or.inr (Or.inl ⟨(hermitianEquiv_symm p e h1).schemeIso p e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(hermitianEquiv_symm p e h0).schemeIso p e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hermitianEquiv_symm p e h1).schemeIso p e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hermitianEquiv_symm p e h2).schemeIso p e⟩)))

/-- Combined `PGL`-locus-image form of **Theorem 5.1 (`Thesis.tex:657-666`)**:
every nonzero `A : M_3(k)` with `A.rank < 3` is `PGL_3(k)`-equivalent to one of `Z_0, Z_1, X_0,
X_1, X_2`. -/
theorem theoinplane_pgl {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {e : ℕ} (he : 0 < e) {A : Matrix (Fin 3) (Fin 3) k} (hA0 : A ≠ 0) (hrank : A.rank < 3) :
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeDegenerateZ0 k) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeDegenerateZ1 k) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k 2 0) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k 2 1) =
        hermitianLocus (p ^ e) A) ∨
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k 2 2) =
        hermitianLocus (p ^ e) A) := by
  rcases theoinplane p he hA0 hrank with ⟨_, h0 | h1⟩ | ⟨_, h0 | h1 | h2⟩
  · exact Or.inl (h0.exists_pgl_smul_image_hermitianLocus p e)
  · exact Or.inr (Or.inl (h1.exists_pgl_smul_image_hermitianLocus p e))
  · exact Or.inr (Or.inr (Or.inl (h0.exists_pgl_smul_image_hermitianLocus p e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h1.exists_pgl_smul_image_hermitianLocus p e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h2.exists_pgl_smul_image_hermitianLocus p e))))

end RankTwoAndCombinedClassification

section PairwiseDistinctnessOfPlaneCurves

private lemma isRadical_span_singleton_of_sf {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {f : R} (hf : Squarefree f) : (Ideal.span {f}).IsRadical :=
  isRadical_iff_span_singleton.mp hf.isRadical

private lemma hermitianEquiv_of_pgl_image_of_squarefree {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) k}
    (hsfA : Squarefree (hermitianPoly (p ^ e) A))
    (hsfB : Squarefree (hermitianPoly (p ^ e) B))
    {g : Matrix.ProjGenLinGroup (Fin m) k}
    (hg : (fun x ↦ g • x) '' hermitianLocus (p ^ e) B = hermitianLocus (p ^ e) A) :
    HermitianEquiv (p ^ e) A B := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  let F := hermitianPoly (p ^ e) A
  let G := hermitianPoly (p ^ e) B
  have hF : F.IsHomogeneous (p ^ e + 1) := isHomogeneous_hermitianPoly _ _
  have hG : G.IsHomogeneous (p ^ e + 1) := isHomogeneous_hermitianPoly _ _
  have hpre : (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F).hypersurfaceLocus =
      G.hypersurfaceLocus := by
    rw [← preimage_smul_hermitianLocus M F hF, ← hermitianLocus_def]
    ext x
    constructor
    · intro hx
      change Matrix.ProjGenLinGroup.mk M • x ∈ hermitianLocus (p ^ e) A at hx
      rw [← hg] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← MulAction.injective (Matrix.ProjGenLinGroup.mk M) hyx, ← hermitianLocus_def]
    · intro hx
      change Matrix.ProjGenLinGroup.mk M • x ∈ hermitianLocus (p ^ e) A
      rw [← hg]
      exact ⟨x, by rwa [hermitianLocus_def], rfl⟩
  let Minv : GL (Fin m) k := M⁻¹
  let φ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k))
      (MvPolynomial.linearSubst (Minv : Matrix (Fin m) (Fin m) k))
      (by
        ext i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
        have hmul : (Minv : Matrix (Fin m) (Fin m) k) * (M : Matrix (Fin m) (Fin m) k) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
      (by
        ext i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
        have hmul : (M : Matrix (Fin m) (Fin m) k) * (Minv : Matrix (Fin m) (Fin m) k) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
  have hsfM : Squarefree (φ F) := by
    intro d ⟨q, hq⟩
    have h1 : φ.symm (φ F) = φ.symm (d * d * q) := congrArg φ.symm hq
    rw [φ.symm_apply_apply, map_mul, map_mul] at h1
    simpa using (hsfA (φ.symm d) ⟨φ.symm q, h1⟩).map φ.toRingEquiv
  have hrad_span : ∀ {H : MvPolynomial (Fin m) k}, Squarefree H → H.IsHomogeneous (p ^ e + 1) →
      Projectivization.projVanishingIdeal k H.hypersurfaceLocus = Ideal.span {H} := by
    intro H hsfH hHH
    rw [MvPolynomial.hypersurfaceLocus_def,
      Projectivization.projVanishingIdeal_zeroLocus_eq_radical
        (d := fun _ : Unit ↦ p ^ e + 1) (fun _ ↦ hHH) (fun _ ↦ by omega)]
    simpa using (isRadical_span_singleton_of_sf hsfH).radical
  have hφF : φ F = MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F := rfl
  have hI1 : Ideal.span {MvPolynomial.linearSubst (M : Matrix (Fin m) (Fin m) k) F} =
      Ideal.span {G} := by
    rw [← hφF, ← hrad_span hsfM (by rw [hφF]; exact hF.linearSubst _), hφF, hpre,
      hrad_span hsfB hG]
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hI1).symm
  obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact (hermitianEquiv_iff_exists_linearSubst p he _ _).mpr
    ⟨M, Units.mk0 c hc.ne_zero, by rw [← hu, mul_comm, huc]; rfl⟩

private lemma squarefree_hermitianPoly_fermat_three {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    Squarefree (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) := by
  have hsm := (isSmoothHypersurfaceForm_hermitianPoly_iff_rank_eq p he
    (1 : Matrix (Fin 3) (Fin 3) k)).mpr
    (Matrix.rank_of_det_ne_zero (A := (1 : Matrix (Fin 3) (Fin 3) k)) (by simp))
  have hirr : Irreducible (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) :=
    TauCeti.AlgebraicGeometry.projectiveHypersurface.irreducible_of_smoothHypersurface (n := 1)
      (K := k) (isHomogeneous_hermitianPoly (p ^ e) 1)
      (fun b hb hbG ↦ hsm.exists_pderiv_ne_zero hb (by simpa [aeval_eq_eval] using hbG))
      le_rfl (Nat.succ_pos _)
  exact hirr.squarefree

private lemma pgl_image_symm_iff {k : Type*} [Field k] {m : ℕ} {A B : Matrix (Fin m) (Fin m) k}
    {q : ℕ} :
    (∃ g : Matrix.ProjGenLinGroup (Fin m) k,
      (fun x ↦ g • x) '' hermitianLocus q A = hermitianLocus q B) ↔
    (∃ g : Matrix.ProjGenLinGroup (Fin m) k,
      (fun x ↦ g • x) '' hermitianLocus q B = hermitianLocus q A) := by
  constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g⁻¹, ?_⟩ <;>
    rw [← hg, ← Set.image_comp] <;> simp

private lemma pgl_image_contained_in_single_line {k : Type*} [Field k]
    {g : Matrix.ProjGenLinGroup (Fin 3) k} {A B : Matrix (Fin 3) (Fin 3) k} {q : ℕ}
    (hg : (fun x ↦ g • x) '' hermitianLocus q A = hermitianLocus q B)
    (hA : ∀ x ∈ hermitianLocus q A, x.rep 0 = 0) :
    ∃ L : Fin 3 → k, L ≠ 0 ∧ ∀ y ∈ hermitianLocus q B, ∑ i : Fin 3, L i * y.rep i = 0 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk T =>
  let M : Matrix (Fin 3) (Fin 3) k := (T⁻¹ : GL (Fin 3) k)
  let L : Fin 3 → k := fun i ↦ M 0 i
  have hL : L ≠ 0 := fun h0 ↦
    (T⁻¹ : GL (Fin 3) k).det.ne_zero (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun h0))
  refine ⟨L, hL, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hg.symm ▸ hy
  have hrep : (Matrix.ProjGenLinGroup.mk T)⁻¹ • y = x := by rw [← hxy, inv_smul_smul]
  have hx_mk : Projectivization.mk k (M *ᵥ y.rep)
      (show M *ᵥ y.rep ≠ 0 from (smul_ne_zero_iff_ne T⁻¹).mpr y.rep_ne_zero) =
      (Matrix.ProjGenLinGroup.mk T)⁻¹ • y := by
    conv_rhs => rw [← y.mk_rep, ← map_inv, Projectivization.PGL.mk_smul_mk]
    rfl
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp
    ((hx_mk.trans hrep).trans x.mk_rep.symm)
  have h0 := congrFun hc 0
  rw [Pi.smul_apply, smul_eq_mul, hA x hx, mul_zero] at h0
  simpa [L, Matrix.mulVec, dotProduct] using h0.symm

private lemma pgl_image_contained_in_two_lines {k : Type*} [Field k]
    {g : Matrix.ProjGenLinGroup (Fin 3) k} {A B : Matrix (Fin 3) (Fin 3) k} {q : ℕ}
    (hg : (fun x ↦ g • x) '' hermitianLocus q A = hermitianLocus q B)
    (hA : ∀ x ∈ hermitianLocus q A, x.rep 0 = 0 ∨ x.rep 1 = 0) :
    ∃ L₁ L₂ : Fin 3 → k, L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      ∀ y ∈ hermitianLocus q B, (∑ i : Fin 3, L₁ i * y.rep i = 0) ∨
        (∑ i : Fin 3, L₂ i * y.rep i = 0) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk T =>
  let M : Matrix (Fin 3) (Fin 3) k := (T⁻¹ : GL (Fin 3) k)
  let L₁ : Fin 3 → k := fun i ↦ M 0 i
  let L₂ : Fin 3 → k := fun i ↦ M 1 i
  have hL₁ : L₁ ≠ 0 := fun h0 ↦
    (T⁻¹ : GL (Fin 3) k).det.ne_zero (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun h0))
  have hL₂ : L₂ ≠ 0 := fun h0 ↦
    (T⁻¹ : GL (Fin 3) k).det.ne_zero (Matrix.det_eq_zero_of_row_eq_zero 1 (congrFun h0))
  refine ⟨L₁, L₂, hL₁, hL₂, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hg.symm ▸ hy
  have hrep : (Matrix.ProjGenLinGroup.mk T)⁻¹ • y = x := by rw [← hxy, inv_smul_smul]
  have hx_mk : Projectivization.mk k (M *ᵥ y.rep)
      (show M *ᵥ y.rep ≠ 0 from (smul_ne_zero_iff_ne T⁻¹).mpr y.rep_ne_zero) =
      (Matrix.ProjGenLinGroup.mk T)⁻¹ • y := by
    conv_rhs => rw [← y.mk_rep, ← map_inv, Projectivization.PGL.mk_smul_mk]
    rfl
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp
    ((hx_mk.trans hrep).trans x.mk_rep.symm)
  rcases hA x hx with hx0 | hx1
  · left
    have h0 := congrFun hc 0
    rw [Pi.smul_apply, smul_eq_mul, hx0, mul_zero] at h0
    simpa [L₁, Matrix.mulVec, dotProduct] using h0.symm
  · right
    have h1 := congrFun hc 1
    rw [Pi.smul_apply, smul_eq_mul, hx1, mul_zero] at h1
    simpa [L₂, Matrix.mulVec, dotProduct] using h1.symm

private lemma not_subset_single_line_of_three_points {k : Type*} [Field k]
    {S : Set (ℙ k (Fin 3 → k))}
    {v₀ v₁ v₂ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h0 : Projectivization.mk k v₀ hv₀ ∈ S) (h1 : Projectivization.mk k v₁ hv₁ ∈ S)
    (h2 : Projectivization.mk k v₂ hv₂ ∈ S)
    (hdet : (Matrix.of ![v₀, v₁, v₂]).det ≠ 0) :
    ¬ ∃ L : Fin 3 → k, L ≠ 0 ∧ ∀ y ∈ S, ∑ i : Fin 3, L i * y.rep i = 0 := by
  rintro ⟨L, hL0, hL⟩
  have hdot (v : Fin 3 → k) (hv : v ≠ 0) (hm : Projectivization.mk k v hv ∈ S) :
      ∑ i : Fin 3, L i * v i = 0 := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp
      (Projectivization.mk k v hv).mk_rep
    have hs := hL _ hm
    have hsum : (∑ i : Fin 3, L i * (Projectivization.mk k v hv).rep i) =
        c * ∑ i : Fin 3, L i * v i := by
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_left_comm]
    rw [hsum, mul_eq_zero] at hs
    exact hs.resolve_left fun hc0 ↦
      (Projectivization.mk k v hv).rep_ne_zero (by rw [← hc, hc0, zero_smul])
  have hmul : (Matrix.of ![v₀, v₁, v₂]) *ᵥ L = 0 := by
    ext r; fin_cases r <;>
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    · simpa [mul_comm] using hdot v₀ hv₀ h0
    · simpa [mul_comm] using hdot v₁ hv₁ h1
    · simpa [mul_comm] using hdot v₂ hv₂ h2
  exact hL0 (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

private lemma not_subset_two_lines_of_poly_family {k : Type*} [Field k] [Infinite k]
    {S : Set (ℙ k (Fin 3 → k))} {d : ℕ} (hd : 2 ≤ d) (c₀ c₁ c₂ : Fin 3 → k)
    (hbasis : ∀ t : k, ∃ hne : (fun i : Fin 3 ↦ c₀ i + c₁ i * t + c₂ i * t ^ d) ≠ 0,
      Projectivization.mk k (fun i ↦ c₀ i + c₁ i * t + c₂ i * t ^ d) hne ∈ S)
    (hdet : (Matrix.of ![c₀, c₁, c₂]).det ≠ 0) :
    ¬ ∃ L₁ L₂ : Fin 3 → k, L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      ∀ y ∈ S, (∑ i : Fin 3, L₁ i * y.rep i = 0) ∨ (∑ i : Fin 3, L₂ i * y.rep i = 0) := by
  classical
  rintro ⟨L₁, L₂, hL₁, hL₂, hS⟩
  let P (L : Fin 3 → k) : Polynomial k :=
    Polynomial.C (∑ i : Fin 3, L i * c₀ i) +
      Polynomial.C (∑ i : Fin 3, L i * c₁ i) * Polynomial.X +
      Polynomial.C (∑ i : Fin 3, L i * c₂ i) * Polynomial.X ^ d
  have hP_ne (L : Fin 3 → k) (hL : L ≠ 0) : P L ≠ 0 := by
    intro h0
    have hcoeff0 := congrArg (fun p : Polynomial k ↦ p.coeff 0) h0
    have hcoeff1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) h0
    have hcoeffd := congrArg (fun p : Polynomial k ↦ p.coeff d) h0
    have h0d : (0 : ℕ) ≠ d := by omega
    have h1d : (1 : ℕ) ≠ d := by omega
    have hd0 : d ≠ 0 := by omega
    have ha0 : ∑ i : Fin 3, L i * c₀ i = 0 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hcoeff0
      norm_num at hcoeff0
      simp only [h0d, ↓reduceIte, add_zero] at hcoeff0
      exact hcoeff0
    have ha1 : ∑ i : Fin 3, L i * c₁ i = 0 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hcoeff1
      norm_num at hcoeff1
      simp only [h1d, ↓reduceIte, add_zero] at hcoeff1
      exact hcoeff1
    have had : ∑ i : Fin 3, L i * c₂ i = 0 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hcoeffd
      simp only [hd0, h1d, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one] at hcoeffd
      exact hcoeffd
    have hmul : (Matrix.of ![c₀, c₁, c₂]) *ᵥ L = 0 := by
      ext r; fin_cases r <;>
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      · simpa [mul_comm] using ha0
      · simpa [mul_comm] using ha1
      · simpa [mul_comm] using had
    exact hL (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  have hprod_ne : P L₁ * P L₂ ≠ 0 := mul_ne_zero (hP_ne L₁ hL₁) (hP_ne L₂ hL₂)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (P L₁ * P L₂).roots.toFinset
  have hne_eval : (P L₁ * P L₂).eval t ≠ 0 := fun hev ↦
    ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr hev))
  obtain ⟨hne, hmem⟩ := hbasis t
  let v := fun i : Fin 3 ↦ c₀ i + c₁ i * t + c₂ i * t ^ d
  have hdot_eq (L : Fin 3 → k) : ∑ i : Fin 3, L i * v i = (P L).eval t := by
    dsimp only [P, v]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Fin.sum_univ_three]
    ring
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp
    (Projectivization.mk k v hne).mk_rep
  have hc0 : c ≠ 0 := fun h0 ↦
    (Projectivization.mk k v hne).rep_ne_zero (by rw [← hc, h0, zero_smul])
  have hrep_dot (L : Fin 3 → k) :
      (∑ i : Fin 3, L i * (Projectivization.mk k v hne).rep i = 0) ↔ (P L).eval t = 0 := by
    rw [← hdot_eq L]
    have hs : (∑ i : Fin 3, L i * (Projectivization.mk k v hne).rep i) =
        c * ∑ i : Fin 3, L i * v i := by
      rw [← hc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_left_comm]
    rw [hs, mul_eq_zero, or_iff_right hc0]
  rcases hS _ hmem with h1 | h2
  · exact hne_eval (by rw [Polynomial.eval_mul, (hrep_dot L₁).mp h1, zero_mul])
  · exact hne_eval (by rw [Polynomial.eval_mul, (hrep_dot L₂).mp h2, mul_zero])

private lemma not_exists_pgl_z0_of_three_points {k : Type*} [Field k] {q : ℕ}
    {B : Matrix (Fin 3) (Fin 3) k} {v₀ v₁ v₂ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) (h0 : Projectivization.mk k v₀ hv₀ ∈ hermitianLocus q B)
    (h1 : Projectivization.mk k v₁ hv₁ ∈ hermitianLocus q B)
    (h2 : Projectivization.mk k v₂ hv₂ ∈ hermitianLocus q B)
    (hdet : (Matrix.of ![v₀, v₁, v₂]).det ≠ 0) :
    ¬ ∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus q (planeDegenerateZ0 k) = hermitianLocus q B := by
  rintro ⟨g, hg⟩
  refine not_subset_single_line_of_three_points hv₀ hv₁ hv₂ h0 h1 h2 hdet ?_
  exact pgl_image_contained_in_single_line hg fun x hx ↦ by
    rw [hermitianLocus_def, mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q _),
      hermitianPoly_planeDegenerateZ0, eval_pow, eval_X] at hx
    exact eq_zero_of_pow_eq_zero hx

private lemma not_exists_pgl_z1_of_poly_family {k : Type*} [Field k] [Infinite k] {q d : ℕ}
    (hd : 2 ≤ d) {B : Matrix (Fin 3) (Fin 3) k} (c₀ c₁ c₂ : Fin 3 → k)
    (hbasis : ∀ t : k, ∃ hne : (fun i : Fin 3 ↦ c₀ i + c₁ i * t + c₂ i * t ^ d) ≠ 0,
      Projectivization.mk k (fun i ↦ c₀ i + c₁ i * t + c₂ i * t ^ d) hne ∈ hermitianLocus q B)
    (hdet : (Matrix.of ![c₀, c₁, c₂]).det ≠ 0) :
    ¬ ∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus q (planeDegenerateZ1 k) = hermitianLocus q B := by
  rintro ⟨g, hg⟩
  refine not_subset_two_lines_of_poly_family hd c₀ c₁ c₂ hbasis hdet ?_
  exact pgl_image_contained_in_two_lines hg fun x hx ↦ by
    rw [hermitianLocus_def, mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q _),
      hermitianPoly_planeDegenerateZ1, eval_mul, eval_pow, eval_X, eval_X, mul_eq_zero] at hx
    rcases hx with hx1 | hx0
    · exact Or.inr hx1
    · exact Or.inl (eq_zero_of_pow_eq_zero hx0)

private lemma planeCurveDegenerate_not_pgl_z0_rank2_or_fermat {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) (s : Fin 4) :
    ¬ ∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeDegenerateZ0 k) =
        hermitianLocus (p ^ e) (match s with
          | 0 => normalFormMatrix k 2 0
          | 1 => normalFormMatrix k 2 1
          | 2 => normalFormMatrix k 2 2
          | 3 => 1) := by
  let q := p ^ e
  have hq : 1 < q := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  fin_cases s <;> dsimp only
  · refine not_exists_pgl_z0_of_three_points
      (v₀ := ![1, 0, 0]) (v₁ := ![0, 1, 0]) (v₂ := ![0, 0, 1])
      (fun h ↦ one_ne_zero (congrFun h 0)) (fun h ↦ one_ne_zero (congrFun h 1))
      (fun h ↦ one_ne_zero (congrFun h 2)) ?_ ?_ ?_ (by
        have h1 : Matrix.of ![![(1 : k), 0, 0], ![0, 1, 0], ![0, 0, 1]] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [h1, Matrix.det_one]; exact one_ne_zero) <;>
    · rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
      rw [hermitianPoly_normalFormMatrix_two_zero]
      simp [zero_pow hpe0]
  · refine not_exists_pgl_z0_of_three_points
      (v₀ := ![0, 1, 0]) (v₁ := ![0, 0, 1]) (v₂ := ![1, 1, -1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun h ↦ one_ne_zero (congrFun h 2))
      (fun h ↦ one_ne_zero (congrFun h 0)) ?_ ?_ ?_ (by
        simp [Matrix.det_fin_three]) <;>
    · rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
      rw [hermitianPoly_normalFormMatrix_two_one]
      simp [zero_pow hpe0]
  · obtain ⟨S, hS_card, hS_roots, -⟩ :=
      exists_finset_hermitianPoly_normalFormMatrix_two_two (k := k) p he
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hne⟩ :=
      Finset.one_lt_card.mp (by rw [hS_card]; dsimp [q] at hq; omega)
    refine not_exists_pgl_z0_of_three_points
      (v₀ := ![0, 0, 1]) (v₁ := ![ζ₁, 1, 0]) (v₂ := ![ζ₂, 1, 0])
      (fun h ↦ one_ne_zero (congrFun h 2)) (fun h ↦ one_ne_zero (congrFun h 1))
      (fun h ↦ one_ne_zero (congrFun h 1)) ?_ ?_ ?_ (by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
        exact sub_ne_zero.mpr hne) <;>
    · rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
      rw [hermitianPoly_normalFormMatrix_two_two]
      simp [hS_roots ζ₁ hζ₁, hS_roots ζ₂ hζ₂]
  · obtain ⟨S, hS_card, hS_roots, -⟩ :=
      exists_finset_hermitianPoly_normalFormMatrix_two_two (k := k) p he
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hne⟩ :=
      Finset.one_lt_card.mp (by rw [hS_card]; dsimp [q] at hq; omega)
    have hζ₁0 : ζ₁ ≠ 0 := fun h0 ↦ by
      have hr := hS_roots ζ₁ hζ₁; rw [h0, zero_pow (Nat.succ_ne_zero _)] at hr
      exact one_ne_zero (neg_eq_zero.mp hr.symm)
    refine not_exists_pgl_z0_of_three_points
      (v₀ := ![ζ₁, 1, 0]) (v₁ := ![ζ₂, 1, 0]) (v₂ := ![0, 1, ζ₁])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun h ↦ one_ne_zero (congrFun h 1))
      (fun h ↦ one_ne_zero (congrFun h 1)) ?_ ?_ ?_ (by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        suffices ζ₁ * (ζ₁ - ζ₂) ≠ 0 by convert this using 1; ring
        exact mul_ne_zero hζ₁0 (sub_ne_zero.mpr hne)) <;>
    · rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
      rw [hermitianPoly_one, eval_fermatPoly, Fin.sum_univ_three]
      simp [hS_roots ζ₁ hζ₁, hS_roots ζ₂ hζ₂]

private lemma planeCurveDegenerate_not_pgl_z1_rank2_or_fermat {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) (s : Fin 4) :
    ¬ ∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeDegenerateZ1 k) =
        hermitianLocus (p ^ e) (match s with
          | 0 => normalFormMatrix k 2 0
          | 1 => normalFormMatrix k 2 1
          | 2 => normalFormMatrix k 2 2
          | 3 => 1) := by
  classical
  let q := p ^ e
  have hq : 2 ≤ q := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow he.ne' p)
  fin_cases s <;> dsimp only
  · refine not_exists_pgl_z1_of_poly_family (d := q) hq ![(0 : k), 1, 0] ![1, 0, 0] ![0, 0, -1]
      (fun t ↦ ?_) (by simp [Matrix.det_fin_three])
    have hne : (fun i : Fin 3 ↦ (![(0 : k), 1, 0] i) + ![1, 0, 0] i * t +
        ![0, 0, -1] i * t ^ q) ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; simp at h1
    refine ⟨hne, ?_⟩
    rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
    rw [hermitianPoly_normalFormMatrix_two_zero]
    simp [q]
  · refine not_exists_pgl_z1_of_poly_family (d := q + 1) (by omega)
      ![(0 : k), 1, 0] ![1, 0, 0] ![0, 0, -1] (fun t ↦ ?_) (by simp [Matrix.det_fin_three])
    have hne : (fun i : Fin 3 ↦ (![(0 : k), 1, 0] i) + ![1, 0, 0] i * t +
        ![0, 0, -1] i * t ^ (q + 1)) ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; simp at h1
    refine ⟨hne, ?_⟩
    rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
    rw [hermitianPoly_normalFormMatrix_two_one]
    simp [q]
  · obtain ⟨S, hS_card, hS_roots, -⟩ :=
      exists_finset_hermitianPoly_normalFormMatrix_two_two (k := k) p he
    have hS3 : 3 ≤ S.card := by rw [hS_card]; dsimp only [q] at hq; omega
    rintro ⟨g, hg⟩
    obtain ⟨L₁, L₂, hL₁, hL₂, hcov⟩ := pgl_image_contained_in_two_lines hg fun x hx ↦ by
      rw [hermitianLocus_def, mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q _),
        hermitianPoly_planeDegenerateZ1, eval_mul, eval_pow, eval_X, eval_X, mul_eq_zero] at hx
      rcases hx with hx1 | hx0
      · exact Or.inr hx1
      · exact Or.inl (eq_zero_of_pow_eq_zero hx0)
    let bad (L : Fin 3 → k) : Set k := {ζ | L 2 = 0 ∧ L 0 * ζ + L 1 = 0}
    have hbad_sub (L : Fin 3 → k) (hL : L ≠ 0) : (bad L).Subsingleton := by
      intro ζ₁ h₁ ζ₂ h₂
      have hL0 : L 0 ≠ 0 := fun h0 ↦ hL <| funext fun i ↦ by
        fin_cases i
        · exact h0
        · simpa [h0] using h₁.2
        · exact h₁.1
      have heq : L 0 * ζ₁ = L 0 * ζ₂ := by linear_combination h₁.2 - h₂.2
      exact mul_left_cancel₀ hL0 heq
    let Sgood := S.filter fun ζ ↦
      ¬ (L₁ 2 = 0 ∧ L₁ 0 * ζ + L₁ 1 = 0) ∧ ¬ (L₂ 2 = 0 ∧ L₂ 0 * ζ + L₂ 1 = 0)
    have hS_sub : S.card ≤ Sgood.card + 2 := by
      let S₁ := S.filter fun ζ ↦ L₁ 2 = 0 ∧ L₁ 0 * ζ + L₁ 1 = 0
      let S₂ := S.filter fun ζ ↦ L₂ 2 = 0 ∧ L₂ 0 * ζ + L₂ 1 = 0
      have h1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        hbad_sub L₁ hL₁ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have h2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        hbad_sub L₂ hL₂ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hunion : S ⊆ Sgood ∪ S₁ ∪ S₂ := fun ζ hζ ↦ by
        by_cases hb1 : L₁ 2 = 0 ∧ L₁ 0 * ζ + L₁ 1 = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hζ, hb1⟩))
        · by_cases hb2 : L₂ 2 = 0 ∧ L₂ 0 * ζ + L₂ 1 = 0
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hζ, hb2⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hζ, hb1, hb2⟩))
      have hu1 := Finset.card_union_le (Sgood ∪ S₁) S₂
      have hu2 := Finset.card_union_le Sgood S₁
      have hle := Finset.card_le_card hunion
      omega
    obtain ⟨ζ, hζ_mem⟩ := Finset.card_pos.mp (by omega : 0 < Sgood.card)
    obtain ⟨hζ, hnb1, hnb2⟩ := Finset.mem_filter.mp hζ_mem
    let Q (L : Fin 3 → k) : Polynomial k :=
      Polynomial.C (L 0 * ζ + L 1) + Polynomial.C (L 2) * Polynomial.X
    have hQ1 : Q L₁ ≠ 0 := fun h0 ↦ hnb1 ⟨by
      simpa [Q] using congrArg (fun r : Polynomial k ↦ r.coeff 1) h0, by
      simpa [Q] using congrArg (fun r : Polynomial k ↦ r.coeff 0) h0⟩
    have hQ2 : Q L₂ ≠ 0 := fun h0 ↦ hnb2 ⟨by
      simpa [Q] using congrArg (fun r : Polynomial k ↦ r.coeff 1) h0, by
      simpa [Q] using congrArg (fun r : Polynomial k ↦ r.coeff 0) h0⟩
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Q L₁ * Q L₂).roots.toFinset
    have hprod_ne : (Q L₁ * Q L₂).eval t ≠ 0 := fun hev ↦
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hQ1 hQ2)).mpr hev))
    have hne : ![ζ, 1, t] ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
    have hmem : Projectivization.mk k ![ζ, 1, t] hne ∈
        hermitianLocus (p ^ e) (normalFormMatrix k 2 2) := by
      rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
      rw [hermitianPoly_normalFormMatrix_two_two]
      simp [hS_roots ζ hζ]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp
      (Projectivization.mk k ![ζ, 1, t] hne).mk_rep
    have hc0 : c ≠ 0 := fun h0 ↦
      (Projectivization.mk k ![ζ, 1, t] hne).rep_ne_zero (by rw [← hc, h0, zero_smul])
    have hrep_dot (L : Fin 3 → k) :
        (∑ i : Fin 3, L i * (Projectivization.mk k ![ζ, 1, t] hne).rep i = 0) ↔
          (Q L).eval t = 0 := by
      have hs : (∑ i : Fin 3, L i * (Projectivization.mk k ![ζ, 1, t] hne).rep i) =
          c * (Q L).eval t := by
        rw [← hc, Fin.sum_univ_three]
        simp only [Q, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
      rw [hs, mul_eq_zero, or_iff_right hc0]
    rcases hcov _ hmem with h1 | h2
    · exact hprod_ne (by rw [Polynomial.eval_mul, (hrep_dot L₁).mp h1, zero_mul])
    · exact hprod_ne (by rw [Polynomial.eval_mul, (hrep_dot L₂).mp h2, mul_zero])
  · rintro ⟨g, hg⟩
    obtain ⟨L₁, L₂, hL₁, hL₂, hcov⟩ := pgl_image_contained_in_two_lines hg fun x hx ↦ by
      rw [hermitianLocus_def, mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q _),
        hermitianPoly_planeDegenerateZ1, eval_mul, eval_pow, eval_X, eval_X, mul_eq_zero] at hx
      rcases hx with hx1 | hx0
      · exact Or.inr hx1
      · exact Or.inl (eq_zero_of_pow_eq_zero hx0)
    let P₀ : Polynomial k := Polynomial.X ^ (q + 1) + 1
    let badA : Finset k := P₀.roots.toFinset ∪
      (if L₁ 2 = 0 then { -L₁ 0 / L₁ 1 } else ∅) ∪
      (if L₂ 2 = 0 then { -L₂ 0 / L₂ 1 } else ∅)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset badA
    have ha_root : a ^ (q + 1) + 1 ≠ 0 := fun h0 ↦ ha <|
      Finset.mem_union_left _ <| Finset.mem_union_left _ <| Multiset.mem_toFinset.mpr <|
        (Polynomial.mem_roots
          (Polynomial.monic_X_pow_add_C (1 : k) (Nat.succ_ne_zero q)).ne_zero).mpr
          (by simpa [P₀] using h0)
    have hLa (L : Fin 3 → k) (hL : L ≠ 0)
        (hbad : a ∉ if L 2 = 0 then { -L 0 / L 1 } else (∅ : Finset k)) :
        L 2 ≠ 0 ∨ L 0 + L 1 * a ≠ 0 := by
      by_cases h2 : L 2 = 0
      · right
        simp only [h2, ↓reduceIte, Finset.mem_singleton] at hbad
        intro heq
        have h1 : L 1 ≠ 0 := fun h10 ↦ hL <| funext fun i ↦ by
          fin_cases i
          · simpa [h10] using heq
          · exact h10
          · exact h2
        apply hbad; field_simp; linear_combination heq
      · exact Or.inl h2
    have hL₁_ok := hLa L₁ hL₁ fun hm ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hL₂_ok := hLa L₂ hL₂ fun hm ↦ ha (Finset.mem_union_right _ hm)
    let P : Polynomial k := Polynomial.X ^ (q + 1) + Polynomial.C (a ^ (q + 1) + 1)
    have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C _ (Nat.succ_ne_zero q)
    have hchar : ((q + 1 : ℕ) : k) = 1 := by
      have hp0 : (p : k) = 0 := (CharP.cast_eq_zero_iff k p p).mpr dvd_rfl
      obtain ⟨t, ht⟩ := exists_eq_mul_left_of_dvd (dvd_pow_self p he.ne')
      have hq0 : ((p ^ e : ℕ) : k) = 0 := by rw [ht, Nat.cast_mul, hp0, mul_zero]
      rw [Nat.cast_add, Nat.cast_one, show (q : k) = 0 from hq0, zero_add]
    have hsep : P.Separable := by
      rw [Polynomial.separable_def']
      refine ⟨Polynomial.C (a ^ (q + 1) + 1)⁻¹,
        -Polynomial.C (a ^ (q + 1) + 1)⁻¹ * Polynomial.X, ?_⟩
      have hder : Polynomial.derivative P = Polynomial.X ^ q := by
        dsimp only [P]
        rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          add_zero, Nat.add_sub_cancel, hchar, Polynomial.C_1, one_mul]
      rw [hder]
      have h1 : P = Polynomial.X * Polynomial.X ^ q + Polynomial.C (a ^ (q + 1) + 1) := by
        simp [P, ← pow_succ']
      rw [h1]
      calc Polynomial.C (a ^ (q + 1) + 1)⁻¹ *
              (Polynomial.X * Polynomial.X ^ q + Polynomial.C (a ^ (q + 1) + 1)) +
            -Polynomial.C (a ^ (q + 1) + 1)⁻¹ * Polynomial.X * Polynomial.X ^ q
        _ = Polynomial.C ((a ^ (q + 1) + 1)⁻¹ * (a ^ (q + 1) + 1)) := by
              rw [mul_add, ← Polynomial.C_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ ha_root, Polynomial.C_1]
    have hcard : P.roots.toFinset.card = q + 1 := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_add_C]
    let linRoot (L : Fin 3 → k) : Finset k :=
      if L 2 = 0 then ∅ else { -(L 0 + L 1 * a) / L 2 }
    let Sgood := P.roots.toFinset.filter fun b ↦ b ∉ linRoot L₁ ∧ b ∉ linRoot L₂
    have hcard_good : P.roots.toFinset.card ≤ Sgood.card + 2 := by
      have hunion : P.roots.toFinset ⊆ Sgood ∪ linRoot L₁ ∪ linRoot L₂ := fun b hb ↦ by
        by_cases h1 : b ∈ linRoot L₁
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · by_cases h2 : b ∈ linRoot L₂
          · exact Finset.mem_union_right _ h2
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h1, h2⟩))
      have hlin1 : (linRoot L₁).card ≤ 1 := by dsimp only [linRoot]; split_ifs <;> simp
      have hlin2 : (linRoot L₂).card ≤ 1 := by dsimp only [linRoot]; split_ifs <;> simp
      have hu1 := Finset.card_union_le (Sgood ∪ linRoot L₁) (linRoot L₂)
      have hu2 := Finset.card_union_le Sgood (linRoot L₁)
      have hle := Finset.card_le_card hunion
      omega
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < Sgood.card)
    obtain ⟨hb_rt, hnb1, hnb2⟩ := Finset.mem_filter.mp hb_mem
    have hb_eq : 1 + a ^ (q + 1) + b ^ (q + 1) = 0 := by
      have hrt : Polynomial.IsRoot P b :=
        (Polynomial.mem_roots hP_monic.ne_zero).mp (Multiset.mem_toFinset.mp hb_rt)
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hrt
      linear_combination hrt
    have hne : ![1, a, b] ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hmem : Projectivization.mk k ![1, a, b] hne ∈ hermitianLocus (p ^ e) 1 := by
      rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly (p ^ e) _)]
      rw [hermitianPoly_one, eval_fermatPoly, Fin.sum_univ_three]
      dsimp only [q] at hb_eq
      simpa using hb_eq
    have hne_lin (L : Fin 3 → k) (hLok : L 2 ≠ 0 ∨ L 0 + L 1 * a ≠ 0)
        (hnb : b ∉ linRoot L) : L 0 + L 1 * a + L 2 * b ≠ 0 := by
      intro heq
      rcases hLok with h2 | h01
      · apply hnb; simp only [linRoot, h2, ↓reduceIte, Finset.mem_singleton]
        field_simp; linear_combination heq
      · by_cases h2 : L 2 = 0
        · rw [h2, zero_mul, add_zero] at heq; exact h01 heq
        · apply hnb; simp only [linRoot, h2, ↓reduceIte, Finset.mem_singleton]
          field_simp; linear_combination heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp
      (Projectivization.mk k ![1, a, b] hne).mk_rep
    have hc0 : c ≠ 0 := fun h0 ↦
      (Projectivization.mk k ![1, a, b] hne).rep_ne_zero (by rw [← hc, h0, zero_smul])
    have hrep_dot (L : Fin 3 → k) (hLok : L 2 ≠ 0 ∨ L 0 + L 1 * a ≠ 0) (hnb : b ∉ linRoot L) :
        ∑ i : Fin 3, L i * (Projectivization.mk k ![1, a, b] hne).rep i ≠ 0 := by
      have hs : (∑ i : Fin 3, L i * (Projectivization.mk k ![1, a, b] hne).rep i) =
          c * (L 0 + L 1 * a + L 2 * b) := by
        rw [← hc, Fin.sum_univ_three]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      rw [hs]
      exact mul_ne_zero hc0 (hne_lin L hLok hnb)
    rcases hcov _ hmem with h1 | h2
    · exact hrep_dot L₁ hL₁_ok hnb1 h1
    · exact hrep_dot L₂ hL₂_ok hnb2 h2

/-- The canonical six-element list of plane Hermitian curve matrices
`![Z_0, Z_1, W_0, W_1, W_2, I_3]` (`Thesis.tex:660-664, 682`). -/
def planeCurveDegenerateFamily (k : Type*) [Field k] : Fin 6 → Matrix (Fin 3) (Fin 3) k :=
  ![planeDegenerateZ0 k, planeDegenerateZ1 k, normalFormMatrix k 2 0,
    normalFormMatrix k 2 1, normalFormMatrix k 2 2, 1]

/-- Pairwise non-equivalence under `HermitianEquiv` of the six plane curve classes
`{Z_0, Z_1, X_0, X_1, X_2, X_I}` (Theorem 5.1, Proposition 1.1). -/
theorem planeCurveDegenerateFamily_pairwise_not_hermitianEquiv {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    Set.Pairwise (Set.univ : Set (Fin 6)) fun i j ↦
      ¬ HermitianEquiv (p ^ e)
        (planeCurveDegenerateFamily k i) (planeCurveDegenerateFamily k j) := by
  have hmat : ∀ i : Fin 6, planeCurveDegenerateFamily k i =
      match i with
      | 0 => planeDegenerateZ0 k
      | 1 => planeDegenerateZ1 k
      | 2 => normalFormMatrix k 2 0
      | 3 => normalFormMatrix k 2 1
      | 4 => normalFormMatrix k 2 2
      | 5 => 1 := fun i ↦ by fin_cases i <;> rfl
  have hrk : ∀ i : Fin 6, (planeCurveDegenerateFamily k i).rank =
      match i with
      | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 3 := fun i ↦ by
    fin_cases i
    · exact planeDegenerateZ0_rank k
    · exact planeDegenerateZ1_rank k
    · exact normalFormMatrix_rank (by omega : 0 ≤ 2)
    · exact normalFormMatrix_rank (by omega : 1 ≤ 2)
    · exact normalFormMatrix_rank (by omega : 2 ≤ 2)
    · dsimp [planeCurveDegenerateFamily]; simp
  intro i _ j _ hij hEq
  have hrk_eq := hEq.rank_eq p e
  rw [hrk i, hrk j] at hrk_eq
  rw [hmat i, hmat j] at hEq
  fin_cases i <;> fin_cases j <;> dsimp only at hrk_eq hEq
  all_goals first
    | exact absurd rfl hij
    | contradiction
    | exact not_hermitianEquiv_planeDegenerateZ0_Z1 k (p ^ e) hEq
    | exact not_hermitianEquiv_planeDegenerateZ0_Z1 k (p ^ e) (hermitianEquiv_symm p e hEq)
    | exact normalFormMatrix_not_hermitianEquiv p he (by omega : 0 ≤ 2) (by omega : 1 ≤ 2)
        (by omega) hEq
    | exact normalFormMatrix_not_hermitianEquiv p he (by omega : 0 ≤ 2) (by omega : 2 ≤ 2)
        (by omega) hEq
    | exact normalFormMatrix_not_hermitianEquiv p he (by omega : 1 ≤ 2) (by omega : 0 ≤ 2)
        (by omega) hEq
    | exact normalFormMatrix_not_hermitianEquiv p he (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)
        (by omega) hEq
    | exact normalFormMatrix_not_hermitianEquiv p he (by omega : 2 ≤ 2) (by omega : 0 ≤ 2)
        (by omega) hEq
    | exact normalFormMatrix_not_hermitianEquiv p he (by omega : 2 ≤ 2) (by omega : 1 ≤ 2)
        (by omega) hEq

/-- Pairwise non-equivalence under `PGL_3(k)` of the six plane curve loci
`{Z_0, Z_1, X_0, X_1, X_2, X_I}` (Theorem 5.1, Proposition 1.1). -/
theorem planeCurveDegenerateFamily_pairwise_not_pgl {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    Set.Pairwise (Set.univ : Set (Fin 6)) fun i j ↦
      ¬ ∃ g : Matrix.ProjGenLinGroup (Fin 3) k,
        (fun x ↦ g • x) '' hermitianLocus (p ^ e) (planeCurveDegenerateFamily k i) =
          hermitianLocus (p ^ e) (planeCurveDegenerateFamily k j) := by
  have hq0 : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hsf2 : ∀ s ≤ 2, Squarefree (hermitianPoly (p ^ e) (normalFormMatrix k 2 s)) := fun s hs ↦
    squarefree_hermitianPoly_normalFormMatrix p he (le_refl 2) hs
  have hsfI : Squarefree (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) :=
    squarefree_hermitianPoly_fermat_three p he
  have hmat : ∀ i : Fin 6, planeCurveDegenerateFamily k i =
      match i with
      | 0 => planeDegenerateZ0 k
      | 1 => planeDegenerateZ1 k
      | 2 => normalFormMatrix k 2 0
      | 3 => normalFormMatrix k 2 1
      | 4 => normalFormMatrix k 2 2
      | 5 => 1 := fun i ↦ by fin_cases i <;> rfl
  intro i _ j _ hij hex
  rw [hmat i, hmat j] at hex
  fin_cases i <;> fin_cases j <;> dsimp only at hex
  · exact hij rfl
  · exact not_exists_pgl_image_planeDegenerateZ0_Z1 k hq0 hex
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 0 hex
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 1 hex
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 2 hex
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 3 hex
  · exact not_exists_pgl_image_planeDegenerateZ0_Z1 k hq0 (pgl_image_symm_iff.mp hex)
  · exact hij rfl
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 0 hex
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 1 hex
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 2 hex
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 3 hex
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 0 (pgl_image_symm_iff.mp hex)
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 0 (pgl_image_symm_iff.mp hex)
  · exact hij rfl
  · exact (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he (by omega : 1 ≤ 2)
      (by omega : 1 ≤ 2) (by omega : 0 ≤ 2)).mp hex |> fun h ↦ by omega
  · exact (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he (by omega : 1 ≤ 2)
      (by omega : 2 ≤ 2) (by omega : 0 ≤ 2)).mp hex |> fun h ↦ by omega
  · obtain ⟨g, hg⟩ := hex
    have hEq := hermitianEquiv_of_pgl_image_of_squarefree p he hsfI (hsf2 0 (by omega)) hg
    have hrk := hEq.rank_eq p e
    rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank (by omega : 0 ≤ 2)] at hrk
    omega
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 1 (pgl_image_symm_iff.mp hex)
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 1 (pgl_image_symm_iff.mp hex)
  · exact (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he (by omega : 1 ≤ 2)
      (by omega : 0 ≤ 2) (by omega : 1 ≤ 2)).mp hex |> fun h ↦ by omega
  · exact hij rfl
  · exact (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he (by omega : 1 ≤ 2)
      (by omega : 2 ≤ 2) (by omega : 1 ≤ 2)).mp hex |> fun h ↦ by omega
  · obtain ⟨g, hg⟩ := hex
    have hEq := hermitianEquiv_of_pgl_image_of_squarefree p he hsfI (hsf2 1 (by omega)) hg
    have hrk := hEq.rank_eq p e
    rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank (by omega : 1 ≤ 2)] at hrk
    omega
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 2 (pgl_image_symm_iff.mp hex)
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 2 (pgl_image_symm_iff.mp hex)
  · exact (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he (by omega : 1 ≤ 2)
      (by omega : 0 ≤ 2) (by omega : 2 ≤ 2)).mp hex |> fun h ↦ by omega
  · exact (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he (by omega : 1 ≤ 2)
      (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)).mp hex |> fun h ↦ by omega
  · exact hij rfl
  · obtain ⟨g, hg⟩ := hex
    have hEq := hermitianEquiv_of_pgl_image_of_squarefree p he hsfI (hsf2 2 (by omega)) hg
    have hrk := hEq.rank_eq p e
    rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank (by omega : 2 ≤ 2)] at hrk
    omega
  · exact planeCurveDegenerate_not_pgl_z0_rank2_or_fermat p he 3 (pgl_image_symm_iff.mp hex)
  · exact planeCurveDegenerate_not_pgl_z1_rank2_or_fermat p he 3 (pgl_image_symm_iff.mp hex)
  · obtain ⟨g, hg⟩ := hex
    have hEq := hermitianEquiv_of_pgl_image_of_squarefree p he (hsf2 0 (by omega)) hsfI hg
    have hrk := hEq.rank_eq p e
    rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank (by omega : 0 ≤ 2)] at hrk
    omega
  · obtain ⟨g, hg⟩ := hex
    have hEq := hermitianEquiv_of_pgl_image_of_squarefree p he (hsf2 1 (by omega)) hsfI hg
    have hrk := hEq.rank_eq p e
    rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank (by omega : 1 ≤ 2)] at hrk
    omega
  · obtain ⟨g, hg⟩ := hex
    have hEq := hermitianEquiv_of_pgl_image_of_squarefree p he (hsf2 2 (by omega)) hsfI hg
    have hrk := hEq.rank_eq p e
    rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank (by omega : 2 ≤ 2)] at hrk
    omega
  · exact hij rfl

end PairwiseDistinctnessOfPlaneCurves

section HermitianSubspaceAndClosureIntersection

private noncomputable def linearSubstAlgEquiv' {k : Type*} [Field k] (T : GL (Fin 3) k) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
  AlgEquiv.ofAlgHom (MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k))
    (MvPolynomial.linearSubst ((T⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k))
    (AlgHom.ext fun f ↦ by simp [← MvPolynomial.linearSubst_mul_apply])
    (AlgHom.ext fun f ↦ by simp [← MvPolynomial.linearSubst_mul_apply])

private lemma exists_linearSubst_symm' {k : Type*} [Field k] {F G : MvPolynomial (Fin 3) k}
    (h : ∃ (T : GL (Fin 3) k) (c : kˣ),
      MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F = MvPolynomial.C c.1 * G) :
    ∃ (T : GL (Fin 3) k) (c : kˣ),
      MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) G = MvPolynomial.C c.1 * F := by
  obtain ⟨T, c, h⟩ := h; refine ⟨T⁻¹, c⁻¹, ?_⟩
  have h1 : (linearSubstAlgEquiv' T).symm ((linearSubstAlgEquiv' T) F) =
      (linearSubstAlgEquiv' T).symm (MvPolynomial.C c.1 * G) := congrArg _ h
  rw [AlgEquiv.symm_apply_apply, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq] at h1
  have h2 := congrArg (MvPolynomial.C c⁻¹.1 * ·) h1
  rw [← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul] at h2
  exact h2.symm

private lemma planeCurveForm_rep_mk'' {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    ∃ u : kˣ, planeCurveForm q (Projectivization.mk k ξ hξ).rep =
      MvPolynomial.C u.1 * planeCurveForm q ξ := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp (Projectivization.mk k ξ hξ).mk_rep
  let u : kˣ := Units.mk0 a fun h0 ↦
    (Projectivization.mk k ξ hξ).rep_ne_zero (by rw [← ha, h0, zero_smul])
  refine ⟨u, ?_⟩
  rw [show (Projectivization.mk k ξ hξ).rep = u.1 • ξ from ha.symm,
    map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma irreducible_of_linearSubst_C_mul {k : Type*} [Field k] {F G : MvPolynomial (Fin 3) k}
    (T : GL (Fin 3) k) (c : kˣ)
    (h : MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) F = MvPolynomial.C c.1 * G) :
    Irreducible F ↔ Irreducible G := by
  let φ := linearSubstAlgEquiv' T
  have hF_iff : Irreducible F ↔ Irreducible (φ F) := by
    refine ⟨fun hirr ↦ ⟨fun hu ↦ hirr.not_isUnit (by simpa using hu.map φ.symm.toRingHom),
        fun a b hab ↦ (hirr.isUnit_or_isUnit (by
          simpa using congrArg φ.symm hab : F = φ.symm a * φ.symm b)).elim
          (fun ha ↦ Or.inl (by simpa using ha.map φ.toRingHom))
          (fun hb ↦ Or.inr (by simpa using hb.map φ.toRingHom))⟩,
      fun hirr ↦ ⟨fun hu ↦ hirr.not_isUnit (hu.map φ.toRingHom), fun a b hab ↦
        (hirr.isUnit_or_isUnit (by rw [← map_mul, hab] : φ F = φ a * φ b)).elim
          (fun ha ↦ Or.inl (by simpa using ha.map φ.symm.toRingHom))
          (fun hb ↦ Or.inr (by simpa using hb.map φ.symm.toRingHom))⟩⟩
  have hφF : φ F = MvPolynomial.C c.1 * G := h
  rw [hF_iff, hφF, irreducible_isUnit_mul (c.isUnit.map MvPolynomial.C)]

/-- A point `P ∈ 𝒫` lies in `ℋ = planeCurveHermitianSubspace k q` if and only if its
defining form `planeCurveForm q P.rep` equals `hermitianPoly q A` for some nonzero `3 × 3`
matrix `A` (`Thesis.tex:686`). -/
theorem mem_planeCurveHermitianSubspace_iff_exists_matrix {k : Type*} [Field k] {q : ℕ}
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveHermitianSubspace k q ↔
      ∃ A : Matrix (Fin 3) (Fin 3) k, A ≠ 0 ∧ planeCurveForm q P.rep = hermitianPoly q A := by
  rw [mem_planeCurveHermitianSubspace_iff]
  constructor
  · rintro ⟨Amat, hAmat⟩
    let A : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j ↦ Amat (i, j)
    have hpoly : planeCurveForm q P.rep = hermitianPoly q A := by
      rw [← hAmat, planeCurveForm_hermitianPlaneMap]
    refine ⟨A, fun h0 ↦ P.rep_ne_zero (planeCurveForm_injective q ?_), hpoly⟩
    rw [hpoly, h0, hermitianPoly_zero, map_zero]
  · rintro ⟨A, _, hpoly⟩
    refine ⟨fun ij ↦ A ij.1 ij.2, planeCurveForm_injective q ?_⟩
    rw [planeCurveForm_hermitianPlaneMap]
    exact hpoly.symm

/-- The locus `ℒ_{X_1} ⊆ 𝒫` of plane curves projectively isomorphic to `X_1 : x_0^{q+1} +
x_1^q x_2 = 0` (`Thesis.tex:686`). -/
def planeCurveX1Orbit (k : Type*) [Field k] (q : ℕ) :
    Set (ℙ k (PlaneCurveMonomial q → k)) :=
  { P | ∃ (T : GL (Fin 3) k) (c : kˣ),
    MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q P.rep) =
      MvPolynomial.C c.1 * hermitianPoly q (normalFormMatrix k 2 1) }

/-- Definitional unfolding of `planeCurveX1Orbit`. -/
theorem planeCurveX1Orbit_def (k : Type*) [Field k] (q : ℕ) :
    planeCurveX1Orbit k q =
      { P | ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q P.rep) =
          MvPolynomial.C c.1 * hermitianPoly q (normalFormMatrix k 2 1) } := by rfl

/-- Membership characterization for `planeCurveX1Orbit`. -/
@[simp, grind =]
theorem mem_planeCurveX1Orbit_iff {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveX1Orbit k q ↔
      ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q P.rep) =
          MvPolynomial.C c.1 * hermitianPoly q (normalFormMatrix k 2 1) := Iff.rfl

/-- Symmetric form of membership in `planeCurveX1Orbit`. -/
theorem mem_planeCurveX1Orbit_iff_symm {k : Type*} [Field k] (q : ℕ)
    (P : ℙ k (PlaneCurveMonomial q → k)) :
    P ∈ planeCurveX1Orbit k q ↔
      ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k)
            (hermitianPoly q (normalFormMatrix k 2 1)) =
          MvPolynomial.C c.1 * planeCurveForm q P.rep := by
  rw [mem_planeCurveX1Orbit_iff]; exact ⟨exists_linearSubst_symm', exists_linearSubst_symm'⟩

/-- Homogeneous-coordinate membership for `planeCurveX1Orbit`. -/
theorem mk_mem_planeCurveX1Orbit_iff {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    Projectivization.mk k ξ hξ ∈ planeCurveX1Orbit k q ↔
      ∃ (T : GL (Fin 3) k) (c : kˣ),
        MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k) (planeCurveForm q ξ) =
          MvPolynomial.C c.1 * hermitianPoly q (normalFormMatrix k 2 1) := by
  obtain ⟨ua, hform⟩ := planeCurveForm_rep_mk'' q hξ
  rw [mem_planeCurveX1Orbit_iff, hform]
  refine ⟨fun ⟨T, c, h⟩ ↦ ⟨T, ua⁻¹ * c, ?_⟩, fun ⟨T, c, h⟩ ↦ ⟨T, ua * c, ?_⟩⟩
  · rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq] at h
    have h' := congrArg (MvPolynomial.C ua⁻¹.1 * ·) h
    rwa [← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul,
      ← mul_assoc, ← C_mul, ← Units.val_mul] at h'
  · rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, h,
      ← mul_assoc, ← C_mul, ← Units.val_mul]

/-- Every curve in `ℒ_{X_1}` lies in the Hermitian subspace `ℋ` (`Thesis.tex:686`). -/
theorem planeCurveX1Orbit_subset_hermitianSubspace {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (e : ℕ) :
    planeCurveX1Orbit k (p ^ e) ⊆ planeCurveHermitianSubspace k (p ^ e) := by
  intro P hP
  obtain ⟨T, c, hsub⟩ := (mem_planeCurveX1Orbit_iff_symm (p ^ e) P).mp hP
  have hc_inv : planeCurveForm (p ^ e) P.rep =
      MvPolynomial.C c⁻¹.1 * MvPolynomial.linearSubst (T : Matrix (Fin 3) (Fin 3) k)
        (hermitianPoly (p ^ e) (normalFormMatrix k 2 1)) := by
    rw [hsub, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul]
  rw [linearSubst_hermitianPoly p e, ← hermitianPoly_smul] at hc_inv
  let M : Matrix (Fin 3) (Fin 3) k := c⁻¹.1 •
    ((T : Matrix (Fin 3) (Fin 3) k)ᵀ * normalFormMatrix k 2 1 *
      frobMatrix (p ^ e) (T : Matrix (Fin 3) (Fin 3) k))
  have hpoly : planeCurveForm (p ^ e) P.rep =
      planeCurveForm (p ^ e) (hermitianPlaneMap (p ^ e) fun ij ↦ M ij.1 ij.2) := by
    rw [planeCurveForm_hermitianPlaneMap]; exact hc_inv
  rw [mem_planeCurveHermitianSubspace_iff]
  exact ⟨fun ij ↦ M ij.1 ij.2, (planeCurveForm_injective (p ^ e) hpoly).symm⟩

/-- Every curve in `ℒ_{X_1}` is reduced and irreducible (`ℒ_{X_1} ⊆ ℒ`) (`Thesis.tex:680, 686`). -/
theorem planeCurveX1Orbit_subset_irredReduced {k : Type*} [Field k] (q : ℕ) (hq : 0 < q) :
    planeCurveX1Orbit k q ⊆ planeCurveIrredReducedSet k q := by
  intro P hP
  obtain ⟨T, c, hsub⟩ := (mem_planeCurveX1Orbit_iff q P).mp hP
  have hirr_x1 : Irreducible (hermitianPoly q (normalFormMatrix k 2 1)) :=
    irreducible_hermitianPoly_normalFormMatrix hq (by omega) (by omega) (by decide)
  have hirr : Irreducible (planeCurveForm q P.rep) :=
    (irreducible_of_linearSubst_C_mul T c hsub).mpr hirr_x1
  rw [mem_planeCurveIrredReducedSet_iff]
  exact ⟨hirr, hirr.squarefree⟩

/-- Every curve in `ℒ_{X_1}` is strange (`ℒ_{X_1} ⊆ ℒ_1`) (`Thesis.tex:680, 686`). -/
theorem planeCurveX1Orbit_subset_strangeSet {k : Type*} [Field k] (p : ℕ) [CharP k p] {q : ℕ}
    (hpq : p ∣ q) : planeCurveX1Orbit k q ⊆ planeCurveStrangeSet k q := by
  intro P hP
  obtain ⟨T, c, hsub⟩ := (mem_planeCurveX1Orbit_iff q P).mp hP
  rw [mem_planeCurveStrangeSet_iff,
    ← isStrangePlaneCurve_linearSubst_iff (isHomogeneous_planeCurveForm q P.rep) T,
    hsub, isStrangePlaneCurve_C_mul_iff]
  exact isStrangePlaneCurve_normalFormMatrix_two_one p hpq

/-- `ℒ_*` and `ℒ_1` are disjoint (`X_I` is not strange). -/
theorem disjoint_planeCurveFermatOrbit_planeCurveStrangeSet {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    Disjoint (planeCurveFermatOrbit k (p ^ e)) (planeCurveStrangeSet k (p ^ e)) := by
  rw [Set.disjoint_left]
  intro P hF hS
  obtain ⟨T, c, hsub⟩ := (mem_planeCurveFermatOrbit_iff (p ^ e) P).mp hF
  rw [mem_planeCurveStrangeSet_iff,
    ← isStrangePlaneCurve_linearSubst_iff (isHomogeneous_planeCurveForm (p ^ e) P.rep) T,
    hsub, isStrangePlaneCurve_C_mul_iff] at hS
  exact not_isStrangePlaneCurve_fermat p he hS

/-- `ℒ_*` and `ℒ_{X_1}` are disjoint. -/
theorem disjoint_planeCurveFermatOrbit_planeCurveX1Orbit {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    Disjoint (planeCurveFermatOrbit k (p ^ e)) (planeCurveX1Orbit k (p ^ e)) :=
  (disjoint_planeCurveFermatOrbit_planeCurveStrangeSet p he).mono_right
    (planeCurveX1Orbit_subset_strangeSet p (dvd_pow_self p he.ne'))

/-- Non-vacuity of `ℒ_*` (`X_I ∈ ℒ_*`). -/
theorem exists_mem_planeCurveFermatOrbit {k : Type*} [Field k] (q : ℕ) :
    (planeCurveFermatOrbit k q).Nonempty := by
  let ξ := hermitianPlaneMap q fun ij : Fin 3 × Fin 3 ↦
    (1 : Matrix (Fin 3) (Fin 3) k) ij.1 ij.2
  have hξ : ξ ≠ 0 := fun h0 ↦ by
    have hM : (Matrix.of fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) k) (i, j).1 (i, j).2) = 1 := by
      ext i j; rfl
    have hpoly : hermitianPoly q (1 : Matrix (Fin 3) (Fin 3) k) = 0 := by
      have h0' : planeCurveForm q ξ = 0 := by rw [h0, map_zero]
      dsimp only [ξ] at h0'
      rwa [planeCurveForm_hermitianPlaneMap, hM] at h0'
    have hev := congrArg (eval ![1, 0, 0]) hpoly
    simp [hermitianPoly_one, eval_fermatPoly, Fin.sum_univ_three] at hev
  refine ⟨Projectivization.mk k ξ hξ, ?_⟩
  rw [mk_mem_planeCurveFermatOrbit_iff _ hξ]
  refine ⟨1, 1, ?_⟩
  rw [planeCurveForm_hermitianPlaneMap]
  have hM : (Matrix.of fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) k) (i, j).1 (i, j).2) = 1 := by
    ext i j; rfl
  rw [hM]
  simp [MvPolynomial.linearSubst_one]

/-- Non-vacuity of `ℒ_{X_1}` (`X_1 ∈ ℒ_{X_1}`). -/
theorem exists_mem_planeCurveX1Orbit {k : Type*} [Field k] (q : ℕ) :
    (planeCurveX1Orbit k q).Nonempty := by
  let ξ := hermitianPlaneMap q fun ij : Fin 3 × Fin 3 ↦ normalFormMatrix k 2 1 ij.1 ij.2
  have hξ : ξ ≠ 0 := fun h0 ↦ by
    have hM : (Matrix.of fun i j ↦ normalFormMatrix k 2 1 (i, j).1 (i, j).2) =
        normalFormMatrix k 2 1 := by
      ext i j; rfl
    have hpoly : hermitianPoly q (normalFormMatrix k 2 1) = 0 := by
      have h0' : planeCurveForm q ξ = 0 := by rw [h0, map_zero]
      dsimp only [ξ] at h0'
      rwa [planeCurveForm_hermitianPlaneMap, hM] at h0'
    have hev := congrArg (eval ![1, 0, 0]) hpoly
    simp [hermitianPoly_normalFormMatrix_two_one] at hev
  refine ⟨Projectivization.mk k ξ hξ, ?_⟩
  rw [mk_mem_planeCurveX1Orbit_iff _ hξ]
  refine ⟨1, 1, ?_⟩
  rw [planeCurveForm_hermitianPlaneMap]
  have hM : (Matrix.of fun i j ↦ normalFormMatrix k 2 1 (i, j).1 (i, j).2) =
      normalFormMatrix k 2 1 := by
    ext i j; rfl
  rw [hM]
  simp [MvPolynomial.linearSubst_one]

/-- Exact characterization of `ℋ ∩ ℒ`: a reduced irreducible curve in the Hermitian subspace
`ℋ` belongs either to the `X_I`-orbit `ℒ_*` or to the `X_1`-orbit `ℒ_{X_1}` (`Thesis.tex:686`). -/
theorem planeCurveHermitianSubspace_inter_irredReduced_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    planeCurveHermitianSubspace k (p ^ e) ∩ planeCurveIrredReducedSet k (p ^ e) =
      planeCurveFermatOrbit k (p ^ e) ∪ planeCurveX1Orbit k (p ^ e) := by
  have hq : 1 < p ^ e := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  have hq0 : 0 < p ^ e := lt_trans zero_lt_one hq
  ext P; constructor
  · rintro ⟨hH, hL⟩
    obtain ⟨A, hA0, hpoly⟩ := (mem_planeCurveHermitianSubspace_iff_exists_matrix P).mp hH
    rw [mem_planeCurveIrredReducedSet_iff] at hL
    have hirr : Irreducible (hermitianPoly (p ^ e) A) := by
      rw [← hpoly]; exact hL.1
    by_cases hfull : A.rank = 3
    · left
      have hdet : A.det ≠ 0 := by
        intro h0
        obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hne : Nontrivial (LinearMap.ker A.mulVecLin) :=
          ⟨⟨⟨v, hAv⟩, 0, by simpa [Subtype.ext_iff] using hv0⟩⟩
        have hker : 0 < Module.finrank k (LinearMap.ker A.mulVecLin) := Module.finrank_pos
        have hadd := A.mulVecLin.finrank_range_add_finrank_ker
        rw [Module.finrank_fin_fun] at hadd
        change A.rank + Module.finrank k (LinearMap.ker A.mulVecLin) = 3 at hadd
        omega
      obtain ⟨T, hT⟩ :=
        (hermitianEquiv_iff _ _ _).mp (exists_hermitianEquiv_one_of_det_ne_zero p he hdet)
      rw [mem_planeCurveFermatOrbit_iff]; refine ⟨T, 1, ?_⟩
      rw [hpoly, linearSubst_hermitianPoly p e, hT]; simp
    · have hlt : A.rank < 3 := by
        have hle : A.rank ≤ 3 := by simpa using A.rank_le_card_height
        omega
      rcases theoinplane p he hA0 hlt with ⟨_, h0 | h1⟩ | ⟨_, h0 | h1 | h2⟩
      · obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp h0
        have hirr0 : Irreducible (hermitianPoly (p ^ e) (planeDegenerateZ0 k)) :=
          (irreducible_of_linearSubst_C_mul T 1 (by
            rw [linearSubst_hermitianPoly p e, hT]; simp)).mp hirr
        exact (not_irreducible_hermitianPoly_planeDegenerateZ0 k hq0 hirr0).elim
      · obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp h1
        have hirr1 : Irreducible (hermitianPoly (p ^ e) (planeDegenerateZ1 k)) :=
          (irreducible_of_linearSubst_C_mul T 1 (by
            rw [linearSubst_hermitianPoly p e, hT]; simp)).mp hirr
        exact (not_irreducible_hermitianPoly_planeDegenerateZ1 k hq0 hirr1).elim
      · obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp h0
        have hirr0 : Irreducible (hermitianPoly (p ^ e) (normalFormMatrix k 2 0)) :=
          (irreducible_of_linearSubst_C_mul T 1 (by
            rw [linearSubst_hermitianPoly p e, hT]; simp)).mp hirr
        exact (not_irreducible_hermitianPoly_normalFormMatrix_two_zero k hq0 hirr0).elim
      · right
        obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp h1
        rw [mem_planeCurveX1Orbit_iff]; refine ⟨T, 1, ?_⟩
        rw [hpoly, linearSubst_hermitianPoly p e, hT]; simp
      · obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp h2
        have hirr2 : Irreducible (hermitianPoly (p ^ e) (normalFormMatrix k 2 2)) :=
          (irreducible_of_linearSubst_C_mul T 1 (by
            rw [linearSubst_hermitianPoly p e, hT]; simp)).mp hirr
        exact (not_irreducible_hermitianPoly_normalFormMatrix_two_two k hq0 hirr2).elim
  · rintro (hF | hX1)
    · exact ⟨planeCurveFermatOrbit_subset_hermitianSubspace p e hF,
        planeCurveFermatOrbit_subset_irredReduced p he hF⟩
    · exact ⟨planeCurveX1Orbit_subset_hermitianSubspace p e hX1,
        planeCurveX1Orbit_subset_irredReduced (p ^ e) hq0 hX1⟩

/-- **Closure of `ℒ_*` in `ℒ` (`Thesis.tex:686`)** (ambient intersection form): over an
algebraically closed field `k` of characteristic `p > 0` (`q = p ^ e`, `0 < e`),
`closure ℒ_* ∩ ℒ = ℒ_* ∪ ℒ_{X_1}`. -/
theorem closure_projZariski_planeCurveFermatOrbit_inter_irredReduced {k : Type*} [Field k]
    [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    @closure (ℙ k (PlaneCurveMonomial (p ^ e) → k))
        (Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e)))
        (planeCurveFermatOrbit k (p ^ e)) ∩
      planeCurveIrredReducedSet k (p ^ e) =
      planeCurveFermatOrbit k (p ^ e) ∪ planeCurveX1Orbit k (p ^ e) := by
  rw [closure_projZariski_planeCurveFermatOrbit p he,
    planeCurveHermitianSubspace_inter_irredReduced_eq p he]

/-- **Closure of `ℒ_*` in `ℒ` (`Thesis.tex:686`)** (subspace topology form): inside the
Zariski-open subspace `ℒ = planeCurveIrredReducedSet k (p ^ e)` of `𝒫`, the closure of `ℒ_*`
consists of curves projectively isomorphic to `X_I` or to `X_1`. -/
theorem closure_subspace_planeCurveFermatOrbit {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    let _ : TopologicalSpace (ℙ k (PlaneCurveMonomial (p ^ e) → k)) :=
      Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e))
    Subtype.val ''
        closure (Subtype.val ⁻¹' planeCurveFermatOrbit k (p ^ e) :
          Set (planeCurveIrredReducedSet k (p ^ e))) =
      planeCurveFermatOrbit k (p ^ e) ∪ planeCurveX1Orbit k (p ^ e) := by
  intro _
  have him : (Subtype.val : planeCurveIrredReducedSet k (p ^ e) → _) ''
      (Subtype.val ⁻¹' planeCurveFermatOrbit k (p ^ e)) = planeCurveFermatOrbit k (p ^ e) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left]
    exact planeCurveFermatOrbit_subset_irredReduced p he
  rw [← closure_projZariski_planeCurveFermatOrbit_inter_irredReduced p he]
  ext P
  simp only [Set.mem_image, Set.mem_inter_iff, Subtype.exists, exists_and_right,
    exists_eq_right, closure_subtype, him]
  exact ⟨fun ⟨hL, hcl⟩ ↦ ⟨hcl, hL⟩, fun ⟨hcl, hL⟩ ↦ ⟨hL, hcl⟩⟩

/-- **Intersection of `closure_ℒ(ℒ_*)` and `ℒ_1` (`Thesis.tex:686`)** (ambient intersection
form): `(closure ℒ_* ∩ ℒ) ∩ ℒ_1 = ℒ_{X_1}`. -/
theorem closure_projZariski_planeCurveFermatOrbit_inter_irredReduced_inter_strange {k : Type*}
    [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    (@closure (ℙ k (PlaneCurveMonomial (p ^ e) → k))
        (Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e)))
        (planeCurveFermatOrbit k (p ^ e)) ∩
      planeCurveIrredReducedSet k (p ^ e)) ∩
      planeCurveStrangeSet k (p ^ e) =
      planeCurveX1Orbit k (p ^ e) := by
  rw [closure_projZariski_planeCurveFermatOrbit_inter_irredReduced p he,
    Set.union_inter_distrib_right,
    (disjoint_planeCurveFermatOrbit_planeCurveStrangeSet p he).inter_eq, Set.empty_union,
    Set.inter_eq_left.mpr (planeCurveX1Orbit_subset_strangeSet p (dvd_pow_self p he.ne'))]

/-- **Intersection of `closure_ℒ(ℒ_*)` and `ℒ_1` (`Thesis.tex:686`)** (subspace topology
form): the intersection of the closure of `ℒ_*` in `ℒ` with the strange locus `ℒ_1` equals
`ℒ_{X_1}`. -/
theorem closure_subspace_planeCurveFermatOrbit_inter_strange {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    let _ : TopologicalSpace (ℙ k (PlaneCurveMonomial (p ^ e) → k)) :=
      Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e))
    Subtype.val ''
        (closure (Subtype.val ⁻¹' planeCurveFermatOrbit k (p ^ e) :
            Set (planeCurveIrredReducedSet k (p ^ e))) ∩
          Subtype.val ⁻¹' planeCurveStrangeSet k (p ^ e)) =
      planeCurveX1Orbit k (p ^ e) := by
  intro _
  have him : (Subtype.val : planeCurveIrredReducedSet k (p ^ e) → _) ''
      (Subtype.val ⁻¹' planeCurveFermatOrbit k (p ^ e)) = planeCurveFermatOrbit k (p ^ e) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left]
    exact planeCurveFermatOrbit_subset_irredReduced p he
  ext P
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Subtype.exists, exists_and_right,
    exists_eq_right, closure_subtype, him]
  constructor
  · rintro ⟨⟨hL, hcl⟩, hS⟩
    have hmem : P ∈ planeCurveFermatOrbit k (p ^ e) ∪ planeCurveX1Orbit k (p ^ e) := by
      rw [← closure_projZariski_planeCurveFermatOrbit_inter_irredReduced p he]
      exact ⟨hcl, hL⟩
    rcases hmem with hF | hX1
    · exact ((Set.disjoint_left.mp (disjoint_planeCurveFermatOrbit_planeCurveStrangeSet p he))
        hF hS).elim
    · exact hX1
  · intro hX1
    have hL := planeCurveX1Orbit_subset_irredReduced (p ^ e)
      (Nat.pow_pos (Fact.out : p.Prime).pos) hX1
    have hcl : P ∈ @closure (ℙ k (PlaneCurveMonomial (p ^ e) → k))
        (Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e)))
        (planeCurveFermatOrbit k (p ^ e)) := by
      have hmem : P ∈ @closure (ℙ k (PlaneCurveMonomial (p ^ e) → k))
          (Projectivization.projZariskiTopology k (PlaneCurveMonomial (p ^ e)))
          (planeCurveFermatOrbit k (p ^ e)) ∩ planeCurveIrredReducedSet k (p ^ e) := by
        rw [closure_projZariski_planeCurveFermatOrbit_inter_irredReduced p he]
        exact Or.inr hX1
      exact hmem.1
    exact ⟨⟨hL, hcl⟩, planeCurveX1Orbit_subset_strangeSet p (dvd_pow_self p he.ne') hX1⟩

end HermitianSubspaceAndClosureIntersection

end Papers.arxiv_1604_01936
