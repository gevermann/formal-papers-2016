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

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_1604_01936.MatrixReduction

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generic Rank-`n` Locus and Corollary 1.3 (`arXiv:1604.01936`)

This module formalizes the Zariski irreducibility of `{A ∈ M_{n+1}(k) | rank(A) = n}` and
Corollary 1.3 (`Thesis.tex:74-76, 578`) of Thanh Hoai Hoang, *"Degeneration of Fermat
hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.rankNMatrices`:
  the locus `{A ∈ M_{n+1}(k) | rank(A) = n}` in `(Fin (n + 1) × Fin (n + 1)) → k`.
- `Papers.arxiv_1604_01936.isIrreducible_affineZariski_rankNMatrices`:
  Zariski irreducibility of `rankNMatrices k n` over an infinite field `k`.
- `Papers.arxiv_1604_01936.rankNGenericLocus`:
  the generic subset of rank-`n` matrices Hermitian-congruent to `W_{n-1}`.
- `Papers.arxiv_1604_01936.corollary1_general_rank_n`:
  Corollary 1.3, proving that `rankNGenericLocus` cuts out a nonempty, Zariski-open,
  and Zariski-dense subset inside `rankNMatrices k n`.
-/

public section

namespace Papers.arxiv_1604_01936

open AlgebraicGeometry MvPolynomial
open scoped Matrix

section Corollary1GenericRankN

/-- The subset `rankNMatrices k n` of `(n + 1) × (n + 1)` matrices of rank `n`, viewed in the
coordinate space `(Fin (n + 1) × Fin (n + 1)) → k` (Corollary 1.3, `Thesis.tex:75`). -/
def rankNMatrices (k : Type*) [Field k] (n : ℕ) :
    Set ((Fin (n + 1) × Fin (n + 1)) → k) :=
  { M | (Matrix.of fun i j ↦ M (i, j)).rank = n }

/-- Definitional unfolding of `rankNMatrices`. -/
theorem rankNMatrices_def (k : Type*) [Field k] (n : ℕ) :
    rankNMatrices k n = { M | (Matrix.of fun i j ↦ M (i, j)).rank = n } := by rfl

/-- Membership characterization of `rankNMatrices`. -/
@[simp, grind =]
theorem mem_rankNMatrices_iff {k : Type*} [Field k] {n : ℕ}
    (M : (Fin (n + 1) × Fin (n + 1)) → k) :
    M ∈ rankNMatrices k n ↔ (Matrix.of fun i j ↦ M (i, j)).rank = n := Iff.rfl

private lemma adjugate_ne_zero_iff_le_rank {k : Type*} [Field k] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : A.adjugate ≠ 0 ↔ n ≤ A.rank := by
  let r := A.rank
  have hr_eq : A.rank = r := rfl
  obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm A
  have hA_eq : A = (uX⁻¹.1) * Matrix.rankNormalForm k (n + 1) (n + 1) r * (uY⁻¹.1) := by
    rw [← hr_eq, ← hXY]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have h_adj : A.adjugate =
      (uY⁻¹.1).adjugate * (Matrix.rankNormalForm k (n + 1) (n + 1) r).adjugate *
        (uX⁻¹.1).adjugate := by
    rw [hA_eq, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
  have hdetX : IsUnit (uX⁻¹.1).det :=
    ⟨⟨(uX⁻¹.1).det, uX.1.det, by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one],
      by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩, rfl⟩
  have hdetY : IsUnit (uY⁻¹.1).det :=
    ⟨⟨(uY⁻¹.1).det, uY.1.det, by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one],
      by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩, rfl⟩
  have hux : IsUnit (uX⁻¹.1).adjugate := by
    refine ⟨⟨(uX⁻¹.1).adjugate, (uX⁻¹.1).det⁻¹ • uX⁻¹.1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdetX.ne_zero,
        one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdetX.ne_zero,
        one_smul]
  have huy : IsUnit (uY⁻¹.1).adjugate := by
    refine ⟨⟨(uY⁻¹.1).adjugate, (uY⁻¹.1).det⁻¹ • uY⁻¹.1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdetY.ne_zero,
        one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdetY.ne_zero,
        one_smul]
  have hiff : A.adjugate ≠ 0 ↔ (Matrix.rankNormalForm k (n + 1) (n + 1) r).adjugate ≠ 0 := by
    rw [h_adj]
    constructor
    · intro h h0; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h; exact h rfl
    · intro h h0; apply h
      have h1 := congrArg (fun M ↦ huy.unit⁻¹.1 * M * hux.unit⁻¹.1) h0
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, huy.val_inv_mul, Matrix.one_mul,
        Matrix.mul_assoc, hux.mul_val_inv, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h1
      exact h1
  rw [hiff, hr_eq]
  rcases le_or_gt n r with hge | hlt
  · rw [iff_true_intro hge, iff_true]
    rcases Nat.eq_or_lt_of_le hge with h_eq | h_gt
    · intro h0
      have hent := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        M (Fin.last n) (Fin.last n)) h0
      rw [Matrix.adjugate_apply, Matrix.zero_apply] at hent
      have hid : (Matrix.rankNormalForm k (n + 1) (n + 1) r).updateRow (Fin.last n)
          (Pi.single (Fin.last n) (1 : k)) = 1 := by
        ext i j; rw [Matrix.updateRow_apply, Matrix.one_apply]
        by_cases hi : i = Fin.last n
        · subst hi; simp [Pi.single_apply, eq_comm]
        · have hi_lt : (i : ℕ) < n := by
            have := i.isLt; have := Fin.val_ne_of_ne hi; simp at this; omega
          rw [ite_eq_right hi, Matrix.rankNormalForm_apply, ← h_eq]
          by_cases hij : i = j
          · subst hij; simp [hi_lt]
          · simp [hij, Fin.val_ne_of_ne hij]
      rw [hid, Matrix.det_one] at hent
      exact one_ne_zero hent
    · have hfull : r = n + 1 := by
        have := Matrix.rank_le_height A; omega
      have hnf : Matrix.rankNormalForm k (n + 1) (n + 1) r = 1 := by
        ext i j; rw [hfull, Matrix.rankNormalForm_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [Nat.lt_succ_iff.mp i.isLt]
        · simp [hij, Fin.val_ne_of_ne hij]
      rw [hnf, Matrix.adjugate_one]
      exact one_ne_zero
  · rw [iff_false_intro (Nat.not_le.mpr hlt), iff_false, not_not]
    ext i j; rw [Matrix.adjugate_apply]
    let r₀ : Fin (n + 1) := if (j : ℕ) = n then ⟨r, by omega⟩ else Fin.last n
    have hr₀_ne : r₀ ≠ j := by
      dsimp only [r₀]; split_ifs with hj
      · intro h; rw [← h] at hj; dsimp at hj; omega
      · intro h; apply hj; simpa using congrArg Fin.val h.symm
    refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun c ↦ ?_
    rw [Matrix.updateRow_apply, ite_eq_right hr₀_ne, Matrix.rankNormalForm_apply]
    by_cases hj : (j : ℕ) = n
    · have hr0 : r₀ = ⟨r, by omega⟩ := ite_eq_left hj
      rw [hr0]
      exact ite_eq_right fun h ↦ (lt_irrefl r h.2)
    · have hr0 : r₀ = Fin.last n := ite_eq_right hj
      rw [hr0]
      exact ite_eq_right fun h ↦ by simp only [Fin.val_last] at h; omega

/-- Over an infinite field `k` (in particular, any algebraically closed field), `rankNMatrices k n`
is irreducible in `affineZariskiTopology k (Fin (n + 1) × Fin (n + 1))`. -/
theorem isIrreducible_affineZariski_rankNMatrices {k : Type*} [Field k] [Infinite k] (n : ℕ) :
    @IsIrreducible ((Fin (n + 1) × Fin (n + 1)) → k)
      (affineZariskiTopology k (Fin (n + 1) × Fin (n + 1))) (rankNMatrices k n) := by
  let _ : TopologicalSpace ((Fin (n + 1) × Fin (n + 1)) → k) :=
    affineZariskiTopology k (Fin (n + 1) × Fin (n + 1))
  let _ : TopologicalSpace (((Fin (n + 1) × Fin n) ⊕ (Fin n × Fin (n + 1))) → k) :=
    affineZariskiTopology k ((Fin (n + 1) × Fin n) ⊕ (Fin n × Fin (n + 1)))
  let P : (Fin (n + 1) × Fin (n + 1)) →
      MvPolynomial ((Fin (n + 1) × Fin n) ⊕ (Fin n × Fin (n + 1))) k :=
    fun ij ↦ ∑ r : Fin n, MvPolynomial.X (Sum.inl (ij.1, r)) * MvPolynomial.X (Sum.inr (r, ij.2))
  have hrange : ((fun u ij ↦ aeval u (P ij)) '' Set.univ) =
      { M : (Fin (n + 1) × Fin (n + 1)) → k | (Matrix.of fun i j ↦ M (i, j)).rank ≤ n } := by
    ext M; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [Matrix.rank_le_iff_exists_eq_mul]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨Matrix.of fun i r ↦ u (Sum.inl (i, r)), Matrix.of fun r j ↦ u (Sum.inr (r, j)), ?_⟩
      ext i j; simp [P, Matrix.mul_apply]
    · rintro ⟨B, C, hBC⟩
      refine ⟨Sum.elim (fun p ↦ B p.1 p.2) (fun p ↦ C p.1 p.2), funext fun ⟨i, j⟩ ↦ ?_⟩
      have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ A i j) hBC
      simpa [P, Matrix.mul_apply] using hent.symm
  have hirr_le : IsIrreducible
      { M : (Fin (n + 1) × Fin (n + 1)) → k | (Matrix.of fun i j ↦ M (i, j)).rank ≤ n } := by
    rw [← hrange]
    exact isIrreducible_affineZariski_image_poly P isIrreducible_affineZariski_univ
  let adjPoly : (Fin (n + 1) × Fin (n + 1)) →
      MvPolynomial (Fin (n + 1) × Fin (n + 1)) k := fun rc ↦
    (Matrix.of fun i j : Fin (n + 1) ↦
      (MvPolynomial.X (i, j) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) k)).adjugate rc.1 rc.2
  have hadj_eval (M : (Fin (n + 1) × Fin (n + 1)) → k) (rc : Fin (n + 1) × Fin (n + 1)) :
      aeval M (adjPoly rc) = (Matrix.of fun i j ↦ M (i, j)).adjugate rc.1 rc.2 := by
    have hmap : (aeval M).mapMatrix
        (Matrix.of fun i j : Fin (n + 1) ↦
          (MvPolynomial.X (i, j) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) k)) =
        Matrix.of fun i j ↦ M (i, j) := by
      ext i j; simp
    have h := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ X rc.1 rc.2)
      ((aeval M).map_adjugate
        (Matrix.of fun i j ↦ (MvPolynomial.X (i, j) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) k)))
    simpa [adjPoly, hmap] using h
  let U : Set ((Fin (n + 1) × Fin (n + 1)) → k) :=
    { M | (Matrix.of fun i j ↦ M (i, j)).adjugate ≠ 0 }
  have hU_open : IsOpen U := by
    rw [isOpen_affineZariski_iff]
    refine ⟨Ideal.span (Set.range adjPoly), ?_⟩
    ext M
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, U, MvPolynomial.zeroLocus_span,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, hadj_eval, not_not]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ h (i, j), fun h rc ↦ congrFun (congrFun h rc.1) rc.2⟩
  have hrank_eq_inter : rankNMatrices k n =
      { M : (Fin (n + 1) × Fin (n + 1)) → k | (Matrix.of fun i j ↦ M (i, j)).rank ≤ n } ∩ U := by
    ext M; simp only [mem_rankNMatrices_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, U,
      adjugate_ne_zero_iff_le_rank]
    omega
  have hne : ({ M : (Fin (n + 1) × Fin (n + 1)) → k |
      (Matrix.of fun i j ↦ M (i, j)).rank ≤ n } ∩ U).Nonempty := by
    rw [← hrank_eq_inter]
    refine ⟨fun p ↦ normalFormMatrix k n n p.1 p.2, ?_⟩
    rw [mem_rankNMatrices_iff]
    exact normalFormMatrix_rank (le_refl n)
  rw [hrank_eq_inter]
  exact isIrreducible_affineZariski_inter_open hirr_le hU_open hne

private noncomputable def adjFrobPair {k : Type*} [CommRing k] (q : ℕ) {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (r₀ c₀ : Fin (n + 1)) : k :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    A.adjugate i c₀ * (A i j) ^ q * (A.adjugate r₀ j) ^ (q ^ 2)

private lemma exists_adjFrobPair_ne_zero_iff_hermitianEquiv_sub_one {k : Type*} [Field k]
    [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hrank : A.rank = n) :
    (∃ r₀ c₀ : Fin (n + 1), adjFrobPair (p ^ e) A r₀ c₀ ≠ 0) ↔
      HermitianEquiv (p ^ e) A (normalFormMatrix k n (n - 1)) := by
  let q := p ^ e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  have hadj : ∀ (r₀ c₀ : Fin (n + 1)) (s : ℕ) (hs : s ≤ n) (T : GL (Fin (n + 1)) k),
      (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * A *
        frobMatrix q (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = normalFormMatrix k n s →
      (∃ c₁ : k, A.adjugate.col c₀ = c₁ • ((frobMatrix q (T : Matrix (Fin (n + 1))
          (Fin (n + 1)) k)).col (Fin.last n))) ∧
      (∃ c₂ : k, (A.adjugate r₀) = c₂ • ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k).col
          ⟨s, Nat.lt_succ_of_le hs⟩)) ∧
      (adjFrobPair q A r₀ c₀ ≠ 0 ↔
        A.adjugate.col c₀ ≠ 0 ∧ A.adjugate r₀ ≠ 0 ∧ s = n - 1) := by
    intro r₀ c₀ s hs T hT
    have hmul_adj : A *ᵥ A.adjugate.col c₀ = 0 := by
      ext i
      have hmul := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ M i c₀)
        (Matrix.mul_adjugate A)
      have hdet0 : A.det = 0 := by
        by_contra hd; have := Matrix.rank_of_det_ne_zero hd
        rw [Fintype.card_fin] at this; omega
      simpa [hdet0, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
    let TqGL : GL (Fin (n + 1)) k := frobGL p e T
    have hcoe : (TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
        frobMatrix q (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := coe_frobGL p e T
    have hTq_col : normalFormMatrix k n s *ᵥ
        (((TqGL⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
          A.adjugate.col c₀) = 0 := by
      have h1 : normalFormMatrix k n s *ᵥ
          (((TqGL⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
            A.adjugate.col c₀) =
          (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *ᵥ (A *ᵥ A.adjugate.col c₀) := by
        calc normalFormMatrix k n s *ᵥ
            (((TqGL⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
              A.adjugate.col c₀)
          _ = (((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * A) *
              ((TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
                ((TqGL⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k))) *ᵥ
              A.adjugate.col c₀ := by
            rw [← hT, ← hcoe, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * A) *ᵥ A.adjugate.col c₀ := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
          _ = (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *ᵥ (A *ᵥ A.adjugate.col c₀) := by
            rw [Matrix.mulVec_mulVec]
      rw [h1, hmul_adj, Matrix.mulVec_zero]
    have hlast_c : ∃ c₁ : k, A.adjugate.col c₀ =
        c₁ • ((TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k).col (Fin.last n)) := by
      let y := ((TqGL⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
        A.adjugate.col c₀
      have hy0 := (normalFormMatrix_mulVec_eq_zero_iff hs y).mp hTq_col
      refine ⟨y (Fin.last n), ?_⟩
      have hy_eq : y = y (Fin.last n) • Pi.single (Fin.last n) (1 : k) := by
        ext j; by_cases hj : (j : ℕ) < n
        · simp [hy0 j hj, show j ≠ Fin.last n from fun h ↦ by simp [h] at hj]
        · have hj' : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
          subst hj'; simp
      have hinv := congrArg ((TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ ·) hy_eq
      change ((TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
          (((TqGL⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
            A.adjugate.col c₀)) = _ at hinv
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
      simpa [Matrix.mulVec_single_one] using hinv
    have hadj_mul : (Aᵀ) *ᵥ (A.adjugate r₀) = 0 := by
      ext j
      have hmul := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ M r₀ j)
        (Matrix.adjugate_mul A)
      have hdet0 : A.det = 0 := by
        by_contra hd; have := Matrix.rank_of_det_ne_zero hd
        rw [Fintype.card_fin] at this; omega
      simpa [hdet0, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul
    have hWT_col : (normalFormMatrix k n s)ᵀ *ᵥ
        (((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
          (A.adjugate r₀)) = 0 := by
      have h1 : (normalFormMatrix k n s)ᵀ *ᵥ
          (((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
            (A.adjugate r₀)) =
          (TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *ᵥ ((Aᵀ) *ᵥ (A.adjugate r₀)) := by
        calc (normalFormMatrix k n s)ᵀ *ᵥ
            (((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
              (A.adjugate r₀))
          _ = ((frobMatrix q (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k))ᵀ * Aᵀ *
              ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
                ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k))) *ᵥ
              (A.adjugate r₀) := by
            rw [← hT, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec]
            simp only [Matrix.mul_assoc]
          _ = ((TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * Aᵀ) *ᵥ (A.adjugate r₀) := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one, hcoe]
          _ = (TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *ᵥ ((Aᵀ) *ᵥ (A.adjugate r₀)) := by
            rw [Matrix.mulVec_mulVec]
      rw [h1, hadj_mul, Matrix.mulVec_zero]
    have hrow_r : ∃ c₂ : k, A.adjugate r₀ =
        c₂ • ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k).col ⟨s, Nat.lt_succ_of_le hs⟩) := by
      let z := ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
        (A.adjugate r₀)
      have hz0 : ∀ i : Fin (n + 1), i ≠ ⟨s, Nat.lt_succ_of_le hs⟩ → z i = 0 := by
        intro i hi
        by_cases his : (i : ℕ) < s
        · have hi_eq := congrFun hWT_col i
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hi_eq
          rw [Finset.sum_eq_single i] at hi_eq
          · have hnorm : normalFormMatrix k n s i i = 1 := by
              simp [normalFormMatrix_apply, his]
            rw [hnorm, one_mul] at hi_eq
            exact hi_eq
          · intro x _ hxi
            have hx_val : normalFormMatrix k n s x i = 0 := by
              rw [normalFormMatrix_apply]
              by_cases hxs : (x : ℕ) < s
              · simp [hxs, hxi]
              · rw [ite_eq_right hxs, ite_eq_right]
                rintro ⟨_, hx_eq⟩; omega
            rw [hx_val, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · have his' : s < (i : ℕ) := by
            have hne : (i : ℕ) ≠ s := fun h ↦ hi (Fin.ext h)
            omega
          let i' : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩
          have hi_eq := congrFun hWT_col i'
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hi_eq
          rw [Finset.sum_eq_single i] at hi_eq
          · have hnorm : normalFormMatrix k n s i i' = 1 := by
              rw [normalFormMatrix_apply, ite_eq_right (by omega : ¬ (i : ℕ) < s),
                ite_eq_left ⟨by dsimp [i']; omega, by dsimp [i']; omega⟩]
            rw [hnorm, one_mul] at hi_eq
            exact hi_eq
          · intro x _ hxi
            have hx_val : normalFormMatrix k n s x i' = 0 := by
              rw [normalFormMatrix_apply]
              by_cases hxs : (x : ℕ) < s
              · rw [ite_eq_left hxs, ite_eq_right]
                intro h; subst h; dsimp [i'] at hxs; omega
              · rw [ite_eq_right hxs, ite_eq_right]
                rintro ⟨_, hx_eq⟩; apply hxi; ext; dsimp [i'] at hx_eq; omega
            rw [hx_val, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      refine ⟨z ⟨s, Nat.lt_succ_of_le hs⟩, ?_⟩
      have hz_eq : z = z ⟨s, Nat.lt_succ_of_le hs⟩ •
          Pi.single ⟨s, Nat.lt_succ_of_le hs⟩ (1 : k) := by
        ext j; by_cases hj : j = ⟨s, Nat.lt_succ_of_le hs⟩
        · subst hj; simp
        · simp [hz0 j hj, hj]
      have hinv := congrArg ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ ·) hz_eq
      change (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
          (((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *ᵥ
            A.adjugate r₀) = _ at hinv
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
      simpa [Matrix.mulVec_single_one] using hinv
    obtain ⟨c₁, hc₁⟩ := hlast_c
    obtain ⟨c₂, hc₂⟩ := hrow_r
    refine ⟨⟨c₁, by simpa [hcoe] using hc₁⟩, ⟨c₂, hc₂⟩, ?_⟩
    have hcalc : adjFrobPair q A r₀ c₀ =
        c₁ * c₂ ^ (q ^ 2) *
          (normalFormMatrix k n s (Fin.last n) ⟨s, Nat.lt_succ_of_le hs⟩) ^ q := by
      have hcol_T : ∀ j : Fin (n + 1), A.adjugate r₀ j =
          c₂ * (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) j ⟨s, Nat.lt_succ_of_le hs⟩ :=
        fun j ↦ by simpa [Matrix.col_apply] using congrFun hc₂ j
      have hcol_c : ∀ i : Fin (n + 1), A.adjugate i c₀ =
          c₁ * (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i (Fin.last n) ^ q :=
        fun i ↦ by simpa [hcoe, frobMatrix_apply, Matrix.col_apply] using congrFun hc₁ i
      have hT_pow : (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * A *
          frobMatrix q (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = normalFormMatrix k n s →
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i (Fin.last n) ^ q) * (A i j) ^ q *
              ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) j
                ⟨s, Nat.lt_succ_of_le hs⟩) ^ (q ^ 2)) =
            (normalFormMatrix k n s (Fin.last n) ⟨s, Nat.lt_succ_of_le hs⟩) ^ q := by
        intro hT'
        have hent := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
          M (Fin.last n) ⟨s, Nat.lt_succ_of_le hs⟩) hT'
        rw [hermitianConj_apply] at hent
        have hpow := congrArg (iterateFrobenius k p e) hent
        simp only [iterateFrobenius_def, map_sum, map_mul] at hpow
        dsimp only [q] at hpow ⊢
        rw [← hpow]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow_mul : ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) j
              ⟨s, Nat.lt_succ_of_le hs⟩ ^ (p ^ e)) ^ (p ^ e) =
            (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) j
              ⟨s, Nat.lt_succ_of_le hs⟩ ^ ((p ^ e) ^ 2) := by
          rw [← pow_mul, sq]
        rw [← mul_assoc, hpow_mul]
      have hsum_eq : adjFrobPair q A r₀ c₀ = c₁ * c₂ ^ (q ^ 2) *
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i (Fin.last n) ^ q) * (A i j) ^ q *
              ((T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) j
                ⟨s, Nat.lt_succ_of_le hs⟩) ^ (q ^ 2)) := by
        dsimp only [adjFrobPair]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcol_c i, hcol_T j, mul_pow]
        ring
      rw [hsum_eq, hT_pow hT]
    rw [hcalc]
    have hc₁_ne : c₁ ≠ 0 ↔ A.adjugate.col c₀ ≠ 0 := by
      rw [hc₁]; constructor
      · intro h h0
        have hcol0 : (TqGL : Matrix (Fin (n + 1)) (Fin (n + 1)) k).col (Fin.last n) = 0 :=
          (smul_eq_zero.mp h0).resolve_left h
        exact TqGL.det.ne_zero (Matrix.det_eq_zero_of_column_eq_zero (Fin.last n)
          fun i ↦ congrFun hcol0 i)
      · intro h h0; apply h; rw [h0, zero_smul]
    have hc₂_ne : c₂ ≠ 0 ↔ A.adjugate r₀ ≠ 0 := by
      rw [hc₂]; constructor
      · intro h h0
        have hcol0 : (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k).col ⟨s, Nat.lt_succ_of_le hs⟩ = 0 :=
          (smul_eq_zero.mp h0).resolve_left h
        exact T.det.ne_zero (Matrix.det_eq_zero_of_column_eq_zero _ fun i ↦ congrFun hcol0 i)
      · intro h h0; apply h; rw [h0, zero_smul]
    have hw_ent : normalFormMatrix k n s (Fin.last n) ⟨s, Nat.lt_succ_of_le hs⟩ ^ q ≠ 0 ↔
        s = n - 1 := by
      rw [normalFormMatrix_apply]
      have hnot : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < s := by simp; omega
      rw [ite_eq_right hnot]
      by_cases hcond : s = n - 1
      · simp [hcond, hn, one_pow]
      · have hne_succ : n ≠ s + 1 := by omega
        simp [Fin.val_last, hne_succ, zero_pow hq.ne', hcond]
    rw [mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff (pow_ne_zero 2 hq.ne'),
      hc₁_ne, hc₂_ne, hw_ent, and_assoc]
  constructor
  · rintro ⟨r₀, c₀, hr₀c₀⟩
    obtain ⟨s, hs, hAs⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he hn hrank
    obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp hAs
    obtain ⟨-, -, hiff⟩ := hadj r₀ c₀ s hs T hT
    obtain ⟨_, _, rfl⟩ := hiff.mp hr₀c₀
    exact (hermitianEquiv_iff _ _ _).mpr ⟨T, hT⟩
  · intro hA
    obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp hA
    have hadj0 : A.adjugate ≠ 0 := (adjugate_ne_zero_iff_le_rank A).mpr (by omega)
    have hex : ∃ r₀ c₀ : Fin (n + 1), A.adjugate r₀ c₀ ≠ 0 := by
      by_contra! hall; exact hadj0 (Matrix.ext fun r c ↦ hall r c)
    obtain ⟨r₀, c₀, hr₀c₀⟩ := hex
    obtain ⟨-, -, hiff⟩ := hadj r₀ c₀ (n - 1) (Nat.sub_le n 1) T hT
    refine ⟨r₀, c₀, hiff.mpr ⟨?_, ?_, rfl⟩⟩
    · intro h0; exact hr₀c₀ (congrFun h0 r₀)
    · intro h0; exact hr₀c₀ (congrFun h0 c₀)

/-- The generic rank-`n` locus `rankNGenericLocus k q n` inside `rankNMatrices k n`, consisting of
rank-`n` matrices Hermitian-congruent to `W_{n-1}` (Corollary 1.3, `Thesis.tex:74-76`). -/
def rankNGenericLocus (k : Type*) [Field k] (q n : ℕ) :
    Set ((Fin (n + 1) × Fin (n + 1)) → k) :=
  { M ∈ rankNMatrices k n |
    HermitianEquiv q (Matrix.of fun i j ↦ M (i, j)) (normalFormMatrix k n (n - 1)) }

/-- Definitional unfolding of `rankNGenericLocus`. -/
theorem rankNGenericLocus_def (k : Type*) [Field k] (q n : ℕ) :
    rankNGenericLocus k q n =
      { M ∈ rankNMatrices k n |
        HermitianEquiv q (Matrix.of fun i j ↦ M (i, j)) (normalFormMatrix k n (n - 1)) } := by
  rfl

/-- Membership characterization of `rankNGenericLocus`. -/
@[simp, grind =]
theorem mem_rankNGenericLocus_iff {k : Type*} [Field k] {q n : ℕ}
    (M : (Fin (n + 1) × Fin (n + 1)) → k) :
    M ∈ rankNGenericLocus k q n ↔
      M ∈ rankNMatrices k n ∧
        HermitianEquiv q (Matrix.of fun i j ↦ M (i, j)) (normalFormMatrix k n (n - 1)) := Iff.rfl

/-- **Corollary 1.3** (`Thesis.tex:74-76, 578`): for `1 ≤ n` and `q = p ^ e` (`0 < e`) over
an algebraically closed field `k` of characteristic `p > 0`, the locus
`rankNGenericLocus k (p ^ e) n` is a nonempty, Zariski-open, Zariski-dense subset of
`rankNMatrices k n` (in the subspace topology of `affineZariskiTopology`), and every matrix in it
satisfies `A ~ W_{n-1}`. -/
theorem corollary1_general_rank_n {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n) :
    let _ : TopologicalSpace ((Fin (n + 1) × Fin (n + 1)) → k) :=
      affineZariskiTopology k (Fin (n + 1) × Fin (n + 1))
    let Z : Set ((Fin (n + 1) × Fin (n + 1)) → k) := rankNMatrices k n
    let U : Set Z := Subtype.val ⁻¹' rankNGenericLocus k (p ^ e) n
    IsOpen U ∧ U.Nonempty ∧ Dense U ∧
      ∀ M : Z, M ∈ U ↔
        HermitianEquiv (p ^ e) (Matrix.of fun i j ↦ M.1 (i, j)) (normalFormMatrix k n (n - 1)) := by
  intro _ Z U
  let q := p ^ e
  let Xmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) k) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let pairPoly (rc : Fin (n + 1) × Fin (n + 1)) :
      MvPolynomial (Fin (n + 1) × Fin (n + 1)) k :=
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      Xmat.adjugate i rc.2 * (Xmat i j) ^ q * (Xmat.adjugate rc.1 j) ^ (q ^ 2)
  have hpair_eval (M : (Fin (n + 1) × Fin (n + 1)) → k) (rc : Fin (n + 1) × Fin (n + 1)) :
      aeval M (pairPoly rc) =
        adjFrobPair q (Matrix.of fun i j ↦ M (i, j)) rc.1 rc.2 := by
    let A := Matrix.of fun i j ↦ M (i, j)
    have hadj_map : (aeval M).mapMatrix Xmat.adjugate = A.adjugate := by
      rw [AlgHom.map_adjugate]; congr 1; ext i j; simp [Xmat, A]
    have hadj_ent : ∀ a b : Fin (n + 1),
        aeval M (Xmat.adjugate a b) = A.adjugate a b := fun a b ↦ by
      have h := congrArg (fun N : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ N a b) hadj_map
      simpa using h
    dsimp only [pairPoly, adjFrobPair]
    simp only [map_sum, map_mul, map_pow, hadj_ent]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Xmat, A]
  let V : Set ((Fin (n + 1) × Fin (n + 1)) → k) :=
    { M | ∃ rc : Fin (n + 1) × Fin (n + 1),
      adjFrobPair q (Matrix.of fun i j ↦ M (i, j)) rc.1 rc.2 ≠ 0 }
  have hV_open : IsOpen V := by
    rw [isOpen_affineZariski_iff]
    refine ⟨Ideal.span (Set.range pairPoly), ?_⟩
    ext M
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, V, MvPolynomial.zeroLocus_span,
      Set.mem_range, not_exists, not_not]
    constructor
    · intro h rc; exact (hpair_eval M rc).symm.trans (h (pairPoly rc) ⟨rc, rfl⟩)
    · rintro h _ ⟨rc, rfl⟩; rw [hpair_eval]; exact h rc
  have hU_eq : U = Subtype.val ⁻¹' V := by
    ext ⟨M, hM⟩
    simp only [U, Set.mem_preimage, mem_rankNGenericLocus_iff, V, Set.mem_ofPred_eq, Prod.exists]
    rw [mem_rankNMatrices_iff] at hM
    exact ⟨fun ⟨_, hEq⟩ ↦
      (exists_adjFrobPair_ne_zero_iff_hermitianEquiv_sub_one p he hn hM).mpr hEq,
      fun hex ↦ ⟨hM, (exists_adjFrobPair_ne_zero_iff_hermitianEquiv_sub_one p he hn hM).mp hex⟩⟩
  have hU_open : IsOpen U := hU_eq ▸ hV_open.preimage continuous_subtype_val
  have hU_ne : U.Nonempty := by
    let M₀ : (Fin (n + 1) × Fin (n + 1)) → k := fun p ↦ normalFormMatrix k n (n - 1) p.1 p.2
    have hM₀_mat : (Matrix.of fun i j ↦ M₀ (i, j)) = normalFormMatrix k n (n - 1) := rfl
    have hM₀_mem : M₀ ∈ Z := by
      rw [mem_rankNMatrices_iff, hM₀_mat]
      exact normalFormMatrix_rank (Nat.sub_le n 1)
    refine ⟨⟨M₀, hM₀_mem⟩, ?_⟩
    simp only [U, Set.mem_preimage, mem_rankNGenericLocus_iff, hM₀_mat]
    exact ⟨hM₀_mem, hermitianEquiv_refl (pow_pos (Fact.out : p.Prime).pos e) _⟩
  have hirrZ : IsIrreducible Z := isIrreducible_affineZariski_rankNMatrices n
  have hZ_sub : PreirreducibleSpace Z := Subtype.preirreducibleSpace hirrZ.isPreirreducible
  have hU_dense : Dense U := hU_open.dense hU_ne
  refine ⟨hU_open, hU_ne, hU_dense, fun ⟨M, hM⟩ ↦ ?_⟩
  simp only [U, Set.mem_preimage, mem_rankNGenericLocus_iff]
  exact and_iff_right hM

end Corollary1GenericRankN

end Papers.arxiv_1604_01936
