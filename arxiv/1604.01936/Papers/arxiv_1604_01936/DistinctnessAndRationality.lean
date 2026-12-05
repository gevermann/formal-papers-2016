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

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Papers.arxiv_1604_01936.IrreducibilityAndComponents

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.LangWeilBound
import PaperLib.AlgebraicGeometry.OpenImmersion.OpenSubscheme
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
# Distinctness and Rationality of Normal-Form Degenerations (`arXiv:1604.01936`)

This module formalizes the distinctness half of Theorem 1.2 (`Thesis.tex:71,
580-611`) and the rationality of non-Fermat normal-form hypersurfaces Corollary 1.4
(`Thesis.tex:78-80, 613-620`) of Thanh Hoai Hoang, *"Degeneration of Fermat hypersurfaces in
positive characteristic"* (`arXiv:1604.01936`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.hermitianEquiv_normalFormMatrix_iff`,
  `Papers.arxiv_1604_01936.normalFormMatrix_not_hermitianEquiv`,
  `Papers.arxiv_1604_01936.exists_pgl_image_hermitianLocus_normalFormMatrix_iff`:
  distinctness of normal forms `W_s` (`0 ≤ s ≤ n`) under both matrix congruence and `PGL`.
- `Papers.arxiv_1604_01936.normalFormScheme_isRationalOver_of_pos`,
  `Papers.arxiv_1604_01936.normalFormScheme_isRationalOver`:
  Corollary 1.4 (`Scheme.IsRationalOver` of `X_s` when `2 ≤ n`, `s < n`,
  `(n, s) ≠ (2, 0)`).
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

section Distinctness

private lemma hermitianEquiv_normalFormMatrix_aux :
    ∀ n : ℕ, ∀ (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (_ : 0 < e)
      {s s' : ℕ} (_ : s ≤ n) (_ : s' ≤ n),
      HermitianEquiv (p ^ e) (normalFormMatrix k n s) (normalFormMatrix k n s') → s = s' := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro k _ p _ _ e he s s' hs hs' hEq
  by_cases hn0 : n = 0
  · subst hn0; omega
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hq0 : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  have hcol_zero : ∀ {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
      (hAB : HermitianEquiv (p ^ e) (normalFormMatrix k m a) (normalFormMatrix k m b)),
      ∃ T : GL (Fin (m + 1)) k,
        (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k)ᵀ * normalFormMatrix k m a *
          frobMatrix (p ^ e) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) =
            normalFormMatrix k m b ∧
        (∀ i : Fin (m + 1), (i : ℕ) < m →
          (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) i (Fin.last m) = 0) ∧
        (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) (Fin.last m) ≠ 0 := by
    intro m a b ha hb hAB
    rw [hermitianEquiv_iff] at hAB
    obtain ⟨T, hT⟩ := hAB
    have hT_col : (normalFormMatrix k m a) *ᵥ
        (fun i ↦ (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) i (Fin.last m) ^ (p ^ e)) = 0 := by
      have hmul : (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k)ᵀ *ᵥ
          ((normalFormMatrix k m a) *ᵥ
            (fun i ↦ (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) i (Fin.last m) ^ (p ^ e))) = 0 := by
        ext i
        have hcol := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) k ↦ M i (Fin.last m)) hT
        rw [normalFormMatrix_last_col k hb i] at hcol
        rw [Matrix.mul_assoc] at hcol
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, frobMatrix_apply, Finset.mul_sum] using hcol
      have hdet : ((T : Matrix (Fin (m + 1)) (Fin (m + 1)) k)ᵀ).det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact T.det.ne_zero
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    have hT0 : ∀ i : Fin (m + 1), (i : ℕ) < m →
        (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) i (Fin.last m) = 0 := by
      intro i hi
      exact eq_zero_of_pow_eq_zero ((normalFormMatrix_mulVec_eq_zero_iff ha _).mp hT_col i hi)
    have hT_last : (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) (Fin.last m) ≠ 0 := by
      intro h0
      have hcol0 : (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k).col (Fin.last m) = 0 := by
        ext i
        by_cases hi : (i : ℕ) < m
        · exact hT0 i hi
        · have := i.isLt
          have hi' : i = Fin.last m := Fin.ext (by simp; omega)
          subst hi'; exact h0
      have hdet0 : (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero (Fin.last m) fun i ↦ congrFun hcol0 i
      exact T.det.ne_zero hdet0
    exact ⟨T, hT, hT0, hT_last⟩
  have hnot_self_lt : ∀ {m a b : ℕ}, 1 ≤ m → a = m → b < m →
      ¬ HermitianEquiv (p ^ e) (normalFormMatrix k m a) (normalFormMatrix k m b) := by
    intro m a b hm ha hb hAB
    subst a
    obtain ⟨T, hT, hT0, _⟩ := hcol_zero (le_refl m) hb.le hAB
    have hentry := congrArg
      (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) k ↦ M (Fin.last m) ⟨m - 1, by omega⟩) hT
    have hlhs : ((T : Matrix (Fin (m + 1)) (Fin (m + 1)) k)ᵀ * normalFormMatrix k m m *
        frobMatrix (p ^ e) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) k))
        (Fin.last m) ⟨m - 1, by omega⟩ = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun x _ ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ ↦ ?_) _
      by_cases hy : (y : ℕ) < m
      · rw [hT0 y hy, zero_mul]
      · have := y.isLt
        have hy' : y = Fin.last m := Fin.ext (by simp; omega)
        subst hy'
        have hrow := normalFormMatrix_row_s k (le_refl m) x
        change normalFormMatrix k m m (Fin.last m) x = 0 at hrow
        rw [hrow, mul_zero]
    have hrhs : normalFormMatrix k m b (Fin.last m) ⟨m - 1, by omega⟩ = 1 := by
      have hbnot : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < b := by simp; omega
      rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hbnot h).elim)]
      split_ifs with h
      · rfl
      · exfalso; apply h; simp only [Fin.val_last]; omega
    rw [hlhs, hrhs] at hentry
    exact zero_ne_one hentry
  by_cases hsn : s = n
  · by_cases hs'n : s' = n
    · exact hsn.trans hs'n.symm
    · exact (hnot_self_lt hn1 hsn (lt_of_le_of_ne hs' hs'n) hEq).elim
  · by_cases hs'n : s' = n
    · exact (hnot_self_lt hn1 hs'n (lt_of_le_of_ne hs hsn) (hermitianEquiv_symm p e hEq)).elim
    · have hslt : s < n := lt_of_le_of_ne hs hsn
      have hs'lt : s' < n := lt_of_le_of_ne hs' hs'n
      by_cases hn1' : n = 1
      · subst hn1'; omega
      have hn2 : 2 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨T, hT, hT0, hT_last⟩ := hcol_zero hs hs' hEq
      have hrow_last : ∀ j : Fin (m + 3),
          normalFormMatrix k (m + 2) s' (Fin.last (m + 2)) j =
            (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2)) (Fin.last (m + 2)) *
              (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) ⟨m + 1, by omega⟩ j ^ (p ^ e) := by
        intro j
        have hent := congrArg
          (fun M : Matrix (Fin (m + 3)) (Fin (m + 3)) k ↦ M (Fin.last (m + 2)) j) hT
        rw [← hent, Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply]
        have hnot : ¬ ((Fin.last (m + 2) : Fin (m + 3)) : ℕ) < s := by simp; omega
        rw [Finset.sum_eq_single (Fin.last (m + 2))]
        · rw [Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (m + 3))]
          · have hw : normalFormMatrix k (m + 2) s (Fin.last (m + 2)) ⟨m + 1, by omega⟩ = 1 := by
              rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
              split_ifs with h
              · rfl
              · exfalso; apply h; exact ⟨by simp; omega, by simp⟩
            rw [hw, one_mul]
          · intro b _ hb
            have hw : normalFormMatrix k (m + 2) s (Fin.last (m + 2)) b = 0 := by
              rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
              split_ifs with h
              · exfalso; apply hb; ext; simp only [Fin.val_last] at h; simp; omega
              · rfl
            rw [hw, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro b _ hb
          have hbfin : (b : ℕ) < m + 2 := by
            have := b.isLt
            by_contra hge
            exact hb (Fin.ext (by simp; omega))
          rw [hT0 b hbfin, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hrow_penult_zero : ∀ j : Fin (m + 3), (j : ℕ) < m + 1 →
          (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) ⟨m + 1, by omega⟩ j = 0 := by
        intro j hj
        have hrow := hrow_last j
        have hnot' : ¬ ((Fin.last (m + 2) : Fin (m + 3)) : ℕ) < s' := by simp; omega
        have hw0 : normalFormMatrix k (m + 2) s' (Fin.last (m + 2)) j = 0 := by
          rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot' h).elim)]
          split_ifs with h
          · simp only [Fin.val_last] at h; omega
          · rfl
        rw [hw0] at hrow
        have hpow0 : (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) ⟨m + 1, by omega⟩ j ^ (p ^ e) = 0 :=
          (mul_eq_zero.mp hrow.symm).resolve_left hT_last
        exact eq_zero_of_pow_eq_zero hpow0
      let T' : Matrix (Fin (m + 1)) (Fin (m + 1)) k := fun i j ↦
        (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) ⟨i, by omega⟩ ⟨j, by omega⟩
      have hT'_det : T'.det ≠ 0 := by
        intro hdet
        obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        apply hv0
        let v_ext : Fin (m + 3) → k := fun j ↦
          if hj : (j : ℕ) < m + 1 then v ⟨j, hj⟩
          else if (j : ℕ) = m + 1 then 0
          else -((T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
            (Fin.last (m + 2)))⁻¹ *
              ∑ l : Fin (m + 1),
                (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2)) ⟨l, by omega⟩ * v l
        have hv_ext : (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) *ᵥ v_ext = 0 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          by_cases hi1 : (i : ℕ) < m + 1
          · have hsum_eq : (∑ j : Fin (m + 3),
                (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) i j * v_ext j) =
                (T' *ᵥ v) ⟨i, hi1⟩ := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have hv_last : v_ext (Fin.last (m + 2)) =
                  -((T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
                    (Fin.last (m + 2)))⁻¹ *
                    ∑ l : Fin (m + 1),
                      (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
                        ⟨l, by omega⟩ * v l := by
                simp [v_ext]
              have hT_ilast : (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) i (Fin.last (m + 2)) = 0 :=
                hT0 i (by omega)
              have hv_penult : v_ext (Fin.last (m + 1)).castSucc = 0 := by
                simp [v_ext]
              rw [hT_ilast, zero_mul, add_zero, hv_penult, mul_zero, add_zero]
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj' : (j.castSucc.castSucc : ℕ) < m + 1 := by simp; omega
              dsimp only [v_ext]
              rw [dite_eq_left_of_eq_true (eq_true hj')]
              exact congrArg₂ (· * ·)
                (congrArg₂ (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.ext rfl) (Fin.ext rfl))
                (congrArg v (Fin.ext rfl))
            rw [hsum_eq, hv, Pi.zero_apply]
          · by_cases hi2 : (i : ℕ) = m + 1
            · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hi2
              rw [hi_eq]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              by_cases hj1 : (j : ℕ) < m + 1
              · rw [hrow_penult_zero j hj1, zero_mul]
              · by_cases hj2 : (j : ℕ) = m + 1
                · have hv0' : v_ext j = 0 := by simp [v_ext, hj2]
                  rw [hv0', mul_zero]
                · have := j.isLt
                  have hj_eq : j = Fin.last (m + 2) := Fin.ext (by simp; omega)
                  rw [hj_eq, hT0 ⟨m + 1, by omega⟩ (by omega), zero_mul]
            · have := i.isLt
              have hi_eq : i = Fin.last (m + 2) := Fin.ext (by simp; omega)
              rw [hi_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have hv_penult : v_ext (Fin.last (m + 1)).castSucc = 0 := by simp [v_ext]
              have hv_last : v_ext (Fin.last (m + 2)) =
                  -((T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
                    (Fin.last (m + 2)))⁻¹ *
                    ∑ l : Fin (m + 1),
                      (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
                        ⟨l, by omega⟩ * v l := by
                simp [v_ext]
              rw [hv_penult, mul_zero, add_zero, hv_last]
              have hsum_v : (∑ j : Fin (m + 1),
                  (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
                    j.castSucc.castSucc * v_ext j.castSucc.castSucc) =
                  ∑ l : Fin (m + 1),
                    (T : Matrix (Fin (m + 3)) (Fin (m + 3)) k) (Fin.last (m + 2))
                      ⟨l, by omega⟩ * v l := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hj' : (j.castSucc.castSucc : ℕ) < m + 1 := by simp; omega
                dsimp only [v_ext]
                rw [dite_eq_left_of_eq_true (eq_true hj')]
                exact congrArg₂ (· * ·)
                  (congrArg (T (Fin.last (m + 2))) (Fin.ext rfl))
                  (congrArg v (Fin.ext rfl))
              rw [hsum_v, ← mul_assoc, mul_neg, mul_inv_cancel₀ hT_last,
                neg_one_mul, add_neg_cancel]
        have hv_ext0 : v_ext = 0 := Matrix.eq_zero_of_mulVec_eq_zero T.det.ne_zero hv_ext
        ext j
        have hcomp := congrFun hv_ext0 ⟨j, by omega⟩
        dsimp only [v_ext] at hcomp
        rw [dite_eq_left_of_eq_true (eq_true (show ((⟨(j : ℕ), by omega⟩ : Fin (m + 3)) : ℕ) < m + 1
          from j.isLt))] at hcomp
        exact hcomp
      let T'_GL : GL (Fin (m + 1)) k := Matrix.GeneralLinearGroup.mkOfDetNeZero T' hT'_det
      let Wsub (a : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) k :=
        fun i j ↦ normalFormMatrix k (m + 2) a ⟨i, by omega⟩ ⟨j, by omega⟩
      have hsub_eq : (T'_GL : Matrix (Fin (m + 1)) (Fin (m + 1)) k)ᵀ * Wsub s *
          frobMatrix (p ^ e) (T'_GL : Matrix (Fin (m + 1)) (Fin (m + 1)) k) = Wsub s' := by
        ext i j
        have hent := congrArg
          (fun M : Matrix (Fin (m + 3)) (Fin (m + 3)) k ↦ M ⟨i, by omega⟩ ⟨j, by omega⟩) hT
        rw [Matrix.mul_assoc] at hent
        simp only [Matrix.mul_apply, Matrix.transpose_apply,
          frobMatrix_apply, Finset.mul_sum] at hent
        have hT'coe : (T'_GL : Matrix (Fin (m + 1)) (Fin (m + 1)) k) = T' := rfl
        have hw' : Wsub s' i j =
            normalFormMatrix k (m + 2) s' ⟨i, by omega⟩ ⟨j, by omega⟩ := rfl
        rw [hw', ← hent, hT'coe, Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Finset.mul_sum]
        dsimp only [T', Wsub]
        have hsum_drop : ∀ f : Fin (m + 3) → Fin (m + 3) → k,
            (∀ a b : Fin (m + 3), (m + 1 ≤ (a : ℕ) ∨ m + 1 ≤ (b : ℕ)) → f a b = 0) →
            (∑ a : Fin (m + 3), ∑ b : Fin (m + 3), f a b) =
              ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), f ⟨a, by omega⟩ ⟨b, by omega⟩ := by
          intro f hf0
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha_last : (∑ b : Fin (m + 3), f (Fin.last (m + 2)) b) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ hf0 _ b (Or.inl (by simp))
          have ha_pen : (∑ b : Fin (m + 3), f (Fin.last (m + 1)).castSucc b) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ hf0 _ b (Or.inl (by simp))
          rw [ha_last, ha_pen, add_zero, add_zero]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hb_last : f a.castSucc.castSucc (Fin.last (m + 2)) = 0 :=
            hf0 _ _ (Or.inr (by simp))
          have hb_pen : f a.castSucc.castSucc (Fin.last (m + 1)).castSucc = 0 :=
            hf0 _ _ (Or.inr (by simp))
          rw [hb_last, hb_pen, add_zero, add_zero]
          rfl
        rw [hsum_drop]
        intro a b hab
        rcases hab with ha | hb
        · by_cases ha1 : (a : ℕ) = m + 1
          · have ha_eq : a = ⟨m + 1, by omega⟩ := Fin.ext ha1
            rw [ha_eq, hrow_penult_zero ⟨i, by omega⟩ i.isLt, zero_mul]
          · have := a.isLt
            have ha_eq : a = Fin.last (m + 2) := Fin.ext (by simp; omega)
            rw [ha_eq]
            by_cases hb1 : (b : ℕ) = m + 1
            · have hb_eq : b = ⟨m + 1, by omega⟩ := Fin.ext hb1
              rw [hb_eq, hrow_penult_zero ⟨j, by omega⟩ j.isLt, zero_pow hq0, mul_zero,
                mul_zero]
            · have hw0 : normalFormMatrix k (m + 2) s (Fin.last (m + 2)) b = 0 := by
                have hnot : ¬ ((Fin.last (m + 2) : Fin (m + 3)) : ℕ) < s := by simp; omega
                rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
                split_ifs with h
                · exfalso; have h' := h.2; simp only [Fin.val_last] at h'; omega
                · rfl
              rw [hw0, zero_mul, mul_zero]
        · by_cases hb1 : (b : ℕ) = m + 1
          · have hb_eq : b = ⟨m + 1, by omega⟩ := Fin.ext hb1
            rw [hb_eq, hrow_penult_zero ⟨j, by omega⟩ j.isLt, zero_pow hq0, mul_zero, mul_zero]
          · have := b.isLt
            have hb_eq : b = Fin.last (m + 2) := Fin.ext (by simp; omega)
            rw [hb_eq, normalFormMatrix_last_col k hs, zero_mul, mul_zero]
      have hW_id : Wsub (m + 1) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) := by
        ext i j
        rw [Matrix.one_apply]
        change normalFormMatrix k (m + 2) (m + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ = _
        rw [normalFormMatrix_apply]
        have hi : (⟨(i : ℕ), by omega⟩ : Fin (m + 3)).1 < m + 1 := i.isLt
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : (⟨(i : ℕ), by omega⟩ : Fin (m + 3)) ≠ ⟨(j : ℕ), by omega⟩ :=
            fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hij, hij']
      have hW_sub : ∀ {a : ℕ}, a ≤ m → Wsub a = normalFormMatrix k m a := by
        intro a _
        ext i j
        change normalFormMatrix k (m + 2) a ⟨i, by omega⟩ ⟨j, by omega⟩ = normalFormMatrix k m a i j
        rw [normalFormMatrix_apply, normalFormMatrix_apply]
        simp only [Fin.ext_iff]
      have hsub_eq' : HermitianEquiv (p ^ e) (Wsub s) (Wsub s') :=
        (hermitianEquiv_iff (p ^ e) (Wsub s) (Wsub s')).mpr ⟨T'_GL, hsub_eq⟩
      by_cases hsm1 : s = m + 1
      · subst hsm1
        by_cases hs'm1 : s' = m + 1
        · exact hs'm1.symm
        · have hs'm : s' ≤ m := by omega
          rw [hW_id, hW_sub hs'm] at hsub_eq'
          have hrk := hsub_eq'.rank_eq p e
          rw [Matrix.rank_one, Fintype.card_fin, normalFormMatrix_rank hs'm] at hrk
          omega
      · have hsm : s ≤ m := by omega
        by_cases hs'm1 : s' = m + 1
        · subst hs'm1
          rw [hW_sub hsm, hW_id] at hsub_eq'
          have hrk := hsub_eq'.rank_eq p e
          rw [normalFormMatrix_rank hsm, Matrix.rank_one, Fintype.card_fin] at hrk
          omega
        · have hs'm : s' ≤ m := by omega
          rw [hW_sub hsm, hW_sub hs'm] at hsub_eq'
          exact ih m (by omega) k p he hsm hs'm hsub_eq'

/-- Distinctness of normal-form matrices under `HermitianEquiv` (Theorem 1.2):
`HermitianEquiv (p ^ e) (normalFormMatrix k n s) (normalFormMatrix k n s') ↔ s = s'`
(`Thesis.tex:71, 580-611`). -/
theorem hermitianEquiv_normalFormMatrix_iff {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {n s s' : ℕ} (hs : s ≤ n) (hs' : s' ≤ n) :
    HermitianEquiv (p ^ e) (normalFormMatrix k n s) (normalFormMatrix k n s') ↔ s = s' := by
  constructor
  · exact hermitianEquiv_normalFormMatrix_aux n k p he hs hs'
  · rintro rfl
    exact hermitianEquiv_refl (pow_pos (Fact.out : p.Prime).pos e) _

/-- Non-equivalence of distinct normal forms (Theorem 1.2, `Thesis.tex:71`). -/
theorem normalFormMatrix_not_hermitianEquiv {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {n s s' : ℕ} (hs : s ≤ n) (hs' : s' ≤ n) (hne : s ≠ s') :
    ¬ HermitianEquiv (p ^ e) (normalFormMatrix k n s) (normalFormMatrix k n s') :=
  fun h ↦ hne ((hermitianEquiv_normalFormMatrix_iff p he hs hs').mp h)

/-- Projective-locus distinctness (Theorem 1.2, `Thesis.tex:71`): over an
algebraically closed field `k`, `X_s` and `X_{s'}` are projectively isomorphic (`PGL_{n+1}(k)`)
iff `s = s'`. -/
theorem exists_pgl_image_hermitianLocus_normalFormMatrix_iff {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s s' : ℕ} (hn : 1 ≤ n)
    (hs : s ≤ n) (hs' : s' ≤ n) :
    (∃ g : Matrix.ProjGenLinGroup (Fin (n + 1)) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k n s') =
        hermitianLocus (p ^ e) (normalFormMatrix k n s)) ↔ s = s' := by
  constructor
  · rintro ⟨g, hg⟩
    by_cases hn1 : n = 1
    · subst hn1
      have hcard : Nat.card (hermitianLocus (p ^ e) (normalFormMatrix k 1 s')) =
          Nat.card (hermitianLocus (p ^ e) (normalFormMatrix k 1 s)) := by
        rw [← hg]
        have hinj : Function.Injective (fun x : ℙ k (Fin (1 + 1) → k) ↦ g • x) :=
          MulAction.injective g
        exact (Nat.card_image_of_injective hinj _).symm
      have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs' with rfl | rfl
      · rfl
      · rw [natCard_hermitianLocus_normalFormMatrix_one_one hq,
          natCard_hermitianLocus_normalFormMatrix_one_zero hq] at hcard
        omega
      · rw [natCard_hermitianLocus_normalFormMatrix_one_zero hq,
          natCard_hermitianLocus_normalFormMatrix_one_one hq] at hcard
        omega
      · rfl
    · have hn2 : 2 ≤ n := by omega
      induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
      let F := hermitianPoly (p ^ e) (normalFormMatrix k n s)
      let G := hermitianPoly (p ^ e) (normalFormMatrix k n s')
      have hF : F.IsHomogeneous (p ^ e + 1) := isHomogeneous_hermitianPoly _ _
      have hG : G.IsHomogeneous (p ^ e + 1) := isHomogeneous_hermitianPoly _ _
      have hsfF : Squarefree F := squarefree_hermitianPoly_normalFormMatrix p he hn2 hs
      have hsfG : Squarefree G := squarefree_hermitianPoly_normalFormMatrix p he hn2 hs'
      have hpre : (MvPolynomial.linearSubst
          (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) F).hypersurfaceLocus =
          G.hypersurfaceLocus := by
        rw [← preimage_smul_hermitianLocus M F hF, ← hermitianLocus_def]
        ext x
        constructor
        · intro hx
          change Matrix.ProjGenLinGroup.mk M • x ∈
            hermitianLocus (p ^ e) (normalFormMatrix k n s) at hx
          rw [← hg] at hx
          obtain ⟨y, hy, hyx⟩ := hx
          rwa [← MulAction.injective (Matrix.ProjGenLinGroup.mk M) hyx, ← hermitianLocus_def]
        · intro hx
          change Matrix.ProjGenLinGroup.mk M • x ∈ hermitianLocus (p ^ e) (normalFormMatrix k n s)
          rw [← hg]
          exact ⟨x, by rwa [hermitianLocus_def], rfl⟩
      let Minv : GL (Fin (n + 1)) k := M⁻¹
      let φ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
        AlgEquiv.ofAlgHom
          (MvPolynomial.linearSubst (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
          (MvPolynomial.linearSubst (Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
          (by
            ext i
            simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
            have hmul : (Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
                (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = 1 := by
              rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.GeneralLinearGroup.coe_one]
            rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
          (by
            ext i
            simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MvPolynomial.linearSubst_mul_apply]
            have hmul : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) *
                (Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = 1 := by
              rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.GeneralLinearGroup.coe_one]
            rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply])
      have hsfM : Squarefree (φ F) := by
        intro d ⟨q, hq⟩
        have h1 : φ.symm (φ F) = φ.symm (d * d * q) := congrArg φ.symm hq
        rw [φ.symm_apply_apply, map_mul, map_mul] at h1
        simpa using (hsfF (φ.symm d) ⟨φ.symm q, h1⟩).map φ.toRingEquiv
      have hrad_span : ∀ {H : MvPolynomial (Fin (n + 1)) k}, Squarefree H →
          H.IsHomogeneous (p ^ e + 1) →
          Projectivization.projVanishingIdeal k H.hypersurfaceLocus = Ideal.span {H} := by
        intro H hsfH hHH
        rw [MvPolynomial.hypersurfaceLocus_def,
          Projectivization.projVanishingIdeal_zeroLocus_eq_radical
            (d := fun _ : Unit ↦ p ^ e + 1) (fun _ ↦ hHH) (fun _ ↦ by omega)]
        have hrad : (Ideal.span {H}).IsRadical :=
          isRadical_iff_span_singleton.mp hsfH.isRadical
        simpa using hrad.radical
      have hφF : φ F =
          MvPolynomial.linearSubst (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) F := rfl
      have hI1 : Ideal.span
          {MvPolynomial.linearSubst (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) F} =
          Ideal.span {G} := by
        rw [← hφF, ← hrad_span hsfM (by rw [hφF]; exact hF.linearSubst _), hφF, hpre,
          hrad_span hsfG hG]
      obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hI1).symm
      obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      have heq : HermitianEquiv (p ^ e) (normalFormMatrix k n s)
          (normalFormMatrix k n s') :=
        (hermitianEquiv_iff_exists_linearSubst p he _ _).mpr
          ⟨M, Units.mk0 c hc.ne_zero, by rw [← hu, mul_comm, huc]; rfl⟩
      exact (hermitianEquiv_normalFormMatrix_iff p he hs hs').mp heq
  · rintro rfl
    exact ⟨1, by simp⟩

end Distinctness

section Rationality

private lemma dehomogenize_hermitianPoly_normalFormMatrix {k : Type*} [Field k] {q : ℕ}
    (_hq : 0 < q) {m s : ℕ} (hm : 1 ≤ m) (hs : s < m + 1) :
    ∃ g₀ : MvPolynomial (Fin m) k,
      TauCeti.dehomogenize ⟨m, by omega⟩ (hermitianPoly q (normalFormMatrix k (m + 1) s)) =
        X (Fin.last m) + rename Fin.castSucc g₀ := by
  let i₀ : Fin (m + 2) := ⟨m, by omega⟩
  have hdehom_last : TauCeti.dehomogenize i₀ (X (Fin.last (m + 1)) : MvPolynomial (Fin (m + 2)) k) =
      X (Fin.last m) := by
    have hsucc : i₀.succAbove (Fin.last m) = Fin.last (m + 1) := by
      have hnot : ¬ (Fin.last m).castSucc < i₀ := by
        simp [i₀, Fin.lt_def]
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hnot)]
      ext
      simp only [Fin.val_succ, Fin.val_last]
    rw [← hsucc, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
  have hdehom_tail : TauCeti.dehomogenize i₀ (normalFormTailPoly k q (m + 1) s) = 1 := by
    rw [normalFormTailPoly_of_lt k q hs, map_pow, TauCeti.dehomogenize_X]
    have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 2)) = i₀ := by ext; simp [i₀]
    rw [hidx, Fin.insertNth_apply_same, one_pow]
  let φ₀ : Fin (m + 1) → MvPolynomial (Fin m) k := fun j ↦
    if h : (j : ℕ) < m then X ⟨j, h⟩ else 1
  let g₀ : MvPolynomial (Fin m) k := aeval φ₀ (normalFormBaseRestricted k q (m + 1) s)
  have hdehom_base : TauCeti.dehomogenize i₀ (normalFormBasePoly k q (m + 1) s) =
      rename Fin.castSucc g₀ := by
    rw [normalFormBasePoly_def]
    have hcomp :
        (TauCeti.dehomogenize (R := k) i₀).comp (rename (R := k) Fin.castSucc) =
          (rename (R := k) Fin.castSucc).comp (aeval φ₀) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, rename_X, TauCeti.dehomogenize_X, aeval_X, φ₀]
      by_cases hj : (j : ℕ) < m
      · have hsucc : i₀.succAbove (⟨j, hj⟩ : Fin m).castSucc = j.castSucc := by
          have hlt : (⟨j, hj⟩ : Fin m).castSucc.castSucc < i₀ := by
            simp only [i₀, Fin.lt_def, Fin.val_castSucc]; exact hj
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          ext; rfl
        rw [← hsucc, Fin.insertNth_apply_succAbove]
        split_ifs
        rw [rename_X]
      · have hj_eq : j.castSucc = i₀ := by
          ext; simp [i₀]; have := j.isLt; omega
        rw [hj_eq, Fin.insertNth_apply_same]
        split_ifs
        rw [map_one]
    exact AlgHom.congr_fun hcomp (normalFormBaseRestricted k q (m + 1) s)
  refine ⟨g₀, ?_⟩
  rw [hermitianPoly_normalFormMatrix_eq k q hs.le, map_add, map_mul, hdehom_tail, hdehom_last,
    one_mul, hdehom_base]

private noncomputable def normalFormQuotientEquiv {k : Type*} [Field k] (m : ℕ)
    (g₀ : MvPolynomial (Fin m) k) :
    (MvPolynomial (Fin (m + 1)) k ⧸ Ideal.span {X (Fin.last m) + rename Fin.castSucc g₀}) ≃ₐ[k]
      MvPolynomial (Fin m) k := by
  let ψ : Fin (m + 1) → MvPolynomial (Fin m) k := fun j ↦
    if h : (j : ℕ) < m then X ⟨j, h⟩ else -g₀
  let evalLast : MvPolynomial (Fin (m + 1)) k →ₐ[k] MvPolynomial (Fin m) k := aeval ψ
  have heval_rename : ∀ p : MvPolynomial (Fin m) k, evalLast (rename Fin.castSucc p) = p := by
    intro p
    have hcomp : evalLast.comp (rename (R := k) Fin.castSucc) = AlgHom.id k _ := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, rename_X, evalLast, aeval_X, ψ,
        Fin.val_castSucc, AlgHom.id_apply]
      split_ifs
      · rfl
      · exfalso; exact absurd j.isLt ‹_›
    exact AlgHom.congr_fun hcomp p
  have hker : Ideal.span {X (Fin.last m) + rename Fin.castSucc g₀} ≤
      RingHom.ker evalLast.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_add, heval_rename]
    have hlast : evalLast (X (Fin.last m)) = -g₀ := by
      simp [evalLast, ψ]
    rw [hlast, neg_add_cancel]
  let fwd : (MvPolynomial (Fin (m + 1)) k ⧸
      Ideal.span {X (Fin.last m) + rename Fin.castSucc g₀}) →ₐ[k]
        MvPolynomial (Fin m) k :=
    Ideal.Quotient.liftₐ _ evalLast hker
  let inv : MvPolynomial (Fin m) k →ₐ[k]
      (MvPolynomial (Fin (m + 1)) k ⧸
        Ideal.span {X (Fin.last m) + rename Fin.castSucc g₀}) :=
    (Ideal.Quotient.mkₐ k _).comp (rename (R := k) Fin.castSucc)
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · refine MvPolynomial.algHom_ext fun j ↦ ?_
    change evalLast (rename Fin.castSucc (X j)) = X j
    exact heval_rename (X j)
  · refine AlgHom.toRingHom_injective (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
      (fun r ↦ by
        change Ideal.Quotient.mk _ (rename Fin.castSucc (evalLast (C r))) =
          Ideal.Quotient.mk _ (C r)
        simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes])
      fun i ↦ ?_))
    change Ideal.Quotient.mk _ (rename Fin.castSucc (evalLast (X i))) = Ideal.Quotient.mk _ (X i)
    simp only [evalLast, aeval_X, ψ]
    by_cases hi : (i : ℕ) < m
    · split_ifs
      rw [rename_X]
      congr 2
    · split_ifs
      rw [map_neg, eq_comm, ← sub_eq_zero, map_neg, sub_neg_eq_add, ← map_add,
        Ideal.Quotient.eq_zero_iff_mem]
      have hi_last : i = Fin.last m := by ext; have := i.isLt; simp; omega
      rw [hi_last]
      exact Ideal.subset_span rfl

/-- Rationality of non-Fermat normal-form hypersurfaces (Corollary 1.4,
`Thesis.tex:78-80, 613-620`) over an arbitrary field `k` for any `0 < q`. -/
theorem normalFormScheme_isRationalOver_of_pos {k : Type u} [Field k] {q : ℕ} (hq : 0 < q)
    {n s : ℕ} (hn : 2 ≤ n) (hs : s < n) (hns : (n, s) ≠ (2, 0)) :
    AlgebraicGeometry.Scheme.IsRationalOver
      (hermitianScheme q (normalFormMatrix k n s) ↘ Spec (.of k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let F := hermitianPoly q (normalFormMatrix k (m + 1) s)
  have hF : F.IsHomogeneous (q + 1) := isHomogeneous_hermitianPoly q _
  have hirr : Irreducible F := irreducible_hermitianPoly_normalFormMatrix hq hn hs hns
  have hint : IsIntegral (hermitianScheme q (normalFormMatrix k (m + 1) s)) :=
    TauCeti.AlgebraicGeometry.projectiveHypersurface.isIntegral_of_irreducible (by omega) hF hirr
  let i₀ : Fin (m + 2) := ⟨m, by omega⟩
  obtain ⟨g₀, hg₀⟩ := dehomogenize_hermitianPoly_normalFormMatrix (k := k) hq (by omega) hs
  let e_quot : (MvPolynomial (Fin (m + 1)) k ⧸ Ideal.span {TauCeti.dehomogenize i₀ F}) ≃ₐ[k]
      MvPolynomial (Fin m) k :=
    (Ideal.quotientEquivAlgOfEq k (congrArg (fun p ↦ Ideal.span {p}) hg₀)).trans
      (normalFormQuotientEquiv m g₀)
  let e_chart : HomogeneousLocalization.Away
        (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hF).quotientGrading
        (Ideal.Quotient.mk _ (X i₀)) ≃ₐ[k]
      MvPolynomial (Fin m) k :=
    (TauCeti.AlgebraicGeometry.projectiveHypersurface.chartAwayAlgEquiv hF i₀).trans e_quot
  let U : Scheme.{u} := Spec (.of (MvPolynomial (Fin m) k))
  let j : U ⟶ hermitianScheme q (normalFormMatrix k (m + 1) s) :=
    (Scheme.Spec.mapIso e_chart.toRingEquiv.toCommRingCatIso.op).hom ≫
      Proj.awayι (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hF).quotientGrading
        (Ideal.Quotient.mk _ (X i₀))
        ((TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hF).mk_X_mem_quotientGrading i₀)
        one_pos
  have hj_open : IsOpenImmersion j := inferInstance
  have hU_ne : Nonempty U := inferInstance
  have hj_over : j ≫ (hermitianScheme q (normalFormMatrix k (m + 1) s) ↘ Spec (.of k)) =
      (U ↘ Spec (.of k)) := by
    rw [Category.assoc, HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff,
      Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext <| RingHom.ext fun r ↦ e_chart.commutes r
  have hbir1 : Scheme.BirationalOver (U ↘ Spec (.of k))
      (hermitianScheme q (normalFormMatrix k (m + 1) s) ↘ Spec (.of k)) :=
    IsOpenImmersion.birationalOver_of_irreducibleSpace j
      (hermitianScheme q (normalFormMatrix k (m + 1) s) ↘ Spec (.of k)) (U ↘ Spec (.of k)) hj_over
  have hbir2 : Scheme.BirationalOver (U ↘ Spec (.of k))
      (𝔸(ULift.{u} (Fin m); Spec (.of k)) ↘ Spec (.of k)) := by
    refine ⟨Scheme.PartialIso.ofIso (Spec.mvPolynomialIsoAffineSpace k m), ?_⟩
    change (U.topIso.hom ≫ (Spec.mvPolynomialIsoAffineSpace k m).hom ≫
      𝔸(ULift.{u} (Fin m); Spec (.of k)).topIso.inv) ≫
      (⊤ : 𝔸(ULift.{u} (Fin m); Spec (.of k)).Opens).ι ≫
      (𝔸(ULift.{u} (Fin m); Spec (.of k)) ↘ Spec (.of k)) =
      (⊤ : U.Opens).ι ≫ (U ↘ Spec (.of k))
    rw [Category.assoc, Category.assoc,
      ← Category.assoc 𝔸(ULift.{u} (Fin m); Spec (.of k)).topIso.inv,
      show 𝔸(ULift.{u} (Fin m); Spec (.of k)).topIso.inv ≫
        (⊤ : 𝔸(ULift.{u} (Fin m); Spec (.of k)).Opens).ι =
        𝟙 𝔸(ULift.{u} (Fin m); Spec (.of k)) from
        𝔸(ULift.{u} (Fin m); Spec (.of k)).topIso.inv_hom_id,
      Category.id_comp, Spec.mvPolynomialIsoAffineSpace_hom_over]
    rfl
  exact (hbir1.symm.trans hbir2).isRationalOver _ _

/-- **Corollary 1.4** (`Thesis.tex:78-80, 613-620`): for `2 ≤ n`, `s < n`, and
`(n, s) ≠ (2, 0)`, the projective hypersurface `X_s` is rational over `k`. -/
theorem normalFormScheme_isRationalOver {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    {e : ℕ} (_he : 0 < e) {n s : ℕ} (hn : 2 ≤ n) (hs : s < n) (hns : (n, s) ≠ (2, 0)) :
    AlgebraicGeometry.Scheme.IsRationalOver
      (hermitianScheme (p ^ e) (normalFormMatrix k n s) ↘ Spec (.of k)) :=
  normalFormScheme_isRationalOver_of_pos (pow_pos (Fact.out : p.Prime).pos e) hn hs hns

end Rationality

end Papers.arxiv_1604_01936
