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

public import Papers.arxiv_1604_01936.DistinctnessAndRationality
public import Papers.arxiv_1604_01936.MatrixReductionSteps

import Papers.arxiv_1604_01936.MatrixReductionHelpers

/-!
# Matrix Reduction to Normal Forms (`arXiv:1604.01936`, §2 Lemma 2.8 & Theorem 1.2)

This module formalizes Lemma 2.8 and the existence and combined existence-uniqueness
statements of Theorem 1.2 (`Thesis.tex:62-72, 454-611`) of Thanh Hoai Hoang,
*"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.hermitianEquiv_normalFormMatrix_or_pred_blockMatrixB`:
  Lemma 2.8, showing every rank-`n` block matrix `B_s` (`1 ≤ s ≤ n`) is Hermitian-
  congruent either to `W_s` or to some `B_{s-1}`.
- `Papers.arxiv_1604_01936.exists_hermitianEquiv_normalFormMatrix_of_rank_eq`,
  `Papers.arxiv_1604_01936.existsUnique_hermitianEquiv_normalFormMatrix_of_rank_eq`,
  `Papers.arxiv_1604_01936.existsUnique_pgl_image_hermitianLocus_of_rank_eq`,
  `Papers.arxiv_1604_01936.exists_schemeIso_normalFormMatrix_of_rank_eq`:
  existence and uniqueness of the normal form `W_s` (`0 ≤ s ≤ n`) in Theorem 1.2
  for any rank-`n` matrix `A` (`1 ≤ n`).
- `Papers.arxiv_1604_01936.squarefree_hermitianPoly_of_rank_eq`,
  `Papers.arxiv_1604_01936.exists_pgl_image_hermitianLocus_iff_hermitianEquiv_of_rank_eq`:
  squarefreeness of rank-`n` forms (`2 ≤ n`) and equivalence between projective isomorphism of
  `X_A` and `X_B` and Hermitian congruence `A ~ B` (`1 ≤ n`).
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

universe u

section Lemma5AndMainTheorem

/-- **Lemma 2.8** ( `Thesis.tex:454-563`): over an algebraically closed field `k` of
characteristic `p > 0` (`q = p ^ e`, `0 < e`), if `1 ≤ s ≤ n` and `B_s = blockMatrixB k n s D b`
has rank `n`, then `B_s` is Hermitian-congruent either to `W_s` or to some `B_{s-1}`. -/
theorem hermitianEquiv_normalFormMatrix_or_pred_blockMatrixB {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hs1 : 1 ≤ s)
    (hs : s ≤ n) (D : Matrix (Fin s) (Fin s) k) (b : Fin s → k)
    (hrank : (blockMatrixB k n s D b).rank = n) :
    HermitianEquiv (p ^ e) (blockMatrixB k n s D b) (normalFormMatrix k n s) ∨
      ∃ (D' : Matrix (Fin (s - 1)) (Fin (s - 1)) k) (b' : Fin (s - 1) → k),
        HermitianEquiv (p ^ e) (blockMatrixB k n s D b) (blockMatrixB k n (s - 1) D' b') := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  by_cases hD : D.det ≠ 0
  · obtain ⟨TD, hTD⟩ := (hermitianEquiv_iff _ _ _).mp
      (exists_hermitianEquiv_one_of_det_ne_zero p he hD)
    let b' : Fin s → k := b ᵥ* frobMatrix (p ^ e) (TD : Matrix (Fin s) (Fin s) k)
    have hBP : HermitianEquiv (p ^ e) (blockMatrixB k n s D b) (blockMatrixP k n s b') :=
      (hermitianEquiv_iff _ _ _).mpr ⟨blockDiagTopGL hs TD,
        blockDiagTopGL_conj_blockMatrixB hq hs TD D b hTD⟩
    by_cases hb0 : b' = 0
    · left
      rw [hb0, blockMatrixP_zero_eq_normalFormMatrix k hs] at hBP
      exact hBP
    · rcases Nat.even_or_odd (n - s + 1) with heven | hodd
      · exact Or.inl (hermitianEquiv_trans p e hBP
          (hermitianEquiv_normalFormMatrix_of_even p e hs1 hs heven b'))
      · obtain ⟨D', b'', hPB⟩ := exists_hermitianEquiv_blockMatrixB_of_odd p e hs1 hs hodd hb0
        exact Or.inr ⟨D', b'', hermitianEquiv_trans p e hBP hPB⟩
  · push Not at hD
    have hDT : Dᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv0, hvD⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDT
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    let s₀ : Fin s := ⟨s - 1, by omega⟩
    let τs : Equiv.Perm (Fin s) := Equiv.swap i₀ s₀
    let τn : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨(i₀ : ℕ), by omega⟩ ⟨s - 1, by omega⟩
    have hτn_lt : ∀ x : Fin (n + 1), ((τn x : Fin (n + 1)) : ℕ) < s ↔ (x : ℕ) < s := fun x ↦ by
      dsimp only [τn]; rw [Equiv.swap_apply_def]; split_ifs with h1 h2
      · subst h1; simp [i₀.isLt, show s - 1 < s by omega]
      · subst h2; simp [i₀.isLt, show s - 1 < s by omega]
      · rfl
    have hτn_ge : ∀ x : Fin (n + 1), s ≤ (x : ℕ) → τn x = x := fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    have hτn_lt_coe : ∀ (m : Fin s),
        (⟨(τn ⟨(m : ℕ), by omega⟩ : ℕ), (hτn_lt ⟨(m : ℕ), by omega⟩).mpr m.isLt⟩ : Fin s) =
          τs m := by
      intro m
      by_cases hmi : m = i₀
      · subst hmi; simp [τn, τs, s₀]
      · by_cases hms : m = s₀
        · subst hms; simp [τn, τs, s₀]
        · have hne1 : (⟨(m : ℕ), by omega⟩ : Fin (n + 1)) ≠ ⟨(i₀ : ℕ), by omega⟩ :=
            fun h ↦ hmi (Fin.ext (by simpa using congrArg Fin.val h))
          have hne2 : (⟨(m : ℕ), by omega⟩ : Fin (n + 1)) ≠ ⟨s - 1, by omega⟩ :=
            fun h ↦ hms (Fin.ext (by simpa [s₀] using congrArg Fin.val h))
          simp [τn, τs, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            Equiv.swap_apply_of_ne_of_ne hmi hms]
    let D₁ : Matrix (Fin s) (Fin s) k := fun i j ↦ D (τs i) (τs j)
    let b₁ : Fin s → k := fun j ↦ b (τs j)
    have hB_swap : HermitianEquiv (p ^ e) (blockMatrixB k n s D b)
        (blockMatrixB k n s D₁ b₁) := by
      rw [hermitianEquiv_iff]; refine ⟨swapGL ⟨(i₀ : ℕ), by omega⟩ ⟨s - 1, by omega⟩, ?_⟩
      ext i j; rw [swapGL_hermitianConj (p ^ e) hq _ _ _ i j, blockMatrixB_apply,
        blockMatrixB_apply]
      by_cases hi : (i : ℕ) < s
      · have hτi := (hτn_lt i).mpr hi
        rw [dite_eq_left hτi, dite_eq_left hi]
        by_cases hj : (j : ℕ) < s
        · have hτj := (hτn_lt j).mpr hj
          rw [dite_eq_left hτj, dite_eq_left hj]
          dsimp only [D₁]
          rw [← hτn_lt_coe ⟨i, hi⟩, ← hτn_lt_coe ⟨j, hj⟩]
        · have hτj : ¬ ((τn j : Fin (n + 1)) : ℕ) < s := fun h ↦ hj ((hτn_lt j).mp h)
          rw [dite_eq_right hτj, dite_eq_right hj]
      · have hτi : ¬ ((τn i : Fin (n + 1)) : ℕ) < s := fun h ↦ hi ((hτn_lt i).mp h)
        rw [dite_eq_right hτi, dite_eq_right hi, hτn_ge i (by omega)]
        by_cases hi2 : (i : ℕ) = s
        · rw [ite_eq_left hi2, ite_eq_left hi2]
          by_cases hj : (j : ℕ) < s
          · have hτj := (hτn_lt j).mpr hj
            rw [dite_eq_left hτj, dite_eq_left hj]
            dsimp only [b₁]; rw [← hτn_lt_coe ⟨j, hj⟩]
          · have hτj : ¬ ((τn j : Fin (n + 1)) : ℕ) < s := fun h ↦ hj ((hτn_lt j).mp h)
            rw [dite_eq_right hτj, dite_eq_right hj]
        · rw [ite_eq_right hi2, ite_eq_right hi2]
          by_cases hj : s ≤ (j : ℕ)
          · rw [hτn_ge j hj]
          · have hjn : (j : ℕ) < s := Nat.lt_of_not_le hj
            have hτj : ((τn j : Fin (n + 1)) : ℕ) < s := (hτn_lt j).mpr hjn
            rw [ite_eq_right (fun h ↦ hτj.not_ge h.1), ite_eq_right (fun h ↦ hjn.not_ge h.1)]
    let v₁ : Fin s → k := fun i ↦ v (τs i)
    have hv₁_s : v₁ s₀ ≠ 0 := by
      have hτs0 : τs s₀ = i₀ := Equiv.swap_apply_right i₀ s₀
      simpa [v₁, hτs0] using hi₀
    have hv₁D₁ : ∀ j : Fin s, ∑ i : Fin s, v₁ i * D₁ i j = 0 := fun j ↦ by
      have hsum : (∑ i : Fin s, v₁ i * D₁ i j) = ∑ i : Fin s, v i * D i (τs j) :=
        Equiv.sum_comp τs fun i ↦ v i * D i (τs j)
      rw [hsum]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hvD (τs j)
    let w : Fin (s - 1) → k := fun i ↦ -(v₁ ⟨i, by omega⟩ / v₁ s₀)
    have hD₁_row : ∀ j : Fin s, D₁ s₀ j = ∑ i : Fin (s - 1), w i * D₁ ⟨i, by omega⟩ j := by
      intro j
      have hsplit : (∑ i : Fin s, v₁ i * D₁ i j) =
          (∑ i : Fin (s - 1), v₁ ⟨i, by omega⟩ * D₁ ⟨i, by omega⟩ j) + v₁ s₀ * D₁ s₀ j := by
        have hs_eq : s = (s - 1) + 1 := by omega
        let eFin : Fin s ≃ Fin ((s - 1) + 1) := finCongr hs_eq
        rw [← Equiv.sum_comp eFin.symm, Fin.sum_univ_castSucc]
        have hlast : eFin.symm (Fin.last (s - 1)) = s₀ := Fin.ext (by simp [eFin, s₀])
        rw [hlast]
        rfl
      rw [hv₁D₁ j] at hsplit
      have hmul : v₁ s₀ * D₁ s₀ j =
          v₁ s₀ * ∑ i : Fin (s - 1), w i * D₁ ⟨i, by omega⟩ j := by
        rw [Finset.mul_sum, eq_neg_of_add_eq_zero_right hsplit.symm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [w]
        rw [neg_mul, mul_neg]
        congr 1
        field_simp
      exact mul_left_cancel₀ hv₁_s hmul
    let T' := colElimGL hs1 hs w
    let B₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
      (T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * blockMatrixB k n s D₁ b₁ *
        frobMatrix (p ^ e) (T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    have hB_elim : HermitianEquiv (p ^ e) (blockMatrixB k n s D b) B₂ :=
      hermitianEquiv_trans p e hB_swap ((hermitianEquiv_iff _ _ _).mpr ⟨T', rfl⟩)
    have hT'_row : ∀ x : Fin (n + 1), (T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k) x ⟨s - 1, by
        omega⟩ = if h : (x : ℕ) < s - 1 then -w ⟨x, h⟩ else if (x : ℕ) = s - 1 then 1 else 0 := by
      intro x; simp only [T', coe_colElimGL, colElimMat_apply]
      by_cases hx : (x : ℕ) < s - 1
      · have hne : x ≠ ⟨s - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hx, hne]
      · by_cases hx2 : (x : ℕ) = s - 1
        · have heq : x = ⟨s - 1, by omega⟩ := Fin.ext hx2
          simp [heq]
        · have hne : x ≠ ⟨s - 1, by omega⟩ := fun h ↦ hx2 (congrArg Fin.val h)
          simp [hx, hx2, hne]
    have hT'_other : ∀ {y : Fin (n + 1)}, (y : ℕ) ≠ s - 1 →
        ∀ x : Fin (n + 1), (T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k) x y =
          if x = y then 1 else 0 := by
      intro y hy x; simp only [T', coe_colElimGL, colElimMat_apply]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, hy]
    have hT'_col_ge : ∀ (j : Fin s) (y : Fin (n + 1)), s ≤ (y : ℕ) →
        (T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k) y ⟨j, by omega⟩ = 0 := by
      intro j y hy
      by_cases hjs : (j : ℕ) = s - 1
      · have hj_eq : (⟨(j : ℕ), by omega⟩ : Fin (n + 1)) = ⟨s - 1, by omega⟩ := Fin.ext hjs
        rw [hj_eq, hT'_row y, dite_eq_right (by omega), ite_eq_right (by omega)]
      · have hy_ne : y ≠ ⟨(j : ℕ), by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [hT'_other hjs y, ite_eq_right hy_ne]
    have hLeftB : ∀ i y : Fin (n + 1),
        ((T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * blockMatrixB k n s D₁ b₁) i y =
          if (i : ℕ) = s - 1 then 0 else blockMatrixB k n s D₁ b₁ i y := by
      intro i y
      rw [Matrix.mul_apply]
      by_cases hi : (i : ℕ) = s - 1
      · have hi_eq : i = ⟨s - 1, by omega⟩ := Fin.ext hi
        rw [ite_eq_left hi, hi_eq]
        simp_rw [Matrix.transpose_apply, hT'_row]
        by_cases hy : (y : ℕ) < s
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : Fin (n + 1) ↦ (x : ℕ) < s - 1)]
          have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ (x : ℕ) < s - 1),
              (if h : (x : ℕ) < s - 1 then -w ⟨x, h⟩ else if (x : ℕ) = s - 1 then 1 else 0) *
                blockMatrixB k n s D₁ b₁ x y) =
              -(∑ m : Fin (s - 1), w m * D₁ ⟨m, by omega⟩ ⟨y, hy⟩) := by
            rw [← Finset.sum_neg_distrib]
            refine (Finset.sum_bij (fun (m : Fin (s - 1)) _ ↦ ⟨m, by omega⟩)
              ?_ ?_ ?_ ?_).symm
            · intro m _; simp [m.isLt]
            · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro m _
              have hm : (m : ℕ) < s - 1 := m.isLt
              rw [dite_eq_left hm, @blockMatrixB_row_lt k _ _ n s D₁ b₁ ⟨m, by omega⟩ y
                (Nat.lt_trans hm (Nat.sub_lt hs1 zero_lt_one)), dite_eq_left hy]
              simp
          have h2 : (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ ¬ (x : ℕ) < s - 1),
              (if h : (x : ℕ) < s - 1 then -w ⟨x, h⟩ else if (x : ℕ) = s - 1 then 1 else 0) *
                blockMatrixB k n s D₁ b₁ x y) = D₁ s₀ ⟨y, hy⟩ := by
            rw [Finset.sum_eq_single ⟨s - 1, by omega⟩]
            · rw [dite_eq_right (by simp), ite_eq_left rfl, one_mul,
                @blockMatrixB_row_lt k _ _ n s D₁ b₁ ⟨s - 1, by omega⟩ y (by omega),
                dite_eq_left hy]
            · intro x hx hxs
              have hx1 := (Finset.mem_filter.mp hx).2
              have hx2 : (x : ℕ) ≠ s - 1 := fun h ↦ hxs (Fin.ext h)
              simp [hx1, hx2]
            · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hmem
          rw [h1, h2, ← hD₁_row ⟨y, hy⟩, neg_add_cancel]
        · refine Finset.sum_eq_zero fun x _ ↦ ?_
          split_ifs with h1 h2
          · rw [@blockMatrixB_row_lt k _ _ n s D₁ b₁ x y (by omega), dite_eq_right hy, mul_zero]
          · rw [@blockMatrixB_row_lt k _ _ n s D₁ b₁ x y (by omega), dite_eq_right hy, mul_zero]
          · exact zero_mul _
      · rw [ite_eq_right hi]
        rw [Finset.sum_eq_single i
          (fun x _ hxi ↦ by
            rw [Matrix.transpose_apply, hT'_other hi x, ite_eq_right hxi, zero_mul])
          (fun hm ↦ (hm (Finset.mem_univ i)).elim),
          Matrix.transpose_apply, hT'_other hi i, ite_eq_left rfl, one_mul]
    have hB₂_row_sub : ∀ j : Fin (n + 1), B₂ ⟨s - 1, by omega⟩ j = 0 := fun j ↦ by
      dsimp only [B₂]; rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [hLeftB ⟨s - 1, by omega⟩ y]; simp
    have hB₂_col_last : ∀ i : Fin (n + 1), B₂ i (Fin.last n) = 0 := fun i ↦ by
      dsimp only [B₂]; rw [Matrix.mul_apply]
      have hlast_ne : ((Fin.last n : Fin (n + 1)) : ℕ) ≠ s - 1 := by simp; omega
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [frobMatrix_apply, hT'_other hlast_ne y]
      split_ifs with hy
      · subst hy
        rw [one_pow, mul_one, hLeftB i (Fin.last n)]
        split_ifs with hi
        · rfl
        · by_cases hi1 : (i : ℕ) < s
          · rw [blockMatrixB_row_lt hi1, dite_eq_right (by simp; omega)]
          · by_cases hi2 : (i : ℕ) = s
            · rw [blockMatrixB_row_eq hi2, dite_eq_right (by simp; omega)]
            · rw [blockMatrixB_row_gt (by omega), ite_eq_right (by simp; omega)]
      · rw [zero_pow_pe p e, mul_zero]
    let Q : Matrix (Fin s) (Fin s) k := Matrix.of fun i j ↦
      if hi : (i : ℕ) < s - 1 then B₂ ⟨i, by omega⟩ ⟨j, by omega⟩
      else B₂ ⟨s, by omega⟩ ⟨j, by omega⟩
    have hQ_det : Q.det ≠ 0 := by
      intro hQ0
      obtain ⟨u, hu0, hQu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQ0
      let uExt : Fin (n + 1) → k := fun j ↦ if hj : (j : ℕ) < s then u ⟨j, hj⟩ else 0
      have huExt0 : uExt ≠ 0 := fun h0 ↦ hu0 (funext fun j ↦ by
        have hj := congrFun h0 ⟨j, by omega⟩
        simpa [uExt, j.isLt] using hj)
      have huExt_last : uExt (Fin.last n) = 0 := by simp [uExt, show ¬ n < s by omega]
      have hB₂u : B₂ *ᵥ uExt = 0 := by
        ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsum_s : ∀ r : Fin (n + 1),
            (∑ j : Fin (n + 1), B₂ r j * uExt j) =
              ∑ j : Fin s, B₂ r ⟨j, by omega⟩ * u j := by
          intro r
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (n + 1) ↦ (j : ℕ) < s)]
          have hrem : (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ (j : ℕ) < s),
              B₂ r j * uExt j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp [uExt, (Finset.mem_filter.mp hj).2]
          rw [hrem, add_zero]
          refine (Finset.sum_bij (fun (m : Fin s) _ ↦ ⟨m, by omega⟩) ?_ ?_ ?_ ?_).symm
          · intro m _; simp [m.isLt]
          · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro m _; simp [uExt, m.isLt]
        by_cases hi1 : (i : ℕ) < s - 1
        · rw [hsum_s i]
          simpa [Q, hi1, Matrix.mulVec, dotProduct] using congrFun hQu ⟨i, by omega⟩
        · by_cases hi2 : (i : ℕ) = s - 1
          · rw [show i = ⟨s - 1, by omega⟩ from Fin.ext hi2]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [hB₂_row_sub j, zero_mul]
          · by_cases hi3 : (i : ℕ) = s
            · rw [hsum_s i]
              have hQu_last := congrFun hQu ⟨s - 1, by omega⟩
              simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
                show ¬ s - 1 < s - 1 by omega, ↓reduceDIte, Pi.zero_apply] at hQu_last
              simpa [show i = ⟨s, by omega⟩ from Fin.ext hi3] using hQu_last
            · rw [hsum_s i]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hcol_gt : B₂ i ⟨j, by omega⟩ = 0 := by
                dsimp only [B₂]; rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun y _ ↦ ?_
                have hLB : ((T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
                    blockMatrixB k n s D₁ b₁) i y =
                    if (i : ℕ) = (y : ℕ) + 1 then 1 else 0 := by
                  rw [hLeftB, ite_eq_right hi2, blockMatrixB_row_gt (by omega)]
                rw [hLB]
                by_cases hiy : (i : ℕ) = (y : ℕ) + 1
                · have hys : s ≤ (y : ℕ) := by omega
                  rw [ite_eq_left hiy, one_mul, frobMatrix_apply, hT'_col_ge j y hys,
                    zero_pow_pe p e]
                · rw [ite_eq_right hiy, zero_mul]
              rw [hcol_gt, zero_mul]
      have hB₂_rank : B₂.rank = n := by rwa [← hB_elim.rank_eq p e]
      have hlt := rank_lt_n_of_row_zero_and_col_last_zero B₂
        hB₂_col_last uExt huExt0 huExt_last hB₂u
      omega
    let Q' : Matrix (Fin s) (Fin s) k := frobInvMat (p ^ e) s hq Q
    have hQ'_det : Q'.det ≠ 0 := det_frobInvMat_ne_zero p e s hQ_det
    have hQQ' : Q * frobMatrix (p ^ e) Q' = 1 := by
      rw [frobMatrix_frobInvMat]; exact Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det)
    let T'' : GL (Fin (n + 1)) k :=
      blockDiagTopGL hs (Matrix.GeneralLinearGroup.mkOfDetNeZero Q' hQ'_det)
    let D' : Matrix (Fin (s - 1)) (Fin (s - 1)) k :=
      Matrix.of fun i j ↦ Q' ⟨j.1, by omega⟩ ⟨i.1, by omega⟩
    let b' : Fin (s - 1) → k := fun j ↦ Q' ⟨j.1, by omega⟩ ⟨s - 1, by omega⟩
    refine Or.inr ⟨D', b',
      hermitianEquiv_trans p e hB_elim ((hermitianEquiv_iff _ _ _).mpr ⟨T'', ?_⟩)⟩
    let T''mat := blockDiagTopMat hs Q'
    rw [show (T'' : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = T''mat from coe_blockDiagTopGL hs _]
    change T''matᵀ * B₂ * frobMatrix (p ^ e) T''mat = blockMatrixB k n (s - 1) D' b'
    have hB₂frob : ∀ (x j : Fin (n + 1)),
        (B₂ * frobMatrix (p ^ e) T''mat) x j =
          if hx1 : (x : ℕ) < s - 1 then
            if hj : (j : ℕ) < s then (if (x : ℕ) = (j : ℕ) then 1 else 0) else 0
          else if (x : ℕ) = s - 1 then 0
          else if (x : ℕ) = s then
            if hj : (j : ℕ) < s then (if (j : ℕ) = s - 1 then 1 else 0) else 0
          else if s ≤ (j : ℕ) ∧ (x : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
      intro x j
      rw [Matrix.mul_apply]
      by_cases hx2 : (x : ℕ) = s - 1
      · rw [dite_eq_right (by omega), ite_eq_left hx2]
        exact Finset.sum_eq_zero fun y _ ↦ by
          rw [show x = ⟨s - 1, by omega⟩ from Fin.ext hx2, hB₂_row_sub y, zero_mul]
      · by_cases hx_lt : (x : ℕ) < s - 1
        · rw [dite_eq_left hx_lt]
          by_cases hj : (j : ℕ) < s
          · rw [dite_eq_left hj]
            have hQ_ent := congrArg (fun M : Matrix (Fin s) (Fin s) k ↦ M ⟨x, by omega⟩ ⟨j, hj⟩)
              hQQ'
            rw [Matrix.mul_apply, Matrix.one_apply] at hQ_ent
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun y : Fin (n + 1) ↦ (y : ℕ) < s)]
            have hrem : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ ¬ (y : ℕ) < s),
                B₂ x y * (frobMatrix (p ^ e) T''mat) y j) = 0 :=
              Finset.sum_eq_zero fun y hy ↦ by
                have hy' := (Finset.mem_filter.mp hy).2
                have hyj : y ≠ j := fun h ↦ hy' (h ▸ hj)
                simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy', hyj, zero_pow_pe p e]
            rw [hrem, add_zero]
            have hsum_eq : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ (y : ℕ) < s),
                B₂ x y * (frobMatrix (p ^ e) T''mat) y j) =
                ∑ m : Fin s, Q ⟨x, by omega⟩ m * (frobMatrix (p ^ e) Q') m ⟨j, hj⟩ := by
              refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
              · intro m _; exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩,
                  Fin.ext rfl⟩
              · intro y hy
                have hy' := (Finset.mem_filter.mp hy).2
                simp [Q, hx_lt, frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy', hj]
            rw [hsum_eq, hQ_ent]
            by_cases hxj : (x : ℕ) = (j : ℕ)
            · simp [hxj]
            · have hne : (⟨x, by omega⟩ : Fin s) ≠ ⟨j, hj⟩ :=
                fun h ↦ hxj (by simpa using congrArg Fin.val h)
              simp [hxj, hne]
          · rw [dite_eq_right hj]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            by_cases hy : (y : ℕ) < s
            · simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy, hj, zero_pow_pe p e]
            · have hBy0 : B₂ x y = 0 := by
                dsimp only [B₂]; rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun z _ ↦ ?_
                have hLB : ((T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
                    blockMatrixB k n s D₁ b₁) x z = blockMatrixB k n s D₁ b₁ x z := by
                  rw [hLeftB, ite_eq_right hx2]
                rw [hLB, blockMatrixB_row_lt (by omega : (x : ℕ) < s)]
                by_cases hz : (z : ℕ) < s
                · have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
                  have hy_ne : (y : ℕ) ≠ s - 1 := by omega
                  simp [hT'_other hy_ne z, hzy, zero_pow_pe p e]
                · rw [dite_eq_right hz, zero_mul]
              rw [hBy0, zero_mul]
        · by_cases hx3 : (x : ℕ) = s
          · rw [dite_eq_right hx_lt, ite_eq_right hx2, ite_eq_left hx3]
            by_cases hj : (j : ℕ) < s
            · rw [dite_eq_left hj]
              have hQ_ent := congrArg (fun M : Matrix (Fin s) (Fin s) k ↦
                M ⟨s - 1, by omega⟩ ⟨j, hj⟩) hQQ'
              rw [Matrix.mul_apply, Matrix.one_apply] at hQ_ent
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun y : Fin (n + 1) ↦ (y : ℕ) < s)]
              have hrem : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ ¬ (y : ℕ) < s),
                  B₂ x y * (frobMatrix (p ^ e) T''mat) y j) = 0 :=
                Finset.sum_eq_zero fun y hy ↦ by
                  have hy' := (Finset.mem_filter.mp hy).2
                  have hyj : y ≠ j := fun h ↦ hy' (h ▸ hj)
                  simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy', hyj, zero_pow_pe p e]
              rw [hrem, add_zero]
              have hsum_eq : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ (y : ℕ) < s),
                  B₂ x y * (frobMatrix (p ^ e) T''mat) y j) =
                  ∑ m : Fin s, Q ⟨s - 1, by omega⟩ m * (frobMatrix (p ^ e) Q') m ⟨j, hj⟩ := by
                refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
                · intro m _; exact ⟨⟨m, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, Fin.ext rfl⟩
                · intro y hy
                  have hy' := (Finset.mem_filter.mp hy).2
                  have hx_eq : x = ⟨s, by omega⟩ := Fin.ext hx3
                  simp [Q, hx_eq, frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy', hj]
              rw [hsum_eq, hQ_ent]
              by_cases hj1 : (j : ℕ) = s - 1
              · have heq : (⟨s - 1, by omega⟩ : Fin s) = ⟨j, hj⟩ := Fin.ext hj1.symm
                simp [hj1, heq]
              · have hne : (⟨s - 1, by omega⟩ : Fin s) ≠ ⟨j, hj⟩ :=
                  fun h ↦ hj1 (by simpa using (congrArg Fin.val h).symm)
                simp [hj1, hne]
            · rw [dite_eq_right hj]
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              by_cases hy : (y : ℕ) < s
              · simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy, hj, zero_pow_pe p e]
              · have hBy0 : B₂ x y = 0 := by
                  dsimp only [B₂]; rw [Matrix.mul_apply]
                  refine Finset.sum_eq_zero fun z _ ↦ ?_
                  have hLB : ((T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
                      blockMatrixB k n s D₁ b₁) x z = blockMatrixB k n s D₁ b₁ x z := by
                    rw [hLeftB, ite_eq_right hx2]
                  rw [hLB, blockMatrixB_row_eq hx3]
                  by_cases hz : (z : ℕ) < s
                  · have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
                    have hy_ne : (y : ℕ) ≠ s - 1 := by omega
                    simp [hT'_other hy_ne z, hzy, zero_pow_pe p e]
                  · rw [dite_eq_right hz, zero_mul]
                rw [hBy0, zero_mul]
          · have hx_gt : s < (x : ℕ) := by omega
            rw [dite_eq_right hx_lt, ite_eq_right hx2, ite_eq_right hx3]
            have hB₂_gt : ∀ y : Fin (n + 1), B₂ x y =
                if (x : ℕ) = (y : ℕ) + 1 ∧ s ≤ (y : ℕ) then 1 else 0 := fun y ↦ by
              dsimp only [B₂]; rw [Matrix.mul_apply]
              have hLB : ∀ z : Fin (n + 1),
                  ((T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
                    blockMatrixB k n s D₁ b₁) x z =
                    if (x : ℕ) = (z : ℕ) + 1 then 1 else 0 := fun z ↦ by
                rw [hLeftB, ite_eq_right hx2, blockMatrixB_row_gt hx_gt]
              by_cases hxy : (x : ℕ) = (y : ℕ) + 1 ∧ s ≤ (y : ℕ)
              · rw [ite_eq_left hxy, Finset.sum_eq_single y]
                · have hy_ne : (y : ℕ) ≠ s - 1 := by omega
                  rw [hLB y, ite_eq_left hxy.1, one_mul, frobMatrix_apply, hT'_other hy_ne y,
                    ite_eq_left rfl, one_pow]
                · intro z _ hzy
                  have hxz : (x : ℕ) ≠ (z : ℕ) + 1 := fun h ↦ hzy (Fin.ext (by omega))
                  rw [hLB z, ite_eq_right hxz, zero_mul]
                · intro hy'; exact (hy' (Finset.mem_univ _)).elim
              · rw [ite_eq_right hxy]
                refine Finset.sum_eq_zero fun z _ ↦ ?_
                by_cases hxz : (x : ℕ) = (z : ℕ) + 1
                · have hzs : s ≤ (z : ℕ) := by omega
                  have hzy : z ≠ y := fun h ↦ hxy ⟨h ▸ hxz, h ▸ hzs⟩
                  have hTzy0 : (T' : Matrix (Fin (n + 1)) (Fin (n + 1)) k) z y = 0 := by
                    by_cases hy_ne : (y : ℕ) = s - 1
                    · rw [show y = ⟨s - 1, by omega⟩ from Fin.ext hy_ne, hT'_row z,
                        dite_eq_right (by omega), ite_eq_right (by omega)]
                    · rw [hT'_other hy_ne z, ite_eq_right hzy]
                  rw [frobMatrix_apply, hTzy0, zero_pow_pe p e, mul_zero]
                · rw [hLB z, ite_eq_right hxz, zero_mul]
            by_cases hj : (j : ℕ) < s
            · rw [ite_eq_right (fun h ↦ hj.not_ge h.1)]
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              by_cases hy : (y : ℕ) < s
              · rw [hB₂_gt y, ite_eq_right (fun h ↦ hy.not_ge h.2), zero_mul]
              · have hyj : y ≠ j := fun h ↦ hy (h ▸ hj)
                simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy, hyj, zero_pow_pe p e]
            · rw [Finset.sum_eq_single j]
              · rw [hB₂_gt j]
                simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hj, and_comm]
              · intro y _ hyj
                by_cases hy : (y : ℕ) < s
                · simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy, hj, zero_pow_pe p e]
                · simp [frobMatrix_apply, T''mat, blockDiagTopMat_apply, hy, hyj, zero_pow_pe p e]
              · intro hj''; exact (hj'' (Finset.mem_univ _)).elim
    ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, blockMatrixB_apply]
    by_cases hi1 : (i : ℕ) < s - 1
    · rw [dite_eq_left hi1]
      have hsub : (∑ x : Fin (n + 1), T''matᵀ i x * (B₂ * frobMatrix (p ^ e) T''mat) x j) =
          ∑ m : Fin s, Q' ⟨m, m.isLt⟩ ⟨i, by omega⟩ *
            (B₂ * frobMatrix (p ^ e) T''mat) ⟨m, by omega⟩ j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : Fin (n + 1) ↦ (x : ℕ) < s)]
        have hrem : (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ ¬ (x : ℕ) < s),
            T''matᵀ i x * (B₂ * frobMatrix (p ^ e) T''mat) x j) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx' := (Finset.mem_filter.mp hx).2
            have hxi : x ≠ i := fun h ↦ hx' (h ▸ by omega)
            simp [T''mat, blockDiagTopMat_apply, hx', hxi]
        rw [hrem, add_zero]
        refine (Finset.sum_bij (fun (m : Fin s) _ ↦ ⟨m, by omega⟩) ?_ ?_ ?_ ?_).symm
        · intro m _; simp [m.isLt]
        · intro a _ b'' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro m _; simp [T''mat, blockDiagTopMat_apply, m.isLt, show (i : ℕ) < s by omega]
      rw [hsub]
      by_cases hj1 : (j : ℕ) < s - 1
      · rw [dite_eq_left hj1, Finset.sum_eq_single ⟨j, by omega⟩]
        · rw [hB₂frob ⟨j, by omega⟩ j, dite_eq_left hj1, dite_eq_left (by omega : (j : ℕ) < s),
            ite_eq_left rfl, mul_one]; rfl
        · intro m _ hmj
          by_cases hm1 : (m : ℕ) < s - 1
          · have hm_ne : (m : ℕ) ≠ (j : ℕ) := fun h ↦ hmj (Fin.ext h)
            rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_left hm1, dite_eq_left (by omega : (j : ℕ) < s),
              ite_eq_right hm_ne, mul_zero]
          · have hm2 : (m : ℕ) = s - 1 := by omega
            rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_right hm1, ite_eq_left hm2, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [dite_eq_right hj1]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm1 : (m : ℕ) < s - 1
        · have hmj : (m : ℕ) ≠ (j : ℕ) := by omega
          rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_left hm1]
          by_cases hj : (j : ℕ) < s
          · rw [dite_eq_left hj, ite_eq_right hmj, mul_zero]
          · rw [dite_eq_right hj, mul_zero]
        · have hm2 : (m : ℕ) = s - 1 := by omega
          rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_right hm1, ite_eq_left hm2, mul_zero]
    · by_cases hi2 : (i : ℕ) = s - 1
      · rw [dite_eq_right hi1, ite_eq_left hi2]
        have hsub : (∑ x : Fin (n + 1), T''matᵀ i x * (B₂ * frobMatrix (p ^ e) T''mat) x j) =
            ∑ m : Fin s, Q' ⟨m, m.isLt⟩ ⟨s - 1, by omega⟩ *
              (B₂ * frobMatrix (p ^ e) T''mat) ⟨m, by omega⟩ j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : Fin (n + 1) ↦ (x : ℕ) < s)]
          have hrem : (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ ¬ (x : ℕ) < s),
              T''matᵀ i x * (B₂ * frobMatrix (p ^ e) T''mat) x j) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx' := (Finset.mem_filter.mp hx).2
              have hxi : x ≠ i := fun h ↦ hx' (h ▸ by omega)
              simp [T''mat, blockDiagTopMat_apply, hx', hxi]
          rw [hrem, add_zero]
          refine (Finset.sum_bij (fun (m : Fin s) _ ↦ ⟨m, by omega⟩) ?_ ?_ ?_ ?_).symm
          · intro m _; simp [m.isLt]
          · intro a _ b'' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro m _
            have hi_eq : (⟨(i : ℕ), by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ := Fin.ext hi2
            have his : (i : ℕ) < s := by omega
            simp [T''mat, blockDiagTopMat_apply, m.isLt, his, hi_eq]
        rw [hsub]
        by_cases hj1 : (j : ℕ) < s - 1
        · rw [dite_eq_left hj1, Finset.sum_eq_single ⟨j, by omega⟩]
          · rw [hB₂frob ⟨j, by omega⟩ j, dite_eq_left hj1,
              dite_eq_left (by omega : (j : ℕ) < s), ite_eq_left rfl, mul_one]
          · intro m _ hmj
            by_cases hm1 : (m : ℕ) < s - 1
            · have hm_ne : (m : ℕ) ≠ (j : ℕ) := fun h ↦ hmj (Fin.ext h)
              rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_left hm1,
                dite_eq_left (by omega : (j : ℕ) < s), ite_eq_right hm_ne, mul_zero]
            · have hm2 : (m : ℕ) = s - 1 := by omega
              rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_right hm1, ite_eq_left hm2, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [dite_eq_right hj1]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hm1 : (m : ℕ) < s - 1
          · have hmj : (m : ℕ) ≠ (j : ℕ) := by omega
            rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_left hm1]
            by_cases hj : (j : ℕ) < s
            · rw [dite_eq_left hj, ite_eq_right hmj, mul_zero]
            · rw [dite_eq_right hj, mul_zero]
          · have hm2 : (m : ℕ) = s - 1 := by omega
            rw [hB₂frob ⟨m, by omega⟩ j, dite_eq_right hm1, ite_eq_left hm2, mul_zero]
      · have his : s ≤ (i : ℕ) := by omega
        rw [dite_eq_right hi1, ite_eq_right hi2]
        have hTi : ∀ x : Fin (n + 1), T''matᵀ i x = if x = i then 1 else 0 := fun x ↦ by
          by_cases hxi : x = i
          · subst hxi; simp [T''mat, blockDiagTopMat_apply, show ¬ (x : ℕ) < s by omega]
          · by_cases hx : (x : ℕ) < s
            · simp [T''mat, blockDiagTopMat_apply, hx, show ¬ (i : ℕ) < s by omega, hxi]
            · simp [T''mat, blockDiagTopMat_apply, hx, hxi]
        rw [Finset.sum_eq_single i
          (fun x _ hxi ↦ by rw [hTi x, ite_eq_right hxi, zero_mul])
          (fun hm ↦ (hm (Finset.mem_univ i)).elim),
          hTi i, ite_eq_left rfl, one_mul, hB₂frob i j]
        by_cases hi3 : (i : ℕ) = s
        · rw [dite_eq_right hi1, ite_eq_right hi2, ite_eq_left hi3]
          by_cases hj1 : (j : ℕ) = s - 1
          · rw [dite_eq_left (by omega : (j : ℕ) < s), ite_eq_left hj1,
              ite_eq_left (⟨by omega, by omega⟩ : s - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1)]
          · by_cases hj2 : (j : ℕ) < s
            · rw [dite_eq_left hj2, ite_eq_right hj1,
                ite_eq_right (fun ⟨_, h⟩ ↦ by omega : ¬ (s - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1))]
            · rw [dite_eq_right hj2,
                ite_eq_right (fun ⟨_, h⟩ ↦ by omega : ¬ (s - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1))]
        · have hi4 : s < (i : ℕ) := by omega
          rw [dite_eq_right hi1, ite_eq_right hi2, ite_eq_right hi3]
          by_cases hcond : s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
          · rw [ite_eq_left hcond,
              ite_eq_left (⟨by omega, hcond.2⟩ : s - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1)]
          · rw [ite_eq_right hcond,
              ite_eq_right (fun ⟨_, h⟩ ↦ by omega : ¬ (s - 1 ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1))]

private lemma hermitianEquiv_normalFormMatrix_of_blockMatrixB {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} :
    ∀ s : ℕ, s ≤ n → ∀ (D : Matrix (Fin s) (Fin s) k) (b : Fin s → k),
      (blockMatrixB k n s D b).rank = n →
      ∃ s' ≤ n, HermitianEquiv (p ^ e) (blockMatrixB k n s D b) (normalFormMatrix k n s')
  | 0, _, D, b, _ => ⟨0, Nat.zero_le n, by
      rw [blockMatrixB_zero]
      exact hermitianEquiv_refl (pow_pos (Fact.out : p.Prime).pos e) _⟩
  | s + 1, hs, D, b, hr => by
    rcases hermitianEquiv_normalFormMatrix_or_pred_blockMatrixB p he (Nat.succ_pos s) hs D b hr
      with hW | ⟨D', b', hB⟩
    · exact ⟨s + 1, hs, hW⟩
    · have hr' : (blockMatrixB k n s D' b').rank = n := by
        simpa [hr] using (hB.rank_eq p e).symm
      obtain ⟨s', hs', hB'⟩ :=
        hermitianEquiv_normalFormMatrix_of_blockMatrixB p he s (Nat.le_of_succ_le hs) D' b' hr'
      exact ⟨s', hs', hermitianEquiv_trans p e hB hB'⟩

/-- **Theorem 1.2 (existence half, `Thesis.tex:62-72, 570-576`)**: over an
algebraically closed field `k` of characteristic `p > 0`, for `q = p ^ e` (`0 < e`), `1 ≤ n`, and
any matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) k` of rank `n`, there exists `s ≤ n` such that
`HermitianEquiv (p ^ e) A (normalFormMatrix k n s)`. -/
theorem exists_hermitianEquiv_normalFormMatrix_of_rank_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (_hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hrank : A.rank = n) :
    ∃ s ≤ n, HermitianEquiv (p ^ e) A (normalFormMatrix k n s) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hdet0 : A.det = 0 := by
    by_contra hd
    have hfull := Matrix.rank_of_det_ne_zero hd
    rw [Fintype.card_fin] at hfull
    omega
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨w, hw_pow⟩ := exists_vec_pow_eq (k := k) hq v
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 <| funext fun j ↦ by
    have := congrFun hw_pow j; rw [h0, Pi.zero_apply, zero_pow hq.ne'] at this; exact this.symm
  obtain ⟨T, hT_col⟩ := exists_gl_col_last_eq w hw0
  let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * A *
      frobMatrix (p ^ e) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
  have hAA' : HermitianEquiv (p ^ e) A A' := (hermitianEquiv_iff _ _ _).mpr ⟨T, rfl⟩
  have hA'_last : ∀ i : Fin (n + 1), A' i (Fin.last n) = 0 := fun i ↦ by
    rw [show A' = (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * A *
        frobMatrix (p ^ e) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) from rfl,
      hermitianConj_apply]
    refine Finset.sum_eq_zero fun x _ ↦ mul_eq_zero_of_right _ ?_
    have hinner : (∑ y : Fin (n + 1), A x y * (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
        y (Fin.last n) ^ (p ^ e)) = (A *ᵥ v) x := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hTy : (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k) y (Fin.last n) = w y :=
        congrFun hT_col y
      rw [hTy, congrFun hw_pow y]
    rw [hinner, hAv, Pi.zero_apply]
  let Dn : Matrix (Fin n) (Fin n) k := Matrix.of fun i j ↦ A' i.castSucc j.castSucc
  let bn : Fin n → k := fun j ↦ A' (Fin.last n) j.castSucc
  have hA'_eq : A' = blockMatrixB k n n Dn bn := by
    ext i j; rw [blockMatrixB_apply]
    by_cases hi : (i : ℕ) < n
    · by_cases hj : (j : ℕ) < n
      · rw [dite_eq_left hi, dite_eq_left hj]; rfl
      · have hj' : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
        subst hj'; rw [dite_eq_left hi, dite_eq_right (by simp), hA'_last i]
    · have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst hi'; rw [dite_eq_right (by simp), ite_eq_left (by simp)]
      by_cases hj : (j : ℕ) < n
      · rw [dite_eq_left hj]; rfl
      · have hj' : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
        subst hj'; rw [dite_eq_right (by simp), hA'_last (Fin.last n)]
  have hB_rank : (blockMatrixB k n n Dn bn).rank = n := by
    rw [← hA'_eq, ← hAA'.rank_eq p e, hrank]
  obtain ⟨s, hs, hBW⟩ :=
    hermitianEquiv_normalFormMatrix_of_blockMatrixB p he n (le_refl n) Dn bn hB_rank
  exact ⟨s, hs, hermitianEquiv_trans p e (hA'_eq ▸ hAA') hBW⟩

/-- **Theorem 1.2 (existence and uniqueness under `HermitianEquiv`,
`Thesis.tex:62-72`)**: for any rank-`n` matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) k`
(`1 ≤ n`), there exists a unique `s ≤ n` such that
`HermitianEquiv (p ^ e) A (normalFormMatrix k n s)`. -/
theorem existsUnique_hermitianEquiv_normalFormMatrix_of_rank_eq {k : Type*} [Field k]
    [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hrank : A.rank = n) :
    ∃! s : ℕ, s ≤ n ∧ HermitianEquiv (p ^ e) A (normalFormMatrix k n s) := by
  obtain ⟨s, hs, hAs⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he hn hrank
  refine ⟨s, ⟨hs, hAs⟩, fun s' ⟨hs', hAs'⟩ ↦ ?_⟩
  exact (hermitianEquiv_normalFormMatrix_iff p he hs' hs).mp
    (hermitianEquiv_trans p e (hermitianEquiv_symm p e hAs') hAs)

/-- **Theorem 1.2 (existence and uniqueness of projective isomorphism,
`Thesis.tex:62-72`)**: for any rank-`n` matrix `A` (`1 ≤ n`), there exists a unique `s ≤ n` such
that `X_A` and `X_s` are projectively isomorphic under `PGL_{n+1}(k)`. -/
theorem existsUnique_pgl_image_hermitianLocus_of_rank_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hrank : A.rank = n) :
    ∃! s : ℕ, s ≤ n ∧ ∃ g : Matrix.ProjGenLinGroup (Fin (n + 1)) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) (normalFormMatrix k n s) =
        hermitianLocus (p ^ e) A := by
  obtain ⟨s, hs, hAs⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he hn hrank
  refine ⟨s, ⟨hs, hAs.exists_pgl_smul_image_hermitianLocus p e⟩, ?_⟩
  rintro s' ⟨hs', g', hg'⟩
  obtain ⟨g, hg⟩ := hAs.exists_pgl_smul_image_hermitianLocus p e
  have hcomp : (fun x : ℙ k (Fin (n + 1) → k) ↦ (g⁻¹ * g') • x) ''
      hermitianLocus (p ^ e) (normalFormMatrix k n s') =
      hermitianLocus (p ^ e) (normalFormMatrix k n s) := by
    have hfun : (fun x : ℙ k (Fin (n + 1) → k) ↦ (g⁻¹ * g') • x) =
        (fun x ↦ g⁻¹ • x) ∘ (fun x ↦ g' • x) := funext fun x ↦ mul_smul g⁻¹ g' x
    rw [hfun, Set.image_comp, hg', ← hg, ← Set.image_comp]
    simp
  exact ((exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he hn hs hs').mp
    ⟨g⁻¹ * g', hcomp⟩).symm

/-- Scheme-isomorphism existence half of **Theorem 1.2 (`Thesis.tex:62-72`)**:
for any rank-`n` matrix `A` (`1 ≤ n`), `X_A` is isomorphic as a `k`-scheme to `X_s` for some
`s ≤ n` (and that `s` is unique up to `PGL` / `HermitianEquiv`). -/
theorem exists_schemeIso_normalFormMatrix_of_rank_eq {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hrank : A.rank = n) :
    ∃ s ≤ n, Nonempty (hermitianScheme (p ^ e) A ≅
      hermitianScheme (p ^ e) (normalFormMatrix k n s)) := by
  obtain ⟨s, hs, hAs⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he hn hrank
  exact ⟨s, hs, ⟨(hermitianEquiv_symm p e hAs).schemeIso p e⟩⟩

/-- For `2 ≤ n` and `A.rank = n`, `hermitianPoly (p ^ e) A` is squarefree. -/
theorem squarefree_hermitianPoly_of_rank_eq {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hrank : A.rank = n) :
    Squarefree (hermitianPoly (p ^ e) A) := by
  obtain ⟨s, hs, hAs⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he (by omega : 1 ≤ n)
    hrank
  obtain ⟨T, hT⟩ := (hermitianEquiv_iff _ _ _).mp hAs
  have hsf := squarefree_hermitianPoly_normalFormMatrix (k := k) p he hn hs
  let φ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    AlgEquiv.ofAlgHom (MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
      (MvPolynomial.linearSubst ((T⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
      (AlgHom.ext fun f ↦ by simp [← MvPolynomial.linearSubst_mul_apply])
      (AlgHom.ext fun f ↦ by simp [← MvPolynomial.linearSubst_mul_apply])
  have hφ : φ (hermitianPoly (p ^ e) A) = hermitianPoly (p ^ e) (normalFormMatrix k n s) := by
    change MvPolynomial.linearSubst (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
      (hermitianPoly (p ^ e) A) = _
    rw [linearSubst_hermitianPoly p e, hT]
  intro d ⟨r, hr⟩
  have h1 : φ (hermitianPoly (p ^ e) A) = φ d * φ d * φ r := by
    rw [hr, map_mul, map_mul]
  rw [hφ] at h1
  simpa using (hsf (φ d) ⟨φ r, h1⟩).map φ.symm.toRingEquiv

/-- Projective locus equivalence `g '' X_B = X_A` coincides with Hermitian congruence
`HermitianEquiv (p ^ e) A B` whenever `1 ≤ n` and `A.rank = n` and `B.rank = n`
(`Thesis.tex:51, 62-72`). -/
theorem exists_pgl_image_hermitianLocus_iff_hermitianEquiv_of_rank_eq {k : Type*} [Field k]
    [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ}
    (hn : 1 ≤ n) {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A.rank = n) (hB : B.rank = n) :
    (∃ g : Matrix.ProjGenLinGroup (Fin (n + 1)) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) B = hermitianLocus (p ^ e) A) ↔
      HermitianEquiv (p ^ e) A B := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨s, hs, hAs⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he hn hA
    obtain ⟨s', hs', hBs'⟩ := exists_hermitianEquiv_normalFormMatrix_of_rank_eq p he hn hB
    obtain ⟨g₁, hg₁⟩ := hAs.exists_pgl_smul_image_hermitianLocus p e
    obtain ⟨g₂, hg₂⟩ := hBs'.exists_pgl_smul_image_hermitianLocus p e
    have hcomp : (fun x : ℙ k (Fin (n + 1) → k) ↦ (g₁⁻¹ * g * g₂) • x) ''
        hermitianLocus (p ^ e) (normalFormMatrix k n s') =
        hermitianLocus (p ^ e) (normalFormMatrix k n s) := by
      have hfun : (fun x : ℙ k (Fin (n + 1) → k) ↦ (g₁⁻¹ * g * g₂) • x) =
          (fun x ↦ g₁⁻¹ • x) ∘ (fun x ↦ g • x) ∘ (fun x ↦ g₂ • x) :=
        funext fun x ↦ by simp [mul_smul]
      rw [hfun, Set.image_comp, Set.image_comp, hg₂, hg, ← hg₁, ← Set.image_comp]
      simp
    have hss' : s = s' :=
      (exists_pgl_image_hermitianLocus_normalFormMatrix_iff p he hn hs hs').mp
        ⟨g₁⁻¹ * g * g₂, hcomp⟩
    subst hss'
    exact hermitianEquiv_trans p e hAs (hermitianEquiv_symm p e hBs')
  · intro h; exact h.exists_pgl_smul_image_hermitianLocus p e

end Lemma5AndMainTheorem

end Papers.arxiv_1604_01936
